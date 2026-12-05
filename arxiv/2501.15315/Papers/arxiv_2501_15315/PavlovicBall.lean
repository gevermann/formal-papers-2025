module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marijan Marković,
   "Lipschitz conditions on bounded harmonic functions on the upper half-space",
   arXiv:2501.15315 (v1), https://arxiv.org/abs/2501.15315v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original authors is implied.
   See README.md. -/
public import Papers.arxiv_2501_15315.PavlovicBallPoisson

import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv

/-!
# Pavlović's Equivalence of Hölder Conditions on the Euclidean Unit Ball

This module completes Pavlović's equivalence of Hölder (Lipschitz-type) conditions for real-valued
harmonic functions on the Euclidean unit ball `Metric.ball 0 1 ⊆ ℝⁿ` (`1 ≤ n`) that are continuous
on the closed unit ball `Metric.closedBall 0 1`: for every exponent `α ∈ (0, 1)`, the following
three conditions are equivalent:

* `(B1)` Global interior `α`-Hölder continuity: there exists `C₁` such that
  `|U x - U y| ≤ C₁ * ‖x - y‖ ^ α` for all `x, y ∈ ball 0 1`;
* `(B2)` Boundary modulus `α`-Hölder continuity: there exists `C₂` such that
  `|(|U ζ| - |U η|)| ≤ C₂ * ‖ζ - η‖ ^ α` for all `ζ, η ∈ sphere 0 1`;
* `(B3)` Radial modulus `α`-Hölder continuity: there exists `C₃` such that
  `|(|U ζ| - |U (r • ζ)|)| ≤ C₃ * (1 - r) ^ α` for all `r ∈ (0, 1)` and `ζ ∈ sphere 0 1`.

Building on `(B1) → (B2)`, `(B1) → (B3)`, and `(B2) → (B3)` from
`Papers.arxiv_2501_15315.PavlovicBallPoisson`, this module proves `(B3) → (B1)` via harmonicity
of the radial Euler derivative `x ↦ fderiv ℝ U x x`, an exponential radial second-order Taylor
bootstrap, radial integration to full gradient decay `‖gradient U x‖ ≤ C * (1 - ‖x‖) ^ (α - 1)`,
and the unit-ball Gehring–Martio contour estimate.

## Main declarations

* `Papers.arxiv_2501_15315.pavlovic_unitBall_holder_of_radial_modulus`: `(B3) → (B1)` on `ball 0 1`.
* `Papers.arxiv_2501_15315.pavlovic_unitBall_holder_of_boundary_modulus`: `(B2) → (B1)` on `ball
  0 1`.
* `Papers.arxiv_2501_15315.pavlovic_unitBall_boundary_modulus_of_radial_modulus`: `(B3) → (B2)`.
* `Papers.arxiv_2501_15315.pavlovic_unitBall_holder_iff_boundary_modulus`,
  `Papers.arxiv_2501_15315.pavlovic_unitBall_holder_iff_radial_modulus`,
  `Papers.arxiv_2501_15315.pavlovic_unitBall_boundary_modulus_iff_radial_modulus`,
  `Papers.arxiv_2501_15315.pavlovic_unitBall_holder_equivalences`: pairwise and combined
  equivalences
  `(B1) ↔ (B2) ↔ (B3)` for `1 ≤ n` and `α ∈ (0, 1)`.
* `Papers.arxiv_2501_15315.unitBallCoordWitness`,
  `Papers.arxiv_2501_15315.joint_nonvacuity_unitBallCoordWitness`: explicit non-constant harmonic
  coordinate witness on `ball 0 1` (`1 ≤ n`) simultaneously inhabiting all hypotheses and
  conditions `(B1)`, `(B2)`, `(B3)`.

## Source correspondence

* Section 1 of `arXiv:2501.15315v1`: Pavlović's unit-ball proposition (`(B1) ↔ (B2) ↔ (B3)`).
-/

public section

noncomputable section

open ContDiff Filter InnerProductSpace MeasureTheory Metric Module ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2501_15315

/-! ### Radial modulus lifting, Euler derivative harmonicity, and gradient bootstrap -/

private theorem abs_radial_sub_le_four_mul_of_modulus {n : ℕ}
    {α : ℝ} (hα : 0 < α) {C₃ : ℝ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : ContinuousOn U (closedBall 0 1))
    (hB3 : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      |(|U ζ| - |U (r • ζ)|)| ≤ C₃ * (1 - r) ^ α)
    {ζ : EuclideanSpace ℝ (Fin n)} (hζ : ζ ∈ sphere 0 1)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hlt : r₁ < r₂) (hr₂ : r₂ < 1) :
    |U (r₁ • ζ) - U (r₂ • ζ)| ≤ 4 * C₃ * (1 - r₁) ^ α := by
  have hζ_norm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  have hC₃ : 0 ≤ C₃ := by
    have hb := hB3 (1 / 2) ⟨by norm_num, by norm_num⟩ ζ hζ
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hb)
      (Real.rpow_pos_of_pos (by norm_num) α)
  have hsame_bound : ∀ {a b : ℝ}, a ∈ Ioo (0 : ℝ) 1 → b ∈ Ioo (0 : ℝ) 1 →
      r₁ ≤ a → r₁ ≤ b → 0 ≤ U (a • ζ) * U (b • ζ) →
      |U (a • ζ) - U (b • ζ)| ≤ 2 * C₃ * (1 - r₁) ^ α := by
    intro a b ha hb har₁ hbr₁ hprod
    have ha_le : (1 - a) ^ α ≤ (1 - r₁) ^ α :=
      Real.rpow_le_rpow (sub_nonneg.mpr ha.2.le) (by linarith) hα.le
    have hb_le : (1 - b) ^ α ≤ (1 - r₁) ^ α :=
      Real.rpow_le_rpow (sub_nonneg.mpr hb.2.le) (by linarith) hα.le
    have hsign : |U (a • ζ) - U (b • ζ)| = |(|U (a • ζ)| - |U (b • ζ)|)| := by
      rw [← sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs, sub_sq, sub_sq,
        sq_abs, sq_abs, mul_assoc 2 |U (a • ζ)| |U (b • ζ)|, ← abs_mul, abs_of_nonneg hprod,
        ← mul_assoc]
    calc
      |U (a • ζ) - U (b • ζ)| = |(|U (a • ζ)| - |U (b • ζ)|)| := hsign
      _ ≤ |(|U (a • ζ)| - |U ζ|)| + |(|U ζ| - |U (b • ζ)|)| := abs_sub_le _ _ _
      _ = |(|U ζ| - |U (a • ζ)|)| + |(|U ζ| - |U (b • ζ)|)| := by rw [abs_sub_comm |U (a • ζ)|]
      _ ≤ C₃ * (1 - a) ^ α + C₃ * (1 - b) ^ α := add_le_add (hB3 a ha ζ hζ) (hB3 b hb ζ hζ)
      _ ≤ C₃ * (1 - r₁) ^ α + C₃ * (1 - r₁) ^ α :=
        add_le_add (mul_le_mul_of_nonneg_left ha_le hC₃) (mul_le_mul_of_nonneg_left hb_le hC₃)
      _ = 2 * C₃ * (1 - r₁) ^ α := by ring
  rcases le_or_gt 0 (U (r₁ • ζ) * U (r₂ • ζ)) with hsame | hopp
  · have h2 := hsame_bound ⟨hr₁, hlt.trans hr₂⟩ ⟨hr₁.trans hlt, hr₂⟩ le_rfl hlt.le hsame
    nlinarith [Real.rpow_nonneg (sub_nonneg.mpr (hlt.trans hr₂).le) α]
  · have hcont_rad : ContinuousOn (fun t : ℝ ↦ U (t • ζ)) (Icc r₁ r₂) := by
      refine hcont.comp (by fun_prop) fun t ht ↦ ?_
      rw [mem_closedBall_zero_iff, norm_smul, hζ_norm, mul_one,
        Real.norm_of_nonneg (hr₁.trans_le ht.1).le]
      exact ht.2.trans hr₂.le
    obtain ⟨s, hs, hzero⟩ : ∃ s ∈ Icc r₁ r₂, U (s • ζ) = 0 := by
      rcases le_total (U (r₁ • ζ)) (U (r₂ • ζ)) with hle | hge
      · exact intermediate_value_Icc hlt.le hcont_rad ⟨by nlinarith, by nlinarith⟩
      · exact intermediate_value_Icc' hlt.le hcont_rad ⟨by nlinarith, by nlinarith⟩
    have hs_mem : s ∈ Ioo (0 : ℝ) 1 := ⟨hr₁.trans_le hs.1, hs.2.trans_lt hr₂⟩
    have h1 := hsame_bound ⟨hr₁, hlt.trans hr₂⟩ hs_mem le_rfl hs.1 (by simp [hzero])
    have h2 := hsame_bound hs_mem ⟨hr₁.trans hlt, hr₂⟩ hs.1 hlt.le (by simp [hzero])
    exact (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private theorem harmonicOnNhd_eulerDeriv {n : ℕ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (ball 0 1)) :
    HarmonicOnNhd (fun x ↦ fderiv ℝ U x x) (ball 0 1) := by
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  let f_term : Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i z ↦ ⟪b i, z⟫ * fderiv ℝ U z (b i)
  have hW_sum : (fun x ↦ fderiv ℝ U x x) = fun x ↦ ∑ i : Fin n, f_term i x := by
    funext x
    have hx_repr : (fderiv ℝ U x) x = (fderiv ℝ U x) (∑ i : Fin n, ⟪b i, x⟫ • b i) :=
      congrArg (fderiv ℝ U x) (b.sum_repr' x).symm
    rw [hx_repr, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
  have hU_smooth : ContDiffOn ℝ ∞ U (ball 0 1) :=
    hU.analyticOnNhd.contDiffOn isOpen_ball.uniqueDiffOn
  intro x hx
  have hx_nhds : ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∈ 𝓝 x := isOpen_ball.mem_nhds hx
  have hU_cdAt : ContDiffAt ℝ ∞ U x := hU_smooth.contDiffAt hx_nhds
  refine ⟨(hU_cdAt.fderiv_right (m := 2) (by simp)).clm_apply contDiffAt_id, ?_⟩
  rw [hW_sum]
  filter_upwards [hx_nhds] with y hy
  change Laplacian.laplacian (fun z ↦ ∑ i : Fin n, f_term i z) y = 0
  have hU_y : ContDiffAt ℝ ∞ U y := hU_smooth.contDiffAt (isOpen_ball.mem_nhds hy)
  have hsum_cd : ∀ i : Fin n, ContDiffAt ℝ 2 (f_term i) y := fun i ↦
    (innerSL ℝ (b i)).contDiff.contDiffAt.mul
      ((hU_y.fderiv_right (m := 2) (by simp)).clm_apply contDiffAt_const)
  have hlap_sum : ∀ s : Finset (Fin n),
      Laplacian.laplacian (fun z ↦ ∑ i ∈ s, f_term i z) y =
        ∑ i ∈ s, Laplacian.laplacian (f_term i) y := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      simp only [Finset.sum_cons]
      have hcd_s : ContDiffAt ℝ 2 (fun z ↦ ∑ i ∈ s, f_term i z) y :=
        ContDiffAt.sum fun i _ ↦ hsum_cd i
      have hadd := (hsum_cd a).laplacian_add hcd_s
      change Laplacian.laplacian (f_term a + fun z ↦ ∑ i ∈ s, f_term i z) y = _
      rw [hadd, ih]
  rw [hlap_sum Finset.univ]
  have hterm : ∀ i : Fin n,
      Laplacian.laplacian (f_term i) y = 2 * fderiv ℝ (fun z ↦ fderiv ℝ U z (b i)) y (b i) :=
    fun i ↦ by
      let L_i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ (b i)
      have hv_harm : HarmonicAt (fun z ↦ fderiv ℝ U z (b i)) y := (hU.fderiv_apply (b i)) y hy
      have hmul := L_i.contDiff.contDiffAt.laplacian_fun_mul hv_harm.1
      have hL_lap : Laplacian.laplacian (⇑L_i) y = 0 := by
        rw [TauCeti.laplacian_eq_traceL]
        have hf1 : fderiv ℝ (⇑L_i) = Function.const _ L_i := funext fun _ ↦ L_i.fderiv
        rw [hf1, fderiv_const]; simp
      have hgrad_L : gradient L_i y = b i := by
        apply ext_inner_right ℝ; intro u
        rw [inner_gradient_left, ContinuousLinearMap.fderiv, innerSL_apply_apply]
      have hinner_grad : ⟪gradient L_i y, gradient (fun z ↦ fderiv ℝ U z (b i)) y⟫ =
          fderiv ℝ (fun z ↦ fderiv ℝ U z (b i)) y (b i) := by
        rw [hgrad_L, real_inner_comm, inner_gradient_left]
      have hv_lap0 : Laplacian.laplacian (fun z ↦ fderiv ℝ U z (b i)) y = 0 :=
        hv_harm.2.self_of_nhds
      change Laplacian.laplacian (fun z ↦ L_i z * fderiv ℝ U z (b i)) y = _
      rw [hmul, hv_lap0, hL_lap, hinner_grad]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ U) y :=
    (hU_y.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hU_lap0 : Laplacian.laplacian U y = 0 := (hU y hy).2.self_of_nhds
  rw [← TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hfd_diff, hU_lap0, mul_zero]

private theorem second_order_exp_taylor_bound {n : ℕ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ} (hU : HarmonicOnNhd U (ball 0 1))
    {ζ : EuclideanSpace ℝ (Fin n)} (hζ : ‖ζ‖ = 1)
    {u₁ u₀ B₂ : ℝ} (hu₁ : 0 < u₁) (hlt : u₁ < u₀)
    (hsec : ∀ u ∈ Icc u₁ u₀,
      ‖gradient (fun x ↦ fderiv ℝ U x x) (Real.exp (-u) • ζ)‖ ≤ B₂) :
    (u₀ - u₁) * |(fun x ↦ fderiv ℝ U x x) (Real.exp (-u₀) • ζ)| ≤
      |U (Real.exp (-u₀) • ζ) - U (Real.exp (-u₁) • ζ)| +
        B₂ * ((u₀ - u₁) ^ 2 / 2) := by
  let W : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ fderiv ℝ U x x
  have hW : HarmonicOnNhd W (ball 0 1) := harmonicOnNhd_eulerDeriv hU
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun u ↦ Real.exp (-u) • ζ
  have hγ_mem : ∀ {u : ℝ}, 0 < u → γ u ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := fun {u} hu ↦ by
    rw [mem_ball_zero_iff, norm_smul, hζ, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hγ_deriv : ∀ u : ℝ, HasDerivAt γ (-γ u) u := fun u ↦ by
    have hd_neg : HasDerivAt (fun s : ℝ ↦ -s) (-1) u := hasDerivAt_neg u
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-u)) u :=
      (hd_neg.exp).congr_deriv (by ring)
    exact (hd1.smul_const ζ).congr_deriv (by simp [γ, neg_smul])
  let g : ℝ → ℝ := fun u ↦ U (γ u)
  let g₁ : ℝ → ℝ := fun u ↦ -W (γ u)
  let g₂ : ℝ → ℝ := fun u ↦ fderiv ℝ W (γ u) (γ u)
  let H : ℝ → ℝ := fun u ↦ g u + (u - u₁) * (g₁ u₀ - g₁ u)
  have hderiv_H : ∀ u ∈ uIcc u₁ u₀, HasDerivAt H (g₁ u₀ - (u - u₁) * g₂ u) u := by
    intro u hu
    rw [uIcc_of_le hlt.le] at hu
    have hz_mem : γ u ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := hγ_mem (hu₁.trans_le hu.1)
    have hdU : DifferentiableAt ℝ U (γ u) := (hU _ hz_mem).1.differentiableAt (by norm_num)
    have hdW : DifferentiableAt ℝ W (γ u) := (hW _ hz_mem).1.differentiableAt (by norm_num)
    have hdg : HasDerivAt g (g₁ u) u :=
      (hdU.hasFDerivAt.comp_hasDerivAt u (hγ_deriv u)).congr_deriv (by simp [g₁, W, map_neg])
    have hdg₁ : HasDerivAt g₁ (g₂ u) u := by
      have hc : HasDerivAt (fun s ↦ W (γ s)) (-g₂ u) u :=
        (hdW.hasFDerivAt.comp_hasDerivAt u (hγ_deriv u)).congr_deriv (by simp [g₂, map_neg])
      exact hc.neg.congr_deriv (neg_neg _)
    have hdH : HasDerivAt H (g₁ u + (1 * (g₁ u₀ - g₁ u) + (u - u₁) * (0 - g₂ u))) u :=
      hdg.add (((hasDerivAt_id u).sub_const u₁).mul ((hasDerivAt_const u (g₁ u₀)).sub hdg₁))
    exact hdH.congr_deriv (by ring)
  have hcont_g₂ : ContinuousOn g₂ (Icc u₁ u₀) := by
    have hfd_cont : ContinuousOn (fderiv ℝ W) (ball 0 1) :=
      (hW.contDiffOn.of_le (by norm_num)).continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
    have hγ_cont : Continuous γ := by fun_prop
    exact (hfd_cont.comp hγ_cont.continuousOn
      fun u (hu : u ∈ Icc u₁ u₀) ↦ hγ_mem (hu₁.trans_le hu.1)).clm_apply hγ_cont.continuousOn
  have hint_prod : IntervalIntegrable (fun u ↦ (u - u₁) * g₂ u) volume u₁ u₀ :=
    ((continuousOn_id.sub continuousOn_const).mul hcont_g₂).intervalIntegrable_of_Icc hlt.le
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ g₁ u₀) volume u₁ u₀ :=
    intervalIntegrable_const
  have hftc : ∫ u in u₁..u₀, (g₁ u₀ - (u - u₁) * g₂ u) = H u₀ - H u₁ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_H (hint_const.sub hint_prod)
  rw [intervalIntegral.integral_sub hint_const hint_prod,
    intervalIntegral.integral_const, smul_eq_mul,
    show H u₁ = g u₁ by simp [H], show H u₀ = g u₀ by simp [H]] at hftc
  have hid : (u₀ - u₁) * g₁ u₀ = (g u₀ - g u₁) + ∫ u in u₁..u₀, (u - u₁) * g₂ u := by linarith
  have hint_rhs : IntervalIntegrable (fun u : ℝ ↦ B₂ * (u - u₁)) volume u₁ u₀ :=
    Continuous.intervalIntegrable (by fun_prop) u₁ u₀
  have hrem_int : ∫ u in u₁..u₀, B₂ * (u - u₁) = B₂ * ((u₀ - u₁) ^ 2 / 2) := by
    have hd_quad : ∀ u ∈ uIcc u₁ u₀,
        HasDerivAt (fun s : ℝ ↦ B₂ * ((s - u₁) ^ 2 / 2)) (B₂ * (u - u₁)) u := fun u _ ↦ by
      have hd_p : HasDerivAt (fun s : ℝ ↦ B₂ * ((s - u₁) ^ 2 / 2))
          (B₂ * ((2 * (u - u₁) ^ (2 - 1) * 1) / 2)) u :=
        ((((hasDerivAt_id u).sub_const u₁).pow 2).div_const 2).const_mul B₂
      exact hd_p.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_quad hint_rhs]; ring
  have hrem_le : |∫ u in u₁..u₀, (u - u₁) * g₂ u| ≤ B₂ * ((u₀ - u₁) ^ 2 / 2) := by
    have hpt : ∀ u ∈ Ioc u₁ u₀, ‖(u - u₁) * g₂ u‖ ≤ B₂ * (u - u₁) := fun u hu ↦ by
      have hu_pos : 0 < u := hu₁.trans hu.1
      have hγ_le1 : ‖γ u‖ ≤ 1 := by
        rw [norm_smul, hζ, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (by linarith)
      have hg₂_le : |g₂ u| ≤ B₂ := by
        dsimp [g₂]; rw [← inner_gradient_left]
        exact (abs_real_inner_le_norm _ _).trans
          ((mul_le_of_le_one_right (norm_nonneg _) hγ_le1).trans (hsec u (Ioc_subset_Icc_self hu)))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hu.1.le), mul_comm]
      exact mul_le_mul_of_nonneg_right hg₂_le (sub_nonneg.mpr hu.1.le)
    have h1 := intervalIntegral.norm_integral_le_of_norm_le hlt.le
      (Filter.Eventually.of_forall hpt) hint_rhs
    rwa [Real.norm_eq_abs, hrem_int] at h1
  have habs_lhs : (u₀ - u₁) * |W (γ u₀)| = |(u₀ - u₁) * g₁ u₀| := by
    dsimp [g₁]; rw [abs_mul, abs_of_pos (sub_pos.mpr hlt), abs_neg]
  linarith [habs_lhs, congrArg abs hid,
    abs_add_le (g u₀ - g u₁) (∫ u in u₁..u₀, (u - u₁) * g₂ u), hrem_le]

private theorem eulerDeriv_decay_of_radial_holder {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {C₃ : ℝ}
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (ball 0 1))
    (hcont : ContinuousOn U (closedBall 0 1))
    (hB3 : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      |(|U ζ| - |U (r • ζ)|)| ≤ C₃ * (1 - r) ^ α) :
    ∃ C₄ : ℝ, 0 ≤ C₄ ∧ ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      |fderiv ℝ U x x| ≤ C₄ * (1 - ‖x‖) ^ (α - 1) := by
  have hn1 : 1 ≤ n := by omega
  have hC₃ : 0 ≤ C₃ := by
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
    have hb := hB3 (1 / 2) ⟨by norm_num, by norm_num⟩ e₀ (by simp [e₀])
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hb)
      (Real.rpow_pos_of_pos (by norm_num) α)
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).exists_bound_of_continuousOn hcont
  set M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hU_bdd : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, |U y| ≤ M := fun y hy ↦
    (by simpa [Real.norm_eq_abs] using hM₀ y hy : |U y| ≤ M₀).trans (le_max_left _ _)
  set K : ℝ := harmonicSchwarzConst n
  have hK1 : 1 ≤ K := one_le_harmonicSchwarzConst hn1
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  let W : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ fderiv ℝ U x x
  have hW_harm : HarmonicOnNhd W (ball 0 1) := harmonicOnNhd_eulerDeriv hU
  have hW_raw : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      |W x| ≤ K / (1 - ‖x‖) * M * ‖x‖ := fun x hx ↦ by
    have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    have hball_sub : ball x (1 - ‖x‖) ⊆ ball 0 1 := fun y hy ↦ by
      rw [mem_ball_zero_iff]; rw [mem_ball, dist_eq_norm] at hy
      have : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by simpa using norm_add_le x (y - x)
      linarith
    have hgrad := norm_gradient_le_of_harmonicOnNhd_ball hn1 (sub_pos.mpr hx1) (hU.mono hball_sub)
      fun y hy ↦ hU_bdd y (ball_subset_closedBall (hball_sub hy))
    dsimp [W]; rw [← inner_gradient_left]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hgrad (norm_nonneg x))
  set η : ℝ := min (1 / 8) (1 / (32 * K))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le_8 : η ≤ 1 / 8 := min_le_left _ _
  have hη_K : 16 * K * η ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
      (by field_simp [hK_pos.ne']; norm_num)
  set C_in : ℝ := 4 * K * M
  set C₄ : ℝ := 2 * max C_in (4 * C₃ / η)
  refine ⟨C₄, by positivity, fun x hx ↦ ?_⟩
  have hx_lt1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hx_d_pos : 0 < 1 - ‖x‖ := sub_pos.mpr hx_lt1
  have hδ_est : ∀ δ ∈ Ioo (0 : ℝ) 1,
      (1 - ‖x‖) * |W x| ≤ C₄ * (1 - ‖x‖ + δ) ^ α := by
    intro δ hδ
    let Φ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (1 - ‖z‖) / (1 - ‖z‖ + δ) ^ α * |W z|
    have hΦ_bdd : BddAbove (Φ '' ball 0 1) := by
      refine ⟨K * M / δ ^ α, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have hdz : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
      have hzδ_pos : 0 < (1 - ‖z‖ + δ) ^ α := Real.rpow_pos_of_pos (by linarith [hδ.1]) α
      have hwz : |W z| ≤ K / (1 - ‖z‖) * M :=
        (hW_raw z hz).trans (mul_le_of_le_one_right (by positivity) hz1.le)
      dsimp [Φ]
      calc
        (1 - ‖z‖) / (1 - ‖z‖ + δ) ^ α * |W z|
          ≤ (1 - ‖z‖) / (1 - ‖z‖ + δ) ^ α * (K / (1 - ‖z‖) * M) :=
            mul_le_mul_of_nonneg_left hwz (div_nonneg hdz.le hzδ_pos.le)
        _ = K * M / (1 - ‖z‖ + δ) ^ α := by field_simp [hdz.ne']
        _ ≤ K * M / δ ^ α := div_le_div_of_nonneg_left (by positivity)
            (Real.rpow_pos_of_pos hδ.1 α) (Real.rpow_le_rpow hδ.1.le (by linarith) hα.1.le)
    set Rδ : ℝ := sSup (Φ '' ball 0 1)
    have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ ball 0 1 := mem_ball_self one_pos
    have hRδ_nn : 0 ≤ Rδ :=
      (by dsimp [Φ, W]; simp : 0 ≤ Φ 0).trans (le_csSup hΦ_bdd ⟨0, h0_mem, rfl⟩)
    have hΦ_pt : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        Φ z ≤ max C_in (4 * C₃ / η) + (1 / 2) * Rδ := fun z hz ↦ by
      set r := ‖z‖
      have hr1 : r < 1 := mem_ball_zero_iff.mp hz
      set d := 1 - r
      have hd_pos : 0 < d := sub_pos.mpr hr1
      rcases le_or_gt r (3 / 4) with hr_in | hr_out
      · have hwz : |W z| ≤ C_in := by
          have h2 : K / d * M * r ≤ K / (1 / 4) * M * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_left hK_pos.le (by norm_num) (by dsimp [d]; linarith)) hM_nn)
              (by linarith) (norm_nonneg z) (by positivity)
          exact (hW_raw z hz).trans (h2.trans_eq (by dsimp [C_in]; ring))
        have hd_div_le1 : d / (d + δ) ^ α ≤ 1 := by
          have hd_le1 : d ≤ 1 := by dsimp [d]; linarith [norm_nonneg z]
          rcases le_or_gt (d + δ) 1 with hsum_le1 | hsum_gt1
          · have hsum_rpow : d + δ ≤ (d + δ) ^ α := by
              conv_lhs => rw [← Real.rpow_one (d + δ)]
              exact Real.rpow_le_rpow_of_exponent_ge (by linarith [hδ.1]) hsum_le1 hα.2.le
            exact (div_le_one (Real.rpow_pos_of_pos (by linarith [hδ.1]) α)).mpr
              ((by linarith [hδ.1] : d ≤ d + δ).trans hsum_rpow)
          · exact (div_le_one (Real.rpow_pos_of_pos (by linarith [hδ.1]) α)).mpr
              (hd_le1.trans (Real.one_le_rpow hsum_gt1.le hα.1.le))
        have hΦz : Φ z ≤ C_in := by
          dsimp [Φ]; change d / (d + δ) ^ α * |W z| ≤ C_in
          exact (mul_le_mul hd_div_le1 hwz (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have hmax1 : C_in ≤ max C_in (4 * C₃ / η) := le_max_left _ _
        linarith [hRδ_nn]
      · have hr_pos : 0 < r := by linarith
        let ζ : EuclideanSpace ℝ (Fin n) := r⁻¹ • z
        have hζ_norm : ‖ζ‖ = 1 := by
          dsimp [ζ]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
            inv_mul_cancel₀ hr_pos.ne']
        have hz_eq : r • ζ = z := by dsimp [ζ]; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
        set u₀ : ℝ := -Real.log r
        set s_step : ℝ := η * d
        have hs_pos : 0 < s_step := mul_pos hη_pos hd_pos
        have hs_le : s_step ≤ 1 / 32 := by dsimp [s_step, d]; nlinarith [hη_le_8]
        have hexp_s_le : Real.exp s_step ≤ 1 + 2 * s_step := by
          have h_neg := Real.add_one_le_exp (-s_step)
          have h1s_pos : 0 < 1 - s_step := by linarith
          have hexp_inv : Real.exp s_step ≤ (1 - s_step)⁻¹ := by
            rw [show Real.exp s_step = (Real.exp (-s_step))⁻¹ by rw [Real.exp_neg, inv_inv]]
            exact inv_anti₀ h1s_pos (by linarith)
          exact hexp_inv.trans ((inv_le_iff_one_le_mul₀ h1s_pos).mpr (by nlinarith))
        set u₁ : ℝ := u₀ - s_step
        have hexp_u₀ : Real.exp (-u₀) = r := by dsimp [u₀]; rw [neg_neg, Real.exp_log hr_pos]
        have hexp_u₁ : Real.exp (-u₁) = r * Real.exp s_step := by
          dsimp [u₁]; rw [show -(u₀ - s_step) = -u₀ + s_step by ring, Real.exp_add, hexp_u₀]
        have hr_u₁_gt : r < Real.exp (-u₁) := by
          rw [hexp_u₁]; nlinarith [Real.one_lt_exp_iff.mpr hs_pos]
        have hr_u₁_le : Real.exp (-u₁) ≤ 1 - (3 / 4) * d := by
          rw [hexp_u₁]
          have hmul1 : r * Real.exp s_step ≤ r * (1 + 2 * s_step) :=
            mul_le_mul_of_nonneg_left hexp_s_le hr_pos.le
          have hmul2 : r * (1 + 2 * s_step) ≤ 1 - d + 2 * s_step := by
            have : r * s_step ≤ s_step := mul_le_of_le_one_left hs_pos.le hr1.le
            dsimp [d]; linarith
          dsimp [s_step] at hmul2 ⊢; nlinarith [hη_le_8]
        have hr_u₁_lt1 : Real.exp (-u₁) < 1 := by linarith
        have hu₁_pos : 0 < u₁ := by
          have : Real.exp (-u₁) < Real.exp 0 := by simpa using hr_u₁_lt1
          linarith [Real.exp_lt_exp.mp this]
        have hu₁_lt_u₀ : u₁ < u₀ := by dsimp [u₁]; linarith
        have hdδ_pos : 0 < (d + δ) ^ α := Real.rpow_pos_of_pos (by linarith [hδ.1]) α
        set B₂ : ℝ := 16 * K * Rδ * (d + δ) ^ α / d ^ 2
        have hsec : ∀ u ∈ Icc u₁ u₀,
            ‖gradient W (Real.exp (-u) • ζ)‖ ≤ B₂ := fun u hu ↦ by
          set p_u : EuclideanSpace ℝ (Fin n) := Real.exp (-u) • ζ
          have hpu_norm : ‖p_u‖ = Real.exp (-u) := by
            dsimp [p_u]; rw [norm_smul, hζ_norm, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
          have hpu_le : ‖p_u‖ ≤ 1 - (3 / 4) * d := by
            rw [hpu_norm]
            exact (Real.exp_le_exp.mpr (by linarith [hu.1])).trans hr_u₁_le
          have hpu_ge : r ≤ ‖p_u‖ := by
            rw [hpu_norm, ← hexp_u₀]
            exact Real.exp_le_exp.mpr (by linarith [hu.2])
          have hball_pu : ∀ q ∈ ball p_u (d / 4),
              d / 2 < 1 - ‖q‖ ∧ 1 - ‖q‖ < 2 * d ∧ q ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
            fun q hq ↦ by
              rw [mem_ball, dist_eq_norm] at hq
              have hq_ub : ‖q‖ < ‖p_u‖ + d / 4 := by
                have := norm_add_le p_u (q - p_u); simp only [add_sub_cancel] at this; linarith
              have hq_lb : ‖p_u‖ - d / 4 < ‖q‖ := by
                have := norm_sub_norm_le p_u q; rw [norm_sub_rev] at this; linarith
              exact ⟨by linarith, by dsimp [d] at hpu_ge ⊢; linarith,
                mem_ball_zero_iff.mpr (by linarith)⟩
          have hW_ball : ∀ q ∈ ball p_u (d / 4),
              |W q| ≤ 4 * Rδ * (d + δ) ^ α / d := fun q hq ↦ by
            obtain ⟨hdq_lb, hdq_ub, hq_mem⟩ := hball_pu q hq
            set dq := 1 - ‖q‖
            have hdq_pos : 0 < dq := by linarith
            have hdqδ_pos : 0 < (dq + δ) ^ α := Real.rpow_pos_of_pos (by linarith [hδ.1]) α
            have hΦq : dq / (dq + δ) ^ α * |W q| ≤ Rδ := le_csSup hΦ_bdd ⟨q, hq_mem, rfl⟩
            have hw_dq : |W q| ≤ Rδ * ((dq + δ) ^ α / dq) := by
              rw [mul_div_assoc', le_div_iff₀ hdq_pos,
                show |W q| * dq = (dq + δ) ^ α * (dq / (dq + δ) ^ α * |W q|) by
                  field_simp [hdqδ_pos.ne']]
              exact (mul_le_mul_of_nonneg_left hΦq hdqδ_pos.le).trans_eq (mul_comm _ _)
            have hnum_le : (dq + δ) ^ α ≤ 2 * (d + δ) ^ α := by
              have h2α : (2 : ℝ) ^ α ≤ 2 :=
                (Real.rpow_le_rpow_of_exponent_le one_le_two hα.2.le).trans_eq (Real.rpow_one 2)
              calc
                (dq + δ) ^ α ≤ (2 * (d + δ)) ^ α :=
                  Real.rpow_le_rpow (by linarith [hδ.1]) (by linarith [hδ.1]) hα.1.le
                _ = (2 : ℝ) ^ α * (d + δ) ^ α :=
                  Real.mul_rpow zero_le_two (by linarith [hδ.1] : 0 ≤ d + δ)
                _ ≤ 2 * (d + δ) ^ α := mul_le_mul_of_nonneg_right h2α hdδ_pos.le
            have hquot_le : (dq + δ) ^ α / dq ≤ 4 * (d + δ) ^ α / d :=
              (div_le_div₀ (mul_nonneg zero_le_two hdδ_pos.le) hnum_le
                (half_pos hd_pos) hdq_lb.le).trans_eq (by field_simp [hd_pos.ne']; ring)
            exact hw_dq.trans ((mul_le_mul_of_nonneg_left hquot_le hRδ_nn).trans_eq (by ring))
          exact (norm_gradient_le_of_harmonicOnNhd_ball hn1 (by positivity : 0 < d / 4)
            (hW_harm.mono fun q hq ↦ (hball_pu q hq).2.2) hW_ball).trans_eq
            (by dsimp [B₂]; field_simp [hd_pos.ne']; ring)
        have htaylor := second_order_exp_taylor_bound hU hζ_norm hu₁_pos hu₁_lt_u₀ hsec
        rw [show u₀ - u₁ = s_step by dsimp [u₁]; ring, hexp_u₀, hz_eq] at htaylor
        have hrad_diff : |U z - U (Real.exp (-u₁) • ζ)| ≤ 4 * C₃ * d ^ α := by
          rw [← hz_eq]
          exact abs_radial_sub_le_four_mul_of_modulus hα.1 hcont hB3
            (mem_sphere_zero_iff_norm.mpr hζ_norm) hr_pos hr_u₁_gt hr_u₁_lt1
        have hrem_simp : B₂ * (s_step ^ 2 / 2) = 8 * K * η ^ 2 * Rδ * (d + δ) ^ α := by
          dsimp [B₂, s_step]; field_simp [hd_pos.ne']; ring
        have hrem_le2 : 8 * K * η ^ 2 * Rδ * (d + δ) ^ α ≤ η * (1 / 2) * Rδ * (d + δ) ^ α := by
          rw [show 8 * K * η ^ 2 = η * (8 * K * η) by ring]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith [hη_K] : 8 * K * η ≤ 1 / 2) hη_pos.le)
            hRδ_nn) hdδ_pos.le
        have htaylor2 : η * d * |W z| ≤ 4 * C₃ * d ^ α + η * (1 / 2) * Rδ * (d + δ) ^ α := by
          dsimp [s_step] at htaylor; change η * d * |W z| ≤ _ at htaylor; linarith
        have hdiv := div_le_div_of_nonneg_right htaylor2 (mul_pos hη_pos hdδ_pos).le
        have hlhs : η * d * |W z| / (η * (d + δ) ^ α) = Φ z := by
          dsimp [Φ, d, r]; field_simp [hη_pos.ne', hdδ_pos.ne']
        have hrhs : (4 * C₃ * d ^ α + η * (1 / 2) * Rδ * (d + δ) ^ α) / (η * (d + δ) ^ α) =
            (4 * C₃ / η) * (d ^ α / (d + δ) ^ α) + (1 / 2) * Rδ := by
          field_simp [hη_pos.ne', hdδ_pos.ne']
        have hd_ratio : (4 * C₃ / η) * (d ^ α / (d + δ) ^ α) ≤ 4 * C₃ / η :=
          (mul_le_mul_of_nonneg_left
            ((div_le_one hdδ_pos).mpr (Real.rpow_le_rpow hd_pos.le (by linarith [hδ.1]) hα.1.le))
            (by positivity)).trans_eq (mul_one _)
        have hmax_le : 4 * C₃ / η ≤ max C_in (4 * C₃ / η) := le_max_right _ _
        linarith
    have hRδ_self : Rδ ≤ max C_in (4 * C₃ / η) + (1 / 2) * Rδ :=
      csSup_le ⟨_, _, h0_mem, rfl⟩ (by rintro _ ⟨z, hz, rfl⟩; exact hΦ_pt z hz)
    have hΦx : Φ x ≤ C₄ := (le_csSup hΦ_bdd ⟨x, hx, rfl⟩).trans (by dsimp [C₄]; linarith)
    dsimp [Φ] at hΦx
    have hxδ_pos : 0 < (1 - ‖x‖ + δ) ^ α := Real.rpow_pos_of_pos (by linarith [hδ.1]) α
    rw [show (1 - ‖x‖) * |W x| =
      (1 - ‖x‖) / (1 - ‖x‖ + δ) ^ α * |W x| * (1 - ‖x‖ + δ) ^ α by field_simp [hxδ_pos.ne']]
    exact mul_le_mul_of_nonneg_right hΦx hxδ_pos.le
  have htend : Tendsto (fun δ : ℝ ↦ C₄ * (1 - ‖x‖ + δ) ^ α)
      (𝓝[>] 0) (𝓝 (C₄ * (1 - ‖x‖ + 0) ^ α)) :=
    (continuousAt_const.mul ((continuousAt_const.add continuousAt_id).rpow_const
      (Or.inr hα.1.le))).tendsto.mono_left nhdsWithin_le_nhds
  have hlim : (1 - ‖x‖) * |W x| ≤ C₄ * (1 - ‖x‖) ^ α := by
    simpa [add_zero] using ge_of_tendsto htend
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hδ_est)
  exact ((le_div_iff₀' hx_d_pos).mpr hlim).trans_eq
    (by rw [mul_div_assoc, ← Real.rpow_sub_one hx_d_pos.ne' α])

private theorem norm_gradient_le_of_eulerDeriv_decay {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {C₄ : ℝ} (hC₄ : 0 ≤ C₄)
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (ball 0 1))
    (hcont : ContinuousOn U (closedBall 0 1))
    (hW_dec : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      |fderiv ℝ U x x| ≤ C₄ * (1 - ‖x‖) ^ (α - 1)) :
    ∃ C₅ : ℝ, 0 ≤ C₅ ∧ ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖gradient U x‖ ≤ C₅ * (1 - ‖x‖) ^ (α - 1) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).exists_bound_of_continuousOn hcont
  set M : ℝ := max M₀ 0
  have hU_bdd : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, |U y| ≤ M := fun y hy ↦
    (by simpa [Real.norm_eq_abs] using hM₀ y hy : |U y| ≤ M₀).trans (le_max_left _ _)
  set K : ℝ := harmonicSchwarzConst n
  have hK_nn : 0 ≤ K := zero_le_one.trans (one_le_harmonicSchwarzConst hn1)
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2
  let W : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ fderiv ℝ U x x
  have hW_harm : HarmonicOnNhd W (ball 0 1) := harmonicOnNhd_eulerDeriv hU
  have hU_smooth : ContDiffOn ℝ ∞ U (ball 0 1) :=
    hU.analyticOnNhd.contDiffOn isOpen_ball.uniqueDiffOn
  have hgrad_W_rad : ∀ {s : ℝ}, s ∈ Ico (0 : ℝ) 1 →
      ∀ {ζ : EuclideanSpace ℝ (Fin n)}, ‖ζ‖ = 1 →
        ‖gradient W (s • ζ)‖ ≤ 4 * K * C₄ * (1 - s) ^ (α - 2) := fun {s} hs {ζ} hζ ↦ by
    have hds : 0 < (1 - s) / 2 := half_pos (sub_pos.mpr hs.2)
    have hball_sub : ∀ q ∈ ball (s • ζ) ((1 - s) / 2),
        (1 - s) / 2 < 1 - ‖q‖ ∧ q ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := fun q hq ↦ by
      rw [mem_ball, dist_eq_norm] at hq
      have hq_ub : ‖q‖ < s + (1 - s) / 2 := by
        have htri_q : ‖q‖ ≤ s + ‖q - s • ζ‖ := by
          have := norm_add_le (s • ζ) (q - s • ζ)
          rwa [norm_smul, hζ, mul_one, Real.norm_of_nonneg hs.1, add_sub_cancel] at this
        linarith
      exact ⟨by linarith, mem_ball_zero_iff.mpr (by linarith)⟩
    have hW_ball : ∀ q ∈ ball (s • ζ) ((1 - s) / 2),
        |W q| ≤ C₄ * ((1 - s) / 2) ^ (α - 1) := fun q hq ↦
      (hW_dec q (hball_sub q hq).2).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hds (hball_sub q hq).1.le (by linarith [hα.2])) hC₄)
    have hgrad := norm_gradient_le_of_harmonicOnNhd_ball hn1 hds
      (hW_harm.mono fun q hq ↦ (hball_sub q hq).2) hW_ball
    have hrpow_div : ((1 - s) / 2) ^ (α - 1) / ((1 - s) / 2) =
        (2 : ℝ) ^ (2 - α) * (1 - s) ^ (α - 2) := by
      have hsub1 : ((1 - s) / 2) ^ (α - 1) / ((1 - s) / 2) = ((1 - s) / 2) ^ (α - 2) := by
        rw [← Real.rpow_sub_one hds.ne' (α - 1), show α - 1 - 1 = α - 2 by ring]
      rw [hsub1, show (1 - s) / 2 = (1 - s) * (2 : ℝ)⁻¹ by ring,
        Real.mul_rpow (sub_nonneg.mpr hs.2.le) (by norm_num), Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), show -(α - 2) = 2 - α by ring]; ring
    have h2_le_4 : (2 : ℝ) ^ (2 - α) ≤ 4 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [hα.1] : 2 - α ≤ 2)).trans_eq
        (by norm_num)
    exact hgrad.trans (by
      change K / ((1 - s) / 2) * (C₄ * ((1 - s) / 2) ^ (α - 1)) ≤ _
      calc
        K / ((1 - s) / 2) * (C₄ * ((1 - s) / 2) ^ (α - 1))
          = (2 : ℝ) ^ (2 - α) * K * C₄ * (1 - s) ^ (α - 2) := by
            rw [show K / ((1 - s) / 2) * (C₄ * ((1 - s) / 2) ^ (α - 1)) =
              K * C₄ * (((1 - s) / 2) ^ (α - 1) / ((1 - s) / 2)) by ring, hrpow_div]; ring
        _ ≤ 4 * K * C₄ * (1 - s) ^ (α - 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2_le_4 hK_nn) hC₄)
            (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _))
  set C₅ : ℝ := max (2 * K * M) (8 * K * C₄ / (1 - α))
  refine ⟨C₅, by positivity, fun x hx ↦ ?_⟩
  set r := ‖x‖
  have hr1 : r < 1 := mem_ball_zero_iff.mp hx
  have hd_pos : 0 < 1 - r := sub_pos.mpr hr1
  rcases le_or_gt r (1 / 2) with hr_in | hr_out
  · have hball_sub : ball x (1 / 2) ⊆ ball 0 1 := fun y hy ↦ by
      rw [mem_ball_zero_iff]; rw [mem_ball, dist_eq_norm] at hy
      have : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by simpa using norm_add_le x (y - x)
      linarith
    have hgrad := norm_gradient_le_of_harmonicOnNhd_ball hn1 (by norm_num : (0 : ℝ) < 1 / 2)
      (hU.mono hball_sub) fun y hy ↦ hU_bdd y (ball_subset_closedBall (hball_sub hy))
    have h1_le_rpow : 1 ≤ (1 - r) ^ (α - 1) :=
      (Real.one_rpow (α - 1)).symm.trans_le
        (Real.rpow_le_rpow_of_nonpos hd_pos (by linarith [norm_nonneg x] : 1 - r ≤ 1)
          (by linarith [hα.2]))
    calc
      ‖gradient U x‖ ≤ K / (1 / 2) * M := hgrad
      _ = (2 * K * M) * 1 := by ring
      _ ≤ (2 * K * M) * (1 - r) ^ (α - 1) :=
        mul_le_mul_of_nonneg_left h1_le_rpow (by positivity)
      _ ≤ C₅ * (1 - r) ^ (α - 1) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hd_pos.le _)
  · have hr_pos : 0 < r := by linarith
    let ζ : EuclideanSpace ℝ (Fin n) := r⁻¹ • x
    have hζ_norm : ‖ζ‖ = 1 := by
      dsimp [ζ]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
        inv_mul_cancel₀ hr_pos.ne']
    have hx_eq : r • ζ = x := by dsimp [ζ]; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    have hunit_est : ∀ ℓ : EuclideanSpace ℝ (Fin n), ‖ℓ‖ = 1 →
        |fderiv ℝ U x ℓ| ≤ (8 * K * C₄ / (1 - α)) * (1 - r) ^ (α - 1) := fun ℓ hℓ ↦ by
      let φ : ℝ → ℝ := fun s ↦ s * fderiv ℝ U (s • ζ) ℓ
      have hderiv_φ : ∀ s ∈ uIcc 0 r, HasDerivAt φ (fderiv ℝ W (s • ζ) ℓ) s := by
        intro s hs
        rw [uIcc_of_le hr_pos.le] at hs
        have hs_mem : s • ζ ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
          rw [mem_ball_zero_iff, norm_smul, hζ_norm, mul_one, Real.norm_of_nonneg hs.1]
          exact hs.2.trans_lt hr1
        have hU_cd : ContDiffAt ℝ ∞ U (s • ζ) :=
          hU_smooth.contDiffAt (isOpen_ball.mem_nhds hs_mem)
        have hfdU_diff : DifferentiableAt ℝ (fderiv ℝ U) (s • ζ) :=
          (hU_cd.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
        let v_ℓ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ fderiv ℝ U z ℓ
        have hv_diff : DifferentiableAt ℝ v_ℓ (s • ζ) :=
          hfdU_diff.clm_apply (differentiableAt_const ℓ)
        have hd_smul : HasDerivAt (fun t : ℝ ↦ t • ζ) ζ s :=
          ((hasDerivAt_id s).smul_const ζ).congr_deriv (one_smul ℝ ζ)
        have hd_v : HasDerivAt (fun t : ℝ ↦ v_ℓ (t • ζ)) (fderiv ℝ v_ℓ (s • ζ) ζ) s :=
          HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ ↦ t • ζ) (l := v_ℓ) s
            hv_diff.hasFDerivAt hd_smul
        have hd_prod : HasDerivAt φ (1 * v_ℓ (s • ζ) + s * fderiv ℝ v_ℓ (s • ζ) ζ) s :=
          (hasDerivAt_id s).mul hd_v
        have hW_fderiv : fderiv ℝ W (s • ζ) ℓ =
            fderiv ℝ U (s • ζ) ℓ + s * fderiv ℝ (fun z ↦ fderiv ℝ U z ℓ) (s • ζ) ζ := by
          have hd_W : HasFDerivAt W
              (((fderiv ℝ (fderiv ℝ U) (s • ζ)).flip (s • ζ)) + fderiv ℝ U (s • ζ)) (s • ζ) :=
            (hfdU_diff.hasFDerivAt.clm_apply (hasFDerivAt_id (s • ζ))).congr_fderiv
              (by ext u; simp [add_comm])
          rw [hd_W.fderiv, add_apply, ContinuousLinearMap.flip_apply, map_smul, smul_eq_mul,
            add_comm, ← TauCeti.fderiv_clm_apply_const_apply hfdU_diff]
          have hsym : fderiv ℝ (fun z ↦ fderiv ℝ U z ζ) (s • ζ) ℓ =
              fderiv ℝ (fun z ↦ fderiv ℝ U z ℓ) (s • ζ) ζ := by
            rw [TauCeti.fderiv_clm_apply_const_apply hfdU_diff,
              TauCeti.fderiv_clm_apply_const_apply hfdU_diff,
              (hU_cd.isSymmSndFDerivAt (by simp)).eq ℓ ζ]
          rw [hsym]
        exact hd_prod.congr_deriv (by rw [one_mul, hW_fderiv])
      have hcont_dφ : ContinuousOn (fun s ↦ fderiv ℝ W (s • ζ) ℓ) (Icc 0 r) := by
        refine (hW_harm.fderiv_apply ℓ).contDiffOn.continuousOn.comp (by fun_prop)
          fun s (hs : s ∈ Icc 0 r) ↦ ?_
        rw [mem_ball_zero_iff, norm_smul, hζ_norm, mul_one, Real.norm_of_nonneg hs.1]
        exact hs.2.trans_lt hr1
      have hint_dφ : IntervalIntegrable (fun s ↦ fderiv ℝ W (s • ζ) ℓ) volume 0 r :=
        hcont_dφ.intervalIntegrable_of_Icc hr_pos.le
      have hftc : r * fderiv ℝ U x ℓ = ∫ s in (0 : ℝ)..r, fderiv ℝ W (s • ζ) ℓ := by
        simpa [φ, hx_eq] using
          (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_φ hint_dφ).symm
      have hpt : ∀ s ∈ Ioc 0 r,
          ‖fderiv ℝ W (s • ζ) ℓ‖ ≤ 4 * K * C₄ * (1 - s) ^ (α - 2) := fun s hs ↦ by
        rw [Real.norm_eq_abs, ← inner_gradient_left]
        exact (abs_real_inner_le_norm _ _).trans
          ((by rw [hℓ, mul_one] : ‖gradient W (s • ζ)‖ * ‖ℓ‖ = ‖gradient W (s • ζ)‖).le.trans
            (hgrad_W_rad ⟨hs.1.le, hs.2.trans_lt hr1⟩ hζ_norm))
      have hzero_notMem : (0 : ℝ) ∉ uIcc (1 - r) 1 := by
        rw [uIcc_of_le (by linarith), mem_Icc]; intro h0; linarith [h0.1]
      have hint_rhs : IntervalIntegrable
          (fun s : ℝ ↦ 4 * K * C₄ * (1 - s) ^ (α - 2)) volume 0 r := by
        have hi0 : IntervalIntegrable (fun u : ℝ ↦ 4 * K * C₄ * u ^ (α - 2)) volume (1 - r) 1 :=
          (intervalIntegral.intervalIntegrable_rpow (Or.inr hzero_notMem)).const_mul _
        have hi1 := hi0.symm.comp_sub_left 1
        rwa [sub_self, sub_sub_cancel] at hi1
      have hint_val : (∫ s in (0 : ℝ)..r, 4 * K * C₄ * (1 - s) ^ (α - 2)) ≤
          (4 * K * C₄ / (1 - α)) * (1 - r) ^ (α - 1) := by
        have hcomp := intervalIntegral.integral_comp_sub_left
          (fun u ↦ 4 * K * C₄ * u ^ (α - 2)) 1 (a := 0) (b := r)
        rw [sub_zero] at hcomp
        have hrpow_eval : ∫ u in (1 - r)..1, u ^ (α - 2) =
            (1 - (1 - r) ^ (α - 1)) / (α - 1) := by
          rw [integral_rpow (Or.inr ⟨by linarith [hα.2], hzero_notMem⟩),
            show α - 2 + 1 = α - 1 by ring, Real.one_rpow]
        rw [hcomp, intervalIntegral.integral_const_mul, hrpow_eval]
        have hrew : 4 * K * C₄ * ((1 - (1 - r) ^ (α - 1)) / (α - 1)) =
            (4 * K * C₄ / (1 - α)) * ((1 - r) ^ (α - 1) - 1) := by
          have hne1 : α - 1 ≠ 0 := by linarith [hα.2]
          field_simp [hne1, h1α_pos.ne']; ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_left (sub_le_self ((1 - r) ^ (α - 1)) zero_le_one)
          (by positivity)
      have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le hr_pos.le
        (Filter.Eventually.of_forall hpt) hint_rhs
      rw [← hftc, Real.norm_eq_abs, abs_mul, abs_of_pos hr_pos] at hnorm_int
      have hr_prod : r * |fderiv ℝ U x ℓ| ≤ (4 * K * C₄ / (1 - α)) * (1 - r) ^ (α - 1) :=
        hnorm_int.trans hint_val
      have h12 : (1 / 2 : ℝ) * |fderiv ℝ U x ℓ| ≤ r * |fderiv ℝ U x ℓ| :=
        mul_le_mul_of_nonneg_right hr_out.le (abs_nonneg _)
      calc
        |fderiv ℝ U x ℓ| = 2 * ((1 / 2 : ℝ) * |fderiv ℝ U x ℓ|) := by ring
        _ ≤ 2 * ((4 * K * C₄ / (1 - α)) * (1 - r) ^ (α - 1)) :=
            mul_le_mul_of_nonneg_left (h12.trans hr_prod) zero_le_two
        _ = (8 * K * C₄ / (1 - α)) * (1 - r) ^ (α - 1) := by ring
    refine (?_ : ‖gradient U x‖ ≤ (8 * K * C₄ / (1 - α)) * (1 - r) ^ (α - 1)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hd_pos.le _))
    set g := gradient U x
    rcases eq_or_ne g 0 with hg0 | hg_ne
    · rw [hg0, norm_zero]; positivity
    · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
      let ℓ : EuclideanSpace ℝ (Fin n) := ‖g‖⁻¹ • g
      have hℓ : ‖ℓ‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg_pos.le), inv_mul_cancel₀ hg_pos.ne']
      have hinner : fderiv ℝ U x ℓ = ‖g‖ := by
        rw [← inner_gradient_left, show gradient U x = g from rfl]
        simp only [ℓ, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hg_pos.ne']
      simpa [hinner, abs_of_pos hg_pos] using hunit_est ℓ hℓ

/-! ### Unit-ball Gehring–Martio contour estimate and Pavlović equivalences -/

private theorem abs_sub_ball_le_of_norm_gradient_le {n : ℕ}
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {C₅ : ℝ} (hC₅ : 0 ≤ C₅)
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ 1 U (ball 0 1))
    (hgrad : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖gradient U z‖ ≤ C₅ * (1 - ‖z‖) ^ (α - 1))
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball 0 1) (hy : y ∈ ball 0 1) :
    |U x - U y| ≤ (2 / α + 1) * C₅ * ‖x - y‖ ^ α := by
  rcases eq_or_ne x y with rfl | hne
  · simp [Real.zero_rpow hα.1.ne']
  set d : ℝ := ‖x - y‖
  have hd_pos : 0 < d := norm_sub_pos_iff.mpr hne
  set ρ : ℝ := max 0 (1 - d)
  have hρ_nn : 0 ≤ ρ := le_max_left _ _
  have hρ_lt1 : ρ < 1 := max_lt one_pos (by linarith)
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ_lt1
  have h1ρ_le_d : 1 - ρ ≤ d := by have : 1 - d ≤ ρ := le_max_right _ _; linarith
  have hrad_seg : ∀ {z : EuclideanSpace ℝ (Fin n)}, z ∈ ball 0 1 →
      |U z - U (ρ • z)| ≤ (C₅ / α) * d ^ α := fun {z} hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    let g_z : ℝ → ℝ := fun t ↦ fderiv ℝ U (t • z) z
    have htz_mem : ∀ t ∈ Icc ρ 1, t • z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := fun t ht ↦ by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hρ_nn.trans ht.1)]
      exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt hz1
    have hderiv_z : ∀ t ∈ uIcc ρ 1, HasDerivAt (fun s ↦ U (s • z)) (g_z t) t := by
      intro t ht; rw [uIcc_of_le hρ_lt1.le] at ht
      have hdiff : DifferentiableAt ℝ U (t • z) :=
        (hf.differentiableOn one_ne_zero _ (htz_mem t ht)).differentiableAt
          (isOpen_ball.mem_nhds (htz_mem t ht))
      exact hdiff.hasFDerivAt.comp_hasDerivAt t
        (((hasDerivAt_id t).smul_const z).congr_deriv (one_smul ℝ z))
    have hint_gz : IntervalIntegrable g_z volume ρ 1 :=
      (((hf.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).comp (by fun_prop)
        htz_mem).clm_apply continuousOn_const).intervalIntegrable_of_Icc hρ_lt1.le
    have hftc : U z - U (ρ • z) = ∫ t in ρ..1, g_z t := by
      simpa [one_smul] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_z hint_gz).symm
    have hgz_int_Ioo : IntegrableOn (fun t ↦ ‖g_z t‖) (Ioo ρ 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hρ_lt1.le).mp hint_gz).norm
    have hrhs_iv : IntervalIntegrable (fun t : ℝ ↦ C₅ * (1 - t) ^ (α - 1)) volume ρ 1 := by
      have hi0 : IntervalIntegrable (fun u : ℝ ↦ C₅ * u ^ (α - 1)) volume 0 (1 - ρ) :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith [hα.1])).const_mul C₅
      have hi1 := hi0.symm.comp_sub_left 1
      rwa [sub_sub_cancel, sub_zero] at hi1
    have hrhs_int_Ioo : IntegrableOn (fun t : ℝ ↦ C₅ * (1 - t) ^ (α - 1)) (Ioo ρ 1) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hρ_lt1.le).mp hrhs_iv
    have hpt_Ioo : ∀ t ∈ Ioo ρ 1, ‖g_z t‖ ≤ C₅ * (1 - t) ^ (α - 1) := fun t ht ↦ by
      have htz_norm_le : ‖t • z‖ ≤ t := by
        rw [norm_smul, Real.norm_of_nonneg (hρ_nn.trans ht.1.le)]
        exact mul_le_of_le_one_right (hρ_nn.trans ht.1.le) hz1.le
      have hrpow_le : (1 - ‖t • z‖) ^ (α - 1) ≤ (1 - t) ^ (α - 1) :=
        Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ht.2) (by linarith) (by linarith [hα.2])
      rw [Real.norm_eq_abs]; dsimp [g_z]; rw [← inner_gradient_left]
      exact (abs_real_inner_le_norm _ _).trans
        (((mul_le_of_le_one_right (norm_nonneg _) hz1.le).trans
          (hgrad (t • z) (htz_mem t (Ioo_subset_Icc_self ht)))).trans
          (mul_le_mul_of_nonneg_left hrpow_le hC₅))
    have hrhs_eval : ∫ t in Ioo ρ 1, C₅ * (1 - t) ^ (α - 1) = (C₅ / α) * (1 - ρ) ^ α := by
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun u ↦ C₅ * u ^ (α - 1)) 1 (a := ρ) (b := 1)
      rw [sub_self] at hcomp
      have hrpow_eval : ∫ u in (0 : ℝ)..(1 - ρ), u ^ (α - 1) = (1 - ρ) ^ α / α := by
        rw [integral_rpow (Or.inl (by linarith [hα.1])), sub_add_cancel,
          Real.zero_rpow hα.1.ne', sub_zero]
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρ_lt1.le,
        hcomp, intervalIntegral.integral_const_mul, hrpow_eval]
      ring
    calc
      |U z - U (ρ • z)| = ‖∫ t in Ioo ρ 1, g_z t‖ := by
          rw [hftc, Real.norm_eq_abs, intervalIntegral.integral_of_le hρ_lt1.le,
            integral_Ioc_eq_integral_Ioo]
      _ ≤ ∫ t in Ioo ρ 1, ‖g_z t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioo ρ 1, C₅ * (1 - t) ^ (α - 1) :=
          setIntegral_mono_on hgz_int_Ioo hrhs_int_Ioo measurableSet_Ioo hpt_Ioo
      _ = (C₅ / α) * (1 - ρ) ^ α := hrhs_eval
      _ ≤ (C₅ / α) * d ^ α :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h1ρ_pos.le h1ρ_le_d hα.1.le)
            (div_nonneg hC₅ hα.1.le)
  have hmid_seg : |U (ρ • x) - U (ρ • y)| ≤ C₅ * d ^ α := by
    rcases le_or_gt 1 d with hd1 | hd_lt1
    · rw [show ρ = 0 from max_eq_left (by linarith), zero_smul, zero_smul, sub_self, abs_zero]
      exact mul_nonneg hC₅ (Real.rpow_nonneg hd_pos.le α)
    · have hρ_eq : ρ = 1 - d := max_eq_right (by linarith)
      have hcb_sub : closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 - d) ⊆ ball 0 1 :=
        closedBall_subset_ball (by linarith)
      have hf_diff : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 - d),
          DifferentiableAt ℝ U z := fun z hz ↦
        (hf.differentiableOn one_ne_zero z (hcb_sub hz)).differentiableAt
          (isOpen_ball.mem_nhds (hcb_sub hz))
      have hf_bound : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 - d),
          ‖fderiv ℝ U z‖ ≤ C₅ * d ^ (α - 1) := fun z hz ↦ by
        rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
        exact (hgrad z (hcb_sub hz)).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hd_pos
            (by linarith [mem_closedBall_zero_iff.mp hz]) (by linarith [hα.2])) hC₅)
      have hρx : ρ • x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 - d) := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hρ_nn, ← hρ_eq]
        exact mul_le_of_le_one_right hρ_nn (mem_ball_zero_iff.mp hx).le
      have hρy : ρ • y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 - d) := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hρ_nn, ← hρ_eq]
        exact mul_le_of_le_one_right hρ_nn (mem_ball_zero_iff.mp hy).le
      have hconv_cb : Convex ℝ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 - d)) :=
        convex_closedBall 0 (1 - d)
      have hmv := hconv_cb.norm_image_sub_le_of_norm_fderiv_le hf_diff hf_bound hρy hρx
      rw [Real.norm_eq_abs, ← smul_sub, norm_smul, Real.norm_of_nonneg hρ_nn] at hmv
      have hd_rpow_mul : d ^ (α - 1) * d = d ^ α := by
        rw [← Real.rpow_add_one hd_pos.ne', sub_add_cancel]
      exact hmv.trans ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hd_pos.le hρ_lt1.le)
        (mul_nonneg hC₅ (Real.rpow_nonneg hd_pos.le _))).trans_eq
        (by rw [mul_assoc, hd_rpow_mul]))
  have htri : |U x - U y| ≤
      |U x - U (ρ • x)| + |U (ρ • x) - U (ρ • y)| + |U y - U (ρ • y)| :=
    (abs_sub_le (U x) (U (ρ • x)) (U y)).trans
      ((add_le_add_right (abs_sub_le _ (U (ρ • y)) _) _).trans_eq
        (by rw [abs_sub_comm (U (ρ • y)) (U y)]; ring))
  exact htri.trans ((add_le_add (add_le_add (hrad_seg hx) hmid_seg) (hrad_seg hy)).trans_eq
    (by ring))

/-- **Radial modulus Hölder continuity implies global interior Hölder continuity on the unit
ball**: for `1 ≤ n` and `α ∈ (0, 1)`, if `U` is harmonic on `ball 0 1` in `ℝⁿ`, continuous on
`closedBall 0 1`, and `|U|` satisfies the radial `α`-Hölder condition along every radius of
`ball 0 1`, then `U` is `α`-Hölder on `ball 0 1`. -/
theorem pavlovic_unitBall_holder_of_radial_modulus {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (ball 0 1))
    (hcont : ContinuousOn U (closedBall 0 1))
    (hB3 : ∃ C₃ : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1, ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      |(|U ζ| - |U (r • ζ)|)| ≤ C₃ * (1 - r) ^ α) :
    ∃ C₁ : ℝ, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ y ∈ ball 0 1,
      |U x - U y| ≤ C₁ * ‖x - y‖ ^ α := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · exact holder_ball_fin_one hα hU
  · obtain ⟨C₃, hC₃⟩ := hB3
    obtain ⟨C₄, hC₄_nn, hC₄⟩ := eulerDeriv_decay_of_radial_holder hn2 hα hU hcont hC₃
    obtain ⟨C₅, hC₅_nn, hC₅⟩ := norm_gradient_le_of_eulerDeriv_decay hn2 hα hC₄_nn hU hcont hC₄
    exact ⟨(2 / α + 1) * C₅, fun _ hx _ hy ↦
      abs_sub_ball_le_of_norm_gradient_le hα hC₅_nn (hU.contDiffOn.of_le (by norm_num)) hC₅ hx hy⟩

/-- **Boundary modulus Hölder continuity implies global interior Hölder continuity on the unit
ball**: for `1 ≤ n` and `α ∈ (0, 1)`, if `U` is harmonic on `ball 0 1` in `ℝⁿ`, continuous on
`closedBall 0 1`, and `|U|` is `α`-Hölder on `sphere 0 1`, then `U` is `α`-Hölder on `ball 0 1`. -/
theorem pavlovic_unitBall_holder_of_boundary_modulus {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (ball 0 1))
    (hcont : ContinuousOn U (closedBall 0 1))
    (hB2 : ∃ C₂ : ℝ, ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ η ∈ sphere 0 1,
      |(|U ζ| - |U η|)| ≤ C₂ * ‖ζ - η‖ ^ α) :
    ∃ C₁ : ℝ, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ y ∈ ball 0 1,
      |U x - U y| ≤ C₁ * ‖x - y‖ ^ α :=
  pavlovic_unitBall_holder_of_radial_modulus hn hα hU hcont
    (pavlovic_unitBall_radial_modulus_of_boundary_modulus hn hα hU hcont hB2)

/-- **Radial modulus Hölder continuity implies boundary modulus Hölder continuity on the unit
ball**: for `1 ≤ n` and `α ∈ (0, 1)`, if `U` is harmonic on `ball 0 1` in `ℝⁿ`, continuous on
`closedBall 0 1`, and `|U|` satisfies the radial `α`-Hölder condition along every radius of
`ball 0 1`, then `|U|` is `α`-Hölder on `sphere 0 1`. -/
theorem pavlovic_unitBall_boundary_modulus_of_radial_modulus {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (ball 0 1))
    (hcont : ContinuousOn U (closedBall 0 1))
    (hB3 : ∃ C₃ : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1, ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      |(|U ζ| - |U (r • ζ)|)| ≤ C₃ * (1 - r) ^ α) :
    ∃ C₂ : ℝ, ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ η ∈ sphere 0 1,
      |(|U ζ| - |U η|)| ≤ C₂ * ‖ζ - η‖ ^ α :=
  pavlovic_unitBall_boundary_modulus_of_holder hcont
    (pavlovic_unitBall_holder_of_radial_modulus hn hα hU hcont hB3)

/-! ### Pairwise and combined Pavlović equivalences -/

/-- **Pavlović equivalence `(B1) ↔ (B2)` on the unit ball**: for `1 ≤ n`, `α ∈ (0, 1)`, and any
real-valued harmonic function `U` on `ball 0 1` continuous on `closedBall 0 1`, interior `α`-Hölder
continuity of `U` on `ball 0 1` is equivalent to `α`-Hölder continuity of `|U|` on `sphere 0 1`. -/
theorem pavlovic_unitBall_holder_iff_boundary_modulus {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (ball 0 1))
    (hcont : ContinuousOn U (closedBall 0 1)) :
    (∃ C₁ : ℝ, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ y ∈ ball 0 1,
      |U x - U y| ≤ C₁ * ‖x - y‖ ^ α) ↔
    (∃ C₂ : ℝ, ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ η ∈ sphere 0 1,
      |(|U ζ| - |U η|)| ≤ C₂ * ‖ζ - η‖ ^ α) :=
  ⟨pavlovic_unitBall_boundary_modulus_of_holder hcont,
    pavlovic_unitBall_holder_of_boundary_modulus hn hα hU hcont⟩

/-- **Pavlović equivalence `(B1) ↔ (B3)` on the unit ball**: for `1 ≤ n`, `α ∈ (0, 1)`, and any
real-valued harmonic function `U` on `ball 0 1` continuous on `closedBall 0 1`, interior `α`-Hölder
continuity of `U` on `ball 0 1` is equivalent to radial `α`-Hölder continuity of `|U|` along every
radius of `ball 0 1`. -/
theorem pavlovic_unitBall_holder_iff_radial_modulus {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (ball 0 1))
    (hcont : ContinuousOn U (closedBall 0 1)) :
    (∃ C₁ : ℝ, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ y ∈ ball 0 1,
      |U x - U y| ≤ C₁ * ‖x - y‖ ^ α) ↔
    (∃ C₃ : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1, ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      |(|U ζ| - |U (r • ζ)|)| ≤ C₃ * (1 - r) ^ α) :=
  ⟨pavlovic_unitBall_radial_modulus_of_holder hcont,
    pavlovic_unitBall_holder_of_radial_modulus hn hα hU hcont⟩

/-- **Pavlović equivalence `(B2) ↔ (B3)` on the unit ball**: for `1 ≤ n`, `α ∈ (0, 1)`, and any
real-valued harmonic function `U` on `ball 0 1` continuous on `closedBall 0 1`, `α`-Hölder
continuity of `|U|` on `sphere 0 1` is equivalent to radial `α`-Hölder continuity of `|U|` along
every radius of `ball 0 1`. -/
theorem pavlovic_unitBall_boundary_modulus_iff_radial_modulus {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (ball 0 1))
    (hcont : ContinuousOn U (closedBall 0 1)) :
    (∃ C₂ : ℝ, ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ η ∈ sphere 0 1,
      |(|U ζ| - |U η|)| ≤ C₂ * ‖ζ - η‖ ^ α) ↔
    (∃ C₃ : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1, ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      |(|U ζ| - |U (r • ζ)|)| ≤ C₃ * (1 - r) ^ α) :=
  ⟨pavlovic_unitBall_radial_modulus_of_boundary_modulus hn hα hU hcont,
    pavlovic_unitBall_boundary_modulus_of_radial_modulus hn hα hU hcont⟩

/-- **Pavlović's unit-ball Hölder equivalence**: for `1 ≤ n`, `α ∈ (0, 1)`, and any real-valued
harmonic function `U` on the Euclidean unit ball `ball 0 1 ⊆ ℝⁿ` that is continuous on
`closedBall 0 1`, the interior `α`-Hölder condition `(B1)`, the boundary modulus `α`-Hölder
condition `(B2)`, and the radial modulus `α`-Hölder condition `(B3)` are mutually equivalent. -/
theorem pavlovic_unitBall_holder_equivalences {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : HarmonicOnNhd U (ball 0 1))
    (hcont : ContinuousOn U (closedBall 0 1)) :
    ((∃ C₁ : ℝ, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ y ∈ ball 0 1,
        |U x - U y| ≤ C₁ * ‖x - y‖ ^ α) ↔
      (∃ C₂ : ℝ, ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ η ∈ sphere 0 1,
        |(|U ζ| - |U η|)| ≤ C₂ * ‖ζ - η‖ ^ α)) ∧
    ((∃ C₂ : ℝ, ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ η ∈ sphere 0 1,
        |(|U ζ| - |U η|)| ≤ C₂ * ‖ζ - η‖ ^ α) ↔
      (∃ C₃ : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1, ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        |(|U ζ| - |U (r • ζ)|)| ≤ C₃ * (1 - r) ^ α)) ∧
    ((∃ C₁ : ℝ, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ y ∈ ball 0 1,
        |U x - U y| ≤ C₁ * ‖x - y‖ ^ α) ↔
      (∃ C₃ : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1, ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        |(|U ζ| - |U (r • ζ)|)| ≤ C₃ * (1 - r) ^ α)) :=
  ⟨pavlovic_unitBall_holder_iff_boundary_modulus hn hα hU hcont,
    pavlovic_unitBall_boundary_modulus_iff_radial_modulus hn hα hU hcont,
    pavlovic_unitBall_holder_iff_radial_modulus hn hα hU hcont⟩

/-! ### Joint intended-domain non-vacuity witness (`unitBallCoordWitness`) -/

/-- Coordinate harmonic witness `x ↦ lastCoord x` on `EuclideanSpace ℝ (Fin n)` (equal to `xₙ` for
`1 ≤ n` and `0` for `n = 0`), providing an explicit non-constant harmonic function on `ball 0 1`
(`1 ≤ n`) continuous on `closedBall 0 1` and inhabiting `(B1)`, `(B2)`, and `(B3)`. -/
def unitBallCoordWitness (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  lastCoord x

/-- Defining formula for `unitBallCoordWitness`. -/
theorem unitBallCoordWitness_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    unitBallCoordWitness n x = lastCoord x := by
  rw [unitBallCoordWitness]

/-- Evaluation simp lemma for `unitBallCoordWitness`. -/
@[simp, grind =]
theorem unitBallCoordWitness_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    unitBallCoordWitness n x = lastCoord x := by
  rw [unitBallCoordWitness]

/-- **Joint intended-domain non-vacuity verification for Pavlović's unit-ball proposition**:
for every dimension `1 ≤ n` and every exponent `α ∈ (0, 1)`, `unitBallCoordWitness n` is a
non-constant real-valued harmonic function on `ball 0 1`, continuous on `closedBall 0 1`, that
simultaneously satisfies the interior `α`-Hölder condition `(B1)`, the boundary modulus `α`-Hölder
condition `(B2)`, and the radial modulus `α`-Hölder condition `(B3)`. -/
theorem joint_nonvacuity_unitBallCoordWitness {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let U := unitBallCoordWitness n
    HarmonicOnNhd U (ball 0 1) ∧
    ContinuousOn U (closedBall 0 1) ∧
    (∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∃ y ∈ ball 0 1, U x ≠ U y) ∧
    (∃ C₁ : ℝ, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ y ∈ ball 0 1,
      |U x - U y| ≤ C₁ * ‖x - y‖ ^ α) ∧
    (∃ C₂ : ℝ, ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ η ∈ sphere 0 1,
      |(|U ζ| - |U η|)| ≤ C₂ * ‖ζ - η‖ ^ α) ∧
    (∃ C₃ : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1, ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      |(|U ζ| - |U (r • ζ)|)| ≤ C₃ * (1 - r) ^ α) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ (lastBasisVec n)
  have hU_eq : unitBallCoordWitness n = L := by
    ext x; simp [L, inner_lastBasisVec_left hn]
  have hharm : HarmonicOnNhd (unitBallCoordWitness n) (ball 0 1) := by
    rw [hU_eq]; intro x _
    refine ⟨L.contDiff.contDiffAt, Eventually.of_forall fun y ↦ ?_⟩
    change Laplacian.laplacian (⇑L) y = 0
    rw [TauCeti.laplacian_eq_traceL]
    have hf1 : fderiv ℝ (⇑L) = Function.const _ L := funext fun _ ↦ L.fderiv
    rw [hf1, fderiv_const]; simp
  have hcont : ContinuousOn (unitBallCoordWitness n) (closedBall 0 1) :=
    (continuous_lastCoord (n := n)).continuousOn.congr fun x _ ↦
      (unitBallCoordWitness_apply n x).symm
  have hnonconst : ∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∃ y ∈ ball 0 1, unitBallCoordWitness n x ≠ unitBallCoordWitness n y := by
    refine ⟨0, mem_ball_self one_pos, (1 / 2 : ℝ) • lastBasisVec n, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, norm_lastBasisVec hn, mul_one,
        Real.norm_of_nonneg (by norm_num)]
      norm_num
    · simp [lastBasisVec_def, hn]
  have hB1 : ∃ C₁ : ℝ, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ y ∈ ball 0 1,
      |unitBallCoordWitness n x - unitBallCoordWitness n y| ≤ C₁ * ‖x - y‖ ^ α := by
    refine ⟨(2 : ℝ) ^ (1 - α), fun x hx y hy ↦ ?_⟩
    rcases eq_or_ne x y with rfl | hne
    · simp [Real.zero_rpow hα.1.ne']
    set d := ‖x - y‖
    have hd_pos : 0 < d := norm_sub_pos_iff.mpr hne
    have hd_lt2 : d < 2 :=
      (norm_sub_le x y).trans_lt (by linarith [mem_ball_zero_iff.mp hx, mem_ball_zero_iff.mp hy])
    have hcoord : |unitBallCoordWitness n x - unitBallCoordWitness n y| ≤ d := by
      simpa [d, lastCoord_sub] using abs_lastCoord_le_norm (x - y)
    have hd_pow : d = d ^ (1 - α) * d ^ α := by
      rw [← Real.rpow_add hd_pos, sub_add_cancel, Real.rpow_one]
    exact hcoord.trans ((le_of_eq hd_pow).trans
      (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hd_pos.le hd_lt2.le (sub_nonneg.mpr hα.2.le))
        (Real.rpow_nonneg hd_pos.le α)))
  exact ⟨hharm, hcont, hnonconst, hB1,
    pavlovic_unitBall_boundary_modulus_of_holder hcont hB1,
    pavlovic_unitBall_radial_modulus_of_holder hcont hB1⟩

end Papers.arxiv_2501_15315
