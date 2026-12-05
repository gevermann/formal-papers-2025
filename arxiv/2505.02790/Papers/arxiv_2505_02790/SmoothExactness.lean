module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Di Marco, Gianluca Somma, Davide
   Vittone, "A note on the diameter of small sub-Riemannian balls", arXiv:2505.02790,
   https://arxiv.org/abs/2505.02790, DOI: https://doi.org/10.1515/agms-2025-0037. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02790.HamiltonianFlowBounds

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Smooth Exactness, Linear Approximation, and Uniform Limit Charts

This module proves the smooth Hamiltonian exactness identity (`smooth_exactness_identity`), the
inverse-function-theorem linear approximation estimate for Hamiltonian flows
(`approx_and_lip_of_hamFlow`), and the uniform `C¹` limit calibration theorem
(`c1_calibration_chart_of_approx_flows`) for `arXiv:2505.02790`.

## Main declarations

- `Papers.arxiv_2505_02790.hamiltonian_eq_half_of_flow`
- `Papers.arxiv_2505_02790.smooth_exactness_identity`
- `Papers.arxiv_2505_02790.hc_half_lt_refl_nnnorm_inv`
- `Papers.arxiv_2505_02790.hasFDerivAt_smooth_chart`
- `Papers.arxiv_2505_02790.approx_and_lip_of_hamFlow`
- `Papers.arxiv_2505_02790.c1_calibration_chart_of_approx_flows`

## Source correspondence

- `QUINQUIES.tex:275-320` (`Appendix A`, repair of `Lemma \ref{lem_esistenzacalibrazione}`)
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Set TauCeti
open scoped ContDiff NNReal Real Topology

namespace Papers.arxiv_2505_02790

section SmoothExactness

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

omit [FiniteDimensional ℝ E'] in
/-- Conservation of the sub-Riemannian Hamiltonian `H = 1 / 2` along a `C¹` normal flow. -/
theorem hamiltonian_eq_half_of_flow {m : ℕ} {X : Fin m → (ℝ × E') → (ℝ × E')}
    (hX : ∀ i, ContDiff ℝ 1 (X i))
    {Q : (ℝ × E') → (ℝ × E')} {Λ : (ℝ × E') → ((ℝ × E') →L[ℝ] ℝ)} {σ : ℝ} (hσ : 0 < σ)
    (hQd : ∀ u ∈ ball (0 : ℝ × E') σ,
      HasDerivAt (fun s ↦ Q (s, u.2)) (∑ i : Fin m, Λ u (X i (Q u)) • X i (Q u)) u.1)
    (hΛd : ∀ u ∈ ball (0 : ℝ × E') σ,
      HasDerivAt (fun s ↦ Λ (s, u.2))
        (-∑ i : Fin m, Λ u (X i (Q u)) • (Λ u).comp (fderiv ℝ (X i) (Q u))) u.1)
    (hH0 : ∀ x' ∈ ball (0 : E') σ, subRiemannianHamiltonian X (Q (0, x')) (Λ (0, x')) = 1 / 2) :
    ∀ u ∈ ball (0 : ℝ × E') σ, subRiemannianHamiltonian X (Q u) (Λ u) = 1 / 2 := by
  intro u hu
  have hu_norm : ‖u‖ < σ := mem_ball_zero_iff.mp hu
  have hx' : u.2 ∈ ball (0 : E') σ := mem_ball_zero_iff.mpr ((norm_snd_le u).trans_lt hu_norm)
  have hu1_abs : |u.1| < σ := by
    rw [← Real.norm_eq_abs]; exact (norm_fst_le u).trans_lt hu_norm
  have hext : IsNormalSubRiemannianExtremalOn X
      (fun s ↦ Q (s, u.2)) (fun s ↦ Λ (s, u.2)) (Ioo (-σ) σ) := by
    intro s hs
    have hsu : (s, u.2) ∈ ball (0 : ℝ × E') σ := by
      rw [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs]
      exact max_lt (abs_lt.mpr hs) ((norm_snd_le u).trans_lt hu_norm)
    refine ⟨(hQd (s, u.2) hsu).differentiableAt, (hΛd (s, u.2) hsu).differentiableAt,
      fun i ↦ (hX i).differentiable_one.differentiableAt, (hQd (s, u.2) hsu).deriv, fun w ↦ ?_⟩
    rw [(hΛd (s, u.2) hsu).deriv]
    simp [neg_apply, sum_apply, smul_apply, comp_apply, smul_eq_mul]
  let Hfun : ℝ → ℝ := fun s ↦ subRiemannianHamiltonian X (Q (s, u.2)) (Λ (s, u.2))
  have hconst : Hfun u.1 = Hfun 0 :=
    (convex_Ioo (-σ) σ).is_const_of_fderivWithin_eq_zero (f := Hfun)
      (fun s hs ↦ (hext.hasDerivAt_subRiemannianHamiltonian_zero hs).differentiableAt
        |>.differentiableWithinAt)
      (fun s hs ↦ by
        rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt hs)
          (hext.hasDerivAt_subRiemannianHamiltonian_zero hs).differentiableAt,
          (hext.hasDerivAt_subRiemannianHamiltonian_zero hs).hasFDerivAt.fderiv]
        simp)
      (abs_lt.mp hu1_abs) ⟨by linarith, hσ⟩
  exact hconst.trans (hH0 u.2 hx')

omit [FiniteDimensional ℝ E'] in
/-- Core smooth exactness identity: along a `C²` normal Hamiltonian flow `(Q, Λ)` with constant
Hamiltonian `1 / 2` and initial condition `Q(0, x') = (0, x')`, `Λ(0, x') (0, w) = 0`, the pullback
of `Λ` by `Q` equals `dt`, i.e., `Λ u (DQ_u v) = v.1`. -/
theorem smooth_exactness_identity {m : ℕ} {X : Fin m → (ℝ × E') → (ℝ × E')}
    (hX : ∀ i, ContDiff ℝ 1 (X i))
    {Q : (ℝ × E') → (ℝ × E')} {Λ : (ℝ × E') → ((ℝ × E') →L[ℝ] ℝ)} {σ : ℝ} (hσ : 0 < σ)
    (hQ2 : ContDiffOn ℝ 2 Q (ball 0 σ))
    (hΛ1 : ContDiffOn ℝ 1 Λ (ball 0 σ))
    (hQd : ∀ u ∈ ball (0 : ℝ × E') σ,
      HasDerivAt (fun s ↦ Q (s, u.2)) (∑ i : Fin m, Λ u (X i (Q u)) • X i (Q u)) u.1)
    (hΛd : ∀ u ∈ ball (0 : ℝ × E') σ,
      HasDerivAt (fun s ↦ Λ (s, u.2))
        (-∑ i : Fin m, Λ u (X i (Q u)) • (Λ u).comp (fderiv ℝ (X i) (Q u))) u.1)
    (hH : ∀ u ∈ ball (0 : ℝ × E') σ, subRiemannianHamiltonian X (Q u) (Λ u) = 1 / 2)
    (hQ0 : ∀ x' ∈ ball (0 : E') σ, Q (0, x') = (0, x'))
    (hΛ0 : ∀ x' ∈ ball (0 : E') σ, ∀ w : E', Λ (0, x') (0, w) = 0) :
    ∀ u ∈ ball (0 : ℝ × E') σ, ∀ v : ℝ × E', Λ u (fderiv ℝ Q u v) = v.1 := by
  have hQ_dt : ∀ u ∈ ball (0 : ℝ × E') σ,
      fderiv ℝ Q u (1, 0) = ∑ i : Fin m, Λ u (X i (Q u)) • X i (Q u) := fun u hu ↦ by
    have hQd_u := (hQ2.differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds hu)
    exact (hQd_u.hasFDerivAt.comp_hasDerivAt u.1
      ((hasDerivAt_id u.1).prodMk (hasDerivAt_const u.1 u.2))).unique (hQd u hu)
  have h_time : ∀ u ∈ ball (0 : ℝ × E') σ, Λ u (fderiv ℝ Q u (1, 0)) = 1 := fun u hu ↦ by
    rw [hQ_dt u hu, map_sum]
    have hsum : ∑ i : Fin m, Λ u (Λ u (X i (Q u)) • X i (Q u)) =
        2 * subRiemannianHamiltonian X (Q u) (Λ u) := by
      simp only [subRiemannianHamiltonian_apply, map_smul, smul_eq_mul, sq]; ring
    rw [hsum, hH u hu]; norm_num
  have h_space : ∀ u ∈ ball (0 : ℝ × E') σ, ∀ w : E', Λ u (fderiv ℝ Q u (0, w)) = 0 := by
    rintro ⟨t, x'⟩ hu w
    have hx' : x' ∈ ball (0 : E') σ :=
      mem_ball_zero_iff.mpr ((norm_snd_le (t, x')).trans_lt (mem_ball_zero_iff.mp hu))
    have ht_abs : |t| < σ := by
      rw [← Real.norm_eq_abs]; exact (norm_fst_le (t, x')).trans_lt (mem_ball_zero_iff.mp hu)
    have hmem : ∀ s ∈ Ioo (-σ) σ, (s, x') ∈ ball (0 : ℝ × E') σ := fun s hs ↦ by
      rw [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs]
      exact max_lt (abs_lt.mpr hs) (mem_ball_zero_iff.mp hx')
    let ψ : ℝ → ℝ := fun s ↦ Λ (s, x') (fderiv ℝ Q (s, x') (0, w))
    have hψ0 : ψ 0 = 0 := by
      have hQd0 := (hQ2.differentiableOn (by norm_num)).differentiableAt
        (isOpen_ball.mem_nhds (hmem 0 ⟨by linarith, hσ⟩))
      have hslice := hQd0.hasFDerivAt.comp x'
        ((hasFDerivAt_const (0 : ℝ) x').prodMk (hasFDerivAt_id x'))
      have hslice_eq : (fun y' : E' ↦ Q (0, y')) =ᶠ[𝓝 x'] (fun y' : E' ↦ ((0 : ℝ), y')) := by
        filter_upwards [isOpen_ball.mem_nhds hx'] with y' hy'; exact hQ0 y' hy'
      have hcomp_eq : (fderiv ℝ Q (0, x')).comp (inr ℝ ℝ E') = inr ℝ ℝ E' :=
        hslice.unique (((hasFDerivAt_const (0 : ℝ) x').prodMk
          (hasFDerivAt_id x')).congr_of_eventuallyEq hslice_eq)
      have hval : fderiv ℝ Q (0, x') (0, w) = (0, w) := by
        simpa [inr_apply] using DFunLike.congr_fun hcomp_eq w
      simp only [ψ, hval]; exact hΛ0 x' hx' w
    have hψ_deriv : ∀ s ∈ Ioo (-σ) σ, HasDerivAt ψ 0 s := fun s hs ↦ by
      let u' : ℝ × E' := (s, x')
      have hu' : u' ∈ ball (0 : ℝ × E') σ := hmem s hs
      have hnhds : ball (0 : ℝ × E') σ ∈ 𝓝 u' := isOpen_ball.mem_nhds hu'
      have hQ_fderiv : ∀ᶠ y in 𝓝 u', HasFDerivAt Q (fderiv ℝ Q y) y := by
        filter_upwards [hnhds] with y hy
        exact ((hQ2.differentiableOn (by norm_num)).differentiableAt
          (isOpen_ball.mem_nhds hy)).hasFDerivAt
      have hDQ_diff : DifferentiableAt ℝ (fderiv ℝ Q) u' :=
        ((hQ2.fderiv_of_isOpen isOpen_ball (m := (1 : ℕ∞ω)) (by norm_num)).differentiableOn
          one_ne_zero).differentiableAt hnhds
      have hsymm := second_derivative_symmetric_of_eventually hQ_fderiv hDQ_diff.hasFDerivAt
        (1, 0) (0, w)
      have hDQw_deriv : HasDerivAt (fun r : ℝ ↦ fderiv ℝ Q (r, x') (0, w))
          (fderiv ℝ (fderiv ℝ Q) u' (1, 0) (0, w)) s := by
        have hDQ_slice := hDQ_diff.hasFDerivAt.comp_hasDerivAt s
          ((hasDerivAt_id s).prodMk (hasDerivAt_const s x'))
        exact (hDQ_slice.clm_apply (hasDerivAt_const s (0, w))).congr_deriv (by simp)
      have hF_deriv1 : HasFDerivAt (fun v : ℝ × E' ↦ fderiv ℝ Q v (1, 0))
          ((ContinuousLinearMap.apply ℝ (ℝ × E') (1, 0)).comp (fderiv ℝ (fderiv ℝ Q) u')) u' := by
        change HasFDerivAt ((ContinuousLinearMap.apply ℝ (ℝ × E') (1, 0)) ∘ fderiv ℝ Q) _ u'
        exact (ContinuousLinearMap.apply ℝ (ℝ × E') (1, 0)).hasFDerivAt.comp u'
          hDQ_diff.hasFDerivAt
      have hF_eq : (fun v : ℝ × E' ↦ fderiv ℝ Q v (1, 0)) =ᶠ[𝓝 u']
          (fun v : ℝ × E' ↦ ∑ i : Fin m, Λ v (X i (Q v)) • X i (Q v)) := by
        filter_upwards [hnhds] with v hv; exact hQ_dt v hv
      have hQ_diff := (hQ2.differentiableOn (by norm_num)).differentiableAt hnhds
      have hΛ_diff := (hΛ1.differentiableOn one_ne_zero).differentiableAt hnhds
      let a : Fin m → (ℝ × E') → ℝ := fun i v ↦ Λ v (X i (Q v))
      have ha_diff : ∀ i, DifferentiableAt ℝ (a i) u' := fun i ↦
        hΛ_diff.clm_apply (((hX i).differentiable_one.differentiableAt).comp u' hQ_diff)
      have hXQ_diff : ∀ i, DifferentiableAt ℝ (fun v ↦ X i (Q v)) u' := fun i ↦
        ((hX i).differentiable_one.differentiableAt).comp u' hQ_diff
      have hF_eq_deriv :
          (ContinuousLinearMap.apply ℝ (ℝ × E') (1, 0)).comp (fderiv ℝ (fderiv ℝ Q) u') =
            ∑ i : Fin m, (a i u' • fderiv ℝ (fun v ↦ X i (Q v)) u' +
              (fderiv ℝ (a i) u').smulRight (X i (Q u'))) :=
        (hF_deriv1.congr_of_eventuallyEq hF_eq.symm).unique
          (HasFDerivAt.fun_sum fun i _ ↦ (ha_diff i).hasFDerivAt.smul (hXQ_diff i).hasFDerivAt)
      have hRHS : fderiv ℝ (fderiv ℝ Q) u' (0, w) (1, 0) =
          ∑ i : Fin m, (a i u' • fderiv ℝ (X i) (Q u') (fderiv ℝ Q u' (0, w)) +
            fderiv ℝ (a i) u' (0, w) • X i (Q u')) := by
        have hcongr := DFunLike.congr_fun hF_eq_deriv (0, w)
        simp only [comp_apply, apply_apply, sum_apply, add_apply, smul_apply, smulRight_apply]
          at hcongr
        rw [hcongr]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hc := (((hX i).differentiable_one.differentiableAt).hasFDerivAt.comp u'
          hQ_diff.hasFDerivAt).fderiv
        have hchain : fderiv ℝ (fun v ↦ X i (Q v)) u' (0, w) =
            fderiv ℝ (X i) (Q u') (fderiv ℝ Q u' (0, w)) := by
          simpa only [Function.comp_def, comp_apply] using DFunLike.congr_fun hc (0, w)
        rw [hchain]
      have hH_const : (fun v : ℝ × E' ↦ (1 / 2 : ℝ) * ∑ i : Fin m, (a i v) ^ 2) =ᶠ[𝓝 u']
          fun _ ↦ (1 / 2 : ℝ) := by
        filter_upwards [hnhds] with v hv
        simpa only [subRiemannianHamiltonian_apply, a] using hH v hv
      have hH_fderiv2 : HasFDerivAt (fun v : ℝ × E' ↦ (1 / 2 : ℝ) * ∑ i : Fin m, (a i v) ^ 2)
          ((1 / 2 : ℝ) • ∑ i : Fin m, (2 * a i u') • fderiv ℝ (a i) u') u' := by
        refine (HasFDerivAt.fun_sum fun i _ ↦ ?_).const_mul (1 / 2 : ℝ)
        have hsq := (ha_diff i).hasFDerivAt.mul (ha_diff i).hasFDerivAt
        convert hsq using 1
        · funext v; simp [sq, Pi.mul_apply]
        · apply ContinuousLinearMap.ext; intro v; simp; ring
      have hsum_da : ∑ i : Fin m, a i u' * fderiv ℝ (a i) u' (0, w) = 0 := by
        have h0 := DFunLike.congr_fun
          (((hasFDerivAt_const (1 / 2 : ℝ) u').congr_of_eventuallyEq hH_const).unique hH_fderiv2)
          (0, w)
        simp only [zero_apply, smul_apply, sum_apply, smul_eq_mul] at h0
        have hsimp : (1 / 2 : ℝ) * ∑ i : Fin m, 2 * a i u' * fderiv ℝ (a i) u' (0, w) =
            ∑ i : Fin m, a i u' * fderiv ℝ (a i) u' (0, w) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        linarith
      refine ((hΛd u' hu').clm_apply hDQw_deriv).congr_deriv ?_
      rw [hsymm, hRHS, map_sum]
      simp only [neg_apply, sum_apply, smul_apply, comp_apply, smul_eq_mul, map_add, map_smul,
        Finset.sum_add_distrib]
      have hcomm : ∑ i : Fin m, fderiv ℝ (a i) u' (0, w) * Λ u' (X i (Q u')) = 0 := by
        simpa only [a, mul_comm] using hsum_da
      linarith
    have hconst : ψ t = ψ 0 :=
      (convex_Ioo (-σ) σ).is_const_of_fderivWithin_eq_zero (f := ψ)
        (fun s hs ↦ (hψ_deriv s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt hs)
            (hψ_deriv s hs).differentiableAt, (hψ_deriv s hs).hasFDerivAt.fderiv]
          simp)
        (abs_lt.mp ht_abs) ⟨by linarith, hσ⟩
    simpa only [ψ, hψ0] using hconst
  intro u hu v
  have hv : v = v.1 • (1, (0 : E')) + (0, v.2) := by ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_add, map_smul, h_time u hu, h_space u hu v.2]
  simp

omit [FiniteDimensional ℝ E'] in
/-- Contraction parameter bound `(1 / 2) < ‖id‖⁻¹` for `ApproximatesLinearOn`. -/
theorem hc_half_lt_refl_nnnorm_inv :
    Subsingleton (ℝ × E') ∨
      (1 / 2 : ℝ≥0) < ‖((ContinuousLinearEquiv.refl ℝ (ℝ × E')).symm :
        (ℝ × E') →L[ℝ] (ℝ × E'))‖₊⁻¹ := Or.inr (by
  have _ : Nontrivial (ℝ × E') := ⟨(0, 0), (1, 0), by simp⟩
  change (1 / 2 : ℝ≥0) < ‖ContinuousLinearMap.id ℝ (ℝ × E')‖₊⁻¹
  rw [ContinuousLinearMap.nnNorm_id]
  norm_num)

/-- Ball of radius `σ / 4` sits in the inverse-chart target of a `1 / 2`-linear approximation. -/
theorem ball_quarter_subset_target_of_approx
    {Q : (ℝ × E') → (ℝ × E')} {σ : ℝ} (hσ : 0 < σ) (hQ0 : Q 0 = 0)
    (hApprox : ApproximatesLinearOn Q
      ((ContinuousLinearEquiv.refl ℝ (ℝ × E') : (ℝ × E') →L[ℝ] (ℝ × E'))) (ball 0 σ) (1 / 2)) :
    ball (0 : ℝ × E') (σ / 4) ⊆
      (hApprox.toOpenPartialHomeomorph Q (ball 0 σ)
        hc_half_lt_refl_nnnorm_inv isOpen_ball).target :=
  by
  have _ : Nontrivial (ℝ × E') := ⟨(0, 0), (1, 0), by simp⟩
  have hN : ‖((ContinuousLinearEquiv.refl ℝ (ℝ × E')).symm : (ℝ × E') →L[ℝ] (ℝ × E'))‖₊ = 1 := by
    change ‖ContinuousLinearMap.id ℝ (ℝ × E')‖₊ = 1
    exact ContinuousLinearMap.nnNorm_id
  have hcb := hApprox.closedBall_subset_target hc_half_lt_refl_nnnorm_inv isOpen_ball
    (b := (0 : ℝ × E')) (ε := σ / 2) (by linarith) (closedBall_subset_ball (half_lt_self hσ))
  rw [hQ0, hN] at hcb
  have hcb' : closedBall (0 : ℝ × E') (σ / 4) ⊆
      (hApprox.toOpenPartialHomeomorph Q (ball 0 σ)
        hc_half_lt_refl_nnnorm_inv isOpen_ball).target := by
    convert hcb using 2
    simp only [inv_one, NNReal.coe_one, NNReal.coe_div, NNReal.coe_ofNat]
    ring
  exact ball_subset_closedBall.trans hcb'

omit [FiniteDimensional ℝ E'] in
/-- Antilipschitz bound `dist u v ≤ 2 * dist (Q u) (Q v)` for `1 / 2`-linear approximations. -/
theorem antilipschitz_of_approx_half {Q : (ℝ × E') → (ℝ × E')} {σ : ℝ}
    (hApprox : ApproximatesLinearOn Q
      ((ContinuousLinearEquiv.refl ℝ (ℝ × E') : (ℝ × E') →L[ℝ] (ℝ × E'))) (ball 0 σ) (1 / 2))
    {u v : ℝ × E'} (hu : u ∈ ball (0 : ℝ × E') σ) (hv : v ∈ ball (0 : ℝ × E') σ) :
    dist u v ≤ 2 * dist (Q u) (Q v) := by
  have ha := hApprox u hu v hv
  change ‖Q u - Q v - (u - v)‖ ≤ ((1 / 2 : ℝ≥0) : ℝ) * ‖u - v‖ at ha
  rw [dist_eq_norm, dist_eq_norm]
  have htri : ‖u - v‖ - ‖Q u - Q v‖ ≤ ‖Q u - Q v - (u - v)‖ := by
    rw [norm_sub_rev (Q u - Q v) (u - v)]; exact norm_sub_norm_le (u - v) (Q u - Q v)
  norm_num at ha; linarith

/-- Fréchet derivative formula `D(x ↦ (e⁻¹ x).1)_x = Λ (e⁻¹ x)` from smooth exactness. -/
theorem hasFDerivAt_smooth_chart
    {Q : (ℝ × E') → (ℝ × E')} {Λ : (ℝ × E') → ((ℝ × E') →L[ℝ] ℝ)} {σ : ℝ} (hσ : 0 < σ)
    (hQ_diff : ∀ u ∈ ball (0 : ℝ × E') σ, DifferentiableAt ℝ Q u)
    (hQ0 : Q 0 = 0)
    (hApprox : ApproximatesLinearOn Q
      ((ContinuousLinearEquiv.refl ℝ (ℝ × E') : (ℝ × E') →L[ℝ] (ℝ × E'))) (ball 0 σ) (1 / 2))
    (hExact : ∀ u ∈ ball (0 : ℝ × E') σ, ∀ v : ℝ × E', Λ u (fderiv ℝ Q u v) = v.1) :
    let e := hApprox.toOpenPartialHomeomorph Q (ball 0 σ) hc_half_lt_refl_nnnorm_inv isOpen_ball
    ∀ x ∈ ball (0 : ℝ × E') (σ / 4),
      HasFDerivAt (fun y ↦ (e.symm y).1) (Λ (e.symm x)) x := by
  intro e x hx
  have hx_targ : x ∈ e.target := ball_quarter_subset_target_of_approx hσ hQ0 hApprox hx
  let u := e.symm x
  have hu : u ∈ ball (0 : ℝ × E') σ := e.map_target hx_targ
  have hL_bound : ∀ v : ℝ × E', (1 / 2 : ℝ) * ‖v‖ ≤ ‖fderiv ℝ Q u v‖ := fun v ↦ by
    have hdiff : HasFDerivAt
        (Q - ⇑(ContinuousLinearEquiv.refl ℝ (ℝ × E') : (ℝ × E') →L[ℝ] (ℝ × E')))
        (fderiv ℝ Q u - ContinuousLinearMap.id ℝ (ℝ × E')) u :=
      (hQ_diff u hu).hasFDerivAt.sub (hasFDerivAt_id u)
    have hnorm_le : ‖fderiv ℝ Q u - ContinuousLinearMap.id ℝ (ℝ × E')‖ ≤ (1 / 2 : ℝ) := by
      rw [← hdiff.fderiv]
      simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
        norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hu) hApprox.lipschitzOnWith
    have h1 : ‖fderiv ℝ Q u v - v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
      have := (fderiv ℝ Q u - ContinuousLinearMap.id ℝ (ℝ × E')).le_opNorm v
      simpa only [sub_apply, id_apply] using
        this.trans (mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg v))
    have htri : ‖v‖ - ‖fderiv ℝ Q u v‖ ≤ ‖fderiv ℝ Q u v - v‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le v (fderiv ℝ Q u v)
    linarith
  have hL_inj : Function.Injective (fderiv ℝ Q u) := fun v₁ v₂ hEq ↦ by
    have hle := hL_bound (v₁ - v₂)
    rw [map_sub, hEq, sub_self, norm_zero] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
  let eL : (ℝ × E') ≃L[ℝ] (ℝ × E') :=
    (LinearEquiv.ofBijective (fderiv ℝ Q u).toLinearMap
      ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩).toContinuousLinearEquiv
  have heL_coe : (eL : (ℝ × E') →L[ℝ] (ℝ × E')) = fderiv ℝ Q u := by
    apply ContinuousLinearMap.ext; intro v; rfl
  have he_symm_deriv : HasFDerivAt e.symm (eL.symm : (ℝ × E') →L[ℝ] (ℝ × E')) x := by
    refine HasFDerivAt.of_local_left_inverse
      (e.continuousOn_invFun.continuousAt (e.open_target.mem_nhds hx_targ))
      (heL_coe ▸ (hQ_diff u hu).hasFDerivAt) ?_
    filter_upwards [e.open_target.mem_nhds hx_targ] with y hy; exact e.right_inv hy
  have hf_deriv := (fst ℝ ℝ E').hasFDerivAt.comp x he_symm_deriv
  have hcomp_eq : (fst ℝ ℝ E').comp (eL.symm : (ℝ × E') →L[ℝ] (ℝ × E')) = Λ u := by
    apply ContinuousLinearMap.ext; intro w
    have h1 := hExact u hu (eL.symm w)
    have h2 : fderiv ℝ Q u (eL.symm w) = w := by rw [← heL_coe]; exact eL.apply_symm_apply w
    rw [h2] at h1
    change (eL.symm w).1 = Λ u w
    exact h1.symm
  rwa [hcomp_eq] at hf_deriv

/-- Uniform `ApproximatesLinearOn` and Lipschitz estimate for cutoff Hamiltonian flows. -/
theorem approx_and_lip_of_hamFlow
    {V : ((ℝ × E') × ((ℝ × E') →L[ℝ] ℝ)) → ((ℝ × E') × ((ℝ × E') →L[ℝ] ℝ))}
    {K_V : ℝ≥0} {M_H L_c r_s ρ_t σ₀ : ℝ}
    (hV_bdd : ∀ z, ‖V z‖ ≤ M_H) (hV_lip : LipschitzWith K_V V)
    (hσ₀_pos : 0 < σ₀) (hσ₀_rs : σ₀ ≤ r_s) (_hL_c0 : 0 ≤ L_c)
    {z₀ : (ℝ × E') × ((ℝ × E') →L[ℝ] ℝ)}
    {c : E' → ℝ} (hc_lip : ∀ x₁' ∈ closedBall (0 : E') r_s, ∀ x₂' ∈ closedBall (0 : E') r_s,
      |c x₁' - c x₂'| ≤ L_c * dist x₁' x₂')
    (hVz0 : ‖(V z₀).1 - (1, (0 : E'))‖ ≤ 1 / 8)
    (hρ_K : (K_V : ℝ) * ρ_t ≤ 1 / 8)
    (hA_σ : (K_V : ℝ) * max 1 L_c * Real.exp ((K_V : ℝ) * r_s) * σ₀ ≤ 1 / 4)
    (hZ_ball : ∀ u ∈ closedBall (0 : ℝ × E') σ₀,
      ODE.globalSolution V hV_lip ((0, u.2), c u.2 • fst ℝ ℝ E') u.1 ∈ ball z₀ ρ_t) :
    let Z := fun u : ℝ × E' ↦ ODE.globalSolution V hV_lip ((0, u.2), c u.2 • fst ℝ ℝ E') u.1
    ApproximatesLinearOn (fun u ↦ (Z u).1)
      ((ContinuousLinearEquiv.refl ℝ (ℝ × E') : (ℝ × E') →L[ℝ] (ℝ × E'))) (ball 0 σ₀) (1 / 2) ∧
    ∀ u ∈ ball (0 : ℝ × E') σ₀, ∀ v ∈ ball (0 : ℝ × E') σ₀,
      dist (Z u) (Z v) ≤ (M_H + max 1 L_c * Real.exp ((K_V : ℝ) * r_s)) * dist u v := by
  intro Z
  have hfstL : ‖fst ℝ ℝ E'‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [ContinuousLinearMap.coe_fst', Real.norm_eq_abs, one_mul]; exact norm_fst_le v
  have hinit_lip : ∀ u v : ℝ × E', u ∈ closedBall (0 : ℝ × E') σ₀ →
      v ∈ closedBall (0 : ℝ × E') σ₀ →
      dist (((0 : ℝ), u.2), c u.2 • fst ℝ ℝ E') (((0 : ℝ), v.2), c v.2 • fst ℝ ℝ E') ≤
        max 1 L_c * ‖u.2 - v.2‖ := fun u v hu hv ↦ by
    have hu2 : u.2 ∈ closedBall (0 : E') r_s :=
      mem_closedBall_zero_iff.mpr
        ((norm_snd_le u).trans ((mem_closedBall_zero_iff.mp hu).trans hσ₀_rs))
    have hv2 : v.2 ∈ closedBall (0 : E') r_s :=
      mem_closedBall_zero_iff.mpr
        ((norm_snd_le v).trans ((mem_closedBall_zero_iff.mp hv).trans hσ₀_rs))
    rw [Prod.dist_eq]
    refine max_le ?_ ?_
    · rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
      exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left 1 L_c)
    · rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
      calc |c u.2 - c v.2| * ‖fst ℝ ℝ E'‖ ≤ (L_c * dist u.2 v.2) * 1 :=
            mul_le_mul (hc_lip u.2 hu2 v.2 hv2) hfstL (norm_nonneg _) (by positivity)
        _ = L_c * ‖u.2 - v.2‖ := by rw [mul_one, dist_eq_norm]
        _ ≤ max 1 L_c * ‖u.2 - v.2‖ :=
            mul_le_mul_of_nonneg_right (le_max_right 1 L_c) (norm_nonneg _)
  constructor
  · intro u hu v hv
    have hu_cb := ball_subset_closedBall hu
    have hv_cb := ball_subset_closedBall hv
    have hsplit : (Z u).1 - (Z v).1 - (u - v) =
        ((Z (u.1, u.2)).1 - (Z (v.1, u.2)).1 - (u.1 - v.1, (0 : E'))) +
          (((Z (v.1, u.2)).1 - (0, u.2)) - ((Z (v.1, v.2)).1 - (0, v.2))) := by
      ext <;> simp <;> abel
    change ‖(Z u).1 - (Z v).1 - (u - v)‖ ≤ ((1 / 2 : ℝ≥0) : ℝ) * ‖u - v‖
    rw [hsplit]
    have hu1_norm : |u.1| ≤ σ₀ := by
      rw [← Real.norm_eq_abs]; exact (norm_fst_le u).trans (mem_closedBall_zero_iff.mp hu_cb)
    have hv1_norm : |v.1| ≤ σ₀ := by
      rw [← Real.norm_eq_abs]; exact (norm_fst_le v).trans (mem_closedBall_zero_iff.mp hv_cb)
    have hu1 : u.1 ∈ Icc (-σ₀) σ₀ := abs_le.mp hu1_norm
    have hv1 : v.1 ∈ Icc (-σ₀) σ₀ := abs_le.mp hv1_norm
    have hT1 : ‖(Z (u.1, u.2)).1 - (Z (v.1, u.2)).1 - (u.1 - v.1, (0 : E'))‖ ≤
        (1 / 4 : ℝ) * ‖u - v‖ := by
      let γ : ℝ → ℝ × E' := fun s ↦ (Z (s, u.2)).1 - (s, 0)
      have hγ_eq : γ u.1 - γ v.1 = (Z (u.1, u.2)).1 - (Z (v.1, u.2)).1 - (u.1 - v.1, (0 : E')) := by
        ext
        · simp [γ]; ring
        · simp [γ]
      rw [← hγ_eq]
      have hγ_deriv : ∀ s ∈ Icc (-σ₀) σ₀,
          HasDerivWithinAt γ ((V (Z (s, u.2))).1 - (1, 0)) (Icc (-σ₀) σ₀) s := fun s _ ↦ by
        have hd : HasDerivAt (fun τ : ℝ ↦ (Z (τ, u.2)).1) (V (Z (s, u.2))).1 s :=
          (fst ℝ (ℝ × E') ((ℝ × E') →L[ℝ] ℝ)).hasFDerivAt.comp_hasDerivAt s
            (ODE.hasDerivAt_globalSolution V hV_lip ((0, u.2), c u.2 • fst ℝ ℝ E') s)
        exact (hd.sub ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : E')))).hasDerivWithinAt
      have hγ_bound : ∀ s ∈ Icc (-σ₀) σ₀, ‖(V (Z (s, u.2))).1 - (1, (0 : E'))‖ ≤ 1 / 4 :=
        fun s hs ↦ by
        have hsu : (s, u.2) ∈ closedBall (0 : ℝ × E') σ₀ := by
          rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs]
          exact max_le (abs_le.mpr hs) ((norm_snd_le u).trans (mem_closedBall_zero_iff.mp hu_cb))
        have hZdist : dist (Z (s, u.2)) z₀ ≤ ρ_t := (mem_ball.mp (hZ_ball (s, u.2) hsu)).le
        calc ‖(V (Z (s, u.2))).1 - (1, (0 : E'))‖
            = ‖((V (Z (s, u.2))).1 - (V z₀).1) + ((V z₀).1 - (1, (0 : E')))‖ := by
              rw [sub_add_sub_cancel]
          _ ≤ ‖(V (Z (s, u.2))).1 - (V z₀).1‖ + ‖(V z₀).1 - (1, (0 : E'))‖ := norm_add_le _ _
          _ ≤ (K_V : ℝ) * dist (Z (s, u.2)) z₀ + 1 / 8 :=
              add_le_add ((norm_fst_le (V (Z (s, u.2)) - V z₀)).trans
                (by simpa only [dist_eq_norm] using hV_lip.dist_le_mul (Z (s, u.2)) z₀)) hVz0
          _ ≤ (K_V : ℝ) * ρ_t + 1 / 8 := by gcongr
          _ ≤ 1 / 4 := by linarith
      exact ((convex_Icc (-σ₀) σ₀).norm_image_sub_le_of_norm_hasDerivWithin_le
        hγ_deriv hγ_bound hv1 hu1).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le (u - v)) (by norm_num))
    have hT2 : ‖((Z (v.1, u.2)).1 - (0, u.2)) - ((Z (v.1, v.2)).1 - (0, v.2))‖ ≤
        (1 / 4 : ℝ) * ‖u - v‖ := by
      let g : ℝ → ((ℝ × E') × ((ℝ × E') →L[ℝ] ℝ)) :=
        fun s ↦ (Z (s, u.2) - Z (0, u.2)) - (Z (s, v.2) - Z (0, v.2))
      have hg_fst : (g v.1).1 = ((Z (v.1, u.2)).1 - (0, u.2)) - ((Z (v.1, v.2)).1 - (0, v.2)) := by
        simp [g, Z, ODE.globalSolution_zero]
      have hg_deriv : ∀ s ∈ Icc (-σ₀) σ₀,
          HasDerivWithinAt g (V (Z (s, u.2)) - V (Z (s, v.2))) (Icc (-σ₀) σ₀) s := fun s _ ↦ by
        have hdu : HasDerivAt (fun τ : ℝ ↦ Z (τ, u.2) - Z (0, u.2)) (V (Z (s, u.2))) s := by
          simpa only [sub_zero] using
            (ODE.hasDerivAt_globalSolution V hV_lip ((0, u.2), c u.2 • fst ℝ ℝ E') s).fun_sub
              (hasDerivAt_const s (Z (0, u.2)))
        have hdv : HasDerivAt (fun τ : ℝ ↦ Z (τ, v.2) - Z (0, v.2)) (V (Z (s, v.2))) s := by
          simpa only [sub_zero] using
            (ODE.hasDerivAt_globalSolution V hV_lip ((0, v.2), c v.2 • fst ℝ ℝ E') s).fun_sub
              (hasDerivAt_const s (Z (0, v.2)))
        exact (hdu.fun_sub hdv).hasDerivWithinAt
      have hg_bound : ∀ s ∈ Icc (-σ₀) σ₀,
          ‖V (Z (s, u.2)) - V (Z (s, v.2))‖ ≤
            (K_V : ℝ) * max 1 L_c * Real.exp ((K_V : ℝ) * r_s) * ‖u.2 - v.2‖ := fun s hs ↦ by
        have hs_abs : |s| ≤ r_s := (abs_le.mpr hs).trans hσ₀_rs
        calc ‖V (Z (s, u.2)) - V (Z (s, v.2))‖
            ≤ (K_V : ℝ) * dist (Z (s, u.2)) (Z (s, v.2)) := by
              simpa only [dist_eq_norm] using hV_lip.dist_le_mul _ _
          _ ≤ (K_V : ℝ) * ((max 1 L_c * ‖u.2 - v.2‖) * Real.exp ((K_V : ℝ) * r_s)) := by
              gcongr
              exact (ODE.dist_globalSolution_le _ _ _ _ s).trans <| by
                gcongr; exact hinit_lip u v hu_cb hv_cb
          _ = (K_V : ℝ) * max 1 L_c * Real.exp ((K_V : ℝ) * r_s) * ‖u.2 - v.2‖ := by ring
      have hmv := (convex_Icc (-σ₀) σ₀).norm_image_sub_le_of_norm_hasDerivWithin_le
        hg_deriv hg_bound ⟨by linarith, hσ₀_pos.le⟩ hv1
      simp only [g, sub_self, sub_zero, Real.norm_eq_abs] at hmv
      calc ‖((Z (v.1, u.2)).1 - (0, u.2)) - ((Z (v.1, v.2)).1 - (0, v.2))‖
          = ‖(g v.1).1‖ := by rw [hg_fst]
        _ ≤ (K_V : ℝ) * max 1 L_c * Real.exp ((K_V : ℝ) * r_s) * ‖u.2 - v.2‖ * |v.1| :=
            (norm_fst_le (g v.1)).trans hmv
        _ ≤ (K_V : ℝ) * max 1 L_c * Real.exp ((K_V : ℝ) * r_s) * ‖u - v‖ * σ₀ := by
            gcongr; exact norm_snd_le (u - v)
        _ ≤ (1 / 4 : ℝ) * ‖u - v‖ := by nlinarith [norm_nonneg (u - v)]
    exact (norm_add_le _ _).trans (by norm_num; linarith)
  · intro u hu v hv
    have h1 : dist (Z (u.1, u.2)) (Z (v.1, u.2)) ≤ M_H * |u.1 - v.1| := by
      rw [dist_eq_norm]
      simpa only [Real.norm_eq_abs] using
        convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := ODE.globalSolution V hV_lip ((0, u.2), c u.2 • fst ℝ ℝ E'))
          (f' := fun s ↦ V (ODE.globalSolution V hV_lip ((0, u.2), c u.2 • fst ℝ ℝ E') s))
          (C := M_H) (fun s _ ↦ (ODE.hasDerivAt_globalSolution _ _ _ s).hasDerivWithinAt)
          (fun s _ ↦ hV_bdd _) (mem_univ v.1) (mem_univ u.1)
    have h2 : dist (Z (v.1, u.2)) (Z (v.1, v.2)) ≤
        max 1 L_c * Real.exp ((K_V : ℝ) * r_s) * ‖u.2 - v.2‖ := by
      have hv1 : |v.1| ≤ r_s := by
        have hv1' : |v.1| < σ₀ := by
          rw [← Real.norm_eq_abs]; exact (norm_fst_le v).trans_lt (mem_ball_zero_iff.mp hv)
        exact hv1'.le.trans hσ₀_rs
      calc dist (Z (v.1, u.2)) (Z (v.1, v.2))
          ≤ dist (((0 : ℝ), u.2), c u.2 • fst ℝ ℝ E') (((0 : ℝ), v.2), c v.2 • fst ℝ ℝ E') *
              Real.exp ((K_V : ℝ) * |v.1|) := ODE.dist_globalSolution_le _ _ _ _ v.1
        _ ≤ (max 1 L_c * ‖u.2 - v.2‖) * Real.exp ((K_V : ℝ) * r_s) := by
            gcongr; exact hinit_lip u v (ball_subset_closedBall hu) (ball_subset_closedBall hv)
        _ = max 1 L_c * Real.exp ((K_V : ℝ) * r_s) * ‖u.2 - v.2‖ := by ring
    have ha : |u.1 - v.1| ≤ dist u v := by
      rw [dist_eq_norm, ← Real.norm_eq_abs]; exact norm_fst_le (u - v)
    have hb : ‖u.2 - v.2‖ ≤ dist u v := by
      change ‖(u - v).2‖ ≤ dist u v; rw [dist_eq_norm]; exact norm_snd_le (u - v)
    have hMH0 : 0 ≤ M_H := le_trans (norm_nonneg _) (hV_bdd z₀)
    exact (dist_triangle _ _ _).trans <| (add_le_add h1 h2).trans <| by
      have : M_H * |u.1 - v.1| + max 1 L_c * Real.exp ((K_V : ℝ) * r_s) * ‖u.2 - v.2‖ ≤
          M_H * dist u v + max 1 L_c * Real.exp ((K_V : ℝ) * r_s) * dist u v := by gcongr
      linarith

/-- Passing from approximate smooth exactness charts `(Z_k, e_k)` to the `C¹` calibration chart
`(r, f, Y, Λtilde)` on `ball 0 r` via uniform convergence of derivatives. -/
theorem c1_calibration_chart_of_approx_flows {m : ℕ}
    {X Xhat : Fin m → (ℝ × E') → (ℝ × E')}
    {X_k : ℕ → Fin m → (ℝ × E') → (ℝ × E')}
    {Z_k : ℕ → (ℝ × E') → ((ℝ × E') × ((ℝ × E') →L[ℝ] ℝ))}
    {Z_lim : (ℝ × E') → ((ℝ × E') × ((ℝ × E') →L[ℝ] ℝ))}
    {σ₀ R₀ M₀ L_Z : ℝ} {L₀ : ℝ≥0}
    (hσ₀_pos : 0 < σ₀) (hσ₀_R₀ : σ₀ ≤ R₀ / 2) (_hM₀ : 0 ≤ M₀) (hLZ0 : 0 ≤ L_Z)
    (hXhat_eq : ∀ i x, x ∈ closedBall (0 : ℝ × E') (R₀ / 2) → Xhat i x = X i x)
    (hXhat_M₀ : ∀ i q, ‖Xhat i q‖ ≤ M₀)
    (hXhat_L₀ : ∀ i, LipschitzWith L₀ (Xhat i))
    (hXk_unif : ∀ i, TendstoUniformly (fun k ↦ X_k k i) (Xhat i) atTop)
    (hZ_unif : TendstoUniformlyOn Z_k Z_lim atTop (closedBall (0 : ℝ × E') σ₀))
    (hZ_lip : ∀ k, ∀ u ∈ ball (0 : ℝ × E') σ₀, ∀ v ∈ ball (0 : ℝ × E') σ₀,
      dist (Z_k k u) (Z_k k v) ≤ L_Z * dist u v)
    (hApprox_k : ∀ k, ApproximatesLinearOn (fun u ↦ (Z_k k u).1)
      ((ContinuousLinearEquiv.refl ℝ (ℝ × E') : (ℝ × E') →L[ℝ] (ℝ × E'))) (ball 0 σ₀) (1 / 2))
    (hQ0_k : ∀ k, (Z_k k 0).1 = 0)
    (hQ0_lim : (Z_lim 0).1 = 0)
    (hΛ_bdd : ∀ u ∈ closedBall (0 : ℝ × E') σ₀, ‖(Z_lim u).2‖ ≤ 2)
    (hH_k : ∀ k, ∀ u ∈ ball (0 : ℝ × E') σ₀,
      subRiemannianHamiltonian (X_k k) (Z_k k u).1 (Z_k k u).2 = 1 / 2)
    (hchart_k : ∀ k, ∀ x ∈ ball (0 : ℝ × E') (σ₀ / 4),
      let ek := (hApprox_k k).toOpenPartialHomeomorph (fun u ↦ (Z_k k u).1) (ball 0 σ₀)
        hc_half_lt_refl_nnnorm_inv isOpen_ball
      HasFDerivAt (fun y ↦ (ek.symm y).1) (Z_k k (ek.symm x)).2 x) :
    ∃ (r : ℝ) (_ : 0 < r) (f : (ℝ × E') → ℝ) (Y : (ℝ × E') → (ℝ × E'))
      (Λtilde : (ℝ × E') → ((ℝ × E') →L[ℝ] ℝ)),
      ball (0 : ℝ × E') r ⊆ ball 0 R₀ ∧
      ContDiffOn ℝ 1 f (ball 0 r) ∧
      LocallyLipschitzOn (ball 0 r) Y ∧
      (∃ M : ℝ, ∀ x ∈ ball (0 : ℝ × E') r, ‖Y x‖ ≤ M) ∧
      ContinuousOn Λtilde (ball 0 r) ∧
      (∀ x ∈ ball (0 : ℝ × E') r, HasFDerivAt f (Λtilde x) x) ∧
      (∀ x ∈ ball (0 : ℝ × E') r,
        ∃ h : Fin m → ℝ,
          (∑ i : Fin m, h i ^ 2 = 1) ∧
          Y x = ∑ i : Fin m, h i • X i x ∧
          (∀ i : Fin m, h i = Λtilde x (X i x))) := by
  let Q_k := fun k u ↦ (Z_k k u).1
  let Λ_k := fun k u ↦ (Z_k k u).2
  let Q_lim := fun u ↦ (Z_lim u).1
  let Λ_lim := fun u ↦ (Z_lim u).2
  have hfst_dist : ∀ a b : (ℝ × E') × ((ℝ × E') →L[ℝ] ℝ), dist a.1 b.1 ≤ dist a b :=
    fun a b ↦ by rw [Prod.dist_eq]; exact le_max_left _ _
  have hsnd_dist : ∀ a b : (ℝ × E') × ((ℝ × E') →L[ℝ] ℝ), dist a.2 b.2 ≤ dist a b :=
    fun a b ↦ by rw [Prod.dist_eq]; exact le_max_right _ _
  have hQ_unif : TendstoUniformlyOn Q_k Q_lim atTop (closedBall (0 : ℝ × E') σ₀) := by
    rw [Metric.tendstoUniformlyOn_iff] at hZ_unif ⊢
    intro ε hε; filter_upwards [hZ_unif ε hε] with k hk u hu
    exact (hfst_dist (Z_lim u) (Z_k k u)).trans_lt (hk u hu)
  have hΛ_unif : TendstoUniformlyOn Λ_k Λ_lim atTop (closedBall (0 : ℝ × E') σ₀) := by
    rw [Metric.tendstoUniformlyOn_iff] at hZ_unif ⊢
    intro ε hε; filter_upwards [hZ_unif ε hε] with k hk u hu
    exact (hsnd_dist (Z_lim u) (Z_k k u)).trans_lt (hk u hu)
  have hApprox_lim : ApproximatesLinearOn Q_lim
      ((ContinuousLinearEquiv.refl ℝ (ℝ × E') : (ℝ × E') →L[ℝ] (ℝ × E'))) (ball 0 σ₀) (1 / 2) :=
    fun u hu v hv ↦ le_of_tendsto
      ((((hQ_unif.tendsto_at (ball_subset_closedBall hu)).sub
        (hQ_unif.tendsto_at (ball_subset_closedBall hv))).sub tendsto_const_nhds).norm)
      (Filter.Eventually.of_forall fun k ↦ hApprox_k k u hu v hv)
  have hZ_lim_lip : ∀ u ∈ ball (0 : ℝ × E') σ₀, ∀ v ∈ ball (0 : ℝ × E') σ₀,
      dist (Z_lim u) (Z_lim v) ≤ L_Z * dist u v := fun u hu v hv ↦
    le_of_tendsto ((hZ_unif.tendsto_at (ball_subset_closedBall hu)).dist
      (hZ_unif.tendsto_at (ball_subset_closedBall hv)))
      (Filter.Eventually.of_forall fun k ↦ hZ_lip k u hu v hv)
  let ek : ℕ → OpenPartialHomeomorph (ℝ × E') (ℝ × E') := fun k ↦
    (hApprox_k k).toOpenPartialHomeomorph (fun u ↦ (Z_k k u).1) (ball 0 σ₀)
      hc_half_lt_refl_nnnorm_inv isOpen_ball
  let e_lim : OpenPartialHomeomorph (ℝ × E') (ℝ × E') :=
    hApprox_lim.toOpenPartialHomeomorph Q_lim (ball 0 σ₀)
      hc_half_lt_refl_nnnorm_inv isOpen_ball
  have hek_coe : ∀ k, (ek k : (ℝ × E') → (ℝ × E')) = Q_k k := fun k ↦
    (hApprox_k k).toOpenPartialHomeomorph_coe (fun u ↦ (Z_k k u).1) (ball 0 σ₀)
      hc_half_lt_refl_nnnorm_inv isOpen_ball
  have helim_coe : (e_lim : (ℝ × E') → (ℝ × E')) = Q_lim :=
    hApprox_lim.toOpenPartialHomeomorph_coe Q_lim (ball 0 σ₀)
      hc_half_lt_refl_nnnorm_inv isOpen_ball
  let r : ℝ := σ₀ / 4
  have hr_pos : 0 < r := by positivity
  have hr_sub_half : ball (0 : ℝ × E') r ⊆ closedBall 0 (R₀ / 2) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by dsimp only [r]; linarith))
  have hek_targ : ∀ k, ball (0 : ℝ × E') r ⊆ (ek k).target := fun k ↦
    ball_quarter_subset_target_of_approx hσ₀_pos (hQ0_k k) (hApprox_k k)
  have helim_targ : ball (0 : ℝ × E') r ⊆ e_lim.target :=
    ball_quarter_subset_target_of_approx hσ₀_pos hQ0_lim hApprox_lim
  let f : (ℝ × E') → ℝ := fun x ↦ (e_lim.symm x).1
  let Λtilde : (ℝ × E') → ((ℝ × E') →L[ℝ] ℝ) := fun x ↦ Λ_lim (e_lim.symm x)
  let Λk_tilde : ℕ → (ℝ × E') → ((ℝ × E') →L[ℝ] ℝ) := fun k x ↦ Λ_k k ((ek k).symm x)
  have hinv_unif : TendstoUniformlyOn (fun k x ↦ (ek k).symm x) e_lim.symm atTop (ball 0 r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hQ_unif) (ε / 2) (by linarith)] with k hk x hx
    have huk := (ek k).map_target (hek_targ k hx)
    have hul := e_lim.map_target (helim_targ hx)
    rw [dist_comm]
    calc dist ((ek k).symm x) (e_lim.symm x)
        ≤ 2 * dist (Q_k k ((ek k).symm x)) (Q_k k (e_lim.symm x)) :=
          antilipschitz_of_approx_half (hApprox_k k) huk hul
      _ = 2 * dist (Q_lim (e_lim.symm x)) (Q_k k (e_lim.symm x)) := by
          rw [← hek_coe k, (ek k).right_inv (hek_targ k hx), ← helim_coe,
            e_lim.right_inv (helim_targ hx)]
      _ < 2 * (ε / 2) := by gcongr; exact hk (e_lim.symm x) (ball_subset_closedBall hul)
      _ = ε := by ring
  have hΛtilde_unif : TendstoUniformlyOn Λk_tilde Λtilde atTop (ball 0 r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hinv_unif) (ε / (2 * (L_Z + 1)))
      (by positivity), (Metric.tendstoUniformlyOn_iff.mp hΛ_unif) (ε / 2) (by linarith)]
      with k hinv hΛ x hx
    let uk : ℝ × E' := (ek k).symm x
    let ul : ℝ × E' := e_lim.symm x
    have huk : uk ∈ ball (0 : ℝ × E') σ₀ := (ek k).map_target (hek_targ k hx)
    have hul : ul ∈ ball (0 : ℝ × E') σ₀ := e_lim.map_target (helim_targ hx)
    rw [dist_comm]
    have h1 : dist uk ul < ε / (2 * (L_Z + 1)) := by
      rw [dist_comm]; exact hinv x hx
    have h2 : dist (Λ_k k ul) (Λ_lim ul) < ε / 2 := by
      rw [dist_comm]; exact hΛ ul (ball_subset_closedBall hul)
    have hLZ1 : L_Z + 1 ≠ 0 := by positivity
    have h3 : L_Z * dist uk ul ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_left h1.le hLZ0).trans <|
        (mul_le_mul_of_nonneg_right (by linarith : L_Z ≤ L_Z + 1) (by positivity)).trans
          (le_of_eq (by field_simp [hLZ1]))
    have h4 : dist (Λ_k k uk) (Λ_k k ul) ≤ L_Z * dist uk ul :=
      (hsnd_dist (Z_k k uk) (Z_k k ul)).trans (hZ_lip k uk huk ul hul)
    calc dist (Λ_k k uk) (Λ_lim ul)
        ≤ dist (Λ_k k uk) (Λ_k k ul) + dist (Λ_k k ul) (Λ_lim ul) :=
          dist_triangle (Λ_k k uk) (Λ_k k ul) (Λ_lim ul)
      _ ≤ L_Z * dist uk ul + dist (Λ_k k ul) (Λ_lim ul) := add_le_add h4 le_rfl
      _ < ε := by linarith
  have hchart_unif : ∀ k, ∀ y ∈ ball (0 : ℝ × E') r,
      HasFDerivAt (fun z ↦ ((ek k).symm z).1) (Λk_tilde k y) y := fun k y hy ↦ hchart_k k y hy
  have hf_lim_pt : ∀ y ∈ ball (0 : ℝ × E') r,
      Tendsto (fun k ↦ ((ek k).symm y).1) atTop (𝓝 (f y)) := fun y hy ↦
    (continuous_fst.tendsto _).comp (hinv_unif.tendsto_at hy)
  have hf_deriv : ∀ x ∈ ball (0 : ℝ × E') r, HasFDerivAt f (Λtilde x) x := fun x hx ↦
    hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hΛtilde_unif hchart_unif hf_lim_pt hx
  have hΛtilde_lip :
      LipschitzOnWith (NNReal.mk (2 * L_Z) (by positivity)) Λtilde (ball (0 : ℝ × E') r) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      let ux : ℝ × E' := e_lim.symm x
      let uy : ℝ × E' := e_lim.symm y
      have hxu : ux ∈ ball (0 : ℝ × E') σ₀ := e_lim.map_target (helim_targ hx)
      have hyu : uy ∈ ball (0 : ℝ × E') σ₀ := e_lim.map_target (helim_targ hy)
      have hlip_u : dist (Λ_lim ux) (Λ_lim uy) ≤ L_Z * dist ux uy :=
        (hsnd_dist (Z_lim ux) (Z_lim uy)).trans (hZ_lim_lip ux hxu uy hyu)
      calc dist (Λtilde x) (Λtilde y) ≤ L_Z * dist ux uy := hlip_u
        _ ≤ L_Z * (2 * dist (Q_lim ux) (Q_lim uy)) :=
            mul_le_mul_of_nonneg_left (antilipschitz_of_approx_half hApprox_lim hxu hyu) hLZ0
        _ = (NNReal.mk (2 * L_Z) (by positivity) : ℝ) * dist x y := by
            rw [← helim_coe, e_lim.right_inv (helim_targ hx),
              e_lim.right_inv (helim_targ hy), NNReal.coe_mk]; ring
  have hΛtilde_cont : ContinuousOn Λtilde (ball (0 : ℝ × E') r) := hΛtilde_lip.continuousOn
  have hf_c1 : ContDiffOn ℝ 1 f (ball (0 : ℝ × E') r) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ∞ω) + 1 by norm_num,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun x hx ↦ (hf_deriv x hx).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.mpr (hΛtilde_cont.congr fun x hx ↦ (hf_deriv x hx).fderiv)⟩
  have hΛtilde_bdd : ∀ x ∈ ball (0 : ℝ × E') r, ‖Λtilde x‖ ≤ 2 := fun x hx ↦
    hΛ_bdd (e_lim.symm x) (ball_subset_closedBall (e_lim.map_target (helim_targ hx)))
  let Y : (ℝ × E') → (ℝ × E') := fun x ↦ ∑ i : Fin m, Λtilde x (X i x) • X i x
  have hY_eq : ∀ x ∈ ball (0 : ℝ × E') r, Y x = ∑ i : Fin m, Λtilde x (Xhat i x) • Xhat i x :=
    fun x hx ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hXhat_eq i x (hr_sub_half hx)]
  let L_Y : ℝ≥0 := NNReal.mk ((m : ℝ) * (((2 * L_Z) * M₀ + 2 * (L₀ : ℝ)) * M₀ + 2 * M₀ * (L₀ : ℝ)))
    (by positivity)
  have hY_lip : LipschitzOnWith L_Y Y (ball (0 : ℝ × E') r) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      rw [hY_eq x hx, hY_eq y hy, dist_eq_norm, ← Finset.sum_sub_distrib]
      have hterm : ∀ i : Fin m,
          ‖Λtilde x (Xhat i x) • Xhat i x - Λtilde y (Xhat i y) • Xhat i y‖ ≤
            (((2 * L_Z) * M₀ + 2 * (L₀ : ℝ)) * M₀ + 2 * M₀ * (L₀ : ℝ)) * dist x y := fun i ↦ by
        have hΛ_dist : ‖Λtilde x - Λtilde y‖ ≤ 2 * L_Z * dist x y := by
          have h1 := hΛtilde_lip.dist_le_mul x hx y hy
          rw [dist_eq_norm, NNReal.coe_mk] at h1
          exact h1
        have hval : |Λtilde x (Xhat i x) - Λtilde y (Xhat i y)| ≤
            ((2 * L_Z) * M₀ + 2 * (L₀ : ℝ)) * dist x y := by
          rw [← Real.norm_eq_abs]
          exact (norm_clm_apply_sub_le _ _ _ _).trans <| by
            calc ‖Λtilde x - Λtilde y‖ * ‖Xhat i x‖ + ‖Λtilde y‖ * ‖Xhat i x - Xhat i y‖
                ≤ (2 * L_Z * dist x y) * M₀ + 2 * ((L₀ : ℝ) * dist x y) := by
                  gcongr
                  · exact hXhat_M₀ i x
                  · exact hΛtilde_bdd y hy
                  · simpa only [dist_eq_norm] using (hXhat_L₀ i).dist_le_mul x y
              _ = ((2 * L_Z) * M₀ + 2 * (L₀ : ℝ)) * dist x y := by ring
        exact (norm_smul_sub_smul_le _ _ _ _).trans <| by
          calc |Λtilde x (Xhat i x) - Λtilde y (Xhat i y)| * ‖Xhat i x‖ +
                |Λtilde y (Xhat i y)| * ‖Xhat i x - Xhat i y‖
              ≤ (((2 * L_Z) * M₀ + 2 * (L₀ : ℝ)) * dist x y) * M₀ +
                (2 * M₀) * ((L₀ : ℝ) * dist x y) := by
                gcongr
                · exact hXhat_M₀ i x
                · rw [← Real.norm_eq_abs]
                  exact ((Λtilde y).le_opNorm _).trans
                    (mul_le_mul (hΛtilde_bdd y hy) (hXhat_M₀ i y) (norm_nonneg _) (by norm_num))
                · simpa only [dist_eq_norm] using (hXhat_L₀ i).dist_le_mul x y
            _ = (((2 * L_Z) * M₀ + 2 * (L₀ : ℝ)) * M₀ + 2 * M₀ * (L₀ : ℝ)) * dist x y := by
                ring
      calc ‖∑ i : Fin m, (Λtilde x (Xhat i x) • Xhat i x - Λtilde y (Xhat i y) • Xhat i y)‖
          ≤ ∑ i : Fin m, ‖Λtilde x (Xhat i x) • Xhat i x - Λtilde y (Xhat i y) • Xhat i y‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _i : Fin m,
              ((((2 * L_Z) * M₀ + 2 * (L₀ : ℝ)) * M₀ + 2 * M₀ * (L₀ : ℝ)) * dist x y) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (L_Y : ℝ) * dist x y := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, L_Y,
              NNReal.coe_mk]
            ring
  have hY_bdd : ∀ x ∈ ball (0 : ℝ × E') r, ‖Y x‖ ≤ (m : ℝ) * (2 * M₀ ^ 2) := fun x hx ↦ by
    rw [hY_eq x hx]
    have hterm : ∀ i : Fin m, ‖Λtilde x (Xhat i x) • Xhat i x‖ ≤ 2 * M₀ ^ 2 := fun i ↦ by
      rw [norm_smul]
      calc ‖Λtilde x (Xhat i x)‖ * ‖Xhat i x‖
          ≤ (‖Λtilde x‖ * ‖Xhat i x‖) * ‖Xhat i x‖ :=
            mul_le_mul_of_nonneg_right ((Λtilde x).le_opNorm _) (norm_nonneg _)
        _ ≤ (2 * M₀) * M₀ :=
            mul_le_mul (mul_le_mul (hΛtilde_bdd x hx) (hXhat_M₀ i x) (norm_nonneg _) zero_le_two)
              (hXhat_M₀ i x) (norm_nonneg _) (by positivity)
        _ = 2 * M₀ ^ 2 := by ring
    calc ‖∑ i : Fin m, Λtilde x (Xhat i x) • Xhat i x‖
        ≤ ∑ i : Fin m, ‖Λtilde x (Xhat i x) • Xhat i x‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin m, (2 * M₀ ^ 2) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (m : ℝ) * (2 * M₀ ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnorm_unit : ∀ x ∈ ball (0 : ℝ × E') r, ∑ i : Fin m, (Λtilde x (X i x)) ^ 2 = 1 :=
    fun x hx ↦ by
      have hlim_sum : Tendsto (fun k ↦ ∑ i : Fin m, (Λk_tilde k x (X_k k i x)) ^ 2) atTop
          (𝓝 (∑ i : Fin m, (Λtilde x (Xhat i x)) ^ 2)) :=
        tendsto_finsetSum Finset.univ fun i _ ↦
          ((_root_.isBoundedBilinearMap_apply.continuous.tendsto _).comp
            ((hΛtilde_unif.tendsto_at hx).prodMk_nhds ((hXk_unif i).tendsto_at x))).pow 2
      have heq1 : ∀ k, ∑ i : Fin m, (Λk_tilde k x (X_k k i x)) ^ 2 = 1 := fun k ↦ by
        have hH := hH_k k ((ek k).symm x) ((ek k).map_target (hek_targ k hx))
        have heq_x : (Z_k k ((ek k).symm x)).1 = x := by
          change Q_k k ((ek k).symm x) = x
          rw [← hek_coe k, (ek k).right_inv (hek_targ k hx)]
        rw [heq_x, subRiemannianHamiltonian_apply] at hH
        change ∑ i : Fin m, (Λ_k k ((ek k).symm x) (X_k k i x)) ^ 2 = 1
        linarith
      have hconst_lim : ∑ i : Fin m, (Λtilde x (Xhat i x)) ^ 2 = 1 :=
        tendsto_nhds_unique hlim_sum (by simpa only [heq1] using tendsto_const_nhds)
      simpa only [fun i ↦ hXhat_eq i x (hr_sub_half hx)] using hconst_lim
  have hY_loc : LocallyLipschitzOn (ball (0 : ℝ × E') r) Y := fun x hx ↦
    ⟨_, ball (0 : ℝ × E') r, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hx), hY_lip⟩
  refine ⟨r, hr_pos, f, Y, Λtilde, ball_subset_ball (by dsimp only [r]; linarith), hf_c1, hY_loc,
    ⟨(m : ℝ) * (2 * M₀ ^ 2), hY_bdd⟩, hΛtilde_cont, hf_deriv, fun x hx ↦
    ⟨fun i ↦ Λtilde x (X i x), hnorm_unit x hx, rfl, fun _ ↦ rfl⟩⟩

end SmoothExactness

end Papers.arxiv_2505_02790
