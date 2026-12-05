module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiyuan Cui, Fuzhou Gong, "The log-Sobolev
   inequality and correlation functions for the renormalization of 1D Ising model",
   arXiv:2510.01950, https://arxiv.org/abs/2510.01950. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01950.SPDEWeakDeriv

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Spatial Derivative Moment Bounds and `C₂ > 0` Counterexample

This module formalizes **Theorem 3.4 (`\label{thm:diffestima}`, `tex:645-655`)** of Kaiyuan Cui and
Fuzhou Gong (`arXiv:2510.01950v1`) together with the Case-1 necessity counterexample for the
omitted condition `c2Const ε γ K ≤ 0` used in the paper's proof (`tex:692`):

1. **Deterministic `H¹` contraction (`spectralNormSq_one_spdeDetStep_le_self`)**:
   when `c2Const ε γ K ≤ 0`, `spdeDetStep` preserves `IsSmoothDirichletState` and contracts the
   Dirichlet `H¹` norm-square `sineBasis.spectralNormSq dirichletEig 1`.
2. **Theorem 3.4 (`integral_deriv_spdePointwise_sq_le` and
   `integral_deriv_spdePointwise_pow_four_le`)**:
   under `c2Const ε γ K ≤ 0`, for all `t ≥ 0`:
   - `E[‖∂_x X(t)‖_{L²}²] ≤ ‖∂_x u‖_{L²}² + ‖Q_{∂ρ}^{1/2}‖₂² t`, and
   - `E[‖∂_x X(t)‖_{L²}⁴] ≤ r1Bound K ρ u t`.
3. **Case-1 counterexample (`not_thm_diffestima_without_c2_nonpos`)**:
   there exist model parameters (`ε = 1, δ = 1, γ = 1, K > 0, M = 1, ρ = 1`) with
   `c2Const ε γ K > 0` and a smooth compactly supported initial profile `u ∈ C_c^∞((0, 1))` for
   which `E[‖∂_x X(1)‖_{L²}²] > ‖∂_x u‖_{L²}² + ‖Q_{∂ρ}^{1/2}‖₂² * 1`.
-/

open MeasureTheory Filter Set Real ProbabilityTheory TauCeti.Probability
open scoped BigOperators InnerProductSpace NNReal ENNReal Topology

namespace Papers.arxiv_2510_01950

public section

/-- Fourth-moment upper-bound function
`ℛ₁(t) := ‖∂_x u‖_{L²}⁴ + (8 K + 6 ‖Q_{∂ρ}^{1/2}‖₂²) (‖∂_x u‖_{L²}² t + ‖Q_{∂ρ}^{1/2}‖₂² t² / 2)`
from Theorem 3.4 (`\label{thm:diffestima}`, `tex:650, 721`). -/
noncomputable def r1Bound (K ρ : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..1, (deriv u x) ^ 2) ^ 2 +
    (8 * K + 6 * qPartialHalfNormSq ρ) *
      ((∫ x in (0 : ℝ)..1, (deriv u x) ^ 2) * t + qPartialHalfNormSq ρ * t ^ 2 / 2)

/-- Definitional identity for `r1Bound`. -/
@[simp, grind =] theorem r1Bound_apply (K ρ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    r1Bound K ρ u t = (∫ x in (0 : ℝ)..1, (deriv u x) ^ 2) ^ 2 +
      (8 * K + 6 * qPartialHalfNormSq ρ) *
        ((∫ x in (0 : ℝ)..1, (deriv u x) ^ 2) * t + qPartialHalfNormSq ρ * t ^ 2 / 2) := by rfl

private lemma zero_stoc_spectral_bound (r : ℕ) (T : ℝ≥0) :
    ∃ Bz ≥ 0, ∀ t ≤ T,
      sineBasis.InSpectralSpace dirichletEig (r : ℝ) ((0 : ℝ≥0 → StateSpace) t) ∧
        sineBasis.spectralNormSq dirichletEig (r : ℝ) ((0 : ℝ≥0 → StateSpace) t) ≤ Bz :=
  ⟨0, le_rfl, fun _ _ ↦ ⟨sineBasis.inSpectralSpace_zero dirichletEig (r : ℝ),
    (sineBasis.spectralNormSq_zero dirichletEig (r : ℝ)).le⟩⟩

/-- `spdeDetStep` preserves `IsSmoothDirichletState` for `0 < K` and `M ≠ 0`. -/
theorem isSmoothDirichletState_spdeDetStep {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (γ : ℝ) {K M : ℝ} (hK : 0 < K) (hM : M ≠ 0) (h : ℝ≥0) {v : StateSpace}
    (hv : IsSmoothDirichletState v) :
    IsSmoothDirichletState (spdeDetStep ε δ γ K M hK.le h v) := fun m ↦ by
  have hw := isMildSemilinearSolution_mildSemilinearSolution (spdeSemigroup K M hK.le)
    (continuous_spdeDriftOp ε δ γ K) (spdeDriftLipConst_nonneg ε γ K)
    (fun _ ↦ norm_spdeDriftOp_sub_le ε δ γ K) v (z := (0 : ℝ≥0 → StateSpace)) continuous_const
  exact ((uniform_spectralNormSq_of_mild_spde hε hε1 hδ γ hK hM hv rfl
    zero_stoc_spectral_bound hw m h).choose_spec.2 h le_rfl).1

/-- Under `c2Const ε γ K ≤ 0`, `spdeDetStep` contracts `spectralNormSq dirichletEig 1` on
`IsSmoothDirichletState`. -/
theorem spectralNormSq_one_spdeDetStep_le_self {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (γ : ℝ) {K M : ℝ} (hK : 0 < K) (hM : M ≠ 0) (hc2 : c2Const ε γ K ≤ 0)
    (h : ℝ≥0) {v : StateSpace} (hv : IsSmoothDirichletState v) :
    sineBasis.spectralNormSq dirichletEig 1 (spdeDetStep ε δ γ K M hK.le h v) ≤
      sineBasis.spectralNormSq dirichletEig 1 v := by
  let w : ℝ≥0 → StateSpace :=
    mildSemilinearSolution (spdeSemigroup K M hK.le) (fun _ ↦ spdeDriftOp ε δ γ K) v 0
  have hw_sol : IsMildSemilinearSolution (spdeSemigroup K M hK.le)
      (fun _ ↦ spdeDriftOp ε δ γ K) v 0 w :=
    isMildSemilinearSolution_mildSemilinearSolution (spdeSemigroup K M hK.le)
      (continuous_spdeDriftOp ε δ γ K) (spdeDriftLipConst_nonneg ε γ K)
      (fun _ ↦ norm_spdeDriftOp_sub_le ε δ γ K) v (z := (0 : ℝ≥0 → StateSpace)) continuous_const
  have hw_unif : ∀ m : ℕ, ∃ Bm ≥ 0, ∀ s ≤ h,
      sineBasis.InSpectralSpace dirichletEig (m : ℝ) (w s) ∧
        sineBasis.spectralNormSq dirichletEig (m : ℝ) (w s) ≤ Bm := fun m ↦
    uniform_spectralNormSq_of_mild_spde hε hε1 hδ γ hK hM hv rfl zero_stoc_spectral_bound hw_sol m h
  have hw_sm : ∀ s : ℝ≥0, IsSmoothDirichletState (w s) := fun s m ↦
    ((uniform_spectralNormSq_of_mild_spde hε hε1 hδ γ hK hM hv rfl
      zero_stoc_spectral_bound hw_sol m s).choose_spec.2 s le_rfl).1
  obtain ⟨B0, hB0_nn, hB0⟩ := hw_unif 0
  obtain ⟨B2, hB2_nn, hB2⟩ := hw_unif 2
  have hF_cont : Continuous (spdeDriftOp ε δ γ K) :=
    (continuous_spdeDriftOp ε δ γ K).comp
      ((continuous_const (y := (0 : ℝ≥0))).prodMk continuous_id)
  have hFw_cont : Continuous fun s : ℝ ↦ spdeDriftOp ε δ γ K (w s.toNNReal) :=
    hF_cont.comp (hw_sol.continuous.comp continuous_real_toNNReal)
  let G : ℕ → ℝ → ℝ := fun N s ↦ ∑ k ∈ Finset.range N,
    dirichletEig k * sineBasis.repr (w s.toNNReal) k *
      sineBasis.repr (spdeDriftOp ε δ γ K (w s.toNNReal)) k
  have hw_c : Continuous fun s : ℝ ↦ w s.toNNReal :=
    hw_sol.continuous.comp continuous_real_toNNReal
  have hG_cont : ∀ N : ℕ, Continuous (G N) := fun N ↦ by
    have hc : ∀ {g₁ g₂ : ℝ → StateSpace}, Continuous g₁ → Continuous g₂ →
        Continuous fun s : ℝ ↦ ∑ k ∈ Finset.range N,
          dirichletEig k * ⟪sineBasis k, g₁ s⟫_ℝ * ⟪sineBasis k, g₂ s⟫_ℝ :=
      fun hg₁ hg₂ ↦ by fun_prop
    simpa only [G, sineBasis.repr_apply_apply] using hc hw_c hFw_cont
  have hN_step : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, dirichletEig k * (sineBasis.repr (w h) k) ^ 2) -
        (∑ k ∈ Finset.range N, dirichletEig k * (sineBasis.repr v k) ^ 2) ≤
        2 * ∫ s in (0 : ℝ)..(h : ℝ), G N s := fun N ↦ by
    have hmode_le : ∀ k : ℕ,
        dirichletEig k * (sineBasis.repr (w h) k) ^ 2 - dirichletEig k * (sineBasis.repr v k) ^ 2 ≤
          2 * ∫ s in (0 : ℝ)..(h : ℝ), dirichletEig k * sineBasis.repr (w s.toNNReal) k *
            sineBasis.repr (spdeDriftOp ε δ γ K (w s.toNNReal)) k := fun k ↦ by
      let α : ℝ := spdeEigenvalue K M k
      have hα_nn : 0 ≤ α := spdeEigenvalue_nonneg hK.le M k
      let fk : ℝ → ℝ := fun s ↦ sineBasis.repr (spdeDriftOp ε δ γ K (w s.toNNReal)) k
      have hfk_cont : Continuous fk := by
        simpa only [fk, sineBasis.repr_apply_apply] using continuous_const.inner hFw_cont
      let Dk : ℝ → ℝ := fun τ ↦ Real.exp (-α * τ) *
        (sineBasis.repr v k + ∫ s in (0 : ℝ)..τ, Real.exp (α * s) * fk s)
      have hDk_eq : ∀ τ : ℝ≥0, Dk (τ : ℝ) = sineBasis.repr (w τ) k := fun τ ↦ by
        have hτ := congrArg (innerSL ℝ (sineBasis k)) (hw_sol.eq_at τ)
        rw [mildSemilinearPicard_of_apply_zero_eq_zero _ _ _ rfl, map_add, map_add] at hτ
        have hduhamel_cont : Continuous fun s : ℝ ↦
            (spdeSemigroup K M hK.le).realOperator ((τ : ℝ) - s)
              (spdeDriftOp ε δ γ K (w s.toNNReal)) := by
          simp_rw [spdeSemigroup_def, HilbertBasis.spectralSemigroup_realOperator]
          exact continuous_spectral_duhamel sineBasis (spdeEigenvalue K M)
            (spdeEigenvalue_nonneg hK.le M) hFw_cont (τ : ℝ)
        have hcomm := (innerSL ℝ (sineBasis k)).intervalIntegral_comp_comm
          (hduhamel_cont.intervalIntegrable (μ := volume) 0 (τ : ℝ))
        have hduh : (innerSL ℝ (sineBasis k)) (∫ s in (0 : ℝ)..(τ : ℝ),
            (spdeSemigroup K M hK.le).realOperator ((τ : ℝ) - s)
              (spdeDriftOp ε δ γ K (w s.toNNReal))) =
            ∫ s in (0 : ℝ)..(τ : ℝ), Real.exp (-α * ((τ : ℝ) - s)) * fk s := by
          rw [← hcomm, intervalIntegral.integral_of_le τ.coe_nonneg,
            intervalIntegral.integral_of_le τ.coe_nonneg]
          refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
          change ⟪sineBasis k, (spdeSemigroup K M hK.le).realOperator ((τ : ℝ) - s)
            (spdeDriftOp ε δ γ K (w s.toNNReal))⟫_ℝ = _
          rw [← sineBasis.repr_apply_apply, spdeSemigroup_def,
            HilbertBasis.spectralSemigroup_realOperator, HilbertBasis.repr_spectralSemigroupOp,
            max_eq_left (sub_nonneg.mpr hs.2)]
        have hsemi : (innerSL ℝ (sineBasis k)) ((spdeSemigroup K M hK.le) τ v) =
            Real.exp (-α * (τ : ℝ)) * sineBasis.repr v k := by
          rw [innerSL_apply_apply, ← sineBasis.repr_apply_apply, spdeSemigroup_def,
            HilbertBasis.spectralSemigroup_apply, HilbertBasis.repr_spectralSemigroupOp,
            max_eq_left τ.coe_nonneg]
        have hzero_z : (innerSL ℝ (sineBasis k)) ((0 : ℝ≥0 → StateSpace) τ) = 0 := by simp
        rw [hsemi, hduh, hzero_z, add_zero, innerSL_apply_apply, ← sineBasis.repr_apply_apply] at hτ
        rw [hτ]; dsimp [Dk]; rw [mul_add, ← intervalIntegral.integral_const_mul]
        congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      have hDk_deriv : ∀ τ : ℝ, HasDerivAt Dk (-α * Dk τ + fk τ) τ := fun τ ↦ by
        have hf_exp : Continuous fun s : ℝ ↦ Real.exp (α * s) * fk s :=
          (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (α * s)).mul hfk_cont
        have hFd : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, Real.exp (α * s) * fk s)
            (Real.exp (α * τ) * fk τ) τ :=
          (intervalIntegral.integral_hasStrictDerivAt_right
            (hf_exp.intervalIntegrable (μ := volume) 0 τ)
            (hf_exp.stronglyMeasurableAtFilter volume _) hf_exp.continuousAt).hasDerivAt
        have hexp_d : HasDerivAt (fun u : ℝ ↦ Real.exp (-α * u)) (-α * Real.exp (-α * τ)) τ := by
          simpa [mul_comm] using ((hasDerivAt_id τ).const_mul (-α)).exp
        refine (hexp_d.mul (hFd.const_add (sineBasis.repr v k))).congr_deriv ?_
        dsimp [Dk]
        have h1 : Real.exp (-α * τ) * Real.exp (α * τ) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        linear_combination fk τ * h1
      have hDk_cont : Continuous Dk := by unfold Dk; fun_prop
      have hw_k_cont : Continuous fun s : ℝ ↦ sineBasis.repr (w s.toNNReal) k := by
        simpa only [Function.comp_def, sineBasis.repr_apply_apply] using
          continuous_const.inner hw_c
      have hsq_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun τ ↦ dirichletEig k * (Dk τ) ^ 2)
        (f' := fun τ ↦ dirichletEig k * (2 * Dk τ * (-α * Dk τ + fk τ)))
        (fun τ _ ↦ (((hasDerivAt_pow 2 (Dk τ)).comp τ (hDk_deriv τ)).const_mul
          (dirichletEig k)).congr_deriv (by ring))
        ((by fun_prop : Continuous fun τ : ℝ ↦
          dirichletEig k * (2 * Dk τ * (-α * Dk τ + fk τ))).intervalIntegrable
          (μ := volume) 0 (h : ℝ))
      have hDk0 : Dk 0 = sineBasis.repr v k := by simp [Dk]
      rw [← hDk_eq h, ← hDk0, ← hsq_ftc, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on h.coe_nonneg
        ((by fun_prop : Continuous fun s : ℝ ↦
          dirichletEig k * (2 * Dk s * (-α * Dk s + fk s))).intervalIntegrable
          (μ := volume) 0 (h : ℝ))
        ((by fun_prop : Continuous fun s : ℝ ↦
          2 * (dirichletEig k * sineBasis.repr (w s.toNNReal) k * fk s)).intervalIntegrable
          (μ := volume) 0 (h : ℝ))
        fun s hs ↦ ?_
      have hs_eq : Dk s = sineBasis.repr (w s.toNNReal) k := by
        have h1 := hDk_eq s.toNNReal
        rwa [Real.coe_toNNReal s hs.1] at h1
      rw [hs_eq]
      have hnonpos : dirichletEig k * (2 * sineBasis.repr (w s.toNNReal) k *
          (-α * sineBasis.repr (w s.toNNReal) k)) ≤ 0 := by
        have : 0 ≤ dirichletEig k * α * (sineBasis.repr (w s.toNNReal) k) ^ 2 :=
          mul_nonneg (mul_nonneg (dirichletEig_nonneg k) hα_nn) (sq_nonneg _)
        linarith
      dsimp [fk] at hnonpos ⊢
      linarith
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun k _ ↦ hmode_le k).trans_eq ?_
    rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum fun k _ ↦ by
      have hc1 : Continuous fun s : ℝ ↦ sineBasis.repr (w s.toNNReal) k := by
        simpa only [Function.comp_def, sineBasis.repr_apply_apply] using
          continuous_const.inner hw_c
      have hc2 : Continuous fun s : ℝ ↦ sineBasis.repr (spdeDriftOp ε δ γ K (w s.toNNReal)) k := by
        simpa only [sineBasis.repr_apply_apply] using continuous_const.inner hFw_cont
      exact ((continuous_const.mul hc1).mul hc2).intervalIntegrable (μ := volume) 0 (h : ℝ)]
  let G_lim : ℝ → ℝ := fun s ↦ ∑' k : ℕ, dirichletEig k * sineBasis.repr (w s.toNNReal) k *
    sineBasis.repr (spdeDriftOp ε δ γ K (w s.toNNReal)) k
  have hG_nonpos : ∀ s ≤ h, G_lim (s : ℝ) ≤ 0 := fun s _ ↦ by
    let Ws : ℝ → ℝ := sineSeriesEval (w s)
    have hWs_cd : ContDiff ℝ (⊤ : ℕ∞) Ws := (contDiff_and_iterate_deriv_sineSeriesEval (hw_sm s)).1
    have hWs_ae : Ws =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] ⇑(w s) := sineSeriesEval_ae_eq (hw_sm s 1)
    let d2Ws : StateSpace := toStateSpaceOfCont (deriv^[2] Ws)
      (contDiff_iterate_deriv hWs_cd 2).continuous
    have htsum_eq : G_lim (s : ℝ) = -⟪d2Ws, spdeDriftOp ε δ γ K (w s)⟫_ℝ := by
      dsimp [G_lim]; rw [Real.toNNReal_coe]
      rw [← (sineBasis.hasSum_inner_mul_inner d2Ws (spdeDriftOp ε δ γ K (w s))).tsum_eq, ← tsum_neg]
      refine tsum_congr fun k ↦ ?_
      rw [real_inner_comm (sineBasis k), ← sineBasis.repr_apply_apply,
        ← sineBasis.repr_apply_apply, repr_second_deriv_sineSeriesEval (hw_sm s) k]
      ring
    have hinner_eq : -⟪d2Ws, spdeDriftOp ε δ γ K (w s)⟫_ℝ =
        -∫ x in (0 : ℝ)..1, deriv (deriv Ws) x * spdeDriftFun ε δ γ K (Ws x) := by
      rw [L2.inner_def, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      congr 1; refine integral_congr_ae ?_
      filter_upwards [coeFn_toStateSpaceOfCont (contDiff_iterate_deriv hWs_cd 2).continuous,
        spdeDriftOp_ae_eq hε hε1 hδ γ K (w s), hWs_ae] with x h1 h2 h3
      simp only [RCLike.inner_apply, conj_trivial]
      rw [h1, h2, ← h3]
      exact mul_comm _ _
    let Ffun : ℝ → ℝ := spdeDriftFun ε δ γ K
    have hFfun_cd : ContDiff ℝ (⊤ : ℕ∞) Ffun := by
      rw [show Ffun = fun x ↦ 2 * K * x + drift ε δ γ x from spdeDriftFun_def ε δ γ K]
      exact (contDiff_const.mul contDiff_fun_id).add (contDiff_drift (n := ⊤) hε.ne' hδ)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := Ffun ∘ Ws) (v := deriv Ws)
      (u' := fun x ↦ deriv Ffun (Ws x) * deriv Ws x) (v' := deriv (deriv Ws))
      (fun x _ ↦ (((contDiff_infty_iff_deriv.mp hFfun_cd).1 (Ws x)).hasDerivAt.comp x
        ((contDiff_infty_iff_deriv.mp hWs_cd).1 x).hasDerivAt).continuousAt.continuousWithinAt)
      (fun x _ ↦ ((contDiff_infty_iff_deriv.mp
        (contDiff_iterate_deriv hWs_cd 1)).1 x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (((contDiff_infty_iff_deriv.mp hFfun_cd).1 (Ws x)).hasDerivAt.comp x
        ((contDiff_infty_iff_deriv.mp hWs_cd).1 x).hasDerivAt))
      (fun x _ ↦ ((contDiff_infty_iff_deriv.mp (contDiff_iterate_deriv hWs_cd 1)).1 x).hasDerivAt)
      (((contDiff_infty_iff_deriv.mp hFfun_cd).2.continuous.comp hWs_cd.continuous |>.mul
        (contDiff_iterate_deriv hWs_cd 1).continuous).intervalIntegrable (μ := volume) 0 1)
      ((contDiff_iterate_deriv hWs_cd 2).continuous.intervalIntegrable (μ := volume) 0 1)
    have hWs01 := sineSeriesEval_zero_one_odd_periodic (w s)
    have hbc01 : (Ffun ∘ Ws) 0 = 0 ∧ (Ffun ∘ Ws) 1 = 0 := by
      refine ⟨?_, ?_⟩ <;> [ (dsimp [Ffun, Ws]; rw [hWs01.1]);
        (dsimp [Ffun, Ws]; rw [hWs01.2.1]) ] <;>
        rw [spdeDriftFun_apply, mul_zero, zero_add, drift_zero]
    have hcomm : ∫ x in (0 : ℝ)..1, deriv (deriv Ws) x * Ffun (Ws x) =
        ∫ x in (0 : ℝ)..1, (Ffun ∘ Ws) x * deriv (deriv Ws) x :=
      intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
    rw [htsum_eq, hinner_eq]
    change -∫ x in (0 : ℝ)..1, deriv (deriv Ws) x * Ffun (Ws x) ≤ 0
    rw [hcomm, hibp, hbc01.1, hbc01.2, zero_mul, zero_mul, sub_self, zero_sub, neg_neg,
      intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_nonpos measurableSet_Ioc fun x _ ↦ ?_
    have hdF : deriv Ffun (Ws x) ≤ c2Const ε γ K / 2 := by
      have h1 : HasDerivAt (fun y : ℝ ↦ 2 * K * y) (2 * K) (Ws x) := by
        simpa only [mul_one, id_eq] using (hasDerivAt_id (Ws x)).const_mul (2 * K)
      have h2 : HasDerivAt Ffun (2 * K + (deriv (uPotential ε δ) (Ws x) + (1 - γ))) (Ws x) := by
        rw [show Ffun = fun y : ℝ ↦ 2 * K * y + drift ε δ γ y from spdeDriftFun_def ε δ γ K]
        exact h1.add (hasDerivAt_drift (γ := γ) hε.ne' hδ (Ws x))
      rw [h2.deriv, c2Const_def]
      linarith [(deriv_uPotential_mem_Icc hε hε1 hδ (Ws x)).2]
    have hc2_half : deriv Ffun (Ws x) ≤ 0 := hdF.trans (by linarith)
    have hsq : 0 ≤ (deriv Ws x) ^ 2 := sq_nonneg _
    nlinarith
  let Mdom : ℝ := (1 / 2) * B2 + (1 / 2) * ((spdeDriftLipConst ε γ K) ^ 2 * B0)
  have hG_dom : ∀ N : ℕ, ∀ s ∈ Ioc (0 : ℝ) (h : ℝ), ‖G N s‖ ≤ Mdom := fun N s hs ↦ by
    have hs_le : s.toNNReal ≤ h := Real.toNNReal_le_iff_le_coe.mpr hs.2
    have hterm_dom : ∀ k : ℕ, |dirichletEig k * sineBasis.repr (w s.toNNReal) k *
        sineBasis.repr (spdeDriftOp ε δ γ K (w s.toNNReal)) k| ≤
        (1 / 2) * ((dirichletEig k) ^ (2 : ℝ) * (sineBasis.repr (w s.toNNReal) k) ^ 2) +
          (1 / 2) * (sineBasis.repr (spdeDriftOp ε δ γ K (w s.toNNReal)) k) ^ 2 := fun k ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg (dirichletEig_nonneg k)]
      have hsq := sq_nonneg (dirichletEig k * |sineBasis.repr (w s.toNNReal) k| -
        |sineBasis.repr (spdeDriftOp ε δ γ K (w s.toNNReal)) k|)
      have hr2 : (dirichletEig k) ^ (2 : ℝ) = (dirichletEig k) ^ 2 := Real.rpow_two _
      rw [hr2]; nlinarith [sq_abs (sineBasis.repr (w s.toNNReal) k),
        sq_abs (sineBasis.repr (spdeDriftOp ε δ γ K (w s.toNNReal)) k)]
    rw [Real.norm_eq_abs]
    have hle1 : |G N s| ≤ ∑ k ∈ Finset.range N,
        ((1 / 2) * ((dirichletEig k) ^ (2 : ℝ) * (sineBasis.repr (w s.toNNReal) k) ^ 2) +
          (1 / 2) * (sineBasis.repr (spdeDriftOp ε δ γ K (w s.toNNReal)) k) ^ 2) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ hterm_dom k)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hle1
    have hs2 := (sineBasis.inSpectralSpace_iff dirichletEig 2 (w s.toNNReal)).mp (hB2 _ hs_le).1
    have hb2_le : ∑ k ∈ Finset.range N,
        (dirichletEig k) ^ (2 : ℝ) * (sineBasis.repr (w s.toNNReal) k) ^ 2 ≤ B2 :=
      (hs2.sum_le_tsum _ fun k _ ↦
        mul_nonneg (Real.rpow_nonneg (dirichletEig_nonneg k) _) (sq_nonneg _)).trans
        (by rw [← sineBasis.spectralNormSq_def]; simpa only [Nat.cast_ofNat] using (hB2 _ hs_le).2)
    have hs0 := (sineBasis.inSpectralSpace_iff dirichletEig 0
      (spdeDriftOp ε δ γ K (w s.toNNReal))).mp
      (sineBasis.inSpectralSpace_zero_exp dirichletEig _)
    have hb0_le : ∑ k ∈ Finset.range N,
        (sineBasis.repr (spdeDriftOp ε δ γ K (w s.toNNReal)) k) ^ 2 ≤
        (spdeDriftLipConst ε γ K) ^ 2 * B0 := by
      have h1 : ∑ k ∈ Finset.range N,
          (sineBasis.repr (spdeDriftOp ε δ γ K (w s.toNNReal)) k) ^ 2 ≤
          ‖spdeDriftOp ε δ γ K (w s.toNNReal)‖ ^ 2 := by
        have hcongr : ∑ k ∈ Finset.range N,
            (sineBasis.repr (spdeDriftOp ε δ γ K (w s.toNNReal)) k) ^ 2 =
            ∑ k ∈ Finset.range N, (dirichletEig k) ^ (0 : ℝ) *
              (sineBasis.repr (spdeDriftOp ε δ γ K (w s.toNNReal)) k) ^ 2 :=
          Finset.sum_congr rfl fun k _ ↦ by rw [Real.rpow_zero, one_mul]
        rw [hcongr]
        refine (hs0.sum_le_tsum _ fun _ _ ↦ by positivity).trans_eq ?_
        rw [← sineBasis.spectralNormSq_def, ← sineBasis.spectralNorm_sq dirichletEig_nonneg 0,
          sineBasis.spectralNorm_zero_exp]
      have hlip := norm_spdeDriftOp_sub_le ε δ γ K (w s.toNNReal) 0
      rw [spdeDriftOp_zero, sub_zero, sub_zero] at hlip
      have hw0_sq : ‖w s.toNNReal‖ ^ 2 ≤ B0 := by
        have hh0 := (hB0 _ hs_le).2
        rwa [Nat.cast_zero, ← sineBasis.spectralNorm_sq dirichletEig_nonneg 0,
          sineBasis.spectralNorm_zero_exp] at hh0
      exact h1.trans ((pow_le_pow_left₀ (norm_nonneg _) hlip 2).trans (by rw [mul_pow]; gcongr))
    dsimp [Mdom]; linarith
  have hG_tend_int : Tendsto (fun N : ℕ ↦ ∫ s in (0 : ℝ)..(h : ℝ), G N s) atTop
      (𝓝 (∫ s in Ioc (0 : ℝ) (h : ℝ), G_lim s)) := by
    simp_rw [intervalIntegral.integral_of_le h.coe_nonneg]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Mdom)
      (fun N ↦ (hG_cont N).aestronglyMeasurable)
      (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      (fun N ↦ (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hG_dom N s hs)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
    have hs_le : s.toNNReal ≤ h := Real.toNNReal_le_iff_le_coe.mpr hs.2
    have hs_sum : Summable fun k : ℕ ↦ dirichletEig k * sineBasis.repr (w s.toNNReal) k *
        sineBasis.repr (spdeDriftOp ε δ γ K (w s.toNNReal)) k := by
      have hs2 := (sineBasis.inSpectralSpace_iff dirichletEig 2 (w s.toNNReal)).mp (hB2 _ hs_le).1
      have hs0 := (sineBasis.inSpectralSpace_iff dirichletEig 0
        (spdeDriftOp ε δ γ K (w s.toNNReal))).mp
        (sineBasis.inSpectralSpace_zero_exp dirichletEig _)
      refine Summable.of_norm_bounded (((hs2.mul_left (1 / 2)).add (hs0.mul_left (1 / 2))))
        fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (dirichletEig_nonneg k),
        Real.rpow_two, Real.rpow_zero, one_mul]
      have hsq := sq_nonneg (dirichletEig k * |sineBasis.repr (w s.toNNReal) k| -
        |sineBasis.repr (spdeDriftOp ε δ γ K (w s.toNNReal)) k|)
      nlinarith [sq_abs (sineBasis.repr (w s.toNNReal) k),
        sq_abs (sineBasis.repr (spdeDriftOp ε δ γ K (w s.toNNReal)) k)]
    exact hs_sum.hasSum.tendsto_sum_nat
  have hlim_nonpos : ∫ s in Ioc (0 : ℝ) (h : ℝ), G_lim s ≤ 0 := by
    refine setIntegral_nonpos measurableSet_Ioc fun s hs ↦ ?_
    have hs_eq : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1.le
    have h1 := hG_nonpos s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)
    rwa [hs_eq] at h1
  have hlhs_tend : Tendsto (fun N : ℕ ↦
      (∑ k ∈ Finset.range N, dirichletEig k * (sineBasis.repr (w h) k) ^ 2) -
        (∑ k ∈ Finset.range N, dirichletEig k * (sineBasis.repr v k) ^ 2)) atTop
      (𝓝 (sineBasis.spectralNormSq dirichletEig 1 (w h) -
        sineBasis.spectralNormSq dirichletEig 1 v)) := by
    have ht1 : Tendsto (fun N : ℕ ↦
        ∑ k ∈ Finset.range N, dirichletEig k * (sineBasis.repr (w h) k) ^ 2) atTop
        (𝓝 (sineBasis.spectralNormSq dirichletEig 1 (w h))) := by
      have hs := (sineBasis.inSpectralSpace_iff dirichletEig 1 (w h)).mp
        (hw_sm h).inSpectralSpace_one
      simpa only [sineBasis.spectralNormSq_def, Real.rpow_one] using hs.hasSum.tendsto_sum_nat
    have ht2 : Tendsto (fun N : ℕ ↦
        ∑ k ∈ Finset.range N, dirichletEig k * (sineBasis.repr v k) ^ 2) atTop
        (𝓝 (sineBasis.spectralNormSq dirichletEig 1 v)) := by
      have hs := (sineBasis.inSpectralSpace_iff dirichletEig 1 v).mp hv.inSpectralSpace_one
      simpa only [sineBasis.spectralNormSq_def, Real.rpow_one] using hs.hasSum.tendsto_sum_nat
    exact ht1.sub ht2
  have hsub_le : sineBasis.spectralNormSq dirichletEig 1 (w h) -
      sineBasis.spectralNormSq dirichletEig 1 v ≤
      2 * ∫ s in Ioc (0 : ℝ) (h : ℝ), G_lim s :=
    le_of_tendsto_of_tendsto hlhs_tend (hG_tend_int.const_mul 2) (Eventually.of_forall hN_step)
  change sineBasis.spectralNormSq dirichletEig 1 (w h) ≤ _
  linarith

private lemma isSmoothDirichletState_spdeLieTrotter {Ω : Type*} {ε δ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (γ : ℝ) {K M : ℝ} (hK : 0 < K) (hM : M ≠ 0)
    (u₀ : StateSpace) (B : ℕ → ℝ≥0 → Ω → ℝ) (ρ : ℝ) (t : ℝ≥0) (m : ℕ) :
    ∀ (j : ℕ) (ω : Ω),
      IsSmoothDirichletState (spdeLieTrotter ε δ γ K M hK.le u₀ B ρ t m j ω)
  | 0, ω => by
      rw [spdeLieTrotter_zero]
      exact isSmoothDirichletState_of_mem_galerkinSubspace
        ((sineBasis.mem_galerkinSubspace_iff m _).mpr
          (by apply sineBasis.repr.injective; ext k
              rw [sineBasis.repr_galerkinProj, sineBasis.repr_galerkinProj]
              split_ifs <;> ring))
  | j + 1, ω => fun r ↦ by
      rw [spdeLieTrotter_succ]
      have h1 := isSmoothDirichletState_spdeDetStep hε hε1 hδ γ hK hM (t / (m : ℝ≥0))
        (isSmoothDirichletState_spdeLieTrotter hε hε1 hδ γ hK hM u₀ B ρ t m j ω) r
      have h2 : IsSmoothDirichletState (spdeWienerInc B ρ t m j ω) :=
        isSmoothDirichletState_of_mem_galerkinSubspace
          ((sineBasis.mem_galerkinSubspace_iff m _).mpr
            (by apply sineBasis.repr.injective; ext k
                rw [sineBasis.repr_galerkinProj, repr_spdeWienerInc]
                split_ifs <;> simp))
      exact sineBasis.inSpectralSpace_add dirichletEig_nonneg (r : ℝ) h1 (h2 r)

private lemma spdeLieTrotter_h1_moments_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℕ → ℝ≥0 → Ω → ℝ} (hB : IsNormalCylindricalBrownian ℱ B P)
    {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (γ : ℝ) {K M ρ : ℝ}
    (hK : 0 < K) (hM : M ≠ 0) (hρ : 0 < ρ) (hc2 : c2Const ε γ K ≤ 0)
    {u₀ : StateSpace} (hu₀ : sineBasis.InSpectralSpace dirichletEig 1 u₀) (t : ℝ≥0) (m : ℕ) :
    let h : ℝ≥0 := t / (m : ℝ≥0)
    let A₀ : ℝ := sineBasis.spectralNormSq dirichletEig 1 u₀
    let S : ℝ := qPartialHalfNormSq ρ
    ∀ j ≤ m,
      let Y : Ω → StateSpace := spdeLieTrotter ε δ γ K M hK.le u₀ B ρ t m j
      let NY : Ω → ℝ := fun ω ↦ sineBasis.spectralNormSq dirichletEig 1 (Y ω)
      StronglyMeasurable[ℱ (spdeGridPt t m j)] Y ∧
      StronglyMeasurable[ℱ (spdeGridPt t m j)] NY ∧
      Integrable NY P ∧
      Integrable (fun ω ↦ (NY ω) ^ 2) P ∧
      (∫ ω, NY ω ∂P ≤ A₀ + S * (j : ℝ) * (h : ℝ)) ∧
      (∫ ω, (NY ω) ^ 2 ∂P ≤
        A₀ ^ 2 + 6 * S * A₀ * (j : ℝ) * (h : ℝ) +
          3 * S ^ 2 * ((j : ℝ) * ((j : ℝ) - 1) + (j : ℝ)) * (h : ℝ) ^ 2) := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  intro h A₀ S j hj
  have hS_nn : 0 ≤ S := by
    dsimp [S]; rw [qPartialHalfNormSq_def]
    exact tsum_nonneg fun k ↦ mul_nonneg (dirichletEig_nonneg k) (Real.exp_pos _).le
  have hA₀_nn : 0 ≤ A₀ := sineBasis.spectralNormSq_nonneg dirichletEig_nonneg 1 u₀
  have hnorm_sm : ∀ {t₀ : ℝ≥0} {Z : Ω → StateSpace}, StronglyMeasurable[ℱ t₀] Z →
      (∀ ω, sineBasis.InSpectralSpace dirichletEig 1 (Z ω)) →
      StronglyMeasurable[ℱ t₀] (fun ω ↦ sineBasis.spectralNormSq dirichletEig 1 (Z ω)) :=
    fun {t₀} {Z} hZ hZ_in ↦ by
      refine stronglyMeasurable_of_tendsto atTop
        (f := fun N ω ↦ ∑ k ∈ Finset.range N,
          (dirichletEig k) ^ (1 : ℝ) * (sineBasis.repr (Z ω) k) ^ 2)
        (fun N ↦ Finset.stronglyMeasurable_fun_sum _ fun k _ ↦ by
          have hk : StronglyMeasurable[ℱ t₀] (fun ω ↦ ⟪sineBasis k, Z ω⟫_ℝ) :=
            stronglyMeasurable_const.inner hZ
          simpa only [Pi.pow_apply, sineBasis.repr_apply_apply] using
            (hk.pow 2).const_mul ((dirichletEig k) ^ (1 : ℝ)))
        (tendsto_pi_nhds.mpr fun ω ↦ by
          rw [sineBasis.spectralNormSq_def]
          exact ((sineBasis.inSpectralSpace_iff dirichletEig 1 (Z ω)).mp
            (hZ_in ω)).hasSum.tendsto_sum_nat)
  induction j with
  | zero =>
    dsimp only
    have hY0_bd : sineBasis.spectralNormSq dirichletEig 1 (sineBasis.galerkinProj m u₀) ≤ A₀ := by
      have hs := (sineBasis.inSpectralSpace_iff dirichletEig 1 u₀).mp hu₀
      rw [sineBasis.spectralNormSq_def]
      have htsum : (∑' k : ℕ, (dirichletEig k) ^ (1 : ℝ) *
          (sineBasis.repr (sineBasis.galerkinProj m u₀) k) ^ 2) =
          ∑ k ∈ Finset.range m, (dirichletEig k) ^ (1 : ℝ) * (sineBasis.repr u₀ k) ^ 2 := by
        rw [tsum_eq_sum fun k hk ↦ by
          rw [sineBasis.repr_galerkinProj,
            ite_eq_right_iff.mpr fun hlt ↦ absurd (Finset.mem_range.mpr hlt) hk, zero_mul,
            zero_pow two_ne_zero, mul_zero]]
        exact Finset.sum_congr rfl fun k hk ↦ by
          rw [sineBasis.repr_galerkinProj, ite_eq_left_iff.mpr fun hn ↦
            absurd (Finset.mem_range.mp hk) hn, one_mul]
      rw [htsum]; dsimp [A₀]; rw [sineBasis.spectralNormSq_def]
      exact hs.sum_le_tsum _ fun k _ ↦
        mul_nonneg (Real.rpow_nonneg (dirichletEig_nonneg k) _) (sq_nonneg _)
    have hY0_eq : spdeLieTrotter ε δ γ K M hK.le u₀ B ρ t m 0 =
        fun _ : Ω ↦ sineBasis.galerkinProj m u₀ := funext fun ω ↦ spdeLieTrotter_zero ..
    rw [hY0_eq]; refine ⟨stronglyMeasurable_const, stronglyMeasurable_const, integrable_const _,
      integrable_const _, ?_, ?_⟩
    · simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, integral_const, probReal_univ,
        one_smul]; exact hY0_bd
    · simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, integral_const,
        probReal_univ, one_smul]
      exact pow_le_pow_left₀ (sineBasis.spectralNormSq_nonneg dirichletEig_nonneg 1 _) hY0_bd 2
  | succ j ih =>
    obtain ⟨hYj_sm, hNYj_sm, hNYj_int, hNYj2_int, hNYj_bd, hNYj2_bd⟩ := ih (Nat.le_of_succ_le hj)
    let tj := spdeGridPt t m j
    let tj1 := spdeGridPt t m (j + 1)
    have htj_le : tj ≤ tj1 := by dsimp [tj1, tj]; rw [spdeGridPt_succ t m j]; exact le_self_add
    have hsub_h : ((tj1 - tj : ℝ≥0) : ℝ) = (h : ℝ) := by
      dsimp [tj1, tj]; rw [spdeGridPt_succ t m j, add_tsub_cancel_left]
    let Yj : Ω → StateSpace := spdeLieTrotter ε δ γ K M hK.le u₀ B ρ t m j
    let W : Ω → StateSpace := fun ω ↦ spdeDetStep ε δ γ K M hK.le h (Yj ω)
    let Ξ : Ω → StateSpace := spdeWienerInc B ρ t m j
    have hW_sm_j : StronglyMeasurable[ℱ tj] W :=
      (continuous_spdeDetStep hε hε1 hδ γ hK.le M h).comp_stronglyMeasurable hYj_sm
    have hΞ_sm_j1 : StronglyMeasurable[ℱ tj1] Ξ :=
      Finset.stronglyMeasurable_fun_sum (Finset.range m) fun k _ ↦
        (stronglyMeasurable_const.mul ((hB.isCylindricalPreBrownian.stronglyAdapted k tj1).sub
          ((hB.isCylindricalPreBrownian.stronglyAdapted k tj).mono
            (ℱ.mono htj_le)))).smul_const (sineBasis k)
    have hY1_eq : spdeLieTrotter ε δ γ K M hK.le u₀ B ρ t m (j + 1) = W + Ξ :=
      funext fun ω ↦ spdeLieTrotter_succ ..
    have hY1_sm : StronglyMeasurable[ℱ tj1]
        (spdeLieTrotter ε δ γ K M hK.le u₀ B ρ t m (j + 1)) := by
      rw [hY1_eq]; exact (hW_sm_j.mono (ℱ.mono htj_le)).add hΞ_sm_j1
    have hW_smooth : ∀ ω, IsSmoothDirichletState (W ω) := fun ω ↦
      isSmoothDirichletState_spdeDetStep hε hε1 hδ γ hK hM h
        (isSmoothDirichletState_spdeLieTrotter hε hε1 hδ γ hK hM u₀ B ρ t m j ω)
    have hY1_smooth : ∀ ω, IsSmoothDirichletState
        (spdeLieTrotter ε δ γ K M hK.le u₀ B ρ t m (j + 1) ω) :=
      isSmoothDirichletState_spdeLieTrotter hε hε1 hδ γ hK hM u₀ B ρ t m (j + 1)
    let NW : Ω → ℝ := fun ω ↦ sineBasis.spectralNormSq dirichletEig 1 (W ω)
    let NY1 : Ω → ℝ := fun ω ↦
      sineBasis.spectralNormSq dirichletEig 1
        (spdeLieTrotter ε δ γ K M hK.le u₀ B ρ t m (j + 1) ω)
    have hNW_sm_j : StronglyMeasurable[ℱ tj] NW :=
      hnorm_sm hW_sm_j fun ω ↦ (hW_smooth ω).inSpectralSpace_one
    have hNY1_sm : StronglyMeasurable[ℱ tj1] NY1 :=
      hnorm_sm hY1_sm fun ω ↦ (hY1_smooth ω).inSpectralSpace_one
    have hNW_le : ∀ ω, NW ω ≤ sineBasis.spectralNormSq dirichletEig 1 (Yj ω) := fun ω ↦
      spectralNormSq_one_spdeDetStep_le_self hε hε1 hδ γ hK hM hc2 h
        (isSmoothDirichletState_spdeLieTrotter hε hε1 hδ γ hK hM u₀ B ρ t m j ω)
    have hNW_nn : ∀ ω, 0 ≤ NW ω := fun ω ↦
      sineBasis.spectralNormSq_nonneg dirichletEig_nonneg 1 (W ω)
    have hNW_int : Integrable NW P :=
      hNYj_int.mono' (hNW_sm_j.mono (ℱ.le tj)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hNW_nn ω)]; exact hNW_le ω)
    have hNW2_int : Integrable (fun ω ↦ (NW ω) ^ 2) P :=
      hNYj2_int.mono' ((hNW_sm_j.mono (ℱ.le tj)).aestronglyMeasurable.pow 2)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (hNW_nn ω) (hNW_le ω) 2)
    let wk : ℕ → Ω → ℝ := fun k ω ↦ Real.sqrt (dirichletEig k) * sineBasis.repr (W ω) k
    let vk : ℕ → ℝ := fun k ↦ dirichletEig k * Real.exp (-2 * dirichletEig k * ρ)
    let gk : ℕ → Ω → ℝ := fun k ω ↦
      Real.sqrt (dirichletEig k) * Real.exp (-dirichletEig k * ρ) * (B k tj1 ω - B k tj ω)
    let Cross : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range m, wk k ω * gk k ω
    let NΞ : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range m, (gk k ω) ^ 2
    have hvk_nn : ∀ k, 0 ≤ vk k := fun k ↦ mul_nonneg (dirichletEig_nonneg k) (Real.exp_pos _).le
    have hvk_sum_le : ∑ k ∈ Finset.range m, vk k ≤ S := by
      dsimp [S]; rw [qPartialHalfNormSq_def]
      have hs : Summable vk := by
        have hs0 := summable_exp_neg_dirichletEig hρ
        have hc : ∀ k, vk k ≤ ((1 : ℕ).factorial : ℝ) / ρ ^ 1 * Real.exp (-dirichletEig k * ρ) :=
          fun k ↦ by
            dsimp [vk]
            have h1 : dirichletEig k * Real.exp (-dirichletEig k * ρ) ≤ 1 / ρ := by
              let u := dirichletEig k * ρ
              have hu : u ≤ Real.exp u := by
                have := Real.add_one_le_exp u; linarith
              have hd : dirichletEig k ≤ (1 / ρ) * Real.exp u := by
                rw [one_div_mul_eq_div, le_div_iff₀ hρ]; linarith
              rw [show -dirichletEig k * ρ = -u by dsimp [u]; ring]
              calc dirichletEig k * Real.exp (-u) ≤ ((1 / ρ) * Real.exp u) * Real.exp (-u) :=
                    mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le
                _ = 1 / ρ := by
                    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
            have hexp2 : Real.exp (-2 * dirichletEig k * ρ) =
                Real.exp (-dirichletEig k * ρ) * Real.exp (-dirichletEig k * ρ) := by
              rw [← Real.exp_add]; congr 1; ring
            calc dirichletEig k * Real.exp (-2 * dirichletEig k * ρ)
                = (dirichletEig k * Real.exp (-dirichletEig k * ρ)) *
                    Real.exp (-dirichletEig k * ρ) := by rw [hexp2, mul_assoc]
              _ ≤ (1 / ρ) * Real.exp (-dirichletEig k * ρ) :=
                  mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
              _ = _ := by simp
        exact Summable.of_nonneg_of_le hvk_nn hc
          (((summable_exp_neg_dirichletEig (mul_pos two_pos (half_pos hρ))).congr
            fun k ↦ by congr 1; ring).mul_left _)
      exact hs.sum_le_tsum _ fun k _ ↦ hvk_nn k
    have hwk_sm_j : ∀ k, StronglyMeasurable[ℱ tj] (wk k) := fun k ↦ by
      have hk : StronglyMeasurable[ℱ tj] (fun ω ↦ ⟪sineBasis k, W ω⟫_ℝ) :=
        stronglyMeasurable_const.inner hW_sm_j
      simpa only [wk, sineBasis.repr_apply_apply] using
        hk.const_mul (Real.sqrt (dirichletEig k))
    have hwk_sq_le : ∀ k ω, (wk k ω) ^ 2 ≤ NW ω := fun k ω ↦ by
      have hs := (sineBasis.inSpectralSpace_iff dirichletEig 1 (W ω)).mp
        (hW_smooth ω).inSpectralSpace_one
      have hterm : (wk k ω) ^ 2 = (dirichletEig k) ^ (1 : ℝ) * (sineBasis.repr (W ω) k) ^ 2 := by
        dsimp [wk]; rw [mul_pow, Real.sq_sqrt (dirichletEig_nonneg k), Real.rpow_one]
      dsimp only [NW]; rw [hterm, sineBasis.spectralNormSq_def]
      exact (Finset.single_le_sum
        (fun i _ ↦ mul_nonneg (Real.rpow_nonneg (dirichletEig_nonneg i) _) (sq_nonneg _))
        (Finset.mem_singleton_self k)).trans
        (hs.sum_le_tsum {k} fun i _ ↦
          mul_nonneg (Real.rpow_nonneg (dirichletEig_nonneg i) _) (sq_nonneg _))
    have hwk_abs_le : ∀ k ω, |wk k ω| ≤ 1 + NW ω := fun k ω ↦ by
      have h1 := hwk_sq_le k ω
      have h2 : |wk k ω| ≤ 1 + |wk k ω| ^ 2 := by nlinarith [sq_nonneg (|wk k ω| - 1)]
      rw [sq_abs] at h2; linarith
    have hwk_int : ∀ k, Integrable (wk k) P := fun k ↦
      ((integrable_const 1).add hNW_int).mono'
        ((hwk_sm_j k).mono (ℱ.le tj)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hwk_abs_le k ω)
    have hwk2_int : ∀ k, Integrable (fun ω ↦ (wk k ω) ^ 2) P := fun k ↦
      hNW_int.mono' (((hwk_sm_j k).mono (ℱ.le tj)).aestronglyMeasurable.pow 2)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hwk_sq_le k ω)
    have hwk_mul_int : ∀ j' k, Integrable (fun ω ↦ wk j' ω * wk k ω) P := fun j' k ↦
      hNW_int.mono'
        ((((hwk_sm_j j').mono (ℱ.le tj)).mul
          ((hwk_sm_j k).mono (ℱ.le tj))).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          have hsq : 2 * (|wk j' ω| * |wk k ω|) ≤ |wk j' ω| ^ 2 + |wk k ω| ^ 2 := by
            nlinarith [sq_nonneg (|wk j' ω| - |wk k ω|)]
          rw [sq_abs, sq_abs] at hsq
          linarith [hwk_sq_le j' ω, hwk_sq_le k ω])
    have hNW_wk_int : ∀ k, Integrable (fun ω ↦ NW ω * wk k ω) P := fun k ↦
      (hNW_int.add (hNW2_int.const_mul 2)).mono'
        (((hNW_sm_j.mono (ℱ.le tj)).mul ((hwk_sm_j k).mono (ℱ.le tj))).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hNW_nn ω)]
          simp only [Pi.add_apply]
          have h1 : |wk k ω| ≤ 1 + |wk k ω| ^ 2 := by nlinarith [sq_nonneg (|wk k ω| - 1)]
          rw [sq_abs] at h1
          nlinarith [hNW_nn ω, hwk_sq_le k ω])
    have hgk_mom : ∀ k,
        (∀ n : ℕ, Integrable (fun ω ↦ (gk k ω) ^ n) P) ∧
        (∫ ω, gk k ω ∂P = 0) ∧
        (∫ ω, (gk k ω) ^ 2 ∂P = vk k * (h : ℝ)) ∧
        (∫ ω, (gk k ω) ^ 3 ∂P = 0) ∧
        (∫ ω, (gk k ω) ^ 4 ∂P = 3 * (vk k) ^ 2 * (h : ℝ) ^ 2) := fun k ↦ by
      obtain ⟨hint, hm1, hm2, hm3, hm4⟩ := brownian_inc_moments hB htj_le k
      rw [hsub_h] at hm2 hm4
      let c : ℝ := Real.sqrt (dirichletEig k) * Real.exp (-dirichletEig k * ρ)
      have hc2_eq : c ^ 2 = vk k := by
        dsimp [c, vk]; rw [mul_pow, Real.sq_sqrt (dirichletEig_nonneg k), ← Real.exp_nat_mul]
        congr 2; ring
      have hpow : ∀ n : ℕ, (fun ω ↦ (gk k ω) ^ n) =
          fun ω ↦ c ^ n * (B k tj1 ω - B k tj ω) ^ n := fun n ↦ by
        ext ω; dsimp [gk, c]; exact mul_pow _ _ n
      refine ⟨fun n ↦ by rw [hpow n]; exact (hint n).const_mul _, ?_, ?_, ?_, ?_⟩
      · change ∫ ω, c * (B k tj1 ω - B k tj ω) ∂P = 0
        rw [integral_const_mul, hm1, mul_zero]
      · rw [hpow 2, integral_const_mul, hm2, hc2_eq]
      · rw [hpow 3, integral_const_mul, hm3, mul_zero]
      · rw [hpow 4, integral_const_mul, hm4, show c ^ 4 = (c ^ 2) ^ 2 by ring, hc2_eq]; ring
    have hgk1 : ∀ k, Integrable (gk k) P := fun k ↦ by
      simpa only [pow_one] using (hgk_mom k).1 1
    have hind_ΔB : iIndepFun (fun (k : ℕ) ω ↦ B k tj1 ω - B k tj ω) P := by
      refine (hB.iIndepFun.comp (fun _ (p : ℝ≥0 → ℝ) ↦ p tj1 - p tj) fun _ ↦
        (measurable_pi_apply tj1).sub (measurable_pi_apply tj))
    have hind_gk : iIndepFun gk P := by
      refine (hind_ΔB.comp (fun k x ↦
        Real.sqrt (dirichletEig k) * Real.exp (-dirichletEig k * ρ) * x) fun _ ↦ by fun_prop)
    have hNY1_decomp : ∀ ω, NY1 ω = NW ω + 2 * Cross ω + NΞ ω := fun ω ↦ by
      have hsW := (sineBasis.inSpectralSpace_iff dirichletEig 1 (W ω)).mp
        (hW_smooth ω).inSpectralSpace_one
      have hsY1 : sineBasis.InSpectralSpace dirichletEig 1 (W ω + Ξ ω) := by
        simpa only [spdeLieTrotter_succ] using (hY1_smooth ω).inSpectralSpace_one
      have hsY1' := (sineBasis.inSpectralSpace_iff dirichletEig 1 (W ω + Ξ ω)).mp hsY1
      dsimp only [NY1]; rw [spdeLieTrotter_succ]
      have hsub_tsum : sineBasis.spectralNormSq dirichletEig 1 (W ω + Ξ ω) - NW ω =
          ∑' k : ℕ, ((dirichletEig k) ^ (1 : ℝ) * (sineBasis.repr (W ω + Ξ ω) k) ^ 2 -
            (dirichletEig k) ^ (1 : ℝ) * (sineBasis.repr (W ω) k) ^ 2) := by
        dsimp [NW]; rw [sineBasis.spectralNormSq_def, sineBasis.spectralNormSq_def,
          ← hsY1'.tsum_sub hsW]
      have hfin : (∑' k : ℕ, ((dirichletEig k) ^ (1 : ℝ) * (sineBasis.repr (W ω + Ξ ω) k) ^ 2 -
          (dirichletEig k) ^ (1 : ℝ) * (sineBasis.repr (W ω) k) ^ 2)) =
          2 * Cross ω + NΞ ω := by
        rw [tsum_eq_sum (s := Finset.range m) fun k hk ↦ by
          dsimp only [Ξ]
          rw [map_add, lp.coeFn_add, Pi.add_apply, repr_spdeWienerInc,
            ite_eq_right_iff.mpr fun hlt ↦ absurd (Finset.mem_range.mpr hlt) hk,
            add_zero, sub_self]]
        dsimp [Cross, NΞ, wk, gk]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        dsimp only [Ξ]
        rw [Real.rpow_one, map_add, lp.coeFn_add, Pi.add_apply, repr_spdeWienerInc,
          ite_eq_left_iff.mpr fun hn ↦ absurd (Finset.mem_range.mp hk) hn]
        have hsq_d : Real.sqrt (dirichletEig k) * Real.sqrt (dirichletEig k) = dirichletEig k :=
          Real.mul_self_sqrt (dirichletEig_nonneg k)
        calc dirichletEig k * (sineBasis.repr (W ω) k +
                Real.exp (-dirichletEig k * ρ) * (B k tj1 ω - B k tj ω)) ^ 2 -
              dirichletEig k * (sineBasis.repr (W ω) k) ^ 2
            = 2 * ((Real.sqrt (dirichletEig k) * Real.sqrt (dirichletEig k)) *
                sineBasis.repr (W ω) k *
                (Real.exp (-dirichletEig k * ρ) * (B k tj1 ω - B k tj ω))) +
              (Real.sqrt (dirichletEig k) * Real.sqrt (dirichletEig k)) *
                (Real.exp (-dirichletEig k * ρ) * (B k tj1 ω - B k tj ω)) ^ 2 := by
              rw [hsq_d]; ring
          _ = _ := by ring
      linarith
    have hCross_int : Integrable Cross P ∧ ∫ ω, Cross ω ∂P = 0 := by
      have hterm : ∀ k, Integrable (fun ω ↦ wk k ω * gk k ω) P ∧
          ∫ ω, wk k ω * gk k ω ∂P = 0 := fun k ↦
        integrable_and_integral_mul_zero_of_indepFun
          (indepFun_comp_brownian_inc hB htj_le
            (ψ := fun x ↦ Real.sqrt (dirichletEig k) * Real.exp (-dirichletEig k * ρ) * x k)
            (by fun_prop) (hwk_sm_j k).measurable)
          (hgk1 k) (hwk_int k) (hgk_mom k).2.1
      exact ⟨integrable_finsetSum _ fun k _ ↦ (hterm k).1,
        (integral_finsetSum _ fun k _ ↦ (hterm k).1).trans
          (Finset.sum_eq_zero fun k _ ↦ (hterm k).2)⟩
    have hNΞ_int : Integrable NΞ P ∧ ∫ ω, NΞ ω ∂P ≤ S * (h : ℝ) := by
      refine ⟨integrable_finsetSum _ fun k _ ↦ (hgk_mom k).1 2, ?_⟩
      rw [integral_finsetSum _ fun k _ ↦ (hgk_mom k).1 2]
      have hsum_eq : ∑ k ∈ Finset.range m, ∫ ω, (gk k ω) ^ 2 ∂P =
          (∑ k ∈ Finset.range m, vk k) * (h : ℝ) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ (hgk_mom k).2.2.1
      rw [hsum_eq]; exact mul_le_mul_of_nonneg_right hvk_sum_le h.coe_nonneg
    have hNY1_int : Integrable NY1 P :=
      ((hNW_int.add (hCross_int.1.const_mul 2)).add hNΞ_int.1).congr
        (Eventually.of_forall fun ω ↦ (hNY1_decomp ω).symm)
    have hNY1_exp_le : ∫ ω, NY1 ω ∂P ≤ A₀ + S * ((j + 1 : ℕ) : ℝ) * (h : ℝ) := by
      have hexp_eq : ∫ ω, NY1 ω ∂P =
          (∫ ω, NW ω ∂P) + 2 * (∫ ω, Cross ω ∂P) + ∫ ω, NΞ ω ∂P := by
        rw [integral_congr_ae (μ := P) (Eventually.of_forall hNY1_decomp),
          integral_add (f := fun ω ↦ NW ω + 2 * Cross ω) (g := NΞ)
            (hNW_int.add (hCross_int.1.const_mul 2)) hNΞ_int.1,
          integral_add (f := NW) (g := fun ω ↦ 2 * Cross ω) hNW_int (hCross_int.1.const_mul 2),
          integral_const_mul]
      have hNW_exp_le : ∫ ω, NW ω ∂P ≤ A₀ + S * (j : ℝ) * (h : ℝ) :=
        (integral_mono hNW_int hNYj_int hNW_le).trans hNYj_bd
      rw [hexp_eq, hCross_int.2, mul_zero, add_zero, Nat.cast_add, Nat.cast_one]
      linarith [hNΞ_int.2]
    have hNW_Cross_int : Integrable (fun ω ↦ NW ω * Cross ω) P ∧
        ∫ ω, NW ω * Cross ω ∂P = 0 := by
      have hfn : (fun ω ↦ NW ω * Cross ω) =
          fun ω ↦ ∑ k ∈ Finset.range m, (NW ω * wk k ω) * gk k ω := by
        ext ω; simp only [Cross, Finset.mul_sum, mul_assoc]
      have hterm : ∀ k, Integrable (fun ω ↦ (NW ω * wk k ω) * gk k ω) P ∧
          ∫ ω, (NW ω * wk k ω) * gk k ω ∂P = 0 := fun k ↦
        integrable_and_integral_mul_zero_of_indepFun
          (indepFun_comp_brownian_inc hB htj_le
            (ψ := fun x ↦ Real.sqrt (dirichletEig k) * Real.exp (-dirichletEig k * ρ) * x k)
            (by fun_prop) (hNW_sm_j.mul (hwk_sm_j k)).measurable)
          (hgk1 k) (hNW_wk_int k) (hgk_mom k).2.1
      rw [hfn]
      exact ⟨integrable_finsetSum _ fun k _ ↦ (hterm k).1,
        (integral_finsetSum _ fun k _ ↦ (hterm k).1).trans
          (Finset.sum_eq_zero fun k _ ↦ (hterm k).2)⟩
    have hNW_NΞ_int : Integrable (fun ω ↦ NW ω * NΞ ω) P ∧
        ∫ ω, NW ω * NΞ ω ∂P ≤ S * (h : ℝ) * ∫ ω, NW ω ∂P := by
      have hind := indepFun_comp_brownian_inc hB htj_le
        (ψ := fun x ↦ ∑ k ∈ Finset.range m,
          (Real.sqrt (dirichletEig k) * Real.exp (-dirichletEig k * ρ) * x k) ^ 2)
        (by fun_prop) hNW_sm_j.measurable
      have hp : Integrable (fun ω ↦ NΞ ω * NW ω) P := hind.integrable_mul hNΞ_int.1 hNW_int
      have hm : ∫ ω, NΞ ω * NW ω ∂P = (∫ ω, NΞ ω ∂P) * ∫ ω, NW ω ∂P :=
        integral_mul_of_indepFun_real hind hNΞ_int.1 hNW_int
      refine ⟨hp.congr (Eventually.of_forall fun _ ↦ mul_comm _ _), ?_⟩
      rw [(integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm (NW ω) (NΞ ω))).trans hm]
      exact mul_le_mul_of_nonneg_right hNΞ_int.2 (integral_nonneg hNW_nn)
    have hCross2_int : Integrable (fun ω ↦ (Cross ω) ^ 2) P ∧
        ∫ ω, (Cross ω) ^ 2 ∂P ≤ S * (h : ℝ) * ∫ ω, NW ω ∂P := by
      have hfn : (fun ω ↦ (Cross ω) ^ 2) = fun ω ↦
          ∑ j' ∈ Finset.range m, ∑ k ∈ Finset.range m,
            (wk j' ω * wk k ω) * (gk j' ω * gk k ω) := by
        ext ω; simp only [Cross, sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have hg_prod : ∀ j' k, Integrable (fun ω ↦ gk j' ω * gk k ω) P ∧
          ∫ ω, gk j' ω * gk k ω ∂P = if j' = k then vk k * (h : ℝ) else 0 := fun j' k ↦ by
        by_cases hjk : j' = k
        · subst hjk
          simpa only [← sq, ↓reduceIte] using ⟨(hgk_mom j').1 2, (hgk_mom j').2.2.1⟩
        · have hind_jk := hind_gk.indepFun hjk
          have hp : Integrable (fun ω ↦ gk j' ω * gk k ω) P :=
            hind_jk.integrable_mul (hgk1 j') (hgk1 k)
          have hm : ∫ ω, gk j' ω * gk k ω ∂P = (∫ ω, gk j' ω ∂P) * ∫ ω, gk k ω ∂P :=
            integral_mul_of_indepFun_real hind_jk (hgk1 j') (hgk1 k)
          rw [(hgk_mom j').2.1, zero_mul] at hm
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
          exact ⟨hp, hm⟩
      have hterm : ∀ j' k,
          Integrable (fun ω ↦ (wk j' ω * wk k ω) * (gk j' ω * gk k ω)) P ∧
          ∫ ω, (wk j' ω * wk k ω) * (gk j' ω * gk k ω) ∂P =
            if j' = k then (vk k * (h : ℝ)) * ∫ ω, (wk k ω) ^ 2 ∂P else 0 := fun j' k ↦ by
        have hind := indepFun_comp_brownian_inc hB htj_le
          (ψ := fun x ↦
            (Real.sqrt (dirichletEig j') * Real.exp (-dirichletEig j' * ρ) * x j') *
            (Real.sqrt (dirichletEig k) * Real.exp (-dirichletEig k * ρ) * x k))
          (by fun_prop) ((hwk_sm_j j').mul (hwk_sm_j k)).measurable
        have hp : Integrable (fun ω ↦ (gk j' ω * gk k ω) * (wk j' ω * wk k ω)) P :=
          hind.integrable_mul (hg_prod j' k).1 (hwk_mul_int j' k)
        have hm : ∫ ω, (gk j' ω * gk k ω) * (wk j' ω * wk k ω) ∂P =
            (∫ ω, gk j' ω * gk k ω ∂P) * ∫ ω, wk j' ω * wk k ω ∂P :=
          integral_mul_of_indepFun_real hind (hg_prod j' k).1 (hwk_mul_int j' k)
        refine ⟨hp.congr (Eventually.of_forall fun _ ↦ mul_comm _ _), ?_⟩
        rw [(integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)).trans hm,
          (hg_prod j' k).2]
        by_cases hjk : j' = k
        · subst hjk; simp [sq]
        · simp [hjk]
      rw [hfn]
      have hint_sum : Integrable (fun ω ↦ ∑ j' ∈ Finset.range m, ∑ k ∈ Finset.range m,
          (wk j' ω * wk k ω) * (gk j' ω * gk k ω)) P :=
        integrable_finsetSum _ fun j' _ ↦ integrable_finsetSum _ fun k _ ↦ (hterm j' k).1
      refine ⟨hint_sum, ?_⟩
      rw [integral_finsetSum _ fun j' _ ↦ integrable_finsetSum _ fun k _ ↦ (hterm j' k).1]
      have hdiag : (∑ j' ∈ Finset.range m, ∫ ω, (∑ k ∈ Finset.range m,
          (wk j' ω * wk k ω) * (gk j' ω * gk k ω)) ∂P) =
          ∑ k ∈ Finset.range m, (vk k * (h : ℝ)) * ∫ ω, (wk k ω) ^ 2 ∂P := by
        refine Finset.sum_congr rfl fun j' hj' ↦ ?_
        rw [integral_finsetSum _ fun k _ ↦ (hterm j' k).1,
          Finset.sum_congr rfl fun k _ ↦ (hterm j' k).2, Finset.sum_ite_eq,
          ite_eq_left_iff.mpr fun h ↦ absurd hj' h]
      rw [hdiag]
      have hvk_le_S : ∀ k ∈ Finset.range m, vk k ≤ S := fun k hk ↦
        (Finset.single_le_sum (fun i _ ↦ hvk_nn i) hk).trans hvk_sum_le
      calc ∑ k ∈ Finset.range m, (vk k * (h : ℝ)) * ∫ ω, (wk k ω) ^ 2 ∂P
          ≤ ∑ k ∈ Finset.range m, (S * (h : ℝ)) * ∫ ω, (wk k ω) ^ 2 ∂P :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hvk_le_S k hk) h.coe_nonneg)
              (integral_nonneg fun _ ↦ sq_nonneg _)
        _ = (S * (h : ℝ)) * ∫ ω, (∑ k ∈ Finset.range m, (wk k ω) ^ 2) ∂P := by
            rw [← Finset.mul_sum, integral_finsetSum _ fun k _ ↦ hwk2_int k]
        _ ≤ (S * (h : ℝ)) * ∫ ω, NW ω ∂P := by
            refine mul_le_mul_of_nonneg_left
              (integral_mono (integrable_finsetSum _ fun k _ ↦ hwk2_int k) hNW_int fun ω ↦ ?_)
              (mul_nonneg hS_nn h.coe_nonneg)
            have hsW := (sineBasis.inSpectralSpace_iff dirichletEig 1 (W ω)).mp
              (hW_smooth ω).inSpectralSpace_one
            have hcongr : ∑ k ∈ Finset.range m, (wk k ω) ^ 2 =
                ∑ k ∈ Finset.range m, (dirichletEig k) ^ (1 : ℝ) * (sineBasis.repr (W ω) k) ^ 2 :=
              Finset.sum_congr rfl fun k _ ↦ by
                dsimp [wk]; rw [mul_pow, Real.sq_sqrt (dirichletEig_nonneg k), Real.rpow_one]
            dsimp only [NW]; rw [hcongr, sineBasis.spectralNormSq_def]
            exact hsW.sum_le_tsum _ fun i _ ↦
              mul_nonneg (Real.rpow_nonneg (dirichletEig_nonneg i) _) (sq_nonneg _)
    have hCross_NΞ_int : Integrable (fun ω ↦ Cross ω * NΞ ω) P ∧
        ∫ ω, Cross ω * NΞ ω ∂P = 0 := by
      have hfn : (fun ω ↦ Cross ω * NΞ ω) = fun ω ↦
          ∑ j' ∈ Finset.range m, ∑ k ∈ Finset.range m, wk j' ω * (gk j' ω * (gk k ω) ^ 2) := by
        ext ω; simp only [Cross, NΞ, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      have hg3 : ∀ j' k, Integrable (fun ω ↦ gk j' ω * (gk k ω) ^ 2) P ∧
          ∫ ω, gk j' ω * (gk k ω) ^ 2 ∂P = 0 := fun j' k ↦ by
        by_cases hjk : j' = k
        · subst hjk
          have heq : (fun ω ↦ gk j' ω * (gk j' ω) ^ 2) = fun ω ↦ (gk j' ω) ^ 3 := by ext ω; ring
          rw [heq]; exact ⟨(hgk_mom j').1 3, (hgk_mom j').2.2.2.1⟩
        · have hind_jk := (hind_gk.indepFun hjk).comp measurable_id (measurable_id.pow_const 2)
          have hp : Integrable (fun ω ↦ gk j' ω * (gk k ω) ^ 2) P :=
            hind_jk.integrable_mul (hgk1 j') ((hgk_mom k).1 2)
          have hm : ∫ ω, gk j' ω * (gk k ω) ^ 2 ∂P =
              (∫ ω, gk j' ω ∂P) * ∫ ω, (gk k ω) ^ 2 ∂P :=
            integral_mul_of_indepFun_real hind_jk (hgk1 j') ((hgk_mom k).1 2)
          rw [(hgk_mom j').2.1, zero_mul] at hm
          exact ⟨hp, hm⟩
      have hterm : ∀ j' k, Integrable (fun ω ↦ wk j' ω * (gk j' ω * (gk k ω) ^ 2)) P ∧
          ∫ ω, wk j' ω * (gk j' ω * (gk k ω) ^ 2) ∂P = 0 := fun j' k ↦
        integrable_and_integral_mul_zero_of_indepFun
          (indepFun_comp_brownian_inc hB htj_le
            (ψ := fun x ↦
              (Real.sqrt (dirichletEig j') * Real.exp (-dirichletEig j' * ρ) * x j') *
              (Real.sqrt (dirichletEig k) * Real.exp (-dirichletEig k * ρ) * x k) ^ 2)
            (by fun_prop) (hwk_sm_j j').measurable)
          (hg3 j' k).1 (hwk_int j') (hg3 j' k).2
      rw [hfn]
      refine ⟨integrable_finsetSum _ fun j' _ ↦ integrable_finsetSum _ fun k _ ↦ (hterm j' k).1,
        (integral_finsetSum _ fun j' _ ↦ integrable_finsetSum _ fun k _ ↦ (hterm j' k).1).trans
          (Finset.sum_eq_zero fun j' _ ↦ (integral_finsetSum _ fun k _ ↦ (hterm j' k).1).trans
            (Finset.sum_eq_zero fun k _ ↦ (hterm j' k).2))⟩
    have hNΞ2_int : Integrable (fun ω ↦ (NΞ ω) ^ 2) P ∧
        ∫ ω, (NΞ ω) ^ 2 ∂P ≤ 3 * S ^ 2 * (h : ℝ) ^ 2 := by
      have hfn : (fun ω ↦ (NΞ ω) ^ 2) = fun ω ↦
          ∑ j' ∈ Finset.range m, ∑ k ∈ Finset.range m, (gk j' ω) ^ 2 * (gk k ω) ^ 2 := by
        ext ω; rw [sq]; simp only [NΞ, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm
      have hg4 : ∀ j' k, Integrable (fun ω ↦ (gk j' ω) ^ 2 * (gk k ω) ^ 2) P ∧
          ∫ ω, (gk j' ω) ^ 2 * (gk k ω) ^ 2 ∂P ≤ 3 * vk j' * vk k * (h : ℝ) ^ 2 := fun j' k ↦ by
        by_cases hjk : j' = k
        · subst hjk
          have heq : (fun ω ↦ (gk j' ω) ^ 2 * (gk j' ω) ^ 2) = fun ω ↦ (gk j' ω) ^ 4 := by
            ext ω; ring
          rw [heq]; exact ⟨(hgk_mom j').1 4, (((hgk_mom j').2.2.2.2).trans (by ring)).le⟩
        · have hind_jk := (hind_gk.indepFun hjk).comp
            (measurable_id.pow_const 2) (measurable_id.pow_const 2)
          have hp : Integrable (fun ω ↦ (gk j' ω) ^ 2 * (gk k ω) ^ 2) P :=
            hind_jk.integrable_mul ((hgk_mom j').1 2) ((hgk_mom k).1 2)
          have hm : ∫ ω, (gk j' ω) ^ 2 * (gk k ω) ^ 2 ∂P =
              (∫ ω, (gk j' ω) ^ 2 ∂P) * ∫ ω, (gk k ω) ^ 2 ∂P :=
            integral_mul_of_indepFun_real hind_jk ((hgk_mom j').1 2) ((hgk_mom k).1 2)
          rw [(hgk_mom j').2.2.1, (hgk_mom k).2.2.1] at hm
          refine ⟨hp, hm.le.trans ?_⟩
          have : 0 ≤ vk j' * vk k * (h : ℝ) ^ 2 :=
            mul_nonneg (mul_nonneg (hvk_nn j') (hvk_nn k)) (sq_nonneg _)
          linarith
      rw [hfn]
      refine ⟨integrable_finsetSum _ fun j' _ ↦ integrable_finsetSum _ fun k _ ↦ (hg4 j' k).1, ?_⟩
      rw [integral_finsetSum _ fun j' _ ↦ integrable_finsetSum _ fun k _ ↦ (hg4 j' k).1]
      calc ∑ j' ∈ Finset.range m, ∫ ω, (∑ k ∈ Finset.range m, (gk j' ω) ^ 2 * (gk k ω) ^ 2) ∂P
          ≤ ∑ j' ∈ Finset.range m, ∑ k ∈ Finset.range m, 3 * vk j' * vk k * (h : ℝ) ^ 2 :=
            Finset.sum_le_sum fun j' _ ↦ by
              rw [integral_finsetSum _ fun k _ ↦ (hg4 j' k).1]
              exact Finset.sum_le_sum fun k _ ↦ (hg4 j' k).2
        _ = 3 * (∑ k ∈ Finset.range m, vk k) ^ 2 * (h : ℝ) ^ 2 := by
            simp only [sq, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ 3 * S ^ 2 * (h : ℝ) ^ 2 := by
            have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun k _ ↦ hvk_nn k) hvk_sum_le 2
            nlinarith [sq_nonneg (h : ℝ)]
    let S14 : Ω → ℝ := fun ω ↦
      (NW ω) ^ 2 + 4 * (Cross ω) ^ 2 + (NΞ ω) ^ 2 + 2 * (NW ω * NΞ ω)
    have hNY1_sq_eq : ∀ ω,
        (NY1 ω) ^ 2 = (S14 ω + 4 * (NW ω * Cross ω)) + 4 * (Cross ω * NΞ ω) := fun ω ↦ by
      dsimp [S14]; rw [hNY1_decomp ω]; ring
    have h14_int : Integrable S14 P :=
      ((hNW2_int.add (hCross2_int.1.const_mul 4)).add hNΞ2_int.1).add (hNW_NΞ_int.1.const_mul 2)
    have hNY12_int : Integrable (fun ω ↦ (NY1 ω) ^ 2) P :=
      ((h14_int.add (hNW_Cross_int.1.const_mul 4)).add (hCross_NΞ_int.1.const_mul 4)).congr
        (Eventually.of_forall fun ω ↦ (hNY1_sq_eq ω).symm)
    refine ⟨hY1_sm, hNY1_sm, hNY1_int, hNY12_int, hNY1_exp_le, ?_⟩
    have hexp_sq : ∫ ω, (NY1 ω) ^ 2 ∂P =
        (∫ ω, (NW ω) ^ 2 ∂P) + 4 * (∫ ω, (Cross ω) ^ 2 ∂P) + (∫ ω, (NΞ ω) ^ 2 ∂P) +
          2 * (∫ ω, NW ω * NΞ ω ∂P) := by
      rw [integral_congr_ae (μ := P) (Eventually.of_forall hNY1_sq_eq),
        integral_add (f := fun ω ↦ S14 ω + 4 * (NW ω * Cross ω))
          (g := fun ω ↦ 4 * (Cross ω * NΞ ω))
          (h14_int.add (hNW_Cross_int.1.const_mul 4)) (hCross_NΞ_int.1.const_mul 4),
        integral_add (f := S14) (g := fun ω ↦ 4 * (NW ω * Cross ω))
          h14_int (hNW_Cross_int.1.const_mul 4),
        integral_const_mul, integral_const_mul, hNW_Cross_int.2, hCross_NΞ_int.2,
        mul_zero, add_zero, add_zero]
      dsimp [S14]
      rw [integral_add (f := fun ω ↦ (NW ω) ^ 2 + 4 * (Cross ω) ^ 2 + (NΞ ω) ^ 2)
          (g := fun ω ↦ 2 * (NW ω * NΞ ω))
          ((hNW2_int.add (hCross2_int.1.const_mul 4)).add hNΞ2_int.1)
          (hNW_NΞ_int.1.const_mul 2),
        integral_add (f := fun ω ↦ (NW ω) ^ 2 + 4 * (Cross ω) ^ 2)
          (g := fun ω ↦ (NΞ ω) ^ 2) (hNW2_int.add (hCross2_int.1.const_mul 4)) hNΞ2_int.1,
        integral_add (f := fun ω ↦ (NW ω) ^ 2) (g := fun ω ↦ 4 * (Cross ω) ^ 2)
          hNW2_int (hCross2_int.1.const_mul 4),
        integral_const_mul, integral_const_mul]
    have hNW2_exp_le : ∫ ω, (NW ω) ^ 2 ∂P ≤
        A₀ ^ 2 + 6 * S * A₀ * (j : ℝ) * (h : ℝ) +
          3 * S ^ 2 * ((j : ℝ) * ((j : ℝ) - 1) + (j : ℝ)) * (h : ℝ) ^ 2 :=
      (integral_mono hNW2_int hNYj2_int fun ω ↦ pow_le_pow_left₀ (hNW_nn ω) (hNW_le ω) 2).trans
        hNYj2_bd
    have hNW_exp_le : ∫ ω, NW ω ∂P ≤ A₀ + S * (j : ℝ) * (h : ℝ) :=
      (integral_mono hNW_int hNYj_int hNW_le).trans hNYj_bd
    have h6_step : 6 * (S * (h : ℝ) * ∫ ω, NW ω ∂P) ≤
        6 * S * (h : ℝ) * (A₀ + S * (j : ℝ) * (h : ℝ)) := by
      have : 0 ≤ 6 * S * (h : ℝ) := mul_nonneg (mul_nonneg (by positivity) hS_nn) h.coe_nonneg
      nlinarith
    rw [hexp_sq, Nat.cast_add, Nat.cast_one]
    nlinarith [hNW2_exp_le, hCross2_int.2, hNW_NΞ_int.2, hNΞ2_int.2, h6_step]

/-- **Theorem 3.4 (`\label{thm:diffestima}`, `tex:645-651`, first and second spatial-gradient
moment bounds)**: under `c2Const ε γ K ≤ 0`, for any `u ∈ C_c^∞((0, 1))` and `t ≥ 0`:
- `E[‖∂_x X(t)‖_{L²}²] ≤ ‖∂_x u‖_{L²}² + ‖Q_{∂ρ}^{1/2}‖₂² t`, and
- `E[‖∂_x X(t)‖_{L²}⁴] ≤ r1Bound K ρ u t`. -/
theorem integral_deriv_spdePointwise_sq_and_pow_four_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : IsNormalCylindricalBrownian ℱ B P) {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (γ : ℝ) {K M ρ : ℝ} (hK : 0 < K) (hM : M ≠ 0) (hρ : 0 < ρ)
    (hc2 : c2Const ε γ K ≤ 0) {u : ℝ → ℝ} (hu : IsCompactlySupportedSmooth01 u) (t : ℝ≥0) :
    let u₀ : StateSpace := toStateSpaceOfCont u hu.contDiff.continuous
    let Dsq : Ω → ℝ := fun ω ↦
      ∫ x in (0 : ℝ)..1, (deriv (spdePointwise ε δ γ K M ρ u₀ B t ω) x) ^ 2
    Integrable Dsq P ∧
      (∫ ω, Dsq ω ∂P ≤ (∫ x in (0 : ℝ)..1, (deriv u x) ^ 2) + qPartialHalfNormSq ρ * (t : ℝ)) ∧
      Integrable (fun ω ↦ (Dsq ω) ^ 2) P ∧
      (∫ ω, (Dsq ω) ^ 2 ∂P ≤ r1Bound K ρ u (t : ℝ)) := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  dsimp only
  let u₀ : StateSpace := toStateSpaceOfCont u hu.contDiff.continuous
  have hu₀_sm : IsSmoothDirichletState u₀ := isSmoothDirichletState_toStateSpaceOfCont hu
  let A₀ : ℝ := sineBasis.spectralNormSq dirichletEig 1 u₀
  let Au : ℝ := ∫ x in (0 : ℝ)..1, (deriv u x) ^ 2
  let S : ℝ := qPartialHalfNormSq ρ
  have hS_nn : 0 ≤ S := by
    dsimp [S]; rw [qPartialHalfNormSq_def]
    exact tsum_nonneg fun k ↦ mul_nonneg (dirichletEig_nonneg k) (Real.exp_pos _).le
  have hA₀_le_Au : A₀ ≤ Au := by
    have hs := (sineBasis.inSpectralSpace_iff dirichletEig 1 u₀).mp hu₀_sm.inSpectralSpace_one
    dsimp [A₀]; rw [sineBasis.spectralNormSq_def]
    refine hs.tsum_le_of_sum_range_le fun N ↦ ?_
    have hcongr : ∑ k ∈ Finset.range N, (dirichletEig k) ^ (1 : ℝ) * (sineBasis.repr u₀ k) ^ 2 =
        ∑ k ∈ Finset.range N, (dirichletEig k) ^ 1 *
          (Real.sqrt 2 * ∫ x in (0 : ℝ)..1, TauCeti.PDE.dirichletSineMode k x * u x) ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [Real.rpow_one, pow_one, repr_toStateSpaceOfCont hu.contDiff.continuous k]
    rw [hcongr]
    exact sum_dirichletEig_pow_mul_sq_le_integral_iterate_deriv hu.contDiff
      (fun j ↦ iterate_deriv_zero_one_of_compactSupport hu (2 * j)) 1 N
  have hA₀_nn : 0 ≤ A₀ := sineBasis.spectralNormSq_nonneg dirichletEig_nonneg 1 u₀
  have hX_sm : AEStronglyMeasurable (spdeMildSol ε δ γ K M ρ u₀ B t) P :=
    ((stronglyAdapted_spdeMildSol hB ε δ γ K M ρ u₀ t).mono (ℱ.le t)).aestronglyMeasurable
  let Φ : ℕ → StateSpace → ℝ := fun M_cut v ↦
    ∑ k ∈ Finset.range M_cut, (dirichletEig k) ^ (1 : ℝ) * (sineBasis.repr v k) ^ 2
  have hΦ_cont : ∀ M_cut : ℕ, Continuous (Φ M_cut) := fun M_cut ↦ by
    have hc : Continuous fun v : StateSpace ↦ ∑ k ∈ Finset.range M_cut,
        (dirichletEig k) ^ (1 : ℝ) * (⟪sineBasis k, v⟫_ℝ) ^ 2 := by fun_prop
    simpa only [Φ, sineBasis.repr_apply_apply] using hc
  have hΦ_nn : ∀ M_cut v, 0 ≤ Φ M_cut v := fun M_cut v ↦
    Finset.sum_nonneg fun k _ ↦
      mul_nonneg (Real.rpow_nonneg (dirichletEig_nonneg k) _) (sq_nonneg _)
  have hΦ_le_spec : ∀ M_cut {v : StateSpace},
      sineBasis.InSpectralSpace dirichletEig 1 v →
      Φ M_cut v ≤ sineBasis.spectralNormSq dirichletEig 1 v := fun M_cut {v} hv ↦ by
    rw [sineBasis.spectralNormSq_def]
    exact ((sineBasis.inSpectralSpace_iff dirichletEig 1 v).mp hv).sum_le_tsum _
      fun k _ ↦ mul_nonneg (Real.rpow_nonneg (dirichletEig_nonneg k) _) (sq_nonneg _)
  have hcut_bd : ∀ M_cut : ℕ,
      Integrable (fun ω ↦ Φ M_cut (spdeMildSol ε δ γ K M ρ u₀ B t ω)) P ∧
      (∫ ω, Φ M_cut (spdeMildSol ε δ γ K M ρ u₀ B t ω) ∂P ≤ Au + S * (t : ℝ)) ∧
      Integrable (fun ω ↦ (Φ M_cut (spdeMildSol ε δ γ K M ρ u₀ B t ω)) ^ 2) P ∧
      (∫ ω, (Φ M_cut (spdeMildSol ε δ γ K M ρ u₀ B t ω)) ^ 2 ∂P ≤ r1Bound K ρ u (t : ℝ)) :=
    fun M_cut ↦ by
      have hm_step : ∀ m : ℕ,
          let Ym : Ω → StateSpace :=
            spdeLieTrotter ε δ γ K M hK.le u₀ B ρ t (m + 1) (m + 1)
          Integrable (fun ω ↦ Φ M_cut (Ym ω)) P ∧
          (∫ ω, Φ M_cut (Ym ω) ∂P ≤ Au + S * (t : ℝ)) ∧
          Integrable (fun ω ↦ (Φ M_cut (Ym ω)) ^ 2) P ∧
          (∫ ω, (Φ M_cut (Ym ω)) ^ 2 ∂P ≤ r1Bound K ρ u (t : ℝ)) := fun m ↦ by
        obtain ⟨hYm_sm, _, hNY_int, hNY2_int, hNY_bd, hNY2_bd⟩ :=
          spdeLieTrotter_h1_moments_le hB hε hε1 hδ γ hK hM hρ hc2 hu₀_sm.inSpectralSpace_one t
            (m + 1) (m + 1) le_rfl
        let Ym : Ω → StateSpace := spdeLieTrotter ε δ γ K M hK.le u₀ B ρ t (m + 1) (m + 1)
        have hYm_smooth : ∀ ω, IsSmoothDirichletState (Ym ω) :=
          isSmoothDirichletState_spdeLieTrotter hε hε1 hδ γ hK hM u₀ B ρ t (m + 1) (m + 1)
        have hΦ_Ym_sm : AEStronglyMeasurable (fun ω ↦ Φ M_cut (Ym ω)) P :=
          ((hΦ_cont M_cut).comp_stronglyMeasurable
            (hYm_sm.mono (ℱ.le _))).aestronglyMeasurable
        have hΦ1_int : Integrable (fun ω ↦ Φ M_cut (Ym ω)) P :=
          hNY_int.mono' hΦ_Ym_sm (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hΦ_nn M_cut _)]
            exact hΦ_le_spec M_cut (hYm_smooth ω).inSpectralSpace_one)
        have hΦ2_int : Integrable (fun ω ↦ (Φ M_cut (Ym ω)) ^ 2) P :=
          hNY2_int.mono' (hΦ_Ym_sm.pow 2) (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (hΦ_nn M_cut _)
              (hΦ_le_spec M_cut (hYm_smooth ω).inSpectralSpace_one) 2)
        have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hmh : ((m + 1 : ℕ) : ℝ) * (((t / ((m + 1 : ℕ) : ℝ≥0) : ℝ≥0) : ℝ)) = (t : ℝ) := by
          simp only [NNReal.coe_div, NNReal.coe_natCast]; exact mul_div_cancel₀ (t : ℝ) hm1_ne
        have h1_le : ∫ ω, Φ M_cut (Ym ω) ∂P ≤ Au + S * (t : ℝ) := by
          refine (integral_mono hΦ1_int hNY_int fun ω ↦
            hΦ_le_spec M_cut (hYm_smooth ω).inSpectralSpace_one).trans (hNY_bd.trans ?_)
          rw [mul_assoc S, hmh]; linarith
        have h2_le : ∫ ω, (Φ M_cut (Ym ω)) ^ 2 ∂P ≤ r1Bound K ρ u (t : ℝ) := by
          refine (integral_mono hΦ2_int hNY2_int fun ω ↦
            pow_le_pow_left₀ (hΦ_nn M_cut _)
              (hΦ_le_spec M_cut (hYm_smooth ω).inSpectralSpace_one) 2).trans (hNY2_bd.trans ?_)
          let h_r : ℝ := ((t / ((m + 1 : ℕ) : ℝ≥0) : ℝ≥0) : ℝ)
          have hmh' : ((m + 1 : ℕ) : ℝ) * h_r = (t : ℝ) := hmh
          have hsq_mh : (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) + ((m + 1 : ℕ) : ℝ)) *
              h_r ^ 2 = (t : ℝ) ^ 2 := by
            calc (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) + ((m + 1 : ℕ) : ℝ)) * h_r ^ 2
                = (((m + 1 : ℕ) : ℝ) * h_r) ^ 2 := by ring
              _ = (t : ℝ) ^ 2 := by rw [hmh']
          have halg : A₀ ^ 2 + 6 * S * A₀ * ((m + 1 : ℕ) : ℝ) * h_r +
              3 * S ^ 2 * (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) + ((m + 1 : ℕ) : ℝ)) *
                h_r ^ 2 = A₀ ^ 2 + 6 * S * (A₀ * (t : ℝ) + S * (t : ℝ) ^ 2 / 2) := by
            linear_combination 6 * S * A₀ * hmh' + 3 * S ^ 2 * hsq_mh
          change _ ≤ r1Bound K ρ u (t : ℝ)
          rw [halg, r1Bound_apply]
          have hAu_nn : 0 ≤ Au := hA₀_nn.trans hA₀_le_Au
          have h1 : A₀ ^ 2 ≤ Au ^ 2 := pow_le_pow_left₀ hA₀_nn hA₀_le_Au 2
          have h2 : A₀ * (t : ℝ) + S * (t : ℝ) ^ 2 / 2 ≤ Au * (t : ℝ) + S * (t : ℝ) ^ 2 / 2 := by
            linarith [mul_le_mul_of_nonneg_right hA₀_le_Au t.coe_nonneg]
          have h3 : 0 ≤ Au * (t : ℝ) + S * (t : ℝ) ^ 2 / 2 :=
            add_nonneg (mul_nonneg hAu_nn t.coe_nonneg)
              (div_nonneg (mul_nonneg hS_nn (sq_nonneg _)) zero_le_two)
          change _ ≤ Au ^ 2 + (8 * K + 6 * S) * (Au * (t : ℝ) + S * (t : ℝ) ^ 2 / 2)
          nlinarith
        exact ⟨hΦ1_int, h1_le, hΦ2_int, h2_le⟩
      have hae_Φ : ∀ᵐ ω ∂P, Tendsto
          (fun m : ℕ ↦ Φ M_cut
            (spdeLieTrotter ε δ γ K M hK.le u₀ B ρ t (m + 1) (m + 1) ω))
          atTop (𝓝 (Φ M_cut (spdeMildSol ε δ γ K M ρ u₀ B t ω))) := by
        filter_upwards [ae_mem_goodBrownianEvent hB] with ω hω
        exact ((hΦ_cont M_cut).tendsto _).comp (tendsto_spdeLieTrotter ε δ γ hK.le M hρ u₀ hω t)
      obtain ⟨h1_i, h1_b⟩ := integrable_and_integral_le_of_ae_tendsto
        (fun _ ω ↦ hΦ_nn M_cut _) (fun ω ↦ hΦ_nn M_cut _)
        (fun m ↦ (hm_step m).1) ((hΦ_cont M_cut).comp_aestronglyMeasurable hX_sm)
        (fun m ↦ (hm_step m).2.1) tendsto_const_nhds hae_Φ
      obtain ⟨h2_i, h2_b⟩ := integrable_and_integral_le_of_ae_tendsto
        (fun _ _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)
        (fun m ↦ (hm_step m).2.2.1) (((hΦ_cont M_cut).comp_aestronglyMeasurable hX_sm).pow 2)
        (fun m ↦ (hm_step m).2.2.2) tendsto_const_nhds (hae_Φ.mono fun _ h ↦ h.pow 2)
      exact ⟨h1_i, h1_b, h2_i, h2_b⟩
  let Dsq : Ω → ℝ := fun ω ↦
    ∫ x in (0 : ℝ)..1, (deriv (spdePointwise ε δ γ K M ρ u₀ B t ω) x) ^ 2
  have hDsq_nn : ∀ ω, 0 ≤ Dsq ω := fun ω ↦
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hae_M : ∀ᵐ ω ∂P, Tendsto (fun M_cut : ℕ ↦ Φ M_cut (spdeMildSol ε δ γ K M ρ u₀ B t ω))
      atTop (𝓝 (Dsq ω)) := by
    filter_upwards [ae_mem_goodBrownianEvent hB] with ω hω
    have hsm_ω := isSmoothDirichletState_spdeMildSol hε hε1 hδ γ hK hM hρ hu₀_sm hω t
    have hparseval := integral_deriv_sineSeriesEval_sq hsm_ω
    change Tendsto _ atTop (𝓝 (∫ x in (0 : ℝ)..1,
      (deriv (sineSeriesEval (spdeMildSol ε δ γ K M ρ u₀ B t ω)) x) ^ 2))
    rw [hparseval, sineBasis.spectralNormSq_def]
    exact ((sineBasis.inSpectralSpace_iff dirichletEig 1 _).mp
      hsm_ω.inSpectralSpace_one).hasSum.tendsto_sum_nat
  have hDsq_meas : AEStronglyMeasurable Dsq P :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun M_cut ↦ (hΦ_cont M_cut).comp_aestronglyMeasurable hX_sm) hae_M
  obtain ⟨hD1_i, hD1_b⟩ := integrable_and_integral_le_of_ae_tendsto
    (fun M_cut ω ↦ hΦ_nn M_cut _) hDsq_nn
    (fun M_cut ↦ (hcut_bd M_cut).1) hDsq_meas
    (fun M_cut ↦ (hcut_bd M_cut).2.1) tendsto_const_nhds hae_M
  obtain ⟨hD2_i, hD2_b⟩ := integrable_and_integral_le_of_ae_tendsto
    (fun _ _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)
    (fun M_cut ↦ (hcut_bd M_cut).2.2.1) (hDsq_meas.pow 2)
    (fun M_cut ↦ (hcut_bd M_cut).2.2.2) tendsto_const_nhds (hae_M.mono fun _ h ↦ h.pow 2)
  exact ⟨hD1_i, hD1_b, hD2_i, hD2_b⟩

/-- **Theorem 3.4(a) (`\label{thm:diffestima}`, `tex:647-648`)**: second spatial-derivative moment
bound under `c2Const ε γ K ≤ 0`. -/
theorem integral_deriv_spdePointwise_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : IsNormalCylindricalBrownian ℱ B P) {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (γ : ℝ) {K M ρ : ℝ} (hK : 0 < K) (hM : M ≠ 0) (hρ : 0 < ρ)
    (hc2 : c2Const ε γ K ≤ 0) {u : ℝ → ℝ} (hu : IsCompactlySupportedSmooth01 u) (t : ℝ≥0) :
    ∫ ω, (∫ x in (0 : ℝ)..1,
      (deriv (spdePointwise ε δ γ K M ρ
        (toStateSpaceOfCont u hu.contDiff.continuous) B t ω) x) ^ 2) ∂P ≤
      (∫ x in (0 : ℝ)..1, (deriv u x) ^ 2) + qPartialHalfNormSq ρ * (t : ℝ) :=
  (integral_deriv_spdePointwise_sq_and_pow_four_le hB hε hε1 hδ γ hK hM hρ hc2 hu t).2.1

/-- **Theorem 3.4(b) (`\label{thm:diffestima}`, `tex:649-650`)**: fourth spatial-derivative moment
bound under `c2Const ε γ K ≤ 0`. -/
theorem integral_deriv_spdePointwise_pow_four_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : IsNormalCylindricalBrownian ℱ B P) {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (γ : ℝ) {K M ρ : ℝ} (hK : 0 < K) (hM : M ≠ 0) (hρ : 0 < ρ)
    (hc2 : c2Const ε γ K ≤ 0) {u : ℝ → ℝ} (hu : IsCompactlySupportedSmooth01 u) (t : ℝ≥0) :
    ∫ ω, (∫ x in (0 : ℝ)..1,
      (deriv (spdePointwise ε δ γ K M ρ
        (toStateSpaceOfCont u hu.contDiff.continuous) B t ω) x) ^ 2) ^ 2 ∂P ≤
      r1Bound K ρ u (t : ℝ) :=
  (integral_deriv_spdePointwise_sq_and_pow_four_le hB hε hε1 hδ γ hK hM hρ hc2 hu t).2.2.2

private lemma integrable_deriv_spdePointwise_sq_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : IsNormalCylindricalBrownian ℱ B P) {K : ℝ} (hK : 4 ≤ K)
    {u₀ : StateSpace} (hu₀ : IsSmoothDirichletState u₀) :
    Integrable (fun ω ↦ ∫ x in (0 : ℝ)..1,
      (deriv (spdePointwise 1 1 1 K 2 1 u₀ B 1 ω) x) ^ 2) P := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hK_pos : 0 < K := by linarith
  obtain ⟨hXc_lp, _⟩ := memLp_and_integral_norm_sq_spdeMildSol_le_c2 hB zero_lt_one le_rfl
    zero_lt_one 1 hK_pos.le 2 zero_lt_one u₀ 1
  let Xc : Ω → StateSpace := spdeMildSol 1 1 1 K 2 1 u₀ B 1
  let Dsq : Ω → ℝ := fun ω ↦ ∫ x in (0 : ℝ)..1, (deriv (spdePointwise 1 1 1 K 2 1 u₀ B 1 ω) x) ^ 2
  let Φc : ℕ → Ω → ℝ := fun M_cut ω ↦
    ∑ k ∈ Finset.range M_cut, dirichletEig k * (sineBasis.repr (Xc ω) k) ^ 2
  have hsq_le_norm : ∀ (ω : Ω) (k : ℕ),
      (sineBasis.repr (Xc ω) k) ^ 2 ≤ ‖Xc ω‖ ^ 2 := fun ω k ↦ by
    have hs := sineBasis.summable_norm_sq_inner (Xc ω)
    rw [← sineBasis.tsum_norm_sq_inner, sineBasis.repr_apply_apply,
      ← sq_abs (⟪sineBasis k, Xc ω⟫_ℝ), ← Real.norm_eq_abs]
    exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_singleton_self k)).trans
      (hs.sum_le_tsum {k} fun _ _ ↦ sq_nonneg _)
  have hmode_int_bd : ∀ k : ℕ,
      Integrable (fun ω ↦ dirichletEig k * (sineBasis.repr (Xc ω) k) ^ 2) P ∧
      ∫ ω, dirichletEig k * (sineBasis.repr (Xc ω) k) ^ 2 ∂P ≤
        (if k < 5 then dirichletEig k * ∫ ω, ‖Xc ω‖ ^ 2 ∂P else 0) +
        (dirichletEig k) ^ (1 : ℝ) * (sineBasis.repr u₀ k) ^ 2 +
        dirichletEig k * Real.exp (-2 * dirichletEig k * 1) := fun k ↦ by
    have hk_sm : AEStronglyMeasurable (fun ω ↦ sineBasis.repr (Xc ω) k) P := by
      simpa only [Function.comp_def, sineBasis.repr_apply_apply] using
        (continuous_const.inner continuous_id : Continuous fun v : StateSpace ↦
          ⟪sineBasis k, v⟫_ℝ).comp_aestronglyMeasurable hXc_lp.aestronglyMeasurable
    have hk_int : Integrable (fun ω ↦ dirichletEig k * (sineBasis.repr (Xc ω) k) ^ 2) P :=
      (hXc_lp.norm.integrable_sq.const_mul (dirichletEig k)).mono'
        ((hk_sm.pow 2).const_mul _) (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (dirichletEig_nonneg k),
            abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hsq_le_norm ω k) (dirichletEig_nonneg k))
    refine ⟨hk_int, ?_⟩
    by_cases hk5 : k < 5
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk5 h]
      have h1 : ∫ ω, dirichletEig k * (sineBasis.repr (Xc ω) k) ^ 2 ∂P ≤
          dirichletEig k * ∫ ω, ‖Xc ω‖ ^ 2 ∂P := by
        rw [← integral_const_mul]
        exact integral_mono hk_int (hXc_lp.norm.integrable_sq.const_mul _) fun ω ↦
          mul_le_mul_of_nonneg_left (hsq_le_norm ω k) (dirichletEig_nonneg k)
      have h2 : 0 ≤ (dirichletEig k) ^ (1 : ℝ) * (sineBasis.repr u₀ k) ^ 2 +
          dirichletEig k * Real.exp (-2 * dirichletEig k * 1) :=
        add_nonneg (mul_nonneg (Real.rpow_nonneg (dirichletEig_nonneg k) _) (sq_nonneg _))
          (mul_nonneg (dirichletEig_nonneg k) (Real.exp_pos _).le)
      linarith
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk5, zero_add]
      have hk_ge : 5 ≤ k := not_lt.mp hk5
      have hdamp1 : 1 < ouModeDamping K 2 1 k := by
        rw [ouModeDamping_apply, spdeEigenvalue_apply, dirichletEig_apply]
        have hk6 : (6 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk_ge
        have hk_pi : 18 ≤ ((k : ℝ) + 1) * π := by nlinarith [Real.pi_gt_d2]
        nlinarith [show (324 : ℝ) ≤ (((k : ℝ) + 1) * π) ^ 2 by nlinarith]
      have hlaw := hasLaw_repr_spdeMildSol_one hB zero_lt_one 1 hK_pos.le 2 zero_lt_one u₀
        1 (zero_lt_one.trans hdamp1)
      have hcomp := hlaw.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
      simp only [Function.comp_apply, integral_sq_gaussianReal, ornsteinUhlenbeckMean_apply,
        sub_zero, zero_add, NNReal.coe_one, ouModeVar_apply] at hcomp
      rw [coe_ornsteinUhlenbeckVar (zero_lt_one.trans hdamp1) zero_le_one, ouModeSigma_apply]
        at hcomp
      have hv_le : ((Real.exp (-dirichletEig k * 1)) ^ 2 / (2 * ouModeDamping K 2 1 k)) *
          (1 - Real.exp (-2 * ouModeDamping K 2 1 k * 1)) ≤
          Real.exp (-2 * dirichletEig k * 1) := by
        have hexp_sq : (Real.exp (-dirichletEig k * 1)) ^ 2 =
            Real.exp (-2 * dirichletEig k * 1) := by rw [← Real.exp_nat_mul]; congr 1; ring
        have h1m : 1 - Real.exp (-2 * ouModeDamping K 2 1 k * 1) ≤ 1 := by
          linarith [Real.exp_pos (-2 * ouModeDamping K 2 1 k * 1)]
        have hdiv_le : Real.exp (-2 * dirichletEig k * 1) / (2 * ouModeDamping K 2 1 k) ≤
            Real.exp (-2 * dirichletEig k * 1) :=
          div_le_self (Real.exp_pos _).le (by linarith)
        rw [hexp_sq]
        exact (mul_le_of_le_one_right
          (div_nonneg (Real.exp_pos _).le (by linarith)) h1m).trans hdiv_le
      have hm_le : (Real.exp (-ouModeDamping K 2 1 k * 1) * sineBasis.repr u₀ k) ^ 2 ≤
          (sineBasis.repr u₀ k) ^ 2 := by
        rw [mul_pow]
        have hexp1 : (Real.exp (-ouModeDamping K 2 1 k * 1)) ^ 2 ≤ 1 := by
          have hle1 : Real.exp (-ouModeDamping K 2 1 k * 1) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by linarith)
          nlinarith [Real.exp_pos (-ouModeDamping K 2 1 k * 1)]
        nlinarith [sq_nonneg (sineBasis.repr u₀ k)]
      change ∫ ω, dirichletEig k * (sineBasis.repr (Xc ω) k) ^ 2 ∂P ≤ _
      rw [integral_const_mul, hcomp, Real.rpow_one]
      exact (mul_le_mul_of_nonneg_left (add_le_add hv_le hm_le)
        (dirichletEig_nonneg k)).trans_eq (by ring)
  let Ctot : ℝ := (∑ k ∈ Finset.range 5, dirichletEig k * ∫ ω, ‖Xc ω‖ ^ 2 ∂P) +
    sineBasis.spectralNormSq dirichletEig 1 u₀ + qPartialHalfNormSq 1
  have hae_Φc : ∀ᵐ ω ∂P, Tendsto (fun M_cut ↦ Φc M_cut ω) atTop (𝓝 (Dsq ω)) := by
    filter_upwards [ae_mem_goodBrownianEvent hB] with ω hω
    have hsm_ω := isSmoothDirichletState_spdeMildSol zero_lt_one le_rfl zero_lt_one 1
      hK_pos two_ne_zero zero_lt_one hu₀ hω 1
    rw [show Dsq ω = sineBasis.spectralNormSq dirichletEig 1 (Xc ω) from
      integral_deriv_sineSeriesEval_sq hsm_ω, sineBasis.spectralNormSq_def]
    have hs := (sineBasis.inSpectralSpace_iff dirichletEig 1 (Xc ω)).mp hsm_ω.inSpectralSpace_one
    simpa only [Φc, Real.rpow_one] using hs.hasSum.tendsto_sum_nat
  have hDsq_meas : AEStronglyMeasurable Dsq P :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun M_cut ↦ (integrable_finsetSum _ fun k _ ↦ (hmode_int_bd k).1).aestronglyMeasurable)
      hae_Φc
  exact (integrable_and_integral_le_of_ae_tendsto (B := fun _ ↦ Ctot) (b := Ctot)
    (fun M_cut ω ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (dirichletEig_nonneg k) (sq_nonneg _))
    (fun ω ↦ intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
    (fun M_cut ↦ integrable_finsetSum _ fun k _ ↦ (hmode_int_bd k).1)
    hDsq_meas
    (fun M_cut ↦ by
      rw [integral_finsetSum _ fun k _ ↦ (hmode_int_bd k).1]
      refine (Finset.sum_le_sum fun k _ ↦ (hmode_int_bd k).2).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hs1 : ∑ k ∈ Finset.range M_cut,
          (if k < 5 then dirichletEig k * ∫ ω, ‖Xc ω‖ ^ 2 ∂P else 0) ≤
          ∑ k ∈ Finset.range 5, dirichletEig k * ∫ ω, ‖Xc ω‖ ^ 2 ∂P := by
        rw [← Finset.sum_filter]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
          fun k _ _ ↦ mul_nonneg (dirichletEig_nonneg k) (integral_nonneg fun _ ↦ sq_nonneg _)
      have hs2 : ∑ k ∈ Finset.range M_cut,
          (dirichletEig k) ^ (1 : ℝ) * (sineBasis.repr u₀ k) ^ 2 ≤
          sineBasis.spectralNormSq dirichletEig 1 u₀ := by
        rw [sineBasis.spectralNormSq_def]
        exact ((sineBasis.inSpectralSpace_iff dirichletEig 1 u₀).mp
          hu₀.inSpectralSpace_one).sum_le_tsum _
          fun k _ ↦ mul_nonneg (Real.rpow_nonneg (dirichletEig_nonneg k) _) (sq_nonneg _)
      have hs3 : ∑ k ∈ Finset.range M_cut, dirichletEig k * Real.exp (-2 * dirichletEig k * 1) ≤
          qPartialHalfNormSq 1 := by
        rw [qPartialHalfNormSq_def]
        have hs_q : Summable fun k : ℕ ↦ dirichletEig k * Real.exp (-2 * dirichletEig k * 1) := by
          refine Summable.of_nonneg_of_le
            (fun k ↦ mul_nonneg (dirichletEig_nonneg k) (Real.exp_pos _).le)
            (fun k ↦ by
              have hu : dirichletEig k ≤ Real.exp (dirichletEig k) := by
                linarith [Real.add_one_le_exp (dirichletEig k)]
              calc dirichletEig k * Real.exp (-2 * dirichletEig k * 1)
                  ≤ Real.exp (dirichletEig k) * Real.exp (-2 * dirichletEig k * 1) :=
                    mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le
                _ = Real.exp (-dirichletEig k * 1) := by
                    rw [← Real.exp_add]; congr 1; ring)
            (summable_exp_neg_dirichletEig one_pos)
        exact hs_q.sum_le_tsum _ fun k _ ↦ mul_nonneg (dirichletEig_nonneg k) (Real.exp_pos _).le
      dsimp [Ctot]; linarith)
    tendsto_const_nhds hae_Φc).1

/-- **Case-1 Counterexample**: when the proof's sign assumption
`c2Const ε γ K ≤ 0` (`tex:692`) is omitted (`c2Const ε γ K > 0`), the second-moment bound of
Theorem 3.4 fails for every normal cylindrical Brownian motion `(ℱ, B, P)`. -/
theorem not_thm_diffestima_without_c2_nonpos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : IsNormalCylindricalBrownian ℱ B P) :
    ∃ (ε δ γ K M ρ : ℝ) (u : ℝ → ℝ) (hu : IsCompactlySupportedSmooth01 u),
      0 < ε ∧ ε ≤ 1 ∧ 0 < δ ∧ 0 < K ∧ 0 < M ∧ 0 < ρ ∧ 0 < c2Const ε γ K ∧
      (∫ x in (0 : ℝ)..1, (deriv u x) ^ 2) + qPartialHalfNormSq ρ * ((1 : ℝ≥0) : ℝ) <
        ∫ ω, (∫ x in (0 : ℝ)..1,
          (deriv (spdePointwise ε δ γ K M ρ
            (toStateSpaceOfCont u hu.contDiff.continuous) B 1 ω) x) ^ 2) ∂P := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let u1 : ℝ → ℝ := fun x ↦ jTildeDelta (1 / 4) (x - 1 / 2)
  have hu1_cd : ContDiff ℝ (⊤ : ℕ∞) u1 :=
    (contDiff_jTildeDelta (n := ⊤) (1 / 4)).comp (contDiff_id.sub contDiff_const)
  have hu1_supp : IsCompactlySupportedSmooth01 u1 := by
    refine ⟨hu1_cd, Subset.trans (closure_minimal (fun x hx ↦ ?_) isClosed_Icc)
      (Icc_subset_Ioo (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (3 / 4 : ℝ) < 1))⟩
    by_contra hnot
    apply Function.mem_support.mp hx
    dsimp [u1]
    refine jTildeDelta_eq_zero_of_le_abs (by norm_num : (0 : ℝ) < 1 / 4) ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hlt | hgt
    · exact le_trans (by linarith) (neg_le_abs _)
    · exact le_trans (by linarith) (le_abs_self _)
  let u1_L2 : StateSpace := toStateSpaceOfCont u1 hu1_cd.continuous
  let a0 : ℝ := sineBasis.repr u1_L2 0
  have ha0_pos : 0 < a0 := by
    dsimp [a0, u1_L2]; rw [repr_toStateSpaceOfCont hu1_cd.continuous 0]
    have hmode0_cont : Continuous (TauCeti.PDE.dirichletSineMode 0) := by
      rw [show TauCeti.PDE.dirichletSineMode 0 = fun x ↦ Real.sin (((0 : ℝ) + 1) * π * x) from
        funext fun x ↦ by simp [TauCeti.PDE.dirichletSineMode_apply]]
      fun_prop
    refine mul_pos (Real.sqrt_pos.mpr two_pos)
      (intervalIntegral.integral_pos zero_lt_one
        (hmode0_cont.mul hu1_cd.continuous).continuousOn
        (fun x hx ↦ mul_nonneg (by
          rw [TauCeti.PDE.dirichletSineMode_apply, Nat.cast_zero, zero_add, one_mul]
          exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hx.1.le)
            (by nlinarith [pi_pos, hx.2]))
          (jTildeDelta_nonneg (by norm_num) _))
        ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩)
    rw [TauCeti.PDE.dirichletSineMode_apply, Nat.cast_zero]
    have hsin : 0 < Real.sin (((0 : ℝ) + 1) * π * (1 / 2)) := by
      rw [show ((0 : ℝ) + 1) * π * (1 / 2) = π / 2 by ring, Real.sin_pi_div_two]; norm_num
    have hj0 : 0 < u1 (1 / 2) := by
      dsimp [u1]
      rw [sub_self, jTildeDelta_apply, jTilde_apply, zero_div, jBump_eq_exp (by norm_num)]
      exact mul_pos (by norm_num) (mul_pos jHat_pos (Real.exp_pos _))
    exact mul_pos hsin hj0
  let Du1 : ℝ := ∫ x in (0 : ℝ)..1, (deriv u1 x) ^ 2
  have hDu1_nn : 0 ≤ Du1 := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  let K : ℝ := Du1 / a0 ^ 2 + 4
  have hK_ge4 : 4 ≤ K := by dsimp [K]; linarith [div_nonneg hDu1_nn (sq_nonneg a0)]
  have hK_pos : 0 < K := by linarith
  have hc2_pos : 0 < c2Const 1 1 K := by rw [c2Const_def]; linarith
  let d0 : ℝ := ouModeDamping K 2 1 0
  have hd0_neg : -d0 ≥ Du1 / a0 ^ 2 + 1 := by
    dsimp [d0]; rw [ouModeDamping_apply, spdeEigenvalue_apply, dirichletEig_apply, Nat.cast_zero]
    have h1 : K / (4 * 2 ^ 2) * ((0 + 1) * π) ^ 2 ≤ K := by
      have : ((0 + 1) * π) ^ 2 ≤ 16 := by nlinarith [pi_pos, Real.pi_lt_four]
      nlinarith
    dsimp [K] at h1 ⊢; linarith
  have hexp_gt : Du1 + a0 ^ 2 ≤ (1 / 2) * π ^ 2 * (Real.exp (-d0)) ^ 2 * a0 ^ 2 := by
    have hexp_lb : 1 + (-d0) ≤ Real.exp (-d0) := by linarith [Real.add_one_le_exp (-d0)]
    have hx1 : 1 ≤ -d0 := by linarith [div_nonneg hDu1_nn (sq_nonneg a0)]
    have hexp2 : 2 * (1 + (-d0)) ≤ (Real.exp (-d0)) ^ 2 := by
      nlinarith [pow_le_pow_left₀ (by linarith) hexp_lb 2, mul_self_le_mul_self zero_le_one hx1]
    have hpi2 : 4 ≤ (1 / 2) * π ^ 2 := by nlinarith [Real.pi_gt_d2]
    have hprod : 8 * (1 + (-d0)) * a0 ^ 2 ≤ (1 / 2) * π ^ 2 * (Real.exp (-d0)) ^ 2 * a0 ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith [hexp2, hpi2, sq_nonneg (Real.exp (-d0))])
        (sq_nonneg a0)
    have hlhs : Du1 + a0 ^ 2 ≤ 8 * (1 + (-d0)) * a0 ^ 2 := by
      have hdiv_eq : (Du1 / a0 ^ 2) * a0 ^ 2 = Du1 :=
        div_mul_cancel₀ Du1 (pow_ne_zero 2 ha0_pos.ne')
      nlinarith [mul_le_mul_of_nonneg_right hd0_neg (sq_nonneg a0)]
    linarith
  obtain ⟨hZ0_lp, _⟩ := memLp_and_integral_norm_sq_spdeMildSol_le_c2 hB zero_lt_one le_rfl
    zero_lt_one 1 hK_pos.le 2 zero_lt_one 0 1
  let EZ0 : ℝ := ∫ ω, ‖spdeMildSol 1 1 1 K 2 1 0 B 1 ω‖ ^ 2 ∂P
  have hEZ0_nn : 0 ≤ EZ0 := integral_nonneg fun _ ↦ sq_nonneg _
  let c : ℝ := Real.sqrt ((π ^ 2 * EZ0 + qPartialHalfNormSq 1 + 1) / a0 ^ 2) + 1
  let uc : ℝ → ℝ := fun x ↦ c * u1 x
  have huc_supp : IsCompactlySupportedSmooth01 uc :=
    ⟨contDiff_const.mul hu1_cd,
      (closure_minimal
        (fun x hx ↦ subset_tsupport u1 fun h0 ↦
          Function.mem_support.mp hx (by dsimp [uc]; rw [h0, mul_zero]))
        (isClosed_tsupport u1)).trans hu1_supp.tsupport_subset⟩
  refine ⟨1, 1, 1, K, 2, 1, uc, huc_supp, zero_lt_one, le_rfl, zero_lt_one, hK_pos, two_pos,
    zero_lt_one, hc2_pos, ?_⟩
  let uc_L2 : StateSpace := toStateSpaceOfCont uc huc_supp.contDiff.continuous
  have huc_eq : uc_L2 = c • u1_L2 := by
    apply Lp.ext
    filter_upwards [coeFn_toStateSpaceOfCont huc_supp.contDiff.continuous,
      Lp.coeFn_smul c u1_L2, coeFn_toStateSpaceOfCont hu1_cd.continuous] with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
  have hDuc : ∫ x in (0 : ℝ)..1, (deriv uc x) ^ 2 = c ^ 2 * Du1 := by
    have hd_eq : (fun x ↦ (deriv uc x) ^ 2) = fun x ↦ c ^ 2 * (deriv u1 x) ^ 2 := funext fun x ↦ by
      have hd : HasDerivAt uc (c * deriv u1 x) x :=
        (((contDiff_infty_iff_deriv.mp hu1_cd).1 x).hasDerivAt).const_mul c
      rw [hd.deriv]; ring
    rw [hd_eq, intervalIntegral.integral_const_mul]
  let Dsq_c : Ω → ℝ := fun ω ↦
    ∫ x in (0 : ℝ)..1, (deriv (spdePointwise 1 1 1 K 2 1 uc_L2 B 1 ω) x) ^ 2
  let lb_fn : Ω → ℝ := fun ω ↦
    (1 / 2) * π ^ 2 * (Real.exp (-d0)) ^ 2 * c ^ 2 * a0 ^ 2 -
      π ^ 2 * ‖spdeMildSol 1 1 1 K 2 1 0 B 1 ω‖ ^ 2
  have hlb_int : Integrable lb_fn P :=
    (integrable_const _).sub (hZ0_lp.norm.integrable_sq.const_mul _)
  have hae_lb : lb_fn ≤ᵐ[P] Dsq_c := by
    filter_upwards [ae_mem_goodBrownianEvent hB] with ω hω
    have hsm_ω := isSmoothDirichletState_spdeMildSol zero_lt_one le_rfl zero_lt_one 1
      hK_pos two_ne_zero zero_lt_one (isSmoothDirichletState_toStateSpaceOfCont huc_supp) hω 1
    have hparseval : Dsq_c ω =
        sineBasis.spectralNormSq dirichletEig 1 (spdeMildSol 1 1 1 K 2 1 uc_L2 B 1 ω) :=
      integral_deriv_sineSeriesEval_sq hsm_ω
    have hk0 : dirichletEig 0 * (sineBasis.repr (spdeMildSol 1 1 1 K 2 1 uc_L2 B 1 ω) 0) ^ 2 ≤
        Dsq_c ω := by
      rw [hparseval, sineBasis.spectralNormSq_def]
      have hs := (sineBasis.inSpectralSpace_iff dirichletEig 1 _).mp hsm_ω.inSpectralSpace_one
      have ht0 : (dirichletEig 0) ^ (1 : ℝ) *
          (sineBasis.repr (spdeMildSol 1 1 1 K 2 1 uc_L2 B 1 ω) 0) ^ 2 =
          dirichletEig 0 * (sineBasis.repr (spdeMildSol 1 1 1 K 2 1 uc_L2 B 1 ω) 0) ^ 2 := by
        rw [Real.rpow_one]
      rw [← ht0]
      exact (Finset.single_le_sum
        (fun i _ ↦ mul_nonneg (Real.rpow_nonneg (dirichletEig_nonneg i) _) (sq_nonneg _))
        (Finset.mem_singleton_self 0)).trans
        (hs.sum_le_tsum {0} fun i _ ↦
          mul_nonneg (Real.rpow_nonneg (dirichletEig_nonneg i) _) (sq_nonneg _))
    have hY_c := repr_spdeMildSol_one zero_lt_one 1 hK_pos.le 2 zero_lt_one uc_L2 hω 1 0
    have hY_0 := repr_spdeMildSol_one zero_lt_one 1 hK_pos.le 2 zero_lt_one 0 hω 1 0
    have hou_sub : sineBasis.repr (spdeMildSol 1 1 1 K 2 1 uc_L2 B 1 ω) 0 =
        Real.exp (-d0) * (c * a0) + sineBasis.repr (spdeMildSol 1 1 1 K 2 1 0 B 1 ω) 0 := by
      rw [hY_c, hY_0, huc_eq, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        map_zero, lp.coeFn_zero, Pi.zero_apply, ornsteinUhlenbeckPathwise_apply,
        ornsteinUhlenbeckPathwise_apply]
      dsimp [d0, a0]; simp only [mul_one]; ring
    have hz_le : (sineBasis.repr (spdeMildSol 1 1 1 K 2 1 0 B 1 ω) 0) ^ 2 ≤
        ‖spdeMildSol 1 1 1 K 2 1 0 B 1 ω‖ ^ 2 := by
      have hs := sineBasis.summable_norm_sq_inner (spdeMildSol 1 1 1 K 2 1 0 B 1 ω)
      rw [← sineBasis.tsum_norm_sq_inner]
      have ht : (sineBasis.repr (spdeMildSol 1 1 1 K 2 1 0 B 1 ω) 0) ^ 2 =
          ‖⟪sineBasis 0, spdeMildSol 1 1 1 K 2 1 0 B 1 ω⟫_ℝ‖ ^ 2 := by
        rw [sineBasis.repr_apply_apply, ← sq_abs (⟪sineBasis 0, _⟫_ℝ), Real.norm_eq_abs]
      rw [ht]
      exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_singleton_self 0)).trans
        (hs.sum_le_tsum {0} fun _ _ ↦ sq_nonneg _)
    have hquad : (1 / 2) * (Real.exp (-d0) * (c * a0)) ^ 2 -
        (sineBasis.repr (spdeMildSol 1 1 1 K 2 1 0 B 1 ω) 0) ^ 2 ≤
        (sineBasis.repr (spdeMildSol 1 1 1 K 2 1 uc_L2 B 1 ω) 0) ^ 2 := by
      rw [hou_sub]
      linarith [sq_nonneg (Real.exp (-d0) * (c * a0) +
        2 * sineBasis.repr (spdeMildSol 1 1 1 K 2 1 0 B 1 ω) 0)]
    have hd0_eig : dirichletEig 0 = π ^ 2 := by rw [dirichletEig_apply]; ring
    rw [hd0_eig] at hk0; dsimp [lb_fn]; nlinarith [sq_nonneg π]
  have hDsq_int : Integrable Dsq_c P :=
    integrable_deriv_spdePointwise_sq_one hB hK_ge4
      (isSmoothDirichletState_toStateSpaceOfCont huc_supp)
  have hint_le := integral_mono_ae hlb_int hDsq_int hae_lb
  have hlb_val : ∫ ω, lb_fn ω ∂P =
      (1 / 2) * π ^ 2 * (Real.exp (-d0)) ^ 2 * c ^ 2 * a0 ^ 2 - π ^ 2 * EZ0 := by
    dsimp [lb_fn, EZ0]
    rw [integral_sub (integrable_const _) (hZ0_lp.norm.integrable_sq.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul]
  rw [hlb_val] at hint_le
  have hc_sq : π ^ 2 * EZ0 + qPartialHalfNormSq 1 + 1 ≤ c ^ 2 * a0 ^ 2 := by
    have hS1_nn : 0 ≤ qPartialHalfNormSq 1 := by
      rw [qPartialHalfNormSq_def]
      exact tsum_nonneg fun k ↦ mul_nonneg (dirichletEig_nonneg k) (Real.exp_pos _).le
    have hnum_nn : 0 ≤ (π ^ 2 * EZ0 + qPartialHalfNormSq 1 + 1) / a0 ^ 2 := by positivity
    have hc_ge : Real.sqrt ((π ^ 2 * EZ0 + qPartialHalfNormSq 1 + 1) / a0 ^ 2) ≤ c := by
      dsimp [c]; linarith
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hc_ge 2
    rw [Real.sq_sqrt hnum_nn] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg a0)
    rwa [div_mul_cancel₀ _ (pow_ne_zero 2 ha0_pos.ne')] at h2
  have hmul_c := mul_le_mul_of_nonneg_left hexp_gt (sq_nonneg c)
  rw [hDuc, NNReal.coe_one, mul_one]
  change c ^ 2 * Du1 + qPartialHalfNormSq 1 < ∫ ω, Dsq_c ω ∂P
  nlinarith

end

end Papers.arxiv_2510_01950
