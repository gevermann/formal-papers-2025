module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao V. Cavalcanti, Laurent Lessard, Ashia
   C. Wilson, "Adaptive Acceleration Without Strong Convexity Priors Or Restarts",
   arXiv:2506.13033v3, https://arxiv.org/abs/2506.13033v3. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_13033.HolderPerturbationError

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Local Perturbation Analysis under Locally Hölder-Smooth Hessians

Extension of `Papers.arxiv_2506_13033.LocalPerturbation` from locally Lipschitz Hessians
(`\alpha_H = 1`) to locally Hölder-smooth Hessians (`HasLocallyHolderHessianAt`, `\alpha_H > 0`)
as stated in `\label{def:locally-holder-hessian}` / `\label{ass:locally-smooth-hessian}` of
*Adaptive Acceleration Without Strong Convexity Priors Or Restarts* (`arXiv:2506.13033v3`)
under standard Lean axioms, re-exporting `HolderPerturbationDefs` and `HolderPerturbationError`
and establishing the perturbed plateau secant curvature bounds:

- `perturbed_secant_sub_le_of_plateau_holder_explicit`,
  `perturbed_secant_sub_le_of_plateau_holder_with_err`, and
  `perturbed_secant_sub_le_of_plateau_holder`: Hölder plateau secant curvature bounds with
  `O(‖x 0 - x^\star‖^{\alpha_H})` relative perturbation error.
-/

namespace Papers.arxiv_2506_13033

open Filter InnerProductSpace Set Topology Finset
open scoped Gradient RealInnerProductSpace Matrix BigOperators

public section

noncomputable section

/-! ### Perturbed Plateau Secant Curvature Bounds Under Hölder Smoothness -/

private lemma hessian_norm_div_sub_le {hu hq d1 d2 err L_val r : ℝ}
    (hq_nn : 0 ≤ hq) (hd1 : 0 < d1) (hd2 : 0 < d2) (herr_nn : 0 ≤ err) (hL_nn : 0 ≤ L_val)
    (hHu : hu ≤ hq + L_val * err) (hHv : hq ≤ L_val * d2)
    (hrev : d2 - err ≤ d1) (hhalf : 1 / 2 * d2 ≤ d1) (hratio : err ≤ r * d2) :
    hu / d1 - hq / d2 ≤ 4 * L_val * r := by
  have hnum : hu * d2 - d1 * hq ≤ 2 * L_val * d2 * err := by
    have h1 := mul_le_mul_of_nonneg_right hHu hd2.le
    have h2 := mul_le_mul_of_nonneg_right hrev hq_nn
    have h3 := mul_le_mul_of_nonneg_left hHv herr_nn
    nlinarith
  rw [div_sub_div _ _ hd1.ne' hd2.ne']
  calc
    (hu * d2 - d1 * hq) / (d1 * d2)
      ≤ (2 * L_val * d2 * err) / (d1 * d2) :=
        div_le_div_of_nonneg_right hnum (mul_pos hd1 hd2).le
    _ = 2 * L_val * (err / d1) := by field_simp [hd1.ne', hd2.ne']
    _ ≤ 2 * L_val * (err / (1 / 2 * d2)) := by gcongr
    _ = 4 * L_val * (err / d2) := by field_simp [hd2.ne']; ring
    _ ≤ 4 * L_val * r :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ hd2).mpr hratio) (by positivity)

/-- Explicit-error perturbed plateau secant curvature bound under explicit Hessian Hölder
constants `(L_H, δ_H, α_H)`: on any plateau `∀ k ∈ Icc a s, mEst k = (1 + δu) * ℓ₀` above
`(1 + δm) * m`, consecutive iterates remain distinct and the excess curvature
`effectiveCurvature f (x (s + 1)) (x s) - ℓ₀` is bounded by `C_err * ‖x 0 - xStar‖ ^ α_H` plus
the quadratic secant decay term. -/
theorem perturbed_secant_sub_le_of_plateau_holder_explicit {d : ℕ} [NeZero d]
    {L m LBar δu δm γ δLam ω L_H δ_H α_H : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothStronglyConvex L m f) (hLH : 0 < L_H) (hδH : 0 < δ_H) (hαH : 0 < α_H)
    (hhol : ∀ z : EuclideanSpace ℝ (Fin d), ‖z - minimizer f‖ ≤ δ_H →
      DifferentiableAt ℝ (∇ f) z ∧
        ‖hessianOp f z - hessianOp f (minimizer f)‖ ≤ L_H * ‖z - minimizer f‖ ^ α_H)
    (hLLBar : L < LBar) (hδu : 0 < δu) (hδm : 0 < δm)
    (hδLam : δLam ∈ Ioo (0 : ℝ) 1) (hω : 0 < ω) :
    ∃ C_err > 0, ∃ ε > 0,
      ∀ {x y : ℕ → EuclideanSpace ℝ (Fin d)} {mEst : ℕ → ℝ},
        IsNagFreeTrajectory L f LBar x y mEst →
        SatisfiesGeometricUpdateWeak m γ mEst →
        HasEigenvalueSeparation δLam L m f (minimizer f) mEst →
        HasInitialModeBound ω f (minimizer f) (x 0) →
        x 0 ≠ minimizer f →
        ‖x 0 - minimizer f‖ ≤ ε →
        ∀ {ℓ₀ : ℝ} {a s : ℕ}, m ≤ ℓ₀ → (1 + δu) * ℓ₀ ≤ LBar → a ≤ s →
          (∀ k ≤ s, (1 + δm) * m < mEst k) →
          (∀ k ∈ Finset.Icc a s, mEst k = (1 + δu) * ℓ₀) →
          x (s + 1) ≠ x s ∧
            effectiveCurvature f (x (s + 1)) (x s) - ℓ₀ ≤
              C_err * ‖x 0 - minimizer f‖ ^ α_H +
                2 * (L / m) ^ 2 * quadSecantConst LBar L m γ δLam * ω *
                  phiRatio LBar ((1 + δu) * ℓ₀) ℓ₀ m ^ (2 * (s - a)) * ℓ₀ := by
  set xStar := minimizer f
  obtain ⟨C_pert, hC_pert, ε_pert, hε_pert, hpert⟩ :=
    perturbed_mode_error_le_holder_of_params hf hLH hδH hαH hhol hLLBar hδLam hδm
  have hm := hf.strong_pos; have hL := hf.smooth_pos
  have hmL : m ≤ L := hf.le_smooth
  have hLBar : 0 < LBar := hL.trans hLLBar
  have hm_lt_LBar : m < LBar := hmL.trans_lt hLLBar
  have hgrad_xStar : DifferentiableAt ℝ (∇ f) xStar :=
    (hhol xStar (by rw [sub_self, norm_zero]; exact hδH.le)).1
  have hSym := isSymmetric_hessianOp hf.differentiable hgrad_xStar
  have heig_mem : ∀ i : Fin d, hessianEigenvalues f xStar i ∈ Icc m L :=
    fun i ↦ hf.hessianEigenvalues_mem_Icc hgrad_xStar i
  set c_lb := m / (LBar * Real.sqrt ω)
  have hc_lb_pos : 0 < c_lb := div_pos hm (mul_pos hLBar (Real.sqrt_pos.mpr hω))
  set C_init := 6 * Real.sqrt (LBar / m)
  have hC_init_pos : 0 < C_init := by
    have := Real.sqrt_pos.mpr (div_pos hLBar hm); dsimp [C_init]; positivity
  set C_sec := 8 * L * C_pert / c_lb + L_H * C_init ^ α_H
  have hC_sec_pos : 0 < C_sec := by
    have : 0 < C_init ^ α_H := Real.rpow_pos_of_pos hC_init_pos α_H
    dsimp [C_sec]; positivity
  set ε := min (min ε_pert (δ_H / C_init)) ((c_lb / (4 * C_pert)) ^ (1 / α_H))
  have hε_pos : 0 < ε :=
    lt_min (lt_min hε_pert (div_pos hδH hC_init_pos))
      (Real.rpow_pos_of_pos (div_pos hc_lb_pos (by positivity)) (1 / α_H))
  refine ⟨C_sec, hC_sec_pos, ε, hε_pos, ?_⟩
  intro x y mEst htraj hgeom hsep hinit hx0 hx0_le ℓ₀ a s hℓ₀_lo hℓ₀_hi has hm_gt hplat
  obtain ⟨_, _, _, hant, hm0_le, _, _, _⟩ :=
    (isNagFreeTrajectory_def L f LBar x y mEst).mp htraj
  obtain ⟨_, hLam0, _⟩ := (hasEigenvalueSeparation_def δLam L m f xStar mEst).mp hsep
  obtain ⟨_, hinit_bd⟩ := (hasInitialModeBound_def ω f xStar (x 0)).mp hinit
  set fQ := quadraticModel (hessianOp f xStar) xStar
  set xQ := nagFreeDrivenX fQ LBar (x 0) mEst
  set yQ := nagFreeDrivenY fQ LBar (x 0) mEst
  have hgradQ : ∀ z, ∇ fQ z = hessianOp f xStar (z - xStar) :=
    (hf.quadraticModel_hessian hgrad_xStar).2.2.2.2
  have hm_ge : ∀ k < s + 1, m ≤ mEst k := fun k hk ↦ by
    linarith [hm_gt k (by omega), mul_pos hδm hm]
  have hE_bd := hpert htraj hgeom hsep (hx0_le.trans ((min_le_left _ _).trans (min_le_left _ _)))
    (by omega : 1 ≤ s + 1) (fun k hk ↦ hm_gt k (by omega))
  set R_s1 := ∏ k ∈ Finset.Ico 1 (s + 1), nagSpectralRadius LBar (mEst k) m
  have hR_pos : 0 < R_s1 := Finset.prod_pos fun k hk ↦ by
    have hk_le : k ≤ s := by have := (Finset.mem_Ico.mp hk).2; omega
    have h1 := monotoneOn_nagSpectralRadius_snd hLBar hm.le hm_lt_LBar.le ⟨le_rfl, hm_lt_LBar.le⟩
      ⟨hm_ge k (by omega), (hant (Nat.zero_le k)).trans (hm0_le.trans hLLBar.le)⟩
      (hm_ge k (by omega))
    dsimp only at h1; rw [nagSpectralRadius_self hLBar hm hm_lt_LBar.le] at h1
    exact (accRate_mem_Ioo ((one_lt_div hm).mpr hm_lt_LBar)).1.trans_le h1
  set Δx := x (s + 1) - x s; set ΔxQ := xQ (s + 1) - xQ s
  have hxQ0 : xQ 0 = x 0 := nagFreeDrivenX_zero fQ LBar (x 0) mEst
  have hyQ0 : yQ 0 = xQ 0 := (nagFreeDrivenY_zero fQ LBar (x 0) mEst).trans hxQ0.symm
  have hΔxQ_lb : c_lb * R_s1 * ‖x 0 - xStar‖ ≤ ‖ΔxQ‖ := by
    have hcoord := modeCoord_diff_sq_ge hm hm_lt_LBar hSym hgradQ hLam0 (x := xQ) (y := yQ)
      hyQ0 (fun r ↦ nagFreeDrivenY_succ fQ LBar (x 0) mEst r)
      (fun r ↦ nagFreeDrivenX_succ fQ LBar (x 0) mEst r)
      hant (hm0_le.trans hLLBar.le) s (fun k hk ↦ hm_ge k (by omega))
    rw [hxQ0] at hcoord
    have h0_le : eigenCoord f xStar ΔxQ 0 ^ 2 ≤ ‖ΔxQ‖ ^ 2 := by
      rw [← sum_eigenCoord_sq_eq_norm_sq f xStar ΔxQ]
      exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 0)
    have hξ0_lb : ‖x 0 - xStar‖ ^ 2 / ω ≤ eigenCoord f xStar (x 0 - xStar) 0 ^ 2 :=
      (div_le_iff₀' hω).mpr hinit_bd
    have hsq : (c_lb * R_s1 * ‖x 0 - xStar‖) ^ 2 ≤ ‖ΔxQ‖ ^ 2 := by
      have h1 : (m / LBar) ^ 2 * R_s1 ^ 2 * (‖x 0 - xStar‖ ^ 2 / ω) ≤ ‖ΔxQ‖ ^ 2 := by
        have hprod_sq :
            ∏ k ∈ Finset.Ico 1 (s + 1), nagSpectralRadius LBar (mEst k) m ^ 2 = R_s1 ^ 2 :=
          Finset.prod_pow _ 2 _
        rw [hprod_sq] at hcoord
        exact (mul_le_mul_of_nonneg_left hξ0_lb (by positivity)).trans (hcoord.trans h0_le)
      refine le_trans (le_of_eq ?_) h1; dsimp [c_lb]
      rw [mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt hω.le]; field_simp [hLBar.ne', hω.ne']
    have hnn : 0 ≤ c_lb * R_s1 * ‖x 0 - xStar‖ := by positivity
    nlinarith [norm_nonneg ΔxQ]
  have hΔ_err : ‖Δx - ΔxQ‖ ≤ 2 * C_pert * ‖x 0 - xStar‖ ^ (1 + α_H) * R_s1 := by
    set S_e :=
      ∑ i : Fin d, modeNormSq (modeState f xStar x i (s + 1) - modeState f xStar xQ i (s + 1))
    have hS_eq : S_e = ‖x s - xQ s‖ ^ 2 + ‖x (s + 1) - xQ (s + 1)‖ ^ 2 := by
      dsimp [S_e]
      have hcongr : ∀ i : Fin d,
          modeNormSq (modeState f xStar x i (s + 1) - modeState f xStar xQ i (s + 1)) =
            eigenCoord f xStar (x s - xQ s) i ^ 2 +
              eigenCoord f xStar (x (s + 1) - xQ (s + 1)) i ^ 2 := fun i ↦ by
        simp only [modeState_succ, modeNormSq_apply, Pi.sub_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [← eigenCoord_sub_eq, ← eigenCoord_sub_eq,
          show (x s - xStar) - (xQ s - xStar) = x s - xQ s by abel,
          show (x (s + 1) - xStar) - (xQ (s + 1) - xStar) = x (s + 1) - xQ (s + 1) by abel]
      simp only [hcongr, Finset.sum_add_distrib, sum_eigenCoord_sq_eq_norm_sq]
    have h1 : ‖x s - xQ s‖ ≤ Real.sqrt S_e :=
      Real.le_sqrt_of_sq_le (by rw [hS_eq]; linarith [sq_nonneg ‖x (s + 1) - xQ (s + 1)‖])
    have h2 : ‖x (s + 1) - xQ (s + 1)‖ ≤ Real.sqrt S_e :=
      Real.le_sqrt_of_sq_le (by rw [hS_eq]; linarith [sq_nonneg ‖x s - xQ s‖])
    have htri : ‖Δx - ΔxQ‖ ≤ ‖x (s + 1) - xQ (s + 1)‖ + ‖x s - xQ s‖ := by
      rw [show Δx - ΔxQ = (x (s + 1) - xQ (s + 1)) - (x s - xQ s) by dsimp [Δx, ΔxQ]; abel]
      exact norm_sub_le _ _
    linarith [hE_bd]
  have hΔxQ_pos : 0 < ‖ΔxQ‖ :=
    (mul_pos (mul_pos hc_lb_pos hR_pos) (norm_pos_iff.mpr (sub_ne_zero.mpr hx0))).trans_le hΔxQ_lb
  have hratio : ‖Δx - ΔxQ‖ ≤ (2 * C_pert * ‖x 0 - xStar‖ ^ α_H / c_lb) * ‖ΔxQ‖ := by
    have h1 := mul_le_mul_of_nonneg_left hΔxQ_lb
      (by positivity : 0 ≤ 2 * C_pert * ‖x 0 - xStar‖ ^ α_H / c_lb)
    refine hΔ_err.trans (le_trans (le_of_eq ?_) h1)
    rw [holder_rpow_one_add_eq (norm_nonneg _) hαH.le]; field_simp [hc_lb_pos.ne']
  have hratio_half : 2 * C_pert * ‖x 0 - xStar‖ ^ α_H / c_lb ≤ 1 / 2 := by
    have h1 := Real.rpow_le_rpow (norm_nonneg _) (hx0_le.trans (min_le_right _ _)) hαH.le
    rw [holder_rpow_inv_rpow_eq (div_nonneg hc_lb_pos.le (by positivity)) hαH] at h1
    rw [div_le_iff₀ hc_lb_pos]
    linarith [(le_div_iff₀ (by positivity : 0 < 4 * C_pert)).mp h1]
  have hΔx_ge : 1 / 2 * ‖ΔxQ‖ ≤ ‖Δx‖ := by
    have hrev : ‖ΔxQ‖ - ‖Δx - ΔxQ‖ ≤ ‖Δx‖ := by
      have := norm_sub_le Δx (Δx - ΔxQ)
      rw [show Δx - (Δx - ΔxQ) = ΔxQ by abel] at this; linarith
    linarith [hratio.trans (mul_le_mul_of_nonneg_right hratio_half hΔxQ_pos.le)]
  have hΔx_pos : 0 < ‖Δx‖ := (by positivity : 0 < 1 / 2 * ‖ΔxQ‖).trans_le hΔx_ge
  have hne : x (s + 1) ≠ x s := fun hEq ↦ by
    have : ‖Δx‖ = 0 := by simp [Δx, hEq]
    linarith
  refine ⟨hne, ?_⟩
  have hH_norm : ∀ v : EuclideanSpace ℝ (Fin d), ‖hessianOp f xStar v‖ ≤ L * ‖v‖ := fun v ↦ by
    have hsq : ‖hessianOp f xStar v‖ ^ 2 ≤ (L * ‖v‖) ^ 2 := by
      rw [← sum_eigenCoord_sq_eq_norm_sq f xStar (hessianOp f xStar v), mul_pow,
        ← sum_eigenCoord_sq_eq_norm_sq f xStar v, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [eigenCoord_hessianOp hSym v i, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hm.le.trans (heig_mem i).1) (heig_mem i).2 2) (sq_nonneg _)
    nlinarith [norm_nonneg (hessianOp f xStar v), mul_nonneg hL.le (norm_nonneg v)]
  have hx_decay := holder_norm_x_sub_minimizer_le_of_ge hf hmL hLLBar.le htraj hm_ge
  have hx_le6 :
      ∀ k ≤ s + 1, ‖x k - xStar‖ ≤ C_init * ‖x 0 - xStar‖ := fun k hk ↦ by
    have hq_le1 : Real.sqrt (gdRate (LBar / m)) ^ (k - 1) ≤ 1 :=
      pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (by
        rw [gdRate_apply, div_le_one (div_pos hLBar hm)]; linarith [div_pos hLBar hm]))
    exact (hx_decay k hk).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hq_le1 hC_init_pos.le) (norm_nonneg _)).trans_eq (by ring))
  have hx_in_ball : ∀ k ≤ s + 1, ‖x k - xStar‖ ≤ δ_H := fun k hk ↦ by
    have h1 : ‖x 0 - xStar‖ ≤ δ_H / C_init :=
      hx0_le.trans ((min_le_left _ _).trans (min_le_right _ _))
    exact (hx_le6 k hk).trans ((le_div_iff₀' hC_init_pos).mp h1)
  have hg_diff : ‖gradPert f xStar (x (s + 1)) - gradPert f xStar (x s)‖ ≤
      L_H * C_init ^ α_H * ‖x 0 - xStar‖ ^ α_H * ‖Δx‖ := by
    have h1 := norm_gradPert_sub_le_holder hLH.le hαH.le hhol (hx_in_ball (s + 1) le_rfl)
      (hx_in_ball s (Nat.le_succ s))
    have hmax : max ‖x (s + 1) - xStar‖ ‖x s - xStar‖ ≤ C_init * ‖x 0 - xStar‖ :=
      max_le (hx_le6 (s + 1) le_rfl) (hx_le6 s (Nat.le_succ s))
    have hmax_rpow : (max ‖x (s + 1) - xStar‖ ‖x s - xStar‖) ^ α_H ≤
        C_init ^ α_H * ‖x 0 - xStar‖ ^ α_H := by
      have h2 := Real.rpow_le_rpow (le_max_of_le_left (norm_nonneg _)) hmax hαH.le
      rwa [Real.mul_rpow hC_init_pos.le (norm_nonneg _)] at h2
    exact h1.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmax_rpow hLH.le) (norm_nonneg Δx)).trans_eq (by ring))
  have hcurv_diff : effectiveCurvature f (x (s + 1)) (x s) -
      effectiveCurvature fQ (xQ (s + 1)) (xQ s) ≤ C_sec * ‖x 0 - xStar‖ ^ α_H := by
    rw [effectiveCurvature_def, effectiveCurvature_def]
    have hgrad_split : ∇ f (x (s + 1)) - ∇ f (x s) =
        hessianOp f xStar Δx + (gradPert f xStar (x (s + 1)) - gradPert f xStar (x s)) := by
      simp only [gradPert_apply, Δx, map_sub]; abel
    have hgradQ_eq : ∇ fQ (xQ (s + 1)) - ∇ fQ (xQ s) = hessianOp f xStar ΔxQ := by
      rw [hgradQ, hgradQ, ← map_sub]; congr 1; dsimp [ΔxQ]; abel
    have h1 : ‖∇ f (x (s + 1)) - ∇ f (x s)‖ / ‖Δx‖ ≤
        ‖hessianOp f xStar Δx‖ / ‖Δx‖ + L_H * C_init ^ α_H * ‖x 0 - xStar‖ ^ α_H := by
      rw [hgrad_split]
      have htri := norm_add_le (hessianOp f xStar Δx)
        (gradPert f xStar (x (s + 1)) - gradPert f xStar (x s))
      calc
        ‖hessianOp f xStar Δx + (gradPert f xStar (x (s + 1)) - gradPert f xStar (x s))‖ / ‖Δx‖
          ≤ (‖hessianOp f xStar Δx‖ +
              ‖gradPert f xStar (x (s + 1)) - gradPert f xStar (x s)‖) / ‖Δx‖ :=
            div_le_div_of_nonneg_right htri hΔx_pos.le
        _ = ‖hessianOp f xStar Δx‖ / ‖Δx‖ +
              ‖gradPert f xStar (x (s + 1)) - gradPert f xStar (x s)‖ / ‖Δx‖ := add_div _ _ _
        _ ≤ ‖hessianOp f xStar Δx‖ / ‖Δx‖ + L_H * C_init ^ α_H * ‖x 0 - xStar‖ ^ α_H := by
            gcongr; exact (div_le_iff₀ hΔx_pos).mpr hg_diff
    have hHu : ‖hessianOp f xStar Δx‖ ≤ ‖hessianOp f xStar ΔxQ‖ + L * ‖Δx - ΔxQ‖ := by
      have hEq : hessianOp f xStar Δx = hessianOp f xStar ΔxQ + hessianOp f xStar (Δx - ΔxQ) := by
        rw [← map_add]; congr 1; abel
      rw [hEq]
      linarith [norm_add_le (hessianOp f xStar ΔxQ) (hessianOp f xStar (Δx - ΔxQ)),
        hH_norm (Δx - ΔxQ)]
    have hrev : ‖ΔxQ‖ - ‖Δx - ΔxQ‖ ≤ ‖Δx‖ := by
      have := norm_sub_le Δx (Δx - ΔxQ)
      rw [show Δx - (Δx - ΔxQ) = ΔxQ by abel] at this; linarith
    have h2 : ‖hessianOp f xStar Δx‖ / ‖Δx‖ - ‖hessianOp f xStar ΔxQ‖ / ‖ΔxQ‖ ≤
        8 * L * C_pert / c_lb * ‖x 0 - xStar‖ ^ α_H :=
      (hessian_norm_div_sub_le (norm_nonneg _) hΔx_pos hΔxQ_pos (norm_nonneg _) hL.le
        hHu (hH_norm ΔxQ) hrev hΔx_ge hratio).trans_eq (by ring)
    rw [hgradQ_eq]; change ‖∇ f (x (s + 1)) - ∇ f (x s)‖ / ‖Δx‖ -
      ‖hessianOp f xStar ΔxQ‖ / ‖ΔxQ‖ ≤ _
    dsimp [C_sec]; linarith
  have hq_sec := (quadratic_secant_sub_le_of_plateau hm hmL hLLBar hSym hgradQ heig_mem
    (x := xQ) (y := yQ) hyQ0 (fun r ↦ nagFreeDrivenY_succ fQ LBar (x 0) mEst r)
    (fun r ↦ nagFreeDrivenX_succ fQ LBar (x 0) mEst r)
    hant hm0_le hgeom hsep (hxQ0.symm ▸ hinit)
    (hxQ0.symm ▸ hx0) hδu hℓ₀_lo hℓ₀_hi has hplat).2
  linarith

/-- Explicit-error perturbed plateau secant curvature bound for any `HasLocallyHolderHessianAt`
objective `f ∈ \mathcal{S}(L, m)`, exposing the `O(‖x 0 - minimizer f‖ ^ α_H)` error term. -/
theorem perturbed_secant_sub_le_of_plateau_holder_with_err {d : ℕ} [NeZero d]
    {L m LBar δu δm γ δLam ω : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothStronglyConvex L m f) (hH : HasLocallyHolderHessianAt f (minimizer f))
    (hLLBar : L < LBar) (hδu : 0 < δu) (hδm : 0 < δm)
    (hδLam : δLam ∈ Ioo (0 : ℝ) 1) (hω : 0 < ω) :
    ∃ α_H > (0 : ℝ), ∃ C_err > 0, ∃ ε > 0,
      ∀ {x y : ℕ → EuclideanSpace ℝ (Fin d)} {mEst : ℕ → ℝ},
        IsNagFreeTrajectory L f LBar x y mEst →
        SatisfiesGeometricUpdateWeak m γ mEst →
        HasEigenvalueSeparation δLam L m f (minimizer f) mEst →
        HasInitialModeBound ω f (minimizer f) (x 0) →
        x 0 ≠ minimizer f →
        ‖x 0 - minimizer f‖ ≤ ε →
        ∀ {ℓ₀ : ℝ} {a s : ℕ}, m ≤ ℓ₀ → (1 + δu) * ℓ₀ ≤ LBar → a ≤ s →
          (∀ k ≤ s, (1 + δm) * m < mEst k) →
          (∀ k ∈ Finset.Icc a s, mEst k = (1 + δu) * ℓ₀) →
          x (s + 1) ≠ x s ∧
            effectiveCurvature f (x (s + 1)) (x s) - ℓ₀ ≤
              C_err * ‖x 0 - minimizer f‖ ^ α_H +
                2 * (L / m) ^ 2 * quadSecantConst LBar L m γ δLam * ω *
                  phiRatio LBar ((1 + δu) * ℓ₀) ℓ₀ m ^ (2 * (s - a)) * ℓ₀ := by
  obtain ⟨L_H, hLH, δ_H, hδH, α_H, hαH, hhol⟩ := hasLocallyHolderHessianAt_iff.mp hH
  obtain ⟨C_err, hC, ε, hε, hmain⟩ :=
    perturbed_secant_sub_le_of_plateau_holder_explicit (L_H := L_H) (δ_H := δ_H)
      (α_H := α_H) hf hLH hδH hαH hhol hLLBar hδu hδm hδLam hω
  exact ⟨α_H, hαH, C_err, hC, ε, hε, hmain⟩

/-- Perturbed plateau secant curvature bound under `HasLocallyHolderHessianAt`: for sufficiently
small `‖x 0 - minimizer f‖ ≤ ε`, on any plateau `∀ k ∈ Icc a s, mEst k = (1 + δu) * ℓ₀` above
`(1 + δm) * m`, consecutive iterates remain distinct and the effective curvature excess over `ℓ₀`
splits into `(δu / 2) * ℓ₀` plus the quadratic secant decay term. -/
theorem perturbed_secant_sub_le_of_plateau_holder {d : ℕ} [NeZero d]
    {L m LBar δu δm γ δLam ω : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothStronglyConvex L m f) (hH : HasLocallyHolderHessianAt f (minimizer f))
    (hLLBar : L < LBar) (hδu : 0 < δu) (hδm : 0 < δm)
    (hδLam : δLam ∈ Ioo (0 : ℝ) 1) (hω : 0 < ω) :
    ∃ ε > 0,
      ∀ {x y : ℕ → EuclideanSpace ℝ (Fin d)} {mEst : ℕ → ℝ},
        IsNagFreeTrajectory L f LBar x y mEst →
        SatisfiesGeometricUpdateWeak m γ mEst →
        HasEigenvalueSeparation δLam L m f (minimizer f) mEst →
        HasInitialModeBound ω f (minimizer f) (x 0) →
        x 0 ≠ minimizer f →
        ‖x 0 - minimizer f‖ ≤ ε →
        ∀ {ℓ₀ : ℝ} {a s : ℕ}, m ≤ ℓ₀ → (1 + δu) * ℓ₀ ≤ LBar → a ≤ s →
          (∀ k ≤ s, (1 + δm) * m < mEst k) →
          (∀ k ∈ Finset.Icc a s, mEst k = (1 + δu) * ℓ₀) →
          x (s + 1) ≠ x s ∧
            effectiveCurvature f (x (s + 1)) (x s) - ℓ₀ ≤
              (δu / 2) * ℓ₀ +
                2 * (L / m) ^ 2 * quadSecantConst LBar L m γ δLam * ω *
                  phiRatio LBar ((1 + δu) * ℓ₀) ℓ₀ m ^ (2 * (s - a)) * ℓ₀ := by
  have hm := hf.strong_pos
  obtain ⟨α_H, hαH, C_err, hC_err, ε₀, hε₀, hmain⟩ :=
    perturbed_secant_sub_le_of_plateau_holder_with_err hf hH hLLBar hδu hδm hδLam hω
  set ε := min ε₀ (((δu / 2) * m / C_err) ^ (1 / α_H))
  have hε_pos : 0 < ε :=
    lt_min hε₀ (Real.rpow_pos_of_pos (div_pos (mul_pos (half_pos hδu) hm) hC_err) (1 / α_H))
  refine ⟨ε, hε_pos, ?_⟩
  intro x y mEst htraj hgeom hsep hinit hx0 hx0_le ℓ₀ a s hℓ₀_lo hℓ₀_hi has hm_gt hplat
  obtain ⟨hne, hsec⟩ := hmain htraj hgeom hsep hinit hx0 (hx0_le.trans (min_le_left _ _))
    hℓ₀_lo hℓ₀_hi has hm_gt hplat
  have hpow := Real.rpow_le_rpow (norm_nonneg _) (hx0_le.trans (min_le_right _ _)) hαH.le
  rw [holder_rpow_inv_rpow_eq (div_nonneg (mul_pos (half_pos hδu) hm).le hC_err.le) hαH] at hpow
  have hpert_m : C_err * ‖x 0 - minimizer f‖ ^ α_H ≤ (δu / 2) * m :=
    (mul_le_mul_of_nonneg_left hpow hC_err.le).trans_eq (mul_div_cancel₀ _ hC_err.ne')
  have hpert_ℓ₀ : C_err * ‖x 0 - minimizer f‖ ^ α_H ≤ (δu / 2) * ℓ₀ :=
    hpert_m.trans (mul_le_mul_of_nonneg_left hℓ₀_lo (by positivity))
  exact ⟨hne, by linarith⟩

end

end

end Papers.arxiv_2506_13033
