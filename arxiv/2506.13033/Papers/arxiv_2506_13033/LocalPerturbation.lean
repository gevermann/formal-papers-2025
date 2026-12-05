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

public import Papers.arxiv_2506_13033.LocalPerturbationError
public import Papers.arxiv_2506_13033.QuadraticSecant

/-!
# Local Perturbation Analysis and Perturbed Neighborhood Entry

Constant-`\bar{L}` Hessian-Lipschitz bounds (`arXiv:2506.13033v3`)
under standard Lean axioms (re-exporting `LocalPerturbationModes` and `LocalPerturbationError`):

- `perturbed_secant_sub_le_of_plateau`, `perturbed_reach_neighborhood`
  (`\label{la:lem:ct-perturbed}`, `appendices/app_local_acceleration.tex:2741-2755`):
  entry into `[m / \gamma, (1 + \delta_m) m]` for `f ∈ \mathcal{S}(L, m)` (Lipschitz Hessian).
-/

namespace Papers.arxiv_2506_13033

open Set
open scoped Gradient

public section

/-! ### Perturbed Plateau Secant Bound -/

/-- Perturbed plateau secant curvature bound: for sufficiently small `‖x 0 - minimizer f‖ ≤ ε`,
on any plateau `∀ k ∈ Icc a s, mEst k = (1 + δu) * ℓ₀` above `(1 + δm) * m`, consecutive iterates
remain distinct and the effective curvature excess over `ℓ₀` splits into `(δu / 2) * ℓ₀` plus the
exact quadratic secant decay term. -/
theorem perturbed_secant_sub_le_of_plateau {d : ℕ} [NeZero d] {L m LBar δu δm γ δLam ω : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex L m f)
    (hH : HasLocallyLipschitzHessianAt f (minimizer f))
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
  set xStar := minimizer f
  obtain ⟨L_H, hLH, ε_H, hεH, hlip⟩ := (hasLocallyLipschitzHessianAt_iff).mp hH
  obtain ⟨C_pert, hC_pert, ε_pert, hε_pert, hpert⟩ :=
    perturbed_mode_error_le hf hH hLLBar hδLam hδm
  have hm := hf.strong_pos; have hL := hf.smooth_pos
  have hmL : m ≤ L := hf.le_smooth
  have hLBar : 0 < LBar := hL.trans hLLBar
  have hm_lt_LBar : m < LBar := hmL.trans_lt hLLBar
  have hgrad_xStar := hH.differentiableAt_grad
  have hSym := isSymmetric_hessianOp hf.differentiable hgrad_xStar
  have heig_mem : ∀ i : Fin d, hessianEigenvalues f xStar i ∈ Icc m L :=
    fun i ↦ hf.hessianEigenvalues_mem_Icc hgrad_xStar i
  set c_lb := m / (LBar * Real.sqrt ω)
  have hc_lb_pos : 0 < c_lb := div_pos hm (mul_pos hLBar (Real.sqrt_pos.mpr hω))
  set C_sec := 8 * L * C_pert / c_lb + 6 * L_H * Real.sqrt (LBar / m)
  have hC_sec_pos : 0 < C_sec := by
    have : 0 < Real.sqrt (LBar / m) := Real.sqrt_pos.mpr (div_pos hLBar hm); positivity
  set ε := min (min ε_pert (ε_H / (6 * Real.sqrt (LBar / m))))
    (min (c_lb / (4 * C_pert)) ((δu / 2) * m / C_sec))
  have hε_pos : 0 < ε := by
    have : 0 < Real.sqrt (LBar / m) := Real.sqrt_pos.mpr (div_pos hLBar hm)
    exact lt_min (lt_min hε_pert (div_pos hεH (by positivity)))
      (lt_min (div_pos hc_lb_pos (by positivity)) (div_pos (by positivity) hC_sec_pos))
  refine ⟨ε, hε_pos, ?_⟩
  intro x y mEst htraj hgeom hsep hinit hx0 hx0_le ℓ₀ a s hℓ₀_lo hℓ₀_hi has hm_gt hplat
  obtain ⟨hy0, hy_step, hx_step, hant, hm0_le, hm_pos, _, _⟩ :=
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
  have hΔ_err : ‖Δx - ΔxQ‖ ≤ 2 * C_pert * ‖x 0 - xStar‖ ^ 2 * R_s1 := by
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
  have hratio : ‖Δx - ΔxQ‖ ≤ (2 * C_pert * ‖x 0 - xStar‖ / c_lb) * ‖ΔxQ‖ := by
    have h1 := mul_le_mul_of_nonneg_left hΔxQ_lb
      (by positivity : 0 ≤ 2 * C_pert * ‖x 0 - xStar‖ / c_lb)
    refine hΔ_err.trans (le_trans (le_of_eq ?_) h1); field_simp [hc_lb_pos.ne']
  have hratio_half : 2 * C_pert * ‖x 0 - xStar‖ / c_lb ≤ 1 / 2 := by
    have h1 : ‖x 0 - xStar‖ ≤ c_lb / (4 * C_pert) :=
      hx0_le.trans ((min_le_right _ _).trans (min_le_left _ _))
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
  have hx_decay := localPertNormXSubMinimizerLeOfGe hf hmL hLLBar.le htraj hm_ge
  have hx_le6 :
      ∀ k ≤ s + 1, ‖x k - xStar‖ ≤ 6 * Real.sqrt (LBar / m) * ‖x 0 - xStar‖ := fun k hk ↦ by
    have hq_le1 : Real.sqrt (gdRate (LBar / m)) ^ (k - 1) ≤ 1 :=
      pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (by
        rw [gdRate_apply, div_le_one (div_pos hLBar hm)]; linarith [div_pos hLBar hm]))
    exact (hx_decay k hk).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hq_le1 (by positivity)) (norm_nonneg _)).trans_eq (by ring))
  have hx_in_ball : ∀ k ≤ s + 1, ‖x k - xStar‖ ≤ ε_H := fun k hk ↦ by
    have h1 : ‖x 0 - xStar‖ ≤ ε_H / (6 * Real.sqrt (LBar / m)) :=
      hx0_le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hden : 0 < 6 * Real.sqrt (LBar / m) := by
      have := Real.sqrt_pos.mpr (div_pos hLBar hm); positivity
    exact (hx_le6 k hk).trans ((le_div_iff₀' hden).mp h1)
  have hg_diff : ‖gradPert f xStar (x (s + 1)) - gradPert f xStar (x s)‖ ≤
      6 * L_H * Real.sqrt (LBar / m) * ‖x 0 - xStar‖ * ‖Δx‖ := by
    have h1 := norm_gradPert_sub_le hLH.le hlip (hx_in_ball (s + 1) le_rfl)
      (hx_in_ball s (Nat.le_succ s))
    have hmax : max ‖x (s + 1) - xStar‖ ‖x s - xStar‖ ≤
        6 * Real.sqrt (LBar / m) * ‖x 0 - xStar‖ :=
      max_le (hx_le6 (s + 1) le_rfl) (hx_le6 s (Nat.le_succ s))
    exact h1.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmax hLH.le) (norm_nonneg Δx)).trans_eq (by ring))
  have hcurv_diff : effectiveCurvature f (x (s + 1)) (x s) -
      effectiveCurvature fQ (xQ (s + 1)) (xQ s) ≤ C_sec * ‖x 0 - xStar‖ := by
    rw [effectiveCurvature_def, effectiveCurvature_def]
    have hgrad_split : ∇ f (x (s + 1)) - ∇ f (x s) =
        hessianOp f xStar Δx + (gradPert f xStar (x (s + 1)) - gradPert f xStar (x s)) := by
      simp only [gradPert_apply, Δx, map_sub]; abel
    have hgradQ_eq : ∇ fQ (xQ (s + 1)) - ∇ fQ (xQ s) = hessianOp f xStar ΔxQ := by
      rw [hgradQ, hgradQ, ← map_sub]; congr 1; dsimp [ΔxQ]; abel
    have h1 : ‖∇ f (x (s + 1)) - ∇ f (x s)‖ / ‖Δx‖ ≤
        ‖hessianOp f xStar Δx‖ / ‖Δx‖ + 6 * L_H * Real.sqrt (LBar / m) * ‖x 0 - xStar‖ := by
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
        _ ≤ ‖hessianOp f xStar Δx‖ / ‖Δx‖ + 6 * L_H * Real.sqrt (LBar / m) * ‖x 0 - xStar‖ := by
            gcongr; exact (div_le_iff₀ hΔx_pos).mpr hg_diff
    have h2 : ‖hessianOp f xStar Δx‖ / ‖Δx‖ - ‖hessianOp f xStar ΔxQ‖ / ‖ΔxQ‖ ≤
        8 * L * C_pert / c_lb * ‖x 0 - xStar‖ := by
      have hHu : ‖hessianOp f xStar Δx‖ ≤ ‖hessianOp f xStar ΔxQ‖ + L * ‖Δx - ΔxQ‖ := by
        have hEq : hessianOp f xStar Δx = hessianOp f xStar ΔxQ + hessianOp f xStar (Δx - ΔxQ) := by
          rw [← map_add]; congr 1; abel
        rw [hEq]
        linarith [norm_add_le (hessianOp f xStar ΔxQ) (hessianOp f xStar (Δx - ΔxQ)),
          hH_norm (Δx - ΔxQ)]
      have hHv : ‖hessianOp f xStar ΔxQ‖ ≤ L * ‖ΔxQ‖ := hH_norm ΔxQ
      have hnum : ‖hessianOp f xStar Δx‖ * ‖ΔxQ‖ - ‖Δx‖ * ‖hessianOp f xStar ΔxQ‖ ≤
          2 * L * ‖ΔxQ‖ * ‖Δx - ΔxQ‖ := by
        have hrev : ‖ΔxQ‖ - ‖Δx - ΔxQ‖ ≤ ‖Δx‖ := by
          have := norm_sub_le Δx (Δx - ΔxQ)
          rw [show Δx - (Δx - ΔxQ) = ΔxQ by abel] at this; linarith
        nlinarith [norm_nonneg (hessianOp f xStar ΔxQ), norm_nonneg (Δx - ΔxQ)]
      rw [div_sub_div _ _ hΔx_pos.ne' hΔxQ_pos.ne']
      calc
        (‖hessianOp f xStar Δx‖ * ‖ΔxQ‖ - ‖Δx‖ * ‖hessianOp f xStar ΔxQ‖) / (‖Δx‖ * ‖ΔxQ‖)
          ≤ (2 * L * ‖ΔxQ‖ * ‖Δx - ΔxQ‖) / (‖Δx‖ * ‖ΔxQ‖) :=
            div_le_div_of_nonneg_right hnum (mul_pos hΔx_pos hΔxQ_pos).le
        _ = 2 * L * (‖Δx - ΔxQ‖ / ‖Δx‖) := by field_simp [hΔx_pos.ne', hΔxQ_pos.ne']
        _ ≤ 2 * L * (‖Δx - ΔxQ‖ / (1 / 2 * ‖ΔxQ‖)) := by
            gcongr
        _ = 4 * L * (‖Δx - ΔxQ‖ / ‖ΔxQ‖) := by field_simp [hΔxQ_pos.ne']; ring
        _ ≤ 4 * L * (2 * C_pert * ‖x 0 - xStar‖ / c_lb) := by
            have hdiv : ‖Δx - ΔxQ‖ / ‖ΔxQ‖ ≤ 2 * C_pert * ‖x 0 - xStar‖ / c_lb :=
              (div_le_iff₀ hΔxQ_pos).mpr hratio
            exact mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = 8 * L * C_pert / c_lb * ‖x 0 - xStar‖ := by ring
    rw [hgradQ_eq]; change ‖∇ f (x (s + 1)) - ∇ f (x s)‖ / ‖Δx‖ -
      ‖hessianOp f xStar ΔxQ‖ / ‖ΔxQ‖ ≤ _
    dsimp [C_sec]; linarith
  have hpert_small : C_sec * ‖x 0 - xStar‖ ≤ (δu / 2) * ℓ₀ := by
    have h1 : ‖x 0 - xStar‖ ≤ (δu / 2) * m / C_sec :=
      hx0_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : C_sec * ‖x 0 - xStar‖ ≤ (δu / 2) * m := (le_div_iff₀' hC_sec_pos).mp h1
    exact h2.trans (mul_le_mul_of_nonneg_left hℓ₀_lo (by positivity))
  have hq_sec := (quadratic_secant_sub_le_of_plateau hm hmL hLLBar hSym hgradQ heig_mem
    (x := xQ) (y := yQ) hyQ0 (fun r ↦ nagFreeDrivenY_succ fQ LBar (x 0) mEst r)
    (fun r ↦ nagFreeDrivenX_succ fQ LBar (x 0) mEst r)
    hant hm0_le hgeom hsep (hxQ0.symm ▸ hinit)
    (hxQ0.symm ▸ hx0) hδu hℓ₀_lo hℓ₀_hi has hplat).2
  linarith

/-- Perturbed neighborhood entry (`\label{la:lem:ct-perturbed}`,
`appendices/app_local_acceleration.tex:2741-2755`): for `f ∈ \mathcal{S}(L, m)` locally
Hessian-Lipschitz, there exist `M₁, αPhi, ε > 0` such that if `‖x 0 - minimizer f‖ ≤ ε` and
`x 0 ≠ minimizer f`, every NAG-free trajectory satisfying `SatisfiesGeometricUpdate`,
`HasEigenvalueSeparation`, and `HasInitialModeBound` puts `mEst t ∈ [m / γ, (1 + δm) * m]`. -/
theorem perturbed_reach_neighborhood {d : ℕ} [NeZero d] {L m LBar δu δm γ δLam ω : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex L m f)
    (hH : HasLocallyLipschitzHessianAt f (minimizer f))
    (hLLBar : L < LBar) (hδu : 0 < δu) (hδm : δu < δm) (hγ : 2 ≤ γ)
    (hδLam : δLam ∈ Ioo (0 : ℝ) 1) (hω : 0 < ω) :
    let δl := (1 + δm) / (1 + δu) - 1
    ∃ M₁ > 0, ∃ αPhi > 0, ∃ ε > 0,
      ∀ {r' : ℝ},
        accRate (sigmaPhi δu δl (LBar / m) * (LBar / m)) ≤ r' → r' < 1 →
        ∀ {x y : ℕ → EuclideanSpace ℝ (Fin d)} {mEst : ℕ → ℝ},
          IsNagFreeTrajectory L f LBar x y mEst →
          SatisfiesGeometricUpdate m γ mEst →
          HasEigenvalueSeparation δLam L m f (minimizer f) mEst →
          HasInitialModeBound ω f (minimizer f) (x 0) →
          x 0 ≠ minimizer f →
          ‖x 0 - minimizer f‖ ≤ ε →
          ∀ t : ℕ,
            (-Real.log (8 * (L / m) ^ 2 * M₁ * ω / δu) / Real.log r') *
              (∑ j ∈ Finset.range (Nat.floor (Real.logb γ ((L / m) / (1 + δm))) + 1),
                1 / (1 + αPhi * m * (1 + δl) * (γ ^ j - 1))) ≤ (t : ℝ) →
            mEst t ∈ Icc (m / γ) ((1 + δm) * m) := by
  classical
  have hm := hf.strong_pos; have hL := hf.smooth_pos
  have hmL : m ≤ L := hf.le_smooth; have hLBar : 0 < LBar := hL.trans hLLBar
  have hγ1 : 1 < γ := by linarith
  have hδu1 : 0 < 1 + δu := by linarith
  set δl := (1 + δm) / (1 + δu) - 1
  have hδl_pos : 0 < δl := by dsimp [δl]; rw [sub_pos, lt_div_iff₀ hδu1]; linarith
  have h1p_prod : (1 + δu) * (1 + δl) = 1 + δm := by dsimp [δl]; field_simp [hδu1.ne']; ring
  by_cases hL_reg : (1 + δm) * m ≤ L
  · obtain ⟨αPhi, hαPhi, hphi_pow⟩ := exists_alphaPhi_phiRatio_sq_le_rpow_of_pos hδu hδl_pos hm
    obtain ⟨ε, hε_pos, hsec_plat⟩ :=
      perturbed_secant_sub_le_of_plateau hf hH hLLBar hδu (hδu.trans hδm) hδLam hω
    have hκBar_gt : 1 + δl < LBar / m := by
      rw [lt_div_iff₀ hm]
      have hlt_u : (1 + δl) * m < (1 + δu) * ((1 + δl) * m) :=
        lt_mul_of_one_lt_left (mul_pos (by linarith) hm) (by linarith)
      linarith [show (1 + δu) * ((1 + δl) * m) = (1 + δm) * m by rw [← mul_assoc, h1p_prod]]
    set r₀ := accRate (sigmaPhi δu δl (LBar / m) * (LBar / m))
    have hr₀_eq : r₀ = rPhi δu δl (LBar / m) ^ 2 :=
      (rPhi_sq_eq_accRate hδu hδl_pos hκBar_gt.le).symm
    have hrPhi_ioo := rPhi_mem_Ioo hδu hδl_pos hκBar_gt
    have hr₀_pos : 0 < r₀ := by rw [hr₀_eq]; exact sq_pos_of_pos hrPhi_ioo.1
    have hr₀_lt1 : r₀ < 1 := by
      rw [hr₀_eq]; exact pow_lt_one₀ hrPhi_ioo.1.le hrPhi_ioo.2 two_ne_zero
    have hnlr₀ : 0 < -Real.log r₀ := neg_pos.mpr (Real.log_neg hr₀_pos hr₀_lt1)
    set M₁_raw := max 1 δu * quadSecantConst LBar L m γ δLam
    have hQ_ge2 : 2 ≤ quadSecantConst LBar L m γ δLam := by
      rw [quadSecantConst_def, le_div_iff₀ (sq_pos_of_pos (div_pos hm hLBar))]
      have hdiv_lt1 : (m / LBar) ^ 2 ≤ 1 :=
        pow_le_one₀ (div_nonneg hm.le hLBar.le) ((div_le_one hLBar).mpr (hmL.trans hLLBar.le))
      linarith [quadModeUpperConst_ge_two LBar L m γ δLam]
    have hM₁_raw_pos : 0 < M₁_raw :=
      mul_pos (lt_max_of_lt_left zero_lt_one) (quadSecantConst_pos hm hLBar)
    set pad := 2 * (-Real.log r₀) * (1 + αPhi * L)
    have hpad_pos : 0 < pad := by dsimp [pad]; positivity
    set M₁ := M₁_raw * Real.exp pad
    refine ⟨M₁, mul_pos hM₁_raw_pos (Real.exp_pos pad), αPhi, hαPhi, ε, hε_pos, ?_⟩
    intro r' hr' hr'1 x y mEst htraj hgeom hsep hinit hx0 hx0_le t hτ_le
    obtain ⟨_, _, _, hant, hm0_le, _, _, hm_upd⟩ :=
      (isNagFreeTrajectory_def L f LBar x y mEst).mp htraj
    obtain ⟨_, hm_lb, _⟩ := satisfiesGeometricUpdate_iff.mp hgeom
    refine ⟨hm_lb t, ?_⟩
    by_contra hgt_t; push Not at hgt_t
    set xStar := minimizer f
    obtain ⟨_, hinit_bd⟩ := (hasInitialModeBound_def ω f xStar (x 0)).mp hinit
    have hω_ge1 : 1 ≤ ω := by
      have h0_le : eigenCoord f xStar (x 0 - xStar) 0 ^ 2 ≤ ‖x 0 - xStar‖ ^ 2 := by
        rw [← sum_eigenCoord_sq_eq_norm_sq f xStar (x 0 - xStar)]
        exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 0)
      have h0_pos : 0 < eigenCoord f xStar (x 0 - xStar) 0 ^ 2 := by
        have hn := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx0))
        by_contra hle; push Not at hle
        rw [le_antisymm hle (sq_nonneg _), mul_zero] at hinit_bd; linarith
      by_contra hlt; push Not at hlt
      linarith [mul_lt_mul_of_pos_right hlt h0_pos]
    have hκ_ge1 : 1 ≤ (L / m) ^ 2 := one_le_pow₀ ((one_le_div hm).mpr hmL)
    have harg_raw_ge : 16 ≤ 8 * (L / m) ^ 2 * M₁_raw * ω / δu := by
      rw [le_div_iff₀ hδu]
      have hM_δu : 2 * δu ≤ M₁_raw := by
        dsimp [M₁_raw]
        exact (by ring : 2 * δu = δu * 2).trans_le
          (mul_le_mul (le_max_right 1 δu) hQ_ge2 zero_le_two (lt_max_of_lt_left zero_lt_one).le)
      have h1 : 2 * δu ≤ (L / m) ^ 2 * M₁_raw * ω := by
        calc
          2 * δu = 1 * (2 * δu) * 1 := by ring
          _ ≤ (L / m) ^ 2 * M₁_raw * ω :=
            mul_le_mul (mul_le_mul hκ_ge1 hM_δu (by positivity) (by positivity))
              hω_ge1 zero_le_one (by positivity)
      linarith
    have hlog_arg_gt : pad < Real.log (8 * (L / m) ^ 2 * M₁ * ω / δu) := by
      rw [show 8 * (L / m) ^ 2 * M₁ * ω / δu =
          (8 * (L / m) ^ 2 * M₁_raw * ω / δu) * Real.exp pad by dsimp [M₁]; ring,
        Real.log_mul (by linarith) (Real.exp_pos pad).ne', Real.log_exp]
      linarith [Real.log_pos (by linarith : (1 : ℝ) < 8 * (L / m) ^ 2 * M₁_raw * ω / δu)]
    have hr'_pos : 0 < r' := hr₀_pos.trans_le hr'
    have hnlr' : 0 < -Real.log r' := neg_pos.mpr (Real.log_neg hr'_pos hr'1)
    have hnlr'_le : -Real.log r' ≤ -Real.log r₀ := neg_le_neg (Real.log_le_log hr₀_pos hr')
    set C_log := -Real.log (8 * (L / m) ^ 2 * M₁ * ω / δu) / Real.log r'
    have hC_log_pos : 0 < C_log := by
      dsimp [C_log]
      rw [show -Real.log (8 * (L / m) ^ 2 * M₁ * ω / δu) / Real.log r' =
        Real.log (8 * (L / m) ^ 2 * M₁ * ω / δu) / (-Real.log r') by ring]
      exact div_pos (hpad_pos.trans hlog_arg_gt) hnlr'
    set K_max := Nat.floor (Real.logb γ ((L / m) / (1 + δm)))
    have hsum_ge1 : 1 ≤ ∑ j ∈ Finset.range (K_max + 1),
        1 / (1 + αPhi * m * (1 + δl) * (γ ^ j - 1)) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, sub_self, mul_zero, add_zero, div_one]
      have hnn : 0 ≤ ∑ k ∈ Finset.range K_max,
          1 / (1 + αPhi * m * (1 + δl) * (γ ^ (k + 1) - 1)) :=
        Finset.sum_nonneg fun k _ ↦ div_nonneg zero_le_one
          (by have : 1 ≤ γ ^ (k + 1) := one_le_pow₀ hγ1.le; positivity)
      linarith
    have ht_pos : 1 ≤ t := by
      have hτ_pos : 0 < C_log * ∑ j ∈ Finset.range (K_max + 1),
          1 / (1 + αPhi * m * (1 + δl) * (γ ^ j - 1)) :=
        mul_pos hC_log_pos (zero_lt_one.trans_le hsum_ge1)
      exact Nat.succ_le_of_lt (Nat.cast_pos.mp (hτ_pos.trans_le hτ_le))
    set V := (Finset.range t).image mEst
    set F : ℝ → Finset ℕ := fun v ↦ (Finset.range t).filter (fun k ↦ mEst k = v)
    have hdur : ∀ v ∈ V, ((F v).card : ℝ) <
        C_log * (1 / (1 + αPhi * (v / (1 + δu) - (1 + δl) * m))) := by
      intro v hv
      obtain ⟨k_v, hkv_r, hkv_eq⟩ := Finset.mem_image.mp hv
      have hv_lo : (1 + δm) * m < v := hkv_eq ▸ hgt_t.trans_le (hant (Finset.mem_range.mp hkv_r).le)
      have hv_hi : v ≤ L := hkv_eq ▸ (hant (Nat.zero_le k_v)).trans hm0_le
      set ℓ := v / (1 + δu)
      have hℓ_mul : (1 + δu) * ℓ = v := mul_div_cancel₀ v hδu1.ne'
      have hℓ_lo : (1 + δl) * m ≤ ℓ := by
        dsimp [ℓ]; rw [le_div_iff₀ hδu1]
        linarith [show (1 + δl) * m * (1 + δu) = (1 + δm) * m by
          rw [mul_comm ((1 + δl) * m), ← mul_assoc, h1p_prod]]
      have hℓ_hi : ℓ ≤ LBar / (1 + δu) :=
        div_le_div_of_nonneg_right (hv_hi.trans hLLBar.le) hδu1.le
      have hm_le_ℓ : m ≤ ℓ := (by linarith [mul_pos hδl_pos hm] : m ≤ (1 + δl) * m).trans hℓ_lo
      have hℓ_pos : 0 < ℓ := hm.trans_le hm_le_ℓ
      set E_v := 1 + αPhi * (ℓ - (1 + δl) * m)
      have hEv_pos : 0 < E_v := by
        dsimp [E_v]; linarith [mul_nonneg hαPhi.le (sub_nonneg.mpr hℓ_lo)]
      have hEv_ub : E_v ≤ 1 + αPhi * L := by
        have hv_pos : 0 < v := hℓ_mul ▸ mul_pos hδu1 hℓ_pos
        have hℓ_le_L : ℓ ≤ L := (div_le_self hv_pos.le (by linarith)).trans hv_hi
        dsimp [E_v]
        linarith [mul_le_mul_of_nonneg_left
          (by linarith [mul_pos hδl_pos hm] : ℓ - (1 + δl) * m ≤ L) hαPhi.le]
      have hcard_log : ((F v).card : ℝ) * (E_v * (-Real.log r₀)) <
          Real.log (8 * (L / m) ^ 2 * M₁ * ω / δu) := by
        by_cases hcard1 : (F v).card ≤ 1
        · have hc_le1 : ((F v).card : ℝ) ≤ 1 := by exact_mod_cast hcard1
          have h1 : ((F v).card : ℝ) * (E_v * (-Real.log r₀)) ≤
              1 * ((1 + αPhi * L) * (-Real.log r₀)) :=
            mul_le_mul hc_le1 (mul_le_mul_of_nonneg_right hEv_ub hnlr₀.le)
              (mul_pos hEv_pos hnlr₀).le zero_le_one
          have h2 : 1 * ((1 + αPhi * L) * (-Real.log r₀)) < pad := by
            dsimp [pad]; linarith [mul_pos (show 0 < 1 + αPhi * L by positivity) hnlr₀]
          exact (h1.trans_lt h2).trans hlog_arg_gt
        · push Not at hcard1
          have hFv : (F v).Nonempty := ⟨k_v, Finset.mem_filter.mpr ⟨hkv_r, hkv_eq⟩⟩
          set a := (F v).min' hFv; set b := (F v).max' hFv
          have ha_eq : mEst a = v := (Finset.mem_filter.mp (Finset.min'_mem (F v) hFv)).2
          have hb_mem : b ∈ F v := Finset.max'_mem (F v) hFv
          have hb_eq : mEst b = v := (Finset.mem_filter.mp hb_mem).2
          have hb_lt_t : b < t := Finset.mem_range.mp (Finset.mem_filter.mp hb_mem).1
          have hFv_eq : F v = Finset.Icc a b := by
            ext k; simp only [F, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
            refine ⟨fun hk ↦ ⟨Finset.min'_le (F v) k (Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr hk.1, hk.2⟩),
              Finset.le_max' (F v) k (Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr hk.1, hk.2⟩)⟩,
              fun ⟨hak, hkb⟩ ↦ ⟨by omega,
                le_antisymm ((hant hak).trans_eq ha_eq) (hb_eq ▸ hant hkb)⟩⟩
          have hcard_eq : (F v).card = b + 1 - a := by rw [hFv_eq, Nat.card_Icc]
          set s := b - 1
          have has_le : a ≤ s := by omega
          have hs1_eq : s + 1 = b := by omega
          have hplat_s : ∀ k ∈ Finset.Icc a s, mEst k = (1 + δu) * ℓ := fun k hk ↦ by
            obtain ⟨hak, hks⟩ := Finset.mem_Icc.mp hk
            have hk_in : k ∈ F v := by rw [hFv_eq]; exact Finset.mem_Icc.mpr ⟨hak, by omega⟩
            rw [hℓ_mul]; exact (Finset.mem_filter.mp hk_in).2
          have hm_gt_s : ∀ k ≤ s, (1 + δm) * m < mEst k := fun k hk ↦
            hgt_t.trans_le (hant (by omega : k ≤ t))
          obtain ⟨hne_s, hsec_s⟩ := hsec_plat htraj hgeom.toWeak hsep hinit hx0 hx0_le
            hm_le_ℓ (by rw [hℓ_mul]; exact hv_hi.trans hLLBar.le) has_le hm_gt_s hplat_s
          have hs_eq_v : mEst s = v :=
            (hplat_s s (Finset.mem_Icc.mpr ⟨has_le, le_rfl⟩)).trans hℓ_mul
          have hc_ge_v : v ≤ effectiveCurvature f (x (s + 1)) (x s) := by
            by_contra hlt_c; push Not at hlt_c
            have hm_s1 : mEst (s + 1) = v := hs1_eq.symm ▸ hb_eq
            linarith [hm_upd s hne_s (hs_eq_v ▸ hlt_c)]
          have hδu_le_sec : (δu / 2) * ℓ ≤
              2 * (L / m) ^ 2 * M₁_raw * ω * (r₀ ^ E_v) ^ (s - a) * ℓ := by
            have hdiff_ge : δu * ℓ ≤ effectiveCurvature f (x (s + 1)) (x s) - ℓ := by
              linarith [hℓ_mul]
            have hphi_le : phiRatio LBar ((1 + δu) * ℓ) ℓ m ^ (2 * (s - a)) ≤
                (r₀ ^ E_v) ^ (s - a) := by
              rw [pow_mul]
              exact pow_le_pow_left₀ (sq_nonneg _) (hphi_pow ℓ ⟨hℓ_lo, hℓ_hi⟩) (s - a)
            have hQ_le_M : quadSecantConst LBar L m γ δLam ≤ M₁_raw :=
              le_mul_of_one_le_left (quadSecantConst_pos hm hLBar).le (le_max_left 1 δu)
            have hsec_bound : 2 * (L / m) ^ 2 * quadSecantConst LBar L m γ δLam * ω *
                phiRatio LBar ((1 + δu) * ℓ) ℓ m ^ (2 * (s - a)) * ℓ ≤
                2 * (L / m) ^ 2 * M₁_raw * ω * (r₀ ^ E_v) ^ (s - a) * ℓ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hQ_le_M (by positivity)) hω.le)
                  hphi_le (pow_nonneg (phiRatio_mem_Icc _ _ _ _).1 _) (by positivity))
                hℓ_pos.le
            linarith
          have hδu_div : 1 ≤ (4 * (L / m) ^ 2 * M₁_raw * ω / δu) * (r₀ ^ E_v) ^ (s - a) := by
            have h1 : δu / 2 ≤ 2 * (L / m) ^ 2 * M₁_raw * ω * (r₀ ^ E_v) ^ (s - a) :=
              le_of_mul_le_mul_right hδu_le_sec hℓ_pos
            rw [div_mul_eq_mul_div, one_le_div hδu]; linarith
          have hrpow_pos : 0 < (r₀ ^ E_v) ^ (s - a) :=
            pow_pos (Real.rpow_pos_of_pos hr₀_pos E_v) (s - a)
          have hlog_ineq := Real.log_le_log zero_lt_one hδu_div
          rw [Real.log_one, Real.log_mul (by positivity) hrpow_pos.ne', Real.log_pow,
            Real.rpow_def_of_pos hr₀_pos, Real.log_exp] at hlog_ineq
          have hsa_eq : ((s - a : ℕ) : ℝ) = ((F v).card : ℝ) - 2 := by
            have : s - a + 2 = (F v).card := by omega
            have hcast : ((s - a + 2 : ℕ) : ℝ) = ((F v).card : ℝ) := by exact_mod_cast this
            push_cast at hcast; linarith
          have hmul_sa : (((F v).card : ℝ) - 2) * (E_v * (-Real.log r₀)) ≤
              Real.log (4 * (L / m) ^ 2 * M₁_raw * ω / δu) := by rw [← hsa_eq]; linarith
          have h2pad : 2 * (E_v * (-Real.log r₀)) ≤ pad := by
            dsimp [pad]; linarith [mul_le_mul_of_nonneg_right hEv_ub hnlr₀.le]
          have hsum_log : ((F v).card : ℝ) * (E_v * (-Real.log r₀)) ≤
              Real.log (4 * (L / m) ^ 2 * M₁_raw * ω / δu) + pad := by linarith
          have hlt8 : Real.log (4 * (L / m) ^ 2 * M₁_raw * ω / δu) + pad <
              Real.log (8 * (L / m) ^ 2 * M₁ * ω / δu) := by
            rw [← Real.log_exp pad, ← Real.log_mul (by positivity) (Real.exp_pos pad).ne']
            refine Real.log_lt_log (by positivity) ?_
            rw [show 8 * (L / m) ^ 2 * M₁ * ω / δu =
              2 * ((4 * (L / m) ^ 2 * M₁_raw * ω / δu) * Real.exp pad) by dsimp [M₁]; ring]
            linarith [mul_pos (show 0 < 4 * (L / m) ^ 2 * M₁_raw * ω / δu by positivity)
              (Real.exp_pos pad)]
          exact hsum_log.trans_lt hlt8
      have hdiv_r₀ : ((F v).card : ℝ) <
          (Real.log (8 * (L / m) ^ 2 * M₁ * ω / δu) / (-Real.log r₀)) * (1 / E_v) := by
        rw [div_mul_div_comm, mul_one, lt_div_iff₀ (mul_pos hnlr₀ hEv_pos), mul_comm (-Real.log r₀)]
        exact hcard_log
      have hmono_r : Real.log (8 * (L / m) ^ 2 * M₁ * ω / δu) / (-Real.log r₀) ≤ C_log := by
        dsimp [C_log]
        rw [show -Real.log (8 * (L / m) ^ 2 * M₁ * ω / δu) / Real.log r' =
          Real.log (8 * (L / m) ^ 2 * M₁ * ω / δu) / (-Real.log r') by ring]
        exact div_le_div_of_nonneg_left (hpad_pos.trans hlog_arg_gt).le hnlr' hnlr'_le
      exact hdiv_r₀.trans_le (mul_le_mul_of_nonneg_right hmono_r (by positivity))
    have ht_lt := geometric_antitone_plateau_sum_lt hm hγ hδu hδm hC_log_pos hαPhi
      hant hm0_le hgeom ht_pos hgt_t hdur
    linarith
  · push Not at hL_reg
    refine ⟨1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one, ?_⟩
    intro _ _ _ _ _ _ htraj hgeom _ _ _ _ t _
    obtain ⟨_, _, _, hant, hm0_le, _, _, _⟩ :=
      (isNagFreeTrajectory_def L f LBar _ _ _).mp htraj
    exact ⟨(satisfiesGeometricUpdate_iff.mp hgeom).2.1 t,
      (hant (Nat.zero_le t)).trans (hm0_le.trans hL_reg.le)⟩

end

end Papers.arxiv_2506_13033
