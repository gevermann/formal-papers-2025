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

public import Papers.arxiv_2506_13033.LocalPerturbationModes

/-!
# Piecewise-LTI Mode Perturbation Error Bound

Piecewise-LTI Duhamel + discrete Gronwall discrepancy bound between the true NAG-free trajectory
and the open-loop quadratic-model trajectory for locally Hessian-Lipschitz
`f ∈ \mathcal{S}(L, m)` (`arXiv:2506.13033v3`) under standard Lean
axioms (re-exporting `LocalPerturbationModes`):

- `perturbed_mode_error_le`: `‖X_t - X^Q_t‖ ≤ C_pert ‖x_0 - x^\star‖^2 ∏ ρ(m_k, m)`.
-/

namespace Papers.arxiv_2506_13033

open Set
open scoped Gradient Matrix

public section

/-- Piecewise-LTI trajectory perturbation bound: for locally Hessian-Lipschitz
`f ∈ \mathcal{S}(L, m)`, while `mEst k > (1 + δm) m` on `k < t`, the `ℓ²` mode-state discrepancy
between the true NAG-free trajectory and the open-loop quadratic-model trajectory is
`O(‖x 0 - minimizer f‖ ^ 2 * ∏_{k=1}^{t-1} ρ(m_k, m))`. -/
theorem perturbed_mode_error_le {d : ℕ} [NeZero d] {L m LBar γ δLam δm : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothStronglyConvex L m f)
    (hH : HasLocallyLipschitzHessianAt f (minimizer f))
    (hLLBar : L < LBar) (hδLam : δLam ∈ Ioo (0 : ℝ) 1) (hδm : 0 < δm) :
    ∃ C_pert > 0, ∃ ε_pert > 0,
      ∀ {x y : ℕ → EuclideanSpace ℝ (Fin d)} {mEst : ℕ → ℝ},
        IsNagFreeTrajectory L f LBar x y mEst →
        SatisfiesGeometricUpdateWeak m γ mEst →
        HasEigenvalueSeparation δLam L m f (minimizer f) mEst →
        ‖x 0 - minimizer f‖ ≤ ε_pert →
        ∀ {t : ℕ}, 1 ≤ t → (∀ k < t, (1 + δm) * m < mEst k) →
          let xStar := minimizer f
          let fQ := quadraticModel (hessianOp f xStar) xStar
          let xQ := nagFreeDrivenX fQ LBar (x 0) mEst
          Real.sqrt (∑ i : Fin d, modeNormSq (modeState f xStar x i t - modeState f xStar xQ i t)) ≤
            C_pert * ‖x 0 - xStar‖ ^ 2 *
              ∏ k ∈ Finset.Ico 1 t, nagSpectralRadius LBar (mEst k) m := by
  classical
  set xStar := minimizer f
  obtain ⟨L_H, hLH, ε_H, hεH, hlip⟩ := (hasLocallyLipschitzHessianAt_iff).mp hH
  have hm := hf.strong_pos; have hL := hf.smooth_pos
  have hmL : m ≤ L := hf.le_smooth
  have hLBar : 0 < LBar := hL.trans hLLBar
  have hm_lt_LBar : m < LBar := hmL.trans_lt hLLBar
  have hκBar_gt1 : 1 < LBar / m := (one_lt_div hm).mpr hm_lt_LBar
  set δSep := min δLam (δm * m / L)
  have hδSep : 0 < δSep := lt_min hδLam.1 (by positivity)
  set B := max 1 (16 / ((LBar - L) / LBar * δSep * (L / LBar)))
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB_pos : 0 < B := zero_lt_one.trans_le hB1
  set ρMin := accRate (LBar / m)
  have hρMin_pos : 0 < ρMin := (accRate_mem_Ioo hκBar_gt1).1
  set q := Real.sqrt (gdRate (LBar / m))
  have hgd_nn : 0 ≤ gdRate (LBar / m) := by
    rw [gdRate_apply]; exact div_nonneg (by linarith) (by linarith)
  have hgd_lt1 : gdRate (LBar / m) < 1 := by
    rw [gdRate_apply, div_lt_one (by linarith)]; linarith
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq1 : q < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hgd_nn hgd_lt1
  have h1mq : 0 < 1 - q := sub_pos.mpr hq1
  set C_sum := Real.sqrt B * (36 * L_H * Real.sqrt (LBar / m) / (LBar * ρMin * (1 - q)))
  have hC_sum_pos : 0 < C_sum := by
    have : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
    have : 0 < Real.sqrt (LBar / m) := Real.sqrt_pos.mpr (div_pos hLBar hm)
    dsimp [C_sum]; positivity
  set M_Q0 := Real.sqrt (quadModeUpperConst LBar L m γ δSep)
  have hMQ0_pos : 0 < M_Q0 :=
    Real.sqrt_pos.mpr (by linarith [quadModeUpperConst_ge_two LBar L m γ δSep])
  set K_step := Real.exp 1 * Real.sqrt B
  have hK1 : 1 ≤ K_step := by
    have h1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have h2 : 1 ≤ Real.sqrt B := Real.one_le_sqrt.mpr hB1
    nlinarith
  set D_step := Real.exp 1 * C_sum * M_Q0
  have hD_pos : 0 < D_step := mul_pos (mul_pos (Real.exp_pos 1) hC_sum_pos) hMQ0_pos
  set N_sw := Nat.floor (Real.logb γ (L / m)) + 1
  set C_pert := K_step ^ (N_sw + 1) * (2 * L_H / LBar + ((N_sw + 1 : ℕ) : ℝ) * D_step)
  have hC_pert_pos : 0 < C_pert := by
    have hK_pos : 0 < K_step := zero_lt_one.trans_le hK1
    have h1 : 0 < 2 * L_H / LBar := by positivity
    have h2 : 0 ≤ ((N_sw + 1 : ℕ) : ℝ) * D_step := by positivity
    exact mul_pos (pow_pos hK_pos _) (by linarith)
  set ε_pert := min (ε_H / (6 * Real.sqrt (LBar / m))) (1 / C_sum)
  have hε_pert_pos : 0 < ε_pert := by
    have : 0 < Real.sqrt (LBar / m) := Real.sqrt_pos.mpr (div_pos hLBar hm)
    exact lt_min (div_pos hεH (by positivity)) (div_pos zero_lt_one hC_sum_pos)
  refine ⟨C_pert, hC_pert_pos, ε_pert, hε_pert_pos, ?_⟩
  intro x y mEst htraj hgeom hsep hx0_le t ht_ge1 hm_gt
  set fQ := quadraticModel (hessianOp f xStar) xStar
  set xQ := nagFreeDrivenX fQ LBar (x 0) mEst
  set yQ := nagFreeDrivenY fQ LBar (x 0) mEst
  obtain ⟨hy0, hy_step, hx_step, hant, hm0_le, hm_pos, _, _⟩ :=
    (isNagFreeTrajectory_def L f LBar x y mEst).mp htraj
  obtain ⟨_, hLam0, hsep_all⟩ := (hasEigenvalueSeparation_def δLam L m f xStar mEst).mp hsep
  have hgrad_xStar : DifferentiableAt ℝ (∇ f) xStar := hH.differentiableAt_grad
  have hSym : (hessianOp f xStar).toLinearMap.IsSymmetric :=
    isSymmetric_hessianOp hf.differentiable hgrad_xStar
  have hgradQ : ∀ z, ∇ fQ z = hessianOp f xStar (z - xStar) :=
    (hf.quadraticModel_hessian hgrad_xStar).2.2.2.2
  have heig_mem : ∀ i : Fin d, hessianEigenvalues f xStar i ∈ Icc m L :=
    fun i ↦ hf.hessianEigenvalues_mem_Icc hgrad_xStar i
  have hm_ge : ∀ r < t, m ≤ mEst r := fun r hr ↦ by
    linarith [hm_gt r hr, mul_pos hδm hm]
  have hm_mem : ∀ k : ℕ, mEst k ∈ Ioc 0 LBar := fun k ↦
    ⟨hm_pos k, (hant (Nat.zero_le k)).trans (hm0_le.trans hLLBar.le)⟩
  have hsep_all_modes :
      ∀ k < t, ∀ i : Fin d, δSep * L ≤ |mEst k - hessianEigenvalues f xStar i| := by
    intro k hk i
    rcases eq_or_lt_of_le (heig_mem i).1 with hEq | hlt_i
    · rw [← hEq, abs_of_pos (by linarith [hm_gt k hk, mul_pos hδm hm])]
      have h1 : δSep * L ≤ (δm * m / L) * L := mul_le_mul_of_nonneg_right (min_le_right _ _) hL.le
      rw [div_mul_cancel₀ _ hL.ne'] at h1
      linarith [hm_gt k hk]
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hL.le).trans (hsep_all k i hlt_i).le
  have hx_decay := localPertNormXSubMinimizerLeOfGe hf hmL hLLBar.le htraj hm_ge
  have hx_ball : ∀ k ≤ t, ‖x k - xStar‖ ≤ ε_H := fun k hk ↦ by
    have h1 := hx_decay k hk
    have hq_pow : q ^ (k - 1) ≤ 1 := pow_le_one₀ hq0 hq1.le
    have h2 : ‖x k - xStar‖ ≤ 6 * Real.sqrt (LBar / m) * ‖x 0 - xStar‖ := by
      calc ‖x k - xStar‖ ≤ 6 * Real.sqrt (LBar / m) * q ^ (k - 1) * ‖x 0 - xStar‖ := h1
        _ ≤ 6 * Real.sqrt (LBar / m) * 1 * ‖x 0 - xStar‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_pow (by positivity))
              (norm_nonneg _)
        _ = 6 * Real.sqrt (LBar / m) * ‖x 0 - xStar‖ := by ring
    have h3 : ‖x 0 - xStar‖ ≤ ε_H / (6 * Real.sqrt (LBar / m)) := hx0_le.trans (min_le_left _ _)
    have hden_pos : 0 < 6 * Real.sqrt (LBar / m) := by
      have := Real.sqrt_pos.mpr (div_pos hLBar hm); positivity
    exact h2.trans ((le_div_iff₀' hden_pos).mp h3)
  have hρ_ge_min : ∀ k < t, ρMin ≤ nagSpectralRadius LBar (mEst k) m := fun k hk ↦ by
    have h1 := monotoneOn_nagSpectralRadius_snd hLBar hm.le hm_lt_LBar.le
      ⟨le_rfl, hm_lt_LBar.le⟩ ⟨hm_ge k hk, (hm_mem k).2⟩ (hm_ge k hk)
    dsimp only at h1
    rwa [nagSpectralRadius_self hLBar hm hm_lt_LBar.le] at h1
  let R : ℕ → ℝ := fun k ↦ ∏ j ∈ Finset.Ico 1 k, nagSpectralRadius LBar (mEst j) m
  have hR_pos : ∀ k ≤ t, 0 < R k := fun k hk ↦
    Finset.prod_pos fun j hj ↦ hρMin_pos.trans_le (hρ_ge_min j (by
      have := (Finset.mem_Ico.mp hj).2; omega))
  let E : ℕ → Fin d → Fin 2 → ℝ :=
    fun k i ↦ modeState f xStar x i k - modeState f xStar xQ i k
  let e : ℕ → Fin d → Fin 2 → ℝ :=
    fun k i ↦ ![0, eigenCoord f xStar (modePertVec f LBar xStar x mEst k) i]
  let u : ℕ → ℝ := fun k ↦ localPertModeVecNorm (E k) / R k
  have hu_nn : ∀ k ≤ t, 0 ≤ u k :=
    fun k hk ↦ div_nonneg (localPertModeVecNorm_nonneg _) (hR_pos k hk).le
  have hE_step : ∀ k : ℕ, 1 ≤ k → ∀ i : Fin d,
      E (k + 1) i = companionMat LBar (mEst k) (hessianEigenvalues f xStar i) *ᵥ E k i + e k i := by
    intro k hk i
    have hx_eq := modeState_succ_eq_companionMat_add hSym LBar hy_step hx_step i hk
    have hxQ_eq := modeState_succ_eq_companionMat hSym hgradQ LBar
      (fun r ↦ nagFreeDrivenY_succ fQ LBar (x 0) mEst r)
      (fun r ↦ nagFreeDrivenX_succ fQ LBar (x 0) mEst r) i hk
    dsimp only [E, e]
    rw [hx_eq, hxQ_eq, Matrix.mulVec_sub]; abel
  have hX_norm : ∀ j, 1 ≤ j → j < t →
      localPertModeVecNorm (fun i ↦ modeState f xStar x i j) ≤
        9 * Real.sqrt (LBar / m) * q ^ (j - 2) * ‖x 0 - xStar‖ := by
    intro j hj1 hjt
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj1
    have hsum : ∑ i : Fin d, modeNormSq (modeState f xStar x i (r + 1)) =
        ‖x r - xStar‖ ^ 2 + ‖x (r + 1) - xStar‖ ^ 2 :=
      sum_modeNormSq_modeState_succ f xStar x r
    have h1 := hx_decay r (by omega)
    have h2 := hx_decay (r + 1) (by omega)
    have hq_le : q ^ r ≤ q ^ (r - 1) := by
      rcases r with _ | r
      · simp
      · simp only [Nat.add_sub_cancel]; rw [pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg hq0 r) hq1.le
    have h2' : ‖x (r + 1) - xStar‖ ≤
        6 * Real.sqrt (LBar / m) * q ^ (r - 1) * ‖x 0 - xStar‖ := by
      simpa only [Nat.add_sub_cancel] using h2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hq_le (by positivity)) (norm_nonneg _))
    rw [show r + 1 - 2 = r - 1 by omega]
    set M := Real.sqrt (LBar / m) * q ^ (r - 1) * ‖x 0 - xStar‖
    have hM_nn : 0 ≤ M := by positivity
    have h1M : ‖x r - xStar‖ ≤ 6 * M := h1.trans_eq (by dsimp only [M, q]; ring)
    have h2M : ‖x (r + 1) - xStar‖ ≤ 6 * M := h2'.trans_eq (by dsimp only [M]; ring)
    have hsq1 : ‖x r - xStar‖ ^ 2 ≤ (6 * M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1M 2
    have hsq2 : ‖x (r + 1) - xStar‖ ^ 2 ≤ (6 * M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2M 2
    rw [localPertModeVecNorm_apply]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [hsum]
    calc ‖x r - xStar‖ ^ 2 + ‖x (r + 1) - xStar‖ ^ 2 ≤ (6 * M) ^ 2 + (6 * M) ^ 2 :=
        add_le_add hsq1 hsq2
      _ ≤ (9 * M) ^ 2 := by nlinarith [sq_nonneg M]
      _ = (9 * Real.sqrt (LBar / m) * q ^ (r - 1) * ‖x 0 - xStar‖) ^ 2 := by dsimp [M]; ring
  have hXQ_norm : ∀ j, 1 ≤ j → j ≤ t →
      localPertModeVecNorm (fun i ↦ modeState f xStar xQ i j) ≤ M_Q0 * R j * ‖x 0 - xStar‖ := by
    intro j hj1 hjt
    rw [localPertModeVecNorm_apply]
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (mul_nonneg hMQ0_pos.le (hR_pos j hjt).le)
      (norm_nonneg _), ?_⟩
    have hyQ0 : yQ 0 = xQ 0 :=
      (nagFreeDrivenY_zero fQ LBar (x 0) mEst).trans (nagFreeDrivenX_zero fQ LBar (x 0) mEst).symm
    have hper : ∀ i : Fin d, modeNormSq (modeState f xStar xQ i j) ≤
        quadModeUpperConst LBar L m γ δSep * R j ^ 2 * eigenCoord f xStar (x 0 - xStar) i ^ 2 := by
      intro i
      have h1 := modeState_norm_sq_le hm hmL hLLBar hSym hgradQ (x := xQ) (y := yQ)
        hyQ0 (fun r ↦ nagFreeDrivenY_succ fQ LBar (x 0) mEst r)
        (fun r ↦ nagFreeDrivenX_succ fQ LBar (x 0) mEst r)
        hant hm0_le hgeom ⟨hm.le.trans (heig_mem i).1, (heig_mem i).2⟩ hδSep hj1
        (fun k hk ↦ hsep_all_modes k (by have := (Finset.mem_Ico.mp hk).2; omega) i)
      have hxQ0 : xQ 0 = x 0 := nagFreeDrivenX_zero fQ LBar (x 0) mEst
      rw [hxQ0] at h1
      have hprod_le : ∏ k ∈ Finset.Ico 1 j,
            nagSpectralRadius LBar (mEst k) (hessianEigenvalues f xStar i) ^ 2 ≤ R j ^ 2 := by
        dsimp [R]; rw [← Finset.prod_pow]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun k hk ↦
          pow_le_pow_left₀ (nagSpectralRadius_nonneg _ _ _)
            (nagSpectralRadius_le_of_le (hm_mem k) hm.le (heig_mem i).1
              ((heig_mem i).2.trans hLLBar.le)) 2
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hprod_le
          (by linarith [quadModeUpperConst_ge_two LBar L m γ δSep])) (sq_nonneg _))
    calc
      ∑ i : Fin d, modeNormSq (modeState f xStar xQ i j)
        ≤ ∑ i : Fin d, quadModeUpperConst LBar L m γ δSep * R j ^ 2 *
            eigenCoord f xStar (x 0 - xStar) i ^ 2 := Finset.sum_le_sum fun i _ ↦ hper i
      _ = quadModeUpperConst LBar L m γ δSep * R j ^ 2 *
            ∑ i : Fin d, eigenCoord f xStar (x 0 - xStar) i ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = (M_Q0 * R j * ‖x 0 - xStar‖) ^ 2 := by
          rw [sum_eigenCoord_sq_eq_norm_sq, mul_pow, mul_pow,
            Real.sq_sqrt (by linarith [quadModeUpperConst_ge_two LBar L m γ δSep])]
  let c : ℕ → ℝ := fun j ↦
    Real.sqrt B * (18 * L_H * Real.sqrt (LBar / m) / (LBar * ρMin)) *
      q ^ (j - 2) * ‖x 0 - xStar‖
  have hc_nn : ∀ j : ℕ, 0 ≤ c j := fun j ↦ by dsimp [c]; positivity
  have hc_sum_le : ∑ j ∈ Finset.Ico 1 t, c j ≤ C_sum * ‖x 0 - xStar‖ := by
    have hfac : ∑ j ∈ Finset.Ico 1 t, c j =
        Real.sqrt B * (18 * L_H * Real.sqrt (LBar / m) / (LBar * ρMin)) * ‖x 0 - xStar‖ *
          ∑ j ∈ Finset.Ico 1 t, q ^ (j - 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by dsimp [c]; ring
    rw [hfac]
    exact (mul_le_mul_of_nonneg_left (localPertSumIcoPowSubTwoLe hq0 hq1 t)
      (by positivity)).trans_eq
      (by dsimp [C_sum]; field_simp [hLBar.ne', hρMin_pos.ne', h1mq.ne']; ring)
  have hC_sum_x0 : C_sum * ‖x 0 - xStar‖ ≤ 1 := by
    have := hx0_le.trans (min_le_right _ _)
    rwa [le_div_iff₀' hC_sum_pos] at this
  have hpert_div : ∀ j, 1 ≤ j → j < t →
      Real.sqrt B * (localPertModeVecNorm (e j) / R (j + 1)) ≤
        c j * (M_Q0 * ‖x 0 - xStar‖ + u j) := by
    intro j hj1 hjt
    have he_eq : localPertModeVecNorm (e j) = ‖modePertVec f LBar xStar x mEst j‖ := by
      rw [localPertModeVecNorm_apply]
      dsimp [e]
      simp only [modeNormSq_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_pow two_ne_zero, zero_add, sum_eigenCoord_sq_eq_norm_sq,
        Real.sqrt_sq (norm_nonneg _)]
    have hX_sq : localPertModeVecNorm (fun i ↦ modeState f xStar x i j) ^ 2 =
        ‖x (j - 1) - xStar‖ ^ 2 + ‖x j - xStar‖ ^ 2 := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj1
      rw [localPertModeVecNorm_sq, sum_modeNormSq_modeState_succ, Nat.add_sub_cancel]
    have hmp := norm_modePertVec_le hf hLBar hLH.le hεH.le hlip (hm_mem j).1 (hm_mem j).2
      (hx_ball j (by omega)) (hx_ball (j - 1) (by omega))
    rw [← he_eq, ← hX_sq] at hmp
    have hX_tri : localPertModeVecNorm (fun i ↦ modeState f xStar x i j) ≤
        localPertModeVecNorm (fun i ↦ modeState f xStar xQ i j) + localPertModeVecNorm (E j) := by
      have hfun : (fun i : Fin d ↦ modeState f xStar x i j) =
          (fun i : Fin d ↦ modeState f xStar xQ i j) + E j := by
        ext i p; dsimp [E]; ring
      rw [hfun]; exact localPertModeVecNorm_add_le _ _
    have hX_bd2 : localPertModeVecNorm (fun i ↦ modeState f xStar x i j) ≤
        R j * (M_Q0 * ‖x 0 - xStar‖ + u j) := by
      have hRj := hR_pos j (by omega)
      have hE_eq : localPertModeVecNorm (E j) = R j * u j := by dsimp [u]; field_simp [hRj.ne']
      linarith [hXQ_norm j hj1 (by omega)]
    have hR_succ : ρMin * R j ≤ R (j + 1) := by
      dsimp [R]
      rw [show Finset.Ico 1 (j + 1) = insert j (Finset.Ico 1 j) by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
        Finset.prod_insert (by simp)]
      exact mul_le_mul_of_nonneg_right (hρ_ge_min j hjt) (hR_pos j (by omega)).le
    have hmp2 : localPertModeVecNorm (e j) ≤
        (2 * L_H / LBar) * (9 * Real.sqrt (LBar / m) * q ^ (j - 2) * ‖x 0 - xStar‖) *
          (R j * (M_Q0 * ‖x 0 - xStar‖ + u j)) := by
      rw [sq] at hmp
      exact hmp.trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hX_norm j hj1 hjt) hX_bd2 (localPertModeVecNorm_nonneg _) (by positivity))
          (by positivity))
    have hdiv1 := (div_le_div_of_nonneg_right hmp2 (hR_pos (j + 1) (by omega)).le).trans
      (div_le_div_of_nonneg_left (by
        have := hu_nn j (by omega); have := hR_pos j (by omega); positivity)
        (mul_pos hρMin_pos (hR_pos j (by omega))) hR_succ)
    have hmul_b := mul_le_mul_of_nonneg_left hdiv1 (Real.sqrt_nonneg B)
    have hRj_ne : R j ≠ 0 := (hR_pos j (by omega)).ne'
    exact hmul_b.trans_eq (by dsimp [c]; field_simp [hLBar.ne', hρMin_pos.ne', hRj_ne]; ring)
  have hconst_seg : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ t →
      (∀ k ∈ Finset.Ico (a + 1) b, ¬ (mEst k < mEst (k - 1))) →
      u b ≤ K_step * u a + D_step * ‖x 0 - xStar‖ ^ 2 := by
    intro a b ha hab hbt hno
    rcases eq_or_lt_of_le hab with rfl | hlt_ab
    · have hu_a := hu_nn a hbt
      nlinarith [mul_nonneg hD_pos.le (sq_nonneg ‖x 0 - xStar‖)]
    · have hm_eq_aux : ∀ k, a ≤ k → k < b → mEst k = mEst a := by
        intro k hak
        induction k, hak using Nat.le_induction with
        | base => intro _; rfl
        | succ k hak ih =>
          intro hk1
          have hnot : ¬ (mEst (k + 1) < mEst k) := by
            simpa using hno (k + 1) (Finset.mem_Ico.mpr ⟨by omega, hk1⟩)
          exact (le_antisymm (hant (Nat.le_succ k)) (not_lt.mp hnot)).trans (ih (by omega))
      have hm_eq : ∀ k ∈ Finset.Ico a b, mEst k = mEst a := fun k hk ↦
        hm_eq_aux k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
      set s := mEst a; set ρs := nagSpectralRadius LBar s m
      have hρs_pos : 0 < ρs := hρMin_pos.trans_le (hρ_ge_min a (by omega))
      have hmat_pow : ∀ (m : ℕ) (v : Fin d → Fin 2 → ℝ),
          localPertModeVecNorm
              (fun i ↦ (companionMat LBar s (hessianEigenvalues f xStar i) ^ m) *ᵥ v i) ≤
            Real.sqrt B * ρs ^ m * localPertModeVecNorm v := fun m v ↦ by
        rw [localPertModeVecNorm_apply]
        refine Real.sqrt_le_iff.mpr ⟨mul_nonneg
          (mul_nonneg (Real.sqrt_nonneg B) (pow_nonneg hρs_pos.le m))
            (localPertModeVecNorm_nonneg v), ?_⟩
        have hper : ∀ i : Fin d,
            modeNormSq ((companionMat LBar s (hessianEigenvalues f xStar i) ^ m) *ᵥ v i) ≤
              B * ρs ^ (2 * m) * modeNormSq (v i) := fun i ↦ by
          have h1 := modeNormSq_companionMat_pow_le_of_sep hL hLLBar (hm_mem a)
            ⟨hm.le.trans (heig_mem i).1, (heig_mem i).2⟩ hδSep
            (hsep_all_modes a (by omega) i) m (v i)
          have hρ_le : nagSpectralRadius LBar s (hessianEigenvalues f xStar i) ≤ ρs :=
            nagSpectralRadius_le_of_le (hm_mem a) hm.le (heig_mem i).1
              ((heig_mem i).2.trans hLLBar.le)
          exact h1.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul (le_max_right _ _)
              (pow_le_pow_left₀ (nagSpectralRadius_nonneg _ _ _) hρ_le (2 * m))
              (pow_nonneg (nagSpectralRadius_nonneg _ _ _) _) hB_pos.le)
            (modeNormSq_nonneg _))
        calc
          ∑ i : Fin d, modeNormSq ((companionMat LBar s (hessianEigenvalues f xStar i) ^ m) *ᵥ v i)
            ≤ ∑ i : Fin d, B * ρs ^ (2 * m) * modeNormSq (v i) :=
              Finset.sum_le_sum fun i _ ↦ hper i
          _ = B * ρs ^ (2 * m) * ∑ i : Fin d, modeNormSq (v i) := (Finset.mul_sum _ _ _).symm
          _ = (Real.sqrt B * ρs ^ m * localPertModeVecNorm v) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt hB_pos.le, localPertModeVecNorm_sq, ← pow_mul,
                mul_comm m 2]
      have hR_split : ∀ p q : ℕ, a ≤ p → p ≤ q → q ≤ b → R q = R p * ρs ^ (q - p) := by
        intro p q hap hpq hqb
        dsimp [R]
        rw [← Finset.prod_Ico_consecutive (fun r ↦ nagSpectralRadius LBar (mEst r) m)
            (by omega : 1 ≤ p) hpq]
        congr 1
        calc
          ∏ r ∈ Finset.Ico p q, nagSpectralRadius LBar (mEst r) m
            = ∏ _r ∈ Finset.Ico p q, ρs :=
              Finset.prod_congr rfl fun r hr ↦ by
                have := Finset.mem_Ico.mp hr
                rw [hm_eq r (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)]
          _ = ρs ^ (q - p) := by simp [Nat.card_Ico]
      have hduh := localPertDuhamelIco (G :=
        fun i ↦ companionMat LBar s (hessianEigenvalues f xStar i))
        (E := E) (e := e) (a := a) (b := b) (fun k hk i ↦ by
          have hk1 : 1 ≤ k := by have := (Finset.mem_Ico.mp hk).1; omega
          rw [← hm_eq k hk]; exact hE_step k hk1 i)
      have hA_def : ∀ n ∈ Finset.Icc a b,
          u n ≤ (Real.sqrt B * u a + (∑ j ∈ Finset.Ico a b, c j) * (M_Q0 * ‖x 0 - xStar‖)) +
            ∑ j ∈ Finset.Ico a n, c j * u j := by
        intro n hn
        obtain ⟨han, hnb⟩ := Finset.mem_Icc.mp hn
        have hEn_fun : E n =
            (fun i ↦ (companionMat LBar s (hessianEigenvalues f xStar i) ^ (n - a)) *ᵥ E a i) +
              (fun i ↦ ∑ j ∈ Finset.Ico a n,
                (companionMat LBar s (hessianEigenvalues f xStar i) ^ (n - 1 - j)) *ᵥ e j i) := by
          ext i p; exact congr_fun (hduh n hn i) p
        have hnorm_n : localPertModeVecNorm (E n) ≤
            Real.sqrt B * ρs ^ (n - a) * localPertModeVecNorm (E a) +
              ∑ j ∈ Finset.Ico a n,
                Real.sqrt B * ρs ^ (n - 1 - j) * localPertModeVecNorm (e j) := by
          rw [hEn_fun]
          refine (localPertModeVecNorm_add_le _ _).trans (add_le_add (hmat_pow (n - a) (E a)) ?_)
          exact (localPertModeVecNorm_sum_le (Finset.Ico a n) _).trans
            (Finset.sum_le_sum fun j _ ↦ hmat_pow (n - 1 - j) (e j))
        have hRn_pos : 0 < R n := hR_pos n (hnb.trans hbt)
        have hdiv_n := div_le_div_of_nonneg_right hnorm_n hRn_pos.le
        rw [add_div, Finset.sum_div] at hdiv_n
        have hterm1 : Real.sqrt B * ρs ^ (n - a) * localPertModeVecNorm (E a) / R n =
          Real.sqrt B * u a := by
          rw [hR_split a n le_rfl han hnb]
          dsimp [u]; field_simp [(hR_pos a (by omega)).ne', (pow_pos hρs_pos (n - a)).ne']
        have hterm2 : ∑ j ∈ Finset.Ico a n,
            Real.sqrt B * ρs ^ (n - 1 - j) * localPertModeVecNorm (e j) / R n =
            ∑ j ∈ Finset.Ico a n, Real.sqrt B * (localPertModeVecNorm (e j) / R (j + 1)) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          obtain ⟨haj, hjn⟩ := Finset.mem_Ico.mp hj
          rw [hR_split (j + 1) n (by omega) hjn hnb, show n - (j + 1) = n - 1 - j by omega]
          field_simp [(hR_pos (j + 1) (by omega)).ne', (pow_pos hρs_pos (n - 1 - j)).ne']
        have hsum_bd : ∑ j ∈ Finset.Ico a n,
              Real.sqrt B * (localPertModeVecNorm (e j) / R (j + 1)) ≤
            (∑ j ∈ Finset.Ico a b, c j) * (M_Q0 * ‖x 0 - xStar‖) +
              ∑ j ∈ Finset.Ico a n, c j * u j := by
          have h1 : ∑ j ∈ Finset.Ico a n, Real.sqrt B * (localPertModeVecNorm (e j) / R (j + 1)) ≤
              ∑ j ∈ Finset.Ico a n, (c j * (M_Q0 * ‖x 0 - xStar‖) + c j * u j) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            obtain ⟨haj, hjn⟩ := Finset.mem_Ico.mp hj
            exact (hpert_div j (by omega) (by omega)).trans_eq (by ring)
          rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h1
          have hsub_sum : ∑ j ∈ Finset.Ico a n, c j ≤ ∑ j ∈ Finset.Ico a b, c j :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun j hj ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1,
                lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hnb⟩) (fun j _ _ ↦ hc_nn j)
          linarith [mul_le_mul_of_nonneg_right hsub_sum
            (mul_nonneg hMQ0_pos.le (norm_nonneg (x 0 - xStar)))]
        change u n ≤ _
        dsimp [u] at hdiv_n ⊢
        rw [hterm1, hterm2] at hdiv_n
        linarith
      have hsub_c : ∑ j ∈ Finset.Ico a b, c j ≤ C_sum * ‖x 0 - xStar‖ :=
        (Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj ↦ Finset.mem_Ico.mpr ⟨ha.trans (Finset.mem_Ico.mp hj).1,
            lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hbt⟩) (fun j _ _ ↦ hc_nn j)).trans hc_sum_le
      have hgron := localPertDiscreteGronwallIco hab
        (add_nonneg (mul_nonneg (Real.sqrt_nonneg B) (hu_nn a (by omega)))
          (mul_nonneg (Finset.sum_nonneg fun j _ ↦ hc_nn j) (by positivity)))
        (fun j _ ↦ hc_nn j) hA_def
      have hexp_le : Real.exp (∑ j ∈ Finset.Ico a b, c j) ≤ Real.exp 1 :=
        Real.exp_le_exp.mpr (hsub_c.trans hC_sum_x0)
      have hA_le : Real.sqrt B * u a + (∑ j ∈ Finset.Ico a b, c j) * (M_Q0 * ‖x 0 - xStar‖) ≤
          Real.sqrt B * u a + C_sum * M_Q0 * ‖x 0 - xStar‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_right hsub_c
          (mul_nonneg hMQ0_pos.le (norm_nonneg (x 0 - xStar)))
        linarith [show C_sum * ‖x 0 - xStar‖ * (M_Q0 * ‖x 0 - xStar‖) =
          C_sum * M_Q0 * ‖x 0 - xStar‖ ^ 2 by ring]
      have hA_nn : 0 ≤ Real.sqrt B * u a + C_sum * M_Q0 * ‖x 0 - xStar‖ ^ 2 :=
        add_nonneg (mul_nonneg (Real.sqrt_nonneg B) (hu_nn a (by omega))) (by positivity)
      exact (hgron.trans (mul_le_mul hA_le hexp_le (Real.exp_pos _).le hA_nn)).trans_eq
        (by dsimp [K_step, D_step]; ring)
  let S' : ℕ → Finset ℕ := fun n ↦ (Finset.Ico 2 n).filter (fun k ↦ mEst k < mEst (k - 1))
  have hind : ∀ sw n : ℕ, (S' n).card = sw → 1 ≤ n → n ≤ t →
      u n ≤ K_step ^ (sw + 1) * (u 1 + ((sw + 1 : ℕ) : ℝ) * D_step * ‖x 0 - xStar‖ ^ 2) := by
    intro sw; induction sw with
    | zero =>
      intro n hcard hn1 hnt
      have hS_empty : S' n = ∅ := Finset.card_eq_zero.mp hcard
      have hno : ∀ k ∈ Finset.Ico 2 n, ¬ (mEst k < mEst (k - 1)) := fun k hk hlt ↦ by
        have : k ∈ S' n := Finset.mem_filter.mpr ⟨hk, hlt⟩
        rw [hS_empty] at this; exact Finset.notMem_empty k this
      have hseg := hconst_seg 1 n le_rfl hn1 hnt hno
      simp only [zero_add, pow_one, Nat.cast_one, one_mul]
      have hD_nn : 0 ≤ D_step * ‖x 0 - xStar‖ ^ 2 := mul_nonneg hD_pos.le (sq_nonneg _)
      have hKD : D_step * ‖x 0 - xStar‖ ^ 2 ≤ K_step * (D_step * ‖x 0 - xStar‖ ^ 2) :=
        le_mul_of_one_le_left hD_nn hK1
      linarith [hseg, show K_step * (u 1 + D_step * ‖x 0 - xStar‖ ^ 2) =
        K_step * u 1 + K_step * (D_step * ‖x 0 - xStar‖ ^ 2) by ring]
    | succ sw ih =>
      intro n hcard hn1 hnt
      have hne_S : (S' n).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨s, hs_eq⟩ : ∃ s, (S' n).max' hne_S = s := ⟨_, rfl⟩
      have hs_mem : s ∈ S' n := hs_eq ▸ Finset.max'_mem (S' n) hne_S
      obtain ⟨hs2, hsn⟩ : 2 ≤ s ∧ s < n := Finset.mem_Ico.mp (Finset.mem_filter.mp hs_mem).1
      have hle_s : ∀ k ∈ S' n, k ≤ s := fun k hk ↦ hs_eq ▸ Finset.le_max' (S' n) k hk
      have hno_tail : ∀ k ∈ Finset.Ico (s + 1) n, ¬ (mEst k < mEst (k - 1)) := fun k hk hlt ↦ by
        obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Ico.mp hk
        have := hle_s k (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hk_hi⟩, hlt⟩)
        omega
      have hS_erase : S' s = (S' n).erase s := by
        ext k; simp only [S', Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase]
        refine ⟨fun ⟨⟨hk2, hks⟩, hlt⟩ ↦ ⟨by omega, ⟨hk2, by omega⟩, hlt⟩,
          fun ⟨hk_ne, ⟨hk2, hkn⟩, hlt⟩ ↦ ⟨⟨hk2, lt_of_le_of_ne
            (hle_s k (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hk2, hkn⟩, hlt⟩)) hk_ne⟩, hlt⟩⟩
      have hcard_s : (S' s).card = sw := by rw [hS_erase, Finset.card_erase_of_mem hs_mem]; omega
      have hih_s := ih s hcard_s (by omega) (by omega)
      have htail := hconst_seg s n (by omega) hsn.le hnt hno_tail
      have hK_pow1 : 1 ≤ K_step ^ (sw + 2) := one_le_pow₀ hK1
      have hK_nn : 0 ≤ K_step := zero_le_one.trans hK1
      have hstep := htail.trans (add_le_add (mul_le_mul_of_nonneg_left hih_s hK_nn) le_rfl)
      have hD_nn : 0 ≤ D_step * ‖x 0 - xStar‖ ^ 2 := mul_nonneg hD_pos.le (sq_nonneg _)
      calc
        u n ≤ K_step * (K_step ^ (sw + 1) *
                (u 1 + ((sw + 1 : ℕ) : ℝ) * D_step * ‖x 0 - xStar‖ ^ 2)) +
              D_step * ‖x 0 - xStar‖ ^ 2 := hstep
        _ = K_step ^ (sw + 2) * (u 1 + ((sw + 1 : ℕ) : ℝ) * D_step * ‖x 0 - xStar‖ ^ 2) +
              1 * (D_step * ‖x 0 - xStar‖ ^ 2) := by rw [pow_succ']; ring
        _ ≤ K_step ^ (sw + 2) * (u 1 + ((sw + 1 : ℕ) : ℝ) * D_step * ‖x 0 - xStar‖ ^ 2) +
              K_step ^ (sw + 2) * (D_step * ‖x 0 - xStar‖ ^ 2) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hK_pow1 hD_nn)
        _ = K_step ^ (sw + 2) * (u 1 + ((sw + 2 : ℕ) : ℝ) * D_step * ‖x 0 - xStar‖ ^ 2) := by
            push_cast; ring
  have hu1_le : u 1 ≤ (2 * L_H / LBar) * ‖x 0 - xStar‖ ^ 2 := by
    have hR1 : R 1 = 1 := by simp [R]
    have hE1 : localPertModeVecNorm (E 1) = ‖x 1 - xQ 1‖ := by
      rw [localPertModeVecNorm_apply]
      dsimp [E]
      have hsum : ∑ i : Fin d, modeNormSq (modeState f xStar x i 1 - modeState f xStar xQ i 1) =
          ‖x 1 - xQ 1‖ ^ 2 := by
        rw [← sum_eigenCoord_sq_eq_norm_sq f xStar (x 1 - xQ 1)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [modeState_succ, modeNormSq_apply, Pi.sub_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, xQ, nagFreeDrivenX_zero, sub_self,
          zero_pow two_ne_zero, zero_add]
        rw [← eigenCoord_sub_eq, show (x 1 - xStar) - (nagFreeDrivenX fQ LBar (x 0) mEst 1 - xStar)
          = x 1 - nagFreeDrivenX fQ LBar (x 0) mEst 1 by abel]
      rw [hsum, Real.sqrt_sq (norm_nonneg _)]
    dsimp [u]; rw [hR1, div_one, hE1]
    exact norm_sub_nagFreeDrivenX_one_le hf hLBar hLH.le hεH.le hlip hy0 hy_step hx_step
      (hm_mem 0).1 (hm_mem 0).2 (hx_ball 0 (Nat.zero_le t))
  have hsw_le : (S' t).card ≤ N_sw := switch_card_le_floor_logb hm hant hm0_le hgeom t
  have hpow_le : K_step ^ ((S' t).card + 1) ≤ K_step ^ (N_sw + 1) :=
    pow_le_pow_right₀ hK1 (by omega)
  have hcast_le : (((S' t).card + 1 : ℕ) : ℝ) ≤ ((N_sw + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
  have hut : u t ≤ C_pert * ‖x 0 - xStar‖ ^ 2 := by
    refine (hind (S' t).card t rfl ht_ge1 le_rfl).trans ?_
    have hinner : u 1 + (((S' t).card + 1 : ℕ) : ℝ) * D_step * ‖x 0 - xStar‖ ^ 2 ≤
        (2 * L_H / LBar + ((N_sw + 1 : ℕ) : ℝ) * D_step) * ‖x 0 - xStar‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcast_le hD_pos.le) (sq_nonneg ‖x 0 - xStar‖)
      linarith
    have hterm_nn : 0 ≤ u 1 + (((S' t).card + 1 : ℕ) : ℝ) * D_step * ‖x 0 - xStar‖ ^ 2 :=
      add_nonneg (hu_nn 1 ht_ge1)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hD_pos.le) (sq_nonneg _))
    exact (mul_le_mul hpow_le hinner hterm_nn
      (pow_nonneg (zero_le_one.trans hK1) _)).trans_eq (by dsimp only [C_pert]; ring)
  have hfinal : localPertModeVecNorm (E t) ≤ C_pert * ‖x 0 - xStar‖ ^ 2 * R t :=
    (div_le_iff₀ (hR_pos t le_rfl)).mp hut
  rw [localPertModeVecNorm_apply] at hfinal
  exact hfinal

end

end Papers.arxiv_2506_13033
