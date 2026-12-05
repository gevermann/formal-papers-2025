module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Abi Jaber, Alessandro Bondi, Nathan
   De Carvalho, Eyal Neuman, Sturmius Tuschmann, "Fredholm Approach to Nonlinear Propagator
   Models", arXiv:2503.04323 (v1), https://arxiv.org/abs/2503.04323. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04323.AprioriHelpers
import Papers.arxiv_2503_04323.AprioriPointwise
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Pathwise A Priori Estimates and `ℒ^∞` / `ℒ⁴` Regularity for Fredholm Solutions

Section 9 repaired pathwise `L²([0, T])` a priori estimate (`\label{a_priori_lemma}`,
`\label{est_apriori}`), `ℒ^∞(Ω, L²([0, T]))` regularity (`\label{cor_Linfinity}`), uniform
large-`γ` `essSup` bound (`\label{T:existence_uniqueness_beyond_monotonicity}`), and
`ℒ⁴(Ω, L²([0, T]))` regularity (Remark 2.14, `Nonlinear_Impact_paper.tex`, lines 541–547) for
`arXiv:2503.04323v1`.

Source discrepancies: In `arXiv:2503.04323v1` (Section 9, line 1673), `(𝐇_{φ,ϱ}^* u_hat)` was
bounded
pathwise by `√(T C_H) ‖u_hat‖_{L²([0, T])}` instead of via `C_H^*` and `m^{(t)}`, omitting
`√(C_H^*)` from `(9.3)` and `(9.5)` (see `AprioriCounterexample.lean` and
`README.md#formalization-notes`);
`ae_pathL2Norm_le_of_isFredholmSolution` proves the repaired inequality via `aprioriDualConst` and
`aprioriDenomConst`.
-/

public section
namespace Papers.arxiv_2503_04323
open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

section PublicApriori
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {T : ℝ}

/-- Repaired quantitative pathwise `L²([0, T])` a priori estimate for any solution `u_hat` to the
nonlinear stochastic Fredholm equation (`\label{a_priori_lemma}`, `\label{est_apriori}`), restoring
`√(C_H^*)` in `aprioriDualConst` and `aprioriDenomConst` (expressed directly with the progressive
conditional expectation `(ambMeasure T P)[· | ℱ.progressive]`). -/
theorem ae_pathL2Norm_le_of_isFredholmSolution
    {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hT : 0 ≤ T) {X₀ γ φ ϱ : ℝ} {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    (hGd : IsAdmissibleDualKernel T G) {h : ℝ → ℝ} (hh : HasBoundedDeriv h)
    (α g u_hat : ProgL2 ℱ P)
    (h_slip : 2 * Real.sqrt T * aprioriForwardConst T φ ϱ G h < γ)
    (h_den : 0 < aprioriDenomConst T γ φ ϱ G h)
    (hu : IsFredholmSolution ℱ P X₀ γ φ ϱ hG hh α g u_hat) :
    let α_tilde := effectiveSignal ℱ P X₀ φ ϱ α
    let hg := compProgL2 ℱ P hh.hasLinearGrowth g
    ∀ᵐ ω ∂P, pathL2Norm u_hat ω ≤ (aprioriDenomConst T γ φ ϱ G h)⁻¹ *
      (pathL2Norm α_tilde ω + pathL2Norm hg ω +
        aprioriDualConst T φ ϱ G h * (γ - 2 * Real.sqrt T * aprioriForwardConst T φ ϱ G h)⁻¹ *
          (Real.sqrt (∫ t : Set.Icc (0 : ℝ) T,
              ((ambMeasure T P)[fun p ↦ pathL2Sq α_tilde p.2 | ℱ.progressive]) (t, ω)
              ∂(timeMeasure T)) +
            Real.sqrt (∫ t : Set.Icc (0 : ℝ) T,
              ((ambMeasure T P)[fun p ↦ pathL2Sq hg p.2 | ℱ.progressive]) (t, ω)
              ∂(timeMeasure T)))) := by
  intro α_tilde hg
  have hγ : 0 < γ := lt_of_le_of_lt (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
    (aprioriForwardConst_nonneg T φ ϱ G hh)) h_slip
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · filter_upwards with ω
    have h0 : timeMeasure 0 = 0 := timeMeasure_eq_zero_of_nonpos le_rfl
    have hnorm0 : ∀ w : ProgL2 ℱ P, pathL2Norm w ω = 0 := fun w ↦ by
      rw [pathL2Norm_eq_sqrt, pathL2Sq_def, h0, integral_zero_measure, Real.sqrt_zero]
    simp [hnorm0, h0]
  let μT := timeMeasure T; let μ := ambMeasure T P; let H := penaltyKernel T φ ϱ
  have hH := isAdmissibleKernel_penaltyKernel T φ ϱ
  have hHd := isAdmissibleDualKernel_penaltyKernel T φ ϱ
  let K := derivSupNorm h; let C_HG := aprioriForwardConst T φ ϱ G h
  let D_HG := aprioriDualConst T φ ϱ G h; let η := (γ - 2 * Real.sqrt T * C_HG)⁻¹
  have hη_nn : 0 ≤ η := inv_nonneg.mpr (sub_pos.mpr h_slip).le
  have hK_nn : 0 ≤ K := derivSupNorm_nonneg hh
  have hC_nn : 0 ≤ C_HG := aprioriForwardConst_nonneg T φ ϱ G hh
  have hD_nn : 0 ≤ D_HG := aprioriDualConst_nonneg T φ ϱ G hh
  obtain ⟨hm_bnd, hu_pt⟩ := mProc_L2_bound hT_pos hγ hG hGd hh α g u_hat h_slip hu
  have h_om_ae := ae_om_time (hm_bnd.and (hu_pt.and
    ((condExp_rawBackwardAbs_le hT hH hHd u_hat).and (condExp_rawBackwardAbs_le hT hG hGd u_hat))))
  have hceα_int : Integrable (μ[fun p ↦ pathL2Sq α_tilde p.2 | ℱ.progressive])
      (μT.prod P) := by rw [← ambMeasure_def]; exact integrable_condExp
  have hceg_int : Integrable (μ[fun p ↦ pathL2Sq hg p.2 | ℱ.progressive])
      (μT.prod P) := by rw [← ambMeasure_def]; exact integrable_condExp
  have hceα_nn : ∀ᵐ p ∂μ, 0 ≤ (μ[fun p ↦ pathL2Sq α_tilde p.2 | ℱ.progressive]) p :=
    condExp_nonneg (Eventually.of_forall fun _ ↦ pathL2Sq_nonneg α_tilde _)
  have hceg_nn : ∀ᵐ p ∂μ, 0 ≤ (μ[fun p ↦ pathL2Sq hg p.2 | ℱ.progressive]) p :=
    condExp_nonneg (Eventually.of_forall fun _ ↦ pathL2Sq_nonneg hg _)
  filter_upwards [h_om_ae, ae_om_time (progRep_ae_eq u_hat).symm,
    ae_integrable_time_sq u_hat, ae_integrable_time_sq α_tilde, ae_integrable_time_sq hg,
    (integrable_progRep_sq u_hat).prod_left_ae, hceα_int.prod_left_ae, hceg_int.prod_left_ae,
    ae_om_time hceα_nn, ae_om_time hceg_nn, (runningNorm_props hT u_hat).2.2.1]
    with ω hω hru hu_t hα_t hg_t hpu_t hceα_t hceg_t hceα0 hceg0 hrun_le
  let f_u : Set.Icc (0 : ℝ) T → ℝ := fun t ↦ |(u_hat : _ → ℝ) (t, ω)|
  let f_α : Set.Icc (0 : ℝ) T → ℝ := fun t ↦ |(α_tilde : _ → ℝ) (t, ω)|
  let f_g : Set.Icc (0 : ℝ) T → ℝ := fun t ↦ |(hg : _ → ℝ) (t, ω)|
  let f_fH := detFwd (fun a b ↦ |H a b|) (fun s ↦ |progRep u_hat s ω|)
  let f_fG := detFwd (fun a b ↦ |G a b|) (fun s ↦ |progRep u_hat s ω|)
  let f_cα : Set.Icc (0 : ℝ) T → ℝ := fun t ↦
    Real.sqrt ((μ[fun p ↦ pathL2Sq α_tilde p.2 | ℱ.progressive]) (t, ω))
  let f_cg : Set.Icc (0 : ℝ) T → ℝ := fun t ↦
    Real.sqrt ((μ[fun p ↦ pathL2Sq hg p.2 | ℱ.progressive]) (t, ω))
  let B_const : ℝ := Real.sqrt T * C_HG * pathL2Norm u_hat ω
  have hl_pu : Real.sqrt (∫ s, |progRep u_hat s ω| ^ 2 ∂μT) = pathL2Norm u_hat ω := by
    rw [pathL2Norm_eq_sqrt, pathL2Sq_def]
    exact congrArg Real.sqrt (integral_congr_ae (hru.mono fun s hs ↦ by
      dsimp only [Function.uncurry, Prod.swap] at hs ⊢; rw [sq_abs, ← hs]))
  have hpu_m : Measurable (fun s ↦ |progRep u_hat s ω|) :=
    continuous_abs.measurable.comp ((measurable_progRep u_hat).comp
      (measurable_id.prodMk measurable_const))
  obtain ⟨_, hfH_b⟩ := detFwd_memLpTwoLe hT hH.abs hpu_m (by simpa only [sq_abs] using hpu_t)
  obtain ⟨_, hfG_b⟩ := detFwd_memLpTwoLe hT hG.abs hpu_m (by simpa only [sq_abs] using hpu_t)
  rw [kernelConst_abs, hl_pu] at hfH_b hfG_b
  have hc_l2b : ∀ {Z : Ω → ℝ}, (∀ᵐ t ∂μT, 0 ≤ (μ[fun p ↦ Z p.2 | ℱ.progressive]) (t, ω)) →
      Integrable (fun t ↦ (μ[fun p ↦ Z p.2 | ℱ.progressive]) (t, ω)) μT →
      MemLpTwoLe μT (fun t ↦ Real.sqrt ((μ[fun p ↦ Z p.2 | ℱ.progressive]) (t, ω)))
        (Real.sqrt (∫ t, (μ[fun p ↦ Z p.2 | ℱ.progressive]) (t, ω) ∂μT)) :=
    fun {Z} hZ0 hZint ↦ by
    have hm : Measurable fun t ↦ Real.sqrt ((μ[fun p ↦ Z p.2 | ℱ.progressive]) (t, ω)) :=
      Real.continuous_sqrt.measurable.comp ((stronglyMeasurable_condExp.measurable.mono
        (progressive_le_prod ℱ) le_rfl).comp (measurable_id.prodMk measurable_const))
    have hsq_eq : (fun t ↦ (Real.sqrt ((μ[fun p ↦ Z p.2 | ℱ.progressive]) (t, ω))) ^ 2)
        =ᵐ[μT] fun t ↦ (μ[fun p ↦ Z p.2 | ℱ.progressive]) (t, ω) :=
      hZ0.mono fun _ ht ↦ Real.sq_sqrt ht
    exact memLpTwoLe_of_sqrt hm.aestronglyMeasurable (hZint.congr hsq_eq.symm)
      (Real.sqrt_le_sqrt (integral_congr_ae hsq_eq).le)
  have hcα_b := hc_l2b hceα0 hceα_t
  have hcg_b := hc_l2b hceg0 hceg_t
  have hα_b : MemLpTwoLe μT f_α (pathL2Norm α_tilde ω) := memLpTwoLe_of_sqrt
    (continuous_abs.measurable.comp ((Lp.stronglyMeasurable (α_tilde : Lp ℝ 2 μ)).measurable.comp
      (measurable_id.prodMk measurable_const))).aestronglyMeasurable
    (by simpa only [f_α, sq_abs] using hα_t)
    (by rw [pathL2Norm_eq_sqrt, pathL2Sq_def]; simp only [f_α, sq_abs]; rfl)
  have hg_b : MemLpTwoLe μT f_g (pathL2Norm hg ω) := memLpTwoLe_of_sqrt
    (continuous_abs.measurable.comp ((Lp.stronglyMeasurable (hg : Lp ℝ 2 μ)).measurable.comp
      (measurable_id.prodMk measurable_const))).aestronglyMeasurable
    (by simpa only [f_g, sq_abs] using hg_t)
    (by rw [pathL2Norm_eq_sqrt, pathL2Sq_def]; simp only [f_g, sq_abs]; rfl)
  have h_pt_full : ∀ᵐ t ∂μT, 0 ≤ f_u t ∧ f_u t ≤ γ⁻¹ * (f_α t + f_g t + f_fH t + K * f_fG t +
      (D_HG * η) * (f_cα t + f_cg t + B_const)) := by
    filter_upwards [hω] with t ⟨ht_m, ht_u, ht_H, ht_G⟩
    refine ⟨abs_nonneg _, ?_⟩
    have hrun_t := mul_le_mul_of_nonneg_left (hrun_le t) (mul_nonneg (Real.sqrt_nonneg T) hC_nn)
    have ht_m' : Real.sqrt (∫ s, (mProc ℱ P u_hat ((t, ω), s)) ^ 2 ∂μT) ≤
        η * (f_cα t + f_cg t + B_const) :=
      ht_m.trans (mul_le_mul_of_nonneg_left (by linarith) hη_nn)
    have hD_eq : Real.sqrt (dualKernelConst T H) *
          Real.sqrt (∫ s, (mProc ℱ P u_hat ((t, ω), s)) ^ 2 ∂μT) +
        K * (Real.sqrt (dualKernelConst T G) *
          Real.sqrt (∫ s, (mProc ℱ P u_hat ((t, ω), s)) ^ 2 ∂μT)) =
        D_HG * Real.sqrt (∫ s, (mProc ℱ P u_hat ((t, ω), s)) ^ 2 ∂μT) := by
      dsimp only [D_HG]; rw [aprioriDualConst_def]; ring
    have hD_step : (μ[rawBackwardAbs H u_hat | ℱ.progressive]) (t, ω) +
        K * (μ[rawBackwardAbs G u_hat | ℱ.progressive]) (t, ω) ≤
        D_HG * (η * (f_cα t + f_cg t + B_const)) :=
      ((add_le_add ht_H (mul_le_mul_of_nonneg_left ht_G hK_nn)).trans_eq hD_eq).trans
        (mul_le_mul_of_nonneg_left ht_m' hD_nn)
    exact ht_u.trans (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hγ.le))
  have hB_nn : 0 ≤ B_const := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC_nn)
    (pathL2Norm_nonneg _ _)
  have hfH_nn : 0 ≤ Real.sqrt T * Real.sqrt (kernelConst T H) * pathL2Norm u_hat ω :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (pathL2Norm_nonneg _ _)
  have hfG_nn : 0 ≤ Real.sqrt T * Real.sqrt (kernelConst T G) * pathL2Norm u_hat ω :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (pathL2Norm_nonneg _ _)
  have hαg_nn : 0 ≤ pathL2Norm α_tilde ω + pathL2Norm hg ω :=
    add_nonneg (pathL2Norm_nonneg _ _) (pathL2Norm_nonneg _ _)
  have hαgH_nn : 0 ≤ pathL2Norm α_tilde ω + pathL2Norm hg ω +
      Real.sqrt T * Real.sqrt (kernelConst T H) * pathL2Norm u_hat ω := add_nonneg hαg_nn hfH_nn
  have hcαg_nn : 0 ≤ Real.sqrt (∫ t, (μ[fun p ↦ pathL2Sq α_tilde p.2 | ℱ.progressive])
      (t, ω) ∂μT) + Real.sqrt (∫ t, (μ[fun p ↦ pathL2Sq hg p.2 | ℱ.progressive])
      (t, ω) ∂μT) := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hrhs_b := memLpTwoLe_cmul (inv_nonneg.mpr hγ.le) (memLpTwoLe_add
    (add_nonneg hαgH_nn (mul_nonneg hK_nn hfG_nn))
    (mul_nonneg (mul_nonneg hD_nn hη_nn)
      (add_nonneg hcαg_nn (mul_nonneg (Real.sqrt_nonneg T) hB_nn)))
    (memLpTwoLe_add hαgH_nn (mul_nonneg hK_nn hfG_nn)
      (memLpTwoLe_add hαg_nn hfH_nn
        (memLpTwoLe_add (pathL2Norm_nonneg _ _) (pathL2Norm_nonneg _ _) hα_b hg_b) hfH_b)
      (memLpTwoLe_cmul hK_nn hfG_b))
    (memLpTwoLe_cmul (mul_nonneg hD_nn hη_nn)
      (memLpTwoLe_add hcαg_nn (mul_nonneg (Real.sqrt_nonneg T) hB_nn)
        (memLpTwoLe_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hcα_b hcg_b)
        (memLpTwoLe_const_time hT hB_nn))))
  have hfu_m : AEStronglyMeasurable f_u μT :=
    (continuous_abs.measurable.comp ((Lp.stronglyMeasurable (u_hat : Lp ℝ 2 μ)).measurable.comp
      (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  have hmono := (memLpTwoLe_to_sqrt (by positivity) (memLpTwoLe_mono_ae hfu_m h_pt_full hrhs_b)).2
  rw [show Real.sqrt (∫ t, (f_u t) ^ 2 ∂μT) = pathL2Norm u_hat ω by
    dsimp only [f_u, μT]; rw [pathL2Norm_eq_sqrt, pathL2Sq_def]; simp only [sq_abs]] at hmono
  have h1 := (le_inv_mul_iff₀ hγ).mp hmono
  have hF_eq : Real.sqrt T * Real.sqrt (kernelConst T H) * pathL2Norm u_hat ω +
      K * (Real.sqrt T * Real.sqrt (kernelConst T G) * pathL2Norm u_hat ω) = B_const := by
    dsimp only [B_const, C_HG]; rw [aprioriForwardConst_def]; ring
  have hden_eq : (γ - Real.sqrt T * C_HG - D_HG * η * (T * C_HG)) =
      aprioriDenomConst T γ φ ϱ G h := by
    dsimp only [D_HG, η, C_HG]; rw [aprioriDenomConst_def]; ring_nf; rw [Real.sq_sqrt hT]; ring
  have hB_simp : Real.sqrt T * B_const = T * C_HG * pathL2Norm u_hat ω := by
    dsimp only [B_const]; rw [← mul_assoc, ← mul_assoc, Real.mul_self_sqrt hT]
  rw [hB_simp] at h1; rw [← hden_eq]
  have hden' : 0 < γ - Real.sqrt T * C_HG - D_HG * η * (T * C_HG) := hden_eq.symm ▸ h_den
  exact (le_inv_mul_iff₀ hden').mpr (by dsimp only [B_const] at hF_eq; linarith)

private theorem effectiveSignal_pathL2Sq_le {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] (hT : 0 ≤ T) (X₀ φ ϱ : ℝ) (α : ProgL2 ℱ P) :
    ∀ᵐ ω ∂P, pathL2Sq (effectiveSignal ℱ P X₀ φ ϱ α) ω ≤
      2 * pathL2Sq α ω + 2 * (T * (|X₀| * (|φ| * |T| + |ϱ|)) ^ 2) := by
  let B₀ : ℝ := |X₀| * (|φ| * |T| + |ϱ|)
  filter_upwards [ae_om_time (effectiveSignal_coeFn ℱ P X₀ φ ϱ α),
    ae_integrable_time_sq (effectiveSignal ℱ P X₀ φ ϱ α), ae_integrable_time_sq α]
    with ω hω_eq h1 h2
  rw [pathL2Sq_def]
  have hpt : ∀ᵐ t ∂(timeMeasure T),
      ((effectiveSignal ℱ P X₀ φ ϱ α : _ → ℝ) (t, ω)) ^ 2 ≤
        2 * ((α : _ → ℝ) (t, ω)) ^ 2 + 2 * B₀ ^ 2 := hω_eq.mono fun t ht ↦ by
    have ht' : (effectiveSignal ℱ P X₀ φ ϱ α : _ → ℝ) (t, ω) =
        (α : _ → ℝ) (t, ω) - X₀ * (φ * (T - t.1) + ϱ) := ht
    have hB : |X₀ * (φ * (T - t.1) + ϱ)| ≤ B₀ := by
      have hTt : |T - t.1| ≤ |T| := by
        rw [abs_of_nonneg (sub_nonneg.mpr t.2.2), abs_of_nonneg hT]; linarith [t.2.1]
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by
        rw [abs_mul]; exact add_le_add (mul_le_mul_of_nonneg_left hTt (abs_nonneg φ)) le_rfl))
        (abs_nonneg X₀)
    have hsq : (X₀ * (φ * (T - t.1) + ϱ)) ^ 2 ≤ B₀ ^ 2 :=
      sq_abs (X₀ * (φ * (T - t.1) + ϱ)) ▸ pow_le_pow_left₀ (abs_nonneg _) hB 2
    rw [ht']; nlinarith [sq_nonneg ((α : _ → ℝ) (t, ω) + X₀ * (φ * (T - t.1) + ϱ))]
  refine (integral_mono_ae h1 ((h2.const_mul 2).add (integrable_const (2 * B₀ ^ 2))) hpt).trans ?_
  dsimp only [Pi.add_apply]
  rw [integral_add (h2.const_mul 2) (integrable_const (2 * B₀ ^ 2)), integral_const_mul,
    integral_const, smul_eq_mul, timeMeasure_univ hT, ← pathL2Sq_def α ω]; linarith

private theorem compProgL2_pathL2Sq_le {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] (hT : 0 ≤ T) {h : ℝ → ℝ} (hh : HasLinearGrowth h) (g : ProgL2 ℱ P) :
    ∃ C_lin ≥ 0, ∀ᵐ ω ∂P, pathL2Sq (compProgL2 ℱ P hh g) ω ≤
      2 * C_lin ^ 2 * (T + pathL2Sq g ω) := by
  obtain ⟨C_lin, hC0, h_lin⟩ := ((hasLinearGrowth_iff h).mp hh).2
  refine ⟨C_lin, hC0, ?_⟩
  filter_upwards [ae_om_time (compProgL2_coeFn ℱ P hh g),
    ae_integrable_time_sq (compProgL2 ℱ P hh g), ae_integrable_time_sq g] with ω hω_eq h1 h2
  rw [pathL2Sq_def]
  have hpt : ∀ᵐ t ∂(timeMeasure T), ((compProgL2 ℱ P hh g : _ → ℝ) (t, ω)) ^ 2 ≤
      2 * C_lin ^ 2 * (1 + ((g : _ → ℝ) (t, ω)) ^ 2) := hω_eq.mono fun t ht ↦ by
    have ht' : (compProgL2 ℱ P hh g : _ → ℝ) (t, ω) = h ((g : _ → ℝ) (t, ω)) := ht
    have hsq : (h ((g : _ → ℝ) (t, ω))) ^ 2 ≤ C_lin ^ 2 * (1 + |(g : _ → ℝ) (t, ω)|) ^ 2 :=
      (sq_abs (h _)).symm ▸ (pow_le_pow_left₀ (abs_nonneg _) (h_lin _) 2).trans_eq (mul_pow _ _ _)
    have hsq2 : (1 + |(g : _ → ℝ) (t, ω)|) ^ 2 ≤ 2 * (1 + ((g : _ → ℝ) (t, ω)) ^ 2) := by
      rw [← sq_abs ((g : _ → ℝ) (t, ω))]; nlinarith [sq_nonneg (1 - |(g : _ → ℝ) (t, ω)|)]
    rw [ht']
    exact (hsq.trans (mul_le_mul_of_nonneg_left hsq2 (sq_nonneg C_lin))).trans_eq (by ring)
  refine (integral_mono_ae h1 (((integrable_const (1 : ℝ)).add h2).const_mul (2 * C_lin ^ 2))
    hpt).trans ?_
  dsimp only [Pi.add_apply]
  rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) h2,
    integral_const, smul_eq_mul, timeMeasure_univ hT, mul_one, ← pathL2Sq_def g ω]

private theorem ae_pathL2Sq_le_essSup_const_of_isFredholmSolution
    {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hT : 0 ≤ T) {X₀ γ φ ϱ : ℝ} {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    (hGd : IsAdmissibleDualKernel T G) {h : ℝ → ℝ} (hh : HasBoundedDeriv h)
    (α g u_hat : ProgL2 ℱ P)
    (h_slip : 2 * Real.sqrt T * aprioriForwardConst T φ ϱ G h < γ)
    (h_den : 0 < aprioriDenomConst T γ φ ϱ G h)
    (hu : IsFredholmSolution ℱ P X₀ γ φ ϱ hG hh α g u_hat)
    (hα : MemProgLinftyL2 α) (hg : MemProgLinftyL2 g) :
    let α_tilde := effectiveSignal ℱ P X₀ φ ϱ α
    let hg_p := compProgL2 ℱ P hh.hasLinearGrowth g
    let B_α := Real.sqrt (essSupPathL2Sq α_tilde)
    let B_g := Real.sqrt (essSupPathL2Sq hg_p)
    let η := (γ - 2 * Real.sqrt T * aprioriForwardConst T φ ϱ G h)⁻¹
    ∀ᵐ ω ∂P, pathL2Sq u_hat ω ≤ ((aprioriDenomConst T γ φ ϱ G h)⁻¹ *
      ((1 + aprioriDualConst T φ ϱ G h * η * Real.sqrt T) * (B_α + B_g))) ^ 2 := by
  intro α_tilde hg_p B_α B_g η
  have hm_α : MemProgLinftyL2 α_tilde := by
    obtain ⟨Cα, hCα⟩ := (memProgLinftyL2_iff_exists_bound α).mp hα
    refine (memProgLinftyL2_iff_exists_bound α_tilde).mpr
      ⟨2 * Cα + 2 * (T * (|X₀| * (|φ| * |T| + |ϱ|)) ^ 2), ?_⟩
    filter_upwards [hCα, effectiveSignal_pathL2Sq_le hT X₀ φ ϱ α] with ω hωα hω; linarith
  have hm_g : MemProgLinftyL2 hg_p := by
    obtain ⟨Cg, hCg⟩ := (memProgLinftyL2_iff_exists_bound g).mp hg
    obtain ⟨C_lin, _, h_lin⟩ := compProgL2_pathL2Sq_le hT hh.hasLinearGrowth g
    refine (memProgLinftyL2_iff_exists_bound hg_p).mpr ⟨2 * C_lin ^ 2 * (T + Cg), ?_⟩
    filter_upwards [hCg, h_lin] with ω hωg hω
    exact hω.trans (mul_le_mul_of_nonneg_left (add_le_add_right hωg T) (by positivity))
  let μT := timeMeasure T; let μ := ambMeasure T P
  have hce_bound : ∀ {w : ProgL2 ℱ P}, MemProgLinftyL2 w →
      ∀ᵐ p ∂μ, ((μ[fun q ↦ pathL2Sq w q.2 | ℱ.progressive]) p) ≤ essSupPathL2Sq w := by
    intro w hw
    have hle_p : (fun q : Set.Icc (0 : ℝ) T × Ω ↦ pathL2Sq w q.2) ≤ᵐ[μ]
        fun _ ↦ essSupPathL2Sq w := by
      change (fun q ↦ pathL2Sq w q.2) ≤ᵐ[ambMeasure T P] _; rw [ambMeasure_def]
      exact (Measure.quasiMeasurePreserving_snd (μ := μT) (ν := P)).tendsto_ae
        (ae_pathL2Sq_le_essSupPathL2Sq hw)
    have hint_w : Integrable (fun q : Set.Icc (0 : ℝ) T × Ω ↦ pathL2Sq w q.2) μ := by
      change Integrable _ (ambMeasure T P); rw [ambMeasure_def]
      exact (integrable_pathL2Sq w).comp_snd μT
    exact (condExp_mono (m := ℱ.progressive) hint_w (integrable_const _) hle_p).trans_eq
      (EventuallyEq.of_eq (condExp_of_stronglyMeasurable (progressive_le_prod ℱ)
        stronglyMeasurable_const (integrable_const _)))
  have hceα_int : Integrable (μ[fun p ↦ pathL2Sq α_tilde p.2 | ℱ.progressive])
      (μT.prod P) := by rw [← ambMeasure_def]; exact integrable_condExp
  have hceg_int : Integrable (μ[fun p ↦ pathL2Sq hg_p p.2 | ℱ.progressive])
      (μT.prod P) := by rw [← ambMeasure_def]; exact integrable_condExp
  filter_upwards [ae_pathL2Norm_le_of_isFredholmSolution hT hG hGd hh α g u_hat h_slip h_den hu,
    ae_pathL2Sq_le_essSupPathL2Sq hm_α, ae_pathL2Sq_le_essSupPathL2Sq hm_g,
    ae_om_time (hce_bound hm_α), ae_om_time (hce_bound hm_g),
    hceα_int.prod_left_ae, hceg_int.prod_left_ae] with ω hω hωα hωg hωcα hωcg hcα_t hcg_t
  have hnorm_α : pathL2Norm α_tilde ω ≤ B_α :=
    (pathL2Norm_eq_sqrt _ _).symm ▸ Real.sqrt_le_sqrt hωα
  have hnorm_g : pathL2Norm hg_p ω ≤ B_g :=
    (pathL2Norm_eq_sqrt _ _).symm ▸ Real.sqrt_le_sqrt hωg
  have hint_cα : Real.sqrt (∫ t, (μ[fun p ↦ pathL2Sq α_tilde p.2 | ℱ.progressive])
      (t, ω) ∂μT) ≤ Real.sqrt T * B_α :=
    (Real.sqrt_le_sqrt ((integral_mono_ae hcα_t (integrable_const _) hωcα).trans_eq
      (by rw [integral_const, smul_eq_mul, timeMeasure_univ hT]))).trans_eq (Real.sqrt_mul hT _)
  have hint_cg : Real.sqrt (∫ t, (μ[fun p ↦ pathL2Sq hg_p p.2 | ℱ.progressive])
      (t, ω) ∂μT) ≤ Real.sqrt T * B_g :=
    (Real.sqrt_le_sqrt ((integral_mono_ae hcg_t (integrable_const _) hωcg).trans_eq
      (by rw [integral_const, smul_eq_mul, timeMeasure_univ hT]))).trans_eq (Real.sqrt_mul hT _)
  have h2 := mul_le_mul_of_nonneg_left (add_le_add hint_cα hint_cg)
    (mul_nonneg (aprioriDualConst_nonneg T φ ϱ G hh) (inv_nonneg.mpr (sub_pos.mpr h_slip).le))
  dsimp only [μ, μT] at h2
  have hsum : pathL2Norm α_tilde ω + pathL2Norm hg_p ω +
      aprioriDualConst T φ ϱ G h * η *
        (Real.sqrt (∫ t, ((ambMeasure T P)[fun p ↦ pathL2Sq α_tilde p.2 | ℱ.progressive])
          (t, ω) ∂(timeMeasure T)) +
        Real.sqrt (∫ t, ((ambMeasure T P)[fun p ↦ pathL2Sq hg_p p.2 | ℱ.progressive])
          (t, ω) ∂(timeMeasure T))) ≤
      (1 + aprioriDualConst T φ ϱ G h * η * Real.sqrt T) * (B_α + B_g) := by
    dsimp only [η]; nlinarith [h2, hnorm_α, hnorm_g]
  have hle_n := hω.trans (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr h_den.le))
  rw [← sq_pathL2Norm u_hat ω]
  exact pow_le_pow_left₀ (pathL2Norm_nonneg _ _) (hle_n.trans_eq (by ring)) 2

/-- Quantitative upper bound on `(essSup (fun ω ↦ ENNReal.ofReal (pathL2Sq u_hat ω)) P).toReal`
whenever `α` and `g` lie in `ℒ^∞(Ω, L²([0, T]))` (`\label{cor_Linfinity}`). -/
theorem toReal_essSup_pathL2Sq_le_of_isFredholmSolution
    {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hT : 0 ≤ T) {X₀ γ φ ϱ : ℝ} {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    (hGd : IsAdmissibleDualKernel T G) {h : ℝ → ℝ} (hh : HasBoundedDeriv h)
    (α g u_hat : ProgL2 ℱ P)
    (h_slip : 2 * Real.sqrt T * aprioriForwardConst T φ ϱ G h < γ)
    (h_den : 0 < aprioriDenomConst T γ φ ϱ G h)
    (hu : IsFredholmSolution ℱ P X₀ γ φ ϱ hG hh α g u_hat)
    (hα : MemProgLinftyL2 α) (hg : MemProgLinftyL2 g) :
    let α_tilde := effectiveSignal ℱ P X₀ φ ϱ α
    let hg_p := compProgL2 ℱ P hh.hasLinearGrowth g
    let B_α := Real.sqrt (essSupPathL2Sq α_tilde)
    let B_g := Real.sqrt (essSupPathL2Sq hg_p)
    let η := (γ - 2 * Real.sqrt T * aprioriForwardConst T φ ϱ G h)⁻¹
    (essSup (fun ω ↦ ENNReal.ofReal (pathL2Sq u_hat ω)) P).toReal ≤
      ((aprioriDenomConst T γ φ ϱ G h)⁻¹ *
        ((1 + aprioriDualConst T φ ϱ G h * η * Real.sqrt T) * (B_α + B_g))) ^ 2 := by
  have hb := essSup_le_of_ae_le _
    ((ae_pathL2Sq_le_essSup_const_of_isFredholmSolution hT hG hGd hh α g u_hat h_slip h_den
      hu hα hg).mono fun _ hω ↦ ENNReal.ofReal_le_ofReal hω)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
    (ENNReal.toReal_ofReal (sq_nonneg _))

/-- `ℒ^∞(Ω, L²([0, T]))` regularity of any Fredholm solution when `α, g ∈ ℒ^∞(Ω, L²([0, T]))`
(`\label{cor_Linfinity}`). -/
theorem memProgLinftyL2_of_isFredholmSolution
    {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hT : 0 ≤ T) {X₀ γ φ ϱ : ℝ} {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    (hGd : IsAdmissibleDualKernel T G) {h : ℝ → ℝ} (hh : HasBoundedDeriv h)
    (α g u_hat : ProgL2 ℱ P)
    (h_slip : 2 * Real.sqrt T * aprioriForwardConst T φ ϱ G h < γ)
    (h_den : 0 < aprioriDenomConst T γ φ ϱ G h)
    (hu : IsFredholmSolution ℱ P X₀ γ φ ϱ hG hh α g u_hat)
    (hα : MemProgLinftyL2 α) (hg : MemProgLinftyL2 g) : MemProgLinftyL2 u_hat :=
  (memProgLinftyL2_iff_exists_bound u_hat).mpr
    ⟨_, ae_pathL2Sq_le_essSup_const_of_isFredholmSolution hT hG hGd hh α g u_hat h_slip h_den hu
      hα hg⟩

/-- Uniform large-`γ` `ℒ^∞(Ω, L²([0, T]))` bound on all solutions of the nonlinear stochastic
Fredholm equation (`\label{cor_Linfinity}`,
`\label{T:existence_uniqueness_beyond_monotonicity}`). -/
theorem exists_uniform_essSup_bound_of_large_gamma
    {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hT : 0 ≤ T) (X₀ φ ϱ : ℝ) {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    (hGd : IsAdmissibleDualKernel T G) {h : ℝ → ℝ} (hh : HasBoundedDeriv h)
    (α g : ProgL2 ℱ P) (hα : MemProgLinftyL2 α) (hg : MemProgLinftyL2 g) :
    ∃ γ₀ > 0, ∃ M ≥ 0, ∀ γ > γ₀, ∀ u_hat : ProgL2 ℱ P,
      2 * Real.sqrt T * aprioriForwardConst T φ ϱ G h < γ ∧
      0 < aprioriDenomConst T γ φ ϱ G h ∧
      (IsFredholmSolution ℱ P X₀ γ φ ϱ hG hh α g u_hat →
        MemProgLinftyL2 u_hat ∧
          (essSup (fun ω ↦ ENNReal.ofReal (pathL2Sq u_hat ω)) P).toReal ≤ M) := by
  let C_HG := aprioriForwardConst T φ ϱ G h; let D_HG := aprioriDualConst T φ ϱ G h
  have hC_nn := aprioriForwardConst_nonneg T φ ϱ G hh
  have hD_nn := aprioriDualConst_nonneg T φ ϱ G hh
  let γ₀ : ℝ := 2 * Real.sqrt T * C_HG + T * D_HG * C_HG + 1
  let B_α := Real.sqrt (essSupPathL2Sq (effectiveSignal ℱ P X₀ φ ϱ α))
  let B_g := Real.sqrt (essSupPathL2Sq (compProgL2 ℱ P hh.hasLinearGrowth g))
  let M : ℝ := ((1 + D_HG * Real.sqrt T) * (B_α + B_g)) ^ 2
  refine ⟨γ₀, by positivity, M, sq_nonneg _, fun γ hγ u_hat ↦ ?_⟩
  have h1 : 1 ≤ γ - 2 * Real.sqrt T * C_HG := by
    dsimp only [γ₀] at hγ; linarith [mul_nonneg hT (mul_nonneg hD_nn hC_nn)]
  have hslip : 2 * Real.sqrt T * C_HG < γ := by linarith
  have hinv_le : (γ - 2 * Real.sqrt T * C_HG)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have hden_ge : 1 ≤ aprioriDenomConst T γ φ ϱ G h := by
    rw [aprioriDenomConst_def]
    have hprod : Real.sqrt T *
        (C_HG + Real.sqrt T * D_HG * (γ - 2 * Real.sqrt T * C_HG)⁻¹ * C_HG) ≤
        Real.sqrt T * C_HG + T * D_HG * C_HG := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinv_le (mul_nonneg (Real.sqrt_nonneg T) hD_nn)) hC_nn
      dsimp only [D_HG, C_HG]
      refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hm) (Real.sqrt_nonneg T)).trans_eq ?_
      calc Real.sqrt T * (aprioriForwardConst T φ ϱ G h +
            Real.sqrt T * aprioriDualConst T φ ϱ G h * 1 * aprioriForwardConst T φ ϱ G h)
          = Real.sqrt T * aprioriForwardConst T φ ϱ G h +
            (Real.sqrt T * Real.sqrt T) * aprioriDualConst T φ ϱ G h *
              aprioriForwardConst T φ ϱ G h := by ring
        _ = Real.sqrt T * aprioriForwardConst T φ ϱ G h +
            T * aprioriDualConst T φ ϱ G h * aprioriForwardConst T φ ϱ G h := by
          rw [Real.mul_self_sqrt hT]
    dsimp only [γ₀] at hγ
    linarith [mul_nonneg (Real.sqrt_nonneg T) hC_nn]
  have hden_pos : 0 < aprioriDenomConst T γ φ ϱ G h := lt_of_lt_of_le zero_lt_one hden_ge
  refine ⟨hslip, hden_pos, fun hu ↦
    ⟨memProgLinftyL2_of_isFredholmSolution hT hG hGd hh α g u_hat hslip hden_pos hu hα hg, ?_⟩⟩
  refine (toReal_essSup_pathL2Sq_le_of_isFredholmSolution hT hG hGd hh α g u_hat hslip hden_pos
    hu hα hg).trans ?_
  have hCtot_le : (aprioriDenomConst T γ φ ϱ G h)⁻¹ *
      ((1 + D_HG * (γ - 2 * Real.sqrt T * C_HG)⁻¹ * Real.sqrt T) * (B_α + B_g)) ≤
      (1 + D_HG * Real.sqrt T) * (B_α + B_g) := by
    have hη_le := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hinv_le hD_nn) (Real.sqrt_nonneg T)
    rw [mul_one] at hη_le
    have h_inner : (1 + D_HG * (γ - 2 * Real.sqrt T * C_HG)⁻¹ * Real.sqrt T) * (B_α + B_g) ≤
        (1 + D_HG * Real.sqrt T) * (B_α + B_g) :=
      mul_le_mul_of_nonneg_right (add_le_add le_rfl hη_le)
        (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    exact (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hden_ge)).trans h_inner
  exact pow_le_pow_left₀ (by positivity) hCtot_le 2

/-- `ℒ⁴(Ω, L²([0, T]))` regularity of any Fredholm solution when `α, g ∈ ℒ⁴(Ω, L²([0, T]))`
(`Nonlinear_Impact_paper.tex`, lines 541–547). -/
theorem memProgL4L2_of_isFredholmSolution
    {ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hT : 0 ≤ T) {X₀ γ φ ϱ : ℝ} {G : ℝ → ℝ → ℝ} (hG : IsAdmissibleKernel T G)
    (hGd : IsAdmissibleDualKernel T G) {h : ℝ → ℝ} (hh : HasBoundedDeriv h)
    (α g u_hat : ProgL2 ℱ P)
    (h_slip : 2 * Real.sqrt T * aprioriForwardConst T φ ϱ G h < γ)
    (h_den : 0 < aprioriDenomConst T γ φ ϱ G h)
    (hu : IsFredholmSolution ℱ P X₀ γ φ ϱ hG hh α g u_hat)
    (hα : MemProgL4L2 α) (hg : MemProgL4L2 g) : MemProgL4L2 u_hat := by
  let α_tilde := effectiveSignal ℱ P X₀ φ ϱ α
  let hg_p := compProgL2 ℱ P hh.hasLinearGrowth g
  let μT := timeMeasure T; let μ := ambMeasure T P
  have hm4_of : ∀ {w : ProgL2 ℱ P}, Integrable (fun ω ↦ (pathL2Sq w ω) ^ 2) P →
      Integrable (fun ω ↦ (∫ t : Set.Icc (0 : ℝ) T,
        (μ[fun p ↦ pathL2Sq w p.2 | ℱ.progressive]) (t, ω) ∂μT) ^ 2) P := by
    intro w hw
    let Z : Set.Icc (0 : ℝ) T × Ω → ℝ := fun p ↦ pathL2Sq w p.2
    have hZ_lp2 : MemLp Z 2 μ := by
      have hm_Z : AEStronglyMeasurable Z (μT.prod P) :=
        ((integrable_pathL2Sq w).comp_snd μT).aestronglyMeasurable
      have hm_Z' : AEStronglyMeasurable Z μ :=
        (congrArg (fun ν ↦ AEStronglyMeasurable Z ν) (ambMeasure_def T P)).mpr hm_Z
      rw [memLp_two_iff_integrable_sq hm_Z']; change Integrable _ (ambMeasure T P)
      rw [ambMeasure_def]; exact hw.comp_snd μT
    have hce_lp2 : MemLp (μ[Z | ℱ.progressive]) 2 μ := hZ_lp2.condExp one_le_two
    have hce_sq : Integrable (fun p ↦ ((μ[Z | ℱ.progressive]) p) ^ 2) (μT.prod P) := by
      rw [← ambMeasure_def]; exact hce_lp2.integrable_sq
    have hI_sm : StronglyMeasurable (fun ω ↦ ∫ t : Set.Icc (0 : ℝ) T,
        (μ[Z | ℱ.progressive]) (t, ω) ∂μT) :=
      (stronglyMeasurable_condExp.mono (progressive_le_prod ℱ)).integral_prod_left'
    have hpt : ∀ᵐ ω ∂P, ‖(∫ t, (μ[Z | ℱ.progressive]) (t, ω) ∂μT) ^ 2‖ ≤
        T * ∫ t, ((μ[Z | ℱ.progressive]) (t, ω)) ^ 2 ∂μT := by
      filter_upwards [hce_sq.prod_left_ae] with ω hω
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hcs := (sq_integral_mul_le_two (ν := μT) (f := fun _ ↦ (1 : ℝ))
        (g := fun t ↦ (μ[Z | ℱ.progressive]) (t, ω)) aestronglyMeasurable_const
        ((stronglyMeasurable_condExp.measurable.mono (progressive_le_prod ℱ) le_rfl).comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable (integrable_const _) hω).2
      dsimp only [μT] at hcs ⊢
      simpa only [one_mul, one_pow, integral_const, smul_eq_mul, timeMeasure_univ hT, mul_one] using
        hcs
    exact (hce_sq.integral_prod_right.const_mul T).mono' (hI_sm.pow 2).aestronglyMeasurable hpt
  have hm4_α : Integrable (fun ω ↦ (pathL2Sq α_tilde ω) ^ 2) P := by
    let C₀ := 2 * (T * (|X₀| * (|φ| * |T| + |ϱ|)) ^ 2)
    have hdom : Integrable (fun ω ↦ 8 * (pathL2Sq α ω) ^ 2 + 2 * C₀ ^ 2) P :=
      (((memProgL4L2_iff α).mp hα).const_mul 8).add (integrable_const _)
    exact hdom.mono' ((integrable_pathL2Sq α_tilde).aestronglyMeasurable.pow 2)
      ((effectiveSignal_pathL2Sq_le hT X₀ φ ϱ α).mono fun ω hω ↦ by
        change ‖(pathL2Sq α_tilde ω) ^ 2‖ ≤ _; rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 : (pathL2Sq α_tilde ω) ^ 2 ≤ (2 * pathL2Sq α ω + C₀) ^ 2 :=
          pow_le_pow_left₀ (pathL2Sq_nonneg _ _) hω 2
        nlinarith [sq_nonneg (2 * pathL2Sq α ω - C₀)])
  have hm4_g : Integrable (fun ω ↦ (pathL2Sq hg_p ω) ^ 2) P := by
    obtain ⟨C_lin, _, h_lin⟩ := compProgL2_pathL2Sq_le hT hh.hasLinearGrowth g
    have hdom : Integrable (fun ω ↦ 8 * C_lin ^ 4 * (T ^ 2 + (pathL2Sq g ω) ^ 2)) P :=
      ((integrable_const _).add ((memProgL4L2_iff g).mp hg)).const_mul _
    exact hdom.mono' ((integrable_pathL2Sq hg_p).aestronglyMeasurable.pow 2)
      (h_lin.mono fun ω hω ↦ by
        change ‖(pathL2Sq hg_p ω) ^ 2‖ ≤ _; rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 : (pathL2Sq hg_p ω) ^ 2 ≤ (2 * C_lin ^ 2 * (T + pathL2Sq g ω)) ^ 2 :=
          pow_le_pow_left₀ (pathL2Sq_nonneg _ _) hω 2
        nlinarith [sq_nonneg (T - pathL2Sq g ω), sq_nonneg (C_lin ^ 2)])
  let c₁ := (aprioriDenomConst T γ φ ϱ G h)⁻¹
  let c₂ := aprioriDualConst T φ ϱ G h * (γ - 2 * Real.sqrt T * aprioriForwardConst T φ ϱ G h)⁻¹
  have h_dom_int : Integrable (fun ω ↦ (4 * c₁ ^ 2) ^ 2 * 4 *
      ((pathL2Sq α_tilde ω) ^ 2 + (pathL2Sq hg_p ω) ^ 2 + c₂ ^ 4 *
        ((∫ t, (μ[fun p ↦ pathL2Sq α_tilde p.2 | ℱ.progressive]) (t, ω) ∂μT) ^ 2 +
          (∫ t, (μ[fun p ↦ pathL2Sq hg_p p.2 | ℱ.progressive]) (t, ω) ∂μT) ^ 2))) P :=
    ((((hm4_α.add hm4_g).add (((hm4_of hm4_α).add (hm4_of hm4_g)).const_mul (c₂ ^ 4)))).const_mul _)
  rw [memProgL4L2_iff]
  refine h_dom_int.mono' ((integrable_pathL2Sq u_hat).aestronglyMeasurable.pow 2) ?_
  filter_upwards [ae_pathL2Norm_le_of_isFredholmSolution hT hG hGd hh α g u_hat h_slip h_den hu,
    ae_om_time (condExp_nonneg (Eventually.of_forall fun _ ↦ pathL2Sq_nonneg α_tilde _)),
    ae_om_time (condExp_nonneg (Eventually.of_forall fun _ ↦ pathL2Sq_nonneg hg_p _))]
    with ω hω hα0 hg0
  change ‖(pathL2Sq u_hat ω) ^ 2‖ ≤ _; rw [Real.norm_of_nonneg (sq_nonneg _)]
  set A := pathL2Norm α_tilde ω; set B := pathL2Norm hg_p ω
  set Iα := ∫ t, (μ[fun p ↦ pathL2Sq α_tilde p.2 | ℱ.progressive]) (t, ω) ∂μT
  set Ig := ∫ t, (μ[fun p ↦ pathL2Sq hg_p p.2 | ℱ.progressive]) (t, ω) ∂μT
  have h_sum_sq : (A + B + c₂ * (Real.sqrt Iα + Real.sqrt Ig)) ^ 2 ≤
      4 * (A ^ 2 + B ^ 2 + c₂ ^ 2 * (Iα + Ig)) := by
    have h1 := add_sq_le (a := A + B) (b := c₂ * (Real.sqrt Iα + Real.sqrt Ig))
    have h2 := add_sq_le (a := A) (b := B)
    have h3 := add_sq_le (a := Real.sqrt Iα) (b := Real.sqrt Ig)
    rw [Real.sq_sqrt (integral_nonneg_of_ae hα0), Real.sq_sqrt (integral_nonneg_of_ae hg0)] at h3
    nlinarith [sq_nonneg c₂]
  have h_sq_u : pathL2Sq u_hat ω ≤
      (4 * c₁ ^ 2) * (pathL2Sq α_tilde ω + pathL2Sq hg_p ω + c₂ ^ 2 * (Iα + Ig)) := by
    rw [← sq_pathL2Norm u_hat ω]
    refine (pow_le_pow_left₀ (pathL2Norm_nonneg _ _) hω 2).trans ?_
    rw [mul_pow]; refine (mul_le_mul_of_nonneg_left h_sum_sq (sq_nonneg c₁)).trans_eq ?_
    rw [sq_pathL2Norm, sq_pathL2Norm]; ring
  have h_4 : (pathL2Sq u_hat ω) ^ 2 ≤ (4 * c₁ ^ 2) ^ 2 *
      (2 * ((pathL2Sq α_tilde ω + pathL2Sq hg_p ω) ^ 2 + (c₂ ^ 2 * (Iα + Ig)) ^ 2)) := by
    refine (pow_le_pow_left₀ (pathL2Sq_nonneg _ _) h_sq_u 2).trans ?_
    rw [mul_pow]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    nlinarith [sq_nonneg (pathL2Sq α_tilde ω + pathL2Sq hg_p ω - c₂ ^ 2 * (Iα + Ig))]
  have h_4' : 2 * ((pathL2Sq α_tilde ω + pathL2Sq hg_p ω) ^ 2 + (c₂ ^ 2 * (Iα + Ig)) ^ 2) ≤
      4 * ((pathL2Sq α_tilde ω) ^ 2 + (pathL2Sq hg_p ω) ^ 2 + c₂ ^ 4 * (Iα ^ 2 + Ig ^ 2)) := by
    nlinarith [sq_nonneg (pathL2Sq α_tilde ω - pathL2Sq hg_p ω), sq_nonneg (Iα - Ig),
      show (c₂ ^ 2) ^ 2 = c₂ ^ 4 by ring]
  refine h_4.trans ((mul_le_mul_of_nonneg_left h_4' (sq_nonneg _)).trans_eq ?_); ring

end PublicApriori
end Papers.arxiv_2503_04323
