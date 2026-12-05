module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bank, Gemma Sedrakjan, "How much
   should we care about what others know? Jump signals in optimal investment under relative
   performance concerns", arXiv:2503.16039, https://arxiv.org/abs/2503.16039. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_16039.MeanFieldBestResponseMeas

import PaperLib.Probability.StochasticCalculus.StochasticExponential
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Representative Mean-Field Best Response

Section 3.2 (`Theorem 3.10`, `main.tex` L1021–1035) of
arXiv:2503.16039v4 (Bank & Sedrakjan):

* Automatic `L¹(𝕋)` initial-utility integrability under `HasFiniteMeasureSupport 𝕋`
  (`integrable_relUtilityReal_x0_of_hasFiniteMeasureSupport`) and uniform moment majorization in the
  infinite-support regime (`mfInfiniteSupport_uniform_norm_bound`).
* Product `(𝕋.prod P)`-integrability and Fubini slicing of representative terminal relative utility
  (`mfRelUtility_integrable_and_integral_eq`).
* Representative best-response optimality theorem `mfBestResponse_isOptimal`
  (`Theorem 3.10`, with the explicit `L¹(𝕋)` initial-utility
  integrability hypothesis in the infinite-support regime) and unconditional finite-support
  specialization `mfBestResponse_isOptimal_of_hasFiniteMeasureSupport`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_16039

/-! ### 3. Representative Best-Response Optimality (`Theorem 3.10`) -/

section RepresentativeOptimality

/-- Under `HasFiniteMeasureSupport 𝕋`, every `AEStronglyMeasurable` real-valued function on `T`
is `𝕋`-integrable. -/
theorem integrable_of_hasFiniteMeasureSupport {T : Type*} [MeasurableSpace T] {𝕋 : Measure T}
    [IsFiniteMeasure 𝕋] (hfin : HasFiniteMeasureSupport 𝕋) {f : T → ℝ}
    (hf : AEStronglyMeasurable f 𝕋) : Integrable f 𝕋 := by
  obtain ⟨S, hS⟩ := hasFiniteMeasureSupport_iff.mp hfin
  refine Integrable.of_bound hf (∑ s ∈ S, |f s|) ?_
  filter_upwards [ae_iff.mpr hS] with t ht
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun s ↦ |f s|) (fun _ _ ↦ abs_nonneg _) ht

/-- Initial CRRA relative utility `t ↦ u_t(x₀^t, \bar{x}_0)` is automatically `𝕋`-integrable
whenever `HasFiniteMeasureSupport 𝕋` holds. -/
theorem integrable_relUtilityReal_x0_of_hasFiniteMeasureSupport {T E : Type*} [MeasurableSpace T]
    [MeasurableSpace E] {𝕋 : Measure T} [IsFiniteMeasure 𝕋] (hfin : HasFiniteMeasureSupport 𝕋)
    {τ : T → InvestorType E} (hτ : IsMeasurableTypeParam τ) :
    Integrable (fun t ↦ relUtilityReal (τ t).α (τ t).θ (τ t).x₀ (mfMeanX0 𝕋 τ)) 𝕋 := by
  refine integrable_of_hasFiniteMeasureSupport hfin ?_
  simp only [relUtilityReal_apply]
  exact ((((hτ.measurable_x₀.mul (measurable_const.pow hτ.measurable_θ.neg)).pow
    (measurable_const.sub hτ.measurable_α)).div
    (measurable_const.sub hτ.measurable_α))).aestronglyMeasurable

private lemma mfTypeObjective_norm_integral_le {T Ω Ec Ei : Type*} [MeasurableSpace T]
    [mΩ : MeasurableSpace Ω] [MeasurableSpace Ec] [StandardBorelSpace Ec] [Nonempty Ec]
    [MeasurableSpace Ei] [StandardBorelSpace Ei] [Nonempty Ei]
    {𝕋 : Measure T} [IsProbabilityMeasure 𝕋] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Bool → ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × (Ec × Ei))}
    {lam : ℝ≥0} (hlam : 0 < lam) {νc : Measure Ec} [IsProbabilityMeasure νc]
    {νi : Measure Ei} [IsProbabilityMeasure νi]
    (hDrv : HasMeanFieldDrivers P ℱ B N (lam • νc.prod νi))
    {τ : T → InvestorType (Ec × Ei)} {hη : Measurable (Function.uncurry (fun t ↦ (τ t).η))}
    {hζ : Measurable (Function.uncurry (fun t ↦ (τ t).ζ))}
    (hadm : IsAdmissibleMFTypeDist 𝕋 (lam • νc.prod νi) τ hη hζ) {M c₀ : ℝ} (hc₀ : 0 < c₀)
    {t : T} (ht : IsGoodMFType (lam • νc.prod νi) τ hη hζ M c₀ t) {aFin bFin : T → ℝ}
    {aInf bInf : ℝ} (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1) {π : T → ℝ → ℝ}
    (hπ : IsSignalDrivenMFStrategy (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) π)
    {T_hor : ℝ≥0} {φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ}
    (hφ_adm : IsAdmissibleTypeStrategy ℱ T_hor
      (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t) φ_hat)
    {K : ℝ} (hK : 0 ≤ K)
    (hdrift_le : ∀ ψ : ℝ → ℝ, (∀ z ∈ insert 0 (Set.range (τ t).ζ),
        ψ z ∈ mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf t z) →
      mfVerifyDrift0 𝕋 (lam • νc.prod νi) νi τ hη hζ
          (mfBarPhi 𝕋 (lam • νc.prod νi) τ hη hζ aFin bFin aInf bInf) π t (ψ 0) +
        ∫ e, (mfVerifyKernel 𝕋 νi τ π t ((τ t).ζ e) (ψ ((τ t).ζ e)) e - 1)
          ∂(lam • νc.prod νi) ≤ K) :
    let ν := lam • νc.prod νi
    let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
    ∫ ω, ‖relUtilityReal (τ t).α (τ t).θ
      (multiAgentWealth (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal false)
        (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal true)
        N (τ t) φ_hat T_hor ω)
      (mfGeometricMeanWealth 𝕋 νi τ (B true) N π T_hor ω)‖ ∂P ≤
      |mfValueFn 𝕋 ν νi τ hη hζ barPhi π t (τ t).x₀ (mfMeanX0 𝕋 τ) T_hor| *
        Real.exp (K * (T_hor : ℝ)) := by
  let ν : Measure (Ec × Ei) := lam • νc.prod νi
  let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
  let V₀ := mfValueFn 𝕋 ν νi τ hη hζ barPhi π t (τ t).x₀ (mfMeanX0 𝕋 τ) T_hor
  have hae := mfRelUtility_ae_eq_expLevy hlam hDrv hadm hc₀ ht haFin hbFin haInf hbInf hπ hφ_adm
  have hup := mfTypeObjective_integrable_and_le_valueFn hlam hDrv hadm hc₀ ht
    haFin hbFin haInf hbInf hπ hφ_adm
  have hexp_ge1 : 1 ≤ Real.exp (K * (T_hor : ℝ)) :=
    Real.one_le_exp (mul_nonneg hK (NNReal.coe_nonneg T_hor))
  rcases lt_or_gt_of_ne (τ t).α_ne_one with hlt | hgt
  · have hV0_nn : 0 ≤ V₀ := by
      dsimp only [V₀]; rw [mfValueFn_apply, relUtilityReal_apply]
      exact mul_nonneg (div_nonneg (Real.rpow_nonneg (mul_pos (τ t).x₀_pos
        (Real.rpow_pos_of_pos (mfMeanX0_pos 𝕋 τ) _)).le _) (sub_pos.mpr hlt).le)
        (Real.exp_pos _).le
    have hnn_ae : ∀ᵐ ω ∂P, 0 ≤ relUtilityReal (τ t).α (τ t).θ
        (multiAgentWealth (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal false)
          (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal true)
          N (τ t) φ_hat T_hor ω)
        (mfGeometricMeanWealth 𝕋 νi τ (B true) N π T_hor ω) :=
      hae.mono fun ω hω ↦ by
        dsimp only at hω; rw [hω]
        exact mul_nonneg (mul_nonneg (mul_nonneg hV0_nn (Real.exp_pos _).le)
          (Finset.prod_nonneg fun k _ ↦
            ((hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal k).stochasticExp_pos
              _ _ _).le)) (Real.exp_pos _).le
    calc ∫ ω, ‖relUtilityReal (τ t).α (τ t).θ
            (multiAgentWealth
              (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal false)
              (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal true)
              N (τ t) φ_hat T_hor ω)
            (mfGeometricMeanWealth 𝕋 νi τ (B true) N π T_hor ω)‖ ∂P
        = ∫ ω, relUtilityReal (τ t).α (τ t).θ
            (multiAgentWealth
              (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal false)
              (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal true)
              N (τ t) φ_hat T_hor ω)
            (mfGeometricMeanWealth 𝕋 νi τ (B true) N π T_hor ω) ∂P :=
          integral_congr_ae (hnn_ae.mono fun _ h ↦ Real.norm_of_nonneg h)
      _ ≤ V₀ := hup.2
      _ = |V₀| * 1 := by rw [abs_of_nonneg hV0_nn, mul_one]
      _ ≤ |V₀| * Real.exp (K * (T_hor : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_ge1 (abs_nonneg _)
  · have hV0_np : V₀ ≤ 0 := by
      dsimp only [V₀]; rw [mfValueFn_apply, relUtilityReal_apply]
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos
        (Real.rpow_nonneg (mul_pos (τ t).x₀_pos (Real.rpow_pos_of_pos
          (mfMeanX0_pos 𝕋 τ) _)).le _) (sub_neg.mpr hgt).le) (Real.exp_pos _).le
    have ht' := (isGoodMFType_iff ν τ hη hζ M c₀ t).mp ht
    have hfin := ht'.2.2.2.1
    have hπ_m := ((isSignalDrivenMFStrategy_iff barPhi π).mp hπ).1
    let S := (Set.Finite.insert 0 hfin).toFinset
    have h0S : (0 : ℝ) ∈ S := (Set.Finite.mem_toFinset _).mpr (Set.mem_insert 0 _)
    have hζS (e : Ec × Ei) : (τ t).ζ e ∈ S := (Set.Finite.mem_toFinset _).mpr (Or.inr ⟨e, rfl⟩)
    obtain ⟨_, c_lo, f_maj, M_maj, l, u, _, _, _, hc_lo, _, hf_m, hf1, hf_int, hM_m, hM_ge1,
      hM_int, hlu, hbar, _, _, _, hG_props⟩ :=
      mfVerifyKernel_bounds hlam hadm hc₀ ht haFin hbFin haInf hbInf hπ
    obtain ⟨hφ_meas, hφ_mem, hφ0_all⟩ := (isAdmissibleTypeStrategy_iff ℱ T_hor (barPhi t) φ_hat).mp
      hφ_adm
    have hφ_mem' : ∀ s ≤ T_hor, ∀ ω, ∀ z ∈ S, φ_hat ((s, ω), z) ∈ Set.Icc (l z) (u z) :=
      fun s hs ω z hz ↦ hbar z hz ▸ hφ_mem s hs ω z
    let drift0' : ℝ → ℝ := fun φ ↦ mfVerifyDrift0 𝕋 ν νi τ hη hζ barPhi π t φ - K
    have hdrift0'_cont : ContinuousOn drift0' (Set.Icc (l 0) (u 0)) :=
      ((continuous_mfVerifyDrift0 𝕋 ν νi τ hη hζ barPhi π t).sub continuous_const).continuousOn
    have hsh := integral_predictableExpLevy_le_of_nonneg_rpow_lower hDrv.isFilteredIndepPreBrownian
      hDrv.ae_continuous hDrv.isPoissonRandomMeasure hDrv.measurable_N_Ioc hDrv.indep_N_restrict
      hDrv.indepFun_BN hDrv.indep_sup_BN_restrict T_hor (τ t).ζ_meas h0S hζS hlu hφ_meas hφ_mem'
      (mfVerifyCLin (τ t)) (mfVerifyCConst 𝕋 τ π t) hdrift0'_cont
      (fun z _ ↦ measurable_mfVerifyKernel 𝕋 νi τ hη hζ hπ_m t z) hc_lo (abs_nonneg _)
      hf_m hf1 (hf_int 1 one_pos |>.congr (.of_forall fun _ ↦ Real.rpow_one _))
      hM_m hM_ge1 (hM_int 1 one_pos |>.congr (.of_forall fun _ ↦ Real.rpow_one _)) hG_props
      (V₀ := |V₀|) (abs_nonneg _) fun ψ hψ ↦ by
        have hψ' : ∀ z ∈ insert 0 (Set.range (τ t).ζ), ψ z ∈ barPhi t z := fun z hz ↦ by
          dsimp only [barPhi, ν]
          rw [hbar z ((Set.Finite.mem_toFinset _).mpr hz)]
          exact hψ z ((Set.Finite.mem_toFinset _).mpr hz)
        dsimp only [drift0']; linarith [hdrift_le ψ hψ']
    have hI_fin : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 T_hor)) :=
      isFiniteMeasure_restrict.mpr (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
    have hnorm_ae : (fun ω ↦ Real.exp (-(K * (T_hor : ℝ))) * ‖relUtilityReal (τ t).α (τ t).θ
          (multiAgentWealth (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal false)
            (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal true)
            N (τ t) φ_hat T_hor ω)
          (mfGeometricMeanWealth 𝕋 νi τ (B true) N π T_hor ω)‖) =ᵐ[P]
        fun ω ↦ |V₀| * Real.exp (∫ s in Set.Ioc 0 T_hor, drift0' (φ_hat ((s, ω), 0)) ∂nnvolume) *
          (∏ k : Bool,
            (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal k).stochasticExp
              (fun s ω' ↦ mfVerifyCLin (τ t) k * φ_hat ((s, ω'), 0) +
                mfVerifyCConst 𝕋 τ π t k) T_hor ω) *
          Real.exp (∫ p in Set.Ioc 0 T_hor ×ˢ Set.univ,
            Real.log (mfVerifyKernel 𝕋 νi τ π t ((τ t).ζ p.2)
              (φ_hat ((p.1, ω), (τ t).ζ p.2)) p.2) ∂(N ω)) := by
      filter_upwards [hae] with ω hω
      have hnp_rhs : V₀ * Real.exp (∫ s in Set.Ioc 0 T_hor,
            mfVerifyDrift0 𝕋 ν νi τ hη hζ barPhi π t (φ_hat ((s, ω), 0)) ∂nnvolume) *
          (∏ k : Bool,
            (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal k).stochasticExp
              (fun s ω' ↦ mfVerifyCLin (τ t) k * φ_hat ((s, ω'), 0) +
                mfVerifyCConst 𝕋 τ π t k) T_hor ω) *
          Real.exp (∫ p in Set.Ioc 0 T_hor ×ˢ Set.univ,
            Real.log (mfVerifyKernel 𝕋 νi τ π t ((τ t).ζ p.2)
              (φ_hat ((p.1, ω), (τ t).ζ p.2)) p.2) ∂(N ω)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hV0_np (Real.exp_pos _).le)
          (Finset.prod_nonneg fun k _ ↦
            ((hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal k).stochasticExp_pos
              _ _ _).le)) (Real.exp_pos _).le
      rw [hω, Real.norm_of_nonpos hnp_rhs, abs_of_nonpos hV0_np]
      have hm_phi0 : Measurable fun s : ℝ≥0 ↦ φ_hat ((s, ω), 0) :=
        (hφ_meas.mono (MeasurableSpace.prod_mono ℱ.predictable_le_prod le_rfl) le_rfl).comp
          ((measurable_id.prodMk measurable_const).prodMk measurable_const)
      have hcont_d : Continuous (mfVerifyDrift0 𝕋 ν νi τ hη hζ barPhi π t) :=
        continuous_mfVerifyDrift0 𝕋 ν νi τ hη hζ barPhi π t
      obtain ⟨B_d, hB_d⟩ := (isCompact_Icc (a := l 0) (b := u 0)).exists_bound_of_continuousOn
        hcont_d.continuousOn
      have hint_d : IntegrableOn (fun s ↦ mfVerifyDrift0 𝕋 ν νi τ hη hζ barPhi π t
          (φ_hat ((s, ω), 0))) (Set.Ioc 0 T_hor) nnvolume :=
        Integrable.of_bound (hcont_d.measurable.comp hm_phi0).aestronglyMeasurable B_d
          (.of_forall fun s ↦ hB_d _ (hbar 0 h0S ▸ hφ0_all s ω))
      have hint_sub : ∫ s in Set.Ioc 0 T_hor, drift0' (φ_hat ((s, ω), 0)) ∂nnvolume =
          (∫ s in Set.Ioc 0 T_hor,
            mfVerifyDrift0 𝕋 ν νi τ hη hζ barPhi π t (φ_hat ((s, ω), 0)) ∂nnvolume) -
            K * (T_hor : ℝ) := by
        dsimp only [drift0']
        rw [integral_sub hint_d (integrable_const K), setIntegral_const, smul_eq_mul,
          Measure.real_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal, mul_comm K]
      rw [hint_sub, sub_eq_add_neg, Real.exp_add]; ring
    have hint_le : Real.exp (-(K * (T_hor : ℝ))) * ∫ ω, ‖relUtilityReal (τ t).α (τ t).θ
        (multiAgentWealth (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal false)
          (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal true)
          N (τ t) φ_hat T_hor ω)
        (mfGeometricMeanWealth 𝕋 νi τ (B true) N π T_hor ω)‖ ∂P ≤ |V₀| := by
      rw [← integral_const_mul, integral_congr_ae hnorm_ae]; exact hsh.2
    have hexp_pos : 0 < Real.exp (K * (T_hor : ℝ)) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right hint_le hexp_pos.le
    rwa [mul_comm (Real.exp (-(K * (T_hor : ℝ)))), mul_assoc, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, mul_one] at hmul

private lemma mfPointwiseJumpLower_inf {E : Type*} [MeasurableSpace E]
    (ν : Measure E) {η ζ : E → ℝ} {K : ℝ → Measure E} {a b : ℝ} (ha1 : a ≤ 1) (hb1 : b ≤ 1)
    {z y φ : ℝ} (hy_low : etaUnder ν η ζ K z ≤ (y : EReal))
    (hy_high : (y : EReal) ≤ etaOver ν η ζ K z)
    (hφ : φ ∈ Set.Icc (-(1 - a) * erealInvReal (etaOver ν η ζ K z))
      (-(1 - b) * erealInvReal (etaUnder ν η ζ K z))) : min a b ≤ 1 + φ * y := by
  have h1b : 0 ≤ 1 - b := sub_nonneg.mpr hb1
  obtain ⟨hφl, hφu⟩ := hφ
  rcases lt_trichotomy 0 y with hy_pos | rfl | hy_neg
  · have h_over_pos : 0 < etaOver ν η ζ K z := lt_of_lt_of_le (EReal.coe_pos.mpr hy_pos) hy_high
    induction ho : etaOver ν η ζ K z using EReal.rec with
    | bot => rw [ho] at h_over_pos; exact absurd h_over_pos (not_lt_of_ge bot_le)
    | top =>
      have hxl : 0 ≤ φ := by simpa [ho] using hφl
      exact ((min_le_left a b).trans ha1).trans (le_add_of_nonneg_right (mul_nonneg hxl hy_pos.le))
    | coe u_r =>
      rw [ho] at h_over_pos hy_high hφl
      have hu_pos : 0 < u_r := EReal.coe_pos.mp h_over_pos
      have hyu : y ≤ u_r := EReal.coe_le_coe_iff.mp hy_high
      simp only [erealInvReal_coe] at hφl
      have hmul : -(1 - a) ≤ φ * y := by
        have h1 : -(1 - a) = (-(1 - a) * u_r⁻¹) * u_r := by field_simp [hu_pos.ne']
        by_cases hφ0 : 0 ≤ φ
        · nlinarith [mul_le_mul_of_nonneg_right hφl hu_pos.le,
            mul_le_mul_of_nonneg_left (hy_pos.le.trans hyu) hφ0]
        · push Not at hφ0; nlinarith [mul_nonpos_of_nonpos_of_nonneg hφ0.le hy_pos.le]
      linarith [min_le_left a b]
  · simp [(min_le_left a b).trans ha1]
  · have h_under_neg : etaUnder ν η ζ K z < 0 := lt_of_le_of_lt hy_low (EReal.coe_neg'.mpr hy_neg)
    induction hu : etaUnder ν η ζ K z using EReal.rec with
    | bot =>
      have hxu : φ ≤ 0 := by simpa [hu] using hφu
      exact ((min_le_left a b).trans ha1).trans
        (le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos hxu hy_neg.le))
    | top => rw [hu] at h_under_neg; exact absurd h_under_neg (not_lt_of_ge le_top)
    | coe l_r =>
      rw [hu] at h_under_neg hy_low hφu
      have hl_neg : l_r < 0 := EReal.coe_neg'.mp h_under_neg
      have hly : l_r ≤ y := EReal.coe_le_coe_iff.mp hy_low
      simp only [erealInvReal_coe] at hφu
      have hφ_le : φ ≤ (1 - b) * (-l_r)⁻¹ := by
        have : -(1 - b) * l_r⁻¹ = (1 - b) * (-l_r)⁻¹ := by rw [inv_neg]; ring
        rwa [this] at hφu
      have hmul : -(1 - b) ≤ φ * y := by
        by_cases hφ0 : φ ≤ 0
        · nlinarith [mul_nonneg_of_nonpos_of_nonpos hφ0 hy_neg.le]
        · push Not at hφ0
          have h1 : φ * (-y) ≤ (1 - b) * (-l_r)⁻¹ * (-l_r) := mul_le_mul hφ_le (by linarith)
            (by linarith) (mul_nonneg h1b (inv_pos.mpr (neg_pos.mpr hl_neg)).le)
          have h2 : (1 - b) * (-l_r)⁻¹ * (-l_r) = 1 - b := by field_simp [hl_neg.ne]
          linarith
      linarith [min_le_right a b]

private lemma mfPolyRate_le {r κ σ σ₀ α θ m_d m_v φ M' c₀ : ℝ}
    (_hc₀ : 0 < c₀) (hσ0 : 0 ≤ σ) (hσ₀0 : 0 ≤ σ₀) (hα0 : 0 < α) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hsum : |r| + |κ| + σ + σ₀ + α ≤ M') (hφ : |φ| ≤ c₀⁻¹) :
    let q_max := 1 + M'
    (1 - α) * (r - θ * m_d + (1 / 2 : ℝ) * θ ^ 2 * (1 - α) * m_v ^ 2 +
      (κ - r) * φ - (1 / 2 : ℝ) * α * (σ ^ 2 + σ₀ ^ 2) * φ ^ 2 -
      θ * (1 - α) * σ₀ * φ * m_v) ≤
      q_max * (M' + |m_d| + (1 / 2 : ℝ) * q_max * |m_v| ^ 2 +
        2 * M' * c₀⁻¹ + (1 / 2 : ℝ) * M' * (2 * M' ^ 2) * (c₀⁻¹) ^ 2 +
        q_max * M' * c₀⁻¹ * |m_v|) := by
  intro q_max
  have hM'0 : 0 ≤ M' := by linarith [abs_nonneg r, abs_nonneg κ]
  have hq_pos : 0 < q_max := by dsimp only [q_max]; linarith
  have hr_le : |r| ≤ M' := by linarith [abs_nonneg κ]
  have hκ_le : |κ| ≤ M' := by linarith [abs_nonneg r]
  have hσ_le : σ ≤ M' := by linarith [abs_nonneg r, abs_nonneg κ]
  have hσ₀_le : σ₀ ≤ M' := by linarith [abs_nonneg r, abs_nonneg κ]
  have hα_le : α ≤ M' := by linarith [abs_nonneg r, abs_nonneg κ]
  have hq_abs : |1 - α| ≤ q_max := by dsimp only [q_max]; rw [abs_le]; constructor <;> linarith
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine mul_le_mul hq_abs ?_ (abs_nonneg _) hq_pos.le
  have ht2 : |-θ * m_d| ≤ |m_d| := by
    rw [abs_mul, abs_neg, abs_of_nonneg hθ0]; exact mul_le_of_le_one_left (abs_nonneg _) hθ1
  have ht3 : |(1 / 2 : ℝ) * θ ^ 2 * (1 - α) * m_v ^ 2| ≤ (1 / 2 : ℝ) * q_max * |m_v| ^ 2 := by
    have hθsq : θ ^ 2 ≤ 1 := by nlinarith
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg (sq_nonneg _), abs_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg (1 - α), sq_nonneg θ]) (sq_nonneg _)
  have ht4 : |(κ - r) * φ| ≤ 2 * M' * c₀⁻¹ := by
    rw [abs_mul]
    exact mul_le_mul ((abs_sub _ _).trans (by linarith)) hφ (abs_nonneg _) (by positivity)
  have ht5 : |-(1 / 2 : ℝ) * α * (σ ^ 2 + σ₀ ^ 2) * φ ^ 2| ≤
      (1 / 2 : ℝ) * M' * (2 * M' ^ 2) * (c₀⁻¹) ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg hα0.le, abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)), abs_pow]
    have hsqσ : σ ^ 2 + σ₀ ^ 2 ≤ 2 * M' ^ 2 := by
      have := pow_le_pow_left₀ hσ0 hσ_le 2
      have := pow_le_pow_left₀ hσ₀0 hσ₀_le 2
      linarith
    have hsqφ : |φ| ^ 2 ≤ (c₀⁻¹) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hφ 2
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hα_le (by norm_num)) hsqσ
      (by positivity) (by positivity)) hsqφ (sq_nonneg _) (by positivity)
  have ht6 : |-θ * (1 - α) * σ₀ * φ * m_v| ≤ q_max * M' * c₀⁻¹ * |m_v| := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg hθ0, abs_of_nonneg hσ₀0]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine mul_le_mul ?_ hφ (abs_nonneg _) (by positivity)
    exact mul_le_mul (by nlinarith [abs_nonneg (1 - α)]) hσ₀_le hσ₀0 hq_pos.le
  have hsub : r - θ * m_d + (1 / 2 : ℝ) * θ ^ 2 * (1 - α) * m_v ^ 2 +
      (κ - r) * φ - (1 / 2 : ℝ) * α * (σ ^ 2 + σ₀ ^ 2) * φ ^ 2 -
      θ * (1 - α) * σ₀ * φ * m_v =
      (r + (-θ * m_d)) + ((1 / 2 : ℝ) * θ ^ 2 * (1 - α) * m_v ^ 2 + (κ - r) * φ) +
      ((-(1 / 2 : ℝ) * α * (σ ^ 2 + σ₀ ^ 2) * φ ^ 2) +
        (-θ * (1 - α) * σ₀ * φ * m_v)) := by ring
  rw [hsub]
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add hr_le ht2))
      ((abs_add_le _ _).trans (add_le_add ht3 ht4))))
    ((abs_add_le _ _).trans (add_le_add ht5 ht6)))).trans_eq (by ring)

private lemma mfInfiniteSupport_uniform_norm_bound {T Ω Ec Ei : Type*} [MeasurableSpace T]
    [mΩ : MeasurableSpace Ω] [MeasurableSpace Ec] [StandardBorelSpace Ec] [Nonempty Ec]
    [MeasurableSpace Ei] [StandardBorelSpace Ei] [Nonempty Ei]
    {𝕋 : Measure T} [IsProbabilityMeasure 𝕋] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Bool → ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × (Ec × Ei))}
    {lam : ℝ≥0} (hlam : 0 < lam) {νc : Measure Ec} [IsProbabilityMeasure νc]
    {νi : Measure Ei} [IsProbabilityMeasure νi]
    (hDrv : HasMeanFieldDrivers P ℱ B N (lam • νc.prod νi))
    (hinf : ¬ HasFiniteMeasureSupport 𝕋)
    {τ : T → InvestorType (Ec × Ei)} (hτ : IsMeasurableTypeParam τ)
    (hadm : IsAdmissibleMFTypeDist 𝕋 (lam • νc.prod νi) τ hτ.measurable_η hτ.measurable_ζ)
    {aFin bFin : T → ℝ} {aInf bInf : ℝ}
    (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1) {π : T → ℝ → ℝ}
    (hπ : IsSignalDrivenMFStrategy
      (mfBarPhi 𝕋 (lam • νc.prod νi) τ hτ.measurable_η hτ.measurable_ζ aFin bFin aInf bInf) π)
    (T_hor : ℝ≥0) :
    let hW := hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal false
    let hW0 := hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal true
    ∃ C_unif : ℝ, 0 ≤ C_unif ∧ ∀ᵐ t ∂𝕋, ∀ φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ,
      IsAdmissibleTypeStrategy ℱ T_hor
        (mfBarPhi 𝕋 (lam • νc.prod νi) τ hτ.measurable_η hτ.measurable_ζ aFin bFin aInf bInf t)
        φ_hat →
      ∫ ω, ‖relUtilityReal (τ t).α (τ t).θ
        (multiAgentWealth hW hW0 N (τ t) φ_hat T_hor ω)
        (mfGeometricMeanWealth 𝕋 νi τ (B true) N π T_hor ω)‖ ∂P ≤
        C_unif * |relUtilityReal (τ t).α (τ t).θ (τ t).x₀ (mfMeanX0 𝕋 τ)| := by
  classical
  have : IsFiniteMeasure (lam • νc.prod νi) :=
    ⟨by rw [smul_apply]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)⟩
  let ν : Measure (Ec × Ei) := lam • νc.prod νi
  have : IsFiniteMeasure ν := ‹_›
  let hη := hτ.measurable_η; let hζ := hτ.measurable_ζ
  let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
  have hπ_m := ((isSignalDrivenMFStrategy_iff barPhi π).mp hπ).1
  obtain ⟨goodT, M, c₀, _, hgood_null, hc₀_pos, hgood⟩ := exists_goodMFTypeSet hadm
  obtain ⟨M_η, hM_η_prod⟩ := ((isAdmissibleMFTypeDist_iff 𝕋 ν τ hη hζ).mp hadm).2.2.2.2.2.2 hinf
  have hM_η_ae : ∀ᵐ t ∂𝕋, ∀ᵐ e ∂ν, (τ t).η e ≤ M_η :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_le hη measurable_const)).mp hM_η_prod
  obtain ⟨c_bar, hc_bar_pos, hlow⟩ := mf_tools_meanJump_lower hlam hadm haFin hbFin haInf hbInf
  obtain ⟨f_c, hf_m, hf_ge1, hf_int, hmaj⟩ :=
    mf_tools_meanJump_majorant hlam hadm haFin hbFin haInf hbInf
  let M' : ℝ := max 0 M
  let q_max : ℝ := 1 + M'
  let δ_u : ℝ := min 1 (min (min aInf bInf) c_bar)
  have hδu_pos : 0 < δ_u := lt_min one_pos (lt_min (lt_min haInf.1 hbInf.1) hc_bar_pos)
  have hδu_le1 : δ_u ≤ 1 := min_le_left _ _
  let B_u : ℝ := 1 + c₀⁻¹ * (1 + max 0 (1 + M_η))
  have hBu_ge1 : 1 ≤ B_u := le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hc₀_pos.le)
    (by linarith [le_max_left (0 : ℝ) (1 + M_η)]))
  let C_ker : Ec × Ei → ℝ := fun e ↦
    (δ_u ^ (-q_max) + B_u ^ q_max) * (δ_u ^ (-q_max) + (f_c e.1) ^ q_max)
  have hq_pos : 0 < q_max := by dsimp [q_max, M']; linarith [le_max_left (0 : ℝ) M]
  have hCker_int : Integrable C_ker ν :=
    (((integrable_const _).add (((hf_int q_max hq_pos).comp_fst νi).smul_measure
      ENNReal.coe_ne_top)).const_mul _)
  let m_dr := |mfMeanDrift 𝕋 τ π|
  let m_v := |mfMeanCommonVol 𝕋 τ π|
  let C_poly : ℝ := q_max * (M' + m_dr + (1 / 2 : ℝ) * q_max * m_v ^ 2 +
    2 * M' * c₀⁻¹ + (1 / 2 : ℝ) * M' * (2 * M' ^ 2) * (c₀⁻¹) ^ 2 +
    q_max * M' * c₀⁻¹ * m_v)
  let C_raw : ℝ := C_poly + ∫ e, C_ker e ∂ν
  have hCpoly_nn : 0 ≤ C_poly := by
    dsimp only [C_poly, m_dr, m_v]
    have hM' : 0 ≤ M' := le_max_left 0 M
    positivity
  have hCker_nn (e : Ec × Ei) : 0 ≤ C_ker e := mul_nonneg
    (add_nonneg (Real.rpow_nonneg hδu_pos.le _) (Real.rpow_nonneg (zero_le_one.trans hBu_ge1) _))
    (add_nonneg (Real.rpow_nonneg hδu_pos.le _)
      (Real.rpow_nonneg (zero_le_one.trans (hf_ge1 e.1)) _))
  have hCraw_nn : 0 ≤ C_raw := add_nonneg hCpoly_nn (integral_nonneg hCker_nn)
  refine ⟨Real.exp (C_raw * (T_hor : ℝ)), (Real.exp_pos _).le, ?_⟩
  have hmc_nu : ∀ᵐ e ∂ν, c_bar ≤ mfMeanJump 𝕋 νi τ π e.1 ∧ mfMeanJump 𝕋 νi τ π e.1 ≤ f_c e.1 := by
    have h_nuc := (hlow π hπ).2.and (hmaj π hπ)
    let B_c : Set Ec := toMeasurable νc {ec | ¬(c_bar ≤ mfMeanJump 𝕋 νi τ π ec ∧
      mfMeanJump 𝕋 νi τ π ec ≤ f_c ec)}
    have hnull : ν (B_c ×ˢ Set.univ) = 0 := by
      change (lam • νc.prod νi) (B_c ×ˢ Set.univ) = 0
      rw [smul_apply, Measure.prod_prod, (measure_toMeasurable _).trans (ae_iff.mp h_nuc),
        zero_mul, smul_zero]
    exact Filter.Eventually.mono (compl_mem_ae_iff.mpr hnull) fun e he ↦
      by_contra fun hnot ↦ he ⟨subset_toMeasurable νc _ hnot, trivial⟩
  filter_upwards [ show ∀ᵐ t ∂𝕋, t ∈ goodT by rw [ae_iff]; exact hgood_null, hM_η_ae]
    with t ht_mem hη_le_M
  have ht := hgood t ht_mem
  have ht' := (isGoodMFType_iff ν τ hη hζ M c₀ t).mp ht
  have hfin_t := ht'.2.2.2.1
  -- Show `rawRate(t, ψ) ≤ C_raw` for any `ψ` with `∀ z ∈ insert 0 (range ζ), ψ z ∈ barPhi t z`.
  let A_t : ℝ := (1 - (τ t).α) * ((τ t).r + mfMConst 𝕋 ν νi τ hη hζ barPhi π t)
  have hraw_le (ψ : ℝ → ℝ) (hψ : ∀ z ∈ insert 0 (Set.range (τ t).ζ), ψ z ∈ barPhi t z) :
      A_t + mfVerifyDrift0 𝕋 ν νi τ hη hζ barPhi π t (ψ 0) +
        ∫ e, (mfVerifyKernel 𝕋 νi τ π t ((τ t).ζ e) (ψ ((τ t).ζ e)) e - 1) ∂ν ≤ C_raw := by
    have hpoly_eq : A_t + mfVerifyDrift0 𝕋 ν νi τ hη hζ barPhi π t (ψ 0) =
        (1 - (τ t).α) * ((τ t).r - (τ t).θ * mfMeanDrift 𝕋 τ π +
          (1 / 2 : ℝ) * (τ t).θ ^ 2 * (1 - (τ t).α) * (mfMeanCommonVol 𝕋 τ π) ^ 2 +
          ((τ t).κ - (τ t).r) * ψ 0 -
          (1 / 2 : ℝ) * (τ t).α * ((τ t).σ ^ 2 + (τ t).σ₀ ^ 2) * (ψ 0) ^ 2 -
          (τ t).θ * (1 - (τ t).α) * (τ t).σ₀ * ψ 0 * mfMeanCommonVol 𝕋 τ π) := by
      dsimp only [A_t]; rw [mfMConst_def, mfVerifyDrift0_apply]; ring
    have hq_abs : |1 - (τ t).α| ≤ q_max := by
      dsimp only [q_max, M']; rw [abs_le]
      have := ht'.2.2.2.2.1.trans (le_max_right 0 M)
      constructor <;> linarith [(τ t).α_pos, abs_nonneg (τ t).r, abs_nonneg (τ t).κ,
        (τ t).σ_nonneg, (τ t).σ₀_nonneg]
    have hψ0_le : |ψ 0| ≤ c₀⁻¹ := abs_mem_mfBarPhi_le haFin hbFin haInf hbInf hc₀_pos
      ht'.2.2.2.2.2.1 (hψ 0 (Set.mem_insert 0 _))
    have hpoly_le : A_t + mfVerifyDrift0 𝕋 ν νi τ hη hζ barPhi π t (ψ 0) ≤ C_poly := by
      rw [hpoly_eq]
      exact mfPolyRate_le hc₀_pos (τ t).σ_nonneg (τ t).σ₀_nonneg (τ t).α_pos (τ t).θ_nonneg
        (τ t).θ_le_one (ht'.2.2.2.2.1.trans (le_max_right 0 M)) hψ0_le
    -- Bound the jump integral by `∫ C_ker ∂ν`.
    let K_t := fun z' ↦ mfTypeKernel ν τ hη hζ (t, z')
    have hae_lo_inf : ∀ᵐ e ∂ν, min aInf bInf ≤ 1 + ψ ((τ t).ζ e) * (τ t).η e := by
      have hmem_Icc (z : ℝ) (hz : z ∈ insert 0 (Set.range (τ t).ζ)) :
          ψ z ∈ Set.Icc (-(1 - aInf) * erealInvReal (etaOver ν (τ t).η (τ t).ζ K_t z))
            (-(1 - bInf) * erealInvReal (etaUnder ν (τ t).η (τ t).ζ K_t z)) := by
        have h := hψ z hz
        rwa [show barPhi t z = mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf t z from rfl,
          mfBarPhi_of_not_hasFiniteMeasureSupport hinf, mfBarPhiInfinite_def,
          mfEtaOver_def, mfEtaUnder_def] at h
      have hz0 : ∀ᵐ e ∂ν, (τ t).ζ e = 0 → min aInf bInf ≤ 1 + ψ 0 * (τ t).η e := by
        have hinf0 : ∀ᵐ e ∂(ν.restrict {e | (τ t).ζ e = 0 ∧ (τ t).η e ≠ 0}),
            etaUnder ν (τ t).η (τ t).ζ K_t 0 ≤ ((τ t).η e : EReal) := by
          rw [etaUnder_zero, jumpEssInf_def]; exact ae_essInf_le (f := fun e ↦ ((τ t).η e : EReal))
        have hsup0 : ∀ᵐ e ∂(ν.restrict {e | (τ t).ζ e = 0 ∧ (τ t).η e ≠ 0}),
            ((τ t).η e : EReal) ≤ etaOver ν (τ t).η (τ t).ζ K_t 0 := by
          rw [etaOver_zero, jumpEssSup_def]; exact ae_le_essSup (f := fun e ↦ ((τ t).η e : EReal))
        have hres := (ae_restrict_iff' (((τ t).ζ_meas (measurableSet_singleton 0)).inter
          ((τ t).η_meas (measurableSet_singleton 0).compl))).mp (hinf0.and hsup0)
        filter_upwards [hres] with e he hζ0
        by_cases hη0 : (τ t).η e = 0
        · simp [hη0, (min_le_left aInf bInf).trans haInf.2]
        · exact mfPointwiseJumpLower_inf ν haInf.2 hbInf.2 (he ⟨hζ0, hη0⟩).1 (he ⟨hζ0, hη0⟩).2
            (hmem_Icc 0 (Set.mem_insert 0 _))
      let act := activeAtomsFinset ν (τ t).ζ hfin_t
      have hact_ae : ∀ z ∈ act, ∀ᵐ e ∂ν, (τ t).ζ e = z →
          min aInf bInf ≤ 1 + ψ z * (τ t).η e := by
        intro z hz
        obtain ⟨hz_rg, hz_ne, hz_pos⟩ := mem_activeAtomsFinset.mp hz
        have hinfz : ∀ᵐ e ∂(K_t z), etaUnder ν (τ t).η (τ t).ζ K_t z ≤ ((τ t).η e : EReal) := by
          rw [etaUnder_of_ne_zero _ _ _ _ hz_ne, jumpEssInf_def]
          exact ae_essInf_le (f := fun e ↦ ((τ t).η e : EReal))
        have hsupz : ∀ᵐ e ∂(K_t z), ((τ t).η e : EReal) ≤ etaOver ν (τ t).η (τ t).ζ K_t z := by
          rw [etaOver_of_ne_zero _ _ _ _ hz_ne, jumpEssSup_def]
          exact ae_le_essSup (f := fun e ↦ ((τ t).η e : EReal))
        have hKz := (hinfz.and hsupz).mono fun e ⟨hl, hu⟩ ↦
          mfPointwiseJumpLower_inf ν haInf.2 hbInf.2 hl hu
            (hmem_Icc z (Set.mem_insert_of_mem _ hz_rg))
        dsimp only [K_t] at hKz
        rw [mfTypeKernel_of_ne_zero_of_pos ν τ hη hζ hz_ne hz_pos, ae_iff, smul_apply,
          smul_eq_mul, mul_eq_zero, or_iff_right (ENNReal.inv_ne_zero.mpr (measure_ne_top ν _)),
          ← ae_iff] at hKz
        exact (ae_restrict_iff' ((τ t).ζ_meas (measurableSet_singleton z))).mp hKz
      filter_upwards [hz0, (ae_ball_iff act.countable_toSet).mpr hact_ae,
        ae_mem_activeAtomsFinset_of_ne_zero ν hfin_t] with e he0 hez he_act
      by_cases hze0 : (τ t).ζ e = 0
      · simpa only [hze0] using he0 hze0
      · exact hez _ (he_act hze0) rfl
    have hge_nu : ∀ᵐ e ∂ν, -1 ≤ (τ t).η e := by
      rw [ae_iff]; simpa only [not_le] using (nonnegJumpCond_iff ν (τ t).η).mp ht'.1
    have hrpow_bd {x Y p : ℝ} (h1Y : 1 ≤ Y) (hlo : δ_u ≤ x) (hhi : x ≤ Y) (hp : |p| ≤ q_max) :
        x ^ p ≤ δ_u ^ (-q_max) + Y ^ q_max := by
      have hx_pos : 0 < x := hδu_pos.trans_le hlo
      rcases le_or_gt 0 p with hp0 | hp0
      · have h1 : x ^ p ≤ Y ^ q_max := (Real.rpow_le_rpow hx_pos.le hhi hp0).trans
          (Real.rpow_le_rpow_of_exponent_le h1Y ((le_abs_self p).trans hp))
        exact h1.trans (le_add_of_nonneg_left (Real.rpow_nonneg hδu_pos.le _))
      · have h1 : x ^ p ≤ δ_u ^ (-q_max) := (Real.rpow_le_rpow_of_nonpos hδu_pos hlo hp0.le).trans
          (by
            rw [Real.rpow_def_of_pos hδu_pos, Real.rpow_def_of_pos hδu_pos]
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
              (by rw [abs_of_neg hp0] at hp; linarith) (Real.log_nonpos hδu_pos.le hδu_le1)))
        exact h1.trans (le_add_of_nonneg_right (Real.rpow_nonneg (zero_le_one.trans h1Y) _))
    have hker_ae : ∀ᵐ e ∂ν,
        mfVerifyKernel 𝕋 νi τ π t ((τ t).ζ e) (ψ ((τ t).ζ e)) e - 1 ≤ C_ker e := by
      filter_upwards [hae_lo_inf, hmc_nu, hge_nu, hη_le_M] with e hlo ⟨hm1, hm2⟩ hη1 hηM
      have ha_lo : δ_u ≤ 1 + ψ ((τ t).ζ e) * (τ t).η e :=
        ((min_le_right _ _).trans (min_le_left _ _)).trans hlo
      have ha_hi : 1 + ψ ((τ t).ζ e) * (τ t).η e ≤ B_u := by
        have hψ_le := abs_mem_mfBarPhi_le haFin hbFin haInf hbInf hc₀_pos ht'.2.2.2.2.2.1
          (hψ ((τ t).ζ e) (Or.inr ⟨e, rfl⟩))
        have hη_abs : |(τ t).η e| ≤ 1 + max 0 (1 + M_η) := by
          rw [abs_le]; refine ⟨by linarith [le_max_left (0 : ℝ) (1 + M_η)], ?_⟩
          linarith [le_max_right (0 : ℝ) (1 + M_η)]
        have hmul : ψ ((τ t).ζ e) * (τ t).η e ≤ c₀⁻¹ * (1 + max 0 (1 + M_η)) :=
          (le_abs_self _).trans ((abs_mul _ _).le.trans
            (mul_le_mul hψ_le hη_abs (abs_nonneg _) (inv_nonneg.mpr hc₀_pos.le)))
        dsimp only [B_u]; linarith
      have hb_lo : δ_u ≤ mfMeanJump 𝕋 νi τ π e.1 :=
        ((min_le_right _ _).trans (min_le_right _ _)).trans hm1
      have hp2_le : |-(τ t).θ * (1 - (τ t).α)| ≤ q_max := by
        rw [abs_mul, abs_neg, abs_of_nonneg (τ t).θ_nonneg]
        exact (mul_le_of_le_one_left (abs_nonneg _) (τ t).θ_le_one).trans hq_abs
      simp only [mfVerifyKernel_apply, ↓reduceIte]
      have hf1_le := hrpow_bd hBu_ge1 ha_lo ha_hi hq_abs
      have hf2_le := hrpow_bd (hf_ge1 e.1) hb_lo hm2 hp2_le
      have hprod_le : (1 + ψ ((τ t).ζ e) * (τ t).η e) ^ (1 - (τ t).α) *
          (mfMeanJump 𝕋 νi τ π e.1) ^ (-(τ t).θ * (1 - (τ t).α)) ≤ C_ker e :=
        mul_le_mul hf1_le hf2_le (Real.rpow_pos_of_pos (hδu_pos.trans_le hb_lo) _).le
          (add_nonneg (Real.rpow_nonneg hδu_pos.le _)
            (Real.rpow_nonneg (zero_le_one.trans hBu_ge1) _))
      linarith
    obtain ⟨_, c_lo_k, f_maj, M_maj, _, _, Bad, _, _, hc_lo_k, _, _, hf_maj_ge1, _, _, hM_ge1,
      hM_int, _, _, _, hBad0, hBad, _⟩ :=
      mfVerifyKernel_bounds hlam hadm hc₀_pos ht haFin hbFin haInf hbInf hπ
    have hm_G : Measurable fun e ↦ mfVerifyKernel 𝕋 νi τ π t ((τ t).ζ e) (ψ ((τ t).ζ e)) e :=
      measurable_jump_kernel_comp_thm (τ t).ζ_meas
        (fun e ↦ (Set.Finite.insert 0 hfin_t).mem_toFinset.mpr (Or.inr ⟨e, rfl⟩))
        (fun z _ ↦ measurable_mfVerifyKernel 𝕋 νi τ hη hζ hπ_m t z) ψ
    have hGsub_int : Integrable
        (fun e ↦ mfVerifyKernel 𝕋 νi τ π t ((τ t).ζ e) (ψ ((τ t).ζ e)) e - 1) ν :=
      (((hM_int 1 one_pos).congr (.of_forall fun _ ↦ Real.rpow_one _)).add
        (integrable_const 1)).mono'
        (hm_G.sub measurable_const).stronglyMeasurable.aestronglyMeasurable
        (Filter.Eventually.mono (compl_mem_ae_iff.mpr hBad0) fun e he ↦ by
          have hz_mem : (τ t).ζ e ∈ insert (0 : ℝ) (Set.range (τ t).ζ) := Or.inr ⟨e, rfl⟩
          obtain ⟨hlo, hhi⟩ := ((hBad e he).2.2.1 _ hz_mem _ (hψ _ hz_mem)).2
          have hnn : 0 ≤ mfVerifyKernel 𝕋 νi τ π t ((τ t).ζ e) (ψ ((τ t).ζ e)) e :=
            (mul_nonneg hc_lo_k.le
              (Real.rpow_nonneg (zero_le_one.trans (hf_maj_ge1 e)) _)).trans hlo
          rw [Real.norm_eq_abs, abs_le]; dsimp only [Pi.add_apply]
          exact ⟨by linarith [hM_ge1 e], by linarith⟩)
    exact add_le_add hpoly_le (integral_mono_ae hGsub_int hCker_int hker_ae)
  -- Specialize `hraw_le` to `ψ* := mfBestResponse ...` to deduce `A_t ≤ C_raw`.
  let f_off := mfBarPhiLeft 𝕋 ν τ hη hζ aFin aInf
  let ψ_star := mfBestResponse 𝕋 ν νi τ hη hζ barPhi f_off π t
  have hf_off_mem : ∀ z ∉ insert 0 (Set.range (τ t).ζ), f_off t z ∈ barPhi t z := fun z _ ↦ by
    have hlu := mfBarPhi_Icc_of_nonempty ⟨0,
      zero_mem_mfBarPhi_of_c0 (𝕋 := 𝕋) (ν := ν) (τ := τ) (hη := hη) (hζ := hζ)
        haFin hbFin haInf hbInf hc₀_pos (ht'.2.2.2.2.2.1 z).1 (ht'.2.2.2.2.2.1 z).2⟩
    change f_off t z ∈ mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf t z
    rw [mfBarPhi_eq_Icc]; exact ⟨le_rfl, hlu⟩
  have hψ_star_mem : ∀ z ∈ insert 0 (Set.range (τ t).ζ), ψ_star z ∈ barPhi t z := fun z _ ↦
    mfBestResponse_mem hlam hadm hc₀_pos ht haFin hbFin haInf hbInf hf_off_mem hπ z
  have hstar_zero : mfVerifyDrift0 𝕋 ν νi τ hη hζ barPhi π t (ψ_star 0) +
      ∫ e, (mfVerifyKernel 𝕋 νi τ π t ((τ t).ζ e) (ψ_star ((τ t).ζ e)) e - 1) ∂ν = 0 := by
    rw [mfVerifyDrift0_add_integral_eq hlam hadm hc₀_pos ht haFin hbFin haInf hbInf hπ
      hψ_star_mem]
    have hm0 := isMaxOn_mfBestResponseZero hlam hadm hc₀_pos ht haFin hbFin haInf hbInf hπ
    have hmem0 := mfBestResponseZero_mem hlam hadm hc₀_pos ht haFin hbFin haInf hbInf hπ
    have hsup0 : mfHJBZeroTarget 𝕋 ν νi τ π t (mfBestResponseZero 𝕋 ν νi τ barPhi π t) =
        sSup (mfHJBZeroTarget 𝕋 ν νi τ π t '' barPhi t 0) :=
      le_antisymm (le_csSup (bddAbove_mfHJBZeroTarget hlam hadm hc₀_pos ht haFin hbFin haInf
        hbInf hπ) ⟨_, hmem0, rfl⟩)
        (csSup_le (Set.Nonempty.image _ ⟨_, hmem0⟩) fun _ ⟨φ, hφ, hfl⟩ ↦ hfl ▸ hm0 hφ)
    have hp0 : ψ_star 0 = mfBestResponseZero 𝕋 ν νi τ barPhi π t :=
      mfBestResponse_zero_eq 𝕋 ν νi τ hη hζ barPhi f_off π t
    have hz_gap : ∑ z ∈ activeAtomsFinset ν (τ t).ζ hfin_t, ν.real {e | (τ t).ζ e = z} *
        (mfHJBJumpTarget 𝕋 ν νi τ hη hζ π t z (ψ_star z) -
          sSup (mfHJBJumpTarget 𝕋 ν νi τ hη hζ π t z '' barPhi t z)) = 0 := by
      refine Finset.sum_eq_zero fun z hz ↦ ?_
      obtain ⟨hz_rg, hz0, hzpos⟩ := mem_activeAtomsFinset.mp hz
      have hmz := isMaxOn_mfBestResponseNonzero hlam hadm hc₀_pos ht haFin hbFin haInf hbInf
        hz0 hzpos hπ
      have hmemz := mfBestResponseNonzero_mem hlam hadm hc₀_pos ht haFin hbFin haInf hbInf z hπ
      have hsupz : mfHJBJumpTarget 𝕋 ν νi τ hη hζ π t z
            (mfBestResponseNonzero 𝕋 ν νi τ hη hζ barPhi π t z) =
          sSup (mfHJBJumpTarget 𝕋 ν νi τ hη hζ π t z '' barPhi t z) :=
        le_antisymm (le_csSup (bddAbove_mfHJBJumpTarget hlam hadm hc₀_pos ht haFin hbFin haInf
          hbInf hz0 hzpos hπ) ⟨_, hmemz, rfl⟩)
          (csSup_le (Set.Nonempty.image _ ⟨_, hmemz⟩) fun _ ⟨φ, hφ, hfl⟩ ↦ hfl ▸ hmz hφ)
      dsimp only [ψ_star]
      rw [mfBestResponse_nonzero_eq 𝕋 ν νi τ hη hζ barPhi f_off π t hz0 hz_rg, hsupz, sub_self,
        mul_zero]
    rw [hp0, hsup0, sub_self, hz_gap, add_zero, mul_zero]
  have hAt_le : A_t ≤ C_raw := by linarith [hraw_le ψ_star hψ_star_mem]
  intro φ_hat hφ_adm
  have hbd := mfTypeObjective_norm_integral_le hlam hDrv hadm hc₀_pos ht haFin hbFin haInf hbInf
    hπ hφ_adm (K := C_raw - A_t) (sub_nonneg.mpr hAt_le) fun ψ hψ ↦ by linarith [hraw_le ψ hψ]
  refine hbd.trans_eq ?_
  rw [mfValueFn_apply, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc, ← Real.exp_add]
  have hexp_eq : (T_hor : ℝ) * (1 - (τ t).α) * ((τ t).r + mfMConst 𝕋 ν νi τ hη hζ barPhi π t) +
      (C_raw - A_t) * (T_hor : ℝ) = C_raw * (T_hor : ℝ) := by dsimp only [A_t]; ring
  rw [hexp_eq, mul_comm]

/-- For every admissible strategy `φ_hat ∈ \bar{\mathcal{A}}`, under `L¹(𝕋)` integrability of
initial relative utility (automatic when `HasFiniteMeasureSupport 𝕋`), terminal relative utility
against `mfGeometricMeanWealth` is `(𝕋.prod P)`-integrable and bounded above by
`∫ t, mfValueFn ... t ∂𝕋`. -/
theorem mfRelUtility_integrable_and_integral_eq {T Ω Ec Ei : Type*} [MeasurableSpace T]
    [mΩ : MeasurableSpace Ω] [MeasurableSpace Ec] [StandardBorelSpace Ec] [Nonempty Ec]
    [MeasurableSpace Ei] [StandardBorelSpace Ei] [Nonempty Ei]
    {𝕋 : Measure T} [IsProbabilityMeasure 𝕋] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Bool → ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × (Ec × Ei))}
    {lam : ℝ≥0} (hlam : 0 < lam) {νc : Measure Ec} [IsProbabilityMeasure νc]
    {νi : Measure Ei} [IsProbabilityMeasure νi]
    (hDrv : HasMeanFieldDrivers P ℱ B N (lam • νc.prod νi))
    {τ : T → InvestorType (Ec × Ei)} (hτ : IsMeasurableTypeParam τ)
    (hadm : IsAdmissibleMFTypeDist 𝕋 (lam • νc.prod νi) τ hτ.measurable_η hτ.measurable_ζ)
    (hu0_int : Integrable (fun t ↦ relUtilityReal (τ t).α (τ t).θ (τ t).x₀ (mfMeanX0 𝕋 τ)) 𝕋)
    {aFin bFin : T → ℝ} {aInf bInf : ℝ}
    (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1)
    {π : T → ℝ → ℝ}
    (hπ : IsSignalDrivenMFStrategy
      (mfBarPhi 𝕋 (lam • νc.prod νi) τ hτ.measurable_η hτ.measurable_ζ aFin bFin aInf bInf) π)
    {T_hor : ℝ≥0} {φ_hat : (ℝ≥0 × (T × Ω)) × ℝ → ℝ}
    (hφ : IsAdmissibleMFStrategy ℱ T_hor
      (mfBarPhi 𝕋 (lam • νc.prod νi) τ hτ.measurable_η hτ.measurable_ζ aFin bFin aInf bInf)
      φ_hat) :
    let hW := hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal false
    let hW0 := hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal true
    Integrable (fun p : T × Ω ↦ relUtilityReal (τ p.1).α (τ p.1).θ
      (mfWealth 𝕋 hW hW0 N τ φ_hat T_hor p)
      (mfGeometricMeanWealth 𝕋 νi τ (B true) N π T_hor p.2)) (𝕋.prod P) ∧
    ∫ p : T × Ω, relUtilityReal (τ p.1).α (τ p.1).θ
      (mfWealth 𝕋 hW hW0 N τ φ_hat T_hor p)
      (mfGeometricMeanWealth 𝕋 νi τ (B true) N π T_hor p.2) ∂(𝕋.prod P) =
      ∫ t : T, (∫ ω : Ω, relUtilityReal (τ t).α (τ t).θ
        (multiAgentWealth hW hW0 N (τ t) (mfSliceStrategy φ_hat t) T_hor ω)
        (mfGeometricMeanWealth 𝕋 νi τ (B true) N π T_hor ω) ∂P) ∂𝕋 := by
  have := hDrv.isProbabilityMeasure
  let ν : Measure (Ec × Ei) := lam • νc.prod νi
  let barPhi := mfBarPhi 𝕋 ν τ hτ.measurable_η hτ.measurable_ζ aFin bFin aInf bInf
  let hW := hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal false
  let hW0 := hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal true
  have hπ_m := ((isSignalDrivenMFStrategy_iff barPhi π).mp hπ).1
  have hasm := aestronglyMeasurable_mfRelUtility (𝕋 := 𝕋) hDrv hτ hπ_m hφ
  obtain ⟨goodT, M, c₀, _, hgood_null, hc₀_pos, hgood⟩ := exists_goodMFTypeSet hadm
  have hgood_ae : ∀ᵐ t ∂𝕋, t ∈ goodT := by rw [ae_iff]; exact hgood_null
  have hslice_X := mfWealth_ae_eq_multiAgentWealth (𝕋 := 𝕋) hDrv hτ hadm haFin hbFin haInf hbInf hφ
  have hslice_int : ∀ᵐ t ∂𝕋, Integrable (fun ω ↦ relUtilityReal (τ t).α (τ t).θ
      (mfWealth 𝕋 hW hW0 N τ φ_hat T_hor (t, ω))
      (mfGeometricMeanWealth 𝕋 νi τ (B true) N π T_hor ω)) P := by
    filter_upwards [hgood_ae, hslice_X] with t ht hX_eq
    have hi := (mfTypeObjective_integrable_and_le_valueFn hlam hDrv hadm hc₀_pos (hgood t ht)
      haFin hbFin haInf hbInf hπ (isAdmissibleTypeStrategy_mfSliceStrategy hφ t)).1
    exact hi.congr (hX_eq.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω])
  have hnorm_T_int : Integrable (fun t ↦ ∫ ω, ‖relUtilityReal (τ t).α (τ t).θ
      (mfWealth 𝕋 hW hW0 N τ φ_hat T_hor (t, ω))
      (mfGeometricMeanWealth 𝕋 νi τ (B true) N π T_hor ω)‖ ∂P) 𝕋 := by
    have hasm_norm : AEStronglyMeasurable (fun t ↦ ∫ ω, ‖relUtilityReal (τ t).α (τ t).θ
        (mfWealth 𝕋 hW hW0 N τ φ_hat T_hor (t, ω))
        (mfGeometricMeanWealth 𝕋 νi τ (B true) N π T_hor ω)‖ ∂P) 𝕋 :=
      hasm.norm.integral_prod_right'
    by_cases hfin : HasFiniteMeasureSupport 𝕋
    · exact integrable_of_hasFiniteMeasureSupport hfin hasm_norm
    · obtain ⟨C_unif, _, hC_ae⟩ := mfInfiniteSupport_uniform_norm_bound hlam hDrv hfin hτ hadm
        haFin hbFin haInf hbInf hπ T_hor
      refine (hu0_int.abs.const_mul C_unif).mono' hasm_norm ?_
      filter_upwards [hslice_X, hC_ae] with t hX_eq hCt
      have heq_norm : ∫ ω, ‖relUtilityReal (τ t).α (τ t).θ
          (mfWealth 𝕋 hW hW0 N τ φ_hat T_hor (t, ω))
          (mfGeometricMeanWealth 𝕋 νi τ (B true) N π T_hor ω)‖ ∂P =
          ∫ ω, ‖relUtilityReal (τ t).α (τ t).θ
            (multiAgentWealth hW hW0 N (τ t) (mfSliceStrategy φ_hat t) T_hor ω)
            (mfGeometricMeanWealth 𝕋 νi τ (B true) N π T_hor ω)‖ ∂P :=
        integral_congr_ae (hX_eq.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω])
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), heq_norm]
      exact hCt _ (isAdmissibleTypeStrategy_mfSliceStrategy hφ t)
  have hint_prod : Integrable (fun p : T × Ω ↦ relUtilityReal (τ p.1).α (τ p.1).θ
      (mfWealth 𝕋 hW hW0 N τ φ_hat T_hor p)
      (mfGeometricMeanWealth 𝕋 νi τ (B true) N π T_hor p.2)) (𝕋.prod P) :=
    (integrable_prod_iff hasm).mpr ⟨hslice_int, hnorm_T_int⟩
  refine ⟨hint_prod, ?_⟩
  rw [integral_prod _ hint_prod]
  refine integral_congr_ae (hslice_X.mono fun t hX_eq ↦ ?_)
  exact integral_congr_ae (hX_eq.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω])

/-- **Representative mean-field best-response optimality (`Theorem 3.10`, `main.tex` L1021–1035)**:
fix `π ∈ \bar{\mathcal{A}}_{\mathrm{sig}}` and assume the explicit `L¹(𝕋)` integrability of initial
CRRA relative utility in the infinite-support regime (automatic when `HasFiniteMeasureSupport 𝕋`).
Then there exists a signal-driven strategy `π_star ∈ \bar{\mathcal{A}}_{\mathrm{sig}}` agreeing
`𝕋`-almost everywhere with `mfBestResponse` such that `mfSignalDrivenLift T Ω π_star ∈`
`\bar{\mathcal{A}}` maximizes both `mfObjective` (against `mfCondGeomMeanWealth`) and expected
relative utility against `mfGeometricMeanWealth` over all predictable admissible strategies
`φ_hat ∈ \bar{\mathcal{A}}`, with optimal value `∫ t, mfValueFn ... t ∂𝕋`. -/
theorem mfBestResponse_isOptimal {T Ω Ec Ei : Type*} [mT : MeasurableSpace T]
    [mΩ : MeasurableSpace Ω] [MeasurableSpace Ec] [StandardBorelSpace Ec] [Nonempty Ec]
    [MeasurableSpace Ei] [StandardBorelSpace Ei] [Nonempty Ei]
    {𝕋 : Measure T} [IsProbabilityMeasure 𝕋] {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Bool → ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × (Ec × Ei))}
    {lam : ℝ≥0} (hlam : 0 < lam) {νc : Measure Ec} [IsProbabilityMeasure νc]
    {νi : Measure Ei} [IsProbabilityMeasure νi]
    (hDrv : HasMeanFieldDrivers P ℱ B N (lam • νc.prod νi))
    {τ : T → InvestorType (Ec × Ei)} (hτ : IsMeasurableTypeParam τ)
    (hadm : IsAdmissibleMFTypeDist 𝕋 (lam • νc.prod νi) τ hτ.measurable_η hτ.measurable_ζ)
    (hu0_int : Integrable (fun t ↦ relUtilityReal (τ t).α (τ t).θ (τ t).x₀ (mfMeanX0 𝕋 τ)) 𝕋)
    {aFin bFin : T → ℝ} {aInf bInf : ℝ} (haFin_m : Measurable aFin) (hbFin_m : Measurable bFin)
    (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1)
    {π : T → ℝ → ℝ}
    (hπ : IsSignalDrivenMFStrategy
      (mfBarPhi 𝕋 (lam • νc.prod νi) τ hτ.measurable_η hτ.measurable_ζ aFin bFin aInf bInf) π)
    (T_hor : ℝ≥0) :
    let ν := lam • νc.prod νi
    let barPhi := mfBarPhi 𝕋 ν τ hτ.measurable_η hτ.measurable_ζ aFin bFin aInf bInf
    let f_off := mfBarPhiLeft 𝕋 ν τ hτ.measurable_η hτ.measurable_ζ aFin aInf
    let hW := hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal false
    let hW0 := hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal true
    let mF0 : MeasurableSpace (T × Ω) :=
      (mfCommonFiltration P (B true) N (hDrv.isFilteredIndepPreBrownian.2.2.1 true)
        (fun s A hA ↦ hDrv.measurable_N_Ioc s (Set.Ioc 0 s ×ˢ (A ×ˢ Set.univ))
          (measurableSet_Ioc.prod (hA.prod MeasurableSet.univ))
          (Set.prod_mono_right (Set.subset_univ _))) T_hor).comap (Prod.snd : T × Ω → Ω)
    ∃ π_star : T → ℝ → ℝ,
      IsSignalDrivenMFStrategy barPhi π_star ∧
      (∀ᵐ t ∂𝕋, π_star t = mfBestResponse 𝕋 ν νi τ hτ.measurable_η hτ.measurable_ζ
        barPhi f_off π t) ∧
      Integrable (fun t ↦ mfValueFn 𝕋 ν νi τ hτ.measurable_η hτ.measurable_ζ barPhi π t
        (τ t).x₀ (mfMeanX0 𝕋 τ) T_hor) 𝕋 ∧
      mfObjective 𝕋 P mF0 hW hW0 N τ T_hor (mfSignalDrivenLift T Ω π_star)
          (mfSignalDrivenLift T Ω π) =
        ∫ t, mfValueFn 𝕋 ν νi τ hτ.measurable_η hτ.measurable_ζ barPhi π t
          (τ t).x₀ (mfMeanX0 𝕋 τ) T_hor ∂𝕋 ∧
      (∀ φ_hat : (ℝ≥0 × (T × Ω)) × ℝ → ℝ, IsAdmissibleMFStrategy ℱ T_hor barPhi φ_hat →
        Integrable (fun p : T × Ω ↦ relUtilityReal (τ p.1).α (τ p.1).θ
          (mfWealth 𝕋 hW hW0 N τ φ_hat T_hor p)
          (mfCondGeomMeanWealth 𝕋 P mF0 hW hW0 N τ (mfSignalDrivenLift T Ω π) T_hor p))
          (𝕋.prod P) ∧
        mfObjective 𝕋 P mF0 hW hW0 N τ T_hor φ_hat (mfSignalDrivenLift T Ω π) ≤
          mfObjective 𝕋 P mF0 hW hW0 N τ T_hor (mfSignalDrivenLift T Ω π_star)
            (mfSignalDrivenLift T Ω π)) ∧
      sSup ((fun φ_hat : (ℝ≥0 × (T × Ω)) × ℝ → ℝ ↦
          mfObjective 𝕋 P mF0 hW hW0 N τ T_hor φ_hat (mfSignalDrivenLift T Ω π)) ''
          {φ_hat | IsAdmissibleMFStrategy ℱ T_hor barPhi φ_hat}) =
        mfObjective 𝕋 P mF0 hW hW0 N τ T_hor (mfSignalDrivenLift T Ω π_star)
          (mfSignalDrivenLift T Ω π) := by
  dsimp only
  have := hDrv.isProbabilityMeasure
  let ν : Measure (Ec × Ei) := lam • νc.prod νi
  let hη := hτ.measurable_η; let hζ := hτ.measurable_ζ
  let barPhi := mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf
  let f_off := mfBarPhiLeft 𝕋 ν τ hη hζ aFin aInf
  let hW := hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal false
  let hW0 := hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal true
  let mF0 : MeasurableSpace (T × Ω) :=
    (mfCommonFiltration P (B true) N (hDrv.isFilteredIndepPreBrownian.2.2.1 true)
      (fun s A hA ↦ hDrv.measurable_N_Ioc s (Set.Ioc 0 s ×ˢ (A ×ˢ Set.univ))
        (measurableSet_Ioc.prod (hA.prod MeasurableSet.univ))
        (Set.prod_mono_right (Set.subset_univ _))) T_hor).comap (Prod.snd : T × Ω → Ω)
  obtain ⟨goodT, M, c₀, hgood_m, hgood_null, hc₀_pos, hgood⟩ := exists_goodMFTypeSet hadm
  have hgood_ae : ∀ᵐ t ∂𝕋, t ∈ goodT := by rw [ae_iff]; exact hgood_null
  let π_star := mfGoodBestResponse goodT 𝕋 ν νi τ hη hζ barPhi f_off π
  have hπ_star_sig : IsSignalDrivenMFStrategy barPhi π_star :=
    isSignalDrivenMFStrategy_mfGoodBestResponse hlam hτ hadm hgood_m hc₀_pos hgood
      haFin_m hbFin_m haFin hbFin haInf hbInf hπ
  have hπ_star_ae : ∀ᵐ t ∂𝕋, π_star t = mfBestResponse 𝕋 ν νi τ hη hζ barPhi f_off π t :=
    hgood_ae.mono fun t ht ↦ by
      ext z; simp only [π_star, mfGoodBestResponse_apply, mfBestResponse_apply,
        mfGoodEnvBestResponse_of_mem ht]
  have hcond_eq := mfGeometricMeanWealth_eq_exp_condExp_log hlam hDrv T_hor τ hτ hadm
    haFin hbFin haInf hbInf hπ T_hor le_rfl
  have hobj_eq (φ_hat : (ℝ≥0 × (T × Ω)) × ℝ → ℝ)
      (hφ : IsAdmissibleMFStrategy ℱ T_hor barPhi φ_hat) :
      Integrable (fun p : T × Ω ↦ relUtilityReal (τ p.1).α (τ p.1).θ
        (mfWealth 𝕋 hW hW0 N τ φ_hat T_hor p)
        (mfCondGeomMeanWealth 𝕋 P mF0 hW hW0 N τ (mfSignalDrivenLift T Ω π) T_hor p))
        (𝕋.prod P) ∧
      mfObjective 𝕋 P mF0 hW hW0 N τ T_hor φ_hat (mfSignalDrivenLift T Ω π) =
        ∫ t : T, (∫ ω : Ω, relUtilityReal (τ t).α (τ t).θ
          (multiAgentWealth hW hW0 N (τ t) (mfSliceStrategy φ_hat t) T_hor ω)
          (mfGeometricMeanWealth 𝕋 νi τ (B true) N π T_hor ω) ∂P) ∂𝕋 := by
    obtain ⟨hint_geom, heq_geom⟩ := mfRelUtility_integrable_and_integral_eq hlam hDrv hτ hadm
      hu0_int haFin hbFin haInf hbInf hπ hφ
    have hae_u : (fun p : T × Ω ↦ relUtilityReal (τ p.1).α (τ p.1).θ
          (mfWealth 𝕋 hW hW0 N τ φ_hat T_hor p)
          (mfCondGeomMeanWealth 𝕋 P mF0 hW hW0 N τ (mfSignalDrivenLift T Ω π) T_hor p)) =ᵐ[𝕋.prod P]
        fun p : T × Ω ↦ relUtilityReal (τ p.1).α (τ p.1).θ
          (mfWealth 𝕋 hW hW0 N τ φ_hat T_hor p)
          (mfGeometricMeanWealth 𝕋 νi τ (B true) N π T_hor p.2) :=
      hcond_eq.mono fun p hp ↦ by dsimp only at hp ⊢; rw [hp]
    refine ⟨hint_geom.congr hae_u.symm, ?_⟩
    rw [mfObjective_def, integral_congr_ae hae_u, heq_geom]
  have hstar_adm := hπ_star_sig.isAdmissibleMFStrategy_lift ℱ T_hor
  obtain ⟨hint_star_prod, hobj_star⟩ := hobj_eq (mfSignalDrivenLift T Ω π_star) hstar_adm
  have hf_off_uncurry := measurable_uncurry_mfBarPhiLeft 𝕋 ν τ hη hζ haFin_m aInf
  have hstar_slice_ae : ∀ᵐ t ∂𝕋,
      ∫ ω : Ω, relUtilityReal (τ t).α (τ t).θ
        (multiAgentWealth hW hW0 N (τ t) (mfSliceStrategy (mfSignalDrivenLift T Ω π_star) t)
          T_hor ω)
        (mfGeometricMeanWealth 𝕋 νi τ (B true) N π T_hor ω) ∂P =
      mfValueFn 𝕋 ν νi τ hη hζ barPhi π t (τ t).x₀ (mfMeanX0 𝕋 τ) T_hor := by
    filter_upwards [hgood_ae, hπ_star_ae] with t ht hπt
    have ht_good := hgood t ht
    have ht' := (isGoodMFType_iff ν τ hη hζ M c₀ t).mp ht_good
    have hf_off_t : Measurable (f_off t) :=
      hf_off_uncurry.comp (measurable_const.prodMk measurable_id)
    have hf_off_mem : ∀ z ∉ insert 0 (Set.range (τ t).ζ), f_off t z ∈ barPhi t z := fun z _ ↦ by
      have hlu := mfBarPhi_Icc_of_nonempty ⟨0,
        zero_mem_mfBarPhi_of_c0 (𝕋 := 𝕋) (ν := ν) (τ := τ) (hη := hη) (hζ := hζ)
          haFin hbFin haInf hbInf hc₀_pos (ht'.2.2.2.2.2.1 z).1 (ht'.2.2.2.2.2.1 z).2⟩
      change f_off t z ∈ mfBarPhi 𝕋 ν τ hη hζ aFin bFin aInf bInf t z
      rw [mfBarPhi_eq_Icc]; exact ⟨le_rfl, hlu⟩
    have hsl_eq : mfSliceStrategy (mfSignalDrivenLift T Ω π_star) t =
        signalDrivenLift Ω (mfBestResponse 𝕋 ν νi τ hη hζ barPhi f_off π t) := by
      ext q; simp [mfSliceStrategy_apply, mfSignalDrivenLift_apply, signalDrivenLift_apply, hπt]
    rw [hsl_eq]
    exact (mfTypeObjective_bestResponse_eq_valueFn hlam hDrv hadm hc₀_pos ht_good
      haFin hbFin haInf hbInf hf_off_t hf_off_mem hπ T_hor).2
  have hV_int : Integrable
      (fun t ↦ mfValueFn 𝕋 ν νi τ hη hζ barPhi π t (τ t).x₀ (mfMeanX0 𝕋 τ) T_hor) 𝕋 := by
    obtain ⟨hint_geom_star, _⟩ := mfRelUtility_integrable_and_integral_eq hlam hDrv hτ hadm
      hu0_int haFin hbFin haInf hbInf hπ hstar_adm
    have hslice_star := mfWealth_ae_eq_multiAgentWealth (𝕋 := 𝕋) hDrv hτ hadm haFin hbFin haInf
      hbInf hstar_adm
    have hint_T := hint_geom_star.integral_prod_left
    refine hint_T.congr ?_
    filter_upwards [hslice_star, hstar_slice_ae] with t hX_eq hval_eq
    exact (integral_congr_ae (hX_eq.mono fun ω hω ↦ by rw [hω])).trans hval_eq
  have hobj_star_val : mfObjective 𝕋 P mF0 hW hW0 N τ T_hor (mfSignalDrivenLift T Ω π_star)
      (mfSignalDrivenLift T Ω π) =
      ∫ t, mfValueFn 𝕋 ν νi τ hη hζ barPhi π t (τ t).x₀ (mfMeanX0 𝕋 τ) T_hor ∂𝕋 :=
    hobj_star.trans (integral_congr_ae hstar_slice_ae)
  have h_all (φ_hat : (ℝ≥0 × (T × Ω)) × ℝ → ℝ) (hφ : IsAdmissibleMFStrategy ℱ T_hor barPhi φ_hat) :
      Integrable (fun p : T × Ω ↦ relUtilityReal (τ p.1).α (τ p.1).θ
        (mfWealth 𝕋 hW hW0 N τ φ_hat T_hor p)
        (mfCondGeomMeanWealth 𝕋 P mF0 hW hW0 N τ (mfSignalDrivenLift T Ω π) T_hor p))
        (𝕋.prod P) ∧
      mfObjective 𝕋 P mF0 hW hW0 N τ T_hor φ_hat (mfSignalDrivenLift T Ω π) ≤
        mfObjective 𝕋 P mF0 hW hW0 N τ T_hor (mfSignalDrivenLift T Ω π_star)
          (mfSignalDrivenLift T Ω π) := by
    obtain ⟨hint_φ, hobj_φ⟩ := hobj_eq φ_hat hφ
    refine ⟨hint_φ, ?_⟩
    rw [hobj_φ, hobj_star_val]
    obtain ⟨hint_geom_φ, _⟩ := mfRelUtility_integrable_and_integral_eq hlam hDrv hτ hadm
      hu0_int haFin hbFin haInf hbInf hπ hφ
    have hslice_φ := mfWealth_ae_eq_multiAgentWealth (𝕋 := 𝕋) hDrv hτ hadm haFin hbFin haInf
      hbInf hφ
    have hint_slice_T : Integrable (fun t ↦ ∫ ω : Ω, relUtilityReal (τ t).α (τ t).θ
        (multiAgentWealth hW hW0 N (τ t) (mfSliceStrategy φ_hat t) T_hor ω)
        (mfGeometricMeanWealth 𝕋 νi τ (B true) N π T_hor ω) ∂P) 𝕋 :=
      hint_geom_φ.integral_prod_left.congr
        (hslice_φ.mono fun t hX_eq ↦
          integral_congr_ae (hX_eq.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω]))
    refine integral_mono_ae hint_slice_T hV_int ?_
    filter_upwards [hgood_ae] with t ht
    exact (mfTypeObjective_integrable_and_le_valueFn hlam hDrv hadm hc₀_pos (hgood t ht)
      haFin hbFin haInf hbInf hπ (isAdmissibleTypeStrategy_mfSliceStrategy hφ t)).2
  refine ⟨π_star, hπ_star_sig, hπ_star_ae, hV_int, hobj_star_val, h_all, ?_⟩
  refine le_antisymm (csSup_le ⟨_, ⟨_, hstar_adm, rfl⟩⟩ ?_)
    (le_csSup ⟨mfObjective 𝕋 P mF0 hW hW0 N τ T_hor (mfSignalDrivenLift T Ω π_star)
      (mfSignalDrivenLift T Ω π), ?_⟩ ⟨_, hstar_adm, rfl⟩)
  · rintro _ ⟨φ_hat, hφ, rfl⟩; exact (h_all φ_hat hφ).2
  · rintro _ ⟨φ_hat, hφ, rfl⟩; exact (h_all φ_hat hφ).2

/-- **Finite-support specialization of `Theorem 3.10` (`\label{thm:mf_best_response}`,
`main.tex` L1021–1035)**:
when `HasFiniteMeasureSupport 𝕋` (`|\supp \mathbb{T}| < ∞`), no initial-utility integrability
hypothesis is needed. -/
theorem mfBestResponse_isOptimal_of_hasFiniteMeasureSupport {T Ω Ec Ei : Type*}
    [MeasurableSpace T] [mΩ : MeasurableSpace Ω] [MeasurableSpace Ec] [StandardBorelSpace Ec]
    [Nonempty Ec] [MeasurableSpace Ei] [StandardBorelSpace Ei] [Nonempty Ei]
    {𝕋 : Measure T} [IsProbabilityMeasure 𝕋] (hfin : HasFiniteMeasureSupport 𝕋) {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Bool → ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × (Ec × Ei))}
    {lam : ℝ≥0} (hlam : 0 < lam) {νc : Measure Ec} [IsProbabilityMeasure νc]
    {νi : Measure Ei} [IsProbabilityMeasure νi]
    (hDrv : HasMeanFieldDrivers P ℱ B N (lam • νc.prod νi))
    {τ : T → InvestorType (Ec × Ei)} (hτ : IsMeasurableTypeParam τ)
    (hadm : IsAdmissibleMFTypeDist 𝕋 (lam • νc.prod νi) τ hτ.measurable_η hτ.measurable_ζ)
    {aFin bFin : T → ℝ} {aInf bInf : ℝ} (haFin_m : Measurable aFin) (hbFin_m : Measurable bFin)
    (haFin : ∀ s, 0 < aFin s ∧ aFin s ≤ 1) (hbFin : ∀ s, 0 < bFin s ∧ bFin s ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1)
    {π : T → ℝ → ℝ}
    (hπ : IsSignalDrivenMFStrategy
      (mfBarPhi 𝕋 (lam • νc.prod νi) τ hτ.measurable_η hτ.measurable_ζ aFin bFin aInf bInf) π)
    (T_hor : ℝ≥0) :
    let ν := lam • νc.prod νi
    let barPhi := mfBarPhi 𝕋 ν τ hτ.measurable_η hτ.measurable_ζ aFin bFin aInf bInf
    let f_off := mfBarPhiLeft 𝕋 ν τ hτ.measurable_η hτ.measurable_ζ aFin aInf
    let hW := hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal false
    let hW0 := hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal true
    let mF0 : MeasurableSpace (T × Ω) :=
      (mfCommonFiltration P (B true) N (hDrv.isFilteredIndepPreBrownian.2.2.1 true)
        (fun s A hA ↦ hDrv.measurable_N_Ioc s (Set.Ioc 0 s ×ˢ (A ×ˢ Set.univ))
          (measurableSet_Ioc.prod (hA.prod MeasurableSet.univ))
          (Set.prod_mono_right (Set.subset_univ _))) T_hor).comap (Prod.snd : T × Ω → Ω)
    ∃ π_star : T → ℝ → ℝ,
      IsSignalDrivenMFStrategy barPhi π_star ∧
      (∀ᵐ t ∂𝕋, π_star t = mfBestResponse 𝕋 ν νi τ hτ.measurable_η hτ.measurable_ζ
        barPhi f_off π t) ∧
      Integrable (fun t ↦ mfValueFn 𝕋 ν νi τ hτ.measurable_η hτ.measurable_ζ barPhi π t
        (τ t).x₀ (mfMeanX0 𝕋 τ) T_hor) 𝕋 ∧
      mfObjective 𝕋 P mF0 hW hW0 N τ T_hor (mfSignalDrivenLift T Ω π_star)
          (mfSignalDrivenLift T Ω π) =
        ∫ t, mfValueFn 𝕋 ν νi τ hτ.measurable_η hτ.measurable_ζ barPhi π t
          (τ t).x₀ (mfMeanX0 𝕋 τ) T_hor ∂𝕋 ∧
      (∀ φ_hat : (ℝ≥0 × (T × Ω)) × ℝ → ℝ, IsAdmissibleMFStrategy ℱ T_hor barPhi φ_hat →
        Integrable (fun p : T × Ω ↦ relUtilityReal (τ p.1).α (τ p.1).θ
          (mfWealth 𝕋 hW hW0 N τ φ_hat T_hor p)
          (mfCondGeomMeanWealth 𝕋 P mF0 hW hW0 N τ (mfSignalDrivenLift T Ω π) T_hor p))
          (𝕋.prod P) ∧
        mfObjective 𝕋 P mF0 hW hW0 N τ T_hor φ_hat (mfSignalDrivenLift T Ω π) ≤
          mfObjective 𝕋 P mF0 hW hW0 N τ T_hor (mfSignalDrivenLift T Ω π_star)
            (mfSignalDrivenLift T Ω π)) ∧
      sSup ((fun φ_hat : (ℝ≥0 × (T × Ω)) × ℝ → ℝ ↦
          mfObjective 𝕋 P mF0 hW hW0 N τ T_hor φ_hat (mfSignalDrivenLift T Ω π)) ''
          {φ_hat | IsAdmissibleMFStrategy ℱ T_hor barPhi φ_hat}) =
        mfObjective 𝕋 P mF0 hW hW0 N τ T_hor (mfSignalDrivenLift T Ω π_star)
          (mfSignalDrivenLift T Ω π) :=
  mfBestResponse_isOptimal hlam hDrv hτ hadm
    (integrable_relUtilityReal_x0_of_hasFiniteMeasureSupport hfin hτ)
    haFin_m hbFin_m haFin hbFin haInf hbInf hπ T_hor

end RepresentativeOptimality

end Papers.arxiv_2503_16039

end
