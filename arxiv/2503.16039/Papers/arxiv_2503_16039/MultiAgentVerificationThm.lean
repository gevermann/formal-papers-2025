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

public import Papers.arxiv_2503_16039.MultiAgentVerificationUpper

import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.Predictable.Measure

/-!
# Multi-Agent Verification Theorem

Uniqueness of the optimal strategy and combined verification theorem (`Theorem 2.9`, `main.tex`
L431–527) in the `(n + 1)`-agent game of
arXiv:2503.16039v4 (Bank & Sedrakjan):

* `multiAgentObjective_eq_valueFn_imp_ae_eq_bestResponse`: `((timeMeasure T).prod P)`-a.e.
  uniqueness at `0` and at every active signal atom, and `(((timeMeasure T).prod P).prod ν)`-a.e.
  uniqueness along `(p, ζ^i(e))`.
* `multiAgentVerification`: combined statement matching Theorem 2.9.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_16039

open scoped Papers.arxiv_2503_16039

/-! ### 1. Perturbation-Vanishing Helper and Uniqueness at Signal Zero -/

section VerificationUniqueness

private lemma exp_pert_ae_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V_target V_pert I : Ω → ℝ} {c V₀ : ℝ} (hc : c ≠ 0)
    (hVt_int : Integrable V_target P) (hVt_eq : ∫ ω, V_target ω ∂P = V₀)
    (hVp_int : Integrable V_pert P) (hVp_le : ∫ ω, V_pert ω ∂P ≤ V₀)
    (hV_ne : ∀ ω, V_target ω ≠ 0) (hrew : V_pert =ᵐ[P] fun ω ↦ V_target ω * Real.exp (c * I ω))
    (hle : V_target ≤ᵐ[P] V_pert) : ∀ᵐ ω ∂P, I ω = 0 := by
  have hle_int : ∫ ω, V_target ω ∂P ≤ ∫ ω, V_pert ω ∂P := integral_mono_ae hVt_int hVp_int hle
  have hdiff0 : ∫ ω, (V_pert ω - V_target ω) ∂P = 0 := by
    rw [integral_sub hVp_int hVt_int, hVt_eq]; linarith
  have hae : V_pert =ᵐ[P] V_target :=
    ((integral_eq_zero_iff_of_nonneg_ae (hle.mono fun _ h ↦ sub_nonneg.mpr h)
      (hVp_int.sub hVt_int)).mp hdiff0).mono fun _ h ↦ sub_eq_zero.mp h
  filter_upwards [hae, hrew] with ω hω hr
  rw [hr] at hω
  exact (mul_eq_zero.mp ((Real.exp_eq_one_iff (c * I ω)).mp
    (mul_left_cancel₀ (hV_ne ω) (by linarith)))).resolve_left hc

private lemma zero_signal_ae_eq_of_objective_eq_valueFn {n : ℕ} {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Option (Fin (n + 1)) → ℝ≥0 → Ω → ℝ}
    {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E} [IsFiniteMeasure ν]
    (hDrv : HasMultiAgentDrivers P ℱ B N ν) {ty : Fin (n + 1) → InvestorType E}
    (hTy : IsAdmissibleTypeTuple ν ty) {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j))
    (i : Fin (n + 1)) {π : Fin (n + 1) → ℝ → ℝ}
    (hπ : ∀ j ≠ i, ∀ z ∈ insert 0 (Set.range (ty j).ζ), π j z ∈ barPhi j z)
    {T : ℝ≥0} {φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ}
    (hφ_adm : IsAdmissibleTypeStrategy ℱ T (barPhi i) φ_hat)
    (h_eq : multiAgentObjective hDrv.isFilteredIndepPreBrownian N ty T i
        (Function.update (fun j ↦ signalDrivenLift Ω (π j)) i φ_hat) =
      multiAgentValueFn ν ty barPhi π i (ty i).x₀ (peerInitialGeomMean ty i) T) :
    ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P),
      φ_hat (p, 0) = multiAgentBestResponseZero ν ty barPhi π i := by
  have hTy' := (isAdmissibleTypeTuple_iff ν ty).mp hTy
  have hfin := hTy'.2.2.2.1 i
  let S := (Set.Finite.insert 0 hfin).toFinset
  have h0S : (0 : ℝ) ∈ S := (Set.Finite.mem_toFinset _).mpr (Set.mem_insert 0 _)
  have hζS (e : E) : (ty i).ζ e ∈ S := (Set.Finite.mem_toFinset _).mpr (Or.inr ⟨e, rfl⟩)
  have hS_iff {z : ℝ} : z ∈ S ↔ z ∈ insert 0 (Set.range (ty i).ζ) := Set.Finite.mem_toFinset _
  obtain ⟨_, c_lo, f_maj, M_maj, l, u, _, _, _, hc_lo, _, hf_m, hf1, hf_int, hM_m, hM_ge1,
    hM_int, hlu, hbar, _, _, _, hG_props⟩ := multiAgentVerifyKernel_bounds hTy hPhi i hπ
  obtain ⟨hφ_meas, hφ_mem, hφ0_all⟩ := (isAdmissibleTypeStrategy_iff ℱ T (barPhi i) φ_hat).mp
    hφ_adm
  have hφ_mem' : ∀ s ≤ T, ∀ ω, ∀ z ∈ S, φ_hat ((s, ω), z) ∈ Set.Icc (l z) (u z) :=
    fun s hs ω z hz ↦ hbar z hz ▸ hφ_mem s hs ω z
  have hφ0_all' : ∀ s ω, φ_hat ((s, ω), 0) ∈ Set.Icc (l 0) (u 0) :=
    fun s ω ↦ hbar 0 h0S ▸ hφ0_all s ω
  let q : ℝ := 1 - (ty i).α
  let Δ0 (φ : ℝ) : ℝ := sSup (multiAgentHJBZeroTarget ν ty π i '' barPhi i 0) -
    multiAgentHJBZeroTarget ν ty π i φ
  have hΔ0_cont : ContinuousOn Δ0 (Set.Icc (l 0) (u 0)) :=
    continuousOn_const.sub (hbar 0 h0S ▸ continuousOn_multiAgentHJBZeroTarget_slice hTy hPhi i hπ)
  have hΔ0_nn {φ : ℝ} (hφ : φ ∈ barPhi i 0) : 0 ≤ Δ0 φ :=
    sub_nonneg.mpr (le_csSup (bddAbove_multiAgentHJBZeroTarget hTy hPhi i hπ) ⟨φ, hφ, rfl⟩)
  let drift0' (φ : ℝ) : ℝ := multiAgentVerifyDrift0 ν ty barPhi π i φ + (1 / 2 : ℝ) * q * Δ0 φ
  have hdrift0'_cont : ContinuousOn drift0' (Set.Icc (l 0) (u 0)) :=
    (continuousOn_multiAgentVerifyDrift0 ν ty barPhi π i _).add
      (continuousOn_const.mul hΔ0_cont)
  obtain ⟨K_drift, hK_nn, hdrift_bd⟩ := multiAgentHJB_drift_bounds hTy hPhi i hπ
  let V₀ := multiAgentValueFn ν ty barPhi π i (ty i).x₀ (peerInitialGeomMean ty i) T
  let A_B (ω : Ω) : ℝ := ∏ k : Option (Fin (n + 1)),
    (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal k).stochasticExp
      (fun s ω' ↦ multiAgentVerifyCLin ty i k * φ_hat ((s, ω'), 0) +
        multiAgentVerifyCConst ty π i k) T ω
  let J_N (ω : Ω) : ℝ := Real.exp (∫ p in Set.Ioc 0 T ×ˢ Set.univ,
    Real.log (multiAgentVerifyKernel ty π i ((ty i).ζ p.2)
      (φ_hat ((p.1, ω), (ty i).ζ p.2)) p.2) ∂(N ω))
  let V_target (ω : Ω) : ℝ := V₀ * Real.exp (∫ s in Set.Ioc 0 T,
    multiAgentVerifyDrift0 ν ty barPhi π i (φ_hat ((s, ω), 0)) ∂nnvolume) * A_B ω * J_N ω
  let V_pert (ω : Ω) : ℝ := V₀ * Real.exp (∫ s in Set.Ioc 0 T, drift0' (φ_hat ((s, ω), 0))
    ∂nnvolume) * A_B ω * J_N ω
  have hpert : Integrable V_pert P ∧ ∫ ω, V_pert ω ∂P ≤ V₀ := by
    rcases lt_or_gt_of_ne (ty i).α_ne_one with hlt | hgt
    · refine integral_predictableExpLevy_le_of_nonneg_rpow_lower hDrv.isFilteredIndepPreBrownian
        hDrv.ae_continuous hDrv.isPoissonRandomMeasure hDrv.measurable_N_Ioc hDrv.indep_N_restrict
        hDrv.indepFun_BN hDrv.indep_sup_BN_restrict T (ty i).ζ_meas h0S hζS hlu hφ_meas hφ_mem'
        (multiAgentVerifyCLin ty i) (multiAgentVerifyCConst ty π i) hdrift0'_cont
        (fun z _ ↦ measurable_multiAgentVerifyKernel_thm hTy'.2.2.2.1 π i z) hc_lo
        (abs_nonneg _) hf_m hf1 (hf_int 1 one_pos |>.congr (.of_forall fun _ ↦ Real.rpow_one _))
        hM_m hM_ge1 (hM_int 1 one_pos |>.congr (.of_forall fun _ ↦ Real.rpow_one _)) hG_props
        (multiAgentValueFn_nonneg_of_lt_one barPhi π i hlt T) fun ψ hψ ↦ ?_
      have hψ' : ∀ z ∈ insert 0 (Set.range (ty i).ζ), ψ z ∈ barPhi i z :=
        fun z hz ↦ hbar z (hS_iff.mpr hz) ▸ hψ z (hS_iff.mpr hz)
      obtain ⟨_, hgapz⟩ := multiAgentHJB_gap_nonneg hTy hPhi i hπ hψ'
      have heq := multiAgentVerifyDrift0_add_integral_eq hTy hPhi i hπ hψ'
      have hq_nn : 0 ≤ q := (sub_pos.mpr hlt).le
      have hd0 : 0 ≤ Δ0 (ψ 0) := hΔ0_nn (hψ' 0 (Set.mem_insert 0 _))
      have hsum_np : ∑ z ∈ activeAtomsFinset ν (ty i).ζ hfin, ν.real {e | (ty i).ζ e = z} *
          (multiAgentHJBJumpTarget ν ty π i z (ψ z) -
            sSup (multiAgentHJBJumpTarget ν ty π i z '' barPhi i z)) ≤ 0 :=
        Finset.sum_nonpos fun z hz ↦ mul_nonpos_of_nonneg_of_nonpos
          ENNReal.toReal_nonneg (sub_nonpos.mpr (sub_nonneg.mp (hgapz z hz)))
      dsimp only [drift0']; rw [add_right_comm, heq]
      have hid : (1 - (ty i).α) * (multiAgentHJBZeroTarget ν ty π i (ψ 0) -
            sSup (multiAgentHJBZeroTarget ν ty π i '' barPhi i 0) +
            ∑ z ∈ activeAtomsFinset ν (ty i).ζ hfin, ν.real {e | (ty i).ζ e = z} *
              (multiAgentHJBJumpTarget ν ty π i z (ψ z) -
                sSup (multiAgentHJBJumpTarget ν ty π i z '' barPhi i z))) +
          (1 / 2 : ℝ) * q * Δ0 (ψ 0) = -(1 / 2 : ℝ) * q * Δ0 (ψ 0) +
          q * ∑ z ∈ activeAtomsFinset ν (ty i).ζ hfin, ν.real {e | (ty i).ζ e = z} *
            (multiAgentHJBJumpTarget ν ty π i z (ψ z) -
              sSup (multiAgentHJBJumpTarget ν ty π i z '' barPhi i z)) := by
        dsimp only [q, Δ0]; ring
      rw [hid]
      nlinarith [mul_nonneg hq_nn hd0, mul_nonpos_of_nonneg_of_nonpos hq_nn hsum_np]
    · refine integral_predictableExpLevy_le_of_nonpos_rpow_lower hDrv.isFilteredIndepPreBrownian
        hDrv.ae_continuous hDrv.isPoissonRandomMeasure hDrv.measurable_N_Ioc hDrv.indep_N_restrict
        hDrv.indepFun_BN hDrv.indep_sup_BN_restrict T (ty i).ζ_meas h0S hζS hlu hφ_meas hφ_mem'
        hφ0_all' (multiAgentVerifyCLin ty i) (multiAgentVerifyCConst ty π i) hdrift0'_cont
        (fun z _ ↦ measurable_multiAgentVerifyKernel_thm hTy'.2.2.2.1 π i z) hc_lo
        (abs_nonneg _) hf_m hf1 (hf_int 1 one_pos |>.congr (.of_forall fun _ ↦ Real.rpow_one _))
        hM_m hM_ge1 hM_int hG_props (multiAgentValueFn_nonpos_of_one_lt barPhi π i hgt T) hK_nn
        fun ψ hψ ↦ ?_
      have hψ' : ∀ z ∈ insert 0 (Set.range (ty i).ζ), ψ z ∈ barPhi i z :=
        fun z hz ↦ hbar z (hS_iff.mpr hz) ▸ hψ z (hS_iff.mpr hz)
      have heq := multiAgentVerifyDrift0_add_integral_eq hTy hPhi i hπ hψ'
      obtain ⟨hgap0, hgapz⟩ := multiAgentHJB_gap_nonneg hTy hPhi i hπ hψ'
      have hmem := (hdrift_bd ψ fun z hz ↦ hbar z hz ▸ hψ z hz).2 hgt
      have h_id : drift0' (ψ 0) +
          ∫ e, (multiAgentVerifyKernel ty π i ((ty i).ζ e) (ψ ((ty i).ζ e)) e - 1) ∂ν =
          (-q) * ((1 / 2 : ℝ) * Δ0 (ψ 0) + ∑ z ∈ activeAtomsFinset ν (ty i).ζ hfin,
            ν.real {e | (ty i).ζ e = z} * (sSup (multiAgentHJBJumpTarget ν ty π i z '' barPhi i z) -
              multiAgentHJBJumpTarget ν ty π i z (ψ z))) := by
        dsimp only [drift0', Δ0, q]; rw [add_right_comm, heq]
        have hsum_neg : -(∑ z ∈ activeAtomsFinset ν (ty i).ζ hfin, ν.real {e | (ty i).ζ e = z} *
            (multiAgentHJBJumpTarget ν ty π i z (ψ z) -
              sSup (multiAgentHJBJumpTarget ν ty π i z '' barPhi i z))) =
            ∑ z ∈ activeAtomsFinset ν (ty i).ζ hfin, ν.real {e | (ty i).ζ e = z} *
              (sSup (multiAgentHJBJumpTarget ν ty π i z '' barPhi i z) -
                multiAgentHJBJumpTarget ν ty π i z (ψ z)) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        calc (1 - (ty i).α) * (multiAgentHJBZeroTarget ν ty π i (ψ 0) -
              sSup (multiAgentHJBZeroTarget ν ty π i '' barPhi i 0) +
              ∑ z ∈ activeAtomsFinset ν (ty i).ζ hfin, ν.real {e | (ty i).ζ e = z} *
                (multiAgentHJBJumpTarget ν ty π i z (ψ z) -
                  sSup (multiAgentHJBJumpTarget ν ty π i z '' barPhi i z))) +
            1 / 2 * (1 - (ty i).α) * (sSup (multiAgentHJBZeroTarget ν ty π i '' barPhi i 0) -
              multiAgentHJBZeroTarget ν ty π i (ψ 0))
            = -(1 - (ty i).α) * (1 / 2 *
                (sSup (multiAgentHJBZeroTarget ν ty π i '' barPhi i 0) -
                  multiAgentHJBZeroTarget ν ty π i (ψ 0)) +
                (-(∑ z ∈ activeAtomsFinset ν (ty i).ζ hfin, ν.real {e | (ty i).ζ e = z} *
                  (multiAgentHJBJumpTarget ν ty π i z (ψ z) -
                    sSup (multiAgentHJBJumpTarget ν ty π i z '' barPhi i z))))) := by ring
          _ = _ := by rw [hsum_neg]
      have hq_neg : 0 < -q := by dsimp only [q]; linarith
      have hsum_nn : 0 ≤ ∑ z ∈ activeAtomsFinset ν (ty i).ζ hfin, ν.real {e | (ty i).ζ e = z} *
          (sSup (multiAgentHJBJumpTarget ν ty π i z '' barPhi i z) -
            multiAgentHJBJumpTarget ν ty π i z (ψ z)) :=
        Finset.sum_nonneg fun z hz ↦ mul_nonneg ENNReal.toReal_nonneg (hgapz z hz)
      have h_le : drift0' (ψ 0) +
          ∫ e, (multiAgentVerifyKernel ty π i ((ty i).ζ e) (ψ ((ty i).ζ e)) e - 1) ∂ν ≤
          multiAgentVerifyDrift0 ν ty barPhi π i (ψ 0) +
          ∫ e, (multiAgentVerifyKernel ty π i ((ty i).ζ e) (ψ ((ty i).ζ e)) e - 1) ∂ν := by
        dsimp only [drift0']; rw [add_right_comm]
        linarith [mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (mul_nonpos_of_nonpos_of_nonneg (sub_neg.mpr hgt).le hgap0)]
      exact ⟨h_id ▸ mul_nonneg hq_neg.le (add_nonneg (mul_nonneg (by norm_num) hgap0) hsum_nn),
        h_le.trans hmem.2⟩
  have hae_rel := multiAgentRelUtility_ae_eq_expLevy hDrv hTy hPhi i hπ hφ_adm
  have hVt_int : Integrable V_target P :=
    (multiAgentObjective_integrable_and_le_valueFn hDrv hTy hPhi i hπ hφ_adm).1.congr hae_rel
  have hVt_eq : ∫ ω, V_target ω ∂P = V₀ := by
    rw [← integral_congr_ae hae_rel,
      ← multiAgentObjective_update_eq hDrv.isFilteredIndepPreBrownian, h_eq]
  let Δc (φ : ℝ) : ℝ := Δ0 (clampIcc (l 0) (u 0) φ)
  have hΔc_cont : Continuous Δc := hΔ0_cont.comp_continuous (continuous_clampIcc (l 0) (u 0))
    (clampIcc_mem (hlu 0 h0S))
  obtain ⟨x_max, _, hx_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (hlu 0 h0S)) hΔ0_cont
  have hΔc_bd (x : ℝ) : |Δc x| ≤ Δ0 x_max := by
    have hx := clampIcc_mem (hlu 0 h0S) x
    rw [abs_of_nonneg (hΔ0_nn (hbar 0 h0S ▸ hx))]; exact hx_max hx
  have hI_fin : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 T)) :=
    isFiniteMeasure_restrict.mpr (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
  have hφ_amb : Measurable φ_hat :=
    hφ_meas.mono (MeasurableSpace.prod_mono ℱ.predictable_le_prod le_rfl) le_rfl
  have hm_phi0 (ω : Ω) : Measurable fun s : ℝ≥0 ↦ φ_hat ((s, ω), 0) :=
    hφ_amb.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  let I_Δ (ω : Ω) : ℝ := ∫ s in Set.Ioc 0 T, Δ0 (φ_hat ((s, ω), 0)) ∂nnvolume
  have hI_Δ_nn (ω : Ω) : 0 ≤ I_Δ ω :=
    setIntegral_nonneg measurableSet_Ioc fun s hs ↦ hΔ0_nn (hφ_mem s hs.2 ω 0)
  have hV_pert_rew (ω : Ω) : V_pert ω = V_target ω * Real.exp ((1 / 2 : ℝ) * q * I_Δ ω) := by
    have hdrift_int : IntegrableOn (fun s ↦ multiAgentVerifyDrift0 ν ty barPhi π i
        (φ_hat ((s, ω), 0))) (Set.Ioc 0 T) nnvolume := by
      let fc (x : ℝ) := multiAgentVerifyDrift0 ν ty barPhi π i (clampIcc (l 0) (u 0) x)
      have hfc_cont : Continuous fc :=
        (continuousOn_multiAgentVerifyDrift0 ν ty barPhi π i (Set.Icc (l 0) (u 0))).comp_continuous
          (continuous_clampIcc (l 0) (u 0)) (clampIcc_mem (hlu 0 h0S))
      obtain ⟨xm, _, hxm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (hlu 0 h0S))
        (continuousOn_multiAgentVerifyDrift0 ν ty barPhi π i (Set.Icc (l 0) (u 0))).abs
      exact (integrableOn_Ioc_bound (hfc_cont.measurable.comp (hm_phi0 ω)) (fun s ↦
        hxm (clampIcc_mem (hlu 0 h0S) _)) 0 T).congr_fun (fun s hs ↦ by
          dsimp only [fc, Function.comp_apply]; rw [clampIcc_eq_self (hφ_mem' s hs.2 ω 0 h0S)])
        measurableSet_Ioc
    have hΔ_int : IntegrableOn (fun s ↦ Δ0 (φ_hat ((s, ω), 0))) (Set.Ioc 0 T) nnvolume :=
      (integrableOn_Ioc_bound (hΔc_cont.measurable.comp (hm_phi0 ω))
        (fun s ↦ hΔc_bd _) 0 T).congr_fun (fun s hs ↦ by
          dsimp only [Δc, Function.comp_apply]; rw [clampIcc_eq_self (hφ_mem' s hs.2 ω 0 h0S)])
        measurableSet_Ioc
    have hsum_int : ∫ s in Set.Ioc 0 T, drift0' (φ_hat ((s, ω), 0)) ∂nnvolume =
        (∫ s in Set.Ioc 0 T, multiAgentVerifyDrift0 ν ty barPhi π i (φ_hat ((s, ω), 0))
          ∂nnvolume) + (1 / 2 : ℝ) * q * I_Δ ω := by
      dsimp only [drift0', I_Δ]
      rw [← integral_const_mul ((1 / 2 : ℝ) * q), ← integral_add hdrift_int
        (hΔ_int.const_mul ((1 / 2 : ℝ) * q))]
    dsimp only [V_pert, V_target]; rw [hsum_int, Real.exp_add]; ring
  have hAB_pos (ω : Ω) : 0 < A_B ω := Finset.prod_pos fun k _ ↦
    (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal k).stochasticExp_pos _ T ω
  have hV_ne (ω : Ω) : V_target ω ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (multiAgentValueFn_ne_zero barPhi π i T)
      (Real.exp_pos _).ne') (hAB_pos ω).ne') (Real.exp_pos _).ne'
  have hle_pt (ω : Ω) : V_target ω ≤ V_pert ω := by
    rw [hV_pert_rew]
    rcases lt_or_gt_of_ne (ty i).α_ne_one with hlt | hgt
    · have hV_nn : 0 ≤ V_target ω := mul_nonneg (mul_nonneg (mul_nonneg
        (multiAgentValueFn_nonneg_of_lt_one barPhi π i hlt T) (Real.exp_pos _).le)
        (hAB_pos ω).le) (Real.exp_pos _).le
      exact le_mul_of_one_le_right hV_nn
        (Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num) (sub_pos.mpr hlt).le) (hI_Δ_nn ω)))
    · have hV_np : V_target ω ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (multiAgentValueFn_nonpos_of_one_lt barPhi π i hgt T)
          (Real.exp_pos _).le) (hAB_pos ω).le) (Real.exp_pos _).le
      have hexp_le : Real.exp ((1 / 2 : ℝ) * q * I_Δ ω) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
          (sub_neg.mpr hgt).le) (hI_Δ_nn ω))
      exact le_mul_of_le_one_right hV_np hexp_le
  have hae_I0 : ∀ᵐ ω ∂P, I_Δ ω = 0 :=
    exp_pert_ae_eq_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (ty i).α_ne_one.symm))
      hVt_int hVt_eq hpert.1 hpert.2 hV_ne (.of_forall hV_pert_rew) (.of_forall hle_pt)
  have htm : timeMeasure T = nnvolume.restrict (Set.Ioc 0 T) := by
    rw [timeMeasure_def, nnvolume_def]
  have : IsProbabilityMeasure P := hDrv.isProbabilityMeasure
  have : IsFiniteMeasure (timeMeasure T) := ⟨by rw [timeMeasure_univ]; exact ENNReal.coe_lt_top⟩
  have hm_Δc : Measurable fun p : ℝ≥0 × Ω ↦ Δc (φ_hat (p, 0)) :=
    hΔc_cont.measurable.comp (hφ_amb.comp (measurable_id.prodMk measurable_const))
  have hΔc_int : Integrable (fun p : ℝ≥0 × Ω ↦ Δc (φ_hat (p, 0))) ((timeMeasure T).prod P) :=
    Integrable.of_bound hm_Δc.stronglyMeasurable.aestronglyMeasurable (Δ0 x_max)
      (.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hΔc_bd _)
  have hae_I0' : ∀ᵐ ω ∂P, ∫ s, Δc (φ_hat ((s, ω), 0)) ∂(timeMeasure T) = 0 := by
    refine hae_I0.mono fun ω hω ↦ ?_; rw [htm]; dsimp only [I_Δ] at hω
    calc ∫ s in Set.Ioc 0 T, Δc (φ_hat ((s, ω), 0)) ∂nnvolume
        = ∫ s in Set.Ioc 0 T, Δ0 (φ_hat ((s, ω), 0)) ∂nnvolume :=
          setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
            dsimp only [Δc]; rw [clampIcc_eq_self (hφ_mem' s hs.2 ω 0 h0S)]
      _ = 0 := hω
  have hint_prod0 : ∫ p : ℝ≥0 × Ω, Δc (φ_hat (p, 0)) ∂((timeMeasure T).prod P) = 0 := by
    rw [integral_prod_symm _ hΔc_int]; exact integral_eq_zero_of_ae hae_I0'
  have hae_Δc0 : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), Δc (φ_hat (p, 0)) = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun p ↦ hΔ0_nn
      (hbar 0 h0S ▸ clampIcc_mem (hlu 0 h0S) _)) hΔc_int).mp hint_prod0
  have hae_Ioc : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), p.1 ∈ Set.Ioc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (by rw [htm]; exact ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hae_Δc0, hae_Ioc] with p hp0 hpI
  have hgap := multiAgentHJBZeroTarget_quad_gap hTy hPhi i hπ
    (isMaxOn_multiAgentBestResponseZero hTy hPhi i hπ)
    (multiAgentBestResponseZero_mem hTy hPhi i hπ) (hφ_mem p.1 hpI.2 p.2 0)
  have hΔ_eq0 : multiAgentHJBZeroTarget ν ty π i (multiAgentBestResponseZero ν ty barPhi π i) -
      multiAgentHJBZeroTarget ν ty π i (φ_hat (p, 0)) = 0 := by
    have hsup : multiAgentHJBZeroTarget ν ty π i (multiAgentBestResponseZero ν ty barPhi π i) =
        sSup (multiAgentHJBZeroTarget ν ty π i '' barPhi i 0) :=
      le_antisymm (le_csSup (bddAbove_multiAgentHJBZeroTarget hTy hPhi i hπ)
        ⟨_, multiAgentBestResponseZero_mem hTy hPhi i hπ, rfl⟩)
        (csSup_le (Set.Nonempty.image _ ⟨_, multiAgentBestResponseZero_mem hTy hPhi i hπ⟩)
          fun _ ⟨φ, hφ, hfl⟩ ↦ hfl ▸ isMaxOn_multiAgentBestResponseZero hTy hPhi i hπ hφ)
    dsimp only [Δc, Δ0] at hp0
    rw [clampIcc_eq_self (hφ_mem' p.1 hpI.2 p.2 0 h0S)] at hp0
    linarith
  have hc_pos : 0 < (1 / 4 : ℝ) * (ty i).α * ((ty i).σ ^ 2 + (ty i).σ₀ ^ 2) :=
    mul_pos (mul_pos (by norm_num) (ty i).α_pos)
      (by nlinarith [hTy'.1 i, sq_nonneg ((ty i).σ - (ty i).σ₀)])
  have hsq_le : (φ_hat (p, 0) - multiAgentBestResponseZero ν ty barPhi π i) ^ 2 ≤ 0 := by
    nlinarith [sq_nonneg (φ_hat (p, 0) - multiAgentBestResponseZero ν ty barPhi π i)]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _)))

/-! ### 2. Uniqueness at Active Nonzero Atoms and Combined Verification Theorem -/

private lemma measurable_of_predictable_theta {Ω E : Type*} [MeasurableSpace E]
    (mPred : MeasurableSpace (ℝ≥0 × Ω)) {ζ : E → ℝ} (hζ : Measurable ζ)
    {φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ}
    (hφ : @Measurable _ _ (mPred.prod inferInstance) inferInstance φ_hat)
    {θ : ℝ → ℝ → ℝ} (hθ : Measurable (Function.uncurry θ)) :
    @Measurable ((ℝ≥0 × Ω) × E) ℝ≥0∞ (mPred.prod inferInstance) inferInstance
      fun r ↦ ENNReal.ofReal |Real.log (θ (ζ r.2) (φ_hat (r.1, ζ r.2)))| := by
  let : MeasurableSpace (ℝ≥0 × Ω) := mPred
  exact ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp Real.measurable_log).comp
    (hθ.comp ((hζ.comp measurable_snd).prodMk
      (hφ.comp (measurable_fst.prodMk (hζ.comp measurable_snd))))))

private lemma activeAtom_ae_eq_of_objective_eq_valueFn {n : ℕ} {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Option (Fin (n + 1)) → ℝ≥0 → Ω → ℝ}
    {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E} [IsFiniteMeasure ν]
    (hDrv : HasMultiAgentDrivers P ℱ B N ν) {ty : Fin (n + 1) → InvestorType E}
    (hTy : IsAdmissibleTypeTuple ν ty) {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j))
    (i : Fin (n + 1)) {π : Fin (n + 1) → ℝ → ℝ}
    (hπ : ∀ j ≠ i, ∀ z ∈ insert 0 (Set.range (ty j).ζ), π j z ∈ barPhi j z)
    {T : ℝ≥0} {φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ}
    (hφ_adm : IsAdmissibleTypeStrategy ℱ T (barPhi i) φ_hat)
    (h_eq : multiAgentObjective hDrv.isFilteredIndepPreBrownian N ty T i
        (Function.update (fun j ↦ signalDrivenLift Ω (π j)) i φ_hat) =
      multiAgentValueFn ν ty barPhi π i (ty i).x₀ (peerInitialGeomMean ty i) T)
    {z₀ : ℝ}
    (hz₀ : z₀ ∈ activeAtomsFinset ν (ty i).ζ
      (((isAdmissibleTypeTuple_iff ν ty).mp hTy).2.2.2.1 i)) :
    ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P),
      φ_hat (p, z₀) = multiAgentBestResponseNonzero ν ty barPhi π i z₀ := by
  classical
  have hTy' := (isAdmissibleTypeTuple_iff ν ty).mp hTy
  have hfin := hTy'.2.2.2.1 i
  obtain ⟨hz₀_rg, hz₀_ne, hz₀_pos⟩ := mem_activeAtomsFinset.mp hz₀
  let S := (Set.Finite.insert 0 hfin).toFinset
  have h0S : (0 : ℝ) ∈ S := (Set.Finite.mem_toFinset _).mpr (Set.mem_insert 0 _)
  have hζS (e : E) : (ty i).ζ e ∈ S := (Set.Finite.mem_toFinset _).mpr (Or.inr ⟨e, rfl⟩)
  have hz₀S : z₀ ∈ S := (Set.Finite.mem_toFinset _).mpr (Or.inr hz₀_rg)
  have hS_iff {z : ℝ} : z ∈ S ↔ z ∈ insert 0 (Set.range (ty i).ζ) := Set.Finite.mem_toFinset _
  obtain ⟨_, c_lo, f_maj, M_maj, l, u, Bad, _, _, hc_lo, _, hf_m, hf1, hf_int, hM_m, hM_ge1,
    hM_int, hlu, hbar, hBad_m, hBad0, hBad, _⟩ := multiAgentVerifyKernel_bounds hTy hPhi i hπ
  obtain ⟨hφ_meas, hφ_mem, hφ0_all⟩ := (isAdmissibleTypeStrategy_iff ℱ T (barPhi i) φ_hat).mp
    hφ_adm
  have hφ_mem' : ∀ s ≤ T, ∀ ω, ∀ z ∈ S, φ_hat ((s, ω), z) ∈ Set.Icc (l z) (u z) :=
    fun s hs ω z hz ↦ hbar z hz ▸ hφ_mem s hs ω z
  have hφ0_all' : ∀ s ω, φ_hat ((s, ω), 0) ∈ Set.Icc (l 0) (u 0) :=
    fun s ω ↦ hbar 0 h0S ▸ hφ0_all s ω
  let K := signalKernel ν (ty i).η (ty i).ζ (ty i).η_meas (ty i).ζ_meas
  have hM1_int : Integrable M_maj ν := (hM_int 1 one_pos).congr (.of_forall fun _ ↦ Real.rpow_one _)
  have hMK_int : Integrable M_maj (K z₀) :=
    zero_signalKernel_int ν (ty i).η_meas (ty i).ζ_meas hz₀_ne hz₀_pos hM1_int
  let I_bd : ℝ := (∫ e, M_maj e ∂(K z₀)) + 1
  have hI_bd_ge1 : 1 ≤ I_bd := le_add_of_nonneg_left
    (integral_nonneg fun e ↦ zero_le_one.trans (hM_ge1 e))
  let Δz (φ : ℝ) : ℝ := sSup (multiAgentHJBJumpTarget ν ty π i z₀ '' barPhi i z₀) -
    multiAgentHJBJumpTarget ν ty π i z₀ (clampIcc (l z₀) (u z₀) φ)
  have hΔz_slice : ContinuousOn (multiAgentHJBJumpTarget ν ty π i z₀) (Set.Icc (l z₀) (u z₀)) :=
    hbar z₀ hz₀S ▸ continuousOn_multiAgentHJBJumpTarget_slice hTy hPhi i hz₀_rg hz₀_ne hz₀_pos hπ
  have hΔz_cont : Continuous Δz := continuous_const.sub
    (hΔz_slice.comp_continuous (continuous_clampIcc (l z₀) (u z₀)) (clampIcc_mem (hlu z₀ hz₀S)))
  have hΔz_nn (φ : ℝ) : 0 ≤ Δz φ := sub_nonneg.mpr (le_csSup
    (bddAbove_multiAgentHJBJumpTarget hTy hPhi i hz₀_rg hz₀_ne hz₀_pos hπ)
    ⟨clampIcc (l z₀) (u z₀) φ, hbar z₀ hz₀S ▸ clampIcc_mem (hlu z₀ hz₀S) φ, rfl⟩)
  obtain ⟨φz_max, _, hφz_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (hlu z₀ hz₀S))
    hΔz_cont.continuousOn
  let Dz : ℝ := Δz φz_max
  have hDz_nn : 0 ≤ Dz := hΔz_nn φz_max
  have hΔz_le_Dz (φ : ℝ) : Δz φ ≤ Dz := by
    have hle : Δz (clampIcc (l z₀) (u z₀) φ) ≤ Δz φz_max :=
      hφz_max (clampIcc_mem (hlu z₀ hz₀S) φ)
    dsimp only [Δz] at hle ⊢
    rwa [clampIcc_eq_self (clampIcc_mem (hlu z₀ hz₀S) φ)] at hle
  let q : ℝ := 1 - (ty i).α
  let C_den : ℝ := 2 * (I_bd + |q| * Dz + 1)
  have hC_den_pos : 0 < C_den := by positivity
  let θ (z φ : ℝ) : ℝ := if z = z₀ then
    if q > 0 then 1 + (q * Δz φ) / (2 * I_bd) else 1 - ((-q) * Δz φ) / C_den
    else 1
  have hθ_meas (z : ℝ) : Measurable (θ z) := by
    by_cases hz : z = z₀
    · simp only [θ, hz, ↓reduceIte]; split_ifs
      · exact (continuous_const.add ((continuous_const.mul hΔz_cont).div_const _)).measurable
      · exact (continuous_const.sub ((continuous_const.mul hΔz_cont).div_const _)).measurable
    · simp only [θ, hz, ↓reduceIte]; exact measurable_const
  have hθ_cont (z : ℝ) : Continuous (θ z) := by
    by_cases hz : z = z₀
    · simp only [θ, hz, ↓reduceIte]; split_ifs
      · exact continuous_const.add ((continuous_const.mul hΔz_cont).div_const _)
      · exact continuous_const.sub ((continuous_const.mul hΔz_cont).div_const _)
    · simp only [θ, hz, ↓reduceIte]; exact continuous_const
  let G' (z φ : ℝ) (e : E) : ℝ := θ z φ * multiAgentVerifyKernel ty π i z φ e
  have hG'_meas (z : ℝ) (_ : z ∈ S) : Measurable (Function.uncurry (G' z)) :=
    ((hθ_meas z).comp measurable_fst).mul (measurable_multiAgentVerifyKernel_thm hTy'.2.2.2.1 π i z)
  let C_hi : ℝ := max 1 (1 + |q| * Dz / (2 * I_bd))
  let c_lo' : ℝ := (1 / 2 : ℝ) * c_lo
  let M_maj' (e : E) : ℝ := C_hi * M_maj e
  have hc'_pos : 0 < c_lo' := mul_pos (by norm_num) hc_lo
  have hChi_ge1 : 1 ≤ C_hi := le_max_left _ _
  have hM'_meas : Measurable M_maj' := measurable_const.mul hM_m
  have hM'_ge1 (e : E) : 1 ≤ M_maj' e := by have := hM_ge1 e; nlinarith [hChi_ge1]
  have hM'_int (p : ℝ) (hp : 0 < p) : Integrable (fun e ↦ (M_maj' e) ^ p) ν :=
    ((hM_int p hp).const_mul (C_hi ^ p)).congr (.of_forall fun e ↦ by
      dsimp only [M_maj']; rw [Real.mul_rpow (zero_le_one.trans hChi_ge1)
        (zero_le_one.trans (hM_ge1 e))])
  have hθ_bds (z φ : ℝ) : (1 / 2 : ℝ) ≤ θ z φ ∧ θ z φ ≤ C_hi ∧
      (0 < q → 1 ≤ θ z φ) ∧ (q < 0 → θ z φ ≤ 1) := by
    by_cases hz : z = z₀
    · simp only [θ, hz, ↓reduceIte]; split_ifs with hq
      · have hnum_nn : 0 ≤ q * Δz φ / (2 * I_bd) :=
          div_nonneg (mul_nonneg hq.le (hΔz_nn φ)) (by positivity)
        have hnum_le : q * Δz φ / (2 * I_bd) ≤ |q| * Dz / (2 * I_bd) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          rw [abs_of_pos hq]; exact mul_le_mul_of_nonneg_left (hΔz_le_Dz φ) hq.le
        exact ⟨by linarith, (by linarith : 1 + q * Δz φ / (2 * I_bd) ≤
          1 + |q| * Dz / (2 * I_bd)).trans (le_max_right _ _), fun _ ↦ by linarith,
          fun hlt ↦ absurd hq hlt.not_gt⟩
      · have hq_le : q ≤ 0 := not_lt.mp hq
        have hfrac_nn : 0 ≤ (-q) * Δz φ / C_den :=
          div_nonneg (mul_nonneg (neg_nonneg.mpr hq_le) (hΔz_nn φ)) hC_den_pos.le
        have hfrac_le : (-q) * Δz φ / C_den ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hC_den_pos (by norm_num : (0 : ℝ) < 2)]
          have h1 : (-q) * Δz φ ≤ |q| * Dz := by
            rw [abs_of_nonpos hq_le]; exact mul_le_mul_of_nonneg_left (hΔz_le_Dz φ)
              (neg_nonneg.mpr hq_le)
          dsimp only [C_den]; linarith [hI_bd_ge1]
        exact ⟨by linarith, (by linarith : 1 - (-q) * Δz φ / C_den ≤ 1).trans hChi_ge1,
          fun hgt ↦ absurd hgt hq, fun _ ↦ by linarith⟩
    · simp only [θ, hz, ↓reduceIte]
      exact ⟨by norm_num, hChi_ge1, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  have hBad_ae : ∀ᵐ e ∂ν, e ∉ Bad := ae_iff.mpr (by simpa using hBad0)
  have hG'_props : ∀ z ∈ S, ∀ᵐ e ∂ν,
      (∀ φ ∈ Set.Icc (l z) (u z), c_lo' * (f_maj e) ^ (-|1 - (ty i).α|) ≤ G' z φ e ∧
        G' z φ e ≤ M_maj' e) ∧ ContinuousOn (fun φ ↦ G' z φ e) (Set.Icc (l z) (u z)) := by
    intro z hz
    filter_upwards [hBad_ae] with e he
    obtain ⟨hbd, hcont⟩ := hBad e he z (hS_iff.mp hz)
    refine ⟨fun φ hφ ↦ ?_, (hθ_cont z).continuousOn.mul (hbar z hz ▸ hcont)⟩
    obtain ⟨hlo, hhi⟩ := hbd φ (hbar z hz ▸ hφ)
    have hG_nn : 0 ≤ multiAgentVerifyKernel ty π i z φ e :=
      (mul_pos hc_lo (Real.rpow_pos_of_pos (zero_lt_one.trans_le (hf1 e)) _)).le.trans hlo
    obtain ⟨hθ_lo, hθ_hi, _⟩ := hθ_bds z φ
    dsimp only [G', c_lo', M_maj']
    refine ⟨?_, mul_le_mul hθ_hi hhi hG_nn (zero_le_one.trans hChi_ge1)⟩
    rw [mul_assoc]
    exact mul_le_mul hθ_lo hlo (mul_nonneg hc_lo.le
      (Real.rpow_nonneg (zero_le_one.trans (hf1 e)) _))
      ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hθ_lo)
  obtain ⟨K_drift, hK_nn, hdrift_bd⟩ := multiAgentHJB_drift_bounds hTy hPhi i hπ
  have hdiff_kern_eq (ψ : ℝ → ℝ) (hψ : ∀ z ∈ S, ψ z ∈ Set.Icc (l z) (u z)) :
      ∫ e, (G' ((ty i).ζ e) (ψ ((ty i).ζ e)) e -
          multiAgentVerifyKernel ty π i ((ty i).ζ e) (ψ ((ty i).ζ e)) e) ∂ν =
        ν.real {e | (ty i).ζ e = z₀} * (θ z₀ (ψ z₀) - 1) *
          ∫ e, multiAgentVerifyKernel ty π i z₀ (ψ z₀) e ∂(K z₀) := by
    have hG_ae : ∀ᵐ e ∂ν,
        0 ≤ multiAgentVerifyKernel ty π i ((ty i).ζ e) (ψ ((ty i).ζ e)) e ∧
        multiAgentVerifyKernel ty π i ((ty i).ζ e) (ψ ((ty i).ζ e)) e ≤ M_maj e := by
      filter_upwards [hBad_ae] with e he
      have hz := hζS e
      obtain ⟨hlo, hhi⟩ := (hBad e he _ (hS_iff.mp hz)).1 _ (hbar _ hz ▸ hψ _ hz)
      exact ⟨(mul_pos hc_lo (Real.rpow_pos_of_pos (zero_lt_one.trans_le (hf1 e)) _)).le.trans hlo,
        hhi⟩
    have hprod_int : Integrable (fun e ↦ (θ ((ty i).ζ e) (ψ ((ty i).ζ e)) - 1) *
        multiAgentVerifyKernel ty π i ((ty i).ζ e) (ψ ((ty i).ζ e)) e) ν :=
      (hM1_int.const_mul (C_hi + 1)).mono'
        ((((measurable_comp_of_finite_range (ty i).ζ_meas hfin
          (fun z ↦ θ z (ψ z))).sub measurable_const).mul
          (measurable_jump_kernel_comp_thm (ty i).ζ_meas hζS
            (fun z _ ↦ measurable_multiAgentVerifyKernel_thm hTy'.2.2.2.1 π i z) ψ))
          |>.stronglyMeasurable.aestronglyMeasurable)
        (hG_ae.mono fun e ⟨h0, hM⟩ ↦ by
          obtain ⟨hθ_lo, hθ_hi, _⟩ := hθ_bds ((ty i).ζ e) (ψ ((ty i).ζ e))
          rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg h0]
          exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) hM h0 (by linarith))
    have h_ind_eq : (fun e ↦ G' ((ty i).ζ e) (ψ ((ty i).ζ e)) e -
          multiAgentVerifyKernel ty π i ((ty i).ζ e) (ψ ((ty i).ζ e)) e) =
        {e | (ty i).ζ e ≠ 0}.indicator fun e ↦ (θ ((ty i).ζ e) (ψ ((ty i).ζ e)) - 1) *
          multiAgentVerifyKernel ty π i ((ty i).ζ e) (ψ ((ty i).ζ e)) e := by
      ext e; dsimp only [G']
      by_cases h0 : (ty i).ζ e = 0
      · have hne : (ty i).ζ e ≠ z₀ := h0 ▸ hz₀_ne.symm
        have hnm : e ∉ ({e | (ty i).ζ e ≠ 0} : Set E) := by simp [h0]
        rw [Set.indicator_of_notMem hnm]
        dsimp only [θ]
        simp only [hne, ↓reduceIte, one_mul, sub_self]
      · have hm : e ∈ ({e | (ty i).ζ e ≠ 0} : Set E) := h0
        simp only [Set.indicator_of_mem hm]; ring
    have h_nz_meas : MeasurableSet ({e | (ty i).ζ e ≠ 0} : Set E) :=
      ((ty i).ζ_meas (measurableSet_singleton 0)).compl
    rw [h_ind_eq, integral_indicator h_nz_meas,
      setIntegral_zeta_ne_zero_eq_sum ν (ty i).η_meas (ty i).ζ_meas hfin hprod_int,
      Finset.sum_eq_single z₀]
    · have hfib : K z₀ {e | (ty i).ζ e = z₀}ᶜ = 0 := by
        have hu := signalKernel_fiber_eq_one_of_pos ν (ty i).η (ty i).ζ (ty i).η_meas (ty i).ζ_meas
          hz₀_ne hz₀_pos
        have hum : K z₀ Set.univ = 1 := measure_univ
        have hs : MeasurableSet {e | (ty i).ζ e = z₀} :=
          (ty i).ζ_meas (measurableSet_singleton z₀)
        rw [← Set.union_compl_self {e | (ty i).ζ e = z₀},
          measure_union disjoint_compl_right hs.compl, hu] at hum
        exact nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp
          (by simpa using hum.le))
      have hae_z : ∀ᵐ e ∂(K z₀), (ty i).ζ e = z₀ := ae_iff.mpr hfib
      rw [mul_assoc]; congr 1; rw [← integral_const_mul]
      exact integral_congr_ae (hae_z.mono fun e he ↦ by simp [he])
    · intro z hz_act hzne
      obtain ⟨_, hz_ne0, hz_pos⟩ := mem_activeAtomsFinset.mp hz_act
      have hfib : K z {e | (ty i).ζ e = z}ᶜ = 0 := by
        have hu := signalKernel_fiber_eq_one_of_pos ν (ty i).η (ty i).ζ (ty i).η_meas (ty i).ζ_meas
          hz_ne0 hz_pos
        have hum : K z Set.univ = 1 := measure_univ
        have hs : MeasurableSet {e | (ty i).ζ e = z} :=
          (ty i).ζ_meas (measurableSet_singleton z)
        rw [← Set.union_compl_self {e | (ty i).ζ e = z},
          measure_union disjoint_compl_right hs.compl, hu] at hum
        exact nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp
          (by simpa using hum.le))
      have hae_z : ∀ᵐ e ∂(K z), (ty i).ζ e = z := ae_iff.mpr hfib
      have hzero : (fun e ↦ (θ ((ty i).ζ e) (ψ ((ty i).ζ e)) - 1) *
          multiAgentVerifyKernel ty π i ((ty i).ζ e) (ψ ((ty i).ζ e)) e) =ᵐ[K z] 0 := by
        filter_upwards [hae_z] with e he
        have hne' : (ty i).ζ e ≠ z₀ := he ▸ hzne
        dsimp only [θ]
        simp only [hne', ↓reduceIte, sub_self, zero_mul, Pi.zero_apply]
      rw [integral_eq_zero_of_ae hzero, mul_zero]
    · intro habs; exact absurd hz₀ habs
  have hGK_le (ψ : ℝ → ℝ) (hψ : ∀ z ∈ S, ψ z ∈ Set.Icc (l z) (u z)) :
      0 ≤ (∫ e, multiAgentVerifyKernel ty π i z₀ (ψ z₀) e ∂(K z₀)) ∧
      (∫ e, multiAgentVerifyKernel ty π i z₀ (ψ z₀) e ∂(K z₀)) ≤ I_bd := by
    have hBadK : K z₀ Bad = 0 := zero_signalKernel_null ν (ty i).η_meas (ty i).ζ_meas hz₀_ne
      hz₀_pos hBad0
    have hBad_aeK : ∀ᵐ e ∂(K z₀), e ∉ Bad := ae_iff.mpr (by simpa using hBadK)
    have haeK : ∀ᵐ e ∂(K z₀), 0 ≤ multiAgentVerifyKernel ty π i z₀ (ψ z₀) e ∧
        multiAgentVerifyKernel ty π i z₀ (ψ z₀) e ≤ M_maj e := by
      filter_upwards [hBad_aeK] with e he
      obtain ⟨hlo, hhi⟩ := (hBad e he z₀ (hS_iff.mp hz₀S)).1 _ (hbar z₀ hz₀S ▸ hψ z₀ hz₀S)
      exact ⟨(mul_pos hc_lo (Real.rpow_pos_of_pos (zero_lt_one.trans_le (hf1 e)) _)).le.trans hlo,
        hhi⟩
    have hm_Kz : Measurable (multiAgentVerifyKernel ty π i z₀ (ψ z₀)) :=
      (measurable_multiAgentVerifyKernel_thm hTy'.2.2.2.1 π i z₀).comp
        (measurable_const.prodMk measurable_id)
    have hint_Kz : Integrable (multiAgentVerifyKernel ty π i z₀ (ψ z₀)) (K z₀) :=
      hMK_int.mono' hm_Kz.stronglyMeasurable.aestronglyMeasurable
        (haeK.mono fun e ⟨h0, hM⟩ ↦ by rw [Real.norm_of_nonneg h0]; exact hM)
    refine ⟨integral_nonneg_of_ae (haeK.mono fun _ h ↦ h.1), ?_⟩
    exact (integral_mono_ae hint_Kz hMK_int (haeK.mono fun _ h ↦ h.2)).trans
      (le_add_of_nonneg_right zero_le_one)
  have hG'_sub_int (ψ : ℝ → ℝ) (hψ : ∀ z ∈ S, ψ z ∈ Set.Icc (l z) (u z)) :
      Integrable (fun e ↦ multiAgentVerifyKernel ty π i ((ty i).ζ e) (ψ ((ty i).ζ e)) e - 1) ν ∧
      Integrable (fun e ↦ G' ((ty i).ζ e) (ψ ((ty i).ζ e)) e -
          multiAgentVerifyKernel ty π i ((ty i).ζ e) (ψ ((ty i).ζ e)) e) ν := by
    have hae1 : ∀ᵐ e ∂ν,
        0 ≤ multiAgentVerifyKernel ty π i ((ty i).ζ e) (ψ ((ty i).ζ e)) e ∧
        multiAgentVerifyKernel ty π i ((ty i).ζ e) (ψ ((ty i).ζ e)) e ≤ M_maj e := by
      filter_upwards [hBad_ae] with e he
      obtain ⟨hlo, hhi⟩ := (hBad e he _ (hS_iff.mp (hζS e))).1 _ (hbar _ (hζS e) ▸ hψ _ (hζS e))
      exact ⟨(mul_pos hc_lo (Real.rpow_pos_of_pos (zero_lt_one.trans_le (hf1 e)) _)).le.trans hlo,
        hhi⟩
    have hmG := measurable_jump_kernel_comp_thm (ty i).ζ_meas hζS
      (fun z _ ↦ measurable_multiAgentVerifyKernel_thm hTy'.2.2.2.1 π i z) ψ
    have h1 := (hM1_int.add (integrable_const (1 : ℝ))).mono'
      (hmG.sub (measurable_const (a := (1 : ℝ)))).stronglyMeasurable.aestronglyMeasurable
      (hae1.mono fun e ⟨h0, hM⟩ ↦ by
        dsimp only [Pi.sub_apply, Pi.add_apply]
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [hM_ge1 e], by linarith⟩)
    have hmG' := measurable_jump_kernel_comp_thm (ty i).ζ_meas hζS hG'_meas ψ
    have h2 := (hM1_int.const_mul (C_hi + 1)).mono'
      (hmG'.sub hmG).stronglyMeasurable.aestronglyMeasurable (hae1.mono fun e ⟨h0, hM⟩ ↦ by
        obtain ⟨hθ_lo, hθ_hi, _⟩ := hθ_bds ((ty i).ζ e) (ψ ((ty i).ζ e))
        dsimp only [Pi.sub_apply, G']
        rw [show θ ((ty i).ζ e) (ψ ((ty i).ζ e)) *
          multiAgentVerifyKernel ty π i ((ty i).ζ e) (ψ ((ty i).ζ e)) e -
          multiAgentVerifyKernel ty π i ((ty i).ζ e) (ψ ((ty i).ζ e)) e =
          (θ ((ty i).ζ e) (ψ ((ty i).ζ e)) - 1) *
          multiAgentVerifyKernel ty π i ((ty i).ζ e) (ψ ((ty i).ζ e)) e by ring,
          norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg h0]
        exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) hM h0 (by linarith))
    exact ⟨h1, h2⟩
  let V₀ := multiAgentValueFn ν ty barPhi π i (ty i).x₀ (peerInitialGeomMean ty i) T
  let A_B (ω : Ω) : ℝ := ∏ k : Option (Fin (n + 1)),
    (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal k).stochasticExp
      (fun s ω' ↦ multiAgentVerifyCLin ty i k * φ_hat ((s, ω'), 0) +
        multiAgentVerifyCConst ty π i k) T ω
  let V_target (ω : Ω) : ℝ := V₀ * Real.exp (∫ s in Set.Ioc 0 T,
    multiAgentVerifyDrift0 ν ty barPhi π i (φ_hat ((s, ω), 0)) ∂nnvolume) * A_B ω *
    Real.exp (∫ p in Set.Ioc 0 T ×ˢ Set.univ,
      Real.log (multiAgentVerifyKernel ty π i ((ty i).ζ p.2)
        (φ_hat ((p.1, ω), (ty i).ζ p.2)) p.2) ∂(N ω))
  let V_pert (ω : Ω) : ℝ := V₀ * Real.exp (∫ s in Set.Ioc 0 T,
    multiAgentVerifyDrift0 ν ty barPhi π i (φ_hat ((s, ω), 0)) ∂nnvolume) * A_B ω *
    Real.exp (∫ p in Set.Ioc 0 T ×ˢ Set.univ,
      Real.log (G' ((ty i).ζ p.2) (φ_hat ((p.1, ω), (ty i).ζ p.2)) p.2) ∂(N ω))
  have hpert : Integrable V_pert P ∧ ∫ ω, V_pert ω ∂P ≤ V₀ := by
    have hdrift0_cont := continuousOn_multiAgentVerifyDrift0 ν ty barPhi π i (Set.Icc (l 0) (u 0))
    rcases lt_or_gt_of_ne (ty i).α_ne_one with hlt | hgt
    · refine integral_predictableExpLevy_le_of_nonneg_rpow_lower hDrv.isFilteredIndepPreBrownian
        hDrv.ae_continuous hDrv.isPoissonRandomMeasure hDrv.measurable_N_Ioc hDrv.indep_N_restrict
        hDrv.indepFun_BN hDrv.indep_sup_BN_restrict T (ty i).ζ_meas h0S hζS hlu hφ_meas hφ_mem'
        (multiAgentVerifyCLin ty i) (multiAgentVerifyCConst ty π i) hdrift0_cont hG'_meas hc'_pos
        (abs_nonneg _) hf_m hf1 (hf_int 1 one_pos |>.congr (.of_forall fun _ ↦ Real.rpow_one _))
        hM'_meas hM'_ge1 (hM'_int 1 one_pos |>.congr (.of_forall fun _ ↦ Real.rpow_one _))
        hG'_props (multiAgentValueFn_nonneg_of_lt_one barPhi π i hlt T) fun ψ hψ ↦ ?_
      have hψ' : ∀ z ∈ insert 0 (Set.range (ty i).ζ), ψ z ∈ barPhi i z :=
        fun z hz ↦ hbar z (hS_iff.mpr hz) ▸ hψ z (hS_iff.mpr hz)
      have hsplit_int := hG'_sub_int ψ hψ
      have hint_rew : ∫ e, (G' ((ty i).ζ e) (ψ ((ty i).ζ e)) e - 1) ∂ν =
          (∫ e, (multiAgentVerifyKernel ty π i ((ty i).ζ e) (ψ ((ty i).ζ e)) e - 1) ∂ν) +
          ∫ e, (G' ((ty i).ζ e) (ψ ((ty i).ζ e)) e -
            multiAgentVerifyKernel ty π i ((ty i).ζ e) (ψ ((ty i).ζ e)) e) ∂ν := by
        rw [← integral_add hsplit_int.1 hsplit_int.2]
        exact integral_congr_ae (.of_forall fun e ↦ by ring)
      rw [hint_rew, hdiff_kern_eq ψ hψ, ← add_assoc,
        multiAgentVerifyDrift0_add_integral_eq hTy hPhi i hπ hψ']
      have hq_pos : 0 < q := sub_pos.mpr hlt
      obtain ⟨hgap0, hgapz⟩ := multiAgentHJB_gap_nonneg hTy hPhi i hπ hψ'
      obtain ⟨_, hGK_le⟩ := hGK_le ψ hψ
      have hθ_val : θ z₀ (ψ z₀) - 1 = (q * Δz (ψ z₀)) / (2 * I_bd) := by
        dsimp only [θ]; simp only [↓reduceIte]; split_ifs with hq
        · ring
        · exact absurd hq_pos hq
      have hΔ_self : Δz (ψ z₀) = sSup (multiAgentHJBJumpTarget ν ty π i z₀ '' barPhi i z₀) -
          multiAgentHJBJumpTarget ν ty π i z₀ (ψ z₀) := by
        dsimp only [Δz]; rw [clampIcc_eq_self (hψ z₀ hz₀S)]
      have hz₀_term : ν.real {e | (ty i).ζ e = z₀} * (θ z₀ (ψ z₀) - 1) *
          (∫ e, multiAgentVerifyKernel ty π i z₀ (ψ z₀) e ∂(K z₀)) ≤
          (1 / 2 : ℝ) * q * ν.real {e | (ty i).ζ e = z₀} * Δz (ψ z₀) := by
        rw [hθ_val]
        have h1 : (q * Δz (ψ z₀)) / (2 * I_bd) *
            (∫ e, multiAgentVerifyKernel ty π i z₀ (ψ z₀) e ∂(K z₀)) ≤
            (1 / 2 : ℝ) * q * Δz (ψ z₀) := by
          rw [show (q * Δz (ψ z₀)) / (2 * I_bd) *
              (∫ e, multiAgentVerifyKernel ty π i z₀ (ψ z₀) e ∂(K z₀)) =
              ((1 / 2 : ℝ) * q * Δz (ψ z₀)) *
              ((∫ e, multiAgentVerifyKernel ty π i z₀ (ψ z₀) e ∂(K z₀)) / I_bd) by ring]
          exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by norm_num) hq_pos.le) (hΔz_nn _))
            ((div_le_one (zero_lt_one.trans_le hI_bd_ge1)).mpr hGK_le)
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left h1 measureReal_nonneg).trans_eq (by ring)
      have hsingle := Finset.single_le_sum (f := fun z ↦ ν.real {e | (ty i).ζ e = z} *
          (sSup (multiAgentHJBJumpTarget ν ty π i z '' barPhi i z) -
            multiAgentHJBJumpTarget ν ty π i z (ψ z)))
        (fun z hz ↦ mul_nonneg ENNReal.toReal_nonneg (hgapz z hz)) hz₀
      have hneg_rew : q * ((multiAgentHJBZeroTarget ν ty π i (ψ 0) -
            sSup (multiAgentHJBZeroTarget ν ty π i '' barPhi i 0)) +
            ∑ z ∈ activeAtomsFinset ν (ty i).ζ hfin, ν.real {e | (ty i).ζ e = z} *
              (multiAgentHJBJumpTarget ν ty π i z (ψ z) -
                sSup (multiAgentHJBJumpTarget ν ty π i z '' barPhi i z))) =
          -q * ((sSup (multiAgentHJBZeroTarget ν ty π i '' barPhi i 0) -
            multiAgentHJBZeroTarget ν ty π i (ψ 0)) +
            ∑ z ∈ activeAtomsFinset ν (ty i).ζ hfin, ν.real {e | (ty i).ζ e = z} *
              (sSup (multiAgentHJBJumpTarget ν ty π i z '' barPhi i z) -
                multiAgentHJBJumpTarget ν ty π i z (ψ z))) := by
        rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [← hΔ_self] at hsingle
      have hhalf : (1 / 2 : ℝ) * q * (ν.real {e | (ty i).ζ e = z₀} * Δz (ψ z₀)) ≤
          q * ((sSup (multiAgentHJBZeroTarget ν ty π i '' barPhi i 0) -
            multiAgentHJBZeroTarget ν ty π i (ψ 0)) +
            ∑ z ∈ activeAtomsFinset ν (ty i).ζ hfin, ν.real {e | (ty i).ζ e = z} *
              (sSup (multiAgentHJBJumpTarget ν ty π i z '' barPhi i z) -
                multiAgentHJBJumpTarget ν ty π i z (ψ z))) := by
        calc (1 / 2 : ℝ) * q * (ν.real {e | (ty i).ζ e = z₀} * Δz (ψ z₀))
            ≤ q * (ν.real {e | (ty i).ζ e = z₀} * Δz (ψ z₀)) := by
              have hqX : 0 ≤ q * (ν.real {e | (ty i).ζ e = z₀} * Δz (ψ z₀)) :=
                mul_nonneg hq_pos.le (mul_nonneg measureReal_nonneg (hΔz_nn _))
              linarith
          _ ≤ q * ∑ z ∈ activeAtomsFinset ν (ty i).ζ hfin, ν.real {e | (ty i).ζ e = z} *
              (sSup (multiAgentHJBJumpTarget ν ty π i z '' barPhi i z) -
                multiAgentHJBJumpTarget ν ty π i z (ψ z)) :=
              mul_le_mul_of_nonneg_left hsingle hq_pos.le
          _ ≤ q * ((sSup (multiAgentHJBZeroTarget ν ty π i '' barPhi i 0) -
              multiAgentHJBZeroTarget ν ty π i (ψ 0)) +
              ∑ z ∈ activeAtomsFinset ν (ty i).ζ hfin, ν.real {e | (ty i).ζ e = z} *
                (sSup (multiAgentHJBJumpTarget ν ty π i z '' barPhi i z) -
                  multiAgentHJBJumpTarget ν ty π i z (ψ z))) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hgap0) hq_pos.le
      rw [hneg_rew]
      linarith [hz₀_term, hhalf]
    · refine integral_predictableExpLevy_le_of_nonpos_rpow_lower hDrv.isFilteredIndepPreBrownian
        hDrv.ae_continuous hDrv.isPoissonRandomMeasure hDrv.measurable_N_Ioc hDrv.indep_N_restrict
        hDrv.indepFun_BN hDrv.indep_sup_BN_restrict T (ty i).ζ_meas h0S hζS hlu hφ_meas hφ_mem'
        hφ0_all' (multiAgentVerifyCLin ty i) (multiAgentVerifyCConst ty π i) hdrift0_cont hG'_meas
        hc'_pos (abs_nonneg _) hf_m hf1
        (hf_int 1 one_pos |>.congr (.of_forall fun _ ↦ Real.rpow_one _)) hM'_meas hM'_ge1 hM'_int
        hG'_props (multiAgentValueFn_nonpos_of_one_lt barPhi π i hgt T) hK_nn fun ψ hψ ↦ ?_
      have hψ' : ∀ z ∈ insert 0 (Set.range (ty i).ζ), ψ z ∈ barPhi i z :=
        fun z hz ↦ hbar z (hS_iff.mpr hz) ▸ hψ z (hS_iff.mpr hz)
      have hsplit_int := hG'_sub_int ψ hψ
      have hint_rew : ∫ e, (G' ((ty i).ζ e) (ψ ((ty i).ζ e)) e - 1) ∂ν =
          (∫ e, (multiAgentVerifyKernel ty π i ((ty i).ζ e) (ψ ((ty i).ζ e)) e - 1) ∂ν) +
          ∫ e, (G' ((ty i).ζ e) (ψ ((ty i).ζ e)) e -
            multiAgentVerifyKernel ty π i ((ty i).ζ e) (ψ ((ty i).ζ e)) e) ∂ν := by
        rw [← integral_add hsplit_int.1 hsplit_int.2]
        exact integral_congr_ae (.of_forall fun e ↦ by ring)
      rw [hint_rew, hdiff_kern_eq ψ hψ, ← add_assoc]
      have hmem := (hdrift_bd ψ fun z hz ↦ hbar z hz ▸ hψ z hz).2 hgt
      have hq_not_pos : ¬(q > 0) := by dsimp only [q]; linarith
      have hθ_val : θ z₀ (ψ z₀) - 1 = -((-q) * Δz (ψ z₀)) / C_den := by
        dsimp only [θ]; simp only [↓reduceIte, hq_not_pos]; ring
      obtain ⟨hGK_nn, hGK_le⟩ := hGK_le ψ hψ
      have h_le0 : ν.real {e | (ty i).ζ e = z₀} * (θ z₀ (ψ z₀) - 1) *
          (∫ e, multiAgentVerifyKernel ty π i z₀ (ψ z₀) e ∂(K z₀)) ≤ 0 := by
        rw [hθ_val]
        refine mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (by dsimp only [q]; linarith)
            (hΔz_nn _))) hC_den_pos.le)) hGK_nn
      refine ⟨?_, by linarith [hmem.2]⟩
      rw [multiAgentVerifyDrift0_add_integral_eq hTy hPhi i hπ hψ']
      obtain ⟨hgap0, hgapz⟩ := multiAgentHJB_gap_nonneg hTy hPhi i hπ hψ'
      have hΔ_self : Δz (ψ z₀) = sSup (multiAgentHJBJumpTarget ν ty π i z₀ '' barPhi i z₀) -
          multiAgentHJBJumpTarget ν ty π i z₀ (ψ z₀) := by
        dsimp only [Δz]; rw [clampIcc_eq_self (hψ z₀ hz₀S)]
      have hsingle := Finset.single_le_sum (f := fun z ↦ ν.real {e | (ty i).ζ e = z} *
          (sSup (multiAgentHJBJumpTarget ν ty π i z '' barPhi i z) -
            multiAgentHJBJumpTarget ν ty π i z (ψ z)))
        (fun z hz ↦ mul_nonneg ENNReal.toReal_nonneg (hgapz z hz)) hz₀
      have hq_neg : 0 < -q := by dsimp only [q]; linarith
      have hz₀_bd : -((1 / 2 : ℝ) * (-q) * ν.real {e | (ty i).ζ e = z₀} * Δz (ψ z₀)) ≤
          ν.real {e | (ty i).ζ e = z₀} * (θ z₀ (ψ z₀) - 1) *
            (∫ e, multiAgentVerifyKernel ty π i z₀ (ψ z₀) e ∂(K z₀)) := by
        rw [hθ_val]
        have h1 : (∫ e, multiAgentVerifyKernel ty π i z₀ (ψ z₀) e ∂(K z₀)) / C_den ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hC_den_pos (by norm_num : (0 : ℝ) < 2)]
          dsimp only [C_den]; nlinarith [hGK_le, abs_nonneg q, hDz_nn]
        have h2 : (-q) * Δz (ψ z₀) *
            ((∫ e, multiAgentVerifyKernel ty π i z₀ (ψ z₀) e ∂(K z₀)) / C_den) ≤
            (1 / 2 : ℝ) * (-q) * Δz (ψ z₀) := by
          calc (-q) * Δz (ψ z₀) *
                ((∫ e, multiAgentVerifyKernel ty π i z₀ (ψ z₀) e ∂(K z₀)) / C_den)
              ≤ (-q) * Δz (ψ z₀) * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left h1
                  (mul_nonneg hq_neg.le (hΔz_nn _))
            _ = (1 / 2 : ℝ) * (-q) * Δz (ψ z₀) := by ring
        rw [show ν.real {e | (ty i).ζ e = z₀} * (-((-q) * Δz (ψ z₀)) / C_den) *
            (∫ e, multiAgentVerifyKernel ty π i z₀ (ψ z₀) e ∂(K z₀)) =
            -(ν.real {e | (ty i).ζ e = z₀} * ((-q) * Δz (ψ z₀) *
              ((∫ e, multiAgentVerifyKernel ty π i z₀ (ψ z₀) e ∂(K z₀)) / C_den))) by ring]
        have h3 := mul_le_mul_of_nonneg_left h2
          (measureReal_nonneg (μ := ν) (s := {e | (ty i).ζ e = z₀}))
        linarith
      have h_eq' : q * ((multiAgentHJBZeroTarget ν ty π i (ψ 0) -
            sSup (multiAgentHJBZeroTarget ν ty π i '' barPhi i 0)) +
            ∑ z ∈ activeAtomsFinset ν (ty i).ζ hfin, ν.real {e | (ty i).ζ e = z} *
              (multiAgentHJBJumpTarget ν ty π i z (ψ z) -
                sSup (multiAgentHJBJumpTarget ν ty π i z '' barPhi i z))) =
          (-q) * ((sSup (multiAgentHJBZeroTarget ν ty π i '' barPhi i 0) -
            multiAgentHJBZeroTarget ν ty π i (ψ 0)) +
            ∑ z ∈ activeAtomsFinset ν (ty i).ζ hfin, ν.real {e | (ty i).ζ e = z} *
              (sSup (multiAgentHJBJumpTarget ν ty π i z '' barPhi i z) -
                multiAgentHJBJumpTarget ν ty π i z (ψ z))) := by
        rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h_eq']
      rw [← hΔ_self] at hsingle
      have hhalf : (1 / 2 : ℝ) * (-q) * (ν.real {e | (ty i).ζ e = z₀} * Δz (ψ z₀)) ≤
          (-q) * ((sSup (multiAgentHJBZeroTarget ν ty π i '' barPhi i 0) -
            multiAgentHJBZeroTarget ν ty π i (ψ 0)) +
            ∑ z ∈ activeAtomsFinset ν (ty i).ζ hfin, ν.real {e | (ty i).ζ e = z} *
              (sSup (multiAgentHJBJumpTarget ν ty π i z '' barPhi i z) -
                multiAgentHJBJumpTarget ν ty π i z (ψ z))) := by
        calc (1 / 2 : ℝ) * (-q) * (ν.real {e | (ty i).ζ e = z₀} * Δz (ψ z₀))
            ≤ (-q) * (ν.real {e | (ty i).ζ e = z₀} * Δz (ψ z₀)) := by
              have hqX : 0 ≤ (-q) * (ν.real {e | (ty i).ζ e = z₀} * Δz (ψ z₀)) :=
                mul_nonneg hq_neg.le (mul_nonneg measureReal_nonneg (hΔz_nn _))
              linarith
          _ ≤ (-q) * ∑ z ∈ activeAtomsFinset ν (ty i).ζ hfin, ν.real {e | (ty i).ζ e = z} *
              (sSup (multiAgentHJBJumpTarget ν ty π i z '' barPhi i z) -
                multiAgentHJBJumpTarget ν ty π i z (ψ z)) :=
              mul_le_mul_of_nonneg_left hsingle hq_neg.le
          _ ≤ (-q) * ((sSup (multiAgentHJBZeroTarget ν ty π i '' barPhi i 0) -
              multiAgentHJBZeroTarget ν ty π i (ψ 0)) +
              ∑ z ∈ activeAtomsFinset ν (ty i).ζ hfin, ν.real {e | (ty i).ζ e = z} *
                (sSup (multiAgentHJBJumpTarget ν ty π i z '' barPhi i z) -
                  multiAgentHJBJumpTarget ν ty π i z (ψ z))) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hgap0) hq_neg.le
      linarith [hz₀_bd, hhalf]
  have hae_rel := multiAgentRelUtility_ae_eq_expLevy hDrv hTy hPhi i hπ hφ_adm
  have hVt_int : Integrable V_target P :=
    (multiAgentObjective_integrable_and_le_valueFn hDrv hTy hPhi i hπ hφ_adm).1.congr hae_rel
  have hVt_eq : ∫ ω, V_target ω ∂P = V₀ := by
    rw [← integral_congr_ae hae_rel,
      ← multiAgentObjective_update_eq hDrv.isFilteredIndepPreBrownian, h_eq]
  have hae_Bad := ae_poisson_null_of_null hDrv.isPoissonRandomMeasure hDrv.indep_N_restrict T
    hBad_m hBad0
  let L_jmp (e : E) : ℝ := |Real.log c_lo| + |1 - (ty i).α| * f_maj e + M_maj e
  have hL_int : Integrable L_jmp ν :=
    ((integrable_const _).add ((hf_int 1 one_pos |>.congr (.of_forall fun _ ↦
      Real.rpow_one _)).const_mul _)).add hM1_int
  have hae_L := ae_integrableOn_L_bound_poisson hDrv.isPoissonRandomMeasure hDrv.indep_N_restrict
    (s := 0) (t := T) ((measurable_const.add (measurable_const.mul hf_m)).add hM_m) hL_int
  have hae_Nfin := ae_integrableOn_L_bound_poisson hDrv.isPoissonRandomMeasure
    hDrv.indep_N_restrict (s := 0) (t := T) (L_bound := fun _ ↦ (1 : ℝ)) measurable_const
    (integrable_const 1)
  let J_θ (ω : Ω) : ℝ := ∫ p in Set.Ioc 0 T ×ˢ Set.univ,
    Real.log (θ ((ty i).ζ p.2) (φ_hat ((p.1, ω), (ty i).ζ p.2))) ∂(N ω)
  have hlogθ_bd (z φ : ℝ) : |Real.log (θ z φ)| ≤ max |Real.log (1 / 2)| |Real.log C_hi| := by
    obtain ⟨hθ_lo, hθ_hi, _⟩ := hθ_bds z φ
    have hθ_pos : 0 < θ z φ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hθ_lo
    by_cases h1 : θ z φ < 1
    · rw [abs_of_neg (Real.log_neg hθ_pos h1)]
      exact (show -Real.log (θ z φ) ≤ |Real.log (1 / 2)| by
        rw [abs_of_nonpos (Real.log_nonpos (by norm_num) (by norm_num))]
        linarith [Real.log_le_log (by norm_num) hθ_lo]).trans (le_max_left _ _)
    · rw [abs_of_nonneg (Real.log_nonneg (not_lt.mp h1))]
      exact ((Real.log_le_log hθ_pos hθ_hi).trans (le_abs_self _)).trans (le_max_right _ _)
  have hV_pert_rew : V_pert =ᵐ[P] fun ω ↦ V_target ω * Real.exp (J_θ ω) := by
    filter_upwards [hae_Bad, hae_L, hae_Nfin] with ω hBadω hLω hNfin
    have hnotB : ∀ᵐ p : ℝ≥0 × E ∂(N ω), p ∉ Set.Ioc 0 T ×ˢ Bad := by
      rw [ae_iff]; convert hBadω using 2; ext p; simp [Set.mem_prod, and_assoc]
    have hae_res : ∀ᵐ p : ℝ≥0 × E ∂((N ω).restrict (Set.Ioc 0 T ×ˢ Set.univ)),
        p.1 ∈ Set.Ioc 0 T ∧ p.2 ∉ Bad :=
      (ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)).mpr
        (hnotB.mono fun p hp hIoc ↦ ⟨hIoc.1, fun hb ↦ hp ⟨hIoc.1, hb⟩⟩)
    have hm_G : Measurable fun p : ℝ≥0 × E ↦ multiAgentVerifyKernel ty π i ((ty i).ζ p.2)
        (φ_hat ((p.1, ω), (ty i).ζ p.2)) p.2 :=
      measurable_jump_kernel_pred_omega_thm (ty i).ζ_meas hζS
        (fun z _ ↦ measurable_multiAgentVerifyKernel_thm hTy'.2.2.2.1 π i z) hφ_meas ω
    have hm_θ : Measurable fun p : ℝ≥0 × E ↦
        Real.log (θ ((ty i).ζ p.2) (φ_hat ((p.1, ω), (ty i).ζ p.2))) :=
      Real.measurable_log.comp (measurable_jump_kernel_pred_omega_thm (ty i).ζ_meas hζS
        (G := fun z φ _ ↦ θ z φ) (fun z _ ↦ (hθ_meas z).comp measurable_fst) hφ_meas ω)
    have hint_logG : IntegrableOn (fun p : ℝ≥0 × E ↦ Real.log (multiAgentVerifyKernel ty π i
          ((ty i).ζ p.2) (φ_hat ((p.1, ω), (ty i).ζ p.2)) p.2))
        (Set.Ioc 0 T ×ˢ Set.univ) (N ω) :=
      hLω.mono' (Real.measurable_log.comp hm_G).stronglyMeasurable.aestronglyMeasurable.restrict
        (hae_res.mono fun p ⟨hpI, hnb⟩ ↦ by
          rw [Real.norm_eq_abs]
          obtain ⟨hlo, hhi⟩ := (hBad p.2 hnb _ (hS_iff.mp (hζS p.2))).1 _
            (hφ_mem p.1 hpI.2 ω ((ty i).ζ p.2))
          exact log_abs_le_of_rpow_bounds_thm hc_lo (abs_nonneg _) (hf1 p.2) (hM_ge1 p.2) hlo hhi)
    have hint_logθ : IntegrableOn (fun p : ℝ≥0 × E ↦
          Real.log (θ ((ty i).ζ p.2) (φ_hat ((p.1, ω), (ty i).ζ p.2))))
        (Set.Ioc 0 T ×ˢ Set.univ) (N ω) :=
      (hNfin.const_mul (max |Real.log (1 / 2)| |Real.log C_hi|)).mono'
        hm_θ.stronglyMeasurable.aestronglyMeasurable.restrict (.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, mul_one]; exact hlogθ_bd _ _)
    have hint_logG' : ∫ p in Set.Ioc 0 T ×ˢ Set.univ, Real.log (G' ((ty i).ζ p.2)
          (φ_hat ((p.1, ω), (ty i).ζ p.2)) p.2) ∂(N ω) =
        (∫ p in Set.Ioc 0 T ×ˢ Set.univ, Real.log (multiAgentVerifyKernel ty π i
          ((ty i).ζ p.2) (φ_hat ((p.1, ω), (ty i).ζ p.2)) p.2) ∂(N ω)) + J_θ ω := by
      dsimp only [J_θ]; rw [← integral_add hint_logG hint_logθ]
      refine setIntegral_congr_ae (measurableSet_Ioc.prod MeasurableSet.univ)
        (hnotB.mono fun p hp hIoc ↦ ?_)
      have hnb : p.2 ∉ Bad := fun hb ↦ hp ⟨hIoc.1, hb⟩
      obtain ⟨hlo, _⟩ := (hBad p.2 hnb _ (hS_iff.mp (hζS p.2))).1 _
        (hφ_mem p.1 hIoc.1.2 ω ((ty i).ζ p.2))
      have hG_pos : 0 < multiAgentVerifyKernel ty π i ((ty i).ζ p.2)
          (φ_hat ((p.1, ω), (ty i).ζ p.2)) p.2 :=
        (mul_pos hc_lo (Real.rpow_pos_of_pos (zero_lt_one.trans_le (hf1 p.2)) _)).trans_le hlo
      have hθ_pos : 0 < θ ((ty i).ζ p.2) (φ_hat ((p.1, ω), (ty i).ζ p.2)) :=
        (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hθ_bds _ _).1
      dsimp only [G', Pi.add_apply]; rw [Real.log_mul hθ_pos.ne' hG_pos.ne', add_comm]
    dsimp only [V_pert, V_target]; rw [hint_logG', Real.exp_add]; ring
  have hAB_pos (ω : Ω) : 0 < A_B ω := Finset.prod_pos fun k _ ↦
    (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal k).stochasticExp_pos _ T ω
  have hV_ne (ω : Ω) : V_target ω ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (multiAgentValueFn_ne_zero barPhi π i T)
      (Real.exp_pos _).ne') (hAB_pos ω).ne') (Real.exp_pos _).ne'
  have hle_ae : V_target ≤ᵐ[P] V_pert := by
    filter_upwards [hV_pert_rew] with ω hrew
    rw [hrew]
    rcases lt_or_gt_of_ne (ty i).α_ne_one with hlt | hgt
    · have hq_pos : 0 < q := sub_pos.mpr hlt
      have hV_nn : 0 ≤ V_target ω := mul_nonneg (mul_nonneg (mul_nonneg
        (multiAgentValueFn_nonneg_of_lt_one barPhi π i hlt T) (Real.exp_pos _).le)
        (hAB_pos ω).le) (Real.exp_pos _).le
      have hJ_nn : 0 ≤ J_θ ω := integral_nonneg fun p ↦
        Real.log_nonneg ((hθ_bds _ _).2.2.1 hq_pos)
      exact le_mul_of_one_le_right hV_nn (Real.one_le_exp hJ_nn)
    · have hq_neg : q < 0 := sub_neg.mpr hgt
      have hV_np : V_target ω ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (multiAgentValueFn_nonpos_of_one_lt barPhi π i hgt T)
          (Real.exp_pos _).le) (hAB_pos ω).le) (Real.exp_pos _).le
      have hJ_np : J_θ ω ≤ 0 := setIntegral_nonpos (measurableSet_Ioc.prod MeasurableSet.univ)
        fun p _ ↦ Real.log_nonpos ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hθ_bds _ _).1).le
          ((hθ_bds _ _).2.2.2 hq_neg)
      exact le_mul_of_le_one_right hV_np (Real.exp_le_one_iff.mpr hJ_np)
  have hae_J0 : ∀ᵐ ω ∂P, J_θ ω = 0 :=
    exp_pert_ae_eq_zero one_ne_zero hVt_int hVt_eq hpert.1 hpert.2 hV_ne
      (hV_pert_rew.mono fun ω h ↦ by simpa only [one_mul] using h) hle_ae
  let F_pred : (ℝ≥0 × Ω) × E → ℝ≥0∞ := fun r ↦
    ENNReal.ofReal |Real.log (θ ((ty i).ζ r.2) (φ_hat (r.1, (ty i).ζ r.2)))|
  have hF_pred_m : Measurable[ℱ.predictable.prod inferInstance] F_pred := by
    have hm_θ : Measurable (Function.uncurry θ) := by
      change Measurable fun r : ℝ × ℝ ↦ θ r.1 r.2
      have heq : (fun r : ℝ × ℝ ↦ θ r.1 r.2) = fun r ↦ if r.1 = z₀ then
          (if q > 0 then 1 + (q * Δz r.2) / (2 * I_bd) else 1 - ((-q) * Δz r.2) / C_den)
          else 1 := rfl
      rw [heq]; refine Measurable.ite (measurable_fst (measurableSet_singleton z₀)) ?_
        measurable_const
      split_ifs
      · exact measurable_const.add ((measurable_const.mul
          (hΔz_cont.measurable.comp measurable_snd)).div_const _)
      · exact measurable_const.sub ((measurable_const.mul
          (hΔz_cont.measurable.comp measurable_snd)).div_const _)
    exact measurable_of_predictable_theta ℱ.predictable (ty i).ζ_meas hφ_meas hm_θ
  have hlin0 : ∫⁻ ω, ∫⁻ p in Set.Ioc 0 T ×ˢ Set.univ, F_pred ((p.1, ω), p.2) ∂(N ω) ∂P = 0 := by
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hae_J0, hae_Nfin] with ω hJ0 hNfin
    have hm_logθ : Measurable fun p : ℝ≥0 × E ↦
        Real.log (θ ((ty i).ζ p.2) (φ_hat ((p.1, ω), (ty i).ζ p.2))) :=
      Real.measurable_log.comp (measurable_jump_kernel_pred_omega_thm (ty i).ζ_meas hζS
        (G := fun z φ _ ↦ θ z φ) (fun z _ ↦ (hθ_meas z).comp measurable_fst) hφ_meas ω)
    have hint_logθ : IntegrableOn (fun p : ℝ≥0 × E ↦
          Real.log (θ ((ty i).ζ p.2) (φ_hat ((p.1, ω), (ty i).ζ p.2))))
        (Set.Ioc 0 T ×ˢ Set.univ) (N ω) :=
      (hNfin.const_mul (max |Real.log (1 / 2)| |Real.log C_hi|)).mono'
        hm_logθ.stronglyMeasurable.aestronglyMeasurable.restrict (.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, mul_one]; exact hlogθ_bd _ _)
    have hae_sign : ∀ p ∈ Set.Ioc 0 T ×ˢ (Set.univ : Set E),
        |Real.log (θ ((ty i).ζ p.2) (φ_hat ((p.1, ω), (ty i).ζ p.2)))| =
          if q > 0 then Real.log (θ ((ty i).ζ p.2) (φ_hat ((p.1, ω), (ty i).ζ p.2)))
          else -Real.log (θ ((ty i).ζ p.2) (φ_hat ((p.1, ω), (ty i).ζ p.2))) := by
      intro p _; rcases lt_or_gt_of_ne (ty i).α_ne_one with hlt | hgt
      · have hq_pos : 0 < q := sub_pos.mpr hlt
        simp only [hq_pos, ↓reduceIte]
        exact abs_of_nonneg (Real.log_nonneg ((hθ_bds _ _).2.2.1 hq_pos))
      · have hq_neg : q < 0 := sub_neg.mpr hgt
        simp only [not_lt.mpr hq_neg.le, ↓reduceIte]
        exact abs_of_nonpos (Real.log_nonpos ((by norm_num : (0 : ℝ) < 1 / 2).trans_le
          (hθ_bds _ _).1).le ((hθ_bds _ _).2.2.2 hq_neg))
    have hint_abs0 : ∫ p in Set.Ioc 0 T ×ˢ Set.univ,
        |Real.log (θ ((ty i).ζ p.2) (φ_hat ((p.1, ω), (ty i).ζ p.2)))| ∂(N ω) = 0 := by
      rw [setIntegral_congr_fun (measurableSet_Ioc.prod MeasurableSet.univ) hae_sign]
      split_ifs
      · exact hJ0
      · rw [integral_neg]; linarith [hJ0]
    have hnn := integral_eq_lintegral_of_nonneg_ae
      (μ := (N ω).restrict (Set.Ioc 0 T ×ˢ Set.univ))
      (ae_of_all _ fun p ↦ (abs_nonneg _ : (0 : ℝ) ≤ |Real.log
        (θ ((ty i).ζ p.2) (φ_hat ((p.1, ω), (ty i).ζ p.2)))|))
      hm_logθ.norm.aestronglyMeasurable.restrict
    have hlt_top : ∫⁻ p in Set.Ioc 0 T ×ˢ Set.univ, F_pred ((p.1, ω), p.2) ∂(N ω) < ∞ := by
      simp only [F_pred, ← Real.eNorm_eq_ofReal_abs]
      exact hint_logθ.2
    have htoReal0 :
        (∫⁻ p in Set.Ioc 0 T ×ˢ Set.univ, F_pred ((p.1, ω), p.2) ∂(N ω)).toReal = 0 := by
      change (∫⁻ p in Set.Ioc 0 T ×ˢ Set.univ, ENNReal.ofReal
        |Real.log (θ ((ty i).ζ p.2) (φ_hat ((p.1, ω), (ty i).ζ p.2)))| ∂(N ω)).toReal = 0
      rw [← hnn, hint_abs0]
    exact (ENNReal.toReal_eq_zero_iff _).mp htoReal0 |>.resolve_right hlt_top.ne
  rw [lintegral_poisson_predictable_eq hDrv.isPoissonRandomMeasure hDrv.indep_N_restrict T
    hF_pred_m] at hlin0
  have hF_amb : Measurable F_pred := hF_pred_m.mono (MeasurableSpace.prod_mono ℱ.predictable_le_prod
    le_rfl) le_rfl
  have hae_F0 : ∀ᵐ r : (ℝ≥0 × Ω) × E ∂(((timeMeasure T).prod P).prod ν), F_pred r = 0 :=
    (lintegral_eq_zero_iff hF_amb).mp hlin0
  have htm : timeMeasure T = nnvolume.restrict (Set.Ioc 0 T) := by
    rw [timeMeasure_def, nnvolume_def]
  have hae_Ioc : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), p.1 ∈ Set.Ioc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (by rw [htm]; exact ae_restrict_mem measurableSet_Ioc)
  filter_upwards [Measure.ae_ae_of_ae_prod hae_F0, hae_Ioc] with p hp_ae hpI
  have hnonempty : ∃ e ∈ {e : E | (ty i).ζ e = z₀}, F_pred (p, e) = 0 := by
    by_contra hnone; push Not at hnone
    exact hz₀_pos.ne' (measure_mono_null (fun e (he : (ty i).ζ e = z₀) ↦ hnone e he)
      (ae_iff.mp hp_ae))
  obtain ⟨e, heζ, he0⟩ := hnonempty
  have hζe : (ty i).ζ e = z₀ := heζ
  have hlog0 : |Real.log (θ z₀ (φ_hat (p, z₀)))| = 0 := by
    have hlt_top : ENNReal.ofReal |Real.log (θ z₀ (φ_hat (p, z₀)))| = 0 := by
      simpa only [F_pred, hζe] using he0
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp hlt_top) (abs_nonneg _)
  have hθ_pos : 0 < θ z₀ (φ_hat (p, z₀)) :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hθ_bds z₀ (φ_hat (p, z₀))).1
  have hθ_eq1 : θ z₀ (φ_hat (p, z₀)) = 1 :=
    ((Real.log_eq_zero.mp (abs_eq_zero.mp hlog0)).resolve_left hθ_pos.ne').resolve_right
      (by linarith)
  have hΔz0 : Δz (φ_hat (p, z₀)) = 0 := by
    dsimp only [θ] at hθ_eq1; simp only [↓reduceIte] at hθ_eq1; split_ifs at hθ_eq1 with hq
    · have : q * Δz (φ_hat (p, z₀)) / (2 * I_bd) = 0 := by linarith
      exact (mul_eq_zero.mp (div_eq_zero_iff.mp this |>.resolve_right (by positivity))).resolve_left
        hq.ne'
    · have hq0 : q < 0 := lt_of_le_of_ne (not_lt.mp hq) (sub_ne_zero.mpr (ty i).α_ne_one.symm)
      have : (-q) * Δz (φ_hat (p, z₀)) / C_den = 0 := by linarith
      exact (mul_eq_zero.mp (div_eq_zero_iff.mp this |>.resolve_right
        hC_den_pos.ne')).resolve_left (neg_ne_zero.mpr hq0.ne)
  dsimp only [Δz] at hΔz0
  rw [clampIcc_eq_self (hφ_mem' p.1 hpI.2 p.2 z₀ hz₀S)] at hΔz0
  have hmax_hat : IsMaxOn (multiAgentHJBJumpTarget ν ty π i z₀) (barPhi i z₀) (φ_hat (p, z₀)) := by
    intro φ hφ
    have hsup : multiAgentHJBJumpTarget ν ty π i z₀ (φ_hat (p, z₀)) =
        sSup (multiAgentHJBJumpTarget ν ty π i z₀ '' barPhi i z₀) := by linarith
    rw [hsup]
    exact le_csSup (bddAbove_multiAgentHJBJumpTarget hTy hPhi i hz₀_rg hz₀_ne hz₀_pos hπ)
      ⟨φ, hφ, rfl⟩
  have hsc := strictConcaveOn_multiAgentHJBJumpTarget hTy hPhi i hz₀_rg hz₀_ne hz₀_pos hπ
  have hmax_br := isMaxOn_multiAgentBestResponseNonzero hTy hPhi i hz₀_rg hz₀_ne hz₀_pos hπ
  exact StrictConcaveOn.subsingleton_isMaxOn hsc ⟨hφ_mem p.1 hpI.2 p.2 z₀, hmax_hat⟩
    ⟨multiAgentBestResponseNonzero_mem hTy hPhi i hz₀_rg hπ, hmax_br⟩

/-- Any admissible strategy `φ_hat ∈ 𝒜^i` attaining the value function `v^i(x₀^i, x̄₀^{-i}, T)`
coincides with `multiAgentBestResponse ν ty barPhi f_off π i` `((timeMeasure T).prod P)`-a.e. at
signal `0` and at every active signal atom `z ≠ 0`, and `(((timeMeasure T).prod P).prod ν)`-a.e.
along `(p, (ty i).ζ e)`. -/
theorem multiAgentObjective_eq_valueFn_imp_ae_eq_bestResponse {n : ℕ} {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Option (Fin (n + 1)) → ℝ≥0 → Ω → ℝ}
    {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E} [IsFiniteMeasure ν]
    (hDrv : HasMultiAgentDrivers P ℱ B N ν) {ty : Fin (n + 1) → InvestorType E}
    (hTy : IsAdmissibleTypeTuple ν ty) {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j))
    (i : Fin (n + 1)) (f_off : ℝ → ℝ) {π : Fin (n + 1) → ℝ → ℝ}
    (hπ : ∀ j ≠ i, ∀ z ∈ insert 0 (Set.range (ty j).ζ), π j z ∈ barPhi j z)
    {T : ℝ≥0} {φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ}
    (hφ_adm : IsAdmissibleTypeStrategy ℱ T (barPhi i) φ_hat)
    (h_eq : multiAgentObjective hDrv.isFilteredIndepPreBrownian N ty T i
        (Function.update (fun j ↦ signalDrivenLift Ω (π j)) i φ_hat) =
      multiAgentValueFn ν ty barPhi π i (ty i).x₀ (peerInitialGeomMean ty i) T) :
    (∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P),
      φ_hat (p, 0) = multiAgentBestResponseZero ν ty barPhi π i) ∧
    (∀ z ∈ activeAtomsFinset ν (ty i).ζ (((isAdmissibleTypeTuple_iff ν ty).mp hTy).2.2.2.1 i),
      ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P),
        φ_hat (p, z) = multiAgentBestResponseNonzero ν ty barPhi π i z) ∧
    (∀ᵐ q : (ℝ≥0 × Ω) × E ∂(((timeMeasure T).prod P).prod ν),
      φ_hat (q.1, (ty i).ζ q.2) =
        multiAgentBestResponse ν ty barPhi f_off π i ((ty i).ζ q.2)) := by
  have hfin := ((isAdmissibleTypeTuple_iff ν ty).mp hTy).2.2.2.1 i
  have h0 := zero_signal_ae_eq_of_objective_eq_valueFn hDrv hTy hPhi i hπ hφ_adm h_eq
  have hz : ∀ z ∈ activeAtomsFinset ν (ty i).ζ hfin,
      ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P),
        φ_hat (p, z) = multiAgentBestResponseNonzero ν ty barPhi π i z :=
    fun z hza ↦ activeAtom_ae_eq_of_objective_eq_valueFn hDrv hTy hPhi i hπ hφ_adm h_eq hza
  refine ⟨h0, hz, ?_⟩
  have hfst : ∀ᵐ q : (ℝ≥0 × Ω) × E ∂(((timeMeasure T).prod P).prod ν),
      φ_hat (q.1, 0) = multiAgentBestResponseZero ν ty barPhi π i ∧
      ∀ z ∈ activeAtomsFinset ν (ty i).ζ hfin,
        φ_hat (q.1, z) = multiAgentBestResponseNonzero ν ty barPhi π i z :=
    Measure.quasiMeasurePreserving_fst.ae (h0.and ((ae_ball_iff (Finset.countable_toSet _)).mpr hz))
  have hsnd : ∀ᵐ q : (ℝ≥0 × Ω) × E ∂(((timeMeasure T).prod P).prod ν),
      (ty i).ζ q.2 ≠ 0 → (ty i).ζ q.2 ∈ activeAtomsFinset ν (ty i).ζ hfin :=
    Measure.quasiMeasurePreserving_snd.ae (ae_mem_activeAtomsFinset_of_ne_zero ν hfin)
  filter_upwards [hfst, hsnd] with q ⟨hq0, hqz⟩ hact
  by_cases hze0 : (ty i).ζ q.2 = 0
  · rw [hze0, multiAgentBestResponse_zero_eq]; exact hq0
  · have hmem := hact hze0
    obtain ⟨hz_rg, hz0, _⟩ := mem_activeAtomsFinset.mp hmem
    rw [multiAgentBestResponse_nonzero_eq ν ty barPhi f_off π i hz0 hz_rg]
    exact hqz _ hmem

/-- **Verification theorem for the multi-agent best-response problem**
(`Theorem 2.9`, `main.tex` L431–527): under `IsAdmissibleTypeTuple`,
for any admissible peer signal-driven profile `π^{-i}`, the value function
`v^i = multiAgentValueFn ν ty barPhi π i` is real-valued, satisfies the HJB equation
(`multiAgentHJB_eq_zero`) and boundary conditions, bounds every admissible strategy's objective
from above, is uniquely attained `(ds ⊗ P)`-a.e. at signal `0` and at every active nonzero signal
atom (hence `(ds ⊗ P ⊗ ν)`-a.e. along `(p, ζ^i(e))`), and its optimal control is the signal-driven
strategy `multiAgentBestResponse ν ty barPhi f_off π i`. -/
theorem multiAgentVerification {n : ℕ} {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Option (Fin (n + 1)) → ℝ≥0 → Ω → ℝ}
    {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E} [IsFiniteMeasure ν]
    (hDrv : HasMultiAgentDrivers P ℱ B N ν) {ty : Fin (n + 1) → InvestorType E}
    (hTy : IsAdmissibleTypeTuple ν ty) {barPhi : Fin (n + 1) → ℝ → Set ℝ}
    (hPhi : ∀ j, IsAdmissiblePosIntervals ν (ty j).η (ty j).ζ
      (signalKernel ν (ty j).η (ty j).ζ (ty j).η_meas (ty j).ζ_meas) (barPhi j))
    (i : Fin (n + 1)) {f_off : ℝ → ℝ} (hf_off_meas : Measurable f_off)
    (hf_off_mem : ∀ z ∉ insert 0 (Set.range (ty i).ζ), f_off z ∈ barPhi i z)
    {π : Fin (n + 1) → ℝ → ℝ}
    (hπ : ∀ j ≠ i, ∀ z ∈ insert 0 (Set.range (ty j).ζ), π j z ∈ barPhi j z) (T : ℝ≥0) :
    let π_star := multiAgentBestResponse ν ty barPhi f_off π i
    let hfin := ((isAdmissibleTypeTuple_iff ν ty).mp hTy).2.2.2.1 i
    (∀ {x xbar : ℝ}, 0 < x → 0 < xbar →
      let v := multiAgentValueFn ν ty barPhi π i
      let vT := deriv (fun t : ℝ ↦ relUtilityReal (ty i).α (ty i).θ x xbar *
        Real.exp (t * (1 - (ty i).α) * ((ty i).r + multiAgentMConst ν ty barPhi π i))) (T : ℝ)
      let vx := deriv (fun y ↦ v y xbar T) x
      let vxx := deriv (fun y ↦ deriv (fun u ↦ v u xbar T) y) x
      let vxbar := deriv (fun yb ↦ v x yb T) xbar
      let vxbarxbar := deriv (fun yb ↦ deriv (fun ub ↦ v x ub T) yb) xbar
      let vxxbar := deriv (fun yb ↦ deriv (fun y ↦ v y yb T) x) xbar
      (-vT) + vx * x * (ty i).r + vxbar * xbar * (peerMeanDrift ty π i +
          (1 / 2 : ℝ) * (peerMeanCommonVol ty π i ^ 2 + peerMeanIdioVolSq ty π i)) +
        (1 / 2 : ℝ) * vxbarxbar * xbar ^ 2 *
          (peerMeanCommonVol ty π i ^ 2 + peerMeanIdioVolSq ty π i) +
        sSup ((fun φ ↦ vx * x * φ * ((ty i).κ - (ty i).r) +
            vxxbar * x * xbar * (ty i).σ₀ * φ * peerMeanCommonVol ty π i +
            (1 / 2 : ℝ) * vxx * x ^ 2 * ((ty i).σ ^ 2 + (ty i).σ₀ ^ 2) * φ ^ 2 +
            ∫ e in {e | (ty i).ζ e = 0}, (v (x * (1 + φ * (ty i).η e))
              (xbar * peerMeanJumpFactor ty π i e) T - v x xbar T) ∂ν) '' barPhi i 0) +
        ∫ z in ({0}ᶜ : Set ℝ), sSup ((fun φ ↦ ∫ e in {e | (ty i).ζ e = z},
            (v (x * (1 + φ * (ty i).η e)) (xbar * peerMeanJumpFactor ty π i e) T - v x xbar T)
              ∂(signalKernel ν (ty i).η (ty i).ζ (ty i).η_meas (ty i).ζ_meas z)) '' barPhi i z)
          ∂(signalMeasure ν (ty i).ζ) = 0) ∧
    IsSignalDrivenField (signalDrivenLift Ω π_star) π_star ∧
    IsAdmissibleTypeStrategy ℱ T (barPhi i) (signalDrivenLift Ω π_star) ∧
    (∀ φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ, IsAdmissibleTypeStrategy ℱ T (barPhi i) φ_hat →
      Integrable (fun ω ↦ relUtilityReal (ty i).α (ty i).θ
        (multiAgentWealth (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal
          (some i)) (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal none)
          N (ty i) φ_hat T ω)
        (peerGeometricMeanWealth i
          (fun j ↦ multiAgentWealth (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal
            (some j)) (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal none)
            N (ty j) (signalDrivenLift Ω (π j))) T ω)) P ∧
      multiAgentObjective hDrv.isFilteredIndepPreBrownian N ty T i
        (Function.update (fun j ↦ signalDrivenLift Ω (π j)) i φ_hat) ≤
        multiAgentValueFn ν ty barPhi π i (ty i).x₀ (peerInitialGeomMean ty i) T) ∧
    multiAgentObjective hDrv.isFilteredIndepPreBrownian N ty T i
      (Function.update (fun j ↦ signalDrivenLift Ω (π j)) i (signalDrivenLift Ω π_star)) =
      multiAgentValueFn ν ty barPhi π i (ty i).x₀ (peerInitialGeomMean ty i) T ∧
    (∀ φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ, IsAdmissibleTypeStrategy ℱ T (barPhi i) φ_hat →
      multiAgentObjective hDrv.isFilteredIndepPreBrownian N ty T i
          (Function.update (fun j ↦ signalDrivenLift Ω (π j)) i φ_hat) =
        multiAgentValueFn ν ty barPhi π i (ty i).x₀ (peerInitialGeomMean ty i) T →
      (∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P),
        φ_hat (p, 0) = multiAgentBestResponseZero ν ty barPhi π i) ∧
      (∀ z ∈ activeAtomsFinset ν (ty i).ζ hfin,
        ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P),
          φ_hat (p, z) = multiAgentBestResponseNonzero ν ty barPhi π i z) ∧
      (∀ᵐ q : (ℝ≥0 × Ω) × E ∂(((timeMeasure T).prod P).prod ν),
        φ_hat (q.1, (ty i).ζ q.2) = π_star ((ty i).ζ q.2))) := by
  have hatt := multiAgentObjective_bestResponse_eq_valueFn
    hDrv hTy hPhi i hf_off_meas hf_off_mem hπ T
  refine ⟨fun hx hxbar ↦ multiAgentHJB_eq_zero hTy hPhi i hπ hx hxbar T,
    (isSignalDrivenField_iff _ _).mpr
      ⟨measurable_multiAgentBestResponse ν hTy barPhi hf_off_meas π i,
        fun _ _ _ ↦ signalDrivenLift_apply _ _ _⟩,
    hatt.1, fun _ hφ ↦ multiAgentObjective_integrable_and_le_valueFn hDrv hTy hPhi i hπ hφ,
    hatt.2, fun _ hφ h_eq ↦
      multiAgentObjective_eq_valueFn_imp_ae_eq_bestResponse hDrv hTy hPhi i f_off hπ hφ h_eq⟩

end VerificationUniqueness

end Papers.arxiv_2503_16039

end
