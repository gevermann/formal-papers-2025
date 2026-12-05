module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Kabanov, Mikhail A. Sonin, "On the
   entropy minimal martingale measure in the exponential Ornstein-Uhlenbeck stochastic
   volatility model", arXiv:2501.02396, https://arxiv.org/abs/2501.02396. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02396.ExpOUContinuousMod
public import Papers.arxiv_2501_02396.ExpOUEMMStopping
public import Papers.arxiv_2501_02396.ExpOUGirsanov
public import Papers.arxiv_2501_02396.SpacetimeIto

import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Process.StochasticInterval

/-!
# Market-Price-of-Risk Orthogonality under Finite-Entropy EMMs (Obligation B)

This module completes the proof of Obligation B
(`expOU_marketPrice_itoIntegral_zero_expectation_under_emm`) for Yuri Kabanov and Mikhail A. Sonin,
*"On the entropy-minimal martingale measure in the exponential Ornstein--Uhlenbeck stochastic
volatility model"* (`arXiv:2501.02396v1`): for `0 < s₀` and every equivalent martingale measure
`Q ∈ ℳ^e` with finite relative entropy `klDiv Q P ≠ ⊤`,
$$\mathbb{E}^Q\biggl[\int_0^T \lambda(s)\,dB_s + \int_0^T \lambda(s)^2\,ds\biggr] = 0.$$

## Proof outline

1. `integrable_sSup_abs_brownian_of_klDiv_ne_top`: Doob's exponential supremum integrability under
   `P` passes to `L¹(Q)` whenever `klDiv Q P ≠ ⊤`.
2. `expOU_girsanovBrownian_zero_expectation_under_emm`: constructing an everywhere-continuous
   `nullCompletedFiltration ℱ P`-adapted modification `L0` of the log-price and sending the
   localization level `n → ∞` in `expOU_stopped_girsanovBrownian_zero_expectation` gives
   `𝔼^Q[B^o_u] = 0` for every `u ≤ T`.
3. `expOU_marketPrice_itoIntegral_zero_expectation_under_emm`: applying
   `ito_formula_spacetime_ae_eq` to `(t, x) ↦ λ(t) * x` and `B`, integrating the deterministic drift
   by parts, and swapping the integrals via `integral_integral_swap` concludes Obligation B.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2501_02396

/-! ### 1. Finite-Entropy Running-Maximum Integrability and Unstopped Girsanov Process -/

/-- Whenever `klDiv Q P ≠ ⊤`, the running supremum `sup_{t ≤ T} |B_t|` of a pre-Brownian motion
is `Q`-integrable. -/
theorem integrable_sSup_abs_brownian_of_klDiv_ne_top {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P Q : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcB : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    [IsFiniteMeasure Q] (hkl : InformationTheory.klDiv Q P ≠ ⊤) (T : ℝ≥0) :
    Integrable (fun ω ↦ sSup ((fun t ↦ |B t ω|) '' Set.Icc 0 T)) Q := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let S_B : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |B t ω|) '' Set.Icc 0 T)
  have haesm : AEStronglyMeasurable S_B P :=
    (hB.martingale.memLp_sSup_abs_Icc hcB T
      (hB.memLp_eval (p := 2) T (by simp))).aestronglyMeasurable
  have hexp_abs : Integrable (fun ω ↦ Real.exp (1 * |S_B ω|)) P := by
    refine (integrable_exp_const_mul_sSup_abs_brownian hB hcB T 1).congr
      (hcB.mono fun ω hcω ↦ ?_)
    have hbdd : BddAbove ((fun t ↦ |B t ω|) '' Set.Icc 0 T) :=
      (isCompact_Icc.image hcω.abs).bddAbove
    have hnn : 0 ≤ S_B ω := (abs_nonneg (B 0 ω)).trans (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
    dsimp only [S_B]; rw [abs_of_nonneg hnn]
  exact integrable_of_exp_integrable_of_klDiv_ne_top hkl haesm zero_lt_one hexp_abs

/-- Under `0 < s₀` and any finite-entropy EMM `Q ∈ ℳ^e`, the Girsanov-shifted process
`B^o_u = B_u + ∫_0^u λ(s) ds` is `Q`-integrable with `𝔼^Q[B^o_u] = 0` for every `u ≤ T`. -/
theorem expOU_girsanovBrownian_zero_expectation_under_emm {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (p : ExpOUParams) {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hB : IsFilteredPreBrownianReal ℱ B P)
    (hcB_all : ∀ ω, Continuous (fun t ↦ B t ω))
    (hW_adp : StronglyAdapted ℱ W) (hcW_all : ∀ ω, Continuous (fun t ↦ W t ω))
    (T : ℝ≥0) (Q : Measure Ω)
    (hQ : IsEquivMartingaleMeasure ℱ P T {expOUAssetPrice p s₀ hB W} Q)
    (hkl : InformationTheory.klDiv Q P ≠ ⊤) :
    ∀ u : ℝ≥0, u ≤ T →
      Integrable (fun ω ↦ B u ω +
        ∫ s in Set.Ioc 0 u, expOUMarketPriceOfRisk p (s : ℝ) ∂nnvolume) Q ∧
      ∫ ω, (B u ω + ∫ s in Set.Ioc 0 u, expOUMarketPriceOfRisk p (s : ℝ) ∂nnvolume) ∂Q = 0 := by
  have hP_prob : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hQ_prob : IsProbabilityMeasure Q := hQ.1.1
  have hPQ : P ≪ Q := hQ.2
  have hcB : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω) := .of_forall hcB_all
  let V : ℝ≥0 → Ω → ℝ := expOUVolatilityLog p W
  let Y : ℝ≥0 → Ω → ℝ := expOUStochasticVol p W
  let μL : ℝ≥0 → Ω → ℝ := fun s ω ↦
    (p.μ + p.κ * (s : ℝ)) * Real.exp (V s ω) - (1 / 2 : ℝ) * (Y s ω) ^ 2
  let L : ℝ≥0 → Ω → ℝ := fun t ω ↦
    (∫ s in Set.Ioc 0 t, μL s ω ∂nnvolume) + hB.localItoIntegral Y t ω
  have hV_adp : StronglyAdapted ℱ V := stronglyAdapted_expOUVolatilityLog p hW_adp hcW_all
  have hV_cont : ∀ ω, Continuous (fun t ↦ V t ω) :=
    fun ω ↦ continuous_expOUVolatilityLog p (hcW_all ω)
  have hV_pred : IsStronglyPredictable ℱ V := hV_adp.isStronglyPredictable_of_continuous hV_cont
  have hY_cont : ∀ ω, Continuous (fun t ↦ Y t ω) :=
    fun ω ↦ continuous_expOUStochasticVol p (hcW_all ω)
  have hY_pred : IsStronglyPredictable ℱ Y :=
    (Real.continuous_exp.comp_stronglyMeasurable hV_pred).const_mul p.σ
  have hY_loc : LocallyBrownianIntegrable ℱ P Y :=
    locallyBrownianIntegrable_of_stronglyPredictable_continuous hY_pred hY_cont
  have hμL_pred : IsStronglyPredictable ℱ μL := by
    have hcoeff : IsStronglyPredictable ℱ (fun (s : ℝ≥0) (_ : Ω) ↦ p.μ + p.κ * (s : ℝ)) :=
      (brownianIntegrable_det_continuous (ℱ := ℱ) (P := P)
        (continuous_const.add (continuous_const.mul continuous_id'))).isStronglyPredictable
    have hexp_pred : IsStronglyPredictable ℱ (fun s ω ↦ Real.exp (V s ω)) :=
      Real.continuous_exp.comp_stronglyMeasurable hV_pred
    exact (hcoeff.mul hexp_pred).sub
      ((hY_pred.pow 2).const_mul (1 / 2 : ℝ))
  have hμL_cont (ω : Ω) : Continuous (fun s : ℝ≥0 ↦ μL s ω) :=
    ((continuous_const.add (continuous_const.mul NNReal.continuous_coe)).mul
      (Real.continuous_exp.comp (hV_cont ω))).sub
      (continuous_const.mul ((hY_cont ω).pow 2))
  have hL_pred : IsStronglyPredictable ℱ L := by
    have h1_pred : IsStronglyPredictable ℱ (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ)) :=
      stronglyMeasurable_const
    have hcov := isStronglyPredictable_itoCovariation hμL_pred h1_pred
    have hcov_eq : itoCovariation μL (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ)) =
        fun t ω ↦ ∫ s in Set.Ioc 0 t, μL s ω ∂nnvolume := by ext t ω; simp [itoCovariation_apply]
    rw [hcov_eq] at hcov
    exact hcov.add (hB.isStronglyPredictable_localItoIntegral Y)
  have hL_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ L t ω) :=
    (hB.ae_continuous_localItoIntegral hcB hY_loc).mono fun ω hcI ↦
      (continuous_integral_Ioc_nnvolume (hμL_cont ω)).add hcI
  obtain ⟨Lc, hLc_adp, hLc_cont, hLc_ae⟩ :=
    exists_continuous_stronglyAdapted_nullCompleted hL_pred.stronglyAdapted hL_cont
  let L0 : ℝ≥0 → Ω → ℝ := fun t ω ↦ Lc t ω - Lc 0 ω
  have hL0_adp : StronglyAdapted (nullCompletedFiltration ℱ P) L0 := fun t ↦
    (hLc_adp t).sub ((hLc_adp 0).mono ((nullCompletedFiltration ℱ P).mono zero_le))
  have hL0_cont : ∀ ω, Continuous (fun t ↦ L0 t ω) := fun ω ↦ (hLc_cont ω).sub continuous_const
  have hL0_0 : ∀ ω, L0 0 ω = 0 := fun ω ↦ sub_self _
  have hL0_ae : L0 ≡ᵐ[P] L := by
    filter_upwards [hLc_ae, hB.localItoIntegral_zero_time_ae_eq hcB hY_loc] with ω hLcω h0 t
    have hL0_val : L 0 ω = 0 := by simp [L, h0]
    have hLc0 : Lc 0 ω = 0 := (hLcω 0).trans hL0_val
    dsimp only [L0]; rw [hLc0, sub_zero, hLcω t]
  have hstop := expOU_stopped_girsanovBrownian_zero_expectation p hs₀ hB hcB_all hW_adp hcW_all
    T Q hQ hkl L0 hL0_adp hL0_cont hL0_0 hL0_ae
  let Z_bd : ℝ≥0 → Ω → ℝ := fun t ω ↦ max |V t ω - p.v| |L0 t ω|
  have hZ_cont (ω : Ω) : Continuous (fun t ↦ Z_bd t ω) :=
    ((hV_cont ω).sub continuous_const).abs.max (hL0_cont ω).abs
  have hZ_0 (ω : Ω) : Z_bd 0 ω = 0 := by simp [Z_bd, V, hL0_0 ω]
  have hlam_cont : Continuous (expOUMarketPriceOfRisk p) :=
    (continuous_const.add (continuous_const.mul continuous_id')).div_const p.σ
  obtain ⟨Mlam₀, hMlam₀⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    (hlam_cont.comp NNReal.continuous_coe).continuousOn
  let Mlam : ℝ := max Mlam₀ 0
  have hMlam_nn : 0 ≤ Mlam := le_max_right _ _
  have hlam_bdd {s : ℝ≥0} (hs : s ≤ T) : |expOUMarketPriceOfRisk p (s : ℝ)| ≤ Mlam := by
    have h1 := hMlam₀ s ⟨zero_le, hs⟩
    rw [Function.comp_apply, Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  let S_B : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |B t ω|) '' Set.Icc 0 T)
  have hSB_memLp : MemLp S_B 2 P :=
    hB.martingale.memLp_sSup_abs_Icc hcB T (hB.memLp_eval (p := 2) T (by simp))
  intro u huT
  let B0 (ω : Ω) : ℝ :=
    B u ω + ∫ s in Set.Ioc 0 u, expOUMarketPriceOfRisk p (s : ℝ) ∂nnvolume
  let σn (n : ℕ) (ω : Ω) : ℝ≥0 := min u (expOUStopTime p W L0 T n ω)
  let B0_stop (n : ℕ) (ω : Ω) : ℝ :=
    B (σn n ω) ω + ∫ s in Set.Ioc 0 (σn n ω), expOUMarketPriceOfRisk p (s : ℝ) ∂nnvolume
  let y (n : ℕ) (ω : Ω) : ℝ := |B0_stop n ω - B0 ω|
  have hB0_sm : StronglyMeasurable[mΩ] B0 :=
    (((hB.adapted u).mono (ℱ.le u) le_rfl).stronglyMeasurable).add stronglyMeasurable_const
  have hy_meas (n : ℕ) : AEStronglyMeasurable (y n) P :=
    (((hstop n u huT).1.aestronglyMeasurable.mono_ac hPQ).sub hB0_sm.aestronglyMeasurable).norm
  have hlam_intOn : IntegrableOn (fun s : ℝ≥0 ↦ expOUMarketPriceOfRisk p (s : ℝ))
      (Set.Ioc 0 T) nnvolume :=
    integrableOn_nnvolume_of_continuous (hlam_cont.comp NNReal.continuous_coe) T
  have hy_dom (n : ℕ) (ω : Ω) : y n ω ≤ 2 * S_B ω + Mlam * (u : ℝ) := by
    have hbdd : BddAbove ((fun t ↦ |B t ω|) '' Set.Icc 0 T) :=
      (isCompact_Icc.image (hcB_all ω).abs).bddAbove
    have hσ_le_u : σn n ω ≤ u := min_le_left _ _
    have hσ_le_T : σn n ω ≤ T := hσ_le_u.trans huT
    have hBσ : |B (σn n ω) ω| ≤ S_B ω := le_csSup hbdd ⟨σn n ω, ⟨zero_le, hσ_le_T⟩, rfl⟩
    have hBu : |B u ω| ≤ S_B ω := le_csSup hbdd ⟨u, ⟨zero_le, huT⟩, rfl⟩
    have hdiff_B : |B (σn n ω) ω - B u ω| ≤ 2 * S_B ω := by
      have h1 := abs_sub (B (σn n ω) ω) (B u ω)
      linarith
    have hdiff_int :
        (∫ s in Set.Ioc 0 u, expOUMarketPriceOfRisk p (s : ℝ) ∂nnvolume) -
          (∫ s in Set.Ioc 0 (σn n ω), expOUMarketPriceOfRisk p (s : ℝ) ∂nnvolume) =
        ∫ s in Set.Ioc (σn n ω) u, expOUMarketPriceOfRisk p (s : ℝ) ∂nnvolume := by
      have hadd := setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hlam_intOn.mono_set (Set.Ioc_subset_Ioc_right hσ_le_T))
        (hlam_intOn.mono_set (Set.Ioc_subset_Ioc zero_le huT))
      rw [Set.Ioc_union_Ioc_eq_Ioc zero_le hσ_le_u] at hadd
      linarith
    have hdiff_int_abs :
        |(∫ s in Set.Ioc 0 (σn n ω), expOUMarketPriceOfRisk p (s : ℝ) ∂nnvolume) -
          ∫ s in Set.Ioc 0 u, expOUMarketPriceOfRisk p (s : ℝ) ∂nnvolume| ≤ Mlam * (u : ℝ) := by
      rw [abs_sub_comm, hdiff_int]
      calc |∫ s in Set.Ioc (σn n ω) u, expOUMarketPriceOfRisk p (s : ℝ) ∂nnvolume|
          ≤ ∫ s in Set.Ioc (σn n ω) u, |expOUMarketPriceOfRisk p (s : ℝ)| ∂nnvolume :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _ in Set.Ioc (σn n ω) u, Mlam ∂nnvolume :=
            setIntegral_mono_on (hlam_intOn.mono_set (Set.Ioc_subset_Ioc zero_le huT)).abs
              (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
              measurableSet_Ioc fun s hs ↦ hlam_bdd (hs.2.trans huT)
        _ = Mlam * ((u : ℝ) - (σn n ω : ℝ)) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc,
              ENNReal.coe_toReal, NNReal.coe_sub hσ_le_u, mul_comm]
        _ ≤ Mlam * (u : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ hMlam_nn
            linarith [NNReal.coe_nonneg (σn n ω)]
    dsimp only [y, B0_stop, B0]
    have halg : (B (σn n ω) ω + ∫ s in Set.Ioc 0 (σn n ω), expOUMarketPriceOfRisk p (s : ℝ)
        ∂nnvolume) - (B u ω + ∫ s in Set.Ioc 0 u, expOUMarketPriceOfRisk p (s : ℝ) ∂nnvolume) =
        (B (σn n ω) ω - B u ω) +
          ((∫ s in Set.Ioc 0 (σn n ω), expOUMarketPriceOfRisk p (s : ℝ) ∂nnvolume) -
            ∫ s in Set.Ioc 0 u, expOUMarketPriceOfRisk p (s : ℝ) ∂nnvolume) := by ring
    rw [halg]
    exact (abs_add_le _ _).trans (add_le_add hdiff_B hdiff_int_abs)
  let D_dom : Ω → ℝ := fun ω ↦ 2 * S_B ω + Mlam * (u : ℝ)
  have hD_memLp : MemLp D_dom 2 P := (hSB_memLp.const_mul 2).add (memLp_const _)
  have hD_sq_int : Integrable (fun ω ↦ D_dom ω ^ 2) P := hD_memLp.integrable_sq
  have hy_sq_int (n : ℕ) : Integrable (fun ω ↦ y n ω ^ 2) P :=
    hD_sq_int.mono' ((hy_meas n).pow 2) (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hy_dom n ω) 2)
  have hy_ev_zero (ω : Ω) : ∃ N : ℕ, ∀ n ≥ N, y n ω = 0 := by
    obtain ⟨N, hN⟩ := (expOU_hitting_bounds Z_bd hZ_cont hZ_0).2 T ω
    refine ⟨N, fun n hn ↦ ?_⟩
    have hu_le_stop : u ≤ expOUStopTime p W L0 T n ω := by
      rw [← WithTop.coe_le_coe, expOUStopTime_coe]
      exact le_min ((WithTop.coe_le_coe.mpr huT).trans (hN n hn).le) (WithTop.coe_le_coe.mpr huT)
    have hσ_eq_u : σn n ω = u := min_eq_left hu_le_stop
    dsimp only [y, B0_stop, B0]; rw [hσ_eq_u, sub_self, abs_zero]
  have hy_sq_tendsto : Tendsto (fun n ↦ ∫ ω, y n ω ^ 2 ∂P) atTop (𝓝 0) := by
    rw [← integral_zero (μ := P) Ω ℝ]
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ D_dom ω ^ 2)
      (fun n ↦ (hy_meas n).pow 2) hD_sq_int (fun n ↦ .of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hy_dom n ω) 2)
      (.of_forall fun ω ↦ ?_)
    obtain ⟨N, hN⟩ := hy_ev_zero ω
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    dsimp only; rw [hN n hn, zero_pow two_ne_zero]
  have hy_exp (α : ℝ) (hα : 0 < α) : ∃ C : ℝ, ∀ n,
      Integrable (fun ω ↦ Real.exp (2 * y n ω / α)) P ∧
        ∫ ω, Real.exp (2 * y n ω / α) ∂P ≤ C := by
    let c_exp : ℝ := 4 / α
    let A_exp : ℝ := Real.exp (2 * Mlam * (u : ℝ) / α)
    have hexp_SB : Integrable (fun ω ↦ A_exp * Real.exp (c_exp * S_B ω)) P :=
      (integrable_exp_const_mul_sSup_abs_brownian hB hcB T c_exp).const_mul A_exp
    refine ⟨∫ ω, A_exp * Real.exp (c_exp * S_B ω) ∂P, fun n ↦ ?_⟩
    have haesm : AEStronglyMeasurable (fun ω ↦ Real.exp (2 * y n ω / α)) P :=
      (Real.continuous_exp.comp
        ((continuous_const.mul continuous_id).div_const α)).comp_aestronglyMeasurable
        (hy_meas n)
    have hpt (ω : Ω) : Real.exp (2 * y n ω / α) ≤ A_exp * Real.exp (c_exp * S_B ω) := by
      dsimp only [A_exp]; rw [← Real.exp_add, Real.exp_le_exp]
      have h1 : 2 * y n ω / α ≤ 2 * (2 * S_B ω + Mlam * (u : ℝ)) / α :=
        div_le_div_of_nonneg_right (by linarith [hy_dom n ω]) hα.le
      refine h1.trans_eq ?_; dsimp only [c_exp]; ring
    have hint : Integrable (fun ω ↦ Real.exp (2 * y n ω / α)) P :=
      hexp_SB.mono' haesm (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hpt ω)
    exact ⟨hint, integral_mono hint hexp_SB hpt⟩
  obtain ⟨hy_Q, hy_tendsto⟩ := tendsto_integral_mul_of_klDiv_ne_top hkl hy_meas
    (fun _ _ ↦ abs_nonneg _) hy_sq_int hy_sq_tendsto hy_exp
  have hB0_int_Q : Integrable B0 Q := by
    refine ((hstop 0 u huT).1.norm.add (hy_Q 0)).mono' hB0_sm.aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    dsimp only [Pi.add_apply, y]; rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := abs_sub_le (B0 ω) (B0_stop 0 ω) 0; simp only [sub_zero] at h1
    linarith [abs_sub_comm (B0_stop 0 ω) (B0 ω)]
  refine ⟨hB0_int_Q, abs_nonpos_iff.mp (ge_of_tendsto hy_tendsto (.of_forall fun n ↦ ?_))⟩
  have hdiff_Q : ∫ ω, B0 ω ∂Q = ∫ ω, (B0 ω - B0_stop n ω) ∂Q := by
    rw [integral_sub hB0_int_Q (hstop n u huT).1, (hstop n u huT).2, sub_zero]
  rw [hdiff_Q]
  refine (abs_integral_le_integral_abs).trans_eq (integral_congr_ae (.of_forall fun ω ↦ ?_))
  dsimp only [y]; rw [abs_sub_comm]

/-! ### 2. Obligation B: Market-Price-of-Risk Orthogonality under Finite-Entropy EMMs -/

/-- **Obligation B (`expOU_marketPrice_itoIntegral_zero_expectation_under_emm`)**:
for `0 < s₀` and every equivalent martingale measure `Q ∈ ℳ^e` with finite relative entropy
`klDiv Q P ≠ ⊤`, `∫_0^T λ(s) dB_s` is `Q`-integrable and
`𝔼^Q[∫_0^T λ(s) dB_s + ∫_0^T λ(s)^2 ds] = 0`. -/
theorem expOU_marketPrice_itoIntegral_zero_expectation_under_emm {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (p : ExpOUParams) {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hB : IsFilteredPreBrownianReal ℱ B P)
    (hcB_all : ∀ ω, Continuous (fun t ↦ B t ω))
    (hW_adp : StronglyAdapted ℱ W) (hcW_all : ∀ ω, Continuous (fun t ↦ W t ω))
    (T : ℝ≥0) (Q : Measure Ω)
    (hQ : IsEquivMartingaleMeasure ℱ P T {expOUAssetPrice p s₀ hB W} Q)
    (hkl : InformationTheory.klDiv Q P ≠ ⊤) :
    Integrable (fun ω ↦
      hB.itoIntegral (fun t _ ↦ expOUMarketPriceOfRisk p (t : ℝ)) T ω) Q ∧
    ∫ ω, (hB.itoIntegral (fun t _ ↦ expOUMarketPriceOfRisk p (t : ℝ)) T ω +
      ∫ s in (0 : ℝ)..(T : ℝ), (expOUMarketPriceOfRisk p s) ^ 2) ∂Q = 0 := by
  have hP_prob : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hQ_prob : IsProbabilityMeasure Q := hQ.1.1
  have hQP : Q ≪ P := hQ.1.2.1
  have hcB : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω) := .of_forall hcB_all
  have hlam_cont : Continuous (expOUMarketPriceOfRisk p) :=
    (continuous_const.add (continuous_const.mul continuous_id')).div_const p.σ
  have hexp_u := expOU_girsanovBrownian_zero_expectation_under_emm p hs₀ hB hcB_all hW_adp
    hcW_all T Q hQ hkl
  have hSB_Q : Integrable (fun ω ↦ sSup ((fun t ↦ |B t ω|) '' Set.Icc 0 T)) Q :=
    integrable_sSup_abs_brownian_of_klDiv_ne_top hB hcB hkl T
  have hB_pred : IsStronglyPredictable ℱ B :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun t ↦ (hB.adapted t).stronglyMeasurable) hcB_all
  have hB_ito : IsItoProcess ℱ B P B (fun _ _ ↦ 0) (fun _ _ ↦ 1) := by
    refine ⟨hB, hcB, hB_pred, .of_forall hcB_all, stronglyMeasurable_const,
      .of_forall fun _ _ ↦ integrableOn_zero,
      (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
    filter_upwards [hB.eval_zero_ae_eq_zero,
      hB.localItoIntegral_const_indist hcB (stronglyMeasurable_const (b := (1 : ℝ)))] with
      ω hB0 hIto t
    have hIto_t := hIto t; simp only [hB0, sub_zero, one_mul] at hIto_t
    simp [hB0, hIto_t]
  let f : ℝ → ℝ → ℝ := fun t x ↦ expOUMarketPriceOfRisk p t * x
  have hf_c2 : ContDiff ℝ 2 (Function.uncurry f) := by
    change ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ ((p.μ + p.κ * q.1) / p.σ) * q.2)
    exact (((contDiff_const.add (contDiff_const.mul contDiff_fst)).div_const p.σ).mul contDiff_snd)
  have hdt (s x : ℝ) : deriv (fun r ↦ f r x) s = (p.κ / p.σ) * x := by
    have hd : HasDerivAt (fun r ↦ f r x) ((p.κ / p.σ) * x) s :=
      ((((hasDerivAt_id s).const_mul p.κ |>.const_add p.μ).div_const p.σ).mul_const x).congr_deriv
        (by simp)
    exact hd.deriv
  have hdx (s x : ℝ) : deriv (f s) x = expOUMarketPriceOfRisk p s := by
    have hd : HasDerivAt (f s) (expOUMarketPriceOfRisk p s) x :=
      ((hasDerivAt_id x).const_mul (expOUMarketPriceOfRisk p s)).congr_deriv (by simp)
    exact hd.deriv
  have hdxx (s x : ℝ) : deriv (deriv (f s)) x = 0 := by
    have hfun : deriv (f s) = fun _ ↦ expOUMarketPriceOfRisk p s := funext (hdx s)
    rw [hfun, deriv_const]
  have hito_ae : hB.itoIntegral (fun t _ ↦ expOUMarketPriceOfRisk p (t : ℝ)) T =ᵐ[P] fun ω ↦
      expOUMarketPriceOfRisk p (T : ℝ) * B T ω -
        ∫ s in Set.Ioc 0 T, (p.κ / p.σ) * B s ω ∂nnvolume := by
    have hsp := ito_formula_spacetime_ae_eq hB_ito hf_c2 T
    have hloc := (hB.localItoIntegral_eq_itoIntegral_indist hcB
      (brownianIntegrable_det_continuous hlam_cont)).ae_eq_eval T
    have hH_eq : (fun (s : ℝ≥0) ω' ↦ deriv (f (s : ℝ)) (B s ω') * 1) =
        fun (s : ℝ≥0) (_ : Ω) ↦ expOUMarketPriceOfRisk p (s : ℝ) := by
      ext s ω'; rw [hdx, mul_one]
    rw [hH_eq] at hsp
    filter_upwards [hsp, hloc, hB.eval_zero_ae_eq_zero] with ω hspω hlocω hB0
    have hsp' : expOUMarketPriceOfRisk p (T : ℝ) * B T ω =
        (∫ s in Set.Ioc 0 T, (p.κ / p.σ) * B s ω ∂nnvolume) +
          hB.itoIntegral (fun s _ ↦ expOUMarketPriceOfRisk p (s : ℝ)) T ω := by
      have hsub_0 : f 0 (B 0 ω) = 0 := by dsimp only [f]; rw [hB0, mul_zero]
      have hintegrand : (fun s : ℝ≥0 ↦
          deriv (fun r ↦ f r (B s ω)) (s : ℝ) + deriv (f (s : ℝ)) (B s ω) * 0 +
            (1 / 2) * deriv (deriv (f (s : ℝ))) (B s ω) * 1 ^ 2) =
          fun s : ℝ≥0 ↦ (p.κ / p.σ) * B s ω := by
        ext s; rw [hdt, hdxx]; ring
      rw [hsub_0, sub_zero, hintegrand, hlocω] at hspω
      exact hspω
    linarith
  let Λ (u : ℝ≥0) : ℝ := ∫ r in Set.Ioc 0 u, expOUMarketPriceOfRisk p (r : ℝ) ∂nnvolume
  let Λ_real (s : ℝ) : ℝ := ∫ r in (0 : ℝ)..s, expOUMarketPriceOfRisk p r
  have hΛ_eq (u : ℝ≥0) : Λ u = Λ_real (u : ℝ) :=
    integral_Ioc_nnvolume_eq_interval (expOUMarketPriceOfRisk p) u
  have hibp :
      expOUMarketPriceOfRisk p (T : ℝ) * Λ T =
        (∫ s in Set.Ioc 0 T, (p.κ / p.σ) * Λ s ∂nnvolume) +
          ∫ s in (0 : ℝ)..(T : ℝ), (expOUMarketPriceOfRisk p s) ^ 2 := by
    have hd_prod (s : ℝ) (_ : s ∈ uIcc (0 : ℝ) (T : ℝ)) :
        HasDerivAt (fun r ↦ expOUMarketPriceOfRisk p r * Λ_real r)
          ((p.κ / p.σ) * Λ_real s + (expOUMarketPriceOfRisk p s) ^ 2) s := by
      have hd1 : HasDerivAt (expOUMarketPriceOfRisk p) (p.κ / p.σ) s :=
        (((hasDerivAt_id s).const_mul p.κ |>.const_add p.μ).div_const p.σ).congr_deriv (by simp)
      have hd2 : HasDerivAt Λ_real (expOUMarketPriceOfRisk p s) s :=
        intervalIntegral.integral_hasDerivAt_right (hlam_cont.intervalIntegrable 0 s)
          (hlam_cont.stronglyMeasurableAtFilter _ _) hlam_cont.continuousAt
      refine (hd1.mul hd2).congr_deriv ?_
      ring
    have hint1 : IntervalIntegrable (fun s ↦ (p.κ / p.σ) * Λ_real s) volume 0 (T : ℝ) := by
      have hcont : Continuous Λ_real := intervalIntegral.continuous_primitive
        (fun a b ↦ hlam_cont.intervalIntegrable a b) 0
      exact (continuous_const.mul hcont).intervalIntegrable 0 (T : ℝ)
    have hint2 : IntervalIntegrable (fun s ↦ (expOUMarketPriceOfRisk p s) ^ 2) volume 0 (T : ℝ) :=
      (hlam_cont.pow 2).intervalIntegrable 0 (T : ℝ)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_prod (hint1.add hint2)
    have hΛ0 : Λ_real 0 = 0 := intervalIntegral.integral_same
    rw [hΛ0, mul_zero, sub_zero, intervalIntegral.integral_add hint1 hint2] at hftc
    have hdrift_eq : (∫ s in Set.Ioc 0 T, (p.κ / p.σ) * Λ s ∂nnvolume) =
        ∫ s in (0 : ℝ)..(T : ℝ), (p.κ / p.σ) * Λ_real s := by
      rw [← integral_Ioc_nnvolume_eq_interval (fun r ↦ (p.κ / p.σ) * Λ_real r) T]
      exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by rw [hΛ_eq s]
    rw [hΛ_eq T, hdrift_eq, ← hftc]
  let B_o (s : ℝ≥0) (ω : Ω) : ℝ := B s ω + Λ s
  let g (s : ℝ≥0) (ω : Ω) : ℝ := (p.κ / p.σ) * B_o s ω
  let μT : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc 0 T)
  have hμT_fin : IsFiniteMeasure μT :=
    ⟨by dsimp only [μT]; rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  obtain ⟨MΛ₀, hMΛ₀⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    (continuous_integral_Ioc_nnvolume (hlam_cont.comp NNReal.continuous_coe)).continuousOn
  let MΛ : ℝ := max MΛ₀ 0
  have hg_prod : Integrable (Function.uncurry g) (μT.prod Q) := by
    have hΛ_cont : Continuous Λ :=
      continuous_integral_Ioc_nnvolume (hlam_cont.comp NNReal.continuous_coe)
    have haesm : AEStronglyMeasurable (Function.uncurry g) (μT.prod Q) := by
      have hB_m : AEStronglyMeasurable (Function.uncurry B) (μT.prod Q) :=
        (hB_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable
      have hΛ_m : AEStronglyMeasurable (fun q : ℝ≥0 × Ω ↦ Λ q.1) (μT.prod Q) :=
        (hΛ_cont.measurable.comp measurable_fst).aestronglyMeasurable
      exact (hB_m.add hΛ_m).const_mul (p.κ / p.σ)
    have hdom_Q : Integrable (fun ω ↦ |p.κ / p.σ| * (sSup ((fun t ↦ |B t ω|) '' Set.Icc 0 T) +
        MΛ)) Q := (hSB_Q.add (integrable_const MΛ)).const_mul _
    refine (hdom_Q.comp_snd μT).mono' haesm ?_
    rw [← Measure.restrict_univ (μ := Q), Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with ⟨s, ω⟩ hs
    have hbdd : BddAbove ((fun t ↦ |B t ω|) '' Set.Icc 0 T) :=
      (isCompact_Icc.image (hcB_all ω).abs).bddAbove
    have hBs : |B s ω| ≤ sSup ((fun t ↦ |B t ω|) '' Set.Icc 0 T) :=
      le_csSup hbdd ⟨s, Set.Ioc_subset_Icc_self hs.1, rfl⟩
    have hΛs : |Λ s| ≤ MΛ := by
      have h1 := hMΛ₀ s (Set.Ioc_subset_Icc_self hs.1)
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left _ _)
    dsimp only [Function.uncurry, g, B_o]
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hBs hΛs)) (abs_nonneg _)
  have hg_Q : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 T, g s ω ∂nnvolume) Q :=
    hg_prod.integral_prod_right
  have hrewrite : (fun ω ↦
      hB.itoIntegral (fun t _ ↦ expOUMarketPriceOfRisk p (t : ℝ)) T ω +
        ∫ s in (0 : ℝ)..(T : ℝ), (expOUMarketPriceOfRisk p s) ^ 2) =ᵐ[Q] fun ω ↦
      expOUMarketPriceOfRisk p (T : ℝ) * B_o T ω -
        ∫ s in Set.Ioc 0 T, g s ω ∂nnvolume := by
    filter_upwards [hQP hito_ae] with ω hω
    have hB_int : IntegrableOn (fun s : ℝ≥0 ↦ (p.κ / p.σ) * B s ω) (Set.Ioc 0 T) nnvolume :=
      integrableOn_nnvolume_of_continuous (continuous_const.mul (hcB_all ω)) T
    have hΛ_int : IntegrableOn (fun s : ℝ≥0 ↦ (p.κ / p.σ) * Λ s) (Set.Ioc 0 T) nnvolume :=
      integrableOn_nnvolume_of_continuous
        (continuous_const.mul (continuous_integral_Ioc_nnvolume
          (hlam_cont.comp NNReal.continuous_coe))) T
    have hsub_int : (∫ s in Set.Ioc 0 T, g s ω ∂nnvolume) =
        (∫ s in Set.Ioc 0 T, (p.κ / p.σ) * B s ω ∂nnvolume) +
          ∫ s in Set.Ioc 0 T, (p.κ / p.σ) * Λ s ∂nnvolume := by
      rw [← integral_add hB_int hΛ_int]
      exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
        dsimp only [g, B_o]; ring
    rw [hω, hsub_int]
    dsimp only [B_o]
    linarith [hibp]
  have hrhs_int : Integrable (fun ω ↦ expOUMarketPriceOfRisk p (T : ℝ) * B_o T ω -
      ∫ s in Set.Ioc 0 T, g s ω ∂nnvolume) Q :=
    ((hexp_u T le_rfl).1.const_mul _).sub hg_Q
  have hito_plus_int : Integrable (fun ω ↦
      hB.itoIntegral (fun t _ ↦ expOUMarketPriceOfRisk p (t : ℝ)) T ω +
        ∫ s in (0 : ℝ)..(T : ℝ), (expOUMarketPriceOfRisk p s) ^ 2) Q :=
    hrhs_int.congr hrewrite.symm
  refine ⟨(hito_plus_int.sub
    (integrable_const (∫ s in (0 : ℝ)..(T : ℝ), (expOUMarketPriceOfRisk p s) ^ 2))).congr
      (.of_forall fun ω ↦ by dsimp only [Pi.sub_apply]; ring), ?_⟩
  rw [integral_congr_ae hrewrite, integral_sub ((hexp_u T le_rfl).1.const_mul _) hg_Q,
    integral_const_mul, (hexp_u T le_rfl).2, mul_zero, zero_sub]
  have hswap : ∫ ω, (∫ s in Set.Ioc 0 T, g s ω ∂nnvolume) ∂Q =
      ∫ s in Set.Ioc 0 T, (∫ ω, g s ω ∂Q) ∂nnvolume :=
    (integral_integral_swap hg_prod).symm
  have hinner_zero : ∫ s in Set.Ioc 0 T, (∫ ω, g s ω ∂Q) ∂nnvolume = 0 := by
    have heq0 : Set.EqOn (fun s ↦ ∫ ω, g s ω ∂Q) (fun _ ↦ 0) (Set.Ioc 0 T) := fun s hs ↦ by
      dsimp only [g, B_o]
      rw [integral_const_mul, (hexp_u s hs.2).2, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioc heq0, integral_zero]
  rw [hswap, hinner_zero, neg_zero]

end Papers.arxiv_2501_02396

end
