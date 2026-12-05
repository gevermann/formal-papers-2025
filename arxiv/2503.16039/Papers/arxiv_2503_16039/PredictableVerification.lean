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

public import Papers.arxiv_2503_16039.JumpExpectation
public import Papers.arxiv_2503_16039.MeyerMarket
public import Papers.arxiv_2503_16039.PredictableCampbell
public import Papers.arxiv_2503_16039.PredictableGrid

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.StochasticExponential
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Probability.BrownianMotion.GridExponential
import TauCeti.Probability.Finance.SimpleStrategy.Basic
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.Predictable.Measure

/-!
# General Predictable Jump-Diffusion Verification Bounds

General predictable jump-diffusion verification expectation upper bounds for `arXiv:2503.16039`
(Bank & Sedrakjan), handling both nonnegative (`integral_predictableExpLevy_le_of_nonneg`,
`α ∈ (0, 1)`) and nonpositive (`integral_predictableExpLevy_le_of_nonpos_trunc`,
`integral_predictableExpLevy_le_of_nonpos`, `integral_predictableExpLevy_le_of_nonpos_of_mem_all`,
`α > 1`) regimes over bounded `ℱ.predictable ⊗ ℬ(ℝ)`-measurable strategies.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_16039

section PredictableVerification

section PrivateVerification

variable {ι Ω E : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} [MeasurableSpace E]
  {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
  {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E}

private lemma integral_predictableExpLevy_le_core [IsFiniteMeasure ν]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hN_adap : ∀ s : ℝ≥0, ∀ A : Set (ℝ≥0 × E), MeasurableSet A →
      A ⊆ Set.Ioc 0 s ×ˢ Set.univ → Measurable[ℱ s] (fun ω ↦ N ω A))
    (hN_indep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ)) inferInstance) (ℱ s) P)
    (h_indep_BN : IndepFun (fun ω k t ↦ B k t ω) N P) (hBN_joint : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → Indep
      ((MeasurableSpace.comap (fun ω k ↦ B k t ω - B k s ω) inferInstance) ⊔ (MeasurableSpace.comap
        (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ)) inferInstance)) (ℱ s) P)
    (T : ℝ≥0) {ζ : E → ℝ} (hζ_meas : Measurable ζ) {S : Finset ℝ} (h0S : (0 : ℝ) ∈ S)
    (hζS : ∀ e, ζ e ∈ S) {l u : ℝ → ℝ} (hlu : ∀ z ∈ S, l z ≤ u z) {φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ}
    (hφ_meas : Measurable[ℱ.predictable.prod inferInstance] φ_hat)
    (hφ_mem : ∀ s ≤ T, ∀ ω, ∀ z ∈ S, φ_hat ((s, ω), z) ∈ Set.Icc (l z) (u z))
    (c_lin c_const : ι → ℝ) {drift0 : ℝ → ℝ}
    (hdrift0_cont : ContinuousOn drift0 (Set.Icc (l 0) (u 0)))
    {G : ℝ → ℝ → E → ℝ} (hG_meas : ∀ z ∈ S, Measurable (Function.uncurry (G z))) {δ : ℝ}
    (hδ_pos : 0 < δ) {M_maj : E → ℝ} (hM_meas : Measurable M_maj) (hM_ge : ∀ e, 1 ≤ M_maj e)
    (hM_int : Integrable M_maj ν) (hG_props : ∀ z ∈ S, ∀ᵐ e ∂ν,
      (∀ φ ∈ Set.Icc (l z) (u z), δ ≤ G z φ e ∧ G z φ e ≤ M_maj e) ∧
        ContinuousOn (fun φ ↦ G z φ e) (Set.Icc (l z) (u z))) {V₀ K_drift : ℝ}
    (hSign : (0 ≤ V₀ ∧ ∀ ψ : ℝ → ℝ, (∀ z ∈ S, ψ z ∈ Set.Icc (l z) (u z)) →
        drift0 (ψ 0) + ∫ e, (G (ζ e) (ψ (ζ e)) e - 1) ∂ν ≤ 0) ∨
      (V₀ ≤ 0 ∧ 0 ≤ K_drift ∧ Integrable (fun e ↦ (M_maj e) ^ 3) ν ∧ ∀ ψ : ℝ → ℝ,
        (∀ z ∈ S, ψ z ∈ Set.Icc (l z) (u z)) →
          drift0 (ψ 0) + ∫ e, (G (ζ e) (ψ (ζ e)) e - 1) ∂ν ∈ Set.Icc 0 K_drift)) :
    Integrable (fun ω ↦
      V₀ * Real.exp (∫ s in Set.Ioc 0 T, drift0 (φ_hat ((s, ω), 0)) ∂nnvolume) *
        (∏ k : ι, (hB.coord_isFilteredPreBrownianReal k).stochasticExp
          (fun s ω' ↦ if s ≤ T then c_lin k * φ_hat ((s, ω'), 0) + c_const k else 0) T ω) *
        Real.exp (∫ p in Set.Ioc 0 T ×ˢ Set.univ,
          Real.log (G (ζ p.2) (φ_hat ((p.1, ω), ζ p.2)) p.2) ∂(N ω))) P ∧
      ∫ ω, V₀ * Real.exp (∫ s in Set.Ioc 0 T, drift0 (φ_hat ((s, ω), 0)) ∂nnvolume) *
        (∏ k : ι, (hB.coord_isFilteredPreBrownianReal k).stochasticExp
          (fun s ω' ↦ if s ≤ T then c_lin k * φ_hat ((s, ω'), 0) + c_const k else 0) T ω) *
        Real.exp (∫ p in Set.Ioc 0 T ×ˢ Set.univ,
          Real.log (G (ζ p.2) (φ_hat ((p.1, ω), ζ p.2)) p.2) ∂(N ω)) ∂P ≤ V₀ := by
  classical
  have := hB.isProbabilityMeasure
  let Good (e : E) := ∀ z ∈ S, (∀ φ ∈ Set.Icc (l z) (u z), δ ≤ G z φ e ∧ G z φ e ≤ M_maj e) ∧
    ContinuousOn (fun φ ↦ G z φ e) (Set.Icc (l z) (u z))
  let Bad : Set E := toMeasurable ν {e | ¬ Good e}
  have hBad_meas : MeasurableSet Bad := measurableSet_toMeasurable ν _
  have hBad_null : ν Bad = 0 :=
    (measure_toMeasurable _).trans (ae_iff.mp ((ae_ball_iff S.countable_toSet).mpr hG_props))
  have hGood_of {e : E} (he : e ∉ Bad) : Good e := by_contra fun h ↦ he (subset_toMeasurable ν _ h)
  let δ' : ℝ := min δ 1; have hδ' : 0 < δ' := lt_min hδ_pos one_pos
  let g_pt (z φ : ℝ) (e : E) := if e ∈ Bad then 1 else G z (clampIcc (l z) (u z) φ) e
  have hg_meas (z : ℝ) (hz : z ∈ S) : Measurable (Function.uncurry (g_pt z)) :=
    Measurable.ite (hBad_meas.preimage measurable_snd) measurable_const ((hG_meas z hz).comp
      (((continuous_clampIcc (l z) (u z)).measurable.comp measurable_fst).prodMk measurable_snd))
  let L_bound (e : E) := max 1 (max |Real.log δ'| (M_maj e))
  have hL_meas : Measurable L_bound := measurable_const.max (measurable_const.max hM_meas)
  have hL_int : Integrable L_bound ν := ((integrable_const (1 + |Real.log δ'|)).add hM_int).mono'
    hL_meas.stronglyMeasurable.aestronglyMeasurable (.of_forall fun e ↦ by
      rw [Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _))]; dsimp only [Pi.add_apply]
      exact max_le (by linarith [abs_nonneg (Real.log δ'), hM_ge e])
        (max_le (by linarith [hM_ge e]) (by linarith [abs_nonneg (Real.log δ')])))
  have hg_bd (e : E) (z : ℝ) (hz : z ∈ S) (φ : ℝ) :
      δ' ≤ g_pt z φ e ∧ g_pt z φ e ≤ M_maj e ∧ |Real.log (g_pt z φ e)| ≤ L_bound e := by
    have h12 : δ' ≤ g_pt z φ e ∧ g_pt z φ e ≤ M_maj e := by
      by_cases he : e ∈ Bad
      · simpa only [g_pt, he, ↓reduceIte] using ⟨min_le_right _ _, hM_ge e⟩
      · obtain ⟨hlo, hhi⟩ := (hGood_of he z hz).1 _ (clampIcc_mem (hlu z hz) φ)
        simpa only [g_pt, he, ↓reduceIte] using ⟨(min_le_left _ _).trans hlo, hhi⟩
    refine ⟨h12.1, h12.2, ?_⟩
    by_cases h1 : g_pt z φ e < 1
    · rw [abs_of_neg (Real.log_neg (hδ'.trans_le h12.1) h1)]
      exact (show -Real.log (g_pt z φ e) ≤ |Real.log δ'| by
        rw [abs_of_nonpos (Real.log_nonpos hδ'.le (min_le_right _ _))]
        linarith [Real.log_le_log hδ' h12.1]).trans ((le_max_left _ _).trans (le_max_right _ _))
    · rw [abs_of_nonneg (Real.log_nonneg (not_lt.mp h1))]
      exact ((Real.log_le_log (hδ'.trans_le h12.1) h12.2).trans ((Real.log_le_sub_one_of_pos
        (zero_lt_one.trans_le (hM_ge e))).trans (by linarith))).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  have hg_cont (e : E) (z : ℝ) (hz : z ∈ S) : Continuous (fun φ ↦ g_pt z φ e) := by
    by_cases he : e ∈ Bad <;> simp only [g_pt, he, ↓reduceIte]
    · exact continuous_const
    · exact (hGood_of he z hz).2.comp_continuous (continuous_clampIcc (l z) (u z))
        (clampIcc_mem (hlu z hz))
  let drift0_c (x : ℝ) := drift0 (clampIcc (l 0) (u 0) x)
  have hdrift0_c_cont : Continuous drift0_c :=
    hdrift0_cont.comp_continuous (continuous_clampIcc (l 0) (u 0)) (clampIcc_mem (hlu 0 h0S))
  obtain ⟨x_max, -, hx_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (hlu 0 h0S)) hdrift0_cont.abs
  let K_drift0 : ℝ := |drift0 x_max|
  have hdrift0_bd (x : ℝ) : |drift0_c x| ≤ K_drift0 := hx_max (clampIcc_mem (hlu 0 h0S) x)
  have hSign' : (0 ≤ V₀ ∧ ∀ v : ↥S → ℝ, (∀ z, v z ∈ Set.Icc (l z.1) (u z.1)) →
        drift0_c (v ⟨0, h0S⟩) + ∫ e, (jumpEval ζ S hζS g_pt v e - 1) ∂ν ≤ 0) ∨
      (V₀ ≤ 0 ∧ 0 ≤ K_drift ∧ ∀ v : ↥S → ℝ, (∀ z, v z ∈ Set.Icc (l z.1) (u z.1)) →
        drift0_c (v ⟨0, h0S⟩) + ∫ e, (jumpEval ζ S hζS g_pt v e - 1) ∂ν ∈ Set.Icc 0 K_drift) := by
    let ψ_of (v : ↥S → ℝ) (z : ℝ) : ℝ := if hz : z ∈ S then v ⟨z, hz⟩ else 0
    have heq (v : ↥S → ℝ) (hv : ∀ z, v z ∈ Set.Icc (l z.1) (u z.1)) :
        drift0_c (v ⟨0, h0S⟩) + ∫ e, (jumpEval ζ S hζS g_pt v e - 1) ∂ν =
        drift0 (ψ_of v 0) + ∫ e, (G (ζ e) (ψ_of v (ζ e)) e - 1) ∂ν := by
      simp only [drift0_c, ψ_of, h0S, ↓reduceDIte, clampIcc_eq_self (hv ⟨0, h0S⟩)]
      congr 1; refine integral_congr_ae ((by rw [ae_iff]; simpa using hBad_null :
        ∀ᵐ e ∂ν, e ∉ Bad).mono fun e he ↦ ?_)
      simp only [jumpEval_apply, g_pt, ite_eq_right_iff.mpr fun h ↦ absurd h he, hζS e, ↓reduceDIte,
        clampIcc_eq_self (hv ⟨ζ e, hζS e⟩)]
    rcases hSign with ⟨hV0, hle⟩ | ⟨hV0, hK, _, hmem⟩
    · exact .inl ⟨hV0, fun v hv ↦ (heq v hv).symm ▸
        hle (ψ_of v) fun z hz ↦ by simpa [ψ_of, hz] using hv ⟨z, hz⟩⟩
    · exact .inr ⟨hV0, hK, fun v hv ↦ (heq v hv).symm ▸
        hmem (ψ_of v) fun z hz ↦ by simpa [ψ_of, hz] using hv ⟨z, hz⟩⟩
  obtain ⟨n, τ, a, hτ0, hτT, hτ_mono, _, ha_sm, ha_mem, hconv⟩ :=
    exists_common_grid_simpleHolding_mem_Icc (P := P) hlu hφ_meas hφ_mem
  let sh (m : ℕ) (s : ℝ≥0) (ω : Ω) (z : ℝ) :=
    simpleHolding (τ m) (n m) (fun j ω' ↦ a m j ω' z) s ω
  let v_m (m j : ℕ) (ω : Ω) : ↥S → ℝ := fun z ↦ a m j ω z.1
  let drift_ex (v : ↥S → ℝ) := drift0_c (v ⟨0, h0S⟩) + ∫ e, (jumpEval ζ S hζS g_pt v e - 1) ∂ν
  let fB_seg (m j : ℕ) (ω : Ω) := ∏ k : ι, Real.exp ((c_lin k * a m j ω 0 + c_const k) *
    (B k (τ m (j + 1)) ω - B k (τ m j) ω) - (c_lin k * a m j ω 0 + c_const k) ^ 2 *
    ((τ m (j + 1) : ℝ) - τ m j) / 2)
  let fN_seg (m j : ℕ) (ω : Ω) := Real.exp (poissonLogMap ζ S hζS g_pt L_bound (v_m m j ω)
    ((N ω).restrict (Set.Ioc (τ m j) (τ m (j + 1)) ×ˢ Set.univ)) -
    ((τ m (j + 1) : ℝ) - τ m j) * ∫ e, (jumpEval ζ S hζS g_pt (v_m m j ω) e - 1) ∂ν)
  let V_m (m : ℕ) (ω : Ω) := V₀ * ∏ j ∈ range (n m),
    Real.exp (((τ m (j + 1) : ℝ) - τ m j) * drift_ex (v_m m j ω)) * (fB_seg m j ω * fN_seg m j ω)
  have hgrid (m : ℕ) := grid_step_ind hB hN hN_adap hN_indep h_indep_BN hBN_joint hζ_meas h0S hζS
    hdrift0_c_cont hg_meas hδ' hM_int hL_meas hL_int hg_bd hg_cont c_lin c_const (hτ_mono m)
    (ha_sm m) (ha_mem m) hSign' (n m) le_rfl
  have hae_L_T := ae_integrableOn_L_bound_poisson hN hN_indep (s := 0) (t := T) hL_meas hL_int
  have hVm_rew (m : ℕ) : V_m m =ᵐ[P] fun ω ↦
      V₀ * Real.exp (∫ s in Set.Ioc 0 T, drift0_c (sh m s ω 0) ∂nnvolume) *
        (∏ k : ι, gridExponential (τ m) (fun j ω' ↦ c_lin k * a m j ω' 0 + c_const k)
          (B k) (n m) ω) * Real.exp (∫ p in Set.Ioc 0 T ×ˢ Set.univ,
            Real.log (g_pt (ζ p.2) (sh m p.1 ω (ζ p.2)) p.2) ∂(N ω)) := by
    filter_upwards [hae_L_T] with ω hω
    have hterm (j : ℕ) : Real.exp (((τ m (j + 1) : ℝ) - τ m j) * drift_ex (v_m m j ω)) *
        (fB_seg m j ω * fN_seg m j ω) =
        Real.exp (((τ m (j + 1) : ℝ) - τ m j) * drift0_c (a m j ω 0)) * fB_seg m j ω *
        Real.exp (poissonLogMap ζ S hζS g_pt L_bound (v_m m j ω)
          ((N ω).restrict (Set.Ioc (τ m j) (τ m (j + 1)) ×ˢ Set.univ))) := by
      dsimp only [fN_seg, drift_ex, v_m]
      rw [mul_assoc (Real.exp _) (fB_seg m j ω), mul_left_comm _ (fB_seg m j ω),
        mul_left_comm (Real.exp _) (fB_seg m j ω)]; simp_rw [← Real.exp_add]; congr 2; ring
    have hdr := hτT m ▸ setIntegral_simpleHolding_comp (hτ0 m) (hτ_mono m) (fun j ω' ↦ a m j ω' 0)
      hdrift0_c_cont.measurable hdrift0_bd ω (n m) le_rfl
    have hpoi := hτT m ▸ setIntegral_poisson_log_simpleHolding N hζS
      (fun e z hz φ ↦ (hg_bd e z hz φ).2.2) hg_meas hζ_meas (hτ0 m) (hτ_mono m) (a m)
      (hτT m ▸ hω) (n m) le_rfl
    dsimp only [V_m]; simp_rw [hterm, Finset.prod_mul_distrib]; dsimp only [fB_seg]
    rw [Finset.prod_comm, ← Real.exp_sum, ← Real.exp_sum, ← hdr, ← hpoi, ← mul_assoc, ← mul_assoc]
    congr 2; exact Finset.prod_congr rfl fun k _ ↦ by rw [gridExponential_def, Real.exp_sum]
  let H_tr (k : ι) (s : ℝ≥0) (ω : Ω) := if s ≤ T then c_lin k * φ_hat ((s, ω), 0) + c_const k else 0
  have hHtr_pred (k : ι) :=
    isStronglyPredictable_lin_phi0_Iic (T := T) hφ_meas (c_lin k) (c_const k)
  let Kθ (k : ι) : ℝ := |c_lin k| * max |l 0| |u 0| + |c_const k|
  have hHtr_bi (k : ι) : BrownianIntegrable ℱ P (H_tr k) := ⟨hHtr_pred k, fun _ ↦ MemLp.of_bound
    ((hHtr_pred k).mono ℱ.predictable_le_prod).aestronglyMeasurable (Kθ k) (.of_forall fun p ↦ by
      dsimp only [Function.uncurry, H_tr]; rw [Real.norm_eq_abs]; split_ifs with hs
      · exact abs_lin_phi_le (hφ_mem p.1 hs p.2 0 h0S)
      · rw [abs_zero]; positivity)⟩
  let θ_m (m : ℕ) (k : ι) (j : ℕ) (ω : Ω) : ℝ := c_lin k * a m j ω 0 + c_const k
  have hθm_sm (m : ℕ) (k : ι) (j : ℕ) (hj : j < n m) :
      StronglyMeasurable[ℱ (τ m j)] (θ_m m k j) := ((ha_sm m j hj 0 h0S).const_mul _).add_const _
  have hθm_bd (m : ℕ) (k : ι) (j : ℕ) (hj : j < n m) (ω : Ω) : |θ_m m k j ω| ≤ Kθ k :=
    abs_lin_phi_le (ha_mem m j hj ω 0 h0S)
  have hθm_bi (m : ℕ) (k : ι) : BrownianIntegrable ℱ P (simpleHolding (τ m) (n m) (θ_m m k)) :=
    brownianIntegrable_simpleHolding (P := P) (hθm_sm m k) fun j hj ↦ MemLp.of_bound
      ((hθm_sm m k j hj).mono (ℱ.le _)).aestronglyMeasurable (Kθ k)
      (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hθm_bd m k j hj ω)
  have herr_k (k : ι) : Tendsto (fun m ↦ eLpNorm (Function.uncurry
      (simpleHolding (τ m) (n m) (θ_m m k)) - Function.uncurry (H_tr k)) 2
      ((timeMeasure T).prod P)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (mul_zero (ENNReal.ofReal |c_lin k|) ▸ ENNReal.Tendsto.const_mul (hconv 0 h0S)
        (Or.inr ENNReal.ofReal_ne_top)) (fun _ ↦ bot_le) fun m ↦
      (eLpNorm_mono_ae (p := 2) (((hθm_bi m k).memLp_timeMeasure T).aestronglyMeasurable.sub
        ((hHtr_bi k).memLp_timeMeasure T).aestronglyMeasurable)
        (g := fun p : ℝ≥0 × Ω ↦ |c_lin k| * (sh m p.1 p.2 0 - φ_hat (p, 0))) ?_).trans_eq
        (by rw [show (fun p : ℝ≥0 × Ω ↦ |c_lin k| * (sh m p.1 p.2 0 - φ_hat (p, 0))) =
          |c_lin k| • _ from rfl, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_abs])
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (by rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc)] with ⟨s, ω⟩ hs
    obtain ⟨j, hj, hsj⟩ := exists_mem_Ioc_grid (hτ0 m) ((hτT m).symm ▸ hs)
    simp only [Pi.sub_apply, Function.uncurry_apply_pair, sh, simpleHolding_of_mem_Ioc
      (hτ_mono m |>.monotoneOn _) hj hsj ω, θ_m, H_tr, hs.2, ↓reduceIte, Real.norm_eq_abs]
    rw [show (c_lin k * a m j ω 0 + c_const k) - (c_lin k * φ_hat ((s, ω), 0) + c_const k) =
      c_lin k * (a m j ω 0 - φ_hat ((s, ω), 0)) from by ring, abs_mul, abs_mul, abs_abs]
  have hgrid_eq_exp (m : ℕ) (k : ι) (ω : Ω) :
      gridExponential (τ m) (θ_m m k) (B k) (n m) ω = Real.exp (simpleGains (τ m) (n m)
        (θ_m m k) (B k) T ω - (1 / 2) * itoQuadVar (simpleHolding (τ m) (n m) (θ_m m k)) T ω) := by
    rw [gridExponential_def, ← hτT m, simpleGains_apply_eq_sum (hτ_mono m |>.monotoneOn _) le_rfl,
      itoQuadVar_apply, nnvolume_def, setIntegral_sq_simpleHolding (hτ_mono m |>.monotoneOn _)]
    congr 1; simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [min_eq_left (NNReal.coe_le_coe.mpr ((hτ_mono m) (Finset.mem_range.mp hj))),
      min_eq_left (NNReal.coe_le_coe.mpr ((hτ_mono m) (Nat.le_of_lt (Finset.mem_range.mp hj))))]
    ring
  obtain ⟨ψ₀, hψ₀, hφ_sub_ae⟩ := exists_subseq_ae_tendsto_finset S fun z hz ↦
    tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2) (hconv z hz)
  have : IsFiniteMeasure (timeMeasure T) := ⟨by rw [timeMeasure_univ]; exact ENNReal.coe_lt_top⟩
  have htm : timeMeasure T = nnvolume.restrict (Set.Ioc 0 T) := by
    rw [timeMeasure_def, nnvolume_def]
  let I_dr (m : ℕ) (ω : Ω) := ∫ s in Set.Ioc 0 T, drift0_c (sh m s ω 0) ∂nnvolume
  let I_dr_lim (ω : Ω) := ∫ s in Set.Ioc 0 T, drift0_c (φ_hat ((s, ω), 0)) ∂nnvolume
  have hm_phi0 : Measurable fun p : ℝ≥0 × Ω ↦ φ_hat (p, 0) :=
    (hφ_meas.mono (MeasurableSpace.prod_mono ℱ.predictable_le_prod le_rfl) le_rfl).comp
      (measurable_id.prodMk measurable_const)
  have hm_sh0 (m : ℕ) : Measurable fun p : ℝ≥0 × Ω ↦ sh m p.1 p.2 0 :=
    ((isStronglyPredictable_simpleHolding (ℱ := ℱ) (τ := τ m) (n := n m)
      fun j hj ↦ ha_sm m j hj 0 h0S).mono ℱ.predictable_le_prod).measurable
  have hI_sm {f : ℝ≥0 × Ω → ℝ} (hm : Measurable f) :
      StronglyMeasurable fun ω ↦ ∫ s in Set.Ioc 0 T, drift0_c (f (s, ω)) ∂nnvolume := by
    rw [← htm]; exact StronglyMeasurable.integral_prod_left (f := fun s ω ↦ drift0_c (f (s, ω)))
      (hdrift0_c_cont.measurable.comp hm).stronglyMeasurable
  have hdrift_in_meas : TendstoInMeasure P (fun r ↦ I_dr (ψ₀ r)) atTop I_dr_lim := by
    let F_dr (r : ℕ) (p : ℝ≥0 × Ω) := |drift0_c (sh (ψ₀ r) p.1 p.2 0) - drift0_c (φ_hat (p, 0))|
    have hm_dr (r : ℕ) : AEStronglyMeasurable (F_dr r) ((timeMeasure T).prod P) :=
      ((hdrift0_c_cont.measurable.comp (hm_sh0 (ψ₀ r))).sub
        (hdrift0_c_cont.measurable.comp hm_phi0)).norm.stronglyMeasurable.aestronglyMeasurable
    have hbd_dr (r : ℕ) : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), ‖F_dr r p‖ ≤ 2 * K_drift0 :=
      .of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans
          ((add_le_add (hdrift0_bd _) (hdrift0_bd _)).trans_eq (two_mul _).symm)
    have hs_int {f : ℝ≥0 × Ω → ℝ} (hm : Measurable f) (ω : Ω) :
        Integrable (fun s ↦ drift0_c (f (s, ω))) (timeMeasure T) :=
      Integrable.of_bound ((hdrift0_c_cont.measurable.comp hm).comp
        (measurable_id.prodMk measurable_const)).stronglyMeasurable.aestronglyMeasurable
        K_drift0 (.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hdrift0_bd _)
    have hpt_le (r : ℕ) (ω : Ω) :
        |I_dr (ψ₀ r) ω - I_dr_lim ω| ≤ ∫ s, F_dr r (s, ω) ∂(timeMeasure T) := by
      dsimp only [I_dr, I_dr_lim, F_dr]
      rw [← htm, ← integral_sub (hs_int (hm_sh0 (ψ₀ r)) ω) (hs_int hm_phi0 ω)]
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm fun s ↦
        drift0_c (sh (ψ₀ r) s ω 0) - drift0_c (φ_hat ((s, ω), 0))
    have hint_f (r : ℕ) := (integrable_const (2 * K_drift0)).mono' (hm_dr r) (hbd_dr r)
    have hdiff_int (r : ℕ) : Integrable (fun ω ↦ I_dr (ψ₀ r) ω - I_dr_lim ω) P :=
      (hint_f r).integral_prod_right.mono' ((hI_sm (hm_sh0 (ψ₀ r))).sub
        (hI_sm hm_phi0)).aestronglyMeasurable (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; exact hpt_le r ω)
    refine tendstoInMeasure_of_tendsto_integral_abs hdiff_int
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
        simpa [integral_zero] using tendsto_integral_of_dominated_convergence (f := fun _ ↦ (0 : ℝ))
          (fun _ ↦ 2 * K_drift0) hm_dr (integrable_const _) hbd_dr ((hφ_sub_ae 0 h0S).mono
            fun p hp ↦ by simpa only [F_dr, Function.comp_apply, sub_self, norm_zero,
              Real.norm_eq_abs] using (((hdrift0_c_cont.tendsto (φ_hat (p, 0))).comp hp).sub
                (tendsto_const_nhds : Tendsto (fun _ ↦ drift0_c (φ_hat (p, 0))) atTop (𝓝 _))).norm))
        (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun r ↦ by
          rw [integral_prod_symm _ (hint_f r)]
          exact integral_mono (hdiff_int r).abs (hint_f r).integral_prod_right (hpt_le r))
  let J_poi (m : ℕ) (ω : Ω) := ∫ p in Set.Ioc 0 T ×ˢ Set.univ,
    Real.log (g_pt (ζ p.2) (sh m p.1 ω (ζ p.2)) p.2) ∂(N ω)
  let J_poi_lim (ω : Ω) := ∫ p in Set.Ioc 0 T ×ˢ Set.univ,
    Real.log (g_pt (ζ p.2) (φ_hat ((p.1, ω), ζ p.2)) p.2) ∂(N ω)
  let F_poi (r : ℕ) (q : (ℝ≥0 × Ω) × E) :=
    Real.log (g_pt (ζ q.2) (sh (ψ₀ r) q.1.1 q.1.2 (ζ q.2)) q.2)
  let F_poi_lim (q : (ℝ≥0 × Ω) × E) := Real.log (g_pt (ζ q.2) (φ_hat (q.1, ζ q.2)) q.2)
  have hF_poi_m (r : ℕ) : Measurable[ℱ.predictable.prod inferInstance] (F_poi r) :=
    measurable_log_g_comp hζ_meas hζS hg_meas fun z hz ↦
      (isStronglyPredictable_simpleHolding fun j hj ↦ ha_sm (ψ₀ r) j hj z hz).measurable
  have hF_lim_m : Measurable[ℱ.predictable.prod inferInstance] F_poi_lim :=
    measurable_log_g_comp hζ_meas hζS hg_meas (f := fun z p ↦ φ_hat (p, z)) fun z _ ↦
      hφ_meas.comp (@Measurable.prodMk (ℝ≥0 × Ω) ℱ.predictable (ℝ≥0 × Ω) ℝ ℱ.predictable
        inferInstance _ _ (@measurable_id (ℝ≥0 × Ω) ℱ.predictable) measurable_const)
  have hL_prod := hL_int.comp_snd ((timeMeasure T).prod P)
  have hF_bd (r : ℕ) : ∀ᵐ q ∂(((timeMeasure T).prod P).prod ν), ‖F_poi r q‖ ≤ L_bound q.2 :=
    .of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact (hg_bd q.2 (ζ q.2) (hζS q.2) _).2.2
  have hJ_lim_int := integrable_integral_poisson_predictable hN hN_indep T hF_lim_m <|
    hL_prod.mono' ((hF_lim_m.mono (MeasurableSpace.prod_mono ℱ.predictable_le_prod le_rfl)
      le_rfl).stronglyMeasurable.aestronglyMeasurable) (.of_forall fun q ↦ by
        rw [Real.norm_eq_abs]; exact (hg_bd q.2 (ζ q.2) (hζS q.2) _).2.2)
  have hpoi_in_meas : TendstoInMeasure P (fun r ↦ J_poi (ψ₀ r)) atTop J_poi_lim := by
    refine tendstoInMeasure_of_tendsto_integral_abs (fun r ↦
      (integrable_integral_poisson_predictable hN hN_indep T (hF_poi_m r)
        (hL_prod.mono' (((hF_poi_m r).mono (MeasurableSpace.prod_mono
          ℱ.predictable_le_prod le_rfl) le_rfl).stronglyMeasurable.aestronglyMeasurable)
          (hF_bd r))).2.1.sub hJ_lim_int.2.1)
      (tendsto_integral_poisson_predictable_in_L1 hN hN_indep T hF_poi_m hF_lim_m hL_prod hF_bd ?_)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ((ae_ball_iff S.countable_toSet).mpr
      hφ_sub_ae)] with q hq
    exact (Real.continuousAt_log (hδ'.trans_le (hg_bd q.2 (ζ q.2) (hζS q.2) _).1).ne').tendsto
      |>.comp ((hg_cont q.2 (ζ q.2) (hζS q.2)).tendsto _ |>.comp (hq (ζ q.2) (hζS q.2)))
  obtain ⟨ψ₁, hψ₁, hgain_ae⟩ := exists_subseq_ae_tendsto_finset Finset.univ fun k _ ↦
    (tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2)
      (((hB.coord_isFilteredPreBrownianReal k).isBrownianItoIntegral_itoIntegral
        (hB_cont k) (hHtr_bi k)).tendsto_simpleGains T n τ (fun m j ω ↦ θ_m m k j ω)
        (fun m ↦ (hτ_mono m).monotoneOn _) (fun m j hj ↦ hθm_sm m k j hj)
        (fun m j hj ↦ MemLp.of_bound ((hθm_sm m k j hj).mono (ℱ.le _)).aestronglyMeasurable (Kθ k)
          (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hθm_bd m k j hj ω))
        (herr_k k))).comp hψ₀.tendsto_atTop
  obtain ⟨ψ₂, hψ₂, hqv_ae⟩ := exists_subseq_ae_tendsto_finset Finset.univ fun k _ ↦
    ((tendstoInMeasure_itoQuadVar_of_tendsto_eLpNorm (fun m ↦ (hθm_bi m k).memLp_timeMeasure T)
      ((hHtr_bi k).memLp_timeMeasure T) (herr_k k)).comp hψ₀.tendsto_atTop).comp hψ₁.tendsto_atTop
  obtain ⟨ψ₃, hψ₃, hdr_ae⟩ :=
    ((hdrift_in_meas.comp hψ₁.tendsto_atTop).comp hψ₂.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨ψ₄, hψ₄, hpoi_ae⟩ := (((hpoi_in_meas.comp hψ₁.tendsto_atTop).comp
    hψ₂.tendsto_atTop).comp hψ₃.tendsto_atTop).exists_seq_tendsto_ae
  let ψ (r : ℕ) := ψ₀ (ψ₁ (ψ₂ (ψ₃ (ψ₄ r))))
  let V_clean (ω : Ω) := V₀ * Real.exp (I_dr_lim ω) *
    (∏ k : ι, (hB.coord_isFilteredPreBrownianReal k).stochasticExp (H_tr k) T ω) *
    Real.exp (J_poi_lim ω)
  have hV_clean_asm : AEStronglyMeasurable V_clean P :=
    (((Real.continuous_exp.comp_stronglyMeasurable (hI_sm hm_phi0)).const_mul V₀).mul
      (Finset.stronglyMeasurable_fun_prod Finset.univ fun k _ ↦ ((hB.coord_isFilteredPreBrownianReal
        k).stronglyAdapted_stochasticExp (hHtr_pred k) T).mono (ℱ.le T))).aestronglyMeasurable.mul
      (Real.continuous_exp.measurable.comp_aemeasurable
        hJ_lim_int.2.1.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hV_lim : ∀ᵐ ω ∂P, Tendsto (fun r ↦ V_m (ψ r) ω) atTop (𝓝 (V_clean ω)) := by
    filter_upwards [ae_all_iff.mpr (fun r ↦ hVm_rew (ψ r)),
      ae_all_iff.mpr fun k ↦ (hgain_ae k (Finset.mem_univ k)).mono fun ω hω ↦
        ((hω.comp hψ₂.tendsto_atTop).comp hψ₃.tendsto_atTop).comp hψ₄.tendsto_atTop,
      ae_all_iff.mpr fun k ↦ (hqv_ae k (Finset.mem_univ k)).mono fun ω hω ↦
        (hω.comp hψ₃.tendsto_atTop).comp hψ₄.tendsto_atTop,
      ae_all_iff.mpr fun k ↦ ((hB.coord_isFilteredPreBrownianReal
        k).localItoIntegral_eq_itoIntegral_indist (hB_cont k) (hHtr_bi k)).mono
          fun ω hω ↦ (hω T).symm,
      hdr_ae, hpoi_ae] with ω hrew hgn hqv hlc hdr hpo
    rw [show (fun r ↦ V_m (ψ r) ω) = fun r ↦ V₀ * Real.exp (I_dr (ψ r) ω) * (∏ k : ι,
        gridExponential (τ (ψ r)) (θ_m (ψ r) k) (B k) (n (ψ r)) ω) * Real.exp (J_poi (ψ r) ω)
      from funext hrew]
    have hgrid_lim (k : ι) : Tendsto (fun r ↦ gridExponential (τ (ψ r)) (θ_m (ψ r) k) (B k)
        (n (ψ r)) ω) atTop
        (𝓝 ((hB.coord_isFilteredPreBrownianReal k).stochasticExp (H_tr k) T ω)) := by
      simp_rw [hgrid_eq_exp]
      rw [(hB.coord_isFilteredPreBrownianReal k).stochasticExp_apply, ← hlc k]
      exact Real.continuous_exp.tendsto _ |>.comp ((hgn k).sub (tendsto_const_nhds.mul (hqv k)))
    have hprod_lim : ∀ s : Finset ι, Tendsto (fun r ↦ ∏ k ∈ s,
        gridExponential (τ (ψ r)) (θ_m (ψ r) k) (B k) (n (ψ r)) ω) atTop
        (𝓝 (∏ k ∈ s, (hB.coord_isFilteredPreBrownianReal k).stochasticExp (H_tr k) T ω)) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert k s hk ih =>
        simp_rw [Finset.prod_insert hk]; exact (hgrid_lim k).mul ih
    exact (((tendsto_const_nhds.mul (Real.continuous_exp.tendsto _ |>.comp
      (hdr.comp hψ₄.tendsto_atTop))).mul (hprod_lim Finset.univ)).mul
      (Real.continuous_exp.tendsto _ |>.comp hpo))
  have hclean_int_le : Integrable V_clean P ∧ ∫ ω, V_clean ω ∂P ≤ V₀ := by
    rcases hSign with ⟨hV0, _⟩ | ⟨hV0, _, hM3_int, _⟩
    · have hV_nn := hV_lim.mono fun ω hω ↦ ge_of_tendsto hω
        (.of_forall fun r ↦ (hgrid (ψ r)).2.1.1 hV0 ω)
      have hfatou : ∫⁻ ω, ‖V_clean ω‖ₑ ∂P ≤ ENNReal.ofReal V₀ := calc
        ∫⁻ ω, ‖V_clean ω‖ₑ ∂P = ∫⁻ ω, liminf (fun r ↦ ‖V_m (ψ r) ω‖ₑ) atTop ∂P :=
          lintegral_congr_ae ((hV_lim.mono fun ω hω ↦ hω.eNorm).mono fun ω hω ↦ hω.liminf_eq.symm)
        _ ≤ liminf (fun r ↦ ∫⁻ ω, ‖V_m (ψ r) ω‖ₑ ∂P) atTop := lintegral_liminf_le' fun r ↦
            ((hgrid (ψ r)).1.mono (ℱ.le _) le_rfl).eNorm.aemeasurable
        _ ≤ ENNReal.ofReal V₀ := liminf_le_of_le (h := fun b hb ↦ by
            obtain ⟨r, hr⟩ := Filter.eventually_atTop.mp hb; refine (hr r le_rfl).trans ?_
            rw [← ofReal_integral_norm_eq_lintegral_eNorm (hgrid (ψ r)).2.2.1, integral_congr_ae
              (.of_forall fun ω ↦ Real.norm_of_nonneg ((hgrid (ψ r)).2.1.1 hV0 ω))]
            exact ENNReal.ofReal_le_ofReal (hgrid (ψ r)).2.2.2)
      have hV_int : Integrable V_clean P := ⟨hV_clean_asm, hfatou.trans_lt ENNReal.ofReal_lt_top⟩
      exact ⟨hV_int, by rwa [← ENNReal.ofReal_le_ofReal_iff hV0, integral_congr_ae
        (hV_nn.mono fun ω hω ↦ (Real.norm_of_nonneg hω).symm),
        ofReal_integral_norm_eq_lintegral_eNorm hV_int]⟩
    · let C₀ : ℝ := -V₀ * Real.exp (K_drift0 * (T : ℝ))
      have hC₀ : 0 ≤ C₀ := mul_nonneg (neg_nonneg.mpr hV0) (Real.exp_pos _).le
      let B_maj (ω : Ω) := Real.exp (∫ p in Set.Ioc 0 T ×ˢ Set.univ, Real.log (M_maj p.2) ∂(N ω))
      have hBmaj3_int : Integrable (fun ω ↦ (B_maj ω) ^ 3) P := (show (fun ω ↦ (B_maj ω) ^ 3) =
          fun ω ↦ Real.exp (3 * ∫ p in Set.Ioc 0 T ×ˢ Set.univ, Real.log (M_maj p.2) ∂(N ω)) from
          funext fun ω ↦ by dsimp only [B_maj]; rw [← Real.exp_nat_mul]; norm_cast) ▸
        (integrable_exp_mul_setIntegral_log_poisson hN hM_meas (fun e ↦ zero_lt_one.trans_le
          (hM_ge e)) (3 : ℝ) (by simpa only [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast] using hM3_int) T).1
      let M_card : ℕ := 3 * Fintype.card ι
      let c_k (k : ι) : ℝ := ((M_card : ℝ) ^ 2 - M_card) / 2 * (Kθ k) ^ 2 * (T : ℝ)
      let B_unif := C₀ ^ (3 / 2 : ℝ) * ((1 + ∑ k : ι, Real.exp (c_k k)) + ∫ ω, (B_maj ω) ^ 3 ∂P)
      have hunif (r : ℕ) : ∫⁻ ω, ‖V_m (ψ r) ω‖ₑ ^ (3 / 2 : ℝ) ∂P ≤ ENNReal.ofReal B_unif := by
        let m := ψ r
        let A_m (ω : Ω) := ∏ k : ι, gridExponential (τ m) (θ_m m k) (B k) (n m) ω
        have hA_nn (ω : Ω) : 0 ≤ A_m ω :=
          Finset.prod_nonneg fun k _ ↦ (gridExponential_pos _ _ _ _ _).le
        let θ_tr (k : ι) (j : ℕ) (ω : Ω) : ℝ := if hj : j < n m then θ_m m k j ω else 0
        have hθtr_bd (k : ι) (j : ℕ) (ω : Ω) : |θ_tr k j ω| ≤ Kθ k := by
          by_cases hj : j < n m <;> simp only [θ_tr, hj, ↓reduceDIte, abs_zero]
          · exact hθm_bd m k j hj ω
          · positivity
        let gExp (k : ι) (ω : Ω) :=
          gridExponential (τ m) (fun j ω' ↦ (M_card : ℝ) * θ_tr k j ω') (B k) (n m) ω
        have hA_int (k : ι) : Integrable (gExp k) P ∧ ∫ ω, gExp k ω ∂P = 1 :=
          have hm' (j : ℕ) : Measurable[ℱ (τ m j)] (fun ω' ↦ (M_card : ℝ) * θ_tr k j ω') := by
            by_cases hj : j < n m <;> simp only [θ_tr, hj, ↓reduceDIte, mul_zero]
            · exact (hθm_sm m k j hj).measurable.const_mul _
            · exact @measurable_const ℝ Ω _ (ℱ (τ m j)) 0
          have hbd' (j : ℕ) : ∀ᵐ ω' ∂P, |(M_card : ℝ) * θ_tr k j ω'| ≤ (M_card : ℝ) * Kθ k :=
            .of_forall fun ω' ↦ by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]; gcongr; exact hθtr_bd ..
          ⟨(hB.coord_isFilteredPreBrownianReal k).integrable_gridExponential (hτ_mono m) hm' hbd'
            (n m), (hB.coord_isFilteredPreBrownianReal k).integral_gridExponential (hτ_mono m) hm'
            hbd' (n m)⟩
        have hA3_le (ω : Ω) : (A_m ω) ^ 3 ≤ 1 + ∑ k : ι, gExp k ω * Real.exp (c_k k) := by
          refine (pow_three_prod_le fun k ↦ (gridExponential_pos _ _ _ _ _).le).trans
            (add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ ?_))
          rw [show gridExponential (τ m) (θ_m m k) (B k) (n m) ω =
              gridExponential (τ m) (θ_tr k) (B k) (n m) ω from by
            simp only [gridExponential_def]; congr 1
            exact Finset.sum_congr rfl fun j hj ↦ by simp [θ_tr, Finset.mem_range.mp hj]]
          have hgp := gridExponential_pow_le (W := B k) (hτ_mono m) (n m) M_card ω
            fun j _ ↦ hθtr_bd k j ω
          dsimp only [M_card, c_k, gExp] at hgp ⊢
          rwa [hτT m, hτ0 m, NNReal.coe_zero, sub_zero] at hgp
        let RHS_m (ω : Ω) :=
          C₀ ^ (3 / 2 : ℝ) * ((1 + ∑ k : ι, gExp k ω * Real.exp (c_k k)) + (B_maj ω) ^ 3)
        have hVm_bd : ∀ᵐ ω ∂P, ‖V_m m ω‖ ^ (3 / 2 : ℝ) ≤ RHS_m ω := by
          filter_upwards [hVm_rew m, hae_L_T] with ω hrew hLω
          rw [hrew, Real.norm_eq_abs]
          have hle_drift : |V₀ * Real.exp (I_dr m ω)| ≤ C₀ := by
            have hdr_le : I_dr m ω ≤ K_drift0 * (T : ℝ) := (setIntegral_mono_on
              (integrableOn_Ioc_bound (hdrift0_c_cont.measurable.comp
                (measurable_simpleHolding_omega (τ m) (n m) (fun j ω' ↦ a m j ω' 0) ω))
                (fun _ ↦ hdrift0_bd _) 0 T) (integrableOn_const (by rw [nnvolume_Ioc]; exact
                ENNReal.coe_ne_top)) measurableSet_Ioc fun _ _ ↦ (le_abs_self _).trans
                  (hdrift0_bd _)).trans_eq (by rw [setIntegral_const, smul_eq_mul, Measure.real_def,
                nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal, mul_comm])
            rw [abs_mul, abs_of_nonpos hV0, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdr_le) (neg_nonneg.mpr hV0)
          have hle_poi : Real.exp (J_poi m ω) ≤ B_maj ω := Real.exp_le_exp.mpr (setIntegral_mono_on
            (hLω.mono' (measurable_log_g_sh_omega hζ_meas hζS hg_meas (a m) ω
              |>.stronglyMeasurable.aestronglyMeasurable.restrict) (.of_forall fun p ↦ by
                rw [Real.norm_eq_abs]; exact (hg_bd p.2 (ζ p.2) (hζS p.2) _).2.2))
            (hLω.mono' (Real.measurable_log.comp (hM_meas.comp measurable_snd)
              |>.stronglyMeasurable.aestronglyMeasurable.restrict) (.of_forall fun p ↦ by
                have hm1 := hM_ge p.2; rw [Real.norm_of_nonneg (Real.log_nonneg hm1)]
                exact ((Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hm1)).trans
                  (by linarith)).trans ((le_max_right _ _).trans (le_max_right _ _))))
            (measurableSet_Ioc.prod MeasurableSet.univ) fun p _ ↦ Real.log_le_log
              (hδ'.trans_le (hg_bd p.2 (ζ p.2) (hζS p.2) _).1) (hg_bd p.2 (ζ p.2) (hζS p.2) _).2.1)
          have hVabs : |V₀ * Real.exp (I_dr m ω) * A_m ω * Real.exp (J_poi m ω)| ≤
              C₀ * (A_m ω * B_maj ω) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (hA_nn ω), abs_of_pos (Real.exp_pos _)]
            exact (mul_le_mul (mul_le_mul_of_nonneg_right hle_drift (hA_nn ω)) hle_poi
              (Real.exp_pos _).le (mul_nonneg hC₀ (hA_nn ω))).trans_eq (by ring)
          exact (Real.rpow_le_rpow (abs_nonneg _) hVabs (by norm_num)).trans <|
            (Real.mul_rpow hC₀ (mul_nonneg (hA_nn ω) (Real.exp_pos _).le)).symm ▸
            mul_le_mul_of_nonneg_left ((young_rpow_three_halves (hA_nn ω)
              (Real.exp_pos _).le).trans (add_le_add (hA3_le ω) le_rfl)) (Real.rpow_nonneg hC₀ _)
        have h_sum_int :=
          integrable_finsetSum Finset.univ fun k _ ↦ (hA_int k).1.mul_const (Real.exp (c_k k))
        have hRHS_int : Integrable RHS_m P :=
          (((integrable_const 1).add h_sum_int).add hBmaj3_int).const_mul _
        have hRHS_eq : ∫ ω, RHS_m ω ∂P = B_unif := by
          dsimp only [RHS_m]
          rw [integral_const_mul,
            integral_add (f := fun ω ↦ 1 + ∑ k : ι, gExp k ω * Real.exp (c_k k))
              (g := fun ω ↦ (B_maj ω) ^ 3) ((integrable_const 1).add h_sum_int) hBmaj3_int,
            integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun ω ↦ ∑ k : ι, gExp k ω * Real.exp (c_k k))
              (integrable_const 1) h_sum_int,
            integral_const, probReal_univ, one_smul,
            integral_finsetSum _ fun k _ ↦ (hA_int k).1.mul_const _]
          simp_rw [integral_mul_const, (hA_int _).2, one_mul]; rfl
        calc ∫⁻ ω, ‖V_m m ω‖ₑ ^ (3 / 2 : ℝ) ∂P
            = ∫⁻ ω, ENNReal.ofReal (‖V_m m ω‖ ^ (3 / 2 : ℝ)) ∂P := lintegral_congr fun ω ↦ by
              rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs,
                ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
          _ ≤ ∫⁻ ω, ENNReal.ofReal (RHS_m ω) ∂P :=
              lintegral_mono_ae (hVm_bd.mono fun ω hω ↦ ENNReal.ofReal_le_ofReal hω)
          _ = ENNReal.ofReal B_unif := by
              rw [← ofReal_integral_eq_lintegral_ofReal hRHS_int (.of_forall fun ω ↦
                mul_nonneg (Real.rpow_nonneg hC₀ _) (add_nonneg (add_nonneg zero_le_one
                  (Finset.sum_nonneg fun k _ ↦ mul_nonneg (gridExponential_pos _ _ _ _ _).le
                    (Real.exp_pos _).le)) (pow_nonneg (Real.exp_pos _).le 3))), hRHS_eq]
      obtain ⟨hV_int, _, hset_lim⟩ := tendsto_setIntegral_of_ae_tendsto_of_lintegral_rpow_le
        (p := (3 / 2 : ℝ)) (by norm_num) (ENNReal.ofReal_ne_top : ENNReal.ofReal B_unif ≠ ⊤)
        (fun r ↦ ((hgrid (ψ r)).1.mono (ℱ.le _) le_rfl).stronglyMeasurable.aestronglyMeasurable)
        hunif hV_lim
      have hlim_univ := hset_lim Set.univ; simp_rw [Measure.restrict_univ] at hlim_univ
      exact ⟨hV_int, le_of_tendsto hlim_univ (.of_forall fun r ↦ (hgrid (ψ r)).2.2.2)⟩
  have htrunc_eq : (fun ω ↦ V₀ * Real.exp (∫ s in Set.Ioc 0 T, drift0 (φ_hat ((s, ω), 0))
        ∂nnvolume) * (∏ k : ι, (hB.coord_isFilteredPreBrownianReal k).stochasticExp (H_tr k) T ω)
        * Real.exp (∫ p in Set.Ioc 0 T ×ˢ Set.univ,
          Real.log (G (ζ p.2) (φ_hat ((p.1, ω), ζ p.2)) p.2) ∂(N ω))) =ᵐ[P] V_clean := by
    filter_upwards [ae_poisson_null_of_null hN hN_indep T hBad_meas hBad_null] with ω hωBad
    have hdr_eq := setIntegral_congr_fun (s := Set.Ioc 0 T) (μ := nnvolume) measurableSet_Ioc
      fun s hs ↦ show drift0 (φ_hat ((s, ω), 0)) = drift0_c (φ_hat ((s, ω), 0)) from by
        dsimp only [drift0_c]; rw [clampIcc_eq_self (hφ_mem s hs.2 ω 0 h0S)]
    have hae_not : ∀ᵐ p : ℝ≥0 × E ∂(N ω), p ∉ Set.Ioc 0 T ×ˢ Bad := by
      rw [ae_iff]
      convert hωBad using 2; ext p; simp [Set.mem_prod, Set.mem_Ioc, and_assoc]
    have hpoi_eq := setIntegral_congr_ae (s := Set.Ioc 0 T ×ˢ Set.univ) (μ := N ω)
      (measurableSet_Ioc.prod MeasurableSet.univ) (hae_not.mono fun p hp_not hp_mem ↦
        show Real.log (G (ζ p.2) (φ_hat ((p.1, ω), ζ p.2)) p.2) =
            Real.log (g_pt (ζ p.2) (φ_hat ((p.1, ω), ζ p.2)) p.2) from by
          dsimp only [g_pt]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd ⟨hp_mem.1, h⟩ hp_not,
            clampIcc_eq_self (hφ_mem p.1 hp_mem.1.2 ω (ζ p.2) (hζS p.2))])
    rw [hdr_eq, hpoi_eq]
  exact ⟨hclean_int_le.1.congr htrunc_eq.symm,
    (integral_congr_ae htrunc_eq).symm ▸ hclean_int_le.2⟩

end PrivateVerification

/-- **General predictable jump-diffusion verification bound (nonnegative prefactor, `α < 1`
regime)**: under `0 ≤ V₀`, drift-compensator condition `drift0 + ∫ (G - 1) dν ≤ 0`, and
`M_maj ∈ L¹(ν)`, the predictable Doléans–Dade jump-diffusion value has expectation `≤ V₀`,
without requiring `LocallyBrownianIntegrable` on `c_lin * φ_hat + c_const`. -/
theorem integral_predictableExpLevy_le_of_nonneg {ι Ω E : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E} [IsFiniteMeasure ν]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hN_adap : ∀ s : ℝ≥0, ∀ A : Set (ℝ≥0 × E), MeasurableSet A →
      A ⊆ Set.Ioc 0 s ×ˢ Set.univ → Measurable[ℱ s] (fun ω ↦ N ω A))
    (hN_indep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ))
        inferInstance) (ℱ s) P)
    (h_indep_BN : IndepFun (fun ω k t ↦ B k t ω) N P)
    (hBN_joint : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep ((MeasurableSpace.comap (fun ω k ↦ B k t ω - B k s ω) inferInstance) ⊔
        (MeasurableSpace.comap (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ))
          inferInstance)) (ℱ s) P)
    (T : ℝ≥0) {ζ : E → ℝ} (hζ_meas : Measurable ζ) {S : Finset ℝ} (h0S : (0 : ℝ) ∈ S)
    (hζS : ∀ e, ζ e ∈ S) {l u : ℝ → ℝ} (hlu : ∀ z ∈ S, l z ≤ u z)
    {φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ}
    (hφ_meas : Measurable[ℱ.predictable.prod inferInstance] φ_hat)
    (hφ_mem : ∀ s ≤ T, ∀ ω, ∀ z ∈ S, φ_hat ((s, ω), z) ∈ Set.Icc (l z) (u z))
    (c_lin c_const : ι → ℝ) {drift0 : ℝ → ℝ}
    (hdrift0_cont : ContinuousOn drift0 (Set.Icc (l 0) (u 0)))
    {G : ℝ → ℝ → E → ℝ} (hG_meas : ∀ z ∈ S, Measurable (Function.uncurry (G z)))
    {δ : ℝ} (hδ_pos : 0 < δ) {M_maj : E → ℝ} (hM_meas : Measurable M_maj)
    (hM_ge : ∀ e, 1 ≤ M_maj e) (hM_int : Integrable M_maj ν)
    (hG_props : ∀ z ∈ S, ∀ᵐ e ∂ν,
      (∀ φ ∈ Set.Icc (l z) (u z), δ ≤ G z φ e ∧ G z φ e ≤ M_maj e) ∧
        ContinuousOn (fun φ ↦ G z φ e) (Set.Icc (l z) (u z)))
    {V₀ : ℝ} (hV₀ : 0 ≤ V₀)
    (hdrift_le : ∀ ψ : ℝ → ℝ, (∀ z ∈ S, ψ z ∈ Set.Icc (l z) (u z)) →
      drift0 (ψ 0) + ∫ e, (G (ζ e) (ψ (ζ e)) e - 1) ∂ν ≤ 0) :
    Integrable (fun ω ↦
      V₀ * Real.exp (∫ s in Set.Ioc 0 T, drift0 (φ_hat ((s, ω), 0)) ∂nnvolume) *
        (∏ k : ι, (hB.coord_isFilteredPreBrownianReal k).stochasticExp
          (fun s ω' ↦ c_lin k * φ_hat ((s, ω'), 0) + c_const k) T ω) *
        Real.exp (∫ p in Set.Ioc 0 T ×ˢ Set.univ,
          Real.log (G (ζ p.2) (φ_hat ((p.1, ω), ζ p.2)) p.2) ∂(N ω))) P ∧
      ∫ ω, V₀ * Real.exp (∫ s in Set.Ioc 0 T, drift0 (φ_hat ((s, ω), 0)) ∂nnvolume) *
        (∏ k : ι, (hB.coord_isFilteredPreBrownianReal k).stochasticExp
          (fun s ω' ↦ c_lin k * φ_hat ((s, ω'), 0) + c_const k) T ω) *
        Real.exp (∫ p in Set.Ioc 0 T ×ˢ Set.univ,
          Real.log (G (ζ p.2) (φ_hat ((p.1, ω), ζ p.2)) p.2) ∂(N ω)) ∂P ≤ V₀ := by
  classical
  let H (k : ι) (s : ℝ≥0) (ω' : Ω) : ℝ := c_lin k * φ_hat ((s, ω'), 0) + c_const k
  let c_lin' (k : ι) : ℝ := if LocallyBrownianIntegrable ℱ P (H k) then c_lin k else 0
  let c_const' (k : ι) : ℝ := if LocallyBrownianIntegrable ℱ P (H k) then c_const k else 0
  obtain ⟨hV_eff_int, hV_eff_le⟩ := integral_predictableExpLevy_le_core hB hB_cont hN hN_adap
    hN_indep h_indep_BN hBN_joint T hζ_meas h0S hζS hlu hφ_meas hφ_mem c_lin' c_const'
    hdrift0_cont hG_meas hδ_pos hM_meas hM_ge hM_int hG_props (K_drift := 0)
    (.inl ⟨hV₀, hdrift_le⟩)
  let H_tr' (k : ι) (s : ℝ≥0) (ω' : Ω) : ℝ :=
    if s ≤ T then c_lin' k * φ_hat ((s, ω'), 0) + c_const' k else 0
  let V_target (ω : Ω) := V₀ * Real.exp (∫ s in Set.Ioc 0 T, drift0 (φ_hat ((s, ω), 0))
    ∂nnvolume) * (∏ k : ι, (hB.coord_isFilteredPreBrownianReal k).stochasticExp (H k) T ω) *
    Real.exp (∫ p in Set.Ioc 0 T ×ˢ Set.univ,
      Real.log (G (ζ p.2) (φ_hat ((p.1, ω), ζ p.2)) p.2) ∂(N ω))
  let V_eff (ω : Ω) := V₀ * Real.exp (∫ s in Set.Ioc 0 T, drift0 (φ_hat ((s, ω), 0))
    ∂nnvolume) * (∏ k : ι, (hB.coord_isFilteredPreBrownianReal k).stochasticExp (H_tr' k) T ω) *
    Real.exp (∫ p in Set.Ioc 0 T ×ˢ Set.univ,
      Real.log (G (ζ p.2) (φ_hat ((p.1, ω), ζ p.2)) p.2) ∂(N ω))
  have hcoord_le (k : ι) : ∀ᵐ ω ∂P,
      (hB.coord_isFilteredPreBrownianReal k).stochasticExp (H k) T ω ≤
      (hB.coord_isFilteredPreBrownianReal k).stochasticExp (H_tr' k) T ω := by
    by_cases hL : LocallyBrownianIntegrable ℱ P (H k)
    · filter_upwards [stoExp_stopped_eq (hB.coord_isFilteredPreBrownianReal k) (hB_cont k) T hL]
        with ω hω
      exact ((show (fun t ω' ↦ if t ≤ T then H k t ω' else 0) = H_tr' k from
        funext fun _ ↦ funext fun _ ↦ by simp [H_tr', c_lin', c_const', hL, H]) ▸ hω).le
    · filter_upwards [(hB.coord_isFilteredPreBrownianReal k).stochasticExp_zero_indist
        (hB_cont k)] with ω hω
      rw [show (hB.coord_isFilteredPreBrownianReal k).stochasticExp (H_tr' k) T ω = 1 from by
          simpa [show H_tr' k = 0 from funext fun _ ↦ funext fun _ ↦ by
            simp [H_tr', c_lin', c_const', hL]] using hω T,
        (hB.coord_isFilteredPreBrownianReal k).stochasticExp_apply,
        (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_def,
        dite_eq_right_iff.mpr fun h ↦ absurd h.2 hL]
      simp only [Pi.zero_apply, zero_sub, Real.exp_le_one_iff]
      linarith [itoQuadVar_nonneg (H k) T ω]
  have hV_le_eff : V_target ≤ᵐ[P] V_eff := (ae_all_iff.mpr hcoord_le).mono fun ω hω ↦
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun k _ ↦
      ((hB.coord_isFilteredPreBrownianReal k).stochasticExp_pos (H k) T ω).le) fun k _ ↦ hω k)
      (mul_nonneg hV₀ (Real.exp_pos _).le)) (Real.exp_pos _).le
  have hV_asm : AEStronglyMeasurable V_target P := by
    let P1 ω := ∏ k : ι, (hB.coord_isFilteredPreBrownianReal k).stochasticExp (H k) T ω
    let P2 ω := ∏ k : ι, (hB.coord_isFilteredPreBrownianReal k).stochasticExp (H_tr' k) T ω
    have hP1 : StronglyMeasurable P1 := Finset.stronglyMeasurable_fun_prod _ fun k _ ↦
      ((hB.coord_isFilteredPreBrownianReal k).stronglyAdapted_stochasticExp
        (isStronglyPredictable_lin_phi0 hφ_meas (c_lin k) (c_const k)) T).mono (ℱ.le T)
    have hP2 : StronglyMeasurable P2 := Finset.stronglyMeasurable_fun_prod _ fun k _ ↦
      ((hB.coord_isFilteredPreBrownianReal k).stronglyAdapted_stochasticExp
        (isStronglyPredictable_lin_phi0_Iic hφ_meas (c_lin' k) (c_const' k)) T).mono (ℱ.le T)
    rw [show V_target = fun ω ↦ (V_eff ω * P1 ω) * (P2 ω)⁻¹ from funext fun ω ↦ by
      have hne : P2 ω ≠ 0 := (Finset.prod_pos fun k _ ↦
        (hB.coord_isFilteredPreBrownianReal k).stochasticExp_pos (H_tr' k) T ω).ne'
      dsimp only [V_target, V_eff, P1, P2]; symm
      calc _ = V₀ * Real.exp (∫ s in Set.Ioc 0 T, drift0 (φ_hat ((s, ω), 0)) ∂nnvolume) *
            P1 ω * Real.exp (∫ p in Set.Ioc 0 T ×ˢ Set.univ,
              Real.log (G (ζ p.2) (φ_hat ((p.1, ω), ζ p.2)) p.2) ∂(N ω)) *
            (P2 ω * (P2 ω)⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hne, mul_one]]
    exact (hV_eff_int.aestronglyMeasurable.mul hP1.aestronglyMeasurable).mul
      hP2.measurable.inv.stronglyMeasurable.aestronglyMeasurable
  have hV_int : Integrable V_target P := hV_eff_int.mono' hV_asm
    (hV_le_eff.mono fun ω hω ↦ (Real.norm_of_nonneg <| mul_nonneg (mul_nonneg (mul_nonneg hV₀
      (Real.exp_pos _).le) (Finset.prod_nonneg fun k _ ↦
        ((hB.coord_isFilteredPreBrownianReal k).stochasticExp_pos (H k) T ω).le))
      (Real.exp_pos _).le).trans_le hω)
  exact ⟨hV_int, (integral_mono_ae hV_int hV_eff_int hV_le_eff).trans hV_eff_le⟩

/-- **General predictable jump-diffusion verification bound (truncated nonpositive prefactor,
`α > 1` regime)**: under `V₀ ≤ 0`, bounded nonnegative drift-compensator
`drift0 + ∫ (G - 1) dν ∈ [0, K_drift]`, and `M_maj^3 ∈ L¹(ν)`, the predictable Doléans–Dade
jump-diffusion value with `[0, T]`-truncated Brownian integrand has expectation `≤ V₀`. -/
theorem integral_predictableExpLevy_le_of_nonpos_trunc {ι Ω E : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E} [IsFiniteMeasure ν]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hN_adap : ∀ s : ℝ≥0, ∀ A : Set (ℝ≥0 × E), MeasurableSet A →
      A ⊆ Set.Ioc 0 s ×ˢ Set.univ → Measurable[ℱ s] (fun ω ↦ N ω A))
    (hN_indep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ))
        inferInstance) (ℱ s) P)
    (h_indep_BN : IndepFun (fun ω k t ↦ B k t ω) N P)
    (hBN_joint : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep ((MeasurableSpace.comap (fun ω k ↦ B k t ω - B k s ω) inferInstance) ⊔
        (MeasurableSpace.comap (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ))
          inferInstance)) (ℱ s) P)
    (T : ℝ≥0) {ζ : E → ℝ} (hζ_meas : Measurable ζ) {S : Finset ℝ} (h0S : (0 : ℝ) ∈ S)
    (hζS : ∀ e, ζ e ∈ S) {l u : ℝ → ℝ} (hlu : ∀ z ∈ S, l z ≤ u z)
    {φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ}
    (hφ_meas : Measurable[ℱ.predictable.prod inferInstance] φ_hat)
    (hφ_mem : ∀ s ≤ T, ∀ ω, ∀ z ∈ S, φ_hat ((s, ω), z) ∈ Set.Icc (l z) (u z))
    (c_lin c_const : ι → ℝ) {drift0 : ℝ → ℝ}
    (hdrift0_cont : ContinuousOn drift0 (Set.Icc (l 0) (u 0)))
    {G : ℝ → ℝ → E → ℝ} (hG_meas : ∀ z ∈ S, Measurable (Function.uncurry (G z)))
    {δ : ℝ} (hδ_pos : 0 < δ) {M_maj : E → ℝ} (hM_meas : Measurable M_maj)
    (hM_ge : ∀ e, 1 ≤ M_maj e) (hM3_int : Integrable (fun e ↦ (M_maj e) ^ 3) ν)
    (hG_props : ∀ z ∈ S, ∀ᵐ e ∂ν,
      (∀ φ ∈ Set.Icc (l z) (u z), δ ≤ G z φ e ∧ G z φ e ≤ M_maj e) ∧
        ContinuousOn (fun φ ↦ G z φ e) (Set.Icc (l z) (u z)))
    {V₀ K_drift : ℝ} (hV₀ : V₀ ≤ 0) (hK : 0 ≤ K_drift)
    (hdrift_mem : ∀ ψ : ℝ → ℝ, (∀ z ∈ S, ψ z ∈ Set.Icc (l z) (u z)) →
      drift0 (ψ 0) + ∫ e, (G (ζ e) (ψ (ζ e)) e - 1) ∂ν ∈ Set.Icc 0 K_drift) :
    Integrable (fun ω ↦
      V₀ * Real.exp (∫ s in Set.Ioc 0 T, drift0 (φ_hat ((s, ω), 0)) ∂nnvolume) *
        (∏ k : ι, (hB.coord_isFilteredPreBrownianReal k).stochasticExp
          (fun s ω' ↦ if s ≤ T then c_lin k * φ_hat ((s, ω'), 0) + c_const k else 0) T ω) *
        Real.exp (∫ p in Set.Ioc 0 T ×ˢ Set.univ,
          Real.log (G (ζ p.2) (φ_hat ((p.1, ω), ζ p.2)) p.2) ∂(N ω))) P ∧
      ∫ ω, V₀ * Real.exp (∫ s in Set.Ioc 0 T, drift0 (φ_hat ((s, ω), 0)) ∂nnvolume) *
        (∏ k : ι, (hB.coord_isFilteredPreBrownianReal k).stochasticExp
          (fun s ω' ↦ if s ≤ T then c_lin k * φ_hat ((s, ω'), 0) + c_const k else 0) T ω) *
        Real.exp (∫ p in Set.Ioc 0 T ×ˢ Set.univ,
          Real.log (G (ζ p.2) (φ_hat ((p.1, ω), ζ p.2)) p.2) ∂(N ω)) ∂P ≤ V₀ := by
  have hM_int : Integrable M_maj ν := ((integrable_const (1 : ℝ)).add hM3_int).mono'
    hM_meas.stronglyMeasurable.aestronglyMeasurable (.of_forall fun e ↦ by
      rw [Real.norm_of_nonneg (zero_le_one.trans (hM_ge e))]
      dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (M_maj e - 1), hM_ge e])
  exact integral_predictableExpLevy_le_core hB hB_cont hN hN_adap hN_indep h_indep_BN hBN_joint T
    hζ_meas h0S hζS hlu hφ_meas hφ_mem c_lin c_const hdrift0_cont hG_meas hδ_pos hM_meas hM_ge
    hM_int hG_props (Or.inr ⟨hV₀, hK, hM3_int, hdrift_mem⟩)

/-- **General predictable jump-diffusion verification bound (nonpositive prefactor, `α > 1`
regime)** under local Brownian integrability of `c_lin k * φ_hat (·, 0) + c_const k`. -/
theorem integral_predictableExpLevy_le_of_nonpos {ι Ω E : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E} [IsFiniteMeasure ν]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hN_adap : ∀ s : ℝ≥0, ∀ A : Set (ℝ≥0 × E), MeasurableSet A →
      A ⊆ Set.Ioc 0 s ×ˢ Set.univ → Measurable[ℱ s] (fun ω ↦ N ω A))
    (hN_indep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ))
        inferInstance) (ℱ s) P)
    (h_indep_BN : IndepFun (fun ω k t ↦ B k t ω) N P)
    (hBN_joint : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep ((MeasurableSpace.comap (fun ω k ↦ B k t ω - B k s ω) inferInstance) ⊔
        (MeasurableSpace.comap (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ))
          inferInstance)) (ℱ s) P)
    (T : ℝ≥0) {ζ : E → ℝ} (hζ_meas : Measurable ζ) {S : Finset ℝ} (h0S : (0 : ℝ) ∈ S)
    (hζS : ∀ e, ζ e ∈ S) {l u : ℝ → ℝ} (hlu : ∀ z ∈ S, l z ≤ u z)
    {φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ}
    (hφ_meas : Measurable[ℱ.predictable.prod inferInstance] φ_hat)
    (hφ_mem : ∀ s ≤ T, ∀ ω, ∀ z ∈ S, φ_hat ((s, ω), z) ∈ Set.Icc (l z) (u z))
    (c_lin c_const : ι → ℝ)
    (hH_lbi : ∀ k, LocallyBrownianIntegrable ℱ P
      (fun s ω' ↦ c_lin k * φ_hat ((s, ω'), 0) + c_const k))
    {drift0 : ℝ → ℝ} (hdrift0_cont : ContinuousOn drift0 (Set.Icc (l 0) (u 0)))
    {G : ℝ → ℝ → E → ℝ} (hG_meas : ∀ z ∈ S, Measurable (Function.uncurry (G z)))
    {δ : ℝ} (hδ_pos : 0 < δ) {M_maj : E → ℝ} (hM_meas : Measurable M_maj)
    (hM_ge : ∀ e, 1 ≤ M_maj e) (hM3_int : Integrable (fun e ↦ (M_maj e) ^ 3) ν)
    (hG_props : ∀ z ∈ S, ∀ᵐ e ∂ν,
      (∀ φ ∈ Set.Icc (l z) (u z), δ ≤ G z φ e ∧ G z φ e ≤ M_maj e) ∧
        ContinuousOn (fun φ ↦ G z φ e) (Set.Icc (l z) (u z)))
    {V₀ K_drift : ℝ} (hV₀ : V₀ ≤ 0) (hK : 0 ≤ K_drift)
    (hdrift_mem : ∀ ψ : ℝ → ℝ, (∀ z ∈ S, ψ z ∈ Set.Icc (l z) (u z)) →
      drift0 (ψ 0) + ∫ e, (G (ζ e) (ψ (ζ e)) e - 1) ∂ν ∈ Set.Icc 0 K_drift) :
    Integrable (fun ω ↦
      V₀ * Real.exp (∫ s in Set.Ioc 0 T, drift0 (φ_hat ((s, ω), 0)) ∂nnvolume) *
        (∏ k : ι, (hB.coord_isFilteredPreBrownianReal k).stochasticExp
          (fun s ω' ↦ c_lin k * φ_hat ((s, ω'), 0) + c_const k) T ω) *
        Real.exp (∫ p in Set.Ioc 0 T ×ˢ Set.univ,
          Real.log (G (ζ p.2) (φ_hat ((p.1, ω), ζ p.2)) p.2) ∂(N ω))) P ∧
      ∫ ω, V₀ * Real.exp (∫ s in Set.Ioc 0 T, drift0 (φ_hat ((s, ω), 0)) ∂nnvolume) *
        (∏ k : ι, (hB.coord_isFilteredPreBrownianReal k).stochasticExp
          (fun s ω' ↦ c_lin k * φ_hat ((s, ω'), 0) + c_const k) T ω) *
        Real.exp (∫ p in Set.Ioc 0 T ×ˢ Set.univ,
          Real.log (G (ζ p.2) (φ_hat ((p.1, ω), ζ p.2)) p.2) ∂(N ω)) ∂P ≤ V₀ := by
  obtain ⟨ht_int, ht_le⟩ := integral_predictableExpLevy_le_of_nonpos_trunc hB hB_cont hN hN_adap
    hN_indep h_indep_BN hBN_joint T hζ_meas h0S hζS hlu hφ_meas hφ_mem c_lin c_const hdrift0_cont
    hG_meas hδ_pos hM_meas hM_ge hM3_int hG_props hV₀ hK hdrift_mem
  have heq : (fun ω ↦ V₀ * Real.exp (∫ s in Set.Ioc 0 T, drift0 (φ_hat ((s, ω), 0)) ∂nnvolume)
      * (∏ k : ι, (hB.coord_isFilteredPreBrownianReal k).stochasticExp
        (fun s ω' ↦ c_lin k * φ_hat ((s, ω'), 0) + c_const k) T ω) *
      Real.exp (∫ p in Set.Ioc 0 T ×ˢ Set.univ,
        Real.log (G (ζ p.2) (φ_hat ((p.1, ω), ζ p.2)) p.2) ∂(N ω))) =ᵐ[P] fun ω ↦
      V₀ * Real.exp (∫ s in Set.Ioc 0 T, drift0 (φ_hat ((s, ω), 0)) ∂nnvolume) *
        (∏ k : ι, (hB.coord_isFilteredPreBrownianReal k).stochasticExp
          (fun s ω' ↦ if s ≤ T then c_lin k * φ_hat ((s, ω'), 0) + c_const k else 0) T ω) *
        Real.exp (∫ p in Set.Ioc 0 T ×ˢ Set.univ,
          Real.log (G (ζ p.2) (φ_hat ((p.1, ω), ζ p.2)) p.2) ∂(N ω)) :=
    (ae_all_iff.mpr fun k ↦ stoExp_stopped_eq (hB.coord_isFilteredPreBrownianReal k)
      (hB_cont k) T (hH_lbi k)).mono fun ω hω ↦ by simp_rw [Finset.prod_congr rfl fun k _ ↦ hω k]
  exact ⟨ht_int.congr heq.symm, (integral_congr_ae heq).symm ▸ ht_le⟩

/-- **General predictable jump-diffusion verification bound (globally bounded `φ_hat`,
nonpositive prefactor, `α > 1` regime)**: when `φ_hat ((s, ω), z) ∈ [l z, u z]` for all
`s : ℝ≥0`, local Brownian integrability holds automatically and the bound holds for the
untruncated stochastic exponential. -/
theorem integral_predictableExpLevy_le_of_nonpos_of_mem_all {ι Ω E : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E} [IsFiniteMeasure ν]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod ν))
    (hN_adap : ∀ s : ℝ≥0, ∀ A : Set (ℝ≥0 × E), MeasurableSet A →
      A ⊆ Set.Ioc 0 s ×ˢ Set.univ → Measurable[ℱ s] (fun ω ↦ N ω A))
    (hN_indep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ))
        inferInstance) (ℱ s) P)
    (h_indep_BN : IndepFun (fun ω k t ↦ B k t ω) N P)
    (hBN_joint : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep ((MeasurableSpace.comap (fun ω k ↦ B k t ω - B k s ω) inferInstance) ⊔
        (MeasurableSpace.comap (fun ω ↦ (N ω).restrict (Set.Ioc s t ×ˢ Set.univ))
          inferInstance)) (ℱ s) P)
    (T : ℝ≥0) {ζ : E → ℝ} (hζ_meas : Measurable ζ) {S : Finset ℝ} (h0S : (0 : ℝ) ∈ S)
    (hζS : ∀ e, ζ e ∈ S) {l u : ℝ → ℝ} (hlu : ∀ z ∈ S, l z ≤ u z)
    {φ_hat : (ℝ≥0 × Ω) × ℝ → ℝ}
    (hφ_meas : Measurable[ℱ.predictable.prod inferInstance] φ_hat)
    (hφ_mem : ∀ s ω, ∀ z ∈ S, φ_hat ((s, ω), z) ∈ Set.Icc (l z) (u z))
    (c_lin c_const : ι → ℝ) {drift0 : ℝ → ℝ}
    (hdrift0_cont : ContinuousOn drift0 (Set.Icc (l 0) (u 0)))
    {G : ℝ → ℝ → E → ℝ} (hG_meas : ∀ z ∈ S, Measurable (Function.uncurry (G z)))
    {δ : ℝ} (hδ_pos : 0 < δ) {M_maj : E → ℝ} (hM_meas : Measurable M_maj)
    (hM_ge : ∀ e, 1 ≤ M_maj e) (hM3_int : Integrable (fun e ↦ (M_maj e) ^ 3) ν)
    (hG_props : ∀ z ∈ S, ∀ᵐ e ∂ν,
      (∀ φ ∈ Set.Icc (l z) (u z), δ ≤ G z φ e ∧ G z φ e ≤ M_maj e) ∧
        ContinuousOn (fun φ ↦ G z φ e) (Set.Icc (l z) (u z)))
    {V₀ K_drift : ℝ} (hV₀ : V₀ ≤ 0) (hK : 0 ≤ K_drift)
    (hdrift_mem : ∀ ψ : ℝ → ℝ, (∀ z ∈ S, ψ z ∈ Set.Icc (l z) (u z)) →
      drift0 (ψ 0) + ∫ e, (G (ζ e) (ψ (ζ e)) e - 1) ∂ν ∈ Set.Icc 0 K_drift) :
    Integrable (fun ω ↦
      V₀ * Real.exp (∫ s in Set.Ioc 0 T, drift0 (φ_hat ((s, ω), 0)) ∂nnvolume) *
        (∏ k : ι, (hB.coord_isFilteredPreBrownianReal k).stochasticExp
          (fun s ω' ↦ c_lin k * φ_hat ((s, ω'), 0) + c_const k) T ω) *
        Real.exp (∫ p in Set.Ioc 0 T ×ˢ Set.univ,
          Real.log (G (ζ p.2) (φ_hat ((p.1, ω), ζ p.2)) p.2) ∂(N ω))) P ∧
      ∫ ω, V₀ * Real.exp (∫ s in Set.Ioc 0 T, drift0 (φ_hat ((s, ω), 0)) ∂nnvolume) *
        (∏ k : ι, (hB.coord_isFilteredPreBrownianReal k).stochasticExp
          (fun s ω' ↦ c_lin k * φ_hat ((s, ω'), 0) + c_const k) T ω) *
        Real.exp (∫ p in Set.Ioc 0 T ×ˢ Set.univ,
          Real.log (G (ζ p.2) (φ_hat ((p.1, ω), ζ p.2)) p.2) ∂(N ω)) ∂P ≤ V₀ := by
  have := hB.isProbabilityMeasure
  refine integral_predictableExpLevy_le_of_nonpos hB hB_cont hN hN_adap hN_indep h_indep_BN
    hBN_joint T hζ_meas h0S hζS hlu hφ_meas (fun s _ ↦ hφ_mem s) c_lin c_const (fun k ↦
    let hpred := isStronglyPredictable_lin_phi0 hφ_meas (c_lin k) (c_const k)
    BrownianIntegrable.locallyBrownianIntegrable ⟨hpred, fun _ ↦ MemLp.of_bound
      (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
      (|c_lin k| * max |l 0| |u 0| + |c_const k|) (.of_forall fun p ↦ by
        rw [Real.norm_eq_abs]; exact abs_lin_phi_le (hφ_mem p.1 p.2 0 h0S))⟩)
    hdrift0_cont hG_meas hδ_pos hM_meas hM_ge hM3_int hG_props hV₀ hK hdrift_mem

end PredictableVerification

end Papers.arxiv_2503_16039

end
