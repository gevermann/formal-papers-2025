module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Dolinsky, "Exponential hedging for the
   Ornstein–Uhlenbeck process in the presence of linear price impact", arXiv:2509.25472,
   https://arxiv.org/abs/2509.25472, DOI: https://doi.org/10.1017/jpr.2026.10124. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_25472.DominatedGronwall

import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Martingale.MaximalInequality.L2
import TauCeti.Topology.Instances.Real.DyadicGrid

/-!
# Fourth-Moment Doob Bound, Uniform Supremum Moments, and Conditional-Expectation Contraction

Proves the fourth-moment Doob $L^2$ maximal inequality for Brownian motion
(`integral_sq_pathSupSq_brownian_le`), uniform second-moment bounds on the running supremum of
`ouCenteredPrice` across bounded dominated dual drifts
(`exists_uniform_supSq_moments_of_dominated`), and the conditional-expectation $L^2(Q_\eta)$
contraction estimate comparing `optimalFeedbackStrategy` with
$\delta\,\mathbb{E}_{Q_\eta}[B_T - B_t \mid \mathcal{F}_t]$
(`integral_sq_condExp_sub_optimalFeedback_le`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2509.25472».locallyBrownianIntegrable_dualRefDrift`: local Brownian integrability
  of `dualRefDrift` under `refMeasure`.
* `Papers.«arxiv-2509.25472».integral_sq_pathSupSq_brownian_le`: fourth-moment Doob $L^2$
  maximal inequality $\mathbb{E}_Q[(\sup_{t \le T} B_t^2)^2] \le 12 T^2$.
* `Papers.«arxiv-2509.25472».exists_uniform_supSq_moments_of_dominated`: uniform $L^2(Q_\eta)$
  supremum-square moment bound over dominated bounded drifts.
* `Papers.«arxiv-2509.25472».integral_sq_condExp_sub_optimalFeedback_le`: conditional-expectation
  contraction estimate comparing $\hat{\phi}_t$ and $\delta\,\mathbb{E}_{Q_\eta}[B_T - B_t \mid
  \mathcal{F}_t]$.

## Source correspondence

* Section 2, Lemma 2.1 (`\label{lem1}`), lines 342–371 of
  `arxiv.tex`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Finset InformationTheory MeasureTheory ProbabilityTheory Real Set
  TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2509_25472

section DualRefLocalIntegrability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma continuous_riccatiP11_cut {δ : ℝ} (hδ : 0 < δ) (T : ℝ≥0) :
    Continuous fun r : ℝ ↦ riccatiP11 δ (max 0 ((T : ℝ) - r)) :=
  (contDiffOn_riccatiP11 hδ (n := 0)).continuousOn.comp_continuous
    (continuous_const.max (continuous_const.sub continuous_id)) fun _ ↦ le_max_left 0 _

private lemma continuous_riccatiP12_cut {δ : ℝ} (hδ : 0 < δ) (T : ℝ≥0) :
    Continuous fun r : ℝ ↦ riccatiP12 δ (max 0 ((T : ℝ) - r)) :=
  (contDiffOn_riccatiP12 hδ (n := 0)).continuousOn.comp_continuous
    (continuous_const.max (continuous_const.sub continuous_id)) fun _ ↦ le_max_left 0 _

/-- Local Brownian integrability of `dualRefDrift` under the Hitsuda–Girsanov reference measure
`refMeasure hW μ S₀ T` (`0 < δ`). -/
theorem locallyBrownianIntegrable_dualRefDrift {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    LocallyBrownianIntegrable ℱ (refMeasure hW μ S₀ T) (dualRefDrift δ Φ₀ μ S₀ W T) := by
  let R := refMeasure hW μ S₀ T
  have hRP : R ≪ P := refMeasure_absolutelyContinuous hW μ S₀ T
  have hGh : LocallyBrownianIntegrable ℱ R (dualDensityDrift δ Φ₀ μ S₀ W T) :=
    ⟨(locallyBrownianIntegrable_dualDensityDrift hW hWc hδ Φ₀ μ S₀ T).isStronglyPredictable,
      hRP (locallyBrownianIntegrable_dualDensityDrift hW hWc hδ Φ₀ μ S₀ T).ae_memLp⟩
  have hY : LocallyBrownianIntegrable ℱ R (ouDrift μ S₀ W) :=
    ⟨(locallyBrownianIntegrable_ouDrift hW hWc μ S₀).isStronglyPredictable,
      hRP (locallyBrownianIntegrable_ouDrift hW hWc μ S₀).ae_memLp⟩
  have hYc : LocallyBrownianIntegrable ℱ R (fun t ω ↦ if t ≤ T then ouDrift μ S₀ W t ω else 0) :=
    by simpa only [Function.const_apply, WithTop.coe_le_coe] using
      hY.ite_le (isStoppingTime_const ℱ T)
  have heq : dualRefDrift δ Φ₀ μ S₀ W T =
      dualDensityDrift δ Φ₀ μ S₀ W T + fun t ω ↦ if t ≤ T then ouDrift μ S₀ W t ω else 0 := by
    ext t ω; by_cases ht : t ≤ T <;> simp [ht]
  exact heq ▸ hGh.add hYc

end DualRefLocalIntegrability

/-! ### 1. Fourth-Moment Doob Maximal Bound and Uniform Supremum Moments -/

section BrownianFourthMaximal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private noncomputable def dyadicTime (T : ℝ≥0) (k j : ℕ) : ℝ≥0 :=
  ((min j (2 ^ k) : ℕ) : ℝ≥0) * T / (2 : ℝ≥0) ^ k

private lemma dyadicTime_mono (T : ℝ≥0) (k : ℕ) : Monotone (dyadicTime T k) :=
  fun _ _ hij ↦ by dsimp [dyadicTime]; gcongr

private lemma dyadicTime_le (T : ℝ≥0) (k j : ℕ) : dyadicTime T k j ≤ T := by
  dsimp [dyadicTime]; rw [div_le_iff₀ (by positivity)]
  simpa [mul_comm] using mul_le_mul_right
    (by exact_mod_cast min_le_right j (2 ^ k) : ((min j (2 ^ k) : ℕ) : ℝ≥0) ≤ (2 : ℝ≥0) ^ k) T

private lemma dyadicTime_last (T : ℝ≥0) (k : ℕ) : dyadicTime T k (2 ^ k) = T := by
  dsimp [dyadicTime]
  rw [min_self, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity)]

private lemma dyadicTime_step (T : ℝ≥0) (k j : ℕ) :
    dyadicTime T k j = dyadicTime T (k + 1) (2 * j) := by
  dsimp [dyadicTime]
  rw [pow_succ', Nat.mul_min_mul_left, Nat.cast_mul, Nat.cast_ofNat, pow_succ']
  field_simp

private lemma sSup_image_Icc_eq_iSup_partialSups {f : ℝ≥0 → ℝ} (hf : Continuous f) (T : ℝ≥0) :
    sSup (f '' Set.Icc 0 T) = ⨆ k : ℕ, partialSups (fun j ↦ f (dyadicTime T k j)) (2 ^ k) := by
  have hbdd : BddAbove (f '' Icc 0 T) := (isCompact_Icc.image hf).bddAbove
  have hle (k j : ℕ) : f (dyadicTime T k j) ≤ sSup (f '' Icc 0 T) :=
    le_csSup hbdd ⟨dyadicTime T k j, ⟨zero_le, dyadicTime_le T k j⟩, rfl⟩
  have hbdd_k : BddAbove
      (range fun k : ℕ ↦ partialSups (fun j ↦ f (dyadicTime T k j)) (2 ^ k)) := by
    refine ⟨sSup (f '' Icc 0 T), ?_⟩; rintro _ ⟨k, rfl⟩; dsimp only; rw [partialSups_apply]
    exact sup'_le _ _ fun j _ ↦ hle k j
  apply le_antisymm
  · refine csSup_le ⟨f 0, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let t_real : Set.Icc (0 : ℝ) T := ⟨(t : ℝ), ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht.2⟩⟩
    have hcont : Continuous (fun x : Set.Icc (0 : ℝ) T ↦ f ⟨x.1, x.2.1⟩) :=
      hf.comp (Continuous.subtype_mk continuous_subtype_val _)
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hcont.continuousAt ε hε
    obtain ⟨x, hdist, hx_mem⟩ :=
      Metric.dense_iff.mp (dense_iUnion_range_dyadicPoint T.coe_nonneg) t_real δ hδ
    obtain ⟨k, j, rfl⟩ := Set.mem_iUnion.mp hx_mem
    have hx_eq :
        (⟨(dyadicPoint T.coe_nonneg k j).1, (dyadicPoint T.coe_nonneg k j).2.1⟩ : ℝ≥0) =
          dyadicTime T k j := by
      ext; dsimp [dyadicTime]; rw [min_eq_left (Nat.le_of_lt_succ j.isLt)]; push_cast
      simp [coe_dyadicPoint, mul_div_assoc]
    have hlt : |f (dyadicTime T k j) - f t| < ε := by
      simpa only [Real.dist_eq, hx_eq, show (⟨t_real.1, t_real.2.1⟩ : ℝ≥0) = t by ext; rfl]
        using hclose (Metric.mem_ball.mp hdist)
    have hfj : f (dyadicTime T k j) ≤
        ⨆ m : ℕ, partialSups (fun i ↦ f (dyadicTime T m i)) (2 ^ m) := by
      refine le_trans ?_ (le_ciSup hbdd_k k)
      rw [partialSups_apply]
      exact Finset.le_sup' (f := fun i ↦ f (dyadicTime T k i))
        (Finset.mem_Iic.mpr (Nat.le_of_lt_succ j.isLt))
    linarith [(abs_lt.mp hlt).1]
  · refine ciSup_le fun k ↦ ?_; rw [partialSups_apply]; exact sup'_le _ _ fun j _ ↦ hle k j

/-- Fourth-moment Doob $L^2$ maximal inequality for a continuous real Brownian motion on $[0, T]$:
`Integrable (fun ω ↦ (pathSupSq B T ω) ^ 2) Q` and
`∫ ω, (pathSupSq B T ω) ^ 2 ∂Q ≤ 12 * (T : ℝ) ^ 2`. -/
theorem integral_sq_pathSupSq_brownian_le {Q : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B Q) (T : ℝ≥0) :
    Integrable (fun ω ↦ (pathSupSq B T ω) ^ 2) Q ∧
      ∫ ω, (pathSupSq B T ω) ^ 2 ∂Q ≤ 12 * (T : ℝ) ^ 2 := by
  have : IsProbabilityMeasure Q := (hB.hasLaw_eval 0).isProbabilityMeasure
  let B' : ℝ≥0 → Ω → ℝ := fun t ↦ (hB.aemeasurable t).mk (B t)
  have hB'_sm (t : ℝ≥0) : StronglyMeasurable (B' t) :=
    (hB.aemeasurable t).measurable_mk.stronglyMeasurable
  have hB'_ae (t : ℝ≥0) : B t =ᵐ[Q] B' t := (hB.aemeasurable t).ae_eq_mk
  have hB'_pre : IsPreBrownianReal B' Q := hB.toIsPreBrownianReal.congr hB'_ae
  let 𝒢 : Filtration ℝ≥0 mΩ := Filtration.natural B' hB'_sm
  have hB'_filt : IsFilteredPreBrownianReal 𝒢 B' Q :=
    hB'_pre.isFilteredPreBrownianReal_natural hB'_sm
  let f (k j : ℕ) (ω : Ω) : ℝ := (B' (dyadicTime T k j) ω) ^ 2
  let S (k : ℕ) : Ω → ℝ := partialSups (f k) (2 ^ k)
  let ℋ (k : ℕ) : Filtration ℕ mΩ :=
    ⟨fun j ↦ 𝒢 (dyadicTime T k j), fun _ _ hij ↦ 𝒢.mono (dyadicTime_mono T k hij), fun _ ↦ 𝒢.le _⟩
  have hf_sub (k : ℕ) : Submartingale (f k) (ℋ k) Q := by
    refine ⟨fun j ↦ ((hB'_filt.adapted (dyadicTime T k j)).stronglyMeasurable.pow 2),
      fun i j hij ↦ ?_,
      fun j ↦ (hB'_pre.memLp_eval (dyadicTime T k j) ENNReal.ofNat_ne_top).integrable_sq⟩
    have hst := dyadicTime_mono T k hij
    filter_upwards [hB'_filt.condExp_sq hst] with ω hω
    rw [hω]
    exact le_add_of_nonneg_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))
  have hBT4_lp : MemLp (fun ω ↦ (B' T ω) ^ 2) 2 Q := by
    have h4 : MemLp (B' T) ((2 : ℝ≥0∞) * 2) Q := hB'_pre.memLp_eval T (by finiteness)
    have hp : ((2 : ℝ≥0∞) * 2) / 2 = 2 :=
      ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)
    simpa only [hp, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
      h4.norm_rpow_div 2
  have hBT4_eq : ∫ ω, ((B' T ω) ^ 2) ^ 2 ∂Q = 3 * (T : ℝ) ^ 2 := by
    have heq : (fun ω ↦ ((B' T ω) ^ 2) ^ 2) = ((fun x : ℝ ↦ (x - 0) ^ 4) ∘ B' T) := by
      ext ω; simp; ring
    rw [heq, (hB'_pre.hasLaw_eval T).integral_comp
      ((by fun_prop : Continuous fun x : ℝ ↦ (x - 0) ^ 4).aestronglyMeasurable)]
    exact integral_sub_pow_four_gaussianReal 0 T
  have hSk_bd (k : ℕ) : ∫ ω, (S k ω) ^ 2 ∂Q ≤ 12 * (T : ℝ) ^ 2 := by
    have hn : MemLp (f k (2 ^ k)) 2 Q := by
      simpa only [f, dyadicTime_last] using hBT4_lp
    have hdoob := (hf_sub k).integral_sq_partialSups_le
      (fun _ ↦ .of_forall fun _ ↦ sq_nonneg _) (2 ^ k) hn
    have heq : ∫ ω, (f k (2 ^ k) ω) ^ 2 ∂Q = 3 * (T : ℝ) ^ 2 := by
      simpa only [f, dyadicTime_last] using hBT4_eq
    linarith [hdoob, heq]
  have hSk_sm (k : ℕ) : StronglyMeasurable (S k) := by
    rw [show S k = partialSups (f k) (2 ^ k) from rfl, partialSups_apply]
    exact Finset.sup'_induction _ _ (fun _ hf _ hg ↦ hf.sup hg)
      fun j _ ↦ ((hB'_sm (dyadicTime T k j)).pow 2)
  have hSk_mem (k : ℕ) : MemLp (S k) 2 Q := by
    rw [show S k = partialSups (f k) (2 ^ k) from rfl, partialSups_apply]
    have hp : ((2 : ℝ≥0∞) * 2) / 2 = 2 :=
      ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)
    exact Finset.sup'_induction _ _ (p := fun g ↦ MemLp g 2 Q)
      (fun _ hf _ hg ↦ hf.sup hg) fun j _ ↦ by
        have h4 : MemLp (B' (dyadicTime T k j)) ((2 : ℝ≥0∞) * 2) Q :=
          hB'_pre.memLp_eval (dyadicTime T k j) (by finiteness)
        simpa only [f, hp, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
          h4.norm_rpow_div 2
  have hae_agree : ∀ᵐ ω ∂Q, ∀ k j : ℕ, B (dyadicTime T k j) ω = B' (dyadicTime T k j) ω :=
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun j ↦ hB'_ae (dyadicTime T k j)
  have hae_tendsto : ∀ᵐ ω ∂Q, Tendsto (fun k ↦ S k ω) atTop (𝓝 (pathSupSq B T ω)) := by
    filter_upwards [hB.cont, hae_agree] with ω hcω hag
    have hSk_eq (k : ℕ) :
        S k ω = partialSups (fun j ↦ (B (dyadicTime T k j) ω) ^ 2) (2 ^ k) := by
      dsimp only [S]; rw [Pi.partialSups_apply, partialSups_apply, partialSups_apply]
      have hf_eq : (fun j ↦ f k j ω) = fun j ↦ (B (dyadicTime T k j) ω) ^ 2 :=
        funext fun j ↦ by dsimp only [f]; rw [hag k j]
      simp_rw [hf_eq]
    have hSk_mono : Monotone (fun k ↦ S k ω) := monotone_nat_of_le_succ fun k ↦ by
      dsimp only [S]
      rw [Pi.partialSups_apply, Pi.partialSups_apply, partialSups_apply, partialSups_apply]
      refine sup'_le _ _ fun j hj ↦ ?_
      dsimp only [f]; rw [dyadicTime_step T k j]
      exact le_sup' (f := fun i ↦ (B' (dyadicTime T (k + 1) i) ω) ^ 2)
        (by simp only [Finset.mem_Iic, pow_succ'] at hj ⊢; exact Nat.mul_le_mul_left 2 hj)
    have hbdd_k : BddAbove (range fun k ↦ S k ω) := by
      refine ⟨pathSupSq B T ω, ?_⟩
      rintro _ ⟨k, rfl⟩
      dsimp only
      rw [hSk_eq k, partialSups_apply]
      exact sup'_le _ _ fun j _ ↦ sq_le_pathSupSq (dyadicTime_le T k j) hcω
    rw [show pathSupSq B T ω = ⨆ k : ℕ, S k ω by
      simp_rw [hSk_eq]; exact sSup_image_Icc_eq_iSup_partialSups (hcω.pow 2) T]
    exact tendsto_atTop_ciSup hSk_mono hbdd_k
  have h_aem : AEStronglyMeasurable (pathSupSq B T) Q :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hSk_sm k).aestronglyMeasurable) hae_tendsto
  have hlint_le : ∫⁻ ω, ENNReal.ofReal ((pathSupSq B T ω) ^ 2) ∂Q ≤
      ENNReal.ofReal (12 * (T : ℝ) ^ 2) := by
    have hae_sq : (fun ω ↦ ENNReal.ofReal ((pathSupSq B T ω) ^ 2)) =ᵐ[Q]
        fun ω ↦ liminf (fun k ↦ ENNReal.ofReal ((S k ω) ^ 2)) atTop :=
      hae_tendsto.mono fun ω hω ↦ ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (hω.pow 2)).liminf_eq).symm
    rw [lintegral_congr_ae hae_sq]
    refine (lintegral_liminf_le'
      fun k ↦ (((hSk_sm k).measurable.pow_const 2).ennreal_ofReal).aemeasurable).trans ?_
    refine liminf_le_of_le (h := fun b hb ↦ ?_)
    obtain ⟨k, hk⟩ := hb.exists
    calc b ≤ ∫⁻ ω, ENNReal.ofReal ((S k ω) ^ 2) ∂Q := hk
      _ = ENNReal.ofReal (∫ ω, (S k ω) ^ 2 ∂Q) :=
          (ofReal_integral_eq_lintegral_ofReal (hSk_mem k).integrable_sq
            (.of_forall fun _ ↦ sq_nonneg _)).symm
      _ ≤ ENNReal.ofReal (12 * (T : ℝ) ^ 2) := ENNReal.ofReal_le_ofReal (hSk_bd k)
  have hint_sq : Integrable (fun ω ↦ (pathSupSq B T ω) ^ 2) Q :=
    ⟨h_aem.pow 2, (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mpr
      (hlint_le.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint_sq, ?_⟩
  rwa [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_eq_lintegral_ofReal hint_sq (.of_forall fun _ ↦ sq_nonneg _)]

/-- Uniform second moment of `pathSupSq (ouCenteredPrice μ S₀ W) T` under `simpleDualMeasure`
across all locally integrable drifts `η` bounded on `(0, T]` and dominated by `|dualRefDrift|`
(`0 < δ`). -/
theorem exists_uniform_supSq_moments_of_dominated {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    ∃ M_sup : ℝ, 0 ≤ M_sup ∧ ∀ {η : ℝ≥0 → Ω → ℝ},
      LocallyBrownianIntegrable ℱ (refMeasure hW μ S₀ T) η → ∀ {K : ℝ},
      0 ≤ K → (∀ s ∈ Ioc 0 T, ∀ ω, |η s ω| ≤ K) →
      (∀ s ∈ Ioc 0 T, ∀ ω, |η s ω| ≤ |dualRefDrift δ Φ₀ μ S₀ W T s ω|) →
      let Q := simpleDualMeasure hW hWc μ S₀ T η
      Integrable (fun ω ↦ (pathSupSq (ouCenteredPrice μ S₀ W) T ω) ^ 2) Q ∧
        ∫ ω, (pathSupSq (ouCenteredPrice μ S₀ W) T ω) ^ 2 ∂Q ≤ M_sup ∧
        Integrable (pathSupSq (ouCenteredPrice μ S₀ W) T) Q ∧
        ∫ ω, pathSupSq (ouCenteredPrice μ S₀ W) T ω ∂Q ≤ 1 + M_sup := by
  obtain ⟨G₁, G₂, hG₁, hG₂, hgron⟩ :=
    exists_gronwall_bound_pathSupSq_of_dominated (W := W) hδ Φ₀ μ S₀ T
  let M_sup : ℝ := 2 * G₁ ^ 2 + 2 * G₂ ^ 2 * (12 * (T : ℝ) ^ 2)
  refine ⟨M_sup, by positivity, fun {η} hη_loc {K} hK0 hη_bdd hη_dom ↦ ?_⟩
  let Q := simpleDualMeasure hW hWc μ S₀ T η
  let WQ := simpleDualBrownian μ S₀ W T η
  let B := ouCenteredPrice μ S₀ W
  have : IsProbabilityMeasure (refMeasure hW μ S₀ T) :=
    isProbabilityMeasure_refMeasure hW hWc μ S₀ T
  obtain ⟨hQ_prob, _, _, _, _, _, hWQ_bm⟩ :=
    isFilteredPreBrownianReal_simpleDualMeasure hW hWc μ S₀ T hη_loc hη_bdd
  obtain ⟨hWQ_int, hWQ_le⟩ := integral_sq_pathSupSq_brownian_le hWQ_bm T
  have hη_int (ω : Ω) : IntegrableOn (fun s ↦ η s ω) (Ioc 0 T) nnvolume :=
    IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
      ((hη_loc.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable K
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
        rw [Real.norm_eq_abs]; exact hη_bdd s hs ω)
  have hB_pt (ω : Ω) : (pathSupSq B T ω) ^ 2 ≤
      2 * G₁ ^ 2 + 2 * G₂ ^ 2 * (pathSupSq WQ T ω) ^ 2 := by
    have hnn : 0 ≤ pathSupSq B T ω := pathSupSq_nonneg T (continuous_ouCenteredPrice μ S₀ (hWc ω))
    have h1 := pow_le_pow_left₀ hnn (hgron (hWc ω) (hη_int ω) fun s hs ↦ hη_dom s hs ω) 2
    have h2 : (G₁ + G₂ * pathSupSq WQ T ω) ^ 2 ≤ 2 * G₁ ^ 2 + 2 * (G₂ * pathSupSq WQ T ω) ^ 2 :=
      by nlinarith [sq_nonneg (G₁ - G₂ * pathSupSq WQ T ω)]
    calc (pathSupSq B T ω) ^ 2 ≤ 2 * G₁ ^ 2 + 2 * (G₂ * pathSupSq WQ T ω) ^ 2 := h1.trans h2
      _ = 2 * G₁ ^ 2 + 2 * G₂ ^ 2 * (pathSupSq WQ T ω) ^ 2 := by ring
  have hB_aem : AEStronglyMeasurable (pathSupSq B T) Q :=
    (aemeasurable_pathSupSq (fun t ↦ (((stronglyAdapted_ouCenteredPrice μ S₀
      (fun s ↦ (hW.adapted s).stronglyMeasurable) hWc t).mono (ℱ.le t))).aemeasurable) T
      (.of_forall fun ω ↦ continuous_ouCenteredPrice μ S₀ (hWc ω))).aestronglyMeasurable
  have hB_sq_int : Integrable (fun ω ↦ (pathSupSq B T ω) ^ 2) Q :=
    ((integrable_const (2 * G₁ ^ 2)).add (hWQ_int.const_mul (2 * G₂ ^ 2))).mono'
      (hB_aem.pow 2) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hB_pt ω)
  have hB_sq_le : ∫ ω, (pathSupSq B T ω) ^ 2 ∂Q ≤ M_sup := by
    have hint := integral_mono hB_sq_int
      ((integrable_const (2 * G₁ ^ 2)).add (hWQ_int.const_mul (2 * G₂ ^ 2))) hB_pt
    simp only [Pi.add_apply] at hint
    rw [integral_add (integrable_const _) (hWQ_int.const_mul _), integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_const_mul] at hint
    dsimp only [M_sup]
    calc ∫ ω, (pathSupSq B T ω) ^ 2 ∂Q
        ≤ 2 * G₁ ^ 2 + 2 * G₂ ^ 2 * ∫ ω, (pathSupSq WQ T ω) ^ 2 ∂Q := hint
      _ ≤ 2 * G₁ ^ 2 + 2 * G₂ ^ 2 * (12 * (T : ℝ) ^ 2) := by gcongr
      _ = M_sup := rfl
  have hB_int : Integrable (pathSupSq B T) Q :=
    ((integrable_const (1 : ℝ)).add hB_sq_int).mono' hB_aem (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (pathSupSq_nonneg T (continuous_ouCenteredPrice μ S₀
        (hWc ω)))]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (pathSupSq B T ω - 1)])
  have hB_le : ∫ ω, pathSupSq B T ω ∂Q ≤ 1 + M_sup := by
    have hint := integral_mono hB_int ((integrable_const (1 : ℝ)).add hB_sq_int) fun ω ↦ by
      dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (pathSupSq B T ω - 1)]
    simp only [Pi.add_apply] at hint
    rw [integral_add (integrable_const _) hB_sq_int, integral_const, probReal_univ, smul_eq_mul,
      one_mul] at hint
    linarith
  exact ⟨hB_sq_int, hB_sq_le, hB_int, hB_le⟩

end BrownianFourthMaximal

/-! ### 2. Conditional-Expectation Contraction Estimate -/

section CondExpContraction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Conditional-expectation $L^2(Q_\eta)$ contraction bound for any bounded strongly predictable
drift `η` vanishing after `T`:
$$\mathbb{E}_{Q_\eta}\bigl[(\hat{\phi}_t - \delta\,\mathbb{E}_{Q_\eta}[B_T - B_t \mid
  \mathcal{F}_t])^2\bigr] \le \delta^2\,\mathbb{E}_{Q_\eta}\Bigl[\Bigl(\int_t^T \sigma_M(s)
  \bigl(\eta_s - G^{\mathrm{ref}}_s\bigr)\,\mathrm{d}s\Bigr)^2\Bigr].$$ -/
theorem integral_sq_condExp_sub_optimalFeedback_le {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W η : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) {T : ℝ≥0} (hη_pred : IsStronglyPredictable ℱ η) {K : ℝ} (hK0 : 0 ≤ K)
    (hη_bdd : ∀ s ∈ Ioc 0 T, ∀ ω, |η s ω| ≤ K) (hη_gt : ∀ s > T, ∀ ω, η s ω = 0)
    {t : ℝ≥0} (ht : t ≤ T) :
    let Q := simpleDualMeasure hW hWc μ S₀ T η
    ∫ ω, (optimalFeedbackStrategy δ Φ₀ μ S₀ W T t ω -
      δ * Q[fun ω' ↦ ouCenteredPrice μ S₀ W T ω' -
        ouCenteredPrice μ S₀ W t ω' | ℱ t] ω) ^ 2 ∂Q ≤
      δ ^ 2 * ∫ ω, (∫ s in Ioc t T, optimalFeedbackDiffusion δ T s *
        (η s ω - dualRefDrift δ Φ₀ μ S₀ W T s ω) ∂nnvolume) ^ 2 ∂Q := by
  intro Q
  let R := refMeasure hW μ S₀ T
  let WQ := simpleDualBrownian μ S₀ W T η
  let B := ouCenteredPrice μ S₀ W
  let M := optimalDualMartingale δ Φ₀ μ S₀ W T
  let σM := optimalFeedbackDiffusion δ T
  let Gref := dualRefDrift δ Φ₀ μ S₀ W T
  have : IsProbabilityMeasure R := isProbabilityMeasure_refMeasure hW hWc μ S₀ T
  have hη_loc := locallyBrownianIntegrable_of_bdd_Ioc_gt hW hWc μ S₀ hη_pred hK0 hη_bdd hη_gt
  obtain ⟨hQ_prob, hQR, _, hQP, _, hWQ_bm, hWQ_b⟩ :=
    isFilteredPreBrownianReal_simpleDualMeasure hW hWc μ S₀ T hη_loc hη_bdd
  have hη_int (ω : Ω) : IntegrableOn (fun s ↦ η s ω) (Ioc 0 T) nnvolume :=
    IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
      ((hη_pred.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable K
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
        rw [Real.norm_eq_abs]; exact hη_bdd s hs ω)
  have hB_ito :=
    isItoProcess_ouCenteredPrice_stopped_girsanov hW hWc hQP μ S₀ T hWQ_bm hWQ_b.cont
      hη_pred hη_int
  have hW_adp : StronglyAdapted ℱ W := fun s ↦ (hW.adapted s).stronglyMeasurable
  have hM_ito :=
    isItoProcess_optimalDualMartingale_of_eta hWQ_bm hWQ_b.cont hWc hW_adp hδ Φ₀ μ S₀ T
      hη_pred hB_ito
  have hσ_bi := brownianIntegrable_optimalFeedbackDiffusion (ℱ := ℱ) (Q := Q) hδ T
  have hkl := (llr_simpleDualMeasure_bounded_ae_eq hW hWc μ S₀ T hη_pred hK0 hη_bdd hη_gt).2.2
  have hBT_lp := memLp_ouCenteredPrice_of_klDiv_ne_top hW hWc μ S₀ T hQR hkl le_rfl
  have hBt_lp := memLp_ouCenteredPrice_of_klDiv_ne_top hW hWc μ S₀ T hQR hkl ht
  have hB_adp := stronglyAdapted_ouCenteredPrice μ S₀ hW_adp hWc
  have hI_mart := hWQ_bm.martingale_itoIntegral hWQ_b.cont hσ_bi
  let Z : Ω → ℝ := fun ω ↦ ∫ s in Ioc t T, σM s * (η s ω - Gref s ω) ∂nnvolume
  have hGref_int (ω : Ω) : IntegrableOn (fun s ↦ Gref s ω) (Ioc 0 T) nnvolume := by
    let dr_cont : ℝ≥0 → ℝ := fun s ↦
      (riccatiP11 δ (max 0 ((T : ℝ) - (s : ℝ))) * (μ - ouStockPrice μ S₀ W s ω) +
        (riccatiP12 δ (max 0 ((T : ℝ) - (s : ℝ))) - 1) *
          optimalSharePosition δ Φ₀ μ S₀ W T s ω) + (μ - S₀ - B s ω)
    have hcont : Continuous dr_cont :=
      ((((continuous_riccatiP11_cut hδ T).comp NNReal.continuous_coe).mul
          (continuous_const.sub (continuous_ouStockPrice μ S₀ (hWc ω)))).add
        ((((continuous_riccatiP12_cut hδ T).comp NNReal.continuous_coe).sub continuous_const).mul
          (continuous_optimalSharePosition hδ Φ₀ μ S₀ (hWc ω)))).add
        (continuous_const.sub (continuous_ouCenteredPrice μ S₀ (hWc ω)))
    refine (integrableOn_Ioc_of_continuous hcont T).congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
    dsimp only [Gref, dr_cont]
    rw [dualRefDrift_apply, ite_eq_left hs.2, dualDensityDrift_apply, ite_eq_left hs.2,
      ouDrift_eq_sub_ouCenteredPrice, max_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.2))]
  have hσM_int (ω : Ω) : IntegrableOn (fun s ↦ σM s * (η s ω - Gref s ω)) (Ioc 0 T) nnvolume := by
    have hσ_cont : Continuous fun s : ℝ≥0 ↦ 1 - riccatiP12 δ (max 0 ((T : ℝ) - (s : ℝ))) :=
      continuous_const.sub ((continuous_riccatiP12_cut hδ T).comp NNReal.continuous_coe)
    obtain ⟨Cσ, hCσ⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (0 : ℝ≥0) T) hσ_cont.continuousOn
    refine (((hη_int ω).sub (hGref_int ω)).norm.const_mul (max Cσ 0)).mono' ?_ ?_
    · exact ((hσ_bi.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable.mul
        ((hη_int ω).sub (hGref_int ω)).aestronglyMeasurable
    · refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      have hσ_le : |σM s| ≤ max Cσ 0 := by
        dsimp only [σM]; rw [optimalFeedbackDiffusion_apply, ite_eq_left hs.2,
          ← max_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.2))]
        exact (hCσ s ⟨bot_le, hs.2⟩).trans (le_max_left _ _)
      exact mul_le_mul_of_nonneg_right hσ_le (abs_nonneg _)
  have hM_sub_eq : (fun ω ↦ M T ω - M t ω) =ᵐ[Q] fun ω ↦
      Z ω + (hWQ_bm.itoIntegral (fun s _ ↦ σM s) T ω -
        hWQ_bm.itoIntegral (fun s _ ↦ σM s) t ω) := by
    filter_upwards [hM_ito.eq_indist,
      hWQ_bm.localItoIntegral_eq_itoIntegral_indist hWQ_b.cont hσ_bi] with ω hMω hIω
    have hMT := hMω T; have hMt := hMω t
    have hIT := hIω T; have hIt := hIω t
    have hdisj : Disjoint (Ioc 0 t) (Ioc t T) := Set.Ioc_disjoint_Ioc_of_le le_rfl
    have hunion : Ioc 0 t ∪ Ioc t T = Ioc 0 T := Ioc_union_Ioc_eq_Ioc bot_le ht
    have hcongr_T : (∫ s in Ioc 0 T, (if s ≤ T then σM s *
        (η s ω - (dualDensityDrift δ Φ₀ μ S₀ W T s ω + ouDrift μ S₀ W s ω)) else 0) ∂nnvolume) =
        ∫ s in Ioc 0 T, σM s * (η s ω - Gref s ω) ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        dsimp only [Gref]
        rw [ite_eq_left hs.2, dualRefDrift_apply, ite_eq_left hs.2]
    have hcongr_t : (∫ s in Ioc 0 t, (if s ≤ T then σM s *
        (η s ω - (dualDensityDrift δ Φ₀ μ S₀ W T s ω + ouDrift μ S₀ W s ω)) else 0) ∂nnvolume) =
        ∫ s in Ioc 0 t, σM s * (η s ω - Gref s ω) ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        dsimp only [Gref]
        rw [ite_eq_left (hs.2.trans ht), dualRefDrift_apply, ite_eq_left (hs.2.trans ht)]
    have hsplit : (∫ s in Ioc 0 T, σM s * (η s ω - Gref s ω) ∂nnvolume) =
        (∫ s in Ioc 0 t, σM s * (η s ω - Gref s ω) ∂nnvolume) + Z ω := by
      rw [← hunion]
      exact setIntegral_union hdisj measurableSet_Ioc
        ((hσM_int ω).mono_set (Ioc_subset_Ioc_right ht))
        ((hσM_int ω).mono_set (Ioc_subset_Ioc_left bot_le))
    change M T ω = M 0 ω + (∫ s in Ioc 0 T, (if s ≤ T then σM s *
        (η s ω - (dualDensityDrift δ Φ₀ μ S₀ W T s ω + ouDrift μ S₀ W s ω)) else 0) ∂nnvolume) +
      hWQ_bm.localItoIntegral (fun s _ ↦ σM s) T ω at hMT
    change M t ω = M 0 ω + (∫ s in Ioc 0 t, (if s ≤ T then σM s *
        (η s ω - (dualDensityDrift δ Φ₀ μ S₀ W T s ω + ouDrift μ S₀ W s ω)) else 0) ∂nnvolume) +
      hWQ_bm.localItoIntegral (fun s _ ↦ σM s) t ω at hMt
    rw [hcongr_T, hIT] at hMT; rw [hcongr_t, hIt] at hMt
    dsimp only [Z] at hsplit ⊢; linarith
  have hM_T_int : Integrable (M T) Q := by
    have heq : M T = B T := funext fun ω ↦ optimalDualMartingale_at_maturity δ Φ₀ μ S₀ W T ω
    exact heq ▸ hBT_lp.integrable one_le_two
  have hM_t_lp : MemLp (M t) 2 Q := by
    have hsm : StronglyMeasurable (M t) := (hM_ito.stronglyAdapted_X t).mono (ℱ.le t)
    obtain ⟨K₁, K₂, hK₁, hK₂, hφ_lin⟩ :=
      exists_linear_bound_optimalFeedbackStrategy (W := W) hδ Φ₀ μ S₀ T
    have hMt_eq (ω : Ω) :
        M t ω = B t ω + optimalFeedbackStrategy δ Φ₀ μ S₀ W T t ω / δ := by
      have hm := mul_sub_optimalDualMartingale_eq (δ := δ) Φ₀ μ S₀ W ht ω
      change δ * (M t ω - B t ω) = _ at hm
      rw [← hm]; field_simp [hδ.ne']; ring
    have hsup := integrable_pathSupSq_of_klDiv_ne_top hW hWc μ S₀ T hQR hkl
    refine (memLp_two_iff_integrable_sq hsm.aestronglyMeasurable).mpr ?_
    refine ((integrable_const (4 * (K₁ / δ) ^ 2)).add
      (hsup.const_mul (2 + 4 * (K₂ / δ) ^ 2))).mono' (hsm.pow 2).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hMt_eq ω]
    have hBt_sq : (B t ω) ^ 2 ≤ pathSupSq B T ω :=
      sq_le_pathSupSq ht (continuous_ouCenteredPrice μ S₀ (hWc ω))
    have hφ_abs := hφ_lin t (hWc ω)
    have hφ_div_sq : (optimalFeedbackStrategy δ Φ₀ μ S₀ W T t ω / δ) ^ 2 ≤
        2 * (K₁ / δ) ^ 2 + 2 * (K₂ / δ) ^ 2 * pathSupSq B T ω := by
      have h1 : |optimalFeedbackStrategy δ Φ₀ μ S₀ W T t ω / δ| ≤
          K₁ / δ + (K₂ / δ) * Real.sqrt (pathSupSq B T ω) := by
        rw [abs_div, abs_of_pos hδ]
        calc |optimalFeedbackStrategy δ Φ₀ μ S₀ W T t ω| / δ
            ≤ (K₁ + K₂ * Real.sqrt (pathSupSq B T ω)) / δ :=
              div_le_div_of_nonneg_right hφ_abs hδ.le
          _ = K₁ / δ + (K₂ / δ) * Real.sqrt (pathSupSq B T ω) := by ring
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at h2
      have h3 : (K₁ / δ + (K₂ / δ) * Real.sqrt (pathSupSq B T ω)) ^ 2 ≤
          2 * (K₁ / δ) ^ 2 + 2 * ((K₂ / δ) * Real.sqrt (pathSupSq B T ω)) ^ 2 := by
        nlinarith [sq_nonneg (K₁ / δ - (K₂ / δ) * Real.sqrt (pathSupSq B T ω))]
      refine (h2.trans h3).trans_eq ?_
      rw [mul_pow, Real.sq_sqrt (pathSupSq_nonneg T (continuous_ouCenteredPrice μ S₀ (hWc ω)))]
      ring
    have h2ab : (B t ω + optimalFeedbackStrategy δ Φ₀ μ S₀ W T t ω / δ) ^ 2 ≤
        2 * (B t ω) ^ 2 + 2 * (optimalFeedbackStrategy δ Φ₀ μ S₀ W T t ω / δ) ^ 2 := by
      nlinarith [sq_nonneg (B t ω - optimalFeedbackStrategy δ Φ₀ μ S₀ W T t ω / δ)]
    dsimp only [Pi.add_apply]; linarith
  have hM_t_int : Integrable (M t) Q := hM_t_lp.integrable one_le_two
  have hI_T_int : Integrable (hWQ_bm.itoIntegral (fun s _ ↦ σM s) T) Q :=
    (hWQ_bm.memLp_itoIntegral hWQ_b.cont hσ_bi T).integrable one_le_two
  have hI_t_int : Integrable (hWQ_bm.itoIntegral (fun s _ ↦ σM s) t) Q :=
    (hWQ_bm.memLp_itoIntegral hWQ_b.cont hσ_bi t).integrable one_le_two
  have hZ_int : Integrable Z Q :=
    ((hM_T_int.sub hM_t_int).sub (hI_T_int.sub hI_t_int)).congr
      (hM_sub_eq.mono fun ω hω ↦ by dsimp only [Pi.sub_apply] at hω ⊢; linarith)
  have hZ_sq_int : Integrable (fun ω ↦ (Z ω) ^ 2) Q := by
    obtain ⟨D₁, D₂, hD₁, hD₂, hG_lin⟩ := exists_linear_bound_dualRefDrift (W := W) hδ Φ₀ μ S₀ T
    have hσ_cont : Continuous fun s : ℝ≥0 ↦ 1 - riccatiP12 δ (max 0 ((T : ℝ) - (s : ℝ))) :=
      continuous_const.sub ((continuous_riccatiP12_cut hδ T).comp NNReal.continuous_coe)
    obtain ⟨Cσ, hCσ⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (0 : ℝ≥0) T) hσ_cont.continuousOn
    let Kσ : ℝ := max Cσ 0
    have hKσ : 0 ≤ Kσ := le_max_right _ _
    have hsup := integrable_pathSupSq_of_klDiv_ne_top hW hWc μ S₀ T hQR hkl
    have hZ_aem : AEStronglyMeasurable Z Q := hZ_int.aestronglyMeasurable
    refine ((integrable_const ((T : ℝ) ^ 2 * Kσ ^ 2 * (2 * K ^ 2 + 4 * D₁ ^ 2))).add
      (hsup.const_mul ((T : ℝ) ^ 2 * Kσ ^ 2 * (4 * D₂ ^ 2)))).mono' (hZ_aem.pow 2)
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hZ_abs : |Z ω| ≤ (T : ℝ) * Kσ * (K + D₁ + D₂ * Real.sqrt (pathSupSq B T ω)) := by
      have hbnd_s : IntegrableOn
          (fun _ : ℝ≥0 ↦ Kσ * (K + D₁ + D₂ * Real.sqrt (pathSupSq B T ω)))
          (Ioc t T) nnvolume := integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
      calc |Z ω| ≤ ∫ s in Ioc t T, |σM s * (η s ω - Gref s ω)| ∂nnvolume := by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun s ↦ σM s * (η s ω - Gref s ω))
        _ ≤ ∫ _ in Ioc t T, Kσ * (K + D₁ + D₂ * Real.sqrt (pathSupSq B T ω)) ∂nnvolume := by
            refine setIntegral_mono_on ((hσM_int ω).mono_set (Ioc_subset_Ioc_left bot_le)).norm
              hbnd_s measurableSet_Ioc fun s hs ↦ ?_
            have hsT : s ∈ Ioc 0 T := ⟨bot_le.trans_lt hs.1, hs.2⟩
            have hσs : |σM s| ≤ Kσ := by
              dsimp only [σM]; rw [optimalFeedbackDiffusion_apply, ite_eq_left hs.2,
                ← max_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.2))]
              exact (hCσ s ⟨bot_le, hs.2⟩).trans (le_max_left _ _)
            have hηs : |η s ω| ≤ K := hη_bdd s hsT ω
            have hGs : |Gref s ω| ≤ D₁ + D₂ * Real.sqrt (pathSupSq B T ω) := hG_lin s (hWc ω)
            rw [abs_mul]
            exact mul_le_mul hσs
              ((abs_sub _ _).trans ((add_le_add hηs hGs).trans_eq (add_assoc _ _ _).symm))
              (abs_nonneg _) hKσ
        _ = ((T : ℝ) - (t : ℝ)) * (Kσ * (K + D₁ + D₂ * Real.sqrt (pathSupSq B T ω))) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc,
              ENNReal.coe_toReal, NNReal.coe_sub ht]
        _ ≤ (T : ℝ) * Kσ * (K + D₁ + D₂ * Real.sqrt (pathSupSq B T ω)) := by
            have hsub_le : (T : ℝ) - (t : ℝ) ≤ (T : ℝ) := by linarith [t.coe_nonneg]
            calc ((T : ℝ) - (t : ℝ)) * (Kσ * (K + D₁ + D₂ * Real.sqrt (pathSupSq B T ω)))
                ≤ (T : ℝ) * (Kσ * (K + D₁ + D₂ * Real.sqrt (pathSupSq B T ω))) :=
                  mul_le_mul_of_nonneg_right hsub_le (by positivity)
              _ = (T : ℝ) * Kσ * (K + D₁ + D₂ * Real.sqrt (pathSupSq B T ω)) := by ring
    have hsq1 := pow_le_pow_left₀ (abs_nonneg _) hZ_abs 2
    rw [sq_abs] at hsq1
    have hMnn := pathSupSq_nonneg T (continuous_ouCenteredPrice μ S₀ (hWc ω))
    have hsq2 : (K + D₁ + D₂ * Real.sqrt (pathSupSq B T ω)) ^ 2 ≤
        2 * K ^ 2 + 4 * D₁ ^ 2 + 4 * D₂ ^ 2 * pathSupSq B T ω := by
      have a1 : (K + (D₁ + D₂ * Real.sqrt (pathSupSq B T ω))) ^ 2 ≤
          2 * K ^ 2 + 2 * (D₁ + D₂ * Real.sqrt (pathSupSq B T ω)) ^ 2 := by
        nlinarith [sq_nonneg (K - (D₁ + D₂ * Real.sqrt (pathSupSq B T ω)))]
      have a2 : (D₁ + D₂ * Real.sqrt (pathSupSq B T ω)) ^ 2 ≤
          2 * D₁ ^ 2 + 2 * (D₂ * Real.sqrt (pathSupSq B T ω)) ^ 2 := by
        nlinarith [sq_nonneg (D₁ - D₂ * Real.sqrt (pathSupSq B T ω))]
      have a3 : (D₂ * Real.sqrt (pathSupSq B T ω)) ^ 2 = D₂ ^ 2 * pathSupSq B T ω := by
        rw [mul_pow, Real.sq_sqrt hMnn]
      rw [← add_assoc] at a1
      linarith
    dsimp only [Pi.add_apply]
    calc (Z ω) ^ 2 ≤
          ((T : ℝ) * Kσ) ^ 2 * (K + D₁ + D₂ * Real.sqrt (pathSupSq B T ω)) ^ 2 := by
            refine hsq1.trans_eq ?_; ring
      _ ≤ ((T : ℝ) * Kσ) ^ 2 * (2 * K ^ 2 + 4 * D₁ ^ 2 + 4 * D₂ ^ 2 * pathSupSq B T ω) :=
          mul_le_mul_of_nonneg_left hsq2 (sq_nonneg _)
      _ = (T : ℝ) ^ 2 * Kσ ^ 2 * (2 * K ^ 2 + 4 * D₁ ^ 2) +
            (T : ℝ) ^ 2 * Kσ ^ 2 * (4 * D₂ ^ 2) * pathSupSq B T ω := by ring
  have hce_bridge : (fun ω ↦ optimalFeedbackStrategy δ Φ₀ μ S₀ W T t ω -
      δ * Q[fun ω' ↦ B T ω' - B t ω' | ℱ t] ω) =ᵐ[Q] fun ω ↦ -δ * Q[Z | ℱ t] ω := by
    have hCE_B := condExp_sub (m := ℱ t) (hBT_lp.integrable one_le_two)
      (hBt_lp.integrable one_le_two)
    have hBt_self := condExp_of_stronglyMeasurable (ℱ.le t) (hB_adp t)
      (hBt_lp.integrable one_le_two)
    have hCE_M := condExp_sub (m := ℱ t) hM_T_int hM_t_int
    have hMt_self := condExp_of_stronglyMeasurable (ℱ.le t) (hM_ito.stronglyAdapted_X t) hM_t_int
    have hCE_I := condExp_sub (m := ℱ t) hI_T_int hI_t_int
    have hI_mart_eq := hI_mart.condExp_ae_eq ht
    have hI_self := condExp_of_stronglyMeasurable (ℱ.le t) (hI_mart.stronglyAdapted t) hI_t_int
    have hCE_congr : Q[fun ω ↦ M T ω - M t ω | ℱ t] =ᵐ[Q]
        Q[fun ω ↦ Z ω + (hWQ_bm.itoIntegral (fun s _ ↦ σM s) T ω -
          hWQ_bm.itoIntegral (fun s _ ↦ σM s) t ω) | ℱ t] :=
      condExp_congr_ae hM_sub_eq
    have hCE_add := condExp_add (m := ℱ t) hZ_int (hI_T_int.sub hI_t_int)
    filter_upwards [hCE_B, hCE_M, hCE_I, hI_mart_eq, hCE_congr, hCE_add] with ω
        hBω hMω hIω hI_eq hCω hAω
    change Q[B T - B t | ℱ t] ω = Q[B T | ℱ t] ω - Q[B t | ℱ t] ω at hBω
    change Q[M T - M t | ℱ t] ω = Q[M T | ℱ t] ω - Q[M t | ℱ t] ω at hMω
    have hI_zero : Q[hWQ_bm.itoIntegral (fun s _ ↦ σM s) T -
        hWQ_bm.itoIntegral (fun s _ ↦ σM s) t | ℱ t] ω = 0 := by
      rw [hIω, Pi.sub_apply, hI_eq, hI_self, sub_self]
    have hMT_BT : Q[M T | ℱ t] ω = Q[B T | ℱ t] ω := by
      rw [show M T = B T from
        funext fun ω' ↦ optimalDualMartingale_at_maturity δ Φ₀ μ S₀ W T ω']
    have hMt_self_ω : Q[M t | ℱ t] ω = M t ω := congrFun hMt_self ω
    have hCE_MT_sub : Q[B T | ℱ t] ω - M t ω = Q[Z | ℱ t] ω := by
      rw [← hMT_BT, ← hMt_self_ω, ← hMω]
      change Q[fun ω' ↦ M T ω' - M t ω' | ℱ t] ω = Q[Z | ℱ t] ω
      rw [hCω]
      change Q[Z + (hWQ_bm.itoIntegral (fun s _ ↦ σM s) T -
        hWQ_bm.itoIntegral (fun s _ ↦ σM s) t) | ℱ t] ω = Q[Z | ℱ t] ω
      rw [hAω, Pi.add_apply, hI_zero, add_zero]
    rw [← mul_sub_optimalDualMartingale_eq Φ₀ μ S₀ W ht ω]
    change δ * (M t ω - B t ω) - δ * Q[B T - B t | ℱ t] ω = -δ * Q[Z | ℱ t] ω
    rw [hBω, hBt_self]
    dsimp only [B] at hCE_MT_sub ⊢
    calc δ * (M t ω - ouCenteredPrice μ S₀ W t ω) -
          δ * (Q[ouCenteredPrice μ S₀ W T | ℱ t] ω - ouCenteredPrice μ S₀ W t ω)
        = -δ * (Q[ouCenteredPrice μ S₀ W T | ℱ t] ω - M t ω) := by ring
      _ = -δ * Q[Z | ℱ t] ω := by rw [hCE_MT_sub]
  have hcongr_sq : ∫ ω, (optimalFeedbackStrategy δ Φ₀ μ S₀ W T t ω -
      δ * Q[fun ω' ↦ B T ω' - B t ω' | ℱ t] ω) ^ 2 ∂Q =
      δ ^ 2 * ∫ ω, (Q[Z | ℱ t] ω) ^ 2 ∂Q := by
    rw [← integral_const_mul]
    refine integral_congr_ae (hce_bridge.mono fun ω hω ↦ ?_)
    dsimp only at hω ⊢; rw [hω]; ring
  have hcontr : ∫ ω, (Q[Z | ℱ t] ω) ^ 2 ∂Q ≤ ∫ ω, (Z ω) ^ 2 ∂Q := by
    have hZ2 : Integrable (fun ω ↦ ‖Z ω‖ ^ (2 : ℝ)) Q := by
      simpa only [Real.norm_eq_abs, Real.rpow_two, sq_abs] using hZ_sq_int
    simpa only [Real.norm_eq_abs, Real.rpow_two, sq_abs] using
      integral_norm_condExp_rpow_le (m := ℱ t) (μ := Q) (f := Z) (p := 2) one_le_two hZ2
  rw [hcongr_sq]
  exact mul_le_mul_of_nonneg_left hcontr (sq_nonneg δ)

end CondExpContraction

end Papers.arxiv_2509_25472

end
