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

public import Papers.arxiv_2501_02396.ExpOUModel
public import PaperLib.Probability.StochasticCalculus.Girsanov
public import PaperLib.Probability.BrownianMotion.Planar.Correlated

import PaperLib.Probability.StochasticCalculus.LevyCharacterization.Basic
import PaperLib.Probability.StochasticCalculus.Novikov
import PaperLib.Probability.StochasticCalculus.StochasticExpSDE
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Process.StochasticInterval
import TauCeti.Probability.Process.TimeMeasure

/-!
# Girsanov Drift Transformations, Bayes Martingales, and Orthogonal Brownian Invariance

This module establishes the measure-change and stochastic-calculus bridge theorems needed to
analyze the minimal-entropy equivalent martingale measure $Q^o$ in Yuri Kabanov and Mikhail A.
Sonin, *"On the entropy-minimal martingale measure in the exponential Ornstein--Uhlenbeck
stochastic volatility model"* (`arXiv:2501.02396v1`):

1. **Pathwise indistinguishability and `withDensity` integration**:
   `indist_of_ae_continuous_forall_ae_eq`, `integrable_withDensity_ofReal_iff`, and
   `integral_withDensity_ofReal_eq`.
2. **Girsanov drift change for Itô and local Itô integrals**:
   `simpleGains_sub_of_drift_eq`, `itoIntegral_girsanovDrift_eq_of_bdd`, and
   `localItoIntegral_girsanovDrift_eq`.
3. **Bayes martingale criterion and Itô product rule**:
   `martingale_Q_of_martingale_mul`, `isItoProcess_const_mul`, and
   `isItoProcess_mul_of_isItoProcess`.
4. **Correlation invariance under Girsanov change of measure**:
   `integrable_pow_four_of_memLp`, `integrable_sq_mul_sq_of_memLp_four`,
   `ae_eq_smul_of_martingale_mul_sub`,
   `isFilteredCorrelatedBrownian_girsanovDrift_zero_of_bdd`, and
   `isFilteredCorrelatedBrownian_girsanovDrift_zero`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2501_02396

/-! ### 1. Pathwise Indistinguishability and `withDensity` Integration -/

/-- Two `P`-a.s. continuous processes on `ℝ≥0` that agree `P`-a.s. at each time `t : ℝ≥0` are
`P`-indistinguishable. -/
theorem indist_of_ae_continuous_forall_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X Y : ℝ≥0 → Ω → ℝ}
    (hcX : ∀ᵐ ω ∂P, Continuous (X · ω)) (hcY : ∀ᵐ ω ∂P, Continuous (Y · ω))
    (hae : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, X t ω = Y t ω) : X ≡ᵐ[P] Y := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  filter_upwards [hcX, hcY, (ae_ball_iff hD_count).mpr fun d _ ↦ hae d] with ω hX hY hd t
  exact ((isClosed_eq hX hY).closure_subset_iff.mpr hd) (hD_dense t)

/-- Integrability of `f` against `P.withDensity (fun ω ↦ ENNReal.ofReal (g ω))` is equivalent to
integrability of `g * f` against `P` when `0 ≤ᵐ[P] g` and `Integrable g P`. -/
theorem integrable_withDensity_ofReal_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {g f : Ω → ℝ} (hg_nn : 0 ≤ᵐ[P] g) (hg_int : Integrable g P) :
    Integrable f (P.withDensity fun ω ↦ ENNReal.ofReal (g ω)) ↔
      Integrable (fun ω ↦ g ω * f ω) P := by
  have hgg' : g =ᵐ[P] hg_int.aemeasurable.mk g := hg_int.aemeasurable.ae_eq_mk
  have hdens : (fun ω ↦ ENNReal.ofReal (g ω)) =ᵐ[P]
      (ENNReal.ofReal ∘ hg_int.aemeasurable.mk g) :=
    hgg'.mono fun _ hω ↦ congrArg ENNReal.ofReal hω
  rw [withDensity_congr_ae hdens,
    integrable_withDensity_iff (ENNReal.measurable_ofReal.comp hg_int.aemeasurable.measurable_mk)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine ⟨fun h ↦ h.congr ?_, fun h ↦ h.congr ?_⟩ <;>
    (filter_upwards [hgg', hg_nn] with ω hω hnn
     dsimp only [Function.comp_apply]; rw [← hω, ENNReal.toReal_ofReal hnn, mul_comm])

/-- Integration against `P.withDensity (fun ω ↦ ENNReal.ofReal (g ω))` equals integration of
`g * f` against `P` when `0 ≤ᵐ[P] g` and `Integrable g P`. -/
theorem integral_withDensity_ofReal_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {g f : Ω → ℝ} (hg_nn : 0 ≤ᵐ[P] g) (hg_int : Integrable g P) :
    ∫ ω, f ω ∂(P.withDensity fun ω ↦ ENNReal.ofReal (g ω)) = ∫ ω, g ω * f ω ∂P := by
  have hgg' : g =ᵐ[P] hg_int.aemeasurable.mk g := hg_int.aemeasurable.ae_eq_mk
  have hdens : (fun ω ↦ ENNReal.ofReal (g ω)) =ᵐ[P]
      (ENNReal.ofReal ∘ hg_int.aemeasurable.mk g) :=
    hgg'.mono fun _ hω ↦ congrArg ENNReal.ofReal hω
  rw [withDensity_congr_ae hdens,
    integral_withDensity_eq_integral_toReal_smul
      (ENNReal.measurable_ofReal.comp hg_int.aemeasurable.measurable_mk)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_; filter_upwards [hgg', hg_nn] with ω hω hnn
  rw [smul_eq_mul, Function.comp_apply, ← hω, ENNReal.toReal_ofReal hnn]

/-! ### 2. Girsanov Drift Transformation for Itô and Local Itô Integrals -/

/-- Simple gains difference under a deterministic cumulative drift shift
$B'_u = B_u + \int_0^{u \wedge T} f(s)\,ds$ on $t \le T$. -/
theorem simpleGains_sub_of_drift_eq {Ω : Type*} {B B' : ℝ≥0 → Ω → ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) {T t : ℝ≥0} (htT : t ≤ T)
    (hB'_eq : ∀ u ω, B' u ω = B u ω + ∫ s in Ioc 0 (min u T), f (s : ℝ) ∂nnvolume)
    (n : ℕ) (τ : ℕ → ℝ≥0) (hτ0 : τ 0 = 0) (hτ_mono : MonotoneOn τ (Iic n))
    (a : ℕ → Ω → ℝ) (ω : Ω) :
    simpleGains τ n a B' t ω - simpleGains τ n a B t ω =
      ∫ s in Ioc 0 t, simpleHolding τ n a s ω * f (s : ℝ) ∂nnvolume := by
  have hint_f (u : ℝ≥0) : IntegrableOn (fun s : ℝ≥0 ↦ f (s : ℝ)) (Ioc 0 u) nnvolume :=
    integrableOn_nnvolume_of_continuous (hf.comp NNReal.continuous_coe) u
  have hcell (j : ℕ) (hj : j < n) :
      (B' (min (τ (j + 1)) t) ω - B' (min (τ j) t) ω) -
        (B (min (τ (j + 1)) t) ω - B (min (τ j) t) ω) =
      ∫ s in Ioc (min (τ j) t) (min (τ (j + 1)) t), f (s : ℝ) ∂nnvolume := by
    let u₁ := min (τ j) t; let u₂ := min (τ (j + 1)) t; have hu₁₂ : u₁ ≤ u₂ := min_le_min_right t
      (hτ_mono (mem_Iic.mpr hj.le) (mem_Iic.mpr (Nat.succ_le_of_lt hj)) (Nat.le_succ j))
    rw [hB'_eq u₂ ω, hB'_eq u₁ ω, min_eq_left ((min_le_right _ _).trans htT),
      min_eq_left ((min_le_right _ _).trans htT)]
    have hadd : ∫ s in Ioc 0 u₂, f (s : ℝ) ∂nnvolume =
        (∫ s in Ioc 0 u₁, f (s : ℝ) ∂nnvolume) + ∫ s in Ioc u₁ u₂, f (s : ℝ) ∂nnvolume := by
      rw [← Ioc_union_Ioc_eq_Ioc zero_le hu₁₂]
      exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        ((hint_f u₂).mono_set (Ioc_subset_Ioc_right hu₁₂))
        ((hint_f u₂).mono_set (Ioc_subset_Ioc zero_le le_rfl))
    dsimp only [u₁, u₂] at hadd ⊢; linarith
  rw [simpleGains_def, simpleGains_def, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun j hj ↦ by rw [← mul_sub, hcell j (Finset.mem_range.mp hj)],
    show (fun s : ℝ≥0 ↦ simpleHolding τ n a s ω * f (s : ℝ)) = fun s : ℝ≥0 ↦
        ∑ j ∈ Finset.range n, (Ioc (τ j) (τ (j + 1))).indicator (fun r ↦ a j ω * f (r : ℝ)) s by
      ext s; rw [simpleHolding_def, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by
        by_cases hs : s ∈ Ioc (τ j) (τ (j + 1)) <;> simp [hs],
    integral_finsetSum _ fun j _ ↦ ((hint_f t).const_mul (a j ω)).indicator measurableSet_Ioc]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hτj0 : 0 ≤ τ j := hτ0 ▸ hτ_mono (mem_Iic.mpr (Nat.zero_le _))
    (mem_Iic.mpr (Finset.mem_range.mp hj).le) (Nat.zero_le _)
  have hinter : Ioc 0 t ∩ Ioc (τ j) (τ (j + 1)) = Ioc (min (τ j) t) (min (τ (j + 1)) t) := by
    ext s; simp only [mem_inter_iff, mem_Ioc, le_min_iff]
    refine ⟨fun ⟨⟨_, hst⟩, hs1, hs2⟩ ↦ ⟨?_, hs2, hst⟩, fun ⟨hs1, hs2, hst⟩ ↦ ?_⟩
    · by_cases h1 : τ j ≤ t
      · rwa [min_eq_left h1]
      · exfalso; exact h1 (hs1.le.trans hst)
    · have hτjs : τ j < s := (min_lt_iff.mp hs1).resolve_right (not_lt_of_ge hst)
      exact ⟨⟨lt_of_le_of_lt hτj0 hτjs, hst⟩, ⟨hτjs, hs2⟩⟩
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_comm, hinter, integral_const_mul]

/-- Girsanov drift identity for `itoIntegral` of uniformly bounded predictable integrands `H`
on `t ≤ T`. -/
theorem itoIntegral_girsanovDrift_eq_of_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B B' : ℝ≥0 → Ω → ℝ} {P Q : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcB : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    (hB' : IsFilteredPreBrownianReal ℱ B' Q) (hcB' : ∀ᵐ ω ∂Q, Continuous (fun t ↦ B' t ω))
    (hQP : Q ≪ P) (hPQ : P ≪ Q) {f : ℝ → ℝ} (hf : Continuous f) {T : ℝ≥0}
    (hB'_eq : ∀ u ω, B' u ω = B u ω + ∫ s in Ioc 0 (min u T), f (s : ℝ) ∂nnvolume)
    {H : ℝ≥0 → Ω → ℝ} (hH_pred : IsStronglyPredictable ℱ H) {K : ℝ} (hK0 : 0 ≤ K)
    (hHb : ∀ s ω, |H s ω| ≤ K) {t : ℝ≥0} (htT : t ≤ T) :
    ∀ᵐ ω ∂P, hB'.itoIntegral H t ω =
      hB.itoIntegral H t ω + ∫ s in Ioc 0 t, H s ω * f (s : ℝ) ∂nnvolume := by
  have hP_prob : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hQ_prob : IsProbabilityMeasure Q := (hB'.hasLaw_eval 0).isProbabilityMeasure
  have htime_eq (u : ℝ≥0) : (volume.restrict (Ioc 0 (u : ℝ))).comap ((↑) : ℝ≥0 → ℝ) =
      timeMeasure u := by rw [timeMeasure_def, NNReal.comap_volume_restrict_Ioc]
  have hf' : Continuous (fun s : ℝ≥0 ↦ f (s : ℝ)) := hf.comp NNReal.continuous_coe
  have hH_P := brownianIntegrable_of_isStronglyPredictable_bdd (P := P) hH_pred K hHb
  have hH_Q := brownianIntegrable_of_isStronglyPredictable_bdd (P := Q) hH_pred K hHb
  obtain ⟨n, τ, a, hτ0, hτ_mono, ha_sm, ha_bdd, herr_P⟩ :=
    exists_seq_simpleHolding_bdd_tendsto_eLpNorm (P := P) hH_pred hK0 hHb
  let S (m : ℕ) (p : ℝ≥0 × Ω) : ℝ := simpleHolding (τ m) (n m) (a m) p.1 p.2
  have hS_bdd (m : ℕ) (p : ℝ≥0 × Ω) : |S m p| ≤ K := by
    dsimp only [S]; by_cases hex : ∃ j ∈ Finset.range (n m), p.1 ∈ Ioc (τ m j) (τ m (j + 1))
    · obtain ⟨j, hj, hpj⟩ := hex
      rw [simpleHolding_of_mem_Ioc (hτ_mono m) (Finset.mem_range.mp hj) hpj p.2]
      exact ha_bdd m j (Finset.mem_range.mp hj) p.2
    · rw [show simpleHolding (τ m) (n m) (a m) p.1 p.2 = 0 by
        rw [simpleHolding_def]; exact Finset.sum_eq_zero fun j hj ↦
          indicator_of_notMem (fun hpj ↦ hex ⟨j, hj, hpj⟩) _, abs_zero]; exact hK0
  have hS_bi (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ) :
      BrownianIntegrable ℱ μ (simpleHolding (τ m) (n m) (a m)) :=
    brownianIntegrable_of_isStronglyPredictable_bdd (P := μ)
      (isStronglyPredictable_simpleHolding fun j hj ↦ ha_sm m j hj) K (fun s ω ↦ hS_bdd m (s, ω))
  obtain ⟨φ₁, hφ₁, hS_ae_P⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (herr_P t)).exists_seq_tendsto_ae
  have hmem_Q (k : ℕ) : MemLp (fun p : ℝ≥0 × Ω ↦
      simpleHolding (τ (φ₁ k)) (n (φ₁ k)) (a (φ₁ k)) p.1 p.2 - H p.1 p.2) 2
      ((timeMeasure t).prod Q) := by
    rw [← htime_eq t]
    exact (((hS_bi Q (φ₁ k)).2 t).sub (hH_Q.2 t) :
      MemLp (fun p : ℝ≥0 × Ω ↦ simpleHolding (τ (φ₁ k)) (n (φ₁ k)) (a (φ₁ k)) p.1 p.2 - H p.1 p.2)
        2 ((volume.restrict (Ioc 0 (t : ℝ))).comap ((↑) : ℝ≥0 → ℝ) |>.prod Q))
  have herr_Q : Tendsto (fun k ↦ eLpNorm
      (fun p : ℝ≥0 × Ω ↦ simpleHolding (τ (φ₁ k)) (n (φ₁ k)) (a (φ₁ k)) p.1 p.2 - H p.1 p.2) 2
        ((timeMeasure t).prod Q)) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_two_zero_of_tendsto_integral_sq hmem_Q ?_
    rw [← (by simp : ∫ _ : ℝ≥0 × Ω, (0 : ℝ) ∂((timeMeasure t).prod Q) = 0)]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * K) ^ 2)
      (fun k ↦ (hmem_Q k).aestronglyMeasurable.pow 2) (integrable_const _)
      (fun k ↦ .of_forall fun p ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      have h1 := abs_sub_le (S (φ₁ k) p) 0 (H p.1 p.2)
      simp only [sub_zero, zero_sub, abs_neg] at h1; linarith [hS_bdd (φ₁ k) p, hHb p.1 p.2]
    · filter_upwards [(Measure.AbsolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl hQP)
        (hS_ae_P.mono fun p hp ↦ by simpa [S] using hp.sub_const (H p.1 p.2))] with p hp
      have hp2 : Tendsto (fun k ↦ (simpleHolding (τ (φ₁ k)) (n (φ₁ k)) (a (φ₁ k)) p.1 p.2 -
          H p.1 p.2) ^ 2) atTop (𝓝 ((0 : ℝ) ^ 2)) :=
        (continuous_pow 2).continuousAt.tendsto.comp hp
      rwa [zero_pow two_ne_zero] at hp2
  have ha_mem (μ : Measure Ω) [IsFiniteMeasure μ] (m j : ℕ) (hj : j < n m) : MemLp (a m j) 2 μ :=
    MemLp.of_bound ((ha_sm m j hj).mono (ℱ.le (τ m j))).aestronglyMeasurable K
      (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using ha_bdd m j hj ω)
  obtain ⟨φ₂, hφ₂, hGP_ae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    ((hB.isBrownianItoIntegral_itoIntegral hcB hH_P).tendsto_simpleGains t (n ∘ φ₁) (τ ∘ φ₁)
      (a ∘ φ₁) (fun k ↦ hτ_mono (φ₁ k)) (fun k ↦ ha_sm (φ₁ k)) (fun k ↦ ha_mem P (φ₁ k))
      ((herr_P t).comp hφ₁.tendsto_atTop))).exists_seq_tendsto_ae
  obtain ⟨φ₃, hφ₃, hGQ_ae⟩ := ((tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    ((hB'.isBrownianItoIntegral_itoIntegral hcB' hH_Q).tendsto_simpleGains t (n ∘ φ₁) (τ ∘ φ₁)
      (a ∘ φ₁) (fun k ↦ hτ_mono (φ₁ k)) (fun k ↦ ha_sm (φ₁ k)) (fun k ↦ ha_mem Q (φ₁ k))
      herr_Q)).comp hφ₂.tendsto_atTop).exists_seq_tendsto_ae
  let ψ := φ₁ ∘ φ₂ ∘ φ₃
  obtain ⟨Cf, hCf⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    hf'.continuousOn
  let Mf := max Cf 0; have hint_sub_Ioc (m : ℕ) (ω : Ω) :
      IntegrableOn (fun s : ℝ≥0 ↦ (S m (s, ω) - H s ω) * f (s : ℝ)) (Ioc 0 t) nnvolume ∧
      |∫ s in Ioc 0 t, (S m (s, ω) - H s ω) * f (s : ℝ) ∂nnvolume| ≤
        ∫ s in Ioc 0 t, |S m (s, ω) - H s ω| * Mf ∂nnvolume := by
    have hmeas_diff : Measurable (fun s : ℝ≥0 ↦ S m (s, ω) - H s ω) :=
      (((hS_bi P m).isStronglyPredictable.sub hH_pred).mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)
    have hdiff_bdd (s : ℝ≥0) : |S m (s, ω) - H s ω| ≤ 2 * K := by
      have h1 := abs_sub_le (S m (s, ω)) 0 (H s ω)
      simp only [sub_zero, zero_sub, abs_neg] at h1; linarith [hS_bdd m (s, ω), hHb s ω]
    have hint : IntegrableOn (fun s : ℝ≥0 ↦ (S m (s, ω) - H s ω) * f (s : ℝ))
      (Ioc 0 t) nnvolume :=
      (integrableOn_nnvolume_of_continuous hf' t).bdd_mul hmeas_diff.aestronglyMeasurable
        (.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact hdiff_bdd s)
    refine ⟨hint, abs_integral_le_integral_abs.trans (setIntegral_mono_on hint.norm
      (integrableOn_nnvolume_of_measurable_bdd (hmeas_diff.norm.mul_const Mf) (fun s ↦ by
        rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (le_max_right _ _))]
        exact mul_le_mul_of_nonneg_right (hdiff_bdd s) (le_max_right _ _)) t) measurableSet_Ioc
      fun s hs ↦ ?_)⟩
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simpa only [Real.norm_eq_abs] using (hCf s ⟨zero_le, hs.2⟩).trans (le_max_left _ _)
  have hmem_P (k : ℕ) : MemLp (fun p : ℝ≥0 × Ω ↦
      simpleHolding (τ (ψ k)) (n (ψ k)) (a (ψ k)) p.1 p.2 - H p.1 p.2) 2
      ((timeMeasure t).prod P) := by rw [← htime_eq t]; exact ((hS_bi P (ψ k)).2 t).sub (hH_P.2 t)
  have hint_prod_k (k : ℕ) : Integrable (fun p : ℝ≥0 × Ω ↦ |S (ψ k) p - H p.1 p.2| * Mf)
      ((timeMeasure t).prod P) :=
    (((hmem_P k).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable
      (by norm_num)).norm.mul_const Mf
  have hInt_L1 : Tendsto (fun k ↦ ∫ ω, |∫ s in Ioc 0 t,
      (S (ψ k) (s, ω) - H s ω) * f (s : ℝ) ∂nnvolume| ∂P) atTop (𝓝 0) := by
    have hL1_prod : Tendsto (fun k ↦ ∫ p : ℝ≥0 × Ω,
        |S (ψ k) p - H p.1 p.2| * Mf ∂((timeMeasure t).prod P)) atTop (𝓝 0) := by
      have hL1_e : Tendsto (fun k ↦ eLpNorm (fun p : ℝ≥0 × Ω ↦ S (ψ k) p - H p.1 p.2) 1
          ((timeMeasure t).prod P)) atTop (𝓝 0) := by
        have hupper := ENNReal.Tendsto.mul_const
          (((herr_P t).comp hφ₁.tendsto_atTop).comp (hφ₂.comp hφ₃).tendsto_atTop)
          (Or.inr (ENNReal.rpow_ne_top_of_nonneg (y := 1 / 2) (by norm_num)
            (measure_ne_top ((timeMeasure t).prod P) univ)))
        simp only [zero_mul] at hupper
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun _
          ↦ bot_le) fun k ↦ ?_
        dsimp only [Function.comp_apply, S, ψ]
        have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := (timeMeasure t).prod P)
          (p := 1) (q := 2) (by norm_num) (hmem_P k).aestronglyMeasurable
        simp only [ENNReal.toReal_one, ENNReal.toReal_ofNat] at h1; norm_num at h1; exact h1
      have hmul :=
        ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hL1_e).mul_const Mf
      simp only [ENNReal.toReal_zero, zero_mul] at hmul
      refine hmul.congr fun k ↦ ?_; dsimp only [Function.comp_apply, S]
      have hm := (hmem_P k).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      rw [integral_mul_const, eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable,
        ← integral_norm_eq_lintegral_eNorm hm.aestronglyMeasurable]; simp [Real.norm_eq_abs]
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hL1_prod
    have hk := hint_prod_k k; rw [timeMeasure_def, ← nnvolume_def] at hk ⊢
    rw [integral_prod_symm _ hk]
    exact integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) hk.integral_prod_right
      (.of_forall fun ω ↦ (hint_sub_Ioc (ψ k) ω).2)
  have hInt_meas : TendstoInMeasure P (fun k ω ↦ ∫ s in Ioc 0 t,
      (S (ψ k) (s, ω) - H s ω) * f (s : ℝ) ∂nnvolume) atTop 0 := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
    have hupper := (ENNReal.continuous_ofReal.tendsto 0).comp hInt_L1
    simp only [ENNReal.ofReal_zero] at hupper
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun _ ↦ bot_le)
      fun k ↦ ?_
    have hk := hint_prod_k k; rw [timeMeasure_def, ← nnvolume_def] at hk
    have hint_diff : Integrable (fun ω ↦ ∫ s in Ioc 0 t,
        (S (ψ k) (s, ω) - H s ω) * f (s : ℝ) ∂nnvolume) P :=
      hk.integral_prod_right.mono'
        ((((hS_bi P (ψ k)).isStronglyPredictable.sub hH_pred).mul
          (brownianIntegrable_det_continuous (ℱ := ℱ) (P := P) hf).isStronglyPredictable).mono
          ℱ.predictable_le_prod).integral_prod_left.aestronglyMeasurable
        (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact (hint_sub_Ioc (ψ k) ω).2)
    rw [sub_zero, eLpNorm_one_eq_lintegral_eNorm hint_diff.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hint_diff]; simp [Real.norm_eq_abs]
  obtain ⟨φ₄, hφ₄, hInt_ae⟩ := hInt_meas.exists_seq_tendsto_ae
  filter_upwards [hGP_ae, hPQ hGQ_ae, hInt_ae] with ω hGP hGQ hInt
  have h1 := ((hGQ.comp hφ₄.tendsto_atTop).sub (hGP.comp (hφ₃.comp hφ₄).tendsto_atTop)).congr
    fun k ↦ simpleGains_sub_of_drift_eq hf htT hB'_eq _ _ (hτ0 _) (hτ_mono _) _ ω
  have h2 : Tendsto (fun k ↦ ∫ s in Ioc 0 t, S (ψ (φ₄ k)) (s, ω) * f (s : ℝ) ∂nnvolume)
      atTop (𝓝 (∫ s in Ioc 0 t, H s ω * f (s : ℝ) ∂nnvolume)) := by
    have hadd := hInt.add_const (∫ s in Ioc 0 t, H s ω * f (s : ℝ) ∂nnvolume)
    simp only [Pi.zero_apply, zero_add] at hadd; refine hadd.congr fun k ↦ ?_
    have hsub : (∫ s in Ioc 0 t, S (ψ (φ₄ k)) (s, ω) * f (s : ℝ) ∂nnvolume) -
        (∫ s in Ioc 0 t, H s ω * f (s : ℝ) ∂nnvolume) =
        ∫ s in Ioc 0 t, (S (ψ (φ₄ k)) (s, ω) - H s ω) * f (s : ℝ) ∂nnvolume := by
      dsimp only [S]
      refine (integral_sub ?_ ?_).symm.trans
        (setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by ring)
      · exact (integrableOn_nnvolume_of_continuous hf' t).bdd_mul
          ((((hS_bi P (ψ
            (φ₄ k))).isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
            (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
          (.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact hS_bdd (ψ (φ₄ k)) (s, ω))
      · exact (integrableOn_nnvolume_of_continuous hf' t).bdd_mul
          (((hH_pred.mono ℱ.predictable_le_prod).measurable.comp
            (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
          (.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact hHb s ω)
    linarith
  linarith [tendsto_nhds_unique h1 h2]

/-- Girsanov drift identity for `localItoIntegral` of strongly predictable `P`-a.s. continuous
integrands `H` uniformly over `t ≤ T`. -/
theorem localItoIntegral_girsanovDrift_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B B' : ℝ≥0 → Ω → ℝ} {P Q : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcB : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    (hB' : IsFilteredPreBrownianReal ℱ B' Q) (hcB' : ∀ᵐ ω ∂Q, Continuous (fun t ↦ B' t ω))
    (hQP : Q ≪ P) (hPQ : P ≪ Q) {f : ℝ → ℝ} (hf : Continuous f) {T : ℝ≥0}
    (hB'_eq : ∀ u ω, B' u ω = B u ω + ∫ s in Ioc 0 (min u T), f (s : ℝ) ∂nnvolume)
    {H : ℝ≥0 → Ω → ℝ} (hH_pred : IsStronglyPredictable ℱ H)
    (hHc : ∀ᵐ ω ∂P, Continuous (fun t ↦ H t ω)) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, hB'.localItoIntegral H t ω =
      hB.localItoIntegral H t ω + ∫ s in Ioc 0 t, H s ω * f (s : ℝ) ∂nnvolume := by
  have hP_prob : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hQ_prob : IsProbabilityMeasure Q := (hB'.hasLaw_eval 0).isProbabilityMeasure
  have hH_P := locallyBrownianIntegrable_of_stronglyPredictable_ae_continuous (P := P) hH_pred hHc
  have hH_Q :=
    locallyBrownianIntegrable_of_stronglyPredictable_ae_continuous (P := Q) hH_pred (hQP hHc)
  let HR (R : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ := max (-(R : ℝ)) (min (R : ℝ) (H s ω))
  have hHR_pred (R : ℕ) : IsStronglyPredictable ℱ (HR R) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact stronglyMeasurable_const.sup (stronglyMeasurable_const.inf hH_pred)
  have hHR_bdd (R : ℕ) (s : ℝ≥0) (ω : Ω) : |HR R s ω| ≤ (R : ℝ) := by
    dsimp only [HR]; rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) R]) (min_le_left _ _)⟩
  have hHR_bi_P (R : ℕ) :=
    brownianIntegrable_of_isStronglyPredictable_bdd (P := P) (hHR_pred R) R (hHR_bdd R)
  have hHR_bi_Q (R : ℕ) :=
    brownianIntegrable_of_isStronglyPredictable_bdd (P := Q) (hHR_pred R) R (hHR_bdd R)
  obtain ⟨S₀, hS₀_count, hS₀_dense⟩ := TopologicalSpace.exists_countable_dense (Iic T)
  let S : Set ℝ≥0 := Subtype.val '' S₀; have hS_sub : S ⊆ Iic T := Subtype.coe_image_subset _ _
  have hS_count : S.Countable := hS₀_count.image _
  have h_all_S : ∀ᵐ ω ∂P, ∀ R : ℕ, ∀ t ∈ S, hB'.itoIntegral (HR R) t ω =
      hB.itoIntegral (HR R) t ω + ∫ s in Ioc 0 t, HR R s ω * f (s : ℝ) ∂nnvolume := by
    rw [ae_all_iff]; intro R; rw [ae_ball_iff hS_count]; intro t ht
    exact itoIntegral_girsanovDrift_eq_of_bdd hB hcB hB' hcB' hQP hPQ hf hB'_eq
      (hHR_pred R) (Nat.cast_nonneg R) (hHR_bdd R) (hS_sub ht)
  filter_upwards [h_all_S, hB.ae_continuous_localItoIntegral hcB hH_P,
    hPQ (hB'.ae_continuous_localItoIntegral hcB' hH_Q),
    ae_all_iff.mpr fun R ↦ hB.ae_continuous_itoIntegral hcB (hHR_bi_P R),
    hPQ (ae_all_iff.mpr fun R ↦ hB'.ae_continuous_itoIntegral hcB' (hHR_bi_Q R)),
    ae_all_iff.mpr fun R ↦ (ae_ball_iff hS_count).mpr fun t _ ↦
      hB.localItoIntegral_eq_itoIntegral_on_event_ae hcB hH_P (hHR_bi_P R) t,
    hPQ (ae_all_iff.mpr fun R ↦ (ae_ball_iff hS_count).mpr fun t _ ↦
      hB'.localItoIntegral_eq_itoIntegral_on_event_ae hcB' hH_Q (hHR_bi_Q R) t), hHc]
    with ω hSω hcHP hcHQ _ _ hevP hevQ hcHω
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    hcHω.continuousOn
  obtain ⟨R, hR⟩ := exists_nat_ge (max C 0)
  have hagree (s : ℝ≥0) (hs : s ≤ T) : HR R s ω = H s ω := by
    have hsb : |H s ω| ≤ (R : ℝ) := (hC s ⟨zero_le, hs⟩).trans ((le_max_left _ _).trans hR)
    rw [abs_le] at hsb; dsimp only [HR]; rw [min_eq_right hsb.2, max_eq_right hsb.1]
  have h_on_S : ∀ t ∈ S, hB'.localItoIntegral H t ω =
      hB.localItoIntegral H t ω + ∫ s in Ioc 0 t, H s ω * f (s : ℝ) ∂nnvolume := by
    intro t ht; have htT : t ≤ T := hS_sub ht
    have hsub (s : ℝ≥0) (hs : s ∈ Ioc 0 t) : H s ω = HR R s ω := (hagree s (hs.2.trans htT)).symm
    have h3 : ∫ s in Ioc 0 t, HR R s ω * f (s : ℝ) ∂nnvolume =
        ∫ s in Ioc 0 t, H s ω * f (s : ℝ) ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [← hsub s hs]
    rw [hevQ R t ht hsub, hevP R t ht hsub, ← h3]; exact hSω R t ht
  have hclosed : IsClosed {u : ℝ≥0 | hB'.localItoIntegral H u ω =
      hB.localItoIntegral H u ω + ∫ s in Ioc 0 u, H s ω * f (s : ℝ) ∂nnvolume} :=
    isClosed_eq hcHQ
      (hcHP.add (continuous_integral_Ioc_nnvolume (hcHω.mul (hf.comp NNReal.continuous_coe))))
  intro t htT; exact (hclosed.closure_subset_iff.mpr h_on_S)
    (image_closure_subset_closure_image continuous_subtype_val ⟨⟨t, htT⟩, hS₀_dense ⟨t, htT⟩,
      rfl⟩)

/-! ### 3. Bayes Martingale Criterion and Itô Product Rule -/

/-- Bayes rule for martingales under Girsanov measure change: if `t ↦ Z (min t T) * M t` is a
`P`-martingale and `Z` is a nonnegative `P`-martingale stopped at `T`, then `M` is a
`girsanovMeasure P Z T`-martingale. -/
theorem martingale_Q_of_martingale_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hQ_prob : IsProbabilityMeasure (girsanovMeasure P Z T))
    (hZ_mart : Martingale (fun t ↦ Z (min t T)) ℱ P)
    (hZ_nn : 0 ≤ᵐ[P] Z T) (hZ_int : Integrable (Z T) P)
    {M : ℝ≥0 → Ω → ℝ} (hM_adp : StronglyAdapted ℱ M)
    (hM_int_Q : ∀ t : ℝ≥0, Integrable (M t) (girsanovMeasure P Z T))
    (hZM_mart : Martingale (fun t ω ↦ Z (min t T) ω * M t ω) ℱ P) :
    Martingale M ℱ (girsanovMeasure P Z T) := by
  refine ⟨hM_adp, fun s t hst ↦ (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hM_int_Q t)
    (fun _ _ _ ↦ (hM_int_Q s).integrableOn) (fun A hA _ ↦ ?_)
    (hM_adp s).aestronglyMeasurable).symm⟩
  have hbayes (u : ℝ≥0) {E : Set Ω} (hE : MeasurableSet[ℱ u] E) :
      ∫ ω in E, M u ω ∂girsanovMeasure P Z T = ∫ ω in E, Z (min u T) ω * M u ω ∂P := by
    rw [setIntegral_girsanovMeasure_eq hZ_int.aestronglyMeasurable.aemeasurable hZ_nn
      (ℱ.le u E hE)]
    have hcond_Z : P[Z T | ℱ u] =ᵐ[P] Z (min u T) := by
      simpa only [min_eq_right (le_max_right u T)] using hZ_mart.condExp_ae_eq (le_max_left u T)
    have hint_P : Integrable (fun ω ↦ M u ω * Z T ω) P :=
      ((integrable_withDensity_ofReal_iff hZ_nn hZ_int).mp
        (by rw [← girsanovMeasure_def]; exact hM_int_Q u)).congr
        (.of_forall fun ω ↦ by simp [mul_comm])
    have hpull := condExp_mul_of_stronglyMeasurable_left (m := ℱ u) (hM_adp u) hint_P hZ_int
    rw [show (∫ ω in E, Z T ω • M u ω ∂P) = ∫ ω in E, M u ω * Z T ω ∂P from
        setIntegral_congr_fun (ℱ.le u E hE) fun _ _ ↦ by simp [smul_eq_mul, mul_comm],
      ← setIntegral_condExp (ℱ.le u) hint_P hE]
    refine setIntegral_congr_ae (ℱ.le u E hE) ?_; filter_upwards [hpull, hcond_Z] with ω hp hcZ _
    dsimp only [Pi.mul_apply] at hp ⊢
    rw [show P[fun ω ↦ M u ω * Z T ω | ℱ u] ω = P[M u * Z T | ℱ u] ω from rfl, hp, hcZ, mul_comm]
  rw [hbayes s hA, hbayes t (ℱ.mono hst A hA)]; exact hZM_mart.setIntegral_eq hst hA

private theorem deriv_sq (x : ℝ) : deriv (fun y : ℝ ↦ y ^ 2) x = 2 * x := by
  simp [pow_one, mul_comm]

private theorem deriv2_sq (x : ℝ) : deriv (deriv (fun y : ℝ ↦ y ^ 2)) x = 2 := by
  rw [show deriv (fun y : ℝ ↦ y ^ 2) = fun y : ℝ ↦ 2 * y from funext deriv_sq]; simp

/-- Constant scalar multiple of an Itô process. -/
theorem isItoProcess_const_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {X μ σ : ℝ≥0 → Ω → ℝ} (c : ℝ) (hX : IsItoProcess ℱ W P X μ σ) :
    IsItoProcess ℱ W P (fun t ω ↦ c * X t ω) (fun t ω ↦ c * μ t ω) (fun t ω ↦ c * σ t ω) := by
  have hd1 : deriv (fun x : ℝ ↦ c * x) = fun _ ↦ c := by
    ext x; rw [((hasDerivAt_id' x).const_mul c).deriv, mul_one]
  have hd2 : deriv (deriv (fun x : ℝ ↦ c * x)) = fun _ ↦ (0 : ℝ) := by
    rw [hd1]; ext x; exact deriv_const x c
  have hcomp := hX.comp_contDiff ((contDiff_const (c := c)).mul contDiff_id)
  simp only [id_eq] at hcomp; rw [show (fun t ω ↦ deriv (fun x : ℝ ↦ c * x) (X t ω) * μ t ω +
      (1 / 2) * deriv (deriv (fun x : ℝ ↦ c * x)) (X t ω) * σ t ω ^ 2) = fun t ω ↦ c * μ t ω by
    ext t ω; rw [hd2, hd1]; ring,
    show (fun t ω ↦ deriv (fun x : ℝ ↦ c * x) (X t ω) * σ t ω) = fun t ω ↦ c * σ t ω by
    ext t ω; rw [hd1]] at hcomp; exact hcomp

/-- Itô product rule for two one-dimensional Itô processes driven by the same Brownian motion `W`:
$d(U_t V_t) = (U_t \mu^V_t + V_t \mu^U_t + \sigma^U_t \sigma^V_t)\,dt +
(U_t \sigma^V_t + V_t \sigma^U_t)\,dW_t$. -/
theorem isItoProcess_mul_of_isItoProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {U μU σU V μV σV : ℝ≥0 → Ω → ℝ}
    (hU : IsItoProcess ℱ W P U μU σU) (hV : IsItoProcess ℱ W P V μV σV) :
    IsItoProcess ℱ W P (fun t ω ↦ U t ω * V t ω)
      (fun t ω ↦ U t ω * μV t ω + V t ω * μU t ω + σU t ω * σV t ω)
      (fun t ω ↦ U t ω * σV t ω + V t ω * σU t ω) := by
  have hsq_cd : ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2) := by
    simpa only [id_eq] using (contDiff_id (𝕜 := ℝ) (E := ℝ)).pow 2
  have hhalf := isItoProcess_const_mul (1 / 2 : ℝ) (((hU.add hV).comp_contDiff hsq_cd).add
    ((isItoProcess_const_mul (-1 : ℝ) (hU.comp_contDiff hsq_cd)).add
      (isItoProcess_const_mul (-1 : ℝ) (hV.comp_contDiff hsq_cd))))
  dsimp only [Pi.add_apply] at hhalf; rw [show (fun t ω ↦ (1 / 2 : ℝ) * (((U t ω + V t ω) ^ 2) +
        ((-1 : ℝ) * (U t ω) ^ 2 + (-1 : ℝ) * (V t ω) ^ 2))) = fun t ω ↦ U t ω * V t ω by
      ext t ω; ring,
    show (fun t ω ↦ (1 / 2 : ℝ) *
        ((deriv (fun x : ℝ ↦ x ^ 2) (U t ω + V t ω) * (μU t ω + μV t ω) +
          (1 / 2) * deriv (deriv (fun x : ℝ ↦ x ^ 2)) (U t ω + V t ω) * (σU t ω + σV t ω) ^ 2) +
        ((-1 : ℝ) * (deriv (fun x : ℝ ↦ x ^ 2) (U t ω) * μU t ω +
            (1 / 2) * deriv (deriv (fun x : ℝ ↦ x ^ 2)) (U t ω) * σU t ω ^ 2) +
          (-1 : ℝ) * (deriv (fun x : ℝ ↦ x ^ 2) (V t ω) * μV t ω +
            (1 / 2) * deriv (deriv (fun x : ℝ ↦ x ^ 2)) (V t ω) * σV t ω ^ 2)))) =
        fun t ω ↦ U t ω * μV t ω + V t ω * μU t ω + σU t ω * σV t ω by
      ext t ω; simp only [deriv2_sq, deriv_sq]; ring,
    show (fun t ω ↦ (1 / 2 : ℝ) *
        ((deriv (fun x : ℝ ↦ x ^ 2) (U t ω + V t ω) * (σU t ω + σV t ω)) +
        ((-1 : ℝ) * (deriv (fun x : ℝ ↦ x ^ 2) (U t ω) * σU t ω) +
          (-1 : ℝ) * (deriv (fun x : ℝ ↦ x ^ 2) (V t ω) * σV t ω)))) =
        fun t ω ↦ U t ω * σV t ω + V t ω * σU t ω by
      ext t ω; simp only [deriv_sq]; ring] at hhalf; exact hhalf

/-! ### 4. Moment Bounds and Correlation Invariance under Girsanov Change -/

/-- Fourth-power integrability from `MemLp X (ENNReal.ofReal 4) P`. -/
theorem integrable_pow_four_of_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℝ} (hX : MemLp X (ENNReal.ofReal 4) P) :
    Integrable (fun ω ↦ X ω ^ 4) P :=
  (hX.integrable_norm_rpow (by norm_num) (by norm_num)).congr (.of_forall fun ω ↦ by
    dsimp only; rw [Real.norm_eq_abs, ENNReal.toReal_ofReal (by norm_num),
      show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
    calc |X ω| ^ 4 = (|X ω| ^ 2) ^ 2 := by ring
      _ = (X ω ^ 2) ^ 2 := by rw [sq_abs]
      _ = X ω ^ 4 := by ring)

/-- Product-of-squares integrability `∫ X^2 Y^2 < ∞` when `X, Y ∈ L⁴(P)`. -/
theorem integrable_sq_mul_sq_of_memLp_four {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X Y : Ω → ℝ}
    (hXm : AEStronglyMeasurable X P) (hYm : AEStronglyMeasurable Y P)
    (hX : MemLp X (ENNReal.ofReal 4) P) (hY : MemLp Y (ENNReal.ofReal 4) P) :
    Integrable (fun ω ↦ X ω ^ 2 * Y ω ^ 2) P :=
  ((memLp_two_iff_integrable_sq (hXm.pow 2)).mpr
    ((integrable_pow_four_of_memLp hX).congr (.of_forall fun _ ↦ by simp [Pi.pow_apply]; ring))
  ).integrable_mul ((memLp_two_iff_integrable_sq (hYm.pow 2)).mpr
    ((integrable_pow_four_of_memLp hY).congr (.of_forall fun _ ↦ by simp [Pi.pow_apply]; ring)))

/-- Degenerate correlation `c^2 = 1`: if `B, W` are Brownian motions with `B * W - c * t` a
martingale and `c^2 = 1`, then `W` is `P`-indistinguishable from `c * B`. -/
theorem ae_eq_smul_of_martingale_mul_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcB : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω)) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {c : ℝ} (hc2 : c ^ 2 = 1) (hmart : Martingale (fun t ω ↦ B t ω * W t ω - c * (t : ℝ)) ℱ P) :
    W ≡ᵐ[P] fun t ω ↦ c * B t ω := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  refine indist_of_ae_continuous_forall_ae_eq hcW (hcB.mono fun _ h ↦ continuous_const.mul h)
    fun t ↦ ?_
  have hset := hmart.setIntegral_eq (zero_le (a := t)) MeasurableSet.univ
  have h0 : (fun ω ↦ B 0 ω * W 0 ω - c * ((0 : ℝ≥0) : ℝ)) =ᵐ[P] 0 := by
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0; simp [hB0]
  simp only [Measure.restrict_univ, integral_congr_ae h0, Pi.zero_apply, integral_zero] at hset
  have hB2 := (hB.memLp_eval (p := 2) t (by simp)).integrable_sq
  have hW2 := (hW.memLp_eval (p := 2) t (by simp)).integrable_sq
  have hBW_int : Integrable (fun ω ↦ B t ω * W t ω) P :=
    (hB.memLp_eval (p := 2) t (by simp)).integrable_mul (hW.memLp_eval (p := 2) t (by simp))
  have hBvar : ∫ ω, B t ω ^ 2 ∂P = (t : ℝ) := by
    have hv := (hB.hasLaw_eval t).variance_eq
    rw [variance_eq_sub (hB.memLp_eval (p := 2) t (by simp)), hB.integral_eval,
      variance_id_gaussianReal] at hv; simpa using hv
  have hWvar : ∫ ω, W t ω ^ 2 ∂P = (t : ℝ) := by
    have hv := (hW.hasLaw_eval t).variance_eq
    rw [variance_eq_sub (hW.memLp_eval (p := 2) t (by simp)), hW.integral_eval,
      variance_id_gaussianReal] at hv; simpa using hv
  have hBWm : ∫ ω, B t ω * W t ω ∂P = c * (t : ℝ) := by
    rw [integral_sub hBW_int (integrable_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul] at hset; linarith
  have hdiff_int : Integrable (fun ω ↦ (W t ω - c * B t ω) ^ 2) P :=
    ((hW2.sub ((hBW_int.const_mul c).const_mul 2)).add (hB2.const_mul (c ^ 2))).congr
      (.of_forall fun ω ↦ by dsimp only [Pi.add_apply, Pi.sub_apply]; ring)
  have hdiff_zero : ∫ ω, (W t ω - c * B t ω) ^ 2 ∂P = 0 := by
    have h1 : Integrable (fun ω ↦ W t ω ^ 2 - 2 * c * (B t ω * W t ω)) P :=
      (hW2.sub (hBW_int.const_mul (2 * c))).congr (.of_forall fun ω
        ↦ by dsimp only [Pi.sub_apply])
    rw [show (fun ω ↦ (W t ω - c * B t ω) ^ 2) =
        fun ω ↦ (W t ω ^ 2 - 2 * c * (B t ω * W t ω)) + c ^ 2 * B t ω ^ 2 by ext ω; ring,
      integral_add h1 (hB2.const_mul (c ^ 2)), integral_sub hW2 (hBW_int.const_mul (2 * c))]
    simp only [integral_const_mul, hWvar, hBWm, hBvar]; ring_nf; rw [hc2]; ring
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
    hdiff_int).mp hdiff_zero] with ω hω
  dsimp only [Pi.zero_apply] at hω; linarith [sq_eq_zero_iff.mp hω]

private theorem brownianIntegrable_of_sq_integral_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {H : ℝ≥0 → Ω → ℝ}
    (hH : IsStronglyPredictable ℱ H) {C : ℝ≥0 → ℝ}
    (hint : ∀ s : ℝ≥0, Integrable (fun ω ↦ (H s ω) ^ 2) P)
    (hbdd : ∀ R : ℝ≥0, ∀ s ≤ R, ∫ ω, (H s ω) ^ 2 ∂P ≤ C R) :
    BrownianIntegrable ℱ P H := by
  refine ⟨hH, fun R ↦ ?_⟩
  have haesm : AEStronglyMeasurable (Function.uncurry H) ((timeMeasure R).prod P) :=
    (hH.mono ℱ.predictable_le_prod).aestronglyMeasurable
  rw [timeMeasure_def, ← nnvolume_def] at haesm
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  refine (memLp_two_iff_integrable_sq haesm).mpr
    ((integrable_prod_iff (haesm.pow 2)).mpr ⟨.of_forall hint, ?_⟩)
  refine (integrableOn_const (C := C R) (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)).mono'
    ((hH.mono ℱ.predictable_le_prod).pow 2).norm.integral_prod_right.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
  simp only [Pi.pow_apply, Function.uncurry_apply_pair, Real.norm_eq_abs, abs_sq]
  rw [abs_of_nonneg (integral_nonneg fun ω ↦ sq_nonneg (H s ω))]; exact hbdd R s hs.2

/-- **Orthogonal Girsanov invariance for bounded predictable drifts**: if `(B, Bt)` is a filtered
`0`-correlated Brownian pair under `P` and `H` is strongly predictable and uniformly bounded by
`K`, then under `Q = girsanovMeasure P (hB.stochasticExp H) T`, the pair
`(girsanovDrift B H T, Bt)` remains a filtered `0`-correlated Brownian pair. -/
theorem isFilteredCorrelatedBrownian_girsanovDrift_zero_of_bdd {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B Bt : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hBBt : IsFilteredCorrelatedBrownian ℱ 0 B Bt P)
    (hB_pred : IsStronglyPredictable ℱ B)
    (hBt_pred : IsStronglyPredictable ℱ Bt)
    {H : ℝ≥0 → Ω → ℝ} (hH_pred : IsStronglyPredictable ℱ H)
    (T : ℝ≥0) {K : ℝ} (hK0 : 0 ≤ K) (hHb : ∀ s ω, |H s ω| ≤ K) :
    let Q := girsanovMeasure P (hBBt.isFilteredPreBrownianReal_fst.stochasticExp H) T
    IsFilteredCorrelatedBrownian ℱ 0 (girsanovDrift B H T) Bt Q := by
  intro Q; have hP_prob : IsProbabilityMeasure P := hBBt.isProbabilityMeasure
  have hB := hBBt.isFilteredPreBrownianReal_fst; have hBt := hBBt.isFilteredPreBrownianReal_snd
  have hcB := hBBt.ae_continuous_fst; have hcBt := hBBt.ae_continuous_snd
  have hH_bi : BrownianIntegrable ℱ P H :=
    brownianIntegrable_of_isStronglyPredictable_bdd hH_pred K hHb
  have hH_loc : LocallyBrownianIntegrable ℱ P H := hH_bi.locallyBrownianIntegrable
  have hbdd : ∀ s ∈ Ioc 0 T, ∀ ω, |H s ω| ≤ K := fun s _ ω ↦ hHb s ω
  have hZ_bdd (s : ℝ≥0) (hs : s ≤ T) := hB.martingale_stochasticExp_of_bdd_on_Ioc hcB hH_loc s
    (fun r _ ω ↦ hHb r ω)
  obtain ⟨hQ_prob, hQP, _, hBo, hBo_bm⟩ :=
    hB.isFilteredPreBrownianReal_girsanovDrift_of_bdd_on_Ioc hcB hH_loc hbdd
  obtain ⟨hLp_Z, _, hZ_mart, _⟩ := hZ_bdd T le_rfl; let Z := hB.stochasticExp H
  have hZT_nn : 0 ≤ᵐ[P] Z T := .of_forall fun ω ↦ (hB.stochasticExp_pos H T ω).le
  have hZT_Lp1 : MemLp (Z T) 1 P := by
    dsimp only [Z]; simpa only [ENNReal.ofReal_one] using (hLp_Z 1 le_rfl).1
  have hZT_Lp2 : MemLp (Z T) 2 P := by dsimp only [Z]; simpa using (hLp_Z 2 one_le_two).1
  have hZT_int : Integrable (Z T) P := hZT_Lp1.integrable le_rfl
  let H₁ : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ≤ T then Z s ω * H s ω else 0
  have hH₁_pred : IsStronglyPredictable ℱ H₁ := by
    have hm : IsStronglyPredictable ℱ (fun s ω ↦ Z s ω * H s ω) :=
      (hB.isStronglyPredictable_stochasticExp hH_pred).mul hH_pred
    simpa only [H₁, Function.const_apply, WithTop.coe_le_coe] using
      IsStronglyPredictable.ite_le hm (isStoppingTime_const ℱ T)
  have hZ_L2_le (s : ℝ≥0) (hs : s ≤ T) :
      MemLp (Z s) 2 P ∧ ∫ ω, (Z s ω) ^ 2 ∂P ≤ Real.exp (K ^ 2 * (T : ℝ)) := by
    have hm := hZ_bdd s hs; dsimp only [Z]; exact ⟨by simpa using (hm.1 2 one_le_two).1,
      hm.2.1.trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs) (sq_nonneg K)))⟩
  have hH1_sq_le (s : ℝ≥0) (ω : Ω) : (H₁ s ω) ^ 2 ≤ K ^ 2 * (Z (min s T) ω) ^ 2 := by
    by_cases hs : s ≤ T
    · simp only [H₁, hs, ↓reduceIte, min_eq_left hs, mul_pow, mul_comm ((Z s ω) ^ 2)]
      exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by
        rw [abs_of_nonneg hK0]; exact hHb s ω)) (sq_nonneg _)
    · simp only [H₁, hs, ↓reduceIte, ne_eq, two_ne_zero, not_false_eq_true, zero_pow]; positivity
  have hH₁_bi : BrownianIntegrable ℱ P H₁ := by
    have hZ2_min (s : ℝ≥0) := hZ_L2_le (min s T) (min_le_right s T)
    have hint_s (s : ℝ≥0) : Integrable (fun ω ↦ (H₁ s ω) ^ 2) P :=
      ((hZ2_min s).1.integrable_sq.const_mul (K ^ 2)).mono'
        (((hH₁_pred.stronglyAdapted s).mono (ℱ.le s)).aestronglyMeasurable.pow 2)
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hH1_sq_le s ω)
    refine brownianIntegrable_of_sq_integral_le
      (C := fun _ ↦ K ^ 2 * Real.exp (K ^ 2 * (T : ℝ))) hH₁_pred hint_s fun _ s _ ↦ ?_
    calc ∫ ω, (H₁ s ω) ^ 2 ∂P
        ≤ K ^ 2 * ∫ ω, (Z (min s T) ω) ^ 2 ∂P := by
          rw [← integral_const_mul]; exact integral_mono (hint_s s)
            ((hZ2_min s).1.integrable_sq.const_mul (K ^ 2)) (hH1_sq_le s)
      _ ≤ K ^ 2 * Real.exp (K ^ 2 * (T : ℝ)) :=
          mul_le_mul_of_nonneg_left (hZ2_min s).2 (sq_nonneg K)
  have hZ_sde : (fun t ω ↦ Z (min t T) ω) ≡ᵐ[P] fun t ω ↦ 1 + hB.itoIntegral H₁ t ω := by
    filter_upwards [hB.stochasticExp_eq_one_add_localItoIntegral_indist hcB hH_loc,
      hB.stoppedProcess_localItoIntegral_indist hcB
        (hB.locallyBrownianIntegrable_stochasticExp_mul hcB hH_loc) (isStoppingTime_const ℱ T),
      hB.localItoIntegral_eq_itoIntegral_indist hcB hH₁_bi] with ω h1 h2 h3 t
    have h2t := h2 t; rw [stoppedProcess_const_apply] at h2t
    simp only [WithTop.coe_le_coe] at h2t
    dsimp only [Z] at h1 h2t h3 ⊢; rw [h1 (min t T), h2t]; congr 1; exact h3 t
  have h1_bi : BrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  have hBt_ito : Bt ≡ᵐ[P] hBt.itoIntegral (1 : ℝ≥0 → Ω → ℝ) := by
    filter_upwards [hBt.eval_zero_ae_eq_zero, hBt.localItoIntegral_one_indist hcBt,
      hBt.localItoIntegral_eq_itoIntegral_indist hcBt h1_bi] with ω h0 h1 h2 t
    have h1t := h1 t; have h2t := h2 t; linarith
  have hB_L2 (t : ℝ≥0) := hB.memLp_eval (p := 2) t (by simp)
  have hBt_L2 (t : ℝ≥0) := hBt.memLp_eval (p := 2) t (by simp)
  have hBt_int_Q (t : ℝ≥0) : Integrable (Bt t) Q := by
    rw [show Q = P.withDensity fun ω ↦ ENNReal.ofReal (Z T ω) from girsanovMeasure_def P Z T,
      integrable_withDensity_ofReal_iff hZT_nn hZT_int]; exact hZT_Lp2.integrable_mul (hBt_L2 t)
  have hBt_mart_Q : Martingale Bt ℱ Q := by
    refine martingale_Q_of_martingale_mul hQ_prob hZ_mart hZT_nn hZT_int
      (fun t ↦ (hBt.adapted t).stronglyMeasurable) hBt_int_Q ?_
    refine (hBt.martingale.add (hBBt.martingale_itoIntegral_mul_of_zero hH₁_bi h1_bi)).congr
      (fun t ↦ ((hZ_mart.stronglyAdapted t).mul (hBt.adapted t).stronglyMeasurable)) fun t ↦ ?_
    filter_upwards [hZ_sde, hBt_ito] with ω hZω hBtω
    simp only [Pi.add_apply]; dsimp only [Z] at hZω ⊢; rw [hZω t, hBtω t]; ring
  have h2Bt_bi : BrownianIntegrable ℱ P (fun s ω ↦ 2 * Bt s ω) := by
    refine brownianIntegrable_of_sq_integral_le (C := fun R ↦ 4 * (R : ℝ)) (hBt_pred.const_mul 2)
      (fun s ↦ ((hBt_L2 s).integrable_sq.const_mul 4).congr (.of_forall fun _ ↦ by ring))
      fun _ s hs ↦ ?_
    have hvar := (hBt.hasLaw_eval s).variance_eq
    rw [variance_eq_sub (hBt_L2 s), hBt.integral_eval, variance_id_gaussianReal] at hvar
    simp only [Pi.pow_apply, ne_eq, two_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hvar
    rw [show ∫ ω, (2 * Bt s ω) ^ 2 ∂P = 4 * ∫ ω, (Bt s ω) ^ 2 ∂P by
      rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ by ring), hvar]
    exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs) (by norm_num)
  have hBt_sq_ito : (fun t ω ↦ Bt t ω ^ 2 - (t : ℝ)) ≡ᵐ[P]
      hBt.itoIntegral (fun s ω ↦ 2 * Bt s ω) := by
    have hcomp := (IsItoProcess.of_brownian hBt hcBt hBt_pred).comp_contDiff
      (by simpa only [id_eq] using (contDiff_id (𝕜 := ℝ) (E := ℝ)).pow 2)
    filter_upwards [hBt.eval_zero_ae_eq_zero, hcomp.eq_indist,
      hBt.localItoIntegral_eq_itoIntegral_indist hcBt h2Bt_bi] with ω h0 h1 h2 t
    have h1t := h1 t; have h2t := h2 t
    simp only [deriv2_sq, deriv_sq, h0, zero_pow two_ne_zero, zero_add, Pi.zero_apply,
      Pi.one_apply, mul_zero, one_pow, mul_one, Measure.real_def, nnvolume_Ioc, tsub_zero,
      ENNReal.coe_toReal, setIntegral_const, smul_eq_mul] at h1t; linarith
  have hBt4 (t : ℝ≥0) : MemLp (Bt t) (ENNReal.ofReal 4) P := by
    rw [show ENNReal.ofReal 4 = 4 by norm_num]; exact (hBt.hasLaw_eval t).memLp
      (memLp_id_gaussianReal 4)
  have hB4 (t : ℝ≥0) : MemLp (B t) (ENNReal.ofReal 4) P := by
    rw [show ENNReal.ofReal 4 = 4 by norm_num]; exact (hB.hasLaw_eval t).memLp
      (memLp_id_gaussianReal 4)
  have hBt2_L2 (t : ℝ≥0) : MemLp (fun ω ↦ Bt t ω ^ 2) 2 P :=
    (memLp_two_iff_integrable_sq
      (((hBt.adapted t).mono (ℱ.le t) le_rfl).stronglyMeasurable.aestronglyMeasurable.pow 2)).mpr
      ((integrable_pow_four_of_memLp (hBt4 t)).congr
        (.of_forall fun _ ↦ by simp [Pi.pow_apply]; ring))
  have hBt_sq_int_Q (t : ℝ≥0) : Integrable (fun ω ↦ Bt t ω ^ 2 - (t : ℝ)) Q := by
    rw [show Q = P.withDensity fun ω ↦ ENNReal.ofReal (Z T ω) from girsanovMeasure_def P Z T,
      integrable_withDensity_ofReal_iff hZT_nn hZT_int]
    exact ((hZT_Lp2.integrable_mul (hBt2_L2 t)).sub (hZT_int.const_mul (t : ℝ))).congr
      (.of_forall fun ω ↦ by dsimp only [Pi.sub_apply, Pi.mul_apply]; ring)
  have hBt_sq_mart_Q : Martingale (fun t ω ↦ Bt t ω ^ 2 - (t : ℝ)) ℱ Q := by
    refine martingale_Q_of_martingale_mul hQ_prob hZ_mart hZT_nn hZT_int
      (fun t ↦ (((hBt.adapted t).pow_const 2).sub measurable_const).stronglyMeasurable)
      hBt_sq_int_Q ?_
    refine (hBt.martingale_sq_sub.add
      (hBBt.martingale_itoIntegral_mul_of_zero hH₁_bi h2Bt_bi)).congr
      (fun t ↦ ((hZ_mart.stronglyAdapted t).mul
        (((hBt.adapted t).pow_const 2).sub measurable_const).stronglyMeasurable)) fun t ↦ ?_
    filter_upwards [hZ_sde, hBt_sq_ito] with ω hZω hBtω
    simp only [Pi.add_apply]; dsimp only [Z] at hZω ⊢; rw [hZω t, hBtω t]; ring
  have hBt_Q : IsFilteredPreBrownianReal ℱ Bt Q :=
    (isFilteredPreBrownianReal_iff_martingale_and_sq_sub hBt.adapted (hQP hcBt)
      (hQP hBt.eval_zero_ae_eq_zero)).mpr ⟨hBt_mart_Q, fun t ↦ (memLp_two_iff_integrable_sq
        ((hBt.adapted t).mono (ℱ.le t) le_rfl).stronglyMeasurable.aestronglyMeasurable).mpr
        (by rw [girsanovMeasure_def, integrable_withDensity_ofReal_iff hZT_nn hZT_int]
            exact hZT_Lp2.integrable_mul (hBt2_L2 t)), hBt_sq_mart_Q⟩
  let Bo := girsanovDrift B H T
  have hZ_proc : IsItoProcess ℱ B P (fun t ω ↦ Z (min t T) ω) 0 H₁ := by
    have hZ_orig : IsItoProcess ℱ B P Z 0 (fun s ω ↦ Z s ω * H s ω) := by
      refine ⟨hB, hcB, hB.isStronglyPredictable_stochasticExp hH_pred,
        hB.ae_continuous_stochasticExp hcB hH_loc, stronglyMeasurable_const,
        .of_forall fun _ _ ↦ integrableOn_zero,
        hB.locallyBrownianIntegrable_stochasticExp_mul hcB hH_loc, ?_⟩
      filter_upwards [hB.stochasticExp_eq_one_add_localItoIntegral_indist hcB hH_loc,
        hB.stochasticExp_zero_time_ae_eq hcB hH_loc] with ω hω h0 t
      dsimp only [Z] at hω h0 ⊢; rw [h0]; simp only [Pi.zero_apply, integral_zero, add_zero]
      exact hω t
    have hstop := hZ_orig.stoppedProcess (isStoppingTime_const ℱ T)
    rw [show MeasureTheory.stoppedProcess Z (fun _ ↦ (T : WithTop ℝ≥0)) = fun t ω ↦ Z
      (min t T) ω by
          ext t ω; exact stoppedProcess_const_apply Z T t ω,
        show (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) then
          (0 : ℝ≥0 → Ω → ℝ) t ω else 0) = 0 by
          ext t ω; simp only [WithTop.coe_le_coe, Pi.zero_apply, ite_self],
        show (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) then
          Z t ω * H t ω else 0) = H₁ by ext t ω; simp only [WithTop.coe_le_coe, H₁]] at hstop
    exact hstop
  let μBo : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ≤ T then -H s ω else 0
  have hBo_proc : IsItoProcess ℱ B P Bo μBo 1 := by
    have hBo_pred : IsStronglyPredictable ℱ Bo := by
      have hcov : (fun t ω ↦ ∫ s in Ioc 0 (min t T), H s ω ∂nnvolume) =
          itoCovariation (fun s ω ↦ if s ≤ T then H s ω else 0)
            (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ)) := by
        ext t ω; simp only [itoCovariation_apply, mul_one]
        exact (setIntegral_Ioc_ite_le (fun s ↦ H s ω) T t).symm
      have hH_cut_pred : IsStronglyPredictable ℱ (fun s ω ↦ if s ≤ T then H s ω else 0) := by
        simpa only [Function.const_apply, WithTop.coe_le_coe] using
          IsStronglyPredictable.ite_le hH_pred (isStoppingTime_const ℱ T)
      have h1_pred : IsStronglyPredictable ℱ (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ)) :=
        stronglyMeasurable_const
      have h1 := isStronglyPredictable_itoCovariation hH_cut_pred h1_pred; rw [← hcov] at h1
      rw [show Bo = fun t ω ↦ B t ω - ∫ s in Ioc 0 (min t T), H s ω ∂nnvolume by
        ext t ω; simp [Bo, girsanovDrift_apply]]; exact hB_pred.sub h1
    have hμBo_pred : IsStronglyPredictable ℱ μBo := by
      have hneg : IsStronglyPredictable ℱ (fun s ω ↦ -H s ω) := hH_pred.neg
      simpa only [μBo, Function.const_apply, WithTop.coe_le_coe] using
        IsStronglyPredictable.ite_le hneg (isStoppingTime_const ℱ T)
    refine ⟨hB, hcB, hBo_pred, ae_continuous_girsanovDrift hcB hH_loc T, hμBo_pred,
      .of_forall fun ω R ↦ ?_, h1_bi.locallyBrownianIntegrable, ?_⟩
    · refine integrableOn_nnvolume_of_measurable_bdd (C := K)
        ((hμBo_pred.mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const)) (fun s ↦ ?_) R
      dsimp only [Function.comp_apply, Function.uncurry_apply_pair, id_eq, μBo]; split_ifs
      · simpa only [abs_neg] using hHb s ω
      · simpa only [abs_zero] using hK0
    · filter_upwards [hB.eval_zero_ae_eq_zero, hB.localItoIntegral_one_indist hcB] with ω h0 h1 t
      have hBo0 : Bo 0 ω = 0 := by simp [Bo, girsanovDrift_apply, h0]
      have hBo_t : Bo t ω = B t ω + ∫ s in Ioc 0 (min t T), -H s ω ∂nnvolume := by
        rw [show Bo t ω = girsanovDrift B H T t ω from rfl, girsanovDrift_apply,
          sub_eq_add_neg, integral_neg]
      rw [hBo0, zero_add, setIntegral_Ioc_ite_le (fun s ↦ -H s ω) T t, h1 t, hBo_t]; ring
  have hprod := isItoProcess_mul_of_isItoProcess hZ_proc hBo_proc
  have hZ4_mem (s : ℝ≥0) : MemLp (Z (min s T)) (ENNReal.ofReal 4) P := by
    have hm := (hZ_bdd (min s T) (min_le_right s T)).1 4 (by norm_num)
    dsimp only [Z]; exact hm.1
  have hZ4_le (s : ℝ≥0) : ∫ ω, (Z (min s T) ω) ^ 4 ∂P ≤ Real.exp (6 * K ^ 2 * (T : ℝ)) := by
    have h4 := ((hZ_bdd (min s T) (min_le_right s T)).1 4 (by norm_num)).2
    rw [show (4 : ℝ) * (4 - 1) / 2 = 6 by norm_num] at h4
    have h4' : ∫ ω, (Z (min s T) ω) ^ 4 ∂P ≤ Real.exp (6 * K ^ 2 * ((min s T : ℝ≥0) : ℝ)) := by
      dsimp only [Z] at h4 ⊢
      simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using h4
    exact h4'.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (min_le_right s T)) (by positivity)))
  have hA_bdd (s : ℝ≥0) (ω : Ω) : |∫ r in Ioc 0 (min s T), H r ω ∂nnvolume| ≤ K * (T : ℝ) := by
    have hint_H : IntegrableOn (fun r ↦ H r ω) (Ioc 0 (min s T)) nnvolume :=
      integrableOn_nnvolume_of_measurable_bdd
        ((hH_pred.mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const)) (fun r ↦ hHb r ω) (min s T)
    refine (abs_integral_le_integral_abs).trans ((setIntegral_mono_on hint_H.abs
      (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)) measurableSet_Ioc
      fun r _ ↦ hHb r ω).trans ?_)
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
      ENNReal.coe_toReal, mul_comm]
    exact mul_le_mul_of_nonneg_left (a := K) (NNReal.coe_le_coe.mpr (min_le_right s T)) hK0
  have hBo_sq_le (s : ℝ≥0) (ω : Ω) : (Bo s ω) ^ 2 ≤ 2 * (B s ω) ^ 2 + 2 * (K * (T : ℝ)) ^ 2 := by
    rw [show Bo s ω = B s ω - ∫ r in Ioc 0 (min s T), H r ω ∂nnvolume by
      simp [Bo, girsanovDrift_apply]]
    have ha := abs_sub_le (B s ω) 0 (∫ r in Ioc 0 (min s T), H r ω ∂nnvolume)
    simp only [sub_zero, zero_sub, abs_neg] at ha
    have h1 : (B s ω - ∫ r in Ioc 0 (min s T), H r ω ∂nnvolume) ^ 2 ≤
        (|B s ω| + K * (T : ℝ)) ^ 2 := by
      rw [← sq_abs (B s ω - _)]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [hA_bdd s ω]) 2
    nlinarith [sq_nonneg (|B s ω| - K * (T : ℝ)), sq_abs (B s ω)]
  let KB : ℝ≥0 → Ω → ℝ := fun s ω ↦ Z (min s T) ω * 1 + Bo s ω * H₁ s ω
  have hKB_bi : BrownianIntegrable ℱ P KB := by
    have hKB_pred : IsStronglyPredictable ℱ KB :=
      (hZ_proc.isStronglyPredictable_X.mul h1_bi.isStronglyPredictable).add
        (hBo_proc.isStronglyPredictable_X.mul hH₁_pred)
    have hZ2_int (s : ℝ≥0) : Integrable (fun ω ↦ (Z (min s T) ω) ^ 2) P :=
      ((hZ4_mem s).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ ENNReal.ofReal 4)).integrable_sq
    have hBZ2_int (s : ℝ≥0) : Integrable (fun ω ↦ (B s ω) ^ 2 * (Z (min s T) ω) ^ 2) P :=
      integrable_sq_mul_sq_of_memLp_four
        ((hB.adapted s).mono (ℱ.le s) le_rfl).stronglyMeasurable.aestronglyMeasurable
        ((hZ_proc.isStronglyPredictable_X.stronglyAdapted s).mono (ℱ.le s)).aestronglyMeasurable
        (hB4 s) (hZ4_mem s)
    let c₀ : ℝ := 2 + 4 * K ^ 2 * (K * (T : ℝ)) ^ 2
    have hdom_pt (s : ℝ≥0) (ω : Ω) : (KB s ω) ^ 2 ≤
        c₀ * (Z (min s T) ω) ^ 2 + 4 * K ^ 2 * ((B s ω) ^ 2 * (Z (min s T) ω) ^ 2) := by
      dsimp only [KB, c₀]; have h1 : (Z (min s T) ω * 1 + Bo s ω * H₁ s ω) ^ 2 ≤
          2 * (Z (min s T) ω) ^ 2 + 2 * ((Bo s ω) ^ 2 * (H₁ s ω) ^ 2) := by
        nlinarith [sq_nonneg (Z (min s T) ω - Bo s ω * H₁ s ω)]
      have h2 : (Bo s ω) ^ 2 * (H₁ s ω) ^ 2 ≤ K ^ 2 * ((Bo s ω) ^ 2 * (Z (min s T) ω) ^ 2) := by
        nlinarith [sq_nonneg (Bo s ω), hH1_sq_le s ω]
      have h3 := mul_le_mul_of_nonneg_right (hBo_sq_le s ω) (sq_nonneg (Z (min s T) ω))
      nlinarith [sq_nonneg K]
    have hdom_int (s : ℝ≥0) := ((hZ2_int s).const_mul c₀).add ((hBZ2_int s).const_mul (4 * K ^ 2))
    have hint_s (s : ℝ≥0) : Integrable (fun ω ↦ (KB s ω) ^ 2) P :=
      (hdom_int s).mono' (((hKB_pred.stronglyAdapted s).mono (ℱ.le s)).aestronglyMeasurable.pow 2)
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hdom_pt s ω)
    refine brownianIntegrable_of_sq_integral_le
      (C := fun R ↦ c₀ * Real.exp (K ^ 2 * (T : ℝ)) +
        2 * K ^ 2 * (Real.exp (6 * K ^ 2 * (T : ℝ)) + 3 * (R : ℝ) ^ 2))
      hKB_pred hint_s fun R s hs ↦ ?_
    have hBZ2_le : ∫ ω, (B s ω) ^ 2 * (Z (min s T) ω) ^ 2 ∂P ≤
        (1 / 2 : ℝ) * (Real.exp (6 * K ^ 2 * (T : ℝ)) + 3 * (R : ℝ) ^ 2) := by
      have hiZ4 := integrable_pow_four_of_memLp (hZ4_mem s)
      have hiB4 := integrable_pow_four_of_memLp (hB4 s)
      have hBs4 : ∫ ω, (B s ω) ^ 4 ∂P = 3 * (s : ℝ) ^ 2 := by
        have hlaw := hB.hasLaw_eval s
        rw [← integral_map (f := fun x : ℝ ↦ x ^ 4) hlaw.aemeasurable (by fun_prop), hlaw.map_eq]
        simpa using integral_sub_pow_four_gaussianReal 0 s
      calc ∫ ω, (B s ω) ^ 2 * (Z (min s T) ω) ^ 2 ∂P
          ≤ (1 / 2 : ℝ) * (∫ ω, (Z (min s T) ω) ^ 4 ∂P + ∫ ω, (B s ω) ^ 4 ∂P) := by
            rw [← integral_add hiZ4 hiB4, ← integral_const_mul]
            exact integral_mono (hBZ2_int s) ((hiZ4.add hiB4).const_mul (1 / 2)) fun ω ↦ by
              nlinarith [sq_nonneg ((B s ω) ^ 2 - (Z (min s T) ω) ^ 2)]
        _ ≤ (1 / 2 : ℝ) * (Real.exp (6 * K ^ 2 * (T : ℝ)) + 3 * (R : ℝ) ^ 2) := by
            rw [hBs4]; gcongr; exact hZ4_le s
    calc ∫ ω, (KB s ω) ^ 2 ∂P
        ≤ c₀ * ∫ ω, (Z (min s T) ω) ^ 2 ∂P +
            4 * K ^ 2 * ∫ ω, (B s ω) ^ 2 * (Z (min s T) ω) ^ 2 ∂P := by
          rw [← integral_const_mul, ← integral_const_mul,
            ← integral_add ((hZ2_int s).const_mul c₀) ((hBZ2_int s).const_mul (4 * K ^ 2))]
          exact integral_mono (hint_s s) (hdom_int s) (hdom_pt s)
      _ ≤ c₀ * Real.exp (K ^ 2 * (T : ℝ)) +
            2 * K ^ 2 * (Real.exp (6 * K ^ 2 * (T : ℝ)) + 3 * (R : ℝ) ^ 2) := by
          have hc₀ : 0 ≤ c₀ := by dsimp only [c₀]; positivity
          have hZ2_s := (hZ_L2_le (min s T) (min_le_right s T)).2; nlinarith [sq_nonneg K]
  have hZBo_ito : (fun t ω ↦ Z (min t T) ω * Bo t ω) ≡ᵐ[P] hB.itoIntegral KB := by
    filter_upwards [hB.eval_zero_ae_eq_zero, hprod.eq_indist,
      hB.localItoIntegral_eq_itoIntegral_indist hcB hKB_bi] with ω h0 h1 h2 t
    have h1t := h1 t; have h2t := h2 t
    have hBo0 : Bo 0 ω = 0 := by simp [Bo, girsanovDrift_apply, h0]
    have hμ0 : (fun s : ℝ≥0 ↦ Z (min s T) ω * μBo s ω +
        Bo s ω * (0 : ℝ≥0 → Ω → ℝ) s ω + H₁ s ω * (1 : ℝ≥0 → Ω → ℝ) s ω) = fun _ ↦ 0 := by
      ext s; by_cases hs : s ≤ T <;> simp [μBo, H₁, hs]
    rw [hBo0, mul_zero, zero_add, hμ0, integral_zero, zero_add] at h1t
    simp only [Pi.one_apply] at h1t; dsimp only [KB] at h2t; rw [h1t, h2t]
  have hBoBt_int_Q (t : ℝ≥0) : Integrable (fun ω ↦ Bo t ω * Bt t ω - 0 * (t : ℝ)) Q := by
    simp only [zero_mul, sub_zero]
    rw [show Q = P.withDensity fun ω ↦ ENNReal.ofReal (Z T ω) from girsanovMeasure_def P Z T,
      integrable_withDensity_ofReal_iff hZT_nn hZT_int]
    have hBo_L2 : MemLp (Bo t) 2 P :=
      ((hB_L2 t).abs.add (memLp_const (K * (T : ℝ)))).mono
        ((hBo.adapted t).mono (ℱ.le t) le_rfl).stronglyMeasurable.aestronglyMeasurable
        (.of_forall fun ω ↦ by
          dsimp only [Pi.add_apply, Pi.abs_apply]
          rw [Real.norm_eq_abs, Real.norm_of_nonneg
            (add_nonneg (abs_nonneg _) (mul_nonneg hK0 T.coe_nonneg))]
          have ha := abs_sub_le (B t ω) 0 (∫ r in Ioc 0 (min t T), H r ω ∂nnvolume)
          simp only [sub_zero, zero_sub, abs_neg] at ha
          calc |Bo t ω| = |B t ω - ∫ r in Ioc 0 (min t T), H r ω ∂nnvolume| := by
                simp [Bo, girsanovDrift_apply]
            _ ≤ |B t ω| + |∫ r in Ioc 0 (min t T), H r ω ∂nnvolume| := ha
            _ ≤ |B t ω| + K * (T : ℝ) := add_le_add_right (hA_bdd t ω) _)
    have hBoBt_int : Integrable (fun ω ↦ Bo t ω * Bt t ω) P := hBo_L2.integrable_mul (hBt_L2 t)
    refine hZT_Lp2.integrable_mul
      ((memLp_two_iff_integrable_sq hBoBt_int.aestronglyMeasurable).mpr ?_)
    have hdom := ((integrable_sq_mul_sq_of_memLp_four
      ((hB.adapted t).mono (ℱ.le t) le_rfl).stronglyMeasurable.aestronglyMeasurable
      ((hBt.adapted t).mono (ℱ.le t) le_rfl).stronglyMeasurable.aestronglyMeasurable
      (hB4 t) (hBt4 t)).const_mul 2).add
      (((integrable_pow_four_of_memLp (hBt4 t)).add (integrable_const (1 : ℝ))).const_mul
        (2 * (K * (T : ℝ)) ^ 2))
    refine hdom.mono' (hBoBt_int.aestronglyMeasurable.pow 2) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
    calc (Bo t ω * Bt t ω) ^ 2 = (Bo t ω) ^ 2 * (Bt t ω) ^ 2 := mul_pow _ _ 2
      _ ≤ (2 * (B t ω) ^ 2 + 2 * (K * (T : ℝ)) ^ 2) * (Bt t ω) ^ 2 :=
          mul_le_mul_of_nonneg_right (hBo_sq_le t ω) (sq_nonneg (Bt t ω))
      _ ≤ 2 * ((B t ω) ^ 2 * (Bt t ω) ^ 2) + 2 * (K * (T : ℝ)) ^ 2 * ((Bt t ω) ^ 4 + 1) := by
          nlinarith [sq_nonneg ((Bt t ω) ^ 2 - 1), sq_nonneg (K * (T : ℝ))]
  have hBoBt_mart_Q : Martingale (fun t ω ↦ Bo t ω * Bt t ω - 0 * (t : ℝ)) ℱ Q := by
    refine martingale_Q_of_martingale_mul hQ_prob hZ_mart hZT_nn hZT_int
      (fun t ↦ (((hBo.adapted t).mul (hBt.adapted t)).sub measurable_const).stronglyMeasurable)
      hBoBt_int_Q ?_
    refine (hBBt.martingale_itoIntegral_mul_of_zero hKB_bi h1_bi).congr
      (fun t ↦ ((hZ_mart.stronglyAdapted t).mul
        (((hBo.adapted t).mul (hBt.adapted t)).sub measurable_const).stronglyMeasurable)) fun t
          ↦ ?_
    filter_upwards [hZBo_ito, hBt_ito] with ω h1 h2
    dsimp only [Z] at h1 ⊢; rw [← h1 t, ← h2 t]; ring
  exact ⟨by norm_num, hQ_prob, hBo, hBt_Q, hBo_bm.2, hQP hcBt, hBoBt_mart_Q⟩

/-- **Orthogonal Girsanov invariance**: if `(B, Bt)` is a filtered `0`-correlated Brownian pair
under `P`, then under `Q = girsanovMeasure P (hB.stochasticExp (fun t _ ↦ -f t)) T`, the pair
`(girsanovDrift B (fun t _ ↦ -f t) T, Bt)` remains a filtered `0`-correlated Brownian pair. -/
theorem isFilteredCorrelatedBrownian_girsanovDrift_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B Bt : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hBBt : IsFilteredCorrelatedBrownian ℱ 0 B Bt P)
    (hB_pred : IsStronglyPredictable ℱ B)
    (hBt_pred : IsStronglyPredictable ℱ Bt) {f : ℝ → ℝ} (hf : Continuous f) (T : ℝ≥0) :
    let H : ℝ≥0 → Ω → ℝ := fun t _ ↦ -f (t : ℝ)
    let Q := girsanovMeasure P (hBBt.isFilteredPreBrownianReal_fst.stochasticExp H) T
    IsFilteredCorrelatedBrownian ℱ 0 (girsanovDrift B H T) Bt Q := by
  intro H Q
  have hP_prob : IsProbabilityMeasure P := hBBt.isProbabilityMeasure
  have hB := hBBt.isFilteredPreBrownianReal_fst
  have hH_cont : Continuous (fun t : ℝ≥0 ↦ -f (t : ℝ)) := hf.neg.comp NNReal.continuous_coe
  obtain ⟨K₀, hK₀⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    hH_cont.continuousOn
  let H₀ : ℝ≥0 → Ω → ℝ := fun s _ ↦ if s ≤ T then -f (s : ℝ) else 0
  have hH_bi : BrownianIntegrable ℱ P H := brownianIntegrable_det_continuous (ℱ := ℱ) hf.neg
  have hH₀_pred : IsStronglyPredictable ℱ H₀ := by
    simpa only [H₀, Function.const_apply, WithTop.coe_le_coe] using
      IsStronglyPredictable.ite_le hH_bi.isStronglyPredictable (isStoppingTime_const ℱ T)
  have hHb : ∀ s ω, |H₀ s ω| ≤ max K₀ 0 := fun s _ ↦ by
    dsimp only [H₀]; split_ifs with hs
    · exact (hK₀ s ⟨zero_le, hs⟩).trans (le_max_left _ _)
    · rw [abs_zero]; exact le_max_right _ _
  have hres := isFilteredCorrelatedBrownian_girsanovDrift_zero_of_bdd hBBt hB_pred hBt_pred
    hH₀_pred T (le_max_right K₀ 0) hHb
  have hdrift_eq : girsanovDrift B H₀ T = girsanovDrift B H T := by
    ext t ω; simp only [girsanovDrift_apply]; congr 1
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      dsimp only [H₀, H]; exact ite_eq_left (hs.2.trans (min_le_right t T))
  have hZ_ae : hB.stochasticExp H₀ T =ᵐ[P] hB.stochasticExp H T := by
    have hstop := (hB.stoppedProcess_stochasticExp_indist hBBt.ae_continuous_fst
      hH_bi.locallyBrownianIntegrable (isStoppingTime_const ℱ T)).ae_eq_eval T
    have hH_ite : (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) then H t ω else 0)
        = H₀ := by ext t ω; simp only [WithTop.coe_le_coe, H₀, H]
    rw [hH_ite] at hstop
    exact hstop.mono fun ω hω ↦ by rw [stoppedProcess_const_apply, min_self] at hω; exact hω.symm
  have hQ_eq : girsanovMeasure P (hB.stochasticExp H₀) T = Q := by
    dsimp only [Q]; rw [girsanovMeasure_def, girsanovMeasure_def]
    exact withDensity_congr_ae (hZ_ae.mono fun _ h ↦ congrArg ENNReal.ofReal h)
  rwa [hdrift_eq, hQ_eq] at hres

end Papers.arxiv_2501_02396

end
