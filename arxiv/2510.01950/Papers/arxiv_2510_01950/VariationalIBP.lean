module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiyuan Cui, Fuzhou Gong, "The log-Sobolev
   inequality and correlation functions for the renormalization of 1D Ising model",
   arXiv:2510.01950, https://arxiv.org/abs/2510.01950. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01950.CylindricalAndPullback
public import Papers.arxiv_2510_01950.SPDEDerivMoments
public import PaperLib.Probability.StochasticIntegration.WienerIntegral.IntegrationByParts

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

/-!
# Linear SPDE Integration by Parts

This module proves **Theorem 4.4 (`\label{thm:4.3}`, `integration_by_parts_spde_one`,
`tex:851-896, 1098-1112`)** of Kaiyuan Cui and Fuzhou Gong (`arXiv:2510.01950v1`) in the linear
(`ε = 1`) Ornstein–Uhlenbeck regime: for every `C¹` cylindrical observable
`F(X) = f(X(x₁, T), …, X(xₙ, T))` with bounded first partial derivatives and every tangent mode
`tangentMode m hm` (`hm ∈ C¹`, `hm 0 = 0`),
`E[D_h F(X)] = E[F(X) * ((1 / √2) exp(λ_m ρ) ∫₀^T (h'_m(s) + α_m h_m(s)) dB_m(s))]`.
-/

open MeasureTheory Filter Set Real ProbabilityTheory TauCeti.Probability
open scoped BigOperators InnerProductSpace NNReal ENNReal Topology

namespace Papers.arxiv_2510_01950

public section

private lemma lp_coeFn_finsetSum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    ⇑(∑ i ∈ s, f i) =ᵐ[μ] fun x ↦ ∑ i ∈ s, ⇑(f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx; simpa using hx
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, Pi.add_apply, hih]

private lemma memLp_finset_sum' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).ae_eq (Eventually.of_forall fun x ↦ by simp [Finset.sum_insert ha])

private lemma integrable_finset_sum' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr (Eventually.of_forall fun x ↦ by simp [Finset.sum_insert ha])

private noncomputable def wienerStepApprox (T : ℝ≥0) (g : ℝ → ℝ) (N : ℕ) (p : ℝ≥0 → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1),
    g ((((k + 1 : ℕ) : ℝ≥0) * T / (N + 1) : ℝ≥0) : ℝ) *
      (p (((k + 1 : ℕ) : ℝ≥0) * T / (N + 1)) - p ((k : ℝ≥0) * T / (N + 1)))

private lemma measurable_wienerStepApprox (T : ℝ≥0) (g : ℝ → ℝ) (N : ℕ) :
    Measurable (wienerStepApprox T g N) := by
  unfold wienerStepApprox
  exact Finset.measurable_sum _ fun k _ ↦
    measurable_const.mul ((measurable_pi_apply _).sub (measurable_pi_apply _))

private lemma exists_measurable_ae_eq_wienerIntegralL2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    {T : ℝ≥0} (hT : 0 < T) {g : ℝ → ℝ} (hg : Continuous g)
    {gLp : Lp ℝ 2 (timeMeasure T)} (hgLp : ⇑gLp =ᵐ[timeMeasure T] fun s : ℝ≥0 ↦ g s) :
    ∃ Φ : (ℝ≥0 → ℝ) → ℝ, Measurable Φ ∧
      ⇑(hB.wienerIntegralL2 T gLp) =ᵐ[P] fun ω ↦ Φ (fun t ↦ B t ω) := by
  let τ : ℕ → ℕ → ℝ≥0 := fun N k ↦ (k : ℝ≥0) * T / (N + 1)
  let stepLp : ℕ → Lp ℝ 2 (timeMeasure T) := fun N ↦
    ∑ k ∈ Finset.range (N + 1),
      indicatorConstLp 2 (s := Ioc (τ N k) (τ N (k + 1)))
        measurableSet_Ioc (measure_ne_top _ _) (g (τ N (k + 1)))
  have hstep_tend : Tendsto stepLp atTop (𝓝 gLp) := by
    have hg_uc : UniformContinuousOn g (Icc 0 (T : ℝ)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
    rw [Metric.tendsto_nhds]
    intro ε hε
    let η : ℝ := ε / (2 * Real.sqrt T)
    have hη_pos : 0 < η := div_pos hε (by positivity)
    rw [Metric.uniformContinuousOn_iff] at hg_uc
    obtain ⟨δ, hδ_pos, hδ⟩ := hg_uc η hη_pos
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((T : ℝ) / δ)
    filter_upwards [eventually_ge_atTop M₀] with N hN
    let M : ℕ := N + 1
    have hM_pos : (0 : ℝ) < M := by positivity
    have hmesh : (T : ℝ) / M < δ := (div_lt_iff₀ hM_pos).mpr <| by
      have h1 : (T : ℝ) < M₀ * δ := (div_lt_iff₀ hδ_pos).mp hM₀
      have h2 : (M₀ : ℝ) ≤ M := by exact_mod_cast (hN.trans (Nat.le_succ N))
      exact h1.trans_le (by nlinarith)
    have hτ_mono : Monotone (τ N) := fun i j hij ↦ by dsimp only [τ]; gcongr
    have hτ0 : τ N 0 = 0 := by simp [τ]
    have hτM : τ N M = T := by
      ext; simp only [τ, M, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add,
        NNReal.coe_one, Nat.cast_add, Nat.cast_one]
      exact mul_div_cancel_left₀ (T : ℝ) (by positivity : (N : ℝ) + 1 ≠ 0)
    have hcoe_step : ⇑(stepLp N) =ᵐ[timeMeasure T] fun s ↦
        ∑ k ∈ Finset.range M,
          (Ioc (τ N k) (τ N (k + 1))).indicator (fun _ ↦ g (τ N (k + 1))) s := by
      filter_upwards [lp_coeFn_finsetSum (Finset.range M) (fun k ↦
        indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc (τ N k) (τ N (k + 1)))
          measurableSet_Ioc (measure_ne_top _ _) (g (τ N (k + 1)))),
        ae_all_iff.mpr fun k : ℕ ↦ indicatorConstLp_coeFn (μ := timeMeasure T) (p := 2)
          (s := Ioc (τ N k) (τ N (k + 1))) (hs := measurableSet_Ioc)
          (hμs := measure_ne_top _ _) (c := g (τ N (k + 1)))]
        with s hs1 hs2
      rw [hs1]
      exact Finset.sum_congr rfl fun k _ ↦ hs2 k
    have hae_Ioc : ∀ᵐ s ∂timeMeasure T, s ∈ Ioc 0 T := by
      rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc
    have hae_sq : ∀ᵐ s ∂timeMeasure T,
        ⟪(stepLp N - gLp : Lp ℝ 2 (timeMeasure T)) s,
          (stepLp N - gLp : Lp ℝ 2 (timeMeasure T)) s⟫_ℝ ≤ η ^ 2 := by
      filter_upwards [Lp.coeFn_sub (stepLp N) gLp, hcoe_step, hgLp, hae_Ioc]
        with s hsub hs_step hs_g hs_mem
      rw [RCLike.inner_apply, conj_trivial, ← sq, hsub, Pi.sub_apply, hs_step, hs_g]
      have hT_posR : (0 : ℝ) < T := by exact_mod_cast hT
      have hs_posR : (0 : ℝ) < s := by exact_mod_cast hs_mem.1
      have hs_leR : (s : ℝ) ≤ T := by exact_mod_cast hs_mem.2
      let m_idx : ℕ := Nat.ceil ((s : ℝ) * (M : ℝ) / (T : ℝ))
      have hm_pos : 1 ≤ m_idx := Nat.one_le_iff_ne_zero.mpr <|
        (Nat.ceil_pos.mpr (by positivity)).ne'
      have hm_le : m_idx ≤ M := Nat.ceil_le.mpr <|
        (div_le_iff₀ hT_posR).mpr (by nlinarith)
      let k : ℕ := m_idx - 1
      have hk1 : k + 1 = m_idx := Nat.sub_add_cancel hm_pos
      have hkM : k < M := by omega
      have hsk : s ∈ Ioc (τ N k) (τ N (k + 1)) := by
        constructor
        · rw [← NNReal.coe_lt_coe]
          have hlt_ceil : (k : ℝ) < (s : ℝ) * (M : ℝ) / (T : ℝ) := by
            have hlt : ((m_idx : ℝ) - 1) < (s : ℝ) * (M : ℝ) / (T : ℝ) := by
              have h := Nat.ceil_lt_add_one (a := (s : ℝ) * (M : ℝ) / (T : ℝ)) (by positivity)
              linarith
            have hcast : (m_idx : ℝ) - 1 = (k : ℝ) := by
              rw [← hk1, Nat.cast_add, Nat.cast_one]; ring
            rwa [hcast] at hlt
          simp only [τ, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add,
            NNReal.coe_one]
          have hMR : (M : ℝ) = (N : ℝ) + 1 := by simp [M]
          rw [← hMR, div_lt_iff₀ hM_pos]
          have hm := (lt_div_iff₀ hT_posR).mp hlt_ceil
          linarith
        · rw [← NNReal.coe_le_coe]
          have hle_ceil : (s : ℝ) * (M : ℝ) / (T : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
            rw [hk1]; exact Nat.le_ceil _
          simp only [τ, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add,
            NNReal.coe_one]
          have hMR : (M : ℝ) = (N : ℝ) + 1 := by simp [M]
          rw [← hMR, le_div_iff₀ hM_pos]
          have hm := (div_le_iff₀ hT_posR).mp hle_ceil
          linarith
      have hsh : (∑ j ∈ Finset.range M,
          (Ioc (τ N j) (τ N (j + 1))).indicator (fun _ ↦ g (τ N (j + 1))) s) =
          g (τ N (k + 1)) := by
        rw [Finset.sum_eq_single k]
        · exact Set.indicator_of_mem hsk _
        · intro j _ hjk
          refine Set.indicator_of_notMem (fun hsj ↦ ?_) _
          rcases lt_or_gt_of_ne hjk with hlt | hgt
          · exact not_lt.mpr (hsj.2.trans (hτ_mono (Nat.succ_le_of_lt hlt))) hsk.1
          · exact not_lt.mpr (hsk.2.trans (hτ_mono (Nat.succ_le_of_lt hgt))) hsj.1
        · intro hk_not; exact absurd (Finset.mem_range.mpr hkM) hk_not
      rw [hsh]
      have hs_Icc : (s : ℝ) ∈ Icc 0 (T : ℝ) := ⟨s.coe_nonneg, by exact_mod_cast hs_mem.2⟩
      have hτk1_Icc : (τ N (k + 1) : ℝ) ∈ Icc 0 (T : ℝ) :=
        ⟨(τ N (k + 1)).coe_nonneg,
          by rw [← hτM]; exact_mod_cast hτ_mono (Nat.succ_le_of_lt hkM)⟩
      have hdist_sk : dist (τ N (k + 1) : ℝ) (s : ℝ) < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hsk.2))]
        have hstep_len : (τ N (k + 1) : ℝ) - (τ N k : ℝ) = (T : ℝ) / M := by
          simp only [τ, M, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add,
            NNReal.coe_one, Nat.cast_add, Nat.cast_one]; ring
        have hlt_k : (τ N k : ℝ) < s := by exact_mod_cast hsk.1
        linarith
      have hlt_η : |g (τ N (k + 1)) - g s| < η := by
        simpa only [Real.dist_eq] using hδ _ hτk1_Icc _ hs_Icc hdist_sk
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hlt_η.le 2
    rw [dist_eq_norm]
    have hsq_le : ‖stepLp N - gLp‖ ^ 2 ≤ (ε / 2) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      calc ∫ s, ⟪(stepLp N - gLp) s, (stepLp N - gLp) s⟫_ℝ ∂timeMeasure T
          ≤ ∫ _, η ^ 2 ∂timeMeasure T :=
            integral_mono_ae (L2.integrable_inner _ _) (integrable_const _) hae_sq
        _ = (T : ℝ) * η ^ 2 := by
            rw [integral_const, smul_eq_mul, measureReal_def, timeMeasure_univ, ENNReal.coe_toReal]
        _ = (ε / 2) ^ 2 := by
            dsimp only [η]; rw [div_pow, mul_pow, Real.sq_sqrt T.coe_nonneg]; field_simp
    have hnorm_le : ‖stepLp N - gLp‖ ≤ ε / 2 := by
      have h1 := Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1
    linarith
  have hL2_tend : Tendsto (fun N ↦ hB.wienerIntegralL2 T (stepLp N)) atTop
      (𝓝 (hB.wienerIntegralL2 T gLp)) :=
    ((hB.wienerIntegralL2 T).continuous.tendsto gLp).comp hstep_tend
  obtain ⟨φ, _, hφ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hL2_tend).exists_seq_tendsto_ae
  have hcoe_N : ∀ N : ℕ, ⇑(hB.wienerIntegralL2 T (stepLp N)) =ᵐ[P]
      fun ω ↦ wienerStepApprox T g N (fun t ↦ B t ω) := fun N ↦ by
    have hmap : hB.wienerIntegralL2 T (stepLp N) =
        ∑ k ∈ Finset.range (N + 1), (g (τ N (k + 1))) •
          (hB.toL2 (min (τ N (k + 1)) T) - hB.toL2 (min (τ N k) T)) := by
      simp only [stepLp, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hle : τ N k ≤ τ N (k + 1) := by dsimp [τ]; gcongr; exact Nat.le_succ k
      exact hB.wienerIntegralL2_indicatorConstLp_Ioc_of_le T hle (g (τ N (k + 1)))
    rw [hmap]
    have hterm_ae : ∀ k : ℕ,
        ⇑((g (τ N (k + 1))) • (hB.toL2 (min (τ N (k + 1)) T) - hB.toL2 (min (τ N k) T))) =ᵐ[P]
          fun ω ↦ g (τ N (k + 1)) * (B (min (τ N (k + 1)) T) ω - B (min (τ N k) T) ω) :=
      fun k ↦ by
        filter_upwards [Lp.coeFn_smul (g (τ N (k + 1)))
          (hB.toL2 (min (τ N (k + 1)) T) - hB.toL2 (min (τ N k) T)),
          Lp.coeFn_sub (hB.toL2 (min (τ N (k + 1)) T)) (hB.toL2 (min (τ N k) T)),
          hB.coeFn_toL2 (min (τ N (k + 1)) T), hB.coeFn_toL2 (min (τ N k) T)] with ω h1 h2 h3 h4
        rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.sub_apply, h3, h4]
    filter_upwards [lp_coeFn_finsetSum (Finset.range (N + 1))
      (fun k ↦ (g (τ N (k + 1))) • (hB.toL2 (min (τ N (k + 1)) T) - hB.toL2 (min (τ N k) T))),
      ae_all_iff.mpr hterm_ae] with ω hs hk
    rw [hs]
    refine Finset.sum_congr rfl fun k hk_mem ↦ ?_
    rw [hk k]
    have hk_lt : k < N + 1 := Finset.mem_range.mp hk_mem
    have hmin1 : min (τ N (k + 1)) T = τ N (k + 1) := min_eq_left <| by
      rw [← NNReal.coe_le_coe]; dsimp [τ]; push_cast
      rw [div_le_iff₀ (by positivity)]
      have hk1_le : ((k : ℝ) + 1) ≤ (N : ℝ) + 1 := by exact_mod_cast hk_lt
      nlinarith [T.coe_nonneg]
    have hmin0 : min (τ N k) T = τ N k := min_eq_left <| by
      rw [← NNReal.coe_le_coe]; dsimp [τ]; push_cast
      rw [div_le_iff₀ (by positivity)]
      have hk_le : (k : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hk_lt.le
      nlinarith [T.coe_nonneg]
    rw [hmin1, hmin0]
  let S : Set (ℝ≥0 → ℝ) := {p | CauchySeq fun j ↦ wienerStepApprox T g (φ j) p}
  have hS_eq : S = ⋂ k : ℕ, ⋃ M₀ : ℕ, ⋂ (i : ℕ) (_ : M₀ ≤ i) (j : ℕ) (_ : M₀ ≤ j),
      {p : ℝ≥0 → ℝ | ‖wienerStepApprox T g (φ i) p - wienerStepApprox T g (φ j) p‖ <
        1 / ((k : ℝ) + 1)} := by
    ext p
    simp only [S, Metric.cauchySeq_iff, dist_eq_norm, mem_ofPred, mem_iInter, mem_iUnion]
    refine ⟨fun hc k ↦ hc (1 / ((k : ℝ) + 1)) (by positivity), fun hc ε hε ↦ ?_⟩
    obtain ⟨M₀, hM₀⟩ := hc (Nat.ceil ε⁻¹)
    refine ⟨M₀, fun i hi j hj ↦ (hM₀ i hi j hj).trans ?_⟩
    have hinv := inv_strictAnti₀ (inv_pos.mpr hε) ((Nat.le_ceil ε⁻¹).trans_lt (lt_add_one _))
    rwa [inv_inv, ← one_div] at hinv
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun M₀ ↦
      MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ measurableSet_lt
          (((measurable_wienerStepApprox T g (φ i)).sub
            (measurable_wienerStepApprox T g (φ j))).norm) measurable_const
  let Φ : (ℝ≥0 → ℝ) → ℝ :=
    S.indicator fun p ↦ limUnder atTop fun j ↦ wienerStepApprox T g (φ j) p
  have hΦ_meas : Measurable Φ := (stronglyMeasurable_of_tendsto atTop
    (fun j ↦ ((measurable_wienerStepApprox T g (φ j)).indicator hS_meas).stronglyMeasurable)
    (tendsto_pi_nhds.mpr fun p ↦ by
      by_cases hp : p ∈ S
      · simp only [Φ, Set.indicator_of_mem hp]; exact hp.tendsto_limUnder
      · simp only [Φ, Set.indicator_of_notMem hp]; exact tendsto_const_nhds)).measurable
  refine ⟨Φ, hΦ_meas, ?_⟩
  filter_upwards [hφ_ae, ae_all_iff.mpr fun j ↦ hcoe_N (φ j)] with ω hω hcoe
  have hlim : Tendsto (fun j ↦ wienerStepApprox T g (φ j) (fun t ↦ B t ω)) atTop
      (𝓝 (hB.wienerIntegralL2 T gLp ω)) :=
    hω.congr fun j ↦ hcoe j
  change _ = S.indicator _ (fun t ↦ B t ω)
  rw [Set.indicator_of_mem hlim.cauchySeq]
  exact hlim.limUnder_eq.symm

private noncomputable def ouPathApproxVO (γ σ x₀ : ℝ) (t : ℝ≥0) (m : ℕ) (p : ℝ≥0 → ℝ) : ℝ :=
  Real.exp (-γ * (t : ℝ)) * x₀ + σ * (p t - p 0) -
    γ * σ * (((t : ℝ) / (2 ^ m : ℝ)) * ∑ j ∈ Finset.range (2 ^ m),
      Real.exp (-γ * ((t : ℝ) - ((j : ℝ) / (2 ^ m : ℝ)) * (t : ℝ))) *
        (p (((j : ℝ≥0) / (2 ^ m : ℝ≥0)) * t) - p 0))

private noncomputable def ouPathFunctionalVO (γ σ x₀ : ℝ) (t : ℝ≥0) : (ℝ≥0 → ℝ) → ℝ :=
  {p | CauchySeq fun m ↦ ouPathApproxVO γ σ x₀ t m p}.indicator fun p ↦
    limUnder atTop fun m ↦ ouPathApproxVO γ σ x₀ t m p

private lemma measurable_ouPathFunctionalVO (γ σ x₀ : ℝ) (t : ℝ≥0) :
    Measurable (ouPathFunctionalVO γ σ x₀ t) := by
  have hm_approx : ∀ m : ℕ, Measurable (ouPathApproxVO γ σ x₀ t m) := fun m ↦ by
    unfold ouPathApproxVO
    exact ((measurable_const.add (measurable_const.mul
      ((measurable_pi_apply t).sub (measurable_pi_apply 0)))).sub
        (measurable_const.mul (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
          measurable_const.mul ((measurable_pi_apply _).sub (measurable_pi_apply 0))))))
  let S : Set (ℝ≥0 → ℝ) := {p | CauchySeq fun m ↦ ouPathApproxVO γ σ x₀ t m p}
  have hS_eq : S = ⋂ k : ℕ, ⋃ N : ℕ, ⋂ (m : ℕ) (_ : N ≤ m) (n : ℕ) (_ : N ≤ n),
      {p : ℝ≥0 → ℝ | ‖ouPathApproxVO γ σ x₀ t m p - ouPathApproxVO γ σ x₀ t n p‖ <
        1 / ((k : ℝ) + 1)} := by
    ext p
    simp only [S, Metric.cauchySeq_iff, dist_eq_norm, mem_ofPred, mem_iInter, mem_iUnion]
    refine ⟨fun hc k ↦ hc (1 / ((k : ℝ) + 1)) (by positivity), fun hc ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := hc (Nat.ceil ε⁻¹)
    refine ⟨N, fun m hm n hn ↦ (hN m hm n hn).trans ?_⟩
    have hinv := inv_strictAnti₀ (inv_pos.mpr hε) ((Nat.le_ceil ε⁻¹).trans_lt (lt_add_one _))
    rwa [inv_inv, ← one_div] at hinv
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ measurableSet_lt
          (((hm_approx m).sub (hm_approx n)).norm) measurable_const
  exact (stronglyMeasurable_of_tendsto atTop
    (fun m ↦ ((hm_approx m).indicator hS_meas).stronglyMeasurable)
    (tendsto_pi_nhds.mpr fun p ↦ by
      by_cases hp : p ∈ S
      · simp only [ouPathFunctionalVO, S, Set.indicator_of_mem hp]; exact hp.tendsto_limUnder
      · simp only [ouPathFunctionalVO, S, Set.indicator_of_notMem hp]
        exact tendsto_const_nhds)).measurable

private lemma ouPathFunctionalVO_eq_of_continuous (γ σ x₀ : ℝ) (t : ℝ≥0) {p : ℝ≥0 → ℝ}
    (hp : Continuous p) :
    ouPathFunctionalVO γ σ x₀ t p =
      ornsteinUhlenbeckPathwise γ 0 σ x₀ (fun s (_ : Unit) ↦ p s) t () := by
  have hlim : Tendsto (fun m : ℕ ↦ ouPathApproxVO γ σ x₀ t m p) atTop
      (𝓝 (ornsteinUhlenbeckPathwise γ 0 σ x₀ (fun s (_ : Unit) ↦ p s) t ())) := by
    unfold ouPathApproxVO
    rw [ornsteinUhlenbeckPathwise_apply]
    simp only [sub_zero, zero_add]
    refine (tendsto_const_nhds.add tendsto_const_nhds).sub (tendsto_const_nhds.mul ?_)
    rcases eq_or_ne t 0 with rfl | ht0
    · simp
    · have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
      let G : ℝ → ℝ := fun u ↦ Real.exp (-γ * ((t : ℝ) - u * (t : ℝ))) *
        (p ((u * (t : ℝ)).toNNReal) - p 0)
      have hG_cont : ContinuousOn G (Icc (0 : ℝ) 1) :=
        ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-γ * ((t : ℝ) - u * (t : ℝ)))).mul
          ((hp.comp (continuous_real_toNNReal.comp
            (continuous_id.mul continuous_const))).sub continuous_const)).continuousOn
      have hriem := ((TauCeti.PDE.tendsto_riemannSum_range_zero_one hG_cont).comp
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_mul (t : ℝ)
      have hint_eq : (t : ℝ) * (∫ u in (0 : ℝ)..1, G u) =
          ∫ s in (0 : ℝ)..(t : ℝ), Real.exp (-γ * ((t : ℝ) - s)) * (p s.toNNReal - p 0) := by
        have hcomp := intervalIntegral.integral_comp_mul_right
          (fun s : ℝ ↦ Real.exp (-γ * ((t : ℝ) - s)) * (p s.toNNReal - p 0))
          ht_pos.ne' (a := (0 : ℝ)) (b := 1)
        simp only [zero_mul, one_mul, smul_eq_mul] at hcomp
        dsimp only [G]
        rw [hcomp, ← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul]
      rw [← hint_eq]
      refine hriem.congr fun m ↦ ?_
      dsimp only [Function.comp_apply, G]
      rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, div_eq_mul_inv]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 2
      have hcoe : (((j : ℝ) / (2 ^ m : ℝ)) * (t : ℝ)).toNNReal =
          ((j : ℝ≥0) / (2 ^ m : ℝ≥0)) * t := by
        apply NNReal.eq; rw [Real.coe_toNNReal _ (by positivity)]; push_cast; rfl
      rw [hcoe]
  rw [ouPathFunctionalVO, Set.indicator_of_mem hlim.cauchySeq]
  exact hlim.limUnder_eq

private lemma abs_f_sub_le_sum_cylPartialDeriv {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : Differentiable ℝ f) {C : ℝ} (_hC : 0 ≤ C)
    (hbd : ∀ i z, |cylPartialDeriv f i z| ≤ C) (z w : Fin n → ℝ) :
    |f z - f w| ≤ C * ∑ i : Fin n, |z i - w i| := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ f (fun i ↦ w i + s * (z i - w i)))
      (∑ i : Fin n, cylPartialDeriv f i (fun j ↦ w j + t * (z j - w j)) * (z i - w i)) t :=
    fun t ↦ by
      let pt : Fin n → ℝ := fun j ↦ w j + t * (z j - w j)
      have hcurve : HasDerivAt (fun s : ℝ ↦ fun i : Fin n ↦ w i + s * (z i - w i))
          (fun i ↦ z i - w i) t :=
        hasDerivAt_pi.mpr fun i ↦ by
          simpa using ((hasDerivAt_id t).mul_const (z i - w i)).const_add (w i)
      have hc := (hf pt).hasFDerivAt.comp_hasDerivAt t hcurve
      have hv : (fun i : Fin n ↦ z i - w i) =
          ∑ i : Fin n, (z i - w i) • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      refine hc.congr_deriv ?_
      conv_lhs => rw [hv, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, cylPartialDeriv_apply, mul_comm]
  have hnorm_le : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖∑ i : Fin n, cylPartialDeriv f i (fun j ↦ w j + t * (z j - w j)) * (z i - w i)‖ ≤
        C * ∑ i : Fin n, |z i - w i| := fun t _ ↦ by
    rw [Real.norm_eq_abs, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hbd i _) (abs_nonneg _)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ ↦ f (fun i ↦ w i + s * (z i - w i)))
    (fun t _ ↦ (hd t).hasDerivWithinAt) hnorm_le (convex_Icc 0 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have h1 : (fun i : Fin n ↦ w i + (1 : ℝ) * (z i - w i)) = z := by ext i; ring
  have h0 : (fun i : Fin n ↦ w i + (0 : ℝ) * (z i - w i)) = w := by ext i; ring
  rw [h1, h0, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt
  exact hmvt

private lemma integrable_deriv_spdePointwise_sq_one_gen {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : IsNormalCylindricalBrownian ℱ B P) {δ : ℝ} (hδ : 0 < δ) (γ : ℝ)
    {K M ρ : ℝ} (hK : 0 < K) (hM : M ≠ 0) (hρ : 0 < ρ)
    {u₀ : StateSpace} (hu₀ : IsSmoothDirichletState u₀) (T : ℝ≥0) :
    Integrable (fun ω ↦ ∫ y in (0 : ℝ)..1,
      (deriv (spdePointwise 1 δ γ K M ρ u₀ B T ω) y) ^ 2) P := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  obtain ⟨hXc_lp, _⟩ := memLp_and_integral_norm_sq_spdeMildSol_le_c2 hB zero_lt_one le_rfl
    hδ γ hK.le M hρ u₀ T
  let Xc : Ω → StateSpace := spdeMildSol 1 δ γ K M ρ u₀ B T
  let Dsq : Ω → ℝ := fun ω ↦
    ∫ y in (0 : ℝ)..1, (deriv (spdePointwise 1 δ γ K M ρ u₀ B T ω) y) ^ 2
  let Φc : ℕ → Ω → ℝ := fun M_cut ω ↦
    ∑ k ∈ Finset.range M_cut, dirichletEig k * (sineBasis.repr (Xc ω) k) ^ 2
  let N_cut : ℕ := Nat.ceil (4 * M ^ 2 * (|2 * K - γ| + 2) / (K * π ^ 2)) + 1
  have hsq_le_norm : ∀ (ω : Ω) (k : ℕ),
      (sineBasis.repr (Xc ω) k) ^ 2 ≤ ‖Xc ω‖ ^ 2 := fun ω k ↦ by
    have hs := sineBasis.summable_norm_sq_inner (Xc ω)
    rw [← sineBasis.tsum_norm_sq_inner, sineBasis.repr_apply_apply,
      ← sq_abs (⟪sineBasis k, Xc ω⟫_ℝ), ← Real.norm_eq_abs]
    exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_singleton_self k)).trans
      (hs.sum_le_tsum {k} fun _ _ ↦ sq_nonneg _)
  have hmode_int_bd : ∀ k : ℕ,
      Integrable (fun ω ↦ dirichletEig k * (sineBasis.repr (Xc ω) k) ^ 2) P ∧
      ∫ ω, dirichletEig k * (sineBasis.repr (Xc ω) k) ^ 2 ∂P ≤
        (if k < N_cut then dirichletEig k * ∫ ω, ‖Xc ω‖ ^ 2 ∂P else 0) +
        (dirichletEig k) ^ (1 : ℝ) * (sineBasis.repr u₀ k) ^ 2 +
        dirichletEig k * Real.exp (-2 * dirichletEig k * ρ) := fun k ↦ by
    have hk_sm : AEStronglyMeasurable (fun ω ↦ sineBasis.repr (Xc ω) k) P := by
      simpa only [Function.comp_def, sineBasis.repr_apply_apply] using
        (continuous_const.inner continuous_id : Continuous fun v : StateSpace ↦
          ⟪sineBasis k, v⟫_ℝ).comp_aestronglyMeasurable hXc_lp.aestronglyMeasurable
    have hk_int : Integrable (fun ω ↦ dirichletEig k * (sineBasis.repr (Xc ω) k) ^ 2) P :=
      (hXc_lp.norm.integrable_sq.const_mul (dirichletEig k)).mono'
        ((hk_sm.pow 2).const_mul _) (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (dirichletEig_nonneg k),
            abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hsq_le_norm ω k) (dirichletEig_nonneg k))
    refine ⟨hk_int, ?_⟩
    by_cases hkN : k < N_cut
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkN h]
      have h1 : ∫ ω, dirichletEig k * (sineBasis.repr (Xc ω) k) ^ 2 ∂P ≤
          dirichletEig k * ∫ ω, ‖Xc ω‖ ^ 2 ∂P := by
        rw [← integral_const_mul]
        exact integral_mono hk_int (hXc_lp.norm.integrable_sq.const_mul _) fun ω ↦
          mul_le_mul_of_nonneg_left (hsq_le_norm ω k) (dirichletEig_nonneg k)
      have h2 : 0 ≤ (dirichletEig k) ^ (1 : ℝ) * (sineBasis.repr u₀ k) ^ 2 +
          dirichletEig k * Real.exp (-2 * dirichletEig k * ρ) :=
        add_nonneg (mul_nonneg (Real.rpow_nonneg (dirichletEig_nonneg k) _) (sq_nonneg _))
          (mul_nonneg (dirichletEig_nonneg k) (Real.exp_pos _).le)
      linarith
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkN, zero_add]
      have hk_ge : N_cut ≤ k := not_lt.mp hkN
      have hdamp1 : 1 < ouModeDamping K M γ k := by
        rw [ouModeDamping_apply, spdeEigenvalue_apply, dirichletEig_apply]
        have hN_ge : 4 * M ^ 2 * (|2 * K - γ| + 2) / (K * π ^ 2) ≤ (k : ℝ) + 1 := by
          let B_cut : ℝ := 4 * M ^ 2 * (|2 * K - γ| + 2) / (K * π ^ 2)
          have hc : B_cut ≤ (N_cut : ℝ) := by
            change B_cut ≤ ((Nat.ceil B_cut + 1 : ℕ) : ℝ)
            push_cast; linarith [Nat.le_ceil B_cut]
          have hkR : (N_cut : ℝ) ≤ (k : ℝ) + 1 := by
            have hle : (N_cut : ℝ) ≤ (k : ℝ) := (Nat.cast_le (α := ℝ)).mpr hk_ge
            linarith
          exact hc.trans hkR
        have hk1_ge1 : (1 : ℝ) ≤ (k : ℝ) + 1 :=
          le_add_of_nonneg_left (by positivity : (0 : ℝ) ≤ (k : ℝ))
        have hk1_sq : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
        have hKpi_pos : 0 < K * π ^ 2 := by positivity
        have hM2_pos : 0 < 4 * M ^ 2 := by positivity
        have hmul1 := (div_le_iff₀ hKpi_pos).mp (hN_ge.trans hk1_sq)
        have heig_ge : |2 * K - γ| + 2 ≤
            K / (4 * M ^ 2) * (((k : ℝ) + 1) * π) ^ 2 := by
          rw [mul_pow, div_mul_eq_mul_div, le_div_iff₀ hM2_pos]
          linarith
        linarith [le_abs_self (2 * K - γ), neg_le_abs (2 * K - γ)]
      have hlaw := hasLaw_repr_spdeMildSol_one hB hδ γ hK.le M hρ u₀ T (zero_lt_one.trans hdamp1)
      have hcomp := hlaw.integral_comp (f := fun z : ℝ ↦ z ^ 2) (by fun_prop)
      simp only [Function.comp_apply, integral_sq_gaussianReal, ornsteinUhlenbeckMean_apply,
        sub_zero, zero_add, ouModeVar_apply] at hcomp
      rw [coe_ornsteinUhlenbeckVar (zero_lt_one.trans hdamp1) T.coe_nonneg, ouModeSigma_apply]
        at hcomp
      have hv_le : ((Real.exp (-dirichletEig k * ρ)) ^ 2 / (2 * ouModeDamping K M γ k)) *
          (1 - Real.exp (-2 * ouModeDamping K M γ k * (T : ℝ))) ≤
          Real.exp (-2 * dirichletEig k * ρ) := by
        have hexp_sq : (Real.exp (-dirichletEig k * ρ)) ^ 2 =
            Real.exp (-2 * dirichletEig k * ρ) := by rw [← Real.exp_nat_mul]; congr 1; ring
        have h1m : 1 - Real.exp (-2 * ouModeDamping K M γ k * (T : ℝ)) ≤ 1 := by
          linarith [Real.exp_pos (-2 * ouModeDamping K M γ k * (T : ℝ))]
        have hdiv_le : Real.exp (-2 * dirichletEig k * ρ) / (2 * ouModeDamping K M γ k) ≤
            Real.exp (-2 * dirichletEig k * ρ) :=
          div_le_self (Real.exp_pos _).le (by linarith)
        rw [hexp_sq]
        exact (mul_le_of_le_one_right
          (div_nonneg (Real.exp_pos _).le (by linarith)) h1m).trans hdiv_le
      have hm_le : (Real.exp (-ouModeDamping K M γ k * (T : ℝ)) * sineBasis.repr u₀ k) ^ 2 ≤
          (sineBasis.repr u₀ k) ^ 2 := by
        rw [mul_pow]
        have hle1 : Real.exp (-ouModeDamping K M γ k * (T : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [T.coe_nonneg])
        have hexp1 : (Real.exp (-ouModeDamping K M γ k * (T : ℝ))) ^ 2 ≤ 1 := by
          nlinarith [Real.exp_pos (-ouModeDamping K M γ k * (T : ℝ))]
        nlinarith [sq_nonneg (sineBasis.repr u₀ k)]
      change ∫ ω, dirichletEig k * (sineBasis.repr (Xc ω) k) ^ 2 ∂P ≤ _
      rw [integral_const_mul, hcomp, Real.rpow_one]
      exact (mul_le_mul_of_nonneg_left (add_le_add hv_le hm_le)
        (dirichletEig_nonneg k)).trans_eq (by ring)
  have hs_q : Summable fun k : ℕ ↦ dirichletEig k * Real.exp (-2 * dirichletEig k * ρ) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (dirichletEig_nonneg k) (Real.exp_pos _).le)
      (fun k ↦ ?_) ((summable_exp_neg_dirichletEig hρ).mul_left ρ⁻¹)
    have hu : dirichletEig k * ρ ≤ Real.exp (dirichletEig k * ρ) := by
      linarith [Real.add_one_le_exp (dirichletEig k * ρ)]
    have h1 : dirichletEig k ≤ ρ⁻¹ * Real.exp (dirichletEig k * ρ) := by
      have hm := mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hρ.le)
      have hcancel : ρ⁻¹ * (dirichletEig k * ρ) = dirichletEig k := by field_simp [hρ.ne']
      rwa [hcancel] at hm
    calc dirichletEig k * Real.exp (-2 * dirichletEig k * ρ)
        ≤ (ρ⁻¹ * Real.exp (dirichletEig k * ρ)) * Real.exp (-2 * dirichletEig k * ρ) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = ρ⁻¹ * Real.exp (-dirichletEig k * ρ) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  let Ctot : ℝ := (∑ k ∈ Finset.range N_cut, dirichletEig k * ∫ ω, ‖Xc ω‖ ^ 2 ∂P) +
    sineBasis.spectralNormSq dirichletEig 1 u₀ +
    ∑' k : ℕ, dirichletEig k * Real.exp (-2 * dirichletEig k * ρ)
  have hae_Φc : ∀ᵐ ω ∂P, Tendsto (fun M_cut ↦ Φc M_cut ω) atTop (𝓝 (Dsq ω)) := by
    filter_upwards [ae_mem_goodBrownianEvent hB] with ω hω
    have hsm_ω := isSmoothDirichletState_spdeMildSol zero_lt_one le_rfl hδ γ hK hM hρ hu₀ hω T
    rw [show Dsq ω = sineBasis.spectralNormSq dirichletEig 1 (Xc ω) from
      integral_deriv_sineSeriesEval_sq hsm_ω, sineBasis.spectralNormSq_def]
    have hs := (sineBasis.inSpectralSpace_iff dirichletEig 1 (Xc ω)).mp (by simpa using hsm_ω 1)
    simpa only [Φc, Real.rpow_one] using hs.hasSum.tendsto_sum_nat
  have hDsq_meas : AEStronglyMeasurable Dsq P :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun M_cut ↦ (integrable_finset_sum' _ fun k _ ↦ (hmode_int_bd k).1).aestronglyMeasurable)
      hae_Φc
  have hsum_int : ∀ M_cut : ℕ,
      ∫ ω, Φc M_cut ω ∂P =
        ∑ k ∈ Finset.range M_cut, ∫ ω, dirichletEig k * (sineBasis.repr (Xc ω) k) ^ 2 ∂P := by
    intro M_cut
    induction M_cut with
    | zero => simp [Φc]
    | succ M_cut ih =>
      have h1_int := integrable_finset_sum' (Finset.range M_cut) fun k _ ↦ (hmode_int_bd k).1
      have h2_int := (hmode_int_bd M_cut).1
      have hcongr : ∀ ω, Φc (M_cut + 1) ω =
          Φc M_cut ω + dirichletEig M_cut * (sineBasis.repr (Xc ω) M_cut) ^ 2 := fun ω ↦ by
        dsimp only [Φc]; exact Finset.sum_range_succ _ M_cut
      rw [integral_congr_ae (Eventually.of_forall hcongr), integral_add h1_int h2_int, ih,
        Finset.sum_range_succ]
  exact (integrable_and_integral_le_of_ae_tendsto (B := fun _ ↦ Ctot) (b := Ctot)
    (fun M_cut ω ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (dirichletEig_nonneg k) (sq_nonneg _))
    (fun ω ↦ intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
    (fun M_cut ↦ integrable_finset_sum' _ fun k _ ↦ (hmode_int_bd k).1)
    hDsq_meas
    (fun M_cut ↦ by
      rw [hsum_int M_cut]
      refine (Finset.sum_le_sum fun k _ ↦ (hmode_int_bd k).2).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hs1 : ∑ k ∈ Finset.range M_cut,
          (if k < N_cut then dirichletEig k * ∫ ω, ‖Xc ω‖ ^ 2 ∂P else 0) ≤
          ∑ k ∈ Finset.range N_cut, dirichletEig k * ∫ ω, ‖Xc ω‖ ^ 2 ∂P := by
        rw [← Finset.sum_filter]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
          fun k _ _ ↦ mul_nonneg (dirichletEig_nonneg k) (integral_nonneg fun _ ↦ sq_nonneg _)
      have hs2 : ∑ k ∈ Finset.range M_cut,
          (dirichletEig k) ^ (1 : ℝ) * (sineBasis.repr u₀ k) ^ 2 ≤
          sineBasis.spectralNormSq dirichletEig 1 u₀ := by
        rw [sineBasis.spectralNormSq_def]
        exact ((sineBasis.inSpectralSpace_iff dirichletEig 1 u₀).mp (by simpa using hu₀ 1))
          |>.sum_le_tsum _ fun k _ ↦
            mul_nonneg (Real.rpow_nonneg (dirichletEig_nonneg k) _) (sq_nonneg _)
      have hs3 : ∑ k ∈ Finset.range M_cut, dirichletEig k * Real.exp (-2 * dirichletEig k * ρ) ≤
          ∑' k : ℕ, dirichletEig k * Real.exp (-2 * dirichletEig k * ρ) :=
        hs_q.sum_le_tsum _ fun k _ ↦ mul_nonneg (dirichletEig_nonneg k) (Real.exp_pos _).le
      dsimp [Ctot]; linarith)
    tendsto_const_nhds hae_Φc).1

private lemma exists_spde_mode_wiener_decomp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℕ → ℝ≥0 → Ω → ℝ} (hB : IsNormalCylindricalBrownian ℱ B P)
    {δ : ℝ} (hδ : 0 < δ) (γ : ℝ) {K M ρ : ℝ} (hK : 0 < K) (hM : M ≠ 0) (hρ : 0 < ρ)
    {u₀ : StateSpace} (hu₀ : IsSmoothDirichletState u₀) {T : ℝ≥0} (hT : 0 < T)
    {n : ℕ} (x : Fin n → ℝ) (m : ℕ) {hm : ℝ → ℝ} (hhm : ContDiff ℝ 1 hm) (hhm0 : hm 0 = 0)
    {ψLp : Lp ℝ 2 (timeMeasure T)}
    (hψLp_coe : ⇑ψLp =ᵐ[timeMeasure T] fun s : ℝ≥0 ↦
      deriv hm (s : ℝ) + ouModeDamping K M γ m * hm (s : ℝ)) :
    ∃ (U V : Ω → ℝ) (R : Ω → Fin n → ℝ) (vm vr : ℝ≥0) (c : ℝ),
      Measurable U ∧ Measurable V ∧ Measurable R ∧
      HasLaw U (gaussianReal 0 vm) P ∧ HasLaw V (gaussianReal 0 vr) P ∧
      IndepFun U V P ∧ IndepFun (fun ω ↦ (U ω, V ω)) R P ∧
      MemLp U 2 P ∧ MemLp V 2 P ∧ (∀ i : Fin n, MemLp (fun ω ↦ R ω i) 2 P) ∧
      c * (vm : ℝ) = hm (T : ℝ) ∧
      (fun ω i ↦ spdePointwise 1 δ γ K M ρ u₀ B T ω (x i)) =ᵐ[P]
        (fun ω i ↦ R ω i + (ouModeSigma ρ m * sineModeIterDeriv 0 m (x i)) * U ω) ∧
      ⇑((hB.isBrownianReal m).toIsPreBrownianReal.wienerIntegralL2 T ψLp) =ᵐ[P]
        fun ω ↦ c * U ω + V ω := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let α_m : ℝ := ouModeDamping K M γ m
  let σ_m : ℝ := ouModeSigma ρ m
  let hBm := hB.isBrownianReal m
  let hPBm := hBm.toIsPreBrownianReal
  let eFun : ℝ → ℝ := fun u ↦ Real.exp (-α_m * ((T : ℝ) - u))
  have he_cont : Continuous eFun := by unfold eFun; fun_prop
  let ψFun : ℝ → ℝ := fun u ↦ deriv hm u + α_m * hm u
  have hψFun_cont : Continuous ψFun :=
    (hhm.continuous_deriv le_rfl).add (continuous_const.mul hhm.continuous)
  have he_coe_cont : Continuous (fun s : ℝ≥0 ↦ eFun s) := he_cont.comp NNReal.continuous_coe
  let eLp : Lp ℝ 2 (timeMeasure T) :=
    (IsPreBrownianReal.memLp_continuous_timeMeasure T he_coe_cont).toLp (fun s : ℝ≥0 ↦ eFun s)
  have heLp_coe : ⇑eLp =ᵐ[timeMeasure T] fun s : ℝ≥0 ↦ eFun s :=
    (IsPreBrownianReal.memLp_continuous_timeMeasure T he_coe_cont).coeFn_toLp
  have heLp_norm_pos : 0 < ‖eLp‖ ^ 2 := by
    let δ₀ : ℝ := min 1 (Real.exp (-α_m * (T : ℝ)))
    have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one (Real.exp_pos _)
    have hae_Ioc : ∀ᵐ s ∂timeMeasure T, s ∈ Ioc 0 T := by
      rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc
    have hae_ge : ∀ᵐ s ∂timeMeasure T, δ₀ ^ 2 ≤ ⟪eLp s, eLp s⟫_ℝ := by
      filter_upwards [heLp_coe, hae_Ioc] with s hs hmem
      rw [RCLike.inner_apply, conj_trivial, hs, ← sq]
      have hge : δ₀ ≤ eFun s := by
        dsimp [δ₀, eFun]
        rcases le_or_gt 0 α_m with hα | hα
        · refine (min_le_right _ _).trans (Real.exp_le_exp.mpr ?_)
          nlinarith [s.coe_nonneg]
        · refine (min_le_left _ _).trans (Real.one_le_exp ?_)
          have hsT : (s : ℝ) ≤ T := by exact_mod_cast hmem.2
          nlinarith
      exact pow_le_pow_left₀ hδ₀_pos.le hge 2
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    calc 0 < (T : ℝ) * δ₀ ^ 2 := mul_pos (by exact_mod_cast hT) (sq_pos_of_pos hδ₀_pos)
      _ = ∫ _, δ₀ ^ 2 ∂timeMeasure T := by
          rw [integral_const, smul_eq_mul, measureReal_def, timeMeasure_univ, ENNReal.coe_toReal]
      _ ≤ ∫ s, ⟪eLp s, eLp s⟫_ℝ ∂timeMeasure T :=
          integral_mono_ae (integrable_const _) (L2.integrable_inner _ _) hae_ge
  have hinner_e_ψ : ⟪eLp, ψLp⟫_ℝ = hm (T : ℝ) := by
    have hmap : (timeMeasure T).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ioc (0 : ℝ) T) := by
      rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc,
        NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe,
        Measure.restrict_restrict measurableSet_Ici,
        inter_eq_right.mpr fun u (hu : u ∈ Ioc (0 : ℝ) T) ↦ mem_Ici.mpr hu.1.le]
    have hae_prod : (fun s : ℝ≥0 ↦ ⟪eLp s, ψLp s⟫_ℝ) =ᵐ[timeMeasure T]
        fun s : ℝ≥0 ↦ eFun (s : ℝ) * ψFun (s : ℝ) := by
      filter_upwards [heLp_coe, hψLp_coe] with s he hψs
      rw [RCLike.inner_apply, conj_trivial, he, hψs, mul_comm]
    rw [L2.inner_def, integral_congr_ae hae_prod]
    let g_int : ℝ → ℝ := fun u ↦ eFun u * ψFun u
    have hg_cont : Continuous g_int := he_cont.mul hψFun_cont
    have hint_eq : ∫ s : ℝ≥0, g_int (s : ℝ) ∂timeMeasure T = ∫ u in (0 : ℝ)..(T : ℝ), g_int u := by
      rw [intervalIntegral.integral_of_le T.coe_nonneg, ← hmap,
        integral_map NNReal.continuous_coe.measurable.aemeasurable
          (by rw [hmap]; exact hg_cont.integrableOn_Ioc.aestronglyMeasurable)]
    rw [hint_eq]
    have hftc_d : ∀ u ∈ uIcc (0 : ℝ) (T : ℝ),
        HasDerivAt (fun v : ℝ ↦ eFun v * hm v) (g_int u) u := fun u _ ↦ by
      have hde : HasDerivAt eFun (α_m * eFun u) u := by
        have hlin : HasDerivAt (fun v : ℝ ↦ -α_m * ((T : ℝ) - v)) α_m u := by
          simpa using (((hasDerivAt_id u).const_sub (T : ℝ)).const_mul (-α_m)).congr_deriv (by ring)
        simpa [eFun, mul_comm] using hlin.exp
      have hdm : HasDerivAt hm (deriv hm u) u := (hhm.differentiable one_ne_zero u).hasDerivAt
      exact (hde.mul hdm).congr_deriv (by dsimp [g_int, ψFun]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc_d (hg_cont.intervalIntegrable 0 T)]
    simp [eFun, hhm0]
  let c : ℝ := ⟪eLp, ψLp⟫_ℝ / ‖eLp‖ ^ 2
  let rLp : Lp ℝ 2 (timeMeasure T) := ψLp - c • eLp
  have horth : ⟪eLp, rLp⟫_ℝ = 0 := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    dsimp [c]; rw [div_mul_cancel₀ _ heLp_norm_pos.ne', sub_self]
  have hc_mul : c * ((‖eLp‖₊ ^ 2 : ℝ≥0) : ℝ) = hm (T : ℝ) := by
    rw [NNReal.coe_pow, coe_nnNorm]; dsimp [c]
    rw [div_mul_cancel₀ _ heLp_norm_pos.ne', hinner_e_ψ]
  obtain ⟨Φe, hΦe_meas, hΦe_ae⟩ :=
    exists_measurable_ae_eq_wienerIntegralL2 hPBm hT he_cont heLp_coe
  obtain ⟨Φψ, hΦψ_meas, hΦψ_ae⟩ :=
    exists_measurable_ae_eq_wienerIntegralL2 hPBm hT hψFun_cont hψLp_coe
  let U : Ω → ℝ := fun ω ↦ Φe (fun t ↦ B m t ω)
  let V : Ω → ℝ := fun ω ↦ Φψ (fun t ↦ B m t ω) - c * U ω
  have hV_ae : ⇑(hPBm.wienerIntegralL2 T rLp) =ᵐ[P] V := by
    have hlin : hPBm.wienerIntegralL2 T rLp =
        hPBm.wienerIntegralL2 T ψLp - c • hPBm.wienerIntegralL2 T eLp := by
      simp [rLp, map_sub, map_smul]
    rw [hlin]
    filter_upwards [
      Lp.coeFn_sub (hPBm.wienerIntegralL2 T ψLp) (c • hPBm.wienerIntegralL2 T eLp),
      Lp.coeFn_smul c (hPBm.wienerIntegralL2 T eLp), hΦψ_ae, hΦe_ae]
      with ω hsub hsmul hψ_ω he_ω
    rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hψ_ω, he_ω]
  have hB_path_meas : ∀ k : ℕ, Measurable (fun ω (t : ℝ≥0) ↦ B k t ω) := fun k ↦
    Measurable.of_eval fun t ↦
      ((hB.isCylindricalPreBrownian.stronglyAdapted k t).mono (ℱ.le t)).measurable
  let S₁ : Set ℕ := {m}
  let S₂ : Set ℕ := {k : ℕ | k ≠ m}
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ hk hne ↦ hne hk
  have hind_S12 : IndepFun (fun ω (k : S₁) ↦ fun t : ℝ≥0 ↦ B k.1 t ω)
      (fun ω (k : S₂) ↦ fun t : ℝ≥0 ↦ B k.1 t ω) P :=
    hB.iIndepFun.indepFun_set S₁ S₂ hdisj hB_path_meas
  let u0_k : ℕ → ℝ := fun k ↦ sineBasis.repr u₀ k
  let mean_m : ℝ := ornsteinUhlenbeckMean α_m 0 (T : ℝ) (u0_k m)
  let restApprox : ℕ → (S₂ → (ℝ≥0 → ℝ)) → (Fin n → ℝ) := fun N q i ↦
    mean_m * sineModeIterDeriv 0 m (x i) +
      ∑ k ∈ Finset.range N,
        if hk : k ≠ m then
          ouPathFunctionalVO (ouModeDamping K M γ k) (ouModeSigma ρ k)
            (u0_k k) T (q ⟨k, hk⟩) * sineModeIterDeriv 0 k (x i)
        else 0
  have hrestApprox_meas : ∀ N : ℕ, Measurable (restApprox N) := fun N ↦
    Measurable.of_eval fun i ↦ measurable_const.add <|
      Finset.measurable_sum _ fun k _ ↦ by
        by_cases hk : k ≠ m
        · have h1 : Measurable fun c : S₂ → (ℝ≥0 → ℝ) ↦
              ouPathFunctionalVO (ouModeDamping K M γ k) (ouModeSigma ρ k)
                (u0_k k) T (c ⟨k, hk⟩) * sineModeIterDeriv 0 k (x i) :=
            ((measurable_ouPathFunctionalVO _ _ _ T).comp
              (measurable_pi_apply (⟨k, hk⟩ : S₂))).mul measurable_const
          have heq : (fun c : S₂ → (ℝ≥0 → ℝ) ↦ if hk : k ≠ m then
              ouPathFunctionalVO (ouModeDamping K M γ k) (ouModeSigma ρ k)
                (u0_k k) T (c ⟨k, hk⟩) * sineModeIterDeriv 0 k (x i) else 0) =
              fun c ↦ ouPathFunctionalVO (ouModeDamping K M γ k) (ouModeSigma ρ k)
                (u0_k k) T (c ⟨k, hk⟩) * sineModeIterDeriv 0 k (x i) := by
            ext c; simp [hk]
          exact heq ▸ h1
        · simp [hk]
  let S_rest : Set (S₂ → (ℝ≥0 → ℝ)) := {q | CauchySeq fun N ↦ restApprox N q}
  have hS_rest_eq : S_rest = ⋂ k : ℕ, ⋃ M₀ : ℕ, ⋂ (i : ℕ) (_ : M₀ ≤ i) (j : ℕ) (_ : M₀ ≤ j),
      {q : S₂ → (ℝ≥0 → ℝ) | ‖restApprox i q - restApprox j q‖ < 1 / ((k : ℝ) + 1)} := by
    ext q
    simp only [S_rest, Metric.cauchySeq_iff, dist_eq_norm, mem_ofPred, mem_iInter, mem_iUnion]
    refine ⟨fun hc k ↦ hc (1 / ((k : ℝ) + 1)) (by positivity), fun hc ε hε ↦ ?_⟩
    obtain ⟨M₀, hM₀⟩ := hc (Nat.ceil ε⁻¹)
    refine ⟨M₀, fun i hi j hj ↦ (hM₀ i hi j hj).trans ?_⟩
    have hinv := inv_strictAnti₀ (inv_pos.mpr hε) ((Nat.le_ceil ε⁻¹).trans_lt (lt_add_one _))
    rwa [inv_inv, ← one_div] at hinv
  have hS_rest_meas : MeasurableSet S_rest := by
    rw [hS_rest_eq]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun M₀ ↦
      MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ measurableSet_lt
          (((hrestApprox_meas i).sub (hrestApprox_meas j)).norm) measurable_const
  let Ψrest : (S₂ → (ℝ≥0 → ℝ)) → (Fin n → ℝ) :=
    S_rest.indicator fun q ↦ limUnder atTop fun N ↦ restApprox N q
  have hΨrest_meas : Measurable Ψrest := (stronglyMeasurable_of_tendsto atTop
    (fun N ↦ ((hrestApprox_meas N).indicator hS_rest_meas).stronglyMeasurable)
    (tendsto_pi_nhds.mpr fun q ↦ by
      by_cases hq : q ∈ S_rest
      · simp only [Ψrest, Set.indicator_of_mem hq]; exact hq.tendsto_limUnder
      · simp only [Ψrest, Set.indicator_of_notMem hq]; exact tendsto_const_nhds)).measurable
  let R : Ω → Fin n → ℝ := fun ω ↦ Ψrest (fun k : S₂ ↦ fun t : ℝ≥0 ↦ B k.1 t ω)
  have hR_meas : Measurable R :=
    hΨrest_meas.comp (Measurable.of_eval fun k ↦ hB_path_meas k.1)
  have hU_meas : Measurable U := hΦe_meas.comp (hB_path_meas m)
  have hV_meas : Measurable V :=
    (hΦψ_meas.comp (hB_path_meas m)).sub (measurable_const.mul hU_meas)
  let a : Fin n → ℝ := fun i ↦ σ_m * sineModeIterDeriv 0 m (x i)
  let X : Ω → Fin n → ℝ := fun ω i ↦ spdePointwise 1 δ γ K M ρ u₀ B T ω (x i)
  have hX_ae_decomp : X =ᵐ[P] fun ω i ↦ R ω i + a i * U ω := by
    have hou_ae := hBm.ornsteinUhlenbeckPathwise_ae_eq_wienerIntegralL2 α_m 0 σ_m
      (sineBasis.repr u₀ m) T heLp_coe
    filter_upwards [ae_mem_goodBrownianEvent hB,
      ae_all_iff.mpr fun k : ℕ ↦ (hB.isBrownianReal k).cont, hou_ae, hΦe_ae]
      with ω hω hc_ω hou hUω
    ext i
    have hsm_ω := isSmoothDirichletState_spdeMildSol zero_lt_one le_rfl hδ γ hK hM hρ hu₀ hω T
    have hs_abs : Summable fun k : ℕ ↦
        |sineBasis.repr (spdeMildSol 1 δ γ K M ρ u₀ B T ω) k * sineModeIterDeriv 0 k (x i)| := by
      have hs0 := (summable_and_tsum_abs_repr_mul_pow_le 0 (hsm_ω 1)).1
      simp only [pow_zero, mul_one] at hs0
      refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
        (hs0.mul_left (Real.sqrt 2))
      rw [abs_mul]
      calc |sineBasis.repr (spdeMildSol 1 δ γ K M ρ u₀ B T ω) k| * |sineModeIterDeriv 0 k (x i)|
          ≤ |sineBasis.repr (spdeMildSol 1 δ γ K M ρ u₀ B T ω) k| * (Real.sqrt 2 * 1) :=
            mul_le_mul_of_nonneg_left (by simpa using abs_sineModeIterDeriv_le 0 k (x i))
              (abs_nonneg _)
        _ = _ := by ring
    let qω : S₂ → (ℝ≥0 → ℝ) := fun k t ↦ B k.1 t ω
    have hrest_tend : Tendsto (fun N ↦ restApprox N qω) atTop
        (𝓝 (fun j ↦ mean_m * sineModeIterDeriv 0 m (x j) +
          ∑' k : ℕ, (if k = m then 0 else
            sineBasis.repr (spdeMildSol 1 δ γ K M ρ u₀ B T ω) k *
              sineModeIterDeriv 0 k (x j)))) := by
      refine tendsto_pi_nhds.mpr fun j ↦ tendsto_const_nhds.add ?_
      have hs_j : Summable fun k : ℕ ↦ if k = m then 0 else
          sineBasis.repr (spdeMildSol 1 δ γ K M ρ u₀ B T ω) k * sineModeIterDeriv 0 k (x j) := by
        have hs0 := (summable_and_tsum_abs_repr_mul_pow_le 0 (hsm_ω 1)).1
        simp only [pow_zero, mul_one] at hs0
        refine Summable.of_norm_bounded (hs0.mul_left (Real.sqrt 2)) fun k ↦ ?_
        by_cases hkm : k = m
        · simp [hkm]
        · simp only [hkm, ↓reduceIte, Real.norm_eq_abs, abs_mul]
          calc |sineBasis.repr (spdeMildSol 1 δ γ K M ρ u₀ B T ω) k| *
                |sineModeIterDeriv 0 k (x j)|
              ≤ |sineBasis.repr (spdeMildSol 1 δ γ K M ρ u₀ B T ω) k| * (Real.sqrt 2 * 1) :=
                mul_le_mul_of_nonneg_left (by simpa using abs_sineModeIterDeriv_le 0 k (x j))
                  (abs_nonneg _)
            _ = _ := by ring
      refine hs_j.hasSum.tendsto_sum_nat.congr fun N ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hkm : k = m
      · simp [hkm]
      · simp only [hkm, ↓reduceIte, ne_eq, not_false_eq_true, ↓reduceDIte, qω]
        rw [ouPathFunctionalVO_eq_of_continuous _ _ _ T (hc_ω k),
          repr_spdeMildSol_one hδ γ hK.le M hρ u₀ hω T k]
        rfl
    have hRω : R ω = fun j ↦ mean_m * sineModeIterDeriv 0 m (x j) +
        ∑' k : ℕ, (if k = m then 0 else
          sineBasis.repr (spdeMildSol 1 δ γ K M ρ u₀ B T ω) k *
            sineModeIterDeriv 0 k (x j)) := by
      dsimp [R, Ψrest]
      rw [Set.indicator_of_mem hrest_tend.cauchySeq]
      exact hrest_tend.limUnder_eq
    have hsplit_tsum : sineSeriesEval (spdeMildSol 1 δ γ K M ρ u₀ B T ω) (x i) =
        sineBasis.repr (spdeMildSol 1 δ γ K M ρ u₀ B T ω) m * sineModeIterDeriv 0 m (x i) +
          ∑' k : ℕ, (if k = m then 0 else
            sineBasis.repr (spdeMildSol 1 δ γ K M ρ u₀ B T ω) k *
              sineModeIterDeriv 0 k (x i)) := by
      have hs1 : Summable fun k : ℕ ↦ if k = m then
          sineBasis.repr (spdeMildSol 1 δ γ K M ρ u₀ B T ω) m *
            sineModeIterDeriv 0 m (x i) else 0 :=
        summable_of_ne_finset_zero (s := {m}) fun k hk ↦ by
          have hkm : k ≠ m := fun h ↦ hk (Finset.mem_singleton.mpr h)
          simp [hkm]
      have hs2 : Summable fun k : ℕ ↦ if k = m then 0 else
          sineBasis.repr (spdeMildSol 1 δ γ K M ρ u₀ B T ω) k * sineModeIterDeriv 0 k (x i) :=
        Summable.of_norm_bounded hs_abs fun k ↦ by
          by_cases hkm : k = m
          · simp only [hkm, ↓reduceIte, norm_zero]; exact abs_nonneg _
          · simp [hkm]
      have h0_eval := (contDiff_and_iterate_deriv_sineSeriesEval hsm_ω).2 0 (x i)
      simp only [Function.iterate_zero, id_eq] at h0_eval
      rw [h0_eval, ← tsum_ite_eq m (fun _ ↦ sineBasis.repr (spdeMildSol 1 δ γ K M ρ u₀ B T ω) m *
        sineModeIterDeriv 0 m (x i)), ← hs1.tsum_add hs2]
      refine tsum_congr fun k ↦ ?_
      by_cases hkm : k = m
      · subst hkm; simp
      · simp [hkm]
    have hrm := repr_spdeMildSol_one hδ γ hK.le M hρ u₀ hω T m
    change sineSeriesEval (spdeMildSol 1 δ γ K M ρ u₀ B T ω) (x i) = R ω i + a i * U ω
    rw [hsplit_tsum, congr_fun hRω i, hrm, hou, hUω]
    dsimp [mean_m, a, α_m, σ_m]; ring
  have hX_memLp2 : ∀ i : Fin n, MemLp (fun ω ↦ X ω i) 2 P := fun i ↦ by
    let Dsq : Ω → ℝ := fun ω ↦
      ∫ y in (0 : ℝ)..1, (deriv (spdePointwise 1 δ γ K M ρ u₀ B T ω) y) ^ 2
    have hDsq_int := integrable_deriv_spdePointwise_sq_one_gen hB hδ γ hK hM hρ hu₀ T
    let Sinv : ℝ := ∑' k : ℕ, (dirichletEig k)⁻¹
    have hXi_meas : AEStronglyMeasurable (fun ω ↦ R ω i + a i * U ω) P :=
      ((measurable_pi_apply i).comp hR_meas |>.add
        (measurable_const.mul hU_meas)).aestronglyMeasurable
    have hae_sq : ∀ᵐ ω ∂P, (R ω i + a i * U ω) ^ 2 ≤ 2 * Sinv * Dsq ω := by
      filter_upwards [ae_mem_goodBrownianEvent hB, hX_ae_decomp] with ω hω hXω
      have hsm_ω := isSmoothDirichletState_spdeMildSol zero_lt_one le_rfl hδ γ hK hM hρ hu₀ hω T
      rw [← congr_fun hXω i]
      change (sineSeriesEval (spdeMildSol 1 δ γ K M ρ u₀ B T ω) (x i)) ^ 2 ≤
        2 * Sinv * ∫ y in (0 : ℝ)..1,
          (deriv (sineSeriesEval (spdeMildSol 1 δ γ K M ρ u₀ B T ω)) y) ^ 2
      rw [integral_deriv_sineSeriesEval_sq hsm_ω]
      obtain ⟨hs0, hts0⟩ := summable_and_tsum_abs_repr_mul_pow_le 0 (hsm_ω 1)
      simp only [pow_zero, mul_one, zero_add, Nat.cast_one] at hs0 hts0
      have habs : |sineSeriesEval (spdeMildSol 1 δ γ K M ρ u₀ B T ω) (x i)| ≤
          Real.sqrt 2 * ∑' k : ℕ, |sineBasis.repr (spdeMildSol 1 δ γ K M ρ u₀ B T ω) k| := by
        have hs_term : Summable fun k : ℕ ↦
            sineBasis.repr (spdeMildSol 1 δ γ K M ρ u₀ B T ω) k *
              sineModeIterDeriv 0 k (x i) :=
          Summable.of_norm_bounded (hs0.mul_left (Real.sqrt 2)) fun k ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            calc |sineBasis.repr (spdeMildSol 1 δ γ K M ρ u₀ B T ω) k| *
                  |sineModeIterDeriv 0 k (x i)|
                ≤ |sineBasis.repr (spdeMildSol 1 δ γ K M ρ u₀ B T ω) k| * (Real.sqrt 2 * 1) :=
                  mul_le_mul_of_nonneg_left (by simpa using abs_sineModeIterDeriv_le 0 k (x i))
                    (abs_nonneg _)
              _ = _ := by ring
        have h0_eval := (contDiff_and_iterate_deriv_sineSeriesEval hsm_ω).2 0 (x i)
        simp only [Function.iterate_zero, id_eq] at h0_eval
        rw [h0_eval, ← Real.norm_eq_abs, ← tsum_mul_left]
        refine (norm_tsum_le_tsum_norm hs_term.norm).trans
          (hs_term.norm.tsum_le_tsum (fun k ↦ ?_) (hs0.mul_left (Real.sqrt 2)))
        rw [Real.norm_eq_abs, abs_mul]
        calc |sineBasis.repr (spdeMildSol 1 δ γ K M ρ u₀ B T ω) k| *
              |sineModeIterDeriv 0 k (x i)|
            ≤ |sineBasis.repr (spdeMildSol 1 δ γ K M ρ u₀ B T ω) k| * (Real.sqrt 2 * 1) :=
              mul_le_mul_of_nonneg_left (by simpa using abs_sineModeIterDeriv_le 0 k (x i))
                (abs_nonneg _)
          _ = _ := by ring
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs, mul_pow, Real.sq_sqrt zero_le_two] at hsq
      rw [mul_assoc]
      exact hsq.trans (mul_le_mul_of_nonneg_left hts0 zero_le_two)
    refine (memLp_two_iff_integrable_sq hXi_meas).mpr ?_ |>.ae_eq
      (hX_ae_decomp.symm.mono fun ω hω ↦ congr_fun hω i)
    exact (hDsq_int.const_mul (2 * Sinv)).mono' (hXi_meas.pow 2)
      (hae_sq.mono fun ω hω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hω)
  have hU_memLp2 : MemLp U 2 P := (Lp.memLp (hPBm.wienerIntegralL2 T eLp)).ae_eq hΦe_ae
  have hV_memLp2 : MemLp V 2 P := (Lp.memLp (hPBm.wienerIntegralL2 T rLp)).ae_eq hV_ae
  refine ⟨U, V, R, ‖eLp‖₊ ^ 2, ‖rLp‖₊ ^ 2, c, hU_meas, hV_meas, hR_meas,
    (hPBm.hasLaw_wienerIntegralL2 T eLp).congr hΦe_ae.symm,
    (hPBm.hasLaw_wienerIntegralL2 T rLp).congr hV_ae.symm,
    ((hPBm.indepFun_wienerIntegralL2_iff T eLp rLp).mpr horth).congr hΦe_ae hV_ae,
    ?_, hU_memLp2, hV_memLp2, fun i ↦ ?_, hc_mul, hX_ae_decomp,
    hΦψ_ae.mono fun ω hω ↦ by rw [hω]; dsimp [U, V]; ring⟩
  · let mS₁ : S₁ := ⟨m, rfl⟩
    let φ₁ : (S₁ → (ℝ≥0 → ℝ)) → ℝ × ℝ := fun p ↦
      (Φe (p mS₁), Φψ (p mS₁) - c * Φe (p mS₁))
    have hφ₁_meas : Measurable φ₁ :=
      (hΦe_meas.comp (measurable_pi_apply mS₁)).prodMk
        ((hΦψ_meas.comp (measurable_pi_apply mS₁)).sub
          (measurable_const.mul (hΦe_meas.comp (measurable_pi_apply mS₁))))
    exact hind_S12.comp hφ₁_meas hΨrest_meas
  · have hdiff : MemLp (fun ω ↦ X ω i - a i * U ω) 2 P :=
      (hX_memLp2 i).sub (hU_memLp2.const_mul (a i))
    exact hdiff.ae_eq (hX_ae_decomp.mono fun ω hω ↦ by rw [congr_fun hω i]; ring)

/-- **Theorem 4.4 (`\label{thm:4.3}`, `tex:851-896`, exact linear `ε = 1` case)**:
at `ε = 1`, for every `C¹` cylindrical function `f` with bounded first partials and every tangent
mode `tangentMode m hm` (`hm ∈ C¹`, `hm 0 = 0`), the pull-back kernel `k_m` lies in `\mathcal{H}_ρ`
deterministically and satisfies
`E[D_h F(X)] = E[F(X) * ((1 / √2) exp(λ_m ρ) ∫₀^T (h'_m(s) + α_m h_m(s)) dB_m(s))]`. -/
theorem integration_by_parts_spde_one {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℕ → ℝ≥0 → Ω → ℝ} (hB : IsNormalCylindricalBrownian ℱ B P)
    {δ : ℝ} (hδ : 0 < δ) (γ : ℝ) {K M ρ : ℝ} (hK : 0 < K) (hM : M ≠ 0) (hρ : 0 < ρ)
    {u₀ : StateSpace} (hu₀ : IsSmoothDirichletState u₀) (T : ℝ≥0) {n : ℕ} (x : Fin n → ℝ)
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (hf_bd : ∃ C, ∀ i z, |cylPartialDeriv f i z| ≤ C)
    (m : ℕ) {hm : ℝ → ℝ} (hhm : ContDiff ℝ 1 hm) (hhm0 : hm 0 = 0) :
    let X : Ω → Fin n → ℝ := fun ω i ↦ spdePointwise 1 δ γ K M ρ u₀ B T ω (x i)
    let ψ : ℝ≥0 → ℝ := fun s ↦ deriv hm (s : ℝ) + ouModeDamping K M γ m * hm (s : ℝ)
    have hψ_cont : Continuous ψ :=
      ((hhm.continuous_deriv le_rfl).comp NNReal.continuous_coe).add
        (continuous_const.mul (hhm.continuous.comp NNReal.continuous_coe))
    let ψLp : Lp ℝ 2 (timeMeasure T) :=
      (IsPreBrownianReal.memLp_continuous_timeMeasure T hψ_cont).toLp ψ
    let Wψ : Ω → ℝ := fun ω ↦
      (1 / Real.sqrt 2) * Real.exp (dirichletEig m * ρ) *
        (hB.isBrownianReal m).toIsPreBrownianReal.wienerIntegralL2 T ψLp ω
    Integrable (fun ω ↦ ∑ i : Fin n, cylPartialDeriv f i (X ω) * tangentMode m hm T (x i)) P ∧
      Integrable (fun ω ↦ f (X ω) * Wψ ω) P ∧
      (∫ ω, (∑ i : Fin n, cylPartialDeriv f i (X ω) * tangentMode m hm T (x i)) ∂P =
        ∫ ω, f (X ω) * Wψ ω ∂P) := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  intro X ψ hψ_cont ψLp Wψ
  obtain ⟨C₀, hC₀⟩ := hf_bd
  let C : ℝ := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right C₀ 0
  have hbd : ∀ i z, |cylPartialDeriv f i z| ≤ C := fun i z ↦ (hC₀ i z).trans (le_max_left C₀ 0)
  have hf_diff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hcyl_cont : ∀ i : Fin n, Continuous (cylPartialDeriv f i) := fun i ↦ by
    rw [show cylPartialDeriv f i = fun z ↦ fderiv ℝ f z (Pi.single i 1) from
      funext fun z ↦ cylPartialDeriv_apply f i z]
    exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous).comp
      (hf.continuous_fderiv one_ne_zero)
  rcases eq_or_ne T 0 with rfl | hT_ne
  · have hW0 : Wψ =ᵐ[P] 0 := by
      have hz := (hB.isBrownianReal m).toIsPreBrownianReal.wienerIntegralL2_zero ψLp
      filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω
      dsimp [Wψ]; rw [hz, hω, Pi.zero_apply, mul_zero]
    have hlhs0 : (fun ω ↦
        ∑ i : Fin n, cylPartialDeriv f i (X ω) * tangentMode m hm 0 (x i)) = 0 := by
      ext ω; simp [hhm0]
    have hrhs0 : (fun ω ↦ f (X ω) * Wψ ω) =ᵐ[P] 0 :=
      hW0.mono fun ω hω ↦ by dsimp only [Pi.zero_apply] at hω ⊢; rw [hω, mul_zero]
    refine ⟨by rw [hlhs0]; exact integrable_zero _ _ _,
      (integrable_zero _ _ _).congr hrhs0.symm, ?_⟩
    rw [integral_congr_ae (Eventually.of_forall fun ω ↦ congr_fun hlhs0 ω),
      integral_congr_ae hrhs0]
  obtain ⟨U, V, R, vm, vr, c, hU_meas, hV_meas, hR_meas, hU_law, hV_law, hind_UV, hind_UV_R,
    hU_memLp2, hV_memLp2, hR_memLp2, hc_mul, hX_ae_decomp, hψ_ae_UV⟩ :=
    exists_spde_mode_wiener_decomp hB hδ γ hK hM hρ hu₀ (pos_iff_ne_zero.mpr hT_ne) x m hhm hhm0
      ((IsPreBrownianReal.memLp_continuous_timeMeasure T hψ_cont).coeFn_toLp)
  let a : Fin n → ℝ := fun i ↦ ouModeSigma ρ m * sineModeIterDeriv 0 m (x i)
  let X' : Ω → Fin n → ℝ := fun ω i ↦ R ω i + a i * U ω
  have hX'_meas : Measurable X' :=
    hR_meas.add (Measurable.of_eval fun i ↦ measurable_const.mul hU_meas)
  have hfX'_meas : Measurable (fun ω ↦ f (X' ω)) := hf.continuous.measurable.comp hX'_meas
  have hfX'_memLp2 : MemLp (fun ω ↦ f (X' ω)) 2 P := by
    have hdom_mem : MemLp (fun ω ↦ |f 0| + C * ∑ i : Fin n, |X' ω i|) 2 P :=
      (memLp_const |f 0|).add <|
        (memLp_finset_sum' Finset.univ fun i _ ↦
          ((hR_memLp2 i).add (hU_memLp2.const_mul (a i))).abs).const_mul C
    refine (memLp_two_iff_integrable_sq hfX'_meas.aestronglyMeasurable).mpr ?_
    refine hdom_mem.integrable_sq.mono'
      (hfX'_meas.aestronglyMeasurable.pow 2)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have hlip := abs_f_sub_le_sum_cylPartialDeriv hf_diff hC_nn hbd (X' ω) 0
    have htri := abs_sub_abs_le_abs_sub (f (X' ω)) (f 0)
    simp only [Pi.zero_apply, sub_zero] at hlip
    linarith
  have hlhs_int' : Integrable
      (fun ω ↦ ∑ i : Fin n, cylPartialDeriv f i (X' ω) * tangentMode m hm T (x i)) P := by
    refine integrable_finset_sum' Finset.univ fun i _ ↦ ?_
    refine (integrable_const (C * |tangentMode m hm T (x i)|)).mono'
      ((((hcyl_cont i).measurable.comp hX'_meas)).mul measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hbd i _) (abs_nonneg _)
  have hlhs_ae : (fun ω ↦ ∑ i : Fin n, cylPartialDeriv f i (X ω) * tangentMode m hm T (x i)) =ᵐ[P]
      fun ω ↦ ∑ i : Fin n, cylPartialDeriv f i (X' ω) * tangentMode m hm T (x i) :=
    hX_ae_decomp.mono fun ω hω ↦ by
      have hXω : X ω = X' ω := hω
      change (∑ i : Fin n, cylPartialDeriv f i (X ω) * tangentMode m hm T (x i)) =
        ∑ i : Fin n, cylPartialDeriv f i (X' ω) * tangentMode m hm T (x i)
      rw [hXω]
  let k_const : ℝ := (1 / Real.sqrt 2) * Real.exp (dirichletEig m * ρ)
  have hWψ_ae : Wψ =ᵐ[P] fun ω ↦ k_const * (c * U ω + V ω) :=
    hψ_ae_UV.mono fun ω hω ↦ by dsimp [Wψ, k_const]; rw [hω]
  have hrhs_int' : Integrable (fun ω ↦ f (X' ω) * (k_const * (c * U ω + V ω))) P :=
    hfX'_memLp2.integrable_mul ((hU_memLp2.const_mul c |>.add hV_memLp2).const_mul k_const)
  have hrhs_ae : (fun ω ↦ f (X ω) * Wψ ω) =ᵐ[P]
      fun ω ↦ f (X' ω) * (k_const * (c * U ω + V ω)) := by
    filter_upwards [hX_ae_decomp, hWψ_ae] with ω h1 h2
    have hXω : X ω = X' ω := h1
    change f (X ω) * Wψ ω = f (X' ω) * (k_const * (c * U ω + V ω))
    rw [hXω, h2]
  refine ⟨hlhs_int'.congr hlhs_ae.symm, hrhs_int'.congr hrhs_ae.symm, ?_⟩
  rw [integral_congr_ae hlhs_ae, integral_congr_ae hrhs_ae]
  let μU : Measure ℝ := gaussianReal 0 vm
  let μV : Measure ℝ := gaussianReal 0 vr
  let μR : Measure (Fin n → ℝ) := P.map R
  have hμR_prob : IsProbabilityMeasure μR :=
    ⟨by rw [Measure.map_apply hR_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hmap_UV : P.map (fun ω ↦ (U ω, V ω)) = μU.prod μV := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hU_meas.aemeasurable hV_meas.aemeasurable).mp
      hind_UV, hU_law.map_eq, hV_law.map_eq]
  have hmap_UVR : P.map (fun ω ↦ ((U ω, V ω), R ω)) = (μU.prod μV).prod μR := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hU_meas.prodMk hV_meas).aemeasurable
      hR_meas.aemeasurable).mp hind_UV_R, hmap_UV]
  have hmap_UR : P.map (fun ω ↦ (U ω, R ω)) = μU.prod μR := by
    have hind_U_R : IndepFun U R P := hind_UV_R.comp measurable_fst measurable_id
    rw [(indepFun_iff_map_prod_eq_prod_map_map hU_meas.aemeasurable hR_meas.aemeasurable).mp
      hind_U_R, hU_law.map_eq]
  let Φ_rhs : (ℝ × ℝ) × (Fin n → ℝ) → ℝ := fun p ↦
    f (fun i ↦ p.2 i + a i * p.1.1) * (k_const * (c * p.1.1 + p.1.2))
  have hΦ_rhs_meas : Measurable Φ_rhs :=
    (hf.continuous.measurable.comp (Measurable.of_eval fun i ↦
      ((measurable_pi_apply i).comp measurable_snd).add
        (measurable_const.mul (measurable_fst.comp measurable_fst)))).mul
      (measurable_const.mul ((measurable_const.mul (measurable_fst.comp measurable_fst)).add
        (measurable_snd.comp measurable_fst)))
  have hΦ_rhs_int : Integrable Φ_rhs ((μU.prod μV).prod μR) := by
    rw [← hmap_UVR]
    exact (integrable_map_measure hΦ_rhs_meas.aestronglyMeasurable
      ((hU_meas.prodMk hV_meas).prodMk hR_meas).aemeasurable).mpr hrhs_int'
  let Φ_lhs : ℝ × (Fin n → ℝ) → ℝ := fun p ↦
    ∑ i : Fin n, cylPartialDeriv f i (fun j ↦ p.2 j + a j * p.1) * tangentMode m hm T (x i)
  have hΦ_lhs_meas : Measurable Φ_lhs :=
    Finset.measurable_sum _ fun i _ ↦
      ((((hcyl_cont i).measurable.comp (Measurable.of_eval fun j ↦
        ((measurable_pi_apply j).comp measurable_snd).add
          (measurable_const.mul measurable_fst)))).mul measurable_const)
  have hΦ_lhs_int : Integrable Φ_lhs (μU.prod μR) := by
    rw [← hmap_UR]
    exact (integrable_map_measure hΦ_lhs_meas.aestronglyMeasurable
      (hU_meas.prodMk hR_meas).aemeasurable).mpr hlhs_int'
  have hrhs_map : ∫ ω, f (X' ω) * (k_const * (c * U ω + V ω)) ∂P =
      ∫ p, Φ_rhs p ∂((μU.prod μV).prod μR) := by
    rw [← hmap_UVR, integral_map ((hU_meas.prodMk hV_meas).prodMk hR_meas).aemeasurable
      hΦ_rhs_meas.aestronglyMeasurable]
  have hlhs_map : ∫ ω, (∑ i : Fin n, cylPartialDeriv f i (X' ω) * tangentMode m hm T (x i)) ∂P =
      ∫ p, Φ_lhs p ∂(μU.prod μR) := by
    rw [← hmap_UR, integral_map (hU_meas.prodMk hR_meas).aemeasurable
      hΦ_lhs_meas.aestronglyMeasurable]
  have hrhs_fub : ∫ p, Φ_rhs p ∂((μU.prod μV).prod μR) =
      ∫ r, (∫ q : ℝ × ℝ, Φ_rhs (q, r) ∂(μU.prod μV)) ∂μR := by
    rw [integral_prod _ hΦ_rhs_int, integral_integral_swap hΦ_rhs_int]
  have hlhs_fub : ∫ p, Φ_lhs p ∂(μU.prod μR) =
      ∫ r, (∫ u : ℝ, Φ_lhs (u, r) ∂μU) ∂μR := by
    rw [integral_prod _ hΦ_lhs_int, integral_integral_swap hΦ_lhs_int]
  rw [hlhs_map, hlhs_fub, hrhs_map, hrhs_fub]
  refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
  dsimp only
  let gr : ℝ → ℝ := fun u ↦ f (fun i ↦ r i + a i * u)
  have hgr_hd : ∀ u : ℝ, HasDerivAt gr
      (∑ i : Fin n, cylPartialDeriv f i (fun j ↦ r j + a j * u) * a i) u := fun u ↦ by
    let pu : Fin n → ℝ := fun j ↦ r j + a j * u
    have hcurve : HasDerivAt (fun s : ℝ ↦ fun i : Fin n ↦ r i + a i * s) a u :=
      hasDerivAt_pi.mpr fun i ↦ by
        simpa using ((hasDerivAt_id u).const_mul (a i)).const_add (r i)
    have hc := (hf_diff pu).hasFDerivAt.comp_hasDerivAt u hcurve
    have hv : a = ∑ i : Fin n, a i • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    refine hc.congr_deriv ?_
    conv_lhs => rw [hv, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, cylPartialDeriv_apply, mul_comm]
  have hgr_diff : Differentiable ℝ gr := fun u ↦ (hgr_hd u).differentiableAt
  have hgr_deriv : deriv gr = fun u ↦
      ∑ i : Fin n, cylPartialDeriv f i (fun j ↦ r j + a j * u) * a i :=
    funext fun u ↦ (hgr_hd u).deriv
  let Ca : ℝ := C * ∑ i : Fin n, |a i|
  have hgr_lin_bd : ∀ u : ℝ, |gr u| ≤ |f r| + Ca * |u| := fun u ↦ by
    have hlip := abs_f_sub_le_sum_cylPartialDeriv hf_diff hC_nn hbd (fun i ↦ r i + a i * u) r
    have hsum_eq : C * ∑ i : Fin n, |r i + a i * u - r i| = Ca * |u| := by
      dsimp [Ca]; rw [Finset.mul_sum, mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [add_sub_cancel_left, abs_mul]
    rw [hsum_eq] at hlip
    linarith [abs_sub_abs_le_abs_sub (gr u) (f r)]
  have hu1_int : Integrable (fun u : ℝ ↦ |u|) μU := integrable_abs_gaussianReal 0 vm
  have hu2_int : Integrable (fun u : ℝ ↦ u ^ 2) μU :=
    (memLp_id_gaussianReal' (μ := 0) (v := vm) 2 (by norm_num)).integrable_sq
  have hgr_int : Integrable gr μU :=
    ((integrable_const |f r|).add (hu1_int.const_mul Ca)).mono'
      hgr_diff.continuous.aestronglyMeasurable
      (Eventually.of_forall fun u ↦ by rw [Real.norm_eq_abs]; exact hgr_lin_bd u)
  have hu_gr_int : Integrable (fun u : ℝ ↦ (u - 0) * gr u) μU :=
    ((hu1_int.const_mul |f r|).add (hu2_int.const_mul Ca)).mono'
      ((continuous_id.sub continuous_const).mul hgr_diff.continuous).aestronglyMeasurable
      (Eventually.of_forall fun u ↦ by
        rw [sub_zero, Real.norm_eq_abs, abs_mul]
        calc |u| * |gr u| ≤ |u| * (|f r| + Ca * |u|) :=
              mul_le_mul_of_nonneg_left (hgr_lin_bd u) (abs_nonneg u)
          _ = |f r| * |u| + Ca * u ^ 2 := by rw [← sq_abs u]; ring)
  have hdgr_int : Integrable (deriv gr) μU := by
    rw [hgr_deriv]
    refine (integrable_const Ca).mono'
      (Continuous.aestronglyMeasurable <| by fun_prop)
      (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    dsimp [Ca]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hbd i _) (abs_nonneg _)
  have hslice_eq : (fun q : ℝ × ℝ ↦ Φ_rhs (q, r)) =
      fun q ↦ ((k_const * c) * ((q.1 - 0) * gr q.1)) * (1 : ℝ) +
        (k_const * gr q.1) * q.2 := by
    ext q; dsimp [Φ_rhs, gr]; ring
  have hp1_int : Integrable
      (fun q : ℝ × ℝ ↦ ((k_const * c) * ((q.1 - 0) * gr q.1)) * (1 : ℝ)) (μU.prod μV) :=
    (hu_gr_int.const_mul (k_const * c)).mul_prod (integrable_const 1)
  have hp2_int : Integrable
      (fun q : ℝ × ℝ ↦ (k_const * gr q.1) * q.2) (μU.prod μV) :=
    (hgr_int.const_mul k_const).mul_prod
      ((memLp_id_gaussianReal' (μ := 0) (v := vr) 1 ENNReal.one_ne_top).integrable le_rfl)
  rw [show (∫ q : ℝ × ℝ, Φ_rhs (q, r) ∂(μU.prod μV)) =
      ∫ q : ℝ × ℝ, (((k_const * c) * ((q.1 - 0) * gr q.1)) * (1 : ℝ) +
        (k_const * gr q.1) * q.2) ∂(μU.prod μV) from by rw [← hslice_eq],
    integral_add hp1_int hp2_int,
    integral_prod_mul (fun u ↦ (k_const * c) * ((u - 0) * gr u)) (fun _ ↦ (1 : ℝ)),
    integral_prod_mul (fun u ↦ k_const * gr u) (fun v ↦ v),
    integral_id_gaussianReal, mul_zero, add_zero, integral_const, probReal_univ,
    smul_eq_mul, mul_one, integral_const_mul,
    integral_sub_mul_eq_mul_integral_deriv_gaussianReal 0 vm gr hgr_diff hu_gr_int hdgr_int]
  have hcm : (k_const * c) * ((vm : ℝ) * ∫ u, deriv gr u ∂μU) =
      ∫ u, (k_const * hm (T : ℝ) * deriv gr u) ∂μU := by
    have h1 : (k_const * c) * (vm : ℝ) = k_const * hm (T : ℝ) := by
      linarith [congrArg (k_const * ·) hc_mul]
    rw [← mul_assoc, h1, ← integral_const_mul]
  rw [hcm, mul_one]
  refine (integral_congr_ae (Eventually.of_forall fun u ↦ ?_)).symm
  rw [hgr_deriv]
  dsimp [Φ_lhs, k_const, a]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [ouModeSigma_apply, sineModeIterDeriv_zero, tangentMode_apply]
  have hexp : Real.exp (dirichletEig m * ρ) * Real.exp (-dirichletEig m * ρ) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hsq2 : (1 / Real.sqrt 2) * Real.sqrt 2 = 1 :=
    one_div_mul_cancel (Real.sqrt_pos.mpr two_pos).ne'
  calc (1 / Real.sqrt 2 * Real.exp (dirichletEig m * ρ) * hm (T : ℝ)) *
        (cylPartialDeriv f i (fun j ↦ r j +
            Real.exp (-dirichletEig m * ρ) *
              (Real.sqrt 2 * Real.sin (((m : ℝ) + 1) * π * x j)) * u) *
          (Real.exp (-dirichletEig m * ρ) *
            (Real.sqrt 2 * Real.sin (((m : ℝ) + 1) * π * x i))))
      = cylPartialDeriv f i (fun j ↦ r j +
            Real.exp (-dirichletEig m * ρ) *
              (Real.sqrt 2 * Real.sin (((m : ℝ) + 1) * π * x j)) * u) *
          (Real.sin (((m : ℝ) + 1) * π * x i) * hm (T : ℝ)) *
          ((Real.exp (dirichletEig m * ρ) * Real.exp (-dirichletEig m * ρ)) *
            ((1 / Real.sqrt 2) * Real.sqrt 2)) := by ring
    _ = _ := by rw [hexp, hsq2, one_mul, mul_one]

end

end Papers.arxiv_2510_01950
