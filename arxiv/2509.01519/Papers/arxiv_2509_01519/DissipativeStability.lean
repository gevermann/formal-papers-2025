module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Yang, Jian Wang, "Weak irreducibility
   of stochastic delay differential equation driven by pure jump noise", arXiv:2509.01519,
   https://arxiv.org/abs/2509.01519. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01519.GlobalWellPosedness
public import Papers.arxiv_2509_01519.WeakIrreducibility
public import TauCeti.Probability.PointProcess.Poisson.Basic

import Mathlib.MeasureTheory.Function.Floor

/-!
# Small-Jump Maximal Tail and Convergence in Probability `(A1-2)`

This module establishes:
1. `measure_exists_smallJumpLevy_gt_le`: Doob's $L^2$ maximal tail inequality on $[0, T]$ for the
   full compensated small-jump Lévy process $L^\epsilon(t)$, deduced from the truncated
   annulus bound `measure_exists_truncSmallJumpLevy_gt_le` and uniform-on-compacts convergence
   `ae_tendstoUniformlyOn_smallJumpLevy`;
2. `norm_forcedDelaySol_sub_le_of_bdd`: deterministic Gronwall stability on $[0, T]$ for
   `forcedDelaySol r f ξ w` relative to `forcedDelaySol r f ξ 0` whenever
   $\sup_{s \le T} \|w(s)\| \le 1$;
3. `smallJumpSolution_tendstoInMeasure`: **Condition `(A1-2)`** (`arXiv:2509.01519`,
   Proposition 3.1, Eqs. `(3.8)`–`(3.12)`), proving $X^{\epsilon,\xi}_t \to X^\xi_t$ in
   probability in $D_r$ as $\epsilon \downarrow 0$ for every $\xi \in D_r$ and $t \ge 0$.
-/

public section

namespace Papers.arxiv_2509_01519

open Filter MeasureTheory Set TopologicalSpace
open TauCeti TauCeti.Probability
open scoped BoundedContinuousFunction ENNReal NNReal Topology

/-! ### Maximal tail inequality for the small-jump Lévy process $L^\epsilon$ -/

section SmallJumpMaximal

variable {Ω : Type*} {n : ℕ}

private lemma integrable_norm_sq_Ioc_small {ν : Measure (Euc n)} (hν : IsLevyMeasure ν)
    {ε : ℝ} (_hε : 0 ≤ ε) :
    IntegrableOn (fun z : Euc n ↦ ‖z‖ ^ 2) {z : Euc n | 0 < ‖z‖ ∧ ‖z‖ ≤ ε} ν := by
  have hsub : {z : Euc n | 0 < ‖z‖ ∧ ‖z‖ ≤ ε} ⊆
      {z : Euc n | 0 < ‖z‖ ∧ ‖z‖ ≤ 1} ∪ {z : Euc n | 1 < ‖z‖ ∧ ‖z‖ ≤ ε} := by
    intro z hz
    rcases le_or_gt ‖z‖ 1 with h1 | h1
    · exact Or.inl ⟨hz.1, h1⟩
    · exact Or.inr ⟨h1, hz.2⟩
  have hm2 : MeasurableSet {z : Euc n | 1 < ‖z‖ ∧ ‖z‖ ≤ ε} :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hfin2 : ν {z : Euc n | 1 < ‖z‖ ∧ ‖z‖ ≤ ε} < ⊤ :=
    (measure_mono (Set.ofPred_subset_ofPred.mpr fun _ h ↦ h.1)).trans_lt
      (hν.measure_norm_gt_lt_top zero_lt_one)
  have htail : IntegrableOn (fun z : Euc n ↦ ‖z‖ ^ 2) {z : Euc n | 1 < ‖z‖ ∧ ‖z‖ ≤ ε} ν := by
    refine (integrableOn_const (C := ε ^ 2) (hs := hfin2.ne) (hC := ENNReal.coe_ne_top)).mono'
      (by fun_prop) ?_
    filter_upwards [ae_restrict_mem hm2] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hz.2 2
  exact ((hν.integrable_norm_sq_Ioc zero_le_one le_rfl).union htail).mono_set hsub

private lemma tendsto_integral_norm_sq_Ioc_small_zero {ν : Measure (Euc n)} (hν : IsLevyMeasure ν)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    Tendsto (fun ε : ℝ ↦ ∫ z in {z : Euc n | 0 < ‖z‖ ∧ ‖z‖ ≤ ε}, ‖z‖ ^ 2 ∂ν)
      (𝓝[>] 0) (𝓝 0) := by
  let S₀ : Set (Euc n) := {z | 0 < ‖z‖ ∧ ‖z‖ ≤ ε₀}
  have hS₀ : MeasurableSet S₀ :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hint : IntegrableOn (fun z : Euc n ↦ ‖z‖ ^ 2) S₀ ν :=
    integrable_norm_sq_Ioc_small hν hε₀.le
  have hrew : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∫ z in {z : Euc n | 0 < ‖z‖ ∧ ‖z‖ ≤ ε}, ‖z‖ ^ 2 ∂ν) =
        ∫ z in S₀, ({z : Euc n | ‖z‖ ≤ ε}.indicator fun z ↦ ‖z‖ ^ 2) z ∂ν := by
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    symm
    rw [setIntegral_indicator (measurableSet_le continuous_norm.measurable measurable_const)]
    congr 2; ext z; exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hε.2.le⟩, h.2⟩⟩
  rw [tendsto_congr' hrew]
  have h0 : (∫ z in S₀, (0 : Euc n → ℝ) z ∂ν) = 0 := by simp
  nth_rw 3 [← h0]
  refine tendsto_integral_filter_of_dominated_convergence (G := ℝ) (l := 𝓝[>] (0 : ℝ))
    (fun z : Euc n ↦ ‖z‖ ^ 2) ?_ ?_ hint ?_
  · filter_upwards [self_mem_nhdsWithin] with ε _
    exact (Measurable.indicator (by fun_prop)
      (measurableSet_le continuous_norm.measurable measurable_const)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε _
    refine ae_of_all _ fun z ↦ ?_
    by_cases hz : ‖z‖ ≤ ε <;> simp [hz]
  · refine ae_restrict_of_forall_mem hS₀ fun z hz ↦ ?_
    have hz0 : 0 < ‖z‖ := hz.1
    have hev : (fun ε : ℝ ↦ ({z : Euc n | ‖z‖ ≤ ε}.indicator fun w ↦ ‖w‖ ^ 2) z) =ᶠ[𝓝[>] (0 : ℝ)]
        fun _ ↦ 0 := by
      filter_upwards [Ioo_mem_nhdsGT hz0] with ε hε
      simp [not_le.mpr hε.2]
    exact tendsto_const_nhds.congr' hev.symm

/-- Doob's $L^2$ maximal tail inequality on $[0, T]$ for the compensated small-jump Lévy
process `smallJumpLevy N ν ε`: for every $T \ge 0$ and $\eta > 0$,
$\eta \, \mathbb{P}(\exists t \le T,\ \|L^\epsilon_t\| > \eta) \le
\sqrt{T \int_{0 < \|z\| \le \epsilon} \|z\|^2 \, d\nu(z)}$. -/
theorem measure_exists_smallJumpLevy_gt_le [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (Euc n × ℝ≥0)} {ν : Measure (Euc n)} (hν : IsLevyMeasure ν)
    (hprm : IsPoissonRandomMeasure P N (ν.prod nnvolume)) {ε : ℝ} (hε : 0 < ε)
    (T : ℝ≥0) {η : ℝ≥0} (hη : 0 < η) :
    (η : ℝ≥0∞) * P {ω | ∃ t ≤ T, (η : ℝ) < ‖smallJumpLevy N ν ε t ω‖} ≤
      ENNReal.ofReal (Real.sqrt ((T : ℝ) *
        ∫ z in {z : Euc n | 0 < ‖z‖ ∧ ‖z‖ ≤ ε}, ‖z‖ ^ 2 ∂ν)) := by
  let := hprm.isProbabilityMeasure
  let E : Set Ω := {ω | ∃ t ≤ T, (η : ℝ) < ‖smallJumpLevy N ν ε t ω‖}
  let RHS : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt ((T : ℝ) *
    ∫ z in {z : Euc n | 0 < ‖z‖ ∧ ‖z‖ ≤ ε}, ‖z‖ ^ 2 ∂ν))
  have h_sub_bound : ∀ η' : ℝ≥0, 0 < η' → η' < η → (η' : ℝ≥0∞) * P E ≤ RHS := by
    intro η' hη' hη'_lt
    let m : ℕ := Nat.floor (T : ℝ) + 1
    have hTm : T ≤ (m : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
      dsimp only [m]; push_cast; exact (Nat.lt_floor_add_one _).le
    let Ek : ℕ → Set Ω := fun k ↦
      {ω | ∃ t ≤ T, (η' : ℝ) < ‖truncSmallJumpLevy N ν (dyadicScale ν ε k) ε t ω‖}
    let A : ℕ → Set Ω := fun K ↦ ⋂ k ≥ K, Ek k
    have hA_mono : Monotone A := fun K₁ K₂ h12 ↦
      Set.iInter_mono fun _ ↦ Set.iInter_mono' fun hk ↦ ⟨le_trans h12 hk, Set.Subset.rfl⟩
    have hAE_sub : ∀ᵐ ω ∂P, ω ∈ E → ω ∈ ⋃ K : ℕ, A K := by
      filter_upwards [ae_tendstoUniformlyOn_smallJumpLevy hν hprm hε] with ω hω ⟨t, htT, htη⟩
      have hunif := Metric.tendstoUniformlyOn_iff.mp (hω m) ((η : ℝ) - (η' : ℝ))
        (sub_pos.mpr (NNReal.coe_lt_coe.mpr hη'_lt))
      rw [eventually_atTop] at hunif
      obtain ⟨K, hK⟩ := hunif
      refine Set.mem_iUnion.mpr ⟨K, Set.mem_iInter.mpr fun k ↦ Set.mem_iInter.mpr fun hk ↦
        ⟨t, htT, ?_⟩⟩
      have hdist := hK k hk t (htT.trans hTm)
      rw [dist_eq_norm] at hdist
      have htri := norm_sub_norm_le (smallJumpLevy N ν ε t ω)
        (truncSmallJumpLevy N ν (dyadicScale ν ε k) ε t ω)
      linarith
    have hPE_le : P E ≤ P (⋃ K : ℕ, A K) := by
      have h1 : E \ (⋃ K : ℕ, A K) ⊆ {ω | ¬ (ω ∈ E → ω ∈ ⋃ K : ℕ, A K)} :=
        fun ω hω himp ↦ hω.2 (himp hω.1)
      have hnull : P (E \ (⋃ K : ℕ, A K)) = 0 :=
        measure_mono_null h1 (ae_iff.mp hAE_sub)
      calc P E ≤ P ((E \ (⋃ K : ℕ, A K)) ∪ (⋃ K : ℕ, A K)) :=
            measure_mono (fun ω hω ↦ by
              by_cases hA : ω ∈ ⋃ K : ℕ, A K
              · exact Or.inr hA
              · exact Or.inl ⟨hω, hA⟩)
        _ ≤ P (E \ (⋃ K : ℕ, A K)) + P (⋃ K : ℕ, A K) := measure_union_le _ _
        _ = P (⋃ K : ℕ, A K) := by rw [hnull, zero_add]
    have hAK_bound : ∀ K : ℕ, (η' : ℝ≥0∞) * P (A K) ≤ RHS := by
      intro K
      have hsubK : A K ⊆ Ek K := Set.iInter₂_subset K (le_rfl : K ≤ K)
      have hdoob := measure_exists_truncSmallJumpLevy_gt_le hν hprm
        (dyadicScale_pos ν hε K) (dyadicScale_le_eps ν hε K) T η'
      have hint_mono :
          (∫ z in {z : Euc n | dyadicScale ν ε K < ‖z‖ ∧ ‖z‖ ≤ ε}, ‖z‖ ^ 2 ∂ν) ≤
            ∫ z in {z : Euc n | 0 < ‖z‖ ∧ ‖z‖ ≤ ε}, ‖z‖ ^ 2 ∂ν := by
        refine setIntegral_mono_set (integrable_norm_sq_Ioc_small hν hε.le)
          (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall fun z hz ↦
            ⟨(dyadicScale_pos ν hε K).trans hz.1, hz.2⟩)
      calc (η' : ℝ≥0∞) * P (A K) ≤ (η' : ℝ≥0∞) * P (Ek K) :=
            mul_le_mul_of_nonneg_left (measure_mono hsubK) zero_le
        _ ≤ ENNReal.ofReal (Real.sqrt ((T : ℝ) *
              ∫ z in {z : Euc n | dyadicScale ν ε K < ‖z‖ ∧ ‖z‖ ≤ ε}, ‖z‖ ^ 2 ∂ν)) := hdoob
        _ ≤ RHS := ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt
              (mul_le_mul_of_nonneg_left hint_mono T.2))
    have htend_A : Tendsto (fun K : ℕ ↦ (η' : ℝ≥0∞) * P (A K)) atTop
        (𝓝 ((η' : ℝ≥0∞) * P (⋃ K : ℕ, A K))) :=
      ENNReal.Tendsto.const_mul (tendsto_measure_iUnion_atTop hA_mono) (Or.inr ENNReal.coe_ne_top)
    have hlim_le : (η' : ℝ≥0∞) * P (⋃ K : ℕ, A K) ≤ RHS :=
      le_of_tendsto' htend_A hAK_bound
    exact (mul_le_mul_of_nonneg_left hPE_le zero_le).trans hlim_le
  let ηseq : ℕ → ℝ≥0 := fun k ↦
    η * ⟨(k + 1 : ℝ) / (k + 2 : ℝ), by positivity⟩
  have hηseq_pos : ∀ k : ℕ, 0 < ηseq k := fun k ↦
    mul_pos hη (Subtype.mk_lt_mk.mpr (by positivity))
  have hηseq_lt : ∀ k : ℕ, ηseq k < η := fun k ↦ by
    dsimp only [ηseq]
    have hfrac : (⟨(k + 1 : ℝ) / (k + 2 : ℝ), by positivity⟩ : ℝ≥0) < 1 :=
      Subtype.mk_lt_mk.mpr ((div_lt_one (by positivity)).mpr (by linarith))
    exact mul_lt_of_lt_one_right hη hfrac
  have hηseq_tend : Tendsto (fun k : ℕ ↦ (ηseq k : ℝ≥0∞)) atTop (𝓝 (η : ℝ≥0∞)) := by
    have hreal : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) / ((k : ℝ) + 2)) atTop (𝓝 1) := by
      have heq : (fun k : ℕ ↦ ((k : ℝ) + 1) / ((k : ℝ) + 2)) =
          fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2) := by
        ext k; field_simp [show (k : ℝ) + 2 ≠ 0 by positivity]; ring
      rw [heq]
      have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.sub hinv
    have hnn : Tendsto ηseq atTop (𝓝 η) := by
      rw [← NNReal.tendsto_coe]
      have h_eq : (fun k : ℕ ↦ (ηseq k : ℝ)) =
          fun k : ℕ ↦ (η : ℝ) * (((k : ℝ) + 1) / ((k : ℝ) + 2)) := funext fun _ ↦ rfl
      rw [h_eq]
      simpa only [mul_one] using hreal.const_mul (η : ℝ)
    exact (ENNReal.continuous_coe.tendsto η).comp hnn
  have hprod_tend : Tendsto (fun k : ℕ ↦ (ηseq k : ℝ≥0∞) * P E) atTop
      (𝓝 ((η : ℝ≥0∞) * P E)) :=
    ENNReal.Tendsto.mul_const hηseq_tend (Or.inr (measure_ne_top P E))
  exact le_of_tendsto' hprod_tend fun k ↦ h_sub_bound (ηseq k) (hηseq_pos k) (hηseq_lt k)

end SmallJumpMaximal

/-! ### Uniform radius and deterministic Gronwall stability for bounded forcing -/

section DeterministicPerturbation

variable {n : ℕ} {r : ℝ}

/-- Uniform radius on $D_r$ over $[0, T]$ for `forcedDelaySol r f ξ w` across all càdlàg
forcing paths $w$ with $w(0) = 0$ and $\sup_{s \le T} \|w(s)\| \le 1$. -/
theorem exists_uniform_segmentRadius_of_bdd (hr : 0 < r) {f : ExpCadlagPath n r → Euc n}
    (hf : IsLocalLipschitzDrift r f) (hf_meas : Measurable[cylindricalMeasurableSpace n r] f)
    (hd : WeakDissipativeData r f) (hstab : hd.IsStable) (ξ : ExpCadlagPath n r) (T : ℝ≥0) :
    ∃ R₀ : ℝ, 0 < R₀ ∧
      (∀ s ≤ T, ‖segment ξ (forcedDelaySol r f ξ 0) s‖ ≤ R₀) ∧
      (∀ {w : ℝ≥0 → Euc n}, IsCadlag w → w 0 = 0 → (∀ s ≤ T, ‖w s‖ ≤ 1) →
        ∀ s ≤ T, ‖segment ξ (forcedDelaySol r f ξ w) s‖ ≤ R₀) := by
  obtain ⟨c₁, hc₁_nn, hc₁⟩ := hf 1 zero_lt_one
  let Cf1 : ℝ := Real.sqrt c₁ + ‖f 0‖
  have hCf1_nn : 0 ≤ Cf1 := by positivity
  let B₀ : ℝ :=
    ‖ξ ⟨0, le_rfl⟩‖ ^ 2 +
      hd.lam1 * (T : ℝ) * ‖ξ‖ ^ 2 * expMoment hd.μ2 (2 * r) +
      hd.K1 * hd.K * ‖ξ‖ ^ hd.q1 * expMoment hd.μ1 (hd.q1 * r) *
        ((Real.exp (2 * r * (T : ℝ)) - 1) / (2 * r)) +
      r⁻¹ * (((Real.exp (2 * r * (T : ℝ)) - 1) / (2 * r)) * Cf1 ^ 2)
  have hexp_ge1 : 1 ≤ Real.exp (2 * r * (T : ℝ)) :=
    Real.one_le_exp (mul_nonneg (by positivity) T.2)
  have hB₀_nn : 0 ≤ B₀ := by
    dsimp only [B₀]
    have h1 : 0 ≤ hd.lam1 * (T : ℝ) * ‖ξ‖ ^ 2 * expMoment hd.μ2 (2 * r) :=
      mul_nonneg (mul_nonneg (mul_nonneg hd.lam1_nonneg T.2) (sq_nonneg _))
        (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    have h2 : 0 ≤ hd.K1 * hd.K * ‖ξ‖ ^ hd.q1 * expMoment hd.μ1 (hd.q1 * r) *
        ((Real.exp (2 * r * (T : ℝ)) - 1) / (2 * r)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hd.K1_nonneg hd.K_nonneg)
        (Real.rpow_nonneg (norm_nonneg _) _)) (integral_nonneg fun _ ↦ (Real.exp_pos _).le))
        (div_nonneg (sub_nonneg.mpr hexp_ge1) (by positivity))
    have h3 : 0 ≤ r⁻¹ * (((Real.exp (2 * r * (T : ℝ)) - 1) / (2 * r)) * Cf1 ^ 2) :=
      mul_nonneg (inv_nonneg.mpr hr.le)
        (mul_nonneg (div_nonneg (sub_nonneg.mpr hexp_ge1) (by positivity)) (sq_nonneg _))
    linarith [sq_nonneg ‖ξ ⟨0, le_rfl⟩‖]
  let R₀ : ℝ :=
    ‖ξ‖ + Real.sqrt (2 * B₀ * (1 + Real.exp (2 * r * (T : ℝ)))) +
      Real.sqrt 2 * Real.exp (r * (T : ℝ)) + 1
  have hR₀_pos : 0 < R₀ := by dsimp only [R₀]; positivity
  have hradius_le : ∀ {w : ℝ≥0 → Euc n}, IsCadlag w → w 0 = 0 → (∀ s ≤ T, ‖w s‖ ≤ 1) →
      aprioriSegmentRadius r hd ξ w T ≤ R₀ := by
    intro w hw hw0 hw_bdd
    have hseg_w1 : ∀ s ≤ T, ‖segment (0 : ExpCadlagPath n r) w s‖ ≤ 1 := by
      intro s hsT
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨θ, rfl⟩
      dsimp only [ExpCadlagPath.coe_mk]
      rw [segment_apply hw hw0 s θ]
      by_cases hle : (s : ℝ) + (θ : ℝ) ≤ 0
      · rw [splicePath_of_nonpos _ _ hle]; simp
      · have hpos := not_le.mp hle
        rw [splicePath_of_pos _ _ hpos]
        have hu_le : (⟨(s : ℝ) + (θ : ℝ), hpos.le⟩ : ℝ≥0) ≤ T :=
          (Subtype.coe_le_coe.mp (by
            change (s : ℝ) + (θ : ℝ) ≤ (s : ℝ)
            linarith [show (θ : ℝ) ≤ 0 from θ.2])).trans hsT
        have hexp_le1 : Real.exp (r * (θ : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hr.le θ.2)
        calc Real.exp (r * (θ : ℝ)) * ‖w ⟨(s : ℝ) + (θ : ℝ), hpos.le⟩‖
            ≤ 1 * 1 := mul_le_mul hexp_le1 (hw_bdd _ hu_le) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    have hf_w_bdd : ∀ s ≤ T, ‖f (segment (0 : ExpCadlagPath n r) w s)‖ ≤ Cf1 := by
      intro s hsT
      have hlip := hc₁ (segment (0 : ExpCadlagPath n r) w s) 0
        (hseg_w1 s hsT) (by simp)
      simp only [sub_zero] at hlip
      have hnorm_sub : ‖f (segment (0 : ExpCadlagPath n r) w s) - f 0‖ ≤ Real.sqrt c₁ := by
        have h1 : ‖f (segment (0 : ExpCadlagPath n r) w s) - f 0‖ ^ 2 ≤ Real.sqrt c₁ ^ 2 := by
          rw [Real.sq_sqrt hc₁_nn]
          calc ‖f (segment (0 : ExpCadlagPath n r) w s) - f 0‖ ^ 2
              ≤ c₁ * ‖segment (0 : ExpCadlagPath n r) w s‖ ^ 2 := hlip
            _ ≤ c₁ * 1 ^ 2 :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg _) (hseg_w1 s hsT) 2) hc₁_nn
            _ = c₁ := by ring
        exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp h1
      have htri := norm_sub_norm_le (f (segment (0 : ExpCadlagPath n r) w s)) (f 0)
      dsimp only [Cf1]; linarith
    have hint_exp : (∫ s in (0 : ℝ)..(T : ℝ), Real.exp (2 * r * s)) =
        (Real.exp (2 * r * (T : ℝ)) - 1) / (2 * r) := by
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) (T : ℝ),
          HasDerivAt (fun u : ℝ ↦ Real.exp (2 * r * u) / (2 * r)) (Real.exp (2 * r * s)) s := by
        intro s _
        have h1 : HasDerivAt (fun u : ℝ ↦ 2 * r * u) (2 * r) s := by
          simpa using (hasDerivAt_id s).const_mul (2 * r)
        have h2 := ((Real.hasDerivAt_exp (2 * r * s)).comp s h1).div_const (2 * r)
        convert h2 using 1
        · ext u; simp
        · field_simp [show (2 * r) ≠ 0 by positivity]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) 0 (T : ℝ))]
      simp [sub_div]
    have hB_le : dissipativeEnergyBound r hd ξ w T ≤ B₀ := by
      rw [dissipativeEnergyBound_def]; dsimp only [B₀]
      have hint_f : IntervalIntegrable
          (fun s : ℝ ↦ Real.exp (2 * r * s) *
            ‖f (segment (0 : ExpCadlagPath n r) w s.toNNReal)‖ ^ 2) volume 0 (T : ℝ) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume) (NNReal.coe_nonneg T)]
        have hm : Measurable fun s : ℝ ↦
            Real.exp (2 * r * s) * ‖f (segment (0 : ExpCadlagPath n r) w s.toNNReal)‖ ^ 2 :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
            ((continuous_norm.pow 2).measurable.comp (hf_meas.comp
              ((measurable_segment_nnreal (0 : ExpCadlagPath n r) hw hw0).comp
                continuous_real_toNNReal.measurable)))
        refine (integrableOn_const (C := Real.exp (2 * r * (T : ℝ)) * Cf1 ^ 2)
          (hs := measure_Ioc_lt_top.ne) (hC := ENNReal.coe_ne_top)).mono' hm.aestronglyMeasurable
          (ae_restrict_mem measurableSet_Ioc |>.mono fun s hs ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
        exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 (by positivity)))
          (pow_le_pow_left₀ (norm_nonneg _)
            (hf_w_bdd s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)) 2)
          (sq_nonneg _) (Real.exp_pos _).le
      have hint_le : (∫ s in (0 : ℝ)..(T : ℝ),
            Real.exp (2 * r * s) * ‖f (segment (0 : ExpCadlagPath n r) w s.toNNReal)‖ ^ 2) ≤
          ((Real.exp (2 * r * (T : ℝ)) - 1) / (2 * r)) * Cf1 ^ 2 := by
        calc (∫ s in (0 : ℝ)..(T : ℝ),
              Real.exp (2 * r * s) * ‖f (segment (0 : ExpCadlagPath n r) w s.toNNReal)‖ ^ 2)
            ≤ ∫ s in (0 : ℝ)..(T : ℝ), Real.exp (2 * r * s) * Cf1 ^ 2 :=
              intervalIntegral.integral_mono_on T.2 hint_f
                (Continuous.intervalIntegrable (by fun_prop) 0 (T : ℝ)) fun s hs ↦
                  mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (norm_nonneg _)
                      (hf_w_bdd s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)) 2)
                    (Real.exp_pos _).le
          _ = ((Real.exp (2 * r * (T : ℝ)) - 1) / (2 * r)) * Cf1 ^ 2 := by
              rw [intervalIntegral.integral_mul_const, hint_exp]
      have hmul_inv := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hr.le)
      linarith
    have hsup_w : sSup ((fun u : ℝ≥0 ↦ Real.exp (r * (u : ℝ)) * ‖w u‖) '' Set.Icc 0 T) ≤
        Real.exp (r * (T : ℝ)) := by
      refine csSup_le ⟨_, ⟨0, ⟨le_rfl, T.2⟩, rfl⟩⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      calc Real.exp (r * (u : ℝ)) * ‖w u‖
          ≤ Real.exp (r * (T : ℝ)) * 1 :=
            mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
              (NNReal.coe_le_coe.mpr hu.2) hr.le)) (hw_bdd u hu.2)
              (norm_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (r * (T : ℝ)) := mul_one _
    have hsqrt_le : Real.sqrt (2 * dissipativeEnergyBound r hd ξ w T *
        (1 + Real.exp (2 * r * (T : ℝ)))) ≤
        Real.sqrt (2 * B₀ * (1 + Real.exp (2 * r * (T : ℝ)))) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hB_le zero_le_two) (by positivity))
    rw [aprioriSegmentRadius_def]; dsimp only [R₀]
    linarith [mul_le_mul_of_nonneg_left hsup_w (Real.sqrt_nonneg 2)]
  refine ⟨R₀, hR₀_pos, ?_, ?_⟩
  · intro s hsT
    have hspec0 := forcedDelaySol_spec hr hf hf_meas hd hstab ξ IsCadlag.const rfl
    have hapr0 := (apriori_forcedDelaySol_le hr hf hf_meas hd hstab ξ IsCadlag.const rfl
      hspec0.1 fun u _ ↦ hspec0.2 u).2 s hsT
    exact hapr0.trans (hradius_le IsCadlag.const rfl (fun _ _ ↦ by simp))
  · intro w hw hw0 hw_bdd s hsT
    have hspec := forcedDelaySol_spec hr hf hf_meas hd hstab ξ hw hw0
    have hapr := (apriori_forcedDelaySol_le hr hf hf_meas hd hstab ξ hw hw0
      hspec.1 fun u _ ↦ hspec.2 u).2 s hsT
    exact hapr.trans (hradius_le hw hw0 hw_bdd)

/-- Gronwall perturbation bound on $[0, T]$ for `forcedDelaySol`: when
$\sup_{s \le T} \|w(s)\| \le 1$,
$\|y_w(T) - y_0(T)\| \le e^{2(L_0 + 1)T} \sup_{s \le T} \|w(s)\|$. -/
theorem norm_forcedDelaySol_sub_le_of_bdd (hr : 0 < r) {f : ExpCadlagPath n r → Euc n}
    (hf : IsLocalLipschitzDrift r f) (hf_meas : Measurable[cylindricalMeasurableSpace n r] f)
    (hd : WeakDissipativeData r f) (hstab : hd.IsStable) (ξ : ExpCadlagPath n r) (T : ℝ≥0) :
    ∃ K_gron : ℝ, 0 < K_gron ∧
      ∀ {w : ℝ≥0 → Euc n}, IsCadlag w → w 0 = 0 → (∀ s ≤ T, ‖w s‖ ≤ 1) →
        ‖segment ξ (forcedDelaySol r f ξ w) T - segment ξ (forcedDelaySol r f ξ 0) T‖ ≤
          K_gron * sSup ((fun s : ℝ≥0 ↦ ‖w s‖) '' Set.Icc 0 T) := by
  obtain ⟨R₀, hR₀_pos, hseg0_bdd, hsegw_bdd⟩ :=
    exists_uniform_segmentRadius_of_bdd hr hf hf_meas hd hstab ξ T
  obtain ⟨c₀, hc₀_nn, hc₀⟩ := hf R₀ hR₀_pos
  let L : ℝ := Real.sqrt c₀
  have hL_nn : 0 ≤ L := Real.sqrt_nonneg c₀
  let K : ℝ := 2 * (L + 1)
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨Real.exp (K * (T : ℝ)), Real.exp_pos _, ?_⟩
  intro w hw hw0 hw_bdd
  let y₁ := forcedDelaySol r f ξ w
  let y₂ := forcedDelaySol r f ξ 0
  have hy₁_spec := forcedDelaySol_spec hr hf hf_meas hd hstab ξ hw hw0
  have hy₂_spec := forcedDelaySol_spec hr hf hf_meas hd hstab ξ IsCadlag.const rfl
  have hy₁_cad : IsCadlag y₁ := hy₁_spec.1
  have hy₂_cad : IsCadlag y₂ := hy₂_spec.1
  have hy₁0 : y₁ 0 = ξ ⟨0, le_rfl⟩ := hy₁_spec.at_zero hw0
  have hy₂0 : y₂ 0 = ξ ⟨0, le_rfl⟩ := hy₂_spec.at_zero rfl
  have hseg₁ : ∀ s ≤ T, ‖segment ξ y₁ s‖ ≤ R₀ := hsegw_bdd hw hw0 hw_bdd
  have hseg₂ : ∀ s ≤ T, ‖segment ξ y₂ s‖ ≤ R₀ := hseg0_bdd
  have hlip_R₀ : ∀ φ ψ : ExpCadlagPath n r, ‖φ‖ ≤ R₀ → ‖ψ‖ ≤ R₀ → ‖f φ - f ψ‖ ≤ L * ‖φ - ψ‖ := by
    intro φ ψ hφ hψ
    have hsq : ‖f φ - f ψ‖ ^ 2 ≤ (L * ‖φ - ψ‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc₀_nn]
      exact hc₀ φ ψ hφ hψ
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL_nn (norm_nonneg _))).mp hsq
  let u : ℝ≥0 → Euc n := fun t ↦ y₁ t - w t
  have hu_cad : IsCadlag u := hy₁_spec.1.sub hw
  have hu_eq_y₂ : u 0 = y₂ 0 := by simp [u, hy₁0, hy₂0, hw0]
  have hu_int : ∀ t : ℝ≥0, u t - y₂ t =
      ∫ s in (0 : ℝ)..(t : ℝ), (f (segment ξ y₁ s.toNNReal) - f (segment ξ y₂ s.toNNReal)) := by
    intro t
    have h1 := hy₁_spec.2 t
    have h2 := hy₂_spec.2 t
    simp only [add_zero, ← Pi.zero_def] at h2
    have hsub : u t - y₂ t =
        (∫ s in (0 : ℝ)..(t : ℝ), f (segment ξ y₁ s.toNNReal)) -
          ∫ s in (0 : ℝ)..(t : ℝ), f (segment ξ y₂ s.toNNReal) := by
      dsimp only [u, y₁, y₂] at h1 h2 ⊢
      rw [h1, h2]; abel
    rw [hsub]
    exact (intervalIntegral.integral_sub
      (intervalIntegrable_drift_segment hr hf hf_meas ξ hy₁_spec.1 hy₁0 t)
      (intervalIntegrable_drift_segment hr hf hf_meas ξ hy₂_spec.1 hy₂0 t)).symm
  have hbdd_w : BddAbove ((fun q : ℝ≥0 ↦ ‖w q‖) '' Set.Icc 0 T) :=
    (isBounded_image_of_isCadlag_of_isCompact (hw.continuous_comp continuous_norm)
      isCompact_Icc).bddAbove
  let W : ℝ := sSup ((fun q : ℝ≥0 ↦ ‖w q‖) '' Set.Icc 0 T)
  have hW_nn : 0 ≤ W :=
    (norm_nonneg _).trans (le_csSup hbdd_w ⟨0, ⟨le_rfl, T.2⟩, rfl⟩)
  have hw_le_W : ∀ q ≤ T, ‖w q‖ ≤ W := fun q hqT ↦
    le_csSup hbdd_w ⟨q, ⟨zero_le, hqT⟩, rfl⟩
  let Ψ : ℝ → ℝ := fun x ↦ sSup ((fun q : ℝ≥0 ↦ ‖u q - y₂ q‖) '' Set.Icc 0 x.toNNReal)
  have hbdd_Ψ : ∀ x : ℝ, BddAbove ((fun q : ℝ≥0 ↦ ‖u q - y₂ q‖) '' Set.Icc 0 x.toNNReal) :=
    fun x ↦ (isBounded_image_of_isCadlag_of_isCompact
      ((hu_cad.sub hy₂_spec.1).continuous_comp continuous_norm) isCompact_Icc).bddAbove
  have hΨ_nn : ∀ x : ℝ, 0 ≤ Ψ x := fun x ↦
    (norm_nonneg _).trans (le_csSup (hbdd_Ψ x) ⟨0, ⟨le_rfl, x.toNNReal.2⟩, rfl⟩)
  have hΨ0 : Ψ 0 = 0 := by
    have hset : ((fun q : ℝ≥0 ↦ ‖u q - y₂ q‖) '' Set.Icc (0 : ℝ≥0) (0 : ℝ).toNNReal) = {0} := by
      ext y; simp only [Real.toNNReal_zero, Set.Icc_self, Set.image_singleton,
        Set.mem_singleton_iff, hu_eq_y₂, sub_self, norm_zero]
    dsimp only [Ψ]; rw [hset, csSup_singleton]
  have hΨ_mono : Monotone Ψ := fun x y hxy ↦
    csSup_le_csSup (hbdd_Ψ y) ⟨_, ⟨0, ⟨le_rfl, x.toNNReal.2⟩, rfl⟩⟩
      (Set.image_mono (Set.Icc_subset_Icc_right (Real.toNNReal_le_toNNReal hxy)))
  have hseg_diff : ∀ {z : ℝ}, 0 ≤ z → z ≤ (T : ℝ) → ∀ {q : ℝ≥0}, q ≤ z.toNNReal →
      ‖segment ξ y₁ q - segment ξ y₂ q‖ ≤ Ψ z + W := by
    intro z _ hzT q hqz
    have hqT : q ≤ T := hqz.trans ((Real.toNNReal_le_iff_le_coe.mpr hzT))
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨θ, rfl⟩
    dsimp only [ExpCadlagPath.coe_sub, Pi.sub_apply]
    rw [segment_apply hy₁_cad hy₁0 q θ, segment_apply hy₂_cad hy₂0 q θ]
    by_cases hle : (q : ℝ) + (θ : ℝ) ≤ 0
    · rw [splicePath_of_nonpos _ _ hle, splicePath_of_nonpos _ _ hle, sub_self, norm_zero, mul_zero]
      linarith [hΨ_nn z]
    · have hpos := not_le.mp hle
      rw [splicePath_of_pos _ _ hpos, splicePath_of_pos _ _ hpos]
      let p : ℝ≥0 := ⟨(q : ℝ) + (θ : ℝ), hpos.le⟩
      have hpq : p ≤ q := Subtype.coe_le_coe.mp (by
        change (q : ℝ) + (θ : ℝ) ≤ (q : ℝ); linarith [show (θ : ℝ) ≤ 0 from θ.2])
      have hpz : p ≤ z.toNNReal := hpq.trans hqz
      have hpT : p ≤ T := hpq.trans hqT
      have hy_diff : ‖y₁ p - y₂ p‖ ≤ Ψ z + W := by
        have h1 : y₁ p - y₂ p = (u p - y₂ p) + w p := by dsimp only [u]; abel
        calc ‖y₁ p - y₂ p‖ ≤ ‖u p - y₂ p‖ + ‖w p‖ := by rw [h1]; exact norm_add_le _ _
          _ ≤ Ψ z + W := add_le_add (le_csSup (hbdd_Ψ z) ⟨p, ⟨zero_le, hpz⟩, rfl⟩) (hw_le_W p hpT)
      have hexp_le1 : Real.exp (r * (θ : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hr.le θ.2)
      calc Real.exp (r * (θ : ℝ)) * ‖y₁ p - y₂ p‖ ≤ 1 * (Ψ z + W) :=
            mul_le_mul hexp_le1 hy_diff (norm_nonneg _) zero_le_one
        _ = Ψ z + W := one_mul _
  have hstep : ∀ x z : ℝ, 0 ≤ x → x ≤ z → z ≤ (T : ℝ) → (L + 1) * (z - x) ≤ 1 / 2 →
      Ψ z - Ψ x ≤ K * (z - x) * (Ψ x + W) := by
    intro x z hx hxz hzT hzx
    have hΨz_le : Ψ z ≤ Ψ x + (L + 1) * (z - x) * (Ψ z + W) := by
      refine csSup_le ⟨_, ⟨0, ⟨le_rfl, z.toNNReal.2⟩, rfl⟩⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      rcases le_or_gt v x.toNNReal with hvx | hxv
      · have hle_x : ‖u v - y₂ v‖ ≤ Ψ x := le_csSup (hbdd_Ψ x) ⟨v, ⟨hv.1, hvx⟩, rfl⟩
        have hnn : 0 ≤ (L + 1) * (z - x) * (Ψ z + W) :=
          mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hxz)) (by linarith [hΨ_nn z])
        linarith
      · have hxv_coe : x < (v : ℝ) := (Real.toNNReal_lt_iff_lt_coe hx).mp hxv
        have hvz_coe : (v : ℝ) ≤ z := (Real.le_toNNReal_iff_coe_le (hx.trans hxz)).mp hv.2
        have hx_le_v : x.toNNReal ≤ v := hxv.le
        have hvT : v ≤ T := NNReal.coe_le_coe.mp (hvz_coe.trans hzT)
        have hdiff_v : (u v - y₂ v) - (u x.toNNReal - y₂ x.toNNReal) =
            ∫ s in x..(v : ℝ), (f (segment ξ y₁ s.toNNReal) - f (segment ξ y₂ s.toNNReal)) := by
          rw [hu_int v, hu_int x.toNNReal, Real.coe_toNNReal x hx]
          have hint_v : IntervalIntegrable
              (fun s : ℝ ↦ f (segment ξ y₁ s.toNNReal) - f (segment ξ y₂ s.toNNReal))
              volume 0 (v : ℝ) :=
            (intervalIntegrable_drift_segment hr hf hf_meas ξ hy₁_spec.1 hy₁0 v).sub
              (intervalIntegrable_drift_segment hr hf hf_meas ξ hy₂_spec.1 hy₂0 v)
          have hv0 : (0 : ℝ) ≤ (v : ℝ) := v.2
          have hsub := intervalIntegral.integral_add_adjacent_intervals
            (hint_v.mono_set (by
              rw [Set.uIcc_of_le hx, Set.uIcc_of_le hv0]
              exact Set.Icc_subset_Icc le_rfl hxv_coe.le))
            (hint_v.mono_set (by
              rw [Set.uIcc_of_le hxv_coe.le, Set.uIcc_of_le hv0]
              exact Set.Icc_subset_Icc hx le_rfl))
          rw [← hsub]; abel
        have hnorm_int :
            ‖∫ s in x..(v : ℝ), (f (segment ξ y₁ s.toNNReal) - f (segment ξ y₂ s.toNNReal))‖ ≤
              (L + 1) * (z - x) * (Ψ z + W) := by
          have hpt : ∀ s ∈ Set.uIoc x (v : ℝ),
              ‖f (segment ξ y₁ s.toNNReal) - f (segment ξ y₂ s.toNNReal)‖ ≤
                (L + 1) * (Ψ z + W) := by
            intro s hs
            rw [Set.uIoc_of_le hxv_coe.le] at hs
            have hs_nn : 0 ≤ s := hx.trans hs.1.le
            have hsz : s.toNNReal ≤ z.toNNReal :=
              Real.toNNReal_le_toNNReal (hs.2.trans hvz_coe)
            have hsT : s.toNNReal ≤ T :=
              Real.toNNReal_le_iff_le_coe.mpr ((hs.2.trans hvz_coe).trans hzT)
            calc ‖f (segment ξ y₁ s.toNNReal) - f (segment ξ y₂ s.toNNReal)‖
                ≤ L * ‖segment ξ y₁ s.toNNReal - segment ξ y₂ s.toNNReal‖ :=
                  hlip_R₀ _ _ (hseg₁ _ hsT) (hseg₂ _ hsT)
              _ ≤ (L + 1) * (Ψ z + W) :=
                  mul_le_mul (by linarith) (hseg_diff (hx.trans hxz) hzT hsz)
                    (norm_nonneg _) (by positivity)
          have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
          rw [abs_of_nonneg (sub_nonneg.mpr hxv_coe.le)] at h1
          have h2 : (L + 1) * (Ψ z + W) * ((v : ℝ) - x) ≤ (L + 1) * (z - x) * (Ψ z + W) := by
            have : (L + 1) * (Ψ z + W) * ((v : ℝ) - x) ≤ (L + 1) * (Ψ z + W) * (z - x) :=
              mul_le_mul_of_nonneg_left (by linarith)
                (mul_nonneg (by positivity) (by linarith [hΨ_nn z]))
            linarith [show (L + 1) * (Ψ z + W) * (z - x) = (L + 1) * (z - x) * (Ψ z + W) by ring]
          exact h1.trans h2
        have htri : ‖u v - y₂ v‖ ≤ ‖u x.toNNReal - y₂ x.toNNReal‖ +
            ‖(u v - y₂ v) - (u x.toNNReal - y₂ x.toNNReal)‖ := by
          simpa [add_sub_cancel] using norm_add_le
            (u x.toNNReal - y₂ x.toNNReal) ((u v - y₂ v) - (u x.toNNReal - y₂ x.toNNReal))
        rw [hdiff_v] at htri
        have hΨx : ‖u x.toNNReal - y₂ x.toNNReal‖ ≤ Ψ x :=
          le_csSup (hbdd_Ψ x) ⟨x.toNNReal, ⟨zero_le, le_rfl⟩, rfl⟩
        linarith
    have hhalf : (L + 1) * (z - x) ≤ 1 / 2 := hzx
    have hΨz_bd : Ψ z ≤ 2 * Ψ x + W := by
      nlinarith [hΨ_nn z]
    have : Ψ z - Ψ x ≤ (L + 1) * (z - x) * (2 * Ψ x + 2 * W) := by
      nlinarith [show 0 ≤ (L + 1) * (z - x) by positivity]
    dsimp only [K]; linarith
  let Φ : ℝ → ℝ := fun x ↦ Ψ x + W
  have hΦ_nn : ∀ x : ℝ, 0 ≤ Φ x := fun x ↦ add_nonneg (hΨ_nn x) hW_nn
  have hΦ_mono : Monotone Φ := fun _ _ hxy ↦ add_le_add_left (hΨ_mono hxy) W
  have hcont : ContinuousOn Φ (Set.Icc 0 (T : ℝ)) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    let M₀ : ℝ := Φ (T : ℝ) + 1
    have hM₀ : 0 < M₀ := by linarith [hΦ_nn (T : ℝ)]
    refine ⟨min (1 / K) (ε / (K * M₀)), lt_min (one_div_pos.mpr hK) (div_pos hε (by positivity)),
      fun z hz hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    rcases le_total x z with hxz | hzx
    · have hzx_small : (L + 1) * (z - x) ≤ 1 / 2 := by
        have h1 : z - x ≤ 1 / K := (abs_lt.mp hdist).2.le.trans (min_le_left _ _)
        dsimp only [K] at h1
        have h2 : 2 * (L + 1) * (z - x) ≤ 1 := (le_div_iff₀' (by positivity)).mp h1
        linarith
      have h1 := hstep x z hx.1 hxz hz.2 hzx_small
      have h2 := hΦ_mono hxz
      rw [abs_of_nonneg (sub_nonneg.mpr h2)]
      have h3 : Φ x < M₀ := lt_of_le_of_lt (hΦ_mono hx.2) (lt_add_one _)
      have h4 : z - x < ε / (K * M₀) := lt_of_lt_of_le (abs_lt.mp hdist).2 (min_le_right _ _)
      have h5 : K * (z - x) * M₀ < ε := by
        have := (lt_div_iff₀ (by positivity : 0 < K * M₀)).mp h4; linarith
      dsimp only [Φ] at h1 h3 ⊢
      nlinarith [hΦ_nn x]
    · have hxz_small : (L + 1) * (x - z) ≤ 1 / 2 := by
        have h1 : x - z ≤ 1 / K := by
          have := (abs_lt.mp hdist).1; linarith [min_le_left (1 / K) (ε / (K * M₀))]
        dsimp only [K] at h1
        have h2 : 2 * (L + 1) * (x - z) ≤ 1 := (le_div_iff₀' (by positivity)).mp h1
        linarith
      have h1 := hstep z x hz.1 hzx hx.2 hxz_small
      have h2 := hΦ_mono hzx
      rw [abs_of_nonpos (sub_nonpos.mpr h2), neg_sub]
      have h3 : Φ z < M₀ := lt_of_le_of_lt (hΦ_mono hz.2) (lt_add_one _)
      have h4 : x - z < ε / (K * M₀) := by
        have := (abs_lt.mp hdist).1; linarith [min_le_right (1 / K) (ε / (K * M₀))]
      have h5 : K * (x - z) * M₀ < ε := by
        have := (lt_div_iff₀ (by positivity : 0 < K * M₀)).mp h4; linarith
      dsimp only [Φ] at h1 h3 ⊢
      nlinarith [hΦ_nn z]
  have hgron := le_gronwallBound_of_liminf_deriv_right_le (f' := fun x ↦ K * Φ x)
    (δ := W) (K := K) (ε := 0) (a := 0) (b := (T : ℝ)) hcont
    (fun x hx r₀ hr₀ ↦ by
      rw [Filter.frequently_iff]
      intro U hU
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hU
      let z := x + min (δ / 2) (min (1 / K) ((T : ℝ) - x))
      have hz_gt : x < z := by
        have : 0 < (T : ℝ) - x := sub_pos.mpr hx.2
        dsimp only [z]; linarith [lt_min (half_pos hδ) (lt_min (one_div_pos.mpr hK) this)]
      have hz_mem : z ∈ U := hδ_sub ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hz_gt)]
        dsimp only [z]; linarith [min_le_left (δ / 2) (min (1 / K) ((T : ℝ) - x))], hz_gt⟩
      refine ⟨z, hz_mem, ?_⟩
      have hz_leT : z ≤ (T : ℝ) := by
        dsimp only [z]; linarith [min_le_right (1 / K) ((T : ℝ) - x),
          min_le_right (δ / 2) (min (1 / K) ((T : ℝ) - x))]
      have hzx_small : (L + 1) * (z - x) ≤ 1 / 2 := by
        have h1 : z - x ≤ 1 / K := by
          dsimp only [z]; linarith [min_le_left (1 / K) ((T : ℝ) - x),
            min_le_right (δ / 2) (min (1 / K) ((T : ℝ) - x))]
        dsimp only [K] at h1
        have h2 : 2 * (L + 1) * (z - x) ≤ 1 := (le_div_iff₀' (by positivity)).mp h1
        linarith
      have h1 := hstep x z hx.1 hz_gt.le hz_leT hzx_small
      have hpos : 0 < z - x := sub_pos.mpr hz_gt
      have hdiv : (z - x)⁻¹ * (Φ z - Φ x) ≤ K * Φ x := by
        rw [inv_mul_le_iff₀ hpos]
        dsimp only [Φ] at h1 ⊢; linarith
      exact lt_of_le_of_lt hdiv hr₀)
    (by simp [Φ, hΨ0])
    (fun _ _ ↦ by ring_nf; exact le_rfl)
  have hΦT : Φ (T : ℝ) ≤ W * Real.exp (K * (T : ℝ)) := by
    have hg := hgron (T : ℝ) ⟨T.2, le_rfl⟩
    simpa [gronwallBound, hK.ne', Φ, hΨ0] using hg
  have hseg_T := hseg_diff T.2 le_rfl (q := T) Real.toNNReal_coe.ge
  dsimp only [Φ, y₁, y₂] at hΦT hseg_T
  exact hseg_T.trans (hΦT.trans_eq (mul_comm _ _))

end DeterministicPerturbation

/-! ### Condition `(A1-2)`: small-jump convergence in probability -/

section SmallJumpConvergence

variable {Ω : Type*} {n : ℕ} {r : ℝ}

/-- **Condition `(A1-2)`** (`arXiv:2509.01519`, Proposition 3.1, Eqs. `(3.8)`–`(3.12)`):
under `(H1)`, `(H2)`, and `hd.IsStable`, for every $\xi \in D_r$ and $t \ge 0$, the small-jump
solution $X^{\epsilon,\xi}_t$ converges in probability in $D_r$ to the deterministic solution
$X^\xi_t$ as $\epsilon \downarrow 0$. -/
theorem smallJumpSolution_tendstoInMeasure [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (Euc n × ℝ≥0)} {ν : Measure (Euc n)} (hν : IsLevyMeasure ν)
    (hprm : IsPoissonRandomMeasure P N (ν.prod nnvolume))
    (hr : 0 < r) {f : ExpCadlagPath n r → Euc n} (hf : IsLocalLipschitzDrift r f)
    (hf_meas : Measurable[cylindricalMeasurableSpace n r] f)
    (hd : WeakDissipativeData r f) (hstab : hd.IsStable)
    (ξ : ExpCadlagPath n r) (t : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun ε : ℝ ↦ P {ω | δ < ‖smallJumpSolution r f N ν ε ξ t ω - detSolution r f ξ t‖})
      (𝓝[>] 0) (𝓝 0) := by
  let := hprm.isProbabilityMeasure
  obtain ⟨K_gron, hK_pos, hgron_bdd⟩ :=
    norm_forcedDelaySol_sub_le_of_bdd hr hf hf_meas hd hstab ξ t
  let η₀ : ℝ≥0 := ⟨min 1 (δ / (K_gron + 1)), by positivity⟩
  have hη₀_pos : 0 < η₀ := Subtype.mk_lt_mk.mpr (lt_min zero_lt_one (div_pos hδ (by positivity)))
  have hη₀_le1 : (η₀ : ℝ) ≤ 1 := min_le_left _ _
  have hη₀_δ : K_gron * (η₀ : ℝ) < δ := by
    have h1 : (η₀ : ℝ) ≤ δ / (K_gron + 1) := min_le_right _ _
    have h2 : (K_gron + 1) * (η₀ : ℝ) ≤ δ := (le_div_iff₀' (by positivity)).mp h1
    nlinarith
  have h_sub : ∀ ε : ℝ,
      {ω | δ < ‖smallJumpSolution r f N ν ε ξ t ω - detSolution r f ξ t‖} ⊆
        {ω | ∃ s ≤ t, (η₀ : ℝ) < ‖smallJumpLevy N ν ε s ω‖} := by
    intro ε ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hnot
    push Not at hnot
    have hw_le1 : ∀ s ≤ t, ‖smallJumpLevy N ν ε s ω‖ ≤ 1 := fun s hs ↦
      (hnot s hs).trans hη₀_le1
    have hsup_le : sSup ((fun s : ℝ≥0 ↦ ‖smallJumpLevy N ν ε s ω‖) '' Set.Icc 0 t) ≤ (η₀ : ℝ) := by
      refine csSup_le ⟨_, ⟨0, ⟨le_rfl, t.2⟩, rfl⟩⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      exact hnot s hs.2
    have hsol_le :
        ‖smallJumpSolution r f N ν ε ξ t ω - detSolution r f ξ t‖ ≤ K_gron * (η₀ : ℝ) := by
      rw [smallJumpSolution_apply, detSolution_apply]
      exact (hgron_bdd (isCadlag_smallJumpLevy N ν ε ω) (smallJumpLevy_zero N ν ε ω) hw_le1).trans
        (mul_le_mul_of_nonneg_left hsup_le hK_pos.le)
    linarith [show δ < ‖smallJumpSolution r f N ν ε ξ t ω - detSolution r f ξ t‖ from hω]
  let C_η : ℝ≥0∞ := ((η₀ : ℝ≥0∞))⁻¹
  have hC_η : C_η ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.coe_ne_zero.mpr hη₀_pos.ne')
  have h_ev_le : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      P {ω | δ < ‖smallJumpSolution r f N ν ε ξ t ω - detSolution r f ξ t‖} ≤
        C_η * ENNReal.ofReal (Real.sqrt ((t : ℝ) *
          ∫ z in {z : Euc n | 0 < ‖z‖ ∧ ‖z‖ ≤ ε}, ‖z‖ ^ 2 ∂ν)) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hdoob := measure_exists_smallJumpLevy_gt_le hν hprm hε t hη₀_pos
    calc P {ω | δ < ‖smallJumpSolution r f N ν ε ξ t ω - detSolution r f ξ t‖}
        ≤ P {ω | ∃ s ≤ t, (η₀ : ℝ) < ‖smallJumpLevy N ν ε s ω‖} :=
          measure_mono (h_sub ε)
      _ = C_η * ((η₀ : ℝ≥0∞) * P {ω | ∃ s ≤ t, (η₀ : ℝ) < ‖smallJumpLevy N ν ε s ω‖}) := by
          dsimp only [C_η]
          rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hη₀_pos.ne')
            ENNReal.coe_ne_top, one_mul]
      _ ≤ C_η * ENNReal.ofReal (Real.sqrt ((t : ℝ) *
            ∫ z in {z : Euc n | 0 < ‖z‖ ∧ ‖z‖ ≤ ε}, ‖z‖ ^ 2 ∂ν)) :=
          mul_le_mul_of_nonneg_left hdoob zero_le
  have h_rhs_tend : Tendsto (fun ε : ℝ ↦
      C_η * ENNReal.ofReal (Real.sqrt ((t : ℝ) *
        ∫ z in {z : Euc n | 0 < ‖z‖ ∧ ‖z‖ ≤ ε}, ‖z‖ ^ 2 ∂ν))) (𝓝[>] 0) (𝓝 0) := by
    have hint0 := tendsto_integral_norm_sq_Ioc_small_zero hν zero_lt_one
    have hmul0 := hint0.const_mul (t : ℝ)
    rw [mul_zero] at hmul0
    have hsqrt0 := (Real.continuous_sqrt.tendsto 0).comp hmul0
    rw [Real.sqrt_zero] at hsqrt0
    have henn0 := (ENNReal.continuous_ofReal.tendsto 0).comp hsqrt0
    rw [ENNReal.ofReal_zero] at henn0
    have hprod0 := ENNReal.Tendsto.const_mul henn0 (Or.inr hC_η)
    simpa using hprod0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_rhs_tend
    (Eventually.of_forall fun _ ↦ zero_le) h_ev_le

end SmallJumpConvergence

/-! ### Pathwise coincidence before the first large jump time $\tau^1_\epsilon$ -/

section BeforeFirstLargeJump

variable {n : ℕ} {r : ℝ}

/-- Almost surely, $x^\xi_t(\omega) = X^{\epsilon,\xi}_t(\omega)$ for all
$t < \tau^1_\epsilon(\omega)$ before the first jump of size $> \epsilon$. -/
theorem fullSolution_eq_smallJumpSolution_before_firstLargeJumpTime
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (Euc n × ℝ≥0)} {ν : Measure (Euc n)}
    (hν : IsLevyMeasure ν) (hsym : IsSymmetricMeasure ν)
    (hprm : IsPoissonRandomMeasure P N (ν.prod nnvolume))
    (hr : 0 < r) {f : ExpCadlagPath n r → Euc n}
    (hf : IsLocalLipschitzDrift r f) (hf_meas : Measurable[cylindricalMeasurableSpace n r] f)
    (hd : WeakDissipativeData r f) (hstab : hd.IsStable)
    {ε : ℝ} (hε : 0 < ε) (ξ : ExpCadlagPath n r) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < firstLargeJumpTime N ε ω →
      fullSolution r f N ν ξ t ω = smallJumpSolution r f N ν ε ξ t ω := by
  filter_upwards [levyProcess_ae_eq_smallJumpLevy_before_firstLargeJumpTime hν hsym hprm hε] with
    ω hL t ht
  let y_full := forcedDelaySol r f ξ fun s ↦ levyProcess N ν s ω
  let y_small := forcedDelaySol r f ξ fun s ↦ smallJumpLevy N ν ε s ω
  have hsol_f := forcedDelaySol_spec hr hf hf_meas hd hstab ξ
    (isCadlag_levyProcess N ν ω) (levyProcess_zero N ν ω)
  have hsol_s := forcedDelaySol_spec hr hf hf_meas hd hstab ξ
    (isCadlag_smallJumpLevy N ν ε ω) (smallJumpLevy_zero N ν ε ω)
  have heq_y : ∀ s ≤ t, y_full s = y_small s :=
    hsol_f.eq_on_Iic hr hf hf_meas (levyProcess_zero N ν ω) (smallJumpLevy_zero N ν ε ω)
      (fun s hs ↦ hL s (lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hs) ht)) hsol_s
  have hy_f0 : y_full 0 = ξ ⟨0, le_rfl⟩ := hsol_f.at_zero (levyProcess_zero N ν ω)
  have hy_s0 : y_small 0 = ξ ⟨0, le_rfl⟩ := hsol_s.at_zero (smallJumpLevy_zero N ν ε ω)
  refine ExpCadlagPath.ext fun θ ↦ ?_
  rw [fullSolution_apply, smallJumpSolution_apply]
  rw [segment_apply hsol_f.1 hy_f0 t θ, segment_apply hsol_s.1 hy_s0 t θ]
  by_cases hle : (t : ℝ) + (θ : ℝ) ≤ 0
  · rw [splicePath_of_nonpos _ _ hle, splicePath_of_nonpos _ _ hle]
  · have hpos := not_le.mp hle
    rw [splicePath_of_pos _ _ hpos, splicePath_of_pos _ _ hpos]
    refine heq_y _ (Subtype.coe_le_coe.mp ?_)
    change (t : ℝ) + (θ : ℝ) ≤ (t : ℝ)
    linarith [show (θ : ℝ) ≤ 0 from θ.2]

end BeforeFirstLargeJump

end Papers.arxiv_2509_01519
