module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théo Leblanc, "Exponential moments for
   Hawkes processes under minimal assumptions", arXiv:2505.15253 (v1),
   https://arxiv.org/abs/2505.15253v1, DOI: https://doi.org/10.1214/24-ECP625. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15253.GelfandMatrix
public import Papers.arxiv_2505_15253.PredictableIntensity

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Integral
import Papers.arxiv_2505_15253.BranchingTreeMoments
import Papers.arxiv_2505_15253.ClusterPartition
import Papers.arxiv_2505_15253.ClusterRepresentation
import Papers.arxiv_2505_15253.ClusterSuperposition
import Papers.arxiv_2505_15253.ClusterTree
import Papers.arxiv_2505_15253.PoissonHawkes

/-!
# Exponential Moments for Stationary Linear Hawkes Processes (`arXiv:2505.15253v1`)

Formalizes the two main theorems of Théo Leblanc, *Exponential moments for Hawkes processes under
minimal assumptions* (`moment_exp_ECP_post_print.tex`):

* **Theorem 2 (, lines 181–186, 501–523)**:
  * `lintegral_erealExp_hawkesFunctionalENN_le`: extended Campbell/discretization bound for
    arbitrary measurable `f ≥ 0` with `periodicL1SupENN T f < ⊤`.
  * `integrable_exp_mul_hawkesFunctional`: Bochner integrability of `exp(ξ * N(f))` whenever
    `0 ≤ ξ` and `ξ * periodicL1Sup T f ≤ hawkesXi r K` (with `periodicL1SupENN T f < ⊤`).
  * `integral_exp_mul_hawkesFunctional_le` and `integral_exp_mul_hawkesFunctional_le_of_div`:
    explicit quantitative bound
    `E[exp(ξ * N(f))] ≤ exp((exp(ξ * |f|^∞_{1,T} * C_{r,K}) - 1) * T * ∑ m, μ m)`.
* **Theorem 1 (, , ,
  lines 143–166)**:
  * `integrable_exp_mul_hawkesCount_of_hawkesMatrixInGe`,
    `lintegral_erealExp_hawkesCount_le_rpow_of_hawkesMatrixInGe`: integrability for all
    `t ≤ hawkesXi r K` and arbitrary-bounded-set `EReal.exp` bound without measurability on `B`.
  * `integral_exp_mul_hawkesCount_le_rpow_of_hawkesMatrixInGe`:
    `E[exp(u * ξ_{r,K} * N(B))] ≤ exp((((1 + r) / (2 * r))^u - 1) * L * ∑ m, μ m)` for `u ∈ [0, 1]`.
  * `integral_exp_mul_hawkesCount_le_exp_of_hawkesMatrixInGe`:
    `E[exp(t * N(B))] ≤ exp((exp(t * C_{r,K}) - 1) * L * ∑ m, μ m)` for `0 ≤ t ≤ ξ_{r,K}`.
  * `exists_hawkesXi_integrable_exp_mul_hawkesCount`: under
    `SatisfiesAssumptionOne h`, existence of `ξ > 0` depending only on `h` such that
    `exp(ξ * N(B))` is integrable for every bounded measurable `B ⊆ ℝ`.
  * Univariate (`[Subsingleton M]`) and zero-interaction (`h = 0`) specializations (lines 162–166).

## Main declarations

* `integrable_exp_mul_hawkesFunctional`, `integral_exp_mul_hawkesFunctional_le`,
  `integral_exp_mul_hawkesFunctional_le_of_div`: Theorem 2.
* `integrable_exp_mul_hawkesCount_of_hawkesMatrixInGe`,
  `integral_exp_mul_hawkesCount_le_rpow_of_hawkesMatrixInGe`,
  `integral_exp_mul_hawkesCount_le_exp_of_hawkesMatrixInGe`,
  `exists_hawkesXi_integrable_exp_mul_hawkesCount`: Theorem 1.
* `integral_exp_mul_hawkesCount_le_of_subsingleton`,
  `integral_exp_mul_hawkesCount_zero_le`: univariate and zero-interaction corollaries.

## Source correspondence

Corresponds to `moment_exp_ECP_post_print.tex`:
* Theorem 1 (, , ,
  lines 143–166, 254–440): `exists_hawkesXi_integrable_exp_mul_hawkesCount`,
  `integrable_exp_mul_hawkesCount_of_hawkesMatrixInGe`,
  `integral_exp_mul_hawkesCount_le_rpow_of_hawkesMatrixInGe`,
  `integral_exp_mul_hawkesCount_le_exp_of_hawkesMatrixInGe`.
* Theorem 2 (, lines 181–186, 501–523):
  `integrable_exp_mul_hawkesFunctional`, `integral_exp_mul_hawkesFunctional_le`,
  `integral_exp_mul_hawkesFunctional_le_of_div`.
-/

@[expose] public section

noncomputable section

open Bornology Filter Function MeasureTheory Set TopologicalSpace ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2505_15253

/-! ### 1. Discretization and cluster exponential moment engine -/

section FunctionalEngine

private lemma measurable_clusterFunctionalENN_shift {M : Type*} [Fintype M] (m₀ : M)
    {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable fun p : ℝ × ClusterSample M ↦
      clusterFunctionalENN (clusterTree m₀) (clusterBirthDate m₀ 0)
        (fun y ↦ f (y + p.1)) p.2 := by
  have heq : (fun p : ℝ × ClusterSample M ↦
        clusterFunctionalENN (clusterTree m₀) (clusterBirthDate m₀ 0)
          (fun y ↦ f (y + p.1)) p.2) =
      fun p : ℝ × ClusterSample M ↦ ∑' u : List ℕ,
        {q : ℝ × ClusterSample M | u ∈ clusterTree m₀ q.2}.indicator
          (fun q : ℝ × ClusterSample M ↦
            ENNReal.ofReal (f (({γ' : ClusterSample M | u ∈ clusterTree m₀ γ'}.indicator
              (fun γ' ↦ clusterBirthDate m₀ 0 γ' u) q.2) + q.1))) p := by
    ext ⟨x, γ⟩
    simp only [clusterFunctionalENN_def]
    refine tsum_congr fun u ↦ ?_
    by_cases hu : u ∈ clusterTree m₀ γ
    · have h1 : (x, γ) ∈ {q : ℝ × ClusterSample M | u ∈ clusterTree m₀ q.2} := hu
      have h2 : γ ∈ {γ' : ClusterSample M | u ∈ clusterTree m₀ γ'} := hu
      rw [Set.indicator_of_mem h2, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · have h1 : (x, γ) ∉ {q : ℝ × ClusterSample M | u ∈ clusterTree m₀ q.2} := hu
      have h2 : γ ∉ {γ' : ClusterSample M | u ∈ clusterTree m₀ γ'} := hu
      rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem h1]
  rw [heq]
  refine Measurable.tsum fun u ↦ Measurable.indicator ?_ ?_
  · exact ENNReal.measurable_ofReal.comp
      (hf.comp (((measurable_indicator_clusterBirthDate m₀ 0 u).comp measurable_snd).add
        measurable_fst))
  · exact (measurableSet_clusterTree m₀ u).preimage measurable_snd

private lemma lintegral_eq_setLIntegral_Ico_tsum_int {Φ : ℝ → ℝ≥0∞} (hΦ : Measurable Φ)
    {T : ℝ} (hT : 0 < T) :
    ∫⁻ x : ℝ, Φ x ∂volume =
      ∫⁻ t in Set.Ico 0 T, ∑' n : ℤ, Φ (t + (n : ℝ) * T) ∂volume := by
  let I (n : ℤ) : Set ℝ := Set.Ico ((n : ℝ) * T) (((n : ℝ) + 1) * T)
  have hIm (n : ℤ) : MeasurableSet (I n) := measurableSet_Ico
  have hIdisj : Pairwise (Disjoint on I) := by
    intro n₁ n₂ hne
    change Disjoint (I n₁) (I n₂)
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hlt₁ : (n₁ : ℝ) * T < ((n₂ : ℝ) + 1) * T := hx₁.1.trans_lt hx₂.2
    have hlt₂ : (n₂ : ℝ) * T < ((n₁ : ℝ) + 1) * T := hx₂.1.trans_lt hx₁.2
    have hl₁ : (n₁ : ℝ) < (n₂ : ℝ) + 1 := lt_of_mul_lt_mul_right hlt₁ hT.le
    have hl₂ : (n₂ : ℝ) < (n₁ : ℝ) + 1 := lt_of_mul_lt_mul_right hlt₂ hT.le
    have hi₁ : n₁ < n₂ + 1 := by exact_mod_cast hl₁
    have hi₂ : n₂ < n₁ + 1 := by exact_mod_cast hl₂
    exact hne (by omega)
  have hIcov : (⋃ n : ℤ, I n) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, I, Set.mem_Ico]
    refine ⟨⌊x / T⌋, ?_, ?_⟩
    · exact (le_div_iff₀ hT).mp (Int.floor_le (x / T))
    · exact (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (x / T))
  have hsplit : ∫⁻ x : ℝ, Φ x ∂volume = ∑' n : ℤ, ∫⁻ x in I n, Φ x ∂volume := by
    calc ∫⁻ x : ℝ, Φ x ∂volume
        = ∫⁻ x in (⋃ n : ℤ, I n), Φ x ∂volume := by rw [hIcov, Measure.restrict_univ]
      _ = ∑' n : ℤ, ∫⁻ x in I n, Φ x ∂volume := lintegral_iUnion hIm hIdisj Φ
  have hshift (n : ℤ) : ∫⁻ x in I n, Φ x ∂volume =
      ∫⁻ t in Set.Ico 0 T, Φ (t + (n : ℝ) * T) ∂volume := by
    rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico,
      ← lintegral_add_right_eq_self (fun x ↦ (I n).indicator Φ x) ((n : ℝ) * T)]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ Set.Ico 0 T
    · have ht' : t + (n : ℝ) * T ∈ I n := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht']
    · rw [Set.indicator_of_notMem ht,
        Set.indicator_of_notMem (fun hmem ↦ ht ⟨by linarith [hmem.1], by linarith [hmem.2]⟩)]
  rw [hsplit]
  simp_rw [hshift]
  exact (lintegral_tsum fun n : ℤ ↦
    (hΦ.comp (measurable_id.add measurable_const)).aemeasurable).symm

/-- Extended nonnegative (`EReal.exp`) exponential-moment upper bound for `hawkesFunctionalENN`
under `HawkesMatrixInGe h r K` (`0 < r < 1`) and `periodicL1SupENN T f < ⊤`. -/
theorem lintegral_erealExp_hawkesFunctionalENN_le {Ω M : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype M] {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {μ : M → ℝ≥0} {h : M → M → ℝ≥0 → ℝ≥0}
    {N : Ω → M → PointConfig ℝ} (hH : IsHawkesProcess P ℱ μ h N)
    (hstat : IsStationaryPointProcess P N) {r K : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hGe : HawkesMatrixInGe h r K) {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf_m : Measurable f)
    (hf_nn : ∀ x : ℝ, 0 ≤ f x) (hsup_lt : periodicL1SupENN T f < ⊤) {ξ : ℝ} (hξ0 : 0 ≤ ξ)
    (hxi_le : ξ * periodicL1Sup T f ≤ hawkesXi r K) :
    ∫⁻ ω, EReal.exp ((ENNReal.ofReal ξ * hawkesFunctionalENN N f ω : ℝ≥0∞) : EReal) ∂P ≤
      ENNReal.ofReal (Real.exp ((Real.exp (ξ * periodicL1Sup T f * hawkesC r K) - 1) * T *
        ∑ m : M, (μ m : ℝ))) := by
  have _ := hH.isProbabilityMeasure
  let _ : MeasurableSpace Ω := mΩ
  let _ : MeasurableSpace M := ⊤
  have hA1 : SatisfiesAssumptionOne h := hGe.satisfiesAssumptionOne hr1
  have hId : IdentDistrib N hawkesClusterPointConfig P (hawkesClusterProcessLaw μ h) :=
    identDistrib_hawkesClusterPointConfig_of_isHawkesProcess hH hstat hA1
  let G_fn : (M → PointConfig ℝ) → ℝ≥0∞ :=
    fun X ↦ EReal.exp ((ENNReal.ofReal ξ * hawkesFunctionalENN id f X : ℝ≥0∞) : EReal)
  have hG_meas : Measurable G_fn :=
    (ENNReal.continuous_exp.comp continuous_coe_ennreal_ereal).measurable.comp
      (measurable_const.mul (measurable_hawkesFunctionalENN (fun m ↦ measurable_pi_apply m) hf_m))
  have hlhs_eq :
      (∫⁻ ω, EReal.exp ((ENNReal.ofReal ξ * hawkesFunctionalENN N f ω : ℝ≥0∞) : EReal) ∂P) =
        ∫⁻ Ξ, EReal.exp ((ENNReal.ofReal ξ *
          hawkesFunctionalENN hawkesClusterPointConfig f Ξ : ℝ≥0∞) : EReal)
          ∂hawkesClusterProcessLaw μ h := by
    have hN_m : Measurable N := measurable_pi_iff.mpr hH.measurable_process
    calc ∫⁻ ω, EReal.exp ((ENNReal.ofReal ξ * hawkesFunctionalENN N f ω : ℝ≥0∞) : EReal) ∂P
        = ∫⁻ ω, G_fn (N ω) ∂P := rfl
      _ = ∫⁻ X, G_fn X ∂(P.map N) := (lintegral_map hG_meas hN_m).symm
      _ = ∫⁻ X, G_fn X ∂((hawkesClusterProcessLaw μ h).map hawkesClusterPointConfig) := by
          rw [hId.map_eq]
      _ = ∫⁻ Ξ, G_fn (hawkesClusterPointConfig Ξ) ∂hawkesClusterProcessLaw μ h :=
          lintegral_map hG_meas measurable_hawkesClusterPointConfig
      _ = _ := rfl
  rw [hlhs_eq, lintegral_erealExp_hawkesFunctionalENN_hawkesClusterPointConfig μ hA1 hf_m]
  let ξ' : ℝ := ξ * periodicL1Sup T f
  have hξ'0 : 0 ≤ ξ' := mul_nonneg hξ0 (periodicL1Sup_nonneg T f)
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (ξ' * hawkesC r K) :=
    Real.one_le_exp (mul_nonneg hξ'0 (hawkesC_pos hr1 hGe.inGelfandClass.K_nonneg).le)
  have hbranch (m : M) :
      ∫⁻ x : ℝ, ((∫⁻ γ, EReal.exp ((ENNReal.ofReal ξ *
          clusterFunctionalENN (clusterTree m) (clusterBirthDate m 0)
            (fun y ↦ f (y + x)) γ : ℝ≥0∞) : EReal) ∂poissonClusterMeasure h) - 1) ∂volume ≤
        ENNReal.ofReal ((Real.exp (ξ' * hawkesC r K) - 1) * T) := by
    let Φ (x : ℝ) : ℝ≥0∞ := (∫⁻ γ, EReal.exp ((ENNReal.ofReal ξ *
      clusterFunctionalENN (clusterTree m) (clusterBirthDate m 0)
        (fun y ↦ f (y + x)) γ : ℝ≥0∞) : EReal) ∂poissonClusterMeasure h) - 1
    have hΦ_meas : Measurable Φ := by
      have hm_j : Measurable fun p : ℝ × ClusterSample M ↦ EReal.exp ((ENNReal.ofReal ξ *
          clusterFunctionalENN (clusterTree m) (clusterBirthDate m 0)
            (fun y ↦ f (y + p.1)) p.2 : ℝ≥0∞) : EReal) :=
        (ENNReal.continuous_exp.comp continuous_coe_ennreal_ereal).measurable.comp
          (measurable_const.mul (measurable_clusterFunctionalENN_shift m hf_m))
      exact hm_j.lintegral_prod_right'.sub measurable_const
    have hCl := isPoissonCluster_canonical hA1.hawkesL1NormENN_lt_top m 0
    have hfin : ∀ᵐ γ ∂poissonClusterMeasure h, (clusterTree m γ).Finite :=
      ae_finite_of_isPoissonGWTree hCl.2.1 hr0 hr1 hGe.inGelfandClass
    have hΦ_eq (s : ℝ) : Φ s = ∫⁻ γ, ENNReal.ofReal (Real.exp (ξ * (clusterFunctionalENN
        (clusterTree m) (clusterBirthDate m 0) (fun y ↦ f (y + s)) γ).toReal) - 1)
        ∂poissonClusterMeasure h := by
      have hge_one : ∀ᵐ γ ∂poissonClusterMeasure h, (1 : ℝ≥0∞) ≤
          EReal.exp ((ENNReal.ofReal ξ * clusterFunctionalENN (clusterTree m)
            (clusterBirthDate m 0) (fun y ↦ f (y + s)) γ : ℝ≥0∞) : EReal) :=
        Eventually.of_forall fun _ ↦ EReal.one_le_exp_iff.mpr (EReal.coe_ennreal_nonneg _)
      have hsub : Φ s = ∫⁻ γ, (EReal.exp ((ENNReal.ofReal ξ * clusterFunctionalENN
          (clusterTree m) (clusterBirthDate m 0) (fun y ↦ f (y + s)) γ : ℝ≥0∞) : EReal) - 1)
          ∂poissonClusterMeasure h := by
        dsimp only [Φ]
        rw [lintegral_sub measurable_const (by simp) hge_one, lintegral_const, measure_univ,
          mul_one]
      rw [hsub]
      refine lintegral_congr_ae ?_
      filter_upwards [hfin] with γ hfinγ
      let val : ℝ≥0∞ :=
        clusterFunctionalENN (clusterTree m) (clusterBirthDate m 0) (fun y ↦ f (y + s)) γ
      have hval_lt : val < ⊤ := by
        dsimp only [val]
        rw [clusterFunctionalENN_eq_sum_of_finite hfinγ]
        exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top
      have hval_eq : val = ENNReal.ofReal val.toReal := (ENNReal.ofReal_toReal hval_lt.ne).symm
      change EReal.exp ((ENNReal.ofReal ξ * val : ℝ≥0∞) : EReal) - 1 =
        ENNReal.ofReal (Real.exp (ξ * val.toReal) - 1)
      rw [hval_eq, ← ENNReal.ofReal_mul hξ0, EReal.coe_ennreal_ofReal,
        max_eq_left (mul_nonneg hξ0 ENNReal.toReal_nonneg), EReal.exp_coe,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ zero_le_one,
        ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    have htsum_le (t : ℝ) : ∑' n : ℤ, Φ (t + (n : ℝ) * T) ≤
        ∫⁻ γ, ENNReal.ofReal (Real.exp (ξ' * ((clusterTree m γ).ncard : ℝ)) - 1)
          ∂poissonClusterMeasure h := by
      simp_rw [hΦ_eq]
      exact tsum_int_lintegral_exp_clusterFunctionalENN_sub_one_le hCl hfin hf_m hf_nn hξ0 hsup_lt
    have hGW_int : Integrable (fun γ : ClusterSample M ↦
        Real.exp (ξ' * ((clusterTree m γ).ncard : ℝ))) (poissonClusterMeasure h) :=
      integrable_exp_mul_ncard_of_isPoissonGWTree hCl.2.1 hr0 hr1 hGe.inGelfandClass hxi_le
    have hGW_bd : ∫ γ, Real.exp (ξ' * ((clusterTree m γ).ncard : ℝ))
        ∂poissonClusterMeasure h ≤ Real.exp (ξ' * hawkesC r K) :=
      integral_exp_mul_ncard_le_of_isPoissonGWTree hCl.2.1 hr0 hr1 hGe.inGelfandClass hξ'0 hxi_le
    have hGW_enn :
        (∫⁻ γ, ENNReal.ofReal (Real.exp (ξ' * ((clusterTree m γ).ncard : ℝ)) - 1)
          ∂poissonClusterMeasure h) ≤
        ENNReal.ofReal (Real.exp (ξ' * hawkesC r K) - 1) := by
      have hint_sub : Integrable (fun γ : ClusterSample M ↦
          Real.exp (ξ' * ((clusterTree m γ).ncard : ℝ)) - 1) (poissonClusterMeasure h) :=
        hGW_int.sub (integrable_const _)
      have hnn_sub : ∀ᵐ γ ∂poissonClusterMeasure h,
          0 ≤ Real.exp (ξ' * ((clusterTree m γ).ncard : ℝ)) - 1 :=
        Eventually.of_forall fun _ ↦
          sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hξ'0 (Nat.cast_nonneg _)))
      rw [← ofReal_integral_eq_lintegral_ofReal hint_sub hnn_sub,
        integral_sub hGW_int (integrable_const _), integral_const, probReal_univ, one_smul]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_right hGW_bd 1)
    calc ∫⁻ x : ℝ, Φ x ∂volume
        = ∫⁻ t in Set.Ico 0 T, ∑' n : ℤ, Φ (t + (n : ℝ) * T) ∂volume :=
          lintegral_eq_setLIntegral_Ico_tsum_int hΦ_meas hT
      _ ≤ ∫⁻ _ in Set.Ico 0 T, ENNReal.ofReal (Real.exp (ξ' * hawkesC r K) - 1) ∂volume :=
          setLIntegral_mono' measurableSet_Ico fun t _ ↦ (htsum_le t).trans hGW_enn
      _ = ENNReal.ofReal (Real.exp (ξ' * hawkesC r K) - 1) * volume (Set.Ico 0 T) :=
          setLIntegral_const _ _
      _ = ENNReal.ofReal ((Real.exp (ξ' * hawkesC r K) - 1) * T) := by
          rw [Real.volume_Ico, sub_zero, ← ENNReal.ofReal_mul (sub_nonneg.mpr hexp_ge1)]
  have hsum_le :
      (∑ m : M, (μ m : ℝ≥0∞) * ∫⁻ x : ℝ, ((∫⁻ γ, EReal.exp ((ENNReal.ofReal ξ *
          clusterFunctionalENN (clusterTree m) (clusterBirthDate m 0)
            (fun y ↦ f (y + x)) γ : ℝ≥0∞) : EReal) ∂poissonClusterMeasure h) - 1) ∂volume) ≤
        ENNReal.ofReal ((Real.exp (ξ' * hawkesC r K) - 1) * T * ∑ m : M, (μ m : ℝ)) := by
    calc (∑ m : M, (μ m : ℝ≥0∞) * ∫⁻ x : ℝ, ((∫⁻ γ, EReal.exp ((ENNReal.ofReal ξ *
          clusterFunctionalENN (clusterTree m) (clusterBirthDate m 0)
            (fun y ↦ f (y + x)) γ : ℝ≥0∞) : EReal) ∂poissonClusterMeasure h) - 1) ∂volume)
        ≤ ∑ m : M, (μ m : ℝ≥0∞) * ENNReal.ofReal ((Real.exp (ξ' * hawkesC r K) - 1) * T) :=
          Finset.sum_le_sum fun m _ ↦ mul_le_mul_right (hbranch m) _
      _ = ENNReal.ofReal ((Real.exp (ξ' * hawkesC r K) - 1) * T * ∑ m : M, (μ m : ℝ)) := by
          simp_rw [← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
            ← ENNReal.ofReal_sum_of_nonneg fun m _ ↦
              mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg (sub_nonneg.mpr hexp_ge1) hT.le)]
          congr 1; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hexp_nn : 0 ≤ (Real.exp (ξ' * hawkesC r K) - 1) * T * ∑ m : M, (μ m : ℝ) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hexp_ge1) hT.le)
      (Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _)
  refine (EReal.exp_monotone (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hsum_le)).trans_eq ?_
  rw [EReal.coe_ennreal_ofReal, max_eq_left hexp_nn, EReal.exp_coe]

end FunctionalEngine

/-! ### 2. Functional exponential moments (Theorem 2, ) -/

section FunctionalTheorem

/-- **Theorem 2, integrability**: under `HawkesMatrixInGe h r K`
(`0 < r < 1`), for any stationary multivariate Hawkes process `N`, any `T > 0`, any Borel
measurable `f ≥ 0` with `periodicL1SupENN T f < ⊤`, and any `0 ≤ ξ` satisfying
`ξ * periodicL1Sup T f ≤ hawkesXi r K`, the exponential `ω ↦ exp (ξ * hawkesFunctional N f ω)` is
Bochner integrable. -/
theorem integrable_exp_mul_hawkesFunctional {Ω M : Type*} {mΩ : MeasurableSpace Ω} [Fintype M]
    {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {μ : M → ℝ≥0} {h : M → M → ℝ≥0 → ℝ≥0}
    {N : Ω → M → PointConfig ℝ} (hH : IsHawkesProcess P ℱ μ h N)
    (hstat : IsStationaryPointProcess P N) {r K : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hGe : HawkesMatrixInGe h r K) {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf_m : Measurable f)
    (hf_nn : ∀ x : ℝ, 0 ≤ f x) (hsup_lt : periodicL1SupENN T f < ⊤) {ξ : ℝ} (hξ0 : 0 ≤ ξ)
    (hxi_le : ξ * periodicL1Sup T f ≤ hawkesXi r K) :
    Integrable (fun ω ↦ Real.exp (ξ * hawkesFunctional N f ω)) P := by
  have _ := hH.isProbabilityMeasure
  let _ : MeasurableSpace Ω := mΩ
  by_cases hξ_eq : ξ = 0
  · subst hξ_eq; simp
  · have hξ_pos : 0 < ξ := lt_of_le_of_ne hξ0 (Ne.symm hξ_eq)
    have hbd := lintegral_erealExp_hawkesFunctionalENN_le hH hstat hr0 hr1 hGe hT hf_m hf_nn
      hsup_lt hξ0 hxi_le
    have hlt_top :
        ∫⁻ ω, EReal.exp ((ENNReal.ofReal ξ * hawkesFunctionalENN N f ω : ℝ≥0∞) : EReal) ∂P < ⊤ :=
      hbd.trans_lt ENNReal.ofReal_lt_top
    have hm_exp : Measurable fun ω ↦
        EReal.exp ((ENNReal.ofReal ξ * hawkesFunctionalENN N f ω : ℝ≥0∞) : EReal) :=
      (ENNReal.continuous_exp.comp continuous_coe_ennreal_ereal).measurable.comp
        (measurable_const.mul (measurable_hawkesFunctionalENN hH.measurable_process hf_m))
    have hae_fin : ∀ᵐ ω ∂P, hawkesFunctionalENN N f ω < ⊤ := by
      filter_upwards [ae_lt_top hm_exp hlt_top.ne] with ω hω
      by_contra hnot
      have htop : hawkesFunctionalENN N f ω = ⊤ := top_unique (not_lt.mp hnot)
      have hof_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ξ := ENNReal.ofReal_pos.mpr hξ_pos
      rw [htop, ENNReal.mul_top hof_pos.ne'] at hω
      simp at hω
    have hae_real :
        (fun ω ↦ Real.exp (ξ * hawkesFunctional N f ω)) =ᵐ[P]
          fun ω ↦ Real.exp (ξ * (hawkesFunctionalENN N f ω).toReal) := by
      filter_upwards [hae_fin] with ω hω
      have hval :=
        congrArg ENNReal.toReal (ofReal_hawkesFunctional_eq_hawkesFunctionalENN N hf_nn hω)
      rw [ENNReal.toReal_ofReal (hawkesFunctional_nonneg N hf_nn ω)] at hval
      rw [hval]
    have haes : AEStronglyMeasurable (fun ω ↦ Real.exp (ξ * hawkesFunctional N f ω)) P :=
      ((Real.continuous_exp.measurable.comp (measurable_const.mul
        (ENNReal.measurable_toReal.comp
          (measurable_hawkesFunctionalENN hH.measurable_process hf_m)))).aestronglyMeasurable).congr
        hae_real.symm
    refine ⟨haes, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hae_enn :
        (fun ω ↦ ‖Real.exp (ξ * hawkesFunctional N f ω)‖ₑ) =ᵐ[P]
          fun ω ↦ EReal.exp ((ENNReal.ofReal ξ * hawkesFunctionalENN N f ω : ℝ≥0∞) : EReal) := by
      filter_upwards [hae_fin] with ω hω
      rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le,
        ← ofReal_hawkesFunctional_eq_hawkesFunctionalENN N hf_nn hω,
        ← ENNReal.ofReal_mul hξ0, EReal.coe_ennreal_ofReal,
        max_eq_left (mul_nonneg hξ0 (hawkesFunctional_nonneg N hf_nn ω)), EReal.exp_coe]
    rwa [lintegral_congr_ae hae_enn]

/-- **Theorem 2**: under `HawkesMatrixInGe h r K` (`0 < r < 1`), for any
stationary multivariate Hawkes process `N`, any `T > 0`, any Borel measurable `f ≥ 0` with
`periodicL1SupENN T f < ⊤`, and any `0 ≤ ξ` satisfying `ξ * periodicL1Sup T f ≤ hawkesXi r K`,
`E[exp(ξ * N(f))] ≤ exp((exp(ξ * |f|^∞_{1,T} * C_{r,K}) - 1) * T * ∑ m, μ m)`. -/
theorem integral_exp_mul_hawkesFunctional_le {Ω M : Type*} {mΩ : MeasurableSpace Ω} [Fintype M]
    {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {μ : M → ℝ≥0} {h : M → M → ℝ≥0 → ℝ≥0}
    {N : Ω → M → PointConfig ℝ} (hH : IsHawkesProcess P ℱ μ h N)
    (hstat : IsStationaryPointProcess P N) {r K : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hGe : HawkesMatrixInGe h r K) {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf_m : Measurable f)
    (hf_nn : ∀ x : ℝ, 0 ≤ f x) (hsup_lt : periodicL1SupENN T f < ⊤) {ξ : ℝ} (hξ0 : 0 ≤ ξ)
    (hxi_le : ξ * periodicL1Sup T f ≤ hawkesXi r K) :
    ∫ ω, Real.exp (ξ * hawkesFunctional N f ω) ∂P ≤
      Real.exp ((Real.exp (ξ * periodicL1Sup T f * hawkesC r K) - 1) * T * ∑ m : M, (μ m : ℝ)) := by
  have _ := hH.isProbabilityMeasure
  let _ : MeasurableSpace Ω := mΩ
  by_cases hξ_eq : ξ = 0
  · subst hξ_eq; simp [probReal_univ]
  · have hξ_pos : 0 < ξ := lt_of_le_of_ne hξ0 (Ne.symm hξ_eq)
    have hint := integrable_exp_mul_hawkesFunctional hH hstat hr0 hr1 hGe hT hf_m hf_nn hsup_lt
      hξ0 hxi_le
    have hbd := lintegral_erealExp_hawkesFunctionalENN_le hH hstat hr0 hr1 hGe hT hf_m hf_nn
      hsup_lt hξ0 hxi_le
    have hlt_top :
        ∫⁻ ω, EReal.exp ((ENNReal.ofReal ξ * hawkesFunctionalENN N f ω : ℝ≥0∞) : EReal) ∂P < ⊤ :=
      hbd.trans_lt ENNReal.ofReal_lt_top
    have hm_exp : Measurable fun ω ↦
        EReal.exp ((ENNReal.ofReal ξ * hawkesFunctionalENN N f ω : ℝ≥0∞) : EReal) :=
      (ENNReal.continuous_exp.comp continuous_coe_ennreal_ereal).measurable.comp
        (measurable_const.mul (measurable_hawkesFunctionalENN hH.measurable_process hf_m))
    have hae_fin : ∀ᵐ ω ∂P, hawkesFunctionalENN N f ω < ⊤ := by
      filter_upwards [ae_lt_top hm_exp hlt_top.ne] with ω hω
      by_contra hnot
      have htop : hawkesFunctionalENN N f ω = ⊤ := top_unique (not_lt.mp hnot)
      have hof_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ξ := ENNReal.ofReal_pos.mpr hξ_pos
      rw [htop, ENNReal.mul_top hof_pos.ne'] at hω
      simp at hω
    have hae_enn :
        (fun ω ↦ ENNReal.ofReal (Real.exp (ξ * hawkesFunctional N f ω))) =ᵐ[P]
          fun ω ↦ EReal.exp ((ENNReal.ofReal ξ * hawkesFunctionalENN N f ω : ℝ≥0∞) : EReal) := by
      filter_upwards [hae_fin] with ω hω
      rw [← ofReal_hawkesFunctional_eq_hawkesFunctionalENN N hf_nn hω,
        ← ENNReal.ofReal_mul hξ0, EReal.coe_ennreal_ofReal,
        max_eq_left (mul_nonneg hξ0 (hawkesFunctional_nonneg N hf_nn ω)), EReal.exp_coe]
    have hof_le :
        ENNReal.ofReal (∫ ω, Real.exp (ξ * hawkesFunctional N f ω) ∂P) ≤
          ENNReal.ofReal (Real.exp ((Real.exp (ξ * periodicL1Sup T f * hawkesC r K) - 1) * T *
            ∑ m : M, (μ m : ℝ))) := by
      have hnn : ∀ᵐ ω ∂P, 0 ≤ Real.exp (ξ * hawkesFunctional N f ω) :=
        Eventually.of_forall fun _ ↦ (Real.exp_pos _).le
      rw [ofReal_integral_eq_lintegral_ofReal hint hnn, lintegral_congr_ae hae_enn]
      exact hbd
    exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hof_le

/-- **Theorem 2 division-form**: explicit `0 ≤ ξ ≤ ξ_{r,K} / |f|^∞_{1,T}`
statement when `0 < |f|^∞_{1,T}`. -/
theorem integral_exp_mul_hawkesFunctional_le_of_div {Ω M : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype M] {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {μ : M → ℝ≥0} {h : M → M → ℝ≥0 → ℝ≥0}
    {N : Ω → M → PointConfig ℝ} (hH : IsHawkesProcess P ℱ μ h N)
    (hstat : IsStationaryPointProcess P N) {r K : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hGe : HawkesMatrixInGe h r K) {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf_m : Measurable f)
    (hf_nn : ∀ x : ℝ, 0 ≤ f x) (hsup_lt : periodicL1SupENN T f < ⊤)
    (hsup_pos : 0 < periodicL1Sup T f) {ξ : ℝ} (hξ0 : 0 ≤ ξ)
    (hξ_le : ξ ≤ hawkesXi r K / periodicL1Sup T f) :
    ∫ ω, Real.exp (ξ * hawkesFunctional N f ω) ∂P ≤
      Real.exp ((Real.exp (ξ * periodicL1Sup T f * hawkesC r K) - 1) * T * ∑ m : M, (μ m : ℝ)) :=
  integral_exp_mul_hawkesFunctional_le hH hstat hr0 hr1 hGe hT hf_m hf_nn hsup_lt hξ0
    ((le_div_iff₀ hsup_pos).mp hξ_le)

end FunctionalTheorem

/-! ### 3. Counting exponential moments (Theorem 1, ) -/

section CountingTheorem

/-- **Theorem 1, arbitrary-bounded-set extended exponential bound**: for any bounded set
`B ⊆ [s, s + L)` (`L > 0`, without requiring `MeasurableSet B`) and `0 ≤ t ≤ hawkesXi r K`,
`∫⁻ ω, EReal.exp ((ENNReal.ofReal t * hawkesCount N B ω : ℝ≥0∞) : EReal) ∂P ≤
  ENNReal.ofReal (exp ((exp (t * C_{r,K}) - 1) * L * ∑ m, μ m))`. -/
theorem lintegral_erealExp_hawkesCount_le_of_hawkesMatrixInGe {Ω M : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype M] {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {μ : M → ℝ≥0} {h : M → M → ℝ≥0 → ℝ≥0}
    {N : Ω → M → PointConfig ℝ} (hH : IsHawkesProcess P ℱ μ h N)
    (hstat : IsStationaryPointProcess P N) {r K : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hGe : HawkesMatrixInGe h r K) {s L : ℝ} (hL : 0 < L) {B : Set ℝ}
    (hB : B ⊆ Set.Ico s (s + L)) {t : ℝ} (ht0 : 0 ≤ t) (ht_le : t ≤ hawkesXi r K) :
    ∫⁻ ω, EReal.exp ((ENNReal.ofReal t * (hawkesCount N B ω : ℝ≥0∞) : ℝ≥0∞) : EReal) ∂P ≤
      ENNReal.ofReal (Real.exp ((Real.exp (t * hawkesC r K) - 1) * L * ∑ m : M, (μ m : ℝ))) := by
  let f : ℝ → ℝ := (Set.Ico s (s + L)).indicator 1
  have hf_m : Measurable f := measurable_const.indicator measurableSet_Ico
  have hf_nn : ∀ x : ℝ, 0 ≤ f x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hsup_le_one : periodicL1SupENN L f ≤ 1 := periodicL1SupENN_indicator_le_one hL Subset.rfl
  have hsup_lt : periodicL1SupENN L f < ⊤ := hsup_le_one.trans_lt ENNReal.one_lt_top
  have hsup_real : periodicL1Sup L f ≤ 1 := by
    rw [periodicL1Sup_def, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top hsup_le_one
  have hxi_le : t * periodicL1Sup L f ≤ hawkesXi r K :=
    (mul_le_of_le_one_right ht0 hsup_real).trans ht_le
  have hmono_pt (ω : Ω) :
      EReal.exp ((ENNReal.ofReal t * (hawkesCount N B ω : ℝ≥0∞) : ℝ≥0∞) : EReal) ≤
        EReal.exp ((ENNReal.ofReal t * hawkesFunctionalENN N f ω : ℝ≥0∞) : EReal) := by
    refine EReal.exp_monotone (EReal.coe_ennreal_le_coe_ennreal_iff.mpr ?_)
    rw [hawkesFunctionalENN_indicator_one N (Metric.isBounded_Ico s (s + L)) ω]
    refine mul_le_mul_right ?_ _
    exact_mod_cast hawkesCount_mono N hB (Metric.isBounded_Ico s (s + L)) ω
  have hbd := lintegral_erealExp_hawkesFunctionalENN_le hH hstat hr0 hr1 hGe hL hf_m hf_nn hsup_lt
    ht0 hxi_le
  have hexp_le : Real.exp ((Real.exp (t * periodicL1Sup L f * hawkesC r K) - 1) * L *
        ∑ m : M, (μ m : ℝ)) ≤
      Real.exp ((Real.exp (t * hawkesC r K) - 1) * L * ∑ m : M, (μ m : ℝ)) := by
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right ht0 hsup_real)
        (hawkesC_pos hr1 hGe.inGelfandClass.K_nonneg).le)) 1) hL.le)
      (Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _))
  exact (lintegral_mono hmono_pt).trans (hbd.trans (ENNReal.ofReal_le_ofReal hexp_le))

/-- **Theorem 1, integrability**: under `HawkesMatrixInGe h r K`
(`0 < r < 1`), for any stationary multivariate Hawkes process `N`, any bounded measurable
`B ⊆ ℝ`, and any `t ≤ hawkesXi r K`, `ω ↦ exp (t * hawkesCount N B ω)` is Bochner integrable. -/
theorem integrable_exp_mul_hawkesCount_of_hawkesMatrixInGe {Ω M : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype M] {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {μ : M → ℝ≥0} {h : M → M → ℝ≥0 → ℝ≥0}
    {N : Ω → M → PointConfig ℝ} (hH : IsHawkesProcess P ℱ μ h N)
    (hstat : IsStationaryPointProcess P N) {r K : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hGe : HawkesMatrixInGe h r K) {B : Set ℝ} (hB_bdd : IsBounded B) (hB_meas : MeasurableSet B)
    {t : ℝ} (ht_le : t ≤ hawkesXi r K) :
    Integrable (fun ω ↦ Real.exp (t * (hawkesCount N B ω : ℝ))) P := by
  have _ := hH.isProbabilityMeasure
  let _ : MeasurableSpace Ω := mΩ
  have hm_exp : Measurable fun ω ↦ Real.exp (t * (hawkesCount N B ω : ℝ)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul
      ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
        (measurable_hawkesCount hH.measurable_process hB_bdd hB_meas)))
  by_cases ht0 : 0 ≤ t
  · obtain ⟨R, hR⟩ := hB_bdd.subset_closedBall (0 : ℝ)
    let L : ℝ := 2 * |R| + 1
    have hL : 0 < L := by positivity
    have hsub : B ⊆ Set.Ico (-|R|) (-|R| + L) := by
      intro x hx
      have hle : |x| ≤ R := by simpa [Real.norm_eq_abs] using mem_closedBall_zero_iff.mp (hR hx)
      obtain ⟨hl, hu⟩ := abs_le.mp (hle.trans (le_abs_self R))
      exact ⟨hl, by dsimp only [L]; linarith⟩
    have hf_m : Measurable (B.indicator (1 : ℝ → ℝ)) := measurable_const.indicator hB_meas
    have hf_nn : ∀ x : ℝ, 0 ≤ B.indicator (1 : ℝ → ℝ) x :=
      fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
    have hsup_le_one : periodicL1SupENN L (B.indicator 1) ≤ 1 :=
      periodicL1SupENN_indicator_le_one hL hsub
    have hsup_lt : periodicL1SupENN L (B.indicator 1) < ⊤ := hsup_le_one.trans_lt ENNReal.one_lt_top
    have hsup_real : periodicL1Sup L (B.indicator 1) ≤ 1 := by
      rw [periodicL1Sup_def, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top hsup_le_one
    have hxi_le : t * periodicL1Sup L (B.indicator 1) ≤ hawkesXi r K :=
      (mul_le_of_le_one_right ht0 hsup_real).trans ht_le
    have hint := integrable_exp_mul_hawkesFunctional hH hstat hr0 hr1 hGe hL hf_m hf_nn hsup_lt
      ht0 hxi_le
    simpa only [hawkesFunctional_indicator_one N hB_bdd] using hint
  · refine Integrable.of_bound hm_exp.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ht0) (Nat.cast_nonneg _))

/-- **Theorem 1**: under `HawkesMatrixInGe h r K` (`0 < r < 1`),
for any stationary multivariate Hawkes process `N`, any measurable `B ⊆ [s, s + L)` (`L > 0`), and
any `0 ≤ t ≤ hawkesXi r K`,
`E[exp(t * N(B))] ≤ exp((exp(t * C_{r,K}) - 1) * L * ∑ m, μ m)`. -/
theorem integral_exp_mul_hawkesCount_le_exp_of_hawkesMatrixInGe {Ω M : Type*}
    {mΩ : MeasurableSpace Ω} [Fintype M] {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {μ : M → ℝ≥0}
    {h : M → M → ℝ≥0 → ℝ≥0} {N : Ω → M → PointConfig ℝ} (hH : IsHawkesProcess P ℱ μ h N)
    (hstat : IsStationaryPointProcess P N) {r K : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hGe : HawkesMatrixInGe h r K) {s L : ℝ} (hL : 0 < L) {B : Set ℝ}
    (hB : B ⊆ Set.Ico s (s + L)) (hB_meas : MeasurableSet B) {t : ℝ} (ht0 : 0 ≤ t)
    (ht_le : t ≤ hawkesXi r K) :
    ∫ ω, Real.exp (t * (hawkesCount N B ω : ℝ)) ∂P ≤
      Real.exp ((Real.exp (t * hawkesC r K) - 1) * L * ∑ m : M, (μ m : ℝ)) := by
  have _ := hH.isProbabilityMeasure
  let _ : MeasurableSpace Ω := mΩ
  have hB_bdd : IsBounded B := (Metric.isBounded_Ico s (s + L)).subset hB
  have hf_m : Measurable (B.indicator (1 : ℝ → ℝ)) := measurable_const.indicator hB_meas
  have hf_nn : ∀ x : ℝ, 0 ≤ B.indicator (1 : ℝ → ℝ) x :=
    fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hsup_le_one : periodicL1SupENN L (B.indicator 1) ≤ 1 :=
    periodicL1SupENN_indicator_le_one hL hB
  have hsup_lt : periodicL1SupENN L (B.indicator 1) < ⊤ := hsup_le_one.trans_lt ENNReal.one_lt_top
  have hsup_real : periodicL1Sup L (B.indicator 1) ≤ 1 := by
    rw [periodicL1Sup_def, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top hsup_le_one
  have hxi_le : t * periodicL1Sup L (B.indicator 1) ≤ hawkesXi r K :=
    (mul_le_of_le_one_right ht0 hsup_real).trans ht_le
  have hbd := integral_exp_mul_hawkesFunctional_le hH hstat hr0 hr1 hGe hL hf_m hf_nn hsup_lt
    ht0 hxi_le
  simp only [hawkesFunctional_indicator_one N hB_bdd] at hbd
  refine hbd.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right ht0 hsup_real)
      (hawkesC_pos hr1 hGe.inGelfandClass.K_nonneg).le)) 1) hL.le)
    (Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _)))

/-- **Theorem 1**: under `HawkesMatrixInGe h r K` (`0 < r < 1`), for
any stationary multivariate Hawkes process `N`, any measurable `B ⊆ [s, s + L)` (`L > 0`), and any
`u ∈ [0, 1]`,
`E[exp(u * ξ_{r,K} * N(B))] ≤ exp((((1 + r) / (2 * r))^u - 1) * L * ∑ m, μ m)`. -/
theorem integral_exp_mul_hawkesCount_le_rpow_of_hawkesMatrixInGe {Ω M : Type*}
    {mΩ : MeasurableSpace Ω} [Fintype M] {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {μ : M → ℝ≥0}
    {h : M → M → ℝ≥0 → ℝ≥0} {N : Ω → M → PointConfig ℝ} (hH : IsHawkesProcess P ℱ μ h N)
    (hstat : IsStationaryPointProcess P N) {r K : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hGe : HawkesMatrixInGe h r K) {s L : ℝ} (hL : 0 < L) {B : Set ℝ}
    (hB : B ⊆ Set.Ico s (s + L)) (hB_meas : MeasurableSet B) {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) :
    ∫ ω, Real.exp ((u * hawkesXi r K) * (hawkesCount N B ω : ℝ)) ∂P ≤
      Real.exp ((((1 + r) / (2 * r)) ^ u - 1) * L * ∑ m : M, (μ m : ℝ)) := by
  have hxi_pos : 0 < hawkesXi r K := hawkesXi_pos hr0 hr1 hGe.inGelfandClass.K_nonneg
  have hbd := integral_exp_mul_hawkesCount_le_exp_of_hawkesMatrixInGe hH hstat hr0 hr1 hGe hL hB
    hB_meas (mul_nonneg hu0 hxi_pos.le) (mul_le_of_le_one_left hxi_pos.le hu1)
  rwa [exp_mul_hawkesXi_mul_hawkesC hr0 hr1 hGe.inGelfandClass.K_nonneg] at hbd

/-- **Theorem 1, qualitative existential form**: under
`SatisfiesAssumptionOne h`, there exists `ξ > 0` depending only on `h` such that for every
stationary multivariate linear Hawkes process `N` and every bounded measurable `B ⊆ ℝ`,
`ω ↦ exp(ξ * hawkesCount N B ω)` is Bochner integrable (in particular, `E[exp(ξ * N(B))] < ∞`). -/
theorem exists_hawkesXi_integrable_exp_mul_hawkesCount {M : Type*} [Fintype M]
    {h : M → M → ℝ≥0 → ℝ≥0} (hA1 : SatisfiesAssumptionOne h) :
    ∃ ξ > 0, ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
      {μ : M → ℝ≥0} {N : Ω → M → PointConfig ℝ},
      IsHawkesProcess P ℱ μ h N → IsStationaryPointProcess P N →
      ∀ {B : Set ℝ}, IsBounded B → MeasurableSet B →
        Integrable (fun ω ↦ Real.exp (ξ * (hawkesCount N B ω : ℝ))) P := by
  obtain ⟨r, K, _, hr0, hr1, _, hGe⟩ := hA1.exists_hawkesMatrixInGe
  refine ⟨hawkesXi r K, hawkesXi_pos hr0 hr1 hGe.inGelfandClass.K_nonneg, ?_⟩
  intro Ω mΩ P ℱ μ N hH hstat B hB_bdd hB_meas
  exact integrable_exp_mul_hawkesCount_of_hawkesMatrixInGe hH hstat hr0 hr1 hGe hB_bdd hB_meas
    le_rfl

end CountingTheorem

/-! ### 4. Univariate and zero-interaction specializations (lines 162–166) -/

section Specializations

/-- Univariate specialization (, line 162): when `M` is a subsingleton
(`card(M) = 1`) with `0 < ‖h m₀ m₀‖_1 < 1`, `hawkesMatrix h` lies in `Ge(‖h m₀ m₀‖_1, 1)`, yielding
explicit integrability and exponential moment bounds for all `0 ≤ t ≤ hawkesXi α 1`. -/
theorem integral_exp_mul_hawkesCount_le_of_subsingleton {Ω M : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype M] [Subsingleton M] {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {μ : M → ℝ≥0}
    {h : M → M → ℝ≥0 → ℝ≥0} {N : Ω → M → PointConfig ℝ} (hH : IsHawkesProcess P ℱ μ h N)
    (hstat : IsStationaryPointProcess P N) (m₀ : M)
    (hfin : ∀ m₁ m₂ : M, hawkesL1NormENN h m₁ m₂ < ⊤)
    (hpos : 0 < hawkesMatrix h m₀ m₀) (hlt : hawkesMatrix h m₀ m₀ < 1) {s L : ℝ} (hL : 0 < L)
    {B : Set ℝ} (hB : B ⊆ Set.Ico s (s + L)) (hB_meas : MeasurableSet B) {t : ℝ} (ht0 : 0 ≤ t)
    (ht_le : t ≤ hawkesXi (hawkesMatrix h m₀ m₀) 1) :
    ∫ ω, Real.exp (t * (hawkesCount N B ω : ℝ)) ∂P ≤
      Real.exp ((Real.exp (t * hawkesC (hawkesMatrix h m₀ m₀) 1) - 1) * L * ∑ m : M, (μ m : ℝ)) :=
  integral_exp_mul_hawkesCount_le_exp_of_hawkesMatrixInGe hH hstat hpos hlt
    ⟨hfin, inGelfandClass_of_subsingleton_of_nonneg (hawkesMatrix_nonneg h m₀ m₀)⟩
    hL hB hB_meas ht0 ht_le

/-- Zero-interaction specialization (lines 163–165): when `h = 0`, Theorem 1 holds for all `t ≥ 0`
with `C = 1`, recovering `E[exp(t * N(B))] ≤ exp((exp t - 1) * L * ∑ m, μ m)` (which is an exact
equality for `homogeneousPoissonHawkesMeasure μ` on `[0, L]` and `[0, L)`). -/
theorem integral_exp_mul_hawkesCount_zero_le {Ω M : Type*} {mΩ : MeasurableSpace Ω} [Fintype M]
    {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {μ : M → ℝ≥0} {N : Ω → M → PointConfig ℝ}
    (hH : IsHawkesProcess P ℱ μ (0 : M → M → ℝ≥0 → ℝ≥0) N)
    (hstat : IsStationaryPointProcess P N) {s L : ℝ} (hL : 0 < L) {B : Set ℝ}
    (hB : B ⊆ Set.Ico s (s + L)) (hB_meas : MeasurableSet B) {t : ℝ} (ht0 : 0 ≤ t) :
    ∫ ω, Real.exp (t * (hawkesCount N B ω : ℝ)) ∂P ≤
      Real.exp ((Real.exp t - 1) * L * ∑ m : M, (μ m : ℝ)) := by
  have hev : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0), r ∈ Set.Ioo (0 : ℝ) 1 ∧ t ≤ hawkesXi r 0 :=
    Filter.eventually_and.mpr
      ⟨Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1), (tendsto_atTop.mp tendsto_hawkesXi_zero_right) t⟩
  obtain ⟨r, hr_mem, htle⟩ := hev.exists
  have hbd := integral_exp_mul_hawkesCount_le_exp_of_hawkesMatrixInGe hH hstat hr_mem.1 hr_mem.2
    (hawkesMatrixInGe_zero hr_mem.1.le) hL hB hB_meas ht0 htle
  rwa [hawkesC_zero_right, mul_one] at hbd

end Specializations

end Papers.arxiv_2505_15253
