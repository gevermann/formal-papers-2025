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

public import Papers.arxiv_2505_15253.VolterraProcess

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.Measurable

/-!
# Backward Volterra Exponential Martingale Identity (`arXiv:2505.15253v1`)

Proves the pathwise piecewise-absolutely-continuous fundamental theorem of calculus and the
compensator expectation-invariance identity for the backward Volterra exponential martingale
`volterraRightM` of Théo Leblanc, *Exponential moments for Hawkes processes under minimal
assumptions* (`moment_exp_ECP_post_print.tex`, Section 2,
lines 196–217):

* Jump formula `volterraRightM_sub_volterraLeftM_of_mem` and continuity at non-arrival times
  `volterraRightM_eq_volterraLeftM_of_not_mem` via `clusterLaplaceLog_eq_backward_volterra_Ioc`.
* Pathwise piecewise-AC differential equation `volterraPiecewiseFTC_Ioc` relating
  `volterraRightM ... v ω - volterraRightM ... u ω` to the compensated jump integral of
  `volterraLeftM ... t ω * clusterLaplaceDefect h φ m t`.
* Expectation invariance `integral_volterraRightM_b_eq_t₀`: for any bounded nonnegative
  measurable test function `φ` supported on `(a, b]` and any `t₀ < b`,
  `∫ ω, volterraRightM μ h N φ b b ω ∂P = ∫ ω, volterraRightM μ h N φ b t₀ ω ∂P`.

## Main declarations

* `volterraRightM_sub_volterraLeftM_of_mem`, `volterraRightM_eq_volterraLeftM_of_not_mem`.
* `volterraPiecewiseFTC_Ioc`.
* `integral_volterraRightM_b_eq_t₀`.

## Source correspondence

Corresponds to `moment_exp_ECP_post_print.tex`:
*  (lines 210–217): backward Volterra exponential martingale identity
  `E[M_b] = E[M_{t₀}]` for `t₀ < b`.
-/

@[expose] public section

noncomputable section

open Bornology Filter Function MeasureTheory Set TopologicalSpace
open TauCeti.Probability ProbabilityTheory
open scoped BigOperators ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2505_15253

section VolterraMartingale

/-- Exact jump of `volterraRightM` at a mark-`m₀` arrival time `t₁ ≤ b` when the marks are
pairwise disjoint. -/
theorem volterraRightM_sub_volterraLeftM_of_mem {Ω M : Type*} [Fintype M] (μ : M → ℝ≥0)
    {h : M → M → ℝ≥0 → ℝ≥0} (hh : ∀ m₁ m₂, Measurable (h m₁ m₂))
    (hA1 : SatisfiesAssumptionOne h) {N : Ω → M → PointConfig ℝ}
    {φ : M → ℝ → ℝ} (hφ_m : ∀ m, Measurable (φ m)) (hφ_nn : ∀ m t, 0 ≤ φ m t)
    {a b : ℝ} (hφ_supp : ∀ m t, t ∉ Set.Ioc a b → φ m t = 0)
    {ω : Ω} (hdisj : Pairwise fun m₁ m₂ ↦ Disjoint (N ω m₁).pts (N ω m₂).pts)
    {t₁ : ℝ} (ht₁b : t₁ ≤ b) {m₀ : M} (hm₀ : t₁ ∈ (N ω m₀).pts) :
    volterraRightM μ h N φ b t₁ ω - volterraLeftM μ h N φ b t₁ ω =
      -(volterraLeftM μ h N φ b t₁ ω * clusterLaplaceDefect h φ m₀ t₁) := by
  classical
  have hphi_split : volterraPastPhiENN N φ t₁ ω =
      volterraLeftPhiENN N φ t₁ ω + ENNReal.ofReal (φ m₀ t₁) := by
    rw [volterraPastPhiENN_def, volterraLeftPhiENN_def]
    have hterm (m : M) : ∫⁻ x in Set.Iic t₁, ENNReal.ofReal (φ m x) ∂(N ω m).toMeasure =
        (∫⁻ x in Set.Iio t₁, ENNReal.ofReal (φ m x) ∂(N ω m).toMeasure) +
          if m = m₀ then ENNReal.ofReal (φ m₀ t₁) else 0 := by
      by_cases hm : m = m₀
      · subst hm
        rw [ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne]
        exact setLIntegral_toMeasure_Iic_eq_Iio_add_dirac hm₀
          (ENNReal.measurable_ofReal.comp (hφ_m m))
      · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hm, add_zero]
        refine setLIntegral_toMeasure_congr_set measurableSet_Iic measurableSet_Iio ?_
          (ENNReal.measurable_ofReal.comp (hφ_m m))
        have hnot : t₁ ∉ (N ω m).pts :=
          Set.disjoint_left.mp (hdisj (Ne.symm hm)) hm₀
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Iio]
        exact ⟨fun ⟨hx, hle⟩ ↦ ⟨hx, lt_of_le_of_ne hle fun heq ↦ hnot (heq ▸ hx)⟩,
          fun ⟨hx, hlt⟩ ↦ ⟨hx, hlt.le⟩⟩
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hhaz_split : volterraPastHazardENN h N φ b t₁ ω =
      volterraLeftHazardENN h N φ b t₁ ω + volterraPastWeightENN h φ b m₀ t₁ t₁ := by
    rw [volterraPastHazardENN_def, volterraLeftHazardENN_def]
    have hterm (m' : M) :
        ∫⁻ x in Set.Iic t₁, volterraPastWeightENN h φ b m' t₁ x ∂(N ω m').toMeasure =
          (∫⁻ x in Set.Iio t₁, volterraPastWeightENN h φ b m' t₁ x ∂(N ω m').toMeasure) +
            if m' = m₀ then volterraPastWeightENN h φ b m₀ t₁ t₁ else 0 := by
      by_cases hm : m' = m₀
      · subst hm
        rw [ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne]
        exact setLIntegral_toMeasure_Iic_eq_Iio_add_dirac hm₀
          (measurable_volterraPastWeightENN hh hφ_m b m' t₁)
      · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hm, add_zero]
        refine setLIntegral_toMeasure_congr_set measurableSet_Iic measurableSet_Iio ?_
          (measurable_volterraPastWeightENN hh hφ_m b m' t₁)
        have hnot : t₁ ∉ (N ω m').pts :=
          Set.disjoint_left.mp (hdisj (Ne.symm hm)) hm₀
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Iio]
        exact ⟨fun ⟨hx, hle⟩ ↦ ⟨hx, lt_of_le_of_ne hle fun heq ↦ hnot (heq ▸ hx)⟩,
          fun ⟨hx, hlt⟩ ↦ ⟨hx, hlt.le⟩⟩
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsupp_b : ∀ m t, b < t → φ m t = 0 :=
    fun m t ht ↦ hφ_supp m t (fun hmem ↦ ht.not_ge hmem.2)
  have hlog_eq : ENNReal.ofReal (φ m₀ t₁) + volterraPastWeightENN h φ b m₀ t₁ t₁ =
      ENNReal.ofReal (clusterLaplaceLog h φ m₀ t₁) := by
    rw [volterraPastWeightENN_eq_ofReal_sum hh hA1 hφ_m m₀ ht₁b]
    have hsum_nn : 0 ≤ ∑ m : M, ∫ s in t₁..b,
        (h m m₀ (Real.toNNReal (s - t₁)) : ℝ) * clusterLaplaceDefect h φ m s :=
      Finset.sum_nonneg fun m _ ↦ intervalIntegral.integral_nonneg ht₁b fun s _ ↦
        mul_nonneg (NNReal.coe_nonneg _) (clusterLaplaceDefect_nonneg h φ m s)
    rw [← ENNReal.ofReal_add (hφ_nn m₀ t₁) hsum_nn]
    congr 1
    simp_rw [intervalIntegral.integral_of_le ht₁b]
    exact (clusterLaplaceLog_eq_backward_volterra_Ioc hh hA1 hφ_m hφ_nn hsupp_b m₀ t₁).symm
  have hexp_eq : volterraRightExpENN μ h N φ b t₁ ω =
      volterraLeftExpENN μ h N φ b t₁ ω + ENNReal.ofReal (clusterLaplaceLog h φ m₀ t₁) := by
    calc
      volterraRightExpENN μ h N φ b t₁ ω
          = (volterraLeftPhiENN N φ t₁ ω + ENNReal.ofReal (φ m₀ t₁)) +
              (volterraLeftHazardENN h N φ b t₁ ω + volterraPastWeightENN h φ b m₀ t₁ t₁) +
              volterraImmDefectENN μ h φ b t₁ := by
            rw [volterraRightExpENN_def, hphi_split, hhaz_split]
      _ = volterraLeftExpENN μ h N φ b t₁ ω +
            (ENNReal.ofReal (φ m₀ t₁) + volterraPastWeightENN h φ b m₀ t₁ t₁) := by
            rw [volterraLeftExpENN_def]; ac_rfl
      _ = volterraLeftExpENN μ h N φ b t₁ ω +
            ENNReal.ofReal (clusterLaplaceLog h φ m₀ t₁) := by rw [hlog_eq]
  have hmul : volterraRightM μ h N φ b t₁ ω =
      volterraLeftM μ h N φ b t₁ ω * (1 - clusterLaplaceDefect h φ m₀ t₁) := by
    rw [volterraRightM_def, volterraLeftM_def, hexp_eq, ENNReal.expNeg_add, NNReal.coe_mul]
    congr 1
    have hnn : ENNReal.ofReal (clusterLaplaceLog h φ m₀ t₁) =
        ((Real.toNNReal (clusterLaplaceLog h φ m₀ t₁) : ℝ≥0) : ℝ≥0∞) := rfl
    rw [hnn, ENNReal.expNeg_coe,
      Real.coe_toNNReal _ (Real.exp_pos _).le,
      Real.coe_toNNReal _ (clusterLaplaceLog_nonneg hA1 hφ_m m₀ t₁),
      exp_neg_clusterLaplaceLog hA1 hφ_m m₀ t₁, clusterLaplaceDefect_def, sub_sub_cancel]
  rw [hmul]; ring

/-- At any time `t` with no arrivals across any mark `m : M`, `volterraRightM` agrees with its
left limit `volterraLeftM`. -/
theorem volterraRightM_eq_volterraLeftM_of_not_mem {Ω M : Type*} [Fintype M] (μ : M → ℝ≥0)
    {h : M → M → ℝ≥0 → ℝ≥0} (hh : ∀ m₁ m₂, Measurable (h m₁ m₂))
    {N : Ω → M → PointConfig ℝ} {φ : M → ℝ → ℝ} (hφ_m : ∀ m, Measurable (φ m))
    (b t : ℝ) (ω : Ω) (hnot : ∀ m : M, t ∉ (N ω m).pts) :
    volterraRightM μ h N φ b t ω = volterraLeftM μ h N φ b t ω := by
  have hcongr (m : M) : (N ω m).pts ∩ Set.Iic t = (N ω m).pts ∩ Set.Iio t := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Iio]
    exact ⟨fun ⟨hx, hle⟩ ↦ ⟨hx, lt_of_le_of_ne hle fun heq ↦ hnot m (heq ▸ hx)⟩,
      fun ⟨hx, hlt⟩ ↦ ⟨hx, hlt.le⟩⟩
  have hphi : volterraPastPhiENN N φ t ω = volterraLeftPhiENN N φ t ω := by
    rw [volterraPastPhiENN_def, volterraLeftPhiENN_def]
    exact Finset.sum_congr rfl fun m _ ↦ setLIntegral_toMeasure_congr_set measurableSet_Iic
      measurableSet_Iio (hcongr m) (ENNReal.measurable_ofReal.comp (hφ_m m))
  have hhaz : volterraPastHazardENN h N φ b t ω = volterraLeftHazardENN h N φ b t ω := by
    rw [volterraPastHazardENN_def, volterraLeftHazardENN_def]
    exact Finset.sum_congr rfl fun m' _ ↦ setLIntegral_toMeasure_congr_set measurableSet_Iic
      measurableSet_Iio (hcongr m') (measurable_volterraPastWeightENN hh hφ_m b m' t)
  simp only [volterraRightM_def, volterraLeftM_def, volterraRightExpENN_def,
    volterraLeftExpENN_def, hphi, hhaz]

private lemma volterraFTC_no_interior_jumps {Ω M : Type*} [Fintype M] (μ : M → ℝ≥0)
    {h : M → M → ℝ≥0 → ℝ≥0} (hh : ∀ m₁ m₂, Measurable (h m₁ m₂))
    (hA1 : SatisfiesAssumptionOne h) {N : Ω → M → PointConfig ℝ}
    {φ : M → ℝ → ℝ} (hφ_m : ∀ m, Measurable (φ m)) {C a b t₀ : ℝ}
    (hφ_le : ∀ m t, φ m t ≤ C) (hφ_supp : ∀ m t, t ∉ Set.Ioc a b → φ m t = 0)
    {ω : Ω} (hω : ω ∈ volterraGoodBaseEvent h N φ t₀ b)
    {u v : ℝ} (ht₀u : t₀ ≤ u) (huv : u < v) (hvb : v ≤ b)
    (hno : ∀ m : M, (N ω m).pts ∩ Set.Ioo u v = ∅) :
    volterraLeftM μ h N φ b v ω - volterraRightM μ h N φ b u ω =
      ∫ t in Set.Ioc u v, volterraLeftM μ h N φ b t ω *
        ∑ m : M, hawkesIntensity μ h N m t ω * clusterLaplaceDefect h φ m t := by
  let k_enn (m : M) (s : ℝ) : ℝ≥0∞ :=
    ((μ m : ℝ≥0∞) + ∑ m' : M,
      ∫⁻ x in Set.Iic u, (h m m' (Real.toNNReal (s - x)) : ℝ≥0∞) ∂(N ω m').toMeasure) *
      ENNReal.ofReal (clusterLaplaceDefect h φ m s)
  let q (m : M) (s : ℝ) : ℝ := (k_enn m s).toReal
  have hk_meas (m : M) : Measurable (k_enn m) := by
    refine (measurable_const.add (Finset.measurable_sum (Finset.univ : Finset M)
      fun m' _ ↦ ?_)).mul
      (ENNReal.measurable_ofReal.comp (measurable_clusterLaplaceDefect h hφ_m m))
    have hj : Measurable fun p : ℝ × ℝ ↦ (h m m' (Real.toNNReal (p.1 - p.2)) : ℝ≥0∞) :=
      ENNReal.continuous_coe.measurable.comp ((hh m m').comp
        (continuous_real_toNNReal.measurable.comp (measurable_fst.sub measurable_snd)))
    exact hj.lintegral_prod_right' (ν := (N ω m').toMeasure.restrict (Set.Iic u))
  have hq_meas (m : M) : Measurable (q m) := ENNReal.measurable_toReal.comp (hk_meas m)
  have hu_lt := volterraRightExpENN_lt_top (μ := μ) hh hA1 hφ_le hφ_supp hω
    ⟨ht₀u, huv.le.trans hvb⟩
  have hk_int (m : M) : ∫⁻ s in Set.Ioc u b, k_enn m s ∂volume < ⊤ := by
    have hsum_eq : ∫⁻ s in Set.Ioc u b, k_enn m s ∂volume =
        (μ m : ℝ≥0∞) * ∫⁻ s in Set.Ioc u b, ENNReal.ofReal (clusterLaplaceDefect h φ m s) ∂volume +
          ∑ m' : M, ∫⁻ s in Set.Ioc u b,
            (∫⁻ x in Set.Iic u, (h m m' (Real.toNNReal (s - x)) : ℝ≥0∞) ∂(N ω m').toMeasure) *
              ENNReal.ofReal (clusterLaplaceDefect h φ m s) ∂volume := by
      have hpt (s : ℝ) : k_enn m s =
          (μ m : ℝ≥0∞) * ENNReal.ofReal (clusterLaplaceDefect h φ m s) +
            ∑ m' : M, (∫⁻ x in Set.Iic u, (h m m' (Real.toNNReal (s - x)) : ℝ≥0∞)
              ∂(N ω m').toMeasure) * ENNReal.ofReal (clusterLaplaceDefect h φ m s) := by
        simp only [k_enn, add_mul, Finset.sum_mul]
      simp_rw [hpt]
      have hm1 : Measurable fun s : ℝ ↦
          (μ m : ℝ≥0∞) * ENNReal.ofReal (clusterLaplaceDefect h φ m s) :=
        measurable_const.mul
          (ENNReal.measurable_ofReal.comp (measurable_clusterLaplaceDefect h hφ_m m))
      have hm2 (m' : M) : Measurable fun s : ℝ ↦
          (∫⁻ x in Set.Iic u, (h m m' (Real.toNNReal (s - x)) : ℝ≥0∞) ∂(N ω m').toMeasure) *
            ENNReal.ofReal (clusterLaplaceDefect h φ m s) :=
        ((ENNReal.continuous_coe.measurable.comp ((hh m m').comp
          (continuous_real_toNNReal.measurable.comp
            (measurable_fst.sub measurable_snd)))).lintegral_prod_right'
          (ν := (N ω m').toMeasure.restrict (Set.Iic u))).mul
          (ENNReal.measurable_ofReal.comp (measurable_clusterLaplaceDefect h hφ_m m))
      rw [lintegral_add_left hm1,
        lintegral_const_mul' (μ m : ℝ≥0∞)
          (fun s ↦ ENNReal.ofReal (clusterLaplaceDefect h φ m s)) ENNReal.coe_ne_top,
        lintegral_finsetSum Finset.univ fun m' _ ↦ hm2 m']
    rw [hsum_eq]
    have h1 : (μ m : ℝ≥0∞) * ∫⁻ s in Set.Ioc u b,
        ENNReal.ofReal (clusterLaplaceDefect h φ m s) ∂volume < ⊤ :=
      ENNReal.mul_lt_top ENNReal.coe_lt_top
        ((setLIntegral_mono' measurableSet_Ioc fun s _ ↦
          ENNReal.ofReal_le_one.mpr (clusterLaplaceDefect_le_one h φ m s)).trans_lt
            (by rw [setLIntegral_one]; simp [Real.volume_Ioc]))
    have h2 : ∑ m' : M, ∫⁻ s in Set.Ioc u b,
        (∫⁻ x in Set.Iic u, (h m m' (Real.toNNReal (s - x)) : ℝ≥0∞) ∂(N ω m').toMeasure) *
          ENNReal.ofReal (clusterLaplaceDefect h φ m s) ∂volume ≤
        volterraPastHazardENN h N φ b u ω := by
      rw [volterraPastHazardENN_def]
      refine Finset.sum_le_sum fun m' _ ↦ ?_
      have hj : Measurable fun p : ℝ × ℝ ↦
          (h m m' (Real.toNNReal (p.1 - p.2)) : ℝ≥0∞) *
            ENNReal.ofReal (clusterLaplaceDefect h φ m p.1) :=
        (ENNReal.continuous_coe.measurable.comp ((hh m m').comp
          (continuous_real_toNNReal.measurable.comp (measurable_fst.sub measurable_snd)))).mul
          ((ENNReal.measurable_ofReal.comp (measurable_clusterLaplaceDefect h hφ_m m)).comp
            measurable_fst)
      have hswap : (∫⁻ s in Set.Ioc u b,
            (∫⁻ x in Set.Iic u, (h m m' (Real.toNNReal (s - x)) : ℝ≥0∞) ∂(N ω m').toMeasure) *
              ENNReal.ofReal (clusterLaplaceDefect h φ m s) ∂volume) =
          ∫⁻ x in Set.Iic u, ∫⁻ s in Set.Ioc u b,
            (h m m' (Real.toNNReal (s - x)) : ℝ≥0∞) *
              ENNReal.ofReal (clusterLaplaceDefect h φ m s) ∂volume ∂(N ω m').toMeasure := by
        rw [setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ (lintegral_mul_const'
          (ENNReal.ofReal (clusterLaplaceDefect h φ m s))
          (fun x ↦ (h m m' (Real.toNNReal (s - x)) : ℝ≥0∞)) ENNReal.ofReal_ne_top).symm]
        exact lintegral_lintegral_swap hj.aemeasurable
      rw [hswap]
      refine setLIntegral_mono' measurableSet_Iic fun x _ ↦ ?_
      rw [volterraPastWeightENN_def]
      exact Finset.single_le_sum (f := fun m₁ : M ↦ ∫⁻ s in Set.Ioc u b,
        (h m₁ m' (Real.toNNReal (s - x)) : ℝ≥0∞) *
          ENNReal.ofReal (clusterLaplaceDefect h φ m₁ s) ∂volume)
        (fun _ _ ↦ zero_le) (Finset.mem_univ m)
    have hhaz_u : volterraPastHazardENN h N φ b u ω < ⊤ := by
      rw [volterraRightExpENN_def] at hu_lt
      exact (le_add_self.trans (le_add_right le_rfl)).trans_lt hu_lt
    exact ENNReal.add_lt_top.mpr ⟨h1, h2.trans_lt hhaz_u⟩
  have hq_int (m : M) : IntegrableOn (q m) (Set.Ioc u b) volume := by
    refine ⟨(hq_meas m).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hle : ∫⁻ s in Set.Ioc u b, ‖q m s‖ₑ ∂volume ≤ ∫⁻ s in Set.Ioc u b, k_enn m s ∂volume := by
      refine setLIntegral_mono' measurableSet_Ioc fun s _ ↦ ?_
      rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le
    exact hle.trans_lt (hk_int m)
  have hk_ae (m : M) : ∀ᵐ s ∂(volume.restrict (Set.Ioc u b)),
      ENNReal.ofReal (q m s) = k_enn m s := by
    filter_upwards [ae_lt_top (hk_meas m) (hk_int m).ne] with s hs
    exact ENNReal.ofReal_toReal hs.ne
  let Φ_u : ℝ := (volterraPastPhiENN N φ u ω).toReal
  have hΦ_u_lt : volterraPastPhiENN N φ u ω < ⊤ := by
    rw [volterraRightExpENN_def] at hu_lt
    exact (le_add_right le_rfl).trans_lt ((le_add_right le_rfl).trans_lt hu_lt)
  have hq_uIcc (m : M) : IntervalIntegrable (q m) volume u b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (huv.le.trans hvb)).mpr (hq_int m)
  let C₀ : ℝ := Φ_u + ∑ m : M, ∫ s in u..b, q m s
  let X_tilde : ℝ → ℝ := fun t ↦ C₀ + ∫ s in u..t, (- ∑ m : M, q m s)
  have hX_split (t : ℝ) (ht : t ∈ Set.Icc u v) :
      X_tilde t = Φ_u + ∑ m : M, ∫ s in t..b, q m s := by
    have ht_ub : t ∈ Set.uIcc u b := by
      rw [Set.uIcc_of_le (huv.le.trans hvb)]
      exact ⟨ht.1, ht.2.trans hvb⟩
    have hq_ut (m : M) : IntervalIntegrable (q m) volume u t :=
      (hq_uIcc m).mono_set (Set.uIcc_subset_uIcc left_mem_uIcc ht_ub)
    have hq_tb (m : M) : IntervalIntegrable (q m) volume t b :=
      (hq_uIcc m).mono_set (Set.uIcc_subset_uIcc ht_ub right_mem_uIcc)
    have hint_neg : ∫ s in u..t, (- ∑ m : M, q m s) = - ∑ m : M, ∫ s in u..t, q m s := by
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_finsetSum fun m _ ↦ hq_ut m]
    have hsum_adj : (∑ m : M, ∫ s in u..b, q m s) - (∑ m : M, ∫ s in u..t, q m s) =
        ∑ m : M, ∫ s in t..b, q m s := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [sub_eq_iff_eq_add']
      exact (intervalIntegral.integral_add_adjacent_intervals (hq_ut m) (hq_tb m)).symm
    dsimp only [X_tilde, C₀]
    rw [hint_neg]
    linarith [hsum_adj]
  have hX_tilde_eq_Ioc (t : ℝ) (ht : t ∈ Set.Icc u v) :
      ENNReal.ofReal (X_tilde t) =
        volterraPastPhiENN N φ u ω +
          (∑ m : M, ∫⁻ x in Set.Iic u, volterraPastWeightENN h φ b m t x ∂(N ω m).toMeasure) +
          volterraImmDefectENN μ h φ b t := by
    rw [hX_split t ht]
    have htb : t ≤ b := ht.2.trans hvb
    have hnn_int (m : M) : 0 ≤ ∫ s in t..b, q m s :=
      intervalIntegral.integral_nonneg htb fun _ _ ↦ ENNReal.toReal_nonneg
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (Finset.sum_nonneg fun m _ ↦ hnn_int m),
      ENNReal.ofReal_toReal hΦ_u_lt.ne,
      ENNReal.ofReal_sum_of_nonneg fun m _ ↦ hnn_int m]
    have hterm (m : M) : ENNReal.ofReal (∫ s in t..b, q m s) =
        (μ m : ℝ≥0∞) * ∫⁻ s in Set.Ioc t b, ENNReal.ofReal (clusterLaplaceDefect h φ m s) ∂volume +
          ∑ m' : M, ∫⁻ x in Set.Iic u, ∫⁻ s in Set.Ioc t b,
            (h m m' (Real.toNNReal (s - x)) : ℝ≥0∞) *
              ENNReal.ofReal (clusterLaplaceDefect h φ m s) ∂volume ∂(N ω m').toMeasure := by
      have hq_t : IntegrableOn (q m) (Set.Ioc t b) volume :=
        (hq_int m).mono_set (Set.Ioc_subset_Ioc_left ht.1)
      rw [intervalIntegral.integral_of_le htb,
        ofReal_integral_eq_lintegral_ofReal hq_t
          (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
      have hcongr : (fun s ↦ ENNReal.ofReal (q m s)) =ᵐ[volume.restrict (Set.Ioc t b)] k_enn m :=
        ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_left ht.1) le_rfl) (hk_ae m)
      rw [lintegral_congr_ae hcongr]
      have hpt (s : ℝ) : k_enn m s =
          (μ m : ℝ≥0∞) * ENNReal.ofReal (clusterLaplaceDefect h φ m s) +
            ∑ m' : M, (∫⁻ x in Set.Iic u, (h m m' (Real.toNNReal (s - x)) : ℝ≥0∞)
              ∂(N ω m').toMeasure) * ENNReal.ofReal (clusterLaplaceDefect h φ m s) := by
        simp only [k_enn, add_mul, Finset.sum_mul]
      simp_rw [hpt]
      have hm1 : Measurable fun s : ℝ ↦
          (μ m : ℝ≥0∞) * ENNReal.ofReal (clusterLaplaceDefect h φ m s) :=
        measurable_const.mul
          (ENNReal.measurable_ofReal.comp (measurable_clusterLaplaceDefect h hφ_m m))
      have hm2 (m' : M) : Measurable fun s : ℝ ↦
          (∫⁻ x in Set.Iic u, (h m m' (Real.toNNReal (s - x)) : ℝ≥0∞) ∂(N ω m').toMeasure) *
            ENNReal.ofReal (clusterLaplaceDefect h φ m s) :=
        ((ENNReal.continuous_coe.measurable.comp ((hh m m').comp
          (continuous_real_toNNReal.measurable.comp
            (measurable_fst.sub measurable_snd)))).lintegral_prod_right'
          (ν := (N ω m').toMeasure.restrict (Set.Iic u))).mul
          (ENNReal.measurable_ofReal.comp (measurable_clusterLaplaceDefect h hφ_m m))
      rw [lintegral_add_left hm1,
        lintegral_const_mul' (μ m : ℝ≥0∞)
          (fun s ↦ ENNReal.ofReal (clusterLaplaceDefect h φ m s)) ENNReal.coe_ne_top,
        lintegral_finsetSum Finset.univ fun m' _ ↦ hm2 m']
      congr 1
      refine Finset.sum_congr rfl fun m' _ ↦ ?_
      have hj : Measurable fun p : ℝ × ℝ ↦
          (h m m' (Real.toNNReal (p.1 - p.2)) : ℝ≥0∞) *
            ENNReal.ofReal (clusterLaplaceDefect h φ m p.1) :=
        (ENNReal.continuous_coe.measurable.comp ((hh m m').comp
          (continuous_real_toNNReal.measurable.comp (measurable_fst.sub measurable_snd)))).mul
          ((ENNReal.measurable_ofReal.comp (measurable_clusterLaplaceDefect h hφ_m m)).comp
            measurable_fst)
      rw [setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ (lintegral_mul_const'
        (ENNReal.ofReal (clusterLaplaceDefect h φ m s))
        (fun x ↦ (h m m' (Real.toNNReal (s - x)) : ℝ≥0∞)) ENNReal.ofReal_ne_top).symm]
      exact lintegral_lintegral_swap hj.aemeasurable
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun m m' ↦ ∫⁻ x in Set.Iic u, ∫⁻ s in Set.Ioc t b,
      (h m m' (Real.toNNReal (s - x)) : ℝ≥0∞) *
        ENNReal.ofReal (clusterLaplaceDefect h φ m s) ∂volume ∂(N ω m').toMeasure)]
    have hhaz_eq : (∑ m' : M, ∑ m : M, ∫⁻ x in Set.Iic u, ∫⁻ s in Set.Ioc t b,
          (h m m' (Real.toNNReal (s - x)) : ℝ≥0∞) *
            ENNReal.ofReal (clusterLaplaceDefect h φ m s) ∂volume ∂(N ω m').toMeasure) =
        ∑ m' : M, ∫⁻ x in Set.Iic u, volterraPastWeightENN h φ b m' t x ∂(N ω m').toMeasure := by
      refine Finset.sum_congr rfl fun m' _ ↦ ?_
      rw [← lintegral_finsetSum Finset.univ fun m _ ↦ ?_]
      · simp_rw [volterraPastWeightENN_def]
      · have hj : Measurable fun p : ℝ × ℝ ↦
            (h m m' (Real.toNNReal (p.2 - p.1)) : ℝ≥0∞) *
              ENNReal.ofReal (clusterLaplaceDefect h φ m p.2) :=
          (ENNReal.continuous_coe.measurable.comp ((hh m m').comp
            (continuous_real_toNNReal.measurable.comp (measurable_snd.sub measurable_fst)))).mul
            ((ENNReal.measurable_ofReal.comp (measurable_clusterLaplaceDefect h hφ_m m)).comp
              measurable_snd)
        exact hj.lintegral_prod_right' (ν := volume.restrict (Set.Ioc t b))
    rw [hhaz_eq, ← volterraImmDefectENN_def]
    ac_rfl
  have hX_nn (t : ℝ) (ht : t ∈ Set.Icc u v) : 0 ≤ X_tilde t := by
    rw [hX_split t ht]
    exact add_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun m _ ↦
      intervalIntegral.integral_nonneg (ht.2.trans hvb) fun _ _ ↦ ENNReal.toReal_nonneg)
  have hM_tilde_u : Real.exp (-X_tilde u) = volterraRightM μ h N φ b u ω := by
    have hX := hX_tilde_eq_Ioc u ⟨le_rfl, huv.le⟩
    have hco : volterraRightExpENN μ h N φ b u ω =
        ((Real.toNNReal (X_tilde u) : ℝ≥0) : ℝ≥0∞) := by
      rw [volterraRightExpENN_def, volterraPastHazardENN_def, ← hX]; rfl
    rw [volterraRightM_def, hco, ENNReal.expNeg_coe, Real.coe_toNNReal _ (Real.exp_pos _).le,
      Real.coe_toNNReal _ (hX_nn u ⟨le_rfl, huv.le⟩)]
  have hcongr_left (t : ℝ) (hut : u < t) (htv : t ≤ v) (m : M) :
      (N ω m).pts ∩ Set.Iic u = (N ω m).pts ∩ Set.Iio t := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Iio]
    refine ⟨fun ⟨hx, hxu⟩ ↦ ⟨hx, hxu.trans_lt hut⟩, fun ⟨hx, hxt⟩ ↦ ⟨hx, ?_⟩⟩
    by_contra hgt
    have hx_oo : x ∈ (N ω m).pts ∩ Set.Ioo u v := ⟨hx, lt_of_not_ge hgt, hxt.trans_le htv⟩
    rw [hno m] at hx_oo
    exact hx_oo
  have hM_tilde_left (t : ℝ) (hut : u < t) (htv : t ≤ v) :
      Real.exp (-X_tilde t) = volterraLeftM μ h N φ b t ω := by
    have hX := hX_tilde_eq_Ioc t ⟨hut.le, htv⟩
    have hphi : volterraPastPhiENN N φ u ω = volterraLeftPhiENN N φ t ω := by
      rw [volterraPastPhiENN_def, volterraLeftPhiENN_def]
      exact Finset.sum_congr rfl fun m _ ↦ setLIntegral_toMeasure_congr_set measurableSet_Iic
        measurableSet_Iio (hcongr_left t hut htv m) (ENNReal.measurable_ofReal.comp (hφ_m m))
    have hhaz : (∑ m' : M, ∫⁻ x in Set.Iic u, volterraPastWeightENN h φ b m' t x
          ∂(N ω m').toMeasure) = volterraLeftHazardENN h N φ b t ω := by
      rw [volterraLeftHazardENN_def]
      exact Finset.sum_congr rfl fun m' _ ↦ setLIntegral_toMeasure_congr_set measurableSet_Iic
        measurableSet_Iio (hcongr_left t hut htv m')
        (measurable_volterraPastWeightENN hh hφ_m b m' t)
    rw [hphi, hhaz] at hX
    have hco : volterraLeftExpENN μ h N φ b t ω =
        ((Real.toNNReal (X_tilde t) : ℝ≥0) : ℝ≥0∞) := by
      rw [volterraLeftExpENN_def, ← hX]; rfl
    rw [volterraLeftM_def, hco, ENNReal.expNeg_coe,
      Real.coe_toNNReal _ (Real.exp_pos _).le, Real.coe_toNNReal _ (hX_nn t ⟨hut.le, htv⟩)]
  have hq_uv : IntervalIntegrable (fun t : ℝ ↦ - ∑ m : M, q m t) volume u v := by
    have hsum0 : IntervalIntegrable (∑ m : M, q m) volume u v :=
      IntervalIntegrable.sum Finset.univ fun m _ ↦
        (hq_uIcc m).mono_set (by
          rw [Set.uIcc_of_le huv.le, Set.uIcc_of_le (huv.le.trans hvb)]
          exact Set.Icc_subset_Icc_right hvb)
    have heq : (∑ m : M, q m) = fun t : ℝ ↦ ∑ m : M, q m t :=
      funext fun t ↦ Finset.sum_apply t Finset.univ q
    exact (heq ▸ hsum0).neg
  have hAC : AbsolutelyContinuousOnInterval X_tilde u v := by
    have h1 := hq_uv.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    have hLip : LipschitzWith 1 (fun x : ℝ ↦ C₀ + x) :=
      LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp [Real.dist_eq]
    exact hLip.comp_absolutelyContinuousOnInterval h1
  have hV : ∀ᵐ t, t ∈ Set.uIoc u v → HasDerivAt X_tilde (- ∑ m : M, q m t) t := by
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hq_uv] with t ht hmem
    exact (ht (Set.uIoc_subset_uIcc hmem) u left_mem_uIcc).const_add C₀
  have hphi_c1 : ContDiff ℝ 1 (fun r : ℝ ↦ Real.exp (-r)) :=
    Real.contDiff_exp.comp contDiff_neg
  have hftc := hAC.integral_fderiv_apply_eq_sub hV hphi_c1
  have hfderiv (t : ℝ) :
      fderiv ℝ (fun r : ℝ ↦ Real.exp (-r)) (X_tilde t) (- ∑ m : M, q m t) =
        Real.exp (-X_tilde t) * ∑ m : M, q m t := by
    have hd : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-X_tilde t)) (X_tilde t) := by
      simpa using (hasDerivAt_neg (X_tilde t)).exp
    rw [hd.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    ring
  simp_rw [hfderiv] at hftc
  rw [hM_tilde_left v huv le_rfl, hM_tilde_u, intervalIntegral.integral_of_le huv.le] at hftc
  rw [← hftc]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  have hae_ne : ∀ᵐ t ∂volume, t ≠ v := ae_iff.mpr (by simp)
  filter_upwards [hae_ne] with t htv_ne ht_Ioc
  have hto : t ∈ Set.Ioo u v := ⟨ht_Ioc.1, lt_of_le_of_ne ht_Ioc.2 htv_ne⟩
  rw [hM_tilde_left t hto.1 hto.2.le]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hint_eq : hawkesIntensityENN μ h N m t ω =
      (μ m : ℝ≥0∞) + ∑ m' : M, ∫⁻ x in Set.Iic u,
        (h m m' (Real.toNNReal (t - x)) : ℝ≥0∞) ∂(N ω m').toMeasure := by
    rw [hawkesIntensityENN_def]
    congr 1
    refine Finset.sum_congr rfl fun m' _ ↦ (setLIntegral_toMeasure_congr_set measurableSet_Iic
      measurableSet_Iio (hcongr_left t hto.1 hto.2.le m')
      (ENNReal.continuous_coe.measurable.comp ((hh m m').comp
        (continuous_real_toNNReal.measurable.comp (measurable_const.sub measurable_id))))).symm
  dsimp only [q, k_enn]
  rw [← hint_eq, ENNReal.toReal_mul, hawkesIntensity_def,
    ENNReal.toReal_ofReal (clusterLaplaceDefect_nonneg h φ m t)]

/-- Pathwise piecewise-absolutely-continuous fundamental theorem of calculus for `volterraRightM`
on `(u, v] ⊆ [t₀, b]` having at most `k` arrival points across all marks. -/
theorem volterraPiecewiseFTC_Ioc {Ω M : Type*} [Fintype M] (μ : M → ℝ≥0)
    {h : M → M → ℝ≥0 → ℝ≥0} (hh : ∀ m₁ m₂, Measurable (h m₁ m₂))
    (hA1 : SatisfiesAssumptionOne h) {N : Ω → M → PointConfig ℝ}
    {φ : M → ℝ → ℝ} (hφ_m : ∀ m, Measurable (φ m)) (hφ_nn : ∀ m t, 0 ≤ φ m t)
    {C a b t₀ : ℝ} (hφ_le : ∀ m t, φ m t ≤ C)
    (hφ_supp : ∀ m t, t ∉ Set.Ioc a b → φ m t = 0)
    {ω : Ω} (hω : ω ∈ volterraGoodBaseEvent h N φ t₀ b)
    (hdisj : Pairwise fun m₁ m₂ ↦ Disjoint (N ω m₁).pts (N ω m₂).pts)
    (hlam : ∀ m : M, ∫⁻ t in Set.Ioc t₀ b, hawkesIntensityENN μ h N m t ω ∂volume < ⊤) :
    ∀ (k : ℕ) (u v : ℝ), t₀ ≤ u → u ≤ v → v ≤ b →
      (Finset.univ.biUnion fun m : M ↦
        ((N ω m).finite_inter (Metric.isBounded_Ioc u v)).toFinset).card ≤ k →
      volterraRightM μ h N φ b v ω - volterraRightM μ h N φ b u ω =
        (∫ t in Set.Ioc u v, volterraLeftM μ h N φ b t ω *
          ∑ m : M, hawkesIntensity μ h N m t ω * clusterLaplaceDefect h φ m t) -
        (∑ m : M, ∫ t in Set.Ioc u v,
          volterraLeftM μ h N φ b t ω * clusterLaplaceDefect h φ m t ∂(N ω m).toMeasure) := by
  classical
  intro k
  induction k with
  | zero =>
    intro u v ht₀u huv hvb hcard
    have hS_empty : (Finset.univ.biUnion fun m : M ↦
        ((N ω m).finite_inter (Metric.isBounded_Ioc u v)).toFinset) = ∅ :=
      Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have hnone (m : M) : (N ω m).pts ∩ Set.Ioc u v = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      intro hx
      have hx_in : x ∈ Finset.univ.biUnion fun m' : M ↦
          ((N ω m').finite_inter (Metric.isBounded_Ioc u v)).toFinset :=
        Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m,
          ((N ω m).finite_inter (Metric.isBounded_Ioc u v)).mem_toFinset.mpr hx⟩
      rw [hS_empty] at hx_in
      exact Finset.notMem_empty x hx_in
    have hjump_zero : ∑ m : M, ∫ t in Set.Ioc u v,
        volterraLeftM μ h N φ b t ω * clusterLaplaceDefect h φ m t ∂(N ω m).toMeasure = 0 :=
      Finset.sum_eq_zero fun m _ ↦ setIntegral_toMeasure_Ioc_empty (hnone m) _
    rw [hjump_zero, sub_zero]
    rcases eq_or_lt_of_le huv with rfl | huv_lt
    · simp
    · have hnot_v (m : M) : v ∉ (N ω m).pts := fun hv ↦ by
        have hmem : v ∈ (N ω m).pts ∩ Set.Ioc u v := ⟨hv, huv_lt, le_rfl⟩
        rw [hnone m] at hmem
        exact hmem
      have hno_oo (m : M) : (N ω m).pts ∩ Set.Ioo u v = ∅ :=
        Set.eq_empty_of_subset_empty
          ((Set.inter_subset_inter_right _ Set.Ioo_subset_Ioc_self).trans (hnone m).subset)
      rw [volterraRightM_eq_volterraLeftM_of_not_mem μ hh hφ_m b v ω hnot_v]
      exact volterraFTC_no_interior_jumps μ hh hA1 hφ_m hφ_le hφ_supp hω ht₀u huv_lt hvb hno_oo
  | succ k ih =>
    intro u v ht₀u huv hvb hcard
    let S : Finset ℝ := Finset.univ.biUnion fun m : M ↦
      ((N ω m).finite_inter (Metric.isBounded_Ioc u v)).toFinset
    by_cases hSne : S.Nonempty
    · let t₁ : ℝ := S.min' hSne
      have ht₁_mem : t₁ ∈ S := S.min'_mem hSne
      obtain ⟨m₀, _, hm₀_mem⟩ := Finset.mem_biUnion.mp ht₁_mem
      have hm₀_pts : t₁ ∈ (N ω m₀).pts ∧ t₁ ∈ Set.Ioc u v :=
        ((N ω m₀).finite_inter (Metric.isBounded_Ioc u v)).mem_toFinset.mp hm₀_mem
      have hut₁ : u < t₁ := hm₀_pts.2.1
      have ht₁v : t₁ ≤ v := hm₀_pts.2.2
      have ht₁b : t₁ ≤ b := ht₁v.trans hvb
      have ht₀t₁ : t₀ ≤ t₁ := ht₀u.trans hut₁.le
      have hno_oo (m : M) : (N ω m).pts ∩ Set.Ioo u t₁ = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hx_pts, hux, hxt₁⟩
        have hxS : x ∈ S := Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m,
          ((N ω m).finite_inter (Metric.isBounded_Ioc u v)).mem_toFinset.mpr
            ⟨hx_pts, hux, hxt₁.le.trans ht₁v⟩⟩
        exact hxt₁.not_ge (S.min'_le x hxS)
      have hleft_ftc := volterraFTC_no_interior_jumps μ hh hA1 hφ_m hφ_le hφ_supp hω
        ht₀u hut₁ ht₁b hno_oo
      have hjump_t₁ := volterraRightM_sub_volterraLeftM_of_mem μ hh hA1 hφ_m hφ_nn hφ_supp hdisj
        ht₁b hm₀_pts.1
      have hjump_int_u_t₁ :
          (∑ m : M, ∫ t in Set.Ioc u t₁,
            volterraLeftM μ h N φ b t ω * clusterLaplaceDefect h φ m t ∂(N ω m).toMeasure) =
          volterraLeftM μ h N φ b t₁ ω * clusterLaplaceDefect h φ m₀ t₁ := by
        have hterm (m : M) :
            (∫ t in Set.Ioc u t₁,
              volterraLeftM μ h N φ b t ω * clusterLaplaceDefect h φ m t ∂(N ω m).toMeasure) =
            if m = m₀ then volterraLeftM μ h N φ b t₁ ω * clusterLaplaceDefect h φ m₀ t₁
            else 0 := by
          by_cases hm : m = m₀
          · subst hm
            rw [ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne]
            refine setIntegral_toMeasure_Ioc_singleton ?_ _
            ext x
            simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_singleton_iff]
            refine ⟨fun ⟨hx, hux, hxt₁⟩ ↦ ?_,
              by rintro rfl; exact ⟨hm₀_pts.1, hut₁, le_rfl⟩⟩
            by_contra hne
            have hx_oo : x ∈ (N ω m).pts ∩ Set.Ioo u t₁ := ⟨hx, hux, lt_of_le_of_ne hxt₁ hne⟩
            rw [hno_oo m] at hx_oo
            exact hx_oo
          · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hm]
            refine setIntegral_toMeasure_Ioc_empty ?_ _
            ext x
            simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
            rintro ⟨hx, hux, hxt₁⟩
            rcases eq_or_lt_of_le hxt₁ with rfl | hlt
            · exact Set.disjoint_left.mp (hdisj hm) hx hm₀_pts.1
            · have hx_oo : x ∈ (N ω m).pts ∩ Set.Ioo u t₁ := ⟨hx, hux, hlt⟩
              rw [hno_oo m] at hx_oo
              exact hx_oo
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hleft_step :
          volterraRightM μ h N φ b t₁ ω - volterraRightM μ h N φ b u ω =
            (∫ t in Set.Ioc u t₁, volterraLeftM μ h N φ b t ω *
              ∑ m : M, hawkesIntensity μ h N m t ω * clusterLaplaceDefect h φ m t) -
            (∑ m : M, ∫ t in Set.Ioc u t₁,
              volterraLeftM μ h N φ b t ω * clusterLaplaceDefect h φ m t ∂(N ω m).toMeasure) := by
        rw [hjump_int_u_t₁]
        linarith [hleft_ftc, hjump_t₁]
      let S₂ : Finset ℝ := Finset.univ.biUnion fun m : M ↦
        ((N ω m).finite_inter (Metric.isBounded_Ioc t₁ v)).toFinset
      have hS₂_sub : S₂ ⊆ S.erase t₁ := by
        intro x hx
        obtain ⟨m, _, hxm⟩ := Finset.mem_biUnion.mp hx
        have hxp := ((N ω m).finite_inter (Metric.isBounded_Ioc t₁ v)).mem_toFinset.mp hxm
        refine Finset.mem_erase.mpr ⟨hxp.2.1.ne', Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m,
          ((N ω m).finite_inter (Metric.isBounded_Ioc u v)).mem_toFinset.mpr
            ⟨hxp.1, hut₁.trans hxp.2.1, hxp.2.2⟩⟩⟩
      have hS₂_card : S₂.card ≤ k := by
        have hlt_succ : S₂.card < S.card :=
          (Finset.card_le_card hS₂_sub).trans_lt (Finset.card_erase_lt_of_mem ht₁_mem)
        exact Nat.le_of_lt_succ (hlt_succ.trans_le hcard)
      have hright_step := ih t₁ v ht₀t₁ ht₁v hvb hS₂_card
      have hint_cont : IntegrableOn (fun t : ℝ ↦ volterraLeftM μ h N φ b t ω *
            ∑ m : M, hawkesIntensity μ h N m t ω * clusterLaplaceDefect h φ m t)
          (Set.Ioc u v) volume := by
        have hm_c : Measurable fun t : ℝ ↦ volterraLeftM μ h N φ b t ω *
            ∑ m : M, hawkesIntensity μ h N m t ω * clusterLaplaceDefect h φ m t :=
          (measurable_volterraLeftM_time μ hh N hφ_m b ω).mul
            (Finset.measurable_sum Finset.univ fun m _ ↦
              (measurable_hawkesIntensity_time μ hh N m ω).mul
                (measurable_clusterLaplaceDefect h hφ_m m))
        refine ⟨hm_c.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_eNorm]
        have hle : ∫⁻ t in Set.Ioc u v, ‖volterraLeftM μ h N φ b t ω *
              ∑ m : M, hawkesIntensity μ h N m t ω * clusterLaplaceDefect h φ m t‖ₑ ∂volume ≤
            ∑ m : M, ∫⁻ t in Set.Ioc t₀ b, hawkesIntensityENN μ h N m t ω ∂volume := by
          calc
            ∫⁻ t in Set.Ioc u v, ‖volterraLeftM μ h N φ b t ω *
                  ∑ m : M, hawkesIntensity μ h N m t ω * clusterLaplaceDefect h φ m t‖ₑ ∂volume
              ≤ ∫⁻ t in Set.Ioc t₀ b, ∑ m : M, hawkesIntensityENN μ h N m t ω ∂volume := by
                refine lintegral_mono' (Measure.restrict_mono (Set.Ioc_subset_Ioc ht₀u hvb) le_rfl)
                  fun t ↦ ?_
                have hnn : 0 ≤ volterraLeftM μ h N φ b t ω *
                    ∑ m : M, hawkesIntensity μ h N m t ω * clusterLaplaceDefect h φ m t :=
                  mul_nonneg (volterraLeftM_nonneg _ _ _ _ _ _ _) (Finset.sum_nonneg fun m _ ↦
                    mul_nonneg (hawkesIntensity_nonneg _ _ _ _ _ _)
                      (clusterLaplaceDefect_nonneg _ _ _ _))
                rw [Real.eNorm_eq_ofReal hnn]
                have hreal : volterraLeftM μ h N φ b t ω *
                      ∑ m : M, hawkesIntensity μ h N m t ω * clusterLaplaceDefect h φ m t ≤
                    ∑ m : M, hawkesIntensity μ h N m t ω := by
                  calc
                    volterraLeftM μ h N φ b t ω *
                        ∑ m : M, hawkesIntensity μ h N m t ω * clusterLaplaceDefect h φ m t
                      ≤ 1 * ∑ m : M, hawkesIntensity μ h N m t ω * 1 := by
                        refine mul_le_mul (volterraLeftM_le_one _ _ _ _ _ _ _)
                          (Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
                            (clusterLaplaceDefect_le_one _ _ _ _)
                            (hawkesIntensity_nonneg _ _ _ _ _ _))
                          (Finset.sum_nonneg fun m _ ↦ mul_nonneg
                            (hawkesIntensity_nonneg _ _ _ _ _ _)
                            (clusterLaplaceDefect_nonneg _ _ _ _)) zero_le_one
                    _ = ∑ m : M, hawkesIntensity μ h N m t ω := by simp
                refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
                rw [ENNReal.ofReal_sum_of_nonneg fun m _ ↦ hawkesIntensity_nonneg _ _ _ _ _ _]
                exact Finset.sum_le_sum fun m _ ↦ ENNReal.ofReal_toReal_le
            _ = ∑ m : M, ∫⁻ t in Set.Ioc t₀ b, hawkesIntensityENN μ h N m t ω ∂volume :=
                lintegral_finsetSum Finset.univ fun m _ ↦
                  measurable_hawkesIntensityENN_time μ hh N m ω
        exact hle.trans_lt (ENNReal.sum_lt_top.mpr fun m _ ↦ hlam m)
      have hint_jump (m : M) : IntegrableOn (fun t : ℝ ↦
            volterraLeftM μ h N φ b t ω * clusterLaplaceDefect h φ m t)
          (Set.Ioc u v) (N ω m).toMeasure := by
        have hm_j : Measurable fun t : ℝ ↦
            volterraLeftM μ h N φ b t ω * clusterLaplaceDefect h φ m t :=
          (measurable_volterraLeftM_time μ hh N hφ_m b ω).mul
            (measurable_clusterLaplaceDefect h hφ_m m)
        have hfin_Ioc : (N ω m).toMeasure (Set.Ioc u v) < ⊤ := by
          rw [(N ω m).toMeasure_apply measurableSet_Ioc]
          exact ENat.toENNReal_lt_top.mpr
            (encard_lt_top_iff.mpr ((N ω m).finite_inter (Metric.isBounded_Ioc u v)))
        refine IntegrableOn.of_bound hfin_Ioc hm_j.aestronglyMeasurable 1
          (Eventually.of_forall fun t ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (volterraLeftM_nonneg _ _ _ _ _ _ _)
          (clusterLaplaceDefect_nonneg _ _ _ _))]
        exact (mul_le_mul (volterraLeftM_le_one _ _ _ _ _ _ _) (clusterLaplaceDefect_le_one _ _ _ _)
          (clusterLaplaceDefect_nonneg _ _ _ _) zero_le_one).trans_eq (one_mul 1)
      have hunion : Set.Ioc u t₁ ∪ Set.Ioc t₁ v = Set.Ioc u v :=
        Set.Ioc_union_Ioc_eq_Ioc hut₁.le ht₁v
      have hdisj_Ioc : Disjoint (Set.Ioc u t₁) (Set.Ioc t₁ v) :=
        Set.Ioc_disjoint_Ioc_of_le le_rfl
      have hsplit_cont : (∫ t in Set.Ioc u v, volterraLeftM μ h N φ b t ω *
            ∑ m : M, hawkesIntensity μ h N m t ω * clusterLaplaceDefect h φ m t) =
          (∫ t in Set.Ioc u t₁, volterraLeftM μ h N φ b t ω *
            ∑ m : M, hawkesIntensity μ h N m t ω * clusterLaplaceDefect h φ m t) +
          (∫ t in Set.Ioc t₁ v, volterraLeftM μ h N φ b t ω *
            ∑ m : M, hawkesIntensity μ h N m t ω * clusterLaplaceDefect h φ m t) := by
        rw [← hunion]
        exact setIntegral_union hdisj_Ioc measurableSet_Ioc
          (hint_cont.mono_set (hunion ▸ Set.subset_union_left))
          (hint_cont.mono_set (hunion ▸ Set.subset_union_right))
      have hsplit_jump : (∑ m : M, ∫ t in Set.Ioc u v,
            volterraLeftM μ h N φ b t ω * clusterLaplaceDefect h φ m t ∂(N ω m).toMeasure) =
          (∑ m : M, ∫ t in Set.Ioc u t₁,
            volterraLeftM μ h N φ b t ω * clusterLaplaceDefect h φ m t ∂(N ω m).toMeasure) +
          (∑ m : M, ∫ t in Set.Ioc t₁ v,
            volterraLeftM μ h N φ b t ω * clusterLaplaceDefect h φ m t ∂(N ω m).toMeasure) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← hunion]
        exact setIntegral_union hdisj_Ioc measurableSet_Ioc
          ((hint_jump m).mono_set (hunion ▸ Set.subset_union_left))
          ((hint_jump m).mono_set (hunion ▸ Set.subset_union_right))
      rw [hsplit_cont, hsplit_jump]
      linarith [hleft_step, hright_step]
    · have hS_empty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
      exact ih u v ht₀u huv hvb (by simp [S, hS_empty])

/-- Under `IsHawkesProcess`, `IsStationaryPointProcess`, and `SatisfiesAssumptionOne`, the
expected value of `volterraRightM μ h N φ b t` is invariant between `t = b` and any `t₀ < b` for
every bounded nonnegative measurable test function `φ` supported on `(a, b]`. -/
theorem integral_volterraRightM_b_eq_t₀ {Ω M : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype M] {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {μ : M → ℝ≥0} {h : M → M → ℝ≥0 → ℝ≥0}
    {N : Ω → M → PointConfig ℝ} (hH : IsHawkesProcess P ℱ μ h N)
    (hstat : IsStationaryPointProcess P N) (hA1 : SatisfiesAssumptionOne h)
    {φ : M → ℝ → ℝ} (hφ_m : ∀ m, Measurable (φ m)) (hφ_nn : ∀ m t, 0 ≤ φ m t)
    {C a b t₀ : ℝ} (hφ_le : ∀ m t, φ m t ≤ C)
    (hφ_supp : ∀ m t, t ∉ Set.Ioc a b → φ m t = 0) (ht₀b : t₀ < b) :
    ∫ ω, volterraRightM μ h N φ b b ω ∂P = ∫ ω, volterraRightM μ h N φ b t₀ ω ∂P := by
  have _ := hH.isProbabilityMeasure
  let _ : MeasurableSpace Ω := mΩ
  have hpred_m := measurable_volterraPredM μ hH.measurable_kernel hA1 hH.isAdaptedPointProcess
    hφ_m ht₀b
  let C_enn (m : M) (p : ℝ × Ω) : ℝ≥0∞ :=
    (Set.Ioc t₀ b).indicator 1 p.1 *
      ENNReal.ofReal (volterraPredM μ h N φ t₀ b p.1 p.2 * clusterLaplaceDefect h φ m p.1)
  have hC_m (m : M) : Measurable[fullPredictableSigma ℱ, inferInstance] (C_enn m) := by
    let _ : MeasurableSpace (ℝ × Ω) := fullPredictableSigma ℱ
    have hIoc : Measurable fun p : ℝ × Ω ↦ (Set.Ioc t₀ b).indicator (1 : ℝ → ℝ≥0∞) p.1 := by
      have heq : (fun p : ℝ × Ω ↦ (Set.Ioc t₀ b).indicator (1 : ℝ → ℝ≥0∞) p.1) =
          (Set.Ioc t₀ b ×ˢ Set.univ).indicator 1 := by
        ext ⟨t, ω⟩; by_cases ht : t ∈ Set.Ioc t₀ b <;> simp [ht]
      rw [heq]
      exact measurable_one.indicator
        (measurableSet_Ioc_prod_fullPredictableSigma t₀ b MeasurableSet.univ)
    have hdef_m : Measurable fun p : ℝ × Ω ↦ clusterLaplaceDefect h φ m p.1 :=
      (measurable_clusterLaplaceDefect h hφ_m m).comp (measurable_fst_fullPredictableSigma ℱ)
    exact hIoc.mul (ENNReal.measurable_ofReal.comp (hpred_m.mul hdef_m))
  let J_enn (m : M) (ω : Ω) : ℝ≥0∞ := ∫⁻ t, C_enn m (t, ω) ∂(N ω m).toMeasure
  let K_enn (m : M) (ω : Ω) : ℝ≥0∞ :=
    ∫⁻ t, C_enn m (t, ω) * hawkesIntensityENN μ h N m t ω ∂volume
  have hJK_lint (m : M) : ∫⁻ ω, J_enn m ω ∂P = ∫⁻ ω, K_enn m ω ∂P :=
    hH.lintegral_predictable_eq m (hC_m m)
  have hJ_lt (m : M) : ∫⁻ ω, J_enn m ω ∂P < ⊤ := by
    calc
      ∫⁻ ω, J_enn m ω ∂P
        ≤ ∫⁻ ω, (N ω m).toMeasure (Set.Ioc t₀ b) ∂P := by
          refine lintegral_mono fun ω ↦ ?_
          rw [← lintegral_indicator_one measurableSet_Ioc]
          refine lintegral_mono fun t ↦ ?_
          by_cases ht : t ∈ Set.Ioc t₀ b
          · simp only [C_enn, Set.indicator_of_mem ht, Pi.one_apply, one_mul]
            exact ENNReal.ofReal_le_one.mpr
              ((mul_le_mul (volterraPredM_le_one _ _ _ _ _ _ _ _)
                (clusterLaplaceDefect_le_one _ _ _ _) (clusterLaplaceDefect_nonneg _ _ _ _)
                zero_le_one).trans_eq (one_mul 1))
          · simp [C_enn, ht]
      _ < ⊤ := hH.lintegral_Ioc_lt_top m ht₀b
  have hK_lt (m : M) : ∫⁻ ω, K_enn m ω ∂P < ⊤ := by
    rw [← hJK_lint m]; exact hJ_lt m
  have hC_prod (m : M) : Measurable (C_enn m) :=
    (hC_m m).mono (fullPredictableSigma_le_prod ℱ) le_rfl
  have hJ_meas (m : M) : AEMeasurable (J_enn m) P := by
    have hJ_eq : J_enn m = fun ω ↦
        ∫⁻ t, C_enn m (t, ω) ∂((N ω m).toMeasure.restrict (Set.Ioc t₀ b)) := by
      ext ω
      dsimp only [J_enn]
      rw [← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun t ↦ ?_
      by_cases ht : t ∈ Set.Ioc t₀ b
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht]; simp [C_enn, ht]
    rw [hJ_eq]
    have hun : Measurable (uncurry fun (ω : Ω) (t : ℝ) ↦ C_enn m (t, ω)) :=
      (hC_prod m).comp measurable_swap
    have hμ : Measurable fun ω : Ω ↦ (N ω m).toMeasure.restrict (Set.Ioc t₀ b) :=
      (Measure.measurable_restrict measurableSet_Ioc).comp
        (PointConfig.measurable_toMeasure.comp (hH.measurable_process m))
    refine hun.aemeasurable_lintegral_measure hμ (Eventually.of_forall fun ω ↦ ?_)
    rw [Measure.restrict_apply_univ, (N ω m).toMeasure_apply measurableSet_Ioc]
    exact (ENat.toENNReal_lt_top.mpr
      (encard_lt_top_iff.mpr ((N ω m).finite_inter (Metric.isBounded_Ioc t₀ b)))).ne
  have hK_meas (m : M) : Measurable (K_enn m) := by
    have hlam_p : Measurable fun p : ℝ × Ω ↦ hawkesIntensityENN μ h N m p.1 p.2 :=
      (hH.measurable_hawkesIntensityENN m).mono (fullPredictableSigma_le_prod ℱ) le_rfl
    exact ((hC_prod m).mul hlam_p).comp measurable_swap |>.lintegral_prod_right'
  have hJK_int (m : M) : ∫ ω, (J_enn m ω).toReal ∂P = ∫ ω, (K_enn m ω).toReal ∂P := by
    rw [integral_toReal (hJ_meas m) (ae_lt_top' (hJ_meas m) (hJ_lt m).ne),
      integral_toReal (hK_meas m).aemeasurable (ae_lt_top (hK_meas m) (hK_lt m).ne), hJK_lint m]
  have hJ_int (m : M) : Integrable (fun ω ↦ (J_enn m ω).toReal) P :=
    ⟨(ENNReal.measurable_toReal.aemeasurable.comp_aemeasurable (hJ_meas m)).aestronglyMeasurable,
      hasFiniteIntegral_toReal_of_lintegral_ne_top (hJ_lt m).ne⟩
  have hK_int (m : M) : Integrable (fun ω ↦ (K_enn m ω).toReal) P :=
    ⟨(ENNReal.measurable_toReal.comp (hK_meas m)).aestronglyMeasurable,
      hasFiniteIntegral_toReal_of_lintegral_ne_top (hK_lt m).ne⟩
  have hlam_ae (m : M) :
      ∀ᵐ ω ∂P, ∫⁻ t in Set.Ioc t₀ b, hawkesIntensityENN μ h N m t ω ∂volume < ⊤ := by
    let C₁ : ℝ × Ω → ℝ≥0∞ := (Set.Ioc t₀ b ×ˢ Set.univ).indicator 1
    have hC₁ : Measurable[fullPredictableSigma ℱ, inferInstance] C₁ := by
      let _ : MeasurableSpace (ℝ × Ω) := fullPredictableSigma ℱ
      exact measurable_one.indicator
        (measurableSet_Ioc_prod_fullPredictableSigma t₀ b MeasurableSet.univ)
    have hid := hH.lintegral_predictable_eq m hC₁
    have hlhs : (∫⁻ ω, ∫⁻ t, C₁ (t, ω) ∂(N ω m).toMeasure ∂P) =
        ∫⁻ ω, (N ω m).toMeasure (Set.Ioc t₀ b) ∂P := by
      refine lintegral_congr fun ω ↦ ?_
      have hpt : (fun t ↦ C₁ (t, ω)) = (Set.Ioc t₀ b).indicator 1 := by
        ext t; by_cases ht : t ∈ Set.Ioc t₀ b <;> simp [C₁, ht]
      rw [hpt, lintegral_indicator_one measurableSet_Ioc]
    have hrhs : (∫⁻ ω, ∫⁻ t, C₁ (t, ω) * hawkesIntensityENN μ h N m t ω ∂volume ∂P) =
        ∫⁻ ω, ∫⁻ t in Set.Ioc t₀ b, hawkesIntensityENN μ h N m t ω ∂volume ∂P := by
      refine lintegral_congr fun ω ↦ ?_
      have hpt : (fun t ↦ C₁ (t, ω) * hawkesIntensityENN μ h N m t ω) =
          (Set.Ioc t₀ b).indicator (fun t ↦ hawkesIntensityENN μ h N m t ω) := by
        ext t; by_cases ht : t ∈ Set.Ioc t₀ b <;> simp [C₁, ht]
      rw [hpt, lintegral_indicator measurableSet_Ioc]
    have hfin_int : ∫⁻ ω, ∫⁻ t in Set.Ioc t₀ b, hawkesIntensityENN μ h N m t ω ∂volume ∂P < ⊤ := by
      rw [← hrhs, ← hid, hlhs]
      exact hH.lintegral_Ioc_lt_top m ht₀b
    have hm_int : Measurable fun ω ↦
        ∫⁻ t in Set.Ioc t₀ b, hawkesIntensityENN μ h N m t ω ∂volume := by
      have hm_lam : Measurable fun p : ℝ × Ω ↦ hawkesIntensityENN μ h N m p.1 p.2 :=
        (hH.measurable_hawkesIntensityENN m).mono (fullPredictableSigma_le_prod ℱ) le_rfl
      exact (hm_lam.comp measurable_swap).lintegral_prod_right'
        (ν := volume.restrict (Set.Ioc t₀ b))
    exact ae_lt_top hm_int hfin_int.ne
  have hae_good := (ae_mem_volterraGoodBaseEvent hH hstat hA1 hφ_m t₀ b).and
    (hH.ae_pairwise_disjoint.and (ae_all_iff.mpr hlam_ae))
  have hae_diff : (fun ω ↦ volterraRightM μ h N φ b b ω - volterraRightM μ h N φ b t₀ ω) =ᵐ[P]
      fun ω ↦ (∑ m : M, (K_enn m ω).toReal) - ∑ m : M, (J_enn m ω).toReal := by
    filter_upwards [hae_good] with ω ⟨hgood, hdisj, hlam⟩
    have hJ_eq (m : M) : (J_enn m ω).toReal = ∫ t in Set.Ioc t₀ b,
        volterraLeftM μ h N φ b t ω * clusterLaplaceDefect h φ m t ∂(N ω m).toMeasure := by
      let f_m : ℝ → ℝ := fun t ↦ volterraLeftM μ h N φ b t ω * clusterLaplaceDefect h φ m t
      have hm_f : Measurable f_m :=
        (measurable_volterraLeftM_time μ hH.measurable_kernel N hφ_m b ω).mul
          (measurable_clusterLaplaceDefect h hφ_m m)
      have hfin_Ioc : (N ω m).toMeasure (Set.Ioc t₀ b) < ⊤ := by
        rw [(N ω m).toMeasure_apply measurableSet_Ioc]
        exact ENat.toENNReal_lt_top.mpr
          (encard_lt_top_iff.mpr ((N ω m).finite_inter (Metric.isBounded_Ioc t₀ b)))
      have hint_f : IntegrableOn f_m (Set.Ioc t₀ b) (N ω m).toMeasure :=
        IntegrableOn.of_bound hfin_Ioc hm_f.aestronglyMeasurable 1
          (Eventually.of_forall fun t ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (volterraLeftM_nonneg _ _ _ _ _ _ _)
              (clusterLaplaceDefect_nonneg _ _ _ _))]
            exact (mul_le_mul (volterraLeftM_le_one _ _ _ _ _ _ _)
              (clusterLaplaceDefect_le_one _ _ _ _)
              (clusterLaplaceDefect_nonneg _ _ _ _) zero_le_one).trans_eq (one_mul 1))
      have hJ_l : J_enn m ω = ∫⁻ t in Set.Ioc t₀ b, ENNReal.ofReal (f_m t) ∂(N ω m).toMeasure := by
        rw [← lintegral_indicator measurableSet_Ioc]
        refine lintegral_congr fun t ↦ ?_
        by_cases ht : t ∈ Set.Ioc t₀ b
        · simp [C_enn, f_m, ht, volterraPredM_of_mem _ _ _ _ ht hgood]
        · simp [C_enn, ht]
      have hof := ofReal_integral_eq_lintegral_ofReal hint_f (Eventually.of_forall fun t ↦
        mul_nonneg (volterraLeftM_nonneg _ _ _ _ _ _ _) (clusterLaplaceDefect_nonneg _ _ _ _))
      rw [← hJ_l] at hof
      rw [← hof, ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun t _ ↦
        mul_nonneg (volterraLeftM_nonneg _ _ _ _ _ _ _) (clusterLaplaceDefect_nonneg _ _ _ _))]
    have hK_eq (m : M) : (K_enn m ω).toReal = ∫ t in Set.Ioc t₀ b,
        volterraLeftM μ h N φ b t ω *
          (hawkesIntensity μ h N m t ω * clusterLaplaceDefect h φ m t) := by
      let g_m : ℝ → ℝ := fun t ↦ volterraLeftM μ h N φ b t ω *
        (hawkesIntensity μ h N m t ω * clusterLaplaceDefect h φ m t)
      have hm_g : Measurable g_m :=
        (measurable_volterraLeftM_time μ hH.measurable_kernel N hφ_m b ω).mul
          ((measurable_hawkesIntensity_time μ hH.measurable_kernel N m ω).mul
            (measurable_clusterLaplaceDefect h hφ_m m))
      have hint_g : IntegrableOn g_m (Set.Ioc t₀ b) volume := by
        refine ⟨hm_g.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_eNorm]
        have hle : ∫⁻ t in Set.Ioc t₀ b, ‖g_m t‖ₑ ∂volume ≤
            ∫⁻ t in Set.Ioc t₀ b, hawkesIntensityENN μ h N m t ω ∂volume := by
          refine setLIntegral_mono' measurableSet_Ioc fun t _ ↦ ?_
          have hnn : 0 ≤ g_m t := mul_nonneg (volterraLeftM_nonneg _ _ _ _ _ _ _)
            (mul_nonneg (hawkesIntensity_nonneg _ _ _ _ _ _) (clusterLaplaceDefect_nonneg _ _ _ _))
          rw [Real.eNorm_eq_ofReal hnn]
          refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_toReal_le
          calc g_m t
              ≤ 1 * (hawkesIntensity μ h N m t ω * 1) :=
                mul_le_mul (volterraLeftM_le_one _ _ _ _ _ _ _)
                  (mul_le_mul_of_nonneg_left (clusterLaplaceDefect_le_one _ _ _ _)
                    (hawkesIntensity_nonneg _ _ _ _ _ _))
                  (mul_nonneg (hawkesIntensity_nonneg _ _ _ _ _ _)
                    (clusterLaplaceDefect_nonneg _ _ _ _)) zero_le_one
            _ = hawkesIntensity μ h N m t ω := by ring
        exact hle.trans_lt (hlam m)
      have hae_fin : ∀ᵐ t ∂(volume.restrict (Set.Ioc t₀ b)),
          hawkesIntensityENN μ h N m t ω < ⊤ :=
        ae_lt_top (measurable_hawkesIntensityENN_time μ hH.measurable_kernel N m ω) (hlam m).ne
      have hK_l : K_enn m ω = ∫⁻ t in Set.Ioc t₀ b, ENNReal.ofReal (g_m t) ∂volume := by
        have h1 : K_enn m ω = ∫⁻ t in Set.Ioc t₀ b,
            ENNReal.ofReal (volterraLeftM μ h N φ b t ω * clusterLaplaceDefect h φ m t) *
              hawkesIntensityENN μ h N m t ω ∂volume := by
          rw [← lintegral_indicator measurableSet_Ioc]
          refine lintegral_congr fun t ↦ ?_
          by_cases ht : t ∈ Set.Ioc t₀ b
          · simp [C_enn, ht, volterraPredM_of_mem _ _ _ _ ht hgood]
          · simp [C_enn, ht]
        rw [h1]
        refine lintegral_congr_ae ?_
        filter_upwards [hae_fin] with t ht_fin
        rw [← ENNReal.ofReal_toReal ht_fin.ne, ← hawkesIntensity_def,
          ← ENNReal.ofReal_mul (mul_nonneg (volterraLeftM_nonneg _ _ _ _ _ _ _)
            (clusterLaplaceDefect_nonneg _ _ _ _))]
        congr 1; simp only [g_m]; ring
      have hof := ofReal_integral_eq_lintegral_ofReal hint_g (Eventually.of_forall fun t ↦
        mul_nonneg (volterraLeftM_nonneg _ _ _ _ _ _ _)
          (mul_nonneg (hawkesIntensity_nonneg _ _ _ _ _ _) (clusterLaplaceDefect_nonneg _ _ _ _)))
      rw [← hK_l] at hof
      rw [← hof, ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun t _ ↦
        mul_nonneg (volterraLeftM_nonneg _ _ _ _ _ _ _) (mul_nonneg
          (hawkesIntensity_nonneg _ _ _ _ _ _) (clusterLaplaceDefect_nonneg _ _ _ _)))]
    have hftc := volterraPiecewiseFTC_Ioc μ hH.measurable_kernel hA1 hφ_m hφ_nn hφ_le hφ_supp
      hgood hdisj hlam
      (Finset.univ.biUnion fun m : M ↦
        ((N ω m).finite_inter (Metric.isBounded_Ioc t₀ b)).toFinset).card t₀ b le_rfl
      ht₀b.le le_rfl le_rfl
    have hint_sum : (∫ t in Set.Ioc t₀ b, volterraLeftM μ h N φ b t ω *
          ∑ m : M, hawkesIntensity μ h N m t ω * clusterLaplaceDefect h φ m t) =
        ∑ m : M, (K_enn m ω).toReal := by
      have hdist : (fun t : ℝ ↦ volterraLeftM μ h N φ b t ω *
            ∑ m : M, hawkesIntensity μ h N m t ω * clusterLaplaceDefect h φ m t) =
          fun t : ℝ ↦ ∑ m : M, volterraLeftM μ h N φ b t ω *
            (hawkesIntensity μ h N m t ω * clusterLaplaceDefect h φ m t) :=
        funext fun t ↦ Finset.mul_sum _ _ _
      have hint_term (m : M) : IntegrableOn (fun t : ℝ ↦ volterraLeftM μ h N φ b t ω *
            (hawkesIntensity μ h N m t ω * clusterLaplaceDefect h φ m t))
          (Set.Ioc t₀ b) volume := by
        have hm_t : Measurable fun t : ℝ ↦ volterraLeftM μ h N φ b t ω *
            (hawkesIntensity μ h N m t ω * clusterLaplaceDefect h φ m t) :=
          (measurable_volterraLeftM_time μ hH.measurable_kernel N hφ_m b ω).mul
            ((measurable_hawkesIntensity_time μ hH.measurable_kernel N m ω).mul
              (measurable_clusterLaplaceDefect h hφ_m m))
        refine ⟨hm_t.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_eNorm]
        have hle : ∫⁻ t in Set.Ioc t₀ b, ‖volterraLeftM μ h N φ b t ω *
              (hawkesIntensity μ h N m t ω * clusterLaplaceDefect h φ m t)‖ₑ ∂volume ≤
            ∫⁻ t in Set.Ioc t₀ b, hawkesIntensityENN μ h N m t ω ∂volume := by
          refine setLIntegral_mono' measurableSet_Ioc fun t _ ↦ ?_
          have hnn : 0 ≤ volterraLeftM μ h N φ b t ω *
              (hawkesIntensity μ h N m t ω * clusterLaplaceDefect h φ m t) :=
            mul_nonneg (volterraLeftM_nonneg _ _ _ _ _ _ _)
              (mul_nonneg (hawkesIntensity_nonneg _ _ _ _ _ _)
                (clusterLaplaceDefect_nonneg _ _ _ _))
          rw [Real.eNorm_eq_ofReal hnn]
          refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_toReal_le
          calc volterraLeftM μ h N φ b t ω *
                (hawkesIntensity μ h N m t ω * clusterLaplaceDefect h φ m t)
              ≤ 1 * (hawkesIntensity μ h N m t ω * 1) :=
                mul_le_mul (volterraLeftM_le_one _ _ _ _ _ _ _)
                  (mul_le_mul_of_nonneg_left (clusterLaplaceDefect_le_one _ _ _ _)
                    (hawkesIntensity_nonneg _ _ _ _ _ _))
                  (mul_nonneg (hawkesIntensity_nonneg _ _ _ _ _ _)
                    (clusterLaplaceDefect_nonneg _ _ _ _)) zero_le_one
            _ = hawkesIntensity μ h N m t ω := by ring
        exact hle.trans_lt (hlam m)
      rw [hdist, integral_finsetSum Finset.univ fun m _ ↦ hint_term m]
      exact Finset.sum_congr rfl fun m _ ↦ (hK_eq m).symm
    rw [hftc, hint_sum]
    congr 1
    exact Finset.sum_congr rfl fun m _ ↦ (hJ_eq m).symm
  have hM_int (t : ℝ) : Integrable (volterraRightM μ h N φ b t) P :=
    Integrable.of_bound
      (measurable_volterraRightM μ hH.measurable_kernel hH.measurable_process
        hφ_m b t).aestronglyMeasurable
      1 (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (volterraRightM_nonneg _ _ _ _ _ _ _)]
        exact volterraRightM_le_one _ _ _ _ _ _ _)
  have hdiff : (∫ ω, volterraRightM μ h N φ b b ω ∂P) -
      (∫ ω, volterraRightM μ h N φ b t₀ ω ∂P) = 0 := by
    rw [← integral_sub (hM_int b) (hM_int t₀), integral_congr_ae hae_diff,
      integral_sub (integrable_finsetSum Finset.univ fun m _ ↦ hK_int m)
        (integrable_finsetSum Finset.univ fun m _ ↦ hJ_int m),
      integral_finsetSum Finset.univ fun m _ ↦ hK_int m,
      integral_finsetSum Finset.univ fun m _ ↦ hJ_int m]
    simp_rw [hJK_int, sub_self]
  exact sub_eq_zero.mp hdiff

end VolterraMartingale

end Papers.arxiv_2505_15253
