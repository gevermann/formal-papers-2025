module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contador, Zheyang Wu, "Optimal
   Adjustment and Combination of Independent Discrete $p$-Values", arXiv:2508.02647 (v1),
   https://arxiv.org/abs/2508.02647. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02647.MinimumDistance
public import Papers.arxiv_2508_02647.ClassicalMoments
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Convolution
import TauCeti.Probability.Cdf
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Logistic.Moments
import TauCeti.Probability.Quantile
import TauCeti.Probability.Quantile.Map

/-! # Scale Equivariance, Wasserstein Lower Bound, and Variance-Difference Upper Bounds
Section 3 and Appendix A accuracy bounds of Contador and Wu (`arXiv:2508.02647v1`) under standard
Lean axioms: scale/affine equivariance (`main.tex:367`), scaled lower bound Eq. (8)
(`\label{eq:lowerbound}`, `main.tex:380-383, 907-908, 911-924`), and Lemma 4
(`\label{lem:vardifference}`, `main.tex:395-400, 926-932, 935-957, 959-960`) with `C = 2` bounds
and sharp repaired Gaussian bounds (`README.md#formalization-notes`). -/

public section
namespace Papers.arxiv_2508_02647
open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability
open scoped Topology ENNReal NNReal
local instance instProbChiSqTwoWB : IsProbabilityMeasure (chiSquaredMeasure 2) :=
  isProbabilityMeasure_chiSquaredMeasure (by norm_num)
local instance instProbLogisticStdWB : IsProbabilityMeasure (logisticMeasure 0 1) :=
  isProbabilityMeasure_logisticMeasure zero_lt_one 0

/-! ### 1. Scale and affine equivariance of `wasserstein2Dist` and adjusted cells -/
private lemma isProb_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → β} (hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hf).mpr inferInstance
private lemma isProb_disc_map {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) {f : ℝ → ℝ}
    (hf : Measurable f) : IsProbabilityMeasure ((discretePValueMeasure F).map f) :=
  have := hF.isProbabilityMeasure; isProb_map hf.aemeasurable
private lemma memLp_id_map_affine (t s : ℝ) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : MemLp id 2 μ) : MemLp id 2 (μ.map (fun y ↦ t + s * y)) :=
  (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).mpr
    ((memLp_const t).add (hμ.const_mul s))
private lemma quantile_map_const_mul_ae_of_neg {a : ℝ} (ha : a < 0) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] : (μ.map (a * ·)).quantile =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun u ↦ a * μ.quantile (1 - u) := by
  have hmp : (volume.restrict (Ioo (0 : ℝ) 1)).map (fun u ↦ -μ.quantile (1 - u)) =
      μ.map Neg.neg := by
    rw [show (fun u ↦ -μ.quantile (1 - u)) = Neg.neg ∘ (μ.quantile ∘ (1 - ·)) from rfl,
      ← Measure.map_map (by fun_prop) (μ.measurable_quantile.comp (by fun_prop)),
      ← Measure.map_map μ.measurable_quantile (by fun_prop), map_one_sub_volume_Ioo,
      μ.map_quantile_volume_Ioo]
  have hneg := hmp ▸ Measure.quantile_map_volume_Ioo_ae fun _ hu _ hv _ ↦ neg_le_neg
    (μ.monotoneOn_quantile ⟨by linarith [hv.2], by linarith [hv.1]⟩
      ⟨by linarith [hu.2], by linarith [hu.1]⟩ (by linarith))
  have := isProb_map (μ := μ) measurable_neg.aemeasurable
  rw [show μ.map (a * ·) = (μ.map Neg.neg).map ((-a) * ·) from by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]; congr 1; funext x; simp]
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hneg] with u hu hu2
  rw [Measure.quantile_map_const_mul (by linarith) hu.1 hu.2, hu2]; ring
/-- Scale equivariance `W_2(a Z, a \tilde{Y}) = |a| W_2(Z, \tilde{Y})` (`main.tex:367`). -/
theorem wasserstein2Dist_map_const_mul (a : ℝ) {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    wasserstein2Dist (μ.map (a * ·)) (ν.map (a * ·)) = |a| * wasserstein2Dist μ ν := by
  have hpos {b : ℝ} (hb : 0 < b) :
      wasserstein2Dist (μ.map (b * ·)) (ν.map (b * ·)) = b * wasserstein2Dist μ ν := by
    have := isProb_map (μ := μ) (f := (b * ·)) (by fun_prop)
    have := isProb_map (μ := ν) (f := (b * ·)) (by fun_prop)
    have hsq : wasserstein2Dist (μ.map (b * ·)) (ν.map (b * ·)) ^ 2 =
        (b * wasserstein2Dist μ ν) ^ 2 := by
      rw [wasserstein2Dist_sq_eq_setIntegral_quantile_sub
          (by simpa using memLp_id_map_affine 0 b hμ) (by simpa using memLp_id_map_affine 0 b hν),
        setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ by
          rw [Measure.quantile_map_const_mul hb.le hw.1 hw.2,
            Measure.quantile_map_const_mul hb.le hw.1 hw.2, ← mul_sub, mul_pow],
        integral_const_mul, ← wasserstein2Dist_sq_eq_setIntegral_quantile_sub hμ hν, mul_pow]
    nlinarith [wasserstein2Dist_nonneg (μ.map (b * ·)) (ν.map (b * ·)),
      mul_nonneg hb.le (wasserstein2Dist_nonneg μ ν)]
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hneg (ρ : Measure ℝ) : ρ.map (a * ·) = (ρ.map ((-a) * ·)).map (Homeomorph.neg ℝ) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]; congr 1; funext x; simp
    rw [hneg μ, hneg ν, wasserstein2Dist_def, TauCeti.wassersteinEDist_map_eq
      (Homeomorph.neg ℝ).measurableEmbedding isometry_neg, ← wasserstein2Dist_def,
      hpos (neg_pos.mpr ha), abs_of_neg ha]
  · simp_rw [zero_mul, Measure.map_const, measure_univ, one_smul, wasserstein2Dist_self, abs_zero,
      zero_mul]
  · rw [hpos ha, abs_of_pos ha]
/-- Affine equivariance `W_2(t + s Z, t + s \tilde{Y}) = |s| W_2(Z, \tilde{Y})`. -/
theorem wasserstein2Dist_map_affine (t s : ℝ) {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    wasserstein2Dist (μ.map (fun y ↦ t + s * y)) (ν.map (fun y ↦ t + s * y)) =
      |s| * wasserstein2Dist μ ν := by
  have h1 (ρ : Measure ℝ) : ρ.map (fun y ↦ t + s * y) = (ρ.map (s * ·)).map (t + ·) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  rw [h1 μ, h1 ν, wasserstein2Dist_def, TauCeti.wassersteinEDist_map_add_left,
    ← wasserstein2Dist_def, wasserstein2Dist_map_const_mul s hμ hν]
private lemma cell_map_const_mul {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) (a : ℝ) (f g : ℝ → ℝ)
    (k : ℕ) (hae : f =ᵐ[volume.restrict (Ioo (F k) (F (k + 1)))] fun w ↦ a * g w) :
    (∫ w in F k..F (k + 1), f w) / (F (k + 1) - F k) =
      a * ((∫ w in F k..F (k + 1), g w) / (F (k + 1) - F k)) := by
  have hle := hF.monotone (Nat.le_succ k)
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, integral_congr_ae hae, integral_const_mul]; ring
section CellScale
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F)
include hF
/-- Auxiliary cell-scaling and sign-reversal corollaries of Theorem 1 (`\label{thm:zopti}`,
`main.tex:244-246, 250-251`) and `W_2` scale equivariance (`main.tex:367`). -/
theorem optLowerCell_map_const_mul_of_nonneg {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    optLowerCell (μ.map (a * ·)) F k = a * optLowerCell μ F k :=
  optLowerCell_def _ F k ▸ optLowerCell_def μ F k ▸ cell_map_const_mul hF a _ _ k
    (ae_restrict_of_forall_mem measurableSet_Ioo fun _ hw ↦ Measure.quantile_map_const_mul ha
      ((hF.nonneg k).trans_lt hw.1) (hw.2.trans_le (hF.le_one (k + 1))))
theorem optUpperCell_map_const_mul_of_nonneg {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    optUpperCell (μ.map (a * ·)) F k = a * optUpperCell μ F k :=
  optUpperCell_def _ F k ▸ optUpperCell_def μ F k ▸ cell_map_const_mul hF a _ _ k
    (ae_restrict_of_forall_mem measurableSet_Ioo fun _ hw ↦ Measure.quantile_map_const_mul ha
      (sub_pos.mpr (hw.2.trans_le (hF.le_one (k + 1))))
      (sub_lt_self 1 ((hF.nonneg k).trans_lt hw.1)))
theorem optLowerCell_map_const_mul_of_neg {a : ℝ} (ha : a < 0) (k : ℕ) :
    optLowerCell (μ.map (a * ·)) F k = a * optUpperCell μ F k :=
  optLowerCell_def _ F k ▸ optUpperCell_def μ F k ▸ cell_map_const_mul hF a _ _ k
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo (hF.nonneg k) (hF.le_one (k + 1)))
      (quantile_map_const_mul_ae_of_neg ha))
theorem optUpperCell_map_const_mul_of_neg {a : ℝ} (ha : a < 0) (k : ℕ) :
    optUpperCell (μ.map (a * ·)) F k = a * optLowerCell μ F k := by
  rw [optUpperCell_def, optLowerCell_def]; refine cell_map_const_mul hF a _ _ k
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo (hF.nonneg k) (hF.le_one (k + 1))) ?_)
  filter_upwards [measurePreserving_one_sub_Ioo.quasiMeasurePreserving.ae
    (quantile_map_const_mul_ae_of_neg ha (μ := μ))] with w hw; simpa [sub_sub_cancel] using hw
end CellScale

/-! ### 2. Scaled Wasserstein lower bound Eq. (8) -/
/-- Fundamental 1D quantile constancy: `μ.quantile w = z` on `(μ.real (Iio z), μ.real (Iic z))`. -/
theorem quantile_eq_of_mem_Ioo_measureReal {μ : Measure ℝ} [IsProbabilityMeasure μ] {z w : ℝ}
    (hw : w ∈ Ioo (μ.real (Iio z)) (μ.real (Iic z))) : μ.quantile w = z := by
  have h0 : 0 < w := measureReal_nonneg.trans_lt hw.1
  have h1 : w < 1 := hw.2.trans_le measureReal_le_one
  refine le_antisymm ((Measure.quantile_le_iff μ h0 h1).mpr (cdf_eq_real μ z ▸ hw.2.le)) ?_
  by_contra! hlt; have hcdf := Measure.le_cdf_quantile μ h1; rw [cdf_eq_real] at hcdf
  linarith [hw.1, measureReal_mono (μ := μ)
    (fun _ hx ↦ mem_Iio.mpr ((mem_Iic.mp hx).trans_lt hlt)) (measure_ne_top μ _)]
/-- Cell-level squared `W_2` discrepancy `∫_{(P(Z<z_k), P(Z≤z_k))} (z_k - G̃⁻¹(w))² dw`. -/
noncomputable def cellWassersteinSq (μ_Z μtilde : Measure ℝ) (z : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∫ w in Ioo (μ_Z.real (Iio (z k))) (μ_Z.real (Iic (z k))), (z k - μtilde.quantile w) ^ 2
theorem cellWassersteinSq_def (μ_Z μtilde : Measure ℝ) (z : ℕ → ℝ) (k : ℕ) :
    cellWassersteinSq μ_Z μtilde z k = ∫ w in Ioo (μ_Z.real (Iio (z k))) (μ_Z.real (Iic (z k))),
      (z k - μtilde.quantile w) ^ 2 := by rfl
@[simp] theorem cellWassersteinSq_nonneg (μ_Z μtilde : Measure ℝ) (z : ℕ → ℝ) (k : ℕ) :
    0 ≤ cellWassersteinSq μ_Z μtilde z k :=
  setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
/-- Unconditional single-cell lower bound `cellWassersteinSq μ_Z μtilde z k ≤ W_2(μ_Z, μtilde)²`. -/
theorem cellWassersteinSq_le_wasserstein2Dist_sq {μ_Z μtilde : Measure ℝ}
    [IsProbabilityMeasure μ_Z] [IsProbabilityMeasure μtilde] (hZ2 : MemLp id 2 μ_Z)
    (htilde2 : MemLp id 2 μtilde) (z : ℕ → ℝ) (k : ℕ) :
    cellWassersteinSq μ_Z μtilde z k ≤ wasserstein2Dist μ_Z μtilde ^ 2 := by
  have hsub : Ioo (μ_Z.real (Iio (z k))) (μ_Z.real (Iic (z k))) ⊆ Ioo (0 : ℝ) 1 := fun _ hw ↦
    ⟨measureReal_nonneg.trans_lt hw.1, hw.2.trans_le measureReal_le_one⟩
  rw [cellWassersteinSq_def, wasserstein2Dist_sq_eq_setIntegral_quantile_sub hZ2 htilde2,
    setIntegral_congr_fun measurableSet_Ioo
      fun _ hw ↦ by rw [← quantile_eq_of_mem_Ioo_measureReal hw]]
  exact setIntegral_mono_set (((memLp_quantile_two_of_memLp_id hZ2).sub
    (memLp_quantile_two_of_memLp_id htilde2)).integrable_sq) (Filter.Eventually.of_forall fun _ ↦
    sq_nonneg _) (ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]))
/-- Strictly monotone cell sequence on active support cells `F k < 1`. -/
def IsStrictMonoCellSeq (F z : ℕ → ℝ) : Prop := ∀ ⦃j k : ℕ⦄, j < k → F k < 1 → z j < z k
theorem isStrictMonoCellSeq_def (F z : ℕ → ℝ) :
    IsStrictMonoCellSeq F z = ∀ ⦃j k : ℕ⦄, j < k → F k < 1 → z j < z k := by rfl
theorem isStrictMonoCellSeq_iff {F z : ℕ → ℝ} :
    IsStrictMonoCellSeq F z ↔ ∀ ⦃j k : ℕ⦄, j < k → F k < 1 → z j < z k := Iff.rfl
/-- Strictly antitone cell sequence on active support cells `F k < 1`. -/
def IsStrictAntiCellSeq (F z : ℕ → ℝ) : Prop := ∀ ⦃j k : ℕ⦄, j < k → F k < 1 → z k < z j
theorem isStrictAntiCellSeq_def (F z : ℕ → ℝ) :
    IsStrictAntiCellSeq F z = ∀ ⦃j k : ℕ⦄, j < k → F k < 1 → z k < z j := by rfl
theorem isStrictAntiCellSeq_iff {F z : ℕ → ℝ} :
    IsStrictAntiCellSeq F z ↔ ∀ ⦃j k : ℕ⦄, j < k → F k < 1 → z k < z j := Iff.rfl
private lemma tsum_ennreal_diff_lt {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) (k : ℕ) :
    (∑' j : ℕ, if j < k then ENNReal.ofReal (F (j + 1) - F j) else 0) = ENNReal.ofReal (F k) := by
  rw [tsum_eq_sum (s := Finset.range k) (fun j hj ↦ by simp [Finset.mem_range.not.mp hj]),
    Finset.sum_congr rfl fun j hj ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hj) h,
    ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hF.diff_nonneg j), Finset.sum_range_sub, hF.zero,
    sub_zero]
private lemma tsum_ennreal_diff_ge {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) (k : ℕ) :
    (∑' j : ℕ, if k ≤ j then ENNReal.ofReal (F (j + 1) - F j) else 0) =
      ENNReal.ofReal (1 - F k) := by
  have hadd : (∑' j : ℕ, if k ≤ j then ENNReal.ofReal (F (j + 1) - F j) else 0) +
      ENNReal.ofReal (F k) = ENNReal.ofReal 1 := by
    rw [← tsum_ennreal_diff_lt hF k, ← CompleteLattice.summable.tsum_add CompleteLattice.summable,
      ← hF.tsum_mass, ENNReal.ofReal_tsum_of_nonneg hF.diff_nonneg hF.summable_mass]
    exact tsum_congr fun j ↦ by split_ifs <;> simp <;> omega
  rw [ENNReal.eq_sub_of_add_eq' ENNReal.ofReal_ne_top hadd, ← ENNReal.ofReal_sub 1 (hF.nonneg _)]
private lemma measure_map_stepFromSeq_pred {F z : ℕ → ℝ} (hF : IsDiscretePValueSeq F) {s : Set ℝ}
    (hs : MeasurableSet s) (P : ℕ → Prop) [DecidablePred P]
    (hiff : ∀ j : ℕ, F j < 1 → (z j ∈ s ↔ P j)) :
    ((discretePValueMeasure F).map (stepFromSeq F z)) s =
      ∑' j : ℕ, if P j then ENNReal.ofReal (F (j + 1) - F j) else 0 := by
  classical
  have hm := measurable_stepFromSeq F z
  rw [Measure.map_apply hm hs, discretePValueMeasure_def, Measure.sum_apply _ (hm hs)]
  refine tsum_congr fun j ↦ ?_; by_cases hFj : F j < 1
  · rw [smul_apply, Measure.dirac_apply' _ (hm hs), smul_eq_mul, Set.indicator_apply, mem_preimage,
      Pi.one_apply, stepFromSeq_atom hF z hFj]
    split_ifs with h1 h2 h2 <;> first | exact mul_one _ | exact mul_zero _ |
      exact absurd ((hiff j hFj).mp h1) h2 | exact absurd ((hiff j hFj).mpr h2) h1
  · simp [hF.eq_succ_of_eq_one (le_antisymm (hF.le_one j) (not_lt.mp hFj))]
private lemma measureReal_stepFromSeq_pred {F z : ℕ → ℝ} (hF : IsDiscretePValueSeq F) {s : Set ℝ}
    (hs : MeasurableSet s) (P : ℕ → Prop) [DecidablePred P] {val : ℝ} (h0 : 0 ≤ val)
    (hsum : (∑' j : ℕ, if P j then ENNReal.ofReal (F (j + 1) - F j) else 0) = ENNReal.ofReal val)
    (hiff : ∀ j : ℕ, F j < 1 → (z j ∈ s ↔ P j)) :
    ((discretePValueMeasure F).map (stepFromSeq F z)).real s = val := by
  rw [Measure.real, measure_map_stepFromSeq_pred hF hs P hiff, hsum, ENNReal.toReal_ofReal h0]
/-- Exact sublevel probabilities `P(Z < z k)` and `P(Z ≤ z k)` for strictly monotone and strictly
antitone step adjustments on active cells `F k < 1`. -/
theorem measureReal_map_stepFromSeq_of_strictMono {F z : ℕ → ℝ} (hF : IsDiscretePValueSeq F)
    (hz : IsStrictMonoCellSeq F z) {k : ℕ} (hk : F k < 1) :
    ((discretePValueMeasure F).map (stepFromSeq F z)).real (Iio (z k)) = F k ∧
      ((discretePValueMeasure F).map (stepFromSeq F z)).real (Iic (z k)) = F (k + 1) :=
  ⟨measureReal_stepFromSeq_pred hF measurableSet_Iio (· < k) (hF.nonneg k)
      (tsum_ennreal_diff_lt hF k) fun _ hFj ↦ ⟨fun h ↦ lt_of_not_ge fun hkj ↦ hkj.eq_or_lt.elim
        (fun heq ↦ h.ne (heq ▸ rfl)) fun hgt ↦ (hz hgt hFj).not_gt h, fun hjk ↦ hz hjk hk⟩,
   measureReal_stepFromSeq_pred hF measurableSet_Iic (· < k + 1) (hF.nonneg _)
      (tsum_ennreal_diff_lt hF _) fun j hFj ↦ ⟨fun h ↦ by
        by_contra hkj; exact (hz (by omega : k < j) hFj).not_ge h,
        fun hjk ↦ (Nat.lt_succ_iff_lt_or_eq.mp hjk).elim (fun h ↦ (hz h hk).le) (· ▸ le_rfl)⟩⟩
theorem measureReal_map_stepFromSeq_of_strictAnti {F z : ℕ → ℝ} (hF : IsDiscretePValueSeq F)
    (hz : IsStrictAntiCellSeq F z) {k : ℕ} (hk : F k < 1) :
    ((discretePValueMeasure F).map (stepFromSeq F z)).real (Iio (z k)) = 1 - F (k + 1) ∧
      ((discretePValueMeasure F).map (stepFromSeq F z)).real (Iic (z k)) = 1 - F k :=
  ⟨measureReal_stepFromSeq_pred hF measurableSet_Iio (k + 1 ≤ ·) (sub_nonneg.mpr (hF.le_one _))
      (tsum_ennreal_diff_ge hF _) fun _ hFj ↦ ⟨fun h ↦ by
        by_contra hjk; exact (Nat.lt_succ_iff_lt_or_eq.mp (not_le.mp hjk)).elim
          (fun hlt ↦ (hz hlt hk).asymm h) (fun heq ↦ lt_irrefl _ (heq ▸ h)),
        fun hkj ↦ hz (Nat.lt_of_succ_le hkj) hFj⟩,
   measureReal_stepFromSeq_pred hF measurableSet_Iic (k ≤ ·) (sub_nonneg.mpr (hF.le_one _))
      (tsum_ennreal_diff_ge hF k) fun _ hFj ↦ ⟨fun h ↦ by
        by_contra hkj; exact (hz (not_le.mp hkj) hk).not_ge h,
        fun hkj ↦ hkj.eq_or_lt.elim (· ▸ le_rfl) fun h ↦ (hz h hFj).le⟩⟩
theorem measureReal_map_optLowerMap_atoms {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) (hμ2 : MemLp id 2 μ) {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F)
    {k : ℕ} (hk : F k < 1) :
    ((discretePValueMeasure F).map (optLowerMap μ F)).real (Iio (optLowerCell μ F k)) = F k ∧
      ((discretePValueMeasure F).map (optLowerMap μ F)).real (Iic (optLowerCell μ F k)) =
        F (k + 1) := optLowerMap_def μ F ▸ measureReal_map_stepFromSeq_of_strictMono hF
  (fun _ _ hjk hFk ↦ optLowerCell_strictMono hF hcont hμ2 hjk hFk) hk
theorem measureReal_map_optUpperMap_atoms {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) (hμ2 : MemLp id 2 μ) {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F)
    {k : ℕ} (hk : F k < 1) :
    ((discretePValueMeasure F).map (optUpperMap μ F)).real (Iio (optUpperCell μ F k)) =
        1 - F (k + 1) ∧
      ((discretePValueMeasure F).map (optUpperMap μ F)).real (Iic (optUpperCell μ F k)) =
        1 - F k := optUpperMap_def μ F ▸ measureReal_map_stepFromSeq_of_strictAnti hF
  (fun _ _ hjk hFk ↦ optUpperCell_strictAnti hF hcont hμ2 hjk hFk) hk
private lemma iUnion_Ioo_ae_eq_WB {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) :
    (⋃ k : ℕ, Ioo (F k) (F (k + 1))) =ᵐ[volume] Ioo (0 : ℝ) 1 := by
  have hsub : (⋃ k : ℕ, Ioo (F k) (F (k + 1))) ⊆ Ioo (0 : ℝ) 1 := iUnion_subset fun k _ hw ↦
    ⟨(hF.nonneg k).trans_lt hw.1, hw.2.trans_le (hF.le_one (k + 1))⟩
  refine ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty],
    measure_mono_null (fun x ⟨hx, hnx⟩ ↦ ?_) ((Set.countable_range F).measure_zero volume)⟩
  rcases hF.exists_mem_Ioc hx.1 hx.2 with ⟨k, hxk⟩
  exact ⟨k + 1, le_antisymm (not_lt.mp fun h ↦ hnx (mem_iUnion.mpr ⟨k, hxk.1, h⟩)) hxk.2⟩
private lemma hasSum_cellWassersteinSq_of_Ioo {F z a b : ℕ → ℝ} (hF : IsDiscretePValueSeq F)
    {μtilde : Measure ℝ} [IsProbabilityMeasure μtilde]
    (hz2 : MemLp (stepFromSeq F z) 2 (discretePValueMeasure F)) (htilde2 : MemLp id 2 μtilde)
    (hd : Pairwise (Function.onFun Disjoint fun k : ℕ ↦ Ioo (a k) (b k)))
    (hu : (⋃ k : ℕ, Ioo (a k) (b k)) =ᵐ[volume] Ioo (0 : ℝ) 1)
    (hab : ∀ k, F k < 1 → ((discretePValueMeasure F).map (stepFromSeq F z)).real (Iio (z k)) = a k ∧
      ((discretePValueMeasure F).map (stepFromSeq F z)).real (Iic (z k)) = b k)
    (heq : ∀ k, ¬ F k < 1 → a k = b k) : HasSum (fun k : ℕ ↦ if F k < 1 then
      cellWassersteinSq ((discretePValueMeasure F).map (stepFromSeq F z)) μtilde z k else 0)
      (wasserstein2Dist ((discretePValueMeasure F).map (stepFromSeq F z)) μtilde ^ 2) := by
  let μ_Z := (discretePValueMeasure F).map (stepFromSeq F z); have hm := measurable_stepFromSeq F z
  have := isProb_disc_map hF hm
  have hZ2 : MemLp id 2 μ_Z :=
    (memLp_map_measure_iff aestronglyMeasurable_id hm.aemeasurable).mpr hz2
  rw [wasserstein2Dist_sq_eq_setIntegral_quantile_sub hZ2 htilde2]
  have hint : IntegrableOn (fun w ↦ (μ_Z.quantile w - μtilde.quantile w) ^ 2)
      (⋃ k, Ioo (a k) (b k)) volume := by
    rw [IntegrableOn, Measure.restrict_congr_set hu]
    exact ((memLp_quantile_two_of_memLp_id hZ2).sub
      (memLp_quantile_two_of_memLp_id htilde2)).integrable_sq
  have hsum := hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioo) hd hint
  rw [setIntegral_congr_set hu] at hsum; refine hsum.congr_fun fun k ↦ ?_; by_cases hk : F k < 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), cellWassersteinSq_def, (hab k hk).1,
      (hab k hk).2]
    exact setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ by
      rw [quantile_eq_of_mem_Ioo_measureReal (μ := μ_Z) ((hab k hk).1 ▸ (hab k hk).2 ▸ hw)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), heq k hk, Ioo_self, setIntegral_empty]
/-- Active-cell series decomposition of `W_2(Z, \tilde{Y})^2` (`main.tex:917`) for strictly
monotone and strictly antitone discrete cell adjustments. -/
theorem hasSum_active_cellWassersteinSq_of_strictMono {F z : ℕ → ℝ} (hF : IsDiscretePValueSeq F)
    (hz : IsStrictMonoCellSeq F z) {μtilde : Measure ℝ} [IsProbabilityMeasure μtilde]
    (hz2 : MemLp (stepFromSeq F z) 2 (discretePValueMeasure F)) (htilde2 : MemLp id 2 μtilde) :
    HasSum (fun k : ℕ ↦ if F k < 1 then
        cellWassersteinSq ((discretePValueMeasure F).map (stepFromSeq F z)) μtilde z k else 0)
      (wasserstein2Dist ((discretePValueMeasure F).map (stepFromSeq F z)) μtilde ^ 2) :=
  hasSum_cellWassersteinSq_of_Ioo hF hz2 htilde2
    (fun j k hjk ↦ Set.disjoint_left.mpr fun _ hxj hxk ↦ (lt_trichotomy j k).elim
      (fun h ↦ by linarith [hxj.2, hxk.1, hF.monotone (Nat.succ_le_of_lt h)])
      fun h ↦ h.elim hjk fun h ↦ by linarith [hxk.2, hxj.1, hF.monotone (Nat.succ_le_of_lt h)])
    (iUnion_Ioo_ae_eq_WB hF) (fun _ hk ↦ measureReal_map_stepFromSeq_of_strictMono hF hz hk)
    fun k hk ↦ (hF.eq_succ_of_eq_one (le_antisymm (hF.le_one k) (not_lt.mp hk))).symm
theorem hasSum_active_cellWassersteinSq_of_strictAnti {F z : ℕ → ℝ} (hF : IsDiscretePValueSeq F)
    (hz : IsStrictAntiCellSeq F z) {μtilde : Measure ℝ} [IsProbabilityMeasure μtilde]
    (hz2 : MemLp (stepFromSeq F z) 2 (discretePValueMeasure F)) (htilde2 : MemLp id 2 μtilde) :
    HasSum (fun k : ℕ ↦ if F k < 1 then
        cellWassersteinSq ((discretePValueMeasure F).map (stepFromSeq F z)) μtilde z k else 0)
      (wasserstein2Dist ((discretePValueMeasure F).map (stepFromSeq F z)) μtilde ^ 2) := by
  have hu : (⋃ k : ℕ, Ioo (1 - F (k + 1)) (1 - F k)) =ᵐ[volume] Ioo (0 : ℝ) 1 := by
    have h1 : (⋃ k : ℕ, Ioo (1 - F (k + 1)) (1 - F k)) =
        (1 - ·) ⁻¹' (⋃ k : ℕ, Ioo (F k) (F (k + 1))) := by
      ext; simp only [mem_iUnion, mem_preimage, mem_Ioo]
      exact exists_congr fun _ ↦ ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have h2 : (1 - ·) ⁻¹' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
      ext; simp only [mem_preimage, mem_Ioo]
      exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rw [h1, ← h2]; exact (⟨by fun_prop, Measure.map_sub_left_eq_self volume 1⟩ :
      MeasurePreserving (fun x : ℝ ↦ 1 - x) volume volume).quasiMeasurePreserving.preimage_ae_eq
        (iUnion_Ioo_ae_eq_WB hF)
  exact hasSum_cellWassersteinSq_of_Ioo hF hz2 htilde2
    (fun j k hjk ↦ Set.disjoint_left.mpr fun _ hxj hxk ↦ (lt_trichotomy j k).elim
      (fun h ↦ by linarith [hxj.1, hxk.2, hF.monotone (Nat.succ_le_of_lt h)])
      fun h ↦ h.elim hjk fun h ↦ by linarith [hxk.1, hxj.2, hF.monotone (Nat.succ_le_of_lt h)])
    hu (fun _ hk ↦ measureReal_map_stepFromSeq_of_strictAnti hF hz hk)
    fun k hk ↦ by rw [hF.eq_succ_of_eq_one (le_antisymm (hF.le_one k) (not_lt.mp hk))]
/-- Maximum attainment for `cellWassersteinSq`: the supremum over all `k : ℕ` is attained at an
active cell `F k₀ < 1`. -/
theorem exists_isGreatest_cellWassersteinSq {F z : ℕ → ℝ} (hF : IsDiscretePValueSeq F)
    {μtilde : Measure ℝ} (hsumm : Summable fun k : ℕ ↦ if F k < 1 then
      cellWassersteinSq ((discretePValueMeasure F).map (stepFromSeq F z)) μtilde z k else 0) :
    ∃ k₀ : ℕ, F k₀ < 1 ∧ IsGreatest
      (range (cellWassersteinSq ((discretePValueMeasure F).map (stepFromSeq F z)) μtilde z))
      (cellWassersteinSq ((discretePValueMeasure F).map (stepFromSeq F z)) μtilde z k₀) := by
  let μ_Z := (discretePValueMeasure F).map (stepFromSeq F z)
  let g := cellWassersteinSq μ_Z μtilde z; let f : ℕ → ℝ := fun k ↦ if F k < 1 then g k else 0
  have hge (k₀ : ℕ) (hmax : ∀ k, f k ≤ f k₀) (hk₀ : F k₀ < 1) : IsGreatest (range g) (g k₀) := by
    refine ⟨mem_range_self k₀, ?_⟩; rintro _ ⟨k, rfl⟩
    by_cases hk : F k < 1; · simpa [f, hk, hk₀] using hmax k
    by_cases hex : ∃ j, F j < 1 ∧ z j = z k
    · rcases hex with ⟨j, hFj, hzj⟩; simpa [f, g, cellWassersteinSq_def, hzj, hFj, hk₀] using hmax j
    push Not at hex; have hsing : μ_Z {z k} = 0 := by
      rw [measure_map_stepFromSeq_pred hF (measurableSet_singleton _) (fun _ ↦ False)
        fun j hFj ↦ ⟨fun h ↦ hex j hFj (mem_singleton_iff.mp h), False.elim⟩]; simp
    have heq : μ_Z.real (Iio (z k)) = μ_Z.real (Iic (z k)) := by
      rw [Measure.real, Measure.real,
        show Iic (z k) = Iio (z k) ∪ {z k} from by ext; simp [le_iff_lt_or_eq],
        measure_union (Set.disjoint_singleton_right.mpr (lt_irrefl _)) (measurableSet_singleton _),
        hsing, add_zero]
    exact (show g k = 0 by simp [g, cellWassersteinSq_def, ← heq]).trans_le
      (cellWassersteinSq_nonneg _ _ _ k₀)
  by_cases hpos : ∃ k₁, 0 < f k₁
  · rcases hpos with ⟨k₁, hk₁⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.1 hsumm.tendsto_atTop_zero).2 (f k₁) hk₁)
    let s := Finset.range (max N (k₁ + 1)); have hm : k₁ ∈ s := Finset.mem_range.mpr (by omega)
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image s f ⟨k₁, hm⟩
    have hFk₀ : F k₀ < 1 := by
      by_contra hnot; have := hk₁.trans_le (hk₀ k₁ hm); simp [f, hnot] at this
    refine ⟨k₀, hFk₀, hge k₀ (fun k ↦ ?_) hFk₀⟩; by_cases hk : k ∈ s; · exact hk₀ k hk
    exact (hN k ((le_max_left N (k₁ + 1)).trans (not_lt.mp (Finset.mem_range.not.mp hk)))).le.trans
      (hk₀ k₁ hm)
  · push Not at hpos; have hf0 (k : ℕ) : f k = 0 := le_antisymm (hpos k)
      (by dsimp [f]; split_ifs; exacts [cellWassersteinSq_nonneg _ _ _ k, le_rfl])
    exact ⟨0, by simp [hF.zero], hge 0 (fun k ↦ by rw [hf0 k, hf0 0]) (by simp [hF.zero])⟩
/-- Quantile-domain interval `(\tilde{G}^{-1}(a), \tilde{G}^{-1}(b)]` avoiding Mathlib's
totalization `quantile 0 = 0` and `quantile 1 = 0` at `0` and `1` (`main.tex:382`). -/
noncomputable def quantileInterval (μtilde : Measure ℝ) (a b : ℝ) : Set ℝ :=
  if b ≤ a then ∅ else if a ≤ 0 then (if 1 ≤ b then Set.univ else Iic (μtilde.quantile b))
  else if 1 ≤ b then Ioi (μtilde.quantile a) else Ioc (μtilde.quantile a) (μtilde.quantile b)
theorem quantileInterval_def (μtilde : Measure ℝ) (a b : ℝ) : quantileInterval μtilde a b =
    if b ≤ a then ∅ else if a ≤ 0 then (if 1 ≤ b then Set.univ else Iic (μtilde.quantile b))
    else if 1 ≤ b then Ioi (μtilde.quantile a)
    else Ioc (μtilde.quantile a) (μtilde.quantile b) := by rfl
@[simp] theorem quantileInterval_of_le (μtilde : Measure ℝ) {a b : ℝ} (hba : b ≤ a) :
    quantileInterval μtilde a b = ∅ := by
  rw [quantileInterval_def, ite_eq_left_iff.mpr fun h ↦ absurd hba h]
theorem quantileInterval_of_mem_Ioo (μtilde : Measure ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < 1) : quantileInterval μtilde a b = Ioc (μtilde.quantile a) (μtilde.quantile b) := by
  rcases eq_or_lt_of_le hab with rfl | hlt; · rw [quantileInterval_of_le μtilde le_rfl, Ioc_self]
  · rw [quantileInterval_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.not_ge),
      ite_eq_right_iff.mpr (fun h ↦ absurd h ha.not_ge),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hb.not_ge)]
private lemma preimage_quantileInterval_ae_eq {μtilde : Measure ℝ} [IsProbabilityMeasure μtilde]
    [NullSingletonClass μtilde] {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    μtilde.quantile ⁻¹' quantileInterval μtilde a b ∩ Ioo (0 : ℝ) 1 =ᵐ[volume] Ioo a b := by
  have hs := μtilde.strictMonoOn_quantile_of_noAtoms; refine Filter.eventuallyEqSet_iff.mpr
    ((ae_iff.mpr (by simp : volume {w : ℝ | ¬w ≠ b} = 0)).mono fun w (hne : w ≠ b) ↦ ?_)
  simp only [mem_inter_iff, mem_preimage, quantileInterval_def]; split_ifs with hba ha0 hb1 hb1
  · exact ⟨fun h ↦ absurd h.1 id, fun h ↦ absurd (hba.trans h.1.le) h.2.not_ge⟩
  · simp [le_antisymm ha0 ha.1, le_antisymm hb.2 hb1]
  · have hb' : b ∈ Ioo 0 1 := ⟨ha.1.trans_lt (lt_of_not_ge hba), lt_of_not_ge hb1⟩
    rw [le_antisymm ha0 ha.1]
    exact ⟨fun ⟨hle, hw⟩ ↦ ⟨hw.1, ((hs.le_iff_le hw hb').mp hle).lt_of_ne hne⟩,
      fun hw ↦ ⟨(hs.le_iff_le ⟨hw.1, hw.2.trans hb'.2⟩ hb').mpr hw.2.le, hw.1, hw.2.trans hb'.2⟩⟩
  · have ha' : a ∈ Ioo 0 1 := ⟨lt_of_not_ge ha0, (lt_of_not_ge hba).trans_le hb.2⟩
    rw [le_antisymm hb.2 hb1]; exact ⟨fun ⟨hlt, hw⟩ ↦ ⟨(hs.lt_iff_lt ha' hw).mp hlt, hw.2⟩,
      fun hw ↦ ⟨(hs.lt_iff_lt ha' ⟨ha'.1.trans hw.1, hw.2⟩).mpr hw.1, ha'.1.trans hw.1, hw.2⟩⟩
  · have ha' : a ∈ Ioo 0 1 := ⟨lt_of_not_ge ha0, (lt_of_not_ge hba).trans_le hb.2⟩
    have hb' : b ∈ Ioo 0 1 := ⟨ha.1.trans_lt (lt_of_not_ge hba), lt_of_not_ge hb1⟩
    exact ⟨fun ⟨⟨hlt, hle⟩, hw⟩ ↦ ⟨(hs.lt_iff_lt ha' hw).mp hlt,
        ((hs.le_iff_le hw hb').mp hle).lt_of_ne hne⟩,
      fun hw ↦ let hw' : w ∈ Ioo 0 1 := ⟨ha'.1.trans hw.1, hw.2.trans hb'.2⟩
        ⟨⟨(hs.lt_iff_lt ha' hw').mpr hw.1, (hs.le_iff_le hw' hb').mpr hw.2.le⟩, hw'⟩⟩
private lemma scaled_inv_mul_sqrt_sSup_le {μ μ_Z μtilde : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_cont : Continuous (cdf μ)) (hμ2 : MemLp id 2 μ)
    {g : ℕ → ℝ} (hsup : sSup (range g) ≤ wasserstein2Dist μ_Z μtilde ^ 2) :
    (√(variance id μ))⁻¹ * √(sSup (range g)) ≤ wasserstein2Dist μ_Z μtilde / √(variance id μ) := by
  have hsd := Real.sqrt_pos.mpr (variance_id_pos_of_continuous_cdf hμ_cont hμ2)
  rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hsup).trans_eq
    (Real.sqrt_sq (wasserstein2Dist_nonneg _ _))) (inv_nonneg.mpr hsd.le)
section Density
variable {μtilde : Measure ℝ} [IsProbabilityMeasure μtilde] {gtilde : ℝ → ℝ}
  (hgtilde_meas : Measurable gtilde) (hgtilde_nn : ∀ y, 0 ≤ gtilde y)
  (hmu_tilde : μtilde = volume.withDensity (fun y ↦ ENNReal.ofReal (gtilde y)))
include hgtilde_meas hgtilde_nn hmu_tilde
/-- Density change-of-variables formula on `(a, b) ⊆ [0, 1]` avoiding Mathlib quantile
totalizations at `0` and `1` (`main.tex:382, 918`). -/
theorem setIntegral_Ioo_quantile_sub_sq_eq_quantileInterval {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (c : ℝ) : ∫ w in Ioo a b, (c - μtilde.quantile w) ^ 2 =
      ∫ y in quantileInterval μtilde a b, (c - y) ^ 2 * gtilde y := by
  have : NullSingletonClass μtilde := ⟨fun x ↦
    (hmu_tilde ▸ withDensity_absolutelyContinuous volume _) (measure_singleton x)⟩
  let S := quantileInterval μtilde a b
  have hS : MeasurableSet S := by dsimp only [S]; rw [quantileInterval_def]; split_ifs <;> simp
  calc ∫ w in Ioo a b, (c - μtilde.quantile w) ^ 2
      = ∫ w in Ioo (0 : ℝ) 1 ∩ μtilde.quantile ⁻¹' S, (c - μtilde.quantile w) ^ 2 := by
        rw [inter_comm]; exact setIntegral_congr_set (preimage_quantileInterval_ae_eq ha hb).symm
    _ = ∫ y, S.indicator (fun y ↦ (c - y) ^ 2) y ∂μtilde := by
        rw [← setIntegral_indicator (hS.preimage μtilde.measurable_quantile)]
        conv_rhs => rw [← μtilde.map_quantile_volume_Ioo]
        exact (integral_map μtilde.measurable_quantile.aemeasurable
          ((by fun_prop : Measurable fun y ↦ (c - y) ^ 2).indicator hS).aestronglyMeasurable).symm
    _ = ∫ y in S, (c - y) ^ 2 * gtilde y := by
        rw [hmu_tilde, integral_withDensity_ofReal hgtilde_meas.aemeasurable
          (Filter.Eventually.of_forall hgtilde_nn), ← integral_indicator hS]
        exact integral_congr_ae
          (Filter.Eventually.of_forall fun y ↦ by by_cases hy : y ∈ S <;> simp [hy, mul_comm])
theorem setIntegral_Ioo_quantile_sub_sq_eq_intervalIntegral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < 1) (c : ℝ) : ∫ w in Ioo a b, (c - μtilde.quantile w) ^ 2 =
      ∫ y in μtilde.quantile a..μtilde.quantile b, (c - y) ^ 2 * gtilde y := by
  have h1 := setIntegral_Ioo_quantile_sub_sq_eq_quantileInterval hgtilde_meas hgtilde_nn hmu_tilde
    ⟨ha.le, hab.trans hb.le⟩ ⟨(ha.trans_le hab).le, hb.le⟩ c
  rwa [quantileInterval_of_mem_Ioo μtilde ha hab hb, ← intervalIntegral.integral_of_le
    (μtilde.monotoneOn_quantile ⟨ha, hab.trans_lt hb⟩ ⟨ha.trans_le hab, hb⟩ hab)] at h1
private lemma cellWassersteinSq_eq_density {μ_Z : Measure ℝ} [IsProbabilityMeasure μ_Z]
    (z : ℕ → ℝ) (k : ℕ) :
    ∫ y in quantileInterval μtilde (μ_Z.real (Iio (z k))) (μ_Z.real (Iic (z k))),
        (z k - y) ^ 2 * gtilde y = cellWassersteinSq μ_Z μtilde z k :=
  (setIntegral_Ioo_quantile_sub_sq_eq_quantileInterval hgtilde_meas hgtilde_nn hmu_tilde
    ⟨measureReal_nonneg, measureReal_le_one⟩ ⟨measureReal_nonneg, measureReal_le_one⟩ (z k)).symm
/-- Scaled `2`-Wasserstein lower bound Eq. (8) (`\label{eq:lowerbound}`, `main.tex:380-383`). -/
theorem scaled_wasserstein2Dist_ge_sqrt_sSup_density {μ μ_Z : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ_Z] (hμ_cont : Continuous (cdf μ))
    (hμ2 : MemLp id 2 μ) (hZ2 : MemLp id 2 μ_Z) (htilde2 : MemLp id 2 μtilde) (z : ℕ → ℝ) :
    (√(variance id μ))⁻¹ * √(sSup (range fun k : ℕ ↦
        ∫ y in quantileInterval μtilde (μ_Z.real (Iio (z k))) (μ_Z.real (Iic (z k))),
          (z k - y) ^ 2 * gtilde y)) ≤ wasserstein2Dist μ_Z μtilde / √(variance id μ) :=
  scaled_inv_mul_sqrt_sSup_le hμ_cont hμ2 (csSup_le (range_nonempty _) (by
    rintro _ ⟨k, rfl⟩; exact (cellWassersteinSq_eq_density hgtilde_meas hgtilde_nn hmu_tilde
      (μ_Z := μ_Z) z k).trans_le (cellWassersteinSq_le_wasserstein2Dist_sq hZ2 htilde2 z k)))
private lemma scaled_stepFromSeq_ge_sqrt_sSup_density {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_cont : Continuous (cdf μ)) (hμ2 : MemLp id 2 μ) (htilde2 : MemLp id 2 μtilde)
    {F z : ℕ → ℝ} (hF : IsDiscretePValueSeq F)
    (hz2 : MemLp (stepFromSeq F z) 2 (discretePValueMeasure F)) {a b : ℕ → ℝ} (hab : ∀ k, F k < 1 →
      ((discretePValueMeasure F).map (stepFromSeq F z)).real (Iio (z k)) = a k ∧
        ((discretePValueMeasure F).map (stepFromSeq F z)).real (Iic (z k)) = b k) :
    (√(variance id μ))⁻¹ * √(sSup (range fun k : ℕ ↦ if F k < 1 then
        ∫ y in quantileInterval μtilde (a k) (b k), (z k - y) ^ 2 * gtilde y else 0)) ≤
      wasserstein2Dist ((discretePValueMeasure F).map (stepFromSeq F z)) μtilde /
        √(variance id μ) := by
  let μ_Z := (discretePValueMeasure F).map (stepFromSeq F z); have hm := measurable_stepFromSeq F z
  have := isProb_disc_map hF hm
  have hZ2 : MemLp id 2 μ_Z :=
    (memLp_map_measure_iff aestronglyMeasurable_id hm.aemeasurable).mpr hz2
  refine scaled_inv_mul_sqrt_sSup_le hμ_cont hμ2 (csSup_le (range_nonempty _) ?_)
  rintro _ ⟨k, rfl⟩; dsimp only; split_ifs with hFk
  · rw [← (hab k hFk).1, ← (hab k hFk).2,
      cellWassersteinSq_eq_density hgtilde_meas hgtilde_nn hmu_tilde]
    exact cellWassersteinSq_le_wasserstein2Dist_sq hZ2 htilde2 z k
  · exact sq_nonneg _
/-- Eq. (8) specialized to `optLowerMap μ F` and `optUpperMap μ F` (`main.tex:382`). -/
theorem scaled_wasserstein2Dist_optLowerMap_ge_sqrt_sSup_density {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ_cont : Continuous (cdf μ)) (hμ2 : MemLp id 2 μ)
    (htilde2 : MemLp id 2 μtilde) {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) :
    (√(variance id μ))⁻¹ * √(sSup (range fun k : ℕ ↦ if F k < 1 then
        ∫ y in quantileInterval μtilde (F k) (F (k + 1)),
          (optLowerCell μ F k - y) ^ 2 * gtilde y else 0)) ≤
      wasserstein2Dist ((discretePValueMeasure F).map (optLowerMap μ F)) μtilde /
        √(variance id μ) :=
  optLowerMap_def μ F ▸ scaled_stepFromSeq_ge_sqrt_sSup_density hgtilde_meas hgtilde_nn hmu_tilde
    hμ_cont hμ2 htilde2 hF (optLowerMap_def μ F ▸ memLp_optLowerMap_two hF hμ2) fun k hk ↦ by
      simpa only [optLowerMap_def] using measureReal_map_optLowerMap_atoms hμ_cont hμ2 hF hk
theorem scaled_wasserstein2Dist_optUpperMap_ge_sqrt_sSup_density {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ_cont : Continuous (cdf μ)) (hμ2 : MemLp id 2 μ)
    (htilde2 : MemLp id 2 μtilde) {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) :
    (√(variance id μ))⁻¹ * √(sSup (range fun k : ℕ ↦ if F k < 1 then
        ∫ y in quantileInterval μtilde (1 - F (k + 1)) (1 - F k),
          (optUpperCell μ F k - y) ^ 2 * gtilde y else 0)) ≤
      wasserstein2Dist ((discretePValueMeasure F).map (optUpperMap μ F)) μtilde /
        √(variance id μ) :=
  optUpperMap_def μ F ▸ scaled_stepFromSeq_ge_sqrt_sSup_density hgtilde_meas hgtilde_nn hmu_tilde
    hμ_cont hμ2 htilde2 hF (optUpperMap_def μ F ▸ memLp_optUpperMap_two hF hμ2) fun k hk ↦ by
      simpa only [optUpperMap_def] using measureReal_map_optUpperMap_atoms hμ_cont hμ2 hF hk
end Density

/-! ### 3. Lemma 4: upper bounds via variance difference -/
private lemma sqrt_sub_sqrt_le_sqrt_sub {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    √v - √u ≤ √(v - u) := by
  have hu2 : u ≤ √(v * u) := (Real.sqrt_sq hu).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
  have hsq : (√v - √u) ^ 2 ≤ (√(v - u)) ^ 2 := by
    rw [sub_sq, Real.sq_sqrt (hu.trans huv), Real.sq_sqrt hu, Real.sq_sqrt (sub_nonneg.mpr huv),
      mul_assoc (2 : ℝ) (√v) (√u), ← Real.sqrt_mul (hu.trans huv)]; linarith
  nlinarith [sub_nonneg.mpr (Real.sqrt_le_sqrt huv), Real.sqrt_nonneg (v - u)]
/-- Exact `2`-Wasserstein distance between `μ` and its moment-matched location-scale compression
`μ.map (fun y ↦ (1 - s) * m + s * y)` (`main.tex:937-955`). -/
theorem wasserstein2Dist_map_location_scale {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ2 : MemLp id 2 μ) (hvar : 0 < variance id μ) {ν : ℝ} (hν0 : 0 ≤ ν)
    (hνv : ν ≤ variance id μ) :
    let m := ∫ y, y ∂μ; let s := √(ν / variance id μ); let t := m - s * m
    wasserstein2Dist (μ.map (fun y ↦ t + s * y)) μ = √(variance id μ) - √ν := by
  intro m s t; let g : ℝ → ℝ := fun y ↦ t + s * y
  have := isProb_map (μ := μ) (f := g) (by fun_prop)
  have hq : (μ.map g).quantile =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun w ↦ t + s * μ.quantile w :=
    (ae_restrict_mem measurableSet_Ioo).mono fun w hw ↦ Measure.quantile_map_of_monotone
      (fun _ _ hxy ↦ add_le_add_right (mul_le_mul_of_nonneg_left hxy (Real.sqrt_nonneg _)) t)
      (by fun_prop) hw.1 hw.2
  have hvar_int : (∫ w in Ioo (0 : ℝ) 1, (μ.quantile w - m) ^ 2) = variance id μ := by
    have hmp := μ.measurePreserving_quantile
    rw [← integral_map hmp.aemeasurable ((by fun_prop : Measurable fun y : ℝ ↦
      (y - m) ^ 2).aestronglyMeasurable), hmp.map_eq]
    exact (variance_eq_integral measurable_id.aemeasurable).symm
  have hcongr : ∫ w in Ioo (0 : ℝ) 1, ((μ.map g).quantile w - μ.quantile w) ^ 2 =
      ∫ w in Ioo (0 : ℝ) 1, (1 - s) ^ 2 * (μ.quantile w - m) ^ 2 :=
    integral_congr_ae (hq.mono fun w hw ↦ by dsimp only; rw [hw]; dsimp [t]; ring)
  have hsq : wasserstein2Dist (μ.map g) μ ^ 2 = (√(variance id μ) - √ν) ^ 2 := by
    rw [wasserstein2Dist_sq_eq_setIntegral_quantile_sub (memLp_id_map_affine t s hμ2) hμ2, hcongr,
      integral_const_mul, hvar_int, show (1 - s) ^ 2 * variance id μ =
        ((1 - s) * √(variance id μ)) ^ 2 by rw [mul_pow, Real.sq_sqrt hvar.le], sub_mul, one_mul,
      show s * √(variance id μ) = √ν by
        rw [show s = √(ν / variance id μ) from rfl, ← Real.sqrt_mul (div_nonneg hν0 hvar.le),
          div_mul_cancel₀ _ hvar.ne']]
  nlinarith [wasserstein2Dist_nonneg (μ.map g) μ, sub_nonneg.mpr (Real.sqrt_le_sqrt hνv)]
private lemma wasserstein2Dist_step_map_location_scale_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ2 : MemLp id 2 μ) (hvar : 0 < variance id μ) {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F)
    {Z : ℝ → ℝ} (hZm : Measurable Z) (hZ2 : MemLp id 2 ((discretePValueMeasure F).map Z))
    (hvd : variance id μ = variance Z (discretePValueMeasure F) +
      wasserstein2Dist ((discretePValueMeasure F).map Z) μ ^ 2) :
    let m := ∫ y, y ∂μ; let ν := variance Z (discretePValueMeasure F)
    let s := √(ν / variance id μ); let t := m - s * m
    wasserstein2Dist ((discretePValueMeasure F).map Z) (μ.map (fun y ↦ t + s * y)) ≤
      2 * √(variance id μ - ν) := by
  intro m ν s t; have hν0 : 0 ≤ ν := variance_nonneg _ _; have hνv : ν ≤ variance id μ := by
    linarith [sq_nonneg (wasserstein2Dist ((discretePValueMeasure F).map Z) μ)]
  have hwZ : wasserstein2Dist ((discretePValueMeasure F).map Z) μ = √(variance id μ - ν) := by
    rw [← show wasserstein2Dist ((discretePValueMeasure F).map Z) μ ^ 2 = variance id μ - ν by
      linarith, Real.sqrt_sq (wasserstein2Dist_nonneg _ _)]
  have := isProb_disc_map hF hZm; have := isProb_map (μ := μ) (f := fun y ↦ t + s * y) (by fun_prop)
  have htri := wasserstein2Dist_triangle hZ2 hμ2 (memLp_id_map_affine t s hμ2)
  have hls := wasserstein2Dist_map_location_scale hμ2 hvar hν0 hνv
  dsimp only at hls; rw [wasserstein2Dist_comm μ (μ.map (fun y ↦ t + s * y))] at htri
  linarith [sqrt_sub_sqrt_le_sqrt_sub hν0 hνv]
/-- General `C = 2` upper bound for `optLowerMap` and `optUpperMap` against their moment-matched
location-scale surrogates (`main.tex:937-955`). -/
theorem wasserstein2Dist_optLowerMap_map_location_scale_le {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ2 : MemLp id 2 μ) (hvar : 0 < variance id μ) {F : ℕ → ℝ}
    (hF : IsDiscretePValueSeq F) :
    let m := ∫ y, y ∂μ; let ν := variance (optLowerMap μ F) (discretePValueMeasure F)
    let s := √(ν / variance id μ); let t := m - s * m
    wasserstein2Dist ((discretePValueMeasure F).map (optLowerMap μ F))
        (μ.map (fun y ↦ t + s * y)) ≤ 2 * √(variance id μ - ν) :=
  wasserstein2Dist_step_map_location_scale_le hμ2 hvar hF (measurable_optLowerMap μ F)
    (memLp_id_map_optLowerMap_two hF hμ2)
    (variance_eq_variance_optLowerMap_add_wasserstein2Dist_sq hF hμ2)
theorem wasserstein2Dist_optUpperMap_map_location_scale_le {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ2 : MemLp id 2 μ) (hvar : 0 < variance id μ) {F : ℕ → ℝ}
    (hF : IsDiscretePValueSeq F) :
    let m := ∫ y, y ∂μ; let ν := variance (optUpperMap μ F) (discretePValueMeasure F)
    let s := √(ν / variance id μ); let t := m - s * m
    wasserstein2Dist ((discretePValueMeasure F).map (optUpperMap μ F))
        (μ.map (fun y ↦ t + s * y)) ≤ 2 * √(variance id μ - ν) :=
  wasserstein2Dist_step_map_location_scale_le hμ2 hvar hF (measurable_optUpperMap μ F)
    (memLp_id_map_optUpperMap_two hF hμ2)
    (variance_eq_variance_optUpperMap_add_wasserstein2Dist_sq hF hμ2)
private lemma memLp_id_logistic_std : MemLp id 2 (logisticMeasure 0 1) :=
  (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    (integrable_pow_logisticMeasure 0 1 2)
private lemma memLp_id_uniform_std : MemLp id 2 (uniformMeasure 0 1) :=
  (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    (integrable_uniformMeasure (continuous_id.pow 2).integrableOn_Ioc)
private lemma memLp_id_chiSqTwo : MemLp id 2 (chiSquaredMeasure 2) := by
  simpa [chiSquaredMeasure_eq_gammaMeasure zero_lt_two] using
    memLp_id_gammaMeasure (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2)
private lemma georgeLogisticSurrogate_eq_map {ν : ℝ} (hν : 0 ≤ ν) :
    (logisticMeasure 0 1).map (fun y ↦ √(ν / (Real.pi ^ 2 / 3)) * y) =
      georgeLogisticSurrogate ν := by
  rw [georgeLogisticSurrogate_def]; by_cases hp : 0 < ν
  · have hs : 0 < √(ν / (Real.pi ^ 2 / 3)) := Real.sqrt_pos.mpr (by positivity)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h, show (fun y ↦ √(ν / (Real.pi ^ 2 / 3)) * y) =
        fun y ↦ 0 + √(ν / (Real.pi ^ 2 / 3)) * y from funext fun _ ↦ (zero_add _).symm,
      map_affine_logisticMeasure 0 1 hs.ne', mul_zero, add_zero, mul_one, abs_of_pos hs]
    congr 1; rw [show ν / (Real.pi ^ 2 / 3) = (3 * ν) / Real.pi ^ 2 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq Real.pi_pos.le]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp, le_antisymm (not_lt.mp hp) hν]; simp
private lemma edgingtonUniformSurrogate_eq_map {ν : ℝ} (hν : 0 ≤ ν) :
    (uniformMeasure 0 1).map (fun y ↦
        (1 / 2 : ℝ) - √(ν / (1 / 12)) * (1 / 2) + √(ν / (1 / 12)) * y) =
      edgingtonUniformSurrogate ν := by
  rw [edgingtonUniformSurrogate_def]; by_cases hp : 0 < ν
  · have hs : √(ν / (1 / 12)) = 2 * √(3 * ν) := by
      rw [show ν / (1 / 12 : ℝ) = 2 ^ 2 * (3 * ν) by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h, show (fun y : ℝ ↦ (1 / 2 : ℝ) -
        √(ν / (1 / 12)) * (1 / 2) + √(ν / (1 / 12)) * y) = fun y ↦ (1 / 2 - √(3 * ν)) +
        ((1 / 2 + √(3 * ν)) - (1 / 2 - √(3 * ν))) * y from funext fun _ ↦ by rw [hs]; ring,
      map_uniformMeasure_affine (by linarith [Real.sqrt_pos.mpr (by positivity : 0 < 3 * ν)])]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp, le_antisymm (not_lt.mp hp) hν]; simp
private lemma gaussianReal_map_affine_eq {m v ν : ℝ} (hv : 0 < v) (hν0 : 0 ≤ ν) :
    (gaussianReal m (Real.toNNReal v)).map (fun y ↦ (m - √(ν / v) * m) + √(ν / v) * y) =
      gaussianReal m (Real.toNNReal ν) := by
  rw [show (fun y : ℝ ↦ (m - √(ν / v) * m) + √(ν / v) * y) =
      ((m - √(ν / v) * m) + ·) ∘ (√(ν / v) * ·) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add]; congr 1; · ring
  ext; rw [NNReal.coe_mul, NNReal.coe_mk, Real.sq_sqrt (div_nonneg hν0 hv.le),
    Real.coe_toNNReal _ hv.le, Real.coe_toNNReal _ hν0, div_mul_cancel₀ _ hv.ne']
/-- Lemma 4 (`\label{lem:vardifference}`, Stouffer, George Logistic, and Edgington Uniform
location-scale surrogates, `main.tex:397, 950`): explicit `C = 2` upper bounds. -/
theorem wasserstein2Dist_stoufferZMap_centeredNormalSurrogate_le {F : ℕ → ℝ}
    (hF : IsDiscretePValueSeq F) : wasserstein2Dist ((discretePValueMeasure F).map (stoufferZMap F))
        (centeredNormalSurrogate (stoufferNu F)) ≤ 2 * √(1 - stoufferNu F) := by
  have hv : variance id (gaussianReal 0 1) = 1 := by rw [variance_id_gaussianReal, NNReal.coe_one]
  have hb := wasserstein2Dist_optLowerMap_map_location_scale_le (memLp_id_gaussianReal 2)
    (hv ▸ zero_lt_one) hF; dsimp only at hb
  rw [integral_id_gaussianReal, hv, optLowerMap_gaussian_eq_stoufferZMap hF,
    variance_stoufferZMap hF] at hb
  rwa [show (1 : ℝ≥0) = Real.toNNReal 1 by ext; simp, gaussianReal_map_affine_eq zero_lt_one
    (stoufferNu_nonneg hF), ← centeredNormalSurrogate_def] at hb
theorem wasserstein2Dist_georgeZMap_georgeLogisticSurrogate_le {F : ℕ → ℝ}
    (hF : IsDiscretePValueSeq F) : wasserstein2Dist ((discretePValueMeasure F).map (georgeZMap F))
        (georgeLogisticSurrogate (georgeNu F)) ≤ 2 * √(Real.pi ^ 2 / 3 - georgeNu F) := by
  have hv : variance id (logisticMeasure 0 1) = Real.pi ^ 2 / 3 := by
    rw [variance_id_logisticMeasure zero_lt_one 0]; ring
  have hb := wasserstein2Dist_optLowerMap_map_location_scale_le memLp_id_logistic_std
    (hv ▸ by positivity) hF; dsimp only at hb
  rw [integral_id_logisticMeasure zero_lt_one 0, hv, optLowerMap_logistic_eq_georgeZMap hF,
    variance_georgeZMap hF] at hb
  simpa only [zero_sub, mul_zero, sub_zero, zero_add,
    georgeLogisticSurrogate_eq_map (georgeNu_nonneg hF)] using hb
theorem wasserstein2Dist_edgingtonZMap_edgingtonUniformSurrogate_le {F : ℕ → ℝ}
    (hF : IsDiscretePValueSeq F) :
    wasserstein2Dist ((discretePValueMeasure F).map (edgingtonZMap F))
        (edgingtonUniformSurrogate (edgingtonNu F)) ≤ 2 * √(1 / 12 - edgingtonNu F) := by
  have hm : ∫ y, y ∂uniformMeasure 0 1 = 1 / 2 := by
    rw [integral_id_uniformMeasure zero_lt_one]; ring
  have hv : variance id (uniformMeasure 0 1) = 1 / 12 := by
    rw [variance_id_uniformMeasure zero_lt_one]; ring
  have hb := wasserstein2Dist_optLowerMap_map_location_scale_le memLp_id_uniform_std
    (hv ▸ by norm_num) hF; dsimp only at hb
  rw [hm, hv, optLowerMap_uniform_eq_edgingtonZMap hF, variance_edgingtonZMap hF] at hb
  rwa [edgingtonUniformSurrogate_eq_map (edgingtonNu_nonneg hF)] at hb
private lemma wasserstein2Dist_le_of_coupling {Ω : Type*} [MeasurableSpace Ω] {γ : Measure Ω}
    {f g : Ω → ℝ} {μ ν : Measure ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : Measurable f)
    (hg : Measurable g) (hπ : TauCeti.IsCoupling (γ.map fun w ↦ (f w, g w)) μ ν)
    (hint : Integrable (fun w ↦ (f w - g w) ^ 2) γ) (hval : ∫ w, (f w - g w) ^ 2 ∂γ = c) :
    wasserstein2Dist μ ν ≤ √c := by
  have hle := TauCeti.wassersteinEDist_rpow_le_lintegral (p := 2) (by fun_prop) (by norm_num)
    (by simp) hπ; simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hle
  rw [lintegral_map (by fun_prop) (hf.prodMk hg)] at hle
  have hl : (∫⁻ w, edist (f w, g w).1 (f w, g w).2 ^ 2 ∂γ) = ENNReal.ofReal c := by
    rw [← hval, ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]; exact lintegral_congr fun w ↦ by
      dsimp only; rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hsq : wasserstein2Dist μ ν ^ 2 ≤ c := by
    rw [wasserstein2Dist_def, ← ENNReal.toReal_pow]
    simpa [ENNReal.toReal_ofReal hc] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle.trans_eq hl)
  nlinarith [wasserstein2Dist_nonneg μ ν, Real.sqrt_nonneg c, Real.sq_sqrt hc]
/-- Coupling upper bound for the moment-matched Gamma surrogate `χ²_2 → Gamma(4/ν, ν/2)` on
`ν ∈ [0, 4]` (`main.tex:956-957`), avoiding any external citation. -/
theorem wasserstein2Dist_chiSquared_two_chiSqGammaSurrogate_le {ν : ℝ} (hν0 : 0 ≤ ν)
    (hν4 : ν ≤ 4) : wasserstein2Dist (chiSquaredMeasure 2) (chiSqGammaSurrogate ν) ≤ √(4 - ν) := by
  rcases eq_or_lt_of_le hν0 with rfl | hν_pos
  · rw [chiSqGammaSurrogate_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _)), sub_zero]
    have hv : (∫ x, (x - 2) ^ 2 ∂chiSquaredMeasure 2) = 4 := by
      have hv1 := variance_eq_integral (μ := chiSquaredMeasure 2) measurable_id.aemeasurable
      simp only [id_eq, integral_id_chiSquaredMeasure (k := 2) (by norm_num)] at hv1
      rw [← hv1, variance_id_chiSquaredMeasure (k := 2) (by norm_num)]; norm_num
    exact wasserstein2Dist_le_of_coupling (by norm_num) measurable_id measurable_const
      (TauCeti.isCoupling_map_prodMk_of_aemeasurable aemeasurable_id aemeasurable_const
        Measure.map_id (by simp : (chiSquaredMeasure 2).map (fun _ : ℝ ↦ (2 : ℝ)) = .dirac 2))
      ((memLp_id_chiSqTwo.sub (memLp_const 2)).integrable_sq) hv
  rcases eq_or_lt_of_le hν4 with rfl | hν_lt
  · rw [show chiSqGammaSurrogate 4 = chiSquaredMeasure 2 from by
        rw [chiSqGammaSurrogate_of_pos (by norm_num), chiSquaredMeasure_eq_gammaMeasure zero_lt_two]
        norm_num, wasserstein2Dist_self, sub_self, Real.sqrt_zero]
  let a : ℝ := 4 / ν; have ha1 : 1 < a := (one_lt_div hν_pos).mpr hν_lt
  have ha_sub : 0 < a - 1 := sub_pos.mpr ha1
  let μ₁ := gammaMeasure 1 (1 / 2); let μ₂ := gammaMeasure (a - 1) (1 / 2)
  have := isProbabilityMeasure_gammaMeasure (a := 1) (r := 1 / 2) one_pos (by norm_num)
  have := isProbabilityMeasure_gammaMeasure (a := a - 1) (r := 1 / 2) ha_sub (by norm_num)
  let P := μ₁.prod μ₂
  have hPf : P.map Prod.fst = chiSquaredMeasure 2 := by
    simp only [P, Measure.map_fst_prod, measure_univ, one_smul, μ₁,
      chiSquaredMeasure_eq_gammaMeasure zero_lt_two]; norm_num
  have hPg : P.map (fun p : ℝ × ℝ ↦ a⁻¹ * (p.1 + p.2)) = chiSqGammaSurrogate ν := by
    have hconv : P.map (fun p : ℝ × ℝ ↦ p.1 + p.2) = gammaMeasure a (1 / 2) := by
      change μ₁ ∗ μ₂ = gammaMeasure a (1 / 2)
      rw [gammaMeasure_conv_gammaMeasure one_pos ha_sub (by norm_num), add_sub_cancel]
    rw [show (fun p : ℝ × ℝ ↦ a⁻¹ * (p.1 + p.2)) = (a⁻¹ * ·) ∘ (fun p : ℝ × ℝ ↦ p.1 + p.2) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), hconv,
      gammaMeasure_map_const_mul (inv_pos.mpr (zero_lt_one.trans ha1)),
      chiSqGammaSurrogate_of_pos hν_pos]; congr 1; dsimp [a]; field_simp [hν_pos.ne']; ring
  have h1 := memLp_id_gammaMeasure (a := 1) (r := 1 / 2) one_pos (by norm_num)
  have h2 := memLp_id_gammaMeasure (a := a - 1) (r := 1 / 2) ha_sub (by norm_num)
  have hf2 : MemLp Prod.fst 2 P := h1.comp_measurePreserving measurePreserving_fst
  have hsnd2 : MemLp Prod.snd 2 P := h2.comp_measurePreserving measurePreserving_snd
  refine wasserstein2Dist_le_of_coupling (sub_nonneg.mpr hν4) (by fun_prop) (by fun_prop)
    (TauCeti.isCoupling_map_prodMk_of_aemeasurable (by fun_prop) (by fun_prop) hPf hPg)
    (hf2.sub ((hf2.add hsnd2).const_mul a⁻¹)).integrable_sq ?_
  let c₁ : ℝ := (a - 1) / a; let c₂ : ℝ := -a⁻¹
  have hf_int : Integrable (fun p : ℝ × ℝ ↦ c₁ ^ 2 * p.1 ^ 2) P :=
    hf2.integrable_sq.const_mul (c₁ ^ 2)
  have hg_int : Integrable (fun p : ℝ × ℝ ↦ c₂ ^ 2 * p.2 ^ 2) P :=
    hsnd2.integrable_sq.const_mul (c₂ ^ 2)
  have hm_int : Integrable (fun p : ℝ × ℝ ↦ 2 * c₁ * c₂ * (p.1 * p.2)) P :=
    ((h1.integrable one_le_two).mul_prod (h2.integrable one_le_two)).const_mul (2 * c₁ * c₂)
  have hp1 : (∫ p : ℝ × ℝ, p.1 ^ 2 ∂P) = ∫ x : ℝ, x ^ 2 ∂μ₁ := by
    simpa using integral_prod_mul (μ := μ₁) (ν := μ₂) (fun x : ℝ ↦ x ^ 2) (fun _ : ℝ ↦ (1 : ℝ))
  have hp2 : (∫ p : ℝ × ℝ, p.2 ^ 2 ∂P) = ∫ y : ℝ, y ^ 2 ∂μ₂ := by
    simpa using integral_prod_mul (μ := μ₁) (ν := μ₂) (fun _ : ℝ ↦ (1 : ℝ)) (fun y : ℝ ↦ y ^ 2)
  have hp12 : (∫ p : ℝ × ℝ, p.1 * p.2 ∂P) = (∫ x : ℝ, x ∂μ₁) * ∫ y : ℝ, y ∂μ₂ :=
    integral_prod_mul (μ := μ₁) (ν := μ₂) (fun x : ℝ ↦ x) (fun y : ℝ ↦ y)
  have h12 : (∫ p : ℝ × ℝ, c₁ ^ 2 * p.1 ^ 2 + c₂ ^ 2 * p.2 ^ 2 ∂P) =
      (∫ p : ℝ × ℝ, c₁ ^ 2 * p.1 ^ 2 ∂P) + ∫ p : ℝ × ℝ, c₂ ^ 2 * p.2 ^ 2 ∂P :=
    integral_add hf_int hg_int
  have h123 : (∫ p : ℝ × ℝ, (c₁ ^ 2 * p.1 ^ 2 + c₂ ^ 2 * p.2 ^ 2) +
        2 * c₁ * c₂ * (p.1 * p.2) ∂P) =
      (∫ p : ℝ × ℝ, c₁ ^ 2 * p.1 ^ 2 + c₂ ^ 2 * p.2 ^ 2 ∂P) +
        ∫ p : ℝ × ℝ, 2 * c₁ * c₂ * (p.1 * p.2) ∂P := integral_add (hf_int.add hg_int) hm_int
  calc ∫ p : ℝ × ℝ, (p.1 - a⁻¹ * (p.1 + p.2)) ^ 2 ∂P
      = ∫ p : ℝ × ℝ, (c₁ ^ 2 * p.1 ^ 2 + c₂ ^ 2 * p.2 ^ 2) + 2 * c₁ * c₂ * (p.1 * p.2) ∂P :=
        integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
          dsimp [c₁, c₂]; field_simp [(zero_lt_one.trans ha1).ne']; ring)
    _ = c₁ ^ 2 * (∫ x : ℝ, x ^ 2 ∂μ₁) + c₂ ^ 2 * (∫ y : ℝ, y ^ 2 ∂μ₂) +
          2 * c₁ * c₂ * ((∫ x : ℝ, x ∂μ₁) * ∫ y : ℝ, y ∂μ₂) := by
        rw [h123, h12, integral_const_mul, integral_const_mul, integral_const_mul, hp1, hp2, hp12]
    _ = 4 - ν := by
        rw [integral_sq_gammaMeasure one_pos (by norm_num), integral_sq_gammaMeasure ha_sub
            (by norm_num), integral_id_gammaMeasure one_pos (by norm_num),
          integral_id_gammaMeasure ha_sub (by norm_num)]
        dsimp [c₁, c₂, a]; field_simp [hν_pos.ne']; ring
private lemma wasserstein2Dist_chiSqGamma_step_le {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F)
    {Z : ℝ → ℝ} (hZm : Measurable Z) {ν : ℝ} (hν0 : 0 ≤ ν) (hν4 : ν < 4)
    (hZ2 : MemLp id 2 ((discretePValueMeasure F).map Z)) (hvd : variance id (chiSquaredMeasure 2) =
      ν + wasserstein2Dist ((discretePValueMeasure F).map Z) (chiSquaredMeasure 2) ^ 2) :
    wasserstein2Dist ((discretePValueMeasure F).map Z) (chiSqGammaSurrogate ν) ≤ 2 * √(4 - ν) := by
  have hvar : variance id (chiSquaredMeasure 2) = 4 := by
    rw [variance_id_chiSquaredMeasure (k := 2) (by norm_num)]; norm_num
  have hwZ : wasserstein2Dist ((discretePValueMeasure F).map Z) (chiSquaredMeasure 2) = √(4 - ν) :=
    by rw [← show wasserstein2Dist ((discretePValueMeasure F).map Z) (chiSquaredMeasure 2) ^ 2 =
      4 - ν by linarith, Real.sqrt_sq (wasserstein2Dist_nonneg _ _)]
  have := isProb_disc_map hF hZm; have := isProbabilityMeasure_chiSqGammaSurrogate ν
  linarith [wasserstein2Dist_triangle hZ2 memLp_id_chiSqTwo (memLp_id_chiSqGammaSurrogate ν),
    wasserstein2Dist_chiSquared_two_chiSqGammaSurrogate_le hν0 hν4.le]
/-- Lemma 4 (`\label{lem:vardifference}`, Fisher and Pearson Gamma surrogates, `main.tex:397,
956-957`): explicit `C = 2` upper bounds. -/
theorem wasserstein2Dist_fisherZMap_chiSqGammaSurrogate_le {F : ℕ → ℝ}
    (hF : IsDiscretePValueSeq F) : wasserstein2Dist ((discretePValueMeasure F).map (fisherZMap F))
        (chiSqGammaSurrogate (fisherNu F)) ≤ 2 * √(4 - fisherNu F) :=
  wasserstein2Dist_chiSqGamma_step_le hF
    (optUpperMap_chiSquared_two_eq_fisherZMap hF ▸ measurable_optUpperMap _ _)
    (fisherNu_nonneg hF) (fisherNu_lt_four hF) (optUpperMap_chiSquared_two_eq_fisherZMap hF ▸
      memLp_id_map_optUpperMap_two hF memLp_id_chiSqTwo)
    (by simpa only [optUpperMap_chiSquared_two_eq_fisherZMap hF, variance_fisherZMap hF] using
      variance_eq_variance_optUpperMap_add_wasserstein2Dist_sq hF memLp_id_chiSqTwo)
theorem wasserstein2Dist_pearsonZMap_chiSqGammaSurrogate_le {F : ℕ → ℝ}
    (hF : IsDiscretePValueSeq F) : wasserstein2Dist ((discretePValueMeasure F).map (pearsonZMap F))
        (chiSqGammaSurrogate (pearsonNu F)) ≤ 2 * √(4 - pearsonNu F) :=
  wasserstein2Dist_chiSqGamma_step_le hF
    (optLowerMap_chiSquared_two_eq_pearsonZMap hF ▸ measurable_optLowerMap _ _)
    (pearsonNu_nonneg hF) (pearsonNu_lt_four hF) (optLowerMap_chiSquared_two_eq_pearsonZMap hF ▸
      memLp_id_map_optLowerMap_two hF memLp_id_chiSqTwo)
    (by simpa only [optLowerMap_chiSquared_two_eq_pearsonZMap hF, variance_pearsonZMap hF] using
      variance_eq_variance_optLowerMap_add_wasserstein2Dist_sq hF memLp_id_chiSqTwo)
private lemma wasserstein2Dist_gaussian_repaired_step {μ μtilde μG Z_meas : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure Z_meas] (hμ2 : MemLp id 2 μ)
    (hZ2 : MemLp id 2 Z_meas) {m v ν : ℝ} (hv : 0 < v) (hν0 : 0 ≤ ν) (hνv : ν ≤ v)
    (h1 : wasserstein2Dist Z_meas μtilde ≤ 2 * √(v - ν))
    (ht : μ.map (fun y ↦ (m - √(ν / v) * m) + √(ν / v) * y) = μtilde)
    (hG : gaussianReal m (Real.toNNReal ν) = μG) : wasserstein2Dist Z_meas μG ≤
      2 * √(v - ν) + wasserstein2Dist μ (gaussianReal m (Real.toNNReal v)) := by
  let s := √(ν / v); let t := m - s * m
  have hGm : (gaussianReal m (Real.toNNReal v)).map (fun y ↦ t + s * y) = μG :=
    (gaussianReal_map_affine_eq hv hν0).trans hG
  have : IsProbabilityMeasure μtilde := ht ▸ isProb_map (μ := μ) (by fun_prop)
  have : IsProbabilityMeasure μG := hGm ▸ isProb_map (μ := gaussianReal m _) (by fun_prop)
  have hsc := wasserstein2Dist_map_affine t s hμ2
    (memLp_id_gaussianReal 2 : MemLp id 2 (gaussianReal m (Real.toNNReal v)))
  rw [ht, hGm, abs_of_nonneg (Real.sqrt_nonneg _)] at hsc
  linarith [wasserstein2Dist_triangle hZ2 (ht ▸ memLp_id_map_affine t s hμ2)
      (hGm ▸ memLp_id_map_affine t s (memLp_id_gaussianReal 2)),
    mul_le_of_le_one_left (wasserstein2Dist_nonneg μ (gaussianReal m (Real.toNNReal v)))
      (Real.sqrt_le_one.mpr ((div_le_one hv).mpr hνv))]
/-- Sharp repaired upper bounds for George's and Edgington's Gaussian surrogates
(`README.md#formalization-notes`
positive repairs): `W_2(Z, N(m, ν)) ≤ 2 √(Var(Y) - ν) + W_2(Y, N(m, Var(Y)))`. -/
theorem wasserstein2Dist_georgeZMap_centeredNormalSurrogate_le {F : ℕ → ℝ}
    (hF : IsDiscretePValueSeq F) : wasserstein2Dist ((discretePValueMeasure F).map (georgeZMap F))
        (centeredNormalSurrogate (georgeNu F)) ≤ 2 * √(Real.pi ^ 2 / 3 - georgeNu F) +
      wasserstein2Dist (logisticMeasure 0 1)
        (gaussianReal 0 (Real.toNNReal (Real.pi ^ 2 / 3))) := by
  have := isProb_disc_map hF (optLowerMap_logistic_eq_georgeZMap hF ▸ measurable_optLowerMap _ _)
  exact wasserstein2Dist_gaussian_repaired_step memLp_id_logistic_std
    (optLowerMap_logistic_eq_georgeZMap hF ▸ memLp_id_map_optLowerMap_two hF memLp_id_logistic_std)
    (by positivity) (georgeNu_nonneg hF) (georgeNu_lt_pi_sq_div_three hF).le
    (wasserstein2Dist_georgeZMap_georgeLogisticSurrogate_le hF)
    (by simpa using georgeLogisticSurrogate_eq_map (georgeNu_nonneg hF))
    (centeredNormalSurrogate_def _).symm
theorem wasserstein2Dist_edgingtonZMap_edgingtonNormalSurrogate_le {F : ℕ → ℝ}
    (hF : IsDiscretePValueSeq F) :
    wasserstein2Dist ((discretePValueMeasure F).map (edgingtonZMap F))
        (edgingtonNormalSurrogate (edgingtonNu F)) ≤ 2 * √(1 / 12 - edgingtonNu F) +
      wasserstein2Dist (uniformMeasure 0 1) (gaussianReal (1 / 2) (Real.toNNReal (1 / 12))) := by
  have := isProb_disc_map hF (optLowerMap_uniform_eq_edgingtonZMap hF ▸ measurable_optLowerMap _ _)
  exact wasserstein2Dist_gaussian_repaired_step memLp_id_uniform_std
    (optLowerMap_uniform_eq_edgingtonZMap hF ▸ memLp_id_map_optLowerMap_two hF memLp_id_uniform_std)
    (by norm_num) (edgingtonNu_nonneg hF) (edgingtonNu_lt_one_twelfth hF).le
    (wasserstein2Dist_edgingtonZMap_edgingtonUniformSurrogate_le hF)
    (by simpa only [sub_eq_add_neg, add_assoc] using
      edgingtonUniformSurrogate_eq_map (edgingtonNu_nonneg hF))
    (edgingtonNormalSurrogate_def _).symm
end Papers.arxiv_2508_02647
