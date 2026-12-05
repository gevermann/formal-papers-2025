module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Engels, Ivo Adan, Onno Boxma, Jacques
   Resing, "Polling on a circle with non-uniform batch arrivals", arXiv:2503.04448v1,
   https://arxiv.org/abs/2503.04448v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2503_04448.ModelTransforms

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.MeasureTheory.Integral.Bind
import Papers.arxiv_2503_04448.CircleTransforms

/-!
# Furthest Customer Location in an Arriving Batch

Canonical probability laws for the furthest customer location $X^B = \max_{1 \le j \le K} X_j$
in a batch (`maxLocationConditionalMeasure`, `maxLocationMeasure`, `batchMaxJointMeasure`), its
arc density $\pi(x)\tilde{K}'(\Pi(x))$ (`maxCustomerArcDensity`), and its exact mean-distance and
spatial-coupling integrals (`arXiv:2503.04448`, Section 3).

## Main declarations

* `Papers.«arxiv-2503.04448».PollingCircle.maxLocationConditionalMeasure`,
  `maxLocationMeasure`, `batchMaxJointMeasure`, `maxCustomerArcDensity`.
* `Papers.«arxiv-2503.04448».PollingCircle.maxLocationMeasure_eq_withDensity`,
  `cdf_maxLocationMeasure`, `integral_maxLocationMeasure`.
* `Papers.«arxiv-2503.04448».PollingCircle.integral_id_maxLocationMeasure_eq`,
  `integral_maxCustomerArcDensity_mul_arrivalCDF_eq`,
  `integral_batchMaxJointMeasure_mul_pow`.

## Source correspondence

* Section 3 (`main.tex`, lines 200–259): density
  $\pi(x)\tilde{K}'(\Pi(x))$ of $X^B$, mean travel distance
  $\alpha\mathbb{E}[X^B] = \alpha - \alpha\int_0^1 \tilde{K}(\Pi(x))\,\mathrm{d}x$, and coupling
  integral $\mathbb{P}(X_{i,j} \le X^B) = \mathbb{E}[K/(K+1)]$.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2503_04448

namespace PollingCircle

private lemma integral_Icc_eq_interval {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) :
    ∫ x in Set.Icc a b, g x = ∫ x in a..b, g x := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

private lemma measurable_arrivalCDF (pc : PollingCircle) : Measurable pc.arrivalCDF := by
  have heq : pc.arrivalCDF = fun x ↦ ProbabilityTheory.cdf pc.arrivalMeasure x :=
    funext fun x ↦ pc.arrivalCDF_def x
  rw [heq]; exact (ProbabilityTheory.cdf pc.arrivalMeasure).mono.measurable

/-- Conditional law of the furthest arrival location $X^B = \max_{1 \le j \le k} X_j$ given
batch size `k`. -/
def maxLocationConditionalMeasure (pc : PollingCircle) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 =>
      (Measure.pi fun _ : Fin (n + 1) ↦ pc.arrivalMeasure).map
        (fun x : Fin (n + 1) → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty x)

/-- Marginal probability law of the furthest arrival location $X^B$ in an arriving batch. -/
def maxLocationMeasure (pc : PollingCircle) : Measure ℝ :=
  pc.batchLaw.bind pc.maxLocationConditionalMeasure

/-- Joint probability law of $(K, X^B)$ for an arriving batch. -/
def batchMaxJointMeasure (pc : PollingCircle) : Measure (ℕ × ℝ) :=
  pc.batchLaw.bind fun k ↦ (pc.maxLocationConditionalMeasure k).map (k, ·)

/-- Arc density $\pi(x)\tilde{K}'(\Pi(x))$ of the furthest customer $X^B$ in a batch. -/
def maxCustomerArcDensity (pc : PollingCircle) (x : ℝ) : ℝ :=
  pc.pi x * pc.pgfKDeriv (pc.arrivalCDF x)

/-- Definitional formula for `PollingCircle.maxCustomerArcDensity`. -/
theorem maxCustomerArcDensity_def (pc : PollingCircle) (x : ℝ) :
    pc.maxCustomerArcDensity x = pc.pi x * pc.pgfKDeriv (pc.arrivalCDF x) := (rfl)

private lemma measurable_finsetSup (n : ℕ) :
    Measurable (fun x : Fin (n + 1) → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty x) :=
  (continuous_iff_continuousAt.mpr fun _ ↦
    ContinuousAt.finset_sup'_apply Finset.univ_nonempty fun i _ ↦
      (continuous_apply i).continuousAt).measurable

/-- `pc.maxLocationConditionalMeasure k` is a probability measure for every `k : ℕ`. -/
instance instIsProbabilityMeasureMaxLocationConditionalMeasure (pc : PollingCircle) (k : ℕ) :
    IsProbabilityMeasure (pc.maxLocationConditionalMeasure k) := by
  cases k with
  | zero => rw [maxLocationConditionalMeasure]; infer_instance
  | succ n =>
      rw [maxLocationConditionalMeasure]; infer_instance

/-- `pc.maxLocationMeasure` is a probability measure. -/
instance instIsProbabilityMeasureMaxLocationMeasure (pc : PollingCircle) :
    IsProbabilityMeasure pc.maxLocationMeasure :=
  MeasureTheory.isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
    (ae_of_all _ fun _ ↦ inferInstance)

/-- `pc.batchMaxJointMeasure` is a probability measure. -/
instance instIsProbabilityMeasureBatchMaxJointMeasure (pc : PollingCircle) :
    IsProbabilityMeasure pc.batchMaxJointMeasure :=
  MeasureTheory.isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
    (ae_of_all _ fun _ ↦ inferInstance)

/-- Exact Lebesgue density of `pc.maxLocationConditionalMeasure (n + 1)` on `[0, 1]`. -/
theorem maxLocationConditionalMeasure_succ_eq_withDensity (pc : PollingCircle) (n : ℕ) :
    pc.maxLocationConditionalMeasure (n + 1) =
      (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
        (fun x ↦ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * pc.pi x * pc.arrivalCDF x ^ n)) := by
  let μ := pc.arrivalMeasure
  let πμ := Measure.pi (fun _ : Fin (n + 1) ↦ μ)
  let supFn : (Fin (n + 1) → ℝ) → ℝ := fun w ↦ Finset.univ.sup' Finset.univ_nonempty w
  let A : Fin (n + 1) → Set (Fin (n + 1) → ℝ) := fun i ↦ {w | ∀ j : Fin (n + 1), j ≠ i → w j < w i}
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦ by
    have hAi : A i = ⋂ j : Fin (n + 1), ⋂ (_ : j ≠ i), {w : Fin (n + 1) → ℝ | w j < w i} := by
      ext w; simp [A]
    rw [hAi]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
  have hA_disj : Pairwise fun i j ↦ Disjoint (A i) (A j) :=
    fun i j hij ↦ Set.disjoint_left.mpr fun w hwi hwj ↦ lt_asymm (hwi j hij.symm) (hwj i hij)
  have htie : ∀ i j : Fin (n + 1), i ≠ j → πμ {w | w i = w j} = 0 := by
    intro i j hij
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) i
    obtain ⟨j₀, hj₀⟩ := Fin.exists_succAbove_eq hij.symm
    have hpre : {w : Fin (n + 1) → ℝ | w i = w j} =
        e ⁻¹' {p : ℝ × (Fin n → ℝ) | p.1 = p.2 j₀} := by
      ext w; simp [e, ← hj₀, Fin.removeNth_apply]
    have hm_eq : MeasurableSet {p : ℝ × (Fin n → ℝ) | p.1 = p.2 j₀} :=
      (isClosed_eq continuous_fst
        ((continuous_apply j₀ : Continuous (fun f : Fin n → ℝ ↦ f j₀)).comp
          continuous_snd)).measurableSet
    rw [hpre, hmp.measure_preimage hm_eq.nullMeasurableSet, Measure.prod_apply hm_eq]
    calc ∫⁻ x : ℝ, (Measure.pi fun _ : Fin n ↦ μ)
            (Prod.mk x ⁻¹' {p : ℝ × (Fin n → ℝ) | p.1 = p.2 j₀}) ∂μ
          = ∫⁻ _ : ℝ, (0 : ℝ≥0∞) ∂μ := by
            refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
            have hev : Prod.mk x ⁻¹' {p : ℝ × (Fin n → ℝ) | p.1 = p.2 j₀} =
                (Function.eval j₀) ⁻¹' ({x} : Set ℝ) := by ext w'; simp [eq_comm]
            dsimp only
            rw [hev, ← Measure.map_apply (measurable_pi_apply j₀) (measurableSet_singleton x),
              (measurePreserving_eval (fun _ : Fin n ↦ μ) j₀).map_eq]
            exact measure_singleton x
      _ = 0 := lintegral_zero
  have hcover : (⋃ i, A i)ᶜ =ᵐ[πμ] (∅ : Set (Fin (n + 1) → ℝ)) := by
    rw [ae_eq_empty]
    refine measure_mono_null
      (t := ⋃ i, ⋃ j, ⋃ (_ : i ≠ j), {w : Fin (n + 1) → ℝ | w i = w j}) (fun w hw ↦ ?_) ?_
    · rw [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hw
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty w
      have hw0 := hw i₀
      change ¬∀ j : Fin (n + 1), j ≠ i₀ → w j < w i₀ at hw0
      push Not at hw0
      obtain ⟨j, hji, hle⟩ := hw0
      have hmax : w j ≤ w i₀ := by rw [← hi₀]; exact Finset.le_sup' w (Finset.mem_univ j)
      have heq : w i₀ = w j := le_antisymm hle hmax
      exact Set.mem_iUnion.mpr ⟨i₀, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hji.symm, heq⟩⟩⟩
    · exact measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦
        measure_iUnion_null fun hij ↦ htie i j hij
  ext s hs
  rw [maxLocationConditionalMeasure, Measure.map_apply (measurable_finsetSup n) hs]
  have hsplit : πμ (supFn ⁻¹' s) = ∑ i : Fin (n + 1), πμ (supFn ⁻¹' s ∩ A i) := by
    have hdisj_i : Pairwise fun i j ↦ Disjoint (supFn ⁻¹' s ∩ A i) (supFn ⁻¹' s ∩ A j) :=
      fun i j hij ↦ (hA_disj hij).mono Set.inter_subset_right Set.inter_subset_right
    have hU : πμ (⋃ i : Fin (n + 1), supFn ⁻¹' s ∩ A i) =
        ∑ i : Fin (n + 1), πμ (supFn ⁻¹' s ∩ A i) := by
      rw [measure_iUnion hdisj_i fun i ↦ (measurable_finsetSup n hs).inter (hA_meas i),
        tsum_fintype]
    rw [← hU, ← Set.inter_iUnion]
    exact measure_congr (ae_eq_set.mpr ⟨by
      have hsub : (supFn ⁻¹' s) \ (supFn ⁻¹' s ∩ ⋃ i, A i) ⊆ (⋃ i, A i)ᶜ := fun w hw ↦
        fun hmem ↦ hw.2 ⟨hw.1, hmem⟩
      exact measure_mono_null hsub (ae_eq_empty.mp hcover),
      by simp [Set.sdiff_eq_empty.mpr Set.inter_subset_left]⟩)
  have heach : ∀ i : Fin (n + 1),
      πμ (supFn ⁻¹' s ∩ A i) = ∫⁻ x in s, ENNReal.ofReal (pc.arrivalCDF x ^ n) ∂μ := fun i ↦ by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) i
    have hpre : supFn ⁻¹' s ∩ A i =
        e ⁻¹' {p : ℝ × (Fin n → ℝ) | p.1 ∈ s ∧ ∀ j : Fin n, p.2 j < p.1} := by
      ext w
      constructor
      · rintro ⟨hs_w, hAi⟩
        have hsup : supFn w = w i := le_antisymm
          (Finset.sup'_le _ _ fun j _ ↦ by
            by_cases hj : j = i
            · rw [hj]
            · exact (hAi j hj).le)
          (Finset.le_sup' w (Finset.mem_univ i))
        exact ⟨by simpa [e, hsup] using hs_w, fun j ↦ hAi (i.succAbove j) (i.succAbove_ne j)⟩
      · rintro ⟨hs_i, hlt⟩
        have hAi : w ∈ A i := fun j hj ↦ by
          obtain ⟨j₀, rfl⟩ := Fin.exists_succAbove_eq hj
          exact hlt j₀
        have hsup : supFn w = w i := le_antisymm
          (Finset.sup'_le _ _ fun j _ ↦ by
            by_cases hj : j = i
            · rw [hj]
            · exact (hAi j hj).le)
          (Finset.le_sup' w (Finset.mem_univ i))
        have hs_w : w i ∈ s := by simpa [e] using hs_i
        exact ⟨by simpa [Set.mem_preimage, hsup] using hs_w, hAi⟩
    have hm_set : MeasurableSet {p : ℝ × (Fin n → ℝ) | p.1 ∈ s ∧ ∀ j : Fin n, p.2 j < p.1} := by
      have heq : {p : ℝ × (Fin n → ℝ) | p.1 ∈ s ∧ ∀ j : Fin n, p.2 j < p.1} =
          (Prod.fst ⁻¹' s) ∩ ⋂ j : Fin n, {p : ℝ × (Fin n → ℝ) | p.2 j < p.1} := by
        ext p; simp
      rw [heq]
      exact (hs.preimage measurable_fst).inter
        (MeasurableSet.iInter fun j ↦ measurableSet_lt ((measurable_pi_apply j).comp measurable_snd)
          measurable_fst)
    rw [hpre, hmp.measure_preimage hm_set.nullMeasurableSet, Measure.prod_apply hm_set,
      ← lintegral_indicator hs]
    refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ s
    · have hpre_x : Prod.mk x ⁻¹' {p : ℝ × (Fin n → ℝ) | p.1 ∈ s ∧ ∀ j : Fin n, p.2 j < p.1} =
          Set.univ.pi (fun _ : Fin n ↦ Set.Iio x) := by ext w'; simp [hx]
      dsimp only
      rw [Set.indicator_of_mem hx, hpre_x, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      have hlt_eq : μ (Set.Iio x) = ENNReal.ofReal (pc.arrivalCDF x) := by
        have hdiff : Set.Iic x \ {x} = Set.Iio x := by ext t; simp [lt_iff_le_and_ne]
        rw [← hdiff, measure_sdiff (Set.singleton_subset_iff.mpr (Set.mem_Iic.mpr le_rfl))
          (measurableSet_singleton x).nullMeasurableSet (measure_ne_top μ {x}),
          measure_singleton, tsub_zero, arrivalCDF_def, ProbabilityTheory.cdf_eq_real,
          measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rw [hlt_eq, ← ENNReal.ofReal_pow (pc.arrivalCDF_nonneg x)]
    · have hpre_x : Prod.mk x ⁻¹' {p : ℝ × (Fin n → ℝ) | p.1 ∈ s ∧ ∀ j : Fin n, p.2 j < p.1} =
          ∅ := by ext w'; simp [hx]
      dsimp only
      rw [Set.indicator_of_notMem hx, hpre_x, measure_empty]
  rw [hsplit]
  simp_rw [heach, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hm_cdf : Measurable (fun x : ℝ ↦ ENNReal.ofReal (pc.arrivalCDF x ^ n)) :=
    ENNReal.measurable_ofReal.comp (pc.measurable_arrivalCDF.pow_const n)
  have hm_pi : Measurable (fun x : ℝ ↦ ENNReal.ofReal (pc.pi x)) :=
    ENNReal.measurable_ofReal.comp pc.hpi_meas
  have hrw_l : ∫⁻ x in s, ENNReal.ofReal (pc.arrivalCDF x ^ n) ∂μ =
      ∫⁻ x in s, ENNReal.ofReal (pc.arrivalCDF x ^ n) * ENNReal.ofReal (pc.pi x)
        ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    dsimp only [μ]
    rw [arrivalMeasure_def, restrict_withDensity hs,
      lintegral_withDensity_eq_lintegral_mul _ hm_pi hm_cdf]
    exact lintegral_congr_ae (ae_of_all _ fun x ↦ by rw [Pi.mul_apply, mul_comm])
  have hm_prod : Measurable
      (fun x : ℝ ↦ ENNReal.ofReal (pc.arrivalCDF x ^ n) * ENNReal.ofReal (pc.pi x)) :=
    hm_cdf.mul hm_pi
  rw [hrw_l, withDensity_apply _ hs, ← lintegral_const_mul _ hm_prod]
  refine lintegral_congr_ae ?_
  rw [Measure.restrict_restrict hs]
  filter_upwards [ae_restrict_mem (hs.inter measurableSet_Icc)] with x hx
  have hpi0 : 0 ≤ pc.pi x := pc.hpi_nonneg x hx.2
  have hcdf0 : 0 ≤ pc.arrivalCDF x ^ n := pow_nonneg (pc.arrivalCDF_nonneg x) n
  have hn0 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [← ENNReal.ofReal_natCast (n + 1), ← ENNReal.ofReal_mul hcdf0,
    ← ENNReal.ofReal_mul hn0]
  congr 1; ring

/-- Exact Lebesgue density of `pc.maxLocationConditionalMeasure k` on `[0, 1]` for `k ≥ 1`. -/
theorem maxLocationConditionalMeasure_eq_withDensity (pc : PollingCircle) {k : ℕ} (hk : 1 ≤ k) :
    pc.maxLocationConditionalMeasure k =
      (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
        (fun x ↦ ENNReal.ofReal ((k : ℝ) * pc.pi x * pc.arrivalCDF x ^ (k - 1))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  simpa using pc.maxLocationConditionalMeasure_succ_eq_withDensity n

/-- Exact Lebesgue density $\pi(x)\tilde{K}'(\Pi(x))$ of `pc.maxLocationMeasure` on `[0, 1]`. -/
theorem maxLocationMeasure_eq_withDensity (pc : PollingCircle) :
    pc.maxLocationMeasure =
      (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
        (fun x ↦ ENNReal.ofReal (pc.maxCustomerArcDensity x)) := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let F : ℕ → ℝ → ℝ≥0∞ := fun k x ↦
    ENNReal.ofReal ((k : ℝ) * pc.pi x * pc.arrivalCDF x ^ (k - 1))
  have hmF : ∀ k : ℕ, Measurable (F k) := fun k ↦
    ENNReal.measurable_ofReal.comp ((measurable_const.mul pc.hpi_meas).mul
      (pc.measurable_arrivalCDF.pow_const (k - 1)))
  ext s hs
  rw [maxLocationMeasure, Measure.bind_apply hs Measurable.of_discrete.aemeasurable,
    withDensity_apply _ hs]
  have hcond_ae : (fun k : ℕ ↦ pc.maxLocationConditionalMeasure k s) =ᵐ[pc.batchLaw]
      fun k : ℕ ↦ ∫⁻ x in s, F k x ∂μ₀ := by
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun k hk ↦ ?_) pc.hbatch_pos
    rcases k with _ | n
    · rfl
    · exfalso; apply hk
      rw [pc.maxLocationConditionalMeasure_succ_eq_withDensity n, withDensity_apply _ hs]
      rfl
  rw [lintegral_congr_ae hcond_ae, lintegral_countable' _]
  have hterm : ∀ k : ℕ, (∫⁻ x in s, F k x ∂μ₀) * pc.batchLaw {k} =
      ∫⁻ x in s, F k x * pc.batchLaw {k} ∂μ₀ :=
    fun k ↦ (lintegral_mul_const _ (hmF k)).symm
  simp_rw [hterm]
  rw [← lintegral_tsum fun k ↦ ((hmF k).mul_const (pc.batchLaw {k})).aemeasurable]
  refine lintegral_congr_ae ?_
  dsimp only [μ₀]
  rw [Measure.restrict_restrict hs]
  filter_upwards [ae_restrict_mem (hs.inter measurableSet_Icc)] with x hx
  have hint_x : Integrable (fun k : ℕ ↦ (k : ℝ) * pc.pi x * pc.arrivalCDF x ^ (k - 1))
      pc.batchLaw := by
    refine (pc.integrable_natCast_batchLaw.const_mul (pc.pi x)).mono' (by fun_prop)
      (ae_of_all _ fun k ↦ ?_)
    have hpow : pc.arrivalCDF x ^ (k - 1) ≤ 1 :=
      pow_le_one₀ (pc.arrivalCDF_nonneg x) (pc.arrivalCDF_le_one x)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (pc.hpi_nonneg x hx.2))
      (pow_nonneg (pc.arrivalCDF_nonneg x) _))]
    calc (k : ℝ) * pc.pi x * pc.arrivalCDF x ^ (k - 1)
          ≤ (k : ℝ) * pc.pi x * 1 :=
            mul_le_mul_of_nonneg_left hpow
              (mul_nonneg (Nat.cast_nonneg k) (pc.hpi_nonneg x hx.2))
      _ = pc.pi x * (k : ℝ) := by ring
  have hnn_x : 0 ≤ᵐ[pc.batchLaw] fun k : ℕ ↦ (k : ℝ) * pc.pi x * pc.arrivalCDF x ^ (k - 1) :=
    ae_of_all _ fun k ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (pc.hpi_nonneg x hx.2))
      (pow_nonneg (pc.arrivalCDF_nonneg x) _)
  rw [← lintegral_countable' (fun k ↦ F k x),
    ← ofReal_integral_eq_lintegral_ofReal hint_x hnn_x, maxCustomerArcDensity_def, pgfKDeriv_def,
    ← integral_const_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
  ring

private lemma measurable_pgfKDeriv_arrivalCDF (pc : PollingCircle) :
    Measurable (fun x : ℝ ↦ pc.pgfKDeriv (pc.arrivalCDF x)) := by
  have hm : Measurable (Set.piecewise (Set.Icc (0 : ℝ) 1) pc.pgfKDeriv (fun _ ↦ 0)) :=
    pc.continuousOn_pgfKDeriv.measurable_piecewise continuous_zero.continuousOn measurableSet_Icc
  have heq : (fun x : ℝ ↦ pc.pgfKDeriv (pc.arrivalCDF x)) =
      fun x : ℝ ↦ Set.piecewise (Set.Icc (0 : ℝ) 1) pc.pgfKDeriv (fun _ ↦ 0)
        (pc.arrivalCDF x) := by
    ext x
    simp [Set.piecewise, pc.arrivalCDF_nonneg x, pc.arrivalCDF_le_one x]
  rw [heq]
  exact hm.comp pc.measurable_arrivalCDF

/-- Integrability / expectation formula against `pc.maxLocationMeasure`:
$\int g(x)\,\mathrm{d}\mu_{X^B}(x) = \int_0^1 \pi(x)\tilde{K}'(\Pi(x)) g(x)\,\mathrm{d}x$. -/
theorem integral_maxLocationMeasure (pc : PollingCircle) (g : ℝ → ℝ) :
    ∫ x, g x ∂pc.maxLocationMeasure = ∫ x in (0 : ℝ)..1, pc.maxCustomerArcDensity x * g x := by
  rw [maxLocationMeasure_eq_withDensity]
  have hm_dens : Measurable pc.maxCustomerArcDensity := by
    have : pc.maxCustomerArcDensity = fun x ↦ pc.pi x * pc.pgfKDeriv (pc.arrivalCDF x) :=
      funext fun x ↦ pc.maxCustomerArcDensity_def x
    rw [this]; exact pc.hpi_meas.mul pc.measurable_pgfKDeriv_arrivalCDF
  have hm : Measurable (fun x ↦ ENNReal.ofReal (pc.maxCustomerArcDensity x)) :=
    ENNReal.measurable_ofReal.comp hm_dens
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) g,
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
  have hnn : 0 ≤ pc.maxCustomerArcDensity x := by
    rw [maxCustomerArcDensity_def]
    exact mul_nonneg (pc.hpi_nonneg x hx) (pc.pgfKDeriv_nonneg (pc.arrivalCDF_nonneg x))
  rw [ENNReal.toReal_ofReal hnn, smul_eq_mul]

/-- Cumulative distribution function of `pc.maxLocationMeasure`:
$\mathbb{P}(X^B \le x) = \tilde{K}(\Pi(x))$. -/
theorem cdf_maxLocationMeasure (pc : PollingCircle) (x : ℝ) :
    pc.maxLocationMeasure.real (Set.Iic x) = pc.pgfK (pc.arrivalCDF x) := by
  have hcond : ∀ k : ℕ, 1 ≤ k →
      pc.maxLocationConditionalMeasure k (Set.Iic x) = ENNReal.ofReal (pc.arrivalCDF x ^ k) := by
    intro k hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
    rw [maxLocationConditionalMeasure, Measure.map_apply (measurable_finsetSup n) measurableSet_Iic]
    have hpre : (fun w : Fin (n + 1) → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty w) ⁻¹'
        Set.Iic x = Set.univ.pi (fun _ : Fin (n + 1) ↦ Set.Iic x) := by
      ext w
      simp only [Set.mem_preimage, Set.mem_Iic, Finset.sup'_le_iff, Finset.mem_univ, forall_const,
        Set.mem_pi, Set.mem_univ]
    rw [hpre, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hμ_le : pc.arrivalMeasure (Set.Iic x) = ENNReal.ofReal (pc.arrivalCDF x) := by
      rw [arrivalCDF_def, ProbabilityTheory.cdf_eq_real, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hμ_le, ENNReal.ofReal_pow (pc.arrivalCDF_nonneg x)]
  have hm_bind : pc.maxLocationMeasure (Set.Iic x) =
      ENNReal.ofReal (pc.pgfK (pc.arrivalCDF x)) := by
    rw [maxLocationMeasure,
      Measure.bind_apply measurableSet_Iic Measurable.of_discrete.aemeasurable]
    have hae : (fun k : ℕ ↦ pc.maxLocationConditionalMeasure k (Set.Iic x)) =ᵐ[pc.batchLaw]
        fun k : ℕ ↦ ENNReal.ofReal (pc.arrivalCDF x ^ k) := by
      rw [EventuallyEq, ae_iff]
      refine measure_mono_null (fun k hk ↦ ?_) pc.hbatch_pos
      rcases k with _ | n
      · rfl
      · exact False.elim (hk (hcond (n + 1) (Nat.succ_pos n)))
    rw [lintegral_congr_ae hae]
    have hint : Integrable (fun k : ℕ ↦ pc.arrivalCDF x ^ k) pc.batchLaw := by
      simpa using TauCeti.Probability.integrable_pow_of_abs_le_one (μ := pc.batchLaw)
        aemeasurable_id (abs_le.mpr ⟨by linarith [pc.arrivalCDF_nonneg x], pc.arrivalCDF_le_one x⟩)
    have hnn : 0 ≤ᵐ[pc.batchLaw] fun k : ℕ ↦ pc.arrivalCDF x ^ k :=
      ae_of_all _ fun k ↦ pow_nonneg (pc.arrivalCDF_nonneg x) k
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, pgfK_def, TauCeti.Probability.pgf_def]; rfl
  rw [measureReal_def, hm_bind, ENNReal.toReal_ofReal (pc.pgfK_nonneg (pc.arrivalCDF_nonneg x))]

/-- Tail-integral identity for the furthest customer in a batch (`main.tex`, lines 245–249):
$\int_0^1 x \pi(x)\tilde{K}'(\Pi(x))\,\mathrm{d}x = 1 - \int_0^1 \tilde{K}(\Pi(x))\,\mathrm{d}x$. -/
theorem integral_id_maxLocationMeasure_eq (pc : PollingCircle) :
    ∫ x in (0 : ℝ)..1, x * pc.maxCustomerArcDensity x =
      1 - ∫ x in (0 : ℝ)..1, pc.pgfK (pc.arrivalCDF x) := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have _ : IsFiniteMeasure μ₀ := ⟨by simp [μ₀, Real.volume_Icc]⟩
  have hμX_Icc : ∀ᵐ x ∂pc.maxLocationMeasure, x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff, maxLocationMeasure_eq_withDensity]
    change ((volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (pc.maxCustomerArcDensity x))) (Set.Icc (0 : ℝ) 1)ᶜ = 0
    rw [withDensity_apply _ measurableSet_Icc.compl,
      Measure.restrict_restrict measurableSet_Icc.compl, Set.compl_inter_self,
      Measure.restrict_empty, lintegral_zero_measure]
  have hid_tail : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      x = ∫ u, (if u < x then (1 : ℝ) else 0) ∂μ₀ := fun x hx ↦ by
    have hset : Set.Icc (0 : ℝ) 1 ∩ Set.Iio x = Set.Ico 0 x := by
      ext u; exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, h3.le.trans hx.2⟩, h3⟩⟩
    have hind : (fun u ↦ if u < x then (1 : ℝ) else 0) = (Set.Iio x).indicator (fun _ ↦ 1) := by
      ext u; by_cases hu : u < x <;> simp [hu]
    rw [hind, integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, Measure.restrict_apply measurableSet_Iio, Set.inter_comm, hset]
    simp [Real.volume_Ico, hx.1]
  have hm_lt : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    measurableSet_lt measurable_snd measurable_fst
  have hint_prod : Integrable (Function.uncurry fun x u : ℝ ↦ if u < x then (1 : ℝ) else 0)
      (pc.maxLocationMeasure.prod μ₀) := by
    refine ⟨((measurable_const.ite hm_lt measurable_const).aestronglyMeasurable),
      HasFiniteIntegral.of_bounded (C := 1) (ae_of_all _ fun p ↦ ?_)⟩
    dsimp only [Function.uncurry]; split_ifs <;> norm_num
  have hswap : (∫ x, (∫ u, (if u < x then (1 : ℝ) else 0) ∂μ₀) ∂pc.maxLocationMeasure) =
      ∫ u, (∫ x, (if u < x then (1 : ℝ) else 0) ∂pc.maxLocationMeasure) ∂μ₀ :=
    MeasureTheory.integral_integral_swap hint_prod
  have hLHS : ∫ x, (∫ u, (if u < x then (1 : ℝ) else 0) ∂μ₀) ∂pc.maxLocationMeasure =
      ∫ x in (0 : ℝ)..1, x * pc.maxCustomerArcDensity x := by
    rw [← integral_congr_ae (hμX_Icc.mono hid_tail), pc.integral_maxLocationMeasure]
    exact intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  have hRHS : ∫ u, (∫ x, (if u < x then (1 : ℝ) else 0) ∂pc.maxLocationMeasure) ∂μ₀ =
      1 - ∫ u in (0 : ℝ)..1, pc.pgfK (pc.arrivalCDF u) := by
    have hinner : ∀ u : ℝ, (∫ x, (if u < x then (1 : ℝ) else 0) ∂pc.maxLocationMeasure) =
        1 - pc.pgfK (pc.arrivalCDF u) := fun u ↦ by
      have hind : (fun x ↦ if u < x then (1 : ℝ) else 0) = (Set.Ioi u).indicator (fun _ ↦ 1) := by
        ext x; by_cases hx : u < x <;> simp [hx]
      rw [hind, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one,
        ← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ,
        pc.cdf_maxLocationMeasure u]
    simp_rw [hinner]
    rw [integral_Icc_eq_interval zero_le_one]
    have hcont_K : ContinuousOn pc.pgfK (Set.Icc (0 : ℝ) 1) := fun z hz ↦
      (pc.hasDerivWithinAt_pgfK hz).continuousWithinAt
    have hm_K : Measurable (fun u : ℝ ↦ pc.pgfK (pc.arrivalCDF u)) := by
      have hm := hcont_K.measurable_piecewise continuous_zero.continuousOn measurableSet_Icc
      have heq : (fun u : ℝ ↦ pc.pgfK (pc.arrivalCDF u)) =
          fun u ↦ Set.piecewise (Set.Icc (0 : ℝ) 1) pc.pgfK (fun _ ↦ 0) (pc.arrivalCDF u) := by
        ext u; simp [Set.piecewise, pc.arrivalCDF_nonneg u, pc.arrivalCDF_le_one u]
      rw [heq]; exact hm.comp pc.measurable_arrivalCDF
    have hint_K : IntervalIntegrable (fun u ↦ pc.pgfK (pc.arrivalCDF u)) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn,
        Measure.restrict_congr_set Ioc_ae_eq_Icc]
      refine ⟨hm_K.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1)
        (ae_of_all _ fun u ↦ ?_)⟩
      rw [Real.norm_of_nonneg (pc.pgfK_nonneg (pc.arrivalCDF_nonneg u))]
      exact pc.pgfK_le_one
        (abs_le.mpr ⟨by linarith [pc.arrivalCDF_nonneg u], pc.arrivalCDF_le_one u⟩)
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint_K,
      intervalIntegral.integral_const]
    simp
  rw [← hLHS, hswap, hRHS]

/-- Spatial coupling integral for the furthest customer in a batch (`main.tex`, lines 253–259):
$\int_0^1 \pi(x)\tilde{K}'(\Pi(x))\Pi(x)\,\mathrm{d}x = \mathbb{E}[K/(K+1)]$. -/
theorem integral_maxCustomerArcDensity_mul_arrivalCDF_eq (pc : PollingCircle) :
    ∫ x in (0 : ℝ)..1, pc.maxCustomerArcDensity x * pc.arrivalCDF x = pc.batchRatioMean := by
  have hF : ContinuousOn (fun w : ℝ ↦ w * pc.pgfKDeriv w) (Set.Icc (0 : ℝ) 1) :=
    continuous_id.continuousOn.mul pc.continuousOn_pgfKDeriv
  have hcov := integral_pi_mul_comp_circleIntegral_eq (u := 0) ⟨le_rfl, zero_le_one⟩
    pc.pi_intervalIntegrable pc.hpi_nonneg pc.hpi_int hF
  have hlhs : ∫ x in (0 : ℝ)..1, pc.maxCustomerArcDensity x * pc.arrivalCDF x =
      ∫ x in (0 : ℝ)..1, pc.pi x * (circleIntegral 0 x pc.pi *
        pc.pgfKDeriv (circleIntegral 0 x pc.pi)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have hx' : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    have hc : circleIntegral 0 x pc.pi = pc.arrivalCDF x := by
      rw [circleIntegral_of_le hx'.1, pc.arrivalCDF_eq_integral hx']
    rw [maxCustomerArcDensity_def, hc]; ring
  rw [hlhs, hcov, pc.integral_mul_pgfKDeriv_eq_batchRatioMean]

/-- Joint Fubini deconditioning identity over $(K, X^B)$ for `0 ≤ φ ≤ 1` and bounded measurable
`g` on `[0, 1]` (`main.tex`, lines 215, 229–233):
$\mathbb{E}[\varphi^K g(X^B)] =
\int_0^1 \pi(x)\varphi\tilde{K}'(\Pi(x)\varphi) g(x)\,\mathrm{d}x$. -/
theorem integral_batchMaxJointMeasure_mul_pow (pc : PollingCircle) {φ : ℝ} (hφ0 : 0 ≤ φ)
    (hφ1 : φ ≤ 1) {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ C : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ C) :
    ∫ p : ℕ × ℝ, φ ^ p.1 * g p.2 ∂pc.batchMaxJointMeasure =
      ∫ x in (0 : ℝ)..1, pc.pi x * φ * pc.pgfKDeriv (pc.arrivalCDF x * φ) * g x := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have _ : IsFiniteMeasure μ₀ := ⟨by simp [μ₀, Real.volume_Icc]⟩
  obtain ⟨C, hC⟩ := hg_bdd
  obtain ⟨M, _, hM⟩ := pc.abs_pi_bdd
  let C₀ := max 0 C
  have hC₀ : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ C₀ := fun x hx ↦
    (hC x hx).trans (le_max_right _ _)
  have hcond_Icc : ∀ k : ℕ, 1 ≤ k →
      ∀ᵐ x ∂pc.maxLocationConditionalMeasure k, x ∈ Set.Icc (0 : ℝ) 1 := fun k hk ↦ by
    rw [ae_iff, pc.maxLocationConditionalMeasure_eq_withDensity hk]
    change ((volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal ((k : ℝ) * pc.pi x * pc.arrivalCDF x ^ (k - 1))))
      (Set.Icc (0 : ℝ) 1)ᶜ = 0
    rw [withDensity_apply _ measurableSet_Icc.compl,
      Measure.restrict_restrict measurableSet_Icc.compl,
      Set.compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
  have hjoint_Icc : ∀ᵐ p : ℕ × ℝ ∂pc.batchMaxJointMeasure, p.2 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff, batchMaxJointMeasure, Measure.bind_apply _
      (Measurable.of_discrete.aemeasurable)]
    swap
    · exact (measurableSet_Icc.compl.preimage measurable_snd)
    have hzero : (fun k : ℕ ↦ ((pc.maxLocationConditionalMeasure k).map (k, ·))
        {a : ℕ × ℝ | a.2 ∉ Set.Icc (0 : ℝ) 1}) =ᵐ[pc.batchLaw] fun _ ↦ (0 : ℝ≥0∞) := by
      rw [EventuallyEq, ae_iff]
      refine measure_mono_null (fun k hk ↦ ?_) pc.hbatch_pos
      rcases k with _ | n
      · rfl
      · exfalso; apply hk
        change ((pc.maxLocationConditionalMeasure (n + 1)).map (Prod.mk (n + 1)))
          (Prod.snd ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ) = 0
        rw [Measure.map_apply measurable_prodMk_left
          (measurableSet_Icc.compl.preimage measurable_snd)]
        exact ae_iff.mp (hcond_Icc (n + 1) (Nat.succ_pos n))
    rw [lintegral_congr_ae hzero, lintegral_zero]
  have hint_joint : Integrable (fun p : ℕ × ℝ ↦ φ ^ p.1 * g p.2) pc.batchMaxJointMeasure := by
    refine ⟨((measurable_const.pow measurable_fst).mul
        (hg_meas.comp measurable_snd)).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := C₀) (hjoint_Icc.mono fun p hp ↦ ?_)⟩
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hφ0]
    simpa [one_mul] using mul_le_mul (pow_le_one₀ hφ0 hφ1) (hC₀ p.2 hp) (abs_nonneg _) zero_le_one
  have hbind : ∫ p : ℕ × ℝ, φ ^ p.1 * g p.2 ∂pc.batchMaxJointMeasure =
      ∫ k : ℕ, ∫ x : ℝ, φ ^ k * g x ∂pc.maxLocationConditionalMeasure k ∂pc.batchLaw := by
    rw [batchMaxJointMeasure, Measure.integral_bind Measurable.of_discrete.aemeasurable hint_joint]
    refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
    have hm_in : Integrable (fun x : ℝ ↦ φ ^ k * g x) (pc.maxLocationConditionalMeasure k) := by
      rcases k with _ | n
      · exact integrable_dirac eNorm_lt_top
      · refine ⟨(measurable_const.mul hg_meas).aestronglyMeasurable,
          HasFiniteIntegral.of_bounded (C := C₀)
            ((hcond_Icc (n + 1) (Nat.succ_pos n)).mono fun x hx ↦ ?_)⟩
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hφ0]
        simpa [one_mul] using mul_le_mul (pow_le_one₀ hφ0 hφ1) (hC₀ x hx) (abs_nonneg _) zero_le_one
    dsimp only
    rw [integral_map (f := fun p : ℕ × ℝ ↦ φ ^ p.1 * g p.2) measurable_prodMk_left.aemeasurable
      ((measurable_const.pow measurable_fst).mul
        (hg_meas.comp measurable_snd)).aestronglyMeasurable]
  have hinner_k :
      (fun k : ℕ ↦ ∫ x : ℝ, φ ^ k * g x ∂pc.maxLocationConditionalMeasure k) =ᵐ[pc.batchLaw]
      fun k : ℕ ↦ ∫ x in Set.Icc (0 : ℝ) 1,
        pc.pi x * φ * ((k : ℝ) * (pc.arrivalCDF x * φ) ^ (k - 1)) * g x := by
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun k hk ↦ ?_) pc.hbatch_pos
    rcases k with _ | n
    · rfl
    · exfalso; apply hk
      rw [pc.maxLocationConditionalMeasure_succ_eq_withDensity n]
      have hm_dens : Measurable (fun x : ℝ ↦
          ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * pc.pi x * pc.arrivalCDF x ^ n)) :=
        ENNReal.measurable_ofReal.comp ((measurable_const.mul pc.hpi_meas).mul
          (pc.measurable_arrivalCDF.pow_const n))
      rw [integral_withDensity_eq_integral_toReal_smul₀ hm_dens.aemeasurable
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
      have hnn : 0 ≤ ((n + 1 : ℕ) : ℝ) * pc.pi x * pc.arrivalCDF x ^ n :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pc.hpi_nonneg x hx))
          (pow_nonneg (pc.arrivalCDF_nonneg x) n)
      rw [ENNReal.toReal_ofReal hnn, smul_eq_mul]
      simp only [Nat.succ_sub_one, pow_succ, mul_pow]
      ring
  have hprod_int : Integrable
      (Function.uncurry fun (k : ℕ) (x : ℝ) ↦
        pc.pi x * φ * ((k : ℝ) * (pc.arrivalCDF x * φ) ^ (k - 1)) * g x)
      (pc.batchLaw.prod μ₀) := by
    refine ⟨?_, ?_⟩
    · refine ((pc.hpi_meas.comp measurable_snd |>.mul measurable_const |>.mul
        ((Measurable.of_discrete.comp measurable_fst).mul ?_)).mul
        (hg_meas.comp measurable_snd)).aestronglyMeasurable
      exact Measurable.pow
        ((pc.measurable_arrivalCDF.comp measurable_snd).mul measurable_const)
        ((Measurable.of_discrete (α := ℕ) (f := fun k ↦ k - 1)).comp measurable_fst)
    · have hbd_int : Integrable (fun p : ℕ × ℝ ↦ M * C₀ * (p.1 : ℝ)) (pc.batchLaw.prod μ₀) :=
        (pc.integrable_natCast_batchLaw.comp_fst (ν := μ₀)).const_mul (M * C₀)
      refine hbd_int.hasFiniteIntegral.mono ?_
      have hprod_eq : pc.batchLaw.prod μ₀ =
          (pc.batchLaw.prod volume).restrict (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) := by
        simpa [μ₀] using (Measure.prod_restrict (Set.univ : Set ℕ) (Set.Icc (0 : ℝ) 1)
          (μ := pc.batchLaw) (ν := volume))
      rw [hprod_eq]
      refine (ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)).mono fun p hp ↦ ?_
      have hx : p.2 ∈ Set.Icc (0 : ℝ) 1 := hp.2
      have hcdf_φ : 0 ≤ pc.arrivalCDF p.2 * φ := mul_nonneg (pc.arrivalCDF_nonneg p.2) hφ0
      have hcdf_φ1 : pc.arrivalCDF p.2 * φ ≤ 1 := by
        have h1 : pc.arrivalCDF p.2 ≤ 1 := pc.arrivalCDF_le_one p.2
        nlinarith [pc.arrivalCDF_nonneg p.2]
      dsimp only [Function.uncurry]
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (le_max_left 0 C)) (Nat.cast_nonneg p.1))]
      calc |pc.pi p.2 * φ * ((p.1 : ℝ) * (pc.arrivalCDF p.2 * φ) ^ (p.1 - 1)) * g p.2|
            = |pc.pi p.2| * φ * (p.1 : ℝ) * (pc.arrivalCDF p.2 * φ) ^ (p.1 - 1) * |g p.2| := by
              simp only [abs_mul, abs_of_nonneg hφ0,
                abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p.1),
                abs_of_nonneg (pow_nonneg hcdf_φ _)]
              ring
          _ ≤ M * 1 * (p.1 : ℝ) * 1 * C₀ := by
              refine mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (hM p.2 hx) hφ1 hφ0
                (by positivity)) le_rfl (Nat.cast_nonneg p.1) (by positivity))
                (pow_le_one₀ hcdf_φ hcdf_φ1) (pow_nonneg hcdf_φ _) (by positivity))
                (hC₀ p.2 hx) (abs_nonneg _) (by positivity)
          _ = M * C₀ * (p.1 : ℝ) := by ring
  rw [hbind, integral_congr_ae hinner_k, MeasureTheory.integral_integral_swap hprod_int,
    ← integral_Icc_eq_interval zero_le_one]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
  have hrw_k :
      ∫ k : ℕ, pc.pi x * φ * ((k : ℝ) * (pc.arrivalCDF x * φ) ^ (k - 1)) * g x ∂pc.batchLaw =
      pc.pi x * φ * g x * ∫ k : ℕ, (k : ℝ) * (pc.arrivalCDF x * φ) ^ (k - 1) ∂pc.batchLaw := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun k ↦ ?_); ring
  rw [hrw_k, ← pgfKDeriv_def]; ring

end PollingCircle

end Papers.arxiv_2503_04448
