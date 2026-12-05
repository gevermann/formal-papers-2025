module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Alonso-Gutiérrez, Javier Martín
   Goñi, Joscha Prochno, "Limit theorems for the distance between two random points in
   $l_p^n$-balls", arXiv:2512.24367, https://arxiv.org/abs/2512.24367v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import PaperLib.Probability.LargeDeviations.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Moments.Tilted
import Mathlib.Probability.Moments.Variance
import Papers.arxiv_2512_24367.GeneralizedGaussian
import TauCeti.Data.EReal.Operations

/-!
# Cramér's Theorem for Stretched Exponentials

Formalization of Lemma 2.4 (`LemGRR`, `20261026_distance.tex`,
lines 454–474, `arXiv:2512.24367v2`).

## Main declarations

- `Papers.arxiv_2512_24367.cramer_ldp_stretched_exp`: Lemma 2.4 (`LemGRR`).

## Source correspondence

- `20261026_distance.tex` (`arXiv:2512.24367v2`):
  - Section 2.4, Lemma `LemGRR` (lines 454–474): `cramer_ldp_stretched_exp`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2512_24367

section Helpers

private lemma ofReal_measureReal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (s : Set Ω) : ENNReal.ofReal (P.real s) = P s :=
  ENNReal.ofReal_toReal (measure_ne_top P s)

private lemma log_ofReal_of_pos {x : ℝ} (hx : 0 < x) :
    ENNReal.log (ENNReal.ofReal x) = (Real.log x : EReal) := by
  rw [ENNReal.log_ofReal, ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hx h).elim]

private lemma memLp_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} {p : ℝ≥0∞} (hf : ∀ i ∈ s, MemLp (f i) p P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma chernoff_iid_sum_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hY_meas : ∀ k, Measurable (Y k))
    (hY_indep : iIndepFun Y P) (hY_ident : ∀ k, IdentDistrib (Y k) (Y 0) P P)
    {t : ℝ} (ht : 0 ≤ t) (hint : Integrable (fun ω ↦ Real.exp (t * Y 0 ω)) P)
    (n : ℕ) (a : ℝ) :
    P.real {ω | a ≤ ∑ k ∈ Finset.range (n + 1), Y k ω} ≤
      Real.exp (-t * a) * (∫ ω, Real.exp (t * Y 0 ω) ∂P) ^ (n + 1) := by
  have hmeas : ∀ k, AEMeasurable (Y k) P := fun k ↦ (hY_meas k).aemeasurable
  have hint_k : ∀ k ∈ Finset.range (n + 1), Integrable (fun ω ↦ Real.exp (t * Y k ω)) P :=
    fun k _ ↦ ((hY_ident k).symm.comp (measurable_const_mul t).exp).integrable_iff.mp hint
  have hint_sum : Integrable (fun ω ↦ Real.exp (t * (∑ k ∈ Finset.range (n + 1), Y k) ω)) P := by
    rw [← mgf_pos_iff, hY_indep.mgf_sum₀ hmeas]
    exact Finset.prod_pos fun k hk ↦ mgf_pos (hint_k k hk)
  have hmgf : ∫ ω, Real.exp (t * (∑ k ∈ Finset.range (n + 1), Y k) ω) ∂P =
      (∫ ω, Real.exp (t * Y 0 ω) ∂P) ^ (n + 1) := by
    change mgf (∑ k ∈ Finset.range (n + 1), Y k) P t = _
    rw [hY_indep.mgf_sum₀ hmeas, Finset.prod_congr rfl fun k _ ↦
      mgf_congr_of_identDistrib (Y k) (Y 0) (hY_ident k) t, Finset.prod_const, Finset.card_range]
    rfl
  have hsub : {ω | a ≤ ∑ k ∈ Finset.range (n + 1), Y k ω} ⊆
      {ω | Real.exp (t * a) ≤ Real.exp (t * (∑ k ∈ Finset.range (n + 1), Y k) ω)} := by
    intro ω hω; rw [mem_ofPred_eq] at hω ⊢
    rw [Real.exp_le_exp, Finset.sum_apply]; exact mul_le_mul_of_nonneg_left hω ht
  have hmarkov : Real.exp (t * a) * P.real {ω | a ≤ ∑ k ∈ Finset.range (n + 1), Y k ω} ≤
      (∫ ω, Real.exp (t * Y 0 ω) ∂P) ^ (n + 1) :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
      ((mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun _ ↦ (Real.exp_pos _).le)
        hint_sum _).trans_eq hmgf)
  have hmul := mul_le_mul_of_nonneg_left hmarkov (Real.exp_pos (-t * a)).le
  rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul] at hmul
  rwa [neg_mul]

private def speedSeq (ρ : ℝ) (n : ℕ) : ℝ≥0 := ⟨((n + 1 : ℝ) ^ ρ)⁻¹, by positivity⟩

private lemma coe_speedSeq (ρ : ℝ) (n : ℕ) : (speedSeq ρ n : ℝ) = ((n + 1 : ℝ) ^ ρ)⁻¹ := rfl

private lemma tendsto_speedSeq_zero {ρ : ℝ} (hρ0 : 0 < ρ) : Tendsto (speedSeq ρ) atTop (𝓝 0) := by
  rw [← NNReal.tendsto_coe]
  exact tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hρ0).comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

end Helpers

section TailAndMoments

private lemma prob_tail_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → ℝ} {ρ κ : ℝ} (hκ : 0 < κ)
    (htail : Tendsto (fun t : ℝ ↦ t ^ (-ρ) * Real.log (P.real {ω | t ≤ X₀ ω}))
      atTop (nhds (-κ))) (t : ℝ) :
    0 < P.real {ω | t ≤ X₀ ω} := by
  have hlt : ∀ᶠ s in atTop, s ^ (-ρ) * Real.log (P.real {ω | s ≤ X₀ ω}) < 0 :=
    htail.eventually (Iio_mem_nhds (neg_neg_iff_pos.mpr hκ))
  obtain ⟨T, hT⟩ := ((eventually_ge_atTop (max t 1)).and hlt).exists
  have hT_pos : 0 < P.real {ω | T ≤ X₀ ω} := by
    by_contra hle
    have h0 : P.real {ω | T ≤ X₀ ω} = 0 := le_antisymm (not_lt.mp hle) measureReal_nonneg
    have hlt' := hT.2; rw [h0, Real.log_zero, mul_zero] at hlt'; exact lt_irrefl 0 hlt'
  exact hT_pos.trans_le (measureReal_mono fun _ hω ↦ (le_trans (le_max_left t 1) hT.1).trans hω)

private lemma rpow_mul_inv_rpow_log {t ρ : ℝ} (ht : 0 < t) (p : ℝ) :
    t ^ ρ * (t ^ (-ρ) * Real.log p) = Real.log p := by
  rw [← mul_assoc, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, one_mul]

private lemma eventually_prob_tail_le_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → ℝ} {ρ κ c : ℝ} (hκ : 0 < κ) (hc : c < κ)
    (htail : Tendsto (fun t : ℝ ↦ t ^ (-ρ) * Real.log (P.real {ω | t ≤ X₀ ω}))
      atTop (nhds (-κ))) :
    ∀ᶠ t in atTop, P.real {ω | t ≤ X₀ ω} ≤ Real.exp (-c * t ^ ρ) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), htail.eventually (Iio_mem_nhds (neg_lt_neg hc))]
    with t ht1 hlt_t
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  have hmul : Real.log (P.real {ω | t ≤ X₀ ω}) ≤ -c * t ^ ρ := by
    have h1 := mul_le_mul_of_nonneg_left hlt_t.le (Real.rpow_pos_of_pos ht_pos ρ).le
    rw [rpow_mul_inv_rpow_log ht_pos] at h1; linarith
  rw [← Real.exp_log (prob_tail_pos hκ htail t)]; exact Real.exp_le_exp.mpr hmul

private lemma eventually_exp_le_prob_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → ℝ} {ρ κ c : ℝ} (hκ : 0 < κ) (hc : κ < c)
    (htail : Tendsto (fun t : ℝ ↦ t ^ (-ρ) * Real.log (P.real {ω | t ≤ X₀ ω}))
      atTop (nhds (-κ))) :
    ∀ᶠ t in atTop, Real.exp (-c * t ^ ρ) ≤ P.real {ω | t ≤ X₀ ω} := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), htail.eventually (Ioi_mem_nhds (neg_lt_neg hc))]
    with t ht1 hgt_t
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  have hmul : -c * t ^ ρ ≤ Real.log (P.real {ω | t ≤ X₀ ω}) := by
    have h1 := mul_le_mul_of_nonneg_left hgt_t.le (Real.rpow_pos_of_pos ht_pos ρ).le
    rw [rpow_mul_inv_rpow_log ht_pos] at h1; linarith
  rw [← Real.exp_log (prob_tail_pos hκ htail t)]; exact Real.exp_le_exp.mpr hmul

private lemma integrable_of_stretched_exp_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → ℝ} {ρ κ : ℝ} (hρ0 : 0 < ρ) (hκ : 0 < κ)
    (hX_meas : Measurable X₀) (hX_nonneg : ∀ ω, 0 ≤ X₀ ω)
    (htail : Tendsto (fun t : ℝ ↦ t ^ (-ρ) * Real.log (P.real {ω | t ≤ X₀ ω}))
      atTop (nhds (-κ))) :
    Integrable X₀ P := by
  refine ⟨hX_meas.aestronglyMeasurable, ?_⟩
  have h1 : (fun ω ↦ ‖X₀ ω‖ₑ) = fun ω ↦ ENNReal.ofReal (X₀ ω) := by
    ext ω; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hX_nonneg ω)]
  rw [HasFiniteIntegral, h1, lintegral_eq_lintegral_meas_le P (ae_of_all P hX_nonneg)
    hX_meas.aemeasurable]
  obtain ⟨T, hT⟩ := eventually_atTop.mp (eventually_prob_tail_le_exp hκ (half_lt_self hκ) htail)
  let T₀ : ℝ := max T 1
  have hT₀_pos : 0 < T₀ := zero_lt_one.trans_le (le_max_right T 1)
  have hIoc : ∫⁻ t in Ioc (0 : ℝ) T₀, P {ω | t ≤ X₀ ω} < ∞ :=
    (lintegral_mono fun _ ↦ prob_le_one).trans_lt (by
      rw [setLIntegral_one, Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_lt_top)
  have hIoi : ∫⁻ t in Ioi T₀, P {ω | t ≤ X₀ ω} < ∞ := by
    refine ((setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_).trans
      (lintegral_mono_set (Set.Ioi_subset_Ioi hT₀_pos.le))).trans_lt
      (integrableOn_Ioi_exp_neg_mul_rpow hρ0 (half_pos hκ)).2
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _), ← ofReal_measureReal P]
    exact ENNReal.ofReal_le_ofReal (hT t ((le_max_left T 1).trans ht.le))
  exact ((lintegral_mono_set (fun t ht ↦ (le_or_gt t T₀).elim (fun h ↦ Or.inl ⟨ht,
    h⟩) Or.inr)).trans
    (lintegral_union_le (fun t ↦ P {ω | t ≤ X₀ ω}) (Ioc 0 T₀) (Ioi T₀))).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hIoc, hIoi⟩)

private lemma memLp_two_of_stretched_exp_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → ℝ} {ρ κ : ℝ} (hρ0 : 0 < ρ) (hκ : 0 < κ)
    (hX_meas : Measurable X₀) (hX_nonneg : ∀ ω, 0 ≤ X₀ ω)
    (htail : Tendsto (fun t : ℝ ↦ t ^ (-ρ) * Real.log (P.real {ω | t ≤ X₀ ω}))
      atTop (nhds (-κ))) :
    MemLp X₀ 2 P := by
  rw [memLp_two_iff_integrable_sq_norm hX_meas.aestronglyMeasurable]
  refine ⟨(hX_meas.norm.pow_const 2).aestronglyMeasurable, ?_⟩
  have hlayer := lintegral_comp_eq_lintegral_meas_le_mul P (g := fun s : ℝ ↦ 2 * s)
    (ae_of_all P hX_nonneg) hX_meas.aemeasurable
    (fun t _ ↦ (continuous_const.mul continuous_id).intervalIntegrable 0 t)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ mul_nonneg two_pos.le hs.le)
  have hfun_eq : (fun ω ↦ ‖‖X₀ ω‖ ^ 2‖ₑ) =
      fun ω ↦ ENNReal.ofReal (∫ t in (0 : ℝ)..X₀ ω, 2 * t) := by
    ext ω; rw [intervalIntegral.integral_const_mul, integral_id]
    have hsq : 2 * ((X₀ ω ^ 2 - 0 ^ 2) / 2) = (X₀ ω) ^ 2 := by ring
    rw [hsq, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
  rw [HasFiniteIntegral, hfun_eq, hlayer]
  obtain ⟨T, hT⟩ := eventually_atTop.mp (eventually_prob_tail_le_exp hκ (half_lt_self hκ) htail)
  let T₀ : ℝ := max T 1
  have hT₀_pos : 0 < T₀ := zero_lt_one.trans_le (le_max_right T 1)
  have hIoc : ∫⁻ t in Ioc (0 : ℝ) T₀, P {ω | t ≤ X₀ ω} * ENNReal.ofReal (2 * t) < ∞ :=
    (setLIntegral_mono' (f := fun t ↦ P {ω | t ≤ X₀ ω} * ENNReal.ofReal (2 * t))
      (g := fun _ ↦ ENNReal.ofReal (2 * T₀)) measurableSet_Ioc fun _ ht ↦ by
        simpa only [one_mul] using mul_le_mul' prob_le_one
          (ENNReal.ofReal_le_ofReal (by linarith [ht.2]))).trans_lt (by
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hIoi : ∫⁻ t in Ioi T₀, P {ω | t ≤ X₀ ω} * ENNReal.ofReal (2 * t) < ∞ := by
    refine ((setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_).trans
      (lintegral_mono_set (Set.Ioi_subset_Ioi hT₀_pos.le))).trans_lt
      ((integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1 : ℝ) < 1)
        hρ0 (half_pos hκ)).const_mul 2).2
    have ht_pos : 0 < t := hT₀_pos.trans ht
    rw [← ofReal_measureReal P, ← ENNReal.ofReal_mul measureReal_nonneg,
      Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
    dsimp only; rw [Real.rpow_one]
    exact ENNReal.ofReal_le_ofReal (by
      nlinarith [mul_le_mul_of_nonneg_right (hT t ((le_max_left T 1).trans ht.le))
        (by positivity : 0 ≤ 2 * t)])
  exact ((lintegral_mono_set (fun t ht ↦ (le_or_gt t T₀).elim (fun h ↦ Or.inl ⟨ht,
    h⟩) Or.inr)).trans
    (lintegral_union_le (fun t ↦ P {ω | t ≤ X₀ ω} * ENNReal.ofReal (2 * t))
      (Ioc 0 T₀) (Ioi T₀))).trans_lt (ENNReal.add_lt_top.mpr ⟨hIoc, hIoi⟩)

private lemma setIntegral_tail_le_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → ℝ} (hX_meas : Measurable X₀)
    (hX_nonneg : ∀ ω, 0 ≤ X₀ ω) (hX_int : Integrable X₀ P) (T₀ : ℝ) :
    ∫ t in Ioc 0 T₀, P.real {ω | t ≤ X₀ ω} ≤ ∫ ω, X₀ ω ∂P := by
  have hnn : 0 ≤ᵐ[P] X₀ := ae_of_all P hX_nonneg
  have hlayer := lintegral_eq_lintegral_meas_le P hnn hX_meas.aemeasurable
  have hfin : ∫⁻ t in Ioi (0 : ℝ), P {ω | t ≤ X₀ ω} ≠ ⊤ := by
    have heq : (fun ω ↦ ENNReal.ofReal (X₀ ω)) = fun ω ↦ ‖X₀ ω‖ₑ := by
      ext ω; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hX_nonneg ω)]
    rw [← hlayer, heq]; exact hX_int.hasFiniteIntegral.ne
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ P.real {ω | t ≤ X₀ ω})
      (volume.restrict (Ioc 0 T₀)) :=
    (Antitone.measurable (fun _ _ hst ↦
      measureReal_mono fun _ hω ↦ hst.trans hω)).aestronglyMeasurable.restrict
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ measureReal_nonneg) hm,
    integral_eq_lintegral_of_nonneg_ae hnn hX_meas.aestronglyMeasurable, hlayer]
  simp_rw [ofReal_measureReal P]
  exact ENNReal.toReal_mono hfin (lintegral_mono_set Set.Ioc_subset_Ioi_self)

end TailAndMoments

section RateFunction

private def rateFn (μ ρ κ z : ℝ) : ℝ≥0∞ :=
  if μ ≤ z then ENNReal.ofReal (κ * (z - μ) ^ ρ) else ∞

private lemma rateFn_of_le {μ ρ κ z : ℝ} (hz : μ ≤ z) :
    rateFn μ ρ κ z = ENNReal.ofReal (κ * (z - μ) ^ ρ) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hz h

private lemma rateFn_mono {μ ρ κ x y : ℝ} (hρ0 : 0 < ρ) (hκ : 0 < κ) (hx : μ ≤ x) (hxy : x ≤ y) :
    rateFn μ ρ κ x ≤ rateFn μ ρ κ y := by
  rw [rateFn_of_le hx, rateFn_of_le (hx.trans hxy)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (sub_nonneg.mpr hx) (sub_le_sub_right hxy μ) hρ0.le) hκ.le)

private lemma rateFn_sublevel_eq {μ ρ κ : ℝ} (hρ0 : 0 < ρ) (hκ : 0 < κ)
    {α : ℝ≥0∞} (hα : α ≠ ⊤) :
    {z : ℝ | rateFn μ ρ κ z ≤ α} = Set.Icc μ (μ + (α.toReal / κ) ^ (1 / ρ)) := by
  ext z; simp only [mem_ofPred_eq, mem_Icc]
  by_cases hμz : μ ≤ z
  · rw [rateFn_of_le hμz]
    refine ⟨fun hle ↦ ⟨hμz, ?_⟩, fun ⟨_, _hz_le⟩ ↦ ENNReal.ofReal_le_of_le_toReal ?_⟩
    · have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (sub_nonneg.mpr hμz) ρ)
        ((le_div_iff₀' hκ).mpr ((ENNReal.ofReal_le_iff_le_toReal hα).mp hle))
        (one_div_nonneg.mpr hρ0.le)
      rw [← Real.rpow_mul (sub_nonneg.mpr hμz), mul_one_div_cancel hρ0.ne', Real.rpow_one] at hrpow
      linarith
    · have hrpow := Real.rpow_le_rpow (sub_nonneg.mpr hμz) (by linarith : z - μ ≤ _) hρ0.le
      rw [← Real.rpow_mul (div_nonneg ENNReal.toReal_nonneg hκ.le),
        one_div_mul_cancel hρ0.ne', Real.rpow_one] at hrpow
      exact (le_div_iff₀' hκ).mp hrpow
  · rw [rateFn, ite_eq_right_iff.mpr fun h ↦ absurd h hμz]
    exact ⟨fun hle ↦ (hα (top_le_iff.mp hle)).elim, fun ⟨h, _⟩ ↦ (hμz h).elim⟩

private lemma isGoodRateFunction_rateFn {μ ρ κ : ℝ} (hρ0 : 0 < ρ) (hκ : 0 < κ) :
    IsGoodRateFunction (rateFn μ ρ κ) := by
  have hlsc : LowerSemicontinuous (rateFn μ ρ κ) := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]; intro α
    by_cases hα : α = ⊤
    · subst hα; convert isClosed_univ; ext z; simp
    · change IsClosed {z : ℝ | rateFn μ ρ κ z ≤ α}
      rw [rateFn_sublevel_eq hρ0 hκ hα]; exact isClosed_Icc
  exact ⟨hlsc, fun α hα ↦ by rw [rateFn_sublevel_eq hρ0 hκ hα]; exact isCompact_Icc⟩

end RateFunction

section LeftTail

private lemma tendsto_mgf_neg_sub_one_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → ℝ} (hX_meas : Measurable X₀)
    (hX_nonneg : ∀ ω, 0 ≤ X₀ ω) (hX_int : Integrable X₀ P) :
    Tendsto (fun t : ℝ ↦ ((∫ ω, Real.exp (-t * X₀ ω) ∂P) - 1) / t)
      (𝓝[>] (0 : ℝ)) (nhds (-∫ ω, X₀ ω ∂P)) := by
  let F : ℝ → Ω → ℝ := fun t ω ↦ (Real.exp (-t * X₀ ω) - 1) / t
  have hF_eq : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ((∫ ω, Real.exp (-t * X₀ ω) ∂P) - 1) / t = ∫ ω, F t ω ∂P := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hint : Integrable (fun ω ↦ Real.exp (-t * X₀ ω)) P :=
      Integrable.of_bound ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).measurable.comp hX_meas).aestronglyMeasurable 1
        (ae_of_all P fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (hX_nonneg ω))
    have h1 : ∫ _ : Ω, (1 : ℝ) ∂P = 1 := by rw [integral_const, smul_eq_mul, mul_one, probReal_univ]
    rw [← h1, ← integral_sub hint (integrable_const _), ← integral_div]
  rw [tendsto_congr' hF_eq, ← integral_neg]
  refine tendsto_integral_filter_of_dominated_convergence X₀ ?_ ?_ hX_int ?_
  · filter_upwards [self_mem_nhdsWithin] with t _
    exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
      continuous_const).div_const t).measurable.comp hX_meas |>.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    refine ae_of_all P fun ω ↦ ?_
    have ht0 : 0 < t := ht
    have h1 : -(t * X₀ ω) + 1 ≤ Real.exp (-(t * X₀ ω)) := Real.add_one_le_exp _
    have h2 : Real.exp (-(t * X₀ ω)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht0.le (hX_nonneg ω)))
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨(le_div_iff₀ ht0).mpr ?_, ?_⟩
    · have hcomm : -X₀ ω * t = -(t * X₀ ω) := by ring
      have heq : -t * X₀ ω = -(t * X₀ ω) := by ring
      rw [heq]; linarith [h1, hcomm]
    · have : F t ω ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by rw [neg_mul]; linarith) ht0.le
      linarith [hX_nonneg ω]
  · refine ae_of_all P fun ω ↦ ?_
    have hlin : HasDerivAt (fun t : ℝ ↦ -t * X₀ ω) (-X₀ ω) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg.mul_const (X₀ ω))
    have hderiv : HasDerivAt (fun t : ℝ ↦ Real.exp (-t * X₀ ω)) (-X₀ ω) 0 := by
      have hc : HasDerivAt (Real.exp ∘ fun t : ℝ ↦ -t * X₀ ω) (-X₀ ω) 0 := by
        simpa [neg_zero, zero_mul] using (Real.hasDerivAt_exp (-(0 : ℝ) * X₀ ω)).comp 0 hlin
      exact hc
    exact (hderiv.tendsto_slope_zero.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t _; simp [F, smul_eq_mul,
        div_eq_inv_mul])).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)

private lemma limsup_left_tail_eq_bot {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {ρ : ℝ} (hρ1 : ρ < 1)
    (hX_meas : ∀ k, Measurable (X k)) (hX_nonneg : ∀ k ω, 0 ≤ X k ω)
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX_int : Integrable (X 0) P) {z : ℝ} (hz : z < ∫ ω, X 0 ω ∂P) :
    limsup (fun n : ℕ ↦ ((speedSeq ρ n : ℝ) : EReal) *
      ENNReal.log (P {ω | ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω ≤ z}))
      atTop = ⊥ := by
  let φ : ℝ → ℝ := fun t ↦ ∫ ω, Real.exp (-t * X 0 ω) ∂P
  have hlt_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), z + (φ t - 1) / t < 0 :=
    (tendsto_const_nhds.add (tendsto_mgf_neg_sub_one_div (hX_meas 0) (hX_nonneg 0)
      hX_int)).eventually (Iio_mem_nhds (by linarith))
  have hpos_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t₀, ht₀_pos, ht₀_neg⟩ := (hpos_ev.and hlt_ev).exists
  have hint0 : Integrable (fun ω ↦ Real.exp (-t₀ * X 0 ω)) P :=
    Integrable.of_bound ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).measurable.comp (hX_meas 0)).aestronglyMeasurable 1
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht₀_pos.le) (hX_nonneg 0 ω))
  have hφ_pos : 0 < φ t₀ := by
    let T : ℝ := 2 * ∫ ω, X 0 ω ∂P + 1
    have hT_pos : 0 < T := by
      have : 0 ≤ ∫ ω, X 0 ω ∂P := integral_nonneg (hX_nonneg 0)
      linarith
    have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all P (hX_nonneg 0)) hX_int T
    have htail_le : P.real {ω | T ≤ X 0 ω} ≤ 1 / 2 := by nlinarith
    have hcompl_ge : 1 / 2 ≤ P.real {ω | X 0 ω ≤ T} := by
      have hsub : {ω | T ≤ X 0 ω}ᶜ ⊆ {ω | X 0 ω ≤ T} := fun ω hω ↦ by
        simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hω; exact hω.le
      have hms : MeasurableSet {ω | T ≤ X 0 ω} := hX_meas 0 measurableSet_Ici
      have h1 : 1 / 2 ≤ P.real {ω | T ≤ X 0 ω}ᶜ := by
        rw [measureReal_compl hms, probReal_univ]; linarith
      exact h1.trans (measureReal_mono hsub)
    have hsub_exp : {ω | X 0 ω ≤ T} ⊆ {ω | Real.exp (-t₀ * T) ≤ Real.exp (-t₀ * X 0 ω)} := by
      intro ω hω; rw [mem_ofPred_eq] at hω ⊢
      rw [Real.exp_le_exp, neg_mul, neg_mul, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left hω ht₀_pos.le
    have hmk2 := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun _ ↦ (Real.exp_pos _).le)
      hint0 (Real.exp (-t₀ * T))
    have hlow : (1 / 2 : ℝ) * Real.exp (-t₀ * T) ≤ φ t₀ := by
      have h1 := mul_le_mul_of_nonneg_left (hcompl_ge.trans (measureReal_mono hsub_exp))
        (Real.exp_pos (-t₀ * T)).le
      linarith
    exact lt_of_lt_of_le (mul_pos (by norm_num) (Real.exp_pos _)) hlow
  have hlog_le : t₀ * z + Real.log (φ t₀) < 0 := by
    have hdiv_le : Real.log (φ t₀) / t₀ ≤ (φ t₀ - 1) / t₀ :=
      div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos hφ_pos) ht₀_pos.le
    have h3 : z + Real.log (φ t₀) / t₀ < 0 := by linarith
    have h2 := mul_lt_mul_of_pos_left h3 ht₀_pos
    rwa [mul_zero, mul_add, mul_div_cancel₀ _ ht₀_pos.ne'] at h2
  let c : ℝ := -(t₀ * z + Real.log (φ t₀))
  have hc : 0 < c := neg_pos.mpr hlog_le
  have hbound (n : ℕ) :
      P {ω | ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω ≤ z} ≤
        ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * c))) := by
    let Y : ℕ → Ω → ℝ := fun k ω ↦ -X k ω
    have hch := chernoff_iid_sum_ge (fun k ↦ (hX_meas k).neg)
      (hindep.comp (fun _ ↦ (- ·)) (fun _ ↦ measurable_neg))
      (fun k ↦ (hident k).comp measurable_neg) ht₀_pos.le
      (by simpa [Y, mul_neg] using hint0) n (-((n + 1 : ℝ) * z))
    have hset : {ω | ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω ≤ z} =
        {ω | -((n + 1 : ℝ) * z) ≤ ∑ k ∈ Finset.range (n + 1), Y k ω} := by
      ext ω; simp only [Y, Finset.sum_neg_distrib, neg_le_neg_iff, mem_ofPred_eq]
      exact inv_mul_le_iff₀ (by positivity : (0 : ℝ) < n + 1)
    rw [← ofReal_measureReal P, hset]
    refine ENNReal.ofReal_le_ofReal (hch.trans_eq ?_)
    have hint_eq : ∫ ω, Real.exp (t₀ * (-X 0) ω) ∂P = φ t₀ := by
      dsimp only [φ]; congr 1; ext ω; rw [Pi.neg_apply, mul_neg, neg_mul]
    rw [hint_eq, ← Real.exp_log (pow_pos hφ_pos (n + 1)), ← Real.exp_add, Real.log_pow]
    congr 1; dsimp only [c]; push_cast; ring
  have hlimsup_le (b : ℝ) :
      limsup (fun n : ℕ ↦ ((speedSeq ρ n : ℝ) : EReal) *
        ENNReal.log (P {ω | ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω ≤ z})) atTop ≤
      (b : EReal) := by
    have htend_atTop : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) ^ (1 - ρ) * c) atTop atTop :=
      ((tendsto_rpow_atTop (sub_pos.mpr hρ1)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).atTop_mul_const hc
    have hev : ∀ᶠ n : ℕ in atTop,
        ((speedSeq ρ n : ℝ) : EReal) *
          ENNReal.log (P {ω | ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω ≤ z}) ≤
          (b : EReal) := by
      filter_upwards [htend_atTop.eventually (eventually_ge_atTop (-b))] with n hnb
      have hn_pos : (0 : ℝ) < n + 1 := by positivity
      have hlog := ENNReal.log_monotone (hbound n)
      rw [log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (EReal.coe_nonneg.mpr (speedSeq ρ n).2)
      refine hmul.trans ?_
      rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
      change ((n + 1 : ℝ) ^ ρ)⁻¹ * -((n + 1 : ℝ) * c) ≤ b
      have hpow : ((n + 1 : ℝ) ^ ρ)⁻¹ * -((n + 1 : ℝ) * c) = -((n + 1 : ℝ) ^ (1 - ρ) * c) := by
        rw [mul_neg, ← Real.rpow_neg hn_pos.le, ← mul_assoc]
        nth_rw 2 [← Real.rpow_one (n + 1 : ℝ)]
        rw [← Real.rpow_add hn_pos]; ring_nf
      linarith
    exact limsup_le_of_le (by isBoundedDefault) hev
  by_contra hne
  cases hL : limsup (fun n : ℕ ↦ ((speedSeq ρ n : ℝ) : EReal) *
      ENNReal.log (P {ω | ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω ≤ z})) atTop with
  | bot => exact hne hL
  | top =>
    have h0 := hlimsup_le 0
    rw [hL] at h0
    exact not_le_of_gt (EReal.coe_lt_top 0) h0
  | coe x =>
    have hx := hlimsup_le (x - 1)
    rw [hL, EReal.coe_le_coe_iff] at hx
    linarith

end LeftTail

section RightTail

private lemma truncated_mgf_le_layercake {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → ℝ} (hX_meas : Measurable X₀)
    (hX_nonneg : ∀ ω, 0 ≤ X₀ ω) {M lam : ℝ} (hM : 0 < M) (hlam : 0 < lam) :
    ∫ ω, Real.exp (lam * (if X₀ ω ≤ M then X₀ ω else 0)) ∂P ≤
      1 + lam * ∫ t in Ioc 0 M, Real.exp (lam * t) * P.real {ω | t ≤ X₀ ω} := by
  let Y : Ω → ℝ := fun ω ↦ if X₀ ω ≤ M then X₀ ω else 0
  have hY_meas : Measurable Y := hX_meas.ite (hX_meas measurableSet_Iic) measurable_const
  have hY_nn : ∀ ω, 0 ≤ Y ω :=
    fun ω ↦ by dsimp only [Y]; split_ifs <;> [exact hX_nonneg ω; exact le_rfl]
  have hY_le : ∀ ω, Y ω ≤ M :=
    fun ω ↦ by dsimp only [Y]; split_ifs with h <;> [exact h; exact hM.le]
  have hint_expY : Integrable (fun ω ↦ Real.exp (lam * Y ω)) P :=
    Integrable.of_bound ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).measurable.comp hY_meas).aestronglyMeasurable
      (Real.exp (lam * M)) (ae_of_all P fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_left (hY_le ω) hlam.le)
  have hlayer := lintegral_comp_eq_lintegral_meas_le_mul P (g :=
    fun s : ℝ ↦ lam * Real.exp (lam * s))
    (ae_of_all P hY_nn) hY_meas.aemeasurable (fun t _ ↦ (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 t)
    (ae_of_all _ fun t ↦ mul_nonneg hlam.le (Real.exp_pos _).le)
  have hftc (ω : Ω) : ∫ t in (0 : ℝ)..Y ω, lam * Real.exp (lam * t) = Real.exp (lam * Y ω) - 1 := by
    have hder : ∀ t ∈ uIcc (0 : ℝ) (Y ω),
        HasDerivAt (fun s : ℝ ↦ Real.exp (lam * s)) (lam * Real.exp (lam * t)) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ lam * s) lam t := by
        simpa using (hasDerivAt_id t).const_mul lam
      have hc : HasDerivAt (Real.exp ∘ fun s : ℝ ↦ lam * s) (lam * Real.exp (lam * t)) t := by
        simpa [mul_comm] using (Real.hasDerivAt_exp (lam * t)).comp t hlin
      exact hc
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder ((continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 (Y ω)),
      mul_zero, Real.exp_zero]
  have hlin_le :
      ∫⁻ t in Ioi (0 : ℝ), P {ω | t ≤ Y ω} * ENNReal.ofReal (lam * Real.exp (lam * t)) ≤
        ∫⁻ t in Ioc 0 M, P {ω | t ≤ X₀ ω} * ENNReal.ofReal (lam * Real.exp (lam * t)) := by
    have hzero : ∫⁻ t in Ioi M, P {ω | t ≤ Y ω} * ENNReal.ofReal (lam * Real.exp (lam * t)) =
      0 := by
      refine (setLIntegral_eq_zero_iff' measurableSet_Ioi ?_).mpr (ae_of_all _ fun t ht ↦ ?_)
      · exact ((Antitone.measurable (fun _ _ hst ↦ measure_mono fun _ hω ↦ hst.trans hω)).mul
          (measurable_const.mul (Real.continuous_exp.measurable.comp
            (measurable_const.mul measurable_id))).ennreal_ofReal).aemeasurable
      · have hempty : {ω | t ≤ Y ω} = ∅ := by
          ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
          exact (hY_le ω).trans_lt ht
        rw [hempty, measure_empty, zero_mul]
    rw [← Set.Ioc_union_Ioi_eq_Ioi hM.le,
      lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same,
      hzero, add_zero]
    refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦
      mul_le_mul' (measure_mono fun ω hω ↦ ?_) le_rfl
    rw [mem_ofPred_eq] at hω ⊢
    dsimp only [Y] at hω
    split_ifs at hω
    · exact hω
    · exact (not_le_of_gt ht.1 hω).elim
  have hm_tail : Measurable (fun t : ℝ ↦ P.real {ω | t ≤ X₀ ω}) :=
    Antitone.measurable (fun _ _ hst ↦ measureReal_mono fun _ hω ↦ hst.trans hω)
  have hm_exp : Measurable (fun t : ℝ ↦ lam * Real.exp (lam * t)) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).const_mul lam
  have hRHS_eq :
      (∫⁻ t in Ioc 0 M, P {ω | t ≤ X₀ ω} * ENNReal.ofReal (lam * Real.exp (lam * t))).toReal =
        lam * ∫ t in Ioc 0 M, Real.exp (lam * t) * P.real {ω | t ≤ X₀ ω} := by
    have hcongr :
        (∫⁻ t in Ioc 0 M, P {ω | t ≤ X₀ ω} * ENNReal.ofReal (lam * Real.exp (lam * t))) =
          ∫⁻ t in Ioc 0 M, ENNReal.ofReal (P.real {ω | t ≤ X₀ ω} * (lam * Real.exp (lam * t))) :=
      lintegral_congr fun t ↦ by rw [← ofReal_measureReal P, ENNReal.ofReal_mul measureReal_nonneg]
    rw [hcongr, ← integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ ↦ mul_nonneg measureReal_nonneg (mul_nonneg hlam.le (Real.exp_pos _).le))
      (hm_tail.mul hm_exp).aestronglyMeasurable.restrict, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
  have hLHS_eq : ∫ ω, Real.exp (lam * Y ω) ∂P - 1 =
      (∫⁻ t in Ioi (0 : ℝ), P {ω | t ≤
        Y ω} * ENNReal.ofReal (lam * Real.exp (lam * t))).toReal := by
    have h1 : (∫ ω, (Real.exp (lam * Y ω) - 1) ∂P) = (∫ ω, Real.exp (lam * Y ω) ∂P) - 1 := by
      have hs := integral_sub hint_expY (integrable_const (1 : ℝ))
      have hconst : ∫ _ : Ω, (1 : ℝ) ∂P = 1 := by
        rw [integral_const, smul_eq_mul, mul_one, probReal_univ]
      exact hs.trans (by rw [hconst])
    have hnn_sub : 0 ≤ᵐ[P] fun ω ↦ Real.exp (lam * Y ω) - 1 :=
      ae_of_all P fun ω ↦ sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hlam.le (hY_nn ω)))
    rw [← h1, integral_eq_lintegral_of_nonneg_ae hnn_sub
      (hint_expY.sub (integrable_const 1)).aestronglyMeasurable, ← hlayer]
    congr 2; ext ω; rw [hftc ω]
  have hfin_RHS :
      ∫⁻ t in Ioc 0 M, P {ω | t ≤ X₀ ω} * ENNReal.ofReal (lam * Real.exp (lam * t)) ≠ ⊤ := by
    have hcongr :
        ∫⁻ t in Ioc 0 M, P {ω | t ≤ X₀ ω} * ENNReal.ofReal (lam * Real.exp (lam * t)) ≤
          ∫⁻ _ in Ioc 0 M, ENNReal.ofReal (lam * Real.exp (lam * M)) := by
      refine setLIntegral_mono' (f :=
        fun t ↦ P {ω | t ≤ X₀ ω} * ENNReal.ofReal (lam * Real.exp (lam * t)))
        (g := fun _ ↦ ENNReal.ofReal (lam * Real.exp (lam * M))) measurableSet_Ioc fun t ht ↦ ?_
      rw [← ofReal_measureReal P, ← ENNReal.ofReal_mul measureReal_nonneg]
      exact ENNReal.ofReal_le_ofReal (by
        simpa only [one_mul] using mul_le_mul measureReal_le_one
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hlam.le))
            hlam.le) (mul_nonneg hlam.le (Real.exp_pos _).le) zero_le_one)
    refine ne_top_of_le_ne_top ?_ hcongr
    rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have htoReal := ENNReal.toReal_mono hfin_RHS hlin_le
  rw [← hLHS_eq, hRHS_eq] at htoReal; linarith

private lemma exists_tail_cutoff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → ℝ} {ρ κ ε η : ℝ} (hρ0 : 0 < ρ) (hκ : 0 < κ)
    (hε0 : 0 < ε) (hη : 0 < η)
    (htail : Tendsto (fun t : ℝ ↦ t ^ (-ρ) * Real.log (P.real {ω | t ≤ X₀ ω}))
      atTop (nhds (-κ))) :
    ∃ T₀ : ℝ, 0 < T₀ ∧
      (∀ t ≥ T₀, P.real {ω | t ≤ X₀ ω} ≤ Real.exp (-(κ - ε / 2) * t ^ ρ)) ∧
      ∫ t in Ioi T₀, Real.exp (-(ε / 2) * t ^ ρ) ≤ η / 2 := by
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
    (eventually_prob_tail_le_exp hκ (by linarith : κ - ε / 2 < κ) htail)
  let f : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (fun t ↦ Real.exp (-(ε / 2) * t ^ ρ))
  have hf_int : Integrable f volume :=
    (integrableOn_Ioi_exp_neg_mul_rpow hρ0 (half_pos hε0)).integrable_indicator measurableSet_Ioi
  let F : ℕ → ℝ → ℝ := fun n ↦ (Ioi (n : ℝ)).indicator f
  have hF_tend : Tendsto (fun n : ℕ ↦ ∫ t : ℝ, F n t) atTop (nhds 0) := by
    rw [← integral_zero ℝ ℝ]
    refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖f t‖)
      (fun n ↦ hf_int.aestronglyMeasurable.indicator measurableSet_Ioi) hf_int.norm
      (fun n ↦ ae_of_all _ fun t ↦ by
        dsimp only [F]; by_cases ht : t ∈ Ioi (n : ℝ)
        · rw [Set.indicator_of_mem ht]
        · rw [Set.indicator_of_notMem ht, norm_zero]; exact norm_nonneg _)
      (ae_of_all _ fun t ↦ by
        obtain ⟨N, hN⟩ := exists_nat_gt t
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        dsimp only [F]
        rw [Set.indicator_of_notMem (not_lt.mpr (hN.le.trans (Nat.cast_le.mpr hn)))])
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hF_tend.eventually (Iic_mem_nhds (half_pos hη)))
  let M : ℕ := max N (Nat.ceil (max T₁ 1))
  have hM_ge_T : max T₁ 1 ≤ (M : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right N _))
  refine ⟨(M : ℝ), zero_lt_one.trans_le ((le_max_right T₁ 1).trans hM_ge_T),
    fun t ht ↦ hT₁ t ((le_max_left T₁ 1).trans (hM_ge_T.trans ht)), ?_⟩
  have hIoi_eq : ∫ t in Ioi (M : ℝ), Real.exp (-(ε / 2) * t ^ ρ) = ∫ t : ℝ, F M t := by
    rw [← integral_indicator measurableSet_Ioi]; congr 1; ext t; dsimp only [F, f]
    by_cases ht : t ∈ Ioi (M : ℝ)
    · have ht0 : t ∈ Ioi (0 : ℝ) :=
        (zero_lt_one.trans_le ((le_max_right T₁ 1).trans hM_ge_T)).trans ht
      simp only [Set.indicator_of_mem ht, Set.indicator_of_mem ht0]
    · simp only [Set.indicator_of_notMem ht]
  exact hIoi_eq ▸ hN M (le_max_left _ _)

private lemma right_tail_limsup_le_eps {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {ρ κ z ε δ η : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hκ : 0 < κ) (hX_meas : ∀ k, Measurable (X k))
    (hX_nonneg : ∀ k ω, 0 ≤ X k ω) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hX_int : Integrable (X 0) P)
    (htail : Tendsto (fun t : ℝ ↦ t ^ (-ρ) * Real.log (P.real {ω | t ≤ X 0 ω}))
      atTop (nhds (-κ)))
    (hz : ∫ ω, X 0 ω ∂P < z) (hε0 : 0 < ε) (hεκ : ε < κ) (hδ1 : δ < 1) (hη0 : 0 < η) :
    limsup (fun n : ℕ ↦ ((speedSeq ρ n : ℝ) : EReal) *
      ENNReal.log (P {ω | z ≤ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω})) atTop ≤
      -((min ((κ - ε) * ((1 - δ) * (z - ∫ ω, X 0 ω ∂P)) ^ ρ)
        ((κ - ε) * (1 - δ) ^ (ρ - 1) * (z - ∫ ω, X 0 ω ∂P) ^ (ρ - 1) *
          (z - ∫ ω, X 0 ω ∂P - η)) : ℝ) : EReal) := by
  let μ := ∫ ω, X 0 ω ∂P
  have hzμ : 0 < z - μ := sub_pos.mpr hz
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hκε : 0 < κ - ε := sub_pos.mpr hεκ
  let M : ℕ → ℝ := fun n ↦ (1 - δ) * (z - μ) * (n + 1 : ℝ)
  let lam : ℕ → ℝ := fun n ↦ (κ - ε) * (M n) ^ (ρ - 1)
  have hM_pos (n : ℕ) : 0 < M n := mul_pos (mul_pos h1δ hzμ) (by positivity)
  have hlam_pos (n : ℕ) : 0 < lam n := mul_pos hκε (Real.rpow_pos_of_pos (hM_pos n) _)
  have hM_atTop : Tendsto M atTop atTop :=
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (mul_pos h1δ hzμ))
  have hlam_zero : Tendsto lam atTop (nhds 0) := by
    have hr : Tendsto (fun x : ℝ ↦ x ^ (ρ - 1)) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (sub_pos.mpr hρ1)).congr fun x ↦ by rw [neg_sub]
    simpa [lam] using (hr.comp hM_atTop).const_mul (κ - ε)
  obtain ⟨T₀, hT₀_pos, hT₀_tail, hT₀_int⟩ := exists_tail_cutoff hρ0 hκ hε0 hη0 htail
  have hev_M : ∀ᶠ n in atTop, T₀ ≤ M n := hM_atTop.eventually (eventually_ge_atTop T₀)
  have hev_exp : ∀ᶠ n in atTop, Real.exp (lam n * T₀) * μ ≤ μ + η / 2 := by
    have hlim_exp : Tendsto (fun n : ℕ ↦ Real.exp (lam n * T₀) * μ) atTop (nhds μ) := by
      simpa using
        (Real.continuous_exp.continuousAt.tendsto.comp (hlam_zero.mul_const T₀)).mul_const μ
    exact hlim_exp.eventually (Iic_mem_nhds (by linarith))
  let c₁ : ℝ := (κ - ε) * ((1 - δ) * (z - μ)) ^ ρ
  let c₂ : ℝ := (κ - ε) * (1 - δ) ^ (ρ - 1) * (z - μ) ^ (ρ - 1) * (z - μ - η)
  have hev_split : ∀ᶠ n : ℕ in atTop,
      P {ω | z ≤ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω} ≤
        ((n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-c₁ * (n + 1 : ℝ) ^ ρ)) +
          ENNReal.ofReal (Real.exp (-c₂ * (n + 1 : ℝ) ^ ρ)) := by
    filter_upwards [hev_M, hev_exp] with n hnM hnExp
    let trunc : ℝ → ℝ := fun x ↦ if x ≤ M n then x else 0
    have htrunc_meas : Measurable trunc := measurable_id.ite measurableSet_Iic measurable_const
    let Y : ℕ → Ω → ℝ := fun k ↦ trunc ∘ X k
    have hY_meas (k : ℕ) : Measurable (Y k) := htrunc_meas.comp (hX_meas k)
    have hsub_union :
        {ω | z ≤ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω} ⊆
          (⋃ k ∈ Finset.range (n + 1), {ω | M n ≤ X k ω}) ∪
            {ω | (n + 1 : ℝ) * z ≤ ∑ k ∈ Finset.range (n + 1), Y k ω} := by
      intro ω hω; rw [mem_ofPred_eq] at hω
      have hn_pos : (0 : ℝ) < n + 1 := by positivity
      have hsum_ge : (n + 1 : ℝ) * z ≤ ∑ k ∈ Finset.range (n + 1), X k ω := by
        have := mul_le_mul_of_nonneg_left hω hn_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at this
      by_cases hex : ∃ k ∈ Finset.range (n + 1), M n ≤ X k ω
      · obtain ⟨k, hk, hxk⟩ := hex; exact Or.inl (mem_biUnion hk hxk)
      · push Not at hex; refine Or.inr ?_; rw [mem_ofPred_eq]
        have heq_sum : ∑ k ∈ Finset.range (n + 1), Y k ω = ∑ k ∈ Finset.range (n + 1), X k ω :=
          Finset.sum_congr rfl fun k hk ↦ by
            simp only [Y, trunc, Function.comp_apply]
            exact ite_eq_left_iff.mpr fun h ↦ (h (hex k hk).le).elim
        rwa [heq_sum]
    have hmeas_1 :
        P (⋃ k ∈ Finset.range (n + 1), {ω | M n ≤ X k ω}) ≤
          ((n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-c₁ * (n + 1 : ℝ) ^ ρ)) := by
      have h2 (k : ℕ) : P {ω | M n ≤ X k ω} = P {ω | M n ≤ X 0 ω} :=
        (hident k).measure_mem_eq measurableSet_Ici
      have h3 : P {ω | M n ≤ X 0 ω} ≤ ENNReal.ofReal (Real.exp (-c₁ * (n + 1 : ℝ) ^ ρ)) := by
        rw [← ofReal_measureReal P]
        refine ENNReal.ofReal_le_ofReal ((hT₀_tail (M n) hnM).trans (Real.exp_le_exp.mpr ?_))
        rw [Real.mul_rpow (mul_pos h1δ hzμ).le (by positivity : (0 : ℝ) ≤ n + 1)]
        have h_ce : (κ - ε) * (((1 - δ) * (z - μ)) ^ ρ * (n + 1 : ℝ) ^ ρ) ≤
            (κ - ε / 2) * (((1 - δ) * (z - μ)) ^ ρ * (n + 1 : ℝ) ^ ρ) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        dsimp only [c₁]; linarith
      calc P (⋃ k ∈ Finset.range (n + 1), {ω | M n ≤ X k ω})
          ≤ ∑ k ∈ Finset.range (n + 1), P {ω | M n ≤ X k ω} := measure_biUnion_finset_le _ _
        _ = ((n + 1 : ℕ) : ℝ≥0∞) * P {ω | M n ≤ X 0 ω} := by
          rw [Finset.sum_congr rfl fun k _ ↦ h2 k, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
        _ ≤ _ := mul_le_mul' le_rfl h3
    have hmgf_Y0 : ∫ ω, Real.exp (lam n * Y 0 ω) ∂P ≤ Real.exp (lam n * (μ + η)) := by
      have hlc := truncated_mgf_le_layercake (P :=
        P) (hX_meas 0) (hX_nonneg 0) (hM_pos n) (hlam_pos n)
      have hm_tail : Measurable (fun t : ℝ ↦ P.real {ω | t ≤ X 0 ω}) :=
        Antitone.measurable (fun _ _ hst ↦ measureReal_mono fun _ hω ↦ hst.trans hω)
      have hint_Ioc (a b : ℝ) :
          IntegrableOn (fun t : ℝ ↦ Real.exp (lam n * t) * P.real {ω | t ≤ X 0 ω}) (Ioc a b) :=
        Integrable.of_bound ((Real.continuous_exp.measurable.comp
          (measurable_const.mul measurable_id)).mul hm_tail).aestronglyMeasurable.restrict
          (Real.exp (lam n * b)) (by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le measureReal_nonneg)]
            simpa only [mul_one] using mul_le_mul
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (hlam_pos n).le))
              measureReal_le_one measureReal_nonneg (Real.exp_pos _).le)
      have hpart1 : ∫ t in Ioc 0 T₀, Real.exp (lam n * t) * P.real {ω | t ≤ X 0 ω} ≤ μ + η / 2 := by
        have hint_t : IntegrableOn (fun t : ℝ ↦ P.real {ω | t ≤ X 0 ω}) (Ioc 0 T₀) :=
          Integrable.of_bound hm_tail.aestronglyMeasurable.restrict 1
            (ae_of_all _ fun _ ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
        have hle1 := setIntegral_mono_on (hint_Ioc 0 T₀) (hint_t.const_mul _) measurableSet_Ioc
          fun t ht ↦ mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (hlam_pos n).le))
            measureReal_nonneg
        rw [integral_const_mul] at hle1
        exact hle1.trans ((mul_le_mul_of_nonneg_left
          (setIntegral_tail_le_integral (hX_meas 0) (hX_nonneg 0) hX_int T₀)
          (Real.exp_pos _).le).trans hnExp)
      have hpart2 :
          ∫ t in Ioc T₀ (M n), Real.exp (lam n * t) * P.real {ω | t ≤ X 0 ω} ≤ η / 2 := by
        have hInt_eps : IntegrableOn (fun t : ℝ ↦ Real.exp (-(ε / 2) * t ^ ρ)) (Ioi T₀) :=
          (integrableOn_Ioi_exp_neg_mul_rpow hρ0 (half_pos hε0)).mono_set
            (Set.Ioi_subset_Ioi hT₀_pos.le)
        have hle2 :
            ∫ t in Ioc T₀ (M n), Real.exp (lam n * t) * P.real {ω | t ≤ X 0 ω} ≤
              ∫ t in Ioc T₀ (M n), Real.exp (-(ε / 2) * t ^ ρ) := by
          refine setIntegral_mono_on (hint_Ioc T₀ (M n)) (hInt_eps.mono_set Set.Ioc_subset_Ioi_self)
            measurableSet_Ioc fun t ht ↦ ?_
          have ht_pos : 0 < t := hT₀_pos.trans ht.1
          have hpow_le : (M n) ^ (ρ - 1) ≤ t ^ (ρ - 1) := by
            rw [← neg_sub 1 ρ, Real.rpow_neg (hM_pos n).le, Real.rpow_neg ht_pos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos ht_pos _)
              (Real.rpow_le_rpow ht_pos.le ht.2 (sub_pos.mpr hρ1).le)
          have hlam_t : lam n * t ≤ (κ - ε) * t ^ ρ := by
            refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hκε.le)
              ht_pos.le).trans_eq ?_
            rw [mul_assoc]
            nth_rw 2 [← Real.rpow_one t]
            rw [← Real.rpow_add ht_pos]; congr 2; ring
          calc Real.exp (lam n * t) * P.real {ω | t ≤ X 0 ω}
              ≤ Real.exp ((κ - ε) * t ^ ρ) * Real.exp (-(κ - ε / 2) * t ^ ρ) :=
                mul_le_mul (Real.exp_le_exp.mpr hlam_t) (hT₀_tail t ht.1.le)
                  measureReal_nonneg (Real.exp_pos _).le
            _ = Real.exp (-(ε / 2) * t ^ ρ) := by rw [← Real.exp_add]; congr 1; ring
        exact (hle2.trans (setIntegral_mono_set hInt_eps (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
          (Eventually.of_forall Set.Ioc_subset_Ioi_self))).trans hT₀_int
      have hIoc_split :
          ∫ t in Ioc 0 (M n), Real.exp (lam n * t) * P.real {ω | t ≤ X 0 ω} ≤ μ + η := by
        have hdisj : Disjoint (Ioc 0 T₀) (Ioc T₀ (M n)) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2.1 h1.2
        rw [← Set.Ioc_union_Ioc_eq_Ioc hT₀_pos.le hnM,
          setIntegral_union hdisj measurableSet_Ioc (hint_Ioc 0 T₀) (hint_Ioc T₀ (M n))]
        linarith
      dsimp only [Y, trunc, Function.comp_apply]
      linarith [hlc, mul_le_mul_of_nonneg_left hIoc_split (hlam_pos n).le,
        Real.add_one_le_exp (lam n * (μ + η))]
    have hmeas_2 :
        P {ω | (n + 1 : ℝ) * z ≤ ∑ k ∈ Finset.range (n + 1), Y k ω} ≤
          ENNReal.ofReal (Real.exp (-c₂ * (n + 1 : ℝ) ^ ρ)) := by
      have hint0 : Integrable (fun ω ↦ Real.exp (lam n * Y 0 ω)) P :=
        Integrable.of_bound ((Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).measurable.comp (hY_meas 0)).aestronglyMeasurable
          (Real.exp (lam n * M n)) (ae_of_all P fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
            have : Y 0 ω ≤ M n := by
              simp only [Y, trunc, Function.comp_apply]
              split_ifs with h <;> [exact h; exact (hM_pos n).le]
            exact mul_le_mul_of_nonneg_left this (hlam_pos n).le)
      have hch := chernoff_iid_sum_ge hY_meas (hindep.comp (fun _ ↦ trunc) (fun _ ↦ htrunc_meas))
        (fun k ↦ (hident k).comp htrunc_meas) (hlam_pos n).le hint0 n ((n + 1 : ℝ) * z)
      rw [← ofReal_measureReal P]
      refine ENNReal.ofReal_le_ofReal (hch.trans ?_)
      have hpow_le := pow_le_pow_left₀ (integral_nonneg fun _ ↦ (Real.exp_pos _).le) hmgf_Y0 (n + 1)
      refine (mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1
      have hlam_alg : lam n * (n + 1 : ℝ) =
          (κ - ε) * (1 - δ) ^ (ρ - 1) * (z - μ) ^ (ρ - 1) * (n + 1 : ℝ) ^ ρ := by
        dsimp only [lam, M]
        have hn_pos : (0 : ℝ) < n + 1 := by positivity
        rw [Real.mul_rpow (mul_pos h1δ hzμ).le hn_pos.le, Real.mul_rpow h1δ.le hzμ.le]
        have h3 : (n + 1 : ℝ) ^ (ρ - 1) * (n + 1 : ℝ) = (n + 1 : ℝ) ^ ρ := by
          nth_rw 2 [← Real.rpow_one (n + 1 : ℝ)]
          rw [← Real.rpow_add hn_pos]; congr 1; ring
        calc (κ - ε) * ((1 - δ) ^ (ρ - 1) * (z - μ) ^ (ρ - 1) * (n + 1 : ℝ) ^ (ρ - 1)) * (n + 1 : ℝ)
            = (κ - ε) * (1 - δ) ^ (ρ - 1) * (z - μ) ^ (ρ - 1) *
                ((n + 1 : ℝ) ^ (ρ - 1) * (n + 1 : ℝ)) := by ring
          _ = _ := by rw [h3]
      have hcomb : -lam n * ((n + 1 : ℝ) * z) + ↑(n + 1) * (lam n * (μ + η)) =
          -(lam n * (n + 1 : ℝ)) * (z - μ - η) := by push_cast; ring
      rw [hcomb, hlam_alg]; dsimp only [c₂]; ring
    exact (measure_mono hsub_union).trans
      ((measure_union_le _ _).trans (add_le_add hmeas_1 hmeas_2))
  have hterm1 :
      limsup (fun n : ℕ ↦ ((speedSeq ρ n : ℝ) : EReal) *
        ENNReal.log (((n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-c₁ * (n + 1 : ℝ) ^ ρ))))
        atTop ≤ -(c₁ : EReal) := by
    have heq (n : ℕ) :
        ((speedSeq ρ n : ℝ) : EReal) *
          ENNReal.log (((n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-c₁ * (n + 1 : ℝ) ^ ρ))) =
          (((Real.log (n + 1 : ℝ) / (n + 1 : ℝ) ^ ρ - c₁ : ℝ)) : EReal) := by
      have hnat : ((n + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (n + 1 : ℝ) := by norm_cast
      rw [hnat, ENNReal.log_mul_add, log_ofReal_of_pos (by positivity),
        log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, ← EReal.coe_add, ← EReal.coe_mul]
      congr 1; rw [coe_speedSeq]
      have hpow_ne : (n + 1 : ℝ) ^ ρ ≠ 0 := by positivity
      field_simp [hpow_ne]; ring
    simp_rw [heq]
    have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n + 1 : ℝ) / (n + 1 : ℝ) ^ ρ) atTop (nhds 0) :=
      (isLittleO_log_rpow_atTop hρ0).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have ht : Tendsto (fun n : ℕ ↦
        (((Real.log (n + 1 : ℝ) / (n +
          1 : ℝ) ^ ρ - c₁ : ℝ)) : EReal)) atTop (nhds (-(c₁ : EReal))) := by
      simpa [EReal.coe_neg] using EReal.tendsto_coe.2 (hlog_div.sub_const c₁)
    exact ht.limsup_eq.le
  have hterm2 :
      limsup (fun n : ℕ ↦ ((speedSeq ρ n : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal (Real.exp (-c₂ * (n + 1 : ℝ) ^ ρ)))) atTop ≤ -(c₂ : EReal) := by
    have heq (n : ℕ) :
        ((speedSeq ρ n : ℝ) : EReal) *
          ENNReal.log (ENNReal.ofReal (Real.exp (-c₂ * (n + 1 : ℝ) ^ ρ))) = -(c₂ : EReal) := by
      rw [log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, ← EReal.coe_mul, ← EReal.coe_neg]
      congr 1; rw [coe_speedSeq]
      have hpow_ne : (n + 1 : ℝ) ^ ρ ≠ 0 := by positivity
      field_simp [hpow_ne]
    simp_rw [heq, limsup_const]; exact le_rfl
  calc
    limsup (fun n : ℕ ↦ ((speedSeq ρ n : ℝ) : EReal) *
        ENNReal.log (P {ω | z ≤ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω})) atTop
        ≤ limsup (fun n : ℕ ↦ ((speedSeq ρ n : ℝ) : EReal) *
          ENNReal.log (((n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-c₁ * (n + 1 : ℝ) ^ ρ)) +
            ENNReal.ofReal (Real.exp (-c₂ * (n + 1 : ℝ) ^ ρ)))) atTop :=
        limsup_le_limsup (hev_split.mono fun n hn ↦
          mul_le_mul_of_nonneg_left (ENNReal.log_monotone hn)
            (EReal.coe_nonneg.mpr (speedSeq ρ n).2))
    _ = max _ _ := limsup_mul_log_add (tendsto_speedSeq_zero hρ0) _ _
    _ ≤ max (-(c₁ : EReal)) (-(c₂ : EReal)) := max_le_max hterm1 hterm2
    _ = -((min c₁ c₂ : ℝ) : EReal) := by
        rw [← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_neg]
        rcases le_total c₁ c₂ with h | h
        · rw [min_eq_left h, max_eq_left (EReal.coe_le_coe_iff.mpr (neg_le_neg h))]
        · rw [min_eq_right h, max_eq_right (EReal.coe_le_coe_iff.mpr (neg_le_neg h))]

private lemma right_tail_limsup_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {ρ κ z : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hκ : 0 < κ) (hX_meas : ∀ k, Measurable (X k))
    (hX_nonneg : ∀ k ω, 0 ≤ X k ω) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hX_int : Integrable (X 0) P)
    (htail : Tendsto (fun t : ℝ ↦ t ^ (-ρ) * Real.log (P.real {ω | t ≤ X 0 ω}))
      atTop (nhds (-κ))) (hz : ∫ ω, X 0 ω ∂P < z) :
    limsup (fun n : ℕ ↦ ((speedSeq ρ n : ℝ) : EReal) *
      ENNReal.log (P {ω | z ≤ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω})) atTop ≤
      -((κ * (z - ∫ ω, X 0 ω ∂P) ^ ρ : ℝ) : EReal) := by
  let μ := ∫ ω, X 0 ω ∂P
  have hzμ : 0 < z - μ := sub_pos.mpr hz
  refine EReal.le_of_forall_lt_iff_le.1 fun w hw ↦ ?_
  have hw_real : -(κ * (z - μ) ^ ρ) < w := by
    rw [← EReal.coe_neg, EReal.coe_lt_coe_iff] at hw; exact hw
  let g : ℝ × ℝ → ℝ := fun p ↦ min ((κ - p.1) * ((1 - p.2) * (z - μ)) ^ ρ)
    ((κ - p.1) * (1 - p.2) ^ (ρ - 1) * (z - μ) ^ (ρ - 1) * (z - μ - (p.2 / 2 * (z - μ))))
  have hg_cont : ContinuousAt g (0, 0) :=
    ContinuousAt.inf ((continuousAt_const.sub continuousAt_fst).mul
      (ContinuousAt.rpow ((continuousAt_const.sub continuousAt_snd).mul continuousAt_const)
        continuousAt_const (Or.inl (by simp [hzμ.ne']))))
      ((((continuousAt_const.sub continuousAt_fst).mul
        (ContinuousAt.rpow (continuousAt_const.sub continuousAt_snd) continuousAt_const
          (Or.inl (by norm_num)))).mul continuousAt_const).mul
        (continuousAt_const.sub ((continuousAt_snd.div_const 2).mul continuousAt_const)))
  have hg0 : g (0, 0) = κ * (z - μ) ^ ρ := by
    dsimp only [g]
    simp only [sub_zero, zero_div, zero_mul, one_mul, Real.one_rpow, mul_one]
    have hpow : (z - μ) ^ (ρ - 1) * (z - μ) = (z - μ) ^ ρ := by
      nth_rw 2 [← Real.rpow_one (z - μ)]
      rw [← Real.rpow_add hzμ, sub_add_cancel]
    rw [mul_assoc, hpow, min_self]
  have htend_neg : Tendsto (fun p : ℝ × ℝ ↦ -g p) (𝓝 (0, 0)) (nhds (-(κ * (z - μ) ^ ρ))) :=
    (hg0 ▸ hg_cont.neg.tendsto)
  obtain ⟨r, hr_pos, hr_ball⟩ :=
    Metric.mem_nhds_iff.mp (htend_neg.eventually (Iio_mem_nhds hw_real))
  let t : ℝ := min (min (κ / 2) (1 / 2)) (r / 2)
  have ht_pos : 0 < t := by positivity
  have ht_mem : (t, t) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r := by
    have htr : dist t 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_pos)
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt htr htr
  exact (right_tail_limsup_le_eps hρ0 hρ1 hκ hX_meas hX_nonneg hindep hident hX_int htail hz
    ht_pos (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hκ))
    (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num))
    (mul_pos (half_pos ht_pos) hzμ)).trans
    (EReal.coe_le_coe_iff.mpr (hr_ball ht_mem).le)

private lemma ldp_upper_bound_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {ρ κ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hκ : 0 < κ) (hX_meas : ∀ k, Measurable (X k))
    (hX_nonneg : ∀ k ω, 0 ≤ X k ω) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hX_int : Integrable (X 0) P)
    (htail : Tendsto (fun t : ℝ ↦ t ^ (-ρ) * Real.log (P.real {ω | t ≤ X 0 ω}))
      atTop (nhds (-κ))) {F : Set ℝ} (hF : IsClosed F) (hμF : ∫ ω, X 0 ω ∂P ∉ F) :
    limsup (fun n : ℕ ↦ ((speedSeq ρ n : ℝ) : EReal) * ENNReal.log (P ((fun ω ↦
      ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω) ⁻¹' (F ∩ Ioi (∫ ω, X 0 ω ∂P)))))
      atTop ≤ -((⨅ x ∈ F ∩ Ioi (∫ ω, X 0 ω ∂P), rateFn (∫ ω, X 0 ω ∂P) ρ κ x : ℝ≥0∞) : EReal) := by
  generalize hμ_eq : ∫ ω, X 0 ω ∂P = μ at hμF ⊢
  let Fpos : Set ℝ := F ∩ Ioi μ
  by_cases hpos_ne : Fpos.Nonempty
  · let apos : ℝ := sInf Fpos
    have hb_pos : BddBelow Fpos := ⟨μ, fun _ hx ↦ hx.2.le⟩
    have hapos_ge : μ ≤ apos := le_csInf hpos_ne fun _ hx ↦ hx.2.le
    have hapos_mem_F : apos ∈ F :=
      hF.closure_eq ▸ closure_mono inter_subset_left (csInf_mem_closure hpos_ne hb_pos)
    have hapos_gt : μ < apos := lt_of_le_of_ne hapos_ge fun h_eq ↦ by
      rw [← h_eq] at hapos_mem_F; exact hμF hapos_mem_F
    have hinf_eq : (⨅ x ∈ Fpos, rateFn μ ρ κ x) = rateFn μ ρ κ apos :=
      le_antisymm (biInf_le (rateFn μ ρ κ) ⟨hapos_mem_F, hapos_gt⟩)
        (le_iInf₂ fun _ hx ↦ rateFn_mono hρ0 hκ hapos_ge (csInf_le hb_pos hx))
    have hrate_eq : (rateFn μ ρ κ apos : EReal) = ((κ * (apos - μ) ^ ρ : ℝ) : EReal) := by
      rw [rateFn_of_le hapos_ge, EReal.coe_ennreal_ofReal,
        max_eq_left (mul_nonneg hκ.le (Real.rpow_nonneg (sub_nonneg.mpr hapos_ge) ρ))]
    rw [hinf_eq, hrate_eq]
    have hmono : ∀ n : ℕ, P ((fun ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω) ⁻¹'
        Fpos) ≤ P {ω | apos ≤ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω} :=
      fun n ↦ measure_mono fun _ hω ↦ csInf_le hb_pos hω
    refine (limsup_le_limsup (Eventually.of_forall fun n ↦
      mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hmono n))
        (EReal.coe_nonneg.mpr (speedSeq ρ n).2))).trans ?_
    simpa [hμ_eq] using right_tail_limsup_le hρ0 hρ1 hκ hX_meas hX_nonneg hindep hident hX_int
      htail (hμ_eq ▸ hapos_gt)
  · have hFpos_eq : F ∩ Ioi μ = ∅ := not_nonempty_iff_eq_empty.mp hpos_ne
    rw [hFpos_eq]
    have heq (n : ℕ) : ((speedSeq ρ n : ℝ) : EReal) * ENNReal.log (P ∅) = ⊥ := by
      rw [measure_empty, ENNReal.log_zero]
      exact EReal.mul_bot_of_pos (EReal.coe_pos.mpr (NNReal.coe_pos.mpr
        (inv_pos.mpr (Real.rpow_pos_of_pos (by positivity) ρ))))
    simp_rw [preimage_empty, heq, limsup_const_bot]; exact bot_le

private lemma ldp_upper_bound_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {ρ : ℝ} (κ : ℝ)
    (hρ1 : ρ < 1) (hX_meas : ∀ k, Measurable (X k))
    (hX_nonneg : ∀ k ω, 0 ≤ X k ω) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hX_int : Integrable (X 0) P)
    {F : Set ℝ} (hF : IsClosed F) (hμF : ∫ ω, X 0 ω ∂P ∉ F) :
    limsup (fun n : ℕ ↦ ((speedSeq ρ n : ℝ) : EReal) * ENNReal.log (P ((fun ω ↦
      ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω) ⁻¹' (F ∩ Iio (∫ ω, X 0 ω ∂P)))))
      atTop ≤ -((⨅ x ∈ F ∩ Iio (∫ ω, X 0 ω ∂P), rateFn (∫ ω, X 0 ω ∂P) ρ κ x : ℝ≥0∞) : EReal) := by
  generalize hμ_eq : ∫ ω, X 0 ω ∂P = μ at hμF ⊢
  let Fneg : Set ℝ := F ∩ Iio μ
  by_cases hneg_ne : Fneg.Nonempty
  · let aneg : ℝ := sSup Fneg
    have hb_neg : BddAbove Fneg := ⟨μ, fun _ hx ↦ hx.2.le⟩
    have haneg_le : aneg ≤ μ := csSup_le hneg_ne fun _ hx ↦ hx.2.le
    have haneg_mem_F : aneg ∈ F :=
      hF.closure_eq ▸ closure_mono inter_subset_left (csSup_mem_closure hneg_ne hb_neg)
    have haneg_lt : aneg < μ := lt_of_le_of_ne haneg_le fun h_eq ↦ by
      rw [h_eq] at haneg_mem_F; exact hμF haneg_mem_F
    have hmono : ∀ n : ℕ, P ((fun ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω) ⁻¹'
        Fneg) ≤ P {ω | ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω ≤ aneg} :=
      fun n ↦ measure_mono fun _ hω ↦ le_csSup hb_neg hω
    have hle_bot := (limsup_le_limsup (Eventually.of_forall fun n ↦
      mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hmono n))
        (EReal.coe_nonneg.mpr (speedSeq ρ n).2))).trans_eq
      (limsup_left_tail_eq_bot hρ1 hX_meas hX_nonneg hindep hident hX_int (hμ_eq ▸ haneg_lt))
    exact hle_bot.trans bot_le
  · have hFneg_eq : F ∩ Iio μ = ∅ := not_nonempty_iff_eq_empty.mp hneg_ne
    rw [hFneg_eq]
    have heq (n : ℕ) : ((speedSeq ρ n : ℝ) : EReal) * ENNReal.log (P ∅) = ⊥ := by
      rw [measure_empty, ENNReal.log_zero]
      exact EReal.mul_bot_of_pos (EReal.coe_pos.mpr (NNReal.coe_pos.mpr
        (inv_pos.mpr (Real.rpow_pos_of_pos (by positivity) ρ))))
    simp_rw [preimage_empty, heq, limsup_const_bot]; exact bot_le

private lemma ldp_upper_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {ρ κ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hκ : 0 < κ) (hX_meas : ∀ k, Measurable (X k))
    (hX_nonneg : ∀ k ω, 0 ≤ X k ω) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hX_int : Integrable (X 0) P)
    (htail : Tendsto (fun t : ℝ ↦ t ^ (-ρ) * Real.log (P.real {ω | t ≤ X 0 ω}))
      atTop (nhds (-κ))) {F : Set ℝ} (hF : IsClosed F) :
    limsup (fun n : ℕ ↦ ((speedSeq ρ n : ℝ) : EReal) *
      ENNReal.log ((P.map (fun ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω)) F))
      atTop ≤ -((⨅ x ∈ F, rateFn (∫ ω, X 0 ω ∂P) ρ κ x : ℝ≥0∞) : EReal) := by
  let S : ℕ → Ω → ℝ := fun n ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω
  have hmap_apply (n : ℕ) : (P.map (S n)) F = P (S n ⁻¹' F) :=
    Measure.map_apply_of_aemeasurable
      ((Finset.aemeasurable_fun_sum _ fun k _ ↦ (hX_meas k).aemeasurable).const_mul _)
      hF.measurableSet
  by_cases hμF : ∫ ω, X 0 ω ∂P ∈ F
  · have hinf0 : (⨅ x ∈ F, rateFn (∫ ω, X 0 ω ∂P) ρ κ x) = 0 :=
      le_antisymm ((biInf_le (rateFn (∫ ω, X 0 ω ∂P) ρ κ) hμF).trans_eq
        (by simp [rateFn, Real.zero_rpow hρ0.ne'])) bot_le
    rw [hinf0, EReal.coe_ennreal_zero, neg_zero]
    exact limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦
      mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.mpr (speedSeq ρ n).2)
        (ENNReal.log_le_zero_iff.mpr (hmap_apply n ▸ prob_le_one)))
  have hbound_pos := ldp_upper_bound_pos hρ0 hρ1 hκ hX_meas hX_nonneg hindep hident hX_int htail
    hF hμF
  have hbound_neg := ldp_upper_bound_neg κ hρ1 hX_meas hX_nonneg hindep hident hX_int hF hμF
  generalize ∫ ω, X 0 ω ∂P = μ at hμF hbound_pos hbound_neg ⊢
  let Fneg : Set ℝ := F ∩ Iio μ
  let Fpos : Set ℝ := F ∩ Ioi μ
  have hF_union : F = Fneg ∪ Fpos := by
    ext x; simp only [Fneg, Fpos, mem_union, mem_inter_iff, mem_Iio, mem_Ioi]
    exact ⟨fun hx ↦ (lt_trichotomy x μ).elim (fun h ↦ Or.inl ⟨hx, h⟩)
      (·.elim (fun h ↦ (hμF (h ▸ hx)).elim) fun h ↦ Or.inr ⟨hx, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  calc limsup (fun n : ℕ ↦ ((speedSeq ρ n : ℝ) : EReal) * ENNReal.log ((P.map (S n)) F)) atTop
      = limsup (fun n : ℕ ↦ ((speedSeq ρ n : ℝ) : EReal) * ENNReal.log (P (S n ⁻¹' F))) atTop := by
        simp_rw [hmap_apply]
    _ ≤ limsup (fun n : ℕ ↦ ((speedSeq ρ n : ℝ) : EReal) *
          ENNReal.log (P (S n ⁻¹' Fneg) + P (S n ⁻¹' Fpos))) atTop :=
        limsup_le_limsup (Eventually.of_forall fun n ↦ mul_le_mul_of_nonneg_left
          (ENNReal.log_monotone (by rw [hF_union, preimage_union]; exact measure_union_le _ _))
          (EReal.coe_nonneg.mpr (speedSeq ρ n).2))
    _ = max _ _ := limsup_mul_log_add (tendsto_speedSeq_zero hρ0) _ _
    _ ≤ max (-((⨅ x ∈ Fneg, rateFn μ ρ κ x : ℝ≥0∞) : EReal))
            (-((⨅ x ∈ Fpos, rateFn μ ρ κ x : ℝ≥0∞) : EReal)) := max_le_max hbound_neg hbound_pos
    _ ≤ -((⨅ x ∈ F, rateFn μ ρ κ x : ℝ≥0∞) : EReal) := max_le
        (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
          (biInf_mono (hF_union ▸ subset_union_left))))
        (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
          (biInf_mono (hF_union ▸ subset_union_right))))

end RightTail

section LowerBound

private lemma chebyshev_mean_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX_l2 : MemLp (X 0) 2 P) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤ |((n + 1 : ℝ))⁻¹ *
      ∑ k ∈ Finset.range (n + 1), X k ω - ∫ ω', X 0 ω' ∂P|}) atTop (nhds 0) := by
  let μ := ∫ ω', X 0 ω' ∂P
  let S : ℕ → Ω → ℝ := fun n ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω
  have hX_l2k (k : ℕ) : MemLp (X k) 2 P := (hident k).memLp_iff.mpr hX_l2
  have hS_l2 (n : ℕ) : MemLp (S n) 2 P :=
    (memLp_finset_sum_real (Finset.range (n + 1)) fun k _ ↦ hX_l2k k).const_mul _
  have hS_int (n : ℕ) : ∫ ω, S n ω ∂P = μ := by
    have hsum : ∫ ω, ∑ k ∈ Finset.range (n + 1), X k ω ∂P = (n + 1 : ℝ) * μ := by
      rw [integral_finset_sum_real _ fun k _ ↦ (hX_l2k k).integrable one_le_two,
        Finset.sum_congr rfl fun k _ ↦ (hident k).integral_eq,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
    change ∫ ω, ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω ∂P = μ
    rw [integral_const_mul, hsum, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hS_var (n : ℕ) : variance (S n) P = variance (X 0) P / (n + 1 : ℝ) := by
    have hpair : (↑(Finset.range (n + 1)) : Set ℕ).Pairwise fun i j ↦ IndepFun (X i) (X j) P :=
      fun _ _ _ _ hij ↦ hindep.indepFun hij
    have hS_eq : S n = fun ω ↦ ((n + 1 : ℝ))⁻¹ * (∑ k ∈ Finset.range (n + 1), X k) ω := by
      ext ω; simp [S]
    rw [hS_eq, variance_const_mul, IndepFun.variance_sum (fun k _ ↦ hX_l2k k) hpair,
      Finset.sum_congr rfl fun k _ ↦ (hident k).variance_eq,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; field_simp [(by positivity : (n + 1 : ℝ) ≠ 0)]
  have hle (n : ℕ) :
      P.real {ω | δ ≤ |S n ω - μ|} ≤ (variance (X 0) P / (n + 1 : ℝ)) / δ ^ 2 := by
    have hcheb := meas_ge_le_variance_div_sq (hS_l2 n) hδ
    rw [hS_int n, hS_var n] at hcheb
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg (div_nonneg (variance_nonneg (X 0) P) (by positivity))
        (sq_nonneg _)))
  have htend_rhs : Tendsto (fun n : ℕ ↦ (variance (X 0) P / (n +
    1 : ℝ)) / δ ^ 2) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).div_const (δ ^ 2)
  exact squeeze_zero (fun _ ↦ measureReal_nonneg) hle htend_rhs

private lemma chebyshev_tail_sum_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX_l2 : MemLp (X 0) 2 P) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | (n + 1 : ℝ) * δ ≤
      |(∑ k ∈ Finset.Ico 1 (n + 1), X k ω) - (n : ℝ) * ∫ ω', X 0 ω' ∂P|}) atTop (nhds 0) := by
  let μ := ∫ ω', X 0 ω' ∂P
  let T : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.Ico 1 (n + 1), X k ω
  have hX_l2k (k : ℕ) : MemLp (X k) 2 P := (hident k).memLp_iff.mpr hX_l2
  have hT_l2 (n : ℕ) : MemLp (T n) 2 P :=
    memLp_finset_sum_real (Finset.Ico 1 (n + 1)) fun k _ ↦ hX_l2k k
  have hT_int (n : ℕ) : ∫ ω, T n ω ∂P = (n : ℝ) * μ := by
    rw [integral_finset_sum_real _ fun k _ ↦ (hX_l2k k).integrable one_le_two,
      Finset.sum_congr rfl fun k _ ↦ (hident k).integral_eq,
      Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul]
  have hT_var (n : ℕ) : variance (T n) P = (n : ℝ) * variance (X 0) P := by
    have hpair : (↑(Finset.Ico 1 (n + 1)) : Set ℕ).Pairwise fun i j ↦ IndepFun (X i) (X j) P :=
      fun _ _ _ _ hij ↦ hindep.indepFun hij
    have hT_eq : T n = ∑ k ∈ Finset.Ico 1 (n + 1), X k := by ext ω; simp [T]
    rw [hT_eq, IndepFun.variance_sum (fun k _ ↦ hX_l2k k) hpair,
      Finset.sum_congr rfl fun k _ ↦ (hident k).variance_eq,
      Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul]
  have hle (n : ℕ) :
      P.real {ω | (n + 1 : ℝ) * δ ≤ |T n ω - (n : ℝ) * μ|} ≤
        ((n : ℝ) * variance (X 0) P) / ((n + 1 : ℝ) * δ) ^ 2 := by
    have hcheb := meas_ge_le_variance_div_sq (hT_l2 n)
      (mul_pos (by positivity : (0 : ℝ) < n + 1) hδ)
    rw [hT_int n, hT_var n] at hcheb
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (Nat.cast_nonneg n) (variance_nonneg (X 0) P))
        (sq_nonneg _)))
  have htend_rhs :
      Tendsto (fun n : ℕ ↦ ((n : ℝ) * variance (X 0) P) / ((n +
        1 : ℝ) * δ) ^ 2) atTop (nhds 0) := by
    have h1 : ∀ n : ℕ, (n : ℝ) / (n + 1 : ℝ) ^ 2 ≤ ((n : ℝ) + 1)⁻¹ := fun n ↦ by
      rw [div_le_iff₀ (by positivity)]
      have hpos : (0 : ℝ) < n + 1 := by positivity
      nlinarith [inv_mul_cancel₀ hpos.ne']
    have hrat : Tendsto (fun n : ℕ ↦ (n : ℝ) / (n + 1 : ℝ) ^ 2) atTop (nhds 0) :=
      squeeze_zero (fun _ ↦ by positivity) h1
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have heq (n : ℕ) :
        ((n : ℝ) * variance (X 0) P) / ((n + 1 : ℝ) * δ) ^ 2 =
          (variance (X 0) P / δ ^ 2) * ((n : ℝ) / (n + 1 : ℝ) ^ 2) := by
      field_simp [hδ.ne']
    simpa [heq] using hrat.const_mul (variance (X 0) P / δ ^ 2)
  exact squeeze_zero (fun _ ↦ measureReal_nonneg) hle htend_rhs

private lemma indepFun_head_tail_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P) (n : ℕ) :
    IndepFun (X 0) (fun ω ↦ ∑ k ∈ Finset.Ico 1 (n + 1), X k ω) P := by
  have hfin := hindep.indepFun_finset {0} (Finset.Ico 1 (n + 1)) (by simp) hX_meas
  refine (hfin.comp (measurable_pi_apply ⟨0, Finset.mem_singleton_self 0⟩)
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)).congr
    (ae_of_all P fun _ ↦ rfl) (ae_of_all P fun ω ↦ ?_)
  exact Finset.sum_coe_sort (Finset.Ico 1 (n + 1)) (fun k ↦ X k ω)

private lemma ratio_tail_tendsto_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → ℝ} {ρ κ a b : ℝ} (hρ0 : 0 < ρ) (hκ : 0 < κ)
    (ha : 0 < a) (hab : a < b)
    (htail : Tendsto (fun t : ℝ ↦ t ^ (-ρ) * Real.log (P.real {ω | t ≤ X₀ ω}))
      atTop (nhds (-κ))) :
    Tendsto (fun n : ℕ ↦
      P.real {ω | (n + 1 : ℝ) * b ≤ X₀ ω} / P.real {ω | (n + 1 : ℝ) * a ≤ X₀ ω})
      atTop (nhds 0) := by
  have hpow_lt : a ^ ρ < b ^ ρ := Real.rpow_lt_rpow ha.le hab hρ0
  have hdiff_pos : 0 < κ * (b ^ ρ - a ^ ρ) := mul_pos hκ (sub_pos.mpr hpow_lt)
  have hsum_pos : 0 < a ^ ρ + b ^ ρ :=
    add_pos (Real.rpow_pos_of_pos ha ρ) (Real.rpow_pos_of_pos (ha.trans hab) ρ)
  let ε : ℝ := κ * (b ^ ρ - a ^ ρ) / (2 * (a ^ ρ + b ^ ρ))
  have hε_pos : 0 < ε := div_pos hdiff_pos (mul_pos two_pos hsum_pos)
  have hgap : 0 < (κ - ε) * b ^ ρ - (κ + ε) * a ^ ρ := by
    have hcalc : (κ - ε) * b ^ ρ - (κ + ε) * a ^ ρ = κ * (b ^ ρ - a ^ ρ) / 2 := by
      dsimp only [ε]; field_simp [hsum_pos.ne']; ring
    rw [hcalc]; exact half_pos hdiff_pos
  have htend_nat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  have hev_a := (htend_nat.atTop_mul_const ha).eventually
    (eventually_exp_le_prob_tail hκ (lt_add_of_pos_right κ hε_pos) htail)
  have hev_b := (htend_nat.atTop_mul_const (ha.trans hab)).eventually
    (eventually_prob_tail_le_exp hκ (sub_lt_self κ hε_pos) htail)
  have hle : ∀ᶠ n : ℕ in atTop,
      P.real {ω | (n + 1 : ℝ) * b ≤ X₀ ω} / P.real {ω | (n + 1 : ℝ) * a ≤ X₀ ω} ≤
        Real.exp (-((κ - ε) * b ^ ρ - (κ + ε) * a ^ ρ) * (n + 1 : ℝ) ^ ρ) := by
    filter_upwards [hev_a, hev_b] with n hna hnb
    rw [div_le_iff₀ (prob_tail_pos hκ htail _)]
    calc P.real {ω | (n + 1 : ℝ) * b ≤ X₀ ω}
        ≤ Real.exp (-(κ - ε) * ((n + 1 : ℝ) * b) ^ ρ) := hnb
      _ = Real.exp (-((κ - ε) * b ^ ρ - (κ + ε) * a ^ ρ) * (n + 1 : ℝ) ^ ρ) *
            Real.exp (-(κ + ε) * ((n + 1 : ℝ) * a) ^ ρ) := by
          rw [← Real.exp_add, Real.mul_rpow (by positivity) (ha.trans hab).le,
            Real.mul_rpow (by positivity) ha.le]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hna (Real.exp_pos _).le
  have htend_exp :
      Tendsto (fun n : ℕ ↦ Real.exp (-((κ - ε) * b ^ ρ - (κ + ε) * a ^ ρ) * (n + 1 : ℝ) ^ ρ))
        atTop (nhds 0) := by
    have h1 := ((tendsto_rpow_atTop hρ0).comp htend_nat).atTop_mul_const hgap
    exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).congr fun n ↦ by
      dsimp only [Function.comp_def]; congr 1; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_exp
    (Eventually.of_forall fun _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg) hle

private lemma ldp_lower_bound_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {ρ κ : ℝ}
    (hρ0 : 0 < ρ) (hκ : 0 < κ) (hX_meas : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX_l2 : MemLp (X 0) 2 P)
    (htail : Tendsto (fun t : ℝ ↦ t ^ (-ρ) * Real.log (P.real {ω | t ≤ X 0 ω}))
      atTop (nhds (-κ))) {G : Set ℝ} (hG : IsOpen G) {z : ℝ} (hzG : z ∈ G)
    (hz_gt : ∫ ω, X 0 ω ∂P < z) :
    -((κ * (z - ∫ ω, X 0 ω ∂P) ^ ρ : ℝ) : EReal) ≤
      liminf (fun n : ℕ ↦ ((speedSeq ρ n : ℝ) : EReal) *
        ENNReal.log ((P.map (fun ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω)) G))
        atTop := by
  let μ := ∫ ω, X 0 ω ∂P
  let S : ℕ → Ω → ℝ := fun n ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω
  have hmap_apply (n : ℕ) : (P.map (S n)) G = P (S n ⁻¹' G) :=
    Measure.map_apply_of_aemeasurable
      ((Finset.aemeasurable_fun_sum _ fun k _ ↦ (hX_meas k).aemeasurable).const_mul _)
      hG.measurableSet
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hG z hzG
  have hIoo_sub : Set.Ioo (z - δ) (z + δ) ⊆ G := fun x hx ↦ hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  let a : ℝ := z - μ
  let b : ℝ := z - μ + δ / 2
  have ha : 0 < a := sub_pos.mpr hz_gt
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have hev_ratio : ∀ᶠ n : ℕ in atTop,
      P.real {ω | (n + 1 : ℝ) * b ≤ X 0 ω} / P.real {ω | (n + 1 : ℝ) * a ≤ X 0 ω} ≤ 1 / 2 :=
    (ratio_tail_tendsto_zero hρ0 hκ ha (by dsimp only [a, b]; linarith) htail).eventually
      (Iic_mem_nhds (by norm_num))
  have hev_cheb : ∀ᶠ n : ℕ in atTop,
      P.real {ω | (n + 1 : ℝ) * (δ / 4) ≤
        |(∑ k ∈ Finset.Ico 1 (n + 1), X k ω) - (n : ℝ) * μ|} ≤ 1 / 2 :=
    (chebyshev_tail_sum_tendsto hindep hident hX_l2 (by linarith : 0 < δ / 4)).eventually
      (Iic_mem_nhds (by norm_num))
  have hev_N : ∀ᶠ n : ℕ in atTop, |μ| < (n + 1 : ℝ) * (δ / 4) :=
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
      (by linarith : 0 < δ / 4)).eventually (eventually_gt_atTop |μ|)
  have hev_prob : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((1 / 4 : ℝ) * P.real {ω | (n + 1 : ℝ) * a ≤ X 0 ω}) ≤ P (S n ⁻¹' G) := by
    filter_upwards [hev_ratio, hev_cheb, hev_N] with n hr hc hN
    let A : Set Ω := {ω | (n + 1 : ℝ) * a ≤ X 0 ω ∧ X 0 ω < (n + 1 : ℝ) * b}
    let B : Set Ω := {ω | (n + 1 : ℝ) * (μ - δ / 2) < ∑ k ∈ Finset.Ico 1 (n + 1), X k ω ∧
      ∑ k ∈ Finset.Ico 1 (n + 1), X k ω < (n + 1 : ℝ) * (μ + δ / 2)}
    have hAB_sub : A ∩ B ⊆ S n ⁻¹' G := by
      intro ω ⟨hA, hB⟩; refine hIoo_sub ?_
      have hn_pos : (0 : ℝ) < n + 1 := by positivity
      have hsum_split : ∑ k ∈ Finset.range (n + 1), X k ω =
          X 0 ω + ∑ k ∈ Finset.Ico 1 (n + 1), X k ω := by
        rw [← Nat.Ico_zero_eq_range]
        exact Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ n) (fun k ↦ X k ω)
      have hlow : (n + 1 : ℝ) * (z - δ) < ∑ k ∈ Finset.range (n + 1), X k ω := by
        rw [hsum_split]
        have h1 := add_lt_add_of_le_of_lt hA.1 hB.1
        have h2 : (n + 1 : ℝ) * (z - δ) < (n + 1 : ℝ) * (z - δ / 2) :=
          mul_lt_mul_of_pos_left (by linarith) hn_pos
        linarith [show (n + 1 : ℝ) * a + (n + 1 : ℝ) * (μ - δ / 2) =
          (n + 1 : ℝ) * (z - δ / 2) by dsimp only [a]; ring]
      have hhigh : ∑ k ∈ Finset.range (n + 1), X k ω < (n + 1 : ℝ) * (z + δ) := by
        rw [hsum_split]
        have h1 := add_lt_add hA.2 hB.2
        linarith [show (n + 1 : ℝ) * b + (n + 1 : ℝ) * (μ + δ / 2) =
          (n + 1 : ℝ) * (z + δ) by dsimp only [b]; ring]
      change S n ω ∈ Set.Ioo (z - δ) (z + δ)
      exact ⟨(lt_inv_mul_iff₀ hn_pos).mpr (by simpa [S] using hlow),
        (inv_mul_lt_iff₀ hn_pos).mpr (by simpa [S] using hhigh)⟩
    have hPA : (1 / 2 : ℝ) * P.real {ω | (n + 1 : ℝ) * a ≤ X 0 ω} ≤ P.real A := by
      have hdiff : A = {ω | (n + 1 : ℝ) * a ≤ X 0 ω} \ {ω | (n + 1 : ℝ) * b ≤ X 0 ω} := by
        ext ω; simp only [A, Set.mem_sdiff, mem_ofPred_eq, not_le]
      have hsub_ab : {ω | (n + 1 : ℝ) * b ≤ X 0 ω} ⊆ {ω | (n + 1 : ℝ) * a ≤ X 0 ω} :=
        fun _ hω ↦ (mul_le_mul_of_nonneg_left hab (by positivity)).trans hω
      rw [hdiff, measureReal_sdiff hsub_ab (hX_meas 0 measurableSet_Ici)]
      have hpb := (div_le_iff₀ (prob_tail_pos hκ htail _)).mp hr
      linarith
    have hPB : (1 / 2 : ℝ) ≤ P.real B := by
      let Tn : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.Ico 1 (n + 1), X k ω
      have hcomp_sub : Bᶜ ⊆ {ω | (n + 1 : ℝ) * (δ / 4) ≤ |Tn ω - (n : ℝ) * μ|} := by
        intro ω hω; rw [mem_compl_iff] at hω; rw [mem_ofPred_eq]
        by_contra hlt; push Not at hlt; apply hω
        have h1 : |Tn ω - (n + 1 : ℝ) * μ| < (n + 1 : ℝ) * (δ / 2) := by
          have htri : |Tn ω - (n + 1 : ℝ) * μ| ≤ |Tn ω - (n : ℝ) * μ| + |μ| := by
            rw [show Tn ω - (n + 1 : ℝ) * μ = (Tn ω - (n : ℝ) * μ) + (-μ) by ring]
            exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
          linarith [show (n + 1 : ℝ) * (δ / 4) + (n + 1 : ℝ) * (δ / 4) =
            (n + 1 : ℝ) * (δ / 2) by ring]
        rw [abs_lt] at h1; exact ⟨by linarith, by linarith⟩
      have hB_meas : MeasurableSet B := by
        have hmT : Measurable Tn := Finset.measurable_sum _ fun k _ ↦ hX_meas k
        exact (hmT measurableSet_Ioi).inter (hmT measurableSet_Iio)
      have hBc := (measureReal_mono hcomp_sub).trans hc
      rw [measureReal_compl hB_meas, probReal_univ] at hBc; linarith
    have hind : P (A ∩ B) = P A * P B := by
      have hA_eq : A = X 0 ⁻¹' Set.Ico ((n + 1 : ℝ) * a) ((n + 1 : ℝ) * b) := by ext ω; simp [A]
      have hB_eq : B = (fun ω ↦ ∑ k ∈ Finset.Ico 1 (n + 1), X k ω) ⁻¹'
          Set.Ioo ((n + 1 : ℝ) * (μ - δ / 2)) ((n + 1 : ℝ) * (μ + δ / 2)) := by ext ω; simp [B]
      rw [hA_eq, hB_eq]
      exact (indepFun_head_tail_sum hX_meas hindep n).measure_inter_preimage_eq_mul _ _
        measurableSet_Ico measurableSet_Ioo
    calc ENNReal.ofReal ((1 / 4 : ℝ) * P.real {ω | (n + 1 : ℝ) * a ≤ X 0 ω})
        = ENNReal.ofReal ((1 / 2 : ℝ) * P.real {ω | (n + 1 : ℝ) * a ≤ X 0 ω}) *
            ENNReal.ofReal (1 / 2 : ℝ) := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ ≤ ENNReal.ofReal (P.real A) * ENNReal.ofReal (P.real B) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hPA) (ENNReal.ofReal_le_ofReal hPB)
      _ = P (A ∩ B) := by rw [ofReal_measureReal P, ofReal_measureReal P, hind]
      _ ≤ P (S n ⁻¹' G) := measure_mono hAB_sub
  rw [← EReal.neg_le_neg_iff]
  refine EReal.le_of_forall_lt_iff_le.1 fun w hw ↦ ?_
  have hw_real : κ * (z - μ) ^ ρ < w := by
    rw [neg_neg, EReal.coe_lt_coe_iff] at hw; exact hw
  rw [EReal.neg_le, ← EReal.coe_neg]
  let η : ℝ := (w - κ * (z - μ) ^ ρ) / (2 * a ^ ρ)
  have hη : 0 < η := div_pos (by linarith) (mul_pos two_pos (Real.rpow_pos_of_pos ha ρ))
  have hev_tail_a := ((tendsto_natCast_atTop_atTop.atTop_add
    (tendsto_const_nhds (x := (1 : ℝ)))).atTop_mul_const ha).eventually
    (eventually_exp_le_prob_tail hκ (by linarith : κ < κ + η) htail)
  have hev_bound : ∀ᶠ n : ℕ in atTop,
      ((((n + 1 : ℝ) ^ ρ)⁻¹ * Real.log (1 / 4) - (κ + η) * a ^ ρ : ℝ) : EReal) ≤
        ((speedSeq ρ n : ℝ) : EReal) * ENNReal.log ((P.map (S n)) G) := by
    filter_upwards [hev_prob, hev_tail_a] with n hpn hta
    rw [hmap_apply n]
    have h1 : ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-(κ + η) * ((n + 1 : ℝ) * a) ^ ρ)) ≤
        P (S n ⁻¹' G) :=
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hta (by norm_num))).trans hpn
    have hlog := ENNReal.log_monotone h1
    rw [log_ofReal_of_pos (mul_pos (by norm_num) (Real.exp_pos _)),
      Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlog (EReal.coe_nonneg.mpr (speedSeq ρ n).2))
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff, coe_speedSeq,
      Real.mul_rpow (by positivity) ha.le]
    have hpow_ne : (n + 1 : ℝ) ^ ρ ≠ 0 := by positivity
    field_simp [hpow_ne]; ring_nf; rfl
  have htend_lhs :
      Tendsto (fun n : ℕ ↦ ((((n + 1 : ℝ) ^ ρ)⁻¹ * Real.log (1 / 4) -
        (κ + η) * a ^ ρ : ℝ) : EReal)) atTop (nhds (-((κ + η) * a ^ ρ : ℝ) : EReal)) := by
    have hpow : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) ^ ρ)⁻¹ * Real.log (1 / 4)) atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hρ0).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).mul_const (Real.log (1 / 4))
    simpa using EReal.tendsto_coe.2 (hpow.sub_const ((κ + η) * a ^ ρ))
  have hgap_w : ((-w : ℝ) : EReal) ≤ (-((κ + η) * a ^ ρ : ℝ) : EReal) := by
    rw [← EReal.coe_neg, EReal.coe_le_coe_iff]
    have ha_ne : a ^ ρ ≠ 0 := (Real.rpow_pos_of_pos ha ρ).ne'
    have heq : (κ + η) * a ^ ρ = κ * a ^ ρ + (w - κ * a ^ ρ) / 2 := by
      dsimp only [η]; field_simp [ha_ne]; ring
    change -(w) ≤ -((κ + η) * a ^ ρ)
    dsimp only [a] at heq ⊢
    linarith
  exact hgap_w.trans (htend_lhs.liminf_eq ▸ liminf_le_liminf hev_bound)

private lemma ldp_lower_bound_point {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {ρ κ : ℝ}
    (hρ0 : 0 < ρ) (hκ : 0 < κ) (hX_meas : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX_l2 : MemLp (X 0) 2 P)
    (htail : Tendsto (fun t : ℝ ↦ t ^ (-ρ) * Real.log (P.real {ω | t ≤ X 0 ω}))
      atTop (nhds (-κ))) {G : Set ℝ} (hG : IsOpen G) {z : ℝ} (hzG : z ∈ G) :
    -(rateFn (∫ ω, X 0 ω ∂P) ρ κ z : EReal) ≤
      liminf (fun n : ℕ ↦ ((speedSeq ρ n : ℝ) : EReal) *
        ENNReal.log ((P.map (fun ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω)) G))
        atTop := by
  let μ := ∫ ω, X 0 ω ∂P
  let S : ℕ → Ω → ℝ := fun n ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω
  rcases lt_trichotomy z μ with hz_lt | rfl | hz_gt
  · have htop : rateFn μ ρ κ z = ∞ := by simp [rateFn, hz_lt.not_ge]
    rw [htop, EReal.coe_ennreal_top, EReal.neg_top]; exact bot_le
  · have hzero : rateFn μ ρ κ μ = 0 := by simp [rateFn, Real.zero_rpow hρ0.ne']
    rw [hzero, EReal.coe_ennreal_zero, neg_zero]
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hG μ hzG
    have hev_half : ∀ᶠ n in atTop, ENNReal.ofReal (1 / 2) ≤ P (S n ⁻¹' G) := by
      filter_upwards [(chebyshev_mean_tendsto hindep hident hX_l2 hδ).eventually
        (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
      have hball_sub : (S n ⁻¹' Metric.ball μ δ)ᶜ ⊆ {ω | δ ≤ |S n ω - μ|} := fun ω hω ↦ by
        simp only [mem_compl_iff, mem_preimage, Metric.mem_ball, Real.dist_eq,
          not_lt] at hω; exact hω
      have hprob_ball : 1 / 2 ≤ P.real (S n ⁻¹' Metric.ball μ δ) := by
        have h1 := (measureReal_mono hball_sub).trans hn.le
        rw [measureReal_compl (((Finset.measurable_sum _ fun k _ ↦ hX_meas k).const_mul _)
          Metric.isOpen_ball.measurableSet), probReal_univ] at h1
        linarith
      exact (ENNReal.ofReal_le_ofReal hprob_ball).trans
        (by rw [ofReal_measureReal P]; exact measure_mono (preimage_mono hball))
    have hlim_half :
        liminf (fun n : ℕ ↦ ((speedSeq ρ n : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (1 / 2)))
          atTop = 0 := by
      rw [log_ofReal_of_pos (by norm_num)]
      have ht : Tendsto (fun n : ℕ ↦
          ((speedSeq ρ n : ℝ) : EReal) * (Real.log (1 / 2 : ℝ) : EReal)) atTop (nhds 0) := by
        simpa [EReal.coe_mul] using EReal.tendsto_coe.2
          ((NNReal.tendsto_coe.2 (tendsto_speedSeq_zero hρ0)).mul_const (Real.log (1 / 2 : ℝ)))
      exact ht.liminf_eq
    rw [← hlim_half]
    refine liminf_le_liminf (hev_half.mono fun n hn ↦ ?_)
    rw [Measure.map_apply_of_aemeasurable ((Finset.aemeasurable_fun_sum _ fun k _ ↦
      (hX_meas k).aemeasurable).const_mul _) hG.measurableSet]
    exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone hn)
      (EReal.coe_nonneg.mpr (speedSeq ρ n).2)
  · have hrate_eq : (rateFn μ ρ κ z : EReal) = ((κ * (z - μ) ^ ρ : ℝ) : EReal) := by
      rw [rateFn_of_le hz_gt.le, EReal.coe_ennreal_ofReal,
        max_eq_left (mul_nonneg hκ.le (Real.rpow_nonneg (sub_nonneg.mpr hz_gt.le) ρ))]
    rw [hrate_eq]
    exact ldp_lower_bound_gt hρ0 hκ hX_meas hindep hident hX_l2 htail hG hzG hz_gt

private lemma ldp_lower_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {ρ κ : ℝ}
    (hρ0 : 0 < ρ) (hκ : 0 < κ) (hX_meas : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX_l2 : MemLp (X 0) 2 P)
    (htail : Tendsto (fun t : ℝ ↦ t ^ (-ρ) * Real.log (P.real {ω | t ≤ X 0 ω}))
      atTop (nhds (-κ))) {G : Set ℝ} (hG : IsOpen G) :
    -((⨅ z ∈ G, rateFn (∫ ω, X 0 ω ∂P) ρ κ z : ℝ≥0∞) : EReal) ≤
      liminf (fun n : ℕ ↦ ((speedSeq ρ n : ℝ) : EReal) *
        ENNReal.log ((P.map (fun ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω)) G))
        atTop := by
  rw [EReal.neg_le, EReal.coe_ennreal_iInf]
  refine le_iInf fun z ↦ ?_
  rw [EReal.coe_ennreal_iInf]
  exact le_iInf fun hzG ↦ EReal.neg_le.mp
    (ldp_lower_bound_point hρ0 hκ hX_meas hindep hident hX_l2 htail hG hzG)

end LowerBound

/-- **Cramér's theorem for stretched exponentials** (Lemma 2.4, `LemGRR`,
`20261026_distance.tex`, lines 454–474): for non-negative i.i.d.
random variables $(X_k)_{k \ge 0}$ satisfying
$\lim_{t \to \infty} t^{-\rho} \log \mathbb{P}(X_0 \ge t) = -\kappa$ with $\rho \in (0, 1)$ and
$\kappa > 0$, $X_0$ is integrable and the empirical means $\frac{1}{n + 1} \sum_{k=0}^n X_k$
satisfy a large deviation principle on $\mathbb{R}$ at speed $(n + 1)^\rho$ with good rate
function $I_X(z) = \kappa (z - \mathbb{E} X_0)^\rho$ for $z \ge \mathbb{E} X_0$ and $+\infty$
for $z < \mathbb{E} X_0$. -/
theorem cramer_ldp_stretched_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {ρ κ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hκ : 0 < κ)
    (hX_meas : ∀ k, Measurable (X k))
    (hX_nonneg : ∀ k ω, 0 ≤ X k ω)
    (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (htail : Tendsto (fun t : ℝ ↦ t ^ (-ρ) * Real.log (P.real {ω | t ≤ X 0 ω}))
      atTop (nhds (-κ))) :
    Integrable (X 0) P ∧
    HasLDP atTop (fun n : ℕ ↦ (⟨((n + 1 : ℝ) ^ ρ)⁻¹, by positivity⟩ : ℝ≥0))
      (fun n ↦ P.map (fun ω ↦ ((n + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω))
      (fun z : ℝ ↦ if ∫ ω, X 0 ω ∂P ≤ z
        then ENNReal.ofReal (κ * (z - ∫ ω, X 0 ω ∂P) ^ ρ) else ∞) ∧
    IsGoodRateFunction (fun z : ℝ ↦ if ∫ ω, X 0 ω ∂P ≤ z
      then ENNReal.ofReal (κ * (z - ∫ ω, X 0 ω ∂P) ^ ρ) else ∞) := by
  have hX_int := integrable_of_stretched_exp_tail hρ0 hκ (hX_meas 0) (hX_nonneg 0) htail
  have hX_l2 := memLp_two_of_stretched_exp_tail hρ0 hκ (hX_meas 0) (hX_nonneg 0) htail
  have hgood := isGoodRateFunction_rateFn (μ := ∫ ω, X 0 ω ∂P) hρ0 hκ
  refine ⟨hX_int, ⟨hgood.lowerSemicontinuous, fun G hG ↦ ?_, fun F hF ↦ ?_⟩, hgood⟩
  · exact ldp_lower_bound hρ0 hκ hX_meas hindep hident hX_l2 htail hG
  · exact ldp_upper_bound hρ0 hρ1 hκ hX_meas hX_nonneg hindep hident hX_int htail hF

end Papers.arxiv_2512_24367
