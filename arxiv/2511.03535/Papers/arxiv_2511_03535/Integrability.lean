module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, "Asymptotics of the maximum
   likelihood estimator of the location parameter of Pearson Type VII distribution",
   arXiv:2511.03535, https://arxiv.org/abs/2511.03535v2, DOI:
   https://doi.org/10.1007/s13171-026-00438-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Papers.arxiv_2511_03535.LossTailBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Polynomial Tail Bounds and Integrability of the Location MLE

Formalizes Section 6 and Theorem 1.5 (`thm:integrability`) of Okamura's paper on the location
maximum likelihood estimator of the Pearson Type VII distribution: the fundamental tail
decomposition (`eq:tail-fund`), one-sided and two-sided polynomial tail bounds with exponent
`-c_m' n`, `L^{c_m' n - 1}` integrability via the layer-cake representation, and eventual
square-integrability of `θhat_n - θ`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2511_03535

/-! ### 1. Private Helpers for Exponents, Symmetry, and Layer-Cake Integrability -/

section PrivateHelpers

private lemma cMPrime_pos {m : ℝ} (hm : 1 / 2 < m) : 0 < cMPrime m := by
  have h1 : 0 < lambdaMPrime m := by
    rw [lambdaMPrime_apply]; exact lt_min zero_lt_one (by linarith)
  have h2 : lambdaMPrime m ≤ 1 := by
    rw [lambdaMPrime_apply]; exact min_le_left _ _
  rw [cMPrime_apply]; nlinarith

private lemma cMPrime_lt_lambdaM {m : ℝ} (hm : 1 / 2 < m) : cMPrime m < lambdaM m := by
  have h1 : 0 < lambdaMPrime m := by
    rw [lambdaMPrime_apply]; exact lt_min zero_lt_one (by linarith)
  have h2 : lambdaMPrime m ≤ lambdaM m := by
    rw [lambdaMPrime_apply, lambdaM_apply, show (2 * m - 1) / 4 = (m - 1 / 2) / 2 by ring]
    exact min_le_right _ _
  rw [cMPrime_apply]; nlinarith

private def negEstimator (θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ) (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  -θhat n (fun i ↦ -x i)

private lemma pearsonVIIPDFReal_neg_zero {m : ℝ} (hm : 1 / 2 < m) (u : ℝ) :
    pearsonVIIPDFReal m 0 1 (-u) = pearsonVIIPDFReal m 0 1 u := by
  simp only [pearsonVIIPDFReal_of_pos hm zero_lt_one, sub_zero, div_one, neg_sq]

private lemma isLocationMLE_neg {m : ℝ} (hm : 1 / 2 < m) {n : ℕ} {θhat : (Fin n → ℝ) → ℝ}
    (h : IsLocationMLE m n θhat) :
    IsLocationMLE m n (fun x ↦ -θhat (fun i ↦ -x i)) := by
  rw [isLocationMLE_iff]
  have hneg : Measurable (fun (x : Fin n → ℝ) (i : Fin n) ↦ -x i) :=
    Measurable.of_eval fun i ↦ (measurable_pi_apply i : Measurable fun x : Fin n → ℝ ↦ x i).neg
  refine ⟨(h.measurable.comp hneg).neg, fun x t ↦ ?_⟩
  have hmax := h.max_likelihood (fun i ↦ -x i) (-t)
  have hL : ∏ i : Fin n, pearsonVIIPDFReal m 0 1 (x i - t) =
      ∏ i : Fin n, pearsonVIIPDFReal m 0 1 (-x i - -t) :=
    Finset.prod_congr rfl fun i _ ↦ by
      rw [show -x i - -t = -(x i - t) by ring, pearsonVIIPDFReal_neg_zero hm]
  have hR : ∏ i : Fin n, pearsonVIIPDFReal m 0 1 (-x i - θhat (fun i ↦ -x i)) =
      ∏ i : Fin n, pearsonVIIPDFReal m 0 1 (x i - -θhat (fun i ↦ -x i)) :=
    Finset.prod_congr rfl fun i _ ↦ by
      rw [show -x i - θhat (fun i ↦ -x i) = -(x i - -θhat (fun i ↦ -x i)) by ring,
        pearsonVIIPDFReal_neg_zero hm]
  rw [hL, ← hR]; exact hmax

private lemma isLocationMLEFamily_neg {m : ℝ} (hm : 1 / 2 < m)
    {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (h : IsLocationMLEFamily m θhat) :
    IsLocationMLEFamily m (negEstimator θhat) :=
  isLocationMLEFamily_iff.mpr fun n hn ↦ isLocationMLE_neg hm (isLocationMLEFamily_iff.mp h n hn)

private lemma mleEval_negEstimator {Ω : Type*} (θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ)
    (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    mleEval (negEstimator θhat) (fun i ω ↦ -X i ω) n ω = -mleEval θhat X n ω := by
  simp only [mleEval_apply, negEstimator, neg_neg]

private lemma map_neg_pearsonVIIMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℝ} {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) (i : ℕ) :
    P.map (fun ω ↦ -X i ω) = pearsonVIIMeasure m 0 1 := by
  change P.map (Neg.neg ∘ X i) = pearsonVIIMeasure m 0 1
  rw [← Measure.map_map measurable_neg (hX i), hlaw i, pearsonVIIMeasure_map_neg]

private lemma memLp_of_poly_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) {R p : ℝ}
    (hR : 1 ≤ R) (hp : 1 ≤ p)
    (htail : ∀ r ≥ R, P.real {ω | r < |Y ω|} ≤ r ^ (-(p + 1))) :
    MemLp Y (ENNReal.ofReal p) P := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
    ENNReal.ofReal_ne_top hY.aestronglyMeasurable, ENNReal.toReal_ofReal hp_pos.le]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  have h_eq : ∫⁻ ω, ‖Y ω‖ₑ ^ p ∂P = ∫⁻ ω, ENNReal.ofReal (|Y ω| ^ p) ∂P := by
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
  rw [h_eq, lintegral_rpow_eq_lintegral_meas_lt_mul P
    (Eventually.of_forall fun ω ↦ abs_nonneg (Y ω))
    (continuous_abs.measurable.comp hY).aemeasurable hp_pos]
  refine (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_).ne
  have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) R ∪ Ioi R := (Ioc_union_Ioi_eq_Ioi hR_pos.le).symm
  rw [hsplit]
  refine lt_of_le_of_lt (lintegral_union_le _ _ _) (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
  · have hbd : ∫⁻ t in Ioc (0 : ℝ) R, P {ω | t < |Y ω|} * ENNReal.ofReal (t ^ (p - 1)) ≤
        ∫⁻ _t in Ioc (0 : ℝ) R, ENNReal.ofReal (R ^ (p - 1)) := by
      refine setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall fun t ht ↦ ?_)
      have hprob : P {ω | t < |Y ω|} ≤ 1 := prob_le_one
      have hrpow : t ^ (p - 1) ≤ R ^ (p - 1) :=
        Real.rpow_le_rpow ht.1.le ht.2 (by linarith)
      calc P {ω | t < |Y ω|} * ENNReal.ofReal (t ^ (p - 1))
          ≤ 1 * ENNReal.ofReal (R ^ (p - 1)) :=
            mul_le_mul' hprob (ENNReal.ofReal_le_ofReal hrpow)
        _ = ENNReal.ofReal (R ^ (p - 1)) := one_mul _
    refine lt_of_le_of_lt hbd ?_
    rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  · have hbd : ∫⁻ t in Ioi R, P {ω | t < |Y ω|} * ENNReal.ofReal (t ^ (p - 1)) ≤
        ∫⁻ t in Ioi R, ENNReal.ofReal (t ^ (-(2 : ℝ))) := by
      refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun t ht ↦ ?_)
      have ht_pos : 0 < t := lt_trans hR_pos ht
      have hP : P {ω | t < |Y ω|} ≤ ENNReal.ofReal (t ^ (-(p + 1))) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
        exact ENNReal.ofReal_le_ofReal (htail t ht.le)
      calc P {ω | t < |Y ω|} * ENNReal.ofReal (t ^ (p - 1))
          ≤ ENNReal.ofReal (t ^ (-(p + 1))) * ENNReal.ofReal (t ^ (p - 1)) :=
            mul_le_mul' hP le_rfl
        _ = ENNReal.ofReal (t ^ (-(p + 1)) * t ^ (p - 1)) :=
            (ENNReal.ofReal_mul (Real.rpow_nonneg ht_pos.le _)).symm
        _ = ENNReal.ofReal (t ^ (-(2 : ℝ))) := by
            rw [← Real.rpow_add ht_pos]; congr 2; ring
    refine lt_of_le_of_lt hbd ?_
    have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-(2 : ℝ))) (Ioi R) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num : (-(2 : ℝ)) < -1) hR_pos
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        Real.rpow_nonneg (lt_trans hR_pos ht).le _)]
    exact ENNReal.ofReal_lt_top

end PrivateHelpers

/-! ### 2. Fundamental Tail Decomposition and Polynomial Tail Bounds -/

section TailBounds

/-- Fundamental upper-tail decomposition for the location MLE (equation `eq:tail-fund`). -/
theorem prob_mle_gt_le_inf_add_zero {m : ℝ} (hm : 1 / 2 < m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℕ → Ω → ℝ} {θhat : ∀ k : ℕ, (Fin k → ℝ) → ℝ}
    {n : ℕ} (hn : 1 ≤ n) (hMLE : IsLocationMLE m n (θhat n))
    (r δ : ℝ) :
    P.real {ω | r < mleEval θhat X n ω} ≤
      P.real {ω | ∃ t : ℝ, r ≤ t ∧ empNegLogLik X n t ω < expectedLoss m 0 + δ} +
        P.real {ω | expectedLoss m 0 + δ ≤ empNegLogLik X n 0 ω} := by
  let A : Set Ω := {ω | ∃ t : ℝ, r ≤ t ∧ empNegLogLik X n t ω < expectedLoss m 0 + δ}
  let B : Set Ω := {ω | expectedLoss m 0 + δ ≤ empNegLogLik X n 0 ω}
  have hsub : {ω | r < mleEval θhat X n ω} ⊆ A ∪ B := by
    intro ω hω
    change r < mleEval θhat X n ω at hω
    by_cases h0 : expectedLoss m 0 + δ ≤ empNegLogLik X n 0 ω
    · exact Or.inr h0
    · push Not at h0
      have hmin := (mem_frechetMeanSet_iff.mp (mleEval_mem_frechetMeanSet hm hn hMLE X ω)) 0
      exact Or.inl ⟨mleEval θhat X n ω, hω.le, lt_of_le_of_lt hmin h0⟩
  exact (measureReal_mono hsub).trans (measureReal_union_le A B)

/-- One-sided upper polynomial tail bound for the location MLE at `θ = 0`. -/
theorem mle_tail_poly_bound_pos.{u} {m : ℝ} (hm : 1 / 2 < m) :
    ∃ r_m > 0, ∃ N_m : ℕ, 1 ≤ N_m ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : ℕ → Ω → ℝ} {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ},
        IsLocationMLEFamily m θhat → (∀ i, Measurable (X i)) → iIndepFun X P →
        (∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) →
        ∀ r ≥ r_m, ∀ n ≥ N_m,
          P.real {ω | r < mleEval θhat X n ω} ≤ (1 / 2) * r ^ (-(cMPrime m * (n : ℝ))) := by
  obtain ⟨r₄, _, N₁, hN₁, hr₄⟩ := empNegLogLik_inf_poly_tail_sharp.{u} hm
  obtain ⟨r₅, _, hr₅⟩ := empNegLogLik_zero_poly_tail_quarter.{u} hm
  have hc'_lt : cMPrime m < lambdaM m := cMPrime_lt_lambdaM hm
  let r_m : ℝ := max (max r₄ r₅) 1
  have hr_m_ge1 : 1 ≤ r_m := le_max_right _ _
  refine ⟨r_m, lt_of_lt_of_le zero_lt_one hr_m_ge1, N₁, hN₁,
    fun {Ω} _ {P} _ {X} {θhat} hMLE hX hInd hlaw r hr n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := hN₁.trans hn
  have hr1 : 1 ≤ r := hr_m_ge1.trans hr
  have hr_r₄ : r₄ ≤ r := ((le_max_left r₄ r₅).trans (le_max_left _ _)).trans hr
  have hr_r₅ : r₅ ≤ r := ((le_max_right r₄ r₅).trans (le_max_left _ _)).trans hr
  have hdecomp := prob_mle_gt_le_inf_add_zero (P := P) (X := X) hm hn1
    (isLocationMLEFamily_iff.mp hMLE n hn1) r (deltaM m r)
  have h1 := hr₄ hX hInd hlaw hr_r₄ n hn
  have h2 := hr₅ hX hInd hlaw hr_r₅ n hn1
  have hexp1 : r ^ (-(n : ℝ) * lambdaM m) ≤ r ^ (-(cMPrime m * (n : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le hr1 (by
      have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith)
  have hexp2 : r ^ (-(n : ℝ) * cMPrime m) = r ^ (-(cMPrime m * (n : ℝ))) := by
    congr 1; ring
  linarith

/-- One-sided lower polynomial tail bound for the location MLE at `θ = 0`, by symmetry. -/
theorem mle_tail_poly_bound_neg.{u} {m : ℝ} (hm : 1 / 2 < m) :
    ∃ r_m > 0, ∃ N_m : ℕ, 1 ≤ N_m ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : ℕ → Ω → ℝ} {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ},
        IsLocationMLEFamily m θhat → (∀ i, Measurable (X i)) → iIndepFun X P →
        (∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) →
        ∀ r ≥ r_m, ∀ n ≥ N_m,
          P.real {ω | mleEval θhat X n ω < -r} ≤ (1 / 2) * r ^ (-(cMPrime m * (n : ℝ))) := by
  obtain ⟨r_m, hr_pos, N_m, hN_m, hpos⟩ := mle_tail_poly_bound_pos.{u} hm
  refine ⟨r_m, hr_pos, N_m, hN_m,
    fun {Ω} _ {P} _ {X} {θhat} hMLE hX hInd hlaw r hr n hn ↦ ?_⟩
  have hset : {ω | mleEval θhat X n ω < -r} =
      {ω | r < mleEval (negEstimator θhat) (fun i ω ↦ -X i ω) n ω} := by
    ext ω
    simp only [mem_ofPred_eq, mleEval_negEstimator]
    exact lt_neg
  rw [hset]
  exact hpos (isLocationMLEFamily_neg hm hMLE) (fun i ↦ (hX i).neg)
    (hInd.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg))
    (map_neg_pearsonVIIMeasure hX hlaw) r hr n hn

end TailBounds

/-! ### 3. Theorem 1.5 (Integrability) and Eventual Square-Integrability -/

section Integrability

/-- Polynomial two-sided tail bound and `L^{c_m' n - 1}` integrability for the location MLE of
`PVII_m(θ, 1)`, with constants `r_m, N_m` depending only on `m` (`thm:integrability`). -/
theorem mle_integrability.{u} {m : ℝ} (hm : 1 / 2 < m) :
    ∃ r_m > 0, ∃ N_m : ℕ, 1 ≤ N_m ∧ 1 ≤ cMPrime m * (N_m : ℝ) - 1 ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (θ : ℝ) {X : ℕ → Ω → ℝ} {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ},
        IsLocationMLEFamily m θhat → (∀ i, Measurable (X i)) → iIndepFun X P →
        (∀ i, P.map (X i) = pearsonVIIMeasure m θ 1) →
        (∀ r ≥ r_m, ∀ n ≥ N_m,
          P.real {ω | r < |mleEval θhat X n ω - θ|} ≤ r ^ (-(cMPrime m * (n : ℝ)))) ∧
        (∀ n ≥ N_m,
          MemLp (mleEval θhat X n) (ENNReal.ofReal (cMPrime m * (n : ℝ) - 1)) P) := by
  obtain ⟨r₀, _, N₀, hN₀, hpos⟩ := mle_tail_poly_bound_pos.{u} hm
  have hc'_pos : 0 < cMPrime m := cMPrime_pos hm
  let r_m : ℝ := max r₀ 1
  let N_m : ℕ := max N₀ (Nat.ceil (2 / cMPrime m))
  have hr_m_ge1 : 1 ≤ r_m := le_max_right _ _
  have hN_m_ge1 : 1 ≤ N_m := hN₀.trans (le_max_left _ _)
  have hN_m_exp : 1 ≤ cMPrime m * (N_m : ℝ) - 1 := by
    have hceil : 2 / cMPrime m ≤ (N_m : ℝ) :=
      (Nat.le_ceil (2 / cMPrime m)).trans (by exact_mod_cast le_max_right N₀ _)
    have hmul := (div_le_iff₀ hc'_pos).mp hceil
    linarith
  refine ⟨r_m, lt_of_lt_of_le zero_lt_one hr_m_ge1, N_m, hN_m_ge1, hN_m_exp,
    fun {Ω} _ {P} _ θ {X} {θhat} hMLE hX hInd hlaw ↦ ?_⟩
  let Y : ℕ → Ω → ℝ := fun i ω ↦ X i ω - θ
  let θhat' : ∀ n : ℕ, (Fin n → ℝ) → ℝ := shiftEstimator θ θhat
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ (hX i).sub_const θ
  have hY_ind : iIndepFun Y P := iIndepFun_sub_const hInd θ
  have hY_law : ∀ i, P.map (Y i) = pearsonVIIMeasure m 0 1 :=
    hasLaw_sub_of_pearsonVIIMeasure hX hlaw
  have hMLE' : IsLocationMLEFamily m θhat' := isLocationMLEFamily_shift hMLE
  have htail : ∀ r ≥ r_m, ∀ n ≥ N_m,
      P.real {ω | r < |mleEval θhat X n ω - θ|} ≤ r ^ (-(cMPrime m * (n : ℝ))) := by
    intro r hr n hn
    have hr₀ : r₀ ≤ r := (le_max_left r₀ 1).trans hr
    have hn₀ : N₀ ≤ n := (le_max_left N₀ _).trans hn
    have hsub : {ω | r < |mleEval θhat X n ω - θ|} ⊆
        {ω | r < mleEval θhat' Y n ω} ∪
          {ω | r < mleEval (negEstimator θhat') (fun i ω ↦ -Y i ω) n ω} := by
      intro ω hω
      change r < |mleEval θhat X n ω - θ| at hω
      rw [← mleEval_shiftEstimator θ θhat X n ω] at hω
      rcases lt_abs.mp hω with hlt | hlt
      · exact Or.inl hlt
      · refine Or.inr ?_
        change r < mleEval (negEstimator θhat') (fun i ω ↦ -Y i ω) n ω
        rw [mleEval_negEstimator]; exact hlt
    have h1 := hpos hMLE' hY_meas hY_ind hY_law r hr₀ n hn₀
    have h2 := hpos (X := fun i ω ↦ -Y i ω) (isLocationMLEFamily_neg hm hMLE')
      (fun i ↦ (hY_meas i).neg)
      (hY_ind.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg))
      (map_neg_pearsonVIIMeasure hY_meas hY_law) r hr₀ n hn₀
    have hu : P.real {ω | r < |mleEval θhat X n ω - θ|} ≤
        P.real {ω | r < mleEval θhat' Y n ω} +
          P.real {ω | r < mleEval (negEstimator θhat') (fun i ω ↦ -Y i ω) n ω} :=
      (measureReal_mono hsub).trans (measureReal_union_le _ _)
    linarith
  refine ⟨htail, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := hN_m_ge1.trans hn
  have hp : 1 ≤ cMPrime m * (n : ℝ) - 1 := by
    have hle : (N_m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hdiff_meas : Measurable (fun ω ↦ mleEval θhat X n ω - θ) :=
    (measurable_mleEval (isLocationMLEFamily_iff.mp hMLE n hn1).measurable hX).sub_const θ
  have hmem_diff :
      MemLp (fun ω ↦ mleEval θhat X n ω - θ) (ENNReal.ofReal (cMPrime m * (n : ℝ) - 1)) P :=
    memLp_of_poly_tail hdiff_meas hr_m_ge1 hp fun r hr ↦ by
      rw [show -(cMPrime m * (n : ℝ) - 1 + 1) = -(cMPrime m * (n : ℝ)) by ring]
      exact htail r hr n hn
  have hadd := hmem_diff.add (memLp_const θ)
  have heq : (fun ω ↦ mleEval θhat X n ω - θ) + (fun _ ↦ θ) = mleEval θhat X n :=
    funext fun ω ↦ sub_add_cancel _ _
  rwa [heq] at hadd

/-- Eventual square-integrability of `θhat_n - θ` for the location MLE of `PVII_m(θ, 1)`. -/
theorem mle_integrable_sq_eventually.{u} {m : ℝ} (hm : 1 / 2 < m) :
    ∃ N_m : ℕ, 1 ≤ N_m ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (θ : ℝ) {X : ℕ → Ω → ℝ} {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ},
        IsLocationMLEFamily m θhat → (∀ i, Measurable (X i)) → iIndepFun X P →
        (∀ i, P.map (X i) = pearsonVIIMeasure m θ 1) →
        ∀ n ≥ N_m, Integrable (fun ω ↦ (mleEval θhat X n ω - θ) ^ 2) P := by
  obtain ⟨_, _, N₀, hN₀, _, hint⟩ := mle_integrability.{u} hm
  have hc'_pos : 0 < cMPrime m := cMPrime_pos hm
  let N_m : ℕ := max N₀ (Nat.ceil (3 / cMPrime m))
  refine ⟨N_m, hN₀.trans (le_max_left _ _),
    fun {Ω} _ {P} _ θ {X} {θhat} hMLE hX hInd hlaw n hn ↦ ?_⟩
  have hmem := (hint θ hMLE hX hInd hlaw).2 n ((le_max_left N₀ _).trans hn)
  have h2_le : (2 : ℝ) ≤ cMPrime m * (n : ℝ) - 1 := by
    have hceil : 3 / cMPrime m ≤ (n : ℝ) :=
      (Nat.le_ceil (3 / cMPrime m)).trans (by exact_mod_cast (le_max_right N₀ _).trans hn)
    have hmul := (div_le_iff₀ hc'_pos).mp hceil
    linarith
  have h2_enn : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (cMPrime m * (n : ℝ) - 1) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal h2_le
  have hmem2 : MemLp (mleEval θhat X n) 2 P := hmem.mono_exponent h2_enn
  exact (hmem2.sub (memLp_const θ)).integrable_sq

end Integrability

end Papers.arxiv_2511_03535

end
