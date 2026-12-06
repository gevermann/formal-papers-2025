module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urmisha Chatterjee, Karissa Huang,
   Ritabrata Karmakar, B. R. Vinay Kumar, Gábor Lugosi, Nandan Malhotra, Anirban Mandal, Maruf
   Alam Tarafdar, "Detecting weighted hidden cliques", arXiv:2506.21543v2 (draft 2026-05-28),
   https://arxiv.org/abs/2506.21543. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ChiSqMoments
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2506_21543.Model
public import Papers.arxiv_2506_21543.RiskAndLikelihood

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Moments.Variance

/-!
# Information-Theoretic Detection Limits Under Absolute Continuity

This module formalizes the logarithmic upper and lower information-theoretic thresholds for
detecting a weighted hidden clique under complete knowledge of the edge-weight distributions `P`
and `Q`.

For `Q ≪ P` with finite Pearson `χ²`-divergence `chiSqDiv Q P ≠ ∞` and `P ≠ Q`, the likelihood
scan test `likelihoodScanTest` vanishes in risk whenever `(2 + ε) * log n / KL(Q ‖ P) ≤ k n` and
`k n ≤ n`. Combining the scan-test regime with Hoeffding's inequality on a separating event shows
that for every `P ≠ Q`, logarithmic clique size `k n ≥ c * log n` suffices for vanishing optimal
risk. On the converse side, evaluating the exact second moment of the likelihood ratio under
`nullMeasure n P` yields the Bollobás-type threshold below which `E₀[L(X)²] → 1` and the optimal
risk converges to `1`.

## Main declarations

- **Likelihood scan test and upper bound**:
  `likelihoodScanTest`, `likelihoodScanTest_def`, `likelihoodScanTest_eq_true_iff`,
  `likelihoodScanTest_eq_false_iff`, `measurable_likelihoodScanTest`,
  `tendsto_testRisk_likelihoodScanTest`, `tendsto_testRisk_optimalTest_of_klDiv_ge`.
- **Universal logarithmic sufficiency**:
  `exists_pos_tendsto_testRisk_optimalTest_of_ne`.
- **Second moment and indistinguishability threshold**:
  `memLp_two_likelihoodRatio`, `secondMoment_likelihoodRatio_eq`,
  `one_sub_sqrt_secondMoment_sub_one_le_testRisk_optimalTest`, `tendsto_secondMoment_sub_one_zero`,
  `tendsto_testRisk_optimalTest_eq_one_of_le`, `tendsto_testRisk_optimalTest_eq_one_of_two_le_rho`.

## Source correspondence

From `arxiv_draft_May28_2026.tex` (`arXiv:2506.21543v2`,
draft 2026-05-28):

- Section 3.1 and Section 4.4 (Theorem 3.4(a), `arxiv_draft_May28_2026.tex:235-238,360-390`):
  `likelihoodScanTest`, `tendsto_testRisk_likelihoodScanTest`,
  `tendsto_testRisk_optimalTest_of_klDiv_ge`.
- Section 3.1 (Corollary 3.5, `arxiv_draft_May28_2026.tex:248-250`):
  `exists_pos_tendsto_testRisk_optimalTest_of_ne`.
- Section 3.1 and Section 4.4 (Theorem 3.4(b), `arxiv_draft_May28_2026.tex:239,395-420`):
  `memLp_two_likelihoodRatio`, `secondMoment_likelihoodRatio_eq`,
  `one_sub_sqrt_secondMoment_sub_one_le_testRisk_optimalTest`, `tendsto_secondMoment_sub_one_zero`,
  `tendsto_testRisk_optimalTest_eq_one_of_le`, `tendsto_testRisk_optimalTest_eq_one_of_two_le_rho`.

## Formalization Notes

In `arXiv:2506.21543v2` (`draft 2026-05-28`), Theorem 3.4(b) (`arxiv_draft_May28_2026.tex:239,418`)
writes the constant term `-1` (inherited from the `ρ = 2` classical Bollobás case) in place of
`+ 1 - 2 log_ρ 2`. When `1 < ρ < 2`, `+ 1 - 2 log_ρ 2 < -1`, so
`tendsto_testRisk_optimalTest_eq_one_of_le` uses the sharp `1 - 2 * Real.logb ρ 2` threshold valid
for all `ρ > 1`, while `tendsto_testRisk_optimalTest_eq_one_of_two_le_rho` recovers the literal
`-1` bound whenever `2 ≤ ρ`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2506_21543

/-! ### Private Helpers -/

private lemma measurable_bool_of_measurableSet {α : Type*} [MeasurableSpace α]
    {T : α → Bool} (hT : MeasurableSet {x : α | T x = true}) : Measurable T := by
  intro s _
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · rw [show T ⁻¹' s = Set.univ by ext x; cases h : T x <;> simp [h, ht, hf]]; simp
  · rw [show T ⁻¹' s = {x : α | T x = true} by ext x; cases h : T x <;> simp [h, ht, hf]]; exact hT
  · rw [show T ⁻¹' s = {x : α | T x = true}ᶜ by ext x; cases h : T x <;> simp [h, ht, hf]]
    exact hT.compl
  · rw [show T ⁻¹' s = ∅ by ext x; cases h : T x <;> simp [h, ht, hf]]; simp

private lemma testRisk_optimalTest_eq_zero_of_lt {n k : ℕ} {P Q : Measure ℝ}
    [IsProbabilityMeasure P] (hk : ¬ k ≤ n) :
    testRisk (nullMeasure n P) (altMeasure n k P Q)
      (optimalTest (nullMeasure n P) (altMeasure n k P Q)) = 0 := by
  have hcard : cliqueSubsets n k = ∅ := Finset.card_eq_zero.mp
    (by rw [card_cliqueSubsets, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)])
  have halt0 : altMeasure n k P Q = 0 := by rw [altMeasure_def, hcard]; simp
  have hae_false : ∀ᵐ x ∂(nullMeasure n P),
      optimalTest (nullMeasure n P) (altMeasure n k P Q) x = false := by
    filter_upwards [(nullMeasure n P).rnDeriv_self,
      Measure.rnDeriv_zero (nullMeasure n P)] with x hx1 hx0
    rw [optimalTest_eq_false_iff, halt0, add_zero, hx0, hx1]; exact zero_le_one
  have hzero : (nullMeasure n P)
      {x | optimalTest (nullMeasure n P) (altMeasure n k P Q) x = true} = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae_false)
    intro hf; change optimalTest (nullMeasure n P) (altMeasure n k P Q) x = true at hx
    exact Bool.false_ne_true (hf.symm.trans hx)
  rw [testRisk_def, measureReal_def, hzero, ENNReal.toReal_zero]; simp [halt0, measureReal_def]

private lemma testRisk_optimalTest_le_one {n : ℕ} (ℙ₀ ℙ₁ : Measure (Edge n → ℝ))
    [IsProbabilityMeasure ℙ₀] [IsProbabilityMeasure ℙ₁] :
    testRisk ℙ₀ ℙ₁ (optimalTest ℙ₀ ℙ₁) ≤ 1 := by
  refine (testRisk_optimalTest_le ℙ₀ ℙ₁ (T := fun _ ↦ false) measurable_const).trans_eq ?_
  rw [testRisk_def]; simp [probReal_univ]

private lemma measureReal_biUnion_finset_le {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (s : Finset ι) (f : ι → Set α) :
    μ.real (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, μ.real (f i) := by
  have hm := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top μ _)
    (measure_biUnion_finset_le s f)
  rwa [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top μ _), ← measureReal_def] at hm

private lemma altMeasure_real_le_of_forall {n k : ℕ} {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hk : k ≤ n) {s : Set (Edge n → ℝ)}
    {B : ℝ} (hS : ∀ S ∈ cliqueSubsets n k, (plantedMeasureGiven P Q S).real s ≤ B) :
    (altMeasure n k P Q).real s ≤ B := by
  rw [altMeasure_real_apply]
  have hchoose_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  calc (n.choose k : ℝ)⁻¹ * ∑ S ∈ cliqueSubsets n k, (plantedMeasureGiven P Q S).real s
      ≤ (n.choose k : ℝ)⁻¹ * ∑ _S ∈ cliqueSubsets n k, B := by gcongr with S hS'; exact hS S hS'
    _ = B := by rw [Finset.sum_const, card_cliqueSubsets, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hchoose_pos.ne', one_mul]

private lemma ae_edge_rnDeriv_ne_top (n : ℕ) {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ∀ᵐ x ∂(nullMeasure n P), ∀ e : Edge n, Q.rnDeriv P (x e) ≠ ⊤ := by
  rw [ae_all_iff]; intro e; rw [ae_iff]
  rw [show {x : Edge n → ℝ | ¬ Q.rnDeriv P (x e) ≠ ⊤} =
      (fun x : Edge n → ℝ ↦ x e) ⁻¹' {y | Q.rnDeriv P y = ⊤} by ext x; simp,
    ← Measure.map_apply (measurable_pi_apply e)
      (measurableSet_eq_fun (Measure.measurable_rnDeriv Q P) measurable_const),
    (hasLaw_eval_nullMeasure n P e).map_eq]
  simpa [ae_iff] using (Q.rnDeriv_lt_top P).mono fun _ h ↦ h.ne

private lemma prod_cliqueEdges_eq_fintype_prod {n : ℕ} (S : Finset (Fin n)) (g : ℝ → ℝ)
    (x : Edge n → ℝ) :
    ∏ e ∈ cliqueEdges S, g (x e) =
      ∏ e : Edge n, (if e ∈ cliqueEdges S then g (x e) else 1) := by
  have h1 : (∏ e ∈ cliqueEdges S, if e ∈ cliqueEdges S then g (x e) else 1) =
      ∏ e ∈ cliqueEdges S, g (x e) :=
    Finset.prod_congr rfl fun e he ↦ by simp only [he, ↓reduceIte]
  have h2 : (∏ e ∈ (cliqueEdges S)ᶜ, if e ∈ cliqueEdges S then g (x e) else 1) = 1 :=
    Finset.prod_eq_one fun e he ↦ by simp only [Finset.mem_compl.mp he, ↓reduceIte]
  rw [← Finset.prod_mul_prod_compl (cliqueEdges S), h1, h2, mul_one]

private lemma likelihoodRatio_toReal_ae_eq (n k : ℕ) {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P) :
    (fun x ↦ (likelihoodRatio n k P Q x).toReal) =ᵐ[nullMeasure n P]
      fun x ↦ (n.choose k : ℝ)⁻¹ *
        ∑ S ∈ cliqueSubsets n k, ∏ e ∈ cliqueEdges S, (Q.rnDeriv P (x e)).toReal := by
  filter_upwards [likelihoodRatio_ae_eq n k hQP, ae_edge_rnDeriv_ne_top n (Q := Q)] with
    x hxL hxtop
  rw [hxL, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.prod_ne_top fun e _ ↦ hxtop e)]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [ENNReal.toReal_prod]

private lemma choose_two_real {k : ℕ} (hk : 1 ≤ k) :
    (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  have hmul : (2 : ℝ) * (k.choose 2 : ℝ) = (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by rw [Nat.choose_two_right, Nat.mul_div_cancel'
      (Nat.even_mul_pred_self k).two_dvd] : 2 * k.choose 2 = k * (k - 1))
  rw [Nat.cast_sub hk, Nat.cast_one] at hmul; linarith

private lemma choose_mul_factorial_le_pow (n k : ℕ) : n.choose k * k.factorial ≤ n ^ k := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow n k

private lemma tendsto_of_const_mul_log_le {k : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hk : ∀ᶠ n : ℕ in atTop, c * Real.log n ≤ k n) : Tendsto k atTop atTop :=
  tendsto_natCast_atTop_iff.mp <| tendsto_atTop_mono' atTop hk
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc)

/-! ### Likelihood Scan Test and KL Detection Threshold -/

section LikelihoodScan

/-- Likelihood-ratio scan test rejecting the null hypothesis if and only if some `k`-vertex subset
`S ∈ cliqueSubsets n k` has product Radon--Nikodym derivative exceeding `n ^ k`. -/
noncomputable def likelihoodScanTest (n k : ℕ) (P Q : Measure ℝ) (x : Edge n → ℝ) : Bool := by
  classical
  exact decide (∃ S ∈ cliqueSubsets n k,
    (n : ℝ) ^ k < ∏ e ∈ cliqueEdges S, (Q.rnDeriv P (x e)).toReal)

/-- Unfolding identity for `likelihoodScanTest`. -/
theorem likelihoodScanTest_def (n k : ℕ) (P Q : Measure ℝ) (x : Edge n → ℝ) :
    likelihoodScanTest n k P Q x = by
      classical
      exact decide (∃ S ∈ cliqueSubsets n k,
        (n : ℝ) ^ k < ∏ e ∈ cliqueEdges S, (Q.rnDeriv P (x e)).toReal) := by
  rfl

/-- Characterization of rejection (`true`) by `likelihoodScanTest`. -/
@[simp]
theorem likelihoodScanTest_eq_true_iff (n k : ℕ) (P Q : Measure ℝ) (x : Edge n → ℝ) :
    likelihoodScanTest n k P Q x = true ↔
      ∃ S ∈ cliqueSubsets n k,
        (n : ℝ) ^ k < ∏ e ∈ cliqueEdges S, (Q.rnDeriv P (x e)).toReal := by
  classical
  rw [likelihoodScanTest_def, decide_eq_true_eq]

/-- Characterization of acceptance (`false`) by `likelihoodScanTest`. -/
@[simp]
theorem likelihoodScanTest_eq_false_iff (n k : ℕ) (P Q : Measure ℝ) (x : Edge n → ℝ) :
    likelihoodScanTest n k P Q x = false ↔
      ∀ S ∈ cliqueSubsets n k,
        ∏ e ∈ cliqueEdges S, (Q.rnDeriv P (x e)).toReal ≤ (n : ℝ) ^ k := by
  classical
  rw [likelihoodScanTest_def, decide_eq_false_iff_not]
  push Not
  rfl

/-- `likelihoodScanTest n k P Q` is measurable for all `n`, `k`, `P`, and `Q`. -/
theorem measurable_likelihoodScanTest (n k : ℕ) (P Q : Measure ℝ) :
    Measurable (likelihoodScanTest n k P Q) := by
  refine measurable_bool_of_measurableSet ?_
  have hset : {x : Edge n → ℝ | likelihoodScanTest n k P Q x = true} =
      ⋃ S ∈ cliqueSubsets n k,
        {x : Edge n → ℝ | (n : ℝ) ^ k < ∏ e ∈ cliqueEdges S, (Q.rnDeriv P (x e)).toReal} := by
    ext x; simp [likelihoodScanTest_eq_true_iff]
  rw [hset]
  refine Finset.measurableSet_biUnion _ fun S _ ↦ measurableSet_lt measurable_const ?_
  exact Finset.measurable_prod _ fun e _ ↦
    (Measure.measurable_rnDeriv Q P).ennreal_toReal.comp (measurable_pi_apply e)

private lemma real_mul_sq_log_le {u : ℝ} (hu : 0 ≤ u) :
    u * (Real.log u) ^ 2 ≤ 4 * (1 + u ^ 2) := by
  have hge_one : ∀ {v : ℝ}, 1 ≤ v → (Real.log v) ^ 2 ≤ 4 * v := fun {v} hv ↦ by
    have hv_pos : 0 < v := lt_of_lt_of_le zero_lt_one hv
    have hsqrt_ge : 1 ≤ √v := by simpa using Real.sqrt_le_sqrt hv
    have hlog_le : Real.log (√v) ≤ √v := by
      linarith [Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hsqrt_ge)]
    have hv_eq : Real.log v = 2 * Real.log (√v) := by
      conv_lhs => rw [← Real.sq_sqrt hv_pos.le, Real.log_pow, Nat.cast_ofNat]
    have hsq : (Real.log v) ^ 2 ≤ (2 * √v) ^ 2 := by
      rw [hv_eq]
      exact pow_le_pow_left₀ (mul_nonneg zero_le_two (Real.log_nonneg hsqrt_ge))
        (mul_le_mul_of_nonneg_left hlog_le zero_le_two) 2
    rw [mul_pow, Real.sq_sqrt hv_pos.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
    exact hsq
  rcases hu.eq_or_lt with rfl | hu_pos
  · norm_num
  · rcases le_or_gt 1 u with hu1 | hu1
    · calc u * (Real.log u) ^ 2 ≤ u * (4 * u) := mul_le_mul_of_nonneg_left (hge_one hu1) hu_pos.le
        _ = 4 * u ^ 2 := by ring
        _ ≤ 4 * (1 + u ^ 2) := by linarith
    · have hsq : (Real.log u) ^ 2 ≤ 4 * u⁻¹ := by
        simpa [Real.log_inv] using hge_one ((one_le_inv₀ hu_pos).mpr hu1.le)
      calc u * (Real.log u) ^ 2 ≤ u * (4 * u⁻¹) := mul_le_mul_of_nonneg_left hsq hu_pos.le
        _ = 4 := by field_simp [hu_pos.ne']
        _ ≤ 4 * (1 + u ^ 2) := by nlinarith [sq_nonneg u]

private lemma memLp_two_log_rnDeriv {P Q : Measure ℝ} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hQP : Q ≪ P) (hχ : chiSqDiv Q P ≠ ∞) :
    MemLp (fun y ↦ Real.log (Q.rnDeriv P y).toReal) 2 Q := by
  let r : ℝ → ℝ := fun y ↦ (Q.rnDeriv P y).toReal
  have hr_meas : Measurable r := (Measure.measurable_rnDeriv Q P).ennreal_toReal
  have hr_lp : MemLp r 2 P := memLp_two_rnDeriv_of_chiSqDiv_ne_top hχ
  have hdom_int : Integrable (fun y ↦ 4 * (1 + r y ^ 2)) P :=
    ((integrable_const (1 : ℝ)).add hr_lp.integrable_sq).const_mul 4
  have hmul_int : Integrable (fun y ↦ r y * (Real.log (r y)) ^ 2) P := by
    refine hdom_int.mono' (hr_meas.mul (hr_meas.log.pow_const 2)).aestronglyMeasurable ?_
    filter_upwards with y
    have hr_nn : 0 ≤ r y := ENNReal.toReal_nonneg
    rw [Real.norm_of_nonneg (mul_nonneg hr_nn (sq_nonneg _))]
    exact real_mul_sq_log_le hr_nn
  exact (memLp_two_iff_integrable_sq hr_meas.log.aestronglyMeasurable).mpr
    ((integrable_toReal_rnDeriv_mul_iff hQP).mp hmul_int)

private lemma integral_prod_rnDeriv_cliqueEdges_eq_one (n : ℕ) {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P) (S : Finset (Fin n)) :
    Integrable (fun x : Edge n → ℝ ↦ ∏ e ∈ cliqueEdges S, (Q.rnDeriv P (x e)).toReal)
        (nullMeasure n P) ∧
      ∫ x, (∏ e ∈ cliqueEdges S, (Q.rnDeriv P (x e)).toReal) ∂(nullMeasure n P) = 1 := by
  let r : ℝ → ℝ := fun y ↦ (Q.rnDeriv P y).toReal
  let f : Edge n → ℝ → ℝ := fun e y ↦ if e ∈ cliqueEdges S then r y else 1
  have hf_int : ∀ e : Edge n, Integrable (f e) P := fun e ↦ by
    dsimp [f]; split_ifs; exacts [Measure.integrable_toReal_rnDeriv, integrable_const 1]
  have hprod_eq : (fun x : Edge n → ℝ ↦ ∏ e ∈ cliqueEdges S, r (x e)) =
      fun x ↦ ∏ e : Edge n, f e (x e) :=
    funext fun x ↦ prod_cliqueEdges_eq_fintype_prod S r x
  refine ⟨hprod_eq ▸ (nullMeasure_def n P ▸ Integrable.fintype_prod hf_int), ?_⟩
  rw [hprod_eq, nullMeasure_def, integral_fintype_prod_eq_prod]
  refine Finset.prod_eq_one fun e _ ↦ ?_
  dsimp [f]; split_ifs
  · rw [Measure.integral_toReal_rnDeriv hQP, probReal_univ]
  · simp [probReal_univ]

private lemma ae_pos_rnDeriv_cliqueEdges {n : ℕ} {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P) (S : Finset (Fin n)) :
    ∀ᵐ x ∂(plantedMeasureGiven P Q S), ∀ e ∈ cliqueEdges S, 0 < (Q.rnDeriv P (x e)).toReal := by
  have hQ_pos : ∀ᵐ y ∂Q, 0 < (Q.rnDeriv P y).toReal := by
    filter_upwards [Measure.rnDeriv_pos hQP, hQP.ae_le (Q.rnDeriv_lt_top P)] with y hy0 hytop
    exact ENNReal.toReal_pos hy0.ne' hytop.ne
  refine ae_all_iff.mpr fun e ↦ ?_
  by_cases he : e ∈ cliqueEdges S
  · exact ((hasLaw_eval_plantedMeasureGiven_of_mem P Q he).ae_iff
      (measurable_const.lt (Measure.measurable_rnDeriv Q P).ennreal_toReal)).mpr hQ_pos |>.mono
      fun x hx _ ↦ hx
  · exact Eventually.of_forall fun _ h ↦ absurd h he

/-- Likelihood-ratio scan test detection limit: under `Q ≪ P`, `chiSqDiv Q P ≠ ∞`, and `P ≠ Q`,
if `k n ≤ n` and `(2 + ε) * Real.log n / (klDiv Q P).toReal ≤ k n` eventually, then the risk of
`likelihoodScanTest n (k n) P Q` converges to `0` as `n → ∞`. -/
theorem tendsto_testRisk_likelihoodScanTest {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P)
    (hχ : chiSqDiv Q P ≠ ∞) (hPQ : P ≠ Q) {ε : ℝ} (hε : 0 < ε) {k : ℕ → ℕ}
    (hkn : ∀ᶠ n in atTop, k n ≤ n)
    (hk : ∀ᶠ n : ℕ in atTop, (2 + ε) * Real.log n / (klDiv Q P).toReal ≤ k n) :
    Tendsto (fun n ↦ testRisk (nullMeasure n P) (altMeasure n (k n) P Q)
      (likelihoodScanTest n (k n) P Q)) atTop (nhds 0) := by
  have hkl_pos : 0 < (klDiv Q P).toReal := ENNReal.toReal_pos
    (fun h0 ↦ hPQ (klDiv_eq_zero_iff.mp h0).symm) (ne_top_of_le_ne_top hχ (klDiv_le_chiSqDiv Q P))
  have hk_tend : Tendsto k atTop atTop := by
    refine tendsto_of_const_mul_log_le (div_pos (by linarith : (0 : ℝ) < 2 + ε) hkl_pos) ?_
    filter_upwards [hk] with n hn; simpa [mul_div_right_comm] using hn
  let r : ℝ → ℝ := fun y ↦ (Q.rnDeriv P y).toReal
  let ℓ : ℝ → ℝ := fun y ↦ Real.log (r y)
  have hℓ_meas : Measurable ℓ := (Measure.measurable_rnDeriv Q P).ennreal_toReal.log
  have hℓ_memLp : MemLp ℓ 2 Q := memLp_two_log_rnDeriv hQP hχ
  have hℓ_mean : ∫ y, ℓ y ∂Q = (klDiv Q P).toReal := by
    change ∫ y, llr Q P y ∂Q = (klDiv Q P).toReal
    exact (toReal_klDiv_of_measure_eq hQP (by simp [measure_univ])).symm
  let δ : ℝ := ε * (klDiv Q P).toReal / (4 * (2 + ε))
  have hδ_pos : 0 < δ := by positivity
  let bound : ℕ → ℝ := fun n ↦
    ((k n).factorial : ℝ)⁻¹ + variance ℓ Q / (2 * δ ^ 2 * (k n : ℝ) ^ 2)
  have hbound_tend : Tendsto bound atTop (nhds 0) := by
    have h1 : Tendsto (fun n ↦ ((k n).factorial : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
        (factorial_tendsto_atTop.comp hk_tend))
    have h2 : Tendsto (fun n ↦ variance ℓ Q / (2 * δ ^ 2 * (k n : ℝ) ^ 2)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop (by positivity)
        ((tendsto_pow_atTop (by norm_num)).comp (tendsto_natCast_atTop_atTop.comp hk_tend)))
    simpa [bound, add_zero] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tend
    (Eventually.of_forall fun _ ↦ testRisk_nonneg _ _ _) ?_
  let K₀ : ℕ := Nat.ceil (2 * (2 + ε) / ε) + 2
  filter_upwards [hkn, hk, eventually_ge_atTop 2,
    eventually_atTop.mpr (tendsto_atTop_atTop.mp hk_tend K₀)] with n hn_le hk_ge _ hk_large
  have hn_pos : (0 : ℝ) < n := by positivity
  have hk2 : 2 ≤ k n := (by omega : 2 ≤ K₀).trans hk_large
  have hk_real_ge : 2 * (2 + ε) / ε ≤ (k n : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (by omega : Nat.ceil (2 * (2 + ε) / ε) ≤ K₀).trans hk_large)
  have htype1 : (nullMeasure n P).real {x | likelihoodScanTest n (k n) P Q x = true} ≤
      ((k n).factorial : ℝ)⁻¹ := by
    have hset : {x : Edge n → ℝ | likelihoodScanTest n (k n) P Q x = true} =
        ⋃ S ∈ cliqueSubsets n (k n),
          {x : Edge n → ℝ | (n : ℝ) ^ k n < ∏ e ∈ cliqueEdges S, r (x e)} := by
      ext x; simp [likelihoodScanTest_eq_true_iff, r]
    have hS_le : ∀ S ∈ cliqueSubsets n (k n),
        (nullMeasure n P).real {x : Edge n → ℝ | (n : ℝ) ^ k n < ∏ e ∈ cliqueEdges S, r (x e)} ≤
          ((n : ℝ) ^ k n)⁻¹ := fun S _ ↦ by
      obtain ⟨hint, hmean⟩ := integral_prod_rnDeriv_cliqueEdges_eq_one n hQP S
      have hsub : {x : Edge n → ℝ | (n : ℝ) ^ k n < ∏ e ∈ cliqueEdges S, r (x e)} ⊆
          {x : Edge n → ℝ | (n : ℝ) ^ k n ≤ ∏ e ∈ cliqueEdges S, r (x e)} :=
        fun _ hx ↦ le_of_lt (Set.mem_ofPred_eq.mp hx)
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun x ↦ Finset.prod_nonneg fun e _ ↦ ENNReal.toReal_nonneg)
        hint ((n : ℝ) ^ k n)
      rw [hmean] at hmarkov
      have hle := (le_inv_mul_iff₀ (pow_pos hn_pos (k n))).mpr hmarkov
      rw [mul_one] at hle; exact (measureReal_mono hsub).trans hle
    have hchoose_le : (n.choose (k n) : ℝ) * ((n : ℝ) ^ k n)⁻¹ ≤ ((k n).factorial : ℝ)⁻¹ := by
      have hdesc_r : (n.choose (k n) : ℝ) * ((k n).factorial : ℝ) ≤ (n : ℝ) ^ k n := by
        exact_mod_cast choose_mul_factorial_le_pow n (k n)
      have hfact_pos : (0 : ℝ) < ((k n).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos hn_pos (k n)), inv_mul_eq_div,
        le_div_iff₀ hfact_pos]
      exact hdesc_r
    rw [hset]
    exact (measureReal_biUnion_finset_le _ _ _).trans
      (((Finset.sum_le_sum hS_le).trans_eq
        (by rw [Finset.sum_const, card_cliqueSubsets, nsmul_eq_mul])).trans hchoose_le)
  have htype2 : (altMeasure n (k n) P Q).real {x | likelihoodScanTest n (k n) P Q x = false} ≤
      variance ℓ Q / (2 * δ ^ 2 * (k n : ℝ) ^ 2) := by
    have hgap : (k n : ℝ) * Real.log n ≤
        ((k n).choose 2 : ℝ) * (klDiv Q P).toReal - δ * (k n : ℝ) ^ 2 := by
      have hlog_le : Real.log n ≤ (k n : ℝ) * (klDiv Q P).toReal / (2 + ε) :=
        (le_div_iff₀' (by linarith : 0 < 2 + ε)).mpr ((div_le_iff₀ hkl_pos).mp hk_ge)
      have hkn_mul := mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg (k n))
      have hε_k : 2 * (2 + ε) ≤ ε * (k n : ℝ) := (div_le_iff₀' hε).mp hk_real_ge
      have hdiff : δ * (k n : ℝ) ^ 2 ≤ ((k n).choose 2 : ℝ) * (klDiv Q P).toReal -
          (k n : ℝ) ^ 2 * (klDiv Q P).toReal / (2 + ε) := by
        rw [choose_two_real (by omega), show δ = ε * (klDiv Q P).toReal / (4 * (2 + ε)) from rfl]
        have hden : (0 : ℝ) < 4 * (2 + ε) := by positivity
        have h_ident : ((k n : ℝ) * ((k n : ℝ) - 1) / 2 * (klDiv Q P).toReal -
            (k n : ℝ) ^ 2 * (klDiv Q P).toReal / (2 + ε)) -
            (ε * (klDiv Q P).toReal / (4 * (2 + ε)) * (k n : ℝ) ^ 2) =
            (k n : ℝ) * (klDiv Q P).toReal * (ε * (k n : ℝ) - 2 * (2 + ε)) / (4 * (2 + ε)) := by
          field_simp [hden.ne', (by linarith : (2 + ε) ≠ 0)]; ring
        have hpos : 0 ≤ (k n : ℝ) * (klDiv Q P).toReal * (ε * (k n : ℝ) - 2 * (2 + ε)) /
            (4 * (2 + ε)) := by positivity
        linarith
      nlinarith [show (k n : ℝ) * ((k n : ℝ) * (klDiv Q P).toReal / (2 + ε)) =
        (k n : ℝ) ^ 2 * (klDiv Q P).toReal / (2 + ε) by ring]
    refine altMeasure_real_le_of_forall hn_le fun S hS ↦ ?_
    let μS := plantedMeasureGiven P Q S
    have hEcard : (cliqueEdges S).card = (k n).choose 2 := by
      rw [card_cliqueEdges, mem_cliqueSubsets.mp hS]
    let X : Edge n → (Edge n → ℝ) → ℝ := fun e x ↦ ℓ (x e)
    have hX_indep : iIndepFun X μS :=
      (iIndepFun_eval_plantedMeasureGiven P Q S).comp (fun _ ↦ ℓ) (fun _ ↦ hℓ_meas)
    have hX_memLp : ∀ e ∈ cliqueEdges S, MemLp (X e) 2 μS := fun e he ↦
      (hasLaw_eval_plantedMeasureGiven_of_mem P Q he).memLp_fun_comp hℓ_memLp
    have hX_mean : ∀ e ∈ cliqueEdges S, ∫ x, X e x ∂μS = (klDiv Q P).toReal := fun e he ↦
      hℓ_mean ▸ (hasLaw_eval_plantedMeasureGiven_of_mem P Q he).integral_comp
        hℓ_meas.aestronglyMeasurable
    have hX_var : ∀ e ∈ cliqueEdges S, variance (X e) μS = variance ℓ Q := fun e he ↦
      ((hasLaw_eval_plantedMeasureGiven_of_mem P Q he).measurePreserving
        (measurable_pi_apply e)).variance_fun_comp hℓ_meas.aemeasurable
    have hsum_memLp : MemLp (∑ e ∈ cliqueEdges S, X e) 2 μS := memLp_finsetSum' _ hX_memLp
    have hsum_mean :
        μS[∑ e ∈ cliqueEdges S, X e] = ((k n).choose 2 : ℝ) * (klDiv Q P).toReal := by
      rw [show (∑ e ∈ cliqueEdges S, X e) = fun x ↦ ∑ e ∈ cliqueEdges S, X e x by ext x; simp,
        integral_finsetSum _ (fun e he ↦ (hX_memLp e he).integrable one_le_two),
        Finset.sum_congr rfl hX_mean, Finset.sum_const, hEcard, nsmul_eq_mul]
    have hsum_var : variance (∑ e ∈ cliqueEdges S, X e) μS =
        ((k n).choose 2 : ℝ) * variance ℓ Q := by
      rw [IndepFun.variance_sum hX_memLp (fun i _ j _ hij ↦ hX_indep.indepFun hij),
        Finset.sum_congr rfl hX_var, Finset.sum_const, hEcard, nsmul_eq_mul]
    let dev : ℝ := δ * (k n : ℝ) ^ 2
    have hdev_pos : 0 < dev := by positivity
    have hsub_ae : μS.real {x | likelihoodScanTest n (k n) P Q x = false} ≤
        μS.real {x | dev ≤ |(∑ e ∈ cliqueEdges S, X e) x - μS[∑ e ∈ cliqueEdges S, X e]|} := by
      rw [measureReal_def, measureReal_def]
      refine ENNReal.toReal_mono (measure_ne_top μS _) (measure_mono_ae ?_)
      filter_upwards [ae_pos_rnDeriv_cliqueEdges hQP S] with x hx_pos hx_false
      rw [likelihoodScanTest_eq_false_iff] at hx_false
      have hlog_le : ∑ e ∈ cliqueEdges S, X e x ≤ (k n : ℝ) * Real.log n := by
        rw [← Real.log_prod fun e he ↦ (hx_pos e he).ne', ← Real.log_pow]
        exact Real.log_le_log (Finset.prod_pos fun e he ↦ hx_pos e he) (hx_false S hS)
      have hsum_le : (∑ e ∈ cliqueEdges S, X e) x ≤ μS[∑ e ∈ cliqueEdges S, X e] - dev := by
        rw [Finset.sum_apply, hsum_mean]; exact hlog_le.trans hgap
      exact (by linarith : dev ≤
        -((∑ e ∈ cliqueEdges S, X e) x - μS[∑ e ∈ cliqueEdges S, X e])).trans (neg_le_abs _)
    have hcheb_real :
        μS.real {x | dev ≤ |(∑ e ∈ cliqueEdges S, X e) x - μS[∑ e ∈ cliqueEdges S, X e]|} ≤
          variance (∑ e ∈ cliqueEdges S, X e) μS / dev ^ 2 := by
      rw [measureReal_def]
      have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (meas_ge_le_variance_div_sq hsum_memLp hdev_pos)
      rwa [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at hm
    have hchoose_le_half : ((k n).choose 2 : ℝ) ≤ (k n : ℝ) ^ 2 / 2 := by
      rw [choose_two_real (by omega)]; nlinarith
    have hvar_bound : variance (∑ e ∈ cliqueEdges S, X e) μS / dev ^ 2 ≤
        variance ℓ Q / (2 * δ ^ 2 * (k n : ℝ) ^ 2) := by
      rw [hsum_var]; have hk_pos : (0 : ℝ) < (k n : ℝ) := by positivity
      calc ((k n).choose 2 : ℝ) * variance ℓ Q / dev ^ 2
          ≤ ((k n : ℝ) ^ 2 / 2) * variance ℓ Q / (δ * (k n : ℝ) ^ 2) ^ 2 := by
            gcongr; exact variance_nonneg _ _
        _ = variance ℓ Q / (2 * δ ^ 2 * (k n : ℝ) ^ 2) := by field_simp [hδ_pos.ne', hk_pos.ne']
    exact hsub_ae.trans (hcheb_real.trans hvar_bound)
  rw [testRisk_def]; exact add_le_add htype1 htype2

/-- Optimal risk detection limit under the KL-divergence threshold: under `Q ≪ P`,
`chiSqDiv Q P ≠ ∞`, and `P ≠ Q`, if `k n ≤ n` and
`(2 + ε) * Real.log n / (klDiv Q P).toReal ≤ k n` eventually, then the optimal detection risk
converges to `0` as `n → ∞`. -/
theorem tendsto_testRisk_optimalTest_of_klDiv_ge {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P)
    (hχ : chiSqDiv Q P ≠ ∞) (hPQ : P ≠ Q) {ε : ℝ} (hε : 0 < ε) {k : ℕ → ℕ}
    (hkn : ∀ᶠ n in atTop, k n ≤ n)
    (hk : ∀ᶠ n : ℕ in atTop, (2 + ε) * Real.log n / (klDiv Q P).toReal ≤ k n) :
    Tendsto (fun n ↦ testRisk (nullMeasure n P) (altMeasure n (k n) P Q)
      (optimalTest (nullMeasure n P) (altMeasure n (k n) P Q))) atTop (nhds 0) := by
  have hscan := tendsto_testRisk_likelihoodScanTest hQP hχ hPQ hε hkn hk
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hscan
    (Eventually.of_forall fun _ ↦ testRisk_nonneg _ _ _) ?_
  filter_upwards [hkn] with n hn
  have : IsProbabilityMeasure (altMeasure n (k n) P Q) := isProbabilityMeasure_altMeasure hn P Q
  exact testRisk_optimalTest_le (nullMeasure n P) (altMeasure n (k n) P Q)
    (measurable_likelihoodScanTest n (k n) P Q)

end LikelihoodScan

/-! ### Logarithmic Sufficiency for Arbitrary Distinct Marginals -/

section CorollaryLogSufficiency

private lemma hoeffding_cliqueEdges_sum_ge_le {n : ℕ} {μ : Measure (Edge n → ℝ)}
    [IsProbabilityMeasure μ] {ν : Measure ℝ}
    (h_indep : iIndepFun (fun (e : Edge n) (x : Edge n → ℝ) ↦ x e) μ)
    {E₀ : Finset (Edge n)} (h_law : ∀ e ∈ E₀, HasLaw (fun x : Edge n → ℝ ↦ x e) ν μ)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_mem : ∀ y, g y ∈ Set.Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {x | (E₀.card : ℝ) * (∫ y, g y ∂ν + δ) ≤ ∑ e ∈ E₀, g (x e)} ≤
      Real.exp (-2 * (E₀.card : ℝ) * δ ^ 2) := by
  by_cases hE0 : E₀.card = 0
  · simp only [hE0, Nat.cast_zero, mul_zero, Real.exp_zero, zero_mul]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  · have hE_pos : (0 : ℝ) < (E₀.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hE0)
    let m : ℝ := ∫ y, g y ∂ν
    let Y : Edge n → (Edge n → ℝ) → ℝ := fun e x ↦ g (x e) - m
    have hY_indep : iIndepFun Y μ := h_indep.comp (fun _ y ↦ g y - m) (fun _ ↦ hg_meas.sub_const m)
    have hY_subG : ∀ e ∈ E₀, HasSubgaussianMGF (Y e) ((1 / 2 : ℝ≥0) ^ 2) μ := fun e he ↦ by
      have hge_meas : AEMeasurable (fun x : Edge n → ℝ ↦ g (x e)) μ :=
        (hg_meas.comp (measurable_pi_apply e)).aemeasurable
      have hsub := hasSubgaussianMGF_of_mem_Icc hge_meas
        (Eventually.of_forall fun x ↦ hg_mem (x e))
      have hc_eq : (‖(1 : ℝ) - 0‖₊ / 2 : ℝ≥0) ^ 2 = (1 / 2 : ℝ≥0) ^ 2 := by simp
      have hm_eq : ∫ x : Edge n → ℝ, g (x e) ∂μ = m :=
        (h_law e he).integral_comp hg_meas.aestronglyMeasurable
      rw [hc_eq, hm_eq] at hsub
      exact hsub
    have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY_indep hY_subG
      (mul_nonneg hE_pos.le hδ)
    have hset : {x : Edge n → ℝ | (E₀.card : ℝ) * (m + δ) ≤ ∑ e ∈ E₀, g (x e)} =
        {x : Edge n → ℝ | (E₀.card : ℝ) * δ ≤ ∑ e ∈ E₀, Y e x} := by
      ext x
      simp only [Set.mem_ofPred_eq, Y, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      constructor <;> intro h <;> linarith
    rw [hset]; refine hhoeff.trans_eq ?_
    congr 1; rw [Finset.sum_const, nsmul_eq_mul]; push_cast; field_simp [hE_pos.ne']

/-- Universal logarithmic sufficiency: for any two distinct probability measures `P ≠ Q` on `ℝ`,
there exists a constant `c > 0` such that whenever `k n ≥ c * Real.log n` eventually, the optimal
detection risk converges to `0` as `n → ∞`. -/
theorem exists_pos_tendsto_testRisk_optimalTest_of_ne {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≠ Q) :
    ∃ c > 0, ∀ k : ℕ → ℕ, (∀ᶠ n : ℕ in atTop, c * Real.log n ≤ k n) →
      Tendsto (fun n ↦ testRisk (nullMeasure n P) (altMeasure n (k n) P Q)
        (optimalTest (nullMeasure n P) (altMeasure n (k n) P Q))) atTop (nhds 0) := by
  have hA_ex : ∃ A : Set ℝ, MeasurableSet A ∧ P.real A < Q.real A := by
    by_contra hall; push Not at hall; apply hPQ
    refine Measure.ext fun B hB ↦ ?_
    have h2 : Q.real Bᶜ ≤ P.real Bᶜ := hall Bᶜ hB.compl
    rw [probReal_compl_eq_one_sub hB, probReal_compl_eq_one_sub hB] at h2
    have hreal : P.real B = Q.real B := le_antisymm (by linarith) (hall B hB)
    rw [measureReal_def, measureReal_def] at hreal
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P B) (measure_ne_top Q B)).mp hreal
  rcases hA_ex with ⟨A, hA, hlt⟩
  let Δ : ℝ := Q.real A - P.real A
  have hΔ_pos : 0 < Δ := sub_pos.mpr hlt
  let c : ℝ := 8 / Δ ^ 2
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, fun k hk ↦ ?_⟩
  let mid : ℝ := (P.real A + Q.real A) / 2
  let g₁ : ℝ → ℝ := A.indicator 1
  have hg₁_meas : Measurable g₁ := measurable_const.indicator hA
  have hg₁_mem : ∀ y, g₁ y ∈ Set.Icc (0 : ℝ) 1 := fun y ↦ by
    dsimp [g₁, Set.indicator]; split_ifs <;> simp
  have hg₁_P : ∫ y, g₁ y ∂P = P.real A := integral_indicator_one hA
  let g₂ : ℝ → ℝ := fun y ↦ 1 - g₁ y
  have hg₂_meas : Measurable g₂ := measurable_const.sub hg₁_meas
  have hg₂_mem : ∀ y, g₂ y ∈ Set.Icc (0 : ℝ) 1 := fun y ↦ by
    obtain ⟨h0, h1⟩ := hg₁_mem y; exact ⟨by linarith, by linarith⟩
  have hg₂_Q : ∫ y, g₂ y ∂Q = 1 - Q.real A := by
    have hg₁_int : Integrable g₁ Q := ((integrable_const (1 : ℝ)).indicator hA).congr
      (Eventually.of_forall fun y ↦ by simp [g₁, Set.indicator])
    rw [show (fun y ↦ g₂ y) = fun y ↦ (1 : ℝ) - g₁ y from rfl,
      integral_sub (integrable_const (1 : ℝ)) hg₁_int,
      integral_const, probReal_univ, smul_eq_mul, mul_one, integral_indicator_one hA]
  have hk_tend : Tendsto k atTop atTop := tendsto_of_const_mul_log_le hc_pos hk
  let bound : ℕ → ℝ := fun n ↦
    Real.exp (-((k n : ℝ) ^ 2 * Δ ^ 2 / 8) + (k n : ℝ) * Δ ^ 2 / 4) +
      Real.exp (-(((k n).choose 2 : ℝ) * Δ ^ 2 / 2))
  have hbound_tend : Tendsto bound atTop (nhds 0) := by
    have harg1 : Tendsto (fun n ↦ -((k n : ℝ) ^ 2 * Δ ^ 2 / 8) + (k n : ℝ) * Δ ^ 2 / 4)
        atTop atBot := by
      simp_rw [show ∀ m : ℝ, -(m ^ 2 * Δ ^ 2 / 8) + m * Δ ^ 2 / 4 = -(Δ ^ 2 / 8 * m * (m - 2))
        from fun m ↦ by ring]
      rw [tendsto_neg_atBot_iff]
      exact Filter.Tendsto.atTop_mul_atTop₀
        ((tendsto_natCast_atTop_atTop.comp hk_tend).const_mul_atTop (by positivity))
        ((tendsto_natCast_atTop_atTop.comp hk_tend).atTop_add tendsto_const_nhds)
    have hchoose_tend : Tendsto (fun n ↦ ((k n).choose 2 : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_iff.mpr <| tendsto_atTop_mono' atTop
        (Filter.eventually_atTop.mpr (tendsto_atTop_atTop.mp hk_tend 3) |>.mono fun n h3 ↦ by
          dsimp only; rw [Nat.choose_two_right]
          exact (show k n ≤ k n * 2 / 2 by omega).trans
            (Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega : 2 ≤ k n - 1)))) hk_tend
    have harg2 : Tendsto (fun n ↦ -(((k n).choose 2 : ℝ) * Δ ^ 2 / 2)) atTop atBot :=
      tendsto_neg_atBot_iff.mpr
        ((hchoose_tend.atTop_mul_const (by positivity)).atTop_div_const zero_lt_two)
    simpa [bound, add_zero] using
      (Real.tendsto_exp_atBot.comp harg1).add (Real.tendsto_exp_atBot.comp harg2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tend
    (Eventually.of_forall fun _ ↦ testRisk_nonneg _ _ _) ?_
  filter_upwards [hk, eventually_ge_atTop 2,
    eventually_atTop.mpr (tendsto_atTop_atTop.mp hk_tend 2)] with n hk_ge hn2 hk2
  by_cases hkn : k n ≤ n
  · have : IsProbabilityMeasure (altMeasure n (k n) P Q) := isProbabilityMeasure_altMeasure hkn P Q
    classical
    let T : (Edge n → ℝ) → Bool := fun x ↦ decide (∃ S ∈ cliqueSubsets n (k n),
      ((k n).choose 2 : ℝ) * mid ≤ ∑ e ∈ cliqueEdges S, g₁ (x e))
    have hT_set : {x : Edge n → ℝ | T x = true} = ⋃ S ∈ cliqueSubsets n (k n),
        {x : Edge n → ℝ | ((k n).choose 2 : ℝ) * mid ≤ ∑ e ∈ cliqueEdges S, g₁ (x e)} := by
      ext x; simp [T]
    have hT_meas : Measurable T := by
      refine measurable_bool_of_measurableSet ?_; rw [hT_set]
      exact Finset.measurableSet_biUnion _ fun S _ ↦ measurableSet_le measurable_const
        (Finset.measurable_sum _ fun e _ ↦ hg₁_meas.comp (measurable_pi_apply e))
    have hopt_le := testRisk_optimalTest_le (nullMeasure n P) (altMeasure n (k n) P Q) hT_meas
    have htype1 : (nullMeasure n P).real {x | T x = true} ≤
        Real.exp (-((k n : ℝ) ^ 2 * Δ ^ 2 / 8) + (k n : ℝ) * Δ ^ 2 / 4) := by
      have hS_le : ∀ S ∈ cliqueSubsets n (k n), (nullMeasure n P).real
            {x : Edge n → ℝ | ((k n).choose 2 : ℝ) * mid ≤ ∑ e ∈ cliqueEdges S, g₁ (x e)} ≤
          Real.exp (-(((k n).choose 2 : ℝ) * Δ ^ 2 / 2)) := fun S hS ↦ by
        have hhoeff := hoeffding_cliqueEdges_sum_ge_le (iIndepFun_eval_nullMeasure n P)
          (E₀ := cliqueEdges S) (fun e _ ↦ hasLaw_eval_nullMeasure n P e) hg₁_meas hg₁_mem
          (by positivity : 0 ≤ Δ / 2)
        rw [card_cliqueEdges, mem_cliqueSubsets.mp hS,
          show ∫ y, g₁ y ∂P + Δ / 2 = mid by rw [hg₁_P]; dsimp [Δ, mid]; ring,
          show -2 * ((k n).choose 2 : ℝ) * (Δ / 2) ^ 2 =
            -(((k n).choose 2 : ℝ) * Δ ^ 2 / 2) by ring] at hhoeff
        exact hhoeff
      have hchoose_exp : (n.choose (k n) : ℝ) ≤ Real.exp ((k n : ℝ) * Real.log n) :=
        (show (n.choose (k n) : ℝ) ≤ (n : ℝ) ^ k n by
          exact_mod_cast (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)).trans
            (choose_mul_factorial_le_pow n (k n))).trans_eq
          (by rw [← Real.log_pow, Real.exp_log (pow_pos (by positivity) _)])
      have harg_le : (k n : ℝ) * Real.log n - ((k n).choose 2 : ℝ) * Δ ^ 2 / 2 ≤
          -((k n : ℝ) ^ 2 * Δ ^ 2 / 8) + (k n : ℝ) * Δ ^ 2 / 4 := by
        have hlog_le : Real.log n ≤ (k n : ℝ) * Δ ^ 2 / 8 := by
          have h2 : 8 * Real.log n ≤ (k n : ℝ) * Δ ^ 2 :=
            calc 8 * Real.log n = Δ ^ 2 * ((8 / Δ ^ 2) * Real.log n) := by field_simp [hΔ_pos.ne']
              _ ≤ Δ ^ 2 * (k n : ℝ) := mul_le_mul_of_nonneg_left hk_ge (sq_nonneg Δ)
              _ = (k n : ℝ) * Δ ^ 2 := mul_comm _ _
          linarith
        have hmul_log := mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg (k n))
        rw [choose_two_real (by omega)]; linarith
      calc (nullMeasure n P).real {x | T x = true}
          ≤ (n.choose (k n) : ℝ) * Real.exp (-(((k n).choose 2 : ℝ) * Δ ^ 2 / 2)) := by
            rw [hT_set]; exact (measureReal_biUnion_finset_le _ _ _).trans
              ((Finset.sum_le_sum hS_le).trans_eq
                (by rw [Finset.sum_const, card_cliqueSubsets, nsmul_eq_mul]))
        _ ≤ Real.exp ((k n : ℝ) * Real.log n) * Real.exp (-(((k n).choose 2 : ℝ) * Δ ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_right hchoose_exp (Real.exp_pos _).le
        _ ≤ Real.exp (-((k n : ℝ) ^ 2 * Δ ^ 2 / 8) + (k n : ℝ) * Δ ^ 2 / 4) := by
            rw [← Real.exp_add, ← sub_eq_add_neg]; exact Real.exp_le_exp.mpr harg_le
    have htype2 : (altMeasure n (k n) P Q).real {x | T x = false} ≤
        Real.exp (-(((k n).choose 2 : ℝ) * Δ ^ 2 / 2)) := by
      refine altMeasure_real_le_of_forall hkn fun S hS ↦ ?_
      have hEcard : (cliqueEdges S).card = (k n).choose 2 := by
        rw [card_cliqueEdges, mem_cliqueSubsets.mp hS]
      have hsub : {x : Edge n → ℝ | T x = false} ⊆
          {x : Edge n → ℝ | ((cliqueEdges S).card : ℝ) * (∫ y, g₂ y ∂Q + Δ / 2) ≤
              ∑ e ∈ cliqueEdges S, g₂ (x e)} := fun x hx ↦ by
        simp only [Set.mem_ofPred_eq, T, decide_eq_false_iff_not, not_exists, not_and,
          not_le] at hx
        have hltS := hx S hS
        simp only [Set.mem_ofPred_eq, g₂, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          mul_one, show ∫ y, g₂ y ∂Q + Δ / 2 = 1 - mid by rw [hg₂_Q]; dsimp [Δ, mid]; ring, hEcard]
        linarith
      have hhoeff := hoeffding_cliqueEdges_sum_ge_le (iIndepFun_eval_plantedMeasureGiven P Q S)
        (E₀ := cliqueEdges S) (fun _ he ↦ hasLaw_eval_plantedMeasureGiven_of_mem P Q he)
        hg₂_meas hg₂_mem (by positivity : 0 ≤ Δ / 2)
      rw [show -2 * ((cliqueEdges S).card : ℝ) * (Δ / 2) ^ 2 =
        -(((k n).choose 2 : ℝ) * Δ ^ 2 / 2) by rw [hEcard]; ring] at hhoeff
      exact (measureReal_mono hsub).trans hhoeff
    exact hopt_le.trans (by rw [testRisk_def]; exact add_le_add htype1 htype2)
  · rw [testRisk_optimalTest_eq_zero_of_lt hkn]; dsimp [bound]; positivity

end CorollaryLogSufficiency

/-! ### Second Moment and Bollobás Indistinguishability Threshold -/

section SecondMoment

/-- Under `Q ≪ P` and `chiSqDiv Q P ≠ ∞`, the real likelihood ratio
`(likelihoodRatio n k P Q ·).toReal` belongs to `L²(nullMeasure n P)`. -/
theorem memLp_two_likelihoodRatio (n k : ℕ) {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P) (hχ : chiSqDiv Q P ≠ ∞) :
    MemLp (fun x ↦ (likelihoodRatio n k P Q x).toReal) 2 (nullMeasure n P) := by
  let r : ℝ → ℝ := fun y ↦ (Q.rnDeriv P y).toReal
  have hr_memLp : MemLp r 2 P := memLp_two_rnDeriv_of_chiSqDiv_ne_top hχ
  have hterm_memLp : ∀ S : Finset (Fin n),
      MemLp (fun x : Edge n → ℝ ↦ ∏ e ∈ cliqueEdges S, r (x e)) 2 (nullMeasure n P) := fun S ↦ by
    let fS : Edge n → ℝ → ℝ := fun e y ↦ if e ∈ cliqueEdges S then r y else 1
    let gS : Edge n → ℝ → ℝ := fun e y ↦ fS e y ^ 2
    have hgS_int : ∀ e : Edge n, Integrable (gS e) P := fun e ↦ by
      dsimp [gS, fS]; split_ifs
      · exact hr_memLp.integrable_sq
      · simp
    have hprod_eq : (fun x : Edge n → ℝ ↦ (∏ e ∈ cliqueEdges S, r (x e)) ^ 2) =
        fun x ↦ ∏ e : Edge n, gS e (x e) := by
      funext x; rw [prod_cliqueEdges_eq_fintype_prod S r x, Finset.prod_pow]
    have hpi_int : Integrable (fun x : Edge n → ℝ ↦ ∏ e : Edge n, gS e (x e))
        (nullMeasure n P) := by
      rw [nullMeasure_def]; exact Integrable.fintype_prod hgS_int
    have hmeas : Measurable (fun x : Edge n → ℝ ↦ ∏ e ∈ cliqueEdges S, r (x e)) :=
      Finset.measurable_prod _ fun e _ ↦
        (Measure.measurable_rnDeriv Q P).ennreal_toReal.comp (measurable_pi_apply e)
    exact (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr (hprod_eq ▸ hpi_int)
  have hsum_memLp : MemLp (fun x : Edge n → ℝ ↦
      (n.choose k : ℝ)⁻¹ * ∑ S ∈ cliqueSubsets n k, ∏ e ∈ cliqueEdges S, r (x e))
      2 (nullMeasure n P) := by
    have hs := memLp_finsetSum' (cliqueSubsets n k) fun S _ ↦ hterm_memLp S
    simpa only [Finset.sum_apply] using hs.const_mul (n.choose k : ℝ)⁻¹
  exact hsum_memLp.ae_eq (likelihoodRatio_toReal_ae_eq n k hQP).symm

private lemma cliqueEdges_inter (n : ℕ) (S T : Finset (Fin n)) :
    cliqueEdges S ∩ cliqueEdges T = cliqueEdges (S ∩ T) := by
  ext e; simp only [Finset.mem_inter, mem_cliqueEdges]; tauto

private lemma count_cliqueSubsets_inter_card {n k : ℕ} {S : Finset (Fin n)} (hS : S.card = k)
    {i : ℕ} (hi : i ≤ k) :
    ((cliqueSubsets n k).filter (fun T ↦ (S ∩ T).card = i)).card =
      k.choose i * (n - k).choose (k - i) := by
  classical
  let target := (S.powersetCard i) ×ˢ ((Finset.univ \ S).powersetCard (k - i))
  have hbij : ((cliqueSubsets n k).filter (fun T ↦ (S ∩ T).card = i)).card = target.card := by
    refine Finset.card_bij (fun T _ ↦ (S ∩ T, T \ S)) ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, mem_cliqueSubsets] at hT
      simp only [target, Finset.mem_product, Finset.mem_powersetCard, Finset.subset_sdiff]
      have hcard := Finset.card_sdiff_add_card_inter T S
      rw [hT.1, Finset.inter_comm, hT.2] at hcard
      exact ⟨⟨Finset.inter_subset_left, hT.2⟩,
        ⟨⟨Finset.subset_univ _, disjoint_sdiff_self_left⟩, by omega⟩⟩
    · intro T₁ _ T₂ _ heq
      have h1 : S ∩ T₁ = S ∩ T₂ := congrArg Prod.fst heq
      have h2 : T₁ \ S = T₂ \ S := congrArg Prod.snd heq
      ext x
      have hx1 : x ∈ S ∩ T₁ ↔ x ∈ S ∩ T₂ := by rw [h1]
      have hx2 : x ∈ T₁ \ S ↔ x ∈ T₂ \ S := by rw [h2]
      simp only [Finset.mem_inter, Finset.mem_sdiff] at hx1 hx2; tauto
    · rintro ⟨A, B⟩ hAB
      simp only [target, Finset.mem_product, Finset.mem_powersetCard, Finset.subset_sdiff] at hAB
      rcases hAB with ⟨⟨hAS, hAc⟩, ⟨⟨_, hBS⟩, hBc⟩⟩
      have hSA : S ∩ A = A := Finset.inter_eq_right.mpr hAS
      have hSB : S ∩ B = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hBS.symm
      refine ⟨A ∪ B, ?_, ?_⟩
      · simp only [Finset.mem_filter, mem_cliqueSubsets]
        exact ⟨by rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left hAS hBS.symm),
          hAc, hBc]; omega,
          by rw [Finset.inter_union_distrib_left, hSA, hSB, Finset.union_empty, hAc]⟩
      · ext : 1
        · rw [Finset.inter_union_distrib_left, hSA, hSB, Finset.union_empty]
        · rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hAS,
            hBS.sdiff_eq_left, Finset.empty_union]
  rw [hbij]; simp only [target, Finset.card_product, Finset.card_powersetCard, hS]
  rw [show (Finset.univ \ S).card = n - k from by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS]]

/-- Exact second-moment identity for the likelihood ratio under the null hypothesis:
`∫ x, (likelihoodRatio n k P Q x).toReal ^ 2 ∂(nullMeasure n P)` equals the combinatorial sum over
clique overlap size `i ∈ 0..k`. -/
theorem secondMoment_likelihoodRatio_eq (n k : ℕ) {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P)
    (hχ : chiSqDiv Q P ≠ ∞) (hk : k ≤ n) :
    ∫ x, (likelihoodRatio n k P Q x).toReal ^ 2 ∂(nullMeasure n P) =
      (n.choose k : ℝ)⁻¹ * ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) *
          (1 + (chiSqDiv Q P).toReal) ^ (i.choose 2) := by
  let ℙ₀ := nullMeasure n P
  let r : ℝ → ℝ := fun y ↦ (Q.rnDeriv P y).toReal
  let ρ : ℝ := 1 + (chiSqDiv Q P).toReal
  have hr_lp : MemLp r 2 P := memLp_two_rnDeriv_of_chiSqDiv_ne_top hχ
  have hr_mean1 : ∫ y, r y ∂P = 1 := by rw [Measure.integral_toReal_rnDeriv hQP, probReal_univ]
  have hr_mean2 : ∫ y, r y ^ 2 ∂P = ρ := by
    rw [integral_sq_rnDeriv_eq_toReal_chiSqDiv_add_one hχ, add_comm]
  let f : Finset (Fin n) → (Edge n → ℝ) → ℝ := fun S x ↦ ∏ e ∈ cliqueEdges S, r (x e)
  have hprod_int : ∀ S T : Finset (Fin n), Integrable (fun x ↦ f S x * f T x) ℙ₀ ∧
      ∫ x, f S x * f T x ∂ℙ₀ = ρ ^ ((S ∩ T).card.choose 2) := fun S T ↦ by
    let g : Edge n → ℝ → ℝ := fun e y ↦
      (if e ∈ cliqueEdges S then r y else 1) * (if e ∈ cliqueEdges T then r y else 1)
    have hg_int : ∀ e : Edge n, Integrable (g e) P := fun e ↦ by
      dsimp [g]; split_ifs
      · simpa only [sq] using hr_lp.integrable_sq
      · simpa only [mul_one] using Measure.integrable_toReal_rnDeriv
      · simpa only [one_mul] using Measure.integrable_toReal_rnDeriv
      · simpa only [mul_one] using integrable_const (1 : ℝ)
    have hg_mean : ∀ e : Edge n, ∫ y, g e y ∂P =
        if e ∈ cliqueEdges (S ∩ T) then ρ else 1 := fun e ↦ by
      rw [← cliqueEdges_inter n S T]; dsimp [g]
      by_cases hS : e ∈ cliqueEdges S <;> by_cases hT : e ∈ cliqueEdges T
      · simp [hS, hT, ← sq, hr_mean2]
      · simp [hS, hT, hr_mean1]
      · simp [hS, hT, hr_mean1]
      · simp [hS, hT, probReal_univ]
    have hfg_eq : (fun x : Edge n → ℝ ↦ f S x * f T x) = fun x ↦ ∏ e : Edge n, g e (x e) := by
      funext x; dsimp [f]
      rw [prod_cliqueEdges_eq_fintype_prod S r x, prod_cliqueEdges_eq_fintype_prod T r x,
        ← Finset.prod_mul_distrib]
    have hpi_int : Integrable (fun x : Edge n → ℝ ↦ ∏ e : Edge n, g e (x e)) ℙ₀ := by
      dsimp only [ℙ₀]; rw [nullMeasure_def]; exact Integrable.fintype_prod hg_int
    have hpi_mean : ∫ x, (∏ e : Edge n, g e (x e)) ∂ℙ₀ = ρ ^ ((S ∩ T).card.choose 2) := by
      dsimp only [ℙ₀]; rw [nullMeasure_def, integral_fintype_prod_eq_prod]
      have h1 : (∏ e ∈ cliqueEdges (S ∩ T), ∫ y, g e y ∂P) = ρ ^ ((S ∩ T).card.choose 2) := by
        have hc : (∏ e ∈ cliqueEdges (S ∩ T), ∫ y, g e y ∂P) = ∏ _e ∈ cliqueEdges (S ∩ T), ρ :=
          Finset.prod_congr rfl fun e he ↦ by simp only [hg_mean e, he, ↓reduceIte]
        rw [hc, Finset.prod_const, card_cliqueEdges]
      have h2 : (∏ e ∈ (cliqueEdges (S ∩ T))ᶜ, ∫ y, g e y ∂P) = 1 :=
        Finset.prod_eq_one fun e he ↦ by simp only [hg_mean e, Finset.mem_compl.mp he, ↓reduceIte]
      rw [← Finset.prod_mul_prod_compl (cliqueEdges (S ∩ T)), h1, h2, mul_one]
    exact ⟨hfg_eq ▸ hpi_int, by rw [hfg_eq, hpi_mean]⟩
  have hae : (fun x ↦ (likelihoodRatio n k P Q x).toReal ^ 2) =ᵐ[ℙ₀]
      fun x ↦ (n.choose k : ℝ)⁻¹ ^ 2 *
        ∑ S ∈ cliqueSubsets n k, ∑ T ∈ cliqueSubsets n k, f S x * f T x := by
    filter_upwards [likelihoodRatio_toReal_ae_eq n k hQP] with x hx_real
    rw [hx_real, mul_pow, sq (∑ S ∈ cliqueSubsets n k, f S x), Finset.sum_mul_sum]
  rw [integral_congr_ae hae, integral_const_mul, integral_finsetSum _ fun S _ ↦
    integrable_finsetSum _ fun T _ ↦ (hprod_int S T).1]
  have hS_sum : ∀ S ∈ cliqueSubsets n k,
      ∫ x, (∑ T ∈ cliqueSubsets n k, f S x * f T x) ∂ℙ₀ =
        ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * ρ ^ (i.choose 2) := fun S hS ↦ by
    rw [integral_finsetSum _ fun T _ ↦ (hprod_int S T).1,
      Finset.sum_congr rfl fun T _ ↦ (hprod_int S T).2]
    have hmaps : ∀ T ∈ cliqueSubsets n k, (S ∩ T).card ∈ Finset.range (k + 1) := fun T _ ↦ by
      rw [Finset.mem_range]
      have hle := Finset.card_le_card (Finset.inter_subset_left (s₁ := S) (s₂ := T))
      rw [mem_cliqueSubsets.mp hS] at hle; omega
    rw [← Finset.sum_fiberwise_of_maps_to' hmaps (fun i ↦ ρ ^ (i.choose 2))]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul, count_cliqueSubsets_inter_card (mem_cliqueSubsets.mp hS)
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), Nat.cast_mul]
  rw [Finset.sum_congr rfl hS_sum, Finset.sum_const, card_cliqueSubsets, nsmul_eq_mul]
  have hchoose_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  dsimp only [ρ]; field_simp [hchoose_pos.ne']

/-- Lower bound on optimal test risk from the likelihood-ratio second moment:
`1 - √(E₀[L(X)²] - 1) ≤ R(T^*)`. -/
theorem one_sub_sqrt_secondMoment_sub_one_le_testRisk_optimalTest (n k : ℕ)
    {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hQP : Q ≪ P) (hχ : chiSqDiv Q P ≠ ∞) (hk : k ≤ n) :
    1 - √((∫ x, (likelihoodRatio n k P Q x).toReal ^ 2 ∂(nullMeasure n P)) - 1) ≤
      testRisk (nullMeasure n P) (altMeasure n k P Q)
        (optimalTest (nullMeasure n P) (altMeasure n k P Q)) := by
  let ℙ₀ := nullMeasure n P
  let L : (Edge n → ℝ) → ℝ := fun x ↦ (likelihoodRatio n k P Q x).toReal
  have hL_memLp : MemLp L 2 ℙ₀ := memLp_two_likelihoodRatio n k hQP hχ
  have hsub_memLp : MemLp (fun x ↦ |L x - 1|) 2 ℙ₀ := (hL_memLp.sub (memLp_const 1)).abs
  have hL_int : Integrable L ℙ₀ := hL_memLp.integrable one_le_two
  have hL2_int : Integrable (fun x ↦ L x ^ 2) ℙ₀ := hL_memLp.integrable_sq
  have hL_mean : ∫ x, L x ∂ℙ₀ = 1 := integral_toReal_likelihoodRatio n k hQP hk
  have hvar_nn : 0 ≤ variance (fun x ↦ |L x - 1|) ℙ₀ := variance_nonneg _ _
  rw [variance_eq_sub hsub_memLp] at hvar_nn
  simp only [Pi.pow_apply] at hvar_nn
  have hsq_eq : (fun x ↦ |L x - 1| ^ 2) = fun x ↦ L x ^ 2 - 2 * L x + 1 := by
    ext x; rw [sq_abs]; ring
  have hsq_int : ∫ x, |L x - 1| ^ 2 ∂ℙ₀ = (∫ x, L x ^ 2 ∂ℙ₀) - 1 := by
    rw [hsq_eq, integral_add (f := fun x ↦ L x ^ 2 - 2 * L x) (g := fun _ ↦ (1 : ℝ))
      (hL2_int.sub (hL_int.const_mul 2)) (integrable_const 1),
      integral_sub (f := fun x ↦ L x ^ 2) (g := fun x ↦ 2 * L x) hL2_int (hL_int.const_mul 2),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, mul_one, hL_mean]
    ring
  have hcs : ∫ x, |L x - 1| ∂ℙ₀ ≤ √((∫ x, L x ^ 2 ∂ℙ₀) - 1) := by
    rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ abs_nonneg _)]
    exact Real.sqrt_le_sqrt (by linarith)
  rw [testRisk_optimalTest_eq_one_sub_half_integral_likelihoodRatio n k hQP hk]
  have hsqrt_nn : 0 ≤ √((∫ x, L x ^ 2 ∂ℙ₀) - 1) := Real.sqrt_nonneg _
  change 1 - √((∫ x, L x ^ 2 ∂ℙ₀) - 1) ≤ 1 - (1 / 2 : ℝ) * ∫ x, |L x - 1| ∂ℙ₀
  linarith

private lemma secondMoment_sub_one_eq_sum_Icc {n k : ℕ} {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P)
    (hχ : chiSqDiv Q P ≠ ∞) (hk : k ≤ n) :
    (∫ x, (likelihoodRatio n k P Q x).toReal ^ 2 ∂(nullMeasure n P)) - 1 =
      (n.choose k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 2 k,
        (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) *
          ((1 + (chiSqDiv Q P).toReal) ^ (i.choose 2) - 1) := by
  rw [secondMoment_likelihoodRatio_eq n k hQP hχ hk]
  let ρ : ℝ := 1 + (chiSqDiv Q P).toReal
  have hchoose_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hvand : (n.choose k : ℝ) = ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) := by
    have hv := Nat.add_choose_eq k (n - k) k
    rw [Nat.add_sub_cancel' hk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hv
    exact_mod_cast hv
  have h1 : (1 : ℝ) = (n.choose k : ℝ)⁻¹ * ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) := by
    rw [← hvand, inv_mul_cancel₀ hchoose_pos.ne']
  rw [show (n.choose k : ℝ)⁻¹ * ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * ρ ^ (i.choose 2) - 1 =
      (n.choose k : ℝ)⁻¹ * ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * (ρ ^ (i.choose 2) - 1) by
    conv_lhs => rhs; rw [h1]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring]
  congr 1
  have hsplit : Finset.range (k + 1) = (Finset.range (min 2 (k + 1))) ∪ Finset.Icc 2 k := by
    ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range (min 2 (k + 1))) (Finset.Icc 2 k) :=
    Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Icc] at hi1 hi2; omega
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_eq_zero (fun i hi ↦ by
    simp [Nat.choose_eq_zero_of_lt ((Finset.mem_range.mp hi).trans_le (min_le_left _ _))]),
    zero_add]

private lemma descFactorial_add (n a b : ℕ) :
    n.descFactorial (a + b) = n.descFactorial a * (n - a).descFactorial b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, Nat.descFactorial_succ, Nat.descFactorial_succ, ih, Nat.sub_add_eq]; ring

private lemma descFactorial_le_descFactorial_of_le {a b m : ℕ} (hab : a ≤ b) :
    a.descFactorial m ≤ b.descFactorial m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]; exact Nat.mul_le_mul (by omega) ih

private lemma pow_sub_add_one_le_descFactorial {n k i : ℕ} (hik : i ≤ k) (hkn : k ≤ n) :
    (n - k + 1) ^ i ≤ n.descFactorial i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', Nat.descFactorial_succ]
    exact Nat.mul_le_mul (by omega) (ih (Nat.le_of_succ_le hik))

private lemma choose_mul_choose_le_pow_two_mul_choose {n k i : ℕ} (hik : i ≤ k) (hkn : k ≤ n) :
    k.choose i * (n - k).choose (k - i) * (n - k + 1) ^ i ≤ k ^ (2 * i) * n.choose k := by
  have hdesc_split : (n - k + 1) ^ i * (n - k).descFactorial (k - i) ≤ n.descFactorial k := by
    have hadd := descFactorial_add n i (k - i); rw [Nat.add_sub_cancel' hik] at hadd; rw [hadd]
    exact Nat.mul_le_mul (pow_sub_add_one_le_descFactorial hik hkn)
      (descFactorial_le_descFactorial_of_le (Nat.sub_le_sub_left hik n))
  have hmul_fact : k.choose i * (n - k).choose (k - i) * (n - k + 1) ^ i * (k - i).factorial ≤
      k ^ (2 * i) * n.choose k * (k - i).factorial :=
    calc k.choose i * (n - k).choose (k - i) * (n - k + 1) ^ i * (k - i).factorial
        = k.choose i * ((n - k + 1) ^ i * ((n - k).choose (k - i) * (k - i).factorial)) := by
          ring
      _ = k.choose i * ((n - k + 1) ^ i * (n - k).descFactorial (k - i)) := by
          rw [mul_comm ((n - k).choose (k - i)), Nat.descFactorial_eq_factorial_mul_choose]
      _ ≤ k.choose i * n.descFactorial k := Nat.mul_le_mul_left _ hdesc_split
      _ = k.choose i * ((k.choose i * i.factorial * (k - i).factorial) * n.choose k) := by
          rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_mul_factorial_mul_factorial hik]
      _ = (k.choose i * (k.choose i * i.factorial)) * n.choose k * (k - i).factorial := by ring
      _ ≤ (k ^ i * k ^ i) * n.choose k * (k - i).factorial := by
          have h1 := choose_mul_factorial_le_pow k i
          have h2 : k.choose i ≤ k ^ i := (Nat.le_mul_of_pos_right _ (Nat.factorial_pos i)).trans h1
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul h2 h1))
      _ = k ^ (2 * i) * n.choose k * (k - i).factorial := by rw [two_mul, pow_add]
  exact Nat.le_of_mul_le_mul_right hmul_fact (Nat.factorial_pos _)

private lemma choose_sub_mul_choose_le_pow_mul_factorial {n k m : ℕ} (hmk : m ≤ k) (hkn : k ≤ n) :
    k.choose (k - m) * (n - k).choose m * (n - k + 1) ^ k ≤
      k ^ m * n ^ m * (n.choose k * k.factorial) := by
  have hk_m : k.choose (k - m) ≤ k ^ m := by
    rw [Nat.choose_symm hmk]
    exact (Nat.le_mul_of_pos_right _ (Nat.factorial_pos m)).trans (choose_mul_factorial_le_pow k m)
  have hnk_m : (n - k).choose m ≤ n ^ m :=
    ((Nat.le_mul_of_pos_right _ (Nat.factorial_pos m)).trans
      (choose_mul_factorial_le_pow (n - k) m)).trans (Nat.pow_le_pow_left (Nat.sub_le n k) m)
  have hdesc : (n - k + 1) ^ k ≤ n.choose k * k.factorial := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact pow_sub_add_one_le_descFactorial le_rfl hkn
  exact Nat.mul_le_mul (Nat.mul_le_mul hk_m hnk_m) hdesc

private lemma factorial_le_exp_mul_self_mul_div_exp_pow :
    ∀ {k : ℕ}, 1 ≤ k → (k.factorial : ℝ) ≤ Real.exp 1 * k * (k / Real.exp 1) ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlog_le : Real.log ((k : ℝ) / ((k : ℝ) + 1)) ≤ -1 / ((k : ℝ) + 1) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      linarith [show (k : ℝ) / ((k : ℝ) + 1) - 1 = -1 / ((k : ℝ) + 1) by
        field_simp [hk1_pos.ne']; ring]
    have hlog_ge : 1 ≤ ((k : ℝ) + 1) * Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
      rw [show ((k : ℝ) + 1) / (k : ℝ) = ((k : ℝ) / ((k : ℝ) + 1))⁻¹ by
          field_simp [hk_pos.ne', hk1_pos.ne'], Real.log_inv]
      rw [neg_div] at hlog_le
      have h2 := mul_le_mul_of_nonneg_left (by linarith : 1 / ((k : ℝ) + 1) ≤
        -Real.log ((k : ℝ) / ((k : ℝ) + 1))) hk1_pos.le
      rwa [mul_one_div_cancel hk1_pos.ne'] at h2
    have hexp_le : Real.exp 1 ≤ (((k : ℝ) + 1) / (k : ℝ)) ^ (k + 1) :=
      (Real.exp_le_exp.mpr hlog_ge).trans_eq (by
        rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, ← Real.log_pow, Real.exp_log (by positivity),
          Nat.cast_add, Nat.cast_one])
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc ((k : ℝ) + 1) * (k.factorial : ℝ)
        ≤ ((k : ℝ) + 1) * (Real.exp 1 * k * (k / Real.exp 1) ^ k) :=
          mul_le_mul_of_nonneg_left ih hk1_pos.le
      _ = ((k : ℝ) + 1) * Real.exp 1 * ((k : ℝ) ^ (k + 1) / Real.exp 1 ^ k) := by
          rw [div_pow, pow_succ' (k : ℝ) k]; ring
      _ ≤ ((k : ℝ) + 1) * Real.exp 1 * (((k : ℝ) + 1) ^ (k + 1) / Real.exp 1 ^ (k + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ (pow_pos he_pos k) (pow_pos he_pos (k + 1)), pow_succ (Real.exp 1) k]
          have h1 := mul_le_mul_of_nonneg_left hexp_le (pow_nonneg hk_pos.le (k + 1))
          rw [div_pow, mul_div_cancel₀ _ (pow_pos hk_pos (k + 1)).ne'] at h1
          nlinarith [pow_nonneg he_pos.le k]
      _ = Real.exp 1 * ((k : ℝ) + 1) * (((k : ℝ) + 1) / Real.exp 1) ^ (k + 1) := by
          rw [div_pow]; ring

private lemma sum_pow_le_two_mul_sq {S : Finset ℕ} (hS : ∀ i ∈ S, 2 ≤ i)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) : ∑ i ∈ S, r ^ i ≤ 2 * r ^ 2 := by
  let N : ℕ := S.sup id + 1
  have hinj : Set.InjOn (fun i : ℕ ↦ i - 2) S := fun a ha b hb hab ↦ by
    dsimp only at hab; have ha2 := hS a ha; have hb2 := hS b hb; omega
  have himage_sub : S.image (fun i ↦ i - 2) ⊆ Finset.range N := fun j hj ↦ by
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    rw [Finset.mem_range]; have hle : i ≤ S.sup id := Finset.le_sup (f := id) hi; omega
  calc ∑ i ∈ S, r ^ i
      ≤ ∑ i ∈ S, r ^ 2 * (1 / 2 : ℝ) ^ (i - 2) := Finset.sum_le_sum fun i hi ↦ by
        rw [show r ^ i = r ^ 2 * r ^ (i - 2) by rw [← pow_add, Nat.add_sub_of_le (hS i hi)]]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr1 _) (sq_nonneg r)
    _ = r ^ 2 * ∑ j ∈ S.image (fun i ↦ i - 2), (1 / 2 : ℝ) ^ j := by
        rw [← Finset.mul_sum, Finset.sum_image (fun a ha b hb hab ↦ hinj ha hb hab)]
    _ ≤ r ^ 2 * ∑ _j ∈ Finset.range N, (1 / 2 : ℝ) ^ _j := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg himage_sub fun _ _ _ ↦ by positivity) (sq_nonneg r)
    _ ≤ r ^ 2 * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le N) (sq_nonneg r)
    _ = 2 * r ^ 2 := mul_comm _ _

private lemma tendsto_pow_logb_mul_rpow_neg {b : ℝ} (hb : 1 < b) (m : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ Real.logb b n ^ m * (n : ℝ) ^ (-a)) atTop (nhds 0) := by
  rcases m with _ | m
  · simpa [Function.comp_def] using
      (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop
  · have hma_pos : 0 < a / ((m + 1 : ℕ) : ℝ) := div_pos ha (by positivity)
    have hrpow_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (a / ((m + 1 : ℕ) : ℝ))) atTop atTop :=
      (tendsto_rpow_atTop hma_pos).comp tendsto_natCast_atTop_atTop
    have hlim : Tendsto (fun n : ℕ ↦ ((((m + 1 : ℕ) : ℝ) / a) ^ (m + 1)) *
        (Real.logb b ((n : ℝ) ^ (a / ((m + 1 : ℕ) : ℝ))) /
          (n : ℝ) ^ (a / ((m + 1 : ℕ) : ℝ))) ^ (m + 1)) atTop (nhds 0) := by
      have hlog_div : Tendsto (fun x : ℝ ↦ Real.logb b x / x) atTop (nhds 0) := by
        simpa using Real.tendsto_pow_logb_div_mul_add_atTop (b := b) 1 0 1 one_ne_zero
      simpa [zero_pow (Nat.succ_ne_zero m)] using
        ((hlog_div.comp hrpow_atTop).pow (m + 1)).const_mul ((((m + 1 : ℕ) : ℝ) / a) ^ (m + 1))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun n ↦ by
        rcases eq_or_ne n 0 with rfl | hn0
        · simp
        · exact mul_nonneg (pow_nonneg (Real.logb_nonneg hb
            (by exact_mod_cast Nat.pos_of_ne_zero hn0)) _) (by positivity)) ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_eq : Real.logb b n =
        (((m + 1 : ℕ) : ℝ) / a) * Real.logb b ((n : ℝ) ^ (a / ((m + 1 : ℕ) : ℝ))) := by
      rw [Real.logb_rpow_eq_mul_logb_of_pos hn_pos]; field_simp [ha.ne']
    have hrpow_le : (n : ℝ) ^ (-a) ≤ ((n : ℝ) ^ (a / ((m + 1 : ℕ) : ℝ)))⁻¹ ^ (m + 1) := by
      rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by
        rw [neg_mul, div_mul_cancel₀ _ (by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0)])
    exact (mul_le_mul_of_nonneg_left hrpow_le
      (pow_nonneg (Real.logb_nonneg hb (by exact_mod_cast (by omega : 1 ≤ n))) _)).trans_eq
      (by rw [hlog_eq, mul_pow, inv_pow, div_pow]; ring)

private lemma tendsto_natCast_mul_pow_of_lt_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun m : ℕ ↦ (m : ℝ) * r ^ m) atTop (nhds 0) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (-Real.log r)
    (neg_pos.mpr (Real.log_neg hr0 hr1))).comp tendsto_natCast_atTop_atTop
  refine ht.congr' ?_; filter_upwards [eventually_ge_atTop 1] with m _
  simp only [Function.comp_apply, Real.rpow_one, neg_neg, ← Real.rpow_natCast]
  congr 1; rw [Real.rpow_def_of_pos hr0, mul_comm]

private lemma tendsto_two_mul_logb_div_nat (ρ : ℝ) :
    Tendsto (fun n : ℕ ↦ 2 * Real.logb ρ n / (n : ℝ)) atTop (nhds 0) := by
  have h1 := (Real.tendsto_pow_logb_div_mul_add_atTop (b := ρ) 1 0 1 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  simpa [mul_div_assoc] using h1.const_mul 2

private lemma secondMoment_small_sum_lt {S : Finset ℕ} {n k : ℕ} {ρ C₁ C₂ r_n δ : ℝ}
    (hρ : 1 < ρ) (hn1 : 1 ≤ n) (hkn : k ≤ n) (hS_sub : S ⊆ Finset.Icc 2 k)
    (hnk_ge : (n : ℝ) / 2 ≤ ((n - k + 1 : ℕ) : ℝ)) (hkC : (k : ℝ) ≤ C₁ * Real.logb ρ n)
    (hρ_pow : ∀ i ∈ S, ρ ^ (((i : ℝ) - 1) / 2) ≤ (n : ℝ) ^ C₂)
    (hr_eq : r_n = (2 * C₁ ^ 2) * Real.logb ρ n ^ 2 * (n : ℝ) ^ (C₂ - 1))
    (hr_nn : 0 ≤ r_n) (hr_half : r_n ≤ 1 / 2) (hr_δ : 2 * r_n ^ 2 < δ) :
    (n.choose k : ℝ)⁻¹ * ∑ i ∈ S,
        (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * (ρ ^ (i.choose 2) - 1) < δ := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hρ_pos : 0 < ρ := by positivity
  have hnk_pos : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) := by linarith
  have hchoose_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hsum_le : (n.choose k : ℝ)⁻¹ * ∑ i ∈ S,
      (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * (ρ ^ (i.choose 2) - 1) ≤
      ∑ i ∈ S, r_n ^ i := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
    have hmem := Finset.mem_Icc.mp (hS_sub hi)
    have hdiv1 := (le_div_iff₀ (pow_pos hnk_pos i)).mpr (by
      exact_mod_cast choose_mul_choose_le_pow_two_mul_choose hmem.2 hkn :
      (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * ((n - k + 1 : ℕ) : ℝ) ^ i ≤
        (k : ℝ) ^ (2 * i) * (n.choose k : ℝ))
    have hcomb_le : (n.choose k : ℝ)⁻¹ * (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) ≤
        ((k : ℝ) ^ 2 / ((n - k + 1 : ℕ) : ℝ)) ^ i := by
      rw [mul_assoc ((n.choose k : ℝ)⁻¹)]
      refine (mul_le_mul_of_nonneg_left hdiv1 (inv_nonneg.mpr hchoose_pos.le)).trans_eq ?_
      rw [div_pow, ← pow_mul, mul_comm 2 i]; field_simp [hchoose_pos.ne', (pow_pos hnk_pos i).ne']
    have hbase_le : (k : ℝ) ^ 2 / ((n - k + 1 : ℕ) : ℝ) ≤
        (2 * C₁ ^ 2) * Real.logb ρ n ^ 2 * (n : ℝ)⁻¹ :=
      (div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hkC 2) (by positivity)
        hnk_ge).trans_eq (by ring)
    have hρ_i : ρ ^ (i.choose 2) ≤ ((n : ℝ) ^ C₂) ^ i := by
      rw [← Real.rpow_natCast ρ (i.choose 2),
        show ((i.choose 2 : ℕ) : ℝ) = (i : ℝ) * (((i : ℝ) - 1) / 2) by
          rw [choose_two_real (by omega)]; ring,
        mul_comm (i : ℝ), Real.rpow_mul hρ_pos.le, Real.rpow_natCast]
      exact pow_le_pow_left₀ (Real.rpow_nonneg hρ_pos.le _) (hρ_pow i hi) i
    have hrpow_eq : (n : ℝ)⁻¹ * (n : ℝ) ^ C₂ = (n : ℝ) ^ (C₂ - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; congr 1; ring
    calc (n.choose k : ℝ)⁻¹ * ((k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) *
          (ρ ^ (i.choose 2) - 1))
        ≤ (n.choose k : ℝ)⁻¹ * (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) *
            ρ ^ (i.choose 2) := by rw [← mul_assoc, ← mul_assoc]; gcongr; linarith
      _ ≤ ((k : ℝ) ^ 2 / ((n - k + 1 : ℕ) : ℝ)) ^ i * ((n : ℝ) ^ C₂) ^ i :=
          mul_le_mul hcomb_le hρ_i (pow_nonneg hρ_pos.le _)
            (pow_nonneg (div_nonneg (sq_nonneg _) hnk_pos.le) _)
      _ ≤ ((2 * C₁ ^ 2) * Real.logb ρ n ^ 2 * (n : ℝ)⁻¹) ^ i * ((n : ℝ) ^ C₂) ^ i := by gcongr
      _ = r_n ^ i := by rw [← mul_pow, hr_eq, ← hrpow_eq]; congr 1; ring
  exact hsum_le.trans_lt ((sum_pow_le_two_mul_sq (fun i hi ↦ (Finset.mem_Icc.mp (hS_sub hi)).1)
    hr_nn hr_half).trans_lt hr_δ)

private lemma secondMoment_hi_sum_lt {n k M₀ : ℕ} {ρ ε δ : ℝ}
    (hρ : 1 < ρ) (hn1 : 1 ≤ n) (hkn : k ≤ n) (hlog1 : 1 < Real.logb ρ n)
    (hk_real_le_ω : (k : ℝ) ≤ 2 * Real.logb ρ n - 2 * Real.logb ρ (Real.logb ρ n) +
      1 - 2 * Real.logb ρ 2 + 2 * Real.logb ρ (Real.exp 1) - ε)
    (hk_real_le_log : (k : ℝ) ≤ 2 * Real.logb ρ n)
    (hk_large : (3 / 2 : ℝ) * Real.logb ρ n < k)
    (hsq_half : (2 * Real.logb ρ n) ^ 2 ≤ (n : ℝ) / 2)
    (hqn_half : 2 * ρ ^ (1 / 3 : ℝ) * Real.logb ρ n * (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 2)
    (h4_le : (4 : ℝ) ≤ (3 / 2 : ℝ) * Real.logb ρ n)
    (hM₀_le : (M₀ : ℝ) ≤ (3 / 2 : ℝ) * Real.logb ρ n)
    (hM₀ : ∀ m ≥ M₀, 4 * Real.exp 1 * (m : ℝ) * (ρ ^ (-ε / 2)) ^ m < δ / 2) :
    (n.choose k : ℝ)⁻¹ * ∑ i ∈ (Finset.Icc 2 k).filter (fun i ↦ 2 * k < 3 * i),
        (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * (ρ ^ (i.choose 2) - 1) < δ / 2 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hρ_pos : 0 < ρ := by positivity
  have hk4 : 4 ≤ k := by exact_mod_cast (h4_le.trans_lt hk_large).le
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := by positivity
  have hkn_r : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hnk_pos : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hkn]; linarith
  have hbern : (n : ℝ) ^ k / 2 ≤ ((n - k + 1 : ℕ) : ℝ) ^ k := by
    have hk_sq : (k : ℝ) ^ 2 ≤ (n : ℝ) / 2 :=
      (pow_le_pow_left₀ hk_pos.le hk_real_le_log 2).trans hsq_half
    have h1_sub : 1 - (k : ℝ) / (n : ℝ) ≤ ((n - k + 1 : ℕ) : ℝ) / (n : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hkn, add_div, sub_div, div_self hn_pos.ne']
      linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]
    have hpow_ge : 1 / 2 ≤ (1 - (k : ℝ) / (n : ℝ)) ^ k := by
      have hb := one_add_mul_le_pow (by rw [neg_le, neg_neg]; exact
        ((div_le_one hn_pos).mpr hkn_r).trans one_le_two : -2 ≤ -((k : ℝ) / (n : ℝ))) k
      have hsub_le : (k : ℝ) * ((k : ℝ) / (n : ℝ)) ≤ 1 / 2 := by
        rw [← mul_div_assoc, ← sq, div_le_iff₀ hn_pos]; linarith
      exact (by linarith : 1 / 2 ≤ 1 + (k : ℝ) * -((k : ℝ) / (n : ℝ))).trans
        (hb.trans_eq (by ring_nf))
    have hpow_le := pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one hn_pos).mpr hkn_r)) h1_sub k
    rw [div_pow] at hpow_le; linarith [(le_div_iff₀ (pow_pos hn_pos k)).mp (hpow_ge.trans hpow_le)]
  let qn : ℝ := 2 * ρ ^ (1 / 3 : ℝ) * Real.logb ρ n * (n : ℝ) ^ (-(1 / 4 : ℝ))
  let B0 : ℝ := 2 * Real.exp 1 * (k : ℝ) *
    ((k : ℝ) * ρ ^ (((k : ℝ) - 1) / 2) / (Real.exp 1 * (n : ℝ))) ^ k
  have hB0_nn : 0 ≤ B0 := by positivity
  let S_hi := (Finset.Icc 2 k).filter (fun i ↦ 2 * k < 3 * i)
  have hhi_term : ∀ i ∈ S_hi,
      (n.choose k : ℝ)⁻¹ * (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) *
        (ρ ^ (i.choose 2) - 1) ≤ B0 * qn ^ (k - i) := fun i hi ↦ by
    have hi_mem := (Finset.mem_filter.mp hi).1
    have hi_gt3 : 2 * k < 3 * i := (Finset.mem_filter.mp hi).2
    let m : ℕ := k - i
    have hm_le : m ≤ k := Nat.sub_le k i
    have hi_eq : i = k - m := (Nat.sub_sub_self (Finset.mem_Icc.mp hi_mem).2).symm
    have hm_exp : ((i.choose 2 : ℕ) : ℝ) =
        (k : ℝ) * ((k : ℝ) - 1) / 2 + (m : ℝ) * (-(k : ℝ) + ((m : ℝ) + 1) / 2) := by
      rw [choose_two_real (by linarith [(Finset.mem_Icc.mp hi_mem).1]),
        show (i : ℝ) = (k : ℝ) - (m : ℝ) by rw [hi_eq, Nat.cast_sub hm_le]]; ring
    have hchoose_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
    have hcomb_le : (n.choose k : ℝ)⁻¹ * (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) ≤
        2 * Real.exp 1 * (k : ℝ) * ((k : ℝ) / (Real.exp 1 * (n : ℝ))) ^ k *
          ((k : ℝ) * (n : ℝ)) ^ m := by
      rw [hi_eq, Nat.sub_sub_self hm_le]
      have h1 := (le_div_iff₀ (pow_pos hnk_pos k)).mpr (by
        exact_mod_cast choose_sub_mul_choose_le_pow_mul_factorial hm_le hkn :
        (k.choose (k - m) : ℝ) * ((n - k).choose m : ℝ) * ((n - k + 1 : ℕ) : ℝ) ^ k ≤
          (k : ℝ) ^ m * (n : ℝ) ^ m * ((n.choose k : ℝ) * (k.factorial : ℝ)))
      have h2 : (n.choose k : ℝ)⁻¹ * (k.choose (k - m) : ℝ) * ((n - k).choose m : ℝ) ≤
          ((k : ℝ) ^ m * (n : ℝ) ^ m) * ((k.factorial : ℝ) / ((n - k + 1 : ℕ) : ℝ) ^ k) := by
        rw [mul_assoc ((n.choose k : ℝ)⁻¹)]
        refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hchoose_pos.le)).trans_eq ?_
        field_simp [hchoose_pos.ne', (pow_pos hnk_pos k).ne']
      have hinv_pow : (((n - k + 1 : ℕ) : ℝ) ^ k)⁻¹ ≤ 2 / (n : ℝ) ^ k := by
        rw [inv_eq_one_div, div_le_div_iff₀ (pow_pos hnk_pos k) (pow_pos hn_pos k)]; linarith
      have h3 : (k.factorial : ℝ) / ((n - k + 1 : ℕ) : ℝ) ^ k ≤
          2 * Real.exp 1 * (k : ℝ) * ((k : ℝ) / (Real.exp 1 * (n : ℝ))) ^ k :=
        (div_eq_mul_inv _ _).le.trans_eq rfl |>.trans <|
          (mul_le_mul (factorial_le_exp_mul_self_mul_div_exp_pow hk1) hinv_pow
            (by positivity) (by positivity)).trans_eq (by rw [div_pow, div_pow, mul_pow]; ring)
      exact h2.trans
        ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (by rw [mul_pow]; ring))
    have hρ_split : ρ ^ (i.choose 2) =
        (ρ ^ (((k : ℝ) - 1) / 2)) ^ k * (ρ ^ (-(k : ℝ) + ((m : ℝ) + 1) / 2)) ^ m := by
      rw [← Real.rpow_natCast ρ (i.choose 2), hm_exp, Real.rpow_add hρ_pos,
        ← Real.rpow_natCast _ k, ← Real.rpow_natCast _ m,
        ← Real.rpow_mul hρ_pos.le, ← Real.rpow_mul hρ_pos.le]
      congr 2 <;> ring
    have hqm_le : (k : ℝ) * (n : ℝ) * ρ ^ (-(k : ℝ) + ((m : ℝ) + 1) / 2) ≤ qn := by
      have hm_bound : ((m : ℝ) + 1) / 2 ≤ ((k : ℝ) + 2) / 6 := by
        have : (3 : ℝ) * ((m : ℝ) + 1) ≤ (k : ℝ) + 2 := by
          exact_mod_cast (by omega : 3 * (m + 1) ≤ k + 2)
        linarith
      have hρ_m : ρ ^ (-(k : ℝ) + ((m : ℝ) + 1) / 2) ≤
          (n : ℝ) ^ (-(5 / 4 : ℝ)) * ρ ^ (1 / 3 : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hρ.le (by
          linarith : -(k : ℝ) + ((m : ℝ) + 1) / 2 ≤ -(5 / 4 : ℝ) * Real.logb ρ n + 1 / 3)
        ).trans_eq (by
          rw [Real.rpow_add hρ_pos, mul_comm (-(5 / 4 : ℝ)), Real.rpow_mul hρ_pos.le,
            Real.rpow_logb hρ_pos hρ.ne' hn_pos])
      have hnr_eq : (n : ℝ) * (n : ℝ) ^ (-(5 / 4 : ℝ)) = (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
        conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]; congr 1; norm_num
      exact (mul_le_mul (mul_le_mul_of_nonneg_right hk_real_le_log hn_pos.le) hρ_m
        (Real.rpow_nonneg hρ_pos.le _) (by positivity)).trans_eq
        (by dsimp [qn]; rw [← hnr_eq]; ring)
    calc (n.choose k : ℝ)⁻¹ * (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) *
          (ρ ^ (i.choose 2) - 1)
        ≤ (n.choose k : ℝ)⁻¹ * (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) *
            ρ ^ (i.choose 2) := by gcongr; linarith
      _ ≤ (2 * Real.exp 1 * (k : ℝ) * ((k : ℝ) / (Real.exp 1 * (n : ℝ))) ^ k *
            ((k : ℝ) * (n : ℝ)) ^ m) *
            ((ρ ^ (((k : ℝ) - 1) / 2)) ^ k * (ρ ^ (-(k : ℝ) + ((m : ℝ) + 1) / 2)) ^ m) := by
          rw [hρ_split]; exact mul_le_mul_of_nonneg_right hcomb_le (by positivity)
      _ = B0 * ((k : ℝ) * (n : ℝ) * ρ ^ (-(k : ℝ) + ((m : ℝ) + 1) / 2)) ^ m := by
          dsimp [B0]; rw [div_pow, mul_pow, mul_pow, div_pow]; ring
      _ ≤ B0 * qn ^ m := by gcongr
  have hB0_bound : 2 * B0 < δ / 2 := by
    have hlog_k_le : Real.logb ρ (k : ℝ) ≤ Real.logb ρ 2 + Real.logb ρ (Real.logb ρ n) :=
      (Real.logb_le_logb_of_le hρ hk_pos hk_real_le_log).trans_eq
        (Real.logb_mul two_ne_zero (by linarith))
    have hlog_base : Real.logb ρ ((k : ℝ) * ρ ^ (((k : ℝ) - 1) / 2) / (Real.exp 1 * (n : ℝ))) ≤
        -ε / 2 := by
      rw [Real.logb_div (mul_pos hk_pos (Real.rpow_pos_of_pos hρ_pos _)).ne'
        (mul_pos (Real.exp_pos 1) hn_pos).ne',
        Real.logb_mul hk_pos.ne' (Real.rpow_pos_of_pos hρ_pos _).ne',
        Real.logb_rpow hρ_pos hρ.ne', Real.logb_mul (Real.exp_pos 1).ne' hn_pos.ne']; linarith
    have hbase_le : (k : ℝ) * ρ ^ (((k : ℝ) - 1) / 2) / (Real.exp 1 * (n : ℝ)) ≤ ρ ^ (-ε / 2) :=
      (Real.logb_le_iff_le_rpow hρ (div_pos (mul_pos hk_pos (Real.rpow_pos_of_pos hρ_pos _))
        (mul_pos (Real.exp_pos 1) hn_pos))).mp hlog_base
    exact ((show 2 * B0 = 4 * Real.exp 1 * (k : ℝ) * ((k : ℝ) * ρ ^ (((k : ℝ) - 1) / 2) /
      (Real.exp 1 * (n : ℝ))) ^ k by dsimp [B0]; ring).le.trans (by gcongr)).trans_lt
      (hM₀ k (by exact_mod_cast (hM₀_le.trans_lt hk_large).le))
  calc (n.choose k : ℝ)⁻¹ * ∑ i ∈ S_hi,
        (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * (ρ ^ (i.choose 2) - 1)
      = ∑ i ∈ S_hi, (n.choose k : ℝ)⁻¹ *
          (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * (ρ ^ (i.choose 2) - 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i ∈ S_hi, B0 * qn ^ (k - i) := Finset.sum_le_sum hhi_term
    _ = B0 * ∑ m ∈ S_hi.image (fun i ↦ k - i), qn ^ m := by
        rw [← Finset.mul_sum, Finset.sum_image fun a ha b hb hab ↦ by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2; omega]
    _ ≤ B0 * ∑ _m ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ _m :=
        mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun m _ ↦ pow_le_pow_left₀ (by positivity)
          hqn_half m).trans (Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ by
            rcases Finset.mem_image.mp hm with ⟨i, _, rfl⟩; rw [Finset.mem_range]; omega)
            fun _ _ _ ↦ by positivity)) hB0_nn
    _ ≤ B0 * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le (k + 1)) hB0_nn
    _ < δ / 2 := (mul_comm B0 2).symm ▸ hB0_bound

/-- Second-moment convergence below the Bollobás threshold: under `Q ≪ P`,
`chiSqDiv Q P ≠ ∞`, and `P ≠ Q`, if `(k n : ℤ)` eventually lies at or below
`⌊2 log_ρ n - 2 log_ρ log_ρ n + 1 - 2 log_ρ 2 + 2 log_ρ e - ε⌋` with
`ρ = 1 + (chiSqDiv Q P).toReal`, then `E₀[L(X)²] - 1 → 0` as `n → ∞`. -/
theorem tendsto_secondMoment_sub_one_zero {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P)
    (hχ : chiSqDiv Q P ≠ ∞) (hPQ : P ≠ Q) {ε : ℝ} (hε : 0 < ε) {k : ℕ → ℕ}
    (hk : ∀ᶠ n in atTop,
      (k n : ℤ) ≤
        ⌊2 * Real.logb (1 + (chiSqDiv Q P).toReal) n -
          2 * Real.logb (1 + (chiSqDiv Q P).toReal)
            (Real.logb (1 + (chiSqDiv Q P).toReal) n) +
          1 - 2 * Real.logb (1 + (chiSqDiv Q P).toReal) 2 +
          2 * Real.logb (1 + (chiSqDiv Q P).toReal) (Real.exp 1) - ε⌋) :
    Tendsto (fun n ↦
      (∫ x, (likelihoodRatio n (k n) P Q x).toReal ^ 2 ∂(nullMeasure n P)) - 1)
      atTop (nhds 0) := by
  let ρ : ℝ := 1 + (chiSqDiv Q P).toReal
  have hχ_pos : 0 < (chiSqDiv Q P).toReal :=
    ENNReal.toReal_pos (fun h0 ↦ hPQ (chiSqDiv_eq_zero_iff.mp h0).symm) hχ
  have hρ : 1 < ρ := by linarith
  have hρ_pos : 0 < ρ := by positivity
  let ω : ℕ → ℝ := fun n ↦ 2 * Real.logb ρ n - 2 * Real.logb ρ (Real.logb ρ n) +
    1 - 2 * Real.logb ρ 2 + 2 * Real.logb ρ (Real.exp 1) - ε
  have hlog_tend : Tendsto (fun n : ℕ ↦ Real.logb ρ n) atTop atTop :=
    (Real.tendsto_logb_atTop hρ).comp tendsto_natCast_atTop_atTop
  have hloglog_tend : Tendsto (fun n : ℕ ↦ Real.logb ρ (Real.logb ρ n)) atTop atTop :=
    (Real.tendsto_logb_atTop hρ).comp hlog_tend
  let r1 : ℕ → ℝ := fun n ↦ (9 / 2 : ℝ) * Real.logb ρ n ^ 2 * (n : ℝ) ^ (-(1 / 4 : ℝ))
  let r2 : ℕ → ℝ := fun n ↦ 8 * Real.logb ρ n ^ 2 * (n : ℝ) ^ (-(1 / 3 : ℝ))
  let qn : ℕ → ℝ := fun n ↦ 2 * ρ ^ (1 / 3 : ℝ) * Real.logb ρ n * (n : ℝ) ^ (-(1 / 4 : ℝ))
  have hr1_tend : Tendsto r1 atTop (nhds 0) := by
    simpa [r1, mul_assoc] using
      (tendsto_pow_logb_mul_rpow_neg hρ 2 (by norm_num : (0 : ℝ) < 1 / 4)).const_mul (9 / 2 : ℝ)
  have hr2_tend : Tendsto r2 atTop (nhds 0) := by
    simpa [r2, mul_assoc] using
      (tendsto_pow_logb_mul_rpow_neg hρ 2 (by norm_num : (0 : ℝ) < 1 / 3)).const_mul 8
  have hqn_tend : Tendsto qn atTop (nhds 0) := by
    simpa [qn, pow_one, mul_assoc] using
      (tendsto_pow_logb_mul_rpow_neg hρ 1 (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
        (2 * ρ ^ (1 / 3 : ℝ))
  have hlog_sq_div_n : Tendsto (fun n : ℕ ↦ (2 * Real.logb ρ n) ^ 2 / (n : ℝ)) atTop (nhds 0) :=
    (by simpa using ((Real.tendsto_pow_logb_div_mul_add_atTop (b := ρ) 1 0 2 one_ne_zero).comp
      tendsto_natCast_atTop_atTop).const_mul 4 :
      Tendsto (fun n : ℕ ↦ 4 * (Real.logb ρ n ^ 2 / (n : ℝ))) atTop (nhds 0)).congr
      fun n ↦ by ring
  have hB0_tend : Tendsto (fun m : ℕ ↦ 4 * Real.exp 1 * (m : ℝ) * (ρ ^ (-ε / 2)) ^ m)
      atTop (nhds 0) := by
    simpa [mul_assoc] using (tendsto_natCast_mul_pow_of_lt_one (Real.rpow_pos_of_pos hρ_pos _)
      (Real.rpow_lt_one_of_one_lt_of_neg hρ (by linarith))).const_mul (4 * Real.exp 1)
  refine Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_
  obtain ⟨M₀, hM₀_dist⟩ := (Metric.tendsto_atTop.mp hB0_tend) (δ / 2) (half_pos hδ)
  have hM₀ : ∀ m ≥ M₀, 4 * Real.exp 1 * (m : ℝ) * (ρ ^ (-ε / 2)) ^ m < δ / 2 := fun m hm ↦ by
    have hd := hM₀_dist m hm; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
  let cω : ℝ := (1 - 2 * Real.logb ρ 2 + 2 * Real.logb ρ (Real.exp 1) - ε) / 2
  refine eventually_atTop.mp ?_
  filter_upwards [hk, eventually_ge_atTop 1, hlog_tend.eventually_gt_atTop 1,
    hloglog_tend.eventually_ge_atTop cω,
    (tendsto_two_mul_logb_div_nat ρ).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    hlog_sq_div_n.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    hr1_tend.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    (by simpa using (hr1_tend.pow 2).const_mul 2 :
      Tendsto (fun n ↦ 2 * r1 n ^ 2) atTop (nhds 0)).eventually_lt_const hδ,
    hr2_tend.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    (by simpa using (hr2_tend.pow 2).const_mul 2 :
      Tendsto (fun n ↦ 2 * r2 n ^ 2) atTop (nhds 0)).eventually_lt_const (half_pos hδ),
    hqn_tend.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    hlog_tend.eventually_ge_atTop (8 / 3 : ℝ),
    hlog_tend.eventually_ge_atTop ((2 / 3 : ℝ) * M₀)] with
    n hk_n hn1 hlog1 hcω hdiv1 hdiv2 hr1_half hr1_δ hr2_half hr2_δ hqn_half hlog8 hlogM
  have hn_pos : (0 : ℝ) < n := by positivity
  have hω_le : ω n ≤ 2 * Real.logb ρ n := by dsimp [cω] at hcω; dsimp [ω]; linarith
  have hhalf : 2 * Real.logb ρ n ≤ (n : ℝ) / 2 :=
    ((div_le_iff₀ hn_pos).mp hdiv1).trans_eq (by ring)
  have hsq_half : (2 * Real.logb ρ n) ^ 2 ≤ (n : ℝ) / 2 :=
    ((div_le_iff₀ hn_pos).mp hdiv2).trans_eq (by ring)
  have hk_real_le_ω : (k n : ℝ) ≤ ω n :=
    (by exact_mod_cast hk_n : ((k n : ℤ) : ℝ) ≤ (⌊ω n⌋ : ℝ)).trans (Int.floor_le (ω n))
  have hk_real_le_log : (k n : ℝ) ≤ 2 * Real.logb ρ n := hk_real_le_ω.trans hω_le
  have hk_le_n : k n ≤ n := by exact_mod_cast (by linarith : (k n : ℝ) ≤ n)
  have hsub_eq := secondMoment_sub_one_eq_sum_Icc hQP hχ hk_le_n
  have hnonneg : 0 ≤ (∫ x, (likelihoodRatio n (k n) P Q x).toReal ^ 2 ∂(nullMeasure n P)) - 1 := by
    rw [hsub_eq]; exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (sub_nonneg.mpr (one_le_pow₀ hρ.le)))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg, hsub_eq]
  have hnk_ge : (n : ℝ) / 2 ≤ ((n - k n + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hk_le_n]; linarith
  rcases le_or_gt (k n : ℝ) ((3 / 2 : ℝ) * Real.logb ρ n) with hk_small | hk_large
  · exact secondMoment_small_sum_lt hρ hn1 hk_le_n Finset.Subset.rfl hnk_ge hk_small
      (fun i hi ↦ (Real.rpow_le_rpow_of_exponent_le hρ.le (by
        have hi_le : (i : ℝ) ≤ k n := by exact_mod_cast (Finset.mem_Icc.mp hi).2
        linarith : (((i : ℝ) - 1) / 2 ≤ (3 / 4 : ℝ) * Real.logb ρ n))).trans_eq (by
          rw [mul_comm, Real.rpow_mul hρ_pos.le, Real.rpow_logb hρ_pos hρ.ne' hn_pos]))
      (by dsimp [r1, ρ]; norm_num) (by dsimp [r1]; positivity) hr1_half hr1_δ
  · let S_lo := (Finset.Icc 2 (k n)).filter (fun i ↦ 3 * i ≤ 2 * k n)
    let S_hi := (Finset.Icc 2 (k n)).filter (fun i ↦ 2 * k n < 3 * i)
    have hsplit_Icc : Finset.Icc 2 (k n) = S_lo ∪ S_hi := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, S_lo, S_hi]; omega
    rw [hsplit_Icc, Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      simp only [Finset.mem_filter, S_lo, S_hi] at h1 h2; omega), mul_add]
    have hlo_bound := secondMoment_small_sum_lt hρ hn1 hk_le_n (Finset.filter_subset _ _)
      hnk_ge hk_real_le_log (fun i hi ↦ (Real.rpow_le_rpow_of_exponent_le hρ.le (by
        have hi3_r : 3 * (i : ℝ) ≤ 2 * (k n : ℝ) := by
          exact_mod_cast (Finset.mem_filter.mp hi).2
        linarith : (((i : ℝ) - 1) / 2 ≤ (2 / 3 : ℝ) * Real.logb ρ n))).trans_eq (by
          rw [mul_comm, Real.rpow_mul hρ_pos.le, Real.rpow_logb hρ_pos hρ.ne' hn_pos]))
      (by dsimp [r2, ρ]; norm_num) (by dsimp [r2]; positivity) hr2_half hr2_δ
    have hhi_bound := secondMoment_hi_sum_lt hρ hn1 hk_le_n hlog1 hk_real_le_ω
      hk_real_le_log hk_large hsq_half hqn_half (by linarith) (by linarith) hM₀
    linarith

/-- Optimal risk indistinguishability below the Bollobás threshold: under `Q ≪ P`,
`chiSqDiv Q P ≠ ∞`, and `P ≠ Q`, if `(k n : ℤ)` eventually lies at or below
`⌊2 log_ρ n - 2 log_ρ log_ρ n + 1 - 2 log_ρ 2 + 2 log_ρ e - ε⌋` with
`ρ = 1 + (chiSqDiv Q P).toReal`, then the optimal detection risk converges to `1` as `n → ∞`. -/
theorem tendsto_testRisk_optimalTest_eq_one_of_le {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P)
    (hχ : chiSqDiv Q P ≠ ∞) (hPQ : P ≠ Q) {ε : ℝ} (hε : 0 < ε) {k : ℕ → ℕ}
    (hk : ∀ᶠ n in atTop,
      (k n : ℤ) ≤
        ⌊2 * Real.logb (1 + (chiSqDiv Q P).toReal) n -
          2 * Real.logb (1 + (chiSqDiv Q P).toReal)
            (Real.logb (1 + (chiSqDiv Q P).toReal) n) +
          1 - 2 * Real.logb (1 + (chiSqDiv Q P).toReal) 2 +
          2 * Real.logb (1 + (chiSqDiv Q P).toReal) (Real.exp 1) - ε⌋) :
    Tendsto (fun n ↦ testRisk (nullMeasure n P) (altMeasure n (k n) P Q)
      (optimalTest (nullMeasure n P) (altMeasure n (k n) P Q))) atTop (nhds 1) := by
  let ρ : ℝ := 1 + (chiSqDiv Q P).toReal
  have hχ_pos : 0 < (chiSqDiv Q P).toReal :=
    ENNReal.toReal_pos (fun h0 ↦ hPQ (chiSqDiv_eq_zero_iff.mp h0).symm) hχ
  have hρ : 1 < ρ := by linarith
  have hlo_tend : Tendsto (fun n ↦
      1 - √((∫ x, (likelihoodRatio n (k n) P Q x).toReal ^ 2 ∂(nullMeasure n P)) - 1))
      atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_secondMoment_sub_one_zero hQP hχ hPQ hε hk).sqrt
  have hloglog_tend : Tendsto (fun n : ℕ ↦ Real.logb ρ (Real.logb ρ n)) atTop atTop :=
    (Real.tendsto_logb_atTop hρ).comp
      ((Real.tendsto_logb_atTop hρ).comp tendsto_natCast_atTop_atTop)
  let cω : ℝ := (1 - 2 * Real.logb ρ 2 + 2 * Real.logb ρ (Real.exp 1) - ε) / 2
  have hkn : ∀ᶠ n in atTop, k n ≤ n := by
    filter_upwards [hk, eventually_ge_atTop 1, hloglog_tend.eventually_ge_atTop cω,
      (tendsto_two_mul_logb_div_nat ρ).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with
      n hk_n hn1 hll hn_div
    have hk_le_ω : (k n : ℝ) ≤ 2 * Real.logb ρ n - 2 * Real.logb ρ (Real.logb ρ n) +
        1 - 2 * Real.logb ρ 2 + 2 * Real.logb ρ (Real.exp 1) - ε :=
      (by exact_mod_cast hk_n : ((k n : ℤ) : ℝ) ≤ _).trans (Int.floor_le _)
    have h2log_le_n : 2 * Real.logb ρ n ≤ (n : ℝ) :=
      ((div_le_iff₀ (by positivity : (0 : ℝ) < n)).mp hn_div).trans (by linarith)
    dsimp [cω] at hll; exact_mod_cast (by linarith : (k n : ℝ) ≤ n)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend tendsto_const_nhds
    (hkn.mono fun n hn ↦
      one_sub_sqrt_secondMoment_sub_one_le_testRisk_optimalTest n (k n) hQP hχ hn)
    (hkn.mono fun n hn ↦ by
      have : IsProbabilityMeasure (altMeasure n (k n) P Q) := isProbabilityMeasure_altMeasure hn P Q
      exact testRisk_optimalTest_le_one (nullMeasure n P) (altMeasure n (k n) P Q))

/-- Optimal risk indistinguishability for `2 ≤ ρ`: when `1 ≤ (chiSqDiv Q P).toReal` (equivalently
`2 ≤ 1 + (chiSqDiv Q P).toReal`), `1 - 2 * Real.logb ρ 2 ≥ -1`, recovering the threshold
`⌊2 log_ρ n - 2 log_ρ log_ρ n - 1 + 2 log_ρ e - ε⌋`. -/
theorem tendsto_testRisk_optimalTest_eq_one_of_two_le_rho {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQP : Q ≪ P)
    (hχ : chiSqDiv Q P ≠ ∞) (hρ : 1 ≤ (chiSqDiv Q P).toReal) {ε : ℝ} (hε : 0 < ε)
    {k : ℕ → ℕ}
    (hk : ∀ᶠ n in atTop,
      (k n : ℤ) ≤
        ⌊2 * Real.logb (1 + (chiSqDiv Q P).toReal) n -
          2 * Real.logb (1 + (chiSqDiv Q P).toReal)
            (Real.logb (1 + (chiSqDiv Q P).toReal) n) -
          1 + 2 * Real.logb (1 + (chiSqDiv Q P).toReal) (Real.exp 1) - ε⌋) :
    Tendsto (fun n ↦ testRisk (nullMeasure n P) (altMeasure n (k n) P Q)
      (optimalTest (nullMeasure n P) (altMeasure n (k n) P Q))) atTop (nhds 1) := by
  let ρ : ℝ := 1 + (chiSqDiv Q P).toReal
  have hPQ : P ≠ Q := fun h ↦ by subst h; simp at hρ; norm_num at hρ
  have hρ1 : 1 < ρ := by linarith
  have hlog2_le1 : Real.logb ρ 2 ≤ 1 :=
    (Real.logb_self_eq_one hρ1).symm ▸ Real.logb_le_logb_of_le hρ1 zero_lt_two (by linarith)
  refine tendsto_testRisk_optimalTest_eq_one_of_le hQP hχ hPQ hε ?_
  filter_upwards [hk] with n hkn; refine hkn.trans (Int.floor_mono ?_); linarith

end SecondMoment

end Papers.arxiv_2506_21543
