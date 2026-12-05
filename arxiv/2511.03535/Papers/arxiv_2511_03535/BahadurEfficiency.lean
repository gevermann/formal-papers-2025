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

public import PaperLib.Probability.LargeDeviations.PetrovBoundedTail
public import Papers.arxiv_2511_03535.AsymptoticNormality

import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Bahadur Efficiency and Moderate Deviations for the Pearson Type VII Location MLE

Formalizes Section 5 part 2 and Theorem 1.4 (`thm:BH`) of Okamura's paper on the location
maximum likelihood estimator of the Pearson Type VII distribution:

- `petrov_lemma_1` (`lem:Petrov-1`): upper exponential tail bound for bounded centered i.i.d. sums.
- `petrov_lemma_2_repaired` (repaired `lem:Petrov-2` on `(0, r]`): lower exponential tail bound.
- `not_petrov_lemma_2_at_zero` and `not_petrov_lemma_2_literal`: Case-1 counterexample refuting the
  literal `x = 0` endpoint of `lem:Petrov-2` on genuine i.i.d. Rademacher random variables.
- `empScore_pos_upper_exp_tail` (`eq:Petrov-1`), `empScore_pos_lower_exp_tail_uniform`, and
  `empScore_pos_lower_exp_tail` (`eq:Petrov-2`): empirical-score exponential tail estimates.
- `mle_tail_quantitative_bound` (`eq:BH-quantitative`): quantitative upper tail bound for `θhat_n`.
- `empScore_moderate_deviation_upper`, `empScore_moderate_deviation_lower`, and
  `empScore_moderate_deviation` (`eq:MDP-wts-upper`, `eq:MDP-wts-lower`): moderate deviations for
  `P(D_n(ε / a_n) > 0)`.
- `eventually_pos_measureReal_abs_mleEval_sub_gt`, `mle_bahadur_efficiency_upper` (`eq:BH-upper`),
  `mle_bahadur_efficiency_lower` (`eq:BH-lower`), `mle_moderate_deviation`, and
  `mle_bahadur_efficiency_and_moderate_deviation` (`thm:BH`).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2511_03535

/-! ### 1. Petrov Tail Inequalities and Rademacher Counterexample at Zero -/

section PetrovLemmas

/-- Petrov's upper exponential tail bound for bounded, centered, independent identically
distributed real random variables. -/
theorem petrov_lemma_1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ i, Measurable (Z i))
    (h_indep : iIndepFun Z P) (h_ident : ∀ i, IdentDistrib (Z i) (Z 0) P P) {M : ℝ}
    (hM : 0 < M) (h_bdd : ∀ᵐ ω ∂P, |Z 0 ω| ≤ M) (h_mean : ∫ ω, Z 0 ω ∂P = 0)
    (h_var_pos : 0 < variance (Z 0) P) {n : ℕ} (_hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Icc 0 (variance (Z 0) P / M)) :
    P.real {ω | (n : ℝ) * x ≤ ∑ i ∈ Finset.range n, Z i ω} ≤
      Real.exp (-((n : ℝ) * x ^ 2 / (2 * variance (Z 0) P)) *
        (1 - M * x / (2 * variance (Z 0) P))) :=
  petrov_upper_tail_bounded_iid hZ_meas h_indep h_ident hM h_bdd h_mean h_var_pos n hx.1 hx.2

/-- Repaired lower exponential tail bound for bounded, centered, independent identically
distributed real random variables on strictly positive deviations `(0, r]`. -/
theorem petrov_lemma_2_repaired {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ i, Measurable (Z i))
    (h_indep : iIndepFun Z P) (h_ident : ∀ i, IdentDistrib (Z i) (Z 0) P P) {M : ℝ}
    (hM : 0 < M) (h_bdd : ∀ᵐ ω ∂P, |Z 0 ω| ≤ M) (h_mean : ∫ ω, Z 0 ω ∂P = 0)
    (h_var_pos : 0 < variance (Z 0) P) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ {x : ℝ}, x ∈ Ioc 0 r → ∃ N : ℕ, ∀ n ≥ N,
      Real.exp (-((n : ℝ) * x ^ 2 / (2 * variance (Z 0) P)) * (1 + η)) ≤
        P.real {ω | (n : ℝ) * x ≤ ∑ i ∈ Finset.range n, Z i ω} := by
  obtain ⟨r, hr, h⟩ :=
    petrov_lower_tail_bounded_iid hZ_meas h_indep h_ident hM h_bdd h_mean h_var_pos hη
  exact ⟨r, hr, fun hx ↦ h hx.1 hx.2⟩

/-- Counterexample at the endpoint `x = 0` on genuine i.i.d. Rademacher random variables:
the nonnegativity event `{∑_{i < n} Z_i ≥ 0}` has probability strictly less than `1 = exp(0)` for
every `n ≥ 1`. -/
theorem not_petrov_lemma_2_at_zero :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
      IsProbabilityMeasure P ∧
        ∃ Z : ℕ → Ω → ℝ,
          (∀ i, Measurable (Z i)) ∧
            iIndepFun Z P ∧
              (∀ i, IdentDistrib (Z i) (Z 0) P P) ∧
                (∀ᵐ ω ∂P, |Z 0 ω| ≤ 1) ∧
                  (∫ ω, Z 0 ω ∂P = 0) ∧
                    0 < variance (Z 0) P ∧
                      ∀ n : ℕ, 1 ≤ n →
                        P.real {ω | (n : ℝ) * 0 ≤ ∑ i ∈ Finset.range n, Z i ω} <
                          Real.exp (-((n : ℝ) * 0 ^ 2 / (2 * variance (Z 0) P)) * (1 + 1)) := by
  let μ : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let Z : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hmap0 : P.map (Z 0) = μ := Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) 0
  have hbdd : ∀ᵐ ω ∂P, |Z 0 ω| ≤ 1 := by
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hmap0]
      with ω hω
    rcases hω with h | h <;> simp [Z, h]
  have hmean : ∫ ω, Z 0 ω ∂P = 0 := by
    have hi := integral_map (μ := P) (measurable_pi_apply 0).aemeasurable
      measurable_id.aestronglyMeasurable
    rw [hmap0] at hi
    simpa [Z, μ, TauCeti.Probability.integral_id_rademacherMeasure] using hi.symm
  have hvar : 0 < variance (Z 0) P := by
    have hv := variance_id_map (μ := P) (X := Z 0) (measurable_pi_apply 0).aemeasurable
    rw [hmap0] at hv
    rw [← hv]
    simp [μ, TauCeti.Probability.variance_id_rademacherMeasure]
  refine ⟨ℕ → ℝ, inferInstance, P, inferInstance, Z, fun i ↦ measurable_pi_apply i,
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ),
    fun i ↦ Measure.identDistrib_eval_infinitePi μ i 0, hbdd, hmean, hvar, fun n hn ↦ ?_⟩
  have hexp1 : Real.exp (-((n : ℝ) * 0 ^ 2 / (2 * variance (Z 0) P)) * (1 + 1)) = 1 := by
    simp
  rw [hexp1]
  let S : Set (ℕ → ℝ) := Set.pi (Finset.range n : Set ℕ) (fun _ ↦ {(-1 : ℝ)})
  have hS_meas : MeasurableSet S :=
    MeasurableSet.pi (Finset.range n).countable_toSet fun _ _ ↦ measurableSet_singleton (-1)
  have hS_prob : P.real S = (1 / 2 : ℝ) ^ n := by
    have hpi : P S = ∏ _i ∈ Finset.range n, μ {(-1 : ℝ)} :=
      Measure.infinitePi_pi (μ := fun _ : ℕ ↦ μ) (s := Finset.range n)
        (t := fun _ ↦ {(-1 : ℝ)}) fun _ _ ↦ measurableSet_singleton (-1)
    have hrad : μ {(-1 : ℝ)} = (1 / 2 : ℝ≥0∞) := by
      simp [μ, TauCeti.Probability.rademacherMeasure_singleton]
    rw [Measure.real_def, hpi]
    simp only [hrad, Finset.prod_const, Finset.card_range, ENNReal.toReal_pow]
    norm_num
  have hsub : {ω | (n : ℝ) * 0 ≤ ∑ i ∈ Finset.range n, Z i ω} ⊆ Sᶜ := by
    intro ω hω hωS
    have hneg : ∑ i ∈ Finset.range n, Z i ω = -(n : ℝ) := by
      calc ∑ i ∈ Finset.range n, Z i ω
          = ∑ _i ∈ Finset.range n, (-1 : ℝ) :=
            Finset.sum_congr rfl fun i hi ↦ hωS i (Finset.mem_coe.mpr hi)
        _ = -(n : ℝ) := by simp
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [Set.mem_ofPred_eq, mul_zero, hneg] at hω
    linarith
  have hle : P.real {ω | (n : ℝ) * 0 ≤ ∑ i ∈ Finset.range n, Z i ω} ≤ 1 - (1 / 2 : ℝ) ^ n := by
    calc P.real {ω | (n : ℝ) * 0 ≤ ∑ i ∈ Finset.range n, Z i ω}
        ≤ P.real Sᶜ := measureReal_mono hsub
      _ = 1 - P.real S := by
          rw [measureReal_compl hS_meas, probReal_univ]
      _ = 1 - (1 / 2 : ℝ) ^ n := by rw [hS_prob]
  have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  linarith

/-- Literal negation of the un-repaired closed-interval lower bound on `[0, r]`. -/
theorem not_petrov_lemma_2_literal :
    ¬ (∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {Z : ℕ → Ω → ℝ},
      (∀ i, Measurable (Z i)) → iIndepFun Z P → (∀ i, IdentDistrib (Z i) (Z 0) P P) →
      ∀ {M : ℝ}, 0 < M → (∀ᵐ ω ∂P, |Z 0 ω| ≤ M) → (∫ ω, Z 0 ω ∂P = 0) →
      0 < variance (Z 0) P → ∀ {η : ℝ}, 0 < η → ∃ r > 0, ∀ {x : ℝ}, x ∈ Icc 0 r →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          Real.exp (-((n : ℝ) * x ^ 2 / (2 * variance (Z 0) P)) * (1 + η)) ≤
            P.real {ω | (n : ℝ) * x ≤ ∑ i ∈ Finset.range n, Z i ω}) := by
  intro h
  obtain ⟨Ω, _, P, _, Z, hZm, hZi, hZid, hZb, hZ0, hZv, hlt⟩ := not_petrov_lemma_2_at_zero
  obtain ⟨r, hr, hr_spec⟩ := h hZm hZi hZid (M := 1) one_pos hZb hZ0 hZv (η := 1) one_pos
  obtain ⟨N, hN⟩ := hr_spec (x := 0) ⟨le_rfl, hr.le⟩
  exact absurd (hN (max N 1) (le_max_left _ _)) (not_le.mpr (hlt (max N 1) (le_max_right _ _)))

end PetrovLemmas

/-! ### 2. Empirical-Score Exponential Tail Bounds -/

section EmpiricalScoreTails

private lemma continuous_scoreKernel_x (t : ℝ) : Continuous (fun x ↦ scoreKernel x t) := by
  simp_rw [scoreKernel_apply]
  exact (continuous_id.sub continuous_const).div (by fun_prop) fun x ↦ by positivity

private lemma scoreKernel_neg_neg (x t : ℝ) : scoreKernel (-x) t = -scoreKernel x (-t) := by
  simp only [scoreKernel_apply]
  have hsq : (-x - t) ^ 2 = (x - -t) ^ 2 := by ring
  rw [hsq, ← neg_div]
  congr 1
  ring

private lemma empScore_neg_eq {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) :
    empScore (fun i ω ↦ -X i ω) n t ω = -empScore X n (-t) ω := by
  simp only [empScore_apply, scoreKernel_neg_neg, Finset.sum_neg_distrib, mul_neg]

private lemma iIndepFun_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hInd : iIndepFun X P) : iIndepFun (fun i ω ↦ -X i ω) P :=
  hInd.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)

private lemma hasLaw_neg_pearsonVIIMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℝ} {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) (i : ℕ) :
    P.map (fun ω ↦ -X i ω) = pearsonVIIMeasure m 0 1 := by
  have hcomp : P.map (fun ω ↦ -X i ω) = (P.map (X i)).map (fun x : ℝ ↦ -x) :=
    (Measure.map_map measurable_neg (hX i)).symm
  rw [hcomp, hlaw i, pearsonVIIMeasure_map_neg]

private lemma centeredScore_properties {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m ε : ℝ} (hm : 1 / 2 < m) (hε_pos : 0 < ε)
    (hG_bd : -expectedScore m ε ≤ 1 / 2) {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hInd : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) :
    let Z : ℕ → Ω → ℝ := fun i ω ↦ scoreKernel (X i ω) ε - expectedScore m ε
    (∀ i, Measurable (Z i)) ∧
      iIndepFun Z P ∧
      (∀ i, IdentDistrib (Z i) (Z 0) P P) ∧
      (∀ᵐ ω ∂P, |Z 0 ω| ≤ 1) ∧
      (∫ ω, Z 0 ω ∂P = 0) ∧
      variance (Z 0) P = scoreVariance m ε := by
  have : IsProbabilityMeasure (pearsonVIIMeasure m 0 1) :=
    isProbabilityMeasure_pearsonVIIMeasure hm zero_lt_one
  let Z : ℕ → Ω → ℝ := fun i ω ↦ scoreKernel (X i ω) ε - expectedScore m ε
  have hK_meas : Measurable (fun x ↦ scoreKernel x ε) :=
    (continuous_scoreKernel_x ε).measurable
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦ (hK_meas.comp (hX i)).sub_const _
  have hZ_ind : iIndepFun Z P :=
    hInd.comp (fun _ x ↦ scoreKernel x ε - expectedScore m ε) fun _ ↦ hK_meas.sub_const _
  have hZ_ident : ∀ i, IdentDistrib (Z i) (Z 0) P P := fun i ↦
    (identDistrib_of_map_eq hX hlaw i 0).comp (hK_meas.sub_const _)
  have hG_neg : expectedScore m ε < 0 := expectedScore_neg_of_pos hm hε_pos
  have hZ_bdd : ∀ᵐ ω ∂P, |Z 0 ω| ≤ 1 := Eventually.of_forall fun ω ↦ by
    dsimp [Z]
    calc |scoreKernel (X 0 ω) ε - expectedScore m ε|
        ≤ |scoreKernel (X 0 ω) ε| + |expectedScore m ε| := abs_sub _ _
      _ ≤ 1 / 2 + (-expectedScore m ε) := by
          rw [abs_of_neg hG_neg]
          exact add_le_add (abs_scoreKernel_le _ _) le_rfl
      _ ≤ 1 := by linarith
  have hD_int : ∫ ω, scoreKernel (X 0 ω) ε ∂P = expectedScore m ε := by
    have hmap := integral_map (μ := P) (hX 0).aemeasurable hK_meas.aestronglyMeasurable
    rw [hlaw 0, ← expectedScore_apply] at hmap
    exact hmap.symm
  have hD_memLp : MemLp (fun ω ↦ scoreKernel (X 0 ω) ε) 2 P :=
    MemLp.of_bound (hK_meas.comp (hX 0)).aestronglyMeasurable (1 / 2)
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_scoreKernel_le _ _)
  have hZ_mean : ∫ ω, Z 0 ω ∂P = 0 := by
    dsimp [Z]
    rw [integral_sub (hD_memLp.integrable one_le_two) (integrable_const _), hD_int,
      integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hZ_var : variance (Z 0) P = scoreVariance m ε := by
    dsimp [Z]
    rw [variance_sub_const (X := fun ω ↦ scoreKernel (X 0 ω) ε)
      (hK_meas.comp (hX 0)).aestronglyMeasurable,
      variance_eq_sub hD_memLp, hD_int, scoreVariance_apply]
    have hmap := integral_map (μ := P) (hX 0).aemeasurable
      ((continuous_scoreKernel_x ε).pow 2).aestronglyMeasurable
    rw [hlaw 0] at hmap
    have hsq : ∫ ω, scoreKernel (X 0 ω) ε ^ 2 ∂P =
        ∫ x, scoreKernel x ε ^ 2 ∂pearsonVIIMeasure m 0 1 := by
      simpa [Pi.pow_apply] using hmap.symm
    change (∫ ω, scoreKernel (X 0 ω) ε ^ 2 ∂P) - expectedScore m ε ^ 2 =
      (∫ x, scoreKernel x ε ^ 2 ∂pearsonVIIMeasure m 0 1) - expectedScore m ε ^ 2
    rw [hsq]
  exact ⟨hZ_meas, hZ_ind, hZ_ident, hZ_bdd, hZ_mean, hZ_var⟩

private lemma set_pos_empScore_eq {Ω : Type*} (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (m ε : ℝ) :
    {ω | 0 < empScore X n ε ω} =
      {ω | (n : ℝ) * (-expectedScore m ε) <
        ∑ i ∈ Finset.range n, (scoreKernel (X i ω) ε - expectedScore m ε)} := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  ext ω
  simp only [Set.mem_ofPred_eq, empScore_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  rw [mul_pos_iff_of_pos_left (inv_pos.mpr hn0)]
  constructor <;> intro h <;> linarith

/-- Upper exponential tail bound for `P(D_n(ε) > 0)` valid for small `ε > 0` and all `n ≥ 1`. -/
theorem empScore_pos_upper_exp_tail {m : ℝ} (hm : 1 / 2 < m) :
    ∃ ε₁ > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {X : ℕ → Ω → ℝ}, (∀ i, Measurable (X i)) → iIndepFun X P →
      (∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) →
      ∀ ε ∈ Ioo (0 : ℝ) ε₁, ∀ n : ℕ, 1 ≤ n →
        P.real {ω | 0 < empScore X n ε ω} ≤
          Real.exp (-((n : ℝ) * expectedScore m ε ^ 2 / (2 * scoreVariance m ε)) *
            (1 + expectedScore m ε / (2 * scoreVariance m ε))) := by
  have hH0 : 0 < scoreVariance m 0 := scoreVariance_zero_pos hm
  have hG_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), -expectedScore m ε ≤ 1 / 2 :=
    (tendsto_expectedScore_zero hm).neg.eventually (Iic_mem_nhds (by norm_num))
  have hH_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), scoreVariance m 0 / 2 ≤ scoreVariance m ε :=
    (tendsto_scoreVariance_zero hm).eventually (Ici_mem_nhds (by linarith))
  have hratio_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), -expectedScore m ε ≤ scoreVariance m ε := by
    have hdiff : Tendsto (fun ε ↦ scoreVariance m ε + expectedScore m ε)
        (𝓝[>] (0 : ℝ)) (𝓝 (scoreVariance m 0 + 0)) :=
      (tendsto_scoreVariance_zero hm).add (tendsto_expectedScore_zero hm)
    filter_upwards [hdiff.eventually
      (Ici_mem_nhds (by linarith : (0 : ℝ) < scoreVariance m 0 + 0))] with ε hε
    linarith
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hG_ev.and (hH_ev.and hratio_ev)))
  refine ⟨ε₁, hε₁, fun {Ω} _ {P} _ {X} hX hInd hlaw ε ⟨hε_pos, hε_lt⟩ n hn ↦ ?_⟩
  have hmem := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_lt) hε_pos
  rcases hmem with ⟨hG_bd, hH_bd, hGH_bd⟩
  have hprops := centeredScore_properties hm hε_pos hG_bd hX hInd hlaw
  rcases hprops with ⟨hZm, hZi, hZid, hZb, hZ0, hZv⟩
  have hvar_pos : 0 < variance (fun ω ↦ scoreKernel (X 0 ω) ε - expectedScore m ε) P := by
    rw [hZv]; linarith
  have hx0 : 0 ≤ -expectedScore m ε := by linarith [expectedScore_neg_of_pos hm hε_pos]
  have hxM : -expectedScore m ε ≤
      variance (fun ω ↦ scoreKernel (X 0 ω) ε - expectedScore m ε) P / 1 := by
    rw [hZv, div_one]; exact hGH_bd
  have hpet := petrov_upper_tail_bounded_iid_strict hZm hZi hZid one_pos hZb hZ0 hvar_pos n
    hx0 hxM
  rw [set_pos_empScore_eq X hn m ε]
  refine hpet.trans_eq ?_
  rw [hZv]
  congr 1
  ring

/-- Uniform lower exponential tail bound for `P(D_n(ε) > 0)` valid for `ε ∈ (0, ε_η)` and
`C_η ≤ n * G_m(ε)^2`. -/
theorem empScore_pos_lower_exp_tail_uniform {m : ℝ} (hm : 1 / 2 < m) {η : ℝ} (hη : 0 < η) :
    ∃ ε_η > 0, ∃ C_η > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : ℕ → Ω → ℝ}, (∀ i, Measurable (X i)) → iIndepFun X P →
        (∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) →
        ∀ ε ∈ Ioo (0 : ℝ) ε_η, ∀ n : ℕ, C_η ≤ (n : ℝ) * expectedScore m ε ^ 2 →
          Real.exp (-((n : ℝ) * expectedScore m ε ^ 2 / (2 * scoreVariance m ε)) * (1 + η)) ≤
            P.real {ω | 0 < empScore X n ε ω} := by
  have hH0 : 0 < scoreVariance m 0 := scoreVariance_zero_pos hm
  let δ : ℝ := min 1 (η / (6 * (1 + η)))
  let η' : ℝ := η / 2
  have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδ_le_frac : δ ≤ η / (6 * (1 + η)) := min_le_right _ _
  have hη' : 0 < η' := by positivity
  have hprod_le : (1 + δ) ^ 2 * (1 + η') ≤ 1 + η := by
    have hsq : (1 + δ) ^ 2 ≤ 1 + 3 * δ := by nlinarith
    have h3δ : 3 * δ ≤ η / (2 * (1 + η)) := by
      have hmul := mul_le_mul_of_nonneg_left hδ_le_frac (by norm_num : (0 : ℝ) ≤ 3)
      refine hmul.trans_eq ?_
      have : 1 + η ≠ 0 := by linarith
      field_simp [this]; norm_num
    have h1 : 1 + 3 * δ ≤ 1 + η / (2 * (1 + η)) := by linarith
    have hmul1 : (1 + δ) ^ 2 * (1 + η') ≤ (1 + η / (2 * (1 + η))) * (1 + η / 2) :=
      mul_le_mul (hsq.trans h1) le_rfl (by linarith) (by positivity)
    have hdiv : (1 + η / 2) / (1 + η) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hid : (1 + η / (2 * (1 + η))) * (1 + η / 2) =
        1 + η / 2 + (η / 2) * ((1 + η / 2) / (1 + η)) := by
      have : 1 + η ≠ 0 := by linarith
      field_simp [this]
    nlinarith [mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ η / 2)]
  obtain ⟨r, hr, C, hC, hunif⟩ :=
    petrov_lower_tail_bounded_iid_uniform (M := 1) (σ0sq := scoreVariance m 0 / 2) (η := η')
      one_pos (by positivity) hη'
  have hG_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), -expectedScore m ε ≤ 1 / 2 :=
    (tendsto_expectedScore_zero hm).neg.eventually (Iic_mem_nhds (by norm_num))
  have hH_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), scoreVariance m 0 / 2 ≤ scoreVariance m ε :=
    (tendsto_scoreVariance_zero hm).eventually (Ici_mem_nhds (by linarith))
  have hGr_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (1 + δ) * (-expectedScore m ε) ≤ r := by
    have hlim : Tendsto (fun ε ↦ (1 + δ) * (-expectedScore m ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [neg_zero, mul_zero] using (tendsto_expectedScore_zero hm).neg.const_mul (1 + δ)
    exact hlim.eventually (Iic_mem_nhds hr)
  obtain ⟨ε_η, hε_η, hball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hG_ev.and (hH_ev.and hGr_ev)))
  refine ⟨ε_η, hε_η, C, hC, fun {Ω} _ {P} _ {X} hX hInd hlaw ε ⟨hε_pos, hε_lt⟩ n hCnx ↦ ?_⟩
  have hn : 1 ≤ n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hCnx; linarith
  have hmem := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_lt) hε_pos
  rcases hmem with ⟨hG_bd, hH_bd, hGr_bd⟩
  have hprops := centeredScore_properties hm hε_pos hG_bd hX hInd hlaw
  rcases hprops with ⟨hZm, hZi, hZid, hZb, hZ0, hZv⟩
  have hG_neg : expectedScore m ε < 0 := expectedScore_neg_of_pos hm hε_pos
  let x' : ℝ := (1 + δ) * (-expectedScore m ε)
  have hx'_pos : 0 < x' := mul_pos (by linarith) (neg_pos.mpr hG_neg)
  have hCnx' : C ≤ (n : ℝ) * x' ^ 2 := by
    have h1 : (1 : ℝ) ≤ (1 + δ) ^ 2 := by nlinarith
    have h2 : expectedScore m ε ^ 2 ≤ x' ^ 2 := by
      rw [show x' ^ 2 = (1 + δ) ^ 2 * expectedScore m ε ^ 2 by dsimp [x']; ring]
      exact le_mul_of_one_le_left (sq_nonneg _) h1
    exact hCnx.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n))
  have hlow := hunif hZm hZi hZid hZb hZ0 (by rw [hZv]; exact hH_bd) hx'_pos hGr_bd hCnx'
  rw [hZv] at hlow
  have hexp_le :
      Real.exp (-((n : ℝ) * expectedScore m ε ^ 2 / (2 * scoreVariance m ε)) * (1 + η)) ≤
        Real.exp (-((n : ℝ) * x' ^ 2 / (2 * scoreVariance m ε)) * (1 + η')) := by
    refine Real.exp_le_exp.mpr ?_
    have hH_pos : 0 < scoreVariance m ε := lt_of_lt_of_le (by positivity) hH_bd
    have hcoeff : 0 ≤ (n : ℝ) * expectedScore m ε ^ 2 / (2 * scoreVariance m ε) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hprod_le hcoeff
    have heq : ((n : ℝ) * x' ^ 2 / (2 * scoreVariance m ε)) * (1 + η') =
        ((n : ℝ) * expectedScore m ε ^ 2 / (2 * scoreVariance m ε)) *
          ((1 + δ) ^ 2 * (1 + η')) := by
      dsimp [x']; ring
    linarith
  have hsub :
      {ω | (n : ℝ) * x' ≤
          ∑ i ∈ Finset.range n, (scoreKernel (X i ω) ε - expectedScore m ε)} ⊆
        {ω | 0 < empScore X n ε ω} := by
    rw [set_pos_empScore_eq X hn m ε]
    intro ω hω
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlt : (n : ℝ) * (-expectedScore m ε) < (n : ℝ) * x' := by
      dsimp [x']
      have : -expectedScore m ε < (1 + δ) * (-expectedScore m ε) := by nlinarith
      exact mul_lt_mul_of_pos_left this hn_pos
    exact lt_of_lt_of_le hlt hω
  exact hexp_le.trans (hlow.trans (measureReal_mono hsub))

/-- Fixed-`ε` lower exponential tail bound for `P(D_n(ε) > 0)`. -/
theorem empScore_pos_lower_exp_tail {m : ℝ} (hm : 1 / 2 < m) {η : ℝ} (hη : 0 < η) :
    ∃ ε_η > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {X : ℕ → Ω → ℝ}, (∀ i, Measurable (X i)) → iIndepFun X P →
      (∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) →
      ∀ ε ∈ Ioo (0 : ℝ) ε_η, ∃ N : ℕ, ∀ n ≥ N,
        Real.exp (-((n : ℝ) * expectedScore m ε ^ 2 / (2 * scoreVariance m ε)) * (1 + η)) ≤
          P.real {ω | 0 < empScore X n ε ω} := by
  obtain ⟨ε_η, hε_η, C_η, _, hunif⟩ := empScore_pos_lower_exp_tail_uniform hm hη
  refine ⟨ε_η, hε_η, fun {Ω} _ {P} _ {X} hX hInd hlaw ε hε ↦ ?_⟩
  have hG_sq : 0 < expectedScore m ε ^ 2 :=
    sq_pos_of_ne_zero (expectedScore_neg_of_pos hm hε.1).ne
  refine ⟨⌈C_η / expectedScore m ε ^ 2⌉₊ + 1, fun n hn ↦ ?_⟩
  have hCnx : C_η ≤ (n : ℝ) * expectedScore m ε ^ 2 := (div_le_iff₀ hG_sq).mp
    ((Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hn))
  exact hunif hX hInd hlaw ε hε n hCnx

end EmpiricalScoreTails

/-! ### 3. Rate Functions, Quantitative MLE Tail Bound, and Two-Sided Estimates -/

section QuantitativeBounds

private def scoreUpperRate (m ε : ℝ) : ℝ :=
  (expectedScore m ε ^ 2 / (2 * scoreVariance m ε)) *
    (1 + expectedScore m ε / (2 * scoreVariance m ε))

private def scoreLowerRate (m η ε : ℝ) : ℝ :=
  (expectedScore m ε ^ 2 / (2 * scoreVariance m ε)) * (1 + η)

private lemma tendsto_scoreUpperRate_div_sq {m : ℝ} (hm : 1 / 2 < m) :
    Tendsto (fun ε ↦ scoreUpperRate m ε / ε ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (fisherInfo m / 2)) := by
  have h := (score_ratio_asymptotic_zero hm).div_const 2
  refine h.congr fun ε ↦ ?_
  dsimp [scoreUpperRate]
  ring

private lemma tendsto_scoreUpperRate_zero {m : ℝ} (hm : 1 / 2 < m) :
    Tendsto (fun ε ↦ scoreUpperRate m ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hprod := (tendsto_scoreUpperRate_div_sq hm).mul (hid.pow 2)
  rw [zero_pow two_ne_zero, mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  field_simp [hε.ne']

private lemma tendsto_scoreLowerRate_div_sq {m η : ℝ} (hm : 1 / 2 < m) :
    Tendsto (fun ε ↦ scoreLowerRate m η ε / ε ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 ((fisherInfo m / 2) * (1 + η))) := by
  have hH0 : 0 < scoreVariance m 0 := scoreVariance_zero_pos hm
  have hfactor : Tendsto (fun ε ↦ 1 + expectedScore m ε / (2 * scoreVariance m ε))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    have h : Tendsto (fun ε ↦ (1 : ℝ) + expectedScore m ε / (2 * scoreVariance m ε))
        (𝓝[>] (0 : ℝ)) (𝓝 (1 + 0 / (2 * scoreVariance m 0))) :=
      tendsto_const_nhds.add
        ((tendsto_expectedScore_zero hm).div ((tendsto_scoreVariance_zero hm).const_mul 2)
          (by positivity))
    simpa only [zero_div, add_zero] using h
  have hdiv : Tendsto
      (fun ε ↦ (scoreUpperRate m ε / ε ^ 2) /
        (1 + expectedScore m ε / (2 * scoreVariance m ε)) * (1 + η))
      (𝓝[>] (0 : ℝ)) (𝓝 ((fisherInfo m / 2 / 1) * (1 + η))) :=
    ((tendsto_scoreUpperRate_div_sq hm).div hfactor one_ne_zero).mul_const (1 + η)
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hfactor.eventually_ne one_ne_zero,
    (tendsto_scoreVariance_zero hm).eventually_ne hH0.ne',
    self_mem_nhdsWithin] with ε hne hH (hε : 0 < ε)
  have hsum : 2 * scoreVariance m ε + expectedScore m ε ≠ 0 := by
    intro h0
    apply hne
    field_simp [hH]
    linarith
  simp only [scoreUpperRate, scoreLowerRate]
  field_simp [hsum, hH, hε.ne']

private lemma tendsto_scoreLowerRate_zero {m η : ℝ} (hm : 1 / 2 < m) :
    Tendsto (fun ε ↦ scoreLowerRate m η ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hprod := (tendsto_scoreLowerRate_div_sq (η := η) hm).mul (hid.pow 2)
  rw [zero_pow two_ne_zero, mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  field_simp [hε.ne']

/-- Quantitative exponential-plus-remainder upper tail bound for the location MLE. -/
theorem mle_tail_quantitative_bound {m : ℝ} (hm : 1 / 2 < m) :
    ∃ ε₃ > 0, ∃ c₁₄ > 0, ∃ c₁₅ > 0, ∃ N₂ : ℕ, 1 ≤ N₂ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : ℕ → Ω → ℝ} {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ},
        IsLocationMLEFamily m θhat → (∀ i, Measurable (X i)) → iIndepFun X P →
        (∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) →
        ∀ n ≥ N₂, ∀ s ∈ Ioo (0 : ℝ) (2 * ε₃),
          P.real {ω | s < mleEval θhat X n ω} ≤
            Real.exp (-(fisherInfo m / 4) * s ^ 2 * (n : ℝ)) + c₁₄ * Real.exp (-c₁₅ * (n : ℝ)) := by
  have hI_pos : 0 < fisherInfo m := by
    rw [fisherInfo_apply]
    exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), fisherInfo m / 4 ≤ scoreUpperRate m s / s ^ 2 :=
    (tendsto_scoreUpperRate_div_sq hm).eventually (Ici_mem_nhds (by linarith))
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  obtain ⟨ε₁, hε₁, hscore_up⟩ := empScore_pos_upper_exp_tail hm
  obtain ⟨c₉, hc₉, c₁₀, hc₁₀, hcomp⟩ := abs_prob_mle_gt_sub_score_gt_exp_le hm
  have hr2 : 0 < rM2 m := rM2_pos hm
  let ε₃ : ℝ := min (min ε₀ ε₁) (rM2 m) / 2
  have hε₃ : 0 < ε₃ := by positivity
  refine ⟨ε₃, hε₃, 2 * c₉, by positivity, c₁₀, hc₁₀, 1, le_rfl,
    fun {Ω} _ {P} _ {X} {θhat} hMLE hX hInd hlaw n hn s ⟨hs_pos, hs_lt⟩ ↦ ?_⟩
  have hs_2ε₃ : s < min (min ε₀ ε₁) (rM2 m) := by dsimp [ε₃] at hs_lt; linarith
  have hs_ε₀ : s < ε₀ := lt_of_lt_of_le hs_2ε₃ ((min_le_left _ _).trans (min_le_left _ _))
  have hs_ε₁ : s < ε₁ := lt_of_lt_of_le hs_2ε₃ ((min_le_left _ _).trans (min_le_right _ _))
  have hs_rM2 : s ≤ rM2 m := (lt_of_lt_of_le hs_2ε₃ (min_le_right _ _)).le
  have hdiff := (abs_sub_le_iff.mp (hcomp hMLE hX hInd hlaw s ⟨by linarith, hs_rM2⟩ n hn)).1
  have hscore := hscore_up hX hInd hlaw s ⟨hs_pos, hs_ε₁⟩ n hn
  have hrate : fisherInfo m / 4 * s ^ 2 ≤ scoreUpperRate m s := by
    have h1 := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]; exact hs_ε₀) hs_pos
    exact (le_div_iff₀ (sq_pos_of_pos hs_pos)).mp h1
  have hexp_le : Real.exp (-((n : ℝ) * scoreUpperRate m s)) ≤
      Real.exp (-(fisherInfo m / 4) * s ^ 2 * (n : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hscore' : P.real {ω | 0 < empScore X n s ω} ≤ Real.exp (-((n : ℝ) * scoreUpperRate m s)) :=
    hscore.trans_eq (by dsimp [scoreUpperRate]; congr 1; ring)
  linarith

private lemma mle_abs_upper_exp_bound {m : ℝ} (hm : 1 / 2 < m) :
    ∃ ε_u > 0, ∃ C_u > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : ℕ → Ω → ℝ} {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ},
        IsLocationMLEFamily m θhat → (∀ i, Measurable (X i)) → iIndepFun X P →
        (∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) →
        ∀ ε ∈ Ioo (0 : ℝ) ε_u, ∀ n : ℕ, 1 ≤ n →
          P.real {ω | ε < |mleEval θhat X n ω|} ≤
            C_u * Real.exp (-((n : ℝ) * scoreUpperRate m ε)) := by
  obtain ⟨ε₁, hε₁, hscore_up⟩ := empScore_pos_upper_exp_tail hm
  obtain ⟨c₉₁, hc₉₁, c₁₀₁, hc₁₀₁, hpos_comp⟩ := abs_prob_mle_gt_sub_score_gt_exp_le hm
  obtain ⟨c₉₂, hc₉₂, c₁₀₂, hc₁₀₂, hneg_comp⟩ := abs_prob_mle_lt_neg_sub_score_lt_exp_le hm
  let c₉ : ℝ := max c₉₁ c₉₂
  let c₁₀ : ℝ := min c₁₀₁ c₁₀₂
  have hc₉ : 0 < c₉ := lt_of_lt_of_le hc₉₁ (le_max_left _ _)
  have hc₁₀ : 0 < c₁₀ := lt_min hc₁₀₁ hc₁₀₂
  have hr2 : 0 < rM2 m := rM2_pos hm
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), scoreUpperRate m ε ≤ c₁₀ :=
    (tendsto_scoreUpperRate_zero hm).eventually (Iic_mem_nhds hc₁₀)
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  let ε_u : ℝ := min (min ε₁ (rM2 m)) ε₀
  have hε_u : 0 < ε_u := lt_min (lt_min hε₁ hr2) hε₀
  refine ⟨ε_u, hε_u, 2 + 4 * c₉, by positivity,
    fun {Ω} _ {P} _ {X} {θhat} hMLE hX hInd hlaw ε ⟨hε_pos, hε_lt⟩ n hn ↦ ?_⟩
  have hε_ε₁ : ε < ε₁ := lt_of_lt_of_le hε_lt ((min_le_left _ _).trans (min_le_left _ _))
  have hε_rM2 : ε ≤ rM2 m := (lt_of_lt_of_le hε_lt ((min_le_left _ _).trans (min_le_right _ _))).le
  have hε_ε₀ : ε < ε₀ := lt_of_lt_of_le hε_lt (min_le_right _ _)
  have hrate : scoreUpperRate m ε ≤ c₁₀ :=
    hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_ε₀) hε_pos
  have hexp_c10 : Real.exp (-c₁₀ * (n : ℝ)) ≤ Real.exp (-((n : ℝ) * scoreUpperRate m ε)) := by
    refine Real.exp_le_exp.mpr ?_
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hε_Icc : ε ∈ Icc (-rM2 m) (rM2 m) := ⟨by linarith, hε_rM2⟩
  have hpos_mle : P.real {ω | ε < mleEval θhat X n ω} ≤
      Real.exp (-((n : ℝ) * scoreUpperRate m ε)) + 2 * c₉₁ * Real.exp (-c₁₀₁ * (n : ℝ)) := by
    have h1 := (abs_sub_le_iff.mp (hpos_comp hMLE hX hInd hlaw ε hε_Icc n hn)).1
    have h2 := hscore_up hX hInd hlaw ε ⟨hε_pos, hε_ε₁⟩ n hn
    have h2' : P.real {ω | 0 < empScore X n ε ω} ≤
        Real.exp (-((n : ℝ) * scoreUpperRate m ε)) :=
      h2.trans_eq (by dsimp [scoreUpperRate]; congr 1; ring)
    linarith
  have hneg_mle : P.real {ω | mleEval θhat X n ω < -ε} ≤
      Real.exp (-((n : ℝ) * scoreUpperRate m ε)) + 2 * c₉₂ * Real.exp (-c₁₀₂ * (n : ℝ)) := by
    have h1 := (abs_sub_le_iff.mp (hneg_comp hMLE hX hInd hlaw ε hε_Icc n hn)).1
    have hset : {ω | empScore X n (-ε) ω < 0} =
        {ω | 0 < empScore (fun i ω ↦ -X i ω) n ε ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, empScore_neg_eq, neg_pos]
    have h2 := hscore_up (fun i ↦ (hX i).neg) (iIndepFun_neg hInd)
      (hasLaw_neg_pearsonVIIMeasure hX hlaw) ε ⟨hε_pos, hε_ε₁⟩ n hn
    have h2' : P.real {ω | empScore X n (-ε) ω < 0} ≤
        Real.exp (-((n : ℝ) * scoreUpperRate m ε)) := by
      rw [hset]
      exact h2.trans_eq (by dsimp [scoreUpperRate]; congr 1; ring)
    linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have he1 : Real.exp (-c₁₀₁ * (n : ℝ)) ≤ Real.exp (-c₁₀ * (n : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left c₁₀₁ c₁₀₂])
  have he2 : Real.exp (-c₁₀₂ * (n : ℝ)) ≤ Real.exp (-c₁₀ * (n : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right c₁₀₁ c₁₀₂])
  have hsub : {ω | ε < |mleEval θhat X n ω|} ⊆
      {ω | ε < mleEval θhat X n ω} ∪ {ω | mleEval θhat X n ω < -ε} := fun ω hω ↦ by
    rcases lt_abs.mp (Set.mem_ofPred_eq.mp hω) with hgt | hlt
    · exact Or.inl (Set.mem_ofPred_eq.mpr hgt)
    · exact Or.inr (Set.mem_ofPred_eq.mpr (by linarith))
  calc P.real {ω | ε < |mleEval θhat X n ω|}
      ≤ P.real ({ω | ε < mleEval θhat X n ω} ∪ {ω | mleEval θhat X n ω < -ε}) :=
        measureReal_mono hsub
    _ ≤ P.real {ω | ε < mleEval θhat X n ω} + P.real {ω | mleEval θhat X n ω < -ε} :=
        measureReal_union_le _ _
    _ ≤ (Real.exp (-((n : ℝ) * scoreUpperRate m ε)) + 2 * c₉₁ * Real.exp (-c₁₀₁ * (n : ℝ))) +
          (Real.exp (-((n : ℝ) * scoreUpperRate m ε)) + 2 * c₉₂ * Real.exp (-c₁₀₂ * (n : ℝ))) :=
        add_le_add hpos_mle hneg_mle
    _ ≤ 2 * Real.exp (-((n : ℝ) * scoreUpperRate m ε)) +
          4 * c₉ * Real.exp (-((n : ℝ) * scoreUpperRate m ε)) := by
        have hm1 :
            c₉₁ * Real.exp (-c₁₀₁ * (n : ℝ)) ≤ c₉ * Real.exp (-((n : ℝ) * scoreUpperRate m ε)) :=
          mul_le_mul (le_max_left _ _) (he1.trans hexp_c10) (Real.exp_pos _).le hc₉.le
        have hm2 :
            c₉₂ * Real.exp (-c₁₀₂ * (n : ℝ)) ≤ c₉ * Real.exp (-((n : ℝ) * scoreUpperRate m ε)) :=
          mul_le_mul (le_max_right _ _) (he2.trans hexp_c10) (Real.exp_pos _).le hc₉.le
        linarith
    _ = (2 + 4 * c₉) * Real.exp (-((n : ℝ) * scoreUpperRate m ε)) := by ring

private lemma mle_abs_lower_exp_bound_uniform {m : ℝ} (hm : 1 / 2 < m) {η : ℝ} (hη : 0 < η) :
    ∃ ε_l > 0, ∃ C_l > 0, ∃ N_l : ℕ, 1 ≤ N_l ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : ℕ → Ω → ℝ} {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ},
        IsLocationMLEFamily m θhat → (∀ i, Measurable (X i)) → iIndepFun X P →
        (∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) →
        ∀ ε ∈ Ioo (0 : ℝ) ε_l, ∀ n : ℕ, N_l ≤ n → C_l ≤ (n : ℝ) * expectedScore m ε ^ 2 →
          (1 / 2 : ℝ) * Real.exp (-((n : ℝ) * scoreLowerRate m η ε)) ≤
            P.real {ω | ε < |mleEval θhat X n ω|} := by
  obtain ⟨ε_η, hε_η, C_η, hC_η, hscore_lo⟩ := empScore_pos_lower_exp_tail_uniform hm hη
  obtain ⟨c₉, hc₉, c₁₀, hc₁₀, hpos_comp⟩ := abs_prob_mle_gt_sub_score_gt_exp_le hm
  have hr2 : 0 < rM2 m := rM2_pos hm
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), scoreLowerRate m η ε ≤ c₁₀ / 2 :=
    (tendsto_scoreLowerRate_zero (η := η) hm).eventually (Iic_mem_nhds (by positivity))
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  let ε_l : ℝ := min (min ε_η (rM2 m)) ε₀
  have hε_l : 0 < ε_l := lt_min (lt_min hε_η hr2) hε₀
  let N_l : ℕ := ⌈Real.log (max (4 * c₉) 1) / (c₁₀ / 2)⌉₊ + 1
  refine ⟨ε_l, hε_l, C_η, hC_η, N_l, Nat.le_add_left 1 _,
    fun {Ω} _ {P} _ {X} {θhat} hMLE hX hInd hlaw ε ⟨hε_pos, hε_lt⟩ n hnN hCnx ↦ ?_⟩
  have hε_η' : ε < ε_η := lt_of_lt_of_le hε_lt ((min_le_left _ _).trans (min_le_left _ _))
  have hε_rM2 : ε ≤ rM2 m := (lt_of_lt_of_le hε_lt ((min_le_left _ _).trans (min_le_right _ _))).le
  have hε_ε₀ : ε < ε₀ := lt_of_lt_of_le hε_lt (min_le_right _ _)
  have hrate : scoreLowerRate m η ε ≤ c₁₀ / 2 :=
    hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_ε₀) hε_pos
  have hn1 : 1 ≤ n := le_trans (Nat.le_add_left 1 _) hnN
  have hlog_le : Real.log (max (4 * c₉) 1) ≤ (n : ℝ) * (c₁₀ / 2) :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < c₁₀ / 2)).mp
      ((Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hnN))
  have hgap : c₁₀ / 2 ≤ c₁₀ - scoreLowerRate m η ε := by linarith
  have hexp_ge : 4 * c₉ ≤ Real.exp ((n : ℝ) * (c₁₀ - scoreLowerRate m η ε)) := by
    have h1 : Real.log (max (4 * c₉) 1) ≤ (n : ℝ) * (c₁₀ - scoreLowerRate m η ε) :=
      hlog_le.trans (mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg n))
    have h2 : max (4 * c₉) 1 ≤ Real.exp ((n : ℝ) * (c₁₀ - scoreLowerRate m η ε)) := by
      calc max (4 * c₉) 1 = Real.exp (Real.log (max (4 * c₉) 1)) :=
            (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _))).symm
        _ ≤ Real.exp ((n : ℝ) * (c₁₀ - scoreLowerRate m η ε)) := Real.exp_le_exp.mpr h1
    exact (le_max_left _ _).trans h2
  have hrem_le : 2 * c₉ * Real.exp (-c₁₀ * (n : ℝ)) ≤
      (1 / 2 : ℝ) * Real.exp (-((n : ℝ) * scoreLowerRate m η ε)) := by
    have hmul := mul_le_mul_of_nonneg_right hexp_ge
      (by positivity : 0 ≤ (1 / 2 : ℝ) * Real.exp (-c₁₀ * (n : ℝ)))
    have hL : 4 * c₉ * ((1 / 2 : ℝ) * Real.exp (-c₁₀ * (n : ℝ))) =
        2 * c₉ * Real.exp (-c₁₀ * (n : ℝ)) := by ring
    have hR : Real.exp ((n : ℝ) * (c₁₀ - scoreLowerRate m η ε)) *
          ((1 / 2 : ℝ) * Real.exp (-c₁₀ * (n : ℝ))) =
        (1 / 2 : ℝ) * Real.exp (-((n : ℝ) * scoreLowerRate m η ε)) := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    linarith
  have hscore := hscore_lo hX hInd hlaw ε ⟨hε_pos, hε_η'⟩ n hCnx
  have hscore' : Real.exp (-((n : ℝ) * scoreLowerRate m η ε)) ≤
      P.real {ω | 0 < empScore X n ε ω} :=
    (le_of_eq (by dsimp [scoreLowerRate]; congr 1; ring)).trans hscore
  have hdiff := (abs_sub_le_iff.mp
    (hpos_comp hMLE hX hInd hlaw ε ⟨by linarith, hε_rM2⟩ n hn1)).2
  have hsub : {ω | ε < mleEval θhat X n ω} ⊆ {ω | ε < |mleEval θhat X n ω|} :=
    fun ω hω ↦ Set.mem_ofPred_eq.mpr (lt_of_lt_of_le (Set.mem_ofPred_eq.mp hω) (le_abs_self _))
  exact (by linarith : (1 / 2 : ℝ) * Real.exp (-((n : ℝ) * scoreLowerRate m η ε)) ≤
    P.real {ω | ε < mleEval θhat X n ω}).trans (measureReal_mono hsub)

end QuantitativeBounds

/-! ### 4. Moderate Deviations for the Empirical Score -/

section ScoreModerateDeviations

private lemma tendsto_div_a_nhdsGT_zero {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n)
    (ha_top : Tendsto a atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ ε / a n) atTop (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
    (Eventually.of_forall fun n ↦ div_pos hε (ha_pos n))
  exact tendsto_const_nhds.div_atTop ha_top

private lemma tendsto_nat_div_a_sq_atTop {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n)
    (ha_sqrt : Tendsto (fun n ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / (a n) ^ 2) atTop atTop := by
  have hwithin : Tendsto (fun n ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_sqrt ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact div_pos (ha_pos n) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
  have hinv : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) / a n) atTop atTop := by
    have h1 := tendsto_inv_nhdsGT_zero.comp hwithin
    refine h1.congr fun n ↦ ?_
    simp [Function.comp_apply, inv_div]
  have hsq : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ) / a n) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (two_ne_zero)).comp hinv
  refine hsq.congr fun n ↦ ?_
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

private lemma tendsto_a_sq_mul_scoreUpperRate {m : ℝ} (hm : 1 / 2 < m) {a : ℕ → ℝ}
    (ha_pos : ∀ n, 0 < a n) (ha_top : Tendsto a atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (a n) ^ 2 * scoreUpperRate m (ε / a n)) atTop
      (𝓝 ((fisherInfo m / 2) * ε ^ 2)) := by
  have h1 := ((tendsto_scoreUpperRate_div_sq hm).comp
    (tendsto_div_a_nhdsGT_zero ha_pos ha_top hε)).const_mul (ε ^ 2)
  rw [mul_comm (ε ^ 2) (fisherInfo m / 2)] at h1
  refine h1.congr fun n ↦ ?_
  have ha0 : a n ≠ 0 := (ha_pos n).ne'
  simp only [Function.comp_apply]
  field_simp [hε.ne', ha0]

private lemma tendsto_a_sq_mul_scoreLowerRate {m η : ℝ} (hm : 1 / 2 < m) {a : ℕ → ℝ}
    (ha_pos : ∀ n, 0 < a n) (ha_top : Tendsto a atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (a n) ^ 2 * scoreLowerRate m η (ε / a n)) atTop
      (𝓝 ((fisherInfo m / 2) * ε ^ 2 * (1 + η))) := by
  have h1 := ((tendsto_scoreLowerRate_div_sq (η := η) hm).comp
    (tendsto_div_a_nhdsGT_zero ha_pos ha_top hε)).const_mul (ε ^ 2)
  have hlim : ε ^ 2 * ((fisherInfo m / 2) * (1 + η)) = (fisherInfo m / 2) * ε ^ 2 * (1 + η) := by
    ring
  rw [hlim] at h1
  refine h1.congr fun n ↦ ?_
  have ha0 : a n ≠ 0 := (ha_pos n).ne'
  simp only [Function.comp_apply]
  field_simp [hε.ne', ha0]

private lemma tendsto_nat_mul_expectedScore_sq_atTop {m : ℝ} (hm : 1 / 2 < m) {a : ℕ → ℝ}
    (ha_pos : ∀ n, 0 < a n) (ha_top : Tendsto a atTop atTop)
    (ha_sqrt : Tendsto (fun n ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * expectedScore m (ε / a n) ^ 2) atTop atTop := by
  have hI_pos : 0 < fisherInfo m := by
    rw [fisherInfo_apply]
    exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hH0 : 0 < scoreVariance m 0 := scoreVariance_zero_pos hm
  have hdiv := tendsto_div_a_nhdsGT_zero ha_pos ha_top hε
  have hH : Tendsto (fun n ↦ scoreVariance m (ε / a n)) atTop (𝓝 (scoreVariance m 0)) :=
    (tendsto_scoreVariance_zero hm).comp hdiv
  have hrate := tendsto_a_sq_mul_scoreLowerRate (η := 1) hm ha_pos ha_top hε
  have hprod_lim : Tendsto (fun n ↦
      ((a n) ^ 2 * scoreLowerRate m 1 (ε / a n)) * scoreVariance m (ε / a n)) atTop
      (𝓝 ((fisherInfo m / 2 * ε ^ 2 * (1 + 1)) * scoreVariance m 0)) :=
    hrate.mul hH
  have hpos_lim : 0 < (fisherInfo m / 2 * ε ^ 2 * (1 + 1)) * scoreVariance m 0 := by positivity
  have hbig := (tendsto_nat_div_a_sq_atTop ha_pos ha_sqrt).atTop_mul_pos hpos_lim hprod_lim
  refine hbig.congr' ?_
  filter_upwards [hH.eventually_ne hH0.ne'] with n hHn
  have ha0 : a n ≠ 0 := (ha_pos n).ne'
  dsimp [scoreLowerRate]
  field_simp [ha0, hHn]
  ring

private lemma empScore_moderate_deviation_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n)
    (ha_top : Tendsto a atTop atTop)
    (ha_sqrt : Tendsto (fun n ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    (∀ᶠ n : ℕ in atTop,
      0 < P.real {ω | 0 < empScore X n (ε / a n) ω} ∧
        Real.log (P.real {ω | 0 < empScore X n (ε / a n) ω}) / ((n : ℝ) / (a n) ^ 2) ≤
          -((a n) ^ 2 * scoreUpperRate m (ε / a n))) ∧
      ∀ {η : ℝ}, 0 < η → ∀ᶠ n : ℕ in atTop,
        -((a n) ^ 2 * scoreLowerRate m η (ε / a n)) ≤
          Real.log (P.real {ω | 0 < empScore X n (ε / a n) ω}) / ((n : ℝ) / (a n) ^ 2) := by
  have hdiv := tendsto_div_a_nhdsGT_zero ha_pos ha_top hε
  have hG2 := tendsto_nat_mul_expectedScore_sq_atTop hm ha_pos ha_top ha_sqrt hε
  have hlo : ∀ {η : ℝ}, 0 < η → ∀ᶠ n : ℕ in atTop,
      Real.exp (-((n : ℝ) * scoreLowerRate m η (ε / a n))) ≤
        P.real {ω | 0 < empScore X n (ε / a n) ω} ∧
        -((a n) ^ 2 * scoreLowerRate m η (ε / a n)) ≤
          Real.log (P.real {ω | 0 < empScore X n (ε / a n) ω}) / ((n : ℝ) / (a n) ^ 2) := by
    intro η hη
    obtain ⟨ε_η, hε_η, C_η, _, hunif⟩ := empScore_pos_lower_exp_tail_uniform hm hη
    filter_upwards [Filter.eventually_ge_atTop 1,
      hdiv.eventually (Ioo_mem_nhdsGT hε_η), hG2.eventually_ge_atTop C_η] with n hn hmem hCnx
    have hlow := hunif hX hInd hlaw (ε / a n) hmem n hCnx
    have hlow' : Real.exp (-((n : ℝ) * scoreLowerRate m η (ε / a n))) ≤
        P.real {ω | 0 < empScore X n (ε / a n) ω} :=
      (le_of_eq (by dsimp [scoreLowerRate]; congr 1; ring)).trans hlow
    have hlog := Real.log_le_log (Real.exp_pos _) hlow'
    rw [Real.log_exp] at hlog
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have ha0 : 0 < a n := ha_pos n
    have hd_pos : 0 < (n : ℝ) / (a n) ^ 2 := by positivity
    have hdiv_le : (-((n : ℝ) * scoreLowerRate m η (ε / a n))) / ((n : ℝ) / (a n) ^ 2) ≤
        Real.log (P.real {ω | 0 < empScore X n (ε / a n) ω}) / ((n : ℝ) / (a n) ^ 2) :=
      div_le_div_of_nonneg_right hlog hd_pos.le
    have heq : (-((n : ℝ) * scoreLowerRate m η (ε / a n))) / ((n : ℝ) / (a n) ^ 2) =
        -((a n) ^ 2 * scoreLowerRate m η (ε / a n)) := by
      field_simp [hn0.ne', ha0.ne']
    exact ⟨hlow', heq ▸ hdiv_le⟩
  refine ⟨?_, fun hη ↦ (hlo hη).mono fun _ h ↦ h.2⟩
  obtain ⟨ε₁, hε₁, hup⟩ := empScore_pos_upper_exp_tail hm
  filter_upwards [Filter.eventually_ge_atTop 1,
    hdiv.eventually (Ioo_mem_nhdsGT hε₁), hlo zero_lt_one] with n hn hmem ⟨hlow, _⟩
  have hpos : 0 < P.real {ω | 0 < empScore X n (ε / a n) ω} := lt_of_lt_of_le (Real.exp_pos _) hlow
  have hupper : P.real {ω | 0 < empScore X n (ε / a n) ω} ≤
      Real.exp (-((n : ℝ) * scoreUpperRate m (ε / a n))) := by
    have h := hup hX hInd hlaw (ε / a n) hmem n hn
    exact h.trans_eq (by dsimp [scoreUpperRate]; congr 1; ring)
  have hlog := Real.log_le_log hpos hupper
  rw [Real.log_exp] at hlog
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have ha0 : 0 < a n := ha_pos n
  have hd_pos : 0 < (n : ℝ) / (a n) ^ 2 := by positivity
  have hdiv_le := div_le_div_of_nonneg_right hlog hd_pos.le
  have heq : (-((n : ℝ) * scoreUpperRate m (ε / a n))) / ((n : ℝ) / (a n) ^ 2) =
      -((a n) ^ 2 * scoreUpperRate m (ε / a n)) := by
    field_simp [hn0.ne', ha0.ne']
  exact ⟨hpos, heq ▸ hdiv_le⟩

private lemma le_of_forall_gt_le {a b : ℝ} (h : ∀ c, b < c → a ≤ c) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  obtain ⟨c, hbc, hca⟩ := exists_between hlt
  exact absurd (h c hbc) (not_le.mpr hca)

private lemma le_of_forall_lt_le {a b : ℝ} (h : ∀ c, c < a → c ≤ b) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  obtain ⟨c, hbc, hca⟩ := exists_between hlt
  exact absurd (h c hca) (not_le.mpr hbc)

/-- Moderate deviation upper bound for the empirical score. -/
theorem empScore_moderate_deviation_upper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n)
    (ha_top : Tendsto a atTop atTop)
    (ha_sqrt : Tendsto (fun n ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.limsup (fun n : ℕ ↦
      Real.log (P.real {ω | 0 < empScore X n (ε / a n) ω}) / ((n : ℝ) / (a n) ^ 2)) atTop ≤
      -(fisherInfo m / 2) * ε ^ 2 := by
  obtain ⟨hup, hlo⟩ := empScore_moderate_deviation_bounds hm hX hInd hlaw ha_pos ha_top ha_sqrt hε
  have hlo1 := hlo zero_lt_one
  have hlo_lim := (tendsto_a_sq_mul_scoreLowerRate (η := 1) hm ha_pos ha_top hε).neg
  have hup_lim := (tendsto_a_sq_mul_scoreUpperRate hm ha_pos ha_top hε).neg
  have hI_pos : 0 < fisherInfo m := by
    rw [fisherInfo_apply]
    exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hbdd_lo : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦
      Real.log (P.real {ω | 0 < empScore X n (ε / a n) ω}) / ((n : ℝ) / (a n) ^ 2)) := by
    let b : ℝ := -(fisherInfo m / 2 * ε ^ 2 * (1 + 1)) - 1
    have hb_lt : b < -(fisherInfo m / 2 * ε ^ 2 * (1 + 1)) := by dsimp [b]; linarith
    refine ⟨b, Filter.eventually_map.mpr ?_⟩
    filter_upwards [hlo1, hlo_lim.eventually (Ici_mem_nhds hb_lt)] with n hn hlim
    exact le_trans hlim hn
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
      Real.log (P.real {ω | 0 < empScore X n (ε / a n) ω}) / ((n : ℝ) / (a n) ^ 2)) :=
    hbdd_lo.isCoboundedUnder_le
  refine le_of_forall_gt_le fun c hc ↦ ?_
  have hc' : -(fisherInfo m / 2 * ε ^ 2) < c := by linarith
  have hlim_c : ∀ᶠ n : ℕ in atTop, -((a n) ^ 2 * scoreUpperRate m (ε / a n)) ≤ c :=
    hup_lim.eventually (Iic_mem_nhds hc')
  exact limsup_le_of_le hcobdd ((hup.and hlim_c).mono fun _ ⟨hn, hnc⟩ ↦ hn.2.trans hnc)

/-- Moderate deviation lower bound for the empirical score, together with eventual lower
boundedness so that the real-valued `Filter.liminf` is genuine (not the `sSup ∅ = 0` default). -/
theorem empScore_moderate_deviation_lower {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n)
    (ha_top : Tendsto a atTop atTop)
    (ha_sqrt : Tendsto (fun n ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦
      Real.log (P.real {ω | 0 < empScore X n (ε / a n) ω}) / ((n : ℝ) / (a n) ^ 2)) ∧
      -(fisherInfo m / 2) * ε ^ 2 ≤
        Filter.liminf (fun n : ℕ ↦
          Real.log (P.real {ω | 0 < empScore X n (ε / a n) ω}) / ((n : ℝ) / (a n) ^ 2)) atTop := by
  have hI_pos : 0 < fisherInfo m := by
    rw [fisherInfo_apply]
    exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hlo : ∀ {η : ℝ}, 0 < η → ∀ᶠ n : ℕ in atTop,
      -((a n) ^ 2 * scoreLowerRate m η (ε / a n)) ≤
        Real.log (P.real {ω | 0 < empScore X n (ε / a n) ω}) / ((n : ℝ) / (a n) ^ 2) :=
    fun hη ↦ (empScore_moderate_deviation_bounds hm hX hInd hlaw ha_pos ha_top ha_sqrt hε).2 hη
  have hbdd_lo : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦
      Real.log (P.real {ω | 0 < empScore X n (ε / a n) ω}) / ((n : ℝ) / (a n) ^ 2)) := by
    have hlo_lim := (tendsto_a_sq_mul_scoreLowerRate (η := 1) hm ha_pos ha_top hε).neg
    let b : ℝ := -(fisherInfo m / 2 * ε ^ 2 * (1 + 1)) - 1
    have hb_lt : b < -(fisherInfo m / 2 * ε ^ 2 * (1 + 1)) := by dsimp [b]; linarith
    refine ⟨b, Filter.eventually_map.mpr ?_⟩
    filter_upwards [hlo zero_lt_one, hlo_lim.eventually (Ici_mem_nhds hb_lt)] with n hn hlim
    exact le_trans hlim hn
  have hbdd_hi : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
      Real.log (P.real {ω | 0 < empScore X n (ε / a n) ω}) / ((n : ℝ) / (a n) ^ 2)) := by
    refine ⟨0, Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩)⟩
    have hp_le : P.real {ω | 0 < empScore X n (ε / a n) ω} ≤ 1 :=
      (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    have hlog_le : Real.log (P.real {ω | 0 < empScore X n (ε / a n) ω}) ≤ 0 := by
      rcases eq_or_lt_of_le (measureReal_nonneg (μ := P)
          (s := {ω | 0 < empScore X n (ε / a n) ω})) with h0 | hpos
      · rw [← h0, Real.log_zero]
      · exact Real.log_nonpos hpos.le hp_le
    exact div_nonpos_of_nonpos_of_nonneg hlog_le (by positivity)
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun n : ℕ ↦
      Real.log (P.real {ω | 0 < empScore X n (ε / a n) ω}) / ((n : ℝ) / (a n) ^ 2)) :=
    hbdd_hi.isCoboundedUnder_ge
  refine ⟨hbdd_lo, le_of_forall_lt_le fun c hc ↦ ?_⟩
  have hIε : 0 < (fisherInfo m / 2) * ε ^ 2 := by positivity
  let η : ℝ := (-(fisherInfo m / 2) * ε ^ 2 - c) / (2 * ((fisherInfo m / 2) * ε ^ 2))
  have hη : 0 < η := div_pos (by linarith) (by positivity)
  have hc_lt : c < -(fisherInfo m / 2 * ε ^ 2 * (1 + η)) := by
    have hmul : (fisherInfo m / 2) * ε ^ 2 * η = (-(fisherInfo m / 2) * ε ^ 2 - c) / 2 := by
      dsimp [η]; field_simp [hIε.ne']
    linarith
  have hlim := (tendsto_a_sq_mul_scoreLowerRate (η := η) hm ha_pos ha_top hε).neg
  have hlim_c : ∀ᶠ n : ℕ in atTop, c ≤ -((a n) ^ 2 * scoreLowerRate m η (ε / a n)) :=
    hlim.eventually (Ici_mem_nhds hc_lt)
  exact le_liminf_of_le hcobdd ((hlim_c.and (hlo hη)).mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2)

/-- Moderate deviation limit for the empirical score. -/
theorem empScore_moderate_deviation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n)
    (ha_top : Tendsto a atTop atTop)
    (ha_sqrt : Tendsto (fun n ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      Real.log (P.real {ω | 0 < empScore X n (ε / a n) ω}) / ((n : ℝ) / (a n) ^ 2))
      atTop (𝓝 (-(fisherInfo m / 2) * ε ^ 2)) := by
  have hbdd_hi : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
      Real.log (P.real {ω | 0 < empScore X n (ε / a n) ω}) / ((n : ℝ) / (a n) ^ 2)) := by
    refine ⟨0, Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩)⟩
    have hp_le : P.real {ω | 0 < empScore X n (ε / a n) ω} ≤ 1 :=
      (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    have hlog_le : Real.log (P.real {ω | 0 < empScore X n (ε / a n) ω}) ≤ 0 := by
      rcases eq_or_lt_of_le (measureReal_nonneg (μ := P)
          (s := {ω | 0 < empScore X n (ε / a n) ω})) with h0 | hpos
      · rw [← h0, Real.log_zero]
      · exact Real.log_nonpos hpos.le hp_le
    exact div_nonpos_of_nonpos_of_nonneg hlog_le (by positivity)
  obtain ⟨hbdd_lo, hinf_ge⟩ :=
    empScore_moderate_deviation_lower hm hX hInd hlaw ha_pos ha_top ha_sqrt hε
  exact tendsto_of_le_liminf_of_limsup_le hinf_ge
    (empScore_moderate_deviation_upper hm hX hInd hlaw ha_pos ha_top ha_sqrt hε)
    hbdd_hi hbdd_lo

end ScoreModerateDeviations

/-! ### 5. Bahadur Efficiency and Moderate Deviations for the Location MLE -/

section BahadurEfficiencyAndMDP

private lemma log_prob_mle_abs_le_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ) (X : ℕ → Ω → ℝ)
    (ε : ℝ) (n : ℕ) :
    Real.log (P.real {ω | ε < |mleEval θhat X n ω|}) / (n : ℝ) ≤ 0 := by
  have hp_le : P.real {ω | ε < |mleEval θhat X n ω|} ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hlog_le : Real.log (P.real {ω | ε < |mleEval θhat X n ω|}) ≤ 0 := by
    rcases eq_or_lt_of_le (measureReal_nonneg (μ := P)
        (s := {ω | ε < |mleEval θhat X n ω|})) with h0 | hpos
    · rw [← h0, Real.log_zero]
    · exact Real.log_nonpos hpos.le hp_le
  exact div_nonpos_of_nonpos_of_nonneg hlog_le (Nat.cast_nonneg n)

private lemma mle_log_prob_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m η : ℝ} (hm : 1 / 2 < m) (hη : 0 < η) {X : ℕ → Ω → ℝ}
    {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hMLE : IsLocationMLEFamily m θhat)
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) :
    ∃ ε_η > 0, ∀ ε ∈ Ioo (0 : ℝ) ε_η,
      let L : ℕ → ℝ := fun n ↦ Real.log (P.real {ω | ε < |mleEval θhat X n ω|}) / (n : ℝ)
      atTop.IsBoundedUnder (· ≥ ·) L ∧
        atTop.IsBoundedUnder (· ≤ ·) L ∧
          -scoreLowerRate m η ε ≤ Filter.liminf L atTop ∧
            Filter.limsup L atTop ≤ -scoreUpperRate m ε ∧
              Filter.limsup L atTop ≤ 0 := by
  obtain ⟨ε_u, hε_u, C_u, hC_u, hup⟩ := mle_abs_upper_exp_bound hm
  obtain ⟨ε_l, hε_l, C_l, _, N_l, hN_l, hlo⟩ := mle_abs_lower_exp_bound_uniform hm hη
  refine ⟨min ε_u ε_l, lt_min hε_u hε_l, fun ε ⟨hε_pos, hε_lt⟩ ↦ ?_⟩
  have hε_u' : ε < ε_u := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hε_l' : ε < ε_l := lt_of_lt_of_le hε_lt (min_le_right _ _)
  let L : ℕ → ℝ := fun n ↦ Real.log (P.real {ω | ε < |mleEval θhat X n ω|}) / (n : ℝ)
  have hG_sq : 0 < expectedScore m ε ^ 2 :=
    sq_pos_of_ne_zero (expectedScore_neg_of_pos hm hε_pos).ne
  let N_ε : ℕ := max N_l (⌈C_l / expectedScore m ε ^ 2⌉₊ + 1)
  have hev : ∀ n ≥ N_ε,
      Real.log (1 / 2) / (n : ℝ) - scoreLowerRate m η ε ≤ L n ∧
        L n ≤ Real.log C_u / (n : ℝ) - scoreUpperRate m ε := by
    intro n hn
    have hnN : N_l ≤ n := (le_max_left _ _).trans hn
    have hn1 : 1 ≤ n := hN_l.trans hnN
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hCnx : C_l ≤ (n : ℝ) * expectedScore m ε ^ 2 := (div_le_iff₀ hG_sq).mp
      ((Nat.le_ceil _).trans (by
        exact_mod_cast (Nat.le_succ _).trans ((le_max_right _ _).trans hn)))
    have hL := hlo hMLE hX hInd hlaw ε ⟨hε_pos, hε_l'⟩ n hnN hCnx
    have hU := hup hMLE hX hInd hlaw ε ⟨hε_pos, hε_u'⟩ n hn1
    have hposP : 0 < P.real {ω | ε < |mleEval θhat X n ω|} :=
      lt_of_lt_of_le (by positivity) hL
    have hlogL := Real.log_le_log (by positivity) hL
    have hlogU := Real.log_le_log hposP hU
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlogL
    rw [Real.log_mul hC_u.ne' (Real.exp_pos _).ne', Real.log_exp] at hlogU
    have hdivL := div_le_div_of_nonneg_right hlogL hn0.le
    have hdivU := div_le_div_of_nonneg_right hlogU hn0.le
    have halgL : (Real.log (1 / 2) + -((n : ℝ) * scoreLowerRate m η ε)) / (n : ℝ) =
        Real.log (1 / 2) / (n : ℝ) - scoreLowerRate m η ε := by
      field_simp [hn0.ne']; ring
    have halgU : (Real.log C_u + -((n : ℝ) * scoreUpperRate m ε)) / (n : ℝ) =
        Real.log C_u / (n : ℝ) - scoreUpperRate m ε := by
      field_simp [hn0.ne']; ring
    exact ⟨halgL ▸ hdivL, hdivU.trans_eq halgU⟩
  have hbdd_lo : atTop.IsBoundedUnder (· ≥ ·) L := by
    refine ⟨Real.log (1 / 2) - scoreLowerRate m η ε,
      Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨N_ε, fun n hn ↦ ?_⟩)⟩
    have hn1 : 1 ≤ n := hN_l.trans ((le_max_left _ _).trans hn)
    have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hlog_neg : Real.log (1 / 2) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
    have hdiv_ge : Real.log (1 / 2) ≤ Real.log (1 / 2) / (n : ℝ) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    exact (sub_le_sub_right hdiv_ge _).trans (hev n hn).1
  have hcobdd_hi : atTop.IsCoboundedUnder (· ≤ ·) L := hbdd_lo.isCoboundedUnder_le
  have hbdd_hi : atTop.IsBoundedUnder (· ≤ ·) L :=
    ⟨0, Filter.eventually_map.mpr (Eventually.of_forall fun n ↦
      log_prob_mle_abs_le_zero θhat X ε n)⟩
  have hcobdd_lo : atTop.IsCoboundedUnder (· ≥ ·) L := hbdd_hi.isCoboundedUnder_ge
  have hinf_ge : -scoreLowerRate m η ε ≤ Filter.liminf L atTop := by
    have hlim : Tendsto (fun n : ℕ ↦ Real.log (1 / 2) / (n : ℝ) - scoreLowerRate m η ε) atTop
        (𝓝 (-scoreLowerRate m η ε)) := by
      have h :=
        ((tendsto_const_nhds (x := Real.log (1 / 2))).div_atTop
          tendsto_natCast_atTop_atTop).sub_const (scoreLowerRate m η ε)
      simpa only [zero_sub] using h
    refine le_of_forall_lt_le fun a ha ↦ le_liminf_of_le hcobdd_lo ?_
    filter_upwards [Filter.eventually_ge_atTop N_ε, hlim.eventually (Ici_mem_nhds ha)]
      with n hn han
    exact han.trans (hev n hn).1
  have hsup_le : Filter.limsup L atTop ≤ -scoreUpperRate m ε := by
    have hlim : Tendsto (fun n : ℕ ↦ Real.log C_u / (n : ℝ) - scoreUpperRate m ε) atTop
        (𝓝 (-scoreUpperRate m ε)) := by
      have h :=
        ((tendsto_const_nhds (x := Real.log C_u)).div_atTop
          tendsto_natCast_atTop_atTop).sub_const (scoreUpperRate m ε)
      simpa only [zero_sub] using h
    refine le_of_forall_gt_le fun b hb ↦ limsup_le_of_le hcobdd_hi ?_
    filter_upwards [Filter.eventually_ge_atTop N_ε, hlim.eventually (Iic_mem_nhds hb)]
      with n hn hnb
    exact (hev n hn).2.trans hnb
  have hsup_zero : Filter.limsup L atTop ≤ 0 :=
    limsup_le_of_le hcobdd_hi (Eventually.of_forall fun n ↦ log_prob_mle_abs_le_zero θhat X ε n)
  exact ⟨hbdd_lo, hbdd_hi, hinf_ge, hsup_le, hsup_zero⟩

private lemma mle_bahadur_efficiency_upper_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ}
    {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hMLE : IsLocationMLEFamily m θhat)
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) :
    Filter.limsup (fun ε : ℝ ↦
      (ε ^ 2)⁻¹ * Filter.limsup (fun n : ℕ ↦
        Real.log (P.real {ω | ε < |mleEval θhat X n ω|}) / (n : ℝ)) Filter.atTop)
      (𝓝[>] (0 : ℝ)) ≤ -(fisherInfo m / 2) := by
  have hI_pos : 0 < fisherInfo m := by
    rw [fisherInfo_apply]
    exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  obtain ⟨ε₀, hε₀, hbd⟩ := mle_log_prob_bounds hm zero_lt_one hMLE hX hInd hlaw
  let U : ℝ → ℝ := fun ε ↦ (ε ^ 2)⁻¹ * Filter.limsup (fun n : ℕ ↦
    Real.log (P.real {ω | ε < |mleEval θhat X n ω|}) / (n : ℝ)) Filter.atTop
  have hU_bd : ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      -(scoreLowerRate m 1 ε / ε ^ 2) ≤ U ε ∧ U ε ≤ -(scoreUpperRate m ε / ε ^ 2) := by
    intro ε hε
    obtain ⟨hbdd_lo, hbdd_hi, hinf_ge, hsup_le, _⟩ := hbd ε hε
    have h1 := hinf_ge.trans (liminf_le_limsup hbdd_hi hbdd_lo)
    have hinv : 0 ≤ (ε ^ 2)⁻¹ := by positivity
    constructor
    · calc -(scoreLowerRate m 1 ε / ε ^ 2) = (ε ^ 2)⁻¹ * (-scoreLowerRate m 1 ε) := by ring
        _ ≤ U ε := mul_le_mul_of_nonneg_left h1 hinv
    · calc U ε ≤ (ε ^ 2)⁻¹ * (-scoreUpperRate m ε) := mul_le_mul_of_nonneg_left hsup_le hinv
        _ = -(scoreUpperRate m ε / ε ^ 2) := by ring
  have hIoo : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 ε₀ := Ioo_mem_nhdsGT hε₀
  have hU_bdd_lo : IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ)) U := by
    have hlim := (tendsto_scoreLowerRate_div_sq (η := 1) hm).neg
    let b : ℝ := -(fisherInfo m / 2 * (1 + 1)) - 1
    have hb_lt : b < -(fisherInfo m / 2 * (1 + 1)) := by dsimp [b]; linarith
    refine ⟨b, Filter.eventually_map.mpr ?_⟩
    filter_upwards [hIoo, hlim.eventually (Ici_mem_nhds hb_lt)] with ε hmem hlim_ε
    exact hlim_ε.trans (hU_bd ε hmem).1
  have hU_cobdd : IsCoboundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) U := hU_bdd_lo.isCoboundedUnder_le
  refine le_of_forall_gt_le fun c hc ↦ ?_
  have hlim_c := (tendsto_scoreUpperRate_div_sq hm).neg.eventually (Iic_mem_nhds hc)
  exact limsup_le_of_le hU_cobdd
    ((hIoo.and hlim_c).mono fun ε ⟨hmem, hεc⟩ ↦ (hU_bd ε hmem).2.trans hεc)

private lemma mle_bahadur_efficiency_lower_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ}
    {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hMLE : IsLocationMLEFamily m θhat)
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) :
    (∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        Filter.atTop.IsBoundedUnder (· ≥ ·) (fun n : ℕ ↦
          Real.log (P.real {ω | ε < |mleEval θhat X n ω|}) / (n : ℝ))) ∧
      (𝓝[>] (0 : ℝ)).IsBoundedUnder (· ≥ ·) (fun ε : ℝ ↦
        (ε ^ 2)⁻¹ * Filter.liminf (fun n : ℕ ↦
          Real.log (P.real {ω | ε < |mleEval θhat X n ω|}) / (n : ℝ)) Filter.atTop) ∧
      -(fisherInfo m / 2) ≤
        Filter.liminf (fun ε : ℝ ↦
          (ε ^ 2)⁻¹ * Filter.liminf (fun n : ℕ ↦
            Real.log (P.real {ω | ε < |mleEval θhat X n ω|}) / (n : ℝ)) Filter.atTop)
          (𝓝[>] (0 : ℝ)) := by
  have hI_pos : 0 < fisherInfo m := by
    rw [fisherInfo_apply]
    exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  let V : ℝ → ℝ := fun ε ↦ (ε ^ 2)⁻¹ * Filter.liminf (fun n : ℕ ↦
    Real.log (P.real {ω | ε < |mleEval θhat X n ω|}) / (n : ℝ)) Filter.atTop
  obtain ⟨ε₁, hε₁, hbd1⟩ := mle_log_prob_bounds hm zero_lt_one hMLE hX hInd hlaw
  have hIoo₁ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 ε₁ := Ioo_mem_nhdsGT hε₁
  have hinner_bdd_lo : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      Filter.atTop.IsBoundedUnder (· ≥ ·) (fun n : ℕ ↦
        Real.log (P.real {ω | ε < |mleEval θhat X n ω|}) / (n : ℝ)) :=
    hIoo₁.mono fun ε hmem ↦ (hbd1 ε hmem).1
  have hV_bdd_lo : IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ)) V := by
    have hlim1 := (tendsto_scoreLowerRate_div_sq (η := 1) hm).neg
    let b : ℝ := -(fisherInfo m / 2 * (1 + 1)) - 1
    have hb_lt : b < -(fisherInfo m / 2 * (1 + 1)) := by dsimp [b]; linarith
    refine ⟨b, Filter.eventually_map.mpr ?_⟩
    filter_upwards [hIoo₁, hlim1.eventually (Ici_mem_nhds hb_lt)] with ε hmem hlim_ε
    obtain ⟨_, _, hinf_ge, _, _⟩ := hbd1 ε hmem
    have hV_ge : -(scoreLowerRate m 1 ε / ε ^ 2) ≤ V ε := by
      calc -(scoreLowerRate m 1 ε / ε ^ 2) = (ε ^ 2)⁻¹ * (-scoreLowerRate m 1 ε) := by ring
        _ ≤ V ε := mul_le_mul_of_nonneg_left hinf_ge (by positivity)
    exact hlim_ε.trans hV_ge
  have hV_bdd_hi : IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) V := by
    refine ⟨0, Filter.eventually_map.mpr ?_⟩
    filter_upwards [hIoo₁] with ε hmem
    obtain ⟨hbdd_lo, hbdd_hi, _, _, hsup_zero⟩ := hbd1 ε hmem
    have hle : Filter.liminf (fun n : ℕ ↦
        Real.log (P.real {ω | ε < |mleEval θhat X n ω|}) / (n : ℝ)) Filter.atTop ≤ 0 :=
      (liminf_le_limsup hbdd_hi hbdd_lo).trans hsup_zero
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
  have hV_cobdd : IsCoboundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ)) V := hV_bdd_hi.isCoboundedUnder_ge
  refine ⟨hinner_bdd_lo, hV_bdd_lo, le_of_forall_lt_le fun c hc ↦ ?_⟩
  let η : ℝ := (-(fisherInfo m / 2) - c) / (2 * (fisherInfo m / 2))
  have hη : 0 < η := div_pos (by linarith) (by positivity)
  have hc_lt : c < -(fisherInfo m / 2 * (1 + η)) := by
    have hmul : (fisherInfo m / 2) * η = (-(fisherInfo m / 2) - c) / 2 := by
      dsimp [η]; field_simp [hI_pos.ne']
    linarith
  obtain ⟨ε_η, hε_η, hbd_η⟩ := mle_log_prob_bounds hm hη hMLE hX hInd hlaw
  have hV_eta : ∀ᶠ ε in 𝓝[>] (0 : ℝ), -(scoreLowerRate m η ε / ε ^ 2) ≤ V ε := by
    have hIoo_η : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 ε_η := Ioo_mem_nhdsGT hε_η
    filter_upwards [hIoo_η] with ε hmem
    obtain ⟨_, _, hinf_ge, _, _⟩ := hbd_η ε hmem
    calc -(scoreLowerRate m η ε / ε ^ 2) = (ε ^ 2)⁻¹ * (-scoreLowerRate m η ε) := by ring
      _ ≤ V ε := mul_le_mul_of_nonneg_left hinf_ge (by positivity)
  have hlim_c := (tendsto_scoreLowerRate_div_sq (η := η) hm).neg.eventually (Ici_mem_nhds hc_lt)
  exact le_liminf_of_le hV_cobdd ((hV_eta.and hlim_c).mono fun _ ⟨h1, h2⟩ ↦ h2.trans h1)

private lemma mle_moderate_deviation_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ}
    {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hMLE : IsLocationMLEFamily m θhat)
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n)
    (ha_top : Tendsto a atTop atTop)
    (ha_sqrt : Tendsto (fun n ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      Real.log (P.real {ω | ε / a n < |mleEval θhat X n ω|}) / ((n : ℝ) / (a n) ^ 2))
      atTop (𝓝 (-(fisherInfo m / 2) * ε ^ 2)) := by
  have hI_pos : 0 < fisherInfo m := by
    rw [fisherInfo_apply]
    exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hdiv := tendsto_div_a_nhdsGT_zero ha_pos ha_top hε
  have hd_top := tendsto_nat_div_a_sq_atTop ha_pos ha_sqrt
  have hG2 := tendsto_nat_mul_expectedScore_sq_atTop hm ha_pos ha_top ha_sqrt hε
  let F : ℕ → ℝ := fun n ↦
    Real.log (P.real {ω | ε / a n < |mleEval θhat X n ω|}) / ((n : ℝ) / (a n) ^ 2)
  have hlo : ∀ {η : ℝ}, 0 < η → ∀ᶠ n : ℕ in atTop,
      Real.log (1 / 2) / ((n : ℝ) / (a n) ^ 2) - (a n) ^ 2 * scoreLowerRate m η (ε / a n) ≤
        F n := by
    intro η hη
    obtain ⟨ε_l, hε_l, C_l, _, N_l, hN_l, hlow⟩ := mle_abs_lower_exp_bound_uniform hm hη
    filter_upwards [Filter.eventually_ge_atTop N_l,
      hdiv.eventually (Ioo_mem_nhdsGT hε_l), hG2.eventually_ge_atTop C_l] with n hnN hmem hCnx
    have hn1 : 1 ≤ n := hN_l.trans hnN
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have ha0 : 0 < a n := ha_pos n
    have hd_pos : 0 < (n : ℝ) / (a n) ^ 2 := by positivity
    have hL := hlow hMLE hX hInd hlaw (ε / a n) hmem n hnN hCnx
    have hlog := Real.log_le_log (by positivity) hL
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hdiv_le := div_le_div_of_nonneg_right hlog hd_pos.le
    have halg : (Real.log (1 / 2) + -((n : ℝ) * scoreLowerRate m η (ε / a n))) /
          ((n : ℝ) / (a n) ^ 2) =
        Real.log (1 / 2) / ((n : ℝ) / (a n) ^ 2) - (a n) ^ 2 * scoreLowerRate m η (ε / a n) := by
      field_simp [hn0.ne', ha0.ne']; ring
    exact halg ▸ hdiv_le
  have hup' : ∃ C_u > 0, ∀ᶠ n : ℕ in atTop,
      F n ≤ Real.log C_u / ((n : ℝ) / (a n) ^ 2) - (a n) ^ 2 * scoreUpperRate m (ε / a n) := by
    obtain ⟨ε_u, hε_u, C_u, hC_u, hupper⟩ := mle_abs_upper_exp_bound hm
    obtain ⟨ε_l, hε_l, C_l, _, N_l, hN_l, hlow⟩ := mle_abs_lower_exp_bound_uniform hm zero_lt_one
    refine ⟨C_u, hC_u, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop N_l,
      hdiv.eventually (Ioo_mem_nhdsGT (lt_min hε_u hε_l)),
      hG2.eventually_ge_atTop C_l] with n hnN ⟨hmem_pos, hmem_lt⟩ hCnx
    have hn1 : 1 ≤ n := hN_l.trans hnN
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have ha0 : 0 < a n := ha_pos n
    have hd_pos : 0 < (n : ℝ) / (a n) ^ 2 := by positivity
    have hL := hlow hMLE hX hInd hlaw (ε / a n)
      ⟨hmem_pos, lt_of_lt_of_le hmem_lt (min_le_right _ _)⟩ n hnN hCnx
    have hU := hupper hMLE hX hInd hlaw (ε / a n)
      ⟨hmem_pos, lt_of_lt_of_le hmem_lt (min_le_left _ _)⟩ n hn1
    have hposP : 0 < P.real {ω | ε / a n < |mleEval θhat X n ω|} :=
      lt_of_lt_of_le (by positivity) hL
    have hlog := Real.log_le_log hposP hU
    rw [Real.log_mul hC_u.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hdiv_le := div_le_div_of_nonneg_right hlog hd_pos.le
    have halg : (Real.log C_u + -((n : ℝ) * scoreUpperRate m (ε / a n))) /
          ((n : ℝ) / (a n) ^ 2) =
        Real.log C_u / ((n : ℝ) / (a n) ^ 2) - (a n) ^ 2 * scoreUpperRate m (ε / a n) := by
      field_simp [hn0.ne', ha0.ne']; ring
    exact hdiv_le.trans_eq halg
  rcases hup' with ⟨C_u, _, hup_ev⟩
  have hbdd_hi : IsBoundedUnder (· ≤ ·) atTop F := by
    refine ⟨0, Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩)⟩
    have hp_le : P.real {ω | ε / a n < |mleEval θhat X n ω|} ≤ 1 :=
      (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    have hlog_le : Real.log (P.real {ω | ε / a n < |mleEval θhat X n ω|}) ≤ 0 := by
      rcases eq_or_lt_of_le (measureReal_nonneg (μ := P)
          (s := {ω | ε / a n < |mleEval θhat X n ω|})) with h0 | hpos
      · rw [← h0, Real.log_zero]
      · exact Real.log_nonpos hpos.le hp_le
    exact div_nonpos_of_nonpos_of_nonneg hlog_le (by positivity)
  have hlo1_lim : Tendsto
      (fun n : ℕ ↦ Real.log (1 / 2) / ((n : ℝ) / (a n) ^ 2) - (a n) ^ 2 *
        scoreLowerRate m 1 (ε / a n))
      atTop (𝓝 (-(fisherInfo m / 2 * ε ^ 2 * (1 + 1)))) := by
    have h := ((tendsto_const_nhds (x := Real.log (1 / 2))).div_atTop hd_top).sub
      (tendsto_a_sq_mul_scoreLowerRate (η := 1) hm ha_pos ha_top hε)
    simpa only [zero_sub] using h
  have hbdd_lo : IsBoundedUnder (· ≥ ·) atTop F := by
    let b : ℝ := -(fisherInfo m / 2 * ε ^ 2 * (1 + 1)) - 1
    have hb_lt : b < -(fisherInfo m / 2 * ε ^ 2 * (1 + 1)) := by dsimp [b]; linarith
    refine ⟨b, Filter.eventually_map.mpr ?_⟩
    filter_upwards [hlo zero_lt_one, hlo1_lim.eventually (Ici_mem_nhds hb_lt)] with n hn hlim
    exact le_trans hlim hn
  have hcobdd_hi : IsCoboundedUnder (· ≤ ·) atTop F := hbdd_lo.isCoboundedUnder_le
  have hcobdd_lo : IsCoboundedUnder (· ≥ ·) atTop F := hbdd_hi.isCoboundedUnder_ge
  have hsup_le : Filter.limsup F atTop ≤ -(fisherInfo m / 2) * ε ^ 2 := by
    have hup_lim : Tendsto
        (fun n : ℕ ↦ Real.log C_u / ((n : ℝ) / (a n) ^ 2) - (a n) ^ 2 *
          scoreUpperRate m (ε / a n))
        atTop (𝓝 (-(fisherInfo m / 2) * ε ^ 2)) := by
      have h := ((tendsto_const_nhds (x := Real.log C_u)).div_atTop hd_top).sub
        (tendsto_a_sq_mul_scoreUpperRate hm ha_pos ha_top hε)
      simpa only [zero_sub, neg_mul] using h
    refine le_of_forall_gt_le fun c hc ↦ limsup_le_of_le hcobdd_hi ?_
    exact (hup_ev.and (hup_lim.eventually (Iic_mem_nhds hc))).mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2
  have hinf_ge : -(fisherInfo m / 2) * ε ^ 2 ≤ Filter.liminf F atTop := by
    refine le_of_forall_lt_le fun c hc ↦ ?_
    have hIε : 0 < (fisherInfo m / 2) * ε ^ 2 := by positivity
    let η : ℝ := (-(fisherInfo m / 2) * ε ^ 2 - c) / (2 * ((fisherInfo m / 2) * ε ^ 2))
    have hη : 0 < η := div_pos (by linarith) (by positivity)
    have hc_lt : c < -(fisherInfo m / 2 * ε ^ 2 * (1 + η)) := by
      have hmul : (fisherInfo m / 2) * ε ^ 2 * η = (-(fisherInfo m / 2) * ε ^ 2 - c) / 2 := by
        dsimp [η]; field_simp [hIε.ne']
      linarith
    have hlim : Tendsto
        (fun n : ℕ ↦ Real.log (1 / 2) / ((n : ℝ) / (a n) ^ 2) - (a n) ^ 2 *
          scoreLowerRate m η (ε / a n))
        atTop (𝓝 (-(fisherInfo m / 2 * ε ^ 2 * (1 + η)))) := by
      have h := ((tendsto_const_nhds (x := Real.log (1 / 2))).div_atTop hd_top).sub
        (tendsto_a_sq_mul_scoreLowerRate (η := η) hm ha_pos ha_top hε)
      simpa only [zero_sub] using h
    exact le_liminf_of_le hcobdd_lo
      (((hlim.eventually (Ici_mem_nhds hc_lt)).and (hlo hη)).mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2)
  exact tendsto_of_le_liminf_of_limsup_le hinf_ge hsup_le hbdd_hi hbdd_lo

private lemma shift_setup {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m θ : ℝ}
    {X : ℕ → Ω → ℝ} {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ}
    (hMLE : IsLocationMLEFamily m θhat) (hX : ∀ i, Measurable (X i))
    (hInd : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m θ 1) :
    (∀ i, Measurable (fun ω ↦ X i ω - θ)) ∧
      iIndepFun (fun i ω ↦ X i ω - θ) P ∧
      (∀ i, P.map (fun ω ↦ X i ω - θ) = pearsonVIIMeasure m 0 1) ∧
      IsLocationMLEFamily m (shiftEstimator θ θhat) :=
  ⟨fun i ↦ (hX i).sub_const θ, iIndepFun_sub_const hInd θ,
    hasLaw_sub_of_pearsonVIIMeasure hX hlaw, isLocationMLEFamily_shift hMLE⟩

private lemma shift_event_eq {Ω : Type*} (θ : ℝ) (θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ)
    (X : ℕ → Ω → ℝ) (t : ℝ) (n : ℕ) :
    {ω | t < |mleEval (shiftEstimator θ θhat) (fun i ω ↦ X i ω - θ) n ω|} =
      {ω | t < |mleEval θhat X n ω - θ|} := by
  ext ω
  simp only [Set.mem_ofPred_eq, mleEval_shiftEstimator]

/-- Non-vacuity positivity helper: for small `ε > 0` and all sufficiently large `n`, the
deviation event `{ε < |θhat_n - θ|}` has strictly positive probability, so `log P` is finite
and genuine. -/
theorem eventually_pos_measureReal_abs_mleEval_sub_gt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m θ : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ} {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ}
    (hMLE : IsLocationMLEFamily m θhat) (hX : ∀ i, Measurable (X i))
    (hInd : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m θ 1) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      ∀ᶠ n : ℕ in atTop, 0 < P.real {ω | ε < |mleEval θhat X n ω - θ|} := by
  obtain ⟨hY, hIndY, hlawY, hMLE'⟩ := shift_setup hMLE hX hInd hlaw
  obtain ⟨ε₀, hε₀, C_l, _, N_l, _, hlo⟩ := mle_abs_lower_exp_bound_uniform hm zero_lt_one
  refine ⟨ε₀, hε₀, fun ε ⟨hε_pos, hε_lt⟩ ↦ ?_⟩
  have hG_sq : 0 < expectedScore m ε ^ 2 :=
    sq_pos_of_ne_zero (expectedScore_neg_of_pos hm hε_pos).ne
  refine Filter.eventually_atTop.mpr
    ⟨max N_l (⌈C_l / expectedScore m ε ^ 2⌉₊ + 1), fun n hn ↦ ?_⟩
  have hnN : N_l ≤ n := (le_max_left _ _).trans hn
  have hCnx : C_l ≤ (n : ℝ) * expectedScore m ε ^ 2 := (div_le_iff₀ hG_sq).mp
    ((Nat.le_ceil _).trans (by
      exact_mod_cast (Nat.le_succ _).trans ((le_max_right _ _).trans hn)))
  have hL := hlo hMLE' hY hIndY hlawY ε ⟨hε_pos, hε_lt⟩ n hnN hCnx
  rw [← shift_event_eq θ θhat X ε n]
  exact lt_of_lt_of_le (by positivity) hL

/-- Upper Bahadur efficiency bound for the Pearson Type VII location MLE. -/
theorem mle_bahadur_efficiency_upper
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m θ : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ} {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ}
    (hMLE : IsLocationMLEFamily m θhat) (hX : ∀ i, Measurable (X i))
    (hInd : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m θ 1) :
    Filter.limsup (fun ε : ℝ ↦
      (ε ^ 2)⁻¹ * Filter.limsup (fun n : ℕ ↦
        Real.log (P.real {ω | ε < |mleEval θhat X n ω - θ|}) / (n : ℝ)) Filter.atTop)
      (𝓝[>] (0 : ℝ)) ≤ -(fisherInfo m / 2) := by
  obtain ⟨hY, hIndY, hlawY, hMLE'⟩ := shift_setup hMLE hX hInd hlaw
  simpa only [shift_event_eq θ θhat X] using
    mle_bahadur_efficiency_upper_zero hm hMLE' hY hIndY hlawY

/-- Lower Bahadur efficiency bound for the Pearson Type VII location MLE, together with eventual
lower boundedness of both the inner `atTop` log-probability ratio and the outer `𝓝[>] 0`
rescaled `Filter.liminf` so that neither real-valued `liminf` can evaluate via the `sSup ∅ = 0`
default. -/
theorem mle_bahadur_efficiency_lower
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m θ : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ} {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ}
    (hMLE : IsLocationMLEFamily m θhat) (hX : ∀ i, Measurable (X i))
    (hInd : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m θ 1) :
    (∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        Filter.atTop.IsBoundedUnder (· ≥ ·) (fun n : ℕ ↦
          Real.log (P.real {ω | ε < |mleEval θhat X n ω - θ|}) / (n : ℝ))) ∧
      (𝓝[>] (0 : ℝ)).IsBoundedUnder (· ≥ ·) (fun ε : ℝ ↦
        (ε ^ 2)⁻¹ * Filter.liminf (fun n : ℕ ↦
          Real.log (P.real {ω | ε < |mleEval θhat X n ω - θ|}) / (n : ℝ)) Filter.atTop) ∧
      -(fisherInfo m / 2) ≤
        Filter.liminf (fun ε : ℝ ↦
          (ε ^ 2)⁻¹ * Filter.liminf (fun n : ℕ ↦
            Real.log (P.real {ω | ε < |mleEval θhat X n ω - θ|}) / (n : ℝ)) Filter.atTop)
          (𝓝[>] (0 : ℝ)) := by
  obtain ⟨hY, hIndY, hlawY, hMLE'⟩ := shift_setup hMLE hX hInd hlaw
  simpa only [shift_event_eq θ θhat X] using
    mle_bahadur_efficiency_lower_zero hm hMLE' hY hIndY hlawY

/-- Moderate deviation principle for the Pearson Type VII location MLE. -/
theorem mle_moderate_deviation
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m θ : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ} {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ}
    (hMLE : IsLocationMLEFamily m θhat) (hX : ∀ i, Measurable (X i))
    (hInd : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m θ 1)
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha_top : Tendsto a atTop atTop)
    (ha_sqrt : Tendsto (fun n ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      Real.log (P.real {ω | ε / a n < |mleEval θhat X n ω - θ|}) / ((n : ℝ) / (a n) ^ 2))
      atTop (𝓝 (-(fisherInfo m / 2) * ε ^ 2)) := by
  obtain ⟨hY, hIndY, hlawY, hMLE'⟩ := shift_setup hMLE hX hInd hlaw
  simpa only [shift_event_eq θ θhat X] using
    mle_moderate_deviation_zero hm hMLE' hY hIndY hlawY ha_pos ha_top ha_sqrt hε

/-- Combined Bahadur efficiency and moderate deviation theorem for the Pearson Type VII location
maximum likelihood estimator. -/
theorem mle_bahadur_efficiency_and_moderate_deviation
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m θ : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ} {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ}
    (hMLE : IsLocationMLEFamily m θhat) (hX : ∀ i, Measurable (X i))
    (hInd : iIndepFun X P) (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m θ 1) :
    (Filter.limsup (fun ε : ℝ ↦
        (ε ^ 2)⁻¹ * Filter.limsup (fun n : ℕ ↦
          Real.log (P.real {ω | ε < |mleEval θhat X n ω - θ|}) / (n : ℝ)) Filter.atTop)
        (𝓝[>] (0 : ℝ)) ≤ -(fisherInfo m / 2)) ∧
      ((∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
          Filter.atTop.IsBoundedUnder (· ≥ ·) (fun n : ℕ ↦
            Real.log (P.real {ω | ε < |mleEval θhat X n ω - θ|}) / (n : ℝ))) ∧
        (𝓝[>] (0 : ℝ)).IsBoundedUnder (· ≥ ·) (fun ε : ℝ ↦
          (ε ^ 2)⁻¹ * Filter.liminf (fun n : ℕ ↦
            Real.log (P.real {ω | ε < |mleEval θhat X n ω - θ|}) / (n : ℝ)) Filter.atTop) ∧
        -(fisherInfo m / 2) ≤
          Filter.liminf (fun ε : ℝ ↦
            (ε ^ 2)⁻¹ * Filter.liminf (fun n : ℕ ↦
              Real.log (P.real {ω | ε < |mleEval θhat X n ω - θ|}) / (n : ℝ)) Filter.atTop)
            (𝓝[>] (0 : ℝ))) ∧
      (∀ {a : ℕ → ℝ}, (∀ n, 0 < a n) → Tendsto a atTop atTop →
        Tendsto (fun n ↦ a n / Real.sqrt (n : ℝ)) atTop (𝓝 0) →
        ∀ {ε : ℝ}, 0 < ε →
          Tendsto (fun n : ℕ ↦
            Real.log (P.real {ω | ε / a n < |mleEval θhat X n ω - θ|}) / ((n : ℝ) / (a n) ^ 2))
            atTop (𝓝 (-(fisherInfo m / 2) * ε ^ 2))) :=
  ⟨mle_bahadur_efficiency_upper hm hMLE hX hInd hlaw,
   mle_bahadur_efficiency_lower hm hMLE hX hInd hlaw,
   fun {_} ha_pos ha_top ha_sqrt {_} hε ↦
     mle_moderate_deviation hm hMLE hX hInd hlaw ha_pos ha_top ha_sqrt hε⟩

end BahadurEfficiencyAndMDP

end Papers.arxiv_2511_03535

end
