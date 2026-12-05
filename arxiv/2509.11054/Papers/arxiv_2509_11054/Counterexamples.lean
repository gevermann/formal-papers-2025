module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Y. Chen, "Rate-Distortion Limits for
   Multimodal Retrieval: Theory, Optimal Codes, and Finite-Sample Guarantees", arXiv:2509.11054
   (v1), https://arxiv.org/abs/2509.11054v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11054.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Converse, Skew, Cell-Probability, and Rate Counterexamples and Non-Vacuity

Concrete, non-degenerate counterexamples on canonical carriers illustrating the exact mathematical
boundaries of seven converse, skew-coefficient, cell-probability, top-1 Fano, and zero-distortion
rate statements in `arXiv:2509.11054v1`, plus a joint non-vacuity witness for the paper's
standing assumptions:
- Counterexample 1 (`eq:basic-converse`, `thm:converse`): Unguarded ranking Fano bound and
  skew-penalised converse fail under a $0$-bit encoder on `N = 4` documents
  (`I(X; C) = 0 < R_rank(23/48) + κ ΔH`).
- Counterexample 2 (`eq:kappa-def`): Claimed range `κ ∈ [0, 1]` fails for `M = 3` identical
  Bernoulli modalities (`ϱ = 2`, `κ = -1/2 < 0`).
- Counterexample 6 (`sec/1_intro.tex:226-227`): Unimodal `κ = 0` divides `1 - ϱ = 1` by
  `M - 1 = 0`.
- Counterexample 7 (`lem:bias-var`, `sec/2_formatting.tex:335-357`): Lemma 6.3 cell-probability
  bound fails for `K = (2, 1)` and normalized `k_m = exp(H_m + τ_m^2)`.
- Counterexample 10 (`thm:converse`, `eq:converse-main`): Skew-penalised converse fails at
  `D = 0, M = 2` for both `N = 2` (`counterexample_converse_skew_penalty_at_zero_distortion`) and
  under ALL standing guards (`M ≥ 2, N ≥ 4, 0 < ∑ H_m, 0 ≤ D, 2D ≤ 1 - 1/N`) at `N = 4`
  (`counterexample_converse_skew_penalty_fin4`, `disproof_thm_converse`), giving `log 4 < 2 log 4`.
- Counterexample 13 (`eq:ps-Fano`, `sec/1_intro.tex:110-116`): Top-1 ranking Fano bound yields
  `-2 < 0` at `N = 2`, divides by `0` at `N = 3`, and gives vacuous `6 > 1` at `N = 4`.
- Counterexample 14 (`sec/1_intro.tex:78`): Zero-distortion rate `R(0) = H(X)` fails on
  `Bool × Fin 2` with `Y ≡ 0` (`R(0) = 0 < log 2 = H(X)`).
- Joint non-vacuity (`standing_hypotheses_nonvacuity`) on `(Fin 2 → Bool) × Fin 4`.

## Main declarations

- `Papers.arxiv_2509_11054.skewQueryPMF`, `Papers.arxiv_2509_11054.skewJointMeasure`,
  `Papers.arxiv_2509_11054.uniform_fin4_expected_one_perm`,
  `Papers.arxiv_2509_11054.counterexample_ranking_fano_and_converse`
- `Papers.arxiv_2509_11054.diagThreeMeasure`,
  `Papers.arxiv_2509_11054.counterexample_kappa_negative_three_modalities`
- `Papers.arxiv_2509_11054.unimodal_kappa_division_by_zero`
- `Papers.arxiv_2509_11054.counterexample_lemma63_gaussian_cell_prob`
- `Papers.arxiv_2509_11054.converseZeroDistMeasure`,
  `Papers.arxiv_2509_11054.counterexample_converse_skew_penalty_at_zero_distortion`,
  `Papers.arxiv_2509_11054.counterexample_converse_skew_penalty_fin4`,
  `Papers.arxiv_2509_11054.disproof_thm_converse`
- `Papers.arxiv_2509_11054.counterexample_eq_ps_Fano`
- `Papers.arxiv_2509_11054.counterexample_zero_distortion_rate_lt_query_entropy`
- `Papers.arxiv_2509_11054.standing_hypotheses_nonvacuity`

## Source correspondence

Corresponds to `sec/1_intro.tex` (`\label{sec:formulation}` line 78,
`\label{eq:ps-Fano}` lines 110–116, and lines 226–227) and `sec/2_formatting.tex`.

## Formalization notes

See `Papers/arxiv_2509_11054/README.md` (`## Formalization Notes`) for detailed analysis of all
source discrepancies formalized here and their repaired counterparts in the main modules, and
`Papers/arxiv_2509_11054/CounterexamplesAchievability.lean` for bit-allocation, Rademacher,
achievability, decoder-stability, codebook-entropy, and empirical-entropy counterexamples.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_2509_11054

/-! ### Counterexample 1: Unguarded ranking Fano bound and skew-penalised converse -/

section ConverseCounterexample

/-- Two-modality query distribution on `Fin 2 → Bool` with $X_0 \sim \mathrm{Bernoulli}(1/2)$ and
$X_1 \equiv \mathrm{false}$. -/
def skewQueryPMF : PMF (∀ _ : Fin 2, Bool) :=
  PMF.ofFintype (fun x ↦ if x 1 = false then (2 : ℝ≥0∞)⁻¹ else 0) (by
    let e : Bool × Bool ≃ (∀ _ : Fin 2, Bool) := (finTwoArrowEquiv Bool).symm
    rw [← e.sum_comp]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, finTwoArrowEquiv_symm_apply,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte, Bool.true_eq_false, zero_add]
    exact ENNReal.inv_two_add_inv_two)

/-- Joint query-document measure pairing `skewQueryPMF` with a uniform target over `Fin 4`. -/
def skewJointMeasure : Measure ((∀ _ : Fin 2, Bool) × Fin 4) :=
  (skewQueryPMF.toMeasure).prod (PMF.uniformFintype (Fin 4)).toMeasure

local instance instIsProbabilityMeasureSkewJointMeasure :
    IsProbabilityMeasure skewJointMeasure :=
  Measure.prod.instIsProbabilityMeasure _ _

private lemma skew_map_zero :
    skewQueryPMF.toMeasure.map (fun x : ∀ _ : Fin 2, Bool ↦ x 0) =
      (PMF.uniformFintype Bool).toMeasure := by
  refine Measure.ext_of_singleton fun b ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton b),
    PMF.toMeasure_apply skewQueryPMF (Measurable.of_discrete (measurableSet_singleton b)),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b), tsum_fintype,
    ← (finTwoArrowEquiv Bool).symm.sum_comp]
  cases b <;> simp [Fintype.sum_prod_type, skewQueryPMF, PMF.ofFintype_apply,
    PMF.uniformFintype_apply]

private lemma skew_map_one :
    skewQueryPMF.toMeasure.map (fun x : ∀ _ : Fin 2, Bool ↦ x 1) =
      Measure.dirac false := by
  refine Measure.ext_of_singleton fun b ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton b),
    PMF.toMeasure_apply skewQueryPMF (Measurable.of_discrete (measurableSet_singleton b)),
    Measure.dirac_apply' _ (measurableSet_singleton b), tsum_fintype,
    ← (finTwoArrowEquiv Bool).symm.sum_comp]
  cases b <;>
    simp [Fintype.sum_prod_type, skewQueryPMF, PMF.ofFintype_apply,
      show (2 : ℝ≥0∞) * 2⁻¹ = 1 from ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

private lemma skew_modality0_entropy :
    modalityMarginalEntropy skewQueryPMF.toMeasure 0 = Real.log 2 := by
  rw [modalityMarginalEntropy_def, shannonEntropyRVReal_def, skew_map_zero,
    shannonEntropyReal_toMeasure, pmfShannonEntropyReal_def, Fintype.sum_bool]
  simp [PMF.uniformFintype_apply, Real.negMulLog, Real.log_inv]; ring

private lemma skew_modality1_entropy :
    modalityMarginalEntropy skewQueryPMF.toMeasure 1 = 0 := by
  rw [modalityMarginalEntropy_def, shannonEntropyRVReal_def, skew_map_one, shannonEntropyReal_dirac]

private lemma skew_balancedEntropy :
    balancedEntropy skewQueryPMF.toMeasure = Real.log 2 / 2 := by
  rw [balancedEntropy_def, Fin.sum_univ_two, skew_modality0_entropy, skew_modality1_entropy]
  norm_num

private lemma skew_entropyImbalance :
    entropyImbalance skewQueryPMF.toMeasure = Real.log 2 := by
  rw [entropyImbalance_def, Fin.sum_univ_two, skew_modality0_entropy, skew_modality1_entropy,
    skew_balancedEntropy]
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [show Real.log 2 - Real.log 2 / 2 = Real.log 2 / 2 by ring,
    show (0 : ℝ) - Real.log 2 / 2 = -(Real.log 2 / 2) by ring,
    abs_of_pos (by positivity), abs_neg, abs_of_pos (by positivity)]
  ring

private lemma skew_crossModalRedundancy :
    crossModalRedundancy skewQueryPMF.toMeasure = 0 := by
  rw [crossModalRedundancy_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [ne_eq, zero_ne_one, not_false_eq_true, ↓reduceIte, one_ne_zero]
  have hm0 : Measurable (fun x : ∀ _ : Fin 2, Bool ↦ x 0) := Measurable.of_discrete
  have hm1 : Measurable (fun x : ∀ _ : Fin 2, Bool ↦ x 1) := Measurable.of_discrete
  have hindep : (fun x : ∀ _ : Fin 2, Bool ↦ x 0) ⟂ᵢ[skewQueryPMF.toMeasure]
      (fun x : ∀ _ : Fin 2, Bool ↦ x 1) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hm0.aemeasurable hm1.aemeasurable,
      skew_map_zero, skew_map_one]
    refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
    rw [Measure.map_apply (hm0.prodMk hm1) (measurableSet_singleton (a, b)),
      PMF.toMeasure_apply skewQueryPMF ((hm0.prodMk hm1) (measurableSet_singleton (a, b))),
      ← Set.singleton_prod_singleton, Measure.prod_prod, tsum_fintype,
      ← (finTwoArrowEquiv Bool).symm.sum_comp]
    cases a <;> cases b <;> simp [Fintype.sum_prod_type, skewQueryPMF, PMF.ofFintype_apply,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformFintype_apply]
  have hmi01 : mutualInfoRV (fun x : ∀ _ : Fin 2, Bool ↦ x 0)
      (fun x : ∀ _ : Fin 2, Bool ↦ x 1) skewQueryPMF.toMeasure = 0 :=
    (mutualInfoRV_eq_zero_iff_indepFun hm0.aemeasurable hm1.aemeasurable).mpr hindep
  have hmi10 := (mutualInfoRV_comm hm1.aemeasurable hm0.aemeasurable).trans hmi01
  simp [hmi01, hmi10]

private lemma skew_modalitySkewCoeff :
    modalitySkewCoeff skewQueryPMF.toMeasure = 1 := by
  rw [modalitySkewCoeff_def, redundancyRatio_def, skew_crossModalRedundancy, zero_div, sub_zero]
  norm_num

/-- Expected reciprocal-rank distortion of the identity permutation under the uniform law on
`Fin 4`. -/
lemma uniform_fin4_expected_one_perm :
    ∫ y : Fin 4, rankingDistortion (1 : Equiv.Perm (Fin 4)) y
      ∂(PMF.uniformFintype (Fin 4)).toMeasure = 23 / 48 := by
  rw [integral_fintype Integrable.of_finite]
  simp only [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformFintype_apply, Fintype.card_fin, Nat.cast_ofNat, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, smul_eq_mul, Fin.sum_univ_four, rankingDistortion_def,
    reciprocalRank_def, Equiv.Perm.one_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num

/-- **Counterexample to `eq:basic-converse` and `thm:converse` (`eq:converse-main`)**:
On $M = 2$ independent modalities (`Bool × Bool` with $X_1 \sim \mathrm{Bernoulli}(1/2)$ and
$X_2 \equiv \mathrm{false}$) and uniform target $Y$ over $N = 4$ documents, a $0$-bit constant
encoder $f(x) = \mathrm{PMF.pure}\,0$ and identity permutation decoder achieve expected distortion
$D = 23/48$ with mutual information $I(X; C) = 0$, whereas both $R_{\mathrm{rank}}(D) > 0$ and
$R_{\mathrm{rank}}(D) + \kappa \Delta H > 0$. -/
theorem counterexample_ranking_fano_and_converse :
    let f : (∀ _ : Fin 2, Bool) → PMF (Fin 1) := fun _ ↦ PMF.pure 0
    let g : Fin 1 → Equiv.Perm (Fin 4) := fun _ ↦ 1
    let D := retrievalExpectedDistortion skewJointMeasure f g
    retrievalEncoderMutualInfo skewJointMeasure f = 0 ∧
      D = 23 / 48 ∧
      0 < rankingFanoBound 4 D ∧
      retrievalEncoderMutualInfo skewJointMeasure f <
        rankingFanoBound 4 D +
          modalitySkewCoeff skewQueryPMF.toMeasure * entropyImbalance skewQueryPMF.toMeasure := by
  intro f g D
  have hmi : retrievalEncoderMutualInfo skewJointMeasure f = 0 := by
    rw [retrievalEncoderMutualInfo_def, channelMutualInfoNat_eq_zero_of_subsingleton_right]
  have hD : D = 23 / 48 := by
    dsimp only [D]
    rw [retrievalExpectedDistortion_def, skewJointMeasure, integral_prod _ Integrable.of_finite]
    simp only [Fin.sum_univ_one, f, PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul,
      integral_const, probReal_univ, one_smul, g]
    exact uniform_fin4_expected_one_perm
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have hlog3_lt : 6 * Real.log (3 : ℝ) < 10 * Real.log 2 := by
    have hlt := Real.log_lt_log (by positivity) (show ((3 : ℝ) ^ 6) < ((2 : ℝ) ^ 10) by norm_num)
    rw [Real.log_pow, Real.log_pow] at hlt; norm_num at hlt; linarith
  have hrank_pos : 0 < rankingFanoBound 4 D := by
    rw [rankingFanoBound_def, hD]; norm_num [hlog4]
    linarith [Real.binEntropy_le_log_two (p := 23 / 48), Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  refine ⟨hmi, hD, hrank_pos, ?_⟩
  rw [hmi, skew_modalitySkewCoeff, skew_entropyImbalance, one_mul]
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

end ConverseCounterexample

/-! ### Counterexample 2: Negative skew coefficient for M = 3 identical modalities -/

section KappaThreeModalities

/-- Three-modality source measure on `Fin 3 → Bool` with identical Bernoulli$(1/2)$
coordinates. -/
def diagThreeMeasure : Measure (Fin 3 → Bool) :=
  (PMF.uniformFintype Bool).toMeasure.map (fun b : Bool ↦ fun _ : Fin 3 ↦ b)

local instance instIsProbabilityMeasureDiagThreeMeasure :
    IsProbabilityMeasure diagThreeMeasure :=
  ⟨by rw [diagThreeMeasure, Measure.map_apply Measurable.of_discrete MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

private lemma diagThree_marginal (m : Fin 3) :
    diagThreeMeasure.map (fun x : Fin 3 → Bool ↦ x m) =
      (PMF.uniformFintype Bool).toMeasure := by
  rw [diagThreeMeasure, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  exact Measure.map_id

private lemma diagThree_entropy (m : Fin 3) :
    modalityMarginalEntropy diagThreeMeasure m = Real.log 2 := by
  rw [modalityMarginalEntropy_def, shannonEntropyRVReal_def, diagThree_marginal m,
    shannonEntropyReal_toMeasure, pmfShannonEntropyReal_def, Fintype.sum_bool]
  simp [PMF.uniformFintype_apply, Real.negMulLog, Real.log_inv]; ring

private lemma diagThree_pair_mi {m m' : Fin 3} :
    (mutualInfoRV (fun x : Fin 3 → Bool ↦ x m) (fun x : Fin 3 → Bool ↦ x m')
      diagThreeMeasure).toReal = Real.log 2 := by
  have hmap : diagThreeMeasure.map (fun x : Fin 3 → Bool ↦ (x m, x m')) =
      diagonalBoolMeasure := by
    rw [diagThreeMeasure, Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      diagonalBoolMeasure_def, uniformBoolMeasure_def]
    congr 1; ext s hs
    rw [PMF.toMeasure_apply _ hs, tsum_fintype, Fintype.sum_bool]
    simp [PMF.uniformFintype_apply, Set.indicator, add_comm]
  rw [mutualInfoRV_def, hmap, mutualInfo_diagonalBoolMeasure, ENNReal.toReal_ofReal
    (Real.log_pos (by norm_num)).le]

/-- **Counterexample to $\kappa \in [0, 1]$ (`eq:kappa-def`) for $M \ge 3$**:
For $M = 3$ identical Bernoulli$(1/2)$ modalities ($X_1 = X_2 = X_3$),
$I_{\mathrm{cross}} = \sum_{m \neq m'} I(X_m; X_{m'}) = 6 \log 2$ while $\sum_m H_m = 3 \log 2$, so
$\varrho = 2 > 1$ and $\kappa = (1 - \varrho)/(M - 1) = -1/2 < 0$. -/
theorem counterexample_kappa_negative_three_modalities :
    redundancyRatio diagThreeMeasure = 2 ∧
      modalitySkewCoeff diagThreeMeasure = -(1 / 2) ∧
      modalitySkewCoeff diagThreeMeasure < 0 := by
  have hsumH : ∑ m : Fin 3, modalityMarginalEntropy diagThreeMeasure m = 3 * Real.log 2 := by
    rw [Fin.sum_univ_three, diagThree_entropy 0, diagThree_entropy 1, diagThree_entropy 2]; ring
  have hcross : crossModalRedundancy diagThreeMeasure = 6 * Real.log 2 := by
    rw [crossModalRedundancy_def, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, ne_eq, not_true_eq_false, ↓reduceIte, zero_add, add_zero]
    rw [ite_eq_left (by decide : (0 : Fin 3) ≠ 1), ite_eq_left (by decide : (0 : Fin 3) ≠ 2),
      ite_eq_left (by decide : (1 : Fin 3) ≠ 0), ite_eq_left (by decide : (1 : Fin 3) ≠ 2),
      ite_eq_left (by decide : (2 : Fin 3) ≠ 0), ite_eq_left (by decide : (2 : Fin 3) ≠ 1),
      diagThree_pair_mi, diagThree_pair_mi, diagThree_pair_mi, diagThree_pair_mi,
      diagThree_pair_mi, diagThree_pair_mi]
    ring
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hrho : redundancyRatio diagThreeMeasure = 2 := by
    rw [redundancyRatio_def, hcross, hsumH]; field_simp; norm_num
  have hkappa : modalitySkewCoeff diagThreeMeasure = -(1 / 2) := by
    rw [modalitySkewCoeff_def, hrho]; norm_num
  exact ⟨hrho, hkappa, by linarith⟩

end KappaThreeModalities

/-! ### Counterexample 6: Unimodal κ division by zero (`sec/1_intro.tex:226-227`) -/

section UnimodalKappaCounterexample

/-- **Counterexample to $\kappa = 0$ at $M = 1$ (`sec/1_intro.tex:226-227`)**:
For $M = 1$ with a non-degenerate $\mathrm{Bernoulli}(1/2)$ query modality `PX` on
`Fin 1 → Bool`, $I_{\mathrm{cross}} = 0$, $H_0 = \log 2 > 0$, and $\varrho = 0$, so the numerator
$1 - \varrho = 1 \neq 0$ while the denominator $M - 1 = 0$, showing $\kappa = (1 - \varrho)/(M - 1)$
divides a nonzero numerator by zero rather than genuinely evaluating to zero. -/
theorem unimodal_kappa_division_by_zero :
    let PX : Measure (∀ _ : Fin 1, Bool) :=
      (PMF.uniformFintype Bool).toMeasure.map (fun b : Bool ↦ fun _ : Fin 1 ↦ b)
    crossModalRedundancy PX = 0 ∧
      modalityMarginalEntropy PX 0 = Real.log 2 ∧
      0 < modalityMarginalEntropy PX 0 ∧
      redundancyRatio PX = 0 ∧
      1 - redundancyRatio PX = 1 ∧
      1 - redundancyRatio PX ≠ 0 ∧
      ((1 : ℕ) : ℝ) - 1 = 0 := by
  intro PX
  have hcross : crossModalRedundancy PX = 0 := by
    rw [crossModalRedundancy_def]
    simp [Fin.eq_zero]
  have hmap : PX.map (fun x : ∀ _ : Fin 1, Bool ↦ x 0) =
      (PMF.uniformFintype Bool).toMeasure := by
    rw [show PX = (PMF.uniformFintype Bool).toMeasure.map (fun b : Bool ↦ fun _ : Fin 1 ↦ b)
        from rfl,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    exact Measure.map_id
  have hH0 : modalityMarginalEntropy PX 0 = Real.log 2 := by
    rw [modalityMarginalEntropy_def, shannonEntropyRVReal_def, hmap,
      shannonEntropyReal_toMeasure, pmfShannonEntropyReal_def, Fintype.sum_bool]
    simp [PMF.uniformFintype_apply, Real.negMulLog, Real.log_inv]
    ring
  have hH0_pos : 0 < modalityMarginalEntropy PX 0 := by
    rw [hH0]
    exact Real.log_pos (by norm_num)
  have hrho : redundancyRatio PX = 0 := by
    rw [redundancyRatio_def, hcross, zero_div]
  have hnum : 1 - redundancyRatio PX = 1 := by
    rw [hrho, sub_zero]
  refine ⟨hcross, hH0, hH0_pos, hrho, hnum, ?_, ?_⟩
  · rw [hnum]
    exact one_ne_zero
  · norm_num

end UnimodalKappaCounterexample

/-! ### Counterexample 7: Lemma 6.3 Gaussian cell-probability bound (`lem:bias-var`) -/

section Lemma63Counterexample

/-- **Counterexample to the proof of `lem:bias-var` (`sec/2_formatting.tex:335-357`)**:
Using `PX := skewQueryPMF.toMeasure` ($M = 2$, $H_0 = \log 2$, $H_1 = 0$,
$\overline{H} = (\log 2)/2$, $\Delta H = \log 2$):
1. For $K = ![2, 1]$ satisfying $\log K_m = H_m$ and any $\gamma \neq 0$,
   $\sum_m \overline{H} - \gamma^2 \Delta H < \sum_m \log K_m$, refuting the proof inequality
   $\sum_m \log K_m \le M \overline{H} - \gamma^2 \Delta H$ (`sec/2_formatting.tex:355`).
2. For any $\gamma \neq 0$, $\varepsilon > 0$, and positive normalized cell counts $k_m$ satisfying
   $k_m e^{-H_m} e^{-\tau_m^2} = 1$, we have $\log k_m = H_m + \tau_m^2$ (the opposite sign to
   $H_m - \tau_m^2$) and $\sum_m \overline{H} + \gamma^2 \Delta H < \sum_m \log k_m$, exceeding
   even the lemma's stated upper bound. -/
theorem counterexample_lemma63_gaussian_cell_prob :
    let PX : Measure (∀ _ : Fin 2, Bool) := skewQueryPMF.toMeasure
    let H : Fin 2 → ℝ := modalityMarginalEntropy PX
    let K : Fin 2 → ℕ := ![2, 1]
    (∀ m : Fin 2, Real.log (K m : ℝ) = H m) ∧
      (∀ γ : ℝ, γ ≠ 0 →
        (∑ _ : Fin 2, balancedEntropy PX) - γ ^ 2 * entropyImbalance PX <
          ∑ m : Fin 2, Real.log (K m : ℝ)) ∧
      (∀ γ ε : ℝ, γ ≠ 0 → 0 < ε →
        (∃ k : Fin 2 → ℝ, ∀ m : Fin 2, 0 < k m ∧
          k m * (Real.exp (- H m) * Real.exp (- (regularizedTemperature H γ ε m) ^ 2)) = 1) ∧
        (∀ k : Fin 2 → ℝ,
          (∀ m : Fin 2, 0 < k m ∧
            k m * (Real.exp (- H m) * Real.exp (- (regularizedTemperature H γ ε m) ^ 2)) = 1) →
          (∀ m : Fin 2, Real.log (k m) = H m + regularizedTemperature H γ ε m ^ 2) ∧
            (∑ _ : Fin 2, balancedEntropy PX) + γ ^ 2 * entropyImbalance PX <
              ∑ m : Fin 2, Real.log (k m))) := by
  intro PX H K
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : ∀ m : Fin 2, Real.log (K m : ℝ) = H m := fun m ↦ by
    fin_cases m <;> simp [K, H, PX, skew_modality0_entropy, skew_modality1_entropy]
  have hsumK : (∑ m : Fin 2, Real.log (K m : ℝ)) = Real.log 2 := by
    rw [Fin.sum_univ_two, hK 0, hK 1]
    simp [H, PX, skew_modality0_entropy, skew_modality1_entropy]
  have hsumbal : (∑ _ : Fin 2, balancedEntropy PX) = Real.log 2 := by
    rw [Fin.sum_univ_two]; simp [PX, skew_balancedEntropy]
  refine ⟨hK, fun γ hγ ↦ ?_, fun γ ε hγ hε ↦ ?_⟩
  · rw [hsumbal, hsumK]; simp only [PX, skew_entropyImbalance]
    linarith [mul_pos (sq_pos_iff.mpr hγ) hlog2_pos]
  · refine ⟨⟨fun m ↦ Real.exp (H m + regularizedTemperature H γ ε m ^ 2), fun m ↦
      ⟨Real.exp_pos _, by rw [← Real.exp_add, ← Real.exp_add,
        show (H m + regularizedTemperature H γ ε m ^ 2) +
          (-H m + -regularizedTemperature H γ ε m ^ 2) = 0 by ring, Real.exp_zero]⟩⟩,
      fun k hk ↦ ?_⟩
    have hlogk : ∀ m : Fin 2, Real.log (k m) = H m + regularizedTemperature H γ ε m ^ 2 :=
      fun m ↦ by
        obtain ⟨hk_pos, hnorm⟩ := hk m
        have hlog := congr_arg Real.log hnorm
        rw [Real.log_mul hk_pos.ne' (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne',
          Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',
          Real.log_exp, Real.log_exp, Real.log_one] at hlog
        linarith
    have hτsq : ∀ m : Fin 2,
        regularizedTemperature H γ ε m ^ 2 = γ ^ 2 * (|H m - balancedEntropy PX| + ε) :=
      fun m ↦ by
        rw [regularizedTemperature_def, mul_pow,
          Real.sq_sqrt (add_nonneg (abs_nonneg _) hε.le), balancedEntropy_def PX, Nat.cast_ofNat]
    have hsumH : (∑ m : Fin 2, H m) = ∑ _ : Fin 2, balancedEntropy PX := by
      rw [Fin.sum_univ_two, hsumbal]; simp [H, PX, skew_modality0_entropy, skew_modality1_entropy]
    have hsumτ : (∑ m : Fin 2, regularizedTemperature H γ ε m ^ 2) =
        γ ^ 2 * entropyImbalance PX + 2 * γ ^ 2 * ε := by
      simp_rw [hτsq]; rw [Fin.sum_univ_two, entropyImbalance_def, Fin.sum_univ_two]
      dsimp [H, PX]; ring
    have hsumk : (∑ m : Fin 2, Real.log (k m)) =
        (∑ _ : Fin 2, balancedEntropy PX) + γ ^ 2 * entropyImbalance PX + 2 * γ ^ 2 * ε := by
      simp_rw [hlogk]; rw [Finset.sum_add_distrib, hsumH, hsumτ]; ring
    have htail : 0 < 2 * γ ^ 2 * ε := mul_pos (mul_pos zero_lt_two (sq_pos_iff.mpr hγ)) hε
    exact ⟨hlogk, by linarith⟩

end Lemma63Counterexample

/-! ### Counterexample 10: Skew-penalised converse at zero distortion (`thm:converse`) -/

section ConverseZeroDistortionCounterexample

/-- Joint query-document law on `(Fin 2 → Bool) × Fin 2` pairing `skewQueryPMF` with
$Y = \mathbf{1}_{X_0 = \mathrm{true}}$. -/
def converseZeroDistMeasure : Measure ((∀ _ : Fin 2, Bool) × Fin 2) :=
  skewQueryPMF.toMeasure.map (fun x ↦ (x, if x 0 then (1 : Fin 2) else 0))

local instance instIsProbabilityMeasureConverseZeroDistMeasure :
    IsProbabilityMeasure converseZeroDistMeasure :=
  ⟨by rw [converseZeroDistMeasure, Measure.map_apply Measurable.of_discrete MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

private lemma converseZeroDist_fst :
    converseZeroDistMeasure.fst = skewQueryPMF.toMeasure := by
  rw [converseZeroDistMeasure, Measure.fst,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  exact Measure.map_id

private lemma converseZeroDist_snd_entropy :
    shannonEntropyRVReal Prod.snd converseZeroDistMeasure = Real.log 2 := by
  let e : Bool ≃ᵐ Fin 2 :=
    { toFun := fun b ↦ if b then 1 else 0
      invFun := fun i ↦ decide (i = 1)
      left_inv := fun b ↦ by cases b <;> decide
      right_inv := fun i ↦ by fin_cases i <;> decide
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  have hmap : converseZeroDistMeasure.map Prod.snd =
      (PMF.uniformFintype Bool).toMeasure.map e := by
    rw [converseZeroDistMeasure, Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      ← skew_map_zero, Measure.map_map Measurable.of_discrete Measurable.of_discrete]; rfl
  rw [shannonEntropyRVReal_def, hmap, shannonEntropyReal_map_equiv, shannonEntropyReal_toMeasure,
    (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl, Fintype.card_bool]; norm_num

/-- **Counterexample to `thm:converse` (`eq:converse-main`) at $D = 0$**:
For $M = 2$ skewed modalities (`skewQueryPMF`, where $\kappa = 1$ and $\Delta H = \log 2$) and
$N = 2$ documents with $Y = \mathbf{1}_{X_0}$ ($H(Y) = \log 2$), the deterministic encoder
$f(x) = \mathrm{pure}(\mathbf{1}_{x_0})$ and decoder $g(0) = 1$, $g(1) = \mathrm{swap}\,0\,1$
achieve $D = 0$ at rate $I(X; C) = \log 2$, violating both
$I(X; C) \ge R_{\mathrm{rank}}^{\mathrm{rep}}(0) + \kappa \Delta H = 2 \log 2$ and
$I(X; C) \ge R_{\mathrm{rank}}(0) + \kappa \Delta H = 2 \log 2$. -/
theorem counterexample_converse_skew_penalty_at_zero_distortion :
    let P := converseZeroDistMeasure
    let f : (∀ _ : Fin 2, Bool) → PMF (Fin 2) := fun x ↦ PMF.pure (if x 0 then 1 else 0)
    let g : Fin 2 → Equiv.Perm (Fin 2) := fun c ↦ if c = 0 then 1 else Equiv.swap 0 1
    P.fst = skewQueryPMF.toMeasure ∧
      shannonEntropyRVReal Prod.snd P = Real.log 2 ∧
      retrievalExpectedDistortion P f g = 0 ∧
      retrievalEncoderMutualInfo P f = Real.log 2 ∧
      repairedRankingFanoBound 2 (shannonEntropyRVReal Prod.snd P) 0 = Real.log 2 ∧
      rankingFanoBound 2 0 = Real.log 2 ∧
      retrievalEncoderMutualInfo P f <
        repairedRankingFanoBound 2 (shannonEntropyRVReal Prod.snd P) 0 +
          modalitySkewCoeff P.fst * entropyImbalance P.fst ∧
      retrievalEncoderMutualInfo P f <
        rankingFanoBound 2 0 + modalitySkewCoeff P.fst * entropyImbalance P.fst := by
  intro P f g
  have hfst : P.fst = skewQueryPMF.toMeasure := converseZeroDist_fst
  have hHY : shannonEntropyRVReal Prod.snd P = Real.log 2 := converseZeroDist_snd_entropy
  have hD : retrievalExpectedDistortion P f g = 0 := by
    rw [retrievalExpectedDistortion_def]
    dsimp only [P]
    rw [converseZeroDistMeasure,
      integral_map Measurable.of_discrete.aemeasurable Integrable.of_finite.aestronglyMeasurable]
    have hzero : ∀ x : ∀ _ : Fin 2, Bool,
        (∑ c : Fin 2, (f x c).toReal * rankingDistortion (g c) (if x 0 then 1 else 0)) = 0 :=
      fun x ↦ by
        cases hx : x 0 <;>
          simp [f, g, hx, Fin.sum_univ_two, rankingDistortion_def, reciprocalRank_def]
    simp_rw [hzero, integral_zero]
  have hout : channelOutputPMF skewQueryPMF f = PMF.uniformFintype (Fin 2) := by
    ext c
    rw [channelOutputPMF_apply_fintype, PMF.uniformFintype_apply,
      ← (finTwoArrowEquiv Bool).symm.sum_comp]
    fin_cases c <;> simp [Fintype.sum_prod_type, skewQueryPMF, PMF.ofFintype_apply, f]
  have hmi : retrievalEncoderMutualInfo P f = Real.log 2 := by
    rw [retrievalEncoderMutualInfo_def]
    have hpmf : P.fst.toPMF = skewQueryPMF := by
      have hp : P.fst.toPMF.toMeasure = skewQueryPMF.toMeasure := by
        rw [Measure.toPMF_toMeasure, hfst]
      ext x
      rw [← PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hp,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    rw [hpmf, channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, hout,
      (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl, Fintype.card_fin]
    simp [f, pmfShannonEntropyReal_pure]
  have hrep : repairedRankingFanoBound 2 (shannonEntropyRVReal Prod.snd P) 0 = Real.log 2 := by
    rw [repairedRankingFanoBound_def, hHY]; simp
  have hrank : rankingFanoBound 2 0 = Real.log 2 := by rw [rankingFanoBound_def]; norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨hfst, hHY, hD, hmi, hrep, hrank, ?_, ?_⟩
  · rw [hmi, hrep, hfst, skew_modalitySkewCoeff, skew_entropyImbalance, one_mul]; linarith
  · rw [hmi, hrank, hfst, skew_modalitySkewCoeff, skew_entropyImbalance, one_mul]; linarith

/-- **Counterexample to `thm:converse` (`eq:converse-main`) under all standing guards at $N = 4$,
$M = 2$, $D = 0$**:
With $X_0 \sim \mathrm{Unif}(\mathrm{Fin}\,4)$, $X_1 \equiv 0$, $Y = X_0$,
$f(x) = \mathrm{pure}(x_0)$, and $g(c) = \mathrm{swap}\,0\,c$, all standing guards
(`M ≥ 2`, `N ≥ 4`, `∑_m H_m = log 4 > 0`, `D = 0`, `2D ≤ 1 - 1/N`) hold and $D = 0$, while
$I(X; C) = \log 4 < 2 \log 4 = R_{\mathrm{rank}}^{\mathrm{rep}}(0) + \kappa \Delta H$. -/
theorem counterexample_converse_skew_penalty_fin4 :
    let P := ((PMF.uniformFintype (Fin 4)).map (fun a : Fin 4 ↦ (![a, 0], a))).toMeasure
    let f : (∀ _ : Fin 2, Fin 4) → PMF (Fin 4) := fun x ↦ PMF.pure (x 0)
    let g : Fin 4 → Equiv.Perm (Fin 4) := fun c ↦ Equiv.swap 0 c
    0 < (∑ m : Fin 2, modalityMarginalEntropy P.fst m) ∧
      shannonEntropyRVReal Prod.snd P = Real.log 4 ∧
      retrievalExpectedDistortion P f g = 0 ∧
      retrievalEncoderMutualInfo P f = Real.log 4 ∧
      repairedRankingFanoBound 4 (shannonEntropyRVReal Prod.snd P) 0 = Real.log 4 ∧
      modalitySkewCoeff P.fst * entropyImbalance P.fst = Real.log 4 ∧
      retrievalEncoderMutualInfo P f <
        repairedRankingFanoBound 4 (shannonEntropyRVReal Prod.snd P) 0 +
          modalitySkewCoeff P.fst * entropyImbalance P.fst := by
  intro P f g
  have hP_eq : P = (PMF.uniformFintype (Fin 4)).toMeasure.map (fun a : Fin 4 ↦ (![a, 0], a)) :=
    (PMF.toMeasure_map _ _ Measurable.of_discrete).symm
  have hmap0 : P.fst.map (fun x : ∀ _ : Fin 2, Fin 4 ↦ x 0) =
      (PMF.uniformFintype (Fin 4)).toMeasure := by
    rw [Measure.fst, hP_eq, Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    exact Measure.map_id
  have hmap1 : P.fst.map (fun x : ∀ _ : Fin 2, Fin 4 ↦ x 1) = Measure.dirac 0 := by
    rw [Measure.fst, hP_eq, Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      show (((fun x : ∀ _ : Fin 2, Fin 4 ↦ x 1) ∘ Prod.fst) ∘
        fun a : Fin 4 ↦ (![a, 0], a)) = fun _ ↦ (0 : Fin 4) by ext a; simp,
      Measure.map_const, measure_univ, one_smul]
  have hH0 : modalityMarginalEntropy P.fst 0 = Real.log 4 := by
    rw [modalityMarginalEntropy_def, shannonEntropyRVReal_def, hmap0, shannonEntropyReal_toMeasure,
      (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl, Fintype.card_fin]
    norm_num
  have hH1 : modalityMarginalEntropy P.fst 1 = 0 := by
    rw [modalityMarginalEntropy_def, shannonEntropyRVReal_def, hmap1, shannonEntropyReal_dirac]
  have hsumH : ∑ m : Fin 2, modalityMarginalEntropy P.fst m = Real.log 4 := by
    rw [Fin.sum_univ_two, hH0, hH1, add_zero]
  have hbal : balancedEntropy P.fst = Real.log 4 / 2 := by
    rw [balancedEntropy_def, hsumH]; norm_num
  have himb : entropyImbalance P.fst = Real.log 4 := by
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    rw [entropyImbalance_def, Fin.sum_univ_two, hH0, hH1, hbal,
      show Real.log 4 - Real.log 4 / 2 = Real.log 4 / 2 by ring,
      show (0 : ℝ) - Real.log 4 / 2 = -(Real.log 4 / 2) by ring,
      abs_of_pos (by positivity), abs_neg, abs_of_pos (by positivity)]
    ring
  have hcross : crossModalRedundancy P.fst = 0 := by
    rw [crossModalRedundancy_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [ne_eq, zero_ne_one, not_false_eq_true, ↓reduceIte, one_ne_zero, not_true_eq_false,
      zero_add, add_zero]
    have hm0 : Measurable (fun x : ∀ _ : Fin 2, Fin 4 ↦ x 0) := Measurable.of_discrete
    have hm1 : Measurable (fun x : ∀ _ : Fin 2, Fin 4 ↦ x 1) := Measurable.of_discrete
    have hindep : (fun x : ∀ _ : Fin 2, Fin 4 ↦ x 0) ⟂ᵢ[P.fst]
        (fun x : ∀ _ : Fin 2, Fin 4 ↦ x 1) := by
      rw [indepFun_iff_map_prod_eq_prod_map_map hm0.aemeasurable hm1.aemeasurable,
        hmap0, hmap1, Measure.fst, hP_eq,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        show (((fun x : ∀ _ : Fin 2, Fin 4 ↦ (x 0, x 1)) ∘ Prod.fst) ∘
          fun y : Fin 4 ↦ (![y, 0], y)) = fun y : Fin 4 ↦ (y, (0 : Fin 4)) by ext y <;> simp]
      refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
      rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton (a, b))]
      conv_rhs => rw [← Set.singleton_prod_singleton, Measure.prod_prod]
      by_cases hb : b = 0
      · subst hb
        rw [show (fun y : Fin 4 ↦ (y, (0 : Fin 4))) ⁻¹' {(a, 0)} = {a} by ext y; simp,
          Measure.dirac_apply_of_mem (Set.mem_singleton _), mul_one]
      · rw [show (fun y : Fin 4 ↦ (y, (0 : Fin 4))) ⁻¹' {(a, b)} = ∅ by ext y; simp [Ne.symm hb],
          measure_empty, Measure.dirac_apply' _ (measurableSet_singleton _),
          Set.indicator_of_notMem (by simp [Ne.symm hb]), mul_zero]
    have hmi01 : mutualInfoRV (fun x : ∀ _ : Fin 2, Fin 4 ↦ x 0)
        (fun x : ∀ _ : Fin 2, Fin 4 ↦ x 1) P.fst = 0 :=
      (mutualInfoRV_eq_zero_iff_indepFun hm0.aemeasurable hm1.aemeasurable).mpr hindep
    have hmi10 := (mutualInfoRV_comm hm1.aemeasurable hm0.aemeasurable).trans hmi01
    simp [hmi01, hmi10]
  have hκ : modalitySkewCoeff P.fst = 1 := by
    rw [modalitySkewCoeff_def, redundancyRatio_def, hcross, zero_div, sub_zero]; norm_num
  have hsnd : P.snd = (PMF.uniformFintype (Fin 4)).toMeasure := by
    rw [Measure.snd, hP_eq, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    exact Measure.map_id
  have hHY : shannonEntropyRVReal Prod.snd P = Real.log 4 := by
    rw [shannonEntropyRVReal_def, ← Measure.snd, hsnd, shannonEntropyReal_toMeasure,
      (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl, Fintype.card_fin]
    norm_num
  have hD : retrievalExpectedDistortion P f g = 0 := by
    rw [retrievalExpectedDistortion_def, hP_eq,
      integral_map Measurable.of_discrete.aemeasurable Integrable.of_finite.aestronglyMeasurable]
    have hzero : ∀ a : Fin 4,
        (∑ c : Fin 4, (f ![a, 0] c).toReal * rankingDistortion (g c) a) = 0 := fun a ↦ by
      rw [Finset.sum_eq_single a]
      · simp [f, g, rankingDistortion_def, reciprocalRank_def]
      · exact fun c _ hca ↦ by simp [f, PMF.pure_apply, hca]
      · exact fun ha ↦ False.elim (ha (Finset.mem_univ a))
    simp [hzero]
  have hfst_pmf : P.fst.toPMF = (PMF.uniformFintype (Fin 4)).map (fun a : Fin 4 ↦ ![a, 0]) := by
    refine PMF.toMeasure_inj.1 ?_
    rw [Measure.toPMF_toMeasure, Measure.fst, hP_eq,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      PMF.toMeasure_map _ _ Measurable.of_discrete]
    rfl
  have hout : channelOutputPMF P.fst.toPMF f = PMF.uniformFintype (Fin 4) := by
    rw [channelOutputPMF_def, hfst_pmf, PMF.bind_map,
      show ((fun x : ∀ _ : Fin 2, Fin 4 ↦ f x) ∘ fun a : Fin 4 ↦ ![a, 0]) = PMF.pure by
        ext a c; simp [f], PMF.bind_pure]
  have hmi : retrievalEncoderMutualInfo P f = Real.log 4 := by
    rw [retrievalEncoderMutualInfo_def, channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, hout,
      (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl, Fintype.card_fin]
    simp [f, pmfShannonEntropyReal_pure]
  have hrep : repairedRankingFanoBound 4 (shannonEntropyRVReal Prod.snd P) 0 = Real.log 4 := by
    rw [repairedRankingFanoBound_def, hHY]; simp
  have hpen : modalitySkewCoeff P.fst * entropyImbalance P.fst = Real.log 4 := by
    rw [hκ, himb, one_mul]
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨by rw [hsumH]; exact hlog4_pos, hHY, hD, hmi, hrep, hpen, ?_⟩
  rw [hmi, hrep, hpen]
  linarith

/-- Direct negation disproof of the skew-penalised converse (`thm:converse`, `eq:converse-main`)
under ALL standing guards (`M ≥ 2`, `N ≥ 4`, `0 < ∑_m H_m`, `0 ≤ D`, `2D ≤ 1 - 1/N`) at
`M = 2`, `N = 4`, `D = 0`, even with `repairedRankingFanoBound`. -/
theorem disproof_thm_converse :
    ¬ (∀ (M N : ℕ), 2 ≤ M → 4 ≤ N → ∀ (𝒳 : Fin M → Type)
        [∀ m, MeasurableSpace (𝒳 m)] [∀ m, Fintype (𝒳 m)] [∀ m, MeasurableSingletonClass (𝒳 m)]
        (P : Measure ((∀ m, 𝒳 m) × Fin N)) [IsProbabilityMeasure P],
        0 < (∑ m : Fin M, modalityMarginalEntropy P.fst m) →
        ∀ (k : ℕ) (f : (∀ m, 𝒳 m) → PMF (Fin (k + 1))) (g : Fin (k + 1) → Equiv.Perm (Fin N))
          (D : ℝ), 0 ≤ D → 2 * D ≤ 1 - 1 / (N : ℝ) →
        retrievalExpectedDistortion P f g ≤ D →
        repairedRankingFanoBound N (shannonEntropyRVReal Prod.snd P) D +
          modalitySkewCoeff P.fst * entropyImbalance P.fst ≤
          retrievalEncoderMutualInfo P f) := by
  intro h
  obtain ⟨hsum_pos, _, hD, _, _, _, hlt⟩ := counterexample_converse_skew_penalty_fin4
  have hle := h 2 4 (le_refl 2) (le_refl 4) (fun _ ↦ Fin 4)
    ((PMF.uniformFintype (Fin 4)).map (fun a : Fin 4 ↦ (![a, 0], a))).toMeasure
    hsum_pos 3 (fun x ↦ PMF.pure (x 0)) (fun c ↦ Equiv.swap 0 c) 0 le_rfl (by norm_num) hD.le
  linarith

end ConverseZeroDistortionCounterexample

/-! ### Counterexample 13: Ranking top-1 probability Fano bound (`eq:ps-Fano`) -/

section PsFanoCounterexample

private lemma diag_swap_distortion_and_hit (N : ℕ) [NeZero N] :
    let P := ((PMF.uniformFintype (Fin N)).map (fun y : Fin N ↦ (y, y))).toMeasure
    let f : Fin N → PMF (Fin N) := PMF.pure
    let g : Fin N → Equiv.Perm (Fin N) := fun c ↦ Equiv.swap 0 c
    retrievalExpectedDistortion P f g = 0 ∧
      P.real {z : Fin N × Fin N | (g z.1 z.2 : ℕ) = 0} = 1 := by
  intro P f g
  have hP_eq : P = (PMF.uniformFintype (Fin N)).toMeasure.map (fun y : Fin N ↦ (y, y)) :=
    (PMF.toMeasure_map _ _ Measurable.of_discrete).symm
  refine ⟨?_, ?_⟩
  · rw [retrievalExpectedDistortion_def, hP_eq,
      integral_map Measurable.of_discrete.aemeasurable Integrable.of_finite.aestronglyMeasurable]
    have hzero : ∀ y : Fin N,
        (∑ c : Fin N, (f y c).toReal * rankingDistortion (g c) y) = 0 := fun y ↦ by
      rw [Finset.sum_eq_single y]
      · simp [f, g, rankingDistortion_def, reciprocalRank_def]
      · exact fun c _ hcy ↦ by simp [f, PMF.pure_apply, hcy]
      · exact fun hy ↦ False.elim (hy (Finset.mem_univ y))
    simp [hzero]
  · rw [Measure.real, hP_eq, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      show (fun y : Fin N ↦ (y, y)) ⁻¹' {z : Fin N × Fin N | (g z.1 z.2 : ℕ) = 0} = Set.univ by
        ext y; simp [g],
      ← Measure.real, probReal_univ]

/-- **Counterexample to `eq:ps-Fano` (`sec/1_intro.tex:110-116`)**:
1. At $N = 2, D = 0$, `(2 * (1 - 0) * (2 - 1)) / (2 - 3) = -2 < 0`, violating $p_{\mathcal{S}} = 1$.
2. At $N = 3$, the denominator `3 - 3 = 0` (`1/2 - 1/(3 - 1) = 0`), violating $p_{\mathcal{S}} = 1$.
3. At $N = 4, D = 0$, `(2 * (1 - 0) * (4 - 1)) / (4 - 3) = 6 > 1` (vacuous bound exceeding $1$). -/
theorem counterexample_eq_ps_Fano :
    let P₂ := ((PMF.uniformFintype (Fin 2)).map (fun y : Fin 2 ↦ (y, y))).toMeasure
    let g₂ : Fin 2 → Equiv.Perm (Fin 2) := fun c ↦ Equiv.swap 0 c
    let P₃ := ((PMF.uniformFintype (Fin 3)).map (fun y : Fin 3 ↦ (y, y))).toMeasure
    let g₃ : Fin 3 → Equiv.Perm (Fin 3) := fun c ↦ Equiv.swap 0 c
    retrievalExpectedDistortion P₂ PMF.pure g₂ = 0 ∧
      P₂.real {z : Fin 2 × Fin 2 | (g₂ z.1 z.2 : ℕ) = 0} = 1 ∧
      (2 * (1 - (0 : ℝ)) * ((2 : ℝ) - 1)) / ((2 : ℝ) - 3) = -2 ∧
      (2 * (1 - (0 : ℝ)) * ((2 : ℝ) - 1)) / ((2 : ℝ) - 3) < 0 ∧
      (2 * (1 - retrievalExpectedDistortion P₂ PMF.pure g₂) * ((2 : ℝ) - 1)) / ((2 : ℝ) - 3) <
        P₂.real {z : Fin 2 × Fin 2 | (g₂ z.1 z.2 : ℕ) = 0} ∧
      retrievalExpectedDistortion P₃ PMF.pure g₃ = 0 ∧
      P₃.real {z : Fin 3 × Fin 3 | (g₃ z.1 z.2 : ℕ) = 0} = 1 ∧
      ((3 : ℝ) - 3 = 0) ∧ ((1 : ℝ) / 2 - 1 / ((3 : ℝ) - 1) = 0) ∧
      (2 * (1 - retrievalExpectedDistortion P₃ PMF.pure g₃) * ((3 : ℝ) - 1)) / ((3 : ℝ) - 3) <
        P₃.real {z : Fin 3 × Fin 3 | (g₃ z.1 z.2 : ℕ) = 0} ∧
      (2 * (1 - (0 : ℝ)) * ((4 : ℝ) - 1)) / ((4 : ℝ) - 3) = 6 ∧
      (1 : ℝ) < (2 * (1 - (0 : ℝ)) * ((4 : ℝ) - 1)) / ((4 : ℝ) - 3) := by
  intro P₂ g₂ P₃ g₃
  obtain ⟨hD2, hp2⟩ := diag_swap_distortion_and_hit 2
  obtain ⟨hD3, hp3⟩ := diag_swap_distortion_and_hit 3
  refine ⟨hD2, hp2, by norm_num, by norm_num, ?_, hD3, hp3, by norm_num, by norm_num, ?_,
    by norm_num, by norm_num⟩
  · rw [hD2, hp2]; norm_num
  · rw [hD3, hp3]; norm_num

end PsFanoCounterexample

/-! ### Counterexample 14: Zero-distortion rate strictly below H(X) (`sec/1_intro.tex:78`) -/

section ZeroDistortionRateCounterexample

/-- **Counterexample to $R(0) = H(X)$ (`sec/1_intro.tex:78`)**:
On `Bool × Fin 2` with $X \sim \mathrm{Unif}(\mathrm{Bool})$ and deterministic $Y \equiv 0$,
a constant $0$-bit encoder and identity permutation decoder achieve zero distortion, so
$R(0) = 0 < \log 2 = H(X)$. -/
theorem counterexample_zero_distortion_rate_lt_query_entropy :
    let P : Measure (Bool × Fin 2) := (PMF.uniformFintype Bool).toMeasure.prod (Measure.dirac 0)
    retrievalRateDistortion P 0 = 0 ∧
      shannonEntropyRVReal Prod.fst P = Real.log 2 ∧
      retrievalRateDistortion P 0 < shannonEntropyRVReal Prod.fst P := by
  intro P
  have hHX : shannonEntropyRVReal Prod.fst P = Real.log 2 := by
    rw [shannonEntropyRVReal_def, ← Measure.fst, show P.fst = (PMF.uniformFintype Bool).toMeasure
        from Measure.fst_prod, shannonEntropyReal_toMeasure,
      (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl, Fintype.card_bool]
    norm_num
  let f₀ : Bool → PMF (Fin 1) := fun _ ↦ PMF.pure 0
  let g₀ : Fin 1 → Equiv.Perm (Fin 2) := fun _ ↦ 1
  have hdist : retrievalExpectedDistortion P f₀ g₀ = 0 := by
    rw [retrievalExpectedDistortion_def, integral_prod _ Integrable.of_finite]
    simp [f₀, g₀, rankingDistortion_def, reciprocalRank_def]
  have hmi : retrievalEncoderMutualInfo P f₀ = 0 := by
    rw [retrievalEncoderMutualInfo_def, channelMutualInfoNat_eq_zero_of_subsingleton_right]
  have hmem : (0 : ℝ) ∈ {r : ℝ | ∃ (k : ℕ) (f : Bool → PMF (Fin (k + 1)))
      (g : Fin (k + 1) → Equiv.Perm (Fin 2)),
      retrievalExpectedDistortion P f g ≤ 0 ∧ r = retrievalEncoderMutualInfo P f} :=
    ⟨0, f₀, g₀, hdist.le, hmi.symm⟩
  have hnn : ∀ r ∈ {r : ℝ | ∃ (k : ℕ) (f : Bool → PMF (Fin (k + 1)))
      (g : Fin (k + 1) → Equiv.Perm (Fin 2)),
      retrievalExpectedDistortion P f g ≤ 0 ∧ r = retrievalEncoderMutualInfo P f}, 0 ≤ r := by
    rintro r ⟨_, f, _, -, rfl⟩
    rw [retrievalEncoderMutualInfo_def]
    exact channelMutualInfoNat_nonneg _ _
  have hR0 : retrievalRateDistortion P 0 = 0 := by
    rw [retrievalRateDistortion_def]
    exact le_antisymm (csInf_le ⟨0, hnn⟩ hmem) (le_csInf ⟨0, hmem⟩ hnn)
  exact ⟨hR0, hHX, by rw [hR0, hHX]; exact Real.log_pos (by norm_num)⟩

end ZeroDistortionRateCounterexample

/-! ### Joint non-vacuity witness for standing hypotheses -/

section StandingHypothesesNonvacuity

private lemma ennreal_inv_four_add_inv_four :
    (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
  have h4 : (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  rw [h4, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

private def standingJointPMF : PMF ((∀ _ : Fin 2, Bool) × Fin 4) :=
  PMF.ofFintype
    (fun z ↦
      if z.1 1 = false ∧ (if z.1 0 then 2 ≤ (z.2 : ℕ) else (z.2 : ℕ) < 2) then (4 : ℝ≥0∞)⁻¹
      else 0)
    (by
      let e : (Bool × Bool) × Fin 4 ≃ (∀ _ : Fin 2, Bool) × Fin 4 :=
        (finTwoArrowEquiv Bool).symm.prodCongr (Equiv.refl (Fin 4))
      rw [← e.sum_comp]
      simp only [Equiv.prodCongr_apply, finTwoArrowEquiv_symm_apply, Equiv.coe_refl, Fin.isValue,
        Prod.map_fst, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero,
        Prod.map_snd, id_eq, Order.lt_two_iff, Fintype.sum_prod_type, Fin.sum_univ_four,
        Fin.coe_ofNat_eq_mod, Nat.zero_mod, nonpos_iff_eq_zero, OfNat.ofNat_ne_zero, zero_le,
        ite_false_left, Bool.not_eq_true, and_true, Nat.one_mod, Nat.not_ofNat_le_one, Std.le_refl,
        Nat.reduceMod, ite_false_right, Nat.mod_succ, Nat.reduceLeDiff, Fintype.univ_bool,
        Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true, Finset.sum_insert, false_and,
        ↓reduceIte, add_zero, Finset.sum_singleton, true_and, zero_add, Bool.false_eq_true, e]
      rw [ennreal_inv_four_add_inv_four, ENNReal.inv_two_add_inv_two])

private lemma standingJointMeasure_fst :
    standingJointPMF.toMeasure.fst = skewQueryPMF.toMeasure := by
  ext s hs
  rw [Measure.fst_apply hs, PMF.toMeasure_apply standingJointPMF (hs.preimage measurable_fst),
    PMF.toMeasure_apply skewQueryPMF hs, tsum_fintype, tsum_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ s
  · simp only [Set.mem_preimage, hx, Set.indicator_of_mem, Fin.sum_univ_four,
      standingJointPMF, skewQueryPMF, PMF.ofFintype_apply]
    by_cases hx1 : x 1 = false <;> by_cases hx0 : x 0 = true <;>
      simp [hx1, hx0, ennreal_inv_four_add_inv_four]
  · simp [hx]

/-- Joint non-vacuity witness for the paper's standing assumptions: exhibits a concrete joint
probability law `P` on `(Fin 2 → Bool) × Fin 4` (`M = 2`, `N = 4`) whose query marginal
`P.fst = skewQueryPMF.toMeasure` has `0 < ΔH` and `0 < κ`, an encoder-decoder `(f, g)` over
`C = Fin 2` achieving `0 < D` and `2 D ≤ 1 - 1 / 4`, and an equiprobable measurable disjoint
covering partition `B` of the modality spaces. -/
theorem standing_hypotheses_nonvacuity :
    ∃ (P : Measure ((∀ _ : Fin 2, Bool) × Fin 4))
      (f : (∀ _ : Fin 2, Bool) → PMF (Fin 2))
      (g : Fin 2 → Equiv.Perm (Fin 4))
      (B : ∀ m : Fin 2, Fin ((![2, 1] : Fin 2 → ℕ) m) → Set Bool),
      IsProbabilityMeasure P ∧
        P.fst = skewQueryPMF.toMeasure ∧
        0 < entropyImbalance P.fst ∧
        0 < modalitySkewCoeff P.fst ∧
        0 < retrievalExpectedDistortion P f g ∧
        2 * retrievalExpectedDistortion P f g ≤ 1 - 1 / (4 : ℝ) ∧
        (∀ m : Fin 2, ∀ k : Fin ((![2, 1] : Fin 2 → ℕ) m), MeasurableSet (B m k)) ∧
        (∀ m : Fin 2, Pairwise (Function.onFun Disjoint (B m))) ∧
        (∀ m : Fin 2, (⋃ k : Fin ((![2, 1] : Fin 2 → ℕ) m), B m k) = Set.univ) ∧
        (∀ m : Fin 2, ∀ k : Fin ((![2, 1] : Fin 2 → ℕ) m),
          P.fst.real ((fun x ↦ x m) ⁻¹' B m k) =
            Real.exp (- modalityMarginalEntropy P.fst m)) := by
  let P : Measure ((∀ _ : Fin 2, Bool) × Fin 4) := standingJointPMF.toMeasure
  have hP : IsProbabilityMeasure P := inferInstance
  let f : (∀ _ : Fin 2, Bool) → PMF (Fin 2) := fun x ↦ PMF.pure (if x 0 then 1 else 0)
  let g : Fin 2 → Equiv.Perm (Fin 4) :=
    fun c ↦ if c = 0 then 1 else Equiv.swap 0 2 * Equiv.swap 1 3
  let B : ∀ m : Fin 2, Fin ((![2, 1] : Fin 2 → ℕ) m) → Set Bool := fun m k ↦
    if m = 0 then (if (k : ℕ) = 0 then {false} else {true}) else Set.univ
  have hfst : P.fst = skewQueryPMF.toMeasure := standingJointMeasure_fst
  have hswap2 : (Equiv.swap (0 : Fin 4) 2) ((Equiv.swap (1 : Fin 4) 3) 2) = 0 := by
    simp [Equiv.swap_apply_def]
  have hswap3 : (Equiv.swap (0 : Fin 4) 2) ((Equiv.swap (1 : Fin 4) 3) 3) = 1 := by
    simp [Equiv.swap_apply_def]
  have hD : retrievalExpectedDistortion P f g = 1 / 4 := by
    rw [retrievalExpectedDistortion_def, integral_fintype Integrable.of_finite]
    simp only [Measure.real, P, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      smul_eq_mul, Fintype.sum_prod_type]
    rw [← (finTwoArrowEquiv Bool).symm.sum_comp]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_four, Fin.sum_univ_two,
      finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, standingJointPMF, PMF.ofFintype_apply, Fin.val_zero, Fin.val_one,
      f, PMF.pure_apply, g, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, false_and,
      true_and, Nat.reduceLeDiff, Nat.reduceLT, one_ne_zero, rankingDistortion_def,
      reciprocalRank_def, Equiv.Perm.one_apply, Equiv.Perm.mul_apply, hswap2, hswap3,
      ENNReal.toReal_zero, ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  have hmeas : ∀ m : Fin 2, ∀ k : Fin ((![2, 1] : Fin 2 → ℕ) m), MeasurableSet (B m k) :=
    fun _ _ ↦ MeasurableSet.of_discrete
  refine ⟨P, f, g, B, hP, hfst, ?_, ?_, by rw [hD]; norm_num, by rw [hD]; norm_num, hmeas,
    ?_, ?_, ?_⟩
  · rw [hfst, skew_entropyImbalance]; exact Real.log_pos (by norm_num)
  · rw [hfst, skew_modalitySkewCoeff]; exact zero_lt_one
  · intro m k₁ k₂ hne
    fin_cases m <;> dsimp at k₁ k₂
    · fin_cases k₁ <;> fin_cases k₂ <;> simp_all [Function.onFun, B]
    · exact absurd (Fin.ext (by have := k₁.isLt; have := k₂.isLt; omega)) hne
  · intro m
    fin_cases m <;> dsimp
    · ext b; cases b <;> simp [B, Fin.exists_fin_two]
    · ext b; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, B]; exact ⟨⟨0, by decide⟩, trivial⟩
  · intro m k
    rw [hfst, Measure.real, ← Measure.map_apply Measurable.of_discrete (hmeas m k)]
    fin_cases m <;> dsimp at k ⊢
    · rw [skew_map_zero, skew_modality0_entropy, Real.exp_neg, Real.exp_log (by norm_num)]
      fin_cases k <;> simp [B, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.uniformFintype_apply]
    · rw [skew_map_one, skew_modality1_entropy, neg_zero, Real.exp_zero]; simp [B]

end StandingHypothesesNonvacuity

end Papers.arxiv_2509_11054

end
