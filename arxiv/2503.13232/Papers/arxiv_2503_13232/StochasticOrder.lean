module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Clarkson, Konstantin Avrachenkov,
   Eitan Altman, "Queues with inspection cost: To see or not to see?", arXiv:2503.13232 (v1),
   https://arxiv.org/abs/2503.13232, DOI: https://doi.org/10.1007/s11134-025-09940-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.ConditionalLikelihoodRatio
public import Papers.arxiv_2503_13232.UtilityAlgebra

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stochastic Ordering and Monotonicity of Steady-State Queue Statistics

Formalizes Section 3 (`sec:props`) likelihood-ratio dominance, usual stochastic dominance, and
Lemma 1 (`lem:monoPandE`) of Clarkson, Avrachenkov, and Altman (2025).

## Main declarations

- `steadyStatePMF`, `steadyStateNatMeasure`, `steadyStateMeasure`: canonical `PMF ℕ`, `Measure ℕ`,
  and Borel pushforward probability measure on `ℝ` of the steady-state queue length `Q`.
- `probQueueGe_eq_measureReal`, `probQueueLt_eq_measureReal`, `expectedQueue_eq_integral`,
  `condExpectedQueueLt_eq_integral_cond`, `condExpectedQueueGe_eq_integral_cond`: exact measure-
  and `ProbabilityTheory.cond`-based representations of queue-length probabilities and moments.
- `steadyState_isLikelihoodRatioDominated`, `steadyState_isStochasticallyDominated`,
  `steadyState_cond_lt_isStochasticallyDominated`, `steadyState_cond_ge_isStochasticallyDominated`:
  unconditional and conditional likelihood-ratio dominance and usual stochastic dominance
  (`ProbabilityTheory.IsStochasticallyDominated`, via Shaked & Shanthikumar Theorems 1.C.1 and
  1.C.6) under increased state-dependent traffic intensities `(ρ_L, ρ_U)`.
- `lemma1_probQueueGe_mono`, `lemma1_probQueueGe_strictMono`, `lemma1_expectedQueue_strictMono`,
  `lemma1_condExpectedQueueLt_mono`, `lemma1_condExpectedQueueGe_mono`: Lemma 1 (`lem:monoPandE`).

## Source correspondence

- `PriceofInfo.tex`, Section 3 (`sec:props`), eq.
  `\eqref{eqn:proof_seq}` and Lemma 1 (`lem:monoPandE`).

## Formalization Notes

- Lemma 1 `(i)` (`lem:monoPandE`, `PriceofInfo.tex:205–213`) asserts strict increase of
  `P(Q ≥ x)` for all `x ∈ {0, 1, 2, ...}`; at `x = 0`, `P(Q ≥ 0) = 1` identically, and for
  `x > n_e` when `ρ_U = ρ'_U = 0`, `P(Q ≥ x) = 0`. `lemma1_probQueueGe_strictMono` establishes
  strict monotonicity for all `1 ≤ x ≤ n_e` (and for all `1 ≤ x` whenever `0 < ρ'_U`). See
  `Papers/arxiv_2503_13232/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2503_13232

noncomputable section

/-- Steady-state queue-length distribution as a canonical `PMF ℕ`. -/
def steadyStatePMF {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) : PMF ℕ :=
  ⟨fun k ↦ ENNReal.ofReal (steadyStateProb lam mu R c_w P_I P_J k), by
    refine CompleteLattice.summable.hasSum_iff.2 ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (steadyStateProb_nonneg hp hs)
      (hasSum_steadyStateProb hp hs).summable,
      (hasSum_steadyStateProb hp hs).tsum_eq, ENNReal.ofReal_one]⟩

@[simp]
lemma steadyStatePMF_apply {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) (k : ℕ) :
    steadyStatePMF hp hs k = ENNReal.ofReal (steadyStateProb lam mu R c_w P_I P_J k) := by
  dsimp only [steadyStatePMF]
  rfl

/-- Steady-state queue-length probability measure on `ℕ`. -/
def steadyStateNatMeasure (lam mu R c_w P_I P_J : ℝ) : MeasureTheory.Measure ℕ :=
  (MeasureTheory.Measure.count : MeasureTheory.Measure ℕ).withDensity fun k ↦
    ENNReal.ofReal (steadyStateProb lam mu R c_w P_I P_J k)

lemma steadyStateNatMeasure_def (lam mu R c_w P_I P_J : ℝ) :
    steadyStateNatMeasure lam mu R c_w P_I P_J =
      (MeasureTheory.Measure.count : MeasureTheory.Measure ℕ).withDensity fun k ↦
        ENNReal.ofReal (steadyStateProb lam mu R c_w P_I P_J k) := by
  dsimp only [steadyStateNatMeasure]

/-- Borel pushforward probability measure of the steady-state queue length `Q` along
`Nat.cast : ℕ → ℝ`. -/
def steadyStateMeasure (lam mu R c_w P_I P_J : ℝ) : MeasureTheory.Measure ℝ :=
  ((MeasureTheory.Measure.count : MeasureTheory.Measure ℕ).withDensity fun k ↦
    ENNReal.ofReal (steadyStateProb lam mu R c_w P_I P_J k)).map (Nat.cast : ℕ → ℝ)

lemma steadyStateMeasure_def (lam mu R c_w P_I P_J : ℝ) :
    steadyStateMeasure lam mu R c_w P_I P_J =
      ((MeasureTheory.Measure.count : MeasureTheory.Measure ℕ).withDensity fun k ↦
        ENNReal.ofReal (steadyStateProb lam mu R c_w P_I P_J k)).map (Nat.cast : ℕ → ℝ) := by
  dsimp only [steadyStateMeasure]

theorem steadyStateNatMeasure_eq_pmf_toMeasure {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) :
    steadyStateNatMeasure lam mu R c_w P_I P_J = (steadyStatePMF hp hs).toMeasure := by
  ext S hS
  rw [steadyStateNatMeasure_def, MeasureTheory.withDensity_apply _ hS,
    ← MeasureTheory.lintegral_indicator hS, MeasureTheory.lintegral_count,
    (steadyStatePMF hp hs).toMeasure_apply hS]
  refine tsum_congr fun k ↦ ?_
  by_cases hk : k ∈ S <;> simp [hk, steadyStatePMF_apply]

theorem steadyStateMeasure_eq_map_natMeasure (lam mu R c_w P_I P_J : ℝ) :
    steadyStateMeasure lam mu R c_w P_I P_J =
      (steadyStateNatMeasure lam mu R c_w P_I P_J).map (Nat.cast : ℕ → ℝ) := by
  rw [steadyStateMeasure_def, steadyStateNatMeasure_def]

lemma isProbabilityMeasure_steadyStateNatMeasure {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) :
    MeasureTheory.IsProbabilityMeasure (steadyStateNatMeasure lam mu R c_w P_I P_J) := by
  rw [steadyStateNatMeasure_eq_pmf_toMeasure hp hs]
  infer_instance

lemma isProbabilityMeasure_steadyStateMeasure {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) :
    MeasureTheory.IsProbabilityMeasure (steadyStateMeasure lam mu R c_w P_I P_J) := by
  let _ := isProbabilityMeasure_steadyStateNatMeasure hp hs
  rw [steadyStateMeasure_eq_map_natMeasure]
  exact (MeasureTheory.Measure.isProbabilityMeasure_map_iff
    (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).aemeasurable).2 inferInstance

private lemma steadyStateNatMeasure_apply_set {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) (S : Set ℕ) :
    steadyStateNatMeasure lam mu R c_w P_I P_J S =
      ENNReal.ofReal (∑' k : ℕ, S.indicator (steadyStateProb lam mu R c_w P_I P_J) k) := by
  rw [steadyStateNatMeasure_def,
    MeasureTheory.withDensity_apply _ MeasurableSet.of_discrete,
    ← MeasureTheory.lintegral_indicator MeasurableSet.of_discrete,
    MeasureTheory.lintegral_count]
  have hs_ind : Summable (S.indicator (steadyStateProb lam mu R c_w P_I P_J)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
      (hasSum_steadyStateProb hp hs).summable
    · exact Set.indicator_nonneg (fun i _ ↦ steadyStateProb_nonneg hp hs i) k
    · by_cases hk : k ∈ S
      · simp [hk]
      · simp [hk, steadyStateProb_nonneg hp hs k]
  have hnn_ind : ∀ k : ℕ, 0 ≤ S.indicator (steadyStateProb lam mu R c_w P_I P_J) k :=
    fun k ↦ Set.indicator_nonneg (fun i _ ↦ steadyStateProb_nonneg hp hs i) k
  rw [ENNReal.ofReal_tsum_of_nonneg hnn_ind hs_ind]
  refine tsum_congr fun k ↦ ?_
  by_cases hk : k ∈ S <;> simp [hk]

private lemma steadyStateNatMeasure_real_set {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) (S : Set ℕ) :
    (steadyStateNatMeasure lam mu R c_w P_I P_J).real S =
      ∑' k : ℕ, S.indicator (steadyStateProb lam mu R c_w P_I P_J) k := by
  rw [MeasureTheory.measureReal_def, steadyStateNatMeasure_apply_set hp hs S]
  exact ENNReal.toReal_ofReal
    (tsum_nonneg fun k ↦ Set.indicator_nonneg (fun i _ ↦ steadyStateProb_nonneg hp hs i) k)

private lemma steadyStateNatMeasure_real_singleton {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) (k : ℕ) :
    (steadyStateNatMeasure lam mu R c_w P_I P_J).real {k} =
      steadyStateProb lam mu R c_w P_I P_J k := by
  rw [steadyStateNatMeasure_real_set hp hs {k}, tsum_eq_single k]
  · simp
  · intro j hj
    simp [hj]

/-- Tail probability `P(Q ≥ x)` equals the canonical measure of `[x, ∞)` on `ℕ` and on `ℝ`. -/
theorem probQueueGe_eq_measureReal {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) (x : ℕ) :
    probQueueGe lam mu R c_w P_I P_J x =
        (steadyStateNatMeasure lam mu R c_w P_I P_J).real (Set.Ici x) ∧
      probQueueGe lam mu R c_w P_I P_J x =
        (steadyStateMeasure lam mu R c_w P_I P_J).real (Set.Ici (x : ℝ)) := by
  have hnat : probQueueGe lam mu R c_w P_I P_J x =
      (steadyStateNatMeasure lam mu R c_w P_I P_J).real (Set.Ici x) := by
    rw [probQueueGe_def, steadyStateNatMeasure_real_set hp hs (Set.Ici x)]
    refine tsum_congr fun i ↦ ?_
    by_cases hi : x ≤ i
    · simp [Set.mem_Ici, hi]
    · simp [Set.mem_Ici, hi]
  refine ⟨hnat, ?_⟩
  rw [hnat, steadyStateMeasure_eq_map_natMeasure]
  simp_rw [MeasureTheory.measureReal_def]
  rw [MeasureTheory.Measure.map_apply Measurable.of_discrete measurableSet_Ici]
  congr 2
  ext k
  simp [Set.mem_Ici]

/-- Lower-tail probability `P(Q < x)` equals the canonical measure of `[0, x)` on `ℕ` and
`(-∞, x)` on `ℝ`. -/
theorem probQueueLt_eq_measureReal {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) (x : ℕ) :
    probQueueLt lam mu R c_w P_I P_J x =
        (steadyStateNatMeasure lam mu R c_w P_I P_J).real (Set.Iio x) ∧
      probQueueLt lam mu R c_w P_I P_J x =
        (steadyStateMeasure lam mu R c_w P_I P_J).real (Set.Iio (x : ℝ)) := by
  have hnat : probQueueLt lam mu R c_w P_I P_J x =
      (steadyStateNatMeasure lam mu R c_w P_I P_J).real (Set.Iio x) := by
    rw [probQueueLt_def, steadyStateNatMeasure_real_set hp hs (Set.Iio x),
      tsum_eq_sum (s := Finset.range x)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      simp [hi]
    · intro i hi
      rw [Finset.mem_range] at hi
      simp [hi]
  refine ⟨hnat, ?_⟩
  rw [hnat, steadyStateMeasure_eq_map_natMeasure]
  simp_rw [MeasureTheory.measureReal_def]
  rw [MeasureTheory.Measure.map_apply Measurable.of_discrete measurableSet_Iio]
  congr 2
  ext k
  simp [Set.mem_Iio]

private lemma steadyStateProb_ratio_step {lam mu R c_w P_I P_J P_I' P_J' : ℝ}
    (hp : IsValidBaseParams lam mu R c_w)
    (hs : IsValidStrategy P_I P_J) (hs' : IsValidStrategy P_I' P_J')
    (hL : belowTrafficIntensity lam mu P_I P_J ≤ belowTrafficIntensity lam mu P_I' P_J')
    (hU : aboveTrafficIntensity lam mu P_J ≤ aboveTrafficIntensity lam mu P_J')
    (k : ℕ) :
    steadyStateProb lam mu R c_w P_I P_J (k + 1) *
      steadyStateProb lam mu R c_w P_I' P_J' k ≤
    steadyStateProb lam mu R c_w P_I P_J k *
      steadyStateProb lam mu R c_w P_I' P_J' (k + 1) := by
  have hpi := steadyStateProb_nonneg hp hs k
  have hpi' := steadyStateProb_nonneg hp hs' k
  have hmu := hp.mu_pos
  have hp_raw := isValidBaseParams_iff.mp hp
  have hrho : 0 < lam / mu := div_pos hp_raw.1 hmu
  by_cases hk : k < naorThreshold mu R c_w
  · have hdb := detailed_balance_below hp (P_I := P_I) (P_J := P_J) hk
    have hdb' := detailed_balance_below hp (P_I := P_I') (P_J := P_J') hk
    have hrate : lam * (P_I + P_J) ≤ lam * (P_I' + P_J') := by
      simp only [belowTrafficIntensity_apply] at hL
      have hdiv : P_I + P_J ≤ P_I' + P_J' := le_of_mul_le_mul_right hL hrho
      exact mul_le_mul_of_nonneg_left hdiv hp_raw.1.le
    have hmul :
        mu * (steadyStateProb lam mu R c_w P_I P_J (k + 1) *
          steadyStateProb lam mu R c_w P_I' P_J' k) ≤
        mu * (steadyStateProb lam mu R c_w P_I P_J k *
          steadyStateProb lam mu R c_w P_I' P_J' (k + 1)) := by
      calc
        mu * (steadyStateProb lam mu R c_w P_I P_J (k + 1) *
            steadyStateProb lam mu R c_w P_I' P_J' k) =
          (mu * steadyStateProb lam mu R c_w P_I P_J (k + 1)) *
            steadyStateProb lam mu R c_w P_I' P_J' k := by ring
        _ = lam * (P_I + P_J) * steadyStateProb lam mu R c_w P_I P_J k *
            steadyStateProb lam mu R c_w P_I' P_J' k := by rw [← hdb]
        _ ≤ lam * (P_I' + P_J') * steadyStateProb lam mu R c_w P_I P_J k *
            steadyStateProb lam mu R c_w P_I' P_J' k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrate hpi) hpi'
        _ = steadyStateProb lam mu R c_w P_I P_J k *
            (mu * steadyStateProb lam mu R c_w P_I' P_J' (k + 1)) := by
          rw [← hdb']; ring
        _ = mu * (steadyStateProb lam mu R c_w P_I P_J k *
            steadyStateProb lam mu R c_w P_I' P_J' (k + 1)) := by ring
    exact le_of_mul_le_mul_left hmul hmu
  · have hge : naorThreshold mu R c_w ≤ k := not_lt.mp hk
    have hdb := detailed_balance_above hp (P_I := P_I) (P_J := P_J) hge
    have hdb' := detailed_balance_above hp (P_I := P_I') (P_J := P_J') hge
    have hrate : lam * P_J ≤ lam * P_J' := by
      simp only [aboveTrafficIntensity_apply] at hU
      have hdiv : P_J ≤ P_J' := le_of_mul_le_mul_right hU hrho
      exact mul_le_mul_of_nonneg_left hdiv hp_raw.1.le
    have hmul :
        mu * (steadyStateProb lam mu R c_w P_I P_J (k + 1) *
          steadyStateProb lam mu R c_w P_I' P_J' k) ≤
        mu * (steadyStateProb lam mu R c_w P_I P_J k *
          steadyStateProb lam mu R c_w P_I' P_J' (k + 1)) := by
      calc
        mu * (steadyStateProb lam mu R c_w P_I P_J (k + 1) *
            steadyStateProb lam mu R c_w P_I' P_J' k) =
          (mu * steadyStateProb lam mu R c_w P_I P_J (k + 1)) *
            steadyStateProb lam mu R c_w P_I' P_J' k := by ring
        _ = lam * P_J * steadyStateProb lam mu R c_w P_I P_J k *
            steadyStateProb lam mu R c_w P_I' P_J' k := by rw [← hdb]
        _ ≤ lam * P_J' * steadyStateProb lam mu R c_w P_I P_J k *
            steadyStateProb lam mu R c_w P_I' P_J' k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrate hpi) hpi'
        _ = steadyStateProb lam mu R c_w P_I P_J k *
            (mu * steadyStateProb lam mu R c_w P_I' P_J' (k + 1)) := by
          rw [← hdb']; ring
        _ = mu * (steadyStateProb lam mu R c_w P_I P_J k *
            steadyStateProb lam mu R c_w P_I' P_J' (k + 1)) := by ring
    exact le_of_mul_le_mul_left hmul hmu

private lemma steadyStateProb_zero_imp_succ_zero {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) {k : ℕ}
    (hk0 : steadyStateProb lam mu R c_w P_I P_J k = 0) :
    steadyStateProb lam mu R c_w P_I P_J (k + 1) = 0 := by
  have hmu : mu ≠ 0 := hp.mu_pos.ne'
  by_cases hk : k < naorThreshold mu R c_w
  · have hdb := detailed_balance_below hp (P_I := P_I) (P_J := P_J) hk
    rw [hk0, mul_zero] at hdb
    exact (mul_eq_zero.mp hdb.symm).resolve_left hmu
  · have hdb := detailed_balance_above hp (P_I := P_I) (P_J := P_J) (not_lt.mp hk)
    rw [hk0, mul_zero] at hdb
    exact (mul_eq_zero.mp hdb.symm).resolve_left hmu

/-- Likelihood-ratio dominance (`ProbabilityTheory.IsLikelihoodRatioDominated`) of steady-state
queue-length PMFs when both `ρ_L` and `ρ_U` increase (Section 3, eq. `\eqref{eqn:proof_seq}`). -/
theorem steadyState_isLikelihoodRatioDominated {lam mu R c_w P_I P_J P_I' P_J' : ℝ}
    (hp : IsValidBaseParams lam mu R c_w)
    (hs : IsValidStrategy P_I P_J) (hs' : IsValidStrategy P_I' P_J')
    (hL : belowTrafficIntensity lam mu P_I P_J ≤ belowTrafficIntensity lam mu P_I' P_J')
    (hU : aboveTrafficIntensity lam mu P_J ≤ aboveTrafficIntensity lam mu P_J') :
    ProbabilityTheory.IsLikelihoodRatioDominated
      (steadyStateProb lam mu R c_w P_I P_J)
      (steadyStateProb lam mu R c_w P_I' P_J') := by
  rw [ProbabilityTheory.isLikelihoodRatioDominated_iff]
  refine ⟨steadyStateProb_nonneg hp hs, steadyStateProb_nonneg hp hs', fun i j hij ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    exact le_rfl
  | succ d ih =>
    rw [← Nat.add_assoc]
    set m := i + d
    have hstep := steadyStateProb_ratio_step hp hs hs' hL hU m
    have hpi_i := steadyStateProb_nonneg hp hs i
    have hpi_m1 := steadyStateProb_nonneg hp hs (m + 1)
    have hih := ih (by omega)
    by_cases hpm : steadyStateProb lam mu R c_w P_I P_J m = 0
    · rw [steadyStateProb_zero_imp_succ_zero hp hpm, zero_mul]
      exact mul_nonneg hpi_i (steadyStateProb_nonneg hp hs' (m + 1))
    · have hpm_pos : 0 < steadyStateProb lam mu R c_w P_I P_J m :=
        lt_of_le_of_ne (steadyStateProb_nonneg hp hs m) (Ne.symm hpm)
      have hmul :
          steadyStateProb lam mu R c_w P_I P_J m *
            (steadyStateProb lam mu R c_w P_I P_J (m + 1) *
              steadyStateProb lam mu R c_w P_I' P_J' i) ≤
          steadyStateProb lam mu R c_w P_I P_J m *
            (steadyStateProb lam mu R c_w P_I P_J i *
              steadyStateProb lam mu R c_w P_I' P_J' (m + 1)) := by
        calc
          steadyStateProb lam mu R c_w P_I P_J m *
              (steadyStateProb lam mu R c_w P_I P_J (m + 1) *
                steadyStateProb lam mu R c_w P_I' P_J' i) =
            steadyStateProb lam mu R c_w P_I P_J (m + 1) *
              (steadyStateProb lam mu R c_w P_I P_J m *
                steadyStateProb lam mu R c_w P_I' P_J' i) := by ring
          _ ≤ steadyStateProb lam mu R c_w P_I P_J (m + 1) *
              (steadyStateProb lam mu R c_w P_I P_J i *
                steadyStateProb lam mu R c_w P_I' P_J' m) :=
            mul_le_mul_of_nonneg_left hih hpi_m1
          _ = steadyStateProb lam mu R c_w P_I P_J i *
              (steadyStateProb lam mu R c_w P_I P_J (m + 1) *
                steadyStateProb lam mu R c_w P_I' P_J' m) := by ring
          _ ≤ steadyStateProb lam mu R c_w P_I P_J i *
              (steadyStateProb lam mu R c_w P_I P_J m *
                steadyStateProb lam mu R c_w P_I' P_J' (m + 1)) :=
            mul_le_mul_of_nonneg_left hstep hpi_i
          _ = steadyStateProb lam mu R c_w P_I P_J m *
              (steadyStateProb lam mu R c_w P_I P_J i *
                steadyStateProb lam mu R c_w P_I' P_J' (m + 1)) := by ring
      exact le_of_mul_le_mul_left hmul hpm_pos

/-- Usual stochastic dominance (`ProbabilityTheory.IsStochasticallyDominated`, Shaked &
Shanthikumar Theorem 1.C.1) of steady-state queue-length distributions. -/
theorem steadyState_isStochasticallyDominated {lam mu R c_w P_I P_J P_I' P_J' : ℝ}
    (hp : IsValidBaseParams lam mu R c_w)
    (hs : IsValidStrategy P_I P_J) (hs' : IsValidStrategy P_I' P_J')
    (hL : belowTrafficIntensity lam mu P_I P_J ≤ belowTrafficIntensity lam mu P_I' P_J')
    (hU : aboveTrafficIntensity lam mu P_J ≤ aboveTrafficIntensity lam mu P_J') :
    ProbabilityTheory.IsStochasticallyDominated
      (steadyStateMeasure lam mu R c_w P_I P_J)
      (steadyStateMeasure lam mu R c_w P_I' P_J') :=
  ProbabilityTheory.isStochasticallyDominated_map_cast_of_pmf_lr
    (hasSum_steadyStateProb hp hs)
    (hasSum_steadyStateProb hp hs')
    (steadyState_isLikelihoodRatioDominated hp hs hs' hL hU)

private lemma summable_probQueueGe_tail {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) (x : ℕ) :
    Summable (fun i : ℕ ↦ if x ≤ i then steadyStateProb lam mu R c_w P_I P_J i else 0) := by
  refine Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_)
    (hasSum_steadyStateProb hp hs).summable
  · split_ifs
    · exact steadyStateProb_nonneg hp hs i
    · exact le_rfl
  · split_ifs
    · exact le_rfl
    · exact steadyStateProb_nonneg hp hs i

lemma probQueueLt_add_probQueueGe_all {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) (x : ℕ) :
    probQueueLt lam mu R c_w P_I P_J x + probQueueGe lam mu R c_w P_I P_J x = 1 := by
  have hsum := hasSum_steadyStateProb hp hs
  have hs_summable := summable_probQueueGe_tail hp hs x
  rw [probQueueLt_def, probQueueGe_def, ← hs_summable.sum_add_tsum_nat_add x]
  have hzero : ∑ i ∈ Finset.range x,
      (if x ≤ i then steadyStateProb lam mu R c_w P_I P_J i else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    simp only [not_le.mpr hi, ↓reduceIte]
  have hcongr :
      (fun k : ℕ ↦
        if x ≤ k + x then steadyStateProb lam mu R c_w P_I P_J (k + x) else 0) =
      (fun k : ℕ ↦ steadyStateProb lam mu R c_w P_I P_J (k + x)) := by
    ext k
    simp only [Nat.le_add_left, ↓reduceIte]
  rw [hzero, zero_add, hcongr, ← hsum.tsum_eq, ← hsum.summable.sum_add_tsum_nat_add x]

private lemma hasSum_probQueueGe {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) (x : ℕ) :
    HasSum (fun k : ℕ ↦ steadyStateProb lam mu R c_w P_I P_J (x + k))
      (probQueueGe lam mu R c_w P_I P_J x) := by
  have hsum := hasSum_steadyStateProb hp hs
  have h1 : (1 : ℝ) = probQueueGe lam mu R c_w P_I P_J x +
      ∑ i ∈ Finset.range x, steadyStateProb lam mu R c_w P_I P_J i := by
    rw [← probQueueLt_def]
    linarith [probQueueLt_add_probQueueGe_all hp hs x]
  rw [h1, ← hasSum_nat_add_iff x] at hsum
  convert hsum using 1
  ext k
  rw [Nat.add_comm]

/-- Non-strict monotonicity of `P(Q ≥ x)` for all `x : ℕ` when `(ρ_L, ρ_U)` increases
(Lemma 1 `(i)`, `lem:monoPandE`). -/
lemma lemma1_probQueueGe_mono {lam mu R c_w P_I P_J P_I' P_J' : ℝ}
    (hp : IsValidBaseParams lam mu R c_w)
    (hs : IsValidStrategy P_I P_J) (hs' : IsValidStrategy P_I' P_J')
    (hL : belowTrafficIntensity lam mu P_I P_J ≤ belowTrafficIntensity lam mu P_I' P_J')
    (hU : aboveTrafficIntensity lam mu P_J ≤ aboveTrafficIntensity lam mu P_J')
    (x : ℕ) :
    probQueueGe lam mu R c_w P_I P_J x ≤ probQueueGe lam mu R c_w P_I' P_J' x := by
  have hlr := steadyState_isLikelihoodRatioDominated hp hs hs' hL hU
  have hA := probQueueLt_add_probQueueGe_all hp hs x
  have hA' := probQueueLt_add_probQueueGe_all hp hs' x
  have hGe := hasSum_probQueueGe hp hs x
  have hGe' := hasSum_probQueueGe hp hs' x
  have hcross :
      probQueueGe lam mu R c_w P_I P_J x * probQueueLt lam mu R c_w P_I' P_J' x ≤
      probQueueLt lam mu R c_w P_I P_J x * probQueueGe lam mu R c_w P_I' P_J' x := by
    rw [probQueueLt_def, probQueueLt_def, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have h1 := hGe.mul_right (steadyStateProb lam mu R c_w P_I' P_J' i)
    have h2 := hGe'.mul_left (steadyStateProb lam mu R c_w P_I P_J i)
    refine hasSum_le (fun k ↦ ?_) h1 h2
    exact hlr.mul_le_mul (by omega : i ≤ x + k)
  have hLt_sub : probQueueLt lam mu R c_w P_I P_J x =
      1 - probQueueGe lam mu R c_w P_I P_J x := by linarith
  have hLt'_sub : probQueueLt lam mu R c_w P_I' P_J' x =
      1 - probQueueGe lam mu R c_w P_I' P_J' x := by linarith
  rw [hLt_sub, hLt'_sub] at hcross
  have hdiff : probQueueGe lam mu R c_w P_I P_J x * (1 - probQueueGe lam mu R c_w P_I' P_J' x) =
      probQueueGe lam mu R c_w P_I P_J x -
        probQueueGe lam mu R c_w P_I P_J x * probQueueGe lam mu R c_w P_I' P_J' x := by ring
  have hdiff' : (1 - probQueueGe lam mu R c_w P_I P_J x) * probQueueGe lam mu R c_w P_I' P_J' x =
      probQueueGe lam mu R c_w P_I' P_J' x -
        probQueueGe lam mu R c_w P_I P_J x * probQueueGe lam mu R c_w P_I' P_J' x := by ring
  rw [hdiff, hdiff'] at hcross
  linarith

lemma steadyStateProb_zero_eq_prob0 {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) :
    steadyStateProb lam mu R c_w P_I P_J 0 = steadyStateProb0 lam mu R c_w P_I P_J := by
  rw [steadyStateProb_def]
  dsimp only
  have hp_raw := isValidBaseParams_iff.mp hp
  have hn1 := one_le_naorThreshold hp_raw.2.2.1 hp_raw.2.2.2
  simp only [Nat.zero_lt_of_ne_zero (by omega : naorThreshold mu R c_w ≠ 0),
    ↓reduceIte, pow_zero, one_mul]

/-- Strict monotonicity of `P(Q ≥ x)` for `1 ≤ x ≤ n_e` (and for `1 ≤ x` when `0 < ρ'_U`)
when `(ρ_L, ρ_U)` strictly increases in at least one coordinate (Lemma 1 `(i)`, `lem:monoPandE`). -/
theorem lemma1_probQueueGe_strictMono {lam mu R c_w P_I P_J P_I' P_J' : ℝ}
    (hp : IsValidBaseParams lam mu R c_w)
    (hs : IsValidStrategy P_I P_J) (hs' : IsValidStrategy P_I' P_J')
    (hL : belowTrafficIntensity lam mu P_I P_J ≤ belowTrafficIntensity lam mu P_I' P_J')
    (hU : aboveTrafficIntensity lam mu P_J ≤ aboveTrafficIntensity lam mu P_J')
    (hstrict : belowTrafficIntensity lam mu P_I P_J < belowTrafficIntensity lam mu P_I' P_J' ∨
      aboveTrafficIntensity lam mu P_J < aboveTrafficIntensity lam mu P_J')
    {x : ℕ} (hx1 : 1 ≤ x)
    (hx_dom : x ≤ naorThreshold mu R c_w ∨ 0 < aboveTrafficIntensity lam mu P_J') :
    probQueueGe lam mu R c_w P_I P_J x < probQueueGe lam mu R c_w P_I' P_J' x := by
  have hlr := steadyState_isLikelihoodRatioDominated hp hs hs' hL hU
  have hA := probQueueLt_add_probQueueGe_all hp hs x
  have hA' := probQueueLt_add_probQueueGe_all hp hs' x
  have hGe := hasSum_probQueueGe hp hs x
  have hGe' := hasSum_probQueueGe hp hs' x
  have hp0_eq := steadyStateProb_zero_eq_prob0 (P_I := P_I) (P_J := P_J) hp
  have hp0'_eq := steadyStateProb_zero_eq_prob0 (P_I := P_I') (P_J := P_J') hp
  have hp00'_pos : 0 < steadyStateProb0 lam mu R c_w P_I P_J *
      steadyStateProb0 lam mu R c_w P_I' P_J' :=
    mul_pos (steadyStateProb0_pos hp hs) (steadyStateProb0_pos hp hs')
  have h0_mem : 0 ∈ Finset.range x := Finset.mem_range.mpr (by omega)
  have hex_y : ∃ y : ℕ, x ≤ y ∧
      steadyStateProb lam mu R c_w P_I P_J y * steadyStateProb lam mu R c_w P_I' P_J' 0 <
      steadyStateProb lam mu R c_w P_I P_J 0 * steadyStateProb lam mu R c_w P_I' P_J' y := by
    have hp_raw := isValidBaseParams_iff.mp hp
    have hmu_pos := hp.mu_pos
    have hrho_nonneg : 0 ≤ lam / mu := div_nonneg hp_raw.1.le hmu_pos.le
    have hs_raw := isValidStrategy_iff.mp hs
    have hs'_raw := isValidStrategy_iff.mp hs'
    have hn1 := one_le_naorThreshold hp_raw.2.2.1 hp_raw.2.2.2
    have hrL0 : 0 ≤ belowTrafficIntensity lam mu P_I P_J := by
      simp only [belowTrafficIntensity_apply]
      exact mul_nonneg (by linarith) hrho_nonneg
    have hrU0 : 0 ≤ aboveTrafficIntensity lam mu P_J := by
      simp only [aboveTrafficIntensity_apply]
      exact mul_nonneg hs_raw.2.1 hrho_nonneg
    rcases hstrict with hL_lt | hU_lt
    · rcases hx_dom with hxn | hrU'_pos
      · refine ⟨x, le_rfl, ?_⟩
        rw [hp0_eq, hp0'_eq, steadyStateProb_def, steadyStateProb_def]
        dsimp only
        by_cases hlt : x < naorThreshold mu R c_w
        · simp only [hlt, ↓reduceIte]
          have hpow := pow_lt_pow_left₀ hL_lt hrL0 (by omega : x ≠ 0)
          calc
            belowTrafficIntensity lam mu P_I P_J ^ x * steadyStateProb0 lam mu R c_w P_I P_J *
                steadyStateProb0 lam mu R c_w P_I' P_J' =
              belowTrafficIntensity lam mu P_I P_J ^ x *
                (steadyStateProb0 lam mu R c_w P_I P_J *
                  steadyStateProb0 lam mu R c_w P_I' P_J') := by ring
            _ < belowTrafficIntensity lam mu P_I' P_J' ^ x *
                (steadyStateProb0 lam mu R c_w P_I P_J *
                  steadyStateProb0 lam mu R c_w P_I' P_J') :=
              mul_lt_mul_of_pos_right hpow hp00'_pos
            _ = steadyStateProb0 lam mu R c_w P_I P_J *
                (belowTrafficIntensity lam mu P_I' P_J' ^ x *
                  steadyStateProb0 lam mu R c_w P_I' P_J') := by ring
        · have heq : x = naorThreshold mu R c_w := by omega
          subst heq
          simp only [lt_irrefl, Nat.sub_self, pow_zero, mul_one, ↓reduceIte]
          have hpow := pow_lt_pow_left₀ hL_lt hrL0 (by omega : naorThreshold mu R c_w ≠ 0)
          calc
            belowTrafficIntensity lam mu P_I P_J ^ naorThreshold mu R c_w *
                steadyStateProb0 lam mu R c_w P_I P_J *
                steadyStateProb0 lam mu R c_w P_I' P_J' =
              belowTrafficIntensity lam mu P_I P_J ^ naorThreshold mu R c_w *
                (steadyStateProb0 lam mu R c_w P_I P_J *
                  steadyStateProb0 lam mu R c_w P_I' P_J') := by ring
            _ < belowTrafficIntensity lam mu P_I' P_J' ^ naorThreshold mu R c_w *
                (steadyStateProb0 lam mu R c_w P_I P_J *
                  steadyStateProb0 lam mu R c_w P_I' P_J') :=
              mul_lt_mul_of_pos_right hpow hp00'_pos
            _ = steadyStateProb0 lam mu R c_w P_I P_J *
                (belowTrafficIntensity lam mu P_I' P_J' ^ naorThreshold mu R c_w *
                  steadyStateProb0 lam mu R c_w P_I' P_J') := by ring
      · refine ⟨max x (naorThreshold mu R c_w), le_max_left _ _, ?_⟩
        set y := max x (naorThreshold mu R c_w)
        have hyn : ¬ y < naorThreshold mu R c_w := not_lt.mpr (le_max_right _ _)
        rw [hp0_eq, hp0'_eq, steadyStateProb_def, steadyStateProb_def]
        dsimp only
        simp only [hyn, ↓reduceIte]
        have hpowL := pow_lt_pow_left₀ hL_lt hrL0 (by omega : naorThreshold mu R c_w ≠ 0)
        have hpowU : aboveTrafficIntensity lam mu P_J ^ (y - naorThreshold mu R c_w) ≤
            aboveTrafficIntensity lam mu P_J' ^ (y - naorThreshold mu R c_w) :=
          pow_le_pow_left₀ hrU0 hU _
        have hpowU_pos : 0 < aboveTrafficIntensity lam mu P_J' ^ (y - naorThreshold mu R c_w) :=
          pow_pos hrU'_pos _
        have hprod : belowTrafficIntensity lam mu P_I P_J ^ naorThreshold mu R c_w *
            aboveTrafficIntensity lam mu P_J ^ (y - naorThreshold mu R c_w) <
            belowTrafficIntensity lam mu P_I' P_J' ^ naorThreshold mu R c_w *
            aboveTrafficIntensity lam mu P_J' ^ (y - naorThreshold mu R c_w) := by
          calc
            belowTrafficIntensity lam mu P_I P_J ^ naorThreshold mu R c_w *
                aboveTrafficIntensity lam mu P_J ^ (y - naorThreshold mu R c_w) ≤
              belowTrafficIntensity lam mu P_I P_J ^ naorThreshold mu R c_w *
                aboveTrafficIntensity lam mu P_J' ^ (y - naorThreshold mu R c_w) :=
              mul_le_mul_of_nonneg_left hpowU (pow_nonneg hrL0 _)
            _ < belowTrafficIntensity lam mu P_I' P_J' ^ naorThreshold mu R c_w *
                aboveTrafficIntensity lam mu P_J' ^ (y - naorThreshold mu R c_w) :=
              mul_lt_mul_of_pos_right hpowL hpowU_pos
        calc
          belowTrafficIntensity lam mu P_I P_J ^ naorThreshold mu R c_w *
              aboveTrafficIntensity lam mu P_J ^ (y - naorThreshold mu R c_w) *
              steadyStateProb0 lam mu R c_w P_I P_J *
              steadyStateProb0 lam mu R c_w P_I' P_J' =
            (belowTrafficIntensity lam mu P_I P_J ^ naorThreshold mu R c_w *
              aboveTrafficIntensity lam mu P_J ^ (y - naorThreshold mu R c_w)) *
              (steadyStateProb0 lam mu R c_w P_I P_J *
                steadyStateProb0 lam mu R c_w P_I' P_J') := by ring
          _ < (belowTrafficIntensity lam mu P_I' P_J' ^ naorThreshold mu R c_w *
              aboveTrafficIntensity lam mu P_J' ^ (y - naorThreshold mu R c_w)) *
              (steadyStateProb0 lam mu R c_w P_I P_J *
                steadyStateProb0 lam mu R c_w P_I' P_J') :=
            mul_lt_mul_of_pos_right hprod hp00'_pos
          _ = steadyStateProb0 lam mu R c_w P_I P_J *
              (belowTrafficIntensity lam mu P_I' P_J' ^ naorThreshold mu R c_w *
                aboveTrafficIntensity lam mu P_J' ^ (y - naorThreshold mu R c_w) *
                steadyStateProb0 lam mu R c_w P_I' P_J') := by ring
    · have hrU'_pos : 0 < aboveTrafficIntensity lam mu P_J' := lt_of_le_of_lt hrU0 hU_lt
      have hrL'_pos : 0 < belowTrafficIntensity lam mu P_I' P_J' := by
        simp only [belowTrafficIntensity_apply, aboveTrafficIntensity_apply] at hrU'_pos ⊢
        have : 0 < P_J' := pos_of_mul_pos_left hrU'_pos hrho_nonneg
        exact mul_pos (by linarith [hs'_raw.1]) (div_pos hp_raw.1 hmu_pos)
      refine ⟨max x (naorThreshold mu R c_w + 1), le_max_left _ _, ?_⟩
      set y := max x (naorThreshold mu R c_w + 1)
      have hyn : ¬ y < naorThreshold mu R c_w := not_lt.mpr (by omega)
      rw [hp0_eq, hp0'_eq, steadyStateProb_def, steadyStateProb_def]
      dsimp only
      simp only [hyn, ↓reduceIte]
      have hpowL : belowTrafficIntensity lam mu P_I P_J ^ naorThreshold mu R c_w ≤
          belowTrafficIntensity lam mu P_I' P_J' ^ naorThreshold mu R c_w :=
        pow_le_pow_left₀ hrL0 hL _
      have hpowL_pos : 0 < belowTrafficIntensity lam mu P_I' P_J' ^ naorThreshold mu R c_w :=
        pow_pos hrL'_pos _
      have hpowU := pow_lt_pow_left₀ hU_lt hrU0 (by omega : y - naorThreshold mu R c_w ≠ 0)
      have hprod : belowTrafficIntensity lam mu P_I P_J ^ naorThreshold mu R c_w *
          aboveTrafficIntensity lam mu P_J ^ (y - naorThreshold mu R c_w) <
          belowTrafficIntensity lam mu P_I' P_J' ^ naorThreshold mu R c_w *
          aboveTrafficIntensity lam mu P_J' ^ (y - naorThreshold mu R c_w) := by
        by_cases hL0 : belowTrafficIntensity lam mu P_I P_J ^ naorThreshold mu R c_w = 0
        · rw [hL0, zero_mul]
          exact mul_pos hpowL_pos (pow_pos hrU'_pos _)
        · calc
            belowTrafficIntensity lam mu P_I P_J ^ naorThreshold mu R c_w *
                aboveTrafficIntensity lam mu P_J ^ (y - naorThreshold mu R c_w) <
              belowTrafficIntensity lam mu P_I P_J ^ naorThreshold mu R c_w *
                aboveTrafficIntensity lam mu P_J' ^ (y - naorThreshold mu R c_w) :=
              mul_lt_mul_of_pos_left hpowU (lt_of_le_of_ne (pow_nonneg hrL0 _) (Ne.symm hL0))
            _ ≤ belowTrafficIntensity lam mu P_I' P_J' ^ naorThreshold mu R c_w *
                aboveTrafficIntensity lam mu P_J' ^ (y - naorThreshold mu R c_w) :=
              mul_le_mul_of_nonneg_right hpowL (pow_nonneg hrU'_pos.le _)
      calc
        belowTrafficIntensity lam mu P_I P_J ^ naorThreshold mu R c_w *
            aboveTrafficIntensity lam mu P_J ^ (y - naorThreshold mu R c_w) *
            steadyStateProb0 lam mu R c_w P_I P_J *
            steadyStateProb0 lam mu R c_w P_I' P_J' =
          (belowTrafficIntensity lam mu P_I P_J ^ naorThreshold mu R c_w *
            aboveTrafficIntensity lam mu P_J ^ (y - naorThreshold mu R c_w)) *
            (steadyStateProb0 lam mu R c_w P_I P_J *
              steadyStateProb0 lam mu R c_w P_I' P_J') := by ring
        _ < (belowTrafficIntensity lam mu P_I' P_J' ^ naorThreshold mu R c_w *
            aboveTrafficIntensity lam mu P_J' ^ (y - naorThreshold mu R c_w)) *
            (steadyStateProb0 lam mu R c_w P_I P_J *
              steadyStateProb0 lam mu R c_w P_I' P_J') :=
          mul_lt_mul_of_pos_right hprod hp00'_pos
        _ = steadyStateProb0 lam mu R c_w P_I P_J *
            (belowTrafficIntensity lam mu P_I' P_J' ^ naorThreshold mu R c_w *
              aboveTrafficIntensity lam mu P_J' ^ (y - naorThreshold mu R c_w) *
              steadyStateProb0 lam mu R c_w P_I' P_J') := by ring
  obtain ⟨y, hxy, hy_lt⟩ := hex_y
  have h0_lt :
      probQueueGe lam mu R c_w P_I P_J x * steadyStateProb lam mu R c_w P_I' P_J' 0 <
      steadyStateProb lam mu R c_w P_I P_J 0 * probQueueGe lam mu R c_w P_I' P_J' x := by
    have h1 := hGe.mul_right (steadyStateProb lam mu R c_w P_I' P_J' 0)
    have h2 := hGe'.mul_left (steadyStateProb lam mu R c_w P_I P_J 0)
    refine hasSum_lt (i := y - x) (fun k ↦ hlr.mul_le_mul (by omega : 0 ≤ x + k)) ?_ h1 h2
    have heq_y : x + (y - x) = y := Nat.add_sub_of_le hxy
    rw [heq_y]
    exact hy_lt
  have hcross :
      probQueueGe lam mu R c_w P_I P_J x * probQueueLt lam mu R c_w P_I' P_J' x <
      probQueueLt lam mu R c_w P_I P_J x * probQueueGe lam mu R c_w P_I' P_J' x := by
    rw [probQueueLt_def, probQueueLt_def, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_lt_sum (fun i hi ↦ ?_) ⟨0, h0_mem, h0_lt⟩
    rw [Finset.mem_range] at hi
    have h1 := hGe.mul_right (steadyStateProb lam mu R c_w P_I' P_J' i)
    have h2 := hGe'.mul_left (steadyStateProb lam mu R c_w P_I P_J i)
    exact hasSum_le (fun k ↦ hlr.mul_le_mul (by omega : i ≤ x + k)) h1 h2
  have hLt_sub : probQueueLt lam mu R c_w P_I P_J x =
      1 - probQueueGe lam mu R c_w P_I P_J x := by linarith
  have hLt'_sub : probQueueLt lam mu R c_w P_I' P_J' x =
      1 - probQueueGe lam mu R c_w P_I' P_J' x := by linarith
  rw [hLt_sub, hLt'_sub] at hcross
  have hdiff : probQueueGe lam mu R c_w P_I P_J x * (1 - probQueueGe lam mu R c_w P_I' P_J' x) =
      probQueueGe lam mu R c_w P_I P_J x -
        probQueueGe lam mu R c_w P_I P_J x * probQueueGe lam mu R c_w P_I' P_J' x := by ring
  have hdiff' : (1 - probQueueGe lam mu R c_w P_I P_J x) * probQueueGe lam mu R c_w P_I' P_J' x =
      probQueueGe lam mu R c_w P_I' P_J' x -
        probQueueGe lam mu R c_w P_I P_J x * probQueueGe lam mu R c_w P_I' P_J' x := by ring
  rw [hdiff, hdiff'] at hcross
  linarith

private lemma summable_mul_steadyStateProb {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) :
    Summable (fun i : ℕ ↦ (i : ℝ) * steadyStateProb lam mu R c_w P_I P_J i) := by
  rw [← summable_nat_add_iff (naorThreshold mu R c_w)]
  have hp_raw := isValidBaseParams_iff.mp hp
  have hs_raw := isValidStrategy_iff.mp hs
  have hrU0 : 0 ≤ aboveTrafficIntensity lam mu P_J := by
    simp only [aboveTrafficIntensity_apply]
    exact mul_nonneg hs_raw.2.1 (div_nonneg hp_raw.1.le hp.mu_pos.le)
  have hrU1 : aboveTrafficIntensity lam mu P_J < 1 := by
    simp only [aboveTrafficIntensity_apply]
    calc
      P_J * (lam / mu) ≤ 1 * (lam / mu) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hp_raw.1.le hp.mu_pos.le)
      _ = lam / mu := one_mul _
      _ < 1 := (div_lt_one hp.mu_pos).2 hp_raw.2.1
  have hnorm_U : ‖aboveTrafficIntensity lam mu P_J‖ < 1 := by
    rw [Real.norm_of_nonneg hrU0]
    exact hrU1
  have h1 := ((hasSum_geometric_of_lt_one hrU0 hrU1).mul_left
    (naorThreshold mu R c_w : ℝ)).summable
  have h2 := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm_U).summable
  have h3 := (h1.add h2).mul_left
    (belowTrafficIntensity lam mu P_I P_J ^ naorThreshold mu R c_w *
      steadyStateProb0 lam mu R c_w P_I P_J)
  convert h3 using 1
  ext k
  rw [steadyStateProb_def]
  dsimp only
  have hnot : ¬ k + naorThreshold mu R c_w < naorThreshold mu R c_w := by omega
  simp only [hnot, ↓reduceIte, Nat.add_sub_cancel]
  push_cast
  ring

private lemma tail_sum_le_mul_steadyStateProb {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) (N i : ℕ) :
    (∑ m ∈ Finset.range N,
      if m + 1 ≤ i then steadyStateProb lam mu R c_w P_I P_J i else 0) ≤
    (i : ℝ) * steadyStateProb lam mu R c_w P_I P_J i := by
  have hcard : (Finset.filter (fun m ↦ m + 1 ≤ i) (Finset.range N)).card ≤ i := by
    calc
      (Finset.filter (fun m ↦ m + 1 ≤ i) (Finset.range N)).card ≤
        (Finset.range i).card := Finset.card_le_card fun m hm ↦ by
          rw [Finset.mem_filter] at hm
          exact Finset.mem_range.mpr (by omega)
      _ = i := Finset.card_range i
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (steadyStateProb_nonneg hp hs i)

private lemma summable_probQueueGe_succ {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) :
    Summable (fun m : ℕ ↦ probQueueGe lam mu R c_w P_I P_J (m + 1)) := by
  have hs_exp := summable_mul_steadyStateProb hp hs
  refine summable_of_sum_range_le
    (fun m ↦ (hasSum_probQueueGe hp hs (m + 1)).nonneg fun k ↦ steadyStateProb_nonneg hp hs _)
    (c := ∑' i : ℕ, (i : ℝ) * steadyStateProb lam mu R c_w P_I P_J i) fun N ↦ ?_
  have hsum_eq : ∑ m ∈ Finset.range N, probQueueGe lam mu R c_w P_I P_J (m + 1) =
      ∑' i : ℕ, (∑ m ∈ Finset.range N,
        if m + 1 ≤ i then steadyStateProb lam mu R c_w P_I P_J i else 0) := by
    simp only [probQueueGe_def]
    exact (Summable.tsum_finsetSum fun m _ ↦ summable_probQueueGe_tail hp hs (m + 1)).symm
  rw [hsum_eq]
  have hs_inner : Summable (fun i : ℕ ↦ ∑ m ∈ Finset.range N,
      if m + 1 ≤ i then steadyStateProb lam mu R c_w P_I P_J i else 0) :=
    Summable.of_nonneg_of_le
      (fun i ↦ Finset.sum_nonneg fun m _ ↦ by
        split_ifs
        · exact steadyStateProb_nonneg hp hs i
        · exact le_rfl)
      (tail_sum_le_mul_steadyStateProb hp hs N)
      hs_exp
  exact hs_inner.tsum_le_tsum (tail_sum_le_mul_steadyStateProb hp hs N) hs_exp

private lemma expectedQueue_eq_tsum_probQueueGe {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) :
    expectedQueue lam mu R c_w P_I P_J =
      ∑' m : ℕ, probQueueGe lam mu R c_w P_I P_J (m + 1) := by
  have hs_exp := summable_mul_steadyStateProb hp hs
  have hs_ge := summable_probQueueGe_succ hp hs
  rw [expectedQueue_def]
  refine le_antisymm ?_ ?_
  · refine hs_exp.tsum_le_of_sum_le fun s ↦ ?_
    set N := (s.sup id) + 1
    have hsub : s ⊆ Finset.range N := fun i hi ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
    have hle_N : ∑ i ∈ s, (i : ℝ) * steadyStateProb lam mu R c_w P_I P_J i ≤
        ∑ i ∈ Finset.range N, (i : ℝ) * steadyStateProb lam mu R c_w P_I P_J i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦
        mul_nonneg (Nat.cast_nonneg i) (steadyStateProb_nonneg hp hs i)
    have hle_sum : ∑ i ∈ Finset.range N, (i : ℝ) * steadyStateProb lam mu R c_w P_I P_J i ≤
        ∑ m ∈ Finset.range N, probQueueGe lam mu R c_w P_I P_J (m + 1) := by
      have hterm : ∀ i ∈ Finset.range N,
          (i : ℝ) * steadyStateProb lam mu R c_w P_I P_J i =
          ∑ m ∈ Finset.range N,
            if m + 1 ≤ i then steadyStateProb lam mu R c_w P_I P_J i else 0 := by
        intro i hi
        rw [Finset.mem_range] at hi
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hfilt : Finset.filter (fun m ↦ m + 1 ≤ i) (Finset.range N) = Finset.range i := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        rw [hfilt, Finset.card_range]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [probQueueGe_def]
      refine (summable_probQueueGe_tail hp hs (m + 1)).sum_le_tsum (Finset.range N) fun i _ ↦ ?_
      split_ifs
      · exact steadyStateProb_nonneg hp hs i
      · exact le_rfl
    exact le_trans (le_trans hle_N hle_sum) (hs_ge.sum_le_tsum (Finset.range N)
      (fun m _ ↦ (hasSum_probQueueGe hp hs (m + 1)).nonneg fun k ↦ steadyStateProb_nonneg hp hs _))
  · refine hs_ge.tsum_le_of_sum_le fun s ↦ ?_
    set N := (s.sup id) + 1
    have hsub : s ⊆ Finset.range N := fun m hm ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm))
    have hle_N : ∑ m ∈ s, probQueueGe lam mu R c_w P_I P_J (m + 1) ≤
        ∑ m ∈ Finset.range N, probQueueGe lam mu R c_w P_I P_J (m + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦
        (hasSum_probQueueGe hp hs (m + 1)).nonneg fun k ↦ steadyStateProb_nonneg hp hs _
    have hsum_eq : ∑ m ∈ Finset.range N, probQueueGe lam mu R c_w P_I P_J (m + 1) =
        ∑' i : ℕ, (∑ m ∈ Finset.range N,
          if m + 1 ≤ i then steadyStateProb lam mu R c_w P_I P_J i else 0) := by
      simp only [probQueueGe_def]
      exact (Summable.tsum_finsetSum fun m _ ↦ summable_probQueueGe_tail hp hs (m + 1)).symm
    have hs_inner : Summable (fun i : ℕ ↦ ∑ m ∈ Finset.range N,
        if m + 1 ≤ i then steadyStateProb lam mu R c_w P_I P_J i else 0) :=
      Summable.of_nonneg_of_le
        (fun i ↦ Finset.sum_nonneg fun m _ ↦ by
          split_ifs
          · exact steadyStateProb_nonneg hp hs i
          · exact le_rfl)
        (tail_sum_le_mul_steadyStateProb hp hs N)
        hs_exp
    calc
      ∑ m ∈ s, probQueueGe lam mu R c_w P_I P_J (m + 1) ≤
        ∑ m ∈ Finset.range N, probQueueGe lam mu R c_w P_I P_J (m + 1) := hle_N
      _ = ∑' i : ℕ, (∑ m ∈ Finset.range N,
            if m + 1 ≤ i then steadyStateProb lam mu R c_w P_I P_J i else 0) := hsum_eq
      _ ≤ ∑' i : ℕ, (i : ℝ) * steadyStateProb lam mu R c_w P_I P_J i :=
        hs_inner.tsum_le_tsum (tail_sum_le_mul_steadyStateProb hp hs N) hs_exp

/-- Strict monotonicity of unconditional expected queue length `E[Q]` when `(ρ_L, ρ_U)` strictly
increases in at least one coordinate (Lemma 1 `(ii)`, `lem:monoPandE`). -/
theorem lemma1_expectedQueue_strictMono {lam mu R c_w P_I P_J P_I' P_J' : ℝ}
    (hp : IsValidBaseParams lam mu R c_w)
    (hs : IsValidStrategy P_I P_J) (hs' : IsValidStrategy P_I' P_J')
    (hL : belowTrafficIntensity lam mu P_I P_J ≤ belowTrafficIntensity lam mu P_I' P_J')
    (hU : aboveTrafficIntensity lam mu P_J ≤ aboveTrafficIntensity lam mu P_J')
    (hstrict : belowTrafficIntensity lam mu P_I P_J < belowTrafficIntensity lam mu P_I' P_J' ∨
      aboveTrafficIntensity lam mu P_J < aboveTrafficIntensity lam mu P_J') :
    expectedQueue lam mu R c_w P_I P_J < expectedQueue lam mu R c_w P_I' P_J' := by
  rw [expectedQueue_eq_tsum_probQueueGe hp hs, expectedQueue_eq_tsum_probQueueGe hp hs']
  have hp_raw := isValidBaseParams_iff.mp hp
  have hn1 := one_le_naorThreshold hp_raw.2.2.1 hp_raw.2.2.2
  refine (summable_probQueueGe_succ hp hs).tsum_lt_tsum
    (fun m ↦ lemma1_probQueueGe_mono hp hs hs' hL hU (m + 1))
    (i := 0) ?_ (summable_probQueueGe_succ hp hs')
  exact lemma1_probQueueGe_strictMono hp hs hs' hL hU hstrict le_rfl (Or.inl hn1)

private lemma finset_range_cross_diff_sum (n : ℕ) (f g : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, f i) * (∑ j ∈ Finset.range n, (j : ℝ) * g j) -
      (∑ i ∈ Finset.range n, (i : ℝ) * f i) * (∑ j ∈ Finset.range n, g j) =
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      if i < j then ((j : ℝ) - (i : ℝ)) * (f i * g j - f j * g i) else 0 := by
  have h1 :
      (∑ i ∈ Finset.range n, f i) * (∑ j ∈ Finset.range n, (j : ℝ) * g j) -
        (∑ i ∈ Finset.range n, (i : ℝ) * f i) * (∑ j ∈ Finset.range n, g j) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ((j : ℝ) - (i : ℝ)) * f i * g j := by
    rw [Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1]
  have hsplit : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n,
      ((j : ℝ) - (i : ℝ)) * f i * g j =
      (if i < j then ((j : ℝ) - (i : ℝ)) * f i * g j else 0) +
      (if j < i then ((j : ℝ) - (i : ℝ)) * f i * g j else 0) := by
    intro i _ j _
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, not_lt.mpr hij.le]
    · simp
    · simp [hji, not_lt.mpr hji.le]
  calc
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ((j : ℝ) - (i : ℝ)) * f i * g j =
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        if i < j then ((j : ℝ) - (i : ℝ)) * f i * g j else 0) +
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        if j < i then ((j : ℝ) - (i : ℝ)) * f i * g j else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j hj ↦ hsplit i hi j hj
    _ = (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          if i < j then ((j : ℝ) - (i : ℝ)) * f i * g j else 0) +
        (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          if i < j then -(((j : ℝ) - (i : ℝ)) * f j * g i) else 0) := by
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          if i < j then ((j : ℝ) - (i : ℝ)) * (f i * g j - f j * g i) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring

lemma probQueueLt_threshold_pos {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) :
    0 < probQueueLt lam mu R c_w P_I P_J (naorThreshold mu R c_w) := by
  rw [probQueueLt_def]
  have hp_raw := isValidBaseParams_iff.mp hp
  have hn1 := one_le_naorThreshold hp_raw.2.2.1 hp_raw.2.2.2
  refine Finset.sum_pos' (fun i _ ↦ steadyStateProb_nonneg hp hs i)
    ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
  rw [steadyStateProb_zero_eq_prob0 hp]
  exact steadyStateProb0_pos hp hs

/-- Conditional expected queue length `E[Q | Q < n_e]` depends only on `ρ_L`, and increases
monotonely whenever `ρ_L` increases (without requiring monotonicity of `ρ_U`). -/
lemma condExpectedQueueLt_mono_of_below {lam mu R c_w P_I P_J P_I' P_J' : ℝ}
    (hp : IsValidBaseParams lam mu R c_w)
    (hs : IsValidStrategy P_I P_J) (hs' : IsValidStrategy P_I' P_J')
    (hL : belowTrafficIntensity lam mu P_I P_J ≤ belowTrafficIntensity lam mu P_I' P_J') :
    condExpectedQueueLt lam mu R c_w P_I P_J ≤ condExpectedQueueLt lam mu R c_w P_I' P_J' := by
  have hp_raw := isValidBaseParams_iff.mp hp
  have hs_raw := isValidStrategy_iff.mp hs
  have hrho : 0 ≤ lam / mu := div_nonneg hp_raw.1.le hp.mu_pos.le
  have hrL0 : 0 ≤ belowTrafficIntensity lam mu P_I P_J := by
    simp only [belowTrafficIntensity_apply]
    exact mul_nonneg (by linarith [hs_raw.1, hs_raw.2.1]) hrho
  have hpos := probQueueLt_threshold_pos hp hs
  have hpos' := probQueueLt_threshold_pos hp hs'
  rw [condExpectedQueueLt_def, condExpectedQueueLt_def]
  dsimp only
  rw [div_le_div_iff₀ hpos hpos', probQueueLt_def, probQueueLt_def]
  have hdiff := finset_range_cross_diff_sum (naorThreshold mu R c_w)
    (steadyStateProb lam mu R c_w P_I P_J) (steadyStateProb lam mu R c_w P_I' P_J')
  have hnonneg : 0 ≤ ∑ i ∈ Finset.range (naorThreshold mu R c_w),
      ∑ j ∈ Finset.range (naorThreshold mu R c_w),
      if i < j then ((j : ℝ) - (i : ℝ)) *
        (steadyStateProb lam mu R c_w P_I P_J i * steadyStateProb lam mu R c_w P_I' P_J' j -
          steadyStateProb lam mu R c_w P_I P_J j * steadyStateProb lam mu R c_w P_I' P_J' i)
      else 0 := by
    refine Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ ?_
    rw [Finset.mem_range] at hi hj
    split_ifs with hij
    · refine mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij.le)) ?_
      rw [steadyStateProb_def, steadyStateProb_def, steadyStateProb_def, steadyStateProb_def]
      dsimp only
      simp only [hi, hj, ↓reduceIte]
      have hp00'_pos : 0 ≤ steadyStateProb0 lam mu R c_w P_I P_J *
          steadyStateProb0 lam mu R c_w P_I' P_J' :=
        mul_nonneg (steadyStateProb0_pos hp hs).le (steadyStateProb0_pos hp hs').le
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij.le
      have hpow : belowTrafficIntensity lam mu P_I P_J ^ d ≤
          belowTrafficIntensity lam mu P_I' P_J' ^ d :=
        pow_le_pow_left₀ hrL0 hL d
      have hprod_le :
          belowTrafficIntensity lam mu P_I P_J ^ d *
            (belowTrafficIntensity lam mu P_I P_J ^ i *
              belowTrafficIntensity lam mu P_I' P_J' ^ i) ≤
          belowTrafficIntensity lam mu P_I' P_J' ^ d *
            (belowTrafficIntensity lam mu P_I P_J ^ i *
              belowTrafficIntensity lam mu P_I' P_J' ^ i) :=
        mul_le_mul_of_nonneg_right hpow
          (mul_nonneg (pow_nonneg hrL0 i) (pow_nonneg (le_trans hrL0 hL) i))
      have hstep :
          belowTrafficIntensity lam mu P_I P_J ^ (i + d) *
            belowTrafficIntensity lam mu P_I' P_J' ^ i ≤
          belowTrafficIntensity lam mu P_I P_J ^ i *
            belowTrafficIntensity lam mu P_I' P_J' ^ (i + d) := by
        simpa [pow_add, mul_assoc, mul_left_comm, mul_comm] using hprod_le
      have hstep_p0 := mul_le_mul_of_nonneg_right hstep hp00'_pos
      have heq1 :
          belowTrafficIntensity lam mu P_I P_J ^ (i + d) *
              steadyStateProb0 lam mu R c_w P_I P_J *
              (belowTrafficIntensity lam mu P_I' P_J' ^ i *
                steadyStateProb0 lam mu R c_w P_I' P_J') =
            belowTrafficIntensity lam mu P_I P_J ^ (i + d) *
              belowTrafficIntensity lam mu P_I' P_J' ^ i *
              (steadyStateProb0 lam mu R c_w P_I P_J *
                steadyStateProb0 lam mu R c_w P_I' P_J') := by ring
      have heq2 :
          belowTrafficIntensity lam mu P_I P_J ^ i *
              steadyStateProb0 lam mu R c_w P_I P_J *
              (belowTrafficIntensity lam mu P_I' P_J' ^ (i + d) *
                steadyStateProb0 lam mu R c_w P_I' P_J') =
            belowTrafficIntensity lam mu P_I P_J ^ i *
              belowTrafficIntensity lam mu P_I' P_J' ^ (i + d) *
              (steadyStateProb0 lam mu R c_w P_I P_J *
                steadyStateProb0 lam mu R c_w P_I' P_J') := by ring
      linarith
    · exact le_rfl
  linarith

private lemma integrable_natCast_steadyStateNatMeasure {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) :
    MeasureTheory.Integrable (fun q : ℕ ↦ (q : ℝ))
      (steadyStateNatMeasure lam mu R c_w P_I P_J) := by
  have hsm : MeasureTheory.AEStronglyMeasurable (fun q : ℕ ↦ (q : ℝ))
      (steadyStateNatMeasure lam mu R c_w P_I P_J) :=
    (Measurable.of_discrete : Measurable (fun q : ℕ ↦ (q : ℝ))).aestronglyMeasurable
  refine ⟨hsm, ?_⟩
  rw [MeasureTheory.hasFiniteIntegral_iff_eNorm, steadyStateNatMeasure_def,
    MeasureTheory.lintegral_withDensity_eq_lintegral_mul₀
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
    MeasureTheory.lintegral_count]
  have hs_mul := summable_mul_steadyStateProb hp hs
  have hlt : (∑' q : ℕ, ENNReal.ofReal ((q : ℝ) * steadyStateProb lam mu R c_w P_I P_J q)) < ⊤ :=
    hs_mul.tsum_ofReal_lt_top
  refine lt_of_le_of_lt (le_of_eq (tsum_congr fun q ↦ ?_)) hlt
  simp only [Pi.mul_apply, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤
    q)]
  rw [mul_comm, ← ENNReal.ofReal_mul (Nat.cast_nonneg q)]

private lemma integrable_natCast_cond_steadyStateNatMeasure {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) (S : Set ℕ) :
    MeasureTheory.Integrable (fun q : ℕ ↦ (q : ℝ))
      (ProbabilityTheory.cond (steadyStateNatMeasure lam mu R c_w P_I P_J) S) := by
  have hint := integrable_natCast_steadyStateNatMeasure hp hs
  rcases eq_or_ne (steadyStateNatMeasure lam mu R c_w P_I P_J S) 0 with h0 | hne
  · rw [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero h0]
    exact MeasureTheory.integrable_zero_measure
  · let _ := isProbabilityMeasure_steadyStateNatMeasure hp hs
    rw [ProbabilityTheory.cond]
    exact (hint.mono_measure MeasureTheory.Measure.restrict_le_self).smul_measure
      (ENNReal.inv_ne_top.2 hne)

/-- Unconditional expected queue length `E[Q]` equals the Bochner integral against both
`steadyStateNatMeasure` and `steadyStateMeasure`. -/
theorem expectedQueue_eq_integral {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) :
    expectedQueue lam mu R c_w P_I P_J =
        ∫ q : ℕ, (q : ℝ) ∂(steadyStateNatMeasure lam mu R c_w P_I P_J) ∧
      expectedQueue lam mu R c_w P_I P_J =
        ∫ x : ℝ, x ∂(steadyStateMeasure lam mu R c_w P_I P_J) := by
  have hint := integrable_natCast_steadyStateNatMeasure hp hs
  have hnat : expectedQueue lam mu R c_w P_I P_J =
      ∫ q : ℕ, (q : ℝ) ∂(steadyStateNatMeasure lam mu R c_w P_I P_J) := by
    rw [MeasureTheory.integral_countable hint, expectedQueue_def]
    refine tsum_congr fun k ↦ ?_
    rw [smul_eq_mul, steadyStateNatMeasure_real_singleton hp hs k, mul_comm]
  refine ⟨hnat, ?_⟩
  rw [hnat, steadyStateMeasure_eq_map_natMeasure,
    MeasureTheory.integral_map (f := fun x : ℝ ↦ x) Measurable.of_discrete.aemeasurable
      (measurable_id : Measurable fun x : ℝ ↦ x).aestronglyMeasurable]

private lemma steadyStateNatMeasure_lt_ne_zero {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) :
    steadyStateNatMeasure lam mu R c_w P_I P_J (Set.Iio (naorThreshold mu R c_w)) ≠ 0 := by
  rw [steadyStateNatMeasure_def, ProbabilityTheory.withDensity_count_ofReal_ne_zero_iff]
  have hp_raw := isValidBaseParams_iff.mp hp
  have hn1 := one_le_naorThreshold hp_raw.2.2.1 hp_raw.2.2.2
  refine ⟨0, Set.mem_Iio.2 (by omega), ?_⟩
  rw [steadyStateProb_zero_eq_prob0 hp]
  exact steadyStateProb0_pos hp hs

private lemma steadyStateNatMeasure_ge_ne_zero {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J)
    (hpos : 0 < P_I + P_J) :
    steadyStateNatMeasure lam mu R c_w P_I P_J (Set.Ici (naorThreshold mu R c_w)) ≠ 0 := by
  rw [steadyStateNatMeasure_def, ProbabilityTheory.withDensity_count_ofReal_ne_zero_iff]
  refine ⟨naorThreshold mu R c_w, Set.mem_Ici.2 le_rfl, ?_⟩
  rw [steadyStateProb_def]
  dsimp only
  simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, pow_zero, mul_one]
  have hp_raw := isValidBaseParams_iff.mp hp
  have hrL_pos : 0 < belowTrafficIntensity lam mu P_I P_J := by
    rw [belowTrafficIntensity_apply]
    exact mul_pos hpos (div_pos hp_raw.1 hp.mu_pos)
  exact mul_pos (pow_pos hrL_pos _) (steadyStateProb0_pos hp hs)

private lemma integral_cond_steadyStateNatMeasure {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) (S : Set ℕ) :
    ∫ q : ℕ, (q : ℝ) ∂(ProbabilityTheory.cond (steadyStateNatMeasure lam mu R c_w P_I P_J) S) =
      (∑' q : ℕ, S.indicator (fun k ↦ (k : ℝ) * steadyStateProb lam mu R c_w P_I P_J k) q) /
        (steadyStateNatMeasure lam mu R c_w P_I P_J).real S := by
  have hint := integrable_natCast_steadyStateNatMeasure hp hs
  have hS_meas : MeasurableSet S := MeasurableSet.of_discrete
  rw [ProbabilityTheory.cond, MeasureTheory.integral_smul_measure,
    ← MeasureTheory.integral_indicator hS_meas,
    MeasureTheory.integral_countable (hint.indicator hS_meas)]
  have htoReal : ((steadyStateNatMeasure lam mu R c_w P_I P_J S)⁻¹).toReal =
      ((steadyStateNatMeasure lam mu R c_w P_I P_J).real S)⁻¹ := by
    rw [MeasureTheory.measureReal_def, ENNReal.toReal_inv]
  rw [smul_eq_mul, htoReal, inv_mul_eq_div]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [smul_eq_mul, steadyStateNatMeasure_real_singleton hp hs k]
  by_cases hk : k ∈ S <;> simp [hk, mul_comm]

private lemma integral_cond_steadyStateNatMeasure_eq_measure {lam mu R c_w P_I P_J : ℝ}
    {S : Set ℕ} {T : Set ℝ} (himg : (Nat.cast : ℕ → ℝ) '' S = T ∩ Set.range (Nat.cast : ℕ → ℝ)) :
    ∫ q : ℕ, (q : ℝ) ∂(ProbabilityTheory.cond (steadyStateNatMeasure lam mu R c_w P_I P_J) S) =
      ∫ x : ℝ, x ∂(ProbabilityTheory.cond (steadyStateMeasure lam mu R c_w P_I P_J) T) := by
  have hrange : T =ᵐ[steadyStateMeasure lam mu R c_w P_I P_J] ((Nat.cast : ℕ → ℝ) '' S) := by
    rw [Filter.eventuallyEqSet_iff, MeasureTheory.ae_iff]
    have hsub : {x : ℝ | ¬ (x ∈ T ↔ x ∈ (Nat.cast : ℕ → ℝ) '' S)} ⊆
        (Set.range (Nat.cast : ℕ → ℝ))ᶜ := by
      intro x hx hmem
      rw [himg] at hx
      exact hx (by simp [hmem])
    refine MeasureTheory.measure_mono_null hsub ?_
    rw [steadyStateMeasure_eq_map_natMeasure,
      MeasureTheory.Measure.map_apply Measurable.of_discrete
        ((Set.countable_range (Nat.cast : ℕ → ℝ)).measurableSet.compl)]
    simp
  have hcond : ProbabilityTheory.cond (steadyStateMeasure lam mu R c_w P_I P_J) T =
      (ProbabilityTheory.cond (steadyStateNatMeasure lam mu R c_w P_I P_J) S).map
        (Nat.cast : ℕ → ℝ) := by
    have hcond_eq : ProbabilityTheory.cond (steadyStateMeasure lam mu R c_w P_I P_J) T =
        ProbabilityTheory.cond (steadyStateMeasure lam mu R c_w P_I P_J)
          ((Nat.cast : ℕ → ℝ) '' S) := by
      simp only [ProbabilityTheory.cond, MeasureTheory.measure_congr hrange,
        MeasureTheory.Measure.restrict_congr_set hrange]
    rw [hcond_eq, steadyStateMeasure_eq_map_natMeasure, ← ProbabilityTheory.map_natCast_cond]
  rw [hcond, MeasureTheory.integral_map (f := fun x : ℝ ↦ x) Measurable.of_discrete.aemeasurable
    (measurable_id : Measurable fun x : ℝ ↦ x).aestronglyMeasurable]

/-- Conditional expected queue length `E[Q | Q < n_e]` equals the Bochner integral against
`ProbabilityTheory.cond` on both `ℕ` and `ℝ`. -/
theorem condExpectedQueueLt_eq_integral_cond {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J) :
    condExpectedQueueLt lam mu R c_w P_I P_J =
        ∫ q : ℕ, (q : ℝ) ∂(ProbabilityTheory.cond (steadyStateNatMeasure lam mu R c_w P_I P_J)
          (Set.Iio (naorThreshold mu R c_w))) ∧
      condExpectedQueueLt lam mu R c_w P_I P_J =
        ∫ x : ℝ, x ∂(ProbabilityTheory.cond (steadyStateMeasure lam mu R c_w P_I P_J)
          (Set.Iio (naorThreshold mu R c_w : ℝ))) := by
  set n := naorThreshold mu R c_w
  set S : Set ℕ := Set.Iio n
  have hnat : condExpectedQueueLt lam mu R c_w P_I P_J =
      ∫ q : ℕ, (q : ℝ) ∂(ProbabilityTheory.cond (steadyStateNatMeasure lam mu R c_w P_I P_J) S)
        := by
    rw [integral_cond_steadyStateNatMeasure hp hs S,
      ← (probQueueLt_eq_measureReal hp hs n).1, condExpectedQueueLt_def]
    dsimp only
    congr 1
    rw [tsum_eq_sum (s := Finset.range n)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [Set.indicator_of_mem (Set.mem_Iio.2 hi)]
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Set.indicator_of_notMem (Set.mem_Iio.not.2 hi)]
  refine ⟨hnat, hnat.trans (integral_cond_steadyStateNatMeasure_eq_measure ?_)⟩
  ext x
  simp only [Set.mem_image, S, Set.mem_Iio, Set.mem_inter_iff, Set.mem_range]
  exact ⟨fun ⟨k, hk, hkx⟩ ↦ hkx ▸ ⟨Nat.cast_lt.2 hk, k, rfl⟩,
    fun ⟨hx, k, hkx⟩ ↦ ⟨k, Nat.cast_lt.1 (hkx ▸ hx), hkx⟩⟩

/-- Conditional expected queue length `E[Q | Q ≥ n_e]` equals the Bochner integral against
`ProbabilityTheory.cond` on both `ℕ` and `ℝ` when `P_I + P_J > 0` (so conditioning on
`{Q ≥ n_e}` yields a probability measure). -/
theorem condExpectedQueueGe_eq_integral_cond {lam mu R c_w P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hs : IsValidStrategy P_I P_J)
    (hpos : 0 < P_I + P_J) :
    condExpectedQueueGe lam mu R c_w P_I P_J =
        ∫ q : ℕ, (q : ℝ) ∂(ProbabilityTheory.cond (steadyStateNatMeasure lam mu R c_w P_I P_J)
          (Set.Ici (naorThreshold mu R c_w))) ∧
      condExpectedQueueGe lam mu R c_w P_I P_J =
        ∫ x : ℝ, x ∂(ProbabilityTheory.cond (steadyStateMeasure lam mu R c_w P_I P_J)
          (Set.Ici (naorThreshold mu R c_w : ℝ))) ∧
      MeasureTheory.IsProbabilityMeasure
        (ProbabilityTheory.cond (steadyStateNatMeasure lam mu R c_w P_I P_J)
          (Set.Ici (naorThreshold mu R c_w))) := by
  set n := naorThreshold mu R c_w
  set S : Set ℕ := Set.Ici n
  let _ := isProbabilityMeasure_steadyStateNatMeasure hp hs
  have hprob : MeasureTheory.IsProbabilityMeasure
      (ProbabilityTheory.cond (steadyStateNatMeasure lam mu R c_w P_I P_J) S) :=
    ProbabilityTheory.cond_isProbabilityMeasure (steadyStateNatMeasure_ge_ne_zero hp hs hpos)
  have hnat : condExpectedQueueGe lam mu R c_w P_I P_J =
      ∫ q : ℕ, (q : ℝ) ∂(ProbabilityTheory.cond (steadyStateNatMeasure lam mu R c_w P_I P_J) S)
        := by
    rw [integral_cond_steadyStateNatMeasure hp hs S,
      ← (probQueueGe_eq_measureReal hp hs n).1, condExpectedQueueGe_def]
    dsimp only
    congr 1
    refine tsum_congr fun i ↦ ?_
    by_cases hi : n ≤ i
    · rw [ite_eq_left_iff.2 (fun h ↦ (h hi).elim), Set.indicator_of_mem (Set.mem_Ici.2 hi)]
    · rw [ite_eq_right_iff.2 (fun h ↦ (hi h).elim), Set.indicator_of_notMem (Set.mem_Ici.not.2 hi)]
  refine ⟨hnat, hnat.trans (integral_cond_steadyStateNatMeasure_eq_measure ?_), hprob⟩
  ext x
  simp only [Set.mem_image, S, Set.mem_Ici, Set.mem_inter_iff, Set.mem_range]
  exact ⟨fun ⟨k, hk, hkx⟩ ↦ hkx ▸ ⟨Nat.cast_le.2 hk, k, rfl⟩,
    fun ⟨hx, k, hkx⟩ ↦ ⟨k, Nat.cast_le.1 (hkx ▸ hx), hkx⟩⟩

/-- Conditional stochastic dominance of `[Q | Q < n_e]` when `(ρ_L, ρ_U)` increases (Shaked &
Shanthikumar Theorems 1.C.6 and 1.C.1, `lem:monoPandE`). -/
theorem steadyState_cond_lt_isStochasticallyDominated {lam mu R c_w P_I P_J P_I' P_J' : ℝ}
    (hp : IsValidBaseParams lam mu R c_w)
    (hs : IsValidStrategy P_I P_J) (hs' : IsValidStrategy P_I' P_J')
    (hL : belowTrafficIntensity lam mu P_I P_J ≤ belowTrafficIntensity lam mu P_I' P_J')
    (hU : aboveTrafficIntensity lam mu P_J ≤ aboveTrafficIntensity lam mu P_J') :
    ProbabilityTheory.IsStochasticallyDominated
      ((ProbabilityTheory.cond (steadyStateNatMeasure lam mu R c_w P_I P_J)
        (Set.Iio (naorThreshold mu R c_w))).map (Nat.cast : ℕ → ℝ))
      ((ProbabilityTheory.cond (steadyStateNatMeasure lam mu R c_w P_I' P_J')
        (Set.Iio (naorThreshold mu R c_w))).map (Nat.cast : ℕ → ℝ)) :=
  ProbabilityTheory.isStochasticallyDominated_cond_map_cast_of_pmf_lr
    (hasSum_steadyStateProb hp hs) (hasSum_steadyStateProb hp hs')
    (steadyState_isLikelihoodRatioDominated hp hs hs' hL hU)
    (steadyStateNatMeasure_lt_ne_zero hp hs) (steadyStateNatMeasure_lt_ne_zero hp hs')

/-- Conditional stochastic dominance of `[Q | Q ≥ n_e]` when `(ρ_L, ρ_U)` increases and
`P_I + P_J > 0` (Shaked & Shanthikumar Theorems 1.C.6 and 1.C.1, `lem:monoPandE`). -/
theorem steadyState_cond_ge_isStochasticallyDominated {lam mu R c_w P_I P_J P_I' P_J' : ℝ}
    (hp : IsValidBaseParams lam mu R c_w)
    (hs : IsValidStrategy P_I P_J) (hs' : IsValidStrategy P_I' P_J')
    (hpos : 0 < P_I + P_J)
    (hL : belowTrafficIntensity lam mu P_I P_J ≤ belowTrafficIntensity lam mu P_I' P_J')
    (hU : aboveTrafficIntensity lam mu P_J ≤ aboveTrafficIntensity lam mu P_J') :
    ProbabilityTheory.IsStochasticallyDominated
      ((ProbabilityTheory.cond (steadyStateNatMeasure lam mu R c_w P_I P_J)
        (Set.Ici (naorThreshold mu R c_w))).map (Nat.cast : ℕ → ℝ))
      ((ProbabilityTheory.cond (steadyStateNatMeasure lam mu R c_w P_I' P_J')
        (Set.Ici (naorThreshold mu R c_w))).map (Nat.cast : ℕ → ℝ)) := by
  have hp_raw := isValidBaseParams_iff.mp hp
  have hrho_pos : 0 < lam / mu := div_pos hp_raw.1 hp.mu_pos
  have hpos' : 0 < P_I' + P_J' := by
    simp only [belowTrafficIntensity_apply] at hL
    have hsum_le : P_I + P_J ≤ P_I' + P_J' := le_of_mul_le_mul_right hL hrho_pos
    linarith
  exact ProbabilityTheory.isStochasticallyDominated_cond_map_cast_of_pmf_lr
    (hasSum_steadyStateProb hp hs) (hasSum_steadyStateProb hp hs')
    (steadyState_isLikelihoodRatioDominated hp hs hs' hL hU)
    (steadyStateNatMeasure_ge_ne_zero hp hs hpos)
    (steadyStateNatMeasure_ge_ne_zero hp hs' hpos')

/-- Monotonicity of conditional expected queue length `E[Q | Q < n_e]` when `(ρ_L, ρ_U)` increases
(Lemma 1 `(iii)`, `lem:monoPandE`, via Shaked & Shanthikumar Theorems 1.C.6 and 1.C.1). -/
theorem lemma1_condExpectedQueueLt_mono {lam mu R c_w P_I P_J P_I' P_J' : ℝ}
    (hp : IsValidBaseParams lam mu R c_w)
    (hs : IsValidStrategy P_I P_J) (hs' : IsValidStrategy P_I' P_J')
    (hL : belowTrafficIntensity lam mu P_I P_J ≤ belowTrafficIntensity lam mu P_I' P_J')
    (hU : aboveTrafficIntensity lam mu P_J ≤ aboveTrafficIntensity lam mu P_J') :
    condExpectedQueueLt lam mu R c_w P_I P_J ≤ condExpectedQueueLt lam mu R c_w P_I' P_J' := by
  rw [(condExpectedQueueLt_eq_integral_cond hp hs).1,
    (condExpectedQueueLt_eq_integral_cond hp hs').1]
  exact ProbabilityTheory.integral_cond_nat_le_of_pmf_lr
    (hasSum_steadyStateProb hp hs) (hasSum_steadyStateProb hp hs')
    (steadyState_isLikelihoodRatioDominated hp hs hs' hL hU)
    (steadyStateNatMeasure_lt_ne_zero hp hs) (steadyStateNatMeasure_lt_ne_zero hp hs')
    (fun _ _ hxy ↦ Nat.cast_le.2 hxy)
    (integrable_natCast_cond_steadyStateNatMeasure hp hs _)
    (integrable_natCast_cond_steadyStateNatMeasure hp hs' _)

/-- Monotonicity of conditional expected queue length `E[Q | Q ≥ n_e]` when `(ρ_L, ρ_U)` increases
(Lemma 1 `(iv)`, `lem:monoPandE`, via Shaked & Shanthikumar Theorems 1.C.6 and 1.C.1), provided
`0 < P_I + P_J` (so `P(Q ≥ n_e) > 0`). -/
theorem lemma1_condExpectedQueueGe_mono {lam mu R c_w P_I P_J P_I' P_J' : ℝ}
    (hp : IsValidBaseParams lam mu R c_w)
    (hs : IsValidStrategy P_I P_J) (hs' : IsValidStrategy P_I' P_J')
    (hpos : 0 < P_I + P_J)
    (hL : belowTrafficIntensity lam mu P_I P_J ≤ belowTrafficIntensity lam mu P_I' P_J')
    (hU : aboveTrafficIntensity lam mu P_J ≤ aboveTrafficIntensity lam mu P_J') :
    condExpectedQueueGe lam mu R c_w P_I P_J ≤ condExpectedQueueGe lam mu R c_w P_I' P_J' := by
  have hp_raw := isValidBaseParams_iff.mp hp
  have hrho_pos : 0 < lam / mu := div_pos hp_raw.1 hp.mu_pos
  have hpos' : 0 < P_I' + P_J' := by
    simp only [belowTrafficIntensity_apply] at hL
    have hsum_le : P_I + P_J ≤ P_I' + P_J' := le_of_mul_le_mul_right hL hrho_pos
    linarith
  rw [(condExpectedQueueGe_eq_integral_cond hp hs hpos).1,
    (condExpectedQueueGe_eq_integral_cond hp hs' hpos').1]
  exact ProbabilityTheory.integral_cond_nat_le_of_pmf_lr
    (hasSum_steadyStateProb hp hs) (hasSum_steadyStateProb hp hs')
    (steadyState_isLikelihoodRatioDominated hp hs hs' hL hU)
    (steadyStateNatMeasure_ge_ne_zero hp hs hpos)
    (steadyStateNatMeasure_ge_ne_zero hp hs' hpos')
    (fun _ _ hxy ↦ Nat.cast_le.2 hxy)
    (integrable_natCast_cond_steadyStateNatMeasure hp hs _)
    (integrable_natCast_cond_steadyStateNatMeasure hp hs' _)

end

end Papers.arxiv_2503_13232
