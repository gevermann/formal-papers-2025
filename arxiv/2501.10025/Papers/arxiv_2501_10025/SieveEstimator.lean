module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolong Liu, Matey Neykov, "Robust density
   estimation over star-shaped density classes", arXiv:2501.10025,
   https://arxiv.org/abs/2501.10025. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10025.Defs
public import Papers.arxiv_2501_10025.KLEquivalence
public import Papers.arxiv_2501_10025.LikelihoodConcentration
public import Papers.arxiv_2501_10025.TreeSieve

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Kernel.Composition.Comp

/-!
# Multistage Sieve Traversal Estimator and Level Concentration (`arxiv-2501.10025`)

Formalizes the sieve rate thresholds $\tau_J$ and stopping level $\bar{J}$, the traversal estimator
$\nu^*(\mathbf{X})$ on `PrunedSieveTree` (`Algorithm 1`, measurability Proposition 10 of
Shrotriya–Neykov 2023), and the finite-sample level concentration lemma
`lemma:concentration for large delta`.

## Main declarations

- `sieveRateThreshold`, `sieveStepDelta`, `sieveCondProp`, `sieveStopLevel`,
  `one_le_sieveStopLevel`, `sieveCondProp_mono_down`, `sieveCondProp_of_le_stopLevel`,
  `not_sieveCondProp_succ_stopLevel`, `not_sieveCondProp_two_of_stopLevel_eq_one`.
- `sieveTraverseIdx`, `sieveLevelDensity`, `sieveEstimatorFun`, `sieveEstimatorL2`,
  `measurable_sieveEstimatorL2`, `sieveEstimatorKernel`.
- `sieve_level_concentration_clean_event`, `sieve_level_concentration`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2501.10025v1`):
- Thresholds and stopping condition (`main.tex:549-556`): `sieveRateThreshold`, `sieveStepDelta`,
  `sieveCondProp`, `sieveStopLevel`.
- Traversal algorithm & measurability (`main.tex:442-499, 547`): `sieveTraverseIdx`,
  `sieveEstimatorFun`, `sieveEstimatorL2`, `measurable_sieveEstimatorL2`.
- Lemma `lemma:concentration for large delta` (`main.tex:954-996`):
  `sieve_level_concentration_clean_event`, `sieve_level_concentration`.

## Formalization Notes

None in this module. Notice `sieveCondProp` uses `4 * localMetricEntropy`, matching
`2 \log [M_loc]^2 = 4 \log M_loc` in `main.tex:554, 571, 969-970, 989`. All results use standard
Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2501_10025

/-! ### 1. Sieve Thresholds `τ_J`, Stopping Level `J̄`, and Finiteness -/

section SieveThresholds

variable {B : Type*} [MeasurableSpace B]

/-- Dyadic threshold radius
$\tau_J := \frac{\sqrt{C_{10}}\, d}{2^{J - 1}(C + 1)} = \frac{2 \sqrt{C_{10}}\, d}{c\, 2^{J - 1}}$
with `c = 2 * (C + 1)` (`main.tex:550, 972`). -/
@[expose] noncomputable def sieveRateThreshold (μ : Measure B) (F : Set (B → ℝ))
    (α β C φ : ℝ) (J : ℕ) : ℝ :=
  Real.sqrt (corruptRate α β C φ) * l2Diam μ F / (2 ^ (J - 1) * (C + 1))

lemma sieveRateThreshold_def (μ : Measure B) (F : Set (B → ℝ)) (α β C φ : ℝ) (J : ℕ) :
    sieveRateThreshold μ F α β C φ J =
      Real.sqrt (corruptRate α β C φ) * l2Diam μ F / (2 ^ (J - 1) * (C + 1)) := by rfl

/-- Raw packing step $\delta_J := \frac{d}{2^{J - 1}(C + 1)} = \frac{d}{c\, 2^{J - 2}}$
for `J ≥ 2`. -/
@[expose] noncomputable def sieveStepDelta (μ : Measure B) (F : Set (B → ℝ))
    (C : ℝ) (J : ℕ) : ℝ :=
  l2Diam μ F / (2 ^ (J - 1) * (C + 1))

lemma sieveStepDelta_def (μ : Measure B) (F : Set (B → ℝ)) (C : ℝ) (J : ℕ) :
    sieveStepDelta μ F C J = l2Diam μ F / (2 ^ (J - 1) * (C + 1)) := by rfl

theorem sieveRateThreshold_eq_sqrt_mul_delta (μ : Measure B) (F : Set (B → ℝ))
    (α β C φ : ℝ) (J : ℕ) :
    sieveRateThreshold μ F α β C φ J =
      Real.sqrt (corruptRate α β C φ) * sieveStepDelta μ F C J := by
  rw [sieveRateThreshold_def, sieveStepDelta_def]; ring

theorem sieveRateThreshold_nonneg (μ : Measure B) (F : Set (B → ℝ))
    {α β C φ : ℝ} (hC : -1 < C) (J : ℕ) :
    0 ≤ sieveRateThreshold μ F α β C φ J := by
  rw [sieveRateThreshold_def]
  have hC1 : 0 < C + 1 := by linarith
  exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (l2Diam_nonneg μ F)) (by positivity)

theorem sieveRateThreshold_pos (μ : Measure B) (F : Set (B → ℝ))
    {α β C φ : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C) (hφ : φ < 3 / 2)
    (hd : 0 < l2Diam μ F) (J : ℕ) :
    0 < sieveRateThreshold μ F α β C φ J := by
  have hrate := corruptRate_pos hα hαβ hC hφ
  have hC1 : 0 < C + 1 := by linarith [Real.sqrt_nonneg (1 / (α * klLowerConst α β))]
  rw [sieveRateThreshold_def]; positivity

theorem sieveStepDelta_pos (μ : Measure B) (F : Set (B → ℝ)) {C : ℝ} (hC : -1 < C)
    (hd : 0 < l2Diam μ F) (J : ℕ) : 0 < sieveStepDelta μ F C J := by
  have hC1 : 0 < C + 1 := by linarith
  rw [sieveStepDelta_def]; positivity

theorem sieveRateThreshold_succ {μ : Measure B} {F : Set (B → ℝ)} {α β C φ : ℝ}
    {j : ℕ} (hj : 1 ≤ j) :
    sieveRateThreshold μ F α β C φ j = 2 * sieveRateThreshold μ F α β C φ (j + 1) := by
  rw [sieveRateThreshold_def, sieveRateThreshold_def, show (j + 1) - 1 = (j - 1) + 1 by omega,
    pow_succ]
  have h2ne : (2 : ℝ) ≠ 0 := two_ne_zero
  field_simp [h2ne]

theorem sieveRateThreshold_anti {μ : Measure B} {F : Set (B → ℝ)} {α β C φ : ℝ}
    (hC : -1 < C) {j m : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    sieveRateThreshold μ F α β C φ m ≤ sieveRateThreshold μ F α β C φ j := by
  rw [sieveRateThreshold_def, sieveRateThreshold_def]
  have hC1 : 0 < C + 1 := by linarith
  refine div_le_div_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg _) (l2Diam_nonneg μ F))
    (by positivity) ?_
  have hpow : (2 : ℝ) ^ (j - 1) ≤ (2 : ℝ) ^ (m - 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  exact mul_le_mul_of_nonneg_right hpow hC1.le

theorem sieveStepDelta_anti {μ : Measure B} {F : Set (B → ℝ)} {C : ℝ}
    (hC : -1 < C) {j m : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    sieveStepDelta μ F C m ≤ sieveStepDelta μ F C j := by
  rw [sieveStepDelta_def, sieveStepDelta_def]
  have hC1 : 0 < C + 1 := by linarith
  refine div_le_div_of_nonneg_left (l2Diam_nonneg μ F) (by positivity) ?_
  have hpow : (2 : ℝ) ^ (j - 1) ≤ (2 : ℝ) ^ (m - 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  exact mul_le_mul_of_nonneg_right hpow hC1.le

theorem sieveStepDelta_eq_diam_div {μ : Measure B} {F : Set (B → ℝ)} {C : ℝ} {j : ℕ}
    (hj2 : 2 ≤ j) :
    let c := 2 * (C + 1)
    sieveStepDelta μ F C j = (l2Diam μ F / 2 ^ (j - 2)) / c := by
  rw [sieveStepDelta_def, show (2 : ℝ) ^ (j - 1) = 2 ^ (j - 2) * 2 by
    rw [show j - 1 = (j - 2) + 1 by omega, pow_succ]]
  dsimp only
  rw [div_div]
  congr 1
  ring

theorem sieveRateThreshold_mul_c_div_sqrt_eq {μ : Measure B} {F : Set (B → ℝ)} {α β C φ : ℝ}
    (hα : 0 < α) (hαβ : α < β) (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C)
    (hφ : φ < 3 / 2) {j : ℕ} (hj2 : 2 ≤ j) :
    let c := 2 * (C + 1)
    sieveRateThreshold μ F α β C φ j * c / Real.sqrt (corruptRate α β C φ) =
      l2Diam μ F / 2 ^ (j - 2) := by
  have hrate := Real.sqrt_pos.mpr (corruptRate_pos hα hαβ hC hφ)
  have hC1 : 0 < C + 1 := by linarith [Real.sqrt_nonneg (1 / (α * klLowerConst α β))]
  rw [sieveRateThreshold_def, show (2 : ℝ) ^ (j - 1) = 2 ^ (j - 2) * 2 by
    rw [show j - 1 = (j - 2) + 1 by omega, pow_succ]]
  dsimp only
  field_simp [hrate.ne', hC1.ne']

/-- Stopping condition `\eqref{Equation:condition on J}` (`main.tex:554`) with local entropy
parameter `c_loc` (`c_loc = 2 * c = 4 * (C + 1)` in Theorem `upper bound`, or `c_loc = c` in the
parameter-matching remark `main.tex:570-571`). -/
@[expose] def sieveCondProp (μ : Measure B) (F : Set (B → ℝ)) (α β C φ : ℝ)
    (N : ℕ) (c_loc : ℝ) (J : ℕ) : Prop :=
  let τ := sieveRateThreshold μ F α β C φ J
  (max (2 * ((2 : ℝ) : EReal) *
      localMetricEntropy μ F (τ * (2 * (C + 1)) / Real.sqrt (corruptRate α β C φ)) c_loc)
    ((Real.log 2 : ℝ) : EReal)) < (((N : ℝ) * τ ^ 2 : ℝ) : EReal)

lemma sieveCondProp_def (μ : Measure B) (F : Set (B → ℝ)) (α β C φ : ℝ)
    (N : ℕ) (c_loc : ℝ) (J : ℕ) :
    sieveCondProp μ F α β C φ N c_loc J =
      (max (2 * ((2 : ℝ) : EReal) *
          localMetricEntropy μ F
            (sieveRateThreshold μ F α β C φ J * (2 * (C + 1)) /
              Real.sqrt (corruptRate α β C φ)) c_loc)
        ((Real.log 2 : ℝ) : EReal) <
        (((N : ℝ) * sieveRateThreshold μ F α β C φ J ^ 2 : ℝ) : EReal)) := by rfl

lemma sieveCondProp_iff (μ : Measure B) (F : Set (B → ℝ)) (α β C φ : ℝ)
    (N : ℕ) (c_loc : ℝ) (J : ℕ) :
    sieveCondProp μ F α β C φ N c_loc J ↔
      max (4 * localMetricEntropy μ F
          (sieveRateThreshold μ F α β C φ J * (2 * (C + 1)) /
            Real.sqrt (corruptRate α β C φ)) c_loc)
        ((Real.log 2 : ℝ) : EReal) <
        (((N : ℝ) * sieveRateThreshold μ F α β C φ J ^ 2 : ℝ) : EReal) := by
  rw [sieveCondProp]
  have h4 : (2 : EReal) * ((2 : ℝ) : EReal) = (4 : EReal) := by
    rw [show (2 : EReal) = ((2 : ℝ) : EReal) from rfl, ← EReal.coe_mul]
    exact congrArg ((↑) : ℝ → EReal) (by norm_num : (2 : ℝ) * 2 = 4)
  let r := localMetricEntropy μ F
    (sieveRateThreshold μ F α β C φ J * (2 * (C + 1)) /
      Real.sqrt (corruptRate α β C φ)) c_loc
  have hmul : (2 : EReal) * ((2 : ℝ) : EReal) * r = 4 * r := by rw [h4]
  change max (2 * ((2 : ℝ) : EReal) * r) ((Real.log 2 : ℝ) : EReal) < _ ↔
    max (4 * r) ((Real.log 2 : ℝ) : EReal) < _
  rw [hmul]

lemma sieveCondProp_imp_localPacking_lt_top (μ : Measure B) (F : Set (B → ℝ))
    (α β C φ : ℝ) (N : ℕ) (c_loc : ℝ) {J : ℕ} (hJ : sieveCondProp μ F α β C φ N c_loc J) :
    localPackingNumber μ F
      (sieveRateThreshold μ F α β C φ J * (2 * (C + 1)) / Real.sqrt (corruptRate α β C φ))
      c_loc < ⊤ := by
  rw [sieveCondProp_iff] at hJ
  have h1 : 4 * localMetricEntropy μ F
      (sieveRateThreshold μ F α β C φ J * (2 * (C + 1)) / Real.sqrt (corruptRate α β C φ))
      c_loc < (((N : ℝ) * sieveRateThreshold μ F α β C φ J ^ 2 : ℝ) : EReal) :=
    (le_max_left _ _).trans_lt hJ
  have hlt_top : localMetricEntropy μ F
      (sieveRateThreshold μ F α β C φ J * (2 * (C + 1)) / Real.sqrt (corruptRate α β C φ))
      c_loc < ⊤ := by
    by_contra hnot
    have heq : localMetricEntropy μ F
        (sieveRateThreshold μ F α β C φ J * (2 * (C + 1)) / Real.sqrt (corruptRate α β C φ))
        c_loc = ⊤ := top_le_iff.mp (not_lt.mp hnot)
    rw [heq, EReal.mul_top_of_pos (by norm_num)] at h1
    exact (EReal.coe_lt_top _).not_ge h1.le
  rw [localMetricEntropy_def] at hlt_top
  by_contra hnot
  have htop : localPackingNumber μ F
      (sieveRateThreshold μ F α β C φ J * (2 * (C + 1)) / Real.sqrt (corruptRate α β C φ))
      c_loc = ⊤ := top_le_iff.mp (not_lt.mp hnot)
  simp [htop] at hlt_top

lemma sieveCondProp_imp_log_two_lt {μ : Measure B} {F : Set (B → ℝ)} {α β C φ : ℝ}
    {N : ℕ} {c_loc : ℝ} {J : ℕ} (hJ : sieveCondProp μ F α β C φ N c_loc J) :
    Real.log 2 < (N : ℝ) * sieveRateThreshold μ F α β C φ J ^ 2 := by
  rw [sieveCondProp_iff] at hJ
  exact EReal.coe_lt_coe_iff.mp ((le_max_right _ _).trans_lt hJ)

private lemma four_mul_enatLog_sq {k : ℕ} (hk : 1 ≤ k) :
    (4 : EReal) * enatLog (k : ℕ∞) = ((2 * Real.log ((k ^ 2 : ℕ) : ℝ) : ℝ) : EReal) := by
  have h4 : (4 : EReal) = ((4 : ℝ) : EReal) := rfl
  rw [enatLog_coe_pos hk, h4, ← EReal.coe_mul, EReal.coe_eq_coe_iff, Nat.cast_pow, Real.log_pow]
  push_cast; ring

theorem sieveCondProp_bddAbove (μ : Measure B) {α β C φ : ℝ}
    (hα : 0 < α) (hαβ : α < β) (F : Set (B → ℝ))
    (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C) (hφ : φ < 3 / 2)
    (N : ℕ) (c_loc : ℝ) :
    BddAbove {J : ℕ | 1 ≤ J ∧ sieveCondProp μ F α β C φ N c_loc J} := by
  rcases eq_or_lt_of_le (l2Diam_nonneg μ F) with hd0 | hd_pos
  · refine ⟨1, fun J hJ ↦ ?_⟩
    exfalso
    have hlog := sieveCondProp_imp_log_two_lt hJ.2
    rw [sieveRateThreshold_def, ← hd0, mul_zero, zero_div, zero_pow two_ne_zero, mul_zero] at hlog
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  · have hrate := corruptRate_pos hα hαβ hC hφ
    have hC1 : 0 < C + 1 := by linarith [Real.sqrt_nonneg (1 / (α * klLowerConst α β))]
    set B₀ : ℝ := Real.sqrt (corruptRate α β C φ) * l2Diam μ F / (C + 1)
    have hB₀ : 0 < B₀ := by positivity
    obtain ⟨K, hK⟩ := exists_nat_gt ((N : ℝ) * B₀ ^ 2 / Real.log 2)
    refine ⟨K + 1, fun J ⟨_, hJ⟩ ↦ ?_⟩
    have hlog := sieveCondProp_imp_log_two_lt hJ
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    by_contra hgt
    have hKJ : K + 1 < J := not_le.mp hgt
    have hpow : (K : ℝ) + 1 ≤ (2 : ℝ) ^ (J - 1) := by
      have hnat : K + 1 ≤ 2 ^ (J - 1) :=
        (by omega : K + 1 ≤ J - 1).trans (Nat.le_of_lt Nat.lt_two_pow_self)
      exact_mod_cast hnat
    have hτ_le : sieveRateThreshold μ F α β C φ J ≤ B₀ / 2 ^ (J - 1) := by
      rw [sieveRateThreshold_def]
      refine le_of_eq ?_
      dsimp only [B₀]
      rw [div_div, mul_comm (C + 1) (2 ^ (J - 1))]
    have hsq_le : sieveRateThreshold μ F α β C φ J ^ 2 ≤ B₀ ^ 2 / (2 ^ (J - 1)) ^ 2 := by
      rw [← div_pow]
      exact pow_le_pow_left₀ (sieveRateThreshold_nonneg μ F (by linarith) J) hτ_le 2
    have hpow1 : (1 : ℝ) ≤ 2 ^ (J - 1) := one_le_pow₀ (by norm_num)
    have hpow_sq : (K : ℝ) + 1 ≤ (2 ^ (J - 1) : ℝ) ^ 2 := by nlinarith
    have hdiv_le : (N : ℝ) * sieveRateThreshold μ F α β C φ J ^ 2 ≤
        (N : ℝ) * B₀ ^ 2 / ((K : ℝ) + 1) := by
      calc (N : ℝ) * sieveRateThreshold μ F α β C φ J ^ 2
          ≤ (N : ℝ) * (B₀ ^ 2 / (2 ^ (J - 1)) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq_le (Nat.cast_nonneg _)
        _ = (N : ℝ) * B₀ ^ 2 / (2 ^ (J - 1)) ^ 2 := by ring
        _ ≤ (N : ℝ) * B₀ ^ 2 / ((K : ℝ) + 1) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_sq
    have hlt_log2 : (N : ℝ) * B₀ ^ 2 / ((K : ℝ) + 1) < Real.log 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : (N : ℝ) * B₀ ^ 2 < Real.log 2 * (K : ℝ) := by
        rw [← div_lt_iff₀' hlog2]; exact hK
      nlinarith
    linarith

/-- Stopping level $\bar{J}$: the maximal integer $J \ge 1$ satisfying `sieveCondProp`, or `1` if
the set is empty (`main.tex:550-556`). -/
@[expose] noncomputable def sieveStopLevel (μ : Measure B) (F : Set (B → ℝ))
    (α β C φ : ℝ) (N : ℕ) (c_loc : ℝ) : ℕ :=
  @dite ℕ ({J : ℕ | 1 ≤ J ∧ sieveCondProp μ F α β C φ N c_loc J}.Nonempty ∧
      BddAbove {J : ℕ | 1 ≤ J ∧ sieveCondProp μ F α β C φ N c_loc J})
    (Classical.propDecidable _)
    (fun _ ↦ sSup {J : ℕ | 1 ≤ J ∧ sieveCondProp μ F α β C φ N c_loc J})
    (fun _ ↦ 1)

lemma sieveStopLevel_def (μ : Measure B) (F : Set (B → ℝ))
    (α β C φ : ℝ) (N : ℕ) (c_loc : ℝ) :
    sieveStopLevel μ F α β C φ N c_loc =
      @dite ℕ ({J : ℕ | 1 ≤ J ∧ sieveCondProp μ F α β C φ N c_loc J}.Nonempty ∧
          BddAbove {J : ℕ | 1 ≤ J ∧ sieveCondProp μ F α β C φ N c_loc J})
        (Classical.propDecidable _)
        (fun _ ↦ sSup {J : ℕ | 1 ≤ J ∧ sieveCondProp μ F α β C φ N c_loc J})
        (fun _ ↦ 1) := by rfl

theorem one_le_sieveStopLevel (μ : Measure B) (F : Set (B → ℝ))
    (α β C φ : ℝ) (N : ℕ) (c_loc : ℝ) :
    1 ≤ sieveStopLevel μ F α β C φ N c_loc := by
  classical
  rw [sieveStopLevel]
  split_ifs with h
  · obtain ⟨J, hJ⟩ := h.1
    exact hJ.1.trans (le_csSup h.2 hJ)
  · exact le_rfl

theorem sieveCondProp_mono_down {μ : Measure B} [IsProbabilityMeasure μ] {α β C φ : ℝ}
    (hα : 0 < α) (hαβ : α < β) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β)
    {f₀ : B → ℝ} (hf₀ : f₀ ∈ F) (hstar : StarConvex ℝ f₀ F)
    (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C) (hφ : φ < 3 / 2)
    {N : ℕ} {c_loc : ℝ} (hc_loc : 0 < c_loc) (hd : 0 < l2Diam μ F)
    {j J : ℕ} (hj1 : 1 ≤ j) (hjJ : j ≤ J) (hJ : sieveCondProp μ F α β C φ N c_loc J) :
    sieveCondProp μ F α β C φ N c_loc j := by
  have hrate := Real.sqrt_pos.mpr (corruptRate_pos hα hαβ hC hφ)
  have hC1 : -1 < C := by linarith [Real.sqrt_nonneg (1 / (α * klLowerConst α β))]
  have hC0 : 0 < C + 1 := by linarith
  have hτ_le := sieveRateThreshold_anti (μ := μ) (F := F) (α := α) (β := β) (φ := φ) hC1 hj1 hjJ
  have hτj_pos := sieveRateThreshold_pos μ F hα hαβ hC hφ hd j
  have hτJ_pos := sieveRateThreshold_pos μ F hα hαβ hC hφ hd J
  have hpack := localPackingNumber_anti_tau hα.le hF hf₀ hstar
    (τ₁ := sieveRateThreshold μ F α β C φ J * (2 * (C + 1)) / Real.sqrt (corruptRate α β C φ))
    (τ₂ := sieveRateThreshold μ F α β C φ j * (2 * (C + 1)) / Real.sqrt (corruptRate α β C φ))
    (by positivity) (by gcongr) hc_loc
  have hent : localMetricEntropy μ F
      (sieveRateThreshold μ F α β C φ j * (2 * (C + 1)) / Real.sqrt (corruptRate α β C φ))
      c_loc ≤
      localMetricEntropy μ F
        (sieveRateThreshold μ F α β C φ J * (2 * (C + 1)) / Real.sqrt (corruptRate α β C φ))
        c_loc :=
    monotone_enatLog hpack
  have hrhs : (((N : ℝ) * sieveRateThreshold μ F α β C φ J ^ 2 : ℝ) : EReal) ≤
      (((N : ℝ) * sieveRateThreshold μ F α β C φ j ^ 2 : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.mpr (by gcongr)
  rw [sieveCondProp_iff] at hJ ⊢
  refine lt_of_le_of_lt ?_ (lt_of_lt_of_le hJ hrhs)
  exact max_le ((mul_le_mul_of_nonneg_left hent (by norm_num)).trans (le_max_left _ _))
    (le_max_right _ _)

theorem sieveCondProp_of_le_stopLevel {μ : Measure B} [IsProbabilityMeasure μ] {α β C φ : ℝ}
    (hα : 0 < α) (hαβ : α < β) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β)
    {f₀ : B → ℝ} (hf₀ : f₀ ∈ F) (hstar : StarConvex ℝ f₀ F)
    (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C) (hφ : φ < 3 / 2)
    {N : ℕ} {c_loc : ℝ} (hc_loc : 0 < c_loc) (hd : 0 < l2Diam μ F)
    (hgt1 : 1 < sieveStopLevel μ F α β C φ N c_loc)
    {j : ℕ} (hj1 : 1 ≤ j) (hjJ : j ≤ sieveStopLevel μ F α β C φ N c_loc) :
    sieveCondProp μ F α β C φ N c_loc j := by
  classical
  have hne : {J : ℕ | 1 ≤ J ∧ sieveCondProp μ F α β C φ N c_loc J}.Nonempty := by
    by_contra hnot
    have heq : sieveStopLevel μ F α β C φ N c_loc = 1 := by
      simp [sieveStopLevel, hnot]
    omega
  have hbd := sieveCondProp_bddAbove μ hα hαβ F hC hφ N c_loc
  have hsup_eq : sieveStopLevel μ F α β C φ N c_loc =
      sSup {J : ℕ | 1 ≤ J ∧ sieveCondProp μ F α β C φ N c_loc J} := by
    simp [sieveStopLevel, hne, hbd]
  have hmem : sieveStopLevel μ F α β C φ N c_loc ∈
      {J : ℕ | 1 ≤ J ∧ sieveCondProp μ F α β C φ N c_loc J} :=
    hsup_eq ▸ Nat.sSup_mem hne hbd
  exact sieveCondProp_mono_down hα hαβ hF hf₀ hstar hC hφ hc_loc hd hj1 hjJ hmem.2

theorem not_sieveCondProp_succ_stopLevel {μ : Measure B} {α β C φ : ℝ}
    (hα : 0 < α) (hαβ : α < β) {F : Set (B → ℝ)} (_hF : F ⊆ ambientDensityClass μ α β)
    {_hf₀ : ∃ f₀, f₀ ∈ F}
    (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C) (hφ : φ < 3 / 2)
    {N : ℕ} {c_loc : ℝ} :
    ¬ sieveCondProp μ F α β C φ N c_loc (sieveStopLevel μ F α β C φ N c_loc + 1) := by
  classical
  set S := {J : ℕ | 1 ≤ J ∧ sieveCondProp μ F α β C φ N c_loc J}
  have hbd := sieveCondProp_bddAbove μ hα hαβ F hC hφ N c_loc
  by_cases hne : S.Nonempty
  · have hsup : sieveStopLevel μ F α β C φ N c_loc = sSup S := by
      simp [sieveStopLevel, S, hne, hbd]
    intro hsucc
    have hle := le_csSup hbd ⟨by omega, hsucc⟩
    rw [← hsup] at hle; omega
  · have heq1 : sieveStopLevel μ F α β C φ N c_loc = 1 := by
      simp [sieveStopLevel, S, hne]
    rw [heq1]
    intro h2
    exact hne ⟨2, by omega, h2⟩

theorem not_sieveCondProp_two_of_stopLevel_eq_one {μ : Measure B}
    {α β C φ : ℝ} (hα : 0 < α) (hαβ : α < β) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β)
    {f₀ : B → ℝ} (hf₀ : f₀ ∈ F)
    (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C) (hφ : φ < 3 / 2)
    {N : ℕ} {c_loc : ℝ}
    (heq1 : sieveStopLevel μ F α β C φ N c_loc = 1) :
    ¬ sieveCondProp μ F α β C φ N c_loc 2 := by
  have hnot := not_sieveCondProp_succ_stopLevel hα hαβ hF (N := N) (c_loc := c_loc)
    (_hf₀ := ⟨f₀, hf₀⟩) hC hφ
  rwa [heq1] at hnot

theorem sieveCondProp_of_le_threshold {μ : Measure B} {F : Set (B → ℝ)} {α β C φ : ℝ}
    (hα : 0 < α) (hαβ : α < β) (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C)
    (hφ : φ < 3 / 2) {f₀ : B → ℝ} (hf₀ : f₀ ∈ F)
    (hF : F ⊆ ambientDensityClass μ α β) [IsProbabilityMeasure μ]
    (hstar : StarConvex ℝ f₀ F) {N : ℕ} {c_loc : ℝ} (hc_loc : 0 < c_loc)
    (hd : 0 < l2Diam μ F) {τ : ℝ} (hτ : 0 < τ)
    (hτ_cond : max (4 * localMetricEntropy μ F
        (τ * (2 * (C + 1)) / Real.sqrt (corruptRate α β C φ)) c_loc)
      ((Real.log 2 : ℝ) : EReal) < (((N : ℝ) * τ ^ 2 : ℝ) : EReal))
    {J : ℕ} (hJ_le : τ ≤ sieveRateThreshold μ F α β C φ J) :
    sieveCondProp μ F α β C φ N c_loc J := by
  have hrate := Real.sqrt_pos.mpr (corruptRate_pos hα hαβ hC hφ)
  have hC0 : 0 < C + 1 := by linarith [Real.sqrt_nonneg (1 / (α * klLowerConst α β))]
  have hτJ_pos := sieveRateThreshold_pos μ F hα hαβ hC hφ hd J
  have hpack := localPackingNumber_anti_tau hα.le hF hf₀ hstar
    (τ₁ := τ * (2 * (C + 1)) / Real.sqrt (corruptRate α β C φ))
    (τ₂ := sieveRateThreshold μ F α β C φ J * (2 * (C + 1)) / Real.sqrt (corruptRate α β C φ))
    (by positivity) (by gcongr) hc_loc
  have hent := monotone_enatLog hpack
  have hrhs : (((N : ℝ) * τ ^ 2 : ℝ) : EReal) ≤
      (((N : ℝ) * sieveRateThreshold μ F α β C φ J ^ 2 : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.mpr (by gcongr)
  rw [sieveCondProp_iff]
  refine lt_of_le_of_lt ?_ (lt_of_lt_of_le hτ_cond hrhs)
  exact max_le ((mul_le_mul_of_nonneg_left hent (by norm_num)).trans (le_max_left _ _))
    (le_max_right _ _)

theorem sieveRateThreshold_stopLevel_le_two_mul_of_cond {μ : Measure B} [IsProbabilityMeasure μ]
    {α β C φ : ℝ} (hα : 0 < α) (hαβ : α < β) {F : Set (B → ℝ)}
    (hF : F ⊆ ambientDensityClass μ α β) {f₀ : B → ℝ} (hf₀ : f₀ ∈ F) (hstar : StarConvex ℝ f₀ F)
    (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C) (hφ : φ < 3 / 2)
    {N : ℕ} {c_loc : ℝ} (hc_loc : 0 < c_loc) (hd : 0 < l2Diam μ F)
    {τ : ℝ} (hτ : 0 < τ)
    (hτ_cond : max (4 * localMetricEntropy μ F
        (τ * (2 * (C + 1)) / Real.sqrt (corruptRate α β C φ)) c_loc)
      ((Real.log 2 : ℝ) : EReal) < (((N : ℝ) * τ ^ 2 : ℝ) : EReal)) :
    sieveRateThreshold μ F α β C φ (sieveStopLevel μ F α β C φ N c_loc) ≤ 2 * τ := by
  set J_bar := sieveStopLevel μ F α β C φ N c_loc
  have hJb1 := one_le_sieveStopLevel μ F α β C φ N c_loc
  by_contra! hgt
  have hτ_succ : τ < sieveRateThreshold μ F α β C φ (J_bar + 1) := by
    have h2 := sieveRateThreshold_succ (μ := μ) (F := F) (α := α) (β := β) (C := C) (φ := φ) hJb1
    linarith
  have hcond_succ := sieveCondProp_of_le_threshold hα hαβ hC hφ hf₀ hF
    hstar hc_loc hd hτ hτ_cond hτ_succ.le
  exact not_sieveCondProp_succ_stopLevel hα hαβ hF (_hf₀ := ⟨f₀, hf₀⟩) hC hφ hcond_succ

end SieveThresholds

/-! ### 2. Multistage Sieve Traversal Estimator and Measurability -/

section SieveEstimator

variable {B : Type*} [MeasurableSpace B]

/-- Index path `traverseIdx T N ε C j X` along the pruned sieve tree `T` at depth `j`
(`Algorithm 1`, `main.tex:442-498`): at `j ≤ 1` returns root `⟨0, _⟩`, and at `j + 1` picks
`bestCandidateIdx` among the offspring of the level-`j` node using radius `δ_{j + 1}`. -/
@[expose] noncomputable def sieveTraverseIdx {μ : Measure B} {F : Set (B → ℝ)} {ν₁ : B → ℝ} {C : ℝ}
    {J_max : ℕ} (T : PrunedSieveTree μ F ν₁ (2 * (C + 1)) J_max)
    (N : ℕ) (ε : ℝ) :
    (j : ℕ) → 1 ≤ j → j ≤ J_max → (Fin N → B) → Fin (T.levelCard j)
  | 0, h0, _, _ => absurd h0 (by omega)
  | 1, _, hJ, _ => ⟨0, T.levelCard_pos 1 le_rfl hJ⟩
  | j + 2, _, hJ, X =>
    let p := sieveTraverseIdx T N ε (j + 1) (by omega) (by omega) X
    let ν : Fin (T.offspringCard (j + 2) p) → B → ℝ :=
      fun k ↦ T.levelNode (j + 2) (T.offspringIdx (j + 2) p k)
    let kStar := bestCandidateIdx μ (canonicalGroups N ε) C
      (sieveStepDelta μ F C (j + 2)) ν (T.offspringCard_pos (j + 2) (by omega) hJ p) X
    T.offspringIdx (j + 2) p kStar

lemma sieveTraverseIdx_one {μ : Measure B} {F : Set (B → ℝ)} {ν₁ : B → ℝ} {C : ℝ}
    {J_max : ℕ} (T : PrunedSieveTree μ F ν₁ (2 * (C + 1)) J_max) (N : ℕ) (ε : ℝ)
    (h1 : 1 ≤ J_max) (X : Fin N → B) :
    sieveTraverseIdx T N ε 1 le_rfl h1 X = ⟨0, T.levelCard_pos 1 le_rfl h1⟩ := rfl

lemma sieveTraverseIdx_succ {μ : Measure B} {F : Set (B → ℝ)} {ν₁ : B → ℝ} {C : ℝ}
    {J_max : ℕ} (T : PrunedSieveTree μ F ν₁ (2 * (C + 1)) J_max) (N : ℕ) (ε : ℝ)
    {j : ℕ} (hj1 : 1 ≤ j) (hjJ : j + 1 ≤ J_max) (X : Fin N → B) :
    let p := sieveTraverseIdx T N ε j hj1 (by omega) X
    let ν : Fin (T.offspringCard (j + 1) p) → B → ℝ :=
      fun k ↦ T.levelNode (j + 1) (T.offspringIdx (j + 1) p k)
    sieveTraverseIdx T N ε (j + 1) (by omega) hjJ X =
      T.offspringIdx (j + 1) p
        (bestCandidateIdx μ (canonicalGroups N ε) C (sieveStepDelta μ F C (j + 1)) ν
          (T.offspringCard_pos (j + 1) (by omega) hjJ p) X) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rfl

/-- Density function $\gamma_j(\mathbf{X}) \in \mathcal{F}$ selected at level `j` (`1 ≤ j ≤ J_max`).
-/
@[expose] noncomputable def sieveLevelDensity {μ : Measure B} {F : Set (B → ℝ)} {ν₁ : B → ℝ}
    {C : ℝ} {J_max : ℕ} (T : PrunedSieveTree μ F ν₁ (2 * (C + 1)) J_max) (N : ℕ) (ε : ℝ)
    (j : ℕ) (hj1 : 1 ≤ j) (hjJ : j ≤ J_max) (X : Fin N → B) : B → ℝ :=
  T.levelNode j (sieveTraverseIdx T N ε j hj1 hjJ X)

lemma sieveLevelDensity_def {μ : Measure B} {F : Set (B → ℝ)} {ν₁ : B → ℝ}
    {C : ℝ} {J_max : ℕ} (T : PrunedSieveTree μ F ν₁ (2 * (C + 1)) J_max) (N : ℕ) (ε : ℝ)
    (j : ℕ) (hj1 : 1 ≤ j) (hjJ : j ≤ J_max) (X : Fin N → B) :
    sieveLevelDensity T N ε j hj1 hjJ X = T.levelNode j (sieveTraverseIdx T N ε j hj1 hjJ X) :=
  rfl

/-- Final multistage sieve estimator $\nu^*(\mathbf{X}) = \gamma_{J_{\max}}(\mathbf{X})$ as a
density function `B → ℝ` (`Algorithm 1`, `main.tex:444, 498`). -/
@[expose] noncomputable def sieveEstimatorFun {μ : Measure B} {F : Set (B → ℝ)} {ν₁ : B → ℝ}
    {C : ℝ} {J_max : ℕ} (T : PrunedSieveTree μ F ν₁ (2 * (C + 1)) J_max) (N : ℕ) (ε : ℝ)
    (X : Fin N → B) : B → ℝ :=
  sieveLevelDensity T N ε J_max T.depth_pos le_rfl X

lemma sieveEstimatorFun_def {μ : Measure B} {F : Set (B → ℝ)} {ν₁ : B → ℝ}
    {C : ℝ} {J_max : ℕ} (T : PrunedSieveTree μ F ν₁ (2 * (C + 1)) J_max) (N : ℕ) (ε : ℝ)
    (X : Fin N → B) :
    sieveEstimatorFun T N ε X = sieveLevelDensity T N ε J_max T.depth_pos le_rfl X := rfl

/-- Canonical `L2Member μ` output of the multistage sieve estimator (`Proposition 10` of
Shrotriya–Neykov 2023, `main.tex:547`). -/
@[expose] noncomputable def sieveEstimatorL2 {μ : Measure B} [IsProbabilityMeasure μ] {α β C : ℝ}
    (hα : 0 ≤ α) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β) {ν₁ : B → ℝ}
    {J_max : ℕ} (T : PrunedSieveTree μ F ν₁ (2 * (C + 1)) J_max) (N : ℕ) (ε : ℝ)
    (X : Fin N → B) : L2Member μ :=
  toL2Member μ (sieveEstimatorFun T N ε X)
    (memLp_two_of_mem_ambientDensityClass hα (hF (T.levelNode_mem J_max T.depth_pos le_rfl _)))

theorem sieveEstimatorL2_toFun {μ : Measure B} [IsProbabilityMeasure μ] {α β C : ℝ}
    (hα : 0 ≤ α) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β) {ν₁ : B → ℝ}
    {J_max : ℕ} (T : PrunedSieveTree μ F ν₁ (2 * (C + 1)) J_max) (N : ℕ) (ε : ℝ)
    (X : Fin N → B) :
    (sieveEstimatorL2 hα hF T N ε X).toFun = sieveEstimatorFun T N ε X := rfl

private lemma measurable_sieveTraverseIdx {μ : Measure B} {α β C : ℝ}
    (_hα : 0 ≤ α) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β) {ν₁ : B → ℝ}
    {J_max : ℕ} (T : PrunedSieveTree μ F ν₁ (2 * (C + 1)) J_max) (N : ℕ) (ε : ℝ) :
    ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjJ : j ≤ J_max),
      Measurable (sieveTraverseIdx T N ε j hj1 hjJ) := by
  intro j; induction j with
  | zero => intro h0; omega
  | succ m ih =>
    intro hj1 hmJ
    rcases m with _ | k
    · change Measurable (fun _ : Fin N → B ↦ (⟨0, T.levelCard_pos 1 le_rfl hmJ⟩ :
        Fin (T.levelCard 1)))
      exact measurable_const
    · have ih' := ih (by omega) (by omega)
      intro s _
      rw [show sieveTraverseIdx T N ε (k + 2) hj1 hmJ ⁻¹' s =
        ⋃ (p : Fin (T.levelCard (k + 1))),
          {X : Fin N → B | sieveTraverseIdx T N ε (k + 1) (by omega) (by omega) X = p} ∩
          {X : Fin N → B | T.offspringIdx (k + 2) p
            (bestCandidateIdx μ (canonicalGroups N ε) C (sieveStepDelta μ F C (k + 2))
              (fun r ↦ T.levelNode (k + 2) (T.offspringIdx (k + 2) p r))
              (T.offspringCard_pos (k + 2) (by omega) hmJ p) X) ∈ s} by
        ext X
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · intro hX
          refine ⟨sieveTraverseIdx T N ε (k + 1) (by omega) (by omega) X, rfl, ?_⟩
          simpa [sieveTraverseIdx_succ T N ε (by omega : 1 ≤ k + 1) hmJ X] using hX
        · rintro ⟨p, hp, hmem⟩
          rw [sieveTraverseIdx_succ T N ε (by omega : 1 ≤ k + 1) hmJ X, hp]
          exact hmem]
      refine MeasurableSet.iUnion fun p ↦ (ih' (MeasurableSet.singleton p)).inter ?_
      have hbest : Measurable (bestCandidateIdx μ (canonicalGroups N ε) C
          (sieveStepDelta μ F C (k + 2))
          (fun r ↦ T.levelNode (k + 2) (T.offspringIdx (k + 2) p r))
          (T.offspringCard_pos (k + 2) (by omega) hmJ p)) :=
        measurable_bestCandidateIdx μ (canonicalGroups N ε) C (sieveStepDelta μ F C (k + 2))
          (fun r ↦ (hF (T.levelNode_mem (k + 2) (by omega) hmJ _)).1) _
      exact (Measurable.of_discrete.comp hbest) trivial

/-- **Measurability of the multistage sieve estimator** (Proposition 10 of Shrotriya–Neykov 2023,
`main.tex:547`): `sieveEstimatorL2` is a measurable map `(Fin N → B) → L2Member μ` into the Borel
$\sigma$-algebra of `L2Member μ`, and therefore defines a Markov kernel estimator. -/
theorem measurable_sieveEstimatorL2 {μ : Measure B} [IsProbabilityMeasure μ] {α β C : ℝ}
    (hα : 0 ≤ α) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β) {ν₁ : B → ℝ}
    {J_max : ℕ} (T : PrunedSieveTree μ F ν₁ (2 * (C + 1)) J_max) (N : ℕ) (ε : ℝ) :
    Measurable (sieveEstimatorL2 hα hF T N ε) := by
  let nodeL2 : Fin (T.levelCard J_max) → L2Member μ := fun i ↦
    toL2Member μ (T.levelNode J_max i)
      (memLp_two_of_mem_ambientDensityClass hα (hF (T.levelNode_mem J_max T.depth_pos le_rfl i)))
  have heq : sieveEstimatorL2 hα hF T N ε =
      nodeL2 ∘ sieveTraverseIdx T N ε J_max T.depth_pos le_rfl := rfl
  rw [heq]
  exact Measurable.of_discrete.comp
    (measurable_sieveTraverseIdx hα hF T N ε J_max T.depth_pos le_rfl)

/-- Deterministic Markov kernel induced by `sieveEstimatorL2`. -/
@[expose] noncomputable def sieveEstimatorKernel {μ : Measure B} [IsProbabilityMeasure μ]
    {α β C : ℝ} (hα : 0 ≤ α) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β)
    {ν₁ : B → ℝ} {J_max : ℕ} (T : PrunedSieveTree μ F ν₁ (2 * (C + 1)) J_max) (N : ℕ)
    (ε : ℝ) : Kernel (Fin N → B) (L2Member μ) :=
  Kernel.deterministic (sieveEstimatorL2 hα hF T N ε) (measurable_sieveEstimatorL2 hα hF T N ε)

lemma sieveEstimatorKernel_def {μ : Measure B} [IsProbabilityMeasure μ]
    {α β C : ℝ} (hα : 0 ≤ α) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β)
    {ν₁ : B → ℝ} {J_max : ℕ} (T : PrunedSieveTree μ F ν₁ (2 * (C + 1)) J_max) (N : ℕ)
    (ε : ℝ) :
    sieveEstimatorKernel hα hF T N ε =
      Kernel.deterministic (sieveEstimatorL2 hα hF T N ε)
        (measurable_sieveEstimatorL2 hα hF T N ε) := rfl

end SieveEstimator

/-! ### 3. Finite-Sample Level Concentration (`lemma:concentration for large delta`) -/

section LevelConcentration

variable {B : Type*} [MeasurableSpace B]

private lemma l2Norm_sub_levelNode_one_le {μ : Measure B} [IsProbabilityMeasure μ] {α β C : ℝ}
    {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β) {ν₁ : B → ℝ} {J_max : ℕ}
    (T : PrunedSieveTree μ F ν₁ (2 * (C + 1)) J_max) {f : B → ℝ} (hf : f ∈ F)
    (N : ℕ) (ε : ℝ) (y : Fin N → B) :
    l2Norm μ (sieveLevelDensity T N ε 1 le_rfl T.depth_pos y - f) ≤
      l2Diam μ F / 2 ^ (1 - 1) := by
  rw [sieveLevelDensity, sieveTraverseIdx_one]
  simpa using l2Norm_sub_le_l2Diam hF
    (T.levelNode_mem 1 le_rfl T.depth_pos ⟨0, T.levelCard_pos 1 le_rfl T.depth_pos⟩) hf

private lemma step_clean_event_level {μ : Measure B} [IsProbabilityMeasure μ] {α β C φ ε : ℝ}
    (hα : 0 < α) (hαβ : α < β)
    (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C) (hφ1 : 1 < φ) (hφ32 : φ < 3 / 2)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β)
    {ν₁ : B → ℝ} {J_max : ℕ} (T : PrunedSieveTree μ F ν₁ (2 * (C + 1)) J_max)
    {N : ℕ} (hN : 1 ≤ N) {f : B → ℝ} (hf : f ∈ F) {j : ℕ} (hj2 : 2 ≤ j) (hjJ : j ≤ J_max)
    (hdelta : corruptDeltaConst α β C φ * Real.sqrt ε ≤ sieveStepDelta μ F C j)
    (hcond_j : sieveCondProp μ F α β C φ N (4 * (C + 1)) j) (hd : 0 < l2Diam μ F) :
    ∃ E : Set (Fin N → B), MeasurableSet E ∧
      (iidDensityProduct μ f N).real E ≤
        Real.exp (-(N : ℝ) * sieveRateThreshold μ F α β C φ j ^ 2) *
          (((localPackingNumber μ F (l2Diam μ F / 2 ^ (j - 2)) (4 * (C + 1))).toNat : ℝ) ^ 2) ∧
      ∀ x y : Fin N → B, {i : Fin N | y i ≠ x i}.ncard ≤ Nat.floor (ε * N) →
        l2Norm μ (sieveLevelDensity T N ε (j - 1) (by omega) (by omega) y - f) ≤
          l2Diam μ F / 2 ^ (j - 2) →
        l2Diam μ F / 2 ^ (j - 1) < l2Norm μ (sieveLevelDensity T N ε j (by omega) hjJ y - f) →
        x ∈ E := by
  classical
  have hc0 : 0 < 2 * (C + 1) := by linarith [Real.sqrt_nonneg (1 / (α * klLowerConst α β))]
  have hC1 : 0 < C + 1 := by linarith [Real.sqrt_nonneg (1 / (α * klLowerConst α β))]
  have hδj_pos : 0 < sieveStepDelta μ F C j := sieveStepDelta_pos μ F (by linarith) hd j
  have hrate_eq : corruptRate α β C φ * sieveStepDelta μ F C j ^ 2 =
      sieveRateThreshold μ F α β C φ j ^ 2 := by
    rw [sieveRateThreshold_eq_sqrt_mul_delta, mul_pow,
      Real.sq_sqrt (corruptRate_pos hα hαβ hC hφ32).le]
  have hC1d_eq : (C + 1) * sieveStepDelta μ F C j = l2Diam μ F / 2 ^ (j - 1) := by
    rw [sieveStepDelta_def]; field_simp [hC1.ne']
  have hc_div : l2Diam μ F / (2 ^ (j - 2) * (2 * (C + 1))) = sieveStepDelta μ F C j := by
    rw [sieveStepDelta_eq_diam_div hj2, div_div]
  have hpack_lt : localPackingNumber μ F (l2Diam μ F / 2 ^ (j - 2)) (4 * (C + 1)) < ⊤ := by
    have hlt := sieveCondProp_imp_localPacking_lt_top μ F α β C φ N (4 * (C + 1)) hcond_j
    rwa [sieveRateThreshold_mul_c_div_sqrt_eq hα hαβ hC hφ32 hj2] at hlt
  let M_loc := localPackingNumber μ F (l2Diam μ F / 2 ^ (j - 2)) (4 * (C + 1))
  have hM_coe : (M_loc.toNat : ℕ∞) = M_loc := ENat.natCast_toNat hpack_lt.ne
  let P := iidDensityProduct μ f N
  have : IsProbabilityMeasure P := isProbabilityMeasure_iidDensityProduct hα.le (hF hf) N
  set BallIdx := Finset.univ.filter fun p : Fin (T.levelCard (j - 1)) ↦
    l2Norm μ (T.levelNode (j - 1) p - f) ≤ l2Diam μ F / 2 ^ (j - 2)
  have hstep_for_p : ∀ p ∈ BallIdx, ∃ Ep : Set (Fin N → B), MeasurableSet Ep ∧
      P.real Ep ≤ (T.offspringCard j p : ℝ) *
        Real.exp (-(N : ℝ) * sieveRateThreshold μ F α β C φ j ^ 2) ∧
      ∀ x y : Fin N → B, {i : Fin N | y i ≠ x i}.ncard ≤ Nat.floor (ε * N) →
        sieveTraverseIdx T N ε (j - 1) (by omega) (by omega) y = p →
        l2Diam μ F / 2 ^ (j - 1) < l2Norm μ (sieveLevelDensity T N ε j (by omega) hjJ y - f) →
        x ∈ Ep := by
    intro p hp
    have hp_dist : l2Norm μ (T.levelNode (j - 1) p - f) ≤ l2Diam μ F / 2 ^ (j - 2) :=
      (Finset.mem_filter.mp hp).2
    have hcov_f : l2Norm μ (f - T.levelNode (j - 1) p) ≤ l2Diam μ F / 2 ^ (j - 2) := by
      rwa [← l2Norm_neg μ (T.levelNode (j - 1) p - f), neg_sub] at hp_dist
    obtain ⟨k₀, hk₀⟩ := prunedTree_offspring_cover hα.le hF hc0 T hj2 hjJ p hf hcov_f
    rw [hc_div] at hk₀
    let ν : Fin (T.offspringCard j p) → B → ℝ :=
      fun k ↦ T.levelNode j (T.offspringIdx j p k)
    have hν : ∀ k, ν k ∈ ambientDensityClass μ α β := fun k ↦
      hF (T.levelNode_mem j (by omega) hjJ (T.offspringIdx j p k))
    have hk₀_cov : l2Norm μ (ν k₀ - f) ≤ sieveStepDelta μ F C j := by
      rwa [← l2Norm_neg μ (f - ν k₀), neg_sub] at hk₀
    obtain ⟨Ep, hEp_meas, hEp_prob, hEp_imp⟩ :=
      exists_clean_event_maximum_likelihood_concentration hα hαβ hC hφ1 hφ32 hε0 hε1
        hδj_pos hdelta (hF hf) hN (T.offspringCard_pos j hj2 hjJ p) hν ⟨k₀, hk₀_cov⟩
    refine ⟨Ep, hEp_meas, ?_, fun x y hcorr hp_eq hy_gt ↦ ?_⟩
    · refine hEp_prob.trans_eq ?_
      have hhex : -(N : ℝ) * corruptRate α β C φ * sieveStepDelta μ F C j ^ 2 =
          -(N : ℝ) * sieveRateThreshold μ F α β C φ j ^ 2 := by
        calc
          -(N : ℝ) * corruptRate α β C φ * sieveStepDelta μ F C j ^ 2
              = -(N : ℝ) * (corruptRate α β C φ * sieveStepDelta μ F C j ^ 2) := by ring
          _ = -(N : ℝ) * sieveRateThreshold μ F α β C φ j ^ 2 := by rw [hrate_eq]
      rw [hhex]
    · apply hEp_imp x y hcorr
      rw [hC1d_eq]
      have hy_eq : sieveLevelDensity T N ε j (by omega) hjJ y =
          ν (bestCandidateIdx μ (canonicalGroups N ε) C (sieveStepDelta μ F C j) ν
            (T.offspringCard_pos j hj2 hjJ p) y) := by
        obtain ⟨m, hm⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
        subst hm
        have hsucc := sieveTraverseIdx_succ T N ε (j := m) (by omega) hjJ y
        rw [sieveLevelDensity, hsucc]
        cases hp_eq
        rfl
      rw [← hy_eq]; exact hy_gt.le
  choose Ep hEp_meas hEp_prob hEp_imp using hstep_for_p
  let E : Set (Fin N → B) := ⋃ p ∈ BallIdx, if hp : p ∈ BallIdx then Ep p hp else ∅
  have hE_meas : MeasurableSet E := MeasurableSet.biUnion BallIdx.countable_toSet fun p hp ↦ by
    simpa [hp] using hEp_meas p hp
  have hE_prob : P.real E ≤ Real.exp (-(N : ℝ) * sieveRateThreshold μ F α β C φ j ^ 2) *
      ((M_loc.toNat : ℝ) ^ 2) := by
    have h2 : P.real E ≤ ∑ p ∈ BallIdx, P.real (if hp : p ∈ BallIdx then Ep p hp else ∅) := by
      rw [Measure.real]
      have hfin : ∑ p ∈ BallIdx, P (if hp : p ∈ BallIdx then Ep p hp else ∅) ≠ ∞ :=
        ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top P _
      exact (ENNReal.toReal_mono hfin (measure_biUnion_finset_le BallIdx _)).trans_eq
        (ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _)
    have h3 : ∑ p ∈ BallIdx, P.real (if hp : p ∈ BallIdx then Ep p hp else ∅) ≤
        ∑ p ∈ BallIdx, (T.offspringCard j p : ℝ) *
          Real.exp (-(N : ℝ) * sieveRateThreshold μ F α β C φ j ^ 2) :=
      Finset.sum_le_sum fun p hp ↦ by simp only [hp, ↓reduceDIte]; exact hEp_prob p hp
    have hoff_le : ∀ p, (T.offspringCard j p : ℝ) ≤ (M_loc.toNat : ℝ) := fun p ↦ by
      have h1 := prunedTree_offspring_card_le hα.le hF hc0 T hj2 hjJ p
      have h1' : (T.offspringCard j p : ℕ∞) ≤ M_loc := by
        simpa [M_loc, show (2 : ℝ) * (2 * (C + 1)) = 4 * (C + 1) by ring] using h1
      rw [← hM_coe] at h1'
      exact_mod_cast ENat.natCast_le_natCast.mp h1'
    have hball_le : (BallIdx.card : ℝ) ≤ (M_loc.toNat : ℝ) := by
      have h1 := prunedTree_level_ball_card_le_two_mul hα.le hF hc0 T hj2 hjJ hf
      have h1' : (({i : Fin (T.levelCard (j - 1)) |
          l2Norm μ (T.levelNode (j - 1) i - f) ≤ l2Diam μ F / 2 ^ (j - 2)}.ncard : ℕ) : ℕ∞) ≤
          M_loc := by
        simpa [M_loc, show (2 : ℝ) * (2 * (C + 1)) = 4 * (C + 1) by ring] using h1
      rw [← hM_coe] at h1'
      have hnat := ENat.natCast_le_natCast.mp h1'
      have hcard_eq : BallIdx.card = {i : Fin (T.levelCard (j - 1)) |
          l2Norm μ (T.levelNode (j - 1) i - f) ≤ l2Diam μ F / 2 ^ (j - 2)}.ncard := by
        rw [Set.ncard_eq_toFinset_card']
        congr 1; ext i; simp [BallIdx]
      rw [hcard_eq]; exact_mod_cast hnat
    have h4 : ∑ p ∈ BallIdx, (T.offspringCard j p : ℝ) *
          Real.exp (-(N : ℝ) * sieveRateThreshold μ F α β C φ j ^ 2) ≤
        (BallIdx.card : ℝ) * ((M_loc.toNat : ℝ) *
          Real.exp (-(N : ℝ) * sieveRateThreshold μ F α β C φ j ^ 2)) :=
      (Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right (hoff_le p)
        (Real.exp_pos _).le).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have h5 : (BallIdx.card : ℝ) * ((M_loc.toNat : ℝ) *
          Real.exp (-(N : ℝ) * sieveRateThreshold μ F α β C φ j ^ 2)) ≤
        Real.exp (-(N : ℝ) * sieveRateThreshold μ F α β C φ j ^ 2) * ((M_loc.toNat : ℝ) ^ 2) := by
      have hpos_rhs : 0 ≤ (M_loc.toNat : ℝ) *
          Real.exp (-(N : ℝ) * sieveRateThreshold μ F α β C φ j ^ 2) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hball_le hpos_rhs
      exact hmul.trans_eq (by ring)
    exact h2.trans (h3.trans (h4.trans h5))
  refine ⟨E, hE_meas, hE_prob, fun x y hcorr hy_prev hy_cur ↦ ?_⟩
  have hp_mem : sieveTraverseIdx T N ε (j - 1) (by omega) (by omega) y ∈ BallIdx :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_prev⟩
  exact Set.mem_biUnion hp_mem (by
    simp only [hp_mem, ↓reduceDIte]
    exact hEp_imp _ hp_mem x y hcorr rfl hy_cur)

/-- **Clean-event formulation of `lemma:concentration for large delta`** (`main.tex:954-996`):
for any `1 ≤ J̃ ≤ J_max` satisfying `sieveCondProp ... (4 * (C + 1)) J̃` and
`corruptDeltaConst α β C φ * √ε ≤ δ_{J̃}`, at every level `1 ≤ j ≤ J̃` there exists a measurable
clean-sample bad event `E_j` with `P_f(E_j) ≤ 2 exp(-N τ_j² / 2) * 1_{j > 1}` outside which
`‖γ_j(y) - f‖₂ ≤ d / 2^{j - 1}` for every `ε`-corrupted sample `y`. -/
theorem sieve_level_concentration_clean_event {μ : Measure B} [IsProbabilityMeasure μ]
    {α β C φ ε : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C) (hφ1 : 1 < φ) (hφ32 : φ < 3 / 2)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β)
    {f₀ : B → ℝ} (hf₀ : f₀ ∈ F) (hstar : StarConvex ℝ f₀ F)
    {ν₁ : B → ℝ} {J_max : ℕ} (T : PrunedSieveTree μ F ν₁ (2 * (C + 1)) J_max)
    {N : ℕ} (hN : 1 ≤ N) {f : B → ℝ} (hf : f ∈ F) {J_tilde : ℕ} (_hJt1 : 1 ≤ J_tilde)
    (hJtM : J_tilde ≤ J_max) (hcond : sieveCondProp μ F α β C φ N (4 * (C + 1)) J_tilde)
    (hdelta : corruptDeltaConst α β C φ * Real.sqrt ε ≤ sieveStepDelta μ F C J_tilde)
    {j : ℕ} (hj1 : 1 ≤ j) (hjJt : j ≤ J_tilde) :
    ∃ E : Set (Fin N → B), MeasurableSet E ∧
      (iidDensityProduct μ f N).real E ≤
        (if 1 < j then 2 * Real.exp (-(N : ℝ) * sieveRateThreshold μ F α β C φ j ^ 2 / 2) else 0) ∧
      ∀ x y : Fin N → B, {i : Fin N | y i ≠ x i}.ncard ≤ Nat.floor (ε * N) →
        x ∉ E →
        l2Norm μ (sieveLevelDensity T N ε j hj1 (hjJt.trans hJtM) y - f) ≤
          l2Diam μ F / 2 ^ (j - 1) := by
  classical
  have hc_pos : 0 < 4 * (C + 1) := by linarith [Real.sqrt_nonneg (1 / (α * klLowerConst α β))]
  rcases eq_or_lt_of_le (l2Diam_nonneg μ F) with hd0 | hd_pos
  · refine ⟨∅, MeasurableSet.empty, by simp only [measureReal_empty]; split_ifs <;> positivity,
      fun x y _ _ ↦ ?_⟩
    have hmem_node :=
      T.levelNode_mem j hj1 (hjJt.trans hJtM) (sieveTraverseIdx T N ε j hj1 (hjJt.trans hJtM) y)
    have hle := l2Norm_sub_le_l2Diam hF hmem_node hf
    rw [sieveLevelDensity, ← hd0] at *
    simpa using hle
  · have hC1 : -1 < C := by linarith [Real.sqrt_nonneg (1 / (α * klLowerConst α β))]
    rcases eq_or_lt_of_le hj1 with rfl | hj2
    · refine ⟨∅, MeasurableSet.empty,
        by simp only [measureReal_empty, lt_self_iff_false, ↓reduceIte, le_refl],
        fun x y _ _ ↦ ?_⟩
      exact l2Norm_sub_levelNode_one_le hF T hf N ε y
    · have hc_step : ∀ (s : ℕ) (hs2 : 2 ≤ s) (hsj : s ≤ j),
          ∃ Es : Set (Fin N → B), MeasurableSet Es ∧
            (iidDensityProduct μ f N).real Es ≤
              Real.exp (-(N : ℝ) * sieveRateThreshold μ F α β C φ s ^ 2) *
                ((localPackingNumber μ F (l2Diam μ F / 2 ^ (s - 2)) (4 * (C + 1))).toNat : ℝ) ^
                  2 ∧
            ∀ x y : Fin N → B, {i : Fin N | y i ≠ x i}.ncard ≤ Nat.floor (ε * N) →
              l2Norm μ (sieveLevelDensity T N ε (s - 1) (by omega)
                ((Nat.sub_le s 1).trans (hsj.trans (hjJt.trans hJtM))) y - f) ≤
                l2Diam μ F / 2 ^ (s - 2) →
              l2Diam μ F / 2 ^ (s - 1) <
                l2Norm μ (sieveLevelDensity T N ε s (by omega)
                  (hsj.trans (hjJt.trans hJtM)) y - f) →
              x ∈ Es := fun s hs2 hsj ↦ by
        have hcond_s := sieveCondProp_mono_down hα hαβ hF hf₀ hstar hC hφ32 hc_pos hd_pos
          (by omega) (hsj.trans hjJt) hcond
        have hdelta_s : corruptDeltaConst α β C φ * Real.sqrt ε ≤ sieveStepDelta μ F C s :=
          hdelta.trans (sieveStepDelta_anti hC1 (by omega) (hsj.trans hjJt))
        exact step_clean_event_level hα hαβ hC hφ1 hφ32 hε0 hε1 hF T hN hf hs2
          ((hsj.trans hjJt).trans hJtM) hdelta_s hcond_s hd_pos
      choose Es hEs_meas hEs_prob hEs_imp using hc_step
      let Sfin : Finset ℕ := Finset.Icc 2 j
      let E : Set (Fin N → B) := ⋃ s ∈ Sfin, if hs : 2 ≤ s ∧ s ≤ j then Es s hs.1 hs.2 else ∅
      have hE_meas : MeasurableSet E := MeasurableSet.biUnion Sfin.countable_toSet fun s hs ↦ by
        have hs' : 2 ≤ s ∧ s ≤ j := Finset.mem_Icc.mp hs
        simpa [hs'] using hEs_meas s hs'.1 hs'.2
      let P := iidDensityProduct μ f N
      have : IsProbabilityMeasure P := isProbabilityMeasure_iidDensityProduct hα.le (hF hf) N
      have hcond_j := sieveCondProp_mono_down hα hαβ hF hf₀ hstar hC hφ32 hc_pos hd_pos
        (by omega) hjJt hcond
      have hpack_lt : localPackingNumber μ F (l2Diam μ F / 2 ^ (j - 2)) (4 * (C + 1)) < ⊤ := by
        have hlt := sieveCondProp_imp_localPacking_lt_top μ F α β C φ N (4 * (C + 1)) hcond_j
        rwa [sieveRateThreshold_mul_c_div_sqrt_eq hα hαβ hC hφ32 hj2] at hlt
      let M_j := (localPackingNumber μ F (l2Diam μ F / 2 ^ (j - 2)) (4 * (C + 1))).toNat
      have hMj_coe :
          (M_j : ℕ∞) = localPackingNumber μ F (l2Diam μ F / 2 ^ (j - 2)) (4 * (C + 1)) :=
        ENat.natCast_toNat hpack_lt.ne
      have hMj_pos : 1 ≤ M_j := by
        have h1 := one_le_localPackingNumber hα.le hF ⟨f, hf⟩
          (div_nonneg (l2Diam_nonneg μ F) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (j - 2)))
          (4 * (C + 1))
        rw [← hMj_coe] at h1
        exact ENat.natCast_le_natCast.mp h1
      have hE_prob : P.real E ≤
          (if 1 < j then 2 * Real.exp (-(N : ℝ) * sieveRateThreshold μ F α β C φ j ^ 2 / 2)
          else 0) := by
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hj2 h]
        have h2 : P.real E ≤
            ∑ s ∈ Sfin, P.real (if hs : 2 ≤ s ∧ s ≤ j then Es s hs.1 hs.2 else ∅) := by
          rw [Measure.real]
          have hfin : ∑ s ∈ Sfin, P (if hs : 2 ≤ s ∧ s ≤ j then Es s hs.1 hs.2 else ∅) ≠ ∞ :=
            ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top P _
          exact (ENNReal.toReal_mono hfin (measure_biUnion_finset_le Sfin _)).trans_eq
            (ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _)
        let a : ℝ := Real.exp (-(N : ℝ) * sieveRateThreshold μ F α β C φ j ^ 2)
        have ha_pos : 0 < a := Real.exp_pos _
        have hNτ_log2 : Real.log 2 < (N : ℝ) * sieveRateThreshold μ F α β C φ j ^ 2 :=
          sieveCondProp_imp_log_two_lt hcond_j
        have ha_half : a < 1 / 2 := by
          dsimp only [a]
          rw [neg_mul, Real.exp_neg]
          have : 2 < Real.exp ((N : ℝ) * sieveRateThreshold μ F α β C φ j ^ 2) := by
            simpa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using
              Real.exp_lt_exp.mpr hNτ_log2
          have : (Real.exp ((N : ℝ) * sieveRateThreshold μ F α β C φ j ^ 2))⁻¹ < (2 : ℝ)⁻¹ :=
            inv_strictAnti₀ (by norm_num) this
          simpa [one_div] using this
        have ha_one_sub : (1 / 2 : ℝ) ≤ 1 - a := by linarith
        have hM_bound :
            (M_j : ℝ) ^ 2 ≤ Real.exp ((N : ℝ) * sieveRateThreshold μ F α β C φ j ^ 2 / 2) := by
          have h4log : (4 : EReal) * localMetricEntropy μ F
              (l2Diam μ F / 2 ^ (j - 2)) (4 * (C + 1)) <
              (((N : ℝ) * sieveRateThreshold μ F α β C φ j ^ 2 : ℝ) : EReal) := by
            have h1 := sieveCondProp_iff μ F α β C φ N (4 * (C + 1)) j |>.mp hcond_j
            have h2' := (le_max_left _ _).trans_lt h1
            rwa [sieveRateThreshold_mul_c_div_sqrt_eq hα hαβ hC hφ32 hj2] at h2'
          rw [localMetricEntropy_def, ← hMj_coe, four_mul_enatLog_sq hMj_pos,
            EReal.coe_lt_coe_iff] at h4log
          have hlog_sq : Real.log ((M_j : ℝ) ^ 2) <
              (N : ℝ) * sieveRateThreshold μ F α β C φ j ^ 2 / 2 := by
            have hcast : ((M_j ^ 2 : ℕ) : ℝ) = (M_j : ℝ) ^ 2 := by push_cast; ring
            rw [hcast] at h4log; linarith
          have hpos_M2 : (0 : ℝ) < (M_j : ℝ) ^ 2 := by positivity
          have hexp := Real.exp_lt_exp.mpr hlog_sq
          rw [Real.exp_log hpos_M2] at hexp
          exact hexp.le
        have hstep_sum : ∑ s ∈ Sfin, P.real (if hs : 2 ≤ s ∧ s ≤ j then Es s hs.1 hs.2 else ∅) ≤
            (M_j : ℝ) ^ 2 * ∑ s ∈ Sfin, a ^ (4 ^ (j - s)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun s hs ↦ ?_
          have hs' : 2 ≤ s ∧ s ≤ j := Finset.mem_Icc.mp hs
          simp only [hs']
          have hEs := hEs_prob s hs'.1 hs'.2
          have hpack_mono :
              (localPackingNumber μ F (l2Diam μ F / 2 ^ (s - 2)) (4 * (C + 1))).toNat ≤ M_j := by
            have hanti := localPackingNumber_anti_tau hα.le hF hf₀ hstar
              (τ₁ := l2Diam μ F / 2 ^ (j - 2)) (τ₂ := l2Diam μ F / 2 ^ (s - 2))
              (by positivity) (div_le_div_of_nonneg_left hd_pos.le (by positivity)
                (pow_le_pow_right₀ (by norm_num) (by omega))) hc_pos
            have hs_lt : localPackingNumber μ F (l2Diam μ F / 2 ^ (s - 2)) (4 * (C + 1)) < ⊤ :=
              hanti.trans_lt hpack_lt
            rw [← ENat.natCast_toNat hs_lt.ne, ← hMj_coe] at hanti
            exact ENat.natCast_le_natCast.mp hanti
          have hM_sq_le :
              ((localPackingNumber μ F (l2Diam μ F / 2 ^ (s - 2)) (4 * (C + 1))).toNat : ℝ) ^ 2 ≤
                (M_j : ℝ) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hpack_mono) 2
          have hτs_pow : sieveRateThreshold μ F α β C φ s =
              (2 : ℝ) ^ (j - s) * sieveRateThreshold μ F α β C φ j := by
            rw [sieveRateThreshold_def, sieveRateThreshold_def]
            have hexp : j - 1 = (j - s) + (s - 1) := by omega
            rw [hexp, pow_add]
            have h2pos : (0 : ℝ) < (2 : ℝ) ^ (j - s) := by positivity
            have hC1pos : 0 < C + 1 := by linarith
            field_simp [h2pos.ne', hC1pos.ne']
          have hpow_eq : Real.exp (-(N : ℝ) * sieveRateThreshold μ F α β C φ s ^ 2) =
              a ^ (4 ^ (j - s)) := by
            rw [hτs_pow, mul_pow,
              show ((2 : ℝ) ^ (j - s)) ^ 2 = ((4 ^ (j - s) : ℕ) : ℝ) by
                push_cast
                rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm 2 _]]
            dsimp only [a]
            rw [← Real.exp_nat_mul]
            congr 1; ring
          rw [hpow_eq] at hEs
          exact (hEs.trans ((mul_le_mul_of_nonneg_left hM_sq_le (pow_nonneg ha_pos.le _)).trans_eq
            (mul_comm _ _)))
        have hgeom_le : ∑ s ∈ Sfin, a ^ (4 ^ (j - s)) ≤ a / (1 - a) := by
          have ha1 : a ≤ 1 := by linarith
          have h1 : ∑ s ∈ Sfin, a ^ (4 ^ (j - s)) ≤ ∑ s ∈ Sfin, a ^ (j - s + 1) := by
            refine Finset.sum_le_sum fun s _ ↦ ?_
            refine pow_le_pow_of_le_one ha_pos.le ha1 ?_
            have hk4 : ∀ m : ℕ, m + 1 ≤ 4 ^ m := fun m ↦ by
              induction m with
              | zero => norm_num
              | succ m ih => rw [pow_succ]; omega
            exact hk4 (j - s)
          have hmap : ∑ s ∈ Sfin, a ^ (j - s + 1) =
              ∑ k ∈ Finset.range (j - 1), a ^ (k + 1) := by
            refine Finset.sum_nbij' (fun s ↦ j - s) (fun k ↦ j - k) ?_ ?_ ?_ ?_ ?_
            · intro s hs; have hs' := Finset.mem_Icc.mp hs; exact Finset.mem_range.mpr (by omega)
            · intro k hk; have hk' := Finset.mem_range.mp hk; exact Finset.mem_Icc.mpr (by omega)
            · intro s hs; have hs' := Finset.mem_Icc.mp hs; omega
            · intro k hk; have hk' := Finset.mem_range.mp hk; omega
            · intro s _; rfl
          have hgeo : ∑ k ∈ Finset.range (j - 1), a ^ (k + 1) ≤ a / (1 - a) := by
            rw [show (fun k ↦ a ^ (k + 1)) = fun k ↦ a * a ^ k from funext fun k ↦ pow_succ' a k,
              ← Finset.mul_sum]
            have h1sub : 0 < 1 - a := by linarith
            have hmul_sum : (1 - a) * ∑ k ∈ Finset.range (j - 1), a ^ k = 1 - a ^ (j - 1) := by
              have := geom_sum_mul_neg a (j - 1)
              linarith
            have hsum_geo : ∑ k ∈ Finset.range (j - 1), a ^ k ≤ 1 / (1 - a) := by
              rw [le_div_iff₀ h1sub, mul_comm, hmul_sum]
              linarith [pow_nonneg ha_pos.le (j - 1)]
            calc a * ∑ k ∈ Finset.range (j - 1), a ^ k
                ≤ a * (1 / (1 - a)) := mul_le_mul_of_nonneg_left hsum_geo ha_pos.le
              _ = a / (1 - a) := by ring
          exact h1.trans (hmap ▸ hgeo)
        have ha_split : (M_j : ℝ) ^ 2 * (a / (1 - a)) ≤
            2 * Real.exp (-(N : ℝ) * sieveRateThreshold μ F α β C φ j ^ 2 / 2) := by
          have ha_half_exp : a =
              Real.exp (-(N : ℝ) * sieveRateThreshold μ F α β C φ j ^ 2 / 2) *
                Real.exp (-(N : ℝ) * sieveRateThreshold μ F α β C φ j ^ 2 / 2) := by
            dsimp only [a]; rw [← Real.exp_add]; congr 1; ring
          have hM_mul :
              (M_j : ℝ) ^ 2 * Real.exp (-(N : ℝ) * sieveRateThreshold μ F α β C φ j ^ 2 / 2) ≤ 1 :=
              by
            have hneg_exp : Real.exp (-(N : ℝ) * sieveRateThreshold μ F α β C φ j ^ 2 / 2) =
                (Real.exp ((N : ℝ) * sieveRateThreshold μ F α β C φ j ^ 2 / 2))⁻¹ := by
              rw [← Real.exp_neg]; congr 1; ring
            rw [hneg_exp, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
            exact hM_bound
          have ha_div : a / (1 - a) ≤ 2 * a := by
            rw [div_le_iff₀ (by linarith)]
            nlinarith [ha_pos, ha_one_sub]
          calc (M_j : ℝ) ^ 2 * (a / (1 - a))
              ≤ (M_j : ℝ) ^ 2 * (2 * a) := mul_le_mul_of_nonneg_left ha_div (by positivity)
            _ = 2 * ((M_j : ℝ) ^ 2 *
                  Real.exp (-(N : ℝ) * sieveRateThreshold μ F α β C φ j ^ 2 / 2)) *
                  Real.exp (-(N : ℝ) * sieveRateThreshold μ F α β C φ j ^ 2 / 2) := by
                rw [ha_half_exp]; ring
            _ ≤ 2 * 1 * Real.exp (-(N : ℝ) * sieveRateThreshold μ F α β C φ j ^ 2 / 2) := by
                gcongr
            _ = 2 * Real.exp (-(N : ℝ) * sieveRateThreshold μ F α β C φ j ^ 2 / 2) := by ring
        exact h2.trans
          (hstep_sum.trans ((mul_le_mul_of_nonneg_left hgeom_le (by positivity)).trans ha_split))
      refine ⟨E, hE_meas, hE_prob, fun x y hcorr hxE ↦ ?_⟩
      suffices hrec : ∀ s (hs1 : 1 ≤ s) (hsj : s ≤ j),
          l2Norm μ (sieveLevelDensity T N ε s hs1 (hsj.trans (hjJt.trans hJtM)) y - f) ≤
            l2Diam μ F / 2 ^ (s - 1) from
        hrec j hj1 le_rfl
      intro s; induction s with
      | zero => intro h0; omega
      | succ m ih =>
        intro hm1 hsj
        rcases eq_or_lt_of_le hm1 with heq | hm2
        · obtain rfl : m = 0 := by omega
          exact l2Norm_sub_levelNode_one_le hF T hf N ε y
        · have hm_pos : 1 ≤ m := by omega
          have hprev := ih hm_pos (Nat.le_of_succ_le hsj)
          by_contra! hgt
          have hm_mem : m + 1 ∈ Sfin := Finset.mem_Icc.mpr ⟨hm2, hsj⟩
          have hxEs := hEs_imp (m + 1) hm2 hsj x y hcorr hprev hgt
          have hnot : x ∈ if h : 2 ≤ m + 1 ∧ m + 1 ≤ j then Es (m + 1) h.1 h.2 else ∅ := by
            split_ifs with h
            · exact hxEs
            · exact (h ⟨hm2, hsj⟩).elim
          exact hxE (Set.mem_biUnion hm_mem hnot)

/-- Kernel/sample-level corollary of `sieve_level_concentration_clean_event`: for any clean
sample `X_clean` with law `iidDensityProduct μ f N` and `ε`-corrupted `X_obs`,
`P(d / 2^{j - 1} < ‖γ_j(X_obs) - f‖₂) ≤ 2 exp(-N τ_j² / 2) * 1_{j > 1}`. -/
theorem sieve_level_concentration {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure B} [IsProbabilityMeasure μ] {α β C φ ε : ℝ}
    (hα : 0 < α) (hαβ : α < β)
    (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C) (hφ1 : 1 < φ) (hφ32 : φ < 3 / 2)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β)
    {f₀ : B → ℝ} (hf₀ : f₀ ∈ F) (hstar : StarConvex ℝ f₀ F)
    {ν₁ : B → ℝ} {J_max : ℕ} (T : PrunedSieveTree μ F ν₁ (2 * (C + 1)) J_max)
    {N : ℕ} (hN : 1 ≤ N) {f : B → ℝ} (hf : f ∈ F) {J_tilde : ℕ} (hJt1 : 1 ≤ J_tilde)
    (hJtM : J_tilde ≤ J_max) (hcond : sieveCondProp μ F α β C φ N (4 * (C + 1)) J_tilde)
    (hdelta : corruptDeltaConst α β C φ * Real.sqrt ε ≤ sieveStepDelta μ F C J_tilde)
    {j : ℕ} (hj1 : 1 ≤ j) (hjJt : j ≤ J_tilde)
    {X_clean X_obs : Ω → Fin N → B} (hXc_meas : Measurable X_clean)
    (hXc_law : P.map X_clean = iidDensityProduct μ f N)
    (hcorrupt : ∀ᵐ ω ∂P, {i : Fin N | X_obs ω i ≠ X_clean ω i}.ncard ≤ Nat.floor (ε * N)) :
    P.real {ω | l2Diam μ F / 2 ^ (j - 1) <
        l2Norm μ (sieveLevelDensity T N ε j hj1 (hjJt.trans hJtM) (X_obs ω) - f)} ≤
      (if 1 < j then 2 * Real.exp (-(N : ℝ) * sieveRateThreshold μ F α β C φ j ^ 2 / 2)
      else 0) := by
  obtain ⟨E, hE_meas, hE_prob, hE_imp⟩ := sieve_level_concentration_clean_event hα hαβ hC hφ1 hφ32
    hε0 hε1 hF hf₀ hstar T hN hf hJt1 hJtM hcond hdelta hj1 hjJt
  have hsub_ae : ∀ᵐ ω ∂P,
      l2Diam μ F / 2 ^ (j - 1) <
        l2Norm μ (sieveLevelDensity T N ε j hj1 (hjJt.trans hJtM) (X_obs ω) - f) →
      X_clean ω ∈ E := by
    filter_upwards [hcorrupt] with ω hcorr hgt
    by_contra hxE
    exact hgt.not_ge (hE_imp (X_clean ω) (X_obs ω) hcorr hxE)
  have h1 : P.real {ω | l2Diam μ F / 2 ^ (j - 1) <
        l2Norm μ (sieveLevelDensity T N ε j hj1 (hjJt.trans hJtM) (X_obs ω) - f)} ≤
      P.real (X_clean ⁻¹' E) := by
    rw [Measure.real, Measure.real]
    exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub_ae)
  have h2 : P.real (X_clean ⁻¹' E) = (iidDensityProduct μ f N).real E := by
    rw [← hXc_law, Measure.real, Measure.real, Measure.map_apply hXc_meas hE_meas]
  exact (h1.trans_eq h2).trans hE_prob

end LevelConcentration

end Papers.arxiv_2501_10025
