module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejeet Maity, Aritra Mitra,
   "Adversarially-Robust TD Learning with Markovian Data: Finite-Time Rates and Fundamental
   Limits", arXiv:2502.04662 (v1), https://arxiv.org/abs/2502.04662v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.MinimaxLowerBound
public import PaperLib.Statistics.Robust.Contamination
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2502_04662.Model

/-!
# Information-Theoretic Minimax Lower Bound Under Huber-Contaminated Rewards

Tabular Huber-contaminated MRP observation model and minimax lower bound for policy evaluation
of Sreejeet Maity and Aritra Mitra, *Adversarially-Robust TD Learning with Markovian Data:
Finite-Time Rates and Fundamental Limits* (`Main.tex`,
`arXiv:2502.04662v1`).

## Main declarations

- `hardRewardScale`, `hardCleanProb`, `hardCleanMeasure1`, `hardCleanMeasure2`,
  `hardMeanReward1`, `hardMeanReward2`, `hardValue1`, `hardValue2`, `valueFunction_const`:
  hard clean laws, moments, and discounted values (in `Papers.arxiv_2502_04662`).
- `hardAttackMeasure1`, `hardAttackMeasure2`, `hardContaminatedMeasure`,
  `huberMixture_hardClean1_eq_hardClean2`, `abs_hardValue1_sub_hardValue2`: attacks, mixture
  indistinguishability, and value gap.
- `max_prob_rewardEstimator_error_gt_half`, `max_prob_valueEstimator_error_gt_half`,
  `max_prob_valueEstimator_error_ge_half`: two-point estimation error lower bounds.
- `TabularHuberMRP`, `minimaxLowerBoundConst`, `minimax_tabular_value_lower_bound`,
  `exists_minimax_tabular_value_lower_bound`, `minimax_reward_only_value_lower_bound`,
  `minimax_tabular_value_lower_bound_fin_two`: tuple model and minimax bound ($\tilde{c} = 1/8$).

## Source correspondence

- `\label{thm:lowerbnd}` (`Main.tex:392–398`): `TabularHuberMRP`, `TabularHuberMRP.meanReward`,
  `TabularHuberMRP.trueValue`, `TabularHuberMRP.contaminatedMeasure`,
  `TabularHuberMRP.tupleMeasure`, `TabularHuberMRP.sampleMeasure`, `minimaxLowerBoundConst`,
  `minimax_tabular_value_lower_bound`, `exists_minimax_tabular_value_lower_bound`,
  `minimax_reward_only_value_lower_bound`, `minimax_tabular_value_lower_bound_fin_two`.
- `\label{app:lowerbnd}`, `\label{eqn:vfuncs}`
  (`Main.tex:1045–1079`): `hardRewardScale`, `hardCleanProb`, `hardCleanMeasure1`,
  `hardCleanMeasure2`, `hardMeanReward1`, `hardMeanReward2`, `integral_hardCleanMeasure1`,
  `integral_hardCleanMeasure2`, `variance_hardCleanMeasure1_le`, `variance_hardCleanMeasure2_le`,
  `hardValue1`, `hardValue2`, `valueFunction_const`.
- `\label{eqn:Q1}`, `\label{eqn:Vdiff}` (`Main.tex:1080–1121`):
  `hardAttackMeasure1`, `hardAttackMeasure2`, `hardContaminatedMeasure`,
  `huberMixture_hardCleanMeasure1_eq`, `huberMixture_hardCleanMeasure2_eq`,
  `huberMixture_hardClean1_eq_hardClean2`,
  `hardContaminatedMeasure_mem_contaminationNeighborhood`, `abs_hardValue1_sub_hardValue2`.
- `\label{eqn:prob_bnd}`, `\label{eqn:prob_bnd2}` (`Main.tex:1123–1171`):
  `max_prob_rewardEstimator_error_gt_half`, `max_prob_valueEstimator_error_gt_half`,
  `max_prob_valueEstimator_error_ge_half`, `hardTabularHuberMRP1`, `hardTabularHuberMRP2`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2502_04662

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal BigOperators Matrix

/-! ### 1. Hard-Instance Clean Reward Distributions and Value Functions -/
section HardInstanceDistributions
/-- Support scale $a = \rho / \sqrt{\epsilon}$ of the two-point clean reward laws. -/
noncomputable def hardRewardScale (ρ ε : ℝ) : ℝ := ρ / Real.sqrt ε
/-- Nonzero-atom probability $p_\epsilon = \frac{\epsilon}{4(1 - \epsilon)}$ of the clean laws. -/
noncomputable def hardCleanProb (ε : ℝ) : ℝ := ε / (4 * (1 - ε))
/-- For $\epsilon \in [0, 1/2)$, $p_\epsilon \in [0, 1]$. -/
theorem hardCleanProb_mem_Icc {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) :
    hardCleanProb ε ∈ Set.Icc (0 : ℝ) 1 := by
  rw [Set.mem_Icc, hardCleanProb]; have h1 : 0 < 4 * (1 - ε) := by linarith
  exact ⟨div_nonneg hε0 h1.le, (div_le_one h1).mpr (by linarith)⟩
private noncomputable def twoPointZero (p a : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac a + ENNReal.ofReal (1 - p) • Measure.dirac 0
/-- Clean law $\mathcal{D}_1$ placing mass $p_\epsilon$ at $\rho/\sqrt{\epsilon}$ and $0$. -/
noncomputable def hardCleanMeasure1 (ρ ε : ℝ) : Measure ℝ :=
  twoPointZero (hardCleanProb ε) (hardRewardScale ρ ε)
/-- Clean law $\mathcal{D}_2$ placing mass $p_\epsilon$ at $-\rho/\sqrt{\epsilon}$ and $0$. -/
noncomputable def hardCleanMeasure2 (ρ ε : ℝ) : Measure ℝ :=
  twoPointZero (hardCleanProb ε) (-hardRewardScale ρ ε)
private lemma isProbabilityMeasure_twoPointZero {p a : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (twoPointZero p a) := ⟨by
  simp only [twoPointZero, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2), add_sub_cancel, ENNReal.ofReal_one]⟩
/-- `hardCleanMeasure1 ρ ε` is a probability measure for $\epsilon \in [0, 1/2)$. -/
theorem isProbabilityMeasure_hardCleanMeasure1 (ρ : ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) :
    IsProbabilityMeasure (hardCleanMeasure1 ρ ε) :=
  isProbabilityMeasure_twoPointZero (hardCleanProb_mem_Icc hε0 hε1)
/-- `hardCleanMeasure2 ρ ε` is a probability measure for $\epsilon \in [0, 1/2)$. -/
theorem isProbabilityMeasure_hardCleanMeasure2 (ρ : ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) :
    IsProbabilityMeasure (hardCleanMeasure2 ρ ε) :=
  isProbabilityMeasure_twoPointZero (hardCleanProb_mem_Icc hε0 hε1)
private lemma integrable_id_twoPointZero (p a : ℝ) : Integrable id (twoPointZero p a) :=
  ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
/-- Mean reward $R_1 = \frac{\rho \sqrt{\epsilon}}{4(1 - \epsilon)}$ of the first hard model. -/
noncomputable def hardMeanReward1 (ρ ε : ℝ) : ℝ := ρ * Real.sqrt ε / (4 * (1 - ε))
/-- Mean reward $R_2 = -R_1$ of the second hard model. -/
noncomputable def hardMeanReward2 (ρ ε : ℝ) : ℝ := -hardMeanReward1 ρ ε

private lemma integral_twoPointZero {p a : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (f : ℝ → ℝ)
    (hf : Measurable f) : ∫ x, f x ∂(twoPointZero p a) = p * f a + (1 - p) * f 0 := by
  rw [twoPointZero, integral_add_measure ((integrable_dirac (by simp)).smul_measure
      ENNReal.ofReal_ne_top) ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac' f a hf.stronglyMeasurable,
    integral_dirac' f 0 hf.stronglyMeasurable, ENNReal.toReal_ofReal hp.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2), smul_eq_mul, smul_eq_mul]

/-- The expected reward under $\mathcal{D}_1$ equals $R_1$ for $\epsilon \in [0, 1/2)$. -/
theorem integral_hardCleanMeasure1 (ρ : ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) :
    ∫ r, r ∂(hardCleanMeasure1 ρ ε) = hardMeanReward1 ρ ε := by
  rw [hardCleanMeasure1,
    integral_twoPointZero (hardCleanProb_mem_Icc hε0 hε1) (fun r ↦ r) measurable_id]
  simp only [mul_zero, add_zero, hardCleanProb, hardRewardScale, hardMeanReward1]
  rcases hε0.eq_or_lt with rfl | hε_pos
  · simp
  · field_simp [(Real.sqrt_pos.mpr hε_pos).ne', (show 4 * (1 - ε) ≠ 0 by linarith)]
    rw [mul_comm, Real.sq_sqrt hε0]

/-- The expected reward under $\mathcal{D}_2$ equals $R_2$ for $\epsilon \in [0, 1/2)$. -/
theorem integral_hardCleanMeasure2 (ρ : ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) :
    ∫ r, r ∂(hardCleanMeasure2 ρ ε) = hardMeanReward2 ρ ε := by
  have hp := hardCleanProb_mem_Icc hε0 hε1
  rw [hardCleanMeasure2, integral_twoPointZero hp (fun r ↦ r) measurable_id, hardMeanReward2,
    ← integral_hardCleanMeasure1 ρ hε0 hε1, hardCleanMeasure1,
    integral_twoPointZero hp (fun r ↦ r) measurable_id]; ring

private lemma variance_twoPoint_scale_le {a ρ ε : ℝ} (ha : a ^ 2 = (ρ / Real.sqrt ε) ^ 2)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) :
    variance id (twoPointZero (hardCleanProb ε) a) ≤ ρ ^ 2 := by
  have hp := hardCleanProb_mem_Icc hε0 hε1
  have : IsProbabilityMeasure (twoPointZero (hardCleanProb ε) a) :=
    isProbabilityMeasure_twoPointZero hp
  have hmem : MemLp id 2 (twoPointZero (hardCleanProb ε) a) :=
    MemLp.add_measure ((memLp_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((memLp_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
  rw [variance_eq_sub hmem]; simp only [Pi.pow_apply, id_eq]
  have hsq : ∫ r, r ^ 2 ∂(twoPointZero (hardCleanProb ε) a) ≤ ρ ^ 2 := by
    rw [integral_twoPointZero hp (fun r : ℝ ↦ r ^ 2) (measurable_id.pow_const 2), ha]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
      hardCleanProb]
    rcases hε0.eq_or_lt with rfl | hε_pos
    · simp [sq_nonneg ρ]
    · have h2 : 0 < 4 * (1 - ε) := by linarith
      rw [div_pow, Real.sq_sqrt hε0, show ε / (4 * (1 - ε)) * (ρ ^ 2 / ε) =
        ρ ^ 2 / (4 * (1 - ε)) by field_simp [hε_pos.ne', h2.ne'], div_le_iff₀ h2]
      nlinarith [sq_nonneg ρ]
  linarith [sq_nonneg (∫ r, r ∂(twoPointZero (hardCleanProb ε) a)), hsq]

/-- Variance bound $\mathrm{Var}_{\mathcal{D}_1}(r) \le \rho^2$ for $\epsilon \in [0, 1/2)$. -/
theorem variance_hardCleanMeasure1_le (ρ : ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) :
    variance id (hardCleanMeasure1 ρ ε) ≤ ρ ^ 2 := variance_twoPoint_scale_le rfl hε0 hε1
/-- Variance bound $\mathrm{Var}_{\mathcal{D}_2}(r) \le \rho^2$ for $\epsilon \in [0, 1/2)$. -/
theorem variance_hardCleanMeasure2_le (ρ : ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) :
    variance id (hardCleanMeasure2 ρ ε) ≤ ρ ^ 2 := variance_twoPoint_scale_le (neg_sq _) hε0 hε1
/-- Scalar value $V_1 = \frac{R_1}{1 - \gamma}$ of the first hard model. -/
noncomputable def hardValue1 (ρ ε γ : ℝ) : ℝ := hardMeanReward1 ρ ε / (1 - γ)
/-- Scalar value $V_2 = \frac{R_2}{1 - \gamma} = -V_1$ of the second hard model. -/
noncomputable def hardValue2 (ρ ε γ : ℝ) : ℝ := hardMeanReward2 ρ ε / (1 - γ)

private lemma iterExpectedReward_const {S : Type*} [Fintype S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (R₀ : ℝ) (t : ℕ) (s : S) :
    iterExpectedReward P (fun _ ↦ R₀) t s = R₀ := by
  induction t generalizing s with
  | zero => simp [iterExpectedReward_zero]
  | succ t ih => simp only [iterExpectedReward_succ, Matrix.mulVec, dotProduct, ih, ← sum_mul,
      hP.row_sum s, one_mul]

/-- Value identity `valueFunction P (fun _ ↦ R₀) γ s = R₀ / (1 - γ)` for $|\gamma| < 1$. -/
theorem valueFunction_const {S : Type*} [Fintype S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (R₀ : ℝ) {γ : ℝ} (hγ : |γ| < 1) (s : S) :
    valueFunction P (fun _ ↦ R₀) γ s = R₀ / (1 - γ) := by
  simp only [valueFunction_apply, iterExpectedReward_const hP R₀]
  rw [Summable.tsum_mul_right R₀ (summable_geometric_of_abs_lt_one hγ),
    tsum_geometric_of_abs_lt_one hγ, div_eq_inv_mul]
end HardInstanceDistributions

/-! ### 2. Adversarial Attack Distributions and Huber Mixture Indistinguishability -/
section AttackDistributions
private noncomputable def symmThreePoint (w₁ w₂ w₃ a : ℝ) : Measure ℝ :=
  ENNReal.ofReal w₁ • Measure.dirac (-a) + ENNReal.ofReal w₂ • Measure.dirac 0 +
    ENNReal.ofReal w₃ • Measure.dirac a
/-- Adversarial law $\mathcal{Q}_1$ with weights $(1/2, 1/4, 1/4)$ on $\{-a, 0, a\}$. -/
noncomputable def hardAttackMeasure1 (ρ ε : ℝ) : Measure ℝ :=
  symmThreePoint (1 / 2) (1 / 4) (1 / 4) (hardRewardScale ρ ε)
/-- Adversarial law $\mathcal{Q}_2$ with weights $(1/4, 1/4, 1/2)$ on $\{-a, 0, a\}$. -/
noncomputable def hardAttackMeasure2 (ρ ε : ℝ) : Measure ℝ :=
  symmThreePoint (1 / 4) (1 / 4) (1 / 2) (hardRewardScale ρ ε)
/-- Contaminated law with weights $(\epsilon/2, 1-\epsilon, \epsilon/2)$ on $\{-a, 0, a\}$. -/
noncomputable def hardContaminatedMeasure (ρ ε : ℝ) : Measure ℝ :=
  symmThreePoint (ε / 2) (1 - ε) (ε / 2) (hardRewardScale ρ ε)
private lemma isProbabilityMeasure_symmThreePoint {w₁ w₂ w₃ a : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hw₃ : 0 ≤ w₃) (hsum : w₁ + w₂ + w₃ = 1) :
    IsProbabilityMeasure (symmThreePoint w₁ w₂ w₃ a) := ⟨by
  simp only [symmThreePoint, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hw₁ hw₂, ← ENNReal.ofReal_add (add_nonneg hw₁ hw₂) hw₃, hsum,
    ENNReal.ofReal_one]⟩
/-- `hardAttackMeasure1 ρ ε` is a probability measure. -/
instance instIsProbabilityMeasureHardAttackMeasure1 (ρ ε : ℝ) :
    IsProbabilityMeasure (hardAttackMeasure1 ρ ε) :=
  isProbabilityMeasure_symmThreePoint (by norm_num) (by norm_num) (by norm_num) (by norm_num)
/-- `hardAttackMeasure2 ρ ε` is a probability measure. -/
instance instIsProbabilityMeasureHardAttackMeasure2 (ρ ε : ℝ) :
    IsProbabilityMeasure (hardAttackMeasure2 ρ ε) :=
  isProbabilityMeasure_symmThreePoint (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma huberMixture_twoPoint_threePoint (a : ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) :
    ENNReal.ofReal (1 - ε) • twoPointZero (hardCleanProb ε) a +
      ENNReal.ofReal ε • symmThreePoint (1 / 2) (1 / 4) (1 / 4) a =
      symmThreePoint (ε / 2) (1 - ε) (ε / 2) a := by
  have hp := hardCleanProb_mem_Icc hε0 hε1; have h1e : 0 ≤ 1 - ε := by linarith
  have hmul : (1 - ε) * hardCleanProb ε = ε / 4 := by
    rw [hardCleanProb]; field_simp [show 1 - ε ≠ 0 by linarith]
  ext B _; simp only [twoPointZero, symmThreePoint, add_apply, smul_apply, smul_eq_mul]
  have h0 : ENNReal.ofReal (1 - ε) * ENNReal.ofReal (1 - hardCleanProb ε) +
      ENNReal.ofReal ε * ENNReal.ofReal (1 / 4) = ENNReal.ofReal (1 - ε) := by
    rw [← ENNReal.ofReal_mul h1e, ← ENNReal.ofReal_mul hε0, ← ENNReal.ofReal_add
      (mul_nonneg h1e (sub_nonneg.mpr hp.2)) (by positivity)]; congr 1; linarith
  have h1 : ENNReal.ofReal (1 - ε) * ENNReal.ofReal (hardCleanProb ε) +
      ENNReal.ofReal ε * ENNReal.ofReal (1 / 4) = ENNReal.ofReal (ε / 2) := by
    rw [← ENNReal.ofReal_mul h1e, ← ENNReal.ofReal_mul hε0, ← ENNReal.ofReal_add
      (mul_nonneg h1e hp.1) (by positivity)]; congr 1; linarith
  have h2 : ENNReal.ofReal ε * ENNReal.ofReal (1 / 2) = ENNReal.ofReal (ε / 2) := by
    rw [← ENNReal.ofReal_mul hε0]; congr 1; ring
  conv_rhs => lhs; rw [← h2, ← h0]
  conv_rhs => rhs; rw [← h1]
  ring

/-- Huber mixture $(1 - \epsilon)\mathcal{D}_1 + \epsilon \mathcal{Q}_1$ equals
`hardContaminatedMeasure ρ ε`. -/
theorem huberMixture_hardCleanMeasure1_eq (ρ : ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) :
    ENNReal.ofReal (1 - ε) • hardCleanMeasure1 ρ ε +
      ENNReal.ofReal ε • hardAttackMeasure1 ρ ε = hardContaminatedMeasure ρ ε :=
  huberMixture_twoPoint_threePoint (hardRewardScale ρ ε) hε0 hε1
/-- Huber mixture $(1 - \epsilon)\mathcal{D}_2 + \epsilon \mathcal{Q}_2$ equals
`hardContaminatedMeasure ρ ε`. -/
theorem huberMixture_hardCleanMeasure2_eq (ρ : ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) :
    ENNReal.ofReal (1 - ε) • hardCleanMeasure2 ρ ε +
      ENNReal.ofReal ε • hardAttackMeasure2 ρ ε = hardContaminatedMeasure ρ ε := by
  have hQ : symmThreePoint (1 / 4) (1 / 4) (1 / 2) (hardRewardScale ρ ε) =
      symmThreePoint (1 / 2) (1 / 4) (1 / 4) (-hardRewardScale ρ ε) := by
    simp only [symmThreePoint, neg_neg]; ac_rfl
  have hC : symmThreePoint (ε / 2) (1 - ε) (ε / 2) (-hardRewardScale ρ ε) =
      symmThreePoint (ε / 2) (1 - ε) (ε / 2) (hardRewardScale ρ ε) := by
    simp only [symmThreePoint, neg_neg]; ac_rfl
  simpa only [hardCleanMeasure2, hardAttackMeasure2, hardContaminatedMeasure, hQ, ← hC] using
    huberMixture_twoPoint_threePoint (-hardRewardScale ρ ε) hε0 hε1

/-- Exact indistinguishability of the two hard-instance Huber contaminated reward laws. -/
theorem huberMixture_hardClean1_eq_hardClean2 (ρ : ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) :
    ENNReal.ofReal (1 - ε) • hardCleanMeasure1 ρ ε +
      ENNReal.ofReal ε • hardAttackMeasure1 ρ ε =
    ENNReal.ofReal (1 - ε) • hardCleanMeasure2 ρ ε +
      ENNReal.ofReal ε • hardAttackMeasure2 ρ ε := by
  rw [huberMixture_hardCleanMeasure1_eq ρ hε0 hε1, huberMixture_hardCleanMeasure2_eq ρ hε0 hε1]

/-- Both hard clean laws contain `hardContaminatedMeasure ρ ε` in `contaminationNeighborhood`. -/
theorem hardContaminatedMeasure_mem_contaminationNeighborhood (ρ : ℝ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) :
    hardContaminatedMeasure ρ ε ∈ contaminationNeighborhood ε (hardCleanMeasure1 ρ ε) ∧
      hardContaminatedMeasure ρ ε ∈ contaminationNeighborhood ε (hardCleanMeasure2 ρ ε) := by
  have hprob : IsProbabilityMeasure (hardContaminatedMeasure ρ ε) :=
    isProbabilityMeasure_symmThreePoint (by linarith) (by linarith) (by linarith) (by ring)
  exact ⟨mem_contaminationNeighborhood_iff.mpr ⟨hprob, _, inferInstance,
    (huberMixture_hardCleanMeasure1_eq ρ hε0 hε1).symm⟩, mem_contaminationNeighborhood_iff.mpr
    ⟨hprob, _, inferInstance, (huberMixture_hardCleanMeasure2_eq ρ hε0 hε1).symm⟩⟩

/-- Value separation $|V_1 - V_2| = \frac{\rho \sqrt{\epsilon}}{2(1 - \epsilon)(1 - \gamma)}
\ge \frac{\rho \sqrt{\epsilon}}{2(1 - \gamma)}$. -/
theorem abs_hardValue1_sub_hardValue2 {ρ : ℝ} (hρ : 0 ≤ ρ) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε < 1 / 2) {γ : ℝ} (hγ1 : γ < 1) :
    |hardValue1 ρ ε γ - hardValue2 ρ ε γ| = ρ * Real.sqrt ε / (2 * (1 - ε) * (1 - γ)) ∧
    ρ * Real.sqrt ε / (2 * (1 - γ)) ≤ |hardValue1 ρ ε γ - hardValue2 ρ ε γ| := by
  have habs : |hardValue1 ρ ε γ - hardValue2 ρ ε γ| =
      ρ * Real.sqrt ε / (2 * (1 - ε) * (1 - γ)) := by
    rw [show hardValue1 ρ ε γ - hardValue2 ρ ε γ =
      ρ * Real.sqrt ε / (2 * (1 - ε) * (1 - γ)) by
        rw [hardValue1, hardValue2, hardMeanReward2, hardMeanReward1]
        field_simp [show 1 - ε ≠ 0 by linarith, (sub_pos.mpr hγ1).ne']; ring,
      abs_of_nonneg (div_nonneg (by positivity) (by nlinarith [sub_pos.mpr hγ1]))]
  refine ⟨habs, ?_⟩
  rw [habs, div_le_div_iff₀ (by nlinarith [sub_pos.mpr hγ1]) (by nlinarith [sub_pos.mpr hγ1])]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sub_pos.mpr hγ1]) (by positivity)
end AttackDistributions

/-! ### 3. Two-Point Estimator Error Lower Bounds -/
section EstimatorLowerBounds
/-- Any measurable mean estimator errs by $> \frac{\rho \sqrt{\epsilon}}{8}$ with probability
$\ge 1/2$ on $R_1$ or $R_2$. -/
theorem max_prob_rewardEstimator_error_gt_half {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {ρ : ℝ} (hρ : 0 < ρ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (rHat : Ω → ℝ) (hrHat : Measurable rHat) :
    (1 / 2 : ℝ) ≤
      max (P.real {ω | ρ * Real.sqrt ε / 8 < |rHat ω - hardMeanReward1 ρ ε|})
          (P.real {ω | ρ * Real.sqrt ε / 8 < |rHat ω - hardMeanReward2 ρ ε|}) := by
  let A₁ : Set Ω := {ω | ρ * Real.sqrt ε / 8 < |rHat ω - hardMeanReward1 ρ ε|}
  let A₂ : Set Ω := {ω | ρ * Real.sqrt ε / 8 < |rHat ω - hardMeanReward2 ρ ε|}
  have hA₁ : MeasurableSet A₁ :=
    measurableSet_lt measurable_const (hrHat.sub measurable_const).norm
  have hsub : A₁ᶜ ⊆ A₂ := fun ω hω ↦ by
    simp only [A₁, A₂, mem_compl_iff, mem_ofPred_eq, not_lt] at hω ⊢
    have h1e : 0 < 1 - ε := by linarith
    have hnum : 0 < ρ * Real.sqrt ε := mul_pos hρ (Real.sqrt_pos.mpr hε0)
    have hB : ρ * Real.sqrt ε / 4 < 2 * hardMeanReward1 ρ ε := by
      rw [hardMeanReward1, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have htri := abs_sub_le (hardMeanReward1 ρ ε) (rHat ω) (-hardMeanReward1 ρ ε)
    rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by rw [hardMeanReward1]; positivity),
      abs_sub_comm (hardMeanReward1 ρ ε) (rHat ω), ← hardMeanReward2] at htri; linarith
  linarith [probReal_compl_eq_one_sub (μ := P) hA₁, measureReal_mono (μ := P) hsub,
    le_max_left (P.real A₁) (P.real A₂), le_max_right (P.real A₁) (P.real A₂)]

/-- Any measurable scalar value estimator errs by $> \frac{\rho \sqrt{\epsilon}}{8(1 - \gamma)}$
with probability $\ge 1/2$ on $V_1$ or $V_2$. -/
theorem max_prob_valueEstimator_error_gt_half {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {ρ : ℝ} (hρ : 0 < ρ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {γ : ℝ} (hγ1 : γ < 1) (vHat : Ω → ℝ) (hvHat : Measurable vHat) :
    (1 / 2 : ℝ) ≤
      max (P.real {ω | ρ * Real.sqrt ε / (8 * (1 - γ)) < |vHat ω - hardValue1 ρ ε γ|})
          (P.real {ω | ρ * Real.sqrt ε / (8 * (1 - γ)) < |vHat ω - hardValue2 ρ ε γ|}) := by
  have h1g : 0 < 1 - γ := sub_pos.mpr hγ1
  have hset (R : ℝ) : {ω | ρ * Real.sqrt ε / 8 < |(1 - γ) * vHat ω - R|} =
      {ω | ρ * Real.sqrt ε / (8 * (1 - γ)) < |vHat ω - R / (1 - γ)|} := by
    ext ω; simp only [mem_ofPred_eq]
    rw [show (1 - γ) * vHat ω - R = (1 - γ) * (vHat ω - R / (1 - γ)) by field_simp [h1g.ne'],
      abs_mul, abs_of_pos h1g, div_mul_eq_div_div, div_lt_iff₀ h1g, mul_comm (1 - γ)]
  simpa only [hset (hardMeanReward1 ρ ε), hset (hardMeanReward2 ρ ε), hardValue1,
      hardValue2] using
    max_prob_rewardEstimator_error_gt_half P hρ hε0 hε1 (fun ω ↦ (1 - γ) * vHat ω)
      (measurable_const.mul hvHat)

/-- Non-strict two-point value estimation lower bound for $\rho \ge 0$, $\epsilon \in [0, 1/2)$,
and $\gamma < 1$. -/
theorem max_prob_valueEstimator_error_ge_half {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {ρ : ℝ} (hρ : 0 ≤ ρ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2)
    {γ : ℝ} (hγ1 : γ < 1) (vHat : Ω → ℝ) (hvHat : Measurable vHat) :
    (1 / 2 : ℝ) ≤
      max (P.real {ω | ρ * Real.sqrt ε / (8 * (1 - γ)) ≤ |vHat ω - hardValue1 ρ ε γ|})
          (P.real {ω | ρ * Real.sqrt ε / (8 * (1 - γ)) ≤ |vHat ω - hardValue2 ρ ε γ|}) := by
  have h1g : 0 < 1 - γ := sub_pos.mpr hγ1
  have hsep : 2 * (ρ * Real.sqrt ε / (8 * (1 - γ))) ≤
      dist (hardValue1 ρ ε γ) (hardValue2 ρ ε γ) := by
    rw [Real.dist_eq]; have hV := (abs_hardValue1_sub_hardValue2 hρ hε0 hε1 hγ1).2
    have hnn : 0 ≤ ρ * Real.sqrt ε / (2 * (1 - γ)) := by positivity
    linarith [show 2 * (ρ * Real.sqrt ε / (8 * (1 - γ))) =
      (1 / 2 : ℝ) * (ρ * Real.sqrt ε / (2 * (1 - γ))) by field_simp [h1g.ne']; ring]
  simpa only [probTvDist_self, sub_zero, Real.dist_eq] using
    two_hypotheses_tv_lower_bound P P hsep vHat
      (measurableSet_le measurable_const (hvHat.dist measurable_const))

/-- Universal constant $\tilde{c} = 1 / 8$ in the minimax policy-evaluation lower bound. -/
noncomputable def minimaxLowerBoundConst : ℝ := 1 / 8
/-- Strict positivity $\tilde{c} > 0$ of `minimaxLowerBoundConst`. -/
theorem minimaxLowerBoundConst_pos : 0 < minimaxLowerBoundConst := by
  norm_num [minimaxLowerBoundConst]
end EstimatorLowerBounds

/-! ### 4. Tabular Huber-Contaminated MRPs and Fundamental Minimax Lower Bound -/

/-- A tabular Huber-contaminated Markov reward process on finite `S` with corruption `ε`,
clean reward standard-deviation bound `ρ`, and discount factor `γ`. -/
structure TabularHuberMRP (S : Type*) [Fintype S] (ε ρ γ : ℝ) where
  /-- Policy transition matrix $P_\mu \in \mathbb{R}^{S \times S}$. -/
  P : Matrix S S ℝ
  /-- Row-stochasticity of `P`. -/
  isStoch : IsStochasticMatrix P
  /-- Stationary state distribution $\pi : S \to \mathbb{R}$. -/
  π : S → ℝ
  /-- Nonnegativity and unit-sum property of `π`. -/
  isProbStat : IsProbDist π
  /-- Stationarity $\pi P_\mu = \pi$. -/
  isStat : IsStationaryMeasure P π
  /-- Clean reward law $\mathcal{D}_\mu(\cdot \mid s)$ at each `s`. -/
  cleanMeasure : S → Measure ℝ
  /-- Each `cleanMeasure s` is a probability measure. -/
  isProbClean : ∀ s, IsProbabilityMeasure (cleanMeasure s)
  /-- Integrability of clean rewards at every `s`. -/
  integrable_clean : ∀ s, Integrable id (cleanMeasure s)
  /-- Adversarial reward law $\mathcal{Q}(\cdot \mid s)$ at each `s`. -/
  attackMeasure : S → Measure ℝ
  /-- Each `attackMeasure s` is a probability measure. -/
  isProbAttack : ∀ s, IsProbabilityMeasure (attackMeasure s)
  /-- Variance bound $\mathrm{Var}_{\mathcal{D}_\mu(\cdot \mid s)}(r) \le \rho^2$. -/
  variance_clean_le : ∀ s, variance id (cleanMeasure s) ≤ ρ ^ 2

section TabularAPI
variable {S : Type*} [Fintype S] {ε ρ γ : ℝ}

/-- Expected clean reward $R_\mu(s) = \int r\,\mathrm{d}\mathcal{D}_\mu(r \mid s)$ at `s`. -/
noncomputable def TabularHuberMRP.meanReward (M : TabularHuberMRP S ε ρ γ) (s : S) : ℝ :=
  ∫ r, r ∂(M.cleanMeasure s)
@[simp, grind =] lemma TabularHuberMRP.meanReward_apply (M : TabularHuberMRP S ε ρ γ) (s : S) :
    M.meanReward s = ∫ r, r ∂(M.cleanMeasure s) := by rfl
/-- True discounted value vector $V_\mu \in \mathrm{EuclideanSpace}\,\mathbb{R}\,S$ of `M`. -/
noncomputable def TabularHuberMRP.trueValue (M : TabularHuberMRP S ε ρ γ) : EuclideanSpace ℝ S :=
  WithLp.toLp 2 (valueFunction M.P M.meanReward γ)
@[simp, grind =] lemma TabularHuberMRP.trueValue_apply (M : TabularHuberMRP S ε ρ γ) (s : S) :
    M.trueValue s = valueFunction M.P M.meanReward γ s := by rfl
/-- Contaminated law $(1-\epsilon)\mathcal{D}_\mu(\cdot\mid s) +
\epsilon\mathcal{Q}(\cdot\mid s)$ at `s`. -/
noncomputable def TabularHuberMRP.contaminatedMeasure (M : TabularHuberMRP S ε ρ γ) (s : S) :
    Measure ℝ :=
  ENNReal.ofReal (1 - ε) • M.cleanMeasure s + ENNReal.ofReal ε • M.attackMeasure s
@[simp, grind =] lemma TabularHuberMRP.contaminatedMeasure_apply (M : TabularHuberMRP S ε ρ γ)
    (s : S) : M.contaminatedMeasure s =
      ENNReal.ofReal (1 - ε) • M.cleanMeasure s + ENNReal.ofReal ε • M.attackMeasure s := by rfl

/-- For $\epsilon \in [0, 1]$, `M.contaminatedMeasure s` is a probability measure at every `s`. -/
theorem TabularHuberMRP.isProbabilityMeasure_contaminatedMeasure (M : TabularHuberMRP S ε ρ γ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (s : S) : IsProbabilityMeasure (M.contaminatedMeasure s) := ⟨by
  have := M.isProbClean s; have := M.isProbAttack s
  simp only [TabularHuberMRP.contaminatedMeasure_apply, add_apply, smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hε1) hε0, sub_add_cancel, ENNReal.ofReal_one]⟩

/-- Tuple observation law of $\tilde{X}_t = (s_t, s_{t+1}, \tilde{r}_t)$ on `S × S × ℝ`. -/
noncomputable def TabularHuberMRP.tupleMeasure [MeasurableSpace S]
    (M : TabularHuberMRP S ε ρ γ) : Measure (S × S × ℝ) :=
  ∑ s : S, ∑ s' : S,
    ENNReal.ofReal (M.π s * M.P s s') • (M.contaminatedMeasure s).map (fun r ↦ (s, s', r))

private lemma measure_sum_apply {α ι : Type*} [MeasurableSpace α] (u : Finset ι)
    (μ : ι → Measure α) (A : Set α) : (∑ i ∈ u, μ i) A = ∑ i ∈ u, μ i A := by
  classical
  induction u using Finset.induction_on with
  | empty => simp | insert _ _ hi ih => simp [Finset.sum_insert hi, add_apply, ih]

private lemma tupleMeasure_apply [MeasurableSpace S] (M : TabularHuberMRP S ε ρ γ)
    {A : Set (S × S × ℝ)} (hA : MeasurableSet A) : M.tupleMeasure A =
      ∑ s : S, ∑ s' : S, ENNReal.ofReal (M.π s * M.P s s') *
        M.contaminatedMeasure s ((fun r ↦ (s, s', r)) ⁻¹' A) := by
  rw [TabularHuberMRP.tupleMeasure, measure_sum_apply]
  refine sum_congr rfl fun s _ ↦ (measure_sum_apply _ _ A).trans (sum_congr rfl fun s' _ ↦ ?_)
  have hemb : Measurable (fun r : ℝ ↦ (s, s', r)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  rw [smul_apply, smul_eq_mul, Measure.map_apply hemb hA]

/-- Stationarity of the next-state marginal of `M.tupleMeasure` for $\epsilon \in [0, 1]$. -/
theorem TabularHuberMRP.tupleMeasure_map_snd_fst_singleton [MeasurableSpace S]
    [MeasurableSingletonClass S] (M : TabularHuberMRP S ε ρ γ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (s' : S) :
    (M.tupleMeasure.map (fun x : S × S × ℝ ↦ x.2.1)) {s'} = ENNReal.ofReal (M.π s') := by
  classical
  have hsnd : Measurable (fun x : S × S × ℝ ↦ x.2.1) := measurable_fst.comp measurable_snd
  rw [Measure.map_apply hsnd (measurableSet_singleton s'),
    tupleMeasure_apply M (hsnd (measurableSet_singleton s'))]
  have hrow (u : S) : (∑ u' : S, ENNReal.ofReal (M.π u * M.P u u') * M.contaminatedMeasure u
      ((fun r ↦ (u, u', r)) ⁻¹' ((fun x : S × S × ℝ ↦ x.2.1) ⁻¹' {s'}))) =
      ENNReal.ofReal (M.π u * M.P u s') := by
    have := M.isProbabilityMeasure_contaminatedMeasure hε0 hε1 u
    have hpre (u' : S) : ((fun r : ℝ ↦ (u, u', r)) ⁻¹'
        ((fun x : S × S × ℝ ↦ x.2.1) ⁻¹' {s'})) = if u' = s' then Set.univ else ∅ := by ext; simp
    simp only [hpre, apply_ite (M.contaminatedMeasure u), measure_univ, measure_empty, mul_ite,
      mul_one, mul_zero, sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [hrow, ← ENNReal.ofReal_sum_of_nonneg fun u _ ↦
    mul_nonneg (M.isProbStat.nonneg u) (M.isStoch.nonneg u s')]
  simpa [Matrix.vecMul, dotProduct] using congrArg ENNReal.ofReal (congrFun M.isStat s')

/-- For $\epsilon \in [0, 1]$, `M.tupleMeasure` is a probability measure on `S × S × ℝ`. -/
theorem TabularHuberMRP.isProbabilityMeasure_tupleMeasure [MeasurableSpace S]
    (M : TabularHuberMRP S ε ρ γ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsProbabilityMeasure M.tupleMeasure := ⟨by
  rw [tupleMeasure_apply M MeasurableSet.univ]
  have hrow (s : S) : (∑ s' : S, ENNReal.ofReal (M.π s * M.P s s') *
      M.contaminatedMeasure s ((fun r ↦ (s, s', r)) ⁻¹' Set.univ)) = ENNReal.ofReal (M.π s) := by
    have := M.isProbabilityMeasure_contaminatedMeasure hε0 hε1 s
    simp_rw [preimage_univ, measure_univ, mul_one, ← ENNReal.ofReal_sum_of_nonneg fun s' _ ↦
      mul_nonneg (M.isProbStat.nonneg s) (M.isStoch.nonneg s s'), ← mul_sum, M.isStoch.row_sum s,
      mul_one]
  simp_rw [hrow, ← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ M.isProbStat.nonneg s,
    M.isProbStat.sum_eq_one, ENNReal.ofReal_one]⟩

/-- Product observation law of $T$ independent tuple samples in `Fin T → S × S × ℝ`. -/
noncomputable def TabularHuberMRP.sampleMeasure [MeasurableSpace S]
    (M : TabularHuberMRP S ε ρ γ) (T : ℕ) : Measure (Fin T → S × S × ℝ) :=
  Measure.pi fun _ : Fin T ↦ M.tupleMeasure
/-- For $\epsilon \in [0, 1]$, `M.sampleMeasure T` is a probability measure for every `T : ℕ`. -/
theorem TabularHuberMRP.isProbabilityMeasure_sampleMeasure [MeasurableSpace S]
    (M : TabularHuberMRP S ε ρ γ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (T : ℕ) :
    IsProbabilityMeasure (M.sampleMeasure T) := by
  have := M.isProbabilityMeasure_tupleMeasure hε0 hε1
  rw [TabularHuberMRP.sampleMeasure]; infer_instance

/-- Boundedness above (by $1$) of estimation error probabilities for $\epsilon \in [0, 1]$. -/
theorem bddAbove_tabularErrorProb [MeasurableSpace S] {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (ρ γ τ : ℝ) (T : ℕ) (vHat : (Fin T → S × S × ℝ) → EuclideanSpace ℝ S) :
    BddAbove (Set.range fun M : TabularHuberMRP S ε ρ γ ↦
      (M.sampleMeasure T).real {x | τ ≤ ‖vHat x - M.trueValue‖}) :=
  ⟨1, by
    rintro _ ⟨M, rfl⟩
    have := M.isProbabilityMeasure_sampleMeasure hε0 hε1 T; exact measureReal_le_one⟩
end TabularAPI

/-- Nonemptiness of the class of measurable $T$-sample tabular value-function estimators. -/
theorem nonempty_measurable_tabularEstimator {S : Type*} [MeasurableSpace S] (T : ℕ) :
    Nonempty {vHat : (Fin T → S × S × ℝ) → EuclideanSpace ℝ S // Measurable vHat} :=
  ⟨⟨fun _ ↦ 0, measurable_const⟩⟩

section HardTabularInstances
variable {S : Type*} [Fintype S] [Nonempty S]

private noncomputable def constTabularHuberMRP {ε ρ γ : ℝ} (D Q : Measure ℝ)
    (hD : IsProbabilityMeasure D) (hint : Integrable id D) (hQ : IsProbabilityMeasure Q)
    (hvar : variance id D ≤ ρ ^ 2) : TabularHuberMRP S ε ρ γ where
  P := Matrix.of fun _ _ ↦ 1 / (Fintype.card S : ℝ)
  isStoch := ⟨fun _ _ ↦ by simp only [Matrix.of_apply]; positivity, fun _ ↦ by simp⟩
  π := fun _ ↦ 1 / (Fintype.card S : ℝ)
  isProbStat := ⟨fun _ ↦ by positivity, by simp⟩
  isStat := by ext; simp [Matrix.vecMul, dotProduct]
  cleanMeasure := fun _ ↦ D; isProbClean := fun _ ↦ hD; integrable_clean := fun _ ↦ hint
  attackMeasure := fun _ ↦ Q; isProbAttack := fun _ ↦ hQ; variance_clean_le := fun _ ↦ hvar

/-- First hard tabular MRP on nonempty `S` with clean law $\mathcal{D}_1$ and $\mathcal{Q}_1$. -/
noncomputable def hardTabularHuberMRP1 {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) (ρ γ : ℝ) :
    TabularHuberMRP S ε ρ γ :=
  constTabularHuberMRP (hardCleanMeasure1 ρ ε) (hardAttackMeasure1 ρ ε)
    (isProbabilityMeasure_hardCleanMeasure1 ρ hε0 hε1)
    (integrable_id_twoPointZero _ _) inferInstance (variance_hardCleanMeasure1_le ρ hε0 hε1)
/-- Second hard tabular MRP on nonempty `S` with clean law $\mathcal{D}_2$ and $\mathcal{Q}_2$. -/
noncomputable def hardTabularHuberMRP2 {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) (ρ γ : ℝ) :
    TabularHuberMRP S ε ρ γ :=
  constTabularHuberMRP (hardCleanMeasure2 ρ ε) (hardAttackMeasure2 ρ ε)
    (isProbabilityMeasure_hardCleanMeasure2 ρ hε0 hε1)
    (integrable_id_twoPointZero _ _) inferInstance (variance_hardCleanMeasure2_le ρ hε0 hε1)

/-- The two hard-instance tabular MRPs induce identical $T$-sample tuple observation laws. -/
theorem hardTabularHuberMRP1_sampleMeasure_eq [MeasurableSpace S] {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε < 1 / 2) (ρ γ : ℝ) (T : ℕ) :
    (hardTabularHuberMRP1 (S := S) hε0 hε1 ρ γ).sampleMeasure T =
      (hardTabularHuberMRP2 (S := S) hε0 hε1 ρ γ).sampleMeasure T := by
  simp only [TabularHuberMRP.sampleMeasure, TabularHuberMRP.tupleMeasure,
    TabularHuberMRP.contaminatedMeasure, hardTabularHuberMRP1, hardTabularHuberMRP2,
    constTabularHuberMRP, huberMixture_hardClean1_eq_hardClean2 ρ hε0 hε1]

/-- For $|\gamma| < 1$, `(hardTabularHuberMRP1 hε0 hε1 ρ γ).trueValue s = hardValue1 ρ ε γ`. -/
theorem hardTabularHuberMRP1_trueValue_apply {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) (ρ : ℝ)
    {γ : ℝ} (hγ : |γ| < 1) (s : S) :
    (hardTabularHuberMRP1 (S := S) hε0 hε1 ρ γ).trueValue s = hardValue1 ρ ε γ := by
  rw [TabularHuberMRP.trueValue_apply,
    show (hardTabularHuberMRP1 (S := S) hε0 hε1 ρ γ).meanReward = fun _ ↦ hardMeanReward1 ρ ε from
      funext fun _ ↦ integral_hardCleanMeasure1 ρ hε0 hε1,
    valueFunction_const (hardTabularHuberMRP1 (S := S) hε0 hε1 ρ γ).isStoch _ hγ, hardValue1]
/-- For $|\gamma| < 1$, `(hardTabularHuberMRP2 hε0 hε1 ρ γ).trueValue s = hardValue2 ρ ε γ`. -/
theorem hardTabularHuberMRP2_trueValue_apply {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) (ρ : ℝ)
    {γ : ℝ} (hγ : |γ| < 1) (s : S) :
    (hardTabularHuberMRP2 (S := S) hε0 hε1 ρ γ).trueValue s = hardValue2 ρ ε γ := by
  rw [TabularHuberMRP.trueValue_apply,
    show (hardTabularHuberMRP2 (S := S) hε0 hε1 ρ γ).meanReward = fun _ ↦ hardMeanReward2 ρ ε from
      funext fun _ ↦ integral_hardCleanMeasure2 ρ hε0 hε1,
    valueFunction_const (hardTabularHuberMRP2 (S := S) hε0 hε1 ρ γ).isStoch _ hγ, hardValue2]

/-- Euclidean separation $\|V^{(1)} - V^{(2)}\|_2 = \sqrt{|S|}\,|V_1 - V_2|$ for $|\gamma|<1$. -/
theorem norm_hardTabularHuberMRP1_trueValue_sub {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) (ρ : ℝ)
    {γ : ℝ} (hγ : |γ| < 1) :
    ‖(hardTabularHuberMRP1 (S := S) hε0 hε1 ρ γ).trueValue -
        (hardTabularHuberMRP2 (S := S) hε0 hε1 ρ γ).trueValue‖ =
      Real.sqrt (Fintype.card S : ℝ) * |hardValue1 ρ ε γ - hardValue2 ρ ε γ| := by
  rw [PiLp.norm_eq_of_L2]
  simp_rw [PiLp.sub_apply, hardTabularHuberMRP1_trueValue_apply hε0 hε1 ρ hγ,
    hardTabularHuberMRP2_trueValue_apply hε0 hε1 ρ hγ, Real.norm_eq_abs, sum_const, card_univ,
    nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (abs_nonneg _)]

/-- Nonemptiness of `TabularHuberMRP S ε ρ γ` on nonempty `S` for $\epsilon \in [0, 1/2)$. -/
theorem nonempty_tabularHuberMRP {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) (ρ γ : ℝ) :
    Nonempty (TabularHuberMRP S ε ρ γ) := ⟨hardTabularHuberMRP1 hε0 hε1 ρ γ⟩

/-- Boundedness below (by $0$) of worst-case risk across measurable tabular estimators. -/
theorem bddBelow_sup_tabularErrorProb [MeasurableSpace S] {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2)
    (ρ γ τ : ℝ) (T : ℕ) :
    BddBelow (Set.range
      fun vHat : {f : (Fin T → S × S × ℝ) → EuclideanSpace ℝ S // Measurable f} ↦
        ⨆ M : TabularHuberMRP S ε ρ γ,
          (M.sampleMeasure T).real {x | τ ≤ ‖vHat.1 x - M.trueValue‖}) := by
  refine ⟨0, ?_⟩; rintro _ ⟨vHat, rfl⟩
  exact measureReal_nonneg.trans
    (le_ciSup (bddAbove_tabularErrorProb (S := S) hε0 (by linarith) ρ γ τ T vHat.1)
      (hardTabularHuberMRP1 hε0 hε1 ρ γ))

private lemma le_ciInf_ciSup_of_coord {Ω : Type*} [MeasurableSpace Ω] {ρ : ℝ} (hρ : 0 ≤ ρ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (law : TabularHuberMRP S ε ρ γ → Measure Ω) (hlaw : ∀ M, IsProbabilityMeasure (law M))
    (heq : law (hardTabularHuberMRP1 hε0 hε1 ρ γ) = law (hardTabularHuberMRP2 hε0 hε1 ρ γ)) :
    (1 / 2 : ℝ) ≤ ⨅ vHat : {f : Ω → EuclideanSpace ℝ S // Measurable f},
      ⨆ M : TabularHuberMRP S ε ρ γ, (law M).real
        {x | minimaxLowerBoundConst * ρ * Real.sqrt ε / (1 - γ) ≤ ‖vHat.1 x - M.trueValue‖} := by
  have : Nonempty {f : Ω → EuclideanSpace ℝ S // Measurable f} := ⟨⟨fun _ ↦ 0, measurable_const⟩⟩
  have hγ_abs : |γ| < 1 := by rwa [abs_of_nonneg hγ0]
  let M₁ := hardTabularHuberMRP1 (S := S) hε0 hε1 ρ γ
  let M₂ := hardTabularHuberMRP2 (S := S) hε0 hε1 ρ γ
  have := hlaw M₁; let s₀ : S := Classical.arbitrary S; refine le_ciInf fun vHat ↦ ?_
  have hbdd : BddAbove (Set.range fun M : TabularHuberMRP S ε ρ γ ↦ (law M).real
      {x | minimaxLowerBoundConst * ρ * Real.sqrt ε / (1 - γ) ≤ ‖vHat.1 x - M.trueValue‖}) :=
    ⟨1, by rintro _ ⟨M, rfl⟩; have := hlaw M; exact measureReal_le_one⟩
  have hv0 : Measurable (fun x : Ω ↦ vHat.1 x s₀) :=
    ((measurable_pi_apply s₀).comp (WithLp.measurable_ofLp 2 (S → ℝ))).comp vHat.2
  have hsub (M : TabularHuberMRP S ε ρ γ) (V : ℝ) (hM : M.trueValue s₀ = V) :
      {x | ρ * Real.sqrt ε / (8 * (1 - γ)) ≤ |vHat.1 x s₀ - V|} ⊆
        {x | minimaxLowerBoundConst * ρ * Real.sqrt ε / (1 - γ) ≤ ‖vHat.1 x - M.trueValue‖} := by
    intro x hx; simp only [mem_ofPred_eq] at hx ⊢
    rw [show minimaxLowerBoundConst * ρ * Real.sqrt ε / (1 - γ) = ρ * Real.sqrt ε / (8 * (1 - γ))
      by rw [minimaxLowerBoundConst]; field_simp [(sub_pos.mpr hγ1).ne']]
    exact hx.trans (by rw [show |vHat.1 x s₀ - V| = ‖(vHat.1 x - M.trueValue) s₀‖ by
      rw [PiLp.sub_apply, hM, Real.norm_eq_abs]]; exact PiLp.norm_apply_le _ s₀)
  refine (max_prob_valueEstimator_error_ge_half (law M₁) hρ hε0 hε1 hγ1 _ hv0).trans
    (max_le ((measureReal_mono (hsub M₁ _
      (hardTabularHuberMRP1_trueValue_apply hε0 hε1 ρ hγ_abs s₀))).trans (le_ciSup hbdd M₁))
      ((measureReal_mono (hsub M₂ _
        (hardTabularHuberMRP2_trueValue_apply hε0 hε1 ρ hγ_abs s₀))).trans
        (by rw [heq]; exact le_ciSup hbdd M₂)))

/-- Minimax lower bound for tabular policy evaluation under Huber contamination: every measurable
tuple estimator incurs $\ell^2$ error $\ge \frac{\tilde{c}\rho\sqrt{\epsilon}}{1-\gamma}$
($\tilde{c} = 1/8$) with worst-case probability $\ge 1/2$. -/
theorem minimax_tabular_value_lower_bound [MeasurableSpace S] {ρ : ℝ} (hρ : 0 ≤ ρ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (T : ℕ) :
    (1 / 2 : ℝ) ≤ ⨅ vHat : {f : (Fin T → S × S × ℝ) → EuclideanSpace ℝ S // Measurable f},
      ⨆ M : TabularHuberMRP S ε ρ γ, (M.sampleMeasure T).real
        {x | minimaxLowerBoundConst * ρ * Real.sqrt ε / (1 - γ) ≤ ‖vHat.1 x - M.trueValue‖} :=
  le_ciInf_ciSup_of_coord hρ hε0 hε1 hγ0 hγ1 (fun M ↦ M.sampleMeasure T)
    (fun M ↦ M.isProbabilityMeasure_sampleMeasure hε0 (by linarith) T)
    (hardTabularHuberMRP1_sampleMeasure_eq hε0 hε1 ρ γ T)
end HardTabularInstances

/-- Existential universal-constant formulation of the tabular minimax lower bound. -/
theorem exists_minimax_tabular_value_lower_bound.{u} :
    ∃ cTilde > (0 : ℝ),
      ∀ {S : Type u} [Fintype S] [Nonempty S] [MeasurableSpace S] {ρ ε γ : ℝ},
        0 ≤ ρ → 0 ≤ ε → ε < 1 / 2 → 0 ≤ γ → γ < 1 → ∀ T : ℕ,
        (1 / 2 : ℝ) ≤ ⨅ vHat : {f : (Fin T → S × S × ℝ) → EuclideanSpace ℝ S // Measurable f},
          ⨆ M : TabularHuberMRP S ε ρ γ, (M.sampleMeasure T).real
            {x | cTilde * ρ * Real.sqrt ε / (1 - γ) ≤ ‖vHat.1 x - M.trueValue‖} :=
  ⟨minimaxLowerBoundConst, minimaxLowerBoundConst_pos,
    fun hρ hε0 hε1 hγ0 hγ1 T ↦ minimax_tabular_value_lower_bound hρ hε0 hε1 hγ0 hγ1 T⟩

/-- Specialized $1$-state (`Fin 1`) reward-only minimax lower bound for $T$ contaminated scalar
rewards. -/
theorem minimax_reward_only_value_lower_bound {ρ : ℝ} (hρ : 0 ≤ ρ) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε < 1 / 2) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (T : ℕ) :
    (1 / 2 : ℝ) ≤ ⨅ vHat : {f : (Fin T → ℝ) → EuclideanSpace ℝ (Fin 1) // Measurable f},
      ⨆ M : TabularHuberMRP (Fin 1) ε ρ γ,
        (Measure.pi fun _ : Fin T ↦ M.contaminatedMeasure 0).real
          {r | minimaxLowerBoundConst * ρ * Real.sqrt ε / (1 - γ) ≤ ‖vHat.1 r - M.trueValue‖} :=
  le_ciInf_ciSup_of_coord (S := Fin 1) hρ hε0 hε1 hγ0 hγ1
    (fun M ↦ Measure.pi fun _ : Fin T ↦ M.contaminatedMeasure 0)
    (fun M ↦ by
      have := M.isProbabilityMeasure_contaminatedMeasure hε0 (by linarith) 0; infer_instance)
    (by simp only [TabularHuberMRP.contaminatedMeasure, hardTabularHuberMRP1,
      hardTabularHuberMRP2, constTabularHuberMRP,
      huberMixture_hardClean1_eq_hardClean2 ρ hε0 hε1])

/-- Concrete non-vacuity check on `S = Fin 2` ($\epsilon = 1/10$, $\rho = 1$, $\gamma = 1/2$). -/
theorem minimax_tabular_value_lower_bound_fin_two (T : ℕ) :
    Nonempty (TabularHuberMRP (Fin 2) (1 / 10) 1 (1 / 2)) ∧
      0 < Real.sqrt (1 / 10 : ℝ) / 4 ∧
      (1 / 2 : ℝ) ≤
        ⨅ vHat : {f : (Fin T → Fin 2 × Fin 2 × ℝ) → EuclideanSpace ℝ (Fin 2) // Measurable f},
          ⨆ M : TabularHuberMRP (Fin 2) (1 / 10) 1 (1 / 2),
            (M.sampleMeasure T).real
              {x | Real.sqrt (1 / 10 : ℝ) / 4 ≤ ‖vHat.1 x - M.trueValue‖} := by
  refine ⟨nonempty_tabularHuberMRP (by norm_num) (by norm_num) 1 (1 / 2), by positivity, ?_⟩
  simpa only [show minimaxLowerBoundConst * 1 * Real.sqrt (1 / 10 : ℝ) / (1 - 1 / 2) =
    Real.sqrt (1 / 10 : ℝ) / 4 by rw [minimaxLowerBoundConst]; ring] using
    minimax_tabular_value_lower_bound (S := Fin 2) (ρ := 1) (ε := 1 / 10) (γ := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) T

end Papers.arxiv_2502_04662
