module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejeet Maity, Aritra Mitra,
   "Corruption-Tolerant Asynchronous Q-Learning with Near-Optimal Rates", arXiv:2509.08933 (v2),
   https://arxiv.org/abs/2509.08933. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08933.Defs
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Information-Theoretic Minimax Lower Bound (`arXiv:2509.08933v2`)

Construction of the two indistinguishable one-state, one-action Huber-contaminated Markov decision
processes and proof of the $\Omega(\bar{\sigma}\sqrt{\varepsilon}/(1-\gamma))$ minimax lower
bound under synchronous observations.

## Main declarations

- `Papers.arxiv_2509_08933.lowerBoundKernel`, `Papers.arxiv_2509_08933.lowerBoundMean1`,
  `Papers.arxiv_2509_08933.lowerBoundMean2`, `Papers.arxiv_2509_08933.lowerBoundReward1`,
  `Papers.arxiv_2509_08933.lowerBoundReward2`: one-state, one-action transition kernel and
  mean reward functions for the two hard instances.
- `Papers.arxiv_2509_08933.lowerBoundCleanMeasure1`,
  `Papers.arxiv_2509_08933.lowerBoundCleanMeasure2`,
  `Papers.arxiv_2509_08933.lowerBoundAdvMeasure1`,
  `Papers.arxiv_2509_08933.lowerBoundAdvMeasure2`: clean heavy-tailed reward distributions and
  adversarial Huber contamination distributions on $\mathbb{R}$.
- `Papers.arxiv_2509_08933.memLp_lowerBoundCleanMeasure1`,
  `Papers.arxiv_2509_08933.memLp_lowerBoundCleanMeasure2`,
  `Papers.arxiv_2509_08933.integrable_sq_sub_of_memLp_id`: $L^2$ square-integrability of the
  clean reward distributions and $L^1$ mean/variance integrability consequences.
- `Papers.arxiv_2509_08933.huberMixture_lowerBound_eq`,
  `Papers.arxiv_2509_08933.norm_optQValue_lowerBound_sub`: identical contaminated reward laws
  and $\Omega(\bar{\sigma}\sqrt{\varepsilon}/(1-\gamma))$ optimal $Q$-value separation.
- `Papers.arxiv_2509_08933.lowerBound_minimax_explicit`,
  `Papers.arxiv_2509_08933.lowerBound_minimax`,
  `Papers.arxiv_2509_08933.nonVacuity_lowerBound_minimax`: minimax lower bound with explicit
  universal constant $1/8$, existential universal-constant form, and concrete positive witness.

## Source correspondence

Corresponds to `icml2026_final-v2.tex` (`arXiv:2509.08933v2`):
- Section 3.1 and Appendix
  `\label{app:lowerbnd}`.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2509_08933

/-! ### 1. Hard One-State, One-Action MDP Pair and Contamination Laws -/

/-- Transition kernel for the one-state, one-action lower-bound MDPs on `Fin 1 × Fin 1`. -/
def lowerBoundKernel : Fin 1 → Fin 1 → PMF (Fin 1) :=
  fun _ _ ↦ PMF.pure 0

@[simp]
lemma lowerBoundKernel_apply (s a : Fin 1) : lowerBoundKernel s a = PMF.pure 0 := (rfl)

/-- Expected reward of the first lower-bound MDP (`eqn:lower_bound_reward_distribution_mean`):
$R_1 = \bar{\sigma}\sqrt{\varepsilon} / (4(1 - \varepsilon))$. -/
def lowerBoundMean1 (σBar ε : ℝ) : ℝ :=
  σBar * Real.sqrt ε / (4 * (1 - ε))

lemma lowerBoundMean1_def (σBar ε : ℝ) :
    lowerBoundMean1 σBar ε = σBar * Real.sqrt ε / (4 * (1 - ε)) := (rfl)

/-- Expected reward of the second lower-bound MDP (`eqn:lower_bound_reward_distribution_mean`):
$R_2 = -\bar{\sigma}\sqrt{\varepsilon} / (4(1 - \varepsilon))$. -/
def lowerBoundMean2 (σBar ε : ℝ) : ℝ :=
  -lowerBoundMean1 σBar ε

lemma lowerBoundMean2_def (σBar ε : ℝ) :
    lowerBoundMean2 σBar ε = -lowerBoundMean1 σBar ε := (rfl)

/-- Reward table of the first lower-bound MDP on `Fin 1 × Fin 1`. -/
def lowerBoundReward1 (σBar ε : ℝ) : Fin 1 → Fin 1 → ℝ :=
  fun _ _ ↦ lowerBoundMean1 σBar ε

@[simp]
lemma lowerBoundReward1_apply (σBar ε : ℝ) (s a : Fin 1) :
    lowerBoundReward1 σBar ε s a = lowerBoundMean1 σBar ε := (rfl)

/-- Reward table of the second lower-bound MDP on `Fin 1 × Fin 1`. -/
def lowerBoundReward2 (σBar ε : ℝ) : Fin 1 → Fin 1 → ℝ :=
  fun _ _ ↦ lowerBoundMean2 σBar ε

@[simp]
lemma lowerBoundReward2_apply (σBar ε : ℝ) (s a : Fin 1) :
    lowerBoundReward2 σBar ε s a = lowerBoundMean2 σBar ε := (rfl)

/-- Clean reward distribution $\mathcal{R}_1$ for the first lower-bound MDP
(`eqn:lower_bound_reward_distribution`), degenerating to `Measure.dirac 0` at $\varepsilon = 0$. -/
def lowerBoundCleanMeasure1 (σBar ε : ℝ) : Measure ℝ :=
  if ε = 0 then Measure.dirac 0
  else (ENNReal.ofReal (ε / (4 * (1 - ε)))) • Measure.dirac (σBar / Real.sqrt ε) +
    (ENNReal.ofReal (1 - ε / (4 * (1 - ε)))) • Measure.dirac 0

lemma lowerBoundCleanMeasure1_def (σBar ε : ℝ) :
    lowerBoundCleanMeasure1 σBar ε =
      if ε = 0 then Measure.dirac 0
      else (ENNReal.ofReal (ε / (4 * (1 - ε)))) • Measure.dirac (σBar / Real.sqrt ε) +
        (ENNReal.ofReal (1 - ε / (4 * (1 - ε)))) • Measure.dirac 0 := (rfl)

/-- Clean reward distribution $\mathcal{R}_2$ for the second lower-bound MDP
(`eqn:lower_bound_reward_distribution`), degenerating to `Measure.dirac 0` at $\varepsilon = 0$. -/
def lowerBoundCleanMeasure2 (σBar ε : ℝ) : Measure ℝ :=
  if ε = 0 then Measure.dirac 0
  else (ENNReal.ofReal (ε / (4 * (1 - ε)))) • Measure.dirac (-σBar / Real.sqrt ε) +
    (ENNReal.ofReal (1 - ε / (4 * (1 - ε)))) • Measure.dirac 0

lemma lowerBoundCleanMeasure2_def (σBar ε : ℝ) :
    lowerBoundCleanMeasure2 σBar ε =
      if ε = 0 then Measure.dirac 0
      else (ENNReal.ofReal (ε / (4 * (1 - ε)))) • Measure.dirac (-σBar / Real.sqrt ε) +
        (ENNReal.ofReal (1 - ε / (4 * (1 - ε)))) • Measure.dirac 0 := (rfl)

/-- Adversarial Huber contamination distribution $\mathcal{Q}_1$ for the first MDP
(`eqn:corruption_1`). -/
def lowerBoundAdvMeasure1 (σBar ε : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (1 / 2)) • Measure.dirac (-σBar / Real.sqrt ε) +
    (ENNReal.ofReal (1 / 4)) • Measure.dirac 0 +
    (ENNReal.ofReal (1 / 4)) • Measure.dirac (σBar / Real.sqrt ε)

lemma lowerBoundAdvMeasure1_def (σBar ε : ℝ) :
    lowerBoundAdvMeasure1 σBar ε =
      (ENNReal.ofReal (1 / 2)) • Measure.dirac (-σBar / Real.sqrt ε) +
        (ENNReal.ofReal (1 / 4)) • Measure.dirac 0 +
        (ENNReal.ofReal (1 / 4)) • Measure.dirac (σBar / Real.sqrt ε) := (rfl)

/-- Adversarial Huber contamination distribution $\mathcal{Q}_2$ for the second MDP
(`eqn:corruption_1`). -/
def lowerBoundAdvMeasure2 (σBar ε : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (1 / 4)) • Measure.dirac (-σBar / Real.sqrt ε) +
    (ENNReal.ofReal (1 / 4)) • Measure.dirac 0 +
    (ENNReal.ofReal (1 / 2)) • Measure.dirac (σBar / Real.sqrt ε)

lemma lowerBoundAdvMeasure2_def (σBar ε : ℝ) :
    lowerBoundAdvMeasure2 σBar ε =
      (ENNReal.ofReal (1 / 4)) • Measure.dirac (-σBar / Real.sqrt ε) +
        (ENNReal.ofReal (1 / 4)) • Measure.dirac 0 +
        (ENNReal.ofReal (1 / 2)) • Measure.dirac (σBar / Real.sqrt ε) := (rfl)

/-! ### 2. Probability Measures, Moment Bounds, and Optimal Q-Values -/

private lemma lowerBoundAtomWeight_bounds {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1 / 2) :
    0 ≤ ε / (4 * (1 - ε)) ∧ ε / (4 * (1 - ε)) ≤ 1 / 4 := by
  have h1ε : 1 / 2 < 1 - ε := by linarith
  have _hden : 2 < 4 * (1 - ε) := by linarith
  refine ⟨div_nonneg hε₀ (by positivity), ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma isProbabilityMeasure_two_dirac {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (a b : ℝ) :
    IsProbabilityMeasure (ENNReal.ofReal p • Measure.dirac a +
      ENNReal.ofReal (1 - p) • Measure.dirac b) := by
  refine ⟨?_⟩
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hp₀ (sub_nonneg.mpr hp₁), add_sub_cancel, ENNReal.ofReal_one]

private lemma isProbabilityMeasure_huberMixture {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    {ℛ 𝒬 : Measure ℝ} [hℛ : IsProbabilityMeasure ℛ] [h𝒬 : IsProbabilityMeasure 𝒬] :
    IsProbabilityMeasure ((ENNReal.ofReal (1 - ε)) • ℛ + (ENNReal.ofReal ε) • 𝒬) := by
  refine ⟨?_⟩
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    hℛ.measure_univ, h𝒬.measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hε₁) hε₀, sub_add_cancel, ENNReal.ofReal_one]

private lemma integral_two_dirac {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (a b : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(ENNReal.ofReal p • Measure.dirac a + ENNReal.ofReal q • Measure.dirac b) =
      p * f a + q * f b := by
  have hint1 : Integrable f (ENNReal.ofReal p • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hint2 : Integrable f (ENNReal.ofReal q • Measure.dirac b) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hq]

/-- `lowerBoundCleanMeasure1` is a probability measure for all `0 ≤ ε < 1 / 2`. -/
lemma isProbabilityMeasure_lowerBoundCleanMeasure1 {σBar ε : ℝ} (hε₀ : 0 ≤ ε)
    (hε₁ : ε < 1 / 2) : IsProbabilityMeasure (lowerBoundCleanMeasure1 σBar ε) := by
  rw [lowerBoundCleanMeasure1_def]
  split_ifs
  · infer_instance
  · obtain ⟨hp₀, hp_le⟩ := lowerBoundAtomWeight_bounds hε₀ hε₁
    exact isProbabilityMeasure_two_dirac hp₀ (hp_le.trans (by norm_num)) _ _

/-- `lowerBoundCleanMeasure2` is a probability measure for all `0 ≤ ε < 1 / 2`. -/
lemma isProbabilityMeasure_lowerBoundCleanMeasure2 {σBar ε : ℝ} (hε₀ : 0 ≤ ε)
    (hε₁ : ε < 1 / 2) : IsProbabilityMeasure (lowerBoundCleanMeasure2 σBar ε) := by
  rw [lowerBoundCleanMeasure2_def]
  split_ifs
  · infer_instance
  · obtain ⟨hp₀, hp_le⟩ := lowerBoundAtomWeight_bounds hε₀ hε₁
    exact isProbabilityMeasure_two_dirac hp₀ (hp_le.trans (by norm_num)) _ _

private lemma memLp_two_dirac (p q a b : ℝ) :
    MemLp (id : ℝ → ℝ) 2
      (ENNReal.ofReal p • Measure.dirac a + ENNReal.ofReal q • Measure.dirac b) :=
  ((memLp_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((memLp_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)

/-- `lowerBoundCleanMeasure1` is square-integrable (`MemLp id 2`) for all `σBar, ε`. -/
lemma memLp_lowerBoundCleanMeasure1 (σBar ε : ℝ) :
    MemLp (id : ℝ → ℝ) 2 (lowerBoundCleanMeasure1 σBar ε) := by
  rw [lowerBoundCleanMeasure1_def]
  split_ifs
  · exact memLp_dirac eNorm_lt_top
  · exact memLp_two_dirac _ _ _ _

/-- `lowerBoundCleanMeasure2` is square-integrable (`MemLp id 2`) for all `σBar, ε`. -/
lemma memLp_lowerBoundCleanMeasure2 (σBar ε : ℝ) :
    MemLp (id : ℝ → ℝ) 2 (lowerBoundCleanMeasure2 σBar ε) := by
  rw [lowerBoundCleanMeasure2_def]
  split_ifs
  · exact memLp_dirac eNorm_lt_top
  · exact memLp_two_dirac _ _ _ _

/-- Under a probability measure, `MemLp (id : ℝ → ℝ) 2 ℛ` guarantees true `L¹` integrability of
`r` and `L¹` integrability of `(r - c) ^ 2` (preventing Bochner default-zero variance). -/
lemma integrable_sq_sub_of_memLp_id {ℛ : Measure ℝ} [IsProbabilityMeasure ℛ]
    (hMem : MemLp (id : ℝ → ℝ) 2 ℛ) (c : ℝ) :
    Integrable (id : ℝ → ℝ) ℛ ∧ Integrable (fun r ↦ (r - c) ^ 2) ℛ := by
  refine ⟨hMem.integrable one_le_two, ?_⟩
  have hsub : MemLp (fun r : ℝ ↦ r - c) 2 ℛ := hMem.sub (memLp_const c)
  simpa [← memLp_one_iff_integrable] using
    hsub.norm_rpow two_ne_zero ENNReal.ofNat_ne_top

/-- `lowerBoundAdvMeasure1` is a probability measure. -/
lemma isProbabilityMeasure_lowerBoundAdvMeasure1 (σBar ε : ℝ) :
    IsProbabilityMeasure (lowerBoundAdvMeasure1 σBar ε) := by
  refine ⟨?_⟩
  rw [lowerBoundAdvMeasure1_def]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- `lowerBoundAdvMeasure2` is a probability measure. -/
lemma isProbabilityMeasure_lowerBoundAdvMeasure2 (σBar ε : ℝ) :
    IsProbabilityMeasure (lowerBoundAdvMeasure2 σBar ε) := by
  refine ⟨?_⟩
  rw [lowerBoundAdvMeasure2_def]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- Mean reward magnitude bound `|lowerBoundMean1 σBar ε| ≤ σBar` for `0 ≤ σBar` and `ε < 1 / 2`. -/
lemma abs_lowerBoundMean1_le {σBar ε : ℝ} (hσ : 0 ≤ σBar) (hε₁ : ε < 1 / 2) :
    |lowerBoundMean1 σBar ε| ≤ σBar := by
  rw [lowerBoundMean1_def]
  have h1ε : 1 / 2 < 1 - ε := by linarith
  have hnonneg : 0 ≤ σBar * Real.sqrt ε / (4 * (1 - ε)) := by positivity
  rw [abs_of_nonneg hnonneg, div_le_iff₀ (by positivity)]
  have hsqrt : Real.sqrt ε ≤ 1 := by simpa using Real.sqrt_le_sqrt (by linarith : ε ≤ 1)
  have hnum : σBar * Real.sqrt ε ≤ σBar * 1 := mul_le_mul_of_nonneg_left hsqrt hσ
  have _hden : (1 : ℝ) ≤ 4 * (1 - ε) := by linarith
  nlinarith

/-- Mean reward magnitude bound `|lowerBoundMean2 σBar ε| ≤ σBar` for `0 ≤ σBar` and `ε < 1 / 2`. -/
lemma abs_lowerBoundMean2_le {σBar ε : ℝ} (hσ : 0 ≤ σBar) (hε₁ : ε < 1 / 2) :
    |lowerBoundMean2 σBar ε| ≤ σBar := by
  rw [lowerBoundMean2_def, abs_neg]
  exact abs_lowerBoundMean1_le hσ hε₁

private lemma lowerBoundAtom_mul_eq {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) (s : ℝ) :
    ε / (4 * (1 - ε)) * (s / Real.sqrt ε) = s * Real.sqrt ε / (4 * (1 - ε)) := by
  have hs : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε₀).ne'
  have h1ε : 1 - ε ≠ 0 := by linarith
  calc
    ε / (4 * (1 - ε)) * (s / Real.sqrt ε)
      = (Real.sqrt ε * Real.sqrt ε) / (4 * (1 - ε)) * (s / Real.sqrt ε) := by
          rw [Real.mul_self_sqrt hε₀.le]
    _ = s * Real.sqrt ε / (4 * (1 - ε)) := by field_simp [hs, h1ε]

/-- Exact expectation of `lowerBoundCleanMeasure1` (`eqn:lower_bound_reward_distribution_mean`). -/
lemma integral_lowerBoundCleanMeasure1 {σBar ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1 / 2) :
    ∫ x, x ∂(lowerBoundCleanMeasure1 σBar ε) = lowerBoundMean1 σBar ε := by
  rw [lowerBoundCleanMeasure1_def, lowerBoundMean1_def]
  split_ifs with hεz
  · simp [hεz]
  · obtain ⟨hp₀, hp_le⟩ := lowerBoundAtomWeight_bounds hε₀ hε₁
    rw [integral_two_dirac hp₀ (by linarith), mul_zero, add_zero]
    exact lowerBoundAtom_mul_eq (lt_of_le_of_ne hε₀ (Ne.symm hεz)) hε₁ σBar

/-- Exact expectation of `lowerBoundCleanMeasure2` (`eqn:lower_bound_reward_distribution_mean`). -/
lemma integral_lowerBoundCleanMeasure2 {σBar ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1 / 2) :
    ∫ x, x ∂(lowerBoundCleanMeasure2 σBar ε) = lowerBoundMean2 σBar ε := by
  rw [lowerBoundCleanMeasure2_def, lowerBoundMean2_def, lowerBoundMean1_def]
  split_ifs with hεz
  · simp [hεz]
  · obtain ⟨hp₀, hp_le⟩ := lowerBoundAtomWeight_bounds hε₀ hε₁
    rw [integral_two_dirac hp₀ (by linarith), mul_zero, add_zero]
    simpa [neg_div] using lowerBoundAtom_mul_eq (lt_of_le_of_ne hε₀ (Ne.symm hεz)) hε₁ (-σBar)

private lemma integral_sq_sub_mean_two_dirac_lt {s σBar ε : ℝ} (hs2 : s ^ 2 = σBar ^ 2)
    (hσ : 0 < σBar) (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    ∫ x, (x - s * Real.sqrt ε / (4 * (1 - ε))) ^ 2 ∂
        (ENNReal.ofReal (ε / (4 * (1 - ε))) • Measure.dirac (s / Real.sqrt ε) +
          ENNReal.ofReal (1 - ε / (4 * (1 - ε))) • Measure.dirac 0) <
      (1 / 2) * σBar ^ 2 := by
  obtain ⟨hp₀, hp_le⟩ := lowerBoundAtomWeight_bounds hε₀.le hε₁
  have h1p₀ : 0 ≤ 1 - ε / (4 * (1 - ε)) := by linarith
  have h1ε : 1 - ε ≠ 0 := by linarith
  rw [← lowerBoundAtom_mul_eq hε₀ hε₁ s, integral_two_dirac hp₀ h1p₀]
  have hring :
      ε / (4 * (1 - ε)) * (s / Real.sqrt ε - ε / (4 * (1 - ε)) * (s / Real.sqrt ε)) ^ 2 +
          (1 - ε / (4 * (1 - ε))) * (0 - ε / (4 * (1 - ε)) * (s / Real.sqrt ε)) ^ 2 =
        (ε / (4 * (1 - ε))) * (1 - ε / (4 * (1 - ε))) * (s / Real.sqrt ε) ^ 2 := by
    ring
  rw [hring]
  have hle :
      (ε / (4 * (1 - ε))) * (1 - ε / (4 * (1 - ε))) * (s / Real.sqrt ε) ^ 2 ≤
        (ε / (4 * (1 - ε))) * (s / Real.sqrt ε) ^ 2 := by
    have hmul : (ε / (4 * (1 - ε))) * (1 - ε / (4 * (1 - ε))) ≤ ε / (4 * (1 - ε)) := by
      nlinarith
    exact mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
  have hsimp : (ε / (4 * (1 - ε))) * (s / Real.sqrt ε) ^ 2 = σBar ^ 2 / (4 * (1 - ε)) := by
    rw [div_pow, hs2, Real.sq_sqrt hε₀.le]
    field_simp [hε₀.ne', h1ε]
  have hlt : σBar ^ 2 / (4 * (1 - ε)) < (1 / 2) * σBar ^ 2 := by
    have hσ2 : 0 < σBar ^ 2 := sq_pos_of_pos hσ
    have _h4 : 2 < 4 * (1 - ε) := by linarith
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  exact (hle.trans_eq hsimp).trans_lt hlt

/-- Zero variance of `lowerBoundCleanMeasure1` at $\varepsilon = 0$. -/
lemma integral_sq_sub_mean_lowerBoundCleanMeasure1_eq_zero (σBar : ℝ) :
    ∫ x, (x - lowerBoundMean1 σBar 0) ^ 2 ∂(lowerBoundCleanMeasure1 σBar 0) = 0 := by
  simp [lowerBoundCleanMeasure1_def, lowerBoundMean1_def]

/-- Zero variance of `lowerBoundCleanMeasure2` at $\varepsilon = 0$. -/
lemma integral_sq_sub_mean_lowerBoundCleanMeasure2_eq_zero (σBar : ℝ) :
    ∫ x, (x - lowerBoundMean2 σBar 0) ^ 2 ∂(lowerBoundCleanMeasure2 σBar 0) = 0 := by
  simp [lowerBoundCleanMeasure2_def, lowerBoundMean2_def, lowerBoundMean1_def]

/-- Strict variance bound `< (1 / 2) * σBar ^ 2` for `lowerBoundCleanMeasure1` when
`0 < ε < 1 / 2` and `0 < σBar`. -/
lemma integral_sq_sub_mean_lowerBoundCleanMeasure1_lt {σBar ε : ℝ} (hσ : 0 < σBar) (hε₀ : 0 < ε)
    (hε₁ : ε < 1 / 2) :
    ∫ x, (x - lowerBoundMean1 σBar ε) ^ 2 ∂(lowerBoundCleanMeasure1 σBar ε) <
      (1 / 2) * σBar ^ 2 := by
  rw [lowerBoundCleanMeasure1_def, ite_eq_right_iff.mpr fun h ↦ absurd h hε₀.ne',
    lowerBoundMean1_def]
  exact integral_sq_sub_mean_two_dirac_lt rfl hσ hε₀ hε₁

/-- Strict variance bound `< (1 / 2) * σBar ^ 2` for `lowerBoundCleanMeasure2` when
`0 < ε < 1 / 2` and `0 < σBar`. -/
lemma integral_sq_sub_mean_lowerBoundCleanMeasure2_lt {σBar ε : ℝ} (hσ : 0 < σBar) (hε₀ : 0 < ε)
    (hε₁ : ε < 1 / 2) :
    ∫ x, (x - lowerBoundMean2 σBar ε) ^ 2 ∂(lowerBoundCleanMeasure2 σBar ε) <
      (1 / 2) * σBar ^ 2 := by
  rw [lowerBoundCleanMeasure2_def, ite_eq_right_iff.mpr fun h ↦ absurd h hε₀.ne',
    lowerBoundMean2_def, lowerBoundMean1_def]
  simpa [neg_div] using integral_sq_sub_mean_two_dirac_lt (neg_sq σBar) hσ hε₀ hε₁

/-- Variance bound `≤ σBar ^ 2` for `lowerBoundCleanMeasure1` when `0 ≤ σBar` and
`0 ≤ ε < 1 / 2`. -/
lemma integral_sq_sub_mean_lowerBoundCleanMeasure1_le {σBar ε : ℝ} (hσ : 0 ≤ σBar) (hε₀ : 0 ≤ ε)
    (hε₁ : ε < 1 / 2) :
    ∫ x, (x - lowerBoundMean1 σBar ε) ^ 2 ∂(lowerBoundCleanMeasure1 σBar ε) ≤ σBar ^ 2 := by
  rcases eq_or_lt_of_le hε₀ with rfl | hε_pos
  · rw [integral_sq_sub_mean_lowerBoundCleanMeasure1_eq_zero]
    positivity
  · rcases eq_or_lt_of_le hσ with rfl | hσ_pos
    · rw [lowerBoundCleanMeasure1_def, ite_eq_right_iff.mpr fun h ↦ absurd h hε_pos.ne',
        lowerBoundMean1_def]
      obtain ⟨hp₀, hp_le⟩ := lowerBoundAtomWeight_bounds hε₀ hε₁
      rw [zero_div, zero_mul, zero_div, integral_two_dirac hp₀ (by linarith)]
      norm_num
    · exact ((integral_sq_sub_mean_lowerBoundCleanMeasure1_lt hσ_pos hε_pos hε₁).le).trans
        (by nlinarith [sq_nonneg σBar])

/-- Variance bound `≤ σBar ^ 2` for `lowerBoundCleanMeasure2` when `0 ≤ σBar` and
`0 ≤ ε < 1 / 2`. -/
lemma integral_sq_sub_mean_lowerBoundCleanMeasure2_le {σBar ε : ℝ} (hσ : 0 ≤ σBar) (hε₀ : 0 ≤ ε)
    (hε₁ : ε < 1 / 2) :
    ∫ x, (x - lowerBoundMean2 σBar ε) ^ 2 ∂(lowerBoundCleanMeasure2 σBar ε) ≤ σBar ^ 2 := by
  rcases eq_or_lt_of_le hε₀ with rfl | hε_pos
  · rw [integral_sq_sub_mean_lowerBoundCleanMeasure2_eq_zero]
    positivity
  · rcases eq_or_lt_of_le hσ with rfl | hσ_pos
    · rw [lowerBoundCleanMeasure2_def, ite_eq_right_iff.mpr fun h ↦ absurd h hε_pos.ne',
        lowerBoundMean2_def, lowerBoundMean1_def]
      obtain ⟨hp₀, hp_le⟩ := lowerBoundAtomWeight_bounds hε₀ hε₁
      rw [neg_zero, zero_div, zero_mul, zero_div, neg_zero, integral_two_dirac hp₀ (by linarith)]
      norm_num
    · exact ((integral_sq_sub_mean_lowerBoundCleanMeasure2_lt hσ_pos hε_pos hε₁).le).trans
        (by nlinarith [sq_nonneg σBar])

/-- Closed-form optimal $Q$-value for any constant reward on the one-state, one-action MDP, proved
via `ProbabilityTheory.optValue_unique` on `optBellmanOp`. -/
lemma optQValue_lowerBoundKernel_const (c : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (sa : Fin 1 × Fin 1) :
    optQValue lowerBoundKernel (fun _ _ ↦ c) hγ₀ hγ₁ sa = c / (1 - γ) := by
  have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ₁).ne'
  have hfix : optBellmanOp lowerBoundKernel (fun _ _ ↦ c) γ (fun _ ↦ c / (1 - γ)) =
      fun _ ↦ c / (1 - γ) := by
    ext s
    rw [optBellmanOp_apply]
    have hact : ∀ a : Fin 1, bellmanActionVal lowerBoundKernel (fun _ _ ↦ c) γ
        (fun _ ↦ c / (1 - γ)) s a = c / (1 - γ) := fun a ↦ by
      rw [bellmanActionVal_def]
      simp only [lowerBoundKernel_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul]
      field_simp [h1γ]
      ring
    simp [hact]
  have hv : optValue lowerBoundKernel (fun _ _ ↦ c) hγ₀ hγ₁ = fun _ ↦ c / (1 - γ) :=
    (optValue_unique lowerBoundKernel (fun _ _ ↦ c) hγ₀ hγ₁ hfix).symm
  rw [optQValue_def, hv, bellmanActionVal_def]
  simp only [lowerBoundKernel_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul]
  field_simp [h1γ]
  ring

/-- Optimal $Q$-value of the first lower-bound MDP (`eqn:qfuncs`):
$Q_1^*(0, 0) = R_1 / (1 - \gamma)$. -/
theorem optQValue_lowerBoundReward1 (σBar ε : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (sa : Fin 1 × Fin 1) :
    optQValue lowerBoundKernel (lowerBoundReward1 σBar ε) hγ₀ hγ₁ sa =
      lowerBoundMean1 σBar ε / (1 - γ) :=
  optQValue_lowerBoundKernel_const (lowerBoundMean1 σBar ε) hγ₀ hγ₁ sa

/-- Optimal $Q$-value of the second lower-bound MDP (`eqn:qfuncs`):
$Q_2^*(0, 0) = R_2 / (1 - \gamma)$. -/
theorem optQValue_lowerBoundReward2 (σBar ε : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (sa : Fin 1 × Fin 1) :
    optQValue lowerBoundKernel (lowerBoundReward2 σBar ε) hγ₀ hγ₁ sa =
      lowerBoundMean2 σBar ε / (1 - γ) :=
  optQValue_lowerBoundKernel_const (lowerBoundMean2 σBar ε) hγ₀ hγ₁ sa

/-! ### 3. Huber Mixture Indistinguishability and Optimal Q-Value Gap -/

private lemma huberMixture_combine_zero {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1 / 2) (m : Measure ℝ) :
    ENNReal.ofReal ((1 - ε) * (1 - ε / (4 * (1 - ε)))) • m +
        ENNReal.ofReal (ε * (1 / 4)) • m =
      ENNReal.ofReal (1 - ε) • m := by
  obtain ⟨_, hp_le⟩ := lowerBoundAtomWeight_bounds hε₀ hε₁
  have h1p₀ : 0 ≤ 1 - ε / (4 * (1 - ε)) := by linarith
  have h1ε₀ : 0 ≤ 1 - ε := by linarith
  have h1ε : 1 - ε ≠ 0 := by linarith
  rw [← add_smul, ← ENNReal.ofReal_add (mul_nonneg h1ε₀ h1p₀) (by positivity)]
  congr 2
  field_simp [h1ε]
  ring

private lemma huberMixture_combine_tail {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1 / 2) (m : Measure ℝ) :
    ENNReal.ofReal ((1 - ε) * (ε / (4 * (1 - ε)))) • m +
        ENNReal.ofReal (ε * (1 / 4)) • m =
      ENNReal.ofReal (ε / 2) • m := by
  obtain ⟨hp₀, _⟩ := lowerBoundAtomWeight_bounds hε₀ hε₁
  have h1ε₀ : 0 ≤ 1 - ε := by linarith
  have h1ε : 1 - ε ≠ 0 := by linarith
  rw [← add_smul, ← ENNReal.ofReal_add (mul_nonneg h1ε₀ hp₀) (by positivity)]
  congr 2
  field_simp [h1ε]
  ring

private lemma huberMixture_eq_symm {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1 / 2)
    (a b c : Measure ℝ) :
    (ENNReal.ofReal (1 - ε)) •
          ((ENNReal.ofReal (ε / (4 * (1 - ε)))) • a +
            (ENNReal.ofReal (1 - ε / (4 * (1 - ε)))) • c) +
        (ENNReal.ofReal ε) •
          ((ENNReal.ofReal (1 / 2)) • b + (ENNReal.ofReal (1 / 4)) • c +
            (ENNReal.ofReal (1 / 4)) • a) =
      (ENNReal.ofReal (ε / 2)) • b + (ENNReal.ofReal (1 - ε)) • c +
        (ENNReal.ofReal (ε / 2)) • a := by
  have h1ε₀ : 0 ≤ 1 - ε := by linarith
  simp only [smul_add, smul_smul, ← ENNReal.ofReal_mul h1ε₀, ← ENNReal.ofReal_mul hε₀]
  calc
    ENNReal.ofReal ((1 - ε) * (ε / (4 * (1 - ε)))) • a +
        ENNReal.ofReal ((1 - ε) * (1 - ε / (4 * (1 - ε)))) • c +
        (ENNReal.ofReal (ε * (1 / 2)) • b + ENNReal.ofReal (ε * (1 / 4)) • c +
          ENNReal.ofReal (ε * (1 / 4)) • a)
      = ENNReal.ofReal (ε * (1 / 2)) • b +
          (ENNReal.ofReal ((1 - ε) * (1 - ε / (4 * (1 - ε)))) • c +
            ENNReal.ofReal (ε * (1 / 4)) • c) +
          (ENNReal.ofReal ((1 - ε) * (ε / (4 * (1 - ε)))) • a +
            ENNReal.ofReal (ε * (1 / 4)) • a) := by ac_rfl
    _ = ENNReal.ofReal (ε / 2) • b + ENNReal.ofReal (1 - ε) • c +
          ENNReal.ofReal (ε / 2) • a := by
        rw [show ε * (1 / 2) = ε / 2 by ring, huberMixture_combine_zero hε₀ hε₁,
          huberMixture_combine_tail hε₀ hε₁]

/-- Huber-contaminated reward distributions coincide identically across both hard MDPs
(`eqn:corruption_1`):
$(1 - \varepsilon)\mathcal{R}_1 + \varepsilon\mathcal{Q}_1 =
(1 - \varepsilon)\mathcal{R}_2 + \varepsilon\mathcal{Q}_2$. -/
theorem huberMixture_lowerBound_eq {σBar ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1 / 2) :
    (ENNReal.ofReal (1 - ε)) • lowerBoundCleanMeasure1 σBar ε +
        (ENNReal.ofReal ε) • lowerBoundAdvMeasure1 σBar ε =
      (ENNReal.ofReal (1 - ε)) • lowerBoundCleanMeasure2 σBar ε +
        (ENNReal.ofReal ε) • lowerBoundAdvMeasure2 σBar ε := by
  by_cases hεz : ε = 0
  · subst hεz
    simp [lowerBoundCleanMeasure1_def, lowerBoundCleanMeasure2_def]
  · set aNeg : Measure ℝ := Measure.dirac (-σBar / Real.sqrt ε)
    set aZero : Measure ℝ := Measure.dirac 0
    set aPos : Measure ℝ := Measure.dirac (σBar / Real.sqrt ε)
    have h1 :
        (ENNReal.ofReal (1 - ε)) • lowerBoundCleanMeasure1 σBar ε +
            (ENNReal.ofReal ε) • lowerBoundAdvMeasure1 σBar ε =
          (ENNReal.ofReal (ε / 2)) • aNeg + (ENNReal.ofReal (1 - ε)) • aZero +
            (ENNReal.ofReal (ε / 2)) • aPos := by
      rw [lowerBoundCleanMeasure1_def, ite_eq_right_iff.mpr fun h ↦ absurd h hεz,
        lowerBoundAdvMeasure1_def]
      exact huberMixture_eq_symm hε₀ hε₁ aPos aNeg aZero
    have h2 :
        (ENNReal.ofReal (1 - ε)) • lowerBoundCleanMeasure2 σBar ε +
            (ENNReal.ofReal ε) • lowerBoundAdvMeasure2 σBar ε =
          (ENNReal.ofReal (ε / 2)) • aNeg + (ENNReal.ofReal (1 - ε)) • aZero +
            (ENNReal.ofReal (ε / 2)) • aPos := by
      rw [lowerBoundCleanMeasure2_def, ite_eq_right_iff.mpr fun h ↦ absurd h hεz,
        lowerBoundAdvMeasure2_def]
      have hcomm :
          (ENNReal.ofReal (1 / 4)) • aNeg + (ENNReal.ofReal (1 / 4)) • aZero +
              (ENNReal.ofReal (1 / 2)) • aPos =
            (ENNReal.ofReal (1 / 2)) • aPos + (ENNReal.ofReal (1 / 4)) • aZero +
              (ENNReal.ofReal (1 / 4)) • aNeg := by ac_rfl
      calc
        (ENNReal.ofReal (1 - ε)) •
              ((ENNReal.ofReal (ε / (4 * (1 - ε)))) • aNeg +
                (ENNReal.ofReal (1 - ε / (4 * (1 - ε)))) • aZero) +
            (ENNReal.ofReal ε) •
              ((ENNReal.ofReal (1 / 4)) • aNeg + (ENNReal.ofReal (1 / 4)) • aZero +
                (ENNReal.ofReal (1 / 2)) • aPos)
          = (ENNReal.ofReal (1 - ε)) •
                ((ENNReal.ofReal (ε / (4 * (1 - ε)))) • aNeg +
                  (ENNReal.ofReal (1 - ε / (4 * (1 - ε)))) • aZero) +
              (ENNReal.ofReal ε) •
                ((ENNReal.ofReal (1 / 2)) • aPos + (ENNReal.ofReal (1 / 4)) • aZero +
                  (ENNReal.ofReal (1 / 4)) • aNeg) := by rw [hcomm]
        _ = (ENNReal.ofReal (ε / 2)) • aPos + (ENNReal.ofReal (1 - ε)) • aZero +
              (ENNReal.ofReal (ε / 2)) • aNeg := huberMixture_eq_symm hε₀ hε₁ aNeg aPos aZero
        _ = (ENNReal.ofReal (ε / 2)) • aNeg + (ENNReal.ofReal (1 - ε)) • aZero +
              (ENNReal.ofReal (ε / 2)) • aPos := by ac_rfl
    exact h1.trans h2.symm

/-- Separation between the optimal $Q$-values of the two hard MDPs (Appendix `app:lowerbnd`):
$\|Q_1^* - Q_2^*\|_\infty \ge \bar{\sigma}\sqrt{\varepsilon} / (2(1 - \gamma))$. -/
theorem norm_optQValue_lowerBound_sub {σBar ε γ : ℝ} (hσ : 0 ≤ σBar) (hε₀ : 0 ≤ ε)
    (hε₁ : ε < 1 / 2) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    σBar * Real.sqrt ε / (2 * (1 - γ)) ≤
      ‖optQValue lowerBoundKernel (lowerBoundReward1 σBar ε) hγ₀ hγ₁ -
        optQValue lowerBoundKernel (lowerBoundReward2 σBar ε) hγ₀ hγ₁‖ := by
  have hpt :
      |optQValue lowerBoundKernel (lowerBoundReward1 σBar ε) hγ₀ hγ₁ (0, 0) -
          optQValue lowerBoundKernel (lowerBoundReward2 σBar ε) hγ₀ hγ₁ (0, 0)| ≤
        ‖optQValue lowerBoundKernel (lowerBoundReward1 σBar ε) hγ₀ hγ₁ -
          optQValue lowerBoundKernel (lowerBoundReward2 σBar ε) hγ₀ hγ₁‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm
      (optQValue lowerBoundKernel (lowerBoundReward1 σBar ε) hγ₀ hγ₁ -
        optQValue lowerBoundKernel (lowerBoundReward2 σBar ε) hγ₀ hγ₁) (0, 0)
  rw [optQValue_lowerBoundReward1, optQValue_lowerBoundReward2, lowerBoundMean2_def,
    lowerBoundMean1_def] at hpt
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have h1ε : 0 < 1 - ε := by linarith
  have hdiff :
      σBar * Real.sqrt ε / (4 * (1 - ε)) / (1 - γ) -
          -(σBar * Real.sqrt ε / (4 * (1 - ε))) / (1 - γ) =
        σBar * Real.sqrt ε / (2 * (1 - ε) * (1 - γ)) := by
    field_simp [h1ε.ne', h1γ.ne']
    ring
  have hnonneg : 0 ≤ σBar * Real.sqrt ε / (2 * (1 - ε) * (1 - γ)) := by positivity
  rw [hdiff, abs_of_nonneg hnonneg] at hpt
  have hle : σBar * Real.sqrt ε / (2 * (1 - γ)) ≤
      σBar * Real.sqrt ε / (2 * (1 - ε) * (1 - γ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hε_nonneg : 0 ≤ σBar * Real.sqrt ε := by positivity
    nlinarith [mul_nonneg hε_nonneg h1γ.le]
  exact hle.trans hpt

/-! ### 4. Minimax Information-Theoretic Lower Bound -/

/-- Minimax lower bound with explicit constant $1/8$ (`thm:lowerbnd`): for any sample horizon $T$,
corruption fraction $\varepsilon \in [0, 1/2)$, variance bound $\bar{\sigma} > 0$, and discount
$\gamma \in [0, 1)$, there exist two one-state, one-action MDPs with mean rewards bounded by
$\bar{\sigma}$ and square-integrable (`MemLp id 2`) clean reward distributions with variances
bounded by $\bar{\sigma}^2$ whose synchronous $T$-sample Huber-contaminated distributions force
worst-case estimation error at least $\frac{1}{8}\frac{\bar{\sigma}\sqrt{\varepsilon}}{1-\gamma}$
with probability at least $1/2$ (hence at least $1/4$) against every estimator $\hat{Q}_T$. -/
theorem lowerBound_minimax_explicit (T : ℕ) {ε σBar γ : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1 / 2)
    (hσ : 0 < σBar) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∃ (P₁ P₂ : Fin 1 → Fin 1 → PMF (Fin 1)) (R₁ R₂ : Fin 1 → Fin 1 → ℝ)
      (ℛ₁ ℛ₂ 𝒬₁ 𝒬₂ : Measure ℝ),
      IsProbabilityMeasure ℛ₁ ∧ IsProbabilityMeasure ℛ₂ ∧
      IsProbabilityMeasure 𝒬₁ ∧ IsProbabilityMeasure 𝒬₂ ∧
      MemLp (id : ℝ → ℝ) 2 ℛ₁ ∧ MemLp (id : ℝ → ℝ) 2 ℛ₂ ∧
      (∀ s a, ∫ r, r ∂ℛ₁ = R₁ s a) ∧ (∀ s a, ∫ r, r ∂ℛ₂ = R₂ s a) ∧
      (∀ s a, |R₁ s a| ≤ σBar) ∧ (∀ s a, |R₂ s a| ≤ σBar) ∧
      (∀ s a, ∫ r, (r - R₁ s a) ^ 2 ∂ℛ₁ ≤ σBar ^ 2) ∧
      (∀ s a, ∫ r, (r - R₂ s a) ^ 2 ∂ℛ₂ ≤ σBar ^ 2) ∧
      ∀ (Qhat : (Fin T → ℝ) → (Fin 1 × Fin 1 → ℝ)),
        let ℙ₁ := Measure.pi
          (fun _ : Fin T ↦ (ENNReal.ofReal (1 - ε)) • ℛ₁ + (ENNReal.ofReal ε) • 𝒬₁)
        let ℙ₂ := Measure.pi
          (fun _ : Fin T ↦ (ENNReal.ofReal (1 - ε)) • ℛ₂ + (ENNReal.ofReal ε) • 𝒬₂)
        1 / 2 ≤ max
          (ℙ₁.real {x | (1 / 8 : ℝ) * σBar * Real.sqrt ε / (1 - γ) ≤
            ‖Qhat x - optQValue P₁ R₁ hγ₀ hγ₁‖})
          (ℙ₂.real {x | (1 / 8 : ℝ) * σBar * Real.sqrt ε / (1 - γ) ≤
            ‖Qhat x - optQValue P₂ R₂ hγ₀ hγ₁‖}) := by
  refine ⟨lowerBoundKernel, lowerBoundKernel, lowerBoundReward1 σBar ε, lowerBoundReward2 σBar ε,
    lowerBoundCleanMeasure1 σBar ε, lowerBoundCleanMeasure2 σBar ε,
    lowerBoundAdvMeasure1 σBar ε, lowerBoundAdvMeasure2 σBar ε,
    isProbabilityMeasure_lowerBoundCleanMeasure1 hε₀ hε₁,
    isProbabilityMeasure_lowerBoundCleanMeasure2 hε₀ hε₁,
    isProbabilityMeasure_lowerBoundAdvMeasure1 σBar ε,
    isProbabilityMeasure_lowerBoundAdvMeasure2 σBar ε,
    memLp_lowerBoundCleanMeasure1 σBar ε,
    memLp_lowerBoundCleanMeasure2 σBar ε,
    fun _ _ ↦ integral_lowerBoundCleanMeasure1 hε₀ hε₁,
    fun _ _ ↦ integral_lowerBoundCleanMeasure2 hε₀ hε₁,
    fun _ _ ↦ abs_lowerBoundMean1_le hσ.le hε₁,
    fun _ _ ↦ abs_lowerBoundMean2_le hσ.le hε₁,
    fun _ _ ↦ integral_sq_sub_mean_lowerBoundCleanMeasure1_le hσ.le hε₀ hε₁,
    fun _ _ ↦ integral_sq_sub_mean_lowerBoundCleanMeasure2_le hσ.le hε₀ hε₁, ?_⟩
  intro Qhat
  dsimp only
  have : IsProbabilityMeasure (lowerBoundCleanMeasure1 σBar ε) :=
    isProbabilityMeasure_lowerBoundCleanMeasure1 hε₀ hε₁
  have : IsProbabilityMeasure (lowerBoundAdvMeasure1 σBar ε) :=
    isProbabilityMeasure_lowerBoundAdvMeasure1 σBar ε
  have : IsProbabilityMeasure
      ((ENNReal.ofReal (1 - ε)) • lowerBoundCleanMeasure1 σBar ε +
        (ENNReal.ofReal ε) • lowerBoundAdvMeasure1 σBar ε) :=
    isProbabilityMeasure_huberMixture hε₀ (by linarith)
  set ℙ₁ : Measure (Fin T → ℝ) := Measure.pi (fun _ : Fin T ↦
    (ENNReal.ofReal (1 - ε)) • lowerBoundCleanMeasure1 σBar ε +
      (ENNReal.ofReal ε) • lowerBoundAdvMeasure1 σBar ε)
  set ℙ₂ : Measure (Fin T → ℝ) := Measure.pi (fun _ : Fin T ↦
    (ENNReal.ofReal (1 - ε)) • lowerBoundCleanMeasure2 σBar ε +
      (ENNReal.ofReal ε) • lowerBoundAdvMeasure2 σBar ε)
  have hℙ : ℙ₁ = ℙ₂ := by
    simp only [ℙ₁, ℙ₂, huberMixture_lowerBound_eq hε₀ hε₁]
  set δ : ℝ := (1 / 8 : ℝ) * σBar * Real.sqrt ε / (1 - γ)
  set E₁ : Set (Fin T → ℝ) :=
    {x | δ ≤ ‖Qhat x - optQValue lowerBoundKernel (lowerBoundReward1 σBar ε) hγ₀ hγ₁‖}
  set E₂ : Set (Fin T → ℝ) :=
    {x | δ ≤ ‖Qhat x - optQValue lowerBoundKernel (lowerBoundReward2 σBar ε) hγ₀ hγ₁‖}
  have hunion : E₁ ∪ E₂ = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, E₁, E₂]
    have hgap : σBar * Real.sqrt ε / (2 * (1 - γ)) ≤
        ‖optQValue lowerBoundKernel (lowerBoundReward1 σBar ε) hγ₀ hγ₁ -
          optQValue lowerBoundKernel (lowerBoundReward2 σBar ε) hγ₀ hγ₁‖ :=
      norm_optQValue_lowerBound_sub hσ.le hε₀ hε₁ hγ₀ hγ₁
    have htri :
        ‖optQValue lowerBoundKernel (lowerBoundReward1 σBar ε) hγ₀ hγ₁ -
            optQValue lowerBoundKernel (lowerBoundReward2 σBar ε) hγ₀ hγ₁‖ ≤
          ‖Qhat x - optQValue lowerBoundKernel (lowerBoundReward1 σBar ε) hγ₀ hγ₁‖ +
            ‖Qhat x - optQValue lowerBoundKernel (lowerBoundReward2 σBar ε) hγ₀ hγ₁‖ := by
      calc
        ‖optQValue lowerBoundKernel (lowerBoundReward1 σBar ε) hγ₀ hγ₁ -
            optQValue lowerBoundKernel (lowerBoundReward2 σBar ε) hγ₀ hγ₁‖
          = ‖(optQValue lowerBoundKernel (lowerBoundReward1 σBar ε) hγ₀ hγ₁ - Qhat x) +
              (Qhat x - optQValue lowerBoundKernel (lowerBoundReward2 σBar ε) hγ₀ hγ₁)‖ := by
            congr 1; abel
        _ ≤ ‖optQValue lowerBoundKernel (lowerBoundReward1 σBar ε) hγ₀ hγ₁ - Qhat x‖ +
              ‖Qhat x - optQValue lowerBoundKernel (lowerBoundReward2 σBar ε) hγ₀ hγ₁‖ :=
            norm_add_le _ _
        _ = ‖Qhat x - optQValue lowerBoundKernel (lowerBoundReward1 σBar ε) hγ₀ hγ₁‖ +
              ‖Qhat x - optQValue lowerBoundKernel (lowerBoundReward2 σBar ε) hγ₀ hγ₁‖ := by
            rw [norm_sub_rev]
    have h2δ : 2 * δ ≤ σBar * Real.sqrt ε / (2 * (1 - γ)) := by
      have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
      have hnum : 0 ≤ σBar * Real.sqrt ε := by positivity
      have hdiff : σBar * Real.sqrt ε / (2 * (1 - γ)) - 2 * δ =
          σBar * Real.sqrt ε / (4 * (1 - γ)) := by
        dsimp only [δ]
        field_simp [h1γ.ne']
        ring
      linarith [div_nonneg hnum (show (0 : ℝ) ≤ 4 * (1 - γ) by positivity)]
    by_contra! hnot
    rcases hnot with ⟨h1, h2⟩
    linarith
  have huniv : ℙ₁.real Set.univ = 1 := by simp [Measure.real]
  have hsubadd : 1 ≤ ℙ₁.real E₁ + ℙ₁.real E₂ := by
    calc
      (1 : ℝ) = ℙ₁.real Set.univ := huniv.symm
      _ = ℙ₁.real (E₁ ∪ E₂) := by rw [hunion]
      _ ≤ ℙ₁.real E₁ + ℙ₁.real E₂ := measureReal_union_le E₁ E₂
  rw [← hℙ]
  linarith [le_max_left (ℙ₁.real E₁) (ℙ₁.real E₂), le_max_right (ℙ₁.real E₁) (ℙ₁.real E₂)]

/-- Minimax lower bound (`thm:lowerbnd`): there exists a universal constant $\tilde{c} > 0$ such
that for every sample budget $T$, corruption level $\varepsilon \in [0, 1/2)$, variance bound
$\bar{\sigma} > 0$, and discount factor $\gamma \in [0, 1)$, two one-state, one-action MDPs with
square-integrable (`MemLp id 2`) clean reward distributions in the Huber-contaminated model class
force minimax error at least $\tilde{c}\bar{\sigma}\sqrt{\varepsilon}/(1-\gamma)$ with
probability at least $1/2$ (hence at least $1/4$). -/
theorem lowerBound_minimax :
    ∃ c : ℝ, 0 < c ∧
      ∀ (T : ℕ) {ε σBar γ : ℝ}, 0 ≤ ε → ε < 1 / 2 → 0 < σBar →
        ∀ (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1),
        ∃ (P₁ P₂ : Fin 1 → Fin 1 → PMF (Fin 1)) (R₁ R₂ : Fin 1 → Fin 1 → ℝ)
          (ℛ₁ ℛ₂ 𝒬₁ 𝒬₂ : Measure ℝ),
          IsProbabilityMeasure ℛ₁ ∧ IsProbabilityMeasure ℛ₂ ∧
          IsProbabilityMeasure 𝒬₁ ∧ IsProbabilityMeasure 𝒬₂ ∧
          MemLp (id : ℝ → ℝ) 2 ℛ₁ ∧ MemLp (id : ℝ → ℝ) 2 ℛ₂ ∧
          (∀ s a, ∫ r, r ∂ℛ₁ = R₁ s a) ∧ (∀ s a, ∫ r, r ∂ℛ₂ = R₂ s a) ∧
          (∀ s a, |R₁ s a| ≤ σBar) ∧ (∀ s a, |R₂ s a| ≤ σBar) ∧
          (∀ s a, ∫ r, (r - R₁ s a) ^ 2 ∂ℛ₁ ≤ σBar ^ 2) ∧
          (∀ s a, ∫ r, (r - R₂ s a) ^ 2 ∂ℛ₂ ≤ σBar ^ 2) ∧
          ∀ (Qhat : (Fin T → ℝ) → (Fin 1 × Fin 1 → ℝ)),
            let ℙ₁ := Measure.pi
              (fun _ : Fin T ↦ (ENNReal.ofReal (1 - ε)) • ℛ₁ + (ENNReal.ofReal ε) • 𝒬₁)
            let ℙ₂ := Measure.pi
              (fun _ : Fin T ↦ (ENNReal.ofReal (1 - ε)) • ℛ₂ + (ENNReal.ofReal ε) • 𝒬₂)
            1 / 2 ≤ max
              (ℙ₁.real {x | c * σBar * Real.sqrt ε / (1 - γ) ≤
                ‖Qhat x - optQValue P₁ R₁ hγ₀ hγ₁‖})
              (ℙ₂.real {x | c * σBar * Real.sqrt ε / (1 - γ) ≤
                ‖Qhat x - optQValue P₂ R₂ hγ₀ hγ₁‖}) :=
  ⟨1 / 8, by norm_num, fun T {_ _ _} hε₀ hε₁ hσ hγ₀ hγ₁ ↦
    lowerBound_minimax_explicit T hε₀ hε₁ hσ hγ₀ hγ₁⟩

/-- Non-vacuity witness instantiating `lowerBound_minimax` at $\varepsilon = 1/8$,
$\bar{\sigma} = 2$, $\gamma = 1/2$, and $T = 10$, yielding a strictly positive error threshold
and nontrivial optimal $Q$-value separation. -/
theorem nonVacuity_lowerBound_minimax :
    ∃ (c : ℝ) (P₁ P₂ : Fin 1 → Fin 1 → PMF (Fin 1)) (R₁ R₂ : Fin 1 → Fin 1 → ℝ)
      (ℛ₁ ℛ₂ 𝒬₁ 𝒬₂ : Measure ℝ),
      0 < c * 2 * Real.sqrt (1 / 8) / (1 - 1 / 2) ∧
      IsProbabilityMeasure ℛ₁ ∧ IsProbabilityMeasure ℛ₂ ∧
      IsProbabilityMeasure 𝒬₁ ∧ IsProbabilityMeasure 𝒬₂ ∧
      MemLp (id : ℝ → ℝ) 2 ℛ₁ ∧ MemLp (id : ℝ → ℝ) 2 ℛ₂ ∧
      (∀ s a, ∫ r, r ∂ℛ₁ = R₁ s a) ∧ (∀ s a, ∫ r, r ∂ℛ₂ = R₂ s a) ∧
      (∀ s a, |R₁ s a| ≤ 2) ∧ (∀ s a, |R₂ s a| ≤ 2) ∧
      (∀ s a, ∫ r, (r - R₁ s a) ^ 2 ∂ℛ₁ ≤ 2 ^ 2) ∧
      (∀ s a, ∫ r, (r - R₂ s a) ^ 2 ∂ℛ₂ ≤ 2 ^ 2) ∧
      ∀ (Qhat : (Fin 10 → ℝ) → (Fin 1 × Fin 1 → ℝ)),
        let ℙ₁ := Measure.pi
          (fun _ : Fin 10 ↦ (ENNReal.ofReal (1 - 1 / 8)) • ℛ₁ + (ENNReal.ofReal (1 / 8)) • 𝒬₁)
        let ℙ₂ := Measure.pi
          (fun _ : Fin 10 ↦ (ENNReal.ofReal (1 - 1 / 8)) • ℛ₂ + (ENNReal.ofReal (1 / 8)) • 𝒬₂)
        1 / 2 ≤ max
          (ℙ₁.real {x | c * 2 * Real.sqrt (1 / 8) / (1 - 1 / 2) ≤
            ‖Qhat x - optQValue P₁ R₁ (γ := 1 / 2) (by norm_num) (by norm_num)‖})
          (ℙ₂.real {x | c * 2 * Real.sqrt (1 / 8) / (1 - 1 / 2) ≤
            ‖Qhat x - optQValue P₂ R₂ (γ := 1 / 2) (by norm_num) (by norm_num)‖}) := by
  obtain ⟨c, hc₀, hmin⟩ := lowerBound_minimax
  obtain ⟨P₁, P₂, R₁, R₂, ℛ₁, ℛ₂, 𝒬₁, 𝒬₂, hP₁, hP₂, hQ₁, hQ₂, hL₁, hL₂, hm₁, hm₂, hb₁, hb₂,
    hv₁, hv₂, hbound⟩ := hmin 10 (ε := 1 / 8) (σBar := 2) (γ := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hpos : 0 < c * 2 * Real.sqrt (1 / 8) / (1 - 1 / 2) := by positivity
  exact ⟨c, P₁, P₂, R₁, R₂, ℛ₁, ℛ₂, 𝒬₁, 𝒬₂, hpos, hP₁, hP₂, hQ₁, hQ₂, hL₁, hL₂, hm₁, hm₂,
    hb₁, hb₂, hv₁, hv₂, hbound⟩

end Papers.arxiv_2509_08933

end
end
