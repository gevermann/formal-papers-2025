module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josselin Garnier, Laurent Mertz, "A control
   variate method based on polynomial approximation of Brownian path", arXiv:2511.08021,
   https://arxiv.org/abs/2511.08021v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_08021.ControlVariateOptimization
public import PaperLib.Probability.MonteCarlo.Multilevel.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.IdentDistrib

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance

/-!
# Multilevel Control Variate Estimator and Complexity Analysis

Formalizes Section 5 (`sec:multi`, lines 1493--1564) of Garnier and Mertz (`arXiv:2511.08021v1`)
under standard Lean axioms, generalizing the two-level control variate method to $L \ge 1$ levels:
1. `paperMLMCEstimator` (`eq:defIMMpML`), `paperMLMCCost`, `paperMLMCErrorBound`
   (`eq:error_multilevel`), $L = 1, 2$ specializations, and bridges to `randomMLMCEstimator`.
2. `integral_paperMLMC_telescoping`, `paperMLMC_bias_eq`, `variance_paperMLMC_eq`,
   `meanSquaredError_paperMLMC_eq`, `meanSquaredError_paperMLMC_le_of_levelTarget`, and
   `meanSquaredError_paperMLMC_le`.
3. `sum_range_pred_le_mul_max`, `paperMLMC_asymptotic_dominance`,
   `paperMLMC_asymptotic_dominance_nat`, and `paperMLMC_two_level_reduction_witness` (`-6 / 7`).
4. `concrete_gaussian_paperMLMC_witness` and `concrete_gaussian_paperMLMC_coupled_witness`
   on `Measure.infinitePi`.

## Source correspondence & errata

- Section 5 (`sec:multi`, lines 1493--1564). Errata: None.
-/

public section

namespace Papers.arxiv_2511_08021

open MeasureTheory Finset Filter ProbabilityTheory
open scoped Topology ENNReal NNReal

private lemma mul_rpow_sq' {c h p : ℝ} (hh : 0 ≤ h) : (c * h ^ p) ^ 2 = c ^ 2 * h ^ (2 * p) := by
  rw [mul_pow, ← Real.rpow_natCast (h ^ p) 2, ← Real.rpow_mul hh]; congr 2; ring

private lemma sq_le_mul_rpow_two' {b c h p : ℝ} (hh : 0 ≤ h) (hb : |b| ≤ c * h ^ p) :
    b ^ 2 ≤ c ^ 2 * h ^ (2 * p) := by
  linarith [pow_le_pow_left₀ (abs_nonneg b) hb 2, sq_abs b, mul_rpow_sq' (c := c) (p := p) hh]

private lemma int_sq_le_of_sqrt_le' {I c h p : ℝ} (hI : 0 ≤ I) (hh : 0 ≤ h)
    (hle : I ^ (1 / 2 : ℝ) ≤ c * h ^ p) : I ≤ c ^ 2 * h ^ (2 * p) := by
  have hsq : I = (I ^ (1 / 2 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast (I ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hI]; norm_num
  linarith [pow_le_pow_left₀ (Real.rpow_nonneg hI _) hle 2, mul_rpow_sq' (c := c) (p := p) hh]

section MultilevelEstimator

/-- The $L$-level multilevel control variate estimator (`eq:defIMMpML`, guarded at `L = 0`). -/
noncomputable def paperMLMCEstimator (L : ℕ) (M : ℕ → ℕ) (Yc : ℕ → ℝ) (Yp Yh : ℕ → ℕ → ℝ) : ℝ :=
  if L = 0 then 0 else mcSampleMean (M (L - 1)) Yc +
    ∑ ℓ ∈ range (L - 1), mcSampleMean (M ℓ) (fun m ↦ Yp ℓ m - Yh ℓ m)

/-- Definitional expansion of `paperMLMCEstimator`. -/
lemma paperMLMCEstimator_def (L : ℕ) (M : ℕ → ℕ) (Yc : ℕ → ℝ) (Yp Yh : ℕ → ℕ → ℝ) :
    paperMLMCEstimator L M Yc Yp Yh = if L = 0 then 0 else mcSampleMean (M (L - 1)) Yc +
      ∑ ℓ ∈ range (L - 1), mcSampleMean (M ℓ) (fun m ↦ Yp ℓ m - Yh ℓ m) := by rfl

/-- At `L = 0` levels, `paperMLMCEstimator` vanishes. -/
@[simp, grind =] lemma paperMLMCEstimator_zero (M : ℕ → ℕ) (Yc : ℕ → ℝ) (Yp Yh : ℕ → ℕ → ℝ) :
    paperMLMCEstimator 0 M Yc Yp Yh = 0 := by simp [paperMLMCEstimator_def]

/-- Evaluation of `paperMLMCEstimator` at `L + 1` levels. -/
@[simp, grind =] lemma paperMLMCEstimator_succ (L : ℕ) (M : ℕ → ℕ) (Yc : ℕ → ℝ)
    (Yp Yh : ℕ → ℕ → ℝ) : paperMLMCEstimator (L + 1) M Yc Yp Yh =
      mcSampleMean (M L) Yc + ∑ ℓ ∈ range L, mcSampleMean (M ℓ) (fun m ↦ Yp ℓ m - Yh ℓ m) := by
  simp [paperMLMCEstimator_def]

/-- Unfolding of `paperMLMCEstimator` for `1 ≤ L`. -/
lemma paperMLMCEstimator_of_pos {L : ℕ} (hL : 1 ≤ L) (M : ℕ → ℕ) (Yc : ℕ → ℝ)
    (Yp Yh : ℕ → ℕ → ℝ) : paperMLMCEstimator L M Yc Yp Yh = mcSampleMean (M (L - 1)) Yc +
      ∑ ℓ ∈ range (L - 1), mcSampleMean (M ℓ) (fun m ↦ Yp ℓ m - Yh ℓ m) := by
  simp [paperMLMCEstimator_def, Nat.ne_of_gt hL]

/-- At `L = 1`, `paperMLMCEstimator` coincides with `stdMCEstimator (M 0) Yc`. -/
theorem paperMLMCEstimator_one_eq_stdMCEstimator (M : ℕ → ℕ) (Yc : ℕ → ℝ) (Yp Yh : ℕ → ℕ → ℝ) :
    paperMLMCEstimator 1 M Yc Yp Yh = stdMCEstimator (M 0) Yc := by
  rw [paperMLMCEstimator_of_pos (by omega), stdMCEstimator_def]; simp

/-- At `L = 2`, `paperMLMCEstimator` equals `cvEstimator (M 1) (M 0) Yc (Yp 0) (Yh 0)`. -/
theorem paperMLMCEstimator_two_eq_cvEstimator (M : ℕ → ℕ) (Yc : ℕ → ℝ) (Yp Yh : ℕ → ℕ → ℝ) :
    paperMLMCEstimator 2 M Yc Yp Yh = cvEstimator (M 1) (M 0) Yc (Yp 0) (Yh 0) := by
  rw [paperMLMCEstimator_of_pos (by omega), cvEstimator_def]; simp

/-- Combined level-`ℓ` random sample in `paperMLMCEstimator`. -/
def paperMLMCLevelSample {Ω : Type*} (L : ℕ) (Yc : ℕ → Ω → ℝ) (Yp Yh : ℕ → ℕ → Ω → ℝ)
    (ℓ m : ℕ) (ω : Ω) : ℝ := if ℓ = L - 1 then Yc m ω else Yp ℓ m ω - Yh ℓ m ω

/-- Definitional expansion of `paperMLMCLevelSample`. -/
lemma paperMLMCLevelSample_def {Ω : Type*} (L : ℕ) (Yc : ℕ → Ω → ℝ) (Yp Yh : ℕ → ℕ → Ω → ℝ)
    (ℓ m : ℕ) (ω : Ω) : paperMLMCLevelSample L Yc Yp Yh ℓ m ω =
      if ℓ = L - 1 then Yc m ω else Yp ℓ m ω - Yh ℓ m ω := by rfl

/-- Evaluation of `paperMLMCLevelSample` at the coarsest level `L - 1`. -/
@[simp, grind =] lemma paperMLMCLevelSample_top {Ω : Type*} (L : ℕ) (Yc : ℕ → Ω → ℝ)
    (Yp Yh : ℕ → ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    paperMLMCLevelSample L Yc Yp Yh (L - 1) m ω = Yc m ω := by simp [paperMLMCLevelSample_def]

/-- Evaluation of `paperMLMCLevelSample` at a coupled difference level `ℓ < L - 1`. -/
@[simp, grind =] lemma paperMLMCLevelSample_of_lt {Ω : Type*} {L ℓ : ℕ} (hℓ : ℓ < L - 1)
    (Yc : ℕ → Ω → ℝ) (Yp Yh : ℕ → ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    paperMLMCLevelSample L Yc Yp Yh ℓ m ω = Yp ℓ m ω - Yh ℓ m ω := by
  simp [paperMLMCLevelSample_def, hℓ.ne]

/-- Identification of `paperMLMCEstimator` with `ProbabilityTheory.randomMLMCEstimator`. -/
theorem paperMLMCEstimator_eq_randomMLMCEstimator {Ω : Type*} (L : ℕ) (M : ℕ → ℕ)
    (Yc : ℕ → Ω → ℝ) (Yp Yh : ℕ → ℕ → Ω → ℝ) (ω : Ω) :
    paperMLMCEstimator L M (fun m ↦ Yc m ω) (fun ℓ m ↦ Yp ℓ m ω) (fun ℓ m ↦ Yh ℓ m ω) =
      randomMLMCEstimator L M (paperMLMCLevelSample L Yc Yp Yh) ω := by
  rcases L with _ | k
  · simp [randomMLMCEstimator_apply]
  · rw [paperMLMCEstimator_succ, randomMLMCEstimator_apply, sum_range_succ, add_comm]
    simp only [mcSampleMean_apply]; congr 1
    · refine sum_congr rfl fun ℓ hℓ ↦ ?_; rw [mem_range] at hℓ; congr 1
      exact sum_congr rfl fun m _ ↦ (paperMLMCLevelSample_of_lt (by omega) _ _ _ m ω).symm
    · congr 1; exact sum_congr rfl fun m _ ↦ (paperMLMCLevelSample_top (k + 1) _ _ _ m ω).symm

/-- Reversed-level representation of `paperMLMCEstimator` as `randomMLMCEstimator`. -/
theorem paperMLMCEstimator_eq_randomMLMCEstimator_rev {Ω : Type*} (L : ℕ) (M : ℕ → ℕ)
    (Yc : ℕ → Ω → ℝ) (Yp Yh : ℕ → ℕ → Ω → ℝ) (ω : Ω) :
    paperMLMCEstimator L M (fun m ↦ Yc m ω) (fun ℓ m ↦ Yp ℓ m ω) (fun ℓ m ↦ Yh ℓ m ω) =
      randomMLMCEstimator L (fun k ↦ M (L - 1 - k))
        (fun k m ω' ↦ paperMLMCLevelSample L Yc Yp Yh (L - 1 - k) m ω') ω := by
  rw [paperMLMCEstimator_eq_randomMLMCEstimator, randomMLMCEstimator_apply,
    randomMLMCEstimator_apply]
  exact (sum_range_reflect (fun ℓ ↦ (M ℓ : ℝ)⁻¹ *
    ∑ m ∈ range (M ℓ), paperMLMCLevelSample L Yc Yp Yh ℓ m ω) L).symm

/-- Computational cost $\mathcal{C} = \sum_{\ell=0}^{L-1} M_\ell / h_\ell$. -/
noncomputable def paperMLMCCost (L : ℕ) (h : ℕ → ℝ) (M : ℕ → ℕ) : ℝ :=
  ∑ ℓ ∈ range L, (M ℓ : ℝ) / h ℓ

/-- Evaluation formula for `paperMLMCCost`. -/
@[simp, grind =] lemma paperMLMCCost_apply (L : ℕ) (h : ℕ → ℝ) (M : ℕ → ℕ) :
    paperMLMCCost L h M = ∑ ℓ ∈ range L, (M ℓ : ℝ) / h ℓ := by rfl

/-- At `L = 1`, `paperMLMCCost` equals `stdMCCost (h 0) (M 0)`. -/
theorem paperMLMCCost_one_eq_stdMCCost (h : ℕ → ℝ) (M : ℕ → ℕ) :
    paperMLMCCost 1 h M = stdMCCost (h 0) (M 0 : ℝ) := by simp [stdMCCost_apply]

/-- At `L = 2`, `paperMLMCCost` equals `cvCost (h 1) (h 0) (M 1) (M 0)`. -/
theorem paperMLMCCost_two_eq_cvCost (h : ℕ → ℝ) (M : ℕ → ℕ) :
    paperMLMCCost 2 h M = cvCost (h 1) (h 0) (M 1 : ℝ) (M 0 : ℝ) := by
  simp [cvCost_apply, sum_range_succ, add_comm]

/-- Nonnegativity of `paperMLMCCost` when `h ℓ ≥ 0` for `ℓ < L`. -/
theorem paperMLMCCost_nonneg {L : ℕ} {h : ℕ → ℝ} (hh : ∀ ℓ < L, 0 ≤ h ℓ) (M : ℕ → ℕ) :
    0 ≤ paperMLMCCost L h M :=
  sum_nonneg fun ℓ hℓ ↦ div_nonneg (Nat.cast_nonneg _) (hh ℓ (mem_range.mp hℓ))

/-- Normalized quadratic error bound (`eq:error_multilevel`, guarded to `0` at `L = 0`). -/
noncomputable def paperMLMCErrorBound (L : ℕ) (α : ℝ) (γ h : ℕ → ℝ) (M : ℕ → ℕ) : ℝ :=
  if L = 0 then 0 else (h 0) ^ (2 * α) + 1 / (M (L - 1) : ℝ) +
    ∑ ℓ ∈ range (L - 1), ((h ℓ) ^ (2 * γ ℓ) + (h (ℓ + 1)) ^ (2 * γ (ℓ + 1))) / (M ℓ : ℝ)

/-- Definitional expansion of `paperMLMCErrorBound`. -/
lemma paperMLMCErrorBound_def (L : ℕ) (α : ℝ) (γ h : ℕ → ℝ) (M : ℕ → ℕ) :
    paperMLMCErrorBound L α γ h M = if L = 0 then 0 else (h 0) ^ (2 * α) + 1 / (M (L - 1) : ℝ) +
      ∑ ℓ ∈ range (L - 1), ((h ℓ) ^ (2 * γ ℓ) + (h (ℓ + 1)) ^ (2 * γ (ℓ + 1))) / (M ℓ : ℝ) := by
  rfl

/-- At `L = 0` levels, `paperMLMCErrorBound` vanishes. -/
@[simp, grind =] lemma paperMLMCErrorBound_zero (α : ℝ) (γ h : ℕ → ℝ) (M : ℕ → ℕ) :
    paperMLMCErrorBound 0 α γ h M = 0 := by simp [paperMLMCErrorBound_def]

/-- Evaluation of `paperMLMCErrorBound` at `L + 1` levels. -/
@[simp, grind =] lemma paperMLMCErrorBound_succ (L : ℕ) (α : ℝ) (γ h : ℕ → ℝ) (M : ℕ → ℕ) :
    paperMLMCErrorBound (L + 1) α γ h M = (h 0) ^ (2 * α) + 1 / (M L : ℝ) +
      ∑ ℓ ∈ range L, ((h ℓ) ^ (2 * γ ℓ) + (h (ℓ + 1)) ^ (2 * γ (ℓ + 1))) / (M ℓ : ℝ) := by
  simp [paperMLMCErrorBound_def]

/-- Unfolding of `paperMLMCErrorBound` for `1 ≤ L`. -/
lemma paperMLMCErrorBound_of_pos {L : ℕ} (hL : 1 ≤ L) (α : ℝ) (γ h : ℕ → ℝ) (M : ℕ → ℕ) :
    paperMLMCErrorBound L α γ h M = (h 0) ^ (2 * α) + 1 / (M (L - 1) : ℝ) +
      ∑ ℓ ∈ range (L - 1), ((h ℓ) ^ (2 * γ ℓ) + (h (ℓ + 1)) ^ (2 * γ (ℓ + 1))) / (M ℓ : ℝ) := by
  simp [paperMLMCErrorBound_def, Nat.ne_of_gt hL]

/-- At `L = 1`, `paperMLMCErrorBound` equals `stdMCErrorBound α (h 0) (M 0)`. -/
theorem paperMLMCErrorBound_one_eq_stdMCErrorBound (α : ℝ) (γ h : ℕ → ℝ) (M : ℕ → ℕ) :
    paperMLMCErrorBound 1 α γ h M = stdMCErrorBound α (h 0) (M 0 : ℝ) := by
  rw [paperMLMCErrorBound_of_pos (by omega)]; simp [stdMCErrorBound_apply]

/-- At `L = 2`, `paperMLMCErrorBound` equals
`cvErrorBound α (γ 0) (γ 1) (h 1) (h 0) (M 1) (M 0)`. -/
theorem paperMLMCErrorBound_two_eq_cvErrorBound (α : ℝ) (γ h : ℕ → ℝ) (M : ℕ → ℕ) :
    paperMLMCErrorBound 2 α γ h M =
      cvErrorBound α (γ 0) (γ 1) (h 1) (h 0) (M 1 : ℝ) (M 0 : ℝ) := by
  rw [paperMLMCErrorBound_of_pos (by omega)]
  simp only [Nat.reduceSub, range_one, sum_singleton, zero_add, cvErrorBound_apply]; ring_nf

/-- Nonnegativity of `paperMLMCErrorBound` when `h ℓ ≥ 0` for `ℓ < L`. -/
theorem paperMLMCErrorBound_nonneg {L : ℕ} {α : ℝ} {γ h : ℕ → ℝ} (hh : ∀ ℓ < L, 0 ≤ h ℓ)
    (M : ℕ → ℕ) : 0 ≤ paperMLMCErrorBound L α γ h M := by
  rcases eq_or_ne L 0 with rfl | hL0
  · simp
  · rw [paperMLMCErrorBound_of_pos (Nat.one_le_iff_ne_zero.mpr hL0)]
    refine add_nonneg (add_nonneg (Real.rpow_nonneg (hh 0 (by omega)) _) (by positivity))
      (sum_nonneg fun ℓ hℓ ↦ div_nonneg (add_nonneg
        (Real.rpow_nonneg (hh ℓ (by rw [mem_range] at hℓ; omega)) _)
        (Real.rpow_nonneg (hh (ℓ + 1) (by rw [mem_range] at hℓ; omega)) _)) (Nat.cast_nonneg _))

end MultilevelEstimator

section MultilevelBiasVarianceMSE

private lemma memLp_paperMLMC {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {L : ℕ} {M : ℕ → ℕ} {Xcheck : ℕ → Ω → E} {Xp Xhat : ℕ → ℕ → Ω → E}
    {F : E → ℝ} (hF : Measurable F) (hFc : MemLp (fun ω ↦ F (Xcheck 0 ω)) 2 P)
    (hFp : ∀ ℓ < L - 1, MemLp (fun ω ↦ F (Xp ℓ 0 ω)) 2 P)
    (hFh : ∀ ℓ < L - 1, MemLp (fun ω ↦ F (Xhat ℓ 0 ω)) 2 P)
    (hIc : ∀ m < M (L - 1), IdentDistrib (Xcheck m) (Xcheck 0) P P) (hIp : ∀ ℓ < L - 1, ∀ m < M ℓ,
      IdentDistrib (fun ω ↦ (Xp ℓ m ω, Xhat ℓ m ω)) (fun ω ↦ (Xp ℓ 0 ω, Xhat ℓ 0 ω)) P P) :
    ∀ ℓ < L, ∀ m < M ℓ, MemLp (paperMLMCLevelSample L (fun m' ω ↦ F (Xcheck m' ω))
      (fun ℓ' m' ω ↦ F (Xp ℓ' m' ω)) (fun ℓ' m' ω ↦ F (Xhat ℓ' m' ω)) ℓ m) 2 P := by
  intro ℓ hℓ m hm; rcases eq_or_lt_of_le (by omega : ℓ ≤ L - 1) with rfl | hlt
  · rw [show paperMLMCLevelSample L (fun m' ω ↦ F (Xcheck m' ω)) _ _ (L - 1) m =
        fun ω ↦ F (Xcheck m ω) from funext fun ω ↦ paperMLMCLevelSample_top L _ _ _ m ω]
    exact ((hIc m hm).comp hF).symm.memLp_snd hFc
  · rw [show paperMLMCLevelSample L (fun m' ω ↦ F (Xcheck m' ω)) (fun ℓ' m' ω ↦ F (Xp ℓ' m' ω))
        (fun ℓ' m' ω ↦ F (Xhat ℓ' m' ω)) ℓ m = fun ω ↦ F (Xp ℓ m ω) - F (Xhat ℓ m ω) from
        funext fun ω ↦ paperMLMCLevelSample_of_lt hlt _ _ _ m ω]
    exact (((hIp ℓ hlt m hm).comp measurable_fst |>.comp hF).symm.memLp_snd (hFp ℓ hlt)).sub
      (((hIp ℓ hlt m hm).comp measurable_snd |>.comp hF).symm.memLp_snd (hFh ℓ hlt))

/-- Telescoping expectation identity for `L` integrable level representatives `Xref`, obtained
from `ProbabilityTheory.integral_sum_mlmcLevelDiff_eq`. -/
theorem integral_paperMLMC_telescoping {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℕ} (hL : 1 ≤ L) {Xref : ℕ → Ω → E} {F : E → ℝ}
    (hint : ∀ ℓ < L, Integrable (fun ω ↦ F (Xref ℓ ω)) P) :
    ∫ ω, F (Xref 0 ω) ∂P = ∫ ω, F (Xref (L - 1) ω) ∂P +
      ∑ ℓ ∈ range (L - 1), ∫ ω, (F (Xref ℓ ω) - F (Xref (ℓ + 1) ω)) ∂P := by
  rcases L with _ | n
  · omega
  · let qHat : ℕ → Ω → ℝ := fun k ω ↦ F (Xref (n - k) ω)
    have htel := integral_sum_mlmcLevelDiff_eq hL (fun k hk ↦ hint (n - k) (by omega))
      (qHat := qHat)
    rw [show (fun ω ↦ qHat (n + 1 - 1) ω) = fun ω ↦ F (Xref 0 ω) by ext ω; simp [qHat],
      sum_range_succ', show ∫ ω, mlmcLevelDiff qHat 0 ω ∂P = ∫ ω, F (Xref n ω) ∂P by
        simp [qHat], add_comm] at htel
    simp only [Nat.add_sub_cancel]; rw [htel]; congr 1
    rw [← sum_range_reflect (fun ℓ ↦ ∫ ω, mlmcLevelDiff qHat (ℓ + 1) ω ∂P) n]
    refine sum_congr rfl fun ℓ hℓ ↦ ?_; rw [mem_range] at hℓ; congr 1; ext ω
    rw [mlmcLevelDiff_succ]; simp only [qHat, show n - (n - 1 - ℓ + 1) = ℓ by omega,
      show n - (n - 1 - ℓ) = ℓ + 1 by omega]

/-- Telescoping bias identity for `paperMLMCEstimator` (`2 ≤ L`), derived from
`ProbabilityTheory.integral_randomMLMCEstimator_eq`. -/
theorem paperMLMC_bias_eq {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℕ} (hL : 2 ≤ L)
    {M : ℕ → ℕ} (hM : ∀ ℓ < L, 0 < M ℓ) {Xcheck : ℕ → Ω → E} {Xp Xhat : ℕ → ℕ → Ω → E}
    {X : Ω → E} {F : E → ℝ} (hFc : Integrable (fun ω ↦ F (Xcheck 0 ω)) P)
    (hFp : ∀ ℓ < L - 1, Integrable (fun ω ↦ F (Xp ℓ 0 ω)) P)
    (hFh : ∀ ℓ < L - 1, Integrable (fun ω ↦ F (Xhat ℓ 0 ω)) P)
    (hIc : ∀ m < M (L - 1), IdentDistrib (fun ω ↦ F (Xcheck m ω)) (fun ω ↦ F (Xcheck 0 ω)) P P)
    (hIp : ∀ ℓ < L - 1, ∀ m < M ℓ, IdentDistrib (fun ω ↦ F (Xp ℓ m ω)) (fun ω ↦ F (Xp ℓ 0 ω)) P P)
    (hIh : ∀ ℓ < L - 1, ∀ m < M ℓ,
      IdentDistrib (fun ω ↦ F (Xhat ℓ m ω)) (fun ω ↦ F (Xhat ℓ 0 ω)) P P)
    (hIhp : ∀ ℓ, ℓ + 2 < L →
      IdentDistrib (fun ω ↦ F (Xhat ℓ 0 ω)) (fun ω ↦ F (Xp (ℓ + 1) 0 ω)) P P)
    (hIhc : IdentDistrib (fun ω ↦ F (Xhat (L - 2) 0 ω)) (fun ω ↦ F (Xcheck 0 ω)) P P) :
    estimatorBias (fun ω ↦ paperMLMCEstimator L M (fun m ↦ F (Xcheck m ω))
        (fun ℓ m ↦ F (Xp ℓ m ω)) (fun ℓ m ↦ F (Xhat ℓ m ω))) (∫ ω, F (X ω) ∂P) P =
      ∫ ω, F (Xp 0 0 ω) ∂P - ∫ ω, F (X ω) ∂P := by
  let Xref : ℕ → Ω → E := fun ℓ ω ↦ if ℓ = L - 1 then Xcheck 0 ω else Xp ℓ 0 ω
  have htop : Xref (L - 1) = Xcheck 0 := by ext ω; simp [Xref]
  have hlt : ∀ ℓ < L - 1, Xref ℓ = Xp ℓ 0 := fun ℓ h ↦ by
    ext ω; dsimp [Xref]; split_ifs <;> first | omega | rfl
  let qHat : ℕ → Ω → ℝ := fun k ω ↦ F (Xref (L - 1 - k) ω)
  let Yrev : ℕ → ℕ → Ω → ℝ := fun k m ω ↦ paperMLMCLevelSample L (fun m' ω' ↦ F (Xcheck m' ω'))
    (fun ℓ' m' ω' ↦ F (Xp ℓ' m' ω')) (fun ℓ' m' ω' ↦ F (Xhat ℓ' m' ω')) (L - 1 - k) m ω
  have hY_lt : ∀ {k}, k ≠ 0 → k < L → ∀ m, Yrev k m =
      fun ω ↦ F (Xp (L - 1 - k) m ω) - F (Xhat (L - 1 - k) m ω) := fun hk0 _ m ↦
    funext fun ω ↦ paperMLMCLevelSample_of_lt (by omega) _ _ _ m ω
  have hint_est := integral_randomMLMCEstimator_eq (L := L) (N := fun k ↦ M (L - 1 - k))
    (Y := Yrev) (qHat := qHat) (by omega) (fun k hk ↦ hM (L - 1 - k) (by omega))
    (fun k hk ↦ by
      rcases eq_or_lt_of_le (by omega : L - 1 - k ≤ L - 1) with heq | h
      · simpa [qHat, heq, htop] using hFc
      · simpa [qHat, hlt _ h] using hFp _ h)
    (fun k hk m hm ↦ by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp only [Yrev, Nat.sub_zero, paperMLMCLevelSample_top]
        exact (hIc m hm).symm.integrable_snd hFc
      · rw [hY_lt hk0 hk m]
        exact ((hIp _ (by omega) m hm).symm.integrable_snd (hFp _ (by omega))).sub
          ((hIh _ (by omega) m hm).symm.integrable_snd (hFh _ (by omega))))
    (fun k hk m hm ↦ by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp only [Yrev, Nat.sub_zero, paperMLMCLevelSample_top, mlmcLevelDiff_zero, qHat, htop]
        exact (hIc m hm).integral_eq
      · have hlt_k : L - 1 - k < L - 1 := by omega
        have h_d : mlmcLevelDiff qHat k =
            fun ω ↦ F (Xref (L - 1 - k) ω) - F (Xref (L - 1 - k + 1) ω) := by
          ext ω; rw [mlmcLevelDiff_of_pos qHat (Nat.pos_of_ne_zero hk0)]
          simp only [qHat, show L - 1 - (k - 1) = L - 1 - k + 1 by omega]
        have hstep : Integrable (fun ω ↦ F (Xref (L - 1 - k + 1) ω)) P ∧
            IdentDistrib (fun ω ↦ F (Xhat (L - 1 - k) 0 ω))
              (fun ω ↦ F (Xref (L - 1 - k + 1) ω)) P P := by
          rcases lt_or_eq_of_le (by omega : L - 1 - k + 1 ≤ L - 1) with h1 | h1
          · exact ⟨by simpa [hlt _ h1] using hFp _ h1, by rw [hlt _ h1]; exact hIhp _ (by omega)⟩
          · exact ⟨by simpa [h1, htop] using hFc, by
              rw [h1, htop]; exact (by omega : L - 1 - k = L - 2) ▸ hIhc⟩
        rw [hY_lt hk0 hk m, h_d,
          integral_sub ((hIp _ hlt_k m hm).symm.integrable_snd (hFp _ hlt_k))
            ((hIh _ hlt_k m hm).symm.integrable_snd (hFh _ hlt_k)),
          integral_sub (by simpa [hlt _ hlt_k] using hFp _ hlt_k) hstep.1, hlt _ hlt_k,
          (hIp _ hlt_k m hm).integral_eq, (hIh _ hlt_k m hm).integral_eq, hstep.2.integral_eq])
  simp only [qHat, Nat.sub_self, hlt 0 (by omega)] at hint_est
  rw [estimatorBias_apply, show (fun ω ↦ paperMLMCEstimator L M (fun m ↦ F (Xcheck m ω))
      (fun ℓ m ↦ F (Xp ℓ m ω)) (fun ℓ m ↦ F (Xhat ℓ m ω))) = randomMLMCEstimator L
      (fun k ↦ M (L - 1 - k)) Yrev from funext fun ω ↦
      paperMLMCEstimator_eq_randomMLMCEstimator_rev L M (fun m' ω' ↦ F (Xcheck m' ω'))
        (fun ℓ' m' ω' ↦ F (Xp ℓ' m' ω')) (fun ℓ' m' ω' ↦ F (Xhat ℓ' m' ω')) ω, hint_est]

/-- Exact variance decomposition for `paperMLMCEstimator` (`1 ≤ L`), derived from
`ProbabilityTheory.variance_randomMLMCEstimator_eq`. -/
theorem variance_paperMLMC_eq {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {L : ℕ} (hL : 1 ≤ L) {M : ℕ → ℕ}
    (hM : ∀ ℓ < L, 0 < M ℓ) {Xcheck : ℕ → Ω → E} {Xp Xhat : ℕ → ℕ → Ω → E} {F : E → ℝ}
    (hF : Measurable F) (hFc : MemLp (fun ω ↦ F (Xcheck 0 ω)) 2 P)
    (hFp : ∀ ℓ < L - 1, MemLp (fun ω ↦ F (Xp ℓ 0 ω)) 2 P)
    (hFh : ∀ ℓ < L - 1, MemLp (fun ω ↦ F (Xhat ℓ 0 ω)) 2 P)
    (hIc : ∀ m < M (L - 1), IdentDistrib (Xcheck m) (Xcheck 0) P P) (hIp : ∀ ℓ < L - 1, ∀ m < M ℓ,
      IdentDistrib (fun ω ↦ (Xp ℓ m ω, Xhat ℓ m ω)) (fun ω ↦ (Xp ℓ 0 ω, Xhat ℓ 0 ω)) P P)
    (hic : ∀ i < M (L - 1), ∀ j < M (L - 1), i ≠ j → IndepFun (Xcheck i) (Xcheck j) P)
    (hip : ∀ ℓ₁ < L - 1, ∀ m₁ < M ℓ₁, ∀ ℓ₂ < L - 1, ∀ m₂ < M ℓ₂, (ℓ₁, m₁) ≠ (ℓ₂, m₂) →
      IndepFun (fun ω ↦ (Xp ℓ₁ m₁ ω, Xhat ℓ₁ m₁ ω)) (fun ω ↦ (Xp ℓ₂ m₂ ω, Xhat ℓ₂ m₂ ω)) P)
    (hix : ∀ k < M (L - 1), ∀ ℓ < L - 1, ∀ m < M ℓ,
      IndepFun (Xcheck k) (fun ω ↦ (Xp ℓ m ω, Xhat ℓ m ω)) P) :
    variance (fun ω ↦ paperMLMCEstimator L M (fun m ↦ F (Xcheck m ω))
        (fun ℓ m ↦ F (Xp ℓ m ω)) (fun ℓ m ↦ F (Xhat ℓ m ω))) P =
      variance (fun ω ↦ F (Xcheck 0 ω)) P / (M (L - 1) : ℝ) + ∑ ℓ ∈ range (L - 1),
        variance (fun ω ↦ F (Xp ℓ 0 ω) - F (Xhat ℓ 0 ω)) P / (M ℓ : ℝ) := by
  let Y := paperMLMCLevelSample L (fun m ω ↦ F (Xcheck m ω)) (fun ℓ m ω ↦ F (Xp ℓ m ω))
    (fun ℓ m ω ↦ F (Xhat ℓ m ω))
  let V : ℕ → ℝ := fun ℓ ↦ if ℓ = L - 1 then variance (fun ω ↦ F (Xcheck 0 ω)) P
    else variance (fun ω ↦ F (Xp ℓ 0 ω) - F (Xhat ℓ 0 ω)) P
  have hsub : Measurable (fun z : E × E ↦ F z.1 - F z.2) :=
    (hF.comp measurable_fst).sub (hF.comp measurable_snd)
  have hY_top : ∀ m, Y (L - 1) m = fun ω ↦ F (Xcheck m ω) := fun m ↦
    funext fun ω ↦ paperMLMCLevelSample_top L _ _ _ m ω
  have hY_lt : ∀ ℓ < L - 1, ∀ m, Y ℓ m = fun ω ↦ F (Xp ℓ m ω) - F (Xhat ℓ m ω) := fun ℓ hℓ m ↦
    funext fun ω ↦ paperMLMCLevelSample_of_lt hℓ _ _ _ m ω
  rw [show (fun ω ↦ paperMLMCEstimator L M (fun m ↦ F (Xcheck m ω))
      (fun ℓ m ↦ F (Xp ℓ m ω)) (fun ℓ m ↦ F (Xhat ℓ m ω))) = randomMLMCEstimator L M Y from
      funext fun ω ↦ paperMLMCEstimator_eq_randomMLMCEstimator L M (fun m' ω' ↦ F (Xcheck m' ω'))
        (fun ℓ' m' ω' ↦ F (Xp ℓ' m' ω')) (fun ℓ' m' ω' ↦ F (Xhat ℓ' m' ω')) ω,
    variance_randomMLMCEstimator_eq (Y := Y) (V := V) hM (memLp_paperMLMC hF hFc hFp hFh hIc hIp)
      (fun p hp q hq hpq ↦ by
        simp only [mem_coe, mem_sigma, mem_range] at hp hq
        rcases eq_or_lt_of_le (by omega : p.1 ≤ L - 1) with hp_t | hp_l <;>
          rcases eq_or_lt_of_le (by omega : q.1 ≤ L - 1) with hq_t | hq_l
        · rw [hp_t, hq_t, hY_top, hY_top]
          exact (hic p.2 (hp_t ▸ hp.2) q.2 (hq_t ▸ hq.2) fun heq ↦
            hpq (Sigma.ext (hp_t.trans hq_t.symm) (heq_of_eq (by simp [heq])))).comp hF hF
        · rw [hp_t, hY_top, hY_lt q.1 hq_l]
          exact (hix p.2 (hp_t ▸ hp.2) q.1 hq_l q.2 hq.2).comp hF hsub
        · rw [hq_t, hY_lt p.1 hp_l, hY_top]
          exact ((hix q.2 (hq_t ▸ hq.2) p.1 hp_l p.2 hp.2).comp hF hsub).symm
        · rw [hY_lt p.1 hp_l, hY_lt q.1 hq_l]
          exact (hip p.1 hp_l p.2 hp.2 q.1 hq_l q.2 hq.2 fun heq ↦
            hpq (Sigma.ext (Prod.ext_iff.mp heq).1 (heq_of_eq (Prod.ext_iff.mp heq).2))).comp
            hsub hsub)
      (fun ℓ hℓ m hm ↦ by
        rcases eq_or_lt_of_le (by omega : ℓ ≤ L - 1) with rfl | hlt
        · rw [hY_top m]; simp only [V, ↓reduceIte]; exact ((hIc m hm).comp hF).variance_eq
        · rw [hY_lt ℓ hlt m]; simp only [V, hlt.ne, ↓reduceIte]
          exact ((hIp ℓ hlt m hm).comp hsub).variance_eq)]
  rcases L with _ | n
  · omega
  · rw [sum_range_succ, Nat.add_sub_cancel, add_comm]
    exact congrArg₂ (· + ·) (by simp [V])
      (sum_congr rfl fun ℓ hℓ ↦ by simp [V, (mem_range.mp hℓ).ne])

/-- Exact probability-space mean squared error identity for `paperMLMCEstimator` (`2 ≤ L`). -/
theorem meanSquaredError_paperMLMC_eq {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {L : ℕ} (hL : 2 ≤ L) {M : ℕ → ℕ}
    (hM : ∀ ℓ < L, 0 < M ℓ) {Xcheck : ℕ → Ω → E} {Xp Xhat : ℕ → ℕ → Ω → E} {X : Ω → E}
    {F : E → ℝ} (hF : Measurable F) (hFc : MemLp (fun ω ↦ F (Xcheck 0 ω)) 2 P)
    (hFp : ∀ ℓ < L - 1, MemLp (fun ω ↦ F (Xp ℓ 0 ω)) 2 P)
    (hFh : ∀ ℓ < L - 1, MemLp (fun ω ↦ F (Xhat ℓ 0 ω)) 2 P)
    (hIc : ∀ m < M (L - 1), IdentDistrib (Xcheck m) (Xcheck 0) P P) (hIp : ∀ ℓ < L - 1, ∀ m < M ℓ,
      IdentDistrib (fun ω ↦ (Xp ℓ m ω, Xhat ℓ m ω)) (fun ω ↦ (Xp ℓ 0 ω, Xhat ℓ 0 ω)) P P)
    (hIhp : ∀ ℓ, ℓ + 2 < L →
      IdentDistrib (fun ω ↦ F (Xhat ℓ 0 ω)) (fun ω ↦ F (Xp (ℓ + 1) 0 ω)) P P)
    (hIhc : IdentDistrib (fun ω ↦ F (Xhat (L - 2) 0 ω)) (fun ω ↦ F (Xcheck 0 ω)) P P)
    (hic : ∀ i < M (L - 1), ∀ j < M (L - 1), i ≠ j → IndepFun (Xcheck i) (Xcheck j) P)
    (hip : ∀ ℓ₁ < L - 1, ∀ m₁ < M ℓ₁, ∀ ℓ₂ < L - 1, ∀ m₂ < M ℓ₂, (ℓ₁, m₁) ≠ (ℓ₂, m₂) →
      IndepFun (fun ω ↦ (Xp ℓ₁ m₁ ω, Xhat ℓ₁ m₁ ω)) (fun ω ↦ (Xp ℓ₂ m₂ ω, Xhat ℓ₂ m₂ ω)) P)
    (hix : ∀ k < M (L - 1), ∀ ℓ < L - 1, ∀ m < M ℓ,
      IndepFun (Xcheck k) (fun ω ↦ (Xp ℓ m ω, Xhat ℓ m ω)) P) :
    meanSquaredError (fun ω ↦ paperMLMCEstimator L M (fun m ↦ F (Xcheck m ω))
        (fun ℓ m ↦ F (Xp ℓ m ω)) (fun ℓ m ↦ F (Xhat ℓ m ω))) (∫ ω, F (X ω) ∂P) P =
      (∫ ω, F (Xp 0 0 ω) ∂P - ∫ ω, F (X ω) ∂P) ^ 2 +
        variance (fun ω ↦ F (Xcheck 0 ω)) P / (M (L - 1) : ℝ) + ∑ ℓ ∈ range (L - 1),
          variance (fun ω ↦ F (Xp ℓ 0 ω) - F (Xhat ℓ 0 ω)) P / (M ℓ : ℝ) := by
  have hmem : MemLp (fun ω ↦ paperMLMCEstimator L M (fun m ↦ F (Xcheck m ω))
      (fun ℓ m ↦ F (Xp ℓ m ω)) (fun ℓ m ↦ F (Xhat ℓ m ω))) 2 P := by
    rw [show (fun ω ↦ paperMLMCEstimator L M (fun m ↦ F (Xcheck m ω)) (fun ℓ m ↦ F (Xp ℓ m ω))
        (fun ℓ m ↦ F (Xhat ℓ m ω))) = randomMLMCEstimator L M (paperMLMCLevelSample L
        (fun m ω ↦ F (Xcheck m ω)) (fun ℓ m ω ↦ F (Xp ℓ m ω)) (fun ℓ m ω ↦ F (Xhat ℓ m ω))) from
        funext fun ω ↦ paperMLMCEstimator_eq_randomMLMCEstimator L M
          (fun m' ω' ↦ F (Xcheck m' ω')) (fun ℓ' m' ω' ↦ F (Xp ℓ' m' ω'))
          (fun ℓ' m' ω' ↦ F (Xhat ℓ' m' ω')) ω]
    exact memLp_randomMLMCEstimator (memLp_paperMLMC hF hFc hFp hFh hIc hIp)
  rw [meanSquaredError_eq_variance_add_estimatorBias_sq hmem (∫ ω, F (X ω) ∂P),
    variance_paperMLMC_eq (by omega) hM hF hFc hFp hFh hIc hIp hic hip hix,
    paperMLMC_bias_eq hL hM (hFc.integrable one_le_two)
      (fun ℓ h ↦ (hFp ℓ h).integrable one_le_two) (fun ℓ h ↦ (hFh ℓ h).integrable one_le_two)
      (fun m hm ↦ (hIc m hm).comp hF)
      (fun ℓ h m hm ↦ (hIp ℓ h m hm).comp measurable_fst |>.comp hF)
      (fun ℓ h m hm ↦ (hIp ℓ h m hm).comp measurable_snd |>.comp hF) hIhp hIhc (X := X)]; ring

private lemma variance_diff_le_of_strong {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {P : Measure Ω} [IsProbabilityMeasure P] {Xp Xhat Xex : Ω → E}
    {F : E → ℝ} {L_F C_γ h₁ h₂ γ₁ γ₂ : ℝ} (hL_F : 0 ≤ L_F) (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂)
    (hLip : ∀ x y, |F x - F y| ≤ L_F * ‖x - y‖) (hFp : MemLp (fun ω ↦ F (Xp ω)) 2 P)
    (hFhat : MemLp (fun ω ↦ F (Xhat ω)) 2 P) (hip : Integrable (fun ω ↦ ‖Xp ω - Xex ω‖ ^ 2) P)
    (hih : Integrable (fun ω ↦ ‖Xhat ω - Xex ω‖ ^ 2) P)
    (hsp : (∫ ω, ‖Xp ω - Xex ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤ C_γ * h₁ ^ γ₁)
    (hsh : (∫ ω, ‖Xhat ω - Xex ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤ C_γ * h₂ ^ γ₂) :
    variance (fun ω ↦ F (Xp ω) - F (Xhat ω)) P ≤
      2 * L_F ^ 2 * C_γ ^ 2 * (h₁ ^ (2 * γ₁) + h₂ ^ (2 * γ₂)) := by
  have hdiff : MemLp (fun ω ↦ F (Xp ω) - F (Xhat ω)) 2 P := hFp.sub hFhat
  have hsum : Integrable (fun ω ↦ ‖Xp ω - Xex ω‖ ^ 2 + ‖Xhat ω - Xex ω‖ ^ 2) P := hip.add hih
  have hmono := integral_mono hdiff.integrable_sq (hsum.const_mul (2 * L_F ^ 2)) fun ω ↦ by
    have htri : ‖Xp ω - Xhat ω‖ ≤ ‖Xp ω - Xex ω‖ + ‖Xhat ω - Xex ω‖ := by
      simpa [norm_sub_rev (Xex ω) (Xhat ω)] using
        norm_sub_le_norm_sub_add_norm_sub (Xp ω) (Xex ω) (Xhat ω)
    have hsq : (F (Xp ω) - F (Xhat ω)) ^ 2 ≤
        L_F ^ 2 * (‖Xp ω - Xex ω‖ + ‖Xhat ω - Xex ω‖) ^ 2 := by
      rw [← sq_abs (F (Xp ω) - F (Xhat ω)), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((hLip _ _).trans (mul_le_mul_of_nonneg_left htri hL_F)) 2
    nlinarith [sq_nonneg (‖Xp ω - Xex ω‖ - ‖Xhat ω - Xex ω‖), sq_nonneg L_F]
  rw [integral_const_mul, integral_add hip hih] at hmono
  have hp := int_sq_le_of_sqrt_le' (integral_nonneg fun _ ↦ sq_nonneg _) hh₁ hsp
  have hh := int_sq_le_of_sqrt_le' (integral_nonneg fun _ ↦ sq_nonneg _) hh₂ hsh
  have hbound : ∫ ω, (F (Xp ω) - F (Xhat ω)) ^ 2 ∂P ≤
      2 * L_F ^ 2 * C_γ ^ 2 * (h₁ ^ (2 * γ₁) + h₂ ^ (2 * γ₂)) :=
    hmono.trans ((mul_le_mul_of_nonneg_left (add_le_add hp hh) (by positivity)).trans_eq
      (by ring))
  exact (variance_le_expectation_sq hdiff.aestronglyMeasurable).trans hbound

/-- Quadratic error upper bound (`eq:error_multilevel`) for `paperMLMCEstimator` (`2 ≤ L`)
with level-coupled target references `Xexact : ℕ → Ω → E`. -/
theorem meanSquaredError_paperMLMC_le_of_levelTarget {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [SeminormedAddCommGroup E] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : ℕ} (hL : 2 ≤ L) {M : ℕ → ℕ} (hM : ∀ ℓ < L, 0 < M ℓ) {Xcheck : ℕ → Ω → E}
    {Xp Xhat : ℕ → ℕ → Ω → E} {X : Ω → E} {Xexact : ℕ → Ω → E} {F : E → ℝ}
    {L_F C_α C_γ V₀ α : ℝ} {γ h : ℕ → ℝ} (hL_F : 0 ≤ L_F) (hh : ∀ ℓ < L, 0 ≤ h ℓ)
    (hF : Measurable F) (hLip : ∀ x y, |F x - F y| ≤ L_F * ‖x - y‖)
    (hFc : MemLp (fun ω ↦ F (Xcheck 0 ω)) 2 P)
    (hFp : ∀ ℓ < L - 1, MemLp (fun ω ↦ F (Xp ℓ 0 ω)) 2 P)
    (hFh : ∀ ℓ < L - 1, MemLp (fun ω ↦ F (Xhat ℓ 0 ω)) 2 P)
    (hint_p : ∀ ℓ < L - 1, Integrable (fun ω ↦ ‖Xp ℓ 0 ω - Xexact ℓ ω‖ ^ 2) P)
    (hint_hat : ∀ ℓ < L - 1, Integrable (fun ω ↦ ‖Xhat ℓ 0 ω - Xexact ℓ ω‖ ^ 2) P)
    (hIc : ∀ m < M (L - 1), IdentDistrib (Xcheck m) (Xcheck 0) P P) (hIp : ∀ ℓ < L - 1, ∀ m < M ℓ,
      IdentDistrib (fun ω ↦ (Xp ℓ m ω, Xhat ℓ m ω)) (fun ω ↦ (Xp ℓ 0 ω, Xhat ℓ 0 ω)) P P)
    (hIhp : ∀ ℓ, ℓ + 2 < L →
      IdentDistrib (fun ω ↦ F (Xhat ℓ 0 ω)) (fun ω ↦ F (Xp (ℓ + 1) 0 ω)) P P)
    (hIhc : IdentDistrib (fun ω ↦ F (Xhat (L - 2) 0 ω)) (fun ω ↦ F (Xcheck 0 ω)) P P)
    (hic : ∀ i < M (L - 1), ∀ j < M (L - 1), i ≠ j → IndepFun (Xcheck i) (Xcheck j) P)
    (hip : ∀ ℓ₁ < L - 1, ∀ m₁ < M ℓ₁, ∀ ℓ₂ < L - 1, ∀ m₂ < M ℓ₂, (ℓ₁, m₁) ≠ (ℓ₂, m₂) →
      IndepFun (fun ω ↦ (Xp ℓ₁ m₁ ω, Xhat ℓ₁ m₁ ω)) (fun ω ↦ (Xp ℓ₂ m₂ ω, Xhat ℓ₂ m₂ ω)) P)
    (hix : ∀ k < M (L - 1), ∀ ℓ < L - 1, ∀ m < M ℓ,
      IndepFun (Xcheck k) (fun ω ↦ (Xp ℓ m ω, Xhat ℓ m ω)) P)
    (hweak : |∫ ω, F (Xp 0 0 ω) ∂P - ∫ ω, F (X ω) ∂P| ≤ C_α * (h 0) ^ α)
    (hsp : ∀ ℓ < L - 1, (∫ ω, ‖Xp ℓ 0 ω - Xexact ℓ ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤ C_γ * (h ℓ) ^ (γ ℓ))
    (hsh : ∀ ℓ < L - 1,
      (∫ ω, ‖Xhat ℓ 0 ω - Xexact ℓ ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤ C_γ * (h (ℓ + 1)) ^ (γ (ℓ + 1)))
    (hV₀ : variance (fun ω ↦ F (Xcheck 0 ω)) P ≤ V₀) :
    meanSquaredError (fun ω ↦ paperMLMCEstimator L M (fun m ↦ F (Xcheck m ω))
        (fun ℓ m ↦ F (Xp ℓ m ω)) (fun ℓ m ↦ F (Xhat ℓ m ω))) (∫ ω, F (X ω) ∂P) P ≤
      max (C_α ^ 2) (max V₀ (2 * L_F ^ 2 * C_γ ^ 2)) * paperMLMCErrorBound L α γ h M := by
  rw [meanSquaredError_paperMLMC_eq hL hM hF hFc hFp hFh hIc hIp hIhp hIhc hic hip hix,
    paperMLMCErrorBound_of_pos (by omega)]
  let K : ℝ := max (C_α ^ 2) (max V₀ (2 * L_F ^ 2 * C_γ ^ 2))
  have hK1 : C_α ^ 2 ≤ K := le_max_left _ _
  have hK2 : V₀ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK3 : 2 * L_F ^ 2 * C_γ ^ 2 ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hbias_sq : (∫ ω, F (Xp 0 0 ω) ∂P - ∫ ω, F (X ω) ∂P) ^ 2 ≤ K * (h 0) ^ (2 * α) :=
    (sq_le_mul_rpow_two' (hh 0 (by omega)) hweak).trans
      (mul_le_mul_of_nonneg_right hK1 (Real.rpow_nonneg (hh 0 (by omega)) _))
  have htop_var : variance (fun ω ↦ F (Xcheck 0 ω)) P / (M (L - 1) : ℝ) ≤
      K * (1 / (M (L - 1) : ℝ)) := by
    rw [mul_one_div]; exact div_le_div_of_nonneg_right (hV₀.trans hK2) (Nat.cast_nonneg _)
  have hsum_le : ∑ ℓ ∈ range (L - 1),
      variance (fun ω ↦ F (Xp ℓ 0 ω) - F (Xhat ℓ 0 ω)) P / (M ℓ : ℝ) ≤ K * ∑ ℓ ∈ range (L - 1),
        ((h ℓ) ^ (2 * γ ℓ) + (h (ℓ + 1)) ^ (2 * γ (ℓ + 1))) / (M ℓ : ℝ) := by
    rw [mul_sum]; refine sum_le_sum fun ℓ hℓ ↦ ?_; rw [mem_range] at hℓ
    have hv := (variance_diff_le_of_strong hL_F (hh ℓ (by omega)) (hh (ℓ + 1) (by omega)) hLip
      (hFp ℓ hℓ) (hFh ℓ hℓ) (hint_p ℓ hℓ) (hint_hat ℓ hℓ) (hsp ℓ hℓ) (hsh ℓ hℓ)).trans
      (mul_le_mul_of_nonneg_right hK3 (add_nonneg (Real.rpow_nonneg (hh ℓ (by omega)) _)
        (Real.rpow_nonneg (hh (ℓ + 1) (by omega)) _)))
    exact (div_le_div_of_nonneg_right hv (Nat.cast_nonneg _)).trans_eq (mul_div_assoc K _ _)
  linarith

/-- Quadratic error upper bound (`eq:error_multilevel`) for `paperMLMCEstimator` (`2 ≤ L`)
against a single target variable `X : Ω → E`. -/
theorem meanSquaredError_paperMLMC_le {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [SeminormedAddCommGroup E] {P : Measure Ω} [IsProbabilityMeasure P] {L : ℕ} (hL : 2 ≤ L)
    {M : ℕ → ℕ} (hM : ∀ ℓ < L, 0 < M ℓ) {Xcheck : ℕ → Ω → E} {Xp Xhat : ℕ → ℕ → Ω → E}
    {X : Ω → E} {F : E → ℝ} {L_F C_α C_γ V₀ α : ℝ} {γ h : ℕ → ℝ} (hL_F : 0 ≤ L_F)
    (hh : ∀ ℓ < L, 0 ≤ h ℓ) (hF : Measurable F) (hLip : ∀ x y, |F x - F y| ≤ L_F * ‖x - y‖)
    (hFc : MemLp (fun ω ↦ F (Xcheck 0 ω)) 2 P)
    (hFp : ∀ ℓ < L - 1, MemLp (fun ω ↦ F (Xp ℓ 0 ω)) 2 P)
    (hFh : ∀ ℓ < L - 1, MemLp (fun ω ↦ F (Xhat ℓ 0 ω)) 2 P)
    (hint_p : ∀ ℓ < L - 1, Integrable (fun ω ↦ ‖Xp ℓ 0 ω - X ω‖ ^ 2) P)
    (hint_hat : ∀ ℓ < L - 1, Integrable (fun ω ↦ ‖Xhat ℓ 0 ω - X ω‖ ^ 2) P)
    (hIc : ∀ m < M (L - 1), IdentDistrib (Xcheck m) (Xcheck 0) P P) (hIp : ∀ ℓ < L - 1, ∀ m < M ℓ,
      IdentDistrib (fun ω ↦ (Xp ℓ m ω, Xhat ℓ m ω)) (fun ω ↦ (Xp ℓ 0 ω, Xhat ℓ 0 ω)) P P)
    (hIhp : ∀ ℓ, ℓ + 2 < L →
      IdentDistrib (fun ω ↦ F (Xhat ℓ 0 ω)) (fun ω ↦ F (Xp (ℓ + 1) 0 ω)) P P)
    (hIhc : IdentDistrib (fun ω ↦ F (Xhat (L - 2) 0 ω)) (fun ω ↦ F (Xcheck 0 ω)) P P)
    (hic : ∀ i < M (L - 1), ∀ j < M (L - 1), i ≠ j → IndepFun (Xcheck i) (Xcheck j) P)
    (hip : ∀ ℓ₁ < L - 1, ∀ m₁ < M ℓ₁, ∀ ℓ₂ < L - 1, ∀ m₂ < M ℓ₂, (ℓ₁, m₁) ≠ (ℓ₂, m₂) →
      IndepFun (fun ω ↦ (Xp ℓ₁ m₁ ω, Xhat ℓ₁ m₁ ω)) (fun ω ↦ (Xp ℓ₂ m₂ ω, Xhat ℓ₂ m₂ ω)) P)
    (hix : ∀ k < M (L - 1), ∀ ℓ < L - 1, ∀ m < M ℓ,
      IndepFun (Xcheck k) (fun ω ↦ (Xp ℓ m ω, Xhat ℓ m ω)) P)
    (hweak : |∫ ω, F (Xp 0 0 ω) ∂P - ∫ ω, F (X ω) ∂P| ≤ C_α * (h 0) ^ α)
    (hsp : ∀ ℓ < L - 1, (∫ ω, ‖Xp ℓ 0 ω - X ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤ C_γ * (h ℓ) ^ (γ ℓ))
    (hsh : ∀ ℓ < L - 1,
      (∫ ω, ‖Xhat ℓ 0 ω - X ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) ≤ C_γ * (h (ℓ + 1)) ^ (γ (ℓ + 1)))
    (hV₀ : variance (fun ω ↦ F (Xcheck 0 ω)) P ≤ V₀) :
    meanSquaredError (fun ω ↦ paperMLMCEstimator L M (fun m ↦ F (Xcheck m ω))
        (fun ℓ m ↦ F (Xp ℓ m ω)) (fun ℓ m ↦ F (Xhat ℓ m ω))) (∫ ω, F (X ω) ∂P) P ≤
      max (C_α ^ 2) (max V₀ (2 * L_F ^ 2 * C_γ ^ 2)) * paperMLMCErrorBound L α γ h M :=
  meanSquaredError_paperMLMC_le_of_levelTarget (Xexact := fun _ ↦ X) hL hM hL_F hh hF hLip hFc hFp
    hFh hint_p hint_hat hIc hIp hIhp hIhc hic hip hix hweak hsp hsh hV₀

end MultilevelBiasVarianceMSE

section TwoLevelAsymptoticReduction

/-- Any finite sum `∑ ℓ ∈ range (L - 1), T ℓ` (`2 ≤ L`) is bounded above by `(L - 1) * T ℓstar`
for a maximizing index `ℓstar < L - 1`. -/
theorem sum_range_pred_le_mul_max {L : ℕ} (hL : 2 ≤ L) (T : ℕ → ℝ) :
    ∃ ℓstar < L - 1, ∑ ℓ ∈ range (L - 1), T ℓ ≤ ((L - 1 : ℕ) : ℝ) * T ℓstar := by
  obtain ⟨ℓstar, hℓstar, hmax⟩ := exists_max_image (range (L - 1)) T ⟨0, mem_range.mpr (by omega)⟩
  exact ⟨ℓstar, mem_range.mp hℓstar,
    (sum_le_sum fun ℓ h ↦ hmax ℓ h).trans_eq (by simp [card_range, nsmul_eq_mul])⟩

/-- Power-law step size `h_ℓ(C) = C ^ (-x ℓ)`. -/
noncomputable def paperMLMCPowerStep (x : ℕ → ℝ) (C : ℝ) (ℓ : ℕ) : ℝ := C ^ (-x ℓ)

/-- Evaluation formula for `paperMLMCPowerStep`. -/
@[simp, grind =] lemma paperMLMCPowerStep_apply (x : ℕ → ℝ) (C : ℝ) (ℓ : ℕ) :
    paperMLMCPowerStep x C ℓ = C ^ (-x ℓ) := by rfl

/-- Power-law continuous sample count `M_ℓ(C) = C ^ (1 - x ℓ)`. -/
noncomputable def paperMLMCPowerSamples (x : ℕ → ℝ) (C : ℝ) (ℓ : ℕ) : ℝ := C ^ (1 - x ℓ)

/-- Evaluation formula for `paperMLMCPowerSamples`. -/
@[simp, grind =] lemma paperMLMCPowerSamples_apply (x : ℕ → ℝ) (C : ℝ) (ℓ : ℕ) :
    paperMLMCPowerSamples x C ℓ = C ^ (1 - x ℓ) := by rfl

/-- Discrete ceiling sample count `⌈C ^ (1 - x ℓ)⌉₊` for the power-law hierarchy. -/
noncomputable def paperMLMCPowerMNat (x : ℕ → ℝ) (C : ℝ) (ℓ : ℕ) : ℕ :=
  ⌈paperMLMCPowerSamples x C ℓ⌉₊

/-- Evaluation formula for `paperMLMCPowerMNat`. -/
@[simp, grind =] lemma paperMLMCPowerMNat_apply (x : ℕ → ℝ) (C : ℝ) (ℓ : ℕ) :
    paperMLMCPowerMNat x C ℓ = ⌈C ^ (1 - x ℓ)⌉₊ := by rfl

/-- Asymptotic decay exponent of level `ℓ` under `h_ℓ = C ^ (-x ℓ), M_ℓ = C ^ (1 - x ℓ)`. -/
def paperMLMCLevelExponent (γ x : ℕ → ℝ) (ℓ : ℕ) : ℝ :=
  min (1 - x ℓ + 2 * γ ℓ * x ℓ) (1 - x ℓ + 2 * γ (ℓ + 1) * x (ℓ + 1))

/-- Evaluation formula for `paperMLMCLevelExponent`. -/
@[simp, grind =] lemma paperMLMCLevelExponent_apply (γ x : ℕ → ℝ) (ℓ : ℕ) :
    paperMLMCLevelExponent γ x ℓ =
      min (1 - x ℓ + 2 * γ ℓ * x ℓ) (1 - x ℓ + 2 * γ (ℓ + 1) * x (ℓ + 1)) := by rfl

/-- Continuous power-law cost equals `(L : ℝ) * C` for `0 < C`. -/
theorem sum_paperMLMCPowerSamples_div_step_eq (L : ℕ) (x : ℕ → ℝ) {C : ℝ} (hC : 0 < C) :
    ∑ ℓ ∈ range L, paperMLMCPowerSamples x C ℓ / paperMLMCPowerStep x C ℓ = (L : ℝ) * C := by
  rw [sum_congr rfl fun ℓ _ ↦ by
    rw [paperMLMCPowerSamples_apply, paperMLMCPowerStep_apply, ← Real.rpow_sub hC,
      show 1 - x ℓ - -x ℓ = 1 by ring, Real.rpow_one]]
  simp [card_range, nsmul_eq_mul]

/-- Discrete ceiling sample counts satisfy `1 ≤ paperMLMCPowerMNat x C ℓ` (`0 < C`) and
`paperMLMCCost L (paperMLMCPowerStep x C) (paperMLMCPowerMNat x C) ≤ 2 * L * C`
when `1 ≤ C` and `x ℓ ≤ 1`. -/
theorem paperMLMCCost_powerMNat_le {L : ℕ} (x : ℕ → ℝ) (hx : ∀ ℓ < L, x ℓ ≤ 1)
    {C : ℝ} (hC : 1 ≤ C) : (∀ ℓ < L, 1 ≤ paperMLMCPowerMNat x C ℓ) ∧
      paperMLMCCost L (paperMLMCPowerStep x C) (paperMLMCPowerMNat x C) ≤ 2 * (L : ℝ) * C := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  refine ⟨fun ℓ _ ↦ Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hC0 _), ?_⟩
  rw [paperMLMCCost_apply]
  refine (sum_le_sum fun ℓ hℓ ↦ show (paperMLMCPowerMNat x C ℓ : ℝ) /
      paperMLMCPowerStep x C ℓ ≤ 2 * C from ?_).trans_eq
      (by simp [card_range, nsmul_eq_mul]; ring)
  have hinv : (C ^ (-x ℓ))⁻¹ ≤ C := by
    rw [← Real.rpow_neg hC0.le, neg_neg]
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hC (hx ℓ (mem_range.mp hℓ))
  have h1 : (paperMLMCPowerMNat x C ℓ : ℝ) / paperMLMCPowerStep x C ℓ ≤
      (paperMLMCPowerSamples x C ℓ + 1) / paperMLMCPowerStep x C ℓ :=
    div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (Real.rpow_nonneg hC0.le _)).le
      (Real.rpow_pos_of_pos hC0 _).le
  rw [add_div, one_div, paperMLMCPowerSamples_apply, paperMLMCPowerStep_apply,
    ← Real.rpow_sub hC0, show 1 - x ℓ - -x ℓ = 1 by ring, Real.rpow_one] at h1
  rw [paperMLMCPowerStep_apply]
  linarith

private noncomputable def powerTerm (γ x : ℕ → ℝ) (C : ℝ) (ℓ : ℕ) : ℝ :=
  ((paperMLMCPowerStep x C ℓ) ^ (2 * γ ℓ) +
    (paperMLMCPowerStep x C (ℓ + 1)) ^ (2 * γ (ℓ + 1))) / paperMLMCPowerSamples x C ℓ

private noncomputable def powerTermNat (γ x : ℕ → ℝ) (C : ℝ) (ℓ : ℕ) : ℝ :=
  ((paperMLMCPowerStep x C ℓ) ^ (2 * γ ℓ) +
    (paperMLMCPowerStep x C (ℓ + 1)) ^ (2 * γ (ℓ + 1))) / (paperMLMCPowerMNat x C ℓ : ℝ)

private lemma powerTerm_eq {γ x : ℕ → ℝ} {C : ℝ} (hC : 0 < C) (ℓ : ℕ) : powerTerm γ x C ℓ =
    C ^ (-(1 - x ℓ + 2 * γ ℓ * x ℓ)) + C ^ (-(1 - x ℓ + 2 * γ (ℓ + 1) * x (ℓ + 1))) := by
  dsimp [powerTerm]
  rw [paperMLMCPowerStep_apply, paperMLMCPowerStep_apply, paperMLMCPowerSamples_apply,
    ← Real.rpow_mul hC.le, ← Real.rpow_mul hC.le, add_div, ← Real.rpow_sub hC, ← Real.rpow_sub hC]
  congr 2 <;> ring

private lemma powerTerm_lower {γ x : ℕ → ℝ} {C : ℝ} (hC : 0 < C) (ℓ : ℕ) :
    C ^ (-paperMLMCLevelExponent γ x ℓ) ≤ powerTerm γ x C ℓ := by
  rw [powerTerm_eq hC ℓ, paperMLMCLevelExponent_apply]
  rcases le_total (1 - x ℓ + 2 * γ ℓ * x ℓ) (1 - x ℓ + 2 * γ (ℓ + 1) * x (ℓ + 1)) with h | h
  · rw [min_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg hC.le _)
  · rw [min_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg hC.le _)

private lemma powerTerm_upper {γ x : ℕ → ℝ} {C : ℝ} (hC : 1 ≤ C) (ℓ : ℕ) :
    powerTerm γ x C ℓ ≤ 2 * C ^ (-paperMLMCLevelExponent γ x ℓ) := by
  rw [powerTerm_eq (zero_lt_one.trans_le hC) ℓ, paperMLMCLevelExponent_apply]
  exact (add_le_add (Real.rpow_le_rpow_of_exponent_le hC (neg_le_neg (min_le_left _ _)))
    (Real.rpow_le_rpow_of_exponent_le hC (neg_le_neg (min_le_right _ _)))).trans_eq (by ring)

private lemma powerTerm_pos {γ x : ℕ → ℝ} {C : ℝ} (hC : 0 < C) (ℓ : ℕ) : 0 < powerTerm γ x C ℓ :=
  lt_of_lt_of_le (Real.rpow_pos_of_pos hC _) (@powerTerm_lower γ x C hC ℓ)

private lemma powerTerm_ratio_tendsto_zero {γ x : ℕ → ℝ} {ℓ ℓstar : ℕ}
    (hlt : paperMLMCLevelExponent γ x ℓstar < paperMLMCLevelExponent γ x ℓ) :
    Tendsto (fun C : ℝ ↦ powerTerm γ x C ℓ / powerTerm γ x C ℓstar) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using (tendsto_rpow_neg_atTop (sub_pos.mpr hlt)).const_mul (2 : ℝ))
    (eventually_ge_atTop (1 : ℝ) |>.mono fun C hC ↦
      div_nonneg (powerTerm_pos (by linarith) ℓ).le (powerTerm_pos (by linarith) ℓstar).le)
    (eventually_ge_atTop (1 : ℝ) |>.mono fun C hC ↦ by
      have hC0 : 0 < C := zero_lt_one.trans_le hC
      refine (div_le_div₀ (by positivity) (@powerTerm_upper γ x C hC ℓ)
        (Real.rpow_pos_of_pos hC0 _) (@powerTerm_lower γ x C hC0 ℓstar)).trans_eq ?_
      rw [mul_div_assoc, ← Real.rpow_sub hC0]; congr 2; ring)

private lemma tendsto_powerTermNat_div_powerTerm {γ x : ℕ → ℝ} {ℓ : ℕ} (hx : x ℓ < 1) :
    Tendsto (fun C : ℝ ↦ powerTermNat γ x C ℓ / powerTerm γ x C ℓ) atTop (𝓝 1) := by
  have hM : Tendsto (fun C : ℝ ↦ (paperMLMCPowerMNat x C ℓ : ℝ) / paperMLMCPowerSamples x C ℓ)
      atTop (𝓝 1) := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_rpow_neg_atTop (sub_pos.mpr hx)))
    (eventually_gt_atTop (0 : ℝ) |>.mono fun C hC ↦
      (one_le_div (Real.rpow_pos_of_pos hC _)).mpr (Nat.le_ceil _))
    (eventually_gt_atTop (0 : ℝ) |>.mono fun C hC ↦ by
      have hpos : 0 < paperMLMCPowerSamples x C ℓ := Real.rpow_pos_of_pos hC _
      have h1 := div_le_div_of_nonneg_right (Nat.ceil_lt_add_one hpos.le).le hpos.le
      rwa [add_div, div_self hpos.ne', one_div, paperMLMCPowerSamples_apply,
        ← Real.rpow_neg hC.le] at h1)
  have hM_inv : Tendsto (fun C : ℝ ↦
      ((paperMLMCPowerMNat x C ℓ : ℝ) / paperMLMCPowerSamples x C ℓ)⁻¹) atTop (𝓝 1) := by
    simpa only [inv_one] using hM.inv₀ one_ne_zero
  refine hM_inv.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun C hC ↦ ?_)
  have hn : 0 < (paperMLMCPowerStep x C ℓ) ^ (2 * γ ℓ) +
      (paperMLMCPowerStep x C (ℓ + 1)) ^ (2 * γ (ℓ + 1)) :=
    add_pos (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hC _) _)
      (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hC _) _)
  have hM0 : 0 < (paperMLMCPowerMNat x C ℓ : ℝ) :=
    Nat.cast_pos.mpr (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hC _))
  dsimp [powerTermNat, powerTerm]
  field_simp [hn.ne', hM0.ne', (Real.rpow_pos_of_pos hC (1 - x ℓ)).ne']

private lemma tendsto_sum_div_dominant {n ℓstar : ℕ} (hℓstar : ℓstar < n) (f : ℝ → ℕ → ℝ)
    (hpos : ∀ {C : ℝ}, 0 < C → 0 < f C ℓstar)
    (hoff : ∀ ℓ ∈ (range n).erase ℓstar, Tendsto (fun C ↦ f C ℓ / f C ℓstar) atTop (𝓝 0)) :
    Tendsto (fun C ↦ (∑ ℓ ∈ range n, f C ℓ) / f C ℓstar) atTop (𝓝 1) := by
  have hsum : Tendsto (fun C ↦ ∑ ℓ ∈ (range n).erase ℓstar, f C ℓ / f C ℓstar) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum _ hoff
  exact ((tendsto_const_nhds.add hsum).congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun C hC ↦ by
    rw [← add_sum_erase (range n) (f C) (mem_range.mpr hℓstar), add_div,
      div_self (hpos hC).ne', sum_div])).trans (by norm_num)

/-- Non-asymptotic envelope and asymptotic dominance for the power-law coupling sum when
`ℓstar < L - 1` has strictly smallest decay exponent `paperMLMCLevelExponent γ x ℓstar`. -/
theorem paperMLMC_asymptotic_dominance {L : ℕ} {γ x : ℕ → ℝ} {ℓstar : ℕ} (hℓstar : ℓstar < L - 1)
    (hdom : ∀ ℓ < L - 1, ℓ ≠ ℓstar →
      paperMLMCLevelExponent γ x ℓstar < paperMLMCLevelExponent γ x ℓ) :
    (∀ C : ℝ, 1 ≤ C → ∑ ℓ ∈ range (L - 1), ((paperMLMCPowerStep x C ℓ) ^ (2 * γ ℓ) +
          (paperMLMCPowerStep x C (ℓ + 1)) ^ (2 * γ (ℓ + 1))) / paperMLMCPowerSamples x C ℓ ≤
      2 * ((L - 1 : ℕ) : ℝ) * C ^ (-paperMLMCLevelExponent γ x ℓstar)) ∧
    Tendsto (fun C : ℝ ↦ (∑ ℓ ∈ range (L - 1), ((paperMLMCPowerStep x C ℓ) ^ (2 * γ ℓ) +
          (paperMLMCPowerStep x C (ℓ + 1)) ^ (2 * γ (ℓ + 1))) / paperMLMCPowerSamples x C ℓ) /
      (((paperMLMCPowerStep x C ℓstar) ^ (2 * γ ℓstar) + (paperMLMCPowerStep x C (ℓstar + 1)) ^
          (2 * γ (ℓstar + 1))) / paperMLMCPowerSamples x C ℓstar)) atTop (𝓝 1) := by
  refine ⟨fun C hC ↦ ?_, tendsto_sum_div_dominant hℓstar (fun C ℓ ↦ powerTerm γ x C ℓ)
    (fun hC ↦ powerTerm_pos hC ℓstar) fun ℓ hℓ ↦ powerTerm_ratio_tendsto_zero
      (hdom ℓ (mem_range.mp (mem_erase.mp hℓ).2) (mem_erase.mp hℓ).1)⟩
  have hle : ∀ ℓ ∈ range (L - 1),
      paperMLMCLevelExponent γ x ℓstar ≤ paperMLMCLevelExponent γ x ℓ := fun ℓ hℓ ↦
    if h : ℓ = ℓstar then h ▸ le_rfl else (hdom ℓ (mem_range.mp hℓ) h).le
  refine (sum_le_sum fun ℓ hℓ ↦ (@powerTerm_upper γ x C hC ℓ).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hC (neg_le_neg (hle ℓ hℓ)))
      zero_le_two)).trans_eq (by simp [card_range, nsmul_eq_mul]; ring)

/-- Discrete ceiling version of `paperMLMC_asymptotic_dominance` when `x ℓ < 1` for
`ℓ < L - 1`. -/
theorem paperMLMC_asymptotic_dominance_nat {L : ℕ} {γ x : ℕ → ℝ}
    (hx : ∀ ℓ < L - 1, x ℓ < 1) {ℓstar : ℕ} (hℓstar : ℓstar < L - 1)
    (hdom : ∀ ℓ < L - 1, ℓ ≠ ℓstar →
      paperMLMCLevelExponent γ x ℓstar < paperMLMCLevelExponent γ x ℓ) :
    Tendsto (fun C : ℝ ↦ (∑ ℓ ∈ range (L - 1), ((paperMLMCPowerStep x C ℓ) ^ (2 * γ ℓ) +
          (paperMLMCPowerStep x C (ℓ + 1)) ^ (2 * γ (ℓ + 1))) / (paperMLMCPowerMNat x C ℓ : ℝ)) /
      (((paperMLMCPowerStep x C ℓstar) ^ (2 * γ ℓstar) + (paperMLMCPowerStep x C (ℓstar + 1)) ^
          (2 * γ (ℓstar + 1))) / (paperMLMCPowerMNat x C ℓstar : ℝ))) atTop (𝓝 1) := by
  have hT := fun ℓ hℓ ↦ tendsto_powerTermNat_div_powerTerm (γ := γ) (hx ℓ hℓ)
  have h_inv₀ : Tendsto (fun C : ℝ ↦ (powerTermNat γ x C ℓstar / powerTerm γ x C ℓstar)⁻¹)
      atTop (𝓝 1) := by simpa only [inv_one] using (hT ℓstar hℓstar).inv₀ one_ne_zero
  have h_inv : Tendsto (fun C : ℝ ↦ powerTerm γ x C ℓstar / powerTermNat γ x C ℓstar)
      atTop (𝓝 1) := h_inv₀.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun C _ ↦ by rw [inv_div])
  refine tendsto_sum_div_dominant hℓstar (fun C ℓ ↦ powerTermNat γ x C ℓ)
    (fun {C} hC ↦ div_pos (add_pos (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hC _) _)
      (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hC _) _))
      (Nat.cast_pos.mpr (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hC _)))) fun ℓ hℓ ↦ ?_
  have hlt_r : ℓ < L - 1 := mem_range.mp (mem_erase.mp hℓ).2
  have hprod : Tendsto (fun C : ℝ ↦ (powerTermNat γ x C ℓ / powerTerm γ x C ℓ) *
      (powerTerm γ x C ℓ / powerTerm γ x C ℓstar) *
      (powerTerm γ x C ℓstar / powerTermNat γ x C ℓstar)) atTop (𝓝 0) := by
    simpa only [one_mul, mul_zero, zero_mul] using ((hT ℓ hlt_r).mul
      (powerTerm_ratio_tendsto_zero (hdom ℓ hlt_r (mem_erase.mp hℓ).1))).mul h_inv
  refine hprod.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun C hC ↦ ?_)
  rw [div_mul_div_cancel₀ (@powerTerm_pos γ x C hC ℓ).ne',
    div_mul_div_cancel₀ (@powerTerm_pos γ x C hC ℓstar).ne']

/-- Concrete `L = 3` two-level reduction witness with `α = 1`, `γ = (1/2, 1, 1)`, and
`x = (3/7, 5/14, 1/7)`: level `ℓ = 1` strictly dominates `ℓ = 0` asymptotically and
`paperMLMCErrorBound ≤ 6 * C ^ (-6 / 7)` under cost `≤ 6 * C`. -/
theorem paperMLMC_two_level_reduction_witness :
    let γ : ℕ → ℝ := fun ℓ ↦ if ℓ = 0 then 1 / 2 else 1
    let x : ℕ → ℝ := fun ℓ ↦ if ℓ = 0 then 3 / 7 else if ℓ = 1 then 5 / 14 else 1 / 7
    (∀ C : ℝ, 1 < C → 0 < paperMLMCPowerStep x C 0 ∧
      paperMLMCPowerStep x C 0 < paperMLMCPowerStep x C 1 ∧
      paperMLMCPowerStep x C 1 < paperMLMCPowerStep x C 2) ∧
    (∀ C : ℝ, 1 ≤ C → (∀ ℓ < 3, 1 ≤ paperMLMCPowerMNat x C ℓ) ∧
      paperMLMCCost 3 (paperMLMCPowerStep x C) (paperMLMCPowerMNat x C) ≤ 6 * C ∧
      paperMLMCErrorBound 3 1 γ (paperMLMCPowerStep x C) (paperMLMCPowerMNat x C) ≤
        6 * C ^ (-6 / 7 : ℝ)) ∧
    Tendsto (fun C : ℝ ↦ (∑ ℓ ∈ range 2, ((paperMLMCPowerStep x C ℓ) ^ (2 * γ ℓ) +
          (paperMLMCPowerStep x C (ℓ + 1)) ^ (2 * γ (ℓ + 1))) / (paperMLMCPowerMNat x C ℓ : ℝ)) /
      (((paperMLMCPowerStep x C 1) ^ (2 * γ 1) + (paperMLMCPowerStep x C 2) ^ (2 * γ 2)) /
        (paperMLMCPowerMNat x C 1 : ℝ))) atTop (𝓝 1) := by
  intro γ x
  have hx_le : ∀ ℓ < 3, x ℓ ≤ 1 := fun ℓ _ ↦ by rcases ℓ with _ | _ | _ <;> simp [x] <;> norm_num
  have hx_lt : ∀ ℓ < 2, x ℓ < 1 := fun ℓ _ ↦ by rcases ℓ with _ | _ | _ <;> simp [x] <;> norm_num
  obtain ⟨hx0, hx1, hx2, hγ0, hγ1, hγ2⟩ :
      x 0 = 3 / 7 ∧ x 1 = 5 / 14 ∧ x 2 = 1 / 7 ∧ γ 0 = 1 / 2 ∧ γ 1 = 1 ∧ γ 2 = 1 := by simp [x, γ]
  clear_value γ x
  have hdom : ∀ ℓ < 2, ℓ ≠ 1 → paperMLMCLevelExponent γ x 1 < paperMLMCLevelExponent γ x ℓ :=
    fun ℓ _ _ ↦ by
      obtain rfl : ℓ = 0 := by omega
      simp only [paperMLMCLevelExponent_apply, hx0, hx1, hx2, hγ0, hγ1, hγ2]; norm_num
  refine ⟨fun C hC ↦ ⟨Real.rpow_pos_of_pos (zero_lt_one.trans hC) _,
    Real.rpow_lt_rpow_of_exponent_lt hC (by rw [hx0, hx1]; norm_num),
    Real.rpow_lt_rpow_of_exponent_lt hC (by rw [hx1, hx2]; norm_num)⟩, fun C hC ↦ ?_,
    paperMLMC_asymptotic_dominance_nat (L := 3) (γ := γ) (x := x) hx_lt (by omega) hdom⟩
  have hcost := paperMLMCCost_powerMNat_le (L := 3) x hx_le hC
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hdom_cont := (paperMLMC_asymptotic_dominance (L := 3) (by omega) hdom).1 C hC
  rw [show paperMLMCLevelExponent γ x 1 = 13 / 14 by
    simp only [paperMLMCLevelExponent_apply, hx1, hx2, hγ1, hγ2]; norm_num] at hdom_cont
  have hsum_nat : ∑ ℓ ∈ range 2, ((paperMLMCPowerStep x C ℓ) ^ (2 * γ ℓ) +
        (paperMLMCPowerStep x C (ℓ + 1)) ^ (2 * γ (ℓ + 1))) / (paperMLMCPowerMNat x C ℓ : ℝ) ≤
      4 * C ^ (-6 / 7 : ℝ) := by
    refine (sum_le_sum fun ℓ _ ↦ div_le_div_of_nonneg_left (add_nonneg (Real.rpow_nonneg
      (Real.rpow_nonneg hC0.le _) _) (Real.rpow_nonneg (Real.rpow_nonneg hC0.le _) _))
      (Real.rpow_pos_of_pos hC0 _) (Nat.le_ceil _)).trans (hdom_cont.trans ?_)
    calc 2 * ((3 - 1 : ℕ) : ℝ) * C ^ (-(13 / 14 : ℝ)) = 4 * C ^ (-(13 / 14 : ℝ)) := by norm_num
      _ ≤ 4 * C ^ (-6 / 7 : ℝ) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hC (by norm_num)) zero_le_four
  have hbias : (paperMLMCPowerStep x C 0) ^ (2 * (1 : ℝ)) = C ^ (-6 / 7 : ℝ) := by
    rw [paperMLMCPowerStep_apply, ← Real.rpow_mul hC0.le, hx0]; congr 1; norm_num
  have htop : 1 / (paperMLMCPowerMNat x C 2 : ℝ) ≤ C ^ (-6 / 7 : ℝ) :=
    (div_le_div_of_nonneg_left zero_le_one (Real.rpow_pos_of_pos hC0 _) (Nat.le_ceil _)).trans_eq
      (by rw [one_div, ← Real.rpow_neg hC0.le, hx2]; congr 1; norm_num)
  refine ⟨hcost.1, hcost.2.trans_eq (by ring), ?_⟩
  rw [paperMLMCErrorBound_of_pos (by omega)]; simp only [Nat.reduceSub]; linarith

end TwoLevelAsymptoticReduction

section GaussianConcreteWitness

private noncomputable def gaussProd : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1

private instance instIsProbabilityMeasureGaussProd : IsProbabilityMeasure gaussProd :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1))

private lemma hasLaw_eval_gaussProd (n : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ ω n) (gaussianReal 0 1) gaussProd :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) n).hasLaw

private lemma memLp_eval_gaussProd (n : ℕ) : MemLp (fun ω : ℕ → ℝ ↦ ω n) 2 gaussProd :=
  (memLp_id_gaussianReal 2).comp_measurePreserving
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) n)

private lemma integrable_sq_const_add_mul_gaussProd (b a : ℝ) (n : ℕ) :
    Integrable (fun ω : ℕ → ℝ ↦ (b + a * ω n) ^ 2) gaussProd :=
  ((memLp_const b).add ((memLp_eval_gaussProd n).const_mul a)).integrable_sq

private lemma integral_eval_gaussProd (n : ℕ) : ∫ ω : ℕ → ℝ, ω n ∂gaussProd = 0 := by
  have h := hasLaw_eval_gaussProd n
  calc ∫ ω : ℕ → ℝ, ω n ∂gaussProd
      = ∫ x : ℝ, id x ∂(Measure.map (fun ω : ℕ → ℝ ↦ ω n) gaussProd) :=
        (integral_map h.aemeasurable aestronglyMeasurable_id).symm
    _ = ∫ x : ℝ, id x ∂(gaussianReal 0 1) := by rw [h.map_eq]
    _ = 0 := integral_id_gaussianReal

private lemma variance_eval_gaussProd (n : ℕ) : variance (fun ω : ℕ → ℝ ↦ ω n) gaussProd = 1 := by
  simpa [variance_id_gaussianReal] using ((hasLaw_eval_gaussProd n).identDistrib
    (MeasurePreserving.id (gaussianReal 0 1)).hasLaw).variance_eq

private lemma integral_sq_add_mul_gaussProd (c s : ℝ) (n : ℕ) :
    ∫ ω : ℕ → ℝ, (c + s * ω n) ^ 2 ∂gaussProd = c ^ 2 + s ^ 2 := by
  have hi1 : Integrable (fun _ : ℕ → ℝ ↦ c ^ 2) gaussProd := integrable_const _
  have hi2 : Integrable (fun ω : ℕ → ℝ ↦ 2 * c * s * ω n) gaussProd :=
    ((memLp_eval_gaussProd n).integrable one_le_two).const_mul _
  have hi3 : Integrable (fun ω : ℕ → ℝ ↦ s ^ 2 * (ω n) ^ 2) gaussProd :=
    (memLp_eval_gaussProd n).integrable_sq.const_mul _
  have hsq : ∫ ω : ℕ → ℝ, (ω n) ^ 2 ∂gaussProd = 1 := by
    simpa [integral_eval_gaussProd] using
      (variance_eq_integral (measurable_pi_apply n).aemeasurable).symm.trans
        (variance_eval_gaussProd n)
  have hfun : (fun ω : ℕ → ℝ ↦ (c + s * ω n) ^ 2) =
      fun ω ↦ ((fun _ : ℕ → ℝ ↦ c ^ 2) + fun ω : ℕ → ℝ ↦ 2 * c * s * ω n) ω +
        (fun ω : ℕ → ℝ ↦ s ^ 2 * (ω n) ^ 2) ω := by ext ω; simp only [Pi.add_apply]; ring
  rw [hfun, integral_add (hi1.add hi2) hi3,
    show (fun ω : ℕ → ℝ ↦ ((fun _ : ℕ → ℝ ↦ c ^ 2) + fun ω : ℕ → ℝ ↦ 2 * c * s * ω n) ω) =
      fun ω ↦ (fun _ : ℕ → ℝ ↦ c ^ 2) ω + (fun ω : ℕ → ℝ ↦ 2 * c * s * ω n) ω from rfl,
    integral_add hi1 hi2, integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_const_mul, integral_eval_gaussProd, hsq, mul_zero, add_zero, mul_one]

private lemma variance_lc2_gaussProd {i j : ℕ} (hij : i ≠ j) (b c d : ℝ) :
    variance (fun ω : ℕ → ℝ ↦ c * ω i + b + d * ω j) gaussProd = c ^ 2 + d ^ 2 := by
  let Y₁ : (ℕ → ℝ) → ℝ := fun ω ↦ c * ω i + b
  let Y₂ : (ℕ → ℝ) → ℝ := fun ω ↦ d * ω j
  have hi : IndepFun Y₁ Y₂ gaussProd :=
    ((iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id).indepFun hij).comp
      (φ := fun x : ℝ ↦ c * x + b) (ψ := fun x : ℝ ↦ d * x) (by fun_prop) (by fun_prop)
  have hv1 : variance Y₁ gaussProd = c ^ 2 := by
    dsimp [Y₁]; rw [variance_add_const ((measurable_pi_apply i).const_mul _).aestronglyMeasurable,
      variance_const_mul, variance_eval_gaussProd, mul_one]
  have hv : variance (Y₁ + Y₂) gaussProd = variance Y₁ gaussProd + variance Y₂ gaussProd :=
    hi.variance_add (((memLp_eval_gaussProd i).const_mul _).add (memLp_const _))
      ((memLp_eval_gaussProd j).const_mul _)
  rw [show (fun ω : ℕ → ℝ ↦ c * ω i + b + d * ω j) = Y₁ + Y₂ from rfl, hv, hv1,
    variance_const_mul, variance_eval_gaussProd, mul_one]

private def witnessCheckBase (m : ℕ) : ℕ := 4 * m
private def witnessCheckVar (m : ℕ) : ℕ := 4 * m + 2
private def witnessPairSlot (L ℓ m r : ℕ) : ℕ := 2 * (3 * (L * m + ℓ) + r) + 1

private lemma witnessPairSlot_inj {L ℓ₁ ℓ₂ m₁ m₂ r₁ r₂ : ℕ} (hL : 0 < L) (hℓ₁ : ℓ₁ < L)
    (hℓ₂ : ℓ₂ < L) (hr₁ : r₁ < 3) (hr₂ : r₂ < 3)
    (heq : witnessPairSlot L ℓ₁ m₁ r₁ = witnessPairSlot L ℓ₂ m₂ r₂) :
    ℓ₁ = ℓ₂ ∧ m₁ = m₂ ∧ r₁ = r₂ := by
  simp only [witnessPairSlot] at heq
  have hlm : L * m₁ + ℓ₁ = L * m₂ + ℓ₂ := by omega
  have hmod := congrArg (· % L) hlm
  rw [Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_left,
    Nat.mod_eq_of_lt hℓ₁, Nat.mod_eq_of_lt hℓ₂] at hmod
  have hdiv := congrArg (· / L) hlm
  rw [Nat.mul_add_div hL, Nat.mul_add_div hL, Nat.div_eq_of_lt hℓ₁, Nat.div_eq_of_lt hℓ₂,
    add_zero, add_zero] at hdiv
  exact ⟨hmod, hdiv, by omega⟩

private lemma identDistrib_lc2_gaussProd {a₀ a₁ b₀ b₁ : ℕ} (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁)
    (c d : ℝ) : IdentDistrib (fun ω : ℕ → ℝ ↦ c * ω a₀ + d * ω a₁)
      (fun ω : ℕ → ℝ ↦ c * ω b₀ + d * ω b₁) gaussProd gaussProd := by
  have hp : IdentDistrib (fun ω : ℕ → ℝ ↦ (ω a₀, ω a₁))
      (fun ω : ℕ → ℝ ↦ (ω b₀, ω b₁)) gaussProd gaussProd :=
    ⟨((measurable_pi_apply a₀).prodMk (measurable_pi_apply a₁)).aemeasurable,
     ((measurable_pi_apply b₀).prodMk (measurable_pi_apply b₁)).aemeasurable,
     (Measure.infinitePi_map_eval_prod ha).trans
       (Measure.infinitePi_map_eval_prod (P := fun _ : ℕ ↦ gaussianReal 0 1) hb).symm⟩
  exact hp.comp (by fun_prop : Measurable fun p : ℝ × ℝ ↦ c * p.1 + d * p.2)

private lemma identDistrib_fin3_gaussProd {a₀ a₁ a₂ b₀ b₁ b₂ : ℕ} (ha₀₁ : a₀ ≠ a₁)
    (ha₀₂ : a₀ ≠ a₂) (ha₁₂ : a₁ ≠ a₂) (hb₀₁ : b₀ ≠ b₁) (hb₀₂ : b₀ ≠ b₂) (hb₁₂ : b₁ ≠ b₂) :
    IdentDistrib (fun ω : ℕ → ℝ ↦ (ω a₀, ω a₁, ω a₂))
      (fun ω : ℕ → ℝ ↦ (ω b₀, ω b₁, ω b₂)) gaussProd gaussProd := by
  have hinj : ∀ {c₀ c₁ c₂ : ℕ}, c₀ ≠ c₁ → c₀ ≠ c₂ → c₁ ≠ c₂ →
      Function.Injective ![c₀, c₁, c₂] := fun _ _ _ i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hident_fin : IdentDistrib (fun ω (i : Fin 3) ↦ ω (![a₀, a₁, a₂] i))
      (fun ω (i : Fin 3) ↦ ω (![b₀, b₁, b₂] i)) gaussProd gaussProd :=
    ⟨(Measurable.of_eval fun _ ↦ measurable_pi_apply _).aemeasurable,
     (Measurable.of_eval fun _ ↦ measurable_pi_apply _).aemeasurable,
     (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ gaussianReal 0 1)
       (hinj ha₀₁ ha₀₂ ha₁₂)).trans (Measure.map_infinitePi_infinitePi_of_inj
       (P := fun _ : ℕ ↦ gaussianReal 0 1) (hinj hb₀₁ hb₀₂ hb₁₂)).symm⟩
  simpa [Function.comp_def] using
    hident_fin.comp (by fun_prop : Measurable fun v : Fin 3 → ℝ ↦ (v 0, v 1, v 2))

private lemma indepFun_finVec_gaussProd {a b : ℕ} {u : Fin a → ℕ} {v : Fin b → ℕ}
    (huv : ∀ i j, u i ≠ v j) : IndepFun (fun ω : ℕ → ℝ ↦ fun i : Fin a ↦ ω (u i))
      (fun ω : ℕ → ℝ ↦ fun j : Fin b ↦ ω (v j)) gaussProd := by
  have hindep : iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) ↦ ω i) gaussProd :=
    iIndepFun_infinitePi fun _ ↦ measurable_id
  have hdisj : Disjoint (Finset.univ.image u) (Finset.univ.image v) :=
    Finset.disjoint_left.mpr fun z h1 h2 ↦ by
      rcases mem_image.mp h1 with ⟨i, _, rfl⟩; rcases mem_image.mp h2 with ⟨j, _, heq⟩
      exact huv i j heq.symm
  exact (hindep.indepFun_finset _ _ hdisj (fun k ↦ measurable_pi_apply k)).comp
    (Measurable.of_eval fun i ↦ measurable_pi_apply ⟨u i, mem_image_of_mem u (mem_univ i)⟩)
    (Measurable.of_eval fun j ↦ measurable_pi_apply ⟨v j, mem_image_of_mem v (mem_univ j)⟩)

private lemma measurable_gaussPair (c₀ b a₁ a₂ : ℝ) :
    Measurable fun t : ℝ × ℝ × ℝ ↦ (c₀ * t.1 + b + a₁ * t.2.1, c₀ * t.1 + a₂ * t.2.2) := by
  fun_prop

private lemma measurable_gaussFin3 (c₀ b a₁ a₂ : ℝ) :
    Measurable fun f : Fin 3 → ℝ ↦ (c₀ * f 0 + b + a₁ * f 1, c₀ * f 0 + a₂ * f 2) := by
  fun_prop

private lemma measurable_gaussFin2 (c₀ a₁ : ℝ) :
    Measurable fun f : Fin 2 → ℝ ↦ c₀ * f 0 + a₁ * f 1 := by fun_prop

private lemma gaussian_witness_family {L : ℕ} (hL : 2 ≤ L) {M : ℕ → ℕ} (hM : ∀ ℓ < L, 0 < M ℓ)
    {α : ℝ} {γ h : ℕ → ℝ} (hh : ∀ ℓ < L, 0 < h ℓ) (hh_le : ∀ ℓ < L, h ℓ ≤ 1)
    (hγα : γ 0 ≤ α) (hγ_top : 0 ≤ γ (L - 1)) (c₀ : ℝ) (hc₀ : c₀ ^ 2 ≤ 1) :
    let a : ℕ → ℝ := fun ℓ ↦ (h ℓ) ^ (γ ℓ)
    let b₀ : ℝ := (h 0) ^ α
    let X : (ℕ → ℝ) → ℝ := fun ω ↦ c₀ * ω (witnessPairSlot L 0 0 0)
    let Xexact : ℕ → (ℕ → ℝ) → ℝ := fun ℓ ω ↦ c₀ * ω (witnessPairSlot L ℓ 0 0)
    let Xcheck : ℕ → (ℕ → ℝ) → ℝ := fun m ω ↦
      c₀ * ω (witnessCheckBase m) + a (L - 1) * ω (witnessCheckVar m)
    let Xp : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun ℓ m ω ↦
      c₀ * ω (witnessPairSlot L ℓ m 0) + (if ℓ = 0 then b₀ else 0) +
        a ℓ * ω (witnessPairSlot L ℓ m 1)
    let Xhat : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun ℓ m ω ↦
      c₀ * ω (witnessPairSlot L ℓ m 0) + a (ℓ + 1) * ω (witnessPairSlot L ℓ m 2)
    variance (Xcheck 0) gaussProd = c₀ ^ 2 + a (L - 1) ^ 2 ∧
    (∀ ℓ < L - 1, variance (fun ω ↦ Xp ℓ 0 ω - Xhat ℓ 0 ω) gaussProd = a ℓ ^ 2 + a (ℓ + 1) ^ 2) ∧
    estimatorBias (fun ω ↦ paperMLMCEstimator L M (fun m ↦ Xcheck m ω)
        (fun ℓ m ↦ Xp ℓ m ω) (fun ℓ m ↦ Xhat ℓ m ω)) (∫ ω, X ω ∂gaussProd) gaussProd = (h 0) ^ α ∧
    meanSquaredError (fun ω ↦ paperMLMCEstimator L M (fun m ↦ Xcheck m ω)
        (fun ℓ m ↦ Xp ℓ m ω) (fun ℓ m ↦ Xhat ℓ m ω)) (∫ ω, X ω ∂gaussProd) gaussProd ≤
      4 * paperMLMCErrorBound L α γ h M ∧
    (∀ ℓ < L - 1, IdentDistrib (Xexact ℓ) X gaussProd gaussProd) := by
  intro a b₀ X Xexact Xcheck Xp Xhat
  let sl := witnessPairSlot L; let cb := witnessCheckBase; let cv := witnessCheckVar
  have ha_pos : ∀ ℓ < L, 0 < a ℓ := fun ℓ hℓ ↦ Real.rpow_pos_of_pos (hh ℓ hℓ) _
  have hb₀_pos : 0 < b₀ := Real.rpow_pos_of_pos (hh 0 (by omega)) _
  have hsl : ∀ ℓ < L, ∀ m' r₁ r₂, r₁ < 3 → r₂ < 3 → r₁ ≠ r₂ → sl ℓ m' r₁ ≠ sl ℓ m' r₂ :=
    fun ℓ hℓ m' r₁ r₂ hr₁ hr₂ hne heq ↦ hne (witnessPairSlot_inj (by omega) hℓ hℓ hr₁ hr₂ heq).2.2
  have hFc : MemLp (Xcheck 0) 2 gaussProd :=
    ((memLp_eval_gaussProd _).const_mul _).add ((memLp_eval_gaussProd _).const_mul _)
  have hFp : ∀ ℓ < L - 1, MemLp (Xp ℓ 0) 2 gaussProd := fun ℓ _ ↦
    (((memLp_eval_gaussProd _).const_mul _).add (memLp_const _)).add
      ((memLp_eval_gaussProd _).const_mul _)
  have hFh : ∀ ℓ < L - 1, MemLp (Xhat ℓ 0) 2 gaussProd := fun ℓ _ ↦
    ((memLp_eval_gaussProd _).const_mul _).add ((memLp_eval_gaussProd _).const_mul _)
  have hIc : ∀ m < M (L - 1), IdentDistrib (Xcheck m) (Xcheck 0) gaussProd gaussProd := fun m _ ↦
    identDistrib_lc2_gaussProd (by simp [witnessCheckBase, witnessCheckVar])
      (by simp [witnessCheckBase, witnessCheckVar]) c₀ (a (L - 1))
  have hIp : ∀ ℓ < L - 1, ∀ m < M ℓ, IdentDistrib (fun ω ↦ (Xp ℓ m ω, Xhat ℓ m ω))
      (fun ω ↦ (Xp ℓ 0 ω, Xhat ℓ 0 ω)) gaussProd gaussProd := fun ℓ hℓ m _ ↦
    (identDistrib_fin3_gaussProd
      (hsl ℓ (by omega) m 0 1 (by omega) (by omega) (by omega))
      (hsl ℓ (by omega) m 0 2 (by omega) (by omega) (by omega))
      (hsl ℓ (by omega) m 1 2 (by omega) (by omega) (by omega))
      (hsl ℓ (by omega) 0 0 1 (by omega) (by omega) (by omega))
      (hsl ℓ (by omega) 0 0 2 (by omega) (by omega) (by omega))
      (hsl ℓ (by omega) 0 1 2 (by omega) (by omega) (by omega))).comp
      (measurable_gaussPair c₀ (if ℓ = 0 then b₀ else 0) (a ℓ) (a (ℓ + 1)))
  have hIhp : ∀ ℓ, ℓ + 2 < L → IdentDistrib (Xhat ℓ 0) (Xp (ℓ + 1) 0) gaussProd gaussProd :=
    fun ℓ hℓ ↦ by
      rw [show Xp (ℓ + 1) 0 = fun ω ↦ c₀ * ω (sl (ℓ + 1) 0 0) + a (ℓ + 1) * ω (sl (ℓ + 1) 0 1)
        from by ext ω; simp [Xp, sl]]
      exact identDistrib_lc2_gaussProd (hsl ℓ (by omega) 0 0 2 (by omega) (by omega) (by omega))
        (hsl (ℓ + 1) (by omega) 0 0 1 (by omega) (by omega) (by omega)) c₀ (a (ℓ + 1))
  have hIhc : IdentDistrib (Xhat (L - 2) 0) (Xcheck 0) gaussProd gaussProd := by
    rw [show Xhat (L - 2) 0 = fun ω ↦ c₀ * ω (sl (L - 2) 0 0) + a (L - 1) * ω (sl (L - 2) 0 2)
      from by ext ω; simp [Xhat, sl, show L - 2 + 1 = L - 1 by omega]]
    exact identDistrib_lc2_gaussProd
      (hsl (L - 2) (by omega) 0 0 2 (by omega) (by omega) (by omega))
      (by simp [witnessCheckBase, witnessCheckVar]) c₀ (a (L - 1))
  have hic : ∀ i < M (L - 1), ∀ j < M (L - 1), i ≠ j → IndepFun (Xcheck i) (Xcheck j) gaussProd :=
    fun i _ j _ hij ↦ (indepFun_finVec_gaussProd (u := ![cb i, cv i]) (v := ![cb j, cv j])
      fun c₁ c₂ ↦ by fin_cases c₁ <;> fin_cases c₂ <;> simp [cb, cv, witnessCheckBase,
        witnessCheckVar] <;> omega).comp
      (measurable_gaussFin2 c₀ (a (L - 1))) (measurable_gaussFin2 c₀ (a (L - 1)))
  have hip : ∀ ℓ₁ < L - 1, ∀ m₁ < M ℓ₁, ∀ ℓ₂ < L - 1, ∀ m₂ < M ℓ₂, (ℓ₁, m₁) ≠ (ℓ₂, m₂) →
      IndepFun (fun ω ↦ (Xp ℓ₁ m₁ ω, Xhat ℓ₁ m₁ ω))
        (fun ω ↦ (Xp ℓ₂ m₂ ω, Xhat ℓ₂ m₂ ω)) gaussProd := fun ℓ₁ _ m₁ _ ℓ₂ _ m₂ _ hne ↦
    (indepFun_finVec_gaussProd (u := fun r : Fin 3 ↦ sl ℓ₁ m₁ r) (v := fun r : Fin 3 ↦ sl ℓ₂ m₂ r)
      fun r₁ r₂ heq ↦ hne (Prod.ext (witnessPairSlot_inj (by omega) (by omega) (by omega)
        r₁.isLt r₂.isLt heq).1 (witnessPairSlot_inj (by omega) (by omega) (by omega)
        r₁.isLt r₂.isLt heq).2.1)).comp
      (measurable_gaussFin3 c₀ (if ℓ₁ = 0 then b₀ else 0) (a ℓ₁) (a (ℓ₁ + 1)))
      (measurable_gaussFin3 c₀ (if ℓ₂ = 0 then b₀ else 0) (a ℓ₂) (a (ℓ₂ + 1)))
  have hix : ∀ k < M (L - 1), ∀ ℓ < L - 1, ∀ m < M ℓ,
      IndepFun (Xcheck k) (fun ω ↦ (Xp ℓ m ω, Xhat ℓ m ω)) gaussProd := fun k _ ℓ _ m _ ↦
    (indepFun_finVec_gaussProd (u := ![cb k, cv k]) (v := fun r : Fin 3 ↦ sl ℓ m r)
      fun c₁ _ ↦ by fin_cases c₁ <;> simp [cb, cv, sl, witnessCheckBase, witnessCheckVar,
        witnessPairSlot] <;> omega).comp
      (measurable_gaussFin2 c₀ (a (L - 1)))
      (measurable_gaussFin3 c₀ (if ℓ = 0 then b₀ else 0) (a ℓ) (a (ℓ + 1)))
  have hvc0 : variance (Xcheck 0) gaussProd = c₀ ^ 2 + a (L - 1) ^ 2 := by
    simpa [Xcheck] using variance_lc2_gaussProd (by simp [witnessCheckBase, witnessCheckVar])
      0 c₀ (a (L - 1))
  have hvd : ∀ ℓ < L - 1, variance (fun ω ↦ Xp ℓ 0 ω - Xhat ℓ 0 ω) gaussProd =
      a ℓ ^ 2 + a (ℓ + 1) ^ 2 := fun ℓ hℓ ↦ by
    rw [show (fun ω ↦ Xp ℓ 0 ω - Xhat ℓ 0 ω) = fun ω ↦ a ℓ * ω (sl ℓ 0 1) +
        (if ℓ = 0 then b₀ else 0) + (-a (ℓ + 1)) * ω (sl ℓ 0 2) by
        ext ω; simp [Xp, Xhat, sl]; ring]
    simpa [neg_sq] using variance_lc2_gaussProd
      (hsl ℓ (by omega) 0 1 2 (by omega) (by omega) (by omega)) (if ℓ = 0 then b₀ else 0)
      (a ℓ) (-a (ℓ + 1))
  have hmean : ∫ ω, Xp 0 0 ω ∂gaussProd - ∫ ω, X ω ∂gaussProd = (h 0) ^ α := by
    have hi1 : Integrable (fun ω : ℕ → ℝ ↦ c₀ * ω (sl 0 0 0)) gaussProd :=
      ((memLp_eval_gaussProd _).const_mul _).integrable one_le_two
    have hi12 : Integrable (fun ω : ℕ → ℝ ↦ c₀ * ω (sl 0 0 0) + b₀) gaussProd :=
      hi1.add (integrable_const b₀)
    have h1 : ∫ ω, Xp 0 0 ω ∂gaussProd = b₀ := by
      simp only [Xp, ↓reduceIte]; rw [integral_add hi12
        (((memLp_eval_gaussProd _).const_mul _).integrable one_le_two),
        integral_add hi1 (integrable_const _), integral_const_mul, integral_const_mul,
        integral_eval_gaussProd, integral_eval_gaussProd, integral_const, probReal_univ, one_smul]
      ring
    rw [h1, show ∫ ω, X ω ∂gaussProd = 0 by
      dsimp [X]; rw [integral_const_mul, integral_eval_gaussProd, mul_zero], sub_zero]
  have hp_eq : ∀ ℓ, (fun ω ↦ ‖Xp ℓ 0 ω - Xexact ℓ ω‖ ^ 2) =
      fun ω ↦ ((if ℓ = 0 then b₀ else 0) + a ℓ * ω (sl ℓ 0 1)) ^ 2 := fun ℓ ↦ by
    ext ω; simp only [Xp, Xexact, sl, Real.norm_eq_abs, sq_abs]; congr 1; ring
  have hhat_eq : ∀ ℓ, (fun ω ↦ ‖Xhat ℓ 0 ω - Xexact ℓ ω‖ ^ 2) =
      fun ω ↦ (0 + a (ℓ + 1) * ω (sl ℓ 0 2)) ^ 2 := fun ℓ ↦ by
    ext ω; simp only [Xhat, Xexact, sl, Real.norm_eq_abs, sq_abs]; congr 1; ring
  have hV_le : c₀ ^ 2 + a (L - 1) ^ 2 ≤ 2 := by
    have := Real.rpow_le_one (hh (L - 1) (by omega)).le (hh_le (L - 1) (by omega)) hγ_top
    nlinarith [ha_pos (L - 1) (by omega)]
  have hmse := meanSquaredError_paperMLMC_le_of_levelTarget hL hM (Xcheck := Xcheck) (Xp := Xp)
    (Xhat := Xhat) (X := X) (Xexact := Xexact) (F := id) (L_F := 1) (C_α := 1)
    (C_γ := Real.sqrt 2) (V₀ := c₀ ^ 2 + a (L - 1) ^ 2) zero_le_one (fun ℓ hℓ ↦ (hh ℓ hℓ).le)
    measurable_id (fun x y ↦ by simp [Real.norm_eq_abs]) hFc hFp hFh
    (fun ℓ _ ↦ by rw [hp_eq]; exact integrable_sq_const_add_mul_gaussProd _ _ _)
    (fun ℓ _ ↦ by rw [hhat_eq]; exact integrable_sq_const_add_mul_gaussProd _ _ _)
    hIc hIp hIhp hIhc hic hip hix
    (by change |∫ ω, Xp 0 0 ω ∂gaussProd - ∫ ω, X ω ∂gaussProd| ≤ 1 * (h 0) ^ α
        rw [hmean, abs_of_pos hb₀_pos, one_mul])
    (fun ℓ _ ↦ by
      have hle_2 : ∫ ω, ‖Xp ℓ 0 ω - Xexact ℓ ω‖ ^ 2 ∂gaussProd ≤ 2 * a ℓ ^ 2 := by
        rw [hp_eq, integral_sq_add_mul_gaussProd]; rcases eq_or_ne ℓ 0 with rfl | hℓ0
        · have hb_le :=
            Real.rpow_le_rpow_of_exponent_ge (hh 0 (by omega)) (hh_le 0 (by omega)) hγα
          simp only [↓reduceIte]; nlinarith [hb₀_pos.le, ha_pos 0 (by omega)]
        · simp only [hℓ0, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            zero_add]; nlinarith [sq_nonneg (a ℓ)]
      exact (Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hle_2 (by norm_num)).trans_eq
        (by rw [Real.mul_rpow zero_le_two (sq_nonneg _), ← Real.sqrt_eq_rpow,
          ← Real.sqrt_eq_rpow, Real.sqrt_sq (ha_pos ℓ (by omega)).le]))
    (fun ℓ _ ↦ by
      rw [hhat_eq, integral_sq_add_mul_gaussProd, zero_pow two_ne_zero, zero_add,
        ← Real.sqrt_eq_rpow, Real.sqrt_sq (ha_pos (ℓ + 1) (by omega)).le]
      exact le_mul_of_one_le_left (ha_pos (ℓ + 1) (by omega)).le
        (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)))
    hvc0.le
  rw [show max ((1 : ℝ) ^ 2)
      (max (c₀ ^ 2 + a (L - 1) ^ 2) (2 * (1 : ℝ) ^ 2 * (Real.sqrt 2) ^ 2)) = 4 by
    rw [Real.sq_sqrt zero_le_two, show (2 : ℝ) * (1 : ℝ) ^ 2 * 2 = 4 by norm_num,
      max_eq_right (hV_le.trans (by norm_num)), one_pow, max_eq_right (by norm_num)]] at hmse
  refine ⟨hvc0, hvd, ?_, hmse, fun ℓ _ ↦
    ((hasLaw_eval_gaussProd _).identDistrib (hasLaw_eval_gaussProd _)).comp
      (measurable_const_mul c₀)⟩
  exact (paperMLMC_bias_eq hL hM (Xcheck := Xcheck) (Xp := Xp) (Xhat := Xhat) (X := X) (F := id)
    (hFc.integrable one_le_two) (fun ℓ hℓ ↦ (hFp ℓ hℓ).integrable one_le_two)
    (fun ℓ hℓ ↦ (hFh ℓ hℓ).integrable one_le_two) hIc
    (fun ℓ hℓ m hm ↦ (hIp ℓ hℓ m hm).comp measurable_fst)
    (fun ℓ hℓ m hm ↦ (hIp ℓ hℓ m hm).comp measurable_snd) hIhp hIhc).trans hmean

/-- Concrete non-vacuity witness instantiating `meanSquaredError_paperMLMC_le` on
`Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)` (`L ≥ 2`) with strictly positive variances. -/
theorem concrete_gaussian_paperMLMC_witness {L : ℕ} (hL : 2 ≤ L) {M : ℕ → ℕ}
    (hM : ∀ ℓ < L, 0 < M ℓ) {α : ℝ} {γ h : ℕ → ℝ} (hh : ∀ ℓ < L, 0 < h ℓ)
    (hh_le : ∀ ℓ < L, h ℓ ≤ 1) (hγα : γ 0 ≤ α) (hγ_top : 0 ≤ γ (L - 1)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → ℝ) (Xcheck : ℕ → Ω → ℝ) (Xp Xhat : ℕ → ℕ → Ω → ℝ), 0 < variance (Xcheck 0) P ∧
      (∀ ℓ < L - 1, 0 < variance (fun ω ↦ Xp ℓ 0 ω - Xhat ℓ 0 ω) P) ∧
      estimatorBias (fun ω ↦ paperMLMCEstimator L M (fun m ↦ Xcheck m ω)
          (fun ℓ m ↦ Xp ℓ m ω) (fun ℓ m ↦ Xhat ℓ m ω)) (∫ ω, X ω ∂P) P = (h 0) ^ α ∧
      meanSquaredError (fun ω ↦ paperMLMCEstimator L M (fun m ↦ Xcheck m ω)
          (fun ℓ m ↦ Xp ℓ m ω) (fun ℓ m ↦ Xhat ℓ m ω)) (∫ ω, X ω ∂P) P ≤
        4 * paperMLMCErrorBound L α γ h M := by
  have hf := gaussian_witness_family hL hM hh hh_le hγα hγ_top 0 (by norm_num)
  simp only [zero_mul, zero_pow two_ne_zero, zero_add] at hf
  refine ⟨ℕ → ℝ, inferInstance, gaussProd, inferInstance, fun _ ↦ (0 : ℝ),
    fun m ω ↦ (h (L - 1)) ^ (γ (L - 1)) * ω (witnessCheckVar m),
    fun ℓ m ω ↦ (if ℓ = 0 then (h 0) ^ α else 0) + (h ℓ) ^ (γ ℓ) * ω (witnessPairSlot L ℓ m 1),
    fun ℓ m ω ↦ (h (ℓ + 1)) ^ (γ (ℓ + 1)) * ω (witnessPairSlot L ℓ m 2),
    hf.1.symm ▸ sq_pos_of_pos (Real.rpow_pos_of_pos (hh (L - 1) (by omega)) _),
    fun ℓ hℓ ↦ (hf.2.1 ℓ hℓ).symm ▸ add_pos
      (sq_pos_of_pos (Real.rpow_pos_of_pos (hh ℓ (by omega)) _))
      (sq_pos_of_pos (Real.rpow_pos_of_pos (hh (ℓ + 1) (by omega)) _)),
    hf.2.2.1, hf.2.2.2.1⟩

/-- Concrete non-degenerate coupled Gaussian witness (`Var(X) = 1 > 0`, `1 < Var(Xcheck 0)`,
`0 < Var(Xp ℓ 0 - Xhat ℓ 0)`) instantiating `meanSquaredError_paperMLMC_le_of_levelTarget`. -/
theorem concrete_gaussian_paperMLMC_coupled_witness {L : ℕ} (hL : 2 ≤ L) {M : ℕ → ℕ}
    (hM : ∀ ℓ < L, 0 < M ℓ) {α : ℝ} {γ h : ℕ → ℝ} (hh : ∀ ℓ < L, 0 < h ℓ)
    (hh_le : ∀ ℓ < L, h ℓ ≤ 1) (hγα : γ 0 ≤ α) (hγ_top : 0 ≤ γ (L - 1)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Ω → ℝ) (Xexact Xcheck : ℕ → Ω → ℝ) (Xp Xhat : ℕ → ℕ → Ω → ℝ),
      variance X P = 1 ∧ 1 < variance (Xcheck 0) P ∧
      (∀ ℓ < L - 1, 0 < variance (fun ω ↦ Xp ℓ 0 ω - Xhat ℓ 0 ω) P) ∧
      (∀ ℓ < L - 1, IdentDistrib (Xexact ℓ) X P P) ∧
      estimatorBias (fun ω ↦ paperMLMCEstimator L M (fun m ↦ Xcheck m ω)
          (fun ℓ m ↦ Xp ℓ m ω) (fun ℓ m ↦ Xhat ℓ m ω)) (∫ ω, X ω ∂P) P = (h 0) ^ α ∧
      meanSquaredError (fun ω ↦ paperMLMCEstimator L M (fun m ↦ Xcheck m ω)
          (fun ℓ m ↦ Xp ℓ m ω) (fun ℓ m ↦ Xhat ℓ m ω)) (∫ ω, X ω ∂P) P ≤
        4 * paperMLMCErrorBound L α γ h M := by
  have hf := gaussian_witness_family hL hM hh hh_le hγα hγ_top 1 (by norm_num)
  simp only [one_mul] at hf
  refine ⟨ℕ → ℝ, inferInstance, gaussProd, inferInstance,
    fun ω ↦ ω (witnessPairSlot L 0 0 0), fun ℓ ω ↦ ω (witnessPairSlot L ℓ 0 0),
    fun m ω ↦ ω (witnessCheckBase m) + (h (L - 1)) ^ (γ (L - 1)) * ω (witnessCheckVar m),
    fun ℓ m ω ↦ ω (witnessPairSlot L ℓ m 0) + (if ℓ = 0 then (h 0) ^ α else 0) +
      (h ℓ) ^ (γ ℓ) * ω (witnessPairSlot L ℓ m 1),
    fun ℓ m ω ↦
      ω (witnessPairSlot L ℓ m 0) + (h (ℓ + 1)) ^ (γ (ℓ + 1)) * ω (witnessPairSlot L ℓ m 2),
    variance_eval_gaussProd (witnessPairSlot L 0 0 0), ?_,
    fun ℓ hℓ ↦ (hf.2.1 ℓ hℓ).symm ▸ add_pos
      (sq_pos_of_pos (Real.rpow_pos_of_pos (hh ℓ (by omega)) _))
      (sq_pos_of_pos (Real.rpow_pos_of_pos (hh (ℓ + 1) (by omega)) _)),
    hf.2.2.2.2, hf.2.2.1, hf.2.2.2.1⟩
  rw [hf.1]; linarith [sq_pos_of_pos (Real.rpow_pos_of_pos (hh (L - 1) (by omega)) (γ (L - 1)))]

end GaussianConcreteWitness

end Papers.arxiv_2511_08021
