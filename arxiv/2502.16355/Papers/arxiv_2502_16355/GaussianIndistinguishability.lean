module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deeparnab Chakrabarty, Xi Chen,
   Simeon Ristic, C. Seshadhri, and Erik Waingarten, "Monotonicity Testing of High-Dimensional
   Distributions with Subcube Conditioning", arXiv:2502.16355 (v1),
   https://arxiv.org/abs/2502.16355v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16355.SubcubeModel
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Moments.Variance
import PaperLib.Probability.Concentration.GaussianLinearForm

/-!
# Gaussian Sample Indistinguishability for Sparse Mean Shifts

Formalization of the Gaussian sample indistinguishability lower bound for Chakrabarty, Chen,
Ristic, Seshadhri, and Waingarten (*Monotonicity Testing of High-Dimensional Distributions with
Subcube Conditioning*, `arXiv:2502.16355v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_16355.sparseBitPMF`, `Papers.arxiv_2502_16355.sparseCoordPriorPMF`,
  `Papers.arxiv_2502_16355.sparseMeanVec`, `Papers.arxiv_2502_16355.stdGaussianSampleMeasure`,
  `Papers.arxiv_2502_16355.shiftedGaussianSampleMeasure`,
  `Papers.arxiv_2502_16355.sparseGaussianMixMeasure`.
- `Papers.arxiv_2502_16355.jointStdGaussianPDF`, `Papers.arxiv_2502_16355.jointMixGaussianPDF`,
  `Papers.arxiv_2502_16355.stdGaussianSampleMeasure_eq_withDensity`,
  `Papers.arxiv_2502_16355.sparseGaussianMixMeasure_eq_withDensity`,
  `Papers.arxiv_2502_16355.integral_literalPrefactorStdPDF_fin_two_one`.
- `Papers.arxiv_2502_16355.gaussianCoordSum`, `Papers.arxiv_2502_16355.gaussianRatioTerm`,
  `Papers.arxiv_2502_16355.prob_forall_abs_gaussianRatioTerm_le`,
  `Papers.arxiv_2502_16355.prob_sum_exp_gaussianCoordSum_ge`.
- `Papers.arxiv_2502_16355.gaussianErrorBound`,
  `Papers.arxiv_2502_16355.tendsto_gaussianErrorBound_zero`,
  `Papers.arxiv_2502_16355.prob_jointMixGaussianPDF_div_ge`,
  `Papers.arxiv_2502_16355.stdGaussianSampleMeasure_sub_sparseGaussianMixMeasure_le`,
  `Papers.arxiv_2502_16355.gaussian_sample_lower_bound`,
  `Papers.arxiv_2502_16355.exists_gaussian_sample_distinguisher`.

## Source correspondence

- `uniformity-of-mon.tex`: `sparseBitPMF`, `sparseCoordPriorPMF`, `sparseMeanVec`,
  `stdGaussianSampleMeasure`, `shiftedGaussianSampleMeasure`, `sparseGaussianMixMeasure`,
  `jointStdGaussianPDF`, `jointMixGaussianPDF`, `stdGaussianSampleMeasure_eq_withDensity`,
  `sparseGaussianMixMeasure_eq_withDensity`,
  `stdGaussianSampleMeasure_sub_sparseGaussianMixMeasure_le`,
  `gaussian_sample_lower_bound_of_margin`, `gaussian_sample_lower_bound`,
  `gaussian_sample_lower_bound_two_thirds`.
- `uniformity-of-mon.tex`:
  `gaussianCoordSum`, `gaussianRatioTerm`, `prob_forall_abs_gaussianRatioTerm_le`,
  `prob_sum_exp_gaussianCoordSum_ge`, `gaussianErrorBound`, `tendsto_gaussianErrorBound_zero`,
  `prob_jointMixGaussianPDF_div_ge`.

## Formalization notes

- `uniformity-of-mon.tex` (lines 93–94, display defining $f_y$ and $f_n$): the joint Lebesgue
  densities of $q$ independent $n$-dimensional Gaussian samples carry prefactor
  $(2\pi)^{-nq/2} = (1 / \sqrt{2\pi})^{nq}$ rather than the printed single-sample factor
  $(2\pi)^{-n/2}$ (which cancels in $f_n / f_y$ on line 136); witnessed at $n = 1, q = 2$ by
  `integral_literalPrefactorStdPDF_fin_two_one`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2502_16355

/-! ### 1. Sparse Coordinate Prior and Gaussian Sample Measures -/

/-- For `1 ≤ n`, the weights `1 / √n` and `1 - 1 / √n` form a probability distribution on `Bool`. -/
lemma isProbDist_sparseBit (n : ℕ) (hn : 1 ≤ n) :
    IsProbDist (fun b : Bool ↦ if b then 1 / Real.sqrt n else 1 - 1 / Real.sqrt n) := by
  have hsqrt : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hdiv_nn : 0 ≤ 1 / Real.sqrt n := by positivity
  have hdiv_le : 1 / Real.sqrt n ≤ 1 := div_le_one_of_le₀ hsqrt (by positivity)
  rw [isProbDist_iff]
  refine ⟨fun b ↦ by cases b <;> dsimp <;> linarith, ?_⟩
  rw [Fintype.sum_bool]; dsimp; ring

/-- Single-bit Bernoulli `PMF` with `true`-probability `1 / √n` for `1 ≤ n`. -/
noncomputable def sparseBitPMF (n : ℕ) (hn : 1 ≤ n) : PMF Bool :=
  (isProbDist_sparseBit n hn).toPMF

/-- Definitional expansion of `sparseBitPMF`. -/
lemma sparseBitPMF_def (n : ℕ) (hn : 1 ≤ n) :
    sparseBitPMF n hn = (isProbDist_sparseBit n hn).toPMF := by rfl

/-- Pointwise evaluation of `sparseBitPMF` in `ℝ≥0∞`. -/
@[simp, grind =] lemma sparseBitPMF_apply (n : ℕ) (hn : 1 ≤ n) (b : Bool) :
    sparseBitPMF n hn b =
      ENNReal.ofReal (if b then 1 / Real.sqrt n else 1 - 1 / Real.sqrt n) := by
  rw [sparseBitPMF_def, IsProbDist.toPMF_apply]

/-- Real probability of `true` under `sparseBitPMF n hn` is `1 / √n`. -/
@[grind =] theorem toProbDist_sparseBitPMF_true (n : ℕ) (hn : 1 ≤ n) :
    (sparseBitPMF n hn).toProbDist true = 1 / Real.sqrt n := by
  rw [sparseBitPMF_def, IsProbDist.toProbDist_toPMF]; simp

/-- `ENNReal.toReal` mass of `true` under `sparseBitPMF n hn` is `1 / √n`. -/
@[grind =] lemma toReal_sparseBitPMF_true (n : ℕ) (hn : 1 ≤ n) :
    (sparseBitPMF n hn true).toReal = 1 / Real.sqrt n := toProbDist_sparseBitPMF_true n hn

/-- Real probability of `false` under `sparseBitPMF n hn` is `1 - 1 / √n`. -/
@[grind =] theorem toProbDist_sparseBitPMF_false (n : ℕ) (hn : 1 ≤ n) :
    (sparseBitPMF n hn).toProbDist false = 1 - 1 / Real.sqrt n := by
  rw [sparseBitPMF_def, IsProbDist.toProbDist_toPMF]; simp

/-- `ENNReal.toReal` mass of `false` under `sparseBitPMF n hn` is `1 - 1 / √n`. -/
@[grind =] lemma toReal_sparseBitPMF_false (n : ℕ) (hn : 1 ≤ n) :
    (sparseBitPMF n hn false).toReal = 1 - 1 / Real.sqrt n := toProbDist_sparseBitPMF_false n hn

/-- Product prior `PMF` on `Fin n → Bool` with i.i.d. `sparseBitPMF n hn` coordinates. -/
noncomputable def sparseCoordPriorPMF (n : ℕ) (hn : 1 ≤ n) : PMF (Fin n → Bool) :=
  ProbabilityTheory.prodPMF (fun _ : Fin n ↦ sparseBitPMF n hn)

/-- Definitional expansion of `sparseCoordPriorPMF`. -/
lemma sparseCoordPriorPMF_def (n : ℕ) (hn : 1 ≤ n) :
    sparseCoordPriorPMF n hn =
      ProbabilityTheory.prodPMF (fun _ : Fin n ↦ sparseBitPMF n hn) := by rfl

/-- Pointwise evaluation of `sparseCoordPriorPMF` in `ℝ≥0∞`. -/
@[simp, grind =] lemma sparseCoordPriorPMF_apply (n : ℕ) (hn : 1 ≤ n) (ξ : Fin n → Bool) :
    sparseCoordPriorPMF n hn ξ = ∏ j : Fin n, sparseBitPMF n hn (ξ j) := by
  rw [sparseCoordPriorPMF_def, prodPMF_apply]

/-- Real point-mass formula for `sparseCoordPriorPMF`. -/
@[grind =] theorem toProbDist_sparseCoordPriorPMF (n : ℕ) (hn : 1 ≤ n) (ξ : Fin n → Bool) :
    (sparseCoordPriorPMF n hn).toProbDist ξ =
      ∏ j : Fin n, if ξ j then 1 / Real.sqrt n else 1 - 1 / Real.sqrt n := by
  rw [sparseCoordPriorPMF_def, toProbDist_prodPMF, prodTypeDist_apply]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  cases ξ j
  · simp only [Bool.false_eq_true, ↓reduceIte, toProbDist_sparseBitPMF_false]
  · simp only [↓reduceIte, toProbDist_sparseBitPMF_true]

private lemma sqrt_sqrt_natCast_eq_rpow (n : ℕ) :
    Real.sqrt (Real.sqrt (n : ℝ)) = (n : ℝ) ^ (1 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num

/-- Sparse mean vector setting coordinate `j` to `ε / √(√n)` when `ξ j = true` and `0` else. -/
noncomputable def sparseMeanVec {n : ℕ} (ε : ℝ) (ξ : Fin n → Bool) (j : Fin n) : ℝ :=
  if ξ j then ε / Real.sqrt (Real.sqrt n) else 0

/-- Definitional expansion of `sparseMeanVec`. -/
lemma sparseMeanVec_def {n : ℕ} (ε : ℝ) (ξ : Fin n → Bool) :
    sparseMeanVec ε ξ = fun j ↦ if ξ j then ε / Real.sqrt (Real.sqrt n) else 0 := by rfl

/-- Coordinate evaluation of `sparseMeanVec`. -/
@[simp, grind =] lemma sparseMeanVec_apply {n : ℕ} (ε : ℝ) (ξ : Fin n → Bool) (j : Fin n) :
    sparseMeanVec ε ξ j = if ξ j then ε / Real.sqrt (Real.sqrt n) else 0 := by rfl

/-- Expression of `sparseMeanVec` using `(n : ℝ) ^ (1 / 4 : ℝ)`. -/
theorem sparseMeanVec_eq_rpow {n : ℕ} (ε : ℝ) (ξ : Fin n → Bool) (j : Fin n) :
    sparseMeanVec ε ξ j = if ξ j then ε / (n : ℝ) ^ (1 / 4 : ℝ) else 0 := by
  rw [sparseMeanVec_apply, sqrt_sqrt_natCast_eq_rpow]

/-- Joint product Gaussian law of `q` independent draws from $\mathcal{N}(0, I_n)$. -/
noncomputable def stdGaussianSampleMeasure (n q : ℕ) :
    MeasureTheory.Measure (Fin q → Fin n → ℝ) :=
  MeasureTheory.Measure.pi fun _ : Fin q ↦
    MeasureTheory.Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1

/-- Definitional expansion of `stdGaussianSampleMeasure`. -/
lemma stdGaussianSampleMeasure_def (n q : ℕ) :
    stdGaussianSampleMeasure n q = MeasureTheory.Measure.pi fun _ : Fin q ↦
      MeasureTheory.Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gaussianReal 0 1 := by rfl

/-- Joint product Gaussian law of `q` independent draws from $\mathcal{N}(\mu, I_n)$. -/
noncomputable def shiftedGaussianSampleMeasure {n : ℕ} (q : ℕ) (μ : Fin n → ℝ) :
    MeasureTheory.Measure (Fin q → Fin n → ℝ) :=
  MeasureTheory.Measure.pi fun _ : Fin q ↦
    MeasureTheory.Measure.pi fun j : Fin n ↦ ProbabilityTheory.gaussianReal (μ j) 1

/-- Definitional expansion of `shiftedGaussianSampleMeasure`. -/
lemma shiftedGaussianSampleMeasure_def {n : ℕ} (q : ℕ) (μ : Fin n → ℝ) :
    shiftedGaussianSampleMeasure q μ = MeasureTheory.Measure.pi fun _ : Fin q ↦
      MeasureTheory.Measure.pi fun j : Fin n ↦ ProbabilityTheory.gaussianReal (μ j) 1 := by rfl

/-- At `μ = 0`, `shiftedGaussianSampleMeasure` equals `stdGaussianSampleMeasure`. -/
@[simp, grind =] theorem shiftedGaussianSampleMeasure_zero (n q : ℕ) :
    shiftedGaussianSampleMeasure q (0 : Fin n → ℝ) = stdGaussianSampleMeasure n q := by rfl

/-- Mixture measure of `q` independent draws from $\mathcal{N}(\boldsymbol{\mu}, I_n)$ for
$\boldsymbol{\mu}$ drawn from `sparseCoordPriorPMF n hn`. -/
noncomputable def sparseGaussianMixMeasure (n : ℕ) (hn : 1 ≤ n) (q : ℕ) (ε : ℝ) :
    MeasureTheory.Measure (Fin q → Fin n → ℝ) :=
  ∑ ξ : Fin n → Bool, ENNReal.ofReal ((sparseCoordPriorPMF n hn).toProbDist ξ) •
    shiftedGaussianSampleMeasure q (sparseMeanVec ε ξ)

/-- Definitional expansion of `sparseGaussianMixMeasure`. -/
lemma sparseGaussianMixMeasure_def (n : ℕ) (hn : 1 ≤ n) (q : ℕ) (ε : ℝ) :
    sparseGaussianMixMeasure n hn q ε =
      ∑ ξ : Fin n → Bool, ENNReal.ofReal ((sparseCoordPriorPMF n hn).toProbDist ξ) •
        shiftedGaussianSampleMeasure q (sparseMeanVec ε ξ) := by rfl

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => simp [ha, ih]

/-- `stdGaussianSampleMeasure n q` is a probability measure. -/
instance instIsProbabilityMeasureStdGaussianSampleMeasure (n q : ℕ) :
    IsProbabilityMeasure (stdGaussianSampleMeasure n q) := by
  rw [stdGaussianSampleMeasure_def]; infer_instance

/-- `shiftedGaussianSampleMeasure q μ` is a probability measure for every shift `μ`. -/
instance instIsProbabilityMeasureShiftedGaussianSampleMeasure {n : ℕ} (q : ℕ) (μ : Fin n → ℝ) :
    IsProbabilityMeasure (shiftedGaussianSampleMeasure q μ) := by
  rw [shiftedGaussianSampleMeasure_def]; infer_instance

/-- `sparseGaussianMixMeasure n hn q ε` is a probability measure. -/
instance instIsProbabilityMeasureSparseGaussianMixMeasure (n : ℕ) (hn : 1 ≤ n) (q : ℕ) (ε : ℝ) :
    IsProbabilityMeasure (sparseGaussianMixMeasure n hn q ε) := by
  constructor
  rw [sparseGaussianMixMeasure_def, measure_finset_sum_apply]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact (sparseCoordPriorPMF n hn).isProbDist_toProbDist.sum_ofReal

/-! ### 2. Joint Gaussian PDFs and Lebesgue `withDensity` Identities -/

/-- Joint probability density function $f_y$ of `q` independent draws from $\mathcal{N}(0, I_n)$. -/
noncomputable def jointStdGaussianPDF (n q : ℕ) (x : Fin q → Fin n → ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) ^ (n * q) *
    ∏ j : Fin n, Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin q, (x i j) ^ 2)

/-- Definitional expansion of `jointStdGaussianPDF`. -/
lemma jointStdGaussianPDF_def (n q : ℕ) :
    jointStdGaussianPDF n q = fun x ↦ (1 / Real.sqrt (2 * Real.pi)) ^ (n * q) *
      ∏ j : Fin n, Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin q, (x i j) ^ 2) := by rfl

/-- Pointwise evaluation of `jointStdGaussianPDF`. -/
@[simp, grind =] lemma jointStdGaussianPDF_apply (n q : ℕ) (x : Fin q → Fin n → ℝ) :
    jointStdGaussianPDF n q x = (1 / Real.sqrt (2 * Real.pi)) ^ (n * q) *
      ∏ j : Fin n, Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin q, (x i j) ^ 2) := by rfl

/-- Joint probability density function $f_n$ of `q` independent draws from
$\mathcal{N}(\boldsymbol{\mu}, I_n)$ averaged over $\boldsymbol{\mu} \sim \mathcal{D}$. -/
noncomputable def jointMixGaussianPDF (n q : ℕ) (ε : ℝ) (x : Fin q → Fin n → ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) ^ (n * q) *
    ∏ j : Fin n, (Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin q, (x i j) ^ 2) *
      (1 - 1 / Real.sqrt n + (1 / Real.sqrt n) *
        Real.exp ((ε / Real.sqrt (Real.sqrt n)) * (∑ i : Fin q, x i j) -
          (q : ℝ) * ε ^ 2 / (2 * Real.sqrt n))))

/-- Definitional expansion of `jointMixGaussianPDF`. -/
lemma jointMixGaussianPDF_def (n q : ℕ) (ε : ℝ) :
    jointMixGaussianPDF n q ε = fun x ↦ (1 / Real.sqrt (2 * Real.pi)) ^ (n * q) *
      ∏ j : Fin n, (Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin q, (x i j) ^ 2) *
        (1 - 1 / Real.sqrt n + (1 / Real.sqrt n) *
          Real.exp ((ε / Real.sqrt (Real.sqrt n)) * (∑ i : Fin q, x i j) -
            (q : ℝ) * ε ^ 2 / (2 * Real.sqrt n)))) := by rfl

/-- Pointwise evaluation of `jointMixGaussianPDF`. -/
@[simp, grind =] lemma jointMixGaussianPDF_apply (n q : ℕ) (ε : ℝ) (x : Fin q → Fin n → ℝ) :
    jointMixGaussianPDF n q ε x = (1 / Real.sqrt (2 * Real.pi)) ^ (n * q) *
      ∏ j : Fin n, (Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin q, (x i j) ^ 2) *
        (1 - 1 / Real.sqrt n + (1 / Real.sqrt n) *
          Real.exp ((ε / Real.sqrt (Real.sqrt n)) * (∑ i : Fin q, x i j) -
            (q : ℝ) * ε ^ 2 / (2 * Real.sqrt n)))) := by rfl

/-- Strict positivity of `jointStdGaussianPDF`. -/
theorem jointStdGaussianPDF_pos (n q : ℕ) (x : Fin q → Fin n → ℝ) :
    0 < jointStdGaussianPDF n q x := by
  rw [jointStdGaussianPDF_apply]
  exact mul_pos (pow_pos (div_pos one_pos (Real.sqrt_pos.mpr (by positivity))) _)
    (Finset.prod_pos fun _ _ ↦ Real.exp_pos _)

/-- Nonnegativity of `jointStdGaussianPDF`. -/
theorem jointStdGaussianPDF_nonneg (n q : ℕ) (x : Fin q → Fin n → ℝ) :
    0 ≤ jointStdGaussianPDF n q x := (jointStdGaussianPDF_pos n q x).le

/-- Strict positivity of `jointMixGaussianPDF` for `1 ≤ n`. -/
theorem jointMixGaussianPDF_pos {n : ℕ} (hn : 1 ≤ n) (q : ℕ) (ε : ℝ) (x : Fin q → Fin n → ℝ) :
    0 < jointMixGaussianPDF n q ε x := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsub_nn : 0 ≤ 1 - 1 / Real.sqrt n :=
    sub_nonneg.mpr (div_le_one_of_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast hn)) (by positivity))
  rw [jointMixGaussianPDF_apply]
  refine mul_pos (pow_pos (div_pos one_pos (Real.sqrt_pos.mpr (by positivity))) _)
    (Finset.prod_pos fun _ _ ↦ mul_pos (Real.exp_pos _) (add_pos_of_nonneg_of_pos hsub_nn ?_))
  exact mul_pos (div_pos one_pos (Real.sqrt_pos.mpr hn_pos)) (Real.exp_pos _)

/-- Nonnegativity of `jointMixGaussianPDF` for `1 ≤ n`. -/
theorem jointMixGaussianPDF_nonneg {n : ℕ} (hn : 1 ≤ n) (q : ℕ) (ε : ℝ)
    (x : Fin q → Fin n → ℝ) : 0 ≤ jointMixGaussianPDF n q ε x :=
  (jointMixGaussianPDF_pos hn q ε x).le

private lemma pi_withDensity_ofReal {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasureSpace (α i)] [∀ i, SigmaFinite (volume : Measure (α i))]
    {f : ∀ i, α i → ℝ} (hf_nn : ∀ i y, 0 ≤ f i y) (hf_int : ∀ i, Integrable (f i) volume) :
    Measure.pi (fun i ↦ (volume : Measure (α i)).withDensity (fun y ↦ ENNReal.ofReal (f i y))) =
      (volume : Measure (∀ i, α i)).withDensity (fun x ↦ ENNReal.ofReal (∏ i, f i (x i))) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  let g : ∀ i, α i → ℝ := fun i ↦ (s i).indicator (f i)
  have hg_nn (i) (y) : 0 ≤ g i y := Set.indicator_nonneg (fun z _ ↦ hf_nn i z) y
  have hg_int (i) : Integrable (g i) volume := (hf_int i).indicator (hs i)
  have hind_prod (x : ∀ i, α i) :
      (Set.univ.pi s).indicator (fun x ↦ ENNReal.ofReal (∏ i, f i (x i))) x =
        ENNReal.ofReal (∏ i, g i (x i)) := by
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]; congr 1
      exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hx i trivial) _).symm
    · rw [Set.indicator_of_notMem hx]; rw [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨i₀, hi₀⟩ := hx
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _),
        ENNReal.ofReal_zero]
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [hind_prod]
  rw [volume_pi, ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod_dep hg_int)
      (Filter.Eventually.of_forall fun x ↦ Finset.prod_nonneg fun i _ ↦ hg_nn i (x i)),
    integral_fintype_prod_eq_prod g,
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ integral_nonneg (hg_nn i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hg_int i) (Filter.Eventually.of_forall (hg_nn i)),
    withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]
  refine lintegral_congr fun y ↦ by by_cases hy : y ∈ s i <;> simp [g, hy]

private lemma shiftedGaussianPDF_eq {n : ℕ} (q : ℕ) (μ : Fin n → ℝ) (x : Fin q → Fin n → ℝ) :
    (∏ i : Fin q, ∏ j : Fin n, gaussianPDFReal (μ j) 1 (x i j)) =
      (1 / Real.sqrt (2 * Real.pi)) ^ (n * q) *
        ∏ j : Fin n, Real.exp (∑ i : Fin q, -(x i j - μ j) ^ 2 / 2) := by
  rw [Finset.prod_comm]
  have hterm (j : Fin n) (i : Fin q) : gaussianPDFReal (μ j) 1 (x i j) =
      (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x i j - μ j) ^ 2 / 2) := by
    simp [gaussianPDFReal_def, one_div]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← pow_mul, mul_comm q n]

private lemma shiftedGaussianSampleMeasure_eq_withDensity {n : ℕ} (q : ℕ) (μ : Fin n → ℝ) :
    shiftedGaussianSampleMeasure q μ =
      volume.withDensity (fun x ↦ ENNReal.ofReal ((1 / Real.sqrt (2 * Real.pi)) ^ (n * q) *
        ∏ j : Fin n, Real.exp (∑ i : Fin q, -(x i j - μ j) ^ 2 / 2))) := by
  have h1 (j : Fin n) : gaussianReal (μ j) 1 =
      volume.withDensity (fun t ↦ ENNReal.ofReal (gaussianPDFReal (μ j) 1 t)) := by
    rw [gaussianReal_of_var_ne_zero (μ j) one_ne_zero, gaussianPDF_def]
  have hrow : Measure.pi (fun j : Fin n ↦ gaussianReal (μ j) 1) =
      volume.withDensity (fun y : Fin n → ℝ ↦
        ENNReal.ofReal (∏ j : Fin n, gaussianPDFReal (μ j) 1 (y j))) := by
    simp_rw [h1]
    exact pi_withDensity_ofReal (fun j ↦ gaussianPDFReal_nonneg (μ j) 1)
      (fun j ↦ integrable_gaussianPDFReal (μ j) 1)
  have hrow_int : Integrable (fun y : Fin n → ℝ ↦
      ∏ j : Fin n, gaussianPDFReal (μ j) 1 (y j)) volume := by
    rw [volume_pi]; exact Integrable.fintype_prod_dep fun j ↦ integrable_gaussianPDFReal (μ j) 1
  rw [shiftedGaussianSampleMeasure_def]; simp_rw [hrow]
  rw [pi_withDensity_ofReal
    (fun _ y ↦ Finset.prod_nonneg fun j _ ↦ gaussianPDFReal_nonneg (μ j) 1 (y j))
    (fun _ ↦ hrow_int)]
  simp_rw [shiftedGaussianPDF_eq]

/-- `stdGaussianSampleMeasure n q` has Lebesgue density `jointStdGaussianPDF n q`. -/
theorem stdGaussianSampleMeasure_eq_withDensity (n q : ℕ) :
    stdGaussianSampleMeasure n q =
      MeasureTheory.volume.withDensity (fun x ↦ ENNReal.ofReal (jointStdGaussianPDF n q x)) := by
  rw [← shiftedGaussianSampleMeasure_zero, shiftedGaussianSampleMeasure_eq_withDensity]
  congr 1; ext x; congr 1; rw [jointStdGaussianPDF_apply]; congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by simp; ring

/-- `sparseGaussianMixMeasure n hn q ε` has Lebesgue density `jointMixGaussianPDF n q ε`. -/
theorem sparseGaussianMixMeasure_eq_withDensity (n : ℕ) (hn : 1 ≤ n) (q : ℕ) (ε : ℝ) :
    sparseGaussianMixMeasure n hn q ε =
      MeasureTheory.volume.withDensity
        (fun x ↦ ENNReal.ofReal (jointMixGaussianPDF n q ε x)) := by
  let g : (Fin n → Bool) → (Fin q → Fin n → ℝ) → ℝ := fun ξ x ↦
    (1 / Real.sqrt (2 * Real.pi)) ^ (n * q) *
      ∏ j : Fin n, Real.exp (∑ i : Fin q, -(x i j - sparseMeanVec ε ξ j) ^ 2 / 2)
  have hg_nn (ξ) (x) : 0 ≤ g ξ x :=
    mul_nonneg (pow_nonneg (by positivity) _) (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  have hg_meas (ξ) : Measurable (fun x ↦ ENNReal.ofReal (g ξ x)) := by fun_prop
  have hpoint (x : Fin q → Fin n → ℝ) :
      (∑ ξ : Fin n → Bool, (sparseCoordPriorPMF n hn).toProbDist ξ * g ξ x) =
        jointMixGaussianPDF n q ε x := by
    simp only [g, toProbDist_sparseCoordPriorPMF, jointMixGaussianPDF_apply]
    have hfac (ξ : Fin n → Bool) :
        (∏ j : Fin n, if ξ j then 1 / Real.sqrt n else 1 - 1 / Real.sqrt n) *
          ((1 / Real.sqrt (2 * Real.pi)) ^ (n * q) *
            ∏ j : Fin n, Real.exp (∑ i : Fin q, -(x i j - sparseMeanVec ε ξ j) ^ 2 / 2)) =
          (1 / Real.sqrt (2 * Real.pi)) ^ (n * q) * ∏ j : Fin n,
            ((if ξ j then 1 / Real.sqrt n else 1 - 1 / Real.sqrt n) *
              Real.exp (∑ i : Fin q, -(x i j - sparseMeanVec ε ξ j) ^ 2 / 2)) := by
      rw [← mul_assoc, mul_comm _ ((1 / Real.sqrt (2 * Real.pi)) ^ (n * q)), mul_assoc,
        Finset.prod_mul_distrib]
    simp_rw [hfac, ← Finset.mul_sum]; congr 1
    let F : Fin n → Bool → ℝ := fun j b ↦
      (if b then 1 / Real.sqrt n else 1 - 1 / Real.sqrt n) * Real.exp (∑ i : Fin q,
        -(x i j - (if b then ε / Real.sqrt (Real.sqrt n) else 0)) ^ 2 / 2)
    change (∑ ξ : Fin n → Bool, ∏ j : Fin n, F j (ξ j)) = _
    rw [← Fintype.prod_sum]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Fintype.sum_bool]; simp only [F, Bool.false_eq_true, ↓reduceIte, sub_zero]
    have hfalse : (∑ i : Fin q, -(x i j) ^ 2 / 2) = -(1 / 2 : ℝ) * ∑ i : Fin q, (x i j) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsq : (ε / Real.sqrt (Real.sqrt n)) ^ 2 = ε ^ 2 / Real.sqrt n := by
      rw [div_pow, Real.sq_sqrt (Real.sqrt_nonneg n)]
    have htrue : (∑ i : Fin q, -(x i j - ε / Real.sqrt (Real.sqrt n)) ^ 2 / 2) =
        (-(1 / 2 : ℝ) * ∑ i : Fin q, (x i j) ^ 2) +
          ((ε / Real.sqrt (Real.sqrt n)) * (∑ i : Fin q, x i j) -
            (q : ℝ) * ε ^ 2 / (2 * Real.sqrt n)) := by
      have hexp (i : Fin q) : -(x i j - ε / Real.sqrt (Real.sqrt n)) ^ 2 / 2 =
          -(1 / 2 : ℝ) * (x i j) ^ 2 + (ε / Real.sqrt (Real.sqrt n)) * x i j -
            (ε / Real.sqrt (Real.sqrt n)) ^ 2 / 2 := by ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsq]; ring
    rw [hfalse, htrue, Real.exp_add]; ring
  ext s hs
  rw [sparseGaussianMixMeasure_def, measure_finset_sum_apply, withDensity_apply _ hs]
  simp_rw [shiftedGaussianSampleMeasure_eq_withDensity, smul_apply, smul_eq_mul,
    withDensity_apply _ hs]
  have hsum_eq : (∑ ξ : Fin n → Bool,
      ENNReal.ofReal ((sparseCoordPriorPMF n hn).toProbDist ξ) *
        ∫⁻ x in s, ENNReal.ofReal (g ξ x)) =
      ∫⁻ x in s, ∑ ξ : Fin n → Bool,
        ENNReal.ofReal ((sparseCoordPriorPMF n hn).toProbDist ξ) * ENNReal.ofReal (g ξ x) := by
    have hcm (ξ : Fin n → Bool) := (lintegral_const_mul
      (ENNReal.ofReal ((sparseCoordPriorPMF n hn).toProbDist ξ)) (hg_meas ξ)
      (μ := volume.restrict s)).symm
    rw [Finset.sum_congr rfl fun ξ _ ↦ hcm ξ]
    have hind (S : Finset (Fin n → Bool)) :
        (∑ ξ ∈ S, ∫⁻ x in s,
          ENNReal.ofReal ((sparseCoordPriorPMF n hn).toProbDist ξ) * ENNReal.ofReal (g ξ x)) =
          ∫⁻ x in s, ∑ ξ ∈ S,
            ENNReal.ofReal ((sparseCoordPriorPMF n hn).toProbDist ξ) * ENNReal.ofReal (g ξ x) := by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.sum_insert ha, ih]
        simp_rw [Finset.sum_insert ha]
        rw [← lintegral_add_left ((hg_meas a).const_mul _)]
    exact hind Finset.univ
  change (∑ ξ : Fin n → Bool, ENNReal.ofReal ((sparseCoordPriorPMF n hn).toProbDist ξ) *
    ∫⁻ x in s, ENNReal.ofReal (g ξ x)) = _
  rw [hsum_eq]
  refine lintegral_congr fun x ↦ ?_
  rw [← hpoint x, ENNReal.ofReal_sum_of_nonneg fun ξ _ ↦
    mul_nonneg ((sparseCoordPriorPMF n hn).toProbDist_nonneg ξ) (hg_nn ξ x)]
  exact Finset.sum_congr rfl fun ξ _ ↦
    (ENNReal.ofReal_mul ((sparseCoordPriorPMF n hn).toProbDist_nonneg ξ)).symm

/-- Source-discrepancy witness: at `n = 1, q = 2`, integrating the literal `(2π)^{-n/2}` expression
from `uniformity-of-mon.tex` over `Fin 2 → Fin 1 → ℝ` yields `√(2π) ≠ 1`. -/
theorem integral_literalPrefactorStdPDF_fin_two_one :
    (∫ x : Fin 2 → Fin 1 → ℝ, (1 / Real.sqrt (2 * Real.pi)) *
      ∏ j : Fin 1, Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin 2, (x i j) ^ 2)) =
      Real.sqrt (2 * Real.pi) ∧ Real.sqrt (2 * Real.pi) ≠ 1 := by
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
  have hrew (x : Fin 2 → Fin 1 → ℝ) :
      (∏ j : Fin 1, Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin 2, (x i j) ^ 2)) =
        ∏ i : Fin 2, Real.exp (-(x i 0) ^ 2 / 2) := by
    rw [Fin.prod_univ_one, Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ by congr 1; ring
  have h1d : (∫ y : Fin 1 → ℝ, Real.exp (-(y 0) ^ 2 / 2)) = Real.sqrt (2 * Real.pi) := by
    have hprod1 (y : Fin 1 → ℝ) :
        Real.exp (-(y 0) ^ 2 / 2) = ∏ j : Fin 1, Real.exp (-(y j) ^ 2 / 2) := by
      rw [Fin.prod_univ_one]
    simp_rw [hprod1]
    rw [integral_fintype_prod_volume_eq_pow (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)),
      Fintype.card_fin, pow_one]
    have heq (u : ℝ) : Real.exp (-u ^ 2 / 2) = Real.sqrt (2 * Real.pi) * gaussianPDFReal 0 1 u := by
      simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
      field_simp [hsqrt_ne]
    simp_rw [heq]
    rw [integral_const_mul, integral_gaussianPDFReal_eq_one 0 one_ne_zero, mul_one]
  refine ⟨?_, ((Real.lt_sqrt zero_le_one).mpr (by linarith [Real.two_le_pi])).ne'⟩
  simp_rw [hrew]
  rw [integral_const_mul,
    integral_fintype_prod_volume_eq_pow (fun y : Fin 1 → ℝ ↦ Real.exp (-(y 0) ^ 2 / 2)),
    Fintype.card_fin, h1d]
  field_simp [hsqrt_ne]

/-! ### 3. Coordinate Sums and Ratio-Term Concentration -/

/-- Sum $\mathbf{X}_j = \sum_{i = 1}^q x_{i, j}$ of coordinate `j` across `q` samples. -/
def gaussianCoordSum {n q : ℕ} (x : Fin q → Fin n → ℝ) (j : Fin n) : ℝ := ∑ i : Fin q, x i j

/-- Definitional expansion of `gaussianCoordSum`. -/
lemma gaussianCoordSum_def {n q : ℕ} (x : Fin q → Fin n → ℝ) :
    gaussianCoordSum x = fun j ↦ ∑ i : Fin q, x i j := by rfl

/-- Evaluation of `gaussianCoordSum` at coordinate `j`. -/
@[simp, grind =] lemma gaussianCoordSum_apply {n q : ℕ} (x : Fin q → Fin n → ℝ) (j : Fin n) :
    gaussianCoordSum x j = ∑ i : Fin q, x i j := by rfl

/-- Coordinate likelihood-ratio deviation
$\mathbf{W}_j = \exp(\varepsilon \mathbf{X}_j / n^{1/4} - q \varepsilon^2 / (2\sqrt{n})) - 1$. -/
noncomputable def gaussianRatioTerm (n q : ℕ) (ε : ℝ) (x : Fin q → Fin n → ℝ) (j : Fin n) : ℝ :=
  Real.exp ((ε / Real.sqrt (Real.sqrt n)) * gaussianCoordSum x j -
    (q : ℝ) * ε ^ 2 / (2 * Real.sqrt n)) - 1

/-- Definitional expansion of `gaussianRatioTerm`. -/
lemma gaussianRatioTerm_def (n q : ℕ) (ε : ℝ) (x : Fin q → Fin n → ℝ) :
    gaussianRatioTerm n q ε x = fun j ↦
      Real.exp ((ε / Real.sqrt (Real.sqrt n)) * gaussianCoordSum x j -
        (q : ℝ) * ε ^ 2 / (2 * Real.sqrt n)) - 1 := by rfl

/-- Evaluation of `gaussianRatioTerm` at coordinate `j`. -/
@[simp, grind =] lemma gaussianRatioTerm_apply (n q : ℕ) (ε : ℝ)
    (x : Fin q → Fin n → ℝ) (j : Fin n) :
    gaussianRatioTerm n q ε x j =
      Real.exp ((ε / Real.sqrt (Real.sqrt n)) * gaussianCoordSum x j -
        (q : ℝ) * ε ^ 2 / (2 * Real.sqrt n)) - 1 := by rfl

private lemma one_lt_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 < Real.log (n : ℝ) := by
  have hexp_neg : (1 / 3 : ℝ) < Real.exp (-1) := by
    have h56 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6) := by linarith [Real.add_one_le_exp (-1 / 6 : ℝ)]
    have hpow := pow_le_pow_left₀ (by norm_num) h56 6
    rw [← Real.exp_nat_mul, show (6 : ℕ) * (-1 / 6 : ℝ) = -1 by norm_num] at hpow
    exact (by norm_num : (1 / 3 : ℝ) < (5 / 6 : ℝ) ^ 6).trans_le hpow
  have hexp1 : Real.exp 1 < (n : ℝ) := by
    have hmul := mul_lt_mul_of_pos_right hexp_neg
      (mul_pos (by norm_num : (0 : ℝ) < 3) (Real.exp_pos 1))
    rw [show (1 / 3 : ℝ) * (3 * Real.exp 1) = Real.exp 1 by ring,
      show Real.exp (-1) * (3 * Real.exp 1) = 3 * (Real.exp (-1) * Real.exp 1) by ring,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
    exact hmul.trans_le (by exact_mod_cast hn)
  simpa using Real.log_lt_log (Real.exp_pos 1) hexp1

private lemma exp_le_one_div_one_sub {z : ℝ} (hz : z < 1) : Real.exp z ≤ 1 / (1 - z) := by
  rw [le_div_iff₀ (sub_pos.mpr hz)]
  calc
    Real.exp z * (1 - z) ≤ Real.exp z * Real.exp (-z) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-z)]) (Real.exp_pos z).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma scaled_query_le {n q : ℕ} {ε : ℝ} (hn_pos : (0 : ℝ) < n) (hε : 0 < ε)
    (hlog_pos : 0 < Real.log n) (hq : (q : ℝ) ≤ Real.sqrt n / (256 * ε ^ 2 * (Real.log n) ^ 4)) :
    (q : ℝ) * ε ^ 2 / Real.sqrt n ≤ 1 / (256 * (Real.log n) ^ 4) := by
  have h1 := (le_div_iff₀ (by positivity : 0 < 256 * ε ^ 2 * (Real.log n) ^ 4)).mp hq
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hn_pos) (by positivity)]; nlinarith

private lemma iIndepFun_eval_coord (n q : ℕ) (j : Fin n) :
    iIndepFun (fun (i : Fin q) (x : Fin q → Fin n → ℝ) ↦ x i j)
      (stdGaussianSampleMeasure n q) := by
  rw [stdGaussianSampleMeasure_def, ← Measure.infinitePi_eq_pi]
  exact iIndepFun_infinitePi (X := fun (_ : Fin q) (y : Fin n → ℝ) ↦ y j)
    (fun _ ↦ measurable_pi_apply j)

private lemma hasLaw_eval_coord (n q : ℕ) (i : Fin q) (j : Fin n) :
    HasLaw (fun x : Fin q → Fin n → ℝ ↦ x i j) (gaussianReal 0 1)
      (stdGaussianSampleMeasure n q) := by
  rw [stdGaussianSampleMeasure_def]
  have hmp : MeasurePreserving (fun x : Fin q → Fin n → ℝ ↦ x i j)
      (Measure.pi fun _ : Fin q ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
      (gaussianReal 0 1) :=
    (measurePreserving_eval (μ := fun _ : Fin n ↦ gaussianReal 0 1) j).comp
      (measurePreserving_eval (μ := fun _ : Fin q ↦
        Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) i)
  exact ⟨hmp.measurable.aemeasurable, hmp.map_eq⟩

private lemma measurableSet_forall_abs_gaussianRatioTerm_le (n q : ℕ) (ε : ℝ) :
    MeasurableSet {x : Fin q → Fin n → ℝ |
      ∀ j : Fin n, |gaussianRatioTerm n q ε x j| ≤ 1 / Real.log n} := by
  have heq : {x : Fin q → Fin n → ℝ |
      ∀ j : Fin n, |gaussianRatioTerm n q ε x j| ≤ 1 / Real.log n} =
      ⋂ j : Fin n, {x | |gaussianRatioTerm n q ε x j| ≤ 1 / Real.log n} := by ext x; simp
  rw [heq]
  refine MeasurableSet.iInter fun j ↦ measurableSet_le ?_ measurable_const
  simp only [gaussianRatioTerm_apply, gaussianCoordSum_apply]; fun_prop

/-- High-probability bound on $\mathbf{W}_j$: for `3 ≤ n`, `0 < ε`, and `(q : ℝ) ≤ √n /
(256 * ε^2 * (log n)^4)`, with probability at least `1 - 1 / n` under
`stdGaussianSampleMeasure n q`, every `j` satisfies `|gaussianRatioTerm n q ε x j| ≤ 1 / log n`. -/
theorem prob_forall_abs_gaussianRatioTerm_le {n q : ℕ} {ε : ℝ} (hn : 3 ≤ n) (hε : 0 < ε)
    (hq : (q : ℝ) ≤ Real.sqrt n / (256 * ε ^ 2 * (Real.log n) ^ 4)) :
    1 - 1 / (n : ℝ) ≤
      (stdGaussianSampleMeasure n q).real
        {x | ∀ j : Fin n, |gaussianRatioTerm n q ε x j| ≤ 1 / Real.log n} := by
  have hlog1 : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le hn
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rcases Nat.eq_zero_or_pos q with rfl | hq_pos
  · have huniv : {x : Fin 0 → Fin n → ℝ |
        ∀ j : Fin n, |gaussianRatioTerm n 0 ε x j| ≤ 1 / Real.log n} = Set.univ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; intro _
      simp only [gaussianRatioTerm_apply, gaussianCoordSum_apply, Finset.univ_eq_empty,
        Finset.sum_empty, mul_zero, CharP.cast_eq_zero, zero_mul, zero_div, Real.exp_zero,
        sub_self, abs_zero]
      positivity
    rw [huniv, probReal_univ]; linarith [div_nonneg zero_le_one hn_pos.le]
  have hqr_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  let t : ℝ := 4 * Real.sqrt q * Real.log n
  let G : Set (Fin q → Fin n → ℝ) :=
    {x | ∀ j : Fin n, |gaussianRatioTerm n q ε x j| ≤ 1 / Real.log n}
  have hG_meas : MeasurableSet G := measurableSet_forall_abs_gaussianRatioTerm_le n q ε
  let B : Fin n → Set (Fin q → Fin n → ℝ) := fun j ↦ {x | t ≤ |gaussianCoordSum x j|}
  have hsub : Gᶜ ⊆ ⋃ j : Fin n, B j := by
    intro x hx
    simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hx
    obtain ⟨j, hj⟩ := hx; rw [Set.mem_iUnion]; refine ⟨j, ?_⟩
    by_contra hlt; simp only [B, Set.mem_ofPred_eq, not_le] at hlt
    have hu_le := scaled_query_le hn_pos hε hlog_pos hq
    have hterm1 : |(ε / Real.sqrt (Real.sqrt n)) * gaussianCoordSum x j| ≤
        1 / (4 * Real.log n) := by
      rw [abs_mul, abs_of_pos (by positivity)]
      refine (mul_le_mul_of_nonneg_left hlt.le (by positivity)).trans ?_
      have hsqrt_le : ε / Real.sqrt (Real.sqrt n) * Real.sqrt q ≤
          1 / (16 * (Real.log n) ^ 2) := by
        have hsq_eq : (ε / Real.sqrt (Real.sqrt n) * Real.sqrt q) ^ 2 =
            (q : ℝ) * ε ^ 2 / Real.sqrt n := by
          rw [mul_pow, div_pow, Real.sq_sqrt hqr_pos.le, Real.sq_sqrt (Real.sqrt_nonneg n)]; ring
        have := Real.sqrt_le_sqrt (hsq_eq.trans_le (hu_le.trans_eq
          (show (1 / (16 * (Real.log n) ^ 2)) ^ 2 = 1 / (256 * (Real.log n) ^ 4) by ring).symm))
        rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at this
      calc
        ε / Real.sqrt (Real.sqrt n) * (4 * Real.sqrt q * Real.log n)
            = (ε / Real.sqrt (Real.sqrt n) * Real.sqrt q) * (4 * Real.log n) := by ring
        _ ≤ (1 / (16 * (Real.log n) ^ 2)) * (4 * Real.log n) :=
            mul_le_mul_of_nonneg_right hsqrt_le (by positivity)
        _ = 1 / (4 * Real.log n) := by field_simp [hlog_pos.ne']; ring
    have hterm2 : (q : ℝ) * ε ^ 2 / (2 * Real.sqrt n) ≤ 1 / (4 * Real.log n) := by
      have h1 : (q : ℝ) * ε ^ 2 / (2 * Real.sqrt n) ≤ 1 / (512 * (Real.log n) ^ 4) := by
        have hdiv := div_le_div_of_nonneg_right hu_le (by norm_num : (0 : ℝ) ≤ 2)
        exact (by ring : (q : ℝ) * ε ^ 2 / (2 * Real.sqrt n) =
          ((q : ℝ) * ε ^ 2 / Real.sqrt n) / 2).trans_le
          (hdiv.trans_eq (by ring))
      refine h1.trans ((one_div_le_one_div (by positivity) (by positivity)).mpr ?_)
      nlinarith [sq_nonneg (Real.log n - 1), sq_nonneg ((Real.log n) ^ 2 - 1)]
    set z : ℝ := (ε / Real.sqrt (Real.sqrt n)) * gaussianCoordSum x j -
      (q : ℝ) * ε ^ 2 / (2 * Real.sqrt n)
    have hnn2 : 0 ≤ (q : ℝ) * ε ^ 2 / (2 * Real.sqrt n) := by positivity
    have hz_abs : |z| ≤ 1 / (2 * Real.log n) := by
      calc
        |z| ≤ |(ε / Real.sqrt (Real.sqrt n)) * gaussianCoordSum x j| +
            |(q : ℝ) * ε ^ 2 / (2 * Real.sqrt n)| := abs_sub _ _
        _ = |(ε / Real.sqrt (Real.sqrt n)) * gaussianCoordSum x j| +
            (q : ℝ) * ε ^ 2 / (2 * Real.sqrt n) := by rw [abs_of_nonneg hnn2]
        _ ≤ 1 / (4 * Real.log n) + 1 / (4 * Real.log n) := add_le_add hterm1 hterm2
        _ = 1 / (2 * Real.log n) := by ring
    have hz_lo : -(1 / Real.log n) ≤ Real.exp z - 1 := by
      have h3 := (one_div_le_one_div (by positivity : 0 < 2 * Real.log n) hlog_pos).mpr
        (by linarith)
      linarith [(abs_le.mp hz_abs).1, Real.add_one_le_exp z]
    have hz_hi : Real.exp z - 1 ≤ 1 / Real.log n := by
      have h1 : z ≤ 1 / (2 * Real.log n) := (abs_le.mp hz_abs).2
      have hlt_half : 1 / (2 * Real.log n) < 1 / 2 :=
        (one_div_lt_one_div (by positivity) (by norm_num)).mpr (by linarith)
      have hexp := exp_le_one_div_one_sub (h1.trans_lt (hlt_half.trans (by norm_num)))
      calc
        Real.exp z - 1 ≤ 1 / (1 - z) - 1 := by linarith
        _ = z / (1 - z) := by field_simp [(by linarith : 1 - z ≠ 0)]; ring
        _ ≤ (1 / (2 * Real.log n)) / (1 / 2) :=
            (div_le_div_of_nonneg_right h1 (by linarith)).trans
              (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith))
        _ = 1 / Real.log n := by field_simp [hlog_pos.ne']
    exact hj.not_ge (abs_le.mpr ⟨hz_lo, hz_hi⟩)
  have hB_bound (j : Fin n) : (stdGaussianSampleMeasure n q).real (B j) ≤ 1 / (n : ℝ) ^ 2 := by
    have htail := measureReal_abs_sum_mul_ge_le_of_hasLaw_gaussianReal
      (iIndepFun_eval_coord n q j) (fun i ↦ hasLaw_eval_coord n q i j) (fun _ ↦ (1 : ℝ))
      Finset.univ (by positivity : 0 ≤ t) hqr_pos (by simp [Finset.sum_const, nsmul_eq_mul])
    have hB_eq : B j = {x | t ≤ |∑ i ∈ Finset.univ, (1 : ℝ) * x i j|} := by
      ext x; simp [B, gaussianCoordSum_apply]
    rw [hB_eq]; refine htail.trans ?_
    have hexp_arg : -t ^ 2 / (2 * (q : ℝ)) = -8 * (Real.log n) ^ 2 := by
      dsimp [t]
      rw [show (4 * Real.sqrt q * Real.log n) ^ 2 = 16 * (q : ℝ) * (Real.log n) ^ 2 by
        rw [mul_pow, mul_pow, Real.sq_sqrt hqr_pos.le]; ring]
      field_simp [hqr_pos.ne']; ring
    rw [hexp_arg]
    have h2_le : (2 : ℝ) ≤ Real.exp (Real.log n) := by
      rw [Real.exp_log hn_pos]; exact_mod_cast (by omega : 2 ≤ n)
    calc
      2 * Real.exp (-8 * (Real.log n) ^ 2)
          ≤ Real.exp (Real.log n) * Real.exp (-8 * (Real.log n) ^ 2) :=
            mul_le_mul_of_nonneg_right h2_le (Real.exp_pos _).le
      _ = Real.exp (Real.log n - 8 * (Real.log n) ^ 2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-2 * Real.log n) := Real.exp_le_exp.mpr (by nlinarith)
      _ = 1 / (n : ℝ) ^ 2 := by
            rw [show -2 * Real.log (n : ℝ) = -(2 * Real.log (n : ℝ)) by ring, Real.exp_neg,
              show (2 : ℝ) * Real.log n = (2 : ℕ) * Real.log n by norm_num, Real.exp_nat_mul,
              Real.exp_log hn_pos, one_div]
  have hcompl_le : (stdGaussianSampleMeasure n q).real Gᶜ ≤ 1 / (n : ℝ) := by
    calc
      (stdGaussianSampleMeasure n q).real Gᶜ
          ≤ ∑ j : Fin n, (stdGaussianSampleMeasure n q).real (B j) :=
            (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le B)
      _ ≤ ∑ _ : Fin n, (1 / (n : ℝ) ^ 2) := Finset.sum_le_sum fun j _ ↦ hB_bound j
      _ = 1 / (n : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hn_pos.ne']
  linarith [probReal_compl_eq_one_sub (μ := stdGaussianSampleMeasure n q) hG_meas]

/-! ### 4. Sum of Exponentials of Gaussians via MGF and Chebyshev -/

private lemma measurePreserving_flip_stdGaussian (n q : ℕ) :
    MeasurePreserving (fun (x : Fin q → Fin n → ℝ) (j : Fin n) (i : Fin q) ↦ x i j)
      (stdGaussianSampleMeasure n q)
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin q ↦ gaussianReal 0 1) := by
  let e1 := (MeasurableEquiv.curry (Fin q) (Fin n) ℝ).symm
  let e2 := MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin q ↦ ℝ) (Equiv.prodComm (Fin q) (Fin n))
  let e3 := MeasurableEquiv.curry (Fin n) (Fin q) ℝ
  have hfun : (fun (x : Fin q → Fin n → ℝ) (j : Fin n) (i : Fin q) ↦ x i j) = e3 ∘ e2 ∘ e1 := rfl
  refine ⟨e3.measurable.comp (e2.measurable.comp e1.measurable), ?_⟩
  rw [stdGaussianSampleMeasure_def]; simp_rw [← Measure.infinitePi_eq_pi]
  rw [hfun, ← Measure.map_map e3.measurable (e2.measurable.comp e1.measurable),
    ← Measure.map_map e2.measurable e1.measurable]
  change (((Measure.infinitePi fun _ : Fin q ↦ Measure.infinitePi fun _ : Fin n ↦
    gaussianReal 0 1).map (MeasurableEquiv.curry (Fin q) (Fin n) ℝ).symm).map e2).map e3 = _
  rw [Measure.infinitePi_map_curry_symm]
  dsimp only [e2, e3]
  rw [Measure.infinitePi_map_piCongrLeft (fun _ : Fin n × Fin q ↦ gaussianReal 0 1)
    (Equiv.prodComm (Fin q) (Fin n))]
  exact Measure.infinitePi_map_curry fun _ _ ↦ gaussianReal 0 1

private lemma integral_exp_sum_col (q : ℕ) (t : ℝ) :
    (∫ z : Fin q → ℝ, Real.exp (t * ∑ i : Fin q, z i)
      ∂Measure.pi (fun _ : Fin q ↦ gaussianReal 0 1)) = Real.exp ((q : ℝ) * t ^ 2 / 2) := by
  simp_rw [Finset.mul_sum, Real.exp_sum]
  rw [integral_fintype_prod_eq_pow (fun u : ℝ ↦ Real.exp (t * u)), Fintype.card_fin]
  have h1d : (∫ u : ℝ, Real.exp (t * u) ∂gaussianReal 0 1) = Real.exp (t ^ 2 / 2) := by
    simpa [mgf] using congr_fun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) t
  rw [h1d, ← Real.exp_nat_mul]; congr 1; ring

private lemma memLp_exp_sum_col (q : ℕ) (t : ℝ) :
    MemLp (fun z : Fin q → ℝ ↦ Real.exp (t * ∑ i : Fin q, z i)) 2
      (Measure.pi fun _ : Fin q ↦ gaussianReal 0 1) := by
  have hmeas : Measurable (fun z : Fin q → ℝ ↦ Real.exp (t * ∑ i : Fin q, z i)) := by fun_prop
  rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable]
  have hsq : (fun z : Fin q → ℝ ↦ Real.exp (t * ∑ i : Fin q, z i) ^ 2) =
      fun z ↦ ∏ i : Fin q, Real.exp ((2 * t) * z i) := by
    ext z; rw [sq, ← Real.exp_add, ← add_mul, ← two_mul, Finset.mul_sum, Real.exp_sum]
  rw [hsq]; exact Integrable.fintype_prod fun _ ↦ integrable_exp_mul_gaussianReal (2 * t)

private lemma variance_exp_sum_col (q : ℕ) (t : ℝ) :
    Var[fun z : Fin q → ℝ ↦ Real.exp (t * ∑ i : Fin q, z i);
      Measure.pi fun _ : Fin q ↦ gaussianReal 0 1] =
        Real.exp (2 * (q : ℝ) * t ^ 2) - Real.exp ((q : ℝ) * t ^ 2) := by
  rw [variance_eq_sub (memLp_exp_sum_col q t)]
  have hsq_int : (∫ z : Fin q → ℝ, (Real.exp (t * ∑ i : Fin q, z i)) ^ 2
      ∂Measure.pi (fun _ : Fin q ↦ gaussianReal 0 1)) = Real.exp (2 * (q : ℝ) * t ^ 2) := by
    have hsq (z : Fin q → ℝ) :
        (Real.exp (t * ∑ i : Fin q, z i)) ^ 2 = Real.exp ((2 * t) * ∑ i : Fin q, z i) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    simp_rw [hsq]; rw [integral_exp_sum_col q (2 * t)]; congr 1; ring
  change (∫ z : Fin q → ℝ, (Real.exp (t * ∑ i : Fin q, z i)) ^ 2
      ∂Measure.pi (fun _ : Fin q ↦ gaussianReal 0 1)) -
    (∫ z : Fin q → ℝ, Real.exp (t * ∑ i : Fin q, z i)
      ∂Measure.pi (fun _ : Fin q ↦ gaussianReal 0 1)) ^ 2 = _
  rw [hsq_int, integral_exp_sum_col q t, sq (Real.exp _), ← Real.exp_add]; congr 2; ring

/-- Chebyshev concentration for the sum of exponentials of independent Gaussian coordinate sums:
for `3 ≤ n`, `0 < ε`, and `(q : ℝ) ≤ √n / (256 * ε^2 * (log n)^4)`, with probability at least
`1 - 1 / √(log n)` under `stdGaussianSampleMeasure n q`,
`n * exp(q * ε^2 / (2 * √n)) - √n / (log n)^(1/4) ≤ ∑ j, exp((ε / √(√n)) * X_j)`. -/
theorem prob_sum_exp_gaussianCoordSum_ge {n q : ℕ} {ε : ℝ} (hn : 3 ≤ n) (hε : 0 < ε)
    (hq : (q : ℝ) ≤ Real.sqrt n / (256 * ε ^ 2 * (Real.log n) ^ 4)) :
    1 - 1 / Real.sqrt (Real.log n) ≤
      (stdGaussianSampleMeasure n q).real
        {x | (n : ℝ) * Real.exp ((q : ℝ) * ε ^ 2 / (2 * Real.sqrt n)) -
          Real.sqrt n / (Real.log n) ^ (1 / 4 : ℝ) ≤
            ∑ j : Fin n, Real.exp ((ε / Real.sqrt (Real.sqrt n)) * gaussianCoordSum x j)} := by
  have hlog1 : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le hn
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let colμ : Measure (Fin q → ℝ) := Measure.pi fun _ : Fin q ↦ gaussianReal 0 1
  let P' : Measure (Fin n → Fin q → ℝ) := Measure.pi fun _ : Fin n ↦ colμ
  let t : ℝ := ε / Real.sqrt (Real.sqrt n)
  have ht_sq : t ^ 2 = ε ^ 2 / Real.sqrt n := by
    dsimp [t]; rw [div_pow, Real.sq_sqrt (Real.sqrt_nonneg n)]
  let Z : (Fin q → ℝ) → ℝ := fun z ↦ Real.exp (t * ∑ i : Fin q, z i)
  let S : (Fin n → Fin q → ℝ) → ℝ := ∑ j : Fin n, fun y ↦ Z (y j)
  have hS_apply (y : Fin n → Fin q → ℝ) : S y = ∑ j : Fin n, Z (y j) := by simp [S]
  have hZ_meas : Measurable Z := by fun_prop
  have hS_meas : Measurable S := by rw [funext hS_apply]; fun_prop
  have hS_memLp : MemLp S 2 P' :=
    memLp_finsetSum' Finset.univ fun j _ ↦
      (memLp_exp_sum_col q t).comp_measurePreserving
        (measurePreserving_eval (μ := fun _ : Fin n ↦ colμ) j)
  let u : ℝ := (q : ℝ) * ε ^ 2 / Real.sqrt n
  have hu_le : u ≤ 1 / (256 * (Real.log n) ^ 4) := scaled_query_le hn_pos hε hlog_pos hq
  have hmean : P'[S] = (n : ℝ) * Real.exp ((q : ℝ) * ε ^ 2 / (2 * Real.sqrt n)) := by
    simp_rw [hS_apply]
    rw [integral_finsetSum Finset.univ (f := fun j (y : Fin n → Fin q → ℝ) ↦ Z (y j)) fun j _ ↦
      ((memLp_exp_sum_col q t).comp_measurePreserving
        (measurePreserving_eval (μ := fun _ : Fin n ↦ colμ) j)).integrable one_le_two]
    have hterm (j : Fin n) :
        (∫ y, Z (y j) ∂P') = Real.exp ((q : ℝ) * ε ^ 2 / (2 * Real.sqrt n)) := by
      rw [integral_comp_eval hZ_meas.aestronglyMeasurable, integral_exp_sum_col q t, ht_sq]; ring_nf
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hvar_le : Var[S; P'] ≤ (n : ℝ) / Real.log n := by
    rw [variance_sum_pi (fun _ ↦ memLp_exp_sum_col q t)]
    have h1 (_ : Fin n) : Var[Z; colμ] ≤ 1 / Real.log n := by
      rw [variance_exp_sum_col q t, ht_sq,
        show 2 * (q : ℝ) * (ε ^ 2 / Real.sqrt n) = 2 * u by dsimp [u]; ring,
        show (q : ℝ) * (ε ^ 2 / Real.sqrt n) = u by dsimp [u]; ring]
      have hpow4 : Real.log n ≤ (Real.log n) ^ 4 := by
        nlinarith [sq_nonneg (Real.log n - 1), sq_nonneg ((Real.log n) ^ 2 - 1)]
      have h2u_lt : 2 * u < 1 / 2 := by
        have := (one_div_le_one_div (by positivity : 0 < 256 * (Real.log n) ^ 4)
          (by norm_num : (0 : ℝ) < 256)).mpr (by linarith)
        linarith
      have hexp2u := exp_le_one_div_one_sub (h2u_lt.trans (by norm_num))
      have hexpu : 1 ≤ Real.exp u := Real.one_le_exp (by positivity)
      calc
        Real.exp (2 * u) - Real.exp u ≤ 1 / (1 - 2 * u) - 1 := by linarith
        _ = (2 * u) / (1 - 2 * u) := by field_simp [(by linarith : 1 - 2 * u ≠ 0)]; ring
        _ ≤ (2 * u) / (1 / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
        _ = 4 * u := by ring
        _ ≤ 4 * (1 / (256 * (Real.log n) ^ 4)) := mul_le_mul_of_nonneg_left hu_le (by norm_num)
        _ ≤ 1 / Real.log n := by
            rw [show 4 * (1 / (256 * (Real.log n) ^ 4)) = 1 / (64 * (Real.log n) ^ 4) by ring,
              one_div_le_one_div (by positivity) hlog_pos]; linarith
    calc
      (∑ j : Fin n, Var[Z; colμ]) ≤ ∑ _ : Fin n, (1 / Real.log n) :=
        Finset.sum_le_sum fun j _ ↦ h1 j
      _ = (n : ℝ) / Real.log n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
  let c : ℝ := Real.sqrt n / (Real.log n) ^ (1 / 4 : ℝ)
  have hc_sq : c ^ 2 = (n : ℝ) / Real.sqrt (Real.log n) := by
    dsimp [c]
    rw [div_pow, Real.sq_sqrt hn_pos.le, ← Real.rpow_natCast ((Real.log n) ^ (1 / 4 : ℝ)) 2,
      ← Real.rpow_mul hlog_pos.le, show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow]
  have hcheb_real : P'.real {y | c ≤ |S y - P'[S]|} ≤ 1 / Real.sqrt (Real.log n) := by
    have hdiv_le : Var[S; P'] / c ^ 2 ≤ 1 / Real.sqrt (Real.log n) := by
      calc
        Var[S; P'] / c ^ 2 ≤ ((n : ℝ) / Real.log n) / c ^ 2 :=
          div_le_div_of_nonneg_right hvar_le (sq_nonneg c)
        _ = ((n : ℝ) / Real.log n) / ((n : ℝ) / Real.sqrt (Real.log n)) := by rw [hc_sq]
        _ = 1 / Real.sqrt (Real.log n) := by
          have hsqrt_ne : Real.sqrt (Real.log n) ≠ 0 := (Real.sqrt_pos.mpr hlog_pos).ne'
          have hmul : Real.sqrt (Real.log n) * Real.sqrt (Real.log n) = Real.log n :=
            Real.mul_self_sqrt hlog_pos.le
          field_simp [hn_pos.ne', hlog_pos.ne', hsqrt_ne]; linarith
    rw [measureReal_def]
    calc
      (P' {y | c ≤ |S y - P'[S]|}).toReal
          ≤ (ENNReal.ofReal (Var[S; P'] / c ^ 2)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top
              (meas_ge_le_variance_div_sq hS_memLp (by positivity))
      _ = Var[S; P'] / c ^ 2 :=
            ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg c))
      _ ≤ 1 / Real.sqrt (Real.log n) := hdiv_le
  let E' : Set (Fin n → Fin q → ℝ) := {y | P'[S] - c ≤ S y}
  have hE'_meas : MeasurableSet E' := measurableSet_le measurable_const hS_meas
  have hcompl_sub : E'ᶜ ⊆ {y | c ≤ |S y - P'[S]|} := fun y hy ↦ by
    simp only [E', Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hy
    exact (by linarith : c ≤ -(S y - P'[S])).trans (neg_le_abs _)
  have hP'_ge : 1 - 1 / Real.sqrt (Real.log n) ≤ P'.real E' := by
    have := (measureReal_mono hcompl_sub).trans hcheb_real
    linarith [probReal_compl_eq_one_sub (μ := P') hE'_meas]
  have hmp := measurePreserving_flip_stdGaussian n q
  have hpre : (fun (x : Fin q → Fin n → ℝ) (j : Fin n) (i : Fin q) ↦ x i j) ⁻¹' E' =
      {x | (n : ℝ) * Real.exp ((q : ℝ) * ε ^ 2 / (2 * Real.sqrt n)) -
        Real.sqrt n / (Real.log n) ^ (1 / 4 : ℝ) ≤
          ∑ j : Fin n, Real.exp ((ε / Real.sqrt (Real.sqrt n)) * gaussianCoordSum x j)} := by
    ext x; change P'[S] - c ≤ S (fun j i ↦ x i j) ↔ _; rw [hmean, hS_apply]; rfl
  rw [← hpre, measureReal_def, hmp.measure_preimage hE'_meas.nullMeasurableSet, ← measureReal_def]
  exact hP'_ge

/-! ### 5. Likelihood-Ratio Lower Bound -/

/-- Asymptotic error bound
`1 / n + 1 / √(log n) + (1 - exp(-(1 / (log n)^(1/4)) - 1 / (log n)^2))`. -/
noncomputable def gaussianErrorBound (n : ℕ) : ℝ :=
  1 / (n : ℝ) + 1 / Real.sqrt (Real.log n) +
    (1 - Real.exp (-(1 / (Real.log n) ^ (1 / 4 : ℝ)) - 1 / (Real.log n) ^ 2))

/-- Definitional expansion of `gaussianErrorBound`. -/
lemma gaussianErrorBound_def :
    gaussianErrorBound = fun n : ℕ ↦
      1 / (n : ℝ) + 1 / Real.sqrt (Real.log n) +
        (1 - Real.exp (-(1 / (Real.log n) ^ (1 / 4 : ℝ)) - 1 / (Real.log n) ^ 2)) := by rfl

/-- Evaluation of `gaussianErrorBound` at `n`. -/
@[simp, grind =] lemma gaussianErrorBound_apply (n : ℕ) :
    gaussianErrorBound n =
      1 / (n : ℝ) + 1 / Real.sqrt (Real.log n) +
        (1 - Real.exp (-(1 / (Real.log n) ^ (1 / 4 : ℝ)) - 1 / (Real.log n) ^ 2)) := by rfl

/-- The error bound `gaussianErrorBound n` tends to `0` as `n → ∞`. -/
theorem tendsto_gaussianErrorBound_zero :
    Filter.Tendsto gaussianErrorBound Filter.atTop (nhds 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht1 : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (nhds 0) := by
    simpa only [Function.comp_def, one_div] using
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have ht2 : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt (Real.log (n : ℝ))) atTop (nhds 0) := by
    have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ))) atTop atTop := by
      simpa only [Function.comp_def, ← Real.sqrt_eq_rpow] using
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hlog
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hsqrt
  have ht3 : Tendsto (fun n : ℕ ↦ 1 / (Real.log (n : ℝ)) ^ (1 / 4 : ℝ)) atTop (nhds 0) := by
    have hrpow : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (1 / 4 : ℝ)) atTop atTop := by
      simpa only [Function.comp_def] using
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hlog
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hrpow
  have ht4 : Tendsto (fun n : ℕ ↦ 1 / (Real.log (n : ℝ)) ^ 2) atTop (nhds 0) := by
    have hsq : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2) atTop atTop := by
      simpa only [Function.comp_def] using (tendsto_pow_atTop (by omega : 2 ≠ 0)).comp hlog
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hsq
  have hexp : Tendsto (fun n : ℕ ↦
      1 - Real.exp (-(1 / (Real.log (n : ℝ)) ^ (1 / 4 : ℝ)) - 1 / (Real.log (n : ℝ)) ^ 2))
      atTop (nhds 0) := by
    have harg : Tendsto (fun n : ℕ ↦
        -(1 / (Real.log (n : ℝ)) ^ (1 / 4 : ℝ)) - 1 / (Real.log (n : ℝ)) ^ 2) atTop (nhds 0) := by
      simpa using ht3.neg.sub ht4
    have hc : Tendsto (fun n : ℕ ↦ Real.exp
        (-(1 / (Real.log (n : ℝ)) ^ (1 / 4 : ℝ)) - 1 / (Real.log (n : ℝ)) ^ 2))
        atTop (nhds 1) := by
      simpa only [Function.comp_def, Real.exp_zero] using
        Real.continuous_exp.continuousAt.tendsto.comp harg
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hc
  simpa [gaussianErrorBound_def] using (ht1.add ht2).add hexp

private lemma exp_sub_sq_le_one_add {z : ℝ} (hz : -3 / 5 ≤ z) :
    Real.exp (z - z ^ 2) ≤ 1 + z := by
  by_cases hz0 : 0 ≤ z
  · have hpos : 0 < 1 - z + z ^ 2 := by nlinarith [sq_nonneg (z - 1 / 2)]
    have hexp := exp_le_one_div_one_sub (by nlinarith [sq_nonneg (z - 1 / 2)] : z - z ^ 2 < 1)
    rw [show 1 - (z - z ^ 2) = 1 - z + z ^ 2 by ring] at hexp
    refine hexp.trans ((div_le_iff₀ hpos).mpr ?_)
    nlinarith [pow_nonneg hz0 3]
  · push Not at hz0
    set s : ℝ := -z
    have hs_pos : 0 < s := by dsimp [s]; linarith
    have hs_le : s ≤ 3 / 5 := by dsimp [s]; linarith
    set u : ℝ := s + s ^ 2
    have hbern : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 ≤ Real.exp u := by
      simpa [Finset.sum_range_succ, Nat.factorial] using
        Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ u) 4
    have hpoly : 1 ≤ (1 - s) * (1 + u + u ^ 2 / 2 + u ^ 3 / 6) := by
      have hs2 : s ^ 2 ≤ (3 / 5) ^ 2 := pow_le_pow_left₀ hs_pos.le hs_le 2
      have hs3 : s ^ 3 ≤ (3 / 5) ^ 3 := pow_le_pow_left₀ hs_pos.le hs_le 3
      have hs4 : s ^ 4 ≤ (3 / 5) ^ 4 := pow_le_pow_left₀ hs_pos.le hs_le 4
      have hs5 : s ^ 5 ≤ (3 / 5) ^ 5 := pow_le_pow_left₀ hs_pos.le hs_le 5
      have hident : (1 - s) * (1 + u + u ^ 2 / 2 + u ^ 3 / 6) - 1 =
          (s ^ 2 / 6) * (3 - 2 * s - s ^ 2 - 3 * s ^ 3 - 2 * s ^ 4 - s ^ 5) := by
        dsimp [u]; ring
      have hnn : 0 ≤ (s ^ 2 / 6) * (3 - 2 * s - s ^ 2 - 3 * s ^ 3 - 2 * s ^ 4 - s ^ 5) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    have hexp_ge : 1 ≤ (1 - s) * Real.exp u :=
      hpoly.trans (mul_le_mul_of_nonneg_left hbern (by linarith))
    have hmul := mul_le_mul_of_nonneg_right hexp_ge (Real.exp_pos (-u)).le
    rw [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
    rwa [show -u = z - z ^ 2 by dsimp [u, s]; ring, show 1 - s = 1 + z by dsimp [s]; ring] at hmul

/-- High-probability lower bound on `f_n / f_y`: for `3 ≤ n`, `0 < ε`, and `(q : ℝ) ≤ √n /
(256 * ε^2 * (log n)^4)`, with probability at least `1 - 1 / n - 1 / √(log n)` under
`stdGaussianSampleMeasure n q`, `exp(-(1 / (log n)^(1/4)) - 1 / (log n)^2)` lower-bounds
`jointMixGaussianPDF n q ε x / jointStdGaussianPDF n q x`. -/
theorem prob_jointMixGaussianPDF_div_ge {n q : ℕ} {ε : ℝ} (hn : 3 ≤ n) (hε : 0 < ε)
    (hq : (q : ℝ) ≤ Real.sqrt n / (256 * ε ^ 2 * (Real.log n) ^ 4)) :
    1 - 1 / (n : ℝ) - 1 / Real.sqrt (Real.log n) ≤
      (stdGaussianSampleMeasure n q).real
        {x | Real.exp (-(1 / (Real.log n) ^ (1 / 4 : ℝ)) - 1 / (Real.log n) ^ 2) ≤
          jointMixGaussianPDF n q ε x / jointStdGaussianPDF n q x} := by
  have hlog1 : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le hn
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let E₁ : Set (Fin q → Fin n → ℝ) :=
    {x | ∀ j : Fin n, |gaussianRatioTerm n q ε x j| ≤ 1 / Real.log n}
  let E₂ : Set (Fin q → Fin n → ℝ) :=
    {x | (n : ℝ) * Real.exp ((q : ℝ) * ε ^ 2 / (2 * Real.sqrt n)) -
      Real.sqrt n / (Real.log n) ^ (1 / 4 : ℝ) ≤
        ∑ j : Fin n, Real.exp ((ε / Real.sqrt (Real.sqrt n)) * gaussianCoordSum x j)}
  have hE₁_meas : MeasurableSet E₁ := measurableSet_forall_abs_gaussianRatioTerm_le n q ε
  have hsub : E₁ ∩ E₂ ⊆
      {x | Real.exp (-(1 / (Real.log n) ^ (1 / 4 : ℝ)) - 1 / (Real.log n) ^ 2) ≤
        jointMixGaussianPDF n q ε x / jointStdGaussianPDF n q x} := by
    rintro x ⟨hx1, hx2⟩
    simp only [Set.mem_ofPred_eq]
    have hratio_eq : jointMixGaussianPDF n q ε x / jointStdGaussianPDF n q x =
        ∏ j : Fin n, (1 + gaussianRatioTerm n q ε x j / Real.sqrt n) := by
      have hmul_eq : jointMixGaussianPDF n q ε x = jointStdGaussianPDF n q x *
          ∏ j : Fin n, (1 + gaussianRatioTerm n q ε x j / Real.sqrt n) := by
        rw [jointMixGaussianPDF_apply, jointStdGaussianPDF_apply, mul_assoc,
          ← Finset.prod_mul_distrib]
        congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
        congr 1; simp only [gaussianRatioTerm_apply, gaussianCoordSum_apply]; ring
      rw [hmul_eq, mul_div_cancel_left₀ _ (jointStdGaussianPDF_pos n q x).ne']
    rw [hratio_eq]
    have hsqrt_gt : (5 / 3 : ℝ) < Real.sqrt n :=
      (Real.lt_sqrt (by norm_num)).mpr
        ((by norm_num : (5 / 3 : ℝ) ^ 2 < 3).trans_le (by exact_mod_cast hn))
    have hprod_ge : Real.exp (∑ j : Fin n,
        (gaussianRatioTerm n q ε x j / Real.sqrt n -
          (gaussianRatioTerm n q ε x j / Real.sqrt n) ^ 2)) ≤
          ∏ j : Fin n, (1 + gaussianRatioTerm n q ε x j / Real.sqrt n) := by
      rw [Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun j _ ↦ ?_
      apply exp_sub_sq_le_one_add
      have hbound : 1 / Real.log n / Real.sqrt n ≤ 3 / 5 := by
        rw [div_div]
        exact (one_div_le_one_div_of_le (by norm_num)
          (by nlinarith : (5 / 3 : ℝ) ≤ Real.log n * Real.sqrt n)).trans_eq (by norm_num)
      have hdiv_ge := div_le_div_of_nonneg_right (abs_le.mp (hx1 j)).1 (Real.sqrt_nonneg n)
      linarith [show -(1 / Real.log (n : ℝ)) / Real.sqrt n = -(1 / Real.log n / Real.sqrt n)
        by ring]
    refine (Real.exp_le_exp.mpr ?_).trans hprod_ge
    have hsum_split : (∑ j : Fin n, (gaussianRatioTerm n q ε x j / Real.sqrt n -
        (gaussianRatioTerm n q ε x j / Real.sqrt n) ^ 2)) =
          (1 / Real.sqrt n) * (∑ j : Fin n, gaussianRatioTerm n q ε x j) -
            (1 / (n : ℝ)) * (∑ j : Fin n, (gaussianRatioTerm n q ε x j) ^ 2) := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]; congr 1
      · exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · refine Finset.sum_congr rfl fun j _ ↦ by rw [div_pow, Real.sq_sqrt hn_pos.le]; ring
    rw [hsum_split]
    have hsq_sum : (1 / (n : ℝ)) * (∑ j : Fin n, (gaussianRatioTerm n q ε x j) ^ 2) ≤
        1 / (Real.log n) ^ 2 := by
      have hj_sq (j : Fin n) : (gaussianRatioTerm n q ε x j) ^ 2 ≤ 1 / (Real.log n) ^ 2 := by
        simpa [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hx1 j) 2
      calc
        (1 / (n : ℝ)) * (∑ j : Fin n, (gaussianRatioTerm n q ε x j) ^ 2)
            ≤ (1 / (n : ℝ)) * (∑ _ : Fin n, (1 / (Real.log n) ^ 2)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hj_sq j) (by positivity)
        _ = 1 / (Real.log n) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hn_pos.ne']
    let u : ℝ := (q : ℝ) * ε ^ 2 / (2 * Real.sqrt n)
    have hW_sum : -(Real.sqrt n / (Real.log n) ^ (1 / 4 : ℝ)) ≤
        ∑ j : Fin n, gaussianRatioTerm n q ε x j := by
      have hterm (j : Fin n) : gaussianRatioTerm n q ε x j =
          Real.exp (-u) * Real.exp ((ε / Real.sqrt (Real.sqrt n)) * gaussianCoordSum x j) - 1 := by
        simp only [gaussianRatioTerm_apply, sub_eq_add_neg, ← Real.exp_add]; congr 2; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hmul := mul_le_mul_of_nonneg_left hx2 (Real.exp_pos (-u)).le
      have hexp_cancel : Real.exp (-u) * ((n : ℝ) * Real.exp u -
          Real.sqrt n / (Real.log n) ^ (1 / 4 : ℝ)) =
            (n : ℝ) - Real.exp (-u) * (Real.sqrt n / (Real.log n) ^ (1 / 4 : ℝ)) := by
        rw [mul_sub, ← mul_assoc, mul_comm (Real.exp (-u)) (n : ℝ), mul_assoc, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, mul_one]
      have hterm_le : Real.exp (-u) * (Real.sqrt n / (Real.log n) ^ (1 / 4 : ℝ)) ≤
          Real.sqrt n / (Real.log n) ^ (1 / 4 : ℝ) :=
        mul_le_of_le_one_left (by positivity)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
      linarith
    have hmul := mul_le_mul_of_nonneg_left hW_sum (by positivity : 0 ≤ 1 / Real.sqrt n)
    have hsimp : (1 / Real.sqrt n) * -(Real.sqrt n / (Real.log n) ^ (1 / 4 : ℝ)) =
        -(1 / (Real.log n) ^ (1 / 4 : ℝ)) := by field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
    linarith
  have hP₁ := prob_forall_abs_gaussianRatioTerm_le hn hε hq
  have hP₂ := prob_sum_exp_gaussianCoordSum_ge hn hε hq
  have hunion := measureReal_union_add_inter' (μ := stdGaussianSampleMeasure n q) (t := E₂) hE₁_meas
  have hle1 : (stdGaussianSampleMeasure n q).real (E₁ ∪ E₂) ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  exact (by linarith : 1 - 1 / (n : ℝ) - 1 / Real.sqrt (Real.log n) ≤
    (stdGaussianSampleMeasure n q).real (E₁ ∩ E₂)).trans (measureReal_mono hsub)

/-! ### 6. Event Indistinguishability and Sample Lower Bound -/

/-- One-sided measurable event indistinguishability: for `3 ≤ n`, `0 < ε`, and `(q : ℝ) ≤ √n /
(256 * ε^2 * (log n)^4)`, every measurable event `Y` satisfies
`(stdGaussianSampleMeasure n q).real Y - (sparseGaussianMixMeasure n hn1 q ε).real Y ≤
gaussianErrorBound n`. -/
theorem stdGaussianSampleMeasure_sub_sparseGaussianMixMeasure_le {n q : ℕ} (hn1 : 1 ≤ n)
    (hn : 3 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (hq : (q : ℝ) ≤ Real.sqrt n / (256 * ε ^ 2 * (Real.log n) ^ 4))
    {Y : Set (Fin q → Fin n → ℝ)} (hY : MeasurableSet Y) :
    (stdGaussianSampleMeasure n q).real Y - (sparseGaussianMixMeasure n hn1 q ε).real Y ≤
      gaussianErrorBound n := by
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans (one_lt_log_of_three_le hn)
  let r : ℝ := Real.exp (-(1 / (Real.log n) ^ (1 / 4 : ℝ)) - 1 / (Real.log n) ^ 2)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_le_one : r ≤ 1 := Real.exp_le_one_iff.mpr
    (by linarith [show 0 < 1 / (Real.log n) ^ (1 / 4 : ℝ) by positivity,
      show 0 < 1 / (Real.log n) ^ 2 by positivity])
  let G : Set (Fin q → Fin n → ℝ) :=
    {x | r ≤ jointMixGaussianPDF n q ε x / jointStdGaussianPDF n q x}
  have hstd_meas : Measurable (jointStdGaussianPDF n q) := by rw [jointStdGaussianPDF_def]; fun_prop
  have hmix_meas : Measurable (jointMixGaussianPDF n q ε) := by
    rw [jointMixGaussianPDF_def]; fun_prop
  have hG_meas : MeasurableSet G := measurableSet_le measurable_const (hmix_meas.div hstd_meas)
  have hYG_meas : MeasurableSet (Y ∩ G) := hY.inter hG_meas
  have hmix_ge : r * (stdGaussianSampleMeasure n q).real (Y ∩ G) ≤
      (sparseGaussianMixMeasure n hn1 q ε).real Y := by
    have henn : ENNReal.ofReal r * stdGaussianSampleMeasure n q (Y ∩ G) ≤
        sparseGaussianMixMeasure n hn1 q ε Y := by
      have hfstd_m : Measurable fun x ↦ ENNReal.ofReal (jointStdGaussianPDF n q x) :=
        ENNReal.measurable_ofReal.comp hstd_meas
      have hfmix_m : Measurable fun x ↦ ENNReal.ofReal (jointMixGaussianPDF n q ε x) :=
        ENNReal.measurable_ofReal.comp hmix_meas
      calc
        ENNReal.ofReal r * stdGaussianSampleMeasure n q (Y ∩ G)
            = ∫⁻ x in Y ∩ G, ENNReal.ofReal r * ENNReal.ofReal (jointStdGaussianPDF n q x) := by
              rw [stdGaussianSampleMeasure_eq_withDensity, withDensity_apply _ hYG_meas,
                ← lintegral_const_mul _ hfstd_m]
        _ ≤ ∫⁻ x in Y ∩ G, ENNReal.ofReal (jointMixGaussianPDF n q ε x) := by
              refine setLIntegral_mono hfmix_m fun x hx ↦ ?_
              rw [← ENNReal.ofReal_mul hr_pos.le]
              exact ENNReal.ofReal_le_ofReal
                ((le_div_iff₀ (jointStdGaussianPDF_pos n q x)).mp hx.2)
        _ = sparseGaussianMixMeasure n hn1 q ε (Y ∩ G) := by
              rw [sparseGaussianMixMeasure_eq_withDensity, withDensity_apply _ hYG_meas]
        _ ≤ sparseGaussianMixMeasure n hn1 q ε Y := measure_mono Set.inter_subset_left
    have hto := ENNReal.toReal_mono (measure_ne_top _ Y) henn
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr_pos.le, ← measureReal_def,
      ← measureReal_def] at hto
  have hstd_split : (stdGaussianSampleMeasure n q).real Y ≤
      (stdGaussianSampleMeasure n q).real (Y ∩ G) +
        (stdGaussianSampleMeasure n q).real Gᶜ := by
    have hsub_u : Y ⊆ (Y ∩ G) ∪ Gᶜ := fun x hx ↦
      if hxG : x ∈ G then Or.inl ⟨hx, hxG⟩ else Or.inr hxG
    exact (measureReal_mono hsub_u).trans (measureReal_union_le _ _)
  have hGc_le : (stdGaussianSampleMeasure n q).real Gᶜ ≤
      1 / (n : ℝ) + 1 / Real.sqrt (Real.log n) := by
    linarith [probReal_compl_eq_one_sub (μ := stdGaussianSampleMeasure n q) hG_meas,
      prob_jointMixGaussianPDF_div_ge hn hε hq]
  have hYG_le_one : (stdGaussianSampleMeasure n q).real (Y ∩ G) ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have h1mr : (1 - r) * (stdGaussianSampleMeasure n q).real (Y ∩ G) ≤ 1 - r :=
    mul_le_of_le_one_right (sub_nonneg.mpr hr_le_one) hYG_le_one
  rw [gaussianErrorBound_apply]; linarith

/-- General-margin Gaussian sample lower bound: for every `δ > 0`, there exists `N₀ ≥ 3` such
that for all `n ≥ N₀`, `ε > 0`, `q : ℕ`, and measurable `alg : (Fin q → Fin n → ℝ) → Bool`, if
`c ∈ (1 / 2, 1]` with `1 / 2 + δ ≤ c` and `alg` accepts standard samples and rejects mixture
samples each with probability at least `c`, then `(1 / 256) * √n / (ε^2 * (log n)^4) < q`. -/
theorem gaussian_sample_lower_bound_of_margin {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n → ∀ {ε : ℝ}, 0 < ε →
        ∀ (q : ℕ) (alg : (Fin q → Fin n → ℝ) → Bool), Measurable alg →
          ∀ {c : ℝ}, c ∈ Set.Ioc (1 / 2 : ℝ) 1 → 1 / 2 + δ ≤ c →
            c ≤ (stdGaussianSampleMeasure n q).real {x | alg x = true} →
            c ≤ (sparseGaussianMixMeasure n hn q ε).real {x | alg x = false} →
              (1 / 256 : ℝ) * Real.sqrt n / (ε ^ 2 * (Real.log n) ^ 4) < (q : ℝ) := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp tendsto_gaussianErrorBound_zero).2 (2 * δ) (by linarith))
  refine ⟨max 3 M, le_max_left 3 M, fun n hn hN₀ ε hε q alg halg c _ hδc hstd hmix ↦ ?_⟩
  have herr : gaussianErrorBound n < 2 * δ := hM n ((le_max_right 3 M).trans hN₀)
  by_contra hle; push Not at hle
  have hq : (q : ℝ) ≤ Real.sqrt n / (256 * ε ^ 2 * (Real.log n) ^ 4) := hle.trans_eq (by ring)
  let Y : Set (Fin q → Fin n → ℝ) := {x | alg x = true}
  have hY : MeasurableSet Y := halg (measurableSet_singleton true)
  have hcompl_eq : {x : Fin q → Fin n → ℝ | alg x = false} = Yᶜ := by ext x; simp [Y]
  have hmix_compl : (sparseGaussianMixMeasure n hn q ε).real {x | alg x = false} =
      1 - (sparseGaussianMixMeasure n hn q ε).real Y := by
    rw [hcompl_eq, probReal_compl_eq_one_sub hY]
  linarith [stdGaussianSampleMeasure_sub_sparseGaussianMixMeasure_le hn
    ((le_max_left 3 M).trans hN₀) hε hq hY]

/-- Gaussian sample-complexity lower bound at soundness threshold `0.99`. -/
theorem gaussian_sample_lower_bound :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n → ∀ {ε : ℝ}, 0 < ε →
        ∀ (q : ℕ) (alg : (Fin q → Fin n → ℝ) → Bool), Measurable alg →
          (0.99 : ℝ) ≤ (stdGaussianSampleMeasure n q).real {x | alg x = true} →
          (0.99 : ℝ) ≤ (sparseGaussianMixMeasure n hn q ε).real {x | alg x = false} →
            (1 / 256 : ℝ) * Real.sqrt n / (ε ^ 2 * (Real.log n) ^ 4) < (q : ℝ) := by
  obtain ⟨N₀, hN₀3, hN₀⟩ := gaussian_sample_lower_bound_of_margin (δ := 49 / 100) (by norm_num)
  exact ⟨N₀, hN₀3, fun n hn hnN₀ ε hε q alg halg hstd hmix ↦
    hN₀ n hn hnN₀ hε q alg halg (c := 0.99) ⟨by norm_num, by norm_num⟩ (by norm_num) hstd hmix⟩

/-- Gaussian sample-complexity lower bound at soundness threshold `2 / 3`. -/
theorem gaussian_sample_lower_bound_two_thirds :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n → ∀ {ε : ℝ}, 0 < ε →
        ∀ (q : ℕ) (alg : (Fin q → Fin n → ℝ) → Bool), Measurable alg →
          (2 / 3 : ℝ) ≤ (stdGaussianSampleMeasure n q).real {x | alg x = true} →
          (2 / 3 : ℝ) ≤ (sparseGaussianMixMeasure n hn q ε).real {x | alg x = false} →
            (1 / 256 : ℝ) * Real.sqrt n / (ε ^ 2 * (Real.log n) ^ 4) < (q : ℝ) := by
  obtain ⟨N₀, hN₀3, hN₀⟩ := gaussian_sample_lower_bound_of_margin (δ := 1 / 6) (by norm_num)
  exact ⟨N₀, hN₀3, fun n hn hnN₀ ε hε q alg halg hstd hmix ↦
    hN₀ n hn hnN₀ hε q alg halg (c := 2 / 3) ⟨by norm_num, by norm_num⟩ (by norm_num) hstd hmix⟩

/-! ### 7. Intended-Domain Non-Vacuity Witness -/

private lemma stdGaussianSampleMeasure_real_abs_sum_ge_le {n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussianSampleMeasure n q).real {x | t ≤ |∑ i : Fin q, ∑ j : Fin n, x i j|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ((q : ℝ) * (n : ℝ)))) := by
  set P : Measure (Fin q × Fin n → ℝ) := Measure.pi fun _ : Fin q × Fin n ↦ gaussianReal 0 1
  have hindep : iIndepFun (fun (k : Fin q × Fin n) (y : Fin q × Fin n → ℝ) ↦ y k) P := by
    dsimp [P]
    rw [← Measure.infinitePi_eq_pi]
    exact iIndepFun_infinitePi (X := fun _ (u : ℝ) ↦ u) (fun _ ↦ measurable_id)
  have hlaw (k : Fin q × Fin n) :
      HasLaw (fun y : Fin q × Fin n → ℝ ↦ y k) (gaussianReal 0 1) P := by
    have hmp := measurePreserving_eval (μ := fun _ : Fin q × Fin n ↦ gaussianReal 0 1) k
    exact ⟨hmp.measurable.aemeasurable, hmp.map_eq⟩
  have hV_pos : 0 < (q : ℝ) * (n : ℝ) := by positivity
  have hvar : ∑ _k ∈ (Finset.univ : Finset (Fin q × Fin n)),
      (1 : ℝ) ^ 2 * ((1 : ℝ≥0) : ℝ) ≤ (q : ℝ) * (n : ℝ) := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have htail := measureReal_abs_sum_mul_ge_le_of_hasLaw_gaussianReal
    hindep hlaw (fun _ ↦ (1 : ℝ)) Finset.univ ht hV_pos hvar
  let e := (MeasurableEquiv.curry (Fin q) (Fin n) ℝ).symm
  have hmp : MeasurePreserving e (stdGaussianSampleMeasure n q) P := by
    refine ⟨e.measurable, ?_⟩
    rw [stdGaussianSampleMeasure_def]
    dsimp [P]
    simp_rw [← Measure.infinitePi_eq_pi]
    exact Measure.infinitePi_map_curry_symm fun (_ : Fin q) (_ : Fin n) ↦ gaussianReal 0 1
  have hmeas : MeasurableSet
      {y : Fin q × Fin n → ℝ | t ≤ |∑ k ∈ Finset.univ, (1 : ℝ) * y k|} :=
    measurableSet_le measurable_const (by fun_prop)
  have hpre : e ⁻¹' {y : Fin q × Fin n → ℝ | t ≤ |∑ k ∈ Finset.univ, (1 : ℝ) * y k|} =
      {x : Fin q → Fin n → ℝ | t ≤ |∑ i : Fin q, ∑ j : Fin n, x i j|} := by
    ext x; simp [e, Fintype.sum_prod_type]
  rw [← hpre, measureReal_def, hmp.measure_preimage hmeas.nullMeasurableSet, ← measureReal_def]
  exact htail

private lemma shiftedGaussianSampleMeasure_eq_map_add {n : ℕ} (q : ℕ) (μ : Fin n → ℝ) :
    shiftedGaussianSampleMeasure q μ =
      Measure.map (fun (y : Fin q → Fin n → ℝ) i j ↦ y i j + μ j)
        (stdGaussianSampleMeasure n q) := by
  have h1 (j : Fin n) :
      Measure.map (fun u : ℝ ↦ u + μ j) (gaussianReal 0 1) = gaussianReal (μ j) 1 := by
    rw [gaussianReal_map_add_const, zero_add]
  have hsf1 : ∀ j : Fin n,
      SigmaFinite (Measure.map (fun u : ℝ ↦ u + μ j) (gaussianReal 0 1)) := fun j ↦ by
    rw [h1 j]; infer_instance
  have hrow : Measure.map (fun (row : Fin n → ℝ) j ↦ row j + μ j)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) =
      Measure.pi fun j : Fin n ↦ gaussianReal (μ j) 1 := by
    rw [@Measure.pi_map_pi _ _ _ _ _ _ _ _ hsf1
      (fun j ↦ (measurable_id.add_const (μ j)).aemeasurable)]
    simp_rw [h1]
  have hsf2 : ∀ _ : Fin q, SigmaFinite (Measure.map (fun (row : Fin n → ℝ) j ↦ row j + μ j)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) := fun _ ↦ by
    rw [hrow]; infer_instance
  rw [stdGaussianSampleMeasure_def, shiftedGaussianSampleMeasure_def]
  simp_rw [← hrow]
  exact (@Measure.pi_map_pi _ _ _ _ _ _ _ _ hsf2
    (fun _ ↦ (measurable_pi_iff.mpr fun j ↦
      (measurable_pi_apply j).add_const (μ j)).aemeasurable)).symm

private lemma shiftedGaussianSampleMeasure_real_ge_of_ne_false {n q : ℕ} (hn : 1 ≤ n)
    (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε) {ξ : Fin n → Bool} (hξ : ξ ≠ fun _ ↦ false) :
    let t : ℝ := (q : ℝ) * (ε / Real.sqrt (Real.sqrt n)) / 2
    1 - 2 * Real.exp (-t ^ 2 / (2 * ((q : ℝ) * (n : ℝ)))) ≤
      (shiftedGaussianSampleMeasure q (sparseMeanVec ε ξ)).real
        {x | t ≤ ∑ i : Fin q, ∑ j : Fin n, x i j} := by
  intro t
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hδ_pos : 0 < ε / Real.sqrt (Real.sqrt n) :=
    div_pos hε (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn_pos))
  have ht_nn : 0 ≤ t := by positivity
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hξ
  have hj₀_true : ξ j₀ = true := Bool.eq_true_of_not_eq_false hj₀
  have hmean_ge : ε / Real.sqrt (Real.sqrt n) ≤ ∑ j : Fin n, sparseMeanVec ε ξ j := by
    calc
      ε / Real.sqrt (Real.sqrt n) = sparseMeanVec ε ξ j₀ := by simp [sparseMeanVec, hj₀_true]
      _ ≤ ∑ j : Fin n, sparseMeanVec ε ξ j :=
          Finset.single_le_sum (fun j _ ↦ by dsimp [sparseMeanVec]; split_ifs <;> positivity)
            (Finset.mem_univ j₀)
  have hshift_ge : 2 * t ≤ (q : ℝ) * ∑ j : Fin n, sparseMeanVec ε ξ j := by
    have hmul := mul_le_mul_of_nonneg_left hmean_ge (Nat.cast_nonneg q)
    exact (by dsimp [t]; ring : 2 * t = (q : ℝ) * (ε / Real.sqrt (Real.sqrt n))).trans_le hmul
  let S : (Fin q → Fin n → ℝ) → ℝ := fun x ↦ ∑ i : Fin q, ∑ j : Fin n, x i j
  have hS_meas : Measurable S := Finset.measurable_sum _ fun i _ ↦
    Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp (measurable_pi_apply i)
  let shift : (Fin q → Fin n → ℝ) → (Fin q → Fin n → ℝ) :=
    fun y i j ↦ y i j + sparseMeanVec ε ξ j
  have hshift_meas : Measurable shift := measurable_pi_iff.mpr fun i ↦
    measurable_pi_iff.mpr fun j ↦
      ((measurable_pi_apply j).comp (measurable_pi_apply i)).add_const _
  have hS_shift (y : Fin q → Fin n → ℝ) : S y + 2 * t ≤ S (shift y) := by
    have hsum_eq : S (shift y) = S y + (q : ℝ) * ∑ j : Fin n, sparseMeanVec ε ξ j := by
      simp only [S, shift, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    linarith
  let E : Set (Fin q → Fin n → ℝ) := {x | t ≤ S x}
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const hS_meas
  have hsub : shift ⁻¹' Eᶜ ⊆ {y | t ≤ |S y|} := fun y hy ↦ by
    simp only [Set.mem_preimage, Set.mem_compl_iff, E, Set.mem_ofPred_eq, not_le] at hy
    exact (by linarith [hS_shift y] : t ≤ -S y).trans (neg_le_abs (S y))
  have hEc_le : (shiftedGaussianSampleMeasure q (sparseMeanVec ε ξ)).real Eᶜ ≤
      2 * Real.exp (-t ^ 2 / (2 * ((q : ℝ) * (n : ℝ)))) := by
    rw [shiftedGaussianSampleMeasure_eq_map_add, measureReal_def,
      Measure.map_apply hshift_meas hE_meas.compl, ← measureReal_def]
    exact (measureReal_mono hsub).trans (stdGaussianSampleMeasure_real_abs_sum_ge_le hn hq ht_nn)
  linarith [probReal_compl_eq_one_sub
    (μ := shiftedGaussianSampleMeasure q (sparseMeanVec ε ξ)) hE_meas]

private lemma toProbDist_sparseCoordPriorPMF_false_le {n : ℕ} (hn : 64 ≤ n) (hn1 : 1 ≤ n) :
    (sparseCoordPriorPMF n hn1).toProbDist (fun _ ↦ false) ≤ (1 / 256 : ℝ) := by
  rw [toProbDist_sparseCoordPriorPMF]
  simp only [Bool.false_eq_true, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsqrt8 : (8 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 8 ^ 2 ≤ n))
  have h1_le : (1 : ℝ) ≤ Real.sqrt n := by linarith
  have hsub_nn : 0 ≤ 1 - 1 / Real.sqrt n :=
    sub_nonneg.mpr (div_le_one_of_le₀ h1_le (by positivity))
  have hexp1 : 1 - 1 / Real.sqrt n ≤ Real.exp (-1 / Real.sqrt n) := by
    rw [sub_eq_neg_add, ← neg_div]
    exact Real.add_one_le_exp (-1 / Real.sqrt n)
  have hpow : (1 - 1 / Real.sqrt n) ^ n ≤ Real.exp (-Real.sqrt n) := by
    calc
      (1 - 1 / Real.sqrt n) ^ n
          ≤ (Real.exp (-1 / Real.sqrt n)) ^ n := pow_le_pow_left₀ hsub_nn hexp1 n
      _ = Real.exp ((n : ℝ) * (-1 / Real.sqrt n)) := (Real.exp_nat_mul _ n).symm
      _ = Real.exp (-Real.sqrt n) := by
          congr 1
          have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn_pos.le
          have hne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
          field_simp [hne]; linarith
  have h256 : (256 : ℝ) ≤ Real.exp 8 := by
    calc
      (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
      _ ≤ (Real.exp 1) ^ 8 :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 8
      _ = Real.exp ((8 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 8).symm
      _ = Real.exp 8 := by norm_num
  have hexp_neg8 : Real.exp (-8) ≤ (1 / 256 : ℝ) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h256
  exact hpow.trans ((Real.exp_le_exp.mpr (by linarith)).trans hexp_neg8)

/-- Intended-domain non-vacuity witness for `gaussian_sample_lower_bound`: for every dimension
`n ≥ 64` and every shift `ε > 0`, there exist sample count `q` and a measurable distinguisher
`alg : (Fin q → Fin n → ℝ) → Bool` achieving acceptance probability at least `0.99` on
`stdGaussianSampleMeasure n q` and rejection probability at least `0.99` on
`sparseGaussianMixMeasure n (by omega) q ε`. -/
theorem exists_gaussian_sample_distinguisher {n : ℕ} (hn : 64 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : ℕ) (alg : (Fin q → Fin n → ℝ) → Bool), Measurable alg ∧
      (0.99 : ℝ) ≤ (stdGaussianSampleMeasure n q).real {x | alg x = true} ∧
      (0.99 : ℝ) ≤ (sparseGaussianMixMeasure n (by omega) q ε).real {x | alg x = false} := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  let δ : ℝ := ε / Real.sqrt (Real.sqrt n)
  have hδ_pos : 0 < δ := div_pos hε (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn_pos))
  let c : ℝ := δ ^ 2 / (8 * (n : ℝ))
  have hc_pos : 0 < c := by positivity
  have htend : Tendsto (fun q : ℕ ↦ 2 * Real.exp (-(q : ℝ) * c)) atTop (𝓝 0) := by
    have harg : Tendsto (fun q : ℕ ↦ -(q : ℝ) * c) atTop atBot := by
      have h1 : Tendsto (fun q : ℕ ↦ (q : ℝ) * c) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const hc_pos
      simpa only [Function.comp_def, neg_mul] using Filter.tendsto_neg_atTop_atBot.comp h1
    simpa using (Real.tendsto_exp_atBot.comp harg).const_mul 2
  obtain ⟨q, hq1, hq_tail⟩ :=
    ((eventually_ge_atTop 1).and ((tendsto_order.mp htend).2 0.005 (by norm_num))).exists
  let t : ℝ := (q : ℝ) * δ / 2
  have ht_nn : 0 ≤ t := by positivity
  have hexp_eq : -t ^ 2 / (2 * ((q : ℝ) * (n : ℝ))) = -(q : ℝ) * c := by
    dsimp [t, c]
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hq_ne, hn_ne]; ring
  let S : (Fin q → Fin n → ℝ) → ℝ := fun x ↦ ∑ i : Fin q, ∑ j : Fin n, x i j
  have hS_meas : Measurable S := Finset.measurable_sum _ fun i _ ↦
    Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp (measurable_pi_apply i)
  let alg : (Fin q → Fin n → ℝ) → Bool := fun x ↦ decide (S x < t)
  have halg_eq : alg = fun x ↦ if S x < t then true else false := by
    ext x; by_cases h : S x < t <;> simp [alg, h]
  have halg : Measurable alg := halg_eq ▸
    Measurable.ite (measurableSet_lt hS_meas measurable_const) measurable_const measurable_const
  let E : Set (Fin q → Fin n → ℝ) := {x | t ≤ S x}
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const hS_meas
  have hstd : (0.99 : ℝ) ≤ (stdGaussianSampleMeasure n q).real {x | alg x = true} := by
    have htrue_eq : {x | alg x = true} = Eᶜ := by ext x; simp [alg, E]
    rw [htrue_eq, probReal_compl_eq_one_sub hE_meas]
    have hsub_abs : E ⊆ {x | t ≤ |S x|} := fun x hx ↦ hx.trans (le_abs_self (S x))
    have htail_std := (measureReal_mono hsub_abs).trans
      (stdGaussianSampleMeasure_real_abs_sum_ge_le hn1 hq1 ht_nn)
    rw [hexp_eq] at htail_std
    linarith
  have hmix : (0.99 : ℝ) ≤ (sparseGaussianMixMeasure n hn1 q ε).real {x | alg x = false} := by
    have hfalse_eq : {x | alg x = false} = E := by ext x; simp [alg, E]
    rw [hfalse_eq]
    let p : (Fin n → Bool) → ℝ := fun ξ ↦ (sparseCoordPriorPMF n hn1).toProbDist ξ
    let ν : (Fin n → Bool) → Measure (Fin q → Fin n → ℝ) :=
      fun ξ ↦ shiftedGaussianSampleMeasure q (sparseMeanVec ε ξ)
    have hp_nn : ∀ ξ, 0 ≤ p ξ := fun ξ ↦ (sparseCoordPriorPMF n hn1).toProbDist_nonneg ξ
    have hmix_eq : (sparseGaussianMixMeasure n hn1 q ε).real E =
        ∑ ξ : Fin n → Bool, p ξ * (ν ξ).real E := by
      rw [measureReal_def, sparseGaussianMixMeasure_def, measure_finset_sum_apply]
      simp_rw [smul_apply, smul_eq_mul]
      rw [ENNReal.toReal_sum fun ξ _ ↦
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (ν ξ) E)]
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp_nn ξ), ← measureReal_def]
    let ξ₀ : Fin n → Bool := fun _ ↦ false
    let tail : ℝ := 2 * Real.exp (-(q : ℝ) * c)
    have htail_nn : 0 ≤ tail := by positivity
    have h_erase_sum : (∑ ξ ∈ Finset.univ.erase ξ₀, p ξ) = 1 - p ξ₀ := by
      have htot : (∑ ξ : Fin n → Bool, p ξ) = 1 :=
        (sparseCoordPriorPMF n hn1).isProbDist_toProbDist.sum_eq_one
      linarith [Finset.add_sum_erase Finset.univ p (Finset.mem_univ ξ₀)]
    have hsum_ge : (1 - p ξ₀) * (1 - tail) ≤ ∑ ξ : Fin n → Bool, p ξ * (ν ξ).real E := by
      rw [← Finset.add_sum_erase Finset.univ (fun ξ ↦ p ξ * (ν ξ).real E) (Finset.mem_univ ξ₀)]
      have h0_nn : 0 ≤ p ξ₀ * (ν ξ₀).real E := mul_nonneg (hp_nn ξ₀) measureReal_nonneg
      have h_rest : (1 - p ξ₀) * (1 - tail) ≤
          ∑ ξ ∈ Finset.univ.erase ξ₀, p ξ * (ν ξ).real E := by
        rw [← h_erase_sum, Finset.sum_mul]
        refine Finset.sum_le_sum fun ξ hξ ↦ ?_
        have hξ_ne : ξ ≠ ξ₀ := (Finset.mem_erase.mp hξ).1
        have hν_ge : 1 - tail ≤ (ν ξ).real E := by
          have h := shiftedGaussianSampleMeasure_real_ge_of_ne_false hn1 hq1 hε hξ_ne
          dsimp at h
          rwa [hexp_eq] at h
        exact mul_le_mul_of_nonneg_left hν_ge (hp_nn ξ)
      linarith
    have hprod_ge : 1 - p ξ₀ - tail ≤ (1 - p ξ₀) * (1 - tail) := by
      nlinarith [mul_nonneg (hp_nn ξ₀) htail_nn]
    have hp0_le : p ξ₀ ≤ (1 / 256 : ℝ) := toProbDist_sparseCoordPriorPMF_false_le hn hn1
    linarith
  exact ⟨q, alg, halg, hstd, hmix⟩

end Papers.arxiv_2502_16355
