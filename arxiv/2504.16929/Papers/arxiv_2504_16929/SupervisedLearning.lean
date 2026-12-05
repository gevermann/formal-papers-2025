module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaden Alshammari, John Hershey, Axel
   Feldmann, William T. Freeman, Mark Hamilton, "I-Con: A Unifying Framework for Representation
   Learning", arXiv:2504.16929 (v1), https://arxiv.org/abs/2504.16929v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16929.Defs
public import Papers.arxiv_2504_16929.Kernels
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Supervised Learning Methods as Instances of I-Con

Formalization of supervised representation learning theorems in `arXiv:2504.16929v1` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Cross-Entropy Classification**: point-mass labels `pointMassKernel y`
   paired with `cosineGaussianKernel` recover multiclass cross-entropy loss and agree with
   Euclidean Gaussian prototype softmax for unit-norm embeddings and prototypes.
2. **Harmonic Loss**: Student-$t$ kernels `harmonicStudentTKernel`
   (and the `σ^2`-scaled table variant) converge as `σ → 0+` (`𝓝[>] 0`) to `harmonicProb` and
   `harmonicLoss` when features are distinct from prototypes, and to `1` with zero loss on exact
   prototype matches; as `σ → ∞`, they converge to the uniform distribution `|γ|⁻¹`.
3. **Masked Language Modeling**: empirical corpus distributions
   `empiricalCorpusKernel` yield corpus cross-entropy minus entropy, collapsing to single-token
   cross-entropy under point-mass targets.

## Main declarations

- `Papers.arxiv_2504_16929.iconCrossEntropy_pointMassKernel`,
  `Papers.arxiv_2504_16929.iconDiscreteLoss_pointMassKernel`,
  `Papers.arxiv_2504_16929.crossEntropy_eq_iconDiscreteLoss`,
  `Papers.arxiv_2504_16929.euclideanGaussianKernel_eq_cosineGaussianKernel`
- `Papers.arxiv_2504_16929.harmonicStudentTKernel`, `Papers.arxiv_2504_16929.harmonicProb`,
  `Papers.arxiv_2504_16929.harmonicLoss`,
  `Papers.arxiv_2504_16929.tendsto_iconDiscreteLoss_studentTKernel_nhdsGT_zero`,
  `Papers.arxiv_2504_16929.tendsto_iconDiscreteLoss_harmonicStudentTKernel_nhdsGT_zero`,
  `Papers.arxiv_2504_16929.tendsto_studentTKernel_match_nhdsGT_zero`,
  `Papers.arxiv_2504_16929.tendsto_harmonicStudentTKernel_atTop`,
  `Papers.arxiv_2504_16929.harmonicLoss_erratum_counterexample`
- `Papers.arxiv_2504_16929.empiricalCorpusKernel`,
  `Papers.arxiv_2504_16929.isRowStochasticCond_empiricalCorpusKernel`,
  `Papers.arxiv_2504_16929.mlm_corpus_crossEntropy_eq`,
  `Papers.arxiv_2504_16929.mlm_single_token_eq_iconDiscreteLoss`

## Source correspondence

- `supplment/feature-learning.tex`
  and `sections/table.tex` (Part C: Supervised Learning) of `arXiv:2504.16929v1`.

## Formalization Notes

- In `supplment/feature-learning.tex`, the proof writes `\sigma → \infty`
  instead of `\sigma → 0+` and omits `-\log` in the final loss expression; as `\sigma → \infty`,
  `harmonicStudentTKernel` approaches the uniform distribution `|γ|⁻¹` and the loss approaches
  `|ι| * log |γ|`, refuted by `harmonicLoss_erratum_counterexample`.
- In `sections/table.tex` (Harmonic Loss row), the denominator norm omits its exponent `2`.
-/

public section

namespace Papers.arxiv_2504_16929

open Filter Real Set
open scoped BigOperators RealInnerProductSpace Topology

section CrossEntropyClassification

/-- Cross-entropy against `pointMassKernel y` reduces to `∑ i, -Real.log (q i (y i))`. -/
theorem iconCrossEntropy_pointMassKernel {ι γ : Type*} [Fintype ι] [Fintype γ]
    [DecidableEq γ] (y : ι → γ) (q : ι → γ → ℝ) :
    iconCrossEntropy (pointMassKernel y) q = ∑ i : ι, -Real.log (q i (y i)) := by
  rw [iconCrossEntropy_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_eq_single (y i)
    (fun j _ hj ↦ by simp [pointMassKernel_apply, hj])
    (fun hy ↦ absurd (Finset.mem_univ (y i)) hy) |>.trans (by simp [pointMassKernel_apply])

/-- Discrete I-Con loss against `pointMassKernel y` reduces to `∑ i, -Real.log (q i (y i))`. -/
theorem iconDiscreteLoss_pointMassKernel {ι γ : Type*} [Fintype ι] [Fintype γ]
    [DecidableEq γ] (y : ι → γ) (q : ι → γ → ℝ) :
    iconDiscreteLoss (pointMassKernel y) q = ∑ i : ι, -Real.log (q i (y i)) := by
  rw [iconDiscreteLoss_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_eq_single (y i)
    (fun j _ hj ↦ by simp [pointMassKernel_apply, hj])
    (fun hy ↦ absurd (Finset.mem_univ (y i)) hy) |>.trans
    (by simp [pointMassKernel_apply, one_div, Real.log_inv])

/-- For a point-mass supervisory kernel, discrete I-Con loss coincides with cross-entropy. -/
theorem iconDiscreteLoss_pointMassKernel_eq_crossEntropy {ι γ : Type*} [Fintype ι] [Fintype γ]
    [DecidableEq γ] (y : ι → γ) (q : ι → γ → ℝ) :
    iconDiscreteLoss (pointMassKernel y) q = iconCrossEntropy (pointMassKernel y) q := by
  rw [iconDiscreteLoss_pointMassKernel, iconCrossEntropy_pointMassKernel]

/-- **Cross-Entropy classification as an instance of I-Con:** pairing
`pointMassKernel y` with `cosineGaussianKernel (fun _ ↦ Finset.univ) f φ τ` yields multiclass
cross-entropy loss (both summed and averaged). -/
theorem crossEntropy_eq_iconDiscreteLoss {ι γ E : Type*} [Fintype ι] [Fintype γ]
    [DecidableEq γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ι → E) (φ : γ → E) (y : ι → γ) (τ : ℝ) :
    let p := pointMassKernel y
    let q := cosineGaussianKernel (fun _ ↦ Finset.univ) f φ τ
    iconDiscreteLoss p q = ∑ i : ι, -Real.log (q i (y i)) ∧
      iconAvgLoss p q = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, -Real.log (q i (y i)) := by
  intro p q
  exact ⟨iconDiscreteLoss_pointMassKernel y q,
    by rw [iconAvgLoss_def, iconDiscreteLoss_pointMassKernel]⟩

/-- Explicit log-sum-exp softmax expansion of Cross-Entropy I-Con loss at temperature `τ`. -/
theorem crossEntropy_eq_logSumExp {ι γ E : Type*} [Fintype ι] [Fintype γ]
    [DecidableEq γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ι → E) (φ : γ → E) (y : ι → γ) (τ : ℝ) :
    iconDiscreteLoss (pointMassKernel y)
        (cosineGaussianKernel (fun _ ↦ Finset.univ) f φ τ) =
      ∑ i : ι, (Real.log (∑ k : γ, Real.exp (⟪f i, φ k⟫ / τ)) - ⟪f i, φ (y i)⟫ / τ) := by
  rw [iconDiscreteLoss_pointMassKernel]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cosineGaussianKernel_of_mem f φ τ (Finset.mem_univ (y i))]
  have hden : (∑ k : γ, Real.exp (⟪f i, φ k⟫ / τ)) ≠ 0 :=
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨y i, Finset.mem_univ (y i)⟩).ne'
  rw [Real.log_div (Real.exp_pos _).ne' hden, Real.log_exp]
  ring

/-- **Euclidean Gaussian vs. cosine softmax correspondence:** when features and prototypes have
unit norm (`‖f i‖ = 1` and `‖φ c‖ = 1`), the squared Euclidean Gaussian softmax coincides with
`cosineGaussianKernel` for every temperature `τ`. -/
theorem euclideanGaussianKernel_eq_cosineGaussianKernel {ι γ E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : ι → Finset γ) (f : ι → E) (φ : γ → E) (τ : ℝ)
    (hf : ∀ i, ‖f i‖ = 1) (hφ : ∀ c, ‖φ c‖ = 1) :
    expScoreKernel S (fun i j ↦ -(‖f i - φ j‖ ^ 2) / (2 * τ)) =
      cosineGaussianKernel S f φ τ := by
  ext i j
  classical
  by_cases hj : j ∈ S i
  · rw [expScoreKernel_of_mem _ hj, cosineGaussianKernel_of_mem _ _ _ hj]
    have hscore : ∀ k : γ, -(‖f i - φ k‖ ^ 2) / (2 * τ) = ⟪f i, φ k⟫ / τ + -(1 / τ) :=
      fun k ↦ by
        rw [norm_sub_sq_real, hf i, hφ k]
        by_cases hτ : τ = 0 <;> [simp [hτ]; (field_simp [hτ]; ring)]
    have hexp : ∀ k : γ, Real.exp (-(‖f i - φ k‖ ^ 2) / (2 * τ)) =
        Real.exp (⟪f i, φ k⟫ / τ) * Real.exp (-(1 / τ)) :=
      fun k ↦ by rw [hscore k, Real.exp_add]
    simp_rw [hexp, ← Finset.sum_mul]
    exact mul_div_mul_right _ _ (Real.exp_pos _).ne'
  · rw [expScoreKernel_of_notMem _ hj, cosineGaussianKernel_of_notMem _ _ _ hj]

/-- Unit-norm features and prototypes give identical I-Con loss under Euclidean Gaussian softmax
and `cosineGaussianKernel`. -/
theorem euclideanGaussian_crossEntropy_eq_iconDiscreteLoss {ι γ E : Type*} [Fintype ι]
    [Fintype γ] [DecidableEq γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ι → E) (φ : γ → E) (y : ι → γ) (τ : ℝ)
    (hf : ∀ i, ‖f i‖ = 1) (hφ : ∀ c, ‖φ c‖ = 1) :
    iconDiscreteLoss (pointMassKernel y)
        (expScoreKernel (fun _ ↦ Finset.univ) (fun i j ↦ -(‖f i - φ j‖ ^ 2) / (2 * τ))) =
      ∑ i : ι, -Real.log (cosineGaussianKernel (fun _ ↦ Finset.univ) f φ τ i (y i)) := by
  rw [euclideanGaussianKernel_eq_cosineGaussianKernel _ f φ τ hf hφ,
    iconDiscreteLoss_pointMassKernel]

end CrossEntropyClassification

section HarmonicLoss

/-- Student-$t$ conditional kernel over class prototypes with `2 * n - 1` degrees of freedom and
scale parameter `σ`: `studentTKernel (fun _ ↦ Finset.univ) f φ ((2 * n - 1) * σ ^ 2) n`. -/
noncomputable def harmonicStudentTKernel {ι γ E : Type*} [Fintype γ] [NormedAddCommGroup E]
    (n σ : ℝ) (f : ι → E) (φ : γ → E) : ι → γ → ℝ :=
  studentTKernel (fun _ ↦ Finset.univ) f φ ((2 * n - 1) * σ ^ 2) n

lemma harmonicStudentTKernel_def {ι γ E : Type*} [Fintype γ] [NormedAddCommGroup E]
    (n σ : ℝ) (f : ι → E) (φ : γ → E) :
    harmonicStudentTKernel n σ f φ =
      studentTKernel (fun _ ↦ Finset.univ) f φ ((2 * n - 1) * σ ^ 2) n := by rfl

@[simp, grind =]
lemma harmonicStudentTKernel_apply {ι γ E : Type*} [Fintype γ] [NormedAddCommGroup E]
    (n σ : ℝ) (f : ι → E) (φ : γ → E) (i : ι) (j : γ) :
    harmonicStudentTKernel n σ f φ i j =
      (1 + ‖f i - φ j‖ ^ 2 / ((2 * n - 1) * σ ^ 2)) ^ (-n) /
        ∑ k : γ, (1 + ‖f i - φ k‖ ^ 2 / ((2 * n - 1) * σ ^ 2)) ^ (-n) := by
  rw [harmonicStudentTKernel_def]
  exact studentTKernel_of_mem (S := fun _ ↦ Finset.univ) f φ _ _ (Finset.mem_univ j)

lemma harmonicStudentTKernel_pos {ι γ E : Type*} [Fintype γ] [NormedAddCommGroup E]
    {n σ : ℝ} (hn : 1 / 2 < n) (hσ : σ ≠ 0) (f : ι → E) (φ : γ → E) (i : ι) (j : γ) :
    0 < harmonicStudentTKernel n σ f φ i j := by
  have hs : 0 < (2 * n - 1) * σ ^ 2 := mul_pos (by linarith) (sq_pos_of_ne_zero hσ)
  rw [harmonicStudentTKernel_def]
  exact studentTKernel_pos_of_mem f φ hs n (Finset.mem_univ j)

theorem isRowStochasticCond_harmonicStudentTKernel {ι γ E : Type*} [Fintype γ] [Nonempty γ]
    [NormedAddCommGroup E] {n σ : ℝ} (hn : 1 / 2 < n) (hσ : σ ≠ 0) (f : ι → E) (φ : γ → E) :
    IsRowStochasticCond (harmonicStudentTKernel n σ f φ) := by
  have hs : 0 < (2 * n - 1) * σ ^ 2 := mul_pos (by linarith) (sq_pos_of_ne_zero hσ)
  rw [harmonicStudentTKernel_def]
  exact isRowStochasticCond_studentTKernel (fun _ ↦ Finset.univ_nonempty) f φ hs n

/-- Harmonic classification probability
`(‖f i - φ j‖ ^ 2) ^ (-n) / ∑ k, (‖f i - φ k‖ ^ 2) ^ (-n)`. -/
noncomputable def harmonicProb {ι γ E : Type*} [Fintype γ] [NormedAddCommGroup E]
    (n : ℝ) (f : ι → E) (φ : γ → E) (i : ι) (j : γ) : ℝ :=
  (‖f i - φ j‖ ^ 2) ^ (-n) / ∑ k : γ, (‖f i - φ k‖ ^ 2) ^ (-n)

lemma harmonicProb_def {ι γ E : Type*} [Fintype γ] [NormedAddCommGroup E]
    (n : ℝ) (f : ι → E) (φ : γ → E) :
    harmonicProb n f φ =
      fun i j ↦ (‖f i - φ j‖ ^ 2) ^ (-n) / ∑ k : γ, (‖f i - φ k‖ ^ 2) ^ (-n) := by rfl

@[simp, grind =]
lemma harmonicProb_apply {ι γ E : Type*} [Fintype γ] [NormedAddCommGroup E]
    (n : ℝ) (f : ι → E) (φ : γ → E) (i : ι) (j : γ) :
    harmonicProb n f φ i j =
      (‖f i - φ j‖ ^ 2) ^ (-n) / ∑ k : γ, (‖f i - φ k‖ ^ 2) ^ (-n) := by rfl

lemma harmonicProb_pos {ι γ E : Type*} [Fintype γ] [NormedAddCommGroup E]
    (n : ℝ) (f : ι → E) (φ : γ → E) (i : ι) (hneq : ∀ k : γ, f i ≠ φ k) (j : γ) :
    0 < harmonicProb n f φ i j := by
  rw [harmonicProb_apply]
  have hterm : ∀ k : γ, 0 < (‖f i - φ k‖ ^ 2) ^ (-n) := fun k ↦
    Real.rpow_pos_of_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hneq k)))) _
  exact div_pos (hterm j) (Finset.sum_pos (fun k _ ↦ hterm k) ⟨j, Finset.mem_univ j⟩)

theorem isRowStochasticCond_harmonicProb {ι γ E : Type*} [Fintype γ] [Nonempty γ]
    [NormedAddCommGroup E] (n : ℝ) (f : ι → E) (φ : γ → E) (hneq : ∀ i k, f i ≠ φ k) :
    IsRowStochasticCond (harmonicProb n f φ) := by
  rw [isRowStochasticCond_iff]
  refine ⟨fun i j ↦ (harmonicProb_pos n f φ i (hneq i) j).le, fun i ↦ ?_⟩
  simp only [harmonicProb_apply, ← Finset.sum_div]
  obtain ⟨k₀⟩ := ‹Nonempty γ›
  have hden : 0 < ∑ k : γ, (‖f i - φ k‖ ^ 2) ^ (-n) := Finset.sum_pos
    (fun k _ ↦ Real.rpow_pos_of_pos
      (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hneq i k)))) _) ⟨k₀, Finset.mem_univ k₀⟩
  exact div_self hden.ne'

/-- Harmonic cross-entropy classification loss `∑ i, -Real.log (harmonicProb n f φ i (y i))`. -/
noncomputable def harmonicLoss {ι γ E : Type*} [Fintype ι] [Fintype γ]
    [NormedAddCommGroup E] (n : ℝ) (f : ι → E) (φ : γ → E) (y : ι → γ) : ℝ :=
  ∑ i : ι, -Real.log (harmonicProb n f φ i (y i))

lemma harmonicLoss_def {ι γ E : Type*} [Fintype ι] [Fintype γ] [NormedAddCommGroup E]
    (n : ℝ) (f : ι → E) (φ : γ → E) (y : ι → γ) :
    harmonicLoss n f φ y = ∑ i : ι, -Real.log (harmonicProb n f φ i (y i)) := by rfl

lemma harmonicLoss_eq_neg_sum {ι γ E : Type*} [Fintype ι] [Fintype γ] [NormedAddCommGroup E]
    (n : ℝ) (f : ι → E) (φ : γ → E) (y : ι → γ) :
    harmonicLoss n f φ y = -∑ i : ι, Real.log (harmonicProb n f φ i (y i)) := by
  rw [harmonicLoss_def, Finset.sum_neg_distrib]

theorem harmonicLoss_eq_iconDiscreteLoss {ι γ E : Type*} [Fintype ι] [Fintype γ]
    [DecidableEq γ] [NormedAddCommGroup E]
    (n : ℝ) (f : ι → E) (φ : γ → E) (y : ι → γ) :
    iconDiscreteLoss (pointMassKernel y) (harmonicProb n f φ) = harmonicLoss n f φ y :=
  iconDiscreteLoss_pointMassKernel y (harmonicProb n f φ)

/-- Algebraic rescaling of `studentTKernel` for positive scale `s > 0`. -/
theorem studentTKernel_eq_div_add {ι γ E : Type*} [Fintype γ] [NormedAddCommGroup E]
    (f : ι → E) (φ : γ → E) {s : ℝ} (hs : 0 < s) (n : ℝ) (i : ι) (j : γ) :
    studentTKernel (fun _ ↦ Finset.univ) f φ s n i j =
      (s + ‖f i - φ j‖ ^ 2) ^ (-n) / ∑ k : γ, (s + ‖f i - φ k‖ ^ 2) ^ (-n) := by
  rw [studentTKernel_of_mem (S := fun _ ↦ Finset.univ) f φ _ _ (Finset.mem_univ j)]
  have hterm : ∀ k : γ,
      (1 + ‖f i - φ k‖ ^ 2 / s) ^ (-n) = (s + ‖f i - φ k‖ ^ 2) ^ (-n) / s ^ (-n) :=
    fun k ↦ by rw [one_add_div hs.ne', Real.div_rpow (by positivity) hs.le]
  simp_rw [hterm, ← Finset.sum_div]
  exact div_div_div_cancel_right₀ (Real.rpow_pos_of_pos hs (-n)).ne' _ _

/-- Algebraic rescaling of `harmonicStudentTKernel` for `1 / 2 < n` and `σ ≠ 0`. -/
theorem harmonicStudentTKernel_eq_div_add {ι γ E : Type*} [Fintype γ] [NormedAddCommGroup E]
    {n σ : ℝ} (hn : 1 / 2 < n) (hσ : σ ≠ 0) (f : ι → E) (φ : γ → E) (i : ι) (j : γ) :
    harmonicStudentTKernel n σ f φ i j =
      ((2 * n - 1) * σ ^ 2 + ‖f i - φ j‖ ^ 2) ^ (-n) /
        ∑ k : γ, ((2 * n - 1) * σ ^ 2 + ‖f i - φ k‖ ^ 2) ^ (-n) := by
  rw [harmonicStudentTKernel_def]
  exact studentTKernel_eq_div_add f φ (mul_pos (by linarith) (sq_pos_of_ne_zero hσ)) n i j

/-- Pointwise `s → 0+` convergence of `studentTKernel` to `harmonicProb` when `f i ≠ φ k`. -/
theorem tendsto_studentTKernel_nhdsGT_zero {ι γ E : Type*} [Fintype γ] [NormedAddCommGroup E]
    (f : ι → E) (φ : γ → E) (n : ℝ) (i : ι) (hneq : ∀ k : γ, f i ≠ φ k) (j : γ) :
    Tendsto (fun s ↦ studentTKernel (fun _ ↦ Finset.univ) f φ s n i j)
      (𝓝[>] (0 : ℝ)) (𝓝 (harmonicProb n f φ i j)) := by
  refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun s hs ↦
      (studentTKernel_eq_div_add f φ hs n i j).symm) ?_
  have hterm : ∀ k : γ, Tendsto (fun s : ℝ ↦ (s + ‖f i - φ k‖ ^ 2) ^ (-n))
      (𝓝[>] (0 : ℝ)) (𝓝 ((‖f i - φ k‖ ^ 2) ^ (-n))) := fun k ↦ by
    have hpos : 0 < ‖f i - φ k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hneq k)))
    have hadd : Tendsto (fun s : ℝ ↦ s + ‖f i - φ k‖ ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (‖f i - φ k‖ ^ 2)) := by
      have hc : Continuous (fun s : ℝ ↦ s + ‖f i - φ k‖ ^ 2) :=
        continuous_id.add continuous_const
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.continuousAt (x := (0 : ℝ)))
    exact (Real.continuousAt_rpow_const _ _ (Or.inl hpos.ne')).tendsto.comp hadd
  have hden : 0 < ∑ k : γ, (‖f i - φ k‖ ^ 2) ^ (-n) := Finset.sum_pos
    (fun k _ ↦ Real.rpow_pos_of_pos
      (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hneq k)))) _) ⟨j, Finset.mem_univ j⟩
  rw [harmonicProb_apply]
  exact (hterm j).div (tendsto_finsetSum Finset.univ fun k _ ↦ hterm k) hden.ne'

private lemma tendsto_sq_nhdsGT_zero :
    Tendsto (fun σ : ℝ ↦ σ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_pow 2 : Continuous fun σ : ℝ ↦ σ ^ 2).continuousAt (x := 0)),
    eventually_nhdsWithin_of_forall fun _ hσ ↦ sq_pos_of_pos hσ⟩

private lemma tendsto_scale_nhdsGT_zero {n : ℝ} (hn : 1 / 2 < n) :
    Tendsto (fun σ : ℝ ↦ (2 * n - 1) * σ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,
    eventually_nhdsWithin_of_forall fun _ hσ ↦ mul_pos (by linarith) (sq_pos_of_pos hσ)⟩
  have hc : Continuous (fun σ : ℝ ↦ (2 * n - 1) * σ ^ 2) :=
    continuous_const.mul (continuous_pow 2)
  simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.continuousAt (x := (0 : ℝ)))

/-- Pointwise `σ → 0+` convergence of `harmonicStudentTKernel` to `harmonicProb`. -/
theorem tendsto_harmonicStudentTKernel_nhdsGT_zero {ι γ E : Type*} [Fintype γ]
    [NormedAddCommGroup E] {n : ℝ} (hn : 1 / 2 < n) (f : ι → E) (φ : γ → E)
    (i : ι) (hneq : ∀ k : γ, f i ≠ φ k) (j : γ) :
    Tendsto (fun σ ↦ harmonicStudentTKernel n σ f φ i j)
      (𝓝[>] (0 : ℝ)) (𝓝 (harmonicProb n f φ i j)) := by
  simp_rw [harmonicStudentTKernel_def]
  exact (tendsto_studentTKernel_nhdsGT_zero f φ n i hneq j).comp (tendsto_scale_nhdsGT_zero hn)

/-- **Theorem (`\label{thm:harmonic}`, `σ^2`-scaled table variant):** as `σ → 0+`, I-Con loss
with point-mass labels and `studentTKernel` at scale `σ ^ 2` converges to Harmonic Cross-Entropy
loss `∑ i, -Real.log (harmonicProb n f φ i (y i))`. -/
theorem tendsto_iconDiscreteLoss_studentTKernel_nhdsGT_zero {ι γ E : Type*} [Fintype ι]
    [Fintype γ] [DecidableEq γ] [NormedAddCommGroup E]
    (n : ℝ) (f : ι → E) (φ : γ → E) (y : ι → γ) (hneq : ∀ i k, f i ≠ φ k) :
    Tendsto (fun σ ↦ iconDiscreteLoss (pointMassKernel y)
        (studentTKernel (fun _ ↦ Finset.univ) f φ (σ ^ 2) n))
      (𝓝[>] (0 : ℝ)) (𝓝 (∑ i : ι, -Real.log (harmonicProb n f φ i (y i)))) := by
  simp_rw [iconDiscreteLoss_pointMassKernel]
  refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
  exact (Real.continuousAt_log (harmonicProb_pos n f φ i (hneq i) (y i)).ne').neg.tendsto.comp
    ((tendsto_studentTKernel_nhdsGT_zero f φ n i (hneq i) (y i)).comp tendsto_sq_nhdsGT_zero)

/-- **Theorem (`\label{thm:harmonic}`, `(2n - 1)σ^2`-scaled appendix variant):** when `1 / 2 < n`
and `∀ i k, f i ≠ φ k`, the discrete I-Con loss with `harmonicStudentTKernel` converges as
`σ → 0+` to `∑ i, -Real.log (harmonicProb n f φ i (y i))`. -/
theorem tendsto_iconDiscreteLoss_harmonicStudentTKernel_nhdsGT_zero {ι γ E : Type*}
    [Fintype ι] [Fintype γ] [DecidableEq γ] [NormedAddCommGroup E]
    {n : ℝ} (hn : 1 / 2 < n) (f : ι → E) (φ : γ → E) (y : ι → γ)
    (hneq : ∀ i k, f i ≠ φ k) :
    Tendsto (fun σ ↦ iconDiscreteLoss (pointMassKernel y) (harmonicStudentTKernel n σ f φ))
      (𝓝[>] (0 : ℝ)) (𝓝 (∑ i : ι, -Real.log (harmonicProb n f φ i (y i)))) := by
  simp_rw [iconDiscreteLoss_pointMassKernel]
  refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
  exact (Real.continuousAt_log (harmonicProb_pos n f φ i (hneq i) (y i)).ne').neg.tendsto.comp
    (tendsto_harmonicStudentTKernel_nhdsGT_zero hn f φ i (hneq i) (y i))

/-- On exact prototype matches (`f i = φ (y i)` and `∀ k ≠ y i, f i ≠ φ k`, `0 < n`), the
Student-$t$ probability at `y i` converges to `1` as scale `s → 0+`. -/
theorem tendsto_studentTKernel_match_nhdsGT_zero {ι γ E : Type*} [Fintype γ]
    [NormedAddCommGroup E] {n : ℝ} (hn : 0 < n) (f : ι → E) (φ : γ → E) (y : ι → γ)
    (i : ι) (heq : f i = φ (y i)) (hneq : ∀ k, k ≠ y i → f i ≠ φ k) :
    Tendsto (fun s ↦ studentTKernel (fun _ ↦ Finset.univ) f φ s n i (y i))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
  classical
  have hden : ∀ s : ℝ, ∑ k : γ, (1 + ‖f i - φ k‖ ^ 2 / s) ^ (-n) =
      1 + ∑ k ∈ Finset.univ.erase (y i), (1 + ‖f i - φ k‖ ^ 2 / s) ^ (-n) := fun s ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (y i)), heq, sub_self, norm_zero,
      sq, zero_mul, zero_div, add_zero, Real.one_rpow]
  have hrew : ∀ s : ℝ, studentTKernel (fun _ ↦ Finset.univ) f φ s n i (y i) =
      1 / (1 + ∑ k ∈ Finset.univ.erase (y i), (1 + ‖f i - φ k‖ ^ 2 / s) ^ (-n)) := fun s ↦ by
    rw [studentTKernel_of_mem (S := fun _ ↦ Finset.univ) f φ _ _ (Finset.mem_univ (y i)),
      hden s, heq, sub_self, norm_zero, sq, zero_mul, zero_div, add_zero, Real.one_rpow]
  simp_rw [hrew]
  have hoff : ∀ k ∈ Finset.univ.erase (y i),
      Tendsto (fun s : ℝ ↦ (1 + ‖f i - φ k‖ ^ 2 / s) ^ (-n)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    fun k hk ↦ by
      have hpos : 0 < ‖f i - φ k‖ ^ 2 := sq_pos_of_pos
        (norm_pos_iff.mpr (sub_ne_zero.mpr (hneq k (Finset.mem_erase.mp hk).1)))
      exact (tendsto_rpow_neg_atTop hn).comp
        (tendsto_const_nhds.add_atTop (Tendsto.const_mul_atTop hpos tendsto_inv_nhdsGT_zero))
  have hoff_sum : Tendsto
      (fun s : ℝ ↦ ∑ k ∈ Finset.univ.erase (y i), (1 + ‖f i - φ k‖ ^ 2 / s) ^ (-n))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by simpa using tendsto_finsetSum (Finset.univ.erase (y i)) hoff
  simpa [one_div] using ((tendsto_const_nhds (x := (1 : ℝ))).add hoff_sum).inv₀ (by norm_num)

/-- Under exact prototype matching, the `σ ^ 2`-scaled Student-$t$ probability at `y i` converges
to `1` as `σ → 0+`. -/
theorem tendsto_studentTKernel_sq_match_nhdsGT_zero {ι γ E : Type*} [Fintype γ]
    [NormedAddCommGroup E] {n : ℝ} (hn : 0 < n) (f : ι → E) (φ : γ → E) (y : ι → γ)
    (i : ι) (heq : f i = φ (y i)) (hneq : ∀ k, k ≠ y i → f i ≠ φ k) :
    Tendsto (fun σ ↦ studentTKernel (fun _ ↦ Finset.univ) f φ (σ ^ 2) n i (y i))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) :=
  (tendsto_studentTKernel_match_nhdsGT_zero hn f φ y i heq hneq).comp tendsto_sq_nhdsGT_zero

/-- Under exact prototype matching (`∀ i, f i = φ (y i)` and `∀ i k, k ≠ y i → f i ≠ φ k`), the
Student-$t$ I-Con loss at scale `σ ^ 2` vanishes as `σ → 0+`. -/
theorem tendsto_iconDiscreteLoss_studentTKernel_match_nhdsGT_zero {ι γ E : Type*} [Fintype ι]
    [Fintype γ] [DecidableEq γ] [NormedAddCommGroup E] {n : ℝ} (hn : 0 < n)
    (f : ι → E) (φ : γ → E) (y : ι → γ)
    (heq : ∀ i, f i = φ (y i)) (hneq : ∀ i k, k ≠ y i → f i ≠ φ k) :
    Tendsto (fun σ ↦ iconDiscreteLoss (pointMassKernel y)
        (studentTKernel (fun _ ↦ Finset.univ) f φ (σ ^ 2) n))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simp_rw [iconDiscreteLoss_pointMassKernel]
  have hsum : Tendsto
      (fun σ ↦ ∑ i : ι, -Real.log (studentTKernel (fun _ ↦ Finset.univ) f φ (σ ^ 2) n i (y i)))
      (𝓝[>] (0 : ℝ)) (𝓝 (∑ _i : ι, -Real.log (1 : ℝ))) :=
    tendsto_finsetSum Finset.univ fun i _ ↦ (Real.continuousAt_log one_ne_zero).neg.tendsto.comp
      (tendsto_studentTKernel_sq_match_nhdsGT_zero hn f φ y i (heq i) (hneq i))
  simpa using hsum

/-- Under exact prototype matching with `1 / 2 < n`, the I-Con loss with `harmonicStudentTKernel`
vanishes as `σ → 0+`. -/
theorem tendsto_iconDiscreteLoss_harmonicStudentTKernel_match_nhdsGT_zero {ι γ E : Type*}
    [Fintype ι] [Fintype γ] [DecidableEq γ] [NormedAddCommGroup E] {n : ℝ} (hn : 1 / 2 < n)
    (f : ι → E) (φ : γ → E) (y : ι → γ)
    (heq : ∀ i, f i = φ (y i)) (hneq : ∀ i k, k ≠ y i → f i ≠ φ k) :
    Tendsto (fun σ ↦ iconDiscreteLoss (pointMassKernel y) (harmonicStudentTKernel n σ f φ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simp_rw [iconDiscreteLoss_pointMassKernel, harmonicStudentTKernel_def]
  have hsum : Tendsto (fun σ ↦ ∑ i : ι, -Real.log
        (studentTKernel (fun _ ↦ Finset.univ) f φ ((2 * n - 1) * σ ^ 2) n i (y i)))
      (𝓝[>] (0 : ℝ)) (𝓝 (∑ _i : ι, -Real.log (1 : ℝ))) :=
    tendsto_finsetSum Finset.univ fun i _ ↦ (Real.continuousAt_log one_ne_zero).neg.tendsto.comp
      ((tendsto_studentTKernel_match_nhdsGT_zero (by linarith) f φ y i (heq i) (hneq i)).comp
        (tendsto_scale_nhdsGT_zero hn))
  simpa using hsum

/-- **Large-scale `s → ∞` uniform limit:** as `s → atTop`, `studentTKernel` converges pointwise
to the uniform distribution `(Fintype.card γ : ℝ)⁻¹`. -/
theorem tendsto_studentTKernel_atTop {ι γ E : Type*} [Fintype γ] [Nonempty γ]
    [NormedAddCommGroup E] (f : ι → E) (φ : γ → E) (n : ℝ) (i : ι) (j : γ) :
    Tendsto (fun s ↦ studentTKernel (fun _ ↦ Finset.univ) f φ s n i j)
      atTop (𝓝 ((Fintype.card γ : ℝ)⁻¹)) := by
  have hrew : ∀ s : ℝ, studentTKernel (fun _ ↦ Finset.univ) f φ s n i j =
      (1 + ‖f i - φ j‖ ^ 2 / s) ^ (-n) / ∑ k : γ, (1 + ‖f i - φ k‖ ^ 2 / s) ^ (-n) :=
    fun s ↦ studentTKernel_of_mem (S := fun _ ↦ Finset.univ) f φ s n (Finset.mem_univ j)
  simp_rw [hrew]
  have hterm : ∀ k : γ,
      Tendsto (fun s : ℝ ↦ (1 + ‖f i - φ k‖ ^ 2 / s) ^ (-n)) atTop (𝓝 (1 : ℝ)) := fun k ↦ by
    have hdiv : Tendsto (fun s : ℝ ↦ 1 + ‖f i - φ k‖ ^ 2 / s) atTop (𝓝 (1 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := ‖f i - φ k‖ ^ 2)).div_atTop tendsto_id)
    have hpow : Tendsto (fun s : ℝ ↦ (1 + ‖f i - φ k‖ ^ 2 / s) ^ (-n))
        atTop (𝓝 ((1 : ℝ) ^ (-n))) :=
      (Real.continuousAt_rpow_const (1 : ℝ) (-n) (Or.inl one_ne_zero)).tendsto.comp hdiv
    simpa using hpow
  have hsum : Tendsto (fun s : ℝ ↦ ∑ k : γ, (1 + ‖f i - φ k‖ ^ 2 / s) ^ (-n))
      atTop (𝓝 (Fintype.card γ : ℝ)) := by
    simpa using tendsto_finsetSum Finset.univ fun k _ ↦ hterm k
  have hq : Tendsto (fun s : ℝ ↦ (1 + ‖f i - φ j‖ ^ 2 / s) ^ (-n) /
        ∑ k : γ, (1 + ‖f i - φ k‖ ^ 2 / s) ^ (-n))
      atTop (𝓝 ((1 : ℝ) / (Fintype.card γ : ℝ))) :=
    (hterm j).div hsum (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  simpa [one_div] using hq

/-- As `σ → ∞`, `harmonicStudentTKernel` converges pointwise to `(Fintype.card γ : ℝ)⁻¹`. -/
theorem tendsto_harmonicStudentTKernel_atTop {ι γ E : Type*} [Fintype γ] [Nonempty γ]
    [NormedAddCommGroup E] {n : ℝ} (hn : 1 / 2 < n) (f : ι → E) (φ : γ → E) (i : ι) (j : γ) :
    Tendsto (fun σ ↦ harmonicStudentTKernel n σ f φ i j)
      atTop (𝓝 ((Fintype.card γ : ℝ)⁻¹)) := by
  simp_rw [harmonicStudentTKernel_def]
  exact (tendsto_studentTKernel_atTop f φ n i j).comp
    (Tendsto.const_mul_atTop (by linarith) (tendsto_pow_atTop (by norm_num)))

/-- As `σ → ∞`, the discrete I-Con loss with `harmonicStudentTKernel` converges to
`(Fintype.card ι : ℝ) * Real.log (Fintype.card γ : ℝ)`. -/
theorem tendsto_iconDiscreteLoss_harmonicStudentTKernel_atTop {ι γ E : Type*} [Fintype ι]
    [Fintype γ] [Nonempty γ] [DecidableEq γ] [NormedAddCommGroup E]
    {n : ℝ} (hn : 1 / 2 < n) (f : ι → E) (φ : γ → E) (y : ι → γ) :
    Tendsto (fun σ ↦ iconDiscreteLoss (pointMassKernel y) (harmonicStudentTKernel n σ f φ))
      atTop (𝓝 ((Fintype.card ι : ℝ) * Real.log (Fintype.card γ : ℝ))) := by
  simp_rw [iconDiscreteLoss_pointMassKernel]
  have hlim : (Fintype.card ι : ℝ) * Real.log (Fintype.card γ : ℝ) =
      ∑ _i : ι, -Real.log ((Fintype.card γ : ℝ)⁻¹) := by simp [Real.log_inv]
  rw [hlim]
  have hcard : (Fintype.card γ : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  exact tendsto_finsetSum Finset.univ fun i _ ↦ (Real.continuousAt_log hcard).neg.tendsto.comp
    (tendsto_harmonicStudentTKernel_atTop hn f φ i (y i))

/-- **Source erratum counterexample (`\label{thm:harmonic}` proof):** with `ι = Fin 1`,
`γ = Fin 2`, `f 0 = (0 : ℝ)`, `φ = ![1, 2]`, `y 0 = 0`, and `n = 1`, the `σ → ∞` probability
limit is `1 / 2` and the `σ → ∞` loss limit is `Real.log 2`, whereas the true `σ → 0+` limit
gives `harmonicProb 1 f φ 0 0 = 4 / 5` and Harmonic Cross-Entropy loss `Real.log (5 / 4)`,
refuting both the `\sigma → \infty` claim and the un-logged loss expression. -/
theorem harmonicLoss_erratum_counterexample :
    let f : Fin 1 → ℝ := fun _ ↦ 0
    let φ : Fin 2 → ℝ := ![1, 2]
    let y : Fin 1 → Fin 2 := fun _ ↦ 0
    (∀ i k, f i ≠ φ k) ∧
    Tendsto (fun σ ↦ harmonicStudentTKernel 1 σ f φ 0 0) atTop (𝓝 (1 / 2 : ℝ)) ∧
    Tendsto (fun σ ↦ harmonicStudentTKernel 1 σ f φ 0 0) (𝓝[>] 0) (𝓝 (4 / 5 : ℝ)) ∧
    harmonicProb 1 f φ 0 0 = (4 / 5 : ℝ) ∧
    (4 / 5 : ℝ) ≠ (1 / 2 : ℝ) ∧
    harmonicLoss 1 f φ y = Real.log (5 / 4) ∧
    Tendsto (fun σ ↦ iconDiscreteLoss (pointMassKernel y) (harmonicStudentTKernel 1 σ f φ))
      (𝓝[>] 0) (𝓝 (Real.log (5 / 4))) ∧
    Tendsto (fun σ ↦ iconDiscreteLoss (pointMassKernel y) (harmonicStudentTKernel 1 σ f φ))
      atTop (𝓝 (Real.log 2)) ∧
    Real.log (5 / 4) ≠ (1 / 2 : ℝ) ∧
    Real.log (5 / 4) ≠ (4 / 5 : ℝ) ∧
    Real.log (5 / 4) ≠ Real.log 2 := by
  intro f φ y
  have hneq : ∀ i k, f i ≠ φ k := fun _ k ↦ by fin_cases k <;> simp [f, φ]
  have hprob_val : harmonicProb 1 f φ 0 0 = (4 / 5 : ℝ) := by
    rw [harmonicProb_apply, Fin.sum_univ_two]
    simp only [f, φ, Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub, norm_neg,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1),
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [Real.rpow_neg_one]
  have hloss_val : harmonicLoss 1 f φ y = Real.log (5 / 4) := by
    rw [harmonicLoss_def, Fin.sum_univ_one]
    change -Real.log (harmonicProb 1 f φ 0 0) = Real.log (5 / 4)
    rw [hprob_val, ← Real.log_inv]; norm_num
  have hlog_le : Real.log (5 / 4 : ℝ) ≤ 1 / 4 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
  refine ⟨hneq, ?_, ?_, hprob_val, by norm_num, hloss_val, ?_, ?_, by linarith, by linarith, ?_⟩
  · simpa using tendsto_harmonicStudentTKernel_atTop (by norm_num : (1 / 2 : ℝ) < 1) f φ 0 0
  · have hlim := tendsto_harmonicStudentTKernel_nhdsGT_zero
      (by norm_num : (1 / 2 : ℝ) < 1) f φ 0 (hneq 0) 0
    rwa [hprob_val] at hlim
  · have hlim := tendsto_iconDiscreteLoss_harmonicStudentTKernel_nhdsGT_zero
      (by norm_num : (1 / 2 : ℝ) < 1) f φ y hneq
    have heq_sum : (∑ i : Fin 1, -Real.log (harmonicProb 1 f φ i (y i))) = Real.log (5 / 4) := by
      rw [← harmonicLoss_def, hloss_val]
    rwa [heq_sum] at hlim
  · simpa using
      tendsto_iconDiscreteLoss_harmonicStudentTKernel_atTop (by norm_num : (1 / 2 : ℝ) < 1) f φ y
  · exact (Real.log_lt_log (by norm_num) (by norm_num : (5 / 4 : ℝ) < 2)).ne

end HarmonicLoss

section MaskedLanguageModeling

/-- Empirical corpus co-occurrence conditional kernel `cnt i j / ∑ k, cnt i k` for context `i`
and token `j` (`\label{thm:mlm}` in `supplment/feature-learning.tex`). -/
noncomputable def empiricalCorpusKernel {ι γ : Type*} [Fintype γ] (cnt : ι → γ → ℝ)
    (i : ι) (j : γ) : ℝ :=
  cnt i j / ∑ k : γ, cnt i k

lemma empiricalCorpusKernel_def {ι γ : Type*} [Fintype γ] (cnt : ι → γ → ℝ) :
    empiricalCorpusKernel cnt = fun i j ↦ cnt i j / ∑ k : γ, cnt i k := by rfl

@[simp, grind =]
lemma empiricalCorpusKernel_apply {ι γ : Type*} [Fintype γ] (cnt : ι → γ → ℝ) (i : ι) (j : γ) :
    empiricalCorpusKernel cnt i j = cnt i j / ∑ k : γ, cnt i k := by rfl

lemma empiricalCorpusKernel_nonneg {ι γ : Type*} [Fintype γ] {cnt : ι → γ → ℝ}
    (hcnt : ∀ i j, 0 ≤ cnt i j) (i : ι) (j : γ) :
    0 ≤ empiricalCorpusKernel cnt i j := by
  rw [empiricalCorpusKernel_apply]
  exact div_nonneg (hcnt i j) (Finset.sum_nonneg fun k _ ↦ hcnt i k)

/-- Row-stochasticity of `empiricalCorpusKernel` for nonnegative counts with positive row sums. -/
theorem isRowStochasticCond_empiricalCorpusKernel {ι γ : Type*} [Fintype γ]
    {cnt : ι → γ → ℝ} (hcnt_nn : ∀ i j, 0 ≤ cnt i j) (hcnt_pos : ∀ i, 0 < ∑ j : γ, cnt i j) :
    IsRowStochasticCond (empiricalCorpusKernel cnt) := by
  rw [isRowStochasticCond_iff]
  refine ⟨empiricalCorpusKernel_nonneg hcnt_nn, fun i ↦ ?_⟩
  simp only [empiricalCorpusKernel_apply, ← Finset.sum_div]
  exact div_self (hcnt_pos i).ne'

/-- **Theorem (`\label{thm:mlm}`, corpus-level MLM):** for empirical corpus distribution
`p = empiricalCorpusKernel cnt` and vocabulary softmax
`q = cosineGaussianKernel (fun _ ↦ Finset.univ) f φ 1`, the I-Con loss equals corpus
cross-entropy minus corpus entropy (both summed and averaged). -/
theorem mlm_corpus_crossEntropy_eq {ι γ E : Type*} [Fintype ι] [Fintype γ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (cnt : ι → γ → ℝ) (f : ι → E) (φ : γ → E) :
    let p := empiricalCorpusKernel cnt
    let q := cosineGaussianKernel (fun _ ↦ Finset.univ) f φ 1
    iconDiscreteLoss p q = iconCrossEntropy p q - iconEntropy p ∧
      iconAvgLoss p q = iconAvgCrossEntropy p q - iconAvgEntropy p := by
  intro p q
  have hsupp : ∀ i j, q i j = 0 → p i j = 0 := fun i j hq0 ↦
    absurd hq0 (cosineGaussianKernel_pos_of_mem f φ 1 (Finset.mem_univ j)).ne'
  exact ⟨iconDiscreteLoss_eq_crossEntropy_sub_entropy hsupp,
    iconAvgLoss_eq_avgCrossEntropy_sub_avgEntropy hsupp⟩

/-- Nonnegativity of corpus MLM I-Con loss (`iconEntropy p ≤ iconCrossEntropy p q`). -/
theorem mlm_corpus_entropy_le_crossEntropy {ι γ E : Type*} [Fintype ι] [Fintype γ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {cnt : ι → γ → ℝ} (hcnt_nn : ∀ i j, 0 ≤ cnt i j) (hcnt_pos : ∀ i, 0 < ∑ j : γ, cnt i j)
    (f : ι → E) (φ : γ → E) :
    let p := empiricalCorpusKernel cnt
    let q := cosineGaussianKernel (fun _ ↦ Finset.univ) f φ 1
    iconEntropy p ≤ iconCrossEntropy p q := by
  intro p q
  by_cases hγ : Nonempty γ
  · have hsupp : ∀ i j, q i j = 0 → p i j = 0 := fun i j hq0 ↦
      absurd hq0 (cosineGaussianKernel_pos_of_mem f φ 1 (Finset.mem_univ j)).ne'
    have hloss : 0 ≤ iconDiscreteLoss p q :=
      iconDiscreteLoss_nonneg (isRowStochasticCond_empiricalCorpusKernel hcnt_nn hcnt_pos)
        (isRowStochasticCond_cosineGaussianKernel (fun _ ↦ Finset.univ_nonempty) f φ 1) hsupp
    rw [iconDiscreteLoss_eq_crossEntropy_sub_entropy hsupp] at hloss
    linarith
  · have : IsEmpty ι := ⟨fun i ↦ by
      have hpos := hcnt_pos i
      have hempty : Finset.univ = (∅ : Finset γ) :=
        Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hγ)
      simp [hempty] at hpos⟩
    simp [iconEntropy_def, iconCrossEntropy_def]

/-- Explicit double-sum cross-entropy formula for corpus-level Masked Language Modeling. -/
theorem mlm_corpus_crossEntropy_eq_sum {ι γ E : Type*} [Fintype ι] [Fintype γ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (cnt : ι → γ → ℝ) (f : ι → E) (φ : γ → E) :
    iconCrossEntropy (empiricalCorpusKernel cnt)
        (cosineGaussianKernel (fun _ ↦ Finset.univ) f φ 1) =
      -∑ i : ι, ∑ j : γ, (cnt i j / ∑ k : γ, cnt i k) *
        Real.log (cosineGaussianKernel (fun _ ↦ Finset.univ) f φ 1 i j) := by
  rw [iconCrossEntropy_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [empiricalCorpusKernel_apply]; ring

/-- When each context `i` precedes only `target i` with positive count `c i > 0`,
`empiricalCorpusKernel` collapses to `pointMassKernel target`. -/
theorem empiricalCorpusKernel_single_token {ι γ : Type*} [Fintype γ] [DecidableEq γ]
    (target : ι → γ) {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    empiricalCorpusKernel (fun i j ↦ if j = target i then c i else 0) =
      pointMassKernel target := by
  ext i j
  rw [empiricalCorpusKernel_apply, pointMassKernel_apply]
  have hsum : (∑ k : γ, if k = target i then c i else 0) = c i := by simp
  rw [hsum]
  split_ifs with hj
  · exact div_self (hc i).ne'
  · exact zero_div (c i)

/-- **Single masked-token collapse:** with point-mass masked targets
`p = pointMassKernel target` and `q = cosineGaussianKernel (fun _ ↦ Finset.univ) f φ 1`, the
MLM I-Con loss reduces to `∑ i, -Real.log (q i (target i))`. -/
theorem mlm_single_token_eq_iconDiscreteLoss {ι γ E : Type*} [Fintype ι] [Fintype γ]
    [DecidableEq γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ι → E) (φ : γ → E) (target : ι → γ) :
    let p := pointMassKernel target
    let q := cosineGaussianKernel (fun _ ↦ Finset.univ) f φ 1
    iconDiscreteLoss p q = iconCrossEntropy p q ∧
      iconDiscreteLoss p q = ∑ i : ι, -Real.log (q i (target i)) ∧
      iconAvgLoss p q = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, -Real.log (q i (target i)) := by
  intro p q
  exact ⟨iconDiscreteLoss_pointMassKernel_eq_crossEntropy target q,
    iconDiscreteLoss_pointMassKernel target q,
    by rw [iconAvgLoss_def, iconDiscreteLoss_pointMassKernel]⟩

end MaskedLanguageModeling

end Papers.arxiv_2504_16929
