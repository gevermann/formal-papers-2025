module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Terhag, Philipp Knechtges, Achim
   Basermann, Anja Bach, Darius Gerlach, Jens Tank, Raúl Tempone, "Sparse Bayesian Learning for
   Label Efficiency in Cardiac Real-Time MRI", arXiv:2503.21443 (v1),
   https://arxiv.org/abs/2503.21443. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21443.BayesianEM
public import Papers.arxiv_2503_21443.GreedySubmodularity

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # SBL Frequency Pruning, Non-Submodularity Witness, and Source Discrepancies Verification

Formalization of frequency pruning invariance (Section 3), an intended-domain non-submodularity
witness and weak-submodularity constant lower bound (Section 4), and Lean counterexamples and
repaired theorems for all compiled-source discrepancies in Terhag, Knechtges, Basermann, Bach,
Gerlach,
Tank, and Tempone, "Sparse Bayesian Learning for Label Efficiency in Cardiac Real-Time MRI"
(`arXiv:2503.21443v1`), under standard Lean axioms.

## Main declarations

* `pruningThreshold`, `activeFreqSet`, `prunedAlpha`, `prunedAlpha_eq_zero_of_notMem`,
  `postMean_rows_eq_zero_of_alpha_eq_zero`, `dataCov_prunedAlpha_eq_sum_active`: relative pruning
  threshold, zeroing of inactive posterior mean rows, and active-frequency `dataCov` sum.
* `nonSubmodTime`, `nonSubmodFreq`, `nonSubmodA`, `nonSubmodSigma`, `nonSubmodAlpha`,
  `nonSubmodA_eq`, `marginalReturn_nonSubmod_singleton`, `marginalReturn_nonSubmod_pair`,
  `not_isSubmodular_nonSubmodObjective`, `one_lt_weakSubmodularityConstant_nonSubmod`: `N = 4`,
  `M = 1` Fourier transfer witness proving non-submodularity and `689 / 665 ≤ c_f` (`1 < c_f`).
* `printedMarginalLikelihood`, `erratum_marginalLikelihood_counterexample`,
  `repaired_marginalLikelihood_eq`, `printedCostDeriv`, `printedMackayAlphaUpdate`,
  `erratum_costDeriv_counterexample`, `erratum_mackayAlphaUpdate_neg_counterexample`,
  `erratum_mackayAlphaUpdate_fixedPoint_counterexample`, `repaired_costDeriv_eq`,
  `printedSigmaSqUpdate`, `erratum_sigmaSqUpdate_counterexample`,
  `repaired_sigmaSqUpdate_eq_frobenius`, `erratum_wscHist_axis_ratio_counterexample`: disproofs
  and repaired identities for Section 2.2, `\eqref{eq:cost_derivative}`,
  `\eqref{eq:alpha_update}`, `\eqref{eq:update_sigma}`, and Figure 6 (`\label{fig:wsc_hist}`).
-/

@[expose] public section

open scoped Matrix
open Real

namespace Papers.arxiv_2503_21443

section FrequencyPruning

/-- Relative frequency-pruning threshold `0.01 * max_{m > 0} α_m` for `M ≥ 1` frequencies. -/
noncomputable def pruningThreshold {M : ℕ} [NeZero M] (α : Fin (M + 1) → ℝ) : ℝ :=
  (1 / 100 : ℝ) * Finset.univ.sup' Finset.univ_nonempty (fun m : Fin M ↦ α m.succ)

/-- Defining formula for `pruningThreshold`. -/
theorem pruningThreshold_def {M : ℕ} [NeZero M] (α : Fin (M + 1) → ℝ) :
    pruningThreshold α =
      (1 / 100 : ℝ) * Finset.univ.sup' Finset.univ_nonempty (fun m : Fin M ↦ α m.succ) := rfl

/-- Active harmonic frequency index set `{m : Fin M | thresh ≤ α m.succ}` surviving pruning. -/
noncomputable def activeFreqSet {M : ℕ} (α : Fin (M + 1) → ℝ) (thresh : ℝ) : Finset (Fin M) :=
  Finset.univ.filter (fun m ↦ thresh ≤ α m.succ)

/-- Defining formula for `activeFreqSet`. -/
theorem activeFreqSet_def {M : ℕ} (α : Fin (M + 1) → ℝ) (thresh : ℝ) :
    activeFreqSet α thresh = Finset.univ.filter (fun m ↦ thresh ≤ α m.succ) := rfl

/-- Pruned hyperparameter vector keeping `α 0` and zeroing every harmonic `α m.succ < thresh`. -/
noncomputable def prunedAlpha {M : ℕ} (α : Fin (M + 1) → ℝ) (thresh : ℝ) : Fin (M + 1) → ℝ :=
  Fin.cases (α 0) (fun m ↦ if thresh ≤ α m.succ then α m.succ else 0)

/-- Defining formula for `prunedAlpha`. -/
theorem prunedAlpha_def {M : ℕ} (α : Fin (M + 1) → ℝ) (thresh : ℝ) :
    prunedAlpha α thresh =
      Fin.cases (α 0) (fun m ↦ if thresh ≤ α m.succ then α m.succ else 0) := rfl

@[simp]
theorem prunedAlpha_zero {M : ℕ} (α : Fin (M + 1) → ℝ) (thresh : ℝ) :
    prunedAlpha α thresh 0 = α 0 := by simp [prunedAlpha_def]

@[simp]
theorem prunedAlpha_succ {M : ℕ} (α : Fin (M + 1) → ℝ) (thresh : ℝ) (m : Fin M) :
    prunedAlpha α thresh m.succ = if thresh ≤ α m.succ then α m.succ else 0 := by
  simp [prunedAlpha_def]

/-- Every harmonic frequency outside `activeFreqSet α thresh` is assigned variance `0`. -/
theorem prunedAlpha_eq_zero_of_notMem {M : ℕ} (α : Fin (M + 1) → ℝ) (thresh : ℝ)
    {m : Fin M} (hm : m ∉ activeFreqSet α thresh) : prunedAlpha α thresh m.succ = 0 := by
  classical
  simp only [activeFreqSet_def, Finset.mem_filter, Finset.mem_univ, true_and] at hm
  rw [prunedAlpha_succ]; split_ifs; rfl

/-- Setting `α m.succ = 0` makes both the cosine and sine rows of `postMean A σ α Y` at `m`
identically zero. -/
theorem postMean_rows_eq_zero_of_alpha_eq_zero {N M L : ℕ}
    (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (σ : ℝ) (α : Fin (M + 1) → ℝ)
    (Y : Matrix (Fin N) (Fin L) ℝ) (m : Fin M) (hm : α m.succ = 0) :
    ∀ l : Fin L,
      postMean A σ α Y (cosColIdx M m) l = 0 ∧ postMean A σ α Y (sinColIdx M m) l = 0 := by
  intro l
  rw [postMean_def, priorCov_def, Matrix.mul_assoc, Matrix.mul_assoc]
  simp only [Matrix.diagonal_mul]
  exact ⟨by rw [priorVec_cosColIdx, hm, zero_mul], by rw [priorVec_sinColIdx, hm, zero_mul]⟩

private lemma dataCov_eq_sum {N M : ℕ} (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (σ : ℝ)
    (β : Fin (M + 1) → ℝ) :
    dataCov A σ β =
      (σ ^ 2) • 1 + β 0 • Matrix.vecMulVec (fun k ↦ A k 0) (fun k ↦ A k 0) +
        ∑ m : Fin M, β m.succ •
          (Matrix.vecMulVec (fun k ↦ A k (cosColIdx M m)) (fun k ↦ A k (cosColIdx M m)) +
           Matrix.vecMulVec (fun k ↦ A k (sinColIdx M m)) (fun k ↦ A k (sinColIdx M m))) := by
  rw [dataCov_def, add_assoc]; congr 1; ext k₁ k₂
  simp only [priorCov_def, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  rw [sum_fin_two_mul_add_one]
  simp only [priorVec_zero, priorVec_cosColIdx, priorVec_sinColIdx, Finset.sum_add_distrib,
    mul_add]
  simp_rw [mul_comm _ (β _), mul_assoc]; ring

/-- Pruning frequencies below `thresh` leaves `Σ_y` equal to the noise-plus-DC covariance plus the
sum over active frequencies `m ∈ activeFreqSet α thresh`. -/
theorem dataCov_prunedAlpha_eq_sum_active {N M : ℕ}
    (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (σ : ℝ) (α : Fin (M + 1) → ℝ) (thresh : ℝ) :
    dataCov A σ (prunedAlpha α thresh) =
      (σ ^ 2) • 1 + α 0 • Matrix.vecMulVec (fun k ↦ A k 0) (fun k ↦ A k 0) +
        ∑ m ∈ activeFreqSet α thresh, α m.succ •
          (Matrix.vecMulVec (fun k ↦ A k (cosColIdx M m)) (fun k ↦ A k (cosColIdx M m)) +
           Matrix.vecMulVec (fun k ↦ A k (sinColIdx M m)) (fun k ↦ A k (sinColIdx M m))) := by
  classical
  rw [dataCov_eq_sum, prunedAlpha_zero]; congr 1
  rw [activeFreqSet_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [prunedAlpha_succ]; split_ifs <;> simp

end FrequencyPruning

section NonSubmodularityWitness

/-- Equidistant 4-frame time grid `t_k = k / 4` (`k = 0, 1, 2, 3`) for the witness. -/
noncomputable def nonSubmodTime : Fin 4 → ℝ := timeGrid 4 0 (1 / 4)

/-- Single unit harmonic frequency `f_0 = 1` for the witness. -/
def nonSubmodFreq : Fin 1 → ℝ := freqGrid 1 1

/-- Real Fourier transfer matrix `A` of size `4 × 3` on `nonSubmodTime` and `nonSubmodFreq`. -/
noncomputable def nonSubmodA : Matrix (Fin 4) (Fin 3) ℝ :=
  transferMatrix nonSubmodTime nonSubmodFreq

/-- Unit observation noise scale `σ = 1` for the witness. -/
def nonSubmodSigma : ℝ := 1

/-- Prior hyperparameter variances `α = [1 / 2, 4]` for the witness. -/
noncomputable def nonSubmodAlpha : Fin 2 → ℝ := ![1 / 2, 4]

/-- Explicit matrix entries of `nonSubmodA` at `0, π / 2, π, 3π / 2`. -/
theorem nonSubmodA_eq :
    nonSubmodA = Matrix.of ![![1, 1, 0], ![1, 0, -1], ![1, -1, 0], ![1, 0, 1]] := by
  have hang : ∀ k : Fin 4, 2 * π * nonSubmodFreq 0 * nonSubmodTime k = (k : ℝ) * (π / 2) := by
    intro k; simp [nonSubmodFreq, nonSubmodTime]; ring
  ext k j; fin_cases j
  · fin_cases k <;> simp [nonSubmodA]
  · change nonSubmodA k (cosColIdx 1 0) = _
    rw [nonSubmodA, transferMatrix_apply_cosColIdx, hang]; fin_cases k
    · simp
    · simp [Real.cos_pi_div_two]
    · simp [show (2 : ℝ) * (π / 2) = π by ring]
    · simp [show (3 : ℝ) * (π / 2) = π / 2 + π by ring, Real.cos_add_pi, Real.cos_pi_div_two]
  · change nonSubmodA k (sinColIdx 1 0) = _
    rw [nonSubmodA, transferMatrix_apply_sinColIdx, hang]; fin_cases k
    · simp
    · simp [Real.sin_pi_div_two]
    · simp [show (2 : ℝ) * (π / 2) = π by ring]
    · simp [show (3 : ℝ) * (π / 2) = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]

private lemma inv_priorCov_nonSubmod :
    (priorCov nonSubmodAlpha)⁻¹ = Matrix.diagonal ![2, 1 / 4, 1 / 4] := by
  have hα : ∀ m : Fin 2, 0 < nonSubmodAlpha m := fun m ↦ by
    fin_cases m <;> norm_num [nonSubmodAlpha]
  have hc : cosColIdx 1 0 = 1 := rfl
  have hs : sinColIdx 1 0 = 2 := rfl
  rw [inv_priorCov_eq hα]; congr 1; ext j; fin_cases j
  · change (priorVec nonSubmodAlpha 0)⁻¹ = ![2, 1 / 4, 1 / 4] 0; simp [nonSubmodAlpha]
  · change (priorVec nonSubmodAlpha (cosColIdx 1 0))⁻¹ = ![2, 1 / 4, 1 / 4] (cosColIdx 1 0)
    rw [priorVec_cosColIdx, hc]; norm_num [nonSubmodAlpha]
  · change (priorVec nonSubmodAlpha (sinColIdx 1 0))⁻¹ = ![2, 1 / 4, 1 / 4] (sinColIdx 1 0)
    rw [priorVec_sinColIdx, hs]; norm_num [nonSubmodAlpha]

private lemma nonSubmodA_transpose_mul_self :
    nonSubmodAᵀ * nonSubmodA = Matrix.diagonal ![4, 2, 2] := by
  rw [nonSubmodA_eq]; ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.diagonal_apply,
      Fin.sum_univ_four] <;> norm_num

private lemma subsetPostPrecision_nonSubmod_apply (J : Finset (Fin 4)) (r c : Fin 3) :
    subsetPostPrecision nonSubmodA nonSubmodSigma nonSubmodAlpha J r c =
      (∑ k : Fin 4, if k ∈ J then nonSubmodA k r * nonSubmodA k c else 0) +
        (if r = c then (![2, 1 / 4, 1 / 4] : Fin 3 → ℝ) r else 0) := by
  have hdef : subsetPostPrecision nonSubmodA nonSubmodSigma nonSubmodAlpha J =
      (1 / nonSubmodSigma ^ 2) • (nonSubmodAᵀ * projMatrix J * nonSubmodA) +
        (priorCov nonSubmodAlpha)⁻¹ := rfl
  rw [hdef]
  simp only [nonSubmodSigma, one_div, inv_one, one_pow, one_smul, inv_priorCov_nonSubmod,
    Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, projMatrix_apply,
    Matrix.diagonal_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma traceSpread_nonSubmod_eq (J : Finset (Fin 4)) (Dinv : Matrix (Fin 3) (Fin 3) ℝ)
    (val : ℝ)
    (hinv : ∀ r c : Fin 3,
      (subsetPostPrecision nonSubmodA nonSubmodSigma nonSubmodAlpha J * Dinv) r c =
        (1 : Matrix (Fin 3) (Fin 3) ℝ) r c)
    (hval : 4 + (4 * Dinv 0 0 + 2 * Dinv 1 1 + 2 * Dinv 2 2) = val) :
    traceSpread (predPostCov nonSubmodA nonSubmodSigma nonSubmodAlpha J) = val := by
  have hcov : subsetPostCov nonSubmodA nonSubmodSigma nonSubmodAlpha J = Dinv := by
    change (subsetPostPrecision nonSubmodA nonSubmodSigma nonSubmodAlpha J)⁻¹ = Dinv
    exact Matrix.inv_eq_right_inv (Matrix.ext hinv)
  have h1 : ((nonSubmodSigma ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ)).trace = 4 := by
    simp [nonSubmodSigma]
  have h2 : (nonSubmodA * Dinv * nonSubmodAᵀ).trace =
      4 * Dinv 0 0 + 2 * Dinv 1 1 + 2 * Dinv 2 2 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, nonSubmodA_transpose_mul_self]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Fin.sum_univ_three]; norm_num
  change ((nonSubmodSigma ^ 2) • 1 +
    nonSubmodA * subsetPostCov nonSubmodA nonSubmodSigma nonSubmodAlpha J * nonSubmodAᵀ).trace = val
  rw [hcov, Matrix.trace_add, h1, h2, hval]

/-- Marginal gain of adding frame `2` to `{0}` under `sblObjective` on the `N = 4, M = 1`
Fourier witness equals `19 / 9`. -/
theorem marginalReturn_nonSubmod_singleton :
    marginalReturn (sblObjective nonSubmodA nonSubmodSigma nonSubmodAlpha) 2 {0} = 19 / 9 := by
  have ht0 : traceSpread (predPostCov nonSubmodA nonSubmodSigma nonSubmodAlpha {0}) = 16 := by
    refine traceSpread_nonSubmod_eq {0}
      (Matrix.of ![![5 / 11, -4 / 11, 0], ![-4 / 11, 12 / 11, 0], ![0, 0, 4]]) 16
      (fun r c ↦ ?_) (by norm_num)
    rw [Matrix.mul_apply, Fin.sum_univ_three]; simp_rw [subsetPostPrecision_nonSubmod_apply,
      Fin.sum_univ_four]; rw [nonSubmodA_eq]; fin_cases r <;> fin_cases c <;> simp <;> norm_num
  have ht02 :
      traceSpread (predPostCov nonSubmodA nonSubmodSigma nonSubmodAlpha {0, 2}) = 125 / 9 := by
    refine traceSpread_nonSubmod_eq {0, 2}
      (Matrix.of ![![1 / 4, 0, 0], ![0, 4 / 9, 0], ![0, 0, 4]]) (125 / 9)
      (fun r c ↦ ?_) (by norm_num)
    rw [Matrix.mul_apply, Fin.sum_univ_three]; simp_rw [subsetPostPrecision_nonSubmod_apply,
      Fin.sum_univ_four]; rw [nonSubmodA_eq]; fin_cases r <;> fin_cases c <;> simp <;> norm_num
  have hsub : predPostCov nonSubmodA nonSubmodSigma nonSubmodAlpha (insert 2 {0}) =
      predPostCov nonSubmodA nonSubmodSigma nonSubmodAlpha {0, 2} := by congr 1; decide
  rw [marginalReturn_sblObjective_eq, hsub, ht0, ht02]; norm_num

/-- Marginal gain of adding frame `2` to `{0, 1}` under `sblObjective` on the `N = 4, M = 1`
Fourier witness equals `689 / 315`. -/
theorem marginalReturn_nonSubmod_pair :
    marginalReturn (sblObjective nonSubmodA nonSubmodSigma nonSubmodAlpha) 2 {0, 1} =
      689 / 315 := by
  have ht01 :
      traceSpread (predPostCov nonSubmodA nonSubmodSigma nonSubmodAlpha {0, 1}) = 149 / 15 := by
    refine traceSpread_nonSubmod_eq {0, 1}
      (Matrix.of ![![5 / 12, -1 / 3, 1 / 3], ![-1 / 3, 16 / 15, -4 / 15],
        ![1 / 3, -4 / 15, 16 / 15]]) (149 / 15) (fun r c ↦ ?_) (by norm_num)
    rw [Matrix.mul_apply, Fin.sum_univ_three]; simp_rw [subsetPostPrecision_nonSubmod_apply,
      Fin.sum_univ_four]; rw [nonSubmodA_eq]; fin_cases r <;> fin_cases c <;> simp <;> norm_num
  have ht012 :
      traceSpread
        (predPostCov nonSubmodA nonSubmodSigma nonSubmodAlpha {0, 1, 2}) = 488 / 63 := by
    refine traceSpread_nonSubmod_eq {0, 1, 2}
      (Matrix.of ![![5 / 21, 0, 4 / 21], ![0, 4 / 9, 0], ![4 / 21, 0, 20 / 21]]) (488 / 63)
      (fun r c ↦ ?_) (by norm_num)
    rw [Matrix.mul_apply, Fin.sum_univ_three]; simp_rw [subsetPostPrecision_nonSubmod_apply,
      Fin.sum_univ_four]; rw [nonSubmodA_eq]; fin_cases r <;> fin_cases c <;> simp <;> norm_num
  have hsub : predPostCov nonSubmodA nonSubmodSigma nonSubmodAlpha (insert 2 {0, 1}) =
      predPostCov nonSubmodA nonSubmodSigma nonSubmodAlpha {0, 1, 2} := by congr 1; decide
  rw [marginalReturn_sblObjective_eq, hsub, ht01, ht012]; norm_num

/-- Intended-domain disproof of submodularity: on `(nonSubmodA, nonSubmodSigma, nonSubmodAlpha)`,
`marginalReturn f 2 {0} = 19 / 9 < 689 / 315 = marginalReturn f 2 {0, 1}`. -/
theorem not_isSubmodular_nonSubmodObjective :
    ¬ TauCeti.IsSubmodular (sblObjective nonSubmodA nonSubmodSigma nonSubmodAlpha) := by
  intro hsub
  have hle := hsub.marginalReturn_le_of_subset
    (Finset.singleton_subset_iff.mpr (by decide : (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4))))
    (by decide : (2 : Fin 4) ∉ ({0, 1} : Finset (Fin 4)))
  rw [marginalReturn_nonSubmod_singleton, marginalReturn_nonSubmod_pair] at hle; norm_num at hle

/-- Lower bound on the weak-submodularity constant of `sblObjective` on the `N = 4, M = 1`
witness: `689 / 665 ≤ c_f` and `1 < c_f`. -/
theorem one_lt_weakSubmodularityConstant_nonSubmod :
    (689 / 665 : ℝ) ≤
        Optimization.weakSubmodularityConstant
          (sblObjective nonSubmodA nonSubmodSigma nonSubmodAlpha) Finset.univ ∧
      1 < Optimization.weakSubmodularityConstant
          (sblObjective nonSubmodA nonSubmodSigma nonSubmodAlpha) Finset.univ := by
  have hle := Optimization.div_marginalReturn_le_weakSubmodularityConstant
    (sblObjective nonSubmodA nonSubmodSigma nonSubmodAlpha)
    (Finset.singleton_subset_iff.mpr (by decide : (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4))))
    (by decide : ({0, 1} : Finset (Fin 4)) ⊂ Finset.univ)
    (by decide : (2 : Fin 4) ∈ (Finset.univ : Finset (Fin 4)) \ ({0, 1} : Finset (Fin 4)))
  rw [marginalReturn_nonSubmod_singleton, marginalReturn_nonSubmod_pair] at hle
  rw [show (689 / 315 : ℝ) / (19 / 9) = 689 / 665 by norm_num] at hle
  exact ⟨hle, by linarith⟩

end NonSubmodularityWitness

section SourceErrataVerification

/-- Literal printed marginal likelihood `exp(-tr(Yᵀ Σ_y⁻¹ Y)) / (π^N det Σ_y)^L` missing the
`1 / 2` trace factor, `2` in `2π`, and square-root exponent `1 / 2`. -/
noncomputable def printedMarginalLikelihood {N M L : ℕ}
    (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (σ : ℝ) (α : Fin (M + 1) → ℝ)
    (Y : Matrix (Fin N) (Fin L) ℝ) : ℝ :=
  Real.exp (-(Yᵀ * (dataCov A σ α)⁻¹ * Y).trace) / (Real.pi ^ N * (dataCov A σ α).det) ^ L

/-- Counterexample disproving `printedMarginalLikelihood`: `sblMarginalLikelihood = 1 / √(6π)` vs
`printedMarginalLikelihood = 1 / (3π)`. -/
theorem erratum_marginalLikelihood_counterexample :
    let A := transferMatrix (timeGrid 1 0 (1 / 4)) (freqGrid 1 1)
    let σ : ℝ := 1
    let α : Fin 2 → ℝ := fun _ ↦ 1
    let Y : Matrix (Fin 1) (Fin 1) ℝ := 0
    sblMarginalLikelihood A σ α Y = 1 / Real.sqrt (6 * Real.pi) ∧
      printedMarginalLikelihood A σ α Y = 1 / (3 * Real.pi) ∧
      sblMarginalLikelihood A σ α Y ≠ printedMarginalLikelihood A σ α Y := by
  dsimp only
  let A := transferMatrix (timeGrid 1 0 (1 / 4)) (freqGrid 1 1)
  let α : Fin 2 → ℝ := fun _ ↦ 1
  have hdet : (dataCov A 1 α).det = 3 := by
    have hA0 : A 0 0 = 1 := by simp [A]
    have hA1 : A 0 (cosColIdx 1 0) = 1 := by simp [A]
    have hA2 : A 0 (sinColIdx 1 0) = 0 := by simp [A]
    have hmat : dataCov A 1 α = Matrix.of ![![3]] := by
      rw [dataCov_eq_sum]; ext i j; fin_cases i; fin_cases j
      simp [α, hA0, hA1, hA2, Matrix.vecMulVec_apply]; norm_num
    rw [hmat, Matrix.det_fin_one]; rfl
  have hsbl : sblMarginalLikelihood A 1 α (0 : Matrix (Fin 1) (Fin 1) ℝ) =
      1 / Real.sqrt (6 * Real.pi) := by
    rw [sblMarginalLikelihood_def,
      TauCeti.Probability.matrixNormalPDFReal_of_posDef 0 (0 : Matrix (Fin 1) (Fin 1) ℝ)
        (posDef_dataCov A one_ne_zero fun _ ↦ zero_lt_one) Matrix.PosDef.one]
    simp only [sub_zero, Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.trace_zero, neg_zero, mul_one, Matrix.det_one, Real.one_rpow,
      Fintype.card_fin, Nat.cast_one]
    rw [hdet, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
      ← Real.mul_rpow (by positivity) (by norm_num), Real.rpow_neg (by positivity),
      show 2 * Real.pi * 3 = 6 * Real.pi by ring, ← Real.sqrt_eq_rpow, one_div,
      zero_div, Real.exp_zero, mul_one]
  have hprint : printedMarginalLikelihood A 1 α (0 : Matrix (Fin 1) (Fin 1) ℝ) =
      1 / (3 * Real.pi) := by rw [printedMarginalLikelihood, hdet]; simp [mul_comm]
  refine ⟨hsbl, hprint, ?_⟩
  rw [hsbl, hprint]; intro heq
  have hden_eq : Real.sqrt (6 * Real.pi) = 3 * Real.pi := by
    simpa [one_div] using congrArg Inv.inv heq
  have hsq_eq : 6 * Real.pi = (3 * Real.pi) ^ 2 := by
    have h := congrArg (· ^ 2) hden_eq; rwa [Real.sq_sqrt (by positivity)] at h
  rcases mul_eq_zero.mp (by linarith : (3 * Real.pi) * (3 * Real.pi - 2) = 0) with h0 | h2
  · linarith [Real.pi_pos]
  · linarith [Real.two_le_pi]

/-- Repaired real matrix-normal marginal likelihood identity for nonzero noise scale `σ` and
positive prior variances `α`. -/
theorem repaired_marginalLikelihood_eq {N M L : ℕ}
    (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {α : Fin (M + 1) → ℝ} (hα : ∀ m, 0 < α m) (Y : Matrix (Fin N) (Fin L) ℝ) :
    sblMarginalLikelihood A σ α Y =
      Real.exp (-(1 / 2 : ℝ) * (Yᵀ * (dataCov A σ α)⁻¹ * Y).trace) /
        ((2 * Real.pi) ^ N * (dataCov A σ α).det) ^ ((L : ℝ) / 2) := by
  have hS := posDef_dataCov A hσ hα
  rw [sblMarginalLikelihood_def,
    TauCeti.Probability.matrixNormalPDFReal_of_posDef 0 Y hS Matrix.PosDef.one]
  simp only [inv_one, Matrix.one_mul, sub_zero, Matrix.det_one, Real.one_rpow, mul_one,
    Fintype.card_fin]
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [Real.mul_rpow (pow_nonneg h2pi N) hS.det_pos.le, ← Real.rpow_natCast,
    ← Real.rpow_mul h2pi, div_mul_eq_div_div]
  simp_rw [div_eq_mul_inv]
  rw [← Real.rpow_neg h2pi, ← Real.rpow_neg hS.det_pos.le]; ring_nf

/-- Literal printed log-marginal-cost derivative collapsing the cosine and sine squared norms into
`‖Yᵀ Σ_y⁻¹ (a_m + a_{m+M})‖₂²`. -/
noncomputable def printedCostDeriv {N M L : ℕ}
    (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (σ : ℝ) (α : Fin (M + 1) → ℝ)
    (Y : Matrix (Fin N) (Fin L) ℝ) (m : Fin M) : ℝ :=
  (∑ l : Fin L, ((Yᵀ *ᵥ ((dataCov A σ α)⁻¹ *ᵥ
      ((fun k ↦ A k (cosColIdx M m)) + (fun k ↦ A k (sinColIdx M m))))) l) ^ 2) -
    (L : ℝ) * ((fun k ↦ A k (cosColIdx M m)) ⬝ᵥ
        ((dataCov A σ α)⁻¹ *ᵥ (fun k ↦ A k (cosColIdx M m))) +
      (fun k ↦ A k (sinColIdx M m)) ⬝ᵥ ((dataCov A σ α)⁻¹ *ᵥ (fun k ↦ A k (sinColIdx M m))))

/-- Literal printed MacKay hyperparameter update rule with collapsed numerator norm and `1 - ...`
denominator instead of `2 - ...`. -/
noncomputable def printedMackayAlphaUpdate {N M L : ℕ}
    (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) (σ : ℝ) (α : Fin (M + 1) → ℝ)
    (Y : Matrix (Fin N) (Fin L) ℝ) (m : Fin M) : ℝ :=
  (∑ l : Fin L, (postMean A σ α Y (cosColIdx M m) l + postMean A σ α Y (sinColIdx M m) l) ^ 2) /
    ((L : ℝ) * (1 - ((postCov A σ α (cosColIdx M m) (cosColIdx M m) +
      postCov A σ α (sinColIdx M m) (sinColIdx M m)) / α m.succ)))

private lemma inv_dataCov_nonSubmod_mulVec_of_eig {σ α₀ α₁ : ℝ} (hσ : σ ≠ 0)
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (v : Fin 4 → ℝ)
    (hv : dataCov nonSubmodA σ ![α₀, α₁] *ᵥ v = (σ ^ 2 + 2 * α₁) • v) :
    (dataCov nonSubmodA σ ![α₀, α₁])⁻¹ *ᵥ v = (1 / (σ ^ 2 + 2 * α₁)) • v := by
  have hα : ∀ m : Fin 2, 0 < (![α₀, α₁] : Fin 2 → ℝ) m := fun m ↦ by
    fin_cases m <;> assumption
  have hS := posDef_dataCov nonSubmodA hσ hα
  have hdet : IsUnit (dataCov nonSubmodA σ ![α₀, α₁]).det :=
    isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  calc (dataCov nonSubmodA σ ![α₀, α₁])⁻¹ *ᵥ v
      = (dataCov nonSubmodA σ ![α₀, α₁])⁻¹ *ᵥ
          ((1 / (σ ^ 2 + 2 * α₁)) • ((σ ^ 2 + 2 * α₁) • v)) := by
        rw [smul_smul, one_div_mul_cancel (by positivity), one_smul]
    _ = (1 / (σ ^ 2 + 2 * α₁)) •
          ((dataCov nonSubmodA σ ![α₀, α₁])⁻¹ *ᵥ (dataCov nonSubmodA σ ![α₀, α₁] *ᵥ v)) := by
        rw [hv, Matrix.mulVec_smul]
    _ = (1 / (σ ^ 2 + 2 * α₁)) • v := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

private lemma inv_dataCov_nonSubmod_mulVec {σ α₀ α₁ : ℝ} (hσ : σ ≠ 0)
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) :
    ((dataCov nonSubmodA σ ![α₀, α₁])⁻¹ *ᵥ (fun k ↦ nonSubmodA k (cosColIdx 1 0)) =
        (1 / (σ ^ 2 + 2 * α₁)) • (fun k ↦ nonSubmodA k (cosColIdx 1 0))) ∧
      ((dataCov nonSubmodA σ ![α₀, α₁])⁻¹ *ᵥ (fun k ↦ nonSubmodA k (sinColIdx 1 0)) =
        (1 / (σ ^ 2 + 2 * α₁)) • (fun k ↦ nonSubmodA k (sinColIdx 1 0))) := by
  have hc : cosColIdx 1 0 = 1 := rfl
  have hs : sinColIdx 1 0 = 2 := rfl
  refine ⟨inv_dataCov_nonSubmod_mulVec_of_eig hσ hα₀ hα₁ _ ?_,
    inv_dataCov_nonSubmod_mulVec_of_eig hσ hα₀ hα₁ _ ?_⟩ <;>
  · rw [dataCov_eq_sum, Fin.sum_univ_one, hc, hs]; ext k
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
      Matrix.one_mulVec, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      dotProduct, Fin.sum_univ_four, nonSubmodA_eq, Matrix.of_apply]
    fin_cases k <;> simp <;> ring

private lemma nonSubmod_post_values {σ α₀ α₁ : ℝ} (hσ : σ ≠ 0) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) :
    let Y : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of ![![3], ![0], ![-3], ![0]]
    let α : Fin 2 → ℝ := ![α₀, α₁]
    let lam := σ ^ 2 + 2 * α₁
    postMean nonSubmodA σ α Y (cosColIdx 1 0) 0 = 6 * α₁ / lam ∧
      postMean nonSubmodA σ α Y (sinColIdx 1 0) 0 = 0 ∧
      postCov nonSubmodA σ α (cosColIdx 1 0) (cosColIdx 1 0) = α₁ - 2 * α₁ ^ 2 / lam ∧
      postCov nonSubmodA σ α (sinColIdx 1 0) (sinColIdx 1 0) = α₁ - 2 * α₁ ^ 2 / lam := by
  dsimp only
  have hα : ∀ k : Fin 2, 0 < (![α₀, α₁] : Fin 2 → ℝ) k := fun k ↦ by
    fin_cases k <;> assumption
  obtain ⟨hcos, hsin⟩ := inv_dataCov_nonSubmod_mulVec hσ hα₀ hα₁
  have hμ : ∀ j : Fin 3,
      postMean nonSubmodA σ ![α₀, α₁] (Matrix.of ![![3], ![0], ![-3], ![0]]) j 0 =
        priorVec ![α₀, α₁] j * ((Matrix.of ![![3], ![0], ![-3], ![0]])ᵀ *ᵥ
          ((dataCov nonSubmodA σ ![α₀, α₁])⁻¹ *ᵥ (fun k ↦ nonSubmodA k j))) 0 := by
    intro j
    rw [postMean_def, priorCov_def, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.diagonal_mul]
    congr 1; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [(isSymm_dataCov nonSubmodA σ ![α₀, α₁]).inv.apply k' k]; ring
  have hcov : ∀ j : Fin 3,
      postCov nonSubmodA σ ![α₀, α₁] j j = priorVec ![α₀, α₁] j -
        (priorVec ![α₀, α₁] j) ^ 2 * ((fun k ↦ nonSubmodA k j) ⬝ᵥ
          ((dataCov nonSubmodA σ ![α₀, α₁])⁻¹ *ᵥ (fun k ↦ nonSubmodA k j))) := by
    intro j
    rw [postCov_eq_woodbury nonSubmodA hσ hα, Matrix.sub_apply, priorCov_def,
      Matrix.diagonal_apply_eq]; congr 1
    simp only [Matrix.mul_assoc, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Matrix.transpose_apply, dotProduct, Matrix.mulVec]; ring
  have hc : cosColIdx 1 0 = 1 := rfl
  have hs : sinColIdx 1 0 = 2 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hμ, hcos, priorVec_cosColIdx, hc]; simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct, Matrix.transpose_apply, Fin.sum_univ_four, nonSubmodA_eq, Matrix.of_apply]
    norm_num; rw [div_eq_mul_inv]; ring
  · rw [hμ, hsin, priorVec_sinColIdx, hs]; simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct, Matrix.transpose_apply, Fin.sum_univ_four, nonSubmodA_eq, Matrix.of_apply]
    norm_num
  · rw [hcov, hcos, priorVec_cosColIdx, hc]; simp only [dotProduct, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_four, nonSubmodA_eq, Matrix.of_apply]; norm_num; rw [div_eq_mul_inv]; ring
  · rw [hcov, hsin, priorVec_sinColIdx, hs]; simp only [dotProduct, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_four, nonSubmodA_eq, Matrix.of_apply]; norm_num; rw [div_eq_mul_inv]; ring

/-- Counterexample disproving `printedCostDeriv`: true coordinate derivative equals `2 / 3`
whereas `printedCostDeriv` equals `-4 / 3`. -/
theorem erratum_costDeriv_counterexample :
    let A := nonSubmodA
    let σ : ℝ := 1
    let α : Fin 2 → ℝ := ![1, 1]
    let Y : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of ![![3], ![3], ![0], ![0]]
    deriv (fun t ↦ logMarginalCost A σ (Function.update α 1 t) Y) (α 1) ≠
      printedCostDeriv A σ α Y 0 := by
  dsimp only
  let Y : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of ![![3], ![3], ![0], ![0]]
  have hσ : (1 : ℝ) ≠ 0 := one_ne_zero
  have hα : ∀ k : Fin 2, (0 : ℝ) < ![1, 1] k := fun k ↦ by fin_cases k <;> norm_num
  obtain ⟨hcos, hsin⟩ := inv_dataCov_nonSubmod_mulVec hσ zero_lt_one zero_lt_one
  have hc : cosColIdx 1 0 = 1 := rfl
  have hs : sinColIdx 1 0 = 2 := rfl
  change deriv (fun t ↦ logMarginalCost nonSubmodA 1 (Function.update ![1, 1] (0 : Fin 1).succ t) Y)
      ((![1, 1] : Fin 2 → ℝ) (0 : Fin 1).succ) ≠ _
  rw [(hasDerivAt_logMarginalCost_succ nonSubmodA hσ hα Y 0).deriv, printedCostDeriv,
    Matrix.mulVec_add, hcos, hsin, hc, hs]
  simp only [Fin.sum_univ_one, Nat.cast_one, one_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_four, nonSubmodA_eq,
    Matrix.of_apply, Y]; norm_num

/-- Counterexample showing `printedMackayAlphaUpdate` can produce negative variance updates (`-3`)
while `mackayAlphaUpdate` stays strictly positive (`3 / 2`). -/
theorem erratum_mackayAlphaUpdate_neg_counterexample :
    let A := nonSubmodA
    let σ : ℝ := 2
    let α : Fin 2 → ℝ := ![1, 1]
    let Y : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of ![![3], ![0], ![-3], ![0]]
    printedMackayAlphaUpdate A σ α Y 0 = -3 ∧
      printedMackayAlphaUpdate A σ α Y 0 < 0 ∧ 0 < mackayAlphaUpdate A σ α Y 0 := by
  dsimp only
  obtain ⟨hμ1, hμ2, hS1, hS2⟩ :=
    nonSubmod_post_values (σ := 2) (α₀ := 1) (α₁ := 1) (by norm_num) zero_lt_one zero_lt_one
  have hprint : printedMackayAlphaUpdate nonSubmodA 2 ![1, 1]
      (Matrix.of ![![3], ![0], ![-3], ![0]]) 0 = -3 := by
    rw [printedMackayAlphaUpdate]; simp only [Fin.sum_univ_one, hμ1, hμ2, hS1, hS2, Nat.cast_one]
    norm_num
  have hrep : mackayAlphaUpdate nonSubmodA 2 ![1, 1]
      (Matrix.of ![![3], ![0], ![-3], ![0]]) 0 = 3 / 2 := by
    rw [mackayAlphaUpdate_def]; simp only [Fin.sum_univ_one, hμ1, hμ2, hS1, hS2, Nat.cast_one]
    norm_num
  exact ⟨hprint, by linarith, by linarith⟩

/-- Counterexample showing `printedMackayAlphaUpdate` fails to fix stationary points of
`logMarginalCost`: at `α = ![1, 4]` with `∂L / ∂α₁ = 0`, `mackayAlphaUpdate` fixes `4` whereas
`printedMackayAlphaUpdate` returns `64 / 7 ≠ 4`. -/
theorem erratum_mackayAlphaUpdate_fixedPoint_counterexample :
    let A := nonSubmodA
    let σ : ℝ := 1
    let α : Fin 2 → ℝ := ![1, 4]
    let Y : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of ![![3], ![0], ![-3], ![0]]
    deriv (fun t ↦ logMarginalCost A σ (Function.update α 1 t) Y) (α 1) = 0 ∧
      mackayAlphaUpdate A σ α Y 0 = 4 ∧
      printedMackayAlphaUpdate A σ α Y 0 = 64 / 7 ∧
      printedMackayAlphaUpdate A σ α Y 0 ≠ 4 := by
  dsimp only
  have hσ : (1 : ℝ) ≠ 0 := one_ne_zero
  have hα : ∀ k : Fin 2, (0 : ℝ) < ![1, 4] k := fun k ↦ by fin_cases k <;> norm_num
  obtain ⟨hμ1, hμ2, hS1, hS2⟩ :=
    nonSubmod_post_values (σ := 1) (α₀ := 1) (α₁ := 4) hσ zero_lt_one (by norm_num)
  have hrep : mackayAlphaUpdate nonSubmodA 1 ![1, 4]
      (Matrix.of ![![3], ![0], ![-3], ![0]]) 0 = 4 := by
    rw [mackayAlphaUpdate_def]; simp only [Fin.sum_univ_one, hμ1, hμ2, hS1, hS2, Nat.cast_one]
    norm_num
  have hcol : (fun k ↦ nonSubmodA k (cosColIdx 1 0)) ≠ 0 ∨
      (fun k ↦ nonSubmodA k (sinColIdx 1 0)) ≠ 0 := by
    refine Or.inl fun h ↦ ?_
    have hc : cosColIdx 1 0 = 1 := rfl
    have h0 := congr_fun h 0; rw [nonSubmodA_eq, hc] at h0; simp at h0
  have hderiv : deriv (fun t ↦ logMarginalCost nonSubmodA 1 (Function.update ![1, 4] 1 t)
      (Matrix.of ![![3], ![0], ![-3], ![0]])) ((![1, 4] : Fin 2 → ℝ) 1) = 0 := by
    have hrep' : mackayAlphaUpdate nonSubmodA 1 ![1, 4]
        (Matrix.of ![![3], ![0], ![-3], ![0]]) 0 = (![1, 4] : Fin 2 → ℝ) (0 : Fin 1).succ := by
      rw [hrep]; simp
    exact (mackayAlphaUpdate_eq_self_iff_deriv_eq_zero nonSubmodA one_pos hσ hα
      (Matrix.of ![![3], ![0], ![-3], ![0]]) 0 hcol).mp hrep'
  have hprint : printedMackayAlphaUpdate nonSubmodA 1 ![1, 4]
      (Matrix.of ![![3], ![0], ![-3], ![0]]) 0 = 64 / 7 := by
    rw [printedMackayAlphaUpdate]; simp only [Fin.sum_univ_one, hμ1, hμ2, hS1, hS2, Nat.cast_one]
    norm_num
  exact ⟨hderiv, hrep, hprint, by rw [hprint]; norm_num⟩

/-- Repaired coordinate derivative of `logMarginalCost` at `α m.succ` with separate squared
Euclidean norms for the cosine and sine components. -/
theorem repaired_costDeriv_eq {N M L : ℕ}
    (A : Matrix (Fin N) (Fin (2 * M + 1)) ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {α : Fin (M + 1) → ℝ} (hα : ∀ k, 0 < α k) (Y : Matrix (Fin N) (Fin L) ℝ) (m : Fin M) :
    deriv (fun t ↦ logMarginalCost A σ (Function.update α m.succ t) Y) (α m.succ) =
      (∑ l : Fin L, ((Yᵀ *ᵥ ((dataCov A σ α)⁻¹ *ᵥ (fun k ↦ A k (cosColIdx M m)))) l) ^ 2) +
        (∑ l : Fin L, ((Yᵀ *ᵥ ((dataCov A σ α)⁻¹ *ᵥ (fun k ↦ A k (sinColIdx M m)))) l) ^ 2) -
        (L : ℝ) *
          ((fun k ↦ A k (cosColIdx M m)) ⬝ᵥ ((dataCov A σ α)⁻¹ *ᵥ (fun k ↦ A k (cosColIdx M m))) +
           (fun k ↦ A k (sinColIdx M m)) ⬝ᵥ ((dataCov A σ α)⁻¹ *ᵥ (fun k ↦ A k (sinColIdx M m)))) :=
  (hasDerivAt_logMarginalCost_succ A hσ hα Y m).deriv

/-- Literal printed noise variance update `(1 / (N - K)) * tr(I_N - P_proj * ((1 / L) • Y Yᵀ))`
with misplaced parentheses around `I_N - P_proj * S_y`. -/
noncomputable def printedSigmaSqUpdate {N L : ℕ} (K : ℕ)
    (P_proj : Matrix (Fin N) (Fin N) ℝ) (Y : Matrix (Fin N) (Fin L) ℝ) : ℝ :=
  (1 / ((N : ℝ) - K)) * ((1 - P_proj * ((1 / (L : ℝ)) • (Y * Yᵀ))).trace)

/-- Counterexample disproving `printedSigmaSqUpdate`: evaluates to `-105 / 2 < 0` whereas
`sigmaSqUpdate` equals `0`. -/
theorem erratum_sigmaSqUpdate_counterexample :
    let P_proj : Matrix (Fin 3) (Fin 3) ℝ := (1 / 3 : ℝ) • Matrix.of fun _ _ ↦ 1
    let Y : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![6], ![6], ![6]]
    P_projᵀ = P_proj ∧ P_proj * P_proj = P_proj ∧
      printedSigmaSqUpdate 1 P_proj Y = -105 / 2 ∧
      printedSigmaSqUpdate 1 P_proj Y < 0 ∧ sigmaSqUpdate 1 P_proj Y = 0 := by
  dsimp only
  set P_proj : Matrix (Fin 3) (Fin 3) ℝ := (1 / 3 : ℝ) • Matrix.of fun _ _ ↦ 1
  set Y : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![6], ![6], ![6]]
  have hsymm : P_projᵀ = P_proj := by ext i j; simp [P_proj]
  have hidem : P_proj * P_proj = P_proj := by
    ext i j; fin_cases i <;> fin_cases j <;> simp only [P_proj, Matrix.mul_apply,
      Matrix.smul_apply, Matrix.of_apply, Fin.sum_univ_three, smul_eq_mul] <;> norm_num
  have hprint : printedSigmaSqUpdate 1 P_proj Y = -105 / 2 := by
    simp only [printedSigmaSqUpdate, P_proj, Y, Matrix.trace, Matrix.diag_apply,
      Fin.sum_univ_three, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_one, smul_eq_mul]; norm_num
  have hrep : sigmaSqUpdate 1 P_proj Y = 0 := by
    simp only [sigmaSqUpdate_def, P_proj, Y, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three,
      Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_one, smul_eq_mul]; norm_num
  exact ⟨hsymm, hidem, hprint, by linarith, hrep⟩

/-- Repaired Frobenius-norm form of `sigmaSqUpdate K P_proj Y` for any orthogonal projection
`P_proj` (`P_projᵀ = P_proj`, `P_proj * P_proj = P_proj`). -/
theorem repaired_sigmaSqUpdate_eq_frobenius {N L : ℕ} (K : ℕ)
    {P_proj : Matrix (Fin N) (Fin N) ℝ} (hP_symm : P_projᵀ = P_proj)
    (hP_idem : P_proj * P_proj = P_proj) (Y : Matrix (Fin N) (Fin L) ℝ) :
    sigmaSqUpdate K P_proj Y =
      (1 / (((N : ℝ) - K) * L)) *
        ∑ i : Fin N, ∑ l : Fin L, (((1 : Matrix (Fin N) (Fin N) ℝ) - P_proj) * Y) i l ^ 2 := by
  have hQ_idem : (1 - P_proj) * (1 - P_proj) = 1 - P_proj := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hP_idem, sub_self, sub_zero]
  have hQ_symm : (1 - P_proj)ᵀ = 1 - P_proj := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hP_symm]
  have htr : ((1 - P_proj) * (Y * Yᵀ)).trace =
      ∑ i : Fin N, ∑ l : Fin L, (((1 : Matrix (Fin N) (Fin N) ℝ) - P_proj) * Y) i l ^ 2 := by
    have h1 : ((1 - P_proj) * (Y * Yᵀ)).trace =
        (((1 - P_proj) * Y) * ((1 - P_proj) * Y)ᵀ).trace := by
      rw [Matrix.transpose_mul, hQ_symm]; nth_rw 1 [← hQ_idem]
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm (1 - P_proj)]; simp only [Matrix.mul_assoc]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [sigmaSqUpdate_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, htr]
  simp only [one_div, mul_inv_rev]; ring

/-- Counterexample exhibiting the inverted horizontal-axis ratio label in Figure 6:
`f_2({0, 1}) / f_2({0}) = 689 / 665 > 1` vs `f_2({0}) / f_2({0, 1}) = 665 / 689 < 1`. -/
theorem erratum_wscHist_axis_ratio_counterexample :
    let f := sblObjective nonSubmodA nonSubmodSigma nonSubmodAlpha
    marginalReturn f 2 {0, 1} / marginalReturn f 2 {0} = 689 / 665 ∧
      1 < marginalReturn f 2 {0, 1} / marginalReturn f 2 {0} ∧
      marginalReturn f 2 {0} / marginalReturn f 2 {0, 1} = 665 / 689 ∧
      marginalReturn f 2 {0} / marginalReturn f 2 {0, 1} < 1 := by
  dsimp only; rw [marginalReturn_nonSubmod_pair, marginalReturn_nonSubmod_singleton]; norm_num

end SourceErrataVerification

end Papers.arxiv_2503_21443
