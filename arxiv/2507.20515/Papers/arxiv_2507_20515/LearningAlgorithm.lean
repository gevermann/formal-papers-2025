module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanxin Liu, Yisheng Song, "An Image Noise
   Level Estimation Based on Tensor T-Product", arXiv:2507.20515,
   https://arxiv.org/abs/2507.20515. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.GridError
public import PaperLib.Statistics.DecisionTheory.ErrorMetrics.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Papers.arxiv_2507_20515.TProductTensor

import Mathlib.Analysis.Convex.Function

/-!
# Gradient-Descent Regression Training, Algorithm 1, and Error Metrics

Formalization of Section 3.2 (Eqs. `\ref{M24}`–`\ref{M27}`, Algorithm 1 `\label{algo1}`) and
Section 4.1 (Eqs. `\ref{M28}`–`\ref{M29}`) of Hanxin Liu and Yisheng Song, *An Image Noise Level
Estimation Based on Tensor T-Product* (`arXiv:2507.20515`, `20250728-T-Product.tex`):

1. **Eigenvalue linear regression objective and gradient (Eqs. `\ref{M24}`–`\ref{M25}`)**:
   feature augmentation `featureVec` (`λ₀ = 1`), linear predictor `noiseModelPredict`, squared-error
   loss `noiseLoss`, nonnegativity, convexity (`convexOn_noiseLoss`), and exact coordinatewise
   derivative `hasDerivAt_noiseLoss_coord` / `deriv_noiseLoss_coord` matching Eq. `\ref{M25}`.
2. **Gradient-descent update and convergence (Eqs. `\ref{M26}`–`\ref{M27}`)**:
   update step `gdStep`, stopping condition `gdStopCond` (step-distance and fixed-point
   characterizations `gdStopCond_iff_step_dist` / `gdStopCond_zero_iff_fixedPoint`, strict
   descent `noiseLoss_gdStep_lt_of_not_gdStopCond`, and finite-step termination
   `exists_gdStopCond_gdTrain`), exact quadratic Taylor identity `noiseLoss_taylor_eq`, descent
   bound `noiseLoss_gdStep_le` for `0 ≤ α ≤ 1 / L`, and monotone loss decay `gdTrain_loss_antitone`.
3. **Algorithm 1**: extraction of the `n` smallest ascending eigenvalues
   `extractSmallestEigenvalues` of `bdiagCov (sliceCovTensor 𝒜)`, monotonicity and nonnegativity,
   end-to-end training-and-inference pipeline `algo1EstimateVariance`, and nontrivial positive-step
   witness `algo1_concrete_witness`.
4. **Accuracy metrics (Eqs. `\ref{M28}`–`\ref{M29}`)**: reuse and bridging of canonical
   `NumericalAnalysis.rootMeanSquareError`, `ProbabilityTheory.sampleRMSE`,
   `ProbabilityTheory.sampleMAE`, and `Statistics.sampleMAEOn` (`rootMeanSquareError_eq_sampleRMSE`,
   `sampleMAE_le_rootMeanSquareError`, `errorMetrics_fin_char`, and strict-separation witness
   `errorMetrics_concrete_witness`).

## Source correspondence

- `20250728-T-Product.tex:331-339`, Eqs. `\ref{M24}`, `\ref{M25}`:
  `featureVec`, `noiseModelPredict`, `noiseLoss`, `noiseLoss_nonneg`, `convexOn_noiseLoss`,
  `noiseLossGrad`, `hasDerivAt_noiseLoss_coord`, `deriv_noiseLoss_coord`.
- `20250728-T-Product.tex:340-349`, Eqs. `\ref{M26}`, `\ref{M27}`:
  `gdStep`, `gdStopCond`, `gdStopCond_iff_step_dist`, `gdStopCond_zero_iff_fixedPoint`,
  `noiseLossSmoothness`, `noiseLoss_taylor_eq`, `noiseLoss_gdStep_le`, `gdTrain`,
  `gdTrain_loss_antitone`, `noiseLoss_gdStep_lt_of_not_gdStopCond`, `exists_gdStopCond_gdTrain`.
- `20250728-T-Product.tex:350-376`, Algorithm 1:
  `extractSmallestEigenvalues`, `extractSmallestEigenvalues_monotone`,
  `extractSmallestEigenvalues_nonneg`, `algo1EstimateVariance`, `algo1_concrete_witness`.
- `20250728-T-Product.tex:450-460`, Eqs. `\ref{M28}`, `\ref{M29}`:
  `NumericalAnalysis.rootMeanSquareError`, `ProbabilityTheory.sampleMAE`,
  `rootMeanSquareError_eq_sampleRMSE`, `sampleMAE_le_rootMeanSquareError`,
  `errorMetrics_fin_char`, `errorMetrics_concrete_witness`.
-/

public section

namespace Papers.arxiv_2507_20515

open scoped Matrix

/-! ### 1. Eigenvalue Regression Loss and Exact Partial Derivatives (Eqs. M24–M25) -/

section RegressionLoss

/-- Augment an `n`-vector of eigenvalues `(λ₁, ..., λₙ)` with `λ₀ = 1` at index `0`. -/
@[expose] def featureVec {n : ℕ} (eig : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons 1 eig

/-- Definitional expansion of `featureVec`. -/
theorem featureVec_def {n : ℕ} (eig : Fin n → ℝ) :
    featureVec eig = Fin.cons 1 eig := rfl

@[simp]
theorem featureVec_zero {n : ℕ} (eig : Fin n → ℝ) : featureVec eig 0 = 1 := rfl

@[simp]
theorem featureVec_succ {n : ℕ} (eig : Fin n → ℝ) (j : Fin n) :
    featureVec eig j.succ = eig j := rfl

/-- Linear regression model `f(x) = ∑_{j=0}^n θ_j x_j` with `x_0 = 1`. -/
@[expose] def noiseModelPredict {n : ℕ} (θ x : Fin (n + 1) → ℝ) : ℝ :=
  ∑ j : Fin (n + 1), θ j * x j

/-- Definitional expansion of `noiseModelPredict`. -/
theorem noiseModelPredict_def {n : ℕ} (θ x : Fin (n + 1) → ℝ) :
    noiseModelPredict θ x = ∑ j : Fin (n + 1), θ j * x j := rfl

/-- Linear additivity of `noiseModelPredict` in `θ`. -/
theorem noiseModelPredict_add {n : ℕ} (θ₁ θ₂ x : Fin (n + 1) → ℝ) :
    noiseModelPredict (θ₁ + θ₂) x = noiseModelPredict θ₁ x + noiseModelPredict θ₂ x := by
  simp only [noiseModelPredict_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `noiseModelPredict` in `θ`. -/
theorem noiseModelPredict_smul {n : ℕ} (c : ℝ) (θ x : Fin (n + 1) → ℝ) :
    noiseModelPredict (c • θ) x = c * noiseModelPredict θ x := by
  simp only [noiseModelPredict_def, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Mean-squared-error training loss `J(θ) = (1 / (2M)) ∑_{i=1}^M (f(θ; X_i) - y_i)^2`
(totalized to `0` at `M = 0`; derivative and descent theorems guard `1 ≤ M`). -/
@[expose] noncomputable def noiseLoss {M n : ℕ} (X : Fin M → Fin (n + 1) → ℝ) (y : Fin M → ℝ)
    (θ : Fin (n + 1) → ℝ) : ℝ :=
  (1 / (2 * (M : ℝ))) * ∑ i : Fin M, (noiseModelPredict θ (X i) - y i) ^ 2

/-- Definitional expansion of `noiseLoss`. -/
theorem noiseLoss_def {M n : ℕ} (X : Fin M → Fin (n + 1) → ℝ) (y : Fin M → ℝ)
    (θ : Fin (n + 1) → ℝ) :
    noiseLoss X y θ = (1 / (2 * (M : ℝ))) * ∑ i : Fin M, (noiseModelPredict θ (X i) - y i) ^ 2 :=
  rfl

/-- `noiseLoss X y θ` is everywhere nonnegative. -/
theorem noiseLoss_nonneg {M n : ℕ} (X : Fin M → Fin (n + 1) → ℝ) (y : Fin M → ℝ)
    (θ : Fin (n + 1) → ℝ) :
    0 ≤ noiseLoss X y θ := by
  rw [noiseLoss_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `noiseLoss X y` is convex on `Fin (n + 1) → ℝ`. -/
theorem convexOn_noiseLoss {M n : ℕ} (X : Fin M → Fin (n + 1) → ℝ) (y : Fin M → ℝ) :
    ConvexOn ℝ Set.univ (noiseLoss X y) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ ?_⟩
  rw [noiseLoss_def, noiseLoss_def, noiseLoss_def]
  have hsum_term : ∀ i : Fin M,
      (noiseModelPredict (a • θ₁ + b • θ₂) (X i) - y i) ^ 2 ≤
        a * (noiseModelPredict θ₁ (X i) - y i) ^ 2 +
          b * (noiseModelPredict θ₂ (X i) - y i) ^ 2 := by
    intro i
    have hlin : noiseModelPredict (a • θ₁ + b • θ₂) (X i) - y i =
        a * (noiseModelPredict θ₁ (X i) - y i) + b * (noiseModelPredict θ₂ (X i) - y i) := by
      rw [noiseModelPredict_add, noiseModelPredict_smul, noiseModelPredict_smul]
      calc a * noiseModelPredict θ₁ (X i) + b * noiseModelPredict θ₂ (X i) - y i
          = a * noiseModelPredict θ₁ (X i) + b * noiseModelPredict θ₂ (X i) - (a + b) * y i := by
              rw [hab, one_mul]
        _ = a * (noiseModelPredict θ₁ (X i) - y i) + b * (noiseModelPredict θ₂ (X i) - y i) := by
              ring
    rw [hlin]
    have hdiff : a * (noiseModelPredict θ₁ (X i) - y i) ^ 2 +
        b * (noiseModelPredict θ₂ (X i) - y i) ^ 2 -
        (a * (noiseModelPredict θ₁ (X i) - y i) + b * (noiseModelPredict θ₂ (X i) - y i)) ^ 2 =
        a * b * ((noiseModelPredict θ₁ (X i) - y i) - (noiseModelPredict θ₂ (X i) - y i)) ^ 2 := by
      calc a * (noiseModelPredict θ₁ (X i) - y i) ^ 2 +
            b * (noiseModelPredict θ₂ (X i) - y i) ^ 2 -
            (a * (noiseModelPredict θ₁ (X i) - y i) +
              b * (noiseModelPredict θ₂ (X i) - y i)) ^ 2
          = (a + b) * (a * (noiseModelPredict θ₁ (X i) - y i) ^ 2 +
              b * (noiseModelPredict θ₂ (X i) - y i) ^ 2) -
            (a * (noiseModelPredict θ₁ (X i) - y i) +
              b * (noiseModelPredict θ₂ (X i) - y i)) ^ 2 := by rw [hab, one_mul]
        _ = a * b * ((noiseModelPredict θ₁ (X i) - y i) -
              (noiseModelPredict θ₂ (X i) - y i)) ^ 2 := by ring
    have hnn : 0 ≤ a * b * ((noiseModelPredict θ₁ (X i) - y i) -
        (noiseModelPredict θ₂ (X i) - y i)) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    linarith
  have hc : 0 ≤ (1 / (2 * (M : ℝ))) := by positivity
  calc (1 / (2 * (M : ℝ))) * ∑ i : Fin M, (noiseModelPredict (a • θ₁ + b • θ₂) (X i) - y i) ^ 2
      ≤ (1 / (2 * (M : ℝ))) * ∑ i : Fin M,
          (a * (noiseModelPredict θ₁ (X i) - y i) ^ 2 +
            b * (noiseModelPredict θ₂ (X i) - y i) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hsum_term i) hc
    _ = a • ((1 / (2 * (M : ℝ))) * ∑ i : Fin M, (noiseModelPredict θ₁ (X i) - y i) ^ 2) +
          b • ((1 / (2 * (M : ℝ))) * ∑ i : Fin M, (noiseModelPredict θ₂ (X i) - y i) ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, smul_eq_mul]
          ring

/-- Coordinate gradient `∂J/∂θ_j = (1 / M) ∑_{i=1}^M (f(θ; X_i) - y_i) X_{i, j}`. -/
@[expose] noncomputable def noiseLossGrad {M n : ℕ} (X : Fin M → Fin (n + 1) → ℝ) (y : Fin M → ℝ)
    (θ : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℝ :=
  (1 / (M : ℝ)) * ∑ i : Fin M, (noiseModelPredict θ (X i) - y i) * X i j

/-- Definitional expansion of `noiseLossGrad`. -/
theorem noiseLossGrad_def {M n : ℕ} (X : Fin M → Fin (n + 1) → ℝ) (y : Fin M → ℝ)
    (θ : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    noiseLossGrad X y θ j =
      (1 / (M : ℝ)) * ∑ i : Fin M, (noiseModelPredict θ (X i) - y i) * X i j := rfl

/-- Exact coordinatewise derivative of `noiseLoss` along `Function.update θ j t`. -/
theorem hasDerivAt_noiseLoss_coord {M n : ℕ} (hM : 1 ≤ M)
    (X : Fin M → Fin (n + 1) → ℝ) (y : Fin M → ℝ) (θ : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    HasDerivAt (fun t : ℝ ↦ noiseLoss X y (Function.update θ j t))
      (noiseLossGrad X y θ j) (θ j) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hpred : ∀ i : Fin M, ∀ t : ℝ,
      noiseModelPredict (Function.update θ j t) (X i) - y i =
        (noiseModelPredict θ (X i) - y i) + (t - θ j) * X i j := by
    intro i t
    rw [noiseModelPredict_def, noiseModelPredict_def]
    have hsplit : ∑ k : Fin (n + 1), Function.update θ j t k * X i k -
        ∑ k : Fin (n + 1), θ k * X i k = (t - θ j) * X i j := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
      · simp [sub_mul]
      · intro k _ hk; simp [Function.update_of_ne hk]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ j))
    linarith
  have hfun : (fun t : ℝ ↦ noiseLoss X y (Function.update θ j t)) =
      fun t : ℝ ↦ (1 / (2 * (M : ℝ))) *
        ∑ i : Fin M, ((noiseModelPredict θ (X i) - y i) + (t - θ j) * X i j) ^ 2 := by
    funext t
    rw [noiseLoss_def]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hpred i t]
  rw [hfun]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin M)),
      HasDerivAt (fun t : ℝ ↦ ((noiseModelPredict θ (X i) - y i) + (t - θ j) * X i j) ^ 2)
        (2 * (noiseModelPredict θ (X i) - y i) * X i j) (θ j) := by
    intro i _
    have hlin : HasDerivAt (fun t : ℝ ↦ (noiseModelPredict θ (X i) - y i) + (t - θ j) * X i j)
        (X i j) (θ j) := by
      have hsub : HasDerivAt (fun t : ℝ ↦ (t - θ j) * X i j) (X i j) (θ j) := by
        simpa using ((hasDerivAt_id (θ j)).sub_const (θ j)).mul_const (X i j)
      exact hsub.const_add (noiseModelPredict θ (X i) - y i)
    have hsq := hlin.fun_pow 2
    simpa [sub_self, zero_mul, add_zero, mul_assoc] using hsq
  have hsum := (HasDerivAt.sum hterm).const_mul (1 / (2 * (M : ℝ)))
  have hderiv_eq :
      (1 / (2 * (M : ℝ))) * ∑ i : Fin M, 2 * (noiseModelPredict θ (X i) - y i) * X i j =
        noiseLossGrad X y θ j := by
    rw [noiseLossGrad_def]
    have hsum2 : ∑ i : Fin M, 2 * (noiseModelPredict θ (X i) - y i) * X i j =
        2 * ∑ i : Fin M, (noiseModelPredict θ (X i) - y i) * X i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum2]
    field_simp [hMpos.ne']
  simpa only [Finset.sum_apply, hderiv_eq] using hsum

/-- Derivative of `noiseLoss` along coordinate `j` equals `noiseLossGrad X y θ j`. -/
theorem deriv_noiseLoss_coord {M n : ℕ} (hM : 1 ≤ M)
    (X : Fin M → Fin (n + 1) → ℝ) (y : Fin M → ℝ) (θ : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    deriv (fun t : ℝ ↦ noiseLoss X y (Function.update θ j t)) (θ j) =
      noiseLossGrad X y θ j :=
  (hasDerivAt_noiseLoss_coord hM X y θ j).deriv

end RegressionLoss

/-! ### 2. Gradient-Descent Update and Convergence (Eqs. M26–M27) -/

section GradientDescent

/-- One gradient-descent update step `θ' = θ - α ∇J(θ)`. -/
@[expose] noncomputable def gdStep {M n : ℕ} (X : Fin M → Fin (n + 1) → ℝ) (y : Fin M → ℝ)
    (α : ℝ) (θ : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun j ↦ θ j - α * noiseLossGrad X y θ j

/-- Definitional expansion of `gdStep`. -/
theorem gdStep_def {M n : ℕ} (X : Fin M → Fin (n + 1) → ℝ) (y : Fin M → ℝ)
    (α : ℝ) (θ : Fin (n + 1) → ℝ) :
    gdStep X y α θ = fun j ↦ θ j - α * noiseLossGrad X y θ j := rfl

/-- Corrected stopping condition `∀ j, |α * ∂J/∂θ_j| ≤ ε`. -/
@[expose] noncomputable def gdStopCond {M n : ℕ} (X : Fin M → Fin (n + 1) → ℝ) (y : Fin M → ℝ)
    (α ε : ℝ) (θ : Fin (n + 1) → ℝ) : Prop :=
  ∀ j : Fin (n + 1), |α * noiseLossGrad X y θ j| ≤ ε

/-- Definitional expansion of `gdStopCond`. -/
theorem gdStopCond_def {M n : ℕ} (X : Fin M → Fin (n + 1) → ℝ) (y : Fin M → ℝ)
    (α ε : ℝ) (θ : Fin (n + 1) → ℝ) :
    gdStopCond X y α ε θ ↔ ∀ j : Fin (n + 1), |α * noiseLossGrad X y θ j| ≤ ε := Iff.rfl

/-- `gdStopCond X y α ε θ` holds if and only if every coordinate step displacement
`|gdStep X y α θ j - θ j|` is at most `ε`. -/
theorem gdStopCond_iff_step_dist {M n : ℕ} (X : Fin M → Fin (n + 1) → ℝ) (y : Fin M → ℝ)
    (α ε : ℝ) (θ : Fin (n + 1) → ℝ) :
    gdStopCond X y α ε θ ↔ ∀ j : Fin (n + 1), |gdStep X y α θ j - θ j| ≤ ε := by
  refine forall_congr' fun j ↦ ?_
  have hdiff : gdStep X y α θ j - θ j = -(α * noiseLossGrad X y θ j) := by
    simp [gdStep_def]
  rw [hdiff, abs_neg]

/-- At tolerance `ε = 0`, `gdStopCond X y α 0 θ` holds if and only if `θ` is a fixed point of
`gdStep`. -/
theorem gdStopCond_zero_iff_fixedPoint {M n : ℕ} (X : Fin M → Fin (n + 1) → ℝ) (y : Fin M → ℝ)
    (α : ℝ) (θ : Fin (n + 1) → ℝ) :
    gdStopCond X y α 0 θ ↔ gdStep X y α θ = θ := by
  rw [gdStopCond_iff_step_dist]
  simp only [abs_nonpos_iff, sub_eq_zero, funext_iff]

/-- Smoothness constant `L = (1 / M) ∑_{i=1}^M ∑_{j=0}^n X_{i,j}^2` of the quadratic MSE
objective `noiseLoss`. -/
@[expose] noncomputable def noiseLossSmoothness {M n : ℕ} (X : Fin M → Fin (n + 1) → ℝ) : ℝ :=
  (1 / (M : ℝ)) * ∑ i : Fin M, ∑ j : Fin (n + 1), (X i j) ^ 2

/-- Exact quadratic Taylor identity for `noiseLoss`. -/
theorem noiseLoss_taylor_eq {M n : ℕ} (hM : 1 ≤ M)
    (X : Fin M → Fin (n + 1) → ℝ) (y : Fin M → ℝ) (θ v : Fin (n + 1) → ℝ) :
    noiseLoss X y (θ + v) =
      noiseLoss X y θ + (∑ j : Fin (n + 1), noiseLossGrad X y θ j * v j) +
        (1 / (2 * (M : ℝ))) * ∑ i : Fin M, (∑ j : Fin (n + 1), v j * X i j) ^ 2 := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [noiseLoss_def, noiseLoss_def]
  have hsq : ∀ i : Fin M,
      (noiseModelPredict (θ + v) (X i) - y i) ^ 2 =
        (noiseModelPredict θ (X i) - y i) ^ 2 +
          2 * (noiseModelPredict θ (X i) - y i) * (∑ j : Fin (n + 1), v j * X i j) +
          (∑ j : Fin (n + 1), v j * X i j) ^ 2 := by
    intro i
    rw [noiseModelPredict_add]
    simp only [noiseModelPredict_def]
    ring
  simp only [hsq, Finset.sum_add_distrib]
  have hcross : (1 / (2 * (M : ℝ))) *
      ∑ i : Fin M, 2 * (noiseModelPredict θ (X i) - y i) * (∑ j : Fin (n + 1), v j * X i j) =
      ∑ j : Fin (n + 1), noiseLossGrad X y θ j * v j := by
    simp only [noiseLossGrad_def, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp [hMpos.ne']
  rw [mul_add, mul_add, hcross]

/-- **Gradient-descent decrease lemma**: whenever `0 ≤ α` and `α * noiseLossSmoothness X ≤ 1`,
one `gdStep` decreases `noiseLoss` by at least `(α / 2) * ∑ j, (noiseLossGrad X y θ j)^2`. -/
theorem noiseLoss_gdStep_le {M n : ℕ} (hM : 1 ≤ M)
    (X : Fin M → Fin (n + 1) → ℝ) (y : Fin M → ℝ) (θ : Fin (n + 1) → ℝ)
    {α : ℝ} (hα : 0 ≤ α) (hL : α * noiseLossSmoothness X ≤ 1) :
    noiseLoss X y (gdStep X y α θ) ≤
      noiseLoss X y θ - (α / 2) * ∑ j : Fin (n + 1), (noiseLossGrad X y θ j) ^ 2 := by
  let g := noiseLossGrad X y θ
  have hgd : gdStep X y α θ = θ + fun j ↦ -(α * g j) := by
    ext j; simp [gdStep_def, g, sub_eq_add_neg]
  rw [hgd, noiseLoss_taylor_eq hM]
  have hlin : ∑ j : Fin (n + 1), g j * (-(α * g j)) = -α * ∑ j : Fin (n + 1), g j ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hcs : ∀ i : Fin M,
      (∑ j : Fin (n + 1), (-(α * g j)) * X i j) ^ 2 ≤
        α ^ 2 * (∑ j : Fin (n + 1), g j ^ 2) * (∑ j : Fin (n + 1), (X i j) ^ 2) := by
    intro i
    have h1 : ∑ j : Fin (n + 1), (-(α * g j)) * X i j =
        (-α) * ∑ j : Fin (n + 1), g j * X i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, mul_pow, neg_sq]
    have hbound := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (n + 1)))
      g (fun j ↦ X i j)
    calc α ^ 2 * (∑ j : Fin (n + 1), g j * X i j) ^ 2
        ≤ α ^ 2 * ((∑ j : Fin (n + 1), g j ^ 2) * (∑ j : Fin (n + 1), (X i j) ^ 2)) :=
            mul_le_mul_of_nonneg_left hbound (sq_nonneg α)
      _ = α ^ 2 * (∑ j : Fin (n + 1), g j ^ 2) * (∑ j : Fin (n + 1), (X i j) ^ 2) := by ring
  have hquad : (1 / (2 * (M : ℝ))) *
      ∑ i : Fin M, (∑ j : Fin (n + 1), (-(α * g j)) * X i j) ^ 2 ≤
      (α ^ 2 * noiseLossSmoothness X / 2) * ∑ j : Fin (n + 1), g j ^ 2 := by
    have hsum_le : ∑ i : Fin M, (∑ j : Fin (n + 1), (-(α * g j)) * X i j) ^ 2 ≤
        α ^ 2 * (∑ j : Fin (n + 1), g j ^ 2) *
          ∑ i : Fin M, ∑ j : Fin (n + 1), (X i j) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ hcs i
    have hc : 0 ≤ 1 / (2 * (M : ℝ)) := by positivity
    calc (1 / (2 * (M : ℝ))) *
          ∑ i : Fin M, (∑ j : Fin (n + 1), (-(α * g j)) * X i j) ^ 2
        ≤ (1 / (2 * (M : ℝ))) * (α ^ 2 * (∑ j : Fin (n + 1), g j ^ 2) *
            ∑ i : Fin M, ∑ j : Fin (n + 1), (X i j) ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_le hc
      _ = (α ^ 2 * noiseLossSmoothness X / 2) * ∑ j : Fin (n + 1), g j ^ 2 := by
            rw [noiseLossSmoothness]
            have hMne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
            field_simp [hMne]
  have hgnn : 0 ≤ ∑ j : Fin (n + 1), g j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hstep : α ^ 2 * noiseLossSmoothness X / 2 ≤ α / 2 := by
    have : α ^ 2 * noiseLossSmoothness X = α * (α * noiseLossSmoothness X) := by ring
    rw [this]
    have hmul : α * (α * noiseLossSmoothness X) ≤ α * 1 := mul_le_mul_of_nonneg_left hL hα
    linarith
  have hstep' : (α ^ 2 * noiseLossSmoothness X / 2) * ∑ j : Fin (n + 1), g j ^ 2 ≤
      (α / 2) * ∑ j : Fin (n + 1), g j ^ 2 :=
    mul_le_mul_of_nonneg_right hstep hgnn
  change noiseLoss X y θ + ∑ j : Fin (n + 1), g j * (-(α * g j)) +
      (1 / (2 * (M : ℝ))) * ∑ i : Fin M, (∑ j : Fin (n + 1), (-(α * g j)) * X i j) ^ 2 ≤
      noiseLoss X y θ - (α / 2) * ∑ j : Fin (n + 1), g j ^ 2
  rw [hlin]
  linarith

/-- Iterated gradient-descent trainer running `K` steps of `gdStep`. -/
@[expose] noncomputable def gdTrain {M n : ℕ} (X : Fin M → Fin (n + 1) → ℝ) (y : Fin M → ℝ)
    (α : ℝ) (θ₀ : Fin (n + 1) → ℝ) (K : ℕ) : Fin (n + 1) → ℝ :=
  (gdStep X y α)^[K] θ₀

/-- Loss is monotonically non-increasing along gradient-descent iterations when `0 ≤ α` and
`α * noiseLossSmoothness X ≤ 1`. -/
theorem gdTrain_loss_antitone {M n : ℕ} (hM : 1 ≤ M)
    (X : Fin M → Fin (n + 1) → ℝ) (y : Fin M → ℝ) (θ₀ : Fin (n + 1) → ℝ)
    {α : ℝ} (hα : 0 ≤ α) (hL : α * noiseLossSmoothness X ≤ 1) :
    Antitone (fun k ↦ noiseLoss X y (gdTrain X y α θ₀ k)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  simp only [gdTrain, Function.iterate_succ_apply']
  have hdec := noiseLoss_gdStep_le hM X y ((gdStep X y α)^[k] θ₀) hα hL
  have hnn : 0 ≤ (α / 2) * ∑ j : Fin (n + 1), (noiseLossGrad X y ((gdStep X y α)^[k] θ₀) j) ^ 2 :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- If `gdStopCond X y α ε θ` fails (`0 ≤ ε`, `0 < α`, `α * noiseLossSmoothness X ≤ 1`,
`1 ≤ M`), a single gradient-descent step strictly decreases `noiseLoss`. -/
theorem noiseLoss_gdStep_lt_of_not_gdStopCond {M n : ℕ} (hM : 1 ≤ M)
    (X : Fin M → Fin (n + 1) → ℝ) (y : Fin M → ℝ) (θ : Fin (n + 1) → ℝ)
    {α ε : ℝ} (hα : 0 < α) (hL : α * noiseLossSmoothness X ≤ 1) (hε : 0 ≤ ε)
    (hnot : ¬ gdStopCond X y α ε θ) :
    noiseLoss X y (gdStep X y α θ) < noiseLoss X y θ := by
  rw [gdStopCond_def, not_forall] at hnot
  obtain ⟨j₀, hj₀⟩ := hnot
  have hlt : ε < |α * noiseLossGrad X y θ j₀| := not_le.mp hj₀
  have hpos : 0 < |α * noiseLossGrad X y θ j₀| := hε.trans_lt hlt
  have hne : noiseLossGrad X y θ j₀ ≠ 0 := by
    intro h0
    simp [h0] at hpos
  have hsq_pos : 0 < (noiseLossGrad X y θ j₀) ^ 2 := sq_pos_of_ne_zero hne
  have hsum_pos : 0 < ∑ j : Fin (n + 1), (noiseLossGrad X y θ j) ^ 2 :=
    lt_of_lt_of_le hsq_pos
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (noiseLossGrad X y θ j)) (Finset.mem_univ j₀))
  have hdec := noiseLoss_gdStep_le hM X y θ hα.le hL
  have hdrop : 0 < (α / 2) * ∑ j : Fin (n + 1), (noiseLossGrad X y θ j) ^ 2 :=
    mul_pos (half_pos hα) hsum_pos
  linarith

/-- **Finite-step termination of Algorithm 1 stopping rule**: for `1 ≤ M`, `0 < α`,
`α * noiseLossSmoothness X ≤ 1`, and any positive tolerance `0 < ε`, iterated gradient descent
`gdTrain` satisfies `gdStopCond` in finitely many steps. -/
theorem exists_gdStopCond_gdTrain {M n : ℕ} (hM : 1 ≤ M)
    (X : Fin M → Fin (n + 1) → ℝ) (y : Fin M → ℝ) (θ₀ : Fin (n + 1) → ℝ)
    {α ε : ℝ} (hα : 0 < α) (hL : α * noiseLossSmoothness X ≤ 1) (hε : 0 < ε) :
    ∃ k : ℕ, gdStopCond X y α ε (gdTrain X y α θ₀ k) := by
  by_contra hnone
  push Not at hnone
  have hstep : ∀ k : ℕ,
      noiseLoss X y (gdTrain X y α θ₀ (k + 1)) ≤
        noiseLoss X y (gdTrain X y α θ₀ k) - ε ^ 2 / (2 * α) := by
    intro k
    obtain ⟨j₀, hj₀⟩ := not_forall.mp ((gdStopCond_def X y α ε _).not.mp (hnone k))
    have hlt : ε < |α * noiseLossGrad X y (gdTrain X y α θ₀ k) j₀| := not_le.mp hj₀
    have hsq : ε ^ 2 < α ^ 2 * (noiseLossGrad X y (gdTrain X y α θ₀ k) j₀) ^ 2 := by
      have hpow : ε ^ 2 < |α * noiseLossGrad X y (gdTrain X y α θ₀ k) j₀| ^ 2 :=
        sq_lt_sq' (by linarith) hlt
      simpa only [sq_abs, mul_pow] using hpow
    have hsum_gt : ε ^ 2 <
        α ^ 2 * ∑ j : Fin (n + 1), (noiseLossGrad X y (gdTrain X y α θ₀ k) j) ^ 2 :=
      hsq.trans_le (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ j₀)) (sq_nonneg α))
    have hdrop : ε ^ 2 / (2 * α) ≤
        (α / 2) * ∑ j : Fin (n + 1), (noiseLossGrad X y (gdTrain X y α θ₀ k) j) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hmul : (α / 2) * (∑ j : Fin (n + 1), (noiseLossGrad X y (gdTrain X y α θ₀ k) j) ^ 2) *
          (2 * α) =
          α ^ 2 * ∑ j : Fin (n + 1), (noiseLossGrad X y (gdTrain X y α θ₀ k) j) ^ 2 := by
        ring
      linarith
    have hdec := noiseLoss_gdStep_le hM X y (gdTrain X y α θ₀ k) hα.le hL
    have hsucc : gdTrain X y α θ₀ (k + 1) = gdStep X y α (gdTrain X y α θ₀ k) := by
      simp only [gdTrain, Function.iterate_succ_apply']
    rw [hsucc]
    linarith
  have hind : ∀ k : ℕ,
      noiseLoss X y (gdTrain X y α θ₀ k) ≤
        noiseLoss X y θ₀ - (k : ℝ) * (ε ^ 2 / (2 * α)) := by
    intro k
    induction k with
    | zero => simp [gdTrain]
    | succ k ih =>
      have hk := hstep k
      push_cast
      linarith
  have hrate : 0 < ε ^ 2 / (2 * α) := by positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (noiseLoss X y θ₀ / (ε ^ 2 / (2 * α)))
  have hneg : noiseLoss X y (gdTrain X y α θ₀ K) < 0 := by
    have h1 := hind K
    have h2 : noiseLoss X y θ₀ < (K : ℝ) * (ε ^ 2 / (2 * α)) :=
      (div_lt_iff₀ hrate).mp hK
    linarith
  exact absurd (noiseLoss_nonneg X y (gdTrain X y α θ₀ K)) (not_le.mpr hneg)

end GradientDescent

/-! ### 3. Algorithm 1 End-to-End Pipeline and Error Metrics -/

section Algorithm1

/-- Extract the `n` smallest eigenvalues `(λ₁, ..., λₙ)` of `bdiagCov (sliceCovTensor 𝒜)` in
ascending order using `Matrix.IsHermitian.eigenvaluesInc`. -/
@[expose] noncomputable def extractSmallestEigenvalues {d s n : ℕ}
    (hn : n ≤ Fintype.card (Fin d × Fin 3))
    (𝒜 : Fin 3 → Matrix (Fin d) (Fin s) ℝ) : Fin n → ℝ :=
  fun i ↦ (bdiagCov_isHermitian (sliceCovTensor_isHermitian 𝒜)).eigenvaluesInc (Fin.castLE hn i)

/-- Extracted eigenvalues are sorted in nondecreasing order. -/
theorem extractSmallestEigenvalues_monotone {d s n : ℕ}
    (hn : n ≤ Fintype.card (Fin d × Fin 3))
    (𝒜 : Fin 3 → Matrix (Fin d) (Fin s) ℝ) :
    Monotone (extractSmallestEigenvalues hn 𝒜) := by
  intro i j hij
  exact (bdiagCov_isHermitian (sliceCovTensor_isHermitian 𝒜)).eigenvaluesInc_mono hij

/-- Every extracted eigenvalue of `bdiagCov (sliceCovTensor 𝒜)` is nonnegative. -/
theorem extractSmallestEigenvalues_nonneg {d s n : ℕ}
    (hn : n ≤ Fintype.card (Fin d × Fin 3))
    (𝒜 : Fin 3 → Matrix (Fin d) (Fin s) ℝ) (i : Fin n) :
    0 ≤ extractSmallestEigenvalues hn 𝒜 i :=
  (bdiagCov_sliceCovTensor_posSemidef 𝒜).eigenvaluesInc_nonneg (Fin.castLE hn i)

/-- End-to-end eigenvalue-regression noise estimator: extract `M₁ × M₁ × 3` patch tensors from
`M` training color images and a test image, form `bdiag(B)` and extract its `n` smallest
eigenvalues, train regression weights `(θ₀, ..., θₙ)` via `K` steps of gradient descent, and
evaluate the estimated noise variance `θ₀ + θ₁ λ₁ + ... + θₙ λₙ`. -/
@[expose] noncomputable def algo1EstimateVariance {n₁ n₂ M₁ M n : ℕ}
    (h₁ : M₁ ≤ n₁) (h₂ : M₁ ≤ n₂) (hn : n ≤ Fintype.card (Fin (M₁ * M₁) × Fin 3))
    (trainImgs : Fin M → Fin 3 → Matrix (Fin n₁) (Fin n₂) ℝ)
    (trainTargets : Fin M → ℝ)
    (testImg : Fin 3 → Matrix (Fin n₁) (Fin n₂) ℝ)
    (α : ℝ) (θInit : Fin (n + 1) → ℝ) (K : ℕ) : (Fin (n + 1) → ℝ) × ℝ :=
  let trainX : Fin M → Fin (n + 1) → ℝ := fun i ↦
    featureVec (extractSmallestEigenvalues hn (extractPatchTensor h₁ h₂ (trainImgs i)))
  let θLearned := gdTrain trainX trainTargets α θInit K
  let testX := featureVec (extractSmallestEigenvalues hn (extractPatchTensor h₁ h₂ testImg))
  (θLearned, noiseModelPredict θLearned testX)

private lemma trace_patchSampleCov_le_of_mem_Icc {d s : ℕ} (hs : 1 ≤ s)
    (Y : Matrix (Fin d) (Fin s) ℝ) (hY : ∀ k i, 0 ≤ Y k i ∧ Y k i ≤ 1) :
    (patchSampleCov Y).trace ≤ (d : ℝ) := by
  have hspos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hmean : ∀ k : Fin d,
      0 ≤ TauCeti.finiteMean ℝ (Y k) ∧ TauCeti.finiteMean ℝ (Y k) ≤ 1 := by
    intro k
    rw [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul]
    have hsum_nn : 0 ≤ ∑ i : Fin s, Y k i := Finset.sum_nonneg fun i _ ↦ (hY k i).1
    have hsum_le : ∑ i : Fin s, Y k i ≤ (s : ℝ) := by
      calc ∑ i : Fin s, Y k i ≤ ∑ _i : Fin s, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ (hY k i).2
        _ = (s : ℝ) := by simp
    refine ⟨mul_nonneg (by positivity) hsum_nn, ?_⟩
    calc (s : ℝ)⁻¹ * ∑ i : Fin s, Y k i ≤ (s : ℝ)⁻¹ * (s : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 1 := inv_mul_cancel₀ hspos.ne'
  have hsq_le : ∀ k i, (centerPatches Y k i) ^ 2 ≤ 1 := by
    intro k i
    rw [centerPatches_apply]
    have habs : |Y k i - TauCeti.finiteMean ℝ (Y k)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(hY k i).1, (hmean k).2], by linarith [(hY k i).2, (hmean k).1]⟩
    have ⟨h1, h2⟩ := abs_le.mp habs
    nlinarith
  have htr : (patchSampleCov Y).trace =
      (1 / (s : ℝ)) * ∑ k : Fin d, ∑ i : Fin s, (centerPatches Y k i) ^ 2 := by
    rw [patchSampleCov_eq_sampleCovariance]
    simpa only [RCLike.re_to_real, Real.norm_eq_abs, sq_abs, Fintype.card_fin] using
      Matrix.re_trace_sampleCovariance (centerPatches Y)
  rw [htr]
  have hsum_bound : ∑ k : Fin d, ∑ i : Fin s, (centerPatches Y k i) ^ 2 ≤ (d : ℝ) * (s : ℝ) := by
    calc ∑ k : Fin d, ∑ i : Fin s, (centerPatches Y k i) ^ 2
        ≤ ∑ _k : Fin d, ∑ _i : Fin s, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ hsq_le k i
      _ = (d : ℝ) * (s : ℝ) := by simp
  calc (1 / (s : ℝ)) * ∑ k : Fin d, ∑ i : Fin s, (centerPatches Y k i) ^ 2
      ≤ (1 / (s : ℝ)) * ((d : ℝ) * (s : ℝ)) := mul_le_mul_of_nonneg_left hsum_bound (by positivity)
    _ = (d : ℝ) := by field_simp [hspos.ne']

private lemma bdiagCov_trace_eq {m : ℕ} (ℬ : Fin 3 → Matrix (Fin m) (Fin m) ℝ) :
    (bdiagCov ℬ).trace = (ℬ 2).trace + (ℬ 0).trace + (ℬ 1).trace := by
  have hblk : (bdiagCov ℬ).trace =
      ∑ k : Fin 3, (Matrix.tFold (shiftedCovUnfold ℬ) k).trace := by
    rw [bdiagCov_def, Matrix.trace]
    simp only [Matrix.diag_apply, Fintype.sum_prod_type_right, Matrix.blockDiagonal_apply_eq]
    rfl
  rw [hblk, Fin.sum_univ_three]
  obtain ⟨h0, h1, h2⟩ := shiftedCovUnfold_block_eq ℬ
  rw [h0, h1, h2]

private lemma featureVec_sq_sum_le_of_trace {d s n : ℕ}
    (hn : n ≤ Fintype.card (Fin d × Fin 3)) (𝒜 : Fin 3 → Matrix (Fin d) (Fin s) ℝ)
    {C : ℝ} (hC : (bdiagCov (sliceCovTensor 𝒜)).trace ≤ C) :
    ∑ j : Fin (n + 1), (featureVec (extractSmallestEigenvalues hn 𝒜) j) ^ 2 ≤
      1 + (n : ℝ) * C ^ 2 := by
  have hCnn : 0 ≤ C := (bdiagCov_sliceCovTensor_posSemidef 𝒜).trace_nonneg.trans hC
  have hBD := bdiagCov_isHermitian (sliceCovTensor_isHermitian 𝒜)
  have hle_tr : ∀ j : Fin n, extractSmallestEigenvalues hn 𝒜 j ≤ C := by
    intro j
    have h1 : extractSmallestEigenvalues hn 𝒜 j =
        hBD.eigenvalues ((Fintype.equivOfCardEq (Fintype.card_fin _))
          (Fin.castLE hn j).rev) := by
      simp only [extractSmallestEigenvalues, Matrix.IsHermitian.eigenvaluesInc_def,
        Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]
    rw [h1]
    set idx : Fin d × Fin 3 :=
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d × Fin 3))))
        (Fin.castLE hn j).rev
    have heig_le : hBD.eigenvalues idx ≤ ∑ idx' : Fin d × Fin 3, hBD.eigenvalues idx' :=
      Finset.single_le_sum
        (fun idx' _ ↦ (bdiagCov_sliceCovTensor_posSemidef 𝒜).eigenvalues_nonneg idx')
        (Finset.mem_univ idx)
    have htr_sum : ∑ idx' : Fin d × Fin 3, hBD.eigenvalues idx' =
        (bdiagCov (sliceCovTensor 𝒜)).trace := by
      simpa using hBD.trace_eq_sum_eigenvalues.symm
    rw [htr_sum] at heig_le
    exact heig_le.trans hC
  have hsq_j : ∀ j : Fin n, (extractSmallestEigenvalues hn 𝒜 j) ^ 2 ≤ C ^ 2 := by
    intro j
    have hnn := extractSmallestEigenvalues_nonneg hn 𝒜 j
    exact sq_le_sq' (by linarith) (hle_tr j)
  rw [Fin.sum_univ_succ]
  simp only [featureVec_zero, one_pow, featureVec_succ]
  have hsum_le : ∑ j : Fin n, (extractSmallestEigenvalues hn 𝒜 j) ^ 2 ≤ (n : ℝ) * C ^ 2 := by
    calc ∑ j : Fin n, (extractSmallestEigenvalues hn 𝒜 j) ^ 2
        ≤ ∑ _j : Fin n, C ^ 2 := Finset.sum_le_sum fun j _ ↦ hsq_j j
      _ = (n : ℝ) * C ^ 2 := by simp
  linarith

/-- Concrete non-vacuous instantiation of `algo1EstimateVariance` on non-constant `4 × 4 × 3`
color images (`M₁ = 2`, `M = 2`, `n = 4`) with positive step size `α = 1 / 600` (`0 < α`,
`α * noiseLossSmoothness trainX ≤ 1`), proving strict step-1 loss decrease, monotone loss decay,
and strictly positive predicted noise variance. -/
theorem algo1_concrete_witness :
    ∃ (trainImgs : Fin 2 → Fin 3 → Matrix (Fin 4) (Fin 4) ℝ)
      (trainTargets : Fin 2 → ℝ) (testImg : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ)
      (α : ℝ),
      let h₁ : 2 ≤ 4 := by decide
      let h₂ : 2 ≤ 4 := by decide
      let hn : 4 ≤ Fintype.card (Fin (2 * 2) × Fin 3) := by decide
      let trainX : Fin 2 → Fin 5 → ℝ := fun i ↦
        featureVec (extractSmallestEigenvalues hn (extractPatchTensor h₁ h₂ (trainImgs i)))
      0 < α ∧ α * noiseLossSmoothness trainX ≤ 1 ∧
      (∀ i j, 0 ≤ extractSmallestEigenvalues hn (extractPatchTensor h₁ h₂ (trainImgs i)) j) ∧
      noiseLoss trainX trainTargets (gdTrain trainX trainTargets α 0 1) <
        noiseLoss trainX trainTargets 0 ∧
      Antitone (fun k ↦ noiseLoss trainX trainTargets (gdTrain trainX trainTargets α 0 k)) ∧
      0 < (algo1EstimateVariance h₁ h₂ hn trainImgs trainTargets testImg α 0 1).2 := by
  let img0 : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun ch ↦ Matrix.of fun i j ↦ if (i.val + j.val + ch.val) % 2 = 0 then 1 else 0
  let img1 : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun ch ↦ Matrix.of fun i j ↦ if i.val = (j.val + ch.val) % 4 then 1 else 0
  let trainImgs : Fin 2 → Fin 3 → Matrix (Fin 4) (Fin 4) ℝ := ![img0, img1]
  let trainTargets : Fin 2 → ℝ := ![5, 10]
  let α : ℝ := 1 / 600
  have h₁ : 2 ≤ 4 := by decide
  have h₂ : 2 ≤ 4 := by decide
  have hn : 4 ≤ Fintype.card (Fin (2 * 2) × Fin 3) := by decide
  let trainX : Fin 2 → Fin 5 → ℝ := fun i ↦
    featureVec (extractSmallestEigenvalues hn (extractPatchTensor h₁ h₂ (trainImgs i)))
  have hα : 0 < α := by dsimp [α]; norm_num
  have himg_bounds : ∀ i ch k p,
      0 ≤ extractPatchTensor h₁ h₂ (trainImgs i) ch k p ∧
        extractPatchTensor h₁ h₂ (trainImgs i) ch k p ≤ 1 := by
    intro i ch k p
    obtain ⟨r, c, hrw⟩ := exists_eq_extractPatchTensor h₁ h₂ (trainImgs i) ch k p
    rw [hrw]
    fin_cases i <;> dsimp [trainImgs, img0, img1] <;> split_ifs <;> norm_num
  have hs : 1 ≤ patchCount 4 4 2 := by decide
  have hrow_sum : ∀ i : Fin 2, ∑ j : Fin 5, (trainX i j) ^ 2 ≤ 577 := by
    intro i
    have htr_slice : ∀ ch : Fin 3,
        (sliceCovTensor (extractPatchTensor h₁ h₂ (trainImgs i)) ch).trace ≤ 4 := by
      intro ch
      rw [sliceCovTensor_apply]
      simpa using trace_patchSampleCov_le_of_mem_Icc hs _ (himg_bounds i ch)
    have htr_bdiag :
        (bdiagCov (sliceCovTensor (extractPatchTensor h₁ h₂ (trainImgs i)))).trace ≤ 12 := by
      rw [bdiagCov_trace_eq]
      linarith [htr_slice 2, htr_slice 0, htr_slice 1]
    have hbd := featureVec_sq_sum_le_of_trace hn _ htr_bdiag
    norm_num at hbd
    exact hbd
  have hL_le : noiseLossSmoothness trainX ≤ 577 := by
    rw [noiseLossSmoothness]
    have hsum : ∑ i : Fin 2, ∑ j : Fin 5, (trainX i j) ^ 2 ≤ 2 * 577 := by
      calc ∑ i : Fin 2, ∑ j : Fin 5, (trainX i j) ^ 2
          ≤ ∑ _i : Fin 2, (577 : ℝ) := Finset.sum_le_sum fun i _ ↦ hrow_sum i
        _ = 2 * 577 := by norm_num
    linarith
  have hL : α * noiseLossSmoothness trainX ≤ 1 := by
    have hmul : α * noiseLossSmoothness trainX ≤ (1 / 600 : ℝ) * 577 :=
      mul_le_mul_of_nonneg_left hL_le hα.le
    exact hmul.trans (by norm_num)
  have hgrad0 : noiseLossGrad trainX trainTargets 0 0 = -15 / 2 := by
    rw [noiseLossGrad_def]
    simp only [noiseModelPredict_def, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_sub,
      trainX, featureVec_zero, mul_one, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, trainTargets]
    norm_num
  have hnot_stop : ¬ gdStopCond trainX trainTargets α 0 0 := by
    rw [gdStopCond_def, not_forall]
    refine ⟨0, ?_⟩
    rw [hgrad0]
    dsimp [α]
    norm_num
  have hdec1 : noiseLoss trainX trainTargets (gdTrain trainX trainTargets α 0 1) <
      noiseLoss trainX trainTargets 0 := by
    simpa [gdTrain] using noiseLoss_gdStep_lt_of_not_gdStopCond (by decide) trainX trainTargets 0
      hα hL le_rfl hnot_stop
  have hX_nn : ∀ i : Fin 2, ∀ j : Fin 5, 0 ≤ trainX i j := by
    intro i j
    refine Fin.cases ?_ ?_ j
    · simp [trainX]
    · intro k
      simpa [trainX] using extractSmallestEigenvalues_nonneg hn _ k
  have hθ_nn : ∀ j : Fin 5, 0 ≤ gdTrain trainX trainTargets α 0 1 j := by
    intro j
    simp only [gdTrain, Function.iterate_one, gdStep_def, Pi.zero_apply, zero_sub,
      noiseLossGrad_def, noiseModelPredict_def, zero_mul, Finset.sum_const_zero]
    have hsum_le : ∑ i : Fin 2, (-trainTargets i) * trainX i j ≤ 0 := by
      refine Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg ?_ (hX_nn i j)
      fin_cases i <;> dsimp [trainTargets] <;> norm_num
    have hgrad_le : (1 / ((2 : ℕ) : ℝ)) * ∑ i : Fin 2, (-trainTargets i) * trainX i j ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) hsum_le
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hα.le hgrad_le)
  have hθ0 : 0 < gdTrain trainX trainTargets α 0 1 0 := by
    simp only [gdTrain, Function.iterate_one, gdStep_def, Pi.zero_apply, zero_sub, hgrad0]
    dsimp [α]
    norm_num
  have hpred_pos :
      0 < (algo1EstimateVariance h₁ h₂ hn trainImgs trainTargets img0 α 0 1).2 := by
    dsimp only [algo1EstimateVariance]
    rw [noiseModelPredict_def, Fin.sum_univ_succ, featureVec_zero, mul_one]
    have htail_nn : 0 ≤ ∑ j : Fin 4,
        gdTrain trainX trainTargets α 0 1 j.succ *
          featureVec (extractSmallestEigenvalues hn (extractPatchTensor h₁ h₂ img0)) j.succ := by
      refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (hθ_nn j.succ) ?_
      simpa only [featureVec_succ] using extractSmallestEigenvalues_nonneg hn _ j
    linarith
  refine ⟨trainImgs, trainTargets, img0, α, hα, hL,
    fun i j ↦ extractSmallestEigenvalues_nonneg _ _ j, hdec1,
    gdTrain_loss_antitone (by decide) _ _ _ hα.le hL, hpred_pos⟩

end Algorithm1

/-! ### 4. Accuracy Metrics: RMSE and MAE (Eqs. M28–M29) -/

section AccuracyMetrics

/-- Equivalence between `NumericalAnalysis.rootMeanSquareError` and `ProbabilityTheory.sampleRMSE`
on `Finset.univ` (`Eq. \ref{M28}`). -/
theorem rootMeanSquareError_eq_sampleRMSE {ι : Type*} [Fintype ι] (est ref : ι → ℝ) :
    NumericalAnalysis.rootMeanSquareError est ref =
      PaperLib.Statistics.sampleRMSE Finset.univ (fun i ↦ est i - ref i) := by
  rw [NumericalAnalysis.rootMeanSquareError_def, PaperLib.Statistics.sampleRMSE_apply,
    Finset.card_univ]

/-- Cauchy–Schwarz ordering `MAE ≤ RMSE` (`Eqs. \ref{M28}`–`\ref{M29}`) directly on the canonical
`PaperLib` carriers `ProbabilityTheory.sampleMAE` and `NumericalAnalysis.rootMeanSquareError`. -/
theorem sampleMAE_le_rootMeanSquareError {ι : Type*} [Fintype ι] (est ref : ι → ℝ) :
    ProbabilityTheory.sampleMAE est ref ≤ NumericalAnalysis.rootMeanSquareError est ref := by
  rw [rootMeanSquareError_eq_sampleRMSE]
  exact ProbabilityTheory.sampleMAE_le_sampleRMSE est ref

/-- Summary characterization of `RMSE` and `MAE` on `N ≥ 1` test samples
(`Eqs. \ref{M28}`–`\ref{M29}`): nonnegativity, `MAE ≤ RMSE`, exact vanishing iff `est = ref`, and
agreement of `Statistics.sampleMAEOn Finset.univ` with `ProbabilityTheory.sampleMAE`. -/
theorem errorMetrics_fin_char {N : ℕ} (hN : 1 ≤ N) (est ref : Fin N → ℝ) :
    0 ≤ ProbabilityTheory.sampleMAE est ref ∧
    0 ≤ NumericalAnalysis.rootMeanSquareError est ref ∧
    ProbabilityTheory.sampleMAE est ref ≤ NumericalAnalysis.rootMeanSquareError est ref ∧
    (NumericalAnalysis.rootMeanSquareError est ref = 0 ↔ est = ref) ∧
    (ProbabilityTheory.sampleMAE est ref = 0 ↔ est = ref) ∧
    PaperLib.Statistics.sampleMAEOn Finset.univ est ref =
      ProbabilityTheory.sampleMAE est ref := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact ⟨ProbabilityTheory.sampleMAE_nonneg est ref,
    NumericalAnalysis.rootMeanSquareError_nonneg est ref,
    sampleMAE_le_rootMeanSquareError est ref,
    NumericalAnalysis.rootMeanSquareError_eq_zero_iff est ref,
    ProbabilityTheory.sampleMAE_eq_zero_iff est ref,
    PaperLib.Statistics.sampleMAEOn_univ_eq_sampleMAE est ref⟩

/-- Concrete non-vacuous evaluation of `ProbabilityTheory.sampleMAE` and
`NumericalAnalysis.rootMeanSquareError` exhibiting strict separation `0 < MAE < RMSE`. -/
theorem errorMetrics_concrete_witness :
    let est : Fin 2 → ℝ := ![1, 3]
    let ref : Fin 2 → ℝ := ![1, 1]
    ProbabilityTheory.sampleMAE est ref = 1 ∧
      NumericalAnalysis.rootMeanSquareError est ref = Real.sqrt 2 ∧
      0 < ProbabilityTheory.sampleMAE est ref ∧
      ProbabilityTheory.sampleMAE est ref < NumericalAnalysis.rootMeanSquareError est ref := by
  let est : Fin 2 → ℝ := ![1, 3]
  let ref : Fin 2 → ℝ := ![1, 1]
  have hmae : ProbabilityTheory.sampleMAE est ref = 1 := by
    rw [ProbabilityTheory.sampleMAE_def, Fin.sum_univ_two, Fintype.card_fin]
    simp [est, ref]
    norm_num
  have hrmse : NumericalAnalysis.rootMeanSquareError est ref = Real.sqrt 2 := by
    rw [NumericalAnalysis.rootMeanSquareError_def, Fin.sum_univ_two, Fintype.card_fin]
    simp [est, ref]
    norm_num
  have h1lt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  exact ⟨hmae, hrmse, by linarith, by rw [hmae, hrmse]; exact h1lt⟩

end AccuracyMetrics

end Papers.arxiv_2507_20515
