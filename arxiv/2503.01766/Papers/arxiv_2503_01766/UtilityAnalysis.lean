module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentio Iverson, Gautam Kamath, Argyris
   Mouzakis, "Optimal Differentially Private Sampling of Unbounded Gaussians", arXiv:2503.01766
   (v1), https://arxiv.org/abs/2503.01766v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_01766.ConcentrationFacts
public import Papers.arxiv_2503_01766.DivergenceAndPrivacy
public import Papers.arxiv_2503_01766.EstimatorDefs
public import Papers.arxiv_2503_01766.GaussianStability
public import Papers.arxiv_2503_01766.LinearAlgebra

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Utility Analysis of the Unbounded Gaussian Sampler (Section 4.2)

Formalization of Section 4.2 of *Optimal Differentially Private Sampling of Unbounded Gaussians*
(`arXiv:2503.01766v1`) under standard Lean axioms: concentration events ($E_1$,
$E_1^{\mathrm{strong}}$, $E_2$, $E_3$, $E$, $E_{\mathrm{strong}}$), deterministic collapse of
`StableCov` and `StableMean`, concentration bounds (Lemmas 4.4–4.5), high-probability uniform
collapse (Lemmas 4.6–4.7), and the main TV utility guarantee (Theorem 4.8).

## Main declarations

- Events: `utilityEventE1`, `utilityEventE1Strong`, `utilityEventE2`, `utilityEventE3`,
  `utilityEventE`, `utilityEventEStrong`.
- Deterministic collapse & counterexample: `largestGoodSubset_eq_univ_of_forall_le`,
  `stableCov_uniform_of_events`, `stable_mean_uti_event_counterexample`,
  `stableMean_uniform_of_events_strong`.
- Concentration (Lemmas 4.4–4.5): `gaussianDatasetMeasure`, `c_uti_cov`, `prob_utilityEventE1_ge`,
  `prob_utilityEventE1Strong_ge`, `prob_utilityEventE2_ge`, `prob_utilityEventE3_ge`.
- Collapse & Theorem 4.8: `stable_cov_uti`, `stable_mean_uti`, `idealSphericalRelease`,
  `measurable_unboundedGaussianSampler`, `uti_guarantee`.

## Source correspondence & errata

- `sampling_algo.tex` (Section 4.2, `arXiv:2503.01766v1`):
  Lemmas 4.4–4.7 (lines 125–218) and Theorem 4.8 (lines 224–229).
- In Lemma 4.7 (`sampling_algo.tex`, lines 191–218, `arXiv:2503.01766v1`), $E = E_1 \cap E_2 \cap
  E_3$ yields $\|X_i - \mu\|_{\widehat{\Sigma}}^2 \le \frac{3}{4}\lambda_0$ rather than
  $\lambda_0 / 4$, allowing $\|X_i - X_j\|_{\widehat{\Sigma}}^2 = 3 \lambda_0 > \lambda_0$
  (`stable_mean_uti_event_counterexample`). Tightening $E_1$ to $E_1^{\mathrm{strong}}$ (radius
  $\lambda_0 / 12$, tripling the $\lambda_0$ threshold) restores `stable_mean_uti` and
  `uti_guarantee`.
-/

@[expose] public section
noncomputable section

open Matrix MeasureTheory ProbabilityTheory Real Set Metric TauCeti.Probability
open scoped BigOperators ENNReal NNReal MatrixOrder RealInnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2503_01766

/-! ### 1. Utility Events and Deterministic Estimator Collapse -/
section UtilityEvents

/-- Event $E_1$: every prefix sample satisfies $\|X_i - \mu\|_\Sigma^2 \le \lambda_0 / 4$. -/
def utilityEventE1 {n₁ n₂ d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) (S_cov : Matrix (Fin d) (Fin d) ℝ)
    (lam0 : ℝ) (X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin n₁, mahalanobisNormSq S_cov (meanSlice X i - μ) ≤ lam0 / 4
theorem utilityEventE1_def {n₁ n₂ d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (S_cov : Matrix (Fin d) (Fin d) ℝ) (lam0 : ℝ)
    (X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)) : utilityEventE1 μ S_cov lam0 X ↔
    ∀ i : Fin n₁, mahalanobisNormSq S_cov (meanSlice X i - μ) ≤ lam0 / 4 := Iff.rfl

/-- Strengthened event $E_1^{\mathrm{strong}}$: $\|X_i - \mu\|_\Sigma^2 \le \lambda_0 / 12$. -/
def utilityEventE1Strong {n₁ n₂ d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (S_cov : Matrix (Fin d) (Fin d) ℝ) (lam0 : ℝ)
    (X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin n₁, mahalanobisNormSq S_cov (meanSlice X i - μ) ≤ lam0 / 12
theorem utilityEventE1Strong_def {n₁ n₂ d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (S_cov : Matrix (Fin d) (Fin d) ℝ) (lam0 : ℝ)
    (X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)) : utilityEventE1Strong μ S_cov lam0 X ↔
    ∀ i : Fin n₁, mahalanobisNormSq S_cov (meanSlice X i - μ) ≤ lam0 / 12 := Iff.rfl

/-- Event $E_2$: every paired difference $Y_i$ satisfies $\|Y_i\|_\Sigma^2 \le \lambda_0 / 4$. -/
def utilityEventE2 {n₁ n₂ d : ℕ} (S_cov : Matrix (Fin d) (Fin d) ℝ) (lam0 : ℝ)
    (X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin n₂, mahalanobisNormSq S_cov (pairedDataset (covSlice X) i) ≤ lam0 / 4
theorem utilityEventE2_def {n₁ n₂ d : ℕ} (S_cov : Matrix (Fin d) (Fin d) ℝ) (lam0 : ℝ)
    (X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)) : utilityEventE2 S_cov lam0 X ↔
    ∀ i : Fin n₂, mahalanobisNormSq S_cov (pairedDataset (covSlice X) i) ≤ lam0 / 4 := Iff.rfl

/-- Event $E_3$: $\widebar{\Sigma} \succ 0$ and
$\|\Sigma^{1/2} \widebar{\Sigma}^{-1} \Sigma^{1/2} - I\|_2 \le 2$. -/
def utilityEventE3 {n₁ n₂ d : ℕ} (S_cov : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)) : Prop :=
  let S_bar := empiricalSecondMoment (pairedDataset (covSlice X))
  S_bar.PosDef ∧ opNorm (S_cov.covSqrt * S_bar⁻¹ * S_cov.covSqrt - 1) ≤ 2
theorem utilityEventE3_def {n₁ n₂ d : ℕ} (S_cov : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)) : utilityEventE3 S_cov X ↔
    let S_bar := empiricalSecondMoment (pairedDataset (covSlice X))
    S_bar.PosDef ∧ opNorm (S_cov.covSqrt * S_bar⁻¹ * S_cov.covSqrt - 1) ≤ 2 := Iff.rfl

/-- Combined utility event $E = E_1 \cap E_2 \cap E_3$. -/
def utilityEventE {n₁ n₂ d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) (S_cov : Matrix (Fin d) (Fin d) ℝ)
    (lam0 : ℝ) (X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)) : Prop :=
  utilityEventE1 μ S_cov lam0 X ∧ utilityEventE2 S_cov lam0 X ∧ utilityEventE3 S_cov X
theorem utilityEventE_def {n₁ n₂ d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (S_cov : Matrix (Fin d) (Fin d) ℝ) (lam0 : ℝ)
    (X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)) : utilityEventE μ S_cov lam0 X ↔
    utilityEventE1 μ S_cov lam0 X ∧ utilityEventE2 S_cov lam0 X ∧
      utilityEventE3 S_cov X := Iff.rfl

/-- Strengthened combined event $E_{\mathrm{strong}} = E_1^{\mathrm{strong}} \cap E_2 \cap E_3$. -/
def utilityEventEStrong {n₁ n₂ d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (S_cov : Matrix (Fin d) (Fin d) ℝ) (lam0 : ℝ)
    (X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)) : Prop :=
  utilityEventE1Strong μ S_cov lam0 X ∧ utilityEventE2 S_cov lam0 X ∧ utilityEventE3 S_cov X
theorem utilityEventEStrong_def {n₁ n₂ d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (S_cov : Matrix (Fin d) (Fin d) ℝ) (lam0 : ℝ)
    (X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)) : utilityEventEStrong μ S_cov lam0 X ↔
    utilityEventE1Strong μ S_cov lam0 X ∧ utilityEventE2 S_cov lam0 X ∧
      utilityEventE3 S_cov X := Iff.rfl

/-- If `empiricalSecondMoment Y` is positive definite and every point satisfies
$\|Y_i\|_{A_{[m]}}^2 \le \lambda$, then `largestGoodSubset Y lam = Finset.univ`. -/
theorem largestGoodSubset_eq_univ_of_forall_le {m d : ℕ}
    (Y : Fin m → EuclideanSpace ℝ (Fin d)) {lam : ℝ}
    (hpd : (empiricalSecondMoment Y).PosDef)
    (hle : ∀ i : Fin m, mahalanobisNormSq (empiricalSecondMoment Y) (Y i) ≤ lam) :
    largestGoodSubset Y lam = Finset.univ := by
  have hstep : largestGoodSubsetStep Y lam Finset.univ = Finset.univ := by
    classical
    simp only [largestGoodSubsetStep_def, subsetSecondMoment_univ, hpd, ↓reduceIte]
    exact Finset.filter_true_of_mem fun i _ ↦ hle i
  rw [largestGoodSubset_def]; exact Function.IsFixedPt.iterate hstep m

private lemma dotProduct_self_eq_norm_sq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

private lemma mahalanobisNormSq_le_three_mul_of_opNorm_le_two {d : ℕ}
    {S_cov S_bar : Matrix (Fin d) (Fin d) ℝ} (hS : S_cov.PosDef) (hB : S_bar.PosDef)
    (hop : opNorm (S_cov.covSqrt * S_bar⁻¹ * S_cov.covSqrt - 1) ≤ 2)
    (v : EuclideanSpace ℝ (Fin d)) :
    mahalanobisNormSq S_bar v ≤ 3 * mahalanobisNormSq S_cov v := by
  let M := S_cov.covSqrt * S_bar⁻¹ * S_cov.covSqrt
  let w := S_cov.posDefInvSqrt.toEuclideanLin v
  have hMv : v.ofLp ⬝ᵥ (S_bar⁻¹ *ᵥ v.ofLp) = w.ofLp ⬝ᵥ (M *ᵥ w.ofLp) := by
    symm; change (S_cov.posDefInvSqrt *ᵥ v.ofLp) ⬝ᵥ (M *ᵥ (S_cov.posDefInvSqrt *ᵥ v.ofLp)) = _
    have h1 : (S_cov.posDefInvSqrt *ᵥ v.ofLp) ⬝ᵥ (M *ᵥ (S_cov.posDefInvSqrt *ᵥ v.ofLp)) =
        v.ofLp ⬝ᵥ ((S_cov.posDefInvSqrtᵀ * M * S_cov.posDefInvSqrt) *ᵥ v.ofLp) := by
      conv_rhs => rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
    rw [h1, hS.isSymm_posDefInvSqrt.eq]; congr 2
    simp only [M, ← Matrix.mul_assoc, hS.posDefInvSqrt_mul_covSqrt, Matrix.one_mul]
    simp only [Matrix.mul_assoc, hS.covSqrt_mul_posDefInvSqrt, Matrix.mul_one]
  have hquad : w.ofLp ⬝ᵥ ((M - 1) *ᵥ w.ofLp) ≤ 2 * ‖w‖ ^ 2 :=
    (le_abs_self _).trans ((abs_dotProduct_mulVec_le_opNorm_mul_norm_sq (M - 1) w).trans
      (mul_le_mul_of_nonneg_right hop (sq_nonneg ‖w‖)))
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_self_eq_norm_sq] at hquad
  rw [mahalanobisNormSq_eq_dotProduct_inv_mulVec hB, hMv, mahalanobisNormSq_def]
  change w.ofLp ⬝ᵥ (M *ᵥ w.ofLp) ≤ 3 * ‖w‖ ^ 2; linarith

private lemma min_inf'_score_eq_zero {m k : ℕ} {S : ℕ → Finset (Fin m)} (h0 : S 0 = Finset.univ) :
    min k ((Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
      fun ℓ ↦ m - (S ℓ).card + ℓ) = 0 :=
  Nat.eq_zero_of_le_zero ((min_le_right k _).trans
    ((Finset.inf'_le (f := fun ℓ ↦ m - (S ℓ).card + ℓ)
      (Finset.mem_range.mpr (Nat.zero_lt_succ k))).trans_eq (by simp [h0])))

/-- Deterministic collapse of `StableCov` on $E_2 \cap E_3$: uniform weights $w_i = 1 / n_2$,
$\widehat{\Sigma} = \widebar{\Sigma}$, and $\mathrm{Score}_1 = 0$. -/
theorem stableCov_uniform_of_events {n₁ n₂ d k : ℕ}
    {S_cov : Matrix (Fin d) (Fin d) ℝ} {lam0 : ℝ}
    {X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)}
    (hS : S_cov.PosDef) (hk : 0 < k) (hn₂ : 0 < n₂) (hlam0 : 0 ≤ lam0)
    (hE2 : utilityEventE2 S_cov lam0 X) (hE3 : utilityEventE3 S_cov X) :
    (∀ i : Fin n₂, stableCovWeightFromPaired (pairedDataset (covSlice X)) lam0 k i = (n₂ : ℝ)⁻¹) ∧
      stableCovEst (stableCov (covSlice X) lam0 k).1 =
        empiricalSecondMoment (pairedDataset (covSlice X)) ∧
      (stableCov (covSlice X) lam0 k).2 = 0 := by
  set Y := pairedDataset (covSlice X); rcases hE3 with ⟨hB, hop⟩
  have hsub_univ : ∀ ℓ : ℕ, stableCovSubset Y lam0 k ℓ = Finset.univ := fun ℓ ↦ by
    rw [stableCovSubset_def]; refine largestGoodSubset_eq_univ_of_forall_le Y hB fun i ↦ ?_
    have hexp : 1 ≤ Real.exp ((ℓ : ℝ) / (k : ℝ)) := Real.one_le_exp (by positivity)
    nlinarith [mahalanobisNormSq_le_three_mul_of_opNorm_le_two hS hB hop (Y i), hE2 i]
  have hw : ∀ i : Fin n₂, stableCovWeightFromPaired Y lam0 k i = (n₂ : ℝ)⁻¹ := fun i ↦ by
    rw [stableCovWeightFromPaired_def]
    have hcard : (Finset.Icc (k + 1) (2 * k)).card = k := by rw [Nat.card_Icc]; omega
    simp only [hsub_univ, Finset.mem_univ, ↓reduceIte, Finset.sum_const, hcard, nsmul_eq_mul,
      mul_one, mul_inv]
    rw [mul_comm ((k : ℝ)⁻¹), mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk.ne'), mul_one]
  have hest : stableCovEst (stableCov (covSlice X) lam0 k).1 = empiricalSecondMoment Y := by
    rw [stableCov_def, stableCovEst_def, empiricalSecondMoment_def]; ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, stableCovMatrixFromPaired_apply,
      Matrix.smul_apply, Matrix.sum_apply, vecOuter_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change Real.sqrt (stableCovWeightFromPaired Y lam0 k i) * (Y i).ofLp a *
        (Real.sqrt (stableCovWeightFromPaired Y lam0 k i) * (Y i).ofLp b) = _
    rw [hw i, show Real.sqrt (n₂ : ℝ)⁻¹ * (Y i).ofLp a * (Real.sqrt (n₂ : ℝ)⁻¹ * (Y i).ofLp b) =
        (Real.sqrt (n₂ : ℝ)⁻¹ * Real.sqrt (n₂ : ℝ)⁻¹) * ((Y i).ofLp a * (Y i).ofLp b) by ring,
      Real.mul_self_sqrt (by positivity)]
  exact ⟨hw, hest, min_inf'_score_eq_zero (hsub_univ 0)⟩

/-- **Counterexample for Lemma 4.7 (`sampling_algo.tex`, lines 191–218, `arXiv:2503.01766v1`)**:
on $d = 1, n_1 = 2, n_2 = 1, k = 4, \mu = 0, \Sigma = 1, \lambda_0 = 100, R = \{0, 1\}$, the
dataset $X = (5, -5, \sqrt{2/3}, 0)$ satisfies $E = E_1 \cap E_2 \cap E_3$, yet
$\widehat{\Sigma} = 1/3$ gives $\|X_0 - X_1\|_{\widehat{\Sigma}}^2 = 300 > 100 = \lambda_0$, so
`StableMean` has empty level-0 core and outputs $\mathrm{Score}_2 \ne 0$. -/
theorem stable_mean_uti_event_counterexample :
    ∃ (X : Fin (2 + 2 * 1) → EuclideanSpace ℝ (Fin 1)),
      let μ : EuclideanSpace ℝ (Fin 1) := 0; let S_cov : Matrix (Fin 1) (Fin 1) ℝ := 1
      let lam0 : ℝ := 100; let k : ℕ := 4
      let S_hat := stableCovEst (stableCov (covSlice X) lam0 k).1
      utilityEventE μ S_cov lam0 X ∧
        lam0 < mahalanobisNormSq S_hat (meanSlice X 0 - meanSlice X 1) ∧
        stableMeanSubset (meanSlice X) S_hat lam0 k Finset.univ 0 = ∅ ∧
        (stableMean (meanSlice X) S_hat lam0 k Finset.univ).2 ≠ 0 := by
  let vec1 : ℝ → EuclideanSpace ℝ (Fin 1) := fun r ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ r)
  let X : Fin (2 + 2 * 1) → EuclideanSpace ℝ (Fin 1) := fun i ↦
    match i.1 with | 0 => vec1 5 | 1 => vec1 (-5) | 2 => vec1 (Real.sqrt (2 / 3)) | _ => vec1 0
  refine ⟨X, ?_⟩; dsimp only
  have h1_maha : ∀ v : EuclideanSpace ℝ (Fin 1),
      mahalanobisNormSq (1 : Matrix (Fin 1) (Fin 1) ℝ) v = (v.ofLp 0) ^ 2 := fun v ↦ by
    rw [mahalanobisNormSq_eq_dotProduct_inv_mulVec Matrix.PosDef.one,
      Matrix.inv_eq_right_inv (Matrix.one_mul 1), Matrix.one_mulVec]; simp [dotProduct, sq]
  have hY0 : pairedDataset (covSlice X) 0 = vec1 (1 / Real.sqrt 3) := by
    ext a; fin_cases a
    simp only [pairedDataset_apply, covSlice_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    change (Real.sqrt 2)⁻¹ * (Real.sqrt (2 / 3) - 0) = 1 / Real.sqrt 3
    rw [sub_zero, Real.sqrt_div zero_le_two, one_div, ← mul_div_assoc,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num)), one_div]
  have hSbar : empiricalSecondMoment (pairedDataset (covSlice X)) =
      Matrix.diagonal (fun _ : Fin 1 ↦ (1 / 3 : ℝ)) := by
    ext a b; fin_cases a; fin_cases b
    simp only [empiricalSecondMoment_def, Matrix.smul_apply, Fin.sum_univ_one, hY0, vecOuter_apply,
      smul_eq_mul, Nat.cast_one, inv_one, one_mul, Matrix.diagonal_apply_eq]
    change (1 / Real.sqrt 3) * (1 / Real.sqrt 3) = 1 / 3
    rw [one_div, one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hSbar_pd : (empiricalSecondMoment (pairedDataset (covSlice X))).PosDef :=
    hSbar ▸ Matrix.PosDef.diagonal fun _ ↦ by norm_num
  have hSbar_inv : (empiricalSecondMoment (pairedDataset (covSlice X)))⁻¹ =
      Matrix.diagonal (fun _ : Fin 1 ↦ (3 : ℝ)) :=
    hSbar ▸ Matrix.inv_eq_right_inv (by ext a b; fin_cases a; fin_cases b; simp)
  have hE1 : utilityEventE1 (0 : EuclideanSpace ℝ (Fin 1)) 1 100 X := fun i ↦ by
    rw [sub_zero, h1_maha]; fin_cases i <;> norm_num [meanSlice_apply, X, vec1]
  have hE2 : utilityEventE2 (1 : Matrix (Fin 1) (Fin 1) ℝ) 100 X := fun i ↦ by
    rw [Subsingleton.elim i 0, hY0, h1_maha]; change (1 / Real.sqrt 3) ^ 2 ≤ 100 / 4
    rw [one_div, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hE3 : utilityEventE3 (1 : Matrix (Fin 1) (Fin 1) ℝ) X := by
    refine ⟨hSbar_pd, ?_⟩
    rw [((Matrix.PosSemidef.one.eq_covSqrt_iff Matrix.PosSemidef.one).mpr (Matrix.one_mul 1)).symm,
      Matrix.one_mul, Matrix.mul_one, hSbar_inv,
      show Matrix.diagonal (fun _ : Fin 1 ↦ (3 : ℝ)) - 1 = Matrix.diagonal fun _ ↦ (2 : ℝ) by
        ext a b; fin_cases a; fin_cases b; norm_num [Matrix.diagonal], opNorm_le_iff _ zero_le_two]
    intro x; rw [show (Matrix.diagonal (fun _ : Fin 1 ↦ (2 : ℝ))).toEuclideanLin x = (2 : ℝ) • x by
        ext a; fin_cases a; simp [Matrix.toLpLin_apply], norm_smul, Real.norm_of_nonneg zero_le_two]
  set S_hat := stableCovEst (stableCov (covSlice X) 100 4).1
  have hShat_eq := (stableCov_uniform_of_events (k := 4) Matrix.PosDef.one (by norm_num)
    (by norm_num) (by norm_num) hE2 hE3).2.1
  have hmaha_ne : ∀ i j : Fin 2, i ≠ j →
      mahalanobisNormSq S_hat (meanSlice X i - meanSlice X j) = 300 := fun i j hij ↦ by
    rw [show S_hat = empiricalSecondMoment (pairedDataset (covSlice X)) from hShat_eq,
      mahalanobisNormSq_eq_dotProduct_inv_mulVec hSbar_pd, hSbar_inv]
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    all_goals simp [dotProduct, Matrix.mulVec_diagonal, meanSlice_apply, X, vec1]; norm_num
  have hsub0 : stableMeanSubset (meanSlice X) S_hat 100 4 Finset.univ 0 = ∅ := by
    ext i; simp only [stableMeanSubset_def, mem_largestCore, Finset.notMem_empty, iff_false, not_le,
      Finset.card_univ, Fintype.card_fin, Nat.sub_zero, Nat.cast_zero, zero_div, Real.exp_zero,
      one_mul]
    suffices (mahalanobisRefNeighbors (meanSlice X) S_hat 100 Finset.univ i).card <
        (Finset.univ : Finset (Fin 2)).card by simpa using this
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,
      fun heq ↦ ?_⟩)
    have hmem : ∀ j : Fin 2, mahalanobisNormSq S_hat (meanSlice X i - meanSlice X j) ≤ 100 :=
      fun j ↦ ((mem_mahalanobisRefNeighbors _ _ _ _ _ _).mp (heq ▸ Finset.mem_univ j)).2
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · linarith [hmaha_ne 0 1 (by decide), hmem 1]
    · linarith [hmaha_ne 1 0 (by decide), hmem 0]
  have hscore_ne : (stableMean (meanSlice X) S_hat 100 4 Finset.univ).2 ≠ 0 := by
    rw [stableMean_def, stableMeanScore_def]; intro hzero
    rcases min_eq_iff.mp hzero with ⟨_, _⟩ | ⟨hinf0, _⟩
    · omega
    · have hpos : 0 < (Finset.range (4 + 1)).inf' Finset.nonempty_range_add_one
          fun ℓ ↦ 2 - (stableMeanSubset (meanSlice X) S_hat 100 4 Finset.univ ℓ).card + ℓ := by
        rw [Finset.lt_inf'_iff]; intro ℓ _; by_cases hℓ0 : ℓ = 0 <;> [simp [hℓ0, hsub0]; omega]
      omega
  exact ⟨⟨hE1, hE2, hE3⟩, by linarith [hmaha_ne 0 1 (by decide)], hsub0, hscore_ne⟩

/-- Deterministic collapse of `StableMean` on $E_{\mathrm{strong}}$: for any $R \subseteq [n_1]$,
uniform weights $v_i = 1 / n_1$, $\widehat{\mu} = \widebar{\mu}$, and $\mathrm{Score}_2 = 0$. -/
theorem stableMean_uniform_of_events_strong {n₁ n₂ d k : ℕ}
    {μ : EuclideanSpace ℝ (Fin d)} {S_cov : Matrix (Fin d) (Fin d) ℝ} {lam0 : ℝ}
    {X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)}
    (hS : S_cov.PosDef) (hk : 0 < k) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hlam0 : 0 ≤ lam0)
    (hE : utilityEventEStrong μ S_cov lam0 X) (R : Finset (Fin n₁)) :
    let S_hat := stableCovEst (stableCov (covSlice X) lam0 k).1
    let res := stableMean (meanSlice X) S_hat lam0 k R
    (∀ i : Fin n₁, res.1 i = (n₁ : ℝ)⁻¹) ∧
      weightedMean res.1 (meanSlice X) = empiricalMean (meanSlice X) ∧ res.2 = 0 := by
  intro S_hat res; rcases hE with ⟨hE1, hE2, hE3⟩
  have hShat_eq := (stableCov_uniform_of_events hS hk hn₂ hlam0 hE2 hE3).2.1
  have hrad : ∀ i : Fin n₁, mahalanobisNormSq S_hat (meanSlice X i - μ) ≤ lam0 / 4 := fun i ↦ by
    linarith [mahalanobisNormSq_le_three_mul_of_opNorm_le_two hS (hShat_eq ▸ hE3.1)
      (hShat_eq ▸ hE3.2) (meanSlice X i - μ), hE1 i]
  have hpair : ∀ i j : Fin n₁, mahalanobisNormSq S_hat (meanSlice X i - meanSlice X j) ≤ lam0 := by
    intro i j
    have htri : ‖S_hat.posDefInvSqrt.toEuclideanLin (meanSlice X i - meanSlice X j)‖ ≤
        2 * Real.sqrt (lam0 / 4) := by
      rw [show meanSlice X i - meanSlice X j = (meanSlice X i - μ) - (meanSlice X j - μ) by abel,
        map_sub]
      exact (norm_sub_le _ _).trans (by
        linarith [(Real.le_sqrt (norm_nonneg _) (by linarith)).mpr (hrad i),
          (Real.le_sqrt (norm_nonneg _) (by linarith)).mpr (hrad j)])
    rw [mahalanobisNormSq_def]
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (by linarith)]; ring)
  have hsub_univ : ∀ ℓ : ℕ, stableMeanSubset (meanSlice X) S_hat lam0 k R ℓ = Finset.univ := by
    intro ℓ; ext i; simp only [stableMeanSubset_def, mem_largestCore, Finset.mem_univ, iff_true]
    have hnbr : mahalanobisRefNeighbors (meanSlice X) S_hat
        (Real.exp ((ℓ : ℝ) / (k : ℝ)) * lam0) R i = R := by
      ext j; simp only [mem_mahalanobisRefNeighbors, and_iff_left_iff_imp]; intro _
      have hexp : 1 ≤ Real.exp ((ℓ : ℝ) / (k : ℝ)) := Real.one_le_exp (by positivity)
      exact (hpair i j).trans (by nlinarith)
    rw [hnbr]; exact Nat.sub_le R.card ℓ
  have hcnt : ∀ i : Fin n₁, stableMeanCount (meanSlice X) S_hat lam0 k R i = k := fun i ↦ by
    rw [stableMeanCount_def]; simp only [hsub_univ, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
      smul_eq_mul, mul_one, Nat.card_Icc]; omega
  have hZ : stableMeanNormConst (meanSlice X) S_hat lam0 k R = n₁ * k := by
    rw [stableMeanNormConst_def]; simp [hcnt]
  have hv : ∀ i : Fin n₁, res.1 i = (n₁ : ℝ)⁻¹ := fun i ↦ by
    have hnk_ne : n₁ * k ≠ 0 := Nat.mul_ne_zero hn₁.ne' hk.ne'
    change stableMeanWeight (meanSlice X) S_hat lam0 k R i = (n₁ : ℝ)⁻¹
    simp only [stableMeanWeight_def, hcnt i, hZ, hnk_ne, ↓reduceIte, Nat.cast_mul]
    rw [mul_comm (n₁ : ℝ) (k : ℝ), div_mul_eq_div_div, div_self (Nat.cast_ne_zero.mpr hk.ne'),
      one_div]
  refine ⟨hv, ?_, min_inf'_score_eq_zero (hsub_univ 0)⟩
  rw [weightedMean_def, empiricalMean_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hv i]

end UtilityEvents

/-! ### 2. Gaussian Dataset Law and Concentration Lemmas (Lemmas 4.5 and 4.6) -/
section ConcentrationLemmas

/-- Canonical i.i.d. Gaussian dataset law $\mathcal{N}(\mu, \Sigma)^{\otimes n}$ on
$(\mathbb{R}^d)^n$. -/
def gaussianDatasetMeasure (n d : ℕ) (μ : EuclideanSpace ℝ (Fin d))
    (S_cov : Matrix (Fin d) (Fin d) ℝ) : Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun _ : Fin n ↦ multivariateGaussian μ S_cov
theorem gaussianDatasetMeasure_def (n d : ℕ) (μ : EuclideanSpace ℝ (Fin d))
    (S_cov : Matrix (Fin d) (Fin d) ℝ) : gaussianDatasetMeasure n d μ S_cov =
    Measure.pi fun _ : Fin n ↦ multivariateGaussian μ S_cov := rfl

private lemma isProbabilityMeasure_gaussianDatasetMeasure (n d : ℕ)
    (μ : EuclideanSpace ℝ (Fin d)) (S_cov : Matrix (Fin d) (Fin d) ℝ) :
    IsProbabilityMeasure (gaussianDatasetMeasure n d μ S_cov) := by
  rw [gaussianDatasetMeasure_def]; infer_instance

private lemma measurable_meanSlice {n₁ n₂ d : ℕ} :
    Measurable fun X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d) ↦ meanSlice X :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (⟨i.1, by omega⟩ : Fin (n₁ + 2 * n₂))

private lemma measurable_pairedDataset_covSlice {n₁ n₂ d : ℕ} :
    Measurable fun X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d) ↦
      pairedDataset (covSlice X) :=
  Measurable.of_eval fun _ ↦ by simp only [pairedDataset_apply, covSlice_apply]; fun_prop

private lemma hasLaw_whiten_sub_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    {μ : EuclideanSpace ℝ (Fin d)} {S_cov : Matrix (Fin d) (Fin d) ℝ}
    (hS : S_cov.PosDef) (hX : HasLaw X (multivariateGaussian μ S_cov) P) :
    HasLaw (fun ω ↦ S_cov.posDefInvSqrt.toEuclideanLin (X ω - μ))
      (multivariateGaussian 0 1) P := by
  have haff := map_affine_multivariateGaussian μ hS.posSemidef S_cov.posDefInvSqrt
    (-S_cov.posDefInvSqrt.toEuclideanLin μ)
  rw [add_neg_cancel, hS.isSymm_posDefInvSqrt.eq,
    posDefInvSqrt_mul_self_mul_posDefInvSqrt hS] at haff
  let L : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ S_cov.posDefInvSqrt.toEuclideanLin (x - μ)
  have hL : L = fun x ↦ S_cov.posDefInvSqrt.toEuclideanLin x +
      -S_cov.posDefInvSqrt.toEuclideanLin μ := by ext x a; simp [L, sub_eq_add_neg]
  exact (HasLaw.mk (by dsimp [L]; fun_prop : Measurable L).aemeasurable (hL ▸ haff)).fun_comp hX

private lemma map_meanSlice_prod_pairedDataset_covSlice {n₁ n₂ d : ℕ}
    {μ : EuclideanSpace ℝ (Fin d)} {S_cov : Matrix (Fin d) (Fin d) ℝ} (hS : S_cov.PosSemidef) :
    (gaussianDatasetMeasure (n₁ + 2 * n₂) d μ S_cov).map
        (fun X ↦ (meanSlice X, pairedDataset (covSlice X))) =
      (Measure.pi fun _ : Fin n₁ ↦ multivariateGaussian μ S_cov).prod
        (Measure.pi fun _ : Fin n₂ ↦ multivariateGaussian 0 S_cov) := by
  have := isProbabilityMeasure_gaussianDatasetMeasure (n₁ + 2 * n₂) d μ S_cov
  let ν := multivariateGaussian μ S_cov
  let e : Fin n₁ ⊕ (Fin n₂ × Fin 2) ≃ Fin (n₁ + 2 * n₂) :=
    { toFun := fun s ↦ match s with
        | Sum.inl i => ⟨i.1, by omega⟩
        | Sum.inr (j, b) =>
          if b.1 = 0 then ⟨n₁ + j.1, by omega⟩ else ⟨n₁ + (j.1 + n₂), by omega⟩
      invFun := fun k ↦ if h1 : k.1 < n₁ then Sum.inl ⟨k.1, h1⟩
        else if h2 : k.1 < n₁ + n₂ then Sum.inr (⟨k.1 - n₁, by omega⟩, 0)
        else Sum.inr (⟨k.1 - n₁ - n₂, by omega⟩, 1)
      left_inv := by
        rintro (i | ⟨j, b⟩)
        · simp [i.2]
        · fin_cases b <;> simp [show ¬(n₁ + j.1 < n₁) by omega,
            show n₁ + j.1 < n₁ + n₂ by omega, show ¬(n₁ + (j.1 + n₂) < n₁) by omega,
            show ¬(n₁ + (j.1 + n₂) < n₁ + n₂) by omega]
      right_inv := fun k ↦ by
        by_cases h1 : k.1 < n₁
        · simp only [h1, ↓reduceDIte, Fin.eta]
        · by_cases h2 : k.1 < n₁ + n₂
          · simp only [h1, ↓reduceDIte, h2, Fin.val_zero, ↓reduceIte, Fin.ext_iff]; omega
          · simp only [h1, ↓reduceDIte, h2, Fin.val_one, one_ne_zero, ↓reduceIte, Fin.ext_iff]
            omega }
  let curEquiv := MeasurableEquiv.curry (Fin n₂) (Fin 2) (EuclideanSpace ℝ (Fin d))
  have hsymm : MeasurePreserving curEquiv.symm
      (Measure.pi fun _ : Fin n₂ ↦ Measure.pi fun _ : Fin 2 ↦ ν)
      (Measure.pi fun _ : Fin n₂ × Fin 2 ↦ ν) := by
    refine ⟨curEquiv.symm.measurable, (Measure.pi_eq fun t _ ↦ ?_).symm⟩
    rw [MeasurableEquiv.map_apply, show curEquiv.symm ⁻¹' Set.univ.pi t =
        Set.univ.pi fun i : Fin n₂ ↦ Set.univ.pi fun b : Fin 2 ↦ t (i, b) by
          ext f; simp [curEquiv, Set.mem_pi], Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type fun p : Fin n₂ × Fin 2 ↦ ν (t p)).symm
  let g : (Fin 2 → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun v ↦ (Real.sqrt 2)⁻¹ • (v 0 - v 1)
  have hg_mp : MeasurePreserving g (Measure.pi fun _ : Fin 2 ↦ ν)
      (multivariateGaussian 0 S_cov) := by
    refine ⟨by dsimp [g]; fun_prop, ?_⟩
    let c : Fin 2 → ℝ := fun b ↦ if b = 0 then (Real.sqrt 2)⁻¹ else -(Real.sqrt 2)⁻¹
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hcomb := iIndepFun.hasLaw_sum_smul_multivariateGaussian
      (iIndepFun_pi (μ := fun _ : Fin 2 ↦ ν) fun _ ↦ aemeasurable_id)
      (fun b ↦ ⟨(measurable_pi_apply b).aemeasurable, (measurePreserving_eval _ b).map_eq⟩)
      (fun _ ↦ hS) c
    dsimp only [id_eq] at hcomb
    rw [show (fun v : Fin 2 → EuclideanSpace ℝ (Fin d) ↦ ∑ b : Fin 2, c b • v b) = g by
          ext v a; simp only [Fin.sum_univ_two, c, g, ↓reduceIte, h10, neg_smul, PiLp.add_apply,
            PiLp.smul_apply, PiLp.neg_apply, PiLp.sub_apply, smul_eq_mul]; ring,
      show ∑ b : Fin 2, c b • μ = 0 by simp [Fin.sum_univ_two, c, h10],
      show ∑ b : Fin 2, c b ^ 2 • S_cov = S_cov by
        simp only [Fin.sum_univ_two, c, ↓reduceIte, h10, neg_sq, ← add_smul, inv_pow,
          Real.sq_sqrt zero_le_two]; norm_num] at hcomb
    exact hcomb.map_eq
  have hmp_pair := measurePreserving_pi (fun _ : Fin n₂ ↦ Measure.pi fun _ : Fin 2 ↦ ν)
    (fun _ : Fin n₂ ↦ multivariateGaussian 0 S_cov) fun _ ↦ hg_mp
  have hmp_all := (((MeasurePreserving.id _).prod (hmp_pair.comp hsymm.symm)).comp
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin n₁ ⊕ (Fin n₂ × Fin 2) ↦ ν))).comp
    (measurePreserving_piCongrLeft (fun _ : Fin (n₁ + 2 * n₂) ↦ ν) e).symm
  have hcomp_eq : (Prod.map id ((fun u i ↦ g (u i)) ∘ curEquiv) ∘
      MeasurableEquiv.sumPiEquivProdPi _ ∘ (MeasurableEquiv.piCongrLeft _ e).symm) =
      fun X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d) ↦
        (meanSlice X, pairedDataset (covSlice X)) := by ext X i a <;> rfl
  rw [← hcomp_eq]; exact hmp_all.map_eq

private lemma map_pairedDataset_covSlice {n₁ n₂ d : ℕ}
    {μ : EuclideanSpace ℝ (Fin d)} {S_cov : Matrix (Fin d) (Fin d) ℝ} (hS : S_cov.PosSemidef) :
    (gaussianDatasetMeasure (n₁ + 2 * n₂) d μ S_cov).map (fun X ↦ pairedDataset (covSlice X)) =
      Measure.pi fun _ : Fin n₂ ↦ multivariateGaussian 0 S_cov := by
  change (gaussianDatasetMeasure (n₁ + 2 * n₂) d μ S_cov).map
      (Prod.snd ∘ fun X ↦ (meanSlice X, pairedDataset (covSlice X))) = _
  rw [← Measure.map_map measurable_snd
      (Measurable.prodMk measurable_meanSlice measurable_pairedDataset_covSlice),
    map_meanSlice_prod_pairedDataset_covSlice hS]; exact measurePreserving_snd.map_eq

private lemma hasLaw_pairedDataset_covSlice {n₁ n₂ d : ℕ}
    {μ : EuclideanSpace ℝ (Fin d)} {S_cov : Matrix (Fin d) (Fin d) ℝ}
    (hS : S_cov.PosSemidef) (i : Fin n₂) :
    HasLaw (fun X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d) ↦ pairedDataset (covSlice X) i)
      (multivariateGaussian 0 S_cov) (gaussianDatasetMeasure (n₁ + 2 * n₂) d μ S_cov) := by
  refine ⟨((measurable_pi_apply i).comp measurable_pairedDataset_covSlice).aemeasurable, ?_⟩
  change (gaussianDatasetMeasure (n₁ + 2 * n₂) d μ S_cov).map
      ((fun Y : Fin n₂ → EuclideanSpace ℝ (Fin d) ↦ Y i) ∘ fun X ↦ pairedDataset (covSlice X)) = _
  rw [← Measure.map_map (measurable_pi_apply i) measurable_pairedDataset_covSlice,
    map_pairedDataset_covSlice hS]; exact (measurePreserving_eval _ i).map_eq

private lemma prob_forall_mahalanobisNormSq_le_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m d : ℕ} {V : Fin m → Ω → EuclideanSpace ℝ (Fin d)}
    {S_cov : Matrix (Fin d) (Fin d) ℝ} {r α : ℝ} {n : ℕ}
    (hS : S_cov.PosDef) (hm : m ≤ n) (hα0 : 0 < α) (hα1 : α ≤ 1) (hn : 0 < n)
    (hV : ∀ i : Fin m, HasLaw (V i) (multivariateGaussian 0 S_cov) P)
    (hr : (d : ℝ) + 2 * Real.sqrt ((d : ℝ) * Real.log (3 * (n : ℝ) / α)) +
        2 * Real.log (3 * (n : ℝ) / α) ≤ r) :
    1 - α / 3 ≤ P.real {ω | ∀ i : Fin m, mahalanobisNormSq S_cov (V i ω) ≤ r} := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set u : ℝ := Real.log (3 * (n : ℝ) / α)
  have hu_nn : 0 ≤ u := Real.log_nonneg ((one_le_div hα0).mpr
    (by have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; linarith))
  have hdt : (d : ℝ) ≤ r := by linarith [Real.sqrt_nonneg ((d : ℝ) * u)]
  have hexp_le : Real.exp (-((Real.sqrt (2 * r - (d : ℝ)) - Real.sqrt (d : ℝ)) ^ 2) / 4) ≤
      Real.exp (-u) := by
    have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have h1 : (Real.sqrt (d : ℝ) + 2 * Real.sqrt u) ^ 2 ≤ 2 * r - (d : ℝ) := by
      have := Real.sq_sqrt hd; have := Real.sq_sqrt hu_nn; have := (Real.sqrt_mul hd u).symm
      nlinarith
    have h2 : Real.sqrt (d : ℝ) + 2 * Real.sqrt u ≤ Real.sqrt (2 * r - (d : ℝ)) :=
      (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt h1)
    have h4 : 4 * u ≤ (Real.sqrt (2 * r - (d : ℝ)) - Real.sqrt (d : ℝ)) ^ 2 :=
      (by rw [mul_pow, Real.sq_sqrt hu_nn]; norm_num : 4 * u = (2 * Real.sqrt u) ^ 2).trans_le
        (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    exact Real.exp_le_exp.mpr (by linarith)
  have htail : ∀ i : Fin m, P.real {ω | r < mahalanobisNormSq S_cov (V i ω)} ≤
      α / (3 * (n : ℝ)) := fun i ↦ by
    have hZ : HasLaw (fun ω ↦ S_cov.posDefInvSqrt.toEuclideanLin (V i ω))
        (multivariateGaussian 0 1) P := by
      simpa only [sub_zero] using hasLaw_whiten_sub_mean hS (hV i)
    have hlm := multivariateGaussian_zero_one_norm_sq_ge_le_exp (ι := Fin d) (t := r)
      (by simpa using hdt)
    simp only [Fintype.card_fin] at hlm
    calc P.real {ω | r < mahalanobisNormSq S_cov (V i ω)}
      _ ≤ P.real ((fun ω ↦ S_cov.posDefInvSqrt.toEuclideanLin (V i ω)) ⁻¹'
            {y : EuclideanSpace ℝ (Fin d) | r ≤ ‖y‖ ^ 2}) :=
          measureReal_mono (fun ω hω ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hω)))
            (measure_ne_top _ _)
      _ = (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1).real
            {y : EuclideanSpace ℝ (Fin d) | r ≤ ‖y‖ ^ 2} := by
          rw [← hZ.map_eq, Measure.real_def, Measure.real_def,
            Measure.map_apply_of_aemeasurable hZ.aemeasurable
              (measurableSet_le measurable_const (by fun_prop))]
      _ ≤ Real.exp (-((Real.sqrt (2 * r - (d : ℝ)) - Real.sqrt (d : ℝ)) ^ 2) / 4) := hlm
      _ ≤ Real.exp (-u) := hexp_le
      _ = α / (3 * (n : ℝ)) := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hnull : NullMeasurableSet {ω | ∀ i : Fin m, mahalanobisNormSq S_cov (V i ω) ≤ r} P := by
    rw [show {ω | ∀ i : Fin m, mahalanobisNormSq S_cov (V i ω) ≤ r} =
        ⋂ i : Fin m, {ω | mahalanobisNormSq S_cov (V i ω) ≤ r} by ext ω; simp]
    exact NullMeasurableSet.iInter fun i ↦ ((by simp only [mahalanobisNormSq_def]; fun_prop :
      Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ mahalanobisNormSq S_cov x).comp_aemeasurable
        (hV i).aemeasurable).nullMeasurable measurableSet_Iic
  have hbad : P.real {ω | ∀ i : Fin m, mahalanobisNormSq S_cov (V i ω) ≤ r}ᶜ ≤ α / 3 := calc
    P.real {ω | ∀ i : Fin m, mahalanobisNormSq S_cov (V i ω) ≤ r}ᶜ
      = P.real (⋃ i ∈ (Finset.univ : Finset (Fin m)),
          {ω | r < mahalanobisNormSq S_cov (V i ω)}) := by congr 1; ext ω; simp [not_le]
    _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin m)),
          P.real {ω | r < mahalanobisNormSq S_cov (V i ω)} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin m)), (α / (3 * (n : ℝ))) :=
          Finset.sum_le_sum fun i _ ↦ htail i
    _ = (m : ℝ) * (α / (3 * (n : ℝ))) := by simp
    _ ≤ (n : ℝ) * (α / (3 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (by positivity)
    _ = α / 3 := by field_simp [hn_pos.ne']
  rw [measureReal_compl₀ hnull, probReal_univ] at hbad; linarith

/-- **Lemma 4.4 (`sampling_algo.tex`, lines 125–129, part 1)**: event $E_1$ holds with probability
at least $1 - \alpha / 3$ whenever $\lambda_0 \ge 4 d + 8 \sqrt{d \log(3 n / \alpha)} +
8 \log(3 n / \alpha)$. -/
theorem prob_utilityEventE1_ge {n₁ n₂ d : ℕ} {μ : EuclideanSpace ℝ (Fin d)}
    {S_cov : Matrix (Fin d) (Fin d) ℝ} {lam0 α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hS : S_cov.PosDef) (hn : 0 < n₁ + 2 * n₂)
    (hlam0 : 4 * (d : ℝ) +
        8 * Real.sqrt ((d : ℝ) * Real.log (3 * ((n₁ + 2 * n₂ : ℕ) : ℝ) / α)) +
        8 * Real.log (3 * ((n₁ + 2 * n₂ : ℕ) : ℝ) / α) ≤ lam0) :
    1 - α / 3 ≤ (gaussianDatasetMeasure (n₁ + 2 * n₂) d μ S_cov).real
      {X | utilityEventE1 μ S_cov lam0 X} := by
  have := isProbabilityMeasure_gaussianDatasetMeasure (n₁ + 2 * n₂) d μ S_cov
  have hshift : (multivariateGaussian μ S_cov).map (fun x ↦ x - μ) =
      multivariateGaussian 0 S_cov := by
    simpa [sub_eq_add_neg, add_comm] using map_add_smul_multivariateGaussian μ hS.posSemidef (-μ) 1
  exact prob_forall_mahalanobisNormSq_le_ge hS (by omega) hα0 hα1 hn (fun i ↦
    (HasLaw.mk (by fun_prop) hshift).fun_comp
      ⟨(measurable_pi_apply (⟨i.1, by omega⟩ : Fin (n₁ + 2 * n₂))).aemeasurable,
        (measurePreserving_eval _ (⟨i.1, by omega⟩ : Fin (n₁ + 2 * n₂))).map_eq⟩) (by linarith)

/-- **Lemma 4.4 (sharpened for Lemma 4.7)**: event $E_1^{\mathrm{strong}}$ holds with probability
at least $1 - \alpha / 3$ whenever $\lambda_0 \ge 12 d + 24 \sqrt{d \log(3 n / \alpha)} +
24 \log(3 n / \alpha)$. -/
theorem prob_utilityEventE1Strong_ge {n₁ n₂ d : ℕ} {μ : EuclideanSpace ℝ (Fin d)}
    {S_cov : Matrix (Fin d) (Fin d) ℝ} {lam0 α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hS : S_cov.PosDef) (hn : 0 < n₁ + 2 * n₂)
    (hlam0 : 12 * (d : ℝ) +
        24 * Real.sqrt ((d : ℝ) * Real.log (3 * ((n₁ + 2 * n₂ : ℕ) : ℝ) / α)) +
        24 * Real.log (3 * ((n₁ + 2 * n₂ : ℕ) : ℝ) / α) ≤ lam0) :
    1 - α / 3 ≤ (gaussianDatasetMeasure (n₁ + 2 * n₂) d μ S_cov).real
      {X | utilityEventE1Strong μ S_cov lam0 X} := by
  rw [show {X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d) |
      utilityEventE1Strong μ S_cov lam0 X} = {X | utilityEventE1 μ S_cov (lam0 / 3) X} by
    ext X; simp only [Set.mem_ofPred_eq, utilityEventE1Strong_def, utilityEventE1_def]
    exact forall_congr' fun _ ↦ by ring_nf]
  exact prob_utilityEventE1_ge hα0 hα1 hS hn (by linarith)

/-- **Lemma 4.4 (`sampling_algo.tex`, lines 125–129, part 2)**: event $E_2$ holds with probability
at least $1 - \alpha / 3$ whenever $\lambda_0 \ge 4 d + 8 \sqrt{d \log(3 n / \alpha)} +
8 \log(3 n / \alpha)$. -/
theorem prob_utilityEventE2_ge {n₁ n₂ d : ℕ} {μ : EuclideanSpace ℝ (Fin d)}
    {S_cov : Matrix (Fin d) (Fin d) ℝ} {lam0 α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hS : S_cov.PosDef) (hn : 0 < n₁ + 2 * n₂)
    (hlam0 : 4 * (d : ℝ) +
        8 * Real.sqrt ((d : ℝ) * Real.log (3 * ((n₁ + 2 * n₂ : ℕ) : ℝ) / α)) +
        8 * Real.log (3 * ((n₁ + 2 * n₂ : ℕ) : ℝ) / α) ≤ lam0) :
    1 - α / 3 ≤ (gaussianDatasetMeasure (n₁ + 2 * n₂) d μ S_cov).real
      {X | utilityEventE2 S_cov lam0 X} := by
  have := isProbabilityMeasure_gaussianDatasetMeasure (n₁ + 2 * n₂) d μ S_cov
  exact prob_forall_mahalanobisNormSq_le_ge hS (by omega) hα0 hα1 hn
    (fun i ↦ hasLaw_pairedDataset_covSlice hS.posSemidef i) (by linarith)

/-- Explicit sample-complexity constant $c_{\mathrm{cov}} = 9 c_{\mathrm{spec}}^2 = 1296 > 0$ for
Lemma 4.5 (`prob_utilityEventE3_ge`). -/
def c_uti_cov : ℝ := 9 * c_spec_conc ^ 2
theorem c_uti_cov_def : c_uti_cov = 9 * c_spec_conc ^ 2 := rfl
theorem c_uti_cov_pos : 0 < c_uti_cov := by rw [c_uti_cov_def, c_spec_conc_def]; norm_num

private lemma posDef_and_opNorm_inv_sub_one_le_two {d : ℕ}
    {S_cov S_bar : Matrix (Fin d) (Fin d) ℝ} (hS : S_cov.PosDef) (hBsymm : S_bar.IsSymm)
    (hop : opNorm (S_cov.posDefInvSqrt * S_bar * S_cov.posDefInvSqrt - 1) ≤ 2 / 3) :
    S_bar.PosDef ∧ opNorm (S_cov.covSqrt * S_bar⁻¹ * S_cov.covSqrt - 1) ≤ 2 := by
  set M : Matrix (Fin d) (Fin d) ℝ := S_cov.posDefInvSqrt * S_bar * S_cov.posDefInvSqrt
  have hMsymm : M.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hS.isSymm_posDefInvSqrt.eq,
      hBsymm.eq, ← Matrix.mul_assoc]
  have hq : ∀ x : Fin d → ℝ, -(2 / 3) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) - x ⬝ᵥ x ∧
      x ⬝ᵥ (M *ᵥ x) - x ⬝ᵥ x ≤ (2 / 3) * (x ⬝ᵥ x) := fun x ↦ by
    let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
    have habs : |x ⬝ᵥ ((M - 1) *ᵥ x)| ≤ (2 / 3) * (x ⬝ᵥ x) := dotProduct_self_eq_norm_sq v ▸
      (abs_dotProduct_mulVec_le_opNorm_mul_norm_sq (M - 1) v).trans
        (mul_le_mul_of_nonneg_right hop (sq_nonneg ‖v‖))
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, abs_le] at habs
    exact ⟨by linarith [habs.1], habs.2⟩
  have hM_ge : loewnerLE ((1 / 3 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) M := by
    rw [loewnerLE_iff_dotProduct_mulVec_nonneg ((Matrix.isSymm_one).smul _) hMsymm]; intro x
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]; linarith [(hq x).1]
  have hM_le : loewnerLE M ((5 / 3 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    rw [loewnerLE_iff_dotProduct_mulVec_nonneg hMsymm ((Matrix.isSymm_one).smul _)]; intro x
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]; linarith [(hq x).2]
  have hM_pd : M.PosDef := by
    simpa [sub_add_cancel] using
      (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 3)).add_posSemidef
        ((loewnerLE_def _ _).mp hM_ge)
  have hB_eq : S_bar = S_cov.covSqrt * M * star S_cov.covSqrt := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      (isSymm_covSqrt S_cov).eq]
    simp only [M, ← Matrix.mul_assoc, hS.covSqrt_mul_posDefInvSqrt, Matrix.one_mul]
    simp only [Matrix.mul_assoc, hS.posDefInvSqrt_mul_covSqrt, Matrix.mul_one]
  have hB_pd : S_bar.PosDef := hB_eq ▸ hM_pd.mul_mul_conjTranspose_same fun x y hxy ↦ by
    simpa [Matrix.vecMul_vecMul, hS.covSqrt_mul_posDefInvSqrt] using
      congrArg (fun v ↦ v ᵥ* S_cov.posDefInvSqrt) hxy
  have hS_sand : loewnerLE ((1 / 3 : ℝ) • S_cov) S_bar ∧
      loewnerLE S_bar ((3 / 5 : ℝ)⁻¹ • S_cov) := by
    have hU := hS.posDef_covSqrt.isUnit
    have hS_eq : S_cov = S_cov.covSqrt * 1 * star S_cov.covSqrt := by
      rw [Matrix.mul_one, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_covSqrt S_cov).eq,
        hS.posSemidef.covSqrt_mul_self]
    refine ⟨?_, ?_⟩
    · rw [loewnerLE_def, show S_bar - (1 / 3 : ℝ) • S_cov =
            S_cov.covSqrt * (M - (1 / 3 : ℝ) • 1) * star S_cov.covSqrt by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← hB_eq, ← hS_eq]]
      exact hU.posSemidef_star_right_conjugate_iff.mpr ((loewnerLE_def _ _).mp hM_ge)
    · rw [loewnerLE_def, show (3 / 5 : ℝ)⁻¹ • S_cov - S_bar =
            S_cov.covSqrt * ((5 / 3 : ℝ) • 1 - M) * star S_cov.covSqrt by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← hB_eq, ← hS_eq,
            show (3 / 5 : ℝ)⁻¹ = (5 / 3 : ℝ) by norm_num]]
      exact hU.posSemidef_star_right_conjugate_iff.mpr ((loewnerLE_def _ _).mp hM_le)
  have ⟨hMinv_ge, hMinv_le⟩ := (loewnerLE_sandwich_iff_covSqrt_inv_conj hS hB_pd
    (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (0 : ℝ) < 3 / 5)).mp hS_sand
  have hMinv_symm : (S_cov.covSqrt * S_bar⁻¹ * S_cov.covSqrt).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, (isSymm_covSqrt S_cov).eq,
      (show S_bar⁻¹ᵀ = S_bar⁻¹ from hB_pd.inv.isHermitian.eq), ← Matrix.mul_assoc]
  refine ⟨hB_pd, opNorm_le_of_abs_dotProduct_mulVec_le (hMinv_symm.sub Matrix.isSymm_one)
    zero_le_two fun x ↦ ?_⟩
  have hlo := (loewnerLE_iff_dotProduct_mulVec_nonneg ((Matrix.isSymm_one).smul _)
    hMinv_symm).mp hMinv_ge x.ofLp
  have hhi := (loewnerLE_iff_dotProduct_mulVec_nonneg hMinv_symm
    ((Matrix.isSymm_one).smul _)).mp hMinv_le x.ofLp
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, dotProduct_self_eq_norm_sq] at hlo hhi
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_self_eq_norm_sq, abs_le]
  rw [show (1 / 3 : ℝ)⁻¹ = 3 by norm_num] at hhi; constructor <;> nlinarith [sq_nonneg ‖x‖]

private def utilityEventE3Core {n₁ n₂ d : ℕ} (S_cov : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)) : Prop :=
  opNorm (S_cov.posDefInvSqrt * empiricalSecondMoment (pairedDataset (covSlice X)) *
    S_cov.posDefInvSqrt - 1) ≤ 2 / 3

private lemma utilityEventE3Core_imp_E3 {n₁ n₂ d : ℕ} {S_cov : Matrix (Fin d) (Fin d) ℝ}
    (hS : S_cov.PosDef) {X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)}
    (h : utilityEventE3Core S_cov X) : utilityEventE3 S_cov X :=
  posDef_and_opNorm_inv_sub_one_le_two hS
    (empiricalSecondMoment_posSemidef (pairedDataset (covSlice X))).isHermitian h

private lemma measurable_subsetSecondMoment {m d : ℕ} (S : Finset (Fin m)) :
    Measurable fun Y : Fin m → EuclideanSpace ℝ (Fin d) ↦ subsetSecondMoment Y S := by
  refine Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ ?_
  rw [show (fun Y : Fin m → EuclideanSpace ℝ (Fin d) ↦ subsetSecondMoment Y S a b) =
      fun Y ↦ (m : ℝ)⁻¹ * ∑ j ∈ S, (Y j).ofLp a * (Y j).ofLp b by
    ext Y; simp [subsetSecondMoment_def, Matrix.sum_apply, vecOuter_apply]]
  exact measurable_const.mul (Finset.measurable_sum S fun j _ ↦
    ((EuclideanSpace.proj a).continuous.measurable.comp (measurable_pi_apply j)).mul
      ((EuclideanSpace.proj b).continuous.measurable.comp (measurable_pi_apply j)))

private lemma measurableSet_utilityEventE3Core {n₁ n₂ d : ℕ} (S_cov : Matrix (Fin d) (Fin d) ℝ) :
    MeasurableSet {X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d) |
      utilityEventE3Core S_cov X} := by
  have hmeas_fn : Measurable fun X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d) ↦
      opNorm (S_cov.posDefInvSqrt * empiricalSecondMoment (pairedDataset (covSlice X)) *
        S_cov.posDefInvSqrt - 1) := by
    simp_rw [show ∀ M : Matrix (Fin d) (Fin d) ℝ, opNorm M = ‖M‖ from fun M ↦ rfl]
    exact continuous_norm.measurable.comp ((((measurable_const.mul
      (measurable_subsetSecondMoment (m := n₂) (d := d) Finset.univ)).mul
        measurable_const).sub measurable_const).comp measurable_pairedDataset_covSlice)
  exact hmeas_fn measurableSet_Iic

private lemma prob_utilityEventE3Core_ge {n₁ n₂ d : ℕ} {μ : EuclideanSpace ℝ (Fin d)}
    {S_cov : Matrix (Fin d) (Fin d) ℝ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hS : S_cov.PosDef)
    (hn₂ : c_uti_cov * ((d : ℝ) + Real.log (6 / α)) ≤ (n₂ : ℝ)) :
    1 - α / 3 ≤
      (gaussianDatasetMeasure (n₁ + 2 * n₂) d μ S_cov).real {X | utilityEventE3Core S_cov X} := by
  have := isProbabilityMeasure_gaussianDatasetMeasure (n₁ + 2 * n₂) d μ S_cov
  set u : ℝ := Real.log (6 / α)
  have hu_pos : 0 < u := Real.log_pos (by rw [lt_div_iff₀ hα0]; linarith)
  have hn₂_pos_real : (0 : ℝ) < (n₂ : ℝ) :=
    (mul_pos c_uti_cov_pos (by positivity : 0 < (d : ℝ) + u)).trans_le hn₂
  let P := gaussianDatasetMeasure (n₁ + 2 * n₂) d μ S_cov
  let Z : Fin n₂ → (Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun i X ↦ S_cov.posDefInvSqrt.toEuclideanLin (pairedDataset (covSlice X) i)
  have hY_indep : iIndepFun (fun (i : Fin n₂) (X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)) ↦
      pairedDataset (covSlice X) i) P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map
      (fun i ↦ (hasLaw_pairedDataset_covSlice hS.posSemidef i).aemeasurable),
      map_pairedDataset_covSlice hS.posSemidef]
    exact congrArg Measure.pi (funext fun i ↦
      (hasLaw_pairedDataset_covSlice hS.posSemidef i).map_eq.symm)
  have hZ_law : ∀ i : Fin n₂, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin d))) P := fun i ↦ by
    rw [← multivariateGaussian_zero_one]
    simpa only [Z, sub_zero] using
      hasLaw_whiten_sub_mean hS (hasLaw_pairedDataset_covSlice hS.posSemidef i)
  have hconc := gaussian_sample_cov_opNorm_sub_one_le_ge
    (Nat.succ_le_of_lt (Nat.cast_pos.mp hn₂_pos_real))
    (hY_indep.comp (fun _ x ↦ S_cov.posDefInvSqrt.toEuclideanLin x) (fun _ ↦ by fun_prop))
    hZ_law hu_pos.le
  simp only [Fintype.card_fin] at hconc; set q : ℝ := ((d : ℝ) + u) / (n₂ : ℝ)
  have hq_le : q ≤ (3 * c_spec_conc)⁻¹ ^ 2 := by
    have hcs := c_spec_conc_pos; rw [c_uti_cov_def] at hn₂; dsimp [q]
    rw [div_le_iff₀ hn₂_pos_real, inv_pow, show (3 * c_spec_conc) ^ 2 = 9 * c_spec_conc ^ 2 by ring,
      inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
  have hB_le : c_spec_conc * (Real.sqrt q + q) ≤ 2 / 3 := by
    have hcs := c_spec_conc_pos; have hinv_nn : 0 ≤ (3 * c_spec_conc)⁻¹ := by positivity
    have hinv_le1 : (3 * c_spec_conc)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by positivity), c_spec_conc_def]; norm_num
    have hsqrt_q : Real.sqrt q ≤ (3 * c_spec_conc)⁻¹ :=
      (Real.sqrt_le_sqrt hq_le).trans_eq (Real.sqrt_sq hinv_nn)
    have hq_le1 : q ≤ (3 * c_spec_conc)⁻¹ := hq_le.trans (by nlinarith)
    exact (mul_le_mul_of_nonneg_left (add_le_add hsqrt_q hq_le1) hcs.le).trans_eq
      (by field_simp [hcs.ne']; ring)
  have hemp_eq : ∀ X, S_cov.posDefInvSqrt * empiricalSecondMoment (pairedDataset (covSlice X)) *
      S_cov.posDefInvSqrt = empCovMatrix fun i ↦ Z i X := fun X ↦ by
    ext a b
    have hsymm : ∀ p q, S_cov.posDefInvSqrt p q = S_cov.posDefInvSqrt q p := fun p q ↦ by
      simpa [Matrix.IsSymm] using congr_fun (congr_fun hS.isSymm_posDefInvSqrt q) p
    rw [empiricalSecondMoment_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, empCovMatrix_apply, smul_eq_mul]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Z, Matrix.mul_apply, vecOuter_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by rw [hsymm p b]; ring
  rw [show 2 * Real.exp (-u) = α / 3 by
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]; ring] at hconc
  refine hconc.trans (measureReal_mono (fun X hX ↦ ?_) (measure_ne_top _ _))
  change opNorm (S_cov.posDefInvSqrt * empiricalSecondMoment (pairedDataset (covSlice X)) *
    S_cov.posDefInvSqrt - 1) ≤ 2 / 3
  rw [hemp_eq X, opNorm_def]; exact (Set.mem_ofPred_eq.mp hX).trans hB_le

/-- **Lemma 4.5 (`sampling_algo.tex`, lines 143–147)**: event $E_3$ holds with probability at least
$1 - \alpha / 3$ whenever $n_2 \ge c_{\mathrm{cov}} (d + \log(6 / \alpha))$. -/
theorem prob_utilityEventE3_ge {n₁ n₂ d : ℕ} {μ : EuclideanSpace ℝ (Fin d)}
    {S_cov : Matrix (Fin d) (Fin d) ℝ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hS : S_cov.PosDef)
    (hn₂ : c_uti_cov * ((d : ℝ) + Real.log (6 / α)) ≤ (n₂ : ℝ)) :
    1 - α / 3 ≤
      (gaussianDatasetMeasure (n₁ + 2 * n₂) d μ S_cov).real {X | utilityEventE3 S_cov X} := by
  have := isProbabilityMeasure_gaussianDatasetMeasure (n₁ + 2 * n₂) d μ S_cov
  exact (prob_utilityEventE3Core_ge hα0 hα1 hS hn₂).trans
    (measureReal_mono (fun _ h ↦ utilityEventE3Core_imp_E3 hS h) (measure_ne_top _ _))

end ConcentrationLemmas

/-! ### 3. High-Probability Uniform Collapse (Lemmas 4.6 and 4.7) -/
section HighProbabilityCollapse

private def utilityEventCore {n₁ n₂ d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (S_cov : Matrix (Fin d) (Fin d) ℝ) (lam0 : ℝ)
    (X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)) : Prop :=
  utilityEventE1Strong μ S_cov lam0 X ∧ utilityEventE2 S_cov lam0 X ∧ utilityEventE3Core S_cov X

private lemma measurableSet_utilityEventE1Strong {n₁ n₂ d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) (S_cov : Matrix (Fin d) (Fin d) ℝ) (lam0 : ℝ) :
    MeasurableSet {X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d) |
      utilityEventE1Strong μ S_cov lam0 X} := by
  rw [show {X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d) |
      utilityEventE1Strong μ S_cov lam0 X} =
      ⋂ i : Fin n₁, {X | mahalanobisNormSq S_cov (meanSlice X i - μ) ≤ lam0 / 12} by
    ext X; simp [utilityEventE1Strong_def]]
  exact MeasurableSet.iInter fun i ↦ measurableSet_le
    (by simp only [mahalanobisNormSq_def, meanSlice_apply]; fun_prop) measurable_const

private lemma measurableSet_utilityEventE2 {n₁ n₂ d : ℕ}
    (S_cov : Matrix (Fin d) (Fin d) ℝ) (lam0 : ℝ) :
    MeasurableSet {X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d) |
      utilityEventE2 S_cov lam0 X} := by
  rw [show {X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d) | utilityEventE2 S_cov lam0 X} =
      ⋂ i : Fin n₂, {X | mahalanobisNormSq S_cov (pairedDataset (covSlice X) i) ≤ lam0 / 4} by
    ext X; simp [utilityEventE2_def]]
  exact MeasurableSet.iInter fun i ↦ measurableSet_le
    (by simp only [mahalanobisNormSq_def, pairedDataset_apply, covSlice_apply]; fun_prop)
    measurable_const

private lemma measurableSet_utilityEventCore {n₁ n₂ d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) (S_cov : Matrix (Fin d) (Fin d) ℝ) (lam0 : ℝ) :
    MeasurableSet {X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d) |
      utilityEventCore μ S_cov lam0 X} := by
  rw [show {X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d) | utilityEventCore μ S_cov lam0 X} =
      ({X | utilityEventE1Strong μ S_cov lam0 X} ∩ {X | utilityEventE2 S_cov lam0 X}) ∩
        {X | utilityEventE3Core S_cov X} by ext X; simp [utilityEventCore, and_assoc]]
  exact ((measurableSet_utilityEventE1Strong μ S_cov lam0).inter
    (measurableSet_utilityEventE2 S_cov lam0)).inter (measurableSet_utilityEventE3Core S_cov)

private lemma prob_inter_ge_of_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    {a b : ℝ} (ha : 1 - a ≤ P.real A) (hb : 1 - b ≤ P.real B) :
    1 - (a + b) ≤ P.real (A ∩ B) := by
  have hAc : P.real Aᶜ ≤ a := by rw [measureReal_compl hA, probReal_univ]; linarith
  have hBc : P.real Bᶜ ≤ b := by rw [measureReal_compl hB, probReal_univ]; linarith
  have hAB : P.real (A ∩ B)ᶜ ≤ a + b := by
    rw [Set.compl_inter]; exact (measureReal_union_le _ _).trans (by linarith)
  rw [measureReal_compl (hA.inter hB), probReal_univ] at hAB; linarith

private lemma pos_n₂_of_cov_bound {n₂ d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hn₂ : c_uti_cov * ((d : ℝ) + Real.log (6 / α)) ≤ (n₂ : ℝ)) : 0 < n₂ := by
  have hlog6 : 0 < Real.log (6 / α) := Real.log_pos (by rw [lt_div_iff₀ hα0]; linarith)
  exact Nat.cast_pos.mp ((mul_pos c_uti_cov_pos (by positivity)).trans_le hn₂)

private lemma nonneg_lam0_of_bound {n d : ℕ} {lam0 α c k : ℝ} (hc : 0 ≤ c) (hk : 0 ≤ k)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hn : 0 < n)
    (hlam0 : c * (d : ℝ) + k * Real.sqrt ((d : ℝ) * Real.log (3 * (n : ℝ) / α)) +
        k * Real.log (3 * (n : ℝ) / α) ≤ lam0) : 0 ≤ lam0 := by
  have h3n : 1 ≤ 3 * (n : ℝ) / α := by
    rw [one_le_div hα0]; have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; linarith
  have := Real.log_nonneg h3n; have := Real.sqrt_nonneg ((d : ℝ) * Real.log (3 * (n : ℝ) / α))
  nlinarith

private lemma prob_utilityEventCore_ge {n₁ n₂ d : ℕ} {μ : EuclideanSpace ℝ (Fin d)}
    {S_cov : Matrix (Fin d) (Fin d) ℝ} {lam0 α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hS : S_cov.PosDef) (hn : 0 < n₁ + 2 * n₂)
    (hn₂ : c_uti_cov * ((d : ℝ) + Real.log (6 / α)) ≤ (n₂ : ℝ))
    (hlam0 : 12 * (d : ℝ) +
        24 * Real.sqrt ((d : ℝ) * Real.log (3 * ((n₁ + 2 * n₂ : ℕ) : ℝ) / α)) +
        24 * Real.log (3 * ((n₁ + 2 * n₂ : ℕ) : ℝ) / α) ≤ lam0) :
    1 - α ≤ (gaussianDatasetMeasure (n₁ + 2 * n₂) d μ S_cov).real
      {X | utilityEventCore μ S_cov lam0 X} := by
  have := isProbabilityMeasure_gaussianDatasetMeasure (n₁ + 2 * n₂) d μ S_cov
  have h1n : (1 : ℝ) ≤ ((n₁ + 2 * n₂ : ℕ) : ℝ) := Nat.one_le_cast.mpr hn
  have hlog : 0 ≤ Real.log (3 * ((n₁ + 2 * n₂ : ℕ) : ℝ) / α) :=
    Real.log_nonneg (by rw [one_le_div hα0]; linarith)
  have hlam0_4 : 4 * (d : ℝ) +
      8 * Real.sqrt ((d : ℝ) * Real.log (3 * ((n₁ + 2 * n₂ : ℕ) : ℝ) / α)) +
      8 * Real.log (3 * ((n₁ + 2 * n₂ : ℕ) : ℝ) / α) ≤ lam0 := by
    linarith [Real.sqrt_nonneg ((d : ℝ) * Real.log (3 * ((n₁ + 2 * n₂ : ℕ) : ℝ) / α))]
  have h123 := prob_inter_ge_of_ge ((measurableSet_utilityEventE1Strong μ S_cov lam0).inter
      (measurableSet_utilityEventE2 S_cov lam0)) (measurableSet_utilityEventE3Core S_cov)
    (prob_inter_ge_of_ge (measurableSet_utilityEventE1Strong μ S_cov lam0)
      (measurableSet_utilityEventE2 S_cov lam0)
      (prob_utilityEventE1Strong_ge (n₁ := n₁) (n₂ := n₂) (μ := μ) hα0 hα1 hS hn hlam0)
      (prob_utilityEventE2_ge (n₁ := n₁) (n₂ := n₂) (μ := μ) hα0 hα1 hS hn hlam0_4))
    (prob_utilityEventE3Core_ge (n₁ := n₁) (n₂ := n₂) (μ := μ) hα0 hα1 hS hn₂)
  rwa [show α / 3 + α / 3 + α / 3 = α by ring,
    show ({X | utilityEventE1Strong μ S_cov lam0 X} ∩ {X | utilityEventE2 S_cov lam0 X}) ∩
        {X | utilityEventE3Core S_cov X} = {X | utilityEventCore μ S_cov lam0 X} by
      ext X; simp [utilityEventCore, and_assoc]] at h123

/-- **Lemma 4.6 (`sampling_algo.tex`, lines 162–167)**: under $\lambda_0 \ge 4 d +
8\sqrt{d\log(3 n/\alpha)} + 8\log(3 n/\alpha)$ and $n_2 \ge c_{\mathrm{cov}}(d + \log(6/\alpha))$,
with probability at least $1 - 2\alpha / 3$, events $E_2 \cap E_3$ hold and `StableCov` outputs
uniform weights $1/n_2$, $\widehat{\Sigma} = \widebar{\Sigma}$, and $\mathrm{Score}_1 = 0$. -/
theorem stable_cov_uti {n₁ n₂ d k : ℕ} {μ : EuclideanSpace ℝ (Fin d)}
    {S_cov : Matrix (Fin d) (Fin d) ℝ} {lam0 α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hk : 0 < k)
    (hS : S_cov.PosDef) (hn₂ : c_uti_cov * ((d : ℝ) + Real.log (6 / α)) ≤ (n₂ : ℝ))
    (hlam0 : 4 * (d : ℝ) +
        8 * Real.sqrt ((d : ℝ) * Real.log (3 * ((n₁ + 2 * n₂ : ℕ) : ℝ) / α)) +
        8 * Real.log (3 * ((n₁ + 2 * n₂ : ℕ) : ℝ) / α) ≤ lam0) :
    1 - 2 * α / 3 ≤ (gaussianDatasetMeasure (n₁ + 2 * n₂) d μ S_cov).real
      {X | utilityEventE2 S_cov lam0 X ∧ utilityEventE3 S_cov X ∧
        (∀ i : Fin n₂,
          stableCovWeightFromPaired (pairedDataset (covSlice X)) lam0 k i = (n₂ : ℝ)⁻¹) ∧
        stableCovEst (stableCov (covSlice X) lam0 k).1 =
          empiricalSecondMoment (pairedDataset (covSlice X)) ∧
        (stableCov (covSlice X) lam0 k).2 = 0} := by
  have := isProbabilityMeasure_gaussianDatasetMeasure (n₁ + 2 * n₂) d μ S_cov
  have hn₂_pos := pos_n₂_of_cov_bound hα0 hα1 hn₂; have hn : 0 < n₁ + 2 * n₂ := by omega
  have hlam0_nn := nonneg_lam0_of_bound (d := d) (by norm_num) (by norm_num) hα0 hα1 hn hlam0
  have h23 := prob_inter_ge_of_ge (measurableSet_utilityEventE2 S_cov lam0)
    (measurableSet_utilityEventE3Core S_cov)
    (prob_utilityEventE2_ge (n₁ := n₁) (n₂ := n₂) (μ := μ) hα0 hα1 hS hn hlam0)
    (prob_utilityEventE3Core_ge (n₁ := n₁) (n₂ := n₂) (μ := μ) hα0 hα1 hS hn₂)
  rw [show α / 3 + α / 3 = 2 * α / 3 by ring] at h23
  refine h23.trans (measureReal_mono (fun X ⟨hE2, hE3c⟩ ↦ ?_) (measure_ne_top _ _))
  have hE3 := utilityEventE3Core_imp_E3 hS hE3c
  exact ⟨hE2, hE3, stableCov_uniform_of_events hS hk hn₂_pos hlam0_nn hE2 hE3⟩

/-- **Lemma 4.7 (`sampling_algo.tex`, lines 191–196, repaired threshold)**: under
$\lambda_0 \ge 12 d + 24\sqrt{d\log(3 n/\alpha)} + 24\log(3 n/\alpha)$ and
$n_2 \ge c_{\mathrm{cov}}(d + \log(6/\alpha))$, for every reference set $R \subseteq [n_1]$,
with probability at least $1 - \alpha$, $E_{\mathrm{strong}}$ holds and `StableMean` outputs
uniform weights $1/n_1$, $\widehat{\mu} = \widebar{\mu}$, and $\mathrm{Score}_2 = 0$. -/
theorem stable_mean_uti {n₁ n₂ d k : ℕ} {μ : EuclideanSpace ℝ (Fin d)}
    {S_cov : Matrix (Fin d) (Fin d) ℝ} {lam0 α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hk : 0 < k)
    (hn₁ : 0 < n₁) (hS : S_cov.PosDef) (hn₂ : c_uti_cov * ((d : ℝ) + Real.log (6 / α)) ≤ (n₂ : ℝ))
    (hlam0 : 12 * (d : ℝ) +
        24 * Real.sqrt ((d : ℝ) * Real.log (3 * ((n₁ + 2 * n₂ : ℕ) : ℝ) / α)) +
        24 * Real.log (3 * ((n₁ + 2 * n₂ : ℕ) : ℝ) / α) ≤ lam0) (R : Finset (Fin n₁)) :
    1 - α ≤ (gaussianDatasetMeasure (n₁ + 2 * n₂) d μ S_cov).real
      {X | utilityEventEStrong μ S_cov lam0 X ∧
        let S_hat := stableCovEst (stableCov (covSlice X) lam0 k).1
        let res := stableMean (meanSlice X) S_hat lam0 k R
        (∀ i : Fin n₁, res.1 i = (n₁ : ℝ)⁻¹) ∧
        weightedMean res.1 (meanSlice X) = empiricalMean (meanSlice X) ∧ res.2 = 0} := by
  have := isProbabilityMeasure_gaussianDatasetMeasure (n₁ + 2 * n₂) d μ S_cov
  have hn₂_pos := pos_n₂_of_cov_bound hα0 hα1 hn₂; have hn : 0 < n₁ + 2 * n₂ := by omega
  have hlam0_nn := nonneg_lam0_of_bound (d := d) (by norm_num) (by norm_num) hα0 hα1 hn hlam0
  refine (prob_utilityEventCore_ge hα0 hα1 hS hn hn₂ hlam0).trans
    (measureReal_mono (fun X hcore ↦ ?_) (measure_ne_top _ _))
  have hES : utilityEventEStrong μ S_cov lam0 X :=
    ⟨hcore.1, hcore.2.1, utilityEventE3Core_imp_E3 hS hcore.2.2⟩
  exact ⟨hES, stableMean_uniform_of_events_strong hS hk hn₁ hn₂_pos hlam0_nn hES R⟩
end HighProbabilityCollapse

/-! ### 4. Main Utility Guarantee (Theorem 4.8) -/
section MainUtilityTheorem

/-- Ideal unperturbed spherical release distribution (used in the coupling proof of Theorem 4.8):
releases `some (μ̄ + √((1 - 1/n₁) n₂) W_ideal z)` where $W_{\mathrm{ideal}} = (n_2^{-1/2} Y_i)$
and $z \sim \mathcal{U}(\mathbb{S}^{n_2 - 1})$. -/
def idealSphericalRelease {n₁ n₂ d : ℕ} (X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)) :
    Measure (Option (EuclideanSpace ℝ (Fin d))) :=
  (sphericalReleaseMeasure n₁ n₂ d (empiricalMean (meanSlice X))
    (Matrix.of fun a i ↦ (Real.sqrt (n₂ : ℝ))⁻¹ * (pairedDataset (covSlice X) i).ofLp a)).map
    Option.some
theorem idealSphericalRelease_def {n₁ n₂ d : ℕ}
    (X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)) : idealSphericalRelease X =
    (sphericalReleaseMeasure n₁ n₂ d (empiricalMean (meanSlice X))
      (Matrix.of fun a i ↦ (Real.sqrt (n₂ : ℝ))⁻¹ * (pairedDataset (covSlice X) i).ofLp a)).map
      Option.some := rfl

private lemma measurable_option_some_local {α : Type*} [MeasurableSpace α] :
    Measurable (@Option.some α) := fun _ h ↦ h
private lemma measurable_option_unit {β : Type*} [MeasurableSpace β] (f : Option Unit → β) :
    Measurable f := fun S _ ↦ by
  change MeasurableSet (Option.some ⁻¹' (f ⁻¹' S)); exact MeasurableSet.of_discrete

private lemma ptrPassProb_mem_Icc (Δ ε δ z : ℝ) :
    0 ≤ ptrPassProb Δ ε δ z ∧ ptrPassProb Δ ε δ z ≤ 1 := by
  rw [ptrPassProb_def]; by_cases hpos : 0 < Δ ∧ 0 < ε ∧ 0 < δ
  · simp only [hpos, ↓reduceIte, and_self]
    have hB_eq : ptrHalfWidth Δ ε δ = (Δ / ε) * Real.log (1 + (Real.exp ε - 1) / (2 * δ)) := by
      rw [ptrHalfWidth_def]; simp [hpos]
    rcases hpos with ⟨hΔ, hε, hδ⟩
    have hexp_gt : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
    have hbound : ∀ t : ℝ, 0 ≤ t → t ≤ ptrHalfWidth Δ ε δ →
        0 ≤ (δ / (Real.exp ε - 1)) * (Real.exp (ε * t / Δ) - 1) ∧
          (δ / (Real.exp ε - 1)) * (Real.exp (ε * t / Δ) - 1) ≤ 1 / 2 := fun t ht0 htB ↦ by
      have harg : ε * t / Δ ≤ Real.log (1 + (Real.exp ε - 1) / (2 * δ)) := by
        rw [hB_eq] at htB; have hmul := mul_le_mul_of_nonneg_left htB (div_nonneg hε.le hΔ.le)
        have h1 : ε / Δ * (Δ / ε * Real.log (1 + (Real.exp ε - 1) / (2 * δ))) =
            Real.log (1 + (Real.exp ε - 1) / (2 * δ)) := by field_simp [hΔ.ne', hε.ne']
        linarith [show ε / Δ * t = ε * t / Δ by ring]
      have hsub : Real.exp (ε * t / Δ) - 1 ≤ (Real.exp ε - 1) / (2 * δ) := by
        linarith [(Real.exp_le_exp.mpr harg).trans_eq (Real.exp_log (by positivity))]
      have hnn : 0 ≤ (δ / (Real.exp ε - 1)) * (Real.exp (ε * t / Δ) - 1) :=
        mul_nonneg (div_nonneg hδ.le hexp_gt.le) (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
      exact ⟨hnn, (mul_le_mul_of_nonneg_left hsub (div_nonneg hδ.le hexp_gt.le)).trans_eq
        (by field_simp [hδ.ne', hexp_gt.ne'])⟩
    split_ifs with hz hB h2B
    · norm_num
    · have := hbound z (by linarith) hB; constructor <;> linarith
    · have := hbound (2 * ptrHalfWidth Δ ε δ - z) (by linarith) (by linarith)
      constructor <;> linarith
    · norm_num
  · simp only [hpos, ↓reduceIte]; split_ifs <;> norm_num

private lemma isProbabilityMeasure_uniformRefSetMeasure (n₁ M : ℕ) :
    IsProbabilityMeasure (uniformRefSetMeasure n₁ M) := by
  refine ⟨?_⟩; rw [uniformRefSetMeasure_def]
  set S := (Finset.univ : Finset (Fin n₁)).powersetCard (min M n₁)
  have hne : S.Nonempty := by
    rw [Finset.powersetCard_nonempty, Finset.card_univ, Fintype.card_fin]
    exact Nat.min_le_right M n₁
  rw [smul_apply, FunLike.coe_sum, Finset.sum_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hne.card_pos.ne') (ENNReal.natCast_ne_top _)]

private lemma isProbabilityMeasure_sphericalReleaseMeasure {n₁ n₂ d : ℕ} (hn₂ : 0 < n₂)
    (μ_hat : EuclideanSpace ℝ (Fin d)) (W : Matrix (Fin d) (Fin n₂) ℝ) :
    IsProbabilityMeasure (sphericalReleaseMeasure n₁ n₂ d μ_hat W) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n₂)) := ⟨⟨0, EuclideanSpace.single ⟨0, hn₂⟩ 1,
    fun h ↦ by simpa using congrArg (fun x ↦ x ⟨0, hn₂⟩) h⟩⟩
  rw [sphericalReleaseMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

private lemma unboundedGaussianSamplerGivenRef_apply {n₁ n₂ d : ℕ}
    (Δ lam0 : ℝ) (k : ℕ) (ε δ : ℝ) (R : Finset (Fin n₁))
    (X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d))
    {S : Set (Option (EuclideanSpace ℝ (Fin d)))} (hS_meas : MeasurableSet S) :
    unboundedGaussianSamplerGivenRef Δ lam0 k ε δ R X S =
      ENNReal.ofReal (ptrPassProb Δ (ε / 3) (δ / 6) ((max (stableCov (covSlice X) lam0 k).2
        (stableMean (meanSlice X) (stableCovEst (stableCov (covSlice X) lam0 k).1)
          lam0 k R).2 : ℕ) : ℝ)) * sphericalReleaseMeasure n₁ n₂ d (weightedMean (stableMean
        (meanSlice X) (stableCovEst (stableCov (covSlice X) lam0 k).1) lam0 k R).1 (meanSlice X))
        (stableCov (covSlice X) lam0 k).1 (Option.some ⁻¹' S) +
      ENNReal.ofReal (1 - ptrPassProb Δ (ε / 3) (δ / 6) ((max (stableCov (covSlice X) lam0 k).2
        (stableMean (meanSlice X) (stableCovEst (stableCov (covSlice X) lam0 k).1)
          lam0 k R).2 : ℕ) : ℝ)) * S.indicator (fun _ ↦ (1 : ℝ≥0∞)) none := by
  rw [unboundedGaussianSamplerGivenRef_def, composeWithHalting_apply (M₂ := fun X' _ ↦
      let (W, _) := stableCov (covSlice X') lam0 k
      let (v, _) := stableMean (meanSlice X') (stableCovEst W) lam0 k R
      sphericalReleaseMeasure n₁ n₂ d (weightedMean v (meanSlice X')) W)
      (fun _ _ _ ↦ measurable_const) X hS_meas]
  rcases hcov : stableCov (covSlice X) lam0 k with ⟨W, s₁⟩
  rcases hmean : stableMean (meanSlice X) (stableCovEst W) lam0 k R with ⟨v, s₂⟩
  dsimp only; rw [bhsPTRGate_def, lintegral_map (measurable_option_unit _)
    (measurable_of_countable _), bhsPTR_def, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac' _ (measurable_of_countable _),
    lintegral_dirac' _ (measurable_of_countable _)]; simp [smul_eq_mul, hmean]
/-- `unboundedGaussianSampler` outputs a probability measure whenever `0 < n₂`. -/
theorem isProbabilityMeasure_unboundedGaussianSampler {n₁ n₂ d : ℕ} (hn₂ : 0 < n₂)
    (Δ lam0 : ℝ) (k M : ℕ) (ε δ : ℝ) (X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (unboundedGaussianSampler Δ lam0 k M ε δ X) := by
  have := isProbabilityMeasure_uniformRefSetMeasure n₁ M; refine ⟨?_⟩
  rw [unboundedGaussianSampler_def,
    Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]
  have h1 : ∀ R : Finset (Fin n₁),
      unboundedGaussianSamplerGivenRef Δ lam0 k ε δ R X Set.univ = 1 := fun R ↦ by
    rw [unboundedGaussianSamplerGivenRef_apply Δ lam0 k ε δ R X MeasurableSet.univ]
    have hp := ptrPassProb_mem_Icc Δ (ε / 3) (δ / 6) ((max (stableCov (covSlice X) lam0 k).2
      (stableMean (meanSlice X) (stableCovEst (stableCov (covSlice X) lam0 k).1)
        lam0 k R).2 : ℕ) : ℝ)
    have hprob_s := isProbabilityMeasure_sphericalReleaseMeasure (n₁ := n₁) hn₂
      (weightedMean (stableMean (meanSlice X) (stableCovEst (stableCov (covSlice X) lam0 k).1)
        lam0 k R).1 (meanSlice X)) (stableCov (covSlice X) lam0 k).1
    simp only [Set.preimage_univ, hprob_s.measure_univ, Set.indicator_univ, mul_one,
      ← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2), add_sub_cancel, ENNReal.ofReal_one]
  simp [h1]

private lemma unboundedGaussianSampler_eq_idealSphericalRelease_of_events {n₁ n₂ d k M : ℕ}
    {μ : EuclideanSpace ℝ (Fin d)} {S_cov : Matrix (Fin d) (Fin d) ℝ} {Δ lam0 ε δ : ℝ}
    {X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)} (hS : S_cov.PosDef) (hk : 0 < k)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hlam0 : 0 ≤ lam0) (hE : utilityEventEStrong μ S_cov lam0 X) :
    unboundedGaussianSampler Δ lam0 k M ε δ X = idealSphericalRelease X := by
  have hcov := stableCov_uniform_of_events hS hk hn₂ hlam0 hE.2.1 hE.2.2
  have hW_eq : (stableCov (covSlice X) lam0 k).1 =
      Matrix.of fun a i ↦ (Real.sqrt (n₂ : ℝ))⁻¹ * (pairedDataset (covSlice X) i).ofLp a := by
    ext a i; change stableCovMatrixFromPaired (pairedDataset (covSlice X)) lam0 k a i = _
    rw [stableCovMatrixFromPaired_apply, hcov.1 i, Real.sqrt_inv]; rfl
  have hp0 : ptrPassProb Δ (ε / 3) (δ / 6) 0 = 1 := by rw [ptrPassProb_def]; split_ifs <;> simp_all
  have hgiven : ∀ R : Finset (Fin n₁),
      unboundedGaussianSamplerGivenRef Δ lam0 k ε δ R X = idealSphericalRelease X := fun R ↦ by
    have hmean := stableMean_uniform_of_events_strong hS hk hn₁ hn₂ hlam0 hE R; ext S hS_meas
    rw [unboundedGaussianSamplerGivenRef_apply Δ lam0 k ε δ R X hS_meas,
      show ((max (stableCov (covSlice X) lam0 k).2 (stableMean (meanSlice X) (stableCovEst
        (stableCov (covSlice X) lam0 k).1) lam0 k R).2 : ℕ) : ℝ) = 0 by simp [hcov.2.2, hmean.2.2],
      hp0, sub_self, ENNReal.ofReal_one, ENNReal.ofReal_zero, one_mul, zero_mul, add_zero,
      hmean.2.1, hW_eq, idealSphericalRelease_def, Measure.map_apply measurable_option_some_local
        hS_meas]
  have := isProbabilityMeasure_uniformRefSetMeasure n₁ M
  rw [unboundedGaussianSampler_def]; simp_rw [hgiven]; ext S hS_meas
  rw [Measure.bind_apply hS_meas measurable_const.aemeasurable, lintegral_const, measure_univ,
    mul_one]

/-! #### Measurability of Release and Sampler Kernels -/

private lemma measurable_sphericalReleaseMeasure_uncurry {n₁ n₂ d : ℕ} :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin n₂) ℝ ↦
      sphericalReleaseMeasure n₁ n₂ d p.1 p.2 := by
  refine Measure.measurable_of_measurable_coe _ fun S hS_meas ↦ ?_
  let f : (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin n₂) ℝ) ×
      sphere (0 : EuclideanSpace ℝ (Fin n₂)) 1 → EuclideanSpace ℝ (Fin d) :=
    fun q ↦ q.1.1 + Real.sqrt ((1 - 1 / (n₁ : ℝ)) * (n₂ : ℝ)) • q.1.2.toEuclideanLin q.2.1
  have hf_meas : Measurable f := by
    have hmat : Measurable fun q : (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin n₂) ℝ) ×
        sphere (0 : EuclideanSpace ℝ (Fin n₂)) 1 ↦ q.1.2 := measurable_snd.comp measurable_fst
    have hlin : Measurable fun q : (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin n₂) ℝ) ×
        sphere (0 : EuclideanSpace ℝ (Fin n₂)) 1 ↦ q.1.2.toEuclideanLin q.2.1 := by
      rw [show (fun q : (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin n₂) ℝ) ×
            sphere (0 : EuclideanSpace ℝ (Fin n₂)) 1 ↦ q.1.2.toEuclideanLin q.2.1) =
          fun q ↦ WithLp.toLp 2 fun a : Fin d ↦ ∑ i : Fin n₂, q.1.2 a i * (q.2.1).ofLp i by
        ext q a; rfl]
      refine (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp (Measurable.of_eval fun a ↦
        Finset.measurable_sum _ fun i _ ↦ ?_)
      exact ((measurable_pi_apply i).comp ((measurable_pi_apply a).comp hmat)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
          (measurable_subtype_coe.comp measurable_snd))
    exact (measurable_fst.comp measurable_fst).add
      (Measurable.const_smul hlin (Real.sqrt ((1 - 1 / (n₁ : ℝ)) * (n₂ : ℝ))))
  have h_eq : (fun p : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin n₂) ℝ ↦
        sphericalReleaseMeasure n₁ n₂ d p.1 p.2 S) =
      fun p ↦ ∫⁻ z, S.indicator 1 (f (p, z)) ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n₂)) := by
    ext p; have hslice : Measurable fun z ↦ f (p, z) :=
      hf_meas.comp (measurable_const.prodMk measurable_id)
    rw [sphericalReleaseMeasure_def, Measure.map_apply hslice hS_meas,
      ← lintegral_indicator_one (hslice hS_meas)]; rfl
  rw [h_eq]; exact (Measurable.indicator measurable_const (hf_meas hS_meas)).lintegral_prod_right'

private lemma measurable_idealSphericalRelease {n₁ n₂ d : ℕ} :
    Measurable (idealSphericalRelease (n₁ := n₁) (n₂ := n₂) (d := d)) := by
  have hW_m : Measurable fun X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d) ↦
      Matrix.of fun a i ↦ (Real.sqrt (n₂ : ℝ))⁻¹ * (pairedDataset (covSlice X) i).ofLp a :=
    Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ by
      simp only [pairedDataset_apply, covSlice_apply]; fun_prop
  have hμ_m : Measurable fun X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d) ↦
      empiricalMean (meanSlice X) := by simp only [empiricalMean_def, meanSlice_apply]; fun_prop
  refine Measure.measurable_of_measurable_coe _ fun S hS_meas ↦ ?_
  have hS' : MeasurableSet (Option.some ⁻¹' S) := hS_meas
  rw [show (fun X ↦ idealSphericalRelease X S) = fun X ↦
      sphericalReleaseMeasure n₁ n₂ d (empiricalMean (meanSlice X))
        (Matrix.of fun a i ↦ (Real.sqrt (n₂ : ℝ))⁻¹ * (pairedDataset (covSlice X) i).ofLp a)
        (Option.some ⁻¹' S) from funext fun X ↦
    Measure.map_apply measurable_option_some_local hS_meas]
  exact (Measure.measurable_coe hS').comp ((measurable_sphericalReleaseMeasure_uncurry
    (n₁ := n₁) (n₂ := n₂) (d := d)).comp (hμ_m.prodMk hW_m))

private lemma bind_gaussianDatasetMeasure_idealSphericalRelease {n₁ n₂ d : ℕ}
    {μ : EuclideanSpace ℝ (Fin d)} {S_cov : Matrix (Fin d) (Fin d) ℝ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hS : S_cov.PosSemidef) :
    (gaussianDatasetMeasure (n₁ + 2 * n₂) d μ S_cov).bind idealSphericalRelease =
      (multivariateGaussian μ S_cov).map Option.some := by
  have := isProbabilityMeasure_gaussianDatasetMeasure (n₁ + 2 * n₂) d μ S_cov
  have : Nontrivial (EuclideanSpace ℝ (Fin n₂)) := ⟨⟨0, EuclideanSpace.single ⟨0, hn₂⟩ 1,
    fun h ↦ by simpa using congrArg (fun x ↦ x ⟨0, hn₂⟩) h⟩⟩
  let P_X := gaussianDatasetMeasure (n₁ + 2 * n₂) d μ S_cov
  let P_z := uniformSphereMeasure (EuclideanSpace ℝ (Fin n₂)); let P := P_X.prod P_z
  have hX_meas : Measurable (fun X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d) ↦
      (meanSlice X, pairedDataset (covSlice X))) :=
    measurable_meanSlice.prodMk measurable_pairedDataset_covSlice
  let Φ : (Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)) ×
      sphere (0 : EuclideanSpace ℝ (Fin n₂)) 1 → EuclideanSpace ℝ (Fin d) := fun ω ↦
    empiricalMean (meanSlice ω.1) + Real.sqrt ((1 - 1 / (n₁ : ℝ)) * (n₂ : ℝ)) •
      (Matrix.of fun a i ↦ (Real.sqrt (n₂ : ℝ))⁻¹ *
        (pairedDataset (covSlice ω.1) i).ofLp a).toEuclideanLin ω.2.1
  have hΦ_eq : Φ = fun ω ↦ (n₁ : ℝ)⁻¹ • ∑ i : Fin n₁, meanSlice ω.1 i +
      Real.sqrt (1 - 1 / (n₁ : ℝ)) • ∑ j : Fin n₂, (ω.2.1 j) • pairedDataset (covSlice ω.1) j := by
    ext ω a
    have hn₂_ne : Real.sqrt (n₂ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn₂)).ne'
    have h1n₁ : 0 ≤ 1 - 1 / (n₁ : ℝ) := by
      rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr hn₁)]; exact Nat.one_le_cast.mpr hn₁
    simp only [Φ, empiricalMean_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      WithLp.ofLp_sum, Finset.sum_apply, Real.sqrt_mul h1n₁]
    congr 1; rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show Real.sqrt (1 - 1 / (n₁ : ℝ)) * Real.sqrt (n₂ : ℝ) *
          ((Real.sqrt (n₂ : ℝ))⁻¹ * (pairedDataset (covSlice ω.1) j).ofLp a * ω.2.1 j) =
        Real.sqrt (1 - 1 / (n₁ : ℝ)) * (Real.sqrt (n₂ : ℝ) * (Real.sqrt (n₂ : ℝ))⁻¹) *
          (ω.2.1 j * (pairedDataset (covSlice ω.1) j).ofLp a) by ring,
      mul_inv_cancel₀ hn₂_ne, mul_one]
  have hΦ_meas : Measurable Φ := by
    rw [hΦ_eq]
    exact (Measurable.const_smul (Finset.measurable_sum _ fun i _ ↦
      (measurable_pi_apply (⟨i.1, by omega⟩ : Fin (n₁ + 2 * n₂))).comp measurable_fst)
        (n₁ : ℝ)⁻¹).add (Measurable.const_smul (Finset.measurable_sum _ fun j _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp
        (measurable_subtype_coe.comp measurable_snd)).smul
        ((measurable_pi_apply j).comp (measurable_pairedDataset_covSlice.comp measurable_fst)))
      (Real.sqrt (1 - 1 / (n₁ : ℝ))))
  let Q₁ := Measure.pi fun _ : Fin n₁ ↦ multivariateGaussian μ S_cov
  let Q₂ := Measure.pi fun _ : Fin n₂ ↦ multivariateGaussian 0 S_cov
  let tri : (Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)) ×
      sphere (0 : EuclideanSpace ℝ (Fin n₂)) 1 → (Fin n₁ → EuclideanSpace ℝ (Fin d)) ×
        (sphere (0 : EuclideanSpace ℝ (Fin n₂)) 1 × (Fin n₂ → EuclideanSpace ℝ (Fin d))) :=
    fun ω ↦ (meanSlice ω.1, (ω.2, pairedDataset (covSlice ω.1)))
  have htri_meas : Measurable tri := (measurable_meanSlice.comp measurable_fst).prodMk
    (measurable_snd.prodMk (measurable_pairedDataset_covSlice.comp measurable_fst))
  have hmap_triple : P.map tri = Q₁.prod (P_z.prod Q₂) := by
    have h1 : P.map (Prod.map (fun X ↦ (meanSlice X, pairedDataset (covSlice X))) id) =
        (Q₁.prod Q₂).prod P_z := by
      have hpm := Measure.map_prod_map P_X P_z hX_meas measurable_id
      rw [map_meanSlice_prod_pairedDataset_covSlice hS, Measure.map_id] at hpm; exact hpm.symm
    change P.map ((Prod.map id Prod.swap ∘ (MeasurableEquiv.prodAssoc : _ ≃ᵐ _)) ∘
      Prod.map (fun X ↦ (meanSlice X, pairedDataset (covSlice X))) id) = _
    rw [← Measure.map_map ((measurable_id.prodMap measurable_swap).comp
        MeasurableEquiv.prodAssoc.measurable) (hX_meas.prodMap measurable_id), h1,
      ← Measure.map_map (measurable_id.prodMap measurable_swap)
        MeasurableEquiv.prodAssoc.measurable, (measurePreserving_prodAssoc Q₁ Q₂ P_z).map_eq,
      ← Measure.map_prod_map Q₁ (Q₂.prod P_z) measurable_id measurable_swap, Measure.map_id,
      Measure.prod_swap]
  have hX_law : ∀ i : Fin n₁,
      HasLaw (fun ω ↦ meanSlice ω.1 i) (multivariateGaussian μ S_cov) P := fun i ↦
    (HasLaw.mk (measurable_pi_apply (⟨i.1, by omega⟩ : Fin (n₁ + 2 * n₂))).aemeasurable
      (measurePreserving_eval (fun _ : Fin (n₁ + 2 * n₂) ↦ multivariateGaussian μ S_cov)
        ⟨i.1, by omega⟩).map_eq
      : HasLaw (fun X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d) ↦ meanSlice X i)
          (multivariateGaussian μ S_cov) P_X).fun_comp
      ⟨measurable_fst.aemeasurable, measurePreserving_fst.map_eq⟩
  have hX_m : P.map (fun ω ↦ meanSlice ω.1) = Q₁ := by
    change P.map (Prod.fst ∘ tri) = Q₁
    rw [← Measure.map_map measurable_fst htri_meas, hmap_triple]; exact measurePreserving_fst.map_eq
  have hzY_m : P.map (fun ω ↦ (ω.2, pairedDataset (covSlice ω.1))) = P_z.prod Q₂ := by
    change P.map (Prod.snd ∘ tri) = P_z.prod Q₂
    rw [← Measure.map_map measurable_snd htri_meas, hmap_triple]; exact measurePreserving_snd.map_eq
  have hY_m : P.map (fun ω ↦ pairedDataset (covSlice ω.1)) = Q₂ := by
    change P.map ((fun X ↦ pairedDataset (covSlice X)) ∘ Prod.fst) = Q₂
    rw [← Measure.map_map measurable_pairedDataset_covSlice measurable_fst,
      measurePreserving_fst.map_eq, map_pairedDataset_covSlice hS]
  have hY_law : ∀ j : Fin n₂,
      HasLaw (fun ω ↦ pairedDataset (covSlice ω.1) j) (multivariateGaussian 0 S_cov) P :=
    fun j ↦ (hasLaw_pairedDataset_covSlice hS j).fun_comp
      ⟨measurable_fst.aemeasurable, measurePreserving_fst.map_eq⟩
  have hmY : Measurable fun ω : (Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)) ×
      sphere (0 : EuclideanSpace ℝ (Fin n₂)) 1 ↦ pairedDataset (covSlice ω.1) :=
    measurable_pairedDataset_covSlice.comp measurable_fst
  have hmX : Measurable fun ω : (Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)) ×
      sphere (0 : EuclideanSpace ℝ (Fin n₂)) 1 ↦ meanSlice ω.1 :=
    measurable_meanSlice.comp measurable_fst
  have hΦ_law : HasLaw Φ (multivariateGaussian μ S_cov) P := hΦ_eq ▸
    hasLaw_sampleMean_add_sphericalMix_multivariateGaussian hn₁
      ((iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hX_law i).aemeasurable).mpr
        (hX_m.trans (congrArg Measure.pi (funext fun i ↦ (hX_law i).map_eq.symm)))) hX_law
      ((iIndepFun_iff_map_fun_eq_pi_map fun j ↦ (hY_law j).aemeasurable).mpr
        (hY_m.trans (congrArg Measure.pi (funext fun j ↦ (hY_law j).map_eq.symm)))) hY_law
      measurable_snd.aemeasurable
      ((indepFun_iff_map_prod_eq_prod_map_map measurable_snd.aemeasurable hmY.aemeasurable).mpr
        (by rw [hzY_m, measurePreserving_snd.map_eq, hY_m]))
      ((indepFun_iff_map_prod_eq_prod_map_map hmX.aemeasurable
        (measurable_snd.prodMk hmY).aemeasurable).mpr (by rw [hmap_triple, hX_m, hzY_m])) hS
  ext S hS_meas; have hS' : MeasurableSet (Option.some ⁻¹' S) := hS_meas
  rw [Measure.bind_apply hS_meas measurable_idealSphericalRelease.aemeasurable,
    Measure.map_apply measurable_option_some_local hS_meas, ← hΦ_law.map_eq,
    Measure.map_apply hΦ_meas hS', Measure.prod_apply (hΦ_meas hS')]
  refine lintegral_congr fun X ↦ ?_
  have hslice : Measurable fun z ↦ Φ (X, z) := hΦ_meas.comp (measurable_const.prodMk measurable_id)
  rw [idealSphericalRelease_def, Measure.map_apply measurable_option_some_local hS_meas,
    sphericalReleaseMeasure_def, Measure.map_apply hslice hS']; rfl

private lemma measurable_posDefInvSqrt_fin {d : ℕ} :
    Measurable (Matrix.posDefInvSqrt : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) := by
  have hinv : Measurable (Inv.inv : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) := by
    rw [show (Inv.inv : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) =
        fun A ↦ A.det⁻¹ • A.adjugate by ext A i j; simp [Matrix.inv_def, Ring.inverse_eq_inv']]
    exact (continuous_id.matrix_det).measurable.inv.smul (continuous_id.matrix_adjugate).measurable
  let _ : DecidableEq (Fin d) := Classical.decEq (Fin d); exact hinv.comp CFC.measurable_sqrt

private lemma measurableSet_posDef_fin {d : ℕ} :
    MeasurableSet {A : Matrix (Fin d) (Fin d) ℝ | A.PosDef} := by
  rw [show {A : Matrix (Fin d) (Fin d) ℝ | A.PosDef} =
      {A : Matrix (Fin d) (Fin d) ℝ | A.PosSemidef} ∩ {A | A.det ≠ 0} by
    ext A; exact ⟨fun h ↦ ⟨h.posSemidef, h.det_pos.ne'⟩,
      fun ⟨h1, h2⟩ ↦ h1.posDef_iff_det_ne_zero.mpr h2⟩]
  exact isClosed_setOfPred_posSemidef.measurableSet.inter
    ((continuous_id.matrix_det).measurable (measurableSet_singleton 0)).compl

private lemma measurable_mahalanobisNormSq_uncurry {d : ℕ} :
    Measurable fun p : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      mahalanobisNormSq p.1 p.2 := by
  have hlin : Measurable fun p : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      p.1.posDefInvSqrt.toEuclideanLin p.2 := by
    refine (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp (Measurable.of_eval fun a ↦ ?_)
    change Measurable fun p : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      ∑ b : Fin d, p.1.posDefInvSqrt a b * p.2.ofLp b
    exact Finset.measurable_sum _ fun b _ ↦ ((measurable_pi_apply b).comp
      ((measurable_pi_apply a).comp (measurable_posDefInvSqrt_fin.comp measurable_fst))).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) b).continuous.measurable.comp measurable_snd)
  simp only [mahalanobisNormSq_def]; exact (continuous_norm.measurable.comp hlin).pow_const 2

private lemma measurable_finset_filter_const {α β : Type*} [MeasurableSpace α] [Finite β]
    [MeasurableSpace (Finset β)] (S : Finset β)
    {p : β → α → Prop} (hp : ∀ b, MeasurableSet {a | p b a}) [∀ b a, Decidable (p b a)] :
    Measurable fun a ↦ S.filter fun b ↦ p b a := by
  classical
  refine measurable_to_countable' fun T ↦ ?_
  have hpre : (fun a ↦ S.filter fun b ↦ p b a) ⁻¹' {T} =
      if T ⊆ S then (⋂ b ∈ T, {a | p b a}) ∩ (⋂ b ∈ S \ T, {a | ¬ p b a}) else ∅ := by
    ext a; by_cases hTS : T ⊆ S
    · simp only [hTS, ↓reduceIte, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
        Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_sdiff]
      refine ⟨fun h ↦ ⟨fun b hb ↦ by rw [← h] at hb; exact (Finset.mem_filter.mp hb).2,
        fun b ⟨hbS, hbT⟩ hpba ↦ hbT (by rw [← h]; exact Finset.mem_filter.mpr ⟨hbS, hpba⟩)⟩,
        fun ⟨h1, h2⟩ ↦ Finset.ext fun b ↦ ⟨fun hb ↦ by_contra fun hbT ↦
          let ⟨hbS, hpba⟩ := Finset.mem_filter.mp hb; h2 b ⟨hbS, hbT⟩ hpba,
          fun hbT ↦ Finset.mem_filter.mpr ⟨hTS hbT, h1 b hbT⟩⟩⟩
    · simp only [hTS, ↓reduceIte, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false]; exact fun h ↦ hTS (h ▸ Finset.filter_subset _ _)
  rw [hpre]; split_ifs
  · exact (MeasurableSet.biInter T.countable_toSet fun b _ ↦ hp b).inter
      (MeasurableSet.biInter (S \ T).countable_toSet fun b _ ↦ (hp b).compl)
  · exact MeasurableSet.empty

private lemma measurable_largestGoodSubset {m d : ℕ} (lam : ℝ) :
    Measurable (fun Y : Fin m → EuclideanSpace ℝ (Fin d) ↦ largestGoodSubset Y lam) := by
  have hstep : ∀ S : Finset (Fin m),
      Measurable fun Y : Fin m → EuclideanSpace ℝ (Fin d) ↦ largestGoodSubsetStep Y lam S :=
    fun S ↦ let hA := measurable_subsetSecondMoment (d := d) S; Measurable.ite
      (measurableSet_posDef_fin.preimage hA) (measurable_finset_filter_const S fun i ↦
        measurableSet_le (measurable_mahalanobisNormSq_uncurry.comp
          (hA.prodMk (measurable_pi_apply i))) measurable_const) measurable_const
  have hiter : ∀ t : ℕ, Measurable fun Y : Fin m → EuclideanSpace ℝ (Fin d) ↦
      (largestGoodSubsetStep Y lam)^[t] Finset.univ := fun t ↦ by
    induction t with
    | zero => exact measurable_const
    | succ t ih =>
      rw [show (fun Y : Fin m → EuclideanSpace ℝ (Fin d) ↦
          (largestGoodSubsetStep Y lam)^[t + 1] Finset.univ) = fun Y ↦ largestGoodSubsetStep Y lam
            ((largestGoodSubsetStep Y lam)^[t] Finset.univ) from
        funext fun Y ↦ Function.iterate_succ_apply' _ t Finset.univ]
      refine measurable_to_countable' fun T ↦ ?_
      rw [show (fun Y : Fin m → EuclideanSpace ℝ (Fin d) ↦ largestGoodSubsetStep Y lam
            ((largestGoodSubsetStep Y lam)^[t] Finset.univ)) ⁻¹' {T} = ⋃ S : Finset (Fin m),
            ((fun Y ↦ (largestGoodSubsetStep Y lam)^[t] Finset.univ) ⁻¹' {S}) ∩
              ((fun Y ↦ largestGoodSubsetStep Y lam S) ⁻¹' {T}) by ext Y; simp]
      exact MeasurableSet.iUnion fun S ↦
        (ih (measurableSet_singleton S)).inter (hstep S (measurableSet_singleton T))
  exact hiter m

private lemma measurable_inf'_range_score {α : Type*} [MeasurableSpace α] {k m : ℕ}
    {S : ℕ → α → Finset (Fin m)} (hS : ∀ ℓ, Measurable (S ℓ)) :
    Measurable fun a ↦ min k ((Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
      fun ℓ ↦ m - (S ℓ a).card + ℓ) := by
  let F : (Fin (k + 1) → Finset (Fin m)) → ℕ := fun f ↦ min k ((Finset.range (k + 1)).inf'
    Finset.nonempty_range_add_one fun ℓ ↦ if h : ℓ < k + 1 then m - (f ⟨ℓ, h⟩).card + ℓ else 0)
  rw [show (fun a ↦ min k ((Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
      fun ℓ ↦ m - (S ℓ a).card + ℓ)) = F ∘ fun a (ℓ : Fin (k + 1)) ↦ S ℓ.1 a by
    ext a; dsimp only [F, Function.comp_apply]; congr 1
    exact Finset.inf'_congr Finset.nonempty_range_add_one rfl fun ℓ hℓ ↦ by
      rw [Finset.mem_range] at hℓ; simp [hℓ]]
  exact (measurable_of_countable F).comp (Measurable.of_eval fun ℓ ↦ hS ℓ.1)

private lemma measurable_stableCov_components {n₁ n₂ d k : ℕ} (lam0 : ℝ) :
    Measurable (fun X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d) ↦
        (stableCov (covSlice X) lam0 k).1) ∧
      Measurable (fun X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d) ↦
        (stableCov (covSlice X) lam0 k).2) := by
  have hsub : ∀ ℓ : ℕ, Measurable fun X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d) ↦
      stableCovSubset (pairedDataset (covSlice X)) lam0 k ℓ :=
    fun ℓ ↦ (measurable_largestGoodSubset _).comp measurable_pairedDataset_covSlice
  have hw : ∀ i : Fin n₂, Measurable fun X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d) ↦
      stableCovWeightFromPaired (pairedDataset (covSlice X)) lam0 k i := fun i ↦
    measurable_const.mul (Finset.measurable_sum _ fun ℓ _ ↦ (measurable_of_countable
      fun S : Finset (Fin n₂) ↦ if i ∈ S then (1 : ℝ) else 0).comp (hsub ℓ))
  exact ⟨Measurable.of_eval fun a ↦ Measurable.of_eval fun i ↦
    (Real.continuous_sqrt.measurable.comp (hw i)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.measurable.comp
        ((measurable_pi_apply i).comp measurable_pairedDataset_covSlice)),
    measurable_inf'_range_score hsub⟩

private lemma measurable_stableMean_uncurry {n₁ d k : ℕ} (lam0 : ℝ) (R : Finset (Fin n₁)) :
    Measurable (fun p : (Fin n₁ → EuclideanSpace ℝ (Fin d)) × Matrix (Fin d) (Fin d) ℝ ↦
        weightedMean (stableMean p.1 p.2 lam0 k R).1 p.1) ∧
      Measurable (fun p : (Fin n₁ → EuclideanSpace ℝ (Fin d)) × Matrix (Fin d) (Fin d) ℝ ↦
        (stableMean p.1 p.2 lam0 k R).2) := by
  have hsub : ∀ ℓ : ℕ, Measurable fun p :
      (Fin n₁ → EuclideanSpace ℝ (Fin d)) × Matrix (Fin d) (Fin d) ℝ ↦
      stableMeanSubset p.1 p.2 lam0 k R ℓ := fun ℓ ↦
    measurable_finset_filter_const Finset.univ fun i ↦
      ((measurable_of_countable fun S : Finset (Fin n₁) ↦ S.card).comp
        (measurable_finset_filter_const R fun j ↦ measurableSet_le
          (measurable_mahalanobisNormSq_uncurry.comp (measurable_snd.prodMk
            (((measurable_pi_apply i).comp measurable_fst).sub
              ((measurable_pi_apply j).comp measurable_fst)))) measurable_const)) measurableSet_Ici
  have hcnt : ∀ i : Fin n₁, Measurable fun p :
      (Fin n₁ → EuclideanSpace ℝ (Fin d)) × Matrix (Fin d) (Fin d) ℝ ↦
      stableMeanCount p.1 p.2 lam0 k R i := fun i ↦ Finset.measurable_sum _ fun ℓ _ ↦
    (measurable_of_countable fun S : Finset (Fin n₁) ↦ if i ∈ S then 1 else 0).comp (hsub ℓ)
  have hZ := Finset.measurable_sum Finset.univ fun i _ ↦ hcnt i
  exact ⟨Finset.measurable_sum _ fun i _ ↦ (Measurable.ite (hZ (measurableSet_singleton 0))
    measurable_const (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (hcnt i)).div
      ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hZ))).smul
    ((measurable_pi_apply i).comp measurable_fst), measurable_inf'_range_score hsub⟩

private lemma measurable_of_ptr_release_formula {α : Type*} [MeasurableSpace α] {n₁ n₂ d : ℕ}
    (Δ ε δ : ℝ) {s : α → ℕ} {μ_hat : α → EuclideanSpace ℝ (Fin d)}
    {W : α → Matrix (Fin d) (Fin n₂) ℝ} (hs : Measurable s) (hμ : Measurable μ_hat)
    (hW : Measurable W) {K : α → Measure (Option (EuclideanSpace ℝ (Fin d)))}
    (hK : ∀ x {S : Set (Option (EuclideanSpace ℝ (Fin d)))}, MeasurableSet S →
      K x S = ENNReal.ofReal (ptrPassProb Δ ε δ (s x : ℝ)) *
          sphericalReleaseMeasure n₁ n₂ d (μ_hat x) (W x) (Option.some ⁻¹' S) +
        ENNReal.ofReal (1 - ptrPassProb Δ ε δ (s x : ℝ)) *
          S.indicator (fun _ ↦ (1 : ℝ≥0∞)) none) : Measurable K := by
  refine Measure.measurable_of_measurable_coe _ fun S hS_meas ↦ ?_
  have hS' : MeasurableSet (Option.some ⁻¹' S) := hS_meas
  have hp := (measurable_of_countable fun m : ℕ ↦ ptrPassProb Δ ε δ (m : ℝ)).comp hs
  have hrel := (Measure.measurable_coe hS').comp ((measurable_sphericalReleaseMeasure_uncurry
    (n₁ := n₁) (n₂ := n₂) (d := d)).comp (hμ.prodMk hW))
  rw [funext fun x ↦ hK x hS_meas]
  exact ((ENNReal.measurable_ofReal.comp hp).mul hrel).add
    ((ENNReal.measurable_ofReal.comp (measurable_const.sub hp)).mul measurable_const)

private lemma measurable_unboundedGaussianSamplerGivenRef {n₁ n₂ d : ℕ}
    (Δ lam0 : ℝ) (k : ℕ) (ε δ : ℝ) (R : Finset (Fin n₁)) : Measurable
    (unboundedGaussianSamplerGivenRef (n₁ := n₁) (n₂ := n₂) (d := d) Δ lam0 k ε δ R) := by
  have hcov := measurable_stableCov_components (n₁ := n₁) (n₂ := n₂) (d := d) (k := k) lam0
  have hShat : Measurable fun X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d) ↦
      stableCovEst (stableCov (covSlice X) lam0 k).1 := by
    refine Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ ?_
    rw [show (fun X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d) ↦
          stableCovEst (stableCov (covSlice X) lam0 k).1 a b) = fun X ↦ ∑ i : Fin n₂,
          (stableCov (covSlice X) lam0 k).1 a i * (stableCov (covSlice X) lam0 k).1 b i by
      ext X; simp [stableCovEst_def, Matrix.mul_apply]]
    exact Finset.measurable_sum _ fun i _ ↦
      ((measurable_pi_apply i).comp ((measurable_pi_apply a).comp hcov.1)).mul
        ((measurable_pi_apply i).comp ((measurable_pi_apply b).comp hcov.1))
  have hmean := measurable_stableMean_uncurry (n₁ := n₁) (d := d) (k := k) lam0 R
  have hpair := Measurable.prodMk measurable_meanSlice hShat
  have hs := (measurable_of_countable fun p : ℕ × ℕ ↦ max p.1 p.2).comp
    (hcov.2.prodMk (hmean.2.comp hpair))
  exact measurable_of_ptr_release_formula Δ (ε / 3) (δ / 6) hs (hmean.1.comp hpair) hcov.1
    fun X _ hS_meas ↦ unboundedGaussianSamplerGivenRef_apply Δ lam0 k ε δ R X hS_meas

/-- Measurability of the `unboundedGaussianSampler` Markov kernel. -/
theorem measurable_unboundedGaussianSampler {n₁ n₂ d : ℕ}
    (Δ lam0 : ℝ) (k M : ℕ) (ε δ : ℝ) : Measurable
    (unboundedGaussianSampler (n₁ := n₁) (n₂ := n₂) (d := d) Δ lam0 k M ε δ) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS_meas ↦ ?_
  rw [show (fun X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d) ↦
        unboundedGaussianSampler Δ lam0 k M ε δ X S) =
      let U := (Finset.univ : Finset (Fin n₁)).powersetCard (min M n₁)
      fun X ↦ (U.card : ℝ≥0∞)⁻¹ *
        ∑ R ∈ U, unboundedGaussianSamplerGivenRef Δ lam0 k ε δ R X S by
    ext X; rw [unboundedGaussianSampler_def, Measure.bind_apply hS_meas
      (measurable_of_countable _).aemeasurable, uniformRefSetMeasure_def, lintegral_smul_measure,
      lintegral_finsetSum_measure]; simp [smul_eq_mul]]
  exact measurable_const.mul (Finset.measurable_sum _ fun R _ ↦
    (Measure.measurable_coe hS_meas).comp
      (measurable_unboundedGaussianSamplerGivenRef Δ lam0 k ε δ R))

/-- **Theorem 4.8 (`sampling_algo.tex`, lines 224–229)**: for an i.i.d. dataset
$X \sim \mathcal{N}(\mu, \Sigma)^{\otimes (n_1 + 2 n_2)}$ with $\Sigma \succ 0$, $n_1 \ge 1$,
$k \ge 1$, $n_2 \ge c_{\mathrm{cov}}(d + \log(6 / \alpha))$, and
$\lambda_0 \ge 12 d + 24\sqrt{d\log(3 n / \alpha)} + 24\log(3 n / \alpha)$, the output distribution
of Algorithm 2 (`unboundedGaussianSampler`) is within total variation distance $\alpha$ of
`Option.some` applied to $\mathcal{N}(\mu, \Sigma)$. -/
theorem uti_guarantee {n₁ n₂ d k M : ℕ} {μ : EuclideanSpace ℝ (Fin d)}
    {S_cov : Matrix (Fin d) (Fin d) ℝ} {Δ lam0 ε δ α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hn₁ : 0 < n₁) (hk : 0 < k) (hS : S_cov.PosDef)
    (hn₂ : c_uti_cov * ((d : ℝ) + Real.log (6 / α)) ≤ (n₂ : ℝ))
    (hlam0 : 12 * (d : ℝ) +
        24 * Real.sqrt ((d : ℝ) * Real.log (3 * ((n₁ + 2 * n₂ : ℕ) : ℝ) / α)) +
        24 * Real.log (3 * ((n₁ + 2 * n₂ : ℕ) : ℝ) / α) ≤ lam0) :
    dTV ((gaussianDatasetMeasure (n₁ + 2 * n₂) d μ S_cov).bind
          (unboundedGaussianSampler Δ lam0 k M ε δ))
        ((multivariateGaussian μ S_cov).map Option.some) ≤ α := by
  have := isProbabilityMeasure_gaussianDatasetMeasure (n₁ + 2 * n₂) d μ S_cov
  have hn₂_pos := pos_n₂_of_cov_bound hα0 hα1 hn₂; have hn : 0 < n₁ + 2 * n₂ := by omega
  have hlam0_nn := nonneg_lam0_of_bound (d := d) (by norm_num) (by norm_num) hα0 hα1 hn hlam0
  have _ : ∀ X, IsProbabilityMeasure
      (unboundedGaussianSampler (n₁ := n₁) (n₂ := n₂) (d := d) Δ lam0 k M ε δ X) :=
    fun X ↦ isProbabilityMeasure_unboundedGaussianSampler hn₂_pos Δ lam0 k M ε δ X
  have _ : ∀ X, IsProbabilityMeasure (idealSphericalRelease (n₁ := n₁) (n₂ := n₂) (d := d) X) :=
    fun X ↦ (Measure.isProbabilityMeasure_map_iff measurable_option_some_local.aemeasurable).mpr
      (isProbabilityMeasure_sphericalReleaseMeasure (n₁ := n₁) hn₂_pos _ _)
  rw [← bind_gaussianDatasetMeasure_idealSphericalRelease hn₁ hn₂_pos hS.posSemidef]
  have hK1 := measurable_unboundedGaussianSampler (n₁ := n₁) (n₂ := n₂) (d := d) Δ lam0 k M ε δ
  have hK2 := measurable_idealSphericalRelease (n₁ := n₁) (n₂ := n₂) (d := d)
  set P := gaussianDatasetMeasure (n₁ + 2 * n₂) d μ S_cov
  set E : Set (Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)) :=
    {X | utilityEventCore μ S_cov lam0 X}
  have hdtv : dTV (P.bind (unboundedGaussianSampler Δ lam0 k M ε δ))
      (P.bind idealSphericalRelease) ≤ P.real Eᶜ := by
    have _ : IsProbabilityMeasure (P.bind (unboundedGaussianSampler Δ lam0 k M ε δ)) :=
      ⟨by rw [Measure.bind_apply MeasurableSet.univ hK1.aemeasurable]; simp⟩
    have _ : IsProbabilityMeasure (P.bind idealSphericalRelease) :=
      ⟨by rw [Measure.bind_apply MeasurableSet.univ hK2.aemeasurable]; simp⟩
    rw [dTV_le_iff measureReal_nonneg]; intro S hS_m
    have hE := measurableSet_utilityEventCore (n₁ := n₁) (n₂ := n₂) μ S_cov lam0
    have hle_enn : (P.bind (unboundedGaussianSampler Δ lam0 k M ε δ)) S ≤
        (P.bind idealSphericalRelease) S + P Eᶜ := by
      rw [Measure.bind_apply hS_m hK1.aemeasurable, Measure.bind_apply hS_m hK2.aemeasurable]
      have hpt : ∀ X, unboundedGaussianSampler Δ lam0 k M ε δ X S ≤
          idealSphericalRelease X S + Eᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) X := fun X ↦ by
        by_cases hx : X ∈ E
        · rw [unboundedGaussianSampler_eq_idealSphericalRelease_of_events hS hk hn₁ hn₂_pos
            hlam0_nn ⟨hx.1, hx.2.1, utilityEventE3Core_imp_E3 hS hx.2.2⟩]; exact le_self_add
        · have hxc : X ∈ Eᶜ := hx; rw [Set.indicator_of_mem hxc]
          exact (prob_le_one (μ := unboundedGaussianSampler Δ lam0 k M ε δ X)).trans le_add_self
      calc ∫⁻ X, unboundedGaussianSampler Δ lam0 k M ε δ X S ∂P
        _ ≤ ∫⁻ X, (idealSphericalRelease X S + Eᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) X) ∂P :=
          lintegral_mono hpt
        _ = ∫⁻ X, idealSphericalRelease X S ∂P + ∫⁻ X, Eᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) X ∂P :=
          lintegral_add_right _ (measurable_const.indicator hE.compl)
        _ = _ := by rw [lintegral_indicator_const hE.compl, one_mul]
    have htoReal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hle_enn
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htoReal
    simp only [Measure.real_def] at htoReal ⊢; linarith
  have hcompl_le : P.real Eᶜ ≤ α := by
    rw [measureReal_compl (measurableSet_utilityEventCore μ S_cov lam0), probReal_univ]
    linarith [prob_utilityEventCore_ge (μ := μ) hα0 hα1 hS hn hn₂ hlam0]
  exact hdtv.trans hcompl_le
end MainUtilityTheorem
end Papers.arxiv_2503_01766
end
