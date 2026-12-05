module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eliezer da Silva, Arto Klami, Diego
   Mesquita, Iñigo Urteaga, "On the Identifiability of Tensor Ranks via Prior Predictive
   Matching", arXiv:2510.14523 (v2), https://arxiv.org/abs/2510.14523. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14523.Defs
public import Papers.arxiv_2510_14523.Parafac
public import Papers.arxiv_2510_14523.TensorTrainRepairs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Probability.Distributions.Gamma.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# Empirical Estimation Pipeline, TT SNR, Gamma Prior Moments, and Delta-Method Bias

Formalizes Section 5 (`sec:formal_pipeline`) and Appendix B (`app:comp_stat_est`) of
*On the Identifiability of Tensor Ranks via Prior Predictive Matching* (`arXiv:2510.14523v2`),
including repairs for local source discrepancies:

* **Empirical pipeline & mean normalization**: `empGlobalMean`, `empExactCov`, `empPureTerm`,
  `regRankEstimate`, `bootstrapMean`, `bootstrapSE`, `regShrinkageSE`, `meanNormPure`, and exact
  invariance bridges to `cpEstimator`, `tt_interior_rank_repair`, and TR (`meanNorm_cp_eq`,
  `cpEstimator_eq_meanNorm`, `meanNorm_tt_eq`, `ttInteriorRepaired_scale_invariant`,
  `meanNorm_tr_eq`, `meanNorm_tr_log_eq`).
* **TT SNR & Gamma prior moments**: `ttApproxVarCov`, `ttLeadingVarCov`,
  `ttApproxVarCov_eq_sub`, `ttLeadingSNR`, `ttPopulationPure_div_sqrt_leadingVar`,
  `ttExponentTypo`, `gamma_mean`, `gamma_var`, `gamma_second_moment`, `gamma_m2_over_mu_sq`,
  `gamma_fourth_moment`, `gamma_m4_over_mu_pow_four`, `disprove_gamma_fourth_moment_formula`,
  `gammaSNR_corrected`, `ttLeadingSNR_gammaMeasure_eq`,
  `disprove_paperGammaSNR_of_one_le_mu`, `disprove_paperGammaSNR_at_mu_one` via
  `TauCeti.Probability.integral_pow_gammaMeasure`.
* **Delta-method bias**: `ratioFun`, `hasDerivAt_ratioFun_fst`, `hasDerivAt_ratioFun_snd`,
  `hasDerivAt_ratioFun_fst_fst`, `hasDerivAt_ratioFun_snd_fst`, `hasDerivAt_ratioFun_fst_snd`,
  `hasDerivAt_ratioFun_snd_snd`, `ratioTaylor2`, `ratioTaylor2_derivs`,
  `deltaMethodTaylorMean_eq`, `deltaMethodBiasExpansion`, `deltaMethodBias_vs_paper_approx`.
-/

public section

namespace Papers.arxiv_2510_14523

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-! ### 1. Empirical Moment Pipeline and Regularization (`sec:formal_pipeline`, `app:cov_v_pure`) -/

section EmpiricalPipeline

/-- Empirical global mean of an observed tensor `Y`: `|Y|⁻¹ ∑_i Y_i`. -/
noncomputable def empGlobalMean {M : ℕ} {N : Fin M → ℕ} (Y : TensorIndex N → ℝ) : ℝ :=
  ((∏ m : Fin M, N m : ℕ) : ℝ)⁻¹ * ∑ i : TensorIndex N, Y i
theorem empGlobalMean_def {M : ℕ} {N : Fin M → ℕ} :
    empGlobalMean (N := N) = fun Y ↦ ((∏ m : Fin M, N m : ℕ) : ℝ)⁻¹ * ∑ i, Y i := by rfl
@[simp, grind =]
theorem empGlobalMean_apply {M : ℕ} {N : Fin M → ℕ} (Y : TensorIndex N → ℝ) :
    empGlobalMean Y = ((∏ m : Fin M, N m : ℕ) : ℝ)⁻¹ * ∑ i : TensorIndex N, Y i := by rfl

/-- The empirical global mean of a constant tensor equals that constant (`∀ m, 0 < N m`). -/
theorem empGlobalMean_const {M : ℕ} {N : Fin M → ℕ} (hN : ∀ m, 0 < N m) (c : ℝ) :
    empGlobalMean (fun _ : TensorIndex N ↦ c) = c := by
  have hcard : (Fintype.card (TensorIndex N) : ℝ) = ((∏ m : Fin M, N m : ℕ) : ℝ) := by
    simp only [Fintype.card_pi, Fintype.card_fin, Nat.cast_prod]
  have hne : ((∏ m : Fin M, N m : ℕ) : ℝ) ≠ 0 :=
    mod_cast (Finset.prod_pos fun m _ ↦ hN m).ne'
  rw [empGlobalMean_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
    inv_mul_cancel_left₀ hne]

/-- Shifting every tensor entry by `c` shifts `empGlobalMean` by `c`. -/
theorem empGlobalMean_add_const {M : ℕ} {N : Fin M → ℕ} (hN : ∀ m, 0 < N m)
    (Y : TensorIndex N → ℝ) (c : ℝ) :
    empGlobalMean (fun i ↦ Y i + c) = empGlobalMean Y + c := by
  rw [empGlobalMean_apply, Finset.sum_add_distrib, mul_add]
  exact congrArg (_ + ·) (empGlobalMean_const hN c)

/-- Empirical exact-sharing sample covariance from `n` paired entries. -/
noncomputable def empExactCov {M n : ℕ} {N : Fin M → ℕ} (Y : TensorIndex N → ℝ)
    (pairs : Fin n → TensorIndex N × TensorIndex N) : ℝ :=
  ((n : ℝ) - 1)⁻¹ *
    ∑ j : Fin n, (Y (pairs j).1 - empGlobalMean Y) * (Y (pairs j).2 - empGlobalMean Y)
theorem empExactCov_def {M n : ℕ} {N : Fin M → ℕ} :
    empExactCov (M := M) (n := n) (N := N) = fun Y pairs ↦ ((n : ℝ) - 1)⁻¹ *
      ∑ j : Fin n, (Y (pairs j).1 - empGlobalMean Y) * (Y (pairs j).2 - empGlobalMean Y) := by rfl
@[simp, grind =]
theorem empExactCov_apply {M n : ℕ} {N : Fin M → ℕ} (Y : TensorIndex N → ℝ)
    (pairs : Fin n → TensorIndex N × TensorIndex N) :
    empExactCov Y pairs = ((n : ℝ) - 1)⁻¹ *
      ∑ j : Fin n, (Y (pairs j).1 - empGlobalMean Y) * (Y (pairs j).2 - empGlobalMean Y) := by rfl

/-- Symmetry of `empExactCov` under swapping pair coordinates. -/
theorem empExactCov_symm {M n : ℕ} {N : Fin M → ℕ} (Y : TensorIndex N → ℝ)
    (pairs : Fin n → TensorIndex N × TensorIndex N) :
    empExactCov Y (fun j ↦ ((pairs j).2, (pairs j).1)) = empExactCov Y pairs := by
  simp only [empExactCov_apply]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)

/-- Shift invariance of `empExactCov` under adding a constant `c` (`∀ m, 0 < N m`). -/
theorem empExactCov_add_const {M n : ℕ} {N : Fin M → ℕ} (hN : ∀ m, 0 < N m)
    (Y : TensorIndex N → ℝ) (pairs : Fin n → TensorIndex N × TensorIndex N) (c : ℝ) :
    empExactCov (fun i ↦ Y i + c) pairs = empExactCov Y pairs := by
  simp only [empExactCov_apply, empGlobalMean_add_const hN Y c]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by ring)

/-- Empirical pure interaction term obtained from empirical covariances via Möbius inversion. -/
def empPureTerm {α : Type*} (C_hat : Finset α → ℝ) (S : Finset α) : ℝ := pureTerm C_hat S
theorem empPureTerm_def {α : Type*} :
    empPureTerm (α := α) = fun C_hat S ↦ pureTerm C_hat S := by rfl
@[simp, grind =]
theorem empPureTerm_apply {α : Type*} (C_hat : Finset α → ℝ) (S : Finset α) :
    empPureTerm C_hat S = pureTerm C_hat S := by rfl

/-- Empirical singleton pure term: `v̂_{p} = Ĉ_{p} - Ĉ_∅`. -/
theorem empPureTerm_singleton {α : Type*} (C_hat : Finset α → ℝ) (p : α) :
    empPureTerm C_hat {p} = C_hat {p} - C_hat ∅ := by rw [empPureTerm_apply, pureTerm_singleton]

/-- Empirical pairwise pure term: `v̂_{p, q} = Ĉ_{p, q} - Ĉ_{p} - Ĉ_{q} + Ĉ_∅`. -/
theorem empPureTerm_pair {α : Type*} [DecidableEq α] (C_hat : Finset α → ℝ)
    {p q : α} (hpq : p ≠ q) :
    empPureTerm C_hat {p, q} = C_hat {p, q} - C_hat {p} - C_hat {q} + C_hat ∅ := by
  rw [empPureTerm_apply, pureTerm_pair C_hat hpq]

/-- Regularized rank ratio estimator (Section 5, `sec:formal_pipeline`):
`sign(den) * (num / (|den| + eps))`. -/
noncomputable def regRankEstimate (num den eps : ℝ) : ℝ :=
  Real.sign den * (num / (|den| + eps))
theorem regRankEstimate_def :
    regRankEstimate = fun num den eps ↦ Real.sign den * (num / (|den| + eps)) := by rfl
@[simp, grind =]
theorem regRankEstimate_apply (num den eps : ℝ) :
    regRankEstimate num den eps = Real.sign den * (num / (|den| + eps)) := by rfl

/-- When `eps = 0` and `den > 0`, `regRankEstimate` reduces to `num / den`. -/
theorem regRankEstimate_zero_eps_of_pos (num : ℝ) {den : ℝ} (hden : 0 < den) :
    regRankEstimate num den 0 = num / den := by
  rw [regRankEstimate_apply, Real.sign_of_pos hden, one_mul, abs_of_pos hden, add_zero]

/-- When `den < 0`, `regRankEstimate` preserves the negative sign of `den`. -/
theorem regRankEstimate_neg_den (num : ℝ) {den : ℝ} (hden : den < 0) (eps : ℝ) :
    regRankEstimate num den eps = -(num / (-den + eps)) := by
  rw [regRankEstimate_apply, Real.sign_of_neg hden, abs_of_neg hden, neg_one_mul]

/-- Negative denominator with positive numerator and nonnegative `eps` yields negative output. -/
theorem regRankEstimate_neg_of_neg_den {num den eps : ℝ} (hnum : 0 < num) (hden : den < 0)
    (heps : 0 ≤ eps) : regRankEstimate num den eps < 0 := by
  rw [regRankEstimate_neg_den num hden eps, neg_lt_zero]
  exact div_pos hnum (by linarith)

/-- When `den = 0`, `regRankEstimate` evaluates to `0` by definition of `Real.sign 0 = 0`. -/
theorem regRankEstimate_den_zero (num eps : ℝ) : regRankEstimate num 0 eps = 0 := by
  simp [regRankEstimate_apply]

/-- Unregularized ratio identity for nonzero denominator `den ≠ 0`:
`regRankEstimate num den 0 = num / den`. -/
theorem regRankEstimate_zero_eps (num : ℝ) {den : ℝ} (hden : den ≠ 0) :
    regRankEstimate num den 0 = num / den := by
  rcases lt_or_gt_of_ne hden with hneg | hpos
  · rw [regRankEstimate_neg_den num hneg 0, add_zero, div_neg, neg_neg]
  · exact regRankEstimate_zero_eps_of_pos num hpos

private lemma real_sign_mul (a b : ℝ) : Real.sign (a * b) = Real.sign a * Real.sign b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [Real.sign_of_neg ha, Real.sign_of_neg hb,
      Real.sign_of_pos (mul_pos_of_neg_of_neg ha hb)]; ring
  · simp
  · rw [Real.sign_of_neg ha, Real.sign_of_pos hb,
      Real.sign_of_neg (mul_neg_of_neg_of_pos ha hb)]; ring
  · simp
  · simp
  · simp
  · rw [Real.sign_of_pos ha, Real.sign_of_neg hb,
      Real.sign_of_neg (mul_neg_of_pos_of_neg ha hb)]; ring
  · simp
  · rw [Real.sign_of_pos ha, Real.sign_of_pos hb, Real.sign_of_pos (mul_pos ha hb)]; ring

/-- Scaling homogeneity of `regRankEstimate` for any `c ≠ 0` and nonzero regularized
denominator `|den| + eps ≠ 0`. -/
theorem regRankEstimate_scale (num den eps : ℝ) (hden : |den| + eps ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    regRankEstimate (c * num) (c * den) (|c| * eps) = regRankEstimate num den eps := by
  rw [regRankEstimate_apply, regRankEstimate_apply, real_sign_mul, abs_mul, ← mul_add]
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · rw [Real.sign_of_neg hc_neg, abs_of_neg hc_neg]
    have hden' : |den| + eps ≠ 0 := hden
    field_simp [hc_neg.ne, hden']
  · rw [Real.sign_of_pos hc_pos, abs_of_pos hc_pos]
    field_simp [hc_pos.ne', hden]

/-- Bootstrap sample mean across `B` replicates. -/
noncomputable def bootstrapMean {B : ℕ} (xs : Fin B → ℝ) : ℝ := (B : ℝ)⁻¹ * ∑ b : Fin B, xs b
theorem bootstrapMean_def {B : ℕ} :
    bootstrapMean (B := B) = fun xs ↦ (B : ℝ)⁻¹ * ∑ b : Fin B, xs b := by rfl
@[simp, grind =]
theorem bootstrapMean_apply {B : ℕ} (xs : Fin B → ℝ) :
    bootstrapMean xs = (B : ℝ)⁻¹ * ∑ b : Fin B, xs b := by rfl

/-- Bootstrap standard error across `B` replicates (Section 5, `sec:formal_pipeline`). -/
noncomputable def bootstrapSE {B : ℕ} (xs : Fin B → ℝ) : ℝ :=
  Real.sqrt (((B : ℝ) - 1)⁻¹ * ∑ b : Fin B, (xs b - bootstrapMean xs) ^ 2)
theorem bootstrapSE_def {B : ℕ} : bootstrapSE (B := B) =
    fun xs ↦ Real.sqrt (((B : ℝ) - 1)⁻¹ * ∑ b : Fin B, (xs b - bootstrapMean xs) ^ 2) := by rfl
@[simp, grind =]
theorem bootstrapSE_apply {B : ℕ} (xs : Fin B → ℝ) : bootstrapSE xs =
    Real.sqrt (((B : ℝ) - 1)⁻¹ * ∑ b : Fin B, (xs b - bootstrapMean xs) ^ 2) := by rfl

/-- Data-driven regularization shrinkage term `ε_p = 1.96 * SE_boot(Den_p)`. -/
noncomputable def regShrinkageSE {B : ℕ} (dens : Fin B → ℝ) : ℝ := (1.96 : ℝ) * bootstrapSE dens
theorem regShrinkageSE_def {B : ℕ} :
    regShrinkageSE (B := B) = fun dens ↦ (1.96 : ℝ) * bootstrapSE dens := by rfl
@[simp, grind =]
theorem regShrinkageSE_apply {B : ℕ} (dens : Fin B → ℝ) :
    regShrinkageSE dens = (1.96 : ℝ) * bootstrapSE dens := by rfl

/-- Nonnegativity of `bootstrapSE` and `regShrinkageSE`. -/
theorem bootstrapSE_nonneg {B : ℕ} (xs : Fin B → ℝ) : 0 ≤ bootstrapSE xs := Real.sqrt_nonneg _

theorem regShrinkageSE_nonneg {B : ℕ} (dens : Fin B → ℝ) : 0 ≤ regShrinkageSE dens :=
  mul_nonneg (by norm_num) (bootstrapSE_nonneg dens)

/-- Scaling homogeneity of `bootstrapSE`: scaling replicates by `c` scales it by `|c|`. -/
theorem bootstrapSE_smul {B : ℕ} (c : ℝ) (xs : Fin B → ℝ) :
    bootstrapSE (fun b ↦ c * xs b) = |c| * bootstrapSE xs := by
  have hm : bootstrapMean (fun b ↦ c * xs b) = c * bootstrapMean xs := by
    simp only [bootstrapMean_apply, ← Finset.mul_sum]; ring
  have hsum : (∑ b : Fin B, (c * xs b - bootstrapMean (fun b ↦ c * xs b)) ^ 2) =
      c ^ 2 * ∑ b : Fin B, (xs b - bootstrapMean xs) ^ 2 := by
    rw [hm, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [bootstrapSE_apply, bootstrapSE_apply, hsum, mul_left_comm, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs]

end EmpiricalPipeline

/-! ### 2. Mean Normalization and Estimator Invariance (`app:bias_analysis`) -/

section MeanNormalization

/-- Mean-normalized pure interaction term (Appendix B.3): `ṽ_S = v_S / (eY ^ 2 + epsE)`. -/
noncomputable def meanNormPure {α : Type*} (v : Finset α → ℝ) (eY epsE : ℝ) (S : Finset α) : ℝ :=
  v S / (eY ^ 2 + epsE)
theorem meanNormPure_def {α : Type*} :
    meanNormPure (α := α) = fun v eY epsE S ↦ v S / (eY ^ 2 + epsE) := by rfl
@[simp, grind =]
theorem meanNormPure_apply {α : Type*} (v : Finset α → ℝ) (eY epsE : ℝ) (S : Finset α) :
    meanNormPure v eY epsE S = v S / (eY ^ 2 + epsE) := by rfl

/-- **CP mean-normalization invariance** (exact at `epsE = 0`, `eY ≠ 0`):
absorbing `(E[Y])^2` into `meanNormPure` yields `ṽ_{p,q} / (ṽ_p * ṽ_q) = cpEstimator`. -/
theorem meanNorm_cp_eq {α : Type*} [DecidableEq α] (v : Finset α → ℝ) {eY : ℝ} (heY : eY ≠ 0)
    (p q : α) :
    meanNormPure v eY 0 {p, q} / (meanNormPure v eY 0 {p} * meanNormPure v eY 0 {q}) =
      cpEstimator eY (v {p}) (v {q}) (v {p, q}) := by
  simp only [meanNormPure_apply, add_zero, cpEstimator_apply]; field_simp [heY]

/-- Clarifying Appendix B.3 for CP/TR: applying `cpEstimator eY` directly to
`meanNormPure v eY epsE` without setting `eY = 1` picks up an extra factor `(eY ^ 2 + epsE)`. -/
theorem cp_meanNorm_scale_mismatch {α : Type*} [DecidableEq α] (v : Finset α → ℝ) (eY epsE : ℝ)
    (hden : eY ^ 2 + epsE ≠ 0) (p q : α) :
    cpEstimator eY (meanNormPure v eY epsE {p}) (meanNormPure v eY epsE {q})
        (meanNormPure v eY epsE {p, q}) =
      (eY ^ 2 + epsE) * cpEstimator eY (v {p}) (v {q}) (v {p, q}) := by
  simp only [meanNormPure_apply, cpEstimator_apply]; field_simp [hden]

/-- Bridge to `Parafac.cp_closed_form_identifiability`: mean-normalized CP recovers rank `r`. -/
theorem cpEstimator_eq_meanNorm {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} (hM : 3 ≤ M) {N : Fin M → ℕ}
    (hN : ∀ m, 2 ≤ N m) {r : ℕ} (hr : 0 < r)
    {θ : (p : Fin M) → (Fin (N p) × Fin r) → Ω → ℝ} {μ σSq : Fin M → ℝ}
    {Y : TensorIndex N → Ω → ℝ} {φ : ℝ → ℝ} (hθ : IsCPPrior P θ μ σSq)
    (hY : IsCondObsTensor P (cpRate θ) Y φ) {p q : Fin M} (hpq : p ≠ q) (hμ : ∀ k, μ k ≠ 0)
    (hσp : σSq p ≠ 0) (hσq : σSq q ≠ 0) (i₀ : TensorIndex N) (C_obs : Finset (Fin M) → ℝ)
    (hC : ∀ T ⊆ ({p, q} : Finset (Fin M)), ∀ i j : TensorIndex N, IsExactSharing T i j →
      C_obs T = cov[Y i, Y j; P]) :
    meanNormPure (pureTerm C_obs) (∫ ω, Y i₀ ω ∂P) 0 {p, q} /
      (meanNormPure (pureTerm C_obs) (∫ ω, Y i₀ ω ∂P) 0 {p} *
        meanNormPure (pureTerm C_obs) (∫ ω, Y i₀ ω ∂P) 0 {q}) = (r : ℝ) := by
  have hsq : (∫ ω, Y i₀ ω ∂P) ^ 2 ≠ 0 := by
    rw [cp_obsMean_sq hθ hY i₀]
    exact mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hr.ne'))
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero 2 (hμ k))
  rw [meanNorm_cp_eq (pureTerm C_obs) (fun h ↦ hsq (by simp [h])) p q]
  exact cpEstimator_eq_rank hM hN hr hθ hY hpq hμ hσp hσq i₀ C_obs hC

/-- **TR mean-normalization invariance** (exact at `epsE = 0`, `eY ≠ 0`, Appendix B.1 & B.3):
`ξ_p = (eY^2 * v_{p, p+1}) / (v_p * v_{p+1})` equals `ṽ_{p, p+1} / (ṽ_p * ṽ_{p+1})`. -/
theorem meanNorm_tr_eq {M : ℕ} [NeZero M] (v : Finset (Fin M) → ℝ)
    {eY : ℝ} (heY : eY ≠ 0) (p : Fin M) :
    meanNormPure v eY 0 {p, p + 1} /
        (meanNormPure v eY 0 {p} * meanNormPure v eY 0 {p + 1}) =
      (eY ^ 2 * v {p, p + 1}) / (v {p} * v {p + 1}) := by
  rw [meanNorm_cp_eq v heY p (p + 1), cpEstimator_apply, mul_comm]

/-- Log-domain TR invariance (Appendix B.1 & B.3). -/
theorem meanNorm_tr_log_eq {M : ℕ} [NeZero M] (v : Finset (Fin M) → ℝ)
    {eY : ℝ} (heY : eY ≠ 0) (p : Fin M)
    (hv1 : 0 < v {p, p + 1}) (hv2 : 0 < v {p}) (hv3 : 0 < v {p + 1}) :
    Real.log (meanNormPure v eY 0 {p, p + 1}) - Real.log (meanNormPure v eY 0 {p}) -
        Real.log (meanNormPure v eY 0 {p + 1}) =
      Real.log (eY ^ 2) + Real.log (v {p, p + 1}) - Real.log (v {p}) -
        Real.log (v {p + 1}) := by
  have he2 : (eY ^ 2) ≠ 0 := pow_ne_zero 2 heY
  simp only [meanNormPure_apply, add_zero]
  rw [Real.log_div hv1.ne' he2, Real.log_div hv2.ne' he2, Real.log_div hv3.ne' he2]; ring

/-- **TT 2-over-2 ratio scale invariance** (Appendix B.3, valid for ANY nonzero `c ≠ 0`). -/
theorem meanNorm_tt_eq {α : Type*} (v : Finset α → ℝ) {c : ℝ} (hc : c ≠ 0)
    (A B C D : Finset α) :
    ((v A / c) * (v B / c)) / ((v C / c) * (v D / c)) = (v A * v B) / (v C * v D) := by
  field_simp [hc]

/-- Instantiation of `meanNorm_tt_eq` with `meanNormPure v eY epsE` when `eY ^ 2 + epsE ≠ 0`. -/
theorem meanNormPure_tt_ratio_eq {α : Type*} (v : Finset α → ℝ) (eY epsE : ℝ)
    (hden : eY ^ 2 + epsE ≠ 0) (A B C D : Finset α) :
    (meanNormPure v eY epsE A * meanNormPure v eY epsE B) /
        (meanNormPure v eY epsE C * meanNormPure v eY epsE D) =
      (v A * v B) / (v C * v D) := by
  simp only [meanNormPure_apply]; exact meanNorm_tt_eq v hden A B C D

/-- Bridge to `TensorTrainRepairs.tt_interior_rank_repair`: replacing `pureTerm C_obs` by
`meanNormPure (pureTerm C_obs) eY epsE` preserves the repaired interior TT rank `r b`. -/
theorem ttInteriorRepaired_scale_invariant {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} {N : Fin M → ℕ} {r : Fin (M - 1) → ℕ}
    {θ : (p : Fin M) → TTCoreIdx r N p → Ω → ℝ} {μ σSq : Fin M → ℝ}
    {Y : TensorIndex N → Ω → ℝ} {φ : ℝ → ℝ}
    (hθ : IsTTPrior P N r θ μ σSq) (hobs : IsCondObsTensor P (ttRate θ) Y φ)
    (hN : ∀ m, 2 ≤ N m) (hr : ∀ ℓ, 0 < r ℓ) (hμ : ∀ m, μ m ≠ 0)
    (C_obs : Finset (Fin M) → ℝ)
    (hC : ∀ T ⊂ Finset.univ, ∀ i j : TensorIndex N, IsExactSharing T i j →
      C_obs T = cov[Y i, Y j; P])
    (b : Fin (M - 1)) (hb1 : 1 ≤ b.1) (hb2 : b.1 + 2 < M)
    (hσ0 : σSq ⟨b.1 - 1, by omega⟩ ≠ 0) (hσ1 : σSq ⟨b.1, by omega⟩ ≠ 0)
    (hσ2 : σSq ⟨b.1 + 1, by omega⟩ ≠ 0) (hσ3 : σSq ⟨b.1 + 2, hb2⟩ ≠ 0)
    (eY epsE : ℝ) (hden : eY ^ 2 + epsE ≠ 0) :
    let m0 : Fin M := ⟨b.1 - 1, by omega⟩; let m1 : Fin M := ⟨b.1, by omega⟩
    let m2 : Fin M := ⟨b.1 + 1, by omega⟩; let m3 : Fin M := ⟨b.1 + 2, hb2⟩
    let vNorm := meanNormPure (pureTerm C_obs) eY epsE
    (vNorm {m0, m1, m2} * vNorm {m0, m3}) / (vNorm {m0, m2} * vNorm {m0, m1, m3}) = (r b : ℝ) := by
  intro m0 m1 m2 m3 vNorm
  rw [meanNormPure_tt_ratio_eq (pureTerm C_obs) eY epsE hden]
  exact tt_interior_rank_repair hθ hobs hN hr hμ C_obs hC b hb1 hb2 hσ0 hσ1 hσ2 hσ3

end MeanNormalization

/-! ### 3. TT SNR & Exact Gamma vs Gaussian Fourth Moment (`app:tt-variance-snr`) -/

section TTSNRAndGamma

/-- Typographical exponent `1{ℓ ∈ S or ℓ+1 ∈ S} + 1` printed in Appendix B.2 (`app:tt-variance-snr`)
(opposite of the true TT exponent `ttAlpha S ℓ = 2 - 1{ℓ ∈ S or ℓ+1 ∈ S}`). -/
def ttExponentTypo {M : ℕ} (S : Finset (Fin M)) (ℓ : Fin (M - 1)) : ℕ :=
  (if ttLeftMode ℓ ∈ S ∨ ttRightMode ℓ ∈ S then 1 else 0) + 1
theorem ttExponentTypo_def {M : ℕ} : ttExponentTypo (M := M) =
    fun S ℓ ↦ (if ttLeftMode ℓ ∈ S ∨ ttRightMode ℓ ∈ S then 1 else 0) + 1 := by rfl
@[simp, grind =]
theorem ttExponentTypo_apply {M : ℕ} (S : Finset (Fin M)) (ℓ : Fin (M - 1)) :
    ttExponentTypo S ℓ = (if ttLeftMode ℓ ∈ S ∨ ttRightMode ℓ ∈ S then 1 else 0) + 1 := by rfl

/-- Exact complementarity: `ttAlpha S ℓ + ttExponentTypo S ℓ = 3`, so they never agree. -/
theorem ttAlpha_add_ttExponentTypo {M : ℕ} (S : Finset (Fin M)) (ℓ : Fin (M - 1)) :
    ttAlpha S ℓ + ttExponentTypo S ℓ = 3 := by
  simp only [ttAlpha_def, ttExponentTypo_apply]; split_ifs <;> omega

theorem ttAlpha_ne_ttExponentTypo {M : ℕ} (S : Finset (Fin M)) (ℓ : Fin (M - 1)) :
    ttAlpha S ℓ ≠ ttExponentTypo S ℓ := by
  have h := ttAlpha_add_ttExponentTypo S ℓ; omega

/-- Approximate variance of exact-sharing empirical covariance `Ĉ_T` (Appendix B.2). -/
noncomputable def ttApproxVarCov {M : ℕ} (n : ℕ) (r : Fin (M - 1) → ℕ)
    (e h : Fin (M - 1) → ℕ) (μ m2 m4 : Fin M → ℝ) (T : Finset (Fin M)) : ℝ :=
  (n : ℝ)⁻¹ * ((∏ ℓ, (r ℓ : ℝ) ^ h ℓ) * (∏ m ∈ T, m4 m) * (∏ m ∈ Finset.univ \ T, m2 m ^ 2)) -
    (n : ℝ)⁻¹ * ((∏ ℓ, (r ℓ : ℝ) ^ (2 * e ℓ)) * (∏ m ∈ T, m2 m ^ 2) *
      (∏ m ∈ Finset.univ \ T, μ m ^ 4))
theorem ttApproxVarCov_def {M : ℕ} (n : ℕ) (r : Fin (M - 1) → ℕ)
    (e h : Fin (M - 1) → ℕ) (μ m2 m4 : Fin M → ℝ) (T : Finset (Fin M)) :
    ttApproxVarCov n r e h μ m2 m4 T =
      (n : ℝ)⁻¹ * ((∏ ℓ, (r ℓ : ℝ) ^ h ℓ) * (∏ m ∈ T, m4 m) *
          (∏ m ∈ Finset.univ \ T, m2 m ^ 2)) -
        (n : ℝ)⁻¹ * ((∏ ℓ, (r ℓ : ℝ) ^ (2 * e ℓ)) * (∏ m ∈ T, m2 m ^ 2) *
          (∏ m ∈ Finset.univ \ T, μ m ^ 4)) := by rfl

/-- Positive leading-order variance term extracted from `ttApproxVarCov`. -/
noncomputable def ttLeadingVarCov {M : ℕ} (n : ℕ) (r : Fin (M - 1) → ℕ)
    (h : Fin (M - 1) → ℕ) (m2 m4 : Fin M → ℝ) (S : Finset (Fin M)) : ℝ :=
  (n : ℝ)⁻¹ * ((∏ ℓ, (r ℓ : ℝ) ^ h ℓ) * (∏ m ∈ S, m4 m) * (∏ m ∈ Finset.univ \ S, m2 m ^ 2))
theorem ttLeadingVarCov_def {M : ℕ} (n : ℕ) (r : Fin (M - 1) → ℕ)
    (h : Fin (M - 1) → ℕ) (m2 m4 : Fin M → ℝ) (S : Finset (Fin M)) :
    ttLeadingVarCov n r h m2 m4 S = (n : ℝ)⁻¹ *
      ((∏ ℓ, (r ℓ : ℝ) ^ h ℓ) * (∏ m ∈ S, m4 m) * (∏ m ∈ Finset.univ \ S, m2 m ^ 2)) := by rfl

/-- `ttApproxVarCov` equals `ttLeadingVarCov` minus the squared-mean subtraction term. -/
theorem ttApproxVarCov_eq_sub {M : ℕ} (n : ℕ) (r : Fin (M - 1) → ℕ) (e h : Fin (M - 1) → ℕ)
    (μ m2 m4 : Fin M → ℝ) (S : Finset (Fin M)) :
    ttApproxVarCov n r e h μ m2 m4 S = ttLeadingVarCov n r h m2 m4 S -
      (n : ℝ)⁻¹ * ((∏ ℓ, (r ℓ : ℝ) ^ (2 * e ℓ)) * (∏ m ∈ S, m2 m ^ 2) *
        (∏ m ∈ Finset.univ \ S, μ m ^ 4)) := by
  rfl

/-- Leading-order signal-to-noise ratio `SNR(S)` for TT pure terms (Appendix B.2). -/
noncomputable def ttLeadingSNR {M : ℕ} (n : ℕ) (r : Fin (M - 1) → ℕ)
    (e h : Fin (M - 1) → ℕ) (μ σSq m2 m4 : Fin M → ℝ) (S : Finset (Fin M)) : ℝ :=
  Real.sqrt n * (∏ m ∈ S, σSq m / Real.sqrt (m4 m)) * (∏ m ∈ Finset.univ \ S, μ m ^ 2 / m2 m) *
    (∏ ℓ : Fin (M - 1), (r ℓ : ℝ) ^ ((e ℓ : ℝ) - (h ℓ : ℝ) / 2))
theorem ttLeadingSNR_def {M : ℕ} (n : ℕ) (r : Fin (M - 1) → ℕ)
    (e h : Fin (M - 1) → ℕ) (μ σSq m2 m4 : Fin M → ℝ) (S : Finset (Fin M)) :
    ttLeadingSNR n r e h μ σSq m2 m4 S =
      Real.sqrt n * (∏ m ∈ S, σSq m / Real.sqrt (m4 m)) *
        (∏ m ∈ Finset.univ \ S, μ m ^ 2 / m2 m) *
        (∏ ℓ : Fin (M - 1), (r ℓ : ℝ) ^ ((e ℓ : ℝ) - (h ℓ : ℝ) / 2)) := by rfl

/-- Rank-factor cancellation in `ttLeadingSNR` when `h_ℓ = 2 * e_ℓ` (Appendix B.2). -/
theorem ttLeadingSNR_eq_of_h_eq_two_e {M : ℕ} (n : ℕ) (r : Fin (M - 1) → ℕ)
    (e : Fin (M - 1) → ℕ) (μ σSq m2 m4 : Fin M → ℝ) (S : Finset (Fin M)) :
    ttLeadingSNR n r e (fun ℓ ↦ 2 * e ℓ) μ σSq m2 m4 S =
      Real.sqrt n * (∏ m ∈ S, σSq m / Real.sqrt (m4 m)) *
        (∏ m ∈ Finset.univ \ S, μ m ^ 2 / m2 m) := by
  rw [ttLeadingSNR_def]
  have hprod : (∏ ℓ : Fin (M - 1), (r ℓ : ℝ) ^ ((e ℓ : ℝ) - ((2 * e ℓ : ℕ) : ℝ) / 2)) = 1 :=
    Finset.prod_eq_one fun ℓ _ ↦ by
      rw [show (e ℓ : ℝ) - ((2 * e ℓ : ℕ) : ℝ) / 2 = 0 by push_cast; ring, Real.rpow_zero]
  rw [hprod, mul_one]

private lemma prod_sqrt_eq {α : Type*} (S : Finset α) (f : α → ℝ) (hf : ∀ x ∈ S, 0 ≤ f x) :
    (∏ x ∈ S, Real.sqrt (f x)) = Real.sqrt (∏ x ∈ S, f x) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | @cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Real.sqrt_mul (hf a (Finset.mem_cons_self a s)),
      ih fun m hm ↦ hf m (Finset.mem_cons_of_mem hm)]

/-- Derivation of `ttLeadingSNR` from `ttLeadingVarCov` (`ttApproxVarCov` dominant term) when
`h_ℓ = 2 * e_ℓ`. -/
theorem ttPopulationPure_div_sqrt_leadingVar {M : ℕ} {n : ℕ} (hn : 0 < n)
    (r e : Fin (M - 1) → ℕ) (hr : ∀ ℓ, 0 < r ℓ) (μ σSq m2 m4 : Fin M → ℝ)
    (S : Finset (Fin M)) (hm4 : ∀ m ∈ S, 0 ≤ m4 m) (hm2 : ∀ m ∈ Finset.univ \ S, 0 ≤ m2 m) :
    ((∏ ℓ : Fin (M - 1), (r ℓ : ℝ) ^ e ℓ) * (∏ m ∈ S, σSq m) *
        (∏ m ∈ Finset.univ \ S, μ m ^ 2)) /
      Real.sqrt (ttLeadingVarCov n r (fun ℓ ↦ 2 * e ℓ) m2 m4 S) =
      ttLeadingSNR n r e (fun ℓ ↦ 2 * e ℓ) μ σSq m2 m4 S := by
  rw [ttLeadingVarCov_def]
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hR_nn : 0 ≤ ∏ ℓ : Fin (M - 1), (r ℓ : ℝ) ^ e ℓ := Finset.prod_nonneg fun _ _ ↦ by positivity
  have hm4_nn : 0 ≤ ∏ m ∈ S, m4 m := Finset.prod_nonneg hm4
  have hm2_nn : 0 ≤ ∏ m ∈ Finset.univ \ S, m2 m := Finset.prod_nonneg hm2
  have hR_ne : (∏ ℓ : Fin (M - 1), (r ℓ : ℝ) ^ e ℓ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ℓ _ ↦ pow_ne_zero _ (Nat.cast_ne_zero.mpr (hr ℓ).ne')
  have hpow : (∏ ℓ : Fin (M - 1), (r ℓ : ℝ) ^ (2 * e ℓ)) =
      (∏ ℓ : Fin (M - 1), (r ℓ : ℝ) ^ e ℓ) ^ 2 := by
    rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun ℓ _ ↦ by rw [← pow_mul, mul_comm]
  rw [hpow, Finset.prod_pow (Finset.univ \ S) 2 m2, Real.sqrt_mul (inv_nonneg.mpr hn0.le),
    Real.sqrt_inv, Real.sqrt_mul (mul_nonneg (sq_nonneg _) hm4_nn), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hR_nn, Real.sqrt_sq hm2_nn, ← prod_sqrt_eq S m4 hm4,
    ttLeadingSNR_eq_of_h_eq_two_e, Finset.prod_div_distrib, Finset.prod_div_distrib]
  set R := ∏ ℓ : Fin (M - 1), (r ℓ : ℝ) ^ e ℓ
  set P_S := ∏ m ∈ S, σSq m; set P_NS := ∏ m ∈ Finset.univ \ S, μ m ^ 2
  set P_m4 := ∏ m ∈ S, Real.sqrt (m4 m); set P_m2 := ∏ m ∈ Finset.univ \ S, m2 m
  rw [div_eq_mul_inv, mul_inv, inv_inv, mul_inv, mul_inv]
  calc R * P_S * P_NS * (Real.sqrt n * (R⁻¹ * P_m4⁻¹ * P_m2⁻¹))
      = (R * R⁻¹) * (Real.sqrt n * (P_S * P_m4⁻¹) * (P_NS * P_m2⁻¹)) := by ring
    _ = Real.sqrt n * (P_S / P_m4) * (P_NS / P_m2) := by
        simp only [mul_inv_cancel₀ hR_ne, one_mul, div_eq_mul_inv]

/-- First moment of `gammaMeasure a r` (`a, r > 0`). -/
theorem gamma_mean {a r : ℝ} (ha : 0 < a) (hr : 0 < r) : ∫ x, x ∂gammaMeasure a r = a / r :=
  TauCeti.Probability.integral_id_gammaMeasure ha hr

/-- Variance of `gammaMeasure a r` (`a, r > 0`). -/
theorem gamma_var {a r : ℝ} (ha : 0 < a) (hr : 0 < r) : Var[id; gammaMeasure a r] = a / r ^ 2 :=
  TauCeti.Probability.variance_id_gammaMeasure ha hr

/-- Second raw moment of `gammaMeasure a r` (`a, r > 0`). -/
theorem gamma_second_moment {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ x, x ^ 2 ∂gammaMeasure a r = a * (a + 1) / r ^ 2 :=
  TauCeti.Probability.integral_sq_gammaMeasure ha hr

/-- Exact second-moment ratio `m_2 / μ^2 = 1 + cv^2` (`cv^2 = 1 / a`) for `gammaMeasure a r`. -/
theorem gamma_m2_over_mu_sq {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ x, x ^ 2 ∂gammaMeasure a r) / (∫ x, x ∂gammaMeasure a r) ^ 2 = 1 + 1 / a := by
  rw [gamma_second_moment ha hr, gamma_mean ha hr]; field_simp [ha.ne', hr.ne']

/-- Exact fourth raw moment of `gammaMeasure a r`: `m_4 = a (a + 1) (a + 2) (a + 3) / r^4`. -/
theorem gamma_fourth_moment {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ x, x ^ 4 ∂gammaMeasure a r = a * (a + 1) * (a + 2) * (a + 3) / r ^ 4 := by
  have h := TauCeti.Probability.integral_pow_gammaMeasure ha hr 4
  have hG4 : Real.Gamma (a + ((4 : ℕ) : ℝ)) =
      (a + 3) * (a + 2) * (a + 1) * a * Real.Gamma a := by
    rw [show a + ((4 : ℕ) : ℝ) = (a + 3) + 1 by push_cast; ring,
      Real.Gamma_add_one (by linarith), show a + 3 = (a + 2) + 1 by ring,
      Real.Gamma_add_one (by linarith), show a + 2 = (a + 1) + 1 by ring,
      Real.Gamma_add_one (by linarith), Real.Gamma_add_one ha.ne']; ring
  rw [h, hG4]; field_simp [(Real.Gamma_pos_of_pos ha).ne', hr.ne']

/-- **True Gamma fourth-moment ratio**: `m_4 / μ^4 = 1 + 6 cv^2 + 11 cv^4 + 6 cv^6`. -/
theorem gamma_m4_over_mu_pow_four {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    let cvSq : ℝ := 1 / a
    (∫ x, x ^ 4 ∂gammaMeasure a r) / (∫ x, x ∂gammaMeasure a r) ^ 4 =
      1 + 6 * cvSq + 11 * cvSq ^ 2 + 6 * cvSq ^ 3 := by
  rw [gamma_fourth_moment ha hr, gamma_mean ha hr]; field_simp [ha.ne', hr.ne']; ring

/-- Positive gap `8 cv^4 + 6 cv^6` between Gamma and Gaussian (`1 + 6 cv^2 + 3 cv^4`) ratios. -/
theorem gamma_fourth_moment_gap {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    let cvSq : ℝ := 1 / a
    (∫ x, x ^ 4 ∂gammaMeasure a r) / (∫ x, x ∂gammaMeasure a r) ^ 4 -
        (1 + 6 * cvSq + 3 * cvSq ^ 2) = 8 * cvSq ^ 2 + 6 * cvSq ^ 3 := by
  rw [gamma_m4_over_mu_pow_four ha hr]; ring

/-- **Universal disproof of Appendix B.2 Gamma fourth-moment formula**: for ALL `a > 0, r > 0`,
`m_4 / μ^4 ≠ 1 + 6 cv^2 + 3 cv^4`. -/
theorem disprove_gamma_fourth_moment_formula (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    let cvSq : ℝ := 1 / a
    (∫ x, x ^ 4 ∂gammaMeasure a r) / (∫ x, x ∂gammaMeasure a r) ^ 4 ≠
      1 + 6 * cvSq + 3 * cvSq ^ 2 := by
  intro cvSq heq
  have hgap : 0 < 8 * cvSq ^ 2 + 6 * cvSq ^ 3 := by positivity
  have h0 := gamma_fourth_moment_gap ha hr
  dsimp only at h0; rw [heq, sub_self] at h0; linarith

/-- Corrected scale-invariant Gamma leading-order SNR (repairing both `3 cv^4` and `μ^|S|`). -/
noncomputable def gammaSNR_corrected (n M : ℕ) (S : Finset (Fin M)) (cvSq : ℝ) : ℝ :=
  Real.sqrt n * (cvSq / Real.sqrt (1 + 6 * cvSq + 11 * cvSq ^ 2 + 6 * cvSq ^ 3)) ^ S.card *
    (1 / (1 + cvSq)) ^ (M - S.card)
theorem gammaSNR_corrected_def (n M : ℕ) (S : Finset (Fin M)) (cvSq : ℝ) :
    gammaSNR_corrected n M S cvSq = Real.sqrt n *
      (cvSq / Real.sqrt (1 + 6 * cvSq + 11 * cvSq ^ 2 + 6 * cvSq ^ 3)) ^ S.card *
      (1 / (1 + cvSq)) ^ (M - S.card) := by rfl

/-- The paper's Gamma SNR expression from Appendix B.2 (containing both `3 cv^4` and `μ^|S|`). -/
noncomputable def paperGammaSNR (n M : ℕ) (S : Finset (Fin M)) (μ cvSq : ℝ) : ℝ :=
  Real.sqrt n * μ ^ S.card * (cvSq / Real.sqrt (1 + 6 * cvSq + 3 * cvSq ^ 2)) ^ S.card *
    (1 / (1 + cvSq)) ^ (M - S.card)
theorem paperGammaSNR_def (n M : ℕ) (S : Finset (Fin M)) (μ cvSq : ℝ) :
    paperGammaSNR n M S μ cvSq = Real.sqrt n * μ ^ S.card *
      (cvSq / Real.sqrt (1 + 6 * cvSq + 3 * cvSq ^ 2)) ^ S.card *
      (1 / (1 + cvSq)) ^ (M - S.card) := by rfl

/-- Exact evaluation of `ttLeadingSNR` on `gammaMeasure a r` (`a, r > 0`, `h_ℓ = 2 * e_ℓ`):
all powers of `μ = a / r` cancel in `σ^2 / √m_4`, yielding `gammaSNR_corrected n M S (1 / a)`. -/
theorem ttLeadingSNR_gammaMeasure_eq {M : ℕ} (n : ℕ) (rTT e : Fin (M - 1) → ℕ)
    (S : Finset (Fin M)) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    let μ := fun _ : Fin M ↦ ∫ x, x ∂gammaMeasure a r
    let σSq := fun _ : Fin M ↦ Var[id; gammaMeasure a r]
    let m2 := fun _ : Fin M ↦ ∫ x, x ^ 2 ∂gammaMeasure a r
    let m4 := fun _ : Fin M ↦ ∫ x, x ^ 4 ∂gammaMeasure a r
    ttLeadingSNR n rTT e (fun ℓ ↦ 2 * e ℓ) μ σSq m2 m4 S =
      gammaSNR_corrected n M S (1 / a) := by
  intro μ σSq m2 m4
  have hS : ∀ _m : Fin M, σSq _m / Real.sqrt (m4 _m) =
      (1 / a) / Real.sqrt (1 + 6 * (1 / a) + 11 * (1 / a) ^ 2 + 6 * (1 / a) ^ 3) := by
    intro _m; dsimp only [σSq, m4]; rw [gamma_var ha hr, gamma_fourth_moment ha hr]
    rw [show a * (a + 1) * (a + 2) * (a + 3) / r ^ 4 =
        (a ^ 2 / r ^ 2) ^ 2 * (1 + 6 * (1 / a) + 11 * (1 / a) ^ 2 + 6 * (1 / a) ^ 3) by
        field_simp [ha.ne', hr.ne']; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ a ^ 2 / r ^ 2)]
    field_simp [ha.ne', hr.ne']
  have hNS : ∀ _m : Fin M, μ _m ^ 2 / m2 _m = 1 / (1 + 1 / a) := by
    intro _m; dsimp only [μ, m2]; rw [gamma_mean ha hr, gamma_second_moment ha hr]
    field_simp [ha.ne', hr.ne']
  rw [ttLeadingSNR_eq_of_h_eq_two_e, gammaSNR_corrected_def]
  simp_rw [hS, hNS, Finset.prod_const, Finset.card_sdiff, Finset.card_univ, Fintype.card_fin,
    Finset.inter_univ]

/-- Disproof of `paperGammaSNR` against `gammaSNR_corrected` for all `μ ≥ 1` and `cvSq > 0`. -/
theorem disprove_paperGammaSNR_of_one_le_mu {M : ℕ} (n : ℕ) (hn : 0 < n) (S : Finset (Fin M))
    (hS : S.Nonempty) {μ cvSq : ℝ} (hμ : 1 ≤ μ) (hcv : 0 < cvSq) :
    gammaSNR_corrected n M S cvSq < paperGammaSNR n M S μ cvSq := by
  have h1 : 0 < 1 + 6 * cvSq + 3 * cvSq ^ 2 := by positivity
  have hlt : 1 + 6 * cvSq + 3 * cvSq ^ 2 < 1 + 6 * cvSq + 11 * cvSq ^ 2 + 6 * cvSq ^ 3 := by
    linarith [show 0 < 8 * cvSq ^ 2 + 6 * cvSq ^ 3 by positivity]
  have hpow := pow_lt_pow_left₀
    (div_lt_div_of_pos_left hcv (Real.sqrt_pos.mpr h1) (Real.sqrt_lt_sqrt h1.le hlt))
    (by positivity) hS.card_pos.ne'
  have hmu_pow : (1 : ℝ) ≤ μ ^ S.card := one_le_pow₀ hμ
  rw [gammaSNR_corrected_def, paperGammaSNR_def]
  calc Real.sqrt n * (cvSq / Real.sqrt (1 + 6 * cvSq + 11 * cvSq ^ 2 + 6 * cvSq ^ 3)) ^ S.card *
        (1 / (1 + cvSq)) ^ (M - S.card)
      ≤ Real.sqrt n * μ ^ S.card *
          (cvSq / Real.sqrt (1 + 6 * cvSq + 11 * cvSq ^ 2 + 6 * cvSq ^ 3)) ^ S.card *
          (1 / (1 + cvSq)) ^ (M - S.card) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_right (Real.sqrt_nonneg n) hmu_pow) (by positivity))
          (by positivity)
    _ < Real.sqrt n * μ ^ S.card *
          (cvSq / Real.sqrt (1 + 6 * cvSq + 3 * cvSq ^ 2)) ^ S.card *
          (1 / (1 + cvSq)) ^ (M - S.card) := by
        exact mul_lt_mul_of_pos_right
          (mul_lt_mul_of_pos_left hpow (mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
            (pow_pos (lt_of_lt_of_le one_pos hμ) _))) (by positivity)

/-- Disproof of `paperGammaSNR` against `gammaSNR_corrected` at `μ = 1` (`fig:snr-theory`). -/
theorem disprove_paperGammaSNR_at_mu_one {M : ℕ} (n : ℕ) (hn : 0 < n) (S : Finset (Fin M))
    (hS : S.Nonempty) {cvSq : ℝ} (hcv : 0 < cvSq) :
    gammaSNR_corrected n M S cvSq < paperGammaSNR n M S 1 cvSq :=
  disprove_paperGammaSNR_of_one_le_mu n hn S hS le_rfl hcv

end TTSNRAndGamma

/-! ### 4. Delta-Method Partial Derivatives and Bias Identity (`app:bias_analysis`) -/

section DeltaMethodBias

/-- Regularized ratio function `f(x, y) = x / (y + eps)` (Appendix B.3). -/
noncomputable def ratioFun (eps x y : ℝ) : ℝ := x / (y + eps)
theorem ratioFun_def : ratioFun = fun eps x y ↦ x / (y + eps) := by rfl
@[simp, grind =]
theorem ratioFun_apply (eps x y : ℝ) : ratioFun eps x y = x / (y + eps) := by rfl

/-- First partial derivative `f_x = 1 / (μY + eps)`. -/
theorem hasDerivAt_ratioFun_fst (eps μX μY : ℝ) :
    HasDerivAt (fun x ↦ ratioFun eps x μY) (1 / (μY + eps)) μX := by
  simpa [ratioFun_apply] using (hasDerivAt_id μX).div_const (μY + eps)

/-- First partial derivative `f_y = -μX / (μY + eps)^2` when `μY + eps ≠ 0`. -/
theorem hasDerivAt_ratioFun_snd (eps μX μY : ℝ) (hy : μY + eps ≠ 0) :
    HasDerivAt (fun y ↦ ratioFun eps μX y) (-μX / (μY + eps) ^ 2) μY := by
  have hden : HasDerivAt (fun y : ℝ ↦ y + eps) 1 μY := by
    simpa using (hasDerivAt_id μY).add_const eps
  have hdiv := (hasDerivAt_const μY μX).fun_div hden hy
  simp only [zero_mul, zero_sub, mul_one] at hdiv
  simpa only [ratioFun_apply, neg_div] using hdiv

/-- Pure second partial derivative `f_{xx} = 0`. -/
theorem hasDerivAt_ratioFun_fst_fst (eps μX μY : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ (1 : ℝ) / (μY + eps)) 0 μX := hasDerivAt_const μX (1 / (μY + eps))

/-- Mixed second partial derivative `f_{yx} = -1 / (μY + eps)^2`. -/
theorem hasDerivAt_ratioFun_snd_fst (eps μX μY : ℝ) :
    HasDerivAt (fun x ↦ -x / (μY + eps) ^ 2) (-1 / (μY + eps) ^ 2) μX := by
  simpa only [neg_div] using (hasDerivAt_neg' μX).div_const ((μY + eps) ^ 2)

/-- Mixed second partial derivative `f_{xy} = -1 / (μY + eps)^2`. -/
theorem hasDerivAt_ratioFun_fst_snd (eps μY : ℝ) (hy : μY + eps ≠ 0) :
    HasDerivAt (fun y ↦ (1 : ℝ) / (y + eps)) (-1 / (μY + eps) ^ 2) μY :=
  hasDerivAt_ratioFun_snd eps 1 μY hy

/-- Pure second partial derivative `f_{yy} = 2 * μX / (μY + eps)^3` when `μY + eps ≠ 0`. -/
theorem hasDerivAt_ratioFun_snd_snd (eps μX μY : ℝ) (hy : μY + eps ≠ 0) :
    HasDerivAt (fun y ↦ -μX / (y + eps) ^ 2) (2 * μX / (μY + eps) ^ 3) μY := by
  have hden2 : HasDerivAt (fun y ↦ (y + eps) ^ 2) (2 * (μY + eps) ^ (2 - 1) * 1) μY :=
    (by simpa using (hasDerivAt_id μY).add_const eps : HasDerivAt (fun y ↦ y + eps) 1 μY).pow 2
  refine ((hasDerivAt_const μY (-μX)).fun_div hden2 (pow_ne_zero 2 hy)).congr_deriv ?_
  field_simp [hy]; ring

/-- Second-order Taylor approximation `T₂(x, y)` of `ratioFun eps` around `(μX, μY)` built from
its first and second partial `deriv`s (Appendix B.3). -/
noncomputable def ratioTaylor2 (eps μX μY x y : ℝ) : ℝ :=
  ratioFun eps μX μY +
    deriv (fun u ↦ ratioFun eps u μY) μX * (x - μX) +
    deriv (fun v ↦ ratioFun eps μX v) μY * (y - μY) +
    (1 / 2 : ℝ) * (deriv (fun u ↦ deriv (fun u' ↦ ratioFun eps u' μY) u) μX * (x - μX) ^ 2 +
      2 * deriv (fun v ↦ deriv (fun u ↦ ratioFun eps u v) μX) μY * ((x - μX) * (y - μY)) +
      deriv (fun v ↦ deriv (fun v' ↦ ratioFun eps μX v') v) μY * (y - μY) ^ 2)
theorem ratioTaylor2_def : ratioTaylor2 = fun eps μX μY x y ↦
    ratioFun eps μX μY +
      deriv (fun u ↦ ratioFun eps u μY) μX * (x - μX) +
      deriv (fun v ↦ ratioFun eps μX v) μY * (y - μY) +
      (1 / 2 : ℝ) * (deriv (fun u ↦ deriv (fun u' ↦ ratioFun eps u' μY) u) μX * (x - μX) ^ 2 +
        2 * deriv (fun v ↦ deriv (fun u ↦ ratioFun eps u v) μX) μY * ((x - μX) * (y - μY)) +
        deriv (fun v ↦ deriv (fun v' ↦ ratioFun eps μX v') v) μY * (y - μY) ^ 2) := by rfl

theorem ratioTaylor2_derivs (eps μX μY : ℝ) (hy : μY + eps ≠ 0) :
    deriv (fun u ↦ ratioFun eps u μY) μX = 1 / (μY + eps) ∧
    deriv (fun v ↦ ratioFun eps μX v) μY = -μX / (μY + eps) ^ 2 ∧
    deriv (fun u ↦ deriv (fun u' ↦ ratioFun eps u' μY) u) μX = 0 ∧
    deriv (fun v ↦ deriv (fun u ↦ ratioFun eps u v) μX) μY = -1 / (μY + eps) ^ 2 ∧
    deriv (fun v ↦ deriv (fun v' ↦ ratioFun eps μX v') v) μY = 2 * μX / (μY + eps) ^ 3 := by
  have hfx : ∀ u : ℝ, deriv (fun u' ↦ ratioFun eps u' μY) u = 1 / (μY + eps) :=
    fun u ↦ (hasDerivAt_ratioFun_fst eps u μY).deriv
  have hfy : ∀ᶠ v in nhds μY, v + eps ≠ 0 :=
    (continuousAt_id.add continuousAt_const).eventually_ne hy
  have hfy_eq : (fun v ↦ deriv (fun v' ↦ ratioFun eps μX v') v) =ᶠ[nhds μY]
      fun v ↦ -μX / (v + eps) ^ 2 := by
    filter_upwards [hfy] with v hv
    exact (hasDerivAt_ratioFun_snd eps μX v hv).deriv
  have hfxy_eq : (fun v ↦ deriv (fun u ↦ ratioFun eps u v) μX) = fun v ↦ 1 / (v + eps) :=
    funext fun v ↦ (hasDerivAt_ratioFun_fst eps μX v).deriv
  refine ⟨hfx μX, (hasDerivAt_ratioFun_snd eps μX μY hy).deriv, ?_, ?_, ?_⟩
  · simp_rw [hfx]
    exact (hasDerivAt_ratioFun_fst_fst eps μX μY).deriv
  · rw [hfxy_eq]
    exact (hasDerivAt_ratioFun_fst_snd eps μY hy).deriv
  · rw [hfy_eq.deriv_eq]
    exact (hasDerivAt_ratioFun_snd_snd eps μX μY hy).deriv

private lemma memLp_sub_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) (c : ℝ) :
    MemLp (fun ω ↦ X ω - c) 2 P :=
  hX.sub (memLp_const c)

private lemma integral_sub_mean_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) :
    ∫ ω, (X ω - ∫ t, X t ∂P) ∂P = 0 := by
  rw [integral_sub (hX.integrable one_le_two) (integrable_const _), integral_const,
    Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, sub_self]

/-- **Probabilistic second-order delta-method Taylor expectation** (Appendix B.3):
integrating `ratioTaylor2` over square-integrable `(Num, Den)` connects `HasDerivAt` partials
directly to `Var[Den; P]` and `cov[Num, Den; P]`, with `Var[Num; P]` dropping out cleanly via
`f_{xx} = 0`. -/
theorem deltaMethodTaylorMean_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Num Den : Ω → ℝ} (hNum : MemLp Num 2 P) (hDen : MemLp Den 2 P)
    (eps : ℝ) (hy : (∫ ω, Den ω ∂P) + eps ≠ 0) :
    let μX := ∫ ω, Num ω ∂P
    let μY := ∫ ω, Den ω ∂P
    ∫ ω, ratioTaylor2 eps μX μY (Num ω) (Den ω) ∂P =
      ratioFun eps μX μY + (μX / (μY + eps) ^ 3) * Var[Den; P] -
        cov[Num, Den; P] / (μY + eps) ^ 2 := by
  intro μX μY
  dsimp only [μX, μY]
  have hy' : (∫ ω, Den ω ∂P) + eps ≠ 0 := hy
  obtain ⟨hdx, hdy, hdxx, hdxy, hdyy⟩ :=
    ratioTaylor2_derivs eps (∫ ω, Num ω ∂P) (∫ ω, Den ω ∂P) hy'
  have hd_subN := memLp_sub_const hNum (∫ ω, Num ω ∂P)
  have hd_subD := memLp_sub_const hDen (∫ ω, Den ω ∂P)
  have hint_c : Integrable (fun _ : Ω ↦ ratioFun eps (∫ ω, Num ω ∂P) (∫ ω, Den ω ∂P)) P :=
    integrable_const _
  have hint_x : Integrable (fun ω ↦
      (1 / ((∫ ω, Den ω ∂P) + eps)) * (Num ω - ∫ t, Num t ∂P)) P :=
    (hd_subN.integrable one_le_two).const_mul _
  have hint_y : Integrable (fun ω ↦
      (-(∫ ω, Num ω ∂P) / ((∫ ω, Den ω ∂P) + eps) ^ 2) * (Den ω - ∫ t, Den t ∂P)) P :=
    (hd_subD.integrable one_le_two).const_mul _
  have hint_xy : Integrable (fun ω ↦ (Num ω - ∫ t, Num t ∂P) * (Den ω - ∫ t, Den t ∂P)) P :=
    hd_subN.integrable_mul hd_subD
  have hint_yy : Integrable (fun ω ↦ (Den ω - ∫ t, Den t ∂P) ^ 2) P :=
    hd_subD.integrable_sq
  have hint_cxy : Integrable (fun ω ↦
      (-1 / ((∫ ω, Den ω ∂P) + eps) ^ 2) *
        ((Num ω - ∫ t, Num t ∂P) * (Den ω - ∫ t, Den t ∂P))) P :=
    hint_xy.const_mul _
  have hint_cyy : Integrable (fun ω ↦
      ((∫ ω, Num ω ∂P) / ((∫ ω, Den ω ∂P) + eps) ^ 3) * (Den ω - ∫ t, Den t ∂P) ^ 2) P :=
    hint_yy.const_mul _
  have hfun : (fun ω ↦ ratioTaylor2 eps (∫ t, Num t ∂P) (∫ t, Den t ∂P) (Num ω) (Den ω)) =
      fun ω ↦ ratioFun eps (∫ t, Num t ∂P) (∫ t, Den t ∂P) +
        (1 / ((∫ t, Den t ∂P) + eps)) * (Num ω - ∫ t, Num t ∂P) +
        (-(∫ t, Num t ∂P) / ((∫ t, Den t ∂P) + eps) ^ 2) * (Den ω - ∫ t, Den t ∂P) +
        (-1 / ((∫ t, Den t ∂P) + eps) ^ 2) *
          ((Num ω - ∫ t, Num t ∂P) * (Den ω - ∫ t, Den t ∂P)) +
        ((∫ t, Num t ∂P) / ((∫ t, Den t ∂P) + eps) ^ 3) * (Den ω - ∫ t, Den t ∂P) ^ 2 := by
    ext ω
    simp only [ratioTaylor2_def, hdx, hdy, hdxx, hdxy, hdyy]
    ring
  rw [hfun]
  have hi1 : Integrable (fun ω ↦ ratioFun eps (∫ t, Num t ∂P) (∫ t, Den t ∂P) +
      (1 / ((∫ t, Den t ∂P) + eps)) * (Num ω - ∫ t, Num t ∂P)) P :=
    hint_c.add hint_x
  have hi2 : Integrable (fun ω ↦ ratioFun eps (∫ t, Num t ∂P) (∫ t, Den t ∂P) +
      (1 / ((∫ t, Den t ∂P) + eps)) * (Num ω - ∫ t, Num t ∂P) +
      (-(∫ t, Num t ∂P) / ((∫ t, Den t ∂P) + eps) ^ 2) * (Den ω - ∫ t, Den t ∂P)) P :=
    hi1.add hint_y
  have hi3 : Integrable (fun ω ↦ ratioFun eps (∫ t, Num t ∂P) (∫ t, Den t ∂P) +
      (1 / ((∫ t, Den t ∂P) + eps)) * (Num ω - ∫ t, Num t ∂P) +
      (-(∫ t, Num t ∂P) / ((∫ t, Den t ∂P) + eps) ^ 2) * (Den ω - ∫ t, Den t ∂P) +
      (-1 / ((∫ t, Den t ∂P) + eps) ^ 2) *
        ((Num ω - ∫ t, Num t ∂P) * (Den ω - ∫ t, Den t ∂P))) P :=
    hi2.add hint_cxy
  rw [integral_add hi3 hint_cyy, integral_add hi2 hint_cxy,
    integral_add hi1 hint_y, integral_add hint_c hint_x,
    integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sub_mean_eq_zero hNum, integral_sub_mean_eq_zero hDen]
  have hcov : ∫ ω, (Num ω - ∫ t, Num t ∂P) * (Den ω - ∫ t, Den t ∂P) ∂P = cov[Num, Den; P] :=
    rfl
  have hvar : ∫ ω, (Den ω - ∫ t, Den t ∂P) ^ 2 ∂P = Var[Den; P] := by
    rw [← covariance_self hDen.aemeasurable]
    change ∫ ω, (Den ω - ∫ t, Den t ∂P) ^ 2 ∂P =
      ∫ ω, (Den ω - ∫ t, Den t ∂P) * (Den ω - ∫ t, Den t ∂P) ∂P
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)
  rw [hcov, hvar]
  ring

/-- **Exact second-order Taylor bias identity** (Appendix B.3) over `(Num, Den : Ω → ℝ)` with
`(μY + eps)` denominators. -/
theorem deltaMethodBiasExpansion {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Num Den : Ω → ℝ} (hNum : MemLp Num 2 P) (hDen : MemLp Den 2 P)
    (eps : ℝ) (hμY : ∫ ω, Den ω ∂P ≠ 0) (hden : (∫ ω, Den ω ∂P) + eps ≠ 0) :
    let μX := ∫ ω, Num ω ∂P
    let μY := ∫ ω, Den ω ∂P
    ∫ ω, ratioTaylor2 eps μX μY (Num ω) (Den ω) ∂P - μX / μY =
      -(μX / μY) * (eps / (μY + eps)) +
        (μX / μY) * (μY / (μY + eps)) * (Var[Den; P] / (μY + eps) ^ 2) -
        cov[Num, Den; P] / (μY + eps) ^ 2 := by
  intro μX μY
  dsimp only [μX, μY]
  rw [deltaMethodTaylorMean_eq hNum hDen eps hden, ratioFun_apply]
  field_simp [hμY, hden]; ring

/-- Exact difference between `deltaMethodBiasExpansion` and `eq:delta-bias` (Appendix B.3) over
`(Num, Den : Ω → ℝ)`. -/
theorem deltaMethodBias_vs_paper_approx {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Num Den : Ω → ℝ} (hNum : MemLp Num 2 P) (hDen : MemLp Den 2 P)
    (eps : ℝ) (hμY : ∫ ω, Den ω ∂P ≠ 0) (hden : (∫ ω, Den ω ∂P) + eps ≠ 0) :
    let μX := ∫ ω, Num ω ∂P
    let μY := ∫ ω, Den ω ∂P
    (∫ ω, ratioTaylor2 eps μX μY (Num ω) (Den ω) ∂P - μX / μY) -
      (-(μX / μY) * (eps / μY) + (μX / μY) * (Var[Den; P] / (μY + eps) ^ 2) -
        cov[Num, Den; P] / (μY + eps) ^ 2) =
      (μX / μY) * (eps ^ 2 / (μY * (μY + eps))) -
        (μX / μY) * (eps / (μY + eps)) * (Var[Den; P] / (μY + eps) ^ 2) := by
  intro μX μY
  dsimp only [μX, μY]
  rw [deltaMethodBiasExpansion hNum hDen eps hμY hden]; field_simp [hμY, hden]; ring

end DeltaMethodBias

end Papers.arxiv_2510_14523
