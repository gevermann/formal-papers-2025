module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mouhamed Ndoye, Aba Diop, "Regularized
   zero-inflated Bernoulli regression model", arXiv:2502.16574 (v1),
   https://arxiv.org/abs/2502.16574v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16574.Asymptotics

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.StrongLaw

/-!
# Matrix Bartlett Identities and Asymptotic Regularity C3

Formalizes Section 3/4 matrix Bartlett identities (first score identity
$\mathbb{E}_{\theta_0}[\mathbb{W}_1 S_1^{\mathrm{exact}}(\theta_0)] = 0$ and second Bartlett
identity $\mathbb{E}_{\theta_0}[-\ddot{l}_1(\theta_0)] = \mathbb{E}_{\theta_0}[I_1(\theta_0)]$),
defines the asymptotic regularity condition `AsymptoticConditionC3` replacing the false
finite-sample Condition **C3** (`main.tex:283`), and proves that positive definiteness of the
population single-observation Fisher matrix implies `AsymptoticConditionC3` for both the expected
Fisher matrix and the empirical negative Hessian, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_16574.AsymptoticConditionC3`
* `Papers.arxiv_2502_16574.integral_designMatrixW_mulVec_exactScoreVec_eq_zero`
* `Papers.arxiv_2502_16574.integral_neg_exactHessianMatrix_eq_expectedFisherMatrix`
* `Papers.arxiv_2502_16574.tendsto_minEigenvalue_and_cond_of_entry_tendsto`
* `Papers.arxiv_2502_16574.asymptoticConditionC3_of_popFisher_posDef`
-/

public section

namespace Papers.arxiv_2502_16574

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix Topology

private lemma one_add_exp_pos (u : ℝ) : 0 < 1 + Real.exp u := by linarith [Real.exp_pos u]

/-! ## Asymptotic Regularity Condition C3 -/

/-- Asymptotic regularity condition **C3** (`AsymptoticConditionC3`): almost surely, the smallest
eigenvalues of both the sample expected Fisher matrix
$\mathbb{W}\mathbb{E}[\mathbf{D}(\theta_0)]\mathbb{W}'$
and the sample negative Hessian $-\ddot{l}_n(\theta_0)$ tend to $+\infty$, and eventually both
matrices are positive definite with condition numbers uniformly bounded by $c_2 > 0$. -/
def AsymptoticConditionC3 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {p q : ℕ} [NeZero (p + q)] (W : ℕ → Ω → ObsTuple p q) (θ₀ : ParamSpace p q) : Prop :=
  have : Nonempty (Fin p ⊕ Fin q) := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact Nat.pos_of_ne_zero (NeZero.ne (p + q)))
  ∃ c₂ : ℝ, 0 < c₂ ∧
    (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (expectedFisherMatrix_isHermitian
        (fun k : Fin n ↦ tupleToObs (W k ω)) (paramBeta θ₀) (paramGamma θ₀)).minEigenvalue)
      atTop atTop) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (neg_exactHessianMatrix_isHermitian
        (fun k : Fin n ↦ tupleToObs (W k ω)) (paramBeta θ₀) (paramGamma θ₀)).minEigenvalue)
      atTop atTop) ∧
    (∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      let s : Fin n → Observation p q := fun k ↦ tupleToObs (W k ω)
      let hF := expectedFisherMatrix_isHermitian s (paramBeta θ₀) (paramGamma θ₀)
      let hH := neg_exactHessianMatrix_isHermitian s (paramBeta θ₀) (paramGamma θ₀)
      (expectedFisherMatrix s (paramBeta θ₀) (paramGamma θ₀)).PosDef ∧
      (-exactHessianMatrix s (paramBeta θ₀) (paramGamma θ₀)).PosDef ∧
      hF.maxEigenvalue / hF.minEigenvalue < c₂ ∧
      hH.maxEigenvalue / hH.minEigenvalue < c₂)

/-- Extract almost-sure divergence of the smallest eigenvalue of the sample expected Fisher matrix
from `AsymptoticConditionC3`. -/
theorem AsymptoticConditionC3.ae_tendsto_minEigenvalue_expectedFisher
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p q : ℕ} [NeZero (p + q)]
    [Nonempty (Fin p ⊕ Fin q)] {W : ℕ → Ω → ObsTuple p q} {θ₀ : ParamSpace p q}
    (h : AsymptoticConditionC3 μ W θ₀) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (expectedFisherMatrix_isHermitian
        (fun k : Fin n ↦ tupleToObs (W k ω)) (paramBeta θ₀) (paramGamma θ₀)).minEigenvalue)
      atTop atTop := by
  simpa using h.choose_spec.2.1

/-! ## Matrix Bartlett Identities -/

private lemma abs_obsScoreBetaScalar_le_one {y u v : ℝ} (hy : y = 0 ∨ y = 1) :
    |obsScoreBetaScalar y u v| ≤ 1 := by
  rcases hy with rfl | rfl
  · rw [obsScoreBetaScalar_zero, abs_div, abs_neg, abs_of_pos (Real.exp_pos u),
      abs_of_pos (mul_pos (one_add_exp_pos u) (auxM_pos u v)),
      div_le_one (mul_pos (one_add_exp_pos u) (auxM_pos u v))]
    have hM : 1 ≤ auxM u v := by
      rw [auxM_def]; linarith [mul_pos (Real.exp_pos v) (one_add_exp_pos u)]
    have hexp : Real.exp u ≤ 1 + Real.exp u := by linarith
    nlinarith [Real.exp_pos u]
  · rw [obsScoreBetaScalar_one, abs_le]
    exact ⟨by linarith [Real.sigmoid_lt_one u], by linarith [Real.sigmoid_pos u]⟩

private lemma abs_obsScoreGammaScalar_le_one {y u v : ℝ} (hy : y = 0 ∨ y = 1) :
    |obsScoreGammaScalar y u v| ≤ 1 := by
  rcases hy with rfl | rfl
  · rw [obsScoreGammaScalar_zero, abs_div, abs_of_pos (Real.exp_pos _),
      abs_of_pos (mul_pos (one_add_exp_pos v) (auxM_pos u v)),
      div_le_one (mul_pos (one_add_exp_pos v) (auxM_pos u v))]
    have h1 : Real.exp (u + v) ≤ auxM u v := by
      rw [auxM_def, Real.exp_add, mul_comm (Real.exp u)]
      nlinarith [Real.exp_pos v]
    nlinarith [Real.exp_pos v, auxM_pos u v]
  · rw [obsScoreGammaScalar_one, abs_neg, abs_of_pos (Real.sigmoid_pos v)]
    exact (Real.sigmoid_lt_one v).le

private lemma abs_exactD1Scalar_le_two {y u v : ℝ} (hy : y = 0 ∨ y = 1) :
    |exactD1Scalar y u v| ≤ 2 := by
  have hsig : 0 ≤ Real.sigmoid u * (1 - Real.sigmoid u) ∧
      Real.sigmoid u * (1 - Real.sigmoid u) ≤ 1 := by
    have h0 : 0 ≤ Real.sigmoid u := (Real.sigmoid_pos u).le
    have h1 : Real.sigmoid u ≤ 1 := Real.sigmoid_le_one u
    exact ⟨by nlinarith, by nlinarith⟩
  rcases hy with rfl | rfl
  · rw [exactD1Scalar_def, zeroInd_zero, one_mul]
    have hM_eq : auxM u v = (1 + Real.exp v) + Real.exp (u + v) := by
      rw [auxM_def, Real.exp_add]; ring
    have hfrac_nn : 0 ≤ Real.exp (u + v) * (1 + Real.exp v) / auxM u v ^ 2 := by positivity
    have hfrac_le : Real.exp (u + v) * (1 + Real.exp v) / auxM u v ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos (auxM_pos u v)), hM_eq]
      nlinarith [Real.exp_pos (u + v), one_add_exp_pos v]
    rw [abs_le]; constructor <;> linarith
  · rw [exactD1Scalar_def, zeroInd_one, zero_mul, sub_zero, abs_of_nonneg hsig.1]
    linarith

private lemma abs_exactD2Scalar_le_two {y u v : ℝ} (hy : y = 0 ∨ y = 1) :
    |exactD2Scalar y u v| ≤ 2 := by
  have hsig : 0 ≤ Real.sigmoid v * (1 - Real.sigmoid v) ∧
      Real.sigmoid v * (1 - Real.sigmoid v) ≤ 1 := by
    have h0 : 0 ≤ Real.sigmoid v := (Real.sigmoid_pos v).le
    have h1 : Real.sigmoid v ≤ 1 := Real.sigmoid_le_one v
    exact ⟨by nlinarith, by nlinarith⟩
  rcases hy with rfl | rfl
  · rw [exactD2Scalar_def, zeroInd_zero, one_mul]
    have hM1 : 1 ≤ auxM u v := by
      rw [auxM_def]; linarith [mul_pos (Real.exp_pos v) (one_add_exp_pos u)]
    have hleM : Real.exp v * (1 + Real.exp u) ≤ auxM u v := by rw [auxM_def]; linarith
    have hfrac_nn : 0 ≤ Real.exp v * (1 + Real.exp u) / auxM u v ^ 2 := by positivity
    have hfrac_le : Real.exp v * (1 + Real.exp u) / auxM u v ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos (auxM_pos u v))]; nlinarith
    rw [abs_le]; constructor <;> linarith
  · rw [exactD2Scalar_def, zeroInd_one, zero_mul, sub_zero, abs_of_nonneg hsig.1]
    linarith

private lemma abs_exactD0Scalar_le_two {y u v : ℝ} (hy : y = 0 ∨ y = 1) :
    |exactD0Scalar y u v| ≤ 2 := by
  rcases hy with rfl | rfl
  · rw [exactD0Scalar_def, zeroInd_zero]
    have hM1 : 1 ≤ auxM u v := by
      rw [auxM_def]; linarith [mul_pos (Real.exp_pos v) (one_add_exp_pos u)]
    have hleM : Real.exp (u + v) ≤ auxM u v := by
      rw [auxM_def, Real.exp_add, mul_comm (Real.exp u)]; nlinarith [Real.exp_pos v]
    have hfrac_nn : 0 ≤ Real.exp (u + v) / auxM u v ^ 2 := by positivity
    have hfrac_le : Real.exp (u + v) / auxM u v ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos (auxM_pos u v))]; nlinarith
    rw [abs_le]; constructor <;> linarith
  · rw [exactD0Scalar_def, zeroInd_one]; simp

private lemma abs_expectedFisherD_le_one (u v : ℝ) :
    |expectedFisherD1 u v| ≤ 1 ∧ |expectedFisherD2 u v| ≤ 1 ∧ |expectedFisherD0 u v| ≤ 1 := by
  have hm1 : 1 ≤ auxM u v := by
    rw [auxM_def]; linarith [mul_pos (Real.exp_pos v) (one_add_exp_pos u)]
  have h1u : 1 ≤ (1 + Real.exp u) ^ 2 := by nlinarith [Real.exp_pos u]
  have h1v : 1 ≤ (1 + Real.exp v) ^ 2 := by nlinarith [Real.exp_pos v]
  have heu : Real.exp u ≤ (1 + Real.exp u) ^ 2 * auxM u v := by
    have : Real.exp u ≤ 1 + Real.exp u := by linarith
    nlinarith [Real.exp_pos u]
  have heuv : Real.exp (u + v) ≤ auxM u v := by
    rw [auxM_def, Real.exp_add, mul_comm (Real.exp u)]
    nlinarith [Real.exp_pos v]
  have hev : Real.exp (u + 2 * v) ≤ (1 + Real.exp v) ^ 2 * auxM u v := by
    have h2v : Real.exp (u + 2 * v) = Real.exp v * Real.exp (u + v) := by
      rw [← Real.exp_add]; congr 1; ring
    have hv1 : Real.exp v ≤ (1 + Real.exp v) ^ 2 := by nlinarith [Real.exp_pos v]
    rw [h2v]
    exact mul_le_mul hv1 heuv (Real.exp_pos _).le (by positivity)
  have he0 : Real.exp (u + v) ≤ (1 + Real.exp u) * (1 + Real.exp v) * auxM u v := by
    have h1uv : 1 ≤ (1 + Real.exp u) * (1 + Real.exp v) := by
      nlinarith [Real.exp_pos u, Real.exp_pos v]
    nlinarith [Real.exp_pos (u + v)]
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_pos (expectedFisherD1_pos u v), expectedFisherD1_def,
      div_le_one (mul_pos (pow_pos (one_add_exp_pos u) 2) (auxM_pos u v))]
    exact heu
  · rw [abs_of_pos (expectedFisherD2_pos u v), expectedFisherD2_def,
      div_le_one (mul_pos (pow_pos (one_add_exp_pos v) 2) (auxM_pos u v))]
    exact hev
  · rw [expectedFisherD0_def, abs_div, abs_neg, abs_of_pos (Real.exp_pos _),
      abs_of_pos (mul_pos (mul_pos (one_add_exp_pos u) (one_add_exp_pos v)) (auxM_pos u v)),
      div_le_one (mul_pos (mul_pos (one_add_exp_pos u) (one_add_exp_pos v)) (auxM_pos u v))]
    exact he0

private lemma measurable_dot_fst {p q : ℕ} (β : Fin p → ℝ) :
    Measurable fun w : ObsTuple p q ↦ β ⬝ᵥ w.2.1 := by
  simp only [dotProduct]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.mul ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))

private lemma measurable_dot_snd {p q : ℕ} (γ : Fin q → ℝ) :
    Measurable fun w : ObsTuple p q ↦ γ ⬝ᵥ w.2.2 := by
  simp only [dotProduct]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    measurable_const.mul ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))

private lemma measurable_auxM_obs {p q : ℕ} (β : Fin p → ℝ) (γ : Fin q → ℝ) :
    Measurable fun w : ObsTuple p q ↦ auxM (β ⬝ᵥ w.2.1) (γ ⬝ᵥ w.2.2) := by
  simp only [auxM_def]
  exact measurable_const.add ((measurable_dot_snd γ).exp.mul
    (measurable_const.add (measurable_dot_fst β).exp))

private lemma mul_diag_mulT_fa {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d : Fin n → ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (r : Fin m) (s : Fin k) :
    (A * Matrix.diagonal d * Bᵀ) r s = ∑ i : Fin n, d i * B s i * A r i := by
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma expectedFisherMatrix_apply_inl_inl {p q n : ℕ} (s : Fin n → Observation p q)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) (r s' : Fin p) :
    expectedFisherMatrix s β γ (Sum.inl r) (Sum.inl s') =
      ∑ i : Fin n, expectedFisherD1 (β ⬝ᵥ (s i).x) (γ ⬝ᵥ (s i).z) * (s i).x s' * (s i).x r := by
  rw [expectedFisherMatrix_def, expectedFisherWeightMatrix_def, designMatrixW_def,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.fromBlocks_apply₁₁, mul_diag_mulT_fa, designMatrixX_apply]

private lemma expectedFisherMatrix_apply_inl_inr {p q n : ℕ} (s : Fin n → Observation p q)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) (r : Fin p) (s' : Fin q) :
    expectedFisherMatrix s β γ (Sum.inl r) (Sum.inr s') =
      ∑ i : Fin n, expectedFisherD0 (β ⬝ᵥ (s i).x) (γ ⬝ᵥ (s i).z) * (s i).z s' * (s i).x r := by
  rw [expectedFisherMatrix_def, expectedFisherWeightMatrix_def, designMatrixW_def,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.fromBlocks_apply₁₂, mul_diag_mulT_fa, designMatrixX_apply, designMatrixZ_apply]

private lemma expectedFisherMatrix_apply_inr_inl {p q n : ℕ} (s : Fin n → Observation p q)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) (r : Fin q) (s' : Fin p) :
    expectedFisherMatrix s β γ (Sum.inr r) (Sum.inl s') =
      ∑ i : Fin n, expectedFisherD0 (β ⬝ᵥ (s i).x) (γ ⬝ᵥ (s i).z) * (s i).x s' * (s i).z r := by
  rw [expectedFisherMatrix_def, expectedFisherWeightMatrix_def, designMatrixW_def,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.fromBlocks_apply₂₁, mul_diag_mulT_fa, designMatrixX_apply, designMatrixZ_apply]

private lemma expectedFisherMatrix_apply_inr_inr {p q n : ℕ} (s : Fin n → Observation p q)
    (β : Fin p → ℝ) (γ : Fin q → ℝ) (r s' : Fin q) :
    expectedFisherMatrix s β γ (Sum.inr r) (Sum.inr s') =
      ∑ i : Fin n, expectedFisherD2 (β ⬝ᵥ (s i).x) (γ ⬝ᵥ (s i).z) * (s i).z s' * (s i).z r := by
  rw [expectedFisherMatrix_def, expectedFisherWeightMatrix_def, designMatrixW_def,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.fromBlocks_apply₂₂, mul_diag_mulT_fa, designMatrixZ_apply]

/-- **First Bartlett vector identity**: under `IsZIBerObservationLaw μ W θ₀` and bounded
covariates, the expected single-observation score vector vanishes identically:
$\mathbb{E}_{\theta_0}[\mathbb{W}_1 S_1^{\mathrm{exact}}(\theta_0)] = 0$. -/
theorem integral_designMatrixW_mulVec_exactScoreVec_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {p q : ℕ} {W : Ω → ObsTuple p q}
    {θ₀ : ParamSpace p q} (B : ℝ) (hW : IsZIBerObservationLaw μ W θ₀)
    (hbdd : ∀ᵐ ω ∂μ, (∀ i, |(W ω).2.1 i| ≤ B) ∧ (∀ j, |(W ω).2.2 j| ≤ B)) :
    ∀ r : Fin p ⊕ Fin q,
      ∫ ω, (designMatrixW (fun _ : Fin 1 ↦ tupleToObs (W ω)) *ᵥ
        exactScoreVec (fun _ : Fin 1 ↦ tupleToObs (W ω))
          (paramBeta θ₀) (paramGamma θ₀)) r ∂μ = 0 := by
  have hW_meas : Measurable W := (isZIBerObservationLaw_iff.mp hW).1
  have hbin := ae_binary_of_isZIBerObservationLaw hW
  have hu : Measurable fun w : ObsTuple p q ↦ paramBeta θ₀ ⬝ᵥ w.2.1 :=
    measurable_dot_fst (paramBeta θ₀)
  have hv : Measurable fun w : ObsTuple p q ↦ paramGamma θ₀ ⬝ᵥ w.2.2 :=
    measurable_dot_snd (paramGamma θ₀)
  have hJ : Measurable fun w : ObsTuple p q ↦ zeroInd w.1 := measurable_zeroInd.comp measurable_fst
  have hM : Measurable fun w : ObsTuple p q ↦ auxM (paramBeta θ₀ ⬝ᵥ w.2.1)
      (paramGamma θ₀ ⬝ᵥ w.2.2) := measurable_auxM_obs (paramBeta θ₀) (paramGamma θ₀)
  intro r
  rcases r with r | k
  · let g : ObsTuple p q → ℝ := fun w ↦
      obsScoreBetaScalar w.1 (paramBeta θ₀ ⬝ᵥ w.2.1) (paramGamma θ₀ ⬝ᵥ w.2.2) * w.2.1 r
    have hg_meas : Measurable g := by
      simp only [g, obsScoreBetaScalar_def]
      exact ((hJ.mul (hu.exp.neg.div ((measurable_const.add hu.exp).mul hM))).add
        ((measurable_const.sub hJ).mul (measurable_fst.sub
          (continuous_sigmoid.measurable.comp hu)))).mul
        ((measurable_pi_apply r).comp (measurable_fst.comp measurable_snd))
    have hg_int : Integrable (fun ω ↦ g (W ω)) μ := by
      refine Integrable.of_bound (hg_meas.comp hW_meas).aestronglyMeasurable (max B 0) ?_
      filter_upwards [hbin, hbdd] with ω hy ⟨hx, _⟩
      rw [Real.norm_eq_abs, abs_mul]
      calc |obsScoreBetaScalar (W ω).1 _ _| * |(W ω).2.1 r|
          ≤ 1 * max B 0 := mul_le_mul (abs_obsScoreBetaScalar_le_one hy)
            ((hx r).trans (le_max_left B 0)) (abs_nonneg _) zero_le_one
        _ = max B 0 := one_mul _
    have hreq : (fun ω ↦ (designMatrixW (fun _ : Fin 1 ↦ tupleToObs (W ω)) *ᵥ
        exactScoreVec (fun _ : Fin 1 ↦ tupleToObs (W ω)) (paramBeta θ₀) (paramGamma θ₀))
        (Sum.inl r)) = fun ω ↦ g (W ω) := by
      ext ω
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
        designMatrixW_apply_inl_inl, designMatrixW_apply_inl_inr, zero_mul, add_zero,
        exactScoreVec_apply_inl, tupleToObs_def, g]
      ring
    rw [hreq, (integral_eq_condExpected_of_isZIBerObservationLaw hW hg_meas hg_int).2]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp [g]
    have hbart := expected_obsScoreBetaScalar_eq_zero
      (paramBeta θ₀ ⬝ᵥ (W ω).2.1) (paramGamma θ₀ ⬝ᵥ (W ω).2.2)
    rw [ziberPmfVal_zero, ziberPmfVal_one] at hbart
    change (1 - ziberEventProb θ₀ (W ω).2.1 (W ω).2.2) *
        (obsScoreBetaScalar 0 (paramBeta θ₀ ⬝ᵥ (W ω).2.1)
          (paramGamma θ₀ ⬝ᵥ (W ω).2.2) * (W ω).2.1 r) +
      ziberEventProb θ₀ (W ω).2.1 (W ω).2.2 *
        (obsScoreBetaScalar 1 (paramBeta θ₀ ⬝ᵥ (W ω).2.1)
          (paramGamma θ₀ ⬝ᵥ (W ω).2.2) * (W ω).2.1 r) = 0
    rw [show (1 - Real.sigmoid (paramGamma θ₀ ⬝ᵥ (W ω).2.2)) *
        Real.sigmoid (paramBeta θ₀ ⬝ᵥ (W ω).2.1) =
        ziberEventProb θ₀ (W ω).2.1 (W ω).2.2 from by
      rw [ziberEventProb_def, probZeroInflation_def, probSusceptible_def]] at hbart
    rw [show Real.sigmoid (paramGamma θ₀ ⬝ᵥ (W ω).2.2) +
        (1 - Real.sigmoid (paramGamma θ₀ ⬝ᵥ (W ω).2.2)) *
          (1 - Real.sigmoid (paramBeta θ₀ ⬝ᵥ (W ω).2.1)) =
        1 - ziberEventProb θ₀ (W ω).2.1 (W ω).2.2 from by
      rw [ziberEventProb_def, probZeroInflation_def, probSusceptible_def]; ring] at hbart
    linear_combination (W ω).2.1 r * hbart
  · let g : ObsTuple p q → ℝ := fun w ↦
      obsScoreGammaScalar w.1 (paramBeta θ₀ ⬝ᵥ w.2.1) (paramGamma θ₀ ⬝ᵥ w.2.2) * w.2.2 k
    have hg_meas : Measurable g := by
      simp only [g, obsScoreGammaScalar_def]
      exact ((hJ.mul ((hv.exp.mul (measurable_const.add hu.exp)).div hM)).sub
        (continuous_sigmoid.measurable.comp hv)).mul
        ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))
    have hg_int : Integrable (fun ω ↦ g (W ω)) μ := by
      refine Integrable.of_bound (hg_meas.comp hW_meas).aestronglyMeasurable (max B 0) ?_
      filter_upwards [hbin, hbdd] with ω hy ⟨_, hz⟩
      rw [Real.norm_eq_abs, abs_mul]
      calc |obsScoreGammaScalar (W ω).1 _ _| * |(W ω).2.2 k|
          ≤ 1 * max B 0 := mul_le_mul (abs_obsScoreGammaScalar_le_one hy)
            ((hz k).trans (le_max_left B 0)) (abs_nonneg _) zero_le_one
        _ = max B 0 := one_mul _
    have hreq : (fun ω ↦ (designMatrixW (fun _ : Fin 1 ↦ tupleToObs (W ω)) *ᵥ
        exactScoreVec (fun _ : Fin 1 ↦ tupleToObs (W ω)) (paramBeta θ₀) (paramGamma θ₀))
        (Sum.inr k)) = fun ω ↦ g (W ω) := by
      ext ω
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
        designMatrixW_apply_inr_inl, designMatrixW_apply_inr_inr, zero_mul, zero_add,
        exactScoreVec_apply_inr, tupleToObs_def, g]
      ring
    rw [hreq, (integral_eq_condExpected_of_isZIBerObservationLaw hW hg_meas hg_int).2]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp [g]
    have hbart := expected_obsScoreGammaScalar_eq_zero
      (paramBeta θ₀ ⬝ᵥ (W ω).2.1) (paramGamma θ₀ ⬝ᵥ (W ω).2.2)
    rw [ziberPmfVal_zero, ziberPmfVal_one] at hbart
    rw [show (1 - Real.sigmoid (paramGamma θ₀ ⬝ᵥ (W ω).2.2)) *
        Real.sigmoid (paramBeta θ₀ ⬝ᵥ (W ω).2.1) =
        ziberEventProb θ₀ (W ω).2.1 (W ω).2.2 from by
      rw [ziberEventProb_def, probZeroInflation_def, probSusceptible_def]] at hbart
    rw [show Real.sigmoid (paramGamma θ₀ ⬝ᵥ (W ω).2.2) +
        (1 - Real.sigmoid (paramGamma θ₀ ⬝ᵥ (W ω).2.2)) *
          (1 - Real.sigmoid (paramBeta θ₀ ⬝ᵥ (W ω).2.1)) =
        1 - ziberEventProb θ₀ (W ω).2.1 (W ω).2.2 from by
      rw [ziberEventProb_def, probZeroInflation_def, probSusceptible_def]; ring] at hbart
    change (1 - ziberEventProb θ₀ (W ω).2.1 (W ω).2.2) *
        (obsScoreGammaScalar 0 (paramBeta θ₀ ⬝ᵥ (W ω).2.1)
          (paramGamma θ₀ ⬝ᵥ (W ω).2.2) * (W ω).2.2 k) +
      ziberEventProb θ₀ (W ω).2.1 (W ω).2.2 *
        (obsScoreGammaScalar 1 (paramBeta θ₀ ⬝ᵥ (W ω).2.1)
          (paramGamma θ₀ ⬝ᵥ (W ω).2.2) * (W ω).2.2 k) = 0
    linear_combination (W ω).2.2 k * hbart

/-- **Second Bartlett matrix identity**: under `IsZIBerObservationLaw μ W θ₀` and bounded
covariates, the expected single-observation negative Hessian equals the expected Fisher information
matrix entrywise: $\mathbb{E}_{\theta_0}[-\ddot{l}_1(\theta_0)] =
\mathbb{E}_{\theta_0}[I_1(\theta_0)]$. -/
theorem integral_neg_exactHessianMatrix_eq_expectedFisherMatrix {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {p q : ℕ} {W : Ω → ObsTuple p q}
    {θ₀ : ParamSpace p q} (B : ℝ) (hW : IsZIBerObservationLaw μ W θ₀)
    (hbdd : ∀ᵐ ω ∂μ, (∀ i, |(W ω).2.1 i| ≤ B) ∧ (∀ j, |(W ω).2.2 j| ≤ B)) :
    ∀ r s : Fin p ⊕ Fin q,
      ∫ ω, (-exactHessianMatrix (fun _ : Fin 1 ↦ tupleToObs (W ω))
        (paramBeta θ₀) (paramGamma θ₀)) r s ∂μ =
      ∫ ω, expectedFisherMatrix (fun _ : Fin 1 ↦ tupleToObs (W ω))
        (paramBeta θ₀) (paramGamma θ₀) r s ∂μ := by
  have hW_meas : Measurable W := (isZIBerObservationLaw_iff.mp hW).1
  have hbin := ae_binary_of_isZIBerObservationLaw hW
  have hu : Measurable fun w : ObsTuple p q ↦ paramBeta θ₀ ⬝ᵥ w.2.1 :=
    measurable_dot_fst (paramBeta θ₀)
  have hv : Measurable fun w : ObsTuple p q ↦ paramGamma θ₀ ⬝ᵥ w.2.2 :=
    measurable_dot_snd (paramGamma θ₀)
  have hJ : Measurable fun w : ObsTuple p q ↦ zeroInd w.1 := measurable_zeroInd.comp measurable_fst
  have hM : Measurable fun w : ObsTuple p q ↦ auxM (paramBeta θ₀ ⬝ᵥ w.2.1)
      (paramGamma θ₀ ⬝ᵥ w.2.2) := measurable_auxM_obs (paramBeta θ₀) (paramGamma θ₀)
  have hsig_u : Measurable fun w : ObsTuple p q ↦ Real.sigmoid (paramBeta θ₀ ⬝ᵥ w.2.1) :=
    continuous_sigmoid.measurable.comp hu
  have hsig_v : Measurable fun w : ObsTuple p q ↦ Real.sigmoid (paramGamma θ₀ ⬝ᵥ w.2.2) :=
    continuous_sigmoid.measurable.comp hv
  have hq_rew : ∀ u v : ℝ,
      Real.sigmoid v + (1 - Real.sigmoid v) * (1 - Real.sigmoid u) =
        1 - (1 - Real.sigmoid v) * Real.sigmoid u := fun u v ↦ by ring
  intro r s
  rcases r with r | r <;> rcases s with s | s
  · let g : ObsTuple p q → ℝ := fun w ↦
      exactD1Scalar w.1 (paramBeta θ₀ ⬝ᵥ w.2.1) (paramGamma θ₀ ⬝ᵥ w.2.2) * w.2.1 s * w.2.1 r
    have hg_meas : Measurable g := by
      simp only [g, exactD1Scalar_def]
      exact (((hsig_u.mul (measurable_const.sub hsig_u)).sub
        (hJ.mul (((hu.add hv).exp.mul (measurable_const.add hv.exp)).div (hM.pow_const 2)))).mul
        ((measurable_pi_apply s).comp (measurable_fst.comp measurable_snd))).mul
        ((measurable_pi_apply r).comp (measurable_fst.comp measurable_snd))
    have hg_int : Integrable (fun ω ↦ g (W ω)) μ := by
      refine Integrable.of_bound (hg_meas.comp hW_meas).aestronglyMeasurable (2 * (max B 0) ^ 2) ?_
      filter_upwards [hbin, hbdd] with ω hy ⟨hx, _⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |exactD1Scalar (W ω).1 _ _| * |(W ω).2.1 s| * |(W ω).2.1 r|
          ≤ 2 * max B 0 * max B 0 := mul_le_mul
            (mul_le_mul (abs_exactD1Scalar_le_two hy) ((hx s).trans (le_max_left B 0))
              (abs_nonneg _) zero_le_two)
            ((hx r).trans (le_max_left B 0)) (abs_nonneg _) (by positivity)
        _ = 2 * (max B 0) ^ 2 := by ring
    have hreq : (fun ω ↦ (-exactHessianMatrix (fun _ : Fin 1 ↦ tupleToObs (W ω))
        (paramBeta θ₀) (paramGamma θ₀)) (Sum.inl r) (Sum.inl s)) = fun ω ↦ g (W ω) := by
      ext ω
      rw [Matrix.neg_apply, exactHessianMatrix_apply_inl_inl, Fin.sum_univ_one]
      simp [g, tupleToObs_def]
    rw [hreq, (integral_eq_condExpected_of_isZIBerObservationLaw hW hg_meas hg_int).2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hbart := expected_exactD1Scalar_eq
      (paramBeta θ₀ ⬝ᵥ (W ω).2.1) (paramGamma θ₀ ⬝ᵥ (W ω).2.2)
    rw [ziberPmfVal_zero, ziberPmfVal_one, hq_rew] at hbart
    dsimp [g]
    rw [expectedFisherMatrix_apply_inl_inl, Fin.sum_univ_one]
    simp only [tupleToObs_def]
    rw [show (1 - Real.sigmoid (paramGamma θ₀ ⬝ᵥ (W ω).2.2)) *
        Real.sigmoid (paramBeta θ₀ ⬝ᵥ (W ω).2.1) =
        ziberEventProb θ₀ (W ω).2.1 (W ω).2.2 from by
      rw [ziberEventProb_def, probZeroInflation_def, probSusceptible_def]] at hbart
    linear_combination (W ω).2.1 s * (W ω).2.1 r * hbart
  · let g : ObsTuple p q → ℝ := fun w ↦
      exactD0Scalar w.1 (paramBeta θ₀ ⬝ᵥ w.2.1) (paramGamma θ₀ ⬝ᵥ w.2.2) * w.2.2 s * w.2.1 r
    have hg_meas : Measurable g := by
      simp only [g, exactD0Scalar_def]
      exact ((hJ.neg.mul ((hu.add hv).exp.div (hM.pow_const 2))).mul
        ((measurable_pi_apply s).comp (measurable_snd.comp measurable_snd))).mul
        ((measurable_pi_apply r).comp (measurable_fst.comp measurable_snd))
    have hg_int : Integrable (fun ω ↦ g (W ω)) μ := by
      refine Integrable.of_bound (hg_meas.comp hW_meas).aestronglyMeasurable (2 * (max B 0) ^ 2) ?_
      filter_upwards [hbin, hbdd] with ω hy ⟨hx, hz⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |exactD0Scalar (W ω).1 _ _| * |(W ω).2.2 s| * |(W ω).2.1 r|
          ≤ 2 * max B 0 * max B 0 := mul_le_mul
            (mul_le_mul (abs_exactD0Scalar_le_two hy) ((hz s).trans (le_max_left B 0))
              (abs_nonneg _) zero_le_two)
            ((hx r).trans (le_max_left B 0)) (abs_nonneg _) (by positivity)
        _ = 2 * (max B 0) ^ 2 := by ring
    have hreq : (fun ω ↦ (-exactHessianMatrix (fun _ : Fin 1 ↦ tupleToObs (W ω))
        (paramBeta θ₀) (paramGamma θ₀)) (Sum.inl r) (Sum.inr s)) = fun ω ↦ g (W ω) := by
      ext ω
      rw [Matrix.neg_apply, exactHessianMatrix_apply_inl_inr, Fin.sum_univ_one]
      simp [g, tupleToObs_def]
    rw [hreq, (integral_eq_condExpected_of_isZIBerObservationLaw hW hg_meas hg_int).2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hbart := expected_exactD0Scalar_eq
      (paramBeta θ₀ ⬝ᵥ (W ω).2.1) (paramGamma θ₀ ⬝ᵥ (W ω).2.2)
    rw [ziberPmfVal_zero, ziberPmfVal_one, hq_rew] at hbart
    dsimp [g]
    rw [expectedFisherMatrix_apply_inl_inr, Fin.sum_univ_one]
    simp only [tupleToObs_def]
    rw [show (1 - Real.sigmoid (paramGamma θ₀ ⬝ᵥ (W ω).2.2)) *
        Real.sigmoid (paramBeta θ₀ ⬝ᵥ (W ω).2.1) =
        ziberEventProb θ₀ (W ω).2.1 (W ω).2.2 from by
      rw [ziberEventProb_def, probZeroInflation_def, probSusceptible_def]] at hbart
    linear_combination (W ω).2.2 s * (W ω).2.1 r * hbart
  · let g : ObsTuple p q → ℝ := fun w ↦
      exactD0Scalar w.1 (paramBeta θ₀ ⬝ᵥ w.2.1) (paramGamma θ₀ ⬝ᵥ w.2.2) * w.2.1 s * w.2.2 r
    have hg_meas : Measurable g := by
      simp only [g, exactD0Scalar_def]
      exact ((hJ.neg.mul ((hu.add hv).exp.div (hM.pow_const 2))).mul
        ((measurable_pi_apply s).comp (measurable_fst.comp measurable_snd))).mul
        ((measurable_pi_apply r).comp (measurable_snd.comp measurable_snd))
    have hg_int : Integrable (fun ω ↦ g (W ω)) μ := by
      refine Integrable.of_bound (hg_meas.comp hW_meas).aestronglyMeasurable (2 * (max B 0) ^ 2) ?_
      filter_upwards [hbin, hbdd] with ω hy ⟨hx, hz⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |exactD0Scalar (W ω).1 _ _| * |(W ω).2.1 s| * |(W ω).2.2 r|
          ≤ 2 * max B 0 * max B 0 := mul_le_mul
            (mul_le_mul (abs_exactD0Scalar_le_two hy) ((hx s).trans (le_max_left B 0))
              (abs_nonneg _) zero_le_two)
            ((hz r).trans (le_max_left B 0)) (abs_nonneg _) (by positivity)
        _ = 2 * (max B 0) ^ 2 := by ring
    have hreq : (fun ω ↦ (-exactHessianMatrix (fun _ : Fin 1 ↦ tupleToObs (W ω))
        (paramBeta θ₀) (paramGamma θ₀)) (Sum.inr r) (Sum.inl s)) = fun ω ↦ g (W ω) := by
      ext ω
      rw [Matrix.neg_apply, exactHessianMatrix_apply_inr_inl, Fin.sum_univ_one]
      simp [g, tupleToObs_def]
    rw [hreq, (integral_eq_condExpected_of_isZIBerObservationLaw hW hg_meas hg_int).2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hbart := expected_exactD0Scalar_eq
      (paramBeta θ₀ ⬝ᵥ (W ω).2.1) (paramGamma θ₀ ⬝ᵥ (W ω).2.2)
    rw [ziberPmfVal_zero, ziberPmfVal_one, hq_rew] at hbart
    dsimp [g]
    rw [expectedFisherMatrix_apply_inr_inl, Fin.sum_univ_one]
    simp only [tupleToObs_def]
    rw [show (1 - Real.sigmoid (paramGamma θ₀ ⬝ᵥ (W ω).2.2)) *
        Real.sigmoid (paramBeta θ₀ ⬝ᵥ (W ω).2.1) =
        ziberEventProb θ₀ (W ω).2.1 (W ω).2.2 from by
      rw [ziberEventProb_def, probZeroInflation_def, probSusceptible_def]] at hbart
    linear_combination (W ω).2.1 s * (W ω).2.2 r * hbart
  · let g : ObsTuple p q → ℝ := fun w ↦
      exactD2Scalar w.1 (paramBeta θ₀ ⬝ᵥ w.2.1) (paramGamma θ₀ ⬝ᵥ w.2.2) * w.2.2 s * w.2.2 r
    have hg_meas : Measurable g := by
      simp only [g, exactD2Scalar_def]
      exact (((hsig_v.mul (measurable_const.sub hsig_v)).sub
        (hJ.mul ((hv.exp.mul (measurable_const.add hu.exp)).div (hM.pow_const 2)))).mul
        ((measurable_pi_apply s).comp (measurable_snd.comp measurable_snd))).mul
        ((measurable_pi_apply r).comp (measurable_snd.comp measurable_snd))
    have hg_int : Integrable (fun ω ↦ g (W ω)) μ := by
      refine Integrable.of_bound (hg_meas.comp hW_meas).aestronglyMeasurable (2 * (max B 0) ^ 2) ?_
      filter_upwards [hbin, hbdd] with ω hy ⟨_, hz⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |exactD2Scalar (W ω).1 _ _| * |(W ω).2.2 s| * |(W ω).2.2 r|
          ≤ 2 * max B 0 * max B 0 := mul_le_mul
            (mul_le_mul (abs_exactD2Scalar_le_two hy) ((hz s).trans (le_max_left B 0))
              (abs_nonneg _) zero_le_two)
            ((hz r).trans (le_max_left B 0)) (abs_nonneg _) (by positivity)
        _ = 2 * (max B 0) ^ 2 := by ring
    have hreq : (fun ω ↦ (-exactHessianMatrix (fun _ : Fin 1 ↦ tupleToObs (W ω))
        (paramBeta θ₀) (paramGamma θ₀)) (Sum.inr r) (Sum.inr s)) = fun ω ↦ g (W ω) := by
      ext ω
      rw [Matrix.neg_apply, exactHessianMatrix_apply_inr_inr, Fin.sum_univ_one]
      simp [g, tupleToObs_def]
    rw [hreq, (integral_eq_condExpected_of_isZIBerObservationLaw hW hg_meas hg_int).2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hbart := expected_exactD2Scalar_eq
      (paramBeta θ₀ ⬝ᵥ (W ω).2.1) (paramGamma θ₀ ⬝ᵥ (W ω).2.2)
    rw [ziberPmfVal_zero, ziberPmfVal_one, hq_rew] at hbart
    dsimp [g]
    rw [expectedFisherMatrix_apply_inr_inr, Fin.sum_univ_one]
    simp only [tupleToObs_def]
    rw [show (1 - Real.sigmoid (paramGamma θ₀ ⬝ᵥ (W ω).2.2)) *
        Real.sigmoid (paramBeta θ₀ ⬝ᵥ (W ω).2.1) =
        ziberEventProb θ₀ (W ω).2.1 (W ω).2.2 from by
      rw [ziberEventProb_def, probZeroInflation_def, probSusceptible_def]] at hbart
    linear_combination (W ω).2.2 s * (W ω).2.2 r * hbart

/-! ## Asymptotic Spectral Growth and Condition Number Stability -/

private lemma isHermitian_smul_real {ι : Type*}
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (c : ℝ) : (c • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]

private lemma minEigenvalue_smul_pos {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c) :
    (isHermitian_smul_real hA c).minEigenvalue = c * hA.minEigenvalue := by
  have hcA := isHermitian_smul_real hA c
  refine le_antisymm ?_ ?_
  · obtain ⟨i, hi⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
    let v : ι → ℝ := ⇑(hA.eigenvectorBasis i)
    have hvv : v ⬝ᵥ v = 1 := by
      have hsq : ‖hA.eigenvectorBasis i‖ ^ 2 = 1 := by
        rw [hA.eigenvectorBasis.orthonormal.1 i, one_pow]
      rw [EuclideanSpace.real_norm_sq_eq] at hsq
      simpa only [v, dotProduct, sq] using hsq
    have hle := hcA.minEigenvalue_mul_dotProduct_le v
    rw [hvv, mul_one, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hle
    have hv_eig : A *ᵥ v = hA.eigenvalues i • v := by
      simpa [v] using hA.mulVec_eigenvectorBasis i
    rw [hv_eig, dotProduct_smul, smul_eq_mul, hvv, mul_one, hi] at hle
    exact hle
  · obtain ⟨j, hj⟩ := hcA.isLeast_range_eigenvalues_minEigenvalue.1
    let w : ι → ℝ := ⇑(hcA.eigenvectorBasis j)
    have hww : w ⬝ᵥ w = 1 := by
      have hsq : ‖hcA.eigenvectorBasis j‖ ^ 2 = 1 := by
        rw [hcA.eigenvectorBasis.orthonormal.1 j, one_pow]
      rw [EuclideanSpace.real_norm_sq_eq] at hsq
      simpa only [w, dotProduct, sq] using hsq
    have hle := mul_le_mul_of_nonneg_left (hA.minEigenvalue_mul_dotProduct_le w) hc.le
    rw [hww, mul_one] at hle
    rw [show c * (w ⬝ᵥ (A *ᵥ w)) = w ⬝ᵥ ((c • A) *ᵥ w) by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]] at hle
    have hw_eig : (c • A) *ᵥ w = hcA.eigenvalues j • w := by
      simpa [w] using hcA.mulVec_eigenvectorBasis j
    rw [hw_eig, dotProduct_smul, smul_eq_mul, hww, mul_one, hj] at hle
    exact hle

private lemma maxEigenvalue_smul_pos {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c) :
    (isHermitian_smul_real hA c).maxEigenvalue = c * hA.maxEigenvalue := by
  have hcA := isHermitian_smul_real hA c
  have hneg_eq : -hcA.maxEigenvalue = hcA.neg.minEigenvalue := hcA.minEigenvalue_neg.symm
  have hcongr : hcA.neg.minEigenvalue = (isHermitian_smul_real hA.neg c).minEigenvalue :=
    Matrix.IsHermitian.minEigenvalue_congr (smul_neg c A).symm hcA.neg
      (isHermitian_smul_real hA.neg c)
  have hmin : (isHermitian_smul_real hA.neg c).minEigenvalue = c * hA.neg.minEigenvalue :=
    minEigenvalue_smul_pos hA.neg hc
  have hnegA : hA.neg.minEigenvalue = -hA.maxEigenvalue := hA.minEigenvalue_neg
  calc (isHermitian_smul_real hA c).maxEigenvalue
      = -(-hcA.maxEigenvalue) := (neg_neg _).symm
    _ = -hcA.neg.minEigenvalue := by rw [hneg_eq]
    _ = -(isHermitian_smul_real hA.neg c).minEigenvalue := by rw [hcongr]
    _ = -(c * hA.neg.minEigenvalue) := by rw [hmin]
    _ = -(c * -hA.maxEigenvalue) := by rw [hnegA]
    _ = c * hA.maxEigenvalue := by ring

/-- If a sequence of real Hermitian matrices $A_n$ satisfies $n^{-1} A_n \to P$ entrywise where
$P$ has strictly positive minimum eigenvalue, then $\lambda_{\min}(A_n) \to +\infty$, $A_n$ is
eventually positive definite, and the condition number $\lambda_{\max}(A_n) / \lambda_{\min}(A_n)$
is eventually uniformly bounded. -/
theorem tendsto_minEigenvalue_and_cond_of_entry_tendsto {ι : Type*} [Fintype ι]
    [Nonempty ι] [DecidableEq ι] {A : ℕ → Matrix ι ι ℝ} (hA : ∀ n, (A n).IsHermitian)
    {pop : Matrix ι ι ℝ} (hpop : pop.IsHermitian) (hpop_pos : 0 < hpop.minEigenvalue)
    (htend : ∀ r s, Tendsto (fun n : ℕ ↦ (A n r s) / (n : ℝ)) atTop (𝓝 (pop r s))) :
    Tendsto (fun n : ℕ ↦ (hA n).minEigenvalue) atTop atTop ∧
      ∀ᶠ n : ℕ in atTop, (A n).PosDef ∧
        (hA n).maxEigenvalue / (hA n).minEigenvalue <
          (hpop.maxEigenvalue + hpop.minEigenvalue) / (hpop.minEigenvalue / 2) + 1 := by
  let d : ℕ := Fintype.card ι
  have hd_pos : 0 < d := Fintype.card_pos
  let ε : ℝ := hpop.minEigenvalue / (2 * (d : ℝ))
  have hε : 0 < ε := div_pos hpop_pos (by positivity)
  have hev_entry : ∀ᶠ n : ℕ in atTop, ∀ r s : ι, |A n r s / (n : ℝ) - pop r s| ≤ ε := by
    rw [eventually_all]
    intro r
    rw [eventually_all]
    intro s
    filter_upwards [Metric.tendsto_atTop.mp (htend r s) ε hε |> Filter.eventually_atTop.mpr]
      with n hn
    simpa [Real.dist_eq] using hn.le
  have hbound : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧
      (hpop.minEigenvalue / 2) * (n : ℝ) ≤ (hA n).minEigenvalue ∧
      (hA n).maxEigenvalue ≤ (hpop.maxEigenvalue + hpop.minEigenvalue / 2) * (n : ℝ) := by
    filter_upwards [hev_entry, eventually_ge_atTop 1] with n hn_ent hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    let Bn : Matrix ι ι ℝ := (n : ℝ)⁻¹ • A n
    have hBn := isHermitian_smul_real (hA n) (n : ℝ)⁻¹
    have hmin_pert := hBn.abs_minEigenvalue_sub_le_of_entry_le hpop fun r s ↦ by
      simpa [Bn, Real.norm_eq_abs, smul_eq_mul, inv_mul_eq_div] using hn_ent r s
    have hmax_pert := hBn.abs_maxEigenvalue_sub_le_of_entry_le hpop fun r s ↦ by
      simpa [Bn, Real.norm_eq_abs, smul_eq_mul, inv_mul_eq_div] using hn_ent r s
    have hdε : (Fintype.card ι : ℝ) * ε = hpop.minEigenvalue / 2 := by
      dsimp [ε, d]; field_simp [Nat.cast_ne_zero.mpr hd_pos.ne']
    rw [hdε, abs_le] at hmin_pert hmax_pert
    have hmin_eq : hBn.minEigenvalue = (n : ℝ)⁻¹ * (hA n).minEigenvalue :=
      minEigenvalue_smul_pos (hA n) (inv_pos.mpr hn_pos)
    have hmax_eq : hBn.maxEigenvalue = (n : ℝ)⁻¹ * (hA n).maxEigenvalue :=
      maxEigenvalue_smul_pos (hA n) (inv_pos.mpr hn_pos)
    refine ⟨hn1, ?_, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_left (by linarith [hmin_pert.1, hmin_eq] :
        hpop.minEigenvalue / 2 ≤ (n : ℝ)⁻¹ * (hA n).minEigenvalue) hn_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at h1
      linarith
    · have h2 := mul_le_mul_of_nonneg_left (by linarith [hmax_pert.2, hmax_eq] :
        (n : ℝ)⁻¹ * (hA n).maxEigenvalue ≤ hpop.maxEigenvalue + hpop.minEigenvalue / 2) hn_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at h2
      linarith
  refine ⟨?_, ?_⟩
  · rw [tendsto_atTop]
    intro M
    filter_upwards [hbound, Filter.eventually_atTop.mpr
      ⟨Nat.ceil (2 * max M 0 / hpop.minEigenvalue) + 1, fun _ h ↦ h⟩] with n ⟨_, hmin, _⟩ hnM
    have hceil : 2 * max M 0 / hpop.minEigenvalue ≤
        (Nat.ceil (2 * max M 0 / hpop.minEigenvalue) : ℝ) := Nat.le_ceil _
    have hcast : ((Nat.ceil (2 * max M 0 / hpop.minEigenvalue) + 1 : ℕ) : ℝ) ≤ (n : ℝ) :=
      Nat.cast_le.mpr hnM
    push_cast at hcast
    have hn_big : 2 * max M 0 / hpop.minEigenvalue ≤ (n : ℝ) := by linarith
    have hprod : max M 0 ≤ (hpop.minEigenvalue / 2) * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hn_big hpop_pos.le
      have hdiv : hpop.minEigenvalue * (2 * max M 0 / hpop.minEigenvalue) = 2 * max M 0 :=
        mul_div_cancel₀ _ hpop_pos.ne'
      linarith
    exact (le_max_left M 0).trans (hprod.trans hmin)
  · filter_upwards [hbound] with n ⟨hn1, hmin, hmax⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmin_pos : 0 < (hA n).minEigenvalue :=
      lt_of_lt_of_le (mul_pos (half_pos hpop_pos) hn_pos) hmin
    refine ⟨(hA n).posDef_iff_minEigenvalue_pos.mpr hmin_pos, ?_⟩
    have hle_max : 0 ≤ hpop.maxEigenvalue + hpop.minEigenvalue / 2 := by
      linarith [hpop.minEigenvalue_le_maxEigenvalue]
    have hdiv_le : (hA n).maxEigenvalue / (hA n).minEigenvalue ≤
        (hpop.maxEigenvalue + hpop.minEigenvalue / 2) / (hpop.minEigenvalue / 2) := by
      rw [show (hpop.maxEigenvalue + hpop.minEigenvalue / 2) / (hpop.minEigenvalue / 2) =
          ((hpop.maxEigenvalue + hpop.minEigenvalue / 2) * (n : ℝ)) /
            ((hpop.minEigenvalue / 2) * (n : ℝ)) from
        (mul_div_mul_right _ _ hn_pos.ne').symm]
      exact div_le_div₀ (mul_nonneg hle_max hn_pos.le) hmax
        (mul_pos (half_pos hpop_pos) hn_pos) hmin
    have hlt : (hpop.maxEigenvalue + hpop.minEigenvalue / 2) / (hpop.minEigenvalue / 2) <
        (hpop.maxEigenvalue + hpop.minEigenvalue) / (hpop.minEigenvalue / 2) + 1 := by
      have hsub : (hpop.maxEigenvalue + hpop.minEigenvalue / 2) / (hpop.minEigenvalue / 2) ≤
          (hpop.maxEigenvalue + hpop.minEigenvalue) / (hpop.minEigenvalue / 2) :=
        div_le_div_of_nonneg_right (by linarith) (half_pos hpop_pos).le
      linarith
    exact lt_of_le_of_lt hdiv_le hlt

/-- When the single-observation expected Fisher information matrix $I_1(\theta_0)$ has strictly
positive minimum eigenvalue on an i.i.d. bounded ZIBerRM process, `AsymptoticConditionC3` holds
for **both** the expected Fisher matrix $\mathbb{W}\mathbb{E}[\mathbf{D}(\theta_0)]\mathbb{W}'$
and the empirical negative Hessian $-\ddot{l}_n(\theta_0)$. -/
theorem asymptoticConditionC3_of_popFisher_posDef {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p q : ℕ} [NeZero (p + q)]
    [Nonempty (Fin p ⊕ Fin q)] {W : ℕ → Ω → ObsTuple p q} (B : ℝ) (θ₀ : ParamSpace p q)
    (hindep : Pairwise fun i j ↦ IndepFun (W i) (W j) μ)
    (hident : ∀ k, IdentDistrib (W k) (W 0) μ μ)
    (hW0 : IsZIBerObservationLaw μ (W 0) θ₀)
    (hbdd : ∀ᵐ ω ∂μ, (∀ i, |(W 0 ω).2.1 i| ≤ B) ∧ (∀ j, |(W 0 ω).2.2 j| ≤ B))
    (popFisher : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ)
    (hpop_herm : popFisher.IsHermitian)
    (hpop_entry : ∀ r s : Fin p ⊕ Fin q,
      popFisher r s = ∫ ω, expectedFisherMatrix (fun _ : Fin 1 ↦ tupleToObs (W 0 ω))
        (paramBeta θ₀) (paramGamma θ₀) r s ∂μ)
    (hpop_pos : 0 < hpop_herm.minEigenvalue) :
    AsymptoticConditionC3 μ W θ₀ := by
  have hW0_meas : Measurable (W 0) := (isZIBerObservationLaw_iff.mp hW0).1
  have hbin : ∀ᵐ ω ∂μ, ((W 0 ω).1 = 0 ∨ (W 0 ω).1 = 1) ∧
      (∀ i, |(W 0 ω).2.1 i| ≤ B) ∧ (∀ j, |(W 0 ω).2.2 j| ≤ B) := by
    filter_upwards [ae_binary_of_isZIBerObservationLaw hW0, hbdd] with ω hy ⟨hx, hz⟩
    exact ⟨hy, hx, hz⟩
  have hcont_F : ∀ r s, Continuous fun w : ObsTuple p q ↦
      expectedFisherMatrix (fun _ : Fin 1 ↦ tupleToObs w) (paramBeta θ₀) (paramGamma θ₀) r s := by
    intro r s
    have hu : Continuous fun w : ObsTuple p q ↦ paramBeta θ₀ ⬝ᵥ w.2.1 :=
      continuous_finsetSum Finset.univ fun i _ ↦
        continuous_const.mul ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
    have hv : Continuous fun w : ObsTuple p q ↦ paramGamma θ₀ ⬝ᵥ w.2.2 :=
      continuous_finsetSum Finset.univ fun j _ ↦
        continuous_const.mul ((continuous_apply j).comp (continuous_snd.comp continuous_snd))
    have hM_cont : Continuous fun w : ObsTuple p q ↦
        auxM (paramBeta θ₀ ⬝ᵥ w.2.1) (paramGamma θ₀ ⬝ᵥ w.2.2) := by
      simp only [auxM_def]
      exact continuous_const.add ((Real.continuous_exp.comp hv).mul
        (continuous_const.add (Real.continuous_exp.comp hu)))
    rcases r with r | r <;> rcases s with s | s
    · simp only [expectedFisherMatrix_apply_inl_inl, Fin.sum_univ_one, tupleToObs_def,
        expectedFisherD1_def]
      exact (((Real.continuous_exp.comp hu).div
        (((continuous_const.add (Real.continuous_exp.comp hu)).pow 2).mul hM_cont) fun w ↦
          mul_ne_zero (pow_ne_zero 2 (one_add_exp_pos _).ne') (auxM_pos _ _).ne').mul
        ((continuous_apply s).comp (continuous_fst.comp continuous_snd))).mul
        ((continuous_apply r).comp (continuous_fst.comp continuous_snd))
    · simp only [expectedFisherMatrix_apply_inl_inr, Fin.sum_univ_one, tupleToObs_def,
        expectedFisherD0_def]
      exact (((Real.continuous_exp.comp (hu.add hv)).neg.div
        (((continuous_const.add (Real.continuous_exp.comp hu)).mul
          (continuous_const.add (Real.continuous_exp.comp hv))).mul hM_cont) fun w ↦
          mul_ne_zero (mul_ne_zero (one_add_exp_pos _).ne' (one_add_exp_pos _).ne')
            (auxM_pos _ _).ne').mul
        ((continuous_apply s).comp (continuous_snd.comp continuous_snd))).mul
        ((continuous_apply r).comp (continuous_fst.comp continuous_snd))
    · simp only [expectedFisherMatrix_apply_inr_inl, Fin.sum_univ_one, tupleToObs_def,
        expectedFisherD0_def]
      exact (((Real.continuous_exp.comp (hu.add hv)).neg.div
        (((continuous_const.add (Real.continuous_exp.comp hu)).mul
          (continuous_const.add (Real.continuous_exp.comp hv))).mul hM_cont) fun w ↦
          mul_ne_zero (mul_ne_zero (one_add_exp_pos _).ne' (one_add_exp_pos _).ne')
            (auxM_pos _ _).ne').mul
        ((continuous_apply s).comp (continuous_fst.comp continuous_snd))).mul
        ((continuous_apply r).comp (continuous_snd.comp continuous_snd))
    · simp only [expectedFisherMatrix_apply_inr_inr, Fin.sum_univ_one, tupleToObs_def,
        expectedFisherD2_def]
      exact (((Real.continuous_exp.comp (hu.add (continuous_const.mul hv))).div
        (((continuous_const.add (Real.continuous_exp.comp hv)).pow 2).mul hM_cont) fun w ↦
          mul_ne_zero (pow_ne_zero 2 (one_add_exp_pos _).ne') (auxM_pos _ _).ne').mul
        ((continuous_apply s).comp (continuous_snd.comp continuous_snd))).mul
        ((continuous_apply r).comp (continuous_snd.comp continuous_snd))
  have hmeas_H : ∀ r s, Measurable fun w : ObsTuple p q ↦
      (-exactHessianMatrix (fun _ : Fin 1 ↦ tupleToObs w) (paramBeta θ₀) (paramGamma θ₀)) r s := by
    have hu : Measurable fun w : ObsTuple p q ↦ paramBeta θ₀ ⬝ᵥ w.2.1 :=
      measurable_dot_fst (paramBeta θ₀)
    have hv : Measurable fun w : ObsTuple p q ↦ paramGamma θ₀ ⬝ᵥ w.2.2 :=
      measurable_dot_snd (paramGamma θ₀)
    have hJ : Measurable fun w : ObsTuple p q ↦ zeroInd w.1 :=
      measurable_zeroInd.comp measurable_fst
    have hM : Measurable fun w : ObsTuple p q ↦ auxM (paramBeta θ₀ ⬝ᵥ w.2.1)
        (paramGamma θ₀ ⬝ᵥ w.2.2) := measurable_auxM_obs (paramBeta θ₀) (paramGamma θ₀)
    have hsig_u : Measurable fun w : ObsTuple p q ↦ Real.sigmoid (paramBeta θ₀ ⬝ᵥ w.2.1) :=
      continuous_sigmoid.measurable.comp hu
    have hsig_v : Measurable fun w : ObsTuple p q ↦ Real.sigmoid (paramGamma θ₀ ⬝ᵥ w.2.2) :=
      continuous_sigmoid.measurable.comp hv
    intro r s
    rcases r with r | r <;> rcases s with s | s
    · rw [show (fun w : ObsTuple p q ↦ (-exactHessianMatrix (fun _ : Fin 1 ↦ tupleToObs w)
          (paramBeta θ₀) (paramGamma θ₀)) (Sum.inl r) (Sum.inl s)) =
          fun w ↦ exactD1Scalar w.1 (paramBeta θ₀ ⬝ᵥ w.2.1) (paramGamma θ₀ ⬝ᵥ w.2.2) *
            w.2.1 s * w.2.1 r from funext fun w ↦ by
          rw [Matrix.neg_apply, exactHessianMatrix_apply_inl_inl, Fin.sum_univ_one]
          simp only [tupleToObs_def]; ring]
      simp only [exactD1Scalar_def]
      exact (((hsig_u.mul (measurable_const.sub hsig_u)).sub
        (hJ.mul (((hu.add hv).exp.mul (measurable_const.add hv.exp)).div (hM.pow_const 2)))).mul
        ((measurable_pi_apply s).comp (measurable_fst.comp measurable_snd))).mul
        ((measurable_pi_apply r).comp (measurable_fst.comp measurable_snd))
    · rw [show (fun w : ObsTuple p q ↦ (-exactHessianMatrix (fun _ : Fin 1 ↦ tupleToObs w)
          (paramBeta θ₀) (paramGamma θ₀)) (Sum.inl r) (Sum.inr s)) =
          fun w ↦ exactD0Scalar w.1 (paramBeta θ₀ ⬝ᵥ w.2.1) (paramGamma θ₀ ⬝ᵥ w.2.2) *
            w.2.2 s * w.2.1 r from funext fun w ↦ by
          rw [Matrix.neg_apply, exactHessianMatrix_apply_inl_inr, Fin.sum_univ_one]
          simp only [tupleToObs_def]; ring]
      simp only [exactD0Scalar_def]
      exact ((hJ.neg.mul ((hu.add hv).exp.div (hM.pow_const 2))).mul
        ((measurable_pi_apply s).comp (measurable_snd.comp measurable_snd))).mul
        ((measurable_pi_apply r).comp (measurable_fst.comp measurable_snd))
    · rw [show (fun w : ObsTuple p q ↦ (-exactHessianMatrix (fun _ : Fin 1 ↦ tupleToObs w)
          (paramBeta θ₀) (paramGamma θ₀)) (Sum.inr r) (Sum.inl s)) =
          fun w ↦ exactD0Scalar w.1 (paramBeta θ₀ ⬝ᵥ w.2.1) (paramGamma θ₀ ⬝ᵥ w.2.2) *
            w.2.1 s * w.2.2 r from funext fun w ↦ by
          rw [Matrix.neg_apply, exactHessianMatrix_apply_inr_inl, Fin.sum_univ_one]
          simp only [tupleToObs_def]; ring]
      simp only [exactD0Scalar_def]
      exact ((hJ.neg.mul ((hu.add hv).exp.div (hM.pow_const 2))).mul
        ((measurable_pi_apply s).comp (measurable_fst.comp measurable_snd))).mul
        ((measurable_pi_apply r).comp (measurable_snd.comp measurable_snd))
    · rw [show (fun w : ObsTuple p q ↦ (-exactHessianMatrix (fun _ : Fin 1 ↦ tupleToObs w)
          (paramBeta θ₀) (paramGamma θ₀)) (Sum.inr r) (Sum.inr s)) =
          fun w ↦ exactD2Scalar w.1 (paramBeta θ₀ ⬝ᵥ w.2.1) (paramGamma θ₀ ⬝ᵥ w.2.2) *
            w.2.2 s * w.2.2 r from funext fun w ↦ by
          rw [Matrix.neg_apply, exactHessianMatrix_apply_inr_inr, Fin.sum_univ_one]
          simp only [tupleToObs_def]; ring]
      simp only [exactD2Scalar_def]
      exact (((hsig_v.mul (measurable_const.sub hsig_v)).sub
        (hJ.mul ((hv.exp.mul (measurable_const.add hu.exp)).div (hM.pow_const 2)))).mul
        ((measurable_pi_apply s).comp (measurable_snd.comp measurable_snd))).mul
        ((measurable_pi_apply r).comp (measurable_snd.comp measurable_snd))
  have hint_F : ∀ r s, Integrable (fun ω ↦
      expectedFisherMatrix (fun _ : Fin 1 ↦ tupleToObs (W 0 ω))
        (paramBeta θ₀) (paramGamma θ₀) r s) μ := fun r s ↦ by
    let M0 : ℝ := (max B 0) ^ 2
    refine Integrable.of_bound ((hcont_F r s).measurable.comp hW0_meas).aestronglyMeasurable M0 ?_
    filter_upwards [hbdd] with ω ⟨hx, hz⟩
    rw [Real.norm_eq_abs]
    have hmul_b : ∀ a b : ℝ, |a| ≤ max B 0 → |b| ≤ max B 0 → |a * b| ≤ M0 := fun a b ha hb ↦ by
      dsimp [M0]; rw [abs_mul, sq]; exact mul_le_mul ha hb (abs_nonneg _) (le_max_right B 0)
    rcases r with r | r <;> rcases s with s | s
    · rw [expectedFisherMatrix_apply_inl_inl, Fin.sum_univ_one]
      simp only [tupleToObs_def, abs_mul]
      calc |expectedFisherD1 _ _| * |(W 0 ω).2.1 s| * |(W 0 ω).2.1 r|
          ≤ 1 * |(W 0 ω).2.1 s| * |(W 0 ω).2.1 r| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (abs_expectedFisherD_le_one _ _).1 (abs_nonneg _))
              (abs_nonneg _)
        _ = |(W 0 ω).2.1 s * (W 0 ω).2.1 r| := by rw [one_mul, abs_mul]
        _ ≤ M0 := hmul_b _ _ ((hx s).trans (le_max_left B 0)) ((hx r).trans (le_max_left B 0))
    · rw [expectedFisherMatrix_apply_inl_inr, Fin.sum_univ_one]
      simp only [tupleToObs_def, abs_mul]
      calc |expectedFisherD0 _ _| * |(W 0 ω).2.2 s| * |(W 0 ω).2.1 r|
          ≤ 1 * |(W 0 ω).2.2 s| * |(W 0 ω).2.1 r| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (abs_expectedFisherD_le_one _ _).2.2 (abs_nonneg _))
              (abs_nonneg _)
        _ = |(W 0 ω).2.2 s * (W 0 ω).2.1 r| := by rw [one_mul, abs_mul]
        _ ≤ M0 := hmul_b _ _ ((hz s).trans (le_max_left B 0)) ((hx r).trans (le_max_left B 0))
    · rw [expectedFisherMatrix_apply_inr_inl, Fin.sum_univ_one]
      simp only [tupleToObs_def, abs_mul]
      calc |expectedFisherD0 _ _| * |(W 0 ω).2.1 s| * |(W 0 ω).2.2 r|
          ≤ 1 * |(W 0 ω).2.1 s| * |(W 0 ω).2.2 r| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (abs_expectedFisherD_le_one _ _).2.2 (abs_nonneg _))
              (abs_nonneg _)
        _ = |(W 0 ω).2.1 s * (W 0 ω).2.2 r| := by rw [one_mul, abs_mul]
        _ ≤ M0 := hmul_b _ _ ((hx s).trans (le_max_left B 0)) ((hz r).trans (le_max_left B 0))
    · rw [expectedFisherMatrix_apply_inr_inr, Fin.sum_univ_one]
      simp only [tupleToObs_def, abs_mul]
      calc |expectedFisherD2 _ _| * |(W 0 ω).2.2 s| * |(W 0 ω).2.2 r|
          ≤ 1 * |(W 0 ω).2.2 s| * |(W 0 ω).2.2 r| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (abs_expectedFisherD_le_one _ _).2.1 (abs_nonneg _))
              (abs_nonneg _)
        _ = |(W 0 ω).2.2 s * (W 0 ω).2.2 r| := by rw [one_mul, abs_mul]
        _ ≤ M0 := hmul_b _ _ ((hz s).trans (le_max_left B 0)) ((hz r).trans (le_max_left B 0))
  have hint_H : ∀ r s, Integrable (fun ω ↦
      (-exactHessianMatrix (fun _ : Fin 1 ↦ tupleToObs (W 0 ω))
        (paramBeta θ₀) (paramGamma θ₀)) r s) μ := fun r s ↦ by
    let M0 : ℝ := 2 * (max B 0) ^ 2
    refine Integrable.of_bound ((hmeas_H r s).comp hW0_meas).aestronglyMeasurable M0 ?_
    filter_upwards [hbin] with ω ⟨hy, hx, hz⟩
    rw [Real.norm_eq_abs]
    have hmul_b : ∀ d a b : ℝ, |d| ≤ 2 → |a| ≤ max B 0 → |b| ≤ max B 0 → |d * a * b| ≤ M0 :=
      fun d a b hd ha hb ↦ by
        rw [abs_mul, abs_mul]
        calc |d| * |a| * |b| ≤ 2 * max B 0 * max B 0 :=
              mul_le_mul (mul_le_mul hd ha (abs_nonneg _) zero_le_two) hb (abs_nonneg _)
                (by positivity)
          _ = M0 := by dsimp [M0]; ring
    rcases r with r | r <;> rcases s with s | s
    · rw [Matrix.neg_apply, exactHessianMatrix_apply_inl_inl, Fin.sum_univ_one]
      simpa [tupleToObs_def] using hmul_b _ _ _ (abs_exactD1Scalar_le_two hy)
        ((hx s).trans (le_max_left B 0)) ((hx r).trans (le_max_left B 0))
    · rw [Matrix.neg_apply, exactHessianMatrix_apply_inl_inr, Fin.sum_univ_one]
      simpa [tupleToObs_def] using hmul_b _ _ _ (abs_exactD0Scalar_le_two hy)
        ((hz s).trans (le_max_left B 0)) ((hx r).trans (le_max_left B 0))
    · rw [Matrix.neg_apply, exactHessianMatrix_apply_inr_inl, Fin.sum_univ_one]
      simpa [tupleToObs_def] using hmul_b _ _ _ (abs_exactD0Scalar_le_two hy)
        ((hx s).trans (le_max_left B 0)) ((hz r).trans (le_max_left B 0))
    · rw [Matrix.neg_apply, exactHessianMatrix_apply_inr_inr, Fin.sum_univ_one]
      simpa [tupleToObs_def] using hmul_b _ _ _ (abs_exactD2Scalar_le_two hy)
        ((hz s).trans (le_max_left B 0)) ((hz r).trans (le_max_left B 0))
  have hslln_F : ∀ᵐ ω ∂μ, ∀ r s : Fin p ⊕ Fin q,
      Tendsto (fun n : ℕ ↦
        (expectedFisherMatrix (fun k : Fin n ↦ tupleToObs (W k ω))
          (paramBeta θ₀) (paramGamma θ₀) r s) / (n : ℝ)) atTop (𝓝 (popFisher r s)) := by
    rw [ae_all_iff]; intro r; rw [ae_all_iff]; intro s
    have hcomp_indep : Pairwise fun i j ↦
        IndepFun (fun ω ↦ expectedFisherMatrix (fun _ : Fin 1 ↦ tupleToObs (W i ω))
          (paramBeta θ₀) (paramGamma θ₀) r s)
          (fun ω ↦ expectedFisherMatrix (fun _ : Fin 1 ↦ tupleToObs (W j ω))
          (paramBeta θ₀) (paramGamma θ₀) r s) μ :=
      fun i j hij ↦ (hindep hij).comp (hcont_F r s).measurable (hcont_F r s).measurable
    have hcomp_ident : ∀ k, IdentDistrib
        (fun ω ↦ expectedFisherMatrix (fun _ : Fin 1 ↦ tupleToObs (W k ω))
          (paramBeta θ₀) (paramGamma θ₀) r s)
        (fun ω ↦ expectedFisherMatrix (fun _ : Fin 1 ↦ tupleToObs (W 0 ω))
          (paramBeta θ₀) (paramGamma θ₀) r s) μ μ :=
      fun k ↦ (hident k).comp (hcont_F r s).measurable
    have hlaw := strong_law_ae_real
      (fun k ω ↦ expectedFisherMatrix (fun _ : Fin 1 ↦ tupleToObs (W k ω))
        (paramBeta θ₀) (paramGamma θ₀) r s)
      (hint_F r s) hcomp_indep hcomp_ident
    filter_upwards [hlaw] with ω hω
    rw [← hpop_entry r s] at hω
    refine hω.congr fun n ↦ ?_
    congr 1
    rcases r with r | r <;> rcases s with s | s
    · simp only [expectedFisherMatrix_apply_inl_inl, Fin.sum_univ_one]
      rw [← Fin.sum_univ_eq_sum_range]
    · simp only [expectedFisherMatrix_apply_inl_inr, Fin.sum_univ_one]
      rw [← Fin.sum_univ_eq_sum_range]
    · simp only [expectedFisherMatrix_apply_inr_inl, Fin.sum_univ_one]
      rw [← Fin.sum_univ_eq_sum_range]
    · simp only [expectedFisherMatrix_apply_inr_inr, Fin.sum_univ_one]
      rw [← Fin.sum_univ_eq_sum_range]
  have hslln_H : ∀ᵐ ω ∂μ, ∀ r s : Fin p ⊕ Fin q,
      Tendsto (fun n : ℕ ↦
        ((-exactHessianMatrix (fun k : Fin n ↦ tupleToObs (W k ω))
          (paramBeta θ₀) (paramGamma θ₀)) r s) / (n : ℝ)) atTop (𝓝 (popFisher r s)) := by
    rw [ae_all_iff]; intro r; rw [ae_all_iff]; intro s
    have hcomp_indep : Pairwise fun i j ↦
        IndepFun (fun ω ↦ (-exactHessianMatrix (fun _ : Fin 1 ↦ tupleToObs (W i ω))
          (paramBeta θ₀) (paramGamma θ₀)) r s)
          (fun ω ↦ (-exactHessianMatrix (fun _ : Fin 1 ↦ tupleToObs (W j ω))
          (paramBeta θ₀) (paramGamma θ₀)) r s) μ :=
      fun i j hij ↦ (hindep hij).comp (hmeas_H r s) (hmeas_H r s)
    have hcomp_ident : ∀ k, IdentDistrib
        (fun ω ↦ (-exactHessianMatrix (fun _ : Fin 1 ↦ tupleToObs (W k ω))
          (paramBeta θ₀) (paramGamma θ₀)) r s)
        (fun ω ↦ (-exactHessianMatrix (fun _ : Fin 1 ↦ tupleToObs (W 0 ω))
          (paramBeta θ₀) (paramGamma θ₀)) r s) μ μ :=
      fun k ↦ (hident k).comp (hmeas_H r s)
    have hlaw := strong_law_ae_real
      (fun k ω ↦ (-exactHessianMatrix (fun _ : Fin 1 ↦ tupleToObs (W k ω))
        (paramBeta θ₀) (paramGamma θ₀)) r s)
      (hint_H r s) hcomp_indep hcomp_ident
    have hbart := integral_neg_exactHessianMatrix_eq_expectedFisherMatrix B hW0 hbdd r s
    filter_upwards [hlaw] with ω hω
    rw [hbart, ← hpop_entry r s] at hω
    refine hω.congr fun n ↦ ?_
    congr 1
    rcases r with r | r <;> rcases s with s | s
    · simp only [Matrix.neg_apply, exactHessianMatrix_apply_inl_inl, Fin.sum_univ_one]
      rw [← Finset.sum_neg_distrib, ← Fin.sum_univ_eq_sum_range]
    · simp only [Matrix.neg_apply, exactHessianMatrix_apply_inl_inr, Fin.sum_univ_one]
      rw [← Finset.sum_neg_distrib, ← Fin.sum_univ_eq_sum_range]
    · simp only [Matrix.neg_apply, exactHessianMatrix_apply_inr_inl, Fin.sum_univ_one]
      rw [← Finset.sum_neg_distrib, ← Fin.sum_univ_eq_sum_range]
    · simp only [Matrix.neg_apply, exactHessianMatrix_apply_inr_inr, Fin.sum_univ_one]
      rw [← Finset.sum_neg_distrib, ← Fin.sum_univ_eq_sum_range]
  let c₂ : ℝ := (hpop_herm.maxEigenvalue + hpop_herm.minEigenvalue) /
    (hpop_herm.minEigenvalue / 2) + 1
  have hc₂_pos : 0 < c₂ := by
    have : 0 ≤ hpop_herm.maxEigenvalue := hpop_pos.le.trans hpop_herm.minEigenvalue_le_maxEigenvalue
    positivity
  refine ⟨c₂, hc₂_pos, ?_, ?_, ?_⟩
  · filter_upwards [hslln_F] with ω hω
    exact (tendsto_minEigenvalue_and_cond_of_entry_tendsto
      (fun n ↦ expectedFisherMatrix_isHermitian _ (paramBeta θ₀) (paramGamma θ₀))
      hpop_herm hpop_pos hω).1
  · filter_upwards [hslln_H] with ω hω
    exact (tendsto_minEigenvalue_and_cond_of_entry_tendsto
      (fun n ↦ neg_exactHessianMatrix_isHermitian _ (paramBeta θ₀) (paramGamma θ₀))
      hpop_herm hpop_pos hω).1
  · filter_upwards [hslln_F, hslln_H] with ω hωF hωH
    have hF := (tendsto_minEigenvalue_and_cond_of_entry_tendsto
      (fun n ↦ expectedFisherMatrix_isHermitian _ (paramBeta θ₀) (paramGamma θ₀))
      hpop_herm hpop_pos hωF).2
    have hH := (tendsto_minEigenvalue_and_cond_of_entry_tendsto
      (fun n ↦ neg_exactHessianMatrix_isHermitian _ (paramBeta θ₀) (paramGamma θ₀))
      hpop_herm hpop_pos hωH).2
    filter_upwards [hF, hH] with n ⟨hFpd, hFcond⟩ ⟨hHpd, hHcond⟩
    exact ⟨hFpd, hHpd, hFcond, hHcond⟩

end Papers.arxiv_2502_16574
