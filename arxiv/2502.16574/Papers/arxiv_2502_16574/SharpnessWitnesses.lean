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

public import Papers.arxiv_2502_16574.FisherAsymptotics

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw

/-!
# Expected Fisher Growth, Sharpness Witnesses, and Joint Standing-Hypotheses Witness

Establishes asymptotic divergence of the smallest expected Fisher eigenvalue
$\lambda_{\min}(I_n(\theta_0)) \to +\infty$, formalizes penalty sharpness results (unnormalized
$n$-scaled penalty inconsistency), constructs a non-degenerate infinite-product witness
(`Measure.infinitePi`) on which all standing regularity hypotheses (`ConditionC1`, `ConditionC2`,
`AsymptoticConditionC3`, `IsKLIdentifiableOn`, `VanishingNormalizedPenalty`, and intercept `1`)
hold jointly and LASSO penalized MLE consistency holds, and proves sharpness witnesses showing that
`ConditionC1` and `ConditionC2` together do not imply KL identifiability, under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2502_16574.minEigenvalue_expectedFisherMatrix_tendsto_atTop`
* `Papers.arxiv_2502_16574.unnormalizedPenalty_inconsistent_counterexample`
* `Papers.arxiv_2502_16574.exists_ziber_standing_hypotheses_witness`
* `Papers.arxiv_2502_16574.exists_c1_c2_unidentifiable_shared_covariates`
* `Papers.arxiv_2502_16574.exists_c1_c2_unidentifiable_zero_slopes`

## Source correspondence

* Regularity conditions **C1**–**C3** (`main.tex:275-285`), unnormalized penalty
  (`main.tex:130`), and Theorem 1 (`\label{th1}`, `main.tex:290-292`) scope analysis:
  `minEigenvalue_expectedFisherMatrix_tendsto_atTop`,
  `unnormalizedPenalty_inconsistent_counterexample`, `exists_ziber_standing_hypotheses_witness`,
  `exists_c1_c2_unidentifiable_shared_covariates`, `exists_c1_c2_unidentifiable_zero_slopes`.

See `Papers/arxiv_2502_16574/README.md` (`## Refuted Key Results` and `## Formalization Notes`)
for full discussion of the refutations and sharpness witnesses proved here.
-/

public section

namespace Papers.arxiv_2502_16574

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix Topology InnerProductSpace

private lemma one_add_exp_pos (u : ℝ) : 0 < 1 + Real.exp u := by linarith [Real.exp_pos u]
private lemma one_add_exp_ne_zero (u : ℝ) : 1 + Real.exp u ≠ 0 := (one_add_exp_pos u).ne'
private lemma auxM_ne_zero (u v : ℝ) : auxM u v ≠ 0 := (auxM_pos u v).ne'

private lemma mul_diag_mulT {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (d : Fin n → ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (r : Fin m) (s : Fin k) :
    (A * Matrix.diagonal d * Bᵀ) r s = ∑ i : Fin n, d i * B s i * A r i := by
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma W_weightBlock_WT_eq {p q n : ℕ} (s : Fin n → Observation p q)
    (d1 d0 d2 : Fin n → ℝ) : designMatrixW s * Matrix.fromBlocks (Matrix.diagonal d1)
      (Matrix.diagonal d0) (Matrix.diagonal d0) (Matrix.diagonal d2) * (designMatrixW s)ᵀ =
      Matrix.fromBlocks (designMatrixX s * Matrix.diagonal d1 * (designMatrixX s)ᵀ)
        (designMatrixX s * Matrix.diagonal d0 * (designMatrixZ s)ᵀ)
        (designMatrixZ s * Matrix.diagonal d0 * (designMatrixX s)ᵀ)
        (designMatrixZ s * Matrix.diagonal d2 * (designMatrixZ s)ᵀ) := by
  rw [designMatrixW_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

private lemma integral_ziberFiniteJointPMF {Cov : Type*} [Fintype Cov] [MeasurableSpace Cov]
    [DiscreteMeasurableSpace Cov] [Nonempty Cov] {p q : ℕ} (θ₀ : ParamSpace p q)
    (xMap : Cov → Fin p → ℝ) (zMap : Cov → Fin q → ℝ) (g : Cov × Bool → ℝ) :
    ∫ u, g u ∂(ziberFiniteJointPMF θ₀ xMap zMap).toMeasure =
      ∑ c : Cov, ((Fintype.card Cov : ℝ))⁻¹ *
        (ziberEventProb θ₀ (xMap c) (zMap c) * g (c, true) +
         (1 - ziberEventProb θ₀ (xMap c) (zMap c)) * g (c, false)) := by
  rw [integral_fintype Integrable.of_finite]
  simp only [Measure.real,
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
    ziberFiniteJointPMF_apply, Fintype.sum_prod_type, Fintype.sum_bool,
    smul_eq_mul, ↓reduceIte, Bool.false_eq_true, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [ENNReal.toReal_ofReal (ziberEventProb_pos θ₀ _ _).le,
    ENNReal.toReal_ofReal (sub_pos.mpr (ziberEventProb_lt_one θ₀ _ _)).le]
  ring

private lemma integral_ziberFiniteJointPMF_fst {Cov : Type*} [Fintype Cov] [MeasurableSpace Cov]
    [DiscreteMeasurableSpace Cov] [Nonempty Cov] {p q : ℕ} (θ₀ : ParamSpace p q)
    (xMap : Cov → Fin p → ℝ) (zMap : Cov → Fin q → ℝ) (g : Cov → ℝ) :
    ∫ u : Cov × Bool, g u.1 ∂(ziberFiniteJointPMF θ₀ xMap zMap).toMeasure =
      ∑ c : Cov, ((Fintype.card Cov : ℝ))⁻¹ * g c := by
  rw [integral_ziberFiniteJointPMF]
  refine Finset.sum_congr rfl fun c _ ↦ by ring

/-! ## Expected Fisher Eigenvalue Growth -/

/-- When the population single-observation expected Fisher information matrix $I_1(\theta_0)$ has
strictly positive minimum eigenvalue $c > 0$, the empirical expected Fisher matrix
$I_n(\theta_0) = \mathbb{W}_n \mathbb{E}[\mathbf{D}(\theta_0)] \mathbb{W}_n'$ satisfies
$\lambda_{\min}(I_n(\theta_0)) \to +\infty$ almost surely as $n \to \infty$. -/
theorem minEigenvalue_expectedFisherMatrix_tendsto_atTop {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p q : ℕ} [Nonempty (Fin p ⊕ Fin q)]
    {W : ℕ → Ω → ObsTuple p q} (B : ℝ) (θ₀ : ParamSpace p q)
    (hindep : Pairwise fun i j ↦ IndepFun (W i) (W j) μ)
    (hident : ∀ k, IdentDistrib (W k) (W 0) μ μ)
    (hW0 : Measurable (W 0))
    (hbdd : ∀ᵐ ω ∂μ, (∀ i, |(W 0 ω).2.1 i| ≤ B) ∧ (∀ j, |(W 0 ω).2.2 j| ≤ B))
    (popFisher : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ)
    (hpop_herm : popFisher.IsHermitian)
    (hpop_entry : ∀ r s : Fin p ⊕ Fin q,
      popFisher r s = ∫ ω, expectedFisherMatrix (fun _ : Fin 1 ↦ tupleToObs (W 0 ω))
        (paramBeta θ₀) (paramGamma θ₀) r s ∂μ)
    (hpop_pos : 0 < hpop_herm.minEigenvalue) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      (expectedFisherMatrix_isHermitian
        (fun k : Fin n ↦ tupleToObs (W k ω)) (paramBeta θ₀) (paramGamma θ₀)).minEigenvalue)
      atTop atTop := by
  let f1 : (Fin p ⊕ Fin q) → (Fin p ⊕ Fin q) → Ω → ℝ := fun r s ω ↦
    expectedFisherMatrix (fun _ : Fin 1 ↦ tupleToObs (W 0 ω)) (paramBeta θ₀) (paramGamma θ₀) r s
  have hcont : ∀ r s, Continuous (fun w : ObsTuple p q ↦
      expectedFisherMatrix (fun _ : Fin 1 ↦ tupleToObs w) (paramBeta θ₀) (paramGamma θ₀) r s) := by
    intro r s
    rcases r with r | r <;> rcases s with s | s
    · simp only [expectedFisherMatrix_def, expectedFisherWeightMatrix_def, W_weightBlock_WT_eq,
        Matrix.fromBlocks_apply₁₁, mul_diag_mulT, designMatrixX_apply, Fin.sum_univ_one,
        tupleToObs_def, expectedFisherD1_def, auxM_def]
      have hu : Continuous (fun w : ObsTuple p q ↦ paramBeta θ₀ ⬝ᵥ w.2.1) :=
        continuous_finsetSum Finset.univ fun i _ ↦
          continuous_const.mul ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
      have hv : Continuous (fun w : ObsTuple p q ↦ paramGamma θ₀ ⬝ᵥ w.2.2) :=
        continuous_finsetSum Finset.univ fun j _ ↦
          continuous_const.mul ((continuous_apply j).comp (continuous_snd.comp continuous_snd))
      have hxr : Continuous (fun w : ObsTuple p q ↦ w.2.1 r) :=
        (continuous_apply r).comp (continuous_fst.comp continuous_snd)
      have hxs : Continuous (fun w : ObsTuple p q ↦ w.2.1 s) :=
        (continuous_apply s).comp (continuous_fst.comp continuous_snd)
      refine (((Real.continuous_exp.comp hu).div (((continuous_const.add
        (Real.continuous_exp.comp hu)).pow 2).mul
        (continuous_const.add ((Real.continuous_exp.comp hv).mul
          (continuous_const.add (Real.continuous_exp.comp hu))))) fun w ↦ by
          dsimp; rw [← auxM_def]
          exact mul_ne_zero (pow_ne_zero 2 (one_add_exp_ne_zero _))
            (auxM_ne_zero _ _)).mul hxs).mul hxr
    · simp only [expectedFisherMatrix_def, expectedFisherWeightMatrix_def, W_weightBlock_WT_eq,
        Matrix.fromBlocks_apply₁₂, mul_diag_mulT, designMatrixX_apply, designMatrixZ_apply,
        Fin.sum_univ_one, tupleToObs_def, expectedFisherD0_def, auxM_def]
      have hu : Continuous (fun w : ObsTuple p q ↦ paramBeta θ₀ ⬝ᵥ w.2.1) :=
        continuous_finsetSum Finset.univ fun i _ ↦
          continuous_const.mul ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
      have hv : Continuous (fun w : ObsTuple p q ↦ paramGamma θ₀ ⬝ᵥ w.2.2) :=
        continuous_finsetSum Finset.univ fun j _ ↦
          continuous_const.mul ((continuous_apply j).comp (continuous_snd.comp continuous_snd))
      have hxr : Continuous (fun w : ObsTuple p q ↦ w.2.1 r) :=
        (continuous_apply r).comp (continuous_fst.comp continuous_snd)
      have hzs : Continuous (fun w : ObsTuple p q ↦ w.2.2 s) :=
        (continuous_apply s).comp (continuous_snd.comp continuous_snd)
      refine ((((Real.continuous_exp.comp (hu.add hv)).neg).div
        (((continuous_const.add (Real.continuous_exp.comp hu)).mul
          (continuous_const.add (Real.continuous_exp.comp hv))).mul
        (continuous_const.add ((Real.continuous_exp.comp hv).mul
          (continuous_const.add (Real.continuous_exp.comp hu))))) fun w ↦ by
          dsimp; rw [← auxM_def]
          exact mul_ne_zero (mul_ne_zero (one_add_exp_ne_zero _) (one_add_exp_ne_zero _))
            (auxM_ne_zero _ _)).mul hzs).mul hxr
    · simp only [expectedFisherMatrix_def, expectedFisherWeightMatrix_def, W_weightBlock_WT_eq,
        Matrix.fromBlocks_apply₂₁, mul_diag_mulT, designMatrixX_apply, designMatrixZ_apply,
        Fin.sum_univ_one, tupleToObs_def, expectedFisherD0_def, auxM_def]
      have hu : Continuous (fun w : ObsTuple p q ↦ paramBeta θ₀ ⬝ᵥ w.2.1) :=
        continuous_finsetSum Finset.univ fun i _ ↦
          continuous_const.mul ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
      have hv : Continuous (fun w : ObsTuple p q ↦ paramGamma θ₀ ⬝ᵥ w.2.2) :=
        continuous_finsetSum Finset.univ fun j _ ↦
          continuous_const.mul ((continuous_apply j).comp (continuous_snd.comp continuous_snd))
      have hzr : Continuous (fun w : ObsTuple p q ↦ w.2.2 r) :=
        (continuous_apply r).comp (continuous_snd.comp continuous_snd)
      have hxs : Continuous (fun w : ObsTuple p q ↦ w.2.1 s) :=
        (continuous_apply s).comp (continuous_fst.comp continuous_snd)
      refine ((((Real.continuous_exp.comp (hu.add hv)).neg).div
        (((continuous_const.add (Real.continuous_exp.comp hu)).mul
          (continuous_const.add (Real.continuous_exp.comp hv))).mul
        (continuous_const.add ((Real.continuous_exp.comp hv).mul
          (continuous_const.add (Real.continuous_exp.comp hu))))) fun w ↦ by
          dsimp; rw [← auxM_def]
          exact mul_ne_zero (mul_ne_zero (one_add_exp_ne_zero _) (one_add_exp_ne_zero _))
            (auxM_ne_zero _ _)).mul hxs).mul hzr
    · simp only [expectedFisherMatrix_def, expectedFisherWeightMatrix_def, W_weightBlock_WT_eq,
        Matrix.fromBlocks_apply₂₂, mul_diag_mulT, designMatrixZ_apply, Fin.sum_univ_one,
        tupleToObs_def, expectedFisherD2_def, auxM_def]
      have hu : Continuous (fun w : ObsTuple p q ↦ paramBeta θ₀ ⬝ᵥ w.2.1) :=
        continuous_finsetSum Finset.univ fun i _ ↦
          continuous_const.mul ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
      have hv : Continuous (fun w : ObsTuple p q ↦ paramGamma θ₀ ⬝ᵥ w.2.2) :=
        continuous_finsetSum Finset.univ fun j _ ↦
          continuous_const.mul ((continuous_apply j).comp (continuous_snd.comp continuous_snd))
      have hzr : Continuous (fun w : ObsTuple p q ↦ w.2.2 r) :=
        (continuous_apply r).comp (continuous_snd.comp continuous_snd)
      have hzs : Continuous (fun w : ObsTuple p q ↦ w.2.2 s) :=
        (continuous_apply s).comp (continuous_snd.comp continuous_snd)
      refine (((Real.continuous_exp.comp (hu.add (continuous_const.mul hv))).div
        (((continuous_const.add (Real.continuous_exp.comp hv)).pow 2).mul
          (continuous_const.add ((Real.continuous_exp.comp hv).mul
            (continuous_const.add (Real.continuous_exp.comp hu))))) fun w ↦ by
            dsimp; rw [← auxM_def]
            exact mul_ne_zero (pow_ne_zero 2 (one_add_exp_ne_zero _))
              (auxM_ne_zero _ _)).mul hzs).mul hzr
  have hf_meas : ∀ r s, Measurable (f1 r s) := fun r s ↦ (hcont r s).measurable.comp hW0
  have hf_int : ∀ r s, Integrable (f1 r s) μ := by
    intro r s
    let M0 : ℝ := (max B 0) ^ 2
    refine Integrable.of_bound (hf_meas r s).aestronglyMeasurable M0 ?_
    filter_upwards [hbdd] with ω ⟨hx, hz⟩
    rw [Real.norm_eq_abs]
    have hentry : ∀ u v : ℝ, |expectedFisherD1 u v| ≤ 1 ∧ |expectedFisherD2 u v| ≤ 1 ∧
        |expectedFisherD0 u v| ≤ 1 := by
      intro u v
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
    have hmul_b : ∀ a b : ℝ, |a| ≤ max B 0 → |b| ≤ max B 0 → |a * b| ≤ M0 := fun a b ha hb ↦ by
      dsimp [M0]; rw [abs_mul, sq]; exact mul_le_mul ha hb (abs_nonneg _) (le_max_right B 0)
    rcases r with r | r <;> rcases s with s | s
    · simp only [f1, expectedFisherMatrix_def, expectedFisherWeightMatrix_def, W_weightBlock_WT_eq,
        Matrix.fromBlocks_apply₁₁, mul_diag_mulT, designMatrixX_apply, Fin.sum_univ_one,
        tupleToObs_def]
      rw [abs_mul, abs_mul]
      calc |expectedFisherD1 _ _| * |(W 0 ω).2.1 s| * |(W 0 ω).2.1 r|
          ≤ 1 * |(W 0 ω).2.1 s| * |(W 0 ω).2.1 r| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hentry _ _).1 (abs_nonneg _)) (abs_nonneg _)
        _ = |(W 0 ω).2.1 s * (W 0 ω).2.1 r| := by rw [one_mul, abs_mul]
        _ ≤ M0 := hmul_b _ _ ((hx s).trans (le_max_left B 0)) ((hx r).trans (le_max_left B 0))
    · simp only [f1, expectedFisherMatrix_def, expectedFisherWeightMatrix_def, W_weightBlock_WT_eq,
        Matrix.fromBlocks_apply₁₂, mul_diag_mulT, designMatrixX_apply, designMatrixZ_apply,
        Fin.sum_univ_one, tupleToObs_def]
      rw [abs_mul, abs_mul]
      calc |expectedFisherD0 _ _| * |(W 0 ω).2.2 s| * |(W 0 ω).2.1 r|
          ≤ 1 * |(W 0 ω).2.2 s| * |(W 0 ω).2.1 r| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hentry _ _).2.2 (abs_nonneg _)) (abs_nonneg _)
        _ = |(W 0 ω).2.2 s * (W 0 ω).2.1 r| := by rw [one_mul, abs_mul]
        _ ≤ M0 := hmul_b _ _ ((hz s).trans (le_max_left B 0)) ((hx r).trans (le_max_left B 0))
    · simp only [f1, expectedFisherMatrix_def, expectedFisherWeightMatrix_def, W_weightBlock_WT_eq,
        Matrix.fromBlocks_apply₂₁, mul_diag_mulT, designMatrixX_apply, designMatrixZ_apply,
        Fin.sum_univ_one, tupleToObs_def]
      rw [abs_mul, abs_mul]
      calc |expectedFisherD0 _ _| * |(W 0 ω).2.1 s| * |(W 0 ω).2.2 r|
          ≤ 1 * |(W 0 ω).2.1 s| * |(W 0 ω).2.2 r| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hentry _ _).2.2 (abs_nonneg _)) (abs_nonneg _)
        _ = |(W 0 ω).2.1 s * (W 0 ω).2.2 r| := by rw [one_mul, abs_mul]
        _ ≤ M0 := hmul_b _ _ ((hx s).trans (le_max_left B 0)) ((hz r).trans (le_max_left B 0))
    · simp only [f1, expectedFisherMatrix_def, expectedFisherWeightMatrix_def, W_weightBlock_WT_eq,
        Matrix.fromBlocks_apply₂₂, mul_diag_mulT, designMatrixZ_apply, Fin.sum_univ_one,
        tupleToObs_def]
      rw [abs_mul, abs_mul]
      calc |expectedFisherD2 _ _| * |(W 0 ω).2.2 s| * |(W 0 ω).2.2 r|
          ≤ 1 * |(W 0 ω).2.2 s| * |(W 0 ω).2.2 r| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hentry _ _).2.1 (abs_nonneg _)) (abs_nonneg _)
        _ = |(W 0 ω).2.2 s * (W 0 ω).2.2 r| := by rw [one_mul, abs_mul]
        _ ≤ M0 := hmul_b _ _ ((hz s).trans (le_max_left B 0)) ((hz r).trans (le_max_left B 0))
  have hslln_entry : ∀ r s, ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦
        (∑ k ∈ Finset.range n, expectedFisherMatrix (fun _ : Fin 1 ↦ tupleToObs (W k ω))
          (paramBeta θ₀) (paramGamma θ₀) r s) / (n : ℝ)) atTop
        (𝓝 (popFisher r s)) := by
    intro r s
    have hcomp_indep : Pairwise fun i j ↦
        IndepFun (fun ω ↦ expectedFisherMatrix (fun _ : Fin 1 ↦ tupleToObs (W i ω))
          (paramBeta θ₀) (paramGamma θ₀) r s)
          (fun ω ↦ expectedFisherMatrix (fun _ : Fin 1 ↦ tupleToObs (W j ω))
          (paramBeta θ₀) (paramGamma θ₀) r s) μ :=
      fun i j hij ↦ (hindep hij).comp (hcont r s).measurable (hcont r s).measurable
    have hcomp_ident : ∀ k, IdentDistrib
        (fun ω ↦ expectedFisherMatrix (fun _ : Fin 1 ↦ tupleToObs (W k ω))
          (paramBeta θ₀) (paramGamma θ₀) r s) (f1 r s) μ μ :=
      fun k ↦ (hident k).comp (hcont r s).measurable
    have hlaw := strong_law_ae_real
      (fun k ω ↦ expectedFisherMatrix (fun _ : Fin 1 ↦ tupleToObs (W k ω))
        (paramBeta θ₀) (paramGamma θ₀) r s)
      (hf_int r s) hcomp_indep hcomp_ident
    filter_upwards [hlaw] with ω hω
    simpa only [f1, ← hpop_entry r s] using hω
  have hslln_all : ∀ᵐ ω ∂μ, ∀ r s : Fin p ⊕ Fin q,
      Tendsto (fun n : ℕ ↦
        (expectedFisherMatrix (fun k : Fin n ↦ tupleToObs (W k ω))
          (paramBeta θ₀) (paramGamma θ₀) r s) / (n : ℝ)) atTop (𝓝 (popFisher r s)) := by
    rw [ae_all_iff]
    intro r
    rw [ae_all_iff]
    intro s
    filter_upwards [hslln_entry r s] with ω hω
    refine hω.congr fun n ↦ ?_
    congr 1
    rcases r with r | r <;> rcases s with s | s
    · simp only [expectedFisherMatrix_def, expectedFisherWeightMatrix_def, W_weightBlock_WT_eq,
        Matrix.fromBlocks_apply₁₁, mul_diag_mulT, designMatrixX_apply, Fin.sum_univ_one]
      rw [← Fin.sum_univ_eq_sum_range]
    · simp only [expectedFisherMatrix_def, expectedFisherWeightMatrix_def, W_weightBlock_WT_eq,
        Matrix.fromBlocks_apply₁₂, mul_diag_mulT, designMatrixX_apply, designMatrixZ_apply,
        Fin.sum_univ_one]
      rw [← Fin.sum_univ_eq_sum_range]
    · simp only [expectedFisherMatrix_def, expectedFisherWeightMatrix_def, W_weightBlock_WT_eq,
        Matrix.fromBlocks_apply₂₁, mul_diag_mulT, designMatrixX_apply, designMatrixZ_apply,
        Fin.sum_univ_one]
      rw [← Fin.sum_univ_eq_sum_range]
    · simp only [expectedFisherMatrix_def, expectedFisherWeightMatrix_def, W_weightBlock_WT_eq,
        Matrix.fromBlocks_apply₂₂, mul_diag_mulT, designMatrixZ_apply, Fin.sum_univ_one]
      rw [← Fin.sum_univ_eq_sum_range]
  filter_upwards [hslln_all] with ω hω
  exact (tendsto_minEigenvalue_and_cond_of_entry_tendsto
    (fun n ↦ expectedFisherMatrix_isHermitian _ (paramBeta θ₀) (paramGamma θ₀))
    hpop_herm hpop_pos hω).1

/-! ## Penalty Sharpness Results -/

/-- Counterexample showing why the unnormalized $n$-scaled penalty $P_n(\theta) = n \cdot P(\theta)$
of the $n$-scaled penalty (`main.tex:130`) with fixed $\lambda_\beta, \lambda_\gamma > 0$ fails
consistency: even when $\theta_0 \neq 0$ and the model is strictly identifiable, for
$\lambda_\beta, \lambda_\gamma$ large enough, $\theta = 0$ achieves a strictly higher population
penalized log-likelihood than $\theta_0$. -/
theorem unnormalizedPenalty_inconsistent_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (W : Ω → ObsTuple 2 2) (θ₀ : ParamSpace 2 2) (lamβ lamγ : ℝ),
      0 < lamβ ∧ 0 < lamγ ∧ θ₀ ≠ 0 ∧
      IsZIBerObservationLaw μ W θ₀ ∧
      IsKLIdentifiableOn Set.univ (fun θ ↦ ∫ ω, obsLogLikKernel (W ω) θ ∂μ) θ₀ ∧
      (∫ ω, obsLogLikKernel (W ω) θ₀ ∂μ) -
          lassoPenalty lamβ lamγ (paramBeta θ₀) (paramGamma θ₀) <
        (∫ ω, obsLogLikKernel (W ω) 0 ∂μ) -
          lassoPenalty lamβ lamγ (paramBeta (0 : ParamSpace 2 2))
            (paramGamma (0 : ParamSpace 2 2)) := by
  obtain ⟨Ω, instM, μ, instP, W, θ₀, hθ₀_ne, hlaw, hbdd, hint, hKL⟩ :=
    exists_ziber_klIdentifiable_witness
  have hpen0 : 0 < lassoPenalty 1 1 (paramBeta θ₀) (paramGamma θ₀) := by
    refine lassoPenalty_pos_of_ne_zero zero_lt_one zero_lt_one ?_
    by_contra hboth
    push Not at hboth
    exact hθ₀_ne (paramSpace_ext_iff.mpr ⟨by simpa using hboth.1, by simpa using hboth.2⟩)
  let gap := (∫ ω, obsLogLikKernel (W ω) θ₀ ∂μ) - (∫ ω, obsLogLikKernel (W ω) 0 ∂μ)
  let lam := (max gap 0 + 1) / lassoPenalty 1 1 (paramBeta θ₀) (paramGamma θ₀)
  have hlam : 0 < lam := div_pos (by positivity) hpen0
  refine ⟨Ω, instM, μ, instP, W, θ₀, lam, lam, hlam, hlam, hθ₀_ne, hlaw, hKL, ?_⟩
  have hscale : lassoPenalty lam lam (paramBeta θ₀) (paramGamma θ₀) =
      lam * lassoPenalty 1 1 (paramBeta θ₀) (paramGamma θ₀) := by
    simp only [lassoPenalty_def, one_mul]; ring
  rw [paramBeta_zero, paramGamma_zero, lassoPenalty_zero, sub_zero, hscale]
  have hprod : lam * lassoPenalty 1 1 (paramBeta θ₀) (paramGamma θ₀) = max gap 0 + 1 :=
    div_mul_cancel₀ _ hpen0.ne'
  dsimp [gap] at hprod
  linarith [le_max_left ((∫ ω, obsLogLikKernel (W ω) θ₀ ∂μ) - ∫ ω, obsLogLikKernel (W ω) 0 ∂μ) 0]

/-! ## Non-Degenerate Infinite-Product Joint Non-Vacuity Witness -/

/-- **Concrete joint standing-hypotheses witness**: on the infinite i.i.d. product probability space
$\Omega = \mathbb{N} \to (\mathrm{Fin}\ 3 \times \mathrm{Fin}\ 2) \times \mathrm{Bool}$ with
$p = q = 2$, $\theta_0 = (\beta_0, \gamma_0) = ((0, 1), (0, 0)) \neq 0$, and intercept entries
$X_{i1} = Z_{i1} = 1$, all standing regularity hypotheses (`IsProbabilityMeasure`,
`Pairwise IndepFun`, `IdentDistrib`, `IsZIBerObservationLaw`, `ConditionC1`, `ConditionC2` on
$[-2, 2]^4$, `AsymptoticConditionC3` for both the expected Fisher matrix and negative Hessian,
strict KL identifiability `IsKLIdentifiableOn`, and `VanishingNormalizedPenalty` with
$\lambda_{\beta,n} = \lambda_{\gamma,n} = \sqrt{n}$) hold **jointly**, the smallest expected Fisher
eigenvalue diverges almost surely ($\lambda_{\min}(I_n(\theta_0)) \to +\infty$), and the LASSO
penalized MLE $\widehat{\theta}_n(\omega)$ exists for all $n$ and converges almost surely to
$\theta_0$. -/
theorem exists_ziber_standing_hypotheses_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (W : ℕ → Ω → ObsTuple 2 2) (B : Set (Fin 2 → ℝ)) (G : Set (Fin 2 → ℝ))
      (θ₀ : ParamSpace 2 2) (θHat : ℕ → Ω → ParamSpace 2 2),
      θ₀ ≠ 0 ∧
      (∀ ω, (W 0 ω).2.1 0 = 1 ∧ (W 0 ω).2.2 0 = 1) ∧
      (Pairwise fun i j ↦ IndepFun (W i) (W j) μ) ∧
      (∀ k, IdentDistrib (W k) (W 0) μ μ) ∧
      IsZIBerObservationLaw μ (W 0) θ₀ ∧
      ConditionC1 μ (W 0) ∧
      ConditionC2 B G θ₀ ∧
      AsymptoticConditionC3 μ W θ₀ ∧
      IsKLIdentifiableOn (paramBox B G) (fun θ ↦ ∫ ω, obsLogLikKernel (W 0 ω) θ ∂μ) θ₀ ∧
      VanishingNormalizedPenalty (paramBox B G)
        (fun n ↦ lassoPenalty (Real.sqrt n) (Real.sqrt n)) ∧
      (∀ n ω, IsEmpiricalMaximizerOn (paramBox B G)
        (fun θ ↦ lassoLogLikelihood (fun k : Fin n ↦ tupleToObs (W k ω))
          (Real.sqrt n) (Real.sqrt n) (paramBeta θ) (paramGamma θ)) (θHat n ω)) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
        (expectedFisherMatrix_isHermitian
          (fun k : Fin n ↦ tupleToObs (W k ω)) (paramBeta θ₀) (paramGamma θ₀)).minEigenvalue)
        atTop atTop) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ θHat n ω) atTop (𝓝 θ₀)) := by
  let Cov := Fin 3 × Fin 2
  let xMap : Cov → Fin 2 → ℝ := fun c ↦ (![![1, -1], ![1, 0], ![1, 1]] : Fin 3 → Fin 2 → ℝ) c.1
  let zMap : Cov → Fin 2 → ℝ := fun c ↦ (![![1, 0], ![1, 1]] : Fin 2 → Fin 2 → ℝ) c.2
  let θ₀ : ParamSpace 2 2 := mkParam ![0, 1] ![0, 0]
  let μ₀ : Measure (Cov × Bool) := (ziberFiniteJointPMF θ₀ xMap zMap).toMeasure
  let Ω := ℕ → Cov × Bool
  let μ : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ μ₀
  let obsOf : Cov × Bool → ObsTuple 2 2 := fun u ↦ (if u.2 then (1 : ℝ) else 0, xMap u.1, zMap u.1)
  let W : ℕ → Ω → ObsTuple 2 2 := fun k ω ↦ obsOf (ω k)
  let B : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-2) 2
  let G : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-2) 2
  have hθ₀_ne : θ₀ ≠ 0 := fun h ↦ by
    have := congrFun (congrArg paramBeta h) 1
    simp [θ₀] at this
  have hB_comp : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hG_comp : IsCompact G := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hC2 : ConditionC2 B G θ₀ := by
    rw [conditionC2_iff]
    refine ⟨hB_comp, hG_comp, ?_, ?_⟩
    · rw [interior_pi_set Set.finite_univ]
      intro i _; rw [interior_Icc]; simp only [θ₀, paramBeta_mkParam, Set.mem_Ioo]
      fin_cases i <;> norm_num
    · rw [interior_pi_set Set.finite_univ]
      intro j _; rw [interior_Icc]; simp only [θ₀, paramGamma_mkParam, Set.mem_Ioo]
      fin_cases j <;> norm_num
  have hindep : Pairwise fun i j ↦ IndepFun (W i) (W j) μ := fun i j hij ↦
    (iIndepFun_infinitePi (X := fun (_ : ℕ) ↦ obsOf) (fun _ ↦ measurable_of_finite _)).indepFun hij
  have hident : ∀ k, IdentDistrib (W k) (W 0) μ μ := fun k ↦ by
    have hm : Measurable obsOf := measurable_of_finite _
    refine ⟨hm.comp (measurable_pi_apply k) |>.aemeasurable,
      hm.comp (measurable_pi_apply 0) |>.aemeasurable, ?_⟩
    change Measure.map (obsOf ∘ fun ω : Ω ↦ ω k) μ = Measure.map (obsOf ∘ fun ω : Ω ↦ ω 0) μ
    rw [← Measure.map_map hm (measurable_pi_apply k),
      ← Measure.map_map hm (measurable_pi_apply 0), Measure.infinitePi_map_eval,
      Measure.infinitePi_map_eval]
  have hW0 : IsZIBerObservationLaw μ (W 0) θ₀ := by
    have hlaw0 := ziberFiniteJointPMF_law θ₀ xMap zMap
    have hmap : μ.map (fun ω : Ω ↦ ω 0) = μ₀ := Measure.infinitePi_map_eval _ 0
    refine isZIBerObservationLaw_iff.mpr
      ⟨(measurable_of_finite obsOf).comp (measurable_pi_apply 0), fun f hf ↦ ?_⟩
    have h1 := lintegral_map (hf.comp (measurable_of_finite obsOf)) (measurable_pi_apply 0) (μ := μ)
    rw [hmap] at h1
    have h2 := lintegral_map (μ := μ) (f := fun u : Cov × Bool ↦
      ENNReal.ofReal (1 - ziberEventProb θ₀ (obsOf u).2.1 (obsOf u).2.2) *
        f (0, (obsOf u).2.1, (obsOf u).2.2) +
      ENNReal.ofReal (ziberEventProb θ₀ (obsOf u).2.1 (obsOf u).2.2) *
        f (1, (obsOf u).2.1, (obsOf u).2.2))
      (g := fun ω : Ω ↦ ω 0) (measurable_of_finite _) (measurable_pi_apply 0)
    rw [hmap] at h2
    simpa [W, obsOf, Function.comp_def] using
      h1.symm.trans (((isZIBerObservationLaw_iff.mp hlaw0).2 f hf).trans h2)
  have hW0_meas : Measurable (W 0) := (isZIBerObservationLaw_iff.mp hW0).1
  have hbdd : ∀ᵐ ω ∂μ, ((W 0 ω).1 = 0 ∨ (W 0 ω).1 = 1) ∧
      (∀ i, |(W 0 ω).2.1 i| ≤ 1) ∧ (∀ j, |(W 0 ω).2.2 j| ≤ 1) :=
    Filter.Eventually.of_forall fun ω ↦ by
      rcases h0 : ω 0 with ⟨⟨c1, c2⟩, b⟩
      refine ⟨by cases b <;> simp [W, obsOf, h0], fun i ↦ ?_, fun j ↦ ?_⟩
      · fin_cases c1 <;> fin_cases i <;>
          simp [W, obsOf, xMap, h0, Matrix.cons_val_zero, Matrix.cons_val_one]
      · fin_cases c2 <;> fin_cases j <;>
          simp [W, obsOf, zMap, h0, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hint : ∀ θ : ParamSpace 2 2, Integrable (fun ω ↦ obsLogLikKernel (W 0 ω) θ) μ :=
    integrable_obsLogLikKernel_of_binary_ae_bound 1 hW0_meas hbdd
  have hKL : IsKLIdentifiableOn (paramBox B G)
      (fun θ ↦ ∫ ω, obsLogLikKernel (W 0 ω) θ ∂μ) θ₀ := by
    rw [isKLIdentifiableOn_populationLogLik_iff
      (interior_subset (mem_interior_paramBox_of_conditionC2 hC2)) hW0 (fun θ _ ↦ hint θ)]
    intro θ _ hne hae; apply hne
    refine ziberEventProb_eq_imp_eq_of_grid (by simp [θ₀]) fun x hx z hz ↦ ?_
    obtain ⟨i, rfl⟩ : ∃ i : Fin 3, xMap (i, 0) = x := by
      rcases hx with rfl | rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]
    obtain ⟨j, rfl⟩ : ∃ j : Fin 2, zMap (0, j) = z := by
      rcases hz with rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
    by_contra hneq
    have hmap : μ.map (fun ω : Ω ↦ ω 0) = μ₀ := Measure.infinitePi_map_eval _ 0
    have hpos_atom : μ {ω : Ω | (W 0 ω).2 = (xMap (i, 0), zMap (0, j))} ≠ 0 := by
      have hmeas :
          MeasurableSet {u : Cov × Bool | (xMap u.1, zMap u.1) = (xMap (i, 0), zMap (0, j))} :=
        measurableSet_eq_fun (measurable_of_finite _) measurable_const
      have heq_m := Measure.map_apply (measurable_pi_apply 0) hmeas (μ := μ)
      rw [hmap] at heq_m
      have hsub : {u : Cov × Bool | (xMap u.1, zMap u.1) = (xMap (i, 0), zMap (0, j))} =
          {u : Cov × Bool | (xMap u.1, zMap u.1) = (xMap (i, j), zMap (i, j))} := by
        ext u; simp [xMap, zMap]
      rw [hsub] at heq_m
      convert ziberFiniteJointPMF_atom_pos θ₀ xMap zMap (i, j) using 1
      exact heq_m.symm
    exact hpos_atom <| measure_mono_null (fun ω hω ↦ by
      have ⟨hxw, hzw⟩ := Prod.ext_iff.mp hω
      change ziberEventProb θ (W 0 ω).2.1 (W 0 ω).2.2 ≠
        ziberEventProb θ₀ (W 0 ω).2.1 (W 0 ω).2.2
      rw [hxw, hzw]; exact hneq) (ae_iff.mp hae)
  have hC1_bdd : ∃ (F : Set (Fin 2 → ℝ)) (Gcov : Set (Fin 2 → ℝ)),
      IsCompact F ∧ IsCompact Gcov ∧ ∀ᵐ ω ∂μ, (W 0 ω).2.1 ∈ F ∧ (W 0 ω).2.2 ∈ Gcov := by
    refine ⟨Set.pi Set.univ fun _ ↦ Set.Icc (-1) 1, Set.pi Set.univ fun _ ↦ Set.Icc (-1) 1,
      isCompact_univ_pi fun _ ↦ isCompact_Icc, isCompact_univ_pi fun _ ↦ isCompact_Icc, ?_⟩
    filter_upwards [hbdd] with ω ⟨_, hx, hz⟩
    exact ⟨fun i _ ↦ abs_le.mp (hx i), fun j _ ↦ abs_le.mp (hz j)⟩
  let θHat : ℕ → Ω → ParamSpace 2 2 := fun n ω ↦
    (exists_lassoMLE_on_compact (fun k : Fin n ↦ tupleToObs (W k ω)) (Real.sqrt n) (Real.sqrt n)
      (isCompact_paramBox hB_comp hG_comp)
      ⟨θ₀, interior_subset (mem_interior_paramBox_of_conditionC2 hC2)⟩).choose
  have hMLE : ∀ n ω, IsEmpiricalMaximizerOn (paramBox B G)
      (fun θ ↦ lassoLogLikelihood (fun k : Fin n ↦ tupleToObs (W k ω))
        (Real.sqrt n) (Real.sqrt n) (paramBeta θ) (paramGamma θ)) (θHat n ω) := fun n ω ↦
    ⟨(exists_lassoMLE_on_compact (fun k : Fin n ↦ tupleToObs (W k ω)) (Real.sqrt n) (Real.sqrt n)
        (isCompact_paramBox hB_comp hG_comp)
        ⟨θ₀, interior_subset (mem_interior_paramBox_of_conditionC2 hC2)⟩).choose_spec.1,
      (exists_lassoMLE_on_compact (fun k : Fin n ↦ tupleToObs (W k ω)) (Real.sqrt n) (Real.sqrt n)
        (isCompact_paramBox hB_comp hG_comp)
        ⟨θ₀, interior_subset (mem_interior_paramBox_of_conditionC2 hC2)⟩).choose_spec.2⟩
  have hsqrt_tendsto : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨Nat.ceil (1 / ε ^ 2) + 1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hdiv : Real.sqrt (n : ℝ) / (n : ℝ) = (Real.sqrt (n : ℝ))⁻¹ := by
      calc Real.sqrt (n : ℝ) / (n : ℝ)
          = Real.sqrt (n : ℝ) / (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
            rw [Real.mul_self_sqrt hn_pos.le]
        _ = 1 / Real.sqrt (n : ℝ) := by field_simp [hsqrt_pos.ne']
        _ = (Real.sqrt (n : ℝ))⁻¹ := one_div _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hsqrt_pos.le hn_pos.le), hdiv,
      inv_lt_comm₀ hsqrt_pos hε]
    have hceil : 1 / ε ^ 2 ≤ (Nat.ceil (1 / ε ^ 2) : ℝ) := Nat.le_ceil _
    have hcast : ((Nat.ceil (1 / ε ^ 2) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    push_cast at hcast
    have h1 : (ε⁻¹) ^ 2 < (n : ℝ) := by
      rw [← one_div, one_div_pow]; linarith
    have h2 : ε⁻¹ < Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (inv_nonneg.mpr hε.le)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
    exact h2
  have hint_μ₀ (g : Cov × Bool → ℝ) :
      ∫ u, g u ∂μ₀ = ∑ c : Cov, (6 : ℝ)⁻¹ *
        (ziberEventProb θ₀ (xMap c) (zMap c) * g (c, true) +
         (1 - ziberEventProb θ₀ (xMap c) (zMap c)) * g (c, false)) := by
    rw [integral_fintype Integrable.of_finite]
    simp only [μ₀, Measure.real,
      PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
      ziberFiniteJointPMF_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      smul_eq_mul, ↓reduceIte, Bool.false_eq_true, ENNReal.toReal_mul, ENNReal.toReal_inv]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hcard : ((Fintype.card Cov : ℝ≥0∞).toReal)⁻¹ = (6 : ℝ)⁻¹ := by
      dsimp [Cov]; norm_num
    rw [hcard,
      ENNReal.toReal_ofReal (ziberEventProb_pos θ₀ _ _).le,
      ENNReal.toReal_ofReal (sub_pos.mpr (ziberEventProb_lt_one θ₀ _ _)).le]
    ring
  have hC1 : ConditionC1 μ (W 0) := by
    rw [conditionC1_iff]
    refine ⟨hC1_bdd,
      fun j hj ↦ by
        fin_cases j
        · simp at hj
        · have hmean : ∫ ω, (W 0 ω).2.1 1 ∂μ = 0 := by
            have hmap := integral_map (μ := μ) (φ := fun ω : Ω ↦ ω 0)
              (measurable_pi_apply 0).aemeasurable
              (measurable_of_finite (fun u : Cov × Bool ↦ (obsOf u).2.1 1)).aestronglyMeasurable
            rw [Measure.infinitePi_map_eval] at hmap
            change ∫ ω, (obsOf (ω 0)).2.1 1 ∂μ = 0
            rw [← hmap, hint_μ₀]
            simp [obsOf, xMap, Cov, Fintype.sum_prod_type,
              Fin.sum_univ_three, Fin.sum_univ_two]
            ring
          have hvar : variance (fun ω ↦ (W 0 ω).2.1 1) μ = 2 / 3 := by
            have hm1 : AEMeasurable (fun ω : Ω ↦ (W 0 ω).2.1 1) μ :=
              ((measurable_of_finite (fun u : Cov × Bool ↦ (obsOf u).2.1 1)).comp
                (measurable_pi_apply 0)).aemeasurable
            rw [ProbabilityTheory.variance_eq_integral hm1, hmean]
            have hmap := integral_map (μ := μ) (φ := fun ω : Ω ↦ ω 0)
              (measurable_pi_apply 0).aemeasurable
              (measurable_of_finite
                (fun u : Cov × Bool ↦ ((obsOf u).2.1 1 - 0) ^ 2)).aestronglyMeasurable
            rw [Measure.infinitePi_map_eval] at hmap
            change ∫ ω, ((obsOf (ω 0)).2.1 1 - 0) ^ 2 ∂μ = 2 / 3
            rw [← hmap, hint_μ₀]
            simp [obsOf, xMap, Cov, Fintype.sum_prod_type,
              Fin.sum_univ_three, Fin.sum_univ_two]
            ring
          change 0 < variance (fun ω ↦ (W 0 ω).2.1 1) μ; rw [hvar]; norm_num,
      fun k hk ↦ by
        fin_cases k
        · simp at hk
        · have hmean : ∫ ω, (W 0 ω).2.2 1 ∂μ = 1 / 2 := by
            have hmap := integral_map (μ := μ) (φ := fun ω : Ω ↦ ω 0)
              (measurable_pi_apply 0).aemeasurable
              (measurable_of_finite (fun u : Cov × Bool ↦ (obsOf u).2.2 1)).aestronglyMeasurable
            rw [Measure.infinitePi_map_eval] at hmap
            change ∫ ω, (obsOf (ω 0)).2.2 1 ∂μ = 1 / 2
            rw [← hmap, hint_μ₀]
            simp [obsOf, zMap, Cov, Fintype.sum_prod_type, Fin.sum_univ_two]
            ring
          have hvar : variance (fun ω ↦ (W 0 ω).2.2 1) μ = 1 / 4 := by
            have hm2 : AEMeasurable (fun ω : Ω ↦ (W 0 ω).2.2 1) μ :=
              ((measurable_of_finite (fun u : Cov × Bool ↦ (obsOf u).2.2 1)).comp
                (measurable_pi_apply 0)).aemeasurable
            rw [ProbabilityTheory.variance_eq_integral hm2, hmean]
            have hmap := integral_map (μ := μ) (φ := fun ω : Ω ↦ ω 0)
              (measurable_pi_apply 0).aemeasurable
              (measurable_of_finite
                (fun u : Cov × Bool ↦ ((obsOf u).2.2 1 - 1 / 2) ^ 2)).aestronglyMeasurable
            rw [Measure.infinitePi_map_eval] at hmap
            change ∫ ω, ((obsOf (ω 0)).2.2 1 - 1 / 2) ^ 2 ∂μ = 1 / 4
            rw [← hmap, hint_μ₀]
            simp [obsOf, zMap, Cov, Fintype.sum_prod_type,
              Fin.sum_univ_three, Fin.sum_univ_two]
            ring
          change 0 < variance (fun ω ↦ (W 0 ω).2.2 1) μ; rw [hvar]; norm_num,
      fun a ha ↦ by
        have hpos_atom : ∀ i : Fin 3, μ {ω : Ω | (W 0 ω).2.1 = xMap (i, 0)} ≠ 0 := by
          intro i
          have hmap : μ.map (fun ω : Ω ↦ ω 0) = μ₀ := Measure.infinitePi_map_eval _ 0
          have hmeas : MeasurableSet {u : Cov × Bool | xMap u.1 = xMap (i, 0)} :=
            measurableSet_eq_fun (measurable_of_finite _) measurable_const
          have heq_m := Measure.map_apply (measurable_pi_apply 0) hmeas (μ := μ)
          rw [hmap] at heq_m
          have hsub : {u : Cov × Bool | (xMap u.1, zMap u.1) = (xMap (i, 0), zMap (i, 0))} ⊆
              {u : Cov × Bool | xMap u.1 = xMap (i, 0)} := fun _ h ↦ (Prod.ext_iff.mp h).1
          intro h0
          change μ ((fun f : Ω ↦ f 0) ⁻¹' {u | xMap u.1 = xMap (i, 0)}) = 0 at h0
          rw [← heq_m] at h0
          exact ziberFiniteJointPMF_atom_pos θ₀ xMap zMap (i, 0) (measure_mono_null hsub h0)
        have ha0 : a ⬝ᵥ xMap (0, 0) = 0 := by
          by_contra hne
          exact hpos_atom 0 (measure_mono_null (fun ω hω ↦ by
            change a ⬝ᵥ (W 0 ω).2.1 ≠ 0; rw [hω]; exact hne) (ae_iff.mp ha))
        have ha1 : a ⬝ᵥ xMap (1, 0) = 0 := by
          by_contra hne
          exact hpos_atom 1 (measure_mono_null (fun ω hω ↦ by
            change a ⬝ᵥ (W 0 ω).2.1 ≠ 0; rw [hω]; exact hne) (ae_iff.mp ha))
        simp only [xMap, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one] at ha0 ha1
        ext i; fin_cases i <;> simp <;> linarith,
      fun b hb ↦ by
        have hpos_atom : ∀ j : Fin 2, μ {ω : Ω | (W 0 ω).2.2 = zMap (0, j)} ≠ 0 := by
          intro j
          have hmap : μ.map (fun ω : Ω ↦ ω 0) = μ₀ := Measure.infinitePi_map_eval _ 0
          have hmeas : MeasurableSet {u : Cov × Bool | zMap u.1 = zMap (0, j)} :=
            measurableSet_eq_fun (measurable_of_finite _) measurable_const
          have heq_m := Measure.map_apply (measurable_pi_apply 0) hmeas (μ := μ)
          rw [hmap] at heq_m
          have hsub : {u : Cov × Bool | (xMap u.1, zMap u.1) = (xMap (0, j), zMap (0, j))} ⊆
              {u : Cov × Bool | zMap u.1 = zMap (0, j)} := fun _ h ↦ (Prod.ext_iff.mp h).2
          intro h0
          change μ ((fun f : Ω ↦ f 0) ⁻¹' {u | zMap u.1 = zMap (0, j)}) = 0 at h0
          rw [← heq_m] at h0
          exact ziberFiniteJointPMF_atom_pos θ₀ xMap zMap (0, j) (measure_mono_null hsub h0)
        have hb0 : b ⬝ᵥ zMap (0, 0) = 0 := by
          by_contra hne
          exact hpos_atom 0 (measure_mono_null (fun ω hω ↦ by
            change b ⬝ᵥ (W 0 ω).2.2 ≠ 0; rw [hω]; exact hne) (ae_iff.mp hb))
        have hb1 : b ⬝ᵥ zMap (0, 1) = 0 := by
          by_contra hne
          exact hpos_atom 1 (measure_mono_null (fun ω hω ↦ by
            change b ⬝ᵥ (W 0 ω).2.2 ≠ 0; rw [hω]; exact hne) (ae_iff.mp hb))
        simp only [zMap, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one] at hb0 hb1
        ext j; fin_cases j <;> simp <;> linarith⟩
  have hC5 : VanishingNormalizedPenalty (paramBox B G)
      (fun n ↦ lassoPenalty (Real.sqrt n) (Real.sqrt n)) :=
    vanishingNormalizedPenalty_lasso (isCompact_paramBox hB_comp hG_comp)
      (fun _ ↦ Real.sqrt_nonneg _) (fun _ ↦ Real.sqrt_nonneg _) hsqrt_tendsto hsqrt_tendsto
  let popFisher : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fun r s ↦
    ∫ ω, expectedFisherMatrix (fun _ : Fin 1 ↦ tupleToObs (W 0 ω))
      (paramBeta θ₀) (paramGamma θ₀) r s ∂μ
  have hpop_herm : popFisher.IsHermitian := by
    ext r s
    dsimp only [popFisher]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hsymm := congrFun (congrFun (expectedFisherMatrix_isHermitian
      (fun _ : Fin 1 ↦ tupleToObs (W 0 ω)) (paramBeta θ₀) (paramGamma θ₀)).eq r) s
    simpa [Matrix.conjTranspose_apply] using hsymm
  have hpop_quad_pos : ∀ v : Fin 2 ⊕ Fin 2 → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (popFisher *ᵥ v) := by
    intro v hv_ne
    let v1 : Fin 2 → ℝ := fun i ↦ v (Sum.inl i)
    let v2 : Fin 2 → ℝ := fun j ↦ v (Sum.inr j)
    have hv_elim : v = Sum.elim v1 v2 := by
      ext idx; rcases idx with i | j <;> rfl
    have hpop_μ₀ : ∀ r s, popFisher r s = ∫ u : Cov × Bool,
        expectedFisherMatrix (fun _ : Fin 1 ↦ tupleToObs (obsOf u))
          (paramBeta θ₀) (paramGamma θ₀) r s ∂μ₀ := fun r s ↦ by
      have hmap := integral_map (μ := μ) (φ := fun ω : Ω ↦ ω 0)
        (measurable_pi_apply 0).aemeasurable
        (measurable_of_finite (fun u : Cov × Bool ↦
          expectedFisherMatrix (fun _ : Fin 1 ↦ tupleToObs (obsOf u))
            (paramBeta θ₀) (paramGamma θ₀) r s)).aestronglyMeasurable
      rw [Measure.infinitePi_map_eval] at hmap
      exact hmap.symm
    let qTerm : Cov → ℝ := fun c ↦
      (v1 ⬝ᵥ xMap c) * expectedFisherD1 (paramBeta θ₀ ⬝ᵥ xMap c)
          (paramGamma θ₀ ⬝ᵥ zMap c) * (v1 ⬝ᵥ xMap c) +
        2 * (v1 ⬝ᵥ xMap c) * expectedFisherD0 (paramBeta θ₀ ⬝ᵥ xMap c)
          (paramGamma θ₀ ⬝ᵥ zMap c) * (v2 ⬝ᵥ zMap c) +
        (v2 ⬝ᵥ zMap c) * expectedFisherD2 (paramBeta θ₀ ⬝ᵥ xMap c)
          (paramGamma θ₀ ⬝ᵥ zMap c) * (v2 ⬝ᵥ zMap c)
    have hquad_eq : v ⬝ᵥ (popFisher *ᵥ v) = ∑ c : Cov, (6 : ℝ)⁻¹ * qTerm c := by
      have hstep : v ⬝ᵥ (popFisher *ᵥ v) = ∫ u : Cov × Bool,
          v ⬝ᵥ (expectedFisherMatrix (fun _ : Fin 1 ↦ tupleToObs (obsOf u))
            (paramBeta θ₀) (paramGamma θ₀) *ᵥ v) ∂μ₀ := by
        rw [integral_fintype Integrable.of_finite]
        simp only [dotProduct, Matrix.mulVec, hpop_μ₀, integral_fintype Integrable.of_finite,
          smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
        conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
        conv_lhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun r _ ↦
          Finset.sum_congr rfl fun s _ ↦ by ring
      have hstep' : v ⬝ᵥ (popFisher *ᵥ v) = ∫ u : Cov × Bool, qTerm u.1 ∂μ₀ := by
        rw [hstep]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
        dsimp only
        rw [hv_elim, dotProduct_expectedFisherMatrix_mulVec]
        simp [tupleToObs_def, obsOf, qTerm]
      rw [hstep', integral_ziberFiniteJointPMF_fst]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hcard : ((Fintype.card Cov : ℝ))⁻¹ = (6 : ℝ)⁻¹ := by dsimp [Cov]; norm_num
      rw [hcard]
    have hq_nn : ∀ c : Cov, 0 ≤ (6 : ℝ)⁻¹ * qTerm c := fun c ↦
      mul_nonneg (by positivity) (expectedFisherQuad_nonneg _ _ _ _)
    rw [hquad_eq]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun c _ ↦ hq_nn c) fun hzero ↦ hv_ne ?_
    have hall : ∀ c : Cov,
        (1 - Real.sigmoid (paramBeta θ₀ ⬝ᵥ xMap c)) * (v1 ⬝ᵥ xMap c) =
          Real.sigmoid (paramGamma θ₀ ⬝ᵥ zMap c) * (v2 ⬝ᵥ zMap c) := by
      intro c
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun c' _ ↦ hq_nn c')).mp hzero.symm
        c (Finset.mem_univ c)
      have hqc : qTerm c = 0 := (mul_eq_zero.mp hterm).resolve_left (by norm_num)
      exact (expectedFisherQuad_eq_zero_iff _ _ _ _).mp hqc
    have h10 := hall (1, 0)
    have h11 := hall (1, 1)
    have h00 := hall (0, 0)
    have h20 := hall (2, 0)
    simp only [θ₀, xMap, zMap, paramBeta_mkParam, paramGamma_mkParam, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_one, mul_zero, add_zero, zero_add, mul_neg] at h10 h11 h00 h20
    have hsig0 : Real.sigmoid 0 = 1 / 2 := by
      rw [sigmoid_eq_exp_div, Real.exp_zero]; norm_num
    have h1_sig1 : 1 - Real.sigmoid 1 = 1 / (1 + Real.exp 1) := by
      rw [sigmoid_eq_exp_div]; field_simp [one_add_exp_ne_zero (1 : ℝ)]; ring
    have h1_sigm1 : 1 - Real.sigmoid (-1) = Real.exp 1 / (1 + Real.exp 1) := by
      rw [sigmoid_eq_exp_div, Real.exp_neg]
      have he : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
      field_simp [he, one_add_exp_ne_zero (1 : ℝ)]; ring
    rw [hsig0] at h10 h11 h00 h20
    rw [h1_sigm1] at h00
    rw [h1_sig1] at h20
    have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have h1pe_pos : 0 < 1 + Real.exp 1 := one_add_exp_pos 1
    have hb0_eq : v2 0 = v1 0 := by linarith
    have hb1_eq : v2 1 = 0 := by linarith
    have heq0 : 2 * Real.exp 1 * (v1 0 + -(v1 1)) = (1 + Real.exp 1) * v1 0 := by
      rw [hb0_eq] at h00
      have hmul := congrArg (fun t ↦ 2 * (1 + Real.exp 1) * t) h00
      field_simp [h1pe_pos.ne'] at hmul
      linarith
    have heq2 : 2 * (v1 0 + v1 1) = (1 + Real.exp 1) * v1 0 := by
      rw [hb0_eq] at h20
      have hmul := congrArg (fun t ↦ 2 * (1 + Real.exp 1) * t) h20
      field_simp [h1pe_pos.ne'] at hmul
      linarith
    have ha1_eq : v1 1 = 0 := by nlinarith
    have ha0_eq : v1 0 = 0 := by nlinarith
    ext idx
    simp only [Pi.zero_apply]
    rcases idx with i | j
    · fin_cases i <;> [exact ha0_eq; exact ha1_eq]
    · fin_cases j <;> [exact hb0_eq.trans ha0_eq; exact hb1_eq]
  have hpop_pos : 0 < hpop_herm.minEigenvalue := by
    obtain ⟨idx, hidx⟩ := hpop_herm.isLeast_range_eigenvalues_minEigenvalue.1
    let v : Fin 2 ⊕ Fin 2 → ℝ := ⇑(hpop_herm.eigenvectorBasis idx)
    have hvv : v ⬝ᵥ v = 1 := by
      have hsq : ‖hpop_herm.eigenvectorBasis idx‖ ^ 2 = 1 := by
        rw [hpop_herm.eigenvectorBasis.orthonormal.1 idx, one_pow]
      rw [EuclideanSpace.real_norm_sq_eq] at hsq
      simpa only [v, dotProduct, sq] using hsq
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hvv
    have hquad_eig : v ⬝ᵥ (popFisher *ᵥ v) = hpop_herm.minEigenvalue := by
      have hv_eig : popFisher *ᵥ v = hpop_herm.eigenvalues idx • v := by
        simpa [v] using hpop_herm.mulVec_eigenvectorBasis idx
      rw [hv_eig, dotProduct_smul, smul_eq_mul, hvv, mul_one, hidx]
    exact hquad_eig ▸ hpop_quad_pos v hv_ne
  have hC3 : AsymptoticConditionC3 μ W θ₀ :=
    asymptoticConditionC3_of_popFisher_posDef 1 θ₀ hindep hident hW0
      (by filter_upwards [hbdd] with ω ⟨_, hx, hz⟩; exact ⟨hx, hz⟩)
      popFisher hpop_herm (fun _ _ ↦ rfl) hpop_pos
  have hfisher := hC3.ae_tendsto_minEigenvalue_expectedFisher
  have hcons := ae_tendsto_lassoMLE_of_isKLIdentifiableOn hindep hident hW0 hC1 hC2 hKL
    (fun _ ↦ Real.sqrt_nonneg _) (fun _ ↦ Real.sqrt_nonneg _) hsqrt_tendsto hsqrt_tendsto
    θHat hMLE
  have hint1 : ∀ ω, (W 0 ω).2.1 0 = 1 ∧ (W 0 ω).2.2 0 = 1 := fun ω ↦ by
    dsimp only [W, obsOf, xMap, zMap]
    constructor
    · generalize (ω 0).1.1 = c1; fin_cases c1 <;> rfl
    · generalize (ω 0).1.2 = c2; fin_cases c2 <;> rfl
  exact ⟨Ω, inferInstance, μ, inferInstance, W, B, G, θ₀, θHat, hθ₀_ne, hint1, hindep, hident,
    hW0, hC1, hC2, hC3, hKL, hC5, hMLE, hfisher, hcons⟩

/-! ## C1 + C2 Unidentifiability Sharpness Witnesses -/

/-- **Sharpness witness (`C1 + C2` do not imply KL identifiability, shared covariates)**:
even under the intercept constraint $X_1 = Z_1 = 1$ and $\theta_0 \neq 0$ with non-zero slopes,
when the two covariate vectors coincide ($X = Z$), a full-rank, compactly supported design with
positive non-intercept variances satisfies `ConditionC1` and `ConditionC2` on $[-2, 2]^4$, yet
KL identifiability fails because $(\beta_0, \gamma_0)$ and $(-\gamma_0, -\beta_0)$ induce the
exact same observable ZIBer law. -/
theorem exists_c1_c2_unidentifiable_shared_covariates :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (W : Ω → ObsTuple 2 2) (B : Set (Fin 2 → ℝ)) (G : Set (Fin 2 → ℝ))
      (θ₀ : ParamSpace 2 2),
      θ₀ ≠ 0 ∧ paramBeta θ₀ 1 ≠ 0 ∧ paramGamma θ₀ 1 ≠ 0 ∧
      IsZIBerObservationLaw μ W θ₀ ∧ (∀ ω, (W ω).2.1 = (W ω).2.2) ∧
      (∀ ω, (W ω).2.1 0 = 1 ∧ (W ω).2.2 0 = 1) ∧
      ConditionC1 μ W ∧ ConditionC2 B G θ₀ ∧
      ¬ IsKLIdentifiableOn (paramBox B G) (fun θ ↦ ∫ ω, obsLogLikKernel (W ω) θ ∂μ) θ₀ := by
  let Cov := Fin 3
  let xMap : Cov → Fin 2 → ℝ := ![![1, -1], ![1, 0], ![1, 1]]
  let β₀ : Fin 2 → ℝ := ![0, 1]
  let θ₀ : ParamSpace 2 2 := mkParam β₀ β₀
  let Ω := Cov × Bool
  let μ : Measure Ω := (ziberFiniteJointPMF θ₀ xMap xMap).toMeasure
  let W : Ω → ObsTuple 2 2 := fun u ↦ (if u.2 then (1 : ℝ) else 0, xMap u.1, xMap u.1)
  let B : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-2) 2
  let G : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-2) 2
  have hβ_ne : paramBeta θ₀ 1 ≠ 0 := by simp [θ₀, β₀]
  have hγ_ne : paramGamma θ₀ 1 ≠ 0 := by simp [θ₀, β₀]
  have hθ₀_ne : θ₀ ≠ 0 := fun h0 ↦ hβ_ne (by simp [h0])
  have hint1 : ∀ ω : Ω, (W ω).2.1 0 = 1 ∧ (W ω).2.2 0 = 1 := fun ⟨c, _⟩ ↦ by
    have h0 : xMap c 0 = 1 := by fin_cases c <;> rfl
    exact ⟨h0, h0⟩
  have hW : IsZIBerObservationLaw μ W θ₀ := ziberFiniteJointPMF_law θ₀ xMap xMap
  have hC1 : ConditionC1 μ W := by
    rw [conditionC1_iff]
    have hbox : ∃ (F : Set (Fin 2 → ℝ)) (Gcov : Set (Fin 2 → ℝ)),
        IsCompact F ∧ IsCompact Gcov ∧ ∀ᵐ u ∂μ, (W u).2.1 ∈ F ∧ (W u).2.2 ∈ Gcov := by
      refine ⟨Set.pi Set.univ fun _ ↦ Set.Icc (-1) 1, Set.pi Set.univ fun _ ↦ Set.Icc (-1) 1,
        isCompact_univ_pi fun _ ↦ isCompact_Icc, isCompact_univ_pi fun _ ↦ isCompact_Icc,
        Filter.Eventually.of_forall fun u ↦ ?_⟩
      rcases u with ⟨c, b⟩
      have hx : ∀ i : Fin 2, xMap c i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ by
        fin_cases c <;> fin_cases i <;> norm_num [xMap]
      exact ⟨fun i _ ↦ hx i, fun j _ ↦ hx j⟩
    have hvar : 0 < variance (fun u : Ω ↦ xMap u.1 1) μ := by
      have hmean : ∫ u : Ω, xMap u.1 1 ∂μ = 0 := by
        dsimp only [μ, Ω]
        rw [integral_ziberFiniteJointPMF_fst θ₀ xMap xMap (fun c ↦ xMap c 1)]
        simp [Cov, xMap, Fin.sum_univ_three]
      rw [ProbabilityTheory.variance_eq_integral (measurable_of_finite _).aemeasurable, hmean]
      have hsq : ∫ u : Ω, (xMap u.1 1 - 0) ^ 2 ∂μ = 2 / 3 := by
        dsimp only [μ, Ω]
        rw [integral_ziberFiniteJointPMF_fst θ₀ xMap xMap (fun c ↦ (xMap c 1 - 0) ^ 2)]
        simp [Cov, xMap, Fin.sum_univ_three]; ring
      rw [hsq]; norm_num
    have hfull : ∀ a : Fin 2 → ℝ, (∀ᵐ u ∂μ, a ⬝ᵥ xMap u.1 = 0) → a = 0 := by
      intro a ha
      have hval : ∀ c : Cov, a ⬝ᵥ xMap c = 0 := fun c ↦ by
        by_contra hne
        exact ziberFiniteJointPMF_atom_pos θ₀ xMap xMap c (measure_mono_null (fun u hu ↦ by
          have hx : xMap u.1 = xMap c := (Prod.ext_iff.mp hu).1
          change a ⬝ᵥ xMap u.1 ≠ 0; rw [hx]; exact hne) (ae_iff.mp ha))
      have h0 := hval 0
      have h1 := hval 1
      simp only [xMap, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h0 h1
      ext i; fin_cases i <;> simp <;> linarith
    refine ⟨hbox,
      fun j hj ↦ by fin_cases j <;> [simp at hj; simpa [W] using hvar],
      fun k hk ↦ by fin_cases k <;> [simp at hk; simpa [W] using hvar],
      hfull, hfull⟩
  have hC2 : ConditionC2 B G θ₀ := by
    rw [conditionC2_iff]
    refine ⟨isCompact_univ_pi fun _ ↦ isCompact_Icc, isCompact_univ_pi fun _ ↦ isCompact_Icc,
      ?_, ?_⟩
    · rw [interior_pi_set Set.finite_univ]
      intro i _; rw [interior_Icc]; simp only [θ₀, β₀, paramBeta_mkParam, Set.mem_Ioo]
      fin_cases i <;> norm_num
    · rw [interior_pi_set Set.finite_univ]
      intro j _; rw [interior_Icc]; simp only [θ₀, β₀, paramGamma_mkParam, Set.mem_Ioo]
      fin_cases j <;> norm_num
  have hnotKL : ¬ IsKLIdentifiableOn (paramBox B G)
      (fun θ ↦ ∫ ω, obsLogLikKernel (W ω) θ ∂μ) θ₀ := by
    refine not_isKLIdentifiableOn_of_shared_covariates
      (interior_subset (mem_interior_paramBox_of_conditionC2 hC2)) ?_ ?_ hW
      (Filter.Eventually.of_forall fun _ ↦ rfl) (fun _ _ ↦ Integrable.of_finite)
    · rw [mem_paramBox_iff, paramBeta_mkParam, paramGamma_mkParam]
      have hmem : -β₀ ∈ B := fun i _ ↦ by
        simp only [Pi.neg_apply, β₀, Set.mem_Icc]; fin_cases i <;> norm_num
      exact ⟨hmem, hmem⟩
    · intro h0
      have := congrFun h0 1
      simp [β₀] at this
  exact ⟨Ω, inferInstance, μ, inferInstance, W, B, G, θ₀, hθ₀_ne, hβ_ne, hγ_ne, hW,
    fun _ ↦ rfl, hint1, hC1, hC2, hnotKL⟩

/-- **Sharpness witness (`C1 + C2` do not imply KL identifiability, intercept confounding at
$\theta_0 = 0$)**: even with independent full-rank compactly supported covariates $X, Z$ having
positive non-intercept variances and intercept entries $X_0 = Z_0 = 1$, `ConditionC1` and
`ConditionC2` on $[-2, 2]^4$ hold at $\theta_0 = 0$, yet KL identifiability fails because
`confoundedInterceptParam 1 1` lies in $[-2, 2]^4$ and produces the exact same observable law. -/
theorem exists_c1_c2_unidentifiable_zero_slopes :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (W : Ω → ObsTuple 2 2) (B : Set (Fin 2 → ℝ)) (G : Set (Fin 2 → ℝ)),
      IsZIBerObservationLaw μ W 0 ∧ (∀ ω, (W ω).2.1 0 = 1 ∧ (W ω).2.2 0 = 1) ∧
      ConditionC1 μ W ∧ ConditionC2 B G 0 ∧
      ¬ IsKLIdentifiableOn (paramBox B G) (fun θ ↦ ∫ ω, obsLogLikKernel (W ω) θ ∂μ) 0 := by
  let Cov := Fin 2 × Fin 2
  let xMap : Cov → Fin 2 → ℝ := fun c ↦ (![![1, -1], ![1, 1]] : Fin 2 → Fin 2 → ℝ) c.1
  let zMap : Cov → Fin 2 → ℝ := fun c ↦ (![![1, -1], ![1, 1]] : Fin 2 → Fin 2 → ℝ) c.2
  let Ω := Cov × Bool
  let μ : Measure Ω := (ziberFiniteJointPMF (0 : ParamSpace 2 2) xMap zMap).toMeasure
  let W : Ω → ObsTuple 2 2 := fun u ↦ (if u.2 then (1 : ℝ) else 0, xMap u.1, zMap u.1)
  let B : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-2) 2
  let G : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-2) 2
  have hW : IsZIBerObservationLaw μ W 0 := ziberFiniteJointPMF_law 0 xMap zMap
  have hint1 : ∀ ω : Ω, (W ω).2.1 0 = 1 ∧ (W ω).2.2 0 = 1 := fun ⟨⟨c1, c2⟩, _⟩ ↦
    ⟨by fin_cases c1 <;> rfl, by fin_cases c2 <;> rfl⟩
  have hC1 : ConditionC1 μ W := by
    rw [conditionC1_iff]
    have hbox : ∃ (F : Set (Fin 2 → ℝ)) (Gcov : Set (Fin 2 → ℝ)),
        IsCompact F ∧ IsCompact Gcov ∧ ∀ᵐ u ∂μ, (W u).2.1 ∈ F ∧ (W u).2.2 ∈ Gcov := by
      refine ⟨Set.pi Set.univ fun _ ↦ Set.Icc (-1) 1, Set.pi Set.univ fun _ ↦ Set.Icc (-1) 1,
        isCompact_univ_pi fun _ ↦ isCompact_Icc, isCompact_univ_pi fun _ ↦ isCompact_Icc,
        Filter.Eventually.of_forall fun ⟨⟨c1, c2⟩, _⟩ ↦ ?_⟩
      exact ⟨fun i _ ↦ by fin_cases c1 <;> fin_cases i <;> norm_num [W, xMap],
        fun j _ ↦ by fin_cases c2 <;> fin_cases j <;> norm_num [W, zMap]⟩
    refine ⟨hbox,
      fun j hj ↦ by
        fin_cases j
        · simp at hj
        · have hmean : ∫ u : Ω, xMap u.1 1 ∂μ = 0 := by
            dsimp only [μ, Ω]
            rw [integral_ziberFiniteJointPMF_fst (0 : ParamSpace 2 2) xMap zMap (fun c ↦ xMap c 1)]
            simp [Cov, xMap, Fintype.sum_prod_type, Fin.sum_univ_two]
          have hvar1 : 0 < variance (fun u : Ω ↦ xMap u.1 1) μ := by
            rw [ProbabilityTheory.variance_eq_integral (measurable_of_finite _).aemeasurable, hmean]
            have hsq : ∫ u : Ω, (xMap u.1 1 - 0) ^ 2 ∂μ = 1 := by
              dsimp only [μ, Ω]
              rw [integral_ziberFiniteJointPMF_fst (0 : ParamSpace 2 2) xMap zMap
                (fun c ↦ (xMap c 1 - 0) ^ 2)]
              simp [Cov, xMap, Fintype.sum_prod_type, Fin.sum_univ_two]; ring
            rw [hsq]; norm_num
          simpa [W] using hvar1,
      fun k hk ↦ by
        fin_cases k
        · simp at hk
        · have hmean : ∫ u : Ω, zMap u.1 1 ∂μ = 0 := by
            dsimp only [μ, Ω]
            rw [integral_ziberFiniteJointPMF_fst (0 : ParamSpace 2 2) xMap zMap (fun c ↦ zMap c 1)]
            simp [Cov, zMap, Fintype.sum_prod_type, Fin.sum_univ_two]
          have hvar2 : 0 < variance (fun u : Ω ↦ zMap u.1 1) μ := by
            rw [ProbabilityTheory.variance_eq_integral (measurable_of_finite _).aemeasurable, hmean]
            have hsq : ∫ u : Ω, (zMap u.1 1 - 0) ^ 2 ∂μ = 1 := by
              dsimp only [μ, Ω]
              rw [integral_ziberFiniteJointPMF_fst (0 : ParamSpace 2 2) xMap zMap
                (fun c ↦ (zMap c 1 - 0) ^ 2)]
              simp [Cov, zMap, Fintype.sum_prod_type, Fin.sum_univ_two]; ring
            rw [hsq]; norm_num
          simpa [W] using hvar2,
      fun a ha ↦ by
        have hval : ∀ i : Fin 2, a ⬝ᵥ xMap (i, 0) = 0 := fun i ↦ by
          by_contra hne
          exact ziberFiniteJointPMF_atom_pos (0 : ParamSpace 2 2) xMap zMap (i, 0)
            (measure_mono_null (fun u hu ↦ by
              have hx : xMap u.1 = xMap (i, 0) := (Prod.ext_iff.mp hu).1
              change a ⬝ᵥ xMap u.1 ≠ 0; rw [hx]; exact hne) (ae_iff.mp ha))
        have h0 := hval 0
        have h1 := hval 1
        simp only [xMap, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one] at h0 h1
        ext i; fin_cases i <;> simp <;> linarith,
      fun b hb ↦ by
        have hval : ∀ j : Fin 2, b ⬝ᵥ zMap (0, j) = 0 := fun j ↦ by
          by_contra hne
          exact ziberFiniteJointPMF_atom_pos (0 : ParamSpace 2 2) xMap zMap (0, j)
            (measure_mono_null (fun u hu ↦ by
              have hz : zMap u.1 = zMap (0, j) := (Prod.ext_iff.mp hu).2
              change b ⬝ᵥ zMap u.1 ≠ 0; rw [hz]; exact hne) (ae_iff.mp hb))
        have h0 := hval 0
        have h1 := hval 1
        simp only [zMap, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one] at h0 h1
        ext j; fin_cases j <;> simp <;> linarith⟩
  have hC2 : ConditionC2 B G 0 := by
    rw [conditionC2_iff]
    refine ⟨isCompact_univ_pi fun _ ↦ isCompact_Icc, isCompact_univ_pi fun _ ↦ isCompact_Icc,
      ?_, ?_⟩
    · rw [interior_pi_set Set.finite_univ]
      intro i _; rw [interior_Icc]; simp only [paramBeta_zero, Pi.zero_apply, Set.mem_Ioo]
      norm_num
    · rw [interior_pi_set Set.finite_univ]
      intro j _; rw [interior_Icc]; simp only [paramGamma_zero, Pi.zero_apply, Set.mem_Ioo]
      norm_num
  have hnotKL : ¬ IsKLIdentifiableOn (paramBox B G)
      (fun θ ↦ ∫ ω, obsLogLikKernel (W ω) θ ∂μ) 0 := by
    refine not_isKLIdentifiableOn_of_zero_param_intercept
      (interior_subset (mem_interior_paramBox_of_conditionC2 hC2)) ?_ hW
      (Filter.Eventually.of_forall hint1) (fun _ _ ↦ Integrable.of_finite)
    rw [mem_paramBox_iff, confoundedInterceptParam_def, paramBeta_mkParam, paramGamma_mkParam]
    have hlog3_le : Real.log 3 ≤ 2 :=
      (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith [Real.add_one_le_exp (2 : ℝ)])
    have hlog2_le : Real.log 2 ≤ 2 :=
      (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith [Real.add_one_le_exp (2 : ℝ)])
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨fun i _ ↦ ?_, fun j _ ↦ ?_⟩
    · fin_cases i <;> simp; constructor <;> linarith
    · fin_cases j <;> simp; constructor <;> linarith
  exact ⟨Ω, inferInstance, μ, inferInstance, W, B, G, hW, hint1, hC1, hC2, hnotKL⟩

end Papers.arxiv_2502_16574
