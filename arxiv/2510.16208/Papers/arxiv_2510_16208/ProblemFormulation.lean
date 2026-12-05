module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunmook Choi, Yahya Sattar, Yassir Jedra,
   Maryam Fazel, Sarah Dean, "Explore-then-Commit for Nonstationary Linear Bandits with Latent
   Dynamics", arXiv:2510.16208 (v1), https://arxiv.org/abs/2510.16208. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Martingale.SelfNormalized
public import Papers.arxiv_2510_16208.Defs

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Probability.Independence.Integration

/-!
# Problem Formulation, Regret Benchmark, and Estimation Identities

Foundational structural identities, open-loop benchmarks, and operator-norm/resolvent bounds of
Sunmook Choi, Yahya Sattar, Yassir Jedra, Maryam Fazel, and Sarah Dean, *Explore-then-Commit for
Nonstationary Linear Bandits with Latent Dynamics* (`arXiv:2510.16208v1`) under standard Lean
axioms: latent-state unrolling and reward covariate expansion, block-Toeplitz symmetrization and
Proposition 1, hypercube vertex optimality (Proposition 2), exploration and commit-phase expected
rewards, OLS normal-equation optimality and Frobenius vectorization, and the finite Gelfand
stability factor and Gram resolvent bounds (Lemma 2, Corollaries 1–2, Proposition 7).

## Main declarations

* `Papers.arxiv_2510_16208.latentState_eq_add_sum`,
  `Papers.arxiv_2510_16208.latentState_eq_lag_add_sum`,
  `Papers.arxiv_2510_16208.banditReward_eq_markov_add_noise`
* `Papers.arxiv_2510_16208.quadForm_blockToeplitzM_eq_half_symmToeplitzS`,
  `Papers.arxiv_2510_16208.cumulativeReward_zero_init_eq`,
  `Papers.arxiv_2510_16208.expected_cumulativeReward_eq_half_quadForm`,
  `Papers.arxiv_2510_16208.half_lambdaMax_le_sSup_openLoop`
* `Papers.arxiv_2510_16208.exists_mem_vertexSet_quadForm_ge`,
  `Papers.arxiv_2510_16208.exists_mem_vertexSet_isMaxOn_hypercubeSet`,
  `Papers.arxiv_2510_16208.sSup_quadForm_hypercubeSet_eq_vertexSet`
* `Papers.arxiv_2510_16208.expected_exploration_cumulativeReward_eq_zero`,
  `Papers.arxiv_2510_16208.sum_commit_banditReward_eq`,
  `Papers.arxiv_2510_16208.expected_commit_cumulativeReward_eq_half_quadForm`
* `Papers.arxiv_2510_16208.leastSquaresEst_le_leastSquaresObj`,
  `Papers.arxiv_2510_16208.vecMarkov_leastSquaresEst_sub_eq`,
  `Papers.arxiv_2510_16208.frobeniusNorm_sub_eq_norm_vecMarkov_sub`
* `Papers.arxiv_2510_16208.isSchurStable_iff_realSpectralRadius_lt_one`,
  `Papers.arxiv_2510_16208.bddAbove_phiGelfand_set`,
  `Papers.arxiv_2510_16208.norm_pow_le_phiGelfand_mul_pow`,
  `Papers.arxiv_2510_16208.gramUtil_inv_loewner_bounds`,
  `Papers.arxiv_2510_16208.norm_gramUtil_inv_sqrt_mulVec_le`

## Source correspondence

* `main.tex` (`arXiv:2510.16208v1`): `\label{eqn:exp-cumul-reward}`,
  Propositions 1–2,
  `\label{eqn:estimation_error_form}`.
* `supplement.tex`: `\label{supp:subsec:pf-of-prop2}`, Lemma 2,
  Corollaries 1–2,
  Proposition 7, and Section 3 (lines 641–667).

## Formalization Notes

None in this module.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Kronecker Matrix Matrix.Norms.L2Operator MatrixOrder NNReal ENNReal
  Topology

namespace Papers.arxiv_2510_16208

/-! ### 1. Latent State Unrolling and Reward Covariate Expansion -/

private lemma mulVec_sum {ι κ γ : Type*} [Fintype κ] (M : Matrix ι κ ℝ) (s : Finset γ)
    (f : γ → κ → ℝ) : M.mulVec (∑ c ∈ s, f c) = ∑ c ∈ s, M.mulVec (f c) := by
  ext i; simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]; exact sum_comm

private lemma dotProduct_sum_right {ι γ : Type*} [Fintype ι] (v : ι → ℝ) (s : Finset γ)
    (f : γ → ι → ℝ) : dotProduct v (∑ c ∈ s, f c) = ∑ c ∈ s, dotProduct v (f c) := by
  simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]; exact Finset.sum_comm

section Unrolling
variable {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
  (C : Matrix (Fin p) (Fin n) ℝ)

/-- Exact unrolling of `x_{t+1} = A x_t + B u_t + w_t` from initial state `x₀` at round `t`. -/
theorem latentState_eq_add_sum (x₀ : Fin n → ℝ) (u : ℕ → Fin p → ℝ) (w : ℕ → Fin n → ℝ) (t : ℕ) :
    latentState A B x₀ u w t =
      (A ^ t).mulVec x₀ + ∑ i ∈ range t, (A ^ (t - 1 - i)).mulVec (B.mulVec (u i) + w i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [latentState_succ, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ', mulVec_sum,
      Finset.sum_range_succ]
    have hsum : (∑ i ∈ range t, A.mulVec ((A ^ (t - 1 - i)).mulVec (B.mulVec (u i) + w i))) =
        ∑ i ∈ range t, (A ^ (t + 1 - 1 - i)).mulVec (B.mulVec (u i) + w i) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [Finset.mem_range] at hi
        rw [Matrix.mulVec_mulVec, show t + 1 - 1 - i = (t - 1 - i) + 1 by omega, pow_succ']
    rw [hsum]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mulVec]; abel

/-- Unrolled latent state trajectory starting from `x₀ = 0`. -/
theorem latentState_zero_init_eq_sum (u : ℕ → Fin p → ℝ) (w : ℕ → Fin n → ℝ) (t : ℕ) :
    latentState A B 0 u w t = ∑ i ∈ range t, (A ^ (t - 1 - i)).mulVec (B.mulVec (u i) + w i) := by
  simp [latentState_eq_add_sum]

/-- Lag-`L` unrolling of `latentState` from `x_{t - L}` and the `L` most recent inputs/noises. -/
theorem latentState_eq_lag_add_sum (x₀ : Fin n → ℝ) (u : ℕ → Fin p → ℝ) (w : ℕ → Fin n → ℝ)
    {L t : ℕ} (hLt : L ≤ t) :
    latentState A B x₀ u w t = (A ^ L).mulVec (latentState A B x₀ u w (t - L)) +
      ∑ i ∈ range L, (A ^ i).mulVec (B.mulVec (u (t - 1 - i)) + w (t - 1 - i)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [ih (Nat.le_of_succ_le hLt), show t - L = (t - (L + 1)) + 1 by omega, latentState_succ,
      add_assoc (A.mulVec _), Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ,
      show t - (L + 1) = t - 1 - L by omega, Finset.sum_range_succ]; abel

private lemma mulVec_step_split (k : ℕ) (u₀ u₁ : Fin p → ℝ) (w₁ : Fin n → ℝ) :
    dotProduct u₀ (C.mulVec ((A ^ k).mulVec (B.mulVec u₁ + w₁))) =
      dotProduct u₀ ((markovBlock A B C k).mulVec u₁) +
        dotProduct u₀ ((C * (A ^ k)).mulVec w₁) := by
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← markovBlock_def, dotProduct_add]

/-- Regression decomposition of `banditReward` (`L ≤ t`) into Markov inner product plus noise. -/
theorem banditReward_eq_markov_add_noise (x₀ : Fin n → ℝ) (L : ℕ) (u : ℕ → Fin p → ℝ)
    (w : ℕ → Fin n → ℝ) (z : ℕ → ℝ) {t : ℕ} (hLt : L ≤ t) :
    banditReward A B C x₀ u w z t =
      dotProduct (vecMarkov (markovParamMatrix A B C L)) (covariateVec L u t) +
        effectiveNoise A B C L x₀ u w z t := by
  rw [banditReward_def, latentState_eq_lag_add_sum A B x₀ u w hLt, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, mulVec_sum, dotProduct_add, dotProduct_sum_right,
    Finset.sum_congr rfl fun i _ ↦ mulVec_step_split A B C i _ _ _, Finset.sum_add_distrib]
  have hcov : dotProduct (vecMarkov (markovParamMatrix A B C L)) (covariateVec L u t) =
      ∑ i ∈ range L, dotProduct (u t) ((markovBlock A B C i).mulVec (u (t - 1 - i))) := by
    simp only [dotProduct, Fintype.sum_prod_type, vecMarkov_apply, markovParamMatrix_apply,
      covariateVec_apply, Matrix.mulVec, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hnoise : dotProduct (u t) ((noiseRowF A C L).mulVec (pastWindowVec L w t)) =
      ∑ i ∈ range L, dotProduct (u t) ((C * (A ^ i)).mulVec (w (t - 1 - i))) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, noiseRowF_apply,
      pastWindowVec_apply, ← Fin.sum_univ_eq_sum_range]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Finset.mul_sum]
  rw [← hcov, ← hnoise, effectiveNoise_def]; ring

/-! ### 2. Block-Toeplitz Symmetrization and Open-Loop Regret Benchmark -/

/-- Symmetrization identity `vᵀ M v = (1 / 2) vᵀ S v` for `symmToeplitzS A B C N`. -/
theorem quadForm_blockToeplitzM_eq_half_symmToeplitzS (N : ℕ) (v : Fin N × Fin p → ℝ) :
    quadForm (blockToeplitzM A B C N) v = (1 / 2 : ℝ) * quadForm (symmToeplitzS A B C N) v := by
  rw [symmToeplitzS_def, quadForm_add_left, quadForm_transpose]; ring

private lemma sum_range_markovBlock_eq_quadForm_blockToeplitzM (N : ℕ) (v : ℕ → Fin p → ℝ) :
    (∑ r ∈ range N, ∑ q ∈ range r,
        dotProduct (v r) ((markovBlock A B C (r - 1 - q)).mulVec (v q))) =
      quadForm (blockToeplitzM A B C N) (fun ia ↦ v (N - 1 - ia.1.1) ia.2) := by
  rw [quadForm_eq_sum]; simp only [Fintype.sum_prod_type, blockToeplitzM_apply]
  have hinner : (∑ i : Fin N, ∑ a : Fin p, ∑ j : Fin N, ∑ b : Fin p, v (N - 1 - i.1) a *
        (if (i : ℕ) < (j : ℕ) then markovBlock A B C ((j : ℕ) - (i : ℕ) - 1) a b else 0) *
          v (N - 1 - j.1) b) = ∑ i : Fin N, ∑ j : Fin N, if (i : ℕ) < (j : ℕ) then
        dotProduct (v (N - 1 - i.1))
          ((markovBlock A B C ((j : ℕ) - (i : ℕ) - 1)).mulVec (v (N - 1 - j.1))) else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      split_ifs <;> simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  rw [hinner, ← Equiv.sum_comp Fin.revPerm]
  have hrev : (∑ r : Fin N, ∑ j : Fin N, if (Fin.revPerm r : ℕ) < (j : ℕ) then
        dotProduct (v (N - 1 - (Fin.revPerm r : ℕ)))
          ((markovBlock A B C ((j : ℕ) - (Fin.revPerm r : ℕ) - 1)).mulVec (v (N - 1 - j.1)))
        else 0) = ∑ r : Fin N, ∑ q : Fin N, if (q : ℕ) < (r : ℕ) then
        dotProduct (v r.1) ((markovBlock A B C (r.1 - 1 - q.1)).mulVec (v q.1)) else 0 :=
    Finset.sum_congr rfl fun r _ ↦ by
      rw [← Equiv.sum_comp Fin.revPerm]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [Fin.revPerm_apply, Fin.val_rev,
        show (N - (r.1 + 1) < N - (q.1 + 1)) ↔ q.1 < r.1 by omega]
      split_ifs with hqr
      · rw [show N - 1 - (N - (r.1 + 1)) = r.1 by omega,
          show N - 1 - (N - (q.1 + 1)) = q.1 by omega,
          show N - (q.1 + 1) - (N - (r.1 + 1)) - 1 = r.1 - 1 - q.1 by omega]
      · rfl
  rw [hrev, ← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.sum_filter]
  exact (Finset.sum_bij (fun q _ ↦ q.1) (fun _ hq ↦ by simpa using hq) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans r.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
    (fun _ _ ↦ rfl)).symm

private lemma banditReward_zero_init_eq (u : ℕ → Fin p → ℝ) (w : ℕ → Fin n → ℝ) (z : ℕ → ℝ)
    (t : ℕ) : banditReward A B C 0 u w z t =
      (∑ i ∈ range t, dotProduct (u t) ((markovBlock A B C (t - 1 - i)).mulVec (u i))) +
        ((∑ i ∈ range t, dotProduct (u t) ((C * (A ^ (t - 1 - i))).mulVec (w i))) + z t) := by
  rw [banditReward_def, latentState_zero_init_eq_sum, mulVec_sum, dotProduct_sum_right,
    ← add_assoc, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mulVec_step_split A B C _ _ _ _

/-- Deterministic pathwise decomposition of `cumulativeReward` from initial state `x₀ = 0`. -/
theorem cumulativeReward_zero_init_eq (u : ℕ → Fin p → ℝ) (w : ℕ → Fin n → ℝ) (z : ℕ → ℝ)
    (T : ℕ) : cumulativeReward A B C 0 u w z T =
      (1 / 2 : ℝ) * quadForm (symmToeplitzS A B C (T + 1)) (stackActions T u) +
        ∑ t ∈ range (T + 1),
          ((∑ i ∈ range t, dotProduct (u t) ((C * (A ^ (t - 1 - i))).mulVec (w i))) + z t) := by
  rw [cumulativeReward_def, Finset.sum_congr rfl fun t _ ↦ banditReward_zero_init_eq A B C u w z t,
    Finset.sum_add_distrib, sum_range_markovBlock_eq_quadForm_blockToeplitzM A B C (T + 1) u,
    show (fun ia : Fin (T + 1) × Fin p ↦ u (T + 1 - 1 - ia.1.1) ia.2) = stackActions T u by
      ext ⟨i, a⟩; simp,
    quadForm_blockToeplitzM_eq_half_symmToeplitzS]

end Unrolling

/-- Symmetrization identity `vᵀ M̂ v = (1 / 2) vᵀ Ŝ v` for `estSymmToeplitzS Ghat N`. -/
theorem quadForm_estToeplitzM_eq_half_estSymmToeplitzS {p L : ℕ}
    (Ghat : Matrix (Fin p) (Fin L × Fin p) ℝ) (N : ℕ) (v : Fin N × Fin p → ℝ) :
    quadForm (estToeplitzM Ghat N) v = (1 / 2 : ℝ) * quadForm (estSymmToeplitzS Ghat N) v := by
  rw [estSymmToeplitzS_def, quadForm_add_left, quadForm_transpose]; ring

private lemma integrable_and_integral_add_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ ∧ ∫ ω, f ω ∂μ = 0) (hg : Integrable g μ ∧ ∫ ω, g ω ∂μ = 0) :
    Integrable (fun ω ↦ f ω + g ω) μ ∧ ∫ ω, (f ω + g ω) ∂μ = 0 :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2, add_zero]⟩

private lemma integral_const_add_eq_of_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (c : ℝ) {f : Ω → ℝ} (hf : Integrable f μ ∧ ∫ ω, f ω ∂μ = 0) :
    ∫ ω, (c + f ω) ∂μ = c := by
  rw [integral_add (integrable_const c) hf.1, integral_const, probReal_univ, one_smul, hf.2,
    add_zero]

private lemma integrable_and_integral_sum_eq_zero {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ ∧ ∫ ω, f i ω ∂μ = 0) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧ ∫ ω, (∑ i ∈ s, f i ω) ∂μ = 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [show (fun ω ↦ ∑ i ∈ Finset.cons a s ha, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω from
      funext fun _ ↦ Finset.sum_cons _]
    exact integrable_and_integral_add_eq_zero (hf a (Finset.mem_cons_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integrable_and_integral_dotProduct_mulVec_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d q : ℕ} (v : Fin q → ℝ) (M : Matrix (Fin q) (Fin d) ℝ) {ξ : Ω → Fin d → ℝ}
    (hξ : ∀ j : Fin d, Integrable (fun ω ↦ ξ ω j) μ ∧ ∫ ω, ξ ω j ∂μ = 0) :
    Integrable (fun ω ↦ dotProduct v (M.mulVec (ξ ω))) μ ∧
      ∫ ω, dotProduct v (M.mulVec (ξ ω)) ∂μ = 0 := by
  rw [show (fun ω ↦ dotProduct v (M.mulVec (ξ ω))) =
      fun ω ↦ ∑ a : Fin q, ∑ j : Fin d, (v a * M a j) * ξ ω j by
    ext ω; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]]
  exact integrable_and_integral_sum_eq_zero Finset.univ fun a _ ↦
    integrable_and_integral_sum_eq_zero Finset.univ fun j _ ↦
      ⟨((hξ j).1).const_mul _, by rw [integral_const_mul, (hξ j).2, mul_zero]⟩

/-- Expected cumulative reward of any deterministic open-loop action sequence `u` from `x₀ = 0`
under zero-mean integrable noises equals `(1 / 2) * quadForm S (stackActions T u)`. -/
theorem expected_cumulativeReward_eq_half_quadForm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (u : ℕ → Fin p → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (z : ℕ → Ω → ℝ) (T : ℕ)
    (hw : ∀ i < T, ∀ j : Fin n, Integrable (fun ω ↦ w i ω j) μ ∧ ∫ ω, w i ω j ∂μ = 0)
    (hz : ∀ t ≤ T, Integrable (z t) μ ∧ ∫ ω, z t ω ∂μ = 0) :
    ∫ ω, cumulativeReward A B C 0 u (fun t ↦ w t ω) (fun t ↦ z t ω) T ∂μ =
      (1 / 2 : ℝ) * quadForm (symmToeplitzS A B C (T + 1)) (stackActions T u) := by
  simp_rw [cumulativeReward_zero_init_eq]
  exact integral_const_add_eq_of_zero _
    (integrable_and_integral_sum_eq_zero (range (T + 1)) fun t ht ↦
      integrable_and_integral_add_eq_zero
        (integrable_and_integral_sum_eq_zero (range t) fun i hi ↦
          integrable_and_integral_dotProduct_mulVec_eq_zero (u t) (C * (A ^ (t - 1 - i)))
            (hw i (by rw [Finset.mem_range] at hi ht; omega)))
        (hz t (by rw [Finset.mem_range] at ht; omega)))

/-- The hypercube `hypercubeSet ι = [-1, 1]^ι` is compact for any index type `ι`. -/
theorem isCompact_hypercubeSet {ι : Type*} : IsCompact (hypercubeSet ι) := by
  rw [show hypercubeSet ι = Set.pi Set.univ (fun _ : ι ↦ Set.Icc (-1 : ℝ) 1) by
    ext x; simp only [mem_hypercubeSet_iff, Set.mem_univ_pi, Set.mem_Icc]]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- The hypercube `hypercubeSet ι` is nonempty (`0 ∈ hypercubeSet ι`). -/
theorem hypercubeSet_nonempty (ι : Type*) : (hypercubeSet ι).Nonempty :=
  ⟨0, mem_hypercubeSet_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩⟩

/-- Continuity of `quadForm M` on `ι → ℝ` for finite `ι`. -/
theorem continuous_quadForm {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) : Continuous (quadForm M) :=
  (show quadForm M = fun x ↦ ∑ i, ∑ j, x i * M i j * x j from funext (quadForm_eq_sum M)) ▸
    by fun_prop

/-- Attainment of an optimal stacked open-loop vector on `hypercubeSet (Fin (T + 1) × Fin p)`. -/
theorem exists_isMaxOn_openLoop_hypercubeSet {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (T : ℕ) :
    ∃ vStar ∈ hypercubeSet (Fin (T + 1) × Fin p),
      IsMaxOn (fun v ↦ (1 / 2 : ℝ) * quadForm (symmToeplitzS A B C (T + 1)) v)
        (hypercubeSet (Fin (T + 1) × Fin p)) vStar :=
  isCompact_hypercubeSet.exists_isMaxOn (hypercubeSet_nonempty _)
    ((continuous_const.mul (continuous_quadForm _)).continuousOn)

/-- Attainment of an optimal open-loop trajectory `uStar` in `hypercubeActions p` on `0..T`. -/
theorem exists_optimal_openLoop_actions {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (T : ℕ) :
    ∃ uStar : ℕ → Fin p → ℝ, (∀ t ≤ T, uStar t ∈ hypercubeActions p) ∧
      ∀ u : ℕ → Fin p → ℝ, (∀ t ≤ T, u t ∈ hypercubeActions p) →
        (1 / 2 : ℝ) * quadForm (symmToeplitzS A B C (T + 1)) (stackActions T u) ≤
          (1 / 2 : ℝ) * quadForm (symmToeplitzS A B C (T + 1)) (stackActions T uStar) := by
  obtain ⟨vStar, hvStar, hmax⟩ := exists_isMaxOn_openLoop_hypercubeSet A B C T
  refine ⟨fun t a ↦ if ht : t ≤ T then vStar (⟨T - t, by omega⟩, a) else 0,
    fun t ht ↦ mem_hypercubeSet_iff.mpr fun a ↦ by
      simp only [ht, ↓reduceDIte]; exact (mem_hypercubeSet_iff.mp hvStar) (⟨T - t, by omega⟩, a),
    fun u hu ↦ ?_⟩
  rw [show stackActions T (fun t a ↦ if ht : t ≤ T then vStar (⟨T - t, by omega⟩, a) else 0) =
      vStar by
    ext ⟨i, a⟩; simp only [stackActions_apply, Nat.sub_le T i.1, ↓reduceDIte]
    rw [show (⟨T - (T - i.1), by omega⟩ : Fin (T + 1)) = i by ext; dsimp; omega]]
  exact hmax (mem_hypercubeSet_iff.mpr fun ⟨i, a⟩ ↦ by
    rw [stackActions_apply]; exact (mem_hypercubeSet_iff.mp (hu (T - i.1) (Nat.sub_le T i.1))) a)

/-- Spectral lower bound `(1 / 2) * lambdaMax S ≤ sSup` for optimal open-loop cumulative reward. -/
theorem half_lambdaMax_le_sSup_openLoop {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (T : ℕ) (hp : 1 ≤ p) :
    (1 / 2 : ℝ) * (symmToeplitzS A B C (T + 1)).lambdaMax ≤
      sSup ((fun v ↦ (1 / 2 : ℝ) * quadForm (symmToeplitzS A B C (T + 1)) v) ''
        hypercubeSet (Fin (T + 1) × Fin p)) := by
  let ι := Fin (T + 1) × Fin p
  have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  let S := symmToeplitzS A B C (T + 1)
  have hH : S.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmToeplitzS A B C (T + 1))
  obtain ⟨k, hk⟩ := hH.exists_eigenvalues_eq_lambdaMax
  let e : EuclideanSpace ℝ ι := hH.eigenvectorBasis k
  let v : ι → ℝ := WithLp.ofLp e
  have hv_mem : v ∈ hypercubeSet ι := mem_hypercubeSet_iff.mpr fun ia ↦ abs_le.mp <| by
    have h1 := PiLp.norm_apply_le e ia
    rwa [Real.norm_eq_abs, hH.eigenvectorBasis.norm_eq_one k] at h1
  have hv_norm : dotProduct v v = 1 := by
    have hi := inner_self_eq_norm_sq_to_K (𝕜 := ℝ) e
    rw [EuclideanSpace.inner_eq_star_dotProduct, hH.eigenvectorBasis.norm_eq_one k] at hi
    simpa only [one_pow, RCLike.ofReal_real_eq_id, id_eq, star_trivial] using hi
  have heig : S.mulVec v = hH.eigenvalues k • v := by
    simpa only [RCLike.real_smul_eq_coe_smul] using hH.mulVec_eigenvectorBasis k
  refine le_csSup ((isCompact_hypercubeSet.image
    (continuous_const.mul (continuous_quadForm S))).bddAbove) ⟨v, hv_mem, ?_⟩
  dsimp only; rw [quadForm_def, heig, dotProduct_smul, smul_eq_mul, hv_norm, mul_one, hk]

/-! ### 3. Vertex Optimality on the Hypercube -/

private lemma quadForm_add_right_of_isSymm {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hSymm : M.IsSymm) (u d : ι → ℝ) :
    quadForm M (u + d) = quadForm M u + 2 * dotProduct d (M.mulVec u) + quadForm M d := by
  simp only [quadForm_def, Matrix.mulVec_add, dotProduct_add, add_dotProduct]
  have hcross : dotProduct u (M.mulVec d) = dotProduct d (M.mulVec u) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSymm.eq, dotProduct_comm]
  linarith

private lemma quadForm_update_le_endpoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hSymm : M.IsSymm) (hDiag : ∀ i, 0 ≤ M i i)
    {x : ι → ℝ} (k : ι) (hxk : -1 ≤ x k ∧ x k ≤ 1) :
    ∃ ε : ℝ, (ε = -1 ∨ ε = 1) ∧ quadForm M x ≤ quadForm M (Function.update x k ε) := by
  let u : ι → ℝ := Function.update x k 0
  have hdecomp : ∀ t : ℝ, quadForm M (Function.update x k t) =
      quadForm M u + 2 * t * (M.mulVec u k) + t ^ 2 * M k k := fun t ↦ by
    rw [show Function.update x k t = u + t • Pi.single k (1 : ℝ) by
        ext i; by_cases hik : i = k <;> simp [u, hik],
      quadForm_add_right_of_isSymm hSymm,
      show quadForm M (t • Pi.single k (1 : ℝ)) = t ^ 2 * M k k by
        rw [quadForm_eq_sum]; simp [Pi.single_apply]; ring,
      smul_dotProduct, dotProduct_comm (Pi.single k (1 : ℝ)), dotProduct_single, mul_one,
      smul_eq_mul]; ring
  let b : ℝ := M.mulVec u k
  let ε : ℝ := if 0 ≤ b then 1 else -1
  have hε : ε = -1 ∨ ε = 1 := by by_cases hb : 0 ≤ b <;> simp [ε, hb]
  have hquad_le : x k ^ 2 * M k k ≤ ε ^ 2 * M k k := by
    rw [show ε ^ 2 = 1 by rcases hε with h | h <;> simp [h], one_mul]
    exact mul_le_of_le_one_left (hDiag k) (by nlinarith [hxk.1, hxk.2])
  have hlin_le : 2 * x k * b ≤ 2 * ε * b := by
    by_cases hb : 0 ≤ b <;> simp only [ε, hb, ↓reduceIte] <;> nlinarith [hxk.1, hxk.2]
  have hx_eq : quadForm M x = quadForm M u + 2 * (x k) * b + (x k) ^ 2 * M k k := by
    simpa only [Function.update_eq_self] using hdecomp (x k)
  exact ⟨ε, hε, by rw [hx_eq, hdecomp ε]; dsimp [b]; linarith⟩

/-- Every `x ∈ hypercubeSet ι` is dominated under `quadForm M` by some vertex `s ∈ vertexSet ι`. -/
theorem exists_mem_vertexSet_quadForm_ge {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hSymm : M.IsSymm) (hDiag : ∀ i, 0 ≤ M i i) :
    ∀ x ∈ hypercubeSet ι, ∃ s ∈ vertexSet ι, quadForm M x ≤ quadForm M s := by
  classical
  intro x hx
  have hind : ∀ S : Finset ι, ∃ y : ι → ℝ, (∀ i : ι, -1 ≤ y i ∧ y i ≤ 1) ∧
      (∀ i ∈ S, y i = -1 ∨ y i = 1) ∧ quadForm M x ≤ quadForm M y := fun S ↦ by
    induction S using Finset.induction with
    | empty => exact ⟨x, mem_hypercubeSet_iff.mp hx, by simp, le_rfl⟩
    | insert k S hkS ih =>
      obtain ⟨y, hy_mem, hy_S, hy_le⟩ := ih
      obtain ⟨ε, hε, hstep⟩ := quadForm_update_le_endpoint hSymm hDiag k (hy_mem k)
      refine ⟨Function.update y k ε, fun i ↦ ?_, fun i hi ↦ ?_, hy_le.trans hstep⟩
      · by_cases hik : i = k
        · subst hik; rcases hε with h | h <;> simp [h]
        · simpa [hik] using hy_mem i
      · rcases Finset.mem_insert.mp hi with rfl | hiS
        · simpa using hε
        · simpa [show i ≠ k from fun h ↦ hkS (h ▸ hiS)] using hy_S i hiS
  obtain ⟨s, _, hs_univ, hs_le⟩ := hind Finset.univ
  exact ⟨s, mem_vertexSet_iff.mpr fun i ↦ hs_univ i (Finset.mem_univ i), hs_le⟩

/-- Attainment of the hypercube maximum of `quadForm M` at a vertex `s ∈ vertexSet ι`. -/
theorem exists_mem_vertexSet_isMaxOn_hypercubeSet {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hSymm : M.IsSymm) (hDiag : ∀ i, 0 ≤ M i i) :
    ∃ s ∈ vertexSet ι, ∀ x ∈ hypercubeSet ι, quadForm M x ≤ quadForm M s := by
  have hv_fin : (vertexSet ι).Finite :=
    (Set.Finite.pi fun _ : ι ↦ by simp :
      (Set.pi Set.univ fun _ : ι ↦ ({-1, 1} : Set ℝ)).Finite).subset
      fun s hs i _ ↦ (mem_vertexSet_iff.mp hs) i
  obtain ⟨s, hs_mem, hs_max_v⟩ := hv_fin.isCompact.exists_isMaxOn
    ⟨fun _ ↦ 1, mem_vertexSet_iff.mpr fun _ ↦ Or.inr rfl⟩ (continuous_quadForm M).continuousOn
  exact ⟨s, hs_mem, fun x hx ↦
    let ⟨s', hs'_mem, hs'_ge⟩ := exists_mem_vertexSet_quadForm_ge hSymm hDiag x hx
    hs'_ge.trans (hs_max_v hs'_mem)⟩

/-- Equality of hypercube and vertex suprema of `quadForm M` for symmetric nonnegative-diagonal
matrices `M`. -/
theorem sSup_quadForm_hypercubeSet_eq_vertexSet {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hSymm : M.IsSymm) (hDiag : ∀ i, 0 ≤ M i i) :
    sSup (quadForm M '' hypercubeSet ι) = sSup (quadForm M '' vertexSet ι) := by
  obtain ⟨s, hs_v, hs_max⟩ := exists_mem_vertexSet_isMaxOn_hypercubeSet hSymm hDiag
  have hs_h : s ∈ hypercubeSet ι := vertexSet_subset_hypercubeSet ι hs_v
  have hs_max_v : ∀ x ∈ vertexSet ι, quadForm M x ≤ quadForm M s :=
    fun x hx ↦ hs_max x (vertexSet_subset_hypercubeSet ι hx)
  have hH_eq : sSup (quadForm M '' hypercubeSet ι) = quadForm M s :=
    le_antisymm
      (csSup_le ⟨quadForm M s, ⟨s, hs_h, rfl⟩⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hs_max x hx))
      (le_csSup ⟨quadForm M s, by rintro _ ⟨x, hx, rfl⟩; exact hs_max x hx⟩ ⟨s, hs_h, rfl⟩)
  have hV_eq : sSup (quadForm M '' vertexSet ι) = quadForm M s :=
    le_antisymm
      (csSup_le ⟨quadForm M s, ⟨s, hs_v, rfl⟩⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hs_max_v x hx))
      (le_csSup ⟨quadForm M s, by rintro _ ⟨x, hx, rfl⟩; exact hs_max_v x hx⟩ ⟨s, hs_v, rfl⟩)
  exact hH_eq.trans hV_eq.symm

/-- Vertex reduction for the true symmetrized Toeplitz benchmark matrix `symmToeplitzS A B C N`. -/
theorem sSup_symmToeplitzS_hypercubeSet_eq_vertexSet {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ) :
    sSup (quadForm (symmToeplitzS A B C N) '' hypercubeSet (Fin N × Fin p)) =
      sSup (quadForm (symmToeplitzS A B C N) '' vertexSet (Fin N × Fin p)) :=
  sSup_quadForm_hypercubeSet_eq_vertexSet (isSymm_symmToeplitzS A B C N) fun _ ↦ by
    simp [symmToeplitzS_diag]

/-- Vertex reduction for the estimated symmetrized Toeplitz matrix `estSymmToeplitzS Ghat N`. -/
theorem sSup_estSymmToeplitzS_hypercubeSet_eq_vertexSet {p L : ℕ}
    (Ghat : Matrix (Fin p) (Fin L × Fin p) ℝ) (N : ℕ) :
    sSup (quadForm (estSymmToeplitzS Ghat N) '' hypercubeSet (Fin N × Fin p)) =
      sSup (quadForm (estSymmToeplitzS Ghat N) '' vertexSet (Fin N × Fin p)) :=
  sSup_quadForm_hypercubeSet_eq_vertexSet (isSymm_estSymmToeplitzS Ghat N) fun _ ↦ by
    simp [estSymmToeplitzS_diag]

/-! ### 4. Exploration and Commit-Phase Expected Reward -/

private lemma integrable_and_integral_dotProduct_mulVec_of_indepFun {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {q d : ℕ} {X : Ω → Fin q → ℝ} {Y : Ω → Fin d → ℝ}
    (hXY : IndepFun X Y μ)
    (hX : ∀ a : Fin q, Integrable (fun ω ↦ X ω a) μ ∧ ∫ ω, X ω a ∂μ = 0)
    (hY : ∀ j : Fin d, Integrable (fun ω ↦ Y ω j) μ ∧ ∫ ω, Y ω j ∂μ = 0)
    (M : Matrix (Fin q) (Fin d) ℝ) :
    Integrable (fun ω ↦ dotProduct (X ω) (M.mulVec (Y ω))) μ ∧
      ∫ ω, dotProduct (X ω) (M.mulVec (Y ω)) ∂μ = 0 := by
  rw [show (fun ω ↦ dotProduct (X ω) (M.mulVec (Y ω))) =
      fun ω ↦ ∑ a : Fin q, ∑ j : Fin d, M a j * (X ω a * Y ω j) by
    ext ω; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  refine integrable_and_integral_sum_eq_zero Finset.univ fun a _ ↦
    integrable_and_integral_sum_eq_zero Finset.univ fun j _ ↦ ?_
  have hij : (fun ω ↦ X ω a) ⟂ᵢ[μ] (fun ω ↦ Y ω j) :=
    hXY.comp (measurable_pi_apply a) (measurable_pi_apply j)
  refine ⟨(hij.integrable_mul (hX a).1 (hY j).1).const_mul _, ?_⟩
  rw [integral_const_mul, hij.integral_fun_mul_eq_mul_integral (hX a).1.aestronglyMeasurable
    (hY j).1.aestronglyMeasurable, (hX a).2, (hY j).2, mul_zero, mul_zero]

/-- Zero-mean integrability of `latentState` at round `K` from `x₀ = 0` under zero-mean inputs. -/
theorem expected_latentState_zero_init_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) (K : ℕ)
    (u : ℕ → Ω → Fin p → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (hu : ∀ i < K, ∀ a : Fin p, Integrable (fun ω ↦ u i ω a) μ ∧ ∫ ω, u i ω a ∂μ = 0)
    (hw : ∀ i < K, ∀ j : Fin n, Integrable (fun ω ↦ w i ω j) μ ∧ ∫ ω, w i ω j ∂μ = 0) :
    (∀ j : Fin n, Integrable (fun ω ↦ latentState A B 0 (fun s ↦ u s ω) (fun s ↦ w s ω) K j) μ) ∧
      ∀ j : Fin n, ∫ ω, latentState A B 0 (fun s ↦ u s ω) (fun s ↦ w s ω) K j ∂μ = 0 := by
  have hcoord : ∀ j : Fin n,
      Integrable (fun ω ↦ latentState A B 0 (fun s ↦ u s ω) (fun s ↦ w s ω) K j) μ ∧
        ∫ ω, latentState A B 0 (fun s ↦ u s ω) (fun s ↦ w s ω) K j ∂μ = 0 := fun j ↦ by
    rw [show (fun ω ↦ latentState A B 0 (fun s ↦ u s ω) (fun s ↦ w s ω) K j) =
        fun ω ↦ ∑ i ∈ range K,
          (dotProduct (Pi.single j (1 : ℝ)) (((A ^ (K - 1 - i)) * B).mulVec (u i ω)) +
            dotProduct (Pi.single j (1 : ℝ)) ((A ^ (K - 1 - i)).mulVec (w i ω))) by
      ext ω; simp [latentState_zero_init_eq_sum, Matrix.mulVec_add, Matrix.mulVec_mulVec]]
    exact integrable_and_integral_sum_eq_zero (range K) fun i hi ↦
      integrable_and_integral_add_eq_zero
        (integrable_and_integral_dotProduct_mulVec_eq_zero (Pi.single j 1)
          ((A ^ (K - 1 - i)) * B) (hu i (Finset.mem_range.mp hi)))
        (integrable_and_integral_dotProduct_mulVec_eq_zero (Pi.single j 1)
          (A ^ (K - 1 - i)) (hw i (Finset.mem_range.mp hi)))
  exact ⟨fun j ↦ (hcoord j).1, fun j ↦ (hcoord j).2⟩

/-- Zero expected exploration reward and post-exploration state `x_{H+1}` on `0..H`. -/
theorem expected_exploration_cumulativeReward_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (H : ℕ)
    (u : ℕ → Ω → Fin p → ℝ) (w : ℕ → Ω → Fin n → ℝ) (z : ℕ → Ω → ℝ)
    (hu_indep : iIndepFun (fun t : Fin (H + 1) ↦ u t.1) μ)
    (hu : ∀ t ≤ H, ∀ a : Fin p, Integrable (fun ω ↦ u t ω a) μ ∧ ∫ ω, u t ω a ∂μ = 0)
    (huw_indep :
      IndepFun (fun ω (t : Fin (H + 1)) ↦ u t.1 ω) (fun ω (t : Fin (H + 1)) ↦ w t.1 ω) μ)
    (hw : ∀ t ≤ H, ∀ j : Fin n, Integrable (fun ω ↦ w t ω j) μ ∧ ∫ ω, w t ω j ∂μ = 0)
    (hz : ∀ t ≤ H, Integrable (z t) μ ∧ ∫ ω, z t ω ∂μ = 0) :
    ∫ ω, cumulativeReward A B C 0 (fun t ↦ u t ω) (fun t ↦ w t ω) (fun t ↦ z t ω) H ∂μ = 0 ∧
      ∀ j : Fin n, ∫ ω, latentState A B 0 (fun t ↦ u t ω) (fun t ↦ w t ω) (H + 1) j ∂μ = 0 := by
  refine ⟨?_, (expected_latentState_zero_init_eq_zero A B (H + 1) u w
    (fun i hi ↦ hu i (by omega)) (fun i hi ↦ hw i (by omega))).2⟩
  simp_rw [cumulativeReward_def]
  refine (integrable_and_integral_sum_eq_zero (range (H + 1)) fun t ht ↦ ?_).2
  have htH : t ≤ H := by rw [Finset.mem_range] at ht; omega
  rw [show (fun ω ↦ banditReward A B C 0 (fun s ↦ u s ω) (fun s ↦ w s ω) (fun s ↦ z s ω) t) =
      fun ω ↦ (∑ i ∈ range t, dotProduct (u t ω) ((markovBlock A B C (t - 1 - i)).mulVec (u i ω))) +
        ((∑ i ∈ range t, dotProduct (u t ω) ((C * (A ^ (t - 1 - i))).mulVec (w i ω))) + z t ω) from
    funext fun _ ↦ banditReward_zero_init_eq A B C _ _ _ t]
  refine integrable_and_integral_add_eq_zero
    (integrable_and_integral_sum_eq_zero (range t) fun i hi ↦ ?_)
    (integrable_and_integral_add_eq_zero
      (integrable_and_integral_sum_eq_zero (range t) fun i hi ↦ ?_) (hz t htH))
  · have hi_lt : i < t := Finset.mem_range.mp hi
    exact integrable_and_integral_dotProduct_mulVec_of_indepFun
      (hu_indep.indepFun (show (⟨t, by omega⟩ : Fin (H + 1)) ≠ ⟨i, by omega⟩ by
        intro h; have := congrArg Fin.val h; dsimp at this; omega))
      (hu t htH) (hu i (by omega)) _
  · have hi_lt : i < t := Finset.mem_range.mp hi
    exact integrable_and_integral_dotProduct_mulVec_of_indepFun
      (huw_indep.comp (measurable_pi_apply (⟨t, by omega⟩ : Fin (H + 1)))
        (measurable_pi_apply (⟨i, by omega⟩ : Fin (H + 1))))
      (hu t htH) (hw i (by omega)) _

/-- Pathwise decomposition of the commit-phase reward sum `∑_{t = H + 1}^T r_t` (`H < T`). -/
theorem sum_commit_banditReward_eq {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (u : ℕ → Fin p → ℝ) (w : ℕ → Fin n → ℝ) (z : ℕ → ℝ) {H T : ℕ} (hHT : H < T) :
    (∑ t ∈ Icc (H + 1) T, banditReward A B C 0 u w z t) =
      (∑ t ∈ Icc (H + 1) T,
          dotProduct (u t) ((C * (A ^ (t - H - 1))).mulVec (latentState A B 0 u w (H + 1)))) +
        (1 / 2 : ℝ) * quadForm (symmToeplitzS A B C (T - H)) (stackCommitActions H (T - H) u) +
        ∑ t ∈ Icc (H + 1) T,
          ((∑ s ∈ Ico (H + 1) t, dotProduct (u t) ((C * (A ^ (t - 1 - s))).mulVec (w s))) +
            z t) := by
  have hpoint : ∀ t ∈ Icc (H + 1) T, banditReward A B C 0 u w z t =
      dotProduct (u t) ((C * (A ^ (t - H - 1))).mulVec (latentState A B 0 u w (H + 1))) +
        (∑ s ∈ Ico (H + 1) t, dotProduct (u t) ((markovBlock A B C (t - 1 - s)).mulVec (u s))) +
        ((∑ s ∈ Ico (H + 1) t, dotProduct (u t) ((C * (A ^ (t - 1 - s))).mulVec (w s))) + z t) := by
    intro t ht; rw [Finset.mem_Icc] at ht
    rw [banditReward_def, latentState_eq_lag_add_sum A B 0 u w (show t - H - 1 ≤ t by omega),
      show t - (t - H - 1) = H + 1 by omega, Matrix.mulVec_add, Matrix.mulVec_mulVec, mulVec_sum,
      dotProduct_add, dotProduct_sum_right,
      show (∑ i ∈ range (t - H - 1),
          dotProduct (u t) (C.mulVec ((A ^ i).mulVec (B.mulVec (u (t - 1 - i)) + w (t - 1 - i))))) =
        ∑ s ∈ Ico (H + 1) t, (dotProduct (u t) ((markovBlock A B C (t - 1 - s)).mulVec (u s)) +
          dotProduct (u t) ((C * (A ^ (t - 1 - s))).mulVec (w s))) from
      Finset.sum_bij (fun i _ ↦ t - 1 - i)
        (fun i hi ↦ by rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega)
        (fun i₁ hi₁ i₂ hi₂ h ↦ by rw [Finset.mem_range] at hi₁ hi₂; omega)
        (fun s hs ↦ ⟨t - 1 - s, by rw [Finset.mem_Ico] at hs; rw [Finset.mem_range]; omega,
          by rw [Finset.mem_Ico] at hs; omega⟩)
        (fun i hi ↦ by
          rw [Finset.mem_range] at hi; rw [show t - 1 - (t - 1 - i) = i by omega]
          exact mulVec_step_split A B C i _ _ _),
      Finset.sum_add_distrib]; ring
  rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib, Finset.sum_add_distrib]; congr 2
  have hshift : (∑ t ∈ Icc (H + 1) T, ∑ s ∈ Ico (H + 1) t,
        dotProduct (u t) ((markovBlock A B C (t - 1 - s)).mulVec (u s))) =
      ∑ r ∈ range (T - H), ∑ q ∈ range r,
        dotProduct (u (H + 1 + r)) ((markovBlock A B C (r - 1 - q)).mulVec (u (H + 1 + q))) :=
    Finset.sum_bij (fun t _ ↦ t - (H + 1))
      (fun t ht ↦ by rw [Finset.mem_Icc] at ht; rw [Finset.mem_range]; omega)
      (fun t₁ ht₁ t₂ ht₂ h ↦ by rw [Finset.mem_Icc] at ht₁ ht₂; omega)
      (fun r hr ↦ ⟨H + 1 + r, by rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega, by omega⟩)
      (fun t ht ↦ by
        rw [Finset.mem_Icc] at ht
        exact Finset.sum_bij (fun s _ ↦ s - (H + 1))
          (fun s hs ↦ by rw [Finset.mem_Ico] at hs; rw [Finset.mem_range]; omega)
          (fun s₁ hs₁ s₂ hs₂ h ↦ by rw [Finset.mem_Ico] at hs₁ hs₂; omega)
          (fun q hq ↦ ⟨H + 1 + q, by rw [Finset.mem_range] at hq; rw [Finset.mem_Ico]; omega,
            by omega⟩)
          (fun s hs ↦ by
            rw [Finset.mem_Ico] at hs
            rw [show H + 1 + (t - (H + 1)) = t by omega, show H + 1 + (s - (H + 1)) = s by omega,
              show t - (H + 1) - 1 - (s - (H + 1)) = t - 1 - s by omega]))
  rw [hshift, sum_range_markovBlock_eq_quadForm_blockToeplitzM A B C (T - H)
      (fun r ↦ u (H + 1 + r)),
    show (fun ia : Fin (T - H) × Fin p ↦ u (H + 1 + (T - H - 1 - ia.1.1)) ia.2) =
      stackCommitActions H (T - H) u by
      ext ⟨i, a⟩; simp only [stackCommitActions_apply]
      rw [Nat.add_sub_of_le (Nat.le_of_lt hHT)]; congr 1; omega,
    quadForm_blockToeplitzM_eq_half_symmToeplitzS]

/-- Expected commit-phase reward (`H + 1 .. T`) for deterministic `uCommit` after zero-mean
exploration `uExp` (`0..H`) under zero-mean noises. -/
theorem expected_commit_cumulativeReward_eq_half_quadForm {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (H T : ℕ)
    (uExp : ℕ → Ω → Fin p → ℝ) (uCommit : ℕ → Fin p → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (z : ℕ → Ω → ℝ)
    (huExp : ∀ s ≤ H, ∀ a : Fin p, Integrable (fun ω ↦ uExp s ω a) μ ∧ ∫ ω, uExp s ω a ∂μ = 0)
    (hw : ∀ s ≤ T, ∀ j : Fin n, Integrable (fun ω ↦ w s ω j) μ ∧ ∫ ω, w s ω j ∂μ = 0)
    (hz : ∀ t ≤ T, Integrable (z t) μ ∧ ∫ ω, z t ω ∂μ = 0) :
    ∫ ω, (∑ t ∈ Icc (H + 1) T,
        banditReward A B C 0 (fun s ↦ if s ≤ H then uExp s ω else uCommit s)
          (fun s ↦ w s ω) (fun s ↦ z s ω) t) ∂μ =
      (1 / 2 : ℝ) *
        quadForm (symmToeplitzS A B C (T - H)) (stackCommitActions H (T - H) uCommit) := by
  by_cases hHT : H < T
  · let uPol : Ω → ℕ → Fin p → ℝ := fun ω s ↦ if s ≤ H then uExp s ω else uCommit s
    have hstate_eq : ∀ ω : Ω, latentState A B 0 (uPol ω) (fun s ↦ w s ω) (H + 1) =
        latentState A B 0 (fun s ↦ uExp s ω) (fun s ↦ w s ω) (H + 1) := fun ω ↦ by
      rw [latentState_zero_init_eq_sum, latentState_zero_init_eq_sum]
      exact Finset.sum_congr rfl fun i hi ↦ by
        simp [uPol, show i ≤ H by rw [Finset.mem_range] at hi; omega]
    have hpath : (fun ω ↦ ∑ t ∈ Icc (H + 1) T,
          banditReward A B C 0 (uPol ω) (fun s ↦ w s ω) (fun s ↦ z s ω) t) =
        fun ω ↦ (1 / 2 : ℝ) *
            quadForm (symmToeplitzS A B C (T - H)) (stackCommitActions H (T - H) uCommit) +
          ((∑ t ∈ Icc (H + 1) T, dotProduct (uCommit t) ((C * (A ^ (t - H - 1))).mulVec
              (latentState A B 0 (fun s ↦ uExp s ω) (fun s ↦ w s ω) (H + 1)))) +
            ∑ t ∈ Icc (H + 1) T, ((∑ s ∈ Ico (H + 1) t,
              dotProduct (uCommit t) ((C * (A ^ (t - 1 - s))).mulVec (w s ω))) + z t ω)) := by
      ext ω; rw [sum_commit_banditReward_eq A B C (uPol ω) (fun s ↦ w s ω) (fun s ↦ z s ω) hHT]
      have hstack : stackCommitActions H (T - H) (uPol ω) =
          stackCommitActions H (T - H) uCommit := by
        ext ⟨i, a⟩; simp [stackCommitActions_apply, uPol, show ¬ (H + (T - H) - i.1 ≤ H) by omega]
      have ht1 : (∑ t ∈ Icc (H + 1) T, dotProduct (uPol ω t) ((C * (A ^ (t - H - 1))).mulVec
            (latentState A B 0 (uPol ω) (fun s ↦ w s ω) (H + 1)))) =
          ∑ t ∈ Icc (H + 1) T, dotProduct (uCommit t) ((C * (A ^ (t - H - 1))).mulVec
            (latentState A B 0 (fun s ↦ uExp s ω) (fun s ↦ w s ω) (H + 1))) :=
        Finset.sum_congr rfl fun t ht ↦ by
          rw [hstate_eq ω]; simp [uPol, show ¬ (t ≤ H) by rw [Finset.mem_Icc] at ht; omega]
      have ht2 : (∑ t ∈ Icc (H + 1) T, ((∑ s ∈ Ico (H + 1) t,
            dotProduct (uPol ω t) ((C * (A ^ (t - 1 - s))).mulVec (w s ω))) + z t ω)) =
          ∑ t ∈ Icc (H + 1) T, ((∑ s ∈ Ico (H + 1) t,
            dotProduct (uCommit t) ((C * (A ^ (t - 1 - s))).mulVec (w s ω))) + z t ω) :=
        Finset.sum_congr rfl fun t ht ↦ by
          simp [uPol, show ¬ (t ≤ H) by rw [Finset.mem_Icc] at ht; omega]
      rw [hstack, ht1, ht2]; ring
    have hxH1 := expected_latentState_zero_init_eq_zero A B (H + 1) uExp w
      (fun i hi ↦ huExp i (by omega)) (fun i hi ↦ hw i (by omega))
    change ∫ ω, (∑ t ∈ Icc (H + 1) T,
        banditReward A B C 0 (uPol ω) (fun s ↦ w s ω) (fun s ↦ z s ω) t) ∂μ = _
    rw [hpath]
    exact integral_const_add_eq_of_zero _ (integrable_and_integral_add_eq_zero
      (integrable_and_integral_sum_eq_zero (Icc (H + 1) T) fun t _ ↦
        integrable_and_integral_dotProduct_mulVec_eq_zero (uCommit t) (C * (A ^ (t - H - 1)))
          (fun j ↦ ⟨hxH1.1 j, hxH1.2 j⟩))
      (integrable_and_integral_sum_eq_zero (Icc (H + 1) T) fun t ht ↦
        integrable_and_integral_add_eq_zero
          (integrable_and_integral_sum_eq_zero (Ico (H + 1) t) fun s hs ↦
            integrable_and_integral_dotProduct_mulVec_eq_zero (uCommit t) (C * (A ^ (t - 1 - s)))
              (hw s (by rw [Finset.mem_Ico] at hs; rw [Finset.mem_Icc] at ht; omega)))
          (hz t (Finset.mem_Icc.mp ht).2)))
  · rw [Finset.Icc_eq_empty_of_lt (show T < H + 1 by omega), show T - H = 0 by omega]
    simp [quadForm_eq_sum]

/-! ### 5. OLS Normal Equations, Estimation Error, and Frobenius Vectorization -/

private lemma gramUtil_mulVec {p : ℕ} (L H : ℕ) (u : ℕ → Fin p → ℝ)
    (v : (Fin L × Fin p) × Fin p → ℝ) : (gramUtil L H u).mulVec v =
      ∑ t ∈ Icc (L + 1) H, (dotProduct v (covariateVec L u t)) • covariateVec L u t := by
  rw [gramUtil_def]; ext kba
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Matrix.vecMulVec_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma quadForm_gramUtil {p : ℕ} (L H : ℕ) (u : ℕ → Fin p → ℝ)
    (d : (Fin L × Fin p) × Fin p → ℝ) :
    quadForm (gramUtil L H u) d = ∑ t ∈ Icc (L + 1) H, (dotProduct d (covariateVec L u t)) ^ 2 := by
  rw [quadForm_def, gramUtil_mulVec, dotProduct_sum_right]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [dotProduct_smul, smul_eq_mul, sq]

/-- Quadratic completion-of-squares identity around `leastSquaresEst` for nonsingular `gramUtil`. -/
theorem leastSquaresObj_sub_leastSquaresEst_eq_quadForm {p : ℕ} (L H : ℕ) (u : ℕ → Fin p → ℝ)
    (r : ℕ → ℝ) (hU : IsUnit (gramUtil L H u).det) (G : Matrix (Fin p) (Fin L × Fin p) ℝ) :
    leastSquaresObj L H u r G - leastSquaresObj L H u r (leastSquaresEst L H u r) =
      quadForm (gramUtil L H u) (vecMarkov G - vecMarkov (leastSquaresEst L H u r)) := by
  let Ghat := leastSquaresEst L H u r
  let d := vecMarkov G - vecMarkov Ghat
  have hnorm_eq : (gramUtil L H u).mulVec (vecMarkov Ghat) = leastSquaresRhs L H u r := by
    simp only [Ghat, vecMarkov_leastSquaresEst, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]
  have hcross : (∑ t ∈ Icc (L + 1) H, dotProduct d (covariateVec L u t) *
        (r t - dotProduct (vecMarkov Ghat) (covariateVec L u t))) = 0 := by
    rw [show (∑ t ∈ Icc (L + 1) H, dotProduct d (covariateVec L u t) *
          (r t - dotProduct (vecMarkov Ghat) (covariateVec L u t))) =
        dotProduct d (leastSquaresRhs L H u r - (gramUtil L H u).mulVec (vecMarkov Ghat)) by
      rw [dotProduct_sub, leastSquaresRhs_def, gramUtil_mulVec, dotProduct_sum_right,
        dotProduct_sum_right, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [dotProduct_smul, smul_eq_mul]; ring]
    rw [hnorm_eq, sub_self, dotProduct_zero]
  rw [leastSquaresObj_def, leastSquaresObj_def, ← Finset.sum_sub_distrib, quadForm_gramUtil]
  have hpoint : (∑ t ∈ Icc (L + 1) H, ((r t - dotProduct (vecMarkov G) (covariateVec L u t)) ^ 2 -
        (r t - dotProduct (vecMarkov Ghat) (covariateVec L u t)) ^ 2)) =
      (∑ t ∈ Icc (L + 1) H, (dotProduct d (covariateVec L u t)) ^ 2) -
        2 * ∑ t ∈ Icc (L + 1) H, dotProduct d (covariateVec L u t) *
          (r t - dotProduct (vecMarkov Ghat) (covariateVec L u t)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [show dotProduct (vecMarkov G) (covariateVec L u t) =
      dotProduct (vecMarkov Ghat) (covariateVec L u t) + dotProduct d (covariateVec L u t) by
      simp [d, sub_dotProduct]]; ring
  change (∑ t ∈ Icc (L + 1) H, ((r t - dotProduct (vecMarkov G) (covariateVec L u t)) ^ 2 -
    (r t - dotProduct (vecMarkov Ghat) (covariateVec L u t)) ^ 2)) = _
  rw [hpoint, hcross, mul_zero, sub_zero]

/-- Global optimality and uniqueness of `leastSquaresEst` when `gramUtil L H u` is `PosDef`. -/
theorem leastSquaresEst_le_leastSquaresObj {p : ℕ} (L H : ℕ) (u : ℕ → Fin p → ℝ) (r : ℕ → ℝ)
    (hPos : (gramUtil L H u).PosDef) (G : Matrix (Fin p) (Fin L × Fin p) ℝ) :
    leastSquaresObj L H u r (leastSquaresEst L H u r) ≤ leastSquaresObj L H u r G ∧
      (leastSquaresObj L H u r G = leastSquaresObj L H u r (leastSquaresEst L H u r) ↔
        G = leastSquaresEst L H u r) := by
  let d := vecMarkov G - vecMarkov (leastSquaresEst L H u r)
  have hdiff := leastSquaresObj_sub_leastSquaresEst_eq_quadForm L H u r
    (isUnit_iff_ne_zero.mpr hPos.det_pos.ne') G
  have hnonneg : 0 ≤ quadForm (gramUtil L H u) d := by
    simpa only [quadForm_def, star_trivial] using hPos.posSemidef.dotProduct_mulVec_nonneg d
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun hG ↦ by rw [hG]⟩⟩
  have hd0 : d = 0 := by
    by_contra hne
    have hpos : 0 < quadForm (gramUtil L H u) d := by
      simpa only [quadForm_def, star_trivial] using hPos.dotProduct_mulVec_pos hne
    linarith
  simpa only [unvecMarkov_vecMarkov] using congrArg unvecMarkov (sub_eq_zero.mp hd0)

/-- Closed-form normal-equation estimation error `vec(Ĝ) - vec(G) = Ũ⁻¹ ∑_{t = L + 1}^H ζ_t ũ_t`. -/
theorem vecMarkov_leastSquaresEst_sub_eq {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (x₀ : Fin n → ℝ)
    (L H : ℕ) (u : ℕ → Fin p → ℝ) (w : ℕ → Fin n → ℝ) (z : ℕ → ℝ) (r : ℕ → ℝ)
    (hU : IsUnit (gramUtil L H u).det)
    (hr : ∀ t ∈ Icc (L + 1) H, r t = banditReward A B C x₀ u w z t) :
    vecMarkov (leastSquaresEst L H u r) - vecMarkov (markovParamMatrix A B C L) =
      (gramUtil L H u)⁻¹.mulVec
        (∑ t ∈ Icc (L + 1) H, effectiveNoise A B C L x₀ u w z t • covariateVec L u t) := by
  have hrhs : leastSquaresRhs L H u r =
      (gramUtil L H u).mulVec (vecMarkov (markovParamMatrix A B C L)) +
        ∑ t ∈ Icc (L + 1) H, effectiveNoise A B C L x₀ u w z t • covariateVec L u t := by
    rw [leastSquaresRhs_def, gramUtil_mulVec, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t ht ↦ by
      rw [hr t ht, banditReward_eq_markov_add_noise A B C x₀ L u w z
        (by rw [Finset.mem_Icc] at ht; omega), add_smul]
  rw [vecMarkov_leastSquaresEst, hrhs, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hU, Matrix.one_mulVec, add_sub_cancel_left]

/-- Linearity of `vecMarkov` on differences. -/
@[simp]
theorem vecMarkov_sub {p L : ℕ} (G₁ G₂ : Matrix (Fin p) (Fin L × Fin p) ℝ) :
    vecMarkov (G₁ - G₂) = vecMarkov G₁ - vecMarkov G₂ := by ext ⟨_, _⟩; simp [vecMarkov_apply]

/-- Isometric equality between `Matrix.matrixFrobNorm G` and the Euclidean norm of `vecMarkov G`. -/
theorem frobeniusNorm_eq_norm_vecMarkov {p L : ℕ} (G : Matrix (Fin p) (Fin L × Fin p) ℝ) :
    G.matrixFrobNorm = ‖WithLp.toLp 2 (vecMarkov G)‖ := by
  rw [Matrix.matrixFrobNorm_def, EuclideanSpace.norm_eq]; congr 1
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    simp [Real.norm_eq_abs, sq_abs]

/-- Isometric equality between `(G₁ - G₂).matrixFrobNorm` and `‖vecMarkov G₁ - vecMarkov G₂‖₂`. -/
theorem frobeniusNorm_sub_eq_norm_vecMarkov_sub {p L : ℕ}
    (G₁ G₂ : Matrix (Fin p) (Fin L × Fin p) ℝ) :
    (G₁ - G₂).matrixFrobNorm = ‖WithLp.toLp 2 (vecMarkov G₁ - vecMarkov G₂)‖ := by
  rw [frobeniusNorm_eq_norm_vecMarkov, vecMarkov_sub]

/-! ### 6. Finite Gelfand Stability Factor and Gram Resolvent Inequalities -/

private lemma complex_re_sq_add_im_sq (w : ℂ) : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

/-- Complexification via `Complex.ofRealHom` preserves the Euclidean `ℓ₂` operator norm. -/
theorem norm_map_ofRealHom {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) : ‖M.map Complex.ofRealHom‖ = ‖M‖ := by
  let Mℂ : Matrix ι κ ℂ := M.map Complex.ofRealHom
  let Tℝ : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι :=
    (Matrix.toEuclideanLin (𝕜 := ℝ) (m := ι) (n := κ)).trans LinearMap.toContinuousLinearMap M
  let Tℂ : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ ι :=
    (Matrix.toEuclideanLin (𝕜 := ℂ) (m := ι) (n := κ)).trans LinearMap.toContinuousLinearMap Mℂ
  change ‖Mℂ‖ = ‖M‖; refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]; refine Tℂ.opNorm_le_bound (norm_nonneg M) fun z ↦ ?_
    let x : EuclideanSpace ℝ κ := WithLp.toLp 2 fun j ↦ (z.ofLp j).re
    let y : EuclideanSpace ℝ κ := WithLp.toLp 2 fun j ↦ (z.ofLp j).im
    have hnorm_z : ‖x‖ ^ 2 + ‖y‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simpa only [x, y, Real.norm_eq_abs, sq_abs] using complex_re_sq_add_im_sq (z.ofLp j)
    have hnorm_out : ‖Tℂ z‖ ^ 2 = ‖(EuclideanSpace.equiv ι ℝ).symm (M *ᵥ x)‖ ^ 2 +
        ‖(EuclideanSpace.equiv ι ℝ).symm (M *ᵥ y)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsq := (complex_re_sq_add_im_sq ((Mℂ *ᵥ z.ofLp) i)).symm
      rw [show ((Mℂ *ᵥ z.ofLp) i).re = (M *ᵥ x.ofLp) i by simp [Mℂ, x, Matrix.mulVec, dotProduct],
        show ((Mℂ *ᵥ z.ofLp) i).im = (M *ᵥ y.ofLp) i by simp [Mℂ, y, Matrix.mulVec, dotProduct]]
        at hsq
      change ‖(Mℂ *ᵥ z.ofLp) i‖ ^ 2 = ‖(M *ᵥ x.ofLp) i‖ ^ 2 + ‖(M *ᵥ y.ofLp) i‖ ^ 2
      simpa only [Real.norm_eq_abs, sq_abs] using hsq
    have hx_sq := pow_le_pow_left₀ (norm_nonneg _) (M.l2_opNorm_mulVec x) 2
    have hy_sq := pow_le_pow_left₀ (norm_nonneg _) (M.l2_opNorm_mulVec y) 2
    refine nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (norm_nonneg M) (norm_nonneg z)) ?_
    simpa only [sq] using (by
      rw [hnorm_out]; linarith [show (‖M‖ * ‖x‖) ^ 2 + (‖M‖ * ‖y‖) ^ 2 = (‖M‖ * ‖z‖) ^ 2 by
        rw [mul_pow, mul_pow, ← mul_add, hnorm_z, mul_pow]] : ‖Tℂ z‖ ^ 2 ≤ (‖M‖ * ‖z‖) ^ 2)
  · rw [Matrix.l2_opNorm_def]; refine Tℝ.opNorm_le_bound (norm_nonneg Mℂ) fun x ↦ ?_
    let xℂ : EuclideanSpace ℂ κ := WithLp.toLp 2 fun j ↦ (x.ofLp j : ℂ)
    have hx_norm : ‖xℂ‖ = ‖x‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [xℂ]
    have hout : ‖Tℝ x‖ = ‖(EuclideanSpace.equiv ι ℂ).symm (Mℂ *ᵥ xℂ)‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hc : (Mℂ *ᵥ xℂ.ofLp) i = ((M *ᵥ x.ofLp) i : ℂ) := by
        simp [Mℂ, xℂ, Matrix.mulVec, dotProduct]
      change ‖(M *ᵥ x.ofLp) i‖ ^ 2 = ‖(Mℂ *ᵥ xℂ.ofLp) i‖ ^ 2; simp [hc]
    rw [hout, ← hx_norm]; exact Mℂ.l2_opNorm_mulVec xℂ

private lemma map_ofRealHom_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (A.map Complex.ofRealHom) ^ k = (A ^ k).map Complex.ofRealHom := by
  induction k with
  | zero => ext i j; simp [Matrix.one_apply]
  | succ k ih => rw [pow_succ, ih, pow_succ, ← Matrix.map_mul]

private lemma realSpectralRadius_eq_gelfandRadius {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    realSpectralRadius A = gelfandRadius A := by
  rw [realSpectralRadius_def, spectrum.spectralRadius_eq_gelfandRadius,
    ENNReal.toReal_ofReal (gelfandRadius_nonneg _)]
  exact tendsto_nhds_unique (tendsto_gelfandRadius (A.map Complex.ofRealHom))
    ((tendsto_gelfandRadius A).congr fun k ↦ by rw [map_ofRealHom_pow, norm_map_ofRealHom])

/-- Nonnegativity of `realSpectralRadius A`. -/
theorem realSpectralRadius_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ realSpectralRadius A := by rw [realSpectralRadius_def]; exact ENNReal.toReal_nonneg

/-- Discrete-time Schur stability (`A ^ k → 0`) is equivalent to `realSpectralRadius A < 1`. -/
theorem isSchurStable_iff_realSpectralRadius_lt_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A.IsSchurStable ↔ realSpectralRadius A < 1 := by
  by_cases hn : Nonempty (Fin n)
  · have : Nonempty (Fin n) := hn
    rw [Matrix.isSchurStable_iff_spectralRadius_lt_one, realSpectralRadius_def,
      spectrum.spectralRadius_eq_gelfandRadius, ENNReal.toReal_ofReal (gelfandRadius_nonneg _),
      show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
  · have : IsEmpty (Fin n) := not_nonempty_iff.mp hn
    refine ⟨fun _ ↦ ?_, fun _ ↦ Matrix.isSchurStable_of_isEmpty A⟩
    rw [realSpectralRadius_def, spectrum.SpectralRadius.of_subsingleton]; simp

/-- Finiteness (`BddAbove`) of `{‖A ^ k‖ / ρ ^ k | k ≥ 1}` and `0 ≤ phiGelfand A ρ` for `ρ` above
`realSpectralRadius A`. -/
theorem bddAbove_phiGelfand_set {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    (hρ : realSpectralRadius A < ρ) :
    BddAbove {y : ℝ | ∃ k : ℕ, 1 ≤ k ∧ y = ‖A ^ k‖ / ρ ^ k} ∧ 0 ≤ phiGelfand A ρ := by
  have hρ_pos : 0 < ρ := (realSpectralRadius_nonneg A).trans_lt hρ
  obtain ⟨C, _, hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt A
    (by rwa [← realSpectralRadius_eq_gelfandRadius])
  have hbdd : BddAbove {y : ℝ | ∃ k : ℕ, 1 ≤ k ∧ y = ‖A ^ k‖ / ρ ^ k} :=
    ⟨C, by rintro y ⟨k, _, rfl⟩; exact (div_le_iff₀ (pow_pos hρ_pos k)).mpr (hpow k)⟩
  rw [phiGelfand_def]
  exact ⟨hbdd, (div_nonneg (norm_nonneg _) (pow_nonneg hρ_pos.le 1)).trans
    (le_csSup hbdd ⟨1, le_rfl, rfl⟩)⟩

/-- Uniform geometric operator-norm bound `‖A ^ k‖ ≤ phiGelfand A ρ * ρ ^ k` (`k ≥ 1`). -/
theorem norm_pow_le_phiGelfand_mul_pow {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    (hρ : realSpectralRadius A < ρ) {k : ℕ} (hk : 1 ≤ k) :
    ‖A ^ k‖ ≤ phiGelfand A ρ * ρ ^ k := by
  rw [← div_le_iff₀ (pow_pos ((realSpectralRadius_nonneg A).trans_lt hρ) k), phiGelfand_def]
  exact le_csSup (bddAbove_phiGelfand_set hρ).1 ⟨k, hk, rfl⟩

/-- Two-sided Loewner order bounds `(λ I + Ũ)⁻¹ ≤ Ũ⁻¹ ≤ (1 + λ / λ_min(Ũ)) (λ I + Ũ)⁻¹`. -/
theorem gramUtil_inv_loewner_bounds {p L H : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L)
    {u : ℕ → Fin p → ℝ} (hPos : (gramUtil L H u).PosDef) {lam : ℝ} (hlam : 0 < lam) :
    (lam • (1 : Matrix ((Fin L × Fin p) × Fin p) ((Fin L × Fin p) × Fin p) ℝ) +
        gramUtil L H u)⁻¹ ≤ (gramUtil L H u)⁻¹ ∧
      (gramUtil L H u)⁻¹ ≤
        (1 + lam / (gramUtil L H u).lambdaMin) •
          (lam • (1 : Matrix ((Fin L × Fin p) × Fin p) ((Fin L × Fin p) × Fin p) ℝ) +
            gramUtil L H u)⁻¹ := by
  have : Nonempty (Fin L) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  exact ⟨hPos.inv_add_smul_one_le_inv hlam.le, hPos.inv_le_one_add_div_lambdaMin_smul hlam.le⟩

/-- Self-normalized inverse-square-root norm bound
`‖Ũ⁻¹/² x‖₂ ≤ √(1 + λ / λ_min(Ũ)) ‖(λ I + Ũ)⁻¹/² x‖₂`. -/
theorem norm_gramUtil_inv_sqrt_mulVec_le {p L H : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L)
    {u : ℕ → Fin p → ℝ} (hPos : (gramUtil L H u).PosDef) {lam : ℝ} (hlam : 0 < lam)
    (x : (Fin L × Fin p) × Fin p → ℝ) :
    ‖WithLp.toLp 2 ((CFC.sqrt (gramUtil L H u))⁻¹.mulVec x)‖ ≤
      Real.sqrt (1 + lam / (gramUtil L H u).lambdaMin) *
        ‖WithLp.toLp 2 ((CFC.sqrt
          (lam • (1 : Matrix ((Fin L × Fin p) × Fin p) ((Fin L × Fin p) × Fin p) ℝ) +
            gramUtil L H u))⁻¹.mulVec x)‖ := by
  have : Nonempty (Fin L) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  exact hPos.norm_inv_sqrt_mulVec_le hlam.le x

end Papers.arxiv_2510_16208
