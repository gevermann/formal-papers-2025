module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir R. Asadi, "Hierarchical Maximum
   Entropy via the Renormalization Group", arXiv:2509.01424 (v1),
   https://arxiv.org/abs/2509.01424. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.ProperEfficiency
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Papers.arxiv_2509_01424.GeneralizedRenorm

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Probability.Kernel.Disintegration.Unique

/-!
# Hierarchical Minimum Relative Entropy and Generalized Renormalization Group

This module formalizes the multiobjective setup, generalized renormalization group algorithm, and
variational optimality theorems of Section 6 ("Hierarchical Minimum Relative Entropy") of Amir R.
Asadi, "Hierarchical Maximum Entropy via the Renormalization Group" (`arXiv:2509.01424v1`) under
standard Lean axioms:

1. **Generalized RG algorithm and backward disintegration (Algorithm 2)**: recursive forward
   renormalization (`relEntropyRGStep`, `relEntropyRGPair`, `relEntropyRGDist`, `relEntropyRGZ`),
   positivity and absolute continuity invariants (`relEntropyRGZ_pos`,
   `isProbabilityMeasure_relEntropyRGDist`, `relEntropyRGDist_ac_levelLaw`,
   `relEntropyRGDist_ac_map`), and backward Markov-kernel disintegration (`relEntropyRGStepKernel`,
   `relEntropyRGKernel`, `relEntropyRGDisintegratedLaw`).
2. **Hierarchical relative entropy RG decomposition, Pareto optimality, and variational optimality
   (Theorem 17, Corollary 18, and Theorem 19)**: the mean-constrained feasible set and
   multiobjective Pareto optimality (`relEntropyMeanConstraintSet`, `levelKLDivs`,
   `IsParetoOptimalRelEntropy`, `paretoFrontRelEntropy`,
   `paretoOptimalRelEntropy_of_isMinOn_hierKLDivReal`), finiteness of the hierarchical KL
   divergence at the disintegrated law (`hierKLDiv_relEntropyRGDisintegratedLaw_ne_top`), the
   repaired hierarchical RG identity (`hierarchical_relative_entropy_rg`), variational lower bound,
   unique minimizer characterization, global `IsMinOn` optimality, and constrained Pareto
   optimality (`hierKLDivReal_add_expect_ge`, `hierKLDivReal_add_expect_eq_iff`,
   `isMinOn_hierKLDivReal_add_expect`,
   `mem_relEntropyMeanConstraintSet_relEntropyRGDisintegratedLaw`,
   `isMinOn_hierKLDivReal_relEntropyMeanConstraintSet`,
   `isParetoOptimalRelEntropy_relEntropyRGDisintegratedLaw`), and the repaired Lagrange multiplier
   stationarity condition (`relEntropy_optimal_lambda_deriv_cond`,
   `relEntropy_optimal_lambda_deriv_eq`).
3. **Multi-level non-vacuity and counterexamples to unrepaired paper formulas**: joint
   satisfiability on a 2-level binary decimation hierarchy
   (`twoLevelBoolDecimation_relEntropyRG_nonvacuous`) and explicit 1-level `Bool` counterexamples
   refuting the unweighted and sign-inverted formulas stated in `arXiv:2509.01424v1`
   (`exists_bool_rel_entropy_rg_paper_false`, `exists_bool_rel_entropy_lambda_paper_false`).

## Main declarations

- `Papers.arxiv_2509_01424.relEntropyRGStep`, `Papers.arxiv_2509_01424.relEntropyRGPair`,
  `Papers.arxiv_2509_01424.relEntropyRGDist`, `Papers.arxiv_2509_01424.relEntropyRGZ`,
  `Papers.arxiv_2509_01424.relEntropyRGStepKernel`,
  `Papers.arxiv_2509_01424.relEntropyRGKernel`,
  `Papers.arxiv_2509_01424.relEntropyRGDisintegratedLaw`.
- `Papers.arxiv_2509_01424.relEntropyMeanConstraintSet`,
  `Papers.arxiv_2509_01424.levelKLDivs`,
  `Papers.arxiv_2509_01424.IsParetoOptimalRelEntropy`,
  `Papers.arxiv_2509_01424.paretoFrontRelEntropy`,
  `Papers.arxiv_2509_01424.paretoOptimalRelEntropy_of_isMinOn_hierKLDivReal`,
  `Papers.arxiv_2509_01424.mem_relEntropyMeanConstraintSet_relEntropyRGDisintegratedLaw`,
  `Papers.arxiv_2509_01424.isMinOn_hierKLDivReal_relEntropyMeanConstraintSet`,
  `Papers.arxiv_2509_01424.isParetoOptimalRelEntropy_relEntropyRGDisintegratedLaw`,
  `Papers.arxiv_2509_01424.hierKLDiv_relEntropyRGDisintegratedLaw_ne_top`,
  `Papers.arxiv_2509_01424.hierarchical_relative_entropy_rg`,
  `Papers.arxiv_2509_01424.hierKLDivReal_add_expect_ge`,
  `Papers.arxiv_2509_01424.hierKLDivReal_add_expect_eq_iff`,
  `Papers.arxiv_2509_01424.isMinOn_hierKLDivReal_add_expect`,
  `Papers.arxiv_2509_01424.relEntropy_optimal_lambda_deriv_cond`,
  `Papers.arxiv_2509_01424.relEntropy_optimal_lambda_deriv_eq`.
- `Papers.arxiv_2509_01424.twoLevelBoolDecimation_relEntropyRG_nonvacuous`,
  `Papers.arxiv_2509_01424.oneLevelBoolSystem`,
  `Papers.arxiv_2509_01424.exists_bool_rel_entropy_rg_paper_false`,
  `Papers.arxiv_2509_01424.exists_bool_rel_entropy_lambda_paper_false`.

## Source correspondence

- `\label{eq: relative entropy vector opt problem}` and
  `\label{eq: hierarchical relative entropy min}`
  (`Hierarchical_Maximum_Entropy.tex`, lines 686–694):
  `relEntropyMeanConstraintSet`, `levelKLDivs`, `IsParetoOptimalRelEntropy`,
  `paretoFrontRelEntropy`, `paretoOptimalRelEntropy_of_isMinOn_hierKLDivReal`,
  `mem_relEntropyMeanConstraintSet_relEntropyRGDisintegratedLaw`,
  `isMinOn_hierKLDivReal_relEntropyMeanConstraintSet`,
  `isParetoOptimalRelEntropy_relEntropyRGDisintegratedLaw`,
  `isMinOn_hierKLDivReal_add_expect`.
- `\label{alg: generalized renormalization}` (Algorithm 2):
  `relEntropyRGStep`, `relEntropyRGPair`, `relEntropyRGDist`, `relEntropyRGZ`,
  `relEntropyRGStepKernel`, `relEntropyRGKernel`, `relEntropyRGDisintegratedLaw`.
- `\label{hierarchical relative entropy RG theorem}` (Theorem 17, Corollary 18, and Theorem 19):
  `hierarchical_relative_entropy_rg`, `hierKLDivReal_add_expect_ge`,
  `hierKLDivReal_add_expect_eq_iff`, `isMinOn_hierKLDivReal_add_expect`,
  `isParetoOptimalRelEntropy_relEntropyRGDisintegratedLaw`,
  `relEntropy_optimal_lambda_deriv_cond`, `relEntropy_optimal_lambda_deriv_eq`,
  `exists_bool_rel_entropy_rg_paper_false`, `exists_bool_rel_entropy_lambda_paper_false`.

## Formalization Notes

- In Theorem 17 (`\label{hierarchical relative entropy RG theorem}`, `arXiv:2509.01424v1`, lines
  757–762), the paper writes $-\log Z(\lambda) = -\sum_{i=1}^d \log Z_i$ without the accumulated
  hierarchical weights $\bar{\sigma}_i = \sum_{k=1}^i \sigma_k$; the true identity is
  $D_{(\sigma,\mathbf{T})}(P_X \Vert Q_X) + \lambda \mathbb{E}[L(X)] =
  D_{(\sigma,\mathbf{T})}(P_X \Vert \tilde{P}_X^{[\lambda]}) - \sum_{i=1}^d \bar{\sigma}_i \log Z_i$
  (`hierarchical_relative_entropy_rg`, refuted for the unweighted formula by
  `exists_bool_rel_entropy_rg_paper_false`).
- In Theorem 19 (`arXiv:2509.01424v1`, lines 773–778), the paper writes
  $\frac{\mathrm{d}}{\mathrm{d}\lambda}\log Z(\lambda)|_{\lambda=\lambda^\ast} = \mu$ with a
  positive sign and unweighted $\log Z(\lambda)$; the true stationarity condition is
  $\frac{\mathrm{d}}{\mathrm{d}\lambda}\sum_{i=1}^d \bar{\sigma}_i
  \log Z_i(\lambda)|_{\lambda=\lambda^\ast} = -\mu$
  (`relEntropy_optimal_lambda_deriv_cond`, refuted for the paper's formula by
  `exists_bool_rel_entropy_lambda_paper_false`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2509_01424

/-! ### 1. Generalized renormalization group algorithm and backward disintegration -/

section HierarchicalRelativeEntropyRG

/-- One coarse-graining and generalized renormalization step from level `i` to level `i + 1`. -/
def relEntropyRGStep {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (Q : Measure (H.space ⟨0, NeZero.pos d⟩)) (σ : Fin d → ℝ) (i : ℕ) (hi : i + 1 < d)
    (P_curr : Measure (H.space ⟨i, Nat.lt_of_succ_lt hi⟩)) :
    Measure (H.space ⟨i + 1, hi⟩) × ℝ :=
  let U := P_curr.map (H.map i hi)
  let Q_next := H.levelLaw Q (i + 1) hi
  let θ := accumWeight σ i (Nat.lt_of_succ_lt hi) / accumWeight σ (i + 1) hi
  (generalizedRenorm U Q_next θ, generalizedRenormZ U Q_next θ)

/-- Recursive pair `(P^{(i)}, Z_i)` generated by the generalized renormalization group algorithm. -/
def relEntropyRGPair {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (Q : Measure (H.space ⟨0, NeZero.pos d⟩)) (L : H.space ⟨0, NeZero.pos d⟩ → ℝ)
    (σ : Fin d → ℝ) (lam : ℝ) :
    ∀ (i : ℕ) (hi : i < d), Measure (H.space ⟨i, hi⟩) × ℝ
  | 0, h0 =>
    let g : H.space ⟨0, h0⟩ → ℝ := fun x ↦ -(lam / σ ⟨0, h0⟩) * L x
    (Q.tilted g, ∫ x, Real.exp (g x) ∂Q)
  | i + 1, hi =>
    relEntropyRGStep H Q σ i hi (relEntropyRGPair H Q L σ lam i (Nat.lt_of_succ_lt hi)).1

/-- Level-`i` renormalized distribution `P^{(i)}` produced by the generalized RG algorithm. -/
def relEntropyRGDist {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (Q : Measure (H.space ⟨0, NeZero.pos d⟩)) (L : H.space ⟨0, NeZero.pos d⟩ → ℝ)
    (σ : Fin d → ℝ) (lam : ℝ) (i : ℕ) (hi : i < d) : Measure (H.space ⟨i, hi⟩) :=
  (relEntropyRGPair H Q L σ lam i hi).1

/-- Level-`i` normalizing constant `Z_i` produced by the generalized RG algorithm. -/
def relEntropyRGZ {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (Q : Measure (H.space ⟨0, NeZero.pos d⟩)) (L : H.space ⟨0, NeZero.pos d⟩ → ℝ)
    (σ : Fin d → ℝ) (lam : ℝ) (i : ℕ) (hi : i < d) : ℝ :=
  (relEntropyRGPair H Q L σ lam i hi).2

/-- Definitional unfolding of `relEntropyRGDist`. -/
theorem relEntropyRGDist_def {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (Q : Measure (H.space ⟨0, NeZero.pos d⟩)) (L : H.space ⟨0, NeZero.pos d⟩ → ℝ)
    (σ : Fin d → ℝ) (lam : ℝ) (i : ℕ) (hi : i < d) :
    relEntropyRGDist H Q L σ lam i hi = (relEntropyRGPair H Q L σ lam i hi).1 := rfl

/-- Definitional unfolding of `relEntropyRGZ`. -/
theorem relEntropyRGZ_def {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (Q : Measure (H.space ⟨0, NeZero.pos d⟩)) (L : H.space ⟨0, NeZero.pos d⟩ → ℝ)
    (σ : Fin d → ℝ) (lam : ℝ) (i : ℕ) (hi : i < d) :
    relEntropyRGZ H Q L σ lam i hi = (relEntropyRGPair H Q L σ lam i hi).2 := rfl

/-- At level `0`, `relEntropyRGDist` is the exponentially tilted reference measure `Q`. -/
@[simp, grind =]
theorem relEntropyRGDist_zero {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (Q : Measure (H.space ⟨0, NeZero.pos d⟩)) (L : H.space ⟨0, NeZero.pos d⟩ → ℝ)
    (σ : Fin d → ℝ) (lam : ℝ) (h0 : 0 < d) :
    relEntropyRGDist H Q L σ lam 0 h0 = Q.tilted (fun x ↦ -(lam / σ ⟨0, h0⟩) * L x) := rfl

/-- At level `0`, `relEntropyRGZ` is the partition function `∫ exp(-(lam / σ_0) L) dQ`. -/
@[simp, grind =]
theorem relEntropyRGZ_zero {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (Q : Measure (H.space ⟨0, NeZero.pos d⟩)) (L : H.space ⟨0, NeZero.pos d⟩ → ℝ)
    (σ : Fin d → ℝ) (lam : ℝ) (h0 : 0 < d) :
    relEntropyRGZ H Q L σ lam 0 h0 =
      ∫ x, Real.exp (-(lam / σ ⟨0, h0⟩) * L x) ∂Q := rfl

/-- Recurrence relation for `relEntropyRGDist` at level `i + 1`. -/
@[simp, grind =]
theorem relEntropyRGDist_succ {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (Q : Measure (H.space ⟨0, NeZero.pos d⟩)) (L : H.space ⟨0, NeZero.pos d⟩ → ℝ)
    (σ : Fin d → ℝ) (lam : ℝ) (i : ℕ) (hi : i + 1 < d) :
    relEntropyRGDist H Q L σ lam (i + 1) hi =
      generalizedRenorm
        ((relEntropyRGDist H Q L σ lam i (Nat.lt_of_succ_lt hi)).map (H.map i hi))
        (H.levelLaw Q (i + 1) hi)
        (accumWeight σ i (Nat.lt_of_succ_lt hi) / accumWeight σ (i + 1) hi) := rfl

/-- Recurrence relation for `relEntropyRGZ` at level `i + 1`. -/
@[simp, grind =]
theorem relEntropyRGZ_succ {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (Q : Measure (H.space ⟨0, NeZero.pos d⟩)) (L : H.space ⟨0, NeZero.pos d⟩ → ℝ)
    (σ : Fin d → ℝ) (lam : ℝ) (i : ℕ) (hi : i + 1 < d) :
    relEntropyRGZ H Q L σ lam (i + 1) hi =
      generalizedRenormZ
        ((relEntropyRGDist H Q L σ lam i (Nat.lt_of_succ_lt hi)).map (H.map i hi))
        (H.levelLaw Q (i + 1) hi)
        (accumWeight σ i (Nat.lt_of_succ_lt hi) / accumWeight σ (i + 1) hi) := rfl

instance instIsFiniteMeasureRelEntropyRGDist {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (Q : Measure (H.space ⟨0, NeZero.pos d⟩)) [IsFiniteMeasure Q]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (lam : ℝ) :
    ∀ (i : ℕ) (hi : i < d), IsFiniteMeasure (relEntropyRGDist H Q L σ lam i hi)
  | 0, h0 => by rw [relEntropyRGDist_zero]; infer_instance
  | i + 1, hi => by
    rw [relEntropyRGDist_succ]
    have := instIsFiniteMeasureRelEntropyRGDist H Q L σ lam i (Nat.lt_of_succ_lt hi)
    have := Measure.isFiniteMeasure_map (relEntropyRGDist H Q L σ lam i (Nat.lt_of_succ_lt hi))
      (H.map i hi)
    have := instIsFiniteMeasureLevelLaw H Q (i + 1) hi
    infer_instance

private lemma map_absolutelyContinuous {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {μ ν : Measure β} (h : μ ≪ ν) {T : β → γ} (hT : Measurable T) :
    μ.map T ≪ ν.map T := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hνs ↦ ?_
  rw [Measure.map_apply hT hs] at hνs ⊢
  exact h hνs

private lemma relEntropyRG_invariants {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (Q : Measure (H.space ⟨0, NeZero.pos d⟩)) [IsProbabilityMeasure Q]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i) (lam : ℝ)
    (hexp : Integrable (fun x ↦ Real.exp (-(lam / σ ⟨0, NeZero.pos d⟩) * L x)) Q) :
    ∀ (i : ℕ) (hi : i < d),
      0 < relEntropyRGZ H Q L σ lam i hi ∧
        IsProbabilityMeasure (relEntropyRGDist H Q L σ lam i hi) ∧
        relEntropyRGDist H Q L σ lam i hi ≪ H.levelLaw Q i hi
  | 0, h0 => by
    refine ⟨?_, ?_, ?_⟩
    · rw [relEntropyRGZ_zero]; exact integral_exp_pos hexp
    · rw [relEntropyRGDist_zero]; exact isProbabilityMeasure_tilted hexp
    · rw [relEntropyRGDist_zero, HierarchicalSystem.levelLaw_zero]
      exact tilted_absolutelyContinuous Q _
  | i + 1, hi => by
    obtain ⟨_, hprob_i, hac_i⟩ :=
      relEntropyRG_invariants H Q L hσ lam hexp i (Nat.lt_of_succ_lt hi)
    have hprob_U : IsProbabilityMeasure
        ((relEntropyRGDist H Q L σ lam i (Nat.lt_of_succ_lt hi)).map (H.map i hi)) := by
      have := hprob_i
      infer_instance
    have hprob_Q : IsProbabilityMeasure (H.levelLaw Q (i + 1) hi) :=
      instIsProbabilityMeasureLevelLaw H Q (i + 1) hi
    have hac_U : (relEntropyRGDist H Q L σ lam i (Nat.lt_of_succ_lt hi)).map (H.map i hi) ≪
        H.levelLaw Q (i + 1) hi := by
      rw [HierarchicalSystem.levelLaw_succ]
      exact map_absolutelyContinuous hac_i (H.measurable_map i hi)
    have hw_pos : 0 < accumWeight σ (i + 1) hi := accumWeight_pos hσ (i + 1) hi
    have hθ_nn : 0 ≤ accumWeight σ i (Nat.lt_of_succ_lt hi) / accumWeight σ (i + 1) hi :=
      div_nonneg (accumWeight_nonneg (fun k ↦ (hσ k).le) i _) hw_pos.le
    have hθ_lt : accumWeight σ i (Nat.lt_of_succ_lt hi) / accumWeight σ (i + 1) hi < 1 :=
      (div_lt_one hw_pos).mpr (accumWeight_lt_succ hσ i hi)
    have hZ_pos : 0 < relEntropyRGZ H Q L σ lam (i + 1) hi := by
      rw [relEntropyRGZ_succ]
      exact (generalizedRenormZ_pos_of_ac _ _ hθ_nn hθ_lt.le hac_U).1
    refine ⟨hZ_pos, ?_, ?_⟩
    · rw [relEntropyRGDist_succ]
      exact isProbabilityMeasure_generalizedRenorm _ _ (by rwa [← relEntropyRGZ_succ])
    · rw [relEntropyRGDist_succ]
      exact generalizedRenorm_ac_right _ _ hθ_nn hθ_lt

/-- Positivity of `relEntropyRGZ H Q L σ lam i hi` at every level `i`. -/
theorem relEntropyRGZ_pos {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (Q : Measure (H.space ⟨0, NeZero.pos d⟩)) [IsProbabilityMeasure Q]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i) (lam : ℝ)
    (hexp : Integrable (fun x ↦ Real.exp (-(lam / σ ⟨0, NeZero.pos d⟩) * L x)) Q)
    (i : ℕ) (hi : i < d) :
    0 < relEntropyRGZ H Q L σ lam i hi :=
  (relEntropyRG_invariants H Q L hσ lam hexp i hi).1

/-- Every level-`i` renormalized distribution `relEntropyRGDist H Q L σ lam i hi` is a probability
measure. -/
theorem isProbabilityMeasure_relEntropyRGDist {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (Q : Measure (H.space ⟨0, NeZero.pos d⟩)) [IsProbabilityMeasure Q]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i) (lam : ℝ)
    (hexp : Integrable (fun x ↦ Real.exp (-(lam / σ ⟨0, NeZero.pos d⟩) * L x)) Q)
    (i : ℕ) (hi : i < d) :
    IsProbabilityMeasure (relEntropyRGDist H Q L σ lam i hi) :=
  (relEntropyRG_invariants H Q L hσ lam hexp i hi).2.1

/-- Every level-`i` renormalized distribution is absolutely continuous with respect to
`H.levelLaw Q i hi`. -/
theorem relEntropyRGDist_ac_levelLaw {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (Q : Measure (H.space ⟨0, NeZero.pos d⟩)) [IsProbabilityMeasure Q]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i) (lam : ℝ)
    (hexp : Integrable (fun x ↦ Real.exp (-(lam / σ ⟨0, NeZero.pos d⟩) * L x)) Q)
    (i : ℕ) (hi : i < d) :
    relEntropyRGDist H Q L σ lam i hi ≪ H.levelLaw Q i hi :=
  (relEntropyRG_invariants H Q L hσ lam hexp i hi).2.2

/-- At every step `i + 1 < d`, `relEntropyRGDist` at level `i + 1` is absolutely continuous with
respect to the coarse-grained pushforward `(relEntropyRGDist ... i _).map (H.map i hi)`. -/
theorem relEntropyRGDist_ac_map {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (Q : Measure (H.space ⟨0, NeZero.pos d⟩)) [IsProbabilityMeasure Q]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i) (lam : ℝ)
    (i : ℕ) (hi : i + 1 < d) :
    relEntropyRGDist H Q L σ lam (i + 1) hi ≪
      (relEntropyRGDist H Q L σ lam i (Nat.lt_of_succ_lt hi)).map (H.map i hi) := by
  rw [relEntropyRGDist_succ]
  have hw_pos : 0 < accumWeight σ (i + 1) hi := accumWeight_pos hσ (i + 1) hi
  have hθ_pos : 0 < accumWeight σ i (Nat.lt_of_succ_lt hi) / accumWeight σ (i + 1) hi :=
    div_pos (accumWeight_pos hσ i _) hw_pos
  have hθ_le : accumWeight σ i (Nat.lt_of_succ_lt hi) / accumWeight σ (i + 1) hi ≤ 1 :=
    (div_le_one hw_pos).mpr (accumWeight_lt_succ hσ i hi).le
  have := Measure.isFiniteMeasure_map (relEntropyRGDist H Q L σ lam i (Nat.lt_of_succ_lt hi))
    (H.map i hi)
  have := instIsFiniteMeasureLevelLaw H Q (i + 1) hi
  exact generalizedRenorm_ac_left _ _ hθ_pos hθ_le

/-- One-step backward conditional Markov kernel `P^{(i)}_{X^{(i)} | X^{(i+1)}}` obtained by
disintegrating `graphMeasure (H.map i hi) (relEntropyRGDist H Q L σ lam i _)`. -/
def relEntropyRGStepKernel {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (Q : Measure (H.space ⟨0, NeZero.pos d⟩)) [IsFiniteMeasure Q]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (lam : ℝ)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    (i : ℕ) (hi : i + 1 < d) :
    Kernel (H.space ⟨i + 1, hi⟩) (H.space ⟨i, Nat.lt_of_succ_lt hi⟩) :=
  (graphMeasure (H.map i hi)
    (relEntropyRGDist H Q L σ lam i (Nat.lt_of_succ_lt hi))).condKernel

instance instIsMarkovKernelRelEntropyRGStepKernel {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (Q : Measure (H.space ⟨0, NeZero.pos d⟩)) [IsFiniteMeasure Q]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (lam : ℝ)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    (i : ℕ) (hi : i + 1 < d) :
    IsMarkovKernel (relEntropyRGStepKernel H Q L σ lam i hi) := by
  rw [relEntropyRGStepKernel]; infer_instance

/-- Composite backward Markov kernel from level `k` down to level `0`. -/
def relEntropyRGKernel {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (Q : Measure (H.space ⟨0, NeZero.pos d⟩)) [IsFiniteMeasure Q]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (lam : ℝ)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)] :
    ∀ (k : ℕ) (hk : k < d),
      Kernel (H.space ⟨k, hk⟩) (H.space ⟨0, NeZero.pos d⟩)
  | 0, _ => Kernel.id
  | k + 1, hk =>
    (relEntropyRGKernel H Q L σ lam k (Nat.lt_of_succ_lt hk)) ∘ₖ
      (relEntropyRGStepKernel H Q L σ lam k hk)

instance instIsMarkovKernelRelEntropyRGKernel {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (Q : Measure (H.space ⟨0, NeZero.pos d⟩)) [IsFiniteMeasure Q]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (lam : ℝ)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)] :
    ∀ (k : ℕ) (hk : k < d), IsMarkovKernel (relEntropyRGKernel H Q L σ lam k hk)
  | 0, _ => by rw [relEntropyRGKernel]; infer_instance
  | k + 1, hk => by
    rw [relEntropyRGKernel]
    have := instIsMarkovKernelRelEntropyRGKernel H Q L σ lam k (Nat.lt_of_succ_lt hk)
    infer_instance

/-- Backward-disintegrated distribution
`P̃_X^{[λ]} = P^{(d-1)}_{X^{(d-1)}} P^{(d-2)}_{X^{(d-2)}|X^{(d-1)}} ⋯ P^{(0)}_{X^{(0)}|X^{(1)}}`. -/
def relEntropyRGDisintegratedLaw {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (Q : Measure (H.space ⟨0, NeZero.pos d⟩)) [IsProbabilityMeasure Q]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (lam : ℝ)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)] :
    Measure (H.space ⟨0, NeZero.pos d⟩) :=
  (relEntropyRGKernel H Q L σ lam (d - 1) (Nat.sub_lt (NeZero.pos d) zero_lt_one)) ∘ₘ
    (relEntropyRGDist H Q L σ lam (d - 1) (Nat.sub_lt (NeZero.pos d) zero_lt_one))

/-- Definitional unfolding of `relEntropyRGDisintegratedLaw`. -/
theorem relEntropyRGDisintegratedLaw_def {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (Q : Measure (H.space ⟨0, NeZero.pos d⟩)) [IsProbabilityMeasure Q]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (lam : ℝ)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)] :
    relEntropyRGDisintegratedLaw H Q L σ lam =
      (relEntropyRGKernel H Q L σ lam (d - 1) (Nat.sub_lt (NeZero.pos d) zero_lt_one)) ∘ₘ
        (relEntropyRGDist H Q L σ lam (d - 1) (Nat.sub_lt (NeZero.pos d) zero_lt_one)) := rfl

instance instIsFiniteMeasureRelEntropyRGDisintegratedLaw {d : ℕ} [NeZero d]
    (H : HierarchicalSystem d) (Q : Measure (H.space ⟨0, NeZero.pos d⟩))
    [IsProbabilityMeasure Q] (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (lam : ℝ)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)] :
    IsFiniteMeasure (relEntropyRGDisintegratedLaw H Q L σ lam) := by
  rw [relEntropyRGDisintegratedLaw_def]; infer_instance

/-- `relEntropyRGDisintegratedLaw H Q L σ lam` is a probability measure whenever `σ` is positive
and `exp(-(lam / σ_0) L)` is `Q`-integrable. -/
theorem isProbabilityMeasure_relEntropyRGDisintegratedLaw {d : ℕ} [NeZero d]
    (H : HierarchicalSystem d) (Q : Measure (H.space ⟨0, NeZero.pos d⟩))
    [IsProbabilityMeasure Q] (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) {σ : Fin d → ℝ}
    (hσ : ∀ i, 0 < σ i) (lam : ℝ)
    (hexp : Integrable (fun x ↦ Real.exp (-(lam / σ ⟨0, NeZero.pos d⟩) * L x)) Q)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)] :
    IsProbabilityMeasure (relEntropyRGDisintegratedLaw H Q L σ lam) := by
  rw [relEntropyRGDisintegratedLaw_def]
  have := isProbabilityMeasure_relEntropyRGDist H Q L hσ lam hexp (d - 1)
    (Nat.sub_lt (NeZero.pos d) zero_lt_one)
  infer_instance

private lemma graphMeasure_comp_condKernel {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    [StandardBorelSpace β] [Nonempty β] [StandardBorelSpace γ]
    {T : β → γ} (hT : Measurable T) (μ : Measure β) [IsFiniteMeasure μ]
    (ν : Measure γ) [IsFiniteMeasure ν] (hν : ν ≪ μ.map T) :
    let κ := (graphMeasure T μ).condKernel
    graphMeasure T (κ ∘ₘ ν) = ν ⊗ₘ κ := by
  intro κ
  have hgraph_prob : IsFiniteMeasure (graphMeasure T μ) := isFiniteMeasure_graphMeasure T μ
  let G : Set (γ × β) := {p | T p.2 = p.1}
  have hG : MeasurableSet G := measurableSet_eq_fun (hT.comp measurable_snd) measurable_fst
  have hmap_meas : Measurable (fun x ↦ (T x, x)) := hT.prodMk measurable_id
  have hG_null : graphMeasure T μ Gᶜ = 0 := by
    rw [graphMeasure_def, Measure.map_apply hmap_meas hG.compl]
    have hpre : (fun x ↦ (T x, x)) ⁻¹' Gᶜ = ∅ := by ext x; simp [G]
    rw [hpre, measure_empty]
  have hdis := (graphMeasure T μ).disintegrate κ
  have hae_G : ∀ᵐ p ∂(μ.map T ⊗ₘ κ), T p.2 = p.1 := by
    rw [← fst_graphMeasure hT μ, hdis, ae_iff]
    exact hG_null
  rw [Measure.ae_compProd_iff (p := fun p : γ × β ↦ T p.2 = p.1) hG] at hae_G
  have hae_ν : ∀ᵐ y ∂ν, κ y {x | T x ≠ y} = 0 := by
    rw [ae_iff]
    refine hν (ae_iff.mp ?_)
    filter_upwards [hae_G] with y hy
    simpa [ae_iff] using hy
  have hμ'_fin : IsFiniteMeasure (κ ∘ₘ ν) := inferInstance
  have hgraph'_fin : IsFiniteMeasure (graphMeasure T (κ ∘ₘ ν)) :=
    isFiniteMeasure_graphMeasure T (κ ∘ₘ ν)
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  have hpre : (fun x ↦ (T x, x)) ⁻¹' (s ×ˢ t) = T ⁻¹' s ∩ t := by ext x; simp
  rw [graphMeasure_def, Measure.map_apply hmap_meas (hs.prod ht), hpre,
    ← Measure.snd_compProd ν κ, Measure.snd_apply ((hT hs).inter ht),
    Measure.compProd_apply (measurable_snd ((hT hs).inter ht)),
    Measure.compProd_apply_prod hs ht, ← lintegral_indicator hs]
  refine lintegral_congr_ae ?_
  filter_upwards [hae_ν] with y hy
  change κ y (T ⁻¹' s ∩ t) = s.indicator (fun a ↦ κ a t) y
  by_cases hys : y ∈ s
  · rw [Set.indicator_of_mem hys]
    refine le_antisymm (measure_mono Set.inter_subset_right) ?_
    have hsub : t ⊆ (T ⁻¹' s ∩ t) ∪ {x | T x ≠ y} := by
      intro x hxt
      by_cases hTx : T x = y
      · exact Or.inl ⟨by simp [hTx, hys], hxt⟩
      · exact Or.inr hTx
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by simp [hy]))
  · rw [Set.indicator_of_notMem hys]
    have hsub : T ⁻¹' s ∩ t ⊆ {x | T x ≠ y} := fun x ⟨hxs, _⟩ hTx ↦ hys (hTx ▸ hxs)
    exact measure_mono_null hsub hy

private lemma kernel_id_comp {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    (Kernel.id : Kernel α α) ∘ₘ μ = μ := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
  have hid : (fun a : α ↦ (Kernel.id : Kernel α α) a s) = s.indicator 1 := by
    ext a; rw [Kernel.id_apply, Measure.dirac_apply' _ hs]
  rw [hid, lintegral_indicator_one hs]

private lemma levelLaw_relEntropyRGKernel_props {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (Q : Measure (H.space ⟨0, NeZero.pos d⟩)) [IsProbabilityMeasure Q]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i) (lam : ℝ)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)] :
    ∀ (k : ℕ) (hk : k < d) (ν : Measure (H.space ⟨k, hk⟩)) [IsFiniteMeasure ν],
      ν ≪ relEntropyRGDist H Q L σ lam k hk →
      let μ := (relEntropyRGKernel H Q L σ lam k hk) ∘ₘ ν
      (∀ (j : ℕ) (hj : j ≤ k),
        H.levelLaw μ j (lt_of_le_of_lt hj hk) ≪
          relEntropyRGDist H Q L σ lam j (lt_of_le_of_lt hj hk)) ∧
      (H.levelLaw μ k hk = ν) ∧
      (∀ (j : ℕ) (hj : j + 1 ≤ k),
        graphMeasure (H.map j (lt_of_le_of_lt hj hk))
            (H.levelLaw μ j (Nat.lt_of_succ_lt (lt_of_le_of_lt hj hk))) =
          H.levelLaw μ (j + 1) (lt_of_le_of_lt hj hk) ⊗ₘ
            relEntropyRGStepKernel H Q L σ lam j (lt_of_le_of_lt hj hk))
  | 0, h0, ν, _, hν => by
    have hμ : (relEntropyRGKernel H Q L σ lam 0 h0) ∘ₘ ν = ν := by
      rw [relEntropyRGKernel]
      exact kernel_id_comp ν
    refine ⟨fun j hj ↦ ?_, ?_, fun j hj ↦ absurd hj (by omega)⟩
    · have hj0 : j = 0 := by omega
      subst hj0
      rw [hμ, HierarchicalSystem.levelLaw_zero]
      exact hν
    · rw [hμ, HierarchicalSystem.levelLaw_zero]
  | k + 1, hk, ν, _, hν => by
    have hk' : k < d := Nat.lt_of_succ_lt hk
    let κ := relEntropyRGStepKernel H Q L σ lam k hk
    let ν' := κ ∘ₘ ν
    have hν_map : ν ≪ (relEntropyRGDist H Q L σ lam k hk').map (H.map k hk) :=
      hν.trans (relEntropyRGDist_ac_map H Q L hσ lam k hk)
    have hν'_ac : ν' ≪ relEntropyRGDist H Q L σ lam k hk' := by
      have hκ_base : κ ∘ₘ ((relEntropyRGDist H Q L σ lam k hk').map (H.map k hk)) =
          relEntropyRGDist H Q L σ lam k hk' := by
        dsimp only [κ, relEntropyRGStepKernel]
        rw [← fst_graphMeasure (H.measurable_map k hk), ← Measure.snd_compProd,
          Measure.disintegrate, snd_graphMeasure (H.measurable_map k hk)]
      rw [← hκ_base]
      exact Measure.AbsolutelyContinuous.comp_right hν_map κ
    have hμ_eq : (relEntropyRGKernel H Q L σ lam (k + 1) hk) ∘ₘ ν =
        (relEntropyRGKernel H Q L σ lam k hk') ∘ₘ ν' := by
      rw [relEntropyRGKernel, ← Measure.comp_assoc]
    obtain ⟨ih_ac, ih_eq, ih_graph⟩ :=
      levelLaw_relEntropyRGKernel_props H Q L hσ lam k hk' ν' hν'_ac
    have hgraph_top : graphMeasure (H.map k hk) ν' = ν ⊗ₘ κ :=
      graphMeasure_comp_condKernel (H.measurable_map k hk)
        (relEntropyRGDist H Q L σ lam k hk') ν hν_map
    have htop_fst :
        H.levelLaw ((relEntropyRGKernel H Q L σ lam (k + 1) hk) ∘ₘ ν) (k + 1) hk = ν := by
      rw [hμ_eq, HierarchicalSystem.levelLaw_succ, ih_eq,
        ← fst_graphMeasure (H.measurable_map k hk), hgraph_top, Measure.fst_compProd]
    refine ⟨fun j hj ↦ ?_, htop_fst, fun j hj ↦ ?_⟩
    · rcases eq_or_lt_of_le hj with rfl | hjlt
      · rwa [htop_fst]
      · have hjle : j ≤ k := Nat.lt_succ_iff.mp hjlt
        simpa only [hμ_eq] using ih_ac j hjle
    · rcases eq_or_lt_of_le hj with heq | hjlt
      · have hjk : j = k := Nat.succ.inj heq
        subst hjk
        rw [htop_fst]
        simpa only [hμ_eq, ih_eq] using hgraph_top
      · have hjle : j + 1 ≤ k := Nat.lt_succ_iff.mp hjlt
        simpa only [hμ_eq] using ih_graph j hjle

private lemma relEntropyRGDisintegratedLaw_levelLaw_last {d : ℕ} [NeZero d]
    (H : HierarchicalSystem d) (Q : Measure (H.space ⟨0, NeZero.pos d⟩))
    [IsProbabilityMeasure Q] (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) {σ : Fin d → ℝ}
    (hσ : ∀ i, 0 < σ i) (lam : ℝ)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)] :
    H.levelLaw (relEntropyRGDisintegratedLaw H Q L σ lam) (d - 1)
        (Nat.sub_lt (NeZero.pos d) zero_lt_one) =
      relEntropyRGDist H Q L σ lam (d - 1) (Nat.sub_lt (NeZero.pos d) zero_lt_one) :=
  (levelLaw_relEntropyRGKernel_props H Q L hσ lam (d - 1)
    (Nat.sub_lt (NeZero.pos d) zero_lt_one) _ Measure.AbsolutelyContinuous.rfl).2.1

private lemma relEntropyRGDisintegratedLaw_graphMeasure {d : ℕ} [NeZero d]
    (H : HierarchicalSystem d) (Q : Measure (H.space ⟨0, NeZero.pos d⟩))
    [IsProbabilityMeasure Q] (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) {σ : Fin d → ℝ}
    (hσ : ∀ i, 0 < σ i) (lam : ℝ)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    (j : ℕ) (hj : j + 1 < d) :
    graphMeasure (H.map j hj)
        (H.levelLaw (relEntropyRGDisintegratedLaw H Q L σ lam) j (Nat.lt_of_succ_lt hj)) =
      H.levelLaw (relEntropyRGDisintegratedLaw H Q L σ lam) (j + 1) hj ⊗ₘ
        relEntropyRGStepKernel H Q L σ lam j hj :=
  (levelLaw_relEntropyRGKernel_props H Q L hσ lam (d - 1)
    (Nat.sub_lt (NeZero.pos d) zero_lt_one) _ Measure.AbsolutelyContinuous.rfl).2.2 j
    (by omega)

private lemma condKLDivMap_relEntropyRGDisintegratedLaw_eq {d : ℕ} [NeZero d]
    (H : HierarchicalSystem d) (Q : Measure (H.space ⟨0, NeZero.pos d⟩))
    [IsProbabilityMeasure Q] (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) {σ : Fin d → ℝ}
    (hσ : ∀ i, 0 < σ i) (lam : ℝ)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    (P : Measure (H.space ⟨0, NeZero.pos d⟩)) [IsFiniteMeasure P]
    (j : ℕ) (hj : j + 1 < d)
    (hac : H.levelLaw P (j + 1) hj ≪
      H.levelLaw (relEntropyRGDisintegratedLaw H Q L σ lam) (j + 1) hj) :
    condKLDivMap (H.map j hj) (H.levelLaw P j (Nat.lt_of_succ_lt hj))
        (H.levelLaw (relEntropyRGDisintegratedLaw H Q L σ lam) j (Nat.lt_of_succ_lt hj)) =
      condKLDivMap (H.map j hj) (H.levelLaw P j (Nat.lt_of_succ_lt hj))
        (relEntropyRGDist H Q L σ lam j (Nat.lt_of_succ_lt hj)) := by
  let P_star := relEntropyRGDisintegratedLaw H Q L σ lam
  let P_j := H.levelLaw P j (Nat.lt_of_succ_lt hj)
  let P_star_j := H.levelLaw P_star j (Nat.lt_of_succ_lt hj)
  let P_rg_j := relEntropyRGDist H Q L σ lam j (Nat.lt_of_succ_lt hj)
  have := instIsFiniteMeasureLevelLaw H P j (Nat.lt_of_succ_lt hj)
  have := instIsFiniteMeasureLevelLaw H P_star j (Nat.lt_of_succ_lt hj)
  have hgraph' : graphMeasure (H.map j hj) P_star_j =
      (graphMeasure (H.map j hj) P_star_j).fst ⊗ₘ relEntropyRGStepKernel H Q L σ lam j hj := by
    rw [fst_graphMeasure (H.measurable_map j hj), ← HierarchicalSystem.levelLaw_succ]
    exact relEntropyRGDisintegratedLaw_graphMeasure H Q L hσ lam j hj
  have hae_cond : ∀ᵐ y ∂H.levelLaw P_star (j + 1) hj,
      (graphMeasure (H.map j hj) P_star_j).condKernel y =
        (graphMeasure (H.map j hj) P_rg_j).condKernel y := by
    have h := eq_condKernel_of_measure_eq_compProd
      (relEntropyRGStepKernel H Q L σ lam j hj) hgraph'
    rw [fst_graphMeasure (H.measurable_map j hj), ← HierarchicalSystem.levelLaw_succ] at h
    exact h.mono fun _ hy ↦ hy.symm
  rw [condKLDivMap_def, condKLDiv_def, condKLDivMap_def, condKLDiv_def,
    fst_graphMeasure (H.measurable_map j hj), ← HierarchicalSystem.levelLaw_succ]
  refine lintegral_congr_ae ?_
  filter_upwards [hac.ae_eq hae_cond] with y hy
  rw [hy]

end HierarchicalRelativeEntropyRG

/-! ### 2. Hierarchical relative entropy RG decomposition and optimality -/

section Optimality

/-- Finiteness of `hierKLDiv H σ (relEntropyRGDisintegratedLaw H Q L σ lam) Q` whenever `L` is
integrable against `relEntropyRGDisintegratedLaw H Q L σ lam`. -/
theorem hierKLDiv_relEntropyRGDisintegratedLaw_ne_top {d : ℕ} [NeZero d]
    (H : HierarchicalSystem d) (Q : Measure (H.space ⟨0, NeZero.pos d⟩))
    [IsProbabilityMeasure Q] (L : H.space ⟨0, NeZero.pos d⟩ → ℝ)
    {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i) (lam : ℝ)
    (hexp : Integrable (fun x ↦ Real.exp (-(lam / σ ⟨0, NeZero.pos d⟩) * L x)) Q)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    (hLP : Integrable L (relEntropyRGDisintegratedLaw H Q L σ lam)) :
    hierKLDiv H σ (relEntropyRGDisintegratedLaw H Q L σ lam) Q ≠ ⊤ := by
  let P_star := relEntropyRGDisintegratedLaw H Q L σ lam
  have hprob_star : IsProbabilityMeasure P_star :=
    isProbabilityMeasure_relEntropyRGDisintegratedLaw H Q L hσ lam hexp
  have hback : ∀ (m k : ℕ) (hk : k < d), d - 1 - k = m →
      InformationTheory.klDiv (H.levelLaw P_star k hk) (relEntropyRGDist H Q L σ lam k hk) ≠ ⊤ ∧
      (∀ (j : ℕ) (hj1 : j + 1 < d), k < j + 1 →
        InformationTheory.klDiv (H.levelLaw P_star (j + 1) hj1)
          (H.levelLaw Q (j + 1) hj1) ≠ ⊤) := by
    intro m
    induction m with
    | zero =>
      intro k hk hkm
      obtain rfl : k = d - 1 := by omega
      refine ⟨?_, fun j hj1 hlt ↦ absurd hlt (by omega)⟩
      rw [relEntropyRGDisintegratedLaw_levelLaw_last H Q L hσ lam]
      have := isProbabilityMeasure_relEntropyRGDist H Q L hσ lam hexp (d - 1)
        (Nat.sub_lt (NeZero.pos d) zero_lt_one)
      rw [InformationTheory.klDiv_self]
      exact ENNReal.zero_ne_top
    | succ m ih =>
      intro k hk hkm
      have hk1 : k + 1 < d := by omega
      obtain ⟨hkl_k1, ih_Q⟩ := ih (k + 1) hk1 (by omega)
      have hprob_Pk1 : IsProbabilityMeasure (H.levelLaw P_star (k + 1) hk1) :=
        instIsProbabilityMeasureLevelLaw H P_star (k + 1) hk1
      let U := (relEntropyRGDist H Q L σ lam k hk).map (H.map k hk1)
      let Q_next := H.levelLaw Q (k + 1) hk1
      have hprob_Uk : IsProbabilityMeasure U := by
        have := isProbabilityMeasure_relEntropyRGDist H Q L hσ lam hexp k hk
        infer_instance
      have hprob_Qk1 : IsProbabilityMeasure Q_next :=
        instIsProbabilityMeasureLevelLaw H Q (k + 1) hk1
      have hw_pos : 0 < accumWeight σ (k + 1) hk1 := accumWeight_pos hσ (k + 1) hk1
      let θ := accumWeight σ k hk / accumWeight σ (k + 1) hk1
      have hθ_pos : 0 < θ := div_pos (accumWeight_pos hσ k hk) hw_pos
      have hθ_lt : θ < 1 := (div_lt_one hw_pos).mpr (accumWeight_lt_succ hσ k hk1)
      have hZ_pos : 0 < generalizedRenormZ U Q_next θ := by
        rw [← relEntropyRGZ_succ]
        exact relEntropyRGZ_pos H Q L hσ lam hexp (k + 1) hk1
      have hmix := tilted_renyi_kl_mixture_ennreal (H.levelLaw P_star (k + 1) hk1)
        U Q_next ⟨hθ_pos.le, hθ_lt.le⟩ hZ_pos
      rw [← relEntropyRGDist_succ] at hmix
      have hrhs_ne : InformationTheory.klDiv (H.levelLaw P_star (k + 1) hk1)
          (relEntropyRGDist H Q L σ lam (k + 1) hk1) +
          ENNReal.ofReal (-Real.log (generalizedRenormZ U Q_next θ)) ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨hkl_k1, ENNReal.ofReal_ne_top⟩
      rw [← hmix, ENNReal.add_ne_top] at hrhs_ne
      have hkl_Uk : InformationTheory.klDiv (H.levelLaw P_star (k + 1) hk1) U ≠ ⊤ := by
        intro htop
        rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hθ_pos).ne'] at hrhs_ne
        exact hrhs_ne.1 rfl
      have hkl_Qk1 : InformationTheory.klDiv (H.levelLaw P_star (k + 1) hk1) Q_next ≠ ⊤ := by
        intro htop
        rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (sub_pos.mpr hθ_lt)).ne'] at hrhs_ne
        exact hrhs_ne.2 rfl
      have hac_k1 : H.levelLaw P_star (k + 1) hk1 ≪
          H.levelLaw P_star (k + 1) hk1 := Measure.AbsolutelyContinuous.rfl
      have hcond0 : condKLDivMap (H.map k hk1)
          (H.levelLaw P_star k hk)
          (relEntropyRGDist H Q L σ lam k hk) = 0 := by
        rw [← condKLDivMap_relEntropyRGDisintegratedLaw_eq H Q L hσ lam P_star k hk1 hac_k1,
          condKLDivMap_def, condKLDiv_self]
      have hkl_k : InformationTheory.klDiv (H.levelLaw P_star k hk)
          (relEntropyRGDist H Q L σ lam k hk) ≠ ⊤ := by
        have := instIsFiniteMeasureLevelLaw H P_star k hk
        rw [chain_rule_klDivMap (H.measurable_map k hk1), ← HierarchicalSystem.levelLaw_succ,
          hcond0, add_zero]
        exact hkl_Uk
      refine ⟨hkl_k, fun j hj1 hlt ↦ ?_⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with heq | hlt'
      · subst heq
        exact hkl_Qk1
      · exact ih_Q j hj1 (by omega)
  obtain ⟨hkl0, hkl_pos⟩ := hback (d - 1) 0 (NeZero.pos d) rfl
  have hkl0' : InformationTheory.klDiv P_star
      (Q.tilted (fun x ↦ -(lam / σ ⟨0, NeZero.pos d⟩) * L x)) ≠ ⊤ := by
    simpa only [HierarchicalSystem.levelLaw_zero, relEntropyRGDist_zero] using hkl0
  have hkl_Q0 : InformationTheory.klDiv P_star Q ≠ ⊤ :=
    klDiv_ne_top_of_klDiv_tilted_ne_top P_star Q (lam / σ ⟨0, NeZero.pos d⟩) hexp hLP hkl0'
  rw [hierKLDiv_ne_top_iff H hσ]
  rintro ⟨_ | j, hj⟩
  · simpa only [HierarchicalSystem.levelLaw_zero] using hkl_Q0
  · exact hkl_pos j hj (by omega)

private lemma hier_rg_forward_induction {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (Q : Measure (H.space ⟨0, NeZero.pos d⟩)) [IsProbabilityMeasure Q]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ)
    {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i) (lam : ℝ)
    (hexp : Integrable (fun x ↦ Real.exp (-(lam / σ ⟨0, NeZero.pos d⟩) * L x)) Q)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    (P : Measure (H.space ⟨0, NeZero.pos d⟩)) [IsProbabilityMeasure P]
    (hLP : Integrable L P)
    (hlev_fin : ∀ i : Fin d,
      InformationTheory.klDiv (H.levelLaw P i.1 i.2) (H.levelLaw Q i.1 i.2) ≠ ⊤) :
    ∀ (k : ℕ) (hk : k < d),
      InformationTheory.klDiv (H.levelLaw P k hk) (relEntropyRGDist H Q L σ lam k hk) ≠ ⊤ ∧
      (∀ (j : ℕ) (hj : j + 1 ≤ k),
        condKLDivMap (H.map j (lt_of_le_of_lt hj hk))
          (H.levelLaw P j (Nat.lt_of_succ_lt (lt_of_le_of_lt hj hk)))
          (relEntropyRGDist H Q L σ lam j (Nat.lt_of_succ_lt (lt_of_le_of_lt hj hk))) ≠ ⊤) ∧
      (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 ≤ k),
          σ i * klDivReal (H.levelLaw P i.1 i.2) (H.levelLaw Q i.1 i.2)) +
          lam * ∫ x, L x ∂P =
        accumWeight σ k hk *
            klDivReal (H.levelLaw P k hk) (relEntropyRGDist H Q L σ lam k hk) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin (d - 1) ↦ j.1 < k),
            accumWeight σ j.1 (by omega) *
              condKLDivMapReal (H.map j.1 (by omega)) (H.levelLaw P j.1 _)
                (relEntropyRGDist H Q L σ lam j.1 _)) -
          (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 ≤ k),
            accumWeight σ i.1 i.2 * Real.log (relEntropyRGZ H Q L σ lam i.1 i.2))
  | 0, h0 => by
    have hfilt0 : Finset.univ.filter (fun i : Fin d ↦ i.1 ≤ 0) = {⟨0, h0⟩} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]; omega
    have hfilt_empty : Finset.univ.filter (fun j : Fin (d - 1) ↦ j.1 < 0) = ∅ := by
      ext j; simp
    have hfin0 : InformationTheory.klDiv P Q ≠ ⊤ := by
      simpa only [HierarchicalSystem.levelLaw_zero] using hlev_fin ⟨0, h0⟩
    have hfin_tilt : InformationTheory.klDiv P
        (Q.tilted (fun x ↦ -(lam / σ ⟨0, h0⟩) * L x)) ≠ ⊤ :=
      klDiv_tilted_ne_top_of_klDiv_ne_top P Q (lam / σ ⟨0, h0⟩) hexp hLP hfin0
    have hgibbs := gibbs_relative_entropy_real P Q (lam / σ ⟨0, h0⟩) hexp hLP hfin0
    refine ⟨?_, fun j hj ↦ absurd hj (by omega), ?_⟩
    · simpa only [HierarchicalSystem.levelLaw_zero, relEntropyRGDist_zero] using hfin_tilt
    · rw [hfilt0, hfilt_empty, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_empty,
        add_zero, accumWeight_zero, HierarchicalSystem.levelLaw_zero,
        HierarchicalSystem.levelLaw_zero, relEntropyRGDist_zero, relEntropyRGZ_zero]
      have hmul := congrArg (fun t ↦ σ ⟨0, h0⟩ * t) hgibbs
      have hσ_ne : σ ⟨0, h0⟩ ≠ 0 := (hσ ⟨0, h0⟩).ne'
      calc
        σ ⟨0, h0⟩ * klDivReal P Q + lam * ∫ x, L x ∂P
          = σ ⟨0, h0⟩ * (klDivReal P Q + (lam / σ ⟨0, h0⟩) * ∫ x, L x ∂P) := by
            rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hσ_ne]
        _ = σ ⟨0, h0⟩ * (klDivReal P (Q.tilted (fun x ↦ -(lam / σ ⟨0, h0⟩) * L x)) -
              Real.log (∫ x, Real.exp (-(lam / σ ⟨0, h0⟩) * L x) ∂Q)) := hmul
        _ = σ ⟨0, h0⟩ * klDivReal P (Q.tilted (fun x ↦ -(lam / σ ⟨0, h0⟩) * L x)) -
              σ ⟨0, h0⟩ * Real.log (∫ x, Real.exp (-(lam / σ ⟨0, h0⟩) * L x) ∂Q) := by ring
  | k + 1, hk => by
    have hk' : k < d := Nat.lt_of_succ_lt hk
    obtain ⟨ih_kl, ih_cond, ih_id⟩ :=
      hier_rg_forward_induction H Q L hσ lam hexp P hLP hlev_fin k hk'
    have hfin_Pk : IsFiniteMeasure (H.levelLaw P k hk') := instIsFiniteMeasureLevelLaw H P k hk'
    have hchain_enn := chain_rule_klDivMap (H.measurable_map k hk)
      (H.levelLaw P k hk') (relEntropyRGDist H Q L σ lam k hk')
    have hkl_Uk : InformationTheory.klDiv (H.levelLaw P (k + 1) hk)
        ((relEntropyRGDist H Q L σ lam k hk').map (H.map k hk)) ≠ ⊤ := by
      rw [HierarchicalSystem.levelLaw_succ]
      rw [hchain_enn, ENNReal.add_ne_top] at ih_kl
      exact ih_kl.1
    have hcond_k : condKLDivMap (H.map k hk) (H.levelLaw P k hk')
        (relEntropyRGDist H Q L σ lam k hk') ≠ ⊤ := by
      rw [hchain_enn, ENNReal.add_ne_top] at ih_kl
      exact ih_kl.2
    have hchain_real := chain_rule_klDivMapReal (H.measurable_map k hk) ih_kl
    rw [← HierarchicalSystem.levelLaw_succ] at hchain_real
    have hprob_Pk1 : IsProbabilityMeasure (H.levelLaw P (k + 1) hk) :=
      instIsProbabilityMeasureLevelLaw H P (k + 1) hk
    have hprob_Uk : IsProbabilityMeasure
        ((relEntropyRGDist H Q L σ lam k hk').map (H.map k hk)) := by
      have := isProbabilityMeasure_relEntropyRGDist H Q L hσ lam hexp k hk'
      infer_instance
    have hprob_Qk1 : IsProbabilityMeasure (H.levelLaw Q (k + 1) hk) :=
      instIsProbabilityMeasureLevelLaw H Q (k + 1) hk
    have hw_pos : 0 < accumWeight σ (k + 1) hk := accumWeight_pos hσ (k + 1) hk
    let θ := accumWeight σ k hk' / accumWeight σ (k + 1) hk
    have hθ_nn : 0 ≤ θ := div_nonneg (accumWeight_nonneg (fun i ↦ (hσ i).le) k hk') hw_pos.le
    have hθ_lt : θ < 1 := (div_lt_one hw_pos).mpr (accumWeight_lt_succ hσ k hk)
    have hkl_Qk1 : InformationTheory.klDiv (H.levelLaw P (k + 1) hk)
        (H.levelLaw Q (k + 1) hk) ≠ ⊤ := hlev_fin ⟨k + 1, hk⟩
    have hkl_Pk1 : InformationTheory.klDiv (H.levelLaw P (k + 1) hk)
        (relEntropyRGDist H Q L σ lam (k + 1) hk) ≠ ⊤ := by
      rw [relEntropyRGDist_succ]
      exact klDiv_generalizedRenorm_ne_top _ _ _ ⟨hθ_nn, hθ_lt.le⟩ hkl_Uk hkl_Qk1
    have hmix_real := tilted_renyi_kl_mixture_real (H.levelLaw P (k + 1) hk)
      ((relEntropyRGDist H Q L σ lam k hk').map (H.map k hk))
      (H.levelLaw Q (k + 1) hk) ⟨hθ_nn, hθ_lt.le⟩ hkl_Uk hkl_Qk1
    rw [← relEntropyRGDist_succ, ← relEntropyRGZ_succ] at hmix_real
    have h1_sub_θ : 1 - θ = σ ⟨k + 1, hk⟩ / accumWeight σ (k + 1) hk := by
      dsimp only [θ]
      rw [one_sub_div hw_pos.ne', accumWeight_succ]
      ring
    have hmix_scaled : accumWeight σ k hk' *
        klDivReal (H.levelLaw P (k + 1) hk)
          ((relEntropyRGDist H Q L σ lam k hk').map (H.map k hk)) +
        σ ⟨k + 1, hk⟩ * klDivReal (H.levelLaw P (k + 1) hk) (H.levelLaw Q (k + 1) hk) =
        accumWeight σ (k + 1) hk *
          klDivReal (H.levelLaw P (k + 1) hk) (relEntropyRGDist H Q L σ lam (k + 1) hk) -
          accumWeight σ (k + 1) hk * Real.log (relEntropyRGZ H Q L σ lam (k + 1) hk) := by
      have hmul := congrArg (fun t ↦ accumWeight σ (k + 1) hk * t) hmix_real
      rw [h1_sub_θ] at hmul
      have hne := hw_pos.ne'
      calc
        accumWeight σ k hk' *
            klDivReal (H.levelLaw P (k + 1) hk)
              ((relEntropyRGDist H Q L σ lam k hk').map (H.map k hk)) +
            σ ⟨k + 1, hk⟩ * klDivReal (H.levelLaw P (k + 1) hk) (H.levelLaw Q (k + 1) hk)
          = accumWeight σ (k + 1) hk *
              (θ * klDivReal (H.levelLaw P (k + 1) hk)
                ((relEntropyRGDist H Q L σ lam k hk').map (H.map k hk)) +
              (σ ⟨k + 1, hk⟩ / accumWeight σ (k + 1) hk) *
                klDivReal (H.levelLaw P (k + 1) hk) (H.levelLaw Q (k + 1) hk)) := by
            dsimp only [θ]
            rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hne, ← mul_assoc,
              mul_div_cancel₀ _ hne]
        _ = accumWeight σ (k + 1) hk *
              (klDivReal (H.levelLaw P (k + 1) hk) (relEntropyRGDist H Q L σ lam (k + 1) hk) -
                Real.log (relEntropyRGZ H Q L σ lam (k + 1) hk)) := hmul
        _ = _ := by ring
    have hfilt_le : Finset.univ.filter (fun i : Fin d ↦ i.1 ≤ k + 1) =
        insert ⟨k + 1, hk⟩ (Finset.univ.filter (fun i : Fin d ↦ i.1 ≤ k)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hk_sub : k < d - 1 := by omega
    have hfilt_lt : Finset.univ.filter (fun j : Fin (d - 1) ↦ j.1 < k + 1) =
        insert ⟨k, hk_sub⟩ (Finset.univ.filter (fun j : Fin (d - 1) ↦ j.1 < k)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    refine ⟨hkl_Pk1, fun j hj ↦ ?_, ?_⟩
    · rcases eq_or_lt_of_le hj with heq | hlt
      · have hjk : j = k := Nat.succ.inj heq
        subst hjk
        exact hcond_k
      · exact ih_cond j (Nat.lt_succ_iff.mp hlt)
    · rw [hfilt_le, hfilt_lt, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_insert (by simp)]
      have hlhs : σ ⟨k + 1, hk⟩ * klDivReal (H.levelLaw P (k + 1) hk) (H.levelLaw Q (k + 1) hk) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 ≤ k),
            σ i * klDivReal (H.levelLaw P i.1 i.2) (H.levelLaw Q i.1 i.2)) +
          lam * ∫ x, L x ∂P =
          σ ⟨k + 1, hk⟩ * klDivReal (H.levelLaw P (k + 1) hk) (H.levelLaw Q (k + 1) hk) +
            ((∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 ≤ k),
              σ i * klDivReal (H.levelLaw P i.1 i.2) (H.levelLaw Q i.1 i.2)) +
              lam * ∫ x, L x ∂P) := by ring
      rw [hlhs, ih_id, hchain_real]
      linarith

/-- **Hierarchical relative entropy RG decomposition**: for positive hierarchical weights
`σ i > 0`, probability measure `P` with `Integrable L P` and `hierKLDiv H σ P Q ≠ ⊤`,
`hierKLDiv H σ P (relEntropyRGDisintegratedLaw H Q L σ lam) ≠ ⊤` and
`hierKLDivReal H σ P Q + lam * E_P[L] = hierKLDivReal H σ P P_star - ∑ i, \bar{σ}_i log Z_i`. -/
theorem hierarchical_relative_entropy_rg {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (Q : Measure (H.space ⟨0, NeZero.pos d⟩)) [IsProbabilityMeasure Q]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (hσ : ∀ i, 0 < σ i) (lam : ℝ)
    (hexp : Integrable (fun x ↦ Real.exp (-(lam / σ ⟨0, NeZero.pos d⟩) * L x)) Q)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    (P : Measure (H.space ⟨0, NeZero.pos d⟩)) [IsProbabilityMeasure P]
    (hLP : Integrable L P) (hfin : hierKLDiv H σ P Q ≠ ⊤) :
    hierKLDiv H σ P (relEntropyRGDisintegratedLaw H Q L σ lam) ≠ ⊤ ∧
      hierKLDivReal H σ P Q + lam * ∫ x, L x ∂P =
        hierKLDivReal H σ P (relEntropyRGDisintegratedLaw H Q L σ lam) -
          ∑ i : Fin d, accumWeight σ i.1 i.2 * Real.log (relEntropyRGZ H Q L σ lam i.1 i.2) := by
  let P_star := relEntropyRGDisintegratedLaw H Q L σ lam
  have hlev_fin := (hierKLDiv_ne_top_iff H hσ P Q).mp hfin
  obtain ⟨hkl_last, hcond_fin, hid⟩ := hier_rg_forward_induction H Q L hσ lam hexp P hLP
    hlev_fin (d - 1) (Nat.sub_lt (NeZero.pos d) zero_lt_one)
  have hfilt_all : Finset.univ.filter (fun i : Fin d ↦ i.1 ≤ d - 1) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  have hfilt_lt : Finset.univ.filter (fun j : Fin (d - 1) ↦ j.1 < d - 1) = Finset.univ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  rw [hfilt_all, hfilt_lt] at hid
  have hback_kl : ∀ (m k : ℕ) (hk : k < d), d - 1 - k = m →
      InformationTheory.klDiv (H.levelLaw P k hk) (H.levelLaw P_star k hk) ≠ ⊤ := by
    intro m
    induction m with
    | zero =>
      intro k hk hkm
      obtain rfl : k = d - 1 := by omega
      rw [relEntropyRGDisintegratedLaw_levelLaw_last H Q L hσ lam]
      exact hkl_last
    | succ m ih =>
      intro k hk hkm
      have hk1 : k + 1 < d := by omega
      have hkl_k1 := ih (k + 1) hk1 (by omega)
      have hac_k1 : H.levelLaw P (k + 1) hk1 ≪ H.levelLaw P_star (k + 1) hk1 :=
        (InformationTheory.klDiv_ne_top_iff.mp hkl_k1).1
      have hcond_ne : condKLDivMap (H.map k hk1) (H.levelLaw P k hk)
          (H.levelLaw P_star k hk) ≠ ⊤ := by
        rw [condKLDivMap_relEntropyRGDisintegratedLaw_eq H Q L hσ lam P k hk1 hac_k1]
        exact hcond_fin k (by omega)
      have := instIsFiniteMeasureLevelLaw H P k hk
      have := instIsFiniteMeasureLevelLaw H P_star k hk
      rw [chain_rule_klDivMap (H.measurable_map k hk1), ← HierarchicalSystem.levelLaw_succ,
        ← HierarchicalSystem.levelLaw_succ]
      exact ENNReal.add_ne_top.mpr ⟨hkl_k1, hcond_ne⟩
  have hcond_eq_all : ∀ j : Fin (d - 1),
      condKLDivMap (H.map j.1 (by omega)) (H.levelLaw P j.1 _) (H.levelLaw P_star j.1 _) =
        condKLDivMap (H.map j.1 (by omega)) (H.levelLaw P j.1 _)
          (relEntropyRGDist H Q L σ lam j.1 _) := by
    intro j
    have hkl_j1 := hback_kl (d - 1 - (j.1 + 1)) (j.1 + 1) (by omega) rfl
    exact condKLDivMap_relEntropyRGDisintegratedLaw_eq H Q L hσ lam P j.1 (by omega)
      (InformationTheory.klDiv_ne_top_iff.mp hkl_j1).1
  have hfin_star : hierKLDiv H σ P P_star ≠ ⊤ := by
    rw [hierKLDiv_eq_sum_condKLDivMap H (fun i ↦ (hσ i).le) P P_star]
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.sum_ne_top.mpr fun j _ ↦ ?_, ?_⟩
    · refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
      rw [hcond_eq_all j]
      exact hcond_fin j.1 (by omega)
    · refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
      rw [relEntropyRGDisintegratedLaw_levelLaw_last H Q L hσ lam]
      exact hkl_last
  refine ⟨hfin_star, ?_⟩
  rw [hierKLDivReal_eq_sum H (fun i ↦ (hσ i).le) hlev_fin, hid,
    hierKLDivReal_eq_sum_condKLDivMap H hσ hfin_star]
  have hlast_real : klDivReal (H.levelLaw P (d - 1) (Nat.sub_lt (NeZero.pos d) zero_lt_one))
      (H.levelLaw P_star (d - 1) (Nat.sub_lt (NeZero.pos d) zero_lt_one)) =
      klDivReal (H.levelLaw P (d - 1) (Nat.sub_lt (NeZero.pos d) zero_lt_one))
        (relEntropyRGDist H Q L σ lam (d - 1) (Nat.sub_lt (NeZero.pos d) zero_lt_one)) := by
    rw [relEntropyRGDisintegratedLaw_levelLaw_last H Q L hσ lam]
  have hsum_cond : (∑ j : Fin (d - 1),
      accumWeight σ j.1 (by omega) *
        condKLDivMapReal (H.map j.1 (by omega)) (H.levelLaw P j.1 _) (H.levelLaw P_star j.1 _)) =
      ∑ j : Fin (d - 1),
        accumWeight σ j.1 (by omega) *
          condKLDivMapReal (H.map j.1 (by omega)) (H.levelLaw P j.1 _)
            (relEntropyRGDist H Q L σ lam j.1 _) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [condKLDivMapReal_def, condKLDivMapReal_def, hcond_eq_all j]
  rw [hlast_real, hsum_cond]
  ring

/-- **Variational lower bound**: for positive weights `σ i > 0` and any probability measure `P`
with `Integrable L P` and `hierKLDiv H σ P Q ≠ ⊤`,
`-∑ i, \bar{σ}_i log Z_i ≤ hierKLDivReal H σ P Q + lam * E_P[L]`. -/
theorem hierKLDivReal_add_expect_ge {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (Q : Measure (H.space ⟨0, NeZero.pos d⟩)) [IsProbabilityMeasure Q]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (hσ : ∀ i, 0 < σ i) (lam : ℝ)
    (hexp : Integrable (fun x ↦ Real.exp (-(lam / σ ⟨0, NeZero.pos d⟩) * L x)) Q)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    (P : Measure (H.space ⟨0, NeZero.pos d⟩)) [IsProbabilityMeasure P]
    (hLP : Integrable L P) (hfin : hierKLDiv H σ P Q ≠ ⊤) :
    -∑ i : Fin d, accumWeight σ i.1 i.2 * Real.log (relEntropyRGZ H Q L σ lam i.1 i.2) ≤
      hierKLDivReal H σ P Q + lam * ∫ x, L x ∂P := by
  have hid := (hierarchical_relative_entropy_rg H Q L σ hσ lam hexp P hLP hfin).2
  have hnn := hierKLDivReal_nonneg H σ P (relEntropyRGDisintegratedLaw H Q L σ lam)
  linarith

/-- **Unique variational minimizer characterization**: under positive weights `σ i > 0`,
`Integrable L P`, and `hierKLDiv H σ P Q ≠ ⊤`, equality
`hierKLDivReal H σ P Q + lam * E_P[L] = -∑ i, \bar{σ}_i log Z_i` holds if and only if
`P = relEntropyRGDisintegratedLaw H Q L σ lam`. -/
theorem hierKLDivReal_add_expect_eq_iff {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (Q : Measure (H.space ⟨0, NeZero.pos d⟩)) [IsProbabilityMeasure Q]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (hσ : ∀ i, 0 < σ i) (lam : ℝ)
    (hexp : Integrable (fun x ↦ Real.exp (-(lam / σ ⟨0, NeZero.pos d⟩) * L x)) Q)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    (P : Measure (H.space ⟨0, NeZero.pos d⟩)) [IsProbabilityMeasure P]
    (hLP : Integrable L P) (hfin : hierKLDiv H σ P Q ≠ ⊤) :
    hierKLDivReal H σ P Q + lam * ∫ x, L x ∂P =
        -∑ i : Fin d, accumWeight σ i.1 i.2 * Real.log (relEntropyRGZ H Q L σ lam i.1 i.2) ↔
      P = relEntropyRGDisintegratedLaw H Q L σ lam := by
  obtain ⟨hfin_star, hid⟩ := hierarchical_relative_entropy_rg H Q L σ hσ lam hexp P hLP hfin
  have := isProbabilityMeasure_relEntropyRGDisintegratedLaw H Q L hσ lam hexp
  rw [hid, sub_eq_neg_self, hierKLDivReal_eq_zero_iff H hσ hfin_star]

/-- **Optimal Lagrange multiplier stationarity condition**: if `exp(-(lam / σ_0) L)` is
`Q`-integrable in a neighborhood of `lamStar`, `L` is integrable with mean `μ` under
`relEntropyRGDisintegratedLaw H Q L σ lamStar`, and `Φ(lam) = ∑ i, \bar{σ}_i log Z_i(lam)` is
differentiable at `lamStar`, then `HasDerivAt Φ (-μ) lamStar`. -/
theorem relEntropy_optimal_lambda_deriv_cond {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (Q : Measure (H.space ⟨0, NeZero.pos d⟩)) [IsProbabilityMeasure Q]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (hσ : ∀ i, 0 < σ i)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    (lamStar μ : ℝ)
    (hexp : ∀ᶠ lam in 𝓝 lamStar,
      Integrable (fun x ↦ Real.exp (-(lam / σ ⟨0, NeZero.pos d⟩) * L x)) Q)
    (hLP_star : Integrable L (relEntropyRGDisintegratedLaw H Q L σ lamStar))
    (hdiff : DifferentiableAt ℝ
      (fun lam ↦ ∑ i : Fin d,
        accumWeight σ i.1 i.2 * Real.log (relEntropyRGZ H Q L σ lam i.1 i.2)) lamStar)
    (hmean : ∫ x, L x ∂(relEntropyRGDisintegratedLaw H Q L σ lamStar) = μ) :
    HasDerivAt
      (fun lam ↦ ∑ i : Fin d,
        accumWeight σ i.1 i.2 * Real.log (relEntropyRGZ H Q L σ lam i.1 i.2))
      (-μ) lamStar := by
  have hexp_star : Integrable (fun x ↦ Real.exp (-(lamStar / σ ⟨0, NeZero.pos d⟩) * L x)) Q :=
    hexp.self_of_nhds
  let P_star := relEntropyRGDisintegratedLaw H Q L σ lamStar
  have hprob_star : IsProbabilityMeasure P_star :=
    isProbabilityMeasure_relEntropyRGDisintegratedLaw H Q L hσ lamStar hexp_star
  have hfin_star : hierKLDiv H σ P_star Q ≠ ⊤ :=
    hierKLDiv_relEntropyRGDisintegratedLaw_ne_top H Q L hσ lamStar hexp_star hLP_star
  let Φ : ℝ → ℝ := fun lam ↦
    ∑ i : Fin d, accumWeight σ i.1 i.2 * Real.log (relEntropyRGZ H Q L σ lam i.1 i.2)
  let g : ℝ → ℝ := fun lam ↦ hierKLDivReal H σ P_star Q + lam * μ + Φ lam
  have hg_at : g lamStar = 0 := by
    have hid := (hierarchical_relative_entropy_rg H Q L σ hσ lamStar
      hexp_star P_star hLP_star hfin_star).2
    dsimp only [g, Φ]
    rw [← hmean, hid, hierKLDivReal_self]
    ring
  have hmin : IsLocalMin g lamStar := by
    filter_upwards [hexp] with lam hlam_exp
    have hge := hierKLDivReal_add_expect_ge H Q L σ hσ lam hlam_exp P_star hLP_star hfin_star
    rw [hg_at]
    dsimp only [g, Φ]
    rw [← hmean]
    linarith
  have hg_deriv : HasDerivAt g (0 + 1 * μ + deriv Φ lamStar) lamStar :=
    ((hasDerivAt_const lamStar (hierKLDivReal H σ P_star Q)).add
      ((hasDerivAt_id lamStar).mul_const μ)).add hdiff.hasDerivAt
  have hzero : 0 + 1 * μ + deriv Φ lamStar = 0 := hmin.hasDerivAt_eq_zero hg_deriv
  have hderiv_eq : deriv Φ lamStar = -μ := by linarith
  exact hderiv_eq ▸ hdiff.hasDerivAt

/-- Derivative form of the stationarity condition for the optimal Lagrange multiplier `lamStar`:
`deriv (fun lam ↦ ∑ i, \bar{σ}_i log Z_i(lam)) lamStar = -μ`. -/
theorem relEntropy_optimal_lambda_deriv_eq {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (Q : Measure (H.space ⟨0, NeZero.pos d⟩)) [IsProbabilityMeasure Q]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (hσ : ∀ i, 0 < σ i)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    (lamStar μ : ℝ)
    (hexp : ∀ᶠ lam in 𝓝 lamStar,
      Integrable (fun x ↦ Real.exp (-(lam / σ ⟨0, NeZero.pos d⟩) * L x)) Q)
    (hLP_star : Integrable L (relEntropyRGDisintegratedLaw H Q L σ lamStar))
    (hdiff : DifferentiableAt ℝ
      (fun lam ↦ ∑ i : Fin d,
        accumWeight σ i.1 i.2 * Real.log (relEntropyRGZ H Q L σ lam i.1 i.2)) lamStar)
    (hmean : ∫ x, L x ∂(relEntropyRGDisintegratedLaw H Q L σ lamStar) = μ) :
    deriv
      (fun lam ↦ ∑ i : Fin d,
        accumWeight σ i.1 i.2 * Real.log (relEntropyRGZ H Q L σ lam i.1 i.2))
      lamStar = -μ :=
  (relEntropy_optimal_lambda_deriv_cond H Q L σ hσ lamStar μ hexp hLP_star hdiff hmean).deriv

/-- **Global variational optimality (`IsMinOn`)**: when `L` is integrable under
`relEntropyRGDisintegratedLaw H Q L σ lam`, the backward-disintegrated distribution minimizes
`P ↦ hierKLDivReal H σ P Q + lam * ∫ x, L x ∂P` over all probability measures `P` with
`Integrable L P` and `hierKLDiv H σ P Q ≠ ⊤`. -/
theorem isMinOn_hierKLDivReal_add_expect {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (Q : Measure (H.space ⟨0, NeZero.pos d⟩)) [IsProbabilityMeasure Q]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (hσ : ∀ i, 0 < σ i) (lam : ℝ)
    (hexp : Integrable (fun x ↦ Real.exp (-(lam / σ ⟨0, NeZero.pos d⟩) * L x)) Q)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    (hLP_star : Integrable L (relEntropyRGDisintegratedLaw H Q L σ lam)) :
    IsMinOn (fun P ↦ hierKLDivReal H σ P Q + lam * ∫ x, L x ∂P)
      {P | IsProbabilityMeasure P ∧ Integrable L P ∧ hierKLDiv H σ P Q ≠ ⊤}
      (relEntropyRGDisintegratedLaw H Q L σ lam) := by
  intro P ⟨hprobP, hLP, hfin⟩
  have hprob_star : IsProbabilityMeasure (relEntropyRGDisintegratedLaw H Q L σ lam) :=
    isProbabilityMeasure_relEntropyRGDisintegratedLaw H Q L hσ lam hexp
  have hfin_star : hierKLDiv H σ (relEntropyRGDisintegratedLaw H Q L σ lam) Q ≠ ⊤ :=
    hierKLDiv_relEntropyRGDisintegratedLaw_ne_top H Q L hσ lam hexp hLP_star
  have hval_star := (hierKLDivReal_add_expect_eq_iff H Q L σ hσ lam hexp
    (relEntropyRGDisintegratedLaw H Q L σ lam) hLP_star hfin_star).mpr rfl
  exact hval_star.trans_le (hierKLDivReal_add_expect_ge H Q L σ hσ lam hexp P hLP hfin)

/-- Feasible set for the hierarchical minimum relative entropy problem: probability distributions
`P` with finite levelwise KL divergences `D(P^{(i)} ‖ Q^{(i)}) ≠ ⊤`, `L` integrable under `P`,
and expected loss `E_P[L] = μ`. -/
def relEntropyMeanConstraintSet {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (Q : Measure (H.space ⟨0, NeZero.pos d⟩))
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (μ : ℝ) :
    Set (Measure (H.space ⟨0, NeZero.pos d⟩)) :=
  {P | IsProbabilityMeasure P ∧
    (∀ i : Fin d, InformationTheory.klDiv (H.levelLaw P i.1 i.2) (H.levelLaw Q i.1 i.2) ≠ ⊤) ∧
    Integrable L P ∧ ∫ x, L x ∂P = μ}

/-- Membership characterization for `relEntropyMeanConstraintSet`. -/
@[simp, grind =]
theorem mem_relEntropyMeanConstraintSet_iff {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (Q : Measure (H.space ⟨0, NeZero.pos d⟩))
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (μ : ℝ)
    (P : Measure (H.space ⟨0, NeZero.pos d⟩)) :
    P ∈ relEntropyMeanConstraintSet H Q L μ ↔
      IsProbabilityMeasure P ∧
        (∀ i : Fin d,
          InformationTheory.klDiv (H.levelLaw P i.1 i.2) (H.levelLaw Q i.1 i.2) ≠ ⊤) ∧
        Integrable L P ∧ ∫ x, L x ∂P = μ := Iff.rfl

/-- Vector of levelwise real-valued relative entropies `i ↦ D(P^{(i)} ‖ Q^{(i)})` for
multiobjective hierarchical minimum relative entropy. -/
def levelKLDivs {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (Q P : Measure (H.space ⟨0, NeZero.pos d⟩)) (i : Fin d) : ℝ :=
  klDivReal (H.levelLaw P i.1 i.2) (H.levelLaw Q i.1 i.2)

/-- Evaluation lemma for `levelKLDivs`. -/
@[simp, grind =]
theorem levelKLDivs_apply {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (Q P : Measure (H.space ⟨0, NeZero.pos d⟩)) (i : Fin d) :
    levelKLDivs H Q P i = klDivReal (H.levelLaw P i.1 i.2) (H.levelLaw Q i.1 i.2) := rfl

/-- Pareto optimality for the hierarchical minimum relative entropy problem via
`Multiobjective.IsEfficient`. -/
def IsParetoOptimalRelEntropy {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (Q : Measure (H.space ⟨0, NeZero.pos d⟩))
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (μ : ℝ)
    (PStar : Measure (H.space ⟨0, NeZero.pos d⟩)) : Prop :=
  Multiobjective.IsEfficient (relEntropyMeanConstraintSet H Q L μ) (levelKLDivs H Q) PStar

/-- Characterization of `IsParetoOptimalRelEntropy`. -/
@[simp, grind =]
theorem isParetoOptimalRelEntropy_iff {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (Q : Measure (H.space ⟨0, NeZero.pos d⟩))
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (μ : ℝ)
    (PStar : Measure (H.space ⟨0, NeZero.pos d⟩)) :
    IsParetoOptimalRelEntropy H Q L μ PStar ↔
      PStar ∈ relEntropyMeanConstraintSet H Q L μ ∧
        ∀ P ∈ relEntropyMeanConstraintSet H Q L μ,
          (∀ i : Fin d,
            klDivReal (H.levelLaw P i.1 i.2) (H.levelLaw Q i.1 i.2) ≤
              klDivReal (H.levelLaw PStar i.1 i.2) (H.levelLaw Q i.1 i.2)) →
          ∀ i : Fin d,
            klDivReal (H.levelLaw P i.1 i.2) (H.levelLaw Q i.1 i.2) =
              klDivReal (H.levelLaw PStar i.1 i.2) (H.levelLaw Q i.1 i.2) := by
  unfold IsParetoOptimalRelEntropy
  rw [Multiobjective.isEfficient_iff_eq_of_le]
  refine and_congr_right fun _ ↦ forall₂_congr fun P _ ↦ ?_
  simp only [Pi.le_def, funext_iff, levelKLDivs_apply]

/-- Pareto front of all Pareto optimal distributions for the hierarchical minimum relative entropy
problem. -/
def paretoFrontRelEntropy {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (Q : Measure (H.space ⟨0, NeZero.pos d⟩))
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (μ : ℝ) :
    Set (Measure (H.space ⟨0, NeZero.pos d⟩)) :=
  {P | IsParetoOptimalRelEntropy H Q L μ P}

/-- Membership characterization for `paretoFrontRelEntropy`. -/
@[simp, grind =]
theorem mem_paretoFrontRelEntropy_iff {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (Q : Measure (H.space ⟨0, NeZero.pos d⟩))
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (μ : ℝ)
    (P : Measure (H.space ⟨0, NeZero.pos d⟩)) :
    P ∈ paretoFrontRelEntropy H Q L μ ↔ IsParetoOptimalRelEntropy H Q L μ P := Iff.rfl

/-- **Linear scalarization sufficiency for hierarchical minimum relative entropy**: any feasible
minimizer of `P ↦ hierKLDivReal H σ P Q` on `relEntropyMeanConstraintSet H Q L μ` with strictly
positive weights `σ i > 0` is Pareto optimal for the multiobjective hierarchical minimum relative
entropy problem. -/
theorem paretoOptimalRelEntropy_of_isMinOn_hierKLDivReal {d : ℕ} [NeZero d]
    {H : HierarchicalSystem d} {Q : Measure (H.space ⟨0, NeZero.pos d⟩)}
    {L : H.space ⟨0, NeZero.pos d⟩ → ℝ} {μ : ℝ} {σ : Fin d → ℝ}
    {PStar : Measure (H.space ⟨0, NeZero.pos d⟩)}
    (hPStar : PStar ∈ relEntropyMeanConstraintSet H Q L μ) (hσ : ∀ i, 0 < σ i)
    (hmin : IsMinOn (fun P ↦ hierKLDivReal H σ P Q) (relEntropyMeanConstraintSet H Q L μ) PStar) :
    IsParetoOptimalRelEntropy H Q L μ PStar := by
  refine Multiobjective.isEfficient_of_isMinOn_weightedObj hPStar hσ ?_
  intro P hP
  have h1 : Multiobjective.weightedObj σ (levelKLDivs H Q) PStar = hierKLDivReal H σ PStar Q := by
    rw [hierKLDivReal_eq_sum H (fun i ↦ (hσ i).le) hPStar.2.1]; rfl
  have h2 : Multiobjective.weightedObj σ (levelKLDivs H Q) P = hierKLDivReal H σ P Q := by
    rw [hierKLDivReal_eq_sum H (fun i ↦ (hσ i).le) hP.2.1]; rfl
  change Multiobjective.weightedObj σ (levelKLDivs H Q) PStar ≤
    Multiobjective.weightedObj σ (levelKLDivs H Q) P
  rw [h1, h2]; exact hmin hP

/-- When `exp(-(lamStar / σ_0) L)` is `Q`-integrable and `L` is integrable with mean `μ` under
`relEntropyRGDisintegratedLaw H Q L σ lamStar`, the backward-disintegrated distribution belongs
to `relEntropyMeanConstraintSet H Q L μ`. -/
theorem mem_relEntropyMeanConstraintSet_relEntropyRGDisintegratedLaw {d : ℕ} [NeZero d]
    (H : HierarchicalSystem d) (Q : Measure (H.space ⟨0, NeZero.pos d⟩))
    [IsProbabilityMeasure Q] (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) {σ : Fin d → ℝ}
    (hσ : ∀ i, 0 < σ i) (lamStar μ : ℝ)
    (hexp : Integrable (fun x ↦ Real.exp (-(lamStar / σ ⟨0, NeZero.pos d⟩) * L x)) Q)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    (hLP_star : Integrable L (relEntropyRGDisintegratedLaw H Q L σ lamStar))
    (hmean : ∫ x, L x ∂(relEntropyRGDisintegratedLaw H Q L σ lamStar) = μ) :
    relEntropyRGDisintegratedLaw H Q L σ lamStar ∈ relEntropyMeanConstraintSet H Q L μ :=
  ⟨isProbabilityMeasure_relEntropyRGDisintegratedLaw H Q L hσ lamStar hexp,
    (hierKLDiv_ne_top_iff H hσ _ Q).mp
      (hierKLDiv_relEntropyRGDisintegratedLaw_ne_top H Q L hσ lamStar hexp hLP_star),
    hLP_star, hmean⟩

/-- At a mean-feasible multiplier `lamStar`, `relEntropyRGDisintegratedLaw H Q L σ lamStar`
minimizes the hierarchical relative entropy `P ↦ hierKLDivReal H σ P Q` over the mean-constrained
feasible set `relEntropyMeanConstraintSet H Q L μ`. -/
theorem isMinOn_hierKLDivReal_relEntropyMeanConstraintSet {d : ℕ} [NeZero d]
    (H : HierarchicalSystem d) (Q : Measure (H.space ⟨0, NeZero.pos d⟩))
    [IsProbabilityMeasure Q] (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) {σ : Fin d → ℝ}
    (hσ : ∀ i, 0 < σ i) (lamStar μ : ℝ)
    (hexp : Integrable (fun x ↦ Real.exp (-(lamStar / σ ⟨0, NeZero.pos d⟩) * L x)) Q)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    (hLP_star : Integrable L (relEntropyRGDisintegratedLaw H Q L σ lamStar))
    (hmean : ∫ x, L x ∂(relEntropyRGDisintegratedLaw H Q L σ lamStar) = μ) :
    IsMinOn (fun P ↦ hierKLDivReal H σ P Q) (relEntropyMeanConstraintSet H Q L μ)
      (relEntropyRGDisintegratedLaw H Q L σ lamStar) := by
  intro P ⟨hprobP, hlevP, hLP, hmeanP⟩
  have hlag := isMinOn_hierKLDivReal_add_expect H Q L σ hσ lamStar hexp hLP_star
    ⟨hprobP, hLP, (hierKLDiv_ne_top_iff H hσ P Q).mpr hlevP⟩
  simp only [Set.mem_ofPred_eq] at hlag ⊢
  rw [hmean, hmeanP] at hlag; linarith

/-- **Pareto optimality of the generalized RG backward-disintegrated distribution**: at any
multiplier `lamStar` satisfying the mean constraint `∫ L d\tilde{P}^{[lamStar]} = μ` with
strictly positive weights `σ i > 0`, `relEntropyRGDisintegratedLaw H Q L σ lamStar` is a Pareto
optimal solution of the multiobjective hierarchical minimum relative entropy problem. -/
theorem isParetoOptimalRelEntropy_relEntropyRGDisintegratedLaw {d : ℕ} [NeZero d]
    (H : HierarchicalSystem d) (Q : Measure (H.space ⟨0, NeZero.pos d⟩))
    [IsProbabilityMeasure Q] (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) {σ : Fin d → ℝ}
    (hσ : ∀ i, 0 < σ i) (lamStar μ : ℝ)
    (hexp : Integrable (fun x ↦ Real.exp (-(lamStar / σ ⟨0, NeZero.pos d⟩) * L x)) Q)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    (hLP_star : Integrable L (relEntropyRGDisintegratedLaw H Q L σ lamStar))
    (hmean : ∫ x, L x ∂(relEntropyRGDisintegratedLaw H Q L σ lamStar) = μ) :
    IsParetoOptimalRelEntropy H Q L μ (relEntropyRGDisintegratedLaw H Q L σ lamStar) :=
  paretoOptimalRelEntropy_of_isMinOn_hierKLDivReal
    (mem_relEntropyMeanConstraintSet_relEntropyRGDisintegratedLaw H Q L hσ lamStar μ hexp
      hLP_star hmean)
    hσ
    (isMinOn_hierKLDivReal_relEntropyMeanConstraintSet H Q L hσ lamStar μ hexp hLP_star hmean)

end Optimality

/-! ### 3. Multi-level non-vacuity and counterexamples to unrepaired formulas -/

section NonVacuityAndCounterexamples

private def twoLevelBoolSystem : HierarchicalSystem.{0} 2 := twoLevelBoolDecimation

private instance instStandardBorelSpaceTwoLevel :
    ∀ i : Fin 2, StandardBorelSpace (twoLevelBoolSystem.space i)
  | ⟨0, _⟩ => inferInstanceAs (StandardBorelSpace (Bool × Bool))
  | ⟨1, _⟩ => inferInstanceAs (StandardBorelSpace Bool)

private instance instNonemptyTwoLevel : ∀ i : Fin 2, Nonempty (twoLevelBoolSystem.space i)
  | ⟨0, _⟩ => inferInstanceAs (Nonempty (Bool × Bool))
  | ⟨1, _⟩ => inferInstanceAs (Nonempty Bool)

private instance instFintypeTwoLevel0 : Fintype (twoLevelBoolSystem.space ⟨0, Nat.zero_lt_two⟩) :=
  inferInstanceAs (Fintype (Bool × Bool))

private instance instFiniteTwoLevel0 : Finite (twoLevelBoolSystem.space ⟨0, Nat.zero_lt_two⟩) :=
  inferInstanceAs (Finite (Bool × Bool))

private instance instDiscreteMeasurableSpaceTwoLevel0 :
    DiscreteMeasurableSpace (twoLevelBoolSystem.space ⟨0, Nat.zero_lt_two⟩) :=
  inferInstanceAs (DiscreteMeasurableSpace (Bool × Bool))

/-- Multi-level (`d = 2`) non-vacuity check on `twoLevelBoolDecimation`: every hypothesis of
the hierarchical RG identity, variational bound, and constrained Pareto optimality is jointly
satisfied on a genuine 2-level binary decimation hierarchy with non-constant loss `L`, non-equal
weights `σ = ![1, 2]`, and `lam = 1`. -/
theorem twoLevelBoolDecimation_relEntropyRG_nonvacuous :
    ∃ (H : HierarchicalSystem.{0} 2) (Q : Measure (H.space ⟨0, Nat.zero_lt_two⟩))
      (_ : IsProbabilityMeasure Q) (σ : Fin 2 → ℝ) (L : H.space ⟨0, Nat.zero_lt_two⟩ → ℝ)
      (lam : ℝ)
      (_ : ∀ i, StandardBorelSpace (H.space i)) (_ : ∀ i, Nonempty (H.space i)),
      H = twoLevelBoolDecimation ∧ (∀ i, 0 < σ i) ∧
      Integrable (fun x ↦ Real.exp (-(lam / σ ⟨0, Nat.zero_lt_two⟩) * L x)) Q ∧
      Integrable L Q ∧ hierKLDiv H σ Q Q ≠ ⊤ ∧
      0 < relEntropyRGZ H Q L σ lam 0 Nat.zero_lt_two ∧
      0 < relEntropyRGZ H Q L σ lam 1 Nat.one_lt_two ∧
      hierKLDivReal H σ Q Q + lam * ∫ x, L x ∂Q =
        hierKLDivReal H σ Q (relEntropyRGDisintegratedLaw H Q L σ lam) -
          ∑ i : Fin 2, accumWeight σ i.1 i.2 * Real.log (relEntropyRGZ H Q L σ lam i.1 i.2) ∧
      IsParetoOptimalRelEntropy H Q L
        (∫ x, L x ∂(relEntropyRGDisintegratedLaw H Q L σ lam))
        (relEntropyRGDisintegratedLaw H Q L σ lam) := by
  let Q : Measure (twoLevelBoolSystem.space ⟨0, Nat.zero_lt_two⟩) :=
    (PMF.uniformFintype (twoLevelBoolSystem.space ⟨0, Nat.zero_lt_two⟩)).toMeasure
  have hQ : IsProbabilityMeasure Q := PMF.toMeasure.isProbabilityMeasure _
  let σ : Fin 2 → ℝ := fun i ↦ (i.1 + 1 : ℝ)
  let L : twoLevelBoolSystem.space ⟨0, Nat.zero_lt_two⟩ → ℝ :=
    fun (x : Bool × Bool) ↦ if x.1 then 1 else 0
  let lam : ℝ := 1
  have hσ : ∀ i : Fin 2, 0 < σ i := fun i ↦ by dsimp [σ]; positivity
  have hexp : Integrable (fun x ↦ Real.exp (-(lam / σ ⟨0, Nat.zero_lt_two⟩) * L x)) Q :=
    Integrable.of_finite
  have hLQ : Integrable L Q := Integrable.of_finite
  have hfin : hierKLDiv twoLevelBoolSystem σ Q Q ≠ ⊤ := by
    rw [hierKLDiv_self]; exact ENNReal.zero_ne_top
  have hZ0 := relEntropyRGZ_pos twoLevelBoolSystem Q L hσ lam hexp 0 Nat.zero_lt_two
  have hZ1 := relEntropyRGZ_pos twoLevelBoolSystem Q L hσ lam hexp 1 Nat.one_lt_two
  have hid := (hierarchical_relative_entropy_rg twoLevelBoolSystem Q L σ hσ lam hexp Q hLQ hfin).2
  have hpar := isParetoOptimalRelEntropy_relEntropyRGDisintegratedLaw twoLevelBoolSystem Q L
    hσ lam _ hexp Integrable.of_finite rfl
  exact ⟨twoLevelBoolSystem, Q, hQ, σ, L, lam, inferInstance, inferInstance,
    rfl, hσ, hexp, hLQ, hfin, hZ0, hZ1, hid, hpar⟩

/-- Intended-domain 1-level binary system on `Bool` instantiating `HierarchicalSystem 1`. -/
def oneLevelBoolSystem : HierarchicalSystem.{0} 1 where
  space _ := Bool
  instMeasurableSpace _ := inferInstanceAs (MeasurableSpace Bool)
  refMeasure _ := (Measure.count : Measure Bool)
  instSigmaFinite _ := inferInstanceAs (SigmaFinite (Measure.count : Measure Bool))
  map _ hi := absurd hi (by omega)
  measurable_map _ hi := absurd hi (by omega)

private instance instStandardBorelSpaceOneLevel :
    ∀ i : Fin 1, StandardBorelSpace (oneLevelBoolSystem.space i) :=
  fun _ ↦ inferInstanceAs (StandardBorelSpace Bool)

private instance instNonemptyOneLevel : ∀ i : Fin 1, Nonempty (oneLevelBoolSystem.space i) :=
  fun _ ↦ inferInstanceAs (Nonempty Bool)

private instance instFintypeOneLevel0 : Fintype (oneLevelBoolSystem.space ⟨0, Nat.zero_lt_one⟩) :=
  inferInstanceAs (Fintype Bool)

private instance instFiniteOneLevel0 : Finite (oneLevelBoolSystem.space ⟨0, Nat.zero_lt_one⟩) :=
  inferInstanceAs (Finite Bool)

private instance instDecidableEqOneLevel0 :
    DecidableEq (oneLevelBoolSystem.space ⟨0, Nat.zero_lt_one⟩) :=
  inferInstanceAs (DecidableEq Bool)

private instance instDiscreteMeasurableSpaceOneLevel0 :
    DiscreteMeasurableSpace (oneLevelBoolSystem.space ⟨0, Nat.zero_lt_one⟩) :=
  inferInstanceAs (DiscreteMeasurableSpace Bool)

/-- **Counterexample to the unweighted hierarchical RG formula**: at `d = 1` on `Bool` with
uniform reference `Q`, `σ 0 = 2`, constant loss `L = 1`, `lam = 1`, and `P = Q`,
`D_{(σ, T)}(P ‖ Q) + lam * E_P[L] = 1` whereas
`D_{(σ, T)}(P ‖ \tilde{P}^{[lam]}) - ∑ i, log Z_i = 1 / 2` (omitting `\bar{σ}_0 = 2`). -/
theorem exists_bool_rel_entropy_rg_paper_false :
    ∃ (H : HierarchicalSystem.{0} 1) (Q : Measure (H.space ⟨0, Nat.zero_lt_one⟩))
      (_ : IsProbabilityMeasure Q) (σ : Fin 1 → ℝ) (L : H.space ⟨0, Nat.zero_lt_one⟩ → ℝ)
      (lam : ℝ) (P : Measure (H.space ⟨0, Nat.zero_lt_one⟩)) (_ : IsProbabilityMeasure P)
      (_ : ∀ i, StandardBorelSpace (H.space i)) (_ : ∀ i, Nonempty (H.space i)),
      (∀ i, 0 < σ i) ∧
      Integrable (fun x ↦ Real.exp (-(lam / σ ⟨0, Nat.zero_lt_one⟩) * L x)) Q ∧
      Integrable L P ∧ hierKLDiv H σ P Q ≠ ⊤ ∧
      hierKLDivReal H σ P Q + lam * ∫ x, L x ∂P ≠
        hierKLDivReal H σ P (relEntropyRGDisintegratedLaw H Q L σ lam) -
          ∑ i : Fin 1, Real.log (relEntropyRGZ H Q L σ lam i.1 i.2) := by
  let Q : Measure (oneLevelBoolSystem.space ⟨0, Nat.zero_lt_one⟩) :=
    (PMF.uniformFintype (oneLevelBoolSystem.space ⟨0, Nat.zero_lt_one⟩)).toMeasure
  have hQ : IsProbabilityMeasure Q := PMF.toMeasure.isProbabilityMeasure _
  let σ : Fin 1 → ℝ := fun _ ↦ 2
  let L : oneLevelBoolSystem.space ⟨0, Nat.zero_lt_one⟩ → ℝ := fun _ ↦ 1
  let lam : ℝ := 1
  have hσ : ∀ i : Fin 1, 0 < σ i := fun _ ↦ by norm_num [σ]
  have hexp : Integrable (fun x ↦ Real.exp (-(lam / σ ⟨0, Nat.zero_lt_one⟩) * L x)) Q :=
    Integrable.of_finite
  have hfin : hierKLDiv oneLevelBoolSystem σ Q Q ≠ ⊤ := by
    rw [hierKLDiv_self]; exact ENNReal.zero_ne_top
  refine ⟨oneLevelBoolSystem, Q, hQ, σ, L, lam, Q, hQ, inferInstance, inferInstance,
    hσ, hexp, Integrable.of_finite, hfin, ?_⟩
  have hconst : ∀ x : oneLevelBoolSystem.space ⟨0, Nat.zero_lt_one⟩,
      -(lam / σ ⟨0, Nat.zero_lt_one⟩) * L x = -(1 / 2) := fun x ↦ by simp [lam, σ, L]
  have hPstar : relEntropyRGDisintegratedLaw oneLevelBoolSystem Q L σ lam = Q := by
    change (Kernel.id : Kernel (oneLevelBoolSystem.space ⟨0, Nat.zero_lt_one⟩)
        (oneLevelBoolSystem.space ⟨0, Nat.zero_lt_one⟩)) ∘ₘ
      relEntropyRGDist oneLevelBoolSystem Q L σ lam 0 Nat.zero_lt_one = Q
    rw [kernel_id_comp, relEntropyRGDist_zero,
      show (fun x ↦ -(lam / σ ⟨0, Nat.zero_lt_one⟩) * L x) = fun _ ↦ (-(1 / 2) : ℝ) from
        funext hconst, tilted_const]
  have hZ : relEntropyRGZ oneLevelBoolSystem Q L σ lam 0 Nat.zero_lt_one =
      Real.exp (-(1 / 2)) := by
    rw [relEntropyRGZ_zero]; simp_rw [hconst]
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hEL : ∫ x, L x ∂Q = 1 := by
    dsimp only [L]; rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [hPstar, hierKLDivReal_self, hEL, Fin.sum_univ_one]
  simp only [Fin.val_zero, hZ, Real.log_exp, lam]; norm_num

/-- **Counterexample to the unweighted positive-sign stationarity formula**: at `d = 1` on `Bool`
with uniform reference `Q`, `σ 0 = 1`, `L b = if b then 1 else -1`, and `lamStar = 1`, we have
`Z_0(lam) = cosh lam`, so `d/dlam log Z_0(lam)|_{lam=1} = tanh 1 > 0`, whereas
`μ = E_{\tilde{P}^{[1]}}[L] = -tanh 1 < 0`. -/
theorem exists_bool_rel_entropy_lambda_paper_false :
    ∃ (H : HierarchicalSystem.{0} 1) (Q : Measure (H.space ⟨0, Nat.zero_lt_one⟩))
      (_ : IsProbabilityMeasure Q) (σ : Fin 1 → ℝ) (L : H.space ⟨0, Nat.zero_lt_one⟩ → ℝ)
      (lamStar : ℝ)
      (_ : ∀ i, StandardBorelSpace (H.space i)) (_ : ∀ i, Nonempty (H.space i)),
      (∀ i, 0 < σ i) ∧
      (∀ lam, Integrable (fun x ↦ Real.exp (-(lam / σ ⟨0, Nat.zero_lt_one⟩) * L x)) Q) ∧
      (∀ lam, Integrable L (relEntropyRGDisintegratedLaw H Q L σ lam)) ∧
      DifferentiableAt ℝ
        (fun lam ↦ ∑ i : Fin 1, Real.log (relEntropyRGZ H Q L σ lam i.1 i.2)) lamStar ∧
      let μ := ∫ x, L x ∂(relEntropyRGDisintegratedLaw H Q L σ lamStar)
      deriv (fun lam ↦ ∑ i : Fin 1, Real.log (relEntropyRGZ H Q L σ lam i.1 i.2)) lamStar ≠ μ := by
  let Q : Measure (oneLevelBoolSystem.space ⟨0, Nat.zero_lt_one⟩) :=
    (PMF.uniformFintype (oneLevelBoolSystem.space ⟨0, Nat.zero_lt_one⟩)).toMeasure
  have hQ : IsProbabilityMeasure Q := PMF.toMeasure.isProbabilityMeasure _
  let bTrue : oneLevelBoolSystem.space ⟨0, Nat.zero_lt_one⟩ := (true : Bool)
  let bFalse : oneLevelBoolSystem.space ⟨0, Nat.zero_lt_one⟩ := (false : Bool)
  let σ : Fin 1 → ℝ := fun _ ↦ 1
  let L : oneLevelBoolSystem.space ⟨0, Nat.zero_lt_one⟩ → ℝ :=
    fun b ↦ if b = bTrue then 1 else -1
  let lamStar : ℝ := 1
  have hσ : ∀ i : Fin 1, 0 < σ i := fun _ ↦ by norm_num [σ]
  have hexp : ∀ lam : ℝ,
      Integrable (fun x ↦ Real.exp (-(lam / σ ⟨0, Nat.zero_lt_one⟩) * L x)) Q :=
    fun _ ↦ Integrable.of_finite
  have hL_int : ∀ lam : ℝ,
      Integrable L (relEntropyRGDisintegratedLaw oneLevelBoolSystem Q L σ lam) :=
    fun _ ↦ Integrable.of_finite
  have hcard : Fintype.card (oneLevelBoolSystem.space ⟨0, Nat.zero_lt_one⟩) = 2 := rfl
  have hQ_true : Q.real {bTrue} = 1 / 2 := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ bTrue (measurableSet_singleton bTrue),
      PMF.uniformFintype_apply, hcard]; simp [ENNReal.toReal_inv]
  have hQ_false : Q.real {bFalse} = 1 / 2 := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ bFalse (measurableSet_singleton bFalse),
      PMF.uniformFintype_apply, hcard]; simp [ENNReal.toReal_inv]
  have huniv : (Finset.univ : Finset (oneLevelBoolSystem.space ⟨0, Nat.zero_lt_one⟩)) =
      {bTrue, bFalse} := by
    ext x; change x ∈ (Finset.univ : Finset Bool) ↔ x ∈ ({true, false} : Finset Bool)
    cases x <;> simp
  have hne : bTrue ≠ bFalse := fun h ↦ nomatch h
  have hbf : (bFalse = bTrue) = False := eq_false hne.symm
  have hZ_eq : ∀ lam : ℝ,
      relEntropyRGZ oneLevelBoolSystem Q L σ lam 0 Nat.zero_lt_one = Real.cosh lam := by
    intro lam
    rw [relEntropyRGZ_zero, integral_fintype (μ := Q) (hexp lam), huniv, Finset.sum_pair hne]
    simp only [smul_eq_mul, hQ_true, hQ_false, L, σ, div_one, ↓reduceIte, hbf,
      mul_one, mul_neg, neg_neg]
    rw [Real.cosh_eq]; ring
  have hsum_eq : (fun lam : ℝ ↦
        ∑ i : Fin 1, Real.log (relEntropyRGZ oneLevelBoolSystem Q L σ lam i.1 i.2)) =
      fun lam : ℝ ↦ Real.log (Real.cosh lam) := by
    ext lam; rw [Fin.sum_univ_one]; simp only [Fin.val_zero, hZ_eq lam]
  have hhas : HasDerivAt (fun lam : ℝ ↦ Real.log (Real.cosh lam)) (Real.tanh lamStar) lamStar := by
    have h1 := (Real.hasDerivAt_cosh lamStar).log (Real.cosh_pos lamStar).ne'
    rwa [← Real.tanh_eq_sinh_div_cosh] at h1
  have hdiff : DifferentiableAt ℝ
      (fun lam ↦ ∑ i : Fin 1,
        Real.log (relEntropyRGZ oneLevelBoolSystem Q L σ lam i.1 i.2)) lamStar := by
    rw [hsum_eq]; exact hhas.differentiableAt
  refine ⟨oneLevelBoolSystem, Q, hQ, σ, L, lamStar, inferInstance, inferInstance,
    hσ, hexp, hL_int, hdiff, ?_⟩
  dsimp only
  have hderiv : deriv (fun lam ↦ ∑ i : Fin 1,
      Real.log (relEntropyRGZ oneLevelBoolSystem Q L σ lam i.1 i.2)) lamStar = Real.tanh 1 := by
    rw [hsum_eq]; exact hhas.deriv
  have hPstar : relEntropyRGDisintegratedLaw oneLevelBoolSystem Q L σ lamStar =
      Q.tilted (fun x ↦ -L x) := by
    change (Kernel.id : Kernel (oneLevelBoolSystem.space ⟨0, Nat.zero_lt_one⟩)
        (oneLevelBoolSystem.space ⟨0, Nat.zero_lt_one⟩)) ∘ₘ
      relEntropyRGDist oneLevelBoolSystem Q L σ lamStar 0 Nat.zero_lt_one =
      Q.tilted (fun x ↦ -L x)
    rw [kernel_id_comp, relEntropyRGDist_zero]
    congr 1; ext x; simp [lamStar, σ]
  have hmean : ∫ x, L x ∂(relEntropyRGDisintegratedLaw oneLevelBoolSystem Q L σ lamStar) =
      -Real.tanh 1 := by
    rw [hPstar, integral_tilted]
    have hZ1 : ∫ y, Real.exp (-L y) ∂Q = Real.cosh 1 := by
      have h := hZ_eq 1; rw [relEntropyRGZ_zero] at h; simpa [σ] using h
    rw [hZ1, integral_fintype (μ := Q) Integrable.of_finite, huniv, Finset.sum_pair hne]
    simp only [smul_eq_mul, hQ_true, hQ_false, L, ↓reduceIte, hbf, neg_neg]
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]; ring
  rw [hderiv, hmean]; intro heq
  have hpos : 0 < Real.tanh 1 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr zero_lt_one) (Real.cosh_pos 1)
  linarith

end NonVacuityAndCounterexamples

end Papers.arxiv_2509_01424

end
