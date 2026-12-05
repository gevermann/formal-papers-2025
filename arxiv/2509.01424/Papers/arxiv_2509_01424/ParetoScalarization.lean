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
public import Papers.arxiv_2509_01424.RenormalizationGroup

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.VectorMeasure.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Pareto Optimality, Geoffrion Proper Efficiency, and Linear Scalarization

This module formalizes the multiobjective formulation of hierarchical maximum entropy, linear
scalarization, Geoffrion proper efficiency characterization, the bridge from the renormalization
group backward-disintegrated solution at a mean-feasible multiplier to constrained scalarization
and multiobjective optimality, and a finite counterexample to unrestricted linear-scalarization
necessity from Sections 2, 3, and 4 of Amir R. Asadi, "Hierarchical Maximum Entropy via the
Renormalization Group" (`arXiv:2509.01424v1`):

1. **Feasible set and convexity**: `meanConstraintSet` of probability distributions with finite
   hierarchical entropy and prescribed mean loss `μ`, and closure under convex probability
   mixtures (`mem_meanConstraintSet_mix`).
2. **Hierarchical Pareto and Geoffrion optimality**: multiobjective formulation via negated level
   entropies `negLevelEntropies`, hierarchical Pareto optimality `IsParetoOptimalHier`, and
   Geoffrion proper efficiency `IsGeoffrionProperlyEfficientHier` with maximization
   characterizations (`isParetoOptimalHier_iff`, `isParetoOptimalHier_iff_not_dominates`,
   `isGeoffrionProperlyEfficientHier_iff`).
3. **Linear scalarization and Geoffrion characterization**: unconditional sufficiency of strictly
   positive weighted-sum maximizers (`paretoOptimalHier_of_isMaxOn_hierEntropyReal`,
   `geoffrionProperlyEfficientHier_of_isMaxOn_hierEntropyReal`), and exact necessity-and-sufficiency
   characterization of Geoffrion proper efficiency via embedding finite measures into the real
   vector space `SignedMeasure` (`isGeoffrionProperlyEfficientHier_iff_exists_pos_weights_isMaxOn`).
4. **Constrained optimality of backward-disintegrated laws**: at a Lagrange multiplier `lamStar`
   satisfying the mean loss constraint `∫ L d\tilde{P}^{[λ*]}_X = μ`,
   `backwardDisintegratedLaw H L σ lamStar` belongs to `meanConstraintSet H L μ`
   (`mem_meanConstraintSet_backwardDisintegratedLaw`), uniquely maximizes `hierEntropyReal H σ`
   over `meanConstraintSet H L μ` (`isMaxOn_hierEntropyReal_meanConstraintSet`,
   `hierEntropyReal_eq_on_meanConstraintSet_iff`), is Geoffrion properly efficient
   (`isGeoffrionProperlyEfficientHier_backwardDisintegratedLaw`), and is Pareto optimal
   (`isParetoOptimalHier_backwardDisintegratedLaw`).
5. **Finite counterexample to unrestricted scalarization**: on `Fin 3` coarsened to `Bool`
   (`finThreeHierarchy`) with loss `![0, 1, 2]` (`finThreeLoss`) and mean constraint `μ = 1`, the
   boundary distribution `(1/2, 0, 1/2)` (`finThreeParetoWitness`) is Pareto optimal
   (`isParetoOptimalHier_finThreeParetoWitness`) yet fails to maximize `hierEntropyReal` for any
   strictly positive weights (`not_exists_pos_weights_isMaxOn_finThreeParetoWitness`) and fails
   Geoffrion proper efficiency (`not_isGeoffrionProperlyEfficientHier_finThreeParetoWitness`).

## Main declarations

- `Papers.arxiv_2509_01424.meanConstraintSet`,
  `Papers.arxiv_2509_01424.mem_meanConstraintSet_mix`.
- `Papers.arxiv_2509_01424.negLevelEntropies`,
  `Papers.arxiv_2509_01424.weightedObj_negLevelEntropies`,
  `Papers.arxiv_2509_01424.IsParetoOptimalHier`,
  `Papers.arxiv_2509_01424.isParetoOptimalHier_iff`,
  `Papers.arxiv_2509_01424.isParetoOptimalHier_iff_not_dominates`,
  `Papers.arxiv_2509_01424.paretoFrontHier`,
  `Papers.arxiv_2509_01424.mem_paretoFrontHier_iff`,
  `Papers.arxiv_2509_01424.IsGeoffrionProperlyEfficientHier`,
  `Papers.arxiv_2509_01424.isGeoffrionProperlyEfficientHier_iff`.
- `Papers.arxiv_2509_01424.paretoOptimalHier_of_isMaxOn_hierEntropyReal`,
  `Papers.arxiv_2509_01424.geoffrionProperlyEfficientHier_of_isMaxOn_hierEntropyReal`,
  `Papers.arxiv_2509_01424.isGeoffrionProperlyEfficientHier_iff_exists_pos_weights_isMaxOn`.
- `Papers.arxiv_2509_01424.mem_meanConstraintSet_backwardDisintegratedLaw`,
  `Papers.arxiv_2509_01424.isMaxOn_hierEntropyReal_meanConstraintSet`,
  `Papers.arxiv_2509_01424.hierEntropyReal_eq_on_meanConstraintSet_iff`,
  `Papers.arxiv_2509_01424.isGeoffrionProperlyEfficientHier_backwardDisintegratedLaw`,
  `Papers.arxiv_2509_01424.isParetoOptimalHier_backwardDisintegratedLaw`.
- `Papers.arxiv_2509_01424.finThreeToBool`,
  `Papers.arxiv_2509_01424.finThreeHierarchy`,
  `Papers.arxiv_2509_01424.finThreeLoss`,
  `Papers.arxiv_2509_01424.finThreeParetoWitness`,
  `Papers.arxiv_2509_01424.finThreeParetoWitness_mem_meanConstraintSet`,
  `Papers.arxiv_2509_01424.isParetoOptimalHier_finThreeParetoWitness`,
  `Papers.arxiv_2509_01424.not_exists_pos_weights_isMaxOn_finThreeParetoWitness`,
  `Papers.arxiv_2509_01424.not_isGeoffrionProperlyEfficientHier_finThreeParetoWitness`.

## Source correspondence

- `\label{sec: prelim}` (`Hierarchical_Maximum_Entropy.tex`,
  Definition 4): `IsParetoOptimalHier`, `isParetoOptimalHier_def`, `isParetoOptimalHier_iff`,
  `isParetoOptimalHier_iff_not_dominates`, `IsParetoOptimalHier.not_stronglyDominates`,
  `paretoFrontHier`, `paretoFrontHier_def`, `mem_paretoFrontHier_iff`.
- `\label{sec:problem_description}` (`\label{eq: original vector opt problem}`, Theorem 3):
  `meanConstraintSet`,
  `mem_meanConstraintSet_mix`, `negLevelEntropies`, `IsGeoffrionProperlyEfficientHier`,
  `isGeoffrionProperlyEfficientHier_iff`, `paretoOptimalHier_of_isMaxOn_hierEntropyReal`,
  `geoffrionProperlyEfficientHier_of_isMaxOn_hierEntropyReal`,
  `isGeoffrionProperlyEfficientHier_iff_exists_pos_weights_isMaxOn`.
- `\label{cor: maximization solution}` and `\label{thm: the optimal lambda}` (bridging Corollary 8
  and Theorem 9 at a mean-feasible multiplier to `\label{eq: linear scalarization problem}` and
  `\label{eq: original vector opt problem}`): `mem_meanConstraintSet_backwardDisintegratedLaw`,
  `isMaxOn_hierEntropyReal_meanConstraintSet`, `hierEntropyReal_eq_on_meanConstraintSet_iff`,
  `isGeoffrionProperlyEfficientHier_backwardDisintegratedLaw`,
  `isParetoOptimalHier_backwardDisintegratedLaw`.

## Formalization Notes

- In `Hierarchical_Maximum_Entropy.tex` (`arXiv:2509.01424v1`,
  Section 3, Theorem 3, lines 217–222), the linear scalarization theorem states that a
  distribution is Pareto optimal for the hierarchical maximum entropy problem if and only if it
  maximizes `H_{(σ, T)}` for some strictly positive weight vector `σ` (`∀ i, 0 < σ i`). While
  sufficiency holds unconditionally (`paretoOptimalHier_of_isMaxOn_hierEntropyReal`), necessity
  holds if and only if Pareto optimality is strengthened to Geoffrion proper efficiency
  (`isGeoffrionProperlyEfficientHier_iff_exists_pos_weights_isMaxOn`). On `Fin 3` coarsened to
  `Bool` (`finThreeHierarchy`) with loss `![0, 1, 2]` and mean `1`, the boundary distribution
  `(1/2, 0, 1/2)` (`finThreeParetoWitness`) is Pareto optimal
  (`isParetoOptimalHier_finThreeParetoWitness`) yet fails to maximize `H_{(σ, T)}` for any
  strictly positive weights (`not_exists_pos_weights_isMaxOn_finThreeParetoWitness`), because the
  derivative of the scalarized entropy along `(1 - t) P^* + t δ_1` is strictly positive for
  small `t > 0`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2509_01424

/-! ### 1. Feasible set and convexity under mixtures -/

section FeasibleSet

/-- Feasible set of probability measures on the base space `H.space ⟨0, _⟩` with finite
hierarchical entropy and expected loss `μ` under `L`. -/
def meanConstraintSet {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (μ : ℝ) :
    Set (Measure (H.space ⟨0, NeZero.pos d⟩)) :=
  {P | IsProbabilityMeasure P ∧ HasFiniteHierEntropy H P ∧ Integrable L P ∧ ∫ x, L x ∂P = μ}

/-- Definitional unfolding of `meanConstraintSet`. -/
theorem meanConstraintSet_def {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (μ : ℝ) :
    meanConstraintSet H L μ =
      {P | IsProbabilityMeasure P ∧ HasFiniteHierEntropy H P ∧ Integrable L P ∧
        ∫ x, L x ∂P = μ} := rfl

/-- Membership characterization for `meanConstraintSet`. -/
@[simp, grind =]
theorem mem_meanConstraintSet_iff {d : ℕ} [NeZero d] {H : HierarchicalSystem d}
    {L : H.space ⟨0, NeZero.pos d⟩ → ℝ} {μ : ℝ} {P : Measure (H.space ⟨0, NeZero.pos d⟩)} :
    P ∈ meanConstraintSet H L μ ↔
      IsProbabilityMeasure P ∧ HasFiniteHierEntropy H P ∧ Integrable L P ∧ ∫ x, L x ∂P = μ :=
  Iff.rfl

/-- Convex mixtures of feasible distributions in `meanConstraintSet H L μ` remain feasible. -/
theorem mem_meanConstraintSet_mix {d : ℕ} [NeZero d] {H : HierarchicalSystem d}
    {L : H.space ⟨0, NeZero.pos d⟩ → ℝ} {μ : ℝ}
    {P₁ P₂ : Measure (H.space ⟨0, NeZero.pos d⟩)}
    (h₁ : P₁ ∈ meanConstraintSet H L μ) (h₂ : P₂ ∈ meanConstraintSet H L μ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂ ∈ meanConstraintSet H L μ := by
  rcases h₁ with ⟨hprob₁, hfin₁, hint₁, hexp₁⟩
  rcases h₂ with ⟨hprob₂, hfin₂, hint₂, hexp₂⟩
  have hprob_mix : IsProbabilityMeasure (ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂) :=
    ⟨by
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one,
        ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]⟩
  refine ⟨hprob_mix, hasFiniteHierEntropy_mix H P₁ P₂ hfin₁ hfin₂ ha hb hab,
    (hint₁.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hint₂.smul_measure ENNReal.ofReal_ne_top), ?_⟩
  rw [integral_add_measure (hint₁.smul_measure ENNReal.ofReal_ne_top)
      (hint₂.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul,
    hexp₁, hexp₂]
  calc a * μ + b * μ = (a + b) * μ := by ring
    _ = μ := by rw [hab, one_mul]

end FeasibleSet

/-! ### 2. Multiobjective Pareto and Geoffrion proper efficiency -/

section ParetoDefinitions

/-- Negated levelwise entropies `i ↦ -H(P^{(i)})` casting hierarchical entropy maximization
as a multiobjective minimization objective. -/
def negLevelEntropies {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (P : Measure (H.space ⟨0, NeZero.pos d⟩)) (i : Fin d) : ℝ :=
  -entropyReal (H.refMeasure i) (H.levelLaw P i.1 i.2)

/-- Definitional unfolding of `negLevelEntropies`. -/
theorem negLevelEntropies_def {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (P : Measure (H.space ⟨0, NeZero.pos d⟩)) (i : Fin d) :
    negLevelEntropies H P i = -entropyReal (H.refMeasure i) (H.levelLaw P i.1 i.2) := rfl

/-- Evaluation lemma for `negLevelEntropies`. -/
@[simp, grind =]
theorem negLevelEntropies_apply {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (P : Measure (H.space ⟨0, NeZero.pos d⟩)) (i : Fin d) :
    negLevelEntropies H P i = -entropyReal (H.refMeasure i) (H.levelLaw P i.1 i.2) := rfl

/-- Weighted sum of `negLevelEntropies H` equals `-hierEntropyReal H σ`. -/
theorem weightedObj_negLevelEntropies {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (σ : Fin d → ℝ) (P : Measure (H.space ⟨0, NeZero.pos d⟩)) :
    Multiobjective.weightedObj σ (negLevelEntropies H) P = -hierEntropyReal H σ P := by
  simp only [Multiobjective.weightedObj_apply, negLevelEntropies_apply, hierEntropyReal_def,
    mul_neg, Finset.sum_neg_distrib]

/-- Minimizing the weighted sum of `negLevelEntropies H` on `S` is equivalent to maximizing
`hierEntropyReal H σ` on `S`. -/
theorem isMinOn_weightedObj_negLevelEntropies_iff_isMaxOn_hierEntropyReal
    {d : ℕ} [NeZero d] (H : HierarchicalSystem d) (σ : Fin d → ℝ)
    (S : Set (Measure (H.space ⟨0, NeZero.pos d⟩)))
    (PStar : Measure (H.space ⟨0, NeZero.pos d⟩)) :
    IsMinOn (Multiobjective.weightedObj σ (negLevelEntropies H)) S PStar ↔
      IsMaxOn (hierEntropyReal H σ) S PStar := by
  simp only [isMinOn_iff, isMaxOn_iff, weightedObj_negLevelEntropies, neg_le_neg_iff]

/-- Pareto optimality for the hierarchical maximum entropy problem `(H, L, μ)`: `PStar` is
feasible and no feasible `P` achieves at least as much entropy at every level while strictly
exceeding `PStar` at some level. -/
def IsParetoOptimalHier {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (μ : ℝ)
    (PStar : Measure (H.space ⟨0, NeZero.pos d⟩)) : Prop :=
  Multiobjective.IsEfficient (meanConstraintSet H L μ) (negLevelEntropies H) PStar

/-- Definitional unfolding of `IsParetoOptimalHier`. -/
theorem isParetoOptimalHier_def {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (μ : ℝ)
    (PStar : Measure (H.space ⟨0, NeZero.pos d⟩)) :
    IsParetoOptimalHier H L μ PStar =
      Multiobjective.IsEfficient (meanConstraintSet H L μ) (negLevelEntropies H) PStar := rfl

/-- Maximization characterization of `IsParetoOptimalHier`: `PStar ∈ meanConstraintSet H L μ`
and any feasible `P` with `H(PStar^{(i)}) ≤ H(P^{(i)})` for all `i` satisfies
`H(P^{(i)}) = H(PStar^{(i)})` for all `i`. -/
@[simp, grind =]
theorem isParetoOptimalHier_iff {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (μ : ℝ)
    (PStar : Measure (H.space ⟨0, NeZero.pos d⟩)) :
    IsParetoOptimalHier H L μ PStar ↔
      PStar ∈ meanConstraintSet H L μ ∧
        ∀ P ∈ meanConstraintSet H L μ,
          (∀ i : Fin d,
            entropyReal (H.refMeasure i) (H.levelLaw PStar i.1 i.2) ≤
              entropyReal (H.refMeasure i) (H.levelLaw P i.1 i.2)) →
          ∀ i : Fin d,
            entropyReal (H.refMeasure i) (H.levelLaw P i.1 i.2) =
              entropyReal (H.refMeasure i) (H.levelLaw PStar i.1 i.2) := by
  rw [isParetoOptimalHier_def, Multiobjective.isEfficient_iff_eq_of_le]
  refine and_congr_right fun _ ↦ forall₂_congr fun P _ ↦ ?_
  simp only [Pi.le_def, funext_iff, negLevelEntropies_apply, neg_le_neg_iff, neg_inj]

/-- Non-dominance characterization of `IsParetoOptimalHier`: no feasible `P` has
`H(PStar^{(i)}) ≤ H(P^{(i)})` for all `i` with strict inequality `H(PStar^{(j)}) < H(P^{(j)})`
for some `j`. -/
theorem isParetoOptimalHier_iff_not_dominates {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (μ : ℝ)
    (PStar : Measure (H.space ⟨0, NeZero.pos d⟩)) :
    IsParetoOptimalHier H L μ PStar ↔
      PStar ∈ meanConstraintSet H L μ ∧
        ¬ ∃ P ∈ meanConstraintSet H L μ,
          (∀ i : Fin d,
            entropyReal (H.refMeasure i) (H.levelLaw PStar i.1 i.2) ≤
              entropyReal (H.refMeasure i) (H.levelLaw P i.1 i.2)) ∧
          ∃ j : Fin d,
            entropyReal (H.refMeasure j) (H.levelLaw PStar j.1 j.2) <
              entropyReal (H.refMeasure j) (H.levelLaw P j.1 j.2) := by
  rw [isParetoOptimalHier_def, Multiobjective.isEfficient_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [Pi.lt_def, Pi.le_def, negLevelEntropies_apply, neg_le_neg_iff, neg_lt_neg_iff,
    not_exists, not_and]

/-- Feasibility projection for `IsParetoOptimalHier`. -/
theorem IsParetoOptimalHier.mem {d : ℕ} [NeZero d] {H : HierarchicalSystem d}
    {L : H.space ⟨0, NeZero.pos d⟩ → ℝ} {μ : ℝ}
    {PStar : Measure (H.space ⟨0, NeZero.pos d⟩)} (h : IsParetoOptimalHier H L μ PStar) :
    PStar ∈ meanConstraintSet H L μ := h.1

/-- No feasible distribution strictly dominates a Pareto optimal distribution in all level
entropies simultaneously. -/
theorem IsParetoOptimalHier.not_stronglyDominates {d : ℕ} [NeZero d] {H : HierarchicalSystem d}
    {L : H.space ⟨0, NeZero.pos d⟩ → ℝ} {μ : ℝ}
    {PStar P : Measure (H.space ⟨0, NeZero.pos d⟩)}
    (h : IsParetoOptimalHier H L μ PStar) (hP : P ∈ meanConstraintSet H L μ) :
    ¬ Multiobjective.StronglyDominates (negLevelEntropies H P) (negLevelEntropies H PStar) :=
  h.isWeaklyEfficient.not_stronglyDominates hP

/-- Pareto front `\mathcal{P}` of all Pareto optimal distributions for the hierarchical maximum
entropy problem `(H, L, μ)`. -/
def paretoFrontHier {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (μ : ℝ) :
    Set (Measure (H.space ⟨0, NeZero.pos d⟩)) :=
  {P | IsParetoOptimalHier H L μ P}

/-- Definitional unfolding of `paretoFrontHier`. -/
theorem paretoFrontHier_def {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (μ : ℝ) :
    paretoFrontHier H L μ = {P | IsParetoOptimalHier H L μ P} := rfl

/-- Membership characterization for `paretoFrontHier`. -/
@[simp, grind =]
theorem mem_paretoFrontHier_iff {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (μ : ℝ)
    (P : Measure (H.space ⟨0, NeZero.pos d⟩)) :
    P ∈ paretoFrontHier H L μ ↔ IsParetoOptimalHier H L μ P := Iff.rfl

/-- Geoffrion proper efficiency for the hierarchical maximum entropy problem `(H, L, μ)`: `PStar`
is Pareto optimal and admits a uniform trade-off bound `M > 0` between entropy gain at any
level `i` and entropy loss at some level `j`. -/
def IsGeoffrionProperlyEfficientHier {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (μ : ℝ)
    (PStar : Measure (H.space ⟨0, NeZero.pos d⟩)) : Prop :=
  Multiobjective.IsGeoffrionProperlyEfficient (meanConstraintSet H L μ) (negLevelEntropies H) PStar

/-- Definitional unfolding of `IsGeoffrionProperlyEfficientHier`. -/
theorem isGeoffrionProperlyEfficientHier_def {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (μ : ℝ)
    (PStar : Measure (H.space ⟨0, NeZero.pos d⟩)) :
    IsGeoffrionProperlyEfficientHier H L μ PStar =
      Multiobjective.IsGeoffrionProperlyEfficient (meanConstraintSet H L μ)
        (negLevelEntropies H) PStar := rfl

/-- Maximization trade-off characterization of `IsGeoffrionProperlyEfficientHier`. -/
@[simp, grind =]
theorem isGeoffrionProperlyEfficientHier_iff {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (μ : ℝ)
    (PStar : Measure (H.space ⟨0, NeZero.pos d⟩)) :
    IsGeoffrionProperlyEfficientHier H L μ PStar ↔
      IsParetoOptimalHier H L μ PStar ∧
        ∃ M : ℝ, 0 < M ∧
          ∀ P ∈ meanConstraintSet H L μ, ∀ i : Fin d,
            entropyReal (H.refMeasure i) (H.levelLaw PStar i.1 i.2) <
              entropyReal (H.refMeasure i) (H.levelLaw P i.1 i.2) →
            ∃ j : Fin d,
              entropyReal (H.refMeasure j) (H.levelLaw P j.1 j.2) <
                entropyReal (H.refMeasure j) (H.levelLaw PStar j.1 j.2) ∧
              entropyReal (H.refMeasure i) (H.levelLaw P i.1 i.2) -
                entropyReal (H.refMeasure i) (H.levelLaw PStar i.1 i.2) ≤
                M * (entropyReal (H.refMeasure j) (H.levelLaw PStar j.1 j.2) -
                  entropyReal (H.refMeasure j) (H.levelLaw P j.1 j.2)) := by
  rw [isGeoffrionProperlyEfficientHier_def, Multiobjective.isGeoffrionProperlyEfficient_iff,
    isParetoOptimalHier_def]
  refine and_congr_right fun _ ↦ exists_congr fun M ↦ and_congr_right fun _ ↦
    forall₂_congr fun P _ ↦ forall_congr' fun i ↦ ?_
  simp only [negLevelEntropies_apply, neg_lt_neg_iff, neg_sub_neg]

/-- Every Geoffrion properly efficient hierarchical distribution is Pareto optimal. -/
theorem IsGeoffrionProperlyEfficientHier.isParetoOptimalHier {d : ℕ} [NeZero d]
    {H : HierarchicalSystem d} {L : H.space ⟨0, NeZero.pos d⟩ → ℝ} {μ : ℝ}
    {PStar : Measure (H.space ⟨0, NeZero.pos d⟩)}
    (h : IsGeoffrionProperlyEfficientHier H L μ PStar) :
    IsParetoOptimalHier H L μ PStar := h.isEfficient

/-- Feasibility projection for `IsGeoffrionProperlyEfficientHier`. -/
theorem IsGeoffrionProperlyEfficientHier.mem {d : ℕ} [NeZero d]
    {H : HierarchicalSystem d} {L : H.space ⟨0, NeZero.pos d⟩ → ℝ} {μ : ℝ}
    {PStar : Measure (H.space ⟨0, NeZero.pos d⟩)}
    (h : IsGeoffrionProperlyEfficientHier H L μ PStar) :
    PStar ∈ meanConstraintSet H L μ :=
  Multiobjective.IsGeoffrionProperlyEfficient.mem h

end ParetoDefinitions

/-! ### 3. Linear scalarization sufficiency and Geoffrion characterization -/

section LinearScalarization

/-- Any feasible maximizer of `hierEntropyReal H σ` with strictly positive weights `σ i > 0`
is Geoffrion properly efficient. -/
theorem geoffrionProperlyEfficientHier_of_isMaxOn_hierEntropyReal {d : ℕ} [NeZero d]
    {H : HierarchicalSystem d} {L : H.space ⟨0, NeZero.pos d⟩ → ℝ} {μ : ℝ} {σ : Fin d → ℝ}
    {PStar : Measure (H.space ⟨0, NeZero.pos d⟩)}
    (hPStar : PStar ∈ meanConstraintSet H L μ) (hσ : ∀ i, 0 < σ i)
    (hmax : IsMaxOn (hierEntropyReal H σ) (meanConstraintSet H L μ) PStar) :
    IsGeoffrionProperlyEfficientHier H L μ PStar :=
  Multiobjective.isGeoffrionProperlyEfficient_of_isMinOn_weightedObj hPStar hσ
    ((isMinOn_weightedObj_negLevelEntropies_iff_isMaxOn_hierEntropyReal H σ _ PStar).mpr hmax)

/-- Any feasible maximizer of `hierEntropyReal H σ` with strictly positive weights `σ i > 0`
is Pareto optimal for the hierarchical maximum entropy problem. -/
theorem paretoOptimalHier_of_isMaxOn_hierEntropyReal {d : ℕ} [NeZero d]
    {H : HierarchicalSystem d} {L : H.space ⟨0, NeZero.pos d⟩ → ℝ} {μ : ℝ} {σ : Fin d → ℝ}
    {PStar : Measure (H.space ⟨0, NeZero.pos d⟩)}
    (hPStar : PStar ∈ meanConstraintSet H L μ) (hσ : ∀ i, 0 < σ i)
    (hmax : IsMaxOn (hierEntropyReal H σ) (meanConstraintSet H L μ) PStar) :
    IsParetoOptimalHier H L μ PStar :=
  Multiobjective.isEfficient_of_isMinOn_weightedObj hPStar hσ
    ((isMinOn_weightedObj_negLevelEntropies_iff_isMaxOn_hierEntropyReal H σ _ PStar).mpr hmax)

private def measureToSigned {α : Type*} [MeasurableSpace α] (P : Measure α) :
    SignedMeasure α := by
  classical
  exact if h : IsFiniteMeasure P then @Measure.toSignedMeasure _ _ P h else 0

private lemma measureToSigned_of_isFiniteMeasure {α : Type*} [MeasurableSpace α]
    (P : Measure α) [h : IsFiniteMeasure P] :
    measureToSigned P = @Measure.toSignedMeasure _ _ P h := by
  classical
  exact dite_eq_left h

private lemma measureToSigned_inj {α : Type*} [MeasurableSpace α]
    {P₁ P₂ : Measure α} [IsFiniteMeasure P₁] [IsFiniteMeasure P₂]
    (h : measureToSigned P₁ = measureToSigned P₂) : P₁ = P₂ := by
  rw [measureToSigned_of_isFiniteMeasure P₁, measureToSigned_of_isFiniteMeasure P₂] at h
  exact Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp h

private lemma measureToSigned_mix {α : Type*} [MeasurableSpace α]
    (P₁ P₂ : Measure α) [IsFiniteMeasure P₁] [IsFiniteMeasure P₂]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    measureToSigned (ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂) =
      a • measureToSigned P₁ + b • measureToSigned P₂ := by
  have hfin₁ : IsFiniteMeasure (ENNReal.ofReal a • P₁) :=
    ⟨by
      rw [_root_.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P₁ _)⟩
  have hfin₂ : IsFiniteMeasure (ENNReal.ofReal b • P₂) :=
    ⟨by
      rw [_root_.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P₂ _)⟩
  have hfin : IsFiniteMeasure (ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂) :=
    ⟨by
      rw [_root_.add_apply]
      exact ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _, measure_lt_top _ _⟩⟩
  rw [measureToSigned_of_isFiniteMeasure (ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂),
    measureToSigned_of_isFiniteMeasure P₁, measureToSigned_of_isFiniteMeasure P₂]
  ext E hE
  rw [Measure.toSignedMeasure_apply_measurable hE,
    measureReal_add_apply (measure_ne_top _ E) (measure_ne_top _ E),
    measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb,
    _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
    Measure.toSignedMeasure_apply_measurable hE, Measure.toSignedMeasure_apply_measurable hE,
    smul_eq_mul, smul_eq_mul]

private def signedToMeasureOn {α : Type*} [MeasurableSpace α]
    (S : Set (Measure α)) (s : SignedMeasure α) : Measure α := by
  classical
  exact if h : ∃ P ∈ S, measureToSigned P = s then Classical.choose h else 0

private lemma signedToMeasureOn_measureToSigned {α : Type*} [MeasurableSpace α]
    {S : Set (Measure α)} (hfin : ∀ P ∈ S, IsFiniteMeasure P) {P : Measure α} (hP : P ∈ S) :
    signedToMeasureOn S (measureToSigned P) = P := by
  classical
  have hex : ∃ Q ∈ S, measureToSigned Q = measureToSigned P := ⟨P, hP, rfl⟩
  rw [signedToMeasureOn, dite_eq_left hex]
  have hQ_mem : Classical.choose hex ∈ S := (Classical.choose_spec hex).1
  have hQ_eq : measureToSigned (Classical.choose hex) = measureToSigned P :=
    (Classical.choose_spec hex).2
  exact @measureToSigned_inj _ _ _ _ (hfin _ hQ_mem) (hfin _ hP) hQ_eq

/-- **Geoffrion linear-scalarization characterization**: a distribution `PStar` is Geoffrion
properly efficient for the hierarchical maximum entropy problem `(H, L, μ)` if and only if
`PStar ∈ meanConstraintSet H L μ` and `PStar` maximizes `hierEntropyReal H σ` on
`meanConstraintSet H L μ` for some strictly positive weight vector `σ` (`∀ i, 0 < σ i`). -/
theorem isGeoffrionProperlyEfficientHier_iff_exists_pos_weights_isMaxOn {d : ℕ} [NeZero d]
    (H : HierarchicalSystem d) (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (μ : ℝ)
    (PStar : Measure (H.space ⟨0, NeZero.pos d⟩)) :
    IsGeoffrionProperlyEfficientHier H L μ PStar ↔
      PStar ∈ meanConstraintSet H L μ ∧
        ∃ σ : Fin d → ℝ, (∀ i, 0 < σ i) ∧
          IsMaxOn (hierEntropyReal H σ) (meanConstraintSet H L μ) PStar := by
  refine ⟨fun hG ↦ ?_,
    fun ⟨hPStar, _, hσ, hmax⟩ ↦ geoffrionProperlyEfficientHier_of_isMaxOn_hierEntropyReal
      hPStar hσ hmax⟩
  have hPStar : PStar ∈ meanConstraintSet H L μ := hG.mem
  refine ⟨hPStar, ?_⟩
  let S := meanConstraintSet H L μ
  let S_signed : Set (SignedMeasure (H.space ⟨0, NeZero.pos d⟩)) := measureToSigned '' S
  let J_signed : SignedMeasure (H.space ⟨0, NeZero.pos d⟩) → Fin d → ℝ :=
    fun s i ↦ negLevelEntropies H (signedToMeasureOn S s) i
  have hS_fin : ∀ P ∈ S, IsFiniteMeasure P := fun P hP ↦ by have := hP.1; infer_instance
  have hJ_eq : ∀ P ∈ S, J_signed (measureToSigned P) = negLevelEntropies H P := fun P hP ↦ by
    ext i; simp only [J_signed, signedToMeasureOn_measureToSigned hS_fin hP]
  have hConvS : Convex ℝ S_signed := by
    rintro _ ⟨P₁, hP₁, rfl⟩ _ ⟨P₂, hP₂, rfl⟩ a b ha hb _
    have := hP₁.1; have := hP₂.1
    refine ⟨ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂,
      mem_meanConstraintSet_mix hP₁ hP₂ ha hb ‹_›, ?_⟩
    exact measureToSigned_mix P₁ P₂ ha hb
  have hConvJ : ∀ i : Fin d, ConvexOn ℝ S_signed (fun s ↦ J_signed s i) := fun i ↦ by
    refine ⟨hConvS, ?_⟩
    rintro _ ⟨P₁, hP₁, rfl⟩ _ ⟨P₂, hP₂, rfl⟩ a b ha hb hab
    have := hP₁.1; have := hP₂.1
    let P_mix := ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂
    have hP_mix : P_mix ∈ S := mem_meanConstraintSet_mix hP₁ hP₂ ha hb hab
    dsimp only
    rw [← measureToSigned_mix P₁ P₂ ha hb,
      congrFun (hJ_eq P_mix hP_mix) i,
      congrFun (hJ_eq P₁ hP₁) i,
      congrFun (hJ_eq P₂ hP₂) i]
    simp only [negLevelEntropies_apply, smul_eq_mul]
    have hprob₁ := instIsProbabilityMeasureLevelLaw H P₁ i.1 i.2
    have hprob₂ := instIsProbabilityMeasureLevelLaw H P₂ i.1 i.2
    rw [H.levelLaw_smul_add P₁ P₂ (ENNReal.ofReal a) (ENNReal.ofReal b) i.1 i.2]
    have hent := entropyReal_mix_ge (H.refMeasure i) (H.levelLaw P₁ i.1 i.2)
      (H.levelLaw P₂ i.1 i.2) (hP₁.2.1 i) (hP₂.2.1 i) ha hb hab
    linarith
  have hGeof_signed : Multiobjective.IsGeoffrionProperlyEfficient S_signed J_signed
      (measureToSigned PStar) := by
    rw [Multiobjective.isGeoffrionProperlyEfficient_iff, Multiobjective.isEfficient_iff]
    rw [isGeoffrionProperlyEfficientHier_def, Multiobjective.isGeoffrionProperlyEfficient_iff,
      Multiobjective.isEfficient_iff] at hG
    rcases hG with ⟨⟨_, hEff⟩, M, hM, hTrade⟩
    refine ⟨⟨⟨PStar, hPStar, rfl⟩, ?_⟩, M, hM, ?_⟩
    · rintro _ ⟨P, hP, rfl⟩
      rw [hJ_eq P hP, hJ_eq PStar hPStar]
      exact hEff P hP
    · rintro _ ⟨P, hP, rfl⟩ i hi
      rw [hJ_eq P hP, hJ_eq PStar hPStar] at hi ⊢
      obtain ⟨j, hj1, hj2⟩ := hTrade P hP i hi
      exact ⟨j, hj1, hj2⟩
  obtain ⟨σ, hσ, hmin⟩ :=
    Multiobjective.exists_pos_weights_isMinOn_weightedObj_of_isGeoffrionProperlyEfficient
      hConvS hConvJ hGeof_signed
  refine ⟨σ, hσ, ?_⟩
  rw [← isMinOn_weightedObj_negLevelEntropies_iff_isMaxOn_hierEntropyReal]
  intro P hP
  have hle := hmin ⟨P, hP, rfl⟩
  rw [Set.mem_ofPred_eq] at hle ⊢
  simp only [Multiobjective.weightedObj_apply, hJ_eq PStar hPStar, hJ_eq P hP] at hle
  exact hle

end LinearScalarization

/-! ### 4. Constrained optimality and Pareto efficiency of backward-disintegrated laws -/

section BackwardDisintegratedPareto

/-- At a Lagrange multiplier `lamStar` achieving expected loss `μ`, the backward-disintegrated
distribution `backwardDisintegratedLaw H L σ lamStar` belongs to `meanConstraintSet H L μ`. -/
theorem mem_meanConstraintSet_backwardDisintegratedLaw {d : ℕ} [NeZero d]
    (H : HierarchicalSystem d) [∀ i : Fin d, StandardBorelSpace (H.space i)]
    [∀ i : Fin d, Nonempty (H.space i)] [NeZero (H.refMeasure ⟨0, NeZero.pos d⟩)]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i)
    {lamStar μ : ℝ} (hsched : ValidRenormSchedule H L σ lamStar)
    (hfin : HasFiniteHierEntropy H (backwardDisintegratedLaw H L σ lamStar))
    (hint : Integrable L (backwardDisintegratedLaw H L σ lamStar))
    (hmean : ∫ x, L x ∂(backwardDisintegratedLaw H L σ lamStar) = μ) :
    backwardDisintegratedLaw H L σ lamStar ∈ meanConstraintSet H L μ :=
  ⟨isProbabilityMeasure_backwardDisintegratedLaw H L hσ lamStar hsched, hfin, hint, hmean⟩

/-- At a mean-feasible multiplier `lamStar`, `backwardDisintegratedLaw H L σ lamStar` maximizes
the scalarized hierarchical entropy `hierEntropyReal H σ` over `meanConstraintSet H L μ`. -/
theorem isMaxOn_hierEntropyReal_meanConstraintSet {d : ℕ} [NeZero d]
    (H : HierarchicalSystem d) [∀ i : Fin d, StandardBorelSpace (H.space i)]
    [∀ i : Fin d, Nonempty (H.space i)] [NeZero (H.refMeasure ⟨0, NeZero.pos d⟩)]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i)
    {lamStar μ : ℝ} (hsched : ValidRenormSchedule H L σ lamStar)
    (hfin : HasFiniteHierEntropy H (backwardDisintegratedLaw H L σ lamStar))
    (hint : Integrable L (backwardDisintegratedLaw H L σ lamStar))
    (hmean : ∫ x, L x ∂(backwardDisintegratedLaw H L σ lamStar) = μ) :
    IsMaxOn (hierEntropyReal H σ) (meanConstraintSet H L μ)
      (backwardDisintegratedLaw H L σ lamStar) := by
  intro P hP
  have hle : hierEntropyReal H σ P - lamStar * ∫ x, L x ∂P ≤
      hierEntropyReal H σ (backwardDisintegratedLaw H L σ lamStar) -
        lamStar * ∫ x, L x ∂(backwardDisintegratedLaw H L σ lamStar) :=
    isMaxOn_hierEntropyReal_sub_expect H L hσ lamStar hsched hfin hint ⟨hP.1, hP.2.1, hP.2.2.1⟩
  rw [hP.2.2.2, hmean] at hle
  rw [Set.mem_ofPred_eq]
  linarith

/-- On `meanConstraintSet H L μ`, `backwardDisintegratedLaw H L σ lamStar` is the unique
maximizer of `hierEntropyReal H σ` at a mean-feasible multiplier `lamStar`. -/
theorem hierEntropyReal_eq_on_meanConstraintSet_iff {d : ℕ} [NeZero d]
    (H : HierarchicalSystem d) [∀ i : Fin d, StandardBorelSpace (H.space i)]
    [∀ i : Fin d, Nonempty (H.space i)] [NeZero (H.refMeasure ⟨0, NeZero.pos d⟩)]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i)
    {lamStar μ : ℝ} (hsched : ValidRenormSchedule H L σ lamStar)
    (hfin : HasFiniteHierEntropy H (backwardDisintegratedLaw H L σ lamStar))
    (hint : Integrable L (backwardDisintegratedLaw H L σ lamStar))
    (hmean : ∫ x, L x ∂(backwardDisintegratedLaw H L σ lamStar) = μ)
    {P : Measure (H.space ⟨0, NeZero.pos d⟩)} (hP : P ∈ meanConstraintSet H L μ) :
    hierEntropyReal H σ P = hierEntropyReal H σ (backwardDisintegratedLaw H L σ lamStar) ↔
      P = backwardDisintegratedLaw H L σ lamStar := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hprobP : IsProbabilityMeasure P := hP.1
  have hprob_bw : IsProbabilityMeasure (backwardDisintegratedLaw H L σ lamStar) :=
    isProbabilityMeasure_backwardDisintegratedLaw H L hσ lamStar hsched
  have hbw_val := (hierEntropyReal_sub_expect_eq_iff H L hσ lamStar hsched
    (backwardDisintegratedLaw H L σ lamStar) hfin hint).mpr rfl
  refine (hierEntropyReal_sub_expect_eq_iff H L hσ lamStar hsched P hP.2.1 hP.2.2.1).mp ?_
  rw [heq, hP.2.2.2, ← hmean, hbw_val]

/-- At a mean-feasible multiplier `lamStar` with strictly positive weights `σ i > 0`,
`backwardDisintegratedLaw H L σ lamStar` is Geoffrion properly efficient for `(H, L, μ)`. -/
theorem isGeoffrionProperlyEfficientHier_backwardDisintegratedLaw {d : ℕ} [NeZero d]
    (H : HierarchicalSystem d) [∀ i : Fin d, StandardBorelSpace (H.space i)]
    [∀ i : Fin d, Nonempty (H.space i)] [NeZero (H.refMeasure ⟨0, NeZero.pos d⟩)]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i)
    {lamStar μ : ℝ} (hsched : ValidRenormSchedule H L σ lamStar)
    (hfin : HasFiniteHierEntropy H (backwardDisintegratedLaw H L σ lamStar))
    (hint : Integrable L (backwardDisintegratedLaw H L σ lamStar))
    (hmean : ∫ x, L x ∂(backwardDisintegratedLaw H L σ lamStar) = μ) :
    IsGeoffrionProperlyEfficientHier H L μ (backwardDisintegratedLaw H L σ lamStar) :=
  geoffrionProperlyEfficientHier_of_isMaxOn_hierEntropyReal
    (mem_meanConstraintSet_backwardDisintegratedLaw H L hσ hsched hfin hint hmean) hσ
    (isMaxOn_hierEntropyReal_meanConstraintSet H L hσ hsched hfin hint hmean)

/-- At a mean-feasible multiplier `lamStar` with strictly positive weights `σ i > 0`,
`backwardDisintegratedLaw H L σ lamStar` is Pareto optimal for `(H, L, μ)`. -/
theorem isParetoOptimalHier_backwardDisintegratedLaw {d : ℕ} [NeZero d]
    (H : HierarchicalSystem d) [∀ i : Fin d, StandardBorelSpace (H.space i)]
    [∀ i : Fin d, Nonempty (H.space i)] [NeZero (H.refMeasure ⟨0, NeZero.pos d⟩)]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i)
    {lamStar μ : ℝ} (hsched : ValidRenormSchedule H L σ lamStar)
    (hfin : HasFiniteHierEntropy H (backwardDisintegratedLaw H L σ lamStar))
    (hint : Integrable L (backwardDisintegratedLaw H L σ lamStar))
    (hmean : ∫ x, L x ∂(backwardDisintegratedLaw H L σ lamStar) = μ) :
    IsParetoOptimalHier H L μ (backwardDisintegratedLaw H L σ lamStar) :=
  (isGeoffrionProperlyEfficientHier_backwardDisintegratedLaw
    H L hσ hsched hfin hint hmean).isParetoOptimalHier

end BackwardDisintegratedPareto

/-! ### 5. Explicit counterexample on `Fin 3` to unrestricted linear scalarization -/

section FinThreeCounterexample

/-- Coarse-graining map from `Fin 3` to `Bool` collapsing `{0, 1}` to `false` and mapping `2`
to `true`. -/
def finThreeToBool : Fin 3 → Bool
  | 0 => false
  | 1 => false
  | 2 => true

/-- Two-level finite hierarchical system `Fin 3 → Bool` with counting reference measures and
coarse-graining map `finThreeToBool`. -/
@[reducible]
def finThreeHierarchy : HierarchicalSystem 2 where
  space
    | ⟨0, _⟩ => Fin 3
    | ⟨_ + 1, _⟩ => Bool
  instMeasurableSpace
    | ⟨0, _⟩ => inferInstanceAs (MeasurableSpace (Fin 3))
    | ⟨_ + 1, _⟩ => inferInstanceAs (MeasurableSpace Bool)
  refMeasure
    | ⟨0, _⟩ => (Measure.count : Measure (Fin 3))
    | ⟨_ + 1, _⟩ => (Measure.count : Measure Bool)
  instSigmaFinite
    | ⟨0, _⟩ => inferInstanceAs (SigmaFinite (Measure.count : Measure (Fin 3)))
    | ⟨_ + 1, _⟩ => inferInstanceAs (SigmaFinite (Measure.count : Measure Bool))
  map
    | 0, _, x => finThreeToBool x
  measurable_map
    | 0, _ => fun _ _ ↦ (Set.to_countable _).measurableSet

/-- Linear loss function `L = (0, 1, 2)` on `Fin 3`. -/
def finThreeLoss : Fin 3 → ℝ := ![0, 1, 2]

/-- Boundary distribution `(1/2, 0, 1/2)` on `Fin 3`, supported on `{0, 2}`. -/
def finThreeParetoWitness : Measure (Fin 3) :=
  ENNReal.ofReal (1 / 2) • Measure.dirac 0 + ENNReal.ofReal (1 / 2) • Measure.dirac 2

private lemma measurable_finThreeToBool : Measurable finThreeToBool :=
  fun _ _ ↦ (Set.to_countable _).measurableSet

instance isProbabilityMeasure_finThreeParetoWitness :
    IsProbabilityMeasure finThreeParetoWitness :=
  ⟨by
    simp only [finThreeParetoWitness, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩

private lemma finThreeParetoWitness_apply_singleton (x : Fin 3) :
    finThreeParetoWitness {x} = if x = 1 then 0 else ENNReal.ofReal (1 / 2) := by
  fin_cases x <;>
    rw [finThreeParetoWitness, _root_.add_apply, _root_.smul_apply,
      _root_.smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _)] <;>
    simp

private lemma finThreeParetoWitness_real_singleton (x : Fin 3) :
    finThreeParetoWitness.real {x} = if x = 1 then 0 else 1 / 2 := by
  rw [Measure.real, finThreeParetoWitness_apply_singleton]
  split_ifs <;> simp

private lemma finThreeParetoWitness_map_apply (b : Bool) :
    (finThreeParetoWitness.map finThreeToBool) {b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [Measure.map_apply measurable_finThreeToBool (measurableSet_singleton b)]
  rcases b with _ | _
  · have hpre : finThreeToBool ⁻¹' {false} = ({0, 1} : Set (Fin 3)) := by
      ext x; fin_cases x <;> simp [finThreeToBool]
    have hmeas01 : MeasurableSet ({0, 1} : Set (Fin 3)) :=
      (measurableSet_singleton (0 : Fin 3)).union (measurableSet_singleton (1 : Fin 3))
    have h0 : (0 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := by simp
    have h2 : (2 : Fin 3) ∉ ({0, 1} : Set (Fin 3)) := by simp
    rw [hpre, finThreeParetoWitness, _root_.add_apply, _root_.smul_apply,
      _root_.smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ hmeas01, Measure.dirac_apply' _ hmeas01]
    simp [h0, h2, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two]
  · have hpre : finThreeToBool ⁻¹' {true} = ({2} : Set (Fin 3)) := by
      ext x; fin_cases x <;> simp [finThreeToBool]
    have hmeas2 : MeasurableSet ({2} : Set (Fin 3)) := measurableSet_singleton (2 : Fin 3)
    have h0 : (0 : Fin 3) ∉ ({2} : Set (Fin 3)) := by simp
    have h2 : (2 : Fin 3) ∈ ({2} : Set (Fin 3)) := by simp
    rw [hpre, finThreeParetoWitness, _root_.add_apply, _root_.smul_apply,
      _root_.smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ hmeas2, Measure.dirac_apply' _ hmeas2]
    simp [h0, h2, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two]

/-- The boundary distribution `(1/2, 0, 1/2)` belongs to `meanConstraintSet` for
`finThreeHierarchy` with loss `(0, 1, 2)` and expected loss `1`. -/
theorem finThreeParetoWitness_mem_meanConstraintSet :
    finThreeParetoWitness ∈ meanConstraintSet finThreeHierarchy finThreeLoss 1 := by
  refine ⟨inferInstance, ?_, Integrable.of_finite, ?_⟩
  · intro i
    fin_cases i
    · exact hasFiniteEntropy_count_of_fintype finThreeParetoWitness
    · exact hasFiniteEntropy_count_of_fintype (finThreeParetoWitness.map finThreeToBool)
  · rw [integral_fintype (μ := finThreeParetoWitness) Integrable.of_finite, Fin.sum_univ_three]
    simp [finThreeLoss, finThreeParetoWitness_real_singleton]

private lemma mem_finThree_constraint_eq {P : Measure (Fin 3)}
    (hP : P ∈ meanConstraintSet finThreeHierarchy finThreeLoss 1) :
    P.real {0} = (1 - P.real {1}) / 2 ∧
      P.real {2} = (1 - P.real {1}) / 2 ∧
      0 ≤ P.real {1} ∧ P.real {1} ≤ 1 := by
  rcases hP with ⟨hprob, _, _, hexp⟩
  have hsum : P.real {0} + P.real {1} + P.real {2} = 1 := by
    have huniv : P.real Set.univ = 1 := probReal_univ
    have hpart : (Set.univ : Set (Fin 3)) = {0} ∪ ({1} ∪ {2}) := by
      ext x; fin_cases x <;> simp
    rw [hpart, measureReal_union (by simp) (by measurability),
      measureReal_union (by simp) (by measurability)] at huniv
    linarith
  have hmean : P.real {1} + 2 * P.real {2} = 1 := by
    rw [integral_fintype (μ := P) Integrable.of_finite, Fin.sum_univ_three] at hexp
    simp [finThreeLoss] at hexp
    linarith
  have h0 : 0 ≤ P.real {0} := measureReal_nonneg
  have h1 : 0 ≤ P.real {1} := measureReal_nonneg
  refine ⟨by linarith, by linarith, h1, by linarith⟩

/-- The boundary distribution `(1/2, 0, 1/2)` is Pareto optimal for `finThreeHierarchy` with
loss `(0, 1, 2)` and expected loss `1`: any feasible distribution `P` with level entropies at
least those of `finThreeParetoWitness` attains the maximum coarse-grained entropy `log 2` on
`Bool`, forcing `P.map finThreeToBool` to be uniform and hence `P = finThreeParetoWitness`. -/
theorem isParetoOptimalHier_finThreeParetoWitness :
    IsParetoOptimalHier finThreeHierarchy finThreeLoss 1 finThreeParetoWitness := by
  rw [isParetoOptimalHier_iff]
  refine ⟨finThreeParetoWitness_mem_meanConstraintSet, fun P hP hge ↦ ?_⟩
  have hprobP : IsProbabilityMeasure P := hP.1
  have hprobP_map : IsProbabilityMeasure (P.map finThreeToBool) :=
    ⟨by
      rw [Measure.map_apply measurable_finThreeToBool MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
  have h1_ge := hge 1
  simp only [Fin.val_one, HierarchicalSystem.levelLaw_succ,
    HierarchicalSystem.levelLaw_zero] at h1_ge
  have h_ent_star :
      entropyReal Measure.count (finThreeParetoWitness.map finThreeToBool) = Real.log 2 := by
    rw [entropyReal_count_eq_shannonEntropyReal,
      show Real.log 2 = Real.log (Fintype.card Bool) by simp,
      InformationTheory.shannonEntropyReal_eq_log_card_iff]
    intro b
    rw [finThreeParetoWitness_map_apply b]
    simp
  have h_ent_P_le : entropyReal Measure.count (P.map finThreeToBool) ≤ Real.log 2 := by
    rw [entropyReal_count_eq_shannonEntropyReal]
    simpa using InformationTheory.shannonEntropyReal_le_log_card (P.map finThreeToBool)
  have h_ent_P_eq : entropyReal Measure.count (P.map finThreeToBool) = Real.log 2 :=
    le_antisymm h_ent_P_le (h_ent_star ▸ h1_ge)
  have h_unif := (InformationTheory.shannonEntropyReal_eq_log_card_iff (P.map finThreeToBool)).mp
    (by rw [← entropyReal_count_eq_shannonEntropyReal, h_ent_P_eq]; simp)
  have hP2_meas : P {2} = ENNReal.ofReal (1 / 2) := by
    have htrue := h_unif true
    rw [Measure.map_apply measurable_finThreeToBool (measurableSet_singleton true)] at htrue
    have hpre : finThreeToBool ⁻¹' {true} = ({2} : Set (Fin 3)) := by
      ext x; fin_cases x <;> simp [finThreeToBool]
    rw [hpre] at htrue
    simpa [ENNReal.ofReal_inv_of_pos zero_lt_two] using htrue
  have hP2_real : P.real {2} = 1 / 2 := by
    rw [Measure.real, hP2_meas, ENNReal.toReal_ofReal (by norm_num)]
  obtain ⟨hP0_eq, hP2_eq, _, _⟩ := mem_finThree_constraint_eq hP
  have hP1_real : P.real {1} = 0 := by linarith
  have hP0_real : P.real {0} = 1 / 2 := by linarith
  have hP_eq : P = finThreeParetoWitness := by
    rw [← P.sum_smul_dirac, ← finThreeParetoWitness.sum_smul_dirac]
    congr 1; ext x; congr 1
    rw [← MeasureTheory.ofReal_measureReal (measure_ne_top P {x}),
      ← MeasureTheory.ofReal_measureReal (measure_ne_top finThreeParetoWitness {x})]
    fin_cases x <;> simp [hP0_real, hP1_real, hP2_real, finThreeParetoWitness_real_singleton]
  subst hP_eq
  intro i
  rfl

private def finThreeWitnessFamily (t : ℝ) : Measure (Fin 3) :=
  ENNReal.ofReal (1 - t) • finThreeParetoWitness + ENNReal.ofReal t • Measure.dirac 1

private lemma dirac_one_mem_finThree_constraint :
    Measure.dirac (1 : Fin 3) ∈ meanConstraintSet finThreeHierarchy finThreeLoss 1 := by
  refine ⟨inferInstance, ?_, Integrable.of_finite, ?_⟩
  · intro i
    fin_cases i
    · exact hasFiniteEntropy_count_of_fintype (Measure.dirac 1)
    · exact hasFiniteEntropy_count_of_fintype ((Measure.dirac 1).map finThreeToBool)
  · rw [integral_fintype (μ := Measure.dirac (1 : Fin 3)) Integrable.of_finite, Fin.sum_univ_three]
    simp [finThreeLoss, Measure.real, Measure.dirac_apply']

private lemma finThreeWitnessFamily_mem {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    finThreeWitnessFamily t ∈ meanConstraintSet finThreeHierarchy finThreeLoss 1 :=
  mem_meanConstraintSet_mix finThreeParetoWitness_mem_meanConstraintSet
    dirac_one_mem_finThree_constraint (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)

private lemma finThreeWitnessFamily_zero : finThreeWitnessFamily 0 = finThreeParetoWitness := by
  simp [finThreeWitnessFamily]

private lemma finThreeWitnessFamily_real_singleton {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (x : Fin 3) :
    (finThreeWitnessFamily t).real {x} =
      if x = 1 then t else (1 - t) / 2 := by
  have hfin₁ : IsFiniteMeasure (ENNReal.ofReal (1 - t) • finThreeParetoWitness) :=
    ⟨by
      rw [_root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
      exact ENNReal.ofReal_lt_top⟩
  have hfin₂ : IsFiniteMeasure (ENNReal.ofReal t • Measure.dirac (1 : Fin 3)) :=
    ⟨by
      rw [_root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
      exact ENNReal.ofReal_lt_top⟩
  rw [finThreeWitnessFamily, measureReal_add_apply (measure_ne_top _ {x}) (measure_ne_top _ {x}),
    measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht1), ENNReal.toReal_ofReal ht0,
    finThreeParetoWitness_real_singleton x]
  fin_cases x <;> simp [Measure.real, Measure.dirac_apply'] <;> ring

private lemma finThreeWitnessFamily_map_real_singleton {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (b : Bool) :
    ((finThreeWitnessFamily t).map finThreeToBool).real {b} =
      if b then (1 - t) / 2 else (1 + t) / 2 := by
  have hprob : IsProbabilityMeasure (finThreeWitnessFamily t) :=
    (finThreeWitnessFamily_mem ht0 ht1).1
  rw [MeasureTheory.map_measureReal_apply measurable_finThreeToBool (measurableSet_singleton b)]
  rcases b with _ | _
  · have hpre : finThreeToBool ⁻¹' {false} = ({0} : Set (Fin 3)) ∪ {1} := by
      ext x; fin_cases x <;> simp [finThreeToBool]
    rw [hpre, measureReal_union (by simp) (measurableSet_singleton 1),
      finThreeWitnessFamily_real_singleton ht0 ht1 0,
      finThreeWitnessFamily_real_singleton ht0 ht1 1]
    simp only [Fin.isValue, zero_ne_one, ↓reduceIte, Bool.false_eq_true]
    ring
  · have hpre : finThreeToBool ⁻¹' {true} = ({2} : Set (Fin 3)) := by
      ext x; fin_cases x <;> simp [finThreeToBool]
    rw [hpre, finThreeWitnessFamily_real_singleton ht0 ht1 2]
    simp

private def finThreeEntropyFormula (σ : Fin 2 → ℝ) (t : ℝ) : ℝ :=
  σ 0 * (2 * Real.negMulLog ((1 - t) / 2) + Real.negMulLog t) +
    σ 1 * (Real.negMulLog ((1 + t) / 2) + Real.negMulLog ((1 - t) / 2))

private def finThreeEntropyDeriv (σ : Fin 2 → ℝ) (t : ℝ) : ℝ :=
  σ 0 * (Real.log ((1 - t) / 2) - Real.log t) +
    σ 1 * ((Real.log ((1 - t) / 2) - Real.log ((1 + t) / 2)) / 2)

private lemma hierEntropyReal_finThreeWitnessFamily (σ : Fin 2 → ℝ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    hierEntropyReal finThreeHierarchy σ (finThreeWitnessFamily t) =
      finThreeEntropyFormula σ t := by
  have hprob : IsProbabilityMeasure (finThreeWitnessFamily t) :=
    (finThreeWitnessFamily_mem ht0 ht1).1
  have hprob_map : IsProbabilityMeasure ((finThreeWitnessFamily t).map finThreeToBool) :=
    ⟨by
      rw [Measure.map_apply measurable_finThreeToBool MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
  rw [hierEntropyReal_def, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, HierarchicalSystem.levelLaw_zero,
    HierarchicalSystem.levelLaw_succ]
  rw [entropyReal_count_eq_shannonEntropyReal, entropyReal_count_eq_shannonEntropyReal,
    InformationTheory.shannonEntropyReal_def, InformationTheory.shannonEntropyReal_def,
    Fin.sum_univ_three, Fintype.sum_bool,
    finThreeWitnessFamily_real_singleton ht0 ht1 0,
    finThreeWitnessFamily_real_singleton ht0 ht1 1,
    finThreeWitnessFamily_real_singleton ht0 ht1 2,
    finThreeWitnessFamily_map_real_singleton ht0 ht1 true,
    finThreeWitnessFamily_map_real_singleton ht0 ht1 false]
  simp only [Fin.isValue, zero_ne_one, ↓reduceIte, Fin.reduceEq, Bool.false_eq_true]
  change _ = σ 0 * (2 * Real.negMulLog ((1 - t) / 2) + Real.negMulLog t) +
    σ 1 * (Real.negMulLog ((1 + t) / 2) + Real.negMulLog ((1 - t) / 2))
  ring

private lemma hasDerivAt_finThreeEntropyFormula (σ : Fin 2 → ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (finThreeEntropyFormula σ) (finThreeEntropyDeriv σ t) t := by
  rcases ht with ⟨ht0, ht1⟩
  have h1 : HasDerivAt (fun x : ℝ ↦ (1 - x) / 2) ((0 - 1) / 2) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).div_const 2
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 + x) / 2) ((0 + 1) / 2) t :=
    ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).div_const 2
  have hd1 : HasDerivAt (fun x : ℝ ↦ Real.negMulLog ((1 - x) / 2))
      ((-Real.log ((1 - t) / 2) - 1) * ((0 - 1) / 2)) t :=
    (Real.hasDerivAt_negMulLog (by linarith)).comp t h1
  have hd2 : HasDerivAt Real.negMulLog (-Real.log t - 1) t :=
    Real.hasDerivAt_negMulLog ht0.ne'
  have hd3 : HasDerivAt (fun x : ℝ ↦ Real.negMulLog ((1 + x) / 2))
      ((-Real.log ((1 + t) / 2) - 1) * ((0 + 1) / 2)) t :=
    (Real.hasDerivAt_negMulLog (by linarith)).comp t h2
  have hcomb := (((hd1.const_mul 2).add hd2).const_mul (σ 0)).add ((hd3.add hd1).const_mul (σ 1))
  refine hcomb.congr_deriv ?_
  change _ = σ 0 * (Real.log ((1 - t) / 2) - Real.log t) +
    σ 1 * ((Real.log ((1 - t) / 2) - Real.log ((1 + t) / 2)) / 2)
  ring

/-- Counterexample to the necessity direction of linear scalarization: although
`finThreeParetoWitness` is Pareto optimal for `(finThreeHierarchy, finThreeLoss, 1)`, there
exist no strictly positive weights `σ : Fin 2 → ℝ` for which `finThreeParetoWitness` maximizes
`hierEntropyReal finThreeHierarchy σ` on `meanConstraintSet finThreeHierarchy finThreeLoss 1`. -/
theorem not_exists_pos_weights_isMaxOn_finThreeParetoWitness :
    ¬ ∃ σ : Fin 2 → ℝ, (∀ i, 0 < σ i) ∧
      IsMaxOn (hierEntropyReal finThreeHierarchy σ)
        (meanConstraintSet finThreeHierarchy finThreeLoss 1) finThreeParetoWitness := by
  rintro ⟨σ, hσ, hmax⟩
  have hσ₀ : 0 < σ 0 := hσ 0
  have hσ₁ : 0 < σ 1 := hσ 1
  let L₄ : ℝ := Real.log (1 / 4)
  have hL₄_neg : L₄ < 0 := Real.log_neg (by norm_num) (by norm_num)
  let C : ℝ := L₄ * (1 + σ 1 / (2 * σ 0)) - 1
  have hC_neg : C < 0 := by
    have hpos : 0 < 1 + σ 1 / (2 * σ 0) := by positivity
    nlinarith
  let t₀ : ℝ := min (1 / 2) (Real.exp C)
  have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (Real.exp_pos C)
  have ht₀_le_half : t₀ ≤ 1 / 2 := min_le_left _ _
  have ht₀_le_exp : t₀ ≤ Real.exp C := min_le_right _ _
  have ht₀_le_one : t₀ ≤ 1 := ht₀_le_half.trans (by norm_num)
  have hcont : Continuous (finThreeEntropyFormula σ) := by
    rw [show finThreeEntropyFormula σ = fun t ↦
      σ 0 * (2 * Real.negMulLog ((1 - t) / 2) + Real.negMulLog t) +
        σ 1 * (Real.negMulLog ((1 + t) / 2) + Real.negMulLog ((1 - t) / 2)) from rfl]
    fun_prop
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (finThreeEntropyFormula σ)
    (finThreeEntropyDeriv σ) ht₀_pos hcont.continuousOn
    (fun t ht ↦ hasDerivAt_finThreeEntropyFormula σ ⟨ht.1, ht.2.trans_le ht₀_le_one⟩)
  have hc0 : 0 < c := hc_mem.1
  have hc_half : c < 1 / 2 := hc_mem.2.trans_le ht₀_le_half
  have hc_exp : c < Real.exp C := hc_mem.2.trans_le ht₀_le_exp
  have hlog_c : Real.log c < C := (Real.log_lt_iff_lt_exp hc0).mpr hc_exp
  have hlog_sub : L₄ ≤ Real.log ((1 - c) / 2) := Real.log_le_log (by norm_num) (by linarith)
  have hlog_add : Real.log ((1 + c) / 2) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have h_alg : σ 0 * (L₄ - C) + σ 1 * (L₄ / 2) = σ 0 := by
    dsimp only [C]
    field_simp [hσ₀.ne']
    ring
  have h_term0 : σ 0 * (L₄ - C) < σ 0 * (Real.log ((1 - c) / 2) - Real.log c) :=
    mul_lt_mul_of_pos_left (by linarith) hσ₀
  have h_term1 : σ 1 * (L₄ / 2) ≤ σ 1 * ((Real.log ((1 - c) / 2) - Real.log ((1 + c) / 2)) / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hσ₁.le
  have hderiv_pos : 0 < finThreeEntropyDeriv σ c := by
    change 0 < σ 0 * (Real.log ((1 - c) / 2) - Real.log c) +
      σ 1 * ((Real.log ((1 - c) / 2) - Real.log ((1 + c) / 2)) / 2)
    linarith
  rw [sub_zero, eq_comm, div_eq_iff ht₀_pos.ne'] at hc_eq
  have hformula_lt : finThreeEntropyFormula σ 0 < finThreeEntropyFormula σ t₀ := by
    have hmul : 0 < finThreeEntropyDeriv σ c * t₀ := mul_pos hderiv_pos ht₀_pos
    linarith
  have hmax_t₀ := hmax (finThreeWitnessFamily_mem ht₀_pos.le ht₀_le_one)
  change hierEntropyReal finThreeHierarchy σ (finThreeWitnessFamily t₀) ≤
    hierEntropyReal finThreeHierarchy σ finThreeParetoWitness at hmax_t₀
  rw [hierEntropyReal_finThreeWitnessFamily σ ht₀_pos.le ht₀_le_one,
    ← finThreeWitnessFamily_zero,
    hierEntropyReal_finThreeWitnessFamily σ le_rfl zero_le_one] at hmax_t₀
  linarith

/-- Consequently, `finThreeParetoWitness` is Pareto optimal yet fails Geoffrion proper
efficiency on `meanConstraintSet finThreeHierarchy finThreeLoss 1`. -/
theorem not_isGeoffrionProperlyEfficientHier_finThreeParetoWitness :
    ¬ IsGeoffrionProperlyEfficientHier finThreeHierarchy finThreeLoss 1 finThreeParetoWitness := by
  intro hG
  obtain ⟨_, σ, hσ, hmax⟩ :=
    (isGeoffrionProperlyEfficientHier_iff_exists_pos_weights_isMaxOn
      finThreeHierarchy finThreeLoss 1 finThreeParetoWitness).mp hG
  exact not_exists_pos_weights_isMaxOn_finThreeParetoWitness ⟨σ, hσ, hmax⟩

end FinThreeCounterexample

end Papers.arxiv_2509_01424

end
