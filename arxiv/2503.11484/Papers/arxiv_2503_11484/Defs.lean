module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin-Martin Aigner, Sebastian Denzler,
   Frauke Liers, Sebastian Pokutta, Kartikey Sharma, "Scenario Reduction for Distributionally
   Robust Optimization", arXiv:2503.11484, https://arxiv.org/abs/2503.11484. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Probability.ProbabilityMassFunction.Basic

/-!
# Problem Setting, DRO Formulations, Box LP Duality, and Scenario-Reduction Definitions

This module formalizes the foundational problem setting and scenario-aggregation definitions of
Kevin-Martin Aigner, Sebastian Denzler, Frauke Liers, Sebastian Pokutta, and Kartikey Sharma,
*Scenario Reduction for Distributionally Robust Optimization* (`arXiv:2503.11484`), under standard
Lean axioms:

1. **Continuous and discrete SO / RO / DRO formulations**: expected value `expectedCost`,
   distributionally robust worst-case expectation `droWorstCase`, optimal value `droOptVal`,
   $\alpha$-approximation predicate `IsDROApproximation`, discrete counterparts
   `discreteExpectedCost`, `discreteDROWorstCase`, `discreteDROOptVal`, and recovery of stochastic
   optimization (singleton ambiguity set) and classical robust optimization (full probability
   simplex / Dirac-containing measure set).
2. **Box confidence-interval ambiguity sets and LP strong duality**: `boxAmbiguitySet`,
   dual feasibility `IsBoxDualFeasible`, dual objective `boxDualObj`, and exact strong linear
   programming duality equating the inner box-ambiguity worst-case expectation with the dual linear
   program over $(z, \lambda, \mu)$.
3. **Monotone homogeneous objectives, strict scenario positivity, and reduced ambiguity sets**:
   `IsMonotoneInScenario`, `IsPosSubhomogeneous`, `IsMonotonePosHomogeneous`,
   `IsDegreePosSubhomogeneous`, `IsStrictlyPosVec`, `IsStrictlyPosScenarioSet`,
   `IsIndexedPartition`, continuous probability aggregation `aggProbVec` and
   `reducedMeasureAmbiguitySet`, discrete probability aggregation `aggDiscreteProb` and
   `reducedDiscreteAmbiguitySet`, reduced DRO objective `reducedDROObj`, and concrete objective
   classes (nonnegative linear, separable, norm-scaled, homogeneous polynomial, and second-stage
   recourse value functions).

## Main declarations

- `Papers.arxiv_2503_11484.expectedCost`, `Papers.arxiv_2503_11484.droWorstCase`,
  `Papers.arxiv_2503_11484.droOptVal`, `Papers.arxiv_2503_11484.IsDROApproximation`.
- `Papers.arxiv_2503_11484.discreteExpectedCost`,
  `Papers.arxiv_2503_11484.discreteDROWorstCase`,
  `Papers.arxiv_2503_11484.discreteDROOptVal`,
  `Papers.arxiv_2503_11484.IsDiscreteDROApproximation`.
- `Papers.arxiv_2503_11484.boxAmbiguitySet`, `Papers.arxiv_2503_11484.IsBoxDualFeasible`,
  `Papers.arxiv_2503_11484.boxDualObj`,
  `Papers.arxiv_2503_11484.exists_isBoxDualFeasible_eq_discreteDROWorstCase`,
  `Papers.arxiv_2503_11484.sInf_boxDualObj_eq_discreteDROWorstCase`,
  `Papers.arxiv_2503_11484.sInf_boxDualReformulation_eq_discreteDROOptVal`.
- `Papers.arxiv_2503_11484.IsMonotoneInScenario`,
  `Papers.arxiv_2503_11484.IsPosSubhomogeneous`,
  `Papers.arxiv_2503_11484.IsMonotonePosHomogeneous`,
  `Papers.arxiv_2503_11484.IsDegreePosSubhomogeneous`.
- `Papers.arxiv_2503_11484.IsStrictlyPosVec`,
  `Papers.arxiv_2503_11484.IsStrictlyPosScenarioSet`,
  `Papers.arxiv_2503_11484.IsIndexedPartition`,
  `Papers.arxiv_2503_11484.aggProbVec`,
  `Papers.arxiv_2503_11484.reducedMeasureAmbiguitySet`,
  `Papers.arxiv_2503_11484.aggDiscreteProb`,
  `Papers.arxiv_2503_11484.reducedDiscreteAmbiguitySet`,
  `Papers.arxiv_2503_11484.reducedDROObj`.

## Source correspondence

- `1_Introduction.tex`: `\label{Eq:SO}` (`expectedCost`, `droWorstCase_singleton`),
  `\label{Eq:DRO}` (`droWorstCase`, `droOptVal`, `discreteDROWorstCase`, `discreteDROOptVal`),
  lines 96–101 (`droWorstCase_eq_sSup_of_dirac`, `discreteDROWorstCase_isProbDist_eq_sup'`),
  `\label{Eq:DRO_reformulated_box}` (`boxAmbiguitySet`, `IsBoxDualFeasible`, `boxDualObj`,
  `sInf_boxDualObj_eq_discreteDROWorstCase`, `sInf_boxDualReformulation_eq_discreteDROOptVal`).
- `2_Scenario_reduction.tex`: `\label{Eq:Approx_quality}` (`IsDROApproximation`,
  `IsDiscreteDROApproximation`), `\label{assump:func_assumps}` (`IsMonotoneInScenario`,
  `IsPosSubhomogeneous`, `IsMonotonePosHomogeneous`, `IsDegreePosSubhomogeneous`),
  Example 2.1 lines 56–64 (`isMonotonePosHomogeneous_dotProduct`,
  `isMonotonePosHomogeneous_separable`, `isPosSubhomogeneous_mul_euclideanNorm`,
  `mul_euclideanNorm_mono_on_nonneg`, `isDegreePosSubhomogeneous_dotProduct_pow`,
  `dotProduct_pow_mono_on_nonneg`, `isMonotonePosHomogeneous_recourse`, `twoStageRecourseObj`,
  `twoStageRecourseObj_mono_and_subhomogeneous_of_one_le`,
  `exists_twoStageRecourseObj_not_posSubhomogeneous`),
  `\label{assump:pos_scenario_sets}` (`IsStrictlyPosVec`, `IsStrictlyPosScenarioSet`),
  `\label{Eq:ambiguity_reduced}` (`aggProbVec`, `reducedMeasureAmbiguitySet`, `aggDiscreteProb`,
  `reducedDiscreteAmbiguitySet`), `\label{Eq:DRO_reduced}` (`reducedDROObj`).

## Formalization Notes

- `2_Scenario_reduction.tex:62` (Example 2.1(iv)): for the two-stage objective
  $f(x, s) = c^\top x + \min_{y \in \mathcal{Y}(x)} g(y)^\top s$ (`twoStageRecourseObj`),
  positive subhomogeneity $f(x, \alpha s) \le \alpha f(x, s)$ fails on $\alpha \in (0, 1)$ when
  $c^\top x > 0$ (`exists_twoStageRecourseObj_not_posSubhomogeneous`), whereas coordinatewise
  monotonicity holds for all $c$ on $0 \le s_1 \le s_2$, subhomogeneity holds for $\alpha \ge 1$
  when $c^\top x \ge 0$ (`twoStageRecourseObj_mono_and_subhomogeneous_of_one_le`), and full
  $\alpha > 0$ subhomogeneity holds when $c^\top x = 0$ (`isMonotonePosHomogeneous_recourse`).
-/

@[expose] public section

open Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2503_11484

/-! ### 1. Continuous Stochastic, Robust, and Distributionally Robust Optimization -/

section ContinuousDRO

variable {α Ω : Type*} [MeasurableSpace Ω]

/-- Expected objective value $\mathbb{E}_{s \sim \mu}[f(x, s)] = \int f(x, s)\,\mathrm{d}\mu(s)$
at decision `x : α` under measure `μ : Measure Ω`. -/
noncomputable def expectedCost (f : α → Ω → ℝ) (x : α) (μ : Measure Ω) : ℝ :=
  ∫ s, f x s ∂μ

/-- Definitional expansion of `expectedCost`. -/
lemma expectedCost_def (f : α → Ω → ℝ) (x : α) (μ : Measure Ω) :
    expectedCost f x μ = ∫ s, f x s ∂μ := rfl

/-- Worst-case expected objective $\sup_{\mu \in \mathcal{P}} \mathbb{E}_{s \sim \mu}[f(x, s)]$
over an ambiguity set `P : Set (Measure Ω)` of measures. -/
noncomputable def droWorstCase (P : Set (Measure Ω)) (f : α → Ω → ℝ) (x : α) : ℝ :=
  sSup ((expectedCost f x) '' P)

/-- Definitional expansion of `droWorstCase`. -/
lemma droWorstCase_def (P : Set (Measure Ω)) (f : α → Ω → ℝ) (x : α) :
    droWorstCase P f x = sSup ((expectedCost f x) '' P) := rfl

/-- Optimal value $\inf_{x \in \mathcal{X}} \sup_{\mu \in \mathcal{P}} \mathbb{E}[f(x, s)]$ of the
distributionally robust optimization problem over feasible set `X : Set α`. -/
noncomputable def droOptVal (X : Set α) (P : Set (Measure Ω)) (f : α → Ω → ℝ) : ℝ :=
  sInf (droWorstCase P f '' X)

/-- Definitional expansion of `droOptVal`. -/
lemma droOptVal_def (X : Set α) (P : Set (Measure Ω)) (f : α → Ω → ℝ) :
    droOptVal X P f = sInf (droWorstCase P f '' X) := rfl

/-- A feasible point `xTilde ∈ X` is a `c`-approximation ($c \ge 1$) of the continuous DRO problem
if its worst-case expected cost is at most `c` times `droOptVal X P f`. -/
def IsDROApproximation (X : Set α) (P : Set (Measure Ω)) (f : α → Ω → ℝ)
    (c : ℝ) (xTilde : α) : Prop :=
  xTilde ∈ X ∧ 1 ≤ c ∧ droWorstCase P f xTilde ≤ c * droOptVal X P f

/-- Definitional equivalence for `IsDROApproximation`. -/
@[simp, grind =]
lemma isDROApproximation_iff {X : Set α} {P : Set (Measure Ω)} {f : α → Ω → ℝ}
    {c : ℝ} {xTilde : α} :
    IsDROApproximation X P f c xTilde ↔
      xTilde ∈ X ∧ 1 ≤ c ∧ droWorstCase P f xTilde ≤ c * droOptVal X P f := Iff.rfl

/-- When the ambiguity set is a singleton `{μ}`, the DRO worst-case objective reduces to the
stochastic optimization objective with respect to `μ`. -/
@[simp, grind =]
theorem droWorstCase_singleton (μ : Measure Ω) (f : α → Ω → ℝ) (x : α) :
    droWorstCase {μ} f x = expectedCost f x μ := by
  simp [droWorstCase_def]

/-- When `P` consists of probability measures supported on a nonempty set `S` and contains every
Dirac measure `Measure.dirac s` for `s ∈ S`, the DRO worst-case objective equals the strict robust
worst-case objective `sSup (f x '' S)`. -/
theorem droWorstCase_eq_sSup_of_dirac [MeasurableSingletonClass Ω]
    {P : Set (Measure Ω)} {S : Set Ω} (hS_ne : S.Nonempty)
    (hP_prob : ∀ μ ∈ P, IsProbabilityMeasure μ ∧ μ Sᶜ = 0)
    (hP_dirac : ∀ s ∈ S, Measure.dirac s ∈ P)
    {f : α → Ω → ℝ} {x : α} (hbdd : BddAbove (f x '' S))
    (hint : ∀ μ ∈ P, Integrable (f x) μ) :
    droWorstCase P f x = sSup (f x '' S) := by
  rcases hbdd with ⟨M, hM⟩
  rcases hS_ne with ⟨s₀, hs₀⟩
  have hP_ne : ((expectedCost f x) '' P).Nonempty :=
    ⟨expectedCost f x (Measure.dirac s₀), Measure.dirac s₀, hP_dirac s₀ hs₀, rfl⟩
  have hle_M : ∀ μ ∈ P, expectedCost f x μ ≤ M := fun μ hμ ↦ by
    have hprob : IsProbabilityMeasure μ := (hP_prob μ hμ).1
    have hcompl : μ Sᶜ = 0 := (hP_prob μ hμ).2
    have hae : ∀ᵐ s ∂μ, f x s ≤ M := by
      rw [ae_iff]
      have hsub : {s : Ω | ¬f x s ≤ M} ⊆ Sᶜ := fun s hs hsS ↦ hs (hM ⟨s, hsS, rfl⟩)
      exact measure_mono_null hsub hcompl
    calc expectedCost f x μ = ∫ s, f x s ∂μ := rfl
      _ ≤ ∫ _, M ∂μ := integral_mono_ae (hint μ hμ) (integrable_const M) hae
      _ = M := by simp
  apply le_antisymm
  · refine csSup_le hP_ne ?_
    rintro _ ⟨μ, hμ, rfl⟩
    have hprob : IsProbabilityMeasure μ := (hP_prob μ hμ).1
    have hcompl : μ Sᶜ = 0 := (hP_prob μ hμ).2
    have hae : ∀ᵐ s ∂μ, f x s ≤ sSup (f x '' S) := by
      rw [ae_iff]
      have hsub : {s : Ω | ¬f x s ≤ sSup (f x '' S)} ⊆ Sᶜ :=
        fun s hs hsS ↦ hs (le_csSup ⟨M, hM⟩ ⟨s, hsS, rfl⟩)
      exact measure_mono_null hsub hcompl
    calc expectedCost f x μ = ∫ s, f x s ∂μ := rfl
      _ ≤ ∫ _, sSup (f x '' S) ∂μ :=
          integral_mono_ae (hint μ hμ) (integrable_const _) hae
      _ = sSup (f x '' S) := by simp
  · refine csSup_le ⟨f x s₀, s₀, hs₀, rfl⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    have hbd : BddAbove ((expectedCost f x) '' P) := ⟨M, by rintro _ ⟨μ, hμ, rfl⟩; exact hle_M μ hμ⟩
    have hdirac : expectedCost f x (Measure.dirac s) = f x s := by
      simp [expectedCost_def]
    rw [← hdirac]
    exact le_csSup hbd ⟨Measure.dirac s, hP_dirac s hs, rfl⟩

end ContinuousDRO

/-! ### 2. Discrete DRO, Simplex Robust Counterpart, and Box LP Strong Duality -/

section DiscreteDRO

variable {α κ : Type*} [Fintype κ]

/-- Discrete expected objective value $\sum_{k} p_k f(x, k)$ under weight vector `p : κ → ℝ`. -/
def discreteExpectedCost (f : α → κ → ℝ) (x : α) (p : κ → ℝ) : ℝ :=
  ∑ k, p k * f x k

/-- Definitional expansion of `discreteExpectedCost`. -/
lemma discreteExpectedCost_def (f : α → κ → ℝ) (x : α) (p : κ → ℝ) :
    discreteExpectedCost f x p = ∑ k, p k * f x k := rfl

/-- Dot-product form of `discreteExpectedCost`. -/
@[simp, grind =]
lemma discreteExpectedCost_eq_dotProduct (f : α → κ → ℝ) (x : α) (p : κ → ℝ) :
    discreteExpectedCost f x p = p ⬝ᵥ f x := rfl

/-- Worst-case discrete expected cost $\sup_{p \in \mathcal{P}} \sum_k p_k f(x, k)$ over a discrete
ambiguity set `P : Set (κ → ℝ)`. -/
noncomputable def discreteDROWorstCase (P : Set (κ → ℝ)) (f : α → κ → ℝ) (x : α) : ℝ :=
  sSup ((discreteExpectedCost f x) '' P)

/-- Definitional expansion of `discreteDROWorstCase`. -/
lemma discreteDROWorstCase_def (P : Set (κ → ℝ)) (f : α → κ → ℝ) (x : α) :
    discreteDROWorstCase P f x = sSup ((discreteExpectedCost f x) '' P) := rfl

/-- Optimal value $\inf_{x \in \mathcal{X}} \sup_{p \in \mathcal{P}} \sum_k p_k f(x, k)$ of the
discrete DRO problem over feasible set `X : Set α`. -/
noncomputable def discreteDROOptVal (X : Set α) (P : Set (κ → ℝ)) (f : α → κ → ℝ) : ℝ :=
  sInf (discreteDROWorstCase P f '' X)

/-- Definitional expansion of `discreteDROOptVal`. -/
lemma discreteDROOptVal_def (X : Set α) (P : Set (κ → ℝ)) (f : α → κ → ℝ) :
    discreteDROOptVal X P f = sInf (discreteDROWorstCase P f '' X) := rfl

/-- A feasible point `xTilde ∈ X` is a `c`-approximation ($c \ge 1$) of the discrete DRO problem
if its discrete worst-case cost is at most `c` times `discreteDROOptVal X P f`. -/
def IsDiscreteDROApproximation (X : Set α) (P : Set (κ → ℝ)) (f : α → κ → ℝ)
    (c : ℝ) (xTilde : α) : Prop :=
  xTilde ∈ X ∧ 1 ≤ c ∧ discreteDROWorstCase P f xTilde ≤ c * discreteDROOptVal X P f

/-- Definitional equivalence for `IsDiscreteDROApproximation`. -/
@[simp, grind =]
lemma isDiscreteDROApproximation_iff {X : Set α} {P : Set (κ → ℝ)} {f : α → κ → ℝ}
    {c : ℝ} {xTilde : α} :
    IsDiscreteDROApproximation X P f c xTilde ↔
      xTilde ∈ X ∧ 1 ≤ c ∧ discreteDROWorstCase P f xTilde ≤ c * discreteDROOptVal X P f := Iff.rfl

/-- Singleton discrete ambiguity `{p₀}` recovers the stochastic objective at `p₀`. -/
@[simp, grind =]
theorem discreteDROWorstCase_singleton (p₀ : κ → ℝ) (f : α → κ → ℝ) (x : α) :
    discreteDROWorstCase {p₀} f x = discreteExpectedCost f x p₀ := by
  simp [discreteDROWorstCase_def]

/-- Over the full probability simplex `{p | IsProbDist p}` on a nonempty finite scenario set, the
discrete DRO worst-case cost equals the strict robust maximum `Finset.univ.sup' _ (f x)`. -/
theorem discreteDROWorstCase_isProbDist_eq_sup' [Nonempty κ] (f : α → κ → ℝ) (x : α) :
    discreteDROWorstCase {p : κ → ℝ | IsProbDist p} f x =
      Finset.univ.sup' Finset.univ_nonempty (f x) := by
  classical
  let M := Finset.univ.sup' Finset.univ_nonempty (f x)
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (f x)
  have hle : ∀ p : κ → ℝ, IsProbDist p → discreteExpectedCost f x p ≤ M := fun p hp ↦ by
    calc ∑ k, p k * f x k
      _ ≤ ∑ k, p k * M := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (Finset.le_sup' (f x) (Finset.mem_univ k)) (hp.nonneg k)
      _ = (∑ k, p k) * M := (Finset.sum_mul _ _ _).symm
      _ = M := by rw [hp.sum_eq_one, one_mul]
  have hbd : BddAbove ((discreteExpectedCost f x) '' {p : κ → ℝ | IsProbDist p}) :=
    ⟨M, by rintro _ ⟨p, hp, rfl⟩; exact hle p hp⟩
  have hp₀ : IsProbDist (Pi.single k₀ (1 : ℝ)) := isProbDist_pi_single k₀
  have hval₀ : discreteExpectedCost f x (Pi.single k₀ (1 : ℝ)) = M := by
    simp [M, hk₀]
  apply le_antisymm
  · exact csSup_le ⟨_, _, hp₀, rfl⟩ (by rintro _ ⟨p, hp, rfl⟩; exact hle p hp)
  · change M ≤ discreteDROWorstCase {p | IsProbDist p} f x
    rw [← hval₀]
    exact le_csSup hbd ⟨Pi.single k₀ 1, hp₀, rfl⟩

/-- Box (confidence-interval) ambiguity set
$\mathcal{P} = \{p \in [0, 1]^{|\mathcal{S}|} : l \le p \le u,\ \sum_k p_k = 1\}$. -/
def boxAmbiguitySet (l u : κ → ℝ) : Set (κ → ℝ) :=
  {p | IsProbDist p ∧ l ≤ p ∧ p ≤ u}

/-- Definitional expansion of `boxAmbiguitySet`. -/
lemma boxAmbiguitySet_def (l u : κ → ℝ) :
    boxAmbiguitySet l u = {p | IsProbDist p ∧ l ≤ p ∧ p ≤ u} := rfl

/-- Membership characterization for `boxAmbiguitySet`. -/
@[simp, grind =]
lemma mem_boxAmbiguitySet_iff {l u p : κ → ℝ} :
    p ∈ boxAmbiguitySet l u ↔ IsProbDist p ∧ l ≤ p ∧ p ≤ u := Iff.rfl

/-- Explicit coordinate `[0, 1]` characterization of `boxAmbiguitySet` matching the paper's
$\{p \in [0, 1]^{|\mathcal{S}|} : l \le p \le u,\ \sum_k p_k = 1\}$. -/
theorem mem_boxAmbiguitySet_iff_mem_Icc {l u p : κ → ℝ} :
    p ∈ boxAmbiguitySet l u ↔
      (∀ k, p k ∈ Set.Icc (0 : ℝ) 1) ∧ l ≤ p ∧ p ≤ u ∧ ∑ k, p k = 1 := by
  constructor
  · rintro ⟨hp, hlp, hpu⟩
    exact ⟨fun k ↦ hp.mem_Icc k, hlp, hpu, hp.sum_eq_one⟩
  · rintro ⟨hIcc, hlp, hpu, hsum⟩
    exact ⟨⟨fun k ↦ (hIcc k).1, hsum⟩, hlp, hpu⟩

omit [Fintype κ] in
/-- Dual feasibility for the LP dual of the inner box-ambiguity maximization:
$\lambda \ge 0$, $\mu \ge 0$, and $z - \lambda_k + \mu_k \ge c_k$ for all scenarios $k$. -/
def IsBoxDualFeasible (cost : κ → ℝ) (z : ℝ) (lam mu : κ → ℝ) : Prop :=
  0 ≤ lam ∧ 0 ≤ mu ∧ ∀ k, cost k ≤ z - lam k + mu k

omit [Fintype κ] in
/-- Definitional equivalence for `IsBoxDualFeasible`. -/
@[simp, grind =]
lemma isBoxDualFeasible_iff {cost : κ → ℝ} {z : ℝ} {lam mu : κ → ℝ} :
    IsBoxDualFeasible cost z lam mu ↔
      0 ≤ lam ∧ 0 ≤ mu ∧ ∀ k, cost k ≤ z - lam k + mu k := Iff.rfl

/-- Dual objective $z - l^\top \lambda + u^\top \mu$ of the box-ambiguity counterpart. -/
def boxDualObj (l u : κ → ℝ) (z : ℝ) (lam mu : κ → ℝ) : ℝ :=
  z - l ⬝ᵥ lam + u ⬝ᵥ mu

/-- Definitional expansion of `boxDualObj`. -/
@[simp, grind =]
lemma boxDualObj_def (l u : κ → ℝ) (z : ℝ) (lam mu : κ → ℝ) :
    boxDualObj l u z lam mu = z - l ⬝ᵥ lam + u ⬝ᵥ mu := rfl

/-- Weak LP duality for box ambiguity sets: every primal vector `p ∈ boxAmbiguitySet l u`
and dual feasible triple `(z, lam, mu)` satisfy `p ⬝ᵥ cost ≤ boxDualObj l u z lam mu`. -/
theorem dotProduct_le_boxDualObj {l u p cost : κ → ℝ} (hp : p ∈ boxAmbiguitySet l u)
    {z : ℝ} {lam mu : κ → ℝ} (hd : IsBoxDualFeasible cost z lam mu) :
    p ⬝ᵥ cost ≤ boxDualObj l u z lam mu := by
  rcases hp with ⟨hp_prob, hlp, hpu⟩
  rcases hd with ⟨hlam, hmu, hcost⟩
  have h1 : ∑ k, p k * cost k ≤ ∑ k, p k * (z - lam k + mu k) :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hcost k) (hp_prob.nonneg k)
  have h2 : ∑ k, p k * (z - lam k + mu k) =
      (∑ k, p k) * z - ∑ k, p k * lam k + ∑ k, p k * mu k := by
    simp only [mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul]
  have hlam_le : l ⬝ᵥ lam ≤ ∑ k, p k * lam k :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hlp k) (hlam k)
  have hmu_le : ∑ k, p k * mu k ≤ u ⬝ᵥ mu :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hpu k) (hmu k)
  change ∑ k, p k * cost k ≤ z - l ⬝ᵥ lam + u ⬝ᵥ mu
  rw [hp_prob.sum_eq_one, one_mul] at h2
  linarith

/-- Strong LP duality for box ambiguity sets (dual attainment form): when `0 ≤ l` and
`boxAmbiguitySet l u` is nonempty, there exists a dual feasible triple `(z, lam, mu)` whose dual
objective `boxDualObj l u z lam mu` equals `discreteDROWorstCase (boxAmbiguitySet l u) f x`. -/
theorem exists_isBoxDualFeasible_eq_discreteDROWorstCase {l u : κ → ℝ}
    (hl0 : 0 ≤ l) (hnelu : (boxAmbiguitySet l u).Nonempty) (f : α → κ → ℝ) (x : α) :
    ∃ z : ℝ, ∃ lam mu : κ → ℝ,
      IsBoxDualFeasible (f x) z lam mu ∧
      boxDualObj l u z lam mu = discreteDROWorstCase (boxAmbiguitySet l u) f x := by
  classical
  let cost := f x
  let M : Matrix ((κ ⊕ κ) ⊕ (Unit ⊕ Unit)) κ ℝ := Matrix.of fun r k ↦
    match r with
    | .inl (.inl i) => if i = k then -1 else 0
    | .inl (.inr i) => if i = k then 1 else 0
    | .inr (.inl ()) => 1
    | .inr (.inr ()) => -1
  let rhs : (κ ⊕ κ) ⊕ (Unit ⊕ Unit) → ℝ := fun r ↦
    match r with
    | .inl (.inl i) => -l i
    | .inl (.inr i) => u i
    | .inr (.inl ()) => 1
    | .inr (.inr ()) => -1
  have hM_iff : ∀ p : κ → ℝ, M *ᵥ p ≤ rhs ↔ p ∈ boxAmbiguitySet l u := fun p ↦ by
    constructor
    · intro hMp
      have hlp : l ≤ p := fun i ↦ by
        have hi := hMp (.inl (.inl i))
        simp only [M, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, neg_mul, one_mul,
          zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hi
        linarith
      have hpu : p ≤ u := fun i ↦ by
        have hi := hMp (.inl (.inr i))
        simpa [M, rhs, Matrix.mulVec, dotProduct] using hi
      have hsum_le : ∑ k, p k ≤ 1 := by
        simpa [M, rhs, Matrix.mulVec, dotProduct] using hMp (.inr (.inl ()))
      have hsum_ge : 1 ≤ ∑ k, p k := by
        have hi := hMp (.inr (.inr ()))
        simp only [M, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, neg_mul, one_mul,
          Finset.sum_neg_distrib] at hi
        linarith
      exact ⟨⟨fun i ↦ (hl0 i).trans (hlp i), le_antisymm hsum_le hsum_ge⟩, hlp, hpu⟩
    · rintro ⟨hp, hlp, hpu⟩ ((i | i) | (⟨⟩ | ⟨⟩))
      · simp only [M, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, neg_mul, one_mul,
          zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        linarith [hlp i]
      · simpa [M, rhs, Matrix.mulVec, dotProduct] using hpu i
      · simpa [M, rhs, Matrix.mulVec, dotProduct] using hp.sum_eq_one.le
      · simp only [M, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, neg_mul, one_mul,
          Finset.sum_neg_distrib]
        linarith [hp.sum_eq_one]
  rcases hnelu with ⟨p₀, hp₀⟩
  have hM_ne : ∃ p : κ → ℝ, M *ᵥ p ≤ rhs := ⟨p₀, (hM_iff p₀).mpr hp₀⟩
  let δ := discreteDROWorstCase (boxAmbiguitySet l u) f x
  have hbd : BddAbove ((discreteExpectedCost f x) '' boxAmbiguitySet l u) := by
    refine ⟨∑ k, |cost k|, ?_⟩
    rintro _ ⟨p, ⟨hp, _, _⟩, rfl⟩
    refine Finset.sum_le_sum fun k _ ↦ ?_
    calc p k * cost k ≤ p k * |cost k| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (hp.nonneg k)
      _ ≤ 1 * |cost k| := mul_le_mul_of_nonneg_right (hp.le_one k) (abs_nonneg _)
      _ = |cost k| := one_mul _
  have hprimal_le : ∀ p : κ → ℝ, M *ᵥ p ≤ rhs → cost ⬝ᵥ p ≤ δ := fun p hp ↦ by
    rw [dotProduct_comm]
    exact le_csSup hbd ⟨p, (hM_iff p).mp hp, rfl⟩
  obtain ⟨w, hw0, hMw, hwrhs⟩ := (M.farkas_affine hM_ne cost δ).mp hprimal_le
  let lam : κ → ℝ := fun k ↦ w (.inl (.inl k))
  let mu : κ → ℝ := fun k ↦ w (.inl (.inr k))
  let z : ℝ := w (.inr (.inl ())) - w (.inr (.inr ()))
  have hd : IsBoxDualFeasible cost z lam mu := by
    refine ⟨fun k ↦ hw0 (.inl (.inl k)), fun k ↦ hw0 (.inl (.inr k)), fun k ↦ ?_⟩
    have hk := congrFun hMw k
    simp only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Fintype.sum_sum_type, Fintype.sum_unique, ite_mul, neg_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hk
    linarith
  refine ⟨z, lam, mu, hd, le_antisymm ?_ ?_⟩
  · simp only [rhs, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, mul_neg, mul_one,
      Finset.sum_neg_distrib] at hwrhs
    have hl_eq : ∑ i, lam i * l i = l ⬝ᵥ lam :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hu_eq : ∑ i, mu i * u i = u ⬝ᵥ mu :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hz_eq : w (.inr (.inl default)) + -w (.inr (.inr default)) = z := by
      dsimp [z]; ring
    dsimp [boxDualObj, lam, mu, δ] at hl_eq hu_eq hwrhs ⊢
    linarith
  · refine csSup_le ⟨_, p₀, hp₀, rfl⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    exact dotProduct_le_boxDualObj hp hd

/-- Strong LP duality for the inner box-ambiguity maximization (`sInf` = `discreteDROWorstCase`). -/
theorem sInf_boxDualObj_eq_discreteDROWorstCase {l u : κ → ℝ}
    (hl0 : 0 ≤ l) (hnelu : (boxAmbiguitySet l u).Nonempty) (f : α → κ → ℝ) (x : α) :
    sInf {v : ℝ | ∃ (z : ℝ) (lam mu : κ → ℝ),
      IsBoxDualFeasible (f x) z lam mu ∧ v = boxDualObj l u z lam mu} =
      discreteDROWorstCase (boxAmbiguitySet l u) f x := by
  obtain ⟨z, lam, mu, hd, heq⟩ := exists_isBoxDualFeasible_eq_discreteDROWorstCase hl0 hnelu f x
  rcases hnelu with ⟨p₀, hp₀⟩
  apply le_antisymm
  · refine csInf_le ⟨discreteExpectedCost f x p₀, ?_⟩ ⟨z, lam, mu, hd, heq.symm⟩
    rintro _ ⟨z', lam', mu', hd', rfl⟩
    exact dotProduct_le_boxDualObj hp₀ hd'
  · refine le_csInf ⟨_, z, lam, mu, hd, rfl⟩ ?_
    rintro _ ⟨z', lam', mu', hd', rfl⟩
    refine csSup_le ⟨_, p₀, hp₀, rfl⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    exact dotProduct_le_boxDualObj hp hd'

/-- Joint primal-dual minimization equivalence: minimizing $z - l^\top \lambda + u^\top \mu$
jointly over $x \in \mathcal{X}$, $z \in \mathbb{R}$, and $\lambda, \mu \ge 0$ subject to
$z - \lambda_k + \mu_k \ge f(x, s_k)$ equals `discreteDROOptVal X (boxAmbiguitySet l u) f`. -/
theorem sInf_boxDualReformulation_eq_discreteDROOptVal {X : Set α} (hX : X.Nonempty)
    {l u : κ → ℝ} (hl0 : 0 ≤ l) (hnelu : (boxAmbiguitySet l u).Nonempty)
    {f : α → κ → ℝ} (hbdd : BddBelow (discreteDROWorstCase (boxAmbiguitySet l u) f '' X)) :
    sInf {v : ℝ | ∃ x ∈ X, ∃ (z : ℝ) (lam mu : κ → ℝ),
      IsBoxDualFeasible (f x) z lam mu ∧ v = boxDualObj l u z lam mu} =
      discreteDROOptVal X (boxAmbiguitySet l u) f := by
  rcases hbdd with ⟨B, hB⟩
  rcases hX with ⟨x₀, hx₀⟩
  obtain ⟨z₀, lam₀, mu₀, hd₀, _⟩ :=
    exists_isBoxDualFeasible_eq_discreteDROWorstCase hl0 hnelu f x₀
  have hsup_le_dual : ∀ x z lam mu, IsBoxDualFeasible (f x) z lam mu →
      discreteDROWorstCase (boxAmbiguitySet l u) f x ≤ boxDualObj l u z lam mu := by
    intro x z lam mu hd
    rcases hnelu with ⟨p₀, hp₀⟩
    refine csSup_le ⟨_, p₀, hp₀, rfl⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    exact dotProduct_le_boxDualObj hp hd
  have hjoint_bdd : BddBelow {v : ℝ | ∃ x ∈ X, ∃ (z : ℝ) (lam mu : κ → ℝ),
      IsBoxDualFeasible (f x) z lam mu ∧ v = boxDualObj l u z lam mu} := by
    refine ⟨B, ?_⟩
    rintro _ ⟨x, hx, z, lam, mu, hd, rfl⟩
    exact (hB ⟨x, hx, rfl⟩).trans (hsup_le_dual x z lam mu hd)
  apply le_antisymm
  · refine le_csInf ⟨_, x₀, hx₀, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, lam, mu, hd, heq⟩ :=
      exists_isBoxDualFeasible_eq_discreteDROWorstCase hl0 hnelu f x
    rw [← heq]
    exact csInf_le hjoint_bdd ⟨x, hx, z, lam, mu, hd, rfl⟩
  · refine le_csInf ⟨_, x₀, hx₀, z₀, lam₀, mu₀, hd₀, rfl⟩ ?_
    rintro _ ⟨x, hx, z, lam, mu, hd, rfl⟩
    exact (csInf_le ⟨B, hB⟩ ⟨x, hx, rfl⟩).trans (hsup_le_dual x z lam mu hd)

end DiscreteDRO

/-! ### 3. Objective Function Assumptions, Examples, and Scenario Aggregation -/

section AssumptionsAndAggregation

/-- Coordinatewise monotonicity of $f(x, \cdot)$ on $\mathbb{R}^m$ for every feasible $x \in X$. -/
def IsMonotoneInScenario {α m : Type*} (X : Set α) (f : α → (m → ℝ) → ℝ) : Prop :=
  ∀ x ∈ X, ∀ s₁ s₂ : m → ℝ, s₁ ≤ s₂ → f x s₁ ≤ f x s₂

/-- Definitional equivalence for `IsMonotoneInScenario`. -/
@[simp, grind =]
lemma isMonotoneInScenario_iff {α m : Type*} {X : Set α} {f : α → (m → ℝ) → ℝ} :
    IsMonotoneInScenario X f ↔ ∀ x ∈ X, ∀ s₁ s₂ : m → ℝ, s₁ ≤ s₂ → f x s₁ ≤ f x s₂ := Iff.rfl

/-- Positive subhomogeneity $f(x, c s) \le c f(x, s)$ for all $x \in X$, $s \in \mathbb{R}^m$,
and $c > 0$. -/
def IsPosSubhomogeneous {α m : Type*} (X : Set α) (f : α → (m → ℝ) → ℝ) : Prop :=
  ∀ x ∈ X, ∀ (s : m → ℝ) (c : ℝ), 0 < c → f x (c • s) ≤ c * f x s

/-- Definitional equivalence for `IsPosSubhomogeneous`. -/
@[simp, grind =]
lemma isPosSubhomogeneous_iff {α m : Type*} {X : Set α} {f : α → (m → ℝ) → ℝ} :
    IsPosSubhomogeneous X f ↔
      ∀ x ∈ X, ∀ (s : m → ℝ) (c : ℝ), 0 < c → f x (c • s) ≤ c * f x s := Iff.rfl

/-- Combined coordinatewise monotonicity and positive subhomogeneity on `X`. -/
def IsMonotonePosHomogeneous {α m : Type*} (X : Set α) (f : α → (m → ℝ) → ℝ) : Prop :=
  IsMonotoneInScenario X f ∧ IsPosSubhomogeneous X f

/-- Definitional equivalence for `IsMonotonePosHomogeneous`. -/
@[simp, grind =]
lemma isMonotonePosHomogeneous_iff {α m : Type*} {X : Set α} {f : α → (m → ℝ) → ℝ} :
    IsMonotonePosHomogeneous X f ↔ IsMonotoneInScenario X f ∧ IsPosSubhomogeneous X f := Iff.rfl

/-- Under `IsMonotonePosHomogeneous X f`, if $s_1 \le c s_2$ with $c > 0$, then
$f(x, s_1) \le c f(x, s_2)$. -/
theorem IsMonotonePosHomogeneous.apply_le_mul_of_le_smul {α m : Type*} {X : Set α}
    {f : α → (m → ℝ) → ℝ} (hf : IsMonotonePosHomogeneous X f) {x : α} (hx : x ∈ X)
    {s₁ s₂ : m → ℝ} {c : ℝ} (hc : 0 < c) (hle : s₁ ≤ c • s₂) :
    f x s₁ ≤ c * f x s₂ :=
  (hf.1 x hx s₁ (c • s₂) hle).trans (hf.2 x hx s₂ c hc)

/-- Degree-$\gamma$ positive subhomogeneity $f(x, c s) \le c^\gamma f(x, s)$ for $c > 0$. -/
def IsDegreePosSubhomogeneous {α m : Type*} (X : Set α) (γ : ℝ)
    (f : α → (m → ℝ) → ℝ) : Prop :=
  ∀ x ∈ X, ∀ (s : m → ℝ) (c : ℝ), 0 < c → f x (c • s) ≤ (c ^ γ) * f x s

/-- Definitional equivalence for `IsDegreePosSubhomogeneous`. -/
@[simp, grind =]
lemma isDegreePosSubhomogeneous_iff {α m : Type*} {X : Set α} {γ : ℝ} {f : α → (m → ℝ) → ℝ} :
    IsDegreePosSubhomogeneous X γ f ↔
      ∀ x ∈ X, ∀ (s : m → ℝ) (c : ℝ), 0 < c → f x (c • s) ≤ (c ^ γ) * f x s := Iff.rfl

/-- Nonnegative linear objectives $f(x, s) = g(x)^\top s$ with $g(x) \ge 0$ satisfy
`IsMonotonePosHomogeneous`. -/
theorem isMonotonePosHomogeneous_dotProduct {α m : Type*} [Fintype m]
    {X : Set α} {g : α → m → ℝ} (hg : ∀ x ∈ X, 0 ≤ g x) :
    IsMonotonePosHomogeneous X (fun x s ↦ g x ⬝ᵥ s) := by
  refine ⟨fun x hx s₁ s₂ hs ↦ ?_, fun x _ s c _ ↦ ?_⟩
  · exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hs i) (hg x hx i)
  · simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ by ring)

/-- Separable objectives $f(x, s) = g(x)^\top h(s)$ satisfy `IsMonotonePosHomogeneous` whenever
$g(x) \ge 0$ on `X` and `h` is monotone and positively subhomogeneous. -/
theorem isMonotonePosHomogeneous_separable {α m : Type*} [Fintype m]
    {X : Set α} {g : α → m → ℝ} (hg : ∀ x ∈ X, 0 ≤ g x)
    {h : (m → ℝ) → (m → ℝ)} (hh_mono : Monotone h)
    (hh_hom : ∀ (s : m → ℝ) (c : ℝ), 0 < c → h (c • s) ≤ c • h s) :
    IsMonotonePosHomogeneous X (fun x s ↦ g x ⬝ᵥ h s) := by
  refine ⟨fun x hx s₁ s₂ hs ↦ ?_, fun x hx s c hc ↦ ?_⟩
  · exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hh_mono hs i) (hg x hx i)
  · calc g x ⬝ᵥ h (c • s)
      _ ≤ g x ⬝ᵥ (c • h s) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hh_hom s c hc i) (hg x hx i)
      _ = c * (g x ⬝ᵥ h s) := by
          simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Euclidean norm-scaled objectives $f(x, s) = g(x) \|s\|_2$ satisfy `IsPosSubhomogeneous` on
$\mathbb{R}^m$. -/
theorem isPosSubhomogeneous_mul_euclideanNorm {α m : Type*} [Fintype m]
    {X : Set α} (g : α → ℝ) :
    IsPosSubhomogeneous X (fun x (s : m → ℝ) ↦ g x * ‖WithLp.toLp 2 s‖) := by
  intro x _ s c hc
  dsimp only
  have hnorm : ‖WithLp.toLp 2 (c • s)‖ = c * ‖WithLp.toLp 2 s‖ := by
    change ‖c • WithLp.toLp 2 s‖ = c * ‖WithLp.toLp 2 s‖
    rw [norm_smul, Real.norm_of_nonneg hc.le]
  rw [hnorm]
  exact le_of_eq (by ring)

/-- Coordinatewise monotonicity of $g(x) \|s\|_2$ on the nonnegative orthant $0 \le s_1 \le s_2$
when $g(x) \ge 0$. -/
theorem mul_euclideanNorm_mono_on_nonneg {α m : Type*} [Fintype m]
    {g : α → ℝ} {x : α} (hg : 0 ≤ g x) {s₁ s₂ : m → ℝ} (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) :
    g x * ‖WithLp.toLp 2 s₁‖ ≤ g x * ‖WithLp.toLp 2 s₂‖ := by
  refine mul_le_mul_of_nonneg_left ?_ hg
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  simp only [Real.norm_of_nonneg (hs₁ i), Real.norm_of_nonneg ((hs₁ i).trans (hs i))]
  exact pow_le_pow_left₀ (hs₁ i) (hs i) 2

/-- Homogeneous polynomial objectives $f(x, s) = (x^\top s)^k$ satisfy `IsDegreePosSubhomogeneous`
of degree $k$. -/
theorem isDegreePosSubhomogeneous_dotProduct_pow {m : Type*} [Fintype m]
    {X : Set (m → ℝ)} (k : ℕ) :
    IsDegreePosSubhomogeneous X (k : ℝ) (fun x s ↦ (x ⬝ᵥ s) ^ k) := by
  intro x _ s c hc
  dsimp only
  have hdot : x ⬝ᵥ (c • s) = c * (x ⬝ᵥ s) := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdot, mul_pow, Real.rpow_natCast]

/-- Coordinatewise monotonicity of $(x^\top s)^k$ on the nonnegative orthant $0 \le s_1 \le s_2$
when $x \ge 0$. -/
theorem dotProduct_pow_mono_on_nonneg {m : Type*} [Fintype m]
    {x : m → ℝ} (hx : 0 ≤ x) (k : ℕ) {s₁ s₂ : m → ℝ} (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) :
    (x ⬝ᵥ s₁) ^ k ≤ (x ⬝ᵥ s₂) ^ k := by
  have h0 : 0 ≤ x ⬝ᵥ s₁ := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx i) (hs₁ i)
  have hle : x ⬝ᵥ s₁ ≤ x ⬝ᵥ s₂ :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hs i) (hx i)
  exact pow_le_pow_left₀ h0 hle k

/-- Pure second-stage recourse value functions $f(x, s) = \inf_{y \in \mathcal{Y}(x)} g(y)^\top s$
satisfy monotonicity and positive subhomogeneity on nonnegative scenarios when $\mathcal{Y}(x)$ is
nonempty and $g(y) \ge 0$. -/
theorem isMonotonePosHomogeneous_recourse {α β m : Type*} [Fintype m]
    {X : Set α} {Y : α → Set β} (hY : ∀ x ∈ X, (Y x).Nonempty)
    {g : β → m → ℝ} (hg : ∀ x ∈ X, ∀ y ∈ Y x, 0 ≤ g y) :
    (∀ x ∈ X, ∀ s₁ s₂ : m → ℝ, 0 ≤ s₁ → s₁ ≤ s₂ →
      sInf ((fun y ↦ g y ⬝ᵥ s₁) '' Y x) ≤ sInf ((fun y ↦ g y ⬝ᵥ s₂) '' Y x)) ∧
    (∀ x ∈ X, ∀ s : m → ℝ, 0 ≤ s → ∀ c : ℝ, 0 < c →
      sInf ((fun y ↦ g y ⬝ᵥ (c • s)) '' Y x) ≤ c * sInf ((fun y ↦ g y ⬝ᵥ s) '' Y x)) := by
  have hbdd : ∀ x ∈ X, ∀ s : m → ℝ, 0 ≤ s → BddBelow ((fun y ↦ g y ⬝ᵥ s) '' Y x) := by
    intro x hx s hs
    refine ⟨0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hg x hx y hy i) (hs i)
  refine ⟨fun x hx s₁ s₂ hs₁ hs ↦ ?_, fun x hx s hs c hc ↦ ?_⟩
  · refine le_csInf ((hY x hx).image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    have hle : g y ⬝ᵥ s₁ ≤ g y ⬝ᵥ s₂ :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hs i) (hg x hx y hy i)
    exact (csInf_le (hbdd x hx s₁ hs₁) ⟨y, hy, rfl⟩).trans hle
  · have hcs : 0 ≤ c • s := fun i ↦ mul_nonneg hc.le (hs i)
    rw [← div_le_iff₀' hc]
    refine le_csInf ((hY x hx).image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [div_le_iff₀' hc]
    have hdot : g y ⬝ᵥ (c • s) = c * (g y ⬝ᵥ s) := by
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← hdot]
    exact csInf_le (hbdd x hx (c • s) hcs) ⟨y, hy, rfl⟩

/-- Two-stage recourse objective $f(x, s) = c^\top x + \inf_{y \in \mathcal{Y}(x)} g(y)^\top s$
with first-stage cost vector `c : n → ℝ`, second-stage feasible set `Y : (n → ℝ) → Set β`, and
second-stage cost vector `g : β → m → ℝ`. -/
noncomputable def twoStageRecourseObj {n m β : Type*} [Fintype n] [Fintype m]
    (c : n → ℝ) (Y : (n → ℝ) → Set β) (g : β → m → ℝ) (x : n → ℝ) (s : m → ℝ) : ℝ :=
  c ⬝ᵥ x + sInf ((fun y ↦ g y ⬝ᵥ s) '' Y x)

/-- Definitional evaluation of `twoStageRecourseObj`. -/
@[simp, grind =]
lemma twoStageRecourseObj_apply {n m β : Type*} [Fintype n] [Fintype m]
    (c : n → ℝ) (Y : (n → ℝ) → Set β) (g : β → m → ℝ) (x : n → ℝ) (s : m → ℝ) :
    twoStageRecourseObj c Y g x s = c ⬝ᵥ x + sInf ((fun y ↦ g y ⬝ᵥ s) '' Y x) := rfl

/-- When $\mathcal{Y}(x)$ is nonempty and $g(y) \ge 0$ for $y \in \mathcal{Y}(x)$,
`twoStageRecourseObj c Y g` is coordinatewise monotone on nonnegative scenarios for every `c`,
satisfies `f x (α • s) ≤ α * f x s` for `1 ≤ α` whenever `0 ≤ c ⬝ᵥ x`, and satisfies
`f x (α • s) ≤ α * f x s` for all `0 < α` whenever `c ⬝ᵥ x = 0`. -/
theorem twoStageRecourseObj_mono_and_subhomogeneous_of_one_le {n m β : Type*}
    [Fintype n] [Fintype m] {X : Set (n → ℝ)} {c : n → ℝ}
    {Y : (n → ℝ) → Set β} (hY : ∀ x ∈ X, (Y x).Nonempty)
    {g : β → m → ℝ} (hg : ∀ x ∈ X, ∀ y ∈ Y x, 0 ≤ g y) :
    (∀ x ∈ X, ∀ s₁ s₂ : m → ℝ, 0 ≤ s₁ → s₁ ≤ s₂ →
      twoStageRecourseObj c Y g x s₁ ≤ twoStageRecourseObj c Y g x s₂) ∧
    ((∀ x ∈ X, 0 ≤ c ⬝ᵥ x) → ∀ x ∈ X, ∀ s : m → ℝ, 0 ≤ s → ∀ α : ℝ, 1 ≤ α →
      twoStageRecourseObj c Y g x (α • s) ≤ α * twoStageRecourseObj c Y g x s) ∧
    ((∀ x ∈ X, c ⬝ᵥ x = 0) → ∀ x ∈ X, ∀ s : m → ℝ, 0 ≤ s → ∀ α : ℝ, 0 < α →
      twoStageRecourseObj c Y g x (α • s) ≤ α * twoStageRecourseObj c Y g x s) := by
  obtain ⟨hmono, hhom⟩ := isMonotonePosHomogeneous_recourse hY hg
  refine ⟨fun x hx s₁ s₂ hs₁ hs ↦ ?_, fun hc x hx s hs α hα ↦ ?_, fun hc0 x hx s hs α hα ↦ ?_⟩
  · simp only [twoStageRecourseObj_apply]
    linarith [hmono x hx s₁ s₂ hs₁ hs]
  · simp only [twoStageRecourseObj_apply, mul_add]
    have hcx : c ⬝ᵥ x ≤ α * (c ⬝ᵥ x) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hα (hc x hx)
    exact add_le_add hcx (hhom x hx s hs α (zero_lt_one.trans_le hα))
  · simp only [twoStageRecourseObj_apply, hc0 x hx, zero_add]
    exact hhom x hx s hs α hα

/-- Strict coordinatewise positivity $s_i > 0$ for all coordinates $i$. -/
def IsStrictlyPosVec {m : Type*} (s : m → ℝ) : Prop :=
  ∀ i, 0 < s i

/-- Definitional equivalence for `IsStrictlyPosVec`. -/
@[simp, grind =]
lemma isStrictlyPosVec_iff {m : Type*} {s : m → ℝ} :
    IsStrictlyPosVec s ↔ ∀ i, 0 < s i := Iff.rfl

/-- Strict coordinatewise positivity of every scenario in `S`. -/
def IsStrictlyPosScenarioSet {m : Type*} (S : Set (m → ℝ)) : Prop :=
  ∀ s ∈ S, IsStrictlyPosVec s

/-- Definitional equivalence for `IsStrictlyPosScenarioSet`. -/
@[simp, grind =]
lemma isStrictlyPosScenarioSet_iff {m : Type*} {S : Set (m → ℝ)} :
    IsStrictlyPosScenarioSet S ↔ ∀ s ∈ S, IsStrictlyPosVec s := Iff.rfl

/-- Counterexample showing that when $c^\top x > 0$, `twoStageRecourseObj c Y g` can violate
positive subhomogeneity $f(x, \alpha s) \le \alpha f(x, s)$ on $0 < \alpha < 1$ even when $X$ is
compact and nonempty, $\mathcal{Y}(x)$ is nonempty, $g(y) \ge 0$, and $s > 0$: for
$c = x_0 = g() = s = (1)$ and $\alpha = 1 / 2$,
$f(x_0, \alpha s) = 3 / 2 > 1 = \alpha f(x_0, s)$. -/
theorem exists_twoStageRecourseObj_not_posSubhomogeneous :
    let c : Fin 1 → ℝ := ![1]
    let x₀ : Fin 1 → ℝ := ![1]
    let X : Set (Fin 1 → ℝ) := {x₀}
    let Y : (Fin 1 → ℝ) → Set Unit := fun _ ↦ Set.univ
    let g : Unit → Fin 1 → ℝ := fun _ ↦ ![1]
    let s : Fin 1 → ℝ := ![1]
    let α : ℝ := 1 / 2
    X.Nonempty ∧ IsCompact X ∧ 0 ≤ x₀ ∧ 0 < c ⬝ᵥ x₀ ∧
      (∀ x ∈ X, (Y x).Nonempty) ∧ (∀ x ∈ X, ∀ y ∈ Y x, 0 ≤ g y) ∧
      IsStrictlyPosVec s ∧ 0 < α ∧
      twoStageRecourseObj c Y g x₀ s = 2 ∧
      twoStageRecourseObj c Y g x₀ (α • s) = 3 / 2 ∧
      α * twoStageRecourseObj c Y g x₀ s < twoStageRecourseObj c Y g x₀ (α • s) ∧
      ¬ IsPosSubhomogeneous X (twoStageRecourseObj c Y g) := by
  intro c x₀ X Y g s α
  have heval : ∀ v : Fin 1 → ℝ, twoStageRecourseObj c Y g x₀ v = 1 + v 0 := fun v ↦ by
    rw [twoStageRecourseObj_apply]
    have himg : (fun y : Unit ↦ g y ⬝ᵥ v) '' Y x₀ = {v 0} := by
      ext r
      simp [Y, g, dotProduct]
    rw [himg, csInf_singleton]
    simp [c, x₀, dotProduct]
  have hval_s : twoStageRecourseObj c Y g x₀ s = 2 := by
    rw [heval]; norm_num [s]
  have hval_αs : twoStageRecourseObj c Y g x₀ (α • s) = 3 / 2 := by
    rw [heval]; norm_num [α, s]
  have hlt : α * twoStageRecourseObj c Y g x₀ s < twoStageRecourseObj c Y g x₀ (α • s) := by
    rw [hval_s, hval_αs]; norm_num [α]
  refine ⟨Set.singleton_nonempty x₀, isCompact_singleton, fun i ↦ by fin_cases i; norm_num [x₀],
    by simp [c, x₀, dotProduct], fun _ _ ↦ ⟨(), trivial⟩,
    fun _ _ _ _ i ↦ by fin_cases i; norm_num [g],
    fun i ↦ by fin_cases i; norm_num [s], by norm_num [α], hval_s, hval_αs, hlt, ?_⟩
  intro hsub
  linarith [hsub x₀ (Set.mem_singleton x₀) s α (by norm_num [α])]

/-- Indexed family `part : J → Set Ω` partitioning a set `S : Set Ω` into pairwise disjoint pieces
whose union equals `S`. -/
def IsIndexedPartition {Ω J : Type*} (S : Set Ω) (part : J → Set Ω) : Prop :=
  (⋃ j, part j) = S ∧ Pairwise (Disjoint on part)

/-- Definitional equivalence for `IsIndexedPartition`. -/
@[simp, grind =]
lemma isIndexedPartition_iff {Ω J : Type*} {S : Set Ω} {part : J → Set Ω} :
    IsIndexedPartition S part ↔ (⋃ j, part j) = S ∧ Pairwise (Disjoint on part) := Iff.rfl

/-- Every piece of an indexed partition of `S` is a subset of `S`. -/
lemma IsIndexedPartition.subset {Ω J : Type*} {S : Set Ω} {part : J → Set Ω}
    (hpart : IsIndexedPartition S part) (j : J) :
    part j ⊆ S :=
  hpart.1 ▸ subset_iUnion part j

/-- Aggregated probability vector $\tilde{p}_j = \mu(\mathcal{S}_j)$ associated with a partition
`part : J → Set Ω` and measure `μ : Measure Ω`. -/
noncomputable def aggProbVec {Ω J : Type*} [MeasurableSpace Ω]
    (part : J → Set Ω) (μ : Measure Ω) : J → ℝ :=
  fun j ↦ (μ (part j)).toReal

/-- Coordinate evaluation of `aggProbVec`. -/
@[simp, grind =]
lemma aggProbVec_apply {Ω J : Type*} [MeasurableSpace Ω]
    (part : J → Set Ω) (μ : Measure Ω) (j : J) :
    aggProbVec part μ j = (μ (part j)).toReal := rfl

/-- Reduced ambiguity set $\tilde{\mathcal{P}} = \{\tilde{p} : \tilde{p}_j = \mu(\mathcal{S}_j),\
\mu \in \mathcal{P}\}$ obtained by aggregating each measure in `P` across `part`. -/
noncomputable def reducedMeasureAmbiguitySet {Ω J : Type*} [MeasurableSpace Ω]
    (P : Set (Measure Ω)) (part : J → Set Ω) : Set (J → ℝ) :=
  aggProbVec part '' P

/-- Definitional expansion of `reducedMeasureAmbiguitySet`. -/
lemma reducedMeasureAmbiguitySet_def {Ω J : Type*} [MeasurableSpace Ω]
    (P : Set (Measure Ω)) (part : J → Set Ω) :
    reducedMeasureAmbiguitySet P part = aggProbVec part '' P := rfl

/-- Membership characterization for `reducedMeasureAmbiguitySet`. -/
@[simp, grind =]
lemma mem_reducedMeasureAmbiguitySet_iff {Ω J : Type*} [MeasurableSpace Ω]
    {P : Set (Measure Ω)} {part : J → Set Ω} {pTilde : J → ℝ} :
    pTilde ∈ reducedMeasureAmbiguitySet P part ↔ ∃ μ ∈ P, aggProbVec part μ = pTilde := Iff.rfl

/-- For a probability measure `μ` supported on `S` and a measurable finite partition `part` of `S`,
the aggregated vector `aggProbVec part μ` is a valid finite probability distribution (`IsProbDist`,
hence lies in $[0, 1]^K$ and sums to $1$). -/
theorem isProbDist_aggProbVec {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    {S : Set Ω} {part : J → Set Ω} (hpart : IsIndexedPartition S part)
    (hmeas : ∀ j, MeasurableSet (part j))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hsupp : μ Sᶜ = 0) :
    IsProbDist (aggProbVec part μ) := by
  refine ⟨fun j ↦ ENNReal.toReal_nonneg, ?_⟩
  have hfin : ∀ j, μ (part j) ≠ ⊤ := fun j ↦ measure_ne_top μ (part j)
  have hsum_enn : (∑ j, μ (part j)) = μ S := by
    rw [← hpart.1, measure_iUnion hpart.2 hmeas, tsum_fintype]
  have hμS : μ S = 1 := by
    have huniv : μ (S ∪ Sᶜ) = 1 := by rw [Set.union_compl_self, measure_univ]
    have hle : μ (S ∪ Sᶜ) ≤ μ S + μ Sᶜ := measure_union_le S Sᶜ
    have hge : μ S ≤ 1 := prob_le_one
    rw [hsupp, add_zero] at hle
    exact le_antisymm hge (huniv ▸ hle)
  have htoReal : ∑ j, (μ (part j)).toReal = (∑ j, μ (part j)).toReal :=
    (ENNReal.toReal_sum fun j _ ↦ hfin j).symm
  simp only [aggProbVec_apply]
  rw [htoReal, hsum_enn, hμS, ENNReal.toReal_one]

/-- Discrete probability aggregation $\tilde{p}_j = \sum_{i \in \mathcal{S}_j} p_i$ across a
cluster partition `part : J → Set κ`. -/
noncomputable def aggDiscreteProb {κ J : Type*} [Fintype κ]
    (part : J → Set κ) (p : κ → ℝ) : J → ℝ :=
  fun j ↦ ∑ i, (part j).indicator p i

/-- Coordinate evaluation of `aggDiscreteProb`. -/
@[simp, grind =]
lemma aggDiscreteProb_apply {κ J : Type*} [Fintype κ]
    (part : J → Set κ) (p : κ → ℝ) (j : J) :
    aggDiscreteProb part p j = ∑ i, (part j).indicator p i := rfl

/-- Reduced discrete ambiguity set $\tilde{\mathcal{P}} = \{\tilde{p} : \tilde{p}_j =
\sum_{i \in \mathcal{S}_j} p_i,\ p \in \mathcal{P}\}$. -/
noncomputable def reducedDiscreteAmbiguitySet {κ J : Type*} [Fintype κ]
    (P : Set (κ → ℝ)) (part : J → Set κ) : Set (J → ℝ) :=
  aggDiscreteProb part '' P

/-- Definitional expansion of `reducedDiscreteAmbiguitySet`. -/
lemma reducedDiscreteAmbiguitySet_def {κ J : Type*} [Fintype κ]
    (P : Set (κ → ℝ)) (part : J → Set κ) :
    reducedDiscreteAmbiguitySet P part = aggDiscreteProb part '' P := rfl

/-- Membership characterization for `reducedDiscreteAmbiguitySet`. -/
@[simp, grind =]
lemma mem_reducedDiscreteAmbiguitySet_iff {κ J : Type*} [Fintype κ]
    {P : Set (κ → ℝ)} {part : J → Set κ} {pTilde : J → ℝ} :
    pTilde ∈ reducedDiscreteAmbiguitySet P part ↔
      ∃ p ∈ P, aggDiscreteProb part p = pTilde := Iff.rfl

/-- Aggregating any finite probability distribution `p` across an indexed partition of `Set.univ`
yields a valid finite probability distribution (`IsProbDist`). -/
theorem isProbDist_aggDiscreteProb {κ J : Type*} [Fintype κ] [Fintype J]
    {part : J → Set κ} (hpart : IsIndexedPartition Set.univ part)
    {p : κ → ℝ} (hp : IsProbDist p) :
    IsProbDist (aggDiscreteProb part p) := by
  classical
  refine ⟨fun j ↦ Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun k _ ↦ hp.nonneg k) i, ?_⟩
  simp only [aggDiscreteProb_apply]
  rw [Finset.sum_comm]
  have hpoint : ∀ i : κ, ∑ j : J, (part j).indicator p i = p i := fun i ↦ by
    have hmem : i ∈ ⋃ j, part j := hpart.1.symm ▸ Set.mem_univ i
    obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp hmem
    rw [Finset.sum_eq_single j₀]
    · simp [Set.indicator_of_mem hj₀]
    · intro j _ hjne
      have hnot : i ∉ part j := fun hij ↦
        Set.disjoint_left.mp (hpart.2 hjne.symm) hj₀ hij
      simp [Set.indicator_of_notMem hnot]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  simp_rw [hpoint]
  exact hp.sum_eq_one

/-- Worst-case expected cost $\sup_{\tilde{p} \in \tilde{\mathcal{P}}} \sum_j f(x, \tilde{s}_j)
\tilde{p}_j$ of the reduced DRO problem. -/
noncomputable def reducedDROObj {α m J : Type*} [Fintype J]
    (Ptilde : Set (J → ℝ)) (sTilde : J → m → ℝ) (f : α → (m → ℝ) → ℝ) (x : α) : ℝ :=
  discreteDROWorstCase Ptilde (fun x j ↦ f x (sTilde j)) x

/-- Definitional expansion of `reducedDROObj`. -/
lemma reducedDROObj_def {α m J : Type*} [Fintype J]
    (Ptilde : Set (J → ℝ)) (sTilde : J → m → ℝ) (f : α → (m → ℝ) → ℝ) (x : α) :
    reducedDROObj Ptilde sTilde f x =
      discreteDROWorstCase Ptilde (fun x j ↦ f x (sTilde j)) x := rfl

/-- Optimal value $\inf_{x \in \mathcal{X}} \sup_{\tilde{p} \in \tilde{\mathcal{P}}}
\sum_j f(x, \tilde{s}_j) \tilde{p}_j$ of the reduced DRO problem. -/
noncomputable def reducedDROOptVal {α m J : Type*} [Fintype J]
    (X : Set α) (Ptilde : Set (J → ℝ)) (sTilde : J → m → ℝ) (f : α → (m → ℝ) → ℝ) : ℝ :=
  discreteDROOptVal X Ptilde (fun x j ↦ f x (sTilde j))

/-- Definitional expansion of `reducedDROOptVal`. -/
lemma reducedDROOptVal_def {α m J : Type*} [Fintype J]
    (X : Set α) (Ptilde : Set (J → ℝ)) (sTilde : J → m → ℝ) (f : α → (m → ℝ) → ℝ) :
    reducedDROOptVal X Ptilde sTilde f =
      discreteDROOptVal X Ptilde (fun x j ↦ f x (sTilde j)) := rfl

end AssumptionsAndAggregation

end Papers.arxiv_2503_11484
