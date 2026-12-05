module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyungki Im, Wyame Benslimane, Paul Grigas,
   "Smart Surrogate Losses for Contextual Stochastic Linear Optimization with Robust
   Constraints", arXiv:2505.22881 (v1), https://arxiv.org/abs/2505.22881v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Generalization
public import Papers.arxiv_2505_22881.ConformalAndReweighting
public import Papers.arxiv_2505_22881.CostAndSurrogate
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Generalization Bounds for Contextual Stochastic Linear Optimization with Robust Constraints

This module formalizes the definitions, Rademacher cost generalization bound, and linear-class
Rademacher complexity bound from Appendix B.1 (`arXiv-supp.tex:58-96`) of Hyungki Im, Wyame
Benslimane, and Paul Grigas, *Smart Surrogate Losses for Contextual Stochastic Linear Optimization
with Robust Constraints* (`arXiv:2505.22881v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_22881.inducedCostFn`, `Papers.arxiv_2505_22881.inducedCostClass`,
  `Papers.arxiv_2505_22881.populationCostRisk`, `Papers.arxiv_2505_22881.empiricalCostRisk`,
  `Papers.arxiv_2505_22881.reweightedEmpiricalCostRisk`,
  `Papers.arxiv_2505_22881.costRademacherComplexity`, `Papers.arxiv_2505_22881.omegaBound`,
  `Papers.arxiv_2505_22881.feasibleSetFamily`, `Papers.arxiv_2505_22881.feasibleRadiusBound`,
  `Papers.arxiv_2505_22881.linearHypothesisClass`.
- `Papers.arxiv_2505_22881.bartlett_cost_generalization_bound`,
  `Papers.arxiv_2505_22881.costRademacherComplexity_linear_le`,
  `Papers.arxiv_2505_22881.counterexample_prop_linear_unconstrained`,
  `Papers.arxiv_2505_22881.counterexample_prop_linear_context_shattering`.

## Source correspondence

- Appendix B.1 (`arXiv-supp.tex:61-96`): Theorem B.1 $\leftrightarrow$
  `bartlett_cost_generalization_bound`; Proposition B.2 $\leftrightarrow$
  `costRademacherComplexity_linear_le`, `counterexample_prop_linear_unconstrained`,
  `counterexample_prop_linear_context_shattering`.

## Formalization Notes

- Appendix B.1, Proposition B.2 (`\label{prop:linear}`, `arXiv-supp.tex:87-94`,
  `arXiv:2505.22881v1`) requires $2n\rho(\mathbb{S})d \ge 1$
  (`counterexample_prop_linear_unconstrained`) and the finite $(C_0/n)$-covering hypothesis of El
  Balghiti et al. (2023) Corollary 3 (`counterexample_prop_linear_context_shattering`; repaired in
  `costRademacherComplexity_linear_le`).
-/

@[expose] public section

namespace Papers.arxiv_2505_22881

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Cardinal ENNReal NNReal RealInnerProductSpace Topology

private abbrev Vec (k : ℕ) := EuclideanSpace ℝ (Fin k)
private abbrev CtxCost (p d : ℕ) := EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d)

/-! ### 1. Population Risk, Empirical Risks, Rademacher Complexity, and Structural Bounds -/

/-- The decision cost evaluation $(x, c) \mapsto \mathrm{cost}(f(x), c; \mathcal{U}(x))$ induced by
a selection oracle $w^*$, context-indexed uncertainty set family $\mathcal{U}$, and cost predictor
$f : \mathbb{R}^p \to \mathbb{R}^d$. -/
noncomputable def inducedCostFn {p d m : ℕ}
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  costMetric wStar (f z.1) z.2 (U z.1)

/-- Definitional unfolding of `inducedCostFn`. -/
theorem inducedCostFn_def {p d m : ℕ}
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d)) :
    inducedCostFn wStar U f z = costMetric wStar (f z.1) z.2 (U z.1) := rfl

/-- Evaluation of `inducedCostFn` as $\langle c, w^*(f(x), \mathcal{U}(x))\rangle$. -/
@[simp, grind =]
theorem inducedCostFn_apply {p d m : ℕ}
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d)) :
    inducedCostFn wStar U f z = ⟪z.2, wStar (f z.1) (U z.1)⟫ := rfl

/-- The function class $\{(x, c) \mapsto \mathrm{cost}(f(x), c; \mathcal{U}(x)) \mid f \in
\mathcal{F}\}$ of induced cost functions associated with a hypothesis class $\mathcal{F}$. -/
noncomputable def inducedCostClass {p d m : ℕ}
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m)))
    (F : Set (EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) → ℝ) :=
  (inducedCostFn wStar U) '' F

/-- Definitional unfolding of `inducedCostClass`. -/
theorem inducedCostClass_def {p d m : ℕ}
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m)))
    (F : Set (EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))) :
    inducedCostClass wStar U F = (inducedCostFn wStar U) '' F := rfl

/-- Membership characterization for `inducedCostClass`. -/
@[simp, grind =]
theorem mem_inducedCostClass_iff {p d m : ℕ}
    {wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d)}
    {U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m))}
    {F : Set (EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) → ℝ} :
    g ∈ inducedCostClass wStar U F ↔ ∃ f ∈ F, inducedCostFn wStar U f = g := Iff.rfl

/-- The population cost risk $\mathcal{R}_{\mathcal{D}}(f) := \mathbb{E}_{(\mathbf{x}, \mathbf{c})
\sim \mathcal{D}}[\mathrm{cost}(f(\mathbf{x}), \mathbf{c}; \mathcal{U}(\mathbf{x}))]$. -/
noncomputable def populationCostRisk {p d m : ℕ}
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m)))
    (D : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, inducedCostFn wStar U f z ∂D

/-- Definitional unfolding of `populationCostRisk`. -/
theorem populationCostRisk_def {p d m : ℕ}
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m)))
    (D : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d)) :
    populationCostRisk wStar U D f = ∫ z, inducedCostFn wStar U f z ∂D := rfl

/-- The empirical cost risk $\hat{\mathcal{R}}_{\mathcal{D}}^n(f) := \frac{1}{n} \sum_{i=1}^n
\mathrm{cost}(f(\mathbf{x}_i), \mathbf{c}_i; \mathcal{U}(\mathbf{x}_i))$. -/
noncomputable def empiricalCostRisk {p d m n : ℕ}
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m)))
    (sample : Fin n → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  empiricalExpectation sample (inducedCostFn wStar U f)

/-- Definitional unfolding of `empiricalCostRisk`. -/
theorem empiricalCostRisk_def {p d m n : ℕ}
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m)))
    (sample : Fin n → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d)) :
    empiricalCostRisk wStar U sample f = empiricalExpectation sample (inducedCostFn wStar U f) :=
  rfl

/-- Explicit finite-sum expansion of `empiricalCostRisk`. -/
theorem empiricalCostRisk_eq_sum {p d m n : ℕ}
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m)))
    (sample : Fin n → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d)) :
    empiricalCostRisk wStar U sample f =
      (n : ℝ)⁻¹ * ∑ i : Fin n, costMetric wStar (f (sample i).1) (sample i).2 (U (sample i).1) := by
  rw [empiricalCostRisk_def, empiricalExpectation_def, Fintype.card_fin]; rfl

/-- The importance-reweighted truncated empirical cost risk
$\hat{\mathcal{R}}_{\beta\tilde{\mathcal{D}}}^n(f) := \frac{1}{n} \sum_{i=1}^n \beta(\mathbf{x}_i)\,
\mathrm{cost}(f(\mathbf{x}_i), \mathbf{c}_i; \mathcal{U}(\mathbf{x}_i))$. -/
noncomputable def reweightedEmpiricalCostRisk {p d m n : ℕ}
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m)))
    (β : EuclideanSpace ℝ (Fin p) → ℝ)
    (truncSample : Fin n → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  empiricalExpectation truncSample (fun z ↦ β z.1 * inducedCostFn wStar U f z)

/-- Definitional unfolding of `reweightedEmpiricalCostRisk`. -/
theorem reweightedEmpiricalCostRisk_def {p d m n : ℕ}
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m)))
    (β : EuclideanSpace ℝ (Fin p) → ℝ)
    (truncSample : Fin n → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d)) :
    reweightedEmpiricalCostRisk wStar U β truncSample f =
      empiricalExpectation truncSample (fun z ↦ β z.1 * inducedCostFn wStar U f z) := rfl

/-- Explicit finite-sum expansion of `reweightedEmpiricalCostRisk`. -/
theorem reweightedEmpiricalCostRisk_eq_sum {p d m n : ℕ}
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m)))
    (β : EuclideanSpace ℝ (Fin p) → ℝ)
    (truncSample : Fin n → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d)) :
    reweightedEmpiricalCostRisk wStar U β truncSample f = (n : ℝ)⁻¹ * ∑ i : Fin n,
        β (truncSample i).1 *
          costMetric wStar (f (truncSample i).1) (truncSample i).2 (U (truncSample i).1) := by
  rw [reweightedEmpiricalCostRisk_def, empiricalExpectation_def, Fintype.card_fin]; rfl

/-- The multivariate Rademacher complexity $\mathfrak{R}_{\mathrm{cost}}^n(\mathcal{F}) :=
\mathbb{E}_{\mathbf{x}, \mathbf{c}}\,\mathbb{E}_{\boldsymbol{\sigma}}\left[\sup_{f \in \mathcal{F}}
\frac{1}{n}\sum_{i=1}^n \sigma_i\,\mathrm{cost}(f(\mathbf{x}_i), \mathbf{c}_i;
\mathcal{U}(\mathbf{x}_i))\right]$. -/
noncomputable def costRademacherComplexity {p d m : ℕ}
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m))) (n : ℕ)
    (D : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d)))
    (F : Set (EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))) : ℝ :=
  populationRademacherComplexity (Fin n) D (inducedCostClass wStar U F)

/-- Definitional unfolding of `costRademacherComplexity`. -/
theorem costRademacherComplexity_def {p d m : ℕ}
    (wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m))) (n : ℕ)
    (D : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d)))
    (F : Set (EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))) :
    costRademacherComplexity wStar U n D F =
      populationRademacherComplexity (Fin n) D (inducedCostClass wStar U F) := rfl

/-- The maximum objective value bound $\Omega_S(\mathcal{C}) := \sup_{\mathbf{c} \in \mathcal{C}}
\sup_{\mathbf{w} \in S} \mathbf{c}^\top \mathbf{w}$ over $S, \mathcal{C} \subseteq \mathbb{R}^d$. -/
noncomputable def omegaBound {d : ℕ} (S C : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sSup ((fun c ↦ sSup ((fun w ↦ ⟪c, w⟫) '' S)) '' C)

/-- Definitional unfolding of `omegaBound`. -/
theorem omegaBound_def {d : ℕ} (S C : Set (EuclideanSpace ℝ (Fin d))) :
    omegaBound S C = sSup ((fun c ↦ sSup ((fun w ↦ ⟪c, w⟫) '' S)) '' C) := rfl

private theorem bddAbove_inner_image_of_isBounded {d : ℕ} {S : Set (Vec d)}
    (hS : Bornology.IsBounded S) (c : Vec d) : BddAbove ((fun w ↦ ⟪c, w⟫) '' S) := by
  rcases hS.subset_closedBall 0 with ⟨Rs, hRs⟩
  refine ⟨‖c‖ * max Rs 0, ?_⟩; rintro _ ⟨w, hw, rfl⟩
  exact (real_inner_le_norm c w).trans (mul_le_mul_of_nonneg_left
    ((mem_closedBall_zero_iff.mp (hRs hw)).trans (le_max_left Rs 0)) (norm_nonneg c))

private theorem bddAbove_omega_outer_of_isBounded {d : ℕ} {S C : Set (Vec d)}
    (hS : Bornology.IsBounded S) (hC : Bornology.IsBounded C) :
    BddAbove ((fun c ↦ sSup ((fun w ↦ ⟪c, w⟫) '' S)) '' C) := by
  rcases hS.subset_closedBall 0 with ⟨Rs, hRs⟩
  rcases hC.subset_closedBall 0 with ⟨Rc, hRc⟩
  refine ⟨max Rc 0 * max Rs 0, ?_⟩; rintro _ ⟨c, hc, rfl⟩
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp only [image_empty, Real.sSup_empty]; positivity
  · refine csSup_le (hSne.image _) ?_; rintro _ ⟨w, hw, rfl⟩
    exact (real_inner_le_norm c w).trans (mul_le_mul
      ((mem_closedBall_zero_iff.mp (hRc hc)).trans (le_max_left Rc 0))
      ((mem_closedBall_zero_iff.mp (hRs hw)).trans (le_max_left Rs 0))
      (norm_nonneg w) (le_max_right Rc 0))

/-- For bounded sets $S, \mathcal{C} \subseteq \mathbb{R}^d$, every pair $\mathbf{c} \in
\mathcal{C}$ and $\mathbf{w} \in S$ satisfies $\langle \mathbf{c}, \mathbf{w}\rangle \le
\Omega_S(\mathcal{C})$. -/
theorem inner_le_omegaBound {d : ℕ} {S C : Set (EuclideanSpace ℝ (Fin d))}
    (hS : Bornology.IsBounded S) (hC : Bornology.IsBounded C)
    {c : EuclideanSpace ℝ (Fin d)} (hc : c ∈ C) {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ S) :
    ⟪c, w⟫ ≤ omegaBound S C :=
  (le_csSup (bddAbove_inner_image_of_isBounded hS c) ⟨w, hw, rfl⟩).trans
    (le_csSup (bddAbove_omega_outer_of_isBounded hS hC) ⟨c, hc, rfl⟩)

/-- If $S$ and $\mathcal{C}$ are bounded, $\mathbf{c} \in \mathcal{C}$, and
$w^*(\hat{\mathbf{c}}, \hat{\mathcal{U}}) \in S$, then
$\mathrm{cost}(\hat{\mathbf{c}}, \mathbf{c}; \hat{\mathcal{U}}) \le \Omega_S(\mathcal{C})$. -/
theorem costMetric_le_omegaBound {d m : ℕ} {S C : Set (EuclideanSpace ℝ (Fin d))}
    {wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d)}
    {cHat c : EuclideanSpace ℝ (Fin d)} {U : Set (EuclideanSpace ℝ (Fin m))}
    (hS : Bornology.IsBounded S) (hC : Bornology.IsBounded C) (hc : c ∈ C) (hw : wStar cHat U ∈ S) :
    costMetric wStar cHat c U ≤ omegaBound S C :=
  inner_le_omegaBound hS hC hc hw

/-- The collection $\mathbb{S} := \{\mathcal{S}(\mathbf{x}) : \mathbf{x} \in \mathcal{X}\}$ of all
context-dependent robust feasible sets across $\mathcal{X} \subseteq \mathbb{R}^p$. -/
def feasibleSetFamily {p d m l : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m)))
    (X : Set (EuclideanSpace ℝ (Fin p))) : Set (Set (EuclideanSpace ℝ (Fin d))) :=
  (contextFeasibleSet S h U) '' X

/-- Definitional unfolding of `feasibleSetFamily`. -/
theorem feasibleSetFamily_def {p d m l : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ))
    (U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m)))
    (X : Set (EuclideanSpace ℝ (Fin p))) :
    feasibleSetFamily S h U X = (contextFeasibleSet S h U) '' X := rfl

/-- Membership characterization for `feasibleSetFamily`. -/
@[simp, grind =]
theorem mem_feasibleSetFamily_iff {p d m l : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ)}
    {U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m))}
    {X : Set (EuclideanSpace ℝ (Fin p))} {A : Set (EuclideanSpace ℝ (Fin d))} :
    A ∈ feasibleSetFamily S h U X ↔ ∃ x ∈ X, contextFeasibleSet S h U x = A := Iff.rfl

/-- The upper bound $\rho(\mathbb{S}) := \sup_{\mathcal{S} \in \mathbb{S}} \sup_{\mathbf{w} \in
\mathcal{S}} \|\mathbf{w}\|_2$ on the Euclidean radius of all feasible sets in $\mathbb{S}$. -/
noncomputable def feasibleRadiusBound {d : ℕ} (SS : Set (Set (EuclideanSpace ℝ (Fin d)))) : ℝ :=
  sSup ((fun A ↦ sSup ((fun w ↦ ‖w‖) '' A)) '' SS)

/-- Definitional unfolding of `feasibleRadiusBound`. -/
theorem feasibleRadiusBound_def {d : ℕ} (SS : Set (Set (EuclideanSpace ℝ (Fin d)))) :
    feasibleRadiusBound SS = sSup ((fun A ↦ sSup ((fun w ↦ ‖w‖) '' A)) '' SS) := rfl

/-- `feasibleRadiusBound` is always nonnegative. -/
theorem feasibleRadiusBound_nonneg {d : ℕ} (SS : Set (Set (EuclideanSpace ℝ (Fin d)))) :
    0 ≤ feasibleRadiusBound SS :=
  Real.sSup_nonneg fun _ ⟨_, _, hA⟩ ↦ hA ▸ Real.sSup_nonneg fun _ ⟨_, _, hw⟩ ↦ hw ▸ norm_nonneg _

/-- Every vector $\mathbf{w} \in A$ in a member $A \in \mathbb{S}$ of a uniformly bounded family of
sets $\mathbb{S}$ satisfies $\|\mathbf{w}\|_2 \le \rho(\mathbb{S})$. -/
theorem norm_le_feasibleRadiusBound {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {SS : Set (Set (EuclideanSpace ℝ (Fin d)))} (hS : Bornology.IsBounded S)
    (hSS : ∀ A ∈ SS, A ⊆ S) {A : Set (EuclideanSpace ℝ (Fin d))} (hA : A ∈ SS)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ A) :
    ‖w‖ ≤ feasibleRadiusBound SS := by
  rcases hS.subset_closedBall 0 with ⟨Rs, hRs⟩
  have hbdd_inner : ∀ B ∈ SS, BddAbove ((fun u : Vec d ↦ ‖u‖) '' B) := fun B hB ↦
    ⟨max Rs 0, by
      rintro _ ⟨u, hu, rfl⟩
      exact (mem_closedBall_zero_iff.mp (hRs (hSS B hB hu))).trans (le_max_left Rs 0)⟩
  have hbdd_outer : BddAbove ((fun B ↦ sSup ((fun u ↦ ‖u‖) '' B)) '' SS) := by
    refine ⟨max Rs 0, ?_⟩; rintro _ ⟨B, hB, rfl⟩
    rcases B.eq_empty_or_nonempty with rfl | hBne
    · simp
    · refine csSup_le (hBne.image _) ?_; rintro _ ⟨u, hu, rfl⟩
      exact (mem_closedBall_zero_iff.mp (hRs (hSS B hB hu))).trans (le_max_left Rs 0)
  exact (le_csSup (hbdd_inner A hA) ⟨w, hw, rfl⟩).trans (le_csSup hbdd_outer ⟨A, hA, rfl⟩)

/-- The linear hypothesis class $\mathcal{F}_{\mathrm{lin}} := \{\mathbf{x} \mapsto \mathbf{B}
\mathbf{x} \mid \mathbf{B} \in \mathbb{R}^{d \times p}\}$ of continuous linear predictors. -/
def linearHypothesisClass (p d : ℕ) :
    Set (EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d)) :=
  range fun B : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦ (fun x ↦ B x)

/-- Definitional unfolding of `linearHypothesisClass`. -/
theorem linearHypothesisClass_def (p d : ℕ) :
    linearHypothesisClass p d =
      range fun B : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦ (fun x ↦ B x) :=
  rfl

/-- Membership characterization for `linearHypothesisClass`. -/
@[simp, grind =]
theorem mem_linearHypothesisClass_iff {p d : ℕ}
    {f : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d)} :
    f ∈ linearHypothesisClass p d ↔
      ∃ B : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin d), (fun x ↦ B x) = f := Iff.rfl

/-! ### 2. Generalization Bound for the Cost Metric via Rademacher Complexity -/

private lemma measureReal_compl_ge_one_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : Set Ω} (huniv : univ ⊆ A ∪ B) {δ : ℝ} (hB : μ.real B ≤ δ) :
    1 - δ ≤ μ.real A := by
  linarith [(probReal_univ (μ := μ)).symm.le.trans
    ((measureReal_mono huniv).trans (measureReal_union_le A B))]

private lemma measureReal_ge_one_sub_of_omega {Ω_sp : Type*} [MeasurableSpace Ω_sp]
    {μ : Measure Ω_sp} [IsProbabilityMeasure μ] {Ω δ : ℝ} (hδ : 0 < δ) (hΩ : 0 ≤ Ω)
    {A : Set Ω_sp} {W : Ω_sp → ℝ} {t : ℝ} (h0 : Ω = 0 → ∀ ω, ω ∈ A) (hpos : ∀ ω, W ω < t → ω ∈ A)
    (htail : 0 < Ω → μ.real {ω | t ≤ W ω} ≤ δ) : 1 - δ ≤ μ.real A := by
  rcases eq_or_lt_of_le hΩ with hΩ0 | hΩ_pos
  · rw [eq_univ_of_forall (h0 hΩ0.symm), probReal_univ]; linarith
  · refine measureReal_compl_ge_one_sub
      (fun ω _ ↦ if hbad : t ≤ W ω then Or.inr hbad else Or.inl (hpos ω (not_le.mp hbad)))
      (htail hΩ_pos)

private lemma exists_countable_neg_cost_excess {p d m n : ℕ}
    {S C : Set (Vec d)} {wStar : Vec d → Set (Vec m) → Vec d} {U : Vec p → Set (Vec m)}
    (D : Measure (CtxCost p d)) [IsProbabilityMeasure D] {F : Set (Vec p → Vec d)}
    (hn : 0 < n) (hΩ : 0 ≤ omegaBound S C)
    (hsep : HasCountablePointwiseDense (inducedCostClass wStar U F))
    (hmeas : ∀ f ∈ F, Measurable (inducedCostFn wStar U f))
    (hbdd : ∀ f ∈ F, ∀ z, inducedCostFn wStar U f z ∈ Icc 0 (omegaBound S C)) :
    ∃ 𝒢₀ : Set (CtxCost p d → ℝ), (∀ s₁ : Fin n → CtxCost p d, ∀ f ∈ F,
        populationCostRisk wStar U D f - empiricalCostRisk wStar U s₁ f ≤
          empiricalSupExcess D 𝒢₀ s₁) ∧
      (∫ y, empiricalSupExcess D 𝒢₀ y ∂Measure.pi (fun _ : Fin n ↦ D) ≤
        2 * costRademacherComplexity wStar U n D F) ∧
      0 ≤ costRademacherComplexity wStar U n D F ∧
      (∀ s₁ : Fin n → CtxCost p d, |empiricalSupExcess D 𝒢₀ s₁| ≤ omegaBound S C) ∧
      HasSubgaussianMGF (fun s₁ : Fin n → CtxCost p d ↦ empiricalSupExcess D 𝒢₀ s₁ -
          ∫ y, empiricalSupExcess D 𝒢₀ y ∂Measure.pi (fun _ : Fin n ↦ D))
        ((omegaBound S C).toNNReal ^ 2 / (4 * (n : ℝ≥0))) (Measure.pi fun _ : Fin n ↦ D) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let Ω := omegaBound S C
  let ℱ : Set (CtxCost p d → ℝ) := inducedCostClass wStar U F
  let 𝒢 : Set (CtxCost p d → ℝ) := (-·) '' ℱ
  have hg_meas : ∀ g ∈ 𝒢, Measurable g := by rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩; exact (hmeas f hf).neg
  have hg_Icc : ∀ g ∈ 𝒢, ∀ z, g z ∈ Icc (-Ω) 0 := by
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩ z
    exact ⟨neg_le_neg (hbdd f hf z).2, neg_nonpos.mpr (hbdd f hf z).1⟩
  have hg_abs : ∀ g ∈ 𝒢, ∀ z, |g z| ≤ Ω := fun g hg z ↦
    abs_le.mpr ⟨(hg_Icc g hg z).1, (hg_Icc g hg z).2.trans hΩ⟩
  have hg_osc : ∀ g ∈ 𝒢, ∀ z₁ z₂ : CtxCost p d, |g z₁ - g z₂| ≤ Ω := fun g hg z₁ z₂ ↦
    abs_le.mpr ⟨by linarith [(hg_Icc g hg z₁).1, (hg_Icc g hg z₂).2],
      by linarith [(hg_Icc g hg z₁).2, (hg_Icc g hg z₂).1]⟩
  have hg_int : ∀ g ∈ 𝒢, Integrable g D := fun g hg ↦
    Integrable.of_bound (hg_meas g hg).aestronglyMeasurable Ω
      (ae_of_all D fun z ↦ (Real.norm_eq_abs _).trans_le (hg_abs g hg z))
  obtain ⟨𝒢₀, hsub, hcnt, hlim⟩ := hsep.neg
  have hm₀ : ∀ g ∈ 𝒢₀, Measurable g := fun g hg ↦ hg_meas g (hsub hg)
  have hint₀ : ∀ g ∈ 𝒢₀, Integrable g D := fun g hg ↦ hg_int g (hsub hg)
  have habs₀ : ∀ g ∈ 𝒢₀, ∀ z, |g z| ≤ Ω := fun g hg ↦ hg_abs g (hsub hg)
  have hosc₀ : ∀ g ∈ 𝒢₀, ∀ z₁ z₂ : CtxCost p d, |g z₁ - g z₂| ≤ Ω := fun g hg ↦ hg_osc g (hsub hg)
  have heq_exc := empiricalSupExcess_eq_of_pointwiseDense (κ := Fin n) D hsub hg_meas hg_abs hlim
  have heq_rad₀ := populationRademacherComplexity_eq_of_pointwiseDense D (Fin n) hsub hg_abs hlim
  have hrad_eq : populationRademacherComplexity (Fin n) D 𝒢₀ =
      costRademacherComplexity wStar U n D F := by
    rw [← heq_rad₀, costRademacherComplexity_def, populationRademacherComplexity_def,
      populationRademacherComplexity_def]
    congr 1; ext s₁; exact empiricalRademacherComplexity_neg ℱ s₁
  refine ⟨𝒢₀, fun s₁ f hf ↦ ?_,
    hrad_eq ▸ integral_empiricalSupExcess_le_two_mul_of_bdd (κ := Fin n) D hcnt hm₀ hΩ habs₀, ?_,
    fun s₁ ↦ abs_empiricalSupExcess_le_of_osc D hint₀ hΩ hosc₀ s₁, ?_⟩
  · rw [← heq_exc s₁]
    have hmem : -inducedCostFn wStar U f ∈ 𝒢 := ⟨inducedCostFn wStar U f, ⟨f, hf, rfl⟩, rfl⟩
    have hle := le_empiricalSupExcess (bddAbove_empiricalSupExcess_of_osc D hg_int hg_osc s₁) hmem
    have hrew : empiricalExpectation s₁ (-inducedCostFn wStar U f) -
        ∫ z, (-inducedCostFn wStar U f) z ∂D =
        populationCostRisk wStar U D f - empiricalCostRisk wStar U s₁ f := by
      change empiricalExpectation s₁ (fun z ↦ -inducedCostFn wStar U f z) -
        ∫ z, -inducedCostFn wStar U f z ∂D = _
      rw [empiricalExpectation_neg, integral_neg, populationCostRisk_def, empiricalCostRisk_def]
      ring
    rwa [hrew] at hle
  · rw [← hrad_eq, populationRademacherComplexity_def]
    exact integral_nonneg fun s₁ ↦ empiricalRademacherComplexity_nonneg
      ⟨Ω, fun g hg i ↦ habs₀ g hg (s₁ i)⟩
  · simpa only [Fintype.card_fin] using
      hasSubgaussianMGF_empiricalSupExcess_of_osc (κ := Fin n) D hcnt hm₀ hint₀ hΩ hosc₀

/-- High-probability generalization bound for the decision cost metric: if $\mathcal{F}$ is a
pointwise-separable hypothesis class whose induced cost functions take values in
$[0, \Omega_S(\mathcal{C})]$, then with probability at least $1 - \delta$ over an i.i.d. sample of
size $n$ drawn from $\mathcal{D}$, every $f \in \mathcal{F}$ satisfies
$\mathcal{R}_{\mathcal{D}}(f) \le \hat{\mathcal{R}}_{\mathcal{D}}^n(f) +
2\mathfrak{R}_{\mathrm{cost}}^n(\mathcal{F}) +
\Omega_S(\mathcal{C})\sqrt{\frac{\log(1/\delta)}{2n}}$. -/
theorem bartlett_cost_generalization_bound {p d m n : ℕ}
    {S C : Set (EuclideanSpace ℝ (Fin d))}
    {wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d)}
    {U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m))}
    {D : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {F : Set (EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d))}
    (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hΩ : 0 ≤ omegaBound S C)
    (hsep : HasCountablePointwiseDense (inducedCostClass wStar U F))
    (hmeas : ∀ f ∈ F, Measurable (inducedCostFn wStar U f))
    (hbdd : ∀ f ∈ F, ∀ z, inducedCostFn wStar U f z ∈ Icc 0 (omegaBound S C)) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ D).real
      {sample : Fin n → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) |
        ∀ f ∈ F, populationCostRisk wStar U D f ≤
          empiricalCostRisk wStar U sample f + 2 * costRademacherComplexity wStar U n D F +
            omegaBound S C * √(Real.log (1 / δ) / (2 * (n : ℝ)))} := by
  let Ω := omegaBound S C
  obtain ⟨𝒢₀, hpt_le, hsym, hrad_nn, habs_exc, hsubG⟩ :=
    exists_countable_neg_cost_excess D hn hΩ hsep hmeas hbdd
  let t : ℝ := Ω * √(Real.log (1 / δ) / (2 * (n : ℝ)))
  refine measureReal_ge_one_sub_of_omega hδ hΩ (t := t)
    (W := fun sample ↦ empiricalSupExcess D 𝒢₀ sample -
      ∫ y, empiricalSupExcess D 𝒢₀ y ∂Measure.pi (fun _ : Fin n ↦ D))
    (fun hΩ0 sample f hf ↦ ?_) (fun sample hbad f hf ↦ ?_) (fun hΩ_pos ↦ ?_)
  · have h1 := (hpt_le sample f hf).trans ((le_abs_self _).trans ((habs_exc sample).trans hΩ0.le))
    have h2 : 0 ≤ Ω * √(Real.log (1 / δ) / (2 * (n : ℝ))) := mul_nonneg hΩ (Real.sqrt_nonneg _)
    linarith
  · have hpt := hpt_le sample f hf; linarith
  · have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
    refine (hsubG.measure_ge_le (mul_nonneg hΩ (Real.sqrt_nonneg _))).trans_eq ?_
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hΩ_ne : Ω ≠ 0 := hΩ_pos.ne'
    push_cast; rw [Real.coe_toNNReal _ hΩ]
    have harg : -t ^ 2 / (2 * (Ω ^ 2 / (4 * (n : ℝ)))) = -Real.log (1 / δ) := by
      dsimp [t]; rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_nn (by positivity))]; field_simp; ring
    rw [harg, Real.exp_neg, Real.exp_log (div_pos zero_lt_one hδ)]; field_simp

/-! ### 3. Rademacher Complexity Bound for the Linear Hypothesis Class and Counterexamples -/

private lemma integral_le_const_of_forall_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ ω, g ω ≤ M) : ∫ ω, g ω ∂μ ≤ M := by
  by_cases hg : Integrable g μ
  · exact (integral_mono hg (integrable_const M) hle).trans_eq (by simp)
  · rw [integral_undef hg]; exact hM

private lemma abs_unit_mul_real (u : ℤˣ) (r : ℝ) : |((u : ℤ) : ℝ) * r| = |r| := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma empiricalRademacherComplexity_eq_expect {α : Type*} {n : ℕ}
    (ℱ : Set (α → ℝ)) (s : Fin n → α) :
    empiricalRademacherComplexity ℱ s = 𝔼 ε : Fin n → ℤˣ, sSup ((fun g : α → ℝ ↦
        (Fintype.card (Fin n) : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * g (s i)) '' ℱ) := by
  rw [empiricalRademacherComplexity_def]
  exact congrArg (fun u : Finset (Fin n → ℤˣ) ↦ u.expect _) (by ext; simp)

private lemma empiricalRademacherComplexity_eq_of_forall_sSup {α : Type*} {n : ℕ}
    {ℱ : Set (α → ℝ)} {s : Fin n → α} {c : ℝ} (hsup : ∀ ε : Fin n → ℤˣ,
      sSup ((fun g : α → ℝ ↦ (Fintype.card (Fin n) : ℝ)⁻¹ *
        ∑ i : Fin n, ((ε i : ℤ) : ℝ) * g (s i)) '' ℱ) = c) :
    empiricalRademacherComplexity ℱ s = c := by
  rw [empiricalRademacherComplexity_eq_expect]
  simp_rw [hsup, Finset.expect_const Finset.univ_nonempty]

/-- Upper bound on the multivariate cost Rademacher complexity
$\mathfrak{R}_{\mathrm{cost}}^n(\mathcal{F}_{\mathrm{lin}})$ of the linear hypothesis class
$\mathcal{F}_{\mathrm{lin}}$ when $2n\rho(\mathbb{S})d \ge 1$ and each $n$-sample evaluation trace
of `inducedCostClass wStar U (linearHypothesisClass p d)` admits a $(C_0/n)$-cover in
$[-\Omega_S(\mathcal{C}), \Omega_S(\mathcal{C})]^n$ of cardinality at most
$(2n\rho(\mathbb{S})d)^{4 d^2 p}$:
$\mathfrak{R}_{\mathrm{cost}}^n(\mathcal{F}_{\mathrm{lin}}) \le
2 d \Omega_S(\mathcal{C}) \sqrt{\frac{2 p \log(2 n \rho(\mathbb{S}) d)}{n}} + \frac{C_0}{n}$. -/
theorem costRademacherComplexity_linear_le {p d m l n : ℕ}
    {S C : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin l → ℝ)}
    {wStar : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin d)}
    {U : EuclideanSpace ℝ (Fin p) → Set (EuclideanSpace ℝ (Fin m))}
    {X : Set (EuclideanSpace ℝ (Fin p))}
    {D : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {C₀ : ℝ} (hn : 0 < n) (hΩ : 0 ≤ omegaBound S C)
    (hlog_arg : 1 ≤ 2 * (n : ℝ) * feasibleRadiusBound (feasibleSetFamily S h U X) * (d : ℝ))
    (hcov : ∀ sample : Fin n → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d),
      ∃ 𝒩 : Finset (Fin n → ℝ), (𝒩.card : ℝ) ≤
          (2 * (n : ℝ) * feasibleRadiusBound (feasibleSetFamily S h U X) * (d : ℝ)) ^
            (4 * d ^ 2 * p) ∧
        (∀ v ∈ 𝒩, ∀ i : Fin n, |v i| ≤ omegaBound S C) ∧
        ∀ g ∈ inducedCostClass wStar U (linearHypothesisClass p d),
          ∃ v ∈ 𝒩, ∀ i : Fin n, |g (sample i) - v i| ≤ C₀ / (n : ℝ)) :
    costRademacherComplexity wStar U n D (linearHypothesisClass p d) ≤
      2 * (d : ℝ) * omegaBound S C * √(2 * (p : ℝ) *
          Real.log (2 * (n : ℝ) * feasibleRadiusBound (feasibleSetFamily S h U X) * (d : ℝ)) /
          (n : ℝ)) + C₀ / (n : ℝ) := by
  let Ω := omegaBound S C
  let Bbase := 2 * (n : ℝ) * feasibleRadiusBound (feasibleSetFamily S h U X) * (d : ℝ)
  let ℱ : Set (CtxCost p d → ℝ) := inducedCostClass wStar U (linearHypothesisClass p d)
  have hg₀ : inducedCostFn wStar U 0 ∈ ℱ := ⟨0, ⟨0, rfl⟩, rfl⟩
  have hℱ_ne : ℱ.Nonempty := ⟨inducedCostFn wStar U 0, hg₀⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_nn : 0 ≤ Real.log Bbase := Real.log_nonneg hlog_arg
  have hC₀_div_nn : 0 ≤ C₀ / (n : ℝ) := by
    obtain ⟨𝒩, _, _, hnet⟩ := hcov (fun _ ↦ (0, 0))
    obtain ⟨v₀, _, hgv₀⟩ := hnet (inducedCostFn wStar U 0) hg₀
    exact (abs_nonneg _).trans (hgv₀ ⟨0, hn⟩)
  have hRHS_nn : 0 ≤ 2 * (d : ℝ) * Ω * √(2 * (p : ℝ) * Real.log Bbase / (n : ℝ)) +
      C₀ / (n : ℝ) := add_nonneg (by positivity) hC₀_div_nn
  rw [costRademacherComplexity_def, populationRademacherComplexity_def]
  refine integral_le_const_of_forall_le hRHS_nn fun sample ↦ ?_
  obtain ⟨𝒩, hcard, hvbdd, hnet⟩ := hcov sample
  obtain ⟨v₀, hv₀, _⟩ := hnet (inducedCostFn wStar U 0) hg₀
  have h𝒩 : 𝒩.Nonempty := ⟨v₀, hv₀⟩
  have hpt_sup : ∀ ε : Fin n → ℤˣ, sSup ((fun g : CtxCost p d → ℝ ↦
        (Fintype.card (Fin n) : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * g (sample i)) '' ℱ) ≤
      (n : ℝ)⁻¹ * 𝒩.sup' h𝒩 (fun v ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * v i) + C₀ / (n : ℝ) := by
    intro ε; refine csSup_le (hℱ_ne.image _) ?_; rintro _ ⟨g, hg, rfl⟩
    dsimp only; rw [Fintype.card_fin]; obtain ⟨v, hv, hgv⟩ := hnet g hg
    have hsplit : (n : ℝ)⁻¹ * (∑ i : Fin n, ((ε i : ℤ) : ℝ) * g (sample i)) =
        (n : ℝ)⁻¹ * (∑ i : Fin n, ((ε i : ℤ) : ℝ) * v i) +
          (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * (g (sample i) - v i) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
    have h1 : (n : ℝ)⁻¹ * (∑ i : Fin n, ((ε i : ℤ) : ℝ) * v i) ≤
        (n : ℝ)⁻¹ * 𝒩.sup' h𝒩 (fun w ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * w i) :=
      mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun w : Fin n → ℝ ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * w i) hv)
        (inv_nonneg.mpr hn_pos.le)
    have h2 : (n : ℝ)⁻¹ * (∑ i : Fin n, ((ε i : ℤ) : ℝ) * (g (sample i) - v i)) ≤
        C₀ / (n : ℝ) := by
      refine (le_abs_self _).trans ?_; rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
      calc (n : ℝ)⁻¹ * |∑ i : Fin n, ((ε i : ℤ) : ℝ) * (g (sample i) - v i)|
          ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |((ε i : ℤ) : ℝ) * (g (sample i) - v i)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
        _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (C₀ / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
              rw [abs_unit_mul_real]; exact hgv i) (inv_nonneg.mpr hn_pos.le)
        _ = C₀ / (n : ℝ) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']
    rw [hsplit]; exact add_le_add h1 h2
  have hexp_le : empiricalRademacherComplexity ℱ sample ≤ (n : ℝ)⁻¹ * (𝔼 ε : Fin n → ℤˣ,
        𝒩.sup' h𝒩 (fun v ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * v i)) + C₀ / (n : ℝ) := by
    rw [empiricalRademacherComplexity_eq_expect]
    have hsum_exp : (𝔼 ε : Fin n → ℤˣ,
        ((n : ℝ)⁻¹ * 𝒩.sup' h𝒩 (fun v ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * v i) + C₀ / (n : ℝ))) =
        (n : ℝ)⁻¹ * (𝔼 ε : Fin n → ℤˣ,
          𝒩.sup' h𝒩 (fun v ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * v i)) + C₀ / (n : ℝ) := by
      rw [Finset.expect_add_distrib, ← Finset.mul_expect, Finset.expect_const Finset.univ_nonempty]
    rw [← hsum_exp]; exact Finset.expect_le_expect fun ε _ ↦ hpt_sup ε
  have hR : ∀ v ∈ 𝒩, √(∑ i : Fin n, (v i) ^ 2) ≤ √(n : ℝ) * Ω := fun v hv ↦ by
    have hsum : ∑ i : Fin n, (v i) ^ 2 ≤ (n : ℝ) * Ω ^ 2 :=
      (Finset.sum_le_sum fun i _ ↦ (sq_abs (v i)).symm.trans_le
        (pow_le_pow_left₀ (abs_nonneg _) (hvbdd v hv i) 2)).trans_eq (by dsimp [Ω]; simp)
    exact (Real.sqrt_le_sqrt hsum).trans_eq (by rw [Real.sqrt_mul hn_pos.le, Real.sqrt_sq hΩ])
  have hmass := expect_sup'_sum_rademacher_le h𝒩 (by positivity) hR
  have hlog_card : Real.log (𝒩.card : ℝ) ≤ ((4 * d ^ 2 * p : ℕ) : ℝ) * Real.log Bbase :=
    (Real.log_le_log (Nat.cast_pos.mpr h𝒩.card_pos) hcard).trans_eq (Real.log_pow Bbase _)
  have halg : (n : ℝ)⁻¹ * ((√(n : ℝ) * Ω) * √(2 * (((4 * d ^ 2 * p : ℕ) : ℝ) * Real.log Bbase))) =
      2 * (d : ℝ) * Ω * √(2 * (p : ℝ) * Real.log Bbase / (n : ℝ)) := by
    have hsq_rad : 2 * (((4 * d ^ 2 * p : ℕ) : ℝ) * Real.log Bbase) =
        (2 * (d : ℝ)) ^ 2 * (2 * (p : ℝ) * Real.log Bbase) := by push_cast; ring
    have hdiv_sqrt : (n : ℝ)⁻¹ * √(n : ℝ) * √(2 * (p : ℝ) * Real.log Bbase) =
        √(2 * (p : ℝ) * Real.log Bbase / (n : ℝ)) := by
      rw [Real.sqrt_div (by positivity)]
      have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      have hsqrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      calc (n : ℝ)⁻¹ * √(n : ℝ) * √(2 * (p : ℝ) * Real.log Bbase)
          = (√(n : ℝ) * √(n : ℝ))⁻¹ * √(n : ℝ) * √(2 * (p : ℝ) * Real.log Bbase) := by rw [hsq]
        _ = √(2 * (p : ℝ) * Real.log Bbase) / √(n : ℝ) := by field_simp
    rw [hsq_rad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), ← hdiv_sqrt]; ring
  calc empiricalRademacherComplexity ℱ sample ≤ (n : ℝ)⁻¹ * (𝔼 ε : Fin n → ℤˣ,
          𝒩.sup' h𝒩 (fun v ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) * v i)) + C₀ / (n : ℝ) := hexp_le
    _ ≤ (n : ℝ)⁻¹ * ((√(n : ℝ) * Ω) * √(2 * Real.log (𝒩.card : ℝ))) + C₀ / (n : ℝ) := by gcongr
    _ ≤ (n : ℝ)⁻¹ * ((√(n : ℝ) * Ω) *
          √(2 * (((4 * d ^ 2 * p : ℕ) : ℝ) * Real.log Bbase))) + C₀ / (n : ℝ) := by gcongr
    _ = 2 * (d : ℝ) * Ω * √(2 * (p : ℝ) * Real.log Bbase / (n : ℝ)) + C₀ / (n : ℝ) := by rw [halg]

/-! #### 1D and 2D Euclidean Space Helpers for Sharpness Counterexamples -/

private noncomputable abbrev e0Fin1 : Vec 1 := EuclideanSpace.single 0 (1 : ℝ)
private lemma norm_e0Fin1 : ‖e0Fin1‖ = 1 := by simp [e0Fin1]
private lemma inner_e0Fin1_self : ⟪e0Fin1, e0Fin1⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_e0Fin1, one_pow]
private lemma fin1_eq_inner_smul (w : Vec 1) : w = ⟪e0Fin1, w⟫ • e0Fin1 := by
  ext i; rw [Fin.eq_zero i]; simp [e0Fin1, EuclideanSpace.inner_single_left]
private lemma inner_e0Fin1_smul (r : ℝ) : ⟪e0Fin1, r • e0Fin1⟫ = r := by
  rw [real_inner_smul_right, inner_e0Fin1_self, mul_one]
private lemma norm_smul_e0Fin1 (r : ℝ) : ‖r • e0Fin1‖ = |r| := by
  rw [norm_smul, Real.norm_eq_abs, norm_e0Fin1, mul_one]

private lemma mem_closedBall_fin1_iff {r : ℝ} {w : Vec 1} :
    w ∈ Metric.closedBall (0 : Vec 1) r ↔ |⟪e0Fin1, w⟫| ≤ r := by
  rw [mem_closedBall_zero_iff]; conv_lhs => rw [fin1_eq_inner_smul w, norm_smul_e0Fin1]

private lemma omegaBound_closedBall_fin1_eq {r : ℝ} (hr : 0 ≤ r) :
    omegaBound (Metric.closedBall (0 : Vec 1) r) {e0Fin1} = r := by
  rw [omegaBound_def, image_singleton, csSup_singleton]
  refine IsGreatest.csSup_eq ⟨⟨r • e0Fin1, ?_, inner_e0Fin1_smul r⟩, ?_⟩
  · rw [mem_closedBall_fin1_iff, inner_e0Fin1_smul, abs_of_nonneg hr]
  · rintro _ ⟨w, hw, rfl⟩; exact (le_abs_self _).trans (mem_closedBall_fin1_iff.mp hw)

private lemma feasibleRadiusBound_closedBall_fin1_eq {r : ℝ} (hr : 0 ≤ r)
    (U : Vec 1 → Set (Vec 1)) :
    feasibleRadiusBound (feasibleSetFamily (Metric.closedBall (0 : Vec 1) r)
        (0 : Vec 1 → Vec 1 → (Fin 1 → ℝ)) U univ) = r := by
  have hfam : feasibleSetFamily (Metric.closedBall (0 : Vec 1) r)
      (0 : Vec 1 → Vec 1 → (Fin 1 → ℝ)) U univ = {Metric.closedBall (0 : Vec 1) r} := by
    ext A; simp only [mem_feasibleSetFamily_iff, mem_univ, true_and, mem_singleton_iff]
    have hctx : ∀ x, contextFeasibleSet (Metric.closedBall (0 : Vec 1) r)
        (0 : Vec 1 → Vec 1 → (Fin 1 → ℝ)) U x = Metric.closedBall (0 : Vec 1) r := fun x ↦ by
      ext w
      change w ∈ Metric.closedBall 0 r ∧ (∀ a ∈ U x, (0 : Fin 1 → ℝ) ≤ 0) ↔
        w ∈ Metric.closedBall 0 r
      simp
    simp_rw [hctx]; exact ⟨fun ⟨_, hA⟩ ↦ hA.symm, fun hA ↦ ⟨0, hA.symm⟩⟩
  rw [feasibleRadiusBound_def, hfam, image_singleton, csSup_singleton]
  refine IsGreatest.csSup_eq ⟨⟨r • e0Fin1, ?_, ?_⟩, ?_⟩
  · rw [mem_closedBall_fin1_iff, inner_e0Fin1_smul, abs_of_nonneg hr]
  · dsimp only; rw [norm_smul_e0Fin1, abs_of_nonneg hr]
  · rintro _ ⟨w, hw, rfl⟩; exact mem_closedBall_zero_iff.mp hw

private lemma optimalOracle_closedBall_mem {r : ℝ} (hr : 0 ≤ r) (c : Vec 1) :
    optimalOracle (Metric.closedBall (0 : Vec 1) r) (0 : Vec 1 → Vec 1 → (Fin 1 → ℝ)) c ∅ ∈
      Metric.closedBall (0 : Vec 1) r ∧
    ∀ w ∈ Metric.closedBall (0 : Vec 1) r, ⟪c, optimalOracle (Metric.closedBall (0 : Vec 1) r)
        (0 : Vec 1 → Vec 1 → (Fin 1 → ℝ)) c ∅⟫ ≤ ⟪c, w⟫ := by
  have hmem := optimalOracle_mem_optimalSolutionSet (S := Metric.closedBall (0 : Vec 1) r)
    (h := (0 : Vec 1 → Vec 1 → (Fin 1 → ℝ))) (U := ∅) c
    (by rw [robustFeasibleSet_empty]; exact Metric.nonempty_closedBall.mpr hr)
    (by rw [robustFeasibleSet_empty]; exact isCompact_closedBall 0 r)
  rwa [mem_optimalSolutionSet_iff, robustFeasibleSet_empty] at hmem

private lemma optimalOracle_closedBall_e0Fin1 {r : ℝ} (hr : 0 ≤ r) :
    optimalOracle (Metric.closedBall (0 : Vec 1) r) (0 : Vec 1 → Vec 1 → (Fin 1 → ℝ)) e0Fin1 ∅ =
      (-r) • e0Fin1 := by
  obtain ⟨hmem, hopt⟩ := optimalOracle_closedBall_mem hr e0Fin1
  have hlow := (abs_le.mp (mem_closedBall_fin1_iff.mp hmem)).1
  have hhigh := (hopt ((-r) • e0Fin1) (by
    rw [mem_closedBall_fin1_iff, inner_e0Fin1_smul, abs_neg, abs_of_nonneg hr])).trans_eq
    (inner_e0Fin1_smul (-r))
  rw [fin1_eq_inner_smul (optimalOracle _ _ _ _), le_antisymm hhigh hlow]

private lemma optimalOracle_closedBall_neg_e0Fin1 {r : ℝ} (hr : 0 ≤ r) :
    optimalOracle (Metric.closedBall (0 : Vec 1) r)
      (0 : Vec 1 → Vec 1 → (Fin 1 → ℝ)) (-e0Fin1) ∅ = r • e0Fin1 := by
  obtain ⟨hmem, hopt⟩ := optimalOracle_closedBall_mem hr (-e0Fin1)
  have hhigh := (abs_le.mp (mem_closedBall_fin1_iff.mp hmem)).2
  have h1 := hopt (r • e0Fin1)
    (by rw [mem_closedBall_fin1_iff, inner_e0Fin1_smul, abs_of_nonneg hr])
  rw [inner_neg_left, inner_neg_left, inner_e0Fin1_smul] at h1
  rw [fin1_eq_inner_smul (optimalOracle _ _ _ _), le_antisymm hhigh (by linarith)]

/-- Counterexample showing that without the hypothesis $2 n \rho(\mathbb{S}) d \ge 1$, the
logarithm in the linear-class Rademacher bound is strictly negative: on $p = d = m = l = 1$ with
compact convex base domain $S = \overline{B}(0, 1/4)$ (nonempty interior), $\mathcal{C} = \{e_0\}$,
$h = 0$, $\mathcal{U} \equiv \emptyset$, and $n = 1$, we have
$\Omega_S(\mathcal{C}) = \rho(\mathbb{S}) = 1/4 > 0$, $2 n \rho(\mathbb{S}) d = 1/2 < 1$,
$\log(2 n \rho(\mathbb{S}) d) < 0$, and
$\mathfrak{R}_{\mathrm{cost}}^1(\mathcal{F}_{\mathrm{lin}}) = 1/4 > 0$. -/
theorem counterexample_prop_linear_unconstrained :
    let S : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (1 / 4)
    let C : Set (EuclideanSpace ℝ (Fin 1)) := {EuclideanSpace.single 0 (1 : ℝ)}
    let h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → (Fin 1 → ℝ) := 0
    let U : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ ∅
    let wStar := optimalOracle S h
    let D : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
      Measure.dirac (EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 0 (1 : ℝ))
    IsCompact S ∧ Convex ℝ S ∧ (interior S).Nonempty ∧ IsValidOracle S h wStar ∧
      omegaBound S C = 1 / 4 ∧
      feasibleRadiusBound (feasibleSetFamily S h U univ) = 1 / 4 ∧
      2 * (1 : ℝ) * feasibleRadiusBound (feasibleSetFamily S h U univ) * (1 : ℝ) = 1 / 2 ∧
      Real.log (2 * (1 : ℝ) * feasibleRadiusBound (feasibleSetFamily S h U univ) * (1 : ℝ)) < 0 ∧
      costRademacherComplexity wStar U 1 D (linearHypothesisClass 1 1) = 1 / 4 := by
  dsimp only
  have hr : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hΩ : omegaBound (Metric.closedBall (0 : Vec 1) (1 / 4)) {e0Fin1} = 1 / 4 :=
    omegaBound_closedBall_fin1_eq hr
  have hρ : feasibleRadiusBound (feasibleSetFamily (Metric.closedBall (0 : Vec 1) (1 / 4))
        (0 : Vec 1 → Vec 1 → (Fin 1 → ℝ)) (fun _ ↦ ∅) univ) = 1 / 4 :=
    feasibleRadiusBound_closedBall_fin1_eq hr (fun _ ↦ ∅)
  refine ⟨isCompact_closedBall 0 (1 / 4), convex_closedBall 0 (1 / 4),
    ⟨0, Metric.isOpen_ball.subset_interior_iff.mpr Metric.ball_subset_closedBall
      (Metric.mem_ball_self (by norm_num))⟩,
    isValidOracle_optimalOracle _ _, hΩ, hρ, by rw [hρ]; norm_num, ?_, ?_⟩
  · rw [hρ, show 2 * (1 : ℝ) * (1 / 4) * (1 : ℝ) = 1 / 2 by norm_num]
    exact Real.log_neg (by norm_num) (by norm_num)
  · let S := Metric.closedBall (0 : Vec 1) (1 / 4)
    let h : Vec 1 → Vec 1 → (Fin 1 → ℝ) := 0
    let U : Vec 1 → Set (Vec 1) := fun _ ↦ ∅
    let wStar := optimalOracle S h
    let D := Measure.dirac (e0Fin1, e0Fin1)
    let ℱ := inducedCostClass wStar U (linearHypothesisClass 1 1)
    let Pn := Measure.pi fun _ : Fin 1 ↦ D
    have hD_ae : ∀ᵐ z ∂D, z = (e0Fin1, e0Fin1) := by
      rw [ae_dirac_iff (measurableSet_singleton (e0Fin1, e0Fin1))]
    have hPn_ae : ∀ᵐ s ∂Pn, s 0 = (e0Fin1, e0Fin1) :=
      ae_of_ae_map (measurable_pi_apply 0).aemeasurable
        ((measurePreserving_eval (fun _ : Fin 1 ↦ D) 0).map_eq.symm ▸ hD_ae)
    have hrad_ae : (fun s : Fin 1 → _ ↦ empiricalRademacherComplexity ℱ s) =ᵐ[Pn]
        fun _ ↦ (1 / 4 : ℝ) := by
      filter_upwards [hPn_ae] with s hs0
      refine empiricalRademacherComplexity_eq_of_forall_sSup fun ε ↦ IsGreatest.csSup_eq ⟨?_, ?_⟩
      · rcases Int.units_eq_one_or (ε 0) with hε | hε
        · refine ⟨inducedCostFn wStar U (fun x ↦ (-ContinuousLinearMap.id ℝ _) x),
            ⟨fun x ↦ (-ContinuousLinearMap.id ℝ _) x, ⟨-ContinuousLinearMap.id ℝ _, rfl⟩, rfl⟩, ?_⟩
          dsimp only; rw [Fintype.card_fin, Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one, hε,
            Units.val_one, Int.cast_one, one_mul, hs0, inducedCostFn_apply]
          change ⟪e0Fin1, optimalOracle S h (-e0Fin1) ∅⟫ = 1 / 4
          rw [optimalOracle_closedBall_neg_e0Fin1 hr, inner_e0Fin1_smul]
        · refine ⟨inducedCostFn wStar U (fun x ↦ (ContinuousLinearMap.id ℝ _) x),
            ⟨fun x ↦ (ContinuousLinearMap.id ℝ _) x, ⟨ContinuousLinearMap.id ℝ _, rfl⟩, rfl⟩, ?_⟩
          dsimp only; rw [Fintype.card_fin, Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one, hε,
            Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, hs0,
            inducedCostFn_apply]
          change -⟪e0Fin1, optimalOracle S h e0Fin1 ∅⟫ = 1 / 4
          rw [optimalOracle_closedBall_e0Fin1 hr, inner_e0Fin1_smul, neg_neg]
      · rintro _ ⟨_, ⟨f, _, rfl⟩, rfl⟩
        dsimp only; rw [Fintype.card_fin, Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one, hs0]
        refine (le_abs_self _).trans ?_; rw [abs_unit_mul_real]
        exact mem_closedBall_fin1_iff.mp (optimalOracle_closedBall_mem hr (f e0Fin1)).1
    rw [costRademacherComplexity_def, populationRademacherComplexity_def,
      integral_congr_ae hrad_ae, integral_const, probReal_univ, smul_eq_mul, one_mul]

private noncomputable abbrev e0Fin2 : Vec 2 := EuclideanSpace.single 0 (1 : ℝ)
private noncomputable abbrev e1Fin2 : Vec 2 := EuclideanSpace.single 1 (1 : ℝ)

private lemma norm_e0Fin2 : ‖e0Fin2‖ = 1 := by simp [e0Fin2]
private lemma norm_e1Fin2 : ‖e1Fin2‖ = 1 := by simp [e1Fin2]

private lemma inner_e0Fin2_self : ⟪e0Fin2, e0Fin2⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_e0Fin2, one_pow]

private lemma inner_e1Fin2_self : ⟪e1Fin2, e1Fin2⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_e1Fin2, one_pow]

private lemma inner_e0Fin2_e1Fin2 : ⟪e0Fin2, e1Fin2⟫ = 0 := by
  simp [e0Fin2, e1Fin2, EuclideanSpace.inner_single_left]

private lemma inner_e1Fin2_e0Fin2 : ⟪e1Fin2, e0Fin2⟫ = 0 := by
  rw [real_inner_comm, inner_e0Fin2_e1Fin2]

private lemma fin2_eq_inner_smul (w : Vec 2) :
    w = ⟪e0Fin2, w⟫ • e0Fin2 + ⟪e1Fin2, w⟫ • e1Fin2 := by
  ext i; revert i; rw [Fin.forall_fin_two]
  constructor <;> simp [e0Fin2, e1Fin2, EuclideanSpace.inner_single_left]

private lemma inner_e0Fin2_lin (a b : ℝ) : ⟪e0Fin2, a • e0Fin2 + b • e1Fin2⟫ = a := by
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_e0Fin2_self,
    inner_e0Fin2_e1Fin2]
  ring

private lemma inner_e1Fin2_lin (a b : ℝ) : ⟪e1Fin2, a • e0Fin2 + b • e1Fin2⟫ = b := by
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_e1Fin2_e0Fin2,
    inner_e1Fin2_self]
  ring

private lemma norm_sq_lin_fin2 (a b : ℝ) : ‖a • e0Fin2 + b • e1Fin2‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_e0Fin2_lin, inner_e1Fin2_lin]
  ring

private lemma norm_sq_fin2 (w : Vec 2) : ‖w‖ ^ 2 = ⟪e0Fin2, w⟫ ^ 2 + ⟪e1Fin2, w⟫ ^ 2 := by
  conv_lhs => rw [fin2_eq_inner_smul w, norm_sq_lin_fin2]

private noncomputable abbrev capS : Set (Vec 2) := Metric.closedBall 0 1
private noncomputable abbrev capC : Set (Vec 2) := {e1Fin2}
private noncomputable abbrev capH : Vec 2 → Vec 1 → (Fin 1 → ℝ) :=
  fun w _ _ ↦ ⟪e0Fin2, w⟫ + 3 / 5
private noncomputable abbrev wPlus : Vec 2 := (-3 / 5 : ℝ) • e0Fin2 + (4 / 5 : ℝ) • e1Fin2
private noncomputable abbrev wMinus : Vec 2 := (-3 / 5 : ℝ) • e0Fin2 + (-4 / 5 : ℝ) • e1Fin2

private lemma omegaBound_capS_capC : omegaBound capS capC = 1 := by
  rw [omegaBound_def, image_singleton, csSup_singleton]
  refine IsGreatest.csSup_eq ⟨⟨e1Fin2, ?_, inner_e1Fin2_self⟩, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_e1Fin2]
  · rintro _ ⟨w, hw, rfl⟩
    exact (real_inner_le_norm e1Fin2 w).trans
      (by rw [norm_e1Fin2, one_mul]; exact mem_closedBall_zero_iff.mp hw)

private lemma wPlus_mem_robustFeasibleSet (Uset : Set (Vec 1)) :
    wPlus ∈ robustFeasibleSet capS capH Uset := by
  refine ⟨?_, fun _ _ _ ↦ ?_⟩
  · rw [mem_closedBall_zero_iff, ← Real.sqrt_sq (norm_nonneg wPlus),
      norm_sq_lin_fin2 (-3 / 5) (4 / 5)]
    norm_num
  · dsimp [capH, wPlus]; rw [inner_e0Fin2_lin]; norm_num

private lemma wMinus_mem_robustFeasibleSet (Uset : Set (Vec 1)) :
    wMinus ∈ robustFeasibleSet capS capH Uset := by
  refine ⟨?_, fun _ _ _ ↦ ?_⟩
  · rw [mem_closedBall_zero_iff, ← Real.sqrt_sq (norm_nonneg wMinus),
      norm_sq_lin_fin2 (-3 / 5) (-4 / 5)]
    norm_num
  · dsimp [capH, wMinus]; rw [inner_e0Fin2_lin]; norm_num

private lemma isCompact_cap_robustFeasibleSet (Uset : Set (Vec 1)) :
    IsCompact (robustFeasibleSet capS capH Uset) :=
  isCompact_robustFeasibleSet (isCompact_closedBall 0 1) fun _ _ _ ↦
    (continuous_const.inner continuous_id).add continuous_const

private lemma convex_cap_robustFeasibleSet (Uset : Set (Vec 1)) :
    Convex ℝ (robustFeasibleSet capS capH Uset) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  refine ⟨convex_closedBall (0 : Vec 2) 1 hw₁.1 hw₂.1 ha hb hab, fun u hu k ↦ ?_⟩
  have h1 : ⟪e0Fin2, w₁⟫ + 3 / 5 ≤ 0 := hw₁.2 u hu k
  have h2 : ⟪e0Fin2, w₂⟫ + 3 / 5 ≤ 0 := hw₂.2 u hu k
  change ⟪e0Fin2, a • w₁ + b • w₂⟫ + 3 / 5 ≤ 0
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  nlinarith

private lemma interior_nonempty_cap_robustFeasibleSet (Uset : Set (Vec 1)) :
    (interior (robustFeasibleSet capS capH Uset)).Nonempty := by
  let w₀ : Vec 2 := (-4 / 5 : ℝ) • e0Fin2
  refine ⟨w₀, Metric.isOpen_ball.subset_interior_iff.mpr (fun w hw ↦ ?_)
    (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 10))⟩
  have hdist : ‖w - w₀‖ < 1 / 10 := by rwa [Metric.mem_ball, dist_eq_norm] at hw
  have hw₀_norm : ‖w₀‖ = 4 / 5 := by
    dsimp [w₀]; rw [norm_smul, Real.norm_eq_abs, norm_e0Fin2]; norm_num
  refine ⟨?_, fun _ _ _ ↦ ?_⟩
  · rw [mem_closedBall_zero_iff]
    have htri : ‖w‖ ≤ ‖w - w₀‖ + ‖w₀‖ := by
      simpa only [sub_add_cancel] using norm_add_le (w - w₀) w₀
    linarith
  · change ⟪e0Fin2, w⟫ + 3 / 5 ≤ 0
    have hsplit : ⟪e0Fin2, w⟫ = ⟪e0Fin2, w₀⟫ + ⟪e0Fin2, w - w₀⟫ := by
      rw [← inner_add_right, add_sub_cancel]
    have hw₀_in : ⟪e0Fin2, w₀⟫ = -4 / 5 := by
      dsimp [w₀]; rw [real_inner_smul_right, inner_e0Fin2_self]; ring
    have hdiff_in : ⟪e0Fin2, w - w₀⟫ ≤ 1 / 10 :=
      (real_inner_le_norm e0Fin2 (w - w₀)).trans (by rw [norm_e0Fin2, one_mul]; exact hdist.le)
    linarith

private lemma feasibleRadiusBound_cap_eq (U : Vec 1 → Set (Vec 1)) :
    feasibleRadiusBound (feasibleSetFamily capS capH U univ) = 1 := by
  rw [feasibleRadiusBound_def]
  have hsup_A : ∀ x : Vec 1,
      sSup ((fun w : Vec 2 ↦ ‖w‖) '' contextFeasibleSet capS capH U x) = 1 := fun x ↦
    IsGreatest.csSup_eq ⟨⟨wPlus, wPlus_mem_robustFeasibleSet (U x), by
        dsimp only; rw [← Real.sqrt_sq (norm_nonneg wPlus), norm_sq_lin_fin2 (-3 / 5) (4 / 5)]
        norm_num⟩,
      by rintro _ ⟨w, hw, rfl⟩; exact mem_closedBall_zero_iff.mp hw.1⟩
  refine IsGreatest.csSup_eq ⟨⟨contextFeasibleSet capS capH U 0, ⟨0, mem_univ 0, rfl⟩, hsup_A 0⟩,
    ?_⟩
  rintro _ ⟨_, ⟨x, _, rfl⟩, rfl⟩; exact (hsup_A x).le

private lemma mem_optimalSolutionSet_of_inner_e0_eq {cHat w : Vec 2} {Uset : Set (Vec 1)}
    (hU : Uset.Nonempty) (hc0 : ⟪e0Fin2, cHat⟫ < 0) (hc1 : ⟪e1Fin2, cHat⟫ = 0)
    (hw_mem : w ∈ robustFeasibleSet capS capH Uset) (hw0 : ⟪e0Fin2, w⟫ = -3 / 5) :
    w ∈ optimalSolutionSet capS capH cHat Uset := by
  refine ⟨hw_mem, fun w' hw' ↦ ?_⟩
  rcases hU with ⟨u, hu⟩
  have hle : ⟪e0Fin2, w'⟫ + 3 / 5 ≤ 0 := hw'.2 u hu 0
  have hw'0 : ⟪e0Fin2, w'⟫ ≤ -3 / 5 := by linarith
  have hcHat : cHat = ⟪e0Fin2, cHat⟫ • e0Fin2 := by
    conv_lhs => rw [fin2_eq_inner_smul cHat, hc1, zero_smul, add_zero]
  rw [hcHat, real_inner_smul_left, real_inner_smul_left, hw0]
  exact mul_le_mul_of_nonpos_left hw'0 hc0.le

private lemma abs_inner_e1Fin2_le_of_mem_cap {Uset : Set (Vec 1)} (hU : Uset.Nonempty)
    {w : Vec 2} (hw : w ∈ robustFeasibleSet capS capH Uset) : |⟪e1Fin2, w⟫| ≤ 4 / 5 := by
  rcases hU with ⟨u, hu⟩
  have hle : ⟪e0Fin2, w⟫ + 3 / 5 ≤ 0 := hw.2 u hu 0
  have hw0 : ⟪e0Fin2, w⟫ ≤ -3 / 5 := by linarith
  have hnorm : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw.1
  have hsq : ⟪e1Fin2, w⟫ ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by
    nlinarith [norm_sq_fin2 w, norm_nonneg w]
  exact (sq_le_sq.mp hsq).trans_eq (by norm_num)

/-- Counterexample showing that without the finite $(C_0/n)$-covering hypothesis of El Balghiti et
al. (2023) Corollary 3 across context-dependent feasible sets and tie-breaking selection rules, a
valid optimization oracle $w^* \in W^*(\hat{\mathbf{c}}, \mathcal{U}(\mathbf{x}))$ satisfying
`IsValidOracle S h wStar` on $p = 1$, $d = 2$, $m = 1$, $l = 1$ with compact convex base domain
$S = \overline{B}(0, 1) \subseteq \mathbb{R}^2$, affine constraint $h(\mathbf{w}; \mathbf{a}) =
\langle e_0, \mathbf{w}\rangle + 3/5$, and compact convex context-dependent feasible sets
$\mathcal{S}(\mathbf{x})$ with nonempty interior ($\Omega_S(\mathcal{C}) = \rho(\mathbb{S}) = 1$,
$2 n \rho(\mathbb{S}) d = 4 n \ge 4 > 1$) shatters every sample of distinct contexts via linear
predictors in $\mathcal{F}_{\mathrm{lin}}$ and achieves
$\mathfrak{R}_{\mathrm{cost}}^n(\mathcal{F}_{\mathrm{lin}}) = 4/5 > 0$ for every $n \ge 1$. -/
theorem counterexample_prop_linear_context_shattering :
    let S : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let C : Set (EuclideanSpace ℝ (Fin 2)) := {EuclideanSpace.single 1 (1 : ℝ)}
    let h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) → (Fin 1 → ℝ) :=
      fun w _ _ ↦ ⟪EuclideanSpace.single 0 (1 : ℝ), w⟫ + 3 / 5
    ∃ (wStar : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 2))
      (U : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)))
      (D : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2))),
      IsCompact S ∧ Convex ℝ S ∧ (interior S).Nonempty ∧ IsProbabilityMeasure D ∧
      IsValidOracle S h wStar ∧
      (∀ x, IsCompact (contextFeasibleSet S h U x) ∧ Convex ℝ (contextFeasibleSet S h U x) ∧
        (interior (contextFeasibleSet S h U x)).Nonempty) ∧
      (∀ cHat Uset, wStar cHat Uset ∈ optimalSolutionSet S h cHat Uset) ∧
      (∀ f ∈ linearHypothesisClass 1 2, ∀ x, ∀ c ∈ C,
        |inducedCostFn wStar U f (x, c)| ≤ omegaBound S C) ∧
      omegaBound S C = 1 ∧ feasibleRadiusBound (feasibleSetFamily S h U univ) = 1 ∧
      ∀ n : ℕ, 0 < n →
        4 ≤ 2 * (n : ℝ) * feasibleRadiusBound (feasibleSetFamily S h U univ) * (2 : ℝ) ∧
        costRademacherComplexity wStar U n D (linearHypothesisClass 1 2) = 4 / 5 := by
  dsimp only
  let enc : Finset ℝ ≃ ℝ := Classical.choice (Cardinal.eq.mp (Cardinal.mk_finset_of_infinite ℝ))
  let U : Vec 1 → Set (Vec 1) := fun x ↦ {x}
  let wStar : Vec 2 → Set (Vec 1) → Vec 2 := fun cHat Uset ↦ by
    classical
    let x0 : ℝ := sSup ((fun u : Vec 1 ↦ ⟪e0Fin1, u⟫) '' Uset)
    exact if Uset.Nonempty ∧ ⟪e0Fin2, cHat⟫ < 0 ∧ ⟪e1Fin2, cHat⟫ = 0 then
      if x0 ∈ enc.symm (Real.log (-⟪e0Fin2, cHat⟫ / x0)) then wPlus else wMinus
    else optimalOracle capS capH cHat Uset
  let μ₀ : Measure ℝ := volume.restrict (Ioo (1 : ℝ) 2)
  have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]; norm_num⟩
  let emb : ℝ → CtxCost 1 2 := fun t ↦ (t • e0Fin1, e1Fin2)
  have hemb_meas : Measurable emb := (measurable_id.smul_const e0Fin1).prodMk measurable_const
  let D : Measure (CtxCost 1 2) := μ₀.map emb
  have hD_prob : IsProbabilityMeasure D := ⟨by
    rw [Measure.map_apply hemb_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hΩ : omegaBound capS capC = 1 := omegaBound_capS_capC
  have hρ : feasibleRadiusBound (feasibleSetFamily capS capH U univ) = 1 :=
    feasibleRadiusBound_cap_eq U
  have hwStar_opt : ∀ cHat Uset, wStar cHat Uset ∈ optimalSolutionSet capS capH cHat Uset :=
    fun cHat Uset ↦ by
      dsimp [wStar]; split_ifs with hcond hA
      · exact mem_optimalSolutionSet_of_inner_e0_eq hcond.1 hcond.2.1 hcond.2.2
          (wPlus_mem_robustFeasibleSet Uset) (inner_e0Fin2_lin (-3 / 5) (4 / 5))
      · exact mem_optimalSolutionSet_of_inner_e0_eq hcond.1 hcond.2.1 hcond.2.2
          (wMinus_mem_robustFeasibleSet Uset) (inner_e0Fin2_lin (-3 / 5) (-4 / 5))
      · exact optimalOracle_mem_optimalSolutionSet cHat ⟨wPlus, wPlus_mem_robustFeasibleSet Uset⟩
          (isCompact_cap_robustFeasibleSet Uset)
  have hvalid : IsValidOracle capS capH wStar := fun cHat Uset _ _ ↦ hwStar_opt cHat Uset
  have hcost_le : ∀ f : Vec 1 → Vec 2, ∀ x : Vec 1,
      |inducedCostFn wStar U f (x, e1Fin2)| ≤ 4 / 5 := fun f x ↦
    abs_inner_e1Fin2_le_of_mem_cap (singleton_nonempty x) (hwStar_opt (f x) (U x)).1
  have hbdd : ∀ f ∈ linearHypothesisClass 1 2, ∀ x, ∀ c ∈ capC,
      |inducedCostFn wStar U f (x, c)| ≤ omegaBound capS capC := fun f _ x c hc ↦ by
    rw [mem_singleton_iff.mp hc, hΩ]; exact (hcost_le f x).trans (by norm_num)
  refine ⟨wStar, U, D, isCompact_closedBall 0 1, convex_closedBall 0 1,
    ⟨0, Metric.isOpen_ball.subset_interior_iff.mpr Metric.ball_subset_closedBall
      (Metric.mem_ball_self zero_lt_one)⟩,
    hD_prob, hvalid,
    fun x ↦ ⟨isCompact_cap_robustFeasibleSet (U x), convex_cap_robustFeasibleSet (U x),
      interior_nonempty_cap_robustFeasibleSet (U x)⟩,
    hwStar_opt, hbdd, hΩ, hρ, fun n hn ↦ ⟨?_, ?_⟩⟩
  · rw [hρ]; have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith
  · let Pn : Measure (Fin n → CtxCost 1 2) := Measure.pi fun _ : Fin n ↦ D
    let proj : CtxCost 1 2 → ℝ := fun z ↦ ⟪e0Fin1, z.1⟫
    have hproj_meas : Measurable proj := (continuous_const.inner continuous_fst).measurable
    have hD_ae : ∀ᵐ z ∂D, 0 < proj z ∧ z.2 = e1Fin2 := by
      have hm_set : MeasurableSet {z : CtxCost 1 2 | 0 < proj z ∧ z.2 = e1Fin2} :=
        (measurableSet_Ioi.preimage hproj_meas).inter
          ((measurableSet_singleton e1Fin2).preimage measurable_snd)
      rw [ae_map_iff hemb_meas.aemeasurable hm_set]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      dsimp [proj, emb]; rw [inner_e0Fin1_smul]; exact ⟨by linarith [ht.1], rfl⟩
    have hPn_coord : ∀ᵐ s ∂Pn, ∀ i : Fin n, 0 < proj (s i) ∧ (s i).2 = e1Fin2 :=
      ae_all_iff.mpr fun i ↦ ae_of_ae_map (measurable_pi_apply i).aemeasurable
        ((measurePreserving_eval (fun _ : Fin n ↦ D) i).map_eq.symm ▸ hD_ae)
    have hmap_proj : D.map proj = μ₀ := by
      dsimp [D]; rw [Measure.map_map hproj_meas hemb_meas]
      rw [show proj ∘ emb = id by ext t; simp [proj, emb, inner_e0Fin1_smul], Measure.map_id]
    have hdiag_null : (μ₀.prod μ₀) (diagonal ℝ) = 0 := by
      rw [Measure.prod_apply isClosed_diagonal.measurableSet]
      have hslice : ∀ x : ℝ, μ₀ (Prod.mk x ⁻¹' diagonal ℝ) = 0 := fun x ↦ by
        rw [show Prod.mk x ⁻¹' diagonal ℝ = {x} by ext y; simp [diagonal, eq_comm],
          measure_singleton]
      simp_rw [hslice]; simp
    have hm_eval : ∀ k : Fin n, Measurable fun s : Fin n → CtxCost 1 2 ↦ proj (s k) :=
      fun k ↦ hproj_meas.comp (measurable_pi_apply k)
    have hmap_eval : ∀ k : Fin n, Pn.map (fun s : Fin n → CtxCost 1 2 ↦ proj (s k)) = μ₀ :=
      fun k ↦ by
        change Pn.map (proj ∘ fun s : Fin n → CtxCost 1 2 ↦ s k) = μ₀
        rw [← Measure.map_map hproj_meas (measurable_pi_apply k),
          (measurePreserving_eval (fun _ : Fin n ↦ D) k).map_eq, hmap_proj]
    have hPn_dist : ∀ᵐ s ∂Pn, ∀ i j : Fin n, i ≠ j → proj (s i) ≠ proj (s j) := by
      rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j; by_cases hij : i = j
      · exact Eventually.of_forall fun _ hne ↦ False.elim (hne hij)
      · have hind : (fun s : Fin n → CtxCost 1 2 ↦ proj (s i)) ⟂ᵢ[Pn]
            (fun s : Fin n → CtxCost 1 2 ↦ proj (s j)) :=
          ((iIndepFun_pi (μ := fun _ : Fin n ↦ D) fun _ ↦ aemeasurable_id).indepFun hij).comp
            hproj_meas hproj_meas
        have hprod_map :
            Pn.map (fun s : Fin n → CtxCost 1 2 ↦ (proj (s i), proj (s j))) = μ₀.prod μ₀ := by
          rw [(indepFun_iff_map_prod_eq_prod_map_map (hm_eval i).aemeasurable
            (hm_eval j).aemeasurable).mp hind, hmap_eval i, hmap_eval j]
        have hnull : Pn {s : Fin n → CtxCost 1 2 | proj (s i) = proj (s j)} = 0 := by
          have hpre : {s : Fin n → CtxCost 1 2 | proj (s i) = proj (s j)} =
              (fun s : Fin n → CtxCost 1 2 ↦ (proj (s i), proj (s j))) ⁻¹' diagonal ℝ := rfl
          rw [hpre, ← Measure.map_apply ((hm_eval i).prodMk (hm_eval j))
            isClosed_diagonal.measurableSet, hprod_map, hdiag_null]
        filter_upwards [compl_mem_ae_iff.mpr hnull] with s hs _
        exact hs
    let ℱ := inducedCostClass wStar U (linearHypothesisClass 1 2)
    have hrad_ae : (fun s : Fin n → CtxCost 1 2 ↦ empiricalRademacherComplexity ℱ s) =ᵐ[Pn]
        fun _ ↦ (4 / 5 : ℝ) := by
      filter_upwards [hPn_coord, hPn_dist] with s hcoord hdist
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      refine empiricalRademacherComplexity_eq_of_forall_sSup fun ε ↦ IsGreatest.csSup_eq ⟨?_, ?_⟩
      · let A : Finset ℝ := (Finset.univ.filter fun i : Fin n ↦ ε i = 1).image (fun i ↦ proj (s i))
        let b : ℝ := Real.exp (enc A)
        let B : Vec 1 →L[ℝ] Vec 2 := (innerSL ℝ e0Fin1).smulRight ((-b) • e0Fin2)
        refine ⟨inducedCostFn wStar U (fun x ↦ B x), ⟨fun x ↦ B x, ⟨B, rfl⟩, rfl⟩, ?_⟩
        dsimp only; rw [Fintype.card_fin]
        have hterm : ∀ i : Fin n,
            ((ε i : ℤ) : ℝ) * inducedCostFn wStar U (fun x ↦ B x) (s i) = 4 / 5 := fun i ↦ by
          have hx_pos : 0 < proj (s i) := (hcoord i).1
          have hc_eq : (s i).2 = e1Fin2 := (hcoord i).2
          have hx0_eq : sSup ((fun u : Vec 1 ↦ ⟪e0Fin1, u⟫) '' U (s i).1) = proj (s i) := by
            simp [U, proj]
          have hB_e0 : ⟪e0Fin2, B (s i).1⟫ = -(proj (s i) * b) := by
            change ⟪e0Fin2, proj (s i) • ((-b) • e0Fin2)⟫ = -(proj (s i) * b)
            rw [real_inner_smul_right, real_inner_smul_right, inner_e0Fin2_self]
            ring
          have hB_e1 : ⟪e1Fin2, B (s i).1⟫ = 0 := by
            change ⟪e1Fin2, proj (s i) • ((-b) • e0Fin2)⟫ = 0
            rw [real_inner_smul_right, real_inner_smul_right, inner_e1Fin2_e0Fin2]
            ring
          have hcond_i : (U (s i).1).Nonempty ∧ ⟪e0Fin2, B (s i).1⟫ < 0 ∧
              ⟪e1Fin2, B (s i).1⟫ = 0 :=
            ⟨singleton_nonempty _, by
              rw [hB_e0]; exact neg_neg_of_pos (mul_pos hx_pos (Real.exp_pos (enc A))), hB_e1⟩
          have hlog_eq : Real.log (-⟪e0Fin2, B (s i).1⟫ / proj (s i)) = enc A := by
            rw [hB_e0, neg_neg, mul_div_cancel_left₀ b hx_pos.ne']
            exact Real.log_exp (enc A)
          have hmem_A : proj (s i) ∈ A ↔ ε i = 1 := by
            simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun ⟨j, hεj, heq⟩ ↦
              if hij : j = i then hij ▸ hεj else False.elim (hdist j i hij heq),
              fun hε ↦ ⟨i, hε, rfl⟩⟩
          rw [inducedCostFn_apply, hc_eq]; dsimp [wStar]
          rw [hx0_eq, hlog_eq, enc.symm_apply_apply A]
          split_ifs with hA
          · rw [hmem_A.mp hA]; dsimp [wPlus]; rw [inner_e1Fin2_lin]; norm_num
          · rcases Int.units_eq_one_or (ε i) with hε | hε
            · exact False.elim (hA (hmem_A.mpr hε))
            · rw [hε]; dsimp [wMinus]; rw [inner_e1Fin2_lin]; norm_num
        have hsum : (∑ i : Fin n,
            ((ε i : ℤ) : ℝ) * inducedCostFn wStar U (fun x ↦ B x) (s i)) = (n : ℝ) * (4 / 5) := by
          rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul]
        rw [hsum, inv_mul_cancel_left₀ hn_pos.ne']
      · rintro _ ⟨_, ⟨f, _, rfl⟩, rfl⟩
        dsimp only; rw [Fintype.card_fin]
        refine (le_abs_self _).trans ?_; rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
        calc (n : ℝ)⁻¹ * |∑ i : Fin n, ((ε i : ℤ) : ℝ) * inducedCostFn wStar U f (s i)|
            ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |((ε i : ℤ) : ℝ) * inducedCostFn wStar U f (s i)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
          _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (4 / 5 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
                rw [abs_unit_mul_real]
                have hsi : s i = ((s i).1, e1Fin2) := Prod.ext rfl (hcoord i).2
                rw [hsi]; exact hcost_le f (s i).1)
                (inv_nonneg.mpr hn_pos.le)
          _ = 4 / 5 := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
                inv_mul_cancel_left₀ hn_pos.ne']
    rw [costRademacherComplexity_def, populationRademacherComplexity_def,
      integral_congr_ae hrad_ae, integral_const, probReal_univ, smul_eq_mul, one_mul]

end Papers.arxiv_2505_22881
