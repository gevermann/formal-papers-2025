module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dian Jin, Yuqian Zhang, Qiaosheng Zhang,
   "Community Detection for Contextual-LSBM: Theoretical Limitations of Misclassification Rate
   and Efficient Algorithms", arXiv:2501.11139 (v3), https://arxiv.org/abs/2501.11139. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Contextual Labeled Stochastic Block Model: Definitions and Divergence Measures

Core definitions for the Labeled Stochastic Block Model (LSBM) and Contextual Labeled Stochastic
Block Model (CLSBM) of Jin, Zhang, and Zhang (`arXiv:2501.11139v3`), including:

1. Valid community prior weights `IsValidAlpha`, symmetric edge-label probability tensors
   `IsValidEdgeProb`, upper-triangular edge representations `UpperPair n`, and symmetric binary
   adjacency tensors `adjMatrices`.
2. Canonical joint probability measures `lsbmMeasure` and `clsbmMeasure`, together with the
   distributional predicates `IsLSBM` and `IsCLSBM` on arbitrary probability spaces.
3. Minimax expected misclassification count `expectedMisclassified` and `misclassificationRate`,
   signal/ratio regularity `Assumption1`, edge/attribute divergences `edgeDivOpt` and `attrDivOpt`,
   total divergence `clsbmDivergence` (plus coupled `clsbmJointDivergence`), and asymptotic
   Chernoff expressions.

## Main declarations

* `Papers.arxiv_2501_11139.UpperPair`, `adjMatrices`: upper-triangular edge index type and
  symmetric `{0, 1}`-valued adjacency matrix construction.
* `Papers.arxiv_2501_11139.IsValidAlpha`, `IsValidEdgeProb`, `alphaPMF`, `edgePMF`:
  simplex validity predicates and `PMF` embeddings.
* `Papers.arxiv_2501_11139.lsbmMeasure`, `clsbmMeasure`, `IsLSBM`, `IsCLSBM`: canonical LSBM
  and CLSBM probability measures and abstract model predicates.
* `Papers.arxiv_2501_11139.expectedMisclassified`, `misclassificationRate`, `Assumption1`:
  minimax misclassification rate and signal-ratio assumptions.
* `Papers.arxiv_2501_11139.edgeDivOpt`, `attrDivOpt`, `clsbmDivergence`: KL divergence
  quantities for CLSBM.

## Source correspondence (`main.tex`, `arXiv:2501.11139v3`)

* Section 3.1 (`main.tex:347-362`, Definition LSBM): `IsValidAlpha`, `IsValidEdgeProb`,
  `adjMatrices`, `lsbmMeasure`, `IsLSBM`.
* Section 3.1 (`main.tex:371-374`, Definition CLSBM): `clsbmMeasure`, `IsCLSBM`.
* Section 3.1 (`main.tex:380-390`, `def:misrate`, `ass:1`): `expectedMisclassified`,
  `misclassificationRate`, `Assumption1`.
* Section 3.2 (`main.tex:401-411`, `def:D`, `def:Dx_Da`): `edgeDivENN`, `edgeDivOpt`,
  `attrDivENN`, `attrDivOpt`, `pairDivergence`, `clsbmDivergence`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2501_11139

/-! ### 1. Upper-Triangular Edge Indices and Adjacency Tensors -/

/-- Upper-triangular pairs `{ (i, j) | i < j }` indexing undirected edges on `Fin n`. -/
abbrev UpperPair (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }

/-- Symmetric `{0, 1}`-valued adjacency matrix family `A_0, ..., A_L` induced by upper-triangular
edge labels `e : UpperPair n → Fin (L + 1)`, with `A_0(i, i) = 1` and `A_l(i, i) = 0` for
`l ≠ 0` (eliminating self-loops). -/
noncomputable def adjMatrices (L n : ℕ) (e : UpperPair n → Fin (L + 1))
    (l : Fin (L + 1)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if hij : i < j then if e ⟨(i, j), hij⟩ = l then 1 else 0
    else if hji : j < i then if e ⟨(j, i), hji⟩ = l then 1 else 0
    else if l = 0 then 1 else 0

/-- Definitional unfolding of `adjMatrices`. -/
theorem adjMatrices_def (L n : ℕ) :
    adjMatrices L n = fun e l ↦ Matrix.of fun i j ↦
      if hij : i < j then if e ⟨(i, j), hij⟩ = l then 1 else 0
      else if hji : j < i then if e ⟨(j, i), hji⟩ = l then 1 else 0
      else if l = 0 then 1 else 0 := by rfl

@[simp]
theorem adjMatrices_apply_lt (L n : ℕ) (e : UpperPair n → Fin (L + 1))
    (l : Fin (L + 1)) {i j : Fin n} (hij : i < j) :
    adjMatrices L n e l i j = if e ⟨(i, j), hij⟩ = l then 1 else 0 := by
  simp [adjMatrices_def, hij]

@[simp]
theorem adjMatrices_apply_gt (L n : ℕ) (e : UpperPair n → Fin (L + 1))
    (l : Fin (L + 1)) {i j : Fin n} (hji : j < i) :
    adjMatrices L n e l i j = if e ⟨(j, i), hji⟩ = l then 1 else 0 := by
  have hnot : ¬ (i < j) := not_lt_of_gt hji
  simp [adjMatrices_def, hnot, hji]

@[simp]
theorem adjMatrices_apply_diag (L n : ℕ) (e : UpperPair n → Fin (L + 1))
    (l : Fin (L + 1)) (i : Fin n) :
    adjMatrices L n e l i i = if l = 0 then 1 else 0 := by
  simp [adjMatrices_def]

/-- Every matrix `adjMatrices L n e l` is symmetric. -/
theorem adjMatrices_isSymm (L n : ℕ) (e : UpperPair n → Fin (L + 1)) (l : Fin (L + 1)) :
    (adjMatrices L n e l).IsSymm := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij]
  · simp
  · simp [hji]

/-- Every matrix `adjMatrices L n e l` is Hermitian. -/
theorem isHermitian_adjMatrices (L n : ℕ) (e : UpperPair n → Fin (L + 1)) (l : Fin (L + 1)) :
    (adjMatrices L n e l).IsHermitian :=
  adjMatrices_isSymm L n e l

/-- Each entry of `adjMatrices L n e l` belongs to `{0, 1}`. -/
theorem adjMatrices_zero_or_one (L n : ℕ) (e : UpperPair n → Fin (L + 1))
    (l : Fin (L + 1)) (i j : Fin n) :
    adjMatrices L n e l i j = 0 ∨ adjMatrices L n e l i j = 1 := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [adjMatrices_apply_lt L n e l hij]; split_ifs <;> simp
  · rw [adjMatrices_apply_diag]; split_ifs <;> simp
  · rw [adjMatrices_apply_gt L n e l hji]; split_ifs <;> simp

/-- For every pair `(i, j)`, the label indicators sum to `1`. -/
theorem sum_adjMatrices_eq_one (L n : ℕ) (e : UpperPair n → Fin (L + 1)) (i j : Fin n) :
    ∑ l : Fin (L + 1), adjMatrices L n e l i j = 1 := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [adjMatrices_apply_lt L n e _ hij]
  · simp [adjMatrices_apply_diag]
  · simp [adjMatrices_apply_gt L n e _ hji]

/-- `adjMatrices` is measurable (on discrete finite `UpperPair n → Fin (L + 1)`). -/
@[fun_prop]
theorem measurable_adjMatrices (L n : ℕ) :
    Measurable (adjMatrices L n) :=
  measurable_of_finite _

/-- Recover upper-triangular edge labels from an adjacency matrix family `A`. -/
noncomputable def edgeLabelsOfAdj (L n : ℕ)
    (A : Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ) (u : UpperPair n) : Fin (L + 1) := by
  classical
  exact if h : ∃ l : Fin (L + 1), A l u.1.1 u.1.2 = 1 then h.choose else 0

/-- Definitional unfolding of `edgeLabelsOfAdj`. -/
theorem edgeLabelsOfAdj_def (L n : ℕ) :
    edgeLabelsOfAdj L n = fun A u ↦ by
      classical
      exact if h : ∃ l : Fin (L + 1), A l u.1.1 u.1.2 = 1 then h.choose else 0 := by rfl

/-- `edgeLabelsOfAdj` is left-inverse to `adjMatrices`. -/
@[simp]
theorem edgeLabelsOfAdj_adjMatrices (L n : ℕ) (e : UpperPair n → Fin (L + 1)) :
    edgeLabelsOfAdj L n (adjMatrices L n e) = e := by
  classical
  ext u
  rw [edgeLabelsOfAdj_def]
  dsimp only
  have hex : ∃ l : Fin (L + 1), adjMatrices L n e l u.1.1 u.1.2 = 1 :=
    ⟨e u, by rw [adjMatrices_apply_lt L n e (e u) u.2]; simp⟩
  rw [dite_eq_left hex]
  have hspec := hex.choose_spec
  rw [adjMatrices_apply_lt L n e _ u.2] at hspec
  by_cases heq : e u = hex.choose
  · exact congrArg Fin.val heq.symm
  · simp [heq] at hspec

/-- `adjMatrices L n` is injective. -/
theorem adjMatrices_injective (L n : ℕ) : Function.Injective (adjMatrices L n) := by
  intro e₁ e₂ h
  have := congrArg (edgeLabelsOfAdj L n) h
  simpa using this

/-! ### 2. Valid Model Parameters and PMFs -/

/-- Valid community prior `α : Fin K → ℝ`: strictly positive entries summing to `1`. -/
def IsValidAlpha {K : ℕ} (α : Fin K → ℝ) : Prop :=
  (∀ k, 0 < α k) ∧ ∑ k, α k = 1

/-- Definitional characterization of `IsValidAlpha`. -/
theorem isValidAlpha_iff {K : ℕ} (α : Fin K → ℝ) :
    IsValidAlpha α ↔ (∀ k, 0 < α k) ∧ ∑ k, α k = 1 := by rfl

/-- Valid LSBM edge-label probability tensor `P : Fin K → Fin K → Fin (L + 1) → ℝ`:
nonnegative entries, summing to `1` over labels for each community pair, and symmetric in
the two community arguments. -/
def IsValidEdgeProb {K L : ℕ} (P : Fin K → Fin K → Fin (L + 1) → ℝ) : Prop :=
  (∀ i j l, 0 ≤ P i j l) ∧ (∀ i j, ∑ l, P i j l = 1) ∧ (∀ i j l, P i j l = P j i l)

/-- Definitional characterization of `IsValidEdgeProb`. -/
theorem isValidEdgeProb_iff {K L : ℕ} (P : Fin K → Fin K → Fin (L + 1) → ℝ) :
    IsValidEdgeProb P ↔
      (∀ i j l, 0 ≤ P i j l) ∧ (∀ i j, ∑ l, P i j l = 1) ∧ (∀ i j l, P i j l = P j i l) := by
  rfl

/-- `PMF (Fin K)` associated with a valid prior `α`. -/
noncomputable def alphaPMF {K : ℕ} {α : Fin K → ℝ} (hα : IsValidAlpha α) : PMF (Fin K) :=
  PMF.ofFintype (fun k ↦ ENNReal.ofReal (α k)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ (hα.1 k).le), hα.2, ENNReal.ofReal_one])

/-- Definitional unfolding of `alphaPMF`. -/
theorem alphaPMF_def {K : ℕ} {α : Fin K → ℝ} (hα : IsValidAlpha α) :
    alphaPMF hα = PMF.ofFintype (fun k ↦ ENNReal.ofReal (α k)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ (hα.1 k).le), hα.2, ENNReal.ofReal_one]) := by
  rfl

@[simp]
theorem alphaPMF_apply {K : ℕ} {α : Fin K → ℝ} (hα : IsValidAlpha α) (k : Fin K) :
    alphaPMF hα k = ENNReal.ofReal (α k) := by
  rw [alphaPMF_def]; rfl

theorem alphaPMF_toReal {K : ℕ} {α : Fin K → ℝ} (hα : IsValidAlpha α) (k : Fin K) :
    (alphaPMF hα k).toReal = α k := by
  rw [alphaPMF_apply, ENNReal.toReal_ofReal (hα.1 k).le]

/-- `PMF (Fin (L + 1))` associated with community pair `(i, j)` of a valid edge-label tensor `P`. -/
noncomputable def edgePMF {K L : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (i j : Fin K) : PMF (Fin (L + 1)) :=
  PMF.ofFintype (fun l ↦ ENNReal.ofReal (P i j l)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ ↦ hP.1 i j l), hP.2.1 i j, ENNReal.ofReal_one])

/-- Definitional unfolding of `edgePMF`. -/
theorem edgePMF_def {K L : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (i j : Fin K) :
    edgePMF hP i j = PMF.ofFintype (fun l ↦ ENNReal.ofReal (P i j l)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ ↦ hP.1 i j l), hP.2.1 i j,
        ENNReal.ofReal_one]) := by
  rfl

@[simp]
theorem edgePMF_apply {K L : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (i j : Fin K) (l : Fin (L + 1)) :
    edgePMF hP i j l = ENNReal.ofReal (P i j l) := by
  rw [edgePMF_def]; rfl

theorem edgePMF_toReal {K L : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (i j : Fin K) (l : Fin (L + 1)) :
    (edgePMF hP i j l).toReal = P i j l := by
  rw [edgePMF_apply, ENNReal.toReal_ofReal (hP.1 i j l)]

/-! ### 3. Canonical LSBM and CLSBM Probability Measures -/

/-- Canonical LSBM sample space: latent assignments `σ : Fin n → Fin K` and upper-triangular
edge labels `e : UpperPair n → Fin (L + 1)`. -/
abbrev LSBMSpace (L n K : ℕ) := (Fin n → Fin K) × (UpperPair n → Fin (L + 1))

/-- Canonical CLSBM sample space: latent assignments `σ`, upper-triangular edge labels `e`,
and `n` node attribute vectors in `EuclideanSpace ℝ (Fin d)`. -/
abbrev CLSBMSpace (L d n K : ℕ) :=
  (Fin n → Fin K) × (UpperPair n → Fin (L + 1)) × (Fin n → EuclideanSpace ℝ (Fin d))

/-- Conditional probability measure on upper-triangular edge labels given `σ`. -/
noncomputable def graphCondMeasure {K L n : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (σ : Fin n → Fin K) : Measure (UpperPair n → Fin (L + 1)) :=
  Measure.pi (fun e : UpperPair n ↦ (edgePMF hP (σ e.1.1) (σ e.1.2)).toMeasure)

/-- Definitional unfolding of `graphCondMeasure`. -/
theorem graphCondMeasure_def {K L n : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (σ : Fin n → Fin K) :
    graphCondMeasure hP σ =
      Measure.pi (fun e : UpperPair n ↦ (edgePMF hP (σ e.1.1) (σ e.1.2)).toMeasure) := by rfl

instance instIsProbabilityMeasureGraphCond {K L n : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (σ : Fin n → Fin K) :
    IsProbabilityMeasure (graphCondMeasure hP σ) := by
  rw [graphCondMeasure_def]
  infer_instance

/-- Conditional probability measure on node attributes `Fin n → EuclideanSpace ℝ (Fin d)`
given `σ`, with `X_i ~ N(μ_{σ(i)}, I_d)` independent across `i`. -/
noncomputable def attrCondMeasure {d n K : ℕ} (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (σ : Fin n → Fin K) : Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi (fun i : Fin n ↦ multivariateGaussian (μ (σ i)) 1)

/-- Definitional unfolding of `attrCondMeasure`. -/
theorem attrCondMeasure_def {d n K : ℕ} (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (σ : Fin n → Fin K) :
    attrCondMeasure μ σ = Measure.pi (fun i : Fin n ↦ multivariateGaussian (μ (σ i)) 1) := by rfl

instance instIsProbabilityMeasureAttrCond {d n K : ℕ} (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (σ : Fin n → Fin K) :
    IsProbabilityMeasure (attrCondMeasure μ σ) := by
  rw [attrCondMeasure_def]
  infer_instance

/-- Canonical joint probability measure on `LSBMSpace L n K` for the LSBM. -/
noncomputable def lsbmMeasure {K L n : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (α : Fin K → ℝ) :
    Measure (LSBMSpace L n K) :=
  Measure.sum fun σ : Fin n → Fin K ↦
    ENNReal.ofReal (∏ i, α (σ i)) • ((Measure.dirac σ).prod (graphCondMeasure hP σ))

/-- Definitional unfolding of `lsbmMeasure`. -/
theorem lsbmMeasure_def {K L n : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (α : Fin K → ℝ) :
    lsbmMeasure (n := n) hP α =
      Measure.sum fun σ : Fin n → Fin K ↦
        ENNReal.ofReal (∏ i, α (σ i)) • ((Measure.dirac σ).prod (graphCondMeasure hP σ)) := by
  rfl

private lemma sum_prod_alpha_eq_one {K n : ℕ} {α : Fin K → ℝ} (hα : IsValidAlpha α) :
    ∑ σ : Fin n → Fin K, ∏ i, α (σ i) = 1 := by
  have := Fintype.sum_pow (fun k ↦ α k) n
  rw [hα.2, one_pow] at this
  exact this.symm

/-- `lsbmMeasure` is a probability measure whenever `α` is valid. -/
theorem isProbabilityMeasure_lsbmMeasure {K L n : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) {α : Fin K → ℝ} (hα : IsValidAlpha α) :
    IsProbabilityMeasure (lsbmMeasure (n := n) hP α) := by
  refine ⟨?_⟩
  rw [lsbmMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦ Finset.prod_nonneg fun i _ ↦ (hα.1 (σ i)).le),
    sum_prod_alpha_eq_one hα, ENNReal.ofReal_one]

/-- Canonical joint probability measure on `CLSBMSpace L d n K` for the CLSBM. -/
noncomputable def clsbmMeasure {K L d n : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (α : Fin K → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) : Measure (CLSBMSpace L d n K) :=
  Measure.sum fun σ : Fin n → Fin K ↦
    ENNReal.ofReal (∏ i, α (σ i)) •
      ((Measure.dirac σ).prod ((graphCondMeasure hP σ).prod (attrCondMeasure μ σ)))

/-- Definitional unfolding of `clsbmMeasure`. -/
theorem clsbmMeasure_def {K L d n : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (α : Fin K → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) :
    clsbmMeasure (n := n) hP α μ =
      Measure.sum fun σ : Fin n → Fin K ↦
        ENNReal.ofReal (∏ i, α (σ i)) •
          ((Measure.dirac σ).prod ((graphCondMeasure hP σ).prod (attrCondMeasure μ σ))) := by
  rfl

/-- `clsbmMeasure` is a probability measure whenever `α` is valid. -/
theorem isProbabilityMeasure_clsbmMeasure {K L d n : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) {α : Fin K → ℝ} (hα : IsValidAlpha α)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (clsbmMeasure (n := n) hP α μ) := by
  refine ⟨?_⟩
  rw [clsbmMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦ Finset.prod_nonneg fun i _ ↦ (hα.1 (σ i)).le),
    sum_prod_alpha_eq_one hα, ENNReal.ofReal_one]

/-- Integral of a measurable integrable function against `clsbmMeasure`. -/
theorem integral_clsbmMeasure {K L d n : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    {α : Fin K → ℝ} (hP : IsValidEdgeProb P) (hα : IsValidAlpha α)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) {f : CLSBMSpace L d n K → ℝ}
    (hf : Integrable f (clsbmMeasure (n := n) hP α μ)) :
    ∫ ω, f ω ∂(clsbmMeasure (n := n) hP α μ) =
      ∑ σ : Fin n → Fin K, (∏ i, α (σ i)) *
        ∫ obs, f (σ, obs) ∂((graphCondMeasure hP σ).prod (attrCondMeasure μ σ)) := by
  rw [clsbmMeasure_def] at hf ⊢
  rw [integral_sum_measure hf, tsum_fintype]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ (hα.1 (σ i)).le)]
  congr 1
  have hle : ENNReal.ofReal (∏ i, α (σ i)) •
      ((Measure.dirac σ).prod ((graphCondMeasure hP σ).prod (attrCondMeasure μ σ))) ≤
      Measure.sum fun τ : Fin n → Fin K ↦ ENNReal.ofReal (∏ i, α (τ i)) •
        ((Measure.dirac τ).prod ((graphCondMeasure hP τ).prod (attrCondMeasure μ τ))) :=
    Measure.le_sum (fun τ : Fin n → Fin K ↦ ENNReal.ofReal (∏ i, α (τ i)) •
      ((Measure.dirac τ).prod ((graphCondMeasure hP τ).prod (attrCondMeasure μ τ)))) σ
  have hpos : ENNReal.ofReal (∏ i, α (σ i)) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Finset.prod_pos fun i _ ↦ hα.1 (σ i)
  have hprod : Integrable f
      ((Measure.dirac σ).prod ((graphCondMeasure hP σ).prod (attrCondMeasure μ σ))) :=
    (integrable_smul_measure hpos ENNReal.ofReal_ne_top).mp (hf.mono_measure hle)
  rw [integral_prod _ hprod, integral_dirac (f := fun τ ↦
    ∫ obs, f (τ, obs) ∂((graphCondMeasure hP σ).prod (attrCondMeasure μ σ))) σ]

/-- Evaluation of `clsbmMeasure` on any measurable set. -/
theorem clsbmMeasure_apply {K L d n : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (α : Fin K → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) {s : Set (CLSBMSpace L d n K)}
    (hs : MeasurableSet s) :
    clsbmMeasure (n := n) hP α μ s =
      ∑ σ : Fin n → Fin K, ENNReal.ofReal (∏ i, α (σ i)) *
        ((graphCondMeasure hP σ).prod (attrCondMeasure μ σ)) {obs | (σ, obs) ∈ s} := by
  rw [clsbmMeasure_def, Measure.sum_apply _ hs, tsum_fintype]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.prod_apply hs]
  congr 1
  rw [lintegral_dirac' _ (measurable_measure_prodMk_left hs)]
  rfl

/-- Marginal distribution of `clsbmMeasure` on `(σ, e)` equals `lsbmMeasure`. -/
theorem clsbmMeasure_map_lsbm {K L d n : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (α : Fin K → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) :
    (clsbmMeasure (n := n) hP α μ).map (fun ω ↦ (ω.1, ω.2.1)) = lsbmMeasure hP α := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs, clsbmMeasure_apply hP α μ (hs.preimage (by fun_prop)),
    lsbmMeasure_def, Measure.sum_apply _ hs, tsum_fintype]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.prod_apply hs,
    lintegral_dirac' _ (measurable_measure_prodMk_left hs)]
  congr 1
  have hpre : {obs : (UpperPair n → Fin (L + 1)) × (Fin n → EuclideanSpace ℝ (Fin d)) |
      (σ, obs) ∈ (fun ω : CLSBMSpace L d n K ↦ (ω.1, ω.2.1)) ⁻¹' s} =
      (Prod.mk σ ⁻¹' s) ×ˢ Set.univ := by
    ext ⟨e, x⟩; simp
  rw [hpre, Measure.prod_prod, measure_univ, mul_one]

/-- Predicate expressing that random variables `(σ, A)` on a probability space `(Ω, Pmeas)` follow
the `LSBM(L, n, K, P, α)` law (with `A = adjMatrices L n e`). -/
def IsLSBM {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω) {K L n : ℕ}
    (P : Fin K → Fin K → Fin (L + 1) → ℝ) (α : Fin K → ℝ)
    (σ : Ω → Fin n → Fin K) (A : Ω → Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (hP : IsValidEdgeProb P) (_hα : IsValidAlpha α) (e : Ω → UpperPair n → Fin (L + 1)),
    (∀ ω, A ω = adjMatrices L n (e ω)) ∧
    HasLaw (fun ω ↦ (σ ω, e ω)) (lsbmMeasure hP α) Pmeas

/-- Predicate expressing that random variables `(σ, A, X)` on a probability space `(Ω, Pmeas)`
follow the `CLSBM(L, d, n, K, P, α, μ)` law. -/
def IsCLSBM {Ω : Type*} [MeasurableSpace Ω] (Pmeas : Measure Ω) {K L d n : ℕ}
    (P : Fin K → Fin K → Fin (L + 1) → ℝ) (α : Fin K → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (σ : Ω → Fin n → Fin K) (A : Ω → Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ)
    (X : Ω → Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ (hP : IsValidEdgeProb P) (_hα : IsValidAlpha α) (e : Ω → UpperPair n → Fin (L + 1)),
    (∀ ω, A ω = adjMatrices L n (e ω)) ∧
    HasLaw (fun ω ↦ (σ ω, e ω, X ω)) (clsbmMeasure hP α μ) Pmeas

/-- The canonical sample space `(CLSBMSpace L d n K, clsbmMeasure hP α μ)` satisfies `IsCLSBM`. -/
theorem clsbm_canonical_isCLSBM {K L d n : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    {α : Fin K → ℝ} (hP : IsValidEdgeProb P) (hα : IsValidAlpha α)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) :
    IsCLSBM (clsbmMeasure (n := n) hP α μ) P α μ
      (fun ω ↦ ω.1) (fun ω ↦ adjMatrices L n ω.2.1) (fun ω ↦ ω.2.2) :=
  ⟨hP, hα, fun ω ↦ ω.2.1, fun _ ↦ rfl, ⟨aemeasurable_id, Measure.map_id⟩⟩

/-! ### 4. Estimators, Misclassification Rate, and Assumption 1 -/

/-- Type of community assignment estimators taking `(A, X)` to `Fin n → Fin K`. -/
abbrev Estimator (L d n K : ℕ) :=
  (Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ) → (Fin n → EuclideanSpace ℝ (Fin d)) →
    (Fin n → Fin K)

/-- Number of misclassified nodes between `perm ∘ σEst` and `σTrue`. -/
def misclassifiedCount {n K : ℕ} (perm : Equiv.Perm (Fin K)) (σEst σTrue : Fin n → Fin K) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ perm (σEst i) ≠ σTrue i).card

/-- Definitional unfolding of `misclassifiedCount`. -/
theorem misclassifiedCount_def {n K : ℕ} (perm : Equiv.Perm (Fin K))
    (σEst σTrue : Fin n → Fin K) :
    misclassifiedCount perm σEst σTrue =
      (Finset.univ.filter fun i : Fin n ↦ perm (σEst i) ≠ σTrue i).card := by rfl

@[simp]
theorem misclassifiedCount_le {n K : ℕ} (perm : Equiv.Perm (Fin K))
    (σEst σTrue : Fin n → Fin K) :
    misclassifiedCount perm σEst σTrue ≤ n :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)

/-- Expected number of misclassified nodes for permutation `perm` and estimator `σHat` under
`clsbmMeasure`. -/
noncomputable def expectedMisclassified {K L d n : ℕ}
    {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (α : Fin K → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (perm : Equiv.Perm (Fin K)) (σHat : Estimator L d n K) : ℝ :=
  ∫ ω, (misclassifiedCount perm (σHat (adjMatrices L n ω.2.1) ω.2.2) ω.1 : ℝ) ∂
    (clsbmMeasure (n := n) hP α μ)

/-- Definitional unfolding of `expectedMisclassified`. -/
theorem expectedMisclassified_def {K L d n : ℕ}
    {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (α : Fin K → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (perm : Equiv.Perm (Fin K)) (σHat : Estimator L d n K) :
    expectedMisclassified hP α μ perm σHat =
      ∫ ω, (misclassifiedCount perm (σHat (adjMatrices L n ω.2.1) ω.2.2) ω.1 : ℝ) ∂
        (clsbmMeasure (n := n) hP α μ) := by rfl

/-- Nonnegativity of `expectedMisclassified`. -/
theorem expectedMisclassified_nonneg {K L d n : ℕ}
    {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (α : Fin K → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (perm : Equiv.Perm (Fin K)) (σHat : Estimator L d n K) :
    0 ≤ expectedMisclassified hP α μ perm σHat :=
  integral_nonneg fun _ ↦ Nat.cast_nonneg _

/-- Upper bound `expectedMisclassified ≤ n` for valid priors `α`. -/
theorem expectedMisclassified_le {K L d n : ℕ}
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} {α : Fin K → ℝ}
    (hP : IsValidEdgeProb P) (hα : IsValidAlpha α) (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (perm : Equiv.Perm (Fin K)) (σHat : Estimator L d n K) :
    expectedMisclassified hP α μ perm σHat ≤ n := by
  have := isProbabilityMeasure_clsbmMeasure (n := n) hP hα μ
  rw [expectedMisclassified_def]
  calc ∫ ω, (misclassifiedCount perm (σHat (adjMatrices L n ω.2.1) ω.2.2) ω.1 : ℝ) ∂
        (clsbmMeasure (n := n) hP α μ)
      ≤ ∫ _, (n : ℝ) ∂(clsbmMeasure (n := n) hP α μ) := by
          by_cases hInt : Integrable
              (fun ω : CLSBMSpace L d n K ↦
                (misclassifiedCount perm (σHat (adjMatrices L n ω.2.1) ω.2.2) ω.1 : ℝ))
              (clsbmMeasure (n := n) hP α μ)
          · exact integral_mono hInt (integrable_const _) fun ω ↦ by
              exact_mod_cast misclassifiedCount_le perm _ _
          · rw [integral_undef hInt]
            exact integral_nonneg fun _ ↦ Nat.cast_nonneg _
    _ = n := by simp

/-- Integrability of the misclassification count for any jointly measurable estimator. -/
theorem integrable_misclassifiedCount {K L d n : ℕ}
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} {α : Fin K → ℝ}
    (hP : IsValidEdgeProb P) (hα : IsValidAlpha α) (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (perm : Equiv.Perm (Fin K)) {σHat : Estimator L d n K}
    (hmeas : Measurable (Function.uncurry σHat)) :
    Integrable (fun ω : CLSBMSpace L d n K ↦
      (misclassifiedCount perm (σHat (adjMatrices L n ω.2.1) ω.2.2) ω.1 : ℝ))
      (clsbmMeasure (n := n) hP α μ) := by
  have := isProbabilityMeasure_clsbmMeasure (n := n) hP hα μ
  refine Integrable.of_bound ?_ (n : ℝ) ?_
  · have hcount : Measurable (fun p : (Fin n → Fin K) × (Fin n → Fin K) ↦
        (misclassifiedCount perm p.1 p.2 : ℝ)) := measurable_from_top.comp (measurable_of_finite _)
    have hobs : Measurable (fun ω : CLSBMSpace L d n K ↦
        (σHat (adjMatrices L n ω.2.1) ω.2.2, ω.1)) :=
      (hmeas.comp (((measurable_adjMatrices L n).comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))).prodMk measurable_fst
    exact (hcount.comp hobs).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast misclassifiedCount_le perm _ _

/-- Minimax optimal expected misclassification number `s̄` (`def:misrate`) over all permutations
`perm ∈ S_K` and jointly measurable estimators `σHat`. -/
noncomputable def misclassificationRate {K L d n : ℕ}
    {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (α : Fin K → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf { r : ℝ | ∃ (perm : Equiv.Perm (Fin K)) (σHat : Estimator L d n K),
    Measurable (Function.uncurry σHat) ∧ r = expectedMisclassified hP α μ perm σHat }

/-- Definitional unfolding of `misclassificationRate`. -/
theorem misclassificationRate_def {K L d n : ℕ}
    {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (α : Fin K → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d)) :
    misclassificationRate (n := n) hP α μ =
      sInf { r : ℝ | ∃ (perm : Equiv.Perm (Fin K)) (σHat : Estimator L d n K),
        Measurable (Function.uncurry σHat) ∧ r = expectedMisclassified hP α μ perm σHat } := by
  rfl

private lemma misclassificationRate_set_bddBelow {K L d n : ℕ}
    {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (α : Fin K → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d)) :
    BddBelow { r : ℝ | ∃ (perm : Equiv.Perm (Fin K)) (σHat : Estimator L d n K),
      Measurable (Function.uncurry σHat) ∧ r = expectedMisclassified hP α μ perm σHat } :=
  ⟨0, fun _ ⟨perm, σHat, _, hr⟩ ↦ hr ▸ expectedMisclassified_nonneg hP α μ perm σHat⟩

/-- `0 ≤ misclassificationRate`. -/
theorem misclassificationRate_nonneg {K L d n : ℕ}
    {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (α : Fin K → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d)) :
    0 ≤ misclassificationRate (n := n) hP α μ :=
  Real.sInf_nonneg fun _ ⟨perm, σHat, _, hr⟩ ↦ hr ▸ expectedMisclassified_nonneg hP α μ perm σHat

/-- `misclassificationRate ≤ expectedMisclassified` for any jointly measurable estimator `σHat`
and permutation `perm`. -/
theorem misclassificationRate_le_expectedMisclassified {K L d n : ℕ}
    {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (α : Fin K → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (perm : Equiv.Perm (Fin K)) (σHat : Estimator L d n K)
    (hmeas : Measurable (Function.uncurry σHat)) :
    misclassificationRate (n := n) hP α μ ≤ expectedMisclassified hP α μ perm σHat :=
  csInf_le (misclassificationRate_set_bddBelow hP α μ) ⟨perm, σHat, hmeas, rfl⟩

/-- `misclassificationRate ≤ n` whenever `0 < K` and `α` is valid. -/
theorem misclassificationRate_le {K L d n : ℕ}
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} {α : Fin K → ℝ}
    (hP : IsValidEdgeProb P) (hα : IsValidAlpha α) (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (hK : 0 < K) :
    misclassificationRate (n := n) hP α μ ≤ n := by
  let k₀ : Fin K := ⟨0, hK⟩
  exact (misclassificationRate_le_expectedMisclassified hP α μ 1 (fun _ _ _ ↦ k₀)
    measurable_const).trans (expectedMisclassified_le hP hα μ _ _)

/-- **Assumption 1** (`ass:1`): bounded edge-probability ratios `P(i, j, l) ≤ η₁ · P(i, k, l)`
(avoiding `/ 0` degeneracies; equivalent to `P(i, j, l) / P(i, k, l) ≤ η₁` when positive) and
bounded mean norms `‖μ_i‖ ≤ η₂`. -/
def Assumption1 {K L d : ℕ} (P : Fin K → Fin K → Fin (L + 1) → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (η₁ η₂ : ℝ) : Prop :=
  0 < η₁ ∧ 0 < η₂ ∧
    (∀ l : Fin (L + 1), ∀ i j k : Fin K, P i j l ≤ η₁ * P i k l) ∧
    (∀ i : Fin K, ‖μ i‖ ≤ η₂)

/-- Definitional characterization of `Assumption1`. -/
theorem assumption1_iff {K L d : ℕ} (P : Fin K → Fin K → Fin (L + 1) → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (η₁ η₂ : ℝ) :
    Assumption1 P μ η₁ η₂ ↔
      0 < η₁ ∧ 0 < η₂ ∧
        (∀ l : Fin (L + 1), ∀ i j k : Fin K, P i j l ≤ η₁ * P i k l) ∧
        (∀ i : Fin K, ‖μ i‖ ≤ η₂) := by rfl

/-- Maximum nonzero edge-label probability `p̄ := max_{i, j, l ≥ 1} P(i, j, l)`. -/
noncomputable def edgeMaxProb {K L : ℕ} [NeZero K] [NeZero L]
    (P : Fin K → Fin K → Fin (L + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun idx : Fin K × Fin K × Fin L ↦
    P idx.1 idx.2.1 idx.2.2.succ)

/-- Definitional unfolding of `edgeMaxProb`. -/
theorem edgeMaxProb_def {K L : ℕ} [NeZero K] [NeZero L]
    (P : Fin K → Fin K → Fin (L + 1) → ℝ) :
    edgeMaxProb P = Finset.univ.sup' Finset.univ_nonempty
      (fun idx : Fin K × Fin K × Fin L ↦ P idx.1 idx.2.1 idx.2.2.succ) := by rfl

theorem le_edgeMaxProb {K L : ℕ} [NeZero K] [NeZero L]
    (P : Fin K → Fin K → Fin (L + 1) → ℝ) (i j : Fin K) (l : Fin L) :
    P i j l.succ ≤ edgeMaxProb P := by
  rw [edgeMaxProb_def]
  exact Finset.le_sup' (fun idx : Fin K × Fin K × Fin L ↦ P idx.1 idx.2.1 idx.2.2.succ)
    (Finset.mem_univ (i, j, l))

theorem edgeMaxProb_le_iff {K L : ℕ} [NeZero K] [NeZero L]
    (P : Fin K → Fin K → Fin (L + 1) → ℝ) {r : ℝ} :
    edgeMaxProb P ≤ r ↔ ∀ i j : Fin K, ∀ l : Fin L, P i j l.succ ≤ r := by
  rw [edgeMaxProb_def, Finset.sup'_le_iff]
  exact ⟨fun h i j l ↦ h (i, j, l) (Finset.mem_univ _),
    fun h ⟨i, j, l⟩ _ ↦ h i j l⟩

/-! ### 5. Edge, Attribute, and Total Divergence Quantities -/

/-- Extended-nonnegative topological divergence `D_A(k₁, k₂, P, q_A)` evaluated over families of
edge-label distributions `q_A : Fin K → PMF (Fin (L + 1))`. -/
noncomputable def edgeDivENN {K L : ℕ} (α : Fin K → ℝ)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (k₁ k₂ : Fin K) (q : Fin K → PMF (Fin (L + 1))) : ℝ≥0∞ :=
  max (∑ k : Fin K, ENNReal.ofReal (α k) * klDiv (q k).toMeasure (edgePMF hP k k₁).toMeasure)
      (∑ k : Fin K, ENNReal.ofReal (α k) * klDiv (q k).toMeasure (edgePMF hP k k₂).toMeasure)

/-- Definitional unfolding of `edgeDivENN`. -/
theorem edgeDivENN_def {K L : ℕ} (α : Fin K → ℝ)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (k₁ k₂ : Fin K) (q : Fin K → PMF (Fin (L + 1))) :
    edgeDivENN α hP k₁ k₂ q =
      max (∑ k : Fin K, ENNReal.ofReal (α k) * klDiv (q k).toMeasure (edgePMF hP k k₁).toMeasure)
          (∑ k : Fin K, ENNReal.ofReal (α k) *
            klDiv (q k).toMeasure (edgePMF hP k k₂).toMeasure) := by rfl

/-- Optimal topological divergence `inf_{q_A} D_A(k₁, k₂, P, q_A)` as a real number. -/
noncomputable def edgeDivOpt {K L : ℕ} (α : Fin K → ℝ)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P) (k₁ k₂ : Fin K) : ℝ :=
  (⨅ q : Fin K → PMF (Fin (L + 1)), edgeDivENN α hP k₁ k₂ q).toReal

/-- Definitional unfolding of `edgeDivOpt`. -/
theorem edgeDivOpt_def {K L : ℕ} (α : Fin K → ℝ)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P) (k₁ k₂ : Fin K) :
    edgeDivOpt α hP k₁ k₂ =
      (⨅ q : Fin K → PMF (Fin (L + 1)), edgeDivENN α hP k₁ k₂ q).toReal := by rfl

/-- Real-valued discrete topological divergence `D_A` computed via `discreteKLDiv`. -/
noncomputable def edgeDivReal {K L : ℕ} (α : Fin K → ℝ) (P : Fin K → Fin K → Fin (L + 1) → ℝ)
    (k₁ k₂ : Fin K) (q : Fin K → Fin (L + 1) → ℝ) : ℝ :=
  max (∑ k : Fin K, α k * discreteKLDiv (q k) (P k k₁))
      (∑ k : Fin K, α k * discreteKLDiv (q k) (P k k₂))

/-- Definitional unfolding of `edgeDivReal`. -/
theorem edgeDivReal_def {K L : ℕ} (α : Fin K → ℝ) (P : Fin K → Fin K → Fin (L + 1) → ℝ)
    (k₁ k₂ : Fin K) (q : Fin K → Fin (L + 1) → ℝ) :
    edgeDivReal α P k₁ k₂ q =
      max (∑ k : Fin K, α k * discreteKLDiv (q k) (P k k₁))
          (∑ k : Fin K, α k * discreteKLDiv (q k) (P k k₂)) := by rfl

/-- Extended-nonnegative attribute divergence `D_X(k₁, k₂, μ, Q)` over Borel probability
measures `Q` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def attrDivENN {K d : ℕ} (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (k₁ k₂ : Fin K) (Q : Measure (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  max (klDiv Q (multivariateGaussian (μ k₁) 1))
      (klDiv Q (multivariateGaussian (μ k₂) 1))

/-- Definitional unfolding of `attrDivENN`. -/
theorem attrDivENN_def {K d : ℕ} (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (k₁ k₂ : Fin K) (Q : Measure (EuclideanSpace ℝ (Fin d))) :
    attrDivENN μ k₁ k₂ Q =
      max (klDiv Q (multivariateGaussian (μ k₁) 1))
          (klDiv Q (multivariateGaussian (μ k₂) 1)) := by rfl

/-- Optimal attribute divergence `inf_Q D_X(k₁, k₂, μ, Q)` over Borel probability measures. -/
noncomputable def attrDivOpt {K d : ℕ} (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (k₁ k₂ : Fin K) : ℝ :=
  (⨅ (Q : Measure (EuclideanSpace ℝ (Fin d))) (_ : IsProbabilityMeasure Q),
    attrDivENN μ k₁ k₂ Q).toReal

/-- Definitional unfolding of `attrDivOpt`. -/
theorem attrDivOpt_def {K d : ℕ} (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (k₁ k₂ : Fin K) :
    attrDivOpt μ k₁ k₂ =
      (⨅ (Q : Measure (EuclideanSpace ℝ (Fin d))) (_ : IsProbabilityMeasure Q),
        attrDivENN μ k₁ k₂ Q).toReal := by rfl

/-- Pairwise CLSBM divergence for a distinct pair `k₁ ≠ k₂` (`def:D`). -/
noncomputable def pairDivergence {K L d : ℕ} (α : Fin K → ℝ)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (n : ℕ) (k₁ k₂ : Fin K) : ℝ :=
  edgeDivOpt α hP k₁ k₂ + (n : ℝ)⁻¹ * attrDivOpt μ k₁ k₂

/-- Definitional unfolding of `pairDivergence`. -/
theorem pairDivergence_def {K L d : ℕ} (α : Fin K → ℝ)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (n : ℕ) (k₁ k₂ : Fin K) :
    pairDivergence α hP μ n k₁ k₂ =
      edgeDivOpt α hP k₁ k₂ + (n : ℝ)⁻¹ * attrDivOpt μ k₁ k₂ := by rfl

/-- Overall CLSBM divergence `D(α, P, μ)` (`def:D`) over all distinct pairs `k₁ ≠ k₂`
(guarded by `2 ≤ K` so distinct pairs exist). -/
noncomputable def clsbmDivergence {K L d : ℕ} (hK : 2 ≤ K) (α : Fin K → ℝ)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (n : ℕ) : ℝ :=
  let pairs := Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 ≠ p.2)
  have hne : pairs.Nonempty := by
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
    simp [pairs, Fin.ext_iff]
  pairs.inf' hne (fun p ↦ pairDivergence α hP μ n p.1 p.2)

/-- Definitional unfolding of `clsbmDivergence`. -/
theorem clsbmDivergence_def {K L d : ℕ} (hK : 2 ≤ K) (α : Fin K → ℝ)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    clsbmDivergence hK α hP μ n =
      (Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 ≠ p.2)).inf'
        ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩
        (fun p ↦ pairDivergence α hP μ n p.1 p.2) := by rfl

theorem clsbmDivergence_le_pairDivergence {K L d : ℕ} (hK : 2 ≤ K) (α : Fin K → ℝ)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (n : ℕ) {k₁ k₂ : Fin K} (hne : k₁ ≠ k₂) :
    clsbmDivergence hK α hP μ n ≤ pairDivergence α hP μ n k₁ k₂ := by
  rw [clsbmDivergence_def]
  exact Finset.inf'_le (fun p : Fin K × Fin K ↦ pairDivergence α hP μ n p.1 p.2)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (k₁, k₂), hne⟩)

end Papers.arxiv_2501_11139
