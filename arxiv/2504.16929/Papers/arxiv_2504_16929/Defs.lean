module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaden Alshammari, John Hershey, Axel
   Feldmann, William T. Freeman, Mark Hamilton, "I-Con: A Unifying Framework for Representation
   Learning", arXiv:2504.16929 (v1), https://arxiv.org/abs/2504.16929v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Core I-Con Loss Definitions and Measure-to-Discrete Bridge

Measure-theoretic and discrete Information Contrastive Learning (I-Con) KL-divergence objectives,
row-stochastic conditional kernel predicates, cross-entropy minus entropy decompositions, Gibbs'
inequality and zero-loss characterization, and exact equivalence between kernel-integrated
`InformationTheory.klDiv` and `InformationTheory.discreteKLDiv`.

## Main declarations

- `Papers.arxiv_2504_16929.iconMeasureLoss`, `iconMeasureLoss_def`, `iconMeasureLoss_nonneg`,
  `iconMeasureLoss_self`, `iconMeasureLoss_eq_klDiv_compProd`,
  `iconMeasureLoss_eq_zero_iff_ae_eq`, `iconMeasureLoss_const_right_eq`: measure-theoretic I-Con
  objective `∫⁻ i, D_KL(p(·|i) ‖ q(·|i)) ∂μ` over a base measure `μ` and Markov/finite kernels.
- `Papers.arxiv_2504_16929.IsRowStochasticCond`, `condProbToPMF`,
  `klDiv_condProbToPMF_eq_ofReal_discreteKLDiv`, `iconMeasureLoss_uniform_eq_ofReal_iconAvgLoss`:
  row-stochasticity, canonical `PMF` conversion, and exact bridge to `InformationTheory.klDiv`.
- `Papers.arxiv_2504_16929.iconDiscreteLoss`, `iconAvgLoss`, `iconCrossEntropy`,
  `iconAvgCrossEntropy`, `iconEntropy`, `iconAvgEntropy`,
  `iconDiscreteLoss_eq_crossEntropy_sub_entropy`, `iconAvgLoss_eq_avgCrossEntropy_sub_avgEntropy`,
  `iconDiscreteLoss_nonneg`, `iconAvgLoss_nonneg`, `iconDiscreteLoss_eq_zero_iff`: finite
  discrete I-Con losses, Gibbs' inequality, and uniqueness at zero divergence.

## Source correspondence

- Equation (1) and Section 3.1 of `sections/3-methods.tex` in
  `arXiv:2504.16929v1`.

## Formalization Notes

None in these shared foundational definitions.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2504_16929

section MeasureIConLoss

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Measure-theoretic I-Con loss `∫⁻ i, D_KL(p(·|i) ‖ q(·|i)) ∂μ` between supervisory kernel
`p` and learned kernel `q` over a base measure `μ`. -/
noncomputable def iconMeasureLoss (μ : Measure α) (p q : Kernel α β) : ℝ≥0∞ :=
  ∫⁻ i, InformationTheory.klDiv (p i) (q i) ∂μ

/-- Definitional unfolding of `iconMeasureLoss`. -/
lemma iconMeasureLoss_def (μ : Measure α) (p q : Kernel α β) :
    iconMeasureLoss μ p q = ∫⁻ i, InformationTheory.klDiv (p i) (q i) ∂μ := by rfl

/-- Nonnegativity of `iconMeasureLoss`. -/
lemma iconMeasureLoss_nonneg (μ : Measure α) (p q : Kernel α β) :
    0 ≤ iconMeasureLoss μ p q :=
  bot_le

/-- `iconMeasureLoss` vanishes when the supervisory and learned finite kernels coincide. -/
@[simp, grind =]
theorem iconMeasureLoss_self (μ : Measure α) (p : Kernel α β) [IsFiniteKernel p] :
    iconMeasureLoss μ p p = 0 := by
  simp [iconMeasureLoss_def]

/-- Exact joint-KL equivalence: for a finite measure `μ` and finite kernels `p, q` on countable or
countably generated spaces, `iconMeasureLoss μ p q = D_KL(μ ⊗ₘ p ‖ μ ⊗ₘ q)`. -/
theorem iconMeasureLoss_eq_klDiv_compProd [MeasurableSpace.CountableOrCountablyGenerated α β]
    (μ : Measure α) [IsFiniteMeasure μ] (p q : Kernel α β) [IsFiniteKernel p]
    [IsFiniteKernel q] :
    iconMeasureLoss μ p q = InformationTheory.klDiv (μ ⊗ₘ p) (μ ⊗ₘ q) :=
  (TauCeti.klDiv_compProd_right (μ := μ) (κ := p) (η := q)).symm

/-- For any measure `μ` and Markov kernels `p, q` on countable or countably generated
spaces, `iconMeasureLoss μ p q = 0` iff `p i = q i` for `μ`-almost every `i`. -/
theorem iconMeasureLoss_eq_zero_iff_ae_eq [MeasurableSpace.CountableOrCountablyGenerated α β]
    (μ : Measure α) (p q : Kernel α β) [IsMarkovKernel p] [IsMarkovKernel q] :
    iconMeasureLoss μ p q = 0 ↔ ∀ᵐ i ∂μ, p i = q i := by
  rw [iconMeasureLoss_def, lintegral_eq_zero_iff (Kernel.measurable_klDiv p q)]
  refine eventually_congr (Eventually.of_forall fun i ↦ ?_)
  simp [InformationTheory.klDiv_eq_zero_iff]

/-- When the learned kernel `q = Kernel.const α ν` is independent of the conditioning point `i`,
the I-Con loss decomposes as `I(μ, p) + D_KL(p ∘ₘ μ ‖ ν)`. -/
theorem iconMeasureLoss_const_right_eq [MeasurableSpace.CountableOrCountablyGenerated α β]
    (μ : Measure α) [IsProbabilityMeasure μ] (p : Kernel α β) [IsMarkovKernel p]
    (ν : Measure β) [IsProbabilityMeasure ν] :
    iconMeasureLoss μ p (Kernel.const α ν) =
      InformationTheory.channelMutualInfo μ p + InformationTheory.klDiv (p ∘ₘ μ) ν := by
  simpa only [iconMeasureLoss_def, Kernel.const_apply] using
    (InformationTheory.channelMutualInfo_add_klDiv_comp μ p ν).symm

end MeasureIConLoss

section DiscreteIConLoss

/-- Conditional row-stochasticity predicate on real-valued transition kernels `p : ι → κ → ℝ`:
every entry is nonnegative and every row sums to `1`. -/
def IsRowStochasticCond {ι κ : Type*} [Fintype κ] (p : ι → κ → ℝ) : Prop :=
  (∀ i j, 0 ≤ p i j) ∧ (∀ i, ∑ j, p i j = 1)

/-- Definitional unfolding of `IsRowStochasticCond`. -/
lemma isRowStochasticCond_def {ι κ : Type*} [Fintype κ] (p : ι → κ → ℝ) :
    IsRowStochasticCond p = ((∀ i j, 0 ≤ p i j) ∧ (∀ i, ∑ j, p i j = 1)) := by rfl

/-- Characterization of `IsRowStochasticCond`. -/
@[simp, grind =]
lemma isRowStochasticCond_iff {ι κ : Type*} [Fintype κ] (p : ι → κ → ℝ) :
    IsRowStochasticCond p ↔ (∀ i j, 0 ≤ p i j) ∧ (∀ i, ∑ j, p i j = 1) := by
  rw [isRowStochasticCond_def]

lemma IsRowStochasticCond.nonneg {ι κ : Type*} [Fintype κ] {p : ι → κ → ℝ}
    (hp : IsRowStochasticCond p) (i : ι) (j : κ) : 0 ≤ p i j :=
  ((isRowStochasticCond_iff p).mp hp).1 i j

lemma IsRowStochasticCond.sum_eq {ι κ : Type*} [Fintype κ] {p : ι → κ → ℝ}
    (hp : IsRowStochasticCond p) (i : ι) : ∑ j, p i j = 1 :=
  ((isRowStochasticCond_iff p).mp hp).2 i

lemma IsRowStochasticCond.le_one {ι κ : Type*} [Fintype κ] {p : ι → κ → ℝ}
    (hp : IsRowStochasticCond p) (i : ι) (j : κ) : p i j ≤ 1 := by
  have h1 := Finset.single_le_sum (fun k _ ↦ hp.nonneg i k) (Finset.mem_univ j)
  rwa [hp.sum_eq i] at h1

/-- Equivalence between `IsRowStochasticCond` on square matrices and Mathlib's
`Matrix.rowStochastic ℝ ι`. -/
theorem isRowStochasticCond_iff_mem_rowStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) :
    IsRowStochasticCond (fun i j ↦ P i j) ↔ P ∈ Matrix.rowStochastic ℝ ι := by
  rw [isRowStochasticCond_iff, Matrix.mem_rowStochastic_iff_sum]

/-- Convert a row of a row-stochastic conditional kernel into a canonical `PMF κ`. -/
noncomputable def condProbToPMF {ι κ : Type*} [Fintype κ] {p : ι → κ → ℝ}
    (hp : IsRowStochasticCond p) (i : ι) : PMF κ :=
  PMF.ofFintype (fun j ↦ ENNReal.ofReal (p i j)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hp.nonneg i j), hp.sum_eq i, ENNReal.ofReal_one])

/-- Pointwise evaluation of `condProbToPMF`. -/
@[simp, grind =]
lemma condProbToPMF_apply {ι κ : Type*} [Fintype κ] {p : ι → κ → ℝ}
    (hp : IsRowStochasticCond p) (i : ι) (j : κ) :
    condProbToPMF hp i j = ENNReal.ofReal (p i j) := by rfl

/-- Real-valued pointwise evaluation of `condProbToPMF`. -/
lemma toReal_condProbToPMF_apply {ι κ : Type*} [Fintype κ] {p : ι → κ → ℝ}
    (hp : IsRowStochasticCond p) (i : ι) (j : κ) :
    (condProbToPMF hp i j).toReal = p i j := by
  rw [condProbToPMF_apply, ENNReal.toReal_ofReal (hp.nonneg i j)]

/-- Bridge between measure-theoretic `InformationTheory.klDiv` on `condProbToPMF` and discrete
`InformationTheory.discreteKLDiv` when every `q i` is strictly positive. -/
theorem klDiv_condProbToPMF_eq_ofReal_discreteKLDiv {ι κ : Type*} [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] {p q : ι → κ → ℝ} (hp : IsRowStochasticCond p)
    (hq : IsRowStochasticCond q) (hq_pos : ∀ i j, 0 < q i j) (i : ι) :
    InformationTheory.klDiv (condProbToPMF hp i).toMeasure (condProbToPMF hq i).toMeasure =
      ENNReal.ofReal (InformationTheory.discreteKLDiv (p i) (q i)) := by
  have hν : ∀ j : κ, (condProbToPMF hq i).toMeasure {j} ≠ 0 := fun j ↦ by
    rw [PMF.toMeasure_apply_singleton _ j (measurableSet_singleton j), condProbToPMF_apply]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (hq_pos i j))
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hν]
  have hsum_p : (condProbToPMF hp i).toMeasure.real Set.univ = 1 := by simp
  have hsum_q : (condProbToPMF hq i).toMeasure.real Set.univ = 1 := by simp
  rw [hsum_p, hsum_q, InformationTheory.discreteKLDiv_eq_sum]
  congr 1
  have hterm : ∀ j : κ,
      (condProbToPMF hp i).toMeasure.real {j} *
          Real.log ((condProbToPMF hp i).toMeasure.real {j} /
            (condProbToPMF hq i).toMeasure.real {j}) =
        p i j * Real.log (p i j / q i j) := fun j ↦ by
    rw [Measure.real, (condProbToPMF hp i).toMeasure_apply_singleton j (measurableSet_singleton j),
      Measure.real, (condProbToPMF hq i).toMeasure_apply_singleton j (measurableSet_singleton j),
      toReal_condProbToPMF_apply, toReal_condProbToPMF_apply]
  simp_rw [hterm]
  ring

section Sums

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Summed discrete I-Con loss `∑ i, D_KL(p(·|i) ‖ q(·|i))` built on
`InformationTheory.discreteKLDiv`. -/
noncomputable def iconDiscreteLoss (p q : ι → κ → ℝ) : ℝ :=
  ∑ i : ι, InformationTheory.discreteKLDiv (p i) (q i)

/-- Definitional unfolding of `iconDiscreteLoss`. -/
lemma iconDiscreteLoss_def (p q : ι → κ → ℝ) :
    iconDiscreteLoss p q = ∑ i : ι, InformationTheory.discreteKLDiv (p i) (q i) := by rfl

/-- Explicit double-sum expansion of `iconDiscreteLoss`. -/
theorem iconDiscreteLoss_eq_sum (p q : ι → κ → ℝ) :
    iconDiscreteLoss p q = ∑ i : ι, ∑ j : κ, p i j * Real.log (p i j / q i j) := by
  rw [iconDiscreteLoss_def]
  exact Finset.sum_congr rfl fun i _ ↦ InformationTheory.discreteKLDiv_eq_sum (p i) (q i)

/-- `iconDiscreteLoss p p = 0`. -/
@[simp, grind =]
theorem iconDiscreteLoss_self (p : ι → κ → ℝ) : iconDiscreteLoss p p = 0 := by
  simp [iconDiscreteLoss_def]

/-- Uniformly averaged discrete I-Con loss `|ι|⁻¹ * ∑ i, D_KL(p(·|i) ‖ q(·|i))`. -/
noncomputable def iconAvgLoss (p q : ι → κ → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * iconDiscreteLoss p q

/-- Definitional unfolding of `iconAvgLoss`. -/
lemma iconAvgLoss_def (p q : ι → κ → ℝ) :
    iconAvgLoss p q = (Fintype.card ι : ℝ)⁻¹ * iconDiscreteLoss p q := by rfl

/-- Summed discrete conditional cross-entropy `∑ i, ∑ j, -p(j|i) * log q(j|i)`. -/
noncomputable def iconCrossEntropy (p q : ι → κ → ℝ) : ℝ :=
  ∑ i : ι, ∑ j : κ, -(p i j) * Real.log (q i j)

/-- Definitional unfolding of `iconCrossEntropy`. -/
lemma iconCrossEntropy_def (p q : ι → κ → ℝ) :
    iconCrossEntropy p q = ∑ i : ι, ∑ j : κ, -(p i j) * Real.log (q i j) := by rfl

/-- Uniformly averaged discrete conditional cross-entropy `|ι|⁻¹ * iconCrossEntropy p q`. -/
noncomputable def iconAvgCrossEntropy (p q : ι → κ → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * iconCrossEntropy p q

/-- Definitional unfolding of `iconAvgCrossEntropy`. -/
lemma iconAvgCrossEntropy_def (p q : ι → κ → ℝ) :
    iconAvgCrossEntropy p q = (Fintype.card ι : ℝ)⁻¹ * iconCrossEntropy p q := by rfl

/-- Summed discrete conditional Shannon entropy `∑ i, ∑ j, -p(j|i) * log p(j|i)`. -/
noncomputable def iconEntropy (p : ι → κ → ℝ) : ℝ :=
  ∑ i : ι, ∑ j : κ, -(p i j) * Real.log (p i j)

/-- Definitional unfolding of `iconEntropy`. -/
lemma iconEntropy_def (p : ι → κ → ℝ) :
    iconEntropy p = ∑ i : ι, ∑ j : κ, -(p i j) * Real.log (p i j) := by rfl

/-- Uniformly averaged discrete conditional Shannon entropy `|ι|⁻¹ * iconEntropy p`. -/
noncomputable def iconAvgEntropy (p : ι → κ → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * iconEntropy p

/-- Definitional unfolding of `iconAvgEntropy`. -/
lemma iconAvgEntropy_def (p : ι → κ → ℝ) :
    iconAvgEntropy p = (Fintype.card ι : ℝ)⁻¹ * iconEntropy p := by rfl

/-- At `q = p`, `iconCrossEntropy p p = iconEntropy p`. -/
@[simp, grind =]
theorem iconCrossEntropy_self (p : ι → κ → ℝ) : iconCrossEntropy p p = iconEntropy p := by
  rw [iconCrossEntropy_def, iconEntropy_def]

/-- **Cross-entropy minus entropy decomposition** of `iconDiscreteLoss`: whenever `supp(p i) ⊆
supp(q i)` for all `i`, `iconDiscreteLoss p q = iconCrossEntropy p q - iconEntropy p`. -/
theorem iconDiscreteLoss_eq_crossEntropy_sub_entropy {p q : ι → κ → ℝ}
    (hsupp : ∀ i j, q i j = 0 → p i j = 0) :
    iconDiscreteLoss p q = iconCrossEntropy p q - iconEntropy p := by
  rw [iconDiscreteLoss_eq_sum, iconCrossEntropy_def, iconEntropy_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hp0 : p i j = 0
  · simp [hp0]
  · have hq0 : q i j ≠ 0 := fun hq ↦ hp0 (hsupp i j hq)
    rw [Real.log_div hp0 hq0]
    ring

/-- Averaged cross-entropy decomposition of `iconAvgLoss`. -/
theorem iconAvgLoss_eq_avgCrossEntropy_sub_avgEntropy {p q : ι → κ → ℝ}
    (hsupp : ∀ i j, q i j = 0 → p i j = 0) :
    iconAvgLoss p q = iconAvgCrossEntropy p q - iconAvgEntropy p := by
  rw [iconAvgLoss_def, iconAvgCrossEntropy_def, iconAvgEntropy_def,
    iconDiscreteLoss_eq_crossEntropy_sub_entropy hsupp]
  ring

/-- **Gibbs' inequality for `iconDiscreteLoss`**: for row-stochastic `p, q` with `supp(p i) ⊆
supp(q i)`, `0 ≤ iconDiscreteLoss p q`. -/
theorem iconDiscreteLoss_nonneg {p q : ι → κ → ℝ} (hp : IsRowStochasticCond p)
    (hq : IsRowStochasticCond q) (hsupp : ∀ i j, q i j = 0 → p i j = 0) :
    0 ≤ iconDiscreteLoss p q :=
  Finset.sum_nonneg fun i _ ↦
    InformationTheory.discreteKLDiv_nonneg (hp.nonneg i) (hq.nonneg i) (hp.sum_eq i) (hq.sum_eq i)
      (hsupp i)

/-- **Gibbs' inequality for `iconAvgLoss`**. -/
theorem iconAvgLoss_nonneg {p q : ι → κ → ℝ} (hp : IsRowStochasticCond p)
    (hq : IsRowStochasticCond q) (hsupp : ∀ i j, q i j = 0 → p i j = 0) :
    0 ≤ iconAvgLoss p q :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (iconDiscreteLoss_nonneg hp hq hsupp)

/-- Exact zero characterization of `iconDiscreteLoss` on row-stochastic conditional kernels:
`iconDiscreteLoss p q = 0 ↔ p = q`. -/
theorem iconDiscreteLoss_eq_zero_iff {p q : ι → κ → ℝ} (hp : IsRowStochasticCond p)
    (hq : IsRowStochasticCond q) (hsupp : ∀ i j, q i j = 0 → p i j = 0) :
    iconDiscreteLoss p q = 0 ↔ p = q := by
  constructor
  · intro hzero
    have hrow : ∀ i : ι, InformationTheory.discreteKLDiv (p i) (q i) = 0 := fun i ↦ by
      rw [iconDiscreteLoss_def, Finset.sum_eq_zero_iff_of_nonneg] at hzero
      · exact hzero i (Finset.mem_univ i)
      · intro k _
        exact InformationTheory.discreteKLDiv_nonneg (hp.nonneg k) (hq.nonneg k) (hp.sum_eq k)
          (hq.sum_eq k) (hsupp k)
    ext i j
    have hdiff : ∑ k : κ, (p i k * Real.log (p i k / q i k) - (p i k - q i k)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← InformationTheory.discreteKLDiv_eq_sum,
        hrow i, hp.sum_eq i, hq.sum_eq i]
      ring
    have hterm_nn : ∀ k ∈ (Finset.univ : Finset κ),
        0 ≤ p i k * Real.log (p i k / q i k) - (p i k - q i k) := fun k _ ↦ by
      by_cases hp0 : p i k = 0
      · simp [hp0, hq.nonneg i k]
      · have hp_pos : 0 < p i k := lt_of_le_of_ne (hp.nonneg i k) (Ne.symm hp0)
        have hq_pos : 0 < q i k :=
          lt_of_le_of_ne (hq.nonneg i k) (Ne.symm (fun hq0 ↦ hp0 (hsupp i k hq0)))
        have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
        rw [show Real.log (q i k / p i k) = -Real.log (p i k / q i k) by
          rw [← inv_div, Real.log_inv]] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
        have hsimp : p i k * (q i k / p i k - 1) = q i k - p i k := by
          field_simp [hp_pos.ne']
        linarith
    have hj := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hdiff j (Finset.mem_univ j)
    by_cases hp0 : p i j = 0
    · by_contra hne
      have hq_pos : 0 < q i j := lt_of_le_of_ne (hq.nonneg i j) (by simpa [hp0] using hne)
      simp [hp0] at hj
      linarith
    · have hp_pos : 0 < p i j := lt_of_le_of_ne (hp.nonneg i j) (Ne.symm hp0)
      have hq_pos : 0 < q i j :=
        lt_of_le_of_ne (hq.nonneg i j) (Ne.symm (fun hq0 ↦ hp0 (hsupp i j hq0)))
      by_contra hne
      have hdiv_ne : q i j / p i j ≠ 1 := by
        intro h1
        apply hne
        exact ((div_eq_one_iff_eq hp_pos.ne').mp h1).symm
      have hlt := Real.log_lt_sub_one_of_pos (div_pos hq_pos hp_pos) hdiv_ne
      rw [show Real.log (q i j / p i j) = -Real.log (p i j / q i j) by
        rw [← inv_div, Real.log_inv]] at hlt
      have hmul := mul_lt_mul_of_pos_left hlt hp_pos
      have hsimp : p i j * (q i j / p i j - 1) = q i j - p i j := by
        field_simp [hp_pos.ne']
      linarith
  · intro hpq
    subst hpq
    exact iconDiscreteLoss_self p

end Sums

end DiscreteIConLoss

section MeasureDiscreteBridge

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [MeasurableSpace κ] [MeasurableSingletonClass κ]

/-- Measure-theoretic I-Con loss with uniform empirical measure `PMF.uniformFintype ι` and Markov
kernels induced by row-stochastic transition arrays `p, q` (with `q > 0`) equals `ENNReal.ofReal`
of `iconAvgLoss p q`. -/
theorem iconMeasureLoss_uniform_eq_ofReal_iconAvgLoss [Nonempty ι] {p q : ι → κ → ℝ}
    (hp : IsRowStochasticCond p) (hq : IsRowStochasticCond q) (hq_pos : ∀ i j, 0 < q i j) :
    let μ : Measure ι := (PMF.uniformFintype ι).toMeasure
    let pK : Kernel ι κ := Kernel.ofFunOfCountable fun i ↦ (condProbToPMF hp i).toMeasure
    let qK : Kernel ι κ := Kernel.ofFunOfCountable fun i ↦ (condProbToPMF hq i).toMeasure
    iconMeasureLoss μ pK qK = ENNReal.ofReal (iconAvgLoss p q) := by
  intro μ pK qK
  rw [iconMeasureLoss_def, lintegral_fintype]
  have hterm : ∀ i : ι,
      InformationTheory.klDiv (pK i) (qK i) * μ {i} =
        ENNReal.ofReal ((Fintype.card ι : ℝ)⁻¹ * InformationTheory.discreteKLDiv (p i) (q i)) := by
    intro i
    have hpK : pK i = (condProbToPMF hp i).toMeasure := rfl
    have hqK : qK i = (condProbToPMF hq i).toMeasure := rfl
    have hkl : InformationTheory.klDiv (pK i) (qK i) =
        ENNReal.ofReal (InformationTheory.discreteKLDiv (p i) (q i)) := by
      rw [hpK, hqK]
      exact klDiv_condProbToPMF_eq_ofReal_discreteKLDiv hp hq hq_pos i
    have hμ : μ {i} = ENNReal.ofReal (Fintype.card ι : ℝ)⁻¹ := by
      rw [PMF.toMeasure_apply_singleton _ i (measurableSet_singleton i), PMF.uniformFintype_apply,
        ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos), ENNReal.ofReal_natCast]
    have hkl_nn : 0 ≤ InformationTheory.discreteKLDiv (p i) (q i) :=
      InformationTheory.discreteKLDiv_nonneg (hp.nonneg i) (hq.nonneg i) (hp.sum_eq i)
        (hq.sum_eq i) (fun j hq0 ↦ absurd hq0 (hq_pos i j).ne')
    rw [hkl, hμ, mul_comm, ← ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _))]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg]
  · rw [← Finset.mul_sum, iconAvgLoss_def, iconDiscreteLoss_def]
  · intro i _
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (InformationTheory.discreteKLDiv_nonneg (hp.nonneg i) (hq.nonneg i) (hp.sum_eq i)
        (hq.sum_eq i) (fun j hq0 ↦ absurd hq0 (hq_pos i j).ne'))

end MeasureDiscreteBridge

end Papers.arxiv_2504_16929
