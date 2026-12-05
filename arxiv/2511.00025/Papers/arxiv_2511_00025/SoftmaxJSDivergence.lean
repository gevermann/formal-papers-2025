module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadisetty Sai Yashwanth, "On the Structure
   of Floating-Point Noise in Batch-Invariant GPU Matrix Multiplication", arXiv:2511.00025,
   https://arxiv.org/abs/2511.00025. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import TauCeti.Probability.Distributions.Categorical.Basic
public import TauCeti.InformationTheory.KullbackLeibler.Finite

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Softmax Categorical Distributions and Jensen–Shannon Divergence

This module formalizes the softmax probability map, categorical output distributions, pointwise
and expected Jensen–Shannon divergence $E[D_{\mathrm{JS}}]$, empirical multi-trial divergence,
and total-variation stability bounds from Tadisetty Sai Yashwanth's preprint
*"On the Structure of Floating-Point Noise in Batch-Invariant GPU Matrix Multiplication"*
(`arXiv:2511.00025`), proved under standard Lean axioms.

## Main declarations

* `logitSoftmax`, `logitSoftmax_apply`, `logitSoftmax_nonneg`, `logitSoftmax_pos`,
  `sum_logitSoftmax`, `logitSoftmax_add_const`, `continuous_logitSoftmax`: softmax probability
  weights on finite logit vectors, positivity, normalization, constant-shift invariance, and
  continuity.
* `logitSoftmaxSimplex`, `logitSoftmaxSimplex_weights`, `softmaxMeasure`,
  `isProbabilityMeasure_softmaxMeasure`, `softmaxMeasure_singleton`,
  `softmaxMeasure_real_singleton`, `softmaxMeasure_add_const`, `continuous_softmaxMeasure`:
  standard-simplex embedding, categorical probability measure on `Fin K`, singleton mass formulas,
  shift invariance, and weak continuity.
* `softmaxJSDiv`, `softmaxJSDiv_def`, `ofReal_softmaxJSDiv`, `softmaxJSDiv_nonneg`,
  `softmaxJSDiv_comm`, `softmaxJSDiv_self`, `softmaxJSDiv_le_log_two`, `softmaxJSDiv_lt_log_two`,
  `softmaxJSDiv_add_const`, `softmaxJSDiv_eq_zero_iff`, `softmaxJSDiv_pos_of_not_shift`,
  `softmaxJSDiv_eq_sum`, `etvDist_softmax_sq_le_eight_mul_softmaxJSDiv`,
  `tvDist_softmax_sq_le_eight_mul_softmaxJSDiv`, `continuous_softmaxJSDiv`,
  `exists_softmaxJSDiv_pos_lt_log_two`: pointwise Jensen–Shannon divergence between softmax
  distributions, strict $\log 2$ upper bound, exact shift-invariance and vanishing
  characterization, explicit log-ratio sum formula, Pinsker total-variation bounds, joint
  continuity, and non-vacuity attainment witness.
* `expectedSoftmaxJSDiv`, `expectedSoftmaxJSDiv_def`, `empiricalSoftmaxJSDiv`,
  `empiricalSoftmaxJSDiv_def`, `integrable_softmaxJSDiv`, `expectedSoftmaxJSDiv_nonneg`,
  `expectedSoftmaxJSDiv_lt_log_two`, `expectedSoftmaxJSDiv_le_log_two`,
  `expectedSoftmaxJSDiv_add_const`, `expectedSoftmaxJSDiv_eq_zero_iff_ae_shift`,
  `expectedSoftmaxJSDiv_pos_of_nonuniform_event`, `empiricalSoftmaxJSDiv_nonneg`,
  `empiricalSoftmaxJSDiv_le_log_two`, `empiricalSoftmaxJSDiv_lt_log_two`,
  `empiricalSoftmaxJSDiv_add_const`, `empiricalSoftmaxJSDiv_eq_zero_iff`,
  `empiricalSoftmaxJSDiv_pos_of_exists_nonuniform`,
  `empiricalSoftmaxJSDiv_eq_expectedSoftmaxJSDiv`: expected and empirical Jensen–Shannon
  divergence across trials, integrability, bounds, vanishing criteria, and empirical measure
  bridge.

## Source correspondence

* Section 3.3 (Evaluation Metrics: Expected Jensen–Shannon Divergence $E[D_{\mathrm{JS}}]$).
* Section 4 (Distributional Divergence between single-input and batched softmax outputs).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace Papers.arxiv_2511_00025

/-! ### Softmax Weights & Categorical Probability Measure -/

/-- Softmax probability weights over `Fin K` induced by a real logit vector `y : Fin K → ℝ`. -/
noncomputable def logitSoftmax {K : ℕ} (y : Fin K → ℝ) : Fin K → ℝ :=
  Finset.softmax Finset.univ y

/-- Coordinatewise evaluation of `logitSoftmax`. -/
@[simp, grind =]
theorem logitSoftmax_apply {K : ℕ} (y : Fin K → ℝ) (i : Fin K) :
    logitSoftmax y i = Real.exp (y i) / ∑ j : Fin K, Real.exp (y j) :=
  rfl

/-- Every coordinate of `logitSoftmax y` is nonnegative. -/
theorem logitSoftmax_nonneg {K : ℕ} (y : Fin K → ℝ) (i : Fin K) :
    0 ≤ logitSoftmax y i :=
  Finset.softmax_nonneg Finset.univ y i

/-- For `0 < K`, every coordinate of `logitSoftmax y` is strictly positive. -/
theorem logitSoftmax_pos {K : ℕ} (hK : 0 < K) (y : Fin K → ℝ) (i : Fin K) :
    0 < logitSoftmax y i :=
  Finset.softmax_pos ⟨⟨0, hK⟩, Finset.mem_univ _⟩ y i

/-- For `0 < K`, the softmax weights `logitSoftmax y` sum to `1`. -/
theorem sum_logitSoftmax {K : ℕ} (hK : 0 < K) (y : Fin K → ℝ) :
    ∑ i : Fin K, logitSoftmax y i = 1 :=
  Finset.sum_softmax ⟨⟨0, hK⟩, Finset.mem_univ _⟩ y

/-- For `0 < K`, adding a uniform constant `c` to every logit leaves `logitSoftmax` invariant. -/
theorem logitSoftmax_add_const {K : ℕ} (hK : 0 < K) (y : Fin K → ℝ) (c : ℝ) :
    logitSoftmax (fun i ↦ y i + c) = logitSoftmax y := by
  have hpos : 0 < ∑ j : Fin K, Real.exp (y j) :=
    Finset.sum_exp_pos ⟨⟨0, hK⟩, Finset.mem_univ _⟩ y
  ext i
  rw [logitSoftmax_apply, logitSoftmax_apply, div_eq_div_iff
    (Finset.sum_exp_pos ⟨⟨0, hK⟩, Finset.mem_univ _⟩ _).ne' hpos.ne']
  simp_rw [Real.exp_add, ← Finset.sum_mul]
  ring

private lemma continuous_finset_sum' {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The softmax map `logitSoftmax : (Fin K → ℝ) → Fin K → ℝ` is continuous. -/
@[fun_prop]
theorem continuous_logitSoftmax {K : ℕ} :
    Continuous (logitSoftmax (K := K)) := by
  refine continuous_pi fun i ↦ ?_
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · exact i.elim0
  · simp_rw [logitSoftmax_apply]
    refine Continuous.div ?_ ?_ fun y ↦
      (Finset.sum_exp_pos ⟨⟨0, hK⟩, Finset.mem_univ _⟩ y).ne'
    · exact Real.continuous_exp.comp (continuous_apply i)
    · exact continuous_finset_sum' Finset.univ _ fun j _ ↦
        Real.continuous_exp.comp (continuous_apply j)

/-- For `0 < K`, the point in the standard simplex `Convexity.StdSimplex ℝ≥0 (Fin K)` whose
weights are given by `logitSoftmax y`. -/
noncomputable def logitSoftmaxSimplex {K : ℕ} (hK : 0 < K) (y : Fin K → ℝ) :
    Convexity.StdSimplex ℝ≥0 (Fin K) where
  weights := Finsupp.equivFunOnFinite.symm fun i ↦ Real.toNNReal (logitSoftmax y i)
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    have hwt :
        (fun i : Fin K ↦
          (Finsupp.equivFunOnFinite.symm (fun j ↦ Real.toNNReal (logitSoftmax y j)) i : ℝ)) =
          logitSoftmax y := by
      ext i
      rw [← Real.coe_toNNReal (logitSoftmax y i) (logitSoftmax_nonneg y i)]
      exact congrArg NNReal.toReal
        (congrFun (Finsupp.equivFunOnFinite.apply_symm_apply
          (fun j ↦ Real.toNNReal (logitSoftmax y j))) i)
    ext
    push_cast
    rw [hwt]
    exact sum_logitSoftmax hK y

/-- Coordinatewise real weight of `logitSoftmaxSimplex hK y`. -/
@[simp, grind =]
theorem logitSoftmaxSimplex_weights {K : ℕ} (hK : 0 < K) (y : Fin K → ℝ) (i : Fin K) :
    ((logitSoftmaxSimplex hK y).weights i : ℝ) = logitSoftmax y i := by
  rw [← Real.coe_toNNReal (logitSoftmax y i) (logitSoftmax_nonneg y i)]
  exact congrArg NNReal.toReal
    (congrFun (Finsupp.equivFunOnFinite.apply_symm_apply
      (fun j ↦ Real.toNNReal (logitSoftmax y j))) i)

/-- Categorical probability measure on `Fin K` induced by the softmax weights of `y`. -/
noncomputable def softmaxMeasure {K : ℕ} (hK : 0 < K) (y : Fin K → ℝ) : Measure (Fin K) :=
  TauCeti.Probability.categoricalMeasure (logitSoftmaxSimplex hK y)

/-- For `0 < K`, `softmaxMeasure hK y` is a probability measure on `Fin K`. -/
instance isProbabilityMeasure_softmaxMeasure {K : ℕ} (hK : 0 < K) (y : Fin K → ℝ) :
    IsProbabilityMeasure (softmaxMeasure hK y) :=
  TauCeti.Probability.isProbabilityMeasure_categoricalMeasure (logitSoftmaxSimplex hK y)

/-- Singleton `ℝ≥0∞`-mass of category `i` under `softmaxMeasure hK y`. -/
@[simp, grind =]
theorem softmaxMeasure_singleton {K : ℕ} (hK : 0 < K) (y : Fin K → ℝ) (i : Fin K) :
    softmaxMeasure hK y {i} = ENNReal.ofReal (logitSoftmax y i) := by
  rw [softmaxMeasure, TauCeti.Probability.categoricalMeasure_singleton,
    ← ENNReal.ofReal_coe_nnreal, logitSoftmaxSimplex_weights]

/-- Singleton real mass of category `i` under `softmaxMeasure hK y`. -/
@[simp, grind =]
theorem softmaxMeasure_real_singleton {K : ℕ} (hK : 0 < K) (y : Fin K → ℝ) (i : Fin K) :
    (softmaxMeasure hK y).real {i} = logitSoftmax y i := by
  rw [softmaxMeasure, TauCeti.Probability.categoricalMeasure_real_singleton,
    logitSoftmaxSimplex_weights]

/-- Adding a uniform constant `c` to every logit leaves `softmaxMeasure` invariant. -/
theorem softmaxMeasure_add_const {K : ℕ} (hK : 0 < K) (y : Fin K → ℝ) (c : ℝ) :
    softmaxMeasure hK (fun i ↦ y i + c) = softmaxMeasure hK y := by
  refine Measure.ext_of_singleton fun i ↦ ?_
  rw [softmaxMeasure_singleton, softmaxMeasure_singleton, logitSoftmax_add_const hK y c]

private lemma continuous_logitSoftmaxSimplex {K : ℕ} (hK : 0 < K) :
    Continuous (logitSoftmaxSimplex hK) := by
  rw [Convexity.StdSimplex.continuous_iff_toFun_comp_weights_nnreal, continuous_pi_iff]
  intro i
  have hwt : (fun y : Fin K → ℝ ↦ (logitSoftmaxSimplex hK y).weights i) =
      fun y ↦ Real.toNNReal (logitSoftmax y i) := by
    ext y
    exact congrArg NNReal.toReal
      (congrFun (Finsupp.equivFunOnFinite.apply_symm_apply
        (fun j ↦ Real.toNNReal (logitSoftmax y j))) i)
  rw [hwt]
  exact continuous_real_toNNReal.comp ((continuous_apply i).comp continuous_logitSoftmax)

/-- The map sending a logit vector `y : Fin K → ℝ` to the probability measure
`(softmaxMeasure hK y).toProbabilityMeasure` is weakly continuous. -/
@[fun_prop]
theorem continuous_softmaxMeasure {K : ℕ} (hK : 0 < K) :
    Continuous fun y : Fin K → ℝ ↦ (softmaxMeasure hK y).toProbabilityMeasure :=
  (continuous_logitSoftmaxSimplex hK).categoricalMeasure

/-! ### Pointwise Jensen–Shannon Divergence Between Softmax Outputs -/

/-- Pointwise Jensen–Shannon divergence $D_{\mathrm{JS}}(\mathrm{Softmax}(y) \Vert
\mathrm{Softmax}(\tilde{y}))$ between the categorical distributions induced by `y` and `yTilde`. -/
noncomputable def softmaxJSDiv {K : ℕ} (hK : 0 < K) (y yTilde : Fin K → ℝ) : ℝ :=
  (InformationTheory.jensenShannonDiv (softmaxMeasure hK y) (softmaxMeasure hK yTilde)).toReal

/-- Definitional expansion of `softmaxJSDiv`. -/
theorem softmaxJSDiv_def {K : ℕ} (hK : 0 < K) (y yTilde : Fin K → ℝ) :
    softmaxJSDiv hK y yTilde =
      (InformationTheory.jensenShannonDiv
        (softmaxMeasure hK y) (softmaxMeasure hK yTilde)).toReal :=
  rfl

/-- Embedding `softmaxJSDiv hK y yTilde` into `ℝ≥0∞` recovers
`InformationTheory.jensenShannonDiv (softmaxMeasure hK y) (softmaxMeasure hK yTilde)`. -/
@[simp]
theorem ofReal_softmaxJSDiv {K : ℕ} (hK : 0 < K) (y yTilde : Fin K → ℝ) :
    ENNReal.ofReal (softmaxJSDiv hK y yTilde) =
      InformationTheory.jensenShannonDiv (softmaxMeasure hK y) (softmaxMeasure hK yTilde) :=
  ENNReal.ofReal_toReal InformationTheory.jensenShannonDiv_ne_top

/-- Pointwise softmax Jensen–Shannon divergence is nonnegative. -/
theorem softmaxJSDiv_nonneg {K : ℕ} (hK : 0 < K) (y yTilde : Fin K → ℝ) :
    0 ≤ softmaxJSDiv hK y yTilde :=
  ENNReal.toReal_nonneg

/-- Pointwise softmax Jensen–Shannon divergence is symmetric in `y` and `yTilde`. -/
theorem softmaxJSDiv_comm {K : ℕ} (hK : 0 < K) (y yTilde : Fin K → ℝ) :
    softmaxJSDiv hK y yTilde = softmaxJSDiv hK yTilde y := by
  rw [softmaxJSDiv_def, softmaxJSDiv_def, InformationTheory.jensenShannonDiv_comm]

/-- Pointwise softmax Jensen–Shannon divergence vanishes when `yTilde = y`. -/
@[simp]
theorem softmaxJSDiv_self {K : ℕ} (hK : 0 < K) (y : Fin K → ℝ) :
    softmaxJSDiv hK y y = 0 := by
  simp [softmaxJSDiv_def]

/-- Pointwise softmax Jensen–Shannon divergence is invariant under independent constant shifts
added to `y` and `yTilde`. -/
theorem softmaxJSDiv_add_const {K : ℕ} (hK : 0 < K) (y yTilde : Fin K → ℝ) (c₁ c₂ : ℝ) :
    softmaxJSDiv hK (fun i ↦ y i + c₁) (fun i ↦ yTilde i + c₂) =
      softmaxJSDiv hK y yTilde := by
  rw [softmaxJSDiv_def, softmaxJSDiv_def, softmaxMeasure_add_const hK y c₁,
    softmaxMeasure_add_const hK yTilde c₂]

/-- Pointwise softmax Jensen–Shannon divergence vanishes if and only if `yTilde` differs from `y`
by a coordinatewise constant shift. -/
theorem softmaxJSDiv_eq_zero_iff {K : ℕ} (hK : 0 < K) (y yTilde : Fin K → ℝ) :
    softmaxJSDiv hK y yTilde = 0 ↔ ∃ c : ℝ, ∀ i : Fin K, yTilde i = y i + c := by
  rw [softmaxJSDiv_def, ENNReal.toReal_eq_zero_iff,
    or_iff_left InformationTheory.jensenShannonDiv_ne_top,
    InformationTheory.jensenShannonDiv_eq_zero_iff]
  constructor
  · intro hmeas
    have hsoft : ∀ i : Fin K, logitSoftmax y i = logitSoftmax yTilde i := fun i ↦ by
      rw [← softmaxMeasure_real_singleton hK y i,
        ← softmaxMeasure_real_singleton hK yTilde i, hmeas]
    have hS₁ : (∑ j : Fin K, Real.exp (y j)) ≠ 0 :=
      (Finset.sum_exp_pos ⟨⟨0, hK⟩, Finset.mem_univ _⟩ y).ne'
    have hS₂ : (∑ j : Fin K, Real.exp (yTilde j)) ≠ 0 :=
      (Finset.sum_exp_pos ⟨⟨0, hK⟩, Finset.mem_univ _⟩ yTilde).ne'
    let i₀ : Fin K := ⟨0, hK⟩
    refine ⟨yTilde i₀ - y i₀, fun i ↦ Real.exp_injective ?_⟩
    have hi : Real.exp (y i) * ∑ j : Fin K, Real.exp (yTilde j) =
        Real.exp (yTilde i) * ∑ j : Fin K, Real.exp (y j) := by
      simpa [logitSoftmax_apply, div_eq_div_iff hS₁ hS₂] using hsoft i
    have hi₀ : Real.exp (y i₀) * ∑ j : Fin K, Real.exp (yTilde j) =
        Real.exp (yTilde i₀) * ∑ j : Fin K, Real.exp (y j) := by
      simpa [logitSoftmax_apply, div_eq_div_iff hS₁ hS₂] using hsoft i₀
    have hexp_i₀ : Real.exp (y i₀) ≠ 0 := Real.exp_ne_zero _
    rw [Real.exp_add, Real.exp_sub]
    apply mul_right_cancel₀ (mul_ne_zero hS₁ hexp_i₀)
    calc
      Real.exp (yTilde i) * ((∑ j : Fin K, Real.exp (y j)) * Real.exp (y i₀))
        = (Real.exp (yTilde i) * ∑ j : Fin K, Real.exp (y j)) * Real.exp (y i₀) := by ring
      _ = Real.exp (y i) * (Real.exp (y i₀) * ∑ j : Fin K, Real.exp (yTilde j)) := by
          rw [← hi]; ring
      _ = Real.exp (y i) * (Real.exp (yTilde i₀) * ∑ j : Fin K, Real.exp (y j)) := by
          rw [hi₀]
      _ = Real.exp (y i) * (Real.exp (yTilde i₀) / Real.exp (y i₀)) *
            ((∑ j : Fin K, Real.exp (y j)) * Real.exp (y i₀)) := by
          field_simp
  · rintro ⟨c, hc⟩
    have hy : yTilde = fun i ↦ y i + c := funext hc
    rw [hy, softmaxMeasure_add_const]

/-- Whenever `yTilde` is not a uniform constant shift of `y`, `softmaxJSDiv hK y yTilde` is
strictly positive. -/
theorem softmaxJSDiv_pos_of_not_shift {K : ℕ} (hK : 0 < K) (y yTilde : Fin K → ℝ)
    (h : ¬ ∃ c : ℝ, ∀ i : Fin K, yTilde i = y i + c) :
    0 < softmaxJSDiv hK y yTilde :=
  lt_of_le_of_ne (softmaxJSDiv_nonneg hK y yTilde)
    (Ne.symm ((softmaxJSDiv_eq_zero_iff hK y yTilde).not.mpr h))

private lemma isProbabilityMeasure_midpoint {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure ((2⁻¹ : ℝ≥0) • μ + (2⁻¹ : ℝ≥0) • ν) := by
  constructor
  have h2 : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by ext; norm_num
  simp only [add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul,
    measure_univ, mul_one, ← ENNReal.coe_add, h2, ENNReal.coe_one]

private lemma klDiv_softmaxMeasure_midpoint {K : ℕ} (hK : 0 < K) (y yTilde : Fin K → ℝ) :
    let m : Measure (Fin K) :=
      (2⁻¹ : ℝ≥0) • softmaxMeasure hK y + (2⁻¹ : ℝ≥0) • softmaxMeasure hK yTilde
    InformationTheory.klDiv (softmaxMeasure hK y) m =
      ENNReal.ofReal
        (∑ i : Fin K, logitSoftmax y i *
          Real.log (logitSoftmax y i / ((logitSoftmax y i + logitSoftmax yTilde i) / 2))) := by
  intro m
  have hm_prob : IsProbabilityMeasure m :=
    isProbabilityMeasure_midpoint (softmaxMeasure hK y) (softmaxMeasure hK yTilde)
  have hm_ne : ∀ i : Fin K, m {i} ≠ 0 := by
    intro i
    have hpos : 0 < m {i} := by
      simp only [m, add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul,
        softmaxMeasure_singleton]
      exact add_pos_of_pos_of_nonneg
        (ENNReal.mul_pos (by norm_num) (ENNReal.ofReal_pos.mpr (logitSoftmax_pos hK y i)).ne')
        zero_le
    exact hpos.ne'
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hm_ne, probReal_univ, probReal_univ,
    add_sub_cancel_right]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [softmaxMeasure_real_singleton]
  have hm_real : m.real {i} = (logitSoftmax y i + logitSoftmax yTilde i) / 2 := by
    simp only [m, measureReal_def, add_apply, smul_apply, ENNReal.smul_def,
      smul_eq_mul, softmaxMeasure_singleton]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)]
    simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_ofNat,
      ENNReal.toReal_ofReal (logitSoftmax_nonneg y i),
      ENNReal.toReal_ofReal (logitSoftmax_nonneg yTilde i)]
    ring
  rw [hm_real]

private lemma sum_softmax_mul_log_div_midpoint_nonneg {K : ℕ} (hK : 0 < K)
    (y yTilde : Fin K → ℝ) :
    0 ≤ ∑ i : Fin K, logitSoftmax y i *
      Real.log (logitSoftmax y i / ((logitSoftmax y i + logitSoftmax yTilde i) / 2)) := by
  have hs : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have hle := InformationTheory.sum_mul_log_div_le hs
    (a := logitSoftmax y) (b := fun i ↦ (logitSoftmax y i + logitSoftmax yTilde i) / 2)
    (fun i _ ↦ logitSoftmax_nonneg y i)
    (fun i _ ↦ div_pos (add_pos (logitSoftmax_pos hK y i) (logitSoftmax_pos hK yTilde i))
      zero_lt_two)
  have hsum_b : (∑ i : Fin K, (logitSoftmax y i + logitSoftmax yTilde i) / 2) = 1 := by
    simp_rw [← Finset.sum_div, Finset.sum_add_distrib, sum_logitSoftmax hK y,
      sum_logitSoftmax hK yTilde]
    norm_num
  rw [sum_logitSoftmax hK y, hsum_b, div_one, Real.log_one, mul_zero] at hle
  exact hle

/-- Explicit finite-sum log-ratio formula for `softmaxJSDiv`. -/
theorem softmaxJSDiv_eq_sum {K : ℕ} (hK : 0 < K) (y yTilde : Fin K → ℝ) :
    softmaxJSDiv hK y yTilde =
      (1 / 2 : ℝ) * ∑ i : Fin K,
        (logitSoftmax y i *
            Real.log (logitSoftmax y i / ((logitSoftmax y i + logitSoftmax yTilde i) / 2)) +
          logitSoftmax yTilde i *
            Real.log
              (logitSoftmax yTilde i / ((logitSoftmax y i + logitSoftmax yTilde i) / 2))) := by
  set m : Measure (Fin K) :=
    (2⁻¹ : ℝ≥0) • softmaxMeasure hK y + (2⁻¹ : ℝ≥0) • softmaxMeasure hK yTilde
  set S₁ : ℝ := ∑ i : Fin K, logitSoftmax y i *
    Real.log (logitSoftmax y i / ((logitSoftmax y i + logitSoftmax yTilde i) / 2))
  set S₂ : ℝ := ∑ i : Fin K, logitSoftmax yTilde i *
    Real.log (logitSoftmax yTilde i / ((logitSoftmax y i + logitSoftmax yTilde i) / 2))
  have hS₁ : 0 ≤ S₁ := sum_softmax_mul_log_div_midpoint_nonneg hK y yTilde
  have hS₂ : 0 ≤ S₂ := by
    simpa only [S₂, add_comm (logitSoftmax yTilde _) (logitSoftmax y _)] using
      sum_softmax_mul_log_div_midpoint_nonneg hK yTilde y
  have hkl₁ : InformationTheory.klDiv (softmaxMeasure hK y) m = ENNReal.ofReal S₁ :=
    klDiv_softmaxMeasure_midpoint hK y yTilde
  have hkl₂ : InformationTheory.klDiv (softmaxMeasure hK yTilde) m = ENNReal.ofReal S₂ := by
    have hm_comm : m =
        (2⁻¹ : ℝ≥0) • softmaxMeasure hK yTilde + (2⁻¹ : ℝ≥0) • softmaxMeasure hK y :=
      add_comm _ _
    rw [hm_comm]
    simpa only [S₂, add_comm (logitSoftmax yTilde _) (logitSoftmax y _)] using
      klDiv_softmaxMeasure_midpoint hK yTilde y
  rw [softmaxJSDiv_def, InformationTheory.jensenShannonDiv_def]
  change (((2⁻¹ : ℝ≥0) : ℝ≥0∞) * InformationTheory.klDiv (softmaxMeasure hK y) m +
    ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * InformationTheory.klDiv (softmaxMeasure hK yTilde) m).toReal = _
  rw [hkl₁, hkl₂,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_ofNat,
    ENNReal.toReal_ofReal hS₁, ENNReal.toReal_ofReal hS₂, Finset.sum_add_distrib]
  change (2 : ℝ)⁻¹ * S₁ + (2 : ℝ)⁻¹ * S₂ = (1 / 2 : ℝ) * (S₁ + S₂)
  ring

private lemma mul_log_div_midpoint_lt {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p * Real.log (p / ((p + q) / 2)) < p * Real.log 2 := by
  refine mul_lt_mul_of_pos_left ?_ hp
  have hpq : 0 < p + q := add_pos hp hq
  have hdiv : p / ((p + q) / 2) = 2 / ((p + q) / p) := by
    field_simp
  rw [hdiv, Real.log_div two_ne_zero (div_pos hpq hp).ne']
  have hgt : 1 < (p + q) / p := by
    rw [one_lt_div hp]
    linarith
  linarith [Real.log_pos hgt]

/-- Since every category receives strictly positive softmax probability, `softmaxJSDiv hK y yTilde`
is strictly less than `Real.log 2`. -/
theorem softmaxJSDiv_lt_log_two {K : ℕ} (hK : 0 < K) (y yTilde : Fin K → ℝ) :
    softmaxJSDiv hK y yTilde < Real.log 2 := by
  rw [softmaxJSDiv_eq_sum]
  have hs : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have hsum_lt :
      (∑ i : Fin K,
        (logitSoftmax y i *
            Real.log (logitSoftmax y i / ((logitSoftmax y i + logitSoftmax yTilde i) / 2)) +
          logitSoftmax yTilde i *
            Real.log
              (logitSoftmax yTilde i / ((logitSoftmax y i + logitSoftmax yTilde i) / 2)))) <
        ∑ i : Fin K, (logitSoftmax y i * Real.log 2 + logitSoftmax yTilde i * Real.log 2) := by
    refine Finset.sum_lt_sum_of_nonempty hs fun i _ ↦ ?_
    have hp := logitSoftmax_pos hK y i
    have hq := logitSoftmax_pos hK yTilde i
    have h₁ := mul_log_div_midpoint_lt hp hq
    have h₂ : logitSoftmax yTilde i *
        Real.log (logitSoftmax yTilde i / ((logitSoftmax y i + logitSoftmax yTilde i) / 2)) <
        logitSoftmax yTilde i * Real.log 2 := by
      simpa only [add_comm (logitSoftmax yTilde i) (logitSoftmax y i)] using
        mul_log_div_midpoint_lt hq hp
    exact add_lt_add h₁ h₂
  have hsum_eq :
      (∑ i : Fin K, (logitSoftmax y i * Real.log 2 + logitSoftmax yTilde i * Real.log 2)) =
        2 * Real.log 2 := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      sum_logitSoftmax hK y, sum_logitSoftmax hK yTilde]
    ring
  rw [hsum_eq] at hsum_lt
  linarith

/-- Pointwise softmax Jensen–Shannon divergence is at most `Real.log 2`. -/
theorem softmaxJSDiv_le_log_two {K : ℕ} (hK : 0 < K) (y yTilde : Fin K → ℝ) :
    softmaxJSDiv hK y yTilde ≤ Real.log 2 :=
  (softmaxJSDiv_lt_log_two hK y yTilde).le

/-- Pinsker total-variation bound for softmax categorical distributions: the squared total
variation distance `etvDist (softmaxMeasure hK y) (softmaxMeasure hK yTilde) ^ 2` is bounded
above by `8 * ENNReal.ofReal (softmaxJSDiv hK y yTilde)`. -/
theorem etvDist_softmax_sq_le_eight_mul_softmaxJSDiv {K : ℕ} (hK : 0 < K)
    (y yTilde : Fin K → ℝ) :
    etvDist (softmaxMeasure hK y) (softmaxMeasure hK yTilde) ^ 2 ≤
      8 * ENNReal.ofReal (softmaxJSDiv hK y yTilde) := by
  rw [ofReal_softmaxJSDiv]
  exact InformationTheory.etvDist_sq_le_eight_mul_jensenShannonDiv

/-- Real-valued Pinsker total-variation bound for softmax categorical distributions. -/
theorem tvDist_softmax_sq_le_eight_mul_softmaxJSDiv {K : ℕ} (hK : 0 < K)
    (y yTilde : Fin K → ℝ) :
    tvDist (softmaxMeasure hK y) (softmaxMeasure hK yTilde) ^ 2 ≤
      8 * softmaxJSDiv hK y yTilde := by
  rw [tvDist]
  have hle :
      ENNReal.ofReal ((etvDist (softmaxMeasure hK y) (softmaxMeasure hK yTilde)).toReal ^ 2) ≤
        ENNReal.ofReal (8 * softmaxJSDiv hK y yTilde) := by
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (etvDist_ne_top _ _),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    exact etvDist_softmax_sq_le_eight_mul_softmaxJSDiv hK y yTilde
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num)
    (softmaxJSDiv_nonneg hK y yTilde))).mp hle

/-- Pointwise softmax Jensen–Shannon divergence `softmaxJSDiv hK` is jointly continuous on
`(Fin K → ℝ) × (Fin K → ℝ)`. -/
@[fun_prop]
theorem continuous_softmaxJSDiv {K : ℕ} (hK : 0 < K) :
    Continuous fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ softmaxJSDiv hK p.1 p.2 := by
  have hfun : (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ softmaxJSDiv hK p.1 p.2) =
      fun p ↦ (1 / 2 : ℝ) * ∑ i : Fin K,
        (logitSoftmax p.1 i *
            Real.log (logitSoftmax p.1 i / ((logitSoftmax p.1 i + logitSoftmax p.2 i) / 2)) +
          logitSoftmax p.2 i *
            Real.log
              (logitSoftmax p.2 i / ((logitSoftmax p.1 i + logitSoftmax p.2 i) / 2))) := by
    ext p
    exact softmaxJSDiv_eq_sum hK p.1 p.2
  rw [hfun]
  refine Continuous.const_mul (continuous_finset_sum' Finset.univ _ fun i _ ↦ ?_) _
  have hf₁ : Continuous fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ logitSoftmax p.1 i :=
    (continuous_apply i).comp (continuous_logitSoftmax.comp continuous_fst)
  have hf₂ : Continuous fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ logitSoftmax p.2 i :=
    (continuous_apply i).comp (continuous_logitSoftmax.comp continuous_snd)
  have hm : Continuous fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦
      (logitSoftmax p.1 i + logitSoftmax p.2 i) / 2 :=
    (hf₁.add hf₂).div_const 2
  have hm_ne : ∀ p : (Fin K → ℝ) × (Fin K → ℝ),
      (logitSoftmax p.1 i + logitSoftmax p.2 i) / 2 ≠ 0 := fun p ↦
    (div_pos (add_pos (logitSoftmax_pos hK p.1 i) (logitSoftmax_pos hK p.2 i)) zero_lt_two).ne'
  have hq₁ : Continuous fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦
      logitSoftmax p.1 i / ((logitSoftmax p.1 i + logitSoftmax p.2 i) / 2) :=
    hf₁.div hm hm_ne
  have hq₂ : Continuous fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦
      logitSoftmax p.2 i / ((logitSoftmax p.1 i + logitSoftmax p.2 i) / 2) :=
    hf₂.div hm hm_ne
  have hq₁_ne : ∀ p : (Fin K → ℝ) × (Fin K → ℝ),
      logitSoftmax p.1 i / ((logitSoftmax p.1 i + logitSoftmax p.2 i) / 2) ≠ 0 := fun p ↦
    div_ne_zero (logitSoftmax_pos hK p.1 i).ne' (hm_ne p)
  have hq₂_ne : ∀ p : (Fin K → ℝ) × (Fin K → ℝ),
      logitSoftmax p.2 i / ((logitSoftmax p.1 i + logitSoftmax p.2 i) / 2) ≠ 0 := fun p ↦
    div_ne_zero (logitSoftmax_pos hK p.2 i).ne' (hm_ne p)
  exact (hf₁.mul (hq₁.log hq₁_ne)).add (hf₂.mul (hq₂.log hq₂_ne))

/-! ### Expected & Empirical Jensen–Shannon Divergence (`E[D_{JS}]`) -/

/-- Expected Jensen–Shannon divergence $\mathbb{E}_\mu[D_{\mathrm{JS}}(\mathrm{Softmax}(Y)
\Vert \mathrm{Softmax}(\tilde{Y}))]$ between ideal and perturbed logit random vectors. -/
noncomputable def expectedSoftmaxJSDiv {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {K : ℕ} (hK : 0 < K) (Y YTilde : Ω → Fin K → ℝ) : ℝ :=
  ∫ ω, softmaxJSDiv hK (Y ω) (YTilde ω) ∂μ

/-- Definitional expansion of `expectedSoftmaxJSDiv`. -/
theorem expectedSoftmaxJSDiv_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {K : ℕ} (hK : 0 < K) (Y YTilde : Ω → Fin K → ℝ) :
    expectedSoftmaxJSDiv μ hK Y YTilde = ∫ ω, softmaxJSDiv hK (Y ω) (YTilde ω) ∂μ :=
  rfl

/-- Empirical mean Jensen–Shannon divergence across `N` trials comparing ideal logit vectors
`y` and perturbed logit vectors `yTilde`. -/
noncomputable def empiricalSoftmaxJSDiv {N K : ℕ} (hK : 0 < K)
    (y yTilde : Fin N → Fin K → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, softmaxJSDiv hK (y i) (yTilde i)

/-- Definitional expansion of `empiricalSoftmaxJSDiv`. -/
theorem empiricalSoftmaxJSDiv_def {N K : ℕ} (hK : 0 < K)
    (y yTilde : Fin N → Fin K → ℝ) :
    empiricalSoftmaxJSDiv hK y yTilde =
      (1 / (N : ℝ)) * ∑ i : Fin N, softmaxJSDiv hK (y i) (yTilde i) :=
  rfl

/-- For any finite measure `μ` and measurable logit maps `Y, YTilde : Ω → Fin K → ℝ`, the
pointwise Jensen–Shannon divergence `ω ↦ softmaxJSDiv hK (Y ω) (YTilde ω)` is `μ`-integrable. -/
theorem integrable_softmaxJSDiv {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {K : ℕ} (hK : 0 < K) {Y YTilde : Ω → Fin K → ℝ}
    (hY : Measurable Y) (hYTilde : Measurable YTilde) :
    Integrable (fun ω ↦ softmaxJSDiv hK (Y ω) (YTilde ω)) μ := by
  refine Integrable.of_bound
    ((continuous_softmaxJSDiv hK).measurable.comp (hY.prodMk hYTilde)).aestronglyMeasurable
    (Real.log 2) (ae_of_all μ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (softmaxJSDiv_nonneg hK (Y ω) (YTilde ω))]
  exact softmaxJSDiv_le_log_two hK (Y ω) (YTilde ω)

/-- Expected softmax Jensen–Shannon divergence is always nonnegative. -/
theorem expectedSoftmaxJSDiv_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {K : ℕ} (hK : 0 < K) (Y YTilde : Ω → Fin K → ℝ) :
    0 ≤ expectedSoftmaxJSDiv μ hK Y YTilde :=
  integral_nonneg fun ω ↦ softmaxJSDiv_nonneg hK (Y ω) (YTilde ω)

/-- For any probability measure `μ`, `expectedSoftmaxJSDiv μ hK Y YTilde` is strictly less than
`Real.log 2`. -/
theorem expectedSoftmaxJSDiv_lt_log_two {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {K : ℕ} (hK : 0 < K) (Y YTilde : Ω → Fin K → ℝ) :
    expectedSoftmaxJSDiv μ hK Y YTilde < Real.log 2 := by
  rw [expectedSoftmaxJSDiv_def]
  by_cases hint : Integrable (fun ω ↦ softmaxJSDiv hK (Y ω) (YTilde ω)) μ
  · have hsub : 0 < ∫ ω, (Real.log 2 - softmaxJSDiv hK (Y ω) (YTilde ω)) ∂μ := by
      rw [integral_pos_iff_support_of_nonneg_ae]
      · have hsupp : Function.support (fun ω ↦ Real.log 2 - softmaxJSDiv hK (Y ω) (YTilde ω)) =
            Set.univ := by
          ext ω
          simp only [Function.mem_support, ne_eq, sub_eq_zero, Set.mem_univ, iff_true]
          exact (softmaxJSDiv_lt_log_two hK (Y ω) (YTilde ω)).ne'
        rw [hsupp, measure_univ]
        exact one_pos
      · exact ae_of_all μ fun ω ↦ sub_nonneg.mpr (softmaxJSDiv_le_log_two hK (Y ω) (YTilde ω))
      · exact (integrable_const (Real.log 2)).sub hint
    rw [integral_sub (integrable_const (Real.log 2)) hint] at hsub
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hsub
    linarith
  · rw [integral_undef hint]
    exact Real.log_pos (by norm_num)

/-- For any probability measure `μ`, `expectedSoftmaxJSDiv μ hK Y YTilde ≤ Real.log 2`. -/
theorem expectedSoftmaxJSDiv_le_log_two {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {K : ℕ} (hK : 0 < K) (Y YTilde : Ω → Fin K → ℝ) :
    expectedSoftmaxJSDiv μ hK Y YTilde ≤ Real.log 2 :=
  (expectedSoftmaxJSDiv_lt_log_two μ hK Y YTilde).le

/-- Expected softmax Jensen–Shannon divergence is invariant under samplewise uniform shifts
`c₁, c₂ : Ω → ℝ` added to `Y` and `YTilde`. -/
theorem expectedSoftmaxJSDiv_add_const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {K : ℕ} (hK : 0 < K) (Y YTilde : Ω → Fin K → ℝ) (c₁ c₂ : Ω → ℝ) :
    expectedSoftmaxJSDiv μ hK (fun ω i ↦ Y ω i + c₁ ω) (fun ω i ↦ YTilde ω i + c₂ ω) =
      expectedSoftmaxJSDiv μ hK Y YTilde := by
  rw [expectedSoftmaxJSDiv_def, expectedSoftmaxJSDiv_def]
  congr 1
  ext ω
  exact softmaxJSDiv_add_const hK (Y ω) (YTilde ω) (c₁ ω) (c₂ ω)

/-- For a finite measure `μ` and measurable `Y, YTilde`, `expectedSoftmaxJSDiv μ hK Y YTilde = 0`
if and only if `YTilde ω` differs from `Y ω` by a coordinatewise constant shift `μ`-almost
everywhere. -/
theorem expectedSoftmaxJSDiv_eq_zero_iff_ae_shift {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {K : ℕ} (hK : 0 < K)
    {Y YTilde : Ω → Fin K → ℝ} (hY : Measurable Y) (hYTilde : Measurable YTilde) :
    expectedSoftmaxJSDiv μ hK Y YTilde = 0 ↔
      ∀ᵐ ω ∂μ, ∃ c : ℝ, ∀ i : Fin K, YTilde ω i = Y ω i + c := by
  rw [expectedSoftmaxJSDiv_def,
    integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all μ fun ω ↦ softmaxJSDiv_nonneg hK (Y ω) (YTilde ω))
      (integrable_softmaxJSDiv μ hK hY hYTilde)]
  exact Filter.eventually_congr (ae_of_all μ fun ω ↦ softmaxJSDiv_eq_zero_iff hK (Y ω) (YTilde ω))

/-- If the event where `YTilde ω` is not a uniform constant shift of `Y ω` has strictly positive
`μ`-measure, then `expectedSoftmaxJSDiv μ hK Y YTilde > 0`. -/
theorem expectedSoftmaxJSDiv_pos_of_nonuniform_event {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {K : ℕ} (hK : 0 < K)
    {Y YTilde : Ω → Fin K → ℝ} (hY : Measurable Y) (hYTilde : Measurable YTilde)
    (hpos : 0 < μ {ω | ¬ ∃ c : ℝ, ∀ i : Fin K, YTilde ω i = Y ω i + c}) :
    0 < expectedSoftmaxJSDiv μ hK Y YTilde := by
  refine lt_of_le_of_ne (expectedSoftmaxJSDiv_nonneg μ hK Y YTilde) ?_
  intro heq
  have heq' : expectedSoftmaxJSDiv μ hK Y YTilde = 0 := heq.symm
  rw [expectedSoftmaxJSDiv_eq_zero_iff_ae_shift μ hK hY hYTilde, ae_iff] at heq'
  exact hpos.ne' heq'

/-- Empirical softmax Jensen–Shannon divergence is always nonnegative. -/
theorem empiricalSoftmaxJSDiv_nonneg {N K : ℕ} (hK : 0 < K)
    (y yTilde : Fin N → Fin K → ℝ) :
    0 ≤ empiricalSoftmaxJSDiv hK y yTilde := by
  rw [empiricalSoftmaxJSDiv_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦ softmaxJSDiv_nonneg hK (y i) (yTilde i))

/-- For `0 < N`, empirical softmax Jensen–Shannon divergence is strictly less than `Real.log 2`. -/
theorem empiricalSoftmaxJSDiv_lt_log_two {N K : ℕ} (hN : 0 < N) (hK : 0 < K)
    (y yTilde : Fin N → Fin K → ℝ) :
    empiricalSoftmaxJSDiv hK y yTilde < Real.log 2 := by
  rw [empiricalSoftmaxJSDiv_def]
  have hs : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hsum : (∑ i : Fin N, softmaxJSDiv hK (y i) (yTilde i)) < (N : ℝ) * Real.log 2 := by
    calc
      ∑ i : Fin N, softmaxJSDiv hK (y i) (yTilde i)
        < ∑ _ : Fin N, Real.log 2 :=
          Finset.sum_lt_sum_of_nonempty hs fun i _ ↦ softmaxJSDiv_lt_log_two hK (y i) (yTilde i)
      _ = (N : ℝ) * Real.log 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  calc
    (1 / (N : ℝ)) * ∑ i : Fin N, softmaxJSDiv hK (y i) (yTilde i)
      < (1 / (N : ℝ)) * ((N : ℝ) * Real.log 2) :=
        mul_lt_mul_of_pos_left hsum (one_div_pos.mpr hNpos)
    _ = Real.log 2 := by
        rw [← mul_assoc, one_div_mul_cancel hNpos.ne', one_mul]

/-- For `0 < N`, empirical softmax Jensen–Shannon divergence is at most `Real.log 2`. -/
theorem empiricalSoftmaxJSDiv_le_log_two {N K : ℕ} (hN : 0 < N) (hK : 0 < K)
    (y yTilde : Fin N → Fin K → ℝ) :
    empiricalSoftmaxJSDiv hK y yTilde ≤ Real.log 2 :=
  (empiricalSoftmaxJSDiv_lt_log_two hN hK y yTilde).le

/-- Empirical softmax Jensen–Shannon divergence is invariant under per-trial uniform constant
shifts `c₁, c₂ : Fin N → ℝ` added to `y` and `yTilde`. -/
theorem empiricalSoftmaxJSDiv_add_const {N K : ℕ} (hK : 0 < K)
    (y yTilde : Fin N → Fin K → ℝ) (c₁ c₂ : Fin N → ℝ) :
    empiricalSoftmaxJSDiv hK (fun i j ↦ y i j + c₁ i) (fun i j ↦ yTilde i j + c₂ i) =
      empiricalSoftmaxJSDiv hK y yTilde := by
  rw [empiricalSoftmaxJSDiv_def, empiricalSoftmaxJSDiv_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact softmaxJSDiv_add_const hK (y i) (yTilde i) (c₁ i) (c₂ i)

/-- For `0 < N`, `empiricalSoftmaxJSDiv hK y yTilde = 0` if and only if every trial `i`
satisfies `yTilde i j = y i j + c` for some trial-dependent constant `c : ℝ`. -/
theorem empiricalSoftmaxJSDiv_eq_zero_iff {N K : ℕ} (hN : 0 < N) (hK : 0 < K)
    (y yTilde : Fin N → Fin K → ℝ) :
    empiricalSoftmaxJSDiv hK y yTilde = 0 ↔
      ∀ i : Fin N, ∃ c : ℝ, ∀ j : Fin K, yTilde i j = y i j + c := by
  have hN0 : (1 / (N : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
  rw [empiricalSoftmaxJSDiv_def, mul_eq_zero, or_iff_right hN0,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ softmaxJSDiv_nonneg hK (y i) (yTilde i))]
  simp only [Finset.mem_univ, forall_true_left]
  exact forall_congr' fun i ↦ softmaxJSDiv_eq_zero_iff hK (y i) (yTilde i)

/-- For `0 < N`, if at least one trial `i` is not a uniform constant shift of `y i`, then
`empiricalSoftmaxJSDiv hK y yTilde > 0`. -/
theorem empiricalSoftmaxJSDiv_pos_of_exists_nonuniform {N K : ℕ} (hN : 0 < N) (hK : 0 < K)
    (y yTilde : Fin N → Fin K → ℝ)
    (h : ∃ i : Fin N, ¬ ∃ c : ℝ, ∀ j : Fin K, yTilde i j = y i j + c) :
    0 < empiricalSoftmaxJSDiv hK y yTilde := by
  refine lt_of_le_of_ne (empiricalSoftmaxJSDiv_nonneg hK y yTilde) ?_
  intro heq
  have heq' : empiricalSoftmaxJSDiv hK y yTilde = 0 := heq.symm
  rw [empiricalSoftmaxJSDiv_eq_zero_iff hN hK] at heq'
  obtain ⟨i, hi⟩ := h
  exact hi (heq' i)

/-- Bridge between `empiricalSoftmaxJSDiv` and `expectedSoftmaxJSDiv` with respect to the
uniform empirical measure `((N : ℝ≥0)⁻¹) • ∑ i : Fin N, Measure.dirac i` on `Fin N`. -/
theorem empiricalSoftmaxJSDiv_eq_expectedSoftmaxJSDiv {N K : ℕ} (hK : 0 < K)
    (y yTilde : Fin N → Fin K → ℝ) :
    empiricalSoftmaxJSDiv hK y yTilde =
      expectedSoftmaxJSDiv (((N : ℝ≥0)⁻¹) • ∑ i : Fin N, Measure.dirac i) hK y yTilde := by
  rw [expectedSoftmaxJSDiv_def, integral_smul_nnreal_measure,
    integral_finsetSum_measure (fun i _ ↦ integrable_dirac (by simp))]
  simp only [integral_dirac, NNReal.smul_def, NNReal.coe_inv, NNReal.coe_natCast,
    smul_eq_mul, one_div, empiricalSoftmaxJSDiv_def]

/-- For `2 ≤ K`, there exist logit vectors `y, yTilde : Fin K → ℝ` attaining strictly positive
softmax Jensen–Shannon divergence strictly below `Real.log 2`. -/
theorem exists_softmaxJSDiv_pos_lt_log_two {K : ℕ} (hK : 2 ≤ K) :
    ∃ y yTilde : Fin K → ℝ,
      0 < softmaxJSDiv (by omega) y yTilde ∧ softmaxJSDiv (by omega) y yTilde < Real.log 2 := by
  let y : Fin K → ℝ := fun _ ↦ 0
  let yTilde : Fin K → ℝ := fun i ↦ if i.val = 0 then 1 else 0
  refine ⟨y, yTilde, softmaxJSDiv_pos_of_not_shift (by omega) y yTilde ?_,
    softmaxJSDiv_lt_log_two (by omega) y yTilde⟩
  rintro ⟨c, hc⟩
  have h0 := hc ⟨0, by omega⟩
  have h1 := hc ⟨1, by omega⟩
  simp [y, yTilde] at h0 h1
  linarith

end Papers.arxiv_2511_00025
