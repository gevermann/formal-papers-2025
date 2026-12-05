module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuangyi Chen, Ashish Khisti, "Black-Box
   Detection of LLM-Generated Text Using Generalized Jensen-Shannon Divergence",
   arXiv:2510.07500 (v1), https://arxiv.org/abs/2510.07500. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Papers.arxiv_2510_07500.Defs
public import TauCeti.Probability.Kernel.Matrix.Basic
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Statistical Estimation Error and Bin-Count Scaling for Discretized SurpMark Chains

Formalization of the Markov-chain statistical error analysis in Section 3.2 and Appendix D.2 of
`arXiv:2510.07500v1` (*Black-Box Detection of LLM-Generated Text Using Generalized Jensen-Shannon
Divergence*), proved completely under standard Lean axioms:

## Main declarations

* Auxiliary exponential-logarithmic envelope (Lemma D.9): `uniform_log_exp_bound`.
* Finite-state Markov path law and prefix expectations: `stochasticKernel`, `markovPathLaw`,
  `finitePathWeight`, `integral_markovPathLaw_prefix`, `measureReal_markovPathLaw_prefix`.
* Multiplicative Chernoff bounds for weighted Markov sums (Lemma D.8, Chung et al. 2012):
  `piNorm`, `one_le_piNorm`, `markov_state_visit_chernoff_upper`,
  `markov_state_visit_chernoff_lower`, and `markov_stationary_chernoff_lower`.

## Source correspondence

* `example_paper.tex`:
  - Lemma D.8 (`\label{thm:estimation-state}`, L1437–1462).
  - Lemma D.9 (`\label{lem:uniform-bound}`, L1465–1513).

## Formalization notes

* None in Lemma D.8 or Lemma D.9.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix

namespace Papers.arxiv_2510_07500

/-! ### 1. Auxiliary Exponential-Logarithmic Envelope (Lemma D.9) -/

private theorem mul_exp_neg_le_inv_exp_one (y : ℝ) :
    y * Real.exp (-y) ≤ 1 / Real.exp 1 := by
  have h1 : y ≤ Real.exp (y - 1) := by linarith [Real.add_one_le_exp (y - 1)]
  have h2 : y * Real.exp (-y) ≤ Real.exp (y - 1) * Real.exp (-y) :=
    mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have h3 : Real.exp (y - 1) * Real.exp (-y) = 1 / Real.exp 1 := by
    rw [← Real.exp_add, show y - 1 + -y = -1 by ring, Real.exp_neg, one_div]
  linarith

private theorem mul_neg_log_le_inv_exp_one {y : ℝ} (hy0 : 0 < y) :
    y * max 0 (-Real.log y) ≤ 1 / Real.exp 1 := by
  by_cases hy1 : 1 ≤ y
  · have hnp : -Real.log y ≤ 0 := neg_nonpos.mpr (Real.log_nonneg hy1)
    rw [max_eq_left hnp, mul_zero]
    positivity
  · push Not at hy1
    have hnn : 0 ≤ -Real.log y := neg_nonneg.mpr (Real.log_nonpos hy0.le hy1.le)
    rw [max_eq_right hnn]
    have hpos : 0 < 1 / (Real.exp 1 * y) := by positivity
    have hlog := Real.log_le_sub_one_of_pos hpos
    rw [one_div, Real.log_inv, Real.log_mul (Real.exp_pos 1).ne' hy0.ne', Real.log_exp] at hlog
    have hbd : -Real.log y ≤ (Real.exp 1 * y)⁻¹ := by linarith
    have hmul := mul_le_mul_of_nonneg_left hbd hy0.le
    have hsimp : y * (Real.exp 1 * y)⁻¹ = 1 / Real.exp 1 := by
      field_simp [(Real.exp_pos 1).ne', hy0.ne']
    linarith

/-- **Lemma D.9 (`lem:uniform-bound`)**: for all `α > 0` and `p ∈ (0, 1]`,
`p * max 1 (log (1 / p)) * exp (-α * p) ≤ (2 + log (1 + α)) / (e * α)`. -/
theorem uniform_log_exp_bound {α p : ℝ} (hα : 0 < α) (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    p * max 1 (Real.log (1 / p)) * Real.exp (-α * p) ≤
      (2 + Real.log (1 + α)) / (Real.exp 1 * α) := by
  rcases hp with ⟨hp0, _⟩
  set y := α * p
  have hy0 : 0 < y := mul_pos hα hp0
  have hlog_eq : Real.log (1 / p) = Real.log α - Real.log y := by
    rw [one_div, Real.log_inv, Real.log_mul hα.ne' hp0.ne']
    ring
  have hmax : max 1 (Real.log α - Real.log y) ≤
      (1 + max 0 (Real.log α)) + max 0 (-Real.log y) := by
    refine max_le ?_ ?_
    · linarith [le_max_left (0 : ℝ) (Real.log α), le_max_left (0 : ℝ) (-Real.log y)]
    · linarith [le_max_right (0 : ℝ) (Real.log α), le_max_right (0 : ℝ) (-Real.log y)]
  have hexp_le_one : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hterm1 : (1 + max 0 (Real.log α)) * (y * Real.exp (-y)) ≤
      (1 + max 0 (Real.log α)) * (1 / Real.exp 1) :=
    mul_le_mul_of_nonneg_left (mul_exp_neg_le_inv_exp_one y)
      (by linarith [le_max_left (0 : ℝ) (Real.log α)])
  have hterm2 : y * Real.exp (-y) * max 0 (-Real.log y) ≤ 1 / Real.exp 1 := by
    calc
      y * Real.exp (-y) * max 0 (-Real.log y)
          = Real.exp (-y) * (y * max 0 (-Real.log y)) := by ring
      _ ≤ 1 * (1 / Real.exp 1) :=
          mul_le_mul hexp_le_one (mul_neg_log_le_inv_exp_one hy0)
            (mul_nonneg hy0.le (le_max_left _ _)) zero_le_one
      _ = 1 / Real.exp 1 := one_mul _
  have hlog_pos_part : max 0 (Real.log α) ≤ Real.log (1 + α) :=
    max_le (Real.log_nonneg (by linarith)) (Real.log_le_log hα (by linarith))
  have hy_bound : y * max 1 (Real.log (1 / p)) * Real.exp (-y) ≤
      (2 + Real.log (1 + α)) / Real.exp 1 := by
    rw [hlog_eq]
    have hmul := mul_le_mul_of_nonneg_left hmax (mul_nonneg hy0.le (Real.exp_pos (-y)).le)
    have hexpand : y * Real.exp (-y) * ((1 + max 0 (Real.log α)) + max 0 (-Real.log y)) =
        (1 + max 0 (Real.log α)) * (y * Real.exp (-y)) +
          y * Real.exp (-y) * max 0 (-Real.log y) := by ring
    have hcomb : (1 + max 0 (Real.log α)) * (1 / Real.exp 1) + 1 / Real.exp 1 ≤
        (2 + Real.log (1 + α)) / Real.exp 1 := by
      calc
        (1 + max 0 (Real.log α)) * (1 / Real.exp 1) + 1 / Real.exp 1
            = (2 + max 0 (Real.log α)) / Real.exp 1 := by ring
        _ ≤ (2 + Real.log (1 + α)) / Real.exp 1 :=
            div_le_div_of_nonneg_right (by linarith) (Real.exp_pos 1).le
    calc
      y * max 1 (Real.log α - Real.log y) * Real.exp (-y)
          = y * Real.exp (-y) * max 1 (Real.log α - Real.log y) := by ring
      _ ≤ (2 + Real.log (1 + α)) / Real.exp 1 := by linarith
  have hdiv := div_le_div_of_nonneg_right hy_bound hα.le
  convert hdiv using 1
  · dsimp only [y]
    rw [show -α * p = -(α * p) by ring]
    field_simp [hα.ne']
  · rw [div_div]

/-! ### 2. Finite-State Markov Path Law and Weighted `L²(π)` Contraction -/

section FinitePathLaw

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Markov transition kernel on `S` associated with `hM : IsStochasticMatrix M` (where `S` carries
its canonical finite measurable space when `[MeasurableSpace S] [MeasurableSingletonClass S]`). -/
noncomputable def stochasticKernel [MeasurableSpace S] [MeasurableSingletonClass S]
    {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) : Kernel S S :=
  Matrix.rowStochastic.toKernel
    ⟨Matrix.of fun u v ↦ (⟨M u v, hM.nonneg u v⟩ : ℝ≥0),
      Matrix.mem_rowStochastic_iff_sum.mpr
        ⟨fun u v ↦ NNReal.coe_le_coe.mp (hM.nonneg u v), fun u ↦
          NNReal.coe_injective (by simp only [NNReal.coe_sum, NNReal.coe_one]; exact hM.row_sum u)⟩⟩

theorem stochasticKernel_def [MeasurableSpace S] [MeasurableSingletonClass S]
    {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) :
    stochasticKernel hM =
      Matrix.rowStochastic.toKernel
        ⟨Matrix.of fun u v ↦ (⟨M u v, hM.nonneg u v⟩ : ℝ≥0),
          Matrix.mem_rowStochastic_iff_sum.mpr
            ⟨fun u v ↦ NNReal.coe_le_coe.mp (hM.nonneg u v), fun u ↦ NNReal.coe_injective
              (by simp only [NNReal.coe_sum, NNReal.coe_one]; exact hM.row_sum u)⟩⟩ := by
  rfl

scoped instance instIsMarkovKernelStochasticKernel
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) :
    IsMarkovKernel (stochasticKernel hM) := by
  rw [stochasticKernel_def]
  infer_instance

@[simp]
theorem stochasticKernel_apply_singleton [MeasurableSpace S] [MeasurableSingletonClass S]
    {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) (u v : S) :
    stochasticKernel hM u {v} = ENNReal.ofReal (M u v) := by
  rw [stochasticKernel_def, Matrix.rowStochastic.toKernel_apply_singleton,
    ENNReal.ofReal_eq_coe_nnreal (hM.nonneg u v)]
  rfl

/-- Canonical infinite-path Markov chain law on `ℕ → S` with initial distribution `φ` and
transition matrix `M`. -/
noncomputable def markovPathLaw [MeasurableSpace S] [MeasurableSingletonClass S]
    {φ : S → ℝ} (hφ : IsProbDist φ) {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) :
    Measure (ℕ → S) :=
  TauCeti.Probability.markovChainLaw hφ.toPMF.toMeasure (stochasticKernel hM)

theorem markovPathLaw_def [MeasurableSpace S] [MeasurableSingletonClass S]
    {φ : S → ℝ} (hφ : IsProbDist φ) {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) :
    markovPathLaw hφ hM =
      TauCeti.Probability.markovChainLaw hφ.toPMF.toMeasure (stochasticKernel hM) := by rfl

scoped instance instIsProbabilityMeasureMarkovPathLaw
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {φ : S → ℝ} (hφ : IsProbDist φ) {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) :
    IsProbabilityMeasure (markovPathLaw hφ hM) := by
  rw [markovPathLaw_def]
  infer_instance

/-- Finite-path probability weight `φ(p₀) ∏_{i=0}^{m-1} M(p_i, p_{i+1})`. -/
def finitePathWeight (φ : S → ℝ) (M : Matrix S S ℝ) {m : ℕ} (p : Fin (m + 1) → S) : ℝ :=
  φ (p 0) * ∏ i : Fin m, M (p i.castSucc) (p i.succ)

omit [Fintype S] [DecidableEq S] in
theorem finitePathWeight_def (φ : S → ℝ) (M : Matrix S S ℝ) {m : ℕ} (p : Fin (m + 1) → S) :
    finitePathWeight φ M p = φ (p 0) * ∏ i : Fin m, M (p i.castSucc) (p i.succ) := by rfl

omit [DecidableEq S] in
private theorem finitePathWeight_nonneg {φ : S → ℝ} (hφ : IsProbDist φ) {M : Matrix S S ℝ}
    (hM : IsStochasticMatrix M) {m : ℕ} (p : Fin (m + 1) → S) :
    0 ≤ finitePathWeight φ M p :=
  mul_nonneg (hφ.nonneg _) (Finset.prod_nonneg fun _ _ ↦ hM.nonneg _ _)

/-- Exact finite-prefix expectation under `markovPathLaw`. -/
theorem integral_markovPathLaw_prefix [MeasurableSpace S] [MeasurableSingletonClass S]
    {φ : S → ℝ} (hφ : IsProbDist φ) {M : Matrix S S ℝ} (hM : IsStochasticMatrix M)
    (m : ℕ) (G : (Fin (m + 1) → S) → ℝ) :
    ∫ ω, G (fun i : Fin (m + 1) ↦ ω i) ∂(markovPathLaw hφ hM) =
      ∑ p : Fin (m + 1) → S, finitePathWeight φ M p * G p := by
  have hproj : Measurable (fun (ω : ℕ → S) (i : Fin (m + 1)) ↦ ω i) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  rw [markovPathLaw_def,
    ← integral_map hproj.aemeasurable (Measurable.of_discrete (f := G)).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [smul_eq_mul]
  congr 1
  rw [Measure.real, TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (p 0)), IsProbDist.toPMF_apply]
  simp only [stochasticKernel_apply_singleton]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hM.nonneg _ _),
    ← ENNReal.ofReal_mul (hφ.nonneg _), ← finitePathWeight_def,
    ENNReal.toReal_ofReal (finitePathWeight_nonneg hφ hM p)]

/-- Exact finite-prefix event probability under `markovPathLaw`. -/
theorem measureReal_markovPathLaw_prefix [MeasurableSpace S] [MeasurableSingletonClass S]
    {φ : S → ℝ} (hφ : IsProbDist φ) {M : Matrix S S ℝ} (hM : IsStochasticMatrix M)
    (m : ℕ) (E : Set (Fin (m + 1) → S)) :
    (markovPathLaw hφ hM).real {ω | (fun i : Fin (m + 1) ↦ ω i) ∈ E} =
      ∑ p : Fin (m + 1) → S, E.indicator (finitePathWeight φ M) p := by
  let P := markovPathLaw hφ hM
  let proj : (ℕ → S) → (Fin (m + 1) → S) := fun ω i ↦ ω i
  have hpre : MeasurableSet {ω | proj ω ∈ E} :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1) MeasurableSet.of_discrete
  have hind : P.real {ω | proj ω ∈ E} = ∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) (proj ω) ∂P := by
    rw [show (fun ω ↦ E.indicator (fun _ ↦ (1 : ℝ)) (proj ω)) =
        {ω | proj ω ∈ E}.indicator (fun _ ↦ (1 : ℝ)) from by
      ext ω; by_cases h : proj ω ∈ E <;> simp [h],
      integral_indicator_const _ hpre, smul_eq_mul, mul_one]
  rw [hind, integral_markovPathLaw_prefix hφ hM m]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : p ∈ E <;> simp [hp]

omit [DecidableEq S] in
/-- One-step peel at the terminal coordinate of `finitePathWeight`. -/
theorem sum_finitePathWeight_succ (φ : S → ℝ) (M : Matrix S S ℝ) (m : ℕ)
    (H : (Fin (m + 1) → S) → S → ℝ) :
    (∑ p : Fin (m + 2) → S,
        finitePathWeight φ M p * H (fun i : Fin (m + 1) ↦ p i.castSucc) (p (Fin.last (m + 1)))) =
      ∑ q : Fin (m + 1) → S,
        finitePathWeight φ M q * ∑ y : S, M (q (Fin.last m)) y * H q y := by
  rw [← (Fin.snocEquiv (fun _ : Fin (m + 2) ↦ S)).sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hsnoc : Fin.snocEquiv (fun _ : Fin (m + 2) ↦ S) (y, q) =
      Fin.snoc (α := fun _ : Fin (m + 2) ↦ S) q y := rfl
  rw [hsnoc]
  have hcast : (fun i : Fin (m + 1) ↦
      Fin.snoc (α := fun _ : Fin (m + 2) ↦ S) q y i.castSucc) = q := by
    funext i; simp
  have hlast : Fin.snoc (α := fun _ : Fin (m + 2) ↦ S) q y (Fin.last (m + 1)) = y := by
    simp
  have hwt : finitePathWeight φ M (Fin.snoc (α := fun _ : Fin (m + 2) ↦ S) q y) =
      finitePathWeight φ M q * M (q (Fin.last m)) y := by
    rw [finitePathWeight_def, finitePathWeight_def, Fin.prod_univ_castSucc]
    have h0 : Fin.snoc (α := fun _ : Fin (m + 2) ↦ S) q y 0 = q 0 := by simp
    have hpr : (∏ i : Fin m,
        M (Fin.snoc (α := fun _ : Fin (m + 2) ↦ S) q y i.castSucc.castSucc)
          (Fin.snoc (α := fun _ : Fin (m + 2) ↦ S) q y i.castSucc.succ)) =
        ∏ i : Fin m, M (q i.castSucc) (q i.succ) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have h1 := congrFun hcast i.castSucc
      have h2 : Fin.snoc (α := fun _ : Fin (m + 2) ↦ S) q y i.castSucc.succ = q i.succ := by
        have heq : i.castSucc.succ = i.succ.castSucc := by ext; rfl
        rw [heq]
        exact congrFun hcast i.succ
      rw [h1, h2]
    have hl : M (Fin.snoc (α := fun _ : Fin (m + 2) ↦ S) q y (Fin.last m).castSucc)
        (Fin.snoc (α := fun _ : Fin (m + 2) ↦ S) q y (Fin.last m).succ) =
        M (q (Fin.last m)) y := by
      rw [Fin.succ_last]
      simp
    rw [h0, hpr, hl]
    ring
  rw [hcast, hlast, hwt]
  ring

/-- Multi-step terminal peel: summing over `d` trailing transitions replaces the final evaluation
`g (p (Fin.last (m + d)))` by `((M ^ d) *ᵥ g) (q (Fin.last m))`. -/
private theorem sum_finitePathWeight_add_right (φ : S → ℝ) (M : Matrix S S ℝ) (m : ℕ) :
    ∀ (d : ℕ) (F : (Fin (m + 1) → S) → ℝ) (g : S → ℝ),
      (∑ p : Fin (m + d + 1) → S,
          finitePathWeight φ M p *
            (F (fun i : Fin (m + 1) ↦ p (Fin.castLE (by omega) i)) *
              g (p (Fin.last (m + d))))) =
        ∑ q : Fin (m + 1) → S,
          finitePathWeight φ M q * (F q * ∑ y : S, (M ^ d) (q (Fin.last m)) y * g y)
  | 0, F, g => by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp [Matrix.one_apply]
  | d + 1, F, g => by
    have h1 := sum_finitePathWeight_succ φ M (m + d)
      (fun r y ↦ F (fun i : Fin (m + 1) ↦ r (Fin.castLE (by omega) i)) * g y)
    have hconv : (∑ p : Fin (m + (d + 1) + 1) → S,
        finitePathWeight φ M p *
          (F (fun i : Fin (m + 1) ↦ p (Fin.castLE (by omega) i)) *
            g (p (Fin.last (m + (d + 1)))))) =
      ∑ p : Fin (m + d + 2) → S,
        finitePathWeight φ M p *
          (F (fun i : Fin (m + 1) ↦ p (Fin.castLE (by omega) i).castSucc) *
            g (p (Fin.last (m + d + 1)))) := rfl
    have hpull : (∑ q : Fin (m + d + 1) → S,
        finitePathWeight φ M q *
          ∑ y : S, M (q (Fin.last (m + d))) y *
            (F (fun i : Fin (m + 1) ↦ q (Fin.castLE (by omega) i)) * g y)) =
      ∑ q : Fin (m + d + 1) → S,
        finitePathWeight φ M q *
          (F (fun i : Fin (m + 1) ↦ q (Fin.castLE (by omega) i)) *
            ∑ y : S, M (q (Fin.last (m + d))) y * g y) := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hconv, h1, hpull,
      sum_finitePathWeight_add_right φ M m d F (fun x ↦ ∑ y : S, M x y * g y)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    congr 2
    have hmat (u : S) : (∑ z : S, (M ^ d) u z * ∑ y : S, M z y * g y) =
        ∑ y : S, (M ^ (d + 1)) u y * g y := by
      calc
        ∑ z : S, (M ^ d) u z * ∑ y : S, M z y * g y
            = ∑ z : S, ∑ y : S, (M ^ d) u z * M z y * g y := by
              refine Finset.sum_congr rfl fun z _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun y _ ↦ by ring
        _ = ∑ y : S, (∑ z : S, (M ^ d) u z * M z y) * g y := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun y _ ↦ (Finset.sum_mul _ _ _).symm
        _ = ∑ y : S, (M ^ (d + 1)) u y * g y := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [pow_succ, Matrix.mul_apply]
    exact hmat (q (Fin.last m))

end FinitePathLaw

/-! ### 3. Multiplicative Markov Chernoff Bounds and Stationary `L¹` Error (Lemma D.8) -/

section StateEstimation

/-- Stationary `ℓ²(1/π)` norm `‖φ‖_π = √(∑_x φ(x)² / π(x))` of an initial distribution `φ`
relative to stationary weights `π` (Lemma D.8, example_paper.tex:L1460–1461). -/
noncomputable def piNorm {S : Type*} [Fintype S] (π φ : S → ℝ) : ℝ :=
  Real.sqrt (∑ x : S, (φ x) ^ 2 / π x)

theorem piNorm_def {S : Type*} [Fintype S] (π φ : S → ℝ) :
    piNorm π φ = Real.sqrt (∑ x : S, (φ x) ^ 2 / π x) := by rfl

theorem piNorm_nonneg {S : Type*} [Fintype S] (π φ : S → ℝ) : 0 ≤ piNorm π φ :=
  Real.sqrt_nonneg _

theorem piNorm_self {S : Type*} [Fintype S] {π : S → ℝ} (hπ : IsProbDist π)
    (hpos : ∀ x, 0 < π x) : piNorm π π = 1 := by
  rw [piNorm_def]
  have hsum : (∑ x : S, (π x) ^ 2 / π x) = 1 :=
    (Finset.sum_congr rfl fun x _ ↦ by field_simp [(hpos x).ne']).trans hπ.sum_eq_one
  rw [hsum, Real.sqrt_one]

theorem piNorm_le_inv_sqrt_min {S : Type*} [Fintype S] {π φ : S → ℝ} (hφ : IsProbDist φ)
    {c : ℝ} (hc : 0 < c) (hmin : ∀ x, c ≤ π x) :
    piNorm π φ ≤ 1 / Real.sqrt c := by
  rw [piNorm_def, one_div, ← Real.sqrt_inv]
  refine Real.sqrt_le_sqrt ?_
  calc
    (∑ x : S, (φ x) ^ 2 / π x) ≤ ∑ x : S, φ x / c := Finset.sum_le_sum fun x _ ↦ by
      have hφ1 : φ x ≤ 1 := by
        simpa [hφ.sum_eq_one] using
          Finset.single_le_sum (fun y _ ↦ hφ.nonneg y) (Finset.mem_univ x)
      exact (div_le_div_of_nonneg_left (sq_nonneg _) hc (hmin x)).trans
        (div_le_div_of_nonneg_right (by nlinarith [hφ.nonneg x]) hc.le)
    _ = c⁻¹ := by simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hφ.sum_eq_one, one_mul]

private theorem exp_sub_one_le_linear_add_five_eighths_sq {z : ℝ} (hz : |z| ≤ 1 / 8) :
    Real.exp z - 1 ≤ z + (5 / 8 : ℝ) * z ^ 2 := by
  have hb := Real.exp_bound (show |z| ≤ 1 by linarith) (n := 3) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 3, z ^ m / (m.factorial : ℝ)) = 1 + z + z ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hb
  have hcoeff : ((3 : ℕ).succ : ℝ) / (((3 : ℕ).factorial : ℝ) * ((3 : ℕ) : ℝ)) = 2 / 9 := by
    norm_num [Nat.factorial]
  rw [hcoeff] at hb
  have hcube : |z| ^ 3 * (2 / 9 : ℝ) ≤ (1 / 8 : ℝ) * z ^ 2 := by
    have hsq : |z| ^ 2 = z ^ 2 := sq_abs z
    have h3 : |z| ^ 3 = |z| * z ^ 2 := by rw [pow_succ, hsq]; ring
    rw [h3]
    nlinarith [sq_nonneg z]
  linarith [(abs_le.mp hb).2]

private theorem abs_exp_sub_one_le_nine_eighths_abs {z : ℝ} (hz : |z| ≤ 1 / 8) :
    |Real.exp z - 1| ≤ (9 / 8 : ℝ) * |z| := by
  have hup := exp_sub_one_le_linear_add_five_eighths_sq hz
  have hlo : z ≤ Real.exp z - 1 := by linarith [Real.add_one_le_exp z]
  have hsq : z ^ 2 = |z| ^ 2 := (sq_abs z).symm
  rw [abs_le]; constructor <;> nlinarith [abs_nonneg z, neg_abs_le z, le_abs_self z]

private theorem sum_cauchy_schwarz {S : Type*} [Fintype S] (a b : S → ℝ) :
    (∑ x : S, a x * b x) ^ 2 ≤ (∑ x : S, (a x) ^ 2) * ∑ x : S, (b x) ^ 2 :=
  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b

/-- Cauchy–Schwarz lower bound `1 ≤ ‖φ‖_π` for any probability distribution `φ`. -/
theorem one_le_piNorm {S : Type*} [Fintype S] {π φ : S → ℝ} (hπ : IsProbDist π)
    (hpos : ∀ x, 0 < π x) (hφ : IsProbDist φ) : 1 ≤ piNorm π φ := by
  have hcs := sum_cauchy_schwarz (fun x ↦ φ x / Real.sqrt (π x)) (fun x ↦ Real.sqrt (π x))
  have hl : (∑ x : S, (φ x / Real.sqrt (π x)) * Real.sqrt (π x)) = 1 :=
    (Finset.sum_congr rfl fun x _ ↦
      div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hpos x)).ne').trans hφ.sum_eq_one
  have hr1 : (∑ x : S, (φ x / Real.sqrt (π x)) ^ 2) = ∑ x : S, (φ x) ^ 2 / π x :=
    Finset.sum_congr rfl fun x _ ↦ by rw [div_pow, Real.sq_sqrt (hpos x).le]
  have hr2 : (∑ x : S, (Real.sqrt (π x)) ^ 2) = 1 :=
    (Finset.sum_congr rfl fun x _ ↦ Real.sq_sqrt (hpos x).le).trans hπ.sum_eq_one
  rw [hl, hr1, hr2, mul_one] at hcs
  simpa [piNorm_def] using Real.sqrt_le_sqrt hcs

/-- `L²(π)` contraction of `B - Π` when `∀ x, tvDistVec (B x) π ≤ 1 / 8`. -/
private theorem l2_sub_stationary_contraction {S : Type*} [Fintype S] {B : Matrix S S ℝ}
    {π : S → ℝ} (hB : IsStochasticMatrix B) (hπ : IsProbDist π) (hstat : IsStationaryMeasure B π)
    (htv : ∀ x : S, tvDistVec (B x) π ≤ 1 / 8) (v : S → ℝ) :
    (∑ x : S, π x * (∑ y : S, (B x y - π y) * v y) ^ 2) ≤
      (1 / 2 : ℝ) * ∑ y : S, π y * (v y) ^ 2 := by
  have hrow (x : S) : ∑ y : S, |B x y - π y| ≤ 1 / 4 := by
    have h := htv x; rw [tvDistVec_apply] at h; linarith
  have hpt (x : S) : (∑ y : S, (B x y - π y) * v y) ^ 2 ≤
      (1 / 4 : ℝ) * ∑ y : S, |B x y - π y| * (v y) ^ 2 := by
    let a : S → ℝ := fun y ↦ Real.sqrt |B x y - π y|
    let b : S → ℝ := fun y ↦
      (if 0 ≤ B x y - π y then 1 else -1) * Real.sqrt |B x y - π y| * v y
    have heq : (∑ y : S, (B x y - π y) * v y) = ∑ y : S, a y * b y := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp only [a, b]
      have hsq := Real.mul_self_sqrt (abs_nonneg (B x y - π y))
      split_ifs with hs
      · calc
          (B x y - π y) * v y = |B x y - π y| * v y := by rw [abs_of_nonneg hs]
          _ = (Real.sqrt |B x y - π y| * Real.sqrt |B x y - π y|) * v y := by rw [hsq]
          _ = Real.sqrt |B x y - π y| * (1 * Real.sqrt |B x y - π y| * v y) := by ring
      · calc
          (B x y - π y) * v y = -|B x y - π y| * v y := by
            rw [abs_of_neg (lt_of_not_ge hs), neg_neg]
          _ = -(Real.sqrt |B x y - π y| * Real.sqrt |B x y - π y|) * v y := by rw [hsq]
          _ = Real.sqrt |B x y - π y| * (-1 * Real.sqrt |B x y - π y| * v y) := by ring
    have ha2 : (∑ y : S, (a y) ^ 2) = ∑ y : S, |B x y - π y| :=
      Finset.sum_congr rfl fun y _ ↦ Real.sq_sqrt (abs_nonneg _)
    have hb2 : (∑ y : S, (b y) ^ 2) = ∑ y : S, |B x y - π y| * (v y) ^ 2 :=
      Finset.sum_congr rfl fun y _ ↦ by
        dsimp only [b]
        have hs2 : (if 0 ≤ B x y - π y then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
        rw [mul_pow, mul_pow, hs2, one_mul, Real.sq_sqrt (abs_nonneg _)]
    have hcs := sum_cauchy_schwarz a b
    rw [← heq, ha2, hb2] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right (hrow x)
      (Finset.sum_nonneg fun y _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)))
  calc
    (∑ x : S, π x * (∑ y : S, (B x y - π y) * v y) ^ 2)
        ≤ ∑ x : S, π x * ((1 / 4 : ℝ) * ∑ y : S, |B x y - π y| * (v y) ^ 2) :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hpt x) (hπ.nonneg x)
    _ = (1 / 4 : ℝ) * ∑ y : S, (v y) ^ 2 * ∑ x : S, π x * |B x y - π y| := by
          have hl : (∑ x : S, π x * ((1 / 4 : ℝ) * ∑ y : S, |B x y - π y| * (v y) ^ 2)) =
              ∑ x : S, ∑ y : S, (1 / 4 : ℝ) * ((v y) ^ 2 * (π x * |B x y - π y|)) :=
            Finset.sum_congr rfl fun x _ ↦ by
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun y _ ↦ by ring
          rw [hl, Finset.sum_comm, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ ↦ by rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ (1 / 4 : ℝ) * ∑ y : S, (v y) ^ 2 * (2 * π y) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ ?_) (by norm_num)
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have hcol : ∑ x : S, π x * B x y = π y := by
            simpa [Matrix.vecMul, dotProduct] using
              congrFun (isStationaryMeasure_iff B π |>.mp hstat) y
          calc
            (∑ x : S, π x * |B x y - π y|)
                ≤ ∑ x : S, π x * (B x y + π y) := Finset.sum_le_sum fun x _ ↦
                  mul_le_mul_of_nonneg_left ((abs_sub _ _).trans_eq
                    (by rw [abs_of_nonneg (hB.nonneg x y), abs_of_nonneg (hπ.nonneg y)]))
                    (hπ.nonneg x)
            _ = 2 * π y := by
                  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hcol,
                    hπ.sum_eq_one]; ring
    _ = (1 / 2 : ℝ) * ∑ y : S, π y * (v y) ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- One-step `L²(π)` growth bound for `u ↦ exp(r f) * (B *ᵥ u)`. -/
private theorem l2_tilted_step_le {S : Type*} [Fintype S] {B : Matrix S S ℝ} {π f : S → ℝ}
    (hB : IsStochasticMatrix B) (hπ : IsProbDist π) (hstat : IsStationaryMeasure B π)
    (htv : ∀ x : S, tvDistVec (B x) π ≤ 1 / 8) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    {r : ℝ} (hr : |r| ≤ 1 / 16) (u : S → ℝ) :
    let μ := ∑ x : S, π x * f x
    (∑ x : S, π x * (Real.exp (r * f x) * ∑ y : S, B x y * u y) ^ 2) ≤
      (1 + (2 * r + 18 * r ^ 2) * μ) * ∑ x : S, π x * (u x) ^ 2 := by
  intro μ
  set α := ∑ y : S, π y * u y
  let v : S → ℝ := fun y ↦ u y - α
  let w : S → ℝ := fun x ↦ ∑ y : S, (B x y - π y) * v y
  let δ : S → ℝ := fun x ↦ Real.exp (2 * r * f x) - 1
  have hv_mean : ∑ y : S, π y * v y = 0 := by
    simp only [v, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ.sum_eq_one, one_mul, α,
      sub_self]
  have hu_orth : (∑ y : S, π y * (u y) ^ 2) = α ^ 2 + ∑ y : S, π y * (v y) ^ 2 := by
    simp_rw [show ∀ y : S, π y * (u y) ^ 2 =
      π y * (v y) ^ 2 + 2 * α * (π y * v y) + α ^ 2 * π y from fun y ↦ by dsimp [v]; ring]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hv_mean, hπ.sum_eq_one]; ring
  have hBu (x : S) : (∑ y : S, B x y * u y) = α + w x := by
    have h1 : (∑ y : S, (B x y - π y) * (u y - α)) =
        (∑ y : S, B x y * u y) - α * (∑ y : S, B x y) - (∑ y : S, π y * u y) +
          α * ∑ y : S, π y := by
      simp_rw [show ∀ y : S, (B x y - π y) * (u y - α) =
        B x y * u y - α * B x y - π y * u y + α * π y from fun _ ↦ by ring]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
    dsimp only [w, v]; rw [h1, hB.row_sum x, hπ.sum_eq_one]; dsimp only [α]; ring
  have hw_mean : ∑ x : S, π x * w x = 0 := by
    have hcol (y : S) : ∑ x : S, π x * (B x y - π y) = 0 := by
      have hst : ∑ x : S, π x * B x y = π y := by
        simpa [Matrix.vecMul, dotProduct] using congrFun (isStationaryMeasure_iff B π |>.mp hstat) y
      simp_rw [mul_sub, Finset.sum_sub_distrib, hst, ← Finset.sum_mul, hπ.sum_eq_one, one_mul,
        sub_self]
    dsimp only [w]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    simp_rw [show ∀ (y x : S), π x * ((B x y - π y) * v y) = v y * (π x * (B x y - π y)) from
      fun _ _ ↦ by ring, ← Finset.mul_sum, hcol, mul_zero, Finset.sum_const_zero]
  have hw_norm := l2_sub_stationary_contraction hB hπ hstat htv v
  have hz_abs (x : S) : |2 * r * f x| ≤ 1 / 8 := by
    rcases hf x with ⟨hfx0, hfx1⟩
    rw [abs_mul, abs_mul, Nat.abs_ofNat, abs_of_nonneg hfx0]; nlinarith [abs_nonneg r]
  have hδ_abs (x : S) : |δ x| ≤ (9 / 4 : ℝ) * |r| * f x := by
    rcases hf x with ⟨hfx0, _⟩
    exact (abs_exp_sub_one_le_nine_eighths_abs (hz_abs x)).trans_eq
      (by rw [abs_mul, abs_mul, Nat.abs_ofNat, abs_of_nonneg hfx0]; ring)
  have hδ_mean : ∑ x : S, π x * δ x ≤ (2 * r + (5 / 2 : ℝ) * r ^ 2) * μ := by
    dsimp only [μ]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x _ ↦ ?_
    rcases hf x with ⟨hfx0, hfx1⟩
    have hexp := exp_sub_one_le_linear_add_five_eighths_sq (hz_abs x)
    have hf2 : (f x) ^ 2 ≤ f x := by nlinarith
    have hr2f : r ^ 2 * (f x) ^ 2 ≤ r ^ 2 * f x := mul_le_mul_of_nonneg_left hf2 (sq_nonneg r)
    have hd_le : δ x ≤ (2 * r + (5 / 2 : ℝ) * r ^ 2) * f x := by
      dsimp only [δ]
      calc
        Real.exp (2 * r * f x) - 1 ≤ 2 * r * f x + (5 / 2 : ℝ) * (r ^ 2 * (f x) ^ 2) := by
          linarith
        _ ≤ 2 * r * f x + (5 / 2 : ℝ) * (r ^ 2 * f x) := by linarith
        _ = (2 * r + (5 / 2 : ℝ) * r ^ 2) * f x := by ring
    exact (mul_le_mul_of_nonneg_left hd_le (hπ.nonneg x)).trans_eq (by ring)
  have hδ_sq_sum : ∑ x : S, π x * (δ x) ^ 2 ≤ (81 / 16 : ℝ) * r ^ 2 * μ := by
    dsimp only [μ]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x _ ↦ ?_
    rcases hf x with ⟨hfx0, hfx1⟩
    have hsq : (δ x) ^ 2 ≤ ((9 / 4 : ℝ) * |r| * f x) ^ 2 := by
      rw [← sq_abs (δ x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hδ_abs x) 2
    have hf2 : (f x) ^ 2 ≤ f x := by nlinarith
    have hr2f : r ^ 2 * (f x) ^ 2 ≤ r ^ 2 * f x := mul_le_mul_of_nonneg_left hf2 (sq_nonneg r)
    have hd2_le : (δ x) ^ 2 ≤ (81 / 16 : ℝ) * r ^ 2 * f x := by
      calc
        (δ x) ^ 2 ≤ ((9 / 4 : ℝ) * |r| * f x) ^ 2 := hsq
        _ = (81 / 16 : ℝ) * (r ^ 2 * (f x) ^ 2) := by rw [mul_pow, mul_pow, sq_abs]; ring
        _ ≤ (81 / 16 : ℝ) * r ^ 2 * f x := by linarith
    exact (mul_le_mul_of_nonneg_left hd2_le (hπ.nonneg x)).trans_eq (by ring)
  have hcross : 2 * α * (∑ x : S, π x * δ x * w x) ≤
      (81 / 8 : ℝ) * r ^ 2 * μ * α ^ 2 + (1 / 2 : ℝ) * ∑ x : S, π x * (w x) ^ 2 := by
    calc
      2 * α * (∑ x : S, π x * δ x * w x)
          ≤ ∑ x : S, π x * (2 * α ^ 2 * (δ x) ^ 2 + (1 / 2 : ℝ) * (w x) ^ 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x _ ↦ ?_
            rw [show 2 * α * (π x * δ x * w x) = π x * (2 * (α * δ x) * w x) by ring]
            exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (2 * α * δ x - w x)])
              (hπ.nonneg x)
      _ = 2 * α ^ 2 * (∑ x : S, π x * (δ x) ^ 2) +
            (1 / 2 : ℝ) * ∑ x : S, π x * (w x) ^ 2 := by
            simp_rw [mul_add, Finset.sum_add_distrib]; congr 1 <;>
              (rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
      _ ≤ (81 / 8 : ℝ) * r ^ 2 * μ * α ^ 2 + (1 / 2 : ℝ) * ∑ x : S, π x * (w x) ^ 2 := by
            have := mul_le_mul_of_nonneg_left hδ_sq_sum
              (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg α))
            linarith
  have hquad : ∑ x : S, π x * δ x * (w x) ^ 2 ≤ (9 / 64 : ℝ) * ∑ x : S, π x * (w x) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x _ ↦ ?_
    have hd : δ x ≤ 9 / 64 :=
      (le_abs_self _).trans ((hδ_abs x).trans (by nlinarith [abs_nonneg r, (hf x).2]))
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (hπ.nonneg x))
      (sq_nonneg (w x))
    linarith
  have hlhs : (∑ x : S, π x * (Real.exp (r * f x) * ∑ y : S, B x y * u y) ^ 2) =
      α ^ 2 + (∑ x : S, π x * (w x) ^ 2) + α ^ 2 * (∑ x : S, π x * δ x) +
        2 * α * (∑ x : S, π x * δ x * w x) + ∑ x : S, π x * δ x * (w x) ^ 2 := by
    have hpt (x : S) : π x * (Real.exp (r * f x) * ∑ y : S, B x y * u y) ^ 2 =
        π x * α ^ 2 + 2 * α * (π x * w x) + π x * (w x) ^ 2 +
          α ^ 2 * (π x * δ x) + 2 * α * (π x * δ x * w x) + π x * δ x * (w x) ^ 2 := by
      rw [hBu x, mul_pow, ← Real.exp_nat_mul]
      have hexp2 : Real.exp ((2 : ℕ) * (r * f x)) = 1 + δ x := by
        dsimp only [δ]; rw [show ((2 : ℕ) : ℝ) * (r * f x) = 2 * r * f x by ring]; ring
      rw [hexp2]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hπ.sum_eq_one,
      hw_mean]; ring
  have hμ_le1 : μ ≤ 1 :=
    (Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hf x).2 (hπ.nonneg x)).trans_eq
      (by simp [hπ.sum_eq_one])
  have hμ_nn : 0 ≤ μ := Finset.sum_nonneg fun x _ ↦ mul_nonneg (hπ.nonneg x) (hf x).1
  have hΓ_ge : (7 / 8 : ℝ) ≤ 1 + (2 * r + 18 * r ^ 2) * μ := by
    have hr_lo : -(1 / 16 : ℝ) ≤ r := by linarith [neg_abs_le r]
    have h1 : -(1 / 8 : ℝ) * μ ≤ (2 * r + 18 * r ^ 2) * μ :=
      mul_le_mul_of_nonneg_right (by linarith [sq_nonneg r]) hμ_nn
    linarith
  have hv_nn : 0 ≤ ∑ y : S, π y * (v y) ^ 2 :=
    Finset.sum_nonneg fun y _ ↦ mul_nonneg (hπ.nonneg y) (sq_nonneg _)
  have hα_term := mul_le_mul_of_nonneg_left hδ_mean (sq_nonneg α)
  have hμr2α2 : 0 ≤ r ^ 2 * μ * α ^ 2 := by positivity
  have hv_scale := mul_le_mul_of_nonneg_right hΓ_ge hv_nn
  rw [hlhs, hu_orth]
  linarith

private noncomputable def tiltedStep {S : Type*} [Fintype S] (B : Matrix S S ℝ) (g h : S → ℝ) :
    ℕ → S → ℝ
  | 0 => h
  | m + 1 => tiltedStep B g (fun z ↦ g z * ∑ y : S, B z y * h y) m

private theorem l2_tiltedStep_le {S : Type*} [Fintype S] {B : Matrix S S ℝ} {π f : S → ℝ}
    (hB : IsStochasticMatrix B) (hπ : IsProbDist π) (hstat : IsStationaryMeasure B π)
    (htv : ∀ x : S, tvDistVec (B x) π ≤ 1 / 8) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    {r : ℝ} (hr : |r| ≤ 1 / 16) :
    ∀ (m : ℕ) (h : S → ℝ),
      (∑ x : S, π x * (tiltedStep B (fun z ↦ Real.exp (r * f z)) h m x) ^ 2) ≤
        (1 + (2 * r + 18 * r ^ 2) * (∑ x : S, π x * f x)) ^ m * ∑ x : S, π x * (h x) ^ 2
  | 0, h => by simp [tiltedStep]
  | m + 1, h => by
    dsimp only [tiltedStep]
    set Γ := 1 + (2 * r + 18 * r ^ 2) * ∑ x : S, π x * f x
    have hμ_le1 : ∑ x : S, π x * f x ≤ 1 :=
      (Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hf x).2 (hπ.nonneg x)).trans_eq
        (by simp [hπ.sum_eq_one])
    have hμ_nn : 0 ≤ ∑ x : S, π x * f x :=
      Finset.sum_nonneg fun x _ ↦ mul_nonneg (hπ.nonneg x) (hf x).1
    have hΓ0 : 0 ≤ Γ := by
      have : -(1 / 16 : ℝ) ≤ r := by linarith [neg_abs_le r]
      dsimp only [Γ]; nlinarith [sq_nonneg r]
    exact (l2_tiltedStep_le hB hπ hstat htv hf hr m _).trans
      ((mul_le_mul_of_nonneg_left (l2_tilted_step_le hB hπ hstat htv hf hr h)
        (pow_nonneg hΓ0 m)).trans_eq (by rw [pow_succ]; ring))

private theorem sum_finitePathWeight_cast {S : Type*} [Fintype S] (φ : S → ℝ)
    (M : Matrix S S ℝ) {a b : ℕ} (hab : a = b) (F : (Fin (a + 1) → S) → ℝ)
    (G : (Fin (b + 1) → S) → ℝ)
    (hFG : ∀ p : Fin (b + 1) → S,
      F (fun i ↦ p (Fin.cast (congrArg (· + 1) hab) i)) = G p) :
    (∑ p : Fin (a + 1) → S, finitePathWeight φ M p * F p) =
      ∑ p : Fin (b + 1) → S, finitePathWeight φ M p * G p := by
  subst hab
  exact Finset.sum_congr rfl fun p _ ↦ by rw [← hFG p]; rfl

private theorem sum_finitePathWeight_stride {S : Type*} [Fintype S] [DecidableEq S]
    (φ : S → ℝ) (M : Matrix S S ℝ) (j T : ℕ) (g : S → ℝ) :
    ∀ (m : ℕ) (h : S → ℝ),
      (∑ p : Fin (j + m * T + 1) → S,
          finitePathWeight φ M p *
            ((∏ q : Fin m, g (p ⟨j + q.1 * T, by nlinarith [q.isLt]⟩)) *
              h (p (Fin.last (j + m * T))))) =
        ∑ y : S, (φ ᵥ* M ^ j) y * tiltedStep (M ^ T) g h m y
  | 0, h => by
    rw [sum_finitePathWeight_cast φ M (show j + 0 * T = 0 + j by omega) _
      (fun p ↦ h (p (Fin.last (0 + j)))) (fun p ↦ by
        simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
        congr 2; ext; simp)]
    have h0 := sum_finitePathWeight_add_right φ M 0 j (fun _ ↦ 1) h
    simp only [one_mul] at h0
    rw [h0, ← (Equiv.funUnique (Fin 1) S).symm.sum_comp]
    have hfw1 (x : S) : finitePathWeight φ M ((Equiv.funUnique (Fin 1) S).symm x) = φ x := by
      simp [finitePathWeight_def]
    have hlast1 (x : S) : (Equiv.funUnique (Fin 1) S).symm x (Fin.last 0) = x := rfl
    simp_rw [hfw1, hlast1, tiltedStep]
    have hl : (∑ x : S, φ x * ∑ y : S, (M ^ j) x y * h y) =
        ∑ x : S, ∑ y : S, (φ x * (M ^ j) x y) * h y :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hl, Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [← Finset.sum_mul, Matrix.vecMul, dotProduct]
  | m + 1, h => by
    have heq_len : j + (m + 1) * T = (j + m * T) + T := by ring
    rw [sum_finitePathWeight_cast φ M heq_len _
      (fun p ↦ (∏ q : Fin (m + 1), g (p ⟨j + q.1 * T, by
          have hq := q.isLt; nlinarith⟩)) *
        h (p (Fin.last ((j + m * T) + T)))) (fun p ↦ by
        dsimp only
        have h1 : (∏ q : Fin (m + 1),
            g (p (Fin.cast (congrArg (· + 1) heq_len) ⟨j + q.1 * T, by
              have hq := q.isLt; nlinarith⟩))) =
            ∏ q : Fin (m + 1), g (p ⟨j + q.1 * T, by have hq := q.isLt; nlinarith⟩) :=
          Finset.prod_congr rfl fun q _ ↦ rfl
        have h2 : h (p (Fin.cast (congrArg (· + 1) heq_len) (Fin.last (j + (m + 1) * T)))) =
            h (p (Fin.last ((j + m * T) + T))) := by
          congr 2; ext; simp only [Fin.val_cast, Fin.val_last, heq_len]
        rw [h1, h2])]
    let F : (Fin (j + m * T + 1) → S) → ℝ := fun q ↦
      (∏ i : Fin m, g (q ⟨j + i.1 * T, by have hi := i.isLt; nlinarith⟩)) *
        g (q (Fin.last (j + m * T)))
    have hle : j + m * T + 1 ≤ (j + m * T) + T + 1 := by omega
    have hsplit (p : Fin ((j + m * T) + T + 1) → S) :
        (∏ q : Fin (m + 1), g (p ⟨j + q.1 * T, by have hq := q.isLt; nlinarith⟩)) =
          F (fun i : Fin (j + m * T + 1) ↦ p (Fin.castLE hle i)) := by
      rw [Fin.prod_univ_castSucc]
      rfl
    simp_rw [hsplit]
    rw [sum_finitePathWeight_add_right φ M (j + m * T) T F h]
    dsimp only [F]
    simp_rw [mul_assoc _ (g _) (∑ y : S, _)]
    exact sum_finitePathWeight_stride φ M j T g m (fun z ↦ g z * ∑ y : S, (M ^ T) z y * h y)

private theorem piNorm_vecMul_le {S : Type*} [Fintype S] {B : Matrix S S ℝ} {π φ : S → ℝ}
    (hB : IsStochasticMatrix B) (hstat : IsStationaryMeasure B π) (hpos : ∀ x, 0 < π x) :
    piNorm π (φ ᵥ* B) ≤ piNorm π φ := by
  rw [piNorm_def, piNorm_def]
  refine Real.sqrt_le_sqrt ?_
  have hcol (y : S) : ∑ x : S, π x * B x y = π y := by
    simpa [Matrix.vecMul, dotProduct] using congrFun (isStationaryMeasure_iff B π |>.mp hstat) y
  have hpt (y : S) : ((φ ᵥ* B) y) ^ 2 / π y ≤ ∑ x : S, (φ x) ^ 2 / π x * B x y := by
    let a : S → ℝ := fun x ↦ φ x / Real.sqrt (π x) * Real.sqrt (B x y)
    let b : S → ℝ := fun x ↦ Real.sqrt (π x * B x y)
    have heq : (φ ᵥ* B) y = ∑ x : S, a x * b x := by
      rw [Matrix.vecMul, dotProduct]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [a, b]
      have hs1 : Real.sqrt (π x * B x y) = Real.sqrt (π x) * Real.sqrt (B x y) :=
        Real.sqrt_mul (hpos x).le (B x y)
      have hs2 : Real.sqrt (B x y) * Real.sqrt (B x y) = B x y :=
        Real.mul_self_sqrt (hB.nonneg x y)
      have hs3 : (φ x / Real.sqrt (π x)) * Real.sqrt (π x) = φ x :=
        div_mul_cancel₀ (φ x) (Real.sqrt_pos.mpr (hpos x)).ne'
      rw [hs1]
      calc
        φ x * B x y
            = (φ x / Real.sqrt (π x) * Real.sqrt (π x)) *
                (Real.sqrt (B x y) * Real.sqrt (B x y)) := by rw [hs3, hs2]
        _ = φ x / Real.sqrt (π x) * Real.sqrt (B x y) *
              (Real.sqrt (π x) * Real.sqrt (B x y)) := by ring
    have ha2 : (∑ x : S, (a x) ^ 2) = ∑ x : S, (φ x) ^ 2 / π x * B x y :=
      Finset.sum_congr rfl fun x _ ↦ by
        dsimp only [a]
        rw [mul_pow, div_pow, Real.sq_sqrt (hpos x).le, Real.sq_sqrt (hB.nonneg x y)]
    have hb2 : (∑ x : S, (b x) ^ 2) = π y :=
      (Finset.sum_congr rfl fun x _ ↦
        Real.sq_sqrt (mul_nonneg (hpos x).le (hB.nonneg x y))).trans (hcol y)
    have hcs := sum_cauchy_schwarz a b
    rw [← heq, ha2, hb2] at hcs
    exact (div_le_iff₀ (hpos y)).mpr hcs
  calc
    (∑ y : S, ((φ ᵥ* B) y) ^ 2 / π y)
        ≤ ∑ y : S, ∑ x : S, (φ x) ^ 2 / π x * B x y := Finset.sum_le_sum fun y _ ↦ hpt y
    _ = ∑ x : S, (φ x) ^ 2 / π x := by
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum, hB.row_sum, mul_one]

private theorem integral_exp_stride_le {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {M : Matrix S S ℝ} {π φ f : S → ℝ} (hM : IsStochasticMatrix M) (hπ : IsProbDist π)
    (hstat : IsStationaryMeasure M π) (hpos : ∀ x, 0 < π x) (hφ : IsProbDist φ)
    {T : ℕ} (hmix : M.maxTvDist π T ≤ 1 / 8)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) {r : ℝ} (hr : |r| ≤ 1 / 16) (j : ℕ)
    {m : ℕ} (hm : 0 < m) :
    ∫ ω, Real.exp (r * ∑ q ∈ Finset.range m, f (ω (j + q * T))) ∂(markovPathLaw hφ hM) ≤
      piNorm π φ * Real.exp ((r + 9 * r ^ 2) * (m : ℝ) * ∑ x : S, π x * f x) := by
  obtain ⟨m₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let g : S → ℝ := fun z ↦ Real.exp (r * f z)
  let G : (Fin (j + m₀ * T + 1) → S) → ℝ := fun p ↦
    (∏ q : Fin m₀, g (p ⟨j + q.1 * T, by have hq := q.isLt; nlinarith⟩)) *
      g (p (Fin.last (j + m₀ * T)))
  have hrew (ω : ℕ → S) :
      Real.exp (r * ∑ q ∈ Finset.range (m₀ + 1), f (ω (j + q * T))) =
        G (fun i : Fin (j + m₀ * T + 1) ↦ ω i) := by
    rw [Finset.sum_range_succ, mul_add, Real.exp_add, Finset.mul_sum, Real.exp_sum,
      ← Fin.prod_univ_eq_prod_range (fun q ↦ g (ω (j + q * T))) m₀]
    rfl
  simp_rw [hrew]
  rw [integral_markovPathLaw_prefix hφ hM (j + m₀ * T) G,
    sum_finitePathWeight_stride φ M j T g m₀ g]
  have hBT : IsStochasticMatrix (M ^ T) := hM.pow T
  have hstatT : IsStationaryMeasure (M ^ T) π := hstat.pow T
  have : Nonempty S := by
    by_contra hE
    have hEmpty : IsEmpty S := not_nonempty_iff.mp hE
    have h0 := hπ.sum_eq_one
    rw [Finset.univ_eq_empty_iff.mpr hEmpty, Finset.sum_empty] at h0
    norm_num at h0
  have htvT (x : S) : tvDistVec ((M ^ T) x) π ≤ 1 / 8 := by
    have hsup := hmix; rw [Matrix.maxTvDist_eq_sup'] at hsup
    exact (Finset.le_sup' (f := fun z : S ↦ tvDistVec ((M ^ T) z) π) (Finset.mem_univ x)).trans
      hsup
  set μ := ∑ x : S, π x * f x
  set Γ := 1 + (2 * r + 18 * r ^ 2) * μ
  have hbase : ∑ x : S, π x * (g x) ^ 2 ≤ Γ := by
    simpa [g, hBT.row_sum, hπ.sum_eq_one] using
      l2_tilted_step_le hBT hπ hstatT htvT hf hr (fun _ ↦ 1)
  have hμ_le1 : μ ≤ 1 :=
    (Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hf x).2 (hπ.nonneg x)).trans_eq
      (by simp [hπ.sum_eq_one])
  have hμ_nn : 0 ≤ μ := Finset.sum_nonneg fun x _ ↦ mul_nonneg (hπ.nonneg x) (hf x).1
  have hΓ0 : 0 ≤ Γ := by
    have : -(1 / 16 : ℝ) ≤ r := by linarith [neg_abs_le r]
    dsimp only [Γ]; nlinarith [sq_nonneg r]
  let u := tiltedStep (M ^ T) g g m₀
  have hu_l2 : ∑ x : S, π x * (u x) ^ 2 ≤ Γ ^ (m₀ + 1) :=
    (l2_tiltedStep_le hBT hπ hstatT htvT hf hr m₀ g).trans
      ((mul_le_mul_of_nonneg_left hbase (pow_nonneg hΓ0 m₀)).trans_eq (pow_succ Γ m₀).symm)
  let φj := φ ᵥ* M ^ j
  have hcs_init : ∑ y : S, φj y * u y ≤ piNorm π φj * Real.sqrt (∑ y : S, π y * (u y) ^ 2) := by
    have hcs := sum_cauchy_schwarz (fun y ↦ φj y / Real.sqrt (π y))
      (fun y ↦ Real.sqrt (π y) * u y)
    have heq : ∑ y : S, φj y * u y =
        ∑ y : S, (φj y / Real.sqrt (π y)) * (Real.sqrt (π y) * u y) :=
      Finset.sum_congr rfl fun y _ ↦ by
        rw [← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hpos y)).ne']
    have ha2 : (∑ y : S, (φj y / Real.sqrt (π y)) ^ 2) = ∑ y : S, (φj y) ^ 2 / π y :=
      Finset.sum_congr rfl fun y _ ↦ by rw [div_pow, Real.sq_sqrt (hpos y).le]
    have hb2 : (∑ y : S, (Real.sqrt (π y) * u y) ^ 2) = ∑ y : S, π y * (u y) ^ 2 :=
      Finset.sum_congr rfl fun y _ ↦ by rw [mul_pow, Real.sq_sqrt (hpos y).le]
    rw [← heq, ha2, hb2] at hcs
    have hrhs := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq_eq_abs,
      Real.sqrt_mul (Finset.sum_nonneg fun y _ ↦ div_nonneg (sq_nonneg _) (hpos y).le),
      ← piNorm_def] at hrhs
    exact (le_abs_self _).trans hrhs
  have hφj_norm : piNorm π φj ≤ piNorm π φ := piNorm_vecMul_le (hM.pow j) (hstat.pow j) hpos
  have hΓ_exp :
      Real.sqrt (Γ ^ (m₀ + 1)) ≤ Real.exp ((r + 9 * r ^ 2) * ((m₀ + 1 : ℕ) : ℝ) * μ) := by
    have h1 : Γ ≤ Real.exp ((2 * r + 18 * r ^ 2) * μ) := by
      dsimp only [Γ]; linarith [Real.add_one_le_exp ((2 * r + 18 * r ^ 2) * μ)]
    have h2 := (pow_le_pow_left₀ hΓ0 h1 (m₀ + 1)).trans_eq (Real.exp_nat_mul _ _).symm
    have h3 := Real.sqrt_le_sqrt h2
    rw [show ((m₀ + 1 : ℕ) : ℝ) * ((2 * r + 18 * r ^ 2) * μ) =
      2 * ((r + 9 * r ^ 2) * ((m₀ + 1 : ℕ) : ℝ) * μ) by ring, two_mul, Real.exp_add, ← sq,
      Real.sqrt_sq (Real.exp_pos _).le] at h3
    exact h3
  exact hcs_init.trans ((mul_le_mul hφj_norm (Real.sqrt_le_sqrt hu_l2) (Real.sqrt_nonneg _)
    (piNorm_nonneg π φ)).trans (mul_le_mul_of_nonneg_left hΓ_exp (piNorm_nonneg π φ)))

private theorem residue_fiber_eq_image {N T : ℕ} (hT : 0 < T) (j : Fin T) :
    (Finset.range N).filter (fun i ↦ i % T = j.1) =
      (Finset.range (((Finset.range N).filter fun i ↦ i % T = j.1).card)).image
        (fun q ↦ j.1 + q * T) := by
  set S_j := (Finset.range N).filter (fun i ↦ i % T = j.1)
  ext i
  simp only [S_j, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨hiN, himod⟩
    refine ⟨i / T, ?_, by have := Nat.div_add_mod i T; nlinarith⟩
    have hsub : (Finset.range (i / T)).image (fun q ↦ j.1 + q * T) ⊂ S_j := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun r hr ↦ ?_, fun heq ↦ ?_⟩
      · rcases Finset.mem_image.mp hr with ⟨q, hq, rfl⟩
        have hq_lt := Finset.mem_range.mp hq
        have hdiv := Nat.div_add_mod i T
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by nlinarith [j.isLt]),
          by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]⟩
      · have hmem : i ∈ (Finset.range (i / T)).image (fun q ↦ j.1 + q * T) := by
          rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiN, himod⟩
        rcases Finset.mem_image.mp hmem with ⟨q, hq, hqi⟩
        have hq_lt := Finset.mem_range.mp hq
        have hdiv := Nat.div_add_mod i T
        nlinarith [j.isLt]
    have hcard := Finset.card_lt_card hsub
    rwa [Finset.card_image_of_injective _ (fun a b hab ↦ by nlinarith), Finset.card_range] at hcard
  · rintro ⟨q, hq, rfl⟩
    refine ⟨?_, by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]⟩
    by_contra! hge
    have hsub : S_j ⊆ (Finset.range q).image (fun r ↦ j.1 + r * T) := by
      intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrN, hrmod⟩
      have hr_lt := Finset.mem_range.mp hrN
      refine Finset.mem_image.mpr ⟨r / T, Finset.mem_range.mpr ?_,
        by have := Nat.div_add_mod r T; nlinarith⟩
      have hdiv := Nat.div_add_mod r T
      nlinarith [j.isLt]
    have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_range] at hcard
    exact absurd hq (not_lt.mpr hcard)

private theorem residue_card_sum {N T : ℕ} (hT : 0 < T) :
    (∑ j : Fin T, ((Finset.range N).filter fun i ↦ i % T = j.1).card) = N := by
  have hpart : ∑ j ∈ Finset.range T, ((Finset.range N).filter fun i ↦ i % T = j).card =
      (Finset.range N).card :=
    (Finset.card_eq_sum_card_fiberwise fun i _ ↦ Finset.mem_range.mpr (Nat.mod_lt i hT)).symm
  rw [Finset.card_range] at hpart
  exact (Fin.sum_univ_eq_sum_range
    (fun r ↦ ((Finset.range N).filter fun i ↦ i % T = r).card) T).trans hpart

private theorem residue_sum_split {α : Type*} {N T : ℕ} (hT : 0 < T) (g : ℕ → α)
    (F : α → ℝ) :
    ∑ i ∈ Finset.range N, F (g i) =
      ∑ j : Fin T,
        ∑ q ∈ Finset.range (((Finset.range N).filter fun i ↦ i % T = j.1).card),
          F (g (j.1 + q * T)) := by
  have hfw := (Finset.sum_fiberwise_of_maps_to (s := Finset.range N) (t := Finset.range T)
    (g := fun i ↦ i % T) (fun i _ ↦ Finset.mem_range.mpr (Nat.mod_lt i hT))
    (fun i ↦ F (g i))).symm
  rw [hfw, ← Fin.sum_univ_eq_sum_range
    (fun r ↦ ∑ i ∈ (Finset.range N).filter (fun i ↦ i % T = r), F (g i)) T]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  conv_lhs => rw [residue_fiber_eq_image hT j]
  rw [Finset.sum_image (fun a _ b _ hab ↦ by nlinarith)]

private theorem integrable_exp_sum_bounded {S : Type*} [MeasurableSpace S]
    [DiscreteMeasurableSpace S]
    (P : Measure (ℕ → S)) [IsFiniteMeasure P] (f : S → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (idx : ℕ → ℕ) (m : ℕ) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * ∑ q ∈ Finset.range m, f (ω (idx q)))) P := by
  have hm : Measurable fun ω : ℕ → S ↦ Real.exp (t * ∑ q ∈ Finset.range m, f (ω (idx q))) :=
    ((Finset.measurable_sum _ fun q _ ↦
      (Measurable.of_discrete (f := f)).comp (measurable_pi_apply (idx q))).const_mul t).exp
  refine Integrable.of_bound hm.aestronglyMeasurable (Real.exp (|t| * (m : ℝ)))
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  calc
    t * ∑ q ∈ Finset.range m, f (ω (idx q))
        ≤ |t| * ∑ q ∈ Finset.range m, |f (ω (idx q))| :=
          ((le_abs_self _).trans_eq (abs_mul t _)).trans
            (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg t))
    _ ≤ |t| * (m : ℝ) :=
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ ↦ hf _) (abs_nonneg t)).trans_eq
            (by simp)

private theorem exp_weighted_sum_le {ι : Type*} [Fintype ι] (w z : ι → ℝ)
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) :
    Real.exp (∑ i, w i * z i) ≤ ∑ i, w i * Real.exp (z i) := by
  set m := ∑ i, w i * z i
  have hpt (i : ι) : w i * Real.exp m * (1 + (z i - m)) ≤ w i * Real.exp (z i) := by
    calc
      w i * Real.exp m * (1 + (z i - m))
          ≤ w i * Real.exp m * Real.exp (z i - m) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (z i - m)])
              (mul_nonneg (hw_nn i) (Real.exp_pos m).le)
      _ = w i * (Real.exp m * Real.exp (z i - m)) := by ring
      _ = w i * Real.exp (z i) := by rw [← Real.exp_add, show m + (z i - m) = z i by ring]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
  have hlhs : (∑ i, w i * Real.exp m * (1 + (z i - m))) = Real.exp m := by
    calc
      (∑ i, w i * Real.exp m * (1 + (z i - m)))
          = ∑ i, (Real.exp m * (1 - m) * w i + Real.exp m * (w i * z i)) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
      _ = Real.exp m * (1 - m) * (∑ i, w i) + Real.exp m * ∑ i, w i * z i := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = Real.exp m := by rw [hw_sum]; dsimp only [m]; ring
  rwa [hlhs] at hsum

private theorem integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have ha := hf a (Finset.mem_insert_self a t)
    obtain ⟨ht_int, ht_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hat]
    exact ⟨ha.add ht_int, by rw [integral_add ha ht_int, ht_eq]⟩

/-- Residue-class decomposition MGF bound for `∑_{i=0}^{N-1} f(X_i)` under `M.maxTvDist π T ≤ 1/8`.
Valid simultaneously for positive and negative tilts `|t| ≤ 1 / (32 * T)`. -/
private theorem integral_exp_markov_sum_le {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {M : Matrix S S ℝ} {π φ f : S → ℝ} (hM : IsStochasticMatrix M) (hπ : IsProbDist π)
    (hstat : IsStationaryMeasure M π) (hpos : ∀ x, 0 < π x) (hφ : IsProbDist φ)
    {T : ℕ} (hT : 0 < T) (hmix : M.maxTvDist π T ≤ 1 / 8)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} (hN : 0 < N)
    {t : ℝ} (ht : |t| * (T : ℝ) ≤ 1 / 32) :
    ∫ ω, Real.exp (t * ∑ i ∈ Finset.range N, f (ω i)) ∂(markovPathLaw hφ hM) ≤
      piNorm π φ * Real.exp ((t + 18 * (T : ℝ) * t ^ 2) * (N : ℝ) * ∑ x : S, π x * f x) := by
  let cnt : Fin T → ℕ := fun j ↦ ((Finset.range N).filter fun i ↦ i % T = j.1).card
  have hcnt_sum : ∑ j : Fin T, cnt j = N := residue_card_sum hT
  have hcnt_lower (j : Fin T) (hj : 0 < cnt j) : (N : ℝ) ≤ 2 * (T : ℝ) * (cnt j : ℝ) := by
    by_cases hNT : N < 2 * T
    · exact_mod_cast (show N ≤ 2 * T * cnt j by nlinarith)
    · push Not at hNT
      have hquot : N / T ≤ cnt j := by
        have hsub : (Finset.range (N / T)).image (fun q ↦ j.1 + q * T) ⊆
            (Finset.range N).filter (fun i ↦ i % T = j.1) := by
          intro r hr
          rcases Finset.mem_image.mp hr with ⟨q, hq, rfl⟩
          have hq_lt := Finset.mem_range.mp hq
          have h1 : q * T + T ≤ (N / T) * T := by
            simpa [add_mul, one_mul] using Nat.mul_le_mul_right T hq_lt
          have hle : (N / T) * T ≤ N := Nat.div_mul_le_self N T
          have hjlt := j.isLt
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]⟩
        have hcard := Finset.card_le_card hsub
        rwa [Finset.card_image_of_injective _ (fun a b hab ↦ by nlinarith),
          Finset.card_range] at hcard
      have hdiv2 : 2 ≤ N / T := (Nat.le_div_iff_mul_le hT).mpr hNT
      exact_mod_cast (show N ≤ 2 * T * cnt j by
        have := Nat.div_add_mod N T; have := Nat.mod_lt N hT; have := Nat.mul_comm T (N / T)
        nlinarith)
  let wt : Fin T → ℝ := fun j ↦ (cnt j : ℝ) / (N : ℝ)
  let r_j : Fin T → ℝ := fun j ↦ if cnt j = 0 then 0 else (N : ℝ) * t / (cnt j : ℝ)
  have hwt_nn (j : Fin T) : 0 ≤ wt j := by dsimp only [wt]; positivity
  have hwt_sum : ∑ j : Fin T, wt j = 1 := by
    dsimp only [wt]
    rw [← Finset.sum_div, ← Nat.cast_sum, hcnt_sum, div_self (Nat.cast_ne_zero.mpr hN.ne')]
  have hf_abs (x : S) : |f x| ≤ 1 := by rw [abs_of_nonneg (hf x).1]; exact (hf x).2
  have hconv_pt (ω : ℕ → S) :
      Real.exp (t * ∑ i ∈ Finset.range N, f (ω i)) ≤
        ∑ j : Fin T, wt j * Real.exp (r_j j * ∑ q ∈ Finset.range (cnt j), f (ω (j.1 + q * T))) := by
    have hlin : t * ∑ i ∈ Finset.range N, f (ω i) =
        ∑ j : Fin T, wt j * (r_j j * ∑ q ∈ Finset.range (cnt j), f (ω (j.1 + q * T))) := by
      rw [residue_sum_split hT ω f, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change t * ∑ q ∈ Finset.range (cnt j), f (ω (j.1 + q * T)) =
        wt j * (r_j j * ∑ q ∈ Finset.range (cnt j), f (ω (j.1 + q * T)))
      dsimp only [wt, r_j]
      by_cases hj : cnt j = 0
      · simp [hj]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
        field_simp [Nat.cast_ne_zero.mpr hj, Nat.cast_ne_zero.mpr hN.ne']
    rw [hlin]
    exact exp_weighted_sum_le wt
      (fun j ↦ r_j j * ∑ q ∈ Finset.range (cnt j), f (ω (j.1 + q * T))) hwt_nn hwt_sum
  let P := markovPathLaw hφ hM
  have hint_lhs := integrable_exp_sum_bounded P f hf_abs id N t
  have hint_j (j : Fin T) : Integrable (fun ω ↦
      wt j * Real.exp (r_j j * ∑ q ∈ Finset.range (cnt j), f (ω (j.1 + q * T)))) P :=
    (integrable_exp_sum_bounded P f hf_abs (fun q ↦ j.1 + q * T) (cnt j) (r_j j)).const_mul (wt j)
  obtain ⟨hint_sum, hsum_int_eq⟩ := integral_finset_sum_real Finset.univ fun j _ ↦ hint_j j
  set B_target :=
    piNorm π φ * Real.exp ((t + 18 * (T : ℝ) * t ^ 2) * (N : ℝ) * ∑ x : S, π x * f x)
  calc
    ∫ ω, Real.exp (t * ∑ i ∈ Finset.range N, f (ω i)) ∂P
        ≤ ∫ ω, (∑ j : Fin T,
            wt j * Real.exp (r_j j * ∑ q ∈ Finset.range (cnt j), f (ω (j.1 + q * T)))) ∂P :=
          integral_mono hint_lhs hint_sum hconv_pt
    _ = ∑ j : Fin T,
          wt j * ∫ ω, Real.exp (r_j j * ∑ q ∈ Finset.range (cnt j), f (ω (j.1 + q * T))) ∂P := by
          rw [hsum_int_eq]
          exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    _ ≤ ∑ j : Fin T, wt j * B_target := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hj0 : cnt j = 0
          · simp [wt, hj0]
          · have hj_pos : 0 < cnt j := Nat.pos_of_ne_zero hj0
            have hc_pos : (0 : ℝ) < (cnt j : ℝ) := Nat.cast_pos.mpr hj_pos
            have hrj_le : |r_j j| ≤ 2 * (T : ℝ) * |t| := by
              dsimp only [r_j]
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj0, abs_div, abs_mul, Nat.abs_cast,
                Nat.abs_cast, div_le_iff₀ hc_pos]
              nlinarith [hcnt_lower j hj_pos, abs_nonneg t]
            have hstr := integral_exp_stride_le hM hπ hstat hpos hφ hmix hf
              (hrj_le.trans (by linarith)) j.1 hj_pos
            refine mul_le_mul_of_nonneg_left (hstr.trans ?_) (hwt_nn j)
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (piNorm_nonneg π φ)
            have hrc : r_j j * (cnt j : ℝ) = (N : ℝ) * t := by
              dsimp only [r_j]
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj0]
              field_simp [hc_pos.ne']
            have hr2c : (r_j j) ^ 2 * (cnt j : ℝ) ≤ 2 * (T : ℝ) * t ^ 2 * (N : ℝ) := by
              calc
                (r_j j) ^ 2 * (cnt j : ℝ)
                    = |r_j j| * |r_j j * (cnt j : ℝ)| := by
                      rw [abs_mul, Nat.abs_cast, ← mul_assoc, ← sq, sq_abs]
                _ ≤ (2 * (T : ℝ) * |t|) * ((N : ℝ) * |t|) := by
                      rw [hrc, abs_mul, Nat.abs_cast]
                      exact mul_le_mul_of_nonneg_right hrj_le (by positivity)
                _ = 2 * (T : ℝ) * |t| ^ 2 * (N : ℝ) := by ring
                _ = 2 * (T : ℝ) * t ^ 2 * (N : ℝ) := by rw [sq_abs]
            have hμ_nn : 0 ≤ ∑ x : S, π x * f x :=
              Finset.sum_nonneg fun x _ ↦ mul_nonneg (hπ.nonneg x) (hf x).1
            rw [show (r_j j + 9 * (r_j j) ^ 2) * (cnt j : ℝ) =
              r_j j * (cnt j : ℝ) + 9 * ((r_j j) ^ 2 * (cnt j : ℝ)) by ring, hrc]
            exact mul_le_mul_of_nonneg_right (by linarith) hμ_nn
    _ = B_target := by rw [← Finset.sum_mul, hwt_sum, one_mul]

/-- **Lemma D.8 (upper tail, `thm:estimation-state`, Chung et al. 2012 Theorem 3.1)**:
multiplicative Chernoff upper tail bound for weighted Markov chain sums `∑ i : Fin N, f (ω i)`. -/
theorem markov_state_visit_chernoff_upper {k N : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    {π φ f : Fin k → ℝ} (hM : IsStochasticMatrix M) (hπ : IsProbDist π)
    (hstat : IsStationaryMeasure M π) (hpos : ∀ x, 0 < π x) (hφ : IsProbDist φ)
    {ε : ℝ} (hε : ε ≤ 1 / 8) (hmix_ex : ∃ t : ℕ, M.maxTvDist π t ≤ ε)
    (hT_pos : 0 < M.mixingTime π ε) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    let T := M.mixingTime π ε
    let μ := ∑ x : Fin k, π x * f x
    (markovPathLaw hφ hM).real
        {ω | (1 + δ) * μ * (N : ℝ) ≤ ∑ i : Fin N, f (ω i.1)} ≤
      piNorm π φ *
        Real.exp (-min (δ ^ 2) δ * μ * (N : ℝ) / (72 * (T : ℝ))) := by
  intro T μ
  by_cases hN0 : N = 0
  · subst hN0
    simp only [Nat.cast_zero, mul_zero, zero_div, Real.exp_zero, mul_one, Finset.univ_eq_empty,
      Finset.sum_empty]
    exact (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp)).trans
      (one_le_piNorm hπ hpos hφ)
  have hN : 0 < N := Nat.pos_of_ne_zero hN0
  have hmix8 : M.maxTvDist π T ≤ 1 / 8 := (Matrix.maxTvDist_mixingTime_le hmix_ex).trans hε
  let t : ℝ := min δ 1 / (36 * (T : ℝ))
  have hT_real : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  have ht_nn : 0 ≤ t := div_nonneg (le_min hδ zero_le_one) (by positivity)
  have ht_bd : |t| * (T : ℝ) ≤ 1 / 32 := by
    rw [abs_of_nonneg ht_nn]; dsimp only [t]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [min_le_right δ 1]
  let P := markovPathLaw hφ hM
  let S_N : (ℕ → Fin k) → ℝ := fun ω ↦ ∑ i ∈ Finset.range N, f (ω i)
  have hsum_eq (ω : ℕ → Fin k) : (∑ i : Fin N, f (ω i.1)) = S_N ω :=
    Fin.sum_univ_eq_sum_range (fun i ↦ f (ω i)) N
  simp_rw [hsum_eq]
  have hint := integrable_exp_sum_bounded P f
    (fun x ↦ by rw [abs_of_nonneg (hf x).1]; exact (hf x).2) id N t
  set a := (1 + δ) * μ * (N : ℝ)
  have hsub : {ω | a ≤ S_N ω} ⊆ {ω | Real.exp (t * a) ≤ Real.exp (t * S_N ω)} := fun ω hω ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω ht_nn)
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hint (Real.exp (t * a))
  have hmgf := integral_exp_markov_sum_le hM hπ hstat hpos hφ hT_pos hmix8 hf hN ht_bd
  calc
    P.real {ω | a ≤ S_N ω}
        ≤ Real.exp (-(t * a)) *
            (Real.exp (t * a) * P.real {ω | Real.exp (t * a) ≤ Real.exp (t * S_N ω)}) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
          exact measureReal_mono hsub
    _ ≤ Real.exp (-(t * a)) *
          (piNorm π φ * Real.exp ((t + 18 * (T : ℝ) * t ^ 2) * (N : ℝ) * μ)) :=
        mul_le_mul_of_nonneg_left (hm.trans hmgf) (Real.exp_pos _).le
    _ = piNorm π φ * Real.exp ((18 * (T : ℝ) * t ^ 2 - δ * t) * (μ * (N : ℝ))) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; dsimp only [a]; ring
    _ ≤ piNorm π φ * Real.exp (-min (δ ^ 2) δ * μ * (N : ℝ) / (72 * (T : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (piNorm_nonneg π φ)
        have hμN : 0 ≤ μ * (N : ℝ) :=
          mul_nonneg (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hπ.nonneg x) (hf x).1)
            (Nat.cast_nonneg N)
        have hrate : 18 * (T : ℝ) * t ^ 2 - δ * t ≤ -min (δ ^ 2) δ / (72 * (T : ℝ)) := by
          dsimp only [t]
          by_cases hδ1 : δ ≤ 1
          · rw [min_eq_left hδ1, min_eq_left (show δ ^ 2 ≤ δ by nlinarith)]
            field_simp [hT_real.ne']; linarith
          · push Not at hδ1
            rw [min_eq_right hδ1.le, min_eq_right (show δ ≤ δ ^ 2 by nlinarith)]
            field_simp [hT_real.ne']; linarith
        exact (mul_le_mul_of_nonneg_right hrate hμN).trans_eq (by ring)

/-- **Lemma D.8 (lower tail, `thm:estimation-state`, Chung et al. 2012 Theorem 3.1)**:
for `0 ≤ δ ≤ 1`, `P[∑ i : Fin N, f (ω i) ≤ (1 - δ) * μ * N] ≤ ‖φ‖_π * exp (-δ² μ N / (72 T))`. -/
theorem markov_state_visit_chernoff_lower {k N : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    {π φ f : Fin k → ℝ} (hM : IsStochasticMatrix M) (hπ : IsProbDist π)
    (hstat : IsStationaryMeasure M π) (hpos : ∀ x, 0 < π x) (hφ : IsProbDist φ)
    {ε : ℝ} (hε : ε ≤ 1 / 8) (hmix_ex : ∃ t : ℕ, M.maxTvDist π t ≤ ε)
    (hT_pos : 0 < M.mixingTime π ε) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    let T := M.mixingTime π ε
    let μ := ∑ x : Fin k, π x * f x
    (markovPathLaw hφ hM).real
        {ω | ∑ i : Fin N, f (ω i.1) ≤ (1 - δ) * μ * (N : ℝ)} ≤
      piNorm π φ *
        Real.exp (-δ ^ 2 * μ * (N : ℝ) / (72 * (T : ℝ))) := by
  intro T μ
  by_cases hN0 : N = 0
  · subst hN0
    simp only [Nat.cast_zero, mul_zero, zero_div, Real.exp_zero, mul_one, Finset.univ_eq_empty,
      Finset.sum_empty]
    exact (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp)).trans
      (one_le_piNorm hπ hpos hφ)
  have hN : 0 < N := Nat.pos_of_ne_zero hN0
  have hmix8 : M.maxTvDist π T ≤ 1 / 8 := (Matrix.maxTvDist_mixingTime_le hmix_ex).trans hε
  let s : ℝ := δ / (36 * (T : ℝ))
  have hT_real : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  have hs_nn : 0 ≤ s := div_nonneg hδ0 (by positivity)
  have hs_bd : |-s| * (T : ℝ) ≤ 1 / 32 := by
    rw [abs_neg, abs_of_nonneg hs_nn]; dsimp only [s]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  let P := markovPathLaw hφ hM
  let S_N : (ℕ → Fin k) → ℝ := fun ω ↦ ∑ i ∈ Finset.range N, f (ω i)
  have hsum_eq (ω : ℕ → Fin k) : (∑ i : Fin N, f (ω i.1)) = S_N ω :=
    Fin.sum_univ_eq_sum_range (fun i ↦ f (ω i)) N
  simp_rw [hsum_eq]
  have hint := integrable_exp_sum_bounded P f
    (fun x ↦ by rw [abs_of_nonneg (hf x).1]; exact (hf x).2) id N (-s)
  set a := (1 - δ) * μ * (N : ℝ)
  have hsub : {ω | S_N ω ≤ a} ⊆ {ω | Real.exp (-s * a) ≤ Real.exp (-s * S_N ω)} := fun ω hω ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hω (neg_nonpos.mpr hs_nn))
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hint (Real.exp (-s * a))
  have hmgf := integral_exp_markov_sum_le hM hπ hstat hpos hφ hT_pos hmix8 hf hN hs_bd
  calc
    P.real {ω | S_N ω ≤ a}
        ≤ Real.exp (s * a) *
            (Real.exp (-s * a) * P.real {ω | Real.exp (-s * a) ≤ Real.exp (-s * S_N ω)}) := by
          rw [← mul_assoc, ← Real.exp_add, show s * a + -s * a = 0 by ring, Real.exp_zero, one_mul]
          exact measureReal_mono hsub
    _ ≤ Real.exp (s * a) *
          (piNorm π φ * Real.exp ((-s + 18 * (T : ℝ) * (-s) ^ 2) * (N : ℝ) * μ)) :=
        mul_le_mul_of_nonneg_left (hm.trans hmgf) (Real.exp_pos _).le
    _ = piNorm π φ * Real.exp (-δ ^ 2 * μ * (N : ℝ) / (72 * (T : ℝ))) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; dsimp only [a, s]
        field_simp [hT_real.ne']; ring

private theorem integral_exp_stride_stationary_le {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {M : Matrix S S ℝ} {π f : S → ℝ} (hM : IsStochasticMatrix M) (hπ : IsProbDist π)
    (hstat : IsStationaryMeasure M π) {T : ℕ} (hmix : M.maxTvDist π T ≤ 1 / 8)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) {r : ℝ} (hr : |r| ≤ 1 / 16) (j : ℕ)
    {m : ℕ} (hm : 0 < m) :
    ∫ ω, Real.exp (r * ∑ q ∈ Finset.range m, f (ω (j + q * T))) ∂(markovPathLaw hπ hM) ≤
      Real.exp ((r + 9 * r ^ 2) * (m : ℝ) * ∑ x : S, π x * f x) := by
  obtain ⟨m₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let g : S → ℝ := fun z ↦ Real.exp (r * f z)
  let G : (Fin (j + m₀ * T + 1) → S) → ℝ := fun p ↦
    (∏ q : Fin m₀, g (p ⟨j + q.1 * T, by have hq := q.isLt; nlinarith⟩)) *
      g (p (Fin.last (j + m₀ * T)))
  have hrew (ω : ℕ → S) :
      Real.exp (r * ∑ q ∈ Finset.range (m₀ + 1), f (ω (j + q * T))) =
        G (fun i : Fin (j + m₀ * T + 1) ↦ ω i) := by
    rw [Finset.sum_range_succ, mul_add, Real.exp_add, Finset.mul_sum, Real.exp_sum,
      ← Fin.prod_univ_eq_prod_range (fun q ↦ g (ω (j + q * T))) m₀]
    rfl
  simp_rw [hrew]
  rw [integral_markovPathLaw_prefix hπ hM (j + m₀ * T) G,
    sum_finitePathWeight_stride π M j T g m₀ g,
    (isStationaryMeasure_iff (M ^ j) π).mp (hstat.pow j)]
  have hBT : IsStochasticMatrix (M ^ T) := hM.pow T
  have hstatT : IsStationaryMeasure (M ^ T) π := hstat.pow T
  have : Nonempty S := by
    by_contra hE
    have hEmpty : IsEmpty S := not_nonempty_iff.mp hE
    have h0 := hπ.sum_eq_one
    rw [Finset.univ_eq_empty_iff.mpr hEmpty, Finset.sum_empty] at h0
    norm_num at h0
  have htvT (x : S) : tvDistVec ((M ^ T) x) π ≤ 1 / 8 := by
    have hsup := hmix; rw [Matrix.maxTvDist_eq_sup'] at hsup
    exact (Finset.le_sup' (f := fun z : S ↦ tvDistVec ((M ^ T) z) π) (Finset.mem_univ x)).trans
      hsup
  set μ := ∑ x : S, π x * f x
  set Γ := 1 + (2 * r + 18 * r ^ 2) * μ
  have hbase : ∑ x : S, π x * (g x) ^ 2 ≤ Γ := by
    simpa [g, hBT.row_sum, hπ.sum_eq_one] using
      l2_tilted_step_le hBT hπ hstatT htvT hf hr (fun _ ↦ 1)
  have hμ_le1 : μ ≤ 1 :=
    (Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hf x).2 (hπ.nonneg x)).trans_eq
      (by simp [hπ.sum_eq_one])
  have hμ_nn : 0 ≤ μ := Finset.sum_nonneg fun x _ ↦ mul_nonneg (hπ.nonneg x) (hf x).1
  have hΓ0 : 0 ≤ Γ := by
    have : -(1 / 16 : ℝ) ≤ r := by linarith [neg_abs_le r]
    dsimp only [Γ]; nlinarith [sq_nonneg r]
  let u := tiltedStep (M ^ T) g g m₀
  have hu_l2 : ∑ x : S, π x * (u x) ^ 2 ≤ Γ ^ (m₀ + 1) :=
    (l2_tiltedStep_le hBT hπ hstatT htvT hf hr m₀ g).trans
      ((mul_le_mul_of_nonneg_left hbase (pow_nonneg hΓ0 m₀)).trans_eq (pow_succ Γ m₀).symm)
  have hcs_stat : ∑ y : S, π y * u y ≤ Real.sqrt (∑ y : S, π y * (u y) ^ 2) := by
    have hcs := sum_cauchy_schwarz (fun y ↦ Real.sqrt (π y)) (fun y ↦ Real.sqrt (π y) * u y)
    have heq : ∑ y : S, π y * u y = ∑ y : S, Real.sqrt (π y) * (Real.sqrt (π y) * u y) :=
      Finset.sum_congr rfl fun y _ ↦ by
        rw [← mul_assoc, Real.mul_self_sqrt (hπ.nonneg y)]
    have ha2 : (∑ y : S, (Real.sqrt (π y)) ^ 2) = 1 :=
      (Finset.sum_congr rfl fun y _ ↦ Real.sq_sqrt (hπ.nonneg y)).trans hπ.sum_eq_one
    have hb2 : (∑ y : S, (Real.sqrt (π y) * u y) ^ 2) = ∑ y : S, π y * (u y) ^ 2 :=
      Finset.sum_congr rfl fun y _ ↦ by rw [mul_pow, Real.sq_sqrt (hπ.nonneg y)]
    rw [← heq, ha2, hb2, one_mul] at hcs
    have hrhs := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq_eq_abs] at hrhs
    exact (le_abs_self _).trans hrhs
  have hΓ_exp :
      Real.sqrt (Γ ^ (m₀ + 1)) ≤ Real.exp ((r + 9 * r ^ 2) * ((m₀ + 1 : ℕ) : ℝ) * μ) := by
    have h1 : Γ ≤ Real.exp ((2 * r + 18 * r ^ 2) * μ) := by
      dsimp only [Γ]; linarith [Real.add_one_le_exp ((2 * r + 18 * r ^ 2) * μ)]
    have h2 := (pow_le_pow_left₀ hΓ0 h1 (m₀ + 1)).trans_eq (Real.exp_nat_mul _ _).symm
    have h3 := Real.sqrt_le_sqrt h2
    rw [show ((m₀ + 1 : ℕ) : ℝ) * ((2 * r + 18 * r ^ 2) * μ) =
      2 * ((r + 9 * r ^ 2) * ((m₀ + 1 : ℕ) : ℝ) * μ) by ring, two_mul, Real.exp_add, ← sq,
      Real.sqrt_sq (Real.exp_pos _).le] at h3
    exact h3
  exact hcs_stat.trans ((Real.sqrt_le_sqrt hu_l2).trans hΓ_exp)

/-- Stationary-start Chernoff lower tail on a general finite state space `S` (requiring zero
strict positivity hypothesis on `π`, so it applies directly to lifted transition-edge chains). -/
theorem markov_stationary_chernoff_lower {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {N T : ℕ} {M : Matrix S S ℝ} {π f : S → ℝ}
    (hM : IsStochasticMatrix M) (hπ : IsProbDist π) (hstat : IsStationaryMeasure M π)
    (hT_pos : 0 < T) (hmix : M.maxTvDist π T ≤ 1 / 8) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    let μ := ∑ x : S, π x * f x
    (markovPathLaw hπ hM).real
        {ω | ∑ i : Fin N, f (ω i.1) ≤ (1 - δ) * μ * (N : ℝ)} ≤
      Real.exp (-δ ^ 2 * μ * (N : ℝ) / (72 * (T : ℝ))) := by
  intro μ
  by_cases hN0 : N = 0
  · subst hN0
    simp only [Nat.cast_zero, mul_zero, zero_div, Real.exp_zero, Finset.univ_eq_empty,
      Finset.sum_empty]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp)
  have hN : 0 < N := Nat.pos_of_ne_zero hN0
  let s : ℝ := δ / (36 * (T : ℝ))
  have hT_real : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  have hs_nn : 0 ≤ s := div_nonneg hδ0 (by positivity)
  have ht_bd : |-s| * (T : ℝ) ≤ 1 / 32 := by
    rw [abs_neg, abs_of_nonneg hs_nn]; dsimp only [s]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  let cnt : Fin T → ℕ := fun j ↦ ((Finset.range N).filter fun i ↦ i % T = j.1).card
  have hcnt_sum : ∑ j : Fin T, cnt j = N := residue_card_sum hT_pos
  have hcnt_lower (j : Fin T) (hj : 0 < cnt j) : (N : ℝ) ≤ 2 * (T : ℝ) * (cnt j : ℝ) := by
    by_cases hNT : N < 2 * T
    · exact_mod_cast (show N ≤ 2 * T * cnt j by nlinarith)
    · push Not at hNT
      have hquot : N / T ≤ cnt j := by
        have hsub : (Finset.range (N / T)).image (fun q ↦ j.1 + q * T) ⊆
            (Finset.range N).filter (fun i ↦ i % T = j.1) := by
          intro r hr
          rcases Finset.mem_image.mp hr with ⟨q, hq, rfl⟩
          have hq_lt := Finset.mem_range.mp hq
          have h1 : q * T + T ≤ (N / T) * T := by
            simpa [add_mul, one_mul] using Nat.mul_le_mul_right T hq_lt
          have hle : (N / T) * T ≤ N := Nat.div_mul_le_self N T
          have hjlt := j.isLt
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]⟩
        have hcard := Finset.card_le_card hsub
        rwa [Finset.card_image_of_injective _ (fun a b hab ↦ by nlinarith),
          Finset.card_range] at hcard
      have hdiv2 : 2 ≤ N / T := (Nat.le_div_iff_mul_le hT_pos).mpr hNT
      exact_mod_cast (show N ≤ 2 * T * cnt j by
        have := Nat.div_add_mod N T; have := Nat.mod_lt N hT_pos; have := Nat.mul_comm T (N / T)
        nlinarith)
  let wt : Fin T → ℝ := fun j ↦ (cnt j : ℝ) / (N : ℝ)
  let r_j : Fin T → ℝ := fun j ↦ if cnt j = 0 then 0 else (N : ℝ) * (-s) / (cnt j : ℝ)
  have hwt_nn (j : Fin T) : 0 ≤ wt j := by dsimp only [wt]; positivity
  have hwt_sum : ∑ j : Fin T, wt j = 1 := by
    dsimp only [wt]
    rw [← Finset.sum_div, ← Nat.cast_sum, hcnt_sum, div_self (Nat.cast_ne_zero.mpr hN.ne')]
  have hf_abs (x : S) : |f x| ≤ 1 := by rw [abs_of_nonneg (hf x).1]; exact (hf x).2
  let P := markovPathLaw hπ hM
  let S_N : (ℕ → S) → ℝ := fun ω ↦ ∑ i ∈ Finset.range N, f (ω i)
  have hsum_eq (ω : ℕ → S) : (∑ i : Fin N, f (ω i.1)) = S_N ω :=
    Fin.sum_univ_eq_sum_range (fun i ↦ f (ω i)) N
  simp_rw [hsum_eq]
  have hint := integrable_exp_sum_bounded P f hf_abs id N (-s)
  have hint_j (j : Fin T) : Integrable (fun ω ↦
      wt j * Real.exp (r_j j * ∑ q ∈ Finset.range (cnt j), f (ω (j.1 + q * T)))) P :=
    (integrable_exp_sum_bounded P f hf_abs (fun q ↦ j.1 + q * T) (cnt j) (r_j j)).const_mul (wt j)
  obtain ⟨hint_sum, hsum_int_eq⟩ := integral_finset_sum_real Finset.univ fun j _ ↦ hint_j j
  have hconv_pt (ω : ℕ → S) :
      Real.exp (-s * S_N ω) ≤
        ∑ j : Fin T, wt j * Real.exp (r_j j * ∑ q ∈ Finset.range (cnt j), f (ω (j.1 + q * T))) := by
    have hlin : -s * S_N ω =
        ∑ j : Fin T, wt j * (r_j j * ∑ q ∈ Finset.range (cnt j), f (ω (j.1 + q * T))) := by
      dsimp only [S_N]
      rw [residue_sum_split hT_pos ω f, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change -s * ∑ q ∈ Finset.range (cnt j), f (ω (j.1 + q * T)) =
        wt j * (r_j j * ∑ q ∈ Finset.range (cnt j), f (ω (j.1 + q * T)))
      dsimp only [wt, r_j]
      by_cases hj : cnt j = 0
      · simp [hj]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
        field_simp [Nat.cast_ne_zero.mpr hj, Nat.cast_ne_zero.mpr hN.ne']
    rw [hlin]
    exact exp_weighted_sum_le wt
      (fun j ↦ r_j j * ∑ q ∈ Finset.range (cnt j), f (ω (j.1 + q * T))) hwt_nn hwt_sum
  have hmgf : ∫ ω, Real.exp (-s * S_N ω) ∂P ≤
      Real.exp ((-s + 18 * (T : ℝ) * (-s) ^ 2) * (N : ℝ) * μ) := by
    set B_target := Real.exp ((-s + 18 * (T : ℝ) * (-s) ^ 2) * (N : ℝ) * μ)
    calc
      ∫ ω, Real.exp (-s * S_N ω) ∂P
          ≤ ∫ ω, (∑ j : Fin T,
              wt j * Real.exp (r_j j * ∑ q ∈ Finset.range (cnt j), f (ω (j.1 + q * T)))) ∂P :=
            integral_mono hint hint_sum hconv_pt
      _ = ∑ j : Fin T,
            wt j * ∫ ω, Real.exp (r_j j * ∑ q ∈ Finset.range (cnt j), f (ω (j.1 + q * T))) ∂P := by
            rw [hsum_int_eq]; exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
      _ ≤ ∑ j : Fin T, wt j * B_target := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            by_cases hj0 : cnt j = 0
            · simp [wt, hj0]
            · have hj_pos : 0 < cnt j := Nat.pos_of_ne_zero hj0
              have hc_pos : (0 : ℝ) < (cnt j : ℝ) := Nat.cast_pos.mpr hj_pos
              have hrj_le : |r_j j| ≤ 2 * (T : ℝ) * |-s| := by
                dsimp only [r_j]
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj0, abs_div, abs_mul, Nat.abs_cast,
                  Nat.abs_cast, div_le_iff₀ hc_pos]
                nlinarith [hcnt_lower j hj_pos, abs_nonneg (-s)]
              have hstr := integral_exp_stride_stationary_le hM hπ hstat hmix hf
                (hrj_le.trans (by linarith)) j.1 hj_pos
              refine mul_le_mul_of_nonneg_left (hstr.trans (Real.exp_le_exp.mpr ?_)) (hwt_nn j)
              have hrc : r_j j * (cnt j : ℝ) = (N : ℝ) * (-s) := by
                dsimp only [r_j]
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj0]; field_simp [hc_pos.ne']
              have hr2c : (r_j j) ^ 2 * (cnt j : ℝ) ≤ 2 * (T : ℝ) * (-s) ^ 2 * (N : ℝ) := by
                calc
                  (r_j j) ^ 2 * (cnt j : ℝ)
                      = |r_j j| * |r_j j * (cnt j : ℝ)| := by
                        rw [abs_mul, Nat.abs_cast, ← mul_assoc, ← sq, sq_abs]
                  _ ≤ (2 * (T : ℝ) * |-s|) * ((N : ℝ) * |-s|) := by
                        rw [hrc, abs_mul, Nat.abs_cast]
                        exact mul_le_mul_of_nonneg_right hrj_le (by positivity)
                  _ = 2 * (T : ℝ) * |-s| ^ 2 * (N : ℝ) := by ring
                  _ = 2 * (T : ℝ) * (-s) ^ 2 * (N : ℝ) := by rw [sq_abs]
              have hμ_nn : 0 ≤ μ := Finset.sum_nonneg fun x _ ↦ mul_nonneg (hπ.nonneg x) (hf x).1
              rw [show (r_j j + 9 * (r_j j) ^ 2) * (cnt j : ℝ) =
                r_j j * (cnt j : ℝ) + 9 * ((r_j j) ^ 2 * (cnt j : ℝ)) by ring, hrc]
              exact mul_le_mul_of_nonneg_right (by linarith) hμ_nn
      _ = B_target := by rw [← Finset.sum_mul, hwt_sum, one_mul]
  set a := (1 - δ) * μ * (N : ℝ)
  have hsub : {ω | S_N ω ≤ a} ⊆ {ω | Real.exp (-s * a) ≤ Real.exp (-s * S_N ω)} := fun ω hω ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hω (neg_nonpos.mpr hs_nn))
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hint (Real.exp (-s * a))
  calc
    P.real {ω | S_N ω ≤ a}
        ≤ Real.exp (s * a) *
            (Real.exp (-s * a) * P.real {ω | Real.exp (-s * a) ≤ Real.exp (-s * S_N ω)}) := by
          rw [← mul_assoc, ← Real.exp_add, show s * a + -s * a = 0 by ring, Real.exp_zero, one_mul]
          exact measureReal_mono hsub
    _ ≤ Real.exp (s * a) * Real.exp ((-s + 18 * (T : ℝ) * (-s) ^ 2) * (N : ℝ) * μ) :=
        mul_le_mul_of_nonneg_left (hm.trans hmgf) (Real.exp_pos _).le
    _ = Real.exp (-δ ^ 2 * μ * (N : ℝ) / (72 * (T : ℝ))) := by
        rw [← Real.exp_add]; congr 1; dsimp only [a, s]; field_simp [hT_real.ne']; ring

end StateEstimation

end Papers.arxiv_2510_07500
