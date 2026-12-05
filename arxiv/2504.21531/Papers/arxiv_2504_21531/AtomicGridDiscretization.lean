module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrabet Becher, Maher Boudabra, Fathi
   Haggui, "A Numerical scheme to approximate the solution of the planar Skorokhod embedding
   problem", arXiv:2504.21531, https://arxiv.org/abs/2504.21531. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Probability.CDF
public import Papers.arxiv_2504_21531.GridDiscretization
public import Papers.arxiv_2504_21531.QuantileConvergence
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Quantile

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.Monotone
import TauCeti.Probability.Cdf

/-!
# Finite-Atom Uniform-Grid Discretization and Quantile Error Estimates

This module formalizes the finite-atom uniform-grid discretization framework and `L¹(0, 1)`
quantile convergence rate bounds from Section 2 of Becher, Boudabra, and Haggui
(`arXiv:2504.21531`, lines 521–665):

* **Finite-atom grid measures** (`atomicGridMeasure`, `atomicProbGridMeasure`): for a probability
  measure `μ` supported on `(a, b]` with finite atom set `A ⊂ (a, b)`, `atomicGridMeasure` keeps
  increments `F(x_k) - F(x_{k-1})` on grid cells `[x_{k-1}, x_k]` disjoint from `A` and places
  exact point masses `μ {y}` at every `y ∈ A`. Placing the residual missing cell mass at `b`
  yields the genuine probability measure `atomicProbGridMeasure`, which agrees with
  `atomicGridMeasure` on `(-∞, b)` and reduces to the atomless grid measure when `A = ∅`.
* **Weak convergence** (`tendsto_atomicGridMeasure_real_Iic`,
  `weaklyConvergesTo_atomicProbGridMeasure`): pointwise convergence `(μ_{n+1}).real (Iic x) → F(x)`
  everywhere on `ℝ` and weak convergence `atomicProbGridMeasure μ a b A (n + 1) ⇒ μ`
  (Theorem `\label{=00005Cmu_n}`).
* **Boundary remainder `ϖ_{n, A}` and `L¹(0, 1)` quantile error** (`atomicGridBoundaryError`,
  `tendsto_atomicGridBoundaryError`, `integral_abs_quantile_sub_atomicProbGridMeasure_le`,
  `integral_abs_quantile_sub_atomicProbGridMeasure_le_quadratic`): explicit cell-deficit remainder
  `ϖ_{n, A} → 0` giving `‖q - q_{n+1}‖_{L¹(0, 1)} ≤ (b - a)/(n + 1) + ϖ_{n, A}`
  (Proposition `\label{estimate}`), sharpening to `α / (n + 1) + β / (n + 1)²` when `cdf μ` is
  Lipschitz on each connected component `[u, v] ⊆ [a, b] \ A`.

## Main declarations

* `Papers.«arxiv-2504.21531».atomicGridMeasure`
* `Papers.«arxiv-2504.21531».atomicGridMeasure_empty`
* `Papers.«arxiv-2504.21531».isFiniteMeasure_atomicGridMeasure`
* `Papers.«arxiv-2504.21531».paperEndpointAtomicGridMeasure`
* `Papers.«arxiv-2504.21531».erratum_atomicGrid_irrational_atom`
* `Papers.«arxiv-2504.21531».atomicProbGridMeasure`
* `Papers.«arxiv-2504.21531».isProbabilityMeasure_atomicProbGridMeasure`
* `Papers.«arxiv-2504.21531».tendsto_atomicGridMeasure_real_Iic`
* `Papers.«arxiv-2504.21531».weaklyConvergesTo_atomicProbGridMeasure`
* `Papers.«arxiv-2504.21531».atomicGridBoundaryError`
* `Papers.«arxiv-2504.21531».tendsto_atomicGridBoundaryError`
* `Papers.«arxiv-2504.21531».integral_abs_quantile_sub_atomicProbGridMeasure_le`
* `Papers.«arxiv-2504.21531».integral_abs_quantile_sub_atomicProbGridMeasure_le_quadratic`

## Source correspondence

Corresponds to `NumericalApproach.tex` (`arXiv:2504.21531`,
Section 2, lines 521–665):
* Equation `\label{=00005Cmu_n}` and Theorem at lines 547–553 (`atomicGridMeasure`,
  `atomicProbGridMeasure`, `tendsto_atomicGridMeasure_real_Iic`,
  `weaklyConvergesTo_atomicProbGridMeasure`)
* Proposition `\label{estimate}` and remainder `ϖ_{n, A}` at lines 592–623
  (`atomicGridBoundaryError`, `tendsto_atomicGridBoundaryError`,
  `integral_abs_quantile_sub_atomicProbGridMeasure_le`)
* Bounded-density `O(1/n + 1/n²)` quantile bound at lines 634–665
  (`integral_abs_quantile_sub_atomicProbGridMeasure_le_quadratic`)

## Formalization notes

* **Section 2, Theorem `\label{=00005Cmu_n}`, line 550 (`erratum_atomicGrid_irrational_atom`)**:
  The printed formula `paperEndpointAtomicGridMeasure` excludes cell `k` only when neither
  endpoint `x_{k-1}` nor `x_k` lies in `A`. When an atom `y ∈ A` falls strictly inside
  `(x_{k-1}, x_k)` (for example `y = √2 / 2 ∈ (0, 1)`, which is irrational and never equals a
  rational grid point `k / (n + 1)`), `y` is counted both in `F(x_k) - F(x_{k-1})` and in
  `μ {y} δ_y`, giving total mass `3 / 2 ≠ 1` and cumulative mass `3 / 2` at `x = 1`. Filtering
  instead by closed-cell disjointness `Disjoint (Icc x_{k-1} x_k) A` (`atomicGridMeasure`) avoids
  double-counting, and placing the residual continuous mass of dropped atom-bearing cells at `b`
  (`atomicProbGridMeasure`) yields a genuine probability measure for every `n ≥ 1`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2504_21531

private lemma filter_classical_eq {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    @Finset.filter α p (Classical.decPred p) s = s.filter p := by
  congr 1

private noncomputable def badCellSet (a b : ℝ) (A : Finset ℝ) (N : ℕ) : Finset ℕ :=
  @Finset.filter ℕ
    (fun k ↦ ¬ Disjoint (Icc (gridPoint a b N (k - 1)) (gridPoint a b N k)) (A : Set ℝ))
    (Classical.decPred _) (Finset.Icc 1 N)

private lemma mem_badCellSet {a b : ℝ} {A : Finset ℝ} {N k : ℕ} :
    k ∈ badCellSet a b A N ↔
      k ∈ Finset.Icc 1 N ∧
        ¬ Disjoint (Icc (gridPoint a b N (k - 1)) (gridPoint a b N k)) (A : Set ℝ) := by
  simp [badCellSet]

private lemma badCellSet_subset {a b : ℝ} {A : Finset ℝ} {N : ℕ} :
    badCellSet a b A N ⊆ Finset.Icc 1 N := fun _ hk ↦ (mem_badCellSet.mp hk).1

/-! ### Finite-atom uniform-grid measures and endpoint-condition counterexample -/

/-- The finite-atom uniform-grid discrete measure on `[a, b]` with atom set `A`: grid cells
`[x_{k-1}, x_k]` disjoint from `A` carry mass `F(x_k) - F(x_{k-1})` at `x_k`, while each atom
`y ∈ A` carries its exact mass `μ {y}`. -/
def atomicGridMeasure (μ : Measure ℝ) (a b : ℝ) (A : Finset ℝ) (n : ℕ) : Measure ℝ :=
  (∑ k ∈ @Finset.filter ℕ
      (fun k ↦ Disjoint
        (Icc (a + (b - a) * ((k - 1 : ℕ) : ℝ) / (n : ℝ))
          (a + (b - a) * (k : ℝ) / (n : ℝ)))
        (A : Set ℝ))
      (Classical.decPred _) (Finset.Icc 1 n),
    ENNReal.ofReal
      (cdf μ (a + (b - a) * (k : ℝ) / (n : ℝ)) -
        cdf μ (a + (b - a) * ((k - 1 : ℕ) : ℝ) / (n : ℝ))) •
      Measure.dirac (a + (b - a) * (k : ℝ) / (n : ℝ))) +
  ∑ y ∈ A, μ {y} • Measure.dirac y

/-- Unfolding lemma for `atomicGridMeasure`. -/
lemma atomicGridMeasure_def (μ : Measure ℝ) (a b : ℝ) (A : Finset ℝ) (n : ℕ) :
    atomicGridMeasure μ a b A n =
      (∑ k ∈ @Finset.filter ℕ
          (fun k ↦ Disjoint
            (Icc (a + (b - a) * ((k - 1 : ℕ) : ℝ) / (n : ℝ))
              (a + (b - a) * (k : ℝ) / (n : ℝ)))
            (A : Set ℝ))
          (Classical.decPred _) (Finset.Icc 1 n),
        ENNReal.ofReal
          (cdf μ (a + (b - a) * (k : ℝ) / (n : ℝ)) -
            cdf μ (a + (b - a) * ((k - 1 : ℕ) : ℝ) / (n : ℝ))) •
          Measure.dirac (a + (b - a) * (k : ℝ) / (n : ℝ))) +
      ∑ y ∈ A, μ {y} • Measure.dirac y :=
  rfl

/-- Set-evaluation formula for `atomicGridMeasure`. -/
lemma atomicGridMeasure_apply (μ : Measure ℝ) (a b : ℝ) (A : Finset ℝ) (n : ℕ) (s : Set ℝ) :
    atomicGridMeasure μ a b A n s =
      (∑ k ∈ @Finset.filter ℕ
          (fun k ↦ Disjoint
            (Icc (a + (b - a) * ((k - 1 : ℕ) : ℝ) / (n : ℝ))
              (a + (b - a) * (k : ℝ) / (n : ℝ)))
            (A : Set ℝ))
          (Classical.decPred _) (Finset.Icc 1 n),
        ENNReal.ofReal
          (cdf μ (a + (b - a) * (k : ℝ) / (n : ℝ)) -
            cdf μ (a + (b - a) * ((k - 1 : ℕ) : ℝ) / (n : ℝ))) *
          Measure.dirac (a + (b - a) * (k : ℝ) / (n : ℝ)) s) +
      ∑ y ∈ A, μ {y} * Measure.dirac y s := by
  simp [atomicGridMeasure_def]

/-- When `A = ∅`, `atomicGridMeasure` reduces identically to the atomless uniform-grid measure. -/
@[simp]
lemma atomicGridMeasure_empty (μ : Measure ℝ) (a b : ℝ) (n : ℕ) :
    atomicGridMeasure μ a b ∅ n =
      ∑ k ∈ Finset.Icc 1 n,
        ENNReal.ofReal
          (cdf μ (a + (b - a) * (k : ℝ) / (n : ℝ)) -
            cdf μ (a + (b - a) * ((k - 1 : ℕ) : ℝ) / (n : ℝ))) •
          Measure.dirac (a + (b - a) * (k : ℝ) / (n : ℝ)) := by
  simp [atomicGridMeasure_def]

/-- For any finite measure `μ`, `atomicGridMeasure μ a b A n` is a finite measure. -/
instance isFiniteMeasure_atomicGridMeasure (μ : Measure ℝ) [IsFiniteMeasure μ]
    (a b : ℝ) (A : Finset ℝ) (n : ℕ) :
    IsFiniteMeasure (atomicGridMeasure μ a b A n) := by
  constructor
  rw [atomicGridMeasure_apply]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · exact ENNReal.sum_lt_top.mpr fun _ _ ↦
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  · exact ENNReal.sum_lt_top.mpr fun _ _ ↦
      ENNReal.mul_lt_top (measure_lt_top μ _) (measure_lt_top _ _)

/-- The literal atomic grid measure printed in eq. `\label{=00005Cmu_n}` of `arXiv:2504.21531`
(line 550), which excludes cell `k` only when `x_{k-1} ∉ A ∧ x_k ∉ A`. -/
def paperEndpointAtomicGridMeasure (μ : Measure ℝ) (a b : ℝ) (A : Finset ℝ) (n : ℕ) :
    Measure ℝ :=
  (∑ k ∈ (Finset.Icc 1 n).filter
      (fun k ↦ a + (b - a) * ((k - 1 : ℕ) : ℝ) / (n : ℝ) ∉ A ∧
        a + (b - a) * (k : ℝ) / (n : ℝ) ∉ A),
    ENNReal.ofReal
      (cdf μ (a + (b - a) * (k : ℝ) / (n : ℝ)) -
        cdf μ (a + (b - a) * ((k - 1 : ℕ) : ℝ) / (n : ℝ))) •
      Measure.dirac (a + (b - a) * (k : ℝ) / (n : ℝ))) +
  ∑ y ∈ A, μ {y} • Measure.dirac y

/-- Unfolding lemma for `paperEndpointAtomicGridMeasure`. -/
lemma paperEndpointAtomicGridMeasure_def (μ : Measure ℝ) (a b : ℝ) (A : Finset ℝ) (n : ℕ) :
    paperEndpointAtomicGridMeasure μ a b A n =
      (∑ k ∈ (Finset.Icc 1 n).filter
          (fun k ↦ a + (b - a) * ((k - 1 : ℕ) : ℝ) / (n : ℝ) ∉ A ∧
            a + (b - a) * (k : ℝ) / (n : ℝ) ∉ A),
        ENNReal.ofReal
          (cdf μ (a + (b - a) * (k : ℝ) / (n : ℝ)) -
            cdf μ (a + (b - a) * ((k - 1 : ℕ) : ℝ) / (n : ℝ))) •
          Measure.dirac (a + (b - a) * (k : ℝ) / (n : ℝ))) +
      ∑ y ∈ A, μ {y} • Measure.dirac y :=
  rfl

/-- **Source erratum (`arXiv:2504.21531`, Section 2, Theorem `\label{=00005Cmu_n}`, line 550)**:
with the printed endpoint exclusion `x_{k-1}, x_k ∉ A`, an irrational atom `√2 / 2 ∈ (0, 1)` never
hits a rational grid point `k / (n + 1)`, so its mass `1 / 2` is counted twice. For
`μ = (1 / 2) • uniformMeasure 0 1 + (1 / 2) • δ_{√2 / 2}`, the resulting measure has total mass
`3 / 2` and cumulative distribution `3 / 2` at `x = 1`, whereas `cdf μ 1 = 1`. -/
theorem erratum_atomicGrid_irrational_atom (n : ℕ) :
    let a0 : ℝ := Real.sqrt 2 / 2
    let μ : Measure ℝ :=
      (1 / 2 : ℝ≥0∞) • TauCeti.Probability.uniformMeasure 0 1 +
        (1 / 2 : ℝ≥0∞) • Measure.dirac a0
    IsProbabilityMeasure μ ∧
      cdf μ 1 = 1 ∧
      (paperEndpointAtomicGridMeasure μ 0 1 {a0} (n + 1)) univ = 3 / 2 ∧
      (paperEndpointAtomicGridMeasure μ 0 1 {a0} (n + 1)).real (Iic 1) = 3 / 2 := by
  intro a0 μ
  have ha0_pos : 0 < a0 := div_pos (Real.sqrt_pos.mpr zero_lt_two) zero_lt_two
  have ha0_lt_one : a0 < 1 := by
    have hsq : Real.sqrt 2 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt zero_le_two (by norm_num)
    rw [Real.sqrt_sq (by norm_num)] at hsq
    dsimp only [a0]; linarith
  have ha0_irr : Irrational a0 := by
    have h2 : (2 : ℝ) = ((2 : ℚ) : ℝ) := by norm_num
    dsimp only [a0]; rw [h2]; exact irrational_sqrt_two.div_ratCast (by norm_num)
  have hgrid_ne : ∀ j : ℕ, gridPoint 0 1 (n + 1) j ≠ a0 := by
    intro j hj
    have hrat : a0 = ((j : ℤ) : ℝ) / (((n + 1 : ℕ) : ℤ) : ℝ) := by
      rw [← hj, gridPoint_def]; push_cast; ring
    exact ha0_irr.ne_rational (j : ℤ) ((n + 1 : ℕ) : ℤ) hrat
  have hunif_prob : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have hμ_univ : μ univ = 1 := by
    dsimp only [μ]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    exact ENNReal.add_halves 1
  have hμ_prob : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have hμ_zero : cdf μ 0 = 0 := by
    rw [cdf_eq_real, measureReal_def]; dsimp only [μ]
    have h1 : TauCeti.Probability.uniformMeasure 0 1 (Iic 0) = 0 := by
      rw [TauCeti.Probability.uniformMeasure_apply]
      have hinter : Iic (0 : ℝ) ∩ Ioc 0 1 = ∅ := by
        ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
        exact fun hx1 hx2 _ ↦ hx1.not_gt hx2
      simp [hinter]
    have h2 : Measure.dirac a0 (Iic 0) = 0 := by
      rw [Measure.dirac_apply' _ measurableSet_Iic, indicator_of_notMem (not_le.mpr ha0_pos)]
    simp [h1, h2]
  have hμ_one : cdf μ 1 = 1 := by
    rw [cdf_eq_real, measureReal_def]; dsimp only [μ]
    have h1 : TauCeti.Probability.uniformMeasure 0 1 (Iic 1) = 1 := by
      have hinter : Iic (1 : ℝ) ∩ Ioc 0 1 = Ioc 0 1 := by
        ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc, and_iff_right_iff_imp]
        exact fun hx ↦ hx.2
      rw [TauCeti.Probability.uniformMeasure_apply, hinter, Real.volume_Ioc]
      norm_num
    have h2 : Measure.dirac a0 (Iic 1) = 1 := by
      rw [Measure.dirac_apply' _ measurableSet_Iic, indicator_of_mem (mem_Iic.mpr ha0_lt_one.le),
        Pi.one_apply]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      h1, h2, mul_one, ENNReal.add_halves, ENNReal.toReal_one]
  have hμ_atom : μ {a0} = 1 / 2 := by
    dsimp only [μ]
    have h1 : TauCeti.Probability.uniformMeasure 0 1 {a0} = 0 := by
      rw [TauCeti.Probability.uniformMeasure_apply,
        singleton_inter_of_mem (show a0 ∈ Ioc 0 1 from ⟨ha0_pos, ha0_lt_one.le⟩)]
      simp
    simp [h1]
  have hpaper_eq :
      paperEndpointAtomicGridMeasure μ 0 1 {a0} (n + 1) =
        atomlessGridMeasure μ 0 1 (n + 1) + (1 / 2 : ℝ≥0∞) • Measure.dirac a0 := by
    rw [paperEndpointAtomicGridMeasure_def]
    simp only [← gridPoint_def, Finset.sum_singleton, Finset.mem_singleton, hμ_atom]
    rw [Finset.filter_true_of_mem fun k _ ↦ ⟨hgrid_ne (k - 1), hgrid_ne k⟩]
    rfl
  have hatomless_univ : atomlessGridMeasure μ 0 1 (n + 1) univ = 1 :=
    atomlessGridMeasure_univ μ 0 1 (Nat.succ_ne_zero n) hμ_zero hμ_one
  have hatomless_Iic1 : atomlessGridMeasure μ 0 1 (n + 1) (Iic 1) = 1 := by
    rw [← hatomless_univ]
    simp only [atomlessGridMeasure_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : gridPoint 0 1 (n + 1) k ≤ 1 :=
      (gridPoint_mem_Icc zero_le_one (Finset.mem_Icc.mp hk).2).2
    rw [Measure.dirac_apply' _ measurableSet_Iic, indicator_of_mem (mem_Iic.mpr hk_le),
      Pi.one_apply, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply]
  have hhalf_sum : (1 : ℝ≥0∞) + 1 / 2 = 3 / 2 := by
    calc
      (1 : ℝ≥0∞) + 1 / 2 = 2 / 2 + 1 / 2 := by rw [ENNReal.div_self (by norm_num) (by norm_num)]
      _ = (2 + 1) / 2 := ENNReal.add_div.symm
      _ = 3 / 2 := by norm_num
  have hpaper_univ : (paperEndpointAtomicGridMeasure μ 0 1 {a0} (n + 1)) univ = 3 / 2 := by
    rw [hpaper_eq]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hatomless_univ, measure_univ, mul_one, one_div] at hhalf_sum ⊢
    exact hhalf_sum
  have hpaper_Iic1 :
      (paperEndpointAtomicGridMeasure μ 0 1 {a0} (n + 1)).real (Iic 1) = 3 / 2 := by
    rw [measureReal_def, hpaper_eq]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hatomless_Iic1]
    rw [Measure.dirac_apply' _ measurableSet_Iic, indicator_of_mem (mem_Iic.mpr ha0_lt_one.le),
      Pi.one_apply, mul_one, ENNReal.toReal_add ENNReal.one_ne_top (by simp), ENNReal.toReal_one]
    norm_num
  exact ⟨hμ_prob, hμ_one, hpaper_univ, hpaper_Iic1⟩

/-- Probability-normalized finite-atom uniform-grid measure obtained from `atomicGridMeasure` by
placing the missing cell mass `1 - (atomicGridMeasure μ a b A n).real univ` at the right endpoint
`b` (`arXiv:2504.21531`, Section 2, eq. `\label{=00005Cmu_n}`). -/
def atomicProbGridMeasure (μ : Measure ℝ) (a b : ℝ) (A : Finset ℝ) (n : ℕ) : Measure ℝ :=
  atomicGridMeasure μ a b A n +
    ENNReal.ofReal (1 - (atomicGridMeasure μ a b A n).real univ) • Measure.dirac b

/-- Unfolding lemma for `atomicProbGridMeasure`. -/
lemma atomicProbGridMeasure_def (μ : Measure ℝ) (a b : ℝ) (A : Finset ℝ) (n : ℕ) :
    atomicProbGridMeasure μ a b A n =
      atomicGridMeasure μ a b A n +
        ENNReal.ofReal (1 - (atomicGridMeasure μ a b A n).real univ) • Measure.dirac b :=
  rfl

/-- When `A = ∅`, `cdf μ a = 0`, and `cdf μ b = 1`, `atomicProbGridMeasure μ a b ∅ (n + 1)`
equals the atomless uniform-grid measure. -/
lemma atomicProbGridMeasure_empty (μ : Measure ℝ) (a b : ℝ) (n : ℕ)
    (ha : cdf μ a = 0) (hb : cdf μ b = 1) :
    atomicProbGridMeasure μ a b ∅ (n + 1) =
      ∑ k ∈ Finset.Icc 1 (n + 1),
        ENNReal.ofReal
          (cdf μ (a + (b - a) * (k : ℝ) / ((n + 1 : ℕ) : ℝ)) -
            cdf μ (a + (b - a) * ((k - 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))) •
          Measure.dirac (a + (b - a) * (k : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
  have huniv : (atomlessGridMeasure μ a b (n + 1)).real univ = 1 := by
    rw [measureReal_def, atomlessGridMeasure_univ μ a b (Nat.succ_ne_zero n) ha hb,
      ENNReal.toReal_one]
  rw [atomicProbGridMeasure_def, atomicGridMeasure_empty]
  change atomlessGridMeasure μ a b (n + 1) +
    ENNReal.ofReal (1 - (atomlessGridMeasure μ a b (n + 1)).real univ) • Measure.dirac b =
    atomlessGridMeasure μ a b (n + 1)
  rw [huniv, sub_self, ENNReal.ofReal_zero, zero_smul, add_zero]

/-! ### Pointwise CDF decomposition, boundary remainder `ϖ_{n, A}`, and weak convergence -/

private lemma ofReal_cdf_sub_eq_measure_Ioc (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {u v : ℝ} (huv : u ≤ v) :
    ENNReal.ofReal (cdf μ v - cdf μ u) = μ (Ioc u v) := by
  have hsub : Iic u ⊆ Iic v := Iic_subset_Iic.mpr huv
  have hdiff : Iic v \ Iic u = Ioc u v := by ext x; simp
  rw [ENNReal.ofReal_sub _ (cdf_nonneg μ u), ofReal_cdf μ v, ofReal_cdf μ u,
    ← measure_sdiff hsub nullMeasurableSet_Iic (measure_ne_top μ _), hdiff]

private lemma measureReal_Ioc_eq_cdf_sub' (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {u v : ℝ} (huv : u ≤ v) :
    μ.real (Ioc u v) = cdf μ v - cdf μ u := by
  rw [measureReal_def, ← ofReal_cdf_sub_eq_measure_Ioc μ huv,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (monotone_cdf μ huv))]

private lemma grid_Ioc_pairwiseDisjoint {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    ((Finset.Icc 1 n : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun k ↦ Ioc (gridPoint a b n (k - 1)) (gridPoint a b n k)) := by
  intro j _ k _ hjk
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro x hxj hxk
  rcases Nat.lt_or_gt_of_ne hjk with hlt | hgt
  · have hle : gridPoint a b n j ≤ gridPoint a b n (k - 1) := gridPoint_monotone hab n (by omega)
    linarith [hxj.2, hxk.1]
  · have hle : gridPoint a b n k ≤ gridPoint a b n (j - 1) := gridPoint_monotone hab n (by omega)
    linarith [hxk.2, hxj.1]

private lemma grid_Ioc_subset_Ioc {a b : ℝ} (hab : a ≤ b) {n k : ℕ} (hk : k ∈ Finset.Icc 1 n) :
    Ioc (gridPoint a b n (k - 1)) (gridPoint a b n k) ⊆ Ioc a b := by
  have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
  intro x hx
  exact ⟨(gridPoint_mem_Icc hab (by omega : k - 1 ≤ n)).1.trans_lt hx.1,
    hx.2.trans (gridPoint_mem_Icc hab hk_le).2⟩

private lemma atomicGridMeasure_real_Iic_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a ≤ b) (A : Finset ℝ) (n : ℕ) (x : ℝ) :
    (atomicGridMeasure μ a b A n).real (Iic x) =
      (∑ k ∈ @Finset.filter ℕ
          (fun k ↦ Disjoint (Icc (gridPoint a b n (k - 1)) (gridPoint a b n k)) (A : Set ℝ) ∧
            gridPoint a b n k ≤ x)
          (Classical.decPred _) (Finset.Icc 1 n),
        (cdf μ (gridPoint a b n k) - cdf μ (gridPoint a b n (k - 1)))) +
      ∑ y ∈ A.filter (fun y ↦ y ≤ x), μ.real {y} := by
  classical
  simp only [measureReal_def, atomicGridMeasure_apply, ← gridPoint_def, filter_classical_eq,
    ENNReal.toReal_add
      (ENNReal.sum_ne_top.mpr fun _ _ ↦
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.sum_ne_top.mpr fun _ _ ↦
        ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top _ _)),
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _),
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top _ _)]
  congr 1
  · trans ∑ k ∈ (Finset.Icc 1 n).filter
        (fun k ↦ Disjoint (Icc (gridPoint a b n (k - 1)) (gridPoint a b n k)) (A : Set ℝ)),
      if gridPoint a b n k ≤ x then
        cdf μ (gridPoint a b n k) - cdf μ (gridPoint a b n (k - 1))
      else 0
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hnn : 0 ≤ cdf μ (gridPoint a b n k) - cdf μ (gridPoint a b n (k - 1)) :=
        sub_nonneg.mpr (monotone_cdf μ (gridPoint_monotone hab n (Nat.sub_le k 1)))
      by_cases hkx : gridPoint a b n k ≤ x
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkx h), Measure.dirac_apply' _ measurableSet_Iic,
          indicator_of_mem (mem_Iic.mpr hkx), Pi.one_apply, mul_one, ENNReal.toReal_ofReal hnn]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkx), Measure.dirac_apply' _ measurableSet_Iic,
          indicator_of_notMem hkx, mul_zero, ENNReal.toReal_zero]
    · rw [← Finset.sum_filter, Finset.filter_filter]
  · trans ∑ y ∈ A, if y ≤ x then (μ {y}).toReal else 0
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hyx : y ≤ x
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hyx h), Measure.dirac_apply' _ measurableSet_Iic,
          indicator_of_mem (mem_Iic.mpr hyx), Pi.one_apply, mul_one]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hyx), Measure.dirac_apply' _ measurableSet_Iic,
          indicator_of_notMem hyx, mul_zero, ENNReal.toReal_zero]
    · rw [← Finset.sum_filter]

private lemma sum_measureReal_singleton (μ : Measure ℝ) [IsFiniteMeasure μ] (S : Finset ℝ) :
    (∑ y ∈ S, μ.real {y}) = μ.real (S : Set ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert y T hy ih =>
    have hdisj : Disjoint ({y} : Set ℝ) (T : Set ℝ) := Set.disjoint_singleton_left.mpr hy
    rw [Finset.sum_insert hy, Finset.coe_insert, insert_eq]
    simp only [measureReal_def] at ih ⊢
    rw [measure_union hdisj T.measurableSet,
      ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), ih, add_comm]

/-- For `a ≤ b`, `cdf μ a = 0`, and `A ⊆ (a, b)`, `(atomicGridMeasure μ a b A n).real (Iic x)`
never exceeds `cdf μ x`. -/
lemma atomicGridMeasure_real_Iic_le_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a ≤ b) (ha : cdf μ a = 0) {A : Finset ℝ} (hA : ∀ y ∈ A, y ∈ Ioo a b)
    (n : ℕ) (x : ℝ) :
    (atomicGridMeasure μ a b A n).real (Iic x) ≤ cdf μ x := by
  classical
  by_cases hxa : x < a
  · have h1 : (atomicGridMeasure μ a b A n).real (Iic x) = 0 := by
      rw [atomicGridMeasure_real_Iic_eq μ hab A n x, filter_classical_eq]
      have hf1 :
          (Finset.Icc 1 n).filter
            (fun k ↦ Disjoint (Icc (gridPoint a b n (k - 1)) (gridPoint a b n k)) (A : Set ℝ) ∧
              gridPoint a b n k ≤ x) = ∅ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
        intro ⟨_, hkn⟩ _ hkx
        linarith [(gridPoint_mem_Icc hab hkn).1]
      have hf2 : A.filter (fun y ↦ y ≤ x) = ∅ := by
        ext y
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hy hyx
        linarith [(hA y hy).1]
      simp [hf1, hf2]
    rw [h1]
    exact cdf_nonneg μ x
  · push Not at hxa
    rw [atomicGridMeasure_real_Iic_eq μ hab A n x, filter_classical_eq]
    set F_good := (Finset.Icc 1 n).filter
      (fun k ↦ Disjoint (Icc (gridPoint a b n (k - 1)) (gridPoint a b n k)) (A : Set ℝ) ∧
        gridPoint a b n k ≤ x)
    set U_good : Set ℝ := ⋃ k ∈ F_good, Ioc (gridPoint a b n (k - 1)) (gridPoint a b n k)
    set A_x : Finset ℝ := A.filter (fun y ↦ y ≤ x)
    have hdisj_U_A : Disjoint U_good (A_x : Set ℝ) := by
      rw [Set.disjoint_left]
      intro z hzU hzA
      simp only [U_good, mem_iUnion] at hzU
      obtain ⟨k, hk, hzk⟩ := hzU
      exact Set.disjoint_left.mp (Finset.mem_filter.mp hk).2.1 (Ioc_subset_Icc_self hzk)
        (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hzA)).1)
    have hsub_Ioc : U_good ∪ (A_x : Set ℝ) ⊆ Ioc a x := by
      rintro z (hzU | hzA)
      · simp only [U_good, mem_iUnion] at hzU
        obtain ⟨k, hk, hzk⟩ := hzU
        exact ⟨(grid_Ioc_subset_Ioc hab (Finset.mem_filter.mp hk).1 hzk).1,
          hzk.2.trans (Finset.mem_filter.mp hk).2.2⟩
      · have hy := Finset.mem_filter.mp (Finset.mem_coe.mp hzA)
        exact ⟨(hA z hy.1).1, hy.2⟩
    have hsum_good :
        (∑ k ∈ F_good, (cdf μ (gridPoint a b n k) - cdf μ (gridPoint a b n (k - 1)))) =
          μ.real U_good := by
      rw [measureReal_def,
        measure_biUnion_finset
          ((grid_Ioc_pairwiseDisjoint hab n).subset
            (fun k hk ↦ Finset.mem_coe.mpr (Finset.mem_filter.mp hk).1))
          (fun _ _ ↦ measurableSet_Ioc),
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact (measureReal_Ioc_eq_cdf_sub' μ (gridPoint_monotone hab n (Nat.sub_le k 1))).symm
    rw [hsum_good, sum_measureReal_singleton μ A_x,
      ← measureReal_union hdisj_U_A A_x.measurableSet (measure_ne_top μ _) (measure_ne_top μ _)]
    calc
      μ.real (U_good ∪ (A_x : Set ℝ))
          ≤ μ.real (Ioc a x) := measureReal_mono hsub_Ioc (measure_ne_top μ _)
      _ = cdf μ x - cdf μ a := measureReal_Ioc_eq_cdf_sub' μ hxa
      _ = cdf μ x := by rw [ha, sub_zero]

private lemma atomicGridMeasure_Iic_b_eq_univ (μ : Measure ℝ) {a b : ℝ} (hab : a ≤ b)
    {A : Finset ℝ} (hA : ∀ y ∈ A, y ∈ Ioo a b) (n : ℕ) :
    atomicGridMeasure μ a b A n (Iic b) = atomicGridMeasure μ a b A n univ := by
  classical
  simp only [atomicGridMeasure_apply, ← gridPoint_def]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : gridPoint a b n k ≤ b :=
      (gridPoint_mem_Icc hab (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2).2
    rw [Measure.dirac_apply' _ measurableSet_Iic, indicator_of_mem (mem_Iic.mpr hk_le),
      Pi.one_apply, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply]
  · refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [Measure.dirac_apply' _ measurableSet_Iic,
      indicator_of_mem (mem_Iic.mpr (hA y hy).2.le), Pi.one_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply]

/-- For `a ≤ b`, `cdf μ a = 0`, `cdf μ b = 1`, and `A ⊆ (a, b)`, `atomicGridMeasure μ a b A n`
is a sub-probability measure (`univ` measure `≤ 1`). -/
lemma atomicGridMeasure_univ_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a ≤ b) (ha : cdf μ a = 0) (hb : cdf μ b = 1)
    {A : Finset ℝ} (hA : ∀ y ∈ A, y ∈ Ioo a b) (n : ℕ) :
    atomicGridMeasure μ a b A n univ ≤ 1 := by
  rw [← atomicGridMeasure_Iic_b_eq_univ μ hab hA n, ← ENNReal.ofReal_one, ← hb,
    ← ENNReal.ofReal_toReal (measure_ne_top (atomicGridMeasure μ a b A n) (Iic b))]
  exact ENNReal.ofReal_le_ofReal (atomicGridMeasure_real_Iic_le_cdf μ hab ha hA n b)

/-- Every normalized finite-atom grid measure `atomicProbGridMeasure μ a b A n` is a probability
measure whenever `a ≤ b`, `cdf μ a = 0`, `cdf μ b = 1`, and `A ⊆ (a, b)`. -/
theorem isProbabilityMeasure_atomicProbGridMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a ≤ b) (ha : cdf μ a = 0) (hb : cdf μ b = 1)
    {A : Finset ℝ} (hA : ∀ y ∈ A, y ∈ Ioo a b) (n : ℕ) :
    IsProbabilityMeasure (atomicProbGridMeasure μ a b A n) := by
  constructor
  have hle : atomicGridMeasure μ a b A n univ ≤ 1 :=
    atomicGridMeasure_univ_le_one μ hab ha hb hA n
  rw [atomicProbGridMeasure_def]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [measureReal_def, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
    ENNReal.ofReal_toReal (measure_ne_top _ _), add_tsub_cancel_of_le hle]

/-- For `x < b`, `cdf (atomicProbGridMeasure μ a b A n) x` agrees identically with
`(atomicGridMeasure μ a b A n).real (Iic x)`. -/
lemma cdf_atomicProbGridMeasure_of_lt (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a ≤ b) (ha : cdf μ a = 0) (hb : cdf μ b = 1)
    {A : Finset ℝ} (hA : ∀ y ∈ A, y ∈ Ioo a b) (n : ℕ) {x : ℝ} (hxb : x < b) :
    cdf (atomicProbGridMeasure μ a b A n) x = (atomicGridMeasure μ a b A n).real (Iic x) := by
  have : IsProbabilityMeasure (atomicProbGridMeasure μ a b A n) :=
    isProbabilityMeasure_atomicProbGridMeasure μ hab ha hb hA n
  rw [cdf_eq_real, measureReal_def, atomicProbGridMeasure_def]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Measure.dirac_apply' _ measurableSet_Iic, indicator_of_notMem (not_le.mpr hxb),
    mul_zero, add_zero, measureReal_def]

/-- For `b ≤ x`, `cdf (atomicProbGridMeasure μ a b A n) x = 1`. -/
lemma cdf_atomicProbGridMeasure_of_ge (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a ≤ b) (ha : cdf μ a = 0) (hb : cdf μ b = 1)
    {A : Finset ℝ} (hA : ∀ y ∈ A, y ∈ Ioo a b) (n : ℕ) {x : ℝ} (hbx : b ≤ x) :
    cdf (atomicProbGridMeasure μ a b A n) x = 1 := by
  have : IsProbabilityMeasure (atomicProbGridMeasure μ a b A n) :=
    isProbabilityMeasure_atomicProbGridMeasure μ hab ha hb hA n
  refine le_antisymm (cdf_le_one _ x) ?_
  calc
    (1 : ℝ) = cdf (atomicProbGridMeasure μ a b A n) b := by
      rw [cdf_eq_real, measureReal_def, atomicProbGridMeasure_def]
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Measure.dirac_apply' _ measurableSet_Iic, indicator_of_mem (mem_Iic.mpr le_rfl),
        Pi.one_apply, mul_one, atomicGridMeasure_Iic_b_eq_univ μ hab hA n, measureReal_def,
        ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
        ENNReal.ofReal_toReal (measure_ne_top _ _),
        add_tsub_cancel_of_le (atomicGridMeasure_univ_le_one μ hab ha hb hA n), ENNReal.toReal_one]
    _ ≤ cdf (atomicProbGridMeasure μ a b A n) x := monotone_cdf _ hbx

/-- Explicit boundary/atom remainder term `ϖ_{n, A}` (`arXiv:2504.21531`, Section 2, eq.
`\label{estimate}`, line 607), bounding the integrated CDF deficit contributed by grid cells
`[x_{k-1}, x_k]` intersecting the atom set `A`. -/
def atomicGridBoundaryError (μ : Measure ℝ) (a b : ℝ) (A : Finset ℝ) (n : ℕ) : ℝ :=
  (b - a) *
    ∑ k ∈ @Finset.filter ℕ
        (fun k ↦ ¬ Disjoint
          (Icc (a + (b - a) * ((k - 1 : ℕ) : ℝ) / (n : ℝ))
            (a + (b - a) * (k : ℝ) / (n : ℝ)))
          (A : Set ℝ))
        (Classical.decPred _) (Finset.Icc 1 n),
      μ.real
        (Ioc (a + (b - a) * ((k - 1 : ℕ) : ℝ) / (n : ℝ))
          (a + (b - a) * (k : ℝ) / (n : ℝ)) \ (A : Set ℝ))

/-- Unfolding lemma for `atomicGridBoundaryError`. -/
lemma atomicGridBoundaryError_def (μ : Measure ℝ) (a b : ℝ) (A : Finset ℝ) (n : ℕ) :
    atomicGridBoundaryError μ a b A n =
      (b - a) *
        ∑ k ∈ @Finset.filter ℕ
            (fun k ↦ ¬ Disjoint
              (Icc (a + (b - a) * ((k - 1 : ℕ) : ℝ) / (n : ℝ))
                (a + (b - a) * (k : ℝ) / (n : ℝ)))
              (A : Set ℝ))
            (Classical.decPred _) (Finset.Icc 1 n),
          μ.real
            (Ioc (a + (b - a) * ((k - 1 : ℕ) : ℝ) / (n : ℝ))
              (a + (b - a) * (k : ℝ) / (n : ℝ)) \ (A : Set ℝ)) :=
  rfl

/-- When `A = ∅`, the boundary remainder `atomicGridBoundaryError μ a b ∅ n` vanishes identically
(`arXiv:2504.21531`, line 623). -/
@[simp]
lemma atomicGridBoundaryError_empty (μ : Measure ℝ) (a b : ℝ) (n : ℕ) :
    atomicGridBoundaryError μ a b ∅ n = 0 := by
  simp [atomicGridBoundaryError_def]

/-- For `a ≤ b`, `atomicGridBoundaryError μ a b A n` is nonnegative. -/
lemma atomicGridBoundaryError_nonneg (μ : Measure ℝ) {a b : ℝ} (hab : a ≤ b)
    (A : Finset ℝ) (n : ℕ) :
    0 ≤ atomicGridBoundaryError μ a b A n :=
  mul_nonneg (sub_nonneg.mpr hab) (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)

private lemma atomicGridBoundaryError_eq_badCellSet
    (μ : Measure ℝ) (a b : ℝ) (A : Finset ℝ) (n : ℕ) :
    atomicGridBoundaryError μ a b A n =
      (b - a) * ∑ k ∈ badCellSet a b A n,
        μ.real (Ioc (gridPoint a b n (k - 1)) (gridPoint a b n k) \ (A : Set ℝ)) := by
  simp only [atomicGridBoundaryError_def, badCellSet, ← gridPoint_def]
  congr 2

private lemma badCell_sum_le_sum_atoms (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a < b) (A : Finset ℝ) (n : ℕ) :
    (∑ k ∈ badCellSet a b A (n + 1),
      μ.real (Ioc (gridPoint a b (n + 1) (k - 1)) (gridPoint a b (n + 1) k) \ (A : Set ℝ))) ≤
    ∑ z ∈ A, ((μ.real (Iio z) - cdf μ (z - (b - a) / (n + 1 : ℝ))) +
      (cdf μ (z + (b - a) / (n + 1 : ℝ)) - cdf μ z)) := by
  classical
  set h : ℝ := (b - a) / (n + 1 : ℝ)
  have hhpos : 0 < h := div_pos (sub_pos.mpr hab) (by positivity)
  have hstep_eq : ∀ k ∈ Finset.Icc 1 (n + 1),
      gridPoint a b (n + 1) k - gridPoint a b (n + 1) (k - 1) = h := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hsub := gridPoint_sub a b (n + 1) (k - 1)
    rw [Nat.sub_add_cancel hk1] at hsub
    push_cast at hsub
    exact hsub
  have hcell_bound : ∀ k ∈ badCellSet a b A (n + 1),
      μ.real (Ioc (gridPoint a b (n + 1) (k - 1)) (gridPoint a b (n + 1) k) \ (A : Set ℝ)) ≤
        ∑ z ∈ A, if z ∈ Icc (gridPoint a b (n + 1) (k - 1)) (gridPoint a b (n + 1) k) then
          μ.real (Ioc (gridPoint a b (n + 1) (k - 1)) (gridPoint a b (n + 1) k) \ {z})
        else 0 := by
    intro k hk
    obtain ⟨z, hzI, hzA⟩ := Set.not_disjoint_iff.mp (mem_badCellSet.mp hk).2
    have hzA' : z ∈ A := Finset.mem_coe.mp hzA
    refine le_trans ?_ (Finset.single_le_sum
      (fun w _ ↦ by split_ifs <;> [exact measureReal_nonneg; exact le_rfl]) hzA')
    rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hzI hnot)]
    exact measureReal_mono (sdiff_subset_sdiff_right (singleton_subset_iff.mpr hzA))
  calc
    (∑ k ∈ badCellSet a b A (n + 1),
      μ.real (Ioc (gridPoint a b (n + 1) (k - 1)) (gridPoint a b (n + 1) k) \ (A : Set ℝ)))
        ≤ ∑ k ∈ Finset.Icc 1 (n + 1),
            ∑ z ∈ A, if z ∈ Icc (gridPoint a b (n + 1) (k - 1)) (gridPoint a b (n + 1) k) then
              μ.real (Ioc (gridPoint a b (n + 1) (k - 1)) (gridPoint a b (n + 1) k) \ {z})
            else 0 :=
          (Finset.sum_le_sum hcell_bound).trans
            (Finset.sum_le_sum_of_subset_of_nonneg badCellSet_subset
              (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
                split_ifs <;> [exact measureReal_nonneg; exact le_rfl]))
    _ = ∑ z ∈ A, ∑ k ∈ (Finset.Icc 1 (n + 1)).filter
          (fun k ↦ z ∈ Icc (gridPoint a b (n + 1) (k - 1)) (gridPoint a b (n + 1) k)),
          μ.real (Ioc (gridPoint a b (n + 1) (k - 1)) (gridPoint a b (n + 1) k) \ {z}) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [← Finset.sum_filter]
    _ ≤ ∑ z ∈ A, ((μ.real (Iio z) - cdf μ (z - h)) + (cdf μ (z + h) - cdf μ z)) := by
          refine Finset.sum_le_sum fun z _ ↦ ?_
          set F_z := (Finset.Icc 1 (n + 1)).filter
            (fun k ↦ z ∈ Icc (gridPoint a b (n + 1) (k - 1)) (gridPoint a b (n + 1) k))
          have hunion :
              (⋃ k ∈ F_z, Ioc (gridPoint a b (n + 1) (k - 1)) (gridPoint a b (n + 1) k) \ {z}) ⊆
                Ioc (z - h) z \ {z} ∪ Ioc z (z + h) := by
            intro w hw
            simp only [mem_iUnion] at hw
            obtain ⟨k, hk, hwk, hwz⟩ := hw
            have hk' := Finset.mem_filter.mp hk
            have hz_cell := hk'.2
            have hwidth := hstep_eq k hk'.1
            rcases lt_or_gt_of_ne hwz with hwlt | hwgt
            · exact Or.inl ⟨⟨by linarith [hz_cell.2, hwk.1], hwlt.le⟩, hwz⟩
            · exact Or.inr ⟨hwgt, by linarith [hz_cell.1, hwk.2]⟩
          have hsum_z :
              (∑ k ∈ F_z,
                μ.real (Ioc (gridPoint a b (n + 1) (k - 1)) (gridPoint a b (n + 1) k) \ {z})) =
              μ.real (⋃ k ∈ F_z,
                Ioc (gridPoint a b (n + 1) (k - 1)) (gridPoint a b (n + 1) k) \ {z}) := by
            rw [measureReal_def, measure_biUnion_finset,
              ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _]
            · rfl
            · intro j hj k hk hjk
              exact ((grid_Ioc_pairwiseDisjoint hab.le (n + 1)
                (Finset.mem_coe.mpr (Finset.mem_filter.mp hj).1)
                (Finset.mem_coe.mpr (Finset.mem_filter.mp hk).1) hjk)).mono
                sdiff_subset sdiff_subset
            · intro _ _; exact measurableSet_Ioc.diff (measurableSet_singleton z)
          have hleft_eq : μ.real (Ioc (z - h) z \ {z}) = μ.real (Iio z) - cdf μ (z - h) := by
            have hsub : Iic (z - h) ⊆ Iio z := Iic_subset_Iio.mpr (by linarith)
            have hset : Ioc (z - h) z \ {z} = Iio z \ Iic (z - h) := by
              ext w; simp [lt_iff_le_and_ne]
            rw [hset, measureReal_sdiff hsub measurableSet_Iic (measure_ne_top μ _), cdf_eq_real]
          have hright_eq : μ.real (Ioc z (z + h)) = cdf μ (z + h) - cdf μ z :=
            measureReal_Ioc_eq_cdf_sub' μ (by linarith)
          rw [hsum_z]
          calc
            μ.real (⋃ k ∈ F_z,
                Ioc (gridPoint a b (n + 1) (k - 1)) (gridPoint a b (n + 1) k) \ {z})
                ≤ μ.real (Ioc (z - h) z \ {z} ∪ Ioc z (z + h)) := measureReal_mono hunion
            _ ≤ μ.real (Ioc (z - h) z \ {z}) + μ.real (Ioc z (z + h)) :=
                measureReal_union_le _ _
            _ = (μ.real (Iio z) - cdf μ (z - h)) + (cdf μ (z + h) - cdf μ z) := by
                rw [hleft_eq, hright_eq]

private lemma tendsto_sum_atoms_remainder (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a < b) (A : Finset ℝ) :
    Tendsto (fun n : ℕ ↦
      ∑ z ∈ A, ((μ.real (Iio z) - cdf μ (z - (b - a) / (n + 1 : ℝ))) +
        (cdf μ (z + (b - a) / (n + 1 : ℝ)) - cdf μ z))) atTop (𝓝 0) := by
  have hstep : Tendsto (fun n : ℕ ↦ (b - a) / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hhpos : ∀ n : ℕ, 0 < (b - a) / (n + 1 : ℝ) := fun n ↦
    div_pos (sub_pos.mpr hab) (by positivity)
  have hterm : ∀ z : ℝ, Tendsto (fun n : ℕ ↦
      (μ.real (Iio z) - cdf μ (z - (b - a) / (n + 1 : ℝ))) +
        (cdf μ (z + (b - a) / (n + 1 : ℝ)) - cdf μ z)) atTop (𝓝 0) := by
    intro z
    have hleft_lim :
        Tendsto (fun n : ℕ ↦ cdf μ (z - (b - a) / (n + 1 : ℝ))) atTop (𝓝 (μ.real (Iio z))) := by
      rw [← μ.leftLim_cdf z, (monotone_cdf μ).leftLim_eq_sSup]
      refine ((monotone_cdf μ).tendsto_nhdsLT z).comp ?_
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (tendsto_const_nhds (x := z)).sub hstep)
        (Eventually.of_forall fun n ↦ mem_Iio.mpr (by linarith [hhpos n]))
    have hright_lim :
        Tendsto (fun n : ℕ ↦ cdf μ (z + (b - a) / (n + 1 : ℝ))) atTop (𝓝 (cdf μ z)) := by
      refine (cdf μ).right_continuous z |>.tendsto.comp ?_
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (tendsto_const_nhds (x := z)).add hstep)
        (Eventually.of_forall fun n ↦ mem_Ici.mpr (by linarith [hhpos n]))
    have h1 := (tendsto_const_nhds (x := μ.real (Iio z))).sub hleft_lim
    have h2 := hright_lim.sub (tendsto_const_nhds (x := cdf μ z))
    simpa only [sub_self, add_zero] using h1.add h2
  induction A using Finset.induction_on with
  | empty => simp
  | @insert z S hz ih =>
    simp_rw [Finset.sum_insert hz]
    simpa only [add_zero] using (hterm z).add ih

/-- Vanishing of the boundary/atom remainder `atomicGridBoundaryError μ a b A (n + 1) → 0` as
`n → ∞` (`arXiv:2504.21531`, lines 613–618). -/
theorem tendsto_atomicGridBoundaryError (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a < b) (A : Finset ℝ) :
    Tendsto (fun n ↦ atomicGridBoundaryError μ a b A (n + 1)) atTop (𝓝 0) := by
  have hmul0 : Tendsto (fun n : ℕ ↦ (b - a) *
      ∑ z ∈ A, ((μ.real (Iio z) - cdf μ (z - (b - a) / (n + 1 : ℝ))) +
        (cdf μ (z + (b - a) / (n + 1 : ℝ)) - cdf μ z))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := b - a)).mul (tendsto_sum_atoms_remainder μ hab A)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul0
    (fun n ↦ atomicGridBoundaryError_nonneg μ hab.le A (n + 1)) (fun n ↦ ?_)
  rw [atomicGridBoundaryError_eq_badCellSet]
  exact mul_le_mul_of_nonneg_left (badCell_sum_le_sum_atoms μ hab A n) (sub_nonneg.mpr hab.le)

private lemma sum_atoms_le_gridPoint_eq (μ : Measure ℝ)
    {a b : ℝ} (hab : a < b) {A : Finset ℝ} (hA : ∀ y ∈ A, y ∈ Ioo a b) (N m : ℕ) (hmN : m ≤ N) :
    (∑ y ∈ A.filter (fun y ↦ y ≤ gridPoint a b N m), μ.real {y}) =
      ∑ k ∈ (badCellSet a b A N).filter (fun k ↦ k ≤ m),
        ∑ y ∈ A.filter (fun y ↦ y ∈ Ioc (gridPoint a b N (k - 1)) (gridPoint a b N k)),
          μ.real {y} := by
  classical
  have hmono := gridPoint_monotone hab.le N
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext y
    simp only [Finset.mem_filter, Finset.mem_biUnion, mem_badCellSet, Finset.mem_Icc]
    constructor
    · rintro ⟨hyA, hym⟩
      have hya : a < y := (hA y hyA).1
      have hex : ∃ k ∈ Finset.Icc 1 m, y ≤ gridPoint a b N k :=
        ⟨m, Finset.mem_Icc.mpr ⟨by
          by_contra hm0
          have hm0' : m = 0 := by omega
          subst hm0'; rw [gridPoint_zero] at hym; linarith, le_rfl⟩, hym⟩
      have hk0_spec := Nat.find_spec hex
      have hk0_mem := Finset.mem_Icc.mp hk0_spec.1
      have hk0_gt : gridPoint a b N (Nat.find hex - 1) < y := by
        rcases Nat.eq_or_lt_of_le hk0_mem.1 with hk1 | hk1
        · rw [← hk1, Nat.sub_self, gridPoint_zero]; exact hya
        · by_contra hle; push Not at hle
          exact Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hle⟩
      have hy_Ioc : y ∈ Ioc (gridPoint a b N (Nat.find hex - 1)) (gridPoint a b N (Nat.find hex)) :=
        ⟨hk0_gt, hk0_spec.2⟩
      exact ⟨Nat.find hex,
        ⟨⟨⟨hk0_mem.1, hk0_mem.2.trans hmN⟩,
          Set.not_disjoint_iff.mpr ⟨y, Ioc_subset_Icc_self hy_Ioc, Finset.mem_coe.mpr hyA⟩⟩,
          hk0_mem.2⟩,
        hyA, hy_Ioc⟩
    · rintro ⟨k, ⟨-, hkm⟩, hyA, hy_Ioc⟩
      exact ⟨hyA, hy_Ioc.2.trans (hmono hkm)⟩
  · intro j hj k hk hjk
    rw [Function.onFun, Finset.disjoint_left]
    intro y hyj hyk
    have hj_mem := (mem_badCellSet.mp (Finset.mem_filter.mp hj).1).1
    have hk_mem := (mem_badCellSet.mp (Finset.mem_filter.mp hk).1).1
    exact Set.disjoint_left.mp
      (grid_Ioc_pairwiseDisjoint hab.le N
        (Finset.mem_coe.mpr hj_mem)
        (Finset.mem_coe.mpr hk_mem) hjk)
      (Finset.mem_filter.mp hyj).2 (Finset.mem_filter.mp hyk).2

private lemma badCell_atom_sdiff (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a ≤ b) (A : Finset ℝ) (N k : ℕ) :
    (cdf μ (gridPoint a b N k) - cdf μ (gridPoint a b N (k - 1))) -
      (∑ y ∈ A.filter (fun y ↦ y ∈ Ioc (gridPoint a b N (k - 1)) (gridPoint a b N k)),
        μ.real {y}) =
    μ.real (Ioc (gridPoint a b N (k - 1)) (gridPoint a b N k) \ (A : Set ℝ)) := by
  set I_k : Set ℝ := Ioc (gridPoint a b N (k - 1)) (gridPoint a b N k)
  set A_k : Finset ℝ := A.filter (fun y ↦ y ∈ I_k)
  have hsub_Ik : (A_k : Set ℝ) ⊆ I_k := fun y hy ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
  have hdiff_set : I_k \ (A : Set ℝ) = I_k \ (A_k : Set ℝ) := by
    ext y; simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_filter, A_k]; tauto
  rw [← measureReal_Ioc_eq_cdf_sub' μ (gridPoint_monotone hab N (Nat.sub_le k 1)),
    sum_measureReal_singleton μ A_k, hdiff_set,
    measureReal_sdiff hsub_Ik A_k.measurableSet (measure_ne_top μ _)]

private lemma cdf_sub_atomicGridMeasure_real_Iic_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a < b) (ha : cdf μ a = 0) {A : Finset ℝ} (hA : ∀ y ∈ A, y ∈ Ioo a b)
    (n : ℕ) {x : ℝ} (hx : x ∈ Ico a b) :
    cdf μ x - (atomicGridMeasure μ a b A (n + 1)).real (Iic x) ≤
      (cdf μ x - cdf μ (gridPoint a b (n + 1) ⌊(x - a) * (n + 1 : ℝ) / (b - a)⌋₊)) +
      ∑ k ∈ badCellSet a b A (n + 1),
        μ.real (Ioc (gridPoint a b (n + 1) (k - 1)) (gridPoint a b (n + 1) k) \ (A : Set ℝ)) := by
  classical
  have hmono := gridPoint_monotone hab.le (n + 1)
  have hm_le_x : gridPoint a b (n + 1) ⌊(x - a) * (n + 1 : ℝ) / (b - a)⌋₊ ≤ x :=
    gridPoint_floor_le hab n hx.1
  have hx_lt_m1 : x < gridPoint a b (n + 1) (⌊(x - a) * (n + 1 : ℝ) / (b - a)⌋₊ + 1) :=
    lt_gridPoint_floor_succ hab n x
  generalize ⌊(x - a) * (n + 1 : ℝ) / (b - a)⌋₊ = m at hm_le_x hx_lt_m1 ⊢
  have hm_lt_N : m < n + 1 := Nat.lt_of_not_ge fun hge ↦ by
    have hbx : b ≤ x := calc
      b = gridPoint a b (n + 1) (n + 1) := (gridPoint_self a b (Nat.succ_ne_zero n)).symm
      _ ≤ gridPoint a b (n + 1) m := hmono hge
      _ ≤ x := hm_le_x
    linarith [hx.2]
  have hfilt_le :
      @Finset.filter ℕ
        (fun k ↦ Disjoint (Icc (gridPoint a b (n + 1) (k - 1)) (gridPoint a b (n + 1) k))
            (A : Set ℝ) ∧ gridPoint a b (n + 1) k ≤ x)
        (Classical.decPred _) (Finset.Icc 1 (n + 1)) =
      (Finset.Icc 1 m).filter
        (fun k ↦ Disjoint (Icc (gridPoint a b (n + 1) (k - 1)) (gridPoint a b (n + 1) k))
          (A : Set ℝ)) := by
    rw [filter_classical_eq]
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hk1, _⟩, hdisj, hkx⟩
      refine ⟨⟨hk1, ?_⟩, hdisj⟩
      by_contra hmk; push Not at hmk; linarith [hx_lt_m1.trans_le (hmono hmk)]
    · rintro ⟨⟨hk1, hkm⟩, hdisj⟩
      exact ⟨⟨hk1, hkm.trans hm_lt_N.le⟩, hdisj, (hmono hkm).trans hm_le_x⟩
  have hbad_m_eq :
      (Finset.Icc 1 m).filter
        (fun k ↦ ¬ Disjoint (Icc (gridPoint a b (n + 1) (k - 1)) (gridPoint a b (n + 1) k))
          (A : Set ℝ)) =
      (badCellSet a b A (n + 1)).filter (fun k ↦ k ≤ m) := by
    ext k
    simp only [Finset.mem_filter, mem_badCellSet, Finset.mem_Icc]
    exact ⟨fun ⟨⟨hk1, hkm⟩, hnd⟩ ↦ ⟨⟨⟨hk1, hkm.trans hm_lt_N.le⟩, hnd⟩, hkm⟩,
      fun ⟨⟨⟨hk1, _⟩, hnd⟩, hkm⟩ ↦ ⟨⟨hk1, hkm⟩, hnd⟩⟩
  rw [atomicGridMeasure_real_Iic_eq μ hab.le A (n + 1) x, hfilt_le]
  have hsplit :
      (∑ k ∈ (Finset.Icc 1 m).filter
          (fun k ↦ Disjoint (Icc (gridPoint a b (n + 1) (k - 1)) (gridPoint a b (n + 1) k))
            (A : Set ℝ)),
        (cdf μ (gridPoint a b (n + 1) k) - cdf μ (gridPoint a b (n + 1) (k - 1)))) +
      (∑ k ∈ (badCellSet a b A (n + 1)).filter (fun k ↦ k ≤ m),
        (cdf μ (gridPoint a b (n + 1) k) - cdf μ (gridPoint a b (n + 1) (k - 1)))) =
      cdf μ (gridPoint a b (n + 1) m) := by
    rw [← hbad_m_eq, Finset.sum_filter_add_sum_filter_not]
    have htel :
        (∑ k ∈ Finset.Icc 1 m,
          (cdf μ (gridPoint a b (n + 1) k) - cdf μ (gridPoint a b (n + 1) (k - 1)))) =
          cdf μ (gridPoint a b (n + 1) m) - cdf μ (gridPoint a b (n + 1) 0) := by
      clear hm_le_x hx_lt_m1 hm_lt_N hfilt_le hbad_m_eq
      induction m with
      | zero => simp
      | succ r ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos r), ih]; simp
    rw [htel, gridPoint_zero, ha, sub_zero]
  have hGood_eq := eq_sub_of_add_eq hsplit
  have hA_sub :
      (∑ y ∈ A.filter (fun y ↦ y ≤ gridPoint a b (n + 1) m), μ.real {y}) ≤
        ∑ y ∈ A.filter (fun y ↦ y ≤ x), μ.real {y} :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun y hy ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2.trans hm_le_x⟩)
      (fun _ _ _ ↦ measureReal_nonneg)
  have hBad_m_le_N :
      (∑ k ∈ (badCellSet a b A (n + 1)).filter (fun k ↦ k ≤ m),
        μ.real (Ioc (gridPoint a b (n + 1) (k - 1)) (gridPoint a b (n + 1) k) \ (A : Set ℝ))) ≤
      ∑ k ∈ badCellSet a b A (n + 1),
        μ.real (Ioc (gridPoint a b (n + 1) (k - 1)) (gridPoint a b (n + 1) k) \ (A : Set ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ ↦ measureReal_nonneg)
  rw [hGood_eq]
  calc
    cdf μ x -
        (cdf μ (gridPoint a b (n + 1) m) -
          (∑ k ∈ (badCellSet a b A (n + 1)).filter (fun k ↦ k ≤ m),
            (cdf μ (gridPoint a b (n + 1) k) - cdf μ (gridPoint a b (n + 1) (k - 1)))) +
          ∑ y ∈ A.filter (fun y ↦ y ≤ x), μ.real {y})
        ≤ cdf μ x -
            (cdf μ (gridPoint a b (n + 1) m) -
              (∑ k ∈ (badCellSet a b A (n + 1)).filter (fun k ↦ k ≤ m),
                (cdf μ (gridPoint a b (n + 1) k) - cdf μ (gridPoint a b (n + 1) (k - 1)))) +
              ∑ y ∈ A.filter (fun y ↦ y ≤ gridPoint a b (n + 1) m), μ.real {y}) := by
          gcongr
    _ = (cdf μ x - cdf μ (gridPoint a b (n + 1) m)) +
          ((∑ k ∈ (badCellSet a b A (n + 1)).filter (fun k ↦ k ≤ m),
            (cdf μ (gridPoint a b (n + 1) k) - cdf μ (gridPoint a b (n + 1) (k - 1)))) -
            ∑ k ∈ (badCellSet a b A (n + 1)).filter (fun k ↦ k ≤ m),
              ∑ y ∈ A.filter (fun y ↦ y ∈ Ioc (gridPoint a b (n + 1) (k - 1))
                (gridPoint a b (n + 1) k)), μ.real {y}) := by
          rw [sum_atoms_le_gridPoint_eq μ hab hA (n + 1) m hm_lt_N.le,
            sub_add_eq_sub_sub, sub_sub_eq_add_sub, ← add_sub_assoc, add_sub_right_comm,
            add_sub_assoc]
    _ = (cdf μ x - cdf μ (gridPoint a b (n + 1) m)) +
          ∑ k ∈ (badCellSet a b A (n + 1)).filter (fun k ↦ k ≤ m),
            μ.real
              (Ioc (gridPoint a b (n + 1) (k - 1)) (gridPoint a b (n + 1) k) \ (A : Set ℝ)) := by
          rw [← Finset.sum_sub_distrib]
          congr 1
          exact Finset.sum_congr rfl fun k _ ↦ badCell_atom_sdiff μ hab.le A (n + 1) k
    _ ≤ (cdf μ x - cdf μ (gridPoint a b (n + 1) m)) +
          ∑ k ∈ badCellSet a b A (n + 1),
            μ.real (Ioc (gridPoint a b (n + 1) (k - 1)) (gridPoint a b (n + 1) k) \ (A : Set ℝ)) :=
          add_le_add_right hBad_m_le_N _

private lemma tendsto_atomicGridMeasure_real_Iic_of_mem_Ico (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a < b) (ha : cdf μ a = 0) {A : Finset ℝ} (hA : ∀ y ∈ A, y ∈ Ioo a b)
    {x : ℝ} (hx : x ∈ Ico a b) (hx_cont : ContinuousAt (cdf μ) x) :
    Tendsto (fun n ↦ (atomicGridMeasure μ a b A (n + 1)).real (Iic x)) atTop (𝓝 (cdf μ x)) := by
  have hstep : Tendsto (fun n : ℕ ↦ (b - a) / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hgrid_tendsto :
      Tendsto (fun n : ℕ ↦ gridPoint a b (n + 1) ⌊(x - a) * (n + 1 : ℝ) / (b - a)⌋₊)
        atTop (𝓝 x) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [sub_zero] using (tendsto_const_nhds (x := x)).sub hstep)
      tendsto_const_nhds (fun n ↦ ?_) (fun n ↦ gridPoint_floor_le hab n hx.1)
    have hlt := lt_gridPoint_floor_succ hab n x
    have hsub := gridPoint_sub a b (n + 1) ⌊(x - a) * (n + 1 : ℝ) / (b - a)⌋₊
    push_cast at hsub; linarith
  have hcell0 : Tendsto (fun n : ℕ ↦
      cdf μ x - cdf μ (gridPoint a b (n + 1) ⌊(x - a) * (n + 1 : ℝ) / (b - a)⌋₊))
      atTop (𝓝 0) := by
    simpa only [sub_self, Function.comp_def] using (tendsto_const_nhds (x := cdf μ x)).sub
      (hx_cont.tendsto.comp hgrid_tendsto)
  have hbad0 : Tendsto (fun n : ℕ ↦
      ∑ k ∈ badCellSet a b A (n + 1),
        μ.real (Ioc (gridPoint a b (n + 1) (k - 1)) (gridPoint a b (n + 1) k) \ (A : Set ℝ)))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_sum_atoms_remainder μ hab A)
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
      (badCell_sum_le_sum_atoms μ hab A)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [add_zero, sub_zero] using
      (tendsto_const_nhds (x := cdf μ x)).sub (hcell0.add hbad0))
    tendsto_const_nhds (fun n ↦ ?_)
    (fun n ↦ atomicGridMeasure_real_Iic_le_cdf μ hab.le ha hA (n + 1) x)
  have h := cdf_sub_atomicGridMeasure_real_Iic_le μ hab ha hA n hx
  linarith

/-- Pointwise convergence of `(atomicGridMeasure μ a b A (n + 1)).real (Iic x)` to `cdf μ x` at
every continuity point `x` of `cdf μ` when `μ` has no atom at `b` (`μ {b} = 0`). -/
theorem tendsto_atomicGridMeasure_real_Iic (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a < b) (ha : cdf μ a = 0) (hb : cdf μ b = 1) (hb_atom : μ {b} = 0)
    {A : Finset ℝ} (hA : ∀ y ∈ A, y ∈ Ioo a b) (x : ℝ) (hx_cont : ContinuousAt (cdf μ) x) :
    Tendsto (fun n ↦ (atomicGridMeasure μ a b A (n + 1)).real (Iic x)) atTop (𝓝 (cdf μ x)) := by
  by_cases hxa : x < a
  · have h0 : ∀ n : ℕ, (atomicGridMeasure μ a b A (n + 1)).real (Iic x) = 0 := fun n ↦
      le_antisymm ((atomicGridMeasure_real_Iic_le_cdf μ hab.le ha hA (n + 1) x).trans
        ((monotone_cdf μ hxa.le).trans ha.le)) measureReal_nonneg
    have hcdf0 : cdf μ x = 0 := le_antisymm ((monotone_cdf μ hxa.le).trans ha.le) (cdf_nonneg μ x)
    simp [h0, hcdf0]
  push Not at hxa
  by_cases hbx : b ≤ x
  · have hcdf1 : cdf μ x = 1 := le_antisymm (cdf_le_one μ x) (hb ▸ monotone_cdf μ hbx)
    suffices h_b :
        Tendsto (fun n ↦ (atomicGridMeasure μ a b A (n + 1)).real (Iic b)) atTop (𝓝 1) by
      rw [hcdf1]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le h_b tendsto_const_nhds
        (fun n ↦ measureReal_mono (Iic_subset_Iic.mpr hbx))
        (fun n ↦ (atomicGridMeasure_real_Iic_le_cdf μ hab.le ha hA (n + 1) x).trans_eq hcdf1)
    refine tendsto_order.2 ⟨fun r hr ↦ ?_, fun r hr ↦ Eventually.of_forall fun n ↦
      (atomicGridMeasure_real_Iic_le_cdf μ hab.le ha hA (n + 1) b).trans_lt (hb.symm ▸ hr)⟩
    have hleft1 : μ.real (Iio b) = 1 := by
      have hsub : Iio b ⊆ Iic b := Iio_subset_Iic_self
      have hsdiff : Iic b \ Iio b = {b} := by ext w; simp
      have h1 := measureReal_sdiff hsub measurableSet_Iio (measure_ne_top μ _)
      rw [hsdiff, ← cdf_eq_real, hb, measureReal_def, hb_atom, ENNReal.toReal_zero] at h1
      linarith
    have hlim_left : Tendsto (fun m : ℕ ↦ cdf μ (b - (b - a) / (m + 2 : ℝ))) atTop (𝓝 1) := by
      rw [← hleft1, ← μ.leftLim_cdf b, (monotone_cdf μ).leftLim_eq_sSup]
      refine ((monotone_cdf μ).tendsto_nhdsLT b).comp ?_
      have hstep0 : Tendsto (fun m : ℕ ↦ (b - a) / (m + 2 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (tendsto_const_nhds (x := b)).sub hstep0)
        (Eventually.of_forall fun m ↦ mem_Iio.mpr ?_)
      have hpos : 0 < (b - a) / (m + 2 : ℝ) := div_pos (sub_pos.mpr hab) (by positivity)
      linarith
    obtain ⟨m, hm⟩ := ((tendsto_order.1 hlim_left).1 r hr).exists
    set y : ℝ := b - (b - a) / (m + 2 : ℝ)
    have hya : a < y := by
      have hlt : (b - a) / (m + 2 : ℝ) < b - a :=
        div_lt_self (sub_pos.mpr hab) (by linarith : (1 : ℝ) < m + 2)
      dsimp only [y]; linarith
    have hyb : y < b := by
      have hpos : 0 < (b - a) / (m + 2 : ℝ) := div_pos (sub_pos.mpr hab) (by positivity)
      dsimp only [y]; linarith
    obtain ⟨z, hz_cont, hz_mem⟩ :=
      ((monotone_cdf μ).countable_not_continuousAt.dense_compl ℝ).exists_mem_open
        (U := Ioo y b) isOpen_Ioo ⟨(y + b) / 2, by linarith, by linarith⟩
    have hz_cont' : ContinuousAt (cdf μ) z := not_not.mp hz_cont
    have hz_tendsto := tendsto_atomicGridMeasure_real_Iic_of_mem_Ico μ hab ha hA
      ⟨hya.le.trans hz_mem.1.le, hz_mem.2⟩ hz_cont'
    have hr_lt_z : r < cdf μ z := hm.trans_le (monotone_cdf μ hz_mem.1.le)
    filter_upwards [(tendsto_order.1 hz_tendsto).1 r hr_lt_z] with n hn
    exact hn.trans_le (measureReal_mono (Iic_subset_Iic.mpr hz_mem.2.le))
  · push Not at hbx
    exact tendsto_atomicGridMeasure_real_Iic_of_mem_Ico μ hab ha hA ⟨hxa, hbx⟩ hx_cont

/-- **Theorem `\label{=00005Cmu_n}` (`arXiv:2504.21531`, Section 2, lines 547–553)**: the
probability-normalized finite-atom uniform-grid measures `atomicProbGridMeasure μ a b A (n + 1)`
converge weakly to `μ`. -/
theorem weaklyConvergesTo_atomicProbGridMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a < b) (ha : cdf μ a = 0) (hb : cdf μ b = 1)
    {A : Finset ℝ} (hA : ∀ y ∈ A, y ∈ Ioo a b) :
    WeaklyConvergesTo (fun n ↦ atomicProbGridMeasure μ a b A (n + 1)) μ := by
  intro x hx
  by_cases hxb : x < b
  · simp_rw [cdf_atomicProbGridMeasure_of_lt μ hab.le ha hb hA _ hxb]
    by_cases hxa : x < a
    · have h0 : ∀ n : ℕ, (atomicGridMeasure μ a b A (n + 1)).real (Iic x) = 0 := fun n ↦
        le_antisymm ((atomicGridMeasure_real_Iic_le_cdf μ hab.le ha hA (n + 1) x).trans
          ((monotone_cdf μ hxa.le).trans ha.le)) measureReal_nonneg
      have hcdf0 : cdf μ x = 0 := le_antisymm ((monotone_cdf μ hxa.le).trans ha.le) (cdf_nonneg μ x)
      simp [h0, hcdf0]
    · push Not at hxa
      exact tendsto_atomicGridMeasure_real_Iic_of_mem_Ico μ hab ha hA ⟨hxa, hxb⟩ hx
  · push Not at hxb
    have hcdf1 : cdf μ x = 1 := le_antisymm (cdf_le_one μ x) (hb ▸ monotone_cdf μ hxb)
    simp_rw [cdf_atomicProbGridMeasure_of_ge μ hab.le ha hb hA _ hxb, hcdf1]
    exact tendsto_const_nhds

/-! ### `L¹(0, 1)` quantile convergence rates -/

/-- Fubini/layer-cake identity for a measure supported in `(a, b]`:
`∫ u in (0, 1), (ρ.quantile u - a) = ∫ x in (a, b), (1 - cdf ρ x)`. -/
private lemma setIntegral_quantile_sub_eq_setIntegral_one_sub_cdf (ρ : Measure ℝ)
    {a b : ℝ} (ha : cdf ρ a = 0) (hb : cdf ρ b = 1) :
    ∫ u in Ioo (0 : ℝ) 1, (ρ.quantile u - a) = ∫ x in Ioo a b, (1 - cdf ρ x) := by
  let νU : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let νX : Measure ℝ := volume.restrict (Ioo a b)
  have hνU : IsFiniteMeasure νU := ⟨by simp [νU]⟩
  have hνX : IsFiniteMeasure νX := ⟨by simp [νX]⟩
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | cdf ρ p.2 < p.1}
  have hS : MeasurableSet S :=
    measurableSet_lt ((monotone_cdf ρ).measurable.comp measurable_snd) measurable_fst
  let g : ℝ → ℝ → ℝ := fun u x ↦ S.indicator (fun _ ↦ (1 : ℝ)) (u, x)
  have hg_int : Integrable (Function.uncurry g) (νU.prod νX) :=
    (integrableOn_const (hs := measure_ne_top (νU.prod νX) S)).integrable_indicator hS
  have hswap := integral_integral_swap hg_int
  have hU_slice : ∀ u ∈ Ioo (0 : ℝ) 1, ∫ x, g u x ∂νX = ρ.quantile u - a := by
    intro u hu
    have hlo : a ≤ ρ.quantile u := le_of_not_gt fun hlt ↦
      hu.1.not_ge (((ρ.quantile_le_iff hu.1 hu.2).mp hlt.le).trans_eq ha)
    have hhi : ρ.quantile u ≤ b := (ρ.quantile_le_iff hu.1 hu.2).mpr (hb.symm ▸ hu.2.le)
    have hcongr : (fun x ↦ g u x) = (Iio (ρ.quantile u)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext x; simp only [g, S, indicator_apply, mem_ofPred_eq, mem_Iio, ρ.lt_quantile_iff hu.1 hu.2]
    rw [hcongr, setIntegral_indicator measurableSet_Iio]
    have hinter : Ioo a b ∩ Iio (ρ.quantile u) = Ioo a (ρ.quantile u) := by
      ext x; simp only [mem_inter_iff, mem_Ioo, mem_Iio]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans_le hhi⟩, h.2⟩⟩
    rw [hinter, setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hlo)]
  have hX_slice : ∀ x ∈ Ioo a b, ∫ u, g u x ∂νU = 1 - cdf ρ x := by
    intro x _
    have hcongr : (fun u ↦ g u x) = (Ioi (cdf ρ x)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext u; simp [g, S, indicator_apply]
    rw [hcongr, setIntegral_indicator measurableSet_Ioi]
    have hinter : Ioo (0 : ℝ) 1 ∩ Ioi (cdf ρ x) = Ioo (cdf ρ x) 1 := by
      ext u; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨(cdf_nonneg ρ x).trans_lt h.1, h.2⟩, h.1⟩⟩
    rw [hinter, setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (cdf_le_one ρ x))]
  rw [← setIntegral_congr_fun measurableSet_Ioo hU_slice,
    ← setIntegral_congr_fun measurableSet_Ioo hX_slice, hswap]

/-- Exact `L¹(0, 1)` quantile-CDF identity for two measures supported on `(a, b]` with
`cdf ν ≤ cdf μ` everywhere. -/
theorem integral_abs_quantile_sub_eq_integral_cdf_sub (μ ν : Measure ℝ)
    {a b : ℝ} (ha : cdf μ a = 0) (hb : cdf μ b = 1)
    (haν : cdf ν a = 0) (hbν : cdf ν b = 1) (hle : ∀ x : ℝ, cdf ν x ≤ cdf μ x) :
    ∫ u in Ioo (0 : ℝ) 1, |ν.quantile u - μ.quantile u| =
      ∫ x in Ioo a b, (cdf μ x - cdf ν x) := by
  have hq_le : ∀ u ∈ Ioo (0 : ℝ) 1, μ.quantile u ≤ ν.quantile u := fun u hu ↦
    (Measure.cdf_le_iff_quantile_le μ ν).mp hle u hu.1 hu.2
  have hcongr_q :
      ∫ u in Ioo (0 : ℝ) 1, |ν.quantile u - μ.quantile u| =
        ∫ u in Ioo (0 : ℝ) 1, ((ν.quantile u - a) - (μ.quantile u - a)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [abs_of_nonneg (sub_nonneg.mpr (hq_le u hu))]; ring
  have hq_int : ∀ ρ : Measure ℝ, cdf ρ a = 0 → cdf ρ b = 1 →
      IntegrableOn (fun u ↦ ρ.quantile u - a) (Ioo (0 : ℝ) 1) := fun ρ haρ hbρ ↦
    (integrableOn_quantile_of_bounds ρ
      (fun u hu ↦ le_of_not_gt fun hlt ↦
        hu.1.not_ge (((ρ.quantile_le_iff hu.1 hu.2).mp hlt.le).trans_eq haρ))
      (fun u hu ↦ (ρ.quantile_le_iff hu.1 hu.2).mpr (hbρ.symm ▸ hu.2.le))).sub
      (integrableOn_const (hs := measure_Ioo_lt_top.ne))
  have hcdf_int : ∀ ρ : Measure ℝ, IntegrableOn (fun x ↦ 1 - cdf ρ x) (Ioo a b) := by
    intro ρ
    refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := 1)).mono'
      (measurable_const.sub (monotone_cdf ρ).measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x _
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (cdf_le_one ρ x))]
    linarith [cdf_nonneg ρ x]
  rw [hcongr_q, integral_sub (hq_int ν haν hbν) (hq_int μ ha hb),
    setIntegral_quantile_sub_eq_setIntegral_one_sub_cdf ν haν hbν,
    setIntegral_quantile_sub_eq_setIntegral_one_sub_cdf μ ha hb,
    ← integral_sub (hcdf_int ν) (hcdf_int μ)]
  refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by ring

/-- **Proposition `\label{estimate}` (`arXiv:2504.21531`, Section 2, lines 592–599)**: for every
`n : ℕ`, the `L¹(0, 1)` quantile discretization error satisfies
`∫ u in (0, 1), |q_{n+1}(u) - q(u)| ≤ (b - a)/(n + 1) + ϖ_{n+1, A}`. -/
theorem integral_abs_quantile_sub_atomicProbGridMeasure_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a < b) (ha : cdf μ a = 0) (hb : cdf μ b = 1)
    {A : Finset ℝ} (hA : ∀ y ∈ A, y ∈ Ioo a b) (n : ℕ) :
    ∫ u in Ioo (0 : ℝ) 1,
      |(atomicProbGridMeasure μ a b A (n + 1)).quantile u - μ.quantile u| ≤
        (b - a) / (n + 1 : ℝ) + atomicGridBoundaryError μ a b A (n + 1) := by
  classical
  set ν : Measure ℝ := atomicProbGridMeasure μ a b A (n + 1)
  have hν_prob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_atomicProbGridMeasure μ hab.le ha hb hA (n + 1)
  have haν : cdf ν a = 0 := by
    rw [cdf_atomicProbGridMeasure_of_lt μ hab.le ha hb hA (n + 1) hab]
    exact le_antisymm
      ((atomicGridMeasure_real_Iic_le_cdf μ hab.le ha hA (n + 1) a).trans_eq ha)
      measureReal_nonneg
  have hbν : cdf ν b = 1 := cdf_atomicProbGridMeasure_of_ge μ hab.le ha hb hA (n + 1) le_rfl
  have hle_cdf : ∀ x : ℝ, cdf ν x ≤ cdf μ x := by
    intro x
    by_cases hxb : x < b
    · rw [cdf_atomicProbGridMeasure_of_lt μ hab.le ha hb hA (n + 1) hxb]
      exact atomicGridMeasure_real_Iic_le_cdf μ hab.le ha hA (n + 1) x
    · push Not at hxb
      rw [cdf_atomicProbGridMeasure_of_ge μ hab.le ha hb hA (n + 1) hxb]
      exact hb ▸ monotone_cdf μ hxb
  rw [integral_abs_quantile_sub_eq_integral_cdf_sub μ ν ha hb haν hbν hle_cdf]
  set h : ℝ := (b - a) / (n + 1 : ℝ)
  have hhpos : 0 < h := div_pos (sub_pos.mpr hab) (by positivity)
  set rem : ℝ :=
    ∑ k ∈ badCellSet a b A (n + 1),
      μ.real (Ioc (gridPoint a b (n + 1) (k - 1)) (gridPoint a b (n + 1) k) \ (A : Set ℝ))
  have hpt : ∀ x ∈ Ioo a b, cdf μ x - cdf ν x ≤ (cdf ν (x + h) - cdf ν x) + rem := by
    intro x hx
    set m : ℕ := ⌊(x - a) * (n + 1 : ℝ) / (b - a)⌋₊
    have hx_lt_m1 : x < gridPoint a b (n + 1) (m + 1) := lt_gridPoint_floor_succ hab n x
    have hm1_le_xh : gridPoint a b (n + 1) (m + 1) ≤ x + h := by
      have hfl := gridPoint_floor_le hab n hx.1.le
      have hsub := gridPoint_sub a b (n + 1) m; push_cast at hsub; linarith
    have hm_lt_N : m < n + 1 := Nat.lt_of_not_ge fun hge ↦ by
      have hbx : b ≤ x := calc
        b = gridPoint a b (n + 1) (n + 1) := (gridPoint_self a b (Nat.succ_ne_zero n)).symm
        _ ≤ gridPoint a b (n + 1) m := gridPoint_monotone hab.le (n + 1) hge
        _ ≤ x := gridPoint_floor_le hab n hx.1.le
      linarith [hx.2]
    have hm1_le_N : m + 1 ≤ n + 1 := Nat.succ_le_of_lt hm_lt_N
    have hm1_le_b : gridPoint a b (n + 1) (m + 1) ≤ b := (gridPoint_mem_Icc hab.le hm1_le_N).2
    have hcdf_m1 : cdf μ (gridPoint a b (n + 1) (m + 1)) ≤ cdf ν (x + h) + rem := by
      rcases hm1_le_b.eq_or_lt with hm1_eq | hm1_lt
      · rw [cdf_atomicProbGridMeasure_of_ge μ hab.le ha hb hA (n + 1) (hm1_eq ▸ hm1_le_xh)]
        have hrem_nn : 0 ≤ rem := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
        linarith [cdf_le_one μ (gridPoint a b (n + 1) (m + 1))]
      · have hm1_mem : gridPoint a b (n + 1) (m + 1) ∈ Ico a b :=
          ⟨(gridPoint_mem_Icc hab.le hm1_le_N).1, hm1_lt⟩
        have hbd_m1 := cdf_sub_atomicGridMeasure_real_Iic_le μ hab ha hA n hm1_mem
        have hfl_m1 :
            ⌊(gridPoint a b (n + 1) (m + 1) - a) * (n + 1 : ℝ) / (b - a)⌋₊ = m + 1 := by
          have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
          have hn : (n + 1 : ℝ) ≠ 0 := by positivity
          have hratio :
              (gridPoint a b (n + 1) (m + 1) - a) * (n + 1 : ℝ) / (b - a) = ((m + 1 : ℕ) : ℝ) := by
            rw [gridPoint_def]; push_cast; field_simp [hba, hn]; ring
          rw [hratio, Nat.floor_natCast]
        rw [hfl_m1, sub_self, zero_add] at hbd_m1
        have hreal_le_ν :
            (atomicGridMeasure μ a b A (n + 1)).real
                (Iic (gridPoint a b (n + 1) (m + 1))) ≤ cdf ν (x + h) := by
          rw [← cdf_atomicProbGridMeasure_of_lt μ hab.le ha hb hA (n + 1) hm1_lt]
          exact monotone_cdf ν hm1_le_xh
        linarith
    linarith [monotone_cdf μ hx_lt_m1.le]
  have hint_cdf : ∀ f : ℝ → ℝ, Monotone f → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
      ∀ c d : ℝ, IntegrableOn f (Ioo c d) := by
    intro f hf hf0 hf1 c d
    refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := 1)).mono'
      hf.measurable.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x _
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]; exact hf1 x
  have hint_diff : IntegrableOn (fun x ↦ cdf μ x - cdf ν x) (Ioo a b) :=
    (hint_cdf (cdf μ) (monotone_cdf μ) (cdf_nonneg μ) (cdf_le_one μ) a b).sub
      (hint_cdf (cdf ν) (monotone_cdf ν) (cdf_nonneg ν) (cdf_le_one ν) a b)
  have hint_shift : IntegrableOn (fun x ↦ cdf ν (x + h)) (Ioo a b) :=
    hint_cdf (fun x ↦ cdf ν (x + h)) (fun x y hxy ↦ monotone_cdf ν (by linarith))
      (fun x ↦ cdf_nonneg ν (x + h)) (fun x ↦ cdf_le_one ν (x + h)) a b
  have hint_ν : IntegrableOn (cdf ν) (Ioo a b) :=
    hint_cdf (cdf ν) (monotone_cdf ν) (cdf_nonneg ν) (cdf_le_one ν) a b
  have hint_rem : IntegrableOn (fun _ : ℝ ↦ rem) (Ioo a b) :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hshift_eq : ∫ x in Ioo a b, cdf ν (x + h) = ∫ y in Ioo (a + h) (b + h), cdf ν y := by
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
    have hfun : (Ioo a b).indicator (fun x ↦ cdf ν (x + h)) =
        fun x ↦ (Ioo (a + h) (b + h)).indicator (cdf ν) (x + h) := by
      ext x; simp only [indicator_apply, mem_Ioo]
      split_ifs with h1 h2 h3
      · rfl
      · exact absurd ⟨by linarith [h1.1], by linarith [h1.2]⟩ h2
      · exact absurd ⟨by linarith [h3.1], by linarith [h3.2]⟩ h1
      · rfl
    rw [hfun]
    exact MeasureTheory.integral_add_right_eq_self
      (fun y ↦ (Ioo (a + h) (b + h)).indicator (cdf ν) y) h
  have hshift_le : ∫ x in Ioo a b, (cdf ν (x + h) - cdf ν x) ≤ h := by
    rw [integral_sub hint_shift hint_ν, hshift_eq,
      ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hab.le,
      ← intervalIntegral.integral_of_le (by linarith : a + h ≤ b + h)]
    have hint_ivl : ∀ c d : ℝ, IntervalIntegrable (cdf ν) volume c d := fun _ _ ↦
      (monotone_cdf ν).intervalIntegrable
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_ivl a (a + h)) (hint_ivl (a + h) b)
    have h2 : (∫ x in a + h..b + h, cdf ν x) =
        (∫ x in a + h..b, cdf ν x) + ∫ x in b..b + h, cdf ν x :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hint_ivl (a + h) b) (hint_ivl b (b + h))).symm
    have h_nonneg : 0 ≤ ∫ x in a..a + h, cdf ν x :=
      intervalIntegral.integral_nonneg (by linarith) (fun x _ ↦ cdf_nonneg ν x)
    have h_le_h : ∫ x in b..b + h, cdf ν x ≤ h := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := b) (b := b + h) (C := 1) (f := cdf ν) (fun x _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg ν x)]; exact cdf_le_one ν x)
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ b + h - b),
        one_mul, add_sub_cancel_left] at hbd
      exact (le_abs_self _).trans hbd
    linarith
  calc
    ∫ x in Ioo a b, (cdf μ x - cdf ν x)
        ≤ ∫ x in Ioo a b, ((cdf ν (x + h) - cdf ν x) + rem) :=
          setIntegral_mono_on hint_diff ((hint_shift.sub hint_ν).add hint_rem)
            measurableSet_Ioo hpt
    _ = (∫ x in Ioo a b, (cdf ν (x + h) - cdf ν x)) + ∫ _ in Ioo a b, rem :=
          integral_add (hint_shift.sub hint_ν) hint_rem
    _ ≤ h + (b - a) * rem := by
          have hconst : ∫ _ in Ioo a b, rem = (b - a) * rem := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
              ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
          linarith
    _ = (b - a) / (n + 1 : ℝ) + atomicGridBoundaryError μ a b A (n + 1) := by
          rw [atomicGridBoundaryError_eq_badCellSet]

/-- **Proposition (`arXiv:2504.21531`, Section 2, lines 634–665)**: when `cdf μ` is Lipschitz
with constant `L ≥ 0` on every closed subinterval `[u, v] ⊆ [a, b] \ A` (representing a bounded
p.d.f. `‖F'‖_∞ ≤ L` on `(a, b) \ A`), there exist constants `α, β ≥ 0` such that
`∫ u in (0, 1), |q_{n+1}(u) - q(u)| ≤ α / (n + 1) + β / (n + 1)²` for every `n : ℕ`. -/
theorem integral_abs_quantile_sub_atomicProbGridMeasure_le_quadratic
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a < b) (ha : cdf μ a = 0) (hb : cdf μ b = 1)
    {A : Finset ℝ} (hA : ∀ y ∈ A, y ∈ Ioo a b)
    {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b → Disjoint (Icc u v) (A : Set ℝ) →
      cdf μ v - cdf μ u ≤ L * (v - u)) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ ∀ n : ℕ,
      ∫ u in Ioo (0 : ℝ) 1,
        |(atomicProbGridMeasure μ a b A (n + 1)).quantile u - μ.quantile u| ≤
          α / (n + 1 : ℝ) + β / ((n + 1 : ℝ) ^ 2) := by
  classical
  let S : Finset ℝ := insert a (insert b A)
  let D : Finset ℝ := ((S ×ˢ S).filter (fun p ↦ p.1 < p.2)).image (fun p ↦ p.2 - p.1)
  have hD_ne : D.Nonempty := ⟨b - a, Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr
      ⟨Finset.mem_insert_self a _, Finset.mem_insert_of_mem (Finset.mem_insert_self b _)⟩, hab⟩,
    rfl⟩⟩
  let δ : ℝ := D.min' hD_ne
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_min'_iff]; rintro d hd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd; exact sub_pos.mpr (Finset.mem_filter.mp hp).2
  have hδ_gap : ∀ z ∈ S, ∀ w ∈ S, z < w → δ ≤ w - z := fun z hz w hw hzw ↦
    Finset.min'_le D (w - z) (Finset.mem_image.mpr ⟨(z, w),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz, hw⟩, hzw⟩, rfl⟩)
  let C : ℝ := max (2 * (A.card : ℝ) * L * (b - a)) ((b - a) * δ⁻¹)
  have hC_nn : 0 ≤ C := le_max_of_le_right (mul_nonneg (sub_nonneg.mpr hab.le)
    (inv_nonneg.mpr hδ_pos.le))
  refine ⟨(b - a) * (1 + C), (b - a) ^ 2 * L,
    mul_nonneg (sub_nonneg.mpr hab.le) (by linarith), mul_nonneg (sq_nonneg _) hL, fun n ↦ ?_⟩
  set h : ℝ := (b - a) / (n + 1 : ℝ)
  have hhpos : 0 < h := div_pos (sub_pos.mpr hab) (by positivity)
  have herr_le : atomicGridBoundaryError μ a b A (n + 1) ≤ C * h := by
    rcases lt_or_ge h δ with hh_lt | hh_ge
    · rw [atomicGridBoundaryError_eq_badCellSet]
      refine (mul_le_mul_of_nonneg_left (badCell_sum_le_sum_atoms μ hab A n)
        (sub_nonneg.mpr hab.le)).trans ?_
      have hterm : ∀ z ∈ A,
          ((μ.real (Iio z) - cdf μ (z - h)) + (cdf μ (z + h) - cdf μ z)) ≤ 2 * L * h := by
        intro z hz
        have hzS : z ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
        have haz : a ≤ z - h := by
          linarith [hδ_gap a (Finset.mem_insert_self a _) z hzS (hA z hz).1]
        have hzb : z + h ≤ b := by
          linarith [hδ_gap z hzS b (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
            (hA z hz).2]
        have hright_lip : cdf μ (z + h) - cdf μ z ≤ L * h := by
          have hadd0 : Tendsto (fun ε : ℝ ↦ z + ε) (𝓝 0) (𝓝 z) := by
            have h1 : Tendsto (fun ε : ℝ ↦ z + ε) (𝓝 0) (𝓝 (z + 0)) :=
              (tendsto_const_nhds (x := z)).add (tendsto_id (α := ℝ))
            rwa [add_zero] at h1
          have hlim : Tendsto (fun ε : ℝ ↦ cdf μ (z + h) - cdf μ (z + ε)) (𝓝[>] 0)
              (𝓝 (cdf μ (z + h) - cdf μ z)) :=
            (tendsto_const_nhds (x := cdf μ (z + h))).sub
              (((cdf μ).right_continuous z).tendsto.comp
                (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                  (hadd0.mono_left nhdsWithin_le_nhds)
                  (eventually_mem_nhdsWithin.mono fun _ hε ↦
                    mem_Ici.mpr (by linarith [mem_Ioi.mp hε]))))
          refine le_of_tendsto hlim ?_
          filter_upwards [Ioo_mem_nhdsGT hhpos] with ε hε
          have hdisj : Disjoint (Icc (z + ε) (z + h)) (A : Set ℝ) := by
            rw [Set.disjoint_left]; intro w hw hwA
            have hwS : w ∈ S := Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_coe.mp hwA))
            rcases lt_trichotomy w z with hwlt | rfl | hwgt
            · linarith [hw.1, hε.1]
            · linarith [hw.1, hε.1]
            · linarith [hw.2, hδ_gap z hzS w hwS hwgt]
          have hlip_ε := hlip (z + ε) (z + h) (by linarith [haz, hε.1]) (by linarith [hε.2])
            hzb hdisj
          nlinarith [hε.1]
        have hleft_lip : μ.real (Iio z) - cdf μ (z - h) ≤ L * h := by
          have hsub0 : Tendsto (fun ε : ℝ ↦ z - ε) (𝓝 0) (𝓝 z) := by
            have h1 : Tendsto (fun ε : ℝ ↦ z - ε) (𝓝 0) (𝓝 (z - 0)) :=
              (tendsto_const_nhds (x := z)).sub (tendsto_id (α := ℝ))
            rwa [sub_zero] at h1
          have hlim : Tendsto (fun ε : ℝ ↦ cdf μ (z - ε) - cdf μ (z - h)) (𝓝[>] 0)
              (𝓝 (μ.real (Iio z) - cdf μ (z - h))) := by
            rw [← μ.leftLim_cdf z, (monotone_cdf μ).leftLim_eq_sSup]
            exact (((monotone_cdf μ).tendsto_nhdsLT z).comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                (hsub0.mono_left nhdsWithin_le_nhds)
                (eventually_mem_nhdsWithin.mono fun _ hε ↦
                  mem_Iio.mpr (by linarith [mem_Ioi.mp hε])))).sub tendsto_const_nhds
          refine le_of_tendsto hlim ?_
          filter_upwards [Ioo_mem_nhdsGT hhpos] with ε hε
          have hdisj : Disjoint (Icc (z - h) (z - ε)) (A : Set ℝ) := by
            rw [Set.disjoint_left]; intro w hw hwA
            have hwS : w ∈ S := Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_coe.mp hwA))
            rcases lt_trichotomy w z with hwlt | rfl | hwgt
            · linarith [hw.1, hδ_gap w hwS z hzS hwlt]
            · linarith [hw.2, hε.1]
            · linarith [hw.2, hε.1]
          have hlip_ε := hlip (z - h) (z - ε) haz (by linarith [hε.2])
            (by linarith [hzb, hε.1]) hdisj
          nlinarith [hε.1]
        linarith
      calc
        (b - a) * ∑ z ∈ A, ((μ.real (Iio z) - cdf μ (z - h)) + (cdf μ (z + h) - cdf μ z))
            ≤ (b - a) * ∑ _ ∈ A, (2 * L * h) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (sub_nonneg.mpr hab.le)
        _ = (2 * (A.card : ℝ) * L * (b - a)) * h := by
              simp only [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ C * h := mul_le_mul_of_nonneg_right (le_max_left _ _) hhpos.le
    · rw [atomicGridBoundaryError_eq_badCellSet]
      have hsum_le_one :
          (∑ k ∈ badCellSet a b A (n + 1),
            μ.real (Ioc (gridPoint a b (n + 1) (k - 1)) (gridPoint a b (n + 1) k) \ (A : Set ℝ))) ≤
          1 := by
        calc
          (∑ k ∈ badCellSet a b A (n + 1),
              μ.real (Ioc (gridPoint a b (n + 1) (k - 1)) (gridPoint a b (n + 1) k) \ (A : Set ℝ)))
              ≤ ∑ k ∈ badCellSet a b A (n + 1),
                  μ.real (Ioc (gridPoint a b (n + 1) (k - 1)) (gridPoint a b (n + 1) k)) :=
                Finset.sum_le_sum fun _ _ ↦ measureReal_mono sdiff_subset
          _ = μ.real (⋃ k ∈ badCellSet a b A (n + 1),
                Ioc (gridPoint a b (n + 1) (k - 1)) (gridPoint a b (n + 1) k)) := by
              rw [measureReal_def, measure_biUnion_finset,
                ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _]
              · rfl
              · exact (grid_Ioc_pairwiseDisjoint hab.le (n + 1)).subset fun k hk ↦
                  Finset.mem_coe.mpr (badCellSet_subset (Finset.mem_coe.mp hk))
              · intro _ _; exact measurableSet_Ioc
          _ ≤ μ.real (Ioc a b) := measureReal_mono
              (iUnion₂_subset fun k hk ↦
                grid_Ioc_subset_Ioc hab.le (badCellSet_subset hk))
          _ = 1 := by rw [measureReal_Ioc_eq_cdf_sub' μ hab.le, hb, ha, sub_zero]
      have h1_le : 1 ≤ δ⁻¹ * h := by rw [inv_mul_eq_div, one_le_div hδ_pos]; exact hh_ge
      calc
        (b - a) * ∑ k ∈ badCellSet a b A (n + 1),
            μ.real (Ioc (gridPoint a b (n + 1) (k - 1)) (gridPoint a b (n + 1) k) \ (A : Set ℝ))
            ≤ (b - a) * 1 := mul_le_mul_of_nonneg_left hsum_le_one (sub_nonneg.mpr hab.le)
        _ ≤ (b - a) * (δ⁻¹ * h) := mul_le_mul_of_nonneg_left h1_le (sub_nonneg.mpr hab.le)
        _ = ((b - a) * δ⁻¹) * h := by ring
        _ ≤ C * h := mul_le_mul_of_nonneg_right (le_max_right _ _) hhpos.le
  have h1 := integral_abs_quantile_sub_atomicProbGridMeasure_le μ hab ha hb hA n
  have hquad_nn : 0 ≤ (b - a) ^ 2 * L / ((n + 1 : ℝ) ^ 2) :=
    div_nonneg (mul_nonneg (sq_nonneg _) hL) (sq_nonneg _)
  have hlin : (b - a) / (n + 1 : ℝ) + C * h = (b - a) * (1 + C) / (n + 1 : ℝ) := by
    dsimp only [h]; ring
  linarith

end Papers.arxiv_2504_21531
