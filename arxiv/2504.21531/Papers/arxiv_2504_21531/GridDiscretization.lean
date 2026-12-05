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

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.Probability.CDF
public import Papers.arxiv_2504_21531.QuantileConvergence
public import TauCeti.Probability.Quantile

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniform Grid Discretization and Riemann-Sum PDF Approximation

This module formalizes the atomless uniform-grid discretization, step-function quantile formula,
`O(1/n)` `L¹(0, 1)` quantile convergence rate, and Riemann-sum density discretization from
Section 2 of Becher, Boudabra, and Haggui (`arXiv:2504.21531`):

* **Uniform grid points** (`gridPoint`) and general telescoping/floor-index helpers
  (`sum_gridPoint_ofReal_sub`, `sum_gridPoint_dirac_Iic`) reused for both the atomless and atomic
  grid constructions.
* **Atomless uniform-grid discretization** (`atomlessGridMeasure`): for any probability measure `μ`
  supported on `(a, b]`, the discrete probability measures `μ_{n+1}` satisfy the pointwise CDF
  sandwich `F_{n+1}(x) ≤ F(x) ≤ F_{n+1}(x + (b - a)/(n + 1))` (`cdf_atomlessGridMeasure_sandwich`),
  converge weakly to `μ` (`weaklyConvergesTo_atomlessGridMeasure`), and achieve the `L¹(0, 1)`
  quantile convergence rate `‖q - q_{n+1}‖_{L¹(0, 1)} ≤ (b - a)/(n + 1)`
  (`integral_abs_quantile_sub_atomlessGridMeasure_le`).
* **Step-function quantile evaluation** (`quantile_atomlessGridMeasure_eq_of_mem_Ioo`): on every
  interval `(F(x_{k-1}), F(x_k))` (`1 ≤ k ≤ n + 1`), the quantile of `atomlessGridMeasure` equals
  the grid point `x_k`, connecting the grid approximation directly to the step-quantile periodic
  Hilbert transform.
* **Riemann-sum density discretization** (`riemannGridCumul`, `riemannGridMeasure`): convergence of
  cumulative left-endpoint Riemann sums (`tendsto_riemannGridCumul`), weak-distribution convergence
  of the discrete density measures on `Iic x` (`tendsto_riemannGridMeasure_Iic`), and verification
  that the total Riemann mass need not equal `1` even for a smooth probability density
  (`remark18_riemannGridCumul_ne_one`).

## Main declarations

* `Papers.«arxiv-2504.21531».gridPoint`
* `Papers.«arxiv-2504.21531».atomlessGridMeasure`
* `Papers.«arxiv-2504.21531».isProbabilityMeasure_atomlessGridMeasure`
* `Papers.«arxiv-2504.21531».cdf_atomlessGridMeasure`
* `Papers.«arxiv-2504.21531».cdf_atomlessGridMeasure_sandwich`
* `Papers.«arxiv-2504.21531».weaklyConvergesTo_atomlessGridMeasure`
* `Papers.«arxiv-2504.21531».integral_abs_quantile_sub_atomlessGridMeasure_le`
* `Papers.«arxiv-2504.21531».quantile_atomlessGridMeasure_eq_of_mem_Ioo`
* `Papers.«arxiv-2504.21531».riemannGridCumul`
* `Papers.«arxiv-2504.21531».riemannGridMeasure`
* `Papers.«arxiv-2504.21531».tendsto_riemannGridCumul`
* `Papers.«arxiv-2504.21531».tendsto_riemannGridMeasure_Iic`
* `Papers.«arxiv-2504.21531».remark18_riemannGridCumul_ne_one`

## Source correspondence

Corresponds to `NumericalApproach.tex` (`arXiv:2504.21531`,
Section 2):
* Grid points `x_k = a + (b - a) k / n` (`gridPoint`)
* Equation `\label{=00005Cmu_n}` with `A = ∅` (`atomlessGridMeasure`)
* Step-function quantile formula at line 587 (`quantile_atomlessGridMeasure_eq_of_mem_Ioo`)
* Corollary 16 (`integral_abs_quantile_sub_atomlessGridMeasure_le`)
* Equations `\label{new =00005Cmu}` and `\label{sigma_k}` (`riemannGridMeasure`,
  `riemannGridCumul`, `tendsto_riemannGridCumul`, `tendsto_riemannGridMeasure_Iic`)
* Remark 18 (`remark18_riemannGridCumul_ne_one`)
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2504_21531

/-! ### Uniform grid points and telescoping helpers -/

/-- The `k`-th uniform grid point `x_k = a + (b - a) k / n` subdividing `[a, b]` into `n` equal
subintervals. -/
def gridPoint (a b : ℝ) (n k : ℕ) : ℝ :=
  a + (b - a) * (k : ℝ) / (n : ℝ)

/-- Unfolding lemma for `gridPoint`. -/
lemma gridPoint_def (a b : ℝ) (n k : ℕ) :
    gridPoint a b n k = a + (b - a) * (k : ℝ) / (n : ℝ) :=
  rfl

@[simp]
lemma gridPoint_zero (a b : ℝ) (n : ℕ) : gridPoint a b n 0 = a := by
  simp [gridPoint_def]

@[simp]
lemma gridPoint_self (a b : ℝ) {n : ℕ} (hn : n ≠ 0) : gridPoint a b n n = b := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [gridPoint_def]
  field_simp [hn']
  ring

/-- Successive grid points differ by the constant mesh width `(b - a) / n`. -/
lemma gridPoint_sub (a b : ℝ) (n k : ℕ) :
    gridPoint a b n (k + 1) - gridPoint a b n k = (b - a) / (n : ℝ) := by
  rw [gridPoint_def, gridPoint_def]
  push_cast
  ring

/-- For `a < b` and `n > 0`, the uniform grid points are strictly increasing in the index `k`. -/
lemma gridPoint_strictMono {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n) :
    StrictMono (gridPoint a b n) := by
  intro j k hjk
  rw [gridPoint_def, gridPoint_def]
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hba : 0 < b - a := sub_pos.mpr hab
  have hjk' : (j : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hjk
  gcongr

/-- For `a ≤ b`, the uniform grid points are monotone in the index `k`. -/
lemma gridPoint_monotone {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    Monotone (gridPoint a b n) := by
  intro j k hjk
  rw [gridPoint_def, gridPoint_def]
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hjk' : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hjk
  gcongr

/-- Every grid point `gridPoint a b n k` with `k ≤ n` lies in `[a, b]`. -/
lemma gridPoint_mem_Icc {a b : ℝ} (hab : a ≤ b) {n k : ℕ} (hk : k ≤ n) :
    gridPoint a b n k ∈ Icc a b := by
  refine ⟨?_, ?_⟩
  · calc
      a = gridPoint a b n 0 := (gridPoint_zero a b n).symm
      _ ≤ gridPoint a b n k := gridPoint_monotone hab n (Nat.zero_le k)
  · rcases eq_or_ne n 0 with rfl | hn
    · simp [Nat.le_zero.mp hk, hab]
    · calc
        gridPoint a b n k ≤ gridPoint a b n n := gridPoint_monotone hab n hk
        _ = b := gridPoint_self a b hn

/-- For `a < b` and `a ≤ x`, the floor-indexed grid point lies at or below `x`. -/
lemma gridPoint_floor_le {a b : ℝ} (hab : a < b) (n : ℕ) {x : ℝ} (hax : a ≤ x) :
    gridPoint a b (n + 1) ⌊(x - a) * (n + 1 : ℝ) / (b - a)⌋₊ ≤ x := by
  have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hba : 0 < b - a := sub_pos.mpr hab
  have hfloor := Nat.floor_le (show 0 ≤ (x - a) * (n + 1 : ℝ) / (b - a) by
    have : 0 ≤ x - a := sub_nonneg.mpr hax
    positivity)
  rw [gridPoint_def]
  push_cast
  have hmul : (b - a) * (⌊(x - a) * (n + 1 : ℝ) / (b - a)⌋₊ : ℝ) ≤ (x - a) * (n + 1 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hfloor hba.le
    rw [mul_div_cancel₀ _ hba.ne'] at h1
    linarith
  have hdiv : (b - a) * (⌊(x - a) * (n + 1 : ℝ) / (b - a)⌋₊ : ℝ) / (n + 1 : ℝ) ≤ x - a :=
    (div_le_iff₀ hn).mpr hmul
  linarith

/-- For `a < b` and any `x : ℝ`, `x` lies strictly below the successor of its floor-indexed grid
point. -/
lemma lt_gridPoint_floor_succ {a b : ℝ} (hab : a < b) (n : ℕ) (x : ℝ) :
    x < gridPoint a b (n + 1) (⌊(x - a) * (n + 1 : ℝ) / (b - a)⌋₊ + 1) := by
  have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hba : 0 < b - a := sub_pos.mpr hab
  have hfloor := Nat.lt_floor_add_one ((x - a) * (n + 1 : ℝ) / (b - a))
  rw [gridPoint_def]
  push_cast
  have hmul : (x - a) * (n + 1 : ℝ) <
      (b - a) * ((⌊(x - a) * (n + 1 : ℝ) / (b - a)⌋₊ : ℝ) + 1) := by
    have h1 := mul_lt_mul_of_pos_left hfloor hba
    rw [mul_div_cancel₀ _ hba.ne'] at h1
    linarith
  have hdiv : x - a <
      (b - a) * ((⌊(x - a) * (n + 1 : ℝ) / (b - a)⌋₊ : ℝ) + 1) / (n + 1 : ℝ) :=
    (lt_div_iff₀ hn).mpr hmul
  linarith

private lemma sum_Icc_sub_pred (g : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (g k - g (k - 1)) = g n - g 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), ih]
    simp

private lemma sum_Icc_pred_eq_range (g : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, g (k - 1) = ∑ j ∈ Finset.range m, g j := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), Finset.sum_range_succ, ih]
    simp

/-- Telescoping identity in `ℝ≥0∞` for nonnegative increments of a monotone function `g` along the
uniform grid on `[a, b]`. -/
theorem sum_gridPoint_ofReal_sub {g : ℝ → ℝ} (hg : Monotone g) {a b : ℝ} (hab : a ≤ b)
    {n : ℕ} (hn : n ≠ 0) :
    (∑ k ∈ Finset.Icc 1 n,
        ENNReal.ofReal (g (gridPoint a b n k) - g (gridPoint a b n (k - 1)))) =
      ENNReal.ofReal (g b - g a) := by
  rw [← ENNReal.ofReal_sum_of_nonneg]
  · rw [sum_Icc_sub_pred (fun k ↦ g (gridPoint a b n k)), gridPoint_self a b hn, gridPoint_zero]
  · intro k _
    exact sub_nonneg.mpr (hg (gridPoint_monotone hab n (Nat.sub_le k 1)))

/-- Evaluation of the cumulative mass on `Iic x` for a grid-weighted sum of Dirac measures driven by
increments of a monotone function `g`. -/
theorem sum_gridPoint_dirac_Iic {g : ℝ → ℝ} (hg : Monotone g) {a b : ℝ} (hab : a < b)
    (n : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.Icc 1 (n + 1),
        ENNReal.ofReal (g (gridPoint a b (n + 1) k) - g (gridPoint a b (n + 1) (k - 1))) *
          Measure.dirac (gridPoint a b (n + 1) k) (Iic x)).toReal =
      if x < gridPoint a b (n + 1) 1 then 0
      else if b ≤ x then g b - g a
      else g (gridPoint a b (n + 1) ⌊(x - a) * (n + 1 : ℝ) / (b - a)⌋₊) - g a := by
  have hmono_grid : Monotone (gridPoint a b (n + 1)) := gridPoint_monotone hab.le (n + 1)
  have hstrict_grid : StrictMono (gridPoint a b (n + 1)) :=
    gridPoint_strictMono hab (Nat.succ_pos n)
  rw [ENNReal.toReal_sum fun k _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)]
  have hterm : ∀ k ∈ Finset.Icc 1 (n + 1),
      (ENNReal.ofReal (g (gridPoint a b (n + 1) k) - g (gridPoint a b (n + 1) (k - 1))) *
        Measure.dirac (gridPoint a b (n + 1) k) (Iic x)).toReal =
      if gridPoint a b (n + 1) k ≤ x then
        g (gridPoint a b (n + 1) k) - g (gridPoint a b (n + 1) (k - 1))
      else 0 := by
    intro k _
    simp only [Measure.dirac_apply' _ measurableSet_Iic, indicator_apply, mem_Iic]
    split_ifs with hkx
    · simp [ENNReal.toReal_ofReal (sub_nonneg.mpr (hg (hmono_grid (Nat.sub_le k 1))))]
    · simp
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hx1 hbx
  · refine Finset.sum_eq_zero fun k hk ↦ ite_eq_right_iff.mpr fun hkx ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    exact absurd (hx1.trans_le (hmono_grid hk1)) (not_lt.mpr hkx)
  · have hcongr : ∀ k ∈ Finset.Icc 1 (n + 1),
        (if gridPoint a b (n + 1) k ≤ x then
          g (gridPoint a b (n + 1) k) - g (gridPoint a b (n + 1) (k - 1))
        else 0) =
        g (gridPoint a b (n + 1) k) - g (gridPoint a b (n + 1) (k - 1)) := by
      intro k hk
      exact ite_eq_left_iff.mpr fun hnot ↦
        absurd ((gridPoint_mem_Icc hab.le (Finset.mem_Icc.mp hk).2).2.trans hbx) hnot
    rw [Finset.sum_congr rfl hcongr, sum_Icc_sub_pred (fun k ↦ g (gridPoint a b (n + 1) k)),
      gridPoint_self a b (Nat.succ_ne_zero n), gridPoint_zero]
  · push Not at hx1 hbx
    let m : ℕ := ⌊(x - a) * (n + 1 : ℝ) / (b - a)⌋₊
    have h01 : a < gridPoint a b (n + 1) 1 := by simpa using hstrict_grid zero_lt_one
    have hax : a ≤ x := (h01.trans_le hx1).le
    have hm_le_x : gridPoint a b (n + 1) m ≤ x := gridPoint_floor_le hab n hax
    have hx_lt_m1 : x < gridPoint a b (n + 1) (m + 1) := lt_gridPoint_floor_succ hab n x
    have hmn : m ≤ n + 1 := by
      by_contra hgt
      push Not at hgt
      have hle_b : b ≤ gridPoint a b (n + 1) m := by
        calc
          b = gridPoint a b (n + 1) (n + 1) := (gridPoint_self a b (Nat.succ_ne_zero n)).symm
          _ ≤ gridPoint a b (n + 1) m := hmono_grid hgt.le
      linarith
    have hfilter :
        (∑ k ∈ Finset.Icc 1 (n + 1),
          if gridPoint a b (n + 1) k ≤ x then
            g (gridPoint a b (n + 1) k) - g (gridPoint a b (n + 1) (k - 1))
          else 0) =
        ∑ k ∈ Finset.Icc 1 m,
          (g (gridPoint a b (n + 1) k) - g (gridPoint a b (n + 1) (k - 1))) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hk1, _⟩, hkx⟩
        refine ⟨hk1, ?_⟩
        by_contra hmk
        push Not at hmk
        have hgt_x : x < gridPoint a b (n + 1) k := hx_lt_m1.trans_le (hmono_grid hmk)
        linarith
      · rintro ⟨hk1, hkm⟩
        exact ⟨⟨hk1, hkm.trans hmn⟩, (hmono_grid hkm).trans hm_le_x⟩
    rw [hfilter, sum_Icc_sub_pred (fun k ↦ g (gridPoint a b (n + 1) k)), gridPoint_zero]

/-! ### Atomless uniform-grid discretization -/

/-- The uniform-grid discrete approximation `μ_n` placing mass `F(x_k) - F(x_{k-1})` at each
grid point `x_k` (`1 ≤ k ≤ n`) for a distribution `μ` supported on `(a, b]`. -/
def atomlessGridMeasure (μ : Measure ℝ) (a b : ℝ) (n : ℕ) : Measure ℝ :=
  ∑ k ∈ Finset.Icc 1 n,
    ENNReal.ofReal (cdf μ (gridPoint a b n k) - cdf μ (gridPoint a b n (k - 1))) •
      Measure.dirac (gridPoint a b n k)

/-- Unfolding lemma for `atomlessGridMeasure`. -/
lemma atomlessGridMeasure_def (μ : Measure ℝ) (a b : ℝ) (n : ℕ) :
    atomlessGridMeasure μ a b n =
      ∑ k ∈ Finset.Icc 1 n,
        ENNReal.ofReal (cdf μ (gridPoint a b n k) - cdf μ (gridPoint a b n (k - 1))) •
          Measure.dirac (gridPoint a b n k) :=
  rfl

/-- Set-evaluation formula for `atomlessGridMeasure`. -/
lemma atomlessGridMeasure_apply (μ : Measure ℝ) (a b : ℝ) (n : ℕ) (s : Set ℝ) :
    atomlessGridMeasure μ a b n s =
      ∑ k ∈ Finset.Icc 1 n,
        ENNReal.ofReal (cdf μ (gridPoint a b n k) - cdf μ (gridPoint a b n (k - 1))) *
          Measure.dirac (gridPoint a b n k) s := by
  simp [atomlessGridMeasure_def]

/-- The uniform-grid discrete approximation `atomlessGridMeasure μ a b n` has total mass `1`
whenever `n ≠ 0`, `cdf μ a = 0`, and `cdf μ b = 1`. -/
lemma atomlessGridMeasure_univ (μ : Measure ℝ) (a b : ℝ) {n : ℕ} (hn : n ≠ 0)
    (ha : cdf μ a = 0) (hb : cdf μ b = 1) :
    atomlessGridMeasure μ a b n univ = 1 := by
  have hab : a ≤ b := by
    by_contra hlt
    push Not at hlt
    have h1 : cdf μ b ≤ cdf μ a := monotone_cdf μ hlt.le
    linarith
  rw [atomlessGridMeasure_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
  rw [sum_gridPoint_ofReal_sub (monotone_cdf μ) hab hn, hb, ha, sub_zero, ENNReal.ofReal_one]

/-- Every positive-mesh uniform-grid approximation `atomlessGridMeasure μ a b (n + 1)` is a
probability measure when `cdf μ a = 0` and `cdf μ b = 1`. -/
theorem isProbabilityMeasure_atomlessGridMeasure (μ : Measure ℝ) (a b : ℝ) (n : ℕ)
    (ha : cdf μ a = 0) (hb : cdf μ b = 1) :
    IsProbabilityMeasure (atomlessGridMeasure μ a b (n + 1)) :=
  ⟨atomlessGridMeasure_univ μ a b (Nat.succ_ne_zero n) ha hb⟩

/-- Exact evaluation of `cdf (atomlessGridMeasure μ a b (n + 1)) x`: it equals `0` for `x < x_1`,
`1` for `b ≤ x`, and `cdf μ (gridPoint a b (n + 1) k)` on `[x_k, x_{k+1})` (`1 ≤ k ≤ n`). -/
theorem cdf_atomlessGridMeasure (μ : Measure ℝ) {a b : ℝ} (hab : a < b) (n : ℕ)
    (ha : cdf μ a = 0) (hb : cdf μ b = 1) (x : ℝ) :
    cdf (atomlessGridMeasure μ a b (n + 1)) x =
      if x < gridPoint a b (n + 1) 1 then 0
      else if b ≤ x then 1
      else cdf μ (gridPoint a b (n + 1) ⌊(x - a) * (n + 1 : ℝ) / (b - a)⌋₊) := by
  have : IsProbabilityMeasure (atomlessGridMeasure μ a b (n + 1)) :=
    isProbabilityMeasure_atomlessGridMeasure μ a b n ha hb
  rw [cdf_eq_real, measureReal_def, atomlessGridMeasure_apply,
    sum_gridPoint_dirac_Iic (monotone_cdf μ) hab n x, ha, hb, sub_zero, sub_zero]

/-- At every uniform grid point `x_k` (`0 ≤ k ≤ n + 1`), the CDF of `atomlessGridMeasure` matches
`cdf μ`. -/
theorem cdf_atomlessGridMeasure_gridPoint (μ : Measure ℝ) {a b : ℝ} (hab : a < b) (n : ℕ)
    (ha : cdf μ a = 0) (hb : cdf μ b = 1) {k : ℕ} (hk : k ≤ n + 1) :
    cdf (atomlessGridMeasure μ a b (n + 1)) (gridPoint a b (n + 1) k) =
      cdf μ (gridPoint a b (n + 1) k) := by
  have hstrict := gridPoint_strictMono hab (Nat.succ_pos n)
  rw [cdf_atomlessGridMeasure μ hab n ha hb]
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hstrict zero_lt_one) h, gridPoint_zero, ha]
  · have hge1 : gridPoint a b (n + 1) 1 ≤ gridPoint a b (n + 1) k :=
      (gridPoint_monotone hab.le (n + 1)) (Nat.one_le_iff_ne_zero.mpr hk0)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hge1)]
    rcases hk.eq_or_lt with rfl | hklt
    · rw [gridPoint_self a b (Nat.succ_ne_zero n), ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, hb]
    · have hltb : gridPoint a b (n + 1) k < b := by
        calc
          gridPoint a b (n + 1) k < gridPoint a b (n + 1) (n + 1) := hstrict hklt
          _ = b := gridPoint_self a b (Nat.succ_ne_zero n)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hltb)]
      have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
      have hn : (n + 1 : ℝ) ≠ 0 := by positivity
      have hratio : (gridPoint a b (n + 1) k - a) * (n + 1 : ℝ) / (b - a) = (k : ℝ) := by
        rw [gridPoint_def]
        push_cast
        field_simp [hba, hn]
        ring
      rw [hratio, Nat.floor_natCast]

/-- Pointwise CDF sandwiching for `atomlessGridMeasure`: for every `x : ℝ`,
`F_{n+1}(x) ≤ F(x) ≤ F_{n+1}(x + (b - a) / (n + 1))`. -/
theorem cdf_atomlessGridMeasure_sandwich (μ : Measure ℝ) {a b : ℝ} (hab : a < b) (n : ℕ)
    (ha : cdf μ a = 0) (hb : cdf μ b = 1) (x : ℝ) :
    cdf (atomlessGridMeasure μ a b (n + 1)) x ≤ cdf μ x ∧
      cdf μ x ≤ cdf (atomlessGridMeasure μ a b (n + 1)) (x + (b - a) / (n + 1 : ℝ)) := by
  have hstrict := gridPoint_strictMono hab (Nat.succ_pos n)
  refine ⟨?_, ?_⟩
  · rw [cdf_atomlessGridMeasure μ hab n ha hb x]
    split_ifs with hx1 hbx
    · exact cdf_nonneg μ x
    · exact hb ▸ monotone_cdf μ hbx
    · push Not at hx1 hbx
      have h01 : a < gridPoint a b (n + 1) 1 := by simpa using hstrict zero_lt_one
      have hax : a ≤ x := (h01.trans_le hx1).le
      exact monotone_cdf μ (gridPoint_floor_le hab n hax)
  · by_cases hxa : x ≤ a
    · have h0 : cdf μ x = 0 :=
        le_antisymm ((monotone_cdf μ hxa).trans ha.le) (cdf_nonneg μ x)
      rw [h0]
      exact cdf_nonneg _ _
    · push Not at hxa
      let y : ℝ := x + (b - a) / (n + 1 : ℝ)
      rw [cdf_atomlessGridMeasure μ hab n ha hb y]
      have hy_ge1 : gridPoint a b (n + 1) 1 ≤ y := by
        dsimp only [y]
        rw [gridPoint_def]
        push_cast
        simp only [mul_one]
        linarith
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hy_ge1)]
      split_ifs with hby
      · exact cdf_le_one μ x
      · have hy_lt := lt_gridPoint_floor_succ hab n y
        have hsub := gridPoint_sub a b (n + 1) ⌊(y - a) * (n + 1 : ℝ) / (b - a)⌋₊
        dsimp only [y] at hy_lt
        have hx_le : x ≤ gridPoint a b (n + 1) ⌊(y - a) * (n + 1 : ℝ) / (b - a)⌋₊ := by
          push_cast at hsub
          linarith
        exact monotone_cdf μ hx_le

/-! ### Weak convergence, `L¹(0, 1)` quantile rate, and step-function quantile formula -/

/-- Any sequence of measures whose CDFs sandwich `cdf μ` with mesh width `h n → 0` converges weakly
to `μ`. -/
theorem weaklyConvergesTo_of_cdf_sandwich (μs : ℕ → Measure ℝ) (μ : Measure ℝ) (h : ℕ → ℝ)
    (hh : Tendsto h atTop (𝓝 0))
    (hsand : ∀ n x, cdf (μs n) x ≤ cdf μ x ∧ cdf μ x ≤ cdf (μs n) (x + h n)) :
    WeaklyConvergesTo μs μ := by
  intro x hx
  have hshift : Tendsto (fun n : ℕ ↦ x - h n) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.sub hh
  have hlo : Tendsto (fun n : ℕ ↦ cdf μ (x - h n)) atTop (𝓝 (cdf μ x)) :=
    hx.tendsto.comp hshift
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds (fun n ↦ ?_)
    (fun n ↦ (hsand n x).1)
  have h2 := (hsand n (x - h n)).2
  rwa [sub_add_cancel] at h2

/-- Uniform-grid approximations `atomlessGridMeasure μ a b (n + 1)` converge weakly to `μ`. -/
theorem weaklyConvergesTo_atomlessGridMeasure (μ : Measure ℝ)
    {a b : ℝ} (hab : a < b) (ha : cdf μ a = 0) (hb : cdf μ b = 1) :
    WeaklyConvergesTo (fun n ↦ atomlessGridMeasure μ a b (n + 1)) μ := by
  refine weaklyConvergesTo_of_cdf_sandwich _ μ (fun n ↦ (b - a) / (n + 1 : ℝ)) ?_
    (fun n x ↦ cdf_atomlessGridMeasure_sandwich μ hab n ha hb x)
  exact tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- A quantile function bounded between `a` and `b` on `(0, 1)` is integrable on `(0, 1)`. -/
lemma integrableOn_quantile_of_bounds (μ : Measure ℝ) {a b : ℝ}
    (hlo : ∀ u ∈ Ioo (0 : ℝ) 1, a ≤ μ.quantile u)
    (hhi : ∀ u ∈ Ioo (0 : ℝ) 1, μ.quantile u ≤ b) :
    IntegrableOn μ.quantile (Ioo (0 : ℝ) 1) := by
  refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := max |a| |b|)).mono'
    (Measure.measurable_quantile μ).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [Real.norm_eq_abs, abs_le]
  have ha : -max |a| |b| ≤ a := by linarith [neg_abs_le a, le_max_left |a| |b|]
  have hb : b ≤ max |a| |b| := (le_abs_self b).trans (le_max_right |a| |b|)
  exact ⟨ha.trans (hlo u hu), (hhi u hu).trans hb⟩

/-- If `cdf ν` sandwiches `cdf μ` within a shift `h ≥ 0` and both measures live on `(a, b]`, then
`‖μ.quantile - ν.quantile‖_{L¹(0, 1)} ≤ h`. -/
theorem integral_abs_quantile_sub_le_of_cdf_sandwich (μ ν : Measure ℝ) {a b h : ℝ}
    (ha : cdf μ a = 0) (hb : cdf μ b = 1) (hbν : cdf ν b = 1)
    (hsand : ∀ x : ℝ, cdf ν x ≤ cdf μ x ∧ cdf μ x ≤ cdf ν (x + h)) :
    ∫ u in Ioo (0 : ℝ) 1, |μ.quantile u - ν.quantile u| ≤ h := by
  have hpt : ∀ u ∈ Ioo (0 : ℝ) 1, |μ.quantile u - ν.quantile u| ≤ h := by
    intro u hu
    have hlo : μ.quantile u ≤ ν.quantile u :=
      (Measure.cdf_le_iff_quantile_le μ ν).mp (fun x ↦ (hsand x).1) u hu.1 hu.2
    have hhi : ν.quantile u ≤ μ.quantile u + h :=
      (ν.quantile_le_iff hu.1 hu.2).mpr
        ((μ.le_cdf_quantile hu.2).trans (hsand (μ.quantile u)).2)
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hq1 : IntegrableOn μ.quantile (Ioo (0 : ℝ) 1) := by
    refine integrableOn_quantile_of_bounds μ (a := a) (b := b) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · exact le_of_not_gt fun hlt ↦
        hu.1.not_ge (((μ.quantile_le_iff hu.1 hu.2).mp hlt.le).trans_eq ha)
    · exact (μ.quantile_le_iff hu.1 hu.2).mpr (hb.symm ▸ hu.2.le)
  have hq2 : IntegrableOn ν.quantile (Ioo (0 : ℝ) 1) := by
    have haν : cdf ν a = 0 := le_antisymm ((hsand a).1.trans ha.le) (cdf_nonneg ν a)
    refine integrableOn_quantile_of_bounds ν (a := a) (b := b) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · exact le_of_not_gt fun hlt ↦
        hu.1.not_ge (((ν.quantile_le_iff hu.1 hu.2).mp hlt.le).trans_eq haν)
    · exact (ν.quantile_le_iff hu.1 hu.2).mpr (hbν.symm ▸ hu.2.le)
  calc
    ∫ u in Ioo (0 : ℝ) 1, |μ.quantile u - ν.quantile u|
        ≤ ∫ _ in Ioo (0 : ℝ) 1, h :=
          setIntegral_mono_on (hq1.sub hq2).abs (integrableOn_const (hs := measure_Ioo_lt_top.ne))
            measurableSet_Ioo hpt
    _ = h := by simp [smul_eq_mul]

/-- The uniform-grid discretization `atomlessGridMeasure μ a b (n + 1)` achieves the `O(1/n)`
`L¹(0, 1)` quantile error bound `‖q - q_{n+1}‖_{L¹(0, 1)} ≤ (b - a) / (n + 1)`. -/
theorem integral_abs_quantile_sub_atomlessGridMeasure_le (μ : Measure ℝ)
    {a b : ℝ} (hab : a < b) (ha : cdf μ a = 0) (hb : cdf μ b = 1) (n : ℕ) :
    ∫ u in Ioo (0 : ℝ) 1,
      |μ.quantile u - (atomlessGridMeasure μ a b (n + 1)).quantile u| ≤
        (b - a) / (n + 1 : ℝ) := by
  have hbν : cdf (atomlessGridMeasure μ a b (n + 1)) b = 1 := by
    have h := cdf_atomlessGridMeasure_gridPoint μ hab n ha hb (k := n + 1) le_rfl
    rwa [gridPoint_self a b (Nat.succ_ne_zero n), hb] at h
  exact integral_abs_quantile_sub_le_of_cdf_sandwich μ (atomlessGridMeasure μ a b (n + 1))
    ha hb hbν (cdf_atomlessGridMeasure_sandwich μ hab n ha hb)

/-- Step-function quantile evaluation for `atomlessGridMeasure`: on each open probability interval
`(F(x_{k-1}), F(x_k))` (`1 ≤ k ≤ n + 1`), the quantile function takes the constant value `x_k`. -/
theorem quantile_atomlessGridMeasure_eq_of_mem_Ioo (μ : Measure ℝ) {a b : ℝ} (hab : a < b)
    (ha : cdf μ a = 0) (hb : cdf μ b = 1) (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n + 1)
    {u : ℝ} (hu : u ∈ Ioo (cdf μ (gridPoint a b (n + 1) (k - 1)))
      (cdf μ (gridPoint a b (n + 1) k))) :
    (atomlessGridMeasure μ a b (n + 1)).quantile u = gridPoint a b (n + 1) k := by
  set ν : Measure ℝ := atomlessGridMeasure μ a b (n + 1)
  have hu0 : 0 < u := (cdf_nonneg μ _).trans_lt hu.1
  have hu1 : u < 1 := hu.2.trans_le (cdf_le_one μ _)
  have hle : ν.quantile u ≤ gridPoint a b (n + 1) k := by
    refine (ν.quantile_le_iff hu0 hu1).mpr ?_
    rw [cdf_atomlessGridMeasure_gridPoint μ hab n ha hb hkn]
    exact hu.2.le
  have hge : gridPoint a b (n + 1) k ≤ ν.quantile u := by
    by_contra hlt
    push Not at hlt
    have hcdf_lt : cdf ν (ν.quantile u) ≤ cdf μ (gridPoint a b (n + 1) (k - 1)) := by
      rw [cdf_atomlessGridMeasure μ hab n ha hb (ν.quantile u)]
      split_ifs with hq1 hbq
      · exact cdf_nonneg μ _
      · have hkb : gridPoint a b (n + 1) k ≤ b := (gridPoint_mem_Icc hab.le hkn).2
        linarith
      · push Not at hq1 hbq
        have hstrict := gridPoint_strictMono hab (Nat.succ_pos n)
        have h01 : a < gridPoint a b (n + 1) 1 := by simpa using hstrict zero_lt_one
        have hax : a ≤ ν.quantile u := (h01.trans_le hq1).le
        have hm_lt_k : ⌊(ν.quantile u - a) * (n + 1 : ℝ) / (b - a)⌋₊ < k :=
          hstrict.lt_iff_lt.mp ((gridPoint_floor_le hab n hax).trans_lt hlt)
        have hm_le : ⌊(ν.quantile u - a) * (n + 1 : ℝ) / (b - a)⌋₊ ≤ k - 1 := by omega
        exact monotone_cdf μ (gridPoint_monotone hab.le (n + 1) hm_le)
    exact (hcdf_lt.trans_lt hu.1).not_ge (ν.le_cdf_quantile hu1)
  exact le_antisymm hle hge

/-! ### Riemann-sum density discretization -/

/-- Left-endpoint cumulative Riemann sum `σ_k = ((b - a) / n) ∑_{j=0}^{k-1} f(x_j)` for a density
`f` on `[a, b]`. -/
def riemannGridCumul (f : ℝ → ℝ) (a b : ℝ) (n k : ℕ) : ℝ :=
  ((b - a) / (n : ℝ)) * ∑ j ∈ Finset.range k, f (gridPoint a b n j)

/-- Unfolding lemma for `riemannGridCumul`. -/
lemma riemannGridCumul_def (f : ℝ → ℝ) (a b : ℝ) (n k : ℕ) :
    riemannGridCumul f a b n k =
      ((b - a) / (n : ℝ)) * ∑ j ∈ Finset.range k, f (gridPoint a b n j) :=
  rfl

/-- Discrete Riemann-sum grid measure `∑_{k=1}^n ((b - a) / n) f(x_{k-1}) δ_{x_k}` built from a
density `f` on `[a, b]`. -/
def riemannGridMeasure (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : Measure ℝ :=
  ∑ k ∈ Finset.Icc 1 n,
    ENNReal.ofReal (((b - a) / (n : ℝ)) * f (gridPoint a b n (k - 1))) •
      Measure.dirac (gridPoint a b n k)

/-- Unfolding lemma for `riemannGridMeasure`. -/
lemma riemannGridMeasure_def (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    riemannGridMeasure f a b n =
      ∑ k ∈ Finset.Icc 1 n,
        ENNReal.ofReal (((b - a) / (n : ℝ)) * f (gridPoint a b n (k - 1))) •
          Measure.dirac (gridPoint a b n k) :=
  rfl

/-- Set-evaluation formula for `riemannGridMeasure`. -/
lemma riemannGridMeasure_apply (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) (s : Set ℝ) :
    riemannGridMeasure f a b n s =
      ∑ k ∈ Finset.Icc 1 n,
        ENNReal.ofReal (((b - a) / (n : ℝ)) * f (gridPoint a b n (k - 1))) *
          Measure.dirac (gridPoint a b n k) s := by
  simp [riemannGridMeasure_def]

@[simp]
lemma riemannGridCumul_zero (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    riemannGridCumul f a b n 0 = 0 := by
  simp [riemannGridCumul_def]

/-- Successive cumulative Riemann sums differ by `((b - a) / n) * f(x_k)`. -/
lemma riemannGridCumul_succ (f : ℝ → ℝ) (a b : ℝ) (n k : ℕ) :
    riemannGridCumul f a b n (k + 1) - riemannGridCumul f a b n k =
      ((b - a) / (n : ℝ)) * f (gridPoint a b n k) := by
  rw [riemannGridCumul_def, riemannGridCumul_def, Finset.sum_range_succ]
  ring

/-- For a nonnegative function `f` and `a ≤ b`, the cumulative Riemann sums are monotone in `k`. -/
lemma riemannGridCumul_mono {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    Monotone (riemannGridCumul f a b n) := by
  intro j k hjk
  rw [riemannGridCumul_def, riemannGridCumul_def]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjk) fun _ _ _ ↦ hf _)
    (div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg n))

private lemma abs_riemannGridCumul_sub_integral_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) {n m : ℕ} (hm : m ≤ n + 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hosc : ∀ j < m, ∀ t ∈ Icc (gridPoint a b (n + 1) j) (gridPoint a b (n + 1) (j + 1)),
      |f (gridPoint a b (n + 1) j) - f t| ≤ ε) :
    |riemannGridCumul f a b (n + 1) m - ∫ t in a..gridPoint a b (n + 1) m, f t| ≤
      ε * (b - a) := by
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hmono := gridPoint_monotone hab (n + 1)
  have hint : ∀ j < m,
      IntervalIntegrable f volume (gridPoint a b (n + 1) j) (gridPoint a b (n + 1) (j + 1)) := by
    intro j hj
    have hsub : Icc (gridPoint a b (n + 1) j) (gridPoint a b (n + 1) (j + 1)) ⊆ Icc a b := by
      intro t ht
      exact ⟨(gridPoint_mem_Icc hab (by omega)).1.trans ht.1,
        ht.2.trans (gridPoint_mem_Icc hab (by omega)).2⟩
    exact (hf.mono hsub).intervalIntegrable_of_Icc (hmono (Nat.le_succ j))
  have hadj : ∫ t in a..gridPoint a b (n + 1) m, f t =
      ∑ j ∈ Finset.range m,
        ∫ t in gridPoint a b (n + 1) j..gridPoint a b (n + 1) (j + 1), f t := by
    rw [show (∫ t in a..gridPoint a b (n + 1) m, f t) =
        ∫ t in gridPoint a b (n + 1) 0..gridPoint a b (n + 1) m, f t by rw [gridPoint_zero]]
    exact (intervalIntegral.sum_integral_adjacent_intervals hint).symm
  have hsum_const : riemannGridCumul f a b (n + 1) m =
      ∑ j ∈ Finset.range m,
        ∫ _ in gridPoint a b (n + 1) j..gridPoint a b (n + 1) (j + 1),
          f (gridPoint a b (n + 1) j) := by
    rw [riemannGridCumul_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, gridPoint_sub]
  have hdiff : riemannGridCumul f a b (n + 1) m - ∫ t in a..gridPoint a b (n + 1) m, f t =
      ∑ j ∈ Finset.range m,
        ∫ t in gridPoint a b (n + 1) j..gridPoint a b (n + 1) (j + 1),
          (f (gridPoint a b (n + 1) j) - f t) := by
    rw [hsum_const, hadj, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact (intervalIntegral.integral_sub intervalIntegrable_const
      (hint j (Finset.mem_range.mp hj))).symm
  rw [hdiff]
  calc
    |∑ j ∈ Finset.range m,
        ∫ t in gridPoint a b (n + 1) j..gridPoint a b (n + 1) (j + 1),
          (f (gridPoint a b (n + 1) j) - f t)|
        ≤ ∑ j ∈ Finset.range m,
            |∫ t in gridPoint a b (n + 1) j..gridPoint a b (n + 1) (j + 1),
              (f (gridPoint a b (n + 1) j) - f t)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.range m, ε * ((b - a) / (n + 1 : ℝ)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hle_j : gridPoint a b (n + 1) j ≤ gridPoint a b (n + 1) (j + 1) :=
            hmono (Nat.le_succ j)
          have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
            (a := gridPoint a b (n + 1) j) (b := gridPoint a b (n + 1) (j + 1)) (C := ε)
            (f := fun t ↦ f (gridPoint a b (n + 1) j) - f t) (fun t ht ↦ by
              rw [uIoc_of_le hle_j] at ht
              exact hosc j (Finset.mem_range.mp hj) t ⟨ht.1.le, ht.2⟩)
          rw [Real.norm_eq_abs, gridPoint_sub] at hbound
          have hstep_nn : 0 ≤ (b - a) / (n + 1 : ℝ) :=
            div_nonneg (sub_nonneg.mpr hab) hn_pos.le
          simpa [abs_of_nonneg hstep_nn] using hbound
    _ = (m : ℝ) * (ε * ((b - a) / (n + 1 : ℝ))) := by simp
    _ ≤ (n + 1 : ℝ) * (ε * ((b - a) / (n + 1 : ℝ))) := by
          have hm' : (m : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast hm
          have hfac : 0 ≤ ε * ((b - a) / (n + 1 : ℝ)) :=
            mul_nonneg hε (div_nonneg (sub_nonneg.mpr hab) hn_pos.le)
          exact mul_le_mul_of_nonneg_right hm' hfac
    _ = ε * (b - a) := by field_simp [hn_pos.ne']

/-- Convergence of the left-endpoint Riemann sum `riemannGridCumul f a b (n + 1) (n + 1)` to
`∫ x in a..b, f x` for any continuous function `f` on `[a, b]`. -/
theorem tendsto_riemannGridCumul {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun n : ℕ ↦ riemannGridCumul f a b (n + 1) (n + 1)) atTop
      (𝓝 (∫ x in a..b, f x)) := by
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hba1 : 0 < b - a + 1 := by linarith
  obtain ⟨δ, hδ, hδ_uc⟩ :=
    Metric.uniformContinuousOn_iff.mp huc (ε / (b - a + 1)) (div_pos hε hba1)
  have hstep : Tendsto (fun n : ℕ ↦ (b - a) / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hstep) δ hδ
  refine ⟨N, fun n hn ↦ ?_⟩
  have hstep_lt : (b - a) / (n + 1 : ℝ) < δ := by
    have h0 := hN n hn
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) (by positivity))] at h0
    exact h0
  have hosc : ∀ j < n + 1,
      ∀ t ∈ Icc (gridPoint a b (n + 1) j) (gridPoint a b (n + 1) (j + 1)),
        |f (gridPoint a b (n + 1) j) - f t| ≤ ε / (b - a + 1) := by
    intro j hj t ht
    have hxj : gridPoint a b (n + 1) j ∈ Icc a b := gridPoint_mem_Icc hab (by omega)
    have ht_mem : t ∈ Icc a b :=
      ⟨hxj.1.trans ht.1, ht.2.trans (gridPoint_mem_Icc hab (by omega)).2⟩
    have hdist : dist (gridPoint a b (n + 1) j) t < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.1)]
      have hsub := gridPoint_sub a b (n + 1) j
      push_cast at hsub
      linarith [ht.2]
    exact (hδ_uc _ hxj _ ht_mem hdist).le
  have hle := abs_riemannGridCumul_sub_integral_le hab hf (m := n + 1) le_rfl
    (div_pos hε hba1).le hosc
  rw [gridPoint_self a b (Nat.succ_ne_zero n)] at hle
  rw [Real.dist_eq]
  have hstrict : ε / (b - a + 1) * (b - a) < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hba1]
    nlinarith
  exact hle.trans_lt hstrict

/-- Weak-distribution convergence of `riemannGridMeasure`: for a continuous nonnegative density
`f` on `[a, b]` and every `x ∈ [a, b]`, the cumulative mass `(riemannGridMeasure f a b (n + 1)).real
(Iic x)` converges to `∫ t in a..x, f t`. -/
theorem tendsto_riemannGridMeasure_Iic {f : ℝ → ℝ} {a b x : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hf0 : ∀ t ∈ Icc a b, 0 ≤ f t) (hx : x ∈ Icc a b) :
    Tendsto (fun n : ℕ ↦ (riemannGridMeasure f a b (n + 1)).real (Iic x)) atTop
      (𝓝 (∫ t in a..x, f t)) := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · have hxa : x = a := le_antisymm hx.2 hx.1
    subst hxa
    simp [measureReal_def, riemannGridMeasure_apply]
  · have huc := isCompact_Icc.uniformContinuousOn_of_continuous hf
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    have hM0 : 0 ≤ M := (norm_nonneg (f a)).trans (hM a (left_mem_Icc.mpr hab))
    have heval : ∀ n : ℕ,
        (riemannGridMeasure f a b (n + 1)).real (Iic x) =
          riemannGridCumul f a b (n + 1) ⌊(x - a) * (n + 1 : ℝ) / (b - a)⌋₊ := by
      intro n
      set m : ℕ := ⌊(x - a) * (n + 1 : ℝ) / (b - a)⌋₊
      have hba : 0 < b - a := sub_pos.mpr hab_lt
      have hm_le : m ≤ n + 1 := by
        refine Nat.floor_le_of_le ?_
        have h1 : (x - a) * (n + 1 : ℝ) ≤ (b - a) * (n + 1 : ℝ) :=
          mul_le_mul_of_nonneg_right (sub_le_sub_right hx.2 a) (by positivity)
        have h2 : (x - a) * (n + 1 : ℝ) / (b - a) ≤ (n + 1 : ℝ) :=
          (div_le_iff₀ hba).mpr (by linarith)
        exact_mod_cast h2
      have hmono_grid := gridPoint_monotone hab (n + 1)
      have hm_le_x := gridPoint_floor_le hab_lt n hx.1
      have hx_lt_m1 := lt_gridPoint_floor_succ hab_lt n x
      rw [measureReal_def, riemannGridMeasure_apply,
        ENNReal.toReal_sum fun k _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)]
      have hterm : ∀ k ∈ Finset.Icc 1 (n + 1),
          (ENNReal.ofReal (((b - a) / ((n + 1 : ℕ) : ℝ)) * f (gridPoint a b (n + 1) (k - 1))) *
            Measure.dirac (gridPoint a b (n + 1) k) (Iic x)).toReal =
          if gridPoint a b (n + 1) k ≤ x then
            ((b - a) / ((n + 1 : ℕ) : ℝ)) * f (gridPoint a b (n + 1) (k - 1))
          else 0 := by
        intro k hk
        simp only [Measure.dirac_apply' _ measurableSet_Iic, indicator_apply, mem_Iic]
        have hk_mem : gridPoint a b (n + 1) (k - 1) ∈ Icc a b :=
          gridPoint_mem_Icc hab ((Nat.sub_le k 1).trans (Finset.mem_Icc.mp hk).2)
        have hnn : 0 ≤ ((b - a) / ((n + 1 : ℕ) : ℝ)) * f (gridPoint a b (n + 1) (k - 1)) :=
          mul_nonneg (div_nonneg hba.le (by positivity)) (hf0 _ hk_mem)
        split_ifs
        · simp; simpa using hnn
        · simp
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hfilt :
          (Finset.Icc 1 (n + 1)).filter (fun k ↦ gridPoint a b (n + 1) k ≤ x) =
            Finset.Icc 1 m := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hk1, _⟩, hkx⟩
          refine ⟨hk1, ?_⟩
          by_contra hmk
          push Not at hmk
          exact (hx_lt_m1.trans_le (hmono_grid hmk)).not_ge hkx
        · rintro ⟨hk1, hkm⟩
          exact ⟨⟨hk1, hkm.trans hm_le⟩, (hmono_grid hkm).trans hm_le_x⟩
      rw [hfilt, ← Finset.mul_sum, sum_Icc_pred_eq_range (fun j ↦ f (gridPoint a b (n + 1) j)),
        riemannGridCumul_def]
    simp_rw [heval]
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hba1 : 0 < b - a + 1 := by linarith
    have hε1 : 0 < ε / (2 * (b - a + 1)) := by positivity
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc _ hε1
    have hstep : Tendsto (fun n : ℕ ↦ (b - a) / (n + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hmin_pos : 0 < min δ (ε / (2 * (M + 1))) := lt_min hδ (by positivity)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hstep) _ hmin_pos
    refine ⟨N, fun n hn ↦ ?_⟩
    set m : ℕ := ⌊(x - a) * (n + 1 : ℝ) / (b - a)⌋₊
    have hba : 0 < b - a := sub_pos.mpr hab_lt
    have hm_le : m ≤ n + 1 := by
      refine Nat.floor_le_of_le ?_
      have h1 : (x - a) * (n + 1 : ℝ) ≤ (b - a) * (n + 1 : ℝ) :=
        mul_le_mul_of_nonneg_right (sub_le_sub_right hx.2 a) (by positivity)
      have h2 : (x - a) * (n + 1 : ℝ) / (b - a) ≤ (n + 1 : ℝ) :=
        (div_le_iff₀ hba).mpr (by linarith)
      exact_mod_cast h2
    have hstep_lt : (b - a) / (n + 1 : ℝ) < min δ (ε / (2 * (M + 1))) := by
      have h0 := hN n hn
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (div_nonneg hba.le (by positivity))] at h0
      exact h0
    have hstep_δ : (b - a) / (n + 1 : ℝ) < δ := hstep_lt.trans_le (min_le_left _ _)
    have hstep_M : (b - a) / (n + 1 : ℝ) < ε / (2 * (M + 1)) := hstep_lt.trans_le (min_le_right _ _)
    have hosc : ∀ j < m,
        ∀ t ∈ Icc (gridPoint a b (n + 1) j) (gridPoint a b (n + 1) (j + 1)),
          |f (gridPoint a b (n + 1) j) - f t| ≤ ε / (2 * (b - a + 1)) := by
      intro j hj t ht
      have hxj : gridPoint a b (n + 1) j ∈ Icc a b := gridPoint_mem_Icc hab (by omega)
      have ht_mem : t ∈ Icc a b :=
        ⟨hxj.1.trans ht.1, ht.2.trans (gridPoint_mem_Icc hab (by omega)).2⟩
      have hdist : dist (gridPoint a b (n + 1) j) t < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.1)]
        have hsub := gridPoint_sub a b (n + 1) j
        push_cast at hsub
        linarith [ht.2]
      exact (hδ_uc _ hxj _ ht_mem hdist).le
    have hpart1 := abs_riemannGridCumul_sub_integral_le hab hf hm_le hε1.le hosc
    have hxm_le_x : gridPoint a b (n + 1) m ≤ x := gridPoint_floor_le hab_lt n hx.1
    have hxm_mem : gridPoint a b (n + 1) m ∈ Icc a b := gridPoint_mem_Icc hab hm_le
    have hint_axm : IntervalIntegrable f volume a (gridPoint a b (n + 1) m) :=
      (hf.mono (Icc_subset_Icc le_rfl hxm_mem.2)).intervalIntegrable_of_Icc hxm_mem.1
    have hint_xmx : IntervalIntegrable f volume (gridPoint a b (n + 1) m) x :=
      (hf.mono (Icc_subset_Icc hxm_mem.1 hx.2)).intervalIntegrable_of_Icc hxm_le_x
    have hsplit : ∫ t in a..x, f t =
        (∫ t in a..gridPoint a b (n + 1) m, f t) +
          ∫ t in gridPoint a b (n + 1) m..x, f t :=
      (intervalIntegral.integral_add_adjacent_intervals hint_axm hint_xmx).symm
    have hpart2 : |∫ t in gridPoint a b (n + 1) m..x, f t| ≤ M * ((b - a) / (n + 1 : ℝ)) := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := gridPoint a b (n + 1) m) (b := x) (C := M) (f := f) (fun t ht ↦ by
          rw [uIoc_of_le hxm_le_x] at ht
          exact hM t ⟨hxm_mem.1.trans ht.1.le, ht.2.trans hx.2⟩)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxm_le_x)] at hbd
      have hlen : x - gridPoint a b (n + 1) m ≤ (b - a) / (n + 1 : ℝ) := by
        have hlt := lt_gridPoint_floor_succ hab_lt n x
        have hsub := gridPoint_sub a b (n + 1) m
        push_cast at hsub
        linarith
      exact hbd.trans (mul_le_mul_of_nonneg_left hlen hM0)
    have htri : |riemannGridCumul f a b (n + 1) m - ∫ t in a..x, f t| ≤
        |riemannGridCumul f a b (n + 1) m - ∫ t in a..gridPoint a b (n + 1) m, f t| +
          |∫ t in gridPoint a b (n + 1) m..x, f t| := by
      rw [hsplit]
      have heq : riemannGridCumul f a b (n + 1) m -
            ((∫ t in a..gridPoint a b (n + 1) m, f t) +
              ∫ t in gridPoint a b (n + 1) m..x, f t) =
          (riemannGridCumul f a b (n + 1) m - ∫ t in a..gridPoint a b (n + 1) m, f t) -
            ∫ t in gridPoint a b (n + 1) m..x, f t := by ring
      rw [heq]
      exact abs_sub _ _
    have hlt1 : ε / (2 * (b - a + 1)) * (b - a) < ε / 2 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hlt2 : M * ((b - a) / (n + 1 : ℝ)) < ε / 2 := by
      calc
        M * ((b - a) / (n + 1 : ℝ))
            ≤ (M + 1) * ((b - a) / (n + 1 : ℝ)) :=
              mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hba.le (by positivity))
        _ < (M + 1) * (ε / (2 * (M + 1))) :=
              mul_lt_mul_of_pos_left hstep_M (by positivity)
        _ = ε / 2 := by field_simp [show M + 1 ≠ 0 by positivity]
    rw [Real.dist_eq]
    linarith

/-- Explicit verification that the total left-endpoint Riemann mass need not equal `1` even for a
continuous probability density: for `f(x) = 2x` on `[0, 1]`, `∫_0^1 f = 1`, while
`riemannGridCumul f 0 1 (n + 1) (n + 1) = n / (n + 1) ≠ 1`. -/
theorem remark18_riemannGridCumul_ne_one (n : ℕ) :
    (∫ x in (0 : ℝ)..1, (2 : ℝ) * x) = 1 ∧
      riemannGridCumul (fun x ↦ 2 * x) 0 1 (n + 1) (n + 1) = (n : ℝ) / (n + 1 : ℝ) ∧
      riemannGridCumul (fun x ↦ 2 * x) 0 1 (n + 1) (n + 1) ≠ 1 := by
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t ^ 2) ((2 : ℝ) * x) x :=
    fun x _ ↦ by
      convert HasDerivAt.mul (hasDerivAt_id x) (hasDerivAt_id x) using 1
      · funext t; simp [sq]
      · simp [two_mul]
  have hint : (∫ x in (0 : ℝ)..1, (2 : ℝ) * x) = 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1)]
    norm_num
  have hval : riemannGridCumul (fun x ↦ 2 * x) 0 1 (n + 1) (n + 1) = (n : ℝ) / (n + 1 : ℝ) := by
    rw [riemannGridCumul_def]
    simp only [sub_zero, gridPoint_def, zero_add, one_mul, Nat.cast_add, Nat.cast_one]
    have hsum :
        (∑ j ∈ Finset.range (n + 1), (2 : ℝ) * ((j : ℝ) / (n + 1 : ℝ))) =
          (2 * (∑ j ∈ Finset.range (n + 1), j : ℕ) : ℝ) / (n + 1 : ℝ) := by
      rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hgauss : 2 * ∑ j ∈ Finset.range (n + 1), j = n * (n + 1) := by
      have h := Finset.sum_range_id_mul_two (n + 1)
      simpa [mul_comm] using h
    rw [hsum]
    have hgaussR : (2 * (∑ j ∈ Finset.range (n + 1), j : ℕ) : ℝ) = (n : ℝ) * (n + 1 : ℝ) := by
      have h : (2 * ∑ j ∈ Finset.range (n + 1), j : ℕ) = n * (n + 1) := hgauss
      exact_mod_cast h
    rw [show (2 : ℝ) * (∑ j ∈ Finset.range (n + 1), j : ℕ) = (n : ℝ) * (n + 1 : ℝ) from hgaussR]
    field_simp [hn]
  refine ⟨hint, hval, ?_⟩
  rw [hval, ne_eq, div_eq_one_iff_eq hn]
  linarith

end Papers.arxiv_2504_21531
