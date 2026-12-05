module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuya Kawamata, Kosuke Mitarai, Keisuke
   Fujii, "Quasi-Monte Carlo Method for Linear Combination Unitaries via Classical
   Post-Processing", arXiv:2509.14451, https://arxiv.org/abs/2509.14451. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule
public import Papers.arxiv_2509_14451.HadamardTest

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# LCU-CPP via the Trapezoid Rule

This module formalizes the $d$-dimensional composite trapezoidal rule and the LCU-CPP trapezoid
estimator error analysis from Section II.C (`sec:tr`, `main.tex:215-250`) and Appendix C
(`ap:tr`, `main.tex:889-972`) of Kawamata–Mitarai–Fujii (`arXiv:2509.14451`).

## Main definitions

* `Papers.arxiv_2509_14451.gridStep`, `Papers.arxiv_2509_14451.gridPoint1D`,
  `Papers.arxiv_2509_14451.trapezoidWeight1D`: 1D grid spacing $\Delta = (b - a)/(n - 1)$,
  grid points, and composite trapezoidal weights ($1/2$ at endpoints, $1$ in the interior).
* `Papers.arxiv_2509_14451.trapezoidGridPoint`, `Papers.arxiv_2509_14451.trapezoidWeight`,
  `Papers.arxiv_2509_14451.trapezoidStepProd`, `Papers.arxiv_2509_14451.trapezoidRuleND`:
  the $d$-dimensional tensor-product composite trapezoidal rule on $V = \prod_{j=1}^d [a_j, b_j]$.
* `Papers.arxiv_2509_14451.trapezoidMeasure`, `Papers.arxiv_2509_14451.trapezoidEstimator`:
  the product probability space and estimator
  $\nu^{\mathrm{tr}} = (\prod_j \Delta_j) \sum_k \omega_k f(\mathbf{t}_k^{\mathrm{tr}})
  \nu_k^{\mathrm{tr}}$ (`main.tex:222, 921`).
* `Papers.arxiv_2509_14451.trapezoidHtConst`, `Papers.arxiv_2509_14451.trapezoidNiConst`:
  the Hadamard-test constant $C^{\mathrm{tr,ht}}$ (`main.tex:238`) and numerical integration
  constant $C^{\mathrm{tr,ni}}$ (`main.tex:245-246`).

## Main results

* `Papers.arxiv_2509_14451.trapezoidRuleND_error_le`: exact non-asymptotic $d$-dimensional
  composite trapezoidal error bound
  $|T_{\mathbf{K}}(h) - \int_V h| \le \sum_{j=1}^d \frac{|V|}{12} M_j \Delta_j^2$, proved by
  induction on $d$ via Mathlib's 1D `trapezoidal_error_le_of_c2`.
* `Papers.arxiv_2509_14451.trapezoidRuleND_error_le_uniform`: uniform-grid bound
  $|T_N(h) - \int_V h| \le C^{\mathrm{tr,ni}} / K^{2/d}$ (`main.tex:244, 909-913`).
* `Papers.arxiv_2509_14451.trapezoidEstimator_expectation`,
  `Papers.arxiv_2509_14451.trapezoidEstimator_variance_eq`,
  `Papers.arxiv_2509_14451.trapezoidEstimator_variance_le`, and
  `Papers.arxiv_2509_14451.trapezoidEstimator_mse`: exact expectation, bias bound, variance
  formula, upper bound $\mathrm{Var}[\nu^{\mathrm{tr}}] \le C^{\mathrm{tr,ht}}/(MK) +
  \mathcal{O}(1/(MK^{2/d+1}))$, and MSE decomposition (`main.tex:225-247, 938-970`).
* `Papers.arxiv_2509_14451.trapezoidVariance_boundary_discrepancy_counterexample`: public
  counterexample showing that the intermediate equality in Appendix C Eq. (956)
  (`main.tex:956`) has boundary discrepancy $-\Theta(\Delta / K)$ rather than
  $\mathcal{O}(\Delta / K^2)$ when $f \ne 0$ on $\partial V$, while the upper bound in Eqs.
  (237) and (960) holds unconditionally.
-/

public section

namespace Papers.arxiv_2509_14451

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped Matrix.Norms.L2Operator

/-! ### 1D and $d$-dimensional composite trapezoidal rule -/

/-- Step size $\Delta = (b - a) / (n - 1)$ for $n$ evenly spaced grid points on $[a, b]$
(`main.tex:222, 893, 927`). -/
noncomputable def gridStep (a b : ℝ) (n : ℕ) : ℝ :=
  (b - a) / ((n - 1 : ℕ) : ℝ)

/-- The $k$-th evenly spaced grid point $a + k \Delta$ on $[a, b]$ for $k \in \mathrm{Fin}\, n$. -/
noncomputable def gridPoint1D (a b : ℝ) (n : ℕ) (k : Fin n) : ℝ :=
  a + (k.1 : ℝ) * gridStep a b n

/-- 1D composite trapezoidal weight: $1/2$ at the endpoints $k = 0$ and $k = n - 1$, and $1$ at
interior points (`main.tex:221, 928`). -/
noncomputable def trapezoidWeight1D (n : ℕ) (k : Fin n) : ℝ :=
  if k.1 = 0 ∨ k.1 + 1 = n then (1 / 2 : ℝ) else 1

/-- Nonnegativity of `gridStep` when `a ≤ b`. -/
theorem gridStep_nonneg {a b : ℝ} (hab : a ≤ b) (n : ℕ) : 0 ≤ gridStep a b n := by
  unfold gridStep
  have h1 : 0 ≤ b - a := sub_nonneg.mpr hab
  positivity

/-- Uniform-grid step bound $\Delta \le 2 (b - a) / n$ for $n \ge 2$ (`main.tex:907, 958`). -/
theorem gridStep_le_two_mul_div {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 2 ≤ n) :
    gridStep a b n ≤ 2 * (b - a) / (n : ℝ) := by
  unfold gridStep
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    exact Nat.cast_pos.mpr (by omega)
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_div_iff₀ hn1 hn0]
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast]
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

/-- Every 1D grid point lies in `[a, b]` when `a ≤ b` and `2 ≤ n`. -/
theorem gridPoint1D_mem_Icc {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    gridPoint1D a b n k ∈ Set.Icc a b := by
  unfold gridPoint1D gridStep
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_le : (k.1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show k.1 ≤ n - 1 by omega)
  constructor
  · have : 0 ≤ (k.1 : ℝ) * ((b - a) / ((n - 1 : ℕ) : ℝ)) := by positivity
    linarith
  · have hmul : (k.1 : ℝ) * ((b - a) / ((n - 1 : ℕ) : ℝ)) ≤ b - a := by
      rw [mul_div_assoc', div_le_iff₀ hn1]
      nlinarith
    linarith

/-- Bounds `0 ≤ trapezoidWeight1D n k ≤ 1`. -/
theorem trapezoidWeight1D_nonneg (n : ℕ) (k : Fin n) : 0 ≤ trapezoidWeight1D n k := by
  unfold trapezoidWeight1D
  split_ifs <;> norm_num

/-- Upper bound `trapezoidWeight1D n k ≤ 1`. -/
theorem trapezoidWeight1D_le_one (n : ℕ) (k : Fin n) : trapezoidWeight1D n k ≤ 1 := by
  unfold trapezoidWeight1D
  split_ifs <;> norm_num

/-- Sum of 1D trapezoidal weights equals `n - 1` for `2 ≤ n`. -/
theorem sum_trapezoidWeight1D {n : ℕ} (hn : 2 ≤ n) :
    ∑ k : Fin n, trapezoidWeight1D n k = ((n - 1 : ℕ) : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [trapezoidWeight1D, Fin.val_zero, true_or, ↓reduceIte, Fin.val_last,
    Fin.val_succ, Fin.val_castSucc]
  have hmid : ∑ i : Fin m,
      (if i.1 + 1 = 0 ∨ i.1 + 1 + 1 = m + 2 then (1 / 2 : ℝ) else 1) = (m : ℝ) := by
    calc
      ∑ i : Fin m, (if i.1 + 1 = 0 ∨ i.1 + 1 + 1 = m + 2 then (1 / 2 : ℝ) else 1)
          = ∑ _i : Fin m, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hne : i.1 ≠ m := Nat.ne_of_lt i.2
            simp [hne]
      _ = (m : ℝ) := by simp
  rw [hmid]
  simp only [or_true, ↓reduceIte]
  have hsub : m + 2 - 1 = m + 1 := by omega
  rw [hsub]
  push_cast
  ring

/-- Total quadrature weight $\Delta \sum_{k=0}^{n-1} w_n(k) = b - a$ for $n \ge 2$. -/
theorem gridStep_mul_sum_trapezoidWeight1D (a b : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    gridStep a b n * ∑ k : Fin n, trapezoidWeight1D n k = b - a := by
  rw [sum_trapezoidWeight1D hn, gridStep]
  have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn1]

/-- Exact equality between our weighted 1D trapezoidal sum and Mathlib's
`trapezoidal_integral f (n - 1) a b` for `2 ≤ n`. -/
theorem trapezoid1D_eq_mathlib (f : ℝ → ℝ) (a b : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    gridStep a b n * ∑ k : Fin n, trapezoidWeight1D n k * f (gridPoint1D a b n k) =
      trapezoidal_integral f (n - 1) a b := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [trapezoidal_integral, gridStep]
  have hsub : m + 2 - 1 = m + 1 := by omega
  have hsub2 : m + 1 - 1 = m := by omega
  rw [hsub, hsub2]
  congr 1
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h0 : trapezoidWeight1D (m + 2) 0 * f (gridPoint1D a b (m + 2) 0) = (1 / 2 : ℝ) * f a := by
    simp [trapezoidWeight1D, gridPoint1D]
  have hlast :
      trapezoidWeight1D (m + 2) (Fin.last m).succ *
          f (gridPoint1D a b (m + 2) (Fin.last m).succ) =
        (1 / 2 : ℝ) * f b := by
    have hpt : gridPoint1D a b (m + 2) (Fin.last m).succ = b := by
      simp only [gridPoint1D, gridStep, Fin.val_succ, Fin.val_last, hsub]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      field_simp [hm1]
      ring
    rw [hpt]
    simp [trapezoidWeight1D]
  have hmid :
      ∑ x : Fin m, trapezoidWeight1D (m + 2) x.castSucc.succ *
          f (gridPoint1D a b (m + 2) x.castSucc.succ) =
        ∑ k ∈ Finset.range m, f (a + (↑k + 1) * (b - a) / ↑(m + 1)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hw : trapezoidWeight1D (m + 2) k.castSucc.succ = 1 := by
      simp only [trapezoidWeight1D, Fin.val_succ, Fin.val_castSucc]
      have hne : k.1 ≠ m := Nat.ne_of_lt k.2
      simp [hne]
    rw [hw, one_mul]
    congr 1
    simp only [gridPoint1D, gridStep, Fin.val_succ, Fin.val_castSucc, hsub, Nat.cast_add,
      Nat.cast_one]
    ring
  rw [h0, hlast, hmid]
  ring

/-- 1D composite trapezoidal rule error bound inherited directly from Mathlib's
`trapezoidal_error_le_of_c2`. -/
theorem trapezoid1D_error_le {f : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 2 ≤ n)
    (hf : ContDiffOn ℝ 2 f (Set.Icc a b))
    (hM : ∀ x, |iteratedDerivWithin 2 f (Set.Icc a b) x| ≤ M) :
    |gridStep a b n * ∑ k : Fin n, trapezoidWeight1D n k * f (gridPoint1D a b n k) -
        ∫ x in Set.Icc a b, f x| ≤
      (b - a) / 12 * M * gridStep a b n ^ 2 := by
  have hNpos : 0 < n - 1 := by omega
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hf' : ContDiffOn ℝ 2 f (Set.uIcc a b) := huIcc ▸ hf
  have hM' : ∀ x, |iteratedDerivWithin 2 f (Set.uIcc a b) x| ≤ M := fun x ↦ huIcc ▸ hM x
  have herr := trapezoidal_error_le_of_c2 hf' hM' hNpos
  rw [trapezoidal_error, ← trapezoid1D_eq_mathlib f a b hn,
    intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc] at herr
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at herr
  refine herr.trans_eq ?_
  rw [gridStep]
  have hNne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hNne]

/-! ### Multi-dimensional tensor-product trapezoidal rule -/

/-- A $d$-dimensional grid point $\mathbf{t}_{\mathbf{k}}^{\mathrm{tr}}$ in `hyperrect a b`
(`main.tex:218-222, 928`). -/
noncomputable def trapezoidGridPoint {d : ℕ} (a b : Fin d → ℝ) (K : Fin d → ℕ)
    (k : ∀ j : Fin d, Fin (K j)) : Fin d → ℝ :=
  fun j ↦ gridPoint1D (a j) (b j) (K j) (k j)

/-- Tensor-product trapezoidal weight $\omega_{\mathbf{k}} = \prod_{j=1}^d w_{K_j}(k_j)$
(`main.tex:221, 928`). -/
noncomputable def trapezoidWeight {d : ℕ} (K : Fin d → ℕ)
    (k : ∀ j : Fin d, Fin (K j)) : ℝ :=
  ∏ j : Fin d, trapezoidWeight1D (K j) (k j)

/-- Product of grid spacings $\prod_{j=1}^d \Delta_j$ (`main.tex:222, 921`). -/
noncomputable def trapezoidStepProd {d : ℕ} (a b : Fin d → ℝ) (K : Fin d → ℕ) : ℝ :=
  ∏ j : Fin d, gridStep (a j) (b j) (K j)

/-- The $d$-dimensional composite trapezoidal rule
$T_{\mathbf{K}}(h) = (\prod_{j=1}^d \Delta_j) \sum_{\mathbf{k}} \omega_{\mathbf{k}}
h(\mathbf{t}_{\mathbf{k}}^{\mathrm{tr}})$ (`main.tex:222, 921`). -/
noncomputable def trapezoidRuleND {d : ℕ} (a b : Fin d → ℝ) (K : Fin d → ℕ)
    (h : (Fin d → ℝ) → ℝ) : ℝ :=
  trapezoidStepProd a b K *
    ∑ k : (∀ j : Fin d, Fin (K j)), trapezoidWeight K k * h (trapezoidGridPoint a b K k)

/-- Every multi-dimensional grid point lies in `hyperrect a b`. -/
theorem trapezoidGridPoint_mem_hyperrect {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ j, a j ≤ b j)
    {K : Fin d → ℕ} (hK : ∀ j, 2 ≤ K j) (k : ∀ j : Fin d, Fin (K j)) :
    trapezoidGridPoint a b K k ∈ hyperrect a b := by
  rw [mem_hyperrect_iff]
  exact fun j ↦ gridPoint1D_mem_Icc (hab j) (hK j) (k j)

/-- Bounds `0 ≤ trapezoidWeight K k` and `trapezoidWeight K k ≤ 1`. -/
theorem trapezoidWeight_nonneg {d : ℕ} (K : Fin d → ℕ) (k : ∀ j : Fin d, Fin (K j)) :
    0 ≤ trapezoidWeight K k :=
  Finset.prod_nonneg fun j _ ↦ trapezoidWeight1D_nonneg (K j) (k j)

/-- Upper bound `trapezoidWeight K k ≤ 1`. -/
theorem trapezoidWeight_le_one {d : ℕ} (K : Fin d → ℕ) (k : ∀ j : Fin d, Fin (K j)) :
    trapezoidWeight K k ≤ 1 :=
  Finset.prod_le_one₀ (fun j _ ↦ trapezoidWeight1D_nonneg (K j) (k j))
    (fun j _ ↦ trapezoidWeight1D_le_one (K j) (k j))

/-- Hence `trapezoidWeight K k ^ 2 ≤ trapezoidWeight K k` (used to upper-bound the trapezoid
estimator variance in Eqs. (237) and (960)). -/
theorem trapezoidWeight_sq_le {d : ℕ} (K : Fin d → ℕ) (k : ∀ j : Fin d, Fin (K j)) :
    trapezoidWeight K k ^ 2 ≤ trapezoidWeight K k := by
  have h0 := trapezoidWeight_nonneg K k
  have h1 := trapezoidWeight_le_one K k
  nlinarith

/-- Nonnegativity of `trapezoidStepProd`. -/
theorem trapezoidStepProd_nonneg {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ j, a j ≤ b j)
    (K : Fin d → ℕ) : 0 ≤ trapezoidStepProd a b K :=
  Finset.prod_nonneg fun j _ ↦ gridStep_nonneg (hab j) (K j)

/-- Total quadrature weight equals the box volume $|V|$. -/
theorem trapezoidStepProd_mul_sum_weight {d : ℕ} (a b : Fin d → ℝ)
    {K : Fin d → ℕ} (hK : ∀ j, 2 ≤ K j) :
    trapezoidStepProd a b K * ∑ k : (∀ j : Fin d, Fin (K j)), trapezoidWeight K k =
      hyperrectVolume a b := by
  rw [hyperrectVolume_eq_prod]
  unfold trapezoidStepProd trapezoidWeight
  rw [← Fintype.prod_sum (fun j (k : Fin (K j)) ↦ trapezoidWeight1D (K j) k),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ gridStep_mul_sum_trapezoidWeight1D (a j) (b j) (hK j)

/-- Uniform-grid step product bound $\prod_{j=1}^d \Delta_j \le 2^d |V| / N^d$
(`main.tex:958`). -/
theorem trapezoidStepProd_uniform_le {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ j, a j ≤ b j)
    {N : ℕ} (hN : 2 ≤ N) :
    trapezoidStepProd a b (fun _ ↦ N) ≤
      (2 : ℝ) ^ d * hyperrectVolume a b / ((N ^ d : ℕ) : ℝ) := by
  rw [hyperrectVolume_eq_prod]
  unfold trapezoidStepProd
  calc
    ∏ j : Fin d, gridStep (a j) (b j) N
        ≤ ∏ j : Fin d, (2 * (b j - a j) / (N : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun j _ ↦ gridStep_nonneg (hab j) N) fun j _ ↦
            gridStep_le_two_mul_div (hab j) hN
    _ = (∏ _j : Fin d, (2 : ℝ)) * (∏ j : Fin d, (b j - a j)) / (∏ _j : Fin d, (N : ℝ)) := by
          rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]
    _ = (2 : ℝ) ^ d * (∏ j : Fin d, (b j - a j)) / ((N ^ d : ℕ) : ℝ) := by
          simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private def piSuccEquiv {d : ℕ} (K : Fin (d + 1) → ℕ) :
    (Fin (K 0) × (∀ j : Fin d, Fin (K j.succ))) ≃ (∀ j : Fin (d + 1), Fin (K j)) where
  toFun p := Fin.cons p.1 p.2
  invFun k := (k 0, fun j ↦ k j.succ)
  left_inv p := by
    ext
    · simp
    · simp
  right_inv k := by
    ext j
    refine Fin.cases ?_ ?_ j <;> simp

private lemma trapezoidRuleND_succ {d : ℕ} (a b : Fin (d + 1) → ℝ) (K : Fin (d + 1) → ℕ)
    (h : (Fin (d + 1) → ℝ) → ℝ) :
    trapezoidRuleND a b K h =
      gridStep (a 0) (b 0) (K 0) *
        ∑ k₀ : Fin (K 0), trapezoidWeight1D (K 0) k₀ *
          trapezoidRuleND (fun j ↦ a j.succ) (fun j ↦ b j.succ) (fun j ↦ K j.succ)
            (fun x' ↦ h (Fin.cons (gridPoint1D (a 0) (b 0) (K 0) k₀) x')) := by
  unfold trapezoidRuleND trapezoidStepProd
  rw [Fin.prod_univ_succ]
  simp_rw [mul_left_comm (trapezoidWeight1D (K 0) _), ← Finset.mul_sum]
  rw [mul_assoc]
  congr 2
  rw [← (piSuccEquiv K).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  have hw : trapezoidWeight K (piSuccEquiv K (k₀, k')) =
      trapezoidWeight1D (K 0) k₀ * trapezoidWeight (fun j ↦ K j.succ) k' := by
    unfold trapezoidWeight
    rw [Fin.prod_univ_succ]
    simp [piSuccEquiv]
  have hpt : trapezoidGridPoint a b K (piSuccEquiv K (k₀, k')) =
      Fin.cons (gridPoint1D (a 0) (b 0) (K 0) k₀)
        (trapezoidGridPoint (fun j ↦ a j.succ) (fun j ↦ b j.succ) (fun j ↦ K j.succ) k') := by
    ext j
    refine Fin.cases ?_ ?_ j <;> simp [trapezoidGridPoint, piSuccEquiv]
  rw [hw, hpt]
  ring

private lemma setIntegral_hyperrect_succ {d : ℕ} (a b : Fin (d + 1) → ℝ)
    {h : (Fin (d + 1) → ℝ) → ℝ} (hcont : ContinuousOn h (hyperrect a b)) :
    ∫ x in hyperrect a b, h x =
      ∫ t in Set.Icc (a 0) (b 0),
        ∫ x' in hyperrect (fun j : Fin d ↦ a j.succ) (fun j : Fin d ↦ b j.succ),
          h (Fin.cons t x') := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
  have hpre : e ⁻¹' (Set.Icc (a 0) (b 0) ×ˢ
      hyperrect (fun j : Fin d ↦ a j.succ) (fun j : Fin d ↦ b j.succ)) = hyperrect a b := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, mem_hyperrect_iff, e,
      MeasurableEquiv.piFinSuccAbove_apply]
    constructor
    · intro ⟨h0, hrest⟩ j
      exact Fin.cases h0 hrest j
    · intro hx
      exact ⟨hx 0, fun j ↦ hx j.succ⟩
  have hcomp : ∫ p in Set.Icc (a 0) (b 0) ×ˢ
      hyperrect (fun j : Fin d ↦ a j.succ) (fun j : Fin d ↦ b j.succ),
        h (e.symm p) ∂(volume.prod volume) =
      ∫ x in hyperrect a b, h x := by
    have hmap := hmp.setIntegral_preimage_emb e.measurableEmbedding (fun p ↦ h (e.symm p))
      (Set.Icc (a 0) (b 0) ×ˢ hyperrect (fun j : Fin d ↦ a j.succ) (fun j : Fin d ↦ b j.succ))
    rw [hpre] at hmap
    simpa only [MeasurableEquiv.symm_apply_apply] using hmap.symm
  rw [← hcomp]
  have hcont_prod : ContinuousOn (fun p : ℝ × (Fin d → ℝ) ↦ h (e.symm p))
      (Set.Icc (a 0) (b 0) ×ˢ
        hyperrect (fun j : Fin d ↦ a j.succ) (fun j : Fin d ↦ b j.succ)) := by
    have hsymm_eq : ∀ p : ℝ × (Fin d → ℝ), e.symm p = Fin.cons p.1 p.2 := fun p ↦
      MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons p.1 p.2
    have hcont_cons : Continuous (fun p : ℝ × (Fin d → ℝ) ↦ e.symm p) := by
      have : (fun p : ℝ × (Fin d → ℝ) ↦ e.symm p) = fun p ↦ Fin.cons p.1 p.2 :=
        funext hsymm_eq
      rw [this]
      refine continuous_pi fun j ↦ ?_
      refine Fin.cases continuous_fst (fun i ↦ (continuous_apply i).comp continuous_snd) j
    refine hcont.comp hcont_cons.continuousOn fun p hp ↦ ?_
    rw [hsymm_eq, mem_hyperrect_iff]
    intro j
    exact Fin.cases hp.1 (fun i ↦ (mem_hyperrect_iff.mp hp.2) i) j
  have hint_prod : IntegrableOn (fun p : ℝ × (Fin d → ℝ) ↦ h (e.symm p))
      (Set.Icc (a 0) (b 0) ×ˢ
        hyperrect (fun j : Fin d ↦ a j.succ) (fun j : Fin d ↦ b j.succ))
      (volume.prod volume) :=
    hcont_prod.integrableOn_compact
      (isCompact_Icc.prod (isCompact_hyperrect _ _))
  rw [MeasureTheory.setIntegral_prod _ hint_prod]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  refine MeasureTheory.setIntegral_congr_fun (measurableSet_hyperrect _ _) fun x' _ ↦ ?_
  rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]

/-- **Exact $d$-dimensional composite trapezoidal rule error bound** (Appendix C, `main.tex:904`):
for any continuous function $h$ on $V = \prod_{j=1}^d [a_j, b_j]$ whose coordinate slices are $C^2$
with second-derivative bounds $|\partial_j^2 h| \le M_j$,
$$\left| T_{\mathbf{K}}(h) - \int_V h(\mathbf{x})\, d\mathbf{x} \right|
  \le \sum_{j=1}^d \frac{|V|}{12} M_j \Delta_j^2.$$
Proved unconditionally by induction on $d$ using Mathlib's 1D `trapezoidal_error_le_of_c2`. -/
theorem trapezoidRuleND_error_le : ∀ {d : ℕ} {a b : Fin d → ℝ}
    (_hab : ∀ j, a j ≤ b j) {K : Fin d → ℕ} (_hK : ∀ j, 2 ≤ K j)
    {h : (Fin d → ℝ) → ℝ} (_hcont : ContinuousOn h (hyperrect a b))
    {M : Fin d → ℝ}
    (_hc2 : ∀ j (x : Fin d → ℝ), x ∈ hyperrect a b →
      ContDiffOn ℝ 2 (fun t ↦ h (Function.update x j t)) (Set.Icc (a j) (b j)))
    (_hM : ∀ j (x : Fin d → ℝ), x ∈ hyperrect a b → ∀ t,
      |iteratedDerivWithin 2 (fun s ↦ h (Function.update x j s)) (Set.Icc (a j) (b j)) t| ≤ M j),
    |trapezoidRuleND a b K h - ∫ x in hyperrect a b, h x| ≤
      ∑ j : Fin d, hyperrectVolume a b / 12 * M j * gridStep (a j) (b j) (K j) ^ 2
  | 0, a, b, _hab, K, _hK, h, _hcont, M, _hc2, _hM => by
    have huniq : hyperrect a b = Set.univ := hyperrect_fin0 a b
    have hT : trapezoidRuleND a b K h = h Fin.elim0 := by
      unfold trapezoidRuleND trapezoidStepProd trapezoidWeight
      simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      rw [Fintype.sum_unique]
      exact congrArg h (Subsingleton.elim _ Fin.elim0)
    have hI : ∫ x in hyperrect a b, h x = h Fin.elim0 := by
      rw [huniq, Measure.restrict_univ]
      have hconst : h = fun _ ↦ h Fin.elim0 := by
        ext x; exact congrArg h (Subsingleton.elim x Fin.elim0)
      rw [hconst, MeasureTheory.integral_const, smul_eq_mul]
      have hvol1 : volume.real (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
        rw [← huniq, volume_real_hyperrect (fun j ↦ Fin.elim0 j), hyperrectVolume_eq_prod]
        simp
      rw [hvol1, one_mul]
    rw [hT, hI, sub_self, abs_zero]
    simp
  | d + 1, a, b, hab, K, hK, h, hcont, M, hc2, hM => by
    let a' : Fin d → ℝ := fun j ↦ a j.succ
    let b' : Fin d → ℝ := fun j ↦ b j.succ
    let K' : Fin d → ℕ := fun j ↦ K j.succ
    let M' : Fin d → ℝ := fun j ↦ M j.succ
    have hab' : ∀ j, a' j ≤ b' j := fun j ↦ hab j.succ
    have hK' : ∀ j, 2 ≤ K' j := fun j ↦ hK j.succ
    have hTsplit := trapezoidRuleND_succ a b K h
    have hIsplit := setIntegral_hyperrect_succ a b hcont
    -- Intermediate term: ∫_{a_0}^{b_0} T_d(h(t, ·)) dt
    let mid : ℝ := ∫ t in Set.Icc (a 0) (b 0),
      trapezoidRuleND a' b' K' (fun x' ↦ h (Fin.cons t x'))
    have hcont_slice : ∀ x' ∈ hyperrect a' b',
        ContinuousOn (fun t ↦ h (Fin.cons t x')) (Set.Icc (a 0) (b 0)) := by
      intro x' hx'
      have hcons_cont : Continuous fun t : ℝ ↦ Fin.cons (α := fun _ : Fin (d + 1) ↦ ℝ) t x' := by
        refine continuous_pi fun j ↦ ?_
        exact Fin.cases continuous_id (fun i ↦ continuous_const) j
      refine hcont.comp hcons_cont.continuousOn fun t ht ↦ ?_
      rw [mem_hyperrect_iff]
      exact fun j ↦ Fin.cases ht (fun i ↦ (mem_hyperrect_iff.mp hx') i) j
    -- Bound 1: |T_{d+1}(h) - mid| ≤ (|V_{d+1}| / 12) * M 0 * Δ_0^2
    have hmid_eq : mid = trapezoidStepProd a' b' K' *
        ∑ k' : (∀ j : Fin d, Fin (K' j)), trapezoidWeight K' k' *
          ∫ t in Set.Icc (a 0) (b 0), h (Fin.cons t (trapezoidGridPoint a' b' K' k')) := by
      simp only [mid, trapezoidRuleND, MeasureTheory.integral_const_mul]
      congr 1
      have hint_k : ∀ k' ∈ (Finset.univ : Finset (∀ j : Fin d, Fin (K' j))),
          IntegrableOn (fun t ↦ trapezoidWeight K' k' *
            h (Fin.cons t (trapezoidGridPoint a' b' K' k'))) (Set.Icc (a 0) (b 0)) := by
        intro k' _
        have hmem := trapezoidGridPoint_mem_hyperrect hab' hK' k'
        exact ((hcont_slice _ hmem).const_mul _).integrableOn_compact isCompact_Icc
      rw [MeasureTheory.integral_finsetSum _ hint_k]
      refine Finset.sum_congr rfl fun k' _ ↦ MeasureTheory.integral_const_mul _ _
    have hT_swap : trapezoidRuleND a b K h = trapezoidStepProd a' b' K' *
        ∑ k' : (∀ j : Fin d, Fin (K' j)), trapezoidWeight K' k' *
          (gridStep (a 0) (b 0) (K 0) *
            ∑ k₀ : Fin (K 0), trapezoidWeight1D (K 0) k₀ *
              h (Fin.cons (gridPoint1D (a 0) (b 0) (K 0) k₀)
                (trapezoidGridPoint a' b' K' k'))) := by
      rw [hTsplit]
      simp only [trapezoidRuleND, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
      ring
    have hbound1 : |trapezoidRuleND a b K h - mid| ≤
        hyperrectVolume a b / 12 * M 0 * gridStep (a 0) (b 0) (K 0) ^ 2 := by
      rw [hT_swap, hmid_eq, ← mul_sub, ← Finset.sum_sub_distrib,
        abs_mul, abs_of_nonneg (trapezoidStepProd_nonneg hab' K')]
      calc
        trapezoidStepProd a' b' K' *
            |∑ k' : (∀ j : Fin d, Fin (K' j)),
              (trapezoidWeight K' k' *
                  (gridStep (a 0) (b 0) (K 0) *
                    ∑ k₀ : Fin (K 0), trapezoidWeight1D (K 0) k₀ *
                      h (Fin.cons (gridPoint1D (a 0) (b 0) (K 0) k₀)
                        (trapezoidGridPoint a' b' K' k'))) -
                trapezoidWeight K' k' *
                  ∫ t in Set.Icc (a 0) (b 0),
                    h (Fin.cons t (trapezoidGridPoint a' b' K' k')))|
            ≤ trapezoidStepProd a' b' K' *
              ∑ k' : (∀ j : Fin d, Fin (K' j)),
                trapezoidWeight K' k' *
                  ((b 0 - a 0) / 12 * M 0 * gridStep (a 0) (b 0) (K 0) ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ (trapezoidStepProd_nonneg hab' K')
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              refine Finset.sum_le_sum fun k' _ ↦ ?_
              rw [← mul_sub, abs_mul, abs_of_nonneg (trapezoidWeight_nonneg K' k')]
              refine mul_le_mul_of_nonneg_left ?_ (trapezoidWeight_nonneg K' k')
              let x0 : Fin (d + 1) → ℝ := Fin.cons (a 0) (trapezoidGridPoint a' b' K' k')
              have hx0 : x0 ∈ hyperrect a b := by
                rw [mem_hyperrect_iff]
                intro j
                exact Fin.cases ⟨le_rfl, hab 0⟩
                  (fun i ↦ (mem_hyperrect_iff.mp
                    (trapezoidGridPoint_mem_hyperrect hab' hK' k')) i) j
              have hupd : ∀ t, h (Fin.cons t (trapezoidGridPoint a' b' K' k')) =
                  h (Function.update x0 0 t) := by
                intro t; congr 1; ext j
                exact Fin.cases (by simp [x0]) (fun i ↦ by simp [x0]) j
              simp_rw [hupd]
              exact trapezoid1D_error_le (hab 0) (hK 0) (hc2 0 x0 hx0) (hM 0 x0 hx0)
        _ = (trapezoidStepProd a' b' K' * ∑ k' : (∀ j : Fin d, Fin (K' j)), trapezoidWeight K' k') *
              ((b 0 - a 0) / 12 * M 0 * gridStep (a 0) (b 0) (K 0) ^ 2) := by
              rw [← Finset.sum_mul, ← mul_assoc]
        _ = hyperrectVolume a b / 12 * M 0 * gridStep (a 0) (b 0) (K 0) ^ 2 := by
              rw [trapezoidStepProd_mul_sum_weight a' b' hK', hyperrectVolume_succ a b]
              ring
    -- Bound 2: |mid - ∫_V h| ≤ ∑ j : Fin d, (|V_{d+1}| / 12) * M j.succ * Δ_{j.succ}^2
    have hslice_ih : ∀ t ∈ Set.Icc (a 0) (b 0),
        |trapezoidRuleND a' b' K' (fun x' ↦ h (Fin.cons t x')) -
            ∫ x' in hyperrect a' b', h (Fin.cons t x')| ≤
          ∑ j : Fin d, hyperrectVolume a' b' / 12 * M' j *
            gridStep (a' j) (b' j) (K' j) ^ 2 := by
      intro t ht
      have hcont_t : ContinuousOn (fun x' ↦ h (Fin.cons t x')) (hyperrect a' b') := by
        have hcons_cont : Continuous fun x' : Fin d → ℝ ↦
            Fin.cons (α := fun _ : Fin (d + 1) ↦ ℝ) t x' := by
          refine continuous_pi fun j ↦ ?_
          exact Fin.cases continuous_const (fun i ↦ continuous_apply i) j
        refine hcont.comp hcons_cont.continuousOn fun x' hx' ↦ ?_
        rw [mem_hyperrect_iff]
        exact fun j ↦ Fin.cases ht (fun i ↦ (mem_hyperrect_iff.mp hx') i) j
      have hc2_t : ∀ j (x' : Fin d → ℝ), x' ∈ hyperrect a' b' →
          ContDiffOn ℝ 2 (fun s ↦ h (Fin.cons t (Function.update x' j s)))
            (Set.Icc (a' j) (b' j)) := by
        intro j x' hx'
        have hx : Fin.cons t x' ∈ hyperrect a b := by
          rw [mem_hyperrect_iff]
          exact fun i ↦ Fin.cases ht (fun l ↦ (mem_hyperrect_iff.mp hx') l) i
        have hupd : (fun s ↦ h (Fin.cons t (Function.update x' j s))) =
            fun s ↦ h (Function.update (Fin.cons t x') j.succ s) := by
          ext s; congr 1; ext i
          refine Fin.cases ?_ (fun l ↦ ?_) i
          · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
          · by_cases hl : l = j <;> simp [hl]
        rw [hupd]
        exact hc2 j.succ (Fin.cons t x') hx
      have hM_t : ∀ j (x' : Fin d → ℝ), x' ∈ hyperrect a' b' → ∀ s,
          |iteratedDerivWithin 2 (fun u ↦ h (Fin.cons t (Function.update x' j u)))
              (Set.Icc (a' j) (b' j)) s| ≤ M' j := by
        intro j x' hx' s
        have hx : Fin.cons t x' ∈ hyperrect a b := by
          rw [mem_hyperrect_iff]
          exact fun i ↦ Fin.cases ht (fun l ↦ (mem_hyperrect_iff.mp hx') l) i
        have hupd : (fun u ↦ h (Fin.cons t (Function.update x' j u))) =
            fun u ↦ h (Function.update (Fin.cons t x') j.succ u) := by
          ext u; congr 1; ext i
          refine Fin.cases ?_ (fun l ↦ ?_) i
          · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
          · by_cases hl : l = j <;> simp [hl]
        rw [hupd]
        exact hM j.succ (Fin.cons t x') hx s
      exact trapezoidRuleND_error_le hab' hK' hcont_t hc2_t hM_t
    have hint_mid : IntegrableOn
        (fun t ↦ trapezoidRuleND a' b' K' (fun x' ↦ h (Fin.cons t x'))) (Set.Icc (a 0) (b 0)) := by
      unfold trapezoidRuleND
      have hsum : IntegrableOn (fun t ↦ ∑ k' : (∀ j : Fin d, Fin (K' j)),
          trapezoidWeight K' k' * h (Fin.cons t (trapezoidGridPoint a' b' K' k')))
          (Set.Icc (a 0) (b 0)) := by
        refine Finset.induction_on (Finset.univ : Finset (∀ j : Fin d, Fin (K' j))) ?_ ?_
        · simp
        · intro k' s hk' ih
          have hmem := trapezoidGridPoint_mem_hyperrect hab' hK' k'
          have h1 : IntegrableOn
              (fun t ↦ trapezoidWeight K' k' * h (Fin.cons t (trapezoidGridPoint a' b' K' k')))
              (Set.Icc (a 0) (b 0)) :=
            ((hcont_slice _ hmem).const_mul _).integrableOn_compact isCompact_Icc
          have hadd := h1.add ih
          exact hadd.congr_fun
            (fun t _ ↦ by simp [Finset.sum_insert hk']) measurableSet_Icc
      exact hsum.const_mul _
    have hint_int : IntegrableOn
        (fun t ↦ ∫ x' in hyperrect a' b', h (Fin.cons t x')) (Set.Icc (a 0) (b 0)) := by
      have hcont_prod : ContinuousOn (fun p : ℝ × (Fin d → ℝ) ↦ h (Fin.cons p.1 p.2))
          (Set.Icc (a 0) (b 0) ×ˢ hyperrect a' b') := by
        have hcons_cont : Continuous fun p : ℝ × (Fin d → ℝ) ↦
            Fin.cons (α := fun _ : Fin (d + 1) ↦ ℝ) p.1 p.2 := by
          refine continuous_pi fun j ↦ ?_
          exact Fin.cases continuous_fst (fun i ↦ (continuous_apply i).comp continuous_snd) j
        refine hcont.comp hcons_cont.continuousOn fun p hp ↦ ?_
        rw [mem_hyperrect_iff]
        exact fun j ↦ Fin.cases hp.1 (fun i ↦ (mem_hyperrect_iff.mp hp.2) i) j
      have hprod : IntegrableOn (fun p : ℝ × (Fin d → ℝ) ↦ h (Fin.cons p.1 p.2))
          (Set.Icc (a 0) (b 0) ×ˢ hyperrect a' b') (volume.prod volume) :=
        hcont_prod.integrableOn_compact (isCompact_Icc.prod (isCompact_hyperrect a' b'))
      have hprod' : Integrable (fun p : ℝ × (Fin d → ℝ) ↦ h (Fin.cons p.1 p.2))
          ((volume.restrict (Set.Icc (a 0) (b 0))).prod (volume.restrict (hyperrect a' b'))) := by
        simpa only [IntegrableOn, ← Measure.prod_restrict] using hprod
      exact hprod'.integral_prod_left
    have hbound2 : |mid - ∫ x in hyperrect a b, h x| ≤
        ∑ j : Fin d, hyperrectVolume a b / 12 * M j.succ *
          gridStep (a j.succ) (b j.succ) (K j.succ) ^ 2 := by
      rw [hIsplit]
      change |(∫ t in Set.Icc (a 0) (b 0),
          trapezoidRuleND a' b' K' (fun x' ↦ h (Fin.cons t x'))) -
        ∫ t in Set.Icc (a 0) (b 0), ∫ x' in hyperrect a' b', h (Fin.cons t x')| ≤ _
      rw [← MeasureTheory.integral_sub hint_mid hint_int]
      let C : ℝ := ∑ j : Fin d, hyperrectVolume a' b' / 12 * M' j *
        gridStep (a' j) (b' j) (K' j) ^ 2
      have hle_int : |∫ t in Set.Icc (a 0) (b 0),
          (trapezoidRuleND a' b' K' (fun x' ↦ h (Fin.cons t x')) -
            ∫ x' in hyperrect a' b', h (Fin.cons t x'))| ≤
          ∫ _t in Set.Icc (a 0) (b 0), C := by
        calc
          |∫ t in Set.Icc (a 0) (b 0),
              (trapezoidRuleND a' b' K' (fun x' ↦ h (Fin.cons t x')) -
                ∫ x' in hyperrect a' b', h (Fin.cons t x'))|
              ≤ ∫ t in Set.Icc (a 0) (b 0),
                |trapezoidRuleND a' b' K' (fun x' ↦ h (Fin.cons t x')) -
                  ∫ x' in hyperrect a' b', h (Fin.cons t x')| := by
                simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
                  (f := fun t ↦ trapezoidRuleND a' b' K' (fun x' ↦ h (Fin.cons t x')) -
                    ∫ x' in hyperrect a' b', h (Fin.cons t x'))
          _ ≤ ∫ _t in Set.Icc (a 0) (b 0), C := by
                refine setIntegral_mono_on (hint_mid.sub hint_int).abs
                  (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hslice_ih
      refine hle_int.trans_eq ?_
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (hab 0)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hyperrectVolume_succ a b]
      change (b 0 - a 0) * (hyperrectVolume a' b' / 12 * M j.succ *
        gridStep (a j.succ) (b j.succ) (K j.succ) ^ 2) = _
      ring
    -- Combine Bound 1 and Bound 2
    rw [Fin.sum_univ_succ]
    calc
      |trapezoidRuleND a b K h - ∫ x in hyperrect a b, h x|
          = |(trapezoidRuleND a b K h - mid) + (mid - ∫ x in hyperrect a b, h x)| := by ring_nf
      _ ≤ |trapezoidRuleND a b K h - mid| + |mid - ∫ x in hyperrect a b, h x| := abs_add_le _ _
      _ ≤ _ := add_le_add hbound1 hbound2

/-- Numerical integration constant
$C^{\mathrm{tr,ni}} = \sum_{j, j'=1}^d \frac{|V|}{3} M_{j,j'} (b_j - a_j)(b_{j'} - a_{j'})$
(Sec. II.C `main.tex:245-246`, Appendix C `main.tex:913`). -/
noncomputable def trapezoidNiConst {d : ℕ} (a b : Fin d → ℝ) (M : Fin d → Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, ∑ j' : Fin d,
    hyperrectVolume a b / 3 * M j j' * (b j - a j) * (b j' - a j')

/-- **Uniform-grid $d$-dimensional trapezoidal rule error bound** (Sec. II.C Eq. `eq:tr_bias`
`main.tex:244-246`, Appendix C `main.tex:909-913`): with $K_j = N \ge 2$ points per axis
($K = N^d$ total grid points),
$$\left| T_N(h) - \int_V h \right| \le \frac{C^{\mathrm{tr,ni}}}{K^{2/d}},$$
which holds strictly without any $\mathcal{O}(K^{-3/d})$ remainder term. -/
theorem trapezoidRuleND_error_le_uniform {d : ℕ} (hd : 0 < d) {a b : Fin d → ℝ}
    (hab : ∀ j, a j ≤ b j) {N : ℕ} (hN : 2 ≤ N)
    {h : (Fin d → ℝ) → ℝ} (hcont : ContinuousOn h (hyperrect a b))
    {M : Fin d → Fin d → ℝ} (hM_nonneg : ∀ j j', 0 ≤ M j j')
    (hc2 : ∀ j (x : Fin d → ℝ), x ∈ hyperrect a b →
      ContDiffOn ℝ 2 (fun t ↦ h (Function.update x j t)) (Set.Icc (a j) (b j)))
    (hM : ∀ j (x : Fin d → ℝ), x ∈ hyperrect a b → ∀ t,
      |iteratedDerivWithin 2 (fun s ↦ h (Function.update x j s)) (Set.Icc (a j) (b j)) t| ≤
        M j j) :
    |trapezoidRuleND a b (fun _ ↦ N) h - ∫ x in hyperrect a b, h x| ≤
      trapezoidNiConst a b M / (((N ^ d : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ))) := by
  have hbase := trapezoidRuleND_error_le hab (fun _ ↦ hN) hcont hc2 hM
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hrpow : (((N ^ d : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ))) = (N : ℝ) ^ 2 := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (N : ℝ) d, ← Real.rpow_mul hNpos.le]
    have hexp : (d : ℝ) * (2 / (d : ℝ)) = (2 : ℝ) := by field_simp [hd_ne]
    rw [hexp, Real.rpow_two]
  rw [hrpow]
  have hvol_nn : 0 ≤ hyperrectVolume a b := hyperrectVolume_nonneg hab
  calc
    |trapezoidRuleND a b (fun _ ↦ N) h - ∫ x in hyperrect a b, h x|
        ≤ ∑ j : Fin d, hyperrectVolume a b / 12 * M j j * gridStep (a j) (b j) N ^ 2 := hbase
    _ ≤ ∑ j : Fin d, hyperrectVolume a b / 3 * M j j * (b j - a j) * (b j - a j) / (N : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hstep := gridStep_le_two_mul_div (hab j) hN
          have hsq : gridStep (a j) (b j) N ^ 2 ≤ (2 * (b j - a j) / (N : ℝ)) ^ 2 :=
            sq_le_sq' (by linarith [gridStep_nonneg (hab j) N]) hstep
          have hcoeff : 0 ≤ hyperrectVolume a b / 12 * M j j := by
            have := hM_nonneg j j; positivity
          calc
            hyperrectVolume a b / 12 * M j j * gridStep (a j) (b j) N ^ 2
                ≤ hyperrectVolume a b / 12 * M j j * (2 * (b j - a j) / (N : ℝ)) ^ 2 :=
                  mul_le_mul_of_nonneg_left hsq hcoeff
            _ = hyperrectVolume a b / 3 * M j j * (b j - a j) * (b j - a j) / (N : ℝ) ^ 2 := by
                  ring
    _ = (∑ j : Fin d, hyperrectVolume a b / 3 * M j j * (b j - a j) * (b j - a j)) / (N : ℝ) ^ 2 :=
          (Finset.sum_div _ _ _).symm
    _ ≤ trapezoidNiConst a b M / (N : ℝ) ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
          unfold trapezoidNiConst
          refine Finset.sum_le_sum fun j _ ↦ ?_
          refine Finset.single_le_sum (f := fun j' ↦
            hyperrectVolume a b / 3 * M j j' * (b j - a j) * (b j' - a j')) (fun j' _ ↦ ?_)
            (Finset.mem_univ j)
          have h1 := hM_nonneg j j'
          have h2 := sub_nonneg.mpr (hab j)
          have h3 := sub_nonneg.mpr (hab j')
          positivity

/-! ### LCU-CPP Trapezoid Rule estimator, bias, variance, and MSE -/

/-- Product probability space over all grid points `k : ∀ j, Fin (K j)` for $M$ independent
Hadamard test outcomes at each grid point $\mathbf{t}_{\mathbf{k}}^{\mathrm{tr}}$
(`main.tex:220-222, 921-929`). -/
noncomputable def trapezoidMeasure {d : ℕ} (a b : Fin d → ℝ) (K : Fin d → ℕ) (M : ℕ)
    (g : (Fin d → ℝ) → ℝ) : Measure ((∀ j : Fin d, Fin (K j)) → Fin M → ℝ) :=
  Measure.pi fun k ↦ hadamardSampleMeasure M (g (trapezoidGridPoint a b K k))

/-- `trapezoidMeasure` is a probability measure. -/
instance instIsProbabilityMeasureTrapezoidMeasure {d : ℕ} (a b : Fin d → ℝ) (K : Fin d → ℕ)
    (M : ℕ) (g : (Fin d → ℝ) → ℝ) :
    IsProbabilityMeasure (trapezoidMeasure a b K M g) := by
  unfold trapezoidMeasure
  infer_instance

/-- The LCU-CPP Trapezoid Rule estimator
$\nu^{\mathrm{tr}} = (\prod_{j=1}^d \Delta_j) \sum_{\mathbf{k}} \omega_{\mathbf{k}}
f(\mathbf{t}_{\mathbf{k}}^{\mathrm{tr}}) \nu_{\mathbf{k}}^{\mathrm{tr}}$
(Sec. II.C `main.tex:222`, Appendix C `main.tex:921`). -/
noncomputable def trapezoidEstimator {d : ℕ} (a b : Fin d → ℝ) (K : Fin d → ℕ) (M : ℕ)
    (f : (Fin d → ℝ) → ℝ) (ω : (∀ j : Fin d, Fin (K j)) → Fin M → ℝ) : ℝ :=
  trapezoidStepProd a b K *
    ∑ k : (∀ j : Fin d, Fin (K j)),
      trapezoidWeight K k * f (trapezoidGridPoint a b K k) * sampleMean M (ω k)

/-- `trapezoidEstimator` belongs to `L^2(trapezoidMeasure a b K M g)`. -/
theorem memLp_trapezoidEstimator {d : ℕ} (a b : Fin d → ℝ) (K : Fin d → ℕ) (M : ℕ)
    (f g : (Fin d → ℝ) → ℝ) :
    MemLp (trapezoidEstimator a b K M f) 2 (trapezoidMeasure a b K M g) := by
  have hterm : ∀ k : (∀ j : Fin d, Fin (K j)),
      MemLp (fun ω : (∀ j : Fin d, Fin (K j)) → Fin M → ℝ ↦
        trapezoidWeight K k * f (trapezoidGridPoint a b K k) * sampleMean M (ω k)) 2
        (trapezoidMeasure a b K M g) := fun k ↦ by
    have hmp := MeasureTheory.measurePreserving_eval
      (fun k' : (∀ j : Fin d, Fin (K j)) ↦
        hadamardSampleMeasure M (g (trapezoidGridPoint a b K k'))) k
    exact ((memLp_sampleMean_hadamardSampleMeasure M _).comp_measurePreserving hmp).const_mul _
  have hsum := MeasureTheory.memLp_finsetSum (s := Finset.univ) fun k _ ↦ hterm k
  exact hsum.const_mul (trapezoidStepProd a b K)

/-- **Expectation of the LCU-CPP Trapezoid estimator** (Sec. II.C `main.tex:225`,
Appendix C `main.tex:938`): $\mathrm{Ex}[\nu^{\mathrm{tr}}] = T_{\mathbf{K}}(f \cdot g)$. -/
theorem trapezoidEstimator_expectation {d : ℕ} {a b : Fin d → ℝ} {K : Fin d → ℕ}
    {M : ℕ} (hM : M ≠ 0) (f : (Fin d → ℝ) → ℝ) {g : (Fin d → ℝ) → ℝ}
    (hg : ∀ k : (∀ j : Fin d, Fin (K j)), g (trapezoidGridPoint a b K k) ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ ω, trapezoidEstimator a b K M f ω ∂trapezoidMeasure a b K M g =
      trapezoidRuleND a b K (fun t ↦ f t * g t) := by
  have hint_k : ∀ k ∈ (Finset.univ : Finset (∀ j : Fin d, Fin (K j))),
      Integrable (fun ω : (∀ j : Fin d, Fin (K j)) → Fin M → ℝ ↦
        trapezoidWeight K k * f (trapezoidGridPoint a b K k) * sampleMean M (ω k))
        (trapezoidMeasure a b K M g) := fun k _ ↦ by
    have hmp := MeasureTheory.measurePreserving_eval
      (fun k' ↦ hadamardSampleMeasure M (g (trapezoidGridPoint a b K k'))) k
    exact (((memLp_sampleMean_hadamardSampleMeasure M _).comp_measurePreserving hmp).const_mul
      _).integrable one_le_two
  have hcoord : ∀ k : (∀ j : Fin d, Fin (K j)),
      ∫ ω, sampleMean M (ω k) ∂trapezoidMeasure a b K M g =
        g (trapezoidGridPoint a b K k) := fun k ↦ by
    have hmp := MeasureTheory.measurePreserving_eval
      (fun k' ↦ hadamardSampleMeasure M (g (trapezoidGridPoint a b K k'))) k
    have hmap : Measure.map (fun ω : (∀ j : Fin d, Fin (K j)) → Fin M → ℝ ↦ ω k)
        (trapezoidMeasure a b K M g) =
        hadamardSampleMeasure M (g (trapezoidGridPoint a b K k)) := hmp.map_eq
    have him := MeasureTheory.integral_map (μ := trapezoidMeasure a b K M g)
      (φ := fun ω ↦ ω k) (f := sampleMean M)
      (measurable_pi_apply k).aemeasurable (measurable_sampleMean M).aestronglyMeasurable
    rw [hmap] at him
    exact him.symm.trans (hadamardSampleMean_expectation hM (hg k))
  unfold trapezoidEstimator trapezoidRuleND
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ hint_k]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MeasureTheory.integral_const_mul, hcoord k, mul_assoc]

/-- **Exact variance of the LCU-CPP Trapezoid estimator** (Appendix C, `main.tex:948-952`):
$\mathrm{Var}[\nu^{\mathrm{tr}}] = (\prod_{j=1}^d \Delta_j)^2 \sum_{\mathbf{k}}
\omega_{\mathbf{k}}^2 f(\mathbf{t}_{\mathbf{k}}^{\mathrm{tr}})^2
\frac{1 - g(\mathbf{t}_{\mathbf{k}}^{\mathrm{tr}})^2}{M}$. -/
theorem trapezoidEstimator_variance_eq {d : ℕ} {a b : Fin d → ℝ} {K : Fin d → ℕ}
    {M : ℕ} (hM : M ≠ 0) (f : (Fin d → ℝ) → ℝ) {g : (Fin d → ℝ) → ℝ}
    (hg : ∀ k : (∀ j : Fin d, Fin (K j)), g (trapezoidGridPoint a b K k) ∈ Set.Icc (-1 : ℝ) 1) :
    ProbabilityTheory.variance (trapezoidEstimator a b K M f) (trapezoidMeasure a b K M g) =
      trapezoidStepProd a b K ^ 2 *
        ∑ k : (∀ j : Fin d, Fin (K j)),
          trapezoidWeight K k ^ 2 * f (trapezoidGridPoint a b K k) ^ 2 *
            ((1 - g (trapezoidGridPoint a b K k) ^ 2) / (M : ℝ)) := by
  have hvar_sum :
      ProbabilityTheory.variance
          (fun ω : (∀ j : Fin d, Fin (K j)) → Fin M → ℝ ↦
            ∑ k, trapezoidWeight K k * f (trapezoidGridPoint a b K k) * sampleMean M (ω k))
          (trapezoidMeasure a b K M g) =
        ∑ k : (∀ j : Fin d, Fin (K j)),
          trapezoidWeight K k ^ 2 * f (trapezoidGridPoint a b K k) ^ 2 *
            ((1 - g (trapezoidGridPoint a b K k) ^ 2) / (M : ℝ)) := by
    have h := ProbabilityTheory.variance_sum_pi
      (μ := fun k : (∀ j : Fin d, Fin (K j)) ↦
        hadamardSampleMeasure M (g (trapezoidGridPoint a b K k)))
      (X := fun k (s : Fin M → ℝ) ↦
        trapezoidWeight K k * f (trapezoidGridPoint a b K k) * sampleMean M s)
      (fun k ↦ (memLp_sampleMean_hadamardSampleMeasure M _).const_mul _)
    have hfun : (∑ k : (∀ j : Fin d, Fin (K j)),
        fun ω : (∀ j : Fin d, Fin (K j)) → Fin M → ℝ ↦
          trapezoidWeight K k * f (trapezoidGridPoint a b K k) * sampleMean M (ω k)) =
        fun ω ↦ ∑ k, trapezoidWeight K k * f (trapezoidGridPoint a b K k) * sampleMean M (ω k) := by
      ext ω; simp
    rw [trapezoidMeasure, ← hfun, h]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ProbabilityTheory.variance_const_mul, hadamardSampleMean_variance hM (hg k), mul_pow]
  change ProbabilityTheory.variance
    (fun ω ↦ trapezoidStepProd a b K *
      ∑ k, trapezoidWeight K k * f (trapezoidGridPoint a b K k) * sampleMean M (ω k))
    (trapezoidMeasure a b K M g) = _
  rw [ProbabilityTheory.variance_const_mul, hvar_sum]

/-- The Hadamard-test variance constant $C^{\mathrm{tr,ht}} = 2^d |V| \int_V f(\mathbf{t})^2
(1 - g(\mathbf{t})^2)\, d\mathbf{t}$ (Sec. II.C Eq. `eq:tr_hd` `main.tex:238`, Appendix C
`main.tex:960`). -/
noncomputable def trapezoidHtConst {d : ℕ} (a b : Fin d → ℝ)
    (f g : (Fin d → ℝ) → ℝ) : ℝ :=
  (2 : ℝ) ^ d * hyperrectVolume a b *
    ∫ t in hyperrect a b, f t ^ 2 * (1 - g t ^ 2)

/-- **Uniform-grid Trapezoid Rule variance upper bound** (Sec. II.C Eq. `eq:tr_var`
`main.tex:237-239`, Appendix C `main.tex:960`): using
$\omega_{\mathbf{k}}^2 \le \omega_{\mathbf{k}}$,
$$\mathrm{Var}[\nu^{\mathrm{tr}}] \le
  \frac{C^{\mathrm{tr,ht}}}{M K} +
  \frac{2^d |V|\, C^{\mathrm{tr,ni}}(f^2(1-g^2))}{M K^{2/d + 1}},$$
where $K = N^d$ ($N \ge 2$). -/
theorem trapezoidEstimator_variance_le {d : ℕ} (hd : 0 < d) {a b : Fin d → ℝ}
    (hab : ∀ j, a j ≤ b j) {N M : ℕ} (hN : 2 ≤ N) (hM : M ≠ 0)
    {f g : (Fin d → ℝ) → ℝ}
    (hg : ∀ t ∈ hyperrect a b, g t ∈ Set.Icc (-1 : ℝ) 1)
    (hcont2 : ContinuousOn (fun t ↦ f t ^ 2 * (1 - g t ^ 2)) (hyperrect a b))
    {M₂ : Fin d → Fin d → ℝ} (hM₂_nonneg : ∀ j j', 0 ≤ M₂ j j')
    (hc2 : ∀ j (x : Fin d → ℝ), x ∈ hyperrect a b →
      ContDiffOn ℝ 2 (fun t ↦ f (Function.update x j t) ^ 2 *
        (1 - g (Function.update x j t) ^ 2)) (Set.Icc (a j) (b j)))
    (hM₂ : ∀ j (x : Fin d → ℝ), x ∈ hyperrect a b → ∀ t,
      |iteratedDerivWithin 2 (fun s ↦ f (Function.update x j s) ^ 2 *
        (1 - g (Function.update x j s) ^ 2)) (Set.Icc (a j) (b j)) t| ≤ M₂ j j) :
    ProbabilityTheory.variance (trapezoidEstimator a b (fun _ ↦ N) M f)
        (trapezoidMeasure a b (fun _ ↦ N) M g) ≤
      trapezoidHtConst a b f g / ((M : ℝ) * ((N ^ d : ℕ) : ℝ)) +
      ((2 : ℝ) ^ d * hyperrectVolume a b * trapezoidNiConst a b M₂) /
        ((M : ℝ) * ((N ^ d : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ) + 1)) := by
  let K : Fin d → ℕ := fun _ ↦ N
  have hK : ∀ j, 2 ≤ K j := fun _ ↦ hN
  have hg_grid : ∀ k, g (trapezoidGridPoint a b K k) ∈ Set.Icc (-1 : ℝ) 1 := fun k ↦
    hg _ (trapezoidGridPoint_mem_hyperrect hab hK k)
  rw [trapezoidEstimator_variance_eq hM f hg_grid]
  let h₂ : (Fin d → ℝ) → ℝ := fun t ↦ f t ^ 2 * (1 - g t ^ 2)
  have hh₂_nn : ∀ t ∈ hyperrect a b, 0 ≤ h₂ t := fun t ht ↦ by
    have hmem := hg t ht
    have h1 : 0 ≤ 1 - g t ^ 2 := by nlinarith [hmem.1, hmem.2]
    exact mul_nonneg (sq_nonneg _) h1
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
  have hstep_nn : 0 ≤ trapezoidStepProd a b K := trapezoidStepProd_nonneg hab K
  -- Step 1: Bound ∑ ω_k^2 h₂(t_k) ≤ ∑ ω_k h₂(t_k) since 0 ≤ ω_k ≤ 1 and h₂ ≥ 0
  have hstep1 : trapezoidStepProd a b K ^ 2 *
      ∑ k : (∀ j : Fin d, Fin (K j)),
        trapezoidWeight K k ^ 2 * f (trapezoidGridPoint a b K k) ^ 2 *
          ((1 - g (trapezoidGridPoint a b K k) ^ 2) / (M : ℝ)) ≤
      (trapezoidStepProd a b K / (M : ℝ)) * trapezoidRuleND a b K h₂ := by
    have hpull : trapezoidStepProd a b K ^ 2 *
        ∑ k : (∀ j : Fin d, Fin (K j)),
          trapezoidWeight K k ^ 2 * f (trapezoidGridPoint a b K k) ^ 2 *
            ((1 - g (trapezoidGridPoint a b K k) ^ 2) / (M : ℝ)) =
        (trapezoidStepProd a b K / (M : ℝ)) *
          (trapezoidStepProd a b K * ∑ k, trapezoidWeight K k ^ 2 *
            h₂ (trapezoidGridPoint a b K k)) := by
      have hterm : ∀ k : (∀ j : Fin d, Fin (K j)),
          trapezoidWeight K k ^ 2 * f (trapezoidGridPoint a b K k) ^ 2 *
              ((1 - g (trapezoidGridPoint a b K k) ^ 2) / (M : ℝ)) =
            (trapezoidWeight K k ^ 2 * h₂ (trapezoidGridPoint a b K k)) / (M : ℝ) := fun k ↦ by
        simp only [h₂]; ring
      simp_rw [hterm, ← Finset.sum_div]
      ring
    rw [hpull]
    have hcoeff : 0 ≤ trapezoidStepProd a b K / (M : ℝ) := div_nonneg hstep_nn hMpos.le
    refine mul_le_mul_of_nonneg_left ?_ hcoeff
    unfold trapezoidRuleND
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) hstep_nn
    have hpt_mem := trapezoidGridPoint_mem_hyperrect hab hK k
    exact mul_le_mul_of_nonneg_right (trapezoidWeight_sq_le K k) (hh₂_nn _ hpt_mem)
  -- Step 2: Bound T_N(h₂) ≤ ∫_V h₂ + C_ni(M₂) / K^{2/d}
  have herr := trapezoidRuleND_error_le_uniform hd hab hN hcont2 hM₂_nonneg hc2 hM₂
  have hT_le : trapezoidRuleND a b K h₂ ≤
      (∫ t in hyperrect a b, h₂ t) +
        trapezoidNiConst a b M₂ / (((N ^ d : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ))) := by
    linarith [(abs_le.mp herr).2]
  -- Step 3: Bound step product ≤ 2^d |V| / N^d
  have hsp_le := trapezoidStepProd_uniform_le hab hN
  have hint_nn : 0 ≤ ∫ t in hyperrect a b, h₂ t :=
    setIntegral_nonneg (measurableSet_hyperrect a b) hh₂_nn
  have hC2_nn : 0 ≤ trapezoidNiConst a b M₂ := by
    unfold trapezoidNiConst
    refine Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun j' _ ↦ ?_
    have h1 := hyperrectVolume_nonneg hab
    have h2 := hM₂_nonneg j j'
    have h3 := sub_nonneg.mpr (hab j)
    have h4 := sub_nonneg.mpr (hab j')
    positivity
  have hKpos : (0 : ℝ) < ((N ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (by omega) d)
  have hTrhs_nn : 0 ≤ (∫ t in hyperrect a b, h₂ t) +
      trapezoidNiConst a b M₂ / (((N ^ d : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ))) := by
    positivity
  have hstep2 : (trapezoidStepProd a b K / (M : ℝ)) * trapezoidRuleND a b K h₂ ≤
      ((2 : ℝ) ^ d * hyperrectVolume a b / ((N ^ d : ℕ) : ℝ) / (M : ℝ)) *
        ((∫ t in hyperrect a b, h₂ t) +
          trapezoidNiConst a b M₂ / (((N ^ d : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ)))) := by
    have hA : trapezoidStepProd a b K / (M : ℝ) ≤
        (2 : ℝ) ^ d * hyperrectVolume a b / ((N ^ d : ℕ) : ℝ) / (M : ℝ) :=
      div_le_div_of_nonneg_right hsp_le hMpos.le
    calc
      (trapezoidStepProd a b K / (M : ℝ)) * trapezoidRuleND a b K h₂
          ≤ (trapezoidStepProd a b K / (M : ℝ)) *
            ((∫ t in hyperrect a b, h₂ t) +
              trapezoidNiConst a b M₂ / (((N ^ d : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ)))) :=
            mul_le_mul_of_nonneg_left hT_le (div_nonneg hstep_nn hMpos.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right hA hTrhs_nn
  refine (hstep1.trans hstep2).trans_eq ?_
  have hrpow_add :
      (((N ^ d : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ) + 1)) =
        (((N ^ d : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ))) * ((N ^ d : ℕ) : ℝ) := by
    rw [Real.rpow_add hKpos, Real.rpow_one]
  rw [hrpow_add, trapezoidHtConst]
  dsimp only [h₂]
  have hrpow_ne : (((N ^ d : ℕ) : ℝ) ^ ((2 : ℝ) / (d : ℝ))) ≠ 0 :=
    (Real.rpow_pos_of_pos hKpos _).ne'
  field_simp [hMpos.ne', hKpos.ne', hrpow_ne]

/-- **Trapezoid Rule MSE decomposition** (Sec. II.C Eq. `eq:mse_tr` `main.tex:232`,
Appendix C `main.tex:965`):
$\mathrm{MSE}^{\mathrm{tr}} = \mathrm{Var}[\nu^{\mathrm{tr}}] +
(T_{\mathbf{K}}(f \cdot g) - c)^2$. -/
theorem trapezoidEstimator_mse {d : ℕ} {a b : Fin d → ℝ} {K : Fin d → ℕ}
    {M : ℕ} (hM : M ≠ 0) (f : (Fin d → ℝ) → ℝ) {g : (Fin d → ℝ) → ℝ}
    (hg : ∀ k : (∀ j : Fin d, Fin (K j)), g (trapezoidGridPoint a b K k) ∈ Set.Icc (-1 : ℝ) 1)
    (c : ℝ) :
    ∫ ω, (trapezoidEstimator a b K M f ω - c) ^ 2 ∂trapezoidMeasure a b K M g =
      ProbabilityTheory.variance (trapezoidEstimator a b K M f) (trapezoidMeasure a b K M g) +
        (trapezoidRuleND a b K (fun t ↦ f t * g t) - c) ^ 2 := by
  rw [mse_eq_variance_add_bias_sq (memLp_trapezoidEstimator a b K M f g) c,
    trapezoidEstimator_expectation hM f hg]

/-! ### Formalization Note: boundary-weight discrepancy in Appendix C Eq. (956) -/

/-- **Counterexample to the $\mathcal{O}(\Delta / (M K^{2/d}))$ equality in Appendix C Eq. (956)**
(`main.tex:956`): for $d = 1$, $V = [0, 1]$, uniform density $f \equiv 1$, $g \equiv 0$, and
$M = 1$, the exact variance of $\nu^{\mathrm{tr}}$ with $K \ge 2$ grid points
($\Delta = 1 / (K - 1)$) satisfies
$$\mathrm{Var}[\nu^{\mathrm{tr}}] - \Delta \int_0^1 f(t)^2 (1 - g(t)^2)\, dt
  = -\frac{\Delta}{2(K - 1)},$$
whose magnitude is $\Theta(\Delta / K)$ rather than $\mathcal{O}(\Delta / K^2)$ because
$\omega_k^2 = 1/4 < 1/2 = \omega_k$ at the two boundary endpoints. Since this boundary
discrepancy is negative, the upper bound in Eqs. (237) and (960) remains unconditionally true. -/
theorem trapezoidVariance_boundary_discrepancy_counterexample {K : ℕ} (hK : 2 ≤ K) :
    let a : Fin 1 → ℝ := fun _ ↦ 0
    let b : Fin 1 → ℝ := fun _ ↦ 1
    let f : (Fin 1 → ℝ) → ℝ := fun _ ↦ 1
    let g : (Fin 1 → ℝ) → ℝ := fun _ ↦ 0
    ProbabilityTheory.variance (trapezoidEstimator a b (fun _ ↦ K) 1 f)
        (trapezoidMeasure a b (fun _ ↦ K) 1 g) -
      gridStep 0 1 K * ∫ t in hyperrect a b, f t ^ 2 * (1 - g t ^ 2) =
      -(gridStep 0 1 K / (2 * ((K - 1 : ℕ) : ℝ))) := by
  intro a b f g
  have hg : ∀ k : (∀ _j : Fin 1, Fin K), g (trapezoidGridPoint a b (fun _ ↦ K) k) ∈
      Set.Icc (-1 : ℝ) 1 := fun _ ↦ by simp [g]
  rw [trapezoidEstimator_variance_eq one_ne_zero f hg]
  have hvol : ∫ t in hyperrect a b, f t ^ 2 * (1 - g t ^ 2) = 1 := by
    simp only [f, g, one_pow, zero_pow two_ne_zero, sub_zero, mul_one,
      MeasureTheory.setIntegral_const, smul_eq_mul]
    rw [volume_real_hyperrect (fun _ : Fin 1 ↦ zero_le_one), hyperrectVolume_eq_prod]
    simp
  rw [hvol, mul_one]
  have hsum_sq : ∑ k : Fin K, trapezoidWeight1D K k ^ 2 = ((K - 1 : ℕ) : ℝ) - 1 / 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, K = m + 2 := ⟨K - 2, by omega⟩
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [trapezoidWeight1D, Fin.val_zero, true_or, ↓reduceIte, Fin.val_last,
      Fin.val_succ, Fin.val_castSucc]
    have hmid : ∑ i : Fin m,
        (if i.1 + 1 = 0 ∨ i.1 + 1 + 1 = m + 2 then (1 / 2 : ℝ) else 1) ^ 2 = (m : ℝ) := by
      calc
        ∑ i : Fin m, (if i.1 + 1 = 0 ∨ i.1 + 1 + 1 = m + 2 then (1 / 2 : ℝ) else 1) ^ 2
            = ∑ _i : Fin m, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hne : i.1 ≠ m := Nat.ne_of_lt i.2
              simp [hne]
        _ = (m : ℝ) := by simp
    rw [hmid]
    simp only [or_true, ↓reduceIte]
    have hsub : m + 2 - 1 = m + 1 := by omega
    rw [hsub]
    push_cast
    ring
  have hsum_pi : ∑ k : (∀ _j : Fin 1, Fin K), trapezoidWeight (fun _ ↦ K) k ^ 2 =
      ((K - 1 : ℕ) : ℝ) - 1 / 2 := by
    let e : Fin K ≃ (∀ _j : Fin 1, Fin K) :=
      { toFun := fun k _ ↦ k
        invFun := fun f ↦ f 0
        left_inv := fun _ ↦ rfl
        right_inv := fun f ↦ by ext j; fin_cases j; rfl }
    rw [← e.sum_comp]
    simpa [e, trapezoidWeight] using hsum_sq
  have hsp : trapezoidStepProd a b (fun _ ↦ K) = gridStep 0 1 K := by
    simp [trapezoidStepProd, a, b]
  simp only [f, g, one_pow, zero_pow two_ne_zero, sub_zero, Nat.cast_one, div_one, mul_one,
    hsp, hsum_pi]
  rw [gridStep]
  have hK1 : ((K - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hK1]
  ring

end Papers.arxiv_2509_14451
