module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He Liu, Xiongbo Zheng, Xiaole Li, Mingze
   Ji, "A Family of Block-Centered Schemes for Contaminant Transport Equations with Adsorption
   via Integral Method with Variational Limit", arXiv:2507.06551,
   https://arxiv.org/abs/2507.06551. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ImplicitGronwall
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2507_06551.Defs
public import Papers.arxiv_2507_06551.DirichletAndExamples
public import Papers.arxiv_2507_06551.DiscreteOperators
public import Papers.arxiv_2507_06551.VariationalLimit

import Mathlib.Algebra.Field.Periodic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Repaired Uniform-in-`h` Periodic Stability and Convergence Analysis

Formalization of Sections 4.2–4.3 of `arXiv:2507.06551`:

* **Periodic grid bridges & Gronwall helpers**: exact correspondences between discrete circulant
  operators on `ZMod J` (`avgOp`, `nodeDiffOp`, `stagDiffNodeToCellOp`, `stagDiffCellToNodeOp`)
  and continuous operators (`contAvgOp`, `contNodeDiffOp`, `contStagDiffOp`), discrete summation
  by parts `\eqref{eq-inequality}`, and the exponential bound `inv_one_sub_pow_le_exp`.
* **Theorem 4.2**: mesh-independent uniform-in-`h` $L^2$ Lax stability for
  $m^2 < 7/2$, repairing the paper's `O(h^{-2})` bound via the discrete Fourier comparison
  `gridNormSq_nodeDiffOp_mul_le`.
* **Theorem 4.3 (`Manuscript.tex:1051-1129`)**: quantitative truncation error estimates
  `R^1 = O(h^s + Δt)` and `R^2 = O(h^s)` for $s \in \{4, 6, 8\}$, unified Gronwall convergence
  avoiding both `1/h^2` and `1/Δt`, and specializations to `HOS1`–`HOS4`.
* **Intended-domain joint non-vacuity**: admissibility of `HOS1`–`HOS4` and concrete non-degenerate
  witnesses on Example 1 (`ex1U`, `ex1D`, `ex1Phi`).
-/

public section

namespace Papers.arxiv_2507_06551

open scoped BigOperators

/-! ### 1. Periodic Grid Bridges, Grid Inequalities, and Exponential Gronwall Bound -/

section GridBridgesAndHelpers

private lemma zmod_shift_val_eq {J : ℕ} [NeZero J] (i : ZMod J) (s : ℤ) :
    ∃ q : ℤ, ((i + (s : ZMod J)).val : ℝ) = (i.val : ℝ) + (s : ℝ) + (J : ℝ) * (q : ℝ) := by
  have hdvd : (J : ℤ) ∣ ((i + (s : ZMod J)).val : ℤ) - ((i.val : ℤ) + s) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; simp
  rcases hdvd with ⟨q, hq⟩
  exact ⟨q, by
    exact_mod_cast (show ((i + (s : ZMod J)).val : ℤ) = (i.val : ℤ) + s + J * q by linarith)⟩

private lemma gridNode_shift_periodic {J : ℕ} [NeZero J] {xR h : ℝ} (hh : h = xR / J)
    {v : ℝ → ℝ} (hv : Function.Periodic v xR) (i : ZMod J) (s : ℤ) :
    v (gridNode xR J (i + (s : ZMod J)).val) = v (gridNode xR J i.val + (s : ℝ) * h) := by
  obtain ⟨q, hq⟩ := zmod_shift_val_eq i s
  have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne J)
  have hnode :
      gridNode xR J (i + (s : ZMod J)).val = gridNode xR J i.val + (s : ℝ) * h + q • xR := by
    rw [gridNode_apply, gridNode_apply, hh, hq, zsmul_eq_mul]; field_simp
  rw [hnode, hv.zsmul q]

private lemma gridCenter_shift_periodic {J : ℕ} [NeZero J] {xR h : ℝ} (hh : h = xR / J)
    {v : ℝ → ℝ} (hv : Function.Periodic v xR) (i : ZMod J) (s : ℤ) :
    v (gridCenter xR J (i + (s : ZMod J)).val) = v (gridCenter xR J i.val + (s : ℝ) * h) := by
  obtain ⟨q, hq⟩ := zmod_shift_val_eq i s
  have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne J)
  have hctr :
      gridCenter xR J (i + (s : ZMod J)).val = gridCenter xR J i.val + (s : ℝ) * h + q • xR := by
    rw [gridCenter_apply, gridCenter_apply, hh, hq, zsmul_eq_mul]; field_simp; ring
  rw [hctr, hv.zsmul q]

private lemma gridNode_eq_gridCenter_sub {xR h : ℝ} {J : ℕ} (hh : h = xR / J) (k : ℕ) :
    gridNode xR J k = gridCenter xR J k - h / 2 := by
  rw [gridNode_apply, gridCenter_apply, hh]; ring

private lemma gridCenter_eq_gridNode_add {xR h : ℝ} {J : ℕ} (hh : h = xR / J) (k : ℕ) :
    gridCenter xR J k = gridNode xR J k + h / 2 := by
  rw [gridNode_apply, gridCenter_apply, hh]; ring

/-- On `ZMod J`, `avgOp` on node samples of an `xR`-periodic function agrees with `contAvgOp`. -/
theorem avgOp_gridNode_eq_contAvgOp (J : ℕ) [NeZero J] (m a2 : ℝ) {xR h : ℝ}
    (hh : h = xR / J) {v : ℝ → ℝ} (hv : Function.Periodic v xR) (i : ZMod J) :
    avgOp J m a2 (fun j ↦ v (gridNode xR J j.val)) i =
      contAvgOp m a2 v h (gridNode xR J i.val) := by
  rw [avgOp_apply, contAvgOp_apply]
  have hm2 := gridNode_shift_periodic hh hv i (-2); have hm1 := gridNode_shift_periodic hh hv i (-1)
  have hp1 := gridNode_shift_periodic hh hv i 1; have hp2 := gridNode_shift_periodic hh hv i 2
  simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_one, neg_mul, one_mul, ← sub_eq_add_neg]
    at hm2 hm1 hp1 hp2
  rw [hm2, hm1, hp1, hp2]

/-- On `ZMod J`, `avgOp` on cell-center samples of an `xR`-periodic function agrees with
`contAvgOp`. -/
theorem avgOp_gridCenter_eq_contAvgOp (J : ℕ) [NeZero J] (m a2 : ℝ) {xR h : ℝ}
    (hh : h = xR / J) {v : ℝ → ℝ} (hv : Function.Periodic v xR) (i : ZMod J) :
    avgOp J m a2 (fun j ↦ v (gridCenter xR J j.val)) i =
      contAvgOp m a2 v h (gridCenter xR J i.val) := by
  rw [avgOp_apply, contAvgOp_apply]
  have hm2 := gridCenter_shift_periodic hh hv i (-2)
  have hm1 := gridCenter_shift_periodic hh hv i (-1)
  have hp1 := gridCenter_shift_periodic hh hv i 1
  have hp2 := gridCenter_shift_periodic hh hv i 2
  simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_one, neg_mul, one_mul, ← sub_eq_add_neg]
    at hm2 hm1 hp1 hp2
  rw [hm2, hm1, hp1, hp2]

/-- On `ZMod J`, `nodeDiffOp` on node samples of an `xR`-periodic function agrees with
`contNodeDiffOp`. -/
theorem nodeDiffOp_gridNode_eq_contNodeDiffOp (J : ℕ) [NeZero J] (m : ℝ) {xR h : ℝ}
    (hh : h = xR / J) {w : ℝ → ℝ} (hw : Function.Periodic w xR) (i : ZMod J) :
    nodeDiffOp J m h (fun j ↦ w (gridNode xR J j.val)) i =
      contNodeDiffOp m w h (gridNode xR J i.val) := by
  rw [nodeDiffOp_apply, contNodeDiffOp_apply]
  have hm2 := gridNode_shift_periodic hh hw i (-2); have hm1 := gridNode_shift_periodic hh hw i (-1)
  have hp1 := gridNode_shift_periodic hh hw i 1; have hp2 := gridNode_shift_periodic hh hw i 2
  simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_one, neg_mul, one_mul, ← sub_eq_add_neg]
    at hm2 hm1 hp1 hp2
  rw [hm2, hm1, hp1, hp2]

/-- On `ZMod J`, `stagDiffNodeToCellOp` on node samples of an `xR`-periodic function agrees with
`contStagDiffOp` at the cell center `gridCenter xR J i.val`. -/
theorem stagDiffNodeToCellOp_gridNode_eq_contStagDiffOp (J : ℕ) [NeZero J] (m : ℝ) {xR h : ℝ}
    (hh : h = xR / J) {w : ℝ → ℝ} (hw : Function.Periodic w xR) (i : ZMod J) :
    stagDiffNodeToCellOp J m h (fun j ↦ w (gridNode xR J j.val)) i =
      contStagDiffOp m w h (gridCenter xR J i.val) := by
  rw [stagDiffNodeToCellOp_apply, contStagDiffOp_apply]
  have hp2 := gridNode_shift_periodic hh hw i 2; have hp1 := gridNode_shift_periodic hh hw i 1
  have hm1 := gridNode_shift_periodic hh hw i (-1)
  simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_one] at hp2 hp1 hm1
  rw [← sub_eq_add_neg] at hm1
  rw [hp2, hp1, hm1, gridNode_eq_gridCenter_sub hh i.val,
    show gridCenter xR J i.val - h / 2 + 2 * h = gridCenter xR J i.val + 3 * h / 2 by ring,
    show gridCenter xR J i.val - h / 2 + 1 * h = gridCenter xR J i.val + h / 2 by ring,
    show gridCenter xR J i.val - h / 2 + -1 * h = gridCenter xR J i.val - 3 * h / 2 by ring]

/-- On `ZMod J`, `stagDiffCellToNodeOp` on cell-center samples of an `xR`-periodic function agrees
with `contStagDiffOp` at the grid node `gridNode xR J i.val`. -/
theorem stagDiffCellToNodeOp_gridCenter_eq_contStagDiffOp (J : ℕ) [NeZero J] (m : ℝ) {xR h : ℝ}
    (hh : h = xR / J) {w : ℝ → ℝ} (hw : Function.Periodic w xR) (i : ZMod J) :
    stagDiffCellToNodeOp J m h (fun j ↦ w (gridCenter xR J j.val)) i =
      contStagDiffOp m w h (gridNode xR J i.val) := by
  rw [stagDiffCellToNodeOp_apply, contStagDiffOp_apply]
  have hp1 := gridCenter_shift_periodic hh hw i 1
  have hm1 := gridCenter_shift_periodic hh hw i (-1)
  have hm2 := gridCenter_shift_periodic hh hw i (-2)
  simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_one] at hp1 hm1 hm2
  rw [← sub_eq_add_neg] at hm1 hm2
  rw [hp1, hm1, hm2, gridCenter_eq_gridNode_add hh i.val,
    show gridNode xR J i.val + h / 2 + 1 * h = gridNode xR J i.val + 3 * h / 2 by ring,
    show gridNode xR J i.val + h / 2 + -1 * h = gridNode xR J i.val - h / 2 by ring,
    show gridNode xR J i.val + h / 2 + -2 * h = gridNode xR J i.val - 3 * h / 2 by ring]

/-- Discrete $L^2$ bound from a uniform pointwise bound on $[0, x_R)$. -/
theorem gridNormSq_le_xR_mul_sq (J : ℕ) [NeZero J] {xR h B : ℝ}
    (hxR : 0 ≤ xR) (hh : h = xR / J) {v : ZMod J → ℝ} (hv : ∀ i : ZMod J, |v i| ≤ B) :
    gridNormSq h v ≤ xR * B ^ 2 := by
  have hh0 : 0 ≤ h := by rw [hh]; exact div_nonneg hxR (Nat.cast_nonneg J)
  have hsum : ∑ i : ZMod J, (v i) ^ 2 ≤ (J : ℝ) * B ^ 2 := by
    calc ∑ i : ZMod J, (v i) ^ 2
        ≤ ∑ _i : ZMod J, B ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [← sq_abs (v i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
      _ = (J : ℝ) * B ^ 2 := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne J)
  rw [gridNormSq_eq_sum_sq]
  exact (mul_le_mul_of_nonneg_left hsum hh0).trans_eq (by rw [hh]; field_simp)

/-- Exponential upper bound for the constant-rate implicit Gronwall factor:
$((1 - \Delta t\, M)^{-1})^N \le \exp(2 M T)$ whenever $0 \le \Delta t M \le 1/2$ and
$N \Delta t \le T$. -/
private lemma inv_one_sub_pow_le_exp {dt M T : ℝ} {N : ℕ}
    (hdt : 0 ≤ dt) (hM : 0 ≤ M) (hdtM : dt * M ≤ 1 / 2) (hN : (N : ℝ) * dt ≤ T) :
    ((1 - dt * M)⁻¹) ^ N ≤ Real.exp (2 * M * T) := by
  set x := dt * M
  have hx0 : 0 ≤ x := mul_nonneg hdt hM
  have h1mx : 0 < 1 - x := by linarith
  have hinv_le : (1 - x)⁻¹ ≤ 1 + 2 * x + 2 * x ^ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ h1mx]; nlinarith [sq_nonneg x]
  have hexp2 : 1 + 2 * x + 2 * x ^ 2 ≤ Real.exp (2 * x) := by
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * x by linarith) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    linarith
  have hpow := pow_le_pow_left₀ (inv_nonneg.mpr h1mx.le) (hinv_le.trans hexp2) N
  rw [← Real.exp_nat_mul] at hpow
  exact hpow.trans (Real.exp_le_exp.mpr (by
    rw [show (N : ℝ) * (2 * x) = 2 * M * ((N : ℝ) * dt) by dsimp only [x]; ring]
    exact mul_le_mul_of_nonneg_left hN (by linarith)))

private lemma gridInner_div_left_eq_div_right {J : ℕ} [NeZero J] (h : ℝ)
    (D x y : ZMod J → ℝ) :
    gridInner h (fun i ↦ x i / D i) y = gridInner h x (fun i ↦ y i / D i) := by
  simp only [gridInner_apply]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Algebraic identity `\eqref{eq-inequality}` for weighted partial sums under `gridInner`. -/
theorem two_sum_gridInner_div_sum (J : ℕ) [NeZero J] (h : ℝ) (D : ZMod J → ℝ)
    (a : ℕ → ZMod J → ℝ) (N : ℕ) :
    2 * ∑ n ∈ Finset.range N,
        gridInner h (fun i ↦ a n i / D i) (∑ k ∈ Finset.range (n + 1), a k) =
      gridInner h (∑ n ∈ Finset.range N, a n)
          (fun i ↦ (∑ n ∈ Finset.range N, a n i) / D i) +
        ∑ n ∈ Finset.range N, gridInner h (a n) (fun i ↦ a n i / D i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    set S := ∑ n ∈ Finset.range N, a n
    have hS : ∀ i : ZMod J, (∑ n ∈ Finset.range N, a n i) = S i := fun i ↦ by
      simp [S, Finset.sum_apply]
    have hS1 : (fun i ↦ (∑ n ∈ Finset.range (N + 1), a n i) / D i) =
        (fun i ↦ S i / D i) + (fun i ↦ a N i / D i) := by
      ext i; simp only [Finset.sum_range_succ, Pi.add_apply, hS, add_div]
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ a N, hS1,
      Finset.sum_range_succ (f := fun n ↦ gridInner h (a n) (fun i ↦ a n i / D i)),
      gridInner_add_left, gridInner_add_right, gridInner_add_right, gridInner_add_right,
      gridInner_div_left_eq_div_right h D (a N) S, gridInner_div_left_eq_div_right h D (a N) (a N),
      gridInner_symm h S (fun i ↦ a N i / D i), ← gridInner_div_left_eq_div_right h D (a N) S]
    simp only [hS]; ring

private lemma gridInner_neg_left {J : ℕ} [NeZero J] (h : ℝ) (X Y : ZMod J → ℝ) :
    gridInner h (-X) Y = -gridInner h X Y := by
  simp only [gridInner_apply, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg]

private lemma gridInner_neg_right {J : ℕ} [NeZero J] (h : ℝ) (X Y : ZMod J → ℝ) :
    gridInner h X (-Y) = -gridInner h X Y := by
  rw [gridInner_symm, gridInner_neg_left, gridInner_symm]

private lemma gridInner_abs_le_young {J : ℕ} [NeZero J] {h eps : ℝ} (hh : 0 ≤ h)
    (heps : 0 < eps) (X Y : ZMod J → ℝ) :
    |gridInner h X Y| ≤ eps * gridNormSq h X + (1 / (4 * eps)) * gridNormSq h Y := by
  have hsum : |∑ i : ZMod J, X i * Y i| ≤
      eps * ∑ i : ZMod J, (X i) ^ 2 + (1 / (4 * eps)) * ∑ i : ZMod J, (Y i) ^ 2 := by
    have hpt : ∀ i : ZMod J, |X i * Y i| ≤ eps * (X i) ^ 2 + (1 / (4 * eps)) * (Y i) ^ 2 :=
      fun i ↦ by
        have hdiff :
            0 ≤ 4 * eps * (eps * (X i) ^ 2 + (1 / (4 * eps)) * (Y i) ^ 2 - |X i| * |Y i|) := by
          calc 0 ≤ (2 * eps * |X i| - |Y i|) ^ 2 := sq_nonneg _
            _ = _ := by simp only [sub_sq, mul_pow, sq_abs]; field_simp [heps.ne']; ring
        rw [abs_mul]; linarith [nonneg_of_mul_nonneg_right hdiff (by linarith : 0 < 4 * eps)]
    calc |∑ i : ZMod J, X i * Y i|
        ≤ ∑ i : ZMod J, |X i * Y i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ZMod J, (eps * (X i) ^ 2 + (1 / (4 * eps)) * (Y i) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hpt i
      _ = eps * ∑ i : ZMod J, (X i) ^ 2 + (1 / (4 * eps)) * ∑ i : ZMod J, (Y i) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [gridInner_apply, abs_mul, abs_of_nonneg hh, gridNormSq_eq_sum_sq, gridNormSq_eq_sum_sq]
  linarith [mul_le_mul_of_nonneg_left hsum hh]

private lemma gridNormSq_sum_le {J : ℕ} [NeZero J] {h : ℝ} (hh : 0 ≤ h)
    (v : ℕ → ZMod J → ℝ) (n : ℕ) :
    gridNormSq h (∑ k ∈ Finset.range n, v k) ≤
      (n : ℝ) * ∑ k ∈ Finset.range n, gridNormSq h (v k) := by
  have hsum : ∑ i : ZMod J, (∑ k ∈ Finset.range n, v k i) ^ 2 ≤
      (n : ℝ) * ∑ k ∈ Finset.range n, ∑ i : ZMod J, (v k i) ^ 2 := by
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (by rw [← Finset.mul_sum, Finset.sum_comm])
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ ↦ (1 : ℝ)) (fun k ↦ v k i)
  have hmul := mul_le_mul_of_nonneg_left hsum hh
  simp_rw [gridNormSq_eq_sum_sq, Finset.sum_apply, ← Finset.mul_sum] at hmul ⊢
  linarith

private lemma gridNormSq_add_le {J : ℕ} [NeZero J] {h : ℝ} (hh : 0 ≤ h) (X Y : ZMod J → ℝ) :
    gridNormSq h (X + Y) ≤ 2 * gridNormSq h X + 2 * gridNormSq h Y := by
  have hsub := gridNormSq_nonneg hh (X - Y)
  rw [gridNormSq_sub] at hsub; rw [gridNormSq_add]; linarith

private lemma gridNormSq_neg {J : ℕ} [NeZero J] (h : ℝ) (X : ZMod J → ℝ) :
    gridNormSq h (-X) = gridNormSq h X := by
  simp only [gridNormSq_eq_sum_sq, Pi.neg_apply, neg_sq]

private lemma gridInner_monotone_sub_nonneg {J : ℕ} [NeZero J] {h : ℝ} (hh : 0 ≤ h)
    {φ : ℝ → ℝ} (hmono : Monotone φ) (A B : ZMod J → ℝ) :
    0 ≤ gridInner h (fun i ↦ φ (A i) - φ (B i)) (fun i ↦ A i - B i) := by
  rw [gridInner_apply]
  refine mul_nonneg hh (Finset.sum_nonneg fun i _ ↦ ?_)
  rcases le_total (A i) (B i) with hle | hle
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmono hle)) (sub_nonpos.mpr hle)
  · exact mul_nonneg (sub_nonneg.mpr (hmono hle)) (sub_nonneg.mpr hle)

private lemma gridInner_div_ge {J : ℕ} [NeZero J] {h Dmax : ℝ} (hh : 0 ≤ h)
    {D : ZMod J → ℝ} (hDpos : ∀ i : ZMod J, 0 < D i) (hDle : ∀ i : ZMod J, D i ≤ Dmax)
    (Z : ZMod J → ℝ) :
    (1 / Dmax) * gridNormSq h Z ≤ gridInner h Z (fun i ↦ Z i / D i) := by
  rw [gridNormSq_eq_sum_sq, gridInner_apply, mul_left_comm, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hh
  rw [show Z i * (Z i / D i) = (Z i) ^ 2 * (1 / D i) by ring, mul_comm (1 / Dmax)]
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (hDpos i) (hDle i)) (sq_nonneg _)

private lemma gridInner_div_le {J : ℕ} [NeZero J] {h Dmin : ℝ} (hh : 0 ≤ h) (hDmin : 0 < Dmin)
    {D : ZMod J → ℝ} (hDge : ∀ i : ZMod J, Dmin ≤ D i) (Z : ZMod J → ℝ) :
    gridInner h Z (fun i ↦ Z i / D i) ≤ (1 / Dmin) * gridNormSq h Z := by
  have hsum : ∑ i : ZMod J, Z i * (Z i / D i) ≤ (1 / Dmin) * ∑ i : ZMod J, (Z i) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [show Z i * (Z i / D i) = (Z i) ^ 2 * (1 / D i) by ring, mul_comm (1 / Dmin)]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hDmin (hDge i)) (sq_nonneg _)
  rw [gridInner_apply, gridNormSq_eq_sum_sq]; linarith [mul_le_mul_of_nonneg_left hsum hh]

private lemma gridNormSq_div_le {J : ℕ} [NeZero J] {h Dmin : ℝ} (hh : 0 ≤ h) (hDmin : 0 < Dmin)
    {D : ZMod J → ℝ} (hDge : ∀ i : ZMod J, Dmin ≤ D i) (Z : ZMod J → ℝ) :
    gridNormSq h (fun i ↦ Z i / D i) ≤ (1 / Dmin) ^ 2 * gridNormSq h Z := by
  have hsum : ∑ i : ZMod J, (Z i / D i) ^ 2 ≤ (1 / Dmin) ^ 2 * ∑ i : ZMod J, (Z i) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [div_pow, ← mul_one_div ((Z i) ^ 2), mul_comm ((1 / Dmin) ^ 2), one_div_pow]
    exact mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (sq_pos_of_pos hDmin) (pow_le_pow_left₀ hDmin.le (hDge i) 2))
      (sq_nonneg _)
  rw [gridNormSq_eq_sum_sq, gridNormSq_eq_sum_sq]; linarith [mul_le_mul_of_nonneg_left hsum hh]

/-- Under `(H4)`, $|c| \le |\psi(c)|$ for all $c \in \mathbb{R}$, hence
$\|C^0\|^2 \le \|\Psi^0\|^2$. -/
theorem gridNormSq_le_gridNormSq_psiFn (J : ℕ) [NeZero J] {h : ℝ} (hh : 0 ≤ h)
    {φ : ℝ → ℝ} (h4 : IsModelH4 φ) (C : ZMod J → ℝ) :
    gridNormSq h C ≤ gridNormSq h (fun i ↦ psiFn φ (C i)) := by
  have h4' := (isModelH4_iff φ).mp h4
  rw [gridNormSq_eq_sum_sq, gridNormSq_eq_sum_sq]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hh
  rcases lt_trichotomy (C i) 0 with hlt | heq | hgt
  · have hdiv := h4'.2.2.2 (C i) 0 hlt.ne
    rw [h4'.2.1, sub_zero, sub_zero, one_le_div_of_neg hlt] at hdiv; nlinarith
  · rw [heq, h4'.2.1]
  · have hdiv := h4'.2.2.2 (C i) 0 hgt.ne'
    rw [h4'.2.1, sub_zero, sub_zero, le_div_iff₀ hgt, one_mul] at hdiv; nlinarith

end GridBridgesAndHelpers

/-! ### 2. Theorem 4.2: Repaired Uniform-in-`h` Lax Stability -/

section StabilityTheorem

private lemma eq1_avgInv {J : ℕ} [NeZero J] {m a2 mStar a2Star h dt : ℝ}
    (hm : 0 < coercivityRadius m a2) (hmStar : 0 < coercivityRadius mStar a2Star)
    {φ : ℝ → ℝ} {u : ZMod J → ℝ} {f C Z : ℕ → ZMod J → ℝ} {n : ℕ}
    (heq : PeriodicSchemeEq1 m a2 mStar h dt (avgInvOp J mStar a2Star hmStar) φ
      (fun _ ↦ u) f C Z n) :
    timeDiff dt C n + timeDiff dt (fun k i ↦ φ (C k i)) n +
        avgInvOp J m a2 hm (stagDiffCellToNodeOp J m h (Z (n + 1))) =
      -(avgInvOp J mStar a2Star hmStar (nodeDiffOp J mStar h (fun i ↦ u i * C n i))) +
        f (n + 1) := by
  rw [periodicSchemeEq1_iff] at heq
  have hap := congrArg (avgInvOp J m a2 hm) heq
  simpa only [map_add, map_neg, avgInvOp_avgOp] using hap

private lemma eq2_avgInv {J : ℕ} [NeZero J] {m a2 h : ℝ}
    (hm : 0 < coercivityRadius m a2) {D C Z : ZMod J → ℝ}
    (heq : PeriodicSchemeEq2 m a2 h D C Z) :
    avgInvOp J m a2 hm (stagDiffNodeToCellOp J m h C) = -(fun i ↦ Z i / D i) := by
  rw [periodicSchemeEq2_iff] at heq
  have hap := congrArg (avgInvOp J m a2 hm) heq
  simp only [map_add, map_zero, avgInvOp_avgOp] at hap
  exact eq_neg_of_add_eq_zero_left hap

private lemma stagDiffNodeToCell_avgInv_timeDiff {J : ℕ} [NeZero J] {m a2 h dt : ℝ}
    (hm : 0 < coercivityRadius m a2) {D : ZMod J → ℝ} {C Z : ℕ → ZMod J → ℝ} {n : ℕ}
    (heq_n : PeriodicSchemeEq2 m a2 h D (C n) (Z n))
    (heq_n1 : PeriodicSchemeEq2 m a2 h D (C (n + 1)) (Z (n + 1))) :
    stagDiffNodeToCellOp J m h (avgInvOp J m a2 hm (timeDiff dt C n)) =
      -(timeDiff dt (fun k i ↦ Z k i / D i) n) := by
  have htd : timeDiff dt C n = dt⁻¹ • (C (n + 1) - C n) := by
    ext i; simp [timeDiff_apply, div_eq_inv_mul]
  rw [← avgInvOp_stagDiffNodeToCellOp_comm, htd, map_smul, map_sub, map_smul, map_sub,
    eq2_avgInv hm heq_n, eq2_avgInv hm heq_n1]
  ext i; simp only [Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, timeDiff_apply, smul_eq_mul,
    div_eq_inv_mul]; ring

/-- Step A of Theorem 4.2 (`\eqref{eq-sta-half}`): testing `\eqref{eq-dis1}` against
`avgInvOp (timeDiff dt C n)` and telescoping the flux term via `\eqref{eq-dis2}`. -/
theorem stability_step_A {J N : ℕ} [NeZero J] {m a2 mStar a2Star h dt Dmin Dmax : ℝ}
    (hm : 0 < coercivityRadius m a2) (hmStar : 0 < coercivityRadius mStar a2Star)
    (hh : 0 < h) (hdt : 0 < dt) (hDmin : 0 < Dmin)
    {φ : ℝ → ℝ} (h4 : IsModelH4 φ)
    {u D : ZMod J → ℝ} (hD : ∀ i : ZMod J, Dmin ≤ D i ∧ D i ≤ Dmax)
    {f C Z : ℕ → ZMod J → ℝ}
    (hsol : IsPeriodicSchemeSolution m a2 mStar h dt (avgInvOp J mStar a2Star hmStar) φ
      u D f C Z N)
    (k : ℕ) (hk : k ≤ N) :
    (1 / 2) * ∑ n ∈ Finset.range k, dt * gridNormSq h (timeDiff dt C n) +
        (1 / (2 * Dmax)) * gridNormSq h (Z k) ≤
      (1 / (2 * Dmin)) * gridNormSq h (Z 0) +
        (coercivityRadius mStar a2Star)⁻¹ ^ 2 *
          ∑ n ∈ Finset.range k, dt *
            gridNormSq h (nodeDiffOp J mStar h (fun i ↦ u i * C n i)) +
        ∑ n ∈ Finset.range k, dt * gridNormSq h (f (n + 1)) := by
  rw [isPeriodicSchemeSolution_iff] at hsol
  let E : ℕ → ℝ := fun n ↦ gridInner h (Z n) (fun i ↦ Z n i / D i)
  have hstep : ∀ n ∈ Finset.range k,
      (1 / 2) * (dt * gridNormSq h (timeDiff dt C n)) + (1 / 2) * (E (n + 1) - E n) ≤
        (coercivityRadius mStar a2Star)⁻¹ ^ 2 *
            (dt * gridNormSq h (nodeDiffOp J mStar h (fun i ↦ u i * C n i))) +
          dt * gridNormSq h (f (n + 1)) := by
    intro n hn
    have hn_lt : n < N := lt_of_lt_of_le (Finset.mem_range.mp hn) hk
    have hinner := congrArg (fun v ↦ gridInner h v (timeDiff dt C n))
      (eq1_avgInv hm hmStar (hsol.1 n hn_lt))
    simp only [gridInner_add_left, gridInner_neg_left] at hinner
    have hphi : 0 ≤ gridInner h (timeDiff dt (fun j i ↦ φ (C j i)) n) (timeDiff dt C n) := by
      have hnonneg := gridInner_monotone_sub_nonneg hh.le h4.monotone_phi (C (n + 1)) (C n)
      rw [gridInner_apply] at hnonneg ⊢
      have hsq : ∑ i : ZMod J, timeDiff dt (fun j i ↦ φ (C j i)) n i * timeDiff dt C n i =
          (dt⁻¹) ^ 2 * ∑ i : ZMod J, (φ (C (n + 1) i) - φ (C n i)) * (C (n + 1) i - C n i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [timeDiff_apply]; ring
      rw [hsq]
      exact mul_nonneg hh.le (mul_nonneg (sq_nonneg _) (nonneg_of_mul_nonneg_right hnonneg hh))
    have hz_id : gridInner h (avgInvOp J m a2 hm (stagDiffCellToNodeOp J m h (Z (n + 1))))
          (timeDiff dt C n) =
        gridInner h (Z (n + 1)) (timeDiff dt (fun j i ↦ Z j i / D i) n) := by
      rw [avgInvOp_symm, gridInner_stagDiffCellToNodeOp,
        stagDiffNodeToCell_avgInv_timeDiff hm (hsol.2 n hn_lt.le) (hsol.2 (n + 1) hn_lt),
        gridInner_neg_right, neg_neg]
    have hz_ge : (1 / (2 * dt)) * (E (n + 1) - E n) ≤
        gridInner h (Z (n + 1)) (timeDiff dt (fun j i ↦ Z j i / D i) n) := by
      have hdiff : gridInner h (Z (n + 1)) (timeDiff dt (fun j i ↦ Z j i / D i) n) -
          (1 / (2 * dt)) * (E (n + 1) - E n) =
          (1 / (2 * dt)) * gridInner h (Z (n + 1) - Z n)
            (fun i ↦ (Z (n + 1) i - Z n i) / D i) := by
        simp only [E, gridInner_apply, timeDiff_apply, Pi.sub_apply]
        have hsum : ∑ i : ZMod J, Z (n + 1) i * ((Z (n + 1) i / D i - Z n i / D i) / dt) -
            (1 / (2 * dt)) * (∑ i : ZMod J, Z (n + 1) i * (Z (n + 1) i / D i) -
              ∑ i : ZMod J, Z n i * (Z n i / D i)) =
            (1 / (2 * dt)) *
              ∑ i : ZMod J, (Z (n + 1) i - Z n i) * ((Z (n + 1) i - Z n i) / D i) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; field_simp [hdt.ne']; ring
        linarith [congrArg (h * ·) hsum]
      have hnn : 0 ≤ (1 / (2 * dt)) *
          gridInner h (Z (n + 1) - Z n) (fun i ↦ (Z (n + 1) i - Z n i) / D i) := by
        rw [gridInner_apply]
        refine mul_nonneg (by positivity) (mul_nonneg hh.le (Finset.sum_nonneg fun i _ ↦ ?_))
        rw [Pi.sub_apply, show (Z (n + 1) i - Z n i) * ((Z (n + 1) i - Z n i) / D i) =
          (Z (n + 1) i - Z n i) ^ 2 / D i by ring]
        exact div_nonneg (sq_nonneg _) (hDmin.trans_le (hD i).1).le
      linarith
    have hr1 := gridInner_abs_le_young hh.le (by norm_num : (0 : ℝ) < 1 / 4) (timeDiff dt C n)
      (avgInvOp J mStar a2Star hmStar (nodeDiffOp J mStar h (fun i ↦ u i * C n i)))
    rw [gridInner_symm] at hr1
    have hr1' := (abs_le.mp hr1).1
    have hinv_b := gridNormSq_avgInvOp_le J hmStar hh.le
      (nodeDiffOp J mStar h (fun i ↦ u i * C n i))
    have hr2_raw := gridInner_abs_le_young hh.le (by norm_num : (0 : ℝ) < 1 / 4)
      (timeDiff dt C n) (f (n + 1))
    rw [gridInner_symm] at hr2_raw
    have hr2 := (abs_le.mp hr2_raw).2
    rw [show (1 : ℝ) / (4 * (1 / 4)) = 1 by norm_num, one_mul] at hr1' hr2
    rw [← gridNormSq_eq_gridInner, hz_id] at hinner
    have hmul := mul_le_mul_of_nonneg_left (show (1 / 2) * gridNormSq h (timeDiff dt C n) +
        (1 / (2 * dt)) * (E (n + 1) - E n) ≤
      (coercivityRadius mStar a2Star)⁻¹ ^ 2 *
        gridNormSq h (nodeDiffOp J mStar h (fun i ↦ u i * C n i)) +
        gridNormSq h (f (n + 1)) by linarith) hdt.le
    rw [mul_add, mul_add, show dt * ((1 / (2 * dt)) * (E (n + 1) - E n)) =
      (1 / 2) * (E (n + 1) - E n) by field_simp [hdt.ne']] at hmul
    linarith
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum (a := 1 / 2),
    ← Finset.mul_sum (a := 1 / 2), Finset.sum_range_sub E k,
    ← Finset.mul_sum (a := (coercivityRadius mStar a2Star)⁻¹ ^ 2)] at hsum
  have hlow := mul_le_mul_of_nonneg_left
    (gridInner_div_ge hh.le (fun i ↦ hDmin.trans_le (hD i).1) (fun i ↦ (hD i).2) (Z k))
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hhi := mul_le_mul_of_nonneg_left
    (gridInner_div_le hh.le hDmin (fun i ↦ (hD i).1) (Z 0)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← mul_assoc, show (1 / 2 : ℝ) * (1 / Dmax) = 1 / (2 * Dmax) by ring] at hlow
  rw [← mul_assoc, show (1 / 2 : ℝ) * (1 / Dmin) = 1 / (2 * Dmin) by ring] at hhi
  dsimp only [E] at hsum; linarith

/-- Step B of Theorem 4.2 (`\eqref{eq-sta33}`): testing `\eqref{eq-dis1}` against `C^{n+1}`
and estimating the time difference via Lemma 4.5 (`upsilon`). -/
theorem stability_step_B {J N : ℕ} [NeZero J] {m a2 mStar a2Star h dt Dmin Dmax : ℝ}
    (hm : 0 < coercivityRadius m a2) (hmStar : 0 < coercivityRadius mStar a2Star)
    (hh : 0 < h) (hdt : 0 < dt) (hDmin : 0 < Dmin)
    {φ : ℝ → ℝ} (h4 : IsModelH4 φ)
    {u D : ZMod J → ℝ} (hD : ∀ i : ZMod J, Dmin ≤ D i ∧ D i ≤ Dmax)
    {f C Z : ℕ → ZMod J → ℝ}
    (hsol : IsPeriodicSchemeSolution m a2 mStar h dt (avgInvOp J mStar a2Star hmStar) φ
      u D f C Z N)
    (k : ℕ) (hk : k ≤ N) :
    (1 / 2) * gridNormSq h (C k) +
        (1 / Dmax) * ∑ n ∈ Finset.range k, dt * gridNormSq h (Z (n + 1)) ≤
      gridNormSq h (fun i ↦ psiFn φ (C 0 i)) +
        (1 / 2) * (coercivityRadius mStar a2Star)⁻¹ ^ 2 *
          ∑ n ∈ Finset.range k, dt *
            gridNormSq h (nodeDiffOp J mStar h (fun i ↦ u i * C n i)) +
        (1 / 2) * ∑ n ∈ Finset.range k, dt * gridNormSq h (f (n + 1)) +
        ∑ n ∈ Finset.range k, dt * gridNormSq h (C (n + 1)) := by
  rw [isPeriodicSchemeSolution_iff] at hsol
  let U : ℕ → ℝ := fun n ↦ h * ∑ i : ZMod J, upsilon φ (C n i)
  have hstep : ∀ n ∈ Finset.range k,
      (U (n + 1) - U n) + (1 / Dmax) * (dt * gridNormSq h (Z (n + 1))) ≤
        (1 / 2) * (coercivityRadius mStar a2Star)⁻¹ ^ 2 *
            (dt * gridNormSq h (nodeDiffOp J mStar h (fun i ↦ u i * C n i))) +
          (1 / 2) * (dt * gridNormSq h (f (n + 1))) + dt * gridNormSq h (C (n + 1)) := by
    intro n hn
    have hn_lt : n < N := lt_of_lt_of_le (Finset.mem_range.mp hn) hk
    have hinner := congrArg (fun v ↦ gridInner h v (C (n + 1)))
      (eq1_avgInv hm hmStar (hsol.1 n hn_lt))
    simp only [gridInner_add_left, gridInner_neg_left] at hinner
    have hu_le : U (n + 1) - U n ≤
        dt * (gridInner h (timeDiff dt C n) (C (n + 1)) +
          gridInner h (timeDiff dt (fun j i ↦ φ (C j i)) n) (C (n + 1))) := by
      rw [← gridInner_add_left, gridInner_apply]
      have hsum_le : ∑ i : ZMod J, (upsilon φ (C (n + 1) i) - upsilon φ (C n i)) ≤
          dt * ∑ i : ZMod J, ((C (n + 1) i - C n i) / dt +
            (φ (C (n + 1) i) - φ (C n i)) / dt) * C (n + 1) i := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [show dt * (((C (n + 1) i - C n i) / dt +
            (φ (C (n + 1) i) - φ (C n i)) / dt) * C (n + 1) i) =
          (psiFn φ (C (n + 1) i) - psiFn φ (C n i)) * C (n + 1) i by
          simp only [psiFn_apply]; field_simp [hdt.ne']; ring]
        exact upsilon_sub_le_psiFn_sub_mul h4 (C n i) (C (n + 1) i)
      dsimp only [U]; rw [← mul_sub, ← Finset.sum_sub_distrib]
      have hmul := mul_le_mul_of_nonneg_left hsum_le hh.le
      simp only [timeDiff_apply, Pi.add_apply]; linarith
    have hz_eq : gridInner h (avgInvOp J m a2 hm (stagDiffCellToNodeOp J m h (Z (n + 1))))
          (C (n + 1)) = gridInner h (Z (n + 1)) (fun i ↦ Z (n + 1) i / D i) := by
      rw [avgInvOp_symm, gridInner_stagDiffCellToNodeOp, ← avgInvOp_stagDiffNodeToCellOp_comm,
        eq2_avgInv hm (hsol.2 (n + 1) hn_lt), gridInner_neg_right, neg_neg]
    have hz_ge := gridInner_div_ge hh.le (fun i ↦ hDmin.trans_le (hD i).1)
      (fun i ↦ (hD i).2) (Z (n + 1))
    have hr1' := (abs_le.mp (gridInner_abs_le_young hh.le (by norm_num : (0 : ℝ) < 1 / 2)
      (avgInvOp J mStar a2Star hmStar (nodeDiffOp J mStar h (fun i ↦ u i * C n i)))
      (C (n + 1)))).1
    have hinv_b := gridNormSq_avgInvOp_le J hmStar hh.le
      (nodeDiffOp J mStar h (fun i ↦ u i * C n i))
    have hr2' := (abs_le.mp (gridInner_abs_le_young hh.le (by norm_num : (0 : ℝ) < 1 / 2)
      (f (n + 1)) (C (n + 1)))).2
    rw [show (1 : ℝ) / (4 * (1 / 2)) = 1 / 2 by norm_num] at hr1' hr2'
    have hu_div : (1 / dt) * (U (n + 1) - U n) ≤ gridInner h (timeDiff dt C n) (C (n + 1)) +
        gridInner h (timeDiff dt (fun j i ↦ φ (C j i)) n) (C (n + 1)) := by
      rwa [one_div, inv_mul_le_iff₀ hdt]
    have hmul := mul_le_mul_of_nonneg_left (show (1 / dt) * (U (n + 1) - U n) +
        (1 / Dmax) * gridNormSq h (Z (n + 1)) ≤
      (1 / 2) * (coercivityRadius mStar a2Star)⁻¹ ^ 2 *
          gridNormSq h (nodeDiffOp J mStar h (fun i ↦ u i * C n i)) +
        (1 / 2) * gridNormSq h (f (n + 1)) + gridNormSq h (C (n + 1)) by linarith) hdt.le
    rw [mul_add, mul_add, mul_add, show dt * ((1 / dt) * (U (n + 1) - U n)) =
      U (n + 1) - U n by field_simp [hdt.ne']] at hmul
    linarith
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_range_sub U k, ← Finset.mul_sum (a := 1 / Dmax),
    ← Finset.mul_sum (a := (1 / 2) * (coercivityRadius mStar a2Star)⁻¹ ^ 2),
    ← Finset.mul_sum (a := 1 / 2)] at hsum
  have hU0 : U 0 ≤ gridNormSq h (fun i ↦ psiFn φ (C 0 i)) := by
    dsimp only [U]; rw [gridNormSq_eq_sum_sq]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      (upsilon_le_psiFn_mul h4 (C 0 i)).trans (psiFn_mul_le_psiFn_sq h4 (C 0 i))) hh.le
  have hUk : (1 / 2) * gridNormSq h (C k) ≤ U k := by
    dsimp only [U]; rw [gridNormSq_eq_sum_sq, mul_left_comm, Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      half_sq_le_upsilon h4 (C k i)) hh.le
  linarith

/-- Sharp repaired uniform-in-`h` Lax stability (Theorem 4.2): without any
`dt / h^2` restriction, for $m^2 < 7/2$ and periodic `C^1` velocity `u`,
`‖C^N‖^2 + ‖Z^N‖^2 ≤ K (‖Ψ^0‖^2 + ‖Z^0‖^2 + ∑_{n=0}^{N-1} Δt ‖f^{n+1}‖^2)`. -/
theorem periodic_stability_sharp {xR T m a2 mStar a2Star Dmin Dmax : ℝ}
    (hxR : 0 < xR) (hT : 0 < T)
    (hm : 0 < coercivityRadius m a2) (hmStar : 0 < coercivityRadius mStar a2Star)
    (hm_sharp : m ^ 2 < 7 / 2)
    {u D : ℝ → ℝ} (h3 : IsModelH3 xR Dmin Dmax u D) {φ : ℝ → ℝ} (h4 : IsModelH4 φ) :
    ∃ τ₀ K : ℝ, 0 < τ₀ ∧ 0 < K ∧
      ∀ (J N : ℕ) [NeZero J] {h dt : ℝ},
        h = xR / J → 0 < dt → dt ≤ τ₀ → (N : ℝ) * dt ≤ T →
        ∀ {f C Z : ℕ → ZMod J → ℝ},
          IsPeriodicSchemeSolution m a2 mStar h dt (avgInvOp J mStar a2Star hmStar) φ
            (fun i ↦ u (gridNode xR J i.val)) (fun i ↦ D (gridCenter xR J i.val)) f C Z N →
          gridNormSq h (C N) + gridNormSq h (Z N) ≤
            K * (gridNormSq h (fun i ↦ psiFn φ (C 0 i)) + gridNormSq h (Z 0) +
              ∑ n ∈ Finset.range N, dt * gridNormSq h (f (n + 1))) := by
  rcases (isModelH3_iff xR Dmin Dmax u D).mp h3 with ⟨hDmin, hDm, hu_per, hu_cd, -, hD_bnd⟩
  obtain ⟨Lu, Lu', -, -, hu_bdd, hu_lip⟩ := periodic_contDiff_bounds hxR hu_per hu_cd
  let K₁ := 16 * ((coeffD1 mStar) ^ 2 + 4 * (coeffD2 mStar) ^ 2) * Lu ^ 2 /
    (min 1 ((7 - 2 * m ^ 2) / 6)) ^ 2
  let K₂ := 16 * ((coeffD1 mStar) ^ 2 + 4 * (coeffD2 mStar) ^ 2) * Lu' ^ 2
  let Az := K₁ * (upperRadius m a2 / Dmin) ^ 2
  let Rcoeff := (3 / 2) * (coercivityRadius mStar a2Star)⁻¹ ^ 2 * max Az K₂
  let cMin := min (1 / 2) (1 / (2 * Dmax))
  let Mg := (Rcoeff + 1) / cMin
  have hDmax : 0 < Dmax := hDmin.trans_le hDm
  have hcMin_pos : 0 < cMin := lt_min (by norm_num) (by positivity)
  have hK₁_nn : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have hK₂_nn : 0 ≤ K₂ := by dsimp only [K₂]; positivity
  have hRcoeff_nn : 0 ≤ Rcoeff := mul_nonneg (by positivity) (hK₂_nn.trans (le_max_right _ _))
  have hMg_pos : 0 < Mg := div_pos (by linarith) hcMin_pos
  let τ₀ := 1 / (2 * Mg)
  have hτ₀_pos : 0 < τ₀ := by dsimp only [τ₀]; positivity
  let c0 := (max (1 / (2 * Dmin)) 1 + Rcoeff * τ₀) / cMin
  let cf := (3 / 2) / cMin
  let K := max c0 cf * Real.exp (2 * Mg * T)
  have hc0_ge1 : 1 ≤ c0 := by
    have hcMin_le : cMin ≤ 1 / 2 := min_le_left _ _
    have hnum : 1 ≤ max (1 / (2 * Dmin)) 1 + Rcoeff * τ₀ := by
      linarith [le_max_right (1 / (2 * Dmin)) 1, mul_nonneg hRcoeff_nn hτ₀_pos.le]
    dsimp only [c0]; rw [le_div_iff₀ hcMin_pos]; linarith
  have hexp_ge1 : 1 ≤ Real.exp (2 * Mg * T) :=
    Real.one_le_exp (mul_nonneg (by linarith) hT.le)
  have hK_ge1 : 1 ≤ K :=
    one_le_mul_of_one_le_of_one_le (hc0_ge1.trans (le_max_left _ _)) hexp_ge1
  refine ⟨τ₀, K, hτ₀_pos, lt_of_lt_of_le zero_lt_one hK_ge1, ?_⟩
  intro J N _ h dt hh hdt_pos hdt_le hNdt f C Z hsol
  have hh_pos : 0 < h := by rw [hh]; exact div_pos hxR (Nat.cast_pos.mpr (NeZero.pos J))
  let uGrid : ZMod J → ℝ := fun i ↦ u (gridNode xR J i.val)
  let DGrid : ZMod J → ℝ := fun i ↦ D (gridCenter xR J i.val)
  have hDGrid : ∀ i : ZMod J, Dmin ≤ DGrid i ∧ DGrid i ≤ Dmax := fun i ↦ hD_bnd _
  let S : ℕ → ℝ := fun n ↦ gridNormSq h (C n) + gridNormSq h (Z n)
  let Psi0 := gridNormSq h (fun i ↦ psiFn φ (C 0 i))
  let Z0 := gridNormSq h (Z 0)
  let FN := ∑ n ∈ Finset.range N, dt * gridNormSq h (f (n + 1))
  have hS_nn : ∀ n : ℕ, 0 ≤ S n := fun n ↦
    add_nonneg (gridNormSq_nonneg hh_pos.le _) (gridNormSq_nonneg hh_pos.le _)
  have hS0_le : S 0 ≤ Psi0 + Z0 :=
    add_le_add (gridNormSq_le_gridNormSq_psiFn J hh_pos.le h4 (C 0)) le_rfl
  have hH_le : ∀ n ≤ N,
      gridNormSq h (nodeDiffOp J mStar h (fun i ↦ uGrid i * C n i)) ≤ max Az K₂ * S n := by
    intro n hn
    have hfourier := gridNormSq_nodeDiffOp_mul_le J (m := m) (mStar := mStar) hm_sharp hxR hh
      hu_per hu_bdd hu_lip (C n)
    have heq2 := ((isPeriodicSchemeSolution_iff _ _ _ _ _ _ _ _ _ _ _ _ _).mp hsol).2 n hn
    rw [periodicSchemeEq2_iff] at heq2
    have hstag_eq := eq_neg_of_add_eq_zero_left heq2
    have hstag_le : gridNormSq h (stagDiffNodeToCellOp J m h (C n)) ≤
        (upperRadius m a2 / Dmin) ^ 2 * gridNormSq h (Z n) := by
      rw [hstag_eq, gridNormSq_neg]
      exact ((gridNormSq_avgOp_le_upperRadius_sq_mul_gridNormSq J m a2 hh_pos.le _).trans
        (mul_le_mul_of_nonneg_left (gridNormSq_div_le hh_pos.le hDmin (fun i ↦ (hDGrid i).1)
          (Z n)) (sq_nonneg _))).trans_eq (by ring)
    have hA_term := mul_le_mul_of_nonneg_left hstag_le hK₁_nn
    dsimp only [K₁, K₂, Az, S] at hfourier hA_term ⊢
    have h1 := mul_le_mul_of_nonneg_right (le_max_left Az K₂) (gridNormSq_nonneg hh_pos.le (Z n))
    have h2 := mul_le_mul_of_nonneg_right (le_max_right Az K₂) (gridNormSq_nonneg hh_pos.le (C n))
    linarith
  let U0 := c0 * (Psi0 + Z0) + cf * FN
  let uSeq : ℕ → ℝ := fun k ↦ if k = 0 then U0 else S k
  have huSeq : ∀ k ∈ Finset.Icc 1 N, uSeq k ≤ uSeq 0 + dt * ∑ j ∈ Finset.Icc 1 k, Mg * uSeq j := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
    have hk_ne : k ≠ 0 := by omega
    have hA := stability_step_A hm hmStar hh_pos hdt_pos hDmin h4 hDGrid hsol k hkN
    have hB := stability_step_B hm hmStar hh_pos hdt_pos hDmin h4 hDGrid hsol k hkN
    have hC_nn : 0 ≤ ∑ n ∈ Finset.range k, dt * gridNormSq h (timeDiff dt C n) :=
      Finset.sum_nonneg fun n _ ↦ mul_nonneg hdt_pos.le (gridNormSq_nonneg hh_pos.le _)
    have hZ_nn : 0 ≤ ∑ n ∈ Finset.range k, dt * gridNormSq h (Z (n + 1)) :=
      Finset.sum_nonneg fun n _ ↦ mul_nonneg hdt_pos.le (gridNormSq_nonneg hh_pos.le _)
    have hsum_H :
        ∑ n ∈ Finset.range k, dt * gridNormSq h (nodeDiffOp J mStar h (fun i ↦ uGrid i * C n i)) ≤
          dt * max Az K₂ * S 0 + dt * max Az K₂ * ∑ j ∈ Finset.Icc 1 k, S j := by
      have hle1 :
          ∑ n ∈ Finset.range k, dt *
              gridNormSq h (nodeDiffOp J mStar h (fun i ↦ uGrid i * C n i)) ≤
            dt * max Az K₂ * ∑ n ∈ Finset.range k, S n :=
        (Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left
          (hH_le n ((Finset.mem_range.mp hn).le.trans hkN)) hdt_pos.le).trans_eq
          (by rw [← Finset.mul_sum, ← Finset.mul_sum, mul_assoc])
      have hsplit : ∑ n ∈ Finset.range k, S n ≤ S 0 + ∑ j ∈ Finset.Icc 1 k, S j := by
        have hsub : Finset.range k ⊆ insert 0 (Finset.Icc 1 k) := fun m hm ↦ by
          rw [Finset.mem_range] at hm; rcases Nat.eq_zero_or_pos m with rfl | hmpos
          · exact Finset.mem_insert_self 0 _
          · exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨hmpos, hm.le⟩)
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hS_nn j).trans_eq
          (Finset.sum_insert (by simp))
      have hmul := mul_le_mul_of_nonneg_left hsplit
        (mul_nonneg hdt_pos.le (hK₂_nn.trans (le_max_right Az K₂)))
      linarith
    have hsum_C1 : ∑ n ∈ Finset.range k, dt * gridNormSq h (C (n + 1)) ≤
        dt * ∑ j ∈ Finset.Icc 1 k, S j := by
      rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ hdt_pos.le
      have h1 : Finset.Icc 1 k = Finset.image (· + 1) (Finset.range k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x - 1, by omega, by omega⟩, fun ⟨a, ha, hax⟩ ↦ by omega⟩
      rw [show ∑ n ∈ Finset.range k, gridNormSq h (C (n + 1)) =
          ∑ j ∈ Finset.Icc 1 k, gridNormSq h (C j) from by
        rw [h1, Finset.sum_image]; intro a _ b _ hab; exact Nat.succ_injective hab]
      exact Finset.sum_le_sum fun j _ ↦ le_add_of_nonneg_right (gridNormSq_nonneg hh_pos.le (Z j))
    have hsum_F : ∑ n ∈ Finset.range k, dt * gridNormSq h (f (n + 1)) ≤ FN :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkN)
        fun n _ _ ↦ mul_nonneg hdt_pos.le (gridNormSq_nonneg hh_pos.le _)
    have hcMin_S : cMin * S k ≤
        (1 / 2) * gridNormSq h (C k) + (1 / (2 * Dmax)) * gridNormSq h (Z k) := by
      have h1 := mul_le_mul_of_nonneg_right (min_le_left (1 / 2) (1 / (2 * Dmax)))
        (gridNormSq_nonneg hh_pos.le (C k))
      have h2 := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (1 / (2 * Dmax)))
        (gridNormSq_nonneg hh_pos.le (Z k))
      dsimp only [cMin, S]; linarith
    have hH_mul := mul_le_mul_of_nonneg_left hsum_H
      (by positivity : 0 ≤ (3 / 2) * (coercivityRadius mStar a2Star)⁻¹ ^ 2)
    have hZ0_le : (1 / (2 * Dmin)) * Z0 + Psi0 ≤ max (1 / (2 * Dmin)) 1 * (Psi0 + Z0) := by
      have hz := mul_le_mul_of_nonneg_right (le_max_left (1 / (2 * Dmin)) 1)
        (gridNormSq_nonneg hh_pos.le (Z 0))
      have hp := mul_le_mul_of_nonneg_right (le_max_right (1 / (2 * Dmin)) 1)
        (gridNormSq_nonneg hh_pos.le (fun i ↦ psiFn φ (C 0 i)))
      linarith
    have hS0_dt : Rcoeff * dt * S 0 ≤ Rcoeff * τ₀ * (Psi0 + Z0) :=
      (mul_le_mul_of_nonneg_left hS0_le (mul_nonneg hRcoeff_nn hdt_pos.le)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdt_le hRcoeff_nn)
          (add_nonneg (gridNormSq_nonneg hh_pos.le _) (gridNormSq_nonneg hh_pos.le _)))
    have hAB : cMin * S k ≤ (max (1 / (2 * Dmin)) 1 + Rcoeff * τ₀) * (Psi0 + Z0) +
        (3 / 2) * FN + (Rcoeff + 1) * dt * ∑ j ∈ Finset.Icc 1 k, S j := by
      dsimp only [uGrid, Rcoeff, Z0, Psi0] at hH_mul hS0_dt hZ0_le ⊢
      linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hC_nn,
        mul_nonneg (by positivity : 0 ≤ 1 / Dmax) hZ_nn]
    have hdiv := div_le_div_of_nonneg_right hAB hcMin_pos.le
    rw [mul_div_cancel_left₀ _ hcMin_pos.ne'] at hdiv
    have hIcc_eq : ∑ j ∈ Finset.Icc 1 k, Mg * uSeq j = Mg * ∑ j ∈ Finset.Icc 1 k, S j := by
      rw [← Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun j hj ↦ by
        simp [uSeq, show j ≠ 0 by have := (Finset.mem_Icc.mp hj).1; omega]
    rw [show ((max (1 / (2 * Dmin)) 1 + Rcoeff * τ₀) * (Psi0 + Z0) + (3 / 2) * FN +
        (Rcoeff + 1) * dt * ∑ j ∈ Finset.Icc 1 k, S j) / cMin =
        U0 + dt * ∑ j ∈ Finset.Icc 1 k, Mg * uSeq j by
      rw [hIcc_eq]; dsimp only [U0, c0, cf, Mg]; ring] at hdiv
    simpa [uSeq, hk_ne] using hdiv
  have hPsi_nn : 0 ≤ Psi0 := gridNormSq_nonneg hh_pos.le _
  have hZ0_nn : 0 ≤ Z0 := gridNormSq_nonneg hh_pos.le _
  have hFN_nn : 0 ≤ FN :=
    Finset.sum_nonneg fun n _ ↦ mul_nonneg hdt_pos.le (gridNormSq_nonneg hh_pos.le _)
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · exact (by linarith : S 0 ≤ Psi0 + Z0 + FN).trans (le_mul_of_one_le_left (by linarith) hK_ge1)
  · have hdtMg : dt * Mg ≤ 1 / 2 := (mul_le_mul_of_nonneg_right hdt_le hMg_pos.le).trans_eq
      (by dsimp only [τ₀]; field_simp [hMg_pos.ne'])
    have hgron := le_mul_gronwallUpperProd_of_forall_le (dt := dt) (M := Mg)
      (a := fun _ ↦ Mg) (u := uSeq) (n := N) hdt_pos.le (fun _ _ ↦ hMg_pos.le)
      (fun _ _ ↦ le_rfl) (by linarith) huSeq
    rw [gronwallUpperProd_const, show uSeq N = S N by simp [uSeq, hNpos.ne'],
      show uSeq 0 = U0 by simp [uSeq]] at hgron
    have hU0_le : U0 ≤ max c0 cf * (Psi0 + Z0 + FN) := by
      have h1 := mul_le_mul_of_nonneg_right (le_max_left c0 cf) (add_nonneg hPsi_nn hZ0_nn)
      have h2 := mul_le_mul_of_nonneg_right (le_max_right c0 cf) hFN_nn
      dsimp only [U0]; linarith
    have hU0_nn : 0 ≤ U0 := add_nonneg
      (mul_nonneg (zero_le_one.trans hc0_ge1) (add_nonneg hPsi_nn hZ0_nn))
      (mul_nonneg (by dsimp only [cf]; positivity) hFN_nn)
    calc S N ≤ U0 * ((1 - dt * Mg)⁻¹) ^ N := hgron
      _ ≤ U0 * Real.exp (2 * Mg * T) :=
          mul_le_mul_of_nonneg_left (inv_one_sub_pow_le_exp hdt_pos.le hMg_pos.le hdtMg hNdt) hU0_nn
      _ ≤ (max c0 cf * (Psi0 + Z0 + FN)) * Real.exp (2 * Mg * T) :=
          mul_le_mul_of_nonneg_right hU0_le (Real.exp_pos _).le
      _ = K * (Psi0 + Z0 + FN) := by dsimp only [K]; ring

/-- Repaired Theorem 4.2: uniform-in-`h` $L^2$ stability matching the exact
statement in `Manuscript.tex:952-955` for $m^2 < 7/2$. -/
theorem periodic_stability {xR T m a2 mStar a2Star Dmin Dmax : ℝ}
    (hxR : 0 < xR) (hT : 0 < T)
    (hm : 0 < coercivityRadius m a2) (hmStar : 0 < coercivityRadius mStar a2Star)
    (hm_sharp : m ^ 2 < 7 / 2)
    {u D : ℝ → ℝ} (h3 : IsModelH3 xR Dmin Dmax u D) {φ : ℝ → ℝ} (h4 : IsModelH4 φ) :
    ∃ τ₀ h₀ K : ℝ, 0 < τ₀ ∧ 0 < h₀ ∧ 0 < K ∧
      ∀ (J N : ℕ) [NeZero J] {h dt : ℝ},
        h = xR / J → 0 < dt → dt ≤ τ₀ → h ≤ h₀ → (N : ℝ) * dt ≤ T →
        ∀ {f C Z : ℕ → ZMod J → ℝ},
          IsPeriodicSchemeSolution m a2 mStar h dt (avgInvOp J mStar a2Star hmStar) φ
            (fun i ↦ u (gridNode xR J i.val)) (fun i ↦ D (gridCenter xR J i.val)) f C Z N →
          gridNormSq h (C N) + gridNormSq h (Z N) ≤
            K * (gridNormSq h (fun i ↦ psiFn φ (C 0 i)) + gridNormSq h (Z 0) +
              ∑ n ∈ Finset.range (N + 1), dt * gridNormSq h (f n)) := by
  obtain ⟨τ₀, K, hτ₀, hK, hstab⟩ := periodic_stability_sharp hxR hT hm hmStar hm_sharp h3 h4
  refine ⟨τ₀, xR, K, hτ₀, hxR, hK, fun J N _ h dt hh hdt_pos hdt_le _ hNdt f C Z hsol ↦ ?_⟩
  have hh0 : 0 ≤ h := by rw [hh]; exact div_nonneg hxR.le (Nat.cast_nonneg J)
  have hsum_le : ∑ n ∈ Finset.range N, dt * gridNormSq h (f (n + 1)) ≤
      ∑ n ∈ Finset.range (N + 1), dt * gridNormSq h (f n) := by
    rw [Finset.sum_range_succ']
    exact le_add_of_nonneg_right (mul_nonneg hdt_pos.le (gridNormSq_nonneg hh0 (f 0)))
  exact (hstab J N hh hdt_pos hdt_le hNdt hsol).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsum_le) hK.le)

/-- Repaired Theorem 4.2 variant matching `Manuscript.tex:1046` with
$\sum_{n=0}^N \Delta t \|f^{n+1}\|^2$ on the right-hand side. -/
theorem periodic_stability_succ {xR T m a2 mStar a2Star Dmin Dmax : ℝ}
    (hxR : 0 < xR) (hT : 0 < T)
    (hm : 0 < coercivityRadius m a2) (hmStar : 0 < coercivityRadius mStar a2Star)
    (hm_sharp : m ^ 2 < 7 / 2)
    {u D : ℝ → ℝ} (h3 : IsModelH3 xR Dmin Dmax u D) {φ : ℝ → ℝ} (h4 : IsModelH4 φ) :
    ∃ τ₀ h₀ K : ℝ, 0 < τ₀ ∧ 0 < h₀ ∧ 0 < K ∧
      ∀ (J N : ℕ) [NeZero J] {h dt : ℝ},
        h = xR / J → 0 < dt → dt ≤ τ₀ → h ≤ h₀ → (N : ℝ) * dt ≤ T →
        ∀ {f C Z : ℕ → ZMod J → ℝ},
          IsPeriodicSchemeSolution m a2 mStar h dt (avgInvOp J mStar a2Star hmStar) φ
            (fun i ↦ u (gridNode xR J i.val)) (fun i ↦ D (gridCenter xR J i.val)) f C Z N →
          gridNormSq h (C N) + gridNormSq h (Z N) ≤
            K * (gridNormSq h (fun i ↦ psiFn φ (C 0 i)) + gridNormSq h (Z 0) +
              ∑ n ∈ Finset.range (N + 1), dt * gridNormSq h (f (n + 1))) := by
  obtain ⟨τ₀, K, hτ₀, hK, hstab⟩ := periodic_stability_sharp hxR hT hm hmStar hm_sharp h3 h4
  refine ⟨τ₀, xR, K, hτ₀, hxR, hK, fun J N _ h dt hh hdt_pos hdt_le _ hNdt f C Z hsol ↦ ?_⟩
  have hh0 : 0 ≤ h := by rw [hh]; exact div_nonneg hxR.le (Nat.cast_nonneg J)
  have hsum_le : ∑ n ∈ Finset.range N, dt * gridNormSq h (f (n + 1)) ≤
      ∑ n ∈ Finset.range (N + 1), dt * gridNormSq h (f (n + 1)) := by
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (mul_nonneg hdt_pos.le (gridNormSq_nonneg hh0 (f (N + 1))))
  exact (hstab J N hh hdt_pos hdt_le hNdt hsol).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsum_le) hK.le)

end StabilityTheorem

/-! ### 3. Theorem 4.3 (`Manuscript.tex:1051-1129`): Truncation Bounds and Convergence -/

section ConvergenceTheorem

/-- Residual $R^{1, n+1}$ of the first discrete equation `\eqref{eq-con1}`. -/
noncomputable def periodicResidual1 {J : ℕ} (m a2 mStar h dt : ℝ)
    (invAvgStar : (ZMod J → ℝ) →ₗ[ℝ] (ZMod J → ℝ))
    (φ : ℝ → ℝ) (u f c z : ℕ → ZMod J → ℝ) (n : ℕ) : ZMod J → ℝ :=
  avgOp J m a2 (timeDiff dt c n) + avgOp J m a2 (timeDiff dt (fun k i ↦ φ (c k i)) n) +
    stagDiffCellToNodeOp J m h (z (n + 1)) +
    avgOp J m a2 (invAvgStar (nodeDiffOp J mStar h (fun i ↦ u n i * c n i))) -
    avgOp J m a2 (f (n + 1))

theorem periodicResidual1_def {J : ℕ} (m a2 mStar h dt : ℝ)
    (invAvgStar : (ZMod J → ℝ) →ₗ[ℝ] (ZMod J → ℝ)) (φ : ℝ → ℝ)
    (u f c z : ℕ → ZMod J → ℝ) :
    periodicResidual1 m a2 mStar h dt invAvgStar φ u f c z = fun n ↦
      avgOp J m a2 (timeDiff dt c n) + avgOp J m a2 (timeDiff dt (fun k i ↦ φ (c k i)) n) +
        stagDiffCellToNodeOp J m h (z (n + 1)) +
        avgOp J m a2 (invAvgStar (nodeDiffOp J mStar h (fun i ↦ u n i * c n i))) -
        avgOp J m a2 (f (n + 1)) := by rfl

@[simp, grind =]
theorem periodicResidual1_apply {J : ℕ} (m a2 mStar h dt : ℝ)
    (invAvgStar : (ZMod J → ℝ) →ₗ[ℝ] (ZMod J → ℝ))
    (φ : ℝ → ℝ) (u f c z : ℕ → ZMod J → ℝ) (n : ℕ) :
    periodicResidual1 m a2 mStar h dt invAvgStar φ u f c z n =
      avgOp J m a2 (timeDiff dt c n) + avgOp J m a2 (timeDiff dt (fun k i ↦ φ (c k i)) n) +
        stagDiffCellToNodeOp J m h (z (n + 1)) +
        avgOp J m a2 (invAvgStar (nodeDiffOp J mStar h (fun i ↦ u n i * c n i))) -
        avgOp J m a2 (f (n + 1)) := by rfl

/-- Residual $R^{2, k}$ of the second discrete equation `\eqref{eq-con2}`. -/
noncomputable def periodicResidual2 {J : ℕ} (m a2 h : ℝ)
    (D c z : ZMod J → ℝ) : ZMod J → ℝ :=
  stagDiffNodeToCellOp J m h c + avgOp J m a2 (fun i ↦ z i / D i)

theorem periodicResidual2_def {J : ℕ} (m a2 h : ℝ) (D c : ZMod J → ℝ) :
    periodicResidual2 m a2 h D c = fun z ↦
      stagDiffNodeToCellOp J m h c + avgOp J m a2 (fun i ↦ z i / D i) := by rfl

@[simp, grind =]
theorem periodicResidual2_apply {J : ℕ} (m a2 h : ℝ) (D c z : ZMod J → ℝ) :
    periodicResidual2 m a2 h D c z =
      stagDiffNodeToCellOp J m h c + avgOp J m a2 (fun i ↦ z i / D i) := by rfl

private lemma timeDiff_sub_deriv_abs_le {g : ℝ → ℝ} {T t₀ dt M2 : ℝ}
    (hdt : 0 < dt) (ht₀ : 0 ≤ t₀) (ht₁ : t₀ + dt ≤ T)
    (hg : ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 g t)
    (hM2 : ∀ t ∈ Set.Icc 0 T, |iteratedDeriv 2 g t| ≤ M2) :
    |(g (t₀ + dt) - g t₀) / dt - deriv g (t₀ + dt)| ≤ (M2 / 2) * dt := by
  set t₁ := t₀ + dt
  have hsub : Set.uIcc t₁ t₀ ⊆ Set.Icc 0 T := by
    rw [Set.uIcc_comm, Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc ht₀ ht₁
  have hb := TauCeti.abs_sub_taylorWithinEval_le (f := g) (n := 1) (M := M2) (x₀ := t₁)
    (x := t₀) (fun t ht ↦ hg t (hsub ht))
    (fun t ht ↦ hM2 t (hsub (Set.uIoo_subset_uIcc_self ht)))
  have htw : taylorWithinEval g 1 Set.univ t₁ t₀ = g t₁ + deriv g t₁ * (t₀ - t₁) := by
    simp only [taylor_within_apply, iteratedDerivWithin_univ, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, iteratedDeriv_zero, iteratedDeriv_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one,
      one_mul, mul_one, smul_eq_mul]
    ring
  rw [htw, show g t₀ - (g t₁ + deriv g t₁ * (t₀ - t₁)) =
      -(dt * ((g t₁ - g t₀) / dt - deriv g t₁)) by field_simp [hdt.ne']; ring,
    abs_neg, abs_mul, abs_of_pos hdt,
    show |t₀ - t₁| = dt by rw [show t₀ - t₁ = -dt by ring, abs_neg, abs_of_pos hdt]] at hb
  norm_num [Nat.factorial] at hb
  exact le_of_mul_le_mul_left (hb.trans_eq (by ring)) hdt

private lemma abs_sub_le_of_deriv_le_on_Icc {g : ℝ → ℝ} {T M1 t₀ t₁ : ℝ}
    (hg : ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 1 g t)
    (hM1 : ∀ t ∈ Set.Icc 0 T, |deriv g t| ≤ M1)
    (ht₀ : t₀ ∈ Set.Icc 0 T) (ht₁ : t₁ ∈ Set.Icc 0 T) :
    |g t₁ - g t₀| ≤ M1 * |t₁ - t₀| := by
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_deriv_le
      (fun t ht ↦ (hg t ht).differentiableAt one_ne_zero)
      (fun t ht ↦ by simpa only [Real.norm_eq_abs] using hM1 t ht) ht₀ ht₁

private lemma periodic_deriv {f : ℝ → ℝ} {xR : ℝ} (hf : Function.Periodic f xR) :
    Function.Periodic (deriv f) xR := fun x ↦ by
  have hd := congrArg (fun g : ℝ → ℝ ↦ deriv g x) (funext hf)
  rwa [deriv_comp_add_const] at hd

private lemma periodic_iteratedDeriv {f : ℝ → ℝ} {xR : ℝ} (k : ℕ)
    (hf : Function.Periodic f xR) : Function.Periodic (iteratedDeriv k f) xR := fun x ↦ by
  have hcomp : (fun z ↦ f (z + xR)) = f := funext hf
  simpa [hcomp] using
    (congrFun (iteratedDeriv_comp_add_const (n := k) (f := f) (s := xR)) x).symm

private lemma periodic_iteratedDeriv_bound {u : ℝ → ℝ} {xR : ℝ} {n : ℕ}
    (hxR : 0 < xR) (hper : Function.Periodic u xR) (hcd : ContDiff ℝ n u) (k : ℕ)
    (hk : k ≤ n) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, |iteratedDeriv k u x| ≤ B := by
  have hcont : Continuous (iteratedDeriv k u) :=
    hcd.continuous_iteratedDeriv k (Nat.cast_le.mpr hk)
  obtain ⟨x₀, -, hx₀⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hxR.le) hcont.abs.continuousOn
  refine ⟨|iteratedDeriv k u x₀|, abs_nonneg _, fun x ↦ ?_⟩
  obtain ⟨y, hy, hyu⟩ := (periodic_iteratedDeriv k hper).exists_mem_Ico₀ hxR x
  exact hyu ▸ hx₀ (Set.Ico_subset_Icc_self hy)

private lemma periodic_iteratedDeriv_uniform_bound {u : ℝ → ℝ} {xR : ℝ} (n : ℕ)
    (hxR : 0 < xR) (hper : Function.Periodic u xR) (hcd : ContDiff ℝ n u) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k ≤ n, ∀ x : ℝ, |iteratedDeriv k u x| ≤ M := by
  have hex : ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ (k ≤ n → ∀ x : ℝ, |iteratedDeriv k u x| ≤ B) :=
    fun k ↦ by
      by_cases hk : k ≤ n
      · obtain ⟨B, hB0, hB⟩ := periodic_iteratedDeriv_bound hxR hper hcd k hk
        exact ⟨B, hB0, fun _ ↦ hB⟩
      · exact ⟨0, le_rfl, fun hk' ↦ absurd hk' hk⟩
  choose B hB0 hB using hex
  exact ⟨∑ k ∈ Finset.range (n + 1), B k, Finset.sum_nonneg fun k _ ↦ hB0 k,
    fun k hk x ↦ (hB k hk x).trans (Finset.single_le_sum (fun j _ ↦ hB0 j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))⟩

private lemma iteratedDeriv_mul_le_of_bounds {u v : ℝ → ℝ} {n : ℕ} {Bu Bv x : ℝ}
    (hu : ContDiff ℝ n u) (hv : ContDiff ℝ n v) (hBu : 0 ≤ Bu) (_hBv : 0 ≤ Bv)
    (huk : ∀ k ≤ n, |iteratedDeriv k u x| ≤ Bu)
    (hvk : ∀ k ≤ n, |iteratedDeriv k v x| ≤ Bv) :
    |iteratedDeriv n (fun y ↦ u y * v y) x| ≤ (2 : ℝ) ^ n * Bu * Bv := by
  have hmul : iteratedDeriv n (u * v) x =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * iteratedDeriv i u x * iteratedDeriv (n - i) v x := by
    simpa [smul_eq_mul] using
      iteratedDeriv_mul (hu.contDiffAt.of_le le_rfl) (hv.contDiffAt.of_le le_rfl)
  change |iteratedDeriv n (u * v) x| ≤ _
  rw [hmul]
  calc |∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * iteratedDeriv i u x * iteratedDeriv (n - i) v x|
      ≤ ∑ i ∈ Finset.range (n + 1),
          |(n.choose i : ℝ) * iteratedDeriv i u x * iteratedDeriv (n - i) v x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (Bu * Bv) :=
        Finset.sum_le_sum fun i hi ↦ by
          have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [abs_mul, abs_mul, Nat.abs_cast, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (huk i hi_le) (hvk (n - i) (Nat.sub_le n i)) (abs_nonneg _) hBu)
            (Nat.cast_nonneg _)
    _ = (2 : ℝ) ^ n * Bu * Bv := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow,
          Nat.cast_ofNat, mul_assoc]

private lemma gridNormSq_five_comb_le {J : ℕ} [NeZero J] {h : ℝ} (hh : 0 ≤ h)
    (v₁ v₂ v₃ v₄ v₅ : ZMod J → ℝ) :
    gridNormSq h (v₁ + v₂ - v₃ + v₄ - v₅) ≤
      5 * (gridNormSq h v₁ + gridNormSq h v₂ + gridNormSq h v₃ +
        gridNormSq h v₄ + gridNormSq h v₅) := by
  rw [gridNormSq_eq_sum_sq]; simp_rw [gridNormSq_eq_sum_sq]
  have hsum : ∑ i : ZMod J, (v₁ i + v₂ i - v₃ i + v₄ i - v₅ i) ^ 2 ≤
      5 * (∑ i : ZMod J, (v₁ i) ^ 2 + ∑ i : ZMod J, (v₂ i) ^ 2 +
        ∑ i : ZMod J, (v₃ i) ^ 2 + ∑ i : ZMod J, (v₄ i) ^ 2 + ∑ i : ZMod J, (v₅ i) ^ 2) := by
    calc ∑ i : ZMod J, (v₁ i + v₂ i - v₃ i + v₄ i - v₅ i) ^ 2
        ≤ ∑ i : ZMod J, 5 * ((v₁ i) ^ 2 + (v₂ i) ^ 2 + (v₃ i) ^ 2 + (v₄ i) ^ 2 + (v₅ i) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ by
            nlinarith [sq_nonneg (v₁ i - v₂ i), sq_nonneg (v₁ i + v₃ i), sq_nonneg (v₁ i - v₄ i),
              sq_nonneg (v₁ i + v₅ i), sq_nonneg (v₂ i + v₃ i), sq_nonneg (v₂ i - v₄ i),
              sq_nonneg (v₂ i + v₅ i), sq_nonneg (v₃ i + v₄ i), sq_nonneg (v₃ i - v₅ i),
              sq_nonneg (v₄ i + v₅ i)]
      _ = _ := by simp only [← Finset.mul_sum, Finset.sum_add_distrib]
  have hmul := mul_le_mul_of_nonneg_left hsum hh
  simp only [Pi.add_apply, Pi.sub_apply]; linarith

/-- Quantitative residual truncation bounds $R^{1,n+1} = O(h^s + \Delta t)$ and
$R^{2,k} = O(h^s)$ for `\eqref{eq-con1}`–`\eqref{eq-con2}` from order-$s$ operator bounds. -/
theorem periodic_truncation_R1_R2_of_op_bounds {s : ℕ}
    {m a2 mStar a2Star xR T Dmin Dmax Cnode Cstag Mc Mz Mct Mctt Mphitt Lcx : ℝ}
    (hxR : 0 < xR) (hT : 0 < T) (hmStar : 0 < coercivityRadius mStar a2Star)
    (hNode : ∀ {w : ℝ → ℝ} {h x M : ℝ}, 0 < h → ContDiff ℝ (s + 1) w →
      (∀ t ∈ Set.Icc (x - 2 * h) (x + 2 * h), |iteratedDeriv (s + 1) w t| ≤ M) →
      |contAvgOp mStar a2Star (deriv w) h x - contNodeDiffOp mStar w h x| ≤ Cnode * M * h ^ s)
    (hStag : ∀ {w : ℝ → ℝ} {h x M : ℝ}, 0 < h → ContDiff ℝ (s + 1) w →
      (∀ t ∈ Set.Icc (x - 2 * h) (x + 2 * h), |iteratedDeriv (s + 1) w t| ≤ M) →
      |contAvgOp m a2 (deriv w) h x - contStagDiffOp m w h x| ≤ Cstag * M * h ^ s)
    {u D φ : ℝ → ℝ} (h3 : IsModelH3 xR Dmin Dmax u D) (hu_cd : ContDiff ℝ (s + 1) u)
    {c z fCont : ℝ → ℝ → ℝ}
    (hc_per : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ c x t) xR ∧
      ContDiff ℝ (s + 1) (fun x ↦ c x t))
    (hz_per : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ z x t) xR ∧
      ContDiff ℝ (s + 1) (fun x ↦ z x t))
    (hc_bnd : ∀ k ≤ s + 1, ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      |iteratedDeriv k (fun y ↦ c y t) x| ≤ Mc)
    (hz_bnd : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, |iteratedDeriv (s + 1) (fun y ↦ z y t) x| ≤ Mz)
    (hc_tcd : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (fun τ ↦ c x τ) t)
    (hphi_tcd : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, ContDiffAt ℝ 2 (fun τ ↦ φ (c x τ)) t)
    (hc_t1 : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, |deriv (fun τ ↦ c x τ) t| ≤ Mct)
    (hc_t2 : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, |iteratedDeriv 2 (fun τ ↦ c x τ) t| ≤ Mctt)
    (hphi_t2 : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, |iteratedDeriv 2 (fun τ ↦ φ (c x τ)) t| ≤ Mphitt)
    (hcx_lip : ∀ x : ℝ, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      |deriv (fun y ↦ c y t₁) x - deriv (fun y ↦ c y t₂) x| ≤ Lcx * |t₁ - t₂|)
    (hpde2 : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, deriv (fun y ↦ c y t) x = -(z x t / D x))
    (hpde1 : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      deriv (fun τ ↦ c x τ) t + deriv (fun τ ↦ φ (c x τ)) t +
        deriv (fun y ↦ z y t) x + deriv (fun y ↦ u y * c y t) x = fCont x t) :
    ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
      ∀ (J N : ℕ) [NeZero J] {h dt : ℝ}, h = xR / J → 0 < dt → (N : ℝ) * dt ≤ T →
        (∀ n < N, gridNormSq h (periodicResidual1 m a2 mStar h dt (avgInvOp J mStar a2Star hmStar) φ
            (fun _ (i : ZMod J) ↦ u (gridNode xR J i.val))
            (fun k (i : ZMod J) ↦ fCont (gridNode xR J i.val) (k * dt))
            (fun k (i : ZMod J) ↦ c (gridNode xR J i.val) (k * dt))
            (fun k (i : ZMod J) ↦ z (gridCenter xR J i.val) (k * dt)) n) ≤
            K₁ * (h ^ (2 * s) + dt ^ 2)) ∧
        (∀ k ≤ N, gridNormSq h (periodicResidual2 m a2 h
            (fun (i : ZMod J) ↦ D (gridCenter xR J i.val))
            (fun (i : ZMod J) ↦ c (gridNode xR J i.val) (k * dt))
            (fun (i : ZMod J) ↦ z (gridCenter xR J i.val) (k * dt))) ≤ K₂ * h ^ (2 * s)) := by
  rcases (isModelH3_iff xR Dmin Dmax u D).mp h3 with ⟨-, -, hu_per, -, -, -⟩
  obtain ⟨Mu, hMu_nn, hu_bnd⟩ := periodic_iteratedDeriv_uniform_bound (s + 1) hxR hu_per hu_cd
  have h0T : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hMc_nn : 0 ≤ Mc := (abs_nonneg _).trans (hc_bnd 0 (Nat.zero_le _) 0 0 h0T)
  have hMz_nn : 0 ≤ Mz := (abs_nonneg _).trans (hz_bnd 0 0 h0T)
  have hMct_nn : 0 ≤ Mct := (abs_nonneg _).trans (hc_t1 0 0 h0T)
  have hMctt_nn : 0 ≤ Mctt := (abs_nonneg _).trans (hc_t2 0 0 h0T)
  have hMphitt_nn : 0 ≤ Mphitt := (abs_nonneg _).trans (hphi_t2 0 0 h0T)
  have hLcx_nn : 0 ≤ Lcx := by
    have hb := hcx_lip 0 T ⟨hT.le, le_rfl⟩ 0 h0T
    rw [sub_zero, abs_of_pos hT] at hb
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hb) hT
  have hLu_bnd : ∀ x : ℝ, |u x| ≤ Mu := fun x ↦ by
    simpa [iteratedDeriv_zero] using hu_bnd 0 (Nat.zero_le _) x
  have hLu'_bnd : ∀ x : ℝ, |deriv u x| ≤ Mu := fun x ↦ by
    simpa [iteratedDeriv_one] using hu_bnd 1 (Nat.le_add_left 1 s) x
  let Ra := coercivityRadius mStar a2Star
  let Rb := upperRadius m a2
  let Muc := (2 : ℝ) ^ (s + 1) * Mu * Mc
  let K_t := 5 * Rb ^ 2 * xR * ((Mctt / 2) ^ 2 + (Mphitt / 2) ^ 2 + (Mu * Mct + Mu * Lcx) ^ 2)
  let K_h := 5 * xR * ((Cstag * Mz) ^ 2 + (Rb / Ra) ^ 2 * (Cnode * Muc) ^ 2)
  let K₁ := max K_h K_t
  let K₂ := xR * (Cstag * Mc) ^ 2
  have hK_t_nn : 0 ≤ K_t := by dsimp only [K_t]; positivity
  have hK_h_nn : 0 ≤ K_h := by dsimp only [K_h]; positivity
  refine ⟨K₁, K₂, hK_h_nn.trans (le_max_left _ _), by dsimp only [K₂]; positivity, ?_⟩
  intro J N _ h dt hh hdt_pos hNdt
  have hh_pos : 0 < h := by rw [hh]; exact div_pos hxR (Nat.cast_pos.mpr (NeZero.pos J))
  refine ⟨fun n hn ↦ ?_, fun k hk ↦ ?_⟩
  · set t₀ := (n : ℝ) * dt
    set t₁ := ((n + 1 : ℕ) : ℝ) * dt
    have ht₁_eq : t₁ = t₀ + dt := by dsimp only [t₀, t₁]; push_cast; ring
    have ht₀_mem : t₀ ∈ Set.Icc 0 T := ⟨mul_nonneg (Nat.cast_nonneg n) hdt_pos.le,
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hn.le) hdt_pos.le).trans hNdt⟩
    have ht₁_mem : t₁ ∈ Set.Icc 0 T := ⟨mul_nonneg (Nat.cast_nonneg _) hdt_pos.le,
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hdt_pos.le).trans hNdt⟩
    have hc_cd0 := (hc_per t₀ ht₀_mem).2
    have hc_cd1 := (hc_per t₁ ht₁_mem).2
    have huc_per0 : Function.Periodic (fun y ↦ u y * c y t₀) xR := fun y ↦ by
      have hc0 : c (y + xR) t₀ = c y t₀ := (hc_per t₀ ht₀_mem).1 y
      dsimp only; rw [hu_per y, hc0]
    have huc_cd0 : ContDiff ℝ (s + 1) (fun y ↦ u y * c y t₀) := hu_cd.mul hc_cd0
    let uGrid : ZMod J → ℝ := fun i ↦ u (gridNode xR J i.val)
    let cGrid : ℕ → ZMod J → ℝ := fun k i ↦ c (gridNode xR J i.val) ((k : ℝ) * dt)
    let zGrid : ℕ → ZMod J → ℝ := fun k i ↦ z (gridCenter xR J i.val) ((k : ℝ) * dt)
    let fGrid : ℕ → ZMod J → ℝ := fun k i ↦ fCont (gridNode xR J i.val) ((k : ℝ) * dt)
    let dc_t : ZMod J → ℝ := fun i ↦ deriv (fun τ ↦ c (gridNode xR J i.val) τ) t₁
    let dphi_t : ZMod J → ℝ := fun i ↦ deriv (fun τ ↦ φ (c (gridNode xR J i.val) τ)) t₁
    let dz_x : ZMod J → ℝ := fun i ↦ deriv (fun y ↦ z y t₁) (gridNode xR J i.val)
    let duc_x0 : ZMod J → ℝ := fun i ↦ deriv (fun y ↦ u y * c y t₀) (gridNode xR J i.val)
    let duc_x1 : ZMod J → ℝ := fun i ↦ deriv (fun y ↦ u y * c y t₁) (gridNode xR J i.val)
    let v₁ := avgOp J m a2 (timeDiff dt cGrid n - dc_t)
    let v₂ := avgOp J m a2 (timeDiff dt (fun k i ↦ φ (cGrid k i)) n - dphi_t)
    let v₃ := avgOp J m a2 dz_x - stagDiffCellToNodeOp J m h (zGrid (n + 1))
    let v₄ := avgOp J m a2 (duc_x0 - duc_x1)
    let e_uc := avgOp J mStar a2Star duc_x0 - nodeDiffOp J mStar h (fun i ↦ uGrid i * cGrid n i)
    let v₅ := avgOp J m a2 (avgInvOp J mStar a2Star hmStar e_uc)
    have hf_eq : fGrid (n + 1) = dc_t + dphi_t + dz_x + duc_x1 := by
      ext i; exact (hpde1 (gridNode xR J i.val) t₁ ht₁_mem).symm
    have hR1_eq : periodicResidual1 m a2 mStar h dt (avgInvOp J mStar a2Star hmStar) φ
        (fun _ ↦ uGrid) fGrid cGrid zGrid n = v₁ + v₂ - v₃ + v₄ - v₅ := by
      simp only [periodicResidual1_apply, hf_eq, v₁, v₂, v₃, v₄, v₅, e_uc,
        map_add, map_sub, avgInvOp_avgOp]
      abel
    have hv₁_le : gridNormSq h v₁ ≤ Rb ^ 2 * xR * (Mctt / 2) ^ 2 * dt ^ 2 := by
      have hpt : ∀ i : ZMod J, |timeDiff dt cGrid n i - dc_t i| ≤ (Mctt / 2) * dt := fun i ↦ by
        simp only [timeDiff_apply, cGrid, dc_t]
        rw [show ((n + 1 : ℕ) : ℝ) * dt = t₀ + dt by push_cast [t₀]; ring, ht₁_eq]
        exact timeDiff_sub_deriv_abs_le hdt_pos ht₀_mem.1 (ht₁_eq ▸ ht₁_mem.2)
          (hc_tcd _) (hc_t2 _)
      exact ((gridNormSq_avgOp_le_upperRadius_sq_mul_gridNormSq J m a2 hh_pos.le _).trans
        (mul_le_mul_of_nonneg_left (gridNormSq_le_xR_mul_sq J hxR.le hh hpt)
          (sq_nonneg _))).trans_eq (by dsimp only [Rb]; ring)
    have hv₂_le : gridNormSq h v₂ ≤ Rb ^ 2 * xR * (Mphitt / 2) ^ 2 * dt ^ 2 := by
      have hpt : ∀ i : ZMod J,
          |timeDiff dt (fun k l ↦ φ (cGrid k l)) n i - dphi_t i| ≤ (Mphitt / 2) * dt := fun i ↦ by
        simp only [timeDiff_apply, cGrid, dphi_t]
        rw [show ((n + 1 : ℕ) : ℝ) * dt = t₀ + dt by push_cast [t₀]; ring, ht₁_eq]
        exact timeDiff_sub_deriv_abs_le hdt_pos ht₀_mem.1 (ht₁_eq ▸ ht₁_mem.2)
          (hphi_tcd _) (hphi_t2 _)
      exact ((gridNormSq_avgOp_le_upperRadius_sq_mul_gridNormSq J m a2 hh_pos.le _).trans
        (mul_le_mul_of_nonneg_left (gridNormSq_le_xR_mul_sq J hxR.le hh hpt)
          (sq_nonneg _))).trans_eq (by dsimp only [Rb]; ring)
    have hv₃_le : gridNormSq h v₃ ≤ xR * (Cstag * Mz) ^ 2 * h ^ (2 * s) := by
      have hpt : ∀ i : ZMod J, |v₃ i| ≤ Cstag * Mz * h ^ s := fun i ↦ by
        dsimp only [v₃, Pi.sub_apply, dz_x, zGrid]
        change |avgOp J m a2 (fun j ↦ deriv (fun y ↦ z y t₁) (gridNode xR J j.val)) i -
          stagDiffCellToNodeOp J m h (fun j ↦ (fun y ↦ z y t₁) (gridCenter xR J j.val)) i| ≤ _
        rw [avgOp_gridNode_eq_contAvgOp J m a2 hh (periodic_deriv (hz_per t₁ ht₁_mem).1),
          stagDiffCellToNodeOp_gridCenter_eq_contStagDiffOp J m hh (hz_per t₁ ht₁_mem).1]
        exact hStag hh_pos (hz_per t₁ ht₁_mem).2 fun t _ ↦ hz_bnd t t₁ ht₁_mem
      exact (gridNormSq_le_xR_mul_sq J hxR.le hh hpt).trans_eq
        (by rw [mul_pow, mul_pow, ← pow_mul, mul_comm s 2]; ring)
    have hv₄_le : gridNormSq h v₄ ≤ Rb ^ 2 * xR * (Mu * Mct + Mu * Lcx) ^ 2 * dt ^ 2 := by
      have hpt : ∀ i : ZMod J, |duc_x0 i - duc_x1 i| ≤ (Mu * Mct + Mu * Lcx) * dt := fun i ↦ by
        dsimp only [duc_x0, duc_x1]
        set x := gridNode xR J i.val
        have hd0 : deriv (fun y ↦ u y * c y t₀) x =
            deriv u x * c x t₀ + u x * deriv (fun y ↦ c y t₀) x :=
          deriv_mul (hu_cd.differentiable (by simp)).differentiableAt
            (hc_cd0.differentiable (by simp)).differentiableAt
        have hd1 : deriv (fun y ↦ u y * c y t₁) x =
            deriv u x * c x t₁ + u x * deriv (fun y ↦ c y t₁) x :=
          deriv_mul (hu_cd.differentiable (by simp)).differentiableAt
            (hc_cd1.differentiable (by simp)).differentiableAt
        have hc_diff : |c x t₀ - c x t₁| ≤ Mct * dt := by
          have hb := abs_sub_le_of_deriv_le_on_Icc (fun t ht ↦ (hc_tcd x t ht).of_le
            (by norm_num)) (hc_t1 x) ht₀_mem ht₁_mem
          rw [abs_sub_comm, ht₁_eq, add_sub_cancel_left, abs_of_pos hdt_pos, ← ht₁_eq] at hb
          exact hb
        have hcx_diff : |deriv (fun y ↦ c y t₀) x - deriv (fun y ↦ c y t₁) x| ≤ Lcx * dt := by
          have hb := hcx_lip x t₀ ht₀_mem t₁ ht₁_mem
          rw [ht₁_eq, sub_add_cancel_left, abs_neg, abs_of_pos hdt_pos, ← ht₁_eq] at hb
          exact hb
        have h1 : |deriv u x * (c x t₀ - c x t₁)| ≤ Mu * (Mct * dt) := by
          rw [abs_mul]; exact mul_le_mul (hLu'_bnd x) hc_diff (abs_nonneg _) hMu_nn
        have h2 : |u x * (deriv (fun y ↦ c y t₀) x - deriv (fun y ↦ c y t₁) x)| ≤
            Mu * (Lcx * dt) := by
          rw [abs_mul]; exact mul_le_mul (hLu_bnd x) hcx_diff (abs_nonneg _) hMu_nn
        rw [hd0, hd1, show deriv u x * c x t₀ + u x * deriv (fun y ↦ c y t₀) x -
            (deriv u x * c x t₁ + u x * deriv (fun y ↦ c y t₁) x) =
            deriv u x * (c x t₀ - c x t₁) +
              u x * (deriv (fun y ↦ c y t₀) x - deriv (fun y ↦ c y t₁) x) by ring]
        exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
      exact ((gridNormSq_avgOp_le_upperRadius_sq_mul_gridNormSq J m a2 hh_pos.le _).trans
        (mul_le_mul_of_nonneg_left (gridNormSq_le_xR_mul_sq J hxR.le hh hpt)
          (sq_nonneg _))).trans_eq (by dsimp only [Rb]; ring)
    have hv₅_le : gridNormSq h v₅ ≤ (Rb / Ra) ^ 2 * xR * (Cnode * Muc) ^ 2 * h ^ (2 * s) := by
      have hpt : ∀ i : ZMod J, |e_uc i| ≤ Cnode * Muc * h ^ s := fun i ↦ by
        dsimp only [e_uc, Pi.sub_apply, duc_x0, uGrid, cGrid]
        change |avgOp J mStar a2Star
            (fun j ↦ deriv (fun y ↦ u y * c y t₀) (gridNode xR J j.val)) i -
          nodeDiffOp J mStar h (fun j ↦ (fun y ↦ u y * c y t₀) (gridNode xR J j.val)) i| ≤ _
        rw [avgOp_gridNode_eq_contAvgOp J mStar a2Star hh (periodic_deriv huc_per0),
          nodeDiffOp_gridNode_eq_contNodeDiffOp J mStar hh huc_per0]
        exact hNode hh_pos huc_cd0 fun y _ ↦ iteratedDeriv_mul_le_of_bounds hu_cd hc_cd0
          hMu_nn hMc_nn (fun k hk ↦ hu_bnd k hk y) (fun k hk ↦ hc_bnd k hk y t₀ ht₀_mem)
      have h2 := (gridNormSq_avgInvOp_le J hmStar hh_pos.le e_uc).trans
        (mul_le_mul_of_nonneg_left (gridNormSq_le_xR_mul_sq J hxR.le hh hpt) (sq_nonneg _))
      exact ((gridNormSq_avgOp_le_upperRadius_sq_mul_gridNormSq J m a2 hh_pos.le _).trans
        (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))).trans_eq
        (by dsimp only [Rb, Ra]; rw [mul_pow, mul_pow, ← pow_mul, mul_comm s 2]; ring)
    have hcomb := (gridNormSq_five_comb_le hh_pos.le v₁ v₂ v₃ v₄ v₅).trans
      (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (add_le_add (add_le_add hv₁_le hv₂_le) hv₃_le) hv₄_le) hv₅_le)
        (by norm_num))
    rw [← hR1_eq, show 5 * (Rb ^ 2 * xR * (Mctt / 2) ^ 2 * dt ^ 2 +
        Rb ^ 2 * xR * (Mphitt / 2) ^ 2 * dt ^ 2 + xR * (Cstag * Mz) ^ 2 * h ^ (2 * s) +
        Rb ^ 2 * xR * (Mu * Mct + Mu * Lcx) ^ 2 * dt ^ 2 +
        (Rb / Ra) ^ 2 * xR * (Cnode * Muc) ^ 2 * h ^ (2 * s)) =
      K_h * h ^ (2 * s) + K_t * dt ^ 2 by dsimp only [K_h, K_t]; ring] at hcomb
    have hKh := mul_le_mul_of_nonneg_right (le_max_left K_h K_t) (pow_nonneg hh_pos.le (2 * s))
    have hKt := mul_le_mul_of_nonneg_right (le_max_right K_h K_t) (sq_nonneg dt)
    dsimp only [K₁]; linarith
  · set tk := (k : ℝ) * dt
    have htk_mem : tk ∈ Set.Icc 0 T := ⟨mul_nonneg (Nat.cast_nonneg k) hdt_pos.le,
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hdt_pos.le).trans hNdt⟩
    have hc_per_k := (hc_per tk htk_mem).1
    have hpt : ∀ i : ZMod J,
        |periodicResidual2 m a2 h (fun j ↦ D (gridCenter xR J j.val))
            (fun j ↦ c (gridNode xR J j.val) tk) (fun j ↦ z (gridCenter xR J j.val) tk) i| ≤
          Cstag * Mc * h ^ s := fun i ↦ by
      rw [periodicResidual2_apply, Pi.add_apply]
      have hz_eq : (fun j : ZMod J ↦ z (gridCenter xR J j.val) tk / D (gridCenter xR J j.val)) =
          -(fun j : ZMod J ↦ deriv (fun y ↦ c y tk) (gridCenter xR J j.val)) := by
        ext j; simp only [Pi.neg_apply]; rw [hpde2 _ tk htk_mem]; ring
      rw [hz_eq, map_neg, Pi.neg_apply,
        stagDiffNodeToCellOp_gridNode_eq_contStagDiffOp J m hh hc_per_k,
        avgOp_gridCenter_eq_contAvgOp J m a2 hh (periodic_deriv hc_per_k), ← abs_neg,
        show -(contStagDiffOp m (fun y ↦ c y tk) h (gridCenter xR J i.val) +
            -contAvgOp m a2 (deriv fun w ↦ c w tk) h (gridCenter xR J i.val)) =
          contAvgOp m a2 (deriv fun w ↦ c w tk) h (gridCenter xR J i.val) -
            contStagDiffOp m (fun y ↦ c y tk) h (gridCenter xR J i.val) by ring]
      exact hStag hh_pos (hc_per tk htk_mem).2 fun t _ ↦ hc_bnd (s + 1) le_rfl t tk htk_mem
    exact (gridNormSq_le_xR_mul_sq J hxR.le hh hpt).trans_eq
      (by dsimp only [K₂]; rw [mul_pow, mul_pow, ← pow_mul, mul_comm s 2]; ring)

end ConvergenceTheorem

end Papers.arxiv_2507_06551
