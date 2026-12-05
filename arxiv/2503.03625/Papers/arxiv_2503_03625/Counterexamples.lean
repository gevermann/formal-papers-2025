module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasia Georgiou, Daniel Jungen, Luise
   Kaven, Verena Hunstig, Constantine Frangakis, Ioannis Kevrekidis, Alexander Mitsos,
   "Deterministic Global Optimization of the Acquisition Function in Bayesian Optimization: To
   Do or Not To Do?", arXiv:2503.03625, https://arxiv.org/abs/2503.03625. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_03625.Defs
public import Papers.arxiv_2503_03625.Benchmarks
public import Papers.arxiv_2503_03625.ConditionalLogistic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Counterexamples and Sharp Repairs for Compiled-Source Discrepancies

This module provides compiling counterexamples on the genuine carriers defined in
`Papers.arxiv_2503_03625.Defs`, `Benchmarks`, and `ConditionalLogistic`, together with sharp
repairs, for four mathematical discrepancies in `main_arXiv.tex`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Erratum 1 (4D Hartmann claimed global minimum, `sec:4d_hartmann`)**:
  `hartmann4ClaimedMinPt`, `hartmann4BetterPt`, `hartmann4ClaimedMinPt_mem_domain`,
  `hartmann4BetterPt_mem_domain`, `hartmann4D_claimedMinPt_gt`, `hartmann4D_betterPt_lt`,
  `not_isOuterMinimizer_hartmann4ClaimedMinPt`, and `hartmann4D_outerMinimizer_lt`.
- **Erratum 2 (missing `|f^{*,t-1}|` in `TC-2.2`, `eq:termination_critereon`)**:
  `tc22Paper_rel_branch_false_of_nonpos`, `tc22Paper_eq_abs_only_of_nonpos`,
  `tc22_repaired_strictly_weaker_of_neg`, `mullerBrown_tc22_counterexample`,
  `mbPerturbedPt`, `mbPerturbedPt_mem_domain`, `mbCounterexampleSeq`,
  `mullerBrown_tc22_and_termination_counterexample`, and `satisfiesTC22_of_eq_of_ne_zero`.
- **Erratum 3 (Kandasamy 2D endpoint values, `sec:muller_brown_potential`)**:
  `kandasamyKappa_2D_one_bounds`, `kandasamyKappa_2D_thirty_bounds`,
  `kandasamyKappa_2D_sq_bounds`, and `kandasamyKappa_2D_ne_prose`.
- **Erratum 4 (finite-sample existence and expectation of `hat_α^{cMLE}`, `sec:stats_proof`)**:
  `Ω₂`, `sampleWeight`, `twoDatasetScore`, `exists_separated_no_finite_cMLE`, `NonSeparated`,
  `exactCMLE`, `nonSeparated_unique_root`, and `condExp_exactCMLE_eq_and_neg`.
-/

public section

open Finset Matrix Real Set
open scoped Topology

namespace Papers.arxiv_2503_03625

/-! ### Private Exponential & Finite-Sum Helpers -/

private lemma exp_le_taylor5 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp x ≤
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 * 6 / 600 := by
  have h := Real.exp_bound' h0 h1 (n := 5) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  linarith

private lemma taylor7_le_exp {x : ℝ} (h0 : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 ≤
      Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg h0 7
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  linarith

private lemma exp_le_of_le_neg {y t c : ℝ} (ht : 0 ≤ t) (hy : y ≤ -t)
    (hc : (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 / 720)⁻¹ ≤ c) :
    Real.exp y ≤ c := by
  have hpos : 0 < 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 / 720 := by
    positivity
  calc
    Real.exp y ≤ Real.exp (-t) := Real.exp_le_exp.mpr hy
    _ = (Real.exp t)⁻¹ := Real.exp_neg t
    _ ≤ (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 / 720)⁻¹ :=
      inv_anti₀ hpos (taylor7_le_exp ht)
    _ ≤ c := hc

private lemma ge_exp_of_le_neg_div {y s c : ℝ} (k : ℕ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hy : -(k : ℝ) * s ≤ y)
    (hc : c ≤ ((1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24 + s ^ 5 * 6 / 600) ^ k)⁻¹) :
    c ≤ Real.exp y := by
  have hbase : Real.exp s ≤
      1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24 + s ^ 5 * 6 / 600 :=
    exp_le_taylor5 hs0 hs1
  have hpow : Real.exp ((k : ℝ) * s) ≤
      (1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24 + s ^ 5 * 6 / 600) ^ k := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_nonneg s) hbase k
  calc
    c ≤ ((1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24 + s ^ 5 * 6 / 600) ^ k)⁻¹ := hc
    _ ≤ (Real.exp ((k : ℝ) * s))⁻¹ := inv_anti₀ (Real.exp_pos _) hpow
    _ = Real.exp (-((k : ℝ) * s)) := (Real.exp_neg _).symm
    _ = Real.exp (-(k : ℝ) * s) := by ring_nf
    _ ≤ Real.exp y := Real.exp_le_exp.mpr hy

private lemma ge_exp_of_le_pos {y t c : ℝ} (ht : 0 ≤ t) (hy : t ≤ y)
    (hc : c ≤ 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 / 720) :
    c ≤ Real.exp y :=
  le_trans hc (le_trans (taylor7_le_exp ht) (Real.exp_le_exp.mpr hy))

private lemma exp_le_of_le_unit {y t c : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hy : y ≤ t)
    (hc : 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 * 6 / 600 ≤ c) :
    Real.exp y ≤ c :=
  le_trans (Real.exp_le_exp.mpr hy) (le_trans (exp_le_taylor5 ht0 ht1) hc)

/-! ### 1. Erratum 1: 4D Hartmann Claimed Global Minimizer (`sec:4d_hartmann`) -/

/-- Point `(0.1146, 0.5556, 0.8525, 0.8525)` claimed as the global minimizer of `hartmann4D` in
`sec:4d_hartmann` (L1368). -/
def hartmann4ClaimedMinPt : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![0.1146, 0.5556, 0.8525, 0.8525]

/-- Unfolding lemma for `hartmann4ClaimedMinPt`. -/
lemma hartmann4ClaimedMinPt_def :
    hartmann4ClaimedMinPt = WithLp.toLp 2 ![0.1146, 0.5556, 0.8525, 0.8525] := by
  rfl

/-- Standard global minimizer `(0.1873, 0.1906, 0.5566, 0.2647)` of the unnormalized 4D Hartmann
function (`≈ -3.7297`). -/
def hartmann4BetterPt : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![0.1873, 0.1906, 0.5566, 0.2647]

/-- Unfolding lemma for `hartmann4BetterPt`. -/
lemma hartmann4BetterPt_def :
    hartmann4BetterPt = WithLp.toLp 2 ![0.1873, 0.1906, 0.5566, 0.2647] := by
  rfl

/-- `hartmann4ClaimedMinPt` lies in the 4D Hartmann search box `[0, 1]^4`. -/
theorem hartmann4ClaimedMinPt_mem_domain : hartmann4ClaimedMinPt ∈ hartmann4DDomain := by
  rw [hartmann4DDomain_def, mem_boxDomain_iff]
  intro i
  rw [hartmann4DLower_def, hartmann4DUpper_def, hartmann4ClaimedMinPt_def]
  fin_cases i <;> simp only [PiLp.zero_apply] <;> norm_num

/-- `hartmann4BetterPt` lies in the 4D Hartmann search box `[0, 1]^4`. -/
theorem hartmann4BetterPt_mem_domain : hartmann4BetterPt ∈ hartmann4DDomain := by
  rw [hartmann4DDomain_def, mem_boxDomain_iff]
  intro i
  rw [hartmann4DLower_def, hartmann4DUpper_def, hartmann4BetterPt_def]
  fin_cases i <;> simp only [PiLp.zero_apply] <;> norm_num

/-- Verified lower bound `(-1.2 : ℝ) < hartmann4D hartmann4ClaimedMinPt` (true value
`≈ -1.1552`), refuting the paper's reported value `≈ -3.3224`. -/
theorem hartmann4D_claimedMinPt_gt : (-1.2 : ℝ) < hartmann4D hartmann4ClaimedMinPt := by
  rw [hartmann4D_def, Fin.sum_univ_four]
  simp only [Fin.sum_univ_four, hartmann4Alpha_def, hartmann4A_def, hartmann4P_def,
    hartmann4ClaimedMinPt_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, WithLp.ofLp_toLp]
  have h0 :
      Real.exp (-(10 * (0.1146 - 0.1312) ^ 2 + 3 * (0.5556 - 0.1696) ^ 2 +
        17 * (0.8525 - 0.5569) ^ 2 + 3.5 * (0.8525 - 0.0124) ^ 2)) ≤ 0.015 :=
    exp_le_of_le_neg (t := 4.4) (by norm_num) (by norm_num) (by norm_num)
  have h1 :
      Real.exp (-(0.05 * (0.1146 - 0.2329) ^ 2 + 10 * (0.5556 - 0.4135) ^ 2 +
        17 * (0.8525 - 0.8307) ^ 2 + 0.1 * (0.8525 - 0.3736) ^ 2)) ≤ 0.793 :=
    exp_le_of_le_neg (t := 0.233) (by norm_num) (by norm_num) (by norm_num)
  have h2 :
      Real.exp (-(3 * (0.1146 - 0.2348) ^ 2 + 3.5 * (0.5556 - 0.1451) ^ 2 +
        1.7 * (0.8525 - 0.3522) ^ 2 + 10 * (0.8525 - 0.2883) ^ 2)) ≤ 0.017 :=
    exp_le_of_le_neg (t := 4.24) (by norm_num) (by norm_num) (by norm_num)
  have h3 :
      Real.exp (-(17 * (0.1146 - 0.4047) ^ 2 + 8 * (0.5556 - 0.8828) ^ 2 +
        0.05 * (0.8525 - 0.8732) ^ 2 + 10 * (0.8525 - 0.5743) ^ 2)) ≤ 0.0487 :=
    exp_le_of_le_neg (t := 3.06) (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- Verified upper bound `hartmann4D hartmann4BetterPt < -3.72` (true value `≈ -3.7297`),
showing the true minimum on `[0, 1]^4` is strictly below `-3.3224`. -/
theorem hartmann4D_betterPt_lt : hartmann4D hartmann4BetterPt < -3.72 := by
  rw [hartmann4D_def, Fin.sum_univ_four]
  simp only [Fin.sum_univ_four, hartmann4Alpha_def, hartmann4A_def, hartmann4P_def,
    hartmann4BetterPt_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, WithLp.ofLp_toLp]
  have h0 :
      0.7744 ≤ Real.exp (-(10 * (0.1873 - 0.1312) ^ 2 + 3 * (0.1906 - 0.1696) ^ 2 +
        17 * (0.5566 - 0.5569) ^ 2 + 3.5 * (0.2647 - 0.0124) ^ 2)) :=
    ge_exp_of_le_neg_div 1 (s := 0.2556) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 :
      0.1693 ≤ Real.exp (-(0.05 * (0.1873 - 0.2329) ^ 2 + 10 * (0.1906 - 0.4135) ^ 2 +
        17 * (0.5566 - 0.8307) ^ 2 + 0.1 * (0.2647 - 0.3736) ^ 2)) :=
    ge_exp_of_le_neg_div 2 (s := 0.8877) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 :
      0.9133 ≤ Real.exp (-(3 * (0.1873 - 0.2348) ^ 2 + 3.5 * (0.1906 - 0.1451) ^ 2 +
        1.7 * (0.5566 - 0.3522) ^ 2 + 10 * (0.2647 - 0.2883) ^ 2)) :=
    ge_exp_of_le_neg_div 1 (s := 0.09061) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 :
      0.0036 ≤ Real.exp (-(17 * (0.1873 - 0.4047) ^ 2 + 8 * (0.1906 - 0.8828) ^ 2 +
        0.05 * (0.5566 - 0.8732) ^ 2 + 10 * (0.2647 - 0.5743) ^ 2)) :=
    ge_exp_of_le_neg_div 8 (s := 0.7001) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- `hartmann4ClaimedMinPt` is NOT an outer minimizer of `hartmann4D` on `[0, 1]^4`. -/
theorem not_isOuterMinimizer_hartmann4ClaimedMinPt :
    ¬ IsOuterMinimizer hartmann4D hartmann4DLower hartmann4DUpper hartmann4ClaimedMinPt := by
  intro hmin
  have hmem : hartmann4BetterPt ∈ boxDomain hartmann4DLower hartmann4DUpper := by
    rw [← hartmann4DDomain_def]
    exact hartmann4BetterPt_mem_domain
  have hle : hartmann4D hartmann4ClaimedMinPt ≤ hartmann4D hartmann4BetterPt := by
    rw [isOuterMinimizer_iff] at hmin
    exact hmin.2 hartmann4BetterPt hmem
  linarith [hartmann4D_claimedMinPt_gt, hartmann4D_betterPt_lt]

/-- Sharp repair for Erratum 1: every true outer minimizer of `hartmann4D` on `[0, 1]^4` has
objective value strictly less than `-3.72`. -/
theorem hartmann4D_outerMinimizer_lt {xStar : EuclideanSpace ℝ (Fin 4)}
    (hx : IsOuterMinimizer hartmann4D hartmann4DLower hartmann4DUpper xStar) :
    hartmann4D xStar < -3.72 := by
  have hmem : hartmann4BetterPt ∈ boxDomain hartmann4DLower hartmann4DUpper := by
    rw [← hartmann4DDomain_def]
    exact hartmann4BetterPt_mem_domain
  rw [isOuterMinimizer_iff] at hx
  exact lt_of_le_of_lt (hx.2 hartmann4BetterPt hmem) hartmann4D_betterPt_lt

/-! ### 2. Erratum 2: Missing Absolute Value in `TC-2.2` (`eq:termination_critereon`) -/

/-- Whenever `bestObservedValue f x ht ≤ 0`, the relative branch of the verbatim paper
criterion `SatisfiesTC22Paper` is unconditionally `False`. -/
theorem tc22Paper_rel_branch_false_of_nonpos {d : ℕ} (tol : TerminationTolerances)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d))
    {t : ℕ} (ht : 0 < t) (hnonpos : bestObservedValue f x ht ≤ 0) :
    ¬ (|f (x t) - bestObservedValue f x ht| < tol.εfr * bestObservedValue f x ht) := by
  intro hlt
  have hprod : tol.εfr * bestObservedValue f x ht ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos tol.εfr_pos.le hnonpos
  linarith [abs_nonneg (f (x t) - bestObservedValue f x ht)]

/-- Whenever `bestObservedValue f x ht ≤ 0`, `SatisfiesTC22Paper` collapses entirely to the
absolute tolerance branch `|f (x t) - bestObservedValue f x ht| < tol.εfa`. -/
theorem tc22Paper_eq_abs_only_of_nonpos {d : ℕ} (tol : TerminationTolerances)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d))
    {t : ℕ} (ht : 0 < t) (hnonpos : bestObservedValue f x ht ≤ 0) :
    SatisfiesTC22Paper tol f x ht ↔ |f (x t) - bestObservedValue f x ht| < tol.εfa := by
  rw [satisfiesTC22Paper_iff]
  constructor
  · rintro (hrel | habs)
    · exact False.elim (tc22Paper_rel_branch_false_of_nonpos tol f x ht hnonpos hrel)
    · exact habs
  · exact Or.inr

/-- General separation theorem: whenever `bestObservedValue f x ht ≤ 0` and
`tol.εfa ≤ |f (x t) - bestObservedValue f x ht| < tol.εfr * |bestObservedValue f x ht|`,
the repaired `SatisfiesTC22` holds while the verbatim `SatisfiesTC22Paper` fails. -/
theorem tc22_repaired_strictly_weaker_of_neg {d : ℕ} (tol : TerminationTolerances)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d))
    {t : ℕ} (ht : 0 < t)
    (hfa : tol.εfa ≤ |f (x t) - bestObservedValue f x ht|)
    (hfr : |f (x t) - bestObservedValue f x ht| < tol.εfr * |bestObservedValue f x ht|)
    (hnonpos : bestObservedValue f x ht ≤ 0) :
    SatisfiesTC22 tol f x ht ∧ ¬ SatisfiesTC22Paper tol f x ht := by
  refine ⟨?_, ?_⟩
  · rw [satisfiesTC22_iff]
    exact Or.inl hfr
  · rw [tc22Paper_eq_abs_only_of_nonpos tol f x ht hnonpos]
    exact not_lt.mpr hfa

/-- Baseline Müller-Brown termination tolerances `(0.001, 0.05, 0.01, 0.5)` from
`tab:testcase-setup-table`. -/
def mbTerminationTolerances : TerminationTolerances where
  εx1 := 0.001
  εx2 := 0.05
  εfr := 0.01
  εfa := 0.5
  εx1_pos := by norm_num
  εx1_lt_εx2 := by norm_num
  εfr_pos := by norm_num
  εfa_pos := by norm_num

@[simp] lemma mbTerminationTolerances_εx1 : mbTerminationTolerances.εx1 = 0.001 := by rfl
@[simp] lemma mbTerminationTolerances_εx2 : mbTerminationTolerances.εx2 = 0.05 := by rfl
@[simp] lemma mbTerminationTolerances_εfr : mbTerminationTolerances.εfr = 0.01 := by rfl
@[simp] lemma mbTerminationTolerances_εfa : mbTerminationTolerances.εfa = 0.5 := by rfl

/-- On the paper's baseline Müller-Brown benchmark, the relative tolerance threshold
`εfr * |U(x*)|` exceeds `εfa = 0.5`. -/
theorem mullerBrown_rel_tol_exceeds_abs_tol :
    mbTerminationTolerances.εfa <
      mbTerminationTolerances.εfr * |mullerBrownPotential mbGlobalMinPt| := by
  have hlt := mullerBrownPotential_globalMinPt_lt
  have habs : (146 : ℝ) < |mullerBrownPotential mbGlobalMinPt| := by
    rw [abs_of_neg (by linarith)]
    linarith
  simp only [mbTerminationTolerances_εfa, mbTerminationTolerances_εfr]
  linarith

/-- Concrete counterexample on the baseline Müller-Brown problem (`tab:testcase-setup-table`):
via intermediate value along the segment from `mbGlobalMinPt` to `mbLocalMinPt1`, there exists an
iterate sequence inside `mullerBrownDomain` where repaired `SatisfiesTC22` holds while verbatim
`SatisfiesTC22Paper` fails. -/
theorem mullerBrown_tc22_counterexample :
    ∃ x : ℕ → EuclideanSpace ℝ (Fin 2),
      x 0 ∈ mullerBrownDomain ∧ x 1 ∈ mullerBrownDomain ∧
      SatisfiesTC22 mbTerminationTolerances mullerBrownPotential x (Nat.zero_lt_succ 0) ∧
      ¬ SatisfiesTC22Paper
        mbTerminationTolerances mullerBrownPotential x (Nat.zero_lt_succ 0) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ (1 - s) • mbGlobalMinPt + s • mbLocalMinPt1
  have hcont : Continuous (fun s ↦ mullerBrownPotential (γ s)) :=
    continuous_mullerBrownPotential.comp
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
  have h0_lt : mullerBrownPotential (γ 0) < -146 := by
    simpa [γ] using mullerBrownPotential_globalMinPt_lt
  have h1_gt : -109 < mullerBrownPotential (γ 1) := by
    simpa [γ] using mullerBrownPotential_localMinPt1_gt
  have hivt : mullerBrownPotential mbGlobalMinPt + 1 ∈
      Set.Icc (mullerBrownPotential (γ 0)) (mullerBrownPotential (γ 1)) := by
    have hγ0 : γ 0 = mbGlobalMinPt := by simp [γ]
    have hmb0 : mullerBrownPotential mbGlobalMinPt < -146 := mullerBrownPotential_globalMinPt_lt
    rw [hγ0]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨s, hs, hsval⟩ :=
    intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hcont.continuousOn hivt
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ if k = 0 then mbGlobalMinPt else γ s
  have hx0_mem : x 0 ∈ mullerBrownDomain := by
    simpa [x] using mbGlobalMinPt_mem_domain
  have hx1_mem : x 1 ∈ mullerBrownDomain := by
    rw [mullerBrownDomain_def, mem_boxDomain_iff]
    intro i
    have h0m : mbGlobalMinPt ∈ boxDomain mullerBrownLower mullerBrownUpper := by
      rw [← mullerBrownDomain_def]; exact mbGlobalMinPt_mem_domain
    have h1m : mbLocalMinPt1 ∈ boxDomain mullerBrownLower mullerBrownUpper := by
      rw [← mullerBrownDomain_def]; exact mbLocalMinPt1_mem_domain
    rw [mem_boxDomain_iff] at h0m h1m
    have hs0 : 0 ≤ s := hs.1
    have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    simp only [x, Nat.one_ne_zero, ↓reduceIte, γ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    constructor <;> nlinarith [(h0m i).1, (h0m i).2, (h1m i).1, (h1m i).2]
  have hbest : bestObservedValue mullerBrownPotential x (Nat.zero_lt_succ 0) =
      mullerBrownPotential mbGlobalMinPt := by
    simp [bestObservedValue_def, x]
  have hdiff : |mullerBrownPotential (x 1) -
      bestObservedValue mullerBrownPotential x (Nat.zero_lt_succ 0)| = 1 := by
    simp only [x, Nat.one_ne_zero, ↓reduceIte, hbest, hsval, add_sub_cancel_left, abs_one]
  have hnonpos : bestObservedValue mullerBrownPotential x (Nat.zero_lt_succ 0) ≤ 0 := by
    rw [hbest]; linarith [mullerBrownPotential_globalMinPt_lt]
  have hrel_bound : (146 : ℝ) <
      |bestObservedValue mullerBrownPotential x (Nat.zero_lt_succ 0)| := by
    rw [hbest, abs_of_neg (by linarith [mullerBrownPotential_globalMinPt_lt])]
    linarith [mullerBrownPotential_globalMinPt_lt]
  have hsep := tc22_repaired_strictly_weaker_of_neg mbTerminationTolerances
    mullerBrownPotential x (Nat.zero_lt_succ 0)
    (by rw [hdiff, mbTerminationTolerances_εfa]; norm_num)
    (by rw [hdiff, mbTerminationTolerances_εfr]; linarith)
    hnonpos
  exact ⟨x, hx0_mem, hx1_mem, hsep.1, hsep.2⟩

/-- Explicit perturbed point `(-0.5282, 1.4417)` at Euclidean distance `0.03` from
`mbGlobalMinPt` inside `mullerBrownDomain`. -/
def mbPerturbedPt : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-0.5282, 1.4417]

/-- Unfolding lemma for `mbPerturbedPt`. -/
lemma mbPerturbedPt_def :
    mbPerturbedPt = WithLp.toLp 2 ![-0.5282, 1.4417] := by
  rfl

/-- `mbPerturbedPt` lies in `mullerBrownDomain`. -/
theorem mbPerturbedPt_mem_domain : mbPerturbedPt ∈ mullerBrownDomain := by
  rw [mullerBrownDomain_def, mem_boxDomain_iff]
  intro i
  rw [mullerBrownLower_def, mullerBrownUpper_def, mbPerturbedPt_def]
  fin_cases i <;> norm_num

/-- Two-point Müller-Brown iterate sequence starting at `mbGlobalMinPt` (`k = 0`) and stepping
to `mbPerturbedPt` (`k ≥ 1`). -/
def mbCounterexampleSeq (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  if k = 0 then mbGlobalMinPt else mbPerturbedPt

/-- Unfolding lemma for `mbCounterexampleSeq`. -/
lemma mbCounterexampleSeq_def (k : ℕ) :
    mbCounterexampleSeq k = if k = 0 then mbGlobalMinPt else mbPerturbedPt := by
  rfl

private lemma norm_mbPerturbedPt_sub_globalMinPt :
    ‖mbPerturbedPt - mbGlobalMinPt‖ = (0.03 : ℝ) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, PiLp.sub_apply, PiLp.sub_apply,
    mbPerturbedPt_def, mbGlobalMinPt_def, Real.norm_eq_abs, Real.norm_eq_abs]
  have h0a : (WithLp.toLp 2 ![-0.5282, 1.4417] : EuclideanSpace ℝ (Fin 2)) 0 = -0.5282 := rfl
  have h0b : (WithLp.toLp 2 ![-0.5582, 1.4417] : EuclideanSpace ℝ (Fin 2)) 0 = -0.5582 := rfl
  have h1a : (WithLp.toLp 2 ![-0.5282, 1.4417] : EuclideanSpace ℝ (Fin 2)) 1 = 1.4417 := rfl
  have h1b : (WithLp.toLp 2 ![-0.5582, 1.4417] : EuclideanSpace ℝ (Fin 2)) 1 = 1.4417 := rfl
  rw [h0a, h0b, h1a, h1b]
  have hsq : |-0.5282 - -0.5582| ^ 2 + |1.4417 - 1.4417| ^ 2 = (0.03 : ℝ) ^ 2 := by
    norm_num
  rw [hsq, Real.sqrt_sq (by norm_num)]

private lemma mullerBrownPotential_globalMinPt_bounds :
    (-146.8 : ℝ) < mullerBrownPotential mbGlobalMinPt ∧
      mullerBrownPotential mbGlobalMinPt < (-146.65 : ℝ) := by
  rw [mullerBrownPotential_def, Fin.sum_univ_four]
  simp only [mbA_def, mba_def, mbb_def, mbc_def, mbW1_def, mbW2_def, mbGlobalMinPt_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, WithLp.ofLp_toLp]
  constructor
  · have h0 :
        Real.exp (-1 * (-0.5582 - 1) ^ 2 + 0 * (-0.5582 - 1) * (1.4417 - 0) +
          -10 * (1.4417 - 0) ^ 2) ≤ 0.00001 :=
      exp_le_of_le_neg (t := 20) (by norm_num) (by norm_num) (by norm_num)
    have h1 :
        Real.exp (-1 * (-0.5582 - 0) ^ 2 + 0 * (-0.5582 - 0) * (1.4417 - 0.5) +
          -10 * (1.4417 - 0.5) ^ 2) ≤ 0.0006 :=
      exp_le_of_le_neg (t := 9.17) (by norm_num) (by norm_num) (by norm_num)
    have h2 :
        Real.exp (-6.5 * (-0.5582 - -0.5) ^ 2 + 11 * (-0.5582 - -0.5) * (1.4417 - 1.5) +
          -6.5 * (1.4417 - 1.5) ^ 2) ≤ 0.9933 :=
      exp_le_of_le_neg (t := 0.00678) (by norm_num) (by norm_num) (by norm_num)
    have h3 :
        1.47739 ≤ Real.exp (0.7 * (-0.5582 - -1) ^ 2 +
          0.6 * (-0.5582 - -1) * (1.4417 - 1) + 0.7 * (1.4417 - 1) ^ 2) :=
      ge_exp_of_le_pos (t := 0.39028) (by norm_num) (by norm_num) (by norm_num)
    linarith
  · have h0 : 0 < Real.exp (-1 * (-0.5582 - 1) ^ 2 + 0 * (-0.5582 - 1) * (1.4417 - 0) +
        -10 * (1.4417 - 0) ^ 2) := Real.exp_pos _
    have h1 : 0 < Real.exp (-1 * (-0.5582 - 0) ^ 2 + 0 * (-0.5582 - 0) * (1.4417 - 0.5) +
        -10 * (1.4417 - 0.5) ^ 2) := Real.exp_pos _
    have h2 :
        0.9932 ≤ Real.exp (-6.5 * (-0.5582 - -0.5) ^ 2 +
          11 * (-0.5582 - -0.5) * (1.4417 - 1.5) + -6.5 * (1.4417 - 1.5) ^ 2) :=
      ge_exp_of_le_neg_div 1 (s := 0.0068) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h3 :
        Real.exp (0.7 * (-0.5582 - -1) ^ 2 + 0.6 * (-0.5582 - -1) * (1.4417 - 1) +
          0.7 * (1.4417 - 1) ^ 2) ≤ 1.478 :=
      exp_le_of_le_unit (t := 0.3905) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith

private lemma mullerBrownPotential_perturbedPt_bounds :
    (-145.75 : ℝ) < mullerBrownPotential mbPerturbedPt ∧
      mullerBrownPotential mbPerturbedPt < (-145.65 : ℝ) := by
  rw [mullerBrownPotential_def, Fin.sum_univ_four]
  simp only [mbA_def, mba_def, mbb_def, mbc_def, mbW1_def, mbW2_def, mbPerturbedPt_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, WithLp.ofLp_toLp]
  constructor
  · have h0 :
        Real.exp (-1 * (-0.5282 - 1) ^ 2 + 0 * (-0.5282 - 1) * (1.4417 - 0) +
          -10 * (1.4417 - 0) ^ 2) ≤ 0.00001 :=
      exp_le_of_le_neg (t := 20) (by norm_num) (by norm_num) (by norm_num)
    have h1 :
        Real.exp (-1 * (-0.5282 - 0) ^ 2 + 0 * (-0.5282 - 0) * (1.4417 - 0.5) +
          -10 * (1.4417 - 0.5) ^ 2) ≤ 0.0006 :=
      exp_le_of_le_neg (t := 9.14) (by norm_num) (by norm_num) (by norm_num)
    have h2 :
        Real.exp (-6.5 * (-0.5282 - -0.5) ^ 2 + 11 * (-0.5282 - -0.5) * (1.4417 - 1.5) +
          -6.5 * (1.4417 - 1.5) ^ 2) ≤ 0.99092 :=
      exp_le_of_le_neg (t := 0.00917) (by norm_num) (by norm_num) (by norm_num)
    have h3 :
        1.5180 ≤ Real.exp (0.7 * (-0.5282 - -1) ^ 2 +
          0.6 * (-0.5282 - -1) * (1.4417 - 1) + 0.7 * (1.4417 - 1) ^ 2) :=
      ge_exp_of_le_pos (t := 0.4174) (by norm_num) (by norm_num) (by norm_num)
    linarith
  · have h0 : 0 < Real.exp (-1 * (-0.5282 - 1) ^ 2 + 0 * (-0.5282 - 1) * (1.4417 - 0) +
        -10 * (1.4417 - 0) ^ 2) := Real.exp_pos _
    have h1 : 0 < Real.exp (-1 * (-0.5282 - 0) ^ 2 + 0 * (-0.5282 - 0) * (1.4417 - 0.5) +
        -10 * (1.4417 - 0.5) ^ 2) := Real.exp_pos _
    have h2 :
        0.99085 ≤ Real.exp (-6.5 * (-0.5282 - -0.5) ^ 2 +
          11 * (-0.5282 - -0.5) * (1.4417 - 1.5) + -6.5 * (1.4417 - 1.5) ^ 2) :=
      ge_exp_of_le_neg_div 1 (s := 0.00918) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h3 :
        Real.exp (0.7 * (-0.5282 - -1) ^ 2 + 0.6 * (-0.5282 - -1) * (1.4417 - 1) +
          0.7 * (1.4417 - 1) ^ 2) ≤ 1.5183 :=
      exp_le_of_le_unit (t := 0.4175) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith

/-- Explicit counterexample separating both `TC-2.2` and full termination (`SatisfiesTermination`
vs `SatisfiesTerminationPaper`) on the baseline Müller-Brown benchmark (`tab:testcase-setup-table`):
with `x 0 = mbGlobalMinPt` and `x 1 = mbPerturbedPt` (`‖x 1 - x 0‖ = 0.03 ∈ (εx1, εx2)`), `TC-1`
fails, `TC-2.1` holds, repaired `SatisfiesTC22` and `SatisfiesTermination` hold, while both
verbatim `SatisfiesTC22Paper` and `SatisfiesTerminationPaper` fail. -/
theorem mullerBrown_tc22_and_termination_counterexample :
    mbCounterexampleSeq 0 ∈ mullerBrownDomain ∧
      mbCounterexampleSeq 1 ∈ mullerBrownDomain ∧
      ¬ SatisfiesTC1 mbTerminationTolerances mbCounterexampleSeq (Nat.zero_lt_succ 0) ∧
      SatisfiesTC21 mbTerminationTolerances mbCounterexampleSeq (Nat.zero_lt_succ 0) ∧
      SatisfiesTC22 mbTerminationTolerances mullerBrownPotential
        mbCounterexampleSeq (Nat.zero_lt_succ 0) ∧
      ¬ SatisfiesTC22Paper mbTerminationTolerances mullerBrownPotential
        mbCounterexampleSeq (Nat.zero_lt_succ 0) ∧
      SatisfiesTermination mbTerminationTolerances mullerBrownPotential
        mbCounterexampleSeq (Nat.zero_lt_succ 0) ∧
      ¬ SatisfiesTerminationPaper mbTerminationTolerances mullerBrownPotential
        mbCounterexampleSeq (Nat.zero_lt_succ 0) := by
  have hx0 : mbCounterexampleSeq 0 = mbGlobalMinPt := by simp [mbCounterexampleSeq_def]
  have hx1 : mbCounterexampleSeq 1 = mbPerturbedPt := by simp [mbCounterexampleSeq_def]
  have hx0_mem : mbCounterexampleSeq 0 ∈ mullerBrownDomain := by
    rw [hx0]; exact mbGlobalMinPt_mem_domain
  have hx1_mem : mbCounterexampleSeq 1 ∈ mullerBrownDomain := by
    rw [hx1]; exact mbPerturbedPt_mem_domain
  have hnTC1 : ¬ SatisfiesTC1 mbTerminationTolerances mbCounterexampleSeq (Nat.zero_lt_succ 0) := by
    rw [satisfiesTC1_iff, minCandidateDist_lt_iff]
    rintro ⟨k, hk, hlt⟩
    have hk0 : k = 0 := Nat.lt_one_iff.mp (Finset.mem_range.mp hk)
    subst hk0
    rw [hx1, hx0, norm_mbPerturbedPt_sub_globalMinPt, mbTerminationTolerances_εx1] at hlt
    norm_num at hlt
  have hTC21 : SatisfiesTC21 mbTerminationTolerances mbCounterexampleSeq (Nat.zero_lt_succ 0) := by
    rw [satisfiesTC21_iff, minCandidateDist_lt_iff]
    refine ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ 0), ?_⟩
    rw [hx1, hx0, norm_mbPerturbedPt_sub_globalMinPt, mbTerminationTolerances_εx2]
    norm_num
  have hbest : bestObservedValue mullerBrownPotential mbCounterexampleSeq (Nat.zero_lt_succ 0) =
      mullerBrownPotential mbGlobalMinPt := by
    simp [bestObservedValue_def, hx0]
  have h0b := mullerBrownPotential_globalMinPt_bounds
  have h1b := mullerBrownPotential_perturbedPt_bounds
  have hdiff_gt : (0.9 : ℝ) <
      |mullerBrownPotential (mbCounterexampleSeq 1) -
        bestObservedValue mullerBrownPotential mbCounterexampleSeq (Nat.zero_lt_succ 0)| := by
    rw [hx1, hbest, abs_of_pos (by linarith)]
    linarith
  have hdiff_lt :
      |mullerBrownPotential (mbCounterexampleSeq 1) -
        bestObservedValue mullerBrownPotential mbCounterexampleSeq (Nat.zero_lt_succ 0)| <
        1.15 := by
    rw [hx1, hbest, abs_of_pos (by linarith)]
    linarith
  have hnonpos :
      bestObservedValue mullerBrownPotential mbCounterexampleSeq (Nat.zero_lt_succ 0) ≤ 0 := by
    rw [hbest]; linarith
  have habs_best :
      (146.65 : ℝ) <
        |bestObservedValue mullerBrownPotential mbCounterexampleSeq (Nat.zero_lt_succ 0)| := by
    rw [hbest, abs_of_neg (by linarith)]
    linarith
  have hsep := tc22_repaired_strictly_weaker_of_neg mbTerminationTolerances mullerBrownPotential
    mbCounterexampleSeq (Nat.zero_lt_succ 0)
    (by rw [mbTerminationTolerances_εfa]; linarith)
    (by rw [mbTerminationTolerances_εfr]; linarith)
    hnonpos
  refine ⟨hx0_mem, hx1_mem, hnTC1, hTC21, hsep.1, hsep.2, ?_, ?_⟩
  · rw [satisfiesTermination_iff]
    exact Or.inr ⟨hTC21, hsep.1⟩
  · rw [satisfiesTerminationPaper_iff]
    rintro (h1 | ⟨_, h22⟩)
    · exact hnTC1 h1
    · exact hsep.2 h22

/-- Sharp repair for Erratum 2: under the repaired `SatisfiesTC22`, whenever `f (x t)` ties the
prior best value `bestObservedValue f x ht ≠ 0`, the relative branch (and `SatisfiesTC22`) holds
regardless of the sign of `bestObservedValue f x ht`. -/
theorem satisfiesTC22_of_eq_of_ne_zero {d : ℕ} (tol : TerminationTolerances)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d))
    {t : ℕ} (ht : 0 < t)
    (heq : f (x t) = bestObservedValue f x ht)
    (hne : bestObservedValue f x ht ≠ 0) :
    |f (x t) - bestObservedValue f x ht| < tol.εfr * |bestObservedValue f x ht| ∧
      SatisfiesTC22 tol f x ht := by
  have hrel : |f (x t) - bestObservedValue f x ht| < tol.εfr * |bestObservedValue f x ht| := by
    rw [heq, sub_self, abs_zero]
    exact mul_pos tol.εfr_pos (abs_pos.mpr hne)
  exact ⟨hrel, (satisfiesTC22_iff).mpr (Or.inl hrel)⟩

/-! ### 3. Erratum 3: Kandasamy 2D Endpoint Values (`sec:muller_brown_potential`) -/

private lemma log_sixty_bounds :
    (4.092 : ℝ) < Real.log (60 : ℝ) ∧ Real.log (60 : ℝ) < (4.097 : ℝ) := by
  have hsplit : Real.log (60 : ℝ) = 6 * Real.log 2 + Real.log (15 / 16 : ℝ) := by
    have h60 : (60 : ℝ) = (2 : ℝ) ^ 6 * (15 / 16 : ℝ) := by norm_num
    rw [h60, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hupper : Real.log (15 / 16 : ℝ) ≤ -1 / 16 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 15 / 16)
    linarith
  have hlower : -1 / 15 ≤ Real.log (15 / 16 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16 / 15)
    have hinv : Real.log (16 / 15 : ℝ) = -Real.log (15 / 16 : ℝ) := by
      rw [show (16 / 15 : ℝ) = (15 / 16 : ℝ)⁻¹ by norm_num, Real.log_inv]
    linarith
  rw [hsplit]
  constructor
  · linarith [Real.log_two_gt_d9]
  · linarith [Real.log_two_lt_d9]

/-- Exact verified bounds `(0.52 : ℝ) < kandasamyKappa 2 1 ∧ kandasamyKappa 2 1 < 0.53`
(true value `≈ 0.5266`), refuting the prose assertion `κ_{1,K} = 0.3` (L536). -/
theorem kandasamyKappa_2D_one_bounds :
    (0.52 : ℝ) < kandasamyKappa 2 1 ∧ kandasamyKappa 2 1 < (0.53 : ℝ) := by
  rw [kandasamyKappa_def]
  have harg : 0.2 * ((2 : ℕ) : ℝ) * Real.log (2 * ((1 : ℕ) : ℝ)) = 0.4 * Real.log 2 := by
    norm_num
  rw [harg]
  have hlo : (0.52 : ℝ) ^ 2 < 0.4 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hhi : 0.4 * Real.log 2 < (0.53 : ℝ) ^ 2 := by linarith [Real.log_two_lt_d9]
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.52)]
    exact Real.sqrt_lt_sqrt (by norm_num) hlo
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.53)]
    exact Real.sqrt_lt_sqrt (by positivity) hhi

/-- Exact verified bounds `(1.27 : ℝ) < kandasamyKappa 2 30 ∧ kandasamyKappa 2 30 < 1.29` (true
value `≈ 1.2797`), refuting the prose assertion `κ_{30,K} = 1.6` (L536). -/
theorem kandasamyKappa_2D_thirty_bounds :
    (1.27 : ℝ) < kandasamyKappa 2 30 ∧ kandasamyKappa 2 30 < (1.29 : ℝ) := by
  rw [kandasamyKappa_def]
  have harg : 0.2 * ((2 : ℕ) : ℝ) * Real.log (2 * ((30 : ℕ) : ℝ)) = 0.4 * Real.log 60 := by
    norm_num
  rw [harg]
  have h60 := log_sixty_bounds
  have hlo : (1.27 : ℝ) ^ 2 < 0.4 * Real.log 60 := by linarith [h60.1]
  have hhi : 0.4 * Real.log 60 < (1.29 : ℝ) ^ 2 := by linarith [h60.2]
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.27)]
    exact Real.sqrt_lt_sqrt (by norm_num) hlo
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.29)]
    exact Real.sqrt_lt_sqrt (by linarith [h60.1]) hhi

/-- Radicand diagnosis for Erratum 3: `(kandasamyKappa 2 1)^2 ∈ (0.27, 0.28)` (rounds to `0.3`)
and `(kandasamyKappa 2 30)^2 ∈ (1.63, 1.64)` (rounds to `1.6`), matching the paper's prose
numbers before taking the square root. -/
theorem kandasamyKappa_2D_sq_bounds :
    ((0.27 : ℝ) < (kandasamyKappa 2 1) ^ 2 ∧ (kandasamyKappa 2 1) ^ 2 < (0.28 : ℝ)) ∧
    ((1.63 : ℝ) < (kandasamyKappa 2 30) ^ 2 ∧ (kandasamyKappa 2 30) ^ 2 < (1.64 : ℝ)) := by
  rw [kandasamyKappa_def, kandasamyKappa_def]
  have h1 : 0.2 * ((2 : ℕ) : ℝ) * Real.log (2 * ((1 : ℕ) : ℝ)) = 0.4 * Real.log 2 := by norm_num
  have h30 : 0.2 * ((2 : ℕ) : ℝ) * Real.log (2 * ((30 : ℕ) : ℝ)) = 0.4 * Real.log 60 := by
    norm_num
  have h60 := log_sixty_bounds
  rw [h1, h30, Real.sq_sqrt (by linarith [Real.log_two_gt_d9]),
    Real.sq_sqrt (by linarith [h60.1])]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · linarith [Real.log_two_gt_d9]
  · linarith [Real.log_two_lt_d9]
  · linarith [h60.1]
  · linarith [h60.2]

/-- Both reported 2D prose values `0.3` and `1.6` differ strictly from `kandasamyKappa 2 1` and
`kandasamyKappa 2 30`. -/
theorem kandasamyKappa_2D_ne_prose :
    kandasamyKappa 2 1 ≠ 0.3 ∧ kandasamyKappa 2 30 ≠ 1.6 := by
  refine ⟨?_, ?_⟩
  · linarith [kandasamyKappa_2D_one_bounds.1]
  · linarith [kandasamyKappa_2D_thirty_bounds.2]

/-! ### 4. Erratum 4: Finite-Sample Existence and Expectation of `hat_α^{cMLE}` (`stats`) -/

/-- Sample space of `M = 2` independent datasets with `n₀ = 1` and `n₁ = 2` (`1 + 2 = 3` binary
trials per dataset). -/
abbrev Ω₂ : Type := Fin 2 → Fin 3 → Bool

/-- Arm-0 outcome `yBar d ω ∈ {0, 1}` in dataset `d`. -/
def yBar (d : Fin 2) (ω : Ω₂) : ℕ :=
  if ω d 0 then 1 else 0

/-- Unfolding lemma for `yBar`. -/
lemma yBar_def (d : Fin 2) (ω : Ω₂) : yBar d ω = if ω d 0 then 1 else 0 := by rfl

/-- Arm-1 outcome `yHat d r ω ∈ {0, 1}` for run `r : Fin 2` in dataset `d`. -/
def yHat (d : Fin 2) (r : Fin 2) (ω : Ω₂) : ℕ :=
  if ω d r.succ then 1 else 0

/-- Unfolding lemma for `yHat`. -/
lemma yHat_def (d : Fin 2) (r : Fin 2) (ω : Ω₂) :
    yHat d r ω = if ω d r.succ then 1 else 0 := by
  rfl

/-- Total successes `T_d(ω) = yBar d ω + ∑ r, yHat d r ω ∈ {0, 1, 2, 3}` in dataset `d`. -/
def totalSucc (d : Fin 2) (ω : Ω₂) : ℕ :=
  yBar d ω + ∑ r : Fin 2, yHat d r ω

/-- Unfolding lemma for `totalSucc`. -/
lemma totalSucc_def (d : Fin 2) (ω : Ω₂) :
    totalSucc d ω = yBar d ω + ∑ r : Fin 2, yHat d r ω := by
  rfl

private lemma yBar_le_one (d : Fin 2) (ω : Ω₂) : yBar d ω ≤ 1 := by
  rw [yBar_def]; split_ifs <;> omega

private lemma totalSucc_eq_three_coords (d : Fin 2) (ω : Ω₂) :
    totalSucc d ω =
      (if ω d 0 then 1 else 0) + (if ω d 1 then 1 else 0) + (if ω d 2 then 1 else 0) := by
  rw [totalSucc_def, Fin.sum_univ_two, yBar_def, yHat_def, yHat_def]
  simp [Fin.succ]
  omega

/-- Exact probability weight for `6` i.i.d. `Bernoulli(3 / 4)` trials across `M = 2` datasets
with `n₀ = 1` and `n₁ = 2` (correctly specified null model `α* = 0`, `pBar = pHat = 3 / 4`). -/
noncomputable def sampleWeight (ω : Ω₂) : ℝ :=
  ∏ d : Fin 2, ∏ j : Fin 3, (if ω d j then (3 / 4 : ℝ) else (1 / 4 : ℝ))

/-- Unfolding lemma for `sampleWeight`. -/
lemma sampleWeight_def (ω : Ω₂) :
    sampleWeight ω = ∏ d : Fin 2, ∏ j : Fin 3, (if ω d j then (3 / 4 : ℝ) else (1 / 4 : ℝ)) := by
  rfl

/-- Every outcome `ω : Ω₂` has strictly positive probability weight. -/
theorem sampleWeight_pos (ω : Ω₂) : 0 < sampleWeight ω := by
  rw [sampleWeight_def]
  refine Finset.prod_pos fun d _ ↦ Finset.prod_pos fun j _ ↦ ?_
  split_ifs <;> norm_num

private noncomputable def rowWeight (r : Fin 3 → Bool) : ℝ :=
  ∏ j : Fin 3, (if r j then (3 / 4 : ℝ) else (1 / 4 : ℝ))

private lemma sum_rowWeight_eq (g : (Fin 3 → Bool) → ℝ) :
    (∑ r : Fin 3 → Bool, rowWeight r * g r) =
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
        (if b0 then (3 / 4 : ℝ) else (1 / 4 : ℝ)) *
        (if b1 then (3 / 4 : ℝ) else (1 / 4 : ℝ)) *
        (if b2 then (3 / 4 : ℝ) else (1 / 4 : ℝ)) * g ![b0, b1, b2] := by
  let e : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
    { toFun := fun x ↦ ![x.1, x.2.1, x.2.2]
      invFun := fun r ↦ (r 0, r 1, r 2)
      left_inv := fun ⟨b0, b1, b2⟩ ↦ rfl
      right_inv := fun r ↦ by ext i; fin_cases i <;> rfl }
  have he : ∀ b0 b1 b2 : Bool, e (b0, b1, b2) = ![b0, b1, b2] := fun _ _ _ ↦ rfl
  rw [← Fintype.sum_equiv e (fun x ↦ rowWeight (e x) * g (e x))
    (fun r ↦ rowWeight r * g r) (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b0 _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b1 _ ↦ Finset.sum_congr rfl fun b2 _ ↦ ?_
  rw [he b0 b1 b2]
  congr 1
  cases b0 <;> cases b1 <;> cases b2 <;> simp [rowWeight, Fin.prod_univ_three]

private lemma sum_omega2_eq (G : Ω₂ → ℝ) :
    (∑ ω : Ω₂, sampleWeight ω * G ω) =
      ∑ r0 : Fin 3 → Bool, ∑ r1 : Fin 3 → Bool,
        rowWeight r0 * rowWeight r1 * G ![r0, r1] := by
  let e : ((Fin 3 → Bool) × (Fin 3 → Bool)) ≃ Ω₂ :=
    { toFun := fun x ↦ ![x.1, x.2]
      invFun := fun ω ↦ (ω 0, ω 1)
      left_inv := fun ⟨r0, r1⟩ ↦ rfl
      right_inv := fun ω ↦ by ext d; fin_cases d <;> rfl }
  have he : ∀ r0 r1 : Fin 3 → Bool, e (r0, r1) = ![r0, r1] := fun _ _ ↦ rfl
  rw [← Fintype.sum_equiv e (fun x ↦ sampleWeight (e x) * G (e x))
    (fun ω ↦ sampleWeight ω * G ω) (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r0 _ ↦ Finset.sum_congr rfl fun r1 _ ↦ ?_
  rw [he r0 r1]
  congr 1
  have h0 : ![r0, r1] 0 = r0 := rfl
  have h1 : ![r0, r1] 1 = r1 := rfl
  rw [sampleWeight_def, rowWeight, rowWeight, Fin.prod_univ_two, h0, h1]

private lemma sum_rowWeight_one : (∑ r : Fin 3 → Bool, rowWeight r) = 1 := by
  have h := sum_rowWeight_eq (fun _ ↦ (1 : ℝ))
  simp only [mul_one, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false] at h
  linarith

private lemma sum_rowWeight_coord (j : Fin 3) :
    (∑ r : Fin 3 → Bool, rowWeight r * (if r j then (1 : ℝ) else 0)) = 3 / 4 := by
  fin_cases j
  · have h := sum_rowWeight_eq (fun r ↦ if r 0 then (1 : ℝ) else 0)
    simp only [Fintype.sum_bool, Matrix.cons_val_zero, ite_true, Bool.false_eq_true,
      ite_false] at h
    exact h.trans (by norm_num)
  · have h := sum_rowWeight_eq (fun r ↦ if r 1 then (1 : ℝ) else 0)
    simp only [Fintype.sum_bool, Matrix.cons_val_one, ite_true, Bool.false_eq_true,
      ite_false] at h
    exact h.trans (by norm_num)
  · have h := sum_rowWeight_eq (fun r ↦ if r 2 then (1 : ℝ) else 0)
    simp only [Fintype.sum_bool, Matrix.cons_val, ite_true, Bool.false_eq_true,
      ite_false] at h
    exact h.trans (by norm_num)

/-- The probability weights `sampleWeight` sum to `1` over `Ω₂`. -/
theorem sum_sampleWeight_eq_one : (∑ ω : Ω₂, sampleWeight ω) = 1 := by
  have h := sum_omega2_eq (fun _ ↦ (1 : ℝ))
  simp only [mul_one] at h
  rw [h]
  simp_rw [← Finset.mul_sum, sum_rowWeight_one, mul_one, sum_rowWeight_one]

/-- Equal marginal expectations `E[yBar d] = E[yHat d r] = 3 / 4` (`eq:constancya` and
correctly-specified null `α* = 0`). -/
theorem twoDataset_marginal_eq :
    (∀ d : Fin 2, ∑ ω : Ω₂, sampleWeight ω * (yBar d ω : ℝ) = 3 / 4) ∧
    (∀ d r : Fin 2, ∑ ω : Ω₂, sampleWeight ω * (yHat d r ω : ℝ) = 3 / 4) := by
  have h0 : ∀ r0 r1 : Fin 3 → Bool, ![r0, r1] 0 = r0 := fun _ _ ↦ rfl
  have h1 : ∀ r0 r1 : Fin 3 → Bool, ![r0, r1] 1 = r1 := fun _ _ ↦ rfl
  constructor
  · intro d
    rw [sum_omega2_eq]
    rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
    · simp only [yBar_def, h0, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]
      have hfactor : ∀ r0 : Fin 3 → Bool,
          (∑ r1 : Fin 3 → Bool, rowWeight r0 * rowWeight r1 * (if r0 0 then (1 : ℝ) else 0)) =
            rowWeight r0 * (if r0 0 then (1 : ℝ) else 0) := by
        intro r0
        calc ∑ r1 : Fin 3 → Bool,
                rowWeight r0 * rowWeight r1 * (if r0 0 then (1 : ℝ) else 0)
            = (rowWeight r0 * (if r0 0 then (1 : ℝ) else 0)) *
                ∑ r1 : Fin 3 → Bool, rowWeight r1 := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun r1 _ ↦ by ring
          _ = rowWeight r0 * (if r0 0 then (1 : ℝ) else 0) := by rw [sum_rowWeight_one, mul_one]
      simp_rw [hfactor]
      exact sum_rowWeight_coord 0
    · simp only [yBar_def, h1, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]
      calc ∑ r0 : Fin 3 → Bool, ∑ r1 : Fin 3 → Bool,
              rowWeight r0 * rowWeight r1 * (if r1 0 then (1 : ℝ) else 0)
          = ∑ r0 : Fin 3 → Bool, rowWeight r0 *
              ∑ r1 : Fin 3 → Bool, rowWeight r1 * (if r1 0 then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun r0 _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun r1 _ ↦ by ring
        _ = (∑ r0 : Fin 3 → Bool, rowWeight r0) * (3 / 4 : ℝ) := by
            simp_rw [sum_rowWeight_coord 0, ← Finset.sum_mul]
        _ = 3 / 4 := by rw [sum_rowWeight_one, one_mul]
  · intro d r
    rw [sum_omega2_eq]
    rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
    · simp only [yHat_def, h0, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]
      have hfactor : ∀ r0 : Fin 3 → Bool,
          (∑ r1 : Fin 3 → Bool,
            rowWeight r0 * rowWeight r1 * (if r0 r.succ then (1 : ℝ) else 0)) =
            rowWeight r0 * (if r0 r.succ then (1 : ℝ) else 0) := by
        intro r0
        calc ∑ r1 : Fin 3 → Bool,
                rowWeight r0 * rowWeight r1 * (if r0 r.succ then (1 : ℝ) else 0)
            = (rowWeight r0 * (if r0 r.succ then (1 : ℝ) else 0)) *
                ∑ r1 : Fin 3 → Bool, rowWeight r1 := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun r1 _ ↦ by ring
          _ = rowWeight r0 * (if r0 r.succ then (1 : ℝ) else 0) := by
            rw [sum_rowWeight_one, mul_one]
      simp_rw [hfactor]
      exact sum_rowWeight_coord r.succ
    · simp only [yHat_def, h1, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]
      calc ∑ r0 : Fin 3 → Bool, ∑ r1 : Fin 3 → Bool,
              rowWeight r0 * rowWeight r1 * (if r1 r.succ then (1 : ℝ) else 0)
          = ∑ r0 : Fin 3 → Bool,
              rowWeight r0 *
                ∑ r1 : Fin 3 → Bool, rowWeight r1 * (if r1 r.succ then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun r0 _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun r1 _ ↦ by ring
        _ = (∑ r0 : Fin 3 → Bool, rowWeight r0) * (3 / 4 : ℝ) := by
            simp_rw [sum_rowWeight_coord r.succ, ← Finset.sum_mul]
        _ = 3 / 4 := by rw [sum_rowWeight_one, one_mul]

/-- Total conditional logistic score across the `M = 2` datasets for `(n₀ = 1, n₁ = 2)`. -/
noncomputable def twoDatasetScore (ω : Ω₂) (α : ℝ) : ℝ :=
  condScore 2 α (yBar 0 ω) (totalSucc 0 ω) + condScore 2 α (yBar 1 ω) (totalSucc 1 ω)

/-- Unfolding lemma for `twoDatasetScore`. -/
lemma twoDatasetScore_def (ω : Ω₂) (α : ℝ) :
    twoDatasetScore ω α =
      condScore 2 α (yBar 0 ω) (totalSucc 0 ω) + condScore 2 α (yBar 1 ω) (totalSucc 1 ω) := by
  rfl

/-- **Separated outcome with no finite cMLE**: there exists a strictly positive-probability
realization `ω ∈ Ω₂` (`T = 1, yBar = 1` on both datasets) where `twoDatasetScore ω α > 0` for
all `α : ℝ`, refuting the claim at L1917 that the cMLE always exists in finite samples. -/
theorem exists_separated_no_finite_cMLE :
    ∃ ω : Ω₂, 0 < sampleWeight ω ∧
      ∀ α : ℝ, 0 < twoDatasetScore ω α ∧ twoDatasetScore ω α ≠ 0 := by
  let ωSep : Ω₂ := fun _ j ↦ decide (j = 0)
  have hy0 : yBar 0 ωSep = 1 := by simp [yBar_def, ωSep]
  have hy1 : yBar 1 ωSep = 1 := by simp [yBar_def, ωSep]
  have hT0 : totalSucc 0 ωSep = 1 := by simp [totalSucc_eq_three_coords, ωSep]
  have hT1 : totalSucc 1 ωSep = 1 := by simp [totalSucc_eq_three_coords, ωSep]
  refine ⟨ωSep, sampleWeight_pos ωSep, fun α ↦ ?_⟩
  rw [twoDatasetScore_def, hy0, hy1, hT0, hT1,
    condScore_of_mem (by norm_num) (by norm_num) α]
  have hq : condLogisticProb 2 α 1 < 1 := condLogisticProb_lt_one (m := 2) (T := 1)
    (by norm_num) (by norm_num) α
  norm_num
  constructor <;> linarith

/-- Event on which the conditional logistic score equation has a unique finite root `α ∈ ℝ`. -/
def NonSeparated (ω : Ω₂) : Prop :=
  ∃! α : ℝ, twoDatasetScore ω α = 0

/-- Exact characterization of `NonSeparated`: both datasets must be informative (`0 < T_d < 3`)
and have opposite MAiNGO outcomes (`yBar 0 ω + yBar 1 ω = 1`). -/
theorem nonSeparated_iff (ω : Ω₂) :
    NonSeparated ω ↔
      0 < totalSucc 0 ω ∧ totalSucc 0 ω < 3 ∧
      0 < totalSucc 1 ω ∧ totalSucc 1 ω < 3 ∧
      yBar 0 ω + yBar 1 ω = 1 := by
  have hInf0 : (0 < totalSucc 0 ω ∧ totalSucc 0 ω < 3) ∨
      ¬ (0 < totalSucc 0 ω ∧ totalSucc 0 ω < 3) := em _
  have hInf1 : (0 < totalSucc 1 ω ∧ totalSucc 1 ω < 3) ∨
      ¬ (0 < totalSucc 1 ω ∧ totalSucc 1 ω < 3) := em _
  constructor
  · rintro ⟨α₀, hroot, huniq⟩
    rcases hInf0 with h0 | h0 <;> rcases hInf1 with h1 | h1
    · refine ⟨h0.1, h0.2, h1.1, h1.2, ?_⟩
      rw [twoDatasetScore_def, condScore_of_mem h0.1 h0.2 α₀,
        condScore_of_mem h1.1 h1.2 α₀] at hroot
      have hq0_pos := condLogisticProb_pos h0.1 h0.2 α₀
      have hq0_lt := condLogisticProb_lt_one h0.1 h0.2 α₀
      have hq1_pos := condLogisticProb_pos h1.1 h1.2 α₀
      have hq1_lt := condLogisticProb_lt_one h1.1 h1.2 α₀
      have hy0 := yBar_le_one 0 ω
      have hy1 := yBar_le_one 1 ω
      have hsumR : (yBar 0 ω : ℝ) + (yBar 1 ω : ℝ) =
          condLogisticProb 2 α₀ (totalSucc 0 ω) + condLogisticProb 2 α₀ (totalSucc 1 ω) := by
        linarith
      have hlt2 : ((yBar 0 ω + yBar 1 ω : ℕ) : ℝ) < 2 := by push_cast; linarith
      have hgt0 : (0 : ℝ) < ((yBar 0 ω + yBar 1 ω : ℕ) : ℝ) := by push_cast; linarith
      have hnat_lt : yBar 0 ω + yBar 1 ω < 2 := by exact_mod_cast hlt2
      have hnat_gt : 0 < yBar 0 ω + yBar 1 ω := by exact_mod_cast hgt0
      omega
    · exfalso
      rw [twoDatasetScore_def, condScore_of_mem h0.1 h0.2 α₀,
        condScore_of_not_mem h1 α₀, add_zero] at hroot
      have hq0_pos := condLogisticProb_pos h0.1 h0.2 α₀
      have hq0_lt := condLogisticProb_lt_one h0.1 h0.2 α₀
      have hy0 := yBar_le_one 0 ω
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hy0 with h | h <;>
        rw [h] at hroot <;> norm_num at hroot <;> linarith
    · exfalso
      rw [twoDatasetScore_def, condScore_of_not_mem h0 α₀,
        condScore_of_mem h1.1 h1.2 α₀, zero_add] at hroot
      have hq1_pos := condLogisticProb_pos h1.1 h1.2 α₀
      have hq1_lt := condLogisticProb_lt_one h1.1 h1.2 α₀
      have hy1 := yBar_le_one 1 ω
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hy1 with h | h <;>
        rw [h] at hroot <;> norm_num at hroot <;> linarith
    · exfalso
      have hz0 : twoDatasetScore ω 0 = 0 := by
        rw [twoDatasetScore_def, condScore_of_not_mem h0 0, condScore_of_not_mem h1 0, add_zero]
      have hz1 : twoDatasetScore ω 1 = 0 := by
        rw [twoDatasetScore_def, condScore_of_not_mem h0 1, condScore_of_not_mem h1 1, add_zero]
      have heq0 := huniq 0 hz0
      have heq1 := huniq 1 hz1
      linarith
  · rintro ⟨hT0_pos, hT0_lt, hT1_pos, hT1_lt, hy⟩
    have hanti : StrictAnti (twoDatasetScore ω) := by
      intro a b hab
      rw [twoDatasetScore_def, twoDatasetScore_def]
      exact add_lt_add
        (strictAnti_condScore hT0_pos hT0_lt hab)
        (strictAnti_condScore hT1_pos hT1_lt hab)
    have hsumR : (yBar 0 ω : ℝ) + (yBar 1 ω : ℝ) = 1 := by exact_mod_cast hy
    have hcases : (totalSucc 0 ω = 1 ∧ totalSucc 1 ω = 1) ∨
        (totalSucc 0 ω = 2 ∧ totalSucc 1 ω = 2) ∨
        ((totalSucc 0 ω = 1 ∧ totalSucc 1 ω = 2) ∨
          (totalSucc 0 ω = 2 ∧ totalSucc 1 ω = 1)) := by omega
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · refine ⟨Real.log 2, ?_, fun α hα ↦ hanti.injective ?_⟩
      · dsimp only
        rw [twoDatasetScore_def, condScore_of_mem hT0_pos hT0_lt,
          condScore_of_mem hT1_pos hT1_lt, h0, h1, condLogisticProb_def,
          Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        norm_num
        linarith
      · dsimp only at hα
        rw [hα, twoDatasetScore_def, condScore_of_mem hT0_pos hT0_lt,
          condScore_of_mem hT1_pos hT1_lt, h0, h1, condLogisticProb_def,
          Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        norm_num
        linarith
    · refine ⟨-Real.log 2, ?_, fun α hα ↦ hanti.injective ?_⟩
      · dsimp only
        rw [twoDatasetScore_def, condScore_of_mem hT0_pos hT0_lt,
          condScore_of_mem hT1_pos hT1_lt, h0, h1, condLogisticProb_def,
          Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        norm_num
        linarith
      · dsimp only at hα
        rw [hα, twoDatasetScore_def, condScore_of_mem hT0_pos hT0_lt,
          condScore_of_mem hT1_pos hT1_lt, h0, h1, condLogisticProb_def,
          Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        norm_num
        linarith
    · refine ⟨0, ?_, fun α hα ↦ hanti.injective ?_⟩
      · dsimp only
        rw [twoDatasetScore_def, condScore_of_mem hT0_pos hT0_lt,
          condScore_of_mem hT1_pos hT1_lt, h0, h1,
          condLogisticProb_zero_alpha 2 1 (by norm_num),
          condLogisticProb_zero_alpha 2 2 (by norm_num)]
        norm_num
        linarith
      · dsimp only at hα
        rw [hα, twoDatasetScore_def, condScore_of_mem hT0_pos hT0_lt,
          condScore_of_mem hT1_pos hT1_lt, h0, h1,
          condLogisticProb_zero_alpha 2 1 (by norm_num),
          condLogisticProb_zero_alpha 2 2 (by norm_num)]
        norm_num
        linarith
    · refine ⟨0, ?_, fun α hα ↦ hanti.injective ?_⟩
      · dsimp only
        rw [twoDatasetScore_def, condScore_of_mem hT0_pos hT0_lt,
          condScore_of_mem hT1_pos hT1_lt, h0, h1,
          condLogisticProb_zero_alpha 2 2 (by norm_num),
          condLogisticProb_zero_alpha 2 1 (by norm_num)]
        norm_num
        linarith
      · dsimp only at hα
        rw [hα, twoDatasetScore_def, condScore_of_mem hT0_pos hT0_lt,
          condScore_of_mem hT1_pos hT1_lt, h0, h1,
          condLogisticProb_zero_alpha 2 2 (by norm_num),
          condLogisticProb_zero_alpha 2 1 (by norm_num)]
        norm_num
        linarith

/-- Uninformative realization where both datasets have `T_d = 3`, so every `α : ℝ` solves the
score equation `twoDatasetScore ω α = 0`. -/
theorem exists_uninformative_all_roots :
    ∃ ω : Ω₂, 0 < sampleWeight ω ∧ ∀ α : ℝ, twoDatasetScore ω α = 0 := by
  let ωAll : Ω₂ := fun _ _ ↦ true
  have hT0 : totalSucc 0 ωAll = 3 := by simp [totalSucc_eq_three_coords, ωAll]
  have hT1 : totalSucc 1 ωAll = 3 := by simp [totalSucc_eq_three_coords, ωAll]
  refine ⟨ωAll, sampleWeight_pos ωAll, fun α ↦ ?_⟩
  rw [twoDatasetScore_def, hT0, hT1, condScore_of_not_mem (by omega),
    condScore_of_not_mem (by omega), add_zero]

/-- Exact finite-sample cMLE `hat_α^{cMLE}(ω)` on `Ω₂`: equals `Real.log 2` when
`(T₀, T₁) = (1, 1)` with opposite `yBar`, `-Real.log 2` when `(T₀, T₁) = (2, 2)` with opposite
`yBar`, and `0` otherwise. -/
noncomputable def exactCMLE (ω : Ω₂) : ℝ :=
  if yBar 0 ω + yBar 1 ω = 1 then
    if totalSucc 0 ω = 1 ∧ totalSucc 1 ω = 1 then Real.log 2
    else if totalSucc 0 ω = 2 ∧ totalSucc 1 ω = 2 then -Real.log 2
    else 0
  else 0

/-- Unfolding lemma for `exactCMLE`. -/
lemma exactCMLE_def (ω : Ω₂) :
    exactCMLE ω =
      if yBar 0 ω + yBar 1 ω = 1 then
        if totalSucc 0 ω = 1 ∧ totalSucc 1 ω = 1 then Real.log 2
        else if totalSucc 0 ω = 2 ∧ totalSucc 1 ω = 2 then -Real.log 2
        else 0
      else 0 := by
  rfl

/-- **Exact classification of non-separated realizations**: whenever `NonSeparated ω` holds,
`exactCMLE ω` is the unique real root of `twoDatasetScore ω α = 0`. -/
theorem nonSeparated_unique_root {ω : Ω₂} (hns : NonSeparated ω) :
    twoDatasetScore ω (exactCMLE ω) = 0 ∧
      ∀ α : ℝ, twoDatasetScore ω α = 0 → α = exactCMLE ω := by
  obtain ⟨hT0_pos, hT0_lt, hT1_pos, hT1_lt, hy⟩ := (nonSeparated_iff ω).mp hns
  have hanti : StrictAnti (twoDatasetScore ω) := by
    intro a b hab
    rw [twoDatasetScore_def, twoDatasetScore_def]
    exact add_lt_add
      (strictAnti_condScore hT0_pos hT0_lt hab)
      (strictAnti_condScore hT1_pos hT1_lt hab)
  have hsumR : (yBar 0 ω : ℝ) + (yBar 1 ω : ℝ) = 1 := by exact_mod_cast hy
  have hroot : twoDatasetScore ω (exactCMLE ω) = 0 := by
    rw [exactCMLE_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hy), twoDatasetScore_def,
      condScore_of_mem hT0_pos hT0_lt, condScore_of_mem hT1_pos hT1_lt]
    have hcases : (totalSucc 0 ω = 1 ∧ totalSucc 1 ω = 1) ∨
        (totalSucc 0 ω = 2 ∧ totalSucc 1 ω = 2) ∨
        ((totalSucc 0 ω = 1 ∧ totalSucc 1 ω = 2) ∨
          (totalSucc 0 ω = 2 ∧ totalSucc 1 ω = 1)) := by omega
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨h0, h1⟩), h0, h1, condLogisticProb_def,
        Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
      linarith
    · have hne : ¬ (totalSucc 0 ω = 1 ∧ totalSucc 1 ω = 1) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨h0, h1⟩), h0, h1, condLogisticProb_def,
        Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
      linarith
    · have hne1 : ¬ (totalSucc 0 ω = 1 ∧ totalSucc 1 ω = 1) := by omega
      have hne2 : ¬ (totalSucc 0 ω = 2 ∧ totalSucc 1 ω = 2) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne1 h),
        ite_eq_right_iff.mpr fun h ↦ False.elim (hne2 h), h0, h1,
        condLogisticProb_zero_alpha 2 1 (by norm_num),
        condLogisticProb_zero_alpha 2 2 (by norm_num)]
      norm_num
      linarith
    · have hne1 : ¬ (totalSucc 0 ω = 1 ∧ totalSucc 1 ω = 1) := by omega
      have hne2 : ¬ (totalSucc 0 ω = 2 ∧ totalSucc 1 ω = 2) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne1 h),
        ite_eq_right_iff.mpr fun h ↦ False.elim (hne2 h), h0, h1,
        condLogisticProb_zero_alpha 2 2 (by norm_num),
        condLogisticProb_zero_alpha 2 1 (by norm_num)]
      norm_num
      linarith
  exact ⟨hroot, fun α hα ↦ hanti.injective (hα.trans hroot.symm)⟩

/-- Finite set of non-separated realizations `{ω : Ω₂ | NonSeparated ω}`. -/
noncomputable def nonSeparatedSet : Finset Ω₂ := by
  classical
  exact Finset.univ.filter NonSeparated

/-- Membership characterization for `nonSeparatedSet`. -/
@[simp]
theorem mem_nonSeparatedSet {ω : Ω₂} : ω ∈ nonSeparatedSet ↔ NonSeparated ω := by
  classical
  simp [nonSeparatedSet]

private def rowDenTerm (r0 r1 : Fin 3 → Bool) : ℝ :=
  let y0 := if r0 0 then 1 else 0
  let y1 := if r1 0 then 1 else 0
  let T0 := (if r0 0 then 1 else 0) + (if r0 1 then 1 else 0) + (if r0 2 then 1 else 0)
  let T1 := (if r1 0 then 1 else 0) + (if r1 1 then 1 else 0) + (if r1 2 then 1 else 0)
  if 0 < T0 ∧ T0 < 3 ∧ 0 < T1 ∧ T1 < 3 ∧ y0 + y1 = 1 then 1 else 0

private def rowNumTerm (r0 r1 : Fin 3 → Bool) : ℝ :=
  let y0 := if r0 0 then 1 else 0
  let y1 := if r1 0 then 1 else 0
  let T0 := (if r0 0 then 1 else 0) + (if r0 1 then 1 else 0) + (if r0 2 then 1 else 0)
  let T1 := (if r1 0 then 1 else 0) + (if r1 1 then 1 else 0) + (if r1 2 then 1 else 0)
  if 0 < T0 ∧ T0 < 3 ∧ 0 < T1 ∧ T1 < 3 ∧ y0 + y1 = 1 then
    if T0 = 1 ∧ T1 = 1 then 1
    else if T0 = 2 ∧ T1 = 2 then -1
    else 0
  else 0

private lemma sum_nonSeparated_weight :
    (∑ ω ∈ nonSeparatedSet, sampleWeight ω) = 315 / 2048 := by
  classical
  have hind : (∑ ω ∈ nonSeparatedSet, sampleWeight ω) =
      ∑ ω : Ω₂, sampleWeight ω * if NonSeparated ω then (1 : ℝ) else 0 := by
    have hset : nonSeparatedSet = Finset.univ.filter NonSeparated := by
      ext ω; simp [mem_nonSeparatedSet]
    rw [hset, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    split_ifs <;> ring
  rw [hind]
  have hrew : (fun ω : Ω₂ ↦ sampleWeight ω * if NonSeparated ω then (1 : ℝ) else 0) =
      fun ω : Ω₂ ↦ sampleWeight ω * rowDenTerm (ω 0) (ω 1) := by
    ext ω
    congr 1
    have hiff := nonSeparated_iff ω
    simp only [totalSucc_eq_three_coords, yBar_def] at hiff
    dsimp only [rowDenTerm]
    by_cases h1 : NonSeparated ω
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h h1),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h (hiff.mp h1))]
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h1 h),
        ite_eq_right_iff.mpr fun h ↦ False.elim (h1 (hiff.mpr h))]
  rw [hrew, sum_omega2_eq]
  have h0 : ∀ a b : Fin 3 → Bool, ![a, b] 0 = a := fun _ _ ↦ rfl
  have h1 : ∀ a b : Fin 3 → Bool, ![a, b] 1 = b := fun _ _ ↦ rfl
  simp_rw [h0, h1]
  have hinner (r0 : Fin 3 → Bool) :
      (∑ r1 : Fin 3 → Bool, rowWeight r0 * rowWeight r1 * rowDenTerm r0 r1) =
        rowWeight r0 * ∑ r1 : Fin 3 → Bool, rowWeight r1 * rowDenTerm r0 r1 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r1 _ ↦ by ring
  simp_rw [hinner, sum_rowWeight_eq]
  simp only [Fintype.sum_bool, rowDenTerm, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  norm_num

private lemma sum_nonSeparated_weight_mul_exactCMLE :
    (∑ ω ∈ nonSeparatedSet, sampleWeight ω * exactCMLE ω) = -(9 / 128 : ℝ) * Real.log 2 := by
  classical
  have hind : (∑ ω ∈ nonSeparatedSet, sampleWeight ω * exactCMLE ω) =
      (∑ ω : Ω₂, sampleWeight ω *
        (if NonSeparated ω then
          if totalSucc 0 ω = 1 ∧ totalSucc 1 ω = 1 then (1 : ℝ)
          else if totalSucc 0 ω = 2 ∧ totalSucc 1 ω = 2 then -1
          else 0
        else 0)) * Real.log 2 := by
    have hset : nonSeparatedSet = Finset.univ.filter NonSeparated := by
      ext ω; simp [mem_nonSeparatedSet]
    rw [hset, Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hω : NonSeparated ω
    · obtain ⟨_, _, _, _, hy⟩ := (nonSeparated_iff ω).mp hω
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hω),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hω),
        exactCMLE_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hy)]
      split_ifs <;> ring
    · simp [hω]
  rw [hind]
  have hrew : (fun ω : Ω₂ ↦ sampleWeight ω *
        (if NonSeparated ω then
          if totalSucc 0 ω = 1 ∧ totalSucc 1 ω = 1 then (1 : ℝ)
          else if totalSucc 0 ω = 2 ∧ totalSucc 1 ω = 2 then -1
          else 0
        else 0)) = fun ω : Ω₂ ↦ sampleWeight ω * rowNumTerm (ω 0) (ω 1) := by
    ext ω
    congr 1
    have hiff := nonSeparated_iff ω
    simp only [totalSucc_eq_three_coords, yBar_def] at hiff ⊢
    dsimp only [rowNumTerm]
    by_cases h1 : NonSeparated ω
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h h1),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h (hiff.mp h1))]
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h1 h),
        ite_eq_right_iff.mpr fun h ↦ False.elim (h1 (hiff.mpr h))]
  rw [hrew, sum_omega2_eq]
  have h0 : ∀ a b : Fin 3 → Bool, ![a, b] 0 = a := fun _ _ ↦ rfl
  have h1 : ∀ a b : Fin 3 → Bool, ![a, b] 1 = b := fun _ _ ↦ rfl
  simp_rw [h0, h1]
  have hinner (r0 : Fin 3 → Bool) :
      (∑ r1 : Fin 3 → Bool, rowWeight r0 * rowWeight r1 * rowNumTerm r0 r1) =
        rowWeight r0 * ∑ r1 : Fin 3 → Bool, rowWeight r1 * rowNumTerm r0 r1 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r1 _ ↦ by ring
  simp_rw [hinner, sum_rowWeight_eq]
  congr 1
  simp only [Fintype.sum_bool, rowNumTerm, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  norm_num

/-- **Strictly negative finite-sample conditional expectation of `hat_α^{cMLE}`**: under the
exact null model (`n₀ = 1, n₁ = 2`, `M = 2` datasets, `pBar = pHat = 3 / 4`, `α* = 0`), the
conditional expectation of `exactCMLE` given `NonSeparated` equals `-(16 / 35) * Real.log 2 < 0`
(refuting the claim at L1912 that `E[hat_α^{cMLE}] = 0` in finite samples). -/
theorem condExp_exactCMLE_eq_and_neg :
    (∑ ω ∈ nonSeparatedSet, sampleWeight ω * exactCMLE ω) /
        (∑ ω ∈ nonSeparatedSet, sampleWeight ω) = -(16 / 35 : ℝ) * Real.log 2 ∧
      (∑ ω ∈ nonSeparatedSet, sampleWeight ω * exactCMLE ω) /
        (∑ ω ∈ nonSeparatedSet, sampleWeight ω) < 0 := by
  rw [sum_nonSeparated_weight_mul_exactCMLE, sum_nonSeparated_weight]
  have heq : (-(9 / 128 : ℝ) * Real.log 2) / (315 / 2048 : ℝ) =
      -(16 / 35 : ℝ) * Real.log 2 := by ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

end Papers.arxiv_2503_03625
