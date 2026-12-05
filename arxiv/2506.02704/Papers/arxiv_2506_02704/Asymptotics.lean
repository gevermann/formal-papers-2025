module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Auvray, Julien David, Richard
   Groult, Thierry Lecroq, "Cartesian Forest Matching", arXiv:2506.02704,
   https://arxiv.org/abs/2506.02704. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02704.Combinatorics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic Generating Function and Asymptotics of Cartesian Forests (Section 5.2)

This module proves the analytic generating-function identity (`main.tex:517`) and the exact
asymptotic enumeration formula (`main.tex:522`) for the number `f_n = cfCount n` of `n`-node
Cartesian Forests, using only standard Lean axioms.

## Main results

* `cfCount_partialSum_le_boundary` and `summable_cfGenFun`: the ordinary generating function
  `∑' n, (cfCount n : ℝ) * z ^ n` converges absolutely on the closed disk `|z| ≤ 3 - 2√2`.
* `hasSum_cfGenFun` (repaired `main.tex:517`): for `z ≠ 0` with `|z| ≤ 3 - 2√2`,
  `HasSum (fun n => (cfCount n : ℝ) * z ^ n) ((1 + z - √(1 - 6 * z + z ^ 2)) / (4 * z))`.
* `cfGenFun_plus_sign_counterexample` (`main.tex:517` Formalization Note): refutes the `+`-sign
  branch `(1 + z + √(1 - 6 * z + z ^ 2)) / (4 * z)` at `z = 1 / 10`.
* `cfCount_integral_repr`: exact trigonometric integral representation
  `n * f_n / (3 + 2√2)^n = (√2 / (4π)) * ∫ θ in (-π)..π, cos θ * ((3√2 + 4 cos θ)/(3√2 + 4))^n`.
* `cfCount_asymptotic` (repaired `main.tex:522`):
  `f_n ∼ (√(3√2 + 4) / (4 * √(n^3 * π))) * (3 + 2√2)^n`.
* `smallSchroder_asymptotic`: exact Bouvel–Pergola–Pinzani asymptotic for `Nat.smallSchroder n`
  with leading constant `√(3√2 - 4) / (4 * √π)` (shifted by one index relative to `f_n = s_{n+1}`).
* `cfCount_asymptotic_unshifted_false` (`main.tex:522` Formalization Note): proves that the
  unshifted formula for `f_n` converges to `3 + 2√2 ≠ 1`.
-/

public section

namespace Papers.arxiv_2506_02704

open Filter Topology MeasureTheory Finset

/-! ### Part 1: Convergence and Closed-Form Analytic Generating Function (`main.tex:517`) -/

private theorem sq_sqrt_two : Real.sqrt 2 ^ 2 = 2 :=
  Real.sq_sqrt (by norm_num)

private theorem radius_pos : (0 : ℝ) < 3 - 2 * Real.sqrt 2 := by
  have h : (2 * Real.sqrt 2) ^ 2 < 3 ^ 2 := by
    have h2 := sq_sqrt_two
    nlinarith
  nlinarith [Real.sqrt_nonneg 2]

private theorem cfCount_partialSum_le_boundary_aux (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (cfCount n : ℝ) * (3 - 2 * Real.sqrt 2) ^ n ≤
      1 + Real.sqrt 2 / 2 := by
  set R : ℝ := 3 - 2 * Real.sqrt 2
  set y₀ : ℝ := 1 + Real.sqrt 2 / 2
  have hR_pos : 0 < R := radius_pos
  have hR_nn : 0 ≤ R := hR_pos.le
  have h2 := sq_sqrt_two
  have hy₀_quad : 1 + 2 * R * y₀ ^ 2 - R * y₀ = y₀ := by
    dsimp only [R, y₀]
    nlinarith [h2]
  induction N with
  | zero =>
    simp only [Nat.reduceAdd, Finset.sum_range_one, cfCount_zero, Nat.cast_one, pow_zero, mul_one,
      y₀]
    linarith [Real.sqrt_nonneg 2]
  | succ N ih =>
    set S_N : ℝ := ∑ n ∈ Finset.range (N + 1), (cfCount n : ℝ) * R ^ n
    have hS_ge_one : 1 ≤ S_N := by
      have h0 : 0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.succ_pos N)
      have hle := Finset.single_le_sum
        (f := fun n => (cfCount n : ℝ) * R ^ n)
        (fun n _ => by positivity) h0
      simpa [cfCount_zero] using hle
    have hsum_step :
        (∑ n ∈ Finset.range (N + 2), (cfCount n : ℝ) * R ^ n) + R * S_N =
          1 + ∑ n ∈ Finset.range (N + 1),
            ((cfCount (n + 1) : ℝ) + (cfCount n : ℝ)) * R ^ (n + 1) := by
      have hsplit : ∑ n ∈ Finset.range (N + 2), (cfCount n : ℝ) * R ^ n =
          1 + ∑ n ∈ Finset.range (N + 1), (cfCount (n + 1) : ℝ) * R ^ (n + 1) := by
        rw [Finset.sum_range_succ']
        simp [cfCount_zero, add_comm]
      have hRS : R * S_N = ∑ n ∈ Finset.range (N + 1), (cfCount n : ℝ) * R ^ (n + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by ring
      rw [hsplit, hRS, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun n _ => by ring
    have hrec_sum :
        ∑ n ∈ Finset.range (N + 1),
            ((cfCount (n + 1) : ℝ) + (cfCount n : ℝ)) * R ^ (n + 1) =
          2 * R * ∑ n ∈ Finset.range (N + 1),
            ∑ p ∈ Finset.antidiagonal n,
              ((cfCount p.1 : ℝ) * R ^ p.1) * ((cfCount p.2 : ℝ) * R ^ p.2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hrec := congrArg (Nat.cast (R := ℝ)) (cfCount_quadratic_rec n)
      push_cast at hrec
      rw [hrec]
      calc (2 * ∑ p ∈ Finset.antidiagonal n, (cfCount p.1 : ℝ) * (cfCount p.2 : ℝ)) * R ^ (n + 1)
          = ∑ p ∈ Finset.antidiagonal n,
              2 * ((cfCount p.1 : ℝ) * (cfCount p.2 : ℝ)) * R ^ (n + 1) := by
              rw [Finset.mul_sum, Finset.sum_mul]
        _ = ∑ p ∈ Finset.antidiagonal n,
              2 * R * (((cfCount p.1 : ℝ) * R ^ p.1) * ((cfCount p.2 : ℝ) * R ^ p.2)) := by
              refine Finset.sum_congr rfl fun p hp => ?_
              have hp_eq : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
              rw [← hp_eq, pow_succ, pow_add]
              ring
        _ = 2 * R * ∑ p ∈ Finset.antidiagonal n,
              ((cfCount p.1 : ℝ) * R ^ p.1) * ((cfCount p.2 : ℝ) * R ^ p.2) := by
              rw [Finset.mul_sum]
    have hconv_le :
        ∑ n ∈ Finset.range (N + 1),
            ∑ p ∈ Finset.antidiagonal n,
              ((cfCount p.1 : ℝ) * R ^ p.1) * ((cfCount p.2 : ℝ) * R ^ p.2) ≤ S_N ^ 2 := by
      let g : ℕ → ℝ := fun k => (cfCount k : ℝ) * R ^ k
      have hg_nn : ∀ k, 0 ≤ g k := fun k => by positivity
      have hdisj : Set.PairwiseDisjoint (↑(Finset.range (N + 1)) : Set ℕ) Finset.antidiagonal := by
        intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hpa hpb
        have h1 := Finset.mem_antidiagonal.mp hpa
        have h2 := Finset.mem_antidiagonal.mp hpb
        exact hab (h1.symm.trans h2)
      have hbi : ∑ n ∈ Finset.range (N + 1), ∑ p ∈ Finset.antidiagonal n, g p.1 * g p.2 =
          ∑ p ∈ (Finset.range (N + 1)).biUnion Finset.antidiagonal, g p.1 * g p.2 :=
        (Finset.sum_biUnion hdisj).symm
      have hsub : (Finset.range (N + 1)).biUnion Finset.antidiagonal ⊆
          Finset.range (N + 1) ×ˢ Finset.range (N + 1) := by
        intro p hp
        rcases Finset.mem_biUnion.mp hp with ⟨n, hn, hpn⟩
        rw [Finset.mem_range] at hn
        rw [Finset.mem_antidiagonal] at hpn
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        omega
      have hle_prod :
          ∑ p ∈ (Finset.range (N + 1)).biUnion Finset.antidiagonal, g p.1 * g p.2 ≤
            ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), g p.1 * g p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => mul_nonneg (hg_nn p.1) (hg_nn p.2)
      have hprod_eq :
          ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), g p.1 * g p.2 = S_N ^ 2 := by
        rw [Finset.sum_product, pow_two]
        simp only [← Finset.mul_sum, ← Finset.sum_mul, S_N, g]
      linarith
    have hstep_le :
        ∑ n ∈ Finset.range (N + 2), (cfCount n : ℝ) * R ^ n ≤ 1 + 2 * R * S_N ^ 2 - R * S_N := by
      have hmul := mul_le_mul_of_nonneg_left hconv_le (show 0 ≤ 2 * R by positivity)
      linarith
    have hmono : 1 + 2 * R * S_N ^ 2 - R * S_N ≤ 1 + 2 * R * y₀ ^ 2 - R * y₀ := by
      have hfac :
          (1 + 2 * R * y₀ ^ 2 - R * y₀) - (1 + 2 * R * S_N ^ 2 - R * S_N) =
            R * (y₀ - S_N) * (2 * (y₀ + S_N) - 1) := by ring
      have hy₀_ge : 1 ≤ y₀ := by
        dsimp only [y₀]
        linarith [Real.sqrt_nonneg 2]
      have h1 : 0 ≤ y₀ - S_N := sub_nonneg.mpr ih
      have h2' : 0 ≤ 2 * (y₀ + S_N) - 1 := by linarith
      have hprod : 0 ≤ R * (y₀ - S_N) * (2 * (y₀ + S_N) - 1) := by positivity
      linarith
    linarith

/-- Partial sums of `∑ f_n (3 - 2√2)^n` are bounded above by `1 + √2 / 2`. -/
theorem cfCount_partialSum_le_boundary (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (cfCount n : ℝ) * (3 - 2 * Real.sqrt 2) ^ n ≤
      1 + Real.sqrt 2 / 2 :=
  cfCount_partialSum_le_boundary_aux N

/-- Absolute summability of the Cartesian Forest generating series on `|z| ≤ 3 - 2√2`. -/
theorem summable_cfGenFun_norm {z : ℝ} (hz : |z| ≤ 3 - 2 * Real.sqrt 2) :
    Summable fun n : ℕ => ‖(cfCount n : ℝ) * z ^ n‖ := by
  have hsumR : Summable fun n : ℕ => (cfCount n : ℝ) * (3 - 2 * Real.sqrt 2) ^ n := by
    refine summable_of_sum_range_le (c := 1 + Real.sqrt 2 / 2)
      (fun n => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg radius_pos.le n))
      (fun n => ?_)
    cases n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      linarith [Real.sqrt_nonneg 2]
    | succ m =>
      exact cfCount_partialSum_le_boundary m
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hsumR
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) hz n) (Nat.cast_nonneg _)

/-- Summability of the Cartesian Forest generating series on `|z| ≤ 3 - 2√2`. -/
theorem summable_cfGenFun {z : ℝ} (hz : |z| ≤ 3 - 2 * Real.sqrt 2) :
    Summable fun n : ℕ => (cfCount n : ℝ) * z ^ n :=
  (summable_cfGenFun_norm hz).of_norm

private theorem tsum_mul_tsum_antidiagonal {f : ℕ → ℝ} (hf : Summable fun n => ‖f n‖) :
    (∑' n, f n) * (∑' n, f n) = ∑' n, ∑ p ∈ Finset.antidiagonal n, f p.1 * f p.2 := by
  rw [tsum_mul_tsum_of_summable_norm hf hf]
  have hprod_norm : Summable fun p : ℕ × ℕ => ‖f p.1 * f p.2‖ := by
    have hmul : Summable fun p : ℕ × ℕ => ‖f p.1‖ * ‖f p.2‖ :=
      hf.mul_of_nonneg hf (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    exact hmul.congr fun p => (norm_mul _ _).symm
  have hprod : Summable fun p : ℕ × ℕ => f p.1 * f p.2 := hprod_norm.of_norm
  let e : (Σ n : ℕ, {p : ℕ × ℕ // p.1 + p.2 = n}) ≃ ℕ × ℕ :=
    Equiv.sigmaFiberEquiv fun p : ℕ × ℕ => p.1 + p.2
  rw [← e.tsum_eq]
  have hsig : Summable fun x : Σ n : ℕ, {p : ℕ × ℕ // p.1 + p.2 = n} =>
      f (e x).1 * f (e x).2 := hprod.comp_injective e.injective
  rw [hsig.tsum_sigma' (fun n => (hsig.comp_injective sigma_mk_injective))]
  refine tsum_congr fun n => ?_
  let e_n : {p : ℕ × ℕ // p.1 + p.2 = n} ≃ Finset.antidiagonal n :=
    { toFun := fun ⟨p, hp⟩ => ⟨p, Finset.mem_antidiagonal.mpr hp⟩
      invFun := fun ⟨p, hp⟩ => ⟨p, Finset.mem_antidiagonal.mp hp⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [← e_n.symm.tsum_eq, tsum_fintype]
  exact Finset.sum_coe_sort (Finset.antidiagonal n) (fun p => f p.1 * f p.2)

/-- Quadratic equation satisfied by `F(z) = ∑' n, f_n z^n` on `|z| ≤ 3 - 2√2`. -/
theorem cfGenFun_tsum_quadratic {z : ℝ} (hz : |z| ≤ 3 - 2 * Real.sqrt 2) :
    2 * z * (∑' n, (cfCount n : ℝ) * z ^ n) ^ 2 -
      (1 + z) * (∑' n, (cfCount n : ℝ) * z ^ n) + 1 = 0 := by
  set F : ℝ := ∑' n, (cfCount n : ℝ) * z ^ n
  have hf_norm := summable_cfGenFun_norm hz
  have hf := summable_cfGenFun hz
  have hsq : F ^ 2 = ∑' n, ∑ p ∈ Finset.antidiagonal n,
      ((cfCount p.1 : ℝ) * z ^ p.1) * ((cfCount p.2 : ℝ) * z ^ p.2) := by
    rw [pow_two]
    exact tsum_mul_tsum_antidiagonal hf_norm
  have h2zF2 : 2 * z * F ^ 2 =
      ∑' n, ((cfCount (n + 1) : ℝ) + (cfCount n : ℝ)) * z ^ (n + 1) := by
    rw [hsq, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    have hrec := congrArg (Nat.cast (R := ℝ)) (cfCount_quadratic_rec n)
    push_cast at hrec
    rw [hrec]
    calc 2 * z * ∑ p ∈ Finset.antidiagonal n,
            ((cfCount p.1 : ℝ) * z ^ p.1) * ((cfCount p.2 : ℝ) * z ^ p.2)
        = ∑ p ∈ Finset.antidiagonal n,
            2 * z * (((cfCount p.1 : ℝ) * z ^ p.1) * ((cfCount p.2 : ℝ) * z ^ p.2)) := by
            rw [Finset.mul_sum]
      _ = ∑ p ∈ Finset.antidiagonal n,
            2 * ((cfCount p.1 : ℝ) * (cfCount p.2 : ℝ)) * z ^ (n + 1) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have hp_eq : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
            rw [← hp_eq, pow_succ, pow_add]
            ring
      _ = (2 * ∑ p ∈ Finset.antidiagonal n,
              (cfCount p.1 : ℝ) * (cfCount p.2 : ℝ)) * z ^ (n + 1) := by
            rw [Finset.mul_sum, Finset.sum_mul]
  have hshift : ∑' n, (cfCount (n + 1) : ℝ) * z ^ (n + 1) = F - 1 := by
    have h0 := hf.tsum_eq_zero_add
    have hc0 : (cfCount 0 : ℝ) * z ^ 0 = 1 := by simp [cfCount_zero]
    linarith
  have hmulz : ∑' n, (cfCount n : ℝ) * z ^ (n + 1) = z * F := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => by rw [pow_succ]; ring
  have hf_shift : Summable fun n : ℕ => (cfCount (n + 1) : ℝ) * z ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr hf
  have hf_mulz : Summable fun n : ℕ => (cfCount n : ℝ) * z ^ (n + 1) := by
    simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using hf.mul_left z
  have hsum_add :
      ∑' n, ((cfCount (n + 1) : ℝ) + (cfCount n : ℝ)) * z ^ (n + 1) = (F - 1) + z * F := by
    have heq : (fun n : ℕ => ((cfCount (n + 1) : ℝ) + (cfCount n : ℝ)) * z ^ (n + 1)) =
        fun n => (cfCount (n + 1) : ℝ) * z ^ (n + 1) + (cfCount n : ℝ) * z ^ (n + 1) := by
      funext n; ring
    rw [heq, hf_shift.tsum_add hf_mulz, hshift, hmulz]
  linarith

/-- Closed-form analytic generating function (repaired `main.tex:517`): for `z ≠ 0` with
`|z| ≤ 3 - 2√2`, the series `∑ f_n z^n` converges to `(1 + z - √(1 - 6z + z^2)) / (4z)`. -/
theorem hasSum_cfGenFun {z : ℝ} (hz0 : z ≠ 0) (hz : |z| ≤ 3 - 2 * Real.sqrt 2) :
    HasSum (fun n : ℕ => (cfCount n : ℝ) * z ^ n)
      ((1 + z - Real.sqrt (1 - 6 * z + z ^ 2)) / (4 * z)) := by
  set R : ℝ := 3 - 2 * Real.sqrt 2
  set y₀ : ℝ := 1 + Real.sqrt 2 / 2
  set F : ℝ := ∑' n, (cfCount n : ℝ) * z ^ n
  have hf := summable_cfGenFun hz
  have hR_pos : 0 < R := radius_pos
  have hsumR : Summable fun n : ℕ => (cfCount n : ℝ) * R ^ n :=
    summable_cfGenFun (by rw [abs_of_pos hR_pos])
  have hFR_le : ∑' n, (cfCount n : ℝ) * R ^ n ≤ y₀ := by
    refine hsumR.tsum_le_of_sum_range_le fun n => ?_
    cases n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      dsimp only [y₀]; linarith [Real.sqrt_nonneg 2]
    | succ m =>
      exact cfCount_partialSum_le_boundary m
  have hquad := cfGenFun_tsum_quadratic hz
  have hsq : (4 * z * F - (1 + z)) ^ 2 = 1 - 6 * z + z ^ 2 := by
    linear_combination 8 * z * hquad
  have hdisc_nn : 0 ≤ 1 - 6 * z + z ^ 2 := by rw [← hsq]; positivity
  have hsign : 4 * z * F - (1 + z) ≤ 0 := by
    have h2 := sq_sqrt_two
    by_cases hz_pos : 0 ≤ z
    · have hF_le : F ≤ y₀ := by
        have hle_R : F ≤ ∑' n, (cfCount n : ℝ) * R ^ n := by
          refine hf.tsum_le_tsum (fun n => ?_) hsumR
          have hzR : z ≤ R := by rwa [abs_of_nonneg hz_pos] at hz
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz_pos hzR n) (Nat.cast_nonneg _)
        exact hle_R.trans hFR_le
      have h4y₀_pos : 0 ≤ 4 * y₀ - 1 := by
        dsimp only [y₀]; linarith [Real.sqrt_nonneg 2]
      have hzR : z ≤ R := by rwa [abs_of_nonneg hz_pos] at hz
      have h4zF : 4 * z * F ≤ 4 * z * y₀ :=
        mul_le_mul_of_nonneg_left hF_le (by linarith)
      have hlin : (4 * y₀ - 1) * z - 1 ≤ (4 * y₀ - 1) * R - 1 := by
        nlinarith
      have hbd : (4 * y₀ - 1) * R - 1 = 0 := by
        dsimp only [R, y₀]; nlinarith [h2]
      linarith
    · push Not at hz_pos
      have hshift_F : F = 1 + ∑' n, (cfCount (n + 1) : ℝ) * z ^ (n + 1) := by
        have h0 := hf.tsum_eq_zero_add
        have hc0 : (cfCount 0 : ℝ) * z ^ 0 = 1 := by simp [cfCount_zero]
        linarith
      have hshift_R : ∑' n, (cfCount n : ℝ) * R ^ n =
          1 + ∑' n, (cfCount (n + 1) : ℝ) * R ^ (n + 1) := by
        have h0 := hsumR.tsum_eq_zero_add
        have hc0 : (cfCount 0 : ℝ) * R ^ 0 = 1 := by simp [cfCount_zero]
        linarith
      have htail_norm : Summable fun n : ℕ => ‖(cfCount (n + 1) : ℝ) * z ^ (n + 1)‖ :=
        (summable_nat_add_iff 1).mpr (summable_cfGenFun_norm hz)
      have htail_R : Summable fun n : ℕ => (cfCount (n + 1) : ℝ) * R ^ (n + 1) :=
        (summable_nat_add_iff 1).mpr hsumR
      have htail_bound :
          ‖∑' n, (cfCount (n + 1) : ℝ) * z ^ (n + 1)‖ ≤
            ∑' n, (cfCount (n + 1) : ℝ) * R ^ (n + 1) := by
        calc ‖∑' n, (cfCount (n + 1) : ℝ) * z ^ (n + 1)‖
            ≤ ∑' n, ‖(cfCount (n + 1) : ℝ) * z ^ (n + 1)‖ := norm_tsum_le_tsum_norm htail_norm
          _ ≤ ∑' n, (cfCount (n + 1) : ℝ) * R ^ (n + 1) := by
              refine htail_norm.tsum_le_tsum (fun n => ?_) htail_R
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (abs_nonneg z) hz (n + 1)) (Nat.cast_nonneg _)
      have htail_le : ∑' n, (cfCount (n + 1) : ℝ) * R ^ (n + 1) ≤ Real.sqrt 2 / 2 := by
        dsimp only [y₀] at hFR_le; linarith
      have hF_pos : 0 < F := by
        rw [Real.norm_eq_abs] at htail_bound
        have hlt : Real.sqrt 2 / 2 < 1 := by nlinarith [h2, Real.sqrt_nonneg 2]
        have habs := neg_le_of_abs_le (htail_bound.trans htail_le)
        linarith
      have h1pz : 0 < 1 + z := by
        have hzge : -R ≤ z := neg_le_of_abs_le hz
        have hRlt : R < 1 := by dsimp only [R]; nlinarith [h2, Real.sqrt_nonneg 2]
        linarith
      nlinarith
  have hroot : 4 * z * F - (1 + z) = -Real.sqrt (1 - 6 * z + z ^ 2) := by
    have hsq_eq : (-(4 * z * F - (1 + z))) ^ 2 = 1 - 6 * z + z ^ 2 := by linarith
    have hnn : 0 ≤ -(4 * z * F - (1 + z)) := by linarith
    have := Real.sqrt_sq hnn
    rw [hsq_eq] at this
    linarith
  have hF_eq : F = (1 + z - Real.sqrt (1 - 6 * z + z ^ 2)) / (4 * z) := by
    have h4z : 4 * z ≠ 0 := mul_ne_zero (by norm_num) hz0
    exact (eq_div_iff h4z).mpr (by linarith)
  rw [← hF_eq]
  exact hf.hasSum

/-- **Formalization Note 2 (`main.tex:517`)**: The `+`-sign formula
`(1 + z + √(1 - 6z + z^2)) / (4z)` printed at `main.tex:517` disagrees with the ordinary
generating function `∑' n, f_n z^n` at `z = 1 / 10` (and for all `0 < |z| < 3 - 2√2`). -/
theorem cfGenFun_plus_sign_counterexample :
    (∑' n : ℕ, (cfCount n : ℝ) * ((1 : ℝ) / 10) ^ n) ≠
      (1 + (1 : ℝ) / 10 + Real.sqrt (1 - 6 * ((1 : ℝ) / 10) + ((1 : ℝ) / 10) ^ 2)) /
        (4 * ((1 : ℝ) / 10)) := by
  have h2 := sq_sqrt_two
  have hz : |(1 : ℝ) / 10| ≤ 3 - 2 * Real.sqrt 2 := by
    rw [abs_of_pos (by norm_num)]
    nlinarith [Real.sqrt_nonneg 2]
  have hsum := (hasSum_cfGenFun (by norm_num) hz).tsum_eq
  rw [hsum]
  intro heq
  have hdisc_pos : (0 : ℝ) < 1 - 6 * ((1 : ℝ) / 10) + ((1 : ℝ) / 10) ^ 2 := by norm_num
  have hsqrt_pos : 0 < Real.sqrt (1 - 6 * ((1 : ℝ) / 10) + ((1 : ℝ) / 10) ^ 2) :=
    Real.sqrt_pos.mpr hdisc_pos
  have h4z : (4 * ((1 : ℝ) / 10)) ≠ 0 := by norm_num
  have hnum := (div_left_inj₀ h4z).mp heq
  linarith

/-! ### Part 2: Exact Trigonometric Integral Representation -/

private theorem integral_exp_int_mul_I_neg_pi_pi (m : ℤ) :
    (∫ θ in (-Real.pi)..Real.pi, Complex.exp ((m : ℂ) * Complex.I * θ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      Complex.real_smul, mul_one]
    push_cast
    ring
  · have hc : (m : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    rw [integral_exp_mul_complex hc]
    have hshift : (m : ℂ) * Complex.I * (Real.pi : ℂ) =
        (m : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ) + (m : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hshift, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div]

private theorem intervalIntegral_finset_sum_complex {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℂ) (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ θ in a..b, ∑ i ∈ s, f i θ) = ∑ i ∈ s, ∫ θ in a..b, f i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hfx : IntervalIntegrable (f x) volume a b := hf x (Finset.mem_insert_self x s)
    have hfs : IntervalIntegrable (fun θ => ∑ i ∈ s, f i θ) volume a b := by
      have : ∀ t : Finset ι, (∀ i ∈ t, IntervalIntegrable (f i) volume a b) →
          IntervalIntegrable (fun θ => ∑ i ∈ t, f i θ) volume a b := by
        intro t
        induction t using Finset.induction_on with
        | empty => intro _; simp
        | insert y t hy iht =>
          intro hft
          have h1 := hft y (Finset.mem_insert_self y t)
          have h2 := iht fun i hi => hft i (Finset.mem_insert_of_mem hi)
          have heq : (fun θ => ∑ i ∈ insert y t, f i θ) =
              fun θ => f y θ + ∑ i ∈ t, f i θ := funext fun θ => Finset.sum_insert hy
          rw [heq]
          exact h1.add h2
      exact this s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun θ => ∑ i ∈ insert x s, f i θ) =
        fun θ => f x θ + ∑ i ∈ s, f i θ := funext fun θ => Finset.sum_insert hx
    rw [heq, intervalIntegral.integral_add hfx hfs, Finset.sum_insert hx,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private theorem schroderPoly_eval_circle (θ : ℝ) :
    Polynomial.eval₂ (Int.castRingHom ℂ) ((Real.sqrt 2 : ℂ) * Complex.exp (Complex.I * θ))
        schroderPoly =
      Complex.exp (Complex.I * θ) * ((3 * Real.sqrt 2 + 4 * Real.cos θ : ℝ) : ℂ) := by
  rw [schroderPoly_eq]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_ofNat, map_ofNat]
  have hsqrt2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast sq_sqrt_two
  have hexp_cos : Complex.exp (Complex.I * θ) + Complex.exp (-(Complex.I * θ)) =
      2 * (Real.cos θ : ℂ) := by
    have h1 : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := mul_comm _ _
    have h2 : -(Complex.I * (θ : ℂ)) = (-(θ : ℝ) : ℂ) * Complex.I := by ring
    rw [h2, h1, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]
    ring
  have hprod : Complex.exp (Complex.I * θ) * Complex.exp (-(Complex.I * θ)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h2 : (2 : ℂ) + 2 * Complex.exp (Complex.I * θ) ^ 2 =
      Complex.exp (Complex.I * θ) * (4 * (Real.cos θ : ℂ)) := by
    calc (2 : ℂ) + 2 * Complex.exp (Complex.I * θ) ^ 2
        = 2 * (Complex.exp (Complex.I * θ) * Complex.exp (-(Complex.I * θ))) +
            2 * Complex.exp (Complex.I * θ) ^ 2 := by rw [hprod, mul_one]
      _ = Complex.exp (Complex.I * θ) *
            (2 * (Complex.exp (Complex.I * θ) + Complex.exp (-(Complex.I * θ)))) := by ring
      _ = Complex.exp (Complex.I * θ) * (4 * (Real.cos θ : ℂ)) := by rw [hexp_cos]; ring
  calc (2 : ℂ) + 3 * ((Real.sqrt 2 : ℂ) * Complex.exp (Complex.I * θ)) +
          ((Real.sqrt 2 : ℂ) * Complex.exp (Complex.I * θ)) ^ 2
      = ((2 : ℂ) + 2 * Complex.exp (Complex.I * θ) ^ 2) +
          3 * (Real.sqrt 2 : ℂ) * Complex.exp (Complex.I * θ) := by
          rw [mul_pow, hsqrt2]; ring
    _ = Complex.exp (Complex.I * θ) * (4 * (Real.cos θ : ℂ)) +
          3 * (Real.sqrt 2 : ℂ) * Complex.exp (Complex.I * θ) := by rw [h2]
    _ = Complex.exp (Complex.I * θ) * ((3 * Real.sqrt 2 + 4 * Real.cos θ : ℝ) : ℂ) := by
          push_cast; ring

/-- Exact trigonometric integral representation of `n * f_n / (3 + 2√2)^n` for all `n ≥ 1`. -/
theorem cfCount_integral_repr (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * (cfCount n : ℝ) / (3 + 2 * Real.sqrt 2) ^ n =
      (Real.sqrt 2 / (4 * Real.pi)) *
        ∫ θ in (-Real.pi)..Real.pi,
          Real.cos θ * ((3 * Real.sqrt 2 + 4 * Real.cos θ) / (3 * Real.sqrt 2 + 4)) ^ n := by
  set P : Polynomial ℤ := schroderPoly ^ n
  have hdeg : P.natDegree ≤ 2 * n := by
    have hdeg1 : schroderPoly.natDegree ≤ 2 := by
      rw [schroderPoly_eq]
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · simp
        · exact le_trans (Polynomial.natDegree_mul_le) (by simp)
      · exact le_trans (Polynomial.natDegree_pow_le) (by simp)
    exact le_trans Polynomial.natDegree_pow_le (by
      calc n * schroderPoly.natDegree ≤ n * 2 := Nat.mul_le_mul_left n hdeg1
        _ = 2 * n := Nat.mul_comm n 2)
  let g : ℝ → ℂ := fun θ =>
    Polynomial.eval₂ (Int.castRingHom ℂ) ((Real.sqrt 2 : ℂ) * Complex.exp (Complex.I * θ)) P *
      Complex.exp (-((n - 1 : ℕ) : ℂ) * Complex.I * θ)
  have hg_factored : ∀ θ : ℝ, g θ =
      Complex.exp (Complex.I * θ) * ((3 * Real.sqrt 2 + 4 * Real.cos θ : ℝ) : ℂ) ^ n := by
    intro θ
    dsimp only [g, P]
    rw [Polynomial.eval₂_pow, schroderPoly_eval_circle, mul_pow]
    have hexp_pow : Complex.exp (Complex.I * θ) ^ n *
        Complex.exp (-((n - 1 : ℕ) : ℂ) * Complex.I * θ) = Complex.exp (Complex.I * θ) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      have hn1 : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
        rw [Nat.cast_sub hn, Nat.cast_one]
      rw [hn1]; ring
    calc Complex.exp (Complex.I * θ) ^ n *
            ((3 * Real.sqrt 2 + 4 * Real.cos θ : ℝ) : ℂ) ^ n *
            Complex.exp (-((n - 1 : ℕ) : ℂ) * Complex.I * θ)
        = (Complex.exp (Complex.I * θ) ^ n *
            Complex.exp (-((n - 1 : ℕ) : ℂ) * Complex.I * θ)) *
            ((3 * Real.sqrt 2 + 4 * Real.cos θ : ℝ) : ℂ) ^ n := by ring
      _ = Complex.exp (Complex.I * θ) *
            ((3 * Real.sqrt 2 + 4 * Real.cos θ : ℝ) : ℂ) ^ n := by rw [hexp_pow]
  have hg_expand : ∀ θ : ℝ, g θ =
      ∑ k ∈ Finset.range (2 * n + 1),
        ((P.coeff k : ℂ) * (Real.sqrt 2 : ℂ) ^ k) *
          Complex.exp (((k : ℤ) - ((n - 1 : ℕ) : ℤ) : ℤ) * Complex.I * θ) := by
    intro θ
    dsimp only [g]
    have heval := Polynomial.eval₂_eq_sum_range' (f := Int.castRingHom ℂ)
      (x := (Real.sqrt 2 : ℂ) * Complex.exp (Complex.I * θ)) (p := P) (n := 2 * n + 1)
      (Nat.lt_succ_of_le hdeg)
    rw [heval, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [eq_intCast, mul_pow, ← Complex.exp_nat_mul]
    have hexp : Complex.exp ((k : ℂ) * (Complex.I * (θ : ℂ))) *
        Complex.exp (-((n - 1 : ℕ) : ℂ) * Complex.I * (θ : ℂ)) =
        Complex.exp (((k : ℤ) - ((n - 1 : ℕ) : ℤ) : ℤ) * Complex.I * (θ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    calc (P.coeff k : ℂ) * ((Real.sqrt 2 : ℂ) ^ k * Complex.exp ((k : ℂ) * (Complex.I * (θ : ℂ)))) *
            Complex.exp (-((n - 1 : ℕ) : ℂ) * Complex.I * (θ : ℂ))
        = ((P.coeff k : ℂ) * (Real.sqrt 2 : ℂ) ^ k) *
            (Complex.exp ((k : ℂ) * (Complex.I * (θ : ℂ))) *
              Complex.exp (-((n - 1 : ℕ) : ℂ) * Complex.I * (θ : ℂ))) := by ring
      _ = ((P.coeff k : ℂ) * (Real.sqrt 2 : ℂ) ^ k) *
            Complex.exp (((k : ℤ) - ((n - 1 : ℕ) : ℤ) : ℤ) * Complex.I * (θ : ℂ)) := by rw [hexp]
  have hint_expand :
      (∫ θ in (-Real.pi)..Real.pi, g θ) =
        (2 * Real.pi : ℂ) * ((2 * n * cfCount n : ℕ) : ℂ) * (Real.sqrt 2 : ℂ) ^ (n - 1) := by
    have hcongr : (∫ θ in (-Real.pi)..Real.pi, g θ) =
        ∫ θ in (-Real.pi)..Real.pi, ∑ k ∈ Finset.range (2 * n + 1),
          ((P.coeff k : ℂ) * (Real.sqrt 2 : ℂ) ^ k) *
            Complex.exp (((k : ℤ) - ((n - 1 : ℕ) : ℤ) : ℤ) * Complex.I * θ) :=
      intervalIntegral.integral_congr fun θ _ => hg_expand θ
    rw [hcongr, intervalIntegral_finset_sum_complex]
    · have hterm : ∀ k ∈ Finset.range (2 * n + 1),
          (∫ θ in (-Real.pi)..Real.pi,
            ((P.coeff k : ℂ) * (Real.sqrt 2 : ℂ) ^ k) *
              Complex.exp (((k : ℤ) - ((n - 1 : ℕ) : ℤ) : ℤ) * Complex.I * θ)) =
          if k = n - 1 then
            ((P.coeff (n - 1) : ℂ) * (Real.sqrt 2 : ℂ) ^ (n - 1)) * (2 * Real.pi : ℂ)
          else 0 := by
        intro k _
        rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I_neg_pi_pi]
        by_cases hk : k = n - 1
        · subst hk
          simp
        · have hne : ((k : ℤ) - ((n - 1 : ℕ) : ℤ)) ≠ 0 := by omega
          simp [hk, hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      have hmem : n - 1 ∈ Finset.range (2 * n + 1) := Finset.mem_range.mpr (by omega)
      simp only [hmem, ↓reduceIte]
      have hcoeff : P.coeff (n - 1) = (2 * n * cfCount n : ℤ) :=
        coeff_schroderPoly_pow_eq n hn
      rw [hcoeff]
      push_cast; ring
    · intro k _
      exact (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hint_re :
      (∫ θ in (-Real.pi)..Real.pi, Real.cos θ * (3 * Real.sqrt 2 + 4 * Real.cos θ) ^ n) =
        2 * Real.pi * (2 * (n : ℝ) * (cfCount n : ℝ)) * Real.sqrt 2 ^ (n - 1) := by
    have hg_cont : Continuous g := by
      have : g = fun θ : ℝ => Complex.exp (Complex.I * (θ : ℂ)) *
          ((3 * Real.sqrt 2 + 4 * Real.cos θ : ℝ) : ℂ) ^ n := funext hg_factored
      rw [this]; fun_prop
    have hre := intervalIntegral.intervalIntegral_re
      (hg_cont.intervalIntegrable (μ := volume) (-Real.pi) Real.pi)
    have hlhs : (∫ θ in (-Real.pi)..Real.pi, RCLike.re (g θ)) =
        ∫ θ in (-Real.pi)..Real.pi, Real.cos θ * (3 * Real.sqrt 2 + 4 * Real.cos θ) ^ n := by
      refine intervalIntegral.integral_congr fun θ _ => ?_
      rw [hg_factored θ, ← Complex.ofReal_pow]
      have h1 : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := mul_comm _ _
      rw [h1, Complex.exp_mul_I]
      change ((Complex.cos ↑θ + Complex.sin ↑θ * Complex.I) *
        (((3 * Real.sqrt 2 + 4 * Real.cos θ) ^ n : ℝ) : ℂ)).re = _
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [← hlhs, hre, hint_expand]
    have hcast : (2 * Real.pi : ℂ) * ((2 * n * cfCount n : ℕ) : ℂ) * (Real.sqrt 2 : ℂ) ^ (n - 1) =
        (((2 * Real.pi * (2 * (n : ℝ) * (cfCount n : ℝ)) * Real.sqrt 2 ^ (n - 1) : ℝ) : ℂ)) := by
      push_cast; rfl
    rw [hcast]
    exact Complex.ofReal_re _
  have hA_pos : (0 : ℝ) < 3 * Real.sqrt 2 + 4 := by positivity
  have hA_factor : (3 * Real.sqrt 2 + 4) ^ n =
      Real.sqrt 2 * Real.sqrt 2 ^ (n - 1) * (3 + 2 * Real.sqrt 2) ^ n := by
    have hbase : 3 * Real.sqrt 2 + 4 = Real.sqrt 2 * (3 + 2 * Real.sqrt 2) := by
      have h2 := sq_sqrt_two; nlinarith
    rw [hbase, mul_pow]
    have hpow : Real.sqrt 2 ^ n = Real.sqrt 2 * Real.sqrt 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    rw [hpow]
  have hdiv :
      (∫ θ in (-Real.pi)..Real.pi,
          Real.cos θ * ((3 * Real.sqrt 2 + 4 * Real.cos θ) / (3 * Real.sqrt 2 + 4)) ^ n) =
        (∫ θ in (-Real.pi)..Real.pi, Real.cos θ * (3 * Real.sqrt 2 + 4 * Real.cos θ) ^ n) /
          (3 * Real.sqrt 2 + 4) ^ n := by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [div_pow, mul_div_assoc]
  rw [hdiv, hint_re, hA_factor]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hrt2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hrt2p : Real.sqrt 2 ^ (n - 1) ≠ 0 := pow_ne_zero _ hrt2
  have hbase_pos : (3 + 2 * Real.sqrt 2) ^ n ≠ 0 := by positivity
  field_simp
  ring

/-! ### Part 3: Laplace Asymptotics via Dominated Convergence (`main.tex:522`) -/

private theorem sin_half_sq_eq (θ : ℝ) :
    1 - (3 * Real.sqrt 2 + 4 * Real.cos θ) / (3 * Real.sqrt 2 + 4) =
      8 / (3 * Real.sqrt 2 + 4) * Real.sin (θ / 2) ^ 2 := by
  have hA : (3 * Real.sqrt 2 + 4 : ℝ) ≠ 0 := by positivity
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul' (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    linarith
  rw [hcos]
  field_simp
  ring

private theorem base_ratio_pos (θ : ℝ) :
    0 < (3 * Real.sqrt 2 + 4 * Real.cos θ) / (3 * Real.sqrt 2 + 4) := by
  have hA : (0 : ℝ) < 3 * Real.sqrt 2 + 4 := by positivity
  have hnum : 0 < 3 * Real.sqrt 2 + 4 * Real.cos θ := by
    have h2 := sq_sqrt_two
    have hgt : (4 : ℝ) < 3 * Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
    have hcos := Real.neg_one_le_cos θ
    linarith
  exact div_pos hnum hA

private theorem jordan_sin_half {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    θ ^ 2 / Real.pi ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
  have h1 : 0 ≤ |θ| / 2 := by positivity
  have h2 : |θ| / 2 ≤ Real.pi / 2 := by linarith
  have hj := Real.mul_le_sin h1 h2
  have hsimp : 2 / Real.pi * (|θ| / 2) = |θ| / Real.pi := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  rw [hsimp] at hj
  have habs_sin : Real.sin (|θ| / 2) = |Real.sin (θ / 2)| := by
    rcases le_or_gt 0 θ with hge | hlt
    · rw [abs_of_nonneg hge, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by rw [abs_of_nonneg hge] at hθ; linarith))]
    · rw [abs_of_neg hlt, neg_div, Real.sin_neg]
      have hnn : 0 ≤ Real.sin (-θ / 2) := by
        have hle : -θ / 2 ≤ Real.pi := by rw [abs_of_neg hlt] at hθ; linarith
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hle
      rw [neg_div, Real.sin_neg] at hnn
      rw [abs_of_nonpos (by linarith)]
  rw [habs_sin] at hj
  have hsq := pow_le_pow_left₀ (by positivity) hj 2
  rw [div_pow, sq_abs, sq_abs] at hsq
  exact hsq

private theorem tendsto_nat_mul_sin_div_sqrt_sq (t : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * Real.sin (t / (2 * Real.sqrt (n : ℝ))) ^ 2)
      atTop (𝓝 (t ^ 2 / 4)) := by
  by_cases ht : t = 0
  · subst ht
    simp only [zero_div, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero]
    exact tendsto_const_nhds
  · have hslope : Tendsto (fun u : ℝ => u⁻¹ * Real.sin u) (𝓝[≠] 0) (𝓝 1) := by
      have h := hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_sin 0)
      simpa [Real.cos_zero, Real.sin_zero, smul_eq_mul] using h
    have harg_zero : Tendsto (fun n : ℕ => t / (2 * Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
      have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      have h2sqrt : Tendsto (fun n : ℕ => 2 * Real.sqrt (n : ℝ)) atTop atTop :=
        Filter.Tendsto.const_mul_atTop (by norm_num) hsqrt
      exact tendsto_const_nhds.div_atTop h2sqrt
    have harg_ne : ∀ᶠ n : ℕ in atTop, t / (2 * Real.sqrt (n : ℝ)) ≠ 0 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      exact div_ne_zero ht (by positivity)
    have harg : Tendsto (fun n : ℕ => t / (2 * Real.sqrt (n : ℝ))) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg_zero harg_ne
    have hcomp : Tendsto (fun n : ℕ =>
        (t / (2 * Real.sqrt (n : ℝ)))⁻¹ * Real.sin (t / (2 * Real.sqrt (n : ℝ)))) atTop (𝓝 1) :=
      hslope.comp harg
    have hsq : Tendsto (fun n : ℕ =>
        (t ^ 2 / 4) * ((t / (2 * Real.sqrt (n : ℝ)))⁻¹ *
          Real.sin (t / (2 * Real.sqrt (n : ℝ)))) ^ 2) atTop (𝓝 (t ^ 2 / 4 * 1 ^ 2)) :=
      (hcomp.pow 2).const_mul (t ^ 2 / 4)
    rw [one_pow, mul_one] at hsq
    refine hsq.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hrt_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_nn
    have hrt_ne : Real.sqrt (n : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
    field_simp
    rw [hrt_sq]
    ring

private theorem tendsto_laplace_integrand (t : ℝ) :
    Tendsto
      (fun n : ℕ =>
        if n = 0 then (0 : ℝ)
        else (Set.Ioc (-Real.pi * Real.sqrt (n : ℝ)) (Real.pi * Real.sqrt (n : ℝ))).indicator
          (fun s => Real.cos (s / Real.sqrt (n : ℝ)) *
            ((3 * Real.sqrt 2 + 4 * Real.cos (s / Real.sqrt (n : ℝ))) /
              (3 * Real.sqrt 2 + 4)) ^ n) t)
      atTop (𝓝 (Real.exp (-(2 / (3 * Real.sqrt 2 + 4)) * t ^ 2))) := by
  set A : ℝ := 3 * Real.sqrt 2 + 4
  have hA_pos : 0 < A := by positivity
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hdiv : Tendsto (fun n : ℕ => t / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt
  have hcos : Tendsto (fun n : ℕ => Real.cos (t / Real.sqrt (n : ℝ))) atTop (𝓝 1) := by
    have h := (Real.continuous_cos.tendsto 0).comp hdiv
    rw [Real.cos_zero] at h
    exact h
  let x : ℕ → ℝ := fun n => 8 / A * Real.sin (t / (2 * Real.sqrt (n : ℝ))) ^ 2
  have hx_zero : Tendsto x atTop (𝓝 0) := by
    have hdiv2 : Tendsto (fun n : ℕ => t / (2 * Real.sqrt (n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop (by norm_num) hsqrt)
    have hsin0 : Tendsto (fun n : ℕ => Real.sin (t / (2 * Real.sqrt (n : ℝ))) ^ 2) atTop (𝓝 0) := by
      have h := ((Real.continuous_sin.tendsto 0).comp hdiv2).pow 2
      simpa [Real.sin_zero] using h
    simpa [x] using hsin0.const_mul (8 / A)
  have hnx : Tendsto (fun n : ℕ => (n : ℝ) * x n) atTop (𝓝 (2 / A * t ^ 2)) := by
    have hmul := (tendsto_nat_mul_sin_div_sqrt_sq t).const_mul (8 / A)
    have hlim : 8 / A * (t ^ 2 / 4) = 2 / A * t ^ 2 := by ring
    rw [hlim] at hmul
    exact hmul.congr fun n => by dsimp only [x]; ring
  have hlog : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (1 - x n))
      atTop (𝓝 (-(2 / A) * t ^ 2)) := by
    have hlo : Tendsto (fun n : ℕ => -((n : ℝ) * x n) / (1 - x n))
        atTop (𝓝 (-(2 / A) * t ^ 2)) := by
      have h1mx : Tendsto (fun n : ℕ => 1 - x n) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub hx_zero
      have hquot := (hnx.neg).div h1mx (by norm_num)
      have hlim : -(2 / A * t ^ 2) / 1 = -(2 / A) * t ^ 2 := by ring
      rw [hlim] at hquot
      exact hquot
    have hhi : Tendsto (fun n : ℕ => -((n : ℝ) * x n)) atTop (𝓝 (-(2 / A) * t ^ 2)) := by
      simpa [neg_mul] using hnx.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [hx_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hxn
      have h1mx_pos : 0 < 1 - x n := by linarith
      have hlog_inv : Real.log ((1 - x n)⁻¹) ≤ (1 - x n)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr h1mx_pos)
      rw [Real.log_inv] at hlog_inv
      have hbound : -(x n / (1 - x n)) ≤ Real.log (1 - x n) := by
        have hrew : (1 - x n)⁻¹ - 1 = x n / (1 - x n) := by
          have hne : 1 - x n ≠ 0 := ne_of_gt h1mx_pos
          field_simp; ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg n)
      calc -((n : ℝ) * x n) / (1 - x n) = (n : ℝ) * -(x n / (1 - x n)) := by ring
        _ ≤ (n : ℝ) * Real.log (1 - x n) := hmul
    · filter_upwards [hx_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hxn
      have h1mx_pos : 0 < 1 - x n := by linarith
      have hup : Real.log (1 - x n) ≤ -x n := by
        have := Real.log_le_sub_one_of_pos h1mx_pos
        linarith
      have hmul := mul_le_mul_of_nonneg_left hup (Nat.cast_nonneg n)
      linarith
  have hpow : Tendsto
      (fun n : ℕ => ((3 * Real.sqrt 2 + 4 * Real.cos (t / Real.sqrt (n : ℝ))) / A) ^ n)
      atTop (𝓝 (Real.exp (-(2 / A) * t ^ 2))) := by
    have hexp := (Real.continuous_exp.tendsto _).comp hlog
    refine hexp.congr fun n => ?_
    dsimp only [Function.comp_def]
    have hpos := base_ratio_pos (t / Real.sqrt (n : ℝ))
    have h1mx : 1 - x n = (3 * Real.sqrt 2 + 4 * Real.cos (t / Real.sqrt (n : ℝ))) / A := by
      have hs := sin_half_sq_eq (t / Real.sqrt (n : ℝ))
      have hdiv2 : t / Real.sqrt (n : ℝ) / 2 = t / (2 * Real.sqrt (n : ℝ)) := by ring
      rw [hdiv2] at hs
      dsimp only [x, A] at hs ⊢
      linarith
    rw [h1mx, ← Real.rpow_natCast, Real.rpow_def_of_pos hpos, mul_comm]
  have hprod : Tendsto
      (fun n : ℕ => Real.cos (t / Real.sqrt (n : ℝ)) *
        ((3 * Real.sqrt 2 + 4 * Real.cos (t / Real.sqrt (n : ℝ))) / A) ^ n)
      atTop (𝓝 (1 * Real.exp (-(2 / A) * t ^ 2))) :=
    hcos.mul hpow
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  have hgt : ∀ᶠ n : ℕ in atTop, |t| < Real.pi * Real.sqrt (n : ℝ) :=
    (Filter.Tendsto.const_mul_atTop Real.pi_pos hsqrt).eventually (Filter.eventually_gt_atTop |t|)
  filter_upwards [Filter.eventually_ge_atTop 1, hgt] with n hn hmem
  have hn0 : n ≠ 0 := by omega
  have hIoc : t ∈ Set.Ioc (-Real.pi * Real.sqrt (n : ℝ)) (Real.pi * Real.sqrt (n : ℝ)) := by
    have h1 := neg_lt_of_abs_lt hmem
    have h2 := lt_of_abs_lt hmem
    exact ⟨by linarith, by linarith⟩
  simp only [hn0, ↓reduceIte, Set.indicator_of_mem hIoc, A]

/-- Core Laplace limit:
`√n * (n * f_n / (3 + 2√2)^n) → √(3√2 + 4) / (4 * √π)`. -/
theorem tendsto_cfCount_normalized :
    Tendsto
      (fun n : ℕ =>
        Real.sqrt (n : ℝ) * ((n : ℝ) * (cfCount n : ℝ) / (3 + 2 * Real.sqrt 2) ^ n))
      atTop (𝓝 (Real.sqrt (3 * Real.sqrt 2 + 4) / (4 * Real.sqrt Real.pi))) := by
  set A : ℝ := 3 * Real.sqrt 2 + 4
  have hA_pos : 0 < A := by positivity
  set c : ℝ := 8 / (Real.pi ^ 2 * A)
  have hc_pos : 0 < c := by positivity
  let F : ℕ → ℝ → ℝ := fun n t =>
    if n = 0 then 0
    else (Set.Ioc (-Real.pi * Real.sqrt (n : ℝ)) (Real.pi * Real.sqrt (n : ℝ))).indicator
      (fun s => Real.cos (s / Real.sqrt (n : ℝ)) *
        ((3 * Real.sqrt 2 + 4 * Real.cos (s / Real.sqrt (n : ℝ))) / A) ^ n) t
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) volume := by
    intro n
    by_cases hn : n = 0
    · simp only [F, hn, ↓reduceIte]
      exact aestronglyMeasurable_const
    · simp only [F, hn, ↓reduceIte]
      have hcont : Continuous fun s : ℝ => Real.cos (s / Real.sqrt (n : ℝ)) *
          ((3 * Real.sqrt 2 + 4 * Real.cos (s / Real.sqrt (n : ℝ))) / A) ^ n := by fun_prop
      exact hcont.aestronglyMeasurable.indicator measurableSet_Ioc
  have hbound_int : Integrable (fun t : ℝ => Real.exp (-c * t ^ 2)) volume :=
    integrable_exp_neg_mul_sq hc_pos
  have hF_bound : ∀ n, ∀ᵐ t ∂volume, ‖F n t‖ ≤ Real.exp (-c * t ^ 2) := by
    intro n
    filter_upwards with t
    by_cases hn : n = 0
    · simp only [F, hn, ↓reduceIte, norm_zero]
      exact (Real.exp_pos _).le
    · simp only [F, hn, ↓reduceIte]
      by_cases ht : t ∈ Set.Ioc (-Real.pi * Real.sqrt (n : ℝ)) (Real.pi * Real.sqrt (n : ℝ))
      · rw [Set.indicator_of_mem ht]
        set θ : ℝ := t / Real.sqrt (n : ℝ)
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
        have hθ_abs : |θ| ≤ Real.pi := by
          rw [abs_div, abs_of_pos hrt_pos, div_le_iff₀ hrt_pos]
          rw [abs_le]
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hj := jordan_sin_half hθ_abs
        have hbase_nn : 0 ≤ (3 * Real.sqrt 2 + 4 * Real.cos θ) / A := (base_ratio_pos θ).le
        have hbase_le : (3 * Real.sqrt 2 + 4 * Real.cos θ) / A ≤ Real.exp (-c * θ ^ 2) := by
          have hs := sin_half_sq_eq θ
          have h1 : (3 * Real.sqrt 2 + 4 * Real.cos θ) / A ≤ 1 - c * θ ^ 2 := by
            have hmul : 8 / A * (θ ^ 2 / Real.pi ^ 2) ≤ 8 / A * Real.sin (θ / 2) ^ 2 :=
              mul_le_mul_of_nonneg_left hj (by positivity)
            have hc_eq : c * θ ^ 2 = 8 / A * (θ ^ 2 / Real.pi ^ 2) := by
              dsimp only [c]
              have hpi_ne : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
              have hA_ne : A ≠ 0 := ne_of_gt hA_pos
              field_simp
            dsimp only [A] at hs hmul hc_eq ⊢
            linarith
          have h2 := Real.add_one_le_exp (-c * θ ^ 2)
          linarith
        have hpow_le : ((3 * Real.sqrt 2 + 4 * Real.cos θ) / A) ^ n ≤ Real.exp (-c * t ^ 2) := by
          calc ((3 * Real.sqrt 2 + 4 * Real.cos θ) / A) ^ n
              ≤ (Real.exp (-c * θ ^ 2)) ^ n := pow_le_pow_left₀ hbase_nn hbase_le n
            _ = Real.exp ((n : ℝ) * (-c * θ ^ 2)) := (Real.exp_nat_mul _ n).symm
            _ = Real.exp (-c * t ^ 2) := by
                congr 1
                dsimp only [θ]
                rw [div_pow, Real.sq_sqrt hn_pos.le]
                have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
                field_simp
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hbase_nn n)]
        calc |Real.cos θ| * ((3 * Real.sqrt 2 + 4 * Real.cos θ) / A) ^ n
            ≤ 1 * Real.exp (-c * t ^ 2) :=
              mul_le_mul (Real.abs_cos_le_one θ) hpow_le (pow_nonneg hbase_nn n) zero_le_one
          _ = Real.exp (-c * t ^ 2) := one_mul _
      · rw [Set.indicator_of_notMem ht, norm_zero]
        exact (Real.exp_pos _).le
  have hF_lim : ∀ᵐ t ∂volume, Tendsto (fun n => F n t) atTop (𝓝 (Real.exp (-(2 / A) * t ^ 2))) :=
    Filter.Eventually.of_forall fun t => tendsto_laplace_integrand t
  have hdom := MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun t => Real.exp (-c * t ^ 2)) hF_meas hbound_int hF_bound hF_lim
  have hgauss : (∫ t : ℝ, Real.exp (-(2 / A) * t ^ 2)) = Real.sqrt (Real.pi * A / 2) := by
    rw [integral_gaussian (2 / A)]
    congr 1
    field_simp
  rw [hgauss] at hdom
  have hscaled := hdom.const_mul (Real.sqrt 2 / (4 * Real.pi))
  have hconst : Real.sqrt 2 / (4 * Real.pi) * Real.sqrt (Real.pi * A / 2) =
      Real.sqrt A / (4 * Real.sqrt Real.pi) := by
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hprod : Real.sqrt 2 * Real.sqrt (Real.pi * A / 2) = Real.sqrt (Real.pi * A) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    have hsplit : Real.sqrt (Real.pi * A) = Real.sqrt Real.pi * Real.sqrt A :=
      Real.sqrt_mul hpi_pos.le A
    have hpi_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt hpi_pos.le
    have hrtpi_ne : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpi_pos)
    calc Real.sqrt 2 / (4 * Real.pi) * Real.sqrt (Real.pi * A / 2)
        = (Real.sqrt 2 * Real.sqrt (Real.pi * A / 2)) / (4 * Real.pi) := by ring
      _ = (Real.sqrt Real.pi * Real.sqrt A) / (4 * (Real.sqrt Real.pi * Real.sqrt Real.pi)) := by
          rw [hprod, hsplit, hpi_sq]
      _ = Real.sqrt A / (4 * Real.sqrt Real.pi) := by field_simp
  rw [hconst] at hscaled
  refine hscaled.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : n ≠ 0 := by omega
  have hrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hrt_ne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt hrt_pos
  have hint_eq : (∫ t : ℝ, F n t) =
      Real.sqrt (n : ℝ) *
        ∫ θ in (-Real.pi)..Real.pi,
          Real.cos θ * ((3 * Real.sqrt 2 + 4 * Real.cos θ) / A) ^ n := by
    simp only [F, hn0, ↓reduceIte]
    rw [MeasureTheory.integral_indicator measurableSet_Ioc]
    have hle : -Real.pi * Real.sqrt (n : ℝ) ≤ Real.pi * Real.sqrt (n : ℝ) := by
      have : 0 < Real.pi * Real.sqrt (n : ℝ) := mul_pos Real.pi_pos hrt_pos
      linarith
    rw [← intervalIntegral.integral_of_le hle]
    have hcomp := intervalIntegral.integral_comp_div
      (f := fun θ => Real.cos θ * ((3 * Real.sqrt 2 + 4 * Real.cos θ) / A) ^ n)
      (a := -Real.pi * Real.sqrt (n : ℝ)) (b := Real.pi * Real.sqrt (n : ℝ)) hrt_ne
    rw [hcomp, smul_eq_mul]
    congr 1
    have h1 : -Real.pi * Real.sqrt (n : ℝ) / Real.sqrt (n : ℝ) = -Real.pi := by field_simp
    have h2 : Real.pi * Real.sqrt (n : ℝ) / Real.sqrt (n : ℝ) = Real.pi := by field_simp
    rw [h1, h2]
  rw [hint_eq, cfCount_integral_repr n hn]
  ring

/-- **Repaired Asymptotic Enumeration (`main.tex:522`)**:
The number `f_n = cfCount n` of `n`-node Cartesian Forests satisfies
`f_n ∼ (√(3√2 + 4) / (4 * √(n^3 * π))) * (3 + 2√2)^n`. -/
theorem cfCount_asymptotic :
    Tendsto
      (fun n : ℕ =>
        (cfCount n : ℝ) /
          ((Real.sqrt (3 * Real.sqrt 2 + 4) / (4 * Real.sqrt ((n : ℝ) ^ 3 * Real.pi))) *
            (3 + 2 * Real.sqrt 2) ^ n))
      atTop (𝓝 1) := by
  set L : ℝ := Real.sqrt (3 * Real.sqrt 2 + 4) / (4 * Real.sqrt Real.pi)
  have hL_pos : 0 < L := by positivity
  have hdiv := tendsto_cfCount_normalized.div_const L
  rw [div_self (ne_of_gt hL_pos)] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsqrt_n3 : Real.sqrt ((n : ℝ) ^ 3 * Real.pi) =
      (n : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt Real.pi := by
    have h1 : (n : ℝ) ^ 3 * Real.pi = (n : ℝ) ^ 2 * ((n : ℝ) * Real.pi) := by ring
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn_pos.le,
      Real.sqrt_mul hn_pos.le Real.pi, mul_assoc]
  rw [hsqrt_n3]
  dsimp only [L]
  have hrt_n : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
  have hrt_pi : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpi_pos)
  have hrt_A : Real.sqrt (3 * Real.sqrt 2 + 4) ≠ 0 := by positivity
  have hpow_ne : (3 + 2 * Real.sqrt 2) ^ n ≠ 0 := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  field_simp

private theorem sqrt_shift_identity :
    Real.sqrt (3 * Real.sqrt 2 - 4) * (3 + 2 * Real.sqrt 2) =
      Real.sqrt (3 * Real.sqrt 2 + 4) := by
  have h2 := sq_sqrt_two
  have hnn1 : 0 ≤ 3 * Real.sqrt 2 - 4 := by nlinarith [Real.sqrt_nonneg 2]
  have hnn2 : 0 ≤ 3 + 2 * Real.sqrt 2 := by positivity
  rw [← Real.sqrt_sq hnn2, ← Real.sqrt_mul hnn1]
  congr 1
  nlinarith [h2]

/-- **Bouvel–Pergola–Pinzani Asymptotic for Small Schröder Numbers** (`s_n = Nat.smallSchroder n`,
matching the formula quoted at `main.tex:522` for `n`-leaf Schröder trees = `(n - 1)`-node
Cartesian Forests): `s_n ∼ (√(3√2 - 4) / (4 * √(n^3 * π))) * (3 + 2√2)^n`. -/
theorem smallSchroder_asymptotic :
    Tendsto
      (fun n : ℕ =>
        (Nat.smallSchroder n : ℝ) /
          ((Real.sqrt (3 * Real.sqrt 2 - 4) / (4 * Real.sqrt ((n : ℝ) ^ 3 * Real.pi))) *
            (3 + 2 * Real.sqrt 2) ^ n))
      atTop (𝓝 1) := by
  have hshift : Tendsto
      (fun n : ℕ =>
        (cfCount n : ℝ) /
          ((Real.sqrt (3 * Real.sqrt 2 + 4) / (4 * Real.sqrt ((n : ℝ) ^ 3 * Real.pi))) *
            (3 + 2 * Real.sqrt 2) ^ n))
      atTop (𝓝 1) := cfCount_asymptotic
  have hratio_n : Tendsto (fun n : ℕ => Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 3 / (n : ℝ) ^ 3))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [add_zero] at hinv
      refine hinv.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp
    have h3 : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 3) atTop (𝓝 (1 ^ 3)) :=
      h1.pow 3
    rw [one_pow] at h3
    have hrt := (Real.continuous_sqrt.tendsto 1).comp h3
    rw [Real.sqrt_one] at hrt
    exact hrt.congr fun n => by dsimp only [Function.comp_def]; rw [div_pow]
  have hmul : Tendsto
      (fun n : ℕ =>
        ((cfCount n : ℝ) /
          ((Real.sqrt (3 * Real.sqrt 2 + 4) / (4 * Real.sqrt ((n : ℝ) ^ 3 * Real.pi))) *
            (3 + 2 * Real.sqrt 2) ^ n)) *
        Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 3 / (n : ℝ) ^ 3))
      atTop (𝓝 (1 * 1)) := hshift.mul hratio_n
  rw [mul_one] at hmul
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [← cfCount_eq_smallSchroder n]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hrt_ratio : Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 3 / (n : ℝ) ^ 3) =
      Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 3 * Real.pi) / Real.sqrt ((n : ℝ) ^ 3 * Real.pi) := by
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  rw [hrt_ratio, pow_succ, ← sqrt_shift_identity]
  have h2 := sq_sqrt_two
  have hdiff_pos : 0 < 3 * Real.sqrt 2 - 4 := by nlinarith [Real.sqrt_nonneg 2]
  have hrt_diff : Real.sqrt (3 * Real.sqrt 2 - 4) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdiff_pos)
  have hbase_ne : (3 + 2 * Real.sqrt 2) ≠ 0 := by positivity
  have hpow_ne : (3 + 2 * Real.sqrt 2) ^ n ≠ 0 := by positivity
  have hrt1 : Real.sqrt ((n : ℝ) ^ 3 * Real.pi) ≠ 0 := by positivity
  have hrt2 : Real.sqrt (((n + 1 : ℕ) : ℝ) ^ 3 * Real.pi) ≠ 0 := by positivity
  field_simp
  rw [pow_succ]
  ring

/-- **Formalization Note 3 (`main.tex:522`)**: Because `f_n = Nat.smallSchroder (n + 1)` is
shifted by one index relative to `s_n = Nat.smallSchroder n`, the unshifted formula printed at
`main.tex:522` has asymptotic ratio `3 + 2√2 ≠ 1` rather than `1`. -/
theorem cfCount_asymptotic_unshifted_false :
    ¬ Tendsto
        (fun n : ℕ =>
          (cfCount n : ℝ) /
            ((Real.sqrt (3 * Real.sqrt 2 - 4) / (4 * Real.sqrt ((n : ℝ) ^ 3 * Real.pi))) *
              (3 + 2 * Real.sqrt 2) ^ n))
        atTop (𝓝 1) := by
  have hlim : Tendsto
      (fun n : ℕ =>
        (cfCount n : ℝ) /
          ((Real.sqrt (3 * Real.sqrt 2 - 4) / (4 * Real.sqrt ((n : ℝ) ^ 3 * Real.pi))) *
            (3 + 2 * Real.sqrt 2) ^ n))
      atTop (𝓝 (3 + 2 * Real.sqrt 2)) := by
    have hmul := cfCount_asymptotic.const_mul (3 + 2 * Real.sqrt 2)
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [← sqrt_shift_identity]
    have h2 := sq_sqrt_two
    have hdiff_pos : 0 < 3 * Real.sqrt 2 - 4 := by nlinarith [Real.sqrt_nonneg 2]
    have hrt_diff : Real.sqrt (3 * Real.sqrt 2 - 4) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdiff_pos)
    have hbase_ne : (3 + 2 * Real.sqrt 2) ≠ 0 := by positivity
    have hpow_ne : (3 + 2 * Real.sqrt 2) ^ n ≠ 0 := by positivity
    have hrt : Real.sqrt ((n : ℝ) ^ 3 * Real.pi) ≠ 0 := by
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have : (0 : ℝ) < Real.pi := Real.pi_pos
      positivity
    field_simp
  intro h1
  have heq : (3 + 2 * Real.sqrt 2 : ℝ) = 1 := tendsto_nhds_unique hlim h1
  linarith [Real.sqrt_nonneg 2]

end Papers.arxiv_2506_02704
