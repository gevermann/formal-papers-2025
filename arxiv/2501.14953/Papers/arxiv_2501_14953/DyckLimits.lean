module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zdzislaw Burda, Desmond A. Johnston,
   "Partition Function Zeros of Paths and Normalization Zeros of ASEPS", arXiv:2501.14953 (v1),
   https://arxiv.org/abs/2501.14953v1, DOI: https://doi.org/10.3390/e27020183. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14953.Defs
public import Papers.arxiv_2501_14953.DyckPaths

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Dyck Walk Finite-Size Moments, Subcritical Limits, and Critical Exact Identities

Finite-size moment derivative identities, subcritical (`0 < v < 1/2`) thermodynamic limits,
and exact central-binomial partition and first-moment sums at `v = 1/2`.

## Main declarations

1. **Finite-size identities**: `catalan_pos`, `canonicalPartition_dyck_one`,
   `fixedParticlePartition_dyck_re`, `fixedParticlePartition_dyck_pos`,
   `hasDerivAt_dyck_weighted`, `dyckMeanExcursions_eq_neg_mul_deriv_log`,
   `dyckVariance_eq_neg_mul_deriv`.
2. **Power series & subcritical (`0 < v < 1/2`)**: `hasSum_pow_coeff_eq`, `dyckZ0`, `dyckZ0_def`,
   `dyckZ0_zero`, `dyckZ0_succ`, `dyck_lt_half_poly_id`, `dyck_lt_half_tendsto_prod`,
   `dyckThermoPotential_tendsto_lt_half`, `dyckOrderParam_tendsto_lt_half`.
3. **Critical `v = 1/2`**: `ring_choose_neg_half`, `hasSum_centralBinom`,
   `fixedParticlePartition_dyck_two`, `hasSum_nat_mul_pow`, `norm_dyckExcursionGenFun_lt_half`,
   `dyck_N_mul_two_pow_hasSum`, `dyck_sum_N_mul_two_pow`.

## Source correspondence

`arxiv-final.tex` (`arXiv:2501.14953v1`), Sec. 1 Eq. (3) (l. 60),
and Sec. 5 Eqs. (46)--(50) (ll. 462--504).
-/

public section

namespace Papers.arxiv_2501_14953

open scoped BigOperators

/-! ### Finite-Size Moment Derivative Identities -/

/-- Positivity of all Catalan numbers `catalan n > 0`. -/
theorem catalan_pos (n : ℕ) : 0 < catalan n := by
  by_contra h
  have hcb := succ_mul_catalan_eq_centralBinom n
  rw [show catalan n = 0 by omega, mul_zero] at hcb
  exact (Nat.centralBinom_pos n).ne' hcb.symm

/-- Single-excursion partition function `Z_{S,1} = w_D(S)` for `S ≥ 1`. -/
theorem canonicalPartition_dyck_one {S : ℕ} (hS : 1 ≤ S) :
    (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S 1).re =
      (dyckExcursionWeight S : ℝ) := by
  rw [canonicalPartition_succ_boxes, Nat.sub_zero, Complex.re_sum,
    Finset.sum_eq_single S (fun s hs hne ↦ ?_) (fun hnot ↦ ?_)]
  · simp [canonicalPartition_zero_zero]
  · obtain ⟨_, _⟩ := Finset.mem_Icc.mp hs
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ S - s)
    rw [hk, Nat.add_comm 1 k, canonicalPartition_succ_zero, mul_zero, Complex.zero_re]
  · exfalso; exact hnot (Finset.mem_Icc.mpr ⟨hS, le_rfl⟩)

/-- Real-part expansion of `Z_S(1/x)` for real `x`. -/
theorem fixedParticlePartition_dyck_re (S : ℕ) (x : ℝ) :
    (fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S (x⁻¹ : ℂ)).re =
      ∑ N ∈ Finset.Icc 1 S,
        (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N).re * x⁻¹ ^ N := by
  rw [fixedParticlePartition_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun N _ ↦ ?_
  rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]

/-- Strict positivity of `Z_S(1/x)` for `S ≥ 1` and `x > 0`. -/
theorem fixedParticlePartition_dyck_pos {S : ℕ} (hS : 1 ≤ S) {x : ℝ} (hx : 0 < x) :
    0 < (fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S (x⁻¹ : ℂ)).re := by
  rw [fixedParticlePartition_dyck_re]
  have hterm : 0 < (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S 1).re * x⁻¹ ^ 1 := by
    rw [canonicalPartition_dyck_one hS, pow_one]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hS
    rw [Nat.add_comm 1 n, dyckExcursionWeight_succ]
    exact mul_pos (Nat.cast_pos.mpr (catalan_pos n)) (inv_pos.mpr hx)
  exact lt_of_lt_of_le hterm (Finset.single_le_sum (fun N _ ↦
    mul_nonneg (canonicalPartition_dyck_re_nonneg S N) (by positivity))
    (Finset.mem_Icc.mpr ⟨le_rfl, hS⟩))

private theorem hasDerivAt_inv_pow {v : ℝ} (hv : v ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    HasDerivAt (fun x : ℝ ↦ x⁻¹ ^ N) (-(N : ℝ) * v⁻¹ ^ N / v) v := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x⁻¹ ^ N) ((N : ℝ) * v⁻¹ ^ (N - 1) * (-(v ^ 2)⁻¹)) v :=
    (hasDerivAt_inv hv).pow N
  convert h1 using 1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [Nat.add_comm 1 k, Nat.add_sub_cancel, pow_succ']
  field_simp [hv]

/-- Derivative of weighted finite-size Dyck partition sum `∑ c(N) Z_{S,N} x⁻¹^N`. -/
theorem hasDerivAt_dyck_weighted (S : ℕ) {v : ℝ} (hv : v ≠ 0) (c : ℕ → ℝ) :
    HasDerivAt
      (fun x : ℝ ↦
        ∑ N ∈ Finset.Icc 1 S,
          c N * (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N).re * x⁻¹ ^ N)
      (∑ N ∈ Finset.Icc 1 S,
        c N * (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N).re *
          (-(N : ℝ) * v⁻¹ ^ N / v)) v := by
  convert HasDerivAt.sum fun N hN ↦
    (hasDerivAt_inv_pow hv (Finset.mem_Icc.mp hN).1).const_mul
      (c N * (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N).re) using 1
  ext x; simp

/-- Finite-size logarithmic derivative identity
`-v d/dv ln Z_S(1/v) = ⟨N⟩_{S,v}` for `S ≥ 1` and `v > 0` (Eqs. (47)--(48)). -/
theorem dyckMeanExcursions_eq_neg_mul_deriv_log {S : ℕ} (hS : 1 ≤ S) {v : ℝ} (hv : 0 < v) :
    -v * deriv (fun x : ℝ ↦
      Real.log (fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S (x⁻¹ : ℂ)).re) v =
      dyckMeanExcursions S v := by
  let Z : ℝ → ℝ := fun x ↦
    ∑ N ∈ Finset.Icc 1 S,
      (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N).re * x⁻¹ ^ N
  have hZd : HasDerivAt Z
      (∑ N ∈ Finset.Icc 1 S,
        (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N).re *
          (-(N : ℝ) * v⁻¹ ^ N / v)) v := by
    simpa [Z] using hasDerivAt_dyck_weighted S hv.ne' (fun _ ↦ 1)
  have hZpos : 0 < Z v := by
    have := fixedParticlePartition_dyck_pos hS hv; rwa [fixedParticlePartition_dyck_re] at this
  have hlog := hZd.log hZpos.ne'
  simp_rw [fixedParticlePartition_dyck_re]
  change -v * deriv (fun x : ℝ ↦ Real.log (Z x)) v = _
  rw [hlog.deriv, dyckMeanExcursions_def, fixedParticlePartition_dyck_re]
  have hnum : -v * ∑ N ∈ Finset.Icc 1 S,
      (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N).re *
        (-(N : ℝ) * v⁻¹ ^ N / v) =
      ∑ N ∈ Finset.Icc 1 S,
        (N : ℝ) * (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N).re * v⁻¹ ^ N := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun N _ ↦ ?_; field_simp [hv.ne']
  rw [← mul_div_assoc, hnum]

/-- Finite-size fluctuation derivative identity
`-v d/dv ⟨N⟩_{S,v} = ⟨N^2⟩_{S,v} - ⟨N⟩_{S,v}^2` for `S ≥ 1` and `v > 0` (Eq. (50)). -/
theorem dyckVariance_eq_neg_mul_deriv {S : ℕ} (hS : 1 ≤ S) {v : ℝ} (hv : 0 < v) :
    -v * deriv (dyckMeanExcursions S) v =
      dyckMeanSqExcursions S v - dyckMeanExcursions S v ^ 2 := by
  let Z : ℝ → ℝ := fun x ↦
    ∑ N ∈ Finset.Icc 1 S,
      (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N).re * x⁻¹ ^ N
  let M1 : ℝ → ℝ := fun x ↦
    ∑ N ∈ Finset.Icc 1 S,
      (N : ℝ) * (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N).re * x⁻¹ ^ N
  have hMeq : dyckMeanExcursions S = fun x ↦ M1 x / Z x :=
    funext fun x ↦ by rw [dyckMeanExcursions_def, fixedParticlePartition_dyck_re]
  have hZd : HasDerivAt Z
      (∑ N ∈ Finset.Icc 1 S,
        (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N).re *
          (-(N : ℝ) * v⁻¹ ^ N / v)) v := by
    simpa [Z] using hasDerivAt_dyck_weighted S hv.ne' (fun _ ↦ 1)
  have hM1d : HasDerivAt M1
      (∑ N ∈ Finset.Icc 1 S,
        ((N : ℝ) * (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N).re) *
          (-(N : ℝ) * v⁻¹ ^ N / v)) v :=
    hasDerivAt_dyck_weighted S hv.ne' (fun N ↦ (N : ℝ))
  have hZpos : 0 < Z v := by
    have := fixedParticlePartition_dyck_pos hS hv; rwa [fixedParticlePartition_dyck_re] at this
  have hdiv : HasDerivAt (fun x ↦ M1 x / Z x) _ v := hM1d.div hZd hZpos.ne'
  rw [hMeq, hdiv.deriv, dyckMeanSqExcursions_def, fixedParticlePartition_dyck_re]
  have hS1 : -v * ∑ N ∈ Finset.Icc 1 S,
      (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N).re *
        (-(N : ℝ) * v⁻¹ ^ N / v) = M1 v := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun N _ ↦ ?_; field_simp [hv.ne']
  have hS2 : -v * ∑ N ∈ Finset.Icc 1 S,
      ((N : ℝ) * (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N).re) *
        (-(N : ℝ) * v⁻¹ ^ N / v) =
      ∑ N ∈ Finset.Icc 1 S,
        (N : ℝ) ^ 2 * (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N).re *
          v⁻¹ ^ N := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun N _ ↦ ?_; field_simp [hv.ne']
  set dZ := ∑ N ∈ Finset.Icc 1 S,
    (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N).re * (-(N : ℝ) * v⁻¹ ^ N / v)
  set dM1 := ∑ N ∈ Finset.Icc 1 S,
    ((N : ℝ) * (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N).re) *
      (-(N : ℝ) * v⁻¹ ^ N / v)
  have hcalc : -v * ((dM1 * Z v - M1 v * dZ) / Z v ^ 2) =
      ((-v * dM1) * Z v - M1 v * (-v * dZ)) / Z v ^ 2 := by ring
  rw [hcalc, hS1, hS2]
  have hZeq : ∑ N ∈ Finset.Icc 1 S,
      (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N).re * v⁻¹ ^ N = Z v := rfl
  dsimp only; rw [hZeq]; field_simp [hZpos.ne']

/-! ### Power-Series Uniqueness and Subcritical Regime `0 < v < 1 / 2` -/

private theorem bdd_of_hasSum_pow {a : ℕ → ℂ} {s : ℂ} {r0 : ℝ} (hr0 : 0 < r0)
    (hs : HasSum (fun n : ℕ ↦ a n * (r0 : ℂ) ^ n) s) :
    ∃ C : ℝ, ∀ n : ℕ, ‖a n‖ * r0 ^ n ≤ C := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hs.summable.tendsto_atTop_zero 1 zero_lt_one
  refine ⟨(∑ k ∈ Finset.range N, ‖a k‖ * r0 ^ k) + 1, fun n ↦ ?_⟩
  by_cases hn : n < N
  · have hle := Finset.single_le_sum
      (fun k _ ↦ mul_nonneg (norm_nonneg (a k)) (pow_nonneg hr0.le k))
      (Finset.mem_range.mpr hn)
    linarith
  · have h1 := (hN n (not_lt.mp hn)).le
    rw [dist_zero_right, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le] at h1
    have hsn : 0 ≤ ∑ k ∈ Finset.range N, ‖a k‖ * r0 ^ k :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (norm_nonneg (a k)) (pow_nonneg hr0.le k)
    linarith

/-- Identity theorem for convergent complex power series: two coefficient sequences with the
same sum on an open disk `‖z‖ < r` (`r > 0`) agree termwise. -/
theorem hasSum_pow_coeff_eq {a b : ℕ → ℂ} {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (ha : ∀ z : ℂ, ‖z‖ < r → HasSum (fun n : ℕ ↦ a n * z ^ n) (f z))
    (hb : ∀ z : ℂ, ‖z‖ < r → HasSum (fun n : ℕ ↦ b n * z ^ n) (f z)) (n : ℕ) : a n = b n := by
  let r0 : NNReal := ⟨r / 2, by positivity⟩
  have hr0_pos : (0 : ℝ) < r0 := half_pos hr
  have hr0_lt : (r0 : ℝ) < r := half_lt_self hr
  have hmk : ∀ c : ℕ → ℂ,
      (∀ z : ℂ, ‖z‖ < r → HasSum (fun k : ℕ ↦ c k * z ^ k) (f z)) →
      HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ c) 0 := fun c hc ↦ by
    obtain ⟨C, hC⟩ := bdd_of_hasSum_pow hr0_pos
      (hc (r0 : ℂ) (by simpa [Real.norm_of_nonneg hr0_pos.le] using hr0_lt))
    refine ⟨(r0 : ENNReal), ?_, ENNReal.coe_pos.mpr (by exact_mod_cast hr0_pos), fun {y} hy ↦ ?_⟩
    · refine FormalMultilinearSeries.le_radius_of_bound _ C fun k ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_norm]; exact hC k
    · rw [Metric.mem_eball, edist_dist, dist_zero_right,
        ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hr0_pos] at hy
      simpa [FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using hc y (lt_trans hy hr0_lt)
  exact congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    ((hmk a ha).eq_formalMultilinearSeries (hmk b hb))) n

/-- Extended fixed-particle partition sum `Z_S(u)` including `p = 0` (`1` at `S = 0`). -/
noncomputable def dyckZ0 (u : ℂ) (S : ℕ) : ℂ :=
  ∑ p ∈ Finset.range (S + 1),
    canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S p * u ^ p

/-- Definitional equation for `dyckZ0`. -/
theorem dyckZ0_def (u : ℂ) (S : ℕ) :
    dyckZ0 u S = ∑ p ∈ Finset.range (S + 1),
      canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S p * u ^ p := by rfl

/-- Boundary value `dyckZ0 u 0 = 1`. -/
@[simp] theorem dyckZ0_zero (u : ℂ) : dyckZ0 u 0 = 1 := by
  simp [dyckZ0, canonicalPartition_zero_zero]

/-- For `S ≥ 1`, `dyckZ0 u S` agrees with `fixedParticlePartition`. -/
theorem dyckZ0_succ (u : ℂ) (S : ℕ) :
    dyckZ0 u (S + 1) = fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ)) (S + 1) u := by
  simp only [dyckZ0, fixedParticlePartition_def]
  rw [Finset.sum_range_succ', canonicalPartition_succ_zero, zero_mul, add_zero]
  refine Finset.sum_nbij' (fun p ↦ p + 1) (fun N ↦ N - 1)
    (fun _ hp ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hp ⊢; omega)
    (fun _ hN ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hN ⊢; omega)
    (fun _ _ ↦ by omega) (fun _ hN ↦ by simp only [Finset.mem_Icc] at hN; omega) fun _ _ ↦ rfl

/-- Polynomial truncation identity `(x(1 - x))^S Z_S(1/x) = 1 - x ∑_{k<S} w_D(k+1) (x(1-x))^k`
for `0 < x < 1 / 2`. -/
theorem dyck_lt_half_poly_id {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) (S : ℕ) :
    (dyckZ0 (x⁻¹ : ℂ) S).re * (x * (1 - x)) ^ S =
      1 - x * ∑ k ∈ Finset.range S, (dyckExcursionWeight (k + 1) : ℝ) * (x * (1 - x)) ^ k := by
  let t : ℝ := x * (1 - x)
  have ht0 : 0 < t := mul_pos hx0 (by linarith)
  have ht4 : t < 1 / 4 := by dsimp [t]; nlinarith
  have hrec : ∀ k : ℕ, t * (dyckZ0 (x⁻¹ : ℂ) (k + 1)).re - (dyckZ0 (x⁻¹ : ℂ) k).re =
      -x * (dyckExcursionWeight (k + 1) : ℝ) := fun k ↦ by
    have hcoeff : (t : ℂ) * dyckZ0 (x⁻¹ : ℂ) (k + 1) - dyckZ0 (x⁻¹ : ℂ) k =
        -(x : ℂ) * (dyckExcursionWeight (k + 1) : ℂ) := by
      let u : ℂ := (x⁻¹ : ℂ)
      have hu : u ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne')
      have hrad : asepConvRadius u⁻¹ = t := by
        rw [inv_inv, asepConvRadius_def]
        have hre : (x : ℂ).re < 1 / 2 := by simpa using hx1
        have hnm : ‖(x : ℂ) * (1 - (x : ℂ))‖ = t := by
          rw [show (x : ℂ) * (1 - (x : ℂ)) = (t : ℂ) by dsimp [t]; push_cast; ring,
            Complex.norm_real, Real.norm_of_nonneg ht0.le]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hre, by rwa [hnm]⟩ h), hnm]
      let f : ℕ → ℂ := fun n ↦ (t : ℂ) * dyckZ0 u n - if n = 0 then 0 else dyckZ0 u (n - 1)
      let g : ℕ → ℂ := fun n ↦ if n = 0 then (t : ℂ) else -(x : ℂ) * (dyckExcursionWeight n : ℂ)
      have hfg : ∀ z : ℂ, ‖z‖ < t →
          HasSum (fun n ↦ f n * z ^ n) ((t : ℂ) - (x : ℂ) * dyckExcursionGenFun z) ∧
          HasSum (fun n ↦ g n * z ^ n) ((t : ℂ) - (x : ℂ) * dyckExcursionGenFun z) := fun z hz ↦ by
        have hzu : ‖z‖ < asepConvRadius u⁻¹ := by rwa [hrad]
        have hF' : HasSum (fun n : ℕ ↦ dyckZ0 u n * z ^ n) (dyckExcursionEnsembleGenFun z u) :=
          hasSum_dyckExcursionEnsembleGenFun hu hzu
        have hFshift : HasSum (fun n : ℕ ↦ (if n = 0 then 0 else dyckZ0 u (n - 1)) * z ^ n)
            (z * dyckExcursionEnsembleGenFun z u) := by
          rw [← hasSum_nat_add_iff' 1]
          simpa [Finset.sum_range_one, pow_succ', mul_left_comm, mul_assoc] using hF'.mul_left z
        have hsub : (x : ℂ) - dyckExcursionGenFun z ≠ 0 := fun h0 ↦ by
          have hf_eq : dyckExcursionGenFun z = (x : ℂ) := by linear_combination -h0
          have hmul := dyckExcursionGenFun_mul_one_sub z; rw [hf_eq] at hmul
          have hzt : z = (t : ℂ) := by rw [← hmul]; dsimp [t]; push_cast; ring
          rw [hzt, Complex.norm_real, Real.norm_of_nonneg ht0.le] at hz; exact lt_irrefl t hz
        have halg : ((t : ℂ) - z) * dyckExcursionEnsembleGenFun z u =
            (t : ℂ) - (x : ℂ) * dyckExcursionGenFun z := by
          have hz_eq := (dyckExcursionGenFun_mul_one_sub z).symm
          have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
          have hfac : (t : ℂ) - z = ((x : ℂ) - dyckExcursionGenFun z) *
              (1 - (x : ℂ) - dyckExcursionGenFun z) := by
            conv_lhs => rw [hz_eq]
            dsimp [t]; push_cast; ring
          rw [dyckExcursionEnsembleGenFun_apply, hfac]
          change _ * (1 / (1 - (x : ℂ)⁻¹ * dyckExcursionGenFun z)) = _
          dsimp [t]; push_cast; field_simp [hx_ne, hsub]
        have hLHS : HasSum (fun n : ℕ ↦ f n * z ^ n)
            ((t : ℂ) - (x : ℂ) * dyckExcursionGenFun z) := by
          rw [← halg, sub_mul]
          exact ((hF'.mul_left (t : ℂ)).sub hFshift).congr_fun fun n ↦ by dsimp [f]; ring
        have hRHS : HasSum (fun n : ℕ ↦ g n * z ^ n)
            ((t : ℂ) - (x : ℂ) * dyckExcursionGenFun z) := by
          have h0 : HasSum (fun n : ℕ ↦ (if n = 0 then (t : ℂ) else 0) * z ^ n) (t : ℂ) := by
            convert hasSum_ite_eq 0 (t : ℂ) using 1; ext n; split_ifs <;> simp [*]
          have h1 : HasSum
              (fun n : ℕ ↦ (if n = 0 then 0 else (dyckExcursionWeight n : ℂ)) * z ^ n)
              (dyckExcursionGenFun z) := by
            rw [← hasSum_nat_add_iff' 1]
            simpa [Finset.sum_range_one] using hasSum_dyckExcursionWeight (lt_trans hz ht4)
          refine (h0.sub (h1.mul_left (x : ℂ))).congr_fun fun n ↦ ?_
          cases n with | zero => dsimp [g]; simp | succ m => dsimp [g]; simp; ring
        exact ⟨hLHS, hRHS⟩
      simpa [f, g] using hasSum_pow_coeff_eq ht0 (fun z hz ↦ (hfg z hz).1)
        (fun z hz ↦ (hfg z hz).2) (k + 1)
    have hre := congrArg Complex.re hcoeff
    rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
      neg_zero, zero_mul, sub_zero, Complex.natCast_re] at hre
    exact hre
  have htel : t ^ S * (dyckZ0 (x⁻¹ : ℂ) S).re - 1 =
      -x * ∑ k ∈ Finset.range S, (dyckExcursionWeight (k + 1) : ℝ) * t ^ k := by
    have h1 := Finset.sum_range_sub (fun k ↦ t ^ k * (dyckZ0 (x⁻¹ : ℂ) k).re) S
    rw [pow_zero, dyckZ0_zero, Complex.one_re, one_mul] at h1
    rw [← h1, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc
      t ^ (k + 1) * (dyckZ0 (x⁻¹ : ℂ) (k + 1)).re - t ^ k * (dyckZ0 (x⁻¹ : ℂ) k).re
          = t ^ k * (t * (dyckZ0 (x⁻¹ : ℂ) (k + 1)).re - (dyckZ0 (x⁻¹ : ℂ) k).re) := by ring
      _ = t ^ k * (-x * (dyckExcursionWeight (k + 1) : ℝ)) := by rw [hrec k]
      _ = -x * ((dyckExcursionWeight (k + 1) : ℝ) * t ^ k) := by ring
  dsimp [t] at htel ⊢; linarith

/-- Subcritical rescaled partition limit `(v(1-v))^S Z_S(1/v) → (1 - 2v) / (1 - v)` for
`0 < v < 1 / 2`. -/
theorem dyck_lt_half_tendsto_prod {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1 / 2) :
    Filter.Tendsto
      (fun S : ℕ ↦
        (fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S (v⁻¹ : ℂ)).re *
          (v * (1 - v)) ^ S)
      Filter.atTop (nhds ((1 - 2 * v) / (1 - v))) := by
  let t : ℝ := v * (1 - v)
  have ht0 : 0 < t := mul_pos hv0 (by linarith)
  have ht4 : t < 1 / 4 := by dsimp [t]; nlinarith
  have hsum_c : HasSum (fun k : ℕ ↦ (dyckExcursionWeight (k + 1) : ℂ) * (t : ℂ) ^ (k + 1))
      (v : ℂ) := by
    have hs := hasSum_dyckExcursionWeight (z := (t : ℂ))
      (by simpa [Real.norm_of_nonneg ht0.le] using ht4)
    have hinv : dyckExcursionGenFun (t : ℂ) = (v : ℂ) := by
      have hfeq : (t : ℂ) = dyckExcursionGenFunInv (v : ℂ) := by
        simp only [dyckExcursionGenFunInv_apply, t]; push_cast; ring
      rw [hfeq, dyckExcursionGenFun_right_inv]
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; linarith
    rwa [hinv] at hs
  have hsum_r : HasSum (fun k : ℕ ↦ (dyckExcursionWeight (k + 1) : ℝ) * t ^ k) (1 / (1 - v)) := by
    have hdiv : HasSum (fun k : ℕ ↦ (dyckExcursionWeight (k + 1) : ℂ) * (t : ℂ) ^ k)
        ((v : ℂ) / (t : ℂ)) := by
      refine (hsum_c.div_const (t : ℂ)).congr_fun fun k ↦ ?_
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
      rw [pow_succ]; field_simp [ht_ne]
    convert Complex.reCLM.hasSum hdiv using 1
    · ext k; simp [Complex.reCLM_apply, ← Complex.ofReal_pow]
    · simp only [Complex.reCLM_apply, t]; push_cast
      have : (v : ℂ) / ((v : ℂ) * (1 - (v : ℂ))) = (((1 / (1 - v) : ℝ) : ℂ)) := by
        push_cast; field_simp [hv0.ne', (show 1 - v ≠ 0 by linarith)]
      rw [this, Complex.ofReal_re]
  have hlim : Filter.Tendsto
      (fun S : ℕ ↦ 1 - v * ∑ k ∈ Finset.range S, (dyckExcursionWeight (k + 1) : ℝ) * t ^ k)
      Filter.atTop (nhds ((1 - 2 * v) / (1 - v))) := by
    have ht_lim := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := v)).mul hsum_r.tendsto_sum_nat)
    convert ht_lim using 2; field_simp [(show 1 - v ≠ 0 by linarith)]; ring
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with S hS
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hS
  rw [Nat.add_comm 1 K, ← dyckZ0_succ]
  exact (dyck_lt_half_poly_id hv0 hv1 (K + 1)).symm

/-- Subcritical thermodynamic limit `lim_{S → ∞} (ln Z_S(1/v)) / S = Re ψ_D(v)` for
`0 < v < 1 / 2` (Eqs. (3), (46)). -/
theorem dyckThermoPotential_tendsto_lt_half {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1 / 2) :
    Filter.Tendsto
      (fun S : ℕ ↦
        Real.log (fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S (v⁻¹ : ℂ)).re /
          (S : ℝ))
      Filter.atTop (nhds (dyckThermoPotential v).re) := by
  let t : ℝ := v * (1 - v)
  have ht0 : 0 < t := mul_pos hv0 (by linarith)
  have hnorm : ‖(v : ℂ) * (1 - (v : ℂ))‖ < 1 / 4 := by
    rw [show (v : ℂ) * (1 - (v : ℂ)) = (t : ℂ) by dsimp [t]; push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg ht0.le]
    dsimp [t]; nlinarith
  have hpot : (dyckThermoPotential v).re = -Real.log t := by
    rw [dyckThermoPotential_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hv1, hnorm⟩ h),
      show (v : ℂ) * (1 - (v : ℂ)) = (t : ℂ) by dsimp [t]; push_cast; ring,
      ← Complex.ofReal_log ht0.le, Complex.neg_re, Complex.ofReal_re]
  rw [hpot]
  have hL_pos : 0 < (1 - 2 * v) / (1 - v) := div_pos (by linarith) (by linarith)
  have hlog_lim : Filter.Tendsto
      (fun S : ℕ ↦
        Real.log ((fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S (v⁻¹ : ℂ)).re *
          t ^ S) / (S : ℝ))
      Filter.atTop (nhds 0) := by
    have hlog := (Real.continuousAt_log hL_pos.ne').tendsto.comp (dyck_lt_half_tendsto_prod hv0 hv1)
    simpa using hlog.div_atTop tendsto_natCast_atTop_atTop
  have hsub := (tendsto_const_nhds (x := -Real.log t)).add hlog_lim
  rw [add_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with S hS
  have hZpos := fixedParticlePartition_dyck_pos hS hv0
  have hS0 : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Real.log_mul hZpos.ne' (pow_ne_zero S ht0.ne'), Real.log_pow]
  field_simp [hS0]; ring

/-- Subcritical order parameter limit `lim_{S → ∞} ⟨N⟩_{S,v} / S = m(v)` for `0 < v < 1 / 2`
(Eqs. (47), (49)). -/
theorem dyckOrderParam_tendsto_lt_half {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1 / 2) :
    Filter.Tendsto (fun S : ℕ ↦ dyckMeanExcursions S v / (S : ℝ)) Filter.atTop
      (nhds (dyckOrderParam v)) := by
  let t : ℝ := v * (1 - v)
  have ht0 : 0 < t := mul_pos hv0 (by linarith)
  have ht4 : 4 * t < 1 := by dsimp [t]; nlinarith
  have hm : dyckOrderParam v = (1 - 2 * v) / (1 - v) := by
    rw [dyckOrderParam_def, ite_eq_left_iff.mpr (fun h ↦ absurd hv1.le h)]
  rw [hm]
  have hsum4 : Summable fun m : ℕ ↦ (m + 1 : ℝ) * (4 * t) ^ m := by
    have hs := summable_pow_mul_geometric_of_norm_lt_one 1
      (by rw [Real.norm_of_nonneg (by positivity)]; exact ht4 : ‖4 * t‖ < 1)
    exact (hs.add (summable_geometric_of_lt_one (by positivity) ht4)).congr fun m ↦ by
      simp only [pow_one]; ring
  let M : ℝ := (1 - 4 * t)⁻¹ + v * ((1 - 2 * v) * 4 * ∑' m : ℕ, (m + 1 : ℝ) * (4 * t) ^ m)
  have hbound : ∀ S : ℕ, 1 ≤ S →
      |dyckMeanExcursions S v / (S : ℝ) - (1 - 2 * v) / (1 - v)| ≤
        v * M / ((S : ℝ) *
          ((fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S (v⁻¹ : ℂ)).re *
            t ^ S)) := fun S hS ↦ by
    obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hS
    rw [Nat.add_comm 1 K] at hS ⊢
    let Z : ℝ → ℝ := fun x ↦
      ∑ N ∈ Finset.Icc 1 (K + 1),
        (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) (K + 1) N).re * x⁻¹ ^ N
    let P : ℝ → ℝ := fun x ↦
      ∑ k ∈ Finset.range (K + 1), (dyckExcursionWeight (k + 1) : ℝ) * (x * (1 - x)) ^ k
    have hZeq : ∀ x : ℝ,
        (fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ)) (K + 1) (x⁻¹ : ℂ)).re =
          Z x := fun x ↦ fixedParticlePartition_dyck_re (K + 1) x
    have hZd : DifferentiableAt ℝ Z v := by
      simpa [Z] using (hasDerivAt_dyck_weighted (K + 1) hv0.ne' (fun _ ↦ 1)).differentiableAt
    have htd : HasDerivAt (fun x : ℝ ↦ x * (1 - x)) (1 - 2 * v) v := by
      convert (hasDerivAt_id v).mul ((hasDerivAt_const v 1).sub (hasDerivAt_id v)) using 1
      · ext x; simp
      · simp; ring
    have hPd : HasDerivAt P
        (∑ k ∈ Finset.range (K + 1),
          (dyckExcursionWeight (k + 1) : ℝ) * ((k : ℝ) * t ^ (k - 1) * (1 - 2 * v))) v := by
      convert HasDerivAt.sum fun k _ ↦ (htd.pow k).const_mul (dyckExcursionWeight (k + 1) : ℝ)
        using 1
      ext x; simp [P]
    have hLHSd : HasDerivAt (fun x : ℝ ↦ Z x * (x * (1 - x)) ^ (K + 1))
        (deriv Z v * t ^ (K + 1) +
          Z v * (((K + 1 : ℕ) : ℝ) * t ^ K * (1 - 2 * v))) v := by
      convert hZd.hasDerivAt.mul (htd.pow (K + 1)) using 1; simp [t]
    have hRHSd : HasDerivAt (fun x : ℝ ↦ 1 - x * P x) (-(P v + v * deriv P v)) v := by
      convert (hasDerivAt_const v 1).sub ((hasDerivAt_id v).mul hPd) using 1
      · ext x; simp
      · simp [hPd.deriv]
    have hev_eq : (fun x : ℝ ↦ Z x * (x * (1 - x)) ^ (K + 1)) =ᶠ[nhds v]
        (fun x : ℝ ↦ 1 - x * P x) := by
      filter_upwards [Ioo_mem_nhds hv0 hv1] with x hx
      rw [← hZeq x, ← dyckZ0_succ]
      exact dyck_lt_half_poly_id hx.1 hx.2 (K + 1)
    have hderiv_eq : deriv Z v * t ^ (K + 1) + Z v * (((K + 1 : ℕ) : ℝ) * t ^ K * (1 - 2 * v)) =
        -(P v + v * deriv P v) :=
      ((hev_eq.hasDerivAt_iff.mpr hRHSd).unique hLHSd).symm
    have hZpos : 0 < Z v := by rw [← hZeq v]; exact fixedParticlePartition_dyck_pos hS hv0
    have hmean : dyckMeanExcursions (K + 1) v = -v * (deriv Z v / Z v) := by
      rw [← dyckMeanExcursions_eq_neg_mul_deriv_log hS hv0]
      simp_rw [hZeq]
      rw [(hZd.hasDerivAt.log hZpos.ne').deriv]
    have hS0 : ((K + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero K)
    have hdiff : dyckMeanExcursions (K + 1) v / ((K + 1 : ℕ) : ℝ) - (1 - 2 * v) / (1 - v) =
        v * (P v + v * deriv P v) / (((K + 1 : ℕ) : ℝ) * (Z v * t ^ (K + 1))) := by
      rw [hmean]
      have h1v : 1 - v ≠ 0 := by linarith
      field_simp [hS0, hZpos.ne', ht0.ne', h1v]
      calc
        (-(v * deriv Z v * (1 - v)) - Z v * ((K + 1 : ℕ) : ℝ) * (1 - v * 2)) * t ^ (K + 1)
            = -(1 - v) * v *
                (deriv Z v * t ^ (K + 1) + Z v * (((K + 1 : ℕ) : ℝ) * t ^ K * (1 - 2 * v))) := by
              rw [pow_succ]; dsimp [t]; ring
        _ = -(1 - v) * v * -(P v + v * deriv P v) := by rw [hderiv_eq]
        _ = v * (1 - v) * (P v + v * deriv P v) := by ring
    have hP0 : 0 ≤ P v :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht0.le k)
    have hP_le : P v ≤ (1 - 4 * t)⁻¹ := by
      have hgeom : HasSum (fun k : ℕ ↦ (4 * t) ^ k) (1 - 4 * t)⁻¹ :=
        hasSum_geometric_of_lt_one (by positivity) ht4
      rw [← hgeom.tsum_eq]
      refine le_trans (Finset.sum_le_sum fun k _ ↦ ?_)
        (hgeom.summable.sum_le_tsum (Finset.range (K + 1)) fun _ _ ↦ by positivity)
      rw [dyckExcursionWeight_succ, mul_pow (4 : ℝ) t k]
      have hcat : (catalan k : ℝ) ≤ 4 ^ k := by exact_mod_cast catalan_le_four_pow k
      exact mul_le_mul_of_nonneg_right hcat (pow_nonneg ht0.le k)
    have hdP0 : 0 ≤ deriv P v := by
      rw [hPd.deriv]
      refine Finset.sum_nonneg fun k _ ↦
        mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht0.le _)) (by linarith))
    have hdP_le : deriv P v ≤ (1 - 2 * v) * 4 * ∑' m : ℕ, (m + 1 : ℝ) * (4 * t) ^ m := by
      have h12v : 0 ≤ 1 - 2 * v := by linarith
      rw [hPd.deriv]
      calc
        ∑ k ∈ Finset.range (K + 1),
            (dyckExcursionWeight (k + 1) : ℝ) * ((k : ℝ) * t ^ (k - 1) * (1 - 2 * v))
            ≤ (1 - 2 * v) * 4 * ∑ k ∈ Finset.range (K + 1), (k : ℝ) * (4 * t) ^ (k - 1) := by
              rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
              cases k with
              | zero => simp
              | succ m =>
                rw [Nat.add_sub_cancel, dyckExcursionWeight_succ]
                have hcat : (catalan (m + 1) : ℝ) ≤ 4 ^ (m + 1) := by
                  exact_mod_cast catalan_le_four_pow (m + 1)
                calc
                  (catalan (m + 1) : ℝ) * (((m + 1 : ℕ) : ℝ) * t ^ m * (1 - 2 * v))
                      ≤ 4 ^ (m + 1) * (((m + 1 : ℕ) : ℝ) * t ^ m * (1 - 2 * v)) := by
                        gcongr
                  _ = (1 - 2 * v) * 4 * (((m + 1 : ℕ) : ℝ) * (4 * t) ^ m) := by
                        rw [pow_succ', mul_pow (4 : ℝ) t m]; ring
        _ ≤ (1 - 2 * v) * 4 * ∑' m : ℕ, (m + 1 : ℝ) * (4 * t) ^ m := by
              refine mul_le_mul_of_nonneg_left ?_ (by linarith)
              have hle_sum : ∑ k ∈ Finset.range (K + 1), (k : ℝ) * (4 * t) ^ (k - 1) ≤
                  ∑ m ∈ Finset.range K, (m + 1 : ℝ) * (4 * t) ^ m := by
                rw [Finset.sum_range_succ']; simp
              exact le_trans hle_sum (hsum4.sum_le_tsum (Finset.range K) fun m _ ↦ by positivity)
    rw [hdiff, hZeq v, abs_of_nonneg (div_nonneg
      (mul_nonneg hv0.le (add_nonneg hP0 (mul_nonneg hv0.le hdP0)))
      (mul_nonneg (Nat.cast_nonneg _) (mul_pos hZpos (pow_pos ht0 (K + 1))).le))]
    have hnum : P v + v * deriv P v ≤ M := by
      dsimp [M]; exact add_le_add hP_le (mul_le_mul_of_nonneg_left hdP_le hv0.le)
    gcongr
  have hzero : Filter.Tendsto
      (fun S : ℕ ↦
        v * M / ((S : ℝ) *
          ((fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S (v⁻¹ : ℂ)).re *
            t ^ S)))
      Filter.atTop (nhds 0) := by
    have hL_ne : (1 - 2 * v) / (1 - v) ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
    have hinv : Filter.Tendsto (fun S : ℕ ↦ (S : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hquot :=
      ((tendsto_const_nhds (x := v * M)).div (dyck_lt_half_tendsto_prod hv0 hv1) hL_ne).mul hinv
    rw [mul_zero] at hquot
    refine hquot.congr fun S ↦ ?_
    dsimp only [t]; simp only [Pi.div_apply]; ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
  filter_upwards [Filter.eventually_ge_atTop 1] with S hS
  simpa [Real.norm_eq_abs] using hbound S hS

/-! ### Critical Regime `v = 1 / 2` and Dyck Pascal Recurrence -/

/-- Binomial identity `choose(-1/2, S) * (-4)^S = choose(2S, S)`. -/
theorem ring_choose_neg_half (S : ℕ) :
    Ring.choose (-1 / 2 : ℝ) S * (-4 : ℝ) ^ S = (Nat.choose (2 * S) S : ℝ) := by
  induction S with
  | zero => simp
  | succ S ih =>
    have hS1 : ((S + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero S)
    have hstep : Ring.choose (-1 / 2 : ℝ) (S + 1) =
        Ring.choose (-1 / 2 : ℝ) S * (((-1 / 2 : ℝ) - (S : ℝ)) / ((S + 1 : ℕ) : ℝ)) := by
      rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right,
        Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
        Polynomial.smeval_natCast, pow_zero, pow_one, smul_eq_mul, smul_eq_mul,
        Nat.factorial_succ, Nat.cast_mul, mul_inv]
      ring
    have hcb := Nat.succ_mul_centralBinom_succ S
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at hcb
    have hcb_r : ((S + 1 : ℕ) : ℝ) * (Nat.choose (2 * (S + 1)) (S + 1) : ℝ) =
        2 * (2 * (S : ℝ) + 1) * (Nat.choose (2 * S) S : ℝ) := by exact_mod_cast hcb
    rw [hstep, pow_succ (-4 : ℝ) S, show Ring.choose (-1 / 2 : ℝ) S *
      ((-1 / 2 - (S : ℝ)) / ((S + 1 : ℕ) : ℝ)) * ((-4 : ℝ) ^ S * -4) =
      (Ring.choose (-1 / 2 : ℝ) S * (-4 : ℝ) ^ S) *
        (2 * (2 * (S : ℝ) + 1) / ((S + 1 : ℕ) : ℝ)) by field_simp [hS1]; ring, ih]
    field_simp [hS1]; linarith

/-- Generating function `(1 - 4z)^{-1/2} = ∑'_{S ≥ 0} choose(2S, S) z^S` on `‖z‖ < 1 / 4`. -/
theorem hasSum_centralBinom {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    HasSum (fun S : ℕ ↦ (Nat.choose (2 * S) S : ℂ) * z ^ S)
      ((1 - 4 * z) ^ ((-1 / 2 : ℝ) : ℂ)) := by
  have hfps := Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := ((-1 / 2 : ℝ) : ℂ))
  let w : ℂ := -4 * z
  have hw_mem : w ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    simp only [w, norm_mul, norm_neg, Complex.norm_ofNat]; linarith
  have hsum := hfps.hasSum_sub hw_mem
  simp only [sub_zero, binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul,
    ← Complex.ofReal_choose] at hsum
  convert hsum using 1
  · ext S
    have hrc : ((Ring.choose (-1 / 2 : ℝ) S : ℝ) : ℂ) * (-4 : ℂ) ^ S =
        (Nat.choose (2 * S) S : ℂ) := by exact_mod_cast ring_choose_neg_half S
    rw [← hrc]; simp only [w, mul_pow]; ring
  · rw [show (1 : ℂ) + w = 1 - 4 * z by simp only [w]; ring]

private theorem dyckZ0_two_eq_centralBinom (S : ℕ) :
    dyckZ0 2 S = (Nat.choose (2 * S) S : ℂ) := by
  refine hasSum_pow_coeff_eq (r := 1 / 4) (by norm_num) (fun z hz ↦ ?_)
    (fun z hz ↦ hasSum_centralBinom hz) S
  have hrad : asepConvRadius (2 : ℂ)⁻¹ = 1 / 4 := by
    rw [asepConvRadius_def, ite_eq_right_iff.mpr (fun h ↦ by
      have hre := h.1
      rw [show (2 : ℂ)⁻¹ = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.ofReal_re] at hre
      norm_num at hre)]
  have hF := hasSum_dyckExcursionEnsembleGenFun (z := z) (u := 2) (by norm_num) (by rwa [hrad])
  convert hF using 1
  · rfl
  · rw [dyckExcursionEnsembleGenFun_apply, dyckExcursionGenFun_apply,
      show ((-1 / 2 : ℝ) : ℂ) = -((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.cpow_neg,
      show 1 - 2 * ((1 - (1 - 4 * z) ^ ((1 / 2 : ℝ) : ℂ)) / 2) =
        (1 - 4 * z) ^ ((1 / 2 : ℝ) : ℂ) by ring, one_div, inv_eq_one_div]

/-- Exact critical partition function `Z_S(2) = choose(2S, S)` for `S ≥ 1`. -/
theorem fixedParticlePartition_dyck_two {S : ℕ} (hS : 1 ≤ S) :
    fixedParticlePartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S 2 =
      (Nat.choose (2 * S) S : ℂ) := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hS
  rw [Nat.add_comm 1 K, ← dyckZ0_succ]
  exact dyckZ0_two_eq_centralBinom (K + 1)

/-- First-moment geometric power series `∑'_{p ≥ 0} p w^p = w (1 - w)^{-2}` for `‖w‖ < 1`. -/
theorem hasSum_nat_mul_pow {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun p : ℕ ↦ (p : ℂ) * w ^ p) (w * ((1 - w)⁻¹ * (1 - w)⁻¹)) := by
  have hgeom := hasSum_geometric_of_norm_lt_one hw
  have hnorm : Summable fun n : ℕ ↦ ‖w ^ n‖ := hgeom.summable.norm
  have hmul : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) * w ^ k) ((1 - w)⁻¹ * (1 - w)⁻¹) := by
    have hprod := (hasSum_sum_range_mul_of_summable_norm hnorm hnorm).congr_fun fun k ↦ by
      rw [Finset.sum_congr rfl fun j hj ↦ by
        rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ (Finset.mem_range.mp hj))],
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rwa [hgeom.tsum_eq] at hprod
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  refine (hmul.mul_left w).congr_fun fun k ↦ ?_
  push_cast; rw [pow_succ]; ring

/-- Bound `‖f_D(z)‖ < 1 / 2` on the analyticity disk `‖z‖ < 1 / 4`. -/
theorem norm_dyckExcursionGenFun_lt_half {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    ‖dyckExcursionGenFun z‖ < 1 / 2 := by
  have hrad : ‖(‖z‖ : ℂ)‖ < 1 / 4 := by simpa using hz
  have hre : HasSum (fun s : ℕ ↦ (dyckExcursionWeight (s + 1) : ℝ) * ‖z‖ ^ (s + 1))
      ((1 - Real.sqrt (1 - 4 * ‖z‖)) / 2) := by
    have hs := (Complex.reCLM.hasSum (hasSum_dyckExcursionWeight hrad)).congr_fun fun s ↦ by
      rw [Complex.reCLM_apply, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    convert hs using 1
    rw [dyckExcursionGenFun_apply, show (1 : ℂ) - 4 * (‖z‖ : ℂ) =
      (((1 - 4 * ‖z‖ : ℝ) : ℂ)) by push_cast; rfl,
      ← Complex.ofReal_cpow (by linarith [norm_nonneg z]), Real.sqrt_eq_rpow]
    simp [Complex.reCLM_apply]
  have hle : ‖dyckExcursionGenFun z‖ ≤ (1 - Real.sqrt (1 - 4 * ‖z‖)) / 2 := by
    rw [← (hasSum_dyckExcursionWeight hz).tsum_eq, ← hre.tsum_eq]
    exact (norm_tsum_le_tsum_norm (hre.summable.congr fun s ↦ by simp)).trans_eq
      (tsum_congr fun s ↦ by simp)
  linarith [Real.sqrt_pos.mpr (by linarith : 0 < 1 - 4 * ‖z‖)]

private theorem summable_dyck_N_mul_two_pow_double {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    Summable fun x : ℕ × ℕ ↦
      ‖(x.2 : ℂ) * canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) x.1 x.2 *
        2 ^ x.2 * z ^ x.1‖ := by
  let r : ℝ := 1 - Real.sqrt (1 - 4 * ‖z‖)
  have hr0 : 0 ≤ r := sub_nonneg.mpr <|
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [norm_nonneg z]⟩
  have hr1 : r < 1 := sub_lt_self _ <| Real.sqrt_pos.mpr <| by linarith
  have hrow : ∀ p : ℕ, HasSum
      (fun n : ℕ ↦ ‖(p : ℂ) * canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) n p *
        2 ^ p * z ^ n‖) ((p : ℝ) * r ^ p) := fun p ↦ by
    have hpow := Complex.reCLM.hasSum (hasSum_dyck_pow (z := (‖z‖ : ℂ)) (by simpa using hz) p)
    rw [dyckExcursionGenFun_apply, show (1 : ℂ) - 4 * (‖z‖ : ℂ) = (((1 - 4 * ‖z‖ : ℝ) : ℂ)) by
      push_cast; rfl, ← Complex.ofReal_cpow (by linarith [norm_nonneg z]),
      ← Real.sqrt_eq_rpow] at hpow
    have hre_f : (((1 - ((Real.sqrt (1 - 4 * ‖z‖) : ℝ) : ℂ)) / 2) ^ p).re =
        ((1 - Real.sqrt (1 - 4 * ‖z‖)) / 2) ^ p := by
      rw [show (1 - ((Real.sqrt (1 - 4 * ‖z‖) : ℝ) : ℂ)) / 2 =
        (((1 - Real.sqrt (1 - 4 * ‖z‖)) / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [Complex.reCLM_apply, hre_f] at hpow
    rw [show (p : ℝ) * r ^ p = ((p : ℝ) * 2 ^ p) * ((1 - Real.sqrt (1 - 4 * ‖z‖)) / 2) ^ p by
      dsimp [r]; rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ (by norm_num)]]
    refine (hpow.mul_left ((p : ℝ) * 2 ^ p)).congr_fun fun n ↦ ?_
    have hnorm_c : ‖canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) n p‖ =
        (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) n p).re := by
      rw [Complex.norm_def, Complex.normSq_apply, canonicalPartition_dyck_im_zero, mul_zero,
        add_zero, Real.sqrt_mul_self (canonicalPartition_dyck_re_nonneg n p)]
    rw [Complex.reCLM_apply, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    simp only [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, hnorm_c]; ring
  have hcol : Summable fun p : ℕ ↦
      ∑' n : ℕ, ‖(p : ℂ) * canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) n p *
        2 ^ p * z ^ n‖ := by
    simp_rw [fun p ↦ (hrow p).tsum_eq]
    exact (summable_pow_mul_geometric_of_norm_lt_one 1
      (by rw [Real.norm_of_nonneg hr0]; exact hr1 : ‖r‖ < 1)).congr fun p ↦ by simp
  exact (Equiv.prodComm ℕ ℕ).summable_iff.mp ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).2
    ⟨fun p ↦ (hrow p).summable, hcol⟩)

/-- Generating function `∑'_{n ≥ 0} (∑_p p Z_{n,p} 2^p) z^n = (1-4z)^{-1} - (1-4z)^{-1/2}`
on `‖z‖ < 1 / 4`. -/
theorem dyck_N_mul_two_pow_hasSum {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    HasSum (fun n : ℕ ↦
      (∑ p ∈ Finset.range (n + 1),
        (p : ℂ) * canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) n p * 2 ^ p) * z ^ n)
      ((1 - 4 * z)⁻¹ - (1 - 4 * z) ^ ((-1 / 2 : ℝ) : ℂ)) := by
  have hg : Summable fun x : ℕ × ℕ ↦
      (x.2 : ℂ) * canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) x.1 x.2 *
        2 ^ x.2 * z ^ x.1 := (summable_dyck_N_mul_two_pow_double hz).of_norm
  have hgS : HasSum (fun n : ℕ ↦
        (∑ p ∈ Finset.range (n + 1), (p : ℂ) *
          canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) n p * 2 ^ p) * z ^ n)
      (∑' x : ℕ × ℕ, (x.2 : ℂ) *
        canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) x.1 x.2 * 2 ^ x.2 * z ^ x.1) := by
    refine hg.hasSum.prod_fiberwise fun n ↦ ?_
    rw [Finset.sum_mul]
    refine hasSum_sum_of_ne_finset_zero fun p hp ↦ ?_
    simp only [Finset.mem_range, not_lt] at hp; simp [canonicalPartition_eq_zero_of_lt _ hp]
  let w : ℂ := 2 * dyckExcursionGenFun z
  have hw : ‖w‖ < 1 := by
    rw [norm_mul, Complex.norm_ofNat]; linarith [norm_dyckExcursionGenFun_lt_half hz]
  have hgp : HasSum (fun p : ℕ ↦ (p : ℂ) * w ^ p)
      (∑' x : ℕ × ℕ, (x.2 : ℂ) *
        canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) x.1 x.2 * 2 ^ x.2 * z ^ x.1) := by
    refine ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hg.hasSum).prod_fiberwise fun p ↦ ?_
    rw [mul_pow, ← mul_assoc]
    refine ((hasSum_dyck_pow hz p).mul_left ((p : ℂ) * 2 ^ p)).congr_fun fun n ↦ ?_
    simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]; ring
  have hsum_val : (∑' x : ℕ × ℕ, (x.2 : ℂ) *
        canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) x.1 x.2 * 2 ^ x.2 * z ^ x.1) =
        (1 - 4 * z)⁻¹ - (1 - 4 * z) ^ ((-1 / 2 : ℝ) : ℂ) := by
    rw [hgp.unique (hasSum_nat_mul_pow hw)]
    have hw1 : 1 - w = (1 - 4 * z) ^ ((1 / 2 : ℝ) : ℂ) := by
      simp only [w, dyckExcursionGenFun_apply]; ring
    have h14_ne : 1 - 4 * z ≠ 0 := fun h0 ↦ by
      have hnorm4 : ‖4 * z‖ < 1 := by rw [norm_mul, Complex.norm_ofNat]; linarith
      rw [show (4 * z : ℂ) = 1 by linear_combination -h0, norm_one] at hnorm4
      exact lt_irrefl 1 hnorm4
    have hsq : (1 - w) * (1 - w) = 1 - 4 * z := by
      rw [hw1, ← Complex.cpow_add _ _ h14_ne]; norm_num
    rw [← mul_inv, hsq, show w = 1 - (1 - 4 * z) ^ ((1 / 2 : ℝ) : ℂ) by
      simp only [w, dyckExcursionGenFun_apply]; ring, sub_mul, one_mul]
    congr 1; rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ h14_ne]; congr 1; norm_num
  rw [← hsum_val]; exact hgS

/-- Exact weighted excursion-count sum `∑_{N=1}^S N Z_{S,N} 2^N = 4^S - choose(2S, S)` at the
critical fugacity `v = 1 / 2`. -/
theorem dyck_sum_N_mul_two_pow (S : ℕ) :
    ∑ N ∈ Finset.Icc 1 S,
        (N : ℝ) * (canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N).re * 2 ^ N =
      (4 : ℝ) ^ S - (Nat.choose (2 * S) S : ℝ) := by
  let Z1 : ℕ → ℂ := fun n ↦ ∑ p ∈ Finset.range (n + 1),
    (p : ℂ) * canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) n p * 2 ^ p
  have hcoeff : Z1 S = (4 : ℂ) ^ S - (Nat.choose (2 * S) S : ℂ) := by
    refine hasSum_pow_coeff_eq
      (a := Z1) (b := fun n ↦ (4 : ℂ) ^ n - (Nat.choose (2 * n) n : ℂ))
      (r := 1 / 4) (by norm_num) (fun _ hz ↦ dyck_N_mul_two_pow_hasSum hz) (fun z hz ↦ ?_) S
    have h4z : ‖4 * z‖ < 1 := by rw [norm_mul, Complex.norm_ofNat]; linarith
    exact (((hasSum_geometric_of_norm_lt_one h4z).congr_fun fun n ↦ by rw [mul_pow]).sub
      (hasSum_centralBinom hz)).congr_fun fun n ↦ by ring
  have hre := congrArg Complex.re hcoeff
  have h4 : ((4 : ℂ) ^ S).re = (4 : ℝ) ^ S := by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by rfl, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [Complex.sub_re, h4, Complex.natCast_re] at hre
  rw [← hre]
  simp only [Z1, Complex.re_sum, Finset.sum_range_succ', Nat.cast_zero, zero_mul, add_zero]
  refine Finset.sum_nbij' (fun N ↦ N - 1) (fun k ↦ k + 1)
    (fun _ hN ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hN ⊢; omega)
    (fun _ hk ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega)
    (fun _ hN ↦ by simp only [Finset.mem_Icc] at hN; omega) (fun _ _ ↦ by omega) fun N hN ↦ ?_
  rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hN).1,
    show ((N : ℕ) : ℂ) * canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N *
        (2 : ℂ) ^ N = canonicalPartition (fun s ↦ (dyckExcursionWeight s : ℂ)) S N *
        (((N : ℝ) * 2 ^ N : ℝ) : ℂ) by push_cast; ring,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; ring

end Papers.arxiv_2501_14953
