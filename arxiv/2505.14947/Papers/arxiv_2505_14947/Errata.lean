module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianhong Zhao, "A finite dimensional trace
   formula", arXiv:2505.14947 (v1), https://arxiv.org/abs/2505.14947. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2505_14947.Defs
public import Papers.arxiv_2505_14947.ErrataCounterexample
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2505_14947.ErrataFourier

/-!
# Divergence of the Unweighted Point-Mass Series in the Weighted Trace Formula

This module proves under standard Lean axioms that for the smooth unitary dipole counterexample
`(counterexampleU, counterexampleA)` constructed in
`Papers/arxiv-2505.14947/ErrataCounterexample.lean` (whose Fourier trace series is shown in
`Papers/arxiv-2505.14947/ErrataFourier.lean` to converge absolutely on all of `𝓢(ℝ, ℂ)`), the
unpaired right-hand side point-mass series `rhsPointMass counterexampleU counterexampleA` diverges
in `𝓢'(ℝ, ℂ)`:

* `not_tendsto_rhsPointMass_gaussian_counterexample`: evaluated on `gaussianSchwartz`, the point
  masses along `n ↦ counterexamplePsi1 (2 * π * n)` tend to `+∞`;
* `not_summable_rhsPointMass_counterexample`: `rhsPointMass counterexampleU counterexampleA` is
  not `Summable` in `𝓢'(ℝ, ℂ)`;
* `finite_zeros_counterexampleU_abs_le`: for every `R : ℝ`, `spectralDet counterexampleU` has only
  finitely many zeros in `[-R, R]`;
* `not_tendsto_symmetric_partial_sum_rhsPointMass_gaussian`: even the symmetric partial sums over
  `k₀ ∈ [-R, R]` evaluated on `gaussianSchwartz` fail to converge in `ℂ` as `R → +∞`.

## Main declarations

* `Papers.«arxiv-2505.14947».rhsPointMass`, `Papers.«arxiv-2505.14947».gaussianSchwartz`
* `Papers.«arxiv-2505.14947».not_tendsto_rhsPointMass_gaussian_counterexample`
* `Papers.«arxiv-2505.14947».not_summable_rhsPointMass_counterexample`
* `Papers.«arxiv-2505.14947».finite_zeros_counterexampleU_abs_le`
* `Papers.«arxiv-2505.14947».not_tendsto_symmetric_partial_sum_rhsPointMass_gaussian`

## Source correspondence

* `document.tex` (`arXiv:2505.14947v1`):
  Introduction (lines 99–103) and Proof section (lines 185–192).
-/

public section

noncomputable section

open Filter MeasureTheory SchwartzMap
open scoped Matrix InnerProductSpace Topology ContDiff

namespace Papers.arxiv_2505_14947

section RhsPointMassDivergence

/-- The point-mass term on the right-hand side of the weighted trace formula at a zero `k₀` of
`spectralDet U`. -/
def rhsPointMass {n : Type*} [Fintype n] [DecidableEq n]
    (U A : ℝ → Matrix n n ℂ) (k₀ : {k₀ : ℝ // spectralDet U k₀ = 0}) : 𝓢'(ℝ, ℂ) :=
  (fixedRayleigh (U k₀.1) (A k₀.1) / (‖eigenvalueSpeed U k₀.1‖ : ℂ)) •
    TemperedDistribution.delta k₀.1

theorem rhsPointMass_def {n : Type*} [Fintype n] [DecidableEq n]
    (U A : ℝ → Matrix n n ℂ) (k₀ : {k₀ : ℝ // spectralDet U k₀ = 0}) :
    rhsPointMass U A k₀ =
      (fixedRayleigh (U k₀.1) (A k₀.1) / (‖eigenvalueSpeed U k₀.1‖ : ℂ)) •
        TemperedDistribution.delta k₀.1 := by rfl

@[simp]
theorem rhsPointMass_apply {n : Type*} [Fintype n] [DecidableEq n]
    (U A : ℝ → Matrix n n ℂ) (k₀ : {k₀ : ℝ // spectralDet U k₀ = 0}) (g : 𝓢(ℝ, ℂ)) :
    rhsPointMass U A k₀ g =
      (fixedRayleigh (U k₀.1) (A k₀.1) / (‖eigenvalueSpeed U k₀.1‖ : ℂ)) * g k₀.1 := by
  rw [rhsPointMass_def]
  change ((fixedRayleigh (U k₀.1) (A k₀.1) / (‖eigenvalueSpeed U k₀.1‖ : ℂ)) •
    TemperedDistribution.delta k₀.1) g = _
  rw [smul_apply, TemperedDistribution.delta_apply, smul_eq_mul]

/-- The standard Schwartz Gaussian `k ↦ exp(-k²)` on `ℝ`. -/
def gaussianSchwartz : 𝓢(ℝ, ℂ) :=
  SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num)

theorem gaussianSchwartz_def :
    gaussianSchwartz = SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num) := by rfl

@[simp]
theorem gaussianSchwartz_apply (k : ℝ) :
    gaussianSchwartz k = (Real.exp (-(k ^ 2)) : ℂ) := by
  rw [gaussianSchwartz_def, SchwartzMap.gaussian_apply]
  simp only [one_mul, neg_mul, Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs,
    Complex.ofReal_exp, Complex.ofReal_neg]

private lemma spikeFn_tail_le_exp_neg (n : ℕ) (hn : 1 ≤ n) {t : ℝ}
    (ht_a : (2 * (n : ℝ) - 1) * Real.pi ≤ t)
    (hdist : Real.pi * Real.exp (-(((2 * (n : ℝ) - 1) * Real.pi) ^ 10) / 2) ≤
      |t - 2 * (n : ℝ) * Real.pi|)
    (hx_le : |t - 2 * (n : ℝ) * Real.pi| ≤ Real.pi) : spikeFn t ≤ Real.exp (-(n : ℝ)) := by
  set a : ℝ := (2 * (n : ℝ) - 1) * Real.pi; set c : ℝ := 2 * (n : ℝ) * Real.pi
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := (Nat.one_le_cast (α := ℝ)).mpr hn
  have ha_ge : Real.pi ≤ a := by nlinarith [Real.pi_pos]
  have hsin_sq : (Real.sin (t / 2)) ^ 2 = (Real.sin ((t - c) / 2)) ^ 2 := by
    rw [show t / 2 = (t - c) / 2 + (n : ℝ) * Real.pi by simp [c]; ring, Real.sin_add_nat_mul_pi,
      mul_pow, ← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow, one_mul]
  have hsin_ge : Real.exp (-(a ^ 10) / 2) ≤ |Real.sin ((t - c) / 2)| := by
    have hhalf : |(t - c) / 2| ≤ Real.pi / 2 := by rw [abs_div, abs_two]; linarith
    have hsin_abs : |Real.sin ((t - c) / 2)| = Real.sin |(t - c) / 2| := by
      rcases le_total 0 ((t - c) / 2) with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
          (by linarith [(abs_le.mp hhalf).2, Real.pi_pos]))]
      · rw [abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le h
          (by linarith [(abs_le.mp hhalf).1, Real.pi_pos])), ← Real.sin_neg, abs_of_nonpos h]
    rw [hsin_abs]; have hmul := Real.mul_le_sin (abs_nonneg _) hhalf
    rw [show (2 / Real.pi) * |(t - c) / 2| = |t - c| / Real.pi by rw [abs_div, abs_two]; field_simp]
      at hmul
    have h2 : Real.pi * Real.exp (-(a ^ 10) / 2) / Real.pi ≤ |t - c| / Real.pi :=
      div_le_div_of_nonneg_right hdist Real.pi_pos.le
    rw [mul_div_cancel_left₀ _ Real.pi_pos.ne'] at h2; linarith
  have hsin2 : Real.exp (-(t ^ 10)) ≤ (Real.sin (t / 2)) ^ 2 := by
    have h10 : Real.exp (-(t ^ 10) / 2) ≤ Real.exp (-(a ^ 10) / 2) :=
      Real.exp_le_exp.mpr (by linarith [pow_le_pow_left₀ (by linarith [Real.pi_pos]) ht_a 10])
    have hsq := pow_le_pow_left₀ (Real.exp_pos _).le (h10.trans hsin_ge) 2
    rw [sq_abs, ← hsin_sq, ← Real.exp_nat_mul] at hsq
    simpa [show (2 : ℝ) * (-(t ^ 10) / 2) = -(t ^ 10) by ring] using hsq
  have hge2 : 2 ≤ 2 * Real.exp (t ^ 10) * (Real.sin (t / 2)) ^ 2 := by
    have h1 : 1 = Real.exp (t ^ 10) * Real.exp (-(t ^ 10)) := by
      rw [Real.exp_neg, mul_inv_cancel₀ (Real.exp_ne_zero _)]
    linarith [mul_le_mul_of_nonneg_left hsin2 (Real.exp_pos (t ^ 10)).le]
  have hpow4 : (n : ℝ) ≤ t ^ 4 :=
    ((by nlinarith [Real.pi_gt_three] : (n : ℝ) ≤ a).trans ht_a).trans
      (le_self_pow₀ (by linarith [Real.pi_gt_three] : 1 ≤ t) (by norm_num : 4 ≠ 0))
  rw [spikeFn_def, spikeExponent_def, Real.exp_le_exp]; nlinarith [show 0 ≤ t ^ 4 by positivity]

private lemma intervalIntegral_spikeFn_wing {u v : ℝ} (huv : u ≤ v) (hv : v - u ≤ Real.pi)
    (n : ℕ) (hbd : ∀ t ∈ Set.Icc u v, spikeFn t ≤ Real.exp (-(n : ℝ))) :
    ∫ t in u..v, spikeFn t ≤ Real.pi * Real.exp (-(n : ℝ)) := by
  have hm := intervalIntegral.integral_mono_on (μ := volume) huv
    (contDiff_spikeFn.continuous.intervalIntegrable u v)
    (intervalIntegrable_const (c := Real.exp (-(n : ℝ))) (μ := volume)) hbd
  refine hm.trans ?_; simp only [intervalIntegral.integral_const, smul_eq_mul]
  nlinarith [Real.exp_pos (-(n : ℝ))]

private lemma intervalIntegral_spikeFn_band (n : ℕ) (hn : 1 ≤ n) :
    ∫ t in ((2 * (n : ℝ) - 1) * Real.pi)..((2 * (n : ℝ) + 1) * Real.pi), spikeFn t ≤
      4 * Real.pi * Real.exp (-(n : ℝ)) := by
  set a : ℝ := (2 * (n : ℝ) - 1) * Real.pi; set c : ℝ := 2 * (n : ℝ) * Real.pi
  set b : ℝ := (2 * (n : ℝ) + 1) * Real.pi; set r : ℝ := Real.pi * Real.exp (-(a ^ 10) / 2)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := (Nat.one_le_cast (α := ℝ)).mpr hn
  have ha_ge : Real.pi ≤ a := by nlinarith [Real.pi_pos]
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < Real.pi := by
    have : Real.exp (-(a ^ 10) / 2) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith [pow_pos (by linarith [Real.pi_pos] : 0 < a) 10])
    nlinarith [Real.pi_pos]
  have hac : c - a = Real.pi := by simp [a, c]; ring
  have hbc : b - c = Real.pi := by simp [b, c]; ring
  have hint : ∀ x y : ℝ, IntervalIntegrable spikeFn volume x y :=
    fun x y ↦ contDiff_spikeFn.continuous.intervalIntegrable x y
  have hsplit : ∫ t in a..b, spikeFn t =
      (∫ t in a..(c - r), spikeFn t) + (∫ t in (c - r)..(c + r), spikeFn t) +
        (∫ t in (c + r)..b, spikeFn t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint a (c - r)) (hint (c - r) (c + r)),
      intervalIntegral.integral_add_adjacent_intervals (hint a (c + r)) (hint (c + r) b)]
  have hI1 : ∫ t in a..(c - r), spikeFn t ≤ Real.pi * Real.exp (-(n : ℝ)) :=
    intervalIntegral_spikeFn_wing (by linarith) (by linarith) n fun t ht ↦
      spikeFn_tail_le_exp_neg n hn ht.1
        (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2])
        (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hI3 : ∫ t in (c + r)..b, spikeFn t ≤ Real.pi * Real.exp (-(n : ℝ)) :=
    intervalIntegral_spikeFn_wing (by linarith) (by linarith) n fun t ht ↦
      spikeFn_tail_le_exp_neg n hn (by linarith [ht.1])
        (by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1])
        (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hI2 : ∫ t in (c - r)..(c + r), spikeFn t ≤ 2 * Real.pi * Real.exp (-(n : ℝ)) := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) (by linarith : c - r ≤ c + r)
      (hint (c - r) (c + r)) (intervalIntegrable_const (c := Real.exp (b ^ 4)) (μ := volume))
      fun t ht ↦ (spikeFn_le_exp_pow_four t).trans (Real.exp_le_exp.mpr (pow_le_pow_left₀
        (by linarith [ht.1] : 0 ≤ t) (by linarith [ht.2] : t ≤ b) 4))
    refine hm.trans ?_; simp only [intervalIntegral.integral_const, smul_eq_mul]
    have hmul_eq : ((c + r) - (c - r)) * Real.exp (b ^ 4) =
        2 * Real.pi * Real.exp (b ^ 4 - a ^ 10 / 2) := by
      calc ((c + r) - (c - r)) * Real.exp (b ^ 4)
          = 2 * Real.pi * (Real.exp (-(a ^ 10) / 2) * Real.exp (b ^ 4)) := by dsimp [r]; ring
        _ = 2 * Real.pi * Real.exp (b ^ 4 - a ^ 10 / 2) := by rw [← Real.exp_add]; congr 2; ring
    rw [hmul_eq]; refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hba : b ≤ 3 * a := by dsimp [a, b]; nlinarith [Real.pi_pos]
    have hb4 : b ^ 4 ≤ 81 * a ^ 4 :=
      (pow_le_pow_left₀ (by positivity) hba 4).trans_eq (by ring)
    have ha6 : (729 : ℝ) ≤ a ^ 6 :=
      (by norm_num : (729 : ℝ) = 3 ^ 6).trans_le
        (pow_le_pow_left₀ (by norm_num) (Real.pi_gt_three.le.trans ha_ge) 6)
    have ha10 : 364 * a ^ 4 ≤ a ^ 10 / 2 := by
      have := mul_le_mul_of_nonneg_right (by linarith : 728 ≤ a ^ 6) (by positivity : 0 ≤ a ^ 4)
      linarith [show a ^ 6 * a ^ 4 = a ^ 10 by ring]
    have hna : (n : ℝ) ≤ a ^ 4 :=
      (by nlinarith [Real.pi_gt_three] : (n : ℝ) ≤ a).trans
        (le_self_pow₀ (by linarith [Real.pi_gt_three] : 1 ≤ a) (by norm_num : 4 ≠ 0))
    nlinarith [show 0 ≤ a ^ 4 by positivity]
  rw [hsplit]; linarith

private lemma exists_psi1_le_add_const :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, 0 ≤ u → counterexamplePsi1 u ≤ u + M := by
  let M₀ : ℝ := 2 * Real.pi * Real.exp (Real.pi ^ 4); let G : ℝ := (1 - Real.exp (-1))⁻¹
  have hlt1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hG : 0 < G := inv_pos.mpr (by linarith)
  refine ⟨M₀ + 4 * Real.pi * G, by positivity, fun u hu ↦ ?_⟩; rw [counterexamplePsi1_eq]
  have hsp : (∫ t in (0 : ℝ)..u, stepDeriv t) = u + ∫ t in (0 : ℝ)..u, spikeFn t := by
    simpa [stepDeriv_def] using intervalIntegral.integral_add
      (intervalIntegrable_const (c := (1 : ℝ)) (μ := volume))
      (contDiff_spikeFn.continuous.intervalIntegrable (μ := volume) 0 u)
  rw [hsp]; gcongr; obtain ⟨N, hN⟩ := exists_nat_gt (u / (2 * Real.pi))
  have huN : u ≤ (2 * (N : ℝ) + 1) * Real.pi := by
    have := mul_lt_mul_of_pos_right hN (by positivity : 0 < 2 * Real.pi)
    rw [div_mul_cancel₀ _ (by positivity)] at this; linarith [Real.pi_pos]
  have hint : ∀ x y : ℝ, IntervalIntegrable spikeFn volume x y :=
    fun x y ↦ contDiff_spikeFn.continuous.intervalIntegrable x y
  have hle_big : ∫ t in (0 : ℝ)..u, spikeFn t ≤
      ∫ t in (-Real.pi)..((2 * (N : ℝ) + 1) * Real.pi), spikeFn t := by
    have h0 : 0 ≤ ∫ t in (-Real.pi)..(0 : ℝ), spikeFn t :=
      intervalIntegral.integral_nonneg (μ := volume) (by linarith [Real.pi_pos] : -Real.pi ≤ 0)
        fun t _ ↦ (spikeFn_pos t).le
    have h1 : 0 ≤ ∫ t in u..((2 * (N : ℝ) + 1) * Real.pi), spikeFn t :=
      intervalIntegral.integral_nonneg (μ := volume) huN fun t _ ↦ (spikeFn_pos t).le
    linarith [intervalIntegral.integral_add_adjacent_intervals (hint (-Real.pi) 0) (hint 0 u),
      intervalIntegral.integral_add_adjacent_intervals (hint (-Real.pi) u)
        (hint u ((2 * (N : ℝ) + 1) * Real.pi))]
  have hsum_eq : (∫ t in (-Real.pi)..((2 * (N : ℝ) + 1) * Real.pi), spikeFn t) =
      ∑ k ∈ Finset.range (N + 1),
        ∫ t in ((2 * (k : ℝ) - 1) * Real.pi)..((2 * (k : ℝ) + 1) * Real.pi), spikeFn t := by
    have htel := intervalIntegral.sum_integral_adjacent_intervals (f := spikeFn) (μ := volume)
      (a := fun k : ℕ ↦ (2 * (k : ℝ) - 1) * Real.pi) (fun k _ ↦ hint _ _) (n := N + 1)
    rw [show (2 * ((0 : ℕ) : ℝ) - 1) * Real.pi = -Real.pi by simp,
      show (2 * ((N + 1 : ℕ) : ℝ) - 1) * Real.pi = (2 * (N : ℝ) + 1) * Real.pi by
        push_cast; ring] at htel
    rw [← htel]; exact Finset.sum_congr rfl fun k _ ↦ by congr 2; push_cast; ring
  rw [Finset.sum_range_succ'] at hsum_eq
  have h0_bound : ∫ t in ((2 * ((0 : ℕ) : ℝ) - 1) * Real.pi)..((2 * ((0 : ℕ) : ℝ) + 1) * Real.pi),
      spikeFn t ≤ M₀ := by
    rw [show (2 * ((0 : ℕ) : ℝ) - 1) * Real.pi = -Real.pi by ring,
      show (2 * ((0 : ℕ) : ℝ) + 1) * Real.pi = Real.pi by ring]
    have hm := intervalIntegral.integral_mono_on (μ := volume)
      (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi) (hint (-Real.pi) Real.pi)
      (intervalIntegrable_const (c := Real.exp (Real.pi ^ 4)) (μ := volume)) fun t ⟨ht1, ht2⟩ ↦ by
        refine (spikeFn_le_exp_pow_four t).trans (Real.exp_le_exp.mpr ?_)
        have hsq : t ^ 2 ≤ Real.pi ^ 2 := by nlinarith
        nlinarith [sq_nonneg t, sq_nonneg Real.pi]
    refine hm.trans_eq (by simp [M₀]; ring)
  have htail_bound : ∑ k ∈ Finset.range N,
      ∫ t in ((2 * ((k + 1 : ℕ) : ℝ) - 1) * Real.pi)..((2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi),
        spikeFn t ≤ 4 * Real.pi * G := by
    calc ∑ k ∈ Finset.range N, ∫ t in ((2 * ((k + 1 : ℕ) : ℝ) - 1) * Real.pi)..
          ((2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi), spikeFn t
        ≤ ∑ k ∈ Finset.range N, 4 * Real.pi * Real.exp (-((k + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun k _ ↦ intervalIntegral_spikeFn_band (k + 1) (by omega)
      _ = 4 * Real.pi * ∑ k ∈ Finset.range N, (Real.exp (-1)) ^ (k + 1) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Real.exp_nat_mul]; congr 2; push_cast; ring
      _ ≤ 4 * Real.pi * ∑ k ∈ Finset.range N, (Real.exp (-1)) ^ k :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
            pow_le_pow_of_le_one (Real.exp_pos _).le hlt1.le (Nat.le_succ k)) (by positivity)
      _ ≤ 4 * Real.pi * G := by
          gcongr; have hgeom := summable_geometric_of_lt_one (Real.exp_pos _).le hlt1
          exact (hgeom.sum_le_tsum (Finset.range N)
            (fun k _ ↦ pow_nonneg (Real.exp_pos _).le k)).trans_eq
            (tsum_geometric_of_lt_one (Real.exp_pos _).le hlt1)
  linarith

private lemma tendsto_exp_quartic_sub_quad_atTop (M : ℝ) :
    Tendsto (fun n : ℕ ↦ Real.exp ((2 * Real.pi * (n : ℝ)) ^ 4 - (2 * Real.pi * (n : ℝ) + M) ^ 2))
      atTop atTop := by
  refine Real.tendsto_exp_atTop.comp ?_; rw [tendsto_atTop_atTop]; intro B
  obtain ⟨N, hN⟩ := exists_nat_gt (max (|M| + 3) (max B 0))
  refine ⟨N, fun n hn ↦ ?_⟩; set u : ℝ := 2 * Real.pi * (n : ℝ)
  have hu_big : max (|M| + 3) (max B 0) < u :=
    (lt_of_lt_of_le hN (Nat.cast_le.mpr hn)).trans_le (by nlinarith [Real.pi_gt_three])
  have h1 : (u + M) ^ 2 ≤ 4 * u ^ 2 := by
    have hM1 : u + M ≤ 2 * u := by linarith [le_abs_self M, lt_of_le_of_lt (le_max_left _ _) hu_big]
    have hM2 : 0 ≤ u + M := by linarith [neg_le_abs M, lt_of_le_of_lt (le_max_left _ _) hu_big]
    nlinarith
  have hu3 : (3 : ℝ) < u := by linarith [abs_nonneg M, lt_of_le_of_lt (le_max_left _ _) hu_big]
  have h9 : 9 < u ^ 2 := by nlinarith
  have h2 : 5 * u ^ 2 ≤ u ^ 4 := by nlinarith [sq_nonneg u]
  have hu_sq : u ≤ u ^ 2 := by nlinarith
  have hB : B ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans hu_big.le; linarith

/-- Evaluating the right-hand side point masses on `gaussianSchwartz` fails to vanish along
`Filter.cofinite`: along `n ↦ counterexamplePsi1 (2 * π * n)`, the norms tend to `+∞`. -/
theorem not_tendsto_rhsPointMass_gaussian_counterexample :
    ¬ Tendsto (fun k₀ : {k₀ : ℝ // spectralDet counterexampleU k₀ = 0} ↦
        ‖rhsPointMass counterexampleU counterexampleA k₀ gaussianSchwartz‖)
      cofinite (𝓝 (0 : ℝ)) := by
  obtain ⟨M, _, hpsi1⟩ := exists_psi1_le_add_const
  let seq : ℕ → {k₀ : ℝ // spectralDet counterexampleU k₀ = 0} := fun n ↦
    ⟨counterexamplePsi1 (2 * Real.pi * (n : ℝ)),
      (spectralDet_counterexampleU_eq_zero_iff _).mpr (Or.inl ⟨(n : ℤ), by simp⟩)⟩
  have hinj : Function.Injective seq := fun a b hab ↦
    Nat.cast_injective (mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0)
      (strictMono_counterexamplePsi1.injective (congrArg Subtype.val hab)))
  have htend : Tendsto (fun n : ℕ ↦
      ‖rhsPointMass counterexampleU counterexampleA (seq n) gaussianSchwartz‖) atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_) (tendsto_exp_quartic_sub_quad_atTop M)
    have hnorm : ‖rhsPointMass counterexampleU counterexampleA (seq n) gaussianSchwartz‖ =
        stepDeriv (2 * Real.pi * (n : ℝ)) *
          Real.exp (-(counterexamplePsi1 (2 * Real.pi * (n : ℝ)) ^ 2)) := by
      rw [rhsPointMass_apply, gaussianSchwartz_apply, norm_mul]
      have hpair := rayleigh_and_speed_at_psi1 (n : ℤ); simp only [seq, Int.cast_natCast] at hpair ⊢
      rw [hpair.1, hpair.2, norm_div, norm_one, Complex.norm_real, norm_norm, norm_mul,
        Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (deriv_counterexampleTheta1_pos _), (hasDerivAt_counterexampleTheta1 _).deriv,
        counterexampleTheta1_psi1, deriv_counterexamplePsi1, one_div, inv_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hnorm]
    have hsp : Real.exp ((2 * Real.pi * (n : ℝ)) ^ 4) ≤ stepDeriv (2 * Real.pi * (n : ℝ)) := by
      have h2 := spikeFn_two_pi_mul_int (n : ℤ); simp only [Int.cast_natCast] at h2
      rw [stepDeriv_def]; linarith
    have h0 : 0 ≤ counterexamplePsi1 (2 * Real.pi * (n : ℝ)) :=
      (by positivity : 0 ≤ 2 * Real.pi * (n : ℝ)).trans
        (id_le_counterexamplePsi1_of_nonneg (by positivity))
    have hexp : Real.exp (-((2 * Real.pi * (n : ℝ) + M) ^ 2)) ≤
        Real.exp (-(counterexamplePsi1 (2 * Real.pi * (n : ℝ)) ^ 2)) :=
      Real.exp_le_exp.mpr (by linarith [pow_le_pow_left₀ h0 (hpsi1 _ (by positivity)) 2])
    rw [sub_eq_add_neg, Real.exp_add]
    exact mul_le_mul hsp hexp (Real.exp_pos _).le
      (by linarith [one_lt_stepDeriv (2 * Real.pi * (n : ℝ))])
  intro hzero
  exact not_tendsto_atTop_of_tendsto_nhds
    (hzero.comp (Nat.cofinite_eq_atTop ▸ hinj.tendsto_cofinite)) htend

/-- The unweighted point-mass series `rhsPointMass counterexampleU counterexampleA` is not
summable in `𝓢'(ℝ, ℂ)`. -/
theorem not_summable_rhsPointMass_counterexample :
    ¬ Summable (rhsPointMass counterexampleU counterexampleA) := fun hsum ↦ by
  have h0 := (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp
    hsum.tendsto_cofinite_zero gaussianSchwartz).norm
  have hz : ((0 : 𝓢'(ℝ, ℂ)) gaussianSchwartz) = 0 := rfl
  rw [hz, norm_zero] at h0; exact not_tendsto_rhsPointMass_gaussian_counterexample h0

/-- For every radius `R : ℝ`, there are only finitely many zeros of `spectralDet counterexampleU`
inside `[-R, R]`. -/
theorem finite_zeros_counterexampleU_abs_le (R : ℝ) :
    {k₀ : ℝ | spectralDet counterexampleU k₀ = 0 ∧ |k₀| ≤ R}.Finite := by
  have h1 : ∀ u : ℝ, |u| ≤ |counterexamplePsi1 u| := fun u ↦ by
    rcases le_total 0 u with hu | hu
    · have h := id_le_counterexamplePsi1_of_nonneg hu
      rw [abs_of_nonneg hu, abs_of_nonneg (hu.trans h)]; exact h
    · have h := counterexamplePsi1_le_id_of_nonpos hu
      rw [abs_of_nonpos hu, abs_of_nonpos (h.trans hu)]; linarith
  let B : ℤ := Int.ceil ((max R 0 + 1) / (2 * Real.pi)) + 1
  have hmem : ∀ n : ℤ, |2 * Real.pi * (n : ℝ)| ≤ max R 0 + 1 → n ∈ Finset.Icc (-B) B := by
    intro n hn; rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hn
    have hdiv := (le_div_iff₀' (by positivity : 0 < 2 * Real.pi)).mpr hn
    have hceil := Int.le_ceil ((max R 0 + 1) / (2 * Real.pi))
    have hlt : |(n : ℝ)| < (B : ℝ) := by
      have : (B : ℝ) = (Int.ceil ((max R 0 + 1) / (2 * Real.pi)) : ℝ) + 1 := by push_cast [B]; rfl
      linarith
    have hpair := abs_lt.mp hlt
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hpair.1.le, by exact_mod_cast hpair.2.le⟩
  have hsub : {k₀ : ℝ | spectralDet counterexampleU k₀ = 0 ∧ |k₀| ≤ R} ⊆
      (Finset.Icc (-B) B : Set ℤ).image (fun n : ℤ ↦ counterexamplePsi1 (2 * Real.pi * (n : ℝ))) ∪
        (Finset.Icc (-B) B : Set ℤ).image
          (fun n : ℤ ↦ counterexamplePsi2 (2 * Real.pi * (n : ℝ))) := by
    intro k₀ ⟨hk₀, hkR⟩
    rcases (spectralDet_counterexampleU_eq_zero_iff k₀).mp hk₀ with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · exact Or.inl ⟨n, Finset.mem_coe.mpr (hmem n ((h1 _).trans
        (hkR.trans (by linarith [le_max_left R 0])))), rfl⟩
    · refine Or.inr ⟨n, Finset.mem_coe.mpr (hmem n ?_), rfl⟩
      have htri := abs_add_le (counterexamplePsi1 (2 * Real.pi * (n : ℝ)) +
        shiftFn (2 * Real.pi * (n : ℝ))) (-shiftFn (2 * Real.pi * (n : ℝ)))
      rw [add_neg_cancel_right, abs_neg, abs_of_pos (shiftFn_pos _)] at htri
      have : |counterexamplePsi1 (2 * Real.pi * (n : ℝ))| ≤
          |counterexamplePsi2 (2 * Real.pi * (n : ℝ))| + 1 / 100 := by
        rw [counterexamplePsi2_eq]; linarith [shiftFn_le (2 * Real.pi * (n : ℝ))]
      linarith [h1 (2 * Real.pi * (n : ℝ)), le_max_left R 0]
  exact ((Finset.finite_toSet _).image _ |>.union ((Finset.finite_toSet _).image _)).subset hsub

private lemma counterexamplePsi1_neg (u : ℝ) :
    counterexamplePsi1 (-u) = -counterexamplePsi1 u := by
  simp only [counterexamplePsi1_eq]
  have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := u) stepDeriv
  have heven : ∀ t, stepDeriv (-t) = stepDeriv t := fun t ↦ by
    simp [stepDeriv_def, spikeFn_even]
  simp_rw [heven, neg_zero] at hcomp
  linarith [intervalIntegral.integral_symm (f := stepDeriv) (μ := volume) (-u) 0]

private lemma symm_zero_finset_insert (n : ℕ) (hn : 1 ≤ n) :
    let R₁ := counterexamplePsi1 (2 * Real.pi * (n : ℝ)) + shiftFn (2 * Real.pi * (n : ℝ)) / 2
    let R₂ := counterexamplePsi1 (2 * Real.pi * (n : ℝ)) + 3 * shiftFn (2 * Real.pi * (n : ℝ)) / 2
    let k' := counterexamplePsi2 (2 * Real.pi * (n : ℝ))
    (finite_zeros_counterexampleU_abs_le R₂).toFinset =
      insert k' (finite_zeros_counterexampleU_abs_le R₁).toFinset ∧
      k' ∉ (finite_zeros_counterexampleU_abs_le R₁).toFinset := by
  intro R₁ R₂ k'
  let N : ℤ := (n : ℤ); let f : ℤ → ℝ := fun m ↦ counterexamplePsi1 (2 * Real.pi * (m : ℝ))
  let s : ℤ → ℝ := fun m ↦ shiftFn (2 * Real.pi * (m : ℝ))
  have hR₁ : R₁ = f N + s N / 2 := rfl; have hR₂ : R₂ = f N + 3 * s N / 2 := rfl
  have hf_neg : f (-N) = -f N := by simp only [f, Int.cast_neg, mul_neg, counterexamplePsi1_neg]
  have hf_mono : ∀ {a b : ℤ}, a ≤ b → f a ≤ f b := fun hab ↦
    strictMono_counterexamplePsi1.monotone
      (mul_le_mul_of_nonneg_left (Int.cast_le.mpr hab) (by positivity))
  have hf_step : ∀ m : ℤ, 2 * Real.pi ≤ f (m + 1) - f m := counterexamplePsi1_two_pi_add_one_sub
  have hs_pos : ∀ m : ℤ, 0 < s m := fun m ↦ shiftFn_pos _
  have hs_le : ∀ m : ℤ, s m ≤ 1 / 100 := fun m ↦ shiftFn_le _
  have hk_pos : 0 < f N := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by dsimp [N]; exact_mod_cast hn
    have h2n : (1 : ℝ) ≤ 2 * Real.pi * (N : ℝ) := by nlinarith [Real.pi_gt_three]
    linarith [id_le_counterexamplePsi1_of_nonneg (by linarith : 0 ≤ 2 * Real.pi * (N : ℝ))]
  have hk'_eq : k' = f N + s N := by simp [k', f, s, N, counterexamplePsi2_eq]
  have hk'_mem : k' ∈ (finite_zeros_counterexampleU_abs_le R₂).toFinset := by
    rw [Set.Finite.mem_toFinset]
    refine ⟨(spectralDet_counterexampleU_eq_zero_iff _).mpr (Or.inr ⟨N, rfl⟩), ?_⟩
    rw [hk'_eq, abs_of_pos (by linarith [hs_pos N]), hR₂]; linarith [hs_pos N]
  have hk'_not : k' ∉ (finite_zeros_counterexampleU_abs_le R₁).toFinset := by
    rw [Set.Finite.mem_toFinset]; rintro ⟨_, hle⟩
    rw [hk'_eq, abs_of_pos (by linarith [hs_pos N]), hR₁] at hle; linarith [hs_pos N]
  have hlow : ∀ m : ℤ, m ≤ -N - 1 → f m + s m < -R₂ := fun m hm ↦ by
    have h1 := hf_step m; have h2 := hf_mono (by omega : m + 1 ≤ -N)
    rw [hf_neg] at h2; rw [hR₂]; linarith [hs_le m, hs_le N, Real.pi_gt_three]
  have hhigh : ∀ m : ℤ, N + 1 ≤ m → R₂ < f m := fun m hm ↦ by
    have h1 := hf_step N; have h2 := hf_mono hm; rw [hR₂]; linarith [hs_le N, Real.pi_gt_three]
  refine ⟨?_, hk'_not⟩
  ext z; rw [Finset.mem_insert, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]; constructor
  · rintro ⟨hz, hzR₂⟩
    by_cases hzk : z = k'
    · exact Or.inl hzk
    · right; refine ⟨hz, ?_⟩
      rcases (spectralDet_counterexampleU_eq_zero_iff z).mp hz with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · change |f m| ≤ R₁
        by_cases htop : N + 1 ≤ m
        · exfalso; change |f m| ≤ R₂ at hzR₂; linarith [(abs_le.mp hzR₂).2, hhigh m htop]
        · by_cases hbot : m ≤ -N - 1
          · exfalso; change |f m| ≤ R₂ at hzR₂; linarith [(abs_le.mp hzR₂).1, hlow m hbot, hs_pos m]
          · have hlo := hf_mono (by omega : -N ≤ m); rw [hf_neg] at hlo
            have hhi := hf_mono (by omega : m ≤ N)
            rw [abs_le, hR₁]; constructor <;> linarith [hs_pos N]
      · have hmn : m ≠ N := fun h ↦ hzk (by subst h; rfl)
        rw [counterexamplePsi2_eq] at hzR₂ ⊢
        change |f m + s m| ≤ R₁
        by_cases htop : N + 1 ≤ m
        · exfalso; change |f m + s m| ≤ R₂ at hzR₂
          linarith [(abs_le.mp hzR₂).2, hhigh m htop, hs_pos m]
        · by_cases hbot : m ≤ -N - 1
          · exfalso; change |f m + s m| ≤ R₂ at hzR₂; linarith [(abs_le.mp hzR₂).1, hlow m hbot]
          · have h1 := hf_step m; have h2 := hf_mono (by omega : m + 1 ≤ N)
            have hlo := hf_mono (by omega : -N ≤ m); rw [hf_neg] at hlo
            rw [abs_le, hR₁]
            constructor <;> linarith [hs_pos m, hs_le m, hs_pos N, Real.pi_gt_three]
  · rintro (rfl | ⟨hz, hzR₁⟩)
    · exact (Set.Finite.mem_toFinset _).mp hk'_mem
    · exact ⟨hz, hzR₁.trans (by rw [hR₁, hR₂]; linarith [hs_pos N])⟩

/-- Even the symmetric partial sums over `k₀ ∈ [-R, R]` evaluated on `gaussianSchwartz` fail to
converge in `ℂ` as `R → +∞`. -/
theorem not_tendsto_symmetric_partial_sum_rhsPointMass_gaussian :
    ¬ ∃ L : ℂ, Tendsto (fun R : ℝ ↦
      ∑ k₀ ∈ (finite_zeros_counterexampleU_abs_le R).toFinset,
        (fixedRayleigh (counterexampleU k₀) (counterexampleA k₀) /
          (‖eigenvalueSpeed counterexampleU k₀‖ : ℂ)) *
          gaussianSchwartz k₀) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩; obtain ⟨M, _, hpsi1⟩ := exists_psi1_le_add_const
  let R₁ : ℕ → ℝ := fun n ↦
    counterexamplePsi1 (2 * Real.pi * (n : ℝ)) + shiftFn (2 * Real.pi * (n : ℝ)) / 2
  let R₂ : ℕ → ℝ := fun n ↦
    counterexamplePsi1 (2 * Real.pi * (n : ℝ)) + 3 * shiftFn (2 * Real.pi * (n : ℝ)) / 2
  have hR₁ : Tendsto R₁ atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_)
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < 2 * Real.pi))
    have := id_le_counterexamplePsi1_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * (n : ℝ))
    dsimp [R₁]; linarith [shiftFn_pos (2 * Real.pi * (n : ℝ))]
  have hR₂ : Tendsto R₂ atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by dsimp [R₁, R₂]; linarith [shiftFn_pos (2 * Real.pi * (n : ℝ))])
      hR₁
  have hdiff_zero : Tendsto (fun n : ℕ ↦
      ‖(∑ k₀ ∈ (finite_zeros_counterexampleU_abs_le (R₂ n)).toFinset,
          (fixedRayleigh (counterexampleU k₀) (counterexampleA k₀) /
            (‖eigenvalueSpeed counterexampleU k₀‖ : ℂ)) * gaussianSchwartz k₀) -
        (∑ k₀ ∈ (finite_zeros_counterexampleU_abs_le (R₁ n)).toFinset,
          (fixedRayleigh (counterexampleU k₀) (counterexampleA k₀) /
            (‖eigenvalueSpeed counterexampleU k₀‖ : ℂ)) * gaussianSchwartz k₀)‖)
      atTop (𝓝 0) := by
    simpa [sub_self, norm_zero] using ((hL.comp hR₂).sub (hL.comp hR₁)).norm
  have hblow : Tendsto (fun n : ℕ ↦
      ‖(∑ k₀ ∈ (finite_zeros_counterexampleU_abs_le (R₂ n)).toFinset,
          (fixedRayleigh (counterexampleU k₀) (counterexampleA k₀) /
            (‖eigenvalueSpeed counterexampleU k₀‖ : ℂ)) * gaussianSchwartz k₀) -
        (∑ k₀ ∈ (finite_zeros_counterexampleU_abs_le (R₁ n)).toFinset,
          (fixedRayleigh (counterexampleU k₀) (counterexampleA k₀) /
            (‖eigenvalueSpeed counterexampleU k₀‖ : ℂ)) * gaussianSchwartz k₀)‖)
      atTop atTop := by
    have ht := (tendsto_exp_quartic_sub_quad_atTop (M + 1)).const_mul_atTop
      (by norm_num : (0 : ℝ) < 1 / 2)
    refine tendsto_atTop_mono' atTop (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩) ht
    obtain ⟨hS₂, hk'_not⟩ := symm_zero_finset_insert n hn
    set k' := counterexamplePsi2 (2 * Real.pi * (n : ℝ))
    have hdiff_eq :
        (∑ k₀ ∈ (finite_zeros_counterexampleU_abs_le (R₂ n)).toFinset,
            (fixedRayleigh (counterexampleU k₀) (counterexampleA k₀) /
              (‖eigenvalueSpeed counterexampleU k₀‖ : ℂ)) * gaussianSchwartz k₀) -
          (∑ k₀ ∈ (finite_zeros_counterexampleU_abs_le (R₁ n)).toFinset,
            (fixedRayleigh (counterexampleU k₀) (counterexampleA k₀) /
              (‖eigenvalueSpeed counterexampleU k₀‖ : ℂ)) * gaussianSchwartz k₀) =
          (fixedRayleigh (counterexampleU k') (counterexampleA k') /
            (‖eigenvalueSpeed counterexampleU k'‖ : ℂ)) * gaussianSchwartz k' := by
      dsimp only [R₁, R₂, k'] at hS₂ hk'_not ⊢; rw [hS₂, Finset.sum_insert hk'_not]; ring
    dsimp only; rw [hdiff_eq]
    have hpair := rayleigh_and_speed_at_psi2 (n : ℤ); simp only [Int.cast_natCast] at hpair ⊢
    rw [gaussianSchwartz_apply, norm_mul, hpair.1, hpair.2, norm_div, norm_neg, norm_one,
      Complex.norm_real, norm_norm, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (deriv_counterexampleTheta2_pos _),
      (hasDerivAt_counterexampleTheta2 _).deriv, counterexampleTheta2_psi2,
      deriv_counterexamplePsi2, div_inv_eq_mul, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hsp : (1 / 2 : ℝ) * Real.exp ((2 * Real.pi * (n : ℝ)) ^ 4) ≤
        stepDeriv (2 * Real.pi * (n : ℝ)) + deriv shiftFn (2 * Real.pi * (n : ℝ)) := by
      have h2 := spikeFn_two_pi_mul_int (n : ℤ); simp only [Int.cast_natCast] at h2
      have h1 : Real.exp ((2 * Real.pi * (n : ℝ)) ^ 4) ≤ stepDeriv (2 * Real.pi * (n : ℝ)) := by
        rw [stepDeriv_def]; linarith
      have hexp1 : 1 ≤ Real.exp ((2 * Real.pi * (n : ℝ)) ^ 4) := by
        rw [Real.one_le_exp_iff]; positivity
      linarith [(abs_le.mp (abs_deriv_shiftFn_le (2 * Real.pi * (n : ℝ)))).1]
    have hbd : k' ≤ 2 * Real.pi * (n : ℝ) + (M + 1) := by
      dsimp [k']; rw [counterexamplePsi2_eq]
      linarith [hpsi1 (2 * Real.pi * (n : ℝ)) (by positivity), shiftFn_le (2 * Real.pi * (n : ℝ))]
    have hk'_pos : 0 ≤ k' := by
      dsimp [k']; rw [counterexamplePsi2_eq]
      linarith [id_le_counterexamplePsi1_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * (n : ℝ)),
        shiftFn_pos (2 * Real.pi * (n : ℝ)), (by positivity : (0 : ℝ) ≤ 2 * Real.pi * (n : ℝ))]
    have hexp : Real.exp (-((2 * Real.pi * (n : ℝ) + (M + 1)) ^ 2)) ≤ Real.exp (-(k' ^ 2)) :=
      Real.exp_le_exp.mpr (by linarith [pow_le_pow_left₀ hk'_pos hbd 2])
    calc (1 / 2 : ℝ) * Real.exp ((2 * Real.pi * (n : ℝ)) ^ 4 -
          (2 * Real.pi * (n : ℝ) + (M + 1)) ^ 2)
        = (1 / 2 : ℝ) * Real.exp ((2 * Real.pi * (n : ℝ)) ^ 4) *
            Real.exp (-((2 * Real.pi * (n : ℝ) + (M + 1)) ^ 2)) := by
            rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc]
      _ ≤ (stepDeriv (2 * Real.pi * (n : ℝ)) + deriv shiftFn (2 * Real.pi * (n : ℝ))) *
            Real.exp (-(k' ^ 2)) :=
          mul_le_mul hsp hexp (Real.exp_pos _).le
            (by linarith [Real.exp_pos ((2 * Real.pi * (n : ℝ)) ^ 4)])
  exact not_tendsto_atTop_of_tendsto_nhds hdiff_zero hblow

end RhsPointMassDivergence

end Papers.arxiv_2505_14947

end

end
