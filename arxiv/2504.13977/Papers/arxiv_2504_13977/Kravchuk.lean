module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Kania, Larry Wasserman, Sivaraman
   Balakrishnan, "Testing Random Effects for Binomial Data", arXiv:2504.13977,
   https://arxiv.org/abs/2504.13977. Original paper copyright (c) 2025 Lucas Kania, Larry
   Wasserman, Sivaraman Balakrishnan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Krawtchouk.Orthogonality
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2504_13977.Model
public import Papers.arxiv_2504_13977.TestingFramework

import PaperLib.Probability.StatisticalMechanics.DobrushinRetraction
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Kravchuk Polynomials, Moment Bounds, and Moment-Variance Calculations

Kravchuk and normalized Kravchuk polynomials, generating-series and local Bernstein expansions,
binomial orthogonality, unbiased centered-moment estimation, total variation and $\chi^2$
moment bounds, and exact expectations and variances of the first two normalized Kravchuk
polynomials for Lucas Kania, Larry Wasserman, and Sivaraman Balakrishnan, *Testing Random Effects
for Binomial Data* (`arXiv:2504.13977`).

## Main declarations

* Polynomials and `PaperLib` bridge: `kravchuk`, `kravchuk_eq_coeff`, `normKrawtchouk`,
  `kravchuk_generating_series`, `bernsteinBasis_div_eq_sum_kravchuk`,
  `bernsteinBasis_local_expansion`, `iteratedDeriv_bernsteinBasis`.
* Orthogonality and unbiasedness: `kravchuk_orthogonality_sum`, `kravchuk_orthogonality`,
  `kravchuk_unbiased`, `kravchuk_unbiased_marginal`.
* Divergence bounds via moment differences: `momentDist`, `probTvDist_marginalMeasure_eq_half_sum`,
  `tvbound`, `tvbound_ext`, `abstract_chi2_bound`, `chi2bound`, `bernstein_deviation`,
  `bernstein_deviation_middle_counterexample`, `general_chi2_bound`.
* First and second Kravchuk moments and variances: `kravchuk1_sq_expectation_binomial`,
  `kravchuk1_variance_binomial`, `kravchuk1_variance_binomial_le`,
  `kravchuk1_variance_marginal`, `kravchuk1_variance_marginal_le`,
  `kravchuk2_expectation_binomial`, `kravchuk2_sq_expectation_binomial`,
  `kravchuk2_variance_binomial_self`, `kravchuk2_variance_binomial_eq`,
  `kravchuk2_variance_binomial_le`, `kravchuk2_expectation_marginal`,
  `kravchuk2_variance_marginal_le`.

## Source correspondence

* Section 3.1 (`\label{sec:plugin_test}`): normalized Kravchuk definition and second-order form.
* Section 3.2 (`\label{sec:lower_bounds_gof}`): `tvbound`.
* Section 4 (`\label{sec:homogeneity_testing}`): `chi2bound`.
* Appendix A (`\label{sec:kravchuk}`, `\label{sec:tvbound_proof}`, `\label{sec:chi2_proof}`,
  `\label{sec:1stKravchuk}`, `\label{sec:2ndKravchuk}`): generating series, Bernstein expansion,
  orthogonality, `tvbound_ext`, `abstract_chi2_bound`, `bernstein_deviation`, `general_chi2_bound`,
  and first/second Kravchuk moments and variances.

## Formalization notes

* `lemma:tvbound_ext` (eq. 696): missing `√` on `M_p(π₁, π₀)` on the LHS (present in
  `lemma:tvbound` and in the proof).
* `lemma:abstract_chi2_bound` (eq. 723): range `1 ≤ j ≤ t` omits `j = 0`, which is required so
  `P_{π₀}({0}) > 0` (`0 ≤ j ≤ t`).
* `prop:bernstein_deviation` (eq. 751): middle upper bound
  `(1 + ((1 - p) / p) ^ (j / t) * |u - p| / (1 - p)) ^ t - 1` fails (e.g. `t = 3, j = 2,
  p = 1 / 9, u = 2 / 9` yields `5 / 2 > 19 / 8`) because the proof applies Jensen's inequality in
  reverse to the convex map `v ↦ ((1 - p) / p) ^ v`; repaired via the sharp product bound
  `(1 + |u - p| / p) ^ j * (1 + |u - p| / (1 - p)) ^ (t - j) - 1 ≤ (1 + |u - p| / p) ^ t - 1`.
* `sec:1stKravchuk` (eqs. 800, 811–813): `Δ` / `d₁` require absolute values `|Δ|` /
  `∫ |q - p| dπ` when `(1 - 2 * p) * Δ > Δ`.
* `sec:2ndKravchuk`: eq. 825 omits factor `2` in `2 * μ_p ^ 2 / ((t - 1) * t)`; eqs. 834–836 and
  845–852 omit factor `2` on the `Δ^2` / `d₂` term (`4 * (1 / t^2 + μ_p / t)`) and omit absolute
  values on odd powers `Δ, Δ^3` (`|Δ|, |Δ|^3`).
-/

@[expose] public section

namespace Papers.arxiv_2504_13977

open MeasureTheory ProbabilityTheory InformationTheory Set Finset Filter
open scoped ENNReal NNReal unitInterval Topology BigOperators

noncomputable section

/-! ### Kravchuk Polynomials and `PaperLib` Bridge -/

/-- The `m`-th Kravchuk polynomial `K_m(x, p, t)` with parameter `p` and degree `t`. -/
def kravchuk (m x : ℕ) (p : ℝ) (t : ℕ) : ℝ :=
  ∑ v ∈ Finset.range (m + 1),
    (-1 : ℝ) ^ (m - v) * ((t - x).choose (m - v) : ℝ) * (x.choose v : ℝ) *
      p ^ (m - v) * (1 - p) ^ v

/-- Unfolding lemma for `kravchuk`. -/
theorem kravchuk_def (m x : ℕ) (p : ℝ) (t : ℕ) :
    kravchuk m x p t = ∑ v ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ (m - v) * ((t - x).choose (m - v) : ℝ) * (x.choose v : ℝ) *
        p ^ (m - v) * (1 - p) ^ v := rfl

/-- Evaluation formula for `kravchuk`. -/
theorem kravchuk_apply (m x : ℕ) (p : ℝ) (t : ℕ) :
    kravchuk m x p t = ∑ v ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ (m - v) * ((t - x).choose (m - v) : ℝ) * (x.choose v : ℝ) *
        p ^ (m - v) * (1 - p) ^ v := rfl

/-- Bridge between `kravchuk` and `Krawtchouk.coeff (-1) (1 - p) p`. -/
theorem kravchuk_eq_coeff (m x : ℕ) (p : ℝ) (t : ℕ) :
    kravchuk m x p t = Krawtchouk.coeff (-1 : ℝ) (1 - p) p m x t := by
  rw [kravchuk_def, Krawtchouk.coeff_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hvm : v ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
  have hsign : (-1 : ℝ) ^ (m - v) = (-1 : ℝ) ^ m * (-1 : ℝ) ^ v := by
    calc (-1 : ℝ) ^ (m - v)
        = (-1 : ℝ) ^ (m - v) * ((-1 : ℝ) * (-1 : ℝ)) ^ v := by norm_num
      _ = ((-1 : ℝ) ^ (m - v) * (-1 : ℝ) ^ v) * (-1 : ℝ) ^ v := by rw [mul_pow]; ring
      _ = (-1 : ℝ) ^ m * (-1 : ℝ) ^ v := by rw [← pow_add, Nat.sub_add_cancel hvm]
  rw [hsign]; ring

/-- Degree-zero Kravchuk polynomial `K_0(x, p, t) = 1`. -/
@[simp]
theorem kravchuk_zero (x : ℕ) (p : ℝ) (t : ℕ) : kravchuk 0 x p t = 1 := by
  simp [kravchuk_eq_coeff]

/-- Degree-one Kravchuk polynomial `K_1(x, p, t) = x - t * p` for `x ≤ t`. -/
theorem kravchuk_one {x t : ℕ} (hx : x ≤ t) (p : ℝ) :
    kravchuk 1 x p t = (x : ℝ) - (t : ℝ) * p := by
  rw [kravchuk_eq_coeff, Krawtchouk.coeff_one_of_add_eq_one (-1 : ℝ) hx (by ring)]
  ring

private lemma choose_two_cast (n : ℕ) :
    (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hnat : ∀ k : ℕ, 2 * k.choose 2 = k * (k - 1) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rcases k with _ | k
      · simp
      · rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
        simp only [Nat.add_sub_cancel]; ring
  have hr : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat n
  rcases n with _ | n
  · simp
  · simp only [Nat.succ_sub_succ_eq_sub, tsub_zero, Nat.cast_add, Nat.cast_one] at hr ⊢
    linarith

/-- Degree-two Kravchuk polynomial `K_2(x, p, t)` for `x ≤ t`. -/
theorem kravchuk_two {x t : ℕ} (hx : x ≤ t) (p : ℝ) :
    kravchuk 2 x p t =
      (((x : ℝ) - (t : ℝ) * p) ^ 2 - (t : ℝ) * p ^ 2 - (x : ℝ) * (1 - 2 * p)) / 2 := by
  rw [kravchuk_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num only
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, pow_zero, pow_one,
    mul_one, one_mul]
  have htx : ((t - x : ℕ) : ℝ) = (t : ℝ) - (x : ℝ) := Nat.cast_sub hx
  rw [choose_two_cast (t - x), choose_two_cast x, htx]; ring

/-- Vanishing of `kravchuk m x p t` when `x ≤ t < m`. -/
theorem kravchuk_eq_zero_of_gt {m x t : ℕ} (hx : x ≤ t) (hm : t < m) (p : ℝ) :
    kravchuk m x p t = 0 := by
  rw [kravchuk_eq_coeff]; exact Krawtchouk.coeff_eq_zero_of_gt (-1 : ℝ) (1 - p) p hx hm

/-- Normalized `m`-th Kravchuk polynomial `K̃_m(x, p, t) = (t.choose m)⁻¹ * K_m(x, p, t)`. -/
def normKrawtchouk (m x : ℕ) (p : ℝ) (t : ℕ) : ℝ :=
  (t.choose m : ℝ)⁻¹ * kravchuk m x p t

/-- Unfolding lemma for `normKrawtchouk`. -/
theorem normKrawtchouk_def (m x : ℕ) (p : ℝ) (t : ℕ) :
    normKrawtchouk m x p t = (t.choose m : ℝ)⁻¹ * kravchuk m x p t := rfl

/-- Evaluation formula for `normKrawtchouk`. -/
theorem normKrawtchouk_apply (m x : ℕ) (p : ℝ) (t : ℕ) :
    normKrawtchouk m x p t = (t.choose m : ℝ)⁻¹ * kravchuk m x p t := rfl

/-- Degree-zero normalized Kravchuk polynomial `K̃_0(x, p, t) = 1`. -/
@[simp]
theorem normKrawtchouk_zero (x : ℕ) (p : ℝ) (t : ℕ) : normKrawtchouk 0 x p t = 1 := by
  simp [normKrawtchouk_def]

/-- Degree-one normalized Kravchuk polynomial `K̃_1(x, p, t) = x / t - p` for `1 ≤ t` and
`x ≤ t`. -/
theorem normKrawtchouk_one {x t : ℕ} (ht : 1 ≤ t) (hx : x ≤ t) (p : ℝ) :
    normKrawtchouk 1 x p t = (x : ℝ) / (t : ℝ) - p := by
  have ht0 : (t : ℝ) ≠ 0 := by have : 0 < t := ht; positivity
  rw [normKrawtchouk_def, Nat.choose_one_right, kravchuk_one hx p]; field_simp [ht0]

/-- Degree-two normalized Kravchuk polynomial `K̃_2(x, p, t)` in terms of `x - t * p`, for
`2 ≤ t` and `x ≤ t`. -/
theorem normKrawtchouk_two {x t : ℕ} (ht : 2 ≤ t) (hx : x ≤ t) (p : ℝ) :
    normKrawtchouk 2 x p t =
      (((x : ℝ) - (t : ℝ) * p) ^ 2 - (t : ℝ) * p ^ 2 - (x : ℝ) * (1 - 2 * p)) /
        ((t : ℝ) * ((t : ℝ) - 1)) := by
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht0 : (t : ℝ) ≠ 0 := by linarith
  have ht1 : (t : ℝ) - 1 ≠ 0 := by linarith
  rw [normKrawtchouk_def, choose_two_cast t, kravchuk_two hx p, ← div_div]; field_simp [ht0, ht1]

/-- Debiased chi-squared identity for `K̃_2(x, p, t)` when `2 ≤ t` and `x ≤ t`. -/
theorem normKrawtchouk_two_eq {x t : ℕ} (ht : 2 ≤ t) (hx : x ≤ t) (p : ℝ) :
    normKrawtchouk 2 x p t =
      ((x : ℝ) / (t : ℝ) - p) ^ 2 - muVal ((x : ℝ) / (t : ℝ)) / ((t : ℝ) - 1) := by
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht0 : (t : ℝ) ≠ 0 := by linarith
  have ht1 : (t : ℝ) - 1 ≠ 0 := by linarith
  rw [normKrawtchouk_two ht hx p, muVal_apply, ← div_div]; field_simp [ht0, ht1]; ring

/-- Vanishing of `normKrawtchouk m x p t` when `t < m`. -/
theorem normKrawtchouk_eq_zero_of_gt {m x t : ℕ} (hm : t < m) (p : ℝ) :
    normKrawtchouk m x p t = 0 := by
  simp [normKrawtchouk_def, Nat.choose_eq_zero_of_lt hm]

/-! ### Generating Series and Local Bernstein Expansions -/

/-- Generating series of Kravchuk polynomials: for `x ≤ t`, the weighted sum
`∑ j ∈ Finset.range (t + 1), kravchuk j x p t * w ^ j` equals
`(1 + (1 - p) * w) ^ x * (1 - p * w) ^ (t - x)`. -/
theorem kravchuk_generating_series {x t : ℕ} (hx : x ≤ t) (p w : ℝ) :
    ∑ j ∈ Finset.range (t + 1), kravchuk j x p t * w ^ j =
      (1 + (1 - p) * w) ^ x * (1 - p * w) ^ (t - x) := by
  have h := Krawtchouk.genFun_eq_sum (-1 : ℝ) (1 - p) p w hx
  rw [Krawtchouk.genFun_def, show 1 + (-1 : ℝ) * p * w = 1 - p * w by ring,
    show 1 - (-1 : ℝ) * (1 - p) * w = 1 + (1 - p) * w by ring,
    mul_comm ((1 - p * w) ^ (t - x))] at h
  rw [h]; exact Finset.sum_congr rfl fun j _ ↦ by rw [kravchuk_eq_coeff, mul_comm]

/-- Positivity of `bernsteinBasis t j p` when `j ≤ t` and `p ∈ (0, 1)`. -/
theorem bernsteinBasis_pos {t j : ℕ} (hj : j ≤ t) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < bernsteinBasis t j p := by
  rw [bernsteinBasis_apply]
  have hch : (0 : ℝ) < (t.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  positivity

/-- Local ratio expansion of the Bernstein basis polynomial in terms of Kravchuk polynomials, for
`j ≤ t` and `p ∈ (0, 1)`. -/
theorem bernsteinBasis_div_eq_sum_kravchuk {t j : ℕ} (hj : j ≤ t) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (u : ℝ) :
    bernsteinBasis t j (u + p) / bernsteinBasis t j p =
        (u / p + 1) ^ j * (1 - u / (1 - p)) ^ (t - j) ∧
      bernsteinBasis t j (u + p) / bernsteinBasis t j p =
        ∑ m ∈ Finset.range (t + 1),
          kravchuk m j p t * (u ^ m / (p ^ m * (1 - p) ^ m)) := by
  have hch : (t.choose j : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hj)).ne'
  have hp_ne : p ≠ 0 := hp0.ne'
  have h1p_ne : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  have h1 : bernsteinBasis t j (u + p) / bernsteinBasis t j p =
      (u / p + 1) ^ j * (1 - u / (1 - p)) ^ (t - j) := by
    rw [bernsteinBasis_apply, bernsteinBasis_apply]
    have ha : (u + p) / p = u / p + 1 := by field_simp [hp_ne]
    have hb : (1 - (u + p)) / (1 - p) = 1 - u / (1 - p) := by field_simp [h1p_ne]; ring
    rw [← ha, ← hb, div_pow, div_pow]; field_simp [hch, hp_ne, h1p_ne]
  refine ⟨h1, ?_⟩
  rw [h1]
  have hgen := kravchuk_generating_series hj p (u / (p * (1 - p)))
  have hw1 : 1 + (1 - p) * (u / (p * (1 - p))) = u / p + 1 := by field_simp [hp_ne, h1p_ne]; ring
  have hw2 : 1 - p * (u / (p * (1 - p))) = 1 - u / (1 - p) := by field_simp [hp_ne, h1p_ne]
  rw [hw1, hw2] at hgen
  rw [← hgen]; exact Finset.sum_congr rfl fun m _ ↦ by rw [div_pow, mul_pow]

/-- Centered Taylor-type expansion of `bernsteinBasis t j u` around `p ∈ (0, 1)` for `j ≤ t`. -/
theorem bernsteinBasis_local_expansion {t j : ℕ} (hj : j ≤ t) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (u : ℝ) :
    bernsteinBasis t j u = bernsteinBasis t j p *
      ∑ m ∈ Finset.range (t + 1), kravchuk m j p t * ((u - p) ^ m / muVal p ^ m) := by
  have hbpos : bernsteinBasis t j p ≠ 0 := (bernsteinBasis_pos hj hp0 hp1).ne'
  have h := (bernsteinBasis_div_eq_sum_kravchuk hj hp0 hp1 (u - p)).2
  rw [show u - p + p = u by ring] at h
  simp_rw [muVal_apply, mul_pow]; rw [← h]; field_simp [hbpos]

private lemma iteratedDeriv_sum_sub_pow (t : ℕ) (p : ℝ) (c : ℕ → ℝ) (k : ℕ) :
    iteratedDeriv k (fun u : ℝ ↦ ∑ m ∈ Finset.range (t + 1), c m * (u - p) ^ m) =
      fun u : ℝ ↦ ∑ m ∈ Finset.range (t + 1),
        c m * (if k ≤ m then (m.descFactorial k : ℝ) * (u - p) ^ (m - k) else 0) := by
  induction k with
  | zero => ext u; simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    ext u
    let f : ℕ → ℝ → ℝ := fun m y ↦
      c m * (if k ≤ m then (m.descFactorial k : ℝ) * (y - p) ^ (m - k) else 0)
    have hdiff : ∀ m ∈ Finset.range (t + 1), DifferentiableAt ℝ (f m) u := fun m _ ↦ by
      by_cases hkm : k ≤ m <;> simp only [f, hkm, ↓reduceIte, mul_zero]
      · exact (((differentiableAt_id.sub_const p).pow (m - k)).const_mul _).const_mul _
      · exact differentiableAt_const 0
    have hfun : (fun y : ℝ ↦ ∑ m ∈ Finset.range (t + 1), f m y) =
        ∑ m ∈ Finset.range (t + 1), f m := by ext y; simp
    rw [hfun, deriv_sum hdiff]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hkm : k + 1 ≤ m
    · have hkm' : k ≤ m := Nat.le_of_succ_le hkm
      have heq : f m = fun y : ℝ ↦ c m * ((m.descFactorial k : ℝ) * (y - p) ^ (m - k)) := by
        ext y; simp [f, hkm']
      have hd : HasDerivAt (f m)
          (c m * ((m.descFactorial k : ℝ) * (((m - k : ℕ) : ℝ) * (u - p) ^ (m - k - 1)))) u := by
        rw [heq]
        have hp := ((hasDerivAt_id u).sub_const p).pow (m - k)
        simp only [mul_one] at hp
        exact (hp.const_mul _).const_mul _
      rw [hd.deriv]
      simp only [hkm, ↓reduceIte]
      have hdesc : (m.descFactorial (k + 1) : ℝ) =
          ((m - k : ℕ) : ℝ) * (m.descFactorial k : ℝ) := by
        exact_mod_cast Nat.descFactorial_succ m k
      rw [hdesc, show m - k - 1 = m - (k + 1) by omega]; ring
    · simp only [hkm, ↓reduceIte, mul_zero]
      by_cases hkm' : k ≤ m
      · have hmk : m - k = 0 := by omega
        rw [show f m = fun _ : ℝ ↦ c m * (m.descFactorial k : ℝ) by ext y; simp [f, hkm', hmk],
          deriv_const']
      · rw [show f m = fun _ : ℝ ↦ 0 by ext y; simp [f, hkm'], deriv_const']

/-- `l`-th derivative of `bernsteinBasis t j` at `p ∈ (0, 1)` for `j, l ≤ t`. -/
theorem iteratedDeriv_bernsteinBasis {t j l : ℕ} (hj : j ≤ t) (hl : l ≤ t) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    iteratedDeriv l (bernsteinBasis t j) p =
      bernsteinBasis t j p * (kravchuk l j p t / muVal p ^ l) * (l.factorial : ℝ) := by
  let c : ℕ → ℝ := fun m ↦ bernsteinBasis t j p * (kravchuk m j p t / muVal p ^ m)
  have hfun : bernsteinBasis t j =
      fun u : ℝ ↦ ∑ m ∈ Finset.range (t + 1), c m * (u - p) ^ m := by
    ext u; rw [bernsteinBasis_local_expansion hj hp0 hp1 u, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by simp only [c]; ring
  conv_lhs => rw [hfun, iteratedDeriv_sum_sub_pow t p c l]
  dsimp only
  rw [Finset.sum_eq_single l]
  · simp only [le_refl, ↓reduceIte, Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self, c]
  · intro m _ hml
    by_cases hlm : l ≤ m
    · simp [hlm, zero_pow (show m - l ≠ 0 by omega)]
    · simp [hlm]
  · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hl)) hmem

/-! ### Orthogonality and Unbiased Moment Estimation -/

/-- Unnormalized discrete orthogonality sum for Kravchuk polynomials under binomial weights. -/
theorem kravchuk_orthogonality_unnorm (n m : ℕ) (p : ℝ) (t : ℕ) :
    ∑ x ∈ Finset.Iic t, bernsteinBasis t x p * kravchuk n x p t * kravchuk m x p t =
      if n = m ∧ n ≤ t then (t.choose n : ℝ) * muVal p ^ n else 0 := by
  by_cases hnt : n ≤ t
  · by_cases hmt : m ≤ t
    · have hif : (n = m ∧ n ≤ t) ↔ n = m := by simp [hnt]
      simp only [hif]
      let i : Fin (t + 1) := ⟨n, Nat.lt_succ_of_le hnt⟩
      let k : Fin (t + 1) := ⟨m, Nat.lt_succ_of_le hmt⟩
      have horth := Krawtchouk.binomialInner_coeff (-1 : ℝ) (p := 1 - p) (q := p)
        (N := t) i k (by ring)
      rw [Krawtchouk.binomialInner_def, Krawtchouk.binomialExpectation_def,
        Krawtchouk.bernoulliVar_eq, show (-1 : ℝ) ^ 2 * (1 - p) * p = muVal p by
          rw [muVal_apply]; ring] at horth
      have hsum : (∑ x ∈ Finset.Iic t,
          bernsteinBasis t x p * kravchuk n x p t * kravchuk m x p t) =
          ∑ j : Fin (t + 1), (t.choose (j : ℕ) : ℝ) *
            (Krawtchouk.coeff (-1 : ℝ) (1 - p) p n (j : ℕ) t *
              Krawtchouk.coeff (-1 : ℝ) (1 - p) p m (j : ℕ) t) *
            (1 - p) ^ (t - (j : ℕ)) * p ^ (j : ℕ) := by
        rw [← Nat.range_succ_eq_Iic, ← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [bernsteinBasis_apply, kravchuk_eq_coeff, kravchuk_eq_coeff]; ring
      rw [hsum]; change _ = if n = m then (t.choose n : ℝ) * muVal p ^ n else 0; rw [horth]
      by_cases hnm : n = m
      · have hik : i = k := Fin.ext hnm
        simp [hnm, hik, i]
      · simp [hnm, show i ≠ k from fun h ↦ hnm (congrArg Fin.val h)]
    · have hgt : t < m := Nat.lt_of_not_le hmt
      simp only [show ¬ (n = m ∧ n ≤ t) from fun h ↦ hmt (h.1 ▸ h.2), ↓reduceIte]
      exact Finset.sum_eq_zero fun x hx ↦ by
        rw [kravchuk_eq_zero_of_gt (Finset.mem_Iic.mp hx) hgt p, mul_zero]
  · have hgt : t < n := Nat.lt_of_not_le hnt
    simp only [show ¬ (n = m ∧ n ≤ t) from fun h ↦ hnt h.2, ↓reduceIte]
    exact Finset.sum_eq_zero fun x hx ↦ by
      rw [kravchuk_eq_zero_of_gt (Finset.mem_Iic.mp hx) hgt p, mul_zero, zero_mul]

/-- Normalized discrete orthogonality sum for `normKrawtchouk` under binomial weights. -/
theorem kravchuk_orthogonality_sum (n m : ℕ) (p : ℝ) (t : ℕ) :
    ∑ x ∈ Finset.Iic t,
        bernsteinBasis t x p * normKrawtchouk n x p t * normKrawtchouk m x p t =
      if n = m ∧ n ≤ t then (t.choose n : ℝ)⁻¹ * muVal p ^ n else 0 := by
  have hfactor : (∑ x ∈ Finset.Iic t,
        bernsteinBasis t x p * normKrawtchouk n x p t * normKrawtchouk m x p t) =
      (t.choose n : ℝ)⁻¹ * (t.choose m : ℝ)⁻¹ *
        ∑ x ∈ Finset.Iic t, bernsteinBasis t x p * kravchuk n x p t * kravchuk m x p t := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by
      rw [normKrawtchouk_def, normKrawtchouk_def]; ring
  rw [hfactor, kravchuk_orthogonality_unnorm]
  by_cases h : n = m ∧ n ≤ t
  · rcases h with ⟨rfl, hnt⟩
    have hch : (t.choose n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hnt)).ne'
    simp only [hnt, and_self, ↓reduceIte]; field_simp [hch]
  · simp [h]

/-- Binomial-distribution orthogonality for `normKrawtchouk`:
`E_{X ~ Bin(t, p)}[K̃_n(X, p, t) * K̃_m(X, p, t)] = (t.choose n)⁻¹ * μ_p ^ n` when `n = m ≤ t`,
and `0` otherwise. -/
theorem kravchuk_orthogonality (n m : ℕ) (p : unitInterval) (t : ℕ) :
    ∫ x, normKrawtchouk n x (p : ℝ) t * normKrawtchouk m x (p : ℝ) t
        ∂(ProbabilityTheory.binomial t p) =
      if n = m ∧ n ≤ t then (t.choose n : ℝ)⁻¹ * muVal (p : ℝ) ^ n else 0 := by
  rw [ProbabilityTheory.integral_binomial]
  have hsum : (∑ x ∈ Finset.Iic t,
      ((t.choose x : ℝ) * (p : ℝ) ^ x * (1 - p) ^ (t - x)) •
        (normKrawtchouk n x (p : ℝ) t * normKrawtchouk m x (p : ℝ) t)) =
      ∑ x ∈ Finset.Iic t, bernsteinBasis t x (p : ℝ) *
        normKrawtchouk n x (p : ℝ) t * normKrawtchouk m x (p : ℝ) t :=
    Finset.sum_congr rfl fun x _ ↦ by rw [smul_eq_mul, bernsteinBasis_apply]; ring
  rw [hsum, kravchuk_orthogonality_sum]

private lemma sum_bernsteinBasis_mul_kravchuk {m t : ℕ} (hm : m ≤ t) (p q : ℝ) :
    ∑ x ∈ Finset.Iic t, bernsteinBasis t x q * kravchuk m x p t =
      (t.choose m : ℝ) * (q - p) ^ m := by
  have hpoly : (∑ r : Fin (t + 1), (Polynomial.X : Polynomial ℝ) ^ (r : ℕ) *
      Polynomial.C (∑ x ∈ Finset.Iic t, bernsteinBasis t x q * kravchuk (r : ℕ) x p t)) =
      ∑ r : Fin (t + 1), (Polynomial.X : Polynomial ℝ) ^ (r : ℕ) *
        Polynomial.C ((t.choose (r : ℕ) : ℝ) * (q - p) ^ (r : ℕ)) := by
    let W := (Polynomial.X : Polynomial ℝ)
    have hL : (∑ r : Fin (t + 1), W ^ (r : ℕ) *
        Polynomial.C (∑ x ∈ Finset.Iic t, bernsteinBasis t x q * kravchuk (r : ℕ) x p t)) =
        ∑ x ∈ Finset.Iic t, Polynomial.C (bernsteinBasis t x q) *
          ((1 + Polynomial.C (1 - p) * W) ^ x * (1 - Polynomial.C p * W) ^ (t - x)) := by
      simp_rw [map_sum, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hgen := Krawtchouk.genFun_eq_sum (-1 : Polynomial ℝ)
        (Polynomial.C (1 - p)) (Polynomial.C p) W (Finset.mem_Iic.mp hx)
      rw [Krawtchouk.genFun_def,
        show 1 + (-1 : Polynomial ℝ) * Polynomial.C p * W = 1 - Polynomial.C p * W by ring,
        show 1 - (-1 : Polynomial ℝ) * Polynomial.C (1 - p) * W =
          1 + Polynomial.C (1 - p) * W by ring,
        mul_comm ((1 - Polynomial.C p * W) ^ (t - x)), ← Fin.sum_univ_eq_sum_range] at hgen
      rw [hgen, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hcr : Polynomial.C (kravchuk (r : ℕ) x p t) =
          Krawtchouk.coeff (-1 : Polynomial ℝ) (Polynomial.C (1 - p)) (Polynomial.C p)
            (r : ℕ) x t := by
        rw [kravchuk_eq_coeff]
        simpa using Krawtchouk.map_coeff (Polynomial.C : ℝ →+* Polynomial ℝ)
          (-1 : ℝ) (1 - p) p (r : ℕ) x t
      rw [← hcr, map_mul]; ring
    have hR : (∑ x ∈ Finset.Iic t, Polynomial.C (bernsteinBasis t x q) *
        ((1 + Polynomial.C (1 - p) * W) ^ x * (1 - Polynomial.C p * W) ^ (t - x))) =
        (Polynomial.C q * (1 + Polynomial.C (1 - p) * W) +
          Polynomial.C (1 - q) * (1 - Polynomial.C p * W)) ^ t := by
      rw [add_pow, ← Nat.range_succ_eq_Iic]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [bernsteinBasis_apply, mul_pow, mul_pow]; simp only [map_mul, map_pow, map_natCast]; ring
    have hbase : Polynomial.C q * (1 + Polynomial.C (1 - p) * W) +
        Polynomial.C (1 - q) * (1 - Polynomial.C p * W) = 1 + Polynomial.C (q - p) * W := by
      simp only [map_sub, map_one]; ring
    rw [hL, hR, hbase, add_comm 1 (Polynomial.C (q - p) * W), add_pow,
      ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun r _ ↦ by
      simp only [one_pow, mul_one, mul_pow, map_mul, map_pow, map_natCast]; ring
  exact Krawtchouk.eq_of_sum_X_pow_mul_C_eq _ _ hpoly ⟨m, Nat.lt_succ_of_le hm⟩

/-- Unbiasedness sum for `normKrawtchouk` under binomial weights. -/
theorem kravchuk_unbiased_sum {m t : ℕ} (hm : m ≤ t) (p q : ℝ) :
    ∑ x ∈ Finset.Iic t, bernsteinBasis t x q * normKrawtchouk m x p t =
      (-1 : ℝ) ^ m * (p - q) ^ m := by
  have hch : (t.choose m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hm)).ne'
  have hfac : (∑ x ∈ Finset.Iic t, bernsteinBasis t x q * normKrawtchouk m x p t) =
      (t.choose m : ℝ)⁻¹ * ∑ x ∈ Finset.Iic t, bernsteinBasis t x q * kravchuk m x p t := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by rw [normKrawtchouk_def]; ring
  rw [hfac, sum_bernsteinBasis_mul_kravchuk hm p q,
    show (-1 : ℝ) ^ m * (p - q) ^ m = (q - p) ^ m by rw [← mul_pow]; congr 1; ring]
  field_simp [hch]

/-- Unbiasedness of `normKrawtchouk m x p t` under `Bin(t, q)` for `m ≤ t`. -/
theorem kravchuk_unbiased {m t : ℕ} (hm : m ≤ t) (q : unitInterval) (p : ℝ) :
    ∫ x, normKrawtchouk m x p t ∂(ProbabilityTheory.binomial t q) =
      (-1 : ℝ) ^ m * (p - (q : ℝ)) ^ m := by
  rw [ProbabilityTheory.integral_binomial]
  have hsum : (∑ x ∈ Finset.Iic t,
      ((t.choose x : ℝ) * (q : ℝ) ^ x * (1 - q) ^ (t - x)) • normKrawtchouk m x p t) =
      ∑ x ∈ Finset.Iic t, bernsteinBasis t x (q : ℝ) * normKrawtchouk m x p t :=
    Finset.sum_congr rfl fun x _ ↦ by rw [smul_eq_mul, bernsteinBasis_apply]
  rw [hsum, kravchuk_unbiased_sum hm p (q : ℝ)]

/-- Difference form of `kravchuk_unbiased`:
`E_{X ~ Bin(t, q)}[K̃_m(X, p, t)] = (q - p) ^ m` for `m ≤ t`. -/
theorem kravchuk_unbiased_sub {m t : ℕ} (hm : m ≤ t) (q : unitInterval) (p : ℝ) :
    ∫ x, normKrawtchouk m x p t ∂(ProbabilityTheory.binomial t q) = ((q : ℝ) - p) ^ m := by
  rw [kravchuk_unbiased hm q p, ← mul_pow]; congr 1; ring

/-- Mixture unbiasedness of `normKrawtchouk` under `marginalMeasure t π` for `m ≤ t`:
`E_{X ~ P_π}[K̃_m(X, p, t)] = centeredMoment π p m`. -/
theorem kravchuk_unbiased_marginal {m t : ℕ} (hm : m ≤ t) (π : MixingDist) (p : ℝ) :
    ∫ x, normKrawtchouk m x p t ∂(marginalMeasure t π) = centeredMoment π p m := by
  rw [integral_marginalMeasure_eq_integral_binomial]
  simp_rw [kravchuk_unbiased_sub hm _ p, centeredMoment_def]

/-! ### Moment Distance, Total Variation, and $\chi^2$ Moment Bounds -/

/-- Weighted squared centered-moment distance `M_p(π₁, π₀)` between mixing distributions. -/
def momentDist (t : ℕ) (p : ℝ) (π₁ π₀ : MixingDist) : ℝ :=
  ∑ m ∈ Finset.Icc 1 t,
    (t.choose m : ℝ) * (centeredMoment π₁ p m - centeredMoment π₀ p m) ^ 2 / muVal p ^ m

/-- Unfolding lemma for `momentDist`. -/
theorem momentDist_def (t : ℕ) (p : ℝ) (π₁ π₀ : MixingDist) :
    momentDist t p π₁ π₀ = ∑ m ∈ Finset.Icc 1 t,
      (t.choose m : ℝ) * (centeredMoment π₁ p m - centeredMoment π₀ p m) ^ 2 / muVal p ^ m := rfl

/-- Evaluation formula for `momentDist`. -/
theorem momentDist_apply (t : ℕ) (p : ℝ) (π₁ π₀ : MixingDist) :
    momentDist t p π₁ π₀ = ∑ m ∈ Finset.Icc 1 t,
      (t.choose m : ℝ) * (centeredMoment π₁ p m - centeredMoment π₀ p m) ^ 2 / muVal p ^ m := rfl

/-- Nonnegativity of `momentDist` when `p ∈ [0, 1]`. -/
theorem momentDist_nonneg (t : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (π₁ π₀ : MixingDist) : 0 ≤ momentDist t p π₁ π₀ :=
  Finset.sum_nonneg fun m _ ↦
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (pow_nonneg (muVal_nonneg hp0 hp1) m)

/-- Self-distance `momentDist t p π π = 0`. -/
@[simp]
theorem momentDist_self (t : ℕ) (p : ℝ) (π : MixingDist) : momentDist t p π π = 0 := by
  simp [momentDist_def]

/-- Symmetry `momentDist t p π₁ π₀ = momentDist t p π₀ π₁`. -/
theorem momentDist_comm (t : ℕ) (p : ℝ) (π₁ π₀ : MixingDist) :
    momentDist t p π₁ π₀ = momentDist t p π₀ π₁ :=
  Finset.sum_congr rfl fun m _ ↦ by rw [sub_sq_comm]

/-- Expansion of `centeredMoment π p m` as a linear combination of `unitMoment π k` for
`k ≤ m`. -/
theorem centeredMoment_eq_sum_unitMoment (π : MixingDist) (p : ℝ) (m : ℕ) :
    centeredMoment π p m = ∑ k ∈ Finset.range (m + 1),
      (m.choose k : ℝ) * (-p) ^ (m - k) * unitMoment π k := by
  have hpt (u : unitInterval) : ((u : ℝ) - p) ^ m =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (-p) ^ (m - k) * (u : ℝ) ^ k := by
    rw [show (u : ℝ) - p = (u : ℝ) + (-p) by ring, add_pow]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [centeredMoment_def]; simp_rw [hpt]; rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul, unitMoment_def]
  · exact fun k _ ↦ (integrable_continuous_mixing π (continuous_subtype_val.pow k)).const_mul _

/-- If two mixing distributions share their first `t` uncentered moments, then
`momentDist t p π₁ π₀ = 0`. -/
theorem momentDist_eq_zero_of_unitMoment_eq (t : ℕ) (p : ℝ) {π₁ π₀ : MixingDist}
    (hm : ∀ l ≤ t, unitMoment π₁ l = unitMoment π₀ l) :
    momentDist t p π₁ π₀ = 0 := by
  rw [momentDist_def]
  refine Finset.sum_eq_zero fun m hmem ↦ ?_
  have hmt : m ≤ t := (Finset.mem_Icc.mp hmem).2
  have hcm : centeredMoment π₁ p m = centeredMoment π₀ p m := by
    rw [centeredMoment_eq_sum_unitMoment, centeredMoment_eq_sum_unitMoment]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [hm k ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hmt)]
  simp [hcm]

/-- Kravchuk expansion of the expected fingerprint difference `b_{j,t}(π₁) - b_{j,t}(π₀)` for
`j ≤ t` and `p ∈ (0, 1)`. -/
theorem expectedFingerprint_sub_eq_sum_kravchuk {t j : ℕ} (hj : j ≤ t) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (π₁ π₀ : MixingDist) :
    expectedFingerprint t π₁ j - expectedFingerprint t π₀ j =
      bernsteinBasis t j p * ∑ m ∈ Finset.Icc 1 t,
        kravchuk m j p t * ((centeredMoment π₁ p m - centeredMoment π₀ p m) / muVal p ^ m) := by
  have hexp (π : MixingDist) : expectedFingerprint t π j = bernsteinBasis t j p *
      ∑ m ∈ Finset.range (t + 1), kravchuk m j p t * (centeredMoment π p m / muVal p ^ m) := by
    rw [expectedFingerprint_def]
    have hpt (u : unitInterval) : bernsteinBasis t j (u : ℝ) = ∑ m ∈ Finset.range (t + 1),
        (bernsteinBasis t j p * kravchuk m j p t / muVal p ^ m) * ((u : ℝ) - p) ^ m := by
      rw [bernsteinBasis_local_expansion hj hp0 hp1 (u : ℝ), Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    simp_rw [hpt]; rw [integral_finsetSum, Finset.mul_sum]
    · exact Finset.sum_congr rfl fun m _ ↦ by rw [integral_const_mul, centeredMoment_def]; ring
    · exact fun m _ ↦ (integrable_continuous_mixing π
        ((continuous_subtype_val.sub continuous_const).pow m)).const_mul _
  rw [hexp π₁, hexp π₀, ← mul_sub]
  congr 1
  have hico : Finset.Ico 1 (t + 1) = Finset.Icc 1 t := by ext; simp
  have hsplit (π : MixingDist) : (∑ m ∈ Finset.range (t + 1),
        kravchuk m j p t * (centeredMoment π p m / muVal p ^ m)) =
      1 + ∑ m ∈ Finset.Icc 1 t, kravchuk m j p t * (centeredMoment π p m / muVal p ^ m) := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos t), hico]; simp
  rw [hsplit π₁, hsplit π₀]
  have hsub : (1 + ∑ m ∈ Finset.Icc 1 t,
        kravchuk m j p t * (centeredMoment π₁ p m / muVal p ^ m)) -
      (1 + ∑ m ∈ Finset.Icc 1 t,
        kravchuk m j p t * (centeredMoment π₀ p m / muVal p ^ m)) =
      ∑ m ∈ Finset.Icc 1 t, (kravchuk m j p t * (centeredMoment π₁ p m / muVal p ^ m) -
        kravchuk m j p t * (centeredMoment π₀ p m / muVal p ^ m)) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hsub]; exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Parseval identity connecting the squared Kravchuk expansion to `momentDist`. -/
theorem sum_bernsteinBasis_mul_sq_kravchuk_eq_momentDist {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (t : ℕ) (π₁ π₀ : MixingDist) :
    ∑ j ∈ Finset.Iic t, bernsteinBasis t j p *
        (∑ m ∈ Finset.Icc 1 t,
          kravchuk m j p t * ((centeredMoment π₁ p m - centeredMoment π₀ p m) / muVal p ^ m)) ^ 2 =
      momentDist t p π₁ π₀ := by
  let a : ℕ → ℝ := fun m ↦ (centeredMoment π₁ p m - centeredMoment π₀ p m) / muVal p ^ m
  change ∑ j ∈ Finset.Iic t, bernsteinBasis t j p *
      (∑ m ∈ Finset.Icc 1 t, kravchuk m j p t * a m) ^ 2 = momentDist t p π₁ π₀
  have hsq (j : ℕ) : bernsteinBasis t j p * (∑ m ∈ Finset.Icc 1 t, kravchuk m j p t * a m) ^ 2 =
      ∑ m₁ ∈ Finset.Icc 1 t, ∑ m₂ ∈ Finset.Icc 1 t,
        (a m₁ * a m₂) * (bernsteinBasis t j p * kravchuk m₁ j p t * kravchuk m₂ j p t) := by
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m₁ _ ↦ by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun m₂ _ ↦ by ring
  simp_rw [hsq]; rw [Finset.sum_comm]
  have hswap : (∑ m₁ ∈ Finset.Icc 1 t, ∑ j ∈ Finset.Iic t, ∑ m₂ ∈ Finset.Icc 1 t,
        (a m₁ * a m₂) * (bernsteinBasis t j p * kravchuk m₁ j p t * kravchuk m₂ j p t)) =
      ∑ m₁ ∈ Finset.Icc 1 t, ∑ m₂ ∈ Finset.Icc 1 t, (a m₁ * a m₂) *
        ∑ j ∈ Finset.Iic t, bernsteinBasis t j p * kravchuk m₁ j p t * kravchuk m₂ j p t := by
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun m₂ _ ↦ by rw [← Finset.mul_sum]
  rw [hswap]; simp_rw [kravchuk_orthogonality_unnorm]; rw [momentDist_def]
  refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
  have hm₁t : m₁ ≤ t := (Finset.mem_Icc.mp hm₁).2
  rw [Finset.sum_eq_single m₁]
  · have hmu : muVal p ≠ 0 := (mul_pos hp0 (sub_pos.mpr hp1)).ne'
    simp only [hm₁t, and_self, ↓reduceIte, a]; field_simp [pow_ne_zero m₁ hmu]
  · intro m₂ _ hm₂; simp [show ¬ (m₁ = m₂ ∧ m₁ ≤ t) from fun h ↦ hm₂ h.1.symm]
  · exact fun hnot ↦ absurd hm₁ hnot

/-- Exact finite-sum expression for the total variation distance between binomial mixtures. -/
theorem probTvDist_marginalMeasure_eq_half_sum (t : ℕ) (π₁ π₀ : MixingDist) :
    probTvDist (marginalMeasure t π₁) (marginalMeasure t π₀) =
      (1 / 2 : ℝ) * ∑ j ∈ Finset.Iic t,
        |expectedFingerprint t π₁ j - expectedFingerprint t π₀ j| := by
  let clamp : ℕ → Fin (t + 1) := fun k ↦ ⟨min k t, Nat.lt_succ_of_le (min_le_right _ _)⟩
  let p₁ : Measure (Fin (t + 1)) := (marginalMeasure t π₁).map clamp
  let p₀ : Measure (Fin (t + 1)) := (marginalMeasure t π₀).map clamp
  have hp₁ : IsProbabilityMeasure p₁ :=
    (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete).aemeasurable).mpr inferInstance
  have hp₀ : IsProbabilityMeasure p₀ :=
    (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete).aemeasurable).mpr inferInstance
  have hback (π : MixingDist) : ((marginalMeasure t π).map clamp).map Fin.val =
      marginalMeasure t π := by
    rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    have hae : (Fin.val ∘ clamp) =ᵐ[marginalMeasure t π] id :=
      (ae_le_marginalMeasure t π).mono fun k hk ↦ by simp [clamp, min_eq_left hk]
    rw [Measure.map_congr hae, Measure.map_id]
  have htv : probTvDist (marginalMeasure t π₁) (marginalMeasure t π₀) = probTvDist p₁ p₀ :=
    le_antisymm
      (by calc probTvDist (marginalMeasure t π₁) (marginalMeasure t π₀)
            = probTvDist (p₁.map Fin.val) (p₀.map Fin.val) := by rw [hback π₁, hback π₀]
          _ ≤ probTvDist p₁ p₀ := probTvDist_map_le Measurable.of_discrete _ _)
      (probTvDist_map_le Measurable.of_discrete _ _)
  have hreal (π : MixingDist) (j : Fin (t + 1)) :
      ((marginalMeasure t π).map clamp).real {j} = expectedFingerprint t π (j : ℕ) := by
    have hm : clamp ⁻¹' ({j} : Set (Fin (t + 1))) =ᵐ[marginalMeasure t π]
        ({(j : ℕ)} : Set ℕ) := (ae_le_marginalMeasure t π).mono fun k hk ↦ by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, clamp, Fin.ext_iff, min_eq_left hk]
    rw [measureReal_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton j),
      measure_congr hm, ← measureReal_def, marginalMeasure_real_singleton]
  rw [htv, probTvDist_eq_half_sum_abs p₁ p₀]
  congr 1; rw [← Nat.range_succ_eq_Iic, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hreal π₁ j, hreal π₀ j]

/-- Two-sided total variation bound by `momentDist` (lower bound repaired with `√(momentDist)`
on the left-hand side). -/
theorem tvbound_ext {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (t : ℕ) (π₁ π₀ : MixingDist) :
    Real.sqrt (min (p ^ t) ((1 - p) ^ t)) * (Real.sqrt (momentDist t p π₁ π₀) / 2) ≤
        probTvDist (marginalMeasure t π₁) (marginalMeasure t π₀) ∧
      probTvDist (marginalMeasure t π₁) (marginalMeasure t π₀) ≤
        Real.sqrt (momentDist t p π₁ π₀) / 2 := by
  let S : ℕ → ℝ := fun j ↦ ∑ m ∈ Finset.Icc 1 t,
    kravchuk m j p t * ((centeredMoment π₁ p m - centeredMoment π₀ p m) / muVal p ^ m)
  have hsum_abs : (∑ j ∈ Finset.Iic t, |expectedFingerprint t π₁ j - expectedFingerprint t π₀ j|) =
      ∑ j ∈ Finset.Iic t, bernsteinBasis t j p * |S j| :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [expectedFingerprint_sub_eq_sum_kravchuk (Finset.mem_Iic.mp hj) hp0 hp1 π₁ π₀, abs_mul,
        abs_of_nonneg (bernsteinBasis_nonneg t j hp0.le hp1.le)]
  have hparseval : ∑ j ∈ Finset.Iic t, bernsteinBasis t j p * S j ^ 2 = momentDist t p π₁ π₀ :=
    sum_bernsteinBasis_mul_sq_kravchuk_eq_momentDist hp0 hp1 t π₁ π₀
  have htv_eq : probTvDist (marginalMeasure t π₁) (marginalMeasure t π₀) =
      (1 / 2 : ℝ) * ∑ j ∈ Finset.Iic t, bernsteinBasis t j p * |S j| := by
    rw [probTvDist_marginalMeasure_eq_half_sum, hsum_abs]
  have hnn : ∀ j ∈ Finset.Iic t, 0 ≤ bernsteinBasis t j p * |S j| := fun j _ ↦
    mul_nonneg (bernsteinBasis_nonneg t j hp0.le hp1.le) (abs_nonneg _)
  have hcs : (∑ j ∈ Finset.Iic t, bernsteinBasis t j p * |S j|) ^ 2 ≤ momentDist t p π₁ π₀ := by
    have hle := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Iic t)
      (fun j ↦ Real.sqrt (bernsteinBasis t j p))
      (fun j ↦ Real.sqrt (bernsteinBasis t j p) * |S j|)
    have h1 : (∑ j ∈ Finset.Iic t, Real.sqrt (bernsteinBasis t j p) *
        (Real.sqrt (bernsteinBasis t j p) * |S j|)) =
        ∑ j ∈ Finset.Iic t, bernsteinBasis t j p * |S j| := Finset.sum_congr rfl fun j _ ↦ by
      rw [← mul_assoc, Real.mul_self_sqrt (bernsteinBasis_nonneg t j hp0.le hp1.le)]
    have h2 : (∑ j ∈ Finset.Iic t, Real.sqrt (bernsteinBasis t j p) ^ 2) = 1 := by
      calc ∑ j ∈ Finset.Iic t, Real.sqrt (bernsteinBasis t j p) ^ 2
          = ∑ j ∈ Finset.Iic t, bernsteinBasis t j p := Finset.sum_congr rfl fun j _ ↦
              Real.sq_sqrt (bernsteinBasis_nonneg t j hp0.le hp1.le)
        _ = 1 := sum_bernsteinBasis_Iic t p
    have h3 : (∑ j ∈ Finset.Iic t, (Real.sqrt (bernsteinBasis t j p) * |S j|) ^ 2) =
        momentDist t p π₁ π₀ := by
      rw [← hparseval]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [mul_pow, Real.sq_sqrt (bernsteinBasis_nonneg t j hp0.le hp1.le), sq_abs]
    rw [h1, h2, h3, one_mul] at hle; exact hle
  have hub : probTvDist (marginalMeasure t π₁) (marginalMeasure t π₀) ≤
      Real.sqrt (momentDist t p π₁ π₀) / 2 := by
    have hsqrt : ∑ j ∈ Finset.Iic t, bernsteinBasis t j p * |S j| ≤
        Real.sqrt (momentDist t p π₁ π₀) := by
      rw [← Real.sqrt_sq (Finset.sum_nonneg hnn)]; exact Real.sqrt_le_sqrt hcs
    rw [htv_eq]; linarith
  have hsq_le : min (p ^ t) ((1 - p) ^ t) * momentDist t p π₁ π₀ ≤
      (∑ j ∈ Finset.Iic t, bernsteinBasis t j p * |S j|) ^ 2 := by
    calc min (p ^ t) ((1 - p) ^ t) * momentDist t p π₁ π₀
        = ∑ j ∈ Finset.Iic t, min (p ^ t) ((1 - p) ^ t) * (bernsteinBasis t j p * S j ^ 2) := by
            rw [← hparseval, Finset.mul_sum]
      _ ≤ ∑ j ∈ Finset.Iic t, bernsteinBasis t j p * (bernsteinBasis t j p * S j ^ 2) :=
            Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right
              (min_pow_le_bernsteinBasis (Finset.mem_Iic.mp hj) hp0.le hp1.le)
              (mul_nonneg (bernsteinBasis_nonneg t j hp0.le hp1.le) (sq_nonneg _))
      _ = ∑ j ∈ Finset.Iic t, (bernsteinBasis t j p * |S j|) ^ 2 :=
            Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, sq_abs]; ring
      _ ≤ (∑ j ∈ Finset.Iic t, bernsteinBasis t j p * |S j|) ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg hnn
  have hlb : Real.sqrt (min (p ^ t) ((1 - p) ^ t)) * (Real.sqrt (momentDist t p π₁ π₀) / 2) ≤
      probTvDist (marginalMeasure t π₁) (marginalMeasure t π₀) := by
    have hmmin : 0 ≤ min (p ^ t) ((1 - p) ^ t) :=
      le_min (pow_nonneg hp0.le t) (pow_nonneg (sub_nonneg.mpr hp1.le) t)
    have hsqrt : Real.sqrt (min (p ^ t) ((1 - p) ^ t)) * Real.sqrt (momentDist t p π₁ π₀) ≤
        ∑ j ∈ Finset.Iic t, bernsteinBasis t j p * |S j| := by
      rw [← Real.sqrt_mul hmmin, ← Real.sqrt_sq (Finset.sum_nonneg hnn)]
      exact Real.sqrt_le_sqrt hsq_le
    rw [htv_eq]; linarith
  exact ⟨hlb, hub⟩

/-- Upper bound on the marginal total variation distance in terms of `momentDist`. -/
theorem tvbound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (t : ℕ) (π₁ π₀ : MixingDist) :
    probTvDist (marginalMeasure t π₁) (marginalMeasure t π₀) ≤
      Real.sqrt (momentDist t p π₁ π₀) / 2 :=
  (tvbound_ext hp0 hp1 t π₁ π₀).2

private lemma marginalMeasure_compl_Iic_eq_zero (t : ℕ) (π : MixingDist) :
    marginalMeasure t π (Finset.Iic t : Set ℕ)ᶜ = 0 := by
  rw [show (Finset.Iic t : Set ℕ)ᶜ = {y : ℕ | ¬ (y ≤ t)} by ext y; simp, ← ae_iff]
  exact ae_le_marginalMeasure t π

private lemma chiSqDiv_marginalMeasure_eq_of_pos {t : ℕ} {p C : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hC : 0 < C) {π₀ : MixingDist} (hlb : ∀ j ∈ Finset.Iic t,
      C⁻¹ * bernsteinBasis t j p ≤ expectedFingerprint t π₀ j) (π₁ : MixingDist) :
    chiSqDiv (marginalMeasure t π₁) (marginalMeasure t π₀) ≠ ∞ ∧
      (chiSqDiv (marginalMeasure t π₁) (marginalMeasure t π₀)).toReal =
        ∑ j ∈ Finset.Iic t, (bernsteinBasis t j p * ∑ m ∈ Finset.Icc 1 t, kravchuk m j p t *
          ((centeredMoment π₁ p m - centeredMoment π₀ p m) / muVal p ^ m)) ^ 2 /
          expectedFingerprint t π₀ j := by
  have hac : ∀ j ∈ Finset.Iic t, marginalMeasure t π₀ {j} = 0 →
      marginalMeasure t π₁ {j} = 0 := fun j hj h0 ↦ by
    have hreal0 : (marginalMeasure t π₀).real {j} = 0 := by simp [Measure.real, h0]
    rw [marginalMeasure_real_singleton] at hreal0
    have hpos : 0 < C⁻¹ * bernsteinBasis t j p :=
      mul_pos (inv_pos.mpr hC) (bernsteinBasis_pos (Finset.mem_Iic.mp hj) hp0 hp1)
    linarith [hlb j hj]
  have hchi := chiSqDiv_eq_ofReal_sum_of_support
    (marginalMeasure_compl_Iic_eq_zero t π₁) (marginalMeasure_compl_Iic_eq_zero t π₀) hac
  refine ⟨by rw [hchi]; exact ENNReal.ofReal_ne_top, ?_⟩
  rw [hchi, ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦
    div_nonneg (sq_nonneg _) measureReal_nonneg)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp_rw [marginalMeasure_real_singleton]
  rw [expectedFingerprint_sub_eq_sum_kravchuk (Finset.mem_Iic.mp hj) hp0 hp1 π₁ π₀]

/-- Abstract $\chi^2$ moment bound: if `C⁻¹ * bernsteinBasis t j p ≤ expectedFingerprint t π₀ j`
for all `j ∈ Finset.Iic t` (including `j = 0`), then `chiSqDiv (marginalMeasure t π₁)
(marginalMeasure t π₀)` is finite and bounded by `C * momentDist t p π₁ π₀`. -/
theorem abstract_chi2_bound {t : ℕ} {p C : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hC : 0 < C)
    {π₀ : MixingDist} (hlb : ∀ j ∈ Finset.Iic t, C⁻¹ * bernsteinBasis t j p ≤
      expectedFingerprint t π₀ j) (π₁ : MixingDist) :
    chiSqDiv (marginalMeasure t π₁) (marginalMeasure t π₀) ≠ ∞ ∧
      (chiSqDiv (marginalMeasure t π₁) (marginalMeasure t π₀)).toReal ≤
        C * momentDist t p π₁ π₀ := by
  obtain ⟨hfin, hsum⟩ := chiSqDiv_marginalMeasure_eq_of_pos hp0 hp1 hC hlb π₁
  refine ⟨hfin, ?_⟩; rw [hsum]
  let S : ℕ → ℝ := fun j ↦ ∑ m ∈ Finset.Icc 1 t,
    kravchuk m j p t * ((centeredMoment π₁ p m - centeredMoment π₀ p m) / muVal p ^ m)
  calc ∑ j ∈ Finset.Iic t, (bernsteinBasis t j p * S j) ^ 2 / expectedFingerprint t π₀ j
      ≤ ∑ j ∈ Finset.Iic t, (bernsteinBasis t j p * S j) ^ 2 / (C⁻¹ * bernsteinBasis t j p) :=
          Finset.sum_le_sum fun j hj ↦ div_le_div_of_nonneg_left (sq_nonneg _)
            (mul_pos (inv_pos.mpr hC) (bernsteinBasis_pos (Finset.mem_Iic.mp hj) hp0 hp1))
            (hlb j hj)
    _ = ∑ j ∈ Finset.Iic t, C * (bernsteinBasis t j p * S j ^ 2) :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hb := (bernsteinBasis_pos (Finset.mem_Iic.mp hj) hp0 hp1).ne'
            field_simp [hC.ne', hb]
    _ = C * momentDist t p π₁ π₀ := by
          rw [← Finset.mul_sum, sum_bernsteinBasis_mul_sq_kravchuk_eq_momentDist hp0 hp1 t π₁ π₀]

/-- Equality case of `abstract_chi2_bound` when `C⁻¹ * bernsteinBasis t j p =
expectedFingerprint t π₀ j` for all `j ∈ Finset.Iic t`. -/
theorem abstract_chi2_bound_eq {t : ℕ} {p C : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hC : 0 < C)
    {π₀ : MixingDist} (heq : ∀ j ∈ Finset.Iic t, C⁻¹ * bernsteinBasis t j p =
      expectedFingerprint t π₀ j) (π₁ : MixingDist) :
    chiSqDiv (marginalMeasure t π₁) (marginalMeasure t π₀) ≠ ∞ ∧
      (chiSqDiv (marginalMeasure t π₁) (marginalMeasure t π₀)).toReal =
        C * momentDist t p π₁ π₀ := by
  obtain ⟨hfin, hsum⟩ :=
    chiSqDiv_marginalMeasure_eq_of_pos hp0 hp1 hC (fun j hj ↦ (heq j hj).le) π₁
  refine ⟨hfin, ?_⟩; rw [hsum]
  let S : ℕ → ℝ := fun j ↦ ∑ m ∈ Finset.Icc 1 t,
    kravchuk m j p t * ((centeredMoment π₁ p m - centeredMoment π₀ p m) / muVal p ^ m)
  calc ∑ j ∈ Finset.Iic t, (bernsteinBasis t j p * S j) ^ 2 / expectedFingerprint t π₀ j
      = ∑ j ∈ Finset.Iic t, (bernsteinBasis t j p * S j) ^ 2 / (C⁻¹ * bernsteinBasis t j p) :=
          Finset.sum_congr rfl fun j hj ↦ by rw [← heq j hj]
    _ = ∑ j ∈ Finset.Iic t, C * (bernsteinBasis t j p * S j ^ 2) :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hb := (bernsteinBasis_pos (Finset.mem_Iic.mp hj) hp0 hp1).ne'
            field_simp [hC.ne', hb]
    _ = C * momentDist t p π₁ π₀ := by
          rw [← Finset.mul_sum, sum_bernsteinBasis_mul_sq_kravchuk_eq_momentDist hp0 hp1 t π₁ π₀]

/-- Exact $\chi^2$-divergence identity for a point-mass null `diracMixing p₀` with
`p₀ ∈ (0, 1)`. -/
theorem chi2bound (t : ℕ) {p₀ : unitInterval} (hp0 : 0 < (p₀ : ℝ)) (hp1 : (p₀ : ℝ) < 1)
    (π₁ : MixingDist) :
    chiSqDiv (marginalMeasure t π₁) (marginalMeasure t (diracMixing p₀)) ≠ ∞ ∧
      (chiSqDiv (marginalMeasure t π₁) (marginalMeasure t (diracMixing p₀))).toReal =
        momentDist t (p₀ : ℝ) π₁ (diracMixing p₀) := by
  have heq : ∀ j ∈ Finset.Iic t, (1 : ℝ)⁻¹ * bernsteinBasis t j (p₀ : ℝ) =
      expectedFingerprint t (diracMixing p₀) j := fun j _ ↦ by simp [expectedFingerprint_dirac]
  simpa using abstract_chi2_bound_eq hp0 hp1 one_pos heq π₁

/-- Concrete counterexample showing that the middle upper bound originally written in
Proposition `prop:bernstein_deviation` fails because Jensen's inequality was applied in reverse to
`v ↦ ((1 - p) / p) ^ v`: at `t = 3, j = 2, p = 1 / 9, u = 2 / 9`, the LHS equals `5 / 2` while
the claimed middle bound equals `19 / 8 < 5 / 2`. -/
theorem bernstein_deviation_middle_counterexample :
    ∃ (t j : ℕ) (p u : ℝ), 0 < p ∧ p ≤ 1 / 2 ∧ j ≤ t ∧ 0 ≤ u ∧ u ≤ 1 ∧
      (1 + ((1 - p) / p) ^ ((j : ℝ) / (t : ℝ)) * |u - p| / (1 - p)) ^ t - 1 <
        |bernsteinBasis t j u / bernsteinBasis t j p - 1| := by
  refine ⟨3, 2, 1 / 9, 2 / 9, by norm_num, by norm_num, by omega, by norm_num, by norm_num, ?_⟩
  have hrpow : ((1 - (1 / 9 : ℝ)) / (1 / 9 : ℝ)) ^ ((2 : ℝ) / (3 : ℝ)) = 4 := by
    rw [show (1 - (1 / 9 : ℝ)) / (1 / 9 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
      ← Real.rpow_natCast (2 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
    norm_num
  simp only [Nat.cast_ofNat]; rw [hrpow, bernsteinBasis_apply, bernsteinBasis_apply]
  norm_num [Nat.choose]

private lemma abs_mul_sub_one_le {x y X Y : ℝ} (hX : 1 ≤ X) (_hY : 1 ≤ Y)
    (hx : |x - 1| ≤ X - 1) (hy : |y - 1| ≤ Y - 1) :
    |x * y - 1| ≤ X * Y - 1 := by
  have hid : x * y - 1 = (x - 1) * (y - 1) + (x - 1) + (y - 1) := by ring
  calc |x * y - 1|
      = |(x - 1) * (y - 1) + (x - 1) + (y - 1)| := by rw [hid]
    _ ≤ |(x - 1) * (y - 1) + (x - 1)| + |y - 1| := abs_add_le _ _
    _ ≤ |x - 1| * |y - 1| + |x - 1| + |y - 1| := by
        linarith [abs_add_le ((x - 1) * (y - 1)) (x - 1), abs_mul (x - 1) (y - 1)]
    _ ≤ (X - 1) * (Y - 1) + (X - 1) + (Y - 1) := by
        linarith [mul_le_mul hx hy (abs_nonneg _) (sub_nonneg.mpr hX)]
    _ = X * Y - 1 := by ring

private lemma abs_one_add_pow_sub_one_le (c : ℝ) (n : ℕ) :
    |(1 + c) ^ n - 1| ≤ (1 + |c|) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simpa [pow_succ] using abs_mul_sub_one_le (one_le_pow₀ (by linarith [abs_nonneg c]))
      (by linarith [abs_nonneg c]) ih (by simp : |1 + c - 1| ≤ 1 + |c| - 1)

/-- Repaired Bernstein deviation bound for `0 < p ≤ 1 / 2` and `j ≤ t`:
`|B_{j,t}(u) / B_{j,t}(p) - 1| ≤ (1 + |u - p| / p) ^ j * (1 + |u - p| / (1 - p)) ^ (t - j) - 1 ≤
(1 + |u - p| / p) ^ t - 1`. -/
theorem bernstein_deviation {t j : ℕ} (hj : j ≤ t) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (u : ℝ) :
    |bernsteinBasis t j u / bernsteinBasis t j p - 1| ≤
        (1 + |u - p| / p) ^ j * (1 + |u - p| / (1 - p)) ^ (t - j) - 1 ∧
      (1 + |u - p| / p) ^ j * (1 + |u - p| / (1 - p)) ^ (t - j) - 1 ≤
        (1 + |u - p| / p) ^ t - 1 := by
  have hp_lt : p < 1 := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp_lt
  have hdiv := (bernsteinBasis_div_eq_sum_kravchuk hj hp0 hp_lt (u - p)).1
  rw [show u - p + p = u by ring, show (u - p) / p + 1 = 1 + (u - p) / p by ring,
    show 1 - (u - p) / (1 - p) = 1 + (-(u - p) / (1 - p)) by ring] at hdiv
  have hx : |(1 + (u - p) / p) ^ j - 1| ≤ (1 + |u - p| / p) ^ j - 1 := by
    have hca : |(u - p) / p| = |u - p| / p := by rw [abs_div, abs_of_pos hp0]
    simpa [hca] using abs_one_add_pow_sub_one_le ((u - p) / p) j
  have hy : |(1 + -(u - p) / (1 - p)) ^ (t - j) - 1| ≤
      (1 + |u - p| / (1 - p)) ^ (t - j) - 1 := by
    have hcb : |-(u - p) / (1 - p)| = |u - p| / (1 - p) := by
      rw [abs_div, abs_neg, abs_of_pos h1p]
    have h1 := abs_one_add_pow_sub_one_le (-(u - p) / (1 - p)) (t - j)
    rwa [hcb] at h1
  have hX : 1 ≤ (1 + |u - p| / p) ^ j :=
    one_le_pow₀ (by linarith [div_nonneg (abs_nonneg (u - p)) hp0.le])
  have hY : 1 ≤ (1 + |u - p| / (1 - p)) ^ (t - j) :=
    one_le_pow₀ (by linarith [div_nonneg (abs_nonneg (u - p)) h1p.le])
  have hmid : |bernsteinBasis t j u / bernsteinBasis t j p - 1| ≤
      (1 + |u - p| / p) ^ j * (1 + |u - p| / (1 - p)) ^ (t - j) - 1 := by
    rw [hdiv]; exact abs_mul_sub_one_le hX hY hx hy
  have hcomp : 1 + |u - p| / (1 - p) ≤ 1 + |u - p| / p := by
    linarith [div_le_div_of_nonneg_left (abs_nonneg (u - p)) hp0 (by linarith : p ≤ 1 - p)]
  have hout : (1 + |u - p| / p) ^ j * (1 + |u - p| / (1 - p)) ^ (t - j) - 1 ≤
      (1 + |u - p| / p) ^ t - 1 := by
    have hmul := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hcomp (t - j)) (by positivity : 0 ≤ (1 + |u - p| / p) ^ j)
    rw [← pow_add, Nat.add_sub_of_le hj] at hmul; linarith
  exact ⟨hmid, hout⟩

/-- Outer Bernstein deviation bound `|B_{j,t}(u) / B_{j,t}(p) - 1| ≤ (1 + |u - p| / p) ^ t - 1`
for `0 < p ≤ 1 / 2` and `j ≤ t`. -/
theorem bernstein_deviation_le {t j : ℕ} (hj : j ≤ t) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (u : ℝ) :
    |bernsteinBasis t j u / bernsteinBasis t j p - 1| ≤ (1 + |u - p| / p) ^ t - 1 :=
  (bernstein_deviation hj hp0 hp1 u).1.trans (bernstein_deviation hj hp0 hp1 u).2

/-- Local-support $\chi^2$ bound: if `π₀` is almost surely supported within `δ ≤ log(2 - C) * p / t`
of `p ∈ (0, 1 / 2]`, then `chiSqDiv (marginalMeasure t π₁) (marginalMeasure t π₀) ≠ ∞` and
`(chiSqDiv ...).toReal ≤ C⁻¹ * momentDist t p π₁ π₀`. -/
theorem general_chi2_bound {t : ℕ} {p C δ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hC0 : 0 < C) (hC1 : C ≤ 1) (hδ : δ ≤ Real.log (2 - C) * p / t)
    {π₀ : MixingDist}
    (hsupp : ∀ᵐ u : unitInterval ∂(π₀ : Measure unitInterval), |(u : ℝ) - p| ≤ δ)
    (π₁ : MixingDist) :
    chiSqDiv (marginalMeasure t π₁) (marginalMeasure t π₀) ≠ ∞ ∧
      (chiSqDiv (marginalMeasure t π₁) (marginalMeasure t π₀)).toReal ≤
        C⁻¹ * momentDist t p π₁ π₀ := by
  have hp_lt : p < 1 := by linarith
  rcases eq_or_ne t 0 with rfl | ht0
  · have hlb : ∀ j ∈ Finset.Iic 0, (C⁻¹)⁻¹ * bernsteinBasis 0 j p ≤
        expectedFingerprint 0 π₀ j := fun j hj ↦ by
      rcases Nat.le_zero.mp (Finset.mem_Iic.mp hj) with rfl
      simpa [expectedFingerprint_def] using hC1
    exact abstract_chi2_bound hp0 hp_lt (inv_pos.mpr hC0) hlb π₁
  · have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht0)
    have htδ : (t : ℝ) * δ ≤ Real.log (2 - C) * p := by
      rw [mul_comm]; exact (le_div_iff₀ ht_pos).mp hδ
    have hlb : ∀ j ∈ Finset.Iic t, (C⁻¹)⁻¹ * bernsteinBasis t j p ≤
        expectedFingerprint t π₀ j := fun j hj ↦ by
      have hjt : j ≤ t := Finset.mem_Iic.mp hj
      have hae : ∀ᵐ u : unitInterval ∂(π₀ : Measure unitInterval),
          C * bernsteinBasis t j p ≤ bernsteinBasis t j (u : ℝ) := by
        filter_upwards [hsupp] with u hu
        have hdev := bernstein_deviation_le hjt hp0 hp1 (u : ℝ)
        have h1 : 2 - (1 + |(u : ℝ) - p| / p) ^ t ≤
            bernsteinBasis t j (u : ℝ) / bernsteinBasis t j p := by
          linarith [(abs_le.mp hdev).1]
        have h2 : 1 + |(u : ℝ) - p| / p ≤ Real.exp (δ / p) := by
          linarith [div_le_div_of_nonneg_right hu hp0.le, Real.add_one_le_exp (δ / p)]
        have h3 : (1 + |(u : ℝ) - p| / p) ^ t ≤ 2 - C := by
          calc (1 + |(u : ℝ) - p| / p) ^ t
              ≤ (Real.exp (δ / p)) ^ t := pow_le_pow_left₀ (by positivity) h2 t
            _ = Real.exp ((t : ℝ) * (δ / p)) := (Real.exp_nat_mul (δ / p) t).symm
            _ ≤ Real.exp (Real.log (2 - C)) := Real.exp_le_exp.mpr (by
                rw [← mul_div_assoc]; exact (div_le_iff₀ hp0).mpr htδ)
            _ = 2 - C := Real.exp_log (by linarith)
        exact (le_div_iff₀ (bernsteinBasis_pos hjt hp0 hp_lt)).mp (by linarith)
      have hint_b : Integrable (fun u : unitInterval ↦ bernsteinBasis t j (u : ℝ))
          (π₀ : Measure unitInterval) :=
        integrable_continuous_mixing π₀
          ((bernsteinPolynomial ℝ t j).continuous.comp continuous_subtype_val)
      simpa [inv_inv, expectedFingerprint_def] using
        integral_mono_ae (integrable_const _) hint_b hae
    exact abstract_chi2_bound hp0 hp_lt (inv_pos.mpr hC0) hlb π₁

/-! ### Expectations and Variances of 1st and 2nd Kravchuk Polynomials -/

/-- Every function `f : ℕ → ℝ` belongs to `L^r` under `marginalMeasure t π`. -/
theorem memLp_marginalMeasure (t : ℕ) (π : MixingDist) (f : ℕ → ℝ) (r : ℝ≥0∞) :
    MemLp f r (marginalMeasure t π) := by
  refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable
    (∑ k ∈ Finset.Iic t, |f k|) ?_
  filter_upwards [ae_le_marginalMeasure t π] with x hx
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun k ↦ |f k|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_Iic.mpr hx)

/-- Every function `f : ℕ → ℝ` belongs to `L^r` under `ProbabilityTheory.binomial t q`. -/
theorem memLp_binomial (t : ℕ) (q : unitInterval) (f : ℕ → ℝ) (r : ℝ≥0∞) :
    MemLp f r (ProbabilityTheory.binomial t q) := by
  rw [← marginalMeasure_dirac]; exact memLp_marginalMeasure t (diracMixing q) f r

private lemma integral_add_bin {t : ℕ} {q : unitInterval} (f g : ℕ → ℝ) :
    ∫ x, (f x + g x) ∂(ProbabilityTheory.binomial t q) =
      ∫ x, f x ∂(ProbabilityTheory.binomial t q) +
        ∫ x, g x ∂(ProbabilityTheory.binomial t q) :=
  integral_add ((memLp_binomial t q f 1).integrable le_rfl)
    ((memLp_binomial t q g 1).integrable le_rfl)

/-- Shift identity for `normKrawtchouk 1`:
`K̃_1(x, p, t) = K̃_1(x, q, t) + (q - p) * K̃_0(x, q, t)` for `1 ≤ t` and `x ≤ t`. -/
theorem kravchuk1_shift_identity {x t : ℕ} (ht : 1 ≤ t) (hx : x ≤ t) (p q : ℝ) :
    normKrawtchouk 1 x p t =
      normKrawtchouk 1 x q t + (q - p) * normKrawtchouk 0 x q t := by
  rw [normKrawtchouk_one ht hx p, normKrawtchouk_one ht hx q, normKrawtchouk_zero]; ring

/-- Second moment of `K̃_1(X, p, t)` under `Bin(t, q)` for `1 ≤ t`. -/
theorem kravchuk1_sq_expectation_binomial {t : ℕ} (ht : 1 ≤ t) (q : unitInterval) (p : ℝ) :
    ∫ x, normKrawtchouk 1 x p t ^ 2 ∂(ProbabilityTheory.binomial t q) =
      ((q : ℝ) - p) ^ 2 + muVal (q : ℝ) / (t : ℝ) := by
  have hshift : (fun x : ℕ ↦ normKrawtchouk 1 x p t ^ 2) =ᵐ[ProbabilityTheory.binomial t q]
      fun x : ℕ ↦ normKrawtchouk 1 x (q : ℝ) t ^ 2 +
        2 * ((q : ℝ) - p) * (normKrawtchouk 1 x (q : ℝ) t * normKrawtchouk 0 x (q : ℝ) t) +
        ((q : ℝ) - p) ^ 2 * (normKrawtchouk 0 x (q : ℝ) t * normKrawtchouk 0 x (q : ℝ) t) := by
    have hae : ∀ᵐ x ∂(ProbabilityTheory.binomial t q), x ≤ t := by
      rw [← marginalMeasure_dirac]; exact ae_le_marginalMeasure t (diracMixing q)
    filter_upwards [hae] with x hx; rw [kravchuk1_shift_identity ht hx p (q : ℝ)]; ring
  rw [integral_congr_ae hshift,
    integral_add_bin (fun x ↦ normKrawtchouk 1 x (q : ℝ) t ^ 2 +
      2 * ((q : ℝ) - p) * (normKrawtchouk 1 x (q : ℝ) t * normKrawtchouk 0 x (q : ℝ) t)) _,
    integral_add_bin, integral_const_mul, integral_const_mul]
  have h11 : ∫ x, normKrawtchouk 1 x (q : ℝ) t ^ 2 ∂(ProbabilityTheory.binomial t q) =
      muVal (q : ℝ) / (t : ℝ) := by
    simp_rw [sq]; rw [kravchuk_orthogonality 1 1 q t]; simp [ht, div_eq_inv_mul]
  have h10 : ∫ x, normKrawtchouk 1 x (q : ℝ) t * normKrawtchouk 0 x (q : ℝ) t
      ∂(ProbabilityTheory.binomial t q) = 0 := by rw [kravchuk_orthogonality 1 0 q t]; simp
  have h00 : ∫ x, normKrawtchouk 0 x (q : ℝ) t * normKrawtchouk 0 x (q : ℝ) t
      ∂(ProbabilityTheory.binomial t q) = 1 := by rw [kravchuk_orthogonality 0 0 q t]; simp
  rw [h11, h10, h00]; ring

/-- Exact variance formulas for `K̃_1(X, p, t)` under `Bin(t, q)` for `1 ≤ t`. -/
theorem kravchuk1_variance_binomial {t : ℕ} (ht : 1 ≤ t) (q : unitInterval) (p : ℝ) :
    variance (fun x ↦ normKrawtchouk 1 x p t) (ProbabilityTheory.binomial t q) =
        muVal (q : ℝ) / (t : ℝ) ∧
      muVal (q : ℝ) / (t : ℝ) =
        muVal p / (t : ℝ) + (1 - 2 * p) * ((q : ℝ) - p) / (t : ℝ) -
          ((q : ℝ) - p) ^ 2 / (t : ℝ) := by
  have hvar : variance (fun x ↦ normKrawtchouk 1 x p t) (ProbabilityTheory.binomial t q) =
      muVal (q : ℝ) / (t : ℝ) := by
    rw [variance_eq_sub (memLp_binomial t q _ 2)]; simp only [Pi.pow_apply]
    rw [kravchuk1_sq_expectation_binomial ht q p, kravchuk_unbiased_sub ht q p, pow_one]; ring
  exact ⟨hvar, by rw [muVal_apply, muVal_apply]; ring⟩

/-- Self-variance of `K̃_1(X, p, t)` under `Bin(t, p)` for `1 ≤ t`. -/
theorem kravchuk1_variance_binomial_self {t : ℕ} (ht : 1 ≤ t) (p : unitInterval) :
    variance (fun x ↦ normKrawtchouk 1 x (p : ℝ) t) (ProbabilityTheory.binomial t p) =
      muVal (p : ℝ) / (t : ℝ) :=
  (kravchuk1_variance_binomial ht p (p : ℝ)).1

private lemma one_sub_two_mul_le_abs {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (d : ℝ) :
    (1 - 2 * p) * d ≤ |d| := by
  have h12 : |1 - 2 * p| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc (1 - 2 * p) * d
      ≤ |(1 - 2 * p) * d| := le_abs_self _
    _ = |1 - 2 * p| * |d| := abs_mul _ _
    _ ≤ 1 * |d| := mul_le_mul_of_nonneg_right h12 (abs_nonneg _)
    _ = |d| := one_mul _

/-- Repaired variance upper bound for `K̃_1(X, p, t)` under `Bin(t, q)` for `1 ≤ t` and
`p ∈ [0, 1]`, using `|q - p|` in the linear term. -/
theorem kravchuk1_variance_binomial_le {t : ℕ} (ht : 1 ≤ t) (q : unitInterval) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    variance (fun x ↦ normKrawtchouk 1 x p t) (ProbabilityTheory.binomial t q) ≤
      muVal p / (t : ℝ) + |(q : ℝ) - p| / (t : ℝ) - ((q : ℝ) - p) ^ 2 / (t : ℝ) := by
  obtain ⟨h1, h2⟩ := kravchuk1_variance_binomial ht q p
  rw [h1, h2]
  have hdiv := div_le_div_of_nonneg_right
    (one_sub_two_mul_le_abs hp0 hp1 ((q : ℝ) - p)) (Nat.cast_nonneg t)
  linarith

/-- Expectation of `K̃_1(X, p, t)` under the mixture `marginalMeasure t π` for `1 ≤ t`. -/
theorem kravchuk1_expectation_marginal {t : ℕ} (ht : 1 ≤ t) (π : MixingDist) (p : ℝ) :
    ∫ x, normKrawtchouk 1 x p t ∂(marginalMeasure t π) = centeredMoment π p 1 :=
  kravchuk_unbiased_marginal ht π p

/-- Second moment of `K̃_1(X, p, t)` under the mixture `marginalMeasure t π` for `1 ≤ t`. -/
theorem kravchuk1_sq_expectation_marginal {t : ℕ} (ht : 1 ≤ t) (π : MixingDist) (p : ℝ) :
    ∫ x, normKrawtchouk 1 x p t ^ 2 ∂(marginalMeasure t π) =
      (∫ q : unitInterval, muVal (q : ℝ) ∂(π : Measure unitInterval)) / (t : ℝ) +
        centeredMoment π p 2 := by
  rw [integral_marginalMeasure_eq_integral_binomial]
  simp_rw [kravchuk1_sq_expectation_binomial ht _ p]
  have h1 : Integrable (fun q : unitInterval ↦ ((q : ℝ) - p) ^ 2) (π : Measure unitInterval) :=
    integrable_continuous_mixing π (by fun_prop)
  have h2 : Integrable (fun q : unitInterval ↦ muVal (q : ℝ) / (t : ℝ))
      (π : Measure unitInterval) := by
    simp_rw [muVal_apply]; exact integrable_continuous_mixing π (by fun_prop)
  rw [integral_add (f := fun q : unitInterval ↦ ((q : ℝ) - p) ^ 2) h1 h2,
    integral_div, centeredMoment_def, add_comm]

/-- Exact variance formula for `K̃_1(X, p, t)` under `marginalMeasure t π` for `1 ≤ t`. -/
theorem kravchuk1_variance_marginal {t : ℕ} (ht : 1 ≤ t) (π : MixingDist) (p : ℝ) :
    variance (fun x ↦ normKrawtchouk 1 x p t) (marginalMeasure t π) =
      (∫ q : unitInterval, muVal (q : ℝ) ∂(π : Measure unitInterval)) / (t : ℝ) +
        centeredMoment π p 2 - centeredMoment π p 1 ^ 2 := by
  rw [variance_eq_sub (memLp_marginalMeasure t π _ 2)]; simp only [Pi.pow_apply]
  rw [kravchuk1_sq_expectation_marginal ht π p, kravchuk1_expectation_marginal ht π p]

/-- Repaired variance upper bound for `K̃_1(X, p, t)` under `marginalMeasure t π` for `1 ≤ t`
and `p ∈ [0, 1]`. -/
theorem kravchuk1_variance_marginal_le {t : ℕ} (ht : 1 ≤ t) (π : MixingDist) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    variance (fun x ↦ normKrawtchouk 1 x p t) (marginalMeasure t π) ≤
      muVal p / (t : ℝ) +
        (∫ q : unitInterval, |(q : ℝ) - p| ∂(π : Measure unitInterval)) / (t : ℝ) +
        (1 - 1 / (t : ℝ)) * centeredMoment π p 2 - centeredMoment π p 1 ^ 2 := by
  rw [kravchuk1_variance_marginal ht π p]
  let g0 : unitInterval → ℝ := fun _ ↦ muVal p
  let g1 : unitInterval → ℝ := fun q ↦ |(q : ℝ) - p|
  let g2 : unitInterval → ℝ := fun q ↦ ((q : ℝ) - p) ^ 2
  have hpt : ∀ q : unitInterval, muVal (q : ℝ) ≤ g0 q + g1 q - g2 q := fun q ↦ by
    have heq : muVal (q : ℝ) = muVal p + (1 - 2 * p) * ((q : ℝ) - p) - ((q : ℝ) - p) ^ 2 := by
      rw [muVal_apply, muVal_apply]; ring
    simp only [g0, g1, g2]
    linarith [one_sub_two_mul_le_abs hp0 hp1 ((q : ℝ) - p)]
  have hint_mu : Integrable (fun q : unitInterval ↦ muVal (q : ℝ)) (π : Measure unitInterval) := by
    simp_rw [muVal_apply]; exact integrable_continuous_mixing π (by fun_prop)
  have hint_0 : Integrable g0 (π : Measure unitInterval) := integrable_const _
  have hint_1 : Integrable g1 (π : Measure unitInterval) :=
    integrable_continuous_mixing π (continuous_subtype_val.sub continuous_const).abs
  have hint_2 : Integrable g2 (π : Measure unitInterval) :=
    integrable_continuous_mixing π (by fun_prop)
  have hint_01 : Integrable (fun q : unitInterval ↦ g0 q + g1 q) (π : Measure unitInterval) :=
    hint_0.add hint_1
  have hint_rhs : Integrable (fun q : unitInterval ↦ g0 q + g1 q - g2 q)
      (π : Measure unitInterval) := hint_01.sub hint_2
  have hmono := integral_mono hint_mu hint_rhs hpt
  rw [integral_sub hint_01 hint_2, integral_add hint_0 hint_1,
    show ∫ q, g0 q ∂(π : Measure unitInterval) = muVal p by simp [g0],
    show ∫ q, g2 q ∂(π : Measure unitInterval) = centeredMoment π p 2 from rfl] at hmono
  have hdiv := div_le_div_of_nonneg_right hmono (Nat.cast_nonneg t)
  have hring : (muVal p + (∫ q : unitInterval, g1 q ∂(π : Measure unitInterval)) -
        centeredMoment π p 2) / (t : ℝ) + centeredMoment π p 2 - centeredMoment π p 1 ^ 2 =
      muVal p / (t : ℝ) + (∫ q : unitInterval, g1 q ∂(π : Measure unitInterval)) / (t : ℝ) +
        (1 - 1 / (t : ℝ)) * centeredMoment π p 2 - centeredMoment π p 1 ^ 2 := by ring
  linarith

/-- Shift identity for `normKrawtchouk 2`:
`K̃_2(x, p, t) = K̃_2(x, q, t) + 2 * (q - p) * K̃_1(x, q, t) + (q - p)^2 * K̃_0(x, q, t)` for
`2 ≤ t` and `x ≤ t`. -/
theorem kravchuk2_shift_identity {x t : ℕ} (ht : 2 ≤ t) (hx : x ≤ t) (p q : ℝ) :
    normKrawtchouk 2 x p t = normKrawtchouk 2 x q t +
      2 * (q - p) * normKrawtchouk 1 x q t + (q - p) ^ 2 * normKrawtchouk 0 x q t := by
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht0 : (t : ℝ) ≠ 0 := by linarith
  have ht1 : (t : ℝ) - 1 ≠ 0 := by linarith
  rw [normKrawtchouk_two ht hx p, normKrawtchouk_two ht hx q,
    normKrawtchouk_one (Nat.le_of_succ_le ht) hx q, normKrawtchouk_zero, ← div_div, ← div_div]
  field_simp [ht0, ht1]; ring

/-- Expectation of `K̃_2(X, p, t)` under `Bin(t, q)` for `2 ≤ t`. -/
theorem kravchuk2_expectation_binomial {t : ℕ} (ht : 2 ≤ t) (q : unitInterval) (p : ℝ) :
    ∫ x, normKrawtchouk 2 x p t ∂(ProbabilityTheory.binomial t q) = ((q : ℝ) - p) ^ 2 :=
  kravchuk_unbiased_sub ht q p

/-- Orthogonal decomposition of the second moment of `K̃_2(X, p, t)` under `Bin(t, q)` for
`2 ≤ t`. -/
theorem kravchuk2_sq_expectation_binomial_eq {t : ℕ} (ht : 2 ≤ t) (q : unitInterval) (p : ℝ) :
    ∫ x, normKrawtchouk 2 x p t ^ 2 ∂(ProbabilityTheory.binomial t q) =
      ((q : ℝ) - p) ^ 4 + 4 * ((q : ℝ) - p) ^ 2 * muVal (q : ℝ) / (t : ℝ) +
        2 * muVal (q : ℝ) ^ 2 / ((t : ℝ) * ((t : ℝ) - 1)) := by
  have hshift : (fun x : ℕ ↦ normKrawtchouk 2 x p t ^ 2) =ᵐ[ProbabilityTheory.binomial t q]
      fun x : ℕ ↦
        normKrawtchouk 2 x (q : ℝ) t ^ 2 +
        (2 * ((q : ℝ) - p)) ^ 2 * normKrawtchouk 1 x (q : ℝ) t ^ 2 +
        (((q : ℝ) - p) ^ 2) ^ 2 * normKrawtchouk 0 x (q : ℝ) t ^ 2 +
        4 * ((q : ℝ) - p) * (normKrawtchouk 2 x (q : ℝ) t * normKrawtchouk 1 x (q : ℝ) t) +
        2 * ((q : ℝ) - p) ^ 2 * (normKrawtchouk 2 x (q : ℝ) t * normKrawtchouk 0 x (q : ℝ) t) +
        4 * ((q : ℝ) - p) ^ 3 * (normKrawtchouk 1 x (q : ℝ) t * normKrawtchouk 0 x (q : ℝ) t) := by
    have hae : ∀ᵐ x ∂(ProbabilityTheory.binomial t q), x ≤ t := by
      rw [← marginalMeasure_dirac]; exact ae_le_marginalMeasure t (diracMixing q)
    filter_upwards [hae] with x hx; rw [kravchuk2_shift_identity ht hx p (q : ℝ)]; ring
  rw [integral_congr_ae hshift,
    integral_add_bin (fun x ↦ normKrawtchouk 2 x (q : ℝ) t ^ 2 +
      (2 * ((q : ℝ) - p)) ^ 2 * normKrawtchouk 1 x (q : ℝ) t ^ 2 +
      (((q : ℝ) - p) ^ 2) ^ 2 * normKrawtchouk 0 x (q : ℝ) t ^ 2 +
      4 * ((q : ℝ) - p) * (normKrawtchouk 2 x (q : ℝ) t * normKrawtchouk 1 x (q : ℝ) t) +
      2 * ((q : ℝ) - p) ^ 2 * (normKrawtchouk 2 x (q : ℝ) t * normKrawtchouk 0 x (q : ℝ) t)) _,
    integral_add_bin (fun x ↦ normKrawtchouk 2 x (q : ℝ) t ^ 2 +
      (2 * ((q : ℝ) - p)) ^ 2 * normKrawtchouk 1 x (q : ℝ) t ^ 2 +
      (((q : ℝ) - p) ^ 2) ^ 2 * normKrawtchouk 0 x (q : ℝ) t ^ 2 +
      4 * ((q : ℝ) - p) * (normKrawtchouk 2 x (q : ℝ) t * normKrawtchouk 1 x (q : ℝ) t)) _,
    integral_add_bin (fun x ↦ normKrawtchouk 2 x (q : ℝ) t ^ 2 +
      (2 * ((q : ℝ) - p)) ^ 2 * normKrawtchouk 1 x (q : ℝ) t ^ 2 +
      (((q : ℝ) - p) ^ 2) ^ 2 * normKrawtchouk 0 x (q : ℝ) t ^ 2) _,
    integral_add_bin (fun x ↦ normKrawtchouk 2 x (q : ℝ) t ^ 2 +
      (2 * ((q : ℝ) - p)) ^ 2 * normKrawtchouk 1 x (q : ℝ) t ^ 2) _,
    integral_add_bin, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul]
  have h22 : ∫ x, normKrawtchouk 2 x (q : ℝ) t ^ 2 ∂(ProbabilityTheory.binomial t q) =
      2 * muVal (q : ℝ) ^ 2 / ((t : ℝ) * ((t : ℝ) - 1)) := by
    simp_rw [sq]; rw [kravchuk_orthogonality 2 2 q t]
    simp only [ht, and_self, ↓reduceIte, choose_two_cast t]
    have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have ht0 : (t : ℝ) ≠ 0 := by linarith
    have ht1 : (t : ℝ) - 1 ≠ 0 := by linarith
    field_simp [ht0, ht1]
  have h11 : ∫ x, normKrawtchouk 1 x (q : ℝ) t ^ 2 ∂(ProbabilityTheory.binomial t q) =
      muVal (q : ℝ) / (t : ℝ) := by
    simp_rw [sq]; rw [kravchuk_orthogonality 1 1 q t]
    simp [Nat.le_of_succ_le ht, div_eq_inv_mul]
  have h00 : ∫ x, normKrawtchouk 0 x (q : ℝ) t ^ 2 ∂(ProbabilityTheory.binomial t q) = 1 := by
    simp_rw [sq]; rw [kravchuk_orthogonality 0 0 q t]; simp
  have h21 : ∫ x, normKrawtchouk 2 x (q : ℝ) t * normKrawtchouk 1 x (q : ℝ) t
      ∂(ProbabilityTheory.binomial t q) = 0 := by rw [kravchuk_orthogonality 2 1 q t]; simp
  have h20 : ∫ x, normKrawtchouk 2 x (q : ℝ) t * normKrawtchouk 0 x (q : ℝ) t
      ∂(ProbabilityTheory.binomial t q) = 0 := by rw [kravchuk_orthogonality 2 0 q t]; simp
  have h10 : ∫ x, normKrawtchouk 1 x (q : ℝ) t * normKrawtchouk 0 x (q : ℝ) t
      ∂(ProbabilityTheory.binomial t q) = 0 := by rw [kravchuk_orthogonality 1 0 q t]; simp
  rw [h22, h11, h00, h21, h20, h10]; ring

/-- Second moment of `K̃_2(X, p, t)` under `Bin(t, q)` for `2 ≤ t`. -/
theorem kravchuk2_sq_expectation_binomial {t : ℕ} (ht : 2 ≤ t) (q : unitInterval) (p : ℝ) :
    ∫ x, normKrawtchouk 2 x p t ^ 2 ∂(ProbabilityTheory.binomial t q) =
      ((q : ℝ) - p) ^ 4 + 2 * muVal (q : ℝ) ^ 2 / ((t : ℝ) - 1) +
        2 * muVal (q : ℝ) / (t : ℝ) *
          (2 * p ^ 2 - (1 + 4 * p) * (q : ℝ) + 3 * (q : ℝ) ^ 2) := by
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht0 : (t : ℝ) ≠ 0 := by linarith
  have ht1 : (t : ℝ) - 1 ≠ 0 := by linarith
  rw [kravchuk2_sq_expectation_binomial_eq ht q p, muVal_apply, ← div_div]
  field_simp [ht0, ht1]; ring

private lemma kravchuk2_variance_binomial_core {t : ℕ} (ht : 2 ≤ t) (q : unitInterval) (p : ℝ) :
    variance (fun x ↦ normKrawtchouk 2 x p t) (ProbabilityTheory.binomial t q) =
      4 * ((q : ℝ) - p) ^ 2 * muVal (q : ℝ) / (t : ℝ) +
        2 * muVal (q : ℝ) ^ 2 / ((t : ℝ) * ((t : ℝ) - 1)) := by
  rw [variance_eq_sub (memLp_binomial t q _ 2)]; simp only [Pi.pow_apply]
  rw [kravchuk2_sq_expectation_binomial_eq ht q p, kravchuk2_expectation_binomial ht q p]; ring

/-- Self-variance of `K̃_2(X, p, t)` under `Bin(t, p)` for `2 ≤ t` (repaired with factor `2`). -/
theorem kravchuk2_variance_binomial_self {t : ℕ} (ht : 2 ≤ t) (p : unitInterval) :
    variance (fun x ↦ normKrawtchouk 2 x (p : ℝ) t) (ProbabilityTheory.binomial t p) =
      2 * muVal (p : ℝ) ^ 2 / (((t : ℝ) - 1) * (t : ℝ)) := by
  rw [kravchuk2_variance_binomial_core ht p (p : ℝ)]; simp [mul_comm]

/-- Exact polynomial expansions for `Var_{Bin(t, q)}[K̃_2(X, p, t)]` when `2 ≤ t`. -/
theorem kravchuk2_variance_binomial_eq {t : ℕ} (ht : 2 ≤ t) (q : unitInterval) (p : ℝ) :
    variance (fun x ↦ normKrawtchouk 2 x p t) (ProbabilityTheory.binomial t q) =
        2 * muVal (q : ℝ) ^ 2 / ((t : ℝ) - 1) + 4 * p ^ 2 * (q : ℝ) / (t : ℝ) -
          2 * (1 + 2 * p * (2 + p)) * (q : ℝ) ^ 2 / (t : ℝ) +
          8 * (1 + p) * (q : ℝ) ^ 3 / (t : ℝ) - 6 * (q : ℝ) ^ 4 / (t : ℝ) ∧
      variance (fun x ↦ normKrawtchouk 2 x p t) (ProbabilityTheory.binomial t q) =
        4 * (1 - 2 * p) * ((t : ℝ) - 2) / ((t : ℝ) * ((t : ℝ) - 1)) * ((q : ℝ) - p) ^ 3 +
          2 / (t : ℝ) * (1 / ((t : ℝ) - 1) - 2) * ((q : ℝ) - p) ^ 4 +
          4 * (1 - 2 * p) / (((t : ℝ) - 1) * (t : ℝ)) * muVal p * ((q : ℝ) - p) +
          2 / (((t : ℝ) - 1) * (t : ℝ)) * muVal p ^ 2 +
          2 * (1 + 2 * ((t : ℝ) - 4) * muVal p) / (((t : ℝ) - 1) * (t : ℝ)) *
            ((q : ℝ) - p) ^ 2 := by
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht0 : (t : ℝ) ≠ 0 := by linarith
  have ht1 : (t : ℝ) - 1 ≠ 0 := by linarith
  rw [kravchuk2_variance_binomial_core ht q p]
  refine ⟨?_, ?_⟩ <;> { simp only [muVal_apply]; simp_rw [← div_div]; field_simp [ht0, ht1]; ring }

/-- Repaired variance upper bound for `K̃_2(X, p, t)` under `Bin(t, q)` for `2 ≤ t` and
`p ∈ [0, 1]`. -/
theorem kravchuk2_variance_binomial_le {t : ℕ} (ht : 2 ≤ t) (q : unitInterval) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    variance (fun x ↦ normKrawtchouk 2 x p t) (ProbabilityTheory.binomial t q) ≤
      4 * muVal p ^ 2 / (t : ℝ) ^ 2 + 8 * muVal p * |(q : ℝ) - p| / (t : ℝ) ^ 2 +
        4 * (1 / (t : ℝ) ^ 2 + muVal p / (t : ℝ)) * ((q : ℝ) - p) ^ 2 +
        4 * |(q : ℝ) - p| ^ 3 / (t : ℝ) - 2 * ((q : ℝ) - p) ^ 4 / (t : ℝ) := by
  rw [(kravchuk2_variance_binomial_eq ht q p).2]
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht0 : 0 < (t : ℝ) := by linarith
  have ht1 : 0 < (t : ℝ) - 1 := by linarith
  have hmup : 0 ≤ muVal p := muVal_nonneg hp0 hp1
  have hinv_den : 2 / (((t : ℝ) - 1) * (t : ℝ)) ≤ 4 / (t : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (mul_pos ht1 ht0) (sq_pos_of_pos ht0)]; nlinarith
  have hinv_den4 : 4 / (((t : ℝ) - 1) * (t : ℝ)) ≤ 8 / (t : ℝ) ^ 2 := by
    linarith [hinv_den, show 4 / (((t : ℝ) - 1) * (t : ℝ)) =
      2 * (2 / (((t : ℝ) - 1) * (t : ℝ))) by ring,
      show 8 / (t : ℝ) ^ 2 = 2 * (4 / (t : ℝ) ^ 2) by ring]
  have hterm_const : 2 / (((t : ℝ) - 1) * (t : ℝ)) * muVal p ^ 2 ≤
      4 * muVal p ^ 2 / (t : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hinv_den (sq_nonneg (muVal p))
    linarith [show 4 / (t : ℝ) ^ 2 * muVal p ^ 2 = 4 * muVal p ^ 2 / (t : ℝ) ^ 2 by ring]
  have hterm_lin : 4 * (1 - 2 * p) / (((t : ℝ) - 1) * (t : ℝ)) * muVal p * ((q : ℝ) - p) ≤
      8 * muVal p * |(q : ℝ) - p| / (t : ℝ) ^ 2 := by
    have hmul : 4 / (((t : ℝ) - 1) * (t : ℝ)) * muVal p * ((1 - 2 * p) * ((q : ℝ) - p)) ≤
        4 / (((t : ℝ) - 1) * (t : ℝ)) * (muVal p * |(q : ℝ) - p|) := by
      have := mul_le_mul_of_nonneg_left (one_sub_two_mul_le_abs hp0 hp1 ((q : ℝ) - p))
        (mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) (mul_pos ht1 ht0).le) hmup)
      linarith
    have hmul2 := mul_le_mul_of_nonneg_right hinv_den4 (mul_nonneg hmup (abs_nonneg ((q : ℝ) - p)))
    nlinarith [show 4 * (1 - 2 * p) / (((t : ℝ) - 1) * (t : ℝ)) * muVal p * ((q : ℝ) - p) =
      4 / (((t : ℝ) - 1) * (t : ℝ)) * muVal p * ((1 - 2 * p) * ((q : ℝ) - p)) by ring,
      show 8 * muVal p * |(q : ℝ) - p| / (t : ℝ) ^ 2 =
        8 / (t : ℝ) ^ 2 * (muVal p * |(q : ℝ) - p|) by ring]
  have hterm_sq : 2 * (1 + 2 * ((t : ℝ) - 4) * muVal p) / (((t : ℝ) - 1) * (t : ℝ)) *
      ((q : ℝ) - p) ^ 2 ≤ 4 * (1 / (t : ℝ) ^ 2 + muVal p / (t : ℝ)) * ((q : ℝ) - p) ^ 2 := by
    have hmu_coeff : 4 * ((t : ℝ) - 4) / (((t : ℝ) - 1) * (t : ℝ)) ≤ 4 / (t : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos ht1 ht0) ht0]; nlinarith
    have hcoeff : 2 * (1 + 2 * ((t : ℝ) - 4) * muVal p) / (((t : ℝ) - 1) * (t : ℝ)) ≤
        4 * (1 / (t : ℝ) ^ 2 + muVal p / (t : ℝ)) := by
      have hid1 : 2 * (1 + 2 * ((t : ℝ) - 4) * muVal p) / (((t : ℝ) - 1) * (t : ℝ)) =
          2 / (((t : ℝ) - 1) * (t : ℝ)) +
            (4 * ((t : ℝ) - 4) / (((t : ℝ) - 1) * (t : ℝ))) * muVal p := by ring
      linarith [mul_le_mul_of_nonneg_right hmu_coeff hmup,
        show 4 * (1 / (t : ℝ) ^ 2 + muVal p / (t : ℝ)) =
          4 / (t : ℝ) ^ 2 + 4 / (t : ℝ) * muVal p by ring]
    exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  have hterm_cub : 4 * (1 - 2 * p) * ((t : ℝ) - 2) / ((t : ℝ) * ((t : ℝ) - 1)) *
      ((q : ℝ) - p) ^ 3 ≤ 4 * |(q : ℝ) - p| ^ 3 / (t : ℝ) := by
    have hrat : ((t : ℝ) - 2) / ((t : ℝ) - 1) ≤ 1 := (div_le_one ht1).mpr (by linarith)
    have hrat_nn : 0 ≤ ((t : ℝ) - 2) / ((t : ℝ) - 1) := div_nonneg (by linarith) ht1.le
    have habs : (1 - 2 * p) * ((q : ℝ) - p) ^ 3 ≤ |(q : ℝ) - p| ^ 3 := by
      rw [← abs_pow]; exact one_sub_two_mul_le_abs hp0 hp1 (((q : ℝ) - p) ^ 3)
    have h1 := mul_le_mul_of_nonneg_left habs
      (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hrat_nn) ht0.le)
    have h2 := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrat (by norm_num : (0 : ℝ) ≤ 4))
        ht0.le)
      (pow_nonneg (abs_nonneg ((q : ℝ) - p)) 3)
    have hidL : 4 * (1 - 2 * p) * ((t : ℝ) - 2) / ((t : ℝ) * ((t : ℝ) - 1)) * ((q : ℝ) - p) ^ 3 =
        4 * (((t : ℝ) - 2) / ((t : ℝ) - 1)) / (t : ℝ) * ((1 - 2 * p) * ((q : ℝ) - p) ^ 3) := by
      field_simp [ht0.ne', ht1.ne']
    linarith [show 4 * |(q : ℝ) - p| ^ 3 / (t : ℝ) = 4 * 1 / (t : ℝ) * |(q : ℝ) - p| ^ 3 by ring]
  have hterm_four : 2 / (t : ℝ) * (1 / ((t : ℝ) - 1) - 2) * ((q : ℝ) - p) ^ 4 ≤
      -(2 * ((q : ℝ) - p) ^ 4 / (t : ℝ)) := by
    have hinv1 : 1 / ((t : ℝ) - 1) ≤ 1 := (div_le_one ht1).mpr (by linarith)
    have hcoeff : 2 / (t : ℝ) * (1 / ((t : ℝ) - 1) - 2) ≤ -(2 / (t : ℝ)) := by
      nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht0.le]
    have hmul := mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (sq_nonneg ((q : ℝ) - p)) 2)
    rw [show (((q : ℝ) - p) ^ 2) ^ 2 = ((q : ℝ) - p) ^ 4 by ring] at hmul
    linarith [show -(2 / (t : ℝ)) * ((q : ℝ) - p) ^ 4 = -(2 * ((q : ℝ) - p) ^ 4 / (t : ℝ)) by ring]
  linarith

private lemma integrable_kravchuk2_variance_binomial {t : ℕ} (ht : 2 ≤ t) (π : MixingDist)
    (p : ℝ) :
    Integrable (fun q : unitInterval ↦
      variance (fun x ↦ normKrawtchouk 2 x p t) (ProbabilityTheory.binomial t q))
      (π : Measure unitInterval) := by
  have heq : (fun q : unitInterval ↦
      variance (fun x ↦ normKrawtchouk 2 x p t) (ProbabilityTheory.binomial t q)) =
      fun q : unitInterval ↦ 4 * ((q : ℝ) - p) ^ 2 * ((q : ℝ) * (1 - (q : ℝ))) / (t : ℝ) +
        2 * ((q : ℝ) * (1 - (q : ℝ))) ^ 2 / ((t : ℝ) * ((t : ℝ) - 1)) := by
    ext q; simp [kravchuk2_variance_binomial_core ht q p, muVal_apply]
  rw [heq]; exact integrable_continuous_mixing π (by fun_prop)

/-- Expectation of `K̃_2(X, p, t)` under `marginalMeasure t π` for `2 ≤ t`. -/
theorem kravchuk2_expectation_marginal {t : ℕ} (ht : 2 ≤ t) (π : MixingDist) (p : ℝ) :
    ∫ x, normKrawtchouk 2 x p t ∂(marginalMeasure t π) = centeredMoment π p 2 :=
  kravchuk_unbiased_marginal ht π p

/-- Law of total variance decomposition for `K̃_2(X, p, t)` under `marginalMeasure t π` for
`2 ≤ t`. -/
theorem kravchuk2_variance_marginal_eq {t : ℕ} (ht : 2 ≤ t) (π : MixingDist) (p : ℝ) :
    variance (fun x ↦ normKrawtchouk 2 x p t) (marginalMeasure t π) =
      (∫ q : unitInterval, variance (fun x ↦ normKrawtchouk 2 x p t)
        (ProbabilityTheory.binomial t q) ∂(π : Measure unitInterval)) +
        (centeredMoment π p 4 - centeredMoment π p 2 ^ 2) := by
  rw [variance_eq_sub (memLp_marginalMeasure t π _ 2)]; simp only [Pi.pow_apply]
  rw [kravchuk2_expectation_marginal ht π p, integral_marginalMeasure_eq_integral_binomial]
  have hpt : ∀ q : unitInterval,
      (∫ x, normKrawtchouk 2 x p t ^ 2 ∂ProbabilityTheory.binomial t q) =
        variance (fun x ↦ normKrawtchouk 2 x p t) (ProbabilityTheory.binomial t q) +
          ((q : ℝ) - p) ^ 4 := fun q ↦ by
    have hvar := variance_eq_sub (memLp_binomial t q (fun x ↦ normKrawtchouk 2 x p t) 2)
    simp only [Pi.pow_apply] at hvar
    rw [kravchuk2_expectation_binomial ht q p] at hvar
    linarith [show (((q : ℝ) - p) ^ 2) ^ 2 = ((q : ℝ) - p) ^ 4 by ring]
  simp_rw [hpt]
  have hint_four : Integrable (fun q : unitInterval ↦ ((q : ℝ) - p) ^ 4)
      (π : Measure unitInterval) := integrable_continuous_mixing π (by fun_prop)
  rw [integral_add (f := fun q : unitInterval ↦ variance (fun x ↦ normKrawtchouk 2 x p t)
      (ProbabilityTheory.binomial t q)) (integrable_kravchuk2_variance_binomial ht π p) hint_four,
    ← centeredMoment_def]; ring

/-- Repaired variance upper bound for `K̃_2(X, p, t)` under `marginalMeasure t π` for `2 ≤ t`
and `p ∈ [0, 1]`. -/
theorem kravchuk2_variance_marginal_le {t : ℕ} (ht : 2 ≤ t) (π : MixingDist) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    variance (fun x ↦ normKrawtchouk 2 x p t) (marginalMeasure t π) ≤
      4 * muVal p ^ 2 / (t : ℝ) ^ 2 +
        8 * muVal p * (∫ q : unitInterval, |(q : ℝ) - p| ∂(π : Measure unitInterval)) /
          (t : ℝ) ^ 2 +
        4 * (1 / (t : ℝ) ^ 2 + muVal p / (t : ℝ)) * centeredMoment π p 2 +
        4 * (∫ q : unitInterval, |(q : ℝ) - p| ^ 3 ∂(π : Measure unitInterval)) / (t : ℝ) +
        (1 - 2 / (t : ℝ)) * centeredMoment π p 4 - centeredMoment π p 2 ^ 2 := by
  rw [kravchuk2_variance_marginal_eq ht π p]
  have hcont : Continuous (fun q : unitInterval ↦ |(q : ℝ) - p|) :=
    (continuous_subtype_val.sub continuous_const).abs
  let f0 : unitInterval → ℝ := fun _ ↦ 4 * muVal p ^ 2 / (t : ℝ) ^ 2
  let f1 : unitInterval → ℝ := fun q ↦ 8 * muVal p * |(q : ℝ) - p| / (t : ℝ) ^ 2
  let f2 : unitInterval → ℝ := fun q ↦ 4 * (1 / (t : ℝ) ^ 2 + muVal p / (t : ℝ)) * ((q : ℝ) - p) ^ 2
  let f3 : unitInterval → ℝ := fun q ↦ 4 * |(q : ℝ) - p| ^ 3 / (t : ℝ)
  let f4 : unitInterval → ℝ := fun q ↦ 2 * ((q : ℝ) - p) ^ 4 / (t : ℝ)
  have h0 : Integrable f0 (π : Measure unitInterval) := integrable_const _
  have h1 : Integrable f1 (π : Measure unitInterval) := integrable_continuous_mixing π (by fun_prop)
  have h2 : Integrable f2 (π : Measure unitInterval) := integrable_continuous_mixing π (by fun_prop)
  have h3 : Integrable f3 (π : Measure unitInterval) := integrable_continuous_mixing π (by fun_prop)
  have h4 : Integrable f4 (π : Measure unitInterval) := integrable_continuous_mixing π (by fun_prop)
  have hint_01 : Integrable (fun q : unitInterval ↦ f0 q + f1 q) (π : Measure unitInterval) :=
    h0.add h1
  have hint_012 : Integrable (fun q : unitInterval ↦ f0 q + f1 q + f2 q)
      (π : Measure unitInterval) := hint_01.add h2
  have hint_0123 : Integrable (fun q : unitInterval ↦ f0 q + f1 q + f2 q + f3 q)
      (π : Measure unitInterval) := hint_012.add h3
  have hint_rhs : Integrable (fun q : unitInterval ↦ f0 q + f1 q + f2 q + f3 q - f4 q)
      (π : Measure unitInterval) := hint_0123.sub h4
  have hmono := integral_mono (integrable_kravchuk2_variance_binomial ht π p) hint_rhs
    (fun q ↦ by
      simpa only [f0, f1, f2, f3, f4] using kravchuk2_variance_binomial_le ht q hp0 hp1)
  have hsplit : ∫ q : unitInterval, (f0 q + f1 q + f2 q + f3 q - f4 q)
      ∂(π : Measure unitInterval) =
      4 * muVal p ^ 2 / (t : ℝ) ^ 2 +
        8 * muVal p * (∫ q : unitInterval, |(q : ℝ) - p| ∂(π : Measure unitInterval)) /
          (t : ℝ) ^ 2 +
        4 * (1 / (t : ℝ) ^ 2 + muVal p / (t : ℝ)) * centeredMoment π p 2 +
        4 * (∫ q : unitInterval, |(q : ℝ) - p| ^ 3 ∂(π : Measure unitInterval)) / (t : ℝ) -
        2 * centeredMoment π p 4 / (t : ℝ) := by
    rw [integral_sub hint_0123 h4, integral_add hint_012 h3, integral_add hint_01 h2,
      integral_add h0 h1]
    simp only [f0, f1, f2, f3, f4, integral_const, probReal_univ, smul_eq_mul, one_mul]
    simp_rw [div_eq_mul_inv, mul_assoc, integral_const_mul, integral_mul_const]
    simp only [← centeredMoment_def, ← div_eq_mul_inv]
  rw [hsplit] at hmono
  have hcm : (1 - 2 / (t : ℝ)) * centeredMoment π p 4 =
      centeredMoment π p 4 - 2 * centeredMoment π p 4 / (t : ℝ) := by ring
  linarith

end

end Papers.arxiv_2504_13977
