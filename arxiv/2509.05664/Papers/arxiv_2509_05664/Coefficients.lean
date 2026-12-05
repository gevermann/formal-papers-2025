module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico M. Temme, "Asymptotic analysis of the
   normal inverse Gaussian cumulative distribution", arXiv:2509.05664v2,
   https://arxiv.org/abs/2509.05664. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2509_05664.Defs

/-!
# Series Coefficients, Taylor Remainder Bounds, and Appendix Recurrences

This module proves the Pochhammer identities, binomial Taylor remainder bounds, Maclaurin
expansions, explicit coefficient formulas, Appendix recurrences, and uniform global remainder
bounds from Sections 4–5 of Nico M. Temme, *Asymptotic analysis of the normal inverse Gaussian
cumulative distribution* (`arXiv:2509.05664v2`).

## Main results

* `Papers.arxiv_2509_05664.pochhammer_eq_gamma_div_gamma`: $(a)_k = \Gamma(a + k) / \Gamma(a)$.
* `Papers.arxiv_2509_05664.nigCoeffU_zero`, `nigCoeffU_one`, `nigCoeffU_two`: Eq. (4.3).
* `Papers.arxiv_2509_05664.abs_one_add_rpow_neg_sub_sum_le`,
  `abs_inv_sqrt_one_add_sq_sub_sum_le`, `abs_sqrt_one_add_sq_sub_sum_le`: binomial Taylor bounds.
* `Papers.arxiv_2509_05664.hasSum_nigCoeffU`, `exists_taylor_remainder_bound_nigCoeffU`:
  Eq. (4.1) and uniform global remainder bound.
* `Papers.arxiv_2509_05664.nigKernelG_eq_sub_div`, `inv_sub_sq_mul_sqrt_eq_nigKernelG_add`,
  `nigKernelG_zero`, `neg_nigKernelGZero_mul_denom_mul_nigKernelG`: Eqs. (4.6)–(4.7), (4.9), (5.1).
* `Papers.arxiv_2509_05664.nigCoeffB_two`, `nigCoeffB_succ_of_two_le`,
  `abs_denom_sub_sum_nigCoeffB_le`, `hasSum_nigCoeffB`, `nigCoeffC_eq_neg_div_sum_Icc`,
  `nigCoeffA_zero`, `neg_nigKernelGZero_mul_nigCoeffA_zero`, `nigCoeffA_eq_zero_of_pos`:
  Appendix identities (Eqs. (5.2)–(5.5)).
* `Papers.arxiv_2509_05664.nigCoeffD_zero` through `nigCoeffD_four`: Eq. (4.19).
* `Papers.arxiv_2509_05664.exists_taylor_remainder_bound_nigKernelG`: uniform global remainder
  bound for $g(\sigma, \rho)$ on $w \in [1 / 2, 1]$.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_05664

open Complex Filter MeasureTheory Set
open scoped Topology

/-! ### Section 1: Pochhammer symbol properties -/

/-- Base value $(a)_0 = 1$ (Section 4). -/
theorem pochhammer_zero (a : ℝ) : pochhammer a 0 = 1 := by simp

/-- First value $(a)_1 = a$ (Section 4). -/
theorem pochhammer_one (a : ℝ) : pochhammer a 1 = a := by simp

/-- Right recurrence $(a)_{k+1} = (a)_k (a + k)$ (Section 4). -/
theorem pochhammer_succ (a : ℝ) (k : ℕ) :
    pochhammer a (k + 1) = pochhammer a k * (a + k) := by
  simp [ascPochhammer_succ_right]

/-- Left recurrence $(a)_{k+1} = a (a + 1)_k$ (Section 4). -/
theorem pochhammer_succ_left (a : ℝ) (k : ℕ) :
    pochhammer a (k + 1) = a * pochhammer (a + 1) k := by
  simp [ascPochhammer_succ_left, Polynomial.eval_comp]

/-- Positivity $(a)_k > 0$ for $a > 0$ (Section 4). -/
theorem pochhammer_pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < pochhammer a k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pochhammer_succ]; exact mul_pos ih (by positivity)

/-- Gamma-function representation $(a)_k = \Gamma(a + k) / \Gamma(a)$ for $a > 0$ (Section 4). -/
theorem pochhammer_eq_gamma_div_gamma {a : ℝ} (ha : 0 < a) (k : ℕ) :
    pochhammer a k = Real.Gamma (a + k) / Real.Gamma a := by
  have hΓ : Real.Gamma a ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos ha)
  induction k with
  | zero => simp [hΓ]
  | succ k ih =>
    rw [pochhammer_succ, ih, Nat.cast_add, Nat.cast_one, ← add_assoc,
      Real.Gamma_add_one (by positivity)]
    ring

/-- Recurrence $(1/2)_{k+1} = (1/2)_k (k + 1/2)$ (Section 5, `dkproc`). -/
theorem pochhammer_half_succ (k : ℕ) :
    pochhammer (1 / 2) (k + 1) = pochhammer (1 / 2) k * (k + 1 / 2) := by
  rw [pochhammer_succ]; ring

/-- Recurrence $(-1/2)_{k+1} = (-1/2)_k (k - 1/2)$ (Section 5). -/
theorem pochhammer_neg_half_succ (k : ℕ) :
    pochhammer (-1 / 2) (k + 1) = pochhammer (-1 / 2) k * (k - 1 / 2) := by
  rw [pochhammer_succ]; ring

private theorem pochhammer_half_div_factorial_le_one (k : ℕ) :
    pochhammer (1 / 2) k / (Nat.factorial k : ℝ) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : 0 ≤ pochhammer (1 / 2) k := le_of_lt (pochhammer_pos (by norm_num) k)
    rw [pochhammer_half_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hdiv : ((k : ℝ) + 1 / 2) / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have heq : pochhammer (1 / 2) k * ((k : ℝ) + 1 / 2) / (((k : ℝ) + 1) * k.factorial) =
        (pochhammer (1 / 2) k / k.factorial) * (((k : ℝ) + 1 / 2) / ((k : ℝ) + 1)) := by
      have h1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have h2 : (k.factorial : ℝ) ≠ 0 := by positivity
      field_simp [h1, h2]
    rw [heq]
    nlinarith [div_nonneg hpos (by positivity : (0 : ℝ) ≤ k.factorial),
      div_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1 / 2)
        (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]

private theorem abs_pochhammer_neg_half_div_factorial_le_one (k : ℕ) :
    |pochhammer (-1 / 2) k| / (Nat.factorial k : ℝ) ≤ 1 := by
  cases k with
  | zero => simp
  | succ m =>
    rw [pochhammer_succ_left, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, abs_mul,
      abs_of_neg (by norm_num : (-1 / 2 : ℝ) < 0), abs_of_pos (pochhammer_pos (by norm_num) m),
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hpos : 0 ≤ pochhammer (1 / 2) m := le_of_lt (pochhammer_pos (by norm_num) m)
    have h2 : (1 / 2 : ℝ) / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have heq : -(-1 / 2 : ℝ) * pochhammer (1 / 2) m / (((m : ℝ) + 1) * m.factorial) =
        ((1 / 2 : ℝ) / ((m : ℝ) + 1)) * (pochhammer (1 / 2) m / m.factorial) := by
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
      field_simp [hm1, hmf]
    rw [heq]
    nlinarith [pochhammer_half_div_factorial_le_one m,
      div_nonneg hpos (by positivity : (0 : ℝ) ≤ m.factorial),
      div_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]

/-! ### Section 2: Non-uniform Maclaurin coefficients $u_k(\rho)$ and binomial Taylor bounds -/

/-- Explicit value $u_0(\rho) = -1 / \mathrm{Re}(\rho^2)$ (Eq. (4.3)). -/
theorem nigCoeffU_zero (ρ : ℂ) : nigCoeffU 0 ρ = -1 / (ρ ^ 2).re := by
  simp [nigCoeffU_def, neg_div]

/-- Explicit value $u_1(\rho) = (\mathrm{Re}(\rho^2) - 2) / (2 \mathrm{Re}(\rho^2)^2)$
(Eq. (4.3)). -/
theorem nigCoeffU_one {ρ : ℂ} (hρ : (ρ ^ 2).re ≠ 0) :
    nigCoeffU 1 ρ = ((ρ ^ 2).re - 2) / (2 * (ρ ^ 2).re ^ 2) := by
  simp only [nigCoeffU_def, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    pochhammer_zero, pochhammer_one]
  norm_num; field_simp [hρ]; ring

/-- Explicit value
$u_2(\rho) = -(3 \mathrm{Re}(\rho^2)^2 - 4 \mathrm{Re}(\rho^2) + 8) / (8 \mathrm{Re}(\rho^2)^3)$
(Eq. (4.3)). -/
theorem nigCoeffU_two {ρ : ℂ} (hρ : (ρ ^ 2).re ≠ 0) :
    nigCoeffU 2 ρ =
      -(3 * (ρ ^ 2).re ^ 2 - 4 * (ρ ^ 2).re + 8) / (8 * (ρ ^ 2).re ^ 3) := by
  have hp2 : pochhammer (1 / 2) 2 = 3 / 4 := by
    rw [pochhammer_half_succ, pochhammer_one]; norm_num
  simp only [nigCoeffU_def, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    pochhammer_zero, pochhammer_one, hp2]
  norm_num [Nat.factorial]; field_simp [hρ]; ring

private theorem hasDerivAt_binom_remainder (a : ℝ) (N : ℕ) {t : ℝ} (ht : 0 < 1 + t) :
    HasDerivAt
      (fun x ↦ (1 + x) ^ (-a) -
        ∑ m ∈ Finset.range (N + 1),
          (-1 : ℝ) ^ m * pochhammer a m / (Nat.factorial m : ℝ) * x ^ m)
      (-a * ((1 + t) ^ (-(a + 1)) -
        ∑ m ∈ Finset.range N,
          (-1 : ℝ) ^ m * pochhammer (a + 1) m / (Nat.factorial m : ℝ) * t ^ m)) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ (-a)) (-a * (1 + t) ^ (-(a + 1))) t := by
    have hcomp := (Real.hasDerivAt_rpow_const (p := -a) (Or.inl (ne_of_gt ht))).comp t
      ((hasDerivAt_id t).const_add 1)
    have hval : -a * (1 + t) ^ (-a - 1) * 1 = -a * (1 + t) ^ (-(a + 1)) := by
      rw [mul_one, show (-a - 1 : ℝ) = -(a + 1) by ring]
    rw [hval] at hcomp
    exact hcomp
  have h2 : HasDerivAt
      (fun x ↦ ∑ m ∈ Finset.range (N + 1),
        (-1 : ℝ) ^ m * pochhammer a m / (Nat.factorial m : ℝ) * x ^ m)
      (-a * ∑ m ∈ Finset.range N,
        (-1 : ℝ) ^ m * pochhammer (a + 1) m / (Nat.factorial m : ℝ) * t ^ m) t := by
    have hsum : HasDerivAt
        (fun x ↦ ∑ m ∈ Finset.range (N + 1),
          (-1 : ℝ) ^ m * pochhammer a m / (Nat.factorial m : ℝ) * x ^ m)
        (∑ m ∈ Finset.range (N + 1),
          (-1 : ℝ) ^ m * pochhammer a m / (Nat.factorial m : ℝ) * ((m : ℝ) * t ^ (m - 1))) t :=
      HasDerivAt.fun_sum fun m _ ↦ (hasDerivAt_pow m t).const_mul _
    convert hsum using 1
    rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, mul_zero, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [pochhammer_succ_left, Nat.factorial_succ, Nat.cast_mul, pow_succ, Nat.add_sub_cancel]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hm1]
  convert h1.sub h2 using 1; ring

private theorem abs_binom_succ_le (a : ℝ) (N : ℕ) {u : ℝ} (hu : 0 ≤ u) {C : ℝ}
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) u,
      |(1 + t) ^ (-(a + 1)) - ∑ m ∈ Finset.range N,
        (-1 : ℝ) ^ m * pochhammer (a + 1) m / (Nat.factorial m : ℝ) * t ^ m| ≤ C * t ^ N) :
    |(1 + u) ^ (-a) - ∑ m ∈ Finset.range (N + 1),
      (-1 : ℝ) ^ m * pochhammer a m / (Nat.factorial m : ℝ) * u ^ m| ≤
      |a| * C / ((N : ℝ) + 1) * u ^ (N + 1) := by
  let F : ℝ → ℝ := fun x ↦ (1 + x) ^ (-a) -
    ∑ m ∈ Finset.range (N + 1),
      (-1 : ℝ) ^ m * pochhammer a m / (Nat.factorial m : ℝ) * x ^ m
  let g : ℝ → ℝ := fun x ↦ -a * ((1 + x) ^ (-(a + 1)) -
    ∑ m ∈ Finset.range N,
      (-1 : ℝ) ^ m * pochhammer (a + 1) m / (Nat.factorial m : ℝ) * x ^ m)
  have hF0 : F 0 = 0 := by simp [F, Finset.sum_range_succ']
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) u, HasDerivAt F (g t) t := fun t ht ↦ by
    rw [Set.uIcc_of_le hu] at ht
    exact hasDerivAt_binom_remainder a N (by linarith [ht.1])
  have hgcont : ContinuousOn g (Set.uIcc (0 : ℝ) u) := by
    rw [Set.uIcc_of_le hu]
    refine continuousOn_const.mul (ContinuousOn.sub ?_ ?_)
    · exact (continuousOn_const.add continuousOn_id).rpow_const fun x hx ↦
        Or.inl (by dsimp; linarith [hx.1])
    · exact (by fun_prop : Continuous fun x : ℝ ↦
        ∑ m ∈ Finset.range N,
          (-1 : ℝ) ^ m * pochhammer (a + 1) m / (Nat.factorial m : ℝ) * x ^ m).continuousOn
  have hftc : ∫ t in (0 : ℝ)..u, g t = F u := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hgcont.intervalIntegrable, hF0,
      sub_zero]
  have hle := intervalIntegral.norm_integral_le_of_norm_le (f := g)
    (g := fun t : ℝ ↦ |a| * C * t ^ N) hu
    (ae_of_all _ fun t ht ↦ by
      have ht' := Set.Ioc_subset_Icc_self ht
      rw [Real.norm_eq_abs, show g t = -a * ((1 + t) ^ (-(a + 1)) -
        ∑ m ∈ Finset.range N,
          (-1 : ℝ) ^ m * pochhammer (a + 1) m / (Nat.factorial m : ℝ) * t ^ m) from rfl,
        abs_mul, abs_neg]
      calc |a| * |(1 + t) ^ (-(a + 1)) - _| ≤ |a| * (C * t ^ N) :=
            mul_le_mul_of_nonneg_left (hbound t ht') (abs_nonneg a)
        _ = |a| * C * t ^ N := by ring)
    ((continuous_const.mul (continuous_pow N)).intervalIntegrable (μ := volume) 0 u)
  rw [hftc, Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_pow,
    zero_pow (Nat.succ_ne_zero N), sub_zero] at hle
  exact hle.trans_eq (by ring)

/-- Global binomial Taylor remainder bound on $[0, \infty)$ for $(1 + u)^{-a}$ with $a \ge 0$. -/
theorem abs_one_add_rpow_neg_sub_sum_le {a : ℝ} (ha : 0 ≤ a) (N : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    |(1 + u) ^ (-a) -
      ∑ m ∈ Finset.range N,
        (-1 : ℝ) ^ m * pochhammer a m / (Nat.factorial m : ℝ) * u ^ m| ≤
      pochhammer a N / (Nat.factorial N : ℝ) * u ^ N := by
  induction N generalizing a u with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pochhammer_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_zero, mul_one]
    rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    calc (1 + u) ^ (-a) ≤ (1 + u) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = 1 := Real.rpow_zero _
  | succ N ih =>
    have h := abs_binom_succ_le a N hu (fun t ht ↦ ih (by linarith) ht.1)
    refine h.trans_eq ?_
    rw [abs_of_nonneg ha, pochhammer_succ_left, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
    have hNf : (N.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hN1, hNf]

/-- Global binomial Taylor remainder bound for $(1 + \sigma^2)^{-1/2}$ on $\mathbb{R}$. -/
theorem abs_inv_sqrt_one_add_sq_sub_sum_le (N : ℕ) (σ : ℝ) :
    |1 / Real.sqrt (1 + σ ^ 2) -
      ∑ m ∈ Finset.range N,
        (-1 : ℝ) ^ m * pochhammer (1 / 2) m / (Nat.factorial m : ℝ) * σ ^ (2 * m)| ≤
      pochhammer (1 / 2) N / (Nat.factorial N : ℝ) * σ ^ (2 * N) := by
  have h := abs_one_add_rpow_neg_sub_sum_le (a := 1 / 2) (by norm_num) N (sq_nonneg σ)
  have h1 : (1 + σ ^ 2) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (1 + σ ^ 2) := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, one_div]
  rw [h1] at h
  simpa only [pow_mul] using h

/-- Global binomial Taylor remainder bound for $\sqrt{1 + \sigma^2}$ on $\mathbb{R}$ for
$N \ge 1$. -/
theorem abs_sqrt_one_add_sq_sub_sum_le {N : ℕ} (hN : 1 ≤ N) (σ : ℝ) :
    |Real.sqrt (1 + σ ^ 2) -
      ∑ m ∈ Finset.range N,
        (-1 : ℝ) ^ m * pochhammer (-1 / 2) m / (Nat.factorial m : ℝ) * σ ^ (2 * m)| ≤
      |pochhammer (-1 / 2) N| / (Nat.factorial N : ℝ) * σ ^ (2 * N) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have h := abs_binom_succ_le (-1 / 2) M (sq_nonneg σ) (fun t ht ↦ by
    simpa only [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using
      abs_one_add_rpow_neg_sub_sum_le (a := 1 / 2) (by norm_num) M ht.1)
  have hsqrt : (1 + σ ^ 2) ^ (-(-1 / 2 : ℝ)) = Real.sqrt (1 + σ ^ 2) := by
    rw [show -(-1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  rw [hsqrt] at h
  simp only [← pow_mul] at h
  refine h.trans_eq ?_
  rw [pochhammer_succ_left, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, abs_mul,
    abs_of_pos (pochhammer_pos (by norm_num) M), Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  have hM1 : ((M : ℝ) + 1) ≠ 0 := by positivity
  have hMf : (M.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hM1, hMf]

private theorem sum_mul_sum_eq_cauchy_add (N : ℕ) (f g : ℕ → ℝ) (x : ℝ) :
    (∑ j ∈ Finset.range N, f j * x ^ j) * (∑ m ∈ Finset.range N, g m * x ^ m) =
      (∑ k ∈ Finset.range N, (∑ j ∈ Finset.range (k + 1), f j * g (k - j)) * x ^ k) +
      ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p ↦ N ≤ p.1 + p.2),
        f p.1 * g p.2 * x ^ (p.1 + p.2) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hprod :
      ∑ p ∈ Finset.range N ×ˢ Finset.range N, (f p.1 * x ^ p.1) * (g p.2 * x ^ p.2) =
        ∑ p ∈ Finset.range N ×ˢ Finset.range N, f p.1 * g p.2 * x ^ (p.1 + p.2) :=
    Finset.sum_congr rfl fun p _ ↦ by rw [pow_add]; ring
  rw [hprod, ← Finset.sum_filter_add_sum_filter_not (Finset.range N ×ˢ Finset.range N)
    (fun p ↦ p.1 + p.2 < N)]
  have hnot : (Finset.range N ×ˢ Finset.range N).filter (fun p ↦ ¬p.1 + p.2 < N) =
      (Finset.range N ×ˢ Finset.range N).filter (fun p ↦ N ≤ p.1 + p.2) := by
    ext p; simp [not_lt]
  rw [hnot]; congr 1
  have hsigma :
      ∑ k ∈ Finset.range N, (∑ j ∈ Finset.range (k + 1), f j * g (k - j)) * x ^ k =
        ∑ s ∈ (Finset.range N).sigma (fun k ↦ Finset.range (k + 1)),
          f s.2 * g (s.1 - s.2) * x ^ s.1 := by
    rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_mul _ _ _
  rw [hsigma]
  refine Finset.sum_nbij (fun p ↦ (⟨p.1 + p.2, p.1⟩ : (k : ℕ) × ℕ)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_sigma] at hp ⊢
    exact ⟨hp.2, by omega⟩
  · intro p₁ _ p₂ _ h
    injection h with h1 h2
    have h2' : p₁.1 = p₂.1 := by simpa using h2
    ext <;> omega
  · intro s hs
    rcases s with ⟨k, j⟩
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hs
    refine ⟨(j, k - j), ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    · dsimp only; congr 1; omega
  · intro p _; simp only [Nat.add_sub_cancel_left]

private theorem pow_sq_le_add {σ : ℝ} {N d : ℕ} (h1 : N ≤ d) (h2 : d ≤ 2 * N) :
    (σ ^ 2) ^ d ≤ σ ^ (2 * N) + σ ^ (4 * N) := by
  have h4 : (σ ^ 2) ^ (2 * N) = σ ^ (4 * N) := by rw [← pow_mul]; ring_nf
  have h2N : (σ ^ 2) ^ N = σ ^ (2 * N) := by rw [← pow_mul]
  rw [← h2N, ← h4]
  by_cases hle : σ ^ 2 ≤ 1
  · exact (pow_le_pow_of_le_one (sq_nonneg σ) hle h1).trans
      (le_add_of_nonneg_right (pow_nonneg (sq_nonneg σ) _))
  · exact (pow_le_pow_right₀ (le_of_lt (not_le.1 hle)) h2).trans
      (le_add_of_nonneg_left (pow_nonneg (sq_nonneg σ) _))

private theorem abs_cauchy_tail_le (N : ℕ) {f g Bf Bg : ℕ → ℝ} (σ : ℝ)
    (hf : ∀ j < N, |f j| ≤ Bf j) (hg : ∀ m < N, |g m| ≤ Bg m)
    (hBf : ∀ j < N, 0 ≤ Bf j) (hBg : ∀ m < N, 0 ≤ Bg m) :
    |∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p ↦ N ≤ p.1 + p.2),
      f p.1 * g p.2 * (σ ^ 2) ^ (p.1 + p.2)| ≤
      ((∑ j ∈ Finset.range N, Bf j) * (∑ m ∈ Finset.range N, Bg m)) *
        (σ ^ (2 * N) + σ ^ (4 * N)) := by
  have hσpow : 0 ≤ σ ^ (2 * N) + σ ^ (4 * N) :=
    add_nonneg (by rw [pow_mul]; positivity)
      (by rw [show 4 * N = 2 * (2 * N) by ring, pow_mul]; positivity)
  calc |∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p ↦ N ≤ p.1 + p.2), _|
      ≤ ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p ↦ N ≤ p.1 + p.2),
          |f p.1 * g p.2 * (σ ^ 2) ^ (p.1 + p.2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p ↦ N ≤ p.1 + p.2),
          (Bf p.1 * Bg p.2) * (σ ^ (2 * N) + σ ^ (4 * N)) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (sq_nonneg σ) _)]
        exact mul_le_mul (mul_le_mul (hf p.1 hp.1.1) (hg p.2 hp.1.2) (abs_nonneg _)
          (hBf p.1 hp.1.1)) (pow_sq_le_add hp.2 (by omega)) (pow_nonneg (sq_nonneg σ) _)
          (mul_nonneg (hBf p.1 hp.1.1) (hBg p.2 hp.1.2))
    _ ≤ ∑ p ∈ Finset.range N ×ˢ Finset.range N,
          (Bf p.1 * Bg p.2) * (σ ^ (2 * N) + σ ^ (4 * N)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ ↦ by
          simp only [Finset.mem_product, Finset.mem_range] at hp
          exact mul_nonneg (mul_nonneg (hBf p.1 hp.1) (hBg p.2 hp.2)) hσpow
    _ = ((∑ j ∈ Finset.range N, Bf j) * (∑ m ∈ Finset.range N, Bg m)) *
          (σ ^ (2 * N) + σ ^ (4 * N)) := by
        rw [← Finset.sum_mul, Finset.sum_product, Finset.sum_mul_sum]

private theorem inv_sub_eq_sum_geom_add (N : ℕ) {r x : ℝ} (hr : r ≠ 0) (hxr : x - r ≠ 0) :
    1 / (x - r) = (∑ j ∈ Finset.range N, (-1 / r ^ (j + 1)) * x ^ j) +
      x ^ N / (r ^ N * (x - r)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ih, Finset.sum_range_succ, add_assoc]; congr 1
    have hrN : r ^ N ≠ 0 := pow_ne_zero N hr
    field_simp [hr, hrN, hxr]; ring

/-- Maclaurin expansion
$\frac{1}{(\sigma^2 - \rho^2)\sqrt{1 + \sigma^2}} = \sum_{k=0}^\infty u_k(\rho) \sigma^{2k}$
for $\mathrm{Re}(\rho^2) < 0$, $\sigma^2 < 1$, and $\sigma^2 < -\mathrm{Re}(\rho^2)$
(Eq. (4.1)). -/
theorem hasSum_nigCoeffU {ρ : ℂ} {σ : ℝ} (hρ : (ρ ^ 2).re < 0)
    (hσ1 : σ ^ 2 < 1) (hσρ : σ ^ 2 < -(ρ ^ 2).re) :
    HasSum (fun k ↦ nigCoeffU k ρ * σ ^ (2 * k))
      (1 / ((σ ^ 2 - (ρ ^ 2).re) * Real.sqrt (1 + σ ^ 2))) := by
  set r := (ρ ^ 2).re
  let f : ℕ → ℝ := fun m ↦
    (-1 : ℝ) ^ m * pochhammer (1 / 2) m / (Nat.factorial m : ℝ) * σ ^ (2 * m)
  let g : ℕ → ℝ := fun j ↦ (-1 / r ^ (j + 1)) * σ ^ (2 * j)
  have hf_norm : Summable fun m ↦ ‖f m‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (summable_geometric_of_lt_one (sq_nonneg σ) hσ1)
    rw [Real.norm_eq_abs, show f m = _ from rfl, abs_mul, abs_div, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul, abs_of_pos (pochhammer_pos (by norm_num) m),
      abs_of_pos (by positivity : (0 : ℝ) < m.factorial), pow_mul,
      abs_of_nonneg (pow_nonneg (sq_nonneg σ) m)]
    exact mul_le_of_le_one_left (pow_nonneg (sq_nonneg σ) m)
      (pochhammer_half_div_factorial_le_one m)
  have hf_hasSum : HasSum f (1 / Real.sqrt (1 + σ ^ 2)) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm hf_norm, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg σ) hσ1)) ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    have h1 := abs_inv_sqrt_one_add_sq_sub_sum_le n σ
    have h2 : pochhammer (1 / 2) n / (Nat.factorial n : ℝ) * σ ^ (2 * n) ≤ (σ ^ 2) ^ n := by
      rw [pow_mul]
      exact mul_le_of_le_one_left (pow_nonneg (sq_nonneg σ) n)
        (pochhammer_half_div_factorial_le_one n)
    have h3 : (σ ^ 2) ^ n < ε := by
      simpa [Real.dist_eq, abs_of_nonneg (pow_nonneg (sq_nonneg σ) n)] using hN n hn
    exact lt_of_le_of_lt (h1.trans h2) h3
  have hq_lt : σ ^ 2 / (-r) < 1 := (div_lt_one (by linarith)).2 hσρ
  have hg_norm : Summable fun j ↦ ‖g j‖ := by
    refine ((summable_geometric_of_lt_one (div_nonneg (sq_nonneg σ) (by linarith)) hq_lt).mul_left
      (1 / (-r))).congr fun j ↦ ?_
    rw [Real.norm_eq_abs, show g j = _ from rfl, abs_mul, abs_div, abs_neg, abs_one, abs_pow,
      abs_of_neg hρ, pow_mul, abs_of_nonneg (pow_nonneg (sq_nonneg σ) j), pow_succ', div_pow]
    have hnr : (-r) ≠ 0 := by linarith
    have hnrj : (-r) ^ j ≠ 0 := pow_ne_zero j hnr
    field_simp [hnr, hnrj, ne_of_lt hρ]; rw [pow_succ]; ring
  have hg_hasSum : HasSum g (1 / (σ ^ 2 - r)) := by
    have hgeom := (hasSum_geometric_of_abs_lt_one (r := σ ^ 2 / r) (by
      rw [abs_div, abs_of_nonneg (sq_nonneg σ), abs_of_neg hρ]; exact hq_lt)).mul_left (-1 / r)
    have hval : (-1 / r) * (1 - σ ^ 2 / r)⁻¹ = 1 / (σ ^ 2 - r) := by
      have hsr : σ ^ 2 - r ≠ 0 := by linarith [sq_nonneg σ]
      have hsr' : r - σ ^ 2 ≠ 0 := by linarith [sq_nonneg σ]
      have h1r : 1 - σ ^ 2 / r ≠ 0 := by
        intro h; apply hsr; have := sub_eq_zero.1 h
        have := (div_eq_iff (ne_of_lt hρ)).1 this.symm; linarith
      rw [show 1 - σ ^ 2 / r = (r - σ ^ 2) / r by field_simp [ne_of_lt hρ], inv_div]
      field_simp [ne_of_lt hρ, hsr, hsr']; ring
    rw [hval] at hgeom
    refine hgeom.congr_fun fun j ↦ ?_
    simp only [g, div_pow, pow_succ', pow_mul]
    field_simp [ne_of_lt hρ, pow_ne_zero j (ne_of_lt hρ)]
  have hprod := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
  rw [hf_hasSum.tsum_eq, hg_hasSum.tsum_eq] at hprod
  rw [show 1 / Real.sqrt (1 + σ ^ 2) * (1 / (σ ^ 2 - r)) =
    1 / ((σ ^ 2 - r) * Real.sqrt (1 + σ ^ 2)) by rw [one_div_mul_one_div, mul_comm]] at hprod
  refine hprod.congr_fun fun k ↦ ?_
  rw [nigCoeffU_def, ← Finset.sum_neg_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hpow : σ ^ (2 * m) * σ ^ (2 * (k - m)) = σ ^ (2 * k) := by rw [← pow_add]; congr 1; omega
  simp only [f, g, r]
  have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
  have heq : (-1 : ℝ) ^ m * pochhammer (1 / 2) m / m.factorial * σ ^ (2 * m) *
      (-1 / (ρ ^ 2).re ^ (k - m + 1) * σ ^ (2 * (k - m))) =
      -((-1 : ℝ) ^ m * pochhammer (1 / 2) m / (m.factorial * (ρ ^ 2).re ^ (k - m + 1))) *
        (σ ^ (2 * m) * σ ^ (2 * (k - m))) := by
    field_simp [hmf, pow_ne_zero (k - m + 1) (ne_of_lt hρ)]
  rw [heq, hpow]

/-- Uniform global Taylor remainder bound for the non-uniform Maclaurin expansion (Eq. (4.1)) on
$\mathrm{Re}(\rho^2) \le -1 / 4$ (i.e. $i \rho \ge 1 / 2$). -/
theorem exists_taylor_remainder_bound_nigCoeffU (N : ℕ) :
    ∃ C_N ≥ 0, ∀ (ρ : ℂ) (σ : ℝ), (ρ ^ 2).re ≤ -1 / 4 →
      |1 / ((σ ^ 2 - (ρ ^ 2).re) * Real.sqrt (1 + σ ^ 2)) -
        ∑ k ∈ Finset.range N, nigCoeffU k ρ * σ ^ (2 * k)| ≤
        C_N * (σ ^ (2 * N) + σ ^ (4 * N)) := by
  let A : ℝ := ∑ j ∈ Finset.range N, (4 : ℝ) ^ (j + 1)
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨N * A + 4 ^ (N + 1) + A, by positivity, fun ρ σ hρ ↦ ?_⟩
  set r := (ρ ^ 2).re
  have hr_neg : r < 0 := by linarith
  have hsr_ge : (1 / 4 : ℝ) ≤ σ ^ 2 - r := by linarith [sq_nonneg σ]
  have hinv_r : 1 / |r| ≤ 4 := by
    rw [abs_of_neg hr_neg, div_le_iff₀ (by linarith)]; linarith
  have hinv_sr : 1 / (σ ^ 2 - r) ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  let s : ℕ → ℝ := fun m ↦ (-1 : ℝ) ^ m * pochhammer (1 / 2) m / (Nat.factorial m : ℝ)
  let g : ℕ → ℝ := fun j ↦ -1 / r ^ (j + 1)
  let PS : ℝ := ∑ m ∈ Finset.range N, s m * (σ ^ 2) ^ m
  let PG : ℝ := ∑ j ∈ Finset.range N, g j * (σ ^ 2) ^ j
  let RS : ℝ := 1 / Real.sqrt (1 + σ ^ 2) - PS
  let RG : ℝ := (σ ^ 2) ^ N / (r ^ N * (σ ^ 2 - r))
  have hU_eq : ∑ k ∈ Finset.range N, nigCoeffU k ρ * σ ^ (2 * k) =
      ∑ k ∈ Finset.range N, (∑ m ∈ Finset.range (k + 1), s m * g (k - m)) * (σ ^ 2) ^ k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [nigCoeffU_def, pow_mul, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [s, g, r]
    have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hmf, pow_ne_zero (k - m + 1) (ne_of_lt hr_neg)]
  set E1 : ℝ := ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p ↦ N ≤ p.1 + p.2),
      s p.1 * g p.2 * (σ ^ 2) ^ (p.1 + p.2)
  have hdiff : 1 / ((σ ^ 2 - r) * Real.sqrt (1 + σ ^ 2)) -
      ∑ k ∈ Finset.range N, nigCoeffU k ρ * σ ^ (2 * k) =
      E1 + RG * (1 / Real.sqrt (1 + σ ^ 2)) + PG * RS := by
    have hG := inv_sub_eq_sum_geom_add N (ne_of_lt hr_neg) (by linarith : σ ^ 2 - r ≠ 0)
    have hsplit : 1 / ((σ ^ 2 - r) * Real.sqrt (1 + σ ^ 2)) =
        (1 / Real.sqrt (1 + σ ^ 2)) * (1 / (σ ^ 2 - r)) := by
      rw [one_div_mul_one_div, mul_comm]
    rw [hsplit, hU_eq, hG, show 1 / Real.sqrt (1 + σ ^ 2) = PS + RS by ring,
      mul_add, add_mul (a := PS), sum_mul_sum_eq_cauchy_add N s g (σ ^ 2)]
    ring
  have hs_le : ∀ m, |s m| ≤ 1 := fun m ↦ by
    have hp : 0 < pochhammer (1 / 2) m := pochhammer_pos (by norm_num) m
    have hmf : (0 : ℝ) < m.factorial := by positivity
    simp only [s, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hp, abs_of_pos hmf]
    exact pochhammer_half_div_factorial_le_one m
  have hg_le : ∀ j, |g j| ≤ (4 : ℝ) ^ (j + 1) := fun j ↦ by
    simp only [g, abs_div, abs_neg, abs_one, abs_pow, ← one_div_pow]
    exact pow_le_pow_left₀ (by positivity) hinv_r (j + 1)
  have hE1 : |E1| ≤ (N * A) * (σ ^ (2 * N) + σ ^ (4 * N)) := by
    have h := abs_cauchy_tail_le N σ (fun m _ ↦ hs_le m) (fun j _ ↦ hg_le j)
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ by positivity)
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, A] using h
  have hRG : |RG * (1 / Real.sqrt (1 + σ ^ 2))| ≤ 4 ^ (N + 1) * (σ ^ (2 * N) + σ ^ (4 * N)) := by
    have hinv_sqrt : |1 / Real.sqrt (1 + σ ^ 2)| ≤ 1 := by
      rw [abs_of_pos (by positivity), div_le_one (by positivity)]
      exact Real.one_le_sqrt.2 (by linarith [sq_nonneg σ])
    have hRG_le : |RG| ≤ 4 ^ (N + 1) * σ ^ (2 * N) := by
      simp only [RG, abs_div, abs_mul, abs_pow, abs_of_nonneg (sq_nonneg σ),
        abs_of_pos (by linarith : 0 < σ ^ 2 - r)]
      rw [← pow_mul]
      have hsrne : σ ^ 2 - r ≠ 0 := by linarith
      have heq : σ ^ (2 * N) / (|r| ^ N * (σ ^ 2 - r)) =
          (1 / |r|) ^ N * (1 / (σ ^ 2 - r)) * σ ^ (2 * N) := by
        rw [one_div_pow]; field_simp [pow_ne_zero N (abs_ne_zero.2 (ne_of_lt hr_neg)), hsrne]
      rw [heq, pow_succ]
      have h1 : (1 / |r|) ^ N ≤ 4 ^ N := pow_le_pow_left₀ (by positivity) hinv_r N
      have h2 : (1 / |r|) ^ N * (1 / (σ ^ 2 - r)) ≤ 4 ^ N * 4 :=
        mul_le_mul h1 hinv_sr (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right h2 (by rw [pow_mul]; positivity)
    rw [abs_mul]
    calc |RG| * |1 / Real.sqrt (1 + σ ^ 2)| ≤ (4 ^ (N + 1) * σ ^ (2 * N)) * 1 :=
          mul_le_mul hRG_le hinv_sqrt (abs_nonneg _) (by rw [pow_mul]; positivity)
      _ ≤ 4 ^ (N + 1) * (σ ^ (2 * N) + σ ^ (4 * N)) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right
              (by rw [show 4 * N = 2 * (2 * N) by ring, pow_mul]; positivity)) (by positivity)
  have hRS : |RS| ≤ σ ^ (2 * N) := by
    have h := abs_inv_sqrt_one_add_sq_sub_sum_le N σ
    have hPS : PS = ∑ m ∈ Finset.range N, s m * σ ^ (2 * m) :=
      Finset.sum_congr rfl fun m _ ↦ by rw [← pow_mul]
    rw [← hPS] at h
    exact h.trans (mul_le_of_le_one_left (by rw [pow_mul]; positivity)
      (pochhammer_half_div_factorial_le_one N))
  have hPGRS : |PG * RS| ≤ A * (σ ^ (2 * N) + σ ^ (4 * N)) := by
    rw [abs_mul]
    calc |PG| * |RS|
        ≤ (∑ j ∈ Finset.range N, |g j * (σ ^ 2) ^ j|) * σ ^ (2 * N) :=
          mul_le_mul (Finset.abs_sum_le_sum_abs _ _) hRS (abs_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      _ = ∑ j ∈ Finset.range N, |g j| * (σ ^ 2) ^ (j + N) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [abs_mul, abs_of_nonneg (pow_nonneg (sq_nonneg σ) j), pow_add, ← pow_mul]; ring
      _ ≤ ∑ j ∈ Finset.range N, (4 : ℝ) ^ (j + 1) * (σ ^ (2 * N) + σ ^ (4 * N)) :=
          Finset.sum_le_sum fun j hj ↦ mul_le_mul (hg_le j)
            (pow_sq_le_add (by omega) (by have := Finset.mem_range.1 hj; omega))
            (pow_nonneg (sq_nonneg σ) _) (by positivity)
      _ = A * (σ ^ (2 * N) + σ ^ (4 * N)) := by rw [← Finset.sum_mul]
  rw [hdiff]
  calc |E1 + RG * (1 / Real.sqrt (1 + σ ^ 2)) + PG * RS|
      ≤ |E1 + RG * (1 / Real.sqrt (1 + σ ^ 2))| + |PG * RS| := abs_add_le _ _
    _ ≤ |E1| + |RG * (1 / Real.sqrt (1 + σ ^ 2))| + |PG * RS| := by
        gcongr; exact abs_add_le _ _
    _ ≤ (N * A + 4 ^ (N + 1) + A) * (σ ^ (2 * N) + σ ^ (4 * N)) := by linarith

/-! ### Section 3: Regularized kernel $g(\sigma, \rho)$ and Section 5 Appendix -/

private theorem nigW_sq {ρ : ℂ} (hw : 0 < nigW ρ) : nigW ρ ^ 2 = 1 + (ρ ^ 2).re := by
  have hpos : 0 < 1 + (ρ ^ 2).re := by
    by_contra h; push Not at h
    linarith [show nigW ρ = 0 by rw [nigW_def, Real.sqrt_eq_zero_of_nonpos h]]
  rw [nigW_def, Real.sq_sqrt (le_of_lt hpos)]

/-- Rationalized difference identity for $g(\sigma, \rho)$ (first line of Eq. (4.7)). -/
theorem nigKernelG_eq_sub_div {σ : ℝ} {ρ : ℂ} (hw : 0 < nigW ρ)
    (hσ : σ ^ 2 ≠ (ρ ^ 2).re) :
    nigKernelG σ ρ =
      1 / (σ ^ 2 - (ρ ^ 2).re) * (1 / Real.sqrt (1 + σ ^ 2) - 1 / nigW ρ) := by
  have hA : 0 < Real.sqrt (1 + σ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hdiff : σ ^ 2 - (ρ ^ 2).re =
      (Real.sqrt (1 + σ ^ 2) - nigW ρ) * (Real.sqrt (1 + σ ^ 2) + nigW ρ) := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 1 + σ ^ 2 by positivity), nigW_sq hw]
  have hsum_ne : Real.sqrt (1 + σ ^ 2) + nigW ρ ≠ 0 := by linarith
  rw [nigKernelG_def]
  field_simp [sub_ne_zero.2 hσ, ne_of_gt hA, ne_of_gt hw, hsum_ne]
  nlinarith [hdiff]

/-- Pole decomposition of the canonical integrand (Eq. (4.6)). -/
theorem inv_sub_sq_mul_sqrt_eq_nigKernelG_add {σ : ℝ} {ρ : ℂ} (hw : 0 < nigW ρ)
    (hσ : σ ^ 2 ≠ (ρ ^ 2).re) :
    1 / ((σ ^ 2 - (ρ ^ 2).re) * Real.sqrt (1 + σ ^ 2)) =
      nigKernelG σ ρ + 1 / ((σ ^ 2 - (ρ ^ 2).re) * nigW ρ) := by
  rw [nigKernelG_eq_sub_div hw hσ]
  have hA : 0 < Real.sqrt (1 + σ ^ 2) := Real.sqrt_pos.2 (by positivity)
  field_simp [sub_ne_zero.2 hσ, ne_of_gt hA, ne_of_gt hw]; ring

/-- Value of the regularized kernel at the saddle point $\sigma = 0$
(Eq. (4.9)). -/
theorem nigKernelG_zero (ρ : ℂ) : nigKernelG 0 ρ = nigKernelGZero ρ := by
  simp [nigKernelG_def, nigKernelGZero_def]

/-- Reciprocal identity for $g(\sigma, \rho) / g(0, \rho)$ (Eq. (5.1)). -/
theorem neg_nigKernelGZero_mul_denom_mul_nigKernelG {σ : ℝ} {ρ : ℂ} (hw : 0 < nigW ρ) :
    -nigKernelGZero ρ * (nigW ρ * (1 + σ ^ 2) + nigW ρ ^ 2 * Real.sqrt (1 + σ ^ 2)) *
      (nigKernelG σ ρ / nigKernelGZero ρ) = 1 := by
  have hA : 0 < Real.sqrt (1 + σ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hG0 : nigKernelGZero ρ ≠ 0 := by
    rw [nigKernelGZero_def]; exact div_ne_zero (by norm_num) (by positivity)
  have hD : nigW ρ * (1 + σ ^ 2) + nigW ρ ^ 2 * Real.sqrt (1 + σ ^ 2) =
      Real.sqrt (1 + σ ^ 2) * nigW ρ * (Real.sqrt (1 + σ ^ 2) + nigW ρ) := by
    linear_combination -nigW ρ * Real.sq_sqrt (show (0 : ℝ) ≤ 1 + σ ^ 2 by positivity)
  have hDne : Real.sqrt (1 + σ ^ 2) * nigW ρ * (Real.sqrt (1 + σ ^ 2) + nigW ρ) ≠ 0 := by
    positivity
  rw [hD, nigKernelG_def]
  field_simp [hG0, hDne]

/-- Explicit value $b_2(w) = -w^2 / 8$ (Section 5, `dkproc`). -/
theorem nigCoeffB_two (w : ℝ) : nigCoeffB 2 w = -w ^ 2 / 8 := by
  have hp : pochhammer (-1 / 2) 2 = -1 / 4 := by
    rw [pochhammer_neg_half_succ, pochhammer_one]; norm_num
  rw [nigCoeffB_add_two 0 w, hp]; norm_num [Nat.factorial]; ring

/-- Recurrence $b_{k+1}(w) = -(k - 1/2) b_k(w) / (k + 1)$ for $k \ge 2$ (Section 5, `dkproc`). -/
theorem nigCoeffB_succ_of_two_le {k : ℕ} (hk : 2 ≤ k) (w : ℝ) :
    nigCoeffB (k + 1) w = -(k - 1 / 2 : ℝ) * nigCoeffB k w / (k + 1 : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h1 : m + 2 + 1 = (m + 1) + 2 := by omega
  have hfac : ((Nat.factorial (m + 2) : ℝ)) ≠ 0 := by positivity
  have hm3 : ((m : ℝ) + 2 + 1) ≠ 0 := by positivity
  rw [h1, nigCoeffB_add_two (m + 1) w, nigCoeffB_add_two m w, ← h1,
    pochhammer_neg_half_succ (m + 2), pow_succ, Nat.factorial_succ]
  push_cast
  field_simp [hfac, hm3]; ring

/-- Global Taylor remainder bound for the denominator series
$w(1 + \sigma^2) + w^2 \sqrt{1 + \sigma^2} \approx \sum_{k=0}^{N-1} b_k(w) \sigma^{2k}$
for $N \ge 2$ (Section 5, Eqs. (5.1)–(5.3)). -/
theorem abs_denom_sub_sum_nigCoeffB_le {N : ℕ} (hN : 2 ≤ N) (w σ : ℝ) :
    |(w * (1 + σ ^ 2) + w ^ 2 * Real.sqrt (1 + σ ^ 2)) -
      ∑ k ∈ Finset.range N, nigCoeffB k w * σ ^ (2 * k)| ≤
      |nigCoeffB N w| * σ ^ (2 * N) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hsum_eq :
      ∑ k ∈ Finset.range (M + 2), nigCoeffB k w * σ ^ (2 * k) =
        w * (1 + σ ^ 2) + w ^ 2 * ∑ m ∈ Finset.range (M + 2),
          (-1 : ℝ) ^ m * pochhammer (-1 / 2) m / (Nat.factorial m : ℝ) * σ ^ (2 * m) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ',
      Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [nigCoeffB_zero, pochhammer_zero, Nat.factorial_zero, Nat.cast_one,
      mul_zero, pow_zero, mul_one, div_one, zero_add]
    have hb1 : nigCoeffB 1 w = w + 1 / 2 * w ^ 2 := nigCoeffB_one w
    have hp1 : pochhammer (-1 / 2) 1 = -1 / 2 := pochhammer_one _
    have htail : ∑ k ∈ Finset.range M, nigCoeffB (k + 1 + 1) w * σ ^ (2 * (k + 1 + 1)) =
        w ^ 2 * ∑ m ∈ Finset.range M, (-1 : ℝ) ^ (m + 1 + 1) * pochhammer (-1 / 2) (m + 1 + 1) /
          (Nat.factorial (m + 1 + 1) : ℝ) * σ ^ (2 * (m + 1 + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show k + 1 + 1 = k + 2 from rfl, nigCoeffB_add_two]; ring
    rw [hb1, hp1, htail]; norm_num [Nat.factorial]; ring
  rw [hsum_eq, show (w * (1 + σ ^ 2) + w ^ 2 * Real.sqrt (1 + σ ^ 2)) - _ =
    w ^ 2 * (Real.sqrt (1 + σ ^ 2) - ∑ m ∈ Finset.range (M + 2),
      (-1 : ℝ) ^ m * pochhammer (-1 / 2) m / (Nat.factorial m : ℝ) * σ ^ (2 * m)) by ring,
    abs_mul, abs_of_nonneg (sq_nonneg w)]
  calc w ^ 2 * |Real.sqrt (1 + σ ^ 2) - _|
      ≤ w ^ 2 * (|pochhammer (-1 / 2) (M + 2)| / (Nat.factorial (M + 2) : ℝ) *
          σ ^ (2 * (M + 2))) :=
        mul_le_mul_of_nonneg_left (abs_sqrt_one_add_sq_sub_sum_le (by omega) σ) (sq_nonneg w)
    _ = |nigCoeffB (M + 2) w| * σ ^ (2 * (M + 2)) := by
        rw [nigCoeffB_add_two, abs_div, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg w), abs_pow,
          abs_neg, abs_one, one_pow, mul_one,
          abs_of_pos (by positivity : (0 : ℝ) < (Nat.factorial (M + 2) : ℝ))]
        ring

private theorem abs_nigCoeffB_add_two_le (m : ℕ) (w : ℝ) : |nigCoeffB (m + 2) w| ≤ w ^ 2 := by
  rw [nigCoeffB_add_two, abs_div, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg w), abs_pow,
    abs_neg, abs_one, one_pow, mul_one,
    abs_of_pos (by positivity : (0 : ℝ) < (Nat.factorial (m + 2) : ℝ)), mul_div_assoc]
  exact mul_le_of_le_one_right (sq_nonneg w) (abs_pochhammer_neg_half_div_factorial_le_one _)

/-- Power series expansion of the denominator $w(1 + \sigma^2) + w^2 \sqrt{1 + \sigma^2}$
for $|\sigma| < 1$ (Section 5, Eqs. (5.1)–(5.3)). -/
theorem hasSum_nigCoeffB (w : ℝ) {σ : ℝ} (hσ : |σ| < 1) :
    HasSum (fun k ↦ nigCoeffB k w * σ ^ (2 * k))
      (w * (1 + σ ^ 2) + w ^ 2 * Real.sqrt (1 + σ ^ 2)) := by
  have hσ2 : σ ^ 2 < 1 := by nlinarith [abs_lt.mp hσ]
  have hnorm : Summable fun k ↦ ‖nigCoeffB k w * σ ^ (2 * k)‖ := by
    refine (summable_nat_add_iff 2).1 (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun m ↦ ?_) ((summable_geometric_of_lt_one (sq_nonneg σ) hσ2).mul_left (w ^ 2)))
    rw [Real.norm_eq_abs, abs_mul, pow_mul, abs_of_nonneg (pow_nonneg (sq_nonneg σ) (m + 2))]
    exact mul_le_mul (abs_nigCoeffB_add_two_le m w)
      (pow_le_pow_of_le_one (sq_nonneg σ) (le_of_lt hσ2) (by omega))
      (pow_nonneg (sq_nonneg σ) _) (sq_nonneg w)
  rw [hasSum_iff_tendsto_nat_of_summable_norm hnorm, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg σ) hσ2).const_mul (w ^ 2 + 1))) ε hε
  refine ⟨max N 2, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  have hn2 : 2 ≤ n := le_trans (le_max_right N 2) hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn2
  have h1 := abs_denom_sub_sum_nigCoeffB_le (N := m + 2) (by omega) w σ
  have h3 : |nigCoeffB (m + 2) w| * σ ^ (2 * (m + 2)) ≤ (w ^ 2 + 1) * (σ ^ 2) ^ (m + 2) := by
    rw [pow_mul]
    exact mul_le_mul_of_nonneg_right ((abs_nigCoeffB_add_two_le m w).trans (by linarith))
      (pow_nonneg (sq_nonneg σ) _)
  have h4 : (w ^ 2 + 1) * (σ ^ 2) ^ (m + 2) < ε := by
    have hN' := hN (m + 2) (le_trans (le_max_left N 2) hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN'
    exact hN'
  exact lt_of_le_of_lt (h1.trans h3) h4

/-- Recursive relation $c_k(w) = -\frac{1}{b_0(w)} \sum_{j=1}^k b_j(w) c_{k-j}(w)$ for $k \ge 1$
(Eq. (5.5)). -/
theorem nigCoeffC_eq_neg_div_sum_Icc {k : ℕ} (hk : 1 ≤ k) (w : ℝ) :
    nigCoeffC k w =
      -(1 / nigCoeffB 0 w) *
        ∑ j ∈ Finset.Icc 1 k, nigCoeffB j w * nigCoeffC (k - j) w := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [nigCoeffC_succ, Fin.sum_univ_eq_sum_range (fun m ↦ nigCoeffB (n + 1 - m) w * nigCoeffC m w)]
  congr 1
  refine Finset.sum_nbij (fun m ↦ n + 1 - m) ?_ ?_ ?_ ?_
  · intro m hm; simp only [Finset.mem_range, Finset.mem_Icc] at hm ⊢; omega
  · intro m₁ hm₁ m₂ hm₂ h
    simp only [Finset.mem_coe, Finset.mem_range] at hm₁ hm₂; dsimp only at h; omega
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_Icc] at hj
    exact ⟨n + 1 - j, by simp only [Finset.mem_coe, Finset.mem_range]; omega,
      by dsimp only; omega⟩
  · intro m hm; simp only [Finset.mem_range] at hm; congr 2; omega

/-- Initial Cauchy-product coefficient $a_0(w) = w + w^2$ (Section 5, Eq. (5.4)). -/
theorem nigCoeffA_zero (w : ℝ) : nigCoeffA 0 w = w + w ^ 2 := by
  simp [nigCoeffA_def]

/-- Normalization $-g(0, \rho) a_0(w) = 1$ for $w = \mathrm{nigW}\,\rho > 0$ (Eq. (5.4)). -/
theorem neg_nigKernelGZero_mul_nigCoeffA_zero {ρ : ℂ} (hw : 0 < nigW ρ) :
    -nigKernelGZero ρ * nigCoeffA 0 (nigW ρ) = 1 := by
  rw [nigKernelGZero_def, nigCoeffA_zero]
  have hne : nigW ρ * (1 + nigW ρ) ≠ 0 := by positivity
  field_simp [hne]

/-- Vanishing of higher Cauchy-product coefficients $a_k(w) = 0$ for $k \ge 1$ and $w > 0$
(Eq. (5.4)). -/
theorem nigCoeffA_eq_zero_of_pos {k : ℕ} (hk : 1 ≤ k) {w : ℝ} (hw : 0 < w) :
    nigCoeffA k w = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [nigCoeffA_def, Finset.sum_range_succ']
  have hsum :
      ∑ j ∈ Finset.range (n + 1), nigCoeffB (j + 1) w * nigCoeffC (n + 1 - (j + 1)) w =
        ∑ j ∈ Finset.Icc 1 (n + 1), nigCoeffB j w * nigCoeffC (n + 1 - j) w := by
    refine Finset.sum_nbij (fun j ↦ j + 1) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
    · intro j₁ _ j₂ _ h; dsimp only at h; omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_Icc] at hj
      exact ⟨j - 1, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩
    · intro _ _; rfl
  rw [hsum, Nat.sub_zero, nigCoeffC_eq_neg_div_sum_Icc (by omega) w]
  have hb0 : nigCoeffB 0 w ≠ 0 := by rw [nigCoeffB_zero]; positivity
  field_simp [hb0]; ring

/-! ### Explicit formulas for $d_0, d_1, d_2, d_3, d_4$ (Eq. (4.19)) -/

private theorem nigCoeffB_three (w : ℝ) : nigCoeffB 3 w = w ^ 2 / 16 := by
  rw [nigCoeffB_succ_of_two_le (k := 2) (by omega), nigCoeffB_two]; ring

private theorem nigCoeffB_four (w : ℝ) : nigCoeffB 4 w = -5 * w ^ 2 / 128 := by
  rw [nigCoeffB_succ_of_two_le (k := 3) (by omega), nigCoeffB_three]; ring

private theorem nigCoeffC_one {w : ℝ} (hw : 0 < w) :
    nigCoeffC 1 w = -(w + 2) / (2 * (w + 1)) := by
  rw [nigCoeffC_eq_neg_div_sum_Icc (by omega), Finset.Icc_self, Finset.sum_singleton]
  simp only [Nat.sub_self, nigCoeffB_one, nigCoeffB_zero, nigCoeffC_zero, mul_one]
  have hw1 : w + 1 ≠ 0 := by linarith
  have hb0 : w + w ^ 2 ≠ 0 := by positivity
  field_simp [ne_of_gt hw, hw1, hb0]; ring

private theorem nigCoeffC_two {w : ℝ} (hw : 0 < w) :
    nigCoeffC 2 w = (3 * w ^ 2 + 9 * w + 8) / (8 * (w + 1) ^ 2) := by
  rw [nigCoeffC_eq_neg_div_sum_Icc (by omega), Finset.sum_Icc_succ_top (by omega),
    Finset.Icc_self, Finset.sum_singleton]
  have hb2 : nigCoeffB (1 + 1) w = -w ^ 2 / 8 := nigCoeffB_two w
  simp only [Nat.sub_self, Nat.reduceSub, hb2, nigCoeffB_one, nigCoeffB_zero,
    nigCoeffC_zero, nigCoeffC_one hw]
  have hw1 : w + 1 ≠ 0 := by linarith
  have hb0 : w + w ^ 2 ≠ 0 := by positivity
  field_simp [ne_of_gt hw, hw1, hb0]; ring

private theorem nigCoeffC_three {w : ℝ} (hw : 0 < w) :
    nigCoeffC 3 w = -(5 * w ^ 3 + 20 * w ^ 2 + 29 * w + 16) / (16 * (w + 1) ^ 3) := by
  rw [nigCoeffC_eq_neg_div_sum_Icc (by omega), Finset.sum_Icc_succ_top (by omega),
    Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton]
  have hb2 : nigCoeffB (1 + 1) w = -w ^ 2 / 8 := nigCoeffB_two w
  have hb3 : nigCoeffB (2 + 1) w = w ^ 2 / 16 := nigCoeffB_three w
  simp only [Nat.sub_self, Nat.reduceSub, hb3, hb2, nigCoeffB_one,
    nigCoeffB_zero, nigCoeffC_zero, nigCoeffC_one hw, nigCoeffC_two hw]
  have hw1 : w + 1 ≠ 0 := by linarith
  have hb0 : w + w ^ 2 ≠ 0 := by positivity
  field_simp [ne_of_gt hw, hw1, hb0]; ring

private theorem nigCoeffC_four {w : ℝ} (hw : 0 < w) :
    nigCoeffC 4 w =
      (35 * w ^ 4 + 175 * w ^ 3 + 345 * w ^ 2 + 325 * w + 128) / (128 * (w + 1) ^ 4) := by
  rw [nigCoeffC_eq_neg_div_sum_Icc (by omega), Finset.sum_Icc_succ_top (by omega),
    Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), Finset.Icc_self,
    Finset.sum_singleton]
  have hb2 : nigCoeffB (1 + 1) w = -w ^ 2 / 8 := nigCoeffB_two w
  have hb3 : nigCoeffB (2 + 1) w = w ^ 2 / 16 := nigCoeffB_three w
  have hb4 : nigCoeffB (3 + 1) w = -5 * w ^ 2 / 128 := nigCoeffB_four w
  simp only [Nat.sub_self, Nat.reduceSub, hb4, hb3, hb2,
    nigCoeffB_one, nigCoeffB_zero, nigCoeffC_zero, nigCoeffC_one hw, nigCoeffC_two hw,
    nigCoeffC_three hw]
  have hw1 : w + 1 ≠ 0 := by linarith
  have hb0 : w + w ^ 2 ≠ 0 := by positivity
  field_simp [ne_of_gt hw, hw1, hb0]; ring

/-- Explicit value $d_0(w) = 1$ (Eq. (4.19)). -/
theorem nigCoeffD_zero (w : ℝ) : nigCoeffD 0 w = 1 := by simp

/-- Explicit value $d_1(w) = -(w + 2) / (4 (w + 1))$ (Eq. (4.19)). -/
theorem nigCoeffD_one {w : ℝ} (hw : 0 < w) :
    nigCoeffD 1 w = -(w + 2) / (4 * (w + 1)) := by
  rw [nigCoeffD_def, nigCoeffC_one hw, pochhammer_one]
  have hw1 : w + 1 ≠ 0 := by linarith
  field_simp [hw1]; ring

/-- Explicit value $d_2(w) = 3 (3 w^2 + 9 w + 8) / (32 (w + 1)^2)$
(Eq. (4.19)). -/
theorem nigCoeffD_two {w : ℝ} (hw : 0 < w) :
    nigCoeffD 2 w = 3 * (3 * w ^ 2 + 9 * w + 8) / (32 * (w + 1) ^ 2) := by
  have hp : pochhammer (1 / 2) 2 = 3 / 4 := by
    rw [pochhammer_half_succ, pochhammer_one]; norm_num
  rw [nigCoeffD_def, nigCoeffC_two hw, hp]
  have hw1 : w + 1 ≠ 0 := by linarith
  field_simp [hw1]; ring

/-- Explicit value $d_3(w) = -15 (5 w^3 + 20 w^2 + 29 w + 16) / (128 (w + 1)^3)$
(Eq. (4.19)). -/
theorem nigCoeffD_three {w : ℝ} (hw : 0 < w) :
    nigCoeffD 3 w = -15 * (5 * w ^ 3 + 20 * w ^ 2 + 29 * w + 16) / (128 * (w + 1) ^ 3) := by
  have hp : pochhammer (1 / 2) 3 = 15 / 8 := by
    rw [pochhammer_half_succ, pochhammer_half_succ, pochhammer_one]; norm_num
  rw [nigCoeffD_def, nigCoeffC_three hw, hp]
  have hw1 : w + 1 ≠ 0 := by linarith
  field_simp [hw1]; ring

/-- Explicit value $d_4(w) = 105 (35 w^4 + 175 w^3 + 345 w^2 + 325 w + 128) / (2048 (w + 1)^4)$
(Eq. (4.19)). -/
theorem nigCoeffD_four {w : ℝ} (hw : 0 < w) :
    nigCoeffD 4 w =
      105 * (35 * w ^ 4 + 175 * w ^ 3 + 345 * w ^ 2 + 325 * w + 128) /
        (2048 * (w + 1) ^ 4) := by
  have hp : pochhammer (1 / 2) 4 = 105 / 16 := by
    rw [pochhammer_half_succ, pochhammer_half_succ, pochhammer_half_succ, pochhammer_one]
    norm_num
  rw [nigCoeffD_def, nigCoeffC_four hw, hp]
  have hw1 : w + 1 ≠ 0 := by linarith
  field_simp [hw1]; ring

/-! ### Global Taylor remainder bound for $g(\sigma, \rho)$ -/

private theorem abs_nigCoeffB_le_two (j : ℕ) {w : ℝ} (hw1 : 1 / 2 ≤ w) (hw2 : w ≤ 1) :
    |nigCoeffB j w| ≤ 2 := by
  match j with
  | 0 => rw [nigCoeffB_zero, abs_of_nonneg (by nlinarith)]; nlinarith
  | 1 => rw [nigCoeffB_one, abs_of_nonneg (by nlinarith)]; nlinarith
  | m + 2 => exact (abs_nigCoeffB_add_two_le m w).trans (by nlinarith)

private theorem geom_sum_four (n : ℕ) :
    3 * ∑ j ∈ Finset.range (n + 1), (4 : ℝ) ^ j = (4 : ℝ) ^ (n + 1) - 1 := by
  induction n with
  | zero => simp; norm_num
  | succ n ihn => rw [Finset.sum_range_succ, mul_add, ihn, pow_succ]; ring

private theorem abs_nigCoeffC_le_four_pow (m : ℕ) {w : ℝ} (hw1 : 1 / 2 ≤ w) (hw2 : w ≤ 1) :
    |nigCoeffC m w| ≤ (4 : ℝ) ^ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ k =>
      rw [nigCoeffC_succ, abs_mul, abs_neg, abs_div, abs_one]
      have hb0_ge : (3 / 4 : ℝ) ≤ nigCoeffB 0 w := by rw [nigCoeffB_zero]; nlinarith
      have hinv : 1 / |nigCoeffB 0 w| ≤ 4 / 3 := by
        rw [abs_of_pos (by linarith), div_le_iff₀ (by linarith)]; linarith
      have hsum_le :
          |∑ j : Fin (k + 1), nigCoeffB (k + 1 - (j : ℕ)) w * nigCoeffC (j : ℕ) w| ≤
            2 * ∑ j ∈ Finset.range (k + 1), (4 : ℝ) ^ j := by
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ nigCoeffB (k + 1 - j) w * nigCoeffC j w),
          Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul (abs_nigCoeffB_le_two _ hw1 hw2) (ih j (Finset.mem_range.mp hj))
          (abs_nonneg _) (by norm_num)
      have hgeom := geom_sum_four k
      have hsum4 : |∑ j : Fin (k + 1), _| ≤ 2 * ((4 : ℝ) ^ (k + 1) / 3) :=
        hsum_le.trans (by linarith)
      calc 1 / |nigCoeffB 0 w| * |∑ j : Fin (k + 1), _|
          ≤ (4 / 3) * (2 * ((4 : ℝ) ^ (k + 1) / 3)) :=
            mul_le_mul hinv hsum4 (abs_nonneg _) (by norm_num)
        _ ≤ (4 : ℝ) ^ (k + 1) := by
            have : (0 : ℝ) ≤ (4 : ℝ) ^ (k + 1) := by positivity
            linarith

private theorem nigKernelG_eq_neg_inv_denom (σ : ℝ) (ρ : ℂ) :
    nigKernelG σ ρ = -1 / (nigW ρ * (1 + σ ^ 2) + nigW ρ ^ 2 * Real.sqrt (1 + σ ^ 2)) := by
  rw [nigKernelG_def]; congr 1
  linear_combination nigW ρ * Real.sq_sqrt (show (0 : ℝ) ≤ 1 + σ ^ 2 by positivity)

/-- Uniform global Taylor remainder bound for the regularized kernel $g(\sigma, \rho)$ on
$1 / 2 \le \mathrm{nigW}\,\rho \le 1$ (used for Eq. (4.10) and Theorem 4.1). -/
theorem exists_taylor_remainder_bound_nigKernelG (N : ℕ) :
    ∃ C_N ≥ 0, ∀ (ρ : ℂ) (σ : ℝ), 1 / 2 ≤ nigW ρ → nigW ρ ≤ 1 →
      |nigKernelG σ ρ -
        nigKernelGZero ρ * ∑ k ∈ Finset.range N, nigCoeffC k (nigW ρ) * σ ^ (2 * k)| ≤
        C_N * (σ ^ (2 * N) + σ ^ (4 * N)) := by
  match N with
  | 0 =>
    refine ⟨4 / 3, by norm_num, fun ρ σ hw1 _ ↦ ?_⟩
    have hA : 1 ≤ Real.sqrt (1 + σ ^ 2) := Real.one_le_sqrt.2 (by linarith [sq_nonneg σ])
    have hD_ge : (3 / 4 : ℝ) ≤
        nigW ρ * (1 + σ ^ 2) + nigW ρ ^ 2 * Real.sqrt (1 + σ ^ 2) := by
      nlinarith [sq_nonneg σ, sq_nonneg (nigW ρ)]
    rw [Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero, mul_zero, pow_zero,
      nigKernelG_eq_neg_inv_denom, abs_div, abs_neg, abs_one, abs_of_pos (by linarith)]
    have h1 : 1 / (nigW ρ * (1 + σ ^ 2) + nigW ρ ^ 2 * Real.sqrt (1 + σ ^ 2)) ≤ 4 / 3 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  | 1 =>
    refine ⟨8 / 3, by norm_num, fun ρ σ hw1 hw2 ↦ ?_⟩
    set w := nigW ρ
    let B : ℝ := w * (1 + σ ^ 2) + w ^ 2 * Real.sqrt (1 + σ ^ 2)
    have hA : 1 ≤ Real.sqrt (1 + σ ^ 2) := Real.one_le_sqrt.2 (by linarith [sq_nonneg σ])
    have hb0 : (3 / 4 : ℝ) ≤ w + w ^ 2 := by nlinarith
    have hB : (3 / 4 : ℝ) ≤ B := by dsimp only [B]; nlinarith [sq_nonneg σ, sq_nonneg w]
    have hsub : nigKernelG σ ρ - nigKernelGZero ρ *
        ∑ k ∈ Finset.range 1, nigCoeffC k w * σ ^ (2 * k) =
        (B - (w + w ^ 2)) / ((w + w ^ 2) * B) := by
      simp only [Finset.range_one, Finset.sum_singleton, nigCoeffC_zero, mul_zero, pow_zero,
        mul_one, nigKernelG_eq_neg_inv_denom, nigKernelGZero_def]
      have hG0 : w * (1 + w) = w + w ^ 2 := by ring
      rw [show nigW ρ = w from rfl, hG0]
      have hw0 : w + w ^ 2 ≠ 0 := by linarith
      have hB0 : B ≠ 0 := by linarith
      field_simp [hw0, hB0]; ring
    have hsqrt1 : |Real.sqrt (1 + σ ^ 2) - 1| ≤ 1 / 2 * σ ^ 2 := by
      have h := abs_sqrt_one_add_sq_sub_sum_le (N := 1) (by omega) σ
      simp only [Finset.range_one, Finset.sum_singleton, pow_zero, pochhammer_zero,
        Nat.factorial_zero, Nat.cast_one, mul_zero, mul_one, div_one, pochhammer_one,
        Nat.factorial_one, abs_div, abs_neg, abs_one, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
      exact h
    have hnum : |B - (w + w ^ 2)| ≤ 3 / 2 * σ ^ 2 := by
      rw [show B - (w + w ^ 2) = w * σ ^ 2 + w ^ 2 * (Real.sqrt (1 + σ ^ 2) - 1) by
        dsimp only [B]; ring]
      have hw2_le : w ^ 2 ≤ 1 := by nlinarith
      calc |w * σ ^ 2 + w ^ 2 * (Real.sqrt (1 + σ ^ 2) - 1)|
          ≤ w * σ ^ 2 + w ^ 2 * |Real.sqrt (1 + σ ^ 2) - 1| := by
            refine (abs_add_le _ _).trans_eq ?_
            rw [abs_of_nonneg (by positivity), abs_mul, abs_of_nonneg (sq_nonneg w)]
        _ ≤ 1 * σ ^ 2 + 1 * (1 / 2 * σ ^ 2) := by
            nlinarith [sq_nonneg σ, abs_nonneg (Real.sqrt (1 + σ ^ 2) - 1)]
        _ = 3 / 2 * σ ^ 2 := by ring
    rw [hsub, abs_div, abs_of_pos (by nlinarith : 0 < (w + w ^ 2) * B)]
    calc |B - (w + w ^ 2)| / ((w + w ^ 2) * B)
        ≤ (3 / 2 * σ ^ 2) / (9 / 16) :=
          div_le_div₀ (by positivity) hnum (by norm_num) (by nlinarith)
      _ ≤ 8 / 3 * (σ ^ (2 * 1) + σ ^ (4 * 1)) := by
          have : 0 ≤ σ ^ 4 := by positivity
          linarith
  | N + 2 =>
    set M := N + 2
    let S : ℝ := ∑ m ∈ Finset.range M, (4 : ℝ) ^ m
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
    refine ⟨(16 / 9) * (2 * M * S + 2 * S), by positivity, fun ρ σ hw1 hw2 ↦ ?_⟩
    set w := nigW ρ
    let B : ℝ := w * (1 + σ ^ 2) + w ^ 2 * Real.sqrt (1 + σ ^ 2)
    let PB : ℝ := ∑ j ∈ Finset.range M, nigCoeffB j w * (σ ^ 2) ^ j
    let PC : ℝ := ∑ m ∈ Finset.range M, nigCoeffC m w * (σ ^ 2) ^ m
    let RB : ℝ := B - PB
    have hA : 1 ≤ Real.sqrt (1 + σ ^ 2) := Real.one_le_sqrt.2 (by linarith [sq_nonneg σ])
    have hb0 : (3 / 4 : ℝ) ≤ nigCoeffB 0 w := by rw [nigCoeffB_zero]; nlinarith
    have hB : (3 / 4 : ℝ) ≤ B := by dsimp only [B]; nlinarith [sq_nonneg σ, sq_nonneg w]
    have hsub : nigKernelG σ ρ - nigKernelGZero ρ *
        ∑ k ∈ Finset.range M, nigCoeffC k w * σ ^ (2 * k) =
        (B * PC - nigCoeffB 0 w) / (nigCoeffB 0 w * B) := by
      rw [show ∑ k ∈ Finset.range M, nigCoeffC k w * σ ^ (2 * k) = PC from
        Finset.sum_congr rfl fun k _ ↦ by rw [← pow_mul],
        nigKernelG_eq_neg_inv_denom, nigKernelGZero_def,
        show nigW ρ = w from rfl, show w * (1 + w) = nigCoeffB 0 w by rw [nigCoeffB_zero]; ring]
      have hb0' : nigCoeffB 0 w ≠ 0 := by linarith
      have hB' : B ≠ 0 := by linarith
      field_simp [hb0', hB']; ring
    have hA_sum : ∑ k ∈ Finset.range M,
        (∑ j ∈ Finset.range (k + 1), nigCoeffB j w * nigCoeffC (k - j) w) * (σ ^ 2) ^ k =
        nigCoeffB 0 w := by
      rw [show M = (N + 1) + 1 from rfl, Finset.sum_range_succ']
      have hzero : ∑ k ∈ Finset.range (N + 1),
          (∑ j ∈ Finset.range (k + 1 + 1),
            nigCoeffB j w * nigCoeffC (k + 1 - j) w) * (σ ^ 2) ^ (k + 1) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          have hAk := nigCoeffA_eq_zero_of_pos (k := k + 1) (by omega) (by linarith : 0 < w)
          rw [nigCoeffA_def] at hAk; rw [hAk, zero_mul]
      rw [hzero, zero_add]; simp
    set E1 : ℝ := ∑ p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p ↦ M ≤ p.1 + p.2),
        nigCoeffB p.1 w * nigCoeffC p.2 w * (σ ^ 2) ^ (p.1 + p.2)
    have hnum_eq : B * PC - nigCoeffB 0 w = E1 + RB * PC := by
      have hcauchy := sum_mul_sum_eq_cauchy_add M (fun j ↦ nigCoeffB j w)
        (fun m ↦ nigCoeffC m w) (σ ^ 2)
      rw [hA_sum] at hcauchy
      have hBsplit : B = PB + RB := by dsimp only [RB]; ring
      rw [hBsplit, add_mul, show PB * PC = nigCoeffB 0 w + E1 from hcauchy]; ring
    have hE1 : |E1| ≤ (2 * M * S) * (σ ^ (2 * M) + σ ^ (4 * M)) := by
      have h := abs_cauchy_tail_le M σ (fun j _ ↦ abs_nigCoeffB_le_two j hw1 hw2)
        (fun m _ ↦ abs_nigCoeffC_le_four_pow m hw1 hw2)
        (fun _ _ ↦ by norm_num) (fun _ _ ↦ by positivity)
      refine h.trans_eq ?_
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, S]; ring
    have hσ2M : 0 ≤ σ ^ (2 * M) := by rw [pow_mul]; positivity
    have hσ4M : 0 ≤ σ ^ (4 * M) := by
      rw [show 4 * M = 2 * (2 * M) by ring, pow_mul]; positivity
    have hRB : |RB| ≤ 2 * σ ^ (2 * M) := by
      have h := abs_denom_sub_sum_nigCoeffB_le (N := M) (by omega) w σ
      rw [show ∑ k ∈ Finset.range M, nigCoeffB k w * σ ^ (2 * k) = PB from
        Finset.sum_congr rfl fun k _ ↦ by rw [← pow_mul]] at h
      exact h.trans (mul_le_mul_of_nonneg_right (abs_nigCoeffB_le_two M hw1 hw2) hσ2M)
    have hRBPC : |RB * PC| ≤ (2 * S) * (σ ^ (2 * M) + σ ^ (4 * M)) := by
      rw [abs_mul]
      calc |RB| * |PC|
          ≤ (2 * σ ^ (2 * M)) * ∑ m ∈ Finset.range M, |nigCoeffC m w * (σ ^ 2) ^ m| :=
            mul_le_mul hRB (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) (by positivity)
        _ = ∑ m ∈ Finset.range M, 2 * |nigCoeffC m w| * (σ ^ 2) ^ (M + m) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ ↦ by
              rw [abs_mul, abs_of_nonneg (pow_nonneg (sq_nonneg σ) m), pow_add, ← pow_mul]; ring
        _ ≤ ∑ m ∈ Finset.range M, (2 * (4 : ℝ) ^ m) * (σ ^ (2 * M) + σ ^ (4 * M)) :=
            Finset.sum_le_sum fun m hm ↦ mul_le_mul
              (mul_le_mul_of_nonneg_left (abs_nigCoeffC_le_four_pow m hw1 hw2) (by norm_num))
              (pow_sq_le_add (by omega) (by have := Finset.mem_range.1 hm; omega))
              (pow_nonneg (sq_nonneg σ) _) (by positivity)
        _ = (2 * S) * (σ ^ (2 * M) + σ ^ (4 * M)) := by rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hsub, hnum_eq, abs_div, abs_of_pos (by nlinarith : 0 < nigCoeffB 0 w * B)]
    calc |E1 + RB * PC| / (nigCoeffB 0 w * B)
        ≤ ((2 * M * S + 2 * S) * (σ ^ (2 * M) + σ ^ (4 * M))) / (9 / 16) :=
          div_le_div₀ (by positivity) ((abs_add_le _ _).trans (by linarith))
            (by norm_num) (by nlinarith)
      _ = (16 / 9) * (2 * M * S + 2 * S) * (σ ^ (2 * M) + σ ^ (4 * M)) := by ring

end Papers.arxiv_2509_05664

end

end
