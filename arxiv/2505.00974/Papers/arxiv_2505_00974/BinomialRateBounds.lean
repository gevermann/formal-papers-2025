module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xuzhe Xia, Nicholas Kwan, and Lele Wang,
"On the Worst-Case Complexity of Gibbs Decoding for Reed--Muller Codes", arXiv:2505.00974 (v1),
https://arxiv.org/abs/2505.00974. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See Papers/arxiv-2505.00974/README.md.
-/

public import Papers.arxiv_2505_00974.ReedMullerBSC

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Symmetric Binomial Moments, Hoeffding/Chebyshev Quantile Bounds, and Exponent Asymptotics

This module formalizes the binomial rate analysis and asymptotic distance-exponent bounds used in
the proof of Theorem 3 (`main.tex`, lines 456–475) of `arXiv:2505.00974v1`:

1. **Symmetric binomial point mass, Pascal shift identity, and exact central moments**
   (`main.tex`, lines 456–460):
   - `symmBinomProb`, `rmRate_eq_sum_symmBinomProb`, `sum_range_choose_real`,
     `sum_range_choose_succ_mul`, `sum_range_two_mul_sub_mul_choose`,
     `sum_range_sq_two_mul_sub_mul_choose`.
2. **Reed–Muller rate properties, symmetry median bound, and Hoeffding/Chebyshev quantile bounds**
   (`main.tex`, lines 460–467):
   - `rmRate_nonneg`, `rmRate_zero`, `rmRate_of_le`, `rmRate_mono`, `rmRate_le_one`,
     `one_le_of_two_pow_inv_lt_rmRate`, `one_sub_rmRate_eq_sum_Ico`, `half_le_rmRate_of_half_le`.
   - `one_sub_rmRate_le_exp_neg_two_mul_sq` (finite-$m$ Hoeffding inequality:
     $1 - \mathrm{rmRate}(r, m) \le \exp(-2 c^2)$ for $r \ge m/2 + c \sqrt{m}$) and
     `one_sub_rmRate_le_inv_four_mul_sq` (Chebyshev upper-tail bound).
3. **Asymptotic exponent bounds for Reed–Muller code sequences $\mathrm{RM}(r_j, m_j)$**
   (`main.tex`, lines 468–475):
   - `sqrt_two_pow_eq_rpow_half`, `log_two_pow_natCast`, `sqrt_log_two_pow`,
     `sqrt_two_pow_mul_exp_le_two_pow_sub`,
     `eventually_rm_order_and_exponent_bounds`,
     `eventually_rm_order_and_exponent_bounds_unit_const` (yielding the literal unit inner
     constant $c = 1$ across $0 < R < 1 - \exp(-2 / \log 2) \approx 0.9442$).

## Main declarations

* `Papers.«arxiv-2505.00974».symmBinomProb`,
  `Papers.«arxiv-2505.00974».sum_range_two_mul_sub_mul_choose`,
  `Papers.«arxiv-2505.00974».sum_range_sq_two_mul_sub_mul_choose`.
* `Papers.«arxiv-2505.00974».one_sub_rmRate_le_exp_neg_two_mul_sq`,
  `Papers.«arxiv-2505.00974».lt_half_add_mul_sqrt_of_rmRate_lt_hoeffding`,
  `Papers.«arxiv-2505.00974».one_sub_rmRate_le_inv_four_mul_sq`,
  `Papers.«arxiv-2505.00974».half_le_rmRate_of_half_le`.
* `Papers.«arxiv-2505.00974».eventually_rm_order_and_exponent_bounds`,
  `Papers.«arxiv-2505.00974».eventually_rm_order_and_exponent_bounds_unit_const`.

## Source correspondence

* `main.tex` (Proof of Theorem 3, lines 456–475).

## Formalization notes

* On lines 461–467, the paper invokes the heuristic normal quantile approximation
  $\Phi((r - m/2)/(\sqrt{m}/2)) = R$ to write $r = m/2 + c \sqrt{m}/2$ with $c = \Phi^{-1}(R)$,
  and then suppresses the quantile factor in the inner exponent on line 474. Here we establish the
  exact finite-$m$ Hoeffding quantile bound $1 - \mathrm{rmRate}(r, m) \le \exp(-2 c_0^2)$ (along
  with Chebyshev's bound), yielding the literal unit-constant exponent ($c = 1$) across
  $0 < R < 1 - \exp(-2 / \log 2) \approx 0.9442$ and a rate-dependent inner constant $c > 0$
  across the full interval $0 < R < 1$. See `Papers/arxiv-2505.00974/README.md`
  (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2505_00974

open Finset Filter
open scoped BigOperators Topology

/-! ### 1. Pascal Shift Identity and Binomial Central Moments (`main.tex` lines 456–460) -/

/-- The symmetric binomial point mass $\Pr[\mathrm{Bin}(m, 0.5) = r] = \frac{\binom{m}{r}}{2^m}$. -/
def symmBinomProb (m r : ℕ) : ℝ :=
  (m.choose r : ℝ) / (2 : ℝ) ^ m

/-- Definitional formula for `symmBinomProb`. -/
theorem symmBinomProb_def (m r : ℕ) :
    symmBinomProb m r = (m.choose r : ℝ) / (2 : ℝ) ^ m := by
  rfl

/-- The symmetric binomial point mass `symmBinomProb m r` is always nonnegative. -/
theorem symmBinomProb_nonneg (m r : ℕ) :
    0 ≤ symmBinomProb m r := by
  rw [symmBinomProb_def]
  positivity

/-- The Reed–Muller rate `rmRate r m` is the cumulative symmetric binomial probability
$\sum_{i = 0}^r \Pr[\mathrm{Bin}(m, 0.5) = i]$. -/
theorem rmRate_eq_sum_symmBinomProb (r m : ℕ) :
    rmRate r m = ∑ i ∈ Finset.range (r + 1), symmBinomProb m i := by
  simp_rw [rmRate_def, symmBinomProb_def, ← Finset.sum_div]

/-- Real-cast binomial sum identity $\sum_{i = 0}^m \binom{m}{i} = 2^m$. -/
theorem sum_range_choose_real (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) = (2 : ℝ) ^ m := by
  exact_mod_cast Nat.sum_range_choose m

/-- The symmetric binomial probabilities `symmBinomProb m i` sum to $1$ over $0 \le i \le m$. -/
theorem sum_range_symmBinomProb (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), symmBinomProb m i = 1 := by
  rw [← rmRate_eq_sum_symmBinomProb, rmRate_def, sum_range_choose_real,
    div_self (by positivity)]

/-- **Pascal shift sum identity**: for any $f : \mathbb{N} \to \mathbb{R}$ and $m \in \mathbb{N}$,
$\sum_{i = 0}^{m + 1} f(i) \binom{m + 1}{i} = \sum_{i = 0}^m (f(i) + f(i + 1)) \binom{m}{i}$. -/
theorem sum_range_choose_succ_mul (m : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (m + 2), f i * ((m + 1).choose i : ℝ) =
      ∑ i ∈ Finset.range (m + 1), (f i + f (i + 1)) * (m.choose i : ℝ) := by
  rw [show m + 2 = (m + 1) + 1 from rfl, Finset.sum_range_succ']
  have hstep :
      ∑ i ∈ Finset.range (m + 1), f (i + 1) * ((m + 1).choose (i + 1) : ℝ) =
        (∑ i ∈ Finset.range (m + 1), f (i + 1) * (m.choose i : ℝ)) +
          ∑ i ∈ Finset.range (m + 1), f (i + 1) * (m.choose (i + 1) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.choose_succ_succ, Nat.cast_add, mul_add]
  have hshift :
      (∑ i ∈ Finset.range (m + 1), f (i + 1) * (m.choose (i + 1) : ℝ)) +
          f 0 * ((m + 1).choose 0 : ℝ) =
        ∑ i ∈ Finset.range (m + 1), f i * (m.choose i : ℝ) := by
    have h0 : ((m + 1).choose 0 : ℝ) = (m.choose 0 : ℝ) := by simp
    rw [h0, ← Finset.sum_range_succ' (fun i ↦ f i * (m.choose i : ℝ)) (m + 1),
      Finset.sum_range_succ (fun i ↦ f i * (m.choose i : ℝ)) (m + 1),
      Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m), Nat.cast_zero, mul_zero, add_zero]
  rw [hstep, add_assoc, hshift, add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **First central moment of the symmetric binomial distribution**:
$\sum_{i = 0}^m (2i - m) \binom{m}{i} = 0$. -/
theorem sum_range_two_mul_sub_mul_choose (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), (2 * (i : ℝ) - (m : ℝ)) * (m.choose i : ℝ) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_choose_succ_mul m (fun i ↦ 2 * (i : ℝ) - ((m + 1 : ℕ) : ℝ))]
    have hcongr :
        ∑ i ∈ Finset.range (m + 1),
            ((2 * (i : ℝ) - ((m + 1 : ℕ) : ℝ)) +
              (2 * ((i + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ))) * (m.choose i : ℝ) =
          2 * ∑ i ∈ Finset.range (m + 1), (2 * (i : ℝ) - (m : ℝ)) * (m.choose i : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast
      ring
    rw [hcongr, ih, mul_zero]

/-- **Second central moment (variance) of the symmetric binomial distribution**:
$\sum_{i = 0}^m (2i - m)^2 \binom{m}{i} = m 2^m$. -/
theorem sum_range_sq_two_mul_sub_mul_choose (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), (2 * (i : ℝ) - (m : ℝ)) ^ 2 * (m.choose i : ℝ) =
      (m : ℝ) * (2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_choose_succ_mul m (fun i ↦ (2 * (i : ℝ) - ((m + 1 : ℕ) : ℝ)) ^ 2)]
    have hcongr :
        ∑ i ∈ Finset.range (m + 1),
            ((2 * (i : ℝ) - ((m + 1 : ℕ) : ℝ)) ^ 2 +
              (2 * ((i + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) ^ 2) * (m.choose i : ℝ) =
          2 * (∑ i ∈ Finset.range (m + 1), (2 * (i : ℝ) - (m : ℝ)) ^ 2 * (m.choose i : ℝ)) +
            2 * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast
      ring
    rw [hcongr, ih, sum_range_choose_real]
    push_cast
    ring

/-! ### 2. Rate Properties, Median Bound, and Hoeffding / Chebyshev Quantile Bounds -/

/-- The Reed–Muller rate `rmRate r m` is always nonnegative. -/
theorem rmRate_nonneg (r m : ℕ) :
    0 ≤ rmRate r m := by
  rw [rmRate_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity)

/-- For order $r = 0$, the Reed–Muller code $\mathrm{RM}(0, m)$ has rate $\frac{1}{2^m}$. -/
@[simp, grind =]
theorem rmRate_zero (m : ℕ) :
    rmRate 0 m = 1 / (2 : ℝ) ^ m := by
  rw [rmRate_def, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one]

/-- When $m \le r$, the Reed–Muller code $\mathrm{RM}(r, m)$ has full rate $1$. -/
theorem rmRate_of_le {r m : ℕ} (h : m ≤ r) :
    rmRate r m = 1 := by
  rw [rmRate_def]
  have hsub :
      ∑ i ∈ Finset.range (r + 1), (m.choose i : ℝ) =
        ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) := by
    refine (Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right h 1)) ?_).symm
    intro i _ hi
    rw [Finset.mem_range, not_lt] at hi
    rw [Nat.choose_eq_zero_of_lt hi, Nat.cast_zero]
  rw [hsub, sum_range_choose_real, div_self (by positivity)]

/-- The Reed–Muller rate `rmRate r m` is monotone nondecreasing in the degree order $r$. -/
theorem rmRate_mono {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (m : ℕ) :
    rmRate r₁ m ≤ rmRate r₂ m := by
  rw [rmRate_def, rmRate_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right h 1))
    fun _ _ _ ↦ Nat.cast_nonneg _

/-- The Reed–Muller rate `rmRate r m` is at most $1$. -/
theorem rmRate_le_one (r m : ℕ) :
    rmRate r m ≤ 1 :=
  (rmRate_mono (Nat.le_max_left r m) m).trans_eq (rmRate_of_le (Nat.le_max_right r m))

/-- If the Reed–Muller rate strictly exceeds $\frac{1}{2^m}$, then the degree order satisfies
$1 \le r$. -/
theorem one_le_of_two_pow_inv_lt_rmRate {r m : ℕ} (h : 1 / (2 : ℝ) ^ m < rmRate r m) :
    1 ≤ r := by
  by_contra! hr0
  have hr : r = 0 := Nat.lt_one_iff.mp hr0
  subst hr
  rw [rmRate_zero] at h
  exact lt_irrefl _ h

/-- For $r \le m$, the complementary Reed–Muller rate $1 - \mathrm{rmRate}(r, m)$ equals the upper
binomial tail $2^{-m} \sum_{i = r + 1}^m \binom{m}{i}$. -/
theorem one_sub_rmRate_eq_sum_Ico {r m : ℕ} (hrm : r ≤ m) :
    1 - rmRate r m = (∑ i ∈ Finset.Ico (r + 1) (m + 1), (m.choose i : ℝ)) / (2 : ℝ) ^ m := by
  rw [rmRate_def]
  have hsplit :=
    Finset.sum_range_add_sum_Ico (fun i ↦ (m.choose i : ℝ)) (Nat.add_le_add_right hrm 1)
  rw [sum_range_choose_real] at hsplit
  have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  rw [← div_self h2, ← sub_div, ← hsplit, add_sub_cancel_left]

/-- Elementary hyperbolic cosine Gaussian upper bound: $\cosh t \le e^{t^2 / 2}$ for all
$t \in \mathbb{R}$. -/
private lemma cosh_le_exp_half_sq (t : ℝ) : Real.cosh t ≤ Real.exp (t ^ 2 / 2) := by
  suffices hnonneg : ∀ x : ℝ, 0 ≤ x → Real.cosh x ≤ Real.exp (x ^ 2 / 2) by
    rcases le_total 0 t with ht | ht
    · exact hnonneg t ht
    · simpa [Real.cosh_neg, neg_sq] using hnonneg (-t) (neg_nonneg.mpr ht)
  intro x hx
  have hu_deriv : ∀ y : ℝ, HasDerivAt (fun y ↦ y * Real.cosh y - Real.sinh y)
      (y * Real.sinh y) y := fun y ↦ by
    have h1 := (hasDerivAt_id' y).fun_mul (Real.hasDerivAt_cosh y)
    have h2 := h1.fun_sub (Real.hasDerivAt_sinh y)
    convert h2 using 1
    ring
  have hu_mono : MonotoneOn (fun y ↦ y * Real.cosh y - Real.sinh y) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ ↦ (hu_deriv y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hu_deriv y).differentiableAt.differentiableWithinAt)
      fun y hy ↦ by
        rw [(hu_deriv y).deriv]
        have hy0 : 0 ≤ y := le_of_lt (by simpa using hy)
        exact mul_nonneg hy0 (Real.sinh_nonneg_iff.mpr hy0)
  have hu_nonneg : ∀ y : ℝ, 0 ≤ y → 0 ≤ y * Real.cosh y - Real.sinh y := fun y hy ↦ by
    have h0 := hu_mono (le_rfl : (0 : ℝ) ≤ 0) hy hy
    simpa using h0
  have hf_deriv : ∀ y : ℝ,
      HasDerivAt (fun y ↦ Real.exp (-(y ^ 2 / 2)) * Real.cosh y)
        (-(Real.exp (-(y ^ 2 / 2)) * (y * Real.cosh y - Real.sinh y))) y := fun y ↦ by
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-(y ^ 2 / 2)))
        (Real.exp (-(y ^ 2 / 2)) * (-y)) y := by
      have harg : HasDerivAt (fun y : ℝ ↦ -(y ^ 2 / 2)) (-y) y := by
        have := ((hasDerivAt_pow 2 y).div_const 2).neg
        convert this using 1
        ring
      exact harg.exp
    have hmul := hexp.fun_mul (Real.hasDerivAt_cosh y)
    convert hmul using 1
    ring
  have hf_anti : AntitoneOn (fun y ↦ Real.exp (-(y ^ 2 / 2)) * Real.cosh y) (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun y _ ↦ (hf_deriv y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hf_deriv y).differentiableAt.differentiableWithinAt)
      fun y hy ↦ by
        rw [(hf_deriv y).deriv]
        have hy0 : 0 ≤ y := le_of_lt (by simpa using hy)
        exact neg_nonpos.mpr (mul_nonneg (Real.exp_pos _).le (hu_nonneg y hy0))
  have hle1 : Real.exp (-(x ^ 2 / 2)) * Real.cosh x ≤ 1 := by
    have h0 := hf_anti (le_rfl : (0 : ℝ) ≤ 0) hx hx
    simpa using h0
  have hmul := mul_le_mul_of_nonneg_left hle1 (Real.exp_pos (x ^ 2 / 2)).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hmul
  exact hmul

/-- Moment generating function identity for the centered symmetric binomial distribution:
$\sum_{i = 0}^m e^{t (2i - m)} \binom{m}{i} = (e^t + e^{-t})^m$. -/
private lemma sum_range_exp_mul_choose (m : ℕ) (t : ℝ) :
    ∑ i ∈ Finset.range (m + 1), Real.exp (t * (2 * (i : ℝ) - (m : ℝ))) * (m.choose i : ℝ) =
      (Real.exp t + Real.exp (-t)) ^ m := by
  rw [add_pow]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  congr 1
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  rw [Nat.cast_sub him]
  ring

/-- **Upper-tail Hoeffding inequality for the Reed–Muller rate**: for $m \ge 1$ and $c > 0$, if
$r \ge \frac{m}{2} + c \sqrt{m}$, then $1 - \mathrm{rmRate}(r, m) \le \exp(-2 c^2)$. -/
theorem one_sub_rmRate_le_exp_neg_two_mul_sq {r m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 < c)
    (hr : (m : ℝ) / 2 + c * Real.sqrt m ≤ (r : ℝ)) :
    1 - rmRate r m ≤ Real.exp (-2 * c ^ 2) := by
  by_cases hrm : r ≤ m
  · rw [one_sub_rmRate_eq_sum_Ico hrm]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    let t : ℝ := 2 * c / Real.sqrt (m : ℝ)
    have ht_pos : 0 < t := div_pos (by positivity) hsqrt_pos
    have hterm :
        ∀ i ∈ Finset.Ico (r + 1) (m + 1),
          Real.exp (4 * c ^ 2) * (m.choose i : ℝ) ≤
            Real.exp (t * (2 * (i : ℝ) - (m : ℝ))) * (m.choose i : ℝ) := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      have hri : (r : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Nat.le_of_succ_le hi.1)
      have hdiff : 2 * c * Real.sqrt (m : ℝ) ≤ 2 * (i : ℝ) - (m : ℝ) := by linarith
      have hexp_le : 4 * c ^ 2 ≤ t * (2 * (i : ℝ) - (m : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left hdiff ht_pos.le
        have hprod : t * (2 * c * Real.sqrt (m : ℝ)) = 4 * c ^ 2 := by
          dsimp [t]
          field_simp
          ring
        linarith
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_le) (Nat.cast_nonneg _)
    have hsum_le :
        Real.exp (4 * c ^ 2) * (∑ i ∈ Finset.Ico (r + 1) (m + 1), (m.choose i : ℝ)) ≤
          (2 : ℝ) ^ m * Real.exp (2 * c ^ 2) := by
      have hcosh : Real.exp t + Real.exp (-t) ≤ 2 * Real.exp (t ^ 2 / 2) := by
        have h := cosh_le_exp_half_sq t
        rw [Real.cosh_eq] at h
        linarith
      have hpow_le :
          (Real.exp t + Real.exp (-t)) ^ m ≤ (2 : ℝ) ^ m * Real.exp (2 * c ^ 2) := by
        calc
          (Real.exp t + Real.exp (-t)) ^ m
              ≤ (2 * Real.exp (t ^ 2 / 2)) ^ m :=
            pow_le_pow_left₀ (by positivity) hcosh m
          _ = (2 : ℝ) ^ m * Real.exp (t ^ 2 / 2) ^ m := mul_pow _ _ _
          _ = (2 : ℝ) ^ m * Real.exp ((m : ℝ) * (t ^ 2 / 2)) := by
            rw [← Real.exp_nat_mul]
          _ = (2 : ℝ) ^ m * Real.exp (2 * c ^ 2) := by
            congr 2
            dsimp [t]
            rw [div_pow, Real.sq_sqrt hm_pos.le]
            field_simp
      calc
        Real.exp (4 * c ^ 2) * (∑ i ∈ Finset.Ico (r + 1) (m + 1), (m.choose i : ℝ)) =
            ∑ i ∈ Finset.Ico (r + 1) (m + 1), Real.exp (4 * c ^ 2) * (m.choose i : ℝ) :=
          Finset.mul_sum _ _ _
        _ ≤ ∑ i ∈ Finset.Ico (r + 1) (m + 1),
              Real.exp (t * (2 * (i : ℝ) - (m : ℝ))) * (m.choose i : ℝ) :=
          Finset.sum_le_sum hterm
        _ ≤ ∑ i ∈ Finset.range (m + 1),
              Real.exp (t * (2 * (i : ℝ) - (m : ℝ))) * (m.choose i : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
          intro i hi
          rw [Finset.mem_Ico] at hi
          exact Finset.mem_range.mpr hi.2
        _ = (Real.exp t + Real.exp (-t)) ^ m := sum_range_exp_mul_choose m t
        _ ≤ (2 : ℝ) ^ m * Real.exp (2 * c ^ 2) := hpow_le
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
    have hmul := mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos (-(4 * c ^ 2))).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
    have hrhs :
        Real.exp (-(4 * c ^ 2)) * ((2 : ℝ) ^ m * Real.exp (2 * c ^ 2)) =
          Real.exp (-2 * c ^ 2) * (2 : ℝ) ^ m := by
      rw [mul_comm (Real.exp (-2 * c ^ 2)), mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    linarith
  · rw [rmRate_of_le (le_of_not_ge hrm), sub_self]
    positivity

/-- **Contrapositive Hoeffding quantile bound**: for $m \ge 1$ and $c > 0$, if
$\mathrm{rmRate}(r, m) < 1 - \exp(-2 c^2)$, then $r < \frac{m}{2} + c \sqrt{m}$. -/
theorem lt_half_add_mul_sqrt_of_rmRate_lt_hoeffding {r m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 < c)
    (hR : rmRate r m < 1 - Real.exp (-2 * c ^ 2)) :
    (r : ℝ) < (m : ℝ) / 2 + c * Real.sqrt m := by
  by_contra! hle
  have hhoeff := one_sub_rmRate_le_exp_neg_two_mul_sq hm hc hle
  linarith

/-- **Upper-tail Chebyshev inequality for the Reed–Muller rate**: for $m \ge 1$ and $c > 0$, if
$r \ge \frac{m}{2} + c \sqrt{m}$, then $1 - \mathrm{rmRate}(r, m) \le \frac{1}{4 c^2}$. -/
theorem one_sub_rmRate_le_inv_four_mul_sq {r m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 < c)
    (hr : (m : ℝ) / 2 + c * Real.sqrt m ≤ (r : ℝ)) :
    1 - rmRate r m ≤ 1 / (4 * c ^ 2) := by
  by_cases hrm : r ≤ m
  · rw [one_sub_rmRate_eq_sum_Ico hrm]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.one_le_iff_ne_zero.mp hm |>.bot_lt)
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hc_pos : (0 : ℝ) < 4 * c ^ 2 := by positivity
    have hterm :
        ∀ i ∈ Finset.Ico (r + 1) (m + 1),
          4 * c ^ 2 * (m : ℝ) * (m.choose i : ℝ) ≤
            (2 * (i : ℝ) - (m : ℝ)) ^ 2 * (m.choose i : ℝ) := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      have hri : (r : ℝ) ≤ (i : ℝ) := by
        exact_mod_cast (Nat.le_of_succ_le hi.1)
      have hdiff : 2 * c * Real.sqrt m ≤ 2 * (i : ℝ) - (m : ℝ) := by linarith
      have hnonneg : 0 ≤ 2 * c * Real.sqrt m := by positivity
      have hsq : 4 * c ^ 2 * (m : ℝ) ≤ (2 * (i : ℝ) - (m : ℝ)) ^ 2 := by
        calc
          4 * c ^ 2 * (m : ℝ) = (2 * c * Real.sqrt m) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
            ring
          _ ≤ (2 * (i : ℝ) - (m : ℝ)) ^ 2 :=
            pow_le_pow_left₀ hnonneg hdiff 2
      exact mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _)
    have hsum_le :
        4 * c ^ 2 * (m : ℝ) * (∑ i ∈ Finset.Ico (r + 1) (m + 1), (m.choose i : ℝ)) ≤
          (m : ℝ) * (2 : ℝ) ^ m := by
      calc
        4 * c ^ 2 * (m : ℝ) * (∑ i ∈ Finset.Ico (r + 1) (m + 1), (m.choose i : ℝ)) =
            ∑ i ∈ Finset.Ico (r + 1) (m + 1), 4 * c ^ 2 * (m : ℝ) * (m.choose i : ℝ) :=
          Finset.mul_sum _ _ _
        _ ≤ ∑ i ∈ Finset.Ico (r + 1) (m + 1),
              (2 * (i : ℝ) - (m : ℝ)) ^ 2 * (m.choose i : ℝ) :=
          Finset.sum_le_sum hterm
        _ ≤ ∑ i ∈ Finset.range (m + 1), (2 * (i : ℝ) - (m : ℝ)) ^ 2 * (m.choose i : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
          intro i hi
          rw [Finset.mem_Ico] at hi
          exact Finset.mem_range.mpr hi.2
        _ = (m : ℝ) * (2 : ℝ) ^ m := sum_range_sq_two_mul_sub_mul_choose m
    rw [div_le_div_iff₀ h2_pos hc_pos]
    exact le_of_mul_le_mul_left
      (by
        calc
          (m : ℝ) * ((∑ i ∈ Finset.Ico (r + 1) (m + 1), (m.choose i : ℝ)) * (4 * c ^ 2)) =
              4 * c ^ 2 * (m : ℝ) * (∑ i ∈ Finset.Ico (r + 1) (m + 1), (m.choose i : ℝ)) := by
            ring
          _ ≤ (m : ℝ) * (2 : ℝ) ^ m := hsum_le
          _ = (m : ℝ) * (1 * (2 : ℝ) ^ m) := by ring)
      hm_pos
  · rw [rmRate_of_le (le_of_not_ge hrm), sub_self]
    positivity

/-- **Symmetry median bound for the Reed–Muller rate**: if $\frac{m}{2} \le r$, then
$\frac{1}{2} \le \mathrm{rmRate}(r, m)$. -/
theorem half_le_rmRate_of_half_le {r m : ℕ} (hr : (m : ℝ) / 2 ≤ (r : ℝ)) :
    1 / 2 ≤ rmRate r m := by
  by_cases hrm : r ≤ m
  · have hm2r : m ≤ 2 * r := by
      have hreal : (m : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by
        push_cast
        linarith
      exact Nat.cast_le.mp hreal
    have hinj : Set.InjOn (fun i ↦ m - i) (Finset.Ico (r + 1) (m + 1) : Set ℕ) := by
      intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_Ico] at hi hj
      dsimp only at hij
      omega
    have hsub : (Finset.Ico (r + 1) (m + 1)).image (fun i ↦ m - i) ⊆ Finset.range (r + 1) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
      rw [Finset.mem_Ico] at hi
      rw [Finset.mem_range]
      omega
    have htail_le :
        ∑ i ∈ Finset.Ico (r + 1) (m + 1), (m.choose i : ℝ) ≤
          ∑ i ∈ Finset.range (r + 1), (m.choose i : ℝ) := by
      calc
        ∑ i ∈ Finset.Ico (r + 1) (m + 1), (m.choose i : ℝ) =
            ∑ i ∈ Finset.Ico (r + 1) (m + 1), (m.choose (m - i) : ℝ) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_Ico] at hi
          rw [Nat.choose_symm (Nat.le_of_lt_succ hi.2)]
        _ = ∑ k ∈ (Finset.Ico (r + 1) (m + 1)).image (fun i ↦ m - i), (m.choose k : ℝ) :=
          (Finset.sum_image (f := fun k ↦ (m.choose k : ℝ)) hinj).symm
        _ ≤ ∑ i ∈ Finset.range (r + 1), (m.choose i : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
    have hrate_le : 1 - rmRate r m ≤ rmRate r m := by
      rw [one_sub_rmRate_eq_sum_Ico hrm, rmRate_def]
      exact div_le_div_of_nonneg_right htail_le (by positivity)
    linarith
  · rw [rmRate_of_le (le_of_not_ge hrm)]
    norm_num

/-- **Contrapositive median bound**: if $\mathrm{rmRate}(r, m) < \frac{1}{2}$, then
$r < \frac{m}{2}$. -/
theorem lt_half_of_rmRate_lt_half {r m : ℕ} (hR : rmRate r m < 1 / 2) :
    (r : ℝ) < (m : ℝ) / 2 := by
  by_contra! hle
  have hmed := half_le_rmRate_of_half_le hle
  linarith

/-! ### 3. Asymptotic Exponent Bounds for Sequences $\mathrm{RM}(r_j, m_j)$ (`main.tex` 468–475) -/

/-- For any $m \in \mathbb{N}$, $\sqrt{2^m} = 2^{m / 2}$. -/
theorem sqrt_two_pow_eq_rpow_half (m : ℕ) :
    Real.sqrt ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ ((m : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) m,
    ← Real.rpow_mul (by norm_num)]
  ring_nf

/-- For any $m \in \mathbb{N}$, $\log(2^m) = m \log 2$. -/
theorem log_two_pow_natCast (m : ℕ) :
    Real.log ((2 ^ m : ℕ) : ℝ) = (m : ℝ) * Real.log 2 := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

/-- For any $m \in \mathbb{N}$, $\sqrt{\log(2^m)} = \sqrt{\log 2} \cdot \sqrt{m}$. -/
theorem sqrt_log_two_pow (m : ℕ) :
    Real.sqrt (Real.log ((2 ^ m : ℕ) : ℝ)) = Real.sqrt (Real.log 2) * Real.sqrt (m : ℝ) := by
  rw [log_two_pow_natCast, mul_comm, Real.sqrt_mul (Real.log_nonneg (by norm_num))]

/-- **Finite-$m$ exponential lower bound on $2^{m - (r + q - 1)}$**: if $1 \le r + q$,
$r + q - 1 \le m$, and $r \le \frac{m}{2} + c_0 \sqrt{m}$, then
$\sqrt{2^m} \cdot 2^{-c_0 \sqrt{m} - q + 1} \le 2^{m - (r + q - 1)}$. -/
theorem sqrt_two_pow_mul_exp_le_two_pow_sub {r m q : ℕ} {c₀ : ℝ}
    (hrq : 1 ≤ r + q) (hrm : r + q - 1 ≤ m)
    (hr : (r : ℝ) ≤ (m : ℝ) / 2 + c₀ * Real.sqrt m) :
    Real.sqrt ((2 ^ m : ℕ) : ℝ) * (2 : ℝ) ^ (-c₀ * Real.sqrt m - (q : ℝ) + 1) ≤
      ((2 ^ (m - (r + q - 1)) : ℕ) : ℝ) := by
  have hexp :
      (m : ℝ) / 2 + (-c₀ * Real.sqrt m - (q : ℝ) + 1) ≤ ((m - (r + q - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sub hrm, Nat.cast_sub hrq, Nat.cast_add, Nat.cast_one]
    linarith
  calc
    Real.sqrt ((2 ^ m : ℕ) : ℝ) * (2 : ℝ) ^ (-c₀ * Real.sqrt m - (q : ℝ) + 1) =
        (2 : ℝ) ^ ((m : ℝ) / 2 + (-c₀ * Real.sqrt m - (q : ℝ) + 1)) := by
      rw [sqrt_two_pow_eq_rpow_half, ← Real.rpow_add (by norm_num)]
    _ ≤ (2 : ℝ) ^ ((m - (r + q - 1) : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = ((2 ^ (m - (r + q - 1)) : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]

private lemma eventually_rm_order_and_exponent_bounds_of_hoeffding {R c₀ c κ : ℝ} {q : ℕ}
    {r m : ℕ → ℕ} (hR_pos : 0 < R) (hc₀ : 0 < c₀)
    (hR_lt : R < 1 - Real.exp (-2 * c₀ ^ 2))
    (hc : c₀ * Real.sqrt (Real.log 2) < c) (hκ : 0 < κ)
    (hm : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hR : Filter.Tendsto (fun j ↦ rmRate (r j) (m j)) Filter.atTop (nhds R)) :
    ∀ᶠ j in Filter.atTop,
      1 ≤ r j ∧
        q ≤ m j ∧
        r j + q - 1 ≤ m j ∧
        Real.sqrt ((2 ^ m j : ℕ) : ℝ) *
            Real.exp (-c * Real.sqrt (Real.log ((2 ^ m j : ℕ) : ℝ))) ≤
          κ * ((2 ^ (m j - (r j + q - 1)) : ℕ) : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsqrt_log2_pos : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hlog2_pos
  let δ : ℝ := (c - c₀ * Real.sqrt (Real.log 2)) * Real.sqrt (Real.log 2)
  have hδ_pos : 0 < δ := mul_pos (sub_pos.mpr hc) hsqrt_log2_pos
  let B : ℝ :=
    max (2 * c₀ + 2 * (q : ℝ) + 2) ((Real.log 2 * ((q : ℝ) - 1) - Real.log κ) / δ)
  have hB_nonneg : 0 ≤ B := le_trans (by positivity) (le_max_left _ _)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 / R)
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (B ^ 2)
  let N : ℕ := max (max 1 q) (max N₁ N₂)
  have hEv_m : ∀ᶠ j in Filter.atTop, N ≤ m j :=
    hm.eventually (Filter.eventually_ge_atTop N)
  have hEv_R_low : ∀ᶠ j in Filter.atTop, R / 2 < rmRate (r j) (m j) :=
    (tendsto_order.mp hR).1 (R / 2) (by linarith)
  have hEv_R_high : ∀ᶠ j in Filter.atTop, rmRate (r j) (m j) < 1 - Real.exp (-2 * c₀ ^ 2) :=
    (tendsto_order.mp hR).2 (1 - Real.exp (-2 * c₀ ^ 2)) hR_lt
  refine (hEv_m.and (hEv_R_low.and hEv_R_high)).mono ?_
  rintro j ⟨hmN, hR_low, hR_high⟩
  have hm1 : 1 ≤ m j := le_trans (le_trans (le_max_left 1 q) (le_max_left _ _)) hmN
  have hmq : q ≤ m j := le_trans (le_trans (le_max_right 1 q) (le_max_left _ _)) hmN
  have hmN₁ : N₁ ≤ m j := le_trans (le_trans (le_max_left N₁ N₂) (le_max_right _ _)) hmN
  have hmN₂ : N₂ ≤ m j := le_trans (le_trans (le_max_right N₁ N₂) (le_max_right _ _)) hmN
  have hr1 : 1 ≤ r j := by
    refine one_le_of_two_pow_inv_lt_rmRate (lt_trans ?_ hR_low)
    have hpow_gt : 2 / R < (2 : ℝ) ^ (m j) := by
      calc
        2 / R < (N₁ : ℝ) := hN₁
        _ ≤ (m j : ℝ) := Nat.cast_le.mpr hmN₁
        _ ≤ ((2 ^ m j : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.lt_two_pow_self.le)
        _ = (2 : ℝ) ^ (m j) := by rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hmul := (div_lt_iff₀ hR_pos).mp hpow_gt
    linarith
  have hr_ub : (r j : ℝ) ≤ (m j : ℝ) / 2 + c₀ * Real.sqrt (m j) :=
    (lt_half_add_mul_sqrt_of_rmRate_lt_hoeffding hm1 hc₀ hR_high).le
  have hB_le_sqrt : B ≤ Real.sqrt (m j) := by
    have hsq : B ^ 2 ≤ (m j : ℝ) := le_trans hN₂ (Nat.cast_le.mpr hmN₂)
    calc
      B = Real.sqrt (B ^ 2) := (Real.sqrt_sq hB_nonneg).symm
      _ ≤ Real.sqrt (m j) := Real.sqrt_le_sqrt hsq
  have hB₁ : 2 * c₀ + 2 * (q : ℝ) + 2 ≤ Real.sqrt (m j) :=
    le_trans (le_max_left _ _) hB_le_sqrt
  have hB₂ : (Real.log 2 * ((q : ℝ) - 1) - Real.log κ) / δ ≤ Real.sqrt (m j) :=
    le_trans (le_max_right _ _) hB_le_sqrt
  have hrq1 : 1 ≤ r j + q := by omega
  have hrqm : r j + q - 1 ≤ m j := by
    have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have hsqrt_sq : Real.sqrt (m j) * Real.sqrt (m j) = (m j : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg (m j))
    have hreal : ((r j + q - 1 : ℕ) : ℝ) ≤ (m j : ℝ) := by
      rw [Nat.cast_sub hrq1, Nat.cast_add, Nat.cast_one]
      nlinarith
    exact Nat.cast_le.mp hreal
  refine ⟨hr1, hmq, hrqm, ?_⟩
  have hpow_sub := sqrt_two_pow_mul_exp_le_two_pow_sub hrq1 hrqm hr_ub
  have hexp_le :
      Real.exp (-c * Real.sqrt (Real.log ((2 ^ m j : ℕ) : ℝ))) ≤
        κ * (2 : ℝ) ^ (-c₀ * Real.sqrt (m j) - (q : ℝ) + 1) := by
    have hδ_mul : Real.log 2 * ((q : ℝ) - 1) - Real.log κ ≤ δ * Real.sqrt (m j) := by
      have := (div_le_iff₀ hδ_pos).mp hB₂
      linarith
    have hδ_eq :
        δ * Real.sqrt (m j) =
          c * (Real.sqrt (Real.log 2) * Real.sqrt (m j)) -
            Real.log 2 * c₀ * Real.sqrt (m j) := by
      dsimp [δ]
      have hsq_log2 : Real.sqrt (Real.log 2) * Real.sqrt (Real.log 2) = Real.log 2 :=
        Real.mul_self_sqrt hlog2_pos.le
      linear_combination -c₀ * Real.sqrt (m j) * hsq_log2
    rw [sqrt_log_two_pow, ← Real.exp_log hκ,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add, Real.exp_le_exp]
    linarith
  calc
    Real.sqrt ((2 ^ m j : ℕ) : ℝ) *
        Real.exp (-c * Real.sqrt (Real.log ((2 ^ m j : ℕ) : ℝ))) ≤
        Real.sqrt ((2 ^ m j : ℕ) : ℝ) *
          (κ * (2 : ℝ) ^ (-c₀ * Real.sqrt (m j) - (q : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hexp_le (Real.sqrt_nonneg _)
    _ = κ * (Real.sqrt ((2 ^ m j : ℕ) : ℝ) *
          (2 : ℝ) ^ (-c₀ * Real.sqrt (m j) - (q : ℝ) + 1)) := by
      ring
    _ ≤ κ * ((2 ^ (m j - (r j + q - 1)) : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hpow_sub hκ.le

/-- **Asymptotic order and distance-exponent bound for Reed–Muller code sequences** (`main.tex`,
lines 468–475): for any target rate $R \in (0, 1)$, constant $\kappa > 0$, offset
$q \in \mathbb{N}$, and sequence of Reed–Muller codes $\mathrm{RM}(r_j, m_j)$ with $m_j \to \infty$
and $\mathrm{rmRate}(r_j, m_j) \to R$, there exists $c > 0$ such that eventually $1 \le r_j$,
$q \le m_j$, $r_j + q - 1 \le m_j$, and
$\sqrt{2^{m_j}} \exp(-c \sqrt{\log(2^{m_j})}) \le \kappa \cdot 2^{m_j - (r_j + q - 1)}$. -/
theorem eventually_rm_order_and_exponent_bounds {R κ : ℝ} {q : ℕ} {r m : ℕ → ℕ}
    (hR0 : 0 < R) (hR1 : R < 1) (hκ : 0 < κ)
    (hm : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hR : Filter.Tendsto (fun j ↦ rmRate (r j) (m j)) Filter.atTop (nhds R)) :
    ∃ c > 0, ∀ᶠ j in Filter.atTop,
      1 ≤ r j ∧
        q ≤ m j ∧
        r j + q - 1 ≤ m j ∧
        Real.sqrt ((2 ^ m j : ℕ) : ℝ) *
            Real.exp (-c * Real.sqrt (Real.log ((2 ^ m j : ℕ) : ℝ))) ≤
          κ * ((2 ^ (m j - (r j + q - 1)) : ℕ) : ℝ) := by
  have h1R_pos : 0 < 1 - R := sub_pos.mpr hR1
  let c₀ : ℝ := Real.sqrt (Real.log (1 / (1 - R)) / 2) + 1
  have hc₀_pos : 0 < c₀ := by positivity
  have hR_lt : R < 1 - Real.exp (-2 * c₀ ^ 2) := by
    have hlog_nn : 0 ≤ Real.log (1 / (1 - R)) / 2 :=
      div_nonneg (Real.log_nonneg ((one_le_div h1R_pos).mpr (by linarith))) (by norm_num)
    have hsq_gt : Real.log (1 / (1 - R)) / 2 < c₀ ^ 2 := by
      have hlt : Real.sqrt (Real.log (1 / (1 - R)) / 2) < c₀ := by dsimp [c₀]; linarith
      calc Real.log (1 / (1 - R)) / 2
          = (Real.sqrt (Real.log (1 / (1 - R)) / 2)) ^ 2 := (Real.sq_sqrt hlog_nn).symm
        _ < c₀ ^ 2 := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by decide)
    have hexp_lt : Real.exp (-2 * c₀ ^ 2) < 1 - R := by
      have harg : -2 * c₀ ^ 2 < Real.log (1 - R) := by
        rw [one_div, Real.log_inv] at hsq_gt
        linarith
      calc Real.exp (-2 * c₀ ^ 2)
          < Real.exp (Real.log (1 - R)) := Real.exp_lt_exp.mpr harg
        _ = 1 - R := Real.exp_log h1R_pos
    linarith
  let c : ℝ := c₀ * Real.sqrt (Real.log 2) + 1
  have hc_pos : 0 < c := by positivity
  exact ⟨c, hc_pos, eventually_rm_order_and_exponent_bounds_of_hoeffding hR0 hc₀_pos hR_lt
    (by linarith) hκ hm hR⟩

/-- **Unit-constant asymptotic order and distance-exponent bound** (`main.tex`, lines 468–475):
when $0 < R < 1 - \exp(-2 / \log 2)$ ($\approx 0.9442$), one can take $c = 1$, so eventually
$1 \le r_j$, $q \le m_j$, $r_j + q - 1 \le m_j$, and
$\sqrt{2^{m_j}} \exp(-\sqrt{\log(2^{m_j})}) \le \kappa \cdot 2^{m_j - (r_j + q - 1)}$. -/
theorem eventually_rm_order_and_exponent_bounds_unit_const {R κ : ℝ} {q : ℕ} {r m : ℕ → ℕ}
    (hR0 : 0 < R) (hR1 : R < 1 - Real.exp (-2 / Real.log 2)) (hκ : 0 < κ)
    (hm : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hR : Filter.Tendsto (fun j ↦ rmRate (r j) (m j)) Filter.atTop (nhds R)) :
    ∀ᶠ j in Filter.atTop,
      1 ≤ r j ∧
        q ≤ m j ∧
        r j + q - 1 ≤ m j ∧
        Real.sqrt ((2 ^ m j : ℕ) : ℝ) *
            Real.exp (-Real.sqrt (Real.log ((2 ^ m j : ℕ) : ℝ))) ≤
          κ * ((2 ^ (m j - (r j + q - 1)) : ℕ) : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsqrt_log2_pos : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hlog2_pos
  have h1R_pos : 0 < 1 - R := by
    have : 0 < Real.exp (-2 / Real.log 2) := Real.exp_pos _
    linarith
  have hlog_lt : Real.log (1 / (1 - R)) / 2 < 1 / Real.log 2 := by
    have hgt : Real.exp (-2 / Real.log 2) < 1 - R := by linarith
    have hlog := Real.log_lt_log (Real.exp_pos _) hgt
    rw [Real.log_exp] at hlog
    rw [one_div, Real.log_inv]
    have hdiv : -2 / Real.log 2 = -(2 * (1 / Real.log 2)) := by ring
    linarith
  let a : ℝ := Real.sqrt (Real.log (1 / (1 - R)) / 2)
  let b : ℝ := 1 / Real.sqrt (Real.log 2)
  have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
  have hab : a < b := by
    dsimp [a, b]
    have hlog_nn : 0 ≤ Real.log (1 / (1 - R)) / 2 :=
      div_nonneg (Real.log_nonneg ((one_le_div h1R_pos).mpr (by linarith))) (by norm_num)
    have hsq_lt : (Real.sqrt (Real.log (1 / (1 - R)) / 2)) ^ 2 <
        (1 / Real.sqrt (Real.log 2)) ^ 2 := by
      rw [Real.sq_sqrt hlog_nn, div_pow, one_pow, Real.sq_sqrt hlog2_pos.le]
      exact hlog_lt
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
  let c₀ : ℝ := (a + b) / 2
  have hac₀ : a < c₀ := by dsimp [c₀]; linarith
  have hc₀b : c₀ < b := by dsimp [c₀]; linarith
  have hc₀_pos : 0 < c₀ := lt_of_le_of_lt ha_nn hac₀
  have hR_lt : R < 1 - Real.exp (-2 * c₀ ^ 2) := by
    have hlog_nn : 0 ≤ Real.log (1 / (1 - R)) / 2 :=
      div_nonneg (Real.log_nonneg ((one_le_div h1R_pos).mpr (by linarith))) (by norm_num)
    have hsq_lt : Real.log (1 / (1 - R)) / 2 < c₀ ^ 2 := by
      calc Real.log (1 / (1 - R)) / 2
          = a ^ 2 := (Real.sq_sqrt hlog_nn).symm
        _ < c₀ ^ 2 := pow_lt_pow_left₀ hac₀ ha_nn (by decide)
    have harg : -2 * c₀ ^ 2 < Real.log (1 - R) := by
      rw [one_div, Real.log_inv] at hsq_lt
      linarith
    have hexp_lt : Real.exp (-2 * c₀ ^ 2) < 1 - R := by
      calc Real.exp (-2 * c₀ ^ 2)
          < Real.exp (Real.log (1 - R)) := Real.exp_lt_exp.mpr harg
        _ = 1 - R := Real.exp_log h1R_pos
    linarith
  have hc₀_mul : c₀ * Real.sqrt (Real.log 2) < 1 := (lt_div_iff₀ hsqrt_log2_pos).mp hc₀b
  have hmain :=
    eventually_rm_order_and_exponent_bounds_of_hoeffding (q := q) hR0 hc₀_pos hR_lt hc₀_mul hκ hm hR
  refine hmain.mono ?_
  intro j hj
  simpa using hj

end Papers.arxiv_2505_00974
