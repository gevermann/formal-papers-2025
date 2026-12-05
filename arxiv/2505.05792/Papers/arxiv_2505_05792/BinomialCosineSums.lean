module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianyi Zeng, "On the Stability Barrier of
   Hermite Type Discretizations of Advection Equations", arXiv:2505.05792 (v1),
   https://arxiv.org/abs/2505.05792. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Choose.Basic

/-!
# Symmetric Binomial Cosine Sums, Coupled Differential Equations, and $Z$-Function Derivatives

This module formalizes the binomial trigonometric sum machinery from Section 3.2, Section 3.4, and
Appendix C of Xianyi Zeng, *"On the Stability Barrier of Hermite Type Discretizations of Advection
Equations"* (`arXiv:2505.05792`, `arXiv:2505.05792v1`):

1. **Integer-indexed binomials and three-index trigonometric sums (`app:comb`)**:
   `intChoose`, `int_mul_intChoose_eq`, `binomialCosSum`, `binomialSinSum`,
   `shiftedBinomialCosSum`, `shiftedBinomialSinSum`, `symmBinomialCosSum`, and
   `binomialCosSum_eq_sum_Icc`.
2. **Coupled first-order differential equations and second-order ODE (`eq:app_comb_aux_der`,
   `lm:bar_reh_cfun_der`)**:
   `hasDerivAt_binomialCosSum`, `hasDerivAt_binomialSinSum`, `hasDerivAt_shiftedBinomialSinSum`,
   and `iteratedDeriv_two_symmBinomialCosSum`.
3. **Half-angle sum-of-squares expansion, nonnegativity, and value at $\pi$
   (`lm:bar_reh_cfun_alt`, `eq:bar_reh_cfun_pi`)**:
   `symmBinomialCosSum_eq_sum_sin_cos`, `symmBinomialCosSum_nonneg`, and `symmBinomialCosSum_pi`.
4. **Ordered-tuple square-distance sums $Z_{p,q}$ and higher even derivatives (`sec:bar_asymp`,
   `eq:bar_asymp_d`--`eq:bar_asymp_z`)**:
   `orderedTupleSqDiffSum`, `orderedTupleSqDiffSum_succ`,
   `iteratedDeriv_two_mul_symmBinomialCosSum`, and `tendsto_orderedTupleSqDiffSum_div_pow`.

## Source correspondence

- `app_comb.tex` (Appendix C, coupled derivative identities):
  `intChoose`, `binomialCosSum`, `binomialSinSum`, `shiftedBinomialCosSum`,
  `shiftedBinomialSinSum`, `hasDerivAt_binomialCosSum`, `hasDerivAt_binomialSinSum`,
  `hasDerivAt_shiftedBinomialSinSum`.
- `section_bar.tex` (Section 3.2, Lemmas 3.5–3.6 and boundary evaluation at $\pi$):
  `symmBinomialCosSum`, `symmBinomialCosSum_eq_sum_sin_cos`, `symmBinomialCosSum_nonneg`,
  `iteratedDeriv_two_symmBinomialCosSum`, `symmBinomialCosSum_pi`.
- `section_bar.tex` (Section 3.4, $Z$-functions and higher even derivatives):
  `orderedTupleSqDiffSum`, `orderedTupleSqDiffSum_succ`,
  `iteratedDeriv_two_mul_symmBinomialCosSum`, `tendsto_orderedTupleSqDiffSum_div_pow`.
-/

@[expose] public section

open Filter Finset Topology

namespace Papers.arxiv_2505_05792

/-! ### Integer-indexed binomial coefficients and binomial trigonometric sums -/

/-- Integer-indexed binomial coefficient $\binom{m}{k}$, returning $0$ for $k < 0$ or $k > m$. -/
def intChoose (m : ℕ) (k : ℤ) : ℕ := if 0 ≤ k then m.choose k.toNat else 0

/-- Definitional expansion of `intChoose`. -/
theorem intChoose_def (m : ℕ) (k : ℤ) :
    intChoose m k = if 0 ≤ k then m.choose k.toNat else 0 := rfl

@[simp, grind =]
theorem intChoose_of_nonneg (m : ℕ) {k : ℤ} (hk : 0 ≤ k) :
    intChoose m k = m.choose k.toNat := by simp [intChoose, hk]

@[simp, grind =]
theorem intChoose_of_neg (m : ℕ) {k : ℤ} (hk : k < 0) :
    intChoose m k = 0 := by simp [intChoose, not_le.mpr hk]

@[simp, grind =]
theorem intChoose_eq_zero_of_lt (m : ℕ) {k : ℤ} (hk : (m : ℤ) < k) :
    intChoose m k = 0 := by
  rw [intChoose_of_nonneg m (by omega)]; exact Nat.choose_eq_zero_of_lt (by omega)

@[grind =]
theorem intChoose_natCast (m k : ℕ) : intChoose m (k : ℤ) = m.choose k := by simp

/-- Absorption identity $k \binom{m}{k} = m \binom{m - 1}{k - 1}$ for all $m \ge 1$ and
$k \in \mathbb{Z}$. -/
theorem int_mul_intChoose_eq {m : ℕ} (hm : 1 ≤ m) (k : ℤ) :
    (k : ℝ) * (intChoose m k : ℝ) = (m : ℝ) * (intChoose (m - 1) (k - 1) : ℝ) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · simp [hk, show k - 1 < 0 by omega]
  · simp
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = ((j + 1 : ℕ) : ℤ) := ⟨(k - 1).toNat, by omega⟩
    obtain ⟨m', rfl⟩ : ∃ m' : ℕ, m = m' + 1 := ⟨m - 1, by omega⟩
    have hsub : (((j + 1 : ℕ) : ℤ) - 1) = (j : ℤ) := by omega
    rw [Nat.add_sub_cancel, hsub, intChoose_natCast, intChoose_natCast]
    exact_mod_cast (mul_comm _ _).trans (Nat.add_one_mul_choose_eq m' j).symm

/-- Asymmetric binomial cosine sum
$\sum_{k \in \mathbb{Z}} \binom{m_1}{n - k} \binom{m_2}{n + k} \cos(k \theta)$. -/
noncomputable def binomialCosSum (m₁ m₂ : ℕ) (n : ℤ) (θ : ℝ) : ℝ :=
  let B : ℤ := ((m₁ + m₂ + n.natAbs : ℕ) : ℤ)
  ∑ k ∈ Finset.Icc (-B) B,
    (intChoose m₁ (n - k) : ℝ) * (intChoose m₂ (n + k) : ℝ) * Real.cos (k * θ)

/-- Asymmetric binomial sine sum
$\sum_{k \in \mathbb{Z}} \binom{m_1}{n - k} \binom{m_2}{n + k} \sin(k \theta)$. -/
noncomputable def binomialSinSum (m₁ m₂ : ℕ) (n : ℤ) (θ : ℝ) : ℝ :=
  let B : ℤ := ((m₁ + m₂ + n.natAbs : ℕ) : ℤ)
  ∑ k ∈ Finset.Icc (-B) B,
    (intChoose m₁ (n - k) : ℝ) * (intChoose m₂ (n + k) : ℝ) * Real.sin (k * θ)

/-- Shifted asymmetric binomial cosine sum
$\sum_{k \in \mathbb{Z}} \binom{m_1}{n - k} \binom{m_2}{n + 1 + k} \cos(k \theta)$. -/
noncomputable def shiftedBinomialCosSum (m₁ m₂ : ℕ) (n : ℤ) (θ : ℝ) : ℝ :=
  let B : ℤ := ((m₁ + m₂ + n.natAbs : ℕ) : ℤ)
  ∑ k ∈ Finset.Icc (-B) B,
    (intChoose m₁ (n - k) : ℝ) * (intChoose m₂ (n + 1 + k) : ℝ) * Real.cos (k * θ)

/-- Shifted asymmetric binomial sine sum
$\sum_{k \in \mathbb{Z}} \binom{m_1}{n - k} \binom{m_2}{n + 1 + k} \sin(k \theta)$. -/
noncomputable def shiftedBinomialSinSum (m₁ m₂ : ℕ) (n : ℤ) (θ : ℝ) : ℝ :=
  let B : ℤ := ((m₁ + m₂ + n.natAbs : ℕ) : ℤ)
  ∑ k ∈ Finset.Icc (-B) B,
    (intChoose m₁ (n - k) : ℝ) * (intChoose m₂ (n + 1 + k) : ℝ) * Real.sin (k * θ)

/-- Symmetric binomial cosine sum
$C_{m,n}(\theta) = \sum_{k \in \mathbb{Z}} \binom{m}{n - k}\binom{m}{n + k}\cos(k\theta)$. -/
noncomputable def symmBinomialCosSum (m n : ℕ) (θ : ℝ) : ℝ := binomialCosSum m m n θ

private lemma intChoose_sub_eq_zero_of_natAbs_lt {m₁ m₂ : ℕ} {n k : ℤ}
    (hk : ((m₁ + m₂ + n.natAbs : ℕ) : ℤ) < |k|) : intChoose m₁ (n - k) = 0 := by
  rcases abs_cases k with ⟨_, _⟩ | ⟨_, _⟩
  · exact intChoose_of_neg m₁ (by omega)
  · exact intChoose_eq_zero_of_lt m₁ (by omega)

private lemma sum_Icc_enlarge {B₀ B : ℤ} (hB : B₀ ≤ B) (f : ℤ → ℝ)
    (hf : ∀ k : ℤ, B₀ < |k| → f k = 0) :
    ∑ k ∈ Finset.Icc (-B) B, f k = ∑ k ∈ Finset.Icc (-B₀) B₀, f k := by
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc (neg_le_neg hB) hB) fun k _ hk_mem ↦ hf k ?_
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk_mem
  rcases hk_mem with h1 | h2
  · exact lt_of_lt_of_le (by omega) (neg_le_abs k)
  · exact lt_of_lt_of_le h2 (le_abs_self k)

/-- Interval-enlargement invariance for `binomialCosSum`. -/
theorem binomialCosSum_eq_sum_Icc (m₁ m₂ : ℕ) (n : ℤ) (θ : ℝ)
    {B : ℤ} (hB : ((m₁ + m₂ + n.natAbs : ℕ) : ℤ) ≤ B) :
    binomialCosSum m₁ m₂ n θ =
      ∑ k ∈ Finset.Icc (-B) B,
        (intChoose m₁ (n - k) : ℝ) * (intChoose m₂ (n + k) : ℝ) * Real.cos (k * θ) := by
  unfold binomialCosSum; symm
  exact sum_Icc_enlarge hB _ fun k hk ↦ by rw [intChoose_sub_eq_zero_of_natAbs_lt hk]; simp

private lemma binomialSinSum_eq_sum_Icc (m₁ m₂ : ℕ) (n : ℤ) (θ : ℝ)
    {B : ℤ} (hB : ((m₁ + m₂ + n.natAbs : ℕ) : ℤ) ≤ B) :
    binomialSinSum m₁ m₂ n θ =
      ∑ k ∈ Finset.Icc (-B) B,
        (intChoose m₁ (n - k) : ℝ) * (intChoose m₂ (n + k) : ℝ) * Real.sin (k * θ) := by
  unfold binomialSinSum; symm
  exact sum_Icc_enlarge hB _ fun k hk ↦ by rw [intChoose_sub_eq_zero_of_natAbs_lt hk]; simp

private lemma shiftedBinomialCosSum_eq_sum_Icc (m₁ m₂ : ℕ) (n : ℤ) (θ : ℝ)
    {B : ℤ} (hB : ((m₁ + m₂ + n.natAbs : ℕ) : ℤ) ≤ B) :
    shiftedBinomialCosSum m₁ m₂ n θ =
      ∑ k ∈ Finset.Icc (-B) B,
        (intChoose m₁ (n - k) : ℝ) * (intChoose m₂ (n + 1 + k) : ℝ) * Real.cos (k * θ) := by
  unfold shiftedBinomialCosSum; symm
  exact sum_Icc_enlarge hB _ fun k hk ↦ by rw [intChoose_sub_eq_zero_of_natAbs_lt hk]; simp

private lemma shiftedBinomialSinSum_eq_sum_Icc (m₁ m₂ : ℕ) (n : ℤ) (θ : ℝ)
    {B : ℤ} (hB : ((m₁ + m₂ + n.natAbs : ℕ) : ℤ) ≤ B) :
    shiftedBinomialSinSum m₁ m₂ n θ =
      ∑ k ∈ Finset.Icc (-B) B,
        (intChoose m₁ (n - k) : ℝ) * (intChoose m₂ (n + 1 + k) : ℝ) * Real.sin (k * θ) := by
  unfold shiftedBinomialSinSum; symm
  exact sum_Icc_enlarge hB _ fun k hk ↦ by rw [intChoose_sub_eq_zero_of_natAbs_lt hk]; simp

/-! ### Coupled first-order derivatives and second-order differential equation -/

private lemma hasDerivAt_cos_sum (B : ℤ) (w : ℤ → ℝ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∑ k ∈ Finset.Icc (-B) B, w k * Real.cos (k * t))
      (∑ k ∈ Finset.Icc (-B) B, (-(k : ℝ) * w k) * Real.sin (k * θ)) θ := by
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos ((k : ℝ) * t))
      (-Real.sin ((k : ℝ) * θ) * (k : ℝ)) θ := by
    simpa [Function.comp_def, mul_one] using
      (Real.hasDerivAt_cos ((k : ℝ) * θ)).comp θ ((hasDerivAt_id θ).const_mul (k : ℝ))
  convert hcos.const_mul (w k) using 1; ring

private lemma hasDerivAt_sin_sum (B : ℤ) (w : ℤ → ℝ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∑ k ∈ Finset.Icc (-B) B, w k * Real.sin (k * t))
      (∑ k ∈ Finset.Icc (-B) B, ((k : ℝ) * w k) * Real.cos (k * θ)) θ := by
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin ((k : ℝ) * t))
      (Real.cos ((k : ℝ) * θ) * (k : ℝ)) θ := by
    simpa [Function.comp_def, mul_one] using
      (Real.hasDerivAt_sin ((k : ℝ) * θ)).comp θ ((hasDerivAt_id θ).const_mul (k : ℝ))
  convert hsin.const_mul (w k) using 1; ring

/-- First-order derivative of `binomialCosSum` in terms of `binomialSinSum` and
`shiftedBinomialSinSum`. -/
theorem hasDerivAt_binomialCosSum {m₁ : ℕ} (hm₁ : 1 ≤ m₁) (m₂ : ℕ) (n : ℤ) (θ : ℝ) :
    HasDerivAt (binomialCosSum m₁ m₂ n)
      (-(n : ℝ) * binomialSinSum m₁ m₂ n θ +
        (m₁ : ℝ) * shiftedBinomialSinSum (m₁ - 1) m₂ (n - 1) θ) θ := by
  let B : ℤ := ((m₁ + m₂ + n.natAbs : ℕ) : ℤ)
  have hnat : (n - 1).natAbs ≤ n.natAbs + 1 := by omega
  have hB_sub : ((m₁ - 1 + m₂ + (n - 1).natAbs : ℕ) : ℤ) ≤ B := Int.ofNat_le.mpr (by omega)
  change HasDerivAt (fun t : ℝ ↦ ∑ k ∈ Finset.Icc (-B) B,
      (intChoose m₁ (n - k) : ℝ) * (intChoose m₂ (n + k) : ℝ) * Real.cos (k * t)) _ θ
  convert hasDerivAt_cos_sum B
      (fun k ↦ (intChoose m₁ (n - k) : ℝ) * (intChoose m₂ (n + k) : ℝ)) θ using 1
  rw [binomialSinSum_eq_sum_Icc m₁ m₂ n θ le_rfl,
    shiftedBinomialSinSum_eq_sum_Icc (m₁ - 1) m₂ (n - 1) θ hB_sub,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have habs := int_mul_intChoose_eq hm₁ (n - k)
  rw [show (n - k : ℤ) - 1 = (n - 1) - k by ring] at habs
  rw [show (n - 1 : ℤ) + 1 + k = n + k by ring]
  have hmul : -(k : ℝ) * (intChoose m₁ (n - k) : ℝ) =
      -(n : ℝ) * (intChoose m₁ (n - k) : ℝ) +
        (m₁ : ℝ) * (intChoose (m₁ - 1) ((n - 1) - k) : ℝ) := by
    rw [← habs]; push_cast; ring
  linear_combination -(intChoose m₂ (n + k) : ℝ) * Real.sin (k * θ) * hmul

/-- First-order derivative of `binomialSinSum` in terms of `binomialCosSum` and
`shiftedBinomialCosSum`. -/
theorem hasDerivAt_binomialSinSum {m₁ : ℕ} (hm₁ : 1 ≤ m₁) (m₂ : ℕ) (n : ℤ) (θ : ℝ) :
    HasDerivAt (binomialSinSum m₁ m₂ n)
      ((n : ℝ) * binomialCosSum m₁ m₂ n θ -
        (m₁ : ℝ) * shiftedBinomialCosSum (m₁ - 1) m₂ (n - 1) θ) θ := by
  let B : ℤ := ((m₁ + m₂ + n.natAbs : ℕ) : ℤ)
  have hnat : (n - 1).natAbs ≤ n.natAbs + 1 := by omega
  have hB_sub : ((m₁ - 1 + m₂ + (n - 1).natAbs : ℕ) : ℤ) ≤ B := Int.ofNat_le.mpr (by omega)
  change HasDerivAt (fun t : ℝ ↦ ∑ k ∈ Finset.Icc (-B) B,
      (intChoose m₁ (n - k) : ℝ) * (intChoose m₂ (n + k) : ℝ) * Real.sin (k * t)) _ θ
  convert hasDerivAt_sin_sum B
      (fun k ↦ (intChoose m₁ (n - k) : ℝ) * (intChoose m₂ (n + k) : ℝ)) θ using 1
  rw [binomialCosSum_eq_sum_Icc m₁ m₂ n θ le_rfl,
    shiftedBinomialCosSum_eq_sum_Icc (m₁ - 1) m₂ (n - 1) θ hB_sub,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have habs := int_mul_intChoose_eq hm₁ (n - k)
  rw [show (n - k : ℤ) - 1 = (n - 1) - k by ring] at habs
  rw [show (n - 1 : ℤ) + 1 + k = n + k by ring]
  have hmul : (k : ℝ) * (intChoose m₁ (n - k) : ℝ) =
      (n : ℝ) * (intChoose m₁ (n - k) : ℝ) -
        (m₁ : ℝ) * (intChoose (m₁ - 1) ((n - 1) - k) : ℝ) := by
    rw [← habs]; push_cast; ring
  linear_combination -(intChoose m₂ (n + k) : ℝ) * Real.cos (k * θ) * hmul

/-- First-order derivative of `shiftedBinomialSinSum` in terms of `binomialCosSum`
and `shiftedBinomialCosSum`. -/
theorem hasDerivAt_shiftedBinomialSinSum (m₁ : ℕ) {m₂ : ℕ} (hm₂ : 1 ≤ m₂) (n : ℤ) (θ : ℝ) :
    HasDerivAt (shiftedBinomialSinSum m₁ m₂ n)
      ((m₂ : ℝ) * binomialCosSum m₁ (m₂ - 1) n θ -
        ((n + 1 : ℤ) : ℝ) * shiftedBinomialCosSum m₁ m₂ n θ) θ := by
  let B : ℤ := ((m₁ + m₂ + n.natAbs : ℕ) : ℤ)
  have hB_sub : ((m₁ + (m₂ - 1) + n.natAbs : ℕ) : ℤ) ≤ B := Int.ofNat_le.mpr (by omega)
  change HasDerivAt (fun t : ℝ ↦ ∑ k ∈ Finset.Icc (-B) B,
      (intChoose m₁ (n - k) : ℝ) * (intChoose m₂ (n + 1 + k) : ℝ) * Real.sin (k * t)) _ θ
  convert hasDerivAt_sin_sum B
      (fun k ↦ (intChoose m₁ (n - k) : ℝ) * (intChoose m₂ (n + 1 + k) : ℝ)) θ using 1
  rw [binomialCosSum_eq_sum_Icc m₁ (m₂ - 1) n θ hB_sub,
    shiftedBinomialCosSum_eq_sum_Icc m₁ m₂ n θ le_rfl,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have habs := int_mul_intChoose_eq hm₂ (n + 1 + k)
  rw [show (n + 1 + k : ℤ) - 1 = n + k by ring] at habs
  have hmul : (k : ℝ) * (intChoose m₂ (n + 1 + k) : ℝ) =
      (m₂ : ℝ) * (intChoose (m₂ - 1) (n + k) : ℝ) -
        ((n + 1 : ℤ) : ℝ) * (intChoose m₂ (n + 1 + k) : ℝ) := by
    rw [← habs]; push_cast; ring
  linear_combination -(intChoose m₁ (n - k) : ℝ) * Real.cos (k * θ) * hmul

/-- Second-order ordinary differential equation satisfied by `symmBinomialCosSum`:
$C_{m,n}''(\theta) = m^2 C_{m-1,n-1}(\theta) - n^2 C_{m,n}(\theta)$ for $m, n \ge 1$. -/
theorem iteratedDeriv_two_symmBinomialCosSum {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (θ : ℝ) :
    iteratedDeriv 2 (symmBinomialCosSum m n) θ =
      (m : ℝ) ^ 2 * symmBinomialCosSum (m - 1) (n - 1) θ -
        (n : ℝ) ^ 2 * symmBinomialCosSum m n θ := by
  have hderiv1 : deriv (symmBinomialCosSum m n) = fun t : ℝ ↦
      -(n : ℝ) * binomialSinSum m m n t +
        (m : ℝ) * shiftedBinomialSinSum (m - 1) m ((n : ℤ) - 1) t :=
    funext fun t ↦ (hasDerivAt_binomialCosSum hm m (n : ℤ) t).deriv
  have hd2 : HasDerivAt (fun t : ℝ ↦ -(n : ℝ) * binomialSinSum m m n t +
      (m : ℝ) * shiftedBinomialSinSum (m - 1) m ((n : ℤ) - 1) t)
      (-(n : ℝ) * ((n : ℝ) * binomialCosSum m m n θ -
          (m : ℝ) * shiftedBinomialCosSum (m - 1) m ((n : ℤ) - 1) θ) +
        (m : ℝ) * ((m : ℝ) * binomialCosSum (m - 1) (m - 1) ((n : ℤ) - 1) θ -
          (((n : ℤ) - 1 + 1 : ℤ) : ℝ) * shiftedBinomialCosSum (m - 1) m ((n : ℤ) - 1) θ)) θ :=
    ((hasDerivAt_binomialSinSum hm m (n : ℤ) θ).const_mul (-(n : ℝ))).add
      ((hasDerivAt_shiftedBinomialSinSum (m - 1) hm ((n : ℤ) - 1) θ).const_mul (m : ℝ))
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv1, hd2.deriv,
    show ((n : ℤ) - 1 + 1 : ℤ) = (n : ℤ) by omega,
    show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega]
  simp only [symmBinomialCosSum, Int.cast_natCast]; ring

/-! ### Half-angle sum-of-squares expansion, nonnegativity, and boundary evaluation at `π` -/

private lemma coeff_C_add_C_mul_X_pow (a b : ℂ) (M r : ℕ) :
    ((Polynomial.C a + Polynomial.C b * Polynomial.X) ^ M).coeff r =
      (M.choose r : ℂ) * a ^ (M - r) * b ^ r := by
  rw [add_pow, Polynomial.finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.range (M + 1),
      ((Polynomial.C a) ^ j * (Polynomial.C b * Polynomial.X) ^ (M - j) *
        ((M.choose j : ℕ) : Polynomial ℂ)).coeff r =
        if M - j = r then (M.choose j : ℂ) * a ^ j * b ^ (M - j) else 0 := fun j _ ↦ by
    have hnat : ((M.choose j : ℕ) : Polynomial ℂ) = Polynomial.C (M.choose j : ℂ) := by simp
    simp only [mul_pow, ← Polynomial.C_pow, hnat, Polynomial.coeff_mul_C,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : M - j = r
    · subst h; simp [mul_comm, mul_assoc, mul_left_comm]
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl hterm]
  by_cases hrM : r ≤ M
  · rw [Finset.sum_eq_single (M - r)]
    · rw [Nat.sub_sub_self hrM]; simp [Nat.choose_symm hrM]
    · intro j hj _; rw [Finset.mem_range] at hj; simp [show M - j ≠ r by omega]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · rw [Finset.sum_eq_zero fun j _ ↦ by simp [show M - j ≠ r by omega],
      Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- Half-angle expansion of `symmBinomialCosSum`: for $n \le m$,
$C_{m,n}(\theta) = \sum_{k=n}^m \binom{m}{m - k}\binom{2k}{2n}
\sin^{2(m-k)}(\theta/2)\cos^{2(k-n)}(\theta/2)$. -/
theorem symmBinomialCosSum_eq_sum_sin_cos {m n : ℕ} (hnm : n ≤ m) (θ : ℝ) :
    symmBinomialCosSum m n θ =
      ∑ k ∈ Finset.Icc n m,
        (m.choose (m - k) : ℝ) * ((2 * k).choose (2 * n) : ℝ) *
          Real.sin (θ / 2) ^ (2 * (m - k)) * Real.cos (θ / 2) ^ (2 * (k - n)) := by
  let w : ℂ := Complex.exp (Complex.I * θ)
  let z : ℂ := Complex.exp (Complex.I * (θ / 2))
  let s : ℂ := Real.sin (θ / 2)
  let c : ℂ := Real.cos (θ / 2)
  have hz_eq : z = c + s * Complex.I := by
    have harg : Complex.I * ((θ : ℂ) / 2) = (((θ / 2 : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [show z = Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) from congrArg Complex.exp harg,
      Complex.exp_mul_I]
    simp [c, s, Complex.ofReal_cos, Complex.ofReal_sin]
  have hsc : s ^ 2 + c ^ 2 = 1 := by
    dsimp only [s, c]; exact_mod_cast Real.sin_sq_add_cos_sq (θ / 2)
  have hz2 : z ^ 2 = w := by
    dsimp only [z, w]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h2cz : 2 * c * z = 1 + w := by
    rw [← hz2, hz_eq]; linear_combination hsc - s ^ 2 * Complex.I_sq
  have hpoly_base : (1 + Polynomial.C w * Polynomial.X) * (1 + Polynomial.X) =
      Polynomial.C (s ^ 2) + (Polynomial.C c + Polynomial.C z * Polynomial.X) ^ 2 := by
    have h1 : (1 + Polynomial.C w * Polynomial.X) * (1 + Polynomial.X) =
        Polynomial.C 1 + Polynomial.C (1 + w) * Polynomial.X +
          Polynomial.C w * Polynomial.X ^ 2 := by
      simp only [Polynomial.C_add, Polynomial.C_1]; ring
    have h2 : Polynomial.C (s ^ 2) + (Polynomial.C c + Polynomial.C z * Polynomial.X) ^ 2 =
        Polynomial.C (s ^ 2 + c ^ 2) + Polynomial.C (2 * c * z) * Polynomial.X +
          Polynomial.C (z ^ 2) * Polynomial.X ^ 2 := by
      simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_ofNat]; ring
    rw [h1, h2, hsc, h2cz, hz2]
  have hpoly_pow :
      ((1 + Polynomial.C w * Polynomial.X) ^ m * (1 + Polynomial.X) ^ m).coeff (2 * n) =
      ((Polynomial.C (s ^ 2) +
        (Polynomial.C c + Polynomial.C z * Polynomial.X) ^ 2) ^ m).coeff (2 * n) := by
    rw [← mul_pow, hpoly_base]
  have hlhs_coeff : ((1 + Polynomial.C w * Polynomial.X) ^ m *
      (1 + Polynomial.X) ^ m).coeff (2 * n) =
      w ^ n * ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (intChoose m (n - k) : ℂ) * (intChoose m (n + k) : ℂ) *
          Complex.exp ((k : ℂ) * Complex.I * θ) := by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp_rw [show ∀ b : ℕ, ((1 + Polynomial.C w * Polynomial.X) ^ m).coeff b =
        (m.choose b : ℂ) * w ^ b from fun b ↦ by simpa using coeff_C_add_C_mul_X_pow 1 w m b,
      show ∀ a : ℕ, ((1 + Polynomial.X) ^ m).coeff a = (m.choose a : ℂ) from fun a ↦ by
        simpa using coeff_C_add_C_mul_X_pow 1 1 m a]
    rw [Finset.mul_sum]; symm
    refine Finset.sum_bij (fun k _ ↦ (n + k).toNat)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
      (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun b hb ↦ by
        rw [Finset.mem_range] at hb
        exact ⟨(b : ℤ) - (n : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        rw [intChoose_of_nonneg m (by omega), intChoose_of_nonneg m (by omega),
          show ((n : ℤ) - k).toNat = 2 * n - (n + k).toNat by omega]
        have hexp : w ^ n * Complex.exp ((k : ℂ) * Complex.I * θ) = w ^ (n + k).toNat := by
          dsimp only [w]; rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
          congr 1
          have hcast : ((n + k).toNat : ℂ) = (n : ℂ) + (k : ℂ) := by
            exact_mod_cast (by omega : ((n + k).toNat : ℤ) = (n : ℤ) + k)
          rw [hcast]; ring
        rw [← hexp]; ring)
  have hrhs_coeff : ((Polynomial.C (s ^ 2) +
      (Polynomial.C c + Polynomial.C z * Polynomial.X) ^ 2) ^ m).coeff (2 * n) =
      w ^ n * ∑ j ∈ Finset.range (m - n + 1),
        (m.choose j : ℂ) * ((2 * (m - j)).choose (2 * n) : ℂ) *
          (s ^ 2) ^ j * c ^ (2 * (m - j - n)) := by
    rw [add_pow, Polynomial.finsetSum_coeff]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        ((Polynomial.C (s ^ 2)) ^ j *
          ((Polynomial.C c + Polynomial.C z * Polynomial.X) ^ 2) ^ (m - j) *
          ((m.choose j : ℕ) : Polynomial ℂ)).coeff (2 * n) =
          if j ≤ m - n then
            w ^ n * ((m.choose j : ℂ) * ((2 * (m - j)).choose (2 * n) : ℂ) *
              (s ^ 2) ^ j * c ^ (2 * (m - j - n)))
          else 0 := fun j hj ↦ by
      rw [Finset.mem_range] at hj
      have hnat : ((m.choose j : ℕ) : Polynomial ℂ) = Polynomial.C (m.choose j : ℂ) := by simp
      simp only [← pow_mul, ← Polynomial.C_pow, hnat, Polynomial.coeff_mul_C,
        Polynomial.coeff_C_mul, coeff_C_add_C_mul_X_pow]
      split_ifs with hjn
      · rw [show 2 * (m - j) - 2 * n = 2 * (m - j - n) by omega,
          show z ^ (2 * n) = w ^ n by rw [pow_mul, hz2]]; ring
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
      show (Finset.range (m + 1)).filter (fun j ↦ j ≤ m - n) = Finset.range (m - n + 1) by
        ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega,
      ← Finset.mul_sum]
  rw [hlhs_coeff, hrhs_coeff] at hpoly_pow
  have hre := congrArg Complex.re
    (mul_left_cancel₀ (pow_ne_zero n (Complex.exp_ne_zero _)) hpoly_pow)
  have hlhs_re : Complex.re (∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      (intChoose m (n - k) : ℂ) * (intChoose m (n + k) : ℂ) *
        Complex.exp ((k : ℂ) * Complex.I * θ)) = symmBinomialCosSum m n θ := by
    rw [Complex.re_sum]
    have hterm_re : ∀ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        Complex.re ((intChoose m (n - k) : ℂ) * (intChoose m (n + k) : ℂ) *
          Complex.exp ((k : ℂ) * Complex.I * θ)) =
          (intChoose m (n - k) : ℝ) * (intChoose m (n + k) : ℝ) * Real.cos (k * θ) := fun k _ ↦ by
      have hexp_re : Complex.re (Complex.exp ((k : ℂ) * Complex.I * θ)) = Real.cos (k * θ) := by
        rw [show (k : ℂ) * Complex.I * (θ : ℂ) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by
            push_cast; ring,
          Complex.exp_mul_I, Complex.add_re, Complex.mul_I_re, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero]
      have hnat_mul : ((intChoose m (n - k) : ℂ) * (intChoose m (n + k) : ℂ)) =
          (((intChoose m (n - k) : ℝ) * (intChoose m (n + k) : ℝ) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hnat_mul, Complex.re_ofReal_mul, hexp_re]
    rw [Finset.sum_congr rfl hterm_re]; symm
    unfold symmBinomialCosSum binomialCosSum
    refine sum_Icc_enlarge (by omega : (n : ℤ) ≤ ((m + m + (n : ℤ).natAbs : ℕ) : ℤ)) _
      fun k hk ↦ ?_
    by_cases hk0 : 0 ≤ k
    · rw [abs_of_nonneg hk0] at hk; simp [show (n : ℤ) - k < 0 by omega]
    · rw [abs_of_neg (not_le.mp hk0)] at hk; simp [show (n : ℤ) + k < 0 by omega]
  have hrhs_re : Complex.re (∑ j ∈ Finset.range (m - n + 1),
      (m.choose j : ℂ) * ((2 * (m - j)).choose (2 * n) : ℂ) *
        (s ^ 2) ^ j * c ^ (2 * (m - j - n))) =
      ∑ k ∈ Finset.Icc n m,
        (m.choose (m - k) : ℝ) * ((2 * k).choose (2 * n) : ℝ) *
          Real.sin (θ / 2) ^ (2 * (m - k)) * Real.cos (θ / 2) ^ (2 * (k - n)) := by
    have hcast_sum : (∑ j ∈ Finset.range (m - n + 1),
        (m.choose j : ℂ) * ((2 * (m - j)).choose (2 * n) : ℂ) *
          (s ^ 2) ^ j * c ^ (2 * (m - j - n))) =
        ((∑ j ∈ Finset.range (m - n + 1),
          (m.choose j : ℝ) * ((2 * (m - j)).choose (2 * n) : ℝ) *
            Real.sin (θ / 2) ^ (2 * j) * Real.cos (θ / 2) ^ (2 * (m - j - n)) : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
        Complex.ofReal_pow, ← pow_mul, s, c]
    rw [hcast_sum, Complex.ofReal_re]
    refine Finset.sum_bij (fun j _ ↦ m - j)
      (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_range] at hj₁ hj₂; omega)
      (fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        exact ⟨m - k, Finset.mem_range.mpr (by omega), by omega⟩)
      (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [show m - (m - j) = j by omega])
  rwa [hlhs_re, hrhs_re] at hre

private lemma symmBinomialCosSum_eq_zero_of_lt {m n : ℕ} (hmn : m < n) (θ : ℝ) :
    symmBinomialCosSum m n θ = 0 := by
  unfold symmBinomialCosSum binomialCosSum
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : 0 ≤ k
  · rw [intChoose_eq_zero_of_lt m (by omega : (m : ℤ) < (n : ℤ) + k)]; simp
  · rw [intChoose_eq_zero_of_lt m (by omega : (m : ℤ) < (n : ℤ) - k)]; simp

/-- Nonnegativity of `symmBinomialCosSum`: $0 \le C_{m,n}(\theta)$ for all
$m, n \in \mathbb{N}$ and $\theta \in \mathbb{R}$. -/
theorem symmBinomialCosSum_nonneg (m n : ℕ) (θ : ℝ) : 0 ≤ symmBinomialCosSum m n θ := by
  by_cases hnm : n ≤ m
  · rw [symmBinomialCosSum_eq_sum_sin_cos hnm θ]
    refine Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _))
        (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
  · rw [symmBinomialCosSum_eq_zero_of_lt (by omega) θ]

/-- Evaluation of `symmBinomialCosSum` at $\theta = \pi$:
$C_{m,n}(\pi) = \binom{m}{n}$ for all $m, n \in \mathbb{N}$. -/
theorem symmBinomialCosSum_pi (m n : ℕ) :
    symmBinomialCosSum m n Real.pi = (m.choose n : ℝ) := by
  by_cases hnm : n ≤ m
  · rw [symmBinomialCosSum_eq_sum_sin_cos hnm Real.pi, Real.sin_pi_div_two, Real.cos_pi_div_two,
      Finset.sum_eq_single n]
    · simp [Nat.choose_symm hnm]
    · intro k hk hkn
      rw [Finset.mem_Icc] at hk
      simp [zero_pow (by omega : 2 * (k - n) ≠ 0)]
    · intro hn_mem; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hnm⟩) hn_mem
  · rw [symmBinomialCosSum_eq_zero_of_lt (by omega) Real.pi,
      Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-! ### Ordered-tuple square-distance sums, higher derivatives, and asymptotics -/

/-- Sum over all monotone $q$-tuples $d : \mathrm{Fin}\,q \to \{0, \dots, p\}$ of the product
$\prod_{i=0}^{q-1} (x - d(i))^2$. -/
noncomputable def orderedTupleSqDiffSum (p q : ℕ) (x : ℝ) : ℝ :=
  ∑ d : {d : Fin q → Fin (p + 1) // Monotone d},
    ∏ i : Fin q, (x - ((d.1 i : ℕ) : ℝ)) ^ 2

@[simp, grind =]
theorem orderedTupleSqDiffSum_zero_right (p : ℕ) (x : ℝ) :
    orderedTupleSqDiffSum p 0 x = 1 := by
  unfold orderedTupleSqDiffSum
  have huniq : Unique {d : Fin 0 → Fin (p + 1) // Monotone d} :=
    { default := ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
      uniq := fun ⟨d, _⟩ ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i) }
  simp

@[simp, grind =]
theorem orderedTupleSqDiffSum_zero_left (q : ℕ) (x : ℝ) :
    orderedTupleSqDiffSum 0 q x = x ^ (2 * q) := by
  unfold orderedTupleSqDiffSum
  have huniq : Unique {d : Fin q → Fin 1 // Monotone d} :=
    { default := ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩
      uniq := fun ⟨d, _⟩ ↦ Subtype.ext (funext fun i ↦ Fin.fin_one_eq_zero (d i)) }
  simp [pow_mul]

/-- Pascal-type recurrence for `orderedTupleSqDiffSum`:
$W_{p+1, q+1}(x) = W_{p, q+1}(x) + (x - (p + 1))^2 W_{p+1, q}(x)$. -/
theorem orderedTupleSqDiffSum_succ (p q : ℕ) (x : ℝ) :
    orderedTupleSqDiffSum (p + 1) (q + 1) x =
      orderedTupleSqDiffSum p (q + 1) x +
        (x - ((p + 1 : ℕ) : ℝ)) ^ 2 * orderedTupleSqDiffSum (p + 1) q x := by
  unfold orderedTupleSqDiffSum
  have hpart := (Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset {d : Fin (q + 1) → Fin (p + 2) // Monotone d})
    (fun d ↦ (d.1 (Fin.last q) : ℕ) ≤ p)
    (fun d ↦ ∏ i : Fin (q + 1), (x - ((d.1 i : ℕ) : ℝ)) ^ 2)).symm
  rw [hpart]
  congr 1
  · refine Finset.sum_bij
      (fun d hd ↦ ⟨fun i ↦ ⟨(d.1 i : ℕ), by
          have hlast := (Finset.mem_filter.mp hd).2
          have hle : (d.1 i : ℕ) ≤ (d.1 (Fin.last q) : ℕ) := d.2 (Fin.le_last i)
          omega⟩,
        fun i j hij ↦ d.2 hij⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun d₁ _ d₂ _ h ↦ Subtype.ext (funext fun i ↦
        Fin.ext (congrArg (fun f : {d : Fin (q + 1) → Fin (p + 1) // Monotone d} ↦
          (f.1 i : ℕ)) h)))
      (fun d _ ↦ ⟨⟨fun i ↦ ⟨(d.1 i : ℕ), by have hi := (d.1 i).isLt; omega⟩,
          fun i j hij ↦ d.2 hij⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (d.1 (Fin.last q)).isLt⟩,
        Subtype.ext (funext fun i ↦ Fin.ext rfl)⟩)
      (fun _ _ ↦ rfl)
  · rw [Finset.mul_sum]
    refine Finset.sum_bij
      (fun d _ ↦ ⟨Fin.init d.1, fun i j hij ↦ d.2 (Fin.castSucc_le_castSucc_iff.mpr hij)⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun d₁ hd₁ d₂ hd₂ h ↦ by
        have h1 : (d₁.1 (Fin.last q) : ℕ) = p + 1 := by
          have hlt := (d₁.1 (Fin.last q)).isLt; have := (Finset.mem_filter.mp hd₁).2; omega
        have h2 : (d₂.1 (Fin.last q) : ℕ) = p + 1 := by
          have hlt := (d₂.1 (Fin.last q)).isLt; have := (Finset.mem_filter.mp hd₂).2; omega
        refine Subtype.ext (funext fun i ↦ ?_)
        induction i using Fin.lastCases with
        | last => exact Fin.ext (by omega)
        | cast j => exact congrArg (fun f : {d : Fin q → Fin (p + 2) // Monotone d} ↦ f.1 j) h)
      (fun d _ ↦ by
        let lastVal : Fin (p + 2) := ⟨p + 1, by omega⟩
        have hmono : Monotone (Fin.snoc d.1 lastVal) := by
          intro i j hij
          induction i using Fin.lastCases with
          | last =>
            have hi_last : j = Fin.last q := le_antisymm (Fin.le_last j) hij
            subst hi_last; exact le_rfl
          | cast i' =>
            induction j using Fin.lastCases with
            | last => simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.le_def, lastVal]; omega
            | cast j' =>
              simp only [Fin.snoc_castSucc]
              exact d.2 (Fin.castSucc_le_castSucc_iff.mp hij)
        refine ⟨⟨Fin.snoc d.1 lastVal, hmono⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [lastVal]⟩,
          Subtype.ext (funext fun i ↦
            Fin.snoc_castSucc (α := fun _ ↦ Fin (p + 2)) lastVal d.1 i)⟩)
      (fun d hd ↦ by
        have hlast : (d.1 (Fin.last q) : ℕ) = p + 1 := by
          have hlt := (d.1 (Fin.last q)).isLt; have := (Finset.mem_filter.mp hd).2; omega
        rw [Fin.prod_univ_castSucc, hlast, mul_comm]; rfl)

private lemma differentiable_symmBinomialCosSum (m n : ℕ) :
    Differentiable ℝ (symmBinomialCosSum m n) := by
  unfold symmBinomialCosSum binomialCosSum
  intro θ; dsimp only; exact DifferentiableAt.fun_sum fun k _ ↦ by fun_prop

private lemma differentiable_deriv_symmBinomialCosSum (m n : ℕ) :
    Differentiable ℝ (deriv (symmBinomialCosSum m n)) := by
  by_cases hm : 1 ≤ m
  · have hderiv : deriv (symmBinomialCosSum m n) = fun t : ℝ ↦
        -(n : ℝ) * binomialSinSum m m n t +
          (m : ℝ) * shiftedBinomialSinSum (m - 1) m ((n : ℤ) - 1) t :=
      funext fun t ↦ (hasDerivAt_binomialCosSum hm m (n : ℤ) t).deriv
    rw [hderiv]; unfold binomialSinSum shiftedBinomialSinSum
    intro θ; dsimp only
    exact DifferentiableAt.add
      ((DifferentiableAt.fun_sum fun k _ ↦ by fun_prop).const_mul _)
      ((DifferentiableAt.fun_sum fun k _ ↦ by fun_prop).const_mul _)
  · have hm0 : m = 0 := by omega
    subst hm0
    have hconst : symmBinomialCosSum 0 n = fun _ ↦ if n = 0 then (1 : ℝ) else 0 := by
      ext θ
      by_cases hn0 : n = 0
      · subst hn0; simp [symmBinomialCosSum, binomialCosSum]
      · simp [hn0, symmBinomialCosSum_eq_zero_of_lt (by omega : 0 < n) θ]
    rw [hconst]; intro θ; simp

private lemma iteratedDeriv_two_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf1 : ∀ i ∈ s, Differentiable ℝ (f i))
    (hf2 : ∀ i ∈ s, Differentiable ℝ (deriv (f i))) (θ : ℝ) :
    iteratedDeriv 2 (fun t ↦ ∑ i ∈ s, f i t) θ = ∑ i ∈ s, iteratedDeriv 2 (f i) θ := by
  have hsum_eq : (fun t ↦ ∑ i ∈ s, f i t) = ∑ i ∈ s, f i :=
    funext fun t ↦ (Finset.sum_apply t s f).symm
  have hd1 : deriv (fun t ↦ ∑ i ∈ s, f i t) = fun t ↦ ∑ i ∈ s, deriv (f i) t :=
    funext fun t ↦ by rw [hsum_eq, deriv_sum fun i hi ↦ hf1 i hi t]
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
  have hsum_d : (fun t ↦ ∑ i ∈ s, deriv (f i) t) = ∑ i ∈ s, deriv (f i) :=
    funext fun t ↦ (Finset.sum_apply t s fun i ↦ deriv (f i)).symm
  rw [hsum_d, deriv_sum fun i hi ↦ hf2 i hi θ]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← iteratedDeriv_one, ← iteratedDeriv_succ']

private lemma iteratedDeriv_two_const_mul (c : ℝ) (f : ℝ → ℝ) (θ : ℝ) :
    iteratedDeriv 2 (fun t ↦ c * f t) θ = c * iteratedDeriv 2 f θ := by
  have hd1 : deriv (fun t ↦ c * f t) = fun t ↦ c * deriv f t :=
    funext fun t ↦ deriv_const_mul_field c
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1,
    show deriv (fun t ↦ c * deriv f t) θ = c * deriv (deriv f) θ from deriv_const_mul_field c,
    ← iteratedDeriv_one, ← iteratedDeriv_succ']

private lemma iteratedDeriv_two_symmBinomialCosSum_term (m n j k : ℕ)
    (hk : k < j + 1) (hjn : j + 1 ≤ n) (θ : ℝ) :
    ((-1 : ℝ) ^ k * ((m.descFactorial (j - k) : ℕ) : ℝ) ^ 2 *
      orderedTupleSqDiffSum (j - k) k n) *
      iteratedDeriv 2 (symmBinomialCosSum (m - (j - k)) (n - (j - k))) θ =
      ((-1 : ℝ) ^ k * ((m.descFactorial (j + 1 - k) : ℕ) : ℝ) ^ 2 *
        orderedTupleSqDiffSum (j - k) k n *
        symmBinomialCosSum (m - (j + 1 - k)) (n - (j + 1 - k)) θ) +
      ((-1 : ℝ) ^ (k + 1) * ((m.descFactorial (j - k) : ℕ) : ℝ) ^ 2 *
        (orderedTupleSqDiffSum (j - k) k n * ((n - (j - k) : ℕ) : ℝ) ^ 2) *
        symmBinomialCosSum (m - (j - k)) (n - (j - k)) θ) := by
  by_cases hm_pos : 1 ≤ m - (j - k)
  · rw [iteratedDeriv_two_symmBinomialCosSum hm_pos (by omega) θ]
    have hdesc : m.descFactorial (j - k) * (m - (j - k)) = m.descFactorial (j + 1 - k) := by
      rw [show j + 1 - k = (j - k) + 1 by omega, Nat.descFactorial_succ, mul_comm]
    have hdesc_r : ((m.descFactorial (j - k) : ℕ) : ℝ) ^ 2 *
        ((m - (j - k) : ℕ) : ℝ) ^ 2 = ((m.descFactorial (j + 1 - k) : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast (by rw [← mul_pow, hdesc])
    rw [show m - (j - k) - 1 = m - (j + 1 - k) by omega,
      show n - (j - k) - 1 = n - (j + 1 - k) by omega,
      show (-1 : ℝ) ^ (k + 1) = -(-1 : ℝ) ^ k by ring]
    linear_combination
      (-1 : ℝ) ^ k * orderedTupleSqDiffSum (j - k) k n *
        symmBinomialCosSum (m - (j + 1 - k)) (n - (j + 1 - k)) θ * hdesc_r
  · have hdesc0 : m.descFactorial (j + 1 - k) = 0 :=
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    have hm_lt_n : m - (j - k) < n - (j - k) := by omega
    have hcos0 : symmBinomialCosSum (m - (j - k)) (n - (j - k)) = fun _ ↦ 0 :=
      funext fun t ↦ symmBinomialCosSum_eq_zero_of_lt hm_lt_n t
    have hcos_val : symmBinomialCosSum (m - (j - k)) (n - (j - k)) θ = 0 :=
      symmBinomialCosSum_eq_zero_of_lt hm_lt_n θ
    rw [hcos_val, hcos0, iteratedDeriv_const, hdesc0]; simp

/-- Higher even derivative formula for `symmBinomialCosSum`: for $j \le n$,
$\frac{d^{2j}}{d\theta^{2j}} C_{m,n}(\theta) = \sum_{k=0}^j (-1)^k (m^{\underline{j-k}})^2
W_{j-k, k}(n) C_{m-(j-k), n-(j-k)}(\theta)$. -/
theorem iteratedDeriv_two_mul_symmBinomialCosSum (m n j : ℕ) (hjn : j ≤ n) (θ : ℝ) :
    iteratedDeriv (2 * j) (symmBinomialCosSum m n) θ =
      ∑ k ∈ Finset.range (j + 1),
        (-1 : ℝ) ^ k * ((m.descFactorial (j - k) : ℕ) : ℝ) ^ 2 *
          orderedTupleSqDiffSum (j - k) k n *
          symmBinomialCosSum (m - (j - k)) (n - (j - k)) θ := by
  induction j generalizing m n θ with
  | zero => simp
  | succ j ih =>
    have hfun : iteratedDeriv (2 * (j + 1)) (symmBinomialCosSum m n) =
        iteratedDeriv 2 (iteratedDeriv (2 * j) (symmBinomialCosSum m n)) := by
      rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
        show 2 * (j + 1) = 2 + 2 * j by omega, Function.iterate_add_apply]
    have hih_fun : iteratedDeriv (2 * j) (symmBinomialCosSum m n) = fun t : ℝ ↦
        ∑ k ∈ Finset.range (j + 1),
          ((-1 : ℝ) ^ k * ((m.descFactorial (j - k) : ℕ) : ℝ) ^ 2 *
            orderedTupleSqDiffSum (j - k) k n) *
            symmBinomialCosSum (m - (j - k)) (n - (j - k)) t :=
      funext fun t ↦ ih m n (by omega) t
    rw [hfun, hih_fun, iteratedDeriv_two_sum]
    · simp_rw [iteratedDeriv_two_const_mul]
      rw [Finset.sum_congr rfl fun k hk ↦
          iteratedDeriv_two_symmBinomialCosSum_term m n j k (Finset.mem_range.mp hk) hjn θ,
        Finset.sum_add_distrib]
      let F : ℕ → ℝ := fun k ↦
        (-1 : ℝ) ^ k * ((m.descFactorial (j + 1 - k) : ℕ) : ℝ) ^ 2 *
          orderedTupleSqDiffSum (j - k) k n *
          symmBinomialCosSum (m - (j + 1 - k)) (n - (j + 1 - k)) θ
      let G : ℕ → ℝ := fun k ↦
        (-1 : ℝ) ^ k * ((m.descFactorial (j + 1 - k) : ℕ) : ℝ) ^ 2 *
          (orderedTupleSqDiffSum (j + 1 - k) (k - 1) n *
            ((n - (j + 1 - k) : ℕ) : ℝ) ^ 2) *
          symmBinomialCosSum (m - (j + 1 - k)) (n - (j + 1 - k)) θ
      have hG_eq : (∑ k ∈ Finset.range (j + 1),
          (-1 : ℝ) ^ (k + 1) * ((m.descFactorial (j - k) : ℕ) : ℝ) ^ 2 *
            (orderedTupleSqDiffSum (j - k) k n * ((n - (j - k) : ℕ) : ℝ) ^ 2) *
            symmBinomialCosSum (m - (j - k)) (n - (j - k)) θ) =
          ∑ k ∈ Finset.Ico 1 (j + 2), G k := by
        refine Finset.sum_bij (fun k _ ↦ k + 1)
          (fun k hk ↦ by rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega)
          (fun _ _ _ _ h ↦ by omega)
          (fun k hk ↦ by
            rw [Finset.mem_Ico] at hk
            exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩)
          (fun k hk ↦ by
            rw [Finset.mem_range] at hk; dsimp only [G]
            rw [show j + 1 - (k + 1) = j - k by omega, show k + 1 - 1 = k by omega])
      have hF_split : (∑ k ∈ Finset.range (j + 1), F k) =
          F 0 + ∑ k ∈ Finset.Ico 1 (j + 1), F k := by
        rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < j + 1)]
      have hG_split : (∑ k ∈ Finset.Ico 1 (j + 2), G k) =
          (∑ k ∈ Finset.Ico 1 (j + 1), G k) + G (j + 1) :=
        Finset.sum_Ico_succ_top (a := 1) (b := j + 1) (by omega) G
      have hF0 : (-1 : ℝ) ^ 0 * ((m.descFactorial (j + 1 - 0) : ℕ) : ℝ) ^ 2 *
          orderedTupleSqDiffSum (j + 1 - 0) 0 n *
          symmBinomialCosSum (m - (j + 1 - 0)) (n - (j + 1 - 0)) θ = F 0 := by
        dsimp only [F]; simp
      have hGj1 : (-1 : ℝ) ^ (j + 1) * ((m.descFactorial (j + 1 - (j + 1)) : ℕ) : ℝ) ^ 2 *
          orderedTupleSqDiffSum (j + 1 - (j + 1)) (j + 1) n *
          symmBinomialCosSum (m - (j + 1 - (j + 1))) (n - (j + 1 - (j + 1))) θ = G (j + 1) := by
        dsimp only [G]
        rw [show j + 1 - (j + 1) = 0 by omega, show j + 1 - 1 = j by omega,
          show n - 0 = n by omega, orderedTupleSqDiffSum_zero_left,
          orderedTupleSqDiffSum_zero_left, show 2 * (j + 1) = 2 * j + 2 by omega, pow_add]
        ring
      have hTarget_split : (∑ k ∈ Finset.range (j + 2),
          (-1 : ℝ) ^ k * ((m.descFactorial (j + 1 - k) : ℕ) : ℝ) ^ 2 *
            orderedTupleSqDiffSum (j + 1 - k) k n *
            symmBinomialCosSum (m - (j + 1 - k)) (n - (j + 1 - k)) θ) =
          F 0 + (∑ k ∈ Finset.Ico 1 (j + 1),
            (-1 : ℝ) ^ k * ((m.descFactorial (j + 1 - k) : ℕ) : ℝ) ^ 2 *
              orderedTupleSqDiffSum (j + 1 - k) k n *
              symmBinomialCosSum (m - (j + 1 - k)) (n - (j + 1 - k)) θ) +
          G (j + 1) := by
        rw [← Nat.Ico_zero_eq_range, Finset.sum_Ico_succ_top (a := 0) (b := j + 1) (by omega),
          Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < j + 1), hF0, hGj1]
      have hmid : (∑ k ∈ Finset.Ico 1 (j + 1), F k) + ∑ k ∈ Finset.Ico 1 (j + 1), G k =
          ∑ k ∈ Finset.Ico 1 (j + 1),
            (-1 : ℝ) ^ k * ((m.descFactorial (j + 1 - k) : ℕ) : ℝ) ^ 2 *
              orderedTupleSqDiffSum (j + 1 - k) k n *
              symmBinomialCosSum (m - (j + 1 - k)) (n - (j + 1 - k)) θ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Ico] at hk; dsimp only [F, G]
        set p₀ : ℕ := j - k
        set k₀ : ℕ := k - 1
        have hp₀ : j + 1 - k = p₀ + 1 := by omega
        have hk₀ : k = k₀ + 1 := by omega
        have hsub_n : ((n - (p₀ + 1) : ℕ) : ℝ) = (n : ℝ) - ((p₀ + 1 : ℕ) : ℝ) :=
          Nat.cast_sub (by omega)
        have hrec := orderedTupleSqDiffSum_succ p₀ k₀ (n : ℝ)
        rw [hp₀, hk₀, hsub_n, hrec]; ring
      rw [hG_eq, hF_split, hG_split, hTarget_split]; linarith
    · intro k _; exact (differentiable_symmBinomialCosSum _ _).const_mul _
    · intro k _
      have hd : deriv (fun t : ℝ ↦
          ((-1 : ℝ) ^ k * ((m.descFactorial (j - k) : ℕ) : ℝ) ^ 2 *
            orderedTupleSqDiffSum (j - k) k n) *
            symmBinomialCosSum (m - (j - k)) (n - (j - k)) t) =
          fun t : ℝ ↦
            ((-1 : ℝ) ^ k * ((m.descFactorial (j - k) : ℕ) : ℝ) ^ 2 *
              orderedTupleSqDiffSum (j - k) k n) *
              deriv (symmBinomialCosSum (m - (j - k)) (n - (j - k))) t :=
        funext fun t ↦ deriv_const_mul_field _
      rw [hd]; exact (differentiable_deriv_symmBinomialCosSum _ _).const_mul _

private lemma tendsto_orderedTupleSqDiffSum_div_pow_aux (p q : ℕ) (m : ℝ) :
    Tendsto (fun t : ℝ ↦ orderedTupleSqDiffSum p q (t + m) / t ^ (2 * q))
      Filter.atTop (nhds ((p + q).choose q : ℝ)) := by
  induction q generalizing p with
  | zero => simp
  | succ q ih_q =>
    induction p with
    | zero =>
      simp only [orderedTupleSqDiffSum_zero_left, zero_add, Nat.choose_self, Nat.cast_one]
      have hdiv : (fun t : ℝ ↦ (t + m) ^ (2 * (q + 1)) / t ^ (2 * (q + 1))) =ᶠ[Filter.atTop]
          fun t : ℝ ↦ (1 + m / t) ^ (2 * (q + 1)) := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
        rw [← div_pow, add_div, div_self ht.ne']
      refine Tendsto.congr' hdiv.symm ?_
      have hbase : Tendsto (fun t : ℝ ↦ 1 + m / t) Filter.atTop (nhds (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
      simpa using hbase.pow (2 * (q + 1))
    | succ p ih_p =>
      have hrec : ∀ t : ℝ,
          orderedTupleSqDiffSum (p + 1) (q + 1) (t + m) / t ^ (2 * (q + 1)) =
            orderedTupleSqDiffSum p (q + 1) (t + m) / t ^ (2 * (q + 1)) +
              ((t + m - ((p + 1 : ℕ) : ℝ)) / t) ^ 2 *
                (orderedTupleSqDiffSum (p + 1) q (t + m) / t ^ (2 * q)) := fun t ↦ by
        rw [orderedTupleSqDiffSum_succ, add_div]
        congr 1; rw [show 2 * (q + 1) = 2 + 2 * q by omega, pow_add]; ring
      simp_rw [hrec]
      have h2 : Tendsto (fun t : ℝ ↦ ((t + m - ((p + 1 : ℕ) : ℝ)) / t) ^ 2)
          Filter.atTop (nhds ((1 : ℝ) ^ 2)) := by
        have hlin : (fun t : ℝ ↦ (t + m - ((p + 1 : ℕ) : ℝ)) / t) =ᶠ[Filter.atTop]
            fun t : ℝ ↦ 1 + (m - ((p + 1 : ℕ) : ℝ)) / t := by
          filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
          field_simp [ht.ne']; ring
        have hbase : Tendsto (fun t : ℝ ↦ 1 + (m - ((p + 1 : ℕ) : ℝ)) / t)
            Filter.atTop (nhds (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
        simpa using (Tendsto.congr' hlin.symm hbase).pow 2
      have hsum := ih_p.add (h2.mul (ih_q (p + 1)))
      have hchoose : ((p + (q + 1)).choose (q + 1) : ℝ) +
          (1 : ℝ) ^ 2 * (((p + 1) + q).choose q : ℝ) =
          (((p + 1) + (q + 1)).choose (q + 1) : ℝ) := by
        have hnat : (p + q + 1).choose (q + 1) + (p + q + 1).choose q =
            (p + q + 2).choose (q + 1) := by
          rw [add_comm ((p + q + 1).choose (q + 1))]
          exact (Nat.choose_succ_succ (p + q + 1) q).symm
        have hcast : ((p + q + 1).choose (q + 1) : ℝ) + ((p + q + 1).choose q : ℝ) =
            ((p + q + 2).choose (q + 1) : ℝ) := by exact_mod_cast hnat
        rw [show p + (q + 1) = p + q + 1 by omega,
          show p + 1 + q = p + q + 1 by omega,
          show p + 1 + (q + 1) = p + q + 2 by omega]
        linarith
      rwa [hchoose] at hsum

/-- Polynomial-growth asymptotic for `orderedTupleSqDiffSum`: for $k \le j$ and
$m \in \mathbb{R}$, $W_{j - k, k}(t + m) / t^{2k} \to \binom{j}{k}$ as $t \to \infty$. -/
theorem tendsto_orderedTupleSqDiffSum_div_pow (j k : ℕ) (hkj : k ≤ j) (m : ℝ) :
    Tendsto (fun t : ℝ ↦ orderedTupleSqDiffSum (j - k) k (t + m) / t ^ (2 * k))
      Filter.atTop (nhds (j.choose k : ℝ)) := by
  have h := tendsto_orderedTupleSqDiffSum_div_pow_aux (j - k) k m
  rwa [Nat.sub_add_cancel hkj] at h

end Papers.arxiv_2505_05792
