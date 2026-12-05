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

public import PaperLib.Analysis.Fourier.CosinePolynomial
public import PaperLib.NumericalAnalysis.FiniteDifference.HermiteInterpolation
public import PaperLib.NumericalAnalysis.FiniteDifference.HybridVariable
public import Papers.arxiv_2505_05792.Preliminaries
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Stability Barrier for Hybrid-Variable Discretizations

This module formalizes Section 3.1 and Appendix B of Xianyi Zeng,
*"On the Stability Barrier of Hermite Type Discretizations of Advection Equations"*
(`arXiv:2505.05792`, `arXiv:2505.05792v1`) on continuous stencils `(l, r, l', r')`
(`l' ≤ l ≤ l' + 1`, `r' ≤ r ≤ r' + 1`, `L = l + l'`, `R = r + r'`):

1. **Trigonometric cosine polynomial bound**: if $\sum_{k=0}^n c_k \cos(k \theta) \ge 0$ on
   $[0, \pi]$ and $c_0 > 0$ (or the polynomial is not identically zero), then $|c_k| < 2 c_0$
   for all $1 \le k \le n$ (`trigPoly_abs_coeff_lt_two_mul_const`,
   `trigPoly_abs_coeff_lt_two_mul_const_of_ne_zero`).
2. **Cosine expansion of $\mathrm{Re}\,H(\theta)$**: expansion of the real part of the nodal
   Fourier symbol `hvSymbolH` as a cosine polynomial with coefficients `reHSymbolCoeff`
   (`hvSymbolH_re_eq_cosPolyEval`) and the necessary positivity bound
   `reHSymbolCoeff_abs_lt_two_mul_const`.
3. **General stability barrier across all four stencil parity classes**: if
   $\mathrm{Re}\,H(\theta) > 0$ for all $\theta \in (0, \pi]$, then
   $$L - R < \min\bigl(2 R + 7,\; 9 + \sqrt{21 R + 49}\bigr)$$
   proved across all four parity families (`hv_stability_barrier_case1`,
   `hv_stability_barrier_case2`, `hv_stability_barrier_case3`, `hv_stability_barrier_case4`, and
   `hv_general_stability_barrier`).
4. **Jensen/concavity counterexample**: concrete refutation at $t = 2, k = 3$ of the source's
   concavity claim on $x \mapsto \ln(1 + k / x)$ (`thm_bar_sqrt_jensen_counterexample`).

## Main declarations

* `Papers.«arxiv-2505.05792».trigPoly_abs_coeff_lt_two_mul_const`,
  `Papers.«arxiv-2505.05792».trigPoly_abs_coeff_lt_two_mul_const_of_ne_zero`.
* `Papers.«arxiv-2505.05792».reHSymbolCoeff`,
  `Papers.«arxiv-2505.05792».hvSymbolH_re_eq_cosPolyEval`,
  `Papers.«arxiv-2505.05792».reHSymbolCoeff_abs_lt_two_mul_const`.
* `Papers.«arxiv-2505.05792».hv_stability_barrier_case1`,
  `Papers.«arxiv-2505.05792».hv_stability_barrier_case2`,
  `Papers.«arxiv-2505.05792».hv_stability_barrier_case3`,
  `Papers.«arxiv-2505.05792».hv_stability_barrier_case4`,
  `Papers.«arxiv-2505.05792».hv_general_stability_barrier`,
  `Papers.«arxiv-2505.05792».hv_general_stability_barrier_pair`,
  `Papers.«arxiv-2505.05792».not_isHvStable_of_barrier_violated`.
* `Papers.«arxiv-2505.05792».thm_bar_sqrt_jensen_counterexample`.

## Source correspondence

* `section_bar.tex` (Section 3.1, Lemma 3.4, Theorem 3.1): `trigPoly_abs_coeff_lt_two_mul_const`,
  `trigPoly_abs_coeff_lt_two_mul_const_of_ne_zero`, `reHSymbolCoeff`,
  `hvSymbolH_re_eq_cosPolyEval`, `reHSymbolCoeff_abs_lt_two_mul_const`,
  `hv_stability_barrier_case1`, `hv_general_stability_barrier`,
  `thm_bar_sqrt_jensen_counterexample`.
* `app_sqrt.tex` (Appendix B):
  `hv_stability_barrier_case2`, `hv_stability_barrier_case3`, `hv_stability_barrier_case4`.

## Formalization notes

* In `section_bar.tex` and `app_sqrt.tex`, the proof of the square-root bound asserts that
  $x \mapsto \ln(1 + k / x)$ is concave on $(0, \infty)$, whereas for $k > 0$ its second
  derivative $1 / x^2 - 1 / (x + k)^2$ is strictly positive, so $x \mapsto \ln(1 + k / x)$ is
  strictly convex on $(0, \infty)$ and Jensen's inequality reverses the claimed bound.
  `thm_bar_sqrt_jensen_counterexample` exhibits the explicit counterexample $t = 2, k = 3$
  ($m = 6 \le 2 t + 3$), and the barrier proofs here replace that step with the elementary
  convexity bound $2^x \le 1 + x$ on $[0, 1]$.
-/

@[expose] public section

open Filter Finset NumericalAnalysis

namespace Papers.arxiv_2505_05792

/-! ### 1. Trigonometric Polynomial Bound and Cosine Expansion of `Re H(θ)` -/

section CosineExpansion

/-- For a trigonometric cosine polynomial $\sum_{k=0}^n c_k \cos(k \theta)$ that is nonnegative
on $[0, \pi]$ and has strictly positive constant term $c_0 > 0$, every higher coefficient
satisfies $|c_k| < 2 c_0$ for $1 \le k \le n$. -/
theorem trigPoly_abs_coeff_lt_two_mul_const {n : ℕ} {c : ℕ → ℝ}
    (hnonneg : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, 0 ≤ Real.cosPolyEval n c θ)
    (hc0 : 0 < c 0) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    |c k| < 2 * c 0 :=
  Real.abs_cosPolyCoeff_lt_two_mul_const_of_pos hnonneg hc0 hk1 hkn

/-- For a trigonometric cosine polynomial $\sum_{k=0}^n c_k \cos(k \theta)$ that is nonnegative
on $[0, \pi]$ and not identically zero there, every higher coefficient satisfies
$|c_k| < 2 c_0$ for $1 \le k \le n$. -/
theorem trigPoly_abs_coeff_lt_two_mul_const_of_ne_zero {n : ℕ} {c : ℕ → ℝ}
    (hnonneg : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, 0 ≤ Real.cosPolyEval n c θ)
    (hne : ∃ θ₀ ∈ Set.Icc (0 : ℝ) Real.pi, Real.cosPolyEval n c θ₀ ≠ 0)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    |c k| < 2 * c 0 :=
  Real.abs_cosPolyCoeff_lt_two_mul_const hnonneg hne hk1 hkn

/-- Cosine-expansion coefficients $h_k$ of $\mathrm{Re}\,H(\theta)$ for a hybrid-variable
stencil $(l, r, l', r')$: $h_0 = \beta_0$, $h_k = \beta_k + \beta_{-k}$ for
$1 \le k \le r'$, $h_k = \beta_{-k}$ for $r' < k \le l'$, and $0$ for $k > l'$. -/
noncomputable def reHSymbolCoeff (l r l' r' k : ℕ) : ℝ :=
  if k = 0 then hvNodeWeight l r l' r' 0
  else if k ≤ r' then hvNodeWeight l r l' r' (k : ℤ) + hvNodeWeight l r l' r' (-(k : ℤ))
  else if k ≤ l' then hvNodeWeight l r l' r' (-(k : ℤ))
  else 0

/-- Definitional unfolding of `Papers.«arxiv-2505.05792».reHSymbolCoeff`. -/
theorem reHSymbolCoeff_def (l r l' r' k : ℕ) :
    reHSymbolCoeff l r l' r' k =
      if k = 0 then hvNodeWeight l r l' r' 0
      else if k ≤ r' then
        hvNodeWeight l r l' r' (k : ℤ) + hvNodeWeight l r l' r' (-(k : ℤ))
      else if k ≤ l' then hvNodeWeight l r l' r' (-(k : ℤ))
      else 0 := rfl

@[simp, grind =]
theorem reHSymbolCoeff_zero (l r l' r' : ℕ) :
    reHSymbolCoeff l r l' r' 0 = hvNodeWeight l r l' r' 0 := by
  simp [reHSymbolCoeff_def]

theorem reHSymbolCoeff_of_le {l r l' r' k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r') :
    reHSymbolCoeff l r l' r' k =
      hvNodeWeight l r l' r' (k : ℤ) + hvNodeWeight l r l' r' (-(k : ℤ)) := by
  have hk0 : k ≠ 0 := by omega
  rw [reHSymbolCoeff_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hk0),
    ite_eq_left_iff.mpr (fun h ↦ absurd hkr h)]

theorem reHSymbolCoeff_of_lt_le {l r l' r' k : ℕ} (hrk : r' < k) (hkl : k ≤ l') :
    reHSymbolCoeff l r l' r' k = hvNodeWeight l r l' r' (-(k : ℤ)) := by
  have hk0 : k ≠ 0 := by omega
  have hnot : ¬(k ≤ r') := by omega
  rw [reHSymbolCoeff_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hk0),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
    ite_eq_left_iff.mpr (fun h ↦ absurd hkl h)]

theorem reHSymbolCoeff_of_gt {l r l' r' k : ℕ} (hrl : r' ≤ l') (hlk : l' < k) :
    reHSymbolCoeff l r l' r' k = 0 := by
  have hk0 : k ≠ 0 := by omega
  have hnot1 : ¬(k ≤ r') := by omega
  have hnot2 : ¬(k ≤ l') := by omega
  rw [reHSymbolCoeff_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hk0),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2)]

/-- Cosine polynomial expansion of $\mathrm{Re}\,H(\theta)$ for any stencil with $r' \le l'$. -/
theorem hvSymbolH_re_eq_cosPolyEval {l r l' r' : ℕ} (hrl : r' ≤ l') (θ : ℝ) :
    (hvSymbolH l r l' r' θ).re = Real.cosPolyEval l' (reHSymbolCoeff l r l' r') θ := by
  rw [hvSymbolH_re_eq_cos_sum hrl θ, Real.cosPolyEval_def]
  have hrange : Finset.range (l' + 1) = insert 0 (Finset.Icc 1 l') := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnot0 : (0 : ℕ) ∉ Finset.Icc 1 l' := by simp
  have hsplit : Finset.Icc 1 l' = Finset.Icc 1 r' ∪ Finset.Icc (r' + 1) l' := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 r') (Finset.Icc (r' + 1) l') :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      simp only [Finset.mem_Icc] at h1 h2
      omega
  rw [hrange, Finset.sum_insert hnot0, hsplit, Finset.sum_union hdisj]
  have h0 : reHSymbolCoeff l r l' r' 0 * Real.cos (((0 : ℕ) : ℝ) * θ) =
      hvNodeWeight l r l' r' 0 := by
    simp
  have hsum1 :
      ∑ k ∈ Finset.Icc 1 r', reHSymbolCoeff l r l' r' k * Real.cos ((k : ℝ) * θ) =
      ∑ k ∈ Finset.Icc 1 r',
        (hvNodeWeight l r l' r' (k : ℤ) + hvNodeWeight l r l' r' (-(k : ℤ))) *
          Real.cos ((k : ℝ) * θ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_Icc.mp hk
    rw [reHSymbolCoeff_of_le hk'.1 hk'.2]
  have hsum2 :
      ∑ k ∈ Finset.Icc (r' + 1) l', reHSymbolCoeff l r l' r' k * Real.cos ((k : ℝ) * θ) =
      ∑ k ∈ Finset.Icc (r' + 1) l',
        hvNodeWeight l r l' r' (-(k : ℤ)) * Real.cos ((k : ℝ) * θ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_Icc.mp hk
    rw [reHSymbolCoeff_of_lt_le (by omega) hk'.2]
  rw [h0, hsum1, hsum2]
  ring

/-- Necessary coefficient bound $|h_k| < 2 h_0$ ($1 \le k \le l'$) whenever $r' \le l'$,
$0 < \beta_0$, and $\mathrm{Re}\,H(\theta) > 0$ for all $\theta \in (0, \pi]$. -/
theorem reHSymbolCoeff_abs_lt_two_mul_const {l r l' r' : ℕ} (hrl : r' ≤ l')
    (h0 : 0 < hvNodeWeight l r l' r' 0)
    (hpos : ∀ θ ∈ Set.Ioc (0 : ℝ) Real.pi, 0 < (hvSymbolH l r l' r' θ).re)
    {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ l') :
    |reHSymbolCoeff l r l' r' k| < 2 * reHSymbolCoeff l r l' r' 0 := by
  have hnonneg : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      0 ≤ Real.cosPolyEval l' (reHSymbolCoeff l r l' r') θ := by
    intro θ hθ
    rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
    · set u : ℕ → ℝ := fun n ↦ Real.pi / ((n : ℝ) + 1)
      have hu_mem : ∀ n : ℕ, u n ∈ Set.Ioc (0 : ℝ) Real.pi := fun n ↦
        ⟨div_pos Real.pi_pos (by positivity), div_le_self Real.pi_nonneg (by linarith)⟩
      have hu_nonneg : ∀ n : ℕ, 0 ≤ Real.cosPolyEval l' (reHSymbolCoeff l r l' r') (u n) :=
        fun n ↦ by
          rw [← hvSymbolH_re_eq_cosPolyEval hrl]
          exact le_of_lt (hpos (u n) (hu_mem n))
      have hu_tendsto : Tendsto u atTop (nhds (0 : ℝ)) := by
        simpa [u] using tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      have hcont :=
        (Real.continuous_cosPolyEval l' (reHSymbolCoeff l r l' r')).continuousAt (x := 0)
      exact le_of_tendsto_of_tendsto' tendsto_const_nhds (hcont.tendsto.comp hu_tendsto)
        hu_nonneg
    · rw [← hvSymbolH_re_eq_cosPolyEval hrl]
      exact le_of_lt (hpos θ ⟨hθ_pos, hθ.2⟩)
  exact trigPoly_abs_coeff_lt_two_mul_const hnonneg (by simpa using h0) hk1 hkl

end CosineExpansion

/-! ### 2. Factorial Ratio Formulas and Elementary Analytical Estimates -/

section BarrierHelpers

private lemma nat_cast_eq_of_le {m n : ℕ} (h : n ≤ m) :
    (m : ℝ) = (n : ℝ) + ((m - n : ℕ) : ℝ) := by
  exact_mod_cast (Nat.add_sub_of_le h).symm

private lemma nat_div_add_le {k a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (k : ℝ) / (b : ℝ) ≤ (k : ℝ) / (a : ℝ) :=
  div_le_div_of_nonneg_left (Nat.cast_nonneg k) (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr hab)

private lemma stencilHarmonicDiff_zero_eq_sum_Icc {a b : ℕ} (hba : b ≤ a) :
    stencilHarmonicDiff a b 0 = ∑ j ∈ Finset.Icc (b + 1) a, (1 : ℝ) / j := by
  rw [stencilHarmonicDiff_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h)]
  have hsplit : Finset.range a = Finset.range b ∪ Finset.Ico b a := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range b) (Finset.Ico b a) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  rw [show ((a : ℤ) + 0).toNat = a from rfl, show ((b : ℤ) - 0).toNat = b from rfl,
    show (harmonic a : ℝ) = ∑ i ∈ Finset.range a, (1 : ℝ) / ((i : ℝ) + 1) by simp [harmonic],
    show (harmonic b : ℝ) = ∑ i ∈ Finset.range b, (1 : ℝ) / ((i : ℝ) + 1) by simp [harmonic],
    hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
  refine Finset.sum_bij (fun i _ ↦ i + 1)
    (fun i hi ↦ by rw [Finset.mem_Ico] at hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun i₁ _ i₂ _ hEq ↦ by omega)
    (fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun i _ ↦ by push_cast; rfl)

private lemma sum_inv_Icc_shift (t n : ℕ) :
    ∑ j ∈ Finset.Icc (t + 1) (t + n), (1 : ℝ) / j =
      ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / ((t : ℝ) + j) := by
  refine Finset.sum_bij (fun j _ ↦ j - t)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun j₁ hj₁ j₂ hj₂ hEq ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
    (fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      exact ⟨t + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      rw [Nat.cast_sub (by omega : t ≤ j)]
      ring_nf)

private lemma sum_inv_Icc_succ_eq (t m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / (((t + 1 : ℕ) : ℝ) + j) =
      (∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / ((t : ℝ) + j)) -
        1 / ((t : ℝ) + 1) + 1 / ((t : ℝ) + (m : ℝ) + 1) := by
  have hbij :
      ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / (((t + 1 : ℕ) : ℝ) + j) =
      ∑ j ∈ Finset.Icc 2 (m + 1), (1 : ℝ) / ((t : ℝ) + j) := by
    refine Finset.sum_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun j₁ _ j₂ _ hEq ↦ by omega)
      (fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun j _ ↦ by push_cast; ring_nf)
  have h1 : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsumA : ∑ j ∈ Finset.Icc 1 (m + 1), (1 : ℝ) / ((t : ℝ) + j) =
      1 / ((t : ℝ) + 1) + ∑ j ∈ Finset.Icc 2 (m + 1), (1 : ℝ) / ((t : ℝ) + j) := by
    rw [h1, Finset.sum_insert (by simp)]; push_cast; rfl
  have hsumB : ∑ j ∈ Finset.Icc 1 (m + 1), (1 : ℝ) / ((t : ℝ) + j) =
      (∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / ((t : ℝ) + j)) + 1 / ((t : ℝ) + (m : ℝ) + 1) := by
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]; push_cast; ring_nf
  linarith

private lemma sum_inv_pair_succ_eq (t m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, ((1 : ℝ) / (((t + 1 : ℕ) : ℝ) + j) + (1 : ℝ) / ((t : ℝ) + j)) =
      2 * (∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / ((t : ℝ) + j)) -
        1 / ((t : ℝ) + 1) + 1 / ((t : ℝ) + (m : ℝ) + 1) := by
  rw [Finset.sum_add_distrib, sum_inv_Icc_succ_eq]
  have hsame : (∑ x ∈ Finset.Icc 1 m, (1 : ℝ) / ((t : ℝ) + x)) =
      ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / ((t : ℝ) + j) := rfl
  rw [hsame]
  ring

private lemma prod_Icc_sub_add_eq_factorial_div {n k : ℕ} (hkn : k ≤ n) :
    ∏ j ∈ Finset.Icc 1 k, ((n - k + j : ℕ) : ℝ) =
      (n.factorial : ℝ) / ((n - k).factorial : ℝ) := by
  induction k with
  | zero =>
    have hne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    simp [div_self hne]
  | @succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert 1 (Finset.Icc 2 (k + 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hshift :
        ∏ j ∈ Finset.Icc 2 (k + 1), ((n - (k + 1) + j : ℕ) : ℝ) =
        ∏ j ∈ Finset.Icc 1 k, ((n - k + j : ℕ) : ℝ) := by
      refine Finset.prod_bij (fun j _ ↦ j - 1)
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun j₁ hj₁ j₂ hj₂ hEq ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
        (fun j hj ↦ by
          rw [Finset.mem_Icc] at hj
          exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj; congr 1; omega)
    rw [hsplit, Finset.prod_insert (by simp), hshift, ih (by omega)]
    have hnk_ne : n - k ≠ 0 := Nat.sub_ne_zero_of_lt hkn
    have hfac : (n - k).factorial = (n - k) * (n - (k + 1)).factorial := by
      rw [show n - (k + 1) = (n - k) - 1 by omega]
      exact (Nat.mul_factorial_pred hnk_ne).symm
    have hne1 : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnk_ne
    have hne2 : ((n - (k + 1)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    rw [show n - (k + 1) + 1 = n - k by omega, hfac]
    push_cast
    field_simp [hne1, hne2]

private lemma prod_Icc_add_eq_factorial_div (b k : ℕ) :
    ∏ j ∈ Finset.Icc 1 k, ((b + j : ℕ) : ℝ) =
      ((b + k).factorial : ℝ) / (b.factorial : ℝ) := by
  induction k with
  | zero =>
    have hne : (b.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    simp [div_self hne]
  | @succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
    have hfac : (b + (k + 1)).factorial = (b + k + 1) * (b + k).factorial := by
      rw [show b + (k + 1) = (b + k) + 1 by omega, Nat.factorial_succ]
    have hne : (b.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    rw [hfac]; push_cast; field_simp [hne]; ring

private lemma stencilBinomRatio_neg_eq_prod_Icc {a b k : ℕ} (hka : k ≤ a) :
    stencilBinomRatio a b (-(k : ℤ)) =
      ∏ j ∈ Finset.Icc 1 k, (((a - k + j : ℕ) : ℝ) / ((b + j : ℕ) : ℝ)) := by
  rw [stencilBinomRatio_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h)]
  rw [show ((a : ℤ) + -(k : ℤ)).toNat = a - k by omega,
    show ((b : ℤ) - -(k : ℤ)).toNat = b + k by omega, Finset.prod_div_distrib,
    prod_Icc_sub_add_eq_factorial_div hka, prod_Icc_add_eq_factorial_div b k]
  have hne1 : ((a - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  have hne2 : (b.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  have hne3 : ((b + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  push_cast
  field_simp [hne1, hne2, hne3]

private lemma stencilBinomRatio_neg_eq_prod_one_add {a b k : ℕ} (hbka : b + k ≤ a) :
    stencilBinomRatio a b (-(k : ℤ)) =
      ∏ j ∈ Finset.Icc 1 k, (1 + ((a - b - k : ℕ) : ℝ) / ((b : ℝ) + j)) := by
  rw [stencilBinomRatio_neg_eq_prod_Icc (by omega)]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hj).1
  have hden : ((b : ℝ) + j) ≠ 0 := by positivity
  rw [show a - k + j = (b + j) + (a - b - k) by omega]
  push_cast
  field_simp [hden]

private lemma stencilBinomRatio_neg_one {a b : ℕ} (ha : 1 ≤ a) :
    stencilBinomRatio a b (-1) = (a : ℝ) / ((b : ℝ) + 1) := by
  have h := stencilBinomRatio_neg_eq_prod_Icc (b := b) ha
  simp only [Nat.cast_one, Finset.Icc_self, Finset.prod_singleton] at h
  rw [h, show a - 1 + 1 = a by omega]
  push_cast
  rfl

private lemma prod_Icc_lt_one {f : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hf0 : ∀ j ∈ Finset.Icc 1 k, 0 ≤ f j) (hf1 : ∀ j ∈ Finset.Icc 1 k, f j < 1) :
    ∏ j ∈ Finset.Icc 1 k, f j < 1 := by
  induction k with
  | zero => omega
  | @succ k ih =>
    rcases eq_or_lt_of_le hk with h1 | hk2
    · have hk0 : k = 0 := by omega
      subst hk0
      simpa using hf1 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
    · rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1)]
      have hprod_lt : ∏ j ∈ Finset.Icc 1 k, f j < 1 :=
        ih (by omega)
          (fun j hj ↦ hf0 j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
            Nat.le_succ_of_le (Finset.mem_Icc.mp hj).2⟩))
          (fun j hj ↦ hf1 j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
            Nat.le_succ_of_le (Finset.mem_Icc.mp hj).2⟩))
      have htop_nonneg := hf0 (k + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      have htop_lt := hf1 (k + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      have hmul : (∏ j ∈ Finset.Icc 1 k, f j) * f (k + 1) ≤ f (k + 1) := by
        simpa using mul_le_mul_of_nonneg_right hprod_lt.le htop_nonneg
      exact hmul.trans_lt htop_lt

private lemma stencilBinomRatio_pos_lt_one {a b k : ℕ} (hba : b ≤ a) (hk : 1 ≤ k) :
    0 ≤ stencilBinomRatio a b (k : ℤ) ∧ stencilBinomRatio a b (k : ℤ) < 1 := by
  by_cases hkb : k ≤ b
  · rw [stencilBinomRatio_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h)]
    rw [show ((a : ℤ) + (k : ℤ)).toNat = a + k by omega,
      show ((b : ℤ) - (k : ℤ)).toNat = b - k by omega]
    refine ⟨by positivity, ?_⟩
    have hprod :
        ((a.factorial * b.factorial : ℕ) : ℝ) /
          (((a + k).factorial * (b - k).factorial : ℕ) : ℝ) =
        ∏ j ∈ Finset.Icc 1 k, (((b - k + j : ℕ) : ℝ) / ((a + j : ℕ) : ℝ)) := by
      rw [Finset.prod_div_distrib, prod_Icc_sub_add_eq_factorial_div hkb,
        prod_Icc_add_eq_factorial_div a k]
      have hne1 : ((b - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
      have hne2 : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
      have hne3 : ((a + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
      push_cast
      field_simp [hne1, hne2, hne3]
    rw [hprod]
    refine prod_Icc_lt_one hk (fun j _ ↦ by positivity) (fun j hj ↦ ?_)
    rw [Finset.mem_Icc] at hj
    rw [div_lt_one (Nat.cast_pos.mpr (by omega : 0 < a + j))]
    exact_mod_cast (by omega : b - k + j < a + j)
  · rw [stencilBinomRatio_eq_zero_of_gt (by omega)]
    exact ⟨le_rfl, zero_lt_one⟩

private lemma reHSymbolCoeff_prod_lt_one_add {l r l' r' k : ℕ}
    (hrl' : r' ≤ l') (hrl : r ≤ l) (h0 : 0 < hvNodeWeight l r l' r' 0)
    (hpos : ∀ θ ∈ Set.Ioc (0 : ℝ) Real.pi, 0 < (hvSymbolH l r l' r' θ).re)
    (hk1 : 1 ≤ k) (hkl : k ≤ l') :
    stencilBinomRatio l r (-(k : ℤ)) * stencilBinomRatio l' r' (-(k : ℤ)) <
      1 + (k : ℝ) * hvNodeWeight l r l' r' 0 := by
  have habs := reHSymbolCoeff_abs_lt_two_mul_const hrl' h0 hpos hk1 hkl
  rw [reHSymbolCoeff_zero] at habs
  have hle : reHSymbolCoeff l r l' r' k < 2 * hvNodeWeight l r l' r' 0 :=
    (le_abs_self _).trans_lt habs
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hk_mem_neg : -(k : ℤ) ∈ Finset.Icc (-(l' : ℤ)) r' :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hneg_k_ne : (-(k : ℤ)) ≠ 0 := by omega
  have hlow : (2 / (k : ℝ)) *
      (stencilBinomRatio l r (-(k : ℤ)) * stencilBinomRatio l' r' (-(k : ℤ)) - 1) ≤
      reHSymbolCoeff l r l' r' k := by
    by_cases hkr : k ≤ r'
    · rw [reHSymbolCoeff_of_le hk1 hkr]
      rw [hvNodeWeight_ne (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega),
        hvNodeWeight_ne hk_mem_neg hneg_k_ne]
      obtain ⟨h1_nonneg, h1_lt⟩ := stencilBinomRatio_pos_lt_one hrl hk1
      obtain ⟨h2_nonneg, h2_lt⟩ := stencilBinomRatio_pos_lt_one hrl' hk1
      have hprod_le : stencilBinomRatio l r (k : ℤ) * stencilBinomRatio l' r' (k : ℤ) ≤ 1 := by
        nlinarith
      have hid :
          -(2 / ((k : ℤ) : ℝ)) * stencilBinomRatio l r (k : ℤ) *
              stencilBinomRatio l' r' (k : ℤ) +
            -(2 / ((-(k : ℤ) : ℤ) : ℝ)) * stencilBinomRatio l r (-(k : ℤ)) *
              stencilBinomRatio l' r' (-(k : ℤ)) =
          (2 / (k : ℝ)) *
            (stencilBinomRatio l r (-(k : ℤ)) * stencilBinomRatio l' r' (-(k : ℤ)) -
              stencilBinomRatio l r (k : ℤ) * stencilBinomRatio l' r' (k : ℤ)) := by
        push_cast; field_simp [hk_ne]; ring
      rw [hid]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left hprod_le _) (by positivity)
    · rw [reHSymbolCoeff_of_lt_le (by omega) hkl, hvNodeWeight_ne hk_mem_neg hneg_k_ne]
      have hid :
          -(2 / ((-(k : ℤ) : ℤ) : ℝ)) * stencilBinomRatio l r (-(k : ℤ)) *
              stencilBinomRatio l' r' (-(k : ℤ)) =
          (2 / (k : ℝ)) *
            (stencilBinomRatio l r (-(k : ℤ)) * stencilBinomRatio l' r' (-(k : ℤ))) := by
        push_cast; field_simp [hk_ne]
      rw [hid]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity)
  have hmul := mul_lt_mul_of_pos_left (hlow.trans_lt hle) (by positivity : (0 : ℝ) < (k : ℝ) / 2)
  have hsimp : ((k : ℝ) / 2) * ((2 / (k : ℝ)) *
      (stencilBinomRatio l r (-(k : ℤ)) * stencilBinomRatio l' r' (-(k : ℤ)) - 1)) =
      stencilBinomRatio l r (-(k : ℤ)) * stencilBinomRatio l' r' (-(k : ℤ)) - 1 := by
    field_simp [hk_ne]
  rw [hsimp] at hmul
  linarith

private lemma sum_inv_Icc_le (t n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / ((t : ℝ) + j) ≤
      (n : ℝ) / 2 * (1 / ((t : ℝ) + 1) + 1 / ((t : ℝ) + n)) := by
  have hrefl :
      ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / ((t : ℝ) + j) =
      ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / ((t : ℝ) + ((n + 1 - j : ℕ) : ℝ)) := by
    refine Finset.sum_bij (fun j _ ↦ n + 1 - j)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun j₁ hj₁ j₂ hj₂ hEq ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        exact ⟨n + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [show n + 1 - (n + 1 - j) = j by omega])
  have hterm : ∀ j ∈ Finset.Icc 1 n,
      (1 : ℝ) / ((t : ℝ) + j) + (1 : ℝ) / ((t : ℝ) + ((n + 1 - j : ℕ) : ℝ)) ≤
        1 / ((t : ℝ) + 1) + 1 / ((t : ℝ) + n) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hcast : ((n + 1 - j : ℕ) : ℝ) = (n : ℝ) + 1 - (j : ℝ) := by
      rw [Nat.cast_sub (by omega : j ≤ n + 1)]; push_cast; ring
    rw [hcast]
    have hx : 0 < (t : ℝ) + (j : ℝ) := by
      have : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj.1
      positivity
    have hy : 0 < (t : ℝ) + ((n : ℝ) + 1 - (j : ℝ)) := by
      have : (j : ℝ) ≤ n := Nat.cast_le.mpr hj.2
      have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      linarith
    have ha : 0 < (t : ℝ) + 1 := by positivity
    have hb : 0 < (t : ℝ) + (n : ℝ) := by
      have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      positivity
    have hprod_le : ((t : ℝ) + 1) * ((t : ℝ) + (n : ℝ)) ≤
        ((t : ℝ) + (j : ℝ)) * ((t : ℝ) + ((n : ℝ) + 1 - (j : ℝ))) := by
      have hj1 : (0 : ℝ) ≤ (j : ℝ) - 1 := by
        have : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj.1
        linarith
      have hjn : (0 : ℝ) ≤ (n : ℝ) - (j : ℝ) := by
        have : (j : ℝ) ≤ n := Nat.cast_le.mpr hj.2
        linarith
      nlinarith
    rw [div_add_div _ _ hx.ne' hy.ne', div_add_div _ _ ha.ne' hb.ne',
      show 1 * ((t : ℝ) + ((n : ℝ) + 1 - (j : ℝ))) + ((t : ℝ) + (j : ℝ)) * 1 =
        2 * (t : ℝ) + (n : ℝ) + 1 by ring,
      show 1 * ((t : ℝ) + (n : ℝ)) + ((t : ℝ) + 1) * 1 = 2 * (t : ℝ) + (n : ℝ) + 1 by ring]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos ha hb) hprod_le
  have hsum2 :
      2 * ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / ((t : ℝ) + j) ≤
        ∑ _j ∈ Finset.Icc 1 n, (1 / ((t : ℝ) + 1) + 1 / ((t : ℝ) + n)) := by
    rw [two_mul]; conv_lhs => rhs; rw [hrefl]
    rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hterm
  rw [Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega, nsmul_eq_mul] at hsum2
  linarith

private lemma two_pow_le_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (2 : ℝ) ^ x ≤ 1 + x := by
  rw [Real.rpow_def_of_pos (by norm_num),
    show Real.log 2 * x = (1 - x) • (0 : ℝ) + x • Real.log 2 by simp [smul_eq_mul]; ring]
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 2))
    (sub_nonneg.mpr hx1) hx0 (sub_add_cancel 1 x)
  simp only [smul_eq_mul, Real.exp_zero, mul_one, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    at hconv ⊢
  linarith

private lemma prod_two_pow_eq_two_pow_sum (s : Finset ℕ) (g : ℕ → ℝ) :
    ∏ j ∈ s, (2 : ℝ) ^ (g j) = (2 : ℝ) ^ (∑ j ∈ s, g j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, ih, Finset.sum_insert hj,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2)]

private lemma two_pow_sum_le_prod_one_add {k : ℕ} {g G : ℕ → ℝ}
    (hg0 : ∀ j ∈ Finset.Icc 1 k, 0 ≤ g j)
    (hg1 : ∀ j ∈ Finset.Icc 1 k, g j ≤ 1)
    (hgG : ∀ j ∈ Finset.Icc 1 k, g j ≤ G j) :
    (2 : ℝ) ^ (∑ j ∈ Finset.Icc 1 k, g j) ≤ ∏ j ∈ Finset.Icc 1 k, (1 + G j) := by
  rw [← prod_two_pow_eq_two_pow_sum]
  suffices h : ∀ s : Finset ℕ, (∀ j ∈ s, 0 ≤ g j ∧ g j ≤ 1 ∧ g j ≤ G j) →
      ∏ j ∈ s, (2 : ℝ) ^ g j ≤ ∏ j ∈ s, (1 + G j) from
    h (Finset.Icc 1 k) fun j hj ↦ ⟨hg0 j hj, hg1 j hj, hgG j hj⟩
  intro s hs
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    obtain ⟨h0, h1, hG⟩ := hs j (Finset.mem_insert_self j s)
    have hle : (2 : ℝ) ^ g j ≤ 1 + G j := by linarith [two_pow_le_one_add h0 h1]
    have hih := ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hle hih (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (by norm_num) _)
      (by linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (g j)])

private lemma sum_Icc_le_three_mul_of_antitone {f : ℕ → ℝ}
    (hf0 : ∀ j, 0 ≤ f j) (hanti : ∀ i j : ℕ, 1 ≤ i → i ≤ j → f j ≤ f i)
    {k m : ℕ} (hk : 1 ≤ k) (hm : m ≤ 2 * k + 1) :
    ∑ j ∈ Finset.Icc 1 m, f j ≤ 3 * ∑ j ∈ Finset.Icc 1 k, f j := by
  have hle_top : ∑ j ∈ Finset.Icc 1 m, f j ≤ ∑ j ∈ Finset.Icc 1 (2 * k + 1), f j :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega) (fun j _ _ ↦ hf0 j)
  have hsplit : Finset.Icc 1 (2 * k + 1) =
      insert (2 * k + 1) (Finset.Icc 1 k ∪ Finset.Icc (k + 1) (2 * k)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
  have hnot_top : 2 * k + 1 ∉ Finset.Icc 1 k ∪ Finset.Icc (k + 1) (2 * k) := by
    simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) (2 * k)) :=
    Finset.disjoint_left.mpr fun j h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
  have hmid : ∑ j ∈ Finset.Icc (k + 1) (2 * k), f j ≤ ∑ j ∈ Finset.Icc 1 k, f j := by
    have hshift : ∑ j ∈ Finset.Icc (k + 1) (2 * k), f j = ∑ j ∈ Finset.Icc 1 k, f (k + j) := by
      refine Finset.sum_bij (fun j _ ↦ j - k)
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun j₁ hj₁ j₂ hj₂ hEq ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
        (fun j hj ↦ by
          rw [Finset.mem_Icc] at hj
          exact ⟨k + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [show k + (j - k) = j by omega])
    rw [hshift]
    exact Finset.sum_le_sum fun j hj ↦ hanti j (k + j) (Finset.mem_Icc.mp hj).1 (by omega)
  have hlast : f (2 * k + 1) ≤ ∑ j ∈ Finset.Icc 1 k, f j :=
    (hanti 1 (2 * k + 1) le_rfl (by omega)).trans
      (Finset.single_le_sum (fun j _ ↦ hf0 j) (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩))
  rw [hsplit, Finset.sum_insert hnot_top, Finset.sum_union hdisj] at hle_top
  linarith

private lemma sum_inv_pair_le_three_mul (r r' k m : ℕ) (hk : 1 ≤ k) (hm : m ≤ 2 * k + 1) :
    ∑ j ∈ Finset.Icc 1 m, ((k : ℝ) / ((r : ℝ) + j) + (k : ℝ) / ((r' : ℝ) + j)) ≤
      3 * ∑ j ∈ Finset.Icc 1 k, ((k : ℝ) / ((r : ℝ) + j) + (k : ℝ) / ((r' : ℝ) + j)) := by
  refine sum_Icc_le_three_mul_of_antitone (fun j ↦ by positivity) (fun i j hij1 hij2 ↦ ?_) hk hm
  have h1 : (k : ℝ) / ((r : ℝ) + j) ≤ (k : ℝ) / ((r : ℝ) + i) := by
    have h := nat_div_add_le (k := k) (by omega : 1 ≤ r + i) (by omega : r + i ≤ r + j)
    push_cast at h; exact h
  have h2 : (k : ℝ) / ((r' : ℝ) + j) ≤ (k : ℝ) / ((r' : ℝ) + i) := by
    have h := nat_div_add_le (k := k) (by omega : 1 ≤ r' + i) (by omega : r' + i ≤ r' + j)
    push_cast at h; exact h
  exact add_le_add h1 h2

private lemma two_pow_lt_one_add_mul_imp {c B γ : ℝ}
    (hB : 1 + c * B ≤ (2 : ℝ) ^ B) (hc : c ≤ (2 : ℝ) ^ B / 2)
    (hγ : (2 : ℝ) ^ γ < 1 + c * γ) : γ < B := by
  by_contra hle
  push Not at hle
  set δ : ℝ := γ - B
  have hδ : 0 ≤ δ := sub_nonneg.mpr hle
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hexp1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  have hpowδ : 1 + δ / 2 ≤ (2 : ℝ) ^ δ := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    nlinarith [Real.add_one_le_exp (Real.log 2 * δ)]
  have hpowγ : (2 : ℝ) ^ γ = (2 : ℝ) ^ B * (2 : ℝ) ^ δ := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show B + δ = γ by ring]
  have hBpos : 0 < (2 : ℝ) ^ B := Real.rpow_pos_of_pos (by norm_num) B
  have hlower : (2 : ℝ) ^ B + ((2 : ℝ) ^ B / 2) * δ ≤ (2 : ℝ) ^ γ := by rw [hpowγ]; nlinarith
  have hγ_eq : 1 + c * γ = (1 + c * B) + c * δ := by ring
  nlinarith

private lemma two_pow_five_ge : (32 : ℝ) ≤ (2 : ℝ) ^ (5 : ℝ) := by
  rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num

private lemma two_pow_twentyone_div_four_ge : (38 : ℝ) ≤ (2 : ℝ) ^ (21 / 4 : ℝ) := by
  have hq : (19 / 16 : ℝ) < (2 : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : ((19 / 16 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) < (2 : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
    rw [← Real.rpow_natCast (19 / 16 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at h1
    norm_num at h1; exact h1
  rw [show (21 / 4 : ℝ) = 5 + 1 / 4 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  nlinarith [two_pow_five_ge]

private lemma quadratic_bound_of_div_lt {k u B : ℝ}
    (huk : 0 < u + k) (hlt : 2 * k ^ 2 / (u + k) < B) :
    k < B / 4 + Real.sqrt (B * u / 2 + B ^ 2 / 16) := by
  have h1 : 2 * k ^ 2 < B * (u + k) := (div_lt_iff₀ huk).mp hlt
  have h2 : 2 * (k - B / 4) ^ 2 = 2 * k ^ 2 - B * k + B ^ 2 / 8 := by ring
  have hsq : (k - B / 4) ^ 2 < B * u / 2 + B ^ 2 / 16 := by linarith
  linarith [Real.lt_sqrt_of_sq_lt hsq]

private lemma two_pow_sum_div_le_stencilBinomRatio {a b k : ℕ}
    (hbk : b + 2 * k ≤ a) (hkb : k ≤ b + 1) :
    (2 : ℝ) ^ (∑ j ∈ Finset.Icc 1 k, (k : ℝ) / ((b : ℝ) + j)) ≤
      stencilBinomRatio a b (-(k : ℤ)) := by
  rw [stencilBinomRatio_neg_eq_prod_one_add (by omega : b + k ≤ a)]
  refine two_pow_sum_le_prod_one_add (fun j _ ↦ by positivity) (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj1' : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj1
    rw [div_le_one (by positivity)]
    exact_mod_cast (by omega : k ≤ b + j)
  · refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (by omega : k ≤ a - b - k)

private lemma barrier_sqrt_bound {l r l' r' m : ℕ}
    (hr1 : r' ≤ r) (hr2 : r ≤ r' + 1)
    (hm_le : m ≤ 2 * r' + 3)
    (hlm : m ≤ l - r) (hlm' : m ≤ l' - r')
    {c B : ℝ} (hB0 : 0 ≤ B) (hB1 : 1 + c * B ≤ (2 : ℝ) ^ B) (hB2 : c ≤ (2 : ℝ) ^ B / 2)
    (hB3 : B ≤ 21 / 4)
    (hprod : 2 ≤ m → let k := m / 2
      stencilBinomRatio l r (-(k : ℤ)) * stencilBinomRatio l' r' (-(k : ℤ)) <
        1 + c * ∑ j ∈ Finset.Icc 1 k, ((k : ℝ) / ((r : ℝ) + j) + (k : ℝ) / ((r' : ℝ) + j))) :
    2 * (m : ℝ) + 1 < 9 + Real.sqrt (21 * ((r + r' : ℕ) : ℝ) + 49) := by
  by_cases hm2 : 2 ≤ m
  · have hprod' := hprod hm2
    set k : ℕ := m / 2
    have hk1 : 1 ≤ k := by omega
    set γ : ℝ := ∑ j ∈ Finset.Icc 1 k, ((k : ℝ) / ((r : ℝ) + j) + (k : ℝ) / ((r' : ℝ) + j))
    have hγ_split : γ =
        (∑ j ∈ Finset.Icc 1 k, (k : ℝ) / ((r : ℝ) + j)) +
        (∑ j ∈ Finset.Icc 1 k, (k : ℝ) / ((r' : ℝ) + j)) := by
      simp only [γ, Finset.sum_add_distrib]
    have hlow1 := two_pow_sum_div_le_stencilBinomRatio (a := l) (b := r) (k := k)
      (by omega) (by omega)
    have hlow2 := two_pow_sum_div_le_stencilBinomRatio (a := l') (b := r') (k := k)
      (by omega) (by omega)
    have hpowγ : (2 : ℝ) ^ γ ≤
        stencilBinomRatio l r (-(k : ℤ)) * stencilBinomRatio l' r' (-(k : ℤ)) := by
      rw [hγ_split, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul hlow1 hlow2 (Real.rpow_nonneg (by norm_num) _)
        (le_trans (Real.rpow_nonneg (by norm_num) _) hlow1)
    have hγ_lt : γ < B := two_pow_lt_one_add_mul_imp hB1 hB2 (hpowγ.trans_lt hprod')
    have hγ_low : 2 * (k : ℝ) ^ 2 / ((r : ℝ) + k) ≤ γ := by
      have hterm : ∀ j ∈ Finset.Icc 1 k,
          (2 * (k : ℝ) / ((r : ℝ) + k)) ≤
            (k : ℝ) / ((r : ℝ) + j) + (k : ℝ) / ((r' : ℝ) + j) := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        have h1 : (k : ℝ) / ((r : ℝ) + k) ≤ (k : ℝ) / ((r : ℝ) + j) := by
          have h := nat_div_add_le (k := k) (by omega : 1 ≤ r + j) (by omega : r + j ≤ r + k)
          push_cast at h; exact h
        have h2 : (k : ℝ) / ((r : ℝ) + k) ≤ (k : ℝ) / ((r' : ℝ) + j) := by
          have h := nat_div_add_le (k := k) (by omega : 1 ≤ r' + j) (by omega : r' + j ≤ r + k)
          push_cast at h; exact h
        have hmul2 : 2 * ((k : ℝ) / ((r : ℝ) + k)) = 2 * (k : ℝ) / ((r : ℝ) + k) := by ring
        linarith
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul] at hsum
      have hid : (k : ℝ) * (2 * (k : ℝ) / ((r : ℝ) + k)) = 2 * (k : ℝ) ^ 2 / ((r : ℝ) + k) := by
        ring
      linarith
    have hk_pos : (0 : ℝ) < (r : ℝ) + k := by
      have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
      positivity
    have hk_quad := quadratic_bound_of_div_lt hk_pos (hγ_low.trans_lt hγ_lt)
    have h4sqrt : 4 * Real.sqrt (B * (r : ℝ) / 2 + B ^ 2 / 16) =
        Real.sqrt (8 * B * (r : ℝ) + B ^ 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_mul (by norm_num)]
      congr 1; ring
    have hm_cast : 2 * (m : ℝ) + 1 ≤ 4 * (k : ℝ) + 3 := by
      exact_mod_cast (by omega : 2 * m + 1 ≤ 4 * k + 3)
    have hrad_le : 8 * B * (r : ℝ) + B ^ 2 ≤ 21 * ((r + r' : ℕ) : ℝ) + 49 := by
      have hr_le : 2 * (r : ℝ) ≤ ((r + r' : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : 2 * r ≤ r + r' + 1)
      have h1 : 8 * B * (r : ℝ) ≤ 4 * B * (((r + r' : ℕ) : ℝ) + 1) := by
        rw [show 8 * B * (r : ℝ) = (4 * B) * (2 * (r : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_left hr_le (by positivity)
      have h2 : 4 * B * (((r + r' : ℕ) : ℝ) + 1) ≤ 21 * (((r + r' : ℕ) : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h3 : B ^ 2 ≤ (21 / 4 : ℝ) ^ 2 := by nlinarith
      linarith
    have hsqrt_le := Real.sqrt_le_sqrt hrad_le
    linarith
  · have hm_lt : (m : ℝ) ≤ 1 := by exact_mod_cast (by omega : m ≤ 1)
    have hsqrt_nonneg : 0 ≤ Real.sqrt (21 * ((r + r' : ℕ) : ℝ) + 49) := Real.sqrt_nonneg _
    linarith

private lemma four_mul_sum_inv_Icc_le (t n : ℕ) (hn : 1 ≤ n) :
    4 * ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / ((t : ℝ) + j) ≤
      2 * (n : ℝ) / ((t : ℝ) + 1) + 2 := by
  have hsum := sum_inv_Icc_le t n hn
  have hdiv : (n : ℝ) / ((t : ℝ) + n) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (by omega : n ≤ t + n)) (by positivity)
  have hid : (n : ℝ) / 2 * (1 / ((t : ℝ) + 1) + 1 / ((t : ℝ) + n)) * 4 =
      2 * (n : ℝ) / ((t : ℝ) + 1) + 2 * ((n : ℝ) / ((t : ℝ) + n)) := by ring
  linarith

private lemma clear_denom_eq_r {t m δ₁ δ₂ : ℕ} {A : ℝ}
    (hlt : (((t + m + δ₁ : ℕ) : ℝ) / ((t : ℝ) + 1)) *
      (((t + m + δ₂ : ℕ) : ℝ) / ((t : ℝ) + 1)) <
      A + 2 * (m : ℝ) / ((t : ℝ) + 1)) :
    ((t : ℝ) + (m : ℝ) + δ₁) * ((t : ℝ) + (m : ℝ) + δ₂) <
      A * ((t : ℝ) + 1) ^ 2 + 2 * (m : ℝ) * ((t : ℝ) + 1) := by
  have hden_pos : (0 : ℝ) < ((t : ℝ) + 1) ^ 2 := by positivity
  have hclear := mul_lt_mul_of_pos_right hlt hden_pos
  have ht1_ne : ((t : ℝ) + 1) ≠ 0 := by positivity
  have hlhs_eq :
      (((t + m + δ₁ : ℕ) : ℝ) / ((t : ℝ) + 1)) *
        (((t + m + δ₂ : ℕ) : ℝ) / ((t : ℝ) + 1)) * ((t : ℝ) + 1) ^ 2 =
        ((t : ℝ) + (m : ℝ) + δ₁) * ((t : ℝ) + (m : ℝ) + δ₂) := by
    push_cast
    field_simp [ht1_ne]
  have hrhs_eq :
      (A + 2 * (m : ℝ) / ((t : ℝ) + 1)) * ((t : ℝ) + 1) ^ 2 =
        A * ((t : ℝ) + 1) ^ 2 + 2 * (m : ℝ) * ((t : ℝ) + 1) := by
    field_simp [ht1_ne]
  rwa [hlhs_eq, hrhs_eq] at hclear

private lemma clear_denom_succ_r {t m δ₁ δ₂ : ℕ} {A C : ℝ}
    (hlt : (((t + m + δ₁ : ℕ) : ℝ) / (((t + 1 : ℕ) : ℝ) + 1)) *
      (((t + m + δ₂ : ℕ) : ℝ) / ((t : ℝ) + 1)) <
      A + (2 * (m : ℝ) - C) / ((t : ℝ) + 1)) :
    2 * ((t : ℝ) + (m : ℝ) + δ₁) * ((t : ℝ) + (m : ℝ) + δ₂) <
      2 * A * ((t : ℝ) + 1) * ((t : ℝ) + 2) + (4 * (m : ℝ) - 2 * C) * ((t : ℝ) + 2) := by
  have hden_pos : (0 : ℝ) < 2 * ((t : ℝ) + 1) * ((t : ℝ) + 2) := by positivity
  have hclear := mul_lt_mul_of_pos_right hlt hden_pos
  have ht1_ne : ((t : ℝ) + 1) ≠ 0 := by positivity
  have ht2_ne : ((t : ℝ) + 2) ≠ 0 := by positivity
  have hlhs_eq :
      (((t + m + δ₁ : ℕ) : ℝ) / (((t + 1 : ℕ) : ℝ) + 1)) *
        (((t + m + δ₂ : ℕ) : ℝ) / ((t : ℝ) + 1)) * (2 * ((t : ℝ) + 1) * ((t : ℝ) + 2)) =
        2 * ((t : ℝ) + (m : ℝ) + δ₁) * ((t : ℝ) + (m : ℝ) + δ₂) := by
    push_cast
    have h2 : (t : ℝ) + 1 + 1 = (t : ℝ) + 2 := by ring
    rw [h2]
    field_simp [ht1_ne, ht2_ne]
  have hrhs_eq :
      (A + (2 * (m : ℝ) - C) / ((t : ℝ) + 1)) * (2 * ((t : ℝ) + 1) * ((t : ℝ) + 2)) =
        2 * A * ((t : ℝ) + 1) * ((t : ℝ) + 2) + (4 * (m : ℝ) - 2 * C) * ((t : ℝ) + 2) := by
    field_simp [ht1_ne]
    ring
  rwa [hlhs_eq, hrhs_eq] at hclear

end BarrierHelpers

/-! ### 3. General Stability Barrier Across All Four Parity Classes -/

section StabilityBarrier

/-- Stability barrier for symmetric even-stencil HV schemes `(t + m, t, t + m, t)` with
$m \ge 1$: if $\mathrm{Re}\,H(\theta) > 0$ for all $\theta \in (0, \pi]$, then
$2 m < \min(4 t + 7,\, 9 + \sqrt{42 t + 49})$. -/
theorem hv_stability_barrier_case1 (t m : ℕ) (hm : 1 ≤ m)
    (hpos : ∀ θ ∈ Set.Ioc (0 : ℝ) Real.pi, 0 < (hvSymbolH (t + m) t (t + m) t θ).re) :
    2 * (m : ℝ) < min (4 * (t : ℝ) + 7) (9 + Real.sqrt (42 * (t : ℝ) + 49)) := by
  have hh0 : hvNodeWeight (t + m) t (t + m) t 0 =
      4 * ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / ((t : ℝ) + j) := by
    rw [hvNodeWeight_zero, stencilHarmonicDiff_zero_eq_sum_Icc (by omega), sum_inv_Icc_shift]
    ring
  have h0_pos : 0 < hvNodeWeight (t + m) t (t + m) t 0 := by
    rw [hh0]
    have hsum_pos : 0 < ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / ((t : ℝ) + j) :=
      Finset.sum_pos (fun j hj ↦ by
        have : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hj).1
        positivity) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
    positivity
  have hnec : ∀ {k : ℕ}, 1 ≤ k → k ≤ t + m →
      stencilBinomRatio (t + m) t (-(k : ℤ)) * stencilBinomRatio (t + m) t (-(k : ℤ)) <
        1 + ∑ j ∈ Finset.Icc 1 m, (4 * (k : ℝ)) / ((t : ℝ) + j) := by
    intro k hk1 hkl
    have h1 := reHSymbolCoeff_prod_lt_one_add (by omega) (by omega) h0_pos hpos hk1 hkl
    rw [hh0, ← mul_assoc, Finset.mul_sum] at h1
    refine h1.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hm_le : m ≤ 2 * t + 3 := by
    by_contra hgt
    push Not at hgt
    have hk1 := hnec (k := 1) le_rfl (by omega)
    simp only [Nat.cast_one, mul_one] at hk1
    rw [stencilBinomRatio_neg_one (by omega)] at hk1
    have hsum4 : ∑ j ∈ Finset.Icc 1 m, (4 : ℝ) / ((t : ℝ) + j) =
        4 * ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / ((t : ℝ) + j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hbound := four_mul_sum_inv_Icc_le t m hm
    have hlt_comb :
        (((t + m + 0 : ℕ) : ℝ) / ((t : ℝ) + 1)) * (((t + m + 0 : ℕ) : ℝ) / ((t : ℝ) + 1)) <
          3 + 2 * (m : ℝ) / ((t : ℝ) + 1) := by
      simp only [add_zero]
      linarith
    have hclear := clear_denom_eq_r hlt_comb
    simp only [Nat.cast_zero, add_zero] at hclear
    rw [nat_cast_eq_of_le (by omega : 2 * t + 4 ≤ m)] at hclear
    push_cast at hclear
    set d : ℝ := ((m - (2 * t + 4) : ℕ) : ℝ)
    have hdiff :
        ((t : ℝ) + (2 * (t : ℝ) + 4 + d)) * ((t : ℝ) + (2 * (t : ℝ) + 4 + d)) -
          (3 * ((t : ℝ) + 1) ^ 2 + 2 * (2 * (t : ℝ) + 4 + d) * ((t : ℝ) + 1)) =
          2 * (t : ℝ) ^ 2 + 4 * (t : ℝ) * d + 6 * (t : ℝ) + d ^ 2 + 6 * d + 5 := by ring
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hd0 : 0 ≤ d := Nat.cast_nonneg _
    nlinarith
  have hsqrt : 2 * (m : ℝ) + 1 < 9 + Real.sqrt (42 * (t : ℝ) + 49) := by
    have h := barrier_sqrt_bound (l := t + m) (r := t) (l' := t + m) (r' := t) (m := m)
      le_rfl (by omega) hm_le (by omega) (by omega) (c := 6) (B := 5)
      (by norm_num) (by linarith [two_pow_five_ge]) (by linarith [two_pow_five_ge])
      (by norm_num) fun hm2 ↦ ?_
    · have hR : ((t + t : ℕ) : ℝ) = 2 * (t : ℝ) := by push_cast; ring
      have h42 : 21 * (2 * (t : ℝ)) + 49 = 42 * (t : ℝ) + 49 := by ring
      rwa [hR, h42] at h
    · set k : ℕ := m / 2
      have hk1 : 1 ≤ k := by omega
      have hnec_k := hnec hk1 (by omega : k ≤ t + m)
      have hpair := sum_inv_pair_le_three_mul t t k m hk1 (by omega : m ≤ 2 * k + 1)
      have h1 : ∑ j ∈ Finset.Icc 1 m, (4 * (k : ℝ)) / ((t : ℝ) + j) =
          2 * ∑ j ∈ Finset.Icc 1 m, ((k : ℝ) / ((t : ℝ) + j) + (k : ℝ) / ((t : ℝ) + j)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
  exact lt_min (by exact_mod_cast (by omega : 2 * m < 4 * t + 7)) (by linarith)

/-- Stability barrier for asymmetric odd/even-stencil HV schemes `(t + m + 1, t, t + m, t)`:
if $\mathrm{Re}\,H(\theta) > 0$ for all $\theta \in (0, \pi]$, then
$2 m + 1 < \min(4 t + 7,\, 9 + \sqrt{42 t + 49})$. -/
theorem hv_stability_barrier_case2 (t m : ℕ)
    (hpos : ∀ θ ∈ Set.Ioc (0 : ℝ) Real.pi, 0 < (hvSymbolH (t + m + 1) t (t + m) t θ).re) :
    2 * (m : ℝ) + 1 < min (4 * (t : ℝ) + 7) (9 + Real.sqrt (42 * (t : ℝ) + 49)) := by
  have hh0 : hvNodeWeight (t + m + 1) t (t + m) t 0 =
      4 * (∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / ((t : ℝ) + j)) + 2 / ((t : ℝ) + m + 1) := by
    rw [hvNodeWeight_zero, stencilHarmonicDiff_zero_eq_sum_Icc (by omega),
      stencilHarmonicDiff_zero_eq_sum_Icc (by omega),
      show t + m + 1 = t + (m + 1) by omega, sum_inv_Icc_shift, sum_inv_Icc_shift,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    push_cast
    ring
  have h0_pos : 0 < hvNodeWeight (t + m + 1) t (t + m) t 0 := by
    rw [hh0]
    have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / ((t : ℝ) + j) :=
      Finset.sum_nonneg fun j _ ↦ by positivity
    positivity
  have hnec : ∀ {k : ℕ}, 1 ≤ k → k ≤ t + m →
      stencilBinomRatio (t + m + 1) t (-(k : ℤ)) * stencilBinomRatio (t + m) t (-(k : ℤ)) <
        1 + (∑ j ∈ Finset.Icc 1 m, (4 * (k : ℝ)) / ((t : ℝ) + j)) +
          (2 * (k : ℝ)) / ((t : ℝ) + m + 1) := by
    intro k hk1 hkl
    have h1 := reHSymbolCoeff_prod_lt_one_add (by omega) (by omega) h0_pos hpos hk1 hkl
    rw [hh0, mul_add, ← mul_assoc, Finset.mul_sum] at h1
    refine h1.trans_eq ?_
    have hsum :
        ∑ j ∈ Finset.Icc 1 m, (k : ℝ) * 4 * (1 / ((t : ℝ) + j)) =
        ∑ j ∈ Finset.Icc 1 m, (4 * (k : ℝ)) / ((t : ℝ) + j) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    ring
  have hm_le : m ≤ 2 * t + 2 := by
    by_contra hgt
    push Not at hgt
    have hk1 := hnec (k := 1) le_rfl (by omega)
    simp only [Nat.cast_one, mul_one] at hk1
    rw [stencilBinomRatio_neg_one (by omega), stencilBinomRatio_neg_one (by omega)] at hk1
    have hsum4 : ∑ j ∈ Finset.Icc 1 m, (4 : ℝ) / ((t : ℝ) + j) =
        4 * ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / ((t : ℝ) + j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hbound := four_mul_sum_inv_Icc_le t m (by omega)
    have hextra_le : (2 : ℝ) / ((t : ℝ) + m + 1) ≤ 1 / 2 := by
      have h4 : (4 : ℝ) ≤ (t : ℝ) + m + 1 := by exact_mod_cast (by omega : 4 ≤ t + m + 1)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hlt_comb :
        (((t + m + 1 : ℕ) : ℝ) / ((t : ℝ) + 1)) * (((t + m + 0 : ℕ) : ℝ) / ((t : ℝ) + 1)) <
          7 / 2 + 2 * (m : ℝ) / ((t : ℝ) + 1) := by
      simp only [add_zero]
      linarith
    have hclear := clear_denom_eq_r hlt_comb
    simp only [Nat.cast_one, Nat.cast_zero, add_zero] at hclear
    rw [nat_cast_eq_of_le (by omega : 2 * t + 3 ≤ m)] at hclear
    push_cast at hclear
    set d : ℝ := ((m - (2 * t + 3) : ℕ) : ℝ)
    have hdiff :
        ((t : ℝ) + (2 * (t : ℝ) + 3 + d) + 1) * ((t : ℝ) + (2 * (t : ℝ) + 3 + d)) -
          ((7 / 2 : ℝ) * ((t : ℝ) + 1) ^ 2 + 2 * (2 * (t : ℝ) + 3 + d) * ((t : ℝ) + 1)) =
          (3 / 2 : ℝ) * (t : ℝ) ^ 2 + 4 * (t : ℝ) * d + 4 * (t : ℝ) + d ^ 2 + 5 * d + 5 / 2 := by
      ring
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hd0 : 0 ≤ d := Nat.cast_nonneg _
    nlinarith
  refine lt_min (by exact_mod_cast (by omega : 2 * m + 1 < 4 * t + 7)) ?_
  have hsqrt := barrier_sqrt_bound (l := t + m + 1) (r := t) (l' := t + m) (r' := t) (m := m)
    le_rfl (by omega) (by omega) (by omega) (by omega) (c := 7) (B := 21 / 4)
    (by norm_num) (by linarith [two_pow_twentyone_div_four_ge])
    (by linarith [two_pow_twentyone_div_four_ge]) le_rfl fun hm2 ↦ ?_
  · have hR : ((t + t : ℕ) : ℝ) = 2 * (t : ℝ) := by push_cast; ring
    have h42 : 21 * (2 * (t : ℝ)) + 49 = 42 * (t : ℝ) + 49 := by ring
    rwa [hR, h42] at hsqrt
  · set k : ℕ := m / 2
    have hk1 : 1 ≤ k := by omega
    have hnec_k := hnec hk1 (by omega : k ≤ t + m)
    have hpair := sum_inv_pair_le_three_mul t t k m hk1 (by omega : m ≤ 2 * k + 1)
    have h1 : ∑ j ∈ Finset.Icc 1 m, (4 * (k : ℝ)) / ((t : ℝ) + j) =
        2 * ∑ j ∈ Finset.Icc 1 m, ((k : ℝ) / ((t : ℝ) + j) + (k : ℝ) / ((t : ℝ) + j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hextra : (2 * (k : ℝ)) / ((t : ℝ) + m + 1) ≤
        ∑ j ∈ Finset.Icc 1 k, ((k : ℝ) / ((t : ℝ) + j) + (k : ℝ) / ((t : ℝ) + j)) := by
      have hdiv : (2 * (k : ℝ)) / ((t : ℝ) + m + 1) ≤ (2 * (k : ℝ)) / ((t : ℝ) + 1) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      have h1_mem := Finset.single_le_sum
        (f := fun j : ℕ ↦ (k : ℝ) / ((t : ℝ) + j) + (k : ℝ) / ((t : ℝ) + j))
        (fun j _ ↦ by positivity) (Finset.mem_Icc.mpr ⟨le_rfl, hk1⟩)
      have hring : (k : ℝ) / ((t : ℝ) + ((1 : ℕ) : ℝ)) + (k : ℝ) / ((t : ℝ) + ((1 : ℕ) : ℝ)) =
          (2 * (k : ℝ)) / ((t : ℝ) + 1) := by
        push_cast
        ring
      linarith
    linarith

/-- Stability barrier for asymmetric odd/odd-stencil HV schemes `(t + m + 1, t + 1, t + m, t)`
with $m \ge 1$: if $\mathrm{Re}\,H(\theta) > 0$ for all $\theta \in (0, \pi]$, then
$2 m < \min(4 t + 9,\, 9 + \sqrt{42 t + 70})$. -/
theorem hv_stability_barrier_case3 (t m : ℕ) (hm : 1 ≤ m)
    (hpos : ∀ θ ∈ Set.Ioc (0 : ℝ) Real.pi,
      0 < (hvSymbolH (t + m + 1) (t + 1) (t + m) t θ).re) :
    2 * (m : ℝ) < min (4 * (t : ℝ) + 9) (9 + Real.sqrt (42 * (t : ℝ) + 70)) := by
  have hh0 : hvNodeWeight (t + m + 1) (t + 1) (t + m) t 0 =
      2 * ∑ j ∈ Finset.Icc 1 m,
        ((1 : ℝ) / (((t + 1 : ℕ) : ℝ) + j) + (1 : ℝ) / ((t : ℝ) + j)) := by
    rw [hvNodeWeight_zero, stencilHarmonicDiff_zero_eq_sum_Icc (by omega),
      stencilHarmonicDiff_zero_eq_sum_Icc (by omega),
      show t + m + 1 = (t + 1) + m by omega, sum_inv_Icc_shift, sum_inv_Icc_shift,
      Finset.sum_add_distrib]
  have h0_pos : 0 < hvNodeWeight (t + m + 1) (t + 1) (t + m) t 0 := by
    rw [hh0]
    have hsum_pos : 0 < ∑ j ∈ Finset.Icc 1 m,
        ((1 : ℝ) / (((t + 1 : ℕ) : ℝ) + j) + (1 : ℝ) / ((t : ℝ) + j)) :=
      Finset.sum_pos (fun j hj ↦ by
        have : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hj).1
        positivity) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
    positivity
  have hnec : ∀ {k : ℕ}, 1 ≤ k → k ≤ t + m →
      stencilBinomRatio (t + m + 1) (t + 1) (-(k : ℤ)) *
          stencilBinomRatio (t + m) t (-(k : ℤ)) <
        1 + 2 * ∑ j ∈ Finset.Icc 1 m,
          ((k : ℝ) / (((t + 1 : ℕ) : ℝ) + j) + (k : ℝ) / ((t : ℝ) + j)) := by
    intro k hk1 hkl
    have h1 := reHSymbolCoeff_prod_lt_one_add (by omega) (by omega) h0_pos hpos hk1 hkl
    rw [hh0] at h1
    have hmul :
        (k : ℝ) * (2 * ∑ j ∈ Finset.Icc 1 m,
          ((1 : ℝ) / (((t + 1 : ℕ) : ℝ) + j) + (1 : ℝ) / ((t : ℝ) + j))) =
        2 * ∑ j ∈ Finset.Icc 1 m,
          ((k : ℝ) / (((t + 1 : ℕ) : ℝ) + j) + (k : ℝ) / ((t : ℝ) + j)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rwa [hmul] at h1
  have hm_le : m ≤ 2 * t + 3 := by
    by_contra hgt
    push Not at hgt
    have hk1 := hnec (k := 1) le_rfl (by omega)
    simp only [Nat.cast_one] at hk1
    rw [stencilBinomRatio_neg_one (by omega), stencilBinomRatio_neg_one (by omega)] at hk1
    have hbound := four_mul_sum_inv_Icc_le t m hm
    have hextra_le : (2 : ℝ) / ((t : ℝ) + (m : ℝ) + 1) ≤ 1 / 2 := by
      have h4 : (4 : ℝ) ≤ (t : ℝ) + (m : ℝ) + 1 := by exact_mod_cast (by omega : 4 ≤ t + m + 1)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hpair_hk1 :
        1 + 2 * ∑ x ∈ Finset.Icc 1 m,
          ((1 : ℝ) / (((t + 1 : ℕ) : ℝ) + x) + (1 : ℝ) / ((t : ℝ) + x)) =
        1 + 4 * (∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / ((t : ℝ) + j)) -
          2 / ((t : ℝ) + 1) + 2 / ((t : ℝ) + (m : ℝ) + 1) := by
      rw [sum_inv_pair_succ_eq t m]
      ring
    rw [hpair_hk1] at hk1
    have hsplit2 : (2 * (m : ℝ) - 2) / ((t : ℝ) + 1) =
        2 * (m : ℝ) / ((t : ℝ) + 1) - 2 / ((t : ℝ) + 1) := by ring
    have hlt_comb :
        (((t + m + 1 : ℕ) : ℝ) / (((t + 1 : ℕ) : ℝ) + 1)) *
          (((t + m + 0 : ℕ) : ℝ) / ((t : ℝ) + 1)) <
          7 / 2 + (2 * (m : ℝ) - 2) / ((t : ℝ) + 1) := by
      simp only [add_zero]
      linarith
    have hclear := clear_denom_succ_r hlt_comb
    simp only [Nat.cast_one, Nat.cast_zero, add_zero] at hclear
    rw [nat_cast_eq_of_le (by omega : 2 * t + 4 ≤ m)] at hclear
    push_cast at hclear
    set d : ℝ := ((m - (2 * t + 4) : ℕ) : ℝ)
    have hdiff :
        2 * ((t : ℝ) + (2 * (t : ℝ) + 4 + d) + 1) * ((t : ℝ) + (2 * (t : ℝ) + 4 + d)) -
          (2 * (7 / 2 : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2) +
            (4 * (2 * (t : ℝ) + 4 + d) - 2 * 2) * ((t : ℝ) + 2)) =
          3 * (t : ℝ) ^ 2 + 8 * (t : ℝ) * d + 5 * (t : ℝ) + 2 * d ^ 2 + 10 * d + 2 := by ring
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hd0 : 0 ≤ d := Nat.cast_nonneg _
    nlinarith
  have hsqrt : 2 * (m : ℝ) + 1 < 9 + Real.sqrt (42 * (t : ℝ) + 70) := by
    have h := barrier_sqrt_bound (l := t + m + 1) (r := t + 1) (l' := t + m) (r' := t)
      (m := m) (by omega) le_rfl hm_le (by omega) (by omega) (c := 6) (B := 5)
      (by norm_num) (by linarith [two_pow_five_ge]) (by linarith [two_pow_five_ge])
      (by norm_num) fun hm2 ↦ ?_
    · have hR : ((t + 1 + t : ℕ) : ℝ) = 2 * (t : ℝ) + 1 := by push_cast; ring
      have h42 : 21 * (2 * (t : ℝ) + 1) + 49 = 42 * (t : ℝ) + 70 := by ring
      rwa [hR, h42] at h
    · set k : ℕ := m / 2
      have hk1 : 1 ≤ k := by omega
      have hnec_k := hnec hk1 (by omega : k ≤ t + m)
      have hpair := sum_inv_pair_le_three_mul (t + 1) t k m hk1 (by omega : m ≤ 2 * k + 1)
      linarith
  exact lt_min (by exact_mod_cast (by omega : 2 * m < 4 * t + 9)) (by linarith)

/-- Stability barrier for asymmetric even/odd-stencil HV schemes
`(t + m + 1, t + 1, t + m + 1, t)`: if $\mathrm{Re}\,H(\theta) > 0$ for all
$\theta \in (0, \pi]$, then $2 m + 1 < \min(4 t + 9,\, 9 + \sqrt{42 t + 70})$. -/
theorem hv_stability_barrier_case4 (t m : ℕ)
    (hpos : ∀ θ ∈ Set.Ioc (0 : ℝ) Real.pi,
      0 < (hvSymbolH (t + m + 1) (t + 1) (t + m + 1) t θ).re) :
    2 * (m : ℝ) + 1 < min (4 * (t : ℝ) + 9) (9 + Real.sqrt (42 * (t : ℝ) + 70)) := by
  have hh0 : hvNodeWeight (t + m + 1) (t + 1) (t + m + 1) t 0 =
      4 * (∑ j ∈ Finset.Icc 1 (m + 1), (1 : ℝ) / ((t : ℝ) + j)) - 2 / ((t : ℝ) + 1) := by
    rw [hvNodeWeight_zero, stencilHarmonicDiff_zero_eq_sum_Icc (by omega),
      stencilHarmonicDiff_zero_eq_sum_Icc (by omega),
      show t + m + 1 = (t + 1) + m by omega, sum_inv_Icc_shift,
      show t + 1 + m = t + (m + 1) by omega, sum_inv_Icc_shift, sum_inv_Icc_succ_eq,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    push_cast
    ring
  have hh0_alt : hvNodeWeight (t + m + 1) (t + 1) (t + m + 1) t 0 =
      2 * (∑ j ∈ Finset.Icc 1 m,
        ((1 : ℝ) / (((t + 1 : ℕ) : ℝ) + j) + (1 : ℝ) / ((t : ℝ) + j))) +
        2 / ((t : ℝ) + (m : ℝ) + 1) := by
    rw [hvNodeWeight_zero, stencilHarmonicDiff_zero_eq_sum_Icc (by omega),
      stencilHarmonicDiff_zero_eq_sum_Icc (by omega),
      show t + m + 1 = (t + 1) + m by omega, sum_inv_Icc_shift,
      show t + 1 + m = t + (m + 1) by omega, sum_inv_Icc_shift,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), Finset.sum_add_distrib]
    push_cast
    ring
  have h0_pos : 0 < hvNodeWeight (t + m + 1) (t + 1) (t + m + 1) t 0 := by
    rw [hh0_alt]
    have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.Icc 1 m,
        ((1 : ℝ) / (((t + 1 : ℕ) : ℝ) + j) + (1 : ℝ) / ((t : ℝ) + j)) :=
      Finset.sum_nonneg fun j _ ↦ by positivity
    positivity
  have hm_le : m ≤ 2 * t + 3 := by
    by_contra hgt
    push Not at hgt
    have hk1 := reHSymbolCoeff_prod_lt_one_add (by omega) (by omega) h0_pos hpos
      (k := 1) le_rfl (by omega)
    simp only [Nat.cast_one, one_mul] at hk1
    rw [stencilBinomRatio_neg_one (by omega), stencilBinomRatio_neg_one (by omega), hh0] at hk1
    have hbound := four_mul_sum_inv_Icc_le t (m + 1) (by omega)
    have hsplit : (2 * ((m + 1 : ℕ) : ℝ) - 2) / ((t : ℝ) + 1) =
        2 * ((m + 1 : ℕ) : ℝ) / ((t : ℝ) + 1) - 2 / ((t : ℝ) + 1) := by ring
    have hnum_eq : 2 * ((m + 1 : ℕ) : ℝ) - 2 = 2 * (m : ℝ) - 0 := by
      push_cast
      ring
    have hlt_comb :
        (((t + m + 1 : ℕ) : ℝ) / (((t + 1 : ℕ) : ℝ) + 1)) *
          (((t + m + 1 : ℕ) : ℝ) / ((t : ℝ) + 1)) <
          3 + (2 * (m : ℝ) - 0) / ((t : ℝ) + 1) := by
      rw [← hnum_eq, hsplit]
      linarith
    have hclear := clear_denom_succ_r hlt_comb
    simp only [Nat.cast_one] at hclear
    rw [nat_cast_eq_of_le (by omega : 2 * t + 4 ≤ m)] at hclear
    push_cast at hclear
    set d : ℝ := ((m - (2 * t + 4) : ℕ) : ℝ)
    have hdiff :
        2 * ((t : ℝ) + (2 * (t : ℝ) + 4 + d) + 1) * ((t : ℝ) + (2 * (t : ℝ) + 4 + d) + 1) -
          (2 * 3 * ((t : ℝ) + 1) * ((t : ℝ) + 2) +
            (4 * (2 * (t : ℝ) + 4 + d) - 2 * 0) * ((t : ℝ) + 2)) =
          4 * (t : ℝ) ^ 2 + 8 * (t : ℝ) * d + 10 * (t : ℝ) + 2 * d ^ 2 + 12 * d + 6 := by ring
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hd0 : 0 ≤ d := Nat.cast_nonneg _
    nlinarith
  refine lt_min (by exact_mod_cast (by omega : 2 * m + 1 < 4 * t + 9)) ?_
  have hsqrt := barrier_sqrt_bound (l := t + m + 1) (r := t + 1) (l' := t + m + 1) (r' := t)
    (m := m) (by omega) le_rfl hm_le (by omega) (by omega) (c := 7) (B := 21 / 4)
    (by norm_num) (by linarith [two_pow_twentyone_div_four_ge])
    (by linarith [two_pow_twentyone_div_four_ge]) le_rfl fun hm2 ↦ ?_
  · have hR : ((t + 1 + t : ℕ) : ℝ) = 2 * (t : ℝ) + 1 := by push_cast; ring
    have h42 : 21 * (2 * (t : ℝ) + 1) + 49 = 42 * (t : ℝ) + 70 := by ring
    rwa [hR, h42] at hsqrt
  · set k : ℕ := m / 2
    have hk1 : 1 ≤ k := by omega
    have hnec_k := reHSymbolCoeff_prod_lt_one_add (by omega) (by omega) h0_pos hpos
      hk1 (by omega : k ≤ t + m + 1)
    rw [hh0_alt] at hnec_k
    set γ : ℝ := ∑ j ∈ Finset.Icc 1 k,
      ((k : ℝ) / (((t + 1 : ℕ) : ℝ) + j) + (k : ℝ) / ((t : ℝ) + j))
    have hpair := sum_inv_pair_le_three_mul (t + 1) t k m hk1 (by omega : m ≤ 2 * k + 1)
    have hsum_eq :
        (k : ℝ) * (2 * ∑ j ∈ Finset.Icc 1 m,
          ((1 : ℝ) / (((t + 1 : ℕ) : ℝ) + j) + (1 : ℝ) / ((t : ℝ) + j))) =
        2 * ∑ j ∈ Finset.Icc 1 m,
          ((k : ℝ) / (((t + 1 : ℕ) : ℝ) + j) + (k : ℝ) / ((t : ℝ) + j)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hextra : (k : ℝ) * (2 / ((t : ℝ) + (m : ℝ) + 1)) ≤ γ := by
      have hm2_real : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm2
      have h1 : (k : ℝ) / ((t : ℝ) + (m : ℝ) + 1) ≤
          (k : ℝ) / (((t + 1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by push_cast; linarith)
      have h2 : (k : ℝ) / ((t : ℝ) + (m : ℝ) + 1) ≤
          (k : ℝ) / ((t : ℝ) + ((1 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by push_cast; linarith)
      have h1_mem := Finset.single_le_sum (f := fun j : ℕ ↦
        (k : ℝ) / (((t + 1 : ℕ) : ℝ) + j) + (k : ℝ) / ((t : ℝ) + j))
        (fun j _ ↦ by positivity) (Finset.mem_Icc.mpr ⟨le_rfl, hk1⟩)
      have hsplit_k : (k : ℝ) * (2 / ((t : ℝ) + (m : ℝ) + 1)) =
          (k : ℝ) / ((t : ℝ) + (m : ℝ) + 1) + (k : ℝ) / ((t : ℝ) + (m : ℝ) + 1) := by ring
      simp only [Nat.cast_one] at h1 h2 h1_mem
      linarith
    linarith

private lemma lt_min_linear_sqrt_of_eq {x a b c d e : ℝ}
    (hlt : a < min b (9 + Real.sqrt c)) (ha : x = a) (hb : b = d) (hc : c = e) :
    x < min d (9 + Real.sqrt e) := by
  subst ha hb hc
  exact hlt

/-- General stability barrier for optimal hybrid-variable discretizations on any continuous
stencil `(l, r, l', r')` (`l' ≤ l ≤ l' + 1`, `r' ≤ r ≤ r' + 1`): if $\mathrm{Re}\,H(\theta) > 0$
for all $\theta \in (0, \pi]$, then
$L - R < \min(2 R + 7,\, 9 + \sqrt{21 R + 49})$ where $L = l + l'$ and $R = r + r'$. -/
theorem hv_general_stability_barrier {l r l' r' : ℕ}
    (hl : l' ≤ l) (hl1 : l ≤ l' + 1) (hr : r' ≤ r) (hr1 : r ≤ r' + 1)
    (hpos : ∀ θ ∈ Set.Ioc (0 : ℝ) Real.pi, 0 < (hvSymbolH l r l' r' θ).re) :
    ((l + l' : ℕ) : ℝ) - ((r + r' : ℕ) : ℝ) <
      min (2 * ((r + r' : ℕ) : ℝ) + 7) (9 + Real.sqrt (21 * ((r + r' : ℕ) : ℝ) + 49)) := by
  rcases lt_or_ge (r + r') (l + l') with hRL | hLR
  · rcases eq_or_lt_of_le hl with rfl | hl_lt <;> rcases eq_or_lt_of_le hr with rfl | hr_lt
    · obtain ⟨m, rfl⟩ : ∃ m, l' = r' + m := ⟨l' - r', by omega⟩
      exact lt_min_linear_sqrt_of_eq (hv_stability_barrier_case1 r' m (by omega) hpos)
        (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
    · have hr_eq : r = r' + 1 := by omega
      subst hr_eq
      obtain ⟨m, rfl⟩ : ∃ m, l' = r' + m + 1 := ⟨l' - r' - 1, by omega⟩
      exact lt_min_linear_sqrt_of_eq (hv_stability_barrier_case4 r' m hpos)
        (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
    · have hl_eq : l = l' + 1 := by omega
      subst hl_eq
      obtain ⟨m, rfl⟩ : ∃ m, l' = r' + m := ⟨l' - r', by omega⟩
      exact lt_min_linear_sqrt_of_eq (hv_stability_barrier_case2 r' m hpos)
        (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
    · have hl_eq : l = l' + 1 := by omega
      have hr_eq : r = r' + 1 := by omega
      subst hl_eq hr_eq
      obtain ⟨m, rfl⟩ : ∃ m, l' = r' + m := ⟨l' - r', by omega⟩
      exact lt_min_linear_sqrt_of_eq (hv_stability_barrier_case3 r' m (by omega) hpos)
        (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
  · have hle : ((l + l' : ℕ) : ℝ) - ((r + r' : ℕ) : ℝ) ≤ 0 :=
      sub_nonpos.mpr (Nat.cast_le.mpr hLR)
    exact hle.trans_lt (lt_min (by positivity) (by positivity))

/-- Pair-parameterized form of **Theorem 3.1 (`thm:bar_sqrt`)**: for any `(L, R)` and
`(l, r, l', r') = stencilFromPair L R`, if `0 < (hvSymbolH l r l' r' θ).re` for all
`θ ∈ (0, π]`, then `L - R < min (2 * R + 7) (9 + Real.sqrt (21 * R + 49))`. -/
theorem hv_general_stability_barrier_pair {L R : ℕ}
    (hpos : let (l, r, l', r') := stencilFromPair L R
      ∀ θ ∈ Set.Ioc (0 : ℝ) Real.pi, 0 < (hvSymbolH l r l' r' θ).re) :
    ((L : ℝ) - (R : ℝ)) <
      min (2 * (R : ℝ) + 7) (9 + Real.sqrt (21 * (R : ℝ) + 49)) := by
  obtain ⟨hl, hl1, hr, hr1⟩ := stencilFromPair_continuous L R
  have hbar := hv_general_stability_barrier hl hl1 hr hr1 hpos
  rwa [show L - L / 2 + L / 2 = L by omega, show R - R / 2 + R / 2 = R by omega] at hbar

/-- Instability contrapositive of **Theorem 3.1 (`thm:bar_sqrt`)**: if
`min (2 * R + 7) (9 + Real.sqrt (21 * R + 49)) ≤ L - R`, then the semi-discretized HV method on
`stencilFromPair L R` is unstable. -/
theorem not_isHvStable_of_barrier_violated {L R : ℕ}
    (hviol : min (2 * (R : ℝ) + 7) (9 + Real.sqrt (21 * (R : ℝ) + 49)) ≤
      ((L : ℝ) - (R : ℝ))) :
    let (l, r, l', r') := stencilFromPair L R
    ¬ IsHvStable l r l' r' := by
  intro hstab
  rw [isHvStable_iff_frank_Ioc_pi] at hstab
  have hlt := hv_general_stability_barrier_pair fun θ hθ ↦ (hstab θ hθ).1
  linarith

end StabilityBarrier

/-! ### 4. Counterexample to the Source Concavity Claim on `ln(1 + k / x)` -/

section ErrataCounterexample

/-- Concrete counterexample at $t = 2, k = 3$ ($m = 6 \le 2 t + 3$) refuting the source's
concavity claim on $x \mapsto \ln(1 + k / x)$:
$\prod_{j=1}^3 (1 + 3 / (2 + j))^2 = 784 / 25 < 4096 / 125 = (1 + 3 / 3)^3 (1 + 3 / 5)^3$,
so taking logarithms yields the strict reverse of the claimed inequality. -/
theorem thm_bar_sqrt_jensen_counterexample :
    (∏ j ∈ Finset.Icc (1 : ℕ) 3, (1 + (3 : ℝ) / ((2 : ℝ) + j)) ^ 2 : ℝ) = 784 / 25 ∧
    ((1 + (3 : ℝ) / 3) ^ 3 * (1 + (3 : ℝ) / 5) ^ 3 : ℝ) = 4096 / 125 ∧
    Real.log (∏ j ∈ Finset.Icc (1 : ℕ) 3, (1 + (3 : ℝ) / ((2 : ℝ) + j)) ^ 2) <
      3 * Real.log (1 + (3 : ℝ) / 3) + 3 * Real.log (1 + (3 : ℝ) / 5) := by
  have hprod :
      (∏ j ∈ Finset.Icc (1 : ℕ) 3, (1 + (3 : ℝ) / ((2 : ℝ) + j)) ^ 2 : ℝ) = 784 / 25 := by
    rw [Finset.prod_Icc_succ_top (by norm_num : 1 ≤ 3),
      Finset.prod_Icc_succ_top (by norm_num : 1 ≤ 2), Finset.Icc_self, Finset.prod_singleton]
    norm_num
  have hend : ((1 + (3 : ℝ) / 3) ^ 3 * (1 + (3 : ℝ) / 5) ^ 3 : ℝ) = 4096 / 125 := by
    norm_num
  refine ⟨hprod, hend, ?_⟩
  rw [hprod]
  have hlog_eq : 3 * Real.log (1 + (3 : ℝ) / 3) + 3 * Real.log (1 + (3 : ℝ) / 5) =
      Real.log (4096 / 125) := by
    have hpow1 : (3 : ℝ) * Real.log (1 + (3 : ℝ) / 3) =
        Real.log ((1 + (3 : ℝ) / 3) ^ 3) := by
      simp
    have hpow2 : (3 : ℝ) * Real.log (1 + (3 : ℝ) / 5) =
        Real.log ((1 + (3 : ℝ) / 5) ^ 3) := by
      simp
    rw [hpow1, hpow2, ← Real.log_mul (by positivity) (by positivity), hend]
  rw [hlog_eq]
  exact Real.log_lt_log (by norm_num) (by norm_num)

end ErrataCounterexample

end Papers.arxiv_2505_05792

end
