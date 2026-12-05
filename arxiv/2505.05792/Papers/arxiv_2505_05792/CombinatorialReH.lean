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

public import PaperLib.NumericalAnalysis.FiniteDifference.HermiteInterpolation
public import PaperLib.NumericalAnalysis.FiniteDifference.HybridVariable
public import Papers.arxiv_2505_05792.BinomialCosineSums
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Int.Interval

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Representations of $\mathrm{Re}\,H(\theta)$ via Symmetric Binomial Sums

This module formalizes the combinatorial framework for the real part $\mathrm{Re}\,H(\theta)$ of
the nodal Fourier symbol of hybrid-variable (HV) discrete differential operators from Section 3.2
and Appendix C of Xianyi Zeng, *"On the Stability Barrier of Hermite Type Discretizations of
Advection Equations"* (`arXiv:2505.05792`, `arXiv:2505.05792v1`).

## Main declarations

- **Three-index binomial trigonometric sums (`app:comb`)**:
  `paperBinomCos`, `paperBinomSin`, `paperShiftedBinomCos`, `paperShiftedBinomSin`, their
  explicit finite-interval summation formulas, and their coupled first-order differential
  equations `hasDerivAt_paperBinomCos`, `hasDerivAt_paperBinomSin`, and
  `hasDerivAt_paperShiftedBinomSin`.
- **Symmetric binomial cosine sum identities (`lm:bar_reh_cfun_alt`, `lm:bar_reh_cfun_der`)**:
  `symmBinomialCosSum_eq_paperBinomCos`, `symmBinomialCosSum_alt`,
  `symmBinomialCosSum_secondDeriv`, and `symmBinomialCosSum_at_pi`.
- **Rising-factorial polynomials (`risingBinomPoly`)**:
  `risingBinomPoly`, `eval_risingBinomPoly`, `coeff_zero_risingBinomPoly`, and
  `coeff_one_risingBinomPoly`.
- **Odd difference polynomials, even-power factorizations, and master representation**:
  `oddPartEvenPoly`, `symmDiffPoly` / `symmEvenPoly`, `checkDiffPoly` / `checkEvenPoly`,
  `hatDiffPoly` / `hatEvenPoly`, `tildeDiffPoly` / `tildeEvenPoly`,
  `contEvenOddDiffPoly` / `contEvenOddEvenPoly`, the unified master representation
  `re_hvSymbolH_eq_evenPoly_iteratedDeriv`, all four paper stencil representations
  (`re_hvSymbolH_even_even`, `re_hvSymbolH_odd_odd`, `re_hvSymbolH_odd_even`,
  `re_hvSymbolH_paper_tilde`), the repaired continuous even-$L$, odd-$R$ representation
  `re_hvSymbolH_even_odd`, and the $m = 1$ nonnegativity result `re_hvSymbolH_m_one_nonneg`.

## Source correspondence

Source files: `section_bar.tex` (Section 3.2, lines 145–284) and `app_comb.tex` (Appendix C,
lines 1–88):

- Appendix C (coupled derivative identities): `paperBinomCos`, `paperBinomSin`,
  `paperShiftedBinomCos`, `paperShiftedBinomSin`, `hasDerivAt_paperBinomCos`,
  `hasDerivAt_paperBinomSin`, `hasDerivAt_paperShiftedBinomSin`.
- Lemmas 3.5–3.6 and evaluation at $\pi$:
  `symmBinomialCosSum_alt`, `symmBinomialCosSum_secondDeriv`, `symmBinomialCosSum_at_pi`.
- Rising-factorial coefficients: `risingBinomPoly`, `coeff_zero_risingBinomPoly`,
  `coeff_one_risingBinomPoly`.
- Case 1 ($\mathrm{Re}\,H(\theta)$ for even $L$, even $R$): `symmDiffPoly`, `symmEvenPoly`,
  `re_hvSymbolH_even_even`.
- Case 2 ($\mathrm{Re}\,H(\theta)$ for odd $L$, odd $R$): `checkDiffPoly`, `checkEvenPoly`,
  `re_hvSymbolH_odd_odd`.
- Case 3 ($\mathrm{Re}\,H(\theta)$ for odd $L$, even $R$): `hatDiffPoly`, `hatEvenPoly`,
  `re_hvSymbolH_odd_even`.
- Case 4 (fourth paper stencil): `tildeDiffPoly`, `tildeEvenPoly`, `re_hvSymbolH_paper_tilde`.
- Continuous even-$L$, odd-$R$ repair (`(l, r, l', r') = (t + m + 1, t + 1, t + m + 1, t)`):
  `contEvenOddDiffPoly`, `contEvenOddEvenPoly`, `re_hvSymbolH_even_odd`.
- Remark 3.7 (`m = 1` case): `re_hvSymbolH_m_one`, `re_hvSymbolH_m_one_nonneg`.

## Formalization notes

In `section_bar.tex` line 270, the fourth stencil case `(L, R) = (2t + 2m + 2, 2t)` is paired
with `(l, r, l', r') = (t + m + 2, t + 1, t + m, t)`, which has `l - l' = 2` (violating
continuous stencil nesting `l' ≤ l ≤ l' + 1`). While the algebraic identity
still holds on `(t + m + 2, t + 1, t + m, t)` (formalized in
`re_hvSymbolH_paper_tilde`), the continuous stencil for `(L, R) = (2t + 2m + 2, 2t + 1)` is
`(l, r, l', r') = (t + m + 1, t + 1, t + m + 1, t)` (formalized in `re_hvSymbolH_even_odd`).
-/

@[expose] public section

open NumericalAnalysis Polynomial
open scoped Polynomial

namespace Papers.arxiv_2505_05792

/-! ### 1. Three-Index Binomial Trigonometric Sums and Coupled Derivatives -/

/-- Three-index binomial cosine sum
$\sum_{k \in \mathbb{Z}} \binom{m_1}{n+k}\binom{m_2}{n-k}\cos(k\theta)$. -/
noncomputable def paperBinomCos (m₁ m₂ : ℕ) (n : ℤ) (θ : ℝ) : ℝ :=
  binomialCosSum m₁ m₂ n θ

/-- Definitional expansion of `paperBinomCos`. -/
theorem paperBinomCos_def (m₁ m₂ : ℕ) (n : ℤ) (θ : ℝ) :
    paperBinomCos m₁ m₂ n θ = binomialCosSum m₁ m₂ n θ := rfl

/-- Three-index binomial sine sum
$\sum_{k \in \mathbb{Z}} \binom{m_1}{n+k}\binom{m_2}{n-k}\sin(k\theta)$. -/
noncomputable def paperBinomSin (m₁ m₂ : ℕ) (n : ℤ) (θ : ℝ) : ℝ :=
  -binomialSinSum m₁ m₂ n θ

/-- Definitional expansion of `paperBinomSin`. -/
theorem paperBinomSin_def (m₁ m₂ : ℕ) (n : ℤ) (θ : ℝ) :
    paperBinomSin m₁ m₂ n θ = -binomialSinSum m₁ m₂ n θ := rfl

/-- Shifted three-index binomial cosine sum
$\sum_{k \in \mathbb{Z}} \binom{m_1}{n+k}\binom{m_2}{n+1-k}\cos(k\theta)$. -/
noncomputable def paperShiftedBinomCos (m₁ m₂ : ℕ) (n : ℤ) (θ : ℝ) : ℝ :=
  shiftedBinomialCosSum m₁ m₂ n θ

/-- Definitional expansion of `paperShiftedBinomCos`. -/
theorem paperShiftedBinomCos_def (m₁ m₂ : ℕ) (n : ℤ) (θ : ℝ) :
    paperShiftedBinomCos m₁ m₂ n θ = shiftedBinomialCosSum m₁ m₂ n θ := rfl

/-- Shifted three-index binomial sine sum
$\sum_{k \in \mathbb{Z}} \binom{m_1}{n+k}\binom{m_2}{n+1-k}\sin(k\theta)$. -/
noncomputable def paperShiftedBinomSin (m₁ m₂ : ℕ) (n : ℤ) (θ : ℝ) : ℝ :=
  -shiftedBinomialSinSum m₁ m₂ n θ

/-- Definitional expansion of `paperShiftedBinomSin`. -/
theorem paperShiftedBinomSin_def (m₁ m₂ : ℕ) (n : ℤ) (θ : ℝ) :
    paperShiftedBinomSin m₁ m₂ n θ = -shiftedBinomialSinSum m₁ m₂ n θ := rfl

private lemma intChoose_sub_eq_zero_of_bound {m₁ m₂ : ℕ} {n k : ℤ}
    (hk : ((m₁ + m₂ + n.natAbs : ℕ) : ℤ) < |k|) : intChoose m₁ (n - k) = 0 := by
  rcases abs_cases k with ⟨_, _⟩ | ⟨_, _⟩
  · exact intChoose_of_neg m₁ (by omega)
  · exact intChoose_eq_zero_of_lt m₁ (by omega)

private lemma sum_Icc_neg_index (B : ℤ) (f : ℤ → ℝ) :
    ∑ k ∈ Finset.Icc (-B) B, f k = ∑ k ∈ Finset.Icc (-B) B, f (-k) :=
  Finset.sum_bij (fun k _ ↦ -k)
    (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega) (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ ⟨-k, by rw [Finset.mem_Icc] at hk ⊢; omega, by omega⟩)
    (fun _ _ ↦ by rw [neg_neg])

private lemma sum_Icc_enlarge_neg {B₀ B : ℤ} (hB : B₀ ≤ B) (f : ℤ → ℝ)
    (hf : ∀ k : ℤ, B₀ < |k| → f k = 0) :
    ∑ k ∈ Finset.Icc (-B₀) B₀, f k = ∑ k ∈ Finset.Icc (-B) B, f (-k) := by
  have hsub : ∑ k ∈ Finset.Icc (-B₀) B₀, f k = ∑ k ∈ Finset.Icc (-B) B, f k := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc (neg_le_neg hB) hB) fun k _ hk_mem ↦ hf k ?_
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk_mem
    rcases hk_mem with h1 | h2
    · exact lt_of_lt_of_le (by omega) (neg_le_abs k)
    · exact lt_of_lt_of_le h2 (le_abs_self k)
  rw [hsub, sum_Icc_neg_index]

/-- Explicit finite-interval summation formula for `paperBinomCos`. -/
theorem paperBinomCos_eq_sum_Icc (m₁ m₂ : ℕ) (n : ℤ) (θ : ℝ)
    {B : ℤ} (hB : ((m₁ + m₂ + n.natAbs : ℕ) : ℤ) ≤ B) :
    paperBinomCos m₁ m₂ n θ =
      ∑ k ∈ Finset.Icc (-B) B,
        (intChoose m₁ (n + k) : ℝ) * (intChoose m₂ (n - k) : ℝ) * Real.cos (k * θ) := by
  rw [paperBinomCos_def, binomialCosSum_eq_sum_Icc m₁ m₂ n θ hB, sum_Icc_neg_index]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show n - -k = n + k by ring, show n + -k = n - k by ring,
    show ((-k : ℤ) : ℝ) * θ = -(k * θ) by push_cast; ring, Real.cos_neg]

/-- Explicit finite-interval summation formula for `paperBinomSin`. -/
theorem paperBinomSin_eq_sum_Icc (m₁ m₂ : ℕ) (n : ℤ) (θ : ℝ)
    {B : ℤ} (hB : ((m₁ + m₂ + n.natAbs : ℕ) : ℤ) ≤ B) :
    paperBinomSin m₁ m₂ n θ =
      ∑ k ∈ Finset.Icc (-B) B,
        (intChoose m₁ (n + k) : ℝ) * (intChoose m₂ (n - k) : ℝ) * Real.sin (k * θ) := by
  let B₀ : ℤ := ((m₁ + m₂ + n.natAbs : ℕ) : ℤ)
  have hdef : binomialSinSum m₁ m₂ n θ = ∑ k ∈ Finset.Icc (-B₀) B₀,
      (intChoose m₁ (n - k) : ℝ) * (intChoose m₂ (n + k) : ℝ) * Real.sin (k * θ) := rfl
  rw [paperBinomSin_def, hdef, ← Finset.sum_neg_distrib,
    sum_Icc_enlarge_neg hB _ fun k hk ↦ by rw [intChoose_sub_eq_zero_of_bound hk]; simp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show n - -k = n + k by ring, show n + -k = n - k by ring,
    show ((-k : ℤ) : ℝ) * θ = -(k * θ) by push_cast; ring, Real.sin_neg]; ring

/-- Explicit finite-interval summation formula for `paperShiftedBinomCos`. -/
theorem paperShiftedBinomCos_eq_sum_Icc (m₁ m₂ : ℕ) (n : ℤ) (θ : ℝ)
    {B : ℤ} (hB : ((m₁ + m₂ + n.natAbs : ℕ) : ℤ) ≤ B) :
    paperShiftedBinomCos m₁ m₂ n θ =
      ∑ k ∈ Finset.Icc (-B) B,
        (intChoose m₁ (n + k) : ℝ) * (intChoose m₂ (n + 1 - k) : ℝ) * Real.cos (k * θ) := by
  let B₀ : ℤ := ((m₁ + m₂ + n.natAbs : ℕ) : ℤ)
  have hdef : shiftedBinomialCosSum m₁ m₂ n θ = ∑ k ∈ Finset.Icc (-B₀) B₀,
      (intChoose m₁ (n - k) : ℝ) * (intChoose m₂ (n + 1 + k) : ℝ) * Real.cos (k * θ) := rfl
  rw [paperShiftedBinomCos_def, hdef,
    sum_Icc_enlarge_neg hB _ fun k hk ↦ by rw [intChoose_sub_eq_zero_of_bound hk]; simp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show n - -k = n + k by ring, show n + 1 + -k = n + 1 - k by ring,
    show ((-k : ℤ) : ℝ) * θ = -(k * θ) by push_cast; ring, Real.cos_neg]

/-- Explicit finite-interval summation formula for `paperShiftedBinomSin`. -/
theorem paperShiftedBinomSin_eq_sum_Icc (m₁ m₂ : ℕ) (n : ℤ) (θ : ℝ)
    {B : ℤ} (hB : ((m₁ + m₂ + n.natAbs : ℕ) : ℤ) ≤ B) :
    paperShiftedBinomSin m₁ m₂ n θ =
      ∑ k ∈ Finset.Icc (-B) B,
        (intChoose m₁ (n + k) : ℝ) * (intChoose m₂ (n + 1 - k) : ℝ) * Real.sin (k * θ) := by
  let B₀ : ℤ := ((m₁ + m₂ + n.natAbs : ℕ) : ℤ)
  have hdef : shiftedBinomialSinSum m₁ m₂ n θ = ∑ k ∈ Finset.Icc (-B₀) B₀,
      (intChoose m₁ (n - k) : ℝ) * (intChoose m₂ (n + 1 + k) : ℝ) * Real.sin (k * θ) := rfl
  rw [paperShiftedBinomSin_def, hdef, ← Finset.sum_neg_distrib,
    sum_Icc_enlarge_neg hB _ fun k hk ↦ by rw [intChoose_sub_eq_zero_of_bound hk]; simp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show n - -k = n + k by ring, show n + 1 + -k = n + 1 - k by ring,
    show ((-k : ℤ) : ℝ) * θ = -(k * θ) by push_cast; ring, Real.sin_neg]; ring

/-- Coupled first-order derivative identity for `paperBinomCos`:
$C'_{m_1, m_2; n}(\theta) = -m_1 s_{m_1 - 1, m_2; n - 1}(\theta) + n S_{m_1, m_2; n}(\theta)$. -/
theorem hasDerivAt_paperBinomCos {m₁ : ℕ} (hm₁ : 1 ≤ m₁) (m₂ : ℕ) (n : ℤ) (θ : ℝ) :
    HasDerivAt (paperBinomCos m₁ m₂ n)
      (-(m₁ : ℝ) * paperShiftedBinomSin (m₁ - 1) m₂ (n - 1) θ +
        (n : ℝ) * paperBinomSin m₁ m₂ n θ) θ := by
  have hfun : paperBinomCos m₁ m₂ n = binomialCosSum m₁ m₂ n := rfl
  rw [hfun]
  convert hasDerivAt_binomialCosSum hm₁ m₂ n θ using 1
  rw [paperShiftedBinomSin_def, paperBinomSin_def]; ring

/-- Coupled first-order derivative identity for `paperBinomSin`:
$S'_{m_1, m_2; n}(\theta) = m_1 c_{m_1 - 1, m_2; n - 1}(\theta) - n C_{m_1, m_2; n}(\theta)$. -/
theorem hasDerivAt_paperBinomSin {m₁ : ℕ} (hm₁ : 1 ≤ m₁) (m₂ : ℕ) (n : ℤ) (θ : ℝ) :
    HasDerivAt (paperBinomSin m₁ m₂ n)
      ((m₁ : ℝ) * paperShiftedBinomCos (m₁ - 1) m₂ (n - 1) θ -
        (n : ℝ) * paperBinomCos m₁ m₂ n θ) θ := by
  have hfun : paperBinomSin m₁ m₂ n = fun t ↦ -binomialSinSum m₁ m₂ n t := rfl
  rw [hfun]
  convert (hasDerivAt_binomialSinSum hm₁ m₂ n θ).neg using 1
  rw [paperShiftedBinomCos_def, paperBinomCos_def]; ring

/-- Coupled first-order derivative identity for `paperShiftedBinomSin`:
$s'_{m_1, m_2; n}(\theta) = (n + 1) c_{m_1, m_2; n}(\theta) - m_2 C_{m_1, m_2 - 1; n}(\theta)$.
-/
theorem hasDerivAt_paperShiftedBinomSin (m₁ : ℕ) {m₂ : ℕ} (hm₂ : 1 ≤ m₂) (n : ℤ) (θ : ℝ) :
    HasDerivAt (paperShiftedBinomSin m₁ m₂ n)
      (((n + 1 : ℤ) : ℝ) * paperShiftedBinomCos m₁ m₂ n θ -
        (m₂ : ℝ) * paperBinomCos m₁ (m₂ - 1) n θ) θ := by
  have hfun : paperShiftedBinomSin m₁ m₂ n = fun t ↦ -shiftedBinomialSinSum m₁ m₂ n t := rfl
  rw [hfun]
  convert (hasDerivAt_shiftedBinomialSinSum m₁ hm₂ n θ).neg using 1
  rw [paperShiftedBinomCos_def, paperBinomCos_def]; ring

/-! ### 2. Symmetric Binomial Cosine Sum Identities -/

/-- Equivalence between `symmBinomialCosSum m n θ` and `paperBinomCos m m n θ`. -/
theorem symmBinomialCosSum_eq_paperBinomCos (m n : ℕ) (θ : ℝ) :
    symmBinomialCosSum m n θ = paperBinomCos m m n θ := rfl

/-- Half-angle sum-of-squares expansion of `symmBinomialCosSum` for $n \le m$. -/
theorem symmBinomialCosSum_alt {m n : ℕ} (hnm : n ≤ m) (θ : ℝ) :
    symmBinomialCosSum m n θ =
      ∑ k ∈ Finset.Icc n m,
        (m.choose (m - k) : ℝ) * ((2 * k).choose (2 * n) : ℝ) *
          Real.sin (θ / 2) ^ (2 * (m - k)) * Real.cos (θ / 2) ^ (2 * (k - n)) :=
  symmBinomialCosSum_eq_sum_sin_cos hnm θ

/-- Second-order ordinary differential equation for `symmBinomialCosSum`:
$C_{m, n}''(\theta) = m^2 C_{m - 1, n - 1}(\theta) - n^2 C_{m, n}(\theta)$. -/
theorem symmBinomialCosSum_secondDeriv {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (θ : ℝ) :
    iteratedDeriv 2 (symmBinomialCosSum m n) θ =
      (m : ℝ) ^ 2 * symmBinomialCosSum (m - 1) (n - 1) θ -
        (n : ℝ) ^ 2 * symmBinomialCosSum m n θ :=
  iteratedDeriv_two_symmBinomialCosSum hm hn θ

/-- Boundary evaluation of `symmBinomialCosSum` at $\theta = \pi$:
$C_{m, n}(\pi) = \binom{m}{n}$. -/
theorem symmBinomialCosSum_at_pi (m n : ℕ) :
    symmBinomialCosSum m n Real.pi = (m.choose n : ℝ) :=
  symmBinomialCosSum_pi m n

/-! ### 3. Rising-Factorial Polynomials and Coefficients -/

/-- Rising-factorial polynomial $P_{t, m}(x) = \prod_{j = 0}^{m - 1} (x + t + j + 1)$. -/
noncomputable def risingBinomPoly (t m : ℕ) : Polynomial ℝ :=
  ∏ j ∈ Finset.range m, (X + C ((t + j + 1 : ℕ) : ℝ))

/-- Definitional expansion of `risingBinomPoly`. -/
theorem risingBinomPoly_def (t m : ℕ) :
    risingBinomPoly t m = ∏ j ∈ Finset.range m, (X + C ((t + j + 1 : ℕ) : ℝ)) := rfl

@[simp, grind =]
theorem risingBinomPoly_zero (t : ℕ) : risingBinomPoly t 0 = 1 := by
  simp [risingBinomPoly_def]

theorem risingBinomPoly_succ (t m : ℕ) :
    risingBinomPoly t (m + 1) = risingBinomPoly t m * (X + C ((t + m + 1 : ℕ) : ℝ)) := by
  rw [risingBinomPoly_def, Finset.prod_range_succ, risingBinomPoly_def]

/-- Evaluation of `risingBinomPoly t m` at $x \in \mathbb{R}$. -/
theorem eval_risingBinomPoly (t m : ℕ) (x : ℝ) :
    (risingBinomPoly t m).eval x = ∏ j ∈ Finset.range m, (x + ((t + j + 1 : ℕ) : ℝ)) := by
  simp [risingBinomPoly_def, eval_prod]

private theorem natDegree_risingBinomPoly_le (t m : ℕ) :
    (risingBinomPoly t m).natDegree ≤ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [risingBinomPoly_succ]
    refine (natDegree_mul_le).trans ?_
    have h1 : (X + C ((t + m + 1 : ℕ) : ℝ) : Polynomial ℝ).natDegree ≤ 1 := by compute_degree!
    omega

/-- Constant coefficient of `risingBinomPoly t m`: $[P_{t, m}]_0 = \frac{(t + m)!}{t!}$. -/
theorem coeff_zero_risingBinomPoly (t m : ℕ) :
    (risingBinomPoly t m).coeff 0 = ((t + m).factorial : ℝ) / (t.factorial : ℝ) := by
  induction m with
  | zero => simp [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t) :
      (t.factorial : ℝ) ≠ 0)]
  | succ m ih =>
    rw [risingBinomPoly_succ, mul_coeff_zero, ih]
    simp only [coeff_add, coeff_X_zero, coeff_C_zero, zero_add]
    have hfac : ((t + (m + 1)).factorial : ℝ) =
        ((t + m).factorial : ℝ) * ((t + m + 1 : ℕ) : ℝ) := by
      rw [show t + (m + 1) = (t + m) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    rw [hfac, div_mul_eq_mul_div]

private theorem stencilHarmonicDiff_zero_eq_sub (a b : ℕ) :
    stencilHarmonicDiff a b 0 = (harmonic a : ℝ) - (harmonic b : ℝ) := by
  rw [stencilHarmonicDiff_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h)]; simp

/-- Linear coefficient of `risingBinomPoly t m`:
$[P_{t, m}]_1 = \frac{(t + m)!}{t!} \zeta_0^{t + m, t}$. -/
theorem coeff_one_risingBinomPoly (t m : ℕ) :
    (risingBinomPoly t m).coeff 1 =
      (((t + m).factorial : ℝ) / (t.factorial : ℝ)) * stencilHarmonicDiff (t + m) t 0 := by
  induction m with
  | zero =>
    have h1 : (1 : Polynomial ℝ).coeff 1 = 0 := by rw [← C_1, coeff_C]; simp
    simp [h1]
  | succ m ih =>
    rw [risingBinomPoly_succ, mul_add, coeff_add, coeff_mul_X, coeff_mul_C,
      coeff_zero_risingBinomPoly, ih, stencilHarmonicDiff_zero_eq_sub,
      stencilHarmonicDiff_zero_eq_sub]
    have hharm : (harmonic (t + (m + 1)) : ℝ) =
        (harmonic (t + m) : ℝ) + ((t + m + 1 : ℕ) : ℝ)⁻¹ := by
      rw [show t + (m + 1) = (t + m) + 1 by omega, harmonic_succ]; push_cast; ring
    have hfac : ((t + (m + 1)).factorial : ℝ) =
        ((t + m).factorial : ℝ) * ((t + m + 1 : ℕ) : ℝ) := by
      rw [show t + (m + 1) = (t + m) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have ha : ((t + m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hharm, hfac]; field_simp [ha]; ring

/-! ### 4. Odd Difference Polynomials and Even-Power Factorizations -/

/-- Even-power quotient polynomial extracting odd-degree coefficients of `A`. -/
noncomputable def oddPartEvenPoly (A : Polynomial ℝ) (d : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (d + 1), C (2 * A.coeff (2 * j + 1)) * X ^ (2 * j)

/-- Definitional expansion of `oddPartEvenPoly`. -/
theorem oddPartEvenPoly_def (A : Polynomial ℝ) (d : ℕ) :
    oddPartEvenPoly A d =
      ∑ j ∈ Finset.range (d + 1), C (2 * A.coeff (2 * j + 1)) * X ^ (2 * j) := rfl

private theorem coeff_oddPartEvenPoly (A : Polynomial ℝ) (d n : ℕ) :
    (oddPartEvenPoly A d).coeff n =
      if Even n ∧ n / 2 ≤ d then 2 * A.coeff (n + 1) else 0 := by
  rw [oddPartEvenPoly_def, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow]
  rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
  · have hev : Even (2 * j) := ⟨j, by ring⟩
    simp only [hev, show (2 * j) / 2 = j by omega, true_and]
    by_cases hjd : j ≤ d
    · simp only [hjd, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [show ¬(2 * j = 2 * i) by omega]
      · intro hj_mem; exact absurd (Finset.mem_range.mpr (by omega)) hj_mem
    · simp only [hjd, ↓reduceIte]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi; simp [show ¬(2 * j = 2 * i) by omega]
  · have hnot : ¬Even (2 * j + 1) := by rintro ⟨k, hk⟩; omega
    simp only [hnot, false_and, ↓reduceIte]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [show ¬(2 * j + 1 = 2 * i) by omega]

private theorem coeff_two_mul_oddPartEvenPoly (A : Polynomial ℝ) (d j : ℕ) :
    (oddPartEvenPoly A d).coeff (2 * j) =
      if j ≤ d then 2 * A.coeff (2 * j + 1) else 0 := by
  have hev : Even (2 * j) := ⟨j, by ring⟩
  simp [coeff_oddPartEvenPoly, hev, show (2 * j) / 2 = j by omega]

private theorem eval_oddPartEvenPoly (A : Polynomial ℝ) (d : ℕ) (x : ℝ) :
    (oddPartEvenPoly A d).eval x =
      ∑ j ∈ Finset.range (d + 1), (oddPartEvenPoly A d).coeff (2 * j) * x ^ (2 * j) := by
  have hterm : ∀ j ∈ Finset.range (d + 1),
      (C (2 * A.coeff (2 * j + 1)) * X ^ (2 * j)).eval x =
        (oddPartEvenPoly A d).coeff (2 * j) * x ^ (2 * j) := fun j hj ↦ by
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [coeff_two_mul_oddPartEvenPoly, ite_eq_left_iff.mpr fun h ↦ absurd hjd h]; simp
  rw [oddPartEvenPoly_def, eval_finsetSum]
  exact Finset.sum_congr rfl hterm

private theorem degree_C_mul_oddPartEvenPoly_le (c : ℝ) (A : Polynomial ℝ) (d : ℕ) :
    (C c * oddPartEvenPoly A d).degree ≤ ((2 * d : ℕ) : WithBot ℕ) := by
  have hodd : (oddPartEvenPoly A d).natDegree ≤ 2 * d := by
    rw [oddPartEvenPoly_def]
    refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact (natDegree_C_mul_le _ _).trans (by simp; omega)
  exact degree_le_natDegree.trans
    (WithBot.coe_le_coe.mpr ((natDegree_C_mul_le _ _).trans hodd))

private theorem coeff_comp_neg_X (p : Polynomial ℝ) (n : ℕ) :
    (p.comp (-X)).coeff n = (-1 : ℝ) ^ n * p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp [add_comp, ihp, ihq, mul_add]
  | monomial m a =>
    simp only [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp]
    rw [show (-X : Polynomial ℝ) ^ m = C ((-1 : ℝ) ^ m) * X ^ m by
        rw [neg_eq_neg_one_mul, mul_pow, ← C_1, ← C_neg, ← C_pow],
      ← mul_assoc, ← C_mul, coeff_C_mul, coeff_C_mul, coeff_X_pow]
    split_ifs with h
    · subst h; ring
    · simp

private theorem X_mul_oddPartEvenPoly {A : Polynomial ℝ} {d : ℕ}
    (hdeg : A.natDegree ≤ 2 * d + 2) :
    X * oddPartEvenPoly A d = A - A.comp (-X) := by
  ext n
  rw [coeff_sub, coeff_comp_neg_X]
  rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
  · have hneg : (-1 : ℝ) ^ (2 * j) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    rw [hneg, one_mul, sub_self]
    rcases j with _ | j
    · simp
    · rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, coeff_X_mul, coeff_oddPartEvenPoly]
      have hnot : ¬Even (2 * j + 1) := by rintro ⟨k, hk⟩; omega
      simp [hnot]
  · have hneg : (-1 : ℝ) ^ (2 * j + 1) = -1 := by rw [pow_add, pow_mul, neg_one_sq]; ring
    rw [hneg, neg_one_mul, sub_neg_eq_add, ← two_mul, coeff_X_mul, coeff_two_mul_oddPartEvenPoly]
    split_ifs with hjd
    · rfl
    · have hcoeff0 : A.coeff (2 * j + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hcoeff0]

private theorem coeff_mul_one (P Q : Polynomial ℝ) :
    (P * Q).coeff 1 = P.coeff 0 * Q.coeff 1 + P.coeff 1 * Q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ]; simp

private theorem risingProd_diff_eq (r₁ p₁ r₂ p₂ d : ℕ) (hdeg : p₁ + p₂ ≤ 2 * d + 2) :
    risingBinomPoly r₁ p₁ * risingBinomPoly r₂ p₂ -
        (risingBinomPoly r₁ p₁).comp (-X) * (risingBinomPoly r₂ p₂).comp (-X) =
      X * (C ((((r₁ + p₁).factorial * (r₂ + p₂).factorial : ℕ) : ℝ) /
          ((r₁.factorial * r₂.factorial : ℕ) : ℝ)) *
        (C (((r₁.factorial * r₂.factorial : ℕ) : ℝ) /
          (((r₁ + p₁).factorial * (r₂ + p₂).factorial : ℕ) : ℝ)) *
        oddPartEvenPoly (risingBinomPoly r₁ p₁ * risingBinomPoly r₂ p₂) d)) := by
  have hdegA : (risingBinomPoly r₁ p₁ * risingBinomPoly r₂ p₂).natDegree ≤ 2 * d + 2 :=
    (natDegree_mul_le).trans (Nat.add_le_add (natDegree_risingBinomPoly_le _ _)
      (natDegree_risingBinomPoly_le _ _) |>.trans hdeg)
  have hne : (((r₁ + p₁).factorial * (r₂ + p₂).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
  have hne0 : ((r₁.factorial * r₂.factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
  rw [← mul_assoc (C _), ← C_mul,
    show ((((r₁ + p₁).factorial * (r₂ + p₂).factorial : ℕ) : ℝ) /
        ((r₁.factorial * r₂.factorial : ℕ) : ℝ)) *
      (((r₁.factorial * r₂.factorial : ℕ) : ℝ) /
        (((r₁ + p₁).factorial * (r₂ + p₂).factorial : ℕ) : ℝ)) = 1 by field_simp [hne, hne0],
    C_1, one_mul, X_mul_oddPartEvenPoly hdegA, mul_comp]

private theorem risingProd_coeff_zero (r₁ p₁ r₂ p₂ d : ℕ) :
    (C (((r₁.factorial * r₂.factorial : ℕ) : ℝ) /
        (((r₁ + p₁).factorial * (r₂ + p₂).factorial : ℕ) : ℝ)) *
      oddPartEvenPoly (risingBinomPoly r₁ p₁ * risingBinomPoly r₂ p₂) d).coeff 0 =
      2 * (stencilHarmonicDiff (r₁ + p₁) r₁ 0 + stencilHarmonicDiff (r₂ + p₂) r₂ 0) := by
  rw [mul_coeff_zero, coeff_C_zero, show (oddPartEvenPoly _ d).coeff 0 =
      2 * (risingBinomPoly r₁ p₁ * risingBinomPoly r₂ p₂).coeff 1 by simp [coeff_oddPartEvenPoly],
    coeff_mul_one, coeff_zero_risingBinomPoly, coeff_zero_risingBinomPoly,
    coeff_one_risingBinomPoly, coeff_one_risingBinomPoly]
  have hf : ∀ n : ℕ, (n.factorial : ℝ) ≠ 0 := fun n ↦
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  push_cast; field_simp [hf (r₁ + p₁), hf (r₂ + p₂), hf r₁, hf r₂]; ring

/-- Symmetric difference polynomial $Q_{t, m}(x) = P_{t, m}(x)^2 - P_{t, m}(-x)^2$. -/
noncomputable def symmDiffPoly (t m : ℕ) : Polynomial ℝ :=
  risingBinomPoly t m ^ 2 - (risingBinomPoly t m).comp (-X) ^ 2

/-- Definitional expansion of `symmDiffPoly`. -/
theorem symmDiffPoly_def (t m : ℕ) :
    symmDiffPoly t m = risingBinomPoly t m ^ 2 - (risingBinomPoly t m).comp (-X) ^ 2 := rfl

/-- Normalized even-power polynomial for `symmDiffPoly t m`. -/
noncomputable def symmEvenPoly (t m : ℕ) : Polynomial ℝ :=
  C (((t.factorial : ℝ) / ((t + m).factorial : ℝ)) ^ 2) *
    oddPartEvenPoly (risingBinomPoly t m ^ 2) (m - 1)

/-- Definitional expansion of `symmEvenPoly`. -/
theorem symmEvenPoly_def (t m : ℕ) :
    symmEvenPoly t m =
      C (((t.factorial : ℝ) / ((t + m).factorial : ℝ)) ^ 2) *
        oddPartEvenPoly (risingBinomPoly t m ^ 2) (m - 1) := rfl

/-- Factorization of `symmDiffPoly t m` for $m \ge 1$. -/
theorem symmDiffPoly_eq (t : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    symmDiffPoly t m =
      X * (C ((((t + m).factorial : ℝ) / (t.factorial : ℝ)) ^ 2) * symmEvenPoly t m) := by
  have h := risingProd_diff_eq t m t m (m - 1) (by omega)
  simp only [← sq] at h; push_cast at h
  rw [symmDiffPoly_def, symmEvenPoly_def, div_pow, div_pow, h]

/-- Degree bound $\deg E_{t, m} \le 2(m - 1)$. -/
theorem degree_symmEvenPoly_le (t m : ℕ) :
    (symmEvenPoly t m).degree ≤ ((2 * (m - 1) : ℕ) : WithBot ℕ) :=
  degree_C_mul_oddPartEvenPoly_le _ _ (m - 1)

/-- Constant term $4 \zeta_0^{t + m, t}$ of `symmEvenPoly t m`. -/
theorem coeff_zero_symmEvenPoly (t m : ℕ) :
    (symmEvenPoly t m).coeff 0 = 4 * stencilHarmonicDiff (t + m) t 0 := by
  have h := risingProd_coeff_zero t m t m (m - 1)
  simp only [← sq] at h; push_cast at h
  rw [symmEvenPoly_def, div_pow, h]; ring

/-- Odd-odd difference polynomial $\check{Q}_{t, m}(x)$. -/
noncomputable def checkDiffPoly (t m : ℕ) : Polynomial ℝ :=
  risingBinomPoly (t + 1) m * risingBinomPoly t m -
    (risingBinomPoly (t + 1) m).comp (-X) * (risingBinomPoly t m).comp (-X)

/-- Definitional expansion of `checkDiffPoly`. -/
theorem checkDiffPoly_def (t m : ℕ) : checkDiffPoly t m =
    risingBinomPoly (t + 1) m * risingBinomPoly t m -
      (risingBinomPoly (t + 1) m).comp (-X) * (risingBinomPoly t m).comp (-X) := rfl

/-- Normalized even-power polynomial for `checkDiffPoly t m`. -/
noncomputable def checkEvenPoly (t m : ℕ) : Polynomial ℝ :=
  C ((((t + 1).factorial * t.factorial : ℕ) : ℝ) /
      (((t + m + 1).factorial * (t + m).factorial : ℕ) : ℝ)) *
    oddPartEvenPoly (risingBinomPoly (t + 1) m * risingBinomPoly t m) (m - 1)

/-- Definitional expansion of `checkEvenPoly`. -/
theorem checkEvenPoly_def (t m : ℕ) : checkEvenPoly t m =
    C ((((t + 1).factorial * t.factorial : ℕ) : ℝ) /
        (((t + m + 1).factorial * (t + m).factorial : ℕ) : ℝ)) *
      oddPartEvenPoly (risingBinomPoly (t + 1) m * risingBinomPoly t m) (m - 1) := rfl

/-- Factorization of `checkDiffPoly t m` for $m \ge 1$. -/
theorem checkDiffPoly_eq (t : ℕ) {m : ℕ} (hm : 1 ≤ m) : checkDiffPoly t m =
    X * (C ((((t + m + 1).factorial * (t + m).factorial : ℕ) : ℝ) /
        (((t + 1).factorial * t.factorial : ℕ) : ℝ)) * checkEvenPoly t m) := by
  have h := risingProd_diff_eq (t + 1) m t m (m - 1) (by omega)
  rwa [show t + 1 + m = t + m + 1 by omega] at h

/-- Degree bound $\deg \check{E}_{t, m} \le 2(m - 1)$. -/
theorem degree_checkEvenPoly_le (t m : ℕ) : (checkEvenPoly t m).degree ≤
    ((2 * (m - 1) : ℕ) : WithBot ℕ) := degree_C_mul_oddPartEvenPoly_le _ _ (m - 1)

/-- Constant term $2(\zeta_0^{t + m + 1, t + 1} + \zeta_0^{t + m, t})$ of `checkEvenPoly t m`. -/
theorem coeff_zero_checkEvenPoly (t m : ℕ) : (checkEvenPoly t m).coeff 0 =
    2 * (stencilHarmonicDiff (t + m + 1) (t + 1) 0 + stencilHarmonicDiff (t + m) t 0) := by
  have h := risingProd_coeff_zero (t + 1) m t m (m - 1)
  rwa [show t + 1 + m = t + m + 1 by omega] at h

/-- Odd-even difference polynomial $\hat{Q}_{t, m}(x)$. -/
noncomputable def hatDiffPoly (t m : ℕ) : Polynomial ℝ :=
  risingBinomPoly t (m + 1) * risingBinomPoly t m -
    (risingBinomPoly t (m + 1)).comp (-X) * (risingBinomPoly t m).comp (-X)

/-- Definitional expansion of `hatDiffPoly`. -/
theorem hatDiffPoly_def (t m : ℕ) : hatDiffPoly t m =
    risingBinomPoly t (m + 1) * risingBinomPoly t m -
      (risingBinomPoly t (m + 1)).comp (-X) * (risingBinomPoly t m).comp (-X) := rfl

/-- Normalized even-power polynomial for `hatDiffPoly t m`. -/
noncomputable def hatEvenPoly (t m : ℕ) : Polynomial ℝ :=
  C ((((t.factorial * t.factorial : ℕ) : ℝ) /
      (((t + m + 1).factorial * (t + m).factorial : ℕ) : ℝ))) *
    oddPartEvenPoly (risingBinomPoly t (m + 1) * risingBinomPoly t m) m

/-- Definitional expansion of `hatEvenPoly`. -/
theorem hatEvenPoly_def (t m : ℕ) : hatEvenPoly t m =
    C ((((t.factorial * t.factorial : ℕ) : ℝ) /
        (((t + m + 1).factorial * (t + m).factorial : ℕ) : ℝ))) *
      oddPartEvenPoly (risingBinomPoly t (m + 1) * risingBinomPoly t m) m := rfl

/-- Factorization of `hatDiffPoly t m`. -/
theorem hatDiffPoly_eq (t m : ℕ) : hatDiffPoly t m =
    X * (C ((((t + m + 1).factorial * (t + m).factorial : ℕ) : ℝ) /
        ((t.factorial * t.factorial : ℕ) : ℝ)) * hatEvenPoly t m) :=
  risingProd_diff_eq t (m + 1) t m m (by omega)

/-- Degree bound $\deg \hat{E}_{t, m} \le 2m$. -/
theorem degree_hatEvenPoly_le (t m : ℕ) : (hatEvenPoly t m).degree ≤
    ((2 * m : ℕ) : WithBot ℕ) := degree_C_mul_oddPartEvenPoly_le _ _ m

/-- Constant term $2(\zeta_0^{t + m + 1, t} + \zeta_0^{t + m, t})$ of `hatEvenPoly t m`. -/
theorem coeff_zero_hatEvenPoly (t m : ℕ) : (hatEvenPoly t m).coeff 0 =
    2 * (stencilHarmonicDiff (t + m + 1) t 0 + stencilHarmonicDiff (t + m) t 0) :=
  risingProd_coeff_zero t (m + 1) t m m

/-- Fourth paper difference polynomial $\tilde{Q}_{t, m}(x)$. -/
noncomputable def tildeDiffPoly (t m : ℕ) : Polynomial ℝ :=
  risingBinomPoly (t + 1) (m + 1) * risingBinomPoly t m -
    (risingBinomPoly (t + 1) (m + 1)).comp (-X) * (risingBinomPoly t m).comp (-X)

/-- Definitional expansion of `tildeDiffPoly`. -/
theorem tildeDiffPoly_def (t m : ℕ) : tildeDiffPoly t m =
    risingBinomPoly (t + 1) (m + 1) * risingBinomPoly t m -
      (risingBinomPoly (t + 1) (m + 1)).comp (-X) * (risingBinomPoly t m).comp (-X) := rfl

/-- Normalized even-power polynomial for `tildeDiffPoly t m`. -/
noncomputable def tildeEvenPoly (t m : ℕ) : Polynomial ℝ :=
  C ((((t + 1).factorial * t.factorial : ℕ) : ℝ) /
      (((t + m + 2).factorial * (t + m).factorial : ℕ) : ℝ)) *
    oddPartEvenPoly (risingBinomPoly (t + 1) (m + 1) * risingBinomPoly t m) m

/-- Definitional expansion of `tildeEvenPoly`. -/
theorem tildeEvenPoly_def (t m : ℕ) : tildeEvenPoly t m =
    C ((((t + 1).factorial * t.factorial : ℕ) : ℝ) /
        (((t + m + 2).factorial * (t + m).factorial : ℕ) : ℝ)) *
      oddPartEvenPoly (risingBinomPoly (t + 1) (m + 1) * risingBinomPoly t m) m := rfl

/-- Factorization of `tildeDiffPoly t m`. -/
theorem tildeDiffPoly_eq (t m : ℕ) : tildeDiffPoly t m =
    X * (C ((((t + m + 2).factorial * (t + m).factorial : ℕ) : ℝ) /
        (((t + 1).factorial * t.factorial : ℕ) : ℝ)) * tildeEvenPoly t m) := by
  have h := risingProd_diff_eq (t + 1) (m + 1) t m m (by omega)
  rwa [show t + 1 + (m + 1) = t + m + 2 by omega] at h

/-- Degree bound $\deg \tilde{E}_{t, m} \le 2m$. -/
theorem degree_tildeEvenPoly_le (t m : ℕ) : (tildeEvenPoly t m).degree ≤
    ((2 * m : ℕ) : WithBot ℕ) := degree_C_mul_oddPartEvenPoly_le _ _ m

/-- Constant term $2(\zeta_0^{t + m + 2, t + 1} + \zeta_0^{t + m, t})$ of `tildeEvenPoly t m`. -/
theorem coeff_zero_tildeEvenPoly (t m : ℕ) : (tildeEvenPoly t m).coeff 0 =
    2 * (stencilHarmonicDiff (t + m + 2) (t + 1) 0 + stencilHarmonicDiff (t + m) t 0) := by
  have h := risingProd_coeff_zero (t + 1) (m + 1) t m m
  rwa [show t + 1 + (m + 1) = t + m + 2 by omega] at h

/-- Continuous even-$L$, odd-$R$ difference polynomial. -/
noncomputable def contEvenOddDiffPoly (t m : ℕ) : Polynomial ℝ :=
  risingBinomPoly (t + 1) m * risingBinomPoly t (m + 1) -
    (risingBinomPoly (t + 1) m).comp (-X) * (risingBinomPoly t (m + 1)).comp (-X)

/-- Definitional expansion of `contEvenOddDiffPoly`. -/
theorem contEvenOddDiffPoly_def (t m : ℕ) : contEvenOddDiffPoly t m =
    risingBinomPoly (t + 1) m * risingBinomPoly t (m + 1) -
      (risingBinomPoly (t + 1) m).comp (-X) * (risingBinomPoly t (m + 1)).comp (-X) := rfl

/-- Normalized even-power polynomial for `contEvenOddDiffPoly t m`. -/
noncomputable def contEvenOddEvenPoly (t m : ℕ) : Polynomial ℝ :=
  C ((((t + 1).factorial * t.factorial : ℕ) : ℝ) /
      (((t + m + 1).factorial * (t + m + 1).factorial : ℕ) : ℝ)) *
    oddPartEvenPoly (risingBinomPoly (t + 1) m * risingBinomPoly t (m + 1)) m

/-- Definitional expansion of `contEvenOddEvenPoly`. -/
theorem contEvenOddEvenPoly_def (t m : ℕ) : contEvenOddEvenPoly t m =
    C ((((t + 1).factorial * t.factorial : ℕ) : ℝ) /
        (((t + m + 1).factorial * (t + m + 1).factorial : ℕ) : ℝ)) *
      oddPartEvenPoly (risingBinomPoly (t + 1) m * risingBinomPoly t (m + 1)) m := rfl

/-- Factorization of `contEvenOddDiffPoly t m`. -/
theorem contEvenOddDiffPoly_eq (t m : ℕ) : contEvenOddDiffPoly t m =
    X * (C ((((t + m + 1).factorial * (t + m + 1).factorial : ℕ) : ℝ) /
        (((t + 1).factorial * t.factorial : ℕ) : ℝ)) * contEvenOddEvenPoly t m) := by
  have h := risingProd_diff_eq (t + 1) m t (m + 1) m (by omega)
  rwa [show t + 1 + m = t + m + 1 by omega] at h

/-- Degree bound $\deg E^{\mathrm{eo}}_{t, m} \le 2m$. -/
theorem degree_contEvenOddEvenPoly_le (t m : ℕ) : (contEvenOddEvenPoly t m).degree ≤
    ((2 * m : ℕ) : WithBot ℕ) := degree_C_mul_oddPartEvenPoly_le _ _ m

/-- Constant term $2(\zeta_0^{t + m + 1, t + 1} + \zeta_0^{t + m + 1, t})$ of
`contEvenOddEvenPoly t m`. -/
theorem coeff_zero_contEvenOddEvenPoly (t m : ℕ) : (contEvenOddEvenPoly t m).coeff 0 =
    2 * (stencilHarmonicDiff (t + m + 1) (t + 1) 0 + stencilHarmonicDiff (t + m + 1) t 0) := by
  have h := risingProd_coeff_zero (t + 1) m t (m + 1) m
  rwa [show t + 1 + m = t + m + 1 by omega] at h

/-! ### 5. Master Representation Theorem and Paper Stencil Specializations -/

private theorem iteratedDeriv_two_mul_cos (j : ℕ) (x : ℝ) :
    iteratedDeriv (2 * j) Real.cos x = (-1 : ℝ) ^ j * Real.cos x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_eq_iterate, show 2 * (j + 1) = 2 * j + 2 by omega,
      Function.iterate_add_apply]
    have h2 : deriv^[2] Real.cos = -Real.cos := by ext y; simp [Function.iterate_succ_apply]
    rw [h2, ← iteratedDeriv_eq_iterate, iteratedDeriv_neg, ih]; ring

private theorem iteratedDeriv_two_mul_cos_mul (a : ℝ) (j : ℕ) (θ : ℝ) :
    iteratedDeriv (2 * j) (fun t : ℝ ↦ Real.cos (a * t)) θ =
      (-1 : ℝ) ^ j * a ^ (2 * j) * Real.cos (a * θ) := by
  rw [iteratedDeriv_comp_const_mul Real.contDiff_cos a]; dsimp only
  rw [iteratedDeriv_two_mul_cos]; ring

private theorem iteratedDeriv_two_mul_symmBinomialCosSum_eq_sum (M N j : ℕ) (θ : ℝ) :
    iteratedDeriv (2 * j) (symmBinomialCosSum M N) θ =
      ∑ k ∈ Finset.Icc (-((M + M + N : ℕ) : ℤ)) ((M + M + N : ℕ) : ℤ),
        (-1 : ℝ) ^ j * (k : ℝ) ^ (2 * j) *
          (intChoose M (N - k) : ℝ) * (intChoose M (N + k) : ℝ) * Real.cos (k * θ) := by
  let B : ℤ := ((M + M + N : ℕ) : ℤ)
  have hfun : symmBinomialCosSum M N = fun t : ℝ ↦
      ∑ k ∈ Finset.Icc (-B) B,
        (intChoose M (N - k) : ℝ) * (intChoose M (N + k) : ℝ) * Real.cos (k * t) := by
    ext t
    have h1 : symmBinomialCosSum M N t = binomialCosSum M M N t := rfl
    rw [h1, binomialCosSum_eq_sum_Icc M M N t (B := B) (by simp [B, Int.natAbs_natCast])]
  rw [hfun, iteratedDeriv_fun_sum (fun k _ ↦ by fun_prop)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_two_mul_cos_mul]; ring

private theorem eval_risingBinomPoly_natCast (r p k : ℕ) :
    (risingBinomPoly r p).eval (k : ℝ) =
      ((r + p + k).factorial : ℝ) / ((r + k).factorial : ℝ) := by
  induction p with
  | zero =>
    simp [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) : ((r + k).factorial : ℝ) ≠ 0)]
  | succ p ih =>
    rw [risingBinomPoly_succ, eval_mul, ih]; simp only [eval_add, eval_X, eval_C]
    have hfac : ((r + (p + 1) + k).factorial : ℝ) =
        ((r + p + k).factorial : ℝ) * ((r + p + 1 + k : ℕ) : ℝ) := by
      rw [show r + (p + 1) + k = (r + p + k) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    rw [hfac, show (k : ℝ) + ((r + p + 1 : ℕ) : ℝ) = ((r + p + 1 + k : ℕ) : ℝ) by
      push_cast; ring, div_mul_eq_mul_div]

private theorem eval_risingBinomPoly_neg_natCast_of_le (r p : ℕ) {k : ℕ} (hkr : k ≤ r) :
    (risingBinomPoly r p).eval (-(k : ℝ)) =
      ((r + p - k).factorial : ℝ) / ((r - k).factorial : ℝ) := by
  induction p with
  | zero => simp [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) :
      ((r - k).factorial : ℝ) ≠ 0)]
  | succ p ih =>
    rw [risingBinomPoly_succ, eval_mul, ih]; simp only [eval_add, eval_X, eval_C]
    have hfac : ((r + (p + 1) - k).factorial : ℝ) =
        ((r + p - k).factorial : ℝ) * (((r + p - k) + 1 : ℕ) : ℝ) := by
      rw [show r + (p + 1) - k = (r + p - k) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hsub : -(k : ℝ) + ((r + p + 1 : ℕ) : ℝ) = (((r + p - k) + 1 : ℕ) : ℝ) := by
      have hcast : (((r + p - k) + 1 : ℕ) : ℝ) = ((r + p + 1 : ℕ) : ℝ) - (k : ℝ) := by
        rw [show (r + p - k) + 1 = (r + p + 1) - k by omega, Nat.cast_sub (by omega)]
      linarith
    rw [hsub, hfac, div_mul_eq_mul_div]

private theorem eval_risingBinomPoly_neg_natCast_of_gt (r p : ℕ) {k : ℕ}
    (hrk : r < k) (hkp : k ≤ r + p) : (risingBinomPoly r p).eval (-(k : ℝ)) = 0 := by
  rw [eval_risingBinomPoly]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : k - r - 1 < p)) ?_
  have hcast : ((r + (k - r - 1) + 1 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast (by omega)
  rw [hcast, neg_add_cancel]

private theorem choose_prod_div_choose_sq (l l' : ℕ) {k : ℕ} (hkl : k ≤ l) (hkl' : k ≤ l') :
    (((l + l').choose (l' + k) : ℝ) * ((l + l').choose (l' - k) : ℝ)) /
        ((l + l').choose l' : ℝ) ^ 2 * (((l.factorial * l'.factorial : ℕ) : ℝ)⁻¹) =
      ((l.factorial * l'.factorial : ℕ) : ℝ) / (((l + k).factorial * (l - k).factorial *
        (l' + k).factorial * (l' - k).factorial : ℕ) : ℝ) := by
  rw [Nat.choose_eq_factorial_div_factorial (by omega),
    Nat.choose_eq_factorial_div_factorial (by omega),
    Nat.choose_eq_factorial_div_factorial (by omega), show l + l' - (l' + k) = l - k by omega,
    show l + l' - (l' - k) = l + k by omega, show l + l' - l' = l by omega]
  have hd1 : ((l' + k).factorial * (l - k).factorial) ∣ (l + l').factorial :=
    (show (l' + k) + (l - k) = l + l' by omega) ▸ Nat.factorial_mul_factorial_dvd_factorial_add _ _
  have hd2 : ((l' - k).factorial * (l + k).factorial) ∣ (l + l').factorial :=
    (show (l' - k) + (l + k) = l + l' by omega) ▸ Nat.factorial_mul_factorial_dvd_factorial_add _ _
  have hd0 : (l'.factorial * l.factorial) ∣ (l + l').factorial :=
    (show l' + l = l + l' by omega) ▸ Nat.factorial_mul_factorial_dvd_factorial_add _ _
  have hne : ∀ n : ℕ, (n.factorial : ℝ) ≠ 0 := fun n ↦
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [Nat.cast_div hd1 (by positivity), Nat.cast_div hd2 (by positivity),
    Nat.cast_div hd0 (by positivity)]; push_cast
  field_simp [hne (l + l'), hne l, hne l', hne (l + k), hne (l - k), hne (l' + k), hne (l' - k)]

private theorem stencilBinomRatio_natCast {m n : ℕ} (k : ℕ) (hkn : k ≤ n) :
    stencilBinomRatio m n (k : ℤ) = ((m.factorial * n.factorial : ℕ) : ℝ) /
        (((m + k).factorial * (n - k).factorial : ℕ) : ℝ) := by
  rw [stencilBinomRatio_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h),
    show (m : ℤ) + (k : ℤ) = ((m + k : ℕ) : ℤ) by omega, Int.toNat_natCast,
    show (n : ℤ) - (k : ℤ) = ((n - k : ℕ) : ℤ) by omega, Int.toNat_natCast]

private theorem stencilBinomRatio_neg_natCast {m n : ℕ} (k : ℕ) (hkm : k ≤ m) :
    stencilBinomRatio m n (-(k : ℤ)) = ((m.factorial * n.factorial : ℕ) : ℝ) /
        (((m - k).factorial * (n + k).factorial : ℕ) : ℝ) := by
  rw [stencilBinomRatio_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h),
    show (m : ℤ) + -(k : ℤ) = ((m - k : ℕ) : ℤ) by omega, Int.toNat_natCast,
    show (n : ℤ) - -(k : ℤ) = ((n + k : ℕ) : ℤ) by omega, Int.toNat_natCast]

private theorem sum_Icc_even_cos_fold (M N : ℕ) (g : ℝ → ℝ) (hg : ∀ x : ℝ, g (-x) = g x) (θ : ℝ) :
    (∑ k ∈ Finset.Icc (-((M + M + N : ℕ) : ℤ)) ((M + M + N : ℕ) : ℤ),
      g (k : ℝ) * (intChoose M (N - k) : ℝ) * (intChoose M (N + k) : ℝ) * Real.cos (k * θ)) =
    g 0 * ((M.choose N : ℝ) ^ 2) +
      ∑ k ∈ Finset.Icc 1 N,
        2 * g (k : ℝ) * (M.choose (N + k) : ℝ) * (M.choose (N - k) : ℝ) * Real.cos (k * θ) := by
  let B : ℤ := ((M + M + N : ℕ) : ℤ)
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-B) B := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.add_sum_erase (Finset.Icc (-B) B) _ h0_mem]
  have h0 : g ((0 : ℤ) : ℝ) * (intChoose M (N - (0 : ℤ)) : ℝ) * (intChoose M (N + (0 : ℤ)) : ℝ) *
      Real.cos (((0 : ℤ) : ℝ) * θ) = g 0 * ((M.choose N : ℝ) ^ 2) := by
    rw [Int.cast_zero, sub_zero, add_zero, zero_mul, Real.cos_zero, mul_one,
      intChoose_natCast, sq, mul_assoc]
  have herase : (Finset.Icc (-B) B).erase 0 = Finset.Icc (-B) (-1) ∪ Finset.Icc 1 B := by
    ext k; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc (-B) (-1)) (Finset.Icc 1 B) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
  have hneg : (∑ k ∈ Finset.Icc (-B) (-1),
      g (k : ℝ) * (intChoose M (N - k) : ℝ) * (intChoose M (N + k) : ℝ) * Real.cos (k * θ)) =
      ∑ k ∈ Finset.Icc 1 B,
        g (k : ℝ) * (intChoose M (N + k) : ℝ) * (intChoose M (N - k) : ℝ) * Real.cos (k * θ) :=
    Finset.sum_bij (fun k _ ↦ -k) (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
      (fun _ _ _ _ h ↦ by omega) (fun k hk ↦ ⟨-k, by rw [Finset.mem_Icc] at hk ⊢; omega, by omega⟩)
      (fun k _ ↦ by rw [Int.cast_neg, hg (k : ℝ), show N - -k = N + k by ring,
        show N + -k = N - k by ring, show (-(k : ℝ)) * θ = -(k * θ) by ring, Real.cos_neg])
  have hpos : (∑ k ∈ Finset.Icc 1 B,
      g (k : ℝ) * (intChoose M (N - k) : ℝ) * (intChoose M (N + k) : ℝ) * Real.cos (k * θ)) =
      ∑ k ∈ Finset.Icc 1 B,
        g (k : ℝ) * (intChoose M (N + k) : ℝ) * (intChoose M (N - k) : ℝ) * Real.cos (k * θ) :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  have h1 : (∑ k ∈ Finset.Icc 1 B, 2 * g (k : ℝ) * (intChoose M (N + k) : ℝ) *
      (intChoose M (N - k) : ℝ) * Real.cos (k * θ)) = ∑ k ∈ Finset.Icc 1 (N : ℤ),
      2 * g (k : ℝ) * (intChoose M (N + k) : ℝ) * (intChoose M (N - k) : ℝ) *
        Real.cos (k * θ) := by
    symm; refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (by omega)) fun k hk hm ↦ ?_
    rw [Finset.mem_Icc] at hk hm; simp [intChoose_of_neg M (by omega : (N : ℤ) - k < 0)]
  have htrunc : (∑ k ∈ Finset.Icc 1 (N : ℤ), 2 * g (k : ℝ) * (intChoose M (N + k) : ℝ) *
      (intChoose M (N - k) : ℝ) * Real.cos (k * θ)) = ∑ k ∈ Finset.Icc 1 N,
      2 * g (k : ℝ) * (M.choose (N + k) : ℝ) * (M.choose (N - k) : ℝ) * Real.cos (k * θ) :=
    Finset.sum_bij (fun k _ ↦ k.toNat) (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
      (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun k hk ↦ ⟨(k : ℤ), by rw [Finset.mem_Icc] at hk ⊢; omega, by omega⟩)
      (fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k)
        simp only [Int.toNat_natCast, Int.cast_natCast]
        rw [show (N : ℤ) + (m : ℤ) = ((N + m : ℕ) : ℤ) by omega,
          show (N : ℤ) - (m : ℤ) = ((N - m : ℕ) : ℤ) by omega,
          intChoose_natCast, intChoose_natCast])
  rw [h0, herase, Finset.sum_union hdisj, hneg, hpos, ← Finset.sum_add_distrib]
  have h2 : (∑ x ∈ Finset.Icc 1 B, (g (x : ℝ) * (intChoose M (N + x) : ℝ) *
      (intChoose M (N - x) : ℝ) * Real.cos (x * θ) + g (x : ℝ) * (intChoose M (N + x) : ℝ) *
      (intChoose M (N - x) : ℝ) * Real.cos (x * θ))) = ∑ k ∈ Finset.Icc 1 B,
      2 * g (k : ℝ) * (intChoose M (N + k) : ℝ) * (intChoose M (N - k) : ℝ) * Real.cos (k * θ) :=
    Finset.sum_congr rfl fun x _ ↦ by ring
  rw [h2, h1, htrunc]

private theorem stencil_coeff_match (l r l' r' : ℕ) (hrl : r ≤ l) (hrl' : r' ≤ l')
    (hr'r : r' ≤ r) {k : ℕ} (hk1 : 1 ≤ k) (hkl' : k ≤ l') (hkl : k ≤ l) :
    let A : Polynomial ℝ := risingBinomPoly r (l - r) * risingBinomPoly r' (l' - r')
    let scale : ℝ :=
      (((r.factorial * r'.factorial : ℕ) : ℝ) / ((l.factorial * l'.factorial : ℕ) : ℝ))
    (((l + l').choose l' : ℝ) ^ 2)⁻¹ *
        ((2 / (k : ℝ)) * scale * (A.eval (k : ℝ) - A.eval (-(k : ℝ))) *
          ((l + l').choose (l' + k) : ℝ) * ((l + l').choose (l' - k) : ℝ)) =
      if k ≤ r' then hvNodeWeight l r l' r' (k : ℤ) + hvNodeWeight l r l' r' (-(k : ℤ))
      else hvNodeWeight l r l' r' (-(k : ℤ)) := by
  intro A scale
  have hk_pos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hne : ∀ n : ℕ, (n.factorial : ℝ) ≠ 0 := fun n ↦
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  let w : ℝ := (((l + l').choose l' : ℝ) ^ 2)⁻¹ * ((2 / (k : ℝ)) * scale *
    ((l + l').choose (l' + k) : ℝ) * ((l + l').choose (l' - k) : ℝ))
  have hw_eq : w = (2 / (k : ℝ)) * ((r.factorial * r'.factorial : ℕ) : ℝ) *
      (((l.factorial * l'.factorial : ℕ) : ℝ) / (((l + k).factorial * (l - k).factorial *
        (l' + k).factorial * (l' - k).factorial : ℕ) : ℝ)) := by
    rw [← choose_prod_div_choose_sq l l' hkl hkl']; dsimp only [w, scale]; ring
  have hAk : A.eval (k : ℝ) = (((l + k).factorial * (l' + k).factorial : ℕ) : ℝ) /
      (((r + k).factorial * (r' + k).factorial : ℕ) : ℝ) := by
    simp only [A, eval_mul, eval_risingBinomPoly_natCast,
      Nat.add_sub_cancel' hrl, Nat.add_sub_cancel' hrl']; push_cast; ring
  have hpos_piece : w * A.eval (k : ℝ) =
      (2 / (k : ℝ)) * stencilBinomRatio l r (-(k : ℤ)) * stencilBinomRatio l' r' (-(k : ℤ)) := by
    rw [hw_eq, hAk, stencilBinomRatio_neg_natCast k hkl, stencilBinomRatio_neg_natCast k hkl']
    push_cast; field_simp [hk_pos, hne (l + k), hne (l' + k), hne (r + k), hne (r' + k),
      hne (l - k), hne (l' - k)]
  have hneg_w : hvNodeWeight l r l' r' (-(k : ℤ)) =
      (2 / (k : ℝ)) * stencilBinomRatio l r (-(k : ℤ)) * stencilBinomRatio l' r' (-(k : ℤ)) := by
    rw [hvNodeWeight_ne (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)]; push_cast; ring
  have hmain : (((l + l').choose l' : ℝ) ^ 2)⁻¹ * ((2 / (k : ℝ)) * scale *
      (A.eval (k : ℝ) - A.eval (-(k : ℝ))) * ((l + l').choose (l' + k) : ℝ) *
      ((l + l').choose (l' - k) : ℝ)) = w * A.eval (k : ℝ) - w * A.eval (-(k : ℝ)) := by
    dsimp only [w]; ring
  rw [hmain]; split_ifs with hkr'
  · have hkr : k ≤ r := by omega
    have hAneg : A.eval (-(k : ℝ)) = (((l - k).factorial * (l' - k).factorial : ℕ) : ℝ) /
        (((r - k).factorial * (r' - k).factorial : ℕ) : ℝ) := by
      simp only [A, eval_mul, eval_risingBinomPoly_neg_natCast_of_le r (l - r) hkr,
        eval_risingBinomPoly_neg_natCast_of_le r' (l' - r') hkr',
        Nat.add_sub_cancel' hrl, Nat.add_sub_cancel' hrl']; push_cast; ring
    have hneg_piece : w * A.eval (-(k : ℝ)) =
        (2 / (k : ℝ)) * stencilBinomRatio l r (k : ℤ) * stencilBinomRatio l' r' (k : ℤ) := by
      rw [hw_eq, hAneg, stencilBinomRatio_natCast k hkr, stencilBinomRatio_natCast k hkr']
      push_cast; field_simp [hk_pos, hne (l + k), hne (l' + k), hne (r - k), hne (r' - k),
        hne (l - k), hne (l' - k)]
    have hpos_w : hvNodeWeight l r l' r' (k : ℤ) =
        -(2 / (k : ℝ)) * stencilBinomRatio l r (k : ℤ) * stencilBinomRatio l' r' (k : ℤ) :=
      hvNodeWeight_ne (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
    rw [hpos_piece, hneg_piece, hpos_w, hneg_w]; ring
  · have hAneg0 : A.eval (-(k : ℝ)) = 0 := by
      simp only [A, eval_mul]
      rw [eval_risingBinomPoly_neg_natCast_of_gt r' (l' - r') (by omega) (by omega), mul_zero]
    rw [hAneg0, mul_zero, sub_zero, hpos_piece, hneg_w]

/-- Unified master representation theorem for
$(\mathrm{hvSymbolH}\,l\,r\,l'\,r'\,\theta).\mathrm{re}$ on any stencil $(l, r, l', r')$
satisfying $r \le l$, $r' \le l'$, $l' \le l$, and $r' \le r$. -/
theorem re_hvSymbolH_eq_evenPoly_iteratedDeriv {l r l' r' d : ℕ}
    (hrl : r ≤ l) (hrl' : r' ≤ l') (hl'l : l' ≤ l) (hr'r : r' ≤ r)
    (hdeg : (l - r) + (l' - r') ≤ 2 * d + 2) (θ : ℝ) :
    (hvSymbolH l r l' r' θ).re =
      (((l + l').choose l' : ℝ) ^ 2)⁻¹ *
        ∑ j ∈ Finset.range (d + 1),
          (-1 : ℝ) ^ j *
            ((C ((((r.factorial * r'.factorial : ℕ) : ℝ) /
                ((l.factorial * l'.factorial : ℕ) : ℝ))) *
              oddPartEvenPoly (risingBinomPoly r (l - r) * risingBinomPoly r' (l' - r')) d).coeff
              (2 * j)) *
            iteratedDeriv (2 * j) (symmBinomialCosSum (l + l') l') θ := by
  let A : Polynomial ℝ := risingBinomPoly r (l - r) * risingBinomPoly r' (l' - r')
  let scale : ℝ :=
    (((r.factorial * r'.factorial : ℕ) : ℝ) / ((l.factorial * l'.factorial : ℕ) : ℝ))
  let E : Polynomial ℝ := C scale * oddPartEvenPoly A d
  change (hvSymbolH l r l' r' θ).re = (((l + l').choose l' : ℝ) ^ 2)⁻¹ *
    ∑ j ∈ Finset.range (d + 1), (-1 : ℝ) ^ j * E.coeff (2 * j) *
      iteratedDeriv (2 * j) (symmBinomialCosSum (l + l') l') θ
  have hE_eval : ∀ x : ℝ, E.eval x = ∑ j ∈ Finset.range (d + 1), E.coeff (2 * j) * x ^ (2 * j) :=
    fun x ↦ by
      rw [eval_mul, eval_C, eval_oddPartEvenPoly, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [E, coeff_C_mul, coeff_two_mul_oddPartEvenPoly,
        Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), mul_assoc]
  have hE_neg : ∀ x : ℝ, E.eval (-x) = E.eval x := fun x ↦ by
    rw [hE_eval, hE_eval]; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_mul, neg_sq, ← pow_mul]
  have hX_mul : X * E = C scale * (A - A.comp (-X)) := by
    have hdegA : A.natDegree ≤ 2 * d + 2 := (natDegree_mul_le).trans
      (Nat.add_le_add (natDegree_risingBinomPoly_le _ _)
        (natDegree_risingBinomPoly_le _ _) |>.trans hdeg)
    rw [show E = C scale * oddPartEvenPoly A d from rfl, mul_left_comm,
      X_mul_oddPartEvenPoly hdegA]
  have hxE_eval : ∀ x : ℝ, x * E.eval x = scale * (A.eval x - A.eval (-x)) := fun x ↦ by
    simpa [eval_mul, eval_sub, eval_X, eval_C, eval_comp, eval_neg] using
      congrArg (fun p : Polynomial ℝ ↦ p.eval x) hX_mul
  let M : ℕ := l + l'
  let N : ℕ := l'
  have hsum_swap : (∑ j ∈ Finset.range (d + 1), (-1 : ℝ) ^ j * E.coeff (2 * j) *
        iteratedDeriv (2 * j) (symmBinomialCosSum M N) θ) =
      ∑ k ∈ Finset.Icc (-((M + M + N : ℕ) : ℤ)) ((M + M + N : ℕ) : ℤ),
        E.eval (k : ℝ) * (intChoose M (N - k) : ℝ) * (intChoose M (N + k) : ℝ) *
          Real.cos (k * θ) := by
    simp_rw [iteratedDeriv_two_mul_symmBinomialCosSum_eq_sum M N _ θ, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hE_eval (k : ℝ), Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hneg1 : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    linear_combination (E.coeff (2 * j) * (k : ℝ) ^ (2 * j) * (intChoose M (N - k) : ℝ) *
      (intChoose M (N + k) : ℝ) * Real.cos (k * θ)) * hneg1
  rw [hsum_swap, sum_Icc_even_cos_fold M N E.eval hE_neg θ, mul_add,
    hvSymbolH_re_eq_cos_sum hrl' θ]
  have hM_ne : (M.choose N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hk0 : (((M.choose N : ℝ) ^ 2)⁻¹) * (E.eval 0 * ((M.choose N : ℝ) ^ 2)) =
      hvNodeWeight l r l' r' 0 := by
    have hrc := risingProd_coeff_zero r (l - r) r' (l' - r') d
    rw [Nat.add_sub_cancel' hrl, Nat.add_sub_cancel' hrl'] at hrc
    rw [← coeff_zero_eq_eval_zero E, hrc, hvNodeWeight_zero]; field_simp [hM_ne]
  have hk_term : ∀ k ∈ Finset.Icc 1 N, (((M.choose N : ℝ) ^ 2)⁻¹) *
      (2 * E.eval (k : ℝ) * (M.choose (N + k) : ℝ) * (M.choose (N - k) : ℝ) * Real.cos (k * θ)) =
      (if k ≤ r' then
        (hvNodeWeight l r l' r' (k : ℤ) + hvNodeWeight l r l' r' (-(k : ℤ))) * Real.cos (k * θ)
      else hvNodeWeight l r l' r' (-(k : ℤ)) * Real.cos (k * θ)) := by
    intro k hk; rw [Finset.mem_Icc] at hk
    have hk_pos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hEk : 2 * E.eval (k : ℝ) =
        (2 / (k : ℝ)) * scale * (A.eval (k : ℝ) - A.eval (-(k : ℝ))) := by
      have h1 := hxE_eval (k : ℝ); field_simp [hk_pos] at h1 ⊢; linarith
    have hm := stencil_coeff_match l r l' r' hrl hrl' hr'r hk.1 hk.2 (by omega)
    dsimp only [A, scale] at hm
    have hmul : (((M.choose N : ℝ) ^ 2)⁻¹) * (2 * E.eval (k : ℝ) * (M.choose (N + k) : ℝ) *
        (M.choose (N - k) : ℝ) * Real.cos (k * θ)) = ((((l + l').choose l' : ℝ) ^ 2)⁻¹) *
        ((2 / (k : ℝ)) * scale * (A.eval (k : ℝ) - A.eval (-(k : ℝ))) *
          ((l + l').choose (l' + k) : ℝ) * ((l + l').choose (l' - k) : ℝ)) *
        Real.cos (k * θ) := by rw [hEk]; dsimp only [M, N]; ring
    rw [hmul, hm]; split_ifs <;> ring
  have hIcc_N : Finset.Icc 1 N = Finset.Icc 1 r' ∪ Finset.Icc (r' + 1) N := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj_N : Disjoint (Finset.Icc 1 r') (Finset.Icc (r' + 1) N) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hk0, Finset.mul_sum, Finset.sum_congr rfl hk_term, hIcc_N, Finset.sum_union hdisj_N]
  have h1 : (∑ k ∈ Finset.Icc 1 r', (if k ≤ r' then
      (hvNodeWeight l r l' r' (k : ℤ) + hvNodeWeight l r l' r' (-(k : ℤ))) * Real.cos (k * θ)
      else hvNodeWeight l r l' r' (-(k : ℤ)) * Real.cos (k * θ))) = ∑ k ∈ Finset.Icc 1 r',
      (hvNodeWeight l r l' r' (k : ℤ) + hvNodeWeight l r l' r' (-(k : ℤ))) *
        Real.cos ((k : ℝ) * θ) :=
    Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_Icc.mp hk).2]
  have h2 : (∑ k ∈ Finset.Icc (r' + 1) N, (if k ≤ r' then
      (hvNodeWeight l r l' r' (k : ℤ) + hvNodeWeight l r l' r' (-(k : ℤ))) * Real.cos (k * θ)
      else hvNodeWeight l r l' r' (-(k : ℤ)) * Real.cos (k * θ))) = ∑ k ∈ Finset.Icc (r' + 1) l',
      hvNodeWeight l r l' r' (-(k : ℤ)) * Real.cos ((k : ℝ) * θ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hnot : ¬(k ≤ r') := by have := (Finset.mem_Icc.mp hk).1; omega
    simp [hnot]
  rw [h1, h2]; ring

/-- Representation of $\mathrm{Re}\,H(\theta)$ for symmetric even stencils
$(l, r, l', r') = (t + m, t, t + m, t)$ ($m \ge 1$). -/
theorem re_hvSymbolH_even_even (t : ℕ) {m : ℕ} (hm : 1 ≤ m) (θ : ℝ) :
    (hvSymbolH (t + m) t (t + m) t θ).re =
      (((2 * t + 2 * m).choose (t + m) : ℝ) ^ 2)⁻¹ * ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j *
        (symmEvenPoly t m).coeff (2 * j) *
        iteratedDeriv (2 * j) (symmBinomialCosSum (2 * t + 2 * m) (t + m)) θ := by
  have h := re_hvSymbolH_eq_evenPoly_iteratedDeriv (l := t + m) (r := t) (l' := t + m) (r' := t)
    (d := m - 1) (by omega) (by omega) (by omega) (by omega) (by omega) θ
  rw [show (t + m) + (t + m) = 2 * t + 2 * m by omega,
    show m - 1 + 1 = m by omega, show t + m - t = m by omega] at h
  rw [h]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [symmEvenPoly_def, show (((t.factorial * t.factorial : ℕ) : ℝ) /
      (((t + m).factorial * (t + m).factorial : ℕ) : ℝ)) =
      ((t.factorial : ℝ) / ((t + m).factorial : ℝ)) ^ 2 by push_cast; ring, ← sq]

/-- Representation of $\mathrm{Re}\,H(\theta)$ for odd-odd stencils
$(l, r, l', r') = (t + m + 1, t + 1, t + m, t)$ ($m \ge 1$). -/
theorem re_hvSymbolH_odd_odd (t : ℕ) {m : ℕ} (hm : 1 ≤ m) (θ : ℝ) :
    (hvSymbolH (t + m + 1) (t + 1) (t + m) t θ).re =
      (((2 * t + 2 * m + 1).choose (t + m) : ℝ) ^ 2)⁻¹ * ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j *
        (checkEvenPoly t m).coeff (2 * j) *
        iteratedDeriv (2 * j) (symmBinomialCosSum (2 * t + 2 * m + 1) (t + m)) θ := by
  have h := re_hvSymbolH_eq_evenPoly_iteratedDeriv (l := t + m + 1) (r := t + 1) (l' := t + m)
    (r' := t) (d := m - 1) (by omega) (by omega) (by omega) (by omega) (by omega) θ
  rwa [show (t + m + 1) + (t + m) = 2 * t + 2 * m + 1 by omega, show m - 1 + 1 = m by omega,
    show t + m + 1 - (t + 1) = m by omega, show t + m - t = m by omega] at h

/-- Representation of $\mathrm{Re}\,H(\theta)$ for odd-even stencils
$(l, r, l', r') = (t + m + 1, t, t + m, t)$ ($m \ge 0$). -/
theorem re_hvSymbolH_odd_even (t m : ℕ) (θ : ℝ) :
    (hvSymbolH (t + m + 1) t (t + m) t θ).re =
      (((2 * t + 2 * m + 1).choose (t + m) : ℝ) ^ 2)⁻¹ * ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j *
        (hatEvenPoly t m).coeff (2 * j) *
        iteratedDeriv (2 * j) (symmBinomialCosSum (2 * t + 2 * m + 1) (t + m)) θ := by
  have h := re_hvSymbolH_eq_evenPoly_iteratedDeriv (l := t + m + 1) (r := t) (l' := t + m)
    (r' := t) (d := m) (by omega) (by omega) (by omega) (by omega) (by omega) θ
  rwa [show (t + m + 1) + (t + m) = 2 * t + 2 * m + 1 by omega,
    show t + m + 1 - t = m + 1 by omega, show t + m - t = m by omega] at h

/-- Paper formula for $\mathrm{Re}\,H(\theta)$ on the fourth stencil
$(l, r, l', r') = (t + m + 2, t + 1, t + m, t)$ ($m \ge 0$). -/
theorem re_hvSymbolH_paper_tilde (t m : ℕ) (θ : ℝ) :
    (hvSymbolH (t + m + 2) (t + 1) (t + m) t θ).re =
      (((2 * t + 2 * m + 2).choose (t + m) : ℝ) ^ 2)⁻¹ * ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j *
        (tildeEvenPoly t m).coeff (2 * j) *
        iteratedDeriv (2 * j) (symmBinomialCosSum (2 * t + 2 * m + 2) (t + m)) θ := by
  have h := re_hvSymbolH_eq_evenPoly_iteratedDeriv (l := t + m + 2) (r := t + 1) (l' := t + m)
    (r' := t) (d := m) (by omega) (by omega) (by omega) (by omega) (by omega) θ
  rwa [show (t + m + 2) + (t + m) = 2 * t + 2 * m + 2 by omega,
    show t + m + 2 - (t + 1) = m + 1 by omega, show t + m - t = m by omega] at h

/-- Repaired representation of $\mathrm{Re}\,H(\theta)$ on the continuous even-$L$, odd-$R$
stencil $(l, r, l', r') = (t + m + 1, t + 1, t + m + 1, t)$ ($m \ge 0$). -/
theorem re_hvSymbolH_even_odd (t m : ℕ) (θ : ℝ) :
    (hvSymbolH (t + m + 1) (t + 1) (t + m + 1) t θ).re =
      (((2 * t + 2 * m + 2).choose (t + m + 1) : ℝ) ^ 2)⁻¹ * ∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ j * (contEvenOddEvenPoly t m).coeff (2 * j) *
          iteratedDeriv (2 * j) (symmBinomialCosSum (2 * t + 2 * m + 2) (t + m + 1)) θ := by
  have h := re_hvSymbolH_eq_evenPoly_iteratedDeriv (l := t + m + 1) (r := t + 1) (l' := t + m + 1)
    (r' := t) (d := m) (by omega) (by omega) (by omega) (by omega) (by omega) θ
  rwa [show (t + m + 1) + (t + m + 1) = 2 * t + 2 * m + 2 by omega,
    show t + m + 1 - (t + 1) = m by omega, show t + m + 1 - t = m + 1 by omega] at h

/-- Closed-form formula for $\mathrm{Re}\,H(\theta)$ when $m = 1$ on the symmetric stencil
$(l, r, l', r') = (t + 1, t, t + 1, t)$. -/
theorem re_hvSymbolH_m_one (t : ℕ) (θ : ℝ) :
    (hvSymbolH (t + 1) t (t + 1) t θ).re =
      4 * stencilHarmonicDiff (t + 1) t 0 / (((2 * t + 2).choose (t + 1) : ℝ) ^ 2) *
        symmBinomialCosSum (2 * t + 2) (t + 1) θ := by
  have h := re_hvSymbolH_even_even t (m := 1) le_rfl θ
  simp only [Finset.range_one, Finset.sum_singleton, mul_zero, pow_zero, one_mul,
    iteratedDeriv_zero, coeff_zero_symmEvenPoly, show 2 * t + 2 * 1 = 2 * t + 2 by omega] at h
  rw [h]; ring

/-- Nonnegativity of $\mathrm{Re}\,H(\theta)$ on the symmetric stencil $(t + 1, t, t + 1, t)$
for all $t \in \mathbb{N}$ and $\theta \in \mathbb{R}$. -/
theorem re_hvSymbolH_m_one_nonneg (t : ℕ) (θ : ℝ) :
    0 ≤ (hvSymbolH (t + 1) t (t + 1) t θ).re := by
  rw [re_hvSymbolH_m_one]
  have hharm : 0 ≤ stencilHarmonicDiff (t + 1) t 0 := by
    rw [stencilHarmonicDiff_zero_eq_sub, harmonic_succ]; push_cast
    have hsub : (harmonic t : ℝ) + ((t : ℝ) + 1)⁻¹ - (harmonic t : ℝ) = ((t : ℝ) + 1)⁻¹ := by ring
    rw [hsub]; positivity
  exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hharm) (sq_nonneg _))
    (symmBinomialCosSum_nonneg (2 * t + 2) (t + 1) θ)

end Papers.arxiv_2505_05792
