module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken Nagai, "Beyond the Euler--Mascheroni
   Constant: A Family of Functionals", arXiv:2509.22289 (v1), https://arxiv.org/abs/2509.22289.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.Analysis.SpecialFunctions.TangentSeries
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Regularized Functionals Generalizing the Euler--Mascheroni Constant: Definitions & Asymptotics

This module defines the family of regularized functionals $g_n(x)$ for $n \ge 1$ and
$x \in (0, 1)$ via the Beta-weighted even-zeta power series
$$g_n(x) = n! \sum_{m=1}^{\infty} \frac{(2m)!}{m (2m + n)!} \mathrm{Re}\zeta(2m)\,x^{2m},$$
together with its termwise derivative series and the unflipped integral expression appearing in
the source preprint, and proves convergence, positivity, small-$x$ $O(x^2)$ normalization, and
large-$n$ $O(1/n)$ decay.

## Main declarations

* `Papers.arxiv_2509_22289.g`, `g_def`: Beta-weighted even-zeta power series $g_n(x)$.
* `Papers.arxiv_2509_22289.gDeriv`, `gDeriv_def`: termwise $x$-derivative series of $g_n(x)$.
* `Papers.arxiv_2509_22289.gPaperIntegral`, `gPaperIntegral_def`: unflipped integral formula
  from Proposition 1 of `arXiv:2509.22289v1`.
* `Papers.arxiv_2509_22289.summable_g_term`, `summable_gDeriv_term`: absolute convergence for
  $|x| < 1$.
* `Papers.arxiv_2509_22289.g_isBigO_sq_nhdsGT_zero`: small-$x$ normalization
  $g_n(x) = O(x^2)$ as $x \to 0^+$.
* `Papers.arxiv_2509_22289.g_isBigO_inv_sq_atTop`, `g_isBigO_inv_atTop`: large-$n$ decay
  $g_n(x) = O(1/n^2)$ and $g_n(x) = O(1/n)$ as $n \to \infty$ for fixed $x \in (0, 1)$.

## Source correspondence

* `backup00_beyond_gamma_v1.0.tex` (`arXiv:2509.22289v1`):
  - Section 1 & Section 3 (defining series of $g_n(x)$): `g`, `g_def`.
  - Proposition 1 (unflipped integral expression): `gPaperIntegral`, `gPaperIntegral_def`.
  - Corollary 1 (small-$x$ normalization): `g_isBigO_sq_nhdsGT_zero`.
  - Corollary 2 (large-$n$ decay): `g_isBigO_inv_sq_atTop`, `g_isBigO_inv_atTop`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Asymptotics Nat Topology

namespace Papers.arxiv_2509_22289

/-! ### Definitions -/

/-- The regularized functional $g_n(x)$ defined for $n \ge 1$ and $|x| < 1$ by the Beta-weighted
even-zeta power series
$$g_n(x) = n! \sum_{m=1}^{\infty} \frac{(2m)!}{m (2m + n)!} \mathrm{Re}\zeta(2m)\,x^{2m}.$$ -/
noncomputable def g (n : ℕ) (x : ℝ) : ℝ :=
  (n.factorial : ℝ) * ∑' k : ℕ,
    (((2 * (k + 1)).factorial : ℝ) /
      (((k + 1 : ℝ) * ((2 * (k + 1) + n).factorial : ℝ)))) *
      (riemannZeta ((2 * (k + 1) : ℕ) : ℝ)).re * x ^ (2 * (k + 1))

/-- Definitional unfolding of `g`. -/
theorem g_def (n : ℕ) (x : ℝ) :
    g n x = (n.factorial : ℝ) * ∑' k : ℕ,
      (((2 * (k + 1)).factorial : ℝ) /
        (((k + 1 : ℝ) * ((2 * (k + 1) + n).factorial : ℝ)))) *
        (riemannZeta ((2 * (k + 1) : ℕ) : ℝ)).re * x ^ (2 * (k + 1)) :=
  rfl

/-- The termwise $x$-derivative series of $g_n(x)$ for $n \ge 1$ and $|x| < 1$:
$$g_n'(x) = 2 n! \sum_{m=1}^{\infty} \frac{(2m)!}{(2m + n)!}
\mathrm{Re}\zeta(2m)\,x^{2m-1}.$$ -/
noncomputable def gDeriv (n : ℕ) (x : ℝ) : ℝ :=
  2 * (n.factorial : ℝ) * ∑' k : ℕ,
    (((2 * (k + 1)).factorial : ℝ) / ((2 * (k + 1) + n).factorial : ℝ)) *
      (riemannZeta ((2 * (k + 1) : ℕ) : ℝ)).re * x ^ (2 * k + 1)

/-- Definitional unfolding of `gDeriv`. -/
theorem gDeriv_def (n : ℕ) (x : ℝ) :
    gDeriv n x = 2 * (n.factorial : ℝ) * ∑' k : ℕ,
      (((2 * (k + 1)).factorial : ℝ) / ((2 * (k + 1) + n).factorial : ℝ)) *
        (riemannZeta ((2 * (k + 1) : ℕ) : ℝ)).re * x ^ (2 * k + 1) :=
  rfl

/-- The unflipped integral expression written in Proposition 1 of `arXiv:2509.22289v1`:
$$H_n - \log(2\pi x) - n \int_0^1 (1 - u)^{n-1} \log(2\sin(\pi x u))\,du.$$ -/
noncomputable def gPaperIntegral (n : ℕ) (x : ℝ) : ℝ :=
  (harmonic n : ℝ) - Real.log (2 * Real.pi * x) -
    (n : ℝ) * ∫ u in (0 : ℝ)..1,
      (1 - u) ^ (n - 1) * Real.log (2 * Real.sin (Real.pi * x * u))

/-- Definitional unfolding of `gPaperIntegral`. -/
theorem gPaperIntegral_def (n : ℕ) (x : ℝ) :
    gPaperIntegral n x = (harmonic n : ℝ) - Real.log (2 * Real.pi * x) -
      (n : ℝ) * ∫ u in (0 : ℝ)..1,
        (1 - u) ^ (n - 1) * Real.log (2 * Real.sin (Real.pi * x * u)) :=
  rfl

/-! ### Factorial ratio bounds and series convergence -/

private lemma factorial_mul_two_mul_le_add_factorial (m n : ℕ) (hm : 2 ≤ m) :
    n.factorial * m.factorial * ((n + 1) * (n + 2)) ≤ 2 * (m + n).factorial := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
  induction r with
  | zero =>
    simp only [Nat.zero_add, Nat.factorial_two, Nat.add_comm 2 n]
    have hstep : (n + 2).factorial = (n + 2) * ((n + 1) * n.factorial) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
    rw [hstep]
    ring_nf
    exact le_rfl
  | succ r ih =>
    have hih := ih (by omega)
    have h1 : r + 3 + n = (r + 2 + n) + 1 := by omega
    have h2 : r + 3 = (r + 2) + 1 := by omega
    rw [h1, h2, Nat.factorial_succ (r + 2 + n), Nat.factorial_succ (r + 2)]
    calc n.factorial * ((r + 3) * (r + 2).factorial) * ((n + 1) * (n + 2))
        = (r + 3) * (n.factorial * (r + 2).factorial * ((n + 1) * (n + 2))) := by ring
      _ ≤ (r + 3) * (2 * (r + 2 + n).factorial) := Nat.mul_le_mul_left _ hih
      _ ≤ (r + 2 + n + 1) * (2 * (r + 2 + n).factorial) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * ((r + 2 + n + 1) * (r + 2 + n).factorial) := by ring

private lemma riemannZeta_two_mul_add_one_nonneg (k : ℕ) :
    0 ≤ (riemannZeta ((2 * (k + 1) : ℕ) : ℝ)).re := by
  have h1 : (1 : ℝ) < ((2 * (k + 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 < 2 * (k + 1))
  exact (Real.riemannZeta_re_pos_of_one_lt h1).le

private lemma riemannZeta_two_mul_add_one_le (k : ℕ) :
    (riemannZeta ((2 * (k + 1) : ℕ) : ℝ)).re ≤ Real.pi ^ 2 / 6 :=
  Real.riemannZeta_two_mul_nat_le_two (by omega)

/-- The series defining `g n x` is summable for all `n` and `|x| < 1`. -/
theorem summable_g_term (n : ℕ) {x : ℝ} (hx : |x| < 1) :
    Summable fun k : ℕ ↦
      (((2 * (k + 1)).factorial : ℝ) /
        (((k + 1 : ℝ) * ((2 * (k + 1) + n).factorial : ℝ)))) *
        (riemannZeta ((2 * (k + 1) : ℕ) : ℝ)).re * x ^ (2 * (k + 1)) := by
  have hgeom : Summable fun k : ℕ ↦ (Real.pi ^ 2 / 6) * (x ^ 2) ^ (k + 1) := by
    refine ((summable_geometric_of_lt_one (sq_nonneg x) ?_).comp_injective
      (add_left_injective 1)).mul_left _
    rwa [sq_lt_one_iff_abs_lt_one]
  refine hgeom.of_norm_bounded fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
    abs_of_nonneg (by positivity), abs_of_nonneg (riemannZeta_two_mul_add_one_nonneg k)]
  have hfac : (((2 * (k + 1)).factorial : ℝ) /
      (((k + 1 : ℝ) * ((2 * (k + 1) + n).factorial : ℝ)))) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hle1 : ((2 * (k + 1)).factorial : ℝ) ≤ ((2 * (k + 1) + n).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_add_right _ _)
    have hle2 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith [show (0 : ℝ) < ((2 * (k + 1) + n).factorial : ℝ) by positivity]
  have hpow : |x| ^ (2 * (k + 1)) = (x ^ 2) ^ (k + 1) := by
    rw [pow_mul, sq_abs]
  rw [hpow]
  have hz_le : (riemannZeta ((2 * (k + 1) : ℕ) : ℝ)).re ≤ Real.pi ^ 2 / 6 :=
    riemannZeta_two_mul_add_one_le k
  have hz_nn : 0 ≤ (riemannZeta ((2 * (k + 1) : ℕ) : ℝ)).re :=
    riemannZeta_two_mul_add_one_nonneg k
  have h1 : (((2 * (k + 1)).factorial : ℝ) /
      (((k + 1 : ℝ) * ((2 * (k + 1) + n).factorial : ℝ)))) *
      (riemannZeta ((2 * (k + 1) : ℕ) : ℝ)).re ≤ Real.pi ^ 2 / 6 := by
    simpa only [one_mul] using mul_le_mul hfac hz_le hz_nn zero_le_one
  exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (sq_nonneg x) _)

/-- The series defining `gDeriv n x` is summable for all `n` and `|x| < 1`. -/
theorem summable_gDeriv_term (n : ℕ) {x : ℝ} (hx : |x| < 1) :
    Summable fun k : ℕ ↦
      (((2 * (k + 1)).factorial : ℝ) / ((2 * (k + 1) + n).factorial : ℝ)) *
        (riemannZeta ((2 * (k + 1) : ℕ) : ℝ)).re * x ^ (2 * k + 1) := by
  have hgeom : Summable fun k : ℕ ↦ (Real.pi ^ 2 / 6) * (|x| ^ 2) ^ k * |x| := by
    refine ((summable_geometric_of_lt_one (sq_nonneg |x|) ?_).mul_left _).mul_right _
    rwa [sq_abs, sq_lt_one_iff_abs_lt_one]
  refine hgeom.of_norm_bounded fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
    abs_of_nonneg (by positivity), abs_of_nonneg (riemannZeta_two_mul_add_one_nonneg k)]
  have hfac : (((2 * (k + 1)).factorial : ℝ) / ((2 * (k + 1) + n).factorial : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.factorial_le (Nat.le_add_right _ _)
  have hpow : |x| ^ (2 * k + 1) = (|x| ^ 2) ^ k * |x| := by
    rw [pow_succ, pow_mul]
  rw [hpow]
  have hz_le : (riemannZeta ((2 * (k + 1) : ℕ) : ℝ)).re ≤ Real.pi ^ 2 / 6 :=
    riemannZeta_two_mul_add_one_le k
  have hz_nn : 0 ≤ (riemannZeta ((2 * (k + 1) : ℕ) : ℝ)).re :=
    riemannZeta_two_mul_add_one_nonneg k
  have h1 : (((2 * (k + 1)).factorial : ℝ) / ((2 * (k + 1) + n).factorial : ℝ)) *
      (riemannZeta ((2 * (k + 1) : ℕ) : ℝ)).re ≤ Real.pi ^ 2 / 6 := by
    simpa only [one_mul] using mul_le_mul hfac hz_le hz_nn zero_le_one
  rw [mul_assoc (Real.pi ^ 2 / 6)]
  exact mul_le_mul_of_nonneg_right h1 (mul_nonneg (pow_nonneg (sq_nonneg |x|) k) (abs_nonneg x))

/-! ### Basic values, positivity, and asymptotic decay -/

/-- At `x = 0`, `g n 0 = 0` for every `n`. -/
@[simp]
theorem g_zero (n : ℕ) : g n 0 = 0 := by
  simp [g_def]

/-- `g n` is an even function of `x`. -/
theorem g_neg (n : ℕ) (x : ℝ) : g n (-x) = g n x := by
  simp only [g_def, pow_mul, neg_sq]

/-- For every `x`, `g n x` is nonnegative. -/
theorem g_nonneg (n : ℕ) (x : ℝ) : 0 ≤ g n x := by
  rw [g_def]
  refine mul_nonneg (by positivity) (tsum_nonneg fun k ↦ ?_)
  have hpow : 0 ≤ x ^ (2 * (k + 1)) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg x) _
  exact mul_nonneg (mul_nonneg (by positivity) (riemannZeta_two_mul_add_one_nonneg k)) hpow

/-- For `0 < x < 1`, `g n x` is strictly positive. -/
theorem g_pos (n : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 < g n x := by
  have hx : |x| < 1 := abs_lt.mpr ⟨by linarith, hx1⟩
  rw [g_def]
  refine mul_pos (by positivity) ?_
  have hpos0 : 0 < (((2 * (0 + 1)).factorial : ℝ) /
      ((((0 : ℕ) + 1 : ℝ) * ((2 * (0 + 1) + n).factorial : ℝ)))) *
      (riemannZeta ((2 * (0 + 1) : ℕ) : ℝ)).re * x ^ (2 * (0 + 1)) := by
    have hz : 0 < (riemannZeta ((2 * (0 + 1) : ℕ) : ℝ)).re :=
      Real.riemannZeta_re_pos_of_one_lt (by norm_num)
    positivity
  exact (summable_g_term n hx).tsum_pos (fun k ↦ by
    have hpow : 0 ≤ x ^ (2 * (k + 1)) := by
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg x) _
    exact mul_nonneg (mul_nonneg (by positivity) (riemannZeta_two_mul_add_one_nonneg k)) hpow)
    0 hpos0

/-- Quantitative upper bound `g n x ≤ (2 / ((n + 1) * (n + 2))) * ∑' k, ζ(2k+2) x^(2k+2)` for
`|x| < 1`. -/
theorem g_le_two_div_mul_tsum (n : ℕ) {x : ℝ} (hx : |x| < 1) :
    g n x ≤ (2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
      ∑' k : ℕ, (riemannZeta ((2 * (k + 1) : ℕ) : ℝ)).re * x ^ (2 * (k + 1)) := by
  have hsum_zeta : Summable fun k : ℕ ↦
      (riemannZeta ((2 * (k + 1) : ℕ) : ℝ)).re * x ^ (2 * (k + 1)) := by
    have hgeom : Summable fun k : ℕ ↦ (Real.pi ^ 2 / 6) * (x ^ 2) ^ (k + 1) := by
      refine ((summable_geometric_of_lt_one (sq_nonneg x) ?_).comp_injective
        (add_left_injective 1)).mul_left _
      rwa [sq_lt_one_iff_abs_lt_one]
    refine hgeom.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [pow_mul]
      exact mul_nonneg (riemannZeta_two_mul_add_one_nonneg k) (pow_nonneg (sq_nonneg x) _)
    · rw [pow_mul]
      exact mul_le_mul_of_nonneg_right
        (riemannZeta_two_mul_add_one_le k) (pow_nonneg (sq_nonneg x) _)
  rw [g_def, ← tsum_mul_left, ← tsum_mul_left]
  refine ((summable_g_term n hx).mul_left _).tsum_le_tsum (fun k ↦ ?_) (hsum_zeta.mul_left _)
  have hpow : 0 ≤ x ^ (2 * (k + 1)) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg x) _
  have hnat : (n.factorial : ℝ) * (((2 * (k + 1)).factorial : ℝ) /
      ((2 * (k + 1) + n).factorial : ℝ)) ≤ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast factorial_mul_two_mul_le_add_factorial (2 * (k + 1)) n (by omega)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hcoef : (n.factorial : ℝ) * (((2 * (k + 1)).factorial : ℝ) /
      (((k + 1 : ℝ) * ((2 * (k + 1) + n).factorial : ℝ)))) ≤
      2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    calc (n.factorial : ℝ) * (((2 * (k + 1)).factorial : ℝ) /
          (((k + 1 : ℝ) * ((2 * (k + 1) + n).factorial : ℝ))))
        ≤ (n.factorial : ℝ) * (((2 * (k + 1)).factorial : ℝ) /
            ((2 * (k + 1) + n).factorial : ℝ)) := by
          gcongr
          exact le_mul_of_one_le_left (by positivity) hk1
      _ ≤ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := hnat
  calc (n.factorial : ℝ) * ((((2 * (k + 1)).factorial : ℝ) /
          (((k + 1 : ℝ) * ((2 * (k + 1) + n).factorial : ℝ)))) *
          (riemannZeta ((2 * (k + 1) : ℕ) : ℝ)).re * x ^ (2 * (k + 1)))
      = ((n.factorial : ℝ) * (((2 * (k + 1)).factorial : ℝ) /
          (((k + 1 : ℝ) * ((2 * (k + 1) + n).factorial : ℝ))))) *
          ((riemannZeta ((2 * (k + 1) : ℕ) : ℝ)).re * x ^ (2 * (k + 1))) := by ring
    _ ≤ (2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
          ((riemannZeta ((2 * (k + 1) : ℕ) : ℝ)).re * x ^ (2 * (k + 1))) := by
        gcongr
        exact mul_nonneg (riemannZeta_two_mul_add_one_nonneg k) hpow

/-- Small-$x$ normalization (Corollary 1 of `arXiv:2509.22289v1`): for every $n \ge 1$
(in fact every $n \in \mathbb{N}$), $g_n(x) = O(x^2)$ as $x \to 0^+$. -/
theorem g_isBigO_sq_nhdsGT_zero (n : ℕ) :
    g n =O[𝓝[>] (0 : ℝ)] fun x : ℝ ↦ x ^ 2 := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨Real.pi ^ 2 / 3, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
  have hx1 : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hgeom : Summable fun k : ℕ ↦ (x ^ 2) ^ k :=
    summable_geometric_of_lt_one (sq_nonneg x) (by nlinarith [hx.1, hx.2])
  have htsum : (∑' k : ℕ, (riemannZeta ((2 * (k + 1) : ℕ) : ℝ)).re * x ^ (2 * (k + 1))) ≤
      (Real.pi ^ 2 / 6) * (x ^ 2 * (1 - x ^ 2)⁻¹) := by
    have hrew : (fun k : ℕ ↦ (Real.pi ^ 2 / 6) * x ^ 2 * (x ^ 2) ^ k) =
        fun k : ℕ ↦ (Real.pi ^ 2 / 6) * (x ^ 2) ^ (k + 1) := by
      ext k; rw [pow_succ]; ring
    have hsum_r : Summable fun k : ℕ ↦ (Real.pi ^ 2 / 6) * (x ^ 2) ^ (k + 1) := by
      rw [← hrew]; exact hgeom.mul_left _
    have hsum_l : Summable fun k : ℕ ↦
        (riemannZeta ((2 * (k + 1) : ℕ) : ℝ)).re * x ^ (2 * (k + 1)) := by
      refine hsum_r.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
      · rw [pow_mul]
        exact mul_nonneg (riemannZeta_two_mul_add_one_nonneg k) (pow_nonneg (sq_nonneg x) _)
      · rw [pow_mul]
        exact mul_le_mul_of_nonneg_right
          (riemannZeta_two_mul_add_one_le k) (pow_nonneg (sq_nonneg x) _)
    calc (∑' k : ℕ, (riemannZeta ((2 * (k + 1) : ℕ) : ℝ)).re * x ^ (2 * (k + 1)))
        ≤ ∑' k : ℕ, (Real.pi ^ 2 / 6) * (x ^ 2) ^ (k + 1) := by
          refine hsum_l.tsum_le_tsum (fun k ↦ ?_) hsum_r
          rw [pow_mul]
          exact mul_le_mul_of_nonneg_right
            (riemannZeta_two_mul_add_one_le k) (pow_nonneg (sq_nonneg x) _)
      _ = ∑' k : ℕ, (Real.pi ^ 2 / 6) * x ^ 2 * (x ^ 2) ^ k := by rw [hrew]
      _ = (Real.pi ^ 2 / 6) * x ^ 2 * (1 - x ^ 2)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg x) (by nlinarith [hx.1, hx.2])]
      _ = (Real.pi ^ 2 / 6) * (x ^ 2 * (1 - x ^ 2)⁻¹) := by ring
  have hfac_le : (2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hinv_le : (1 - x ^ 2)⁻¹ ≤ 2 := by
    have hxsq : x ^ 2 ≤ 1 / 4 := by nlinarith [hx.1, hx.2]
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  rw [Real.norm_of_nonneg (g_nonneg n x), Real.norm_of_nonneg (sq_nonneg x)]
  calc g n x
      ≤ (2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
          ∑' k : ℕ, (riemannZeta ((2 * (k + 1) : ℕ) : ℝ)).re * x ^ (2 * (k + 1)) :=
        g_le_two_div_mul_tsum n hx1
    _ ≤ 1 * ((Real.pi ^ 2 / 6) * (x ^ 2 * (1 - x ^ 2)⁻¹)) := by
        gcongr
        exact tsum_nonneg fun k ↦ by
          rw [pow_mul]
          exact mul_nonneg (riemannZeta_two_mul_add_one_nonneg k) (pow_nonneg (sq_nonneg x) _)
    _ ≤ 1 * ((Real.pi ^ 2 / 6) * (x ^ 2 * 2)) := by gcongr
    _ = (Real.pi ^ 2 / 3) * x ^ 2 := by ring

/-- Refined large-$n$ decay: for fixed `|x| < 1`, `g n x = O(1 / n^2)` as `n → ∞`. -/
theorem g_isBigO_inv_sq_atTop {x : ℝ} (hx : |x| < 1) :
    (fun n : ℕ ↦ g n x) =O[atTop] fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  let C : ℝ := 2 * ∑' k : ℕ, (riemannZeta ((2 * (k + 1) : ℕ) : ℝ)).re * x ^ (2 * (k + 1))
  have hC : 0 ≤ C := by
    dsimp [C]
    refine mul_nonneg (by norm_num) (tsum_nonneg fun k ↦ ?_)
    rw [pow_mul]
    exact mul_nonneg (riemannZeta_two_mul_add_one_nonneg k) (pow_nonneg (sq_nonneg x) _)
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [Real.norm_of_nonneg (g_nonneg n x), Real.norm_of_nonneg (by positivity)]
  have hden : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2) := by nlinarith
  calc g n x
      ≤ (2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) *
          ∑' k : ℕ, (riemannZeta ((2 * (k + 1) : ℕ) : ℝ)).re * x ^ (2 * (k + 1)) :=
        g_le_two_div_mul_tsum n hx
    _ = (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * C := by dsimp [C]; ring
    _ ≤ (1 / ((n : ℝ) ^ 2)) * C := by gcongr
    _ = C * (1 / ((n : ℝ) ^ 2)) := by ring

/-- Large-$n$ decay (Corollary 2 of `arXiv:2509.22289v1`): for fixed $x \in (0, 1)$,
$g_n(x) = O(1/n)$ as $n \to \infty$. -/
theorem g_isBigO_inv_atTop {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (fun n : ℕ ↦ g n x) =O[atTop] fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) := by
  have hx : |x| < 1 := abs_lt.mpr ⟨by linarith, hx1⟩
  refine (g_isBigO_inv_sq_atTop hx).trans ?_
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)

end Papers.arxiv_2509_22289
