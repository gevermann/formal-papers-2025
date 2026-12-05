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

public import PaperLib.Combinatorics.Enumerative.AlternatingHarmonic
public import PaperLib.NumericalAnalysis.FiniteDifference.HermiteInterpolation
public import PaperLib.NumericalAnalysis.FiniteDifference.HybridVariable
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conservative Hermite WENO Baseline Weights and Upwind Trace Analysis

This module formalizes the linear baseline weights, harmonic-moment orthogonality, Fourier trace
symbol simplification, and Nyquist-frequency trace negativity on `(t + 3, t)` from Section 4
(`sec:hermite`) of Xianyi Zeng, *"On the Stability Barrier of Hermite Type Discretizations of
Advection Equations"* (`arXiv:2505.05792`, `arXiv:2505.05792v1`):

1. **Conservative HWENO baseline weights `hwenoWeight`** (`section_hermite.tex`, line 120):
   $c_k^{l,r} = \binom{2l + 2r}{l + r}^{-1} \binom{l + r}{l + k}^2$ for $-l \le k \le r$,
   nonnegativity, strict positivity on $[-l, r]$, partition of unity `sum_hwenoWeight_eq_one`, and
   harmonic-moment orthogonality `sum_hwenoWeight_mul_stencilHarmonicDiff_eq_zero`
   (`section_hermite.tex`, lines 158--162).
2. **Conservative HWENO trace symbol `hwenoTraceSymbol`** (`eq:hermite_trace`,
   `eq:hermite_weno_trace`): simplification `hwenoTraceSymbol_eq`.
3. **Nyquist evaluation and negativity on `(t + 3, t)`** (`thm:hermite_weno_instab` proof,
   `section_hermite.tex`, lines 164--193):
   `sum_alternating_hwenoWeight_mul_harmonic_upwind`,
   `sum_alternating_hwenoWeight_upwind_eq_zero`, `hvSymbolH_upwind_pi_re`, and
   `hwenoTraceSymbol_re_pi_neg`.

## Source correspondence

- `section_hermite.tex` (Section 4, lines 120--123, 140--193, Theorem 4.1):
  `hwenoWeight`, `sum_hwenoWeight_eq_one`, `sum_hwenoWeight_mul_stencilHarmonicDiff_eq_zero`,
  `hwenoTraceSymbol`, `hwenoTraceSymbol_eq`, `hvSymbolH_upwind_pi_re`, `hwenoTraceSymbol_re_pi_neg`.

## Formalization notes

* `section_hermite.tex`, lines 122, 168--169, 178: prints $\binom{2l+2r}{l+r}^{-2}$ instead of
  $\binom{2l+2r}{l+r}^{-1}$ in the closed form of $c_k$ (since Chu--Vandermonde gives
  $\sum_\nu \binom{l+r}{l+\nu}\binom{l+r}{r-\nu} = \binom{2l+2r}{l+r}$) and factor $4$
  instead of $2$ in $\mathrm{Re}\,\sum c_k \zeta_k e^{ik\pi}$; see
  `hwenoWeight_printed_exponent_ne_one` in `HermiteWeno.lean`.
-/

@[expose] public section

open Combinatorics NumericalAnalysis Polynomial
open scoped Polynomial

namespace Papers.arxiv_2505_05792

/-! ### 1. Conservative HWENO Baseline Weights -/

section HWENOWeights

/-- Conservative HWENO linear baseline weight
`c_k^{l,r} = ((l + r).choose (l + k)) ^ 2 / ((2 * l + 2 * r).choose (l + r))`
for `-l ≤ k ≤ r`, and `0` outside `[-l, r]`. -/
noncomputable def hwenoWeight (l r : ℕ) (k : ℤ) : ℝ :=
  if -(l : ℤ) ≤ k ∧ k ≤ (r : ℤ) then
    ((Nat.choose (l + r) (l + k).toNat : ℝ) ^ 2) /
      ((Nat.choose (2 * l + 2 * r) (l + r) : ℝ))
  else 0

/-- Definitional unfolding of `hwenoWeight`. -/
theorem hwenoWeight_def (l r : ℕ) (k : ℤ) :
    hwenoWeight l r k =
      if -(l : ℤ) ≤ k ∧ k ≤ (r : ℤ) then
        ((Nat.choose (l + r) (l + k).toNat : ℝ) ^ 2) /
          ((Nat.choose (2 * l + 2 * r) (l + r) : ℝ))
      else 0 := rfl

theorem hwenoWeight_nonneg (l r : ℕ) (k : ℤ) : 0 ≤ hwenoWeight l r k := by
  rw [hwenoWeight_def]
  split_ifs
  · positivity
  · exact le_rfl

theorem hwenoWeight_pos {l r : ℕ} {k : ℤ} (hl : -(l : ℤ) ≤ k) (hr : k ≤ (r : ℤ)) :
    0 < hwenoWeight l r k := by
  rw [hwenoWeight_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hl, hr⟩ h)]
  have h1 : 0 < Nat.choose (l + r) (l + k).toNat := Nat.choose_pos (by omega)
  have h2 : 0 < Nat.choose (2 * l + 2 * r) (l + r) := Nat.choose_pos (by omega)
  positivity

private theorem sum_choose_sq (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (m.choose j) ^ 2 = (2 * m).choose m := by
  have hpoly : ((X + 1 : Polynomial ℝ) ^ m * (X + 1 : Polynomial ℝ) ^ m).coeff m =
      ((X + 1 : Polynomial ℝ) ^ (2 * m)).coeff m := by
    rw [← pow_add, show m + m = 2 * m by omega]
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hpoly
  simp only [coeff_X_add_one_pow] at hpoly
  have hsymm :
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * (m.choose (m - j) : ℝ) =
      ∑ j ∈ Finset.range (m + 1), ((m.choose j : ℝ) ^ 2) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), sq]
  rw [hsymm] at hpoly
  exact_mod_cast hpoly

/-- Normalization identity for conservative HWENO baseline weights:
`∑ k ∈ Icc (-l) r, hwenoWeight l r k = 1`. -/
theorem sum_hwenoWeight_eq_one (l r : ℕ) :
    ∑ k ∈ Finset.Icc (-(l : ℤ)) r, hwenoWeight l r k = 1 := by
  have hbij :
      ∑ k ∈ Finset.Icc (-(l : ℤ)) r, hwenoWeight l r k =
      ∑ j ∈ Finset.range (l + r + 1),
        ((Nat.choose (l + r) j : ℝ) ^ 2) / ((Nat.choose (2 * l + 2 * r) (l + r) : ℝ)) := by
    refine Finset.sum_bij (fun k _ ↦ (l + k).toNat)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
      (fun k₁ hk₁ k₂ hk₂ hEq ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun j hj ↦ by
        rw [Finset.mem_range] at hj
        exact ⟨(j : ℤ) - (l : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun k hk ↦ by
        have hk' := Finset.mem_Icc.mp hk
        rw [hwenoWeight_def, ite_eq_left_iff.mpr (fun h ↦ absurd hk' h)])
  rw [hbij, ← Finset.sum_div]
  have hsq := sum_choose_sq (l + r)
  have hsum : ∑ j ∈ Finset.range (l + r + 1), ((Nat.choose (l + r) j : ℝ) ^ 2) =
      ((Nat.choose (2 * l + 2 * r) (l + r) : ℝ)) := by
    rw [show 2 * l + 2 * r = 2 * (l + r) by omega]
    exact_mod_cast hsq
  have hden_ne : ((Nat.choose (2 * l + 2 * r) (l + r) : ℝ)) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : l + r ≤ 2 * l + 2 * r)).ne'
  rw [hsum, div_self hden_ne]

/-- Orthogonality of conservative HWENO weights with stencil harmonic differences:
`∑ k ∈ Icc (-l) r, hwenoWeight l r k * stencilHarmonicDiff l r k = 0`. -/
theorem sum_hwenoWeight_mul_stencilHarmonicDiff_eq_zero (l r : ℕ) :
    ∑ k ∈ Finset.Icc (-(l : ℤ)) r, hwenoWeight l r k * stencilHarmonicDiff l r k = 0 := by
  set m : ℕ := l + r
  have hbij :
      ∑ k ∈ Finset.Icc (-(l : ℤ)) r, hwenoWeight l r k * stencilHarmonicDiff l r k =
      (1 / ((Nat.choose (2 * m) m : ℝ))) *
        ∑ j ∈ Finset.range (m + 1),
          ((Nat.choose m j : ℝ) ^ 2) * ((harmonic j : ℝ) - (harmonic (m - j) : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ (l + k).toNat)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
      (fun k₁ hk₁ k₂ hk₂ hEq ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun j hj ↦ by
        rw [Finset.mem_range] at hj
        exact ⟨(j : ℤ) - (l : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun k hk ↦ by
        have hk' := Finset.mem_Icc.mp hk
        rw [hwenoWeight_def, ite_eq_left_iff.mpr (fun h ↦ absurd hk' h),
          stencilHarmonicDiff_def, ite_eq_left_iff.mpr (fun h ↦ absurd hk' h)]
        have hsub_eq : (r - k).toNat = m - (l + k).toNat := by omega
        rw [hsub_eq, show 2 * l + 2 * r = 2 * m by omega]
        ring)
  have hrefl :
      ∑ j ∈ Finset.range (m + 1),
        ((Nat.choose m j : ℝ) ^ 2) * ((harmonic j : ℝ) - (harmonic (m - j) : ℝ)) = 0 := by
    have hsplit :
        ∑ j ∈ Finset.range (m + 1),
          ((Nat.choose m j : ℝ) ^ 2) * ((harmonic j : ℝ) - (harmonic (m - j) : ℝ)) =
        (∑ j ∈ Finset.range (m + 1), ((Nat.choose m j : ℝ) ^ 2) * (harmonic j : ℝ)) -
        (∑ j ∈ Finset.range (m + 1), ((Nat.choose m j : ℝ) ^ 2) * (harmonic (m - j) : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hsymm :
        ∑ j ∈ Finset.range (m + 1), ((Nat.choose m j : ℝ) ^ 2) * (harmonic (m - j) : ℝ) =
        ∑ j ∈ Finset.range (m + 1),
          ((Nat.choose m (m - j) : ℝ) ^ 2) * (harmonic (m - j) : ℝ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    have hreflect := Finset.sum_range_reflect
      (fun j ↦ ((Nat.choose m j : ℝ) ^ 2) * (harmonic j : ℝ)) (m + 1)
    simp only [Nat.succ_sub_succ_eq_sub, tsub_zero] at hreflect
    rw [hsplit, hsymm, hreflect, sub_self]
  rw [hbij, hrefl, mul_zero]

end HWENOWeights

/-! ### 2. Conservative HWENO Trace Symbol -/

section TraceSymbol

/-- Semi-discretized conservative HWENO trace symbol
`H̃(θ) = ∑_{k=-l}^r 2 c_k ζ_k^{l,r} (e^{i k θ} - 1) +
        ∑_{k=-l}^r (β_k - c_k b_0) (e^{i k θ} - 1)`,
where `b_0 = (hvSymbolH l r l r 0).re = ∑_{k=-l}^r β_k`. -/
noncomputable def hwenoTraceSymbol (l r : ℕ) (θ : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
    (2 * hwenoWeight l r k * stencilHarmonicDiff l r k : ℂ) *
      (Complex.exp (Complex.I * (k : ℂ) * θ) - 1) +
  ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
    ((hvNodeWeight l r l r k - hwenoWeight l r k * (hvSymbolH l r l r 0).re) : ℂ) *
      (Complex.exp (Complex.I * (k : ℂ) * θ) - 1)

/-- Definitional unfolding of `hwenoTraceSymbol`. -/
theorem hwenoTraceSymbol_def (l r : ℕ) (θ : ℝ) :
    hwenoTraceSymbol l r θ =
      ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
        (2 * hwenoWeight l r k * stencilHarmonicDiff l r k : ℂ) *
          (Complex.exp (Complex.I * (k : ℂ) * θ) - 1) +
      ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
        ((hvNodeWeight l r l r k - hwenoWeight l r k * (hvSymbolH l r l r 0).re) : ℂ) *
          (Complex.exp (Complex.I * (k : ℂ) * θ) - 1) := rfl

/-- Simplified trace symbol identity:
`H̃(θ) = 2 ∑_{k=-l}^r c_k ζ_k^{l,r} e^{i k θ} + H_{l,r}(θ) - b_0 ∑_{k=-l}^r c_k e^{i k θ}`. -/
theorem hwenoTraceSymbol_eq (l r : ℕ) (θ : ℝ) :
    hwenoTraceSymbol l r θ =
      2 * ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
        (hwenoWeight l r k * stencilHarmonicDiff l r k : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * θ) +
      hvSymbolH l r l r θ -
      hvSymbolH l r l r 0 * ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
        (hwenoWeight l r k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * θ) := by
  have hb0_eq : ((hvSymbolH l r l r 0).re : ℂ) = hvSymbolH l r l r 0 := by
    rw [hvSymbolH_zero, ← Complex.ofReal_sum, Complex.ofReal_re]
  have hsum_c : (∑ k ∈ Finset.Icc (-(l : ℤ)) r, (hwenoWeight l r k : ℂ)) = 1 := by
    exact_mod_cast sum_hwenoWeight_eq_one l r
  have hsum_cz :
      (∑ k ∈ Finset.Icc (-(l : ℤ)) r,
        (hwenoWeight l r k * stencilHarmonicDiff l r k : ℂ)) = 0 := by
    exact_mod_cast sum_hwenoWeight_mul_stencilHarmonicDiff_eq_zero l r
  rw [hwenoTraceSymbol_def, hb0_eq]
  conv_lhs => rw [hvSymbolH_def]
  have hpart1 :
      ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
        (2 * (hwenoWeight l r k : ℂ) * (stencilHarmonicDiff l r k : ℂ)) *
          (Complex.exp (Complex.I * (k : ℂ) * θ) - 1) =
      2 * ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
        (hwenoWeight l r k * stencilHarmonicDiff l r k : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * θ) := by
    have hexpand : ∀ k ∈ Finset.Icc (-(l : ℤ)) r,
        (2 * (hwenoWeight l r k : ℂ) * (stencilHarmonicDiff l r k : ℂ)) *
          (Complex.exp (Complex.I * (k : ℂ) * θ) - 1) =
        2 * ((hwenoWeight l r k * stencilHarmonicDiff l r k : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * θ)) -
        2 * (hwenoWeight l r k * stencilHarmonicDiff l r k : ℂ) := by
      intro k _; ring
    rw [Finset.sum_congr rfl hexpand, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hsum_cz, mul_zero, sub_zero]
  have hpart2 :
      ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
        ((hvNodeWeight l r l r k : ℂ) - (hwenoWeight l r k : ℂ) * hvSymbolH l r l r 0) *
          (Complex.exp (Complex.I * (k : ℂ) * θ) - 1) =
      (∑ k ∈ Finset.Icc (-(l : ℤ)) r,
        (hvNodeWeight l r l r k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * θ)) -
      hvSymbolH l r l r 0 * ∑ k ∈ Finset.Icc (-(l : ℤ)) r,
        (hwenoWeight l r k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * θ) := by
    have hexpand : ∀ k ∈ Finset.Icc (-(l : ℤ)) r,
        ((hvNodeWeight l r l r k : ℂ) - (hwenoWeight l r k : ℂ) * hvSymbolH l r l r 0) *
          (Complex.exp (Complex.I * (k : ℂ) * θ) - 1) =
        (hvNodeWeight l r l r k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * θ) -
        (hvNodeWeight l r l r k : ℂ) -
        hvSymbolH l r l r 0 *
          ((hwenoWeight l r k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * θ)) +
        hvSymbolH l r l r 0 * (hwenoWeight l r k : ℂ) := by
      intro k _; ring
    rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_c, mul_one,
      ← hvSymbolH_zero l r l r]
    ring
  rw [← hvSymbolH_def l r l r 0]
  rw [← hvSymbolH_def] at hpart2
  rw [hpart1, hpart2]
  ring

end TraceSymbol

/-! ### 3. Unconditional Trace Instability on Stencils `(t + 3, t)` -/

section HWENOInstability

private theorem neg_one_pow_sub_of_odd_hweno {m k : ℕ} (hkm : k ≤ m) (hodd : Odd m) :
    (-1 : ℝ) ^ (m - k) = -(-1 : ℝ) ^ k := by
  obtain ⟨q, rfl⟩ := hodd
  have h1 : (-1 : ℝ) ^ (2 * q + 1 - k) * (-1 : ℝ) ^ k = -1 := by
    rw [← pow_add, show 2 * q + 1 - k + k = 2 * q + 1 by omega, pow_add, pow_mul]
    simp
  have h2 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  calc
    (-1 : ℝ) ^ (2 * q + 1 - k)
        = (-1 : ℝ) ^ (2 * q + 1 - k) * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) := by rw [h2, mul_one]
    _ = ((-1 : ℝ) ^ (2 * q + 1 - k) * (-1 : ℝ) ^ k) * (-1 : ℝ) ^ k := by ring
    _ = -(-1 : ℝ) ^ k := by rw [h1]; ring

private theorem choose_cast_eq_div_factorial_hweno {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : ℝ) =
      (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
  have hmul : (n.choose k : ℝ) * ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) =
      (n.factorial : ℝ) := by
    rw [← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hden : (k.factorial : ℝ) * ((n - k).factorial : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  exact eq_div_of_mul_eq hden hmul

private theorem int_natAbs_cast_hweno (m : ℤ) : (m.natAbs : ℝ) = |(m : ℝ)| := by
  rcases m with n | n
  · simp
  · rw [Int.natAbs_negSucc, Int.cast_negSucc, abs_neg]
    exact (abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))).symm

private theorem neg_one_pow_natAbs_eq (N : ℕ) {k : ℤ} (hk : -(N : ℤ) ≤ k) :
    (-1 : ℝ) ^ k.natAbs = (-1 : ℝ) ^ N * (-1 : ℝ) ^ ((N : ℤ) + k).toNat := by
  rcases le_total 0 k with hk0 | hk0
  · have h1 : ((N : ℤ) + k).toNat = N + k.natAbs := by omega
    rw [h1, pow_add, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp
  · have h1 : k.natAbs = N - ((N : ℤ) + k).toNat := by omega
    have h2 : ((N : ℤ) + k).toNat ≤ N := by omega
    have hmul : (-1 : ℝ) ^ k.natAbs * (-1 : ℝ) ^ ((N : ℤ) + k).toNat = (-1 : ℝ) ^ N := by
      rw [← pow_add, h1, Nat.sub_add_cancel h2]
    have hsq : (-1 : ℝ) ^ ((N : ℤ) + k).toNat * (-1 : ℝ) ^ ((N : ℤ) + k).toNat = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      simp
    calc
      (-1 : ℝ) ^ k.natAbs
          = (-1 : ℝ) ^ k.natAbs *
              ((-1 : ℝ) ^ ((N : ℤ) + k).toNat * (-1 : ℝ) ^ ((N : ℤ) + k).toNat) := by
            rw [hsq, mul_one]
      _ = ((-1 : ℝ) ^ k.natAbs * (-1 : ℝ) ^ ((N : ℤ) + k).toNat) *
            (-1 : ℝ) ^ ((N : ℤ) + k).toNat := by ring
      _ = (-1 : ℝ) ^ N * (-1 : ℝ) ^ ((N : ℤ) + k).toNat := by rw [hmul]

private theorem cos_int_mul_pi (k : ℤ) : Real.cos ((k : ℝ) * Real.pi) = (-1 : ℝ) ^ k.natAbs := by
  rcases lt_or_ge k 0 with hk | hk
  · have hnat : (k.natAbs : ℝ) = -(k : ℝ) := by
      rw [int_natAbs_cast_hweno, abs_of_neg (Int.cast_lt_zero.mpr hk)]
    rw [show (k : ℝ) * Real.pi = -((k.natAbs : ℝ) * Real.pi) by rw [hnat]; ring,
      Real.cos_neg, Real.cos_nat_mul_pi]
  · have hnat : (k.natAbs : ℝ) = (k : ℝ) := by
      rw [int_natAbs_cast_hweno, abs_of_nonneg (Int.cast_nonneg_iff.mpr hk)]
    rw [← hnat, Real.cos_nat_mul_pi]

private theorem re_mul_exp_int_pi (r : ℝ) (k : ℤ) :
    ((r : ℂ) * Complex.exp (Complex.I * (k : ℂ) * Real.pi)).re = r * (-1 : ℝ) ^ k.natAbs := by
  have harg : Complex.I * (k : ℂ) * (Real.pi : ℂ) =
      (((k : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hexp : Complex.exp (Complex.I * (k : ℂ) * (Real.pi : ℂ)) =
      (Real.cos ((k : ℝ) * Real.pi) : ℂ) + (Real.sin ((k : ℝ) * Real.pi) : ℂ) * Complex.I := by
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hexp, mul_add, Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re,
    ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero,
    cos_int_mul_pi]

/-- Closed-form evaluation and strict negativity of the first trace component at `θ = π` for
stencil `(t + 3, t)`:
`∑_{k = -(t+3)}^t (-1)^|k| c_k^{t+3,t} ζ_k^{t+3,t} =
 -(2^(4*t+5) * ((t+1)!)^2) / ((2*t+3)! * (4*t+6).choose (2*t+3)) < 0`. -/
theorem sum_alternating_hwenoWeight_mul_harmonic_upwind (t : ℕ) :
    (∑ k ∈ Finset.Icc (-((t + 3 : ℕ) : ℤ)) (t : ℤ),
      (-1 : ℝ) ^ k.natAbs * hwenoWeight (t + 3) t k * stencilHarmonicDiff (t + 3) t k) =
      -((2 : ℝ) ^ (4 * t + 5) * (((t + 1).factorial : ℝ) ^ 2)) /
        (((2 * t + 3).factorial : ℝ) * ((Nat.choose (4 * t + 6) (2 * t + 3) : ℝ))) ∧
    (∑ k ∈ Finset.Icc (-((t + 3 : ℕ) : ℤ)) (t : ℤ),
      (-1 : ℝ) ^ k.natAbs * hwenoWeight (t + 3) t k * stencilHarmonicDiff (t + 3) t k) < 0 := by
  set m : ℕ := 2 * t + 3
  have hbij :
      ∑ k ∈ Finset.Icc (-((t + 3 : ℕ) : ℤ)) (t : ℤ),
        (-1 : ℝ) ^ k.natAbs * hwenoWeight (t + 3) t k * stencilHarmonicDiff (t + 3) t k =
      ((-1 : ℝ) ^ (t + 3) / ((Nat.choose (2 * m) m : ℝ))) *
        ∑ j ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ j * ((Nat.choose m j : ℝ) ^ 2) *
            ((harmonic j : ℝ) - (harmonic (m - j) : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ ((t + 3 : ℕ) + k).toNat)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
      (fun k₁ hk₁ k₂ hk₂ hEq ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun j hj ↦ by
        rw [Finset.mem_range] at hj
        exact ⟨(j : ℤ) - ((t + 3 : ℕ) : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun k hk ↦ by
        have hk' := Finset.mem_Icc.mp hk
        rw [hwenoWeight_def, ite_eq_left_iff.mpr (fun h ↦ absurd hk' h),
          stencilHarmonicDiff_def, ite_eq_left_iff.mpr (fun h ↦ absurd hk' h)]
        have h1 : (t + 3) + t = m := by omega
        have h2 : 2 * (t + 3) + 2 * t = 2 * m := by omega
        have h3 : (t - k).toNat = m - ((t + 3 : ℕ) + k).toNat := by omega
        rw [h1, h2, h3, neg_one_pow_natAbs_eq (t + 3) hk'.1]
        ring)
  have hdouble :
      ∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ j * ((Nat.choose m j : ℝ) ^ 2) *
          ((harmonic j : ℝ) - (harmonic (m - j) : ℝ)) =
      2 * ∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ j * (harmonic j : ℝ) * ((Nat.choose m j : ℝ) ^ 2) := by
    have hsplit :
        ∑ j ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ j * ((Nat.choose m j : ℝ) ^ 2) *
            ((harmonic j : ℝ) - (harmonic (m - j) : ℝ)) =
        (∑ j ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ j * (harmonic j : ℝ) * ((Nat.choose m j : ℝ) ^ 2)) -
        (∑ j ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ j * (harmonic (m - j) : ℝ) * ((Nat.choose m j : ℝ) ^ 2)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hrefl := Finset.sum_range_reflect
      (fun j ↦ (-1 : ℝ) ^ j * (harmonic j : ℝ) * ((Nat.choose m j : ℝ) ^ 2)) (m + 1)
    have hswap :
        ∑ j ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ (m + 1 - 1 - j) * (harmonic (m + 1 - 1 - j) : ℝ) *
            ((Nat.choose m (m + 1 - 1 - j) : ℝ) ^ 2) =
        - ∑ j ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ j * (harmonic (m - j) : ℝ) * ((Nat.choose m j : ℝ) ^ 2) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hsub : m + 1 - 1 - j = m - j := by omega
      rw [hsub, Nat.choose_symm (by omega : j ≤ m),
        neg_one_pow_sub_of_odd_hweno (by omega : j ≤ m) ⟨t + 1, rfl⟩]
      ring
    linarith
  have halt := sum_alternating_harmonic_choose_sq (t + 1)
  rw [show 2 * (t + 1) + 1 = m by omega, show 2 * (t + 1) + 2 = m + 1 by omega] at halt
  have heq :
      (∑ k ∈ Finset.Icc (-((t + 3 : ℕ) : ℤ)) (t : ℤ),
        (-1 : ℝ) ^ k.natAbs * hwenoWeight (t + 3) t k * stencilHarmonicDiff (t + 3) t k) =
      -((2 : ℝ) ^ (4 * t + 5) * (((t + 1).factorial : ℝ) ^ 2)) /
        (((2 * t + 3).factorial : ℝ) * ((Nat.choose (4 * t + 6) (2 * t + 3) : ℝ))) := by
    rw [hbij, hdouble, halt]
    have hsign : (-1 : ℝ) ^ (t + 3) * (-1 : ℝ) ^ (t + 1 + 1) = -1 := by
      rw [← pow_add, show (t + 3) + (t + 1 + 1) = 2 * (t + 2) + 1 by omega, pow_add, pow_mul]
      simp
    have h2m : 2 * m = 4 * t + 6 := by omega
    rw [h2m]
    calc
      ((-1 : ℝ) ^ (t + 3) / ((Nat.choose (4 * t + 6) m : ℝ))) *
          (2 * (((-1 : ℝ) ^ (t + 1 + 1) * (2 : ℝ) ^ (4 * (t + 1)) *
            (((t + 1).factorial : ℝ) ^ 2)) / ((m.factorial : ℝ))))
          = ((-1 : ℝ) ^ (t + 3) * (-1 : ℝ) ^ (t + 1 + 1)) *
              (2 * (2 : ℝ) ^ (4 * (t + 1))) * (((t + 1).factorial : ℝ) ^ 2) /
              ((m.factorial : ℝ) * ((Nat.choose (4 * t + 6) m : ℝ))) := by
            ring
      _ = -((2 : ℝ) ^ (4 * t + 5) * (((t + 1).factorial : ℝ) ^ 2)) /
            (((2 * t + 3).factorial : ℝ) * ((Nat.choose (4 * t + 6) (2 * t + 3) : ℝ))) := by
          rw [hsign, show 4 * (t + 1) = 4 * t + 4 by omega,
            show 4 * t + 5 = (4 * t + 4) + 1 by omega, pow_add]
          ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hnum_pos : 0 < (2 : ℝ) ^ (4 * t + 5) * (((t + 1).factorial : ℝ) ^ 2) := by positivity
  have hden_pos :
      0 < ((2 * t + 3).factorial : ℝ) * ((Nat.choose (4 * t + 6) (2 * t + 3) : ℝ)) := by
    have hc : 0 < Nat.choose (4 * t + 6) (2 * t + 3) := Nat.choose_pos (by omega)
    positivity
  have hneg : -((2 : ℝ) ^ (4 * t + 5) * (((t + 1).factorial : ℝ) ^ 2)) /
      (((2 * t + 3).factorial : ℝ) * ((Nat.choose (4 * t + 6) (2 * t + 3) : ℝ))) =
      -(((2 : ℝ) ^ (4 * t + 5) * (((t + 1).factorial : ℝ) ^ 2)) /
      (((2 * t + 3).factorial : ℝ) * ((Nat.choose (4 * t + 6) (2 * t + 3) : ℝ)))) := by ring
  rw [hneg]
  linarith [div_pos hnum_pos hden_pos]

/-- Vanishing of the third trace component at `θ = π` for stencil `(t + 3, t)`:
`∑_{k = -(t+3)}^t (-1)^|k| c_k^{t+3,t} = 0`. -/
theorem sum_alternating_hwenoWeight_upwind_eq_zero (t : ℕ) :
    ∑ k ∈ Finset.Icc (-((t + 3 : ℕ) : ℤ)) (t : ℤ),
      (-1 : ℝ) ^ k.natAbs * hwenoWeight (t + 3) t k = 0 := by
  set m : ℕ := 2 * t + 3
  have hbij :
      ∑ k ∈ Finset.Icc (-((t + 3 : ℕ) : ℤ)) (t : ℤ),
        (-1 : ℝ) ^ k.natAbs * hwenoWeight (t + 3) t k =
      ((-1 : ℝ) ^ (t + 3) / ((Nat.choose (2 * m) m : ℝ))) *
        ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * ((Nat.choose m j : ℝ) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ ((t + 3 : ℕ) + k).toNat)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
      (fun k₁ hk₁ k₂ hk₂ hEq ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun j hj ↦ by
        rw [Finset.mem_range] at hj
        exact ⟨(j : ℤ) - ((t + 3 : ℕ) : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun k hk ↦ by
        have hk' := Finset.mem_Icc.mp hk
        rw [hwenoWeight_def, ite_eq_left_iff.mpr (fun h ↦ absurd hk' h)]
        have h1 : (t + 3) + t = m := by omega
        have h2 : 2 * (t + 3) + 2 * t = 2 * m := by omega
        rw [h1, h2, neg_one_pow_natAbs_eq (t + 3) hk'.1]
        ring)
  have h0 := sum_alternating_choose_sq_odd (t + 1)
  rw [show 2 * (t + 1) + 1 = m by omega, show 2 * (t + 1) + 2 = m + 1 by omega] at h0
  rw [hbij, h0, mul_zero]

private noncomputable def momentEven (N r : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (2 * N + 1),
    (-1 : ℝ) ^ j * ((Nat.choose (2 * N) j : ℝ) ^ 2) * ((j : ℝ) - (N : ℝ)) ^ (2 * r)

private theorem momentEven_zero (N : ℕ) :
    momentEven N 0 = (-1 : ℝ) ^ N * ((Nat.choose (2 * N) N : ℝ)) := by
  simp only [momentEven, mul_zero, pow_zero, mul_one]
  have h := sum_alternating_choose_mul_choose (2 * N) (2 * N) le_rfl
  have hdvd : 2 ∣ (2 * N) := ⟨N, rfl⟩
  rw [ite_eq_left_iff.mpr (fun hnd ↦ absurd hdvd hnd), Nat.mul_div_cancel_left N (by omega)] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.sub_self, zero_add, sq]
  ring

private theorem nat_sub_mul_choose_cast {n k : ℕ} (hk : k ≤ n) :
    ((n - k : ℕ) : ℝ) * (n.choose k : ℝ) = (n : ℝ) * ((n - 1).choose k : ℝ) := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · rcases k with _ | k
    · simp
    · simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by omega : k ≤ m)
    have hnat : (k + d + 1 - k) * (k + d + 1).choose k = (k + d + 1) * (k + d).choose k := by
      rw [show k + d + 1 - k = d + 1 by omega, ← Nat.choose_symm (by omega : k ≤ k + d + 1),
        ← Nat.choose_symm (by omega : k ≤ k + d),
        show k + d + 1 - k = d + 1 by omega, show k + d - k = d by omega,
        Nat.add_one_mul_choose_eq]
      ring
    exact_mod_cast hnat

private theorem nat_mul_choose_cast {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (k : ℝ) * (n.choose k : ℝ) = (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hnat : (j + 1) * (m + 1).choose (j + 1) = (m + 1) * m.choose j := by
    rw [Nat.add_one_mul_choose_eq]
    ring
  exact_mod_cast hnat

private theorem momentEven_one (N : ℕ) (hN : 1 ≤ N) :
    momentEven N 1 =
      (N : ℝ) ^ 2 * momentEven N 0 -
        (2 * (N : ℝ)) ^ 2 * ((-1 : ℝ) ^ N * ((Nat.choose (2 * N - 1) (N - 1) : ℝ))) := by
  have hdiff :
      (N : ℝ) ^ 2 * momentEven N 0 - momentEven N 1 =
      ∑ j ∈ Finset.Icc 1 (2 * N - 1),
        (-1 : ℝ) ^ j * ((Nat.choose (2 * N) j : ℝ) ^ 2) *
          ((N : ℝ) ^ 2 - ((j : ℝ) - (N : ℝ)) ^ 2) := by
    simp only [momentEven, mul_zero, pow_zero, mul_one, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    have hsplit : Finset.range (2 * N + 1) =
        insert 0 (insert (2 * N) (Finset.Icc 1 (2 * N - 1))) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot0 : 0 ∉ insert (2 * N) (Finset.Icc 1 (2 * N - 1)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot2N : 2 * N ∉ Finset.Icc 1 (2 * N - 1) := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot0, Finset.sum_insert hnot2N]
    have hz0 : (N : ℝ) ^ 2 * ((-1 : ℝ) ^ 0 * ((Nat.choose (2 * N) 0 : ℝ) ^ 2)) -
        (-1 : ℝ) ^ 0 * ((Nat.choose (2 * N) 0 : ℝ) ^ 2) *
          (((0 : ℕ) : ℝ) - (N : ℝ)) ^ (2 * 1) = 0 := by
      simp
    have hz2N : (N : ℝ) ^ 2 * ((-1 : ℝ) ^ (2 * N) * ((Nat.choose (2 * N) (2 * N) : ℝ) ^ 2)) -
        (-1 : ℝ) ^ (2 * N) * ((Nat.choose (2 * N) (2 * N) : ℝ) ^ 2) *
          (((2 * N : ℕ) : ℝ) - (N : ℝ)) ^ (2 * 1) = 0 := by
      push_cast; ring
    rw [hz0, hz2N, zero_add, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hterm : ∀ j ∈ Finset.Icc 1 (2 * N - 1),
      (-1 : ℝ) ^ j * ((Nat.choose (2 * N) j : ℝ) ^ 2) *
        ((N : ℝ) ^ 2 - ((j : ℝ) - (N : ℝ)) ^ 2) =
      (2 * (N : ℝ)) ^ 2 *
        ((-1 : ℝ) ^ j * (Nat.choose (2 * N - 1) (j - 1) : ℝ) *
          (Nat.choose (2 * N - 1) j : ℝ)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have h1 := nat_mul_choose_cast hj.1 (by omega : j ≤ 2 * N)
    have h2 := nat_sub_mul_choose_cast (by omega : j ≤ 2 * N)
    have hfac : (N : ℝ) ^ 2 - ((j : ℝ) - (N : ℝ)) ^ 2 = (j : ℝ) * ((2 * N - j : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : j ≤ 2 * N)]
      push_cast
      ring
    rw [hfac]
    calc
      (-1 : ℝ) ^ j * ((Nat.choose (2 * N) j : ℝ) ^ 2) * ((j : ℝ) * ((2 * N - j : ℕ) : ℝ))
          = (-1 : ℝ) ^ j * ((j : ℝ) * (Nat.choose (2 * N) j : ℝ)) *
              (((2 * N - j : ℕ) : ℝ) * (Nat.choose (2 * N) j : ℝ)) := by ring
      _ = (-1 : ℝ) ^ j * (((2 * N : ℕ) : ℝ) * (Nat.choose (2 * N - 1) (j - 1) : ℝ)) *
              (((2 * N : ℕ) : ℝ) * (Nat.choose (2 * N - 1) j : ℝ)) := by rw [h1, h2]
      _ = (2 * (N : ℝ)) ^ 2 * ((-1 : ℝ) ^ j * (Nat.choose (2 * N - 1) (j - 1) : ℝ) *
              (Nat.choose (2 * N - 1) j : ℝ)) := by push_cast; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hdiff
  have hbij :
      ∑ j ∈ Finset.Icc 1 (2 * N - 1),
        (-1 : ℝ) ^ j * (Nat.choose (2 * N - 1) (j - 1) : ℝ) *
          (Nat.choose (2 * N - 1) j : ℝ) =
      - ∑ a ∈ Finset.range ((2 * N - 2) + 1),
          (-1 : ℝ) ^ a * (Nat.choose (2 * N - 1) a : ℝ) *
            (Nat.choose (2 * N - 1) ((2 * N - 1) - (2 * N - 2) + a) : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun j _ ↦ j - 1)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega)
      (fun j₁ hj₁ j₂ hj₂ hEq ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun a ha ↦ by
        rw [Finset.mem_range] at ha
        exact ⟨a + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        have hidx : (2 * N - 1) - (2 * N - 2) + (j - 1) = j := by omega
        have hpow : (-1 : ℝ) ^ j = -(-1 : ℝ) ^ (j - 1) := by
          conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
          ring
        rw [hidx, hpow]
        ring)
  have hsum_succ := sum_alternating_choose_mul_choose (2 * N - 1) (2 * N - 2) (by omega)
  have hdvd : 2 ∣ (2 * N - 2) := ⟨N - 1, by omega⟩
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h),
    show (2 * N - 2) / 2 = N - 1 by omega] at hsum_succ
  rw [hbij, hsum_succ] at hdiff
  have hsign : -(-1 : ℝ) ^ (N - 1) = (-1 : ℝ) ^ N := by
    rw [← neg_one_mul ((-1 : ℝ) ^ (N - 1)), ← pow_succ', show (N - 1) + 1 = N by omega]
  rw [neg_mul_eq_neg_mul, hsign] at hdiff
  linear_combination -hdiff

private theorem momentEven_two (N : ℕ) (hN : 2 ≤ N) :
    momentEven N 2 =
      ((N : ℝ) ^ 2 + ((N - 1 : ℕ) : ℝ) ^ 2) * momentEven N 1 -
        (N : ℝ) ^ 2 * ((N - 1 : ℕ) : ℝ) ^ 2 * momentEven N 0 +
        (2 * (N : ℝ)) ^ 2 * (((2 * N - 1 : ℕ) : ℝ) ^ 2) *
          ((-1 : ℝ) ^ N * ((Nat.choose (2 * N - 2) (N - 2) : ℝ))) := by
  have hpoly_id :
      (N : ℝ) ^ 2 * ((N - 1 : ℕ) : ℝ) ^ 2 * momentEven N 0 -
        ((N : ℝ) ^ 2 + ((N - 1 : ℕ) : ℝ) ^ 2) * momentEven N 1 + momentEven N 2 =
      ∑ j ∈ Finset.Icc 2 (2 * N - 2),
        (-1 : ℝ) ^ j * ((Nat.choose (2 * N) j : ℝ) ^ 2) *
          ((N : ℝ) ^ 2 - ((j : ℝ) - (N : ℝ)) ^ 2) *
          (((N - 1 : ℕ) : ℝ) ^ 2 - ((j : ℝ) - (N : ℝ)) ^ 2) := by
    simp only [momentEven, mul_zero, pow_zero, mul_one, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    have hsplit : Finset.range (2 * N + 1) =
        insert 0 (insert 1 (insert (2 * N - 1) (insert (2 * N) (Finset.Icc 2 (2 * N - 2))))) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have h0 : 0 ∉ insert 1 (insert (2 * N - 1) (insert (2 * N) (Finset.Icc 2 (2 * N - 2)))) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have h1 : 1 ∉ insert (2 * N - 1) (insert (2 * N) (Finset.Icc 2 (2 * N - 2))) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have h2N1 : 2 * N - 1 ∉ insert (2 * N) (Finset.Icc 2 (2 * N - 2)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have h2N : 2 * N ∉ Finset.Icc 2 (2 * N - 2) := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2N1,
      Finset.sum_insert h2N]
    have hcast1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    have hcast2 : ((2 * N - 1 : ℕ) : ℝ) = 2 * (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * N)]; push_cast; ring
    have hz0 :
        (N : ℝ) ^ 2 * ((N - 1 : ℕ) : ℝ) ^ 2 * ((-1 : ℝ) ^ 0 * ((Nat.choose (2 * N) 0 : ℝ) ^ 2)) -
          ((N : ℝ) ^ 2 + ((N - 1 : ℕ) : ℝ) ^ 2) *
            ((-1 : ℝ) ^ 0 * ((Nat.choose (2 * N) 0 : ℝ) ^ 2) *
              (((0 : ℕ) : ℝ) - (N : ℝ)) ^ (2 * 1)) +
          (-1 : ℝ) ^ 0 * ((Nat.choose (2 * N) 0 : ℝ) ^ 2) *
            (((0 : ℕ) : ℝ) - (N : ℝ)) ^ (2 * 2) = 0 := by
      simp; ring
    have hz1 :
        (N : ℝ) ^ 2 * ((N - 1 : ℕ) : ℝ) ^ 2 * ((-1 : ℝ) ^ 1 * ((Nat.choose (2 * N) 1 : ℝ) ^ 2)) -
          ((N : ℝ) ^ 2 + ((N - 1 : ℕ) : ℝ) ^ 2) *
            ((-1 : ℝ) ^ 1 * ((Nat.choose (2 * N) 1 : ℝ) ^ 2) *
              (((1 : ℕ) : ℝ) - (N : ℝ)) ^ (2 * 1)) +
          (-1 : ℝ) ^ 1 * ((Nat.choose (2 * N) 1 : ℝ) ^ 2) *
            (((1 : ℕ) : ℝ) - (N : ℝ)) ^ (2 * 2) = 0 := by
      rw [hcast1]; simp; ring
    have hz2N1 :
        (N : ℝ) ^ 2 * ((N - 1 : ℕ) : ℝ) ^ 2 *
            ((-1 : ℝ) ^ (2 * N - 1) * ((Nat.choose (2 * N) (2 * N - 1) : ℝ) ^ 2)) -
          ((N : ℝ) ^ 2 + ((N - 1 : ℕ) : ℝ) ^ 2) *
            ((-1 : ℝ) ^ (2 * N - 1) * ((Nat.choose (2 * N) (2 * N - 1) : ℝ) ^ 2) *
              (((2 * N - 1 : ℕ) : ℝ) - (N : ℝ)) ^ (2 * 1)) +
          (-1 : ℝ) ^ (2 * N - 1) * ((Nat.choose (2 * N) (2 * N - 1) : ℝ) ^ 2) *
            (((2 * N - 1 : ℕ) : ℝ) - (N : ℝ)) ^ (2 * 2) = 0 := by
      rw [hcast1, hcast2]; ring
    have hz2N :
        (N : ℝ) ^ 2 * ((N - 1 : ℕ) : ℝ) ^ 2 *
            ((-1 : ℝ) ^ (2 * N) * ((Nat.choose (2 * N) (2 * N) : ℝ) ^ 2)) -
          ((N : ℝ) ^ 2 + ((N - 1 : ℕ) : ℝ) ^ 2) *
            ((-1 : ℝ) ^ (2 * N) * ((Nat.choose (2 * N) (2 * N) : ℝ) ^ 2) *
              (((2 * N : ℕ) : ℝ) - (N : ℝ)) ^ (2 * 1)) +
          (-1 : ℝ) ^ (2 * N) * ((Nat.choose (2 * N) (2 * N) : ℝ) ^ 2) *
            (((2 * N : ℕ) : ℝ) - (N : ℝ)) ^ (2 * 2) = 0 := by
      push_cast; ring
    rw [hz0, hz1, hz2N1, hz2N, zero_add, zero_add, zero_add, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hterm : ∀ j ∈ Finset.Icc 2 (2 * N - 2),
      (-1 : ℝ) ^ j * ((Nat.choose (2 * N) j : ℝ) ^ 2) *
        ((N : ℝ) ^ 2 - ((j : ℝ) - (N : ℝ)) ^ 2) *
        (((N - 1 : ℕ) : ℝ) ^ 2 - ((j : ℝ) - (N : ℝ)) ^ 2) =
      (2 * (N : ℝ)) ^ 2 * (((2 * N - 1 : ℕ) : ℝ) ^ 2) *
        ((-1 : ℝ) ^ j * (Nat.choose (2 * N - 2) (j - 2) : ℝ) *
          (Nat.choose (2 * N - 2) j : ℝ)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have ha1 := nat_mul_choose_cast (by omega : 1 ≤ j) (by omega : j ≤ 2 * N)
    have ha2 := nat_mul_choose_cast (by omega : 1 ≤ j - 1) (by omega : j - 1 ≤ 2 * N - 1)
    have hb1 := nat_sub_mul_choose_cast (by omega : j ≤ 2 * N)
    have hb2 := nat_sub_mul_choose_cast (by omega : j ≤ 2 * N - 1)
    rw [show 2 * N - 1 - 1 = 2 * N - 2 by omega] at ha2 hb2
    rw [show j - 1 - 1 = j - 2 by omega] at ha2
    have hfac1 : (N : ℝ) ^ 2 - ((j : ℝ) - (N : ℝ)) ^ 2 = (j : ℝ) * ((2 * N - j : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : j ≤ 2 * N)]; push_cast; ring
    have hfac2 : ((N - 1 : ℕ) : ℝ) ^ 2 - ((j : ℝ) - (N : ℝ)) ^ 2 =
        ((j - 1 : ℕ) : ℝ) * ((2 * N - 1 - j : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub (by omega : 1 ≤ j),
        Nat.cast_sub (by omega : j ≤ 2 * N - 1), Nat.cast_sub (by omega : 1 ≤ 2 * N)]
      push_cast; ring
    rw [hfac1, hfac2]
    calc
      (-1 : ℝ) ^ j * ((Nat.choose (2 * N) j : ℝ) ^ 2) *
          ((j : ℝ) * ((2 * N - j : ℕ) : ℝ)) *
          (((j - 1 : ℕ) : ℝ) * ((2 * N - 1 - j : ℕ) : ℝ))
          = (-1 : ℝ) ^ j *
              (((j - 1 : ℕ) : ℝ) * ((j : ℝ) * (Nat.choose (2 * N) j : ℝ))) *
              (((2 * N - 1 - j : ℕ) : ℝ) * (((2 * N - j : ℕ) : ℝ) *
                (Nat.choose (2 * N) j : ℝ))) := by ring
      _ = (-1 : ℝ) ^ j *
              (((2 * N : ℕ) : ℝ) * (((j - 1 : ℕ) : ℝ) * (Nat.choose (2 * N - 1) (j - 1) : ℝ))) *
              (((2 * N : ℕ) : ℝ) * (((2 * N - 1 - j : ℕ) : ℝ) *
                (Nat.choose (2 * N - 1) j : ℝ))) := by rw [ha1, hb1]; ring
      _ = (-1 : ℝ) ^ j *
              (((2 * N : ℕ) : ℝ) * (((2 * N - 1 : ℕ) : ℝ) * (Nat.choose (2 * N - 2) (j - 2) : ℝ))) *
              (((2 * N : ℕ) : ℝ) * (((2 * N - 1 : ℕ) : ℝ) * (Nat.choose (2 * N - 2) j : ℝ))) := by
            rw [ha2, hb2]
      _ = (2 * (N : ℝ)) ^ 2 * (((2 * N - 1 : ℕ) : ℝ) ^ 2) *
              ((-1 : ℝ) ^ j * (Nat.choose (2 * N - 2) (j - 2) : ℝ) *
                (Nat.choose (2 * N - 2) j : ℝ)) := by push_cast; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hpoly_id
  have hbij :
      ∑ j ∈ Finset.Icc 2 (2 * N - 2),
        (-1 : ℝ) ^ j * (Nat.choose (2 * N - 2) (j - 2) : ℝ) *
          (Nat.choose (2 * N - 2) j : ℝ) =
      ∑ a ∈ Finset.range ((2 * N - 4) + 1),
        (-1 : ℝ) ^ a * (Nat.choose (2 * N - 2) a : ℝ) *
          (Nat.choose (2 * N - 2) ((2 * N - 2) - (2 * N - 4) + a) : ℝ) := by
    refine Finset.sum_bij (fun j _ ↦ j - 2)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega)
      (fun j₁ hj₁ j₂ hj₂ hEq ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun a ha ↦ by
        rw [Finset.mem_range] at ha
        exact ⟨a + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        have hidx : (2 * N - 2) - (2 * N - 4) + (j - 2) = j := by omega
        have hpow : (-1 : ℝ) ^ j = (-1 : ℝ) ^ (j - 2) := by
          rw [show j = (j - 2) + 2 by omega, pow_add]
          simp
        rw [hidx, hpow])
  have hsum2 := sum_alternating_choose_mul_choose (2 * N - 2) (2 * N - 4) (by omega)
  have hdvd : 2 ∣ (2 * N - 4) := ⟨N - 2, by omega⟩
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h),
    show (2 * N - 4) / 2 = N - 2 by omega] at hsum2
  have hpowN : (-1 : ℝ) ^ (N - 2) = (-1 : ℝ) ^ N := by
    rw [show N = (N - 2) + 2 by omega, pow_add]
    simp
  rw [hbij, hsum2, hpowN] at hpoly_id
  linear_combination hpoly_id

private theorem stencilBinomRatio_upwind_eq (t : ℕ) {k : ℤ}
    (hk1 : -((t + 3 : ℕ) : ℤ) ≤ k) (hk2 : k ≤ (t : ℤ)) :
    stencilBinomRatio (t + 3) t k =
      ((Nat.choose (2 * (t + 3)) ((t + 3 : ℕ) + k).toNat : ℝ) /
        ((Nat.choose (2 * (t + 3)) (t + 3) : ℝ))) *
      (((-(k : ℝ) + (t + 1 : ℝ)) * (-(k : ℝ) + (t + 2 : ℝ)) * (-(k : ℝ) + (t + 3 : ℝ))) /
        (((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3))) := by
  set N : ℕ := t + 3
  rw [stencilBinomRatio_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hk1, hk2⟩ h)]
  set a : ℕ := ((N : ℤ) + k).toNat
  set b : ℕ := ((t : ℤ) - k).toNat
  have hfac_b3 : ((b + 3).factorial : ℝ) =
      (b.factorial : ℝ) * (-(k : ℝ) + (t + 1 : ℝ)) * (-(k : ℝ) + (t + 2 : ℝ)) *
        (-(k : ℝ) + (t + 3 : ℝ)) := by
    rw [show b + 3 = (b + 2) + 1 by omega, Nat.factorial_succ,
      show b + 2 = (b + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    have hb_cast : (b : ℝ) = (t : ℝ) - (k : ℝ) := by
      exact_mod_cast (by omega : (b : ℤ) = t - k)
    push_cast
    rw [hb_cast]
    ring
  have hfac_t3 : ((t + 3).factorial : ℝ) =
      (t.factorial : ℝ) * (((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3)) := by
    rw [show t + 3 = (t + 2) + 1 by omega, Nat.factorial_succ,
      show t + 2 = (t + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have hfac_N : (N.factorial : ℝ) =
      (t.factorial : ℝ) * (((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3)) := hfac_t3
  have hch1 := choose_cast_eq_div_factorial_hweno (by omega : a ≤ 2 * N)
  have hch2 := choose_cast_eq_div_factorial_hweno (by omega : N ≤ 2 * N)
  rw [show 2 * N - a = b + 3 by omega] at hch1
  rw [show 2 * N - N = N by omega] at hch2
  have ha_ne : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hb_ne : (b.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have ht_ne : (t.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2N_ne : ((2 * N).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have ht1_ne : (t : ℝ) + 1 ≠ 0 := by positivity
  have ht2_ne : (t : ℝ) + 2 ≠ 0 := by positivity
  have ht3_ne : (t : ℝ) + 3 ≠ 0 := by positivity
  have hk1_ne : -(k : ℝ) + (t + 1 : ℝ) ≠ 0 :=
    (by have : (k : ℝ) ≤ (t : ℝ) := Int.cast_le.mpr hk2; linarith :
      0 < -(k : ℝ) + (t + 1 : ℝ)).ne'
  have hk2_ne : -(k : ℝ) + (t + 2 : ℝ) ≠ 0 :=
    (by have : (k : ℝ) ≤ (t : ℝ) := Int.cast_le.mpr hk2; linarith :
      0 < -(k : ℝ) + (t + 2 : ℝ)).ne'
  have hk3_ne : -(k : ℝ) + (t + 3 : ℝ) ≠ 0 :=
    (by have : (k : ℝ) ≤ (t : ℝ) := Int.cast_le.mpr hk2; linarith :
      0 < -(k : ℝ) + (t + 3 : ℝ)).ne'
  change ((N.factorial * t.factorial : ℕ) : ℝ) / ((a.factorial * b.factorial : ℕ) : ℝ) =
    ((Nat.choose (2 * N) a : ℕ) : ℝ) / ((Nat.choose (2 * N) N : ℕ) : ℝ) *
      (((-(k : ℝ) + (t + 1 : ℝ)) * (-(k : ℝ) + (t + 2 : ℝ)) * (-(k : ℝ) + (t + 3 : ℝ))) /
        (((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3)))
  push_cast
  rw [hch1, hch2, hfac_b3, hfac_N]
  field_simp [ha_ne, hb_ne, ht_ne, h2N_ne, ht1_ne, ht2_ne, ht3_ne, hk1_ne, hk2_ne, hk3_ne]

/-- Closed-form evaluation and strict negativity of `(hvSymbolH (t + 3) t (t + 3) t Real.pi).re`:
`Re H_{t+3, t}(π) = -(8 / (t + 1)) * (2 + 3/(t+1) + 1/(t+2) + 1/(t+3)) /
(2*t+6).choose (t+3) < 0`. -/
theorem hvSymbolH_upwind_pi_re (t : ℕ) :
    (hvSymbolH (t + 3) t (t + 3) t Real.pi).re =
      -(8 / ((t : ℝ) + 1)) *
        (2 + 3 / ((t : ℝ) + 1) + 1 / ((t : ℝ) + 2) + 1 / ((t : ℝ) + 3)) /
        ((Nat.choose (2 * t + 6) (t + 3) : ℝ)) ∧
    (hvSymbolH (t + 3) t (t + 3) t Real.pi).re < 0 := by
  set N : ℕ := t + 3
  set ζ₀ : ℝ := stencilHarmonicDiff (t + 3) t 0
  have hζ₀ : ζ₀ = 1 / ((t : ℝ) + 1) + 1 / ((t : ℝ) + 2) + 1 / ((t : ℝ) + 3) := by
    simp only [ζ₀, stencilHarmonicDiff_def]
    have hmem : -((t + 3 : ℕ) : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ (t : ℤ) := ⟨by omega, by omega⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)]
    have ha : ((t + 3 : ℕ) + (0 : ℤ)).toNat = t + 3 := by omega
    have hb : ((t : ℤ) - (0 : ℤ)).toNat = t := by omega
    rw [ha, hb, harmonic_succ, harmonic_succ, harmonic_succ]
    push_cast
    ring
  set P_fac : ℝ := ((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3)
  set q₀ : ℝ := 4 * P_fac ^ 2 * ζ₀
  set q₁ : ℝ := 4 * P_fac * (1 + 3 * ((t : ℝ) + 2) * ζ₀)
  set q₂ : ℝ := 12 * ((t : ℝ) + 2)
  have hQ_poly : ∀ x : ℝ,
      ((x + (t + 1 : ℝ)) * (x + (t + 2 : ℝ)) * (x + (t + 3 : ℝ))) ^ 2 -
        ((-x + (t + 1 : ℝ)) * (-x + (t + 2 : ℝ)) * (-x + (t + 3 : ℝ))) ^ 2 =
      x * (q₀ + q₁ * x ^ 2 + q₂ * x ^ 4) := by
    intro x
    simp only [q₀, q₁, q₂, P_fac, hζ₀]
    have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
    have ht2 : (t : ℝ) + 2 ≠ 0 := by positivity
    have ht3 : (t : ℝ) + 3 ≠ 0 := by positivity
    field_simp [ht1, ht2, ht3]
    ring
  have hP_ne : P_fac ≠ 0 := by simp only [P_fac]; positivity
  have hC_ne : (Nat.choose (2 * N) N : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : N ≤ 2 * N)).ne'
  have hre_sum :
      (hvSymbolH (t + 3) t (t + 3) t Real.pi).re =
      ((-1 : ℝ) ^ N / (P_fac ^ 2 * (Nat.choose (2 * N) N : ℝ) ^ 2)) *
        (q₀ * momentEven N 0 + q₁ * momentEven N 1 + q₂ * momentEven N 2) := by
    rw [hvSymbolH_def, Complex.re_sum,
      Finset.sum_congr rfl fun k _ ↦ re_mul_exp_int_pi (hvNodeWeight (t + 3) t (t + 3) t k) k]
    have hsplit_lhs : Finset.Icc (-((t + 3 : ℕ) : ℤ)) (t : ℤ) =
        insert 0 (Finset.Icc (-((t + 3 : ℕ) : ℤ)) (-1) ∪ Finset.Icc 1 (t : ℤ)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
    have hnot0_lhs : (0 : ℤ) ∉ Finset.Icc (-((t + 3 : ℕ) : ℤ)) (-1) ∪ Finset.Icc 1 (t : ℤ) := by
      simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj_lhs :
        Disjoint (Finset.Icc (-((t + 3 : ℕ) : ℤ)) (-1)) (Finset.Icc 1 (t : ℤ)) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
    have hneg_split : Finset.Icc (-((t + 3 : ℕ) : ℤ)) (-1) =
        Finset.Icc (-((t + 3 : ℕ) : ℤ)) (-((t + 1 : ℕ) : ℤ)) ∪
          Finset.Icc (-(t : ℤ)) (-1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hneg_disj :
        Disjoint (Finset.Icc (-((t + 3 : ℕ) : ℤ)) (-((t + 1 : ℕ) : ℤ)))
          (Finset.Icc (-(t : ℤ)) (-1)) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit_lhs, Finset.sum_insert hnot0_lhs, Finset.sum_union hdisj_lhs,
      hneg_split, Finset.sum_union hneg_disj]
    have hpair_pos :
        (∑ k ∈ Finset.Icc (-(t : ℤ)) (-1),
          hvNodeWeight (t + 3) t (t + 3) t k * (-1 : ℝ) ^ k.natAbs) +
        (∑ k ∈ Finset.Icc 1 (t : ℤ),
          hvNodeWeight (t + 3) t (t + 3) t k * (-1 : ℝ) ^ k.natAbs) =
        ∑ k ∈ Finset.Icc 1 (t : ℤ),
          (hvNodeWeight (t + 3) t (t + 3) t k + hvNodeWeight (t + 3) t (t + 3) t (-k)) *
            (-1 : ℝ) ^ k.natAbs := by
      have hbij :
          ∑ k ∈ Finset.Icc (-(t : ℤ)) (-1),
            hvNodeWeight (t + 3) t (t + 3) t k * (-1 : ℝ) ^ k.natAbs =
          ∑ k ∈ Finset.Icc 1 (t : ℤ),
            hvNodeWeight (t + 3) t (t + 3) t (-k) * (-1 : ℝ) ^ k.natAbs := by
        refine Finset.sum_bij (fun k _ ↦ -k)
          (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
          (fun k₁ _ k₂ _ hEq ↦ by omega)
          (fun k hk ↦ by
            rw [Finset.mem_Icc] at hk
            exact ⟨-k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
          (fun k _ ↦ by simp)
      rw [hbij, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have htail_bij :
        ∑ k ∈ Finset.Icc (-((t + 3 : ℕ) : ℤ)) (-((t + 1 : ℕ) : ℤ)),
          hvNodeWeight (t + 3) t (t + 3) t k * (-1 : ℝ) ^ k.natAbs =
        ∑ k ∈ Finset.Icc ((t + 1 : ℕ) : ℤ) (N : ℤ),
          hvNodeWeight (t + 3) t (t + 3) t (-k) * (-1 : ℝ) ^ k.natAbs := by
      refine Finset.sum_bij (fun k _ ↦ -k)
        (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
        (fun k₁ _ k₂ _ hEq ↦ by omega)
        (fun k hk ↦ by
          rw [Finset.mem_Icc] at hk
          exact ⟨-k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun k _ ↦ by simp)
    have hpair_term : ∀ k ∈ Finset.Icc 1 (t : ℤ),
        (hvNodeWeight (t + 3) t (t + 3) t k + hvNodeWeight (t + 3) t (t + 3) t (-k)) *
          (-1 : ℝ) ^ k.natAbs =
        (2 * (-1 : ℝ) ^ k.natAbs / (P_fac ^ 2 * (Nat.choose (2 * N) N : ℝ) ^ 2)) *
          ((Nat.choose (2 * N) ((N : ℤ) + k).toNat : ℝ) ^ 2) *
          (q₀ + q₁ * (k : ℝ) ^ 2 + q₂ * (k : ℝ) ^ 4) := by
      intro k hk
      have hk' := Finset.mem_Icc.mp hk
      have hk_mem : k ∈ Finset.Icc (-((t + 3 : ℕ) : ℤ)) (t : ℤ) :=
        Finset.mem_Icc.mpr ⟨by omega, hk'.2⟩
      have hnk_mem : -k ∈ Finset.Icc (-((t + 3 : ℕ) : ℤ)) (t : ℤ) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hk_bnds := Finset.mem_Icc.mp hk_mem
      have hnk_bnds := Finset.mem_Icc.mp hnk_mem
      rw [hvNodeWeight_ne hk_mem (by omega), hvNodeWeight_ne hnk_mem (by omega),
        stencilBinomRatio_upwind_eq t hk_bnds.1 hk_bnds.2,
        stencilBinomRatio_upwind_eq t hnk_bnds.1 hnk_bnds.2]
      have hchoose_symm :
          Nat.choose (2 * (t + 3)) ((t + 3 : ℕ) + -k).toNat =
          Nat.choose (2 * N) ((N : ℤ) + k).toNat := by
        rw [← Nat.choose_symm (by omega : ((t + 3 : ℕ) + -k).toNat ≤ 2 * (t + 3))]
        congr 1; omega
      have h2N_eq : 2 * N = 2 * (t + 3) := rfl
      have hN_eq : N = t + 3 := rfl
      have htoNat : ((N : ℤ) + k).toNat = ((t + 3 : ℕ) + k).toNat := rfl
      rw [hchoose_symm, htoNat, h2N_eq, hN_eq]
      set Ck : ℝ := (Nat.choose (2 * (t + 3)) ((t + 3 : ℕ) + k).toNat : ℝ)
      have hQ := hQ_poly (k : ℝ)
      have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      have hC_ne2 : (Nat.choose (2 * (t + 3)) (t + 3) : ℝ) ≠ 0 := hC_ne
      have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
      have ht2 : (t : ℝ) + 2 ≠ 0 := by positivity
      have ht3 : (t : ℝ) + 3 ≠ 0 := by positivity
      have hP_def : P_fac = ((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3) := rfl
      push_cast
      rw [hP_def]
      clear_value Ck q₀ q₁ q₂
      field_simp [ht1, ht2, ht3, hC_ne2, hk_ne]
      linear_combination Ck ^ 2 * hQ
    have htail_term : ∀ k ∈ Finset.Icc ((t + 1 : ℕ) : ℤ) (N : ℤ),
        hvNodeWeight (t + 3) t (t + 3) t (-k) * (-1 : ℝ) ^ k.natAbs =
        (2 * (-1 : ℝ) ^ k.natAbs / (P_fac ^ 2 * (Nat.choose (2 * N) N : ℝ) ^ 2)) *
          ((Nat.choose (2 * N) ((N : ℤ) + k).toNat : ℝ) ^ 2) *
          (q₀ + q₁ * (k : ℝ) ^ 2 + q₂ * (k : ℝ) ^ 4) := by
      intro k hk
      have hk' := Finset.mem_Icc.mp hk
      have hnk_mem : -k ∈ Finset.Icc (-((t + 3 : ℕ) : ℤ)) (t : ℤ) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hnk_bnds := Finset.mem_Icc.mp hnk_mem
      rw [hvNodeWeight_ne hnk_mem (by omega),
        stencilBinomRatio_upwind_eq t hnk_bnds.1 hnk_bnds.2]
      have hchoose_symm :
          Nat.choose (2 * (t + 3)) ((t + 3 : ℕ) + -k).toNat =
          Nat.choose (2 * N) ((N : ℤ) + k).toNat := by
        rw [← Nat.choose_symm (by omega : ((t + 3 : ℕ) + -k).toNat ≤ 2 * (t + 3))]
        congr 1; omega
      have h2N_eq : 2 * N = 2 * (t + 3) := rfl
      have hN_eq : N = t + 3 := rfl
      have htoNat : ((N : ℤ) + k).toNat = ((t + 3 : ℕ) + k).toNat := rfl
      rw [hchoose_symm, htoNat, h2N_eq, hN_eq]
      set Ck : ℝ := (Nat.choose (2 * (t + 3)) ((t + 3 : ℕ) + k).toNat : ℝ)
      have hQ := hQ_poly (k : ℝ)
      have hvanish : (-(k : ℝ) + (t + 1 : ℝ)) * (-(k : ℝ) + (t + 2 : ℝ)) *
          (-(k : ℝ) + (t + 3 : ℝ)) = 0 := by
        have hcases : k = (t + 1 : ℕ) ∨ k = (t + 2 : ℕ) ∨ k = (t + 3 : ℕ) := by omega
        rcases hcases with rfl | rfl | rfl <;> · push_cast; ring
      rw [hvanish, zero_pow (by norm_num), sub_zero] at hQ
      have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      have hC_ne2 : (Nat.choose (2 * (t + 3)) (t + 3) : ℝ) ≠ 0 := hC_ne
      have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
      have ht2 : (t : ℝ) + 2 ≠ 0 := by positivity
      have ht3 : (t : ℝ) + 3 ≠ 0 := by positivity
      have hP_def : P_fac = ((t : ℝ) + 1) * ((t : ℝ) + 2) * ((t : ℝ) + 3) := rfl
      push_cast
      rw [hP_def]
      clear_value Ck q₀ q₁ q₂
      field_simp [ht1, ht2, ht3, hC_ne2, hk_ne]
      linear_combination Ck ^ 2 * hQ
    have hRHS_expand :
        ((-1 : ℝ) ^ N / (P_fac ^ 2 * (Nat.choose (2 * N) N : ℝ) ^ 2)) *
          (q₀ * momentEven N 0 + q₁ * momentEven N 1 + q₂ * momentEven N 2) =
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ((-1 : ℝ) ^ k.natAbs / (P_fac ^ 2 * (Nat.choose (2 * N) N : ℝ) ^ 2)) *
            ((Nat.choose (2 * N) ((N : ℤ) + k).toNat : ℝ) ^ 2) *
            (q₀ + q₁ * (k : ℝ) ^ 2 + q₂ * (k : ℝ) ^ 4) := by
      simp only [momentEven]
      have hcomb :
          q₀ * (∑ j ∈ Finset.range (2 * N + 1),
            (-1 : ℝ) ^ j * ((Nat.choose (2 * N) j : ℝ) ^ 2) * ((j : ℝ) - (N : ℝ)) ^ (2 * 0)) +
          q₁ * (∑ j ∈ Finset.range (2 * N + 1),
            (-1 : ℝ) ^ j * ((Nat.choose (2 * N) j : ℝ) ^ 2) * ((j : ℝ) - (N : ℝ)) ^ (2 * 1)) +
          q₂ * (∑ j ∈ Finset.range (2 * N + 1),
            (-1 : ℝ) ^ j * ((Nat.choose (2 * N) j : ℝ) ^ 2) * ((j : ℝ) - (N : ℝ)) ^ (2 * 2)) =
          ∑ j ∈ Finset.range (2 * N + 1),
            (-1 : ℝ) ^ j * ((Nat.choose (2 * N) j : ℝ) ^ 2) *
              (q₀ + q₁ * ((j : ℝ) - (N : ℝ)) ^ 2 + q₂ * ((j : ℝ) - (N : ℝ)) ^ 4) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hcomb, Finset.mul_sum]
      refine Finset.sum_bij (fun j _ ↦ (j : ℤ) - (N : ℤ))
        (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
        (fun j₁ _ j₂ _ hEq ↦ by omega)
        (fun k hk ↦ by
          rw [Finset.mem_Icc] at hk
          exact ⟨((N : ℤ) + k).toNat, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun j hj ↦ by
          rw [Finset.mem_range] at hj
          have htoNat : ((N : ℤ) + ((j : ℤ) - (N : ℤ))).toNat = j := by omega
          have hsign := neg_one_pow_natAbs_eq N (by omega : -(N : ℤ) ≤ (j : ℤ) - (N : ℤ))
          rw [htoNat] at hsign
          have hcast : (((j : ℤ) - (N : ℤ) : ℤ) : ℝ) = (j : ℝ) - (N : ℝ) := by push_cast; ring
          rw [htoNat, hcast, hsign]
          ring)
    have hRHS_split :
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ((-1 : ℝ) ^ k.natAbs / (P_fac ^ 2 * (Nat.choose (2 * N) N : ℝ) ^ 2)) *
            ((Nat.choose (2 * N) ((N : ℤ) + k).toNat : ℝ) ^ 2) *
            (q₀ + q₁ * (k : ℝ) ^ 2 + q₂ * (k : ℝ) ^ 4) =
        (hvNodeWeight (t + 3) t (t + 3) t 0 * (-1 : ℝ) ^ (0 : ℤ).natAbs) +
        (∑ k ∈ Finset.Icc 1 (t : ℤ),
          (2 * (-1 : ℝ) ^ k.natAbs / (P_fac ^ 2 * (Nat.choose (2 * N) N : ℝ) ^ 2)) *
            ((Nat.choose (2 * N) ((N : ℤ) + k).toNat : ℝ) ^ 2) *
            (q₀ + q₁ * (k : ℝ) ^ 2 + q₂ * (k : ℝ) ^ 4)) +
        (∑ k ∈ Finset.Icc ((t + 1 : ℕ) : ℤ) (N : ℤ),
          (2 * (-1 : ℝ) ^ k.natAbs / (P_fac ^ 2 * (Nat.choose (2 * N) N : ℝ) ^ 2)) *
            ((Nat.choose (2 * N) ((N : ℤ) + k).toNat : ℝ) ^ 2) *
            (q₀ + q₁ * (k : ℝ) ^ 2 + q₂ * (k : ℝ) ^ 4)) := by
      have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [← Finset.add_sum_erase (Finset.Icc (-(N : ℤ)) (N : ℤ)) _ h0_mem]
      have h0_eq :
          ((-1 : ℝ) ^ (0 : ℤ).natAbs / (P_fac ^ 2 * (Nat.choose (2 * N) N : ℝ) ^ 2)) *
            ((Nat.choose (2 * N) ((N : ℤ) + 0).toNat : ℝ) ^ 2) *
            (q₀ + q₁ * ((0 : ℤ) : ℝ) ^ 2 + q₂ * ((0 : ℤ) : ℝ) ^ 4) =
          hvNodeWeight (t + 3) t (t + 3) t 0 * (-1 : ℝ) ^ (0 : ℤ).natAbs := by
        rw [hvNodeWeight_zero]
        have htoNat0 : ((N : ℤ) + (0 : ℤ)).toNat = N := by omega
        rw [htoNat0]
        simp only [q₀, Int.natAbs_zero, pow_zero, Int.cast_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
        change (1 / (P_fac ^ 2 * (Nat.choose (2 * N) N : ℝ) ^ 2)) *
            ((Nat.choose (2 * N) N : ℝ) ^ 2) * (4 * P_fac ^ 2 * ζ₀) =
          2 * (ζ₀ + ζ₀) * 1
        field_simp [hP_ne, hC_ne]
        ring
      have herase_eq : (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0 =
          Finset.Icc (-(N : ℤ)) (-1) ∪ Finset.Icc 1 (N : ℤ) := by
        ext k; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union]; omega
      have herase_disj : Disjoint (Finset.Icc (-(N : ℤ)) (-1)) (Finset.Icc 1 (N : ℤ)) :=
        Finset.disjoint_left.mpr fun k h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
      have hneg_bij :
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (-1),
            ((-1 : ℝ) ^ k.natAbs / (P_fac ^ 2 * (Nat.choose (2 * N) N : ℝ) ^ 2)) *
              ((Nat.choose (2 * N) ((N : ℤ) + k).toNat : ℝ) ^ 2) *
              (q₀ + q₁ * (k : ℝ) ^ 2 + q₂ * (k : ℝ) ^ 4) =
          ∑ k ∈ Finset.Icc 1 (N : ℤ),
            ((-1 : ℝ) ^ k.natAbs / (P_fac ^ 2 * (Nat.choose (2 * N) N : ℝ) ^ 2)) *
              ((Nat.choose (2 * N) ((N : ℤ) + k).toNat : ℝ) ^ 2) *
              (q₀ + q₁ * (k : ℝ) ^ 2 + q₂ * (k : ℝ) ^ 4) := by
        refine Finset.sum_bij (fun k _ ↦ -k)
          (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
          (fun k₁ _ k₂ _ hEq ↦ by omega)
          (fun k hk ↦ by
            rw [Finset.mem_Icc] at hk
            exact ⟨-k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
          (fun k hk ↦ by
            rw [Finset.mem_Icc] at hk
            have hsymm : Nat.choose (2 * N) ((N : ℤ) + k).toNat =
                Nat.choose (2 * N) ((N : ℤ) + -k).toNat := by
              rw [← Nat.choose_symm (by omega : ((N : ℤ) + k).toNat ≤ 2 * N)]
              congr 1; omega
            rw [hsymm, Int.natAbs_neg, Int.cast_neg]
            ring)
      have hpos_split : Finset.Icc 1 (N : ℤ) =
          Finset.Icc 1 (t : ℤ) ∪ Finset.Icc ((t + 1 : ℕ) : ℤ) (N : ℤ) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hpos_disj :
          Disjoint (Finset.Icc 1 (t : ℤ)) (Finset.Icc ((t + 1 : ℕ) : ℤ) (N : ℤ)) :=
        Finset.disjoint_left.mpr fun k h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
      rw [h0_eq, herase_eq, Finset.sum_union herase_disj, hneg_bij, ← two_mul,
        hpos_split, Finset.sum_union hpos_disj, mul_add, Finset.mul_sum, Finset.mul_sum,
        ← add_assoc]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      · refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hRHS_expand, hRHS_split]
    have hsum_a :
        (∑ k ∈ Finset.Icc (-(t : ℤ)) (-1),
          hvNodeWeight (t + 3) t (t + 3) t k * (-1 : ℝ) ^ k.natAbs) +
        (∑ k ∈ Finset.Icc 1 (t : ℤ),
          hvNodeWeight (t + 3) t (t + 3) t k * (-1 : ℝ) ^ k.natAbs) =
        ∑ k ∈ Finset.Icc 1 (t : ℤ),
          (2 * (-1 : ℝ) ^ k.natAbs / (P_fac ^ 2 * (Nat.choose (2 * N) N : ℝ) ^ 2)) *
            ((Nat.choose (2 * N) ((N : ℤ) + k).toNat : ℝ) ^ 2) *
            (q₀ + q₁ * (k : ℝ) ^ 2 + q₂ * (k : ℝ) ^ 4) := by
      rw [hpair_pos]
      exact Finset.sum_congr rfl hpair_term
    have hsum_b :
        ∑ k ∈ Finset.Icc (-((t + 3 : ℕ) : ℤ)) (-((t + 1 : ℕ) : ℤ)),
          hvNodeWeight (t + 3) t (t + 3) t k * (-1 : ℝ) ^ k.natAbs =
        ∑ k ∈ Finset.Icc ((t + 1 : ℕ) : ℤ) (N : ℤ),
          (2 * (-1 : ℝ) ^ k.natAbs / (P_fac ^ 2 * (Nat.choose (2 * N) N : ℝ) ^ 2)) *
            ((Nat.choose (2 * N) ((N : ℤ) + k).toNat : ℝ) ^ 2) *
            (q₀ + q₁ * (k : ℝ) ^ 2 + q₂ * (k : ℝ) ^ 4) := by
      rw [htail_bij]
      exact Finset.sum_congr rfl htail_term
    linear_combination hsum_a + hsum_b
  have hm0 : momentEven N 0 = (-1 : ℝ) ^ N * (Nat.choose (2 * N) N : ℝ) := momentEven_zero N
  have hch_rel1 : (Nat.choose (2 * N - 1) (N - 1) : ℝ) =
      (1 / 2 : ℝ) * (Nat.choose (2 * N) N : ℝ) := by
    have hcast := nat_mul_choose_cast (by change 1 ≤ t + 3; omega : 1 ≤ N)
      (by change t + 3 ≤ 2 * (t + 3); omega : N ≤ 2 * N)
    push_cast at hcast
    have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by change t + 3 ≠ 0; omega : N ≠ 0)
    have hmul : (N : ℝ) * (Nat.choose (2 * N) N : ℝ) =
        (N : ℝ) * (2 * (Nat.choose (2 * N - 1) (N - 1) : ℝ)) := by
      linear_combination hcast
    have hdiv := mul_left_cancel₀ hN_ne hmul
    linear_combination -1 / 2 * hdiv
  have hch_rel2 : (Nat.choose (2 * N - 2) (N - 2) : ℝ) =
      (((N - 1 : ℕ) : ℝ) / (2 * ((2 * N - 1 : ℕ) : ℝ))) * (Nat.choose (2 * N) N : ℝ) := by
    have hcast := nat_mul_choose_cast (by change 1 ≤ t + 3 - 1; omega : 1 ≤ N - 1)
      (by change t + 3 - 1 ≤ 2 * (t + 3) - 1; omega : N - 1 ≤ 2 * N - 1)
    rw [show 2 * N - 1 - 1 = 2 * N - 2 by omega, show N - 1 - 1 = N - 2 by omega,
      hch_rel1] at hcast
    have h2N1_ne : ((2 * N - 1 : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (by change 2 * (t + 3) - 1 ≠ 0; omega)
    field_simp [h2N1_ne]
    linarith
  have hm1 : momentEven N 1 = (-1 : ℝ) ^ N * (Nat.choose (2 * N) N : ℝ) * (-(N : ℝ) ^ 2) := by
    rw [momentEven_one N (by change 1 ≤ t + 3; omega), hm0, hch_rel1]
    ring
  have hm2 : momentEven N 2 =
      (-1 : ℝ) ^ N * (Nat.choose (2 * N) N : ℝ) * ((N : ℝ) ^ 3 * ((N : ℝ) - 2)) := by
    rw [momentEven_two N (by change 2 ≤ t + 3; omega), hm0, hm1, hch_rel2]
    have hN1_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    have h2N1_cast : ((2 * N - 1 : ℕ) : ℝ) = 2 * (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * N)]; push_cast; ring
    have h2N1_ne : 2 * (N : ℝ) - 1 ≠ 0 := by
      rw [← h2N1_cast]
      exact_mod_cast (by change 2 * (t + 3) - 1 ≠ 0; omega)
    rw [hN1_cast, h2N1_cast]
    field_simp [h2N1_ne]
    ring
  have hsignN : (-1 : ℝ) ^ N * (-1 : ℝ) ^ N = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  have hre_eq :
      (hvSymbolH (t + 3) t (t + 3) t Real.pi).re =
      -(8 / ((t : ℝ) + 1)) *
        (2 + 3 / ((t : ℝ) + 1) + 1 / ((t : ℝ) + 2) + 1 / ((t : ℝ) + 3)) /
        ((Nat.choose (2 * t + 6) (t + 3) : ℝ)) := by
    rw [hre_sum, hm0, hm1, hm2]
    have hN_cast : (N : ℝ) = (t : ℝ) + 3 := by simp [N]
    have h2N_eq : 2 * N = 2 * t + 6 := by omega
    have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
    have ht2 : (t : ℝ) + 2 ≠ 0 := by positivity
    have ht3 : (t : ℝ) + 3 ≠ 0 := by positivity
    rw [h2N_eq]
    have hC_ne' : (Nat.choose (2 * t + 6) (t + 3) : ℝ) ≠ 0 := by
      simpa [N, h2N_eq] using hC_ne
    calc
      ((-1 : ℝ) ^ N / (P_fac ^ 2 * (Nat.choose (2 * t + 6) (t + 3) : ℝ) ^ 2)) *
          (q₀ * ((-1 : ℝ) ^ N * (Nat.choose (2 * t + 6) (t + 3) : ℝ)) +
            q₁ * ((-1 : ℝ) ^ N * (Nat.choose (2 * t + 6) (t + 3) : ℝ) * (-(N : ℝ) ^ 2)) +
            q₂ * ((-1 : ℝ) ^ N * (Nat.choose (2 * t + 6) (t + 3) : ℝ) *
              ((N : ℝ) ^ 3 * ((N : ℝ) - 2))))
          = ((-1 : ℝ) ^ N * (-1 : ℝ) ^ N) *
              ((q₀ - q₁ * (N : ℝ) ^ 2 + q₂ * (N : ℝ) ^ 3 * ((N : ℝ) - 2)) / P_fac ^ 2) /
              (Nat.choose (2 * t + 6) (t + 3) : ℝ) := by
            field_simp [hP_ne, hC_ne']
            ring
      _ = -(8 / ((t : ℝ) + 1)) *
            (2 + 3 / ((t : ℝ) + 1) + 1 / ((t : ℝ) + 2) + 1 / ((t : ℝ) + 3)) /
            ((Nat.choose (2 * t + 6) (t + 3) : ℝ)) := by
          rw [hsignN, one_mul, hN_cast]
          simp only [q₀, q₁, q₂, P_fac, hζ₀]
          field_simp [ht1, ht2, ht3, hC_ne']
          ring
  refine ⟨hre_eq, ?_⟩
  rw [hre_eq]
  have h1 : 0 < 8 / ((t : ℝ) + 1) := by positivity
  have h2 : 0 < 2 + 3 / ((t : ℝ) + 1) + 1 / ((t : ℝ) + 2) + 1 / ((t : ℝ) + 3) := by positivity
  have h3 : 0 < (Nat.choose (2 * t + 6) (t + 3) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : t + 3 ≤ 2 * t + 6)
  have hprod : 0 < (8 / ((t : ℝ) + 1)) *
      (2 + 3 / ((t : ℝ) + 1) + 1 / ((t : ℝ) + 2) + 1 / ((t : ℝ) + 3)) /
      ((Nat.choose (2 * t + 6) (t + 3) : ℝ)) := by positivity
  have hneg : -(8 / ((t : ℝ) + 1)) *
      (2 + 3 / ((t : ℝ) + 1) + 1 / ((t : ℝ) + 2) + 1 / ((t : ℝ) + 3)) /
      ((Nat.choose (2 * t + 6) (t + 3) : ℝ)) =
      -((8 / ((t : ℝ) + 1)) *
      (2 + 3 / ((t : ℝ) + 1) + 1 / ((t : ℝ) + 2) + 1 / ((t : ℝ) + 3)) /
      ((Nat.choose (2 * t + 6) (t + 3) : ℝ))) := by ring
  rw [hneg]
  linarith

/-- Unconditional trace instability of conservative HWENO on stencil `(t + 3, t)`:
`(hwenoTraceSymbol (t + 3) t Real.pi).re < 0` for all `t : ℕ`. -/
theorem hwenoTraceSymbol_re_pi_neg (t : ℕ) :
    (hwenoTraceSymbol (t + 3) t Real.pi).re < 0 := by
  rw [hwenoTraceSymbol_eq, Complex.sub_re, Complex.add_re, Complex.mul_re]
  have h2re : (2 : ℂ).re = 2 := rfl
  have h2im : (2 : ℂ).im = 0 := rfl
  rw [h2re, h2im, zero_mul, sub_zero, Complex.re_sum]
  have hterm1 :
      ∑ k ∈ Finset.Icc (-((t + 3 : ℕ) : ℤ)) (t : ℤ),
        ((hwenoWeight (t + 3) t k * stencilHarmonicDiff (t + 3) t k : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * Real.pi)).re =
      ∑ k ∈ Finset.Icc (-((t + 3 : ℕ) : ℤ)) (t : ℤ),
        (-1 : ℝ) ^ k.natAbs * hwenoWeight (t + 3) t k * stencilHarmonicDiff (t + 3) t k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.ofReal_mul, re_mul_exp_int_pi]
    ring
  have hterm3 :
      (hvSymbolH (t + 3) t (t + 3) t 0 *
        ∑ k ∈ Finset.Icc (-((t + 3 : ℕ) : ℤ)) (t : ℤ),
          (hwenoWeight (t + 3) t k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * Real.pi)).re = 0 := by
    have hsum_real :
        (∑ k ∈ Finset.Icc (-((t + 3 : ℕ) : ℤ)) (t : ℤ),
          (hwenoWeight (t + 3) t k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * Real.pi)) = 0 := by
      have harg_eq : ∀ k : ℤ,
          (hwenoWeight (t + 3) t k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * Real.pi) =
          ((-1 : ℝ) ^ k.natAbs * hwenoWeight (t + 3) t k : ℝ) := by
        intro k
        have harg : Complex.I * (k : ℂ) * (Real.pi : ℂ) =
            (((k : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        have hsin : Real.sin ((k : ℝ) * Real.pi) = 0 := by
          rcases lt_or_ge k 0 with hk | hk
          · have hnat : (k.natAbs : ℝ) = -(k : ℝ) := by
              rw [int_natAbs_cast_hweno, abs_of_neg (Int.cast_lt_zero.mpr hk)]
            rw [show (k : ℝ) * Real.pi = -((k.natAbs : ℝ) * Real.pi) by rw [hnat]; ring,
              Real.sin_neg, Real.sin_nat_mul_pi, neg_zero]
          · have hnat : (k.natAbs : ℝ) = (k : ℝ) := by
              rw [int_natAbs_cast_hweno, abs_of_nonneg (Int.cast_nonneg_iff.mpr hk)]
            rw [← hnat, Real.sin_nat_mul_pi]
        rw [hsin, Complex.ofReal_zero, zero_mul, add_zero, cos_int_mul_pi]
        push_cast
        ring
      rw [Finset.sum_congr rfl fun k _ ↦ harg_eq k, ← Complex.ofReal_sum,
        sum_alternating_hwenoWeight_upwind_eq_zero, Complex.ofReal_zero]
    rw [hsum_real, mul_zero, Complex.zero_re]
  have h1_neg := (sum_alternating_hwenoWeight_mul_harmonic_upwind t).2
  have h2_neg := (hvSymbolH_upwind_pi_re t).2
  linarith

end HWENOInstability

end Papers.arxiv_2505_05792
