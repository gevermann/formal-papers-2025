module

/- Source paper attribution (adapted work):
   Title: A Front Fixing Crank-Nicolson Finite Deference for the American Put Options Model
   Creators: Z. I. Ali, M. A. Abebe
   Source: arXiv:2512.06214 (2025-12-05), https://arxiv.org/abs/2512.06214
   Copyright: Copyright © 2025 Z. I. Ali, M. A. Abebe
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work. -/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2512_06214.CrankNicolsonScheme

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Von Neumann Stability Analysis (Section 4.2)

Formalization of Section 4.2 (Theorem 4.2) of Z. I. Ali and M. A. Abebe,
*A Front Fixing Crank-Nicolson Finite Deference for the American Put Options Model*
(`arXiv:2512.06214`, `cranck_Minyahil_30_07_2023_Final.tex`,
lines 675–761), including both the disproof of unconditional stability for the printed scheme
`\eqref{13b}` and the complete proof of unconditional complex Von Neumann stability for the
$t_{n+1}$-shifted implicit Crank–Nicolson scheme:

1. **Unconditional checkerboard instability of printed `\eqref{13b}` and `\eqref{13a}`**:
   - `printedCharPoly13b`, `printedCharPoly13b_at_neg_one`,
     `printedScheme13b_unconditional_instability`, `printedScheme13b_interior_instability`: for
     ALL valid `BlackScholesParams`, `α ∈ (0, 1)`, `Δy > 0`, `Δτ > 0`, the checkerboard Fourier
     mode `θ = π` admits a real amplification factor `λ < -1` (`1 < |λ|^n` for `n ≥ 1`) solving
     `\eqref{13b}` and `\eqref{13a}` at `n = 1` for every `m ≥ 1`, refuting printed Theorem 4.2.
2. **Unconditional complex Schur–Von Neumann stability of the $t_{n+1}$-shifted implicit scheme**:
   - `correctedCN_step0_norm_lt_one`, `correctedCN_transfer_elimination`,
     `correctedCN_charEq_norm_lt_one`, `fourierSymbol`, `fourierSymbol_re_eq`,
     `correctedCN_fourier_stable`, and `correctedCN_fourier_stable_witness`: memory-elimination
     reduction to `q * λ * (λ - 1) = Z * (λ + 1) * (λ - q)` and unconditional `‖λ‖ < 1` at both
     `n = 0` and `n ≥ 1` for all steps `Δy, Δτ > 0` and all non-trivial spatial modes `θ`.
3. **End-to-end discrete Fourier-mode reduction and decay**:
   - `correctedCNWeightedLHSℂ`, `cnWeightedRHSℂ`, `correctedCN_spatial_mode_transfer`,
     `correctedCN_spatial_mode_tendsto_zero`, `correctedCN_fourier_mode_step0_eq`,
     `correctedCN_fourier_mode_transfer_eq`, `correctedCN_fourier_mode_eq`,
     `correctedCN_fourier_mode_norm_lt_one`, and `correctedCN_fourier_mode_witness`: connects
     the complexified interior scheme equation on spatial Fourier modes directly to
     `fourierSymbol`, `correctedCN_transfer_elimination`, exponential decay `v n m → 0`, and
     `‖lam‖ < 1`.

## Source correspondence

- `cranck_Minyahil_30_07_2023_Final.tex`:
  - Section 4.2, Theorem 4.2 (lines 675–761): `printedCharPoly13b`,
    `printedScheme13b_unconditional_instability`, `printedScheme13b_interior_instability`,
    `correctedCN_step0_norm_lt_one`, `correctedCN_transfer_elimination`,
    `correctedCN_charEq_norm_lt_one`, `fourierSymbol_re_eq`, `correctedCN_fourier_stable`,
    `correctedCN_fourier_stable_witness`, `correctedCN_spatial_mode_transfer`,
    `correctedCN_spatial_mode_tendsto_zero`, `correctedCN_fourier_mode_step0_eq`,
    `correctedCN_fourier_mode_transfer_eq`, `correctedCN_fourier_mode_eq`,
    `correctedCN_fourier_mode_norm_lt_one`.

## Formalization Notes

- In Section 4.2 (lines 681–761), printed `\eqref{13b}` is unconditionally unstable (`λ < -1` for
  all `Δy, Δτ > 0` at `θ = π`), while the Von Neumann reduction `\eqref{stt}` falsely assumes
  `λ ∈ ℝ` and separates the nonzero `i sin(b Δy)` term to zero; unconditional stability `‖λ‖ < 1`
  holds for the $t_{n+1}$-shifted implicit scheme without assuming `r = σ²/2 + X_f' / X_f`.
  See `Papers/arxiv_2512_06214/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2512_06214

noncomputable section

/-! ### 1. Disproof of Printed Theorem 4.2 on `\eqref{13b}` -/
/-- Characteristic quadratic polynomial `w * λ^2 + (w + q) * λ - q` for the checkerboard Fourier
mode `v_n^m = λ^n (-1)^m` of the printed scheme `\eqref{13b}` at time step `n = 1` with `X_f ≡ 1`,
where `w = (schemeWeight α Δτ / 2) * (2 * p.σ ^ 2 / Δy ^ 2 + p.r) > 0` and
`q = exp (-(α / (1 - α)) * Δτ) > 0`. -/
def printedCharPoly13b (p : BlackScholesParams) (α Δy Δτ lam : ℝ) : ℝ :=
  let w := (schemeWeight α Δτ / 2) * (2 * p.σ ^ 2 / Δy ^ 2 + p.r)
  let q := Real.exp (-(α / (1 - α)) * Δτ)
  w * lam ^ 2 + (w + q) * lam - q
private lemma printedCharPoly13b_def (p : BlackScholesParams) (α Δy Δτ lam : ℝ) :
    printedCharPoly13b p α Δy Δτ lam =
      let w := (schemeWeight α Δτ / 2) * (2 * p.σ ^ 2 / Δy ^ 2 + p.r)
      let q := Real.exp (-(α / (1 - α)) * Δτ)
      w * lam ^ 2 + (w + q) * lam - q := rfl
lemma printedCharPoly13b_at_neg_one (p : BlackScholesParams) (α Δy Δτ : ℝ) :
    printedCharPoly13b p α Δy Δτ (-1) = -2 * Real.exp (-(α / (1 - α)) * Δτ) := by
  rw [printedCharPoly13b_def]
  ring

/-- **Disproof of printed Theorem 4.2 (Section 4.2, lines 681–761)**: for ALL valid model
parameters `p : BlackScholesParams`, ALL `α ∈ (0, 1)`, and ALL step sizes `Δy > 0` and `Δτ > 0`,
there exists a real amplification factor `lam < -1` (`|lam| > 1`) such that the checkerboard
Fourier mode `v n m := lam ^ n * (-1 : ℝ) ^ m` satisfies the printed interior scheme `\eqref{13b}`
at `n = 1` (with `X_f ≡ 1`) for EVERY `m ≥ 1` while growing strictly exponentially (`|lam| > 1`). -/
theorem printedScheme13b_unconditional_instability (p : BlackScholesParams) {α Δy Δτ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΔy : 0 < Δy) (hΔτ : 0 < Δτ) :
    ∃ lam : ℝ, lam < -1 ∧
      let v : ℕ → ℕ → ℝ := fun n m ↦ lam ^ n * (-1 : ℝ) ^ m
      ∀ m : ℕ, 1 ≤ m → cnWeightedLHS α Δτ v 1 m = cnWeightedRHS p α Δy Δτ 1 1 v 1 m := by
  set w : ℝ := (schemeWeight α Δτ / 2) * (2 * p.σ ^ 2 / Δy ^ 2 + p.r)
  set q : ℝ := Real.exp (-(α / (1 - α)) * Δτ)
  have hw_pos : 0 < w := by
    have hsw : 0 < schemeWeight α Δτ := schemeWeight_pos hα0 hα1 hΔτ
    have h1 : 0 < 2 * p.σ ^ 2 / Δy ^ 2 + p.r :=
      add_pos_of_pos_of_nonneg (div_pos (mul_pos (by norm_num) (sq_pos_of_pos p.hσ))
        (sq_pos_of_pos hΔy)) p.hr
    exact mul_pos (div_pos hsw (by norm_num)) h1
  have hq_pos : 0 < q := Real.exp_pos _
  have hdisc_pos : 0 < (w + q) ^ 2 + 4 * w * q := by positivity
  set disc := Real.sqrt ((w + q) ^ 2 + 4 * w * q)
  have hdisc_sq : disc ^ 2 = (w + q) ^ 2 + 4 * w * q := Real.sq_sqrt hdisc_pos.le
  have hdisc_gt : w + q < disc := by
    have h1 : (w + q) ^ 2 < disc ^ 2 := by rw [hdisc_sq]; linarith [mul_pos hw_pos hq_pos]
    have hd_pos : 0 < disc := Real.sqrt_pos.mpr hdisc_pos
    nlinarith
  set lam : ℝ := (-(w + q) - disc) / (2 * w)
  have hlam_lt : lam < -1 := by
    have h2w : 0 < 2 * w := by linarith
    change (-(w + q) - disc) / (2 * w) < -1
    rw [div_lt_iff₀ h2w]
    nlinarith [hdisc_gt, hq_pos]
  refine ⟨lam, hlam_lt, ?_⟩
  intro v m hm
  have hquad : w * lam ^ 2 + (w + q) * lam - q = 0 := by
    have hw_ne : w ≠ 0 := hw_pos.ne'
    dsimp only [lam]
    have hcalc : w * ((-(w + q) - disc) / (2 * w)) ^ 2 +
        (w + q) * ((-(w + q) - disc) / (2 * w)) - q =
        (disc ^ 2 - ((w + q) ^ 2 + 4 * w * q)) / (4 * w) := by
      field_simp [hw_ne]
      ring
    rw [hcalc, hdisc_sq, sub_self, zero_div]
  have hlhs : cnWeightedLHS α Δτ v 1 m = (lam - 1) * (-1 : ℝ) ^ m * q := by
    rw [cnWeightedLHS_def]
    simp only [Finset.Icc_self, Finset.sum_singleton]
    dsimp only [v, q]
    ring_nf
  have hrhs : cnWeightedRHS p α Δy Δτ 1 1 v 1 m = (-w * (lam + 1)) * lam * (-1 : ℝ) ^ m := by
    rw [cnWeightedRHS_def]
    have hm_sub : m - 1 + 1 = m := by omega
    have hm1 : (-1 : ℝ) ^ (m + 1) = -(-1 : ℝ) ^ m := by rw [pow_succ]; ring
    have hm_1 : (-1 : ℝ) ^ (m - 1) = -(-1 : ℝ) ^ m := by
      have hpow : (-1 : ℝ) ^ m = (-1 : ℝ) ^ (m - 1) * (-1 : ℝ) := by
        calc (-1 : ℝ) ^ m = (-1 : ℝ) ^ (m - 1 + 1) := by rw [hm_sub]
          _ = (-1 : ℝ) ^ (m - 1) * (-1 : ℝ) := pow_succ _ _
      linarith
    have hsum : coeffA p α Δy Δτ 1 1 - coeffB p α Δy Δτ + coeffC p α Δy Δτ 1 1 = w := by
      rw [coeffA_def, coeffB_def, coeffC_def]
      dsimp only [w]
      ring
    dsimp only [v]
    rw [hm1, hm_1]
    calc coeffA p α Δy Δτ 1 1 * (lam ^ (1 + 1) * -(-1 : ℝ) ^ m) +
          coeffB p α Δy Δτ * (lam ^ (1 + 1) * (-1 : ℝ) ^ m) +
          coeffC p α Δy Δτ 1 1 * (lam ^ (1 + 1) * -(-1 : ℝ) ^ m) +
          coeffA p α Δy Δτ 1 1 * (lam ^ 1 * -(-1 : ℝ) ^ m) +
          coeffB p α Δy Δτ * (lam ^ 1 * (-1 : ℝ) ^ m) +
          coeffC p α Δy Δτ 1 1 * (lam ^ 1 * -(-1 : ℝ) ^ m)
        = -(coeffA p α Δy Δτ 1 1 - coeffB p α Δy Δτ + coeffC p α Δy Δτ 1 1) *
            (lam + 1) * lam * (-1 : ℝ) ^ m := by ring
      _ = (-w * (lam + 1)) * lam * (-1 : ℝ) ^ m := by rw [hsum]
  rw [hlhs, hrhs]
  have hid : (lam - 1) * (-1 : ℝ) ^ m * q - (-w * (lam + 1)) * lam * (-1 : ℝ) ^ m =
      (w * lam ^ 2 + (w + q) * lam - q) * (-1 : ℝ) ^ m := by ring
  linarith [congr_arg (fun z ↦ z * (-1 : ℝ) ^ m) hquad]

/-- **Interior-equation disproof of printed Theorem 4.2 (`\eqref{13a}` and `\eqref{13b}`)**:
for ALL `p : BlackScholesParams`, `α ∈ (0, 1)`, `Δy > 0`, and `Δτ > 0`, there exists a real
checkerboard amplification factor `lam < -1` such that `v n m := lam ^ n * (-1 : ℝ) ^ m` solves
both `\eqref{13b}` (`cnWeightedLHS = cnWeightedRHS`) and `\eqref{13a}`
(`cnInteriorLHS = cnSpatialHalfAvg`) at `n = 1` for every `m ≥ 1`, while growing exponentially
(`1 < |lam| ^ n` for every `n ≥ 1`). -/
theorem printedScheme13b_interior_instability (p : BlackScholesParams) {α Δy Δτ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΔy : 0 < Δy) (hΔτ : 0 < Δτ) :
    ∃ lam : ℝ, lam < -1 ∧ (∀ n : ℕ, 1 ≤ n → 1 < |lam| ^ n) ∧
      let v : ℕ → ℕ → ℝ := fun n m ↦ lam ^ n * (-1 : ℝ) ^ m
      ∀ m : ℕ, 1 ≤ m →
        cnInteriorLHS α Δτ v 1 m = cnSpatialHalfAvg p Δy Δτ 1 1 v 1 m ∧
          cnWeightedLHS α Δτ v 1 m = cnWeightedRHS p α Δy Δτ 1 1 v 1 m := by
  obtain ⟨lam, hlam, h13b⟩ := printedScheme13b_unconditional_instability p hα0 hα1 hΔy hΔτ
  have habs : 1 < |lam| := by rw [lt_abs]; right; linarith
  refine ⟨lam, hlam, fun n hn ↦ one_lt_pow₀ habs (by omega), fun m hm ↦ ?_⟩
  have hwt := h13b m hm
  exact ⟨(cnInteriorEq_iff_weightedEq p hα0 hα1 hΔτ 1 1 _ 1 m).mpr hwt, hwt⟩

/-! ### 2. Unconditional Von Neumann Stability of the $t_{n+1}$-Shifted Implicit Scheme -/

/-- Initial-step (`n = 0`) Von Neumann stability of the $t_{n+1}$-shifted implicit Crank–Nicolson
scheme: for `0 < q` and any complex spatial Fourier symbol `Z : ℂ` with `Z.re < 0`,
`(q : ℂ) - Z ≠ 0` and `‖((q : ℂ) + Z) / ((q : ℂ) - Z)‖ < 1`. -/
theorem correctedCN_step0_norm_lt_one {q : ℝ} (hq : 0 < q) {Z : ℂ} (hZ : Z.re < 0) :
    (q : ℂ) - Z ≠ 0 ∧ ‖((q : ℂ) + Z) / ((q : ℂ) - Z)‖ < 1 := by
  have hdiff : ((q : ℂ) - Z).re = q - Z.re := by simp
  have hre_pos : 0 < ((q : ℂ) - Z).re := by linarith
  have hden_ne : (q : ℂ) - Z ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hre_pos
    exact lt_irrefl _ hre_pos
  refine ⟨hden_ne, ?_⟩
  rw [Complex.norm_div, div_lt_one (norm_pos_iff.mpr hden_ne)]
  have hsq : ‖(q : ℂ) + Z‖ ^ 2 < ‖(q : ℂ) - Z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im]
    nlinarith
  nlinarith [norm_nonneg ((q : ℂ) + Z), norm_nonneg ((q : ℂ) - Z)]

private lemma expMemorySum_succ (q : ℂ) (u : ℕ → ℂ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 (n + 2), (u (n + 3 - k) - u (n + 2 - k)) * q ^ k =
      (u (n + 2) - u (n + 1)) * q +
        q * ∑ j ∈ Finset.Icc 1 (n + 1), (u (n + 2 - j) - u (n + 1 - j)) * q ^ j := by
  have hsplit : Finset.Icc 1 (n + 2) = insert 1 (Finset.Icc 2 (n + 2)) := by
    ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp), show n + 3 - 1 = n + 2 by omega,
    show n + 2 - 1 = n + 1 by omega, pow_one]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun k _ ↦ k - 1) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
    (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by rw [Finset.mem_Icc] at hj; omega,
      by rw [Finset.mem_Icc] at hj; omega⟩, by omega⟩) (fun k hk ↦ ?_)
  · rw [Finset.mem_Icc] at hk ⊢; omega
  · rw [Finset.mem_Icc] at hk₁ hk₂; omega
  · rw [Finset.mem_Icc] at hk
    have hk_eq : k = (k - 1) + 1 := by omega
    have hn2 : n + 2 - (k - 1) = n + 3 - k := by omega
    have hn1 : n + 1 - (k - 1) = n + 2 - k := by omega
    rw [hn2, hn1]
    conv_lhs => rhs; rw [hk_eq, pow_succ]
    ring

/-- **Exact memory-elimination transfer identity for the $t_{n+1}$-shifted implicit scheme**:
any complex sequence `u : ℕ → ℂ` solving the discrete exponential-memory step equation
`∑ k ∈ Finset.Icc 1 (n + 1), (u (n + 2 - k) - u (n + 1 - k)) * q ^ k = Z * (u (n + 1) + u n)`
for all `n : ℕ` satisfies the two-step rational recurrence
`q * (u (n + 2) - u (n + 1)) = Z * ((u (n + 2) + u (n + 1)) - q * (u (n + 1) + u n))`,
and for `u n = lam ^ n` yields `q * lam * (lam - 1) = Z * (lam + 1) * (lam - q)`. -/
theorem correctedCN_transfer_elimination (q Z : ℂ) :
    (∀ u : ℕ → ℂ,
      (∀ n : ℕ,
        ∑ k ∈ Finset.Icc 1 (n + 1), (u (n + 2 - k) - u (n + 1 - k)) * q ^ k =
          Z * (u (n + 1) + u n)) →
      ∀ n : ℕ,
        q * (u (n + 2) - u (n + 1)) =
          Z * ((u (n + 2) + u (n + 1)) - q * (u (n + 1) + u n))) ∧
    (∀ lam : ℂ,
      (∀ n : ℕ,
        q * (lam ^ (n + 2) - lam ^ (n + 1)) =
          Z * ((lam ^ (n + 2) + lam ^ (n + 1)) - q * (lam ^ (n + 1) + lam ^ n))) →
      q * lam * (lam - 1) = Z * (lam + 1) * (lam - q)) := by
  refine ⟨fun u hu n ↦ ?_, fun lam hlam ↦ ?_⟩
  · have hshift := expMemorySum_succ q u n
    have hn1 := hu (n + 1)
    have hn0 := hu n
    rw [hshift, hn0] at hn1
    linear_combination hn1
  · have h0 := hlam 0
    simp only [pow_zero] at h0
    linear_combination h0

/-- **Core Schur–Von Neumann stability lemma for the $t_{n+1}$-shifted implicit scheme (repaired
Theorem 4.2)**: for ALL `0 < q < 1` (`q = exp (-(α / (1 - α)) * Δτ)`) and ANY complex Fourier
symbol `Z : ℂ` with negative real part `Z.re < 0` (regardless of `Z.im`), every complex root
`λ : ℂ` of the exact `n ≥ 1` one-step characteristic equation
`q * λ * (λ - 1) = Z * (λ + 1) * (λ - q)` satisfies `‖λ‖ < 1` strictly. -/
theorem correctedCN_charEq_norm_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {Z lam : ℂ} (hZ : Z.re < 0)
    (heq : (q : ℂ) * lam * (lam - 1) = Z * (lam + 1) * (lam - (q : ℂ))) :
    ‖lam‖ < 1 := by
  by_cases hlam0 : lam = 0
  · rw [hlam0, norm_zero]; exact one_pos
  have hnot_neg1 : lam + 1 ≠ 0 := by
    intro h0
    have hlam : lam = -1 := eq_neg_of_add_eq_zero_left h0
    rw [hlam] at heq
    have hleft : (q : ℂ) * (-1) * ((-1) - 1) = ((2 * q : ℝ) : ℂ) := by push_cast; ring
    have hright : Z * ((-1 : ℂ) + 1) * ((-1 : ℂ) - (q : ℂ)) = 0 := by ring
    rw [hleft, hright] at heq
    have h2q : ((2 * q : ℝ) : ℂ) = 0 ↔ (2 * q : ℝ) = 0 := Complex.ofReal_eq_zero
    linarith [h2q.mp heq]
  have hnot_q : lam - (q : ℂ) ≠ 0 := by
    intro h0
    have hlam : lam = (q : ℂ) := sub_eq_zero.mp h0
    rw [hlam] at heq
    have hright : Z * ((q : ℂ) + 1) * ((q : ℂ) - (q : ℂ)) = 0 := by ring
    rw [hright] at heq
    have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
    have hq1_ne : (q : ℂ) - 1 ≠ 0 := by
      have : (q : ℂ) - 1 = ((q - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this]
      exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hq1.ne)
    exact hq1_ne (mul_eq_zero.mp heq |>.resolve_left (mul_ne_zero hq_ne hq_ne))
  have hmul : (q : ℂ) * (lam * (lam - 1) * (starRingEnd ℂ lam + 1) *
      (starRingEnd ℂ lam - (q : ℂ))) =
      Z * ((lam + 1) * (starRingEnd ℂ lam + 1) *
        ((lam - (q : ℂ)) * (starRingEnd ℂ lam - (q : ℂ)))) := by
    calc (q : ℂ) * (lam * (lam - 1) * (starRingEnd ℂ lam + 1) * (starRingEnd ℂ lam - (q : ℂ)))
        = ((q : ℂ) * lam * (lam - 1)) * (starRingEnd ℂ lam + 1) *
            (starRingEnd ℂ lam - (q : ℂ)) := by ring
      _ = (Z * (lam + 1) * (lam - (q : ℂ))) * (starRingEnd ℂ lam + 1) *
            (starRingEnd ℂ lam - (q : ℂ)) := by rw [heq]
      _ = Z * ((lam + 1) * (starRingEnd ℂ lam + 1) *
            ((lam - (q : ℂ)) * (starRingEnd ℂ lam - (q : ℂ)))) := by ring
  have hre := congr_arg Complex.re hmul
  have hlhs_re : ((q : ℂ) * (lam * (lam - 1) * (starRingEnd ℂ lam + 1) *
      (starRingEnd ℂ lam - (q : ℂ)))).re =
      q * ((‖lam‖ ^ 2 - 1) * (‖lam‖ ^ 2 - q * lam.re) + 2 * q * lam.im ^ 2) := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
      Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hrhs_re : (Z * ((lam + 1) * (starRingEnd ℂ lam + 1) *
      ((lam - (q : ℂ)) * (starRingEnd ℂ lam - (q : ℂ))))).re =
      Z.re * (‖lam + 1‖ ^ 2 * ‖lam - (q : ℂ)‖ ^ 2) := by
    have ha : (lam + 1) * (starRingEnd ℂ lam + 1) = ((‖lam + 1‖ ^ 2 : ℝ) : ℂ) := by
      have : starRingEnd ℂ (lam + 1) = starRingEnd ℂ lam + 1 := by simp
      rw [← this, Complex.mul_conj']
      norm_cast
    have hb : (lam - (q : ℂ)) * (starRingEnd ℂ lam - (q : ℂ)) =
        ((‖lam - (q : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
      have : starRingEnd ℂ (lam - (q : ℂ)) = starRingEnd ℂ lam - (q : ℂ) := by simp
      rw [← this, Complex.mul_conj']
      norm_cast
    rw [ha, hb, ← Complex.ofReal_mul]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [hlhs_re, hrhs_re] at hre
  have hpos_rhs_fac : 0 < ‖lam + 1‖ ^ 2 * ‖lam - (q : ℂ)‖ ^ 2 :=
    mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hnot_neg1))
      (sq_pos_of_pos (norm_pos_iff.mpr hnot_q))
  have hrhs_neg : Z.re * (‖lam + 1‖ ^ 2 * ‖lam - (q : ℂ)‖ ^ 2) < 0 :=
    mul_neg_of_neg_of_pos hZ hpos_rhs_fac
  have hlhs_neg : q * ((‖lam‖ ^ 2 - 1) * (‖lam‖ ^ 2 - q * lam.re) + 2 * q * lam.im ^ 2) < 0 := by
    linarith
  have hinner_neg : (‖lam‖ ^ 2 - 1) * (‖lam‖ ^ 2 - q * lam.re) + 2 * q * lam.im ^ 2 < 0 := by
    nlinarith [hq0]
  by_contra hge
  push Not at hge
  have hnorm_sq_ge : 1 ≤ ‖lam‖ ^ 2 := by nlinarith
  have hre_le : lam.re ≤ ‖lam‖ := Complex.re_le_norm lam
  have hq_fac_pos : 0 < ‖lam‖ ^ 2 - q * lam.re := by
    have h1 : q * lam.re < ‖lam‖ := by nlinarith [hq0, hq1, hge]
    nlinarith
  have hnonneg : 0 ≤ (‖lam‖ ^ 2 - 1) * (‖lam‖ ^ 2 - q * lam.re) + 2 * q * lam.im ^ 2 := by
    have ha : 0 ≤ (‖lam‖ ^ 2 - 1) * (‖lam‖ ^ 2 - q * lam.re) :=
      mul_nonneg (sub_nonneg.mpr hnorm_sq_ge) hq_fac_pos.le
    have hb : 0 ≤ 2 * q * lam.im ^ 2 := by positivity
    linarith
  linarith

/-- Spatial Fourier symbol `Z(θ) = A_n e^{iθ} + B + C_n e^{-iθ}` for the interior Crank–Nicolson
stencil. -/
def fourierSymbol (p : BlackScholesParams) (α Δy Δτ xfPrev xfNext θ : ℝ) : ℂ :=
  (coeffA p α Δy Δτ xfPrev xfNext : ℂ) * Complex.exp (Complex.I * θ) +
    (coeffB p α Δy Δτ : ℂ) +
    (coeffC p α Δy Δτ xfPrev xfNext : ℂ) * Complex.exp (-Complex.I * θ)

private lemma fourierSymbol_def (p : BlackScholesParams) (α Δy Δτ xfPrev xfNext θ : ℝ) :
    fourierSymbol p α Δy Δτ xfPrev xfNext θ =
      (coeffA p α Δy Δτ xfPrev xfNext : ℂ) * Complex.exp (Complex.I * θ) +
        (coeffB p α Δy Δτ : ℂ) +
        (coeffC p α Δy Δτ xfPrev xfNext : ℂ) * Complex.exp (-Complex.I * θ) := rfl
/-- Exact real part formula for the Crank–Nicolson spatial Fourier symbol:
`Z(θ).re = -(schemeWeight α Δτ) * ((p.σ ^ 2 / Δy ^ 2) * Real.sin (θ / 2) ^ 2 + p.r / 2)`,
independent of `xfPrev` and `xfNext`. -/
theorem fourierSymbol_re_eq (p : BlackScholesParams) (α Δy Δτ xfPrev xfNext θ : ℝ) :
    (fourierSymbol p α Δy Δτ xfPrev xfNext θ).re =
      -schemeWeight α Δτ * ((p.σ ^ 2 / Δy ^ 2) * Real.sin (θ / 2) ^ 2 + p.r / 2) := by
  have h1 : Complex.exp (Complex.I * θ) = Complex.cos θ + Complex.I * Complex.sin θ := by
    simpa [mul_comm] using Complex.exp_mul_I θ
  have h2 : Complex.exp (-Complex.I * θ) = Complex.cos θ - Complex.I * Complex.sin θ := by
    have : (-Complex.I * θ) = (-(θ : ℂ) * Complex.I) := by ring
    rw [this, Complex.exp_mul_I]
    simp only [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [fourierSymbol_def, h1, h2]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.ofReal_re,
    Complex.ofReal_im]
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul (θ / 2)
    have hθ : 2 * (θ / 2) = θ := by ring
    rw [hθ] at h
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [hcos, coeffA_def, coeffB_def, coeffC_def]
  ring

/-- **Unconditional Von Neumann stability for the $t_{n+1}$-shifted implicit Crank–Nicolson scheme
(repaired Theorem 4.2)**: for ALL `p : BlackScholesParams`, ALL `α ∈ (0, 1)`, ALL `Δy > 0`,
ALL `Δτ > 0`, ANY frozen free-boundary step `(xfPrev, xfNext)`, and ANY non-degenerate spatial
mode `θ` with `0 < p.r ∨ Real.sin (θ / 2) ≠ 0`, every characteristic amplification factor `lam : ℂ`
(both at `n = 0` and for the general `n ≥ 1` memory equation) satisfies `‖lam‖ < 1`. -/
theorem correctedCN_fourier_stable (p : BlackScholesParams) {α Δy Δτ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΔy : 0 < Δy) (hΔτ : 0 < Δτ)
    (xfPrev xfNext θ : ℝ) (hmode : 0 < p.r ∨ Real.sin (θ / 2) ≠ 0) :
    let q := Real.exp (-(α / (1 - α)) * Δτ)
    let Z := fourierSymbol p α Δy Δτ xfPrev xfNext θ
    Z.re < 0 ∧
      ‖((q : ℂ) + Z) / ((q : ℂ) - Z)‖ < 1 ∧
      ∀ lam : ℂ, (q : ℂ) * lam * (lam - 1) = Z * (lam + 1) * (lam - (q : ℂ)) → ‖lam‖ < 1 := by
  have hq0 : 0 < Real.exp (-(α / (1 - α)) * Δτ) := Real.exp_pos _
  have hq1 : Real.exp (-(α / (1 - α)) * Δτ) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos
      (neg_lt_zero.mpr (div_pos hα0 (sub_pos.mpr hα1))) hΔτ)
  have hsw : 0 < schemeWeight α Δτ := schemeWeight_pos hα0 hα1 hΔτ
  have hquad_pos : 0 < (p.σ ^ 2 / Δy ^ 2) * Real.sin (θ / 2) ^ 2 + p.r / 2 := by
    rcases hmode with hr_pos | hsin_ne
    · have h1 : 0 ≤ (p.σ ^ 2 / Δy ^ 2) * Real.sin (θ / 2) ^ 2 := by positivity
      linarith
    · have h1 : 0 < (p.σ ^ 2 / Δy ^ 2) * Real.sin (θ / 2) ^ 2 :=
        mul_pos (div_pos (sq_pos_of_pos p.hσ) (sq_pos_of_pos hΔy)) (sq_pos_of_ne_zero hsin_ne)
      linarith [p.hr]
  have hZ_neg : (fourierSymbol p α Δy Δτ xfPrev xfNext θ).re < 0 := by
    rw [fourierSymbol_re_eq]
    nlinarith
  refine ⟨hZ_neg, (correctedCN_step0_norm_lt_one hq0 hZ_neg).2, ?_⟩
  intro lam heq
  exact correctedCN_charEq_norm_lt_one hq0 hq1 hZ_neg heq

/-- Unconditional non-degenerate witness on `paperBenchmarkParams` (`θ = π / 2`) demonstrating
genuinely complex spatial symbol `(fourierSymbol ...).im ≠ 0` and strict Schur–Von Neumann
amplification decay `‖lam‖ < 1` at both `n = 0` and `n ≥ 1`. -/
theorem correctedCN_fourier_stable_witness :
    let α : ℝ := 1 / 2
    let dy : ℝ := 1 / 10
    let dt : ℝ := 1 / 4
    let xfPrev : ℝ := 4 / 5
    let xfNext : ℝ := 3 / 4
    let θ : ℝ := Real.pi / 2
    let q : ℝ := Real.exp (-(α / (1 - α)) * dt)
    let Z : ℂ := fourierSymbol paperBenchmarkParams α dy dt xfPrev xfNext θ
    Z.im ≠ 0 ∧
      Z.re < 0 ∧
      ‖((q : ℂ) + Z) / ((q : ℂ) - Z)‖ < 1 ∧
      ∀ lam : ℂ, (q : ℂ) * lam * (lam - 1) = Z * (lam + 1) * (lam - (q : ℂ)) → ‖lam‖ < 1 := by
  intro α dy dt xfPrev xfNext θ q Z
  have him : Z.im ≠ 0 := by
    have h1 : Complex.exp (Complex.I * θ) = Complex.cos θ + Complex.I * Complex.sin θ := by
      simpa [mul_comm] using Complex.exp_mul_I θ
    have h2 : Complex.exp (-Complex.I * θ) = Complex.cos θ - Complex.I * Complex.sin θ := by
      have : (-Complex.I * (θ : ℂ)) = (-(θ : ℂ) * Complex.I) := by ring
      rw [this, Complex.exp_mul_I]
      simp only [Complex.cos_neg, Complex.sin_neg]
      ring
    have him_eq : Z.im =
        (coeffA paperBenchmarkParams α dy dt xfPrev xfNext -
          coeffC paperBenchmarkParams α dy dt xfPrev xfNext) * Real.sin θ := by
      dsimp only [Z]
      rw [fourierSymbol_def, h1, h2]
      simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
    have hsin : Real.sin θ = 1 := by
      dsimp only [θ]
      exact Real.sin_pi_div_two
    have hsw : 0 < schemeWeight α dt := schemeWeight_pos (by norm_num) (by norm_num) (by norm_num)
    have hdiff :
        coeffA paperBenchmarkParams α dy dt xfPrev xfNext -
          coeffC paperBenchmarkParams α dy dt xfPrev xfNext =
        schemeWeight α dt *
          ((paperBenchmarkParams.r - paperBenchmarkParams.σ ^ 2 / 2) / (2 * dy) +
            (xfNext - xfPrev) / (2 * dy * dt * xfPrev)) := by
      rw [coeffA_def, coeffC_def]
      ring
    have hcoeff_neg :
        (paperBenchmarkParams.r - paperBenchmarkParams.σ ^ 2 / 2) / (2 * dy) +
          (xfNext - xfPrev) / (2 * dy * dt * xfPrev) < 0 := by
      dsimp only [dy, dt, xfPrev, xfNext]
      simp only [paperBenchmarkParams_r, paperBenchmarkParams_σ]
      norm_num
    rw [him_eq, hsin, mul_one, hdiff]
    exact (mul_neg_of_pos_of_neg hsw hcoeff_neg).ne
  obtain ⟨hre, h0, h1⟩ :=
    correctedCN_fourier_stable paperBenchmarkParams (α := α) (Δy := dy) (Δτ := dt)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      xfPrev xfNext θ (Or.inl (by norm_num))
  exact ⟨him, hre, h0, h1⟩

/-! ### 3. End-to-End Complex Fourier-Mode Reduction and Decay -/

section FourierModeReduction

open scoped Topology

/-- Complexified $t_{n+1}$-shifted Caputo–Fabrizio weighted memory sum for Von Neumann
Fourier-mode analysis of the interior scheme. -/
def correctedCNWeightedLHSℂ (α Δτ : ℝ) (u : ℕ → ℕ → ℂ) (n m : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 (n + 1),
    (u (n + 2 - k) m - u (n + 1 - k) m) * (Real.exp (-(α / (1 - α)) * Δτ) : ℂ) ^ k

lemma correctedCNWeightedLHSℂ_def (α Δτ : ℝ) (u : ℕ → ℕ → ℂ) (n m : ℕ) :
    correctedCNWeightedLHSℂ α Δτ u n m =
      ∑ k ∈ Finset.Icc 1 (n + 1),
        (u (n + 2 - k) m - u (n + 1 - k) m) *
          (Real.exp (-(α / (1 - α)) * Δτ) : ℂ) ^ k := by
  rw [correctedCNWeightedLHSℂ]

/-- On real-valued grid functions, `correctedCNWeightedLHSℂ` agrees with the coercion of
`correctedCNWeightedLHS`. -/
@[simp]
lemma correctedCNWeightedLHSℂ_ofReal (α Δτ : ℝ) (v : ℕ → ℕ → ℝ) (n m : ℕ) :
    correctedCNWeightedLHSℂ α Δτ (fun i j ↦ (v i j : ℂ)) n m =
      (correctedCNWeightedLHS α Δτ v n m : ℂ) := by
  rw [correctedCNWeightedLHSℂ_def, correctedCNWeightedLHS_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.ofReal_mul, Complex.ofReal_sub, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
  congr 3
  ring

/-- Complexified Crank–Nicolson interior spatial right-hand side `cnWeightedRHS`. -/
def cnWeightedRHSℂ (p : BlackScholesParams) (α Δy Δτ xfPrev xfNext : ℝ)
    (u : ℕ → ℕ → ℂ) (n m : ℕ) : ℂ :=
  (coeffA p α Δy Δτ xfPrev xfNext : ℂ) * u (n + 1) (m + 1) +
    (coeffB p α Δy Δτ : ℂ) * u (n + 1) m +
    (coeffC p α Δy Δτ xfPrev xfNext : ℂ) * u (n + 1) (m - 1) +
    (coeffA p α Δy Δτ xfPrev xfNext : ℂ) * u n (m + 1) +
    (coeffB p α Δy Δτ : ℂ) * u n m +
    (coeffC p α Δy Δτ xfPrev xfNext : ℂ) * u n (m - 1)

lemma cnWeightedRHSℂ_def (p : BlackScholesParams) (α Δy Δτ xfPrev xfNext : ℝ)
    (u : ℕ → ℕ → ℂ) (n m : ℕ) :
    cnWeightedRHSℂ p α Δy Δτ xfPrev xfNext u n m =
      (coeffA p α Δy Δτ xfPrev xfNext : ℂ) * u (n + 1) (m + 1) +
        (coeffB p α Δy Δτ : ℂ) * u (n + 1) m +
        (coeffC p α Δy Δτ xfPrev xfNext : ℂ) * u (n + 1) (m - 1) +
        (coeffA p α Δy Δτ xfPrev xfNext : ℂ) * u n (m + 1) +
        (coeffB p α Δy Δτ : ℂ) * u n m +
        (coeffC p α Δy Δτ xfPrev xfNext : ℂ) * u n (m - 1) := by
  rw [cnWeightedRHSℂ]

/-- On real-valued grid functions, `cnWeightedRHSℂ` agrees with the coercion of
`cnWeightedRHS`. -/
@[simp]
lemma cnWeightedRHSℂ_ofReal (p : BlackScholesParams) (α Δy Δτ xfPrev xfNext : ℝ)
    (v : ℕ → ℕ → ℝ) (n m : ℕ) :
    cnWeightedRHSℂ p α Δy Δτ xfPrev xfNext (fun i j ↦ (v i j : ℂ)) n m =
      (cnWeightedRHS p α Δy Δτ xfPrev xfNext v n m : ℂ) := by
  rw [cnWeightedRHSℂ_def, cnWeightedRHS_def]
  simp only [Complex.ofReal_add, Complex.ofReal_mul]

/-- Exact memory-elimination identity on the complexified LHS:
`correctedCNWeightedLHSℂ α Δτ u (n + 1) m - q * correctedCNWeightedLHSℂ α Δτ u n m =
q * (u (n + 2) m - u (n + 1) m)`. -/
lemma correctedCNWeightedLHSℂ_sub_mul (α Δτ : ℝ) (u : ℕ → ℕ → ℂ) (n m : ℕ) :
    let q : ℂ := (Real.exp (-(α / (1 - α)) * Δτ) : ℂ)
    correctedCNWeightedLHSℂ α Δτ u (n + 1) m - q * correctedCNWeightedLHSℂ α Δτ u n m =
      q * (u (n + 2) m - u (n + 1) m) := by
  intro q
  rw [correctedCNWeightedLHSℂ_def, correctedCNWeightedLHSℂ_def]
  have hshift := expMemorySum_succ q (fun i ↦ u i m) n
  rw [show (∑ k ∈ Finset.Icc 1 (n + 1 + 1),
        (u (n + 1 + 2 - k) m - u (n + 1 + 1 - k) m) * q ^ k) =
      ∑ k ∈ Finset.Icc 1 (n + 2), (u (n + 3 - k) m - u (n + 2 - k) m) * q ^ k from rfl, hshift]
  ring

/-- Factorization of `correctedCNWeightedLHSℂ` on any separable spatial Fourier mode
`v n m = a n * exp (I * θ * m)`. -/
lemma correctedCNWeightedLHSℂ_fourierSpatial (α Δτ θ : ℝ) (a : ℕ → ℂ) (n m : ℕ) :
    correctedCNWeightedLHSℂ α Δτ
        (fun i j ↦ a i * Complex.exp (Complex.I * (θ : ℂ) * (j : ℂ))) n m =
      (∑ k ∈ Finset.Icc 1 (n + 1),
          (a (n + 2 - k) - a (n + 1 - k)) * (Real.exp (-(α / (1 - α)) * Δτ) : ℂ) ^ k) *
        Complex.exp (Complex.I * (θ : ℂ) * (m : ℂ)) := by
  rw [correctedCNWeightedLHSℂ_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Factorization of `cnWeightedRHSℂ` at interior spatial nodes `1 ≤ m` on any separable
spatial Fourier mode `v n m = a n * exp (I * θ * m)` via `fourierSymbol`. -/
lemma cnWeightedRHSℂ_fourierSpatial {p : BlackScholesParams} {α Δy Δτ xfPrev xfNext θ : ℝ}
    {a : ℕ → ℂ} (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    cnWeightedRHSℂ p α Δy Δτ xfPrev xfNext
        (fun i j ↦ a i * Complex.exp (Complex.I * (θ : ℂ) * (j : ℂ))) n m =
      fourierSymbol p α Δy Δτ xfPrev xfNext θ * (a (n + 1) + a n) *
        Complex.exp (Complex.I * (θ : ℂ) * (m : ℂ)) := by
  have hexp_plus :
      Complex.exp (Complex.I * (θ : ℂ) * ((m + 1 : ℕ) : ℂ)) =
        Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ) * (m : ℂ)) := by
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_comm, Complex.exp_add]
  have hexp_minus :
      Complex.exp (Complex.I * (θ : ℂ) * ((m - 1 : ℕ) : ℂ)) =
        Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ) * (m : ℂ)) := by
    rw [Nat.cast_sub hm, Nat.cast_one, mul_sub, mul_one, sub_eq_add_neg, add_comm,
      Complex.exp_add]
    congr 2; ring
  rw [cnWeightedRHSℂ_def, fourierSymbol_def, hexp_plus, hexp_minus]
  ring

private lemma fourierSymbol_re_nonpos (p : BlackScholesParams) {α Δτ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΔτ : 0 < Δτ) (Δy xfPrev xfNext θ : ℝ) :
    (fourierSymbol p α Δy Δτ xfPrev xfNext θ).re ≤ 0 := by
  rw [fourierSymbol_re_eq]
  have hsw : 0 < schemeWeight α Δτ := schemeWeight_pos hα0 hα1 hΔτ
  have hquad : 0 ≤ (p.σ ^ 2 / Δy ^ 2) * Real.sin (θ / 2) ^ 2 + p.r / 2 := by
    have h1 : 0 ≤ (p.σ ^ 2 / Δy ^ 2) * Real.sin (θ / 2) ^ 2 := by positivity
    linarith [p.hr]
  nlinarith

private lemma q_sub_fourierSymbol_ne_zero (p : BlackScholesParams) {α Δy Δτ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΔτ : 0 < Δτ) (xfPrev xfNext θ : ℝ) :
    (Real.exp (-(α / (1 - α)) * Δτ) : ℂ) - fourierSymbol p α Δy Δτ xfPrev xfNext θ ≠ 0 := by
  intro h0
  have hre : ((Real.exp (-(α / (1 - α)) * Δτ) : ℂ) -
      fourierSymbol p α Δy Δτ xfPrev xfNext θ).re = 0 := by rw [h0, Complex.zero_re]
  simp only [Complex.sub_re, Complex.ofReal_re] at hre
  linarith [Real.exp_pos (-(α / (1 - α)) * Δτ),
    fourierSymbol_re_nonpos p hα0 hα1 hΔτ Δy xfPrev xfNext θ]

private lemma complex_sq_sqrt (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  rw [Complex.sqrt_eq_real_add_ite]
  have hnorm : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hre_le : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have hp : 0 ≤ (‖z‖ + z.re) / 2 := by linarith [neg_le_of_abs_le hre_le]
  have hm : 0 ≤ (‖z‖ - z.re) / 2 := by linarith [le_of_abs_le hre_le]
  have hprod : √((‖z‖ + z.re) / 2) * √((‖z‖ - z.re) / 2) = |z.im| / 2 := by
    rw [← Real.sqrt_mul hp]
    have h1 : (‖z‖ + z.re) / 2 * ((‖z‖ - z.re) / 2) = (z.im / 2) ^ 2 := by nlinarith
    rw [h1, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply Complex.ext
  · split_ifs <;>
    · simp only [sq, Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im,
        mul_one, mul_zero, sub_zero, add_zero]
      nlinarith [Real.sq_sqrt hp, Real.sq_sqrt hm]
  · split_ifs with him
    · simp only [sq, Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.one_re, Complex.one_im,
        mul_one, mul_zero, sub_zero, add_zero]
      have hhalf : √((‖z‖ + z.re) / 2) * √((‖z‖ - z.re) / 2) = z.im / 2 := by
        rw [hprod, abs_of_nonneg him]
      linarith
    · simp only [sq, Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
        mul_one, mul_zero, sub_zero, add_zero]
      have hhalf : √((‖z‖ + z.re) / 2) * √((‖z‖ - z.re) / 2) = -(z.im / 2) := by
        rw [hprod, abs_of_neg (not_le.mp him)]; ring
      linarith

/-- **Spatial Fourier-mode reduction of the full discrete $t_{n+1}$-shifted scheme**:
if a separable spatial Fourier mode `v n j := a n * exp (I * θ * j)` satisfies the complexified
interior scheme `correctedCNWeightedLHSℂ α Δτ v n m = cnWeightedRHSℂ p α Δy Δτ xfPrev xfNext v n m`
at `1 ≤ m` for all `n : ℕ`, then cancelling `exp (I * θ * m)` reduces the scheme to the 1D
memory equation with symbol `Z = fourierSymbol p α Δy Δτ xfPrev xfNext θ`, gives the exact
step-0 formula `a 1 = ((q + Z) / (q - Z)) * a 0`, and yields the memory-eliminated two-step
recurrence for both `a` (via `correctedCN_transfer_elimination`) and `v`. -/
theorem correctedCN_spatial_mode_transfer (p : BlackScholesParams) {α Δy Δτ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΔτ : 0 < Δτ) (xfPrev xfNext θ : ℝ)
    (a : ℕ → ℂ) {m : ℕ} (hm : 1 ≤ m)
    (hscheme : ∀ n : ℕ,
      let v : ℕ → ℕ → ℂ := fun i j ↦ a i * Complex.exp (Complex.I * (θ : ℂ) * (j : ℂ))
      correctedCNWeightedLHSℂ α Δτ v n m = cnWeightedRHSℂ p α Δy Δτ xfPrev xfNext v n m) :
    let q : ℝ := Real.exp (-(α / (1 - α)) * Δτ)
    let Z : ℂ := fourierSymbol p α Δy Δτ xfPrev xfNext θ
    let v : ℕ → ℕ → ℂ := fun i j ↦ a i * Complex.exp (Complex.I * (θ : ℂ) * (j : ℂ))
    (∀ n : ℕ, ∑ k ∈ Finset.Icc 1 (n + 1), (a (n + 2 - k) - a (n + 1 - k)) * (q : ℂ) ^ k =
      Z * (a (n + 1) + a n)) ∧
    a 1 = (((q : ℂ) + Z) / ((q : ℂ) - Z)) * a 0 ∧
    (∀ n : ℕ, (q : ℂ) * (a (n + 2) - a (n + 1)) =
      Z * ((a (n + 2) + a (n + 1)) - (q : ℂ) * (a (n + 1) + a n))) ∧
    (∀ n : ℕ,
      correctedCNWeightedLHSℂ α Δτ v (n + 1) m - (q : ℂ) * correctedCNWeightedLHSℂ α Δτ v n m =
        cnWeightedRHSℂ p α Δy Δτ xfPrev xfNext v (n + 1) m -
          (q : ℂ) * cnWeightedRHSℂ p α Δy Δτ xfPrev xfNext v n m) := by
  intro q Z v
  have hEm_ne : Complex.exp (Complex.I * (θ : ℂ) * (m : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have h1d : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 (n + 1),
      (a (n + 2 - k) - a (n + 1 - k)) * (q : ℂ) ^ k = Z * (a (n + 1) + a n) := by
    intro n
    have hn := hscheme n
    dsimp only at hn
    rw [correctedCNWeightedLHSℂ_fourierSpatial, cnWeightedRHSℂ_fourierSpatial n hm] at hn
    exact mul_right_cancel₀ hEm_ne hn
  have hstep0 : a 1 = (((q : ℂ) + Z) / ((q : ℂ) - Z)) * a 0 := by
    have h0 := h1d 0
    simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, pow_one] at h0
    have hqZ_ne : (q : ℂ) - Z ≠ 0 := q_sub_fourierSymbol_ne_zero p hα0 hα1 hΔτ xfPrev xfNext θ
    have hlin : ((q : ℂ) - Z) * a 1 = ((q : ℂ) + Z) * a 0 := by linear_combination h0
    have hdiv : a 1 = (((q : ℂ) + Z) * a 0) / ((q : ℂ) - Z) :=
      eq_div_of_mul_eq hqZ_ne (by linear_combination hlin)
    rw [hdiv]
    ring
  have h2step_a : ∀ n : ℕ, (q : ℂ) * (a (n + 2) - a (n + 1)) =
      Z * ((a (n + 2) + a (n + 1)) - (q : ℂ) * (a (n + 1) + a n)) :=
    (correctedCN_transfer_elimination (q : ℂ) Z).1 a h1d
  have h2step_v : ∀ n : ℕ,
      correctedCNWeightedLHSℂ α Δτ v (n + 1) m - (q : ℂ) * correctedCNWeightedLHSℂ α Δτ v n m =
        cnWeightedRHSℂ p α Δy Δτ xfPrev xfNext v (n + 1) m -
          (q : ℂ) * cnWeightedRHSℂ p α Δy Δτ xfPrev xfNext v n m := by
    intro n
    rw [hscheme (n + 1), hscheme n]
  exact ⟨h1d, hstep0, h2step_a, h2step_v⟩

/-- **Asymptotic decay of full discrete spatial Fourier-mode solutions**:
any separable spatial Fourier mode `v n j := a n * exp (I * θ * j)` solving the complexified
$t_{n+1}$-shifted interior scheme for all `n : ℕ` at `1 ≤ m` decays to `0` as `n → ∞` whenever
`0 < p.r ∨ Real.sin (θ / 2) ≠ 0`. -/
theorem correctedCN_spatial_mode_tendsto_zero (p : BlackScholesParams) {α Δy Δτ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΔy : 0 < Δy) (hΔτ : 0 < Δτ) (xfPrev xfNext θ : ℝ)
    (a : ℕ → ℂ) {m : ℕ} (hm : 1 ≤ m) (hfreq : 0 < p.r ∨ Real.sin (θ / 2) ≠ 0)
    (hscheme : ∀ n : ℕ,
      let v : ℕ → ℕ → ℂ := fun i j ↦ a i * Complex.exp (Complex.I * (θ : ℂ) * (j : ℂ))
      correctedCNWeightedLHSℂ α Δτ v n m = cnWeightedRHSℂ p α Δy Δτ xfPrev xfNext v n m) :
    let v : ℕ → ℕ → ℂ := fun i j ↦ a i * Complex.exp (Complex.I * (θ : ℂ) * (j : ℂ))
    Filter.Tendsto (fun n ↦ v n m) Filter.atTop (𝓝 0) := by
  intro v
  set q : ℝ := Real.exp (-(α / (1 - α)) * Δτ)
  set Z : ℂ := fourierSymbol p α Δy Δτ xfPrev xfNext θ
  obtain ⟨_, _, hrec, _⟩ :=
    correctedCN_spatial_mode_transfer p hα0 hα1 hΔτ xfPrev xfNext θ a hm hscheme
  obtain ⟨hZ_neg, _, hchar_lt⟩ :=
    correctedCN_fourier_stable p hα0 hα1 hΔy hΔτ xfPrev xfNext θ hfreq
  have hqZ_ne : (q : ℂ) - Z ≠ 0 := q_sub_fourierSymbol_ne_zero p hα0 hα1 hΔτ xfPrev xfNext θ
  set A : ℂ := (q : ℂ) - Z
  have hA_ne : A ≠ 0 := hqZ_ne
  have h2A_ne : (2 : ℂ) * A ≠ 0 := mul_ne_zero (by norm_num) hA_ne
  have h4A_ne : (4 : ℂ) * A ≠ 0 := mul_ne_zero (by norm_num) hA_ne
  set B : ℂ := (q : ℂ) + Z - (q : ℂ) * Z
  set C : ℂ := (q : ℂ) * Z
  set d : ℂ := Complex.sqrt (B ^ 2 - 4 * A * C)
  have hd : d ^ 2 = B ^ 2 - 4 * A * C := complex_sq_sqrt _
  set r₁ : ℂ := (B + d) / (2 * A)
  set r₂ : ℂ := (B - d) / (2 * A)
  have hr₁_mul : 2 * A * r₁ = B + d := by dsimp only [r₁]; exact mul_div_cancel₀ _ h2A_ne
  have hr₂_mul : 2 * A * r₂ = B - d := by dsimp only [r₂]; exact mul_div_cancel₀ _ h2A_ne
  have hr₁_eq : (q : ℂ) * r₁ * (r₁ - 1) = Z * (r₁ + 1) * (r₁ - (q : ℂ)) := by
    have h4 : 4 * A * (A * r₁ ^ 2 - B * r₁ + C) = (2 * A * r₁ - B) ^ 2 - (B ^ 2 - 4 * A * C) := by
      ring
    rw [hr₁_mul, show B + d - B = d by ring, hd, sub_self] at h4
    have hpoly : A * r₁ ^ 2 - B * r₁ + C = 0 := (mul_eq_zero.mp h4).resolve_left h4A_ne
    have hdiff : (q : ℂ) * r₁ * (r₁ - 1) - Z * (r₁ + 1) * (r₁ - (q : ℂ)) =
        A * r₁ ^ 2 - B * r₁ + C := by
      dsimp only [A, B, C]; ring
    exact sub_eq_zero.mp (hdiff.trans hpoly)
  have hr₂_eq : (q : ℂ) * r₂ * (r₂ - 1) = Z * (r₂ + 1) * (r₂ - (q : ℂ)) := by
    have h4 : 4 * A * (A * r₂ ^ 2 - B * r₂ + C) = (2 * A * r₂ - B) ^ 2 - (B ^ 2 - 4 * A * C) := by
      ring
    rw [hr₂_mul, show B - d - B = -d by ring, neg_sq, hd, sub_self] at h4
    have hpoly : A * r₂ ^ 2 - B * r₂ + C = 0 := (mul_eq_zero.mp h4).resolve_left h4A_ne
    have hdiff : (q : ℂ) * r₂ * (r₂ - 1) - Z * (r₂ + 1) * (r₂ - (q : ℂ)) =
        A * r₂ ^ 2 - B * r₂ + C := by
      dsimp only [A, B, C]; ring
    exact sub_eq_zero.mp (hdiff.trans hpoly)
  have hr₁_lt : ‖r₁‖ < 1 := hchar_lt r₁ hr₁_eq
  have hr₂_lt : ‖r₂‖ < 1 := hchar_lt r₂ hr₂_eq
  have hsum_r : A * (r₁ + r₂) = B := by
    have h2 : 2 * (A * (r₁ + r₂) - B) = (2 * A * r₁ + 2 * A * r₂ - 2 * B) := by ring
    rw [hr₁_mul, hr₂_mul] at h2
    have h0 : (2 : ℂ) * (A * (r₁ + r₂) - B) = 0 := by rw [h2]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (by norm_num))
  have hprod_r : A * (r₁ * r₂) = C := by
    have h4 : 4 * A * (A * (r₁ * r₂) - C) = (2 * A * r₁) * (2 * A * r₂) - 4 * A * C := by ring
    rw [hr₁_mul, hr₂_mul] at h4
    have h0 : 4 * A * (A * (r₁ * r₂) - C) = 0 := by
      rw [h4, show (B + d) * (B - d) = B ^ 2 - d ^ 2 by ring, hd]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left h4A_ne)
  set b : ℕ → ℂ := fun n ↦ a (n + 1) - r₁ * a n
  have hb_step : ∀ n : ℕ, b (n + 1) = r₂ * b n := fun n ↦ by
    have hmul : A * (b (n + 1) - r₂ * b n) =
        A * a (n + 2) - A * (r₁ + r₂) * a (n + 1) + A * (r₁ * r₂) * a n := by
      dsimp only [b]; ring
    rw [hsum_r, hprod_r] at hmul
    have hrec_n : A * a (n + 2) - B * a (n + 1) + C * a n = 0 := by
      have h1 : A * a (n + 2) - B * a (n + 1) + C * a n =
          (q : ℂ) * (a (n + 2) - a (n + 1)) -
            Z * ((a (n + 2) + a (n + 1)) - (q : ℂ) * (a (n + 1) + a n)) := by
        dsimp only [A, B, C]; ring
      rw [h1, hrec n, sub_self]
    rw [hrec_n] at hmul
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hA_ne)
  have hb_pow : ∀ n : ℕ, b n = r₂ ^ n * b 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [hb_step n, ih, pow_succ]; ring
  set σ : ℝ := max (1 / 2 : ℝ) (max ‖r₁‖ ‖r₂‖)
  have hσ_pos : 0 < σ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hσ_lt : σ < 1 := max_lt (by norm_num) (max_lt hr₁_lt hr₂_lt)
  have hr₁_le : ‖r₁‖ ≤ σ := (le_max_left _ _).trans (le_max_right _ _)
  have hr₂_le : ‖r₂‖ ≤ σ := (le_max_right _ _).trans (le_max_right _ _)
  have ha_bound : ∀ n : ℕ, ‖a n‖ ≤ (‖a 0‖ + (n : ℝ) * (‖b 0‖ / σ)) * σ ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have ha_step : a (n + 1) = r₁ * a n + b n := by dsimp only [b]; ring
      rw [ha_step, hb_pow n]
      have htri : ‖r₁ * a n + r₂ ^ n * b 0‖ ≤ ‖r₁‖ * ‖a n‖ + ‖r₂‖ ^ n * ‖b 0‖ := by
        calc ‖r₁ * a n + r₂ ^ n * b 0‖
            ≤ ‖r₁ * a n‖ + ‖r₂ ^ n * b 0‖ := norm_add_le _ _
          _ = ‖r₁‖ * ‖a n‖ + ‖r₂‖ ^ n * ‖b 0‖ := by rw [norm_mul, norm_mul, norm_pow]
      have h1 : ‖r₁‖ * ‖a n‖ ≤ σ * ((‖a 0‖ + (n : ℝ) * (‖b 0‖ / σ)) * σ ^ n) :=
        mul_le_mul hr₁_le ih (norm_nonneg _) hσ_pos.le
      have h2 : ‖r₂‖ ^ n * ‖b 0‖ ≤ σ ^ n * ‖b 0‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hr₂_le n) (norm_nonneg _)
      have hid : σ * ((‖a 0‖ + (n : ℝ) * (‖b 0‖ / σ)) * σ ^ n) + σ ^ n * ‖b 0‖ =
          (‖a 0‖ + ((n + 1 : ℕ) : ℝ) * (‖b 0‖ / σ)) * σ ^ (n + 1) := by
        rw [Nat.cast_add, Nat.cast_one, pow_succ]
        field_simp [hσ_pos.ne']
        ring
      linarith
  set Em : ℂ := Complex.exp (Complex.I * (θ : ℂ) * (m : ℂ))
  have hv_bound : ∀ n : ℕ, ‖v n m‖ ≤
      ‖Em‖ * ‖a 0‖ * σ ^ n + (‖Em‖ * (‖b 0‖ / σ)) * ((n : ℝ) * σ ^ n) := fun n ↦ by
    change ‖a n * Em‖ ≤ _
    rw [norm_mul]
    have hmul := mul_le_mul_of_nonneg_right (ha_bound n) (norm_nonneg Em)
    linarith
  have htend_pow : Filter.Tendsto (fun n : ℕ ↦ ‖Em‖ * ‖a 0‖ * σ ^ n) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hσ_pos.le hσ_lt).const_mul (‖Em‖ * ‖a 0‖)
  have htend_npow :
      Filter.Tendsto (fun n : ℕ ↦ (‖Em‖ * (‖b 0‖ / σ)) * ((n : ℝ) * σ ^ n))
        Filter.atTop (𝓝 0) := by
    simpa using
      (tendsto_self_mul_const_pow_of_lt_one hσ_pos.le hσ_lt).const_mul (‖Em‖ * (‖b 0‖ / σ))
  have htend_rhs :
      Filter.Tendsto
        (fun n : ℕ ↦ ‖Em‖ * ‖a 0‖ * σ ^ n + (‖Em‖ * (‖b 0‖ / σ)) * ((n : ℝ) * σ ^ n))
        Filter.atTop (𝓝 0) := by
    simpa using htend_pow.add htend_npow
  have htend_norm : Filter.Tendsto (fun n : ℕ ↦ ‖v n m‖) Filter.atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
      (Filter.Eventually.of_forall fun n ↦ norm_nonneg (v n m))
      (Filter.Eventually.of_forall hv_bound)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp htend_norm) ε hε] with n hn
  simpa [dist_zero_right, Real.norm_of_nonneg (norm_nonneg (v n m))] using hn

/-- Step-0 (`n = 0`) Fourier-mode reduction for the complexified $t_{n+1}$-shifted scheme:
evaluating `correctedCNWeightedLHSℂ α Δτ u 0 m = cnWeightedRHSℂ p α Δy Δτ xfPrev xfNext u 0 m`
on `u n j := lam ^ n * exp (I * θ * j)` at `1 ≤ m` gives `(q : ℂ) - Z ≠ 0` and
`lam = ((q : ℂ) + Z) / ((q : ℂ) - Z)`. -/
theorem correctedCN_fourier_mode_step0_eq (p : BlackScholesParams) {α Δy Δτ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΔτ : 0 < Δτ)
    (xfPrev xfNext θ : ℝ) (lam : ℂ) {m : ℕ} (hm : 1 ≤ m)
    (hstep0 :
      let u : ℕ → ℕ → ℂ := fun i j ↦ lam ^ i * Complex.exp (Complex.I * (θ : ℂ) * (j : ℂ))
      correctedCNWeightedLHSℂ α Δτ u 0 m = cnWeightedRHSℂ p α Δy Δτ xfPrev xfNext u 0 m) :
    let q : ℝ := Real.exp (-(α / (1 - α)) * Δτ)
    let Z : ℂ := fourierSymbol p α Δy Δτ xfPrev xfNext θ
    (q : ℂ) - Z ≠ 0 ∧ lam = ((q : ℂ) + Z) / ((q : ℂ) - Z) := by
  intro q Z
  have hEm_ne : Complex.exp (Complex.I * (θ : ℂ) * (m : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hqZ_ne : (q : ℂ) - Z ≠ 0 := q_sub_fourierSymbol_ne_zero p hα0 hα1 hΔτ xfPrev xfNext θ
  dsimp only at hstep0
  rw [correctedCNWeightedLHSℂ_fourierSpatial, cnWeightedRHSℂ_fourierSpatial 0 hm] at hstep0
  have h1d := mul_right_cancel₀ hEm_ne hstep0
  simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, pow_one, pow_zero] at h1d
  have hmul : ((q : ℂ) - Z) * lam = (q : ℂ) + Z := by linear_combination h1d
  exact ⟨hqZ_ne, eq_div_of_mul_eq hqZ_ne (by linear_combination hmul)⟩

/-- Memory-eliminated Fourier-mode reduction for the complexified $t_{n+1}$-shifted interior
scheme: for `1 ≤ m`, if the exponential mode `u n j := lam ^ n * exp (I * θ * j)` satisfies
the `q`-differenced two-step interior equation
`correctedCNWeightedLHSℂ α Δτ u (n + 1) m - q * correctedCNWeightedLHSℂ α Δτ u n m =
cnWeightedRHSℂ p α Δy Δτ xfPrev xfNext u (n + 1) m - q * cnWeightedRHSℂ ... u n m`
for all `n : ℕ`, then cancelling `exp (I * θ * m)` and applying `correctedCN_transfer_elimination`
yields
`(q : ℂ) * lam * (lam - 1) = fourierSymbol p α Δy Δτ xfPrev xfNext θ * (lam + 1) * (lam - q)`. -/
theorem correctedCN_fourier_mode_transfer_eq (p : BlackScholesParams)
    (α Δy Δτ xfPrev xfNext θ : ℝ) (lam : ℂ) {m : ℕ} (hm : 1 ≤ m)
    (hmode : ∀ n : ℕ,
      let q : ℂ := (Real.exp (-(α / (1 - α)) * Δτ) : ℂ)
      let u : ℕ → ℕ → ℂ := fun i j ↦ lam ^ i * Complex.exp (Complex.I * (θ : ℂ) * (j : ℂ))
      correctedCNWeightedLHSℂ α Δτ u (n + 1) m - q * correctedCNWeightedLHSℂ α Δτ u n m =
        cnWeightedRHSℂ p α Δy Δτ xfPrev xfNext u (n + 1) m -
          q * cnWeightedRHSℂ p α Δy Δτ xfPrev xfNext u n m) :
    let q : ℝ := Real.exp (-(α / (1 - α)) * Δτ)
    (q : ℂ) * lam * (lam - 1) =
      fourierSymbol p α Δy Δτ xfPrev xfNext θ * (lam + 1) * (lam - (q : ℂ)) := by
  intro q
  set Z : ℂ := fourierSymbol p α Δy Δτ xfPrev xfNext θ
  have hEm_ne : Complex.exp (Complex.I * (θ : ℂ) * (m : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hrec : ∀ n : ℕ, (q : ℂ) * (lam ^ (n + 2) - lam ^ (n + 1)) =
      Z * ((lam ^ (n + 2) + lam ^ (n + 1)) - (q : ℂ) * (lam ^ (n + 1) + lam ^ n)) := by
    intro n
    have hn := hmode n
    dsimp only at hn
    rw [correctedCNWeightedLHSℂ_sub_mul] at hn
    rw [cnWeightedRHSℂ_fourierSpatial (n + 1) hm, cnWeightedRHSℂ_fourierSpatial n hm] at hn
    have hn' : ((q : ℂ) * (lam ^ (n + 2) - lam ^ (n + 1))) *
          Complex.exp (Complex.I * (θ : ℂ) * (m : ℂ)) =
        (Z * ((lam ^ (n + 2) + lam ^ (n + 1)) - (q : ℂ) * (lam ^ (n + 1) + lam ^ n))) *
          Complex.exp (Complex.I * (θ : ℂ) * (m : ℂ)) := by
      linear_combination hn
    exact mul_right_cancel₀ hEm_ne hn'
  exact (correctedCN_transfer_elimination (q : ℂ) Z).2 lam hrec

/-- **End-to-end Fourier-mode reduction of the discrete $t_{n+1}$-shifted interior scheme**:
for `1 ≤ m`, if the spatial-temporal Fourier mode `v n j := lam ^ n * exp (I * θ * j)` satisfies
the complexified interior difference equation
`correctedCNWeightedLHSℂ α Δτ v n m = cnWeightedRHSℂ p α Δy Δτ xfPrev xfNext v n m`
for all `n : ℕ`, then cancelling `exp (I * θ * m)` and applying `correctedCN_transfer_elimination`
yields
`(q : ℂ) * lam * (lam - 1) = fourierSymbol p α Δy Δτ xfPrev xfNext θ * (lam + 1) * (lam - q)`. -/
theorem correctedCN_fourier_mode_eq (p : BlackScholesParams) (α Δy Δτ xfPrev xfNext θ : ℝ)
    (lam : ℂ) {m : ℕ} (hm : 1 ≤ m)
    (hscheme : ∀ n : ℕ,
      let v : ℕ → ℕ → ℂ := fun i j ↦ lam ^ i * Complex.exp (Complex.I * (θ : ℂ) * (j : ℂ))
      correctedCNWeightedLHSℂ α Δτ v n m = cnWeightedRHSℂ p α Δy Δτ xfPrev xfNext v n m) :
    let q : ℝ := Real.exp (-(α / (1 - α)) * Δτ)
    (q : ℂ) * lam * (lam - 1) =
      fourierSymbol p α Δy Δτ xfPrev xfNext θ * (lam + 1) * (lam - (q : ℂ)) :=
  correctedCN_fourier_mode_transfer_eq p α Δy Δτ xfPrev xfNext θ lam hm fun n ↦ by
    dsimp only
    calc correctedCNWeightedLHSℂ α Δτ
            (fun i j ↦ lam ^ i * Complex.exp (Complex.I * (θ : ℂ) * (j : ℂ))) (n + 1) m -
          (Real.exp (-(α / (1 - α)) * Δτ) : ℂ) *
            correctedCNWeightedLHSℂ α Δτ
              (fun i j ↦ lam ^ i * Complex.exp (Complex.I * (θ : ℂ) * (j : ℂ))) n m
        = cnWeightedRHSℂ p α Δy Δτ xfPrev xfNext
            (fun i j ↦ lam ^ i * Complex.exp (Complex.I * (θ : ℂ) * (j : ℂ))) (n + 1) m -
          (Real.exp (-(α / (1 - α)) * Δτ) : ℂ) *
            cnWeightedRHSℂ p α Δy Δτ xfPrev xfNext
              (fun i j ↦ lam ^ i * Complex.exp (Complex.I * (θ : ℂ) * (j : ℂ))) n m := by
          rw [hscheme (n + 1), hscheme n]

/-- **End-to-end discrete Fourier-mode stability (`n = 0` step, full `∀ n` scheme, and two-step
transfer mode)**: for ALL `p : BlackScholesParams`, `α ∈ (0, 1)`, `Δy > 0`, `Δτ > 0`, frozen
free-boundary step `(xfPrev, xfNext)`, interior node `1 ≤ m`, and non-degenerate spatial frequency
`θ` with `0 < p.r ∨ Real.sin (θ / 2) ≠ 0`, any amplification factor `lam : ℂ` of
`u n j := lam ^ n * exp (I * θ * j)` solving the `n = 0` step, the full `∀ n` complexified
interior scheme, or the memory-eliminated two-step interior scheme satisfies `‖lam‖ < 1`. -/
theorem correctedCN_fourier_mode_norm_lt_one (p : BlackScholesParams) {α Δy Δτ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΔy : 0 < Δy) (hΔτ : 0 < Δτ)
    (xfPrev xfNext θ : ℝ) (lam : ℂ) {m : ℕ} (hm : 1 ≤ m)
    (hfreq : 0 < p.r ∨ Real.sin (θ / 2) ≠ 0) :
    let q : ℝ := Real.exp (-(α / (1 - α)) * Δτ)
    let Z : ℂ := fourierSymbol p α Δy Δτ xfPrev xfNext θ
    let u : ℕ → ℕ → ℂ := fun i j ↦ lam ^ i * Complex.exp (Complex.I * (θ : ℂ) * (j : ℂ))
    (correctedCNWeightedLHSℂ α Δτ u 0 m = cnWeightedRHSℂ p α Δy Δτ xfPrev xfNext u 0 m →
      lam = ((q : ℂ) + Z) / ((q : ℂ) - Z) ∧ ‖lam‖ < 1) ∧
    ((∀ n : ℕ,
        correctedCNWeightedLHSℂ α Δτ u n m = cnWeightedRHSℂ p α Δy Δτ xfPrev xfNext u n m) →
      (q : ℂ) * lam * (lam - 1) = Z * (lam + 1) * (lam - (q : ℂ)) ∧ ‖lam‖ < 1) ∧
    ((∀ n : ℕ,
        correctedCNWeightedLHSℂ α Δτ u (n + 1) m -
            (q : ℂ) * correctedCNWeightedLHSℂ α Δτ u n m =
          cnWeightedRHSℂ p α Δy Δτ xfPrev xfNext u (n + 1) m -
            (q : ℂ) * cnWeightedRHSℂ p α Δy Δτ xfPrev xfNext u n m) →
      (q : ℂ) * lam * (lam - 1) = Z * (lam + 1) * (lam - (q : ℂ)) ∧ ‖lam‖ < 1) := by
  intro q Z u
  obtain ⟨_, h0_norm, h1_norm⟩ :=
    correctedCN_fourier_stable p hα0 hα1 hΔy hΔτ xfPrev xfNext θ hfreq
  refine ⟨fun hstep0 ↦ ?_, fun hscheme ↦ ?_, fun hmode ↦ ?_⟩
  · have hlam :=
      (correctedCN_fourier_mode_step0_eq p hα0 hα1 hΔτ xfPrev xfNext θ lam hm hstep0).2
    refine ⟨hlam, ?_⟩
    rw [hlam]
    exact h0_norm
  · have hchar := correctedCN_fourier_mode_eq p α Δy Δτ xfPrev xfNext θ lam hm hscheme
    exact ⟨hchar, h1_norm lam hchar⟩
  · have hchar := correctedCN_fourier_mode_transfer_eq p α Δy Δτ xfPrev xfNext θ lam hm hmode
    exact ⟨hchar, h1_norm lam hchar⟩

private def witnessAmp (q Z : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => (q + Z) / (q - Z)
  | n + 2 => ((q + Z - q * Z) * witnessAmp q Z (n + 1) - q * Z * witnessAmp q Z n) / (q - Z)

private lemma witnessAmp_zero (q Z : ℂ) : witnessAmp q Z 0 = 1 := rfl
private lemma witnessAmp_one (q Z : ℂ) : witnessAmp q Z 1 = (q + Z) / (q - Z) := rfl
private lemma witnessAmp_succ_succ (q Z : ℂ) (n : ℕ) :
    witnessAmp q Z (n + 2) =
      ((q + Z - q * Z) * witnessAmp q Z (n + 1) - q * Z * witnessAmp q Z n) / (q - Z) := rfl

/-- Unconditional non-degenerate witness on `paperBenchmarkParams` (`θ = π / 2`, `m = 1`):
1. Exhibits an explicit separable spatial Fourier mode `v n j := a n * exp (I * θ * j)` with
   `a 0 = 1` solving the full complexified discrete scheme
   `correctedCNWeightedLHSℂ = cnWeightedRHSℂ` for all `n : ℕ` and all `1 ≤ j`, with `‖a 1‖ < 1`
   and `v n 1 → 0` as `n → ∞`;
2. Exhibits nonzero amplification factors `lam₀, lam₁ : ℂ` (`‖lam₀‖ < 1`, `‖lam₁‖ < 1`)
   instantiating both the `n = 0` equation and the two-step transfer mode equation of
   `correctedCN_fourier_mode_norm_lt_one`. -/
theorem correctedCN_fourier_mode_witness :
    let α : ℝ := 1 / 2
    let dy : ℝ := 1 / 10
    let dt : ℝ := 1 / 4
    let xfPrev : ℝ := 4 / 5
    let xfNext : ℝ := 3 / 4
    let θ : ℝ := Real.pi / 2
    let q : ℝ := Real.exp (-(α / (1 - α)) * dt)
    let Z : ℂ := fourierSymbol paperBenchmarkParams α dy dt xfPrev xfNext θ
    ∃ (a : ℕ → ℂ) (lam₀ lam₁ : ℂ),
      Z.re < 0 ∧ a 0 = 1 ∧ ‖a 1‖ < 1 ∧
      (∀ n j : ℕ, 1 ≤ j →
        let v : ℕ → ℕ → ℂ := fun i m ↦ a i * Complex.exp (Complex.I * (θ : ℂ) * (m : ℂ))
        correctedCNWeightedLHSℂ α dt v n j =
          cnWeightedRHSℂ paperBenchmarkParams α dy dt xfPrev xfNext v n j) ∧
      Filter.Tendsto
        (fun n ↦ a n * Complex.exp (Complex.I * (θ : ℂ) * ((1 : ℕ) : ℂ)))
        Filter.atTop (𝓝 0) ∧
      lam₀ ≠ 0 ∧ ‖lam₀‖ < 1 ∧
      (let u₀ : ℕ → ℕ → ℂ := fun i m ↦ lam₀ ^ i * Complex.exp (Complex.I * (θ : ℂ) * (m : ℂ));
        correctedCNWeightedLHSℂ α dt u₀ 0 1 =
          cnWeightedRHSℂ paperBenchmarkParams α dy dt xfPrev xfNext u₀ 0 1) ∧
      lam₁ ≠ 0 ∧ ‖lam₁‖ < 1 ∧
      (∀ n j : ℕ, 1 ≤ j →
        let u₁ : ℕ → ℕ → ℂ := fun i m ↦ lam₁ ^ i * Complex.exp (Complex.I * (θ : ℂ) * (m : ℂ))
        correctedCNWeightedLHSℂ α dt u₁ (n + 1) j -
            (q : ℂ) * correctedCNWeightedLHSℂ α dt u₁ n j =
          cnWeightedRHSℂ paperBenchmarkParams α dy dt xfPrev xfNext u₁ (n + 1) j -
            (q : ℂ) * cnWeightedRHSℂ paperBenchmarkParams α dy dt xfPrev xfNext u₁ n j) := by
  intro α dy dt xfPrev xfNext θ q Z
  obtain ⟨hZ_im, hZ_re, h0_lt, h1_lt⟩ := correctedCN_fourier_stable_witness
  have hα0 : 0 < α := by norm_num [α]
  have hα1 : α < 1 := by norm_num [α]
  have hdy : 0 < dy := by norm_num [dy]
  have hdt : 0 < dt := by norm_num [dt]
  have hqZ_ne : (q : ℂ) - Z ≠ 0 :=
    q_sub_fourierSymbol_ne_zero paperBenchmarkParams hα0 hα1 hdt xfPrev xfNext θ
  set a : ℕ → ℂ := witnessAmp (q : ℂ) Z
  have ha1d : ∀ n : ℕ,
      ∑ k ∈ Finset.Icc 1 (n + 1), (a (n + 2 - k) - a (n + 1 - k)) * (q : ℂ) ^ k =
        Z * (a (n + 1) + a n) := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, pow_one]
      have ha1 : ((q : ℂ) - Z) * a 1 = (q : ℂ) + Z := by
        dsimp only [a]
        rw [witnessAmp_one]
        exact mul_div_cancel₀ _ hqZ_ne
      have ha0 : a 0 = 1 := rfl
      rw [ha0]
      calc (a 1 - 1) * (q : ℂ)
          = Z * (a 1 + 1) + (((q : ℂ) - Z) * a 1 - ((q : ℂ) + Z)) := by ring
        _ = Z * (a 1 + 1) := by rw [ha1, sub_self, add_zero]
    | succ n ih =>
      have hshift := expMemorySum_succ (q : ℂ) a n
      change ∑ k ∈ Finset.Icc 1 (n + 2), (a (n + 3 - k) - a (n + 2 - k)) * (q : ℂ) ^ k =
        Z * (a (n + 2) + a (n + 1))
      rw [hshift, ih]
      have ha2 : ((q : ℂ) - Z) * a (n + 2) =
          ((q : ℂ) + Z - (q : ℂ) * Z) * a (n + 1) - (q : ℂ) * Z * a n := by
        dsimp only [a]
        rw [witnessAmp_succ_succ]
        exact mul_div_cancel₀ _ hqZ_ne
      have hmul :
          (a (n + 2) - a (n + 1)) * (q : ℂ) + (q : ℂ) * (Z * (a (n + 1) + a n)) -
            Z * (a (n + 2) + a (n + 1)) = 0 := by
        calc (a (n + 2) - a (n + 1)) * (q : ℂ) + (q : ℂ) * (Z * (a (n + 1) + a n)) -
              Z * (a (n + 2) + a (n + 1))
            = ((q : ℂ) - Z) * a (n + 2) -
                (((q : ℂ) + Z - (q : ℂ) * Z) * a (n + 1) - (q : ℂ) * Z * a n) := by ring
          _ = 0 := sub_eq_zero.mpr ha2
      exact sub_eq_zero.mp hmul
  have hv_scheme : ∀ n j : ℕ, 1 ≤ j →
      let v : ℕ → ℕ → ℂ := fun i m ↦ a i * Complex.exp (Complex.I * (θ : ℂ) * (m : ℂ))
      correctedCNWeightedLHSℂ α dt v n j =
        cnWeightedRHSℂ paperBenchmarkParams α dy dt xfPrev xfNext v n j := by
    intro n j hj v
    dsimp only [v]
    rw [correctedCNWeightedLHSℂ_fourierSpatial, cnWeightedRHSℂ_fourierSpatial n hj, ha1d n]
  have hv_tendsto : Filter.Tendsto
      (fun n ↦ a n * Complex.exp (Complex.I * (θ : ℂ) * ((1 : ℕ) : ℂ)))
      Filter.atTop (𝓝 0) :=
    correctedCN_spatial_mode_tendsto_zero paperBenchmarkParams hα0 hα1 hdy hdt xfPrev xfNext θ a
      le_rfl (Or.inl (by norm_num)) (fun n ↦ hv_scheme n 1 le_rfl)
  set lam₀ : ℂ := ((q : ℂ) + Z) / ((q : ℂ) - Z)
  have hlam₀_ne : lam₀ ≠ 0 := by
    intro h0
    have hnum : (q : ℂ) + Z = 0 := (div_eq_zero_iff.mp h0).resolve_right hqZ_ne
    have him0 : ((q : ℂ) + Z).im = 0 := by rw [hnum, Complex.zero_im]
    simp only [Complex.add_im, Complex.ofReal_im, zero_add] at him0
    exact hZ_im him0
  have hu₀_eq :
      let u₀ : ℕ → ℕ → ℂ := fun i m ↦ lam₀ ^ i * Complex.exp (Complex.I * (θ : ℂ) * (m : ℂ))
      correctedCNWeightedLHSℂ α dt u₀ 0 1 =
        cnWeightedRHSℂ paperBenchmarkParams α dy dt xfPrev xfNext u₀ 0 1 := by
    intro u₀
    dsimp only [u₀]
    rw [correctedCNWeightedLHSℂ_fourierSpatial, cnWeightedRHSℂ_fourierSpatial 0 (le_rfl : 1 ≤ 1)]
    simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, pow_one, pow_zero]
    congr 1
    have hmul : ((q : ℂ) - Z) * lam₀ = (q : ℂ) + Z := by
      dsimp only [lam₀]; exact mul_div_cancel₀ _ hqZ_ne
    calc (lam₀ ^ (2 - 1) - lam₀ ^ (1 - 1)) * (q : ℂ)
        = Z * (lam₀ + 1) + (((q : ℂ) - Z) * lam₀ - ((q : ℂ) + Z)) := by
          norm_num; ring
      _ = Z * (lam₀ + 1) := by rw [hmul, sub_self, add_zero]
  set A : ℂ := (q : ℂ) - Z
  have hA_ne : A ≠ 0 := hqZ_ne
  set B : ℂ := (q : ℂ) + Z - (q : ℂ) * Z
  set C : ℂ := (q : ℂ) * Z
  set d : ℂ := Complex.sqrt (B ^ 2 - 4 * A * C)
  set lam₁ : ℂ := (B + d) / (2 * A)
  have hlam₁_char : (q : ℂ) * lam₁ * (lam₁ - 1) = Z * (lam₁ + 1) * (lam₁ - (q : ℂ)) := by
    have hd : d ^ 2 = B ^ 2 - 4 * A * C := complex_sq_sqrt _
    have h2A_ne : (2 : ℂ) * A ≠ 0 := mul_ne_zero (by norm_num) hA_ne
    have h4A_ne : (4 : ℂ) * A ≠ 0 := mul_ne_zero (by norm_num) hA_ne
    have hmul : 2 * A * lam₁ = B + d := by dsimp only [lam₁]; exact mul_div_cancel₀ _ h2A_ne
    have h4 : 4 * A * (A * lam₁ ^ 2 - B * lam₁ + C) =
        (2 * A * lam₁ - B) ^ 2 - (B ^ 2 - 4 * A * C) := by ring
    rw [hmul, show B + d - B = d by ring, hd, sub_self] at h4
    have hpoly : A * lam₁ ^ 2 - B * lam₁ + C = 0 := (mul_eq_zero.mp h4).resolve_left h4A_ne
    have hdiff : (q : ℂ) * lam₁ * (lam₁ - 1) - Z * (lam₁ + 1) * (lam₁ - (q : ℂ)) =
        A * lam₁ ^ 2 - B * lam₁ + C := by
      dsimp only [A, B, C]; ring
    exact sub_eq_zero.mp (hdiff.trans hpoly)
  have hlam₁_ne : lam₁ ≠ 0 := by
    intro h0
    rw [h0] at hlam₁_char
    have hprod : (q : ℂ) * Z = 0 := by
      calc (q : ℂ) * Z
          = (q : ℂ) * 0 * (0 - 1) - Z * (0 + 1) * (0 - (q : ℂ)) := by ring
        _ = 0 := by rw [← hlam₁_char, sub_self]
    have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    have hZ_ne : Z ≠ 0 := fun hZ0 ↦ hZ_im (by change Z.im = 0; rw [hZ0, Complex.zero_im])
    exact mul_ne_zero hq_ne hZ_ne hprod
  have hu₁_eq : ∀ n j : ℕ, 1 ≤ j →
      let u₁ : ℕ → ℕ → ℂ := fun i m ↦ lam₁ ^ i * Complex.exp (Complex.I * (θ : ℂ) * (m : ℂ))
      correctedCNWeightedLHSℂ α dt u₁ (n + 1) j -
          (q : ℂ) * correctedCNWeightedLHSℂ α dt u₁ n j =
        cnWeightedRHSℂ paperBenchmarkParams α dy dt xfPrev xfNext u₁ (n + 1) j -
          (q : ℂ) * cnWeightedRHSℂ paperBenchmarkParams α dy dt xfPrev xfNext u₁ n j := by
    intro n j hj u₁
    dsimp only [u₁]
    rw [correctedCNWeightedLHSℂ_sub_mul]
    rw [cnWeightedRHSℂ_fourierSpatial (n + 1) hj, cnWeightedRHSℂ_fourierSpatial n hj]
    have hpow : (q : ℂ) * (lam₁ ^ (n + 2) - lam₁ ^ (n + 1)) =
        Z * ((lam₁ ^ (n + 2) + lam₁ ^ (n + 1)) - (q : ℂ) * (lam₁ ^ (n + 1) + lam₁ ^ n)) := by
      have hfac := congr_arg (fun z ↦ lam₁ ^ n * z) hlam₁_char
      rw [show lam₁ ^ (n + 2) = lam₁ ^ n * lam₁ ^ 2 by ring,
        show lam₁ ^ (n + 1) = lam₁ ^ n * lam₁ by ring]
      linear_combination hfac
    have hfac2 := congr_arg (fun z ↦ z * Complex.exp (Complex.I * (θ : ℂ) * (j : ℂ))) hpow
    linear_combination hfac2
  exact ⟨a, lam₀, lam₁, hZ_re, rfl, h0_lt, hv_scheme, hv_tendsto, hlam₀_ne, h0_lt, hu₀_eq,
    hlam₁_ne, h1_lt lam₁ hlam₁_char, hu₁_eq⟩

end FourierModeReduction

end
end Papers.arxiv_2512_06214

