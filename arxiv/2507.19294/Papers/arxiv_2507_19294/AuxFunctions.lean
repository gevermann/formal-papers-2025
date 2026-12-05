module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastiaan J. Braams,
   "A Better Linear Unbiased Estimator for Averages over Discrete Structures",
   arXiv:2507.19294 (v1), https://arxiv.org/abs/2507.19294v1 (arXiv math.ST, 2025-07-25).
   Original paper copyright (c) 2025 Bastiaan J. Braams, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2507_19294.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Auxiliary Functions for the Normalization Fixed-Point Operator

This module develops the differential, sign, Padé-remainder, and asymptotic properties of the
finite-sample auxiliary function $\psi_N(t) = (1 - (1 - t / N)^N)^{-1}$ (`iterAuxPsi`) and its
$N \to \infty$ exponential limit $\eta(t) = (1 - e^{-t})^{-1}$ (`iterLimitEta`) from
Bastiaan J. Braams, *A Better Linear Unbiased Estimator for Averages over Discrete Structures*
(`arXiv:2507.19294v1`, `main.tex`).

These estimates supply the termwise positivity, monotonicity, strict convexity, and contraction
ingredients for the normalization fixed-point iteration $Z = \phi(Z)$.

## Main declarations

- `Papers.arxiv_2507_19294.iterLimitEta_pos`,
  `Papers.arxiv_2507_19294.hasDerivAt_iterLimitEta`,
  `Papers.arxiv_2507_19294.neg_sq_mul_deriv_iterLimitEta`: positivity and first-derivative
  identities for $\eta(t) = (1 - e^{-t})^{-1}$.
- `Papers.arxiv_2507_19294.hasDerivAt_exp_neg_sub_pade`,
  `Papers.arxiv_2507_19294.exp_neg_sub_pade_pos`,
  `Papers.arxiv_2507_19294.sq_mul_deriv_sq_mul_deriv_iterLimitEta_corrected`,
  `Papers.arxiv_2507_19294.exists_counterexample_eta_paper_formula`,
  `Papers.arxiv_2507_19294.sq_mul_deriv_sq_mul_deriv_iterLimitEta_pos`: $[1, 1]$ Padé
  remainder positivity for $e^{-t}$ and second-derivative factorization and positivity for $\eta$.
- `Papers.arxiv_2507_19294.tendsto_iterAuxPsi_atTop`: pointwise convergence
  $\psi_N(t) \to \eta(t)$ as $N \to \infty$ for $0 < t$.
- `Papers.arxiv_2507_19294.iterAuxPsi_pos`,
  `Papers.arxiv_2507_19294.hasDerivAt_iterAuxPsi`,
  `Papers.arxiv_2507_19294.neg_sq_mul_deriv_iterAuxPsi`,
  `Papers.arxiv_2507_19294.neg_sq_mul_deriv_iterAuxPsi_eq_mul_sq`,
  `Papers.arxiv_2507_19294.neg_sq_mul_deriv_iterAuxPsi_pos`,
  `Papers.arxiv_2507_19294.neg_sq_mul_deriv_iterAuxPsi_at_N`: positivity, first-derivative
  formulas, sign on $(0, N)$, and vanishing at $t = N$ for $\psi_N$.
- `Papers.arxiv_2507_19294.sq_mul_deriv_sq_mul_deriv_iterAuxPsi`,
  `Papers.arxiv_2507_19294.sq_mul_deriv_sq_mul_deriv_iterAuxPsi_one`,
  `Papers.arxiv_2507_19294.one_add_half_mul_lt_rpow`,
  `Papers.arxiv_2507_19294.hasDerivAt_one_sub_div_pow_sub_pade`,
  `Papers.arxiv_2507_19294.one_sub_div_pow_sub_pade_pos`,
  `Papers.arxiv_2507_19294.sq_mul_deriv_sq_mul_deriv_iterAuxPsi_pos`,
  `Papers.arxiv_2507_19294.deriv_sq_mul_deriv_iterAuxPsi_pos`: second-derivative
  factorization, $N = 1$ boundary check, rational-power remainder bound, and strict positivity of
  $(t^2 \psi_N'(t))'$ on $(0, N)$ for $2 \le N$.
- `Papers.arxiv_2507_19294.tendsto_neg_sq_mul_deriv_iterAuxPsi_nhdsWithin_zero`,
  `Papers.arxiv_2507_19294.neg_sq_mul_deriv_iterAuxPsi_lt_one`: right-hand limit at $0$ and
  strict upper bound $-t^2 \psi_N'(t) < 1$ on $(0, N)$ for $2 \le N$.

## Source correspondence

- Exponential limit auxiliary $\eta$ (`main.tex`, lines 167–174):
  `iterLimitEta_pos`, `hasDerivAt_iterLimitEta`, `neg_sq_mul_deriv_iterLimitEta`,
  `hasDerivAt_exp_neg_sub_pade`, `exp_neg_sub_pade_pos`,
  `sq_mul_deriv_sq_mul_deriv_iterLimitEta_corrected`,
  `exists_counterexample_eta_paper_formula`, `sq_mul_deriv_sq_mul_deriv_iterLimitEta_pos`,
  `tendsto_iterAuxPsi_atTop`.
- Finite-$N$ auxiliary $\psi_N$ and `eq:psipp` (`main.tex`,
  lines 159–188): `iterAuxPsi_pos`, `hasDerivAt_iterAuxPsi`, `neg_sq_mul_deriv_iterAuxPsi`,
  `neg_sq_mul_deriv_iterAuxPsi_eq_mul_sq`, `neg_sq_mul_deriv_iterAuxPsi_pos`,
  `neg_sq_mul_deriv_iterAuxPsi_at_N`, `sq_mul_deriv_sq_mul_deriv_iterAuxPsi`,
  `sq_mul_deriv_sq_mul_deriv_iterAuxPsi_one`, `one_add_half_mul_lt_rpow`,
  `hasDerivAt_one_sub_div_pow_sub_pade`, `one_sub_div_pow_sub_pade_pos`,
  `sq_mul_deriv_sq_mul_deriv_iterAuxPsi_pos`, `deriv_sq_mul_deriv_iterAuxPsi_pos`,
  `tendsto_neg_sq_mul_deriv_iterAuxPsi_nhdsWithin_zero`, `neg_sq_mul_deriv_iterAuxPsi_lt_one`.

## Formalization Notes

- In `main.tex` (line 168), the inline factorization of
  $t^2 (t^2 \eta'(t))'$ displays $(1 - e^{-t})$ in place of $(1 - e^{-t})^{-3}$. Because
  $1 - e^{-t} > 0$ for $t > 0$, both $(1 - e^{-t})$ and $(1 - e^{-t})^{-3}$ are strictly positive,
  so the sign conclusion $0 < t^2 (t^2 \eta'(t))'$ is unaffected. The corrected identity is proved
  in `sq_mul_deriv_sq_mul_deriv_iterLimitEta_corrected`, while
  `exists_counterexample_eta_paper_formula` witnesses the exponent discrepancy at $t = 1$; see
  `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped BigOperators Topology

namespace Papers.arxiv_2507_19294

/-! ### Exponential limit auxiliary $\eta(t) = (1 - e^{-t})^{-1}$ -/

/-- For `0 < t`, the exponential limit auxiliary function `iterLimitEta t = (1 - e^{-t})⁻¹` is
strictly positive. -/
theorem iterLimitEta_pos {t : ℝ} (ht : 0 < t) : 0 < iterLimitEta t := by
  rw [iterLimitEta_def, inv_pos, sub_pos]
  exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)

/-- Derivative of `iterLimitEta` at any nonzero real argument `t ≠ 0`:
$\eta'(t) = -e^{-t} / (1 - e^{-t})^2$. -/
theorem hasDerivAt_iterLimitEta {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt iterLimitEta (-Real.exp (-t) / (1 - Real.exp (-t)) ^ 2) t := by
  have hfun : iterLimitEta = fun x : ℝ ↦ (1 - Real.exp (-x))⁻¹ := funext iterLimitEta_def
  rw [hfun]
  have hne : 1 - Real.exp (-t) ≠ 0 := by
    refine sub_ne_zero.mpr fun h ↦ ht ?_
    have hexp : Real.exp (-t) = Real.exp 0 := by rw [Real.exp_zero]; exact h.symm
    exact neg_eq_zero.mp (Real.exp_injective hexp)
  have hinner : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) (Real.exp (-t)) t := by
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-t) * (-1)) t :=
      (hasDerivAt_neg t).exp
    exact ((hasDerivAt_const t (1 : ℝ)).sub hexp).congr_deriv (by ring)
  exact hinner.inv hne

/-- Scaled first-derivative identity $-t^2 \eta'(t) = t^2 e^{-t} / (1 - e^{-t})^2$ for `t ≠ 0`. -/
theorem neg_sq_mul_deriv_iterLimitEta {t : ℝ} (ht : t ≠ 0) :
    -t ^ 2 * deriv iterLimitEta t = t ^ 2 * Real.exp (-t) / (1 - Real.exp (-t)) ^ 2 := by
  rw [(hasDerivAt_iterLimitEta ht).deriv]
  ring

/-- Derivative of the $[1, 1]$ Padé remainder $x \mapsto e^{-x} - (1 - x / 2) / (1 + x / 2)$ for
`-2 < t`. -/
theorem hasDerivAt_exp_neg_sub_pade {t : ℝ} (ht : -2 < t) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-x) - (1 - x / 2) / (1 + x / 2))
      (-Real.exp (-t) + (1 + t / 2) ^ (-2 : ℤ)) t := by
  have hden : 1 + t / 2 ≠ 0 := by linarith
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-t) * (-1)) t :=
    (hasDerivAt_neg t).exp
  have hnum_d : HasDerivAt (fun x : ℝ ↦ 1 - x / 2) (0 - (1 : ℝ) / 2) t :=
    (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).div_const 2)
  have hden_d : HasDerivAt (fun x : ℝ ↦ 1 + x / 2) (0 + (1 : ℝ) / 2) t :=
    (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).div_const 2)
  refine (hexp.sub (hnum_d.div hden_d hden)).congr_deriv ?_
  rw [zpow_neg, zpow_two]
  field_simp [hden]
  ring

/-- Strict positivity of the $[1, 1]$ Padé remainder $e^{-t} - (1 - t / 2) / (1 + t / 2)$ for
`0 < t`. -/
theorem exp_neg_sub_pade_pos {t : ℝ} (ht : 0 < t) :
    0 < Real.exp (-t) - (1 - t / 2) / (1 + t / 2) := by
  let g : ℝ → ℝ := fun x ↦ Real.exp (-x) - (1 - x / 2) / (1 + x / 2)
  have hcont : ContinuousOn g (Set.Icc 0 t) := by
    intro x hx
    exact (hasDerivAt_exp_neg_sub_pade (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ interior (Set.Icc 0 t), 0 < deriv g x := by
    rw [interior_Icc]
    intro x hx
    rw [(hasDerivAt_exp_neg_sub_pade (by linarith [hx.1])).deriv,
      show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast]
    have hx2_ne : x / 2 ≠ 0 := by linarith [hx.1]
    have hlt_exp : 1 + x / 2 < Real.exp (x / 2) := by
      linarith [Real.add_one_lt_exp hx2_ne]
    have hpos_base : 0 < 1 + x / 2 := by linarith [hx.1]
    have hsq_lt : (1 + x / 2) ^ 2 < Real.exp x := by
      calc (1 + x / 2) ^ 2 < Real.exp (x / 2) ^ 2 :=
            pow_lt_pow_left₀ hlt_exp hpos_base.le (by norm_num)
        _ = Real.exp (x / 2 + x / 2) := by rw [sq, ← Real.exp_add]
        _ = Real.exp x := by rw [add_halves]
    have hinv_lt : Real.exp (-x) < ((1 + x / 2) ^ 2)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_strictAnti₀ (pow_pos hpos_base 2) hsq_lt
    linarith
  have hmono := strictMonoOn_of_deriv_pos (convex_Icc 0 t) hcont hderiv
  have h0t : g 0 < g t := hmono ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht
  have hg0 : g 0 = 0 := by simp [g]
  linarith

/-- Exact second-derivative factorization for `iterLimitEta` on `0 < t`:
$t^2 (t^2 \eta'(t))' = t^3 e^{-t} (1 - e^{-t})^{-3} (2 + t) (e^{-t} - (1 - t/2)/(1 + t/2))$. -/
theorem sq_mul_deriv_sq_mul_deriv_iterLimitEta_corrected {t : ℝ} (ht : 0 < t) :
    t ^ 2 * deriv (fun x : ℝ ↦ x ^ 2 * deriv iterLimitEta x) t =
      t ^ 3 * Real.exp (-t) * (1 - Real.exp (-t)) ^ (-3 : ℤ) * (2 + t) *
        (Real.exp (-t) - (1 - t / 2) / (1 + t / 2)) := by
  have h1e_pos : 0 < 1 - Real.exp (-t) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  have h1e_ne : 1 - Real.exp (-t) ≠ 0 := h1e_pos.ne'
  have hpade_ne : 1 + t / 2 ≠ 0 := by linarith
  have hev : (fun x : ℝ ↦ x ^ 2 * deriv iterLimitEta x) =ᶠ[𝓝 t]
      (fun x : ℝ ↦ -x ^ 2 * Real.exp (-x) / (1 - Real.exp (-x)) ^ 2) := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    rw [(hasDerivAt_iterLimitEta hx.ne').deriv]
    ring
  have hnum_d : HasDerivAt (fun x : ℝ ↦ -x ^ 2 * Real.exp (-x))
      (-(2 * t) * Real.exp (-t) + -t ^ 2 * (Real.exp (-t) * (-1))) t := by
    have hsq : HasDerivAt (fun x : ℝ ↦ -x ^ 2) (-(2 * t)) t := by
      refine (((hasDerivAt_id t).pow 2).neg).congr_deriv ?_
      simp only [id_eq]
      ring
    exact hsq.mul (hasDerivAt_neg t).exp
  have hden_d : HasDerivAt (fun x : ℝ ↦ (1 - Real.exp (-x)) ^ 2)
      (2 * (1 - Real.exp (-t)) ^ 1 * (0 - Real.exp (-t) * (-1))) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_neg t).exp).pow 2
  have hquot : HasDerivAt (fun x : ℝ ↦ x ^ 2 * deriv iterLimitEta x)
      (((-(2 * t) * Real.exp (-t) + -t ^ 2 * (Real.exp (-t) * (-1))) *
          (1 - Real.exp (-t)) ^ 2 -
        (-t ^ 2 * Real.exp (-t)) *
          (2 * (1 - Real.exp (-t)) ^ 1 * (0 - Real.exp (-t) * (-1)))) /
        ((1 - Real.exp (-t)) ^ 2) ^ 2) t :=
    (hnum_d.div hden_d (pow_ne_zero 2 h1e_ne)).congr_of_eventuallyEq hev
  rw [hquot.deriv, show (-3 : ℤ) = -(3 : ℕ) by rfl, zpow_neg, zpow_natCast]
  field_simp [h1e_ne, hpade_ne]
  ring

/-- Concrete witness (`t = 1`) showing that replacing $(1 - e^{-t})^{-3}$ by $(1 - e^{-t})$ in the
factorization of $t^2 (t^2 \eta'(t))'$ does not hold. -/
theorem exists_counterexample_eta_paper_formula :
    ∃ t : ℝ, 0 < t ∧
      t ^ 2 * deriv (fun x : ℝ ↦ x ^ 2 * deriv iterLimitEta x) t ≠
        t ^ 3 * Real.exp (-t) * (1 - Real.exp (-t)) * (2 + t) *
          (Real.exp (-t) - (1 - t / 2) / (1 + t / 2)) := by
  refine ⟨1, one_pos, ?_⟩
  rw [sq_mul_deriv_sq_mul_deriv_iterLimitEta_corrected one_pos]
  intro h
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h1e_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr hexp_lt
  have h1e_lt : 1 - Real.exp (-1) < 1 := sub_lt_self 1 hexp_pos
  have hpade_pos : 0 < Real.exp (-1) - (1 - (1 : ℝ) / 2) / (1 + (1 : ℝ) / 2) :=
    exp_neg_sub_pade_pos one_pos
  have hzpow_gt : 1 < (1 - Real.exp (-1)) ^ (-3 : ℤ) := by
    rw [show (-3 : ℤ) = -(3 : ℕ) by rfl, zpow_neg, zpow_natCast]
    exact (one_lt_inv₀ (pow_pos h1e_pos 3)).mpr (pow_lt_one₀ h1e_pos.le h1e_lt (by omega))
  have hdiff_pos : 0 < (1 - Real.exp (-1)) ^ (-3 : ℤ) - (1 - Real.exp (-1)) := by linarith
  have hprod_pos : 0 < ((1 - Real.exp (-1)) ^ (-3 : ℤ) - (1 - Real.exp (-1))) *
      (Real.exp (-1) * 3 * (Real.exp (-1) - (1 - (1 : ℝ) / 2) / (1 + (1 : ℝ) / 2))) :=
    mul_pos hdiff_pos (mul_pos (mul_pos hexp_pos (by norm_num)) hpade_pos)
  have hprod_zero : ((1 - Real.exp (-1)) ^ (-3 : ℤ) - (1 - Real.exp (-1))) *
      (Real.exp (-1) * 3 * (Real.exp (-1) - (1 - (1 : ℝ) / 2) / (1 + (1 : ℝ) / 2))) = 0 := by
    linarith
  exact hprod_pos.ne' hprod_zero

/-- Strict positivity $0 < t^2 (t^2 \eta'(t))'$ for all `0 < t`. -/
theorem sq_mul_deriv_sq_mul_deriv_iterLimitEta_pos {t : ℝ} (ht : 0 < t) :
    0 < t ^ 2 * deriv (fun x : ℝ ↦ x ^ 2 * deriv iterLimitEta x) t := by
  rw [sq_mul_deriv_sq_mul_deriv_iterLimitEta_corrected ht]
  have h1e_pos : 0 < 1 - Real.exp (-t) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  refine mul_pos (mul_pos (mul_pos (mul_pos (pow_pos ht 3) (Real.exp_pos (-t)))
    (zpow_pos h1e_pos (-3))) (by linarith)) (exp_neg_sub_pade_pos ht)

/-! ### Pointwise $N \to \infty$ limit -/

/-- Pointwise convergence $\psi_N(t) \to \eta(t)$ as $N \to \infty$ for `0 < t`. -/
theorem tendsto_iterAuxPsi_atTop {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℕ ↦ iterAuxPsi N t) atTop (𝓝 (iterLimitEta t)) := by
  simp_rw [iterAuxPsi_def]
  rw [iterLimitEta_def]
  have hpow : Tendsto (fun N : ℕ ↦ (1 - t / (N : ℝ)) ^ N) atTop (𝓝 (Real.exp (-t))) :=
    (Real.tendsto_one_add_div_pow_exp (-t)).congr fun N ↦ by ring
  have hne : 1 - Real.exp (-t) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).ne'
  exact (tendsto_const_nhds.sub hpow).inv₀ hne

/-! ### Finite-$N$ auxiliary $\psi_N(t) = (1 - (1 - t / N)^N)^{-1}$ -/

/-- Strict positivity of `iterAuxPsi N t` for `1 ≤ N` and `0 < t ≤ N`. -/
theorem iterAuxPsi_pos {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht0 : 0 < t) (htN : t ≤ N) :
    0 < iterAuxPsi N t := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hdiv_pos : 0 < t / N := div_pos ht0 hNpos
  have hdiv_le : t / N ≤ 1 := (div_le_one hNpos).mpr htN
  rw [iterAuxPsi_def, inv_pos, sub_pos]
  exact pow_lt_one₀ (sub_nonneg.mpr hdiv_le) (sub_lt_self 1 hdiv_pos) (by omega)

/-- First derivative of `iterAuxPsi N` on `0 < t ≤ N` for `1 ≤ N`:
$\psi_N'(t) = -(1 - t / N)^{N - 1} \psi_N(t)^2$. -/
theorem hasDerivAt_iterAuxPsi {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht0 : 0 < t) (htN : t ≤ N) :
    HasDerivAt (iterAuxPsi N) (-(1 - t / N) ^ (N - 1) * (iterAuxPsi N t) ^ 2) t := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpsi_pos : 0 < iterAuxPsi N t := iterAuxPsi_pos hN ht0 htN
  have hden_ne : 1 - (1 - t / N) ^ N ≠ 0 := by
    rw [iterAuxPsi_def, inv_pos] at hpsi_pos
    exact hpsi_pos.ne'
  have hfun : iterAuxPsi N = fun x : ℝ ↦ (1 - (1 - x / N) ^ N)⁻¹ := funext (iterAuxPsi_def N)
  rw [hfun]
  have hbase : HasDerivAt (fun x : ℝ ↦ 1 - x / N) (0 - 1 / (N : ℝ)) t :=
    (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).div_const (N : ℝ))
  have hinner : HasDerivAt (fun x : ℝ ↦ 1 - (1 - x / N) ^ N) ((1 - t / N) ^ (N - 1)) t := by
    refine ((hasDerivAt_const t (1 : ℝ)).sub (hbase.pow N)).congr_deriv ?_
    field_simp [hN0]
    ring
  refine (hinner.inv hden_ne).congr_deriv ?_
  rw [inv_pow]
  ring

/-- Quotient-form identity $-t^2 \psi_N'(t) = t^2 (1 - t / N)^{N - 1} / (1 - (1 - t / N)^N)^2$
for `1 ≤ N` and `0 < t ≤ N`. -/
theorem neg_sq_mul_deriv_iterAuxPsi {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht0 : 0 < t) (htN : t ≤ N) :
    -t ^ 2 * deriv (iterAuxPsi N) t =
      t ^ 2 * (1 - t / N) ^ (N - 1) / (1 - (1 - t / N) ^ N) ^ 2 := by
  rw [(hasDerivAt_iterAuxPsi hN ht0 htN).deriv, iterAuxPsi_def, inv_pow]
  ring

/-- Product-form identity $-t^2 \psi_N'(t) = t^2 (1 - t / N)^{N - 1} \psi_N(t)^2$ for `1 ≤ N` and
`0 < t ≤ N`. -/
theorem neg_sq_mul_deriv_iterAuxPsi_eq_mul_sq {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht0 : 0 < t)
    (htN : t ≤ N) :
    -t ^ 2 * deriv (iterAuxPsi N) t =
      t ^ 2 * (1 - t / N) ^ (N - 1) * (iterAuxPsi N t) ^ 2 := by
  rw [(hasDerivAt_iterAuxPsi hN ht0 htN).deriv]
  ring

/-- Strict positivity $0 < -t^2 \psi_N'(t)$ on the open interval `0 < t < N` for `1 ≤ N`. -/
theorem neg_sq_mul_deriv_iterAuxPsi_pos {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht0 : 0 < t)
    (htN : t < N) :
    0 < -t ^ 2 * deriv (iterAuxPsi N) t := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h1t : 0 < 1 - t / N := sub_pos.mpr ((div_lt_one hNpos).mpr htN)
  rw [neg_sq_mul_deriv_iterAuxPsi_eq_mul_sq hN ht0 htN.le]
  exact mul_pos (mul_pos (pow_pos ht0 2) (pow_pos h1t (N - 1)))
    (pow_pos (iterAuxPsi_pos hN ht0 htN.le) 2)

/-- Boundary vanishing $-N^2 \psi_N'(N) = 0$ at `t = N` when `2 ≤ N`. -/
theorem neg_sq_mul_deriv_iterAuxPsi_at_N {N : ℕ} (hN : 2 ≤ N) :
    -(N : ℝ) ^ 2 * deriv (iterAuxPsi N) N = 0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [neg_sq_mul_deriv_iterAuxPsi_eq_mul_sq (by omega) hNpos le_rfl, div_self hNpos.ne', sub_self,
    zero_pow (by omega), mul_zero, zero_mul]

/-- Factored second-derivative identity for `iterAuxPsi N` on `0 < t < N` (`1 ≤ N`):
$$t^2 (t^2 \psi_N'(t))' = t^3 (-\psi_N'(t)) \psi_N(t) (1 - t/N)^{-1} (2 + t - t/N)
  \left((1 - t/N)^N - \frac{2 - t - t/N}{2 + t - t/N}\right).$$ -/
theorem sq_mul_deriv_sq_mul_deriv_iterAuxPsi {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht0 : 0 < t)
    (htN : t < N) :
    t ^ 2 * deriv (fun x : ℝ ↦ x ^ 2 * deriv (iterAuxPsi N) x) t =
      t ^ 3 * (-deriv (iterAuxPsi N) t) * iterAuxPsi N t * (1 - t / N)⁻¹ *
        (2 + t - t / N) * ((1 - t / N) ^ N - (2 - t - t / N) / (2 + t - t / N)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have hw_pos : 0 < 1 - t / N := sub_pos.mpr ((div_lt_one hNpos).mpr htN)
  have hw_ne : 1 - t / N ≠ 0 := hw_pos.ne'
  have h1u_pos : 0 < 1 - (1 - t / N) ^ N :=
    sub_pos.mpr (pow_lt_one₀ hw_pos.le (sub_lt_self 1 (div_pos ht0 hNpos)) (by omega))
  have h1u_ne : 1 - (1 - t / N) ^ N ≠ 0 := h1u_pos.ne'
  have h2t_pos : 0 < 2 + t - t / N := by
    have hlt : t / N < 1 := (div_lt_one hNpos).mpr htN
    linarith
  have h2t_ne : 2 + t - t / N ≠ 0 := h2t_pos.ne'
  have hpow_split : ∀ u : ℝ, u ^ N = u ^ (N - 1) * u := fun u ↦ by
    rw [← pow_succ, Nat.sub_add_cancel hN]
  have hev : (fun x : ℝ ↦ x ^ 2 * deriv (iterAuxPsi N) x) =ᶠ[𝓝 t]
      (fun x : ℝ ↦ (-x ^ 2 * (1 - x / N) ^ N) /
        ((1 - x / N) * (1 - (1 - x / N) ^ N) ^ 2)) := by
    filter_upwards [Ioo_mem_nhds ht0 htN] with x hx
    have hwx_pos : 0 < 1 - x / N := sub_pos.mpr ((div_lt_one hNpos).mpr hx.2)
    have hwx_ne : 1 - x / N ≠ 0 := hwx_pos.ne'
    have h1ux_ne : 1 - (1 - x / N) ^ N ≠ 0 :=
      (sub_pos.mpr (pow_lt_one₀ hwx_pos.le (sub_lt_self 1 (div_pos hx.1 hNpos)) (by omega))).ne'
    rw [(hasDerivAt_iterAuxPsi hN hx.1 hx.2.le).deriv, iterAuxPsi_def, inv_pow,
      hpow_split (1 - x / N)]
    rw [hpow_split (1 - x / N)] at h1ux_ne
    generalize (1 - x / (N : ℝ)) ^ (N - 1) = vx at h1ux_ne ⊢
    generalize 1 - x / (N : ℝ) = wx at hwx_ne h1ux_ne ⊢
    field_simp [hwx_ne, h1ux_ne]
  have hw_d : HasDerivAt (fun x : ℝ ↦ 1 - x / N) (-(N : ℝ)⁻¹) t := by
    refine ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).div_const (N : ℝ))).congr_deriv ?_
    ring
  have hu_d : HasDerivAt (fun x : ℝ ↦ (1 - x / N) ^ N) (-(1 - t / N) ^ (N - 1)) t := by
    refine (hw_d.pow N).congr_deriv ?_
    field_simp [hN0]
  have hnum_d : HasDerivAt (fun x : ℝ ↦ -x ^ 2 * (1 - x / N) ^ N)
      (-(2 * t) * (1 - t / N) ^ N + -t ^ 2 * -(1 - t / N) ^ (N - 1)) t := by
    have hsq : HasDerivAt (fun x : ℝ ↦ -x ^ 2) (-(2 * t)) t := by
      refine (((hasDerivAt_id t).pow 2).neg).congr_deriv ?_
      simp only [id_eq]
      ring
    exact hsq.mul hu_d
  have hden_d : HasDerivAt (fun x : ℝ ↦ (1 - x / N) * (1 - (1 - x / N) ^ N) ^ 2)
      (-(N : ℝ)⁻¹ * (1 - (1 - t / N) ^ N) ^ 2 +
        (1 - t / N) * (2 * (1 - (1 - t / N) ^ N) ^ 1 * (0 - -(1 - t / N) ^ (N - 1)))) t :=
    hw_d.mul (((hasDerivAt_const t (1 : ℝ)).sub hu_d).pow 2)
  have hden_ne : (1 - t / N) * (1 - (1 - t / N) ^ N) ^ 2 ≠ 0 :=
    mul_ne_zero hw_ne (pow_ne_zero 2 h1u_ne)
  have hquot := (hnum_d.div hden_d hden_ne).congr_of_eventuallyEq hev
  have hN_inv : -(N : ℝ)⁻¹ = ((1 - t / N) - 1) / t := by
    field_simp [hN0, ht0.ne']
    ring
  have hp1 : 2 + t - t / N = 1 + t + (1 - t / N) := by ring
  have hp2 : 2 - t - t / N = 1 - t + (1 - t / N) := by ring
  rw [hquot.deriv, (hasDerivAt_iterAuxPsi hN ht0 htN.le).deriv, iterAuxPsi_def, inv_pow,
    hpow_split (1 - t / N), hN_inv, hp1, hp2]
  rw [hpow_split (1 - t / N)] at h1u_ne
  rw [hp1] at h2t_ne
  generalize (1 - t / (N : ℝ)) ^ (N - 1) = v at h1u_ne ⊢
  generalize 1 - t / (N : ℝ) = w at hw_ne h1u_ne h2t_ne ⊢
  have ht_ne : t ≠ 0 := ht0.ne'
  field_simp [ht_ne, hw_ne, h1u_ne, h2t_ne]
  ring

/-- Boundary sanity check at `N = 1`: for `0 < t < 1`, $t^2 (t^2 \psi_1'(t))' = 0$. -/
theorem sq_mul_deriv_sq_mul_deriv_iterAuxPsi_one {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    t ^ 2 * deriv (fun x : ℝ ↦ x ^ 2 * deriv (iterAuxPsi 1) x) t = 0 := by
  rw [sq_mul_deriv_sq_mul_deriv_iterAuxPsi le_rfl ht0 (by simpa using ht1)]
  simp only [Nat.cast_one, div_one, pow_one, add_sub_cancel_right]
  have hzero : 1 - t - (2 - t - t) / 2 = 0 := by ring
  rw [hzero, mul_zero]

/-- Strict inequality $1 + (1 - N^{-1}) t / 2 < (1 - t / N)^{(1 - N) / 2}$ for `2 ≤ N` and
`0 < t < N`. -/
theorem one_add_half_mul_lt_rpow {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht0 : 0 < t) (htN : t < N) :
    1 + (1 - (N : ℝ)⁻¹) * t / 2 < (1 - t / N) ^ (((1 : ℝ) - N) / 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have hNgt1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  let x : ℝ := t / N
  let r : ℝ := ((N : ℝ) - 1) / 2
  have hx0 : 0 < x := div_pos ht0 hNpos
  have hx1 : x < 1 := (div_lt_one hNpos).mpr htN
  have hr : 0 < r := by dsimp [r]; linarith
  let h : ℝ → ℝ := fun y ↦ Real.log (1 + r * y) + r * Real.log (1 - y)
  have hderiv_at : ∀ y ∈ Set.Icc 0 x,
      HasDerivAt h (-r * (1 + r) * y / ((1 + r * y) * (1 - y))) y := by
    intro y hy
    have h1ry : 0 < 1 + r * y := by nlinarith [hy.1]
    have h1y : 0 < 1 - y := by linarith [hy.2]
    have hd1 : HasDerivAt (fun z : ℝ ↦ Real.log (1 + r * z)) ((0 + r * 1) / (1 + r * y)) y :=
      ((hasDerivAt_const y (1 : ℝ)).add ((hasDerivAt_id y).const_mul r)).log h1ry.ne'
    have hd2 : HasDerivAt (fun z : ℝ ↦ r * Real.log (1 - z)) (r * ((0 - 1) / (1 - y))) y :=
      (((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).log h1y.ne').const_mul r
    refine (hd1.add hd2).congr_deriv ?_
    field_simp [h1ry.ne', h1y.ne']
    ring
  have hcont : ContinuousOn h (Set.Icc 0 x) := fun y hy ↦
    (hderiv_at y hy).continuousAt.continuousWithinAt
  have hderiv_neg : ∀ y ∈ interior (Set.Icc 0 x), deriv h y < 0 := by
    rw [interior_Icc]
    intro y hy
    rw [(hderiv_at y ⟨hy.1.le, hy.2.le⟩).deriv]
    have h1ry : 0 < 1 + r * y := by nlinarith [hy.1]
    have h1y : 0 < 1 - y := by linarith [hy.2]
    have hnum_neg : -r * (1 + r) * y < 0 := by
      have hpos : 0 < r * (1 + r) * y := mul_pos (mul_pos hr (by linarith)) hy.1
      linarith
    exact div_neg_of_neg_of_pos hnum_neg (mul_pos h1ry h1y)
  have hanti := strictAntiOn_of_deriv_neg (convex_Icc 0 x) hcont hderiv_neg
  have hhx : h x < h 0 := hanti ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ hx0
  have hh0 : h 0 = 0 := by simp [h]
  have hlog_lt : Real.log (1 + r * x) < Real.log (1 - x) * (((1 : ℝ) - N) / 2) := by
    have hsum_neg : Real.log (1 + r * x) + r * Real.log (1 - x) < 0 := by linarith
    have hr_neg : -r = ((1 : ℝ) - N) / 2 := by dsimp [r]; ring
    rw [← hr_neg]
    linarith
  have h1rx_pos : 0 < 1 + r * x := by positivity
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
  have hexp_lt := Real.exp_lt_exp.mpr hlog_lt
  rw [Real.exp_log h1rx_pos, ← Real.rpow_def_of_pos h1x_pos] at hexp_lt
  have hlhs : 1 + (1 - (N : ℝ)⁻¹) * t / 2 = 1 + r * x := by
    dsimp [r, x]
    field_simp [hN0]
  rwa [hlhs]

/-- Derivative of the rational remainder $(1 - x / N)^N - (2 - x - x / N) / (2 + x - x / N)$ at
`0 ≤ t` for `1 ≤ N`. -/
theorem hasDerivAt_one_sub_div_pow_sub_pade {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun x : ℝ ↦ (1 - x / N) ^ N - (2 - x - x / N) / (2 + x - x / N))
      (-(1 - t / N) ^ (N - 1) + (1 + (1 - (N : ℝ)⁻¹) * t / 2) ^ (-2 : ℤ)) t := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have h1N : 1 / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hN)
  have hden_pos : 0 < 2 + t - t / N := by
    have hnonneg : 0 ≤ t * (1 - 1 / (N : ℝ)) := mul_nonneg ht (sub_nonneg.mpr h1N)
    have hrew : 2 + t - t / N = 2 + t * (1 - 1 / (N : ℝ)) := by ring
    linarith
  have hden_ne : 2 + t - t / N ≠ 0 := hden_pos.ne'
  have hhalf_ne : 1 + (1 - (N : ℝ)⁻¹) * t / 2 ≠ 0 := by
    have hrew : 1 + (1 - (N : ℝ)⁻¹) * t / 2 = (2 + t - t / N) / 2 := by
      field_simp [hN0]
      ring
    rw [hrew]
    positivity
  have hpow_d : HasDerivAt (fun x : ℝ ↦ (1 - x / N) ^ N) (-(1 - t / N) ^ (N - 1)) t := by
    have hbase : HasDerivAt (fun x : ℝ ↦ 1 - x / N) (0 - 1 / (N : ℝ)) t :=
      (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).div_const (N : ℝ))
    refine (hbase.pow N).congr_deriv ?_
    field_simp [hN0]
    ring
  have hnum_d : HasDerivAt (fun x : ℝ ↦ 2 - x - x / N) (0 - 1 - 1 / (N : ℝ)) t :=
    ((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t)).sub ((hasDerivAt_id t).div_const (N : ℝ))
  have hden_d : HasDerivAt (fun x : ℝ ↦ 2 + x - x / N) (0 + 1 - 1 / (N : ℝ)) t :=
    ((hasDerivAt_const t (2 : ℝ)).add (hasDerivAt_id t)).sub ((hasDerivAt_id t).div_const (N : ℝ))
  refine (hpow_d.sub (hnum_d.div hden_d hden_ne)).congr_deriv ?_
  rw [zpow_neg, zpow_two]
  field_simp [hN0, hden_ne, hhalf_ne]
  ring

/-- Strict positivity of $(1 - t / N)^N - (2 - t - t / N) / (2 + t - t / N)$ for `2 ≤ N` and
`0 < t < N`. -/
theorem one_sub_div_pow_sub_pade_pos {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht0 : 0 < t) (htN : t < N) :
    0 < (1 - t / N) ^ N - (2 - t - t / N) / (2 + t - t / N) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let g : ℝ → ℝ := fun x ↦ (1 - x / N) ^ N - (2 - x - x / N) / (2 + x - x / N)
  have hcont : ContinuousOn g (Set.Icc 0 t) := fun x hx ↦
    (hasDerivAt_one_sub_div_pow_sub_pade (by omega) hx.1).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ interior (Set.Icc 0 t), 0 < deriv g x := by
    rw [interior_Icc]
    intro x hx
    have hxN : x < N := hx.2.trans htN
    rw [(hasDerivAt_one_sub_div_pow_sub_pade (by omega) hx.1.le).deriv,
      show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast]
    have hrpow := one_add_half_mul_lt_rpow hN hx.1 hxN
    have h1N : (N : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hN)
    have hA_pos : 0 < 1 + (1 - (N : ℝ)⁻¹) * x / 2 := by
      have hterm_pos : 0 < (1 - (N : ℝ)⁻¹) * x / 2 :=
        div_pos (mul_pos (sub_pos.mpr h1N) hx.1) two_pos
      linarith
    have h1x_pos : 0 < 1 - x / N := sub_pos.mpr ((div_lt_one hNpos).mpr hxN)
    have hsq_lt : (1 + (1 - (N : ℝ)⁻¹) * x / 2) ^ 2 < ((1 - x / N) ^ (N - 1))⁻¹ := by
      calc (1 + (1 - (N : ℝ)⁻¹) * x / 2) ^ 2
          < ((1 - x / N) ^ (((1 : ℝ) - N) / 2)) ^ (2 : ℕ) :=
            pow_lt_pow_left₀ hrpow hA_pos.le (by norm_num)
        _ = (1 - x / N) ^ ((((1 : ℝ) - N) / 2) * (2 : ℕ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul h1x_pos.le]
        _ = (1 - x / N) ^ (-((N - 1 : ℕ) : ℝ)) := by
            congr 1
            rw [Nat.cast_sub (by omega), Nat.cast_one]
            ring
        _ = ((1 - x / N) ^ (N - 1))⁻¹ := by
            rw [Real.rpow_neg h1x_pos.le, Real.rpow_natCast]
    have hinv_lt : (1 - x / N) ^ (N - 1) < ((1 + (1 - (N : ℝ)⁻¹) * x / 2) ^ 2)⁻¹ :=
      (lt_inv_comm₀ (pow_pos hA_pos 2) (pow_pos h1x_pos (N - 1))).mp hsq_lt
    linarith
  have hmono := strictMonoOn_of_deriv_pos (convex_Icc 0 t) hcont hderiv
  have h0t : g 0 < g t := hmono ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0
  have hg0 : g 0 = 0 := by simp [g]
  linarith

/-- Strict positivity $0 < t^2 (t^2 \psi_N'(t))'$ on `0 < t < N` for `2 ≤ N`. -/
theorem sq_mul_deriv_sq_mul_deriv_iterAuxPsi_pos {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht0 : 0 < t)
    (htN : t < N) :
    0 < t ^ 2 * deriv (fun x : ℝ ↦ x ^ 2 * deriv (iterAuxPsi N) x) t := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hdiv_lt : t / N < 1 := (div_lt_one hNpos).mpr htN
  have hneg_deriv_pos : 0 < -deriv (iterAuxPsi N) t := by
    have hsq_pos := neg_sq_mul_deriv_iterAuxPsi_pos (by omega) ht0 htN
    have hrew : -t ^ 2 * deriv (iterAuxPsi N) t = t ^ 2 * (-deriv (iterAuxPsi N) t) := by ring
    rw [hrew] at hsq_pos
    exact pos_of_mul_pos_right hsq_pos (sq_nonneg t)
  rw [sq_mul_deriv_sq_mul_deriv_iterAuxPsi (by omega) ht0 htN]
  refine mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (pow_pos ht0 3) hneg_deriv_pos)
    (iterAuxPsi_pos (by omega) ht0 htN.le)) (inv_pos.mpr (sub_pos.mpr hdiv_lt))) (by linarith))
    (one_sub_div_pow_sub_pade_pos hN ht0 htN)

/-- Strict positivity $0 < (t^2 \psi_N'(t))'$ on `0 < t < N` for `2 ≤ N`. -/
theorem deriv_sq_mul_deriv_iterAuxPsi_pos {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht0 : 0 < t)
    (htN : t < N) :
    0 < deriv (fun x : ℝ ↦ x ^ 2 * deriv (iterAuxPsi N) x) t :=
  pos_of_mul_pos_right (sq_mul_deriv_sq_mul_deriv_iterAuxPsi_pos hN ht0 htN) (sq_nonneg t)

private lemma neg_sq_mul_deriv_iterAuxPsi_eq_div_geom_sum {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht0 : 0 < t) (htN : t ≤ N) :
    -t ^ 2 * deriv (iterAuxPsi N) t =
      (N : ℝ) ^ 2 * (1 - t / N) ^ (N - 1) / (∑ k ∈ Finset.range N, (1 - t / N) ^ k) ^ 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht_ne : t ≠ 0 := ht0.ne'
  have hgeom : 1 - (1 - t / N) ^ N = (∑ k ∈ Finset.range N, (1 - t / N) ^ k) * (t / N) := by
    have h := geom_sum_mul_neg (1 - t / N) N
    have hsub : 1 - (1 - t / N) = t / N := by ring
    rw [hsub] at h
    exact h.symm
  rw [neg_sq_mul_deriv_iterAuxPsi hN ht0 htN, hgeom]
  have hden_eq : ((∑ k ∈ Finset.range N, (1 - t / N) ^ k) * (t / N)) ^ 2 =
      (t ^ 2 / (N : ℝ) ^ 2) * (∑ k ∈ Finset.range N, (1 - t / N) ^ k) ^ 2 := by ring
  rw [hden_eq]
  field_simp [hN0, ht_ne]

/-- Right-hand limit $\lim_{t \to 0^+} (-t^2 \psi_N'(t)) = 1$ for `1 ≤ N`. -/
theorem tendsto_neg_sq_mul_deriv_iterAuxPsi_nhdsWithin_zero {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun t : ℝ ↦ -t ^ 2 * deriv (iterAuxPsi N) t) (𝓝[>] 0) (𝓝 1) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  let F : ℝ → ℝ := fun t ↦
    (N : ℝ) ^ 2 * (1 - t / N) ^ (N - 1) / (∑ k ∈ Finset.range N, (1 - t / N) ^ k) ^ 2
  have hF0_den : (∑ _k ∈ Finset.range N, (1 - (0 : ℝ) / N) ^ _k) ^ 2 ≠ 0 := by
    simp [hN0]
  have hF_cont : ContinuousAt F 0 := by
    dsimp [F]
    fun_prop (disch := exact hF0_den)
  have hF0 : F 0 = 1 := by
    simp [F, hN0]
  have hev : F =ᶠ[𝓝[>] 0] fun t : ℝ ↦ -t ^ 2 * deriv (iterAuxPsi N) t := by
    filter_upwards [Ioo_mem_nhdsGT hNpos] with t ht
    exact (neg_sq_mul_deriv_iterAuxPsi_eq_div_geom_sum hN ht.1 ht.2.le).symm
  exact (hF0 ▸ hF_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev

/-- Strict upper bound $-t^2 \psi_N'(t) < 1$ on `0 < t < N` for `2 ≤ N`. -/
theorem neg_sq_mul_deriv_iterAuxPsi_lt_one {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht0 : 0 < t)
    (htN : t < N) :
    -t ^ 2 * deriv (iterAuxPsi N) t < 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let u : ℝ := 1 - t / N
  have hu0 : 0 < u := sub_pos.mpr ((div_lt_one hNpos).mpr htN)
  have hu1 : u < 1 := sub_lt_self 1 (div_pos ht0 hNpos)
  rw [neg_sq_mul_deriv_iterAuxPsi_eq_div_geom_sum (by omega) ht0 htN.le]
  change (N : ℝ) ^ 2 * u ^ (N - 1) / (∑ k ∈ Finset.range N, u ^ k) ^ 2 < 1
  have hS_pos : 0 < ∑ k ∈ Finset.range N, u ^ k :=
    Finset.sum_pos (fun k _ ↦ pow_pos hu0 k) ⟨0, Finset.mem_range.mpr (by omega)⟩
  rw [div_lt_one (pow_pos hS_pos 2)]
  let v : ℝ := Real.sqrt (u ^ (N - 1))
  have hv_nonneg : 0 ≤ v := Real.sqrt_nonneg _
  have hv_sq : v ^ 2 = u ^ (N - 1) := Real.sq_sqrt (pow_nonneg hu0.le (N - 1))
  have hpair_le : ∀ k ∈ Finset.range N, 2 * v ≤ u ^ k + u ^ (N - 1 - k) := by
    intro k hk
    have hk_lt : k < N := Finset.mem_range.mp hk
    have hprod : u ^ k * u ^ (N - 1 - k) = v ^ 2 := by
      rw [← pow_add, show k + (N - 1 - k) = N - 1 by omega, hv_sq]
    have hsq_nonneg : 0 ≤ (u ^ k - u ^ (N - 1 - k)) ^ 2 := sq_nonneg _
    have hsq_le : (2 * v) ^ 2 ≤ (u ^ k + u ^ (N - 1 - k)) ^ 2 := by nlinarith
    nlinarith [pow_pos hu0 k, pow_pos hu0 (N - 1 - k)]
  have hpair_lt : 2 * v < u ^ 0 + u ^ (N - 1 - 0) := by
    have hprod : u ^ 0 * u ^ (N - 1 - 0) = v ^ 2 := by
      rw [pow_zero, one_mul, Nat.sub_zero, hv_sq]
    have huN1_lt : u ^ (N - 1 - 0) < u ^ 0 := by
      rw [pow_zero, Nat.sub_zero]
      exact pow_lt_one₀ hu0.le hu1 (by omega)
    have hsq_pos : 0 < (u ^ 0 - u ^ (N - 1 - 0)) ^ 2 := sq_pos_of_pos (sub_pos.mpr huN1_lt)
    have hsq_lt : (2 * v) ^ 2 < (u ^ 0 + u ^ (N - 1 - 0)) ^ 2 := by nlinarith
    nlinarith [pow_pos hu0 0, pow_pos hu0 (N - 1 - 0)]
  have hsum_lt : ∑ _k ∈ Finset.range N, (2 * v) <
      ∑ k ∈ Finset.range N, (u ^ k + u ^ (N - 1 - k)) :=
    Finset.sum_lt_sum hpair_le ⟨0, Finset.mem_range.mpr (by omega), hpair_lt⟩
  have hrefl : ∑ k ∈ Finset.range N, u ^ (N - 1 - k) = ∑ k ∈ Finset.range N, u ^ k :=
    Finset.sum_range_reflect (fun k ↦ u ^ k) N
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib, hrefl] at hsum_lt
  have hNv_lt : (N : ℝ) * v < ∑ k ∈ Finset.range N, u ^ k := by linarith
  calc (N : ℝ) ^ 2 * u ^ (N - 1)
      = ((N : ℝ) * v) ^ 2 := by rw [mul_pow, hv_sq]
    _ < (∑ k ∈ Finset.range N, u ^ k) ^ 2 :=
        pow_lt_pow_left₀ hNv_lt (mul_nonneg hNpos.le hv_nonneg) (by norm_num)

end Papers.arxiv_2507_19294
