module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayantan Choudhury, Nicolas Loizou,
   "Extragradient Method for $(L_0, L_1)$-Lipschitz Root-finding Problems", arXiv:2510.22421,
   https://arxiv.org/abs/2510.22421v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_22421/README.md.
-/

public import PaperLib.Optimization.MonotoneEquation.DiscreteRate
public import Papers.arxiv_2510_22421.Defs

import Papers.arxiv_2510_22421.EquivFormulation
import Papers.arxiv_2510_22421.OneStep
import Papers.arxiv_2510_22421.PropEquiv
import Papers.arxiv_2510_22421.TechLemmas

/-!
# Monotone Extragradient Convergence Guarantees (Theorems 3.5–3.7, `arXiv:2510.22421`)

Formalizes Section 3.2 and Appendix D.3 of Sayantan
Choudhury and Nicolas Loizou, *Extragradient Method for $(L_0, L_1)$-Lipschitz Root-finding
Problems* (`arXiv:2510.22421`).

## Main declarations

- **Theorem 3.5 (`\label{theorem:1symm_monotone}`, `\eqref{eq:1symm_monotone}`)**:
  `Papers.arxiv_2510_22421.mono_alpha1_rate`.
- **Theorem 3.6**:
  `Papers.arxiv_2510_22421.mono_alpha1_noexp_mul_rate` (cleared product under `≥`) and
  `Papers.arxiv_2510_22421.mono_alpha1_noexp_rate` (division form under strict `>`), plus
  `Papers.arxiv_2510_22421.thmMono1Noexp_eq_denominator_zero`.
- **Theorem 3.7**:
  `Papers.arxiv_2510_22421.mono_alpha01_rate_sharp`,
  `Papers.arxiv_2510_22421.mono_alpha01_rate` (repaired for all `α ∈ (0, 1)`), and
  `Papers.arxiv_2510_22421.mono_alpha01_rate_claimed_of_ge` (literal `-3 / 2` exponent for
  `3 / 4 ≤ α < 1`). (The Appendix D.3 line 1830 counterexample `mono_alpha01_step_bound_disproof`
  lives in `Mono01Disproof.lean`.)

## Source correspondence

- Theorem 3.5: `mono_alpha1_rate`.
- Theorem 3.6: `mono_alpha1_noexp_mul_rate`, `mono_alpha1_noexp_rate`,
  `thmMono1Noexp_eq_denominator_zero`.
- Theorem 3.7: `mono_alpha01_rate_sharp`, `mono_alpha01_rate`, `mono_alpha01_rate_claimed_of_ge`.

## Formalization Notes

See `README.md#formalization-notes` and `Mono01Disproof.lean`:
1. In Theorem 3.6, exact equality `K + 1 = 2 * L₁ ^ 2 * ‖x₀ - x_*‖ ^ 2 / ν ^ 2` makes the
   displayed denominator zero (`thmMono1Noexp_eq_denominator_zero`); strict `<` is required for the
   division form (`mono_alpha1_noexp_rate`), while the cleared-product bound holds under `≤`
   (`mono_alpha1_noexp_mul_rate`).
2. In Theorem 3.7 proof line 1830 (`main.tex`), the `K₂` exponent `2 ^ (-3 * α / 2)` is mistyped as
   `2 ^ (-3 / 2)` (`mono_alpha01_step_bound_disproof`), while `mono_alpha01_rate` holds for all
   `α ∈ (0, 1)` with `-3 * α / 2` (and the literal `-3 / 2` bound holds for `3 / 4 ≤ α < 1` via
   `(64 / 7)` sharpness in `mono_alpha01_rate_claimed_of_ge`).
-/

@[expose] public section

namespace Papers.arxiv_2510_22421

open scoped InnerProductSpace

section MonotoneRates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma pos_of_mul_exp_eq_pos {ν c : ℝ} (hc : 0 < c) (h : ν * Real.exp ν = c) : 0 < ν := by
  by_contra hle
  push Not at hle
  have hle0 : ν * Real.exp ν ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (Real.exp_pos ν).le
  linarith

private lemma f_eq_zero_of_L0_zero {L₁ : ℝ} {F : E → E}
    (hF : IsAlphaSymL0L1 1 0 L₁ F) {xStar : E} (hxStar : F xStar = 0) (y : E) : F y = 0 := by
  have h := hF.norm_sub_le_exp xStar y
  rw [hxStar, zero_sub, norm_neg, norm_zero, zero_add, mul_zero, zero_mul, zero_mul] at h
  exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))

private lemma mono_alpha1_sum_sq_le {L₀ L₁ ν : ℝ} {F : E → E}
    (hF : IsAlphaSymL0L1 1 L₀ L₁ F) (hmono : IsMonotoneOperator F)
    {xStar : E} (hxStar : F xStar = 0) (hL₀ : 0 < L₀)
    (hnu_eq : ν * Real.exp ν = 1 / Real.sqrt 2) (x₀ : E) :
    let γ : E → ℝ := stepAlpha1 F ν L₀ L₁
    let x : ℕ → E := extragradientIter F γ γ x₀
    (∀ m : ℕ, ‖x m - xStar‖ ≤ ‖x₀ - xStar‖) ∧
      (∀ K : ℕ, ∑ k ∈ Finset.range (K + 1), (γ (x k) ^ 2 / 2) * ‖F (x k)‖ ^ 2 +
        ‖x (K + 1) - xStar‖ ^ 2 ≤ ‖x₀ - xStar‖ ^ 2) := by
  intro γ x
  have hν : 0 < ν := pos_of_mul_exp_eq_pos (div_pos one_pos (Real.sqrt_pos.mpr two_pos)) hnu_eq
  have hnu_sq : ν ^ 2 * Real.exp (2 * ν) = 1 / 2 := by
    calc ν ^ 2 * Real.exp (2 * ν) = (ν * Real.exp ν) ^ 2 := by
          rw [mul_pow, ← Real.exp_nat_mul]; norm_num
      _ = (1 / Real.sqrt 2) ^ 2 := by rw [hnu_eq]
      _ = 1 / 2 := by rw [one_div_pow, Real.sq_sqrt (by norm_num)]
  have hstep : ∀ y : E,
      ‖extragradientStep F (γ y) (γ y) y - xStar‖ ^ 2 ≤
        ‖y - xStar‖ ^ 2 - (γ y ^ 2 / 2) * ‖F y‖ ^ 2 := fun y ↦ by
    have hL₁_nn : 0 ≤ L₁ := hF.L₁_nonneg
    have hden_pos : 0 < L₀ + L₁ * ‖F y‖ := by positivity
    have hγ_pos : 0 < γ y := by dsimp only [γ]; rw [stepAlpha1_apply]; exact div_pos hν hden_pos
    have h1 := extragradient_mono_oneStep hmono hxStar (γ y) hγ_pos.le (x := y)
    have h2 := stepAlpha1_sq_norm_sub_le hF hν.le y
    rw [hnu_sq] at h2
    linarith
  have hmono_dist : ∀ m : ℕ, ‖x m - xStar‖ ≤ ‖x₀ - xStar‖ := by
    intro m
    induction m with
    | zero => exact le_rfl
    | succ j ih =>
      have hj := hstep (x j)
      have hnn : 0 ≤ (γ (x j) ^ 2 / 2) * ‖F (x j)‖ ^ 2 := by positivity
      have hsq : ‖x (j + 1) - xStar‖ ^ 2 ≤ ‖x j - xStar‖ ^ 2 := by
        change ‖extragradientStep F (γ (x j)) (γ (x j)) (x j) - xStar‖ ^ 2 ≤ ‖x j - xStar‖ ^ 2
        linarith
      exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).trans ih
  refine ⟨hmono_dist, fun K ↦ ?_⟩
  induction K with
  | zero =>
    have h0 := hstep (x 0)
    rw [zero_add, Finset.sum_range_one]
    have hx1 : extragradientStep F (γ (x 0)) (γ (x 0)) (x 0) = x 1 := rfl
    rw [hx1] at h0
    change ‖x 1 - xStar‖ ^ 2 ≤ ‖x₀ - xStar‖ ^ 2 - (γ (x 0) ^ 2 / 2) * ‖F (x 0)‖ ^ 2 at h0
    linarith [h0]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hm1 := hstep (x (m + 1))
    have hnext : extragradientStep F (γ (x (m + 1))) (γ (x (m + 1))) (x (m + 1)) = x (m + 2) := rfl
    rw [hnext] at hm1
    linarith

/-- **Theorem 3.5 (`\label{theorem:1symm_monotone}`, Eq. `\eqref{eq:1symm_monotone}`)**: for any
monotone and `1`-symmetric `(L₀, L₁)`-Lipschitz operator `F : E → E` with root `F xStar = 0`,
extragradient with `γ_k = ω_k = ν / (L₀ + L₁ ‖F x_k‖)` where `ν exp ν = 1 / √2` achieves
`min_{0 ≤ k ≤ K} ‖F x_k‖² ≤ 2 L₀² (1 + L₁ exp(L₁ ‖x₀ - xStar‖) ‖x₀ - xStar‖)² ‖x₀ - xStar‖² /`
`(ν² (K + 1))`. -/
theorem mono_alpha1_rate {L₀ L₁ ν : ℝ} {F : E → E}
    (hF : IsAlphaSymL0L1 1 L₀ L₁ F) (hmono : IsMonotoneOperator F)
    {xStar : E} (hxStar : F xStar = 0)
    (hnu_eq : ν * Real.exp ν = 1 / Real.sqrt 2) (x₀ : E) (K : ℕ) :
    let γ : E → ℝ := stepAlpha1 F ν L₀ L₁
    let x : ℕ → E := extragradientIter F γ γ x₀
    MonotoneEquation.minPrefixVal (fun k ↦ ‖F (x k)‖ ^ 2) K ≤
      2 * L₀ ^ 2 * (1 + L₁ * Real.exp (L₁ * ‖x₀ - xStar‖) * ‖x₀ - xStar‖) ^ 2 *
        ‖x₀ - xStar‖ ^ 2 / (ν ^ 2 * ((K + 1 : ℕ) : ℝ)) := by
  intro γ x
  rcases eq_or_lt_of_le hF.L₀_nonneg with hL₀0 | hL₀_pos
  · rw [← hL₀0] at hF
    have h0 : ‖F (x 0)‖ ^ 2 = 0 := by
      simp [f_eq_zero_of_L0_zero hF hxStar]
    have hmin_le := MonotoneEquation.minPrefixVal_le_of_le (fun k ↦ ‖F (x k)‖ ^ 2) (Nat.zero_le K)
    rw [h0] at hmin_le
    rw [← hL₀0]
    simpa using hmin_le
  · have hν : 0 < ν := pos_of_mul_exp_eq_pos (div_pos one_pos (Real.sqrt_pos.mpr two_pos)) hnu_eq
    have hL₁_nn : 0 ≤ L₁ := hF.L₁_nonneg
    obtain ⟨hmono_dist, hsum⟩ := mono_alpha1_sum_sq_le hF hmono hxStar hL₀_pos hnu_eq x₀
    set ζ : ℝ := ν / (L₀ * (1 + L₁ * Real.exp (L₁ * ‖x₀ - xStar‖) * ‖x₀ - xStar‖))
    have hA_pos : 0 < 1 + L₁ * Real.exp (L₁ * ‖x₀ - xStar‖) * ‖x₀ - xStar‖ := by positivity
    have hζ_pos : 0 < ζ := div_pos hν (mul_pos hL₀_pos hA_pos)
    have hγ_ge : ∀ k : ℕ, ζ ≤ γ (x k) := fun k ↦ by
      have hFk : ‖F (x k)‖ ≤ L₀ * Real.exp (L₁ * ‖x₀ - xStar‖) * ‖x₀ - xStar‖ := by
        have h1 := hF.norm_sub_le_exp xStar (x k)
        rw [hxStar, zero_sub, norm_neg, norm_zero, mul_zero, add_zero, norm_sub_rev] at h1
        have hm := hmono_dist k
        have hexp : Real.exp (L₁ * ‖x k - xStar‖) ≤ Real.exp (L₁ * ‖x₀ - xStar‖) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm hL₁_nn)
        calc ‖F (x k)‖ ≤ L₀ * Real.exp (L₁ * ‖x k - xStar‖) * ‖x k - xStar‖ := h1
          _ ≤ L₀ * Real.exp (L₁ * ‖x₀ - xStar‖) * ‖x₀ - xStar‖ := by gcongr
      dsimp only [γ, ζ]
      rw [stepAlpha1_apply]
      refine div_le_div_of_nonneg_left hν.le (by positivity) ?_
      have hden : L₀ + L₁ * ‖F (x k)‖ ≤
          L₀ + L₁ * (L₀ * Real.exp (L₁ * ‖x₀ - xStar‖) * ‖x₀ - xStar‖) := by gcongr
      exact hden.trans_eq (by ring)
    have hsum_K := hsum K
    have hterm_ge : ∀ k ∈ Finset.range (K + 1),
        (ζ ^ 2 / 2) * ‖F (x k)‖ ^ 2 ≤ (γ (x k) ^ 2 / 2) * ‖F (x k)‖ ^ 2 := fun k _ ↦ by
      have hg := hγ_ge k
      gcongr
    have hsum_ζ : (ζ ^ 2 / 2) * ∑ k ∈ Finset.range (K + 1), ‖F (x k)‖ ^ 2 ≤ ‖x₀ - xStar‖ ^ 2 := by
      rw [Finset.mul_sum]
      have h1 := Finset.sum_le_sum hterm_ge
      have hsq_nn : 0 ≤ ‖x (K + 1) - xStar‖ ^ 2 := sq_nonneg _
      linarith
    have hmin_sum : ((K + 1 : ℕ) : ℝ) * MonotoneEquation.minPrefixVal (fun k ↦ ‖F (x k)‖ ^ 2) K ≤
        ∑ k ∈ Finset.range (K + 1), ‖F (x k)‖ ^ 2 := by
      have h1 := Finset.sum_le_sum fun k (hk : k ∈ Finset.range (K + 1)) ↦
        MonotoneEquation.minPrefixVal_le_of_le (fun j ↦ ‖F (x j)‖ ^ 2)
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h1
    have hcomb : ((K + 1 : ℕ) : ℝ) * (ζ ^ 2 / 2) *
        MonotoneEquation.minPrefixVal (fun k ↦ ‖F (x k)‖ ^ 2) K ≤ ‖x₀ - xStar‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hmin_sum (by positivity : 0 ≤ ζ ^ 2 / 2)
      linarith
    have hcoeff_pos : 0 < ((K + 1 : ℕ) : ℝ) * (ζ ^ 2 / 2) := by positivity
    have hdiv := (le_div_iff₀' hcoeff_pos).mpr hcomb
    refine hdiv.trans_eq ?_
    dsimp only [ζ]
    field_simp [hL₀_pos.ne', hA_pos.ne', hν.ne']

/-- **Theorem 3.6 (`\label{theorem:1symm_monotone_noexp}`, cleared-product form)**: holds for all
`K` satisfying the paper's `≥` condition `2 L₁² ‖x₀ - xStar‖² / ν² ≤ K + 1`, avoiding division by
zero when equality holds. -/
theorem mono_alpha1_noexp_mul_rate {L₀ L₁ ν : ℝ} {F : E → E}
    (hF : IsAlphaSymL0L1 1 L₀ L₁ F) (hmono : IsMonotoneOperator F)
    {xStar : E} (hxStar : F xStar = 0)
    (hnu_eq : ν * Real.exp ν = 1 / Real.sqrt 2) (x₀ : E) (K : ℕ)
    (hK : 2 * L₁ ^ 2 * ‖x₀ - xStar‖ ^ 2 / ν ^ 2 ≤ ((K + 1 : ℕ) : ℝ)) :
    let γ : E → ℝ := stepAlpha1 F ν L₀ L₁
    let x : ℕ → E := extragradientIter F γ γ x₀
    (ν * Real.sqrt ((K + 1 : ℕ) : ℝ) - Real.sqrt 2 * L₁ * ‖x₀ - xStar‖) *
        MonotoneEquation.minPrefixVal (fun k ↦ ‖F (x k)‖) K ≤
      Real.sqrt 2 * L₀ * ‖x₀ - xStar‖ := by
  intro γ x
  have hν : 0 < ν := pos_of_mul_exp_eq_pos (div_pos one_pos (Real.sqrt_pos.mpr two_pos)) hnu_eq
  have hL₀_nn : 0 ≤ L₀ := hF.L₀_nonneg
  have hL₁_nn : 0 ≤ L₁ := hF.L₁_nonneg
  have hden_nn : 0 ≤ ν * Real.sqrt ((K + 1 : ℕ) : ℝ) - Real.sqrt 2 * L₁ * ‖x₀ - xStar‖ := by
    have hmul : 2 * L₁ ^ 2 * ‖x₀ - xStar‖ ^ 2 ≤ ((K + 1 : ℕ) : ℝ) * ν ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hν)).mp hK
    have hsq : (Real.sqrt 2 * L₁ * ‖x₀ - xStar‖) ^ 2 ≤
        (ν * Real.sqrt ((K + 1 : ℕ) : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg _)]
      linarith
    linarith [(sq_le_sq₀ (by positivity) (by positivity)).mp hsq]
  rcases eq_or_lt_of_le hL₀_nn with hL₀0 | hL₀_pos
  · rw [← hL₀0] at hF
    have h0 : ‖F (x 0)‖ = 0 := by simp [f_eq_zero_of_L0_zero hF hxStar]
    have hmin_le := MonotoneEquation.minPrefixVal_le_of_le (fun k ↦ ‖F (x k)‖) (Nat.zero_le K)
    rw [h0] at hmin_le
    have hmin_nn : 0 ≤ MonotoneEquation.minPrefixVal (fun k ↦ ‖F (x k)‖) K :=
      MonotoneEquation.minPrefixVal_nonneg fun k _ ↦ norm_nonneg _
    have hmin0 : MonotoneEquation.minPrefixVal (fun k ↦ ‖F (x k)‖) K = 0 :=
      le_antisymm hmin_le hmin_nn
    rw [hmin0, mul_zero, ← hL₀0, mul_zero, zero_mul]
  · obtain ⟨_, hsum⟩ := mono_alpha1_sum_sq_le hF hmono hxStar hL₀_pos hnu_eq x₀
    let r : ℕ → ℝ := fun k ↦ γ (x k) * ‖F (x k)‖
    have hr_nn : ∀ k ≤ K, 0 ≤ r k := fun k _ ↦ by
      have hden_pos : 0 < L₀ + L₁ * ‖F (x k)‖ := by positivity
      have hγ_pos : 0 < γ (x k) := by
        dsimp only [γ]; rw [stepAlpha1_apply]; exact div_pos hν hden_pos
      exact mul_nonneg hγ_pos.le (norm_nonneg _)
    have hsum_r : ∑ k ∈ Finset.range (K + 1), (r k) ^ 2 ≤ 2 * ‖x₀ - xStar‖ ^ 2 := by
      have h1 := hsum K
      have hsq_nn : 0 ≤ ‖x (K + 1) - xStar‖ ^ 2 := sq_nonneg _
      have hrew : ∀ k : ℕ, (r k) ^ 2 = 2 * ((γ (x k) ^ 2 / 2) * ‖F (x k)‖ ^ 2) := fun k ↦ by
        dsimp only [r]; ring
      simp_rw [hrew, ← Finset.mul_sum]
      linarith
    have hsqrt_bound := MonotoneEquation.minPrefixVal_le_sqrt_div_add_one hr_nn hsum_r
    obtain ⟨k₀, hk₀_le, hk₀_eq⟩ := MonotoneEquation.exists_le_eq_minPrefixVal r K
    have hrk₀ : r k₀ ≤ Real.sqrt 2 * ‖x₀ - xStar‖ / Real.sqrt ((K + 1 : ℕ) : ℝ) := by
      rw [hk₀_eq]
      refine hsqrt_bound.trans_eq ?_
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _)]
    have hden_pos : 0 < L₀ + L₁ * ‖F (x k₀)‖ := by positivity
    have hsqrtK_pos : 0 < Real.sqrt ((K + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hprod_le :
        ν * Real.sqrt ((K + 1 : ℕ) : ℝ) * ‖F (x k₀)‖ ≤
          Real.sqrt 2 * ‖x₀ - xStar‖ * (L₀ + L₁ * ‖F (x k₀)‖) := by
      have hrk₀' : ν * ‖F (x k₀)‖ / (L₀ + L₁ * ‖F (x k₀)‖) ≤
          Real.sqrt 2 * ‖x₀ - xStar‖ / Real.sqrt ((K + 1 : ℕ) : ℝ) := by
        simpa [r, γ, stepAlpha1_apply, div_mul_eq_mul_div] using hrk₀
      rw [div_le_div_iff₀ hden_pos hsqrtK_pos] at hrk₀'
      linarith
    have hk₀_clean :
        (ν * Real.sqrt ((K + 1 : ℕ) : ℝ) - Real.sqrt 2 * L₁ * ‖x₀ - xStar‖) * ‖F (x k₀)‖ ≤
          Real.sqrt 2 * L₀ * ‖x₀ - xStar‖ := by
      linarith
    have hmin_le_k₀ : MonotoneEquation.minPrefixVal (fun k ↦ ‖F (x k)‖) K ≤ ‖F (x k₀)‖ :=
      MonotoneEquation.minPrefixVal_le_of_le (fun k ↦ ‖F (x k)‖) hk₀_le
    exact (mul_le_mul_of_nonneg_left hmin_le_k₀ hden_nn).trans hk₀_clean

/-- **Theorem 3.6 (`\label{theorem:1symm_monotone_noexp}`, division form)**: under strict
`2 L₁² ‖x₀ - xStar‖² / ν² < K + 1` (ensuring a positive denominator),
`min_{0 ≤ k ≤ K} ‖F x_k‖ ≤ √2 L₀ ‖x₀ - xStar‖ / (ν √(K + 1) - √2 L₁ ‖x₀ - xStar‖)`. -/
theorem mono_alpha1_noexp_rate {L₀ L₁ ν : ℝ} {F : E → E}
    (hF : IsAlphaSymL0L1 1 L₀ L₁ F) (hmono : IsMonotoneOperator F)
    {xStar : E} (hxStar : F xStar = 0)
    (hnu_eq : ν * Real.exp ν = 1 / Real.sqrt 2) (x₀ : E) (K : ℕ)
    (hK : 2 * L₁ ^ 2 * ‖x₀ - xStar‖ ^ 2 / ν ^ 2 < ((K + 1 : ℕ) : ℝ)) :
    let γ : E → ℝ := stepAlpha1 F ν L₀ L₁
    let x : ℕ → E := extragradientIter F γ γ x₀
    MonotoneEquation.minPrefixVal (fun k ↦ ‖F (x k)‖) K ≤
      Real.sqrt 2 * L₀ * ‖x₀ - xStar‖ /
        (ν * Real.sqrt ((K + 1 : ℕ) : ℝ) - Real.sqrt 2 * L₁ * ‖x₀ - xStar‖) := by
  intro γ x
  have hν : 0 < ν := pos_of_mul_exp_eq_pos (div_pos one_pos (Real.sqrt_pos.mpr two_pos)) hnu_eq
  have hL₁_nn : 0 ≤ L₁ := hF.L₁_nonneg
  have hden_pos : 0 < ν * Real.sqrt ((K + 1 : ℕ) : ℝ) - Real.sqrt 2 * L₁ * ‖x₀ - xStar‖ := by
    have hmul : 2 * L₁ ^ 2 * ‖x₀ - xStar‖ ^ 2 < ((K + 1 : ℕ) : ℝ) * ν ^ 2 :=
      (div_lt_iff₀ (sq_pos_of_pos hν)).mp hK
    have hsq : (Real.sqrt 2 * L₁ * ‖x₀ - xStar‖) ^ 2 <
        (ν * Real.sqrt ((K + 1 : ℕ) : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg _)]
      linarith
    linarith [(sq_lt_sq₀ (by positivity) (by positivity)).mp hsq]
  rw [le_div_iff₀ hden_pos, mul_comm]
  exact mono_alpha1_noexp_mul_rate hF hmono hxStar hnu_eq x₀ K hK.le

/-- **Theorem 3.6 boundary check (`README.md#formalization-notes`)**: when equality
`K + 1 = 2 L₁² ‖x₀ - xStar‖² / ν²` holds in Theorem 3.6, the displayed denominator
`ν √(K + 1) - √2 L₁ ‖x₀ - xStar‖` vanishes; taking `E = ℝ`, `F x = x`, `L₀ = 1`, `L₁ = 1`,
`x₀ = ν / √2`, and `K = 0` witnesses a positive LHS `ν / √2 > 0` against totalized `c / 0 = 0`. -/
theorem thmMono1Noexp_eq_denominator_zero :
    ∃ (L₀ L₁ ν : ℝ) (F : ℝ → ℝ) (xStar x₀ : ℝ) (K : ℕ),
      IsAlphaSymL0L1 1 L₀ L₁ F ∧ IsMonotoneOperator F ∧ F xStar = 0 ∧
      ν * Real.exp ν = 1 / Real.sqrt 2 ∧
      ((K + 1 : ℕ) : ℝ) = 2 * L₁ ^ 2 * ‖x₀ - xStar‖ ^ 2 / ν ^ 2 ∧
      ν * Real.sqrt ((K + 1 : ℕ) : ℝ) - Real.sqrt 2 * L₁ * ‖x₀ - xStar‖ = 0 ∧
      let γ : ℝ → ℝ := stepAlpha1 F ν L₀ L₁
      let x : ℕ → ℝ := extragradientIter F γ γ x₀
      Real.sqrt 2 * L₀ * ‖x₀ - xStar‖ /
          (ν * Real.sqrt ((K + 1 : ℕ) : ℝ) - Real.sqrt 2 * L₁ * ‖x₀ - xStar‖) <
        MonotoneEquation.minPrefixVal (fun k ↦ ‖F (x k)‖) K := by
  obtain ⟨ν, hν, _, hnu_eq⟩ := exists_root_mono1
  let F : ℝ → ℝ := id
  have hF : IsAlphaSymL0L1 1 1 1 F :=
    (isAlphaSymL0L1_of_lipschitz zero_lt_one le_rfl zero_le_one fun a b ↦ by
      simp [F]).mono le_rfl zero_le_one
  have hmono : IsMonotoneOperator F := fun a b ↦ by
    rw [RCLike.inner_apply, conj_trivial]
    exact mul_self_nonneg (a - b)
  set x₀ : ℝ := ν / Real.sqrt 2
  have hx₀_pos : 0 < x₀ := div_pos hν (Real.sqrt_pos.mpr two_pos)
  refine ⟨1, 1, ν, F, 0, x₀, 0, hF, hmono, rfl, hnu_eq, ?_, ?_, ?_⟩
  · simp only [zero_add, Nat.cast_one, sub_zero, Real.norm_eq_abs, abs_of_pos hx₀_pos, one_pow,
      mul_one]
    dsimp only [x₀]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    field_simp [hν.ne']
  · simp only [zero_add, Nat.cast_one, Real.sqrt_one, mul_one, sub_zero, Real.norm_eq_abs,
      abs_of_pos hx₀_pos]
    dsimp only [x₀]
    rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr two_pos).ne', sub_self]
  · have hden0 : ν * Real.sqrt ((0 + 1 : ℕ) : ℝ) - Real.sqrt 2 * 1 * ‖x₀ - 0‖ = 0 := by
      simp only [zero_add, Nat.cast_one, Real.sqrt_one, mul_one, sub_zero, Real.norm_eq_abs,
        abs_of_pos hx₀_pos]
      dsimp only [x₀]
      rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr two_pos).ne', sub_self]
    dsimp only
    rw [hden0, div_zero, MonotoneEquation.minPrefixVal_zero]
    simpa [F, abs_of_pos hx₀_pos] using hx₀_pos

private lemma two_mul_sqrt_two_mul_rpow_neg_three_half_mul (α : ℝ) :
    2 * Real.sqrt 2 * (2 : ℝ) ^ (-3 * α / 2) = (2 : ℝ) ^ (3 * (1 - α) / 2) := by
  have h1 : 2 * Real.sqrt 2 = (2 : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    calc (2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [Real.rpow_one]
      _ = (2 : ℝ) ^ (1 + 1 / 2 : ℝ) := (Real.rpow_add two_pos _ _).symm
      _ = (2 : ℝ) ^ (3 / 2 : ℝ) := by norm_num
  rw [h1, ← Real.rpow_add two_pos]
  congr 1
  ring

private lemma repairedMono01Denom_eq_two_sqrt_two_mul (α L₀ L₁ d : ℝ) :
    repairedMono01Denom α L₀ L₁ d =
      2 * Real.sqrt 2 * (propK0 α L₀ +
        (propK1 α L₁ + (2 : ℝ) ^ (-3 * α / 2) * propK2 α L₁ ^ (1 - α)) *
          alphaNormBound α L₀ L₁ d) := by
  rw [repairedMono01Denom_def]
  calc 2 * Real.sqrt 2 * propK0 α L₀ +
        (2 * Real.sqrt 2 * propK1 α L₁ + (2 : ℝ) ^ (3 * (1 - α) / 2) * propK2 α L₁ ^ (1 - α)) *
          alphaNormBound α L₀ L₁ d
      = 2 * Real.sqrt 2 * propK0 α L₀ +
          (2 * Real.sqrt 2 * propK1 α L₁ +
            (2 * Real.sqrt 2 * (2 : ℝ) ^ (-3 * α / 2)) * propK2 α L₁ ^ (1 - α)) *
            alphaNormBound α L₀ L₁ d := by
        rw [two_mul_sqrt_two_mul_rpow_neg_three_half_mul]
    _ = 2 * Real.sqrt 2 * (propK0 α L₀ +
          (propK1 α L₁ + (2 : ℝ) ^ (-3 * α / 2) * propK2 α L₁ ^ (1 - α)) *
            alphaNormBound α L₀ L₁ d) := by ring

/-- **Repaired Theorem 3.7 (`\label{theorem:alpha01}`, sharp `(64 / 7)` bound)**: for `α ∈ (0, 1)`,
monotone and `α`-symmetric `(L₀, L₁)`-Lipschitz `F : E → E` with `F xStar = 0`, extragradient with
`γ_k = ω_k = stepMono01 F α L₀ L₁ x_k` satisfies
`min_{0 ≤ k ≤ K} ‖F x_k‖² ≤ (64 / 7) * (K₀ + (K₁ + 2 ^ (-3α / 2) * K₂ ^ (1 - α)) * M_α)² *`
`‖x₀ - xStar‖² / (K + 1)`. -/
theorem mono_alpha01_rate_sharp {α L₀ L₁ : ℝ} {F : E → E}
    (hF : IsAlphaSymL0L1 α L₀ L₁ F) (hα1 : α < 1) (hmono : IsMonotoneOperator F)
    {xStar : E} (hxStar : F xStar = 0) (x₀ : E) (K : ℕ) :
    let γ : E → ℝ := stepMono01 F α L₀ L₁
    let x : ℕ → E := extragradientIter F γ γ x₀
    MonotoneEquation.minPrefixVal (fun k ↦ ‖F (x k)‖ ^ 2) K ≤
      (64 / 7 : ℝ) * (propK0 α L₀ +
        (propK1 α L₁ + (2 : ℝ) ^ (-3 * α / 2) * propK2 α L₁ ^ (1 - α)) *
          alphaNormBound α L₀ L₁ ‖x₀ - xStar‖) ^ 2 *
        ‖x₀ - xStar‖ ^ 2 / ((K + 1 : ℕ) : ℝ) := by
  intro γ x
  have hα0 : 0 < α := hF.alpha_pos
  have h1a : 0 < 1 - α := sub_pos.mpr hα1
  have hL₀_nn : 0 ≤ L₀ := hF.L₀_nonneg
  have hL₁_nn : 0 ≤ L₁ := hF.L₁_nonneg
  have hK0_nn : 0 ≤ propK0 α L₀ := propK0_nonneg hL₀_nn
  have hK1_nn : 0 ≤ propK1 α L₁ := propK1_nonneg hL₁_nn
  have hK2_nn : 0 ≤ propK2 α L₁ := propK2_nonneg hα1.le hL₁_nn
  have hM_nn : 0 ≤ alphaNormBound α L₀ L₁ ‖x₀ - xStar‖ :=
    alphaNormBound_nonneg hα1.le hL₀_nn hL₁_nn (norm_nonneg _)
  have hstep : ∀ y : E,
      ‖extragradientStep F (γ y) (γ y) y - xStar‖ ^ 2 ≤
        ‖y - xStar‖ ^ 2 - (7 / 8 : ℝ) * γ y ^ 2 * ‖F y‖ ^ 2 := fun y ↦ by
    have hγ_nn : 0 ≤ γ y := by
      dsimp only [γ]; rw [stepMono01_apply]
      positivity
    have h1 := extragradient_mono_oneStep hmono hxStar (γ y) hγ_nn (x := y)
    have h2 := stepMono01_sq_norm_sub_le hF hα1 y
    linarith
  have hmono_dist : ∀ m : ℕ, ‖x m - xStar‖ ≤ ‖x₀ - xStar‖ := by
    intro m
    induction m with
    | zero => exact le_rfl
    | succ j ih =>
      have hj := hstep (x j)
      have hnn : 0 ≤ (7 / 8 : ℝ) * γ (x j) ^ 2 * ‖F (x j)‖ ^ 2 := by positivity
      have hsq : ‖x (j + 1) - xStar‖ ^ 2 ≤ ‖x j - xStar‖ ^ 2 := by
        change ‖extragradientStep F (γ (x j)) (γ (x j)) (x j) - xStar‖ ^ 2 ≤ ‖x j - xStar‖ ^ 2
        linarith
      exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).trans ih
  have hsum : ∑ k ∈ Finset.range (K + 1), (7 / 8 : ℝ) * γ (x k) ^ 2 * ‖F (x k)‖ ^ 2 ≤
      ‖x₀ - xStar‖ ^ 2 := by
    have htel : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), (7 / 8 : ℝ) * γ (x k) ^ 2 * ‖F (x k)‖ ^ 2 +
        ‖x (m + 1) - xStar‖ ^ 2 ≤ ‖x₀ - xStar‖ ^ 2 := fun m ↦ by
      induction m with
      | zero =>
        have h0 := hstep (x 0)
        rw [zero_add, Finset.sum_range_one]
        have hx1 : extragradientStep F (γ (x 0)) (γ (x 0)) (x 0) = x 1 := rfl
        rw [hx1] at h0
        change ‖x 1 - xStar‖ ^ 2 ≤
          ‖x₀ - xStar‖ ^ 2 - (7 / 8 : ℝ) * γ (x 0) ^ 2 * ‖F (x 0)‖ ^ 2 at h0
        linarith [h0]
      | succ j ih =>
        rw [Finset.sum_range_succ]
        have hj1 := hstep (x (j + 1))
        have hnext : extragradientStep F (γ (x (j + 1))) (γ (x (j + 1))) (x (j + 1)) = x (j + 2) :=
          rfl
        rw [hnext] at hj1
        linarith
    linarith [htel K, sq_nonneg ‖x (K + 1) - xStar‖]
  by_cases hex_zero : ∃ k ≤ K, F (x k) = 0
  · obtain ⟨k, hk_le, hFk0⟩ := hex_zero
    have hmin_le := MonotoneEquation.minPrefixVal_le_of_le (fun j ↦ ‖F (x j)‖ ^ 2) hk_le
    rw [hFk0, norm_zero, zero_pow two_ne_zero] at hmin_le
    exact hmin_le.trans (by positivity)
  · push Not at hex_zero
    have hFk_pos : ∀ k ≤ K, 0 < ‖F (x k)‖ := fun k hk ↦ norm_pos_iff.mpr (hex_zero k hk)
    have hFx_bound : ∀ k : ℕ, ‖F (x k)‖ ^ α ≤ alphaNormBound α L₀ L₁ ‖x₀ - xStar‖ := fun k ↦ by
      have hm := hmono_dist k
      have hlip := hF.norm_sub_le_alpha hα1 xStar (x k)
      rw [hxStar, zero_sub, norm_neg, norm_zero, Real.zero_rpow hα0.ne', mul_zero, add_zero,
        norm_sub_rev xStar] at hlip
      have hF_le : ‖F (x k)‖ ≤
          (propK0 α L₀ + propK2 α L₁ * ‖x₀ - xStar‖ ^ (α / (1 - α))) * ‖x₀ - xStar‖ := by
        have h1' : propK0 α L₀ + propK2 α L₁ * ‖x k - xStar‖ ^ (α / (1 - α)) ≤
            propK0 α L₀ + propK2 α L₁ * ‖x₀ - xStar‖ ^ (α / (1 - α)) := by gcongr
        calc ‖F (x k)‖
            ≤ (propK0 α L₀ + propK2 α L₁ * ‖x k - xStar‖ ^ (α / (1 - α))) * ‖x k - xStar‖ := hlip
          _ ≤ (propK0 α L₀ + propK2 α L₁ * ‖x₀ - xStar‖ ^ (α / (1 - α))) * ‖x₀ - xStar‖ := by
              gcongr
      have hrpow := Real.rpow_le_rpow (norm_nonneg _) hF_le hα0.le
      rwa [Real.mul_rpow (by positivity) (norm_nonneg _), ← alphaNormBound_def] at hrpow
    set D : ℝ := repairedMono01Denom α L₀ L₁ ‖x₀ - xStar‖
    have hD_pos : 0 < D := by
      have hk0_pos : 0 < ‖F (x 0)‖ ^ α := Real.rpow_pos_of_pos (hFk_pos 0 (Nat.zero_le K)) α
      have hM_pos : 0 < alphaNormBound α L₀ L₁ ‖x₀ - xStar‖ := lt_of_lt_of_le hk0_pos (hFx_bound 0)
      have hnot_both : 0 < L₀ ∨ 0 < L₁ := by
        by_contra hboth
        push Not at hboth
        have hL₀0 : L₀ = 0 := le_antisymm hboth.1 hL₀_nn
        have hL₁0 : L₁ = 0 := le_antisymm hboth.2 hL₁_nn
        have hlip0 := hF.norm_sub_le_alpha hα1 xStar (x 0)
        rw [hL₀0, hL₁0, propK1_zero, propK2_zero hα1, propK0_def, zero_mul, zero_mul, zero_mul,
          add_zero, add_zero, zero_mul, hxStar, zero_sub, norm_neg] at hlip0
        linarith [hFk_pos 0 (Nat.zero_le K)]
      dsimp only [D]
      rw [repairedMono01Denom_def]
      rcases hnot_both with hL₀_pos | hL₁_pos
      · have hK0_pos : 0 < propK0 α L₀ := by rw [propK0_def]; positivity
        positivity
      · have hK1_pos : 0 < propK1 α L₁ := by rw [propK1_def]; positivity
        positivity
    have hγ_ge : ∀ k ≤ K, 1 / D ≤ γ (x k) := fun k _ ↦ by
      dsimp only [γ, D]
      rw [stepMono01_apply, repairedMono01Denom_def]
      have hden_pos : 0 < 2 * Real.sqrt 2 * propK0 α L₀ +
          (2 * Real.sqrt 2 * propK1 α L₁ + 2 ^ (3 * (1 - α) / 2) * propK2 α L₁ ^ (1 - α)) *
            alphaNormBound α L₀ L₁ ‖x₀ - xStar‖ := by
        rw [← repairedMono01Denom_def]; exact hD_pos
      have hk_den_nn : 0 ≤ 2 * Real.sqrt 2 * propK0 α L₀ +
          (2 * Real.sqrt 2 * propK1 α L₁ + 2 ^ (3 * (1 - α) / 2) * propK2 α L₁ ^ (1 - α)) *
            ‖F (x k)‖ ^ α := by positivity
      have hbound := hFx_bound k
      have hle_den : 2 * Real.sqrt 2 * propK0 α L₀ +
          (2 * Real.sqrt 2 * propK1 α L₁ + 2 ^ (3 * (1 - α) / 2) * propK2 α L₁ ^ (1 - α)) *
            ‖F (x k)‖ ^ α ≤
          2 * Real.sqrt 2 * propK0 α L₀ +
          (2 * Real.sqrt 2 * propK1 α L₁ + 2 ^ (3 * (1 - α) / 2) * propK2 α L₁ ^ (1 - α)) *
            alphaNormBound α L₀ L₁ ‖x₀ - xStar‖ := by gcongr
      rcases eq_or_lt_of_le hk_den_nn with hden0 | hden_pos_k
      · have hlt : (0 : ℝ) < 1 / D := div_pos zero_lt_one hD_pos
        exfalso
        have hF_nn : 0 ≤ ‖F (x k)‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
        have hnot : 0 < ‖F (x k)‖ := hFk_pos k ‹_›
        have hnot_both : 0 < L₀ ∨ 0 < L₁ := by
          by_contra hboth
          push Not at hboth
          have hL₀0 : L₀ = 0 := le_antisymm hboth.1 hL₀_nn
          have hL₁0 : L₁ = 0 := le_antisymm hboth.2 hL₁_nn
          have hlip0 := hF.norm_sub_le_alpha hα1 xStar (x k)
          rw [hL₀0, hL₁0, propK1_zero, propK2_zero hα1, propK0_def, zero_mul, zero_mul, zero_mul,
            add_zero, add_zero, zero_mul, hxStar, zero_sub, norm_neg] at hlip0
          linarith
        rcases hnot_both with hL₀_pos | hL₁_pos
        · have hK0_pos : 0 < propK0 α L₀ := by rw [propK0_def]; positivity
          have : 0 < 2 * Real.sqrt 2 * propK0 α L₀ := by positivity
          linarith [show 0 ≤ (2 * Real.sqrt 2 * propK1 α L₁ +
            2 ^ (3 * (1 - α) / 2) * propK2 α L₁ ^ (1 - α)) * ‖F (x k)‖ ^ α by positivity]
        · have hK1_pos : 0 < propK1 α L₁ := by rw [propK1_def]; positivity
          have : 0 < 2 * Real.sqrt 2 * propK1 α L₁ * ‖F (x k)‖ ^ α := by positivity
          have h1 : 0 ≤ 2 * Real.sqrt 2 * propK0 α L₀ := by positivity
          have h2 : 0 ≤ 2 ^ (3 * (1 - α) / 2) * propK2 α L₁ ^ (1 - α) * ‖F (x k)‖ ^ α := by
            positivity
          linarith
      · exact div_le_div_of_nonneg_left zero_le_one hden_pos_k hle_den
    have hsum_D : ((7 / 8 : ℝ) * (1 / D) ^ 2) * ∑ k ∈ Finset.range (K + 1), ‖F (x k)‖ ^ 2 ≤
        ‖x₀ - xStar‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun k hk ↦ ?_).trans hsum
      have hg := hγ_ge k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by gcongr) (by norm_num))
        (sq_nonneg _)
    have hmin_sum : ((K + 1 : ℕ) : ℝ) * MonotoneEquation.minPrefixVal (fun k ↦ ‖F (x k)‖ ^ 2) K ≤
        ∑ k ∈ Finset.range (K + 1), ‖F (x k)‖ ^ 2 := by
      have h1 := Finset.sum_le_sum fun k (hk : k ∈ Finset.range (K + 1)) ↦
        MonotoneEquation.minPrefixVal_le_of_le (fun j ↦ ‖F (x j)‖ ^ 2)
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h1
    have hcomb : ((K + 1 : ℕ) : ℝ) * ((7 / 8 : ℝ) * (1 / D) ^ 2) *
        MonotoneEquation.minPrefixVal (fun k ↦ ‖F (x k)‖ ^ 2) K ≤ ‖x₀ - xStar‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hmin_sum (by positivity : 0 ≤ (7 / 8 : ℝ) * (1 / D) ^ 2)
      linarith
    have hD_rew := repairedMono01Denom_eq_two_sqrt_two_mul α L₀ L₁ ‖x₀ - xStar‖
    have hcoeff_pos : 0 < ((K + 1 : ℕ) : ℝ) * ((7 / 8 : ℝ) * (1 / D) ^ 2) := by positivity
    refine ((le_div_iff₀' hcoeff_pos).mpr hcomb).trans_eq ?_
    dsimp only [D]
    rw [hD_rew, one_div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    field_simp
    ring

/-- **Repaired Theorem 3.7 (`\label{theorem:alpha01}`, `16` form)**: for all `α ∈ (0, 1)`,
`min_{0 ≤ k ≤ K} ‖F x_k‖² ≤ 16 * (K₀ + (K₁ + 2 ^ (-3α / 2) * K₂ ^ (1 - α)) * M_α)² *`
`‖x₀ - xStar‖² / (K + 1)`. -/
theorem mono_alpha01_rate {α L₀ L₁ : ℝ} {F : E → E}
    (hF : IsAlphaSymL0L1 α L₀ L₁ F) (hα1 : α < 1) (hmono : IsMonotoneOperator F)
    {xStar : E} (hxStar : F xStar = 0) (x₀ : E) (K : ℕ) :
    let γ : E → ℝ := stepMono01 F α L₀ L₁
    let x : ℕ → E := extragradientIter F γ γ x₀
    MonotoneEquation.minPrefixVal (fun k ↦ ‖F (x k)‖ ^ 2) K ≤
      16 * (propK0 α L₀ +
        (propK1 α L₁ + (2 : ℝ) ^ (-3 * α / 2) * propK2 α L₁ ^ (1 - α)) *
          alphaNormBound α L₀ L₁ ‖x₀ - xStar‖) ^ 2 *
        ‖x₀ - xStar‖ ^ 2 / ((K + 1 : ℕ) : ℝ) := by
  have hsharp := mono_alpha01_rate_sharp hF hα1 hmono hxStar x₀ K
  refine hsharp.trans ?_
  have h1 : (64 / 7 : ℝ) ≤ 16 := by norm_num
  have hL₀ : 0 ≤ L₀ := hF.L₀_nonneg
  have hL₁ : 0 ≤ L₁ := hF.L₁_nonneg
  have hK0 : 0 ≤ propK0 α L₀ := propK0_nonneg hL₀
  have hK1 : 0 ≤ propK1 α L₁ := propK1_nonneg hL₁
  have hK2 : 0 ≤ propK2 α L₁ := propK2_nonneg hα1.le hL₁
  have hM : 0 ≤ alphaNormBound α L₀ L₁ ‖x₀ - xStar‖ :=
    alphaNormBound_nonneg hα1.le hL₀ hL₁ (norm_nonneg _)
  gcongr

/-- **Theorem 3.7 literal exponent (`3 / 4 ≤ α < 1`)**: when `3 / 4 ≤ α < 1`, the `(64 / 7)`
sharp bound yields `(8 / √7) * 2 ^ (-3α / 2) ≤ 4 * 2 ^ (-3 / 2)`, proving the paper's displayed
`-3 / 2` bound literally on `[3 / 4, 1)`. -/
theorem mono_alpha01_rate_claimed_of_ge {α L₀ L₁ : ℝ} {F : E → E}
    (hF : IsAlphaSymL0L1 α L₀ L₁ F) (hα34 : (3 / 4 : ℝ) ≤ α) (hα1 : α < 1)
    (hmono : IsMonotoneOperator F) {xStar : E} (hxStar : F xStar = 0) (x₀ : E) (K : ℕ) :
    let γ : E → ℝ := stepMono01 F α L₀ L₁
    let x : ℕ → E := extragradientIter F γ γ x₀
    MonotoneEquation.minPrefixVal (fun k ↦ ‖F (x k)‖ ^ 2) K ≤
      16 * (propK0 α L₀ +
        (propK1 α L₁ + (2 : ℝ) ^ (-(3 : ℝ) / 2) * propK2 α L₁ ^ (1 - α)) *
          alphaNormBound α L₀ L₁ ‖x₀ - xStar‖) ^ 2 *
        ‖x₀ - xStar‖ ^ 2 / ((K + 1 : ℕ) : ℝ) := by
  have hsharp := mono_alpha01_rate_sharp hF hα1 hmono hxStar x₀ K
  have hL₀ : 0 ≤ L₀ := hF.L₀_nonneg
  have hL₁ : 0 ≤ L₁ := hF.L₁_nonneg
  have hK0 : 0 ≤ propK0 α L₀ := propK0_nonneg hL₀
  have hK1 : 0 ≤ propK1 α L₁ := propK1_nonneg hL₁
  have hK2 : 0 ≤ propK2 α L₁ := propK2_nonneg hα1.le hL₁
  have hM : 0 ≤ alphaNormBound α L₀ L₁ ‖x₀ - xStar‖ :=
    alphaNormBound_nonneg hα1.le hL₀ hL₁ (norm_nonneg _)
  have hcoef2 : (64 / 7 : ℝ) * ((2 : ℝ) ^ (-3 * α / 2)) ^ 2 ≤
      16 * ((2 : ℝ) ^ (-(3 : ℝ) / 2)) ^ 2 := by
    have hpow_le : (2 : ℝ) ^ (3 * (1 - α) / 2) ≤ (2 : ℝ) ^ (3 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have hpow8 : (2 * (2 : ℝ) ^ (3 * (1 - α) / 2)) ^ 8 ≤ (Real.sqrt 7) ^ 8 := by
      have h1 : (2 * (2 : ℝ) ^ (3 * (1 - α) / 2)) ^ 8 ≤ (2 * (2 : ℝ) ^ (3 / 8 : ℝ)) ^ 8 :=
        pow_le_pow_left₀ (by positivity) (by gcongr) 8
      have h2 : (2 * (2 : ℝ) ^ (3 / 8 : ℝ)) ^ 8 = 2048 := by
        rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (3 / 8 : ℝ)) 8, ← Real.rpow_mul two_pos.le]
        norm_num
      have h3 : (Real.sqrt 7) ^ 8 = 2401 := by
        rw [show (Real.sqrt 7) ^ 8 = ((Real.sqrt 7) ^ 2) ^ 4 by ring, Real.sq_sqrt (by norm_num)]
        norm_num
      linarith
    have hbase : 2 * (2 : ℝ) ^ (3 * (1 - α) / 2) ≤ Real.sqrt 7 :=
      le_of_pow_le_pow_left₀ (by norm_num) (Real.sqrt_nonneg _) hpow8
    have hpow_split : (2 : ℝ) ^ (3 * (1 - α) / 2) =
        (2 : ℝ) ^ (-3 * α / 2) / (2 : ℝ) ^ (-(3 : ℝ) / 2) := by
      rw [← Real.rpow_sub two_pos]; congr 1; ring
    have hlin : (8 / Real.sqrt 7) * (2 : ℝ) ^ (-3 * α / 2) ≤ 4 * (2 : ℝ) ^ (-(3 : ℝ) / 2) := by
      rw [hpow_split] at hbase
      have hpos1 : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
      have hpos2 : 0 < (2 : ℝ) ^ (-(3 : ℝ) / 2) := Real.rpow_pos_of_pos two_pos _
      have hmul := mul_le_mul_of_nonneg_right hbase hpos2.le
      rw [mul_assoc, div_mul_cancel₀ _ hpos2.ne'] at hmul
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos1]
      linarith
    have hsq := pow_le_pow_left₀ (by positivity) hlin 2
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq ⊢
    exact hsq
  have hinner :
      (64 / 7 : ℝ) * (propK0 α L₀ +
        (propK1 α L₁ + (2 : ℝ) ^ (-3 * α / 2) * propK2 α L₁ ^ (1 - α)) *
          alphaNormBound α L₀ L₁ ‖x₀ - xStar‖) ^ 2 ≤
      16 * (propK0 α L₀ +
        (propK1 α L₁ + (2 : ℝ) ^ (-(3 : ℝ) / 2) * propK2 α L₁ ^ (1 - α)) *
          alphaNormBound α L₀ L₁ ‖x₀ - xStar‖) ^ 2 := by
    have hlin :
        (8 / Real.sqrt 7) * (propK0 α L₀ +
          (propK1 α L₁ + (2 : ℝ) ^ (-3 * α / 2) * propK2 α L₁ ^ (1 - α)) *
            alphaNormBound α L₀ L₁ ‖x₀ - xStar‖) ≤
        4 * (propK0 α L₀ +
          (propK1 α L₁ + (2 : ℝ) ^ (-(3 : ℝ) / 2) * propK2 α L₁ ^ (1 - α)) *
            alphaNormBound α L₀ L₁ ‖x₀ - xStar‖) := by
      have h0 : (8 / Real.sqrt 7) * propK0 α L₀ ≤ 4 * propK0 α L₀ := by
        have : 8 / Real.sqrt 7 ≤ 4 := by
          rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
          have : 2 ≤ Real.sqrt 7 := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
            exact Real.sqrt_le_sqrt (by norm_num)
          linarith
        exact mul_le_mul_of_nonneg_right this hK0
      have h1 : (8 / Real.sqrt 7) * propK1 α L₁ ≤ 4 * propK1 α L₁ := by
        have : 8 / Real.sqrt 7 ≤ 4 := by
          rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
          have : 2 ≤ Real.sqrt 7 := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
            exact Real.sqrt_le_sqrt (by norm_num)
          linarith
        exact mul_le_mul_of_nonneg_right this hK1
      have h2 : (8 / Real.sqrt 7) * (2 : ℝ) ^ (-3 * α / 2) ≤
          4 * (2 : ℝ) ^ (-(3 : ℝ) / 2) := by
        have hsq' : ((8 / Real.sqrt 7) * (2 : ℝ) ^ (-3 * α / 2)) ^ 2 ≤
            (4 * (2 : ℝ) ^ (-(3 : ℝ) / 2)) ^ 2 := by
          rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
          norm_num
          simpa only [neg_mul, neg_div] using hcoef2
        exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq'
      have hK2_pow : 0 ≤ propK2 α L₁ ^ (1 - α) * alphaNormBound α L₀ L₁ ‖x₀ - xStar‖ :=
        mul_nonneg (Real.rpow_nonneg hK2 _) hM
      have h3 : (8 / Real.sqrt 7) * ((2 : ℝ) ^ (-3 * α / 2) *
          (propK2 α L₁ ^ (1 - α) * alphaNormBound α L₀ L₁ ‖x₀ - xStar‖)) ≤
          4 * ((2 : ℝ) ^ (-(3 : ℝ) / 2) *
            (propK2 α L₁ ^ (1 - α) * alphaNormBound α L₀ L₁ ‖x₀ - xStar‖)) := by
        calc (8 / Real.sqrt 7) * ((2 : ℝ) ^ (-3 * α / 2) *
                (propK2 α L₁ ^ (1 - α) * alphaNormBound α L₀ L₁ ‖x₀ - xStar‖))
            = ((8 / Real.sqrt 7) * (2 : ℝ) ^ (-3 * α / 2)) *
                (propK2 α L₁ ^ (1 - α) * alphaNormBound α L₀ L₁ ‖x₀ - xStar‖) := by ring
          _ ≤ (4 * (2 : ℝ) ^ (-(3 : ℝ) / 2)) *
                (propK2 α L₁ ^ (1 - α) * alphaNormBound α L₀ L₁ ‖x₀ - xStar‖) :=
              mul_le_mul_of_nonneg_right h2 hK2_pow
          _ = 4 * ((2 : ℝ) ^ (-(3 : ℝ) / 2) *
                (propK2 α L₁ ^ (1 - α) * alphaNormBound α L₀ L₁ ‖x₀ - xStar‖)) := by ring
      have h1M : (8 / Real.sqrt 7) * (propK1 α L₁ * alphaNormBound α L₀ L₁ ‖x₀ - xStar‖) ≤
          4 * (propK1 α L₁ * alphaNormBound α L₀ L₁ ‖x₀ - xStar‖) := by
        have := mul_le_mul_of_nonneg_right h1 hM
        linarith
      linarith
    have hsq := pow_le_pow_left₀ (by positivity) hlin 2
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq ⊢
    exact hsq
  exact hsharp.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hinner (sq_nonneg _))
    (Nat.cast_nonneg _))

end MonotoneRates

end Papers.arxiv_2510_22421
