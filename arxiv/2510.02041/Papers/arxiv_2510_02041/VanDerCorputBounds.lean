module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting Liu, Jinjin Ma, Binjie Chang, Xinhua
   Xiong, "Effective Upper Bound Estimates for $|\zeta'(1/2+it)|$ via Exponential Sums",
   arXiv:2510.02041v1, https://arxiv.org/abs/2510.02041. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_02041/README.md.
-/

public import PaperLib.NumberTheory.ExponentialSum.VanDerCorput
public import Papers.arxiv_2510_02041.ZetaRepresentation

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Papers.arxiv_2510_02041.TailSum
import Papers.arxiv_2510_02041.TrigIntegrals

/-!
# Van der Corput Exponential Sum Bounds (Lemmas 4.1 and 4.3–4.6)

This module formalizes the exponential sum inequalities used in Section 4 (`riemann-zeta.tex`
lines 398–512) of Liu, Ma, Chang, and Xiong (`arXiv:2510.02041v1`):

- `Papers.arxiv_2510_02041.lemma4_3`: Weyl–van der Corput differencing bound (`\label{lemma4.3}`,
  Eq. `\label{18}`).
- `Papers.arxiv_2510_02041.lemma4_6_sqrt`, `lemma4_6_inv_sqrt`, `lemma4_6_linear`,
  `lemma4_6_const`: Fejér-weighted finite power-sum bounds.
- `Papers.arxiv_2510_02041.norm_integral_exp_two_pi_mul_I_le_of_deriv_pos`: first-derivative van
  der Corput oscillatory integral bound (`\cite[Lemma 3]{1}`).

## Source correspondence

- `riemann-zeta.tex` Section 4.2, Lemma `\label{lemma4.3}` (Eq. `\label{18}`, lines 468–477):
  `lemma4_3`.
- `riemann-zeta.tex` Section 4.2, Lemma `\label{lemma4.6}` (lines 504–512): `lemma4_6_sqrt`,
  `lemma4_6_inv_sqrt`, `lemma4_6_linear`, `lemma4_6_const`.

## Formalization Notes

1. In `riemann-zeta.tex` line 475 (Lemma `\label{lemma4.3}`), the upper limit of `S'_m(K)` is
   printed as `N + L` rather than `N + K` (Lemma `\label{lemma4.4}` line 489 writes the intended
   `N_{j-1} + K`).
2. In `riemann-zeta.tex` lines 509–510 (Lemma `\label{lemma4.6}`), the last two identities are
   printed as `= (1/6) M^2` and `= (1/2) M`; the exact identities are `(M^2 - 1)/6` and `(M - 1)/2`,
   yielding `≤ (1/6) M^2` and `≤ (1/2) M` for `M ≥ 1`. See `README.md#formalization-notes`.
-/

@[expose] public section

open Complex Real Filter Topology Set MeasureTheory Finset
open scoped Interval

namespace Papers.arxiv_2510_02041

/-! ### Lemma 4.6: Fejér-weighted power sums -/

private lemma sum_Ico_one_linear_identity (M : ℕ) (hM : 1 ≤ M) :
    (∑ m ∈ Finset.Ico 1 M, ((M : ℝ) - m) * m) = ((M : ℝ) * ((M : ℝ) ^ 2 - 1)) / 6 := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    have hsum_id : (∑ m ∈ Finset.Ico 1 (M + 1), (m : ℝ)) = ((M : ℝ) * ((M : ℝ) + 1)) / 2 := by
      clear ih
      induction M, hM using Nat.le_induction with
      | base => simp
      | succ k hk ihk =>
        have hIco' : Finset.Ico 1 (k + 1 + 1) = insert (k + 1) (Finset.Ico 1 (k + 1)) := by
          ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco', Finset.sum_insert (by simp), ihk]
        push_cast
        ring
    have hIco : Finset.Ico 1 (M + 1) = insert M (Finset.Ico 1 M) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotmem : M ∉ Finset.Ico 1 M := by simp
    calc ∑ m ∈ Finset.Ico 1 (M + 1), (((M + 1 : ℕ) : ℝ) - m) * m
        = ∑ m ∈ Finset.Ico 1 (M + 1), ((((M : ℝ) - m) * m) + (m : ℝ)) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          push_cast; ring
      _ = (∑ m ∈ Finset.Ico 1 (M + 1), ((M : ℝ) - m) * m) +
            ∑ m ∈ Finset.Ico 1 (M + 1), (m : ℝ) := Finset.sum_add_distrib
      _ = ((M : ℝ) - M) * M + (∑ m ∈ Finset.Ico 1 M, ((M : ℝ) - m) * m) +
            ∑ m ∈ Finset.Ico 1 (M + 1), (m : ℝ) := by
          conv_lhs => arg 1; rw [hIco, Finset.sum_insert hnotmem]
      _ = ((M : ℝ) * ((M : ℝ) ^ 2 - 1)) / 6 + ((M : ℝ) * ((M : ℝ) + 1)) / 2 := by
          rw [ih, hsum_id]; ring
      _ = (((M + 1 : ℕ) : ℝ) * (((M + 1 : ℕ) : ℝ) ^ 2 - 1)) / 6 := by
          push_cast; ring

private lemma sum_Ico_one_const_identity (M : ℕ) (hM : 1 ≤ M) :
    (∑ m ∈ Finset.Ico 1 M, ((M : ℝ) - m)) = ((M : ℝ) * ((M : ℝ) - 1)) / 2 := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    have hIco : Finset.Ico 1 (M + 1) = insert M (Finset.Ico 1 M) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotmem : M ∉ Finset.Ico 1 M := by simp
    have hcard : (∑ _m ∈ Finset.Ico 1 (M + 1), (1 : ℝ)) = (M : ℝ) := by
      simp [Finset.sum_const, Nat.card_Ico]
    calc ∑ m ∈ Finset.Ico 1 (M + 1), (((M + 1 : ℕ) : ℝ) - m)
        = (∑ m ∈ Finset.Ico 1 (M + 1), ((M : ℝ) - m)) +
            ∑ _m ∈ Finset.Ico 1 (M + 1), (1 : ℝ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          push_cast; ring
      _ = ((M : ℝ) - M) + (∑ m ∈ Finset.Ico 1 M, ((M : ℝ) - m)) + (M : ℝ) := by
          conv_lhs => arg 1; rw [hIco, Finset.sum_insert hnotmem]
          rw [hcard]
      _ = (((M + 1 : ℕ) : ℝ) * (((M + 1 : ℕ) : ℝ) - 1)) / 2 := by
          rw [ih]; push_cast; ring

/-- **Lemma 4.6(3)** (`\label{lemma4.6}`, line 509): for `M ≥ 1`,
`∑_{m=1}^{M-1} (1 - m / M) * m ≤ (1 / 6) * M ^ 2`. -/
theorem lemma4_6_linear {M : ℕ} (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) * (m : ℝ) ≤ (1 / 6 : ℝ) * (M : ℝ) ^ 2 := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hrewrite : (∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) * (m : ℝ)) =
      (∑ m ∈ Finset.Ico 1 M, ((M : ℝ) - m) * m) / (M : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    field_simp [hM_pos.ne']
  rw [hrewrite, sum_Ico_one_linear_identity M hM]
  have h1 : ((M : ℝ) * ((M : ℝ) ^ 2 - 1)) / 6 / (M : ℝ) = ((M : ℝ) ^ 2 - 1) / 6 := by
    field_simp [hM_pos.ne']
  rw [h1]
  linarith

/-- **Lemma 4.6(4)** (`\label{lemma4.6}`, line 510): for `M ≥ 1`,
`∑_{m=1}^{M-1} (1 - m / M) ≤ (1 / 2) * M`. -/
theorem lemma4_6_const {M : ℕ} (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) ≤ (1 / 2 : ℝ) * (M : ℝ) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hrewrite : (∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M)) =
      (∑ m ∈ Finset.Ico 1 M, ((M : ℝ) - m)) / (M : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    field_simp [hM_pos.ne']
  rw [hrewrite, sum_Ico_one_const_identity M hM]
  have h1 : ((M : ℝ) * ((M : ℝ) - 1)) / 2 / (M : ℝ) = ((M : ℝ) - 1) / 2 := by
    field_simp [hM_pos.ne']
  rw [h1]
  linarith

private lemma fejer_sqrt_trapezoid_step {M : ℝ} (hM : 0 < M) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (((1 - x / M) * x ^ (1 / 2 : ℝ) + (1 - y / M) * y ^ (1 / 2 : ℝ)) / 2) * (y - x) ≤
      ((2 / 3 : ℝ) * y ^ (3 / 2 : ℝ) - (2 / (5 * M)) * y ^ (5 / 2 : ℝ)) -
      ((2 / 3 : ℝ) * x ^ (3 / 2 : ℝ) - (2 / (5 * M)) * x ^ (5 / 2 : ℝ)) := by
  set a := Real.sqrt x
  set b := Real.sqrt y
  have ha : 0 ≤ a := Real.sqrt_nonneg x
  have hb : 0 ≤ b := Real.sqrt_nonneg y
  have hab : a ≤ b := Real.sqrt_le_sqrt hxy
  have hx_eq : x = a ^ 2 := (Real.sq_sqrt hx).symm
  have hy_eq : y = b ^ 2 := (Real.sq_sqrt (hx.trans hxy)).symm
  have hx12 : x ^ (1 / 2 : ℝ) = a := (Real.sqrt_eq_rpow x).symm
  have hy12 : y ^ (1 / 2 : ℝ) = b := (Real.sqrt_eq_rpow y).symm
  have hx32 : x ^ (3 / 2 : ℝ) = a ^ 3 := by
    rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add' hx (by norm_num),
      Real.rpow_one, hx12, hx_eq]; ring
  have hy32 : y ^ (3 / 2 : ℝ) = b ^ 3 := by
    rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add' (hx.trans hxy) (by norm_num), Real.rpow_one, hy12, hy_eq]; ring
  have hx52 : x ^ (5 / 2 : ℝ) = a ^ 5 := by
    rw [show (5 / 2 : ℝ) = 2 + (1 / 2 : ℝ) by norm_num, Real.rpow_add' hx (by norm_num),
      Real.rpow_two, hx12, hx_eq]; ring
  have hy52 : y ^ (5 / 2 : ℝ) = b ^ 5 := by
    rw [show (5 / 2 : ℝ) = 2 + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add' (hx.trans hxy) (by norm_num), Real.rpow_two, hy12, hy_eq]; ring
  rw [hx12, hy12, hx32, hy32, hx52, hy52, hx_eq, hy_eq]
  have hdiff : ((2 / 3 : ℝ) * b ^ 3 - (2 / (5 * M)) * b ^ 5) -
      ((2 / 3 : ℝ) * a ^ 3 - (2 / (5 * M)) * a ^ 5) -
      (((1 - a ^ 2 / M) * a + (1 - b ^ 2 / M) * b) / 2) * (b ^ 2 - a ^ 2) =
      (b - a) ^ 3 * (1 / 6 + (b ^ 2 + 3 * a * b + a ^ 2) / (10 * M)) := by
    field_simp [hM.ne']
    ring
  rw [← sub_nonneg, hdiff]
  exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hab) 3) (by positivity)

/-- **Lemma 4.6(1)** (`\label{lemma4.6}`, line 507): for all `M : ℕ`,
`∑_{m=1}^{M-1} (1 - m / M) * m^{1/2} ≤ (4 / 15) * M^{3/2}`. -/
theorem lemma4_6_sqrt (M : ℕ) :
    ∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) * (m : ℝ) ^ (1 / 2 : ℝ) ≤
      (4 / 15 : ℝ) * (M : ℝ) ^ (3 / 2 : ℝ) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM_pos_nat
  · simp
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos_nat
  let f : ℝ → ℝ := fun x ↦ (1 - x / M) * x ^ (1 / 2 : ℝ)
  let F : ℝ → ℝ := fun x ↦ (2 / 3 : ℝ) * x ^ (3 / 2 : ℝ) - (2 / (5 * M)) * x ^ (5 / 2 : ℝ)
  have hf0 : f 0 = 0 := by simp [f]
  have hfM : f M = 0 := by simp [f, div_self hM.ne']
  have hsum_trap : ∀ K : ℕ,
      (∑ m ∈ Finset.range K, (f (m : ℝ) + f ((m + 1 : ℕ) : ℝ)) / 2) ≤ F (K : ℝ) := by
    intro K
    induction K with
    | zero => simp [F]
    | succ K ih =>
      rw [Finset.sum_range_succ]
      have hstep := fejer_sqrt_trapezoid_step hM (Nat.cast_nonneg K)
        (Nat.cast_le.mpr (Nat.le_succ K))
      have hdiff : ((K + 1 : ℕ) : ℝ) - (K : ℝ) = 1 := by push_cast; ring
      rw [hdiff, mul_one] at hstep
      dsimp [f, F] at hstep ih ⊢
      linarith
  have htrap_eq : (∑ m ∈ Finset.range M, (f (m : ℝ) + f ((m + 1 : ℕ) : ℝ)) / 2) =
      ∑ m ∈ Finset.Ico 1 M, f (m : ℝ) := by
    have hsplit_sum : (∑ m ∈ Finset.range M, (f (m : ℝ) + f ((m + 1 : ℕ) : ℝ)) / 2) =
        ((∑ m ∈ Finset.range M, f (m : ℝ)) + ∑ m ∈ Finset.range M, f ((m + 1 : ℕ) : ℝ)) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
    have hr1 : (∑ m ∈ Finset.range M, f (m : ℝ)) = ∑ m ∈ Finset.Ico 1 M, f (m : ℝ) := by
      have hdecomp : Finset.range M = insert 0 (Finset.Ico 1 M) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hdecomp, Finset.sum_insert (by simp), Nat.cast_zero, hf0, zero_add]
    have hr2 : (∑ m ∈ Finset.range M, f ((m + 1 : ℕ) : ℝ)) = ∑ m ∈ Finset.Ico 1 M, f (m : ℝ) := by
      have hshift : (∑ m ∈ Finset.range M, f ((m + 1 : ℕ) : ℝ)) =
          ∑ k ∈ Finset.Ico 1 (M + 1), f (k : ℝ) := by
        refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ ?_
        · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Ico]; omega
        · intro m₁ _ m₂ _ h; omega
        · intro k hk
          rw [Finset.mem_Ico] at hk
          exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro m _; rfl
      have hdecomp : Finset.Ico 1 (M + 1) = insert M (Finset.Ico 1 M) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hshift, hdecomp, Finset.sum_insert (by simp), hfM, zero_add]
    rw [hsplit_sum, hr1, hr2]
    ring
  have hFM : F (M : ℝ) = (4 / 15 : ℝ) * (M : ℝ) ^ (3 / 2 : ℝ) := by
    dsimp [F]
    have hpow : (M : ℝ) ^ (5 / 2 : ℝ) = (M : ℝ) * (M : ℝ) ^ (3 / 2 : ℝ) := by
      rw [show (5 / 2 : ℝ) = 1 + (3 / 2 : ℝ) by norm_num,
        Real.rpow_add hM, Real.rpow_one]
    rw [hpow]
    field_simp [hM.ne']
    ring
  calc ∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) * (m : ℝ) ^ (1 / 2 : ℝ)
      = ∑ m ∈ Finset.Ico 1 M, f (m : ℝ) := rfl
    _ = ∑ m ∈ Finset.range M, (f (m : ℝ) + f ((m + 1 : ℕ) : ℝ)) / 2 := htrap_eq.symm
    _ ≤ F (M : ℝ) := hsum_trap M
    _ = (4 / 15 : ℝ) * (M : ℝ) ^ (3 / 2 : ℝ) := hFM

private lemma fejer_inv_sqrt_step {M : ℝ} (hM : 0 < M) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy_pos : 0 < y) :
    (1 - y / M) * y ^ (-(1 / 2 : ℝ)) * (y - x) ≤
      (2 * y ^ (1 / 2 : ℝ) - (2 / (3 * M)) * y ^ (3 / 2 : ℝ)) -
      (2 * x ^ (1 / 2 : ℝ) - (2 / (3 * M)) * x ^ (3 / 2 : ℝ)) := by
  set a := Real.sqrt x
  set b := Real.sqrt y
  have ha : 0 ≤ a := Real.sqrt_nonneg x
  have hb : 0 < b := Real.sqrt_pos.mpr hy_pos
  have hab : a ≤ b := Real.sqrt_le_sqrt hxy
  have hx_eq : x = a ^ 2 := (Real.sq_sqrt hx).symm
  have hy_eq : y = b ^ 2 := (Real.sq_sqrt hy_pos.le).symm
  have hx12 : x ^ (1 / 2 : ℝ) = a := (Real.sqrt_eq_rpow x).symm
  have hy12 : y ^ (1 / 2 : ℝ) = b := (Real.sqrt_eq_rpow y).symm
  have hy_neg12 : y ^ (-(1 / 2 : ℝ)) = b⁻¹ := by
    rw [Real.rpow_neg hy_pos.le, hy12]
  have hx32 : x ^ (3 / 2 : ℝ) = a ^ 3 := by
    rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add' hx (by norm_num),
      Real.rpow_one, hx12, hx_eq]; ring
  have hy32 : y ^ (3 / 2 : ℝ) = b ^ 3 := by
    rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add' hy_pos.le (by norm_num), Real.rpow_one, hy12, hy_eq]; ring
  rw [hy_neg12, hx12, hy12, hx32, hy32, hx_eq, hy_eq]
  have hdiff : (2 * b - (2 / (3 * M)) * b ^ 3) - (2 * a - (2 / (3 * M)) * a ^ 3) -
      (1 - b ^ 2 / M) * b⁻¹ * (b ^ 2 - a ^ 2) =
      (b - a) ^ 2 * ((3 * M + b ^ 2 + 2 * a * b) / (3 * M * b)) := by
    field_simp [hM.ne', hb.ne']
    ring
  rw [← sub_nonneg, hdiff]
  exact mul_nonneg (sq_nonneg _) (div_nonneg (by positivity) (by positivity))

/-- **Lemma 4.6(2)** (`\label{lemma4.6}`, line 508): for all `M : ℕ`,
`∑_{m=1}^{M-1} (1 - m / M) * m^{-1/2} ≤ (4 / 3) * M^{1/2}`. -/
theorem lemma4_6_inv_sqrt (M : ℕ) :
    ∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) * (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      (4 / 3 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM_pos_nat
  · simp
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos_nat
  let G : ℝ → ℝ := fun x ↦ 2 * x ^ (1 / 2 : ℝ) - (2 / (3 * M)) * x ^ (3 / 2 : ℝ)
  have hsum_le : ∀ K : ℕ,
      (∑ m ∈ Finset.Ico 1 (K + 1), (1 - (m : ℝ) / M) * (m : ℝ) ^ (-(1 / 2 : ℝ))) ≤ G K := by
    intro K
    induction K with
    | zero => simp [G]
    | succ K ih =>
      have hIco : Finset.Ico 1 (K + 1 + 1) = insert (K + 1) (Finset.Ico 1 (K + 1)) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp)]
      have hstep := fejer_inv_sqrt_step hM (Nat.cast_nonneg K)
        (Nat.cast_le.mpr (Nat.le_succ K)) (Nat.cast_pos.mpr (Nat.succ_pos K))
      have hdiff : ((K + 1 : ℕ) : ℝ) - (K : ℝ) = 1 := by push_cast; ring
      rw [hdiff, mul_one] at hstep
      dsimp [G] at hstep ih ⊢
      linarith
  have hGM_1 : G ((M - 1 : ℕ) : ℝ) ≤ G (M : ℝ) := by
    have hst := fejer_inv_sqrt_step hM (Nat.cast_nonneg (M - 1))
      (Nat.cast_le.mpr (Nat.sub_le M 1)) hM
    have hdiff : (M : ℝ) - ((M - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub hM_pos_nat]; push_cast; ring
    rw [hdiff, mul_one, div_self hM.ne', sub_self, zero_mul] at hst
    dsimp [G] at hst ⊢
    linarith
  have hGM : G (M : ℝ) = (4 / 3 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) := by
    dsimp [G]
    have hpow : (M : ℝ) ^ (3 / 2 : ℝ) = (M : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hM, Real.rpow_one]
    rw [hpow]
    field_simp [hM.ne']
    ring
  have hM_eq : M - 1 + 1 = M := Nat.sub_add_cancel hM_pos_nat
  calc ∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) * (m : ℝ) ^ (-(1 / 2 : ℝ))
      = ∑ m ∈ Finset.Ico 1 (M - 1 + 1), (1 - (m : ℝ) / M) * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [hM_eq]
    _ ≤ G ((M - 1 : ℕ) : ℝ) := hsum_le (M - 1)
    _ ≤ G (M : ℝ) := hGM_1
    _ = (4 / 3 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) := hGM

/-! ### Lemma 4.3: Weyl–van der Corput differencing -/

/-- **Lemma 4.3** (`\label{lemma4.3}`, `\cite[Lemma 5]{1}`, Eq. `\label{18}`, lines 468–477):
for `f : ℕ → ℝ` and `M ≥ 1`,
`‖∑_{n=N+1}^{N+L} exp(2π i f(n))‖² ≤ ((L+M)L)/M + (2(L+M)/M) ∑_{m=1}^{M-1} (1 - m/M) max_{K ≤ L}
|S'_m(K)|`. -/
theorem lemma4_3 (f : ℕ → ℝ) (N L M : ℕ) (hM : 1 ≤ M) :
    ‖∑ n ∈ Finset.Ioc N (N + L), Complex.exp (2 * Real.pi * Complex.I * (f n : ℂ))‖ ^ 2 ≤
      (((L + M : ℕ) : ℝ) * L) / M +
        (2 * ((L + M : ℕ) : ℝ) / M) *
          ∑ m ∈ Finset.Ico 1 M, (1 - (m : ℝ) / M) *
            Finset.sup' (Finset.Iic L) ⟨0, Finset.mem_Iic.mpr (Nat.zero_le L)⟩
              (fun K ↦ ‖∑ n ∈ Finset.Ioc N (N + K),
                Complex.exp (2 * Real.pi * Complex.I * ((f (n + m) - f n : ℝ) : ℂ))‖) := by
  let ξ : ℕ → ℂ := fun n ↦ Complex.exp (2 * Real.pi * Complex.I * (f n : ℂ))
  have hnorm1 : ∀ n : ℕ, ‖ξ n‖ = 1 := fun n ↦ by
    have harg : 2 * Real.pi * Complex.I * (f n : ℂ) =
        ((2 * Real.pi * f n : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    dsimp [ξ]
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hsub : (N + L) - N = L := Nat.add_sub_cancel_left N L
  have hvdc := CircleMethod.norm_sum_Ioc_nat_sq_le_weylVanDerCorput (M₁ := N) (M₂ := N + L)
    (H := M) (ξ := ξ) hM
  rw [hsub] at hvdc
  have hdiag : ∑ n ∈ Finset.Ioc N (N + L), ‖ξ n‖ ^ 2 = (L : ℝ) := by
    simp [hnorm1]
  rw [hdiag] at hvdc
  refine hvdc.trans ?_
  have h1 : (((L : ℕ) + M : ℝ) / M) * (L : ℝ) = (((L + M : ℕ) : ℝ) * L) / M := by
    push_cast; ring
  have h2 : 2 * ((L : ℕ) + M : ℝ) / M = 2 * ((L + M : ℕ) : ℝ) / M := by
    push_cast; ring
  rw [h1, h2]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine Finset.sum_le_sum fun m hm ↦ ?_
  rw [Finset.mem_Ico] at hm
  have hw_nn : 0 ≤ 1 - (m : ℝ) / M :=
    sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hM)).mpr (Nat.cast_le.mpr hm.2.le))
  refine mul_le_mul_of_nonneg_left ?_ hw_nn
  have hprod : ∀ n : ℕ, ξ (n + m) * star (ξ n) =
      Complex.exp (2 * Real.pi * Complex.I * ((f (n + m) - f n : ℝ) : ℂ)) := fun n ↦ by
    dsimp [ξ]
    have harg1 : 2 * Real.pi * Complex.I * (f (n + m) : ℂ) =
        ((2 * Real.pi * f (n + m) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have harg0 : 2 * Real.pi * Complex.I * (f n : ℂ) =
        ((2 * Real.pi * f n : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hargd : 2 * Real.pi * Complex.I * ((f (n + m) - f n : ℝ) : ℂ) =
        ((2 * Real.pi * (f (n + m) - f n) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg1, harg0, hargd, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  let g : ℕ → ℝ := fun K ↦ ‖∑ n ∈ Finset.Ioc N (N + K),
    Complex.exp (2 * Real.pi * Complex.I * ((f (n + m) - f n : ℝ) : ℂ))‖
  have hre_le : (∑ n ∈ Finset.Ioc N (N + L - m), ξ (n + m) * star (ξ n)).re ≤
      ‖∑ n ∈ Finset.Ioc N (N + L - m),
        Complex.exp (2 * Real.pi * Complex.I * ((f (n + m) - f n : ℝ) : ℂ))‖ := by
    have hsum_congr : (∑ n ∈ Finset.Ioc N (N + L - m), ξ (n + m) * star (ξ n)) =
        ∑ n ∈ Finset.Ioc N (N + L - m),
          Complex.exp (2 * Real.pi * Complex.I * ((f (n + m) - f n : ℝ) : ℂ)) :=
      Finset.sum_congr rfl fun n _ ↦ hprod n
    rw [hsum_congr]
    exact Complex.re_le_norm _
  by_cases hmL : m ≤ L
  · have hlim : Finset.Ioc N (N + L - m) = Finset.Ioc N (N + (L - m)) := by congr 1; omega
    have hre_le' : (∑ n ∈ Finset.Ioc N (N + L - m), ξ (n + m) * star (ξ n)).re ≤ g (L - m) := by
      dsimp [g]
      rwa [← hlim]
    exact hre_le'.trans (Finset.le_sup' g (Finset.mem_Iic.mpr (Nat.sub_le L m)))
  · have hempty : Finset.Ioc N (N + L - m) = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty, Complex.zero_re]
    have hg0 : 0 ≤ g 0 := norm_nonneg _
    exact hg0.trans (Finset.le_sup' g (Finset.mem_Iic.mpr (Nat.zero_le L)))

/-! ### Complex integration-by-parts bound for first-derivative oscillatory integrals -/

/-- Complex integration-by-parts bound: if `a ≤ b`, `0 < c ≤ g' x`, and `0 ≤ g'' x` on `[a, b]`,
then `‖∫ x in a..b, Complex.exp (2 * Real.pi * Complex.I * (g x : ℂ))‖ ≤ 1 / (Real.pi * c)`. -/
theorem norm_integral_exp_two_pi_mul_I_le_of_deriv_pos {a b c : ℝ} (hab : a ≤ b) (hc : 0 < c)
    {g g' g'' : ℝ → ℝ}
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Icc a b, HasDerivAt g' (g'' x) x)
    (hg''_cont : ContinuousOn g'' (Icc a b))
    (hg'_ge : ∀ x ∈ Icc a b, c ≤ g' x)
    (hg''_nn : ∀ x ∈ Icc a b, 0 ≤ g'' x) :
    ‖∫ x in a..b, Complex.exp (2 * Real.pi * Complex.I * (g x : ℂ))‖ ≤ 1 / (Real.pi * c) := by
  let k : ℂ := 2 * Real.pi * Complex.I
  have hk_ne : k ≠ 0 := by
    dsimp [k]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hk_norm : ‖k‖ = 2 * Real.pi := by
    dsimp [k]
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  let F : ℝ → ℂ := fun x ↦ Complex.exp (k * (g x : ℂ)) / (k * (g' x : ℂ))
  let R : ℝ → ℂ := fun x ↦ Complex.exp (k * (g x : ℂ)) * (g'' x : ℂ) / (k * (g' x : ℂ) ^ 2)
  have hF_deriv : ∀ x ∈ uIcc a b, HasDerivAt F (Complex.exp (k * (g x : ℂ)) - R x) x := by
    intro x hx; rw [uIcc_of_le hab] at hx
    have hgx_pos : 0 < g' x := hc.trans_le (hg'_ge x hx)
    have hgx_ne : (g' x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgx_pos.ne'
    have hd_num : HasDerivAt (fun u : ℝ ↦ Complex.exp (k * (g u : ℂ)))
        (Complex.exp (k * (g x : ℂ)) * (k * (g' x : ℂ))) x :=
      ((hg x hx).ofReal_comp.const_mul k).cexp
    have hd_den : HasDerivAt (fun u : ℝ ↦ k * (g' u : ℂ)) (k * (g'' x : ℂ)) x :=
      (hg' x hx).ofReal_comp.const_mul k
    refine (hd_num.div hd_den (mul_ne_zero hk_ne hgx_ne)).congr_deriv ?_
    dsimp [R]
    field_simp [hk_ne, hgx_ne]
  have hR_cont : ContinuousOn R (uIcc a b) := by
    rw [uIcc_of_le hab]
    intro x hx
    have hgx_pos : 0 < g' x := hc.trans_le (hg'_ge x hx)
    have hg_cont : ContinuousAt g x := (hg x hx).continuousAt
    have hg'_cont : ContinuousAt g' x := (hg' x hx).continuousAt
    have hnum : ContinuousWithinAt
        (fun u : ℝ ↦ Complex.exp (k * (g u : ℂ)) * (g'' u : ℂ)) (Icc a b) x :=
      ((Complex.continuous_exp.continuousAt.comp
        (continuousAt_const.mul
          (Complex.continuous_ofReal.continuousAt.comp hg_cont))).continuousWithinAt).mul
        (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (hg''_cont x hx))
    have hden : ContinuousWithinAt (fun u : ℝ ↦ k * (g' u : ℂ) ^ 2) (Icc a b) x :=
      (continuousAt_const.mul
        ((Complex.continuous_ofReal.continuousAt.comp hg'_cont).pow 2)).continuousWithinAt
    exact hnum.div hden
      (mul_ne_zero hk_ne (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hgx_pos.ne')))
  have hint_cont : ContinuousOn (fun u : ℝ ↦ Complex.exp (k * (g u : ℂ)) - R u) (uIcc a b) := by
    refine ContinuousOn.sub ?_ hR_cont
    rw [uIcc_of_le hab]
    intro x hx
    exact (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul
      (Complex.continuous_ofReal.continuousAt.comp (hg x hx).continuousAt))).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_cont.intervalIntegrable
  have hi_exp : IntervalIntegrable (fun u : ℝ ↦ Complex.exp (k * (g u : ℂ))) volume a b := by
    refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
    rw [uIcc_of_le hab] at hx
    exact (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul
      (Complex.continuous_ofReal.continuousAt.comp (hg x hx).continuousAt))).continuousWithinAt
  rw [intervalIntegral.integral_sub hi_exp hR_cont.intervalIntegrable] at hftc
  have hexp_eq : (∫ u in a..b, Complex.exp (k * (g u : ℂ))) = F b - F a + ∫ u in a..b, R u :=
    sub_eq_iff_eq_add.mp hftc
  have hinv_ftc : (∫ x in a..b, g'' x / (2 * Real.pi * g' x ^ 2)) =
      1 / (2 * Real.pi * g' a) - 1 / (2 * Real.pi * g' b) := by
    have hd_inv : ∀ x ∈ uIcc a b, HasDerivAt (fun u : ℝ ↦ -(2 * Real.pi * g' u)⁻¹)
        (g'' x / (2 * Real.pi * g' x ^ 2)) x := by
      intro x hx; rw [uIcc_of_le hab] at hx
      have hgx_pos : 0 < g' x := hc.trans_le (hg'_ge x hx)
      have hd1 : HasDerivAt (fun u : ℝ ↦ 2 * Real.pi * g' u) (2 * Real.pi * g'' x) x :=
        (hg' x hx).const_mul (2 * Real.pi)
      refine ((hd1.inv (mul_ne_zero (by positivity) hgx_pos.ne')).neg).congr_deriv ?_
      field_simp [Real.pi_ne_zero, hgx_pos.ne']
    have hc_inv : ContinuousOn (fun x : ℝ ↦ g'' x / (2 * Real.pi * g' x ^ 2)) (uIcc a b) := by
      rw [uIcc_of_le hab]; intro x hx
      have hgx_pos : 0 < g' x := hc.trans_le (hg'_ge x hx)
      exact (hg''_cont x hx).div
        ((continuousAt_const.mul ((hg' x hx).continuousAt.pow 2)).continuousWithinAt)
        (by positivity)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_inv hc_inv.intervalIntegrable]
    simp only [one_div]
    ring
  have hR_norm : ‖∫ u in a..b, R u‖ ≤ 1 / (2 * Real.pi * g' a) - 1 / (2 * Real.pi * g' b) := by
    calc ‖∫ u in a..b, R u‖
        ≤ ∫ u in a..b, ‖R u‖ := intervalIntegral.norm_integral_le_integral_norm hab
      _ = ∫ u in a..b, g'' u / (2 * Real.pi * g' u ^ 2) := by
          refine intervalIntegral.integral_congr fun x hx ↦ ?_
          rw [uIcc_of_le hab] at hx
          have hgx_pos : 0 < g' x := hc.trans_le (hg'_ge x hx)
          have harg : k * (g x : ℂ) = ((2 * Real.pi * g x : ℝ) : ℂ) * Complex.I := by
            dsimp [k]; push_cast; ring
          dsimp [R]
          rw [norm_div, norm_mul, harg, Complex.norm_exp_ofReal_mul_I, one_mul,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg''_nn x hx),
            norm_mul, norm_pow, hk_norm, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hgx_pos]
      _ = 1 / (2 * Real.pi * g' a) - 1 / (2 * Real.pi * g' b) := hinv_ftc
  have hFb : ‖F b‖ = 1 / (2 * Real.pi * g' b) := by
    have hgb_pos : 0 < g' b := hc.trans_le (hg'_ge b ⟨hab, le_rfl⟩)
    have harg : k * (g b : ℂ) = ((2 * Real.pi * g b : ℝ) : ℂ) * Complex.I := by
      dsimp [k]; push_cast; ring
    dsimp [F]
    rw [norm_div, harg, Complex.norm_exp_ofReal_mul_I, norm_mul, hk_norm,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hgb_pos]
  have hFa : ‖F a‖ = 1 / (2 * Real.pi * g' a) := by
    have hga_pos : 0 < g' a := hc.trans_le (hg'_ge a ⟨le_rfl, hab⟩)
    have harg : k * (g a : ℂ) = ((2 * Real.pi * g a : ℝ) : ℂ) * Complex.I := by
      dsimp [k]; push_cast; ring
    dsimp [F]
    rw [norm_div, harg, Complex.norm_exp_ofReal_mul_I, norm_mul, hk_norm,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hga_pos]
  have hga_ge : c ≤ g' a := hg'_ge a ⟨le_rfl, hab⟩
  calc ‖∫ x in a..b, Complex.exp (2 * Real.pi * Complex.I * (g x : ℂ))‖
      = ‖∫ u in a..b, Complex.exp (k * (g u : ℂ))‖ := rfl
    _ = ‖F b - F a + ∫ u in a..b, R u‖ := by rw [hexp_eq]
    _ ≤ ‖F b - F a‖ + ‖∫ u in a..b, R u‖ := norm_add_le _ _
    _ ≤ ‖F b‖ + ‖F a‖ + ‖∫ u in a..b, R u‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ 1 / (2 * Real.pi * g' b) + 1 / (2 * Real.pi * g' a) +
          (1 / (2 * Real.pi * g' a) - 1 / (2 * Real.pi * g' b)) := by
        rw [hFb, hFa]; linarith
    _ = 1 / (Real.pi * g' a) := by ring
    _ ≤ 1 / (Real.pi * c) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity)
          (mul_le_mul_of_nonneg_left hga_ge Real.pi_pos.le)

end Papers.arxiv_2510_02041
