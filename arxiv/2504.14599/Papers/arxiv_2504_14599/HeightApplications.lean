module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghua Li, Zhenlu Wang, "Interpolated
   multiple $t$-values of general level with fixed weight, depth and height", arXiv:2504.14599,
   https://arxiv.org/abs/2504.14599. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2504_14599.Defs
public import Papers.arxiv_2504_14599.Indices

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic
import Papers.arxiv_2504_14599.Convergence
import Papers.arxiv_2504_14599.HypergeometricIdentities
import Papers.arxiv_2504_14599.MainTheorems

/-!
# Height-One and Maximal-Height Applications

This module formalizes the height-one and maximal-height applications of Theorem 2.1 in Zhonghua Li
and Zhenlu Wang, *Interpolated multiple $t$-values of general level with fixed weight, depth and
height* (`arXiv:2504.14599`, Sections 3.1–3.2), under standard Lean axioms.

## Main declarations

* `sumInterpolatedT₀_height_one`, `sumInterpolatedT₀_all_twos`: singleton evaluations of
  $X_0^r(k, n, 1)$ and $X_0^r(2n, n, n)$.
* `corollary_3_1`: generating function for height-one interpolated multiple $t$-values
  $t_{N,a}^r(k - n + 1, \{1\}^{n-1})$ as a ${}_3F_2(1)$ series.
* `sum_fixed_first_entry_eq_hypergeometric`: fixed first-entry generating function
  $\sum_{n=0}^\infty t_{N,a}^r(m, \{1\}^n) v^n$ as a ${}_{m+1}F_m(1)$ series for $m \ge 2$.
* `maximal_height_hypergeometric_eq_gamma_ratio`: intermediate four-Gamma evaluation of the $v = 0$
  specialization of Theorem 2.1 via PBM 7.4.4.28.
* `corollary_3_2`: generating function for maximal-height sums $X_0^r(k, n, n)$ as an exponential
  of depth-one $t$-values.
* `all_twos_generating_function`: generating function for all-twos interpolated multiple $t$-values
  $t_{N,a}^r(\{2\}^{n+1})$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.14599`), Section 3.1
(lines 317–330) and Section 3.2 (lines 333–356).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_14599

open Asymptotics Complex Filter Finset Topology

/-! ### 1. Singleton Sum Evaluations and Corollary 3.1 (Height One) -/

/-- Evaluation of $X_0^r(k, n, 1) = t_{N,a}^r(k - n + 1, \{1\}^{n-1})$ for $k \ge n + 1$ and
$n \ge 1$. -/
theorem sumInterpolatedT₀_height_one {N a k n : ℕ} (hkn : n + 1 ≤ k) (hn : 1 ≤ n)
    {R : Type*} [CommSemiring R] [Algebra ℝ R] (r : R) :
    sumInterpolatedT₀ N a r k n 1 =
      interpolatedMultipleTValue N a r ((k - n + 1) :: List.replicate (n - 1) 1) := by
  rw [sumInterpolatedT₀_def, admissibleIndexSet_height_one hkn hn, Finset.sum_singleton]

/-- Evaluation of $X_0^r(2n, n, n) = t_{N,a}^r(\{2\}^n)$ for $n \ge 1$. -/
theorem sumInterpolatedT₀_all_twos {N a n : ℕ} (hn : 1 ≤ n)
    {R : Type*} [CommSemiring R] [Algebra ℝ R] (r : R) :
    sumInterpolatedT₀ N a r (2 * n) n n =
      interpolatedMultipleTValue N a r (List.replicate n 2) := by
  rw [sumInterpolatedT₀_def, admissibleIndexSet_maximal_two hn, Finset.sum_singleton]

/-- **Corollary 3.1** (`main.tex` lines 320–325): generating function for height-one interpolated
multiple $t$-values of level $N$, obtained by setting $w = 0$ in Theorem 2.1. -/
theorem corollary_3_1 {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {r u v : ℂ}
    (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r) :
    (∑' p : {p : ℕ × ℕ // p.2 + 1 ≤ p.1 ∧ 1 ≤ p.2},
      interpolatedMultipleTValue N a r ((p.1.1 - p.1.2 + 1) :: List.replicate (p.1.2 - 1) 1) *
        u ^ (p.1.1 - p.1.2 - 1) * v ^ (p.1.2 - 1)) =
      1 / (((a : ℂ) - u) * ((a : ℂ) - v * r)) *
        Hypergeometric.generalized
          ![((a : ℂ) - u) / (N : ℂ), ((a : ℂ) + v * (1 - r)) / (N : ℂ), (1 : ℂ)]
          ![((a : ℂ) + (N : ℂ) - u) / (N : ℂ), ((a : ℂ) + (N : ℂ) - v * r) / (N : ℂ)] 1 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h21 := theorem_2_1 ha1 haN hu hv (w := 0) (by rw [norm_zero]; exact genRadius_pos r)
    (α₁ := u) (α₂ := v * r) (β₁ := -u) (β₂ := v * (1 - r))
    rfl (by ring) rfl (by ring)
  have hrhs1 : ((a : ℂ) + (-u)) / (N : ℂ) = ((a : ℂ) - u) / (N : ℂ) := by ring
  have hrhs2 : ((a : ℂ) - u) / (N : ℂ) + 1 = ((a : ℂ) + (N : ℂ) - u) / (N : ℂ) := by
    field_simp [hN]; ring
  have hrhs3 : ((a : ℂ) - v * r) / (N : ℂ) + 1 = ((a : ℂ) + (N : ℂ) - v * r) / (N : ℂ) := by
    field_simp [hN]; ring
  rw [hrhs1, hrhs2, hrhs3] at h21
  rw [← h21]
  refine (tsum_eq_tsum_of_ne_zero_bij
    (fun p ↦ ⟨(p.1.1.1, p.1.1.2, 1), p.1.2.1, le_rfl, p.1.2.2⟩) ?_ ?_ ?_).symm
  · intro p₁ p₂ h
    have h1 := congrArg (fun x ↦ x.1.1) h
    have h2 := congrArg (fun x ↦ x.1.2.1) h
    exact Subtype.ext (Subtype.ext (Prod.ext h1 h2))
  · intro t ht
    rw [Function.mem_support] at ht
    have hs1 : t.1.2.2 = 1 := by
      by_contra hne
      have hpos : 2 * t.1.2.2 - 2 ≠ 0 := by have := t.2.2.1; omega
      exact ht (by rw [zero_pow hpos, mul_zero])
    refine ⟨⟨⟨(t.1.1, t.1.2.1), by have := t.2.1; omega, by have := t.2.2.2; omega⟩, ?_⟩, ?_⟩
    · rw [Function.mem_support]
      intro h0
      apply ht
      have hkn : t.1.2.1 + 1 ≤ t.1.1 := by have := t.2.1; omega
      have hn : 1 ≤ t.1.2.1 := by have := t.2.2.2; omega
      rw [hs1, sumInterpolatedT₀_height_one hkn hn]
      simp only [mul_one, Nat.sub_self, pow_zero]
      exact h0
    · apply Subtype.ext
      rcases t with ⟨⟨k, n, s⟩, h⟩
      dsimp only at hs1 ⊢
      rw [hs1]
  · intro p
    dsimp only
    rw [sumInterpolatedT₀_height_one p.1.2.1 p.1.2.2]
    simp only [mul_one, Nat.sub_self, pow_zero]

/-! ### 2. Fixed First-Entry ${}_{m+1}F_m$ Generating Function -/

private lemma ascPochhammer_eval_succ_left_ha (w : ℂ) (n : ℕ) :
    (ascPochhammer ℂ (n + 1)).eval w = w * (ascPochhammer ℂ n).eval (w + 1) := by
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]

private lemma ascPochhammer_eval_div_add_one {w : ℂ} (hw : ∀ k : ℕ, w + (k : ℂ) ≠ 0) (n : ℕ) :
    (ascPochhammer ℂ n).eval w / (ascPochhammer ℂ n).eval (w + 1) = w / (w + (n : ℂ)) := by
  have hw0 : w ≠ 0 := by simpa using hw 0
  have hp1 : (ascPochhammer ℂ n).eval (w + 1) ≠ 0 := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval]
      refine mul_ne_zero ih ?_
      have hk := hw (k + 1)
      push_cast at hk
      convert hk using 1; ring
  rw [div_eq_div_iff hp1 (hw n)]
  have h1 := ascPochhammer_eval_succ_left_ha w n
  rw [ascPochhammer_succ_eval] at h1
  linear_combination h1

private lemma ascPochhammer_eval_ne_zero_ha {w : ℂ} (hw : ∀ k : ℕ, w + (k : ℂ) ≠ 0) (n : ℕ) :
    (ascPochhammer ℂ n).eval w ≠ 0 := by
  induction n with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_ne_zero ih (hw k)

private lemma gamma_add_nat_eq_mul_ascPochhammer_ha {w : ℂ} (hw : ∀ k : ℕ, w + (k : ℂ) ≠ 0)
    (n : ℕ) : Complex.Gamma (w + n) = Complex.Gamma w * (ascPochhammer ℂ n).eval w := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show w + ((k + 1 : ℕ) : ℂ) = (w + k) + 1 by push_cast; ring,
      Complex.Gamma_add_one (w + k) (hw k), ih, ascPochhammer_succ_eval]; ring

private lemma genRadius_le_one_eighth (r : ℂ) : genRadius r ≤ 1 / 8 := by
  rw [genRadius_def, one_div]
  exact inv_anti₀ (by norm_num) (by linarith [norm_nonneg r])

private lemma norm_mul_le_half_of_lt_genRadius {r v : ℂ} (hv : ‖v‖ < genRadius r) :
    ‖v * r‖ < 1 / 2 ∧ ‖v * (1 - r)‖ < 1 / 2 := by
  rw [genRadius_def] at hv
  have hR : (1 : ℝ) ≤ 1 + ‖r‖ := by linarith [norm_nonneg r]
  have h1r : ‖1 - r‖ ≤ 1 + ‖r‖ := (norm_sub_le _ _).trans (by simp)
  constructor
  · calc ‖v * r‖ = ‖v‖ * ‖r‖ := norm_mul _ _
      _ ≤ (8 * (1 + ‖r‖))⁻¹ * (1 + ‖r‖) := by gcongr; linarith
      _ = 1 / 8 := by field_simp
      _ < 1 / 2 := by norm_num
  · calc ‖v * (1 - r)‖ = ‖v‖ * ‖1 - r‖ := norm_mul _ _
      _ ≤ (8 * (1 + ‖r‖))⁻¹ * (1 + ‖r‖) := by gcongr
      _ = 1 / 8 := by field_simp
      _ < 1 / 2 := by norm_num

private lemma summable_pochhammer_ratio_div_shift {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    {r v : ℂ} (hv : ‖v‖ < genRadius r) :
    Summable fun q : ℕ ↦
      ‖(ascPochhammer ℂ q).eval (((a : ℂ) + v * (1 - r)) / (N : ℂ)) /
        (ascPochhammer ℂ q).eval (((a : ℂ) + (N : ℂ) - v * r) / (N : ℂ))‖ /
        ((q * N + a : ℕ) : ℝ) := by
  set b : ℂ := ((a : ℂ) + v * (1 - r)) / (N : ℂ)
  set d : ℂ := ((a : ℂ) + (N : ℂ) - v * r) / (N : ℂ)
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbd := norm_mul_le_half_of_lt_genRadius hv
  have hb_ne : ∀ k : ℕ, b + (k : ℂ) ≠ 0 := div_add_nat_ne_zero ha1 haN hbd.2
  have hd_eq : d = ((a : ℂ) - v * r) / (N : ℂ) + 1 := by simp only [d]; field_simp [hN]; ring
  have hd_ne : ∀ k : ℕ, d + (k : ℂ) ≠ 0 := fun k ↦ by
    rw [hd_eq]; exact div_add_one_add_ne_zero ha1 haN hbd.1 k
  have hGb : Complex.Gamma b ≠ 0 :=
    Complex.Gamma_ne_zero fun k hk ↦ hb_ne k (by linear_combination hk)
  have hGd : Complex.Gamma d ≠ 0 :=
    Complex.Gamma_ne_zero fun k hk ↦ hd_ne k (by linear_combination hk)
  have hdiff : b - d = (v - (N : ℂ)) / (N : ℂ) := by simp only [b, d]; field_simp [hN]; ring
  have hdiff_re : (b - d).re ≤ -(1 / 2 : ℝ) := by
    rw [hdiff, show (N : ℂ) = ((N : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_re,
      Complex.sub_re, Complex.ofReal_re, sub_div, div_self hN_pos.ne']
    have hv8 : ‖v‖ < 1 / 8 := hv.trans_le (genRadius_le_one_eighth r)
    have hvre : v.re / (N : ℝ) ≤ 1 / 8 := by
      have h1 : v.re ≤ 1 / 8 := (Complex.re_le_norm v).trans hv8.le
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      calc v.re / (N : ℝ) ≤ (1 / 8 : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right h1 hN_pos.le
        _ ≤ (1 / 8 : ℝ) / 1 := div_le_div_of_nonneg_left (by norm_num) zero_lt_one hN1
        _ = 1 / 8 := div_one _
    linarith
  have heq : (fun q : ℕ ↦ (ascPochhammer ℂ q).eval b / (ascPochhammer ℂ q).eval d) ~[atTop]
      fun q : ℕ ↦ (Complex.Gamma d / Complex.Gamma b) * (q : ℂ) ^ (b - d) := by
    have hq := (IsEquivalent.refl (u := Function.const ℕ (Complex.Gamma d / Complex.Gamma b))).mul
      ((Complex.isEquivalent_Gamma_natCast_add_one_add (b - 1)).div
        (Complex.isEquivalent_Gamma_natCast_add_one_add (d - 1)))
    refine (hq.congr_left ?_).congr_right ?_
    · refine Filter.Eventually.of_forall fun q ↦ ?_
      simp only [Pi.mul_apply, Pi.div_apply, Function.const_apply]
      rw [show (q : ℂ) + 1 + (b - 1) = b + q by ring,
        show (q : ℂ) + 1 + (d - 1) = d + q by ring,
        gamma_add_nat_eq_mul_ascPochhammer_ha hb_ne q,
        gamma_add_nat_eq_mul_ascPochhammer_ha hd_ne q]
      field_simp [hGb, hGd, ascPochhammer_eval_ne_zero_ha hd_ne q]
    · filter_upwards [eventually_ne_atTop 0] with q hq0
      have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
      have hfac : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.factorial_ne_zero
      simp only [Pi.mul_apply, Pi.div_apply, Function.const_apply]
      rw [show ((q : ℂ) ^ (b - 1) * (q.factorial : ℂ)) /
            ((q : ℂ) ^ (d - 1) * (q.factorial : ℂ)) =
          (q : ℂ) ^ (b - 1) / (q : ℂ) ^ (d - 1) by field_simp [hfac],
        ← Complex.cpow_sub _ _ hq_ne, show (b - 1) - (d - 1) = b - d by ring]
  have hbd_ev := heq.isBigO.bound
  rcases hbd_ev with ⟨C, hC⟩
  have hsum_p : Summable fun q : ℕ ↦ (max C 0 * ‖Complex.Gamma d / Complex.Gamma b‖) *
      (((q : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    ((Real.summable_nat_rpow_inv (p := 3 / 2)).mpr (by norm_num)).mul_left _
  refine hsum_p.of_norm_bounded_eventually_nat ?_
  filter_upwards [hC, eventually_ge_atTop 1] with q hCq hq1
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqN : (q : ℝ) ≤ ((q * N + a : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : q ≤ q * N + a)
  rw [Real.norm_of_nonneg (by positivity)]
  have hcpow_norm : ‖(q : ℂ) ^ (b - d)‖ = (q : ℝ) ^ (b - d).re := by
    rw [show (q : ℂ) = ((q : ℝ) : ℂ) by norm_cast, Complex.norm_cpow_eq_rpow_re_of_pos hq_pos]
  have hpow_le : (q : ℝ) ^ (b - d).re ≤ (q : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hq_ge1 hdiff_re
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  have hnum : ‖(ascPochhammer ℂ q).eval b / (ascPochhammer ℂ q).eval d‖ ≤
      (max C 0 * ‖Complex.Gamma d / Complex.Gamma b‖) * (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
    calc ‖(ascPochhammer ℂ q).eval b / (ascPochhammer ℂ q).eval d‖
        ≤ C * ‖(Complex.Gamma d / Complex.Gamma b) * (q : ℂ) ^ (b - d)‖ := hCq
      _ ≤ max C 0 * ‖(Complex.Gamma d / Complex.Gamma b) * (q : ℂ) ^ (b - d)‖ :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)
      _ = max C 0 * ‖Complex.Gamma d / Complex.Gamma b‖ * (q : ℝ) ^ (b - d).re := by
          rw [norm_mul, hcpow_norm]; ring
      _ ≤ (max C 0 * ‖Complex.Gamma d / Complex.Gamma b‖) * (q : ℝ) ^ (-(1 / 2 : ℝ)) := by gcongr
  calc ‖(ascPochhammer ℂ q).eval b / (ascPochhammer ℂ q).eval d‖ / ((q * N + a : ℕ) : ℝ)
      ≤ ((max C 0 * ‖Complex.Gamma d / Complex.Gamma b‖) * (q : ℝ) ^ (-(1 / 2 : ℝ))) / (q : ℝ) :=
        div_le_div₀ (by positivity) hnum hq_pos hqN
    _ = (max C 0 * ‖Complex.Gamma d / Complex.Gamma b‖) * (((q : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
        rw [mul_div_assoc, ← Real.rpow_neg hq_pos.le,
          show (q : ℝ) ^ (-(1 / 2 : ℝ)) / (q : ℝ) = (q : ℝ) ^ (-(3 / 2 : ℝ)) by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hq_pos]; norm_num]

private lemma eq_zero_of_tsum_pow_eq_zero_disk {c : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hsum : Summable fun j : ℕ ↦ ‖c j‖ * R ^ j)
    (hzero : ∀ u : ℂ, ‖u‖ < R → ∑' j : ℕ, c j * u ^ j = 0) :
    ∀ j : ℕ, c j = 0 := by
  set M : ℝ := ∑' j : ℕ, ‖c j‖ * R ^ j
  have hM0 : 0 ≤ M := tsum_nonneg fun _ ↦ by positivity
  have hbd : ∀ j : ℕ, ‖c j‖ * R ^ j ≤ M := fun j ↦ hsum.le_tsum j (fun _ _ ↦ by positivity)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_contra hne
    have hpos : 0 < ‖c n‖ := norm_pos_iff.mpr hne
    set δ : ℝ := min (R / 2) (‖c n‖ * R ^ (n + 1) / (4 * (M + 1)))
    have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
    have hδR2 : δ ≤ R / 2 := min_le_left _ _
    have hδR : δ < R := by linarith
    have hδ_lt : 2 * M / R ^ (n + 1) * δ < ‖c n‖ := by
      have h1 : δ ≤ ‖c n‖ * R ^ (n + 1) / (4 * (M + 1)) := min_le_right _ _
      calc 2 * M / R ^ (n + 1) * δ
          ≤ 2 * M / R ^ (n + 1) * (‖c n‖ * R ^ (n + 1) / (4 * (M + 1))) := by gcongr
        _ = (M / (2 * (M + 1))) * ‖c n‖ := by field_simp [hR.ne']; ring
        _ < 1 * ‖c n‖ := by
            gcongr
            rw [div_lt_one (by linarith)]
            linarith
        _ = ‖c n‖ := one_mul _
    have hfull : Summable fun j : ℕ ↦ c j * (δ : ℂ) ^ j := by
      refine Summable.of_norm (hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_)
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ0.le]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ0.le hδR.le j) (norm_nonneg _)
    have hsplit := hfull.sum_add_tsum_nat_add (n + 1)
    have hpre : ∑ j ∈ Finset.range (n + 1), c j * (δ : ℂ) ^ j = c n * (δ : ℂ) ^ n := by
      rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun j hj ↦ by
        rw [Finset.mem_range] at hj; rw [ih j hj, zero_mul]), zero_add]
    have h0 : c n * (δ : ℂ) ^ n + ∑' k : ℕ, c (k + (n + 1)) * (δ : ℂ) ^ (k + (n + 1)) = 0 := by
      rw [← hpre, hsplit]
      exact hzero (δ : ℂ) (by rwa [Complex.norm_real, Real.norm_of_nonneg hδ0.le])
    have htail_fac : ∑' k : ℕ, c (k + (n + 1)) * (δ : ℂ) ^ (k + (n + 1)) =
        (δ : ℂ) ^ n * ∑' k : ℕ, c (k + (n + 1)) * (δ : ℂ) ^ (k + 1) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      rw [show k + (n + 1) = n + (k + 1) by omega, pow_add]; ring
    rw [htail_fac] at h0
    have hcn_eq : c n = -(∑' k : ℕ, c (k + (n + 1)) * (δ : ℂ) ^ (k + 1)) := by
      have hδn : (δ : ℂ) ^ n ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.mpr hδ0.ne')
      have h1 : (δ : ℂ) ^ n * (c n + ∑' k : ℕ, c (k + (n + 1)) * (δ : ℂ) ^ (k + 1)) = 0 := by
        linear_combination h0
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h1).resolve_left hδn)
    have hgeom : Summable fun k : ℕ ↦ (M / R ^ (n + 1) * δ) * (1 / 2 : ℝ) ^ k :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hle : ∀ k : ℕ, ‖c (k + (n + 1)) * (δ : ℂ) ^ (k + 1)‖ ≤
        (M / R ^ (n + 1) * δ) * (1 / 2 : ℝ) ^ k := fun k ↦ by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ0.le]
      have hck : ‖c (k + (n + 1))‖ ≤ M / R ^ (k + (n + 1)) :=
        (le_div_iff₀ (pow_pos hR _)).mpr (hbd (k + (n + 1)))
      have hδdiv : δ / R ≤ 1 / 2 := (div_le_iff₀ hR).mpr (by linarith)
      calc ‖c (k + (n + 1))‖ * δ ^ (k + 1)
          ≤ (M / R ^ (k + (n + 1))) * δ ^ (k + 1) := by gcongr
        _ = (M / R ^ (n + 1) * δ) * (δ / R) ^ k := by
            rw [pow_add R k (n + 1), pow_succ, div_pow]; field_simp [hR.ne']; ring
        _ ≤ (M / R ^ (n + 1) * δ) * (1 / 2 : ℝ) ^ k := by gcongr
    have hsum_k : Summable fun k : ℕ ↦ ‖c (k + (n + 1)) * (δ : ℂ) ^ (k + 1)‖ :=
      hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
    have hnorm_cn : ‖c n‖ ≤ 2 * M / R ^ (n + 1) * δ := by
      rw [hcn_eq, norm_neg]
      calc ‖∑' k : ℕ, c (k + (n + 1)) * (δ : ℂ) ^ (k + 1)‖
          ≤ ∑' k : ℕ, ‖c (k + (n + 1)) * (δ : ℂ) ^ (k + 1)‖ := norm_tsum_le_tsum_norm hsum_k
        _ ≤ ∑' k : ℕ, (M / R ^ (n + 1) * δ) * (1 / 2 : ℝ) ^ k := hsum_k.tsum_le_tsum hle hgeom
        _ = (M / R ^ (n + 1) * δ) * (1 - 1 / 2 : ℝ)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        _ = 2 * M / R ^ (n + 1) * δ := by ring
    linarith

/-- **Fixed first-entry height-one generating function** (`main.tex` lines 328–330): for any
$m \ge 2$, $1 \le a \le N$, and $\|v\| < \mathrm{genRadius}(r)$,
$$\sum_{n=0}^\infty t_{N,a}^r(m, \{1\}^n)\, v^n
  = \frac{1}{a^{m-1}(a - vr)}\,
    {}_{m+1}F_m\left(\begin{matrix} 1, \frac{a+v(1-r)}{N}, \{\frac{a}{N}\}^{m-1} \\
      \frac{a+N-vr}{N}, \{\frac{a+N}{N}\}^{m-1} \end{matrix}; 1\right).$$ -/
theorem sum_fixed_first_entry_eq_hypergeometric {N a m : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    (hm : 2 ≤ m) {r v : ℂ} (hv : ‖v‖ < genRadius r) :
    (∑' n : ℕ, interpolatedMultipleTValue N a r (m :: List.replicate n 1) * v ^ n) =
      1 / ((a : ℂ) ^ (m - 1) * ((a : ℂ) - v * r)) *
        Hypergeometric.generalized
          (fun i : Fin (m + 1) ↦
            if i.1 = 0 then (1 : ℂ)
            else if i.1 = 1 then ((a : ℂ) + v * (1 - r)) / (N : ℂ)
            else (a : ℂ) / (N : ℂ))
          (fun j : Fin m ↦
            if j.1 = 0 then ((a : ℂ) + (N : ℂ) - v * r) / (N : ℂ)
            else ((a : ℂ) + (N : ℂ)) / (N : ℂ)) 1 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha_ne : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbd := norm_mul_le_half_of_lt_genRadius hv
  set b : ℂ := ((a : ℂ) + v * (1 - r)) / (N : ℂ)
  set d : ℂ := ((a : ℂ) + (N : ℂ) - v * r) / (N : ℂ)
  set P : ℕ → ℂ := fun q ↦ (ascPochhammer ℂ q).eval b / (ascPochhammer ℂ q).eval d
  set A : ℕ → ℂ := fun j ↦
    ∑' n : ℕ, interpolatedMultipleTValue N a r ((j + 2) :: List.replicate n 1) * v ^ n
  set B : ℕ → ℂ := fun j ↦
    1 / ((a : ℂ) - v * r) * ∑' q : ℕ, P q / ((q * N + a : ℕ) : ℂ) ^ (j + 1)
  have hP_sum : Summable fun q : ℕ ↦ ‖P q‖ / ((q * N + a : ℕ) : ℝ) :=
    summable_pochhammer_ratio_div_shift ha1 haN hv
  set R : ℝ := genRadius r / 2
  have hR_pos : 0 < R := by simp only [R]; linarith [genRadius_pos r]
  have hR_lt : R < genRadius r := by simp only [R]; linarith [genRadius_pos r]
  have hR_lt_one : R < 1 := hR_lt.trans_le ((genRadius_le_one_eighth r).trans (by norm_num))
  -- Double summability of the LHS at any `u` with `‖u‖ < genRadius r`.
  have hLHS_double : ∀ u : ℂ, ‖u‖ < genRadius r →
      Summable fun x : ℕ × ℕ ↦
        ‖interpolatedMultipleTValue N a r ((x.1 + 2) :: List.replicate x.2 1) *
          u ^ x.1 * v ^ x.2‖ := fun u hu ↦ by
    have h0 := summable_genFunc₀_norm ha1 haN hu hv (w := 0)
      (by rw [norm_zero]; exact genRadius_pos r) (z := 1) (by simp)
    let ι : ℕ × ℕ → {t : ℕ × ℕ × ℕ // t.2.1 + t.2.2 ≤ t.1 ∧ 1 ≤ t.2.2 ∧ t.2.2 ≤ t.2.1} :=
      fun x ↦ ⟨(x.1 + x.2 + 2, x.2 + 1, 1), by dsimp; omega, le_rfl, by dsimp; omega⟩
    have hι : Function.Injective ι := fun x₁ x₂ h ↦ by
      have h2 : x₁.2 + 1 = x₂.2 + 1 := congrArg (fun t ↦ t.1.2.1) h
      have h1 : x₁.1 + x₁.2 + 2 = x₂.1 + x₂.2 + 2 := congrArg (fun t ↦ t.1.1) h
      exact Prod.ext (by omega) (by omega)
    refine (h0.comp_injective hι).congr fun x ↦ ?_
    simp only [Function.comp_apply, ι]
    rw [sumInterpolatedTLog₀_one ha1 haN, sumInterpolatedT₀_height_one (by omega) (by omega)]
    have hs1 : x.1 + x.2 + 2 - (x.2 + 1) + 1 = x.1 + 2 := by omega
    have hs2 : x.2 + 1 - 1 = x.2 := by omega
    have hs3 : x.1 + x.2 + 2 - (x.2 + 1) - 1 = x.1 := by omega
    rw [hs1, hs2, hs3]
    simp only [mul_one, Nat.sub_self, pow_zero]
  -- Summability of `‖A j‖ * R ^ j`.
  have hA_sum : Summable fun j : ℕ ↦ ‖A j‖ * R ^ j := by
    have hR_norm : ‖(R : ℂ)‖ < genRadius r := by
      rwa [Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
    have hprod := (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp
      (hLHS_double (R : ℂ) hR_norm)
    refine hprod.2.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ ?_
    have hfib : Summable fun n : ℕ ↦
        ‖interpolatedMultipleTValue N a r ((j + 2) :: List.replicate n 1) * v ^ n *
          (R : ℂ) ^ j‖ := (hprod.1 j).congr fun n ↦ by congr 1; ring
    have hAj : ‖A j * (R : ℂ) ^ j‖ ≤
        ∑' n : ℕ, ‖interpolatedMultipleTValue N a r ((j + 2) :: List.replicate n 1) *
          (R : ℂ) ^ j * v ^ n‖ := by
      rw [show A j * (R : ℂ) ^ j =
          ∑' n : ℕ, interpolatedMultipleTValue N a r ((j + 2) :: List.replicate n 1) * v ^ n *
            (R : ℂ) ^ j by simp only [A, tsum_mul_right]]
      exact (norm_tsum_le_tsum_norm hfib).trans_eq (tsum_congr fun n ↦ by congr 1; ring)
    simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR_pos.le] using hAj
  -- Summability of `‖B j‖ * R ^ j`.
  have hB_sum : Summable fun j : ℕ ↦ ‖B j‖ * R ^ j := by
    set S : ℝ := ‖(1 : ℂ) / ((a : ℂ) - v * r)‖ * ∑' q : ℕ, ‖P q‖ / ((q * N + a : ℕ) : ℝ)
    refine ((summable_geometric_of_lt_one hR_pos.le hR_lt_one).mul_left S).of_nonneg_of_le
      (fun _ ↦ by positivity) fun j ↦ ?_
    have hterm_le : ∀ q : ℕ, ‖P q / ((q * N + a : ℕ) : ℂ) ^ (j + 1)‖ ≤
        ‖P q‖ / ((q * N + a : ℕ) : ℝ) := fun q ↦ by
      rw [norm_div, norm_pow, Complex.norm_natCast]
      have hqa1 : (1 : ℝ) ≤ ((q * N + a : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ q * N + a)
      have hpow : ((q * N + a : ℕ) : ℝ) ≤ ((q * N + a : ℕ) : ℝ) ^ (j + 1) := by
        simpa only [pow_one] using pow_le_pow_right₀ hqa1 (by omega : 1 ≤ j + 1)
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hpow
    have hq_norm : Summable fun q : ℕ ↦ ‖P q / ((q * N + a : ℕ) : ℂ) ^ (j + 1)‖ :=
      hP_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
    have hBj : ‖B j‖ ≤ S := by
      simp only [B, S, norm_mul]
      gcongr
      exact (norm_tsum_le_tsum_norm hq_norm).trans (hq_norm.tsum_le_tsum hterm_le hP_sum)
    exact mul_le_mul_of_nonneg_right hBj (pow_nonneg hR_pos.le j)
  -- Equality of power series on `‖u‖ < R`.
  have heq_series : ∀ u : ℂ, ‖u‖ < R → ∑' j : ℕ, (A j - B j) * u ^ j = 0 := by
    intro u huR
    have hu : ‖u‖ < genRadius r := huR.trans hR_lt
    have hu8 : ‖u‖ < 1 / 8 := hu.trans_le (genRadius_le_one_eighth r)
    have hcor := corollary_3_1 ha1 haN hu hv
    -- Rewrite LHS of `corollary_3_1` as `∑' j, A j * u ^ j`.
    have hlhs_eq :
        (∑' p : {p : ℕ × ℕ // p.2 + 1 ≤ p.1 ∧ 1 ≤ p.2},
          interpolatedMultipleTValue N a r ((p.1.1 - p.1.2 + 1) :: List.replicate (p.1.2 - 1) 1) *
            u ^ (p.1.1 - p.1.2 - 1) * v ^ (p.1.2 - 1)) =
          ∑' j : ℕ, A j * u ^ j := by
      let e : {p : ℕ × ℕ // p.2 + 1 ≤ p.1 ∧ 1 ≤ p.2} ≃ ℕ × ℕ :=
        { toFun := fun p ↦ (p.1.1 - p.1.2 - 1, p.1.2 - 1)
          invFun := fun x ↦ ⟨(x.1 + x.2 + 2, x.2 + 1), by omega, by omega⟩
          left_inv := fun p ↦ by
            rcases p with ⟨⟨k, n⟩, h1, h2⟩; apply Subtype.ext; ext <;> dsimp <;> omega
          right_inv := fun x ↦ by rcases x with ⟨j, n⟩; ext <;> dsimp; omega }
      rw [← e.symm.tsum_eq]
      have hconv : (fun x : ℕ × ℕ ↦
            interpolatedMultipleTValue N a r
              (((e.symm x).1.1 - (e.symm x).1.2 + 1) :: List.replicate ((e.symm x).1.2 - 1) 1) *
              u ^ ((e.symm x).1.1 - (e.symm x).1.2 - 1) * v ^ ((e.symm x).1.2 - 1)) =
          fun x : ℕ × ℕ ↦
            interpolatedMultipleTValue N a r ((x.1 + 2) :: List.replicate x.2 1) *
              u ^ x.1 * v ^ x.2 := by
        funext ⟨j, n⟩
        simp only [e, Equiv.coe_fn_symm_mk]
        have hs1 : j + n + 2 - (n + 1) + 1 = j + 2 := by omega
        have hs2 : n + 1 - 1 = n := by omega
        have hs3 : j + n + 2 - (n + 1) - 1 = j := by omega
        rw [hs1, hs2, hs3]
      have hfib_u := ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp
        (hLHS_double u hu)).1
      rw [hconv, (hLHS_double u hu).of_norm.tsum_prod' (fun j ↦ (hfib_u j).of_norm)]
      refine tsum_congr fun j ↦ ?_
      simp only [A, ← tsum_mul_right]
      exact tsum_congr fun n ↦ by ring
    -- Rewrite RHS of `corollary_3_1` as `∑' j, B j * u ^ j`.
    have hrhs_eq :
        1 / (((a : ℂ) - u) * ((a : ℂ) - v * r)) *
          Hypergeometric.generalized
            ![((a : ℂ) - u) / (N : ℂ), b, (1 : ℂ)]
            ![((a : ℂ) + (N : ℂ) - u) / (N : ℂ), d] 1 =
          ∑' j : ℕ, B j * u ^ j := by
      rw [Hypergeometric.generalized_def, ← tsum_mul_left]
      have hterm : ∀ q : ℕ,
          1 / (((a : ℂ) - u) * ((a : ℂ) - v * r)) *
            Hypergeometric.generalizedCoeff
              ![((a : ℂ) - u) / (N : ℂ), b, (1 : ℂ)]
              ![((a : ℂ) + (N : ℂ) - u) / (N : ℂ), d] 1 q =
          1 / ((a : ℂ) - v * r) * P q * (1 / (((q * N + a : ℕ) : ℂ) - u)) := fun q ↦ by
        rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one, ascPochhammer_eval_one]
        have hx_ne : ∀ k : ℕ, ((a : ℂ) - u) / (N : ℂ) + (k : ℂ) ≠ 0 := fun k ↦ by
          simpa only [sub_eq_add_neg] using
            div_add_nat_ne_zero ha1 haN (β := -u) (by rw [norm_neg]; linarith) k
        have hshift : ((a : ℂ) + (N : ℂ) - u) / (N : ℂ) = ((a : ℂ) - u) / (N : ℂ) + 1 := by
          field_simp [hN]; ring
        have hpoch := ascPochhammer_eval_div_add_one hx_ne q
        rw [hshift]
        have hau_ne : (a : ℂ) - u ≠ 0 := by
          simpa using add_mul_sub_ne_zero (N := N) ha1 (by linarith : ‖u‖ < 1 / 2) 0
        have hqau_ne : ((q * N + a : ℕ) : ℂ) - u ≠ 0 := by
          have h := add_mul_sub_ne_zero (N := N) ha1 (by linarith : ‖u‖ < 1 / 2) q
          convert h using 1; push_cast; ring
        have hxq : ((a : ℂ) - u) / (N : ℂ) + (q : ℂ) = (((q * N + a : ℕ) : ℂ) - u) / (N : ℂ) := by
          push_cast; field_simp [hN]; ring
        have hfac_ne : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.factorial_ne_zero
        have hp_simp : (ascPochhammer ℂ q).eval (((a : ℂ) - u) / (N : ℂ)) /
            (ascPochhammer ℂ q).eval (((a : ℂ) - u) / (N : ℂ) + 1) =
            ((a : ℂ) - u) / (((q * N + a : ℕ) : ℂ) - u) := by
          rw [hpoch, hxq]; field_simp [hN, hqau_ne]
        calc 1 / (((a : ℂ) - u) * ((a : ℂ) - v * r)) *
              ((ascPochhammer ℂ q).eval (((a : ℂ) - u) / (N : ℂ)) *
                (ascPochhammer ℂ q).eval b * (q.factorial : ℂ) /
                ((q.factorial : ℂ) *
                  ((ascPochhammer ℂ q).eval (((a : ℂ) - u) / (N : ℂ) + 1) *
                    (ascPochhammer ℂ q).eval d)))
            = 1 / (((a : ℂ) - u) * ((a : ℂ) - v * r)) *
                (((ascPochhammer ℂ q).eval (((a : ℂ) - u) / (N : ℂ)) /
                  (ascPochhammer ℂ q).eval (((a : ℂ) - u) / (N : ℂ) + 1)) * P q) := by
                simp only [P]; field_simp [hfac_ne]
          _ = 1 / (((a : ℂ) - u) * ((a : ℂ) - v * r)) *
                ((((a : ℂ) - u) / (((q * N + a : ℕ) : ℂ) - u)) * P q) := by rw [hp_simp]
          _ = 1 / ((a : ℂ) - v * r) * P q * (1 / (((q * N + a : ℕ) : ℂ) - u)) := by
                field_simp [hau_ne, hqau_ne]
      simp_rw [hterm]
      let G : ℕ → ℕ → ℂ := fun q j ↦ P q * (u ^ j / ((q * N + a : ℕ) : ℂ) ^ (j + 1))
      have hG_row : ∀ q : ℕ, P q * (1 / (((q * N + a : ℕ) : ℂ) - u)) = ∑' j : ℕ, G q j := by
        intro q
        set Mq : ℂ := ((q * N + a : ℕ) : ℂ)
        have hMq_pos : (0 : ℝ) < ((q * N + a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hMq_ne : Mq ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hrat : ‖u / Mq‖ < 1 := by
          rw [norm_div, Complex.norm_natCast]
          have h1 : (1 : ℝ) ≤ ((q * N + a : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ q * N + a)
          exact (div_lt_one hMq_pos).mpr (by linarith)
        have hgeom := (hasSum_geometric_of_norm_lt_one hrat).mul_left (P q / Mq)
        have hfun : (fun j : ℕ ↦ P q / Mq * (u / Mq) ^ j) = G q := by
          funext j; simp only [G, Mq, div_pow, pow_succ']; ring
        rw [hfun] at hgeom
        rw [hgeom.tsum_eq]
        have hMqu : Mq - u ≠ 0 := by
          have h := add_mul_sub_ne_zero (N := N) ha1 (by linarith : ‖u‖ < 1 / 2) q
          convert h using 1; simp only [Mq]; push_cast; ring
        rw [show (1 : ℂ) - u / Mq = (Mq - u) / Mq by field_simp [hMq_ne], inv_div]
        field_simp [hMq_ne, hMqu]
      have hG_dbl : Summable (Function.uncurry G) := by
        have hmaj : Summable fun x : ℕ × ℕ ↦ (‖P x.1‖ / ((x.1 * N + a : ℕ) : ℝ)) * ‖u‖ ^ x.2 :=
          summable_mul_of_summable_norm
            (hP_sum.congr fun _ ↦ (Real.norm_of_nonneg (by positivity)).symm)
            ((summable_geometric_of_lt_one (norm_nonneg u) (by linarith)).congr
              fun _ ↦ (Real.norm_of_nonneg (by positivity)).symm)
        refine Summable.of_norm (hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨q, j⟩ ↦ ?_)
        simp only [Function.uncurry, G, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
        have hqa1 : (1 : ℝ) ≤ ((q * N + a : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ q * N + a)
        have hpow : ((q * N + a : ℕ) : ℝ) ≤ ((q * N + a : ℕ) : ℝ) ^ (j + 1) := by
          simpa only [pow_one] using pow_le_pow_right₀ hqa1 (by omega : 1 ≤ j + 1)
        calc ‖P q‖ * (‖u‖ ^ j / ((q * N + a : ℕ) : ℝ) ^ (j + 1))
            ≤ ‖P q‖ * (‖u‖ ^ j / ((q * N + a : ℕ) : ℝ)) := by gcongr
          _ = ‖P q‖ / ((q * N + a : ℕ) : ℝ) * ‖u‖ ^ j := by ring
      have hmul_assoc : ∀ q : ℕ,
          1 / ((a : ℂ) - v * r) * P q * (1 / (((q * N + a : ℕ) : ℂ) - u)) =
            1 / ((a : ℂ) - v * r) * (P q * (1 / (((q * N + a : ℕ) : ℂ) - u))) := fun _ ↦ by ring
      simp_rw [hmul_assoc, tsum_mul_left, hG_row]
      rw [← hG_dbl.tsum_comm, ← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      simp only [B, G]
      rw [mul_assoc, ← tsum_mul_right]
      congr 1; exact tsum_congr fun q ↦ by ring
    have hAB_eq : (∑' j : ℕ, A j * u ^ j) = ∑' j : ℕ, B j * u ^ j := by
      rw [← hlhs_eq, ← hrhs_eq]; exact hcor
    have hAu : Summable fun j : ℕ ↦ A j * u ^ j :=
      Summable.of_norm (hA_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ by
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) huR.le j) (norm_nonneg _))
    have hBu : Summable fun j : ℕ ↦ B j * u ^ j :=
      Summable.of_norm (hB_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ by
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) huR.le j) (norm_nonneg _))
    have hsub := hAu.tsum_sub hBu
    rw [hAB_eq, sub_self] at hsub
    simpa only [sub_mul] using hsub
  have hAB_sum : Summable fun j : ℕ ↦ ‖A j - B j‖ * R ^ j :=
    (hA_sum.add hB_sum).of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ by
      calc ‖A j - B j‖ * R ^ j ≤ (‖A j‖ + ‖B j‖) * R ^ j := by gcongr; exact norm_sub_le _ _
        _ = ‖A j‖ * R ^ j + ‖B j‖ * R ^ j := add_mul _ _ _
  have hcoeff_eq := eq_zero_of_tsum_pow_eq_zero_disk hR_pos hAB_sum heq_series (m - 2)
  have hAm2 : A (m - 2) = B (m - 2) := sub_eq_zero.mp hcoeff_eq
  have hm2 : m - 2 + 2 = m := by omega
  have hm1 : m - 2 + 1 = m - 1 := by omega
  simp only [A, B, hm2, hm1] at hAm2
  rw [hAm2, Hypergeometric.generalized_def, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun q ↦ ?_
  -- Match each `q`-th term of the `${}_{m+1}F_m` series.
  rw [Hypergeometric.generalizedCoeff_def, one_pow, mul_one]
  set x₀ : ℂ := (a : ℂ) / (N : ℂ)
  have hx₀_ne : ∀ k : ℕ, x₀ + (k : ℂ) ≠ 0 := fun k ↦ by
    simpa only [x₀, add_zero] using div_add_nat_ne_zero ha1 haN (β := 0) (by norm_num) k
  have hx₀_shift : ((a : ℂ) + (N : ℂ)) / (N : ℂ) = x₀ + 1 := by
    simp only [x₀]; field_simp [hN]
  have hupper :
      (∏ i : Fin (m + 1), (ascPochhammer ℂ q).eval
        (if i.1 = 0 then (1 : ℂ) else if i.1 = 1 then b else x₀)) =
      (q.factorial : ℂ) * (ascPochhammer ℂ q).eval b * ((ascPochhammer ℂ q).eval x₀) ^ (m - 1) := by
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, ascPochhammer_eval_one, Fin.val_succ, Nat.succ_ne_zero]
    have hsucc : ∀ k : ℕ, (∏ i : Fin (k + 1), (ascPochhammer ℂ q).eval
        (if i.1 + 1 = 1 then b else x₀)) =
        (ascPochhammer ℂ q).eval b * ((ascPochhammer ℂ q).eval x₀) ^ k := fun k ↦ by
      rw [Fin.prod_univ_succ]
      simp only [Fin.val_zero, zero_add, ↓reduceIte, Fin.val_succ]
      have hconst : (∏ i : Fin k, (ascPochhammer ℂ q).eval
          (if i.1 + 1 + 1 = 1 then b else x₀)) =
          ∏ _i : Fin k, (ascPochhammer ℂ q).eval x₀ := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp
      rw [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hm_eq : m = (m - 1) + 1 := by omega
    rw [show (∏ i : Fin m, (ascPochhammer ℂ q).eval (if i.1 + 1 = 1 then b else x₀)) =
        (ascPochhammer ℂ q).eval b * ((ascPochhammer ℂ q).eval x₀) ^ (m - 1) by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, hm_eq⟩
      simpa only [Nat.add_sub_cancel] using hsucc k]
    ring
  have hlower :
      (∏ j : Fin m, (ascPochhammer ℂ q).eval
        (if j.1 = 0 then d else ((a : ℂ) + (N : ℂ)) / (N : ℂ))) =
      (ascPochhammer ℂ q).eval d * ((ascPochhammer ℂ q).eval (x₀ + 1)) ^ (m - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, Nat.add_sub_cancel]
    have hconst : (∏ i : Fin k, (ascPochhammer ℂ q).eval (((a : ℂ) + (N : ℂ)) / (N : ℂ))) =
        ((ascPochhammer ℂ q).eval (x₀ + 1)) ^ k := by
      rw [hx₀_shift, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hconst]
  rw [hupper, hlower]
  have hfac_ne : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.factorial_ne_zero
  have hpoch_x₀ : (ascPochhammer ℂ q).eval x₀ / (ascPochhammer ℂ q).eval (x₀ + 1) =
      (a : ℂ) / ((q * N + a : ℕ) : ℂ) := by
    rw [ascPochhammer_eval_div_add_one hx₀_ne q]
    have hxq : x₀ + (q : ℂ) = ((q * N + a : ℕ) : ℂ) / (N : ℂ) := by
      simp only [x₀]; push_cast; field_simp [hN]; ring
    rw [hxq]; simp only [x₀]
    field_simp [hN, Nat.cast_ne_zero.mpr (by omega : q * N + a ≠ 0)]
  have hx1_ne : (ascPochhammer ℂ q).eval (x₀ + 1) ≠ 0 := by
    refine ascPochhammer_eval_ne_zero_ha (fun k ↦ ?_) q
    have hk := hx₀_ne (k + 1); push_cast at hk; convert hk using 1; ring
  have hd_eq : d = ((a : ℂ) - v * r) / (N : ℂ) + 1 := by simp only [d]; field_simp [hN]; ring
  have hd_ne : (ascPochhammer ℂ q).eval d ≠ 0 :=
    ascPochhammer_eval_ne_zero_ha (fun k ↦ by
      rw [hd_eq]; exact div_add_one_add_ne_zero ha1 haN hbd.1 k) q
  have hratio_pow : ((ascPochhammer ℂ q).eval x₀) ^ (m - 1) /
      ((ascPochhammer ℂ q).eval (x₀ + 1)) ^ (m - 1) =
      (a : ℂ) ^ (m - 1) / ((q * N + a : ℕ) : ℂ) ^ (m - 1) := by
    rw [← div_pow, hpoch_x₀, div_pow]
  have havr_ne : (a : ℂ) - v * r ≠ 0 := by
    simpa using add_mul_sub_ne_zero (N := N) ha1 hbd.1 0
  have hqa_ne : ((q * N + a : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc 1 / ((a : ℂ) - v * r) * (P q / ((q * N + a : ℕ) : ℂ) ^ (m - 1))
      = 1 / ((a : ℂ) ^ (m - 1) * ((a : ℂ) - v * r)) *
          (P q * ((a : ℂ) ^ (m - 1) / ((q * N + a : ℕ) : ℂ) ^ (m - 1))) := by
          field_simp [ha_ne, havr_ne, hqa_ne]
    _ = 1 / ((a : ℂ) ^ (m - 1) * ((a : ℂ) - v * r)) *
          (P q * (((ascPochhammer ℂ q).eval x₀) ^ (m - 1) /
            ((ascPochhammer ℂ q).eval (x₀ + 1)) ^ (m - 1))) := by rw [hratio_pow]
    _ = 1 / ((a : ℂ) ^ (m - 1) * ((a : ℂ) - v * r)) *
          ((q.factorial : ℂ) * (ascPochhammer ℂ q).eval b *
              ((ascPochhammer ℂ q).eval x₀) ^ (m - 1) /
            ((q.factorial : ℂ) *
              ((ascPochhammer ℂ q).eval d * ((ascPochhammer ℂ q).eval (x₀ + 1)) ^ (m - 1)))) := by
          simp only [P]; field_simp [hfac_ne, hd_ne, hx1_ne]

/-! ### 3. Maximal-Height Four-Gamma Reduction and Corollary 3.2 -/

/-- **Intermediate four-Gamma evaluation** (`main.tex` lines 340–341): applying PBM 7.4.4.28 to
the $v = 0$ specialization of Theorem 2.1 expresses the ${}_3F_2(1)$ series in terms of a
four-Gamma ratio. -/
theorem maximal_height_hypergeometric_eq_gamma_ratio {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    {r u w α₁ α₂ β₁ β₂ : ℂ}
    (hu : ‖u‖ < genRadius r) (hw : ‖w‖ < genRadius r) (hw0 : w ≠ 0)
    (hα_sum : α₁ + α₂ = u) (hα_prod : α₁ * α₂ = -r * w ^ 2)
    (hβ_sum : β₁ + β₂ = -u) (hβ_prod : β₁ * β₂ = (1 - r) * w ^ 2) :
    1 / (((a : ℂ) - α₁) * ((a : ℂ) - α₂)) *
      Hypergeometric.generalized
        ![((a : ℂ) + β₁) / (N : ℂ), ((a : ℂ) + β₂) / (N : ℂ), (1 : ℂ)]
        ![((a : ℂ) - α₁) / (N : ℂ) + 1, ((a : ℂ) - α₂) / (N : ℂ) + 1] 1 =
      (-1) / w ^ 2 + (1 / w ^ 2) *
        (Complex.Gamma (((a : ℂ) - α₁) / (N : ℂ)) * Complex.Gamma (((a : ℂ) - α₂) / (N : ℂ)) /
          (Complex.Gamma (((a : ℂ) + β₁) / (N : ℂ)) *
            Complex.Gamma (((a : ℂ) + β₂) / (N : ℂ)))) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hv0 : ‖(0 : ℂ)‖ < genRadius r := by rw [norm_zero]; exact genRadius_pos r
  have hα := norm_alpha_lt_half (α₁ := α₁) (α₂ := α₂) hu hv0 hw
    (by linear_combination hα_sum) (by linear_combination hα_prod)
  have hβ := norm_beta_lt_half (β₁ := β₁) (β₂ := β₂) hu hv0 hw
    (by linear_combination hβ_sum) (by linear_combination hβ_prod)
  set A : ℂ := ((a : ℂ) + β₁) / (N : ℂ)
  set B : ℂ := ((a : ℂ) + β₂) / (N : ℂ)
  set C : ℂ := ((a : ℂ) - α₁) / (N : ℂ) + 1
  have hD : 1 + A + B - C = ((a : ℂ) - α₂) / (N : ℂ) := by
    simp only [A, B, C]
    field_simp [hN]
    linear_combination hβ_sum + hα_sum
  have h2D : 2 + A + B - C = ((a : ℂ) - α₂) / (N : ℂ) + 1 := by linear_combination hD
  have hC1 : ∀ k : ℕ, C - 1 + (k : ℂ) ≠ 0 := fun k ↦ by
    have h := div_add_nat_ne_zero ha1 haN (β := -α₁) (by rw [norm_neg]; exact hα.1) k
    simpa only [C, add_sub_cancel_right, ← sub_eq_add_neg] using h
  have hD_ne : ∀ k : ℕ, 1 + A + B - C + (k : ℂ) ≠ 0 := fun k ↦ by
    rw [hD]
    have h := div_add_nat_ne_zero ha1 haN (β := -α₂) (by rw [norm_neg]; exact hα.2) k
    simpa only [← sub_eq_add_neg] using h
  have hA_ne : ∀ k : ℕ, A + (k : ℂ) ≠ 0 := div_add_nat_ne_zero ha1 haN hβ.1
  have hB_ne : ∀ k : ℕ, B + (k : ℂ) ≠ 0 := div_add_nat_ne_zero ha1 haN hβ.2
  have hprod_ab : (α₁ + β₁) * (α₁ + β₂) = w ^ 2 := by
    linear_combination α₁ * hβ_sum + hβ_prod + α₁ * hα_sum - hα_prod
  have hAC_eq : 1 + A - C = (α₁ + β₁) / (N : ℂ) := by simp only [A, C]; field_simp [hN]; ring
  have hBC_eq : 1 + B - C = (α₁ + β₂) / (N : ℂ) := by simp only [B, C]; field_simp [hN]; ring
  have hprod_ne : (α₁ + β₁) * (α₁ + β₂) ≠ 0 := by rw [hprod_ab]; exact pow_ne_zero 2 hw0
  have hAC_ne : 1 + A - C ≠ 0 := by
    rw [hAC_eq]; exact div_ne_zero (left_ne_zero_of_mul hprod_ne) hN
  have hBC_ne : 1 + B - C ≠ 0 := by
    rw [hBC_eq]; exact div_ne_zero (right_ne_zero_of_mul hprod_ne) hN
  have hpbm := hypergeometric_3F2_one_pbm_7_4_4_28 hC1 hD_ne hA_ne hB_ne hAC_ne hBC_ne
  rw [h2D] at hpbm
  rw [show ![(a + β₁) / (N : ℂ), (a + β₂) / (N : ℂ), (1 : ℂ)] = ![A, B, (1 : ℂ)] from rfl,
    show ![(a - α₁) / (N : ℂ) + 1, (a - α₂) / (N : ℂ) + 1] = ![C, ((a : ℂ) - α₂) / (N : ℂ) + 1]
      from rfl, hpbm, hD, hAC_eq, hBC_eq]
  have hC0 : ((a : ℂ) - α₁) / (N : ℂ) ≠ 0 := by simpa [C] using hC1 0
  have hGC : Complex.Gamma C =
      ((a : ℂ) - α₁) / (N : ℂ) * Complex.Gamma (((a : ℂ) - α₁) / (N : ℂ)) :=
    Complex.Gamma_add_one _ hC0
  have h1C : 1 - C = -(((a : ℂ) - α₁) / (N : ℂ)) := by simp only [C]; ring
  have hden1 : (a : ℂ) - α₁ ≠ 0 := by simpa using add_mul_sub_ne_zero (N := N) ha1 hα.1 0
  have hden2 : (a : ℂ) - α₂ ≠ 0 := by simpa using add_mul_sub_ne_zero (N := N) ha1 hα.2 0
  have hGA : Complex.Gamma A ≠ 0 :=
    Complex.Gamma_ne_zero fun k hk ↦ hA_ne k (by linear_combination hk)
  have hGB : Complex.Gamma B ≠ 0 :=
    Complex.Gamma_ne_zero fun k hk ↦ hB_ne k (by linear_combination hk)
  rw [hGC, h1C]
  have hprod_div : ((α₁ + β₁) / (N : ℂ)) * ((α₁ + β₂) / (N : ℂ)) = w ^ 2 / (N : ℂ) ^ 2 := by
    rw [div_mul_div_comm, hprod_ab, ← sq]
  rw [hprod_div]
  field_simp [hN, hw0, hden1, hden2, hGA, hGB]

/-- **Corollary 3.2** (`main.tex` Eq. (3.2), lines 345–351): generating function for sums of
interpolated multiple $t$-values of level $N$ with maximal height $s = n$. -/
theorem corollary_3_2 {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {r u w α₁ α₂ γ₁ γ₂ : ℂ}
    (hu : ‖u‖ < genRadius r) (hw : ‖w‖ < genRadius r)
    (hα_sum : α₁ + α₂ = u) (hα_prod : α₁ * α₂ = -r * w ^ 2)
    (hγ_sum : γ₁ + γ₂ = u) (hγ_prod : γ₁ * γ₂ = (1 - r) * w ^ 2) :
    1 + ∑' p : {p : ℕ × ℕ // 2 * p.2 ≤ p.1 ∧ 1 ≤ p.2},
        sumInterpolatedT₀ N a r p.1.1 p.1.2 p.1.2 * u ^ (p.1.1 - 2 * p.1.2) * w ^ (2 * p.1.2) =
      Complex.exp (∑' m : ℕ,
        (multipleTValue N a [m + 2] : ℂ) / ((m + 2 : ℕ) : ℂ) *
          (α₁ ^ (m + 2) + α₂ ^ (m + 2) - γ₁ ^ (m + 2) - γ₂ ^ (m + 2))) := by
  by_cases hw0 : w = 0
  · subst hw0
    have hlhs : (∑' p : {p : ℕ × ℕ // 2 * p.2 ≤ p.1 ∧ 1 ≤ p.2},
        sumInterpolatedT₀ N a r p.1.1 p.1.2 p.1.2 * u ^ (p.1.1 - 2 * p.1.2) *
          (0 : ℂ) ^ (2 * p.1.2)) = 0 := by
      have h0 : ∀ p : {p : ℕ × ℕ // 2 * p.2 ≤ p.1 ∧ 1 ≤ p.2},
          sumInterpolatedT₀ N a r p.1.1 p.1.2 p.1.2 * u ^ (p.1.1 - 2 * p.1.2) *
            (0 : ℂ) ^ (2 * p.1.2) = 0 := fun p ↦ by
        rw [zero_pow (by have := p.2.2; omega), mul_zero]
      simp [h0]
    have hα0 : α₁ * α₂ = 0 := by simpa using hα_prod
    have hγ0 : γ₁ * γ₂ = 0 := by simpa using hγ_prod
    have hrhs_term : ∀ m : ℕ, α₁ ^ (m + 2) + α₂ ^ (m + 2) - γ₁ ^ (m + 2) - γ₂ ^ (m + 2) = 0 := by
      intro m
      rcases mul_eq_zero.mp hα0 with h1 | h2 <;> rcases mul_eq_zero.mp hγ0 with g1 | g2
      · rw [h1, zero_add] at hα_sum; rw [g1, zero_add] at hγ_sum
        rw [h1, g1, zero_pow (by omega), hα_sum, hγ_sum]; ring
      · rw [h1, zero_add] at hα_sum; rw [g2, add_zero] at hγ_sum
        rw [h1, g2, zero_pow (by omega), hα_sum, hγ_sum]; ring
      · rw [h2, add_zero] at hα_sum; rw [g1, zero_add] at hγ_sum
        rw [h2, g1, zero_pow (by omega), hα_sum, hγ_sum]; ring
      · rw [h2, add_zero] at hα_sum; rw [g2, add_zero] at hγ_sum
        rw [h2, g2, zero_pow (by omega), hα_sum, hγ_sum]; ring
    simp [hlhs, hrhs_term]
  · have hv0 : ‖(0 : ℂ)‖ < genRadius r := by rw [norm_zero]; exact genRadius_pos r
    have h21 := theorem_2_1 ha1 haN hu hv0 hw (α₁ := α₁) (α₂ := α₂) (β₁ := -γ₁) (β₂ := -γ₂)
      (by linear_combination hα_sum) (by linear_combination hα_prod)
      (by linear_combination -hγ_sum) (by linear_combination hγ_prod)
    have hgam := maximal_height_hypergeometric_eq_gamma_ratio ha1 haN hu hw hw0
      (α₁ := α₁) (α₂ := α₂) (β₁ := -γ₁) (β₂ := -γ₂)
      hα_sum hα_prod (by linear_combination -hγ_sum) (by linear_combination hγ_prod)
    rw [hgam] at h21
    have hlhs_bij :
        (∑' p : {p : ℕ × ℕ // 2 * p.2 ≤ p.1 ∧ 1 ≤ p.2},
          sumInterpolatedT₀ N a r p.1.1 p.1.2 p.1.2 *
            u ^ (p.1.1 - 2 * p.1.2) * w ^ (2 * p.1.2 - 2)) =
        ∑' t : {t : ℕ × ℕ × ℕ // t.2.1 + t.2.2 ≤ t.1 ∧ 1 ≤ t.2.2 ∧ t.2.2 ≤ t.2.1},
          sumInterpolatedT₀ N a r t.1.1 t.1.2.1 t.1.2.2 *
            u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * (0 : ℂ) ^ (t.1.2.1 - t.1.2.2) *
            w ^ (2 * t.1.2.2 - 2) := by
      symm
      refine tsum_eq_tsum_of_ne_zero_bij
        (fun p ↦ ⟨(p.1.1.1, p.1.1.2, p.1.1.2), by dsimp; have := p.1.2.1; omega,
          p.1.2.2, le_rfl⟩)
        ?_ ?_ ?_
      · intro p₁ p₂ h
        have h1 := congrArg (fun x ↦ x.1.1) h
        have h2 := congrArg (fun x ↦ x.1.2.1) h
        exact Subtype.ext (Subtype.ext (Prod.ext h1 h2))
      · intro t ht
        rw [Function.mem_support] at ht
        have hns : t.1.2.1 = t.1.2.2 := by
          by_contra hne
          have hpos : t.1.2.1 - t.1.2.2 ≠ 0 := by have := t.2.2.2; omega
          exact ht (by rw [zero_pow hpos, mul_zero, zero_mul])
        refine ⟨⟨⟨(t.1.1, t.1.2.2), by have := t.2.1; omega, t.2.2.1⟩, ?_⟩, ?_⟩
        · rw [Function.mem_support]; intro h0; apply ht
          rw [hns, Nat.sub_self, pow_zero, mul_one,
            show t.1.1 - t.1.2.2 - t.1.2.2 = t.1.1 - 2 * t.1.2.2 by omega]
          exact h0
        · apply Subtype.ext
          rcases t with ⟨⟨k, n, s⟩, h⟩
          dsimp only at hns ⊢; rw [hns]
      · intro p
        dsimp only
        rw [Nat.sub_self, pow_zero, mul_one,
          show p.1.1.1 - p.1.1.2 - p.1.1.2 = p.1.1.1 - 2 * p.1.1.2 by omega]
    rw [← hlhs_bij] at h21
    have hmul := congrArg (fun z : ℂ ↦ 1 + w ^ 2 * z) h21
    have hlhs_w : w ^ 2 * (∑' p : {p : ℕ × ℕ // 2 * p.2 ≤ p.1 ∧ 1 ≤ p.2},
          sumInterpolatedT₀ N a r p.1.1 p.1.2 p.1.2 *
            u ^ (p.1.1 - 2 * p.1.2) * w ^ (2 * p.1.2 - 2)) =
        ∑' p : {p : ℕ × ℕ // 2 * p.2 ≤ p.1 ∧ 1 ≤ p.2},
          sumInterpolatedT₀ N a r p.1.1 p.1.2 p.1.2 *
            u ^ (p.1.1 - 2 * p.1.2) * w ^ (2 * p.1.2) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun p ↦ ?_
      have hw_pow : w ^ 2 * w ^ (2 * p.1.2 - 2) = w ^ (2 * p.1.2) := by
        rw [← pow_add, show 2 + (2 * p.1.2 - 2) = 2 * p.1.2 by have := p.2.2; omega]
      linear_combination sumInterpolatedT₀ N a r p.1.1 p.1.2 p.1.2 * u ^ (p.1.1 - 2 * p.1.2) *
        hw_pow
    have hrhs_w : 1 + w ^ 2 * ((-1) / w ^ 2 + (1 / w ^ 2) *
          (Complex.Gamma (((a : ℂ) - α₁) / (N : ℂ)) * Complex.Gamma (((a : ℂ) - α₂) / (N : ℂ)) /
            (Complex.Gamma (((a : ℂ) + -γ₁) / (N : ℂ)) *
              Complex.Gamma (((a : ℂ) + -γ₂) / (N : ℂ))))) =
        (Complex.Gamma (((a : ℂ) - α₁) / (N : ℂ)) * Complex.Gamma (((a : ℂ) - α₂) / (N : ℂ))) /
          (Complex.Gamma (((a : ℂ) - γ₁) / (N : ℂ)) *
            Complex.Gamma (((a : ℂ) - γ₂) / (N : ℂ))) := by
      simp only [← sub_eq_add_neg]
      field_simp [hw0]
      ring
    rw [hlhs_w, hrhs_w] at hmul
    have hα := norm_alpha_lt_half (α₁ := α₁) (α₂ := α₂) hu hv0 hw
      (by linear_combination hα_sum) (by linear_combination hα_prod)
    have hγ := norm_gamma_lt_half hu hw hγ_sum hγ_prod
    have ha1_real : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    rw [hmul, gamma_ratio_eq_exp_tsum_multipleTValue ha1 haN (by linarith) (by linarith)
      (by linarith) (by linarith) (hα_sum.trans hγ_sum.symm)]

/-! ### 4. All-Twos Generating Function -/

/-- **All-twos generating function** (`main.tex` lines 353–356): setting $u = 0$ in Corollary 3.2
gives the generating function for $t_{N,a}^r(\{2\}^{n+1})$. -/
theorem all_twos_generating_function {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {r w : ℂ}
    (hw : ‖w‖ < (genRadius r) ^ 2) :
    1 + ∑' n : ℕ, interpolatedMultipleTValue N a r (List.replicate (n + 1) 2) * w ^ (n + 1) =
      Complex.exp (∑' n : ℕ,
        (r ^ (n + 1) - (r - 1) ^ (n + 1)) * (multipleTValue N a [2 * (n + 1)] : ℂ) /
          ((n + 1 : ℕ) : ℂ) * w ^ (n + 1)) := by
  obtain ⟨w₀, w₀', hw₀_sum, hw₀_prod⟩ := exists_vieta_roots 0 (-w)
  have hw₀_sq : w₀ ^ 2 = w := by linear_combination w₀ * hw₀_sum - hw₀_prod
  have hw₀_norm : ‖w₀‖ < genRadius r := by
    have hsq : ‖w₀‖ ^ 2 < (genRadius r) ^ 2 := by rwa [← norm_pow, hw₀_sq]
    nlinarith [norm_nonneg w₀, genRadius_pos r]
  obtain ⟨α₁, α₂, hα_sum, hα_prod⟩ := exists_vieta_roots 0 (-r * w₀ ^ 2)
  obtain ⟨γ₁, γ₂, hγ_sum, hγ_prod⟩ := exists_vieta_roots 0 ((1 - r) * w₀ ^ 2)
  have hα₂ : α₂ = -α₁ := by linear_combination hα_sum
  have hα₁_sq : α₁ ^ 2 = r * w := by rw [← hw₀_sq]; linear_combination α₁ * hα_sum - hα_prod
  have hγ₂ : γ₂ = -γ₁ := by linear_combination hγ_sum
  have hγ₁_sq : γ₁ ^ 2 = (r - 1) * w := by rw [← hw₀_sq]; linear_combination γ₁ * hγ_sum - hγ_prod
  have hcor := corollary_3_2 ha1 haN (u := 0) (by rw [norm_zero]; exact genRadius_pos r)
    hw₀_norm hα_sum hα_prod hγ_sum hγ_prod
  have hlhs_eq :
      (∑' n : ℕ, interpolatedMultipleTValue N a r (List.replicate (n + 1) 2) * w ^ (n + 1)) =
      ∑' p : {p : ℕ × ℕ // 2 * p.2 ≤ p.1 ∧ 1 ≤ p.2},
        sumInterpolatedT₀ N a r p.1.1 p.1.2 p.1.2 * (0 : ℂ) ^ (p.1.1 - 2 * p.1.2) *
          w₀ ^ (2 * p.1.2) := by
    symm
    refine tsum_eq_tsum_of_ne_zero_bij
      (fun n ↦ ⟨(2 * (n.1 + 1), n.1 + 1), le_rfl, Nat.succ_pos n.1⟩) ?_ ?_ ?_
    · intro n₁ n₂ h
      have h2 := congrArg (fun x ↦ x.1.2) h
      exact Subtype.ext (by dsimp at h2; omega)
    · intro p hp
      rw [Function.mem_support] at hp
      have hk : p.1.1 = 2 * p.1.2 := by
        by_contra hne
        have hpos : p.1.1 - 2 * p.1.2 ≠ 0 := by have := p.2.1; omega
        exact hp (by rw [zero_pow hpos, mul_zero, zero_mul])
      refine ⟨⟨p.1.2 - 1, ?_⟩, ?_⟩
      · rw [Function.mem_support]; intro h0; apply hp
        have hsub : p.1.2 - 1 + 1 = p.1.2 := by have := p.2.2; omega
        rw [hsub] at h0
        rw [hk, Nat.sub_self, pow_zero, mul_one, sumInterpolatedT₀_all_twos p.2.2,
          pow_mul, hw₀_sq]
        exact h0
      · apply Subtype.ext
        rcases p with ⟨⟨k, n⟩, h1, h2⟩
        dsimp only at hk h2 ⊢
        ext <;> dsimp <;> omega
    · intro n
      dsimp only
      rw [Nat.sub_self, pow_zero, mul_one, sumInterpolatedT₀_all_twos (Nat.succ_pos n.1),
        pow_mul, hw₀_sq]
  have hrhs_eq :
      (∑' n : ℕ, (r ^ (n + 1) - (r - 1) ^ (n + 1)) * (multipleTValue N a [2 * (n + 1)] : ℂ) /
          ((n + 1 : ℕ) : ℂ) * w ^ (n + 1)) =
      ∑' m : ℕ, (multipleTValue N a [m + 2] : ℂ) / ((m + 2 : ℕ) : ℂ) *
        (α₁ ^ (m + 2) + α₂ ^ (m + 2) - γ₁ ^ (m + 2) - γ₂ ^ (m + 2)) := by
    symm
    refine tsum_eq_tsum_of_ne_zero_bij (fun n ↦ 2 * n.1) ?_ ?_ ?_
    · intro n₁ n₂ h; exact Subtype.ext (by dsimp at h; omega)
    · intro m hm
      rw [Function.mem_support] at hm
      have heven : Even m := by
        by_contra hodd
        rw [Nat.not_even_iff_odd] at hodd
        rcases hodd with ⟨k, rfl⟩
        apply hm
        have hodd2 : Odd (2 * k + 1 + 2) := ⟨k + 1, by omega⟩
        rw [hα₂, hγ₂, hodd2.neg_pow, hodd2.neg_pow]
        ring
      rcases heven with ⟨n, rfl⟩
      refine ⟨⟨n, ?_⟩, by dsimp; omega⟩
      rw [Function.mem_support]; intro h0; apply hm
      have hterm_eq :
          (multipleTValue N a [n + n + 2] : ℂ) / ((n + n + 2 : ℕ) : ℂ) *
            (α₁ ^ (n + n + 2) + α₂ ^ (n + n + 2) - γ₁ ^ (n + n + 2) - γ₂ ^ (n + n + 2)) =
          (r ^ (n + 1) - (r - 1) ^ (n + 1)) * (multipleTValue N a [2 * (n + 1)] : ℂ) /
            ((n + 1 : ℕ) : ℂ) * w ^ (n + 1) := by
        rw [show n + n + 2 = 2 * (n + 1) by omega, hα₂, hγ₂,
          (even_two_mul (n + 1)).neg_pow, (even_two_mul (n + 1)).neg_pow,
          pow_mul, pow_mul, hα₁_sq, hγ₁_sq, mul_pow, mul_pow]
        have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        rw [show ((2 * (n + 1) : ℕ) : ℂ) = 2 * ((n + 1 : ℕ) : ℂ) by push_cast; ring]
        field_simp [hn1]; ring
      rw [hterm_eq]; exact h0
    · intro n
      rw [show 2 * n.1 + 2 = 2 * (n.1 + 1) by omega, hα₂, hγ₂,
        (even_two_mul (n.1 + 1)).neg_pow, (even_two_mul (n.1 + 1)).neg_pow,
        pow_mul, pow_mul, hα₁_sq, hγ₁_sq, mul_pow, mul_pow]
      have hn1 : ((n.1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n.1)
      rw [show ((2 * (n.1 + 1) : ℕ) : ℂ) = 2 * ((n.1 + 1 : ℕ) : ℂ) by push_cast; ring]
      field_simp [hn1]; ring
  rw [hlhs_eq, hcor, ← hrhs_eq]

end Papers.arxiv_2504_14599
