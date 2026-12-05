module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hajrudin Fejzić, "The
   Marcinkiewicz-Zygmund Property for Riemann Differences with Geometric Nodes",
   arXiv:2507.11463, https://arxiv.org/abs/2507.11463. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11463.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Recurrence Criteria for Asymptotic Decay

Formalizes Section 3 of `arXiv:2507.11463`: sharp necessary and sufficient conditions for a
recurrence `D(h) = R(q * h) - A * R(h)` with `D(h) = o(h^n)` and `R(h) = o(h^(n-1))` to force
`R(h) = o(h^n)`, together with the dyadic continuity differentiability criterion.

## Main declarations

* `Papers.arxiv_2507_11463.low_growth_decay`, `Papers.arxiv_2507_11463.high_growth_decay`
* `Papers.arxiv_2507_11463.annulus_counterexample_of_one_lt_abs`
* `Papers.arxiv_2507_11463.recurrence_trichotomy_decay`,
  `Papers.arxiv_2507_11463.exists_annulus_eigenfn`,
  `Papers.arxiv_2507_11463.recurrence_trichotomy`
* `Papers.arxiv_2507_11463.dyadic_continuous_hasDerivAt_zero`,
  `Papers.arxiv_2507_11463.dyadic_continuous_counterexample`,
  `Papers.arxiv_2507_11463.dyadic_continuous_deriv_zero_iff`,
  `Papers.arxiv_2507_11463.dyadic_continuous_literal_statement_false`

## Source correspondence

Corresponds to Section 3 (`Th8.tex:237-515`) of `arXiv:2507.11463`:
* Theorem 3.1 (`\label{th1}`, `Th8.tex:271-281`): `low_growth_decay`.
* Theorem 3.2 (`\label{th2}`, `Th8.tex:326-336`): `high_growth_decay`.
* Theorem 3.3 (`\label{th3}`, `Th8.tex:442-451`): `annulus_counterexample_of_one_lt_abs`.
* Corollary 3.4 (`\label{cor:trichotomy}`, `Th8.tex:465-483`): `recurrence_trichotomy_decay`,
  `exists_annulus_eigenfn`, `recurrence_trichotomy`.
* Theorem 3.5 (`Th8.tex:490-496`): `dyadic_continuous_hasDerivAt_zero`,
  `dyadic_continuous_counterexample`, `dyadic_continuous_deriv_zero_iff`, and
  `dyadic_continuous_literal_statement_false`.

## Formalization Notes

* In Theorem 3.5 (`Th8.tex:490-514`), the paper omits the absolute value around `A` in
  `A ∉ (1, 2]`. For `A ∈ [-2, -1)` (e.g., `A = -3 / 2`), `A ∉ (1, 2]` holds while
  `|A| ∈ (1, 2]`, and the signed dyadic construction `f(2^k) = A^k` (`0` otherwise) satisfies
  all hypotheses yet is not differentiable at `0`. We formalize the sharp repair
  `|A| ∉ Set.Ioc (1 : ℝ) 2` and refute the literal statement in
  `dyadic_continuous_literal_statement_false`.
-/

public section

namespace Papers.arxiv_2507_11463

open Asymptotics Filter Topology

/-! ### 1. Low-Growth and High-Growth Recurrence Decay -/

section DecayRegimes

private lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    ∑ j ∈ Finset.range k, r ^ j ≤ (1 - r)⁻¹ := by
  rw [geom_sum_eq hr1.ne, div_eq_mul_inv]
  have hnum : 1 - r ^ k ≤ 1 := sub_le_self 1 (pow_nonneg hr0 k)
  rw [show r - 1 = -(1 - r) by ring, inv_neg, mul_neg, ← neg_mul, neg_sub]
  exact (mul_le_mul_of_nonneg_right hnum (inv_pos.mpr (sub_pos.mpr hr1)).le).trans_eq (one_mul _)

private lemma telescope_div {q : ℝ} (hq0 : q ≠ 0) {A : ℂ} {D R : ℝ → ℂ}
    (hrec : ∀ h : ℝ, h ≠ 0 → D h = R (q * h) - A * R h) {h : ℝ} (hh0 : h ≠ 0) (k : ℕ) :
    R h = A ^ k * R (h / q ^ k) + ∑ j ∈ Finset.range k, A ^ j * D (h / q ^ (j + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : q * (h / q ^ (k + 1)) = h / q ^ k := by
      rw [pow_succ']; field_simp [hq0, pow_ne_zero k hq0]
    have hstep : R (h / q ^ k) = A * R (h / q ^ (k + 1)) + D (h / q ^ (k + 1)) := by
      have hr := hrec (h / q ^ (k + 1)) (div_ne_zero hh0 (pow_ne_zero (k + 1) hq0))
      rw [hmul] at hr; linear_combination -hr
    rw [ih, hstep, Finset.sum_range_succ, pow_succ]; ring

private lemma telescope_mul {q : ℝ} (hq0 : q ≠ 0) {A : ℂ} {D R : ℝ → ℂ}
    (hrec : ∀ h : ℝ, h ≠ 0 → D h = R (q * h) - A * R h) {h : ℝ} (hh0 : h ≠ 0) (m : ℕ) :
    R (q ^ m * h) =
      A ^ m * R h + ∑ j ∈ Finset.range m, A ^ (m - 1 - j) * D (q ^ j * h) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : R (q ^ (m + 1) * h) = A * R (q ^ m * h) + D (q ^ m * h) := by
      have hr := hrec (q ^ m * h) (mul_ne_zero (pow_ne_zero m hq0) hh0)
      rw [show q ^ (m + 1) * h = q * (q ^ m * h) by rw [pow_succ']; ring]
      linear_combination -hr
    rw [hstep, ih, mul_add, Finset.mul_sum, Finset.sum_range_succ]
    have hsum : ∑ j ∈ Finset.range m, A * (A ^ (m - 1 - j) * D (q ^ j * h)) =
        ∑ j ∈ Finset.range m, A ^ (m + 1 - 1 - j) * D (q ^ j * h) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j < m := Finset.mem_range.mp hj
      rw [show m + 1 - 1 - j = (m - 1 - j) + 1 by omega, pow_succ', mul_assoc]
    rw [hsum, show m + 1 - 1 - m = 0 by omega, pow_zero, one_mul, pow_succ']; ring

/-- Low-growth recurrence decay: for `|q| > 1` and `‖A‖ ≤ |q| ^ (n - 1)`, the recurrence
`D h = R (q * h) - A * R h` with `D =o(h^n)` and `R =o(h^(n-1))` forces `R =o(h^n)`. -/
theorem low_growth_decay {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : 1 < |q|) {A : ℂ}
    (hA : ‖A‖ ≤ |q| ^ (n - 1)) {D R : ℝ → ℂ}
    (hrec : ∀ h : ℝ, h ≠ 0 → D h = R (q * h) - A * R h)
    (hD : D =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n)
    (hR : R =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ (n - 1)) :
    R =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n := by
  have hqpos : 0 < |q| := zero_lt_one.trans hq
  have hq0 : q ≠ 0 := abs_pos.mp hqpos
  have hqn_pos : 0 < |q| ^ n := pow_pos hqpos n
  set r : ℝ := ‖A‖ / |q| ^ n
  have hr_nonneg : 0 ≤ r := div_nonneg (norm_nonneg A) hqn_pos.le
  have hr_lt : r < 1 := (div_lt_one hqn_pos).mpr
    (hA.trans_lt (pow_lt_pow_right₀ hq (Nat.sub_lt hn zero_lt_one)))
  set C : ℝ := (|q| ^ n)⁻¹ * (1 - r)⁻¹
  have hC_pos : 0 < C := mul_pos (inv_pos.mpr hqn_pos) (inv_pos.mpr (sub_pos.mpr hr_lt))
  rw [isLittleO_nhdsWithin_ne_pow_iff]
  intro ε hε
  set ε₀ : ℝ := (ε / 2) / C
  obtain ⟨δ, hδ, hD_bound⟩ :=
    (isLittleO_nhdsWithin_ne_pow_iff D n).mp hD ε₀ (div_pos (half_pos hε) hC_pos)
  refine ⟨δ, hδ, fun h hh0 hhδ ↦ ?_⟩
  have h_sum_bound : ∀ k : ℕ, ‖R h‖ ≤ ‖A‖ ^ k * ‖R (h / q ^ k)‖ + C * ε₀ * |h| ^ n := fun k ↦ by
    have hterm : ∀ j ∈ Finset.range k,
        ‖A‖ ^ j * ‖D (h / q ^ (j + 1))‖ ≤ ε₀ * |h| ^ n * (|q| ^ n)⁻¹ * r ^ j := fun j _ ↦ by
      have hj0 : h / q ^ (j + 1) ≠ 0 := div_ne_zero hh0 (pow_ne_zero (j + 1) hq0)
      have hj_abs : |h / q ^ (j + 1)| ≤ |h| := by
        rw [abs_div, abs_pow]; exact div_le_self (abs_nonneg h) (one_le_pow₀ hq.le)
      have hDj := hD_bound (h / q ^ (j + 1)) hj0 (hj_abs.trans_lt hhδ)
      have hpow_eq : |h / q ^ (j + 1)| ^ n = |h| ^ n * (|q| ^ n)⁻¹ * ((|q| ^ n)⁻¹) ^ j := by
        rw [abs_div, abs_pow, div_pow, ← pow_mul, mul_comm (j + 1) n, pow_mul, pow_succ',
          div_eq_mul_inv, mul_inv, ← inv_pow]; ring
      calc ‖A‖ ^ j * ‖D (h / q ^ (j + 1))‖
          ≤ ‖A‖ ^ j * (ε₀ * |h / q ^ (j + 1)| ^ n) :=
            mul_le_mul_of_nonneg_left hDj (pow_nonneg (norm_nonneg A) j)
        _ = ε₀ * |h| ^ n * (|q| ^ n)⁻¹ * r ^ j := by rw [hpow_eq, div_pow, inv_pow]; ring
    calc ‖R h‖
        = ‖A ^ k * R (h / q ^ k) + ∑ j ∈ Finset.range k, A ^ j * D (h / q ^ (j + 1))‖ := by
          rw [telescope_div hq0 hrec hh0 k]
      _ ≤ ‖A‖ ^ k * ‖R (h / q ^ k)‖ + ∑ j ∈ Finset.range k, ‖A‖ ^ j * ‖D (h / q ^ (j + 1))‖ :=
          (norm_add_le _ _).trans <| by
            rw [norm_mul, norm_pow]; refine add_le_add le_rfl ((norm_sum_le _ _).trans_eq ?_)
            exact Finset.sum_congr rfl fun _ _ ↦ by rw [norm_mul, norm_pow]
      _ ≤ ‖A‖ ^ k * ‖R (h / q ^ k)‖ +
            ∑ j ∈ Finset.range k, ε₀ * |h| ^ n * (|q| ^ n)⁻¹ * r ^ j :=
          add_le_add le_rfl (Finset.sum_le_sum hterm)
      _ = ‖A‖ ^ k * ‖R (h / q ^ k)‖ + ε₀ * |h| ^ n * (|q| ^ n)⁻¹ * ∑ j ∈ Finset.range k, r ^ j := by
          rw [← Finset.mul_sum]
      _ ≤ ‖A‖ ^ k * ‖R (h / q ^ k)‖ + ε₀ * |h| ^ n * (|q| ^ n)⁻¹ * (1 - r)⁻¹ := by
          have := geom_sum_le_inv_one_sub hr_nonneg hr_lt k; gcongr
      _ = ‖A‖ ^ k * ‖R (h / q ^ k)‖ + C * ε₀ * |h| ^ n := by dsimp only [C]; ring
  have hlim_zero : Tendsto (fun k : ℕ ↦ ‖A‖ ^ k * ‖R (h / q ^ k)‖) atTop (𝓝 0) := by
    have h_abs_tend : Tendsto (fun k : ℕ ↦ |h / q ^ k|) atTop (𝓝 0) := by
      simp_rw [abs_div, abs_pow, div_eq_mul_inv, ← inv_pow]
      simpa using (tendsto_const_nhds (x := |h|)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr hqpos).le (inv_lt_one_of_one_lt₀ hq))
    have h_tend : Tendsto (fun k : ℕ ↦ h / q ^ k) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_zero_iff_norm_tendsto_zero.mpr
        (by simpa only [Real.norm_eq_abs] using h_abs_tend),
        Eventually.of_forall fun k ↦ div_ne_zero hh0 (pow_ne_zero k hq0)⟩
    have hR_ratio : Tendsto (fun k : ℕ ↦
        |h| ^ (n - 1) * (‖R (h / q ^ k)‖ / |h / q ^ k| ^ (n - 1))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := |h| ^ (n - 1))).mul
        (((isLittleO_nhdsWithin_ne_pow_iff_tendsto R (n - 1)).mp hR).comp h_tend)
    refine squeeze_zero (fun k ↦ mul_nonneg (pow_nonneg (norm_nonneg A) k) (norm_nonneg _))
      (fun k ↦ ?_) hR_ratio
    have hpow_k : |h| ^ (n - 1) / |h / q ^ k| ^ (n - 1) = (|q| ^ (n - 1)) ^ k := by
      rw [abs_div, abs_pow, div_pow, ← pow_mul, mul_comm k (n - 1), pow_mul]
      field_simp [(pow_pos (abs_pos.mpr hh0) (n - 1)).ne']
    calc ‖A‖ ^ k * ‖R (h / q ^ k)‖
        ≤ (|q| ^ (n - 1)) ^ k * ‖R (h / q ^ k)‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg A) hA k) (norm_nonneg _)
      _ = |h| ^ (n - 1) * (‖R (h / q ^ k)‖ / |h / q ^ k| ^ (n - 1)) := by rw [← hpow_k]; ring
  have hle_half : ‖R h‖ ≤ ε / 2 * |h| ^ n := by
    have h_add : Tendsto (fun k : ℕ ↦ ‖A‖ ^ k * ‖R (h / q ^ k)‖ + C * ε₀ * |h| ^ n) atTop
        (𝓝 (C * ε₀ * |h| ^ n)) := by
      simpa using hlim_zero.add (tendsto_const_nhds (x := C * ε₀ * |h| ^ n))
    have hlim := ge_of_tendsto h_add (Eventually.of_forall h_sum_bound)
    rwa [show C * ε₀ = ε / 2 by dsimp only [ε₀]; field_simp [hC_pos.ne']] at hlim
  exact hle_half.trans
    (mul_le_mul_of_nonneg_right (half_le_self hε.le) (pow_nonneg (abs_nonneg h) n))

/-- High-growth recurrence decay: for `|q| > 1` and `|q| ^ n < ‖A‖`, the recurrence
`D h = R (q * h) - A * R h` with `D =o(h^n)` and `R =o(h^(n-1))` forces `R =o(h^n)`. -/
theorem high_growth_decay {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : 1 < |q|) {A : ℂ}
    (hA : |q| ^ n < ‖A‖) {D R : ℝ → ℂ}
    (hrec : ∀ h : ℝ, h ≠ 0 → D h = R (q * h) - A * R h)
    (hD : D =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n)
    (hR : R =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ (n - 1)) :
    R =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n := by
  by_contra hnot
  rw [isLittleO_nhdsWithin_ne_pow_iff] at hnot
  push Not at hnot
  obtain ⟨d, hd, hnot_d⟩ := hnot
  choose h hh0 hh_abs hhR using fun k : ℕ ↦ hnot_d (1 / ((k : ℝ) + 1)) (by positivity)
  have hqpos : 0 < |q| := zero_lt_one.trans hq
  have hq0 : q ≠ 0 := abs_pos.mp hqpos
  have hqn_pos : 0 < |q| ^ n := pow_pos hqpos n
  have hqn1_pos : 0 < |q| ^ (n - 1) := pow_pos hqpos (n - 1)
  have hqn_eq : |q| * |q| ^ (n - 1) = |q| ^ n := by rw [← pow_succ', show n - 1 + 1 = n by omega]
  have hA_pos : 0 < ‖A‖ := hqn_pos.trans hA
  set α : ℝ := |q| ^ (n - 1) / ‖A‖
  set β : ℝ := |q| ^ n / ‖A‖
  have hα_pos : 0 < α := div_pos hqn1_pos hA_pos
  have hα_lt : α < 1 :=
    (div_lt_one hA_pos).mpr ((pow_lt_pow_right₀ hq (Nat.sub_lt hn zero_lt_one)).trans hA)
  have hβ_pos : 0 < β := div_pos hqn_pos hA_pos
  have hβ_lt : β < 1 := (div_lt_one hA_pos).mpr hA
  have hm_ex : ∀ k : ℕ, ∃ m : ℕ, α ^ (m + 1) < |h k| := fun k ↦ by
    obtain ⟨m, hm⟩ := ((tendsto_order.mp
      (tendsto_pow_atTop_nhds_zero_of_lt_one hα_pos.le hα_lt)).2 |h k|
      (abs_pos.mpr (hh0 k))).exists
    exact ⟨m, by rw [pow_succ']; exact (mul_le_mul_of_nonneg_right hα_lt.le
      (pow_nonneg hα_pos.le m)).trans_lt (by simpa using hm)⟩
  classical
  let m : ℕ → ℕ := fun k ↦ Nat.find (hm_ex k)
  have hm_lo : ∀ k : ℕ, α ^ (m k + 1) < |h k| := fun k ↦ Nat.find_spec (hm_ex k)
  have hm_hi : ∀ k : ℕ, |h k| ≤ α ^ m k := fun k ↦ by
    cases hmk : m k with
    | zero =>
      rw [pow_zero]; exact (hh_abs k).le.trans (div_le_one_of_le₀ (by linarith) (by positivity))
    | succ m' => exact le_of_not_gt (Nat.find_min (hm_ex k) (by dsimp only [m] at hmk; omega))
  have hh_tend : Tendsto (fun k : ℕ ↦ |h k|) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ abs_nonneg (h k)) (fun k ↦ (hh_abs k).le)
      (by simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0)))
  have hm_tend : Tendsto m atTop atTop := by
    rw [tendsto_atTop_atTop]; intro M
    obtain ⟨K, hK⟩ := eventually_atTop.mp
      ((tendsto_order.mp hh_tend).2 (α ^ (M + 1)) (pow_pos hα_pos (M + 1)))
    refine ⟨K, fun k hk ↦ ?_⟩
    by_contra hlt_mk
    exact absurd ((hm_lo k).trans (hK k hk))
      (not_lt_of_ge (pow_le_pow_of_le_one hα_pos.le hα_lt.le (by omega)))
  have h_prod_le : ∀ k : ℕ, |q| ^ m k * |h k| ≤ β ^ m k := fun k ↦
    (mul_le_mul_of_nonneg_left (hm_hi k) (pow_nonneg hqpos.le _)).trans_eq
      (by rw [← mul_pow, mul_div_assoc', hqn_eq])
  set C' : ℝ := (1 - β)⁻¹
  have hC'_pos : 0 < C' := inv_pos.mpr (sub_pos.mpr hβ_lt)
  set γ : ℝ := d * (‖A‖ / |q| ^ (n - 1))
  set ε : ℝ := γ / (2 * C')
  have hε_pos : 0 < ε := div_pos (mul_pos hd (div_pos hA_pos hqn1_pos)) (by positivity)
  have hγε : 0 < γ - C' * ε := by
    have hγ_pos : 0 < γ := mul_pos hd (div_pos hA_pos hqn1_pos)
    have : C' * ε = γ / 2 := by dsimp only [ε]; field_simp [hC'_pos.ne']
    linarith
  obtain ⟨δ, hδ, hD_bound⟩ := (isLittleO_nhdsWithin_ne_pow_iff D n).mp hD ε hε_pos
  obtain ⟨M, hM⟩ := ((tendsto_order.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one hβ_pos.le hβ_lt)).2 δ hδ).exists
  have hm_ev : ∀ᶠ k : ℕ in atTop, max M 1 ≤ m k := (tendsto_atTop.mp hm_tend) (max M 1)
  set c₀ : ℝ := (γ - C' * ε) * (|q| ^ (2 * (n - 1)) / ‖A‖ ^ 2)
  have hc₀_pos : 0 < c₀ := mul_pos hγε (div_pos (pow_pos hqpos _) (pow_pos hA_pos 2))
  have h_pt_bound : ∀ k : ℕ, max M 1 ≤ m k →
      c₀ < ‖R (q ^ m k * h k)‖ / |q ^ m k * h k| ^ (n - 1) := by
    intro k hmk
    have hm1 : 1 ≤ m k := (le_max_right M 1).trans hmk
    have hmM : M ≤ m k := (le_max_left M 1).trans hmk
    have hD_j : ∀ j ∈ Finset.range (m k), ‖D (q ^ j * h k)‖ ≤ ε * |q ^ j * h k| ^ n := fun j hj ↦
      hD_bound (q ^ j * h k) (mul_ne_zero (pow_ne_zero j hq0) (hh0 k)) <| calc
        |q ^ j * h k| = |q| ^ j * |h k| := by rw [abs_mul, abs_pow]
        _ ≤ |q| ^ m k * |h k| := mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ hq.le (Finset.mem_range.mp hj).le) (abs_nonneg (h k))
        _ ≤ β ^ m k := h_prod_le k
        _ ≤ β ^ M := pow_le_pow_of_le_one hβ_pos.le hβ_lt.le hmM
        _ < δ := hM
    have hdiff_bound : ‖R (q ^ m k * h k) - A ^ m k * R (h k)‖ ≤
        C' * ε * ‖A‖ ^ (m k - 1) * |h k| ^ n := by
      rw [show R (q ^ m k * h k) - A ^ m k * R (h k) =
          ∑ j ∈ Finset.range (m k), A ^ (m k - 1 - j) * D (q ^ j * h k) by
        rw [telescope_mul hq0 hrec (hh0 k) (m k)]; ring]
      calc ‖∑ j ∈ Finset.range (m k), A ^ (m k - 1 - j) * D (q ^ j * h k)‖
          ≤ ∑ j ∈ Finset.range (m k), ‖A ^ (m k - 1 - j) * D (q ^ j * h k)‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range (m k), ε * |h k| ^ n * ‖A‖ ^ (m k - 1) * β ^ j := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjm : j < m k := Finset.mem_range.mp hj
            have hA_split : ‖A‖ ^ (m k - 1) = ‖A‖ ^ (m k - 1 - j) * ‖A‖ ^ j := by
              rw [← pow_add, show m k - 1 - j + j = m k - 1 by omega]
            calc ‖A ^ (m k - 1 - j) * D (q ^ j * h k)‖
                = ‖A‖ ^ (m k - 1 - j) * ‖D (q ^ j * h k)‖ := by rw [norm_mul, norm_pow]
              _ ≤ ‖A‖ ^ (m k - 1 - j) * (ε * |q ^ j * h k| ^ n) :=
                  mul_le_mul_of_nonneg_left (hD_j j hj) (pow_nonneg (norm_nonneg A) _)
              _ = ε * |h k| ^ n * ‖A‖ ^ (m k - 1) * β ^ j := by
                  rw [abs_mul, abs_pow, mul_pow, ← pow_mul, mul_comm j n, pow_mul, hA_split,
                    div_pow]; field_simp [(pow_pos hA_pos j).ne']
        _ = ε * |h k| ^ n * ‖A‖ ^ (m k - 1) * ∑ j ∈ Finset.range (m k), β ^ j := by
            rw [← Finset.mul_sum]
        _ ≤ ε * |h k| ^ n * ‖A‖ ^ (m k - 1) * C' := by
            gcongr; exact geom_sum_le_inv_one_sub hβ_pos.le hβ_lt (m k)
        _ = C' * ε * ‖A‖ ^ (m k - 1) * |h k| ^ n := by ring
    have hdenom_pos : 0 < |q ^ m k * h k| ^ (n - 1) :=
      pow_pos (abs_pos.mpr (mul_ne_zero (pow_ne_zero (m k) hq0) (hh0 k))) (n - 1)
    have hdenom_eq : |q ^ m k * h k| ^ (n - 1) = (|q| ^ (n - 1)) ^ m k * |h k| ^ (n - 1) := by
      rw [abs_mul, abs_pow, mul_pow, ← pow_mul, mul_comm (m k) (n - 1), pow_mul]
    have h_hn : |h k| ^ n = |h k| * |h k| ^ (n - 1) := by
      rw [← pow_succ', show n - 1 + 1 = n by omega]
    have h_comb : ((γ - C' * ε) * |q| ^ (n - 1)) * ‖A‖ ^ (m k - 1) * |h k| ^ n <
        ‖R (q ^ m k * h k)‖ := by
      have h_main : (γ * |q| ^ (n - 1)) * ‖A‖ ^ (m k - 1) * |h k| ^ n < ‖A ^ m k * R (h k)‖ := by
        rw [show (γ * |q| ^ (n - 1)) * ‖A‖ ^ (m k - 1) * |h k| ^ n = ‖A‖ ^ m k * (d * |h k| ^ n) by
          dsimp only [γ]; conv_rhs => rw [show m k = (m k - 1) + 1 by omega, pow_succ']
          field_simp [hqn1_pos.ne'], norm_mul, norm_pow]
        exact mul_lt_mul_of_pos_left (hhR k) (pow_pos hA_pos _)
      have h_err : ‖R (q ^ m k * h k) - A ^ m k * R (h k)‖ ≤
          (C' * ε * |q| ^ (n - 1)) * ‖A‖ ^ (m k - 1) * |h k| ^ n :=
        (hdiff_bound.trans (le_mul_of_one_le_right (by positivity)
          (one_le_pow₀ hq.le : (1 : ℝ) ≤ |q| ^ (n - 1)))).trans_eq (by ring)
      have h_rev := norm_sub_norm_le (A ^ m k * R (h k)) (R (q ^ m k * h k))
      rw [norm_sub_rev] at h_rev; linarith
    have h_mul_lo : c₀ * |q ^ m k * h k| ^ (n - 1) <
        ((γ - C' * ε) * |q| ^ (n - 1)) * ‖A‖ ^ (m k - 1) * |h k| ^ n := by
      rw [show c₀ * |q ^ m k * h k| ^ (n - 1) = ((γ - C' * ε) * |q| ^ (n - 1)) * ‖A‖ ^ (m k - 1) *
          (α ^ (m k + 1) * |h k| ^ (n - 1)) by
        rw [hdenom_eq, show m k + 1 = (m k - 1) + 2 by omega, pow_add]
        conv_lhs => rw [show m k = (m k - 1) + 1 by omega, pow_succ']
        dsimp only [c₀, α]
        rw [div_pow, div_pow, show |q| ^ (2 * (n - 1)) = (|q| ^ (n - 1)) ^ 2 by
          rw [mul_comm 2 (n - 1), pow_mul]]
        field_simp [hqn1_pos.ne', hA_pos.ne'], h_hn]
      exact mul_lt_mul_of_pos_left
        (mul_lt_mul_of_pos_right (hm_lo k) (pow_pos (abs_pos.mpr (hh0 k)) (n - 1))) (by positivity)
    exact (lt_div_iff₀ hdenom_pos).mpr (h_mul_lo.trans h_comb)
  have h_pt_tend : Tendsto (fun k : ℕ ↦ q ^ m k * h k) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa [Real.norm_eq_abs] using squeeze_zero (fun k ↦ abs_nonneg (q ^ m k * h k))
        (fun k ↦ by rw [abs_mul, abs_pow]; exact h_prod_le k)
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ_pos.le hβ_lt).comp hm_tend)),
      Eventually.of_forall fun k ↦ mul_ne_zero (pow_ne_zero (m k) hq0) (hh0 k)⟩
  have hR_zero := ((isLittleO_nhdsWithin_ne_pow_iff_tendsto R (n - 1)).mp hR).comp h_pt_tend
  have hc₀_le : c₀ ≤ 0 := ge_of_tendsto hR_zero (hm_ev.mono fun k hk ↦ (h_pt_bound k hk).le)
  linarith

end DecayRegimes

/-! ### 2. Critical-Annulus Counterexamples and Unified Trichotomy -/

section AnnulusAndTrichotomy

private lemma zpow_injective_of_one_lt_abs {q : ℝ} (hq : 1 < |q|) :
    Function.Injective (fun k : ℤ ↦ q ^ k) := fun _ _ hk ↦
  (zpow_right_strictMono₀ hq).injective (by dsimp only at hk; rw [← abs_zpow, ← abs_zpow, hk])

private noncomputable def zpowEigenfn {𝕜 : Type*} [DivisionRing 𝕜] (q : ℝ) (a : 𝕜)
    (cast : ℝ → 𝕜) (m : ℕ) (h : ℝ) : 𝕜 := by
  classical
  exact if h_ex : ∃ k : ℤ, h = q ^ k then a ^ h_ex.choose * (cast h) ^ m else 0

private lemma zpowEigenfn_eq_zero_of_not {𝕜 : Type*} [DivisionRing 𝕜] {q : ℝ} {a : 𝕜}
    {cast : ℝ → 𝕜} {m : ℕ} {h : ℝ} (hnot : ¬ ∃ k : ℤ, h = q ^ k) :
    zpowEigenfn q a cast m h = 0 := by
  classical
  rw [zpowEigenfn]; split_ifs; rfl

private lemma zpowEigenfn_zpow {𝕜 : Type*} [DivisionRing 𝕜] {q : ℝ} (hq : 1 < |q|) (a : 𝕜)
    (cast : ℝ → 𝕜) (m : ℕ) (k : ℤ) :
    zpowEigenfn q a cast m (q ^ k) = a ^ k * (cast (q ^ k)) ^ m := by
  classical
  have h_ex : ∃ j : ℤ, q ^ k = q ^ j := ⟨k, rfl⟩
  rw [zpowEigenfn]; split_ifs; rw [(zpow_injective_of_one_lt_abs hq) h_ex.choose_spec.symm]

private lemma zpowEigenfn_zero {𝕜 : Type*} [DivisionRing 𝕜] {q : ℝ} (hq : 1 < |q|) (a : 𝕜)
    (cast : ℝ → 𝕜) (m : ℕ) : zpowEigenfn q a cast m 0 = 0 :=
  zpowEigenfn_eq_zero_of_not
    fun ⟨k, hk⟩ ↦ zpow_ne_zero k (abs_pos.mp (zero_lt_one.trans hq)) hk.symm

private lemma zpowEigenfn_mul {𝕜 : Type*} [Field 𝕜] {q : ℝ} (hq : 1 < |q|) {a : 𝕜} (ha : a ≠ 0)
    (cast : ℝ →+* 𝕜) (m : ℕ) (h : ℝ) :
    zpowEigenfn q a cast m (q * h) = (a * (cast q) ^ m) * zpowEigenfn q a cast m h := by
  have hq0 : q ≠ 0 := abs_pos.mp (zero_lt_one.trans hq)
  by_cases h_ex : ∃ k : ℤ, h = q ^ k
  · obtain ⟨k, rfl⟩ := h_ex
    have hmul : q * q ^ k = q ^ (k + 1) := by rw [mul_comm, ← zpow_add_one₀ hq0 k]
    rw [hmul, zpowEigenfn_zpow hq, zpowEigenfn_zpow hq, zpow_add_one₀ ha k, ← hmul, map_mul,
      mul_pow]; ring
  · have hnot : ¬ ∃ j : ℤ, q * h = q ^ j := fun ⟨j, hj⟩ ↦ h_ex ⟨j - 1, by
      rw [← show q⁻¹ * (q * h) = h by field_simp [hq0], hj, zpow_sub_one₀ hq0 j]; ring⟩
    rw [zpowEigenfn_eq_zero_of_not hnot, zpowEigenfn_eq_zero_of_not h_ex, mul_zero]

private lemma zpowEigenfn_isLittleO {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {q : ℝ} (hq : 1 < |q|) {a : 𝕜} (ha : 1 < ‖a‖) (m : ℕ) :
    zpowEigenfn q a (algebraMap ℝ 𝕜) m =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ m := by
  have hainv_pos : 0 < ‖a‖⁻¹ := inv_pos.mpr (zero_lt_one.trans ha)
  have h_tend := tendsto_pow_atTop_nhds_zero_of_lt_one hainv_pos.le (inv_lt_one_of_one_lt₀ ha)
  rw [isLittleO_nhdsWithin_ne_pow_iff]
  intro ε hε
  obtain ⟨M, hM⟩ := ((tendsto_order.mp h_tend).2 ε hε).exists
  refine ⟨|q| ^ (-(M : ℤ)), zpow_pos (zero_lt_one.trans hq) _, fun h hh0 hhδ ↦ ?_⟩
  by_cases h_ex : ∃ k : ℤ, h = q ^ k
  · obtain ⟨k, rfl⟩ := h_ex
    have hk_lt : k < -(M : ℤ) :=
      (zpow_right_strictMono₀ hq).lt_iff_lt.mp (by simpa [abs_zpow] using hhδ)
    have hak : ‖a‖ ^ k ≤ ε := calc
      ‖a‖ ^ k ≤ ‖a‖ ^ (-(M : ℤ)) := zpow_le_zpow_right₀ ha.le hk_lt.le
      _ = (‖a‖⁻¹) ^ M := by rw [zpow_neg, zpow_natCast, inv_pow]
      _ ≤ ε := hM.le
    rw [zpowEigenfn_zpow hq, norm_mul, norm_zpow, norm_pow, norm_algebraMap']
    exact mul_le_mul_of_nonneg_right hak (pow_nonneg (abs_nonneg (q ^ k)) m)
  · rw [zpowEigenfn_eq_zero_of_not h_ex, norm_zero]
    exact mul_nonneg hε.le (pow_nonneg (abs_nonneg h) m)

private lemma zpowEigenfn_not_isLittleO {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    {q : ℝ} (hq : 1 < |q|) {a : 𝕜} (ha0 : 0 < ‖a‖) (haq : ‖a‖ ≤ |q|) (m : ℕ) :
    ¬ (zpowEigenfn q a (algebraMap ℝ 𝕜) m =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ (m + 1)) := by
  intro hO
  obtain ⟨δ, hδ, hbound⟩ := (isLittleO_nhdsWithin_ne_pow_iff _ (m + 1)).mp hO (1 / 2) (by norm_num)
  have hqpos : 0 < |q| := zero_lt_one.trans hq
  have hqinv_pos : 0 < |q|⁻¹ := inv_pos.mpr hqpos
  have h_tend := tendsto_pow_atTop_nhds_zero_of_lt_one hqinv_pos.le (inv_lt_one_of_one_lt₀ hq)
  obtain ⟨j, hj⟩ := ((tendsto_order.mp h_tend).2 δ hδ).exists
  set h : ℝ := q ^ (-(j : ℤ))
  have hh0 : h ≠ 0 := zpow_ne_zero (-(j : ℤ)) (abs_pos.mp hqpos)
  have h_up := hbound h hh0 (by simpa [h, abs_zpow, zpow_neg, inv_pow] using hj)
  have h_pow_le : (|q|⁻¹) ^ j ≤ (‖a‖⁻¹) ^ j :=
    pow_le_pow_left₀ hqinv_pos.le (inv_anti₀ ha0 haq) j
  have h_norm_eq : ‖zpowEigenfn q a (algebraMap ℝ 𝕜) m h‖ = (‖a‖⁻¹) ^ j * |h| ^ m := by
    dsimp only [h]
    rw [zpowEigenfn_zpow hq, norm_mul, norm_zpow, norm_pow, norm_algebraMap', Real.norm_eq_abs,
      zpow_neg, zpow_natCast, inv_pow]
  have h_low : |h| ^ (m + 1) ≤ ‖zpowEigenfn q a (algebraMap ℝ 𝕜) m h‖ := by
    rw [h_norm_eq, pow_succ', show |h| = (|q|⁻¹) ^ j by simp [h, zpow_neg, inv_pow]]
    exact mul_le_mul_of_nonneg_right h_pow_le (pow_nonneg (pow_nonneg hqinv_pos.le j) m)
  linarith [pow_pos (abs_pos.mpr hh0) (m + 1)]

/-- Critical-annulus counterexample for `|q| > 1`: whenever `|q| ^ (n - 1) < ‖A‖ ≤ |q| ^ n`,
there exists a function `R : ℝ → ℂ` supported on `{q ^ k | k : ℤ}` satisfying `R (q * h) = A * R h`,
`R 0 = 0`, `R =o(h^(n-1))`, and `¬ (R =o(h^n))`. -/
theorem annulus_counterexample_of_one_lt_abs {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : 1 < |q|)
    {A : ℂ} (hA_lo : |q| ^ (n - 1) < ‖A‖) (hA_hi : ‖A‖ ≤ |q| ^ n) :
    ∃ R : ℝ → ℂ,
      (∀ h : ℝ, R (q * h) = A * R h) ∧
      R 0 = 0 ∧
      (∀ h : ℝ, R h ≠ 0 → ∃ k : ℤ, h = q ^ k) ∧
      (R =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ (n - 1)) ∧
      ¬ (R =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n) := by
  have hqpos : 0 < |q| := zero_lt_one.trans hq
  have hq0 : q ≠ 0 := abs_pos.mp hqpos
  have hqn1_pos : 0 < |q| ^ (n - 1) := pow_pos hqpos (n - 1)
  set a : ℂ := A / (q : ℂ) ^ (n - 1)
  have ha_norm : ‖a‖ = ‖A‖ / |q| ^ (n - 1) := by
    dsimp only [a]; rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have ha_gt : 1 < ‖a‖ := by rw [ha_norm]; exact (one_lt_div hqn1_pos).mpr hA_lo
  have ha_le : ‖a‖ ≤ |q| := by
    rw [ha_norm, div_le_iff₀ hqn1_pos]
    rwa [show |q| * |q| ^ (n - 1) = |q| ^ n by rw [← pow_succ', show n - 1 + 1 = n by omega]]
  have ha0 : a ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans ha_gt)
  refine ⟨zpowEigenfn q a (algebraMap ℝ ℂ) (n - 1), ?_,
    zpowEigenfn_zero hq a (algebraMap ℝ ℂ) (n - 1), ?_,
    zpowEigenfn_isLittleO hq ha_gt (n - 1), ?_⟩
  · intro h; rw [zpowEigenfn_mul hq ha0 (algebraMap ℝ ℂ) (n - 1) h]
    rw [show a * (algebraMap ℝ ℂ q) ^ (n - 1) = A by
      dsimp only [a]; change (A / (q : ℂ) ^ (n - 1)) * (q : ℂ) ^ (n - 1) = A
      field_simp [pow_ne_zero (n - 1) (Complex.ofReal_ne_zero.mpr hq0)]]
  · exact fun h hh ↦ by by_contra hnot; exact hh (zpowEigenfn_eq_zero_of_not hnot)
  · have hnot := zpowEigenfn_not_isLittleO hq (zero_lt_one.trans ha_gt) ha_le (n - 1)
    rwa [show n - 1 + 1 = n by omega] at hnot

/-- Unified decay half of the recurrence trichotomy for all `q ≠ 0` with `|q| ≠ 1`:
if `A ∉ criticalAnnulus q n`, then `D h = R (q * h) - A * R h` with `D =o(h^n)` and
`R =o(h^(n-1))` forces `R =o(h^n)`. -/
theorem recurrence_trichotomy_decay {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : q ≠ 0) (hq1 : |q| ≠ 1)
    {A : ℂ} (hA : A ∉ criticalAnnulus q n) {D R : ℝ → ℂ}
    (hrec : ∀ h : ℝ, h ≠ 0 → D h = R (q * h) - A * R h)
    (hD : D =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n)
    (hR : R =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ (n - 1)) :
    R =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n := by
  rcases lt_or_gt_of_ne hq1 with hlt | hgt
  · by_cases hA0 : A = 0
    · have hEq : D =ᶠ[𝓝[≠] 0] fun h : ℝ ↦ R (q * h) :=
        eventually_mem_nhdsWithin.mono fun h hh ↦ by simp [hrec h hh, hA0]
      exact (isLittleO_nhdsWithin_ne_pow_comp_mul_iff R n hq0).mp
        (hD.congr' hEq EventuallyEq.rfl)
    · have hqinv_gt : 1 < |q⁻¹| := by rw [abs_inv]; exact one_lt_inv₀ (abs_pos.mpr hq0) |>.mpr hlt
      have hAinv_not : A⁻¹ ∉ criticalAnnulus q⁻¹ n := by rwa [mem_criticalAnnulus_inv_iff hq0 n hA0]
      rw [mem_criticalAnnulus_of_one_lt_abs hqinv_gt] at hAinv_not; push Not at hAinv_not
      let R' : ℝ → ℂ := fun h ↦ R (q * h)
      let D' : ℝ → ℂ := fun h ↦ -(A⁻¹) * D h
      have hrec' : ∀ h : ℝ, h ≠ 0 → D' h = R' (q⁻¹ * h) - A⁻¹ * R' h := fun h hh0 ↦ by
        dsimp only [D', R']; rw [show q * (q⁻¹ * h) = h by field_simp [hq0], hrec h hh0]
        field_simp [hA0]; ring
      have hD' : D' =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n :=
        (Asymptotics.isBigO_const_mul_self (-(A⁻¹)) D (𝓝[≠] 0)).trans_isLittleO hD
      have hR' : R' =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ (n - 1) :=
        (isLittleO_nhdsWithin_ne_pow_comp_mul_iff R (n - 1) hq0).mpr hR
      refine (isLittleO_nhdsWithin_ne_pow_comp_mul_iff R n hq0).mp ?_
      rcases le_or_gt ‖A⁻¹‖ (|q⁻¹| ^ (n - 1)) with hlo | hhi
      · exact low_growth_decay hn hqinv_gt hlo hrec' hD' hR'
      · exact high_growth_decay hn hqinv_gt (hAinv_not hhi) hrec' hD' hR'
  · rw [mem_criticalAnnulus_of_one_lt_abs hgt] at hA; push Not at hA
    rcases le_or_gt ‖A‖ (|q| ^ (n - 1)) with hlo | hhi
    · exact low_growth_decay hn hgt hlo hrec hD hR
    · exact high_growth_decay hn hgt (hA hhi) hrec hD hR

/-- Critical-annulus eigenfunction counterexample for all `q ≠ 0` with `|q| ≠ 1`: whenever
`A ∈ criticalAnnulus q n`, there exists `R : ℝ → ℂ` supported on `{q ^ k | k : ℤ}` with
`R (q * h) = A * R h`, `R 0 = 0`, `R =o(h^(n-1))`, and `¬ (R =o(h^n))`. -/
theorem exists_annulus_eigenfn {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : q ≠ 0) (hq1 : |q| ≠ 1)
    {A : ℂ} (hA : A ∈ criticalAnnulus q n) :
    ∃ R : ℝ → ℂ,
      (∀ h : ℝ, R (q * h) = A * R h) ∧
      R 0 = 0 ∧
      (∀ h : ℝ, R h ≠ 0 → ∃ k : ℤ, h = q ^ k) ∧
      (R =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ (n - 1)) ∧
      ¬ (R =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n) := by
  rcases lt_or_gt_of_ne hq1 with hlt | hgt
  · have hmem := (mem_criticalAnnulus_of_abs_lt_one hlt n A).mp hA
    have hA0 : A ≠ 0 := norm_pos_iff.mp ((pow_pos (abs_pos.mpr hq0) n).trans_le hmem.1)
    have hqinv_gt : 1 < |q⁻¹| := by rw [abs_inv]; exact one_lt_inv₀ (abs_pos.mpr hq0) |>.mpr hlt
    have hAinv_mem := (mem_criticalAnnulus_inv_iff hq0 n hA0).mpr hA
    rw [mem_criticalAnnulus_of_one_lt_abs hqinv_gt] at hAinv_mem
    obtain ⟨R, hrec, hR0, hsupp, ho1, ho2⟩ :=
      annulus_counterexample_of_one_lt_abs hn hqinv_gt hAinv_mem.1 hAinv_mem.2
    refine ⟨R, ?_, hR0, ?_, ho1, ho2⟩
    · intro h; have hr := hrec (q * h)
      rw [show q⁻¹ * (q * h) = h by field_simp [hq0]] at hr
      calc R (q * h) = A * (A⁻¹ * R (q * h)) := by field_simp [hA0]
        _ = A * R h := by rw [← hr]
    · exact fun h hh ↦ let ⟨k, hk⟩ := hsupp h hh; ⟨-k, by rw [hk, inv_zpow, zpow_neg]⟩
  · rw [mem_criticalAnnulus_of_one_lt_abs hgt] at hA
    exact annulus_counterexample_of_one_lt_abs hn hgt hA.1 hA.2

/-- Unified recurrence trichotomy: for `1 ≤ n`, `q ≠ 0`, `|q| ≠ 1`, and `A : ℂ`, every
recurrence `D h = R (q * h) - A * R h` with `D =o(h^n)` and `R =o(h^(n-1))` forces
`R =o(h^n)` if and only if `A ∉ criticalAnnulus q n`. -/
theorem recurrence_trichotomy {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq0 : q ≠ 0) (hq1 : |q| ≠ 1)
    (A : ℂ) :
    (∀ D R : ℝ → ℂ,
      (∀ h : ℝ, h ≠ 0 → D h = R (q * h) - A * R h) →
      (D =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n) →
      (R =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ (n - 1)) →
      (R =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ n)) ↔
    A ∉ criticalAnnulus q n := by
  constructor
  · intro hall hmem
    obtain ⟨R, hrec, _, _, ho1, ho2⟩ := exists_annulus_eigenfn hn hq0 hq1 hmem
    exact ho2 (hall (fun _ ↦ 0) R (fun h _ ↦ by rw [hrec h, sub_self]) (isLittleO_zero _ _) ho1)
  · exact fun hnot D R hrec hD hR ↦ recurrence_trichotomy_decay hn hq0 hq1 hnot hrec hD hR

end AnnulusAndTrichotomy

/-! ### 3. Elementary Dyadic Continuity Application -/

section DyadicApplication

/-- Sharp dyadic differentiability criterion: if `|A| ∉ (1, 2]`, `f` is continuous at `0` with
`f 0 = 0`, and `(f (2 * h) - A * f h) / h → 0` along `𝓝[≠] 0`, then `HasDerivAt f 0 0`. -/
theorem dyadic_continuous_hasDerivAt_zero {A : ℝ} (hA : |A| ∉ Set.Ioc (1 : ℝ) 2)
    {f : ℝ → ℝ} (hcont : ContinuousAt f 0) (hf0 : f 0 = 0)
    (hlim : Tendsto (fun h : ℝ ↦ (f (2 * h) - A * f h) / h) (𝓝[≠] 0) (𝓝 0)) :
    HasDerivAt f 0 0 := by
  let R : ℝ → ℂ := fun h ↦ (f h : ℂ)
  let D : ℝ → ℂ := fun h ↦ ((f (2 * h) - A * f h : ℝ) : ℂ)
  have hrec : ∀ h : ℝ, h ≠ 0 → D h = R (2 * h) - (A : ℂ) * R h := fun h _ ↦ by simp [D, R]
  have hR : R =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ (1 - 1) := by
    rw [isLittleO_nhdsWithin_ne_complex_iff]
    refine ⟨?_, by simp [R]⟩
    simpa [R, Nat.sub_self, pow_zero] using
      (isLittleO_nhdsWithin_ne_zero_iff_continuousAt hf0).mpr hcont
  have hD_real : (fun h ↦ (D h).re) =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ 1 := by
    rw [isLittleO_nhdsWithin_ne_pow_iff_tendsto]
    rw [show (fun h : ℝ ↦ ‖(D h).re‖ / |h| ^ 1) = fun h : ℝ ↦ |(f (2 * h) - A * f h) / h| by
      ext h; simp [D, pow_one, Real.norm_eq_abs, abs_div]]
    simpa only [abs_zero] using hlim.abs
  have hD : D =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ 1 :=
    (isLittleO_nhdsWithin_ne_complex_iff D 1).mpr ⟨hD_real, by simp [D]⟩
  have hA_not : (A : ℂ) ∉ criticalAnnulus 2 1 := by
    rw [mem_criticalAnnulus_of_one_lt_abs (by norm_num : (1 : ℝ) < |(2 : ℝ)|)]
    simpa [Set.mem_Ioc, Complex.norm_real, Real.norm_eq_abs] using hA
  have hf_dec : f =o[𝓝[≠] 0] fun h : ℝ ↦ h ^ 1 := by
    have hR_dec := recurrence_trichotomy_decay le_rfl (by norm_num) (by norm_num) hA_not hrec hD hR
    simpa [R] using ((isLittleO_nhdsWithin_ne_complex_iff R 1).mp hR_dec).1
  rw [hasDerivAt_iff_tendsto_slope, tendsto_zero_iff_norm_tendsto_zero]
  have h_slope_eq : (fun h : ℝ ↦ |slope f 0 h|) = fun h : ℝ ↦ ‖f h‖ / |h| ^ 1 := by
    ext h; simp [slope, vsub_eq_sub, hf0, div_eq_mul_inv, abs_mul, Real.norm_eq_abs, mul_comm]
  simpa [Real.norm_eq_abs, h_slope_eq] using
    (isLittleO_nhdsWithin_ne_pow_iff_tendsto f 1).mp hf_dec

/-- Dyadic counterexample for every `A : ℝ` with `|A| ∈ (1, 2]`: the function
`f (2 ^ k) = A ^ k` (`0` otherwise) is continuous at `0`, satisfies `f 0 = 0` and
`f (2 * h) - A * f h = 0` everywhere, yet is not differentiable at `0`. -/
theorem dyadic_continuous_counterexample {A : ℝ} (hA : |A| ∈ Set.Ioc (1 : ℝ) 2) :
    ∃ f : ℝ → ℝ, ContinuousAt f 0 ∧ f 0 = 0 ∧
      (∀ h : ℝ, f (2 * h) - A * f h = 0) ∧ ¬ DifferentiableAt ℝ f 0 := by
  have h2 : (1 : ℝ) < |(2 : ℝ)| := by norm_num
  have hA_gt : 1 < ‖A‖ := by simpa [Real.norm_eq_abs] using hA.1
  have hA_le : ‖A‖ ≤ |(2 : ℝ)| := by simpa [Real.norm_eq_abs] using hA.2
  have hA0 : A ≠ 0 := abs_pos.mp (zero_lt_one.trans hA.1)
  let f : ℝ → ℝ := zpowEigenfn 2 A (algebraMap ℝ ℝ) 0
  have hf0 : f 0 = 0 := zpowEigenfn_zero h2 A (algebraMap ℝ ℝ) 0
  have hf_cont : ContinuousAt f 0 := (isLittleO_nhdsWithin_ne_zero_iff_continuousAt hf0).mp
    (by simpa only [pow_zero] using zpowEigenfn_isLittleO h2 hA_gt 0)
  have hf_rec : ∀ h : ℝ, f (2 * h) - A * f h = 0 := fun h ↦ by
    simpa [f] using sub_eq_zero.mpr (zpowEigenfn_mul h2 hA0 (algebraMap ℝ ℝ) 0 h)
  refine ⟨f, hf_cont, hf0, hf_rec, fun hdiff ↦ ?_⟩
  have hL : HasDerivAt f (deriv f 0) 0 := hdiff.hasDerivAt
  have h_neg : Tendsto (fun m : ℕ ↦ -((m : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun m ↦ neg_ne_zero.mpr (inv_ne_zero (by positivity))⟩
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0)).neg
  have h_neg_zero : ∀ m : ℕ, slope f 0 (-((m : ℝ) + 1)⁻¹) = 0 := fun m ↦ by
    have hnot : ¬ ∃ k : ℤ, -((m : ℝ) + 1)⁻¹ = (2 : ℝ) ^ k := fun ⟨k, hk⟩ ↦ by
      linarith [hk, zpow_pos (by norm_num : (0 : ℝ) < 2) k,
        neg_lt_zero.mpr (inv_pos.mpr (by positivity : (0 : ℝ) < (m : ℝ) + 1))]
    rw [slope_def_field, hf0, sub_zero]; simp only [f, zpowEigenfn_eq_zero_of_not hnot, zero_div]
  have hL0 : deriv f 0 = 0 := tendsto_nhds_unique ((hasDerivAt_iff_tendsto_slope.mp hL).comp h_neg)
    ((tendsto_const_nhds (x := (0 : ℝ))).congr fun m ↦ (h_neg_zero m).symm)
  rw [hL0, hasDerivAt_iff_isLittleO_nhds_zero] at hL
  exact zpowEigenfn_not_isLittleO h2 (zero_lt_one.trans hA_gt) hA_le 0
    ((by simpa [hf0] using hL : f =o[𝓝 0] fun h : ℝ ↦ h ^ 1).mono nhdsWithin_le_nhds)

/-- Sharp characterization of dyadic continuity-assisted differentiability at `0`:
`(∀ f, ContinuousAt f 0 → f 0 = 0 → (f (2 * h) - A * f h) / h → 0 → HasDerivAt f 0 0)`
holds if and only if `|A| ∉ (1, 2]`. -/
theorem dyadic_continuous_deriv_zero_iff (A : ℝ) :
    (∀ f : ℝ → ℝ, ContinuousAt f 0 → f 0 = 0 →
      Tendsto (fun h : ℝ ↦ (f (2 * h) - A * f h) / h) (𝓝[≠] 0) (𝓝 0) →
        HasDerivAt f 0 0) ↔ |A| ∉ Set.Ioc (1 : ℝ) 2 := by
  refine ⟨fun hall hmem ↦ ?_, fun hnot f hcont hf0 hlim ↦
    dyadic_continuous_hasDerivAt_zero hnot hcont hf0 hlim⟩
  obtain ⟨f, hcont, hf0, hrec, hnot⟩ := dyadic_continuous_counterexample hmem
  exact hnot
    (hall f hcont hf0 (by simp only [hrec, zero_div]; exact tendsto_const_nhds)).differentiableAt

/-- Refutation of the literal un-absed phrasing of the dyadic continuity theorem in the source
(`A ∉ (1, 2]` instead of `|A| ∉ (1, 2]`): witnessed at `A = -3 / 2`. -/
theorem dyadic_continuous_literal_statement_false :
    ¬ (∀ A : ℝ,
      (∀ f : ℝ → ℝ, ContinuousAt f 0 → f 0 = 0 →
        Tendsto (fun h : ℝ ↦ (f (2 * h) - A * f h) / h) (𝓝[≠] 0) (𝓝 0) →
          HasDerivAt f 0 0) ↔ A ∉ Set.Ioc (1 : ℝ) 2) := by
  intro hall
  obtain ⟨f, hcont, hf0, hrec, hnot⟩ :=
    dyadic_continuous_counterexample (by norm_num : |(-3 / 2 : ℝ)| ∈ Set.Ioc (1 : ℝ) 2)
  exact hnot (((hall (-3 / 2)).mpr (by norm_num)) f hcont hf0
    (by simp only [hrec, zero_div]; exact tendsto_const_nhds)).differentiableAt

end DyadicApplication

end Papers.arxiv_2507_11463
