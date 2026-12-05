module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, Michael Griffin, Ken
   Ono, "Some topological genera and Jacobi forms", arXiv:2502.02432,
   https://arxiv.org/abs/2502.02432. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.WeierstrassSigma
public import Papers.arxiv_2502_02432.Defs

import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Exponential Eisenstein Expansion and Coprime-Ray Product of $\sigma_L$

This module provides self-contained proofs (under standard Lean axioms) of the exponential
Eisenstein expansion and positive half-lattice / coprime-ray canonical product representations of
the Weierstrass $\sigma$-function $\sigma_L(z)$ needed in `Papers.arxiv_2502_02432`:

1. **Exponential Eisenstein series expansion**: on every open disk $\lvert z \rvert < r$ avoiding
   nonzero lattice points of $L$, the Eisenstein series
   $\sum_{n=0}^\infty \frac{G_{2n+4}(L)}{2n+4}\,z^{2n+4}$ converges absolutely and represents
   $\sigma_L(z) = z \exp\bigl(-\sum_{n=0}^\infty \frac{G_{2n+4}(L)}{2n+4}\,z^{2n+4}\bigr)$ and
   $z / \sigma_L(z) = \exp\bigl(\sum_{n=0}^\infty \frac{G_{2n+4}(L)}{2n+4}\,z^{2n+4}\bigr)$ for
   $z \neq 0$.
2. **Positive half-lattice quadratic Weierstrass product**: proves locally uniform convergence of
   $\sigma_L(z) = z \prod_{l \in \Lambda_L^+} (1 - z^2 / l^2)\exp(z^2 / l^2)$.
3. **Coprime-ray reciprocal product on $\mathbb{H}$**: factors $z / \sigma_{\Lambda_\tau}(z)$ for
   $z \notin \Lambda_\tau$ over $k \in \mathbb{N}$ ($k + 1 \ge 1$) and the inverse-square ray set
   $\{((m\tau + n)^2)^{-1} : \gcd(m, n) = 1\}$.

## Main declarations

* `Papers.arxiv_2502_02432.summable_norm_G_div_mul_pow`,
  `Papers.arxiv_2502_02432.summable_G_div_mul_pow`,
  `Papers.arxiv_2502_02432.weierstrassSigma_eq_mul_exp_neg_tsum`,
  `Papers.arxiv_2502_02432.div_weierstrassSigma_eq_exp_tsum`: exponential Eisenstein expansion
  of $\sigma_L$ and $z / \sigma_L$ near $0$.
* `Papers.arxiv_2502_02432.weierstrassSigma_eq_mul_tprod_posHalf`: positive half-lattice
  quadratic Weierstrass product of $\sigma_L$.
* `Papers.arxiv_2502_02432.div_weierstrassSigma_eq_tprod_inv_mul_exp_neg_coprime`: reciprocal
  coprime-ray infinite product of $z / \sigma_{\Lambda_\tau}(z)$ on $\mathbb{H}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_02432

open Complex Filter Metric PeriodPair Set Topology
open scoped Real UpperHalfPlane

/-! ### Elementary Bounds for the Genus-1 Weierstrass Factor -/

private lemma isPosHalfPlane_neg_iff {w : ℂ} (hw : w ≠ 0) :
    IsPosHalfPlane (-w) ↔ ¬ IsPosHalfPlane w :=
  ⟨fun h hw' ↦ hw'.not_neg h, fun hnot ↦ (isPosHalfPlane_or_neg hw).resolve_left hnot⟩

private lemma hasDerivAt_weierstrassFactorOne (u : ℂ) :
    HasDerivAt (fun w : ℂ ↦ (1 - w) * cexp w) (-u * cexp u) u := by
  have h1 : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub (1 : ℂ)
  exact (h1.mul (Complex.hasDerivAt_exp u)).congr_deriv (by ring)

private lemma norm_weierstrassFactorOne_sub_one_le {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖(1 - u) * cexp u - 1‖ ≤ 3 * ‖u‖ ^ 2 := by
  have h1 : ‖cexp u - 1‖ ≤ 2 * ‖u‖ := by
    have hb := Complex.exp_bound hu (n := 1) (by norm_num)
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      pow_one, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.factorial_one, mul_one] at hb
    simpa [mul_comm] using hb
  have h2 : ‖cexp u - (1 + u)‖ ≤ ‖u‖ ^ 2 := by
    have hb := Complex.exp_bound hu (n := 2) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at hb
    have hcoeff : ((2 : ℕ).succ : ℝ) / ((2 : ℕ).factorial * (2 : ℕ)) ≤ 1 := by norm_num
    exact hb.trans (mul_le_of_le_one_right (sq_nonneg ‖u‖) hcoeff)
  have hsplit : (1 - u) * cexp u - 1 = (cexp u - (1 + u)) - u * (cexp u - 1) := by ring
  rw [hsplit]
  calc ‖(cexp u - (1 + u)) - u * (cexp u - 1)‖
      ≤ ‖cexp u - (1 + u)‖ + ‖u * (cexp u - 1)‖ := norm_sub_le _ _
    _ = ‖cexp u - (1 + u)‖ + ‖u‖ * ‖cexp u - 1‖ := by rw [norm_mul]
    _ ≤ ‖u‖ ^ 2 + ‖u‖ * (2 * ‖u‖) :=
        add_le_add h2 (mul_le_mul_of_nonneg_left h1 (norm_nonneg u))
    _ = 3 * ‖u‖ ^ 2 := by ring

/-! ### 1. Exponential Eisenstein Series Expansion of $\sigma_L$ Around $0$ -/

private lemma summable_norm_G_mul_pow_on_ball (L : PeriodPair) {r : ℝ} (hr0 : 0 < r)
    (hr : ∀ l : L.lattice, (l : ℂ) ≠ 0 → r ≤ ‖(l : ℂ)‖) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < r) :
    Summable (fun n : ℕ ↦ ‖L.G (2 * n + 4)‖ * ρ ^ (2 * n + 3)) := by
  set ρ₂ : ℝ := (ρ + r) / 2
  have hρ₂_pos : 0 < ρ₂ := by dsimp [ρ₂]; linarith
  have hρ_lt : ρ < ρ₂ := by dsimp [ρ₂]; linarith
  have hρ₂_lt : ρ₂ < r := by dsimp [ρ₂]; linarith
  have hsum₂ : Summable (fun n : ℕ ↦ -(L.G (2 * n + 4) * (ρ₂ : ℂ) ^ (2 * n + 3))) :=
    (L.hasSum_weierstrassZeta_sub_inv hr0 hr
      (z := (ρ₂ : ℂ)) (by simp [abs_of_pos hρ₂_pos, hρ₂_lt])).summable
  have htend := hsum₂.norm.tendsto_atTop_zero
  have hev : ∀ᶠ n : ℕ in atTop, ‖L.G (2 * n + 4)‖ * ρ₂ ^ (2 * n + 3) ≤ 1 := by
    filter_upwards [htend.eventually (gt_mem_nhds zero_lt_one)] with n hn
    have hnorm : ‖-(L.G (2 * n + 4) * (ρ₂ : ℂ) ^ (2 * n + 3))‖ =
        ‖L.G (2 * n + 4)‖ * ρ₂ ^ (2 * n + 3) := by
      rw [norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ₂_pos.le]
    exact (hnorm ▸ hn).le
  have hq_nonneg : 0 ≤ ρ / ρ₂ := div_nonneg hρ0 hρ₂_pos.le
  have hq_lt : ρ / ρ₂ < 1 := (div_lt_one hρ₂_pos).mpr hρ_lt
  refine (summable_geometric_of_lt_one hq_nonneg hq_lt).of_norm_bounded_eventually_nat ?_
  filter_upwards [hev] with n hn
  have hnonneg : 0 ≤ ‖L.G (2 * n + 4)‖ * ρ ^ (2 * n + 3) :=
    mul_nonneg (norm_nonneg _) (pow_nonneg hρ0 _)
  rw [Real.norm_of_nonneg hnonneg]
  have hpow_le : (ρ / ρ₂) ^ (2 * n + 3) ≤ (ρ / ρ₂) ^ n :=
    pow_le_pow_of_le_one hq_nonneg hq_lt.le (by omega)
  have hpow_eq : ρ ^ (2 * n + 3) = ρ₂ ^ (2 * n + 3) * (ρ / ρ₂) ^ (2 * n + 3) := by
    rw [div_pow ρ ρ₂, mul_div_cancel₀ _ (pow_ne_zero _ hρ₂_pos.ne')]
  calc ‖L.G (2 * n + 4)‖ * ρ ^ (2 * n + 3)
      = (‖L.G (2 * n + 4)‖ * ρ₂ ^ (2 * n + 3)) * (ρ / ρ₂) ^ (2 * n + 3) := by
          rw [hpow_eq]; ring
    _ ≤ 1 * (ρ / ρ₂) ^ n := mul_le_mul hn hpow_le (pow_nonneg hq_nonneg _) zero_le_one
    _ = (ρ / ρ₂) ^ n := one_mul _

/-- On any open disk $\lvert z \rvert < r$ avoiding nonzero lattice points of $L$, the Eisenstein
series $\sum_{n=0}^\infty \frac{G_{2n+4}(L)}{2n+4}\,z^{2n+4}$ converges absolutely. -/
theorem summable_norm_G_div_mul_pow (L : PeriodPair) {r : ℝ} (hr0 : 0 < r)
    (hr : ∀ l : L.lattice, (l : ℂ) ≠ 0 → r ≤ ‖(l : ℂ)‖) {z : ℂ} (hz : ‖z‖ < r) :
    Summable (fun n : ℕ ↦ ‖L.G (2 * n + 4) / (2 * n + 4 : ℂ) * z ^ (2 * n + 4)‖) := by
  have hu := summable_norm_G_mul_pow_on_ball L hr0 hr (norm_nonneg z) hz
  refine (hu.mul_right ‖z‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  have hden : (1 : ℝ) ≤ (2 * n + 4 : ℝ) := by norm_cast; omega
  have hcast : ‖(2 * (n : ℂ) + 4 : ℂ)‖ = (2 * n + 4 : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_mul] using (Complex.norm_natCast (2 * n + 4))
  rw [norm_mul, norm_div, hcast, norm_pow, pow_succ ‖z‖ (2 * n + 3), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_self (norm_nonneg _) hden)
      (pow_nonneg (norm_nonneg z) _))
    (norm_nonneg z)

/-- On any open disk $\lvert z \rvert < r$ avoiding nonzero lattice points of $L$, the series
$\sum_{n=0}^\infty \frac{G_{2n+4}(L)}{2n+4}\,z^{2n+4}$ is summable in $\mathbb{C}$. -/
theorem summable_G_div_mul_pow (L : PeriodPair) {r : ℝ} (hr0 : 0 < r)
    (hr : ∀ l : L.lattice, (l : ℂ) ≠ 0 → r ≤ ‖(l : ℂ)‖) {z : ℂ} (hz : ‖z‖ < r) :
    Summable (fun n : ℕ ↦ L.G (2 * n + 4) / (2 * n + 4 : ℂ) * z ^ (2 * n + 4)) :=
  (summable_norm_G_div_mul_pow L hr0 hr hz).of_norm

private lemma hasDerivAt_G_div_mul_pow_term (L : PeriodPair) (n : ℕ) (w : ℂ) :
    HasDerivAt (fun y : ℂ ↦ L.G (2 * n + 4) / (2 * n + 4 : ℂ) * y ^ (2 * n + 4))
      (L.G (2 * n + 4) * w ^ (2 * n + 3)) w := by
  have hne : (2 * (n : ℂ) + 4 : ℂ) ≠ 0 := by norm_cast
  convert ((hasDerivAt_pow (2 * n + 4) w).const_mul (L.G (2 * n + 4) / (2 * n + 4 : ℂ))) using 1
  have hcast : ((2 * n + 4 : ℕ) : ℂ) = 2 * (n : ℂ) + 4 := by push_cast; rfl
  rw [show 2 * n + 4 - 1 = 2 * n + 3 by omega, hcast]
  field_simp [hne]

private lemma hasDerivAt_tsum_G_div_mul_pow (L : PeriodPair) {r : ℝ} (hr0 : 0 < r)
    (hr : ∀ l : L.lattice, (l : ℂ) ≠ 0 → r ≤ ‖(l : ℂ)‖) {z : ℂ} (hz : ‖z‖ < r) :
    HasDerivAt (fun w : ℂ ↦ ∑' n : ℕ, L.G (2 * n + 4) / (2 * n + 4 : ℂ) * w ^ (2 * n + 4))
      (∑' n : ℕ, L.G (2 * n + 4) * z ^ (2 * n + 3)) z := by
  set ρ : ℝ := (‖z‖ + r) / 2
  have hρ0 : 0 < ρ := by dsimp [ρ]; linarith [norm_nonneg z]
  have hzρ : ‖z‖ < ρ := by dsimp [ρ]; linarith
  have hρr : ρ < r := by dsimp [ρ]; linarith
  have hu := summable_norm_G_mul_pow_on_ball L hr0 hr hρ0.le hρr
  refine hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℂ) ρ) hu isOpen_ball
    (convex_ball (0 : ℂ) ρ).isPreconnected
    (fun n y _ ↦ hasDerivAt_G_div_mul_pow_term L n y)
    (fun n y hy ↦ ?_) (mem_ball_self hρ0) ?_ (by simpa using hzρ)
  · have hy_le : ‖y‖ ≤ ρ := (mem_ball_zero_iff.mp hy).le
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy_le _) (norm_nonneg _)
  · simp [zero_pow (by omega : 2 * _ + 4 ≠ 0)]

private lemma deriv_dslope_weierstrassSigma_zero (L : PeriodPair) :
    deriv (dslope L.weierstrassSigma 0) 0 = 0 := by
  let s : ℂ → ℂ := dslope L.weierstrassSigma 0
  have hs_diff : DifferentiableAt ℂ s 0 :=
    ((L.analyticAt_weierstrassSigma 0).dslope 0).differentiableAt
  have heven : ∀ w : ℂ, s (-w) = s w := fun w ↦ by
    by_cases hw : w = 0
    · simp [hw]
    · have hnw : -w ≠ 0 := neg_ne_zero.mpr hw
      simp only [s, dslope_of_ne _ hnw, dslope_of_ne _ hw, slope_def_field,
        L.weierstrassSigma_zero, sub_zero, L.weierstrassSigma_neg, neg_div_neg_eq]
  have hd1 : HasDerivAt (fun w ↦ s (-w)) (-deriv s 0) 0 := by
    simpa only [Function.comp_def, mul_neg, mul_one] using
      hs_diff.hasDerivAt.comp_of_eq (0 : ℂ) (hasDerivAt_neg (0 : ℂ)) neg_zero.symm
  have hd2 : HasDerivAt (fun w ↦ s (-w)) (deriv s 0) 0 :=
    hs_diff.hasDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall heven)
  exact CharZero.eq_neg_self_iff.mp (hd2.unique hd1)

private lemma dslope_weierstrassSigma_zero_eq_exp_neg_tsum (L : PeriodPair) {r : ℝ} (hr0 : 0 < r)
    (hr : ∀ l : L.lattice, (l : ℂ) ≠ 0 → r ≤ ‖(l : ℂ)‖) {z : ℂ} (hz : ‖z‖ < r) :
    dslope L.weierstrassSigma 0 z =
      cexp (-∑' n : ℕ, L.G (2 * n + 4) / (2 * n + 4 : ℂ) * z ^ (2 * n + 4)) := by
  let s : ℂ → ℂ := dslope L.weierstrassSigma 0
  let g : ℂ → ℂ := fun w ↦ ∑' n : ℕ, L.G (2 * n + 4) / (2 * n + 4 : ℂ) * w ^ (2 * n + 4)
  let q : ℂ → ℂ := fun w ↦ s w * cexp (g w)
  have hs_diff : Differentiable ℂ s := fun w ↦
    ((L.analyticAt_weierstrassSigma w).dslope 0).differentiableAt
  have hs0 : s 0 = 1 := by dsimp [s]; rw [dslope_same, L.deriv_weierstrassSigma_zero]
  have hfac : ∀ w : ℂ, L.weierstrassSigma w = w * s w := fun w ↦ by
    simpa [s, L.weierstrassSigma_zero] using (sub_smul_dslope L.weierstrassSigma 0 w).symm
  have hq_deriv : ∀ w ∈ Metric.ball (0 : ℂ) r, HasDerivAt q 0 w := fun w hw ↦ by
    have hw_lt : ‖w‖ < r := mem_ball_zero_iff.mp hw
    have hg_w : HasDerivAt g (∑' n : ℕ, L.G (2 * n + 4) * w ^ (2 * n + 3)) w :=
      hasDerivAt_tsum_G_div_mul_pow L hr0 hr hw_lt
    have hprod : HasDerivAt q
        (deriv s w * cexp (g w) +
          s w * (cexp (g w) * ∑' n : ℕ, L.G (2 * n + 4) * w ^ (2 * n + 3)))
        w := (hs_diff w).hasDerivAt.mul hg_w.cexp
    refine hprod.congr_deriv ?_
    by_cases hw0 : w = 0
    · subst hw0
      have hds0 : deriv s 0 = 0 := deriv_dslope_weierstrassSigma_zero L
      have htsum0 : (∑' n : ℕ, L.G (2 * n + 4) * (0 : ℂ) ^ (2 * n + 3)) = 0 := by
        simp [zero_pow (by omega : 2 * _ + 3 ≠ 0)]
      rw [hds0, htsum0, zero_mul, mul_zero, mul_zero, add_zero]
    · have hnotMem : w ∉ L.lattice := fun hmem ↦
        not_lt_of_ge (hr ⟨w, hmem⟩ hw0) hw_lt
      have hσ_ne : L.weierstrassSigma w ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff w).mp hnotMem
      have hsw_ne : s w ≠ 0 := fun h0 ↦ hσ_ne (by rw [hfac w, h0, mul_zero])
      have hd_fac : deriv L.weierstrassSigma w = s w + w * deriv s w := by
        have hd : HasDerivAt (fun y ↦ y * s y) (1 * s w + w * deriv s w) w :=
          (hasDerivAt_id w).mul (hs_diff w).hasDerivAt
        rw [one_mul] at hd
        exact (L.differentiable_weierstrassSigma w).hasDerivAt.unique
          (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall hfac))
      have hlog : deriv s w / s w = L.weierstrassZeta w - 1 / w := by
        have hdiv := L.hasDerivAt_weierstrassSigma_div hnotMem
        rw [hd_fac, hfac w] at hdiv
        have hsplit : (s w + w * deriv s w) / (w * s w) = 1 / w + deriv s w / s w := by
          field_simp [hw0, hsw_ne]
        linear_combination hdiv - hsplit
      have hζ : L.weierstrassZeta w - 1 / w = -∑' n : ℕ, L.G (2 * n + 4) * w ^ (2 * n + 3) := by
        rw [← (L.hasSum_weierstrassZeta_sub_inv hr0 hr hw_lt).tsum_eq, tsum_neg]
      have hds : deriv s w = -s w * ∑' n : ℕ, L.G (2 * n + 4) * w ^ (2 * n + 3) := by
        rw [hζ] at hlog
        exact (div_eq_iff hsw_ne).mp hlog |>.trans (by ring)
      rw [hds]
      ring
  have hq_const : q z = q 0 :=
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected
      (fun w hw ↦ (hq_deriv w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hq_deriv w hw).deriv) (mem_ball_zero_iff.mpr hz) (mem_ball_self hr0)
  have hg0 : g 0 = 0 := by simp [g, zero_pow (by omega : 2 * _ + 4 ≠ 0)]
  have hq0 : q 0 = 1 := by simp [q, hs0, hg0]
  have hmul : s z * cexp (g z) = 1 := hq_const.trans hq0
  calc s z = s z * cexp (g z) * cexp (-g z) := by
        rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    _ = cexp (-g z) := by rw [hmul, one_mul]

/-- **Exponential Eisenstein series expansion of $\sigma_L$**: on any open disk
$\lvert z \rvert < r$ avoiding nonzero lattice points of $L$,
$\sigma_L(z) = z \exp\bigl(-\sum_{n=0}^\infty \frac{G_{2n+4}(L)}{2n+4}\,z^{2n+4}\bigr)$. -/
theorem weierstrassSigma_eq_mul_exp_neg_tsum (L : PeriodPair) {r : ℝ} (hr0 : 0 < r)
    (hr : ∀ l : L.lattice, (l : ℂ) ≠ 0 → r ≤ ‖(l : ℂ)‖) {z : ℂ} (hz : ‖z‖ < r) :
    L.weierstrassSigma z =
      z * cexp (-∑' n : ℕ, L.G (2 * n + 4) / (2 * n + 4 : ℂ) * z ^ (2 * n + 4)) := by
  have hfac : L.weierstrassSigma z = z * dslope L.weierstrassSigma 0 z := by
    simpa [L.weierstrassSigma_zero] using (sub_smul_dslope L.weierstrassSigma 0 z).symm
  rw [hfac, dslope_weierstrassSigma_zero_eq_exp_neg_tsum L hr0 hr hz]

/-- **Reciprocal exponential Eisenstein expansion of $z / \sigma_L(z)$**: for
$0 < \lvert z \rvert < r$ with $r \le \inf_{l \in \Lambda_L \setminus \{0\}} \lvert l \rvert$,
$z / \sigma_L(z) = \exp\bigl(\sum_{n=0}^\infty \frac{G_{2n+4}(L)}{2n+4}\,z^{2n+4}\bigr)$. -/
theorem div_weierstrassSigma_eq_exp_tsum (L : PeriodPair) {r : ℝ} (hr0 : 0 < r)
    (hr : ∀ l : L.lattice, (l : ℂ) ≠ 0 → r ≤ ‖(l : ℂ)‖) {z : ℂ} (hz : ‖z‖ < r) (hz0 : z ≠ 0) :
    z / L.weierstrassSigma z =
      cexp (∑' n : ℕ, L.G (2 * n + 4) / (2 * n + 4 : ℂ) * z ^ (2 * n + 4)) := by
  rw [weierstrassSigma_eq_mul_exp_neg_tsum L hr0 hr hz, Complex.exp_neg]
  field_simp [hz0, Complex.exp_ne_zero _]

/-! ### 2. Positive Half-Lattice Quadratic Weierstrass Product of $\sigma_L$ -/

private def latticeDecompEquiv (L : PeriodPair) :
    Unit ⊕ ({l : L.lattice // IsPosHalfPlane (l : ℂ)} ⊕
      {l : L.lattice // IsPosHalfPlane (l : ℂ)}) ≃ L.lattice := by
  classical
  refine
    { toFun := fun x ↦ match x with
        | .inl () => 0
        | .inr (.inl l) => l.1
        | .inr (.inr l) => -l.1
      invFun := fun w ↦
        if hw0 : (w : ℂ) = 0 then .inl ()
        else if hw : IsPosHalfPlane (w : ℂ) then .inr (.inl ⟨w, hw⟩)
        else .inr (.inr ⟨-w, (isPosHalfPlane_neg_iff hw0).mpr hw⟩)
      left_inv := fun x ↦ ?_
      right_inv := fun w ↦ ?_ }
  · rcases x with ⟨⟩ | (l | l)
    · simp
    · simp [l.2.ne_zero, l.2]
    · simp [l.2.ne_zero, l.2.not_neg]
  · by_cases hw0 : (w : ℂ) = 0
    · simp only [hw0, ↓reduceDIte]
      exact Subtype.ext hw0.symm
    · by_cases hw : IsPosHalfPlane (w : ℂ)
      · simp [hw0, hw]
      · simp [hw0, hw]

private lemma eventually_cofinite_le_norm_lattice (L : PeriodPair) (C : ℝ) :
    ∀ᶠ l : L.lattice in cofinite, C ≤ ‖(l : ℂ)‖ := by
  let B : ℝ := max C 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hsum : Summable (fun l : L.lattice ↦ ‖(l : ℂ)‖ ^ (-3 : ℝ)) := by
    simpa using ZLattice.summable_norm_rpow L.lattice (-3 : ℝ) (by simp; norm_num)
  have h0_fin : ∀ᶠ l : L.lattice in cofinite, l ≠ 0 := by simp [eventually_cofinite]
  filter_upwards [hsum.tendsto_cofinite_zero.eventually (gt_mem_nhds
    (Real.rpow_pos_of_pos hB_pos (-3 : ℝ))), h0_fin] with l hlt hne
  have hl0 : (l : ℂ) ≠ 0 := fun h ↦ hne (Subtype.ext h)
  have hl_pos : 0 < ‖(l : ℂ)‖ := norm_pos_iff.mpr hl0
  have hB_le : B ≤ ‖(l : ℂ)‖ := by
    by_contra! hlt'
    exact not_le_of_gt hlt (Real.rpow_le_rpow_of_nonpos hl_pos hlt'.le (by norm_num))
  exact (le_max_left C 1).trans hB_le

private lemma norm_quadFactor_sub_one_le {z w : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R)
    (hw : R ≤ ‖w‖) (hw0 : w ≠ 0) :
    ‖(1 - z ^ 2 / w ^ 2) * cexp (z ^ 2 / w ^ 2) - 1‖ ≤ 3 * R ^ 4 * ‖w‖ ^ (-4 : ℝ) := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hu : ‖z ^ 2 / w ^ 2‖ ≤ 1 := by
    rw [norm_div, norm_pow, norm_pow, div_le_one (pow_pos hw_pos 2)]
    exact pow_le_pow_left₀ (norm_nonneg z) (hz.trans hw) 2
  have h1 := norm_weierstrassFactorOne_sub_one_le hu
  refine h1.trans ?_
  rw [norm_div, norm_pow, norm_pow, div_pow, ← pow_mul, ← pow_mul]
  have hrpow : (‖w‖ ^ 4)⁻¹ = ‖w‖ ^ (-4 : ℝ) := by
    rw [show (-4 : ℝ) = ((-4 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_ofNat]
  calc 3 * (‖z‖ ^ 4 / ‖w‖ ^ 4)
      ≤ 3 * (R ^ 4 / ‖w‖ ^ 4) := by gcongr
    _ = 3 * R ^ 4 * (‖w‖ ^ 4)⁻¹ := by ring
    _ = 3 * R ^ 4 * ‖w‖ ^ (-4 : ℝ) := by rw [hrpow]

private lemma summable_norm_weierstrassFactor_posHalf (L : PeriodPair) (z : ℂ) :
    Summable (fun l : {l : L.lattice // IsPosHalfPlane (l : ℂ)} ↦
      ‖(1 - z ^ 2 / (l : ℂ) ^ 2) * cexp (z ^ 2 / (l : ℂ) ^ 2) - 1‖) := by
  have hu_lat : Summable (fun l : L.lattice ↦ 3 * ‖z‖ ^ 4 * ‖(l : ℂ)‖ ^ (-4 : ℝ)) := by
    simpa using (ZLattice.summable_norm_rpow L.lattice (-4 : ℝ) (by simp; norm_num)).mul_left
      (3 * ‖z‖ ^ 4)
  have hu : Summable (fun l : {l : L.lattice // IsPosHalfPlane (l : ℂ)} ↦
      3 * ‖z‖ ^ 4 * ‖(l : ℂ)‖ ^ (-4 : ℝ)) :=
    hu_lat.comp_injective Subtype.coe_injective
  have hev : ∀ᶠ l : {l : L.lattice // IsPosHalfPlane (l : ℂ)} in cofinite,
      ‖z‖ ≤ ‖(l : ℂ)‖ :=
    Subtype.coe_injective.tendsto_cofinite.eventually (eventually_cofinite_le_norm_lattice L ‖z‖)
  refine hu.of_norm_bounded_eventually ?_
  filter_upwards [hev] with l hl
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact norm_quadFactor_sub_one_le le_rfl hl l.2.ne_zero

private lemma hasProdLocallyUniformlyOn_posHalf_tprod (L : PeriodPair) :
    HasProdLocallyUniformlyOn
      (fun (l : {l : L.lattice // IsPosHalfPlane (l : ℂ)}) (z : ℂ) ↦
        (1 - z ^ 2 / (l : ℂ) ^ 2) * cexp (z ^ 2 / (l : ℂ) ^ 2))
      (fun z ↦ ∏' l : {l : L.lattice // IsPosHalfPlane (l : ℂ)},
        (1 - z ^ 2 / (l : ℂ) ^ 2) * cexp (z ^ 2 / (l : ℂ) ^ 2))
      Set.univ := by
  let S := {l : L.lattice // IsPosHalfPlane (l : ℂ)}
  let F : S → ℂ → ℂ := fun l z ↦ (1 - z ^ 2 / (l : ℂ) ^ 2) * cexp (z ^ 2 / (l : ℂ) ^ 2)
  refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun K _ hK ↦ ?_
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 0
  have hKR : ∀ z ∈ K, ‖z‖ ≤ R := fun z hz ↦ by
    have hd : dist z 0 ≤ R₀ := mem_closedBall.mp (hR₀ hz)
    rw [dist_zero_right] at hd
    exact hd.trans (le_max_left R₀ 0)
  have hu : Summable (fun l : S ↦ 3 * R ^ 4 * ‖(l : ℂ)‖ ^ (-4 : ℝ)) := by
    have hu_lat : Summable (fun l : L.lattice ↦ 3 * R ^ 4 * ‖(l : ℂ)‖ ^ (-4 : ℝ)) := by
      simpa using (ZLattice.summable_norm_rpow L.lattice (-4 : ℝ) (by simp; norm_num)).mul_left
        (3 * R ^ 4)
    exact hu_lat.comp_injective Subtype.coe_injective
  have hev : ∀ᶠ l : S in cofinite, ∀ z ∈ K, ‖F l z - 1‖ ≤ 3 * R ^ 4 * ‖(l : ℂ)‖ ^ (-4 : ℝ) :=
    (Subtype.coe_injective.tendsto_cofinite.eventually
      (eventually_cofinite_le_norm_lattice L R)).mono fun l hl z hz ↦
        norm_quadFactor_sub_one_le (hKR z hz) hl l.2.ne_zero
  have hcts : ∀ l : S, ContinuousOn (fun z ↦ F l z - 1) K := fun l ↦ by
    dsimp [F]
    fun_prop
  have hp := Summable.hasProdUniformlyOn_one_add hK hu hev hcts
  have h1 : (fun (l : S) z ↦ 1 + (F l z - 1)) = F := by ext l z; simp
  have h2 : (fun z ↦ ∏' l : S, (1 + (F l z - 1))) = fun z ↦ ∏' l : S, F l z := by
    ext z; simp
  rwa [h1, h2] at hp

private lemma logDeriv_quadFactor_eq_zeta_pair {z w : ℂ} (hw0 : w ≠ 0) (hsub : z ≠ w)
    (hadd : z ≠ -w) :
    logDeriv (fun y : ℂ ↦ (1 - y ^ 2 / w ^ 2) * cexp (y ^ 2 / w ^ 2)) z =
      (1 / (z - w) + 1 / w + z / w ^ 2) + (1 / (z - -w) + 1 / -w + z / (-w) ^ 2) := by
  have hcomp : HasDerivAt (fun y : ℂ ↦ (1 - y ^ 2 / w ^ 2) * cexp (y ^ 2 / w ^ 2))
      (-(z ^ 2 / w ^ 2) * cexp (z ^ 2 / w ^ 2) * (2 * z / w ^ 2)) z := by
    have hinner : HasDerivAt (fun y : ℂ ↦ y ^ 2 / w ^ 2) (2 * z / w ^ 2) z := by
      simpa using (hasDerivAt_pow 2 z).div_const (w ^ 2)
    exact (hasDerivAt_weierstrassFactorOne (z ^ 2 / w ^ 2)).comp z hinner
  rw [logDeriv_apply, hcomp.deriv]
  have hzw1 : z - w ≠ 0 := sub_ne_zero.mpr hsub
  have hzw2 : z + w ≠ 0 := fun h0 ↦ hadd (eq_neg_of_add_eq_zero_left h0)
  have hfac : 1 - z ^ 2 / w ^ 2 = -((z - w) * (z + w)) / w ^ 2 := by
    field_simp [hw0]
    ring
  have hexp : cexp (z ^ 2 / w ^ 2) ≠ 0 := Complex.exp_ne_zero _
  rw [hfac, sub_neg_eq_add]
  field_simp [hw0, hzw1, hzw2, hexp]
  ring

private lemma tprod_posHalf_eq_dslope_weierstrassSigma (L : PeriodPair) (z : ℂ) :
    (∏' l : {l : L.lattice // IsPosHalfPlane (l : ℂ)},
      (1 - z ^ 2 / (l : ℂ) ^ 2) * cexp (z ^ 2 / (l : ℂ) ^ 2)) =
        dslope L.weierstrassSigma 0 z := by
  let S := {l : L.lattice // IsPosHalfPlane (l : ℂ)}
  let F : S → ℂ → ℂ := fun l w ↦ (1 - w ^ 2 / (l : ℂ) ^ 2) * cexp (w ^ 2 / (l : ℂ) ^ 2)
  let Q : ℂ → ℂ := fun w ↦ ∏' l : S, F l w
  have hF_diff : ∀ l : S, Differentiable ℂ (F l) := fun l ↦ by dsimp [F]; fun_prop
  have hQ_loc := hasProdLocallyUniformlyOn_posHalf_tprod L
  have hQ_diff : Differentiable ℂ Q :=
    differentiableOn_univ.mp <| hQ_loc.differentiableOn
      (Filter.Eventually.of_forall fun _ ↦
        (Differentiable.fun_finsetProd fun l _ ↦ hF_diff l).differentiableOn) isOpen_univ
  have hQ0 : Q 0 = 1 := by dsimp only [Q, F]; simp [sq]
  let P : ℂ → ℂ := fun w ↦ w * Q w
  have hP_diff : Differentiable ℂ P := differentiable_id.mul hQ_diff
  have hP_deriv0 : HasDerivAt P 1 0 := by
    have hd0 : HasDerivAt P (1 * Q 0 + 0 * deriv Q 0) 0 :=
      (hasDerivAt_id (0 : ℂ)).mul (hQ_diff 0).hasDerivAt
    exact hd0.congr_deriv (by rw [hQ0]; ring)
  let U : Set ℂ := (L.lattice : Set ℂ)ᶜ
  have hU_open : IsOpen U := L.isClosed_lattice.isOpen_compl
  have hU_conn : IsConnected U :=
    Set.Countable.isConnected_compl_of_one_lt_rank (by simp) L.countable_lattice
  have hP_ode : ∀ w ∈ U, HasDerivAt P (L.weierstrassZeta w * P w) w := fun w hw ↦ by
    have hw_not : w ∉ L.lattice := hw
    have hw0 : w ≠ 0 := fun h0 ↦ hw_not (h0 ▸ L.lattice.zero_mem)
    have hFl_ne : ∀ l : S, F l w ≠ 0 := fun l h0 ↦ by
      dsimp [F] at h0
      rcases mul_eq_zero.mp h0 with hlin | hexp
      · have hsq : w ^ 2 = (l : ℂ) ^ 2 :=
          (div_eq_one_iff_eq (pow_ne_zero 2 l.2.ne_zero)).mp (sub_eq_zero.mp hlin).symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
        · exact hw_not l.1.2
        · exact hw_not (L.lattice.neg_mem l.1.2)
      · exact Complex.exp_ne_zero _ hexp
    have hQw_ne : Q w ≠ 0 := by
      simpa [Q, F] using tprod_one_add_ne_zero_of_summable
        (fun l ↦ by simpa [F] using hFl_ne l) (summable_norm_weierstrassFactor_posHalf L w)
    let ζTerm : ℂ → ℂ := fun u ↦ 1 / (w - u) + 1 / u + w / u ^ 2
    have hζ_sum : Summable (fun l : L.lattice ↦ ζTerm (l : ℂ)) :=
      (L.hasSum_weierstrassZeta w).summable
    have hsum_pos : Summable (fun l : S ↦ ζTerm (l : ℂ)) :=
      hζ_sum.comp_injective Subtype.coe_injective
    have hinj_neg : Function.Injective (fun l : S ↦ -l.1) := fun a b hab ↦
      Subtype.ext (neg_inj.mp hab)
    have hsum_neg : Summable (fun l : S ↦ ζTerm (-(l : ℂ))) :=
      (hζ_sum.comp_injective hinj_neg).congr fun _ ↦ rfl
    have hlog_eq : ∀ l : S, logDeriv (F l) w = ζTerm (l : ℂ) + ζTerm (-(l : ℂ)) := fun l ↦
      logDeriv_quadFactor_eq_zeta_pair l.2.ne_zero
        (fun h ↦ hw_not (h ▸ l.1.2)) (fun h ↦ hw_not (h ▸ L.lattice.neg_mem l.1.2))
    have hlog_sum : Summable (fun l : S ↦ logDeriv (F l) w) :=
      (hsum_pos.add hsum_neg).congr fun l ↦ (hlog_eq l).symm
    have hQ_unif : MultipliableLocallyUniformlyOn F U :=
      ⟨Q, hQ_loc.mono (subset_univ U)⟩
    have hlogDeriv_Q : logDeriv Q w = ∑' l : S, logDeriv (F l) w :=
      logDeriv_tprod_eq_tsum hU_open hw hFl_ne (fun l ↦ (hF_diff l).differentiableOn)
        hlog_sum hQ_unif hQw_ne
    have hζ_decomp : L.weierstrassZeta w = 1 / w + logDeriv Q w := by
      let G : Unit ⊕ (S ⊕ S) → ℂ := fun x ↦ ζTerm (latticeDecompEquiv L x : ℂ)
      have htsum : L.weierstrassZeta w = ∑' x, G x := by
        rw [← (L.hasSum_weierstrassZeta w).tsum_eq]
        exact ((latticeDecompEquiv L).tsum_eq (fun l : L.lattice ↦ ζTerm (l : ℂ))).symm
      have hG_inl : Summable (G ∘ Sum.inl) := Summable.of_finite
      have hG_pos : Summable ((G ∘ Sum.inr) ∘ Sum.inl) := hsum_pos.congr fun _ ↦ rfl
      have hG_neg : Summable ((G ∘ Sum.inr) ∘ Sum.inr) := hsum_neg.congr fun _ ↦ rfl
      have hG_inr : Summable (G ∘ Sum.inr) := Summable.sum _ hG_pos hG_neg
      have hsplit : (∑' i : S ⊕ S, G (.inr i)) =
          (∑' l : S, G (.inr (.inl l))) + (∑' l : S, G (.inr (.inr l))) :=
        hG_pos.tsum_sum hG_neg
      rw [htsum, hG_inl.tsum_sum hG_inr, hsplit]
      have h0 : (∑' u : Unit, G (.inl u)) = 1 / w := by
        dsimp only [G, ζTerm]
        have hz0 : (latticeDecompEquiv L (.inl ()) : ℂ) = 0 := rfl
        simp [hz0]
      have hpair : (∑' l : S, G (.inr (.inl l))) + (∑' l : S, G (.inr (.inr l))) =
          ∑' l : S, logDeriv (F l) w := by
        have hadd : (∑' l : S, G (.inr (.inl l))) + (∑' l : S, G (.inr (.inr l))) =
            ∑' l : S, (G (.inr (.inl l)) + G (.inr (.inr l))) := (hG_pos.tsum_add hG_neg).symm
        rw [hadd]
        exact tsum_congr fun l ↦ (hlog_eq l).symm
      rw [h0, hpair, hlogDeriv_Q]
    have hdP : HasDerivAt P (1 * Q w + w * deriv Q w) w :=
      (hasDerivAt_id w).mul (hQ_diff w).hasDerivAt
    refine hdP.congr_deriv ?_
    rw [hζ_decomp, logDeriv_apply]
    dsimp [P]
    field_simp [hw0, hQw_ne]
  let q : ℂ → ℂ := fun w ↦ P w / L.weierstrassSigma w
  have hq_deriv : ∀ w ∈ U, HasDerivAt q 0 w := fun w hw ↦ by
    have hσ : L.weierstrassSigma w ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff w).mp hw
    convert (hP_ode w hw).div (L.hasDerivAt_weierstrassSigma_of_notMem_lattice hw) hσ using 1
    field_simp [hσ]
    ring
  obtain ⟨z₀, hz₀⟩ := hU_conn.nonempty
  set c : ℂ := q z₀
  have hq_const : ∀ w ∈ U, q w = c := fun w hw ↦
    hU_open.is_const_of_deriv_eq_zero hU_conn.isPreconnected
      (fun y hy ↦ (hq_deriv y hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ (hq_deriv y hy).deriv) hw hz₀
  have hoff : ∀ w ∈ U, P w = c * L.weierstrassSigma w := fun w hw ↦ by
    have hσ : L.weierstrassSigma w ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff w).mp hw
    exact (div_eq_iff hσ).mp (hq_const w hw)
  have hall : ∀ w : ℂ, P w = c * L.weierstrassSigma w := fun w ↦
    congrFun (hP_diff.continuous.ext_on (L.countable_lattice.dense_compl ℂ)
      (continuous_const.mul L.continuous_weierstrassSigma) hoff) w
  have hc1 : c = 1 := by
    have h1 : HasDerivAt (fun w ↦ c * L.weierstrassSigma w) (c * 1) 0 :=
      L.hasDerivAt_weierstrassSigma_zero.const_mul c
    have h2 : HasDerivAt (fun w ↦ c * L.weierstrassSigma w) 1 0 :=
      hP_deriv0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ (hall w).symm)
    simpa only [mul_one] using h1.unique h2
  change Q z = dslope L.weierstrassSigma 0 z
  by_cases hz : z = 0
  · subst hz
    rw [hQ0, dslope_same, L.deriv_weierstrassSigma_zero]
  · have hPz : z * Q z = z * dslope L.weierstrassSigma 0 z := by
      have h1 := hall z
      rw [hc1, one_mul] at h1
      have hfac : L.weierstrassSigma z = z * dslope L.weierstrassSigma 0 z := by
        simpa [L.weierstrassSigma_zero] using (sub_smul_dslope L.weierstrassSigma 0 z).symm
      exact h1.trans hfac
    exact mul_left_cancel₀ hz hPz

/-- **Positive half-lattice canonical Weierstrass product of $\sigma_L$**: for every period pair
$L$ and every $z \in \mathbb{C}$,
$\sigma_L(z) = z \prod_{l \in \Lambda_L^+} (1 - z^2 / l^2)\exp(z^2 / l^2)$. -/
theorem weierstrassSigma_eq_mul_tprod_posHalf (L : PeriodPair) (z : ℂ) :
    L.weierstrassSigma z =
      z * ∏' l : {l : L.lattice // IsPosHalfPlane (l : ℂ)},
        (1 - z ^ 2 / (l : ℂ) ^ 2) * cexp (z ^ 2 / (l : ℂ) ^ 2) := by
  have hfac : L.weierstrassSigma z = z * dslope L.weierstrassSigma 0 z := by
    simpa [L.weierstrassSigma_zero] using (sub_smul_dslope L.weierstrassSigma 0 z).symm
  rw [hfac, tprod_posHalf_eq_dslope_weierstrassSigma L z]

/-! ### 3. Coprime-Ray Double-Product Factorization on $\mathbb{H}$ -/

private lemma latticeEquivProd_gcd_ne_zero (τ : ℍ)
    (l : {l : τ.periodPair.lattice // IsPosHalfPlane (l : ℂ)}) :
    (τ.periodPair.latticeEquivProd l.1).1.gcd (τ.periodPair.latticeEquivProd l.1).2 ≠ 0 := by
  intro hg0
  obtain ⟨ha0, hb0⟩ := Int.gcd_eq_zero_iff.mp hg0
  have hl_eq : ((τ.periodPair.latticeEquivProd l.1).1 : ℂ) * (τ : ℂ) +
      (τ.periodPair.latticeEquivProd l.1).2 = (l.1 : ℂ) := by
    simpa using (τ.periodPair.latticeEquiv_symm_apply _).symm.trans
      (congrArg Subtype.val (τ.periodPair.latticeEquivProd.symm_apply_apply l.1))
  apply l.2.ne_zero
  rw [← hl_eq, ha0, hb0]
  simp

private def coprimePosHalfEquiv (τ : ℍ) :
    ℕ × PosCoprime τ ≃ {l : τ.periodPair.lattice // IsPosHalfPlane (l : ℂ)} where
  toFun q :=
    let d : ℤ := (q.1 : ℤ) + 1
    ⟨τ.periodPair.latticeEquivProd.symm (d * q.2.1.1, d * q.2.1.2), by
      have hcoe : (τ.periodPair.latticeEquivProd.symm (d * q.2.1.1, d * q.2.1.2) : ℂ) =
          (((q.1 : ℝ) + 1 : ℝ) : ℂ) * ((q.2.1.1 : ℂ) * (τ : ℂ) + q.2.1.2) := by
        rw [τ.periodPair.latticeEquiv_symm_apply]
        simp only [d, UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one]
        push_cast; ring
      rw [hcoe, isPosHalfPlane_pos_mul (by positivity)]
      exact q.2.2.2⟩
  invFun l :=
    let ab := τ.periodPair.latticeEquivProd l.1
    let g : ℕ := ab.1.gcd ab.2
    have hg_pos : 0 < g := Nat.pos_of_ne_zero (latticeEquivProd_gcd_ne_zero τ l)
    have hmul_a : (g : ℤ) * (ab.1 / (g : ℤ)) = ab.1 :=
      Int.mul_ediv_cancel' (Int.gcd_dvd_left ab.1 ab.2)
    have hmul_b : (g : ℤ) * (ab.2 / (g : ℤ)) = ab.2 :=
      Int.mul_ediv_cancel' (Int.gcd_dvd_right ab.1 ab.2)
    ⟨g - 1, ⟨(ab.1 / (g : ℤ), ab.2 / (g : ℤ)), by
      have hgcd : ((g : ℤ) * (ab.1 / (g : ℤ))).gcd ((g : ℤ) * (ab.2 / (g : ℤ))) = g := by
        rw [hmul_a, hmul_b]
      rw [Int.gcd_mul_left, Int.natAbs_natCast] at hgcd
      exact Nat.eq_of_mul_eq_mul_left hg_pos (hgcd.trans (mul_one g).symm), by
      have hl_eq : (ab.1 : ℂ) * (τ : ℂ) + ab.2 = (l.1 : ℂ) := by
        simpa [ab] using (τ.periodPair.latticeEquiv_symm_apply ab).symm.trans
          (congrArg Subtype.val (τ.periodPair.latticeEquivProd.symm_apply_apply l.1))
      have hscale : (((g : ℝ) : ℂ) *
          (((ab.1 / (g : ℤ) : ℤ) : ℂ) * (τ : ℂ) + ((ab.2 / (g : ℤ) : ℤ) : ℂ))) = (l.1 : ℂ) := by
        calc (((g : ℝ) : ℂ) *
              (((ab.1 / (g : ℤ) : ℤ) : ℂ) * (τ : ℂ) + ((ab.2 / (g : ℤ) : ℤ) : ℂ)))
            = (((g : ℤ) * (ab.1 / (g : ℤ)) : ℤ) : ℂ) * (τ : ℂ) +
                (((g : ℤ) * (ab.2 / (g : ℤ)) : ℤ) : ℂ) := by push_cast; ring
          _ = (l.1 : ℂ) := by rw [hmul_a, hmul_b, hl_eq]
      exact (isPosHalfPlane_pos_mul (Nat.cast_pos.mpr hg_pos) _).mp (hscale ▸ l.2)⟩⟩
  left_inv q := by
    rcases q with ⟨k, ⟨⟨m, n⟩, hcop, hpos⟩⟩
    have hd : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by push_cast; rfl
    have hgcd : (((k : ℤ) + 1) * m).gcd (((k : ℤ) + 1) * n) = k + 1 := by
      rw [hd, Int.gcd_mul_left, Int.natAbs_natCast, hcop, mul_one]
    ext
    · dsimp only; rw [LinearEquiv.apply_symm_apply, hgcd]; omega
    · dsimp only; rw [LinearEquiv.apply_symm_apply, hgcd, hd]
      exact Int.mul_ediv_cancel_left m (by positivity)
    · dsimp only; rw [LinearEquiv.apply_symm_apply, hgcd, hd]
      exact Int.mul_ediv_cancel_left n (by positivity)
  right_inv l := by
    ext1
    apply τ.periodPair.latticeEquivProd.injective
    rw [LinearEquiv.apply_symm_apply]
    have hg_ne := latticeEquivProd_gcd_ne_zero τ l
    have hg_sub : (((τ.periodPair.latticeEquivProd l.1).1.gcd
        (τ.periodPair.latticeEquivProd l.1).2 - 1 : ℕ) : ℤ) + 1 =
        ((τ.periodPair.latticeEquivProd l.1).1.gcd (τ.periodPair.latticeEquivProd l.1).2 : ℤ) := by
      omega
    ext
    · dsimp only; rw [hg_sub]; exact Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
    · dsimp only; rw [hg_sub]; exact Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)

private lemma coe_coprimePosHalfEquiv (τ : ℍ) (k : ℕ) (p : PosCoprime τ) :
    ((coprimePosHalfEquiv τ (k, p)).1 : ℂ) =
      ((k : ℂ) + 1) * ((p.1.1 : ℂ) * (τ : ℂ) + p.1.2) := by
  dsimp [coprimePosHalfEquiv]
  rw [τ.periodPair.latticeEquiv_symm_apply]
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one]
  push_cast; ring

private lemma mul_coe_add_ne_zero_of_gcd_eq_one (τ : ℍ) {m n : ℤ} (hcop : m.gcd n = 1) :
    (m : ℂ) * (τ : ℂ) + n ≠ 0 := by
  intro h0
  have hlat : τ.periodPair.latticeEquivProd.symm (m, n) = 0 := by
    ext; simpa [τ.periodPair.latticeEquiv_symm_apply] using h0
  have hmn : (m, n) = (0, 0) :=
    τ.periodPair.latticeEquivProd.symm.injective (hlat.trans (map_zero _).symm)
  rw [Prod.mk.injEq] at hmn
  rw [hmn.1, hmn.2] at hcop
  norm_num at hcop

private def invSqCoprimeEquiv (τ : ℍ) :
    PosCoprime τ ≃
      {x : ℂ // ∃ m n : ℤ, m.gcd n = 1 ∧ x = (((m : ℂ) * (τ : ℂ) + n) ^ 2)⁻¹} :=
  Equiv.ofBijective
    (fun p ↦ ⟨(((p.1.1 : ℂ) * (τ : ℂ) + p.1.2) ^ 2)⁻¹, p.1.1, p.1.2, p.2.1, rfl⟩)
    ⟨fun p₁ p₂ heq ↦ by
      have hsq : ((p₁.1.1 : ℂ) * (τ : ℂ) + p₁.1.2) ^ 2 =
          ((p₂.1.1 : ℂ) * (τ : ℂ) + p₂.1.2) ^ 2 := inv_inj.mp (congrArg Subtype.val heq)
      have hlin := eq_of_sq_eq_of_isPosHalfPlane p₁.2.2 p₂.2.2 hsq
      have hlat : τ.periodPair.latticeEquivProd.symm p₁.1 =
          τ.periodPair.latticeEquivProd.symm p₂.1 := by
        ext; simpa [τ.periodPair.latticeEquiv_symm_apply] using hlin
      exact Subtype.ext (τ.periodPair.latticeEquivProd.symm.injective hlat),
    fun ⟨x, m, n, hcop, hx⟩ ↦ by
      subst hx
      rcases isPosHalfPlane_or_neg (mul_coe_add_ne_zero_of_gcd_eq_one τ hcop) with hpos | hneg
      · exact ⟨⟨(m, n), hcop, hpos⟩, rfl⟩
      · refine ⟨⟨(-m, -n), by simpa using hcop, by convert hneg using 1; push_cast; ring⟩, ?_⟩
        ext; dsimp only; congr 1; push_cast; ring⟩

/-- **Expanded reciprocal coprime-ray product of $z / \sigma_{\Lambda_\tau}(z)$**: away from
$\Lambda_\tau = \mathbb{Z}\tau + \mathbb{Z}$,
$z / \sigma_{\Lambda_\tau}(z) = \prod_{k=0}^\infty \prod_{x \in X_\tau(0)}
  \bigl(1 - z^2 x / (k + 1)^2\bigr)^{-1} \exp\bigl(-z^2 x / (k + 1)^2\bigr)$. -/
theorem div_weierstrassSigma_eq_tprod_inv_mul_exp_neg_coprime (τ : ℍ) {z : ℂ}
    (hz : z ∉ τ.periodPair.lattice) :
    z / τ.periodPair.weierstrassSigma z =
      ∏' k : ℕ,
        ∏' x : {x : ℂ // ∃ m n : ℤ, m.gcd n = 1 ∧ x = (((m : ℂ) * (τ : ℂ) + n) ^ 2)⁻¹},
          (1 - z ^ 2 * (x : ℂ) / ((k : ℂ) + 1) ^ 2)⁻¹ *
            cexp (-(z ^ 2 * (x : ℂ) / ((k : ℂ) + 1) ^ 2)) := by
  let X := {x : ℂ // ∃ m n : ℤ, m.gcd n = 1 ∧ x = (((m : ℂ) * (τ : ℂ) + n) ^ 2)⁻¹}
  let g : ℕ → X → ℂ := fun k x ↦
    (1 - z ^ 2 * (x : ℂ) / ((k : ℂ) + 1) ^ 2) * cexp (z ^ 2 * (x : ℂ) / ((k : ℂ) + 1) ^ 2)
  let e : ℕ × X ≃ {l : τ.periodPair.lattice // IsPosHalfPlane (l : ℂ)} :=
    (Equiv.prodCongr (Equiv.refl ℕ) (invSqCoprimeEquiv τ).symm).trans (coprimePosHalfEquiv τ)
  have harg : ∀ q : ℕ × X,
      z ^ 2 / (e q : ℂ) ^ 2 = z ^ 2 * (q.2 : ℂ) / ((q.1 : ℂ) + 1) ^ 2 := fun ⟨k, x⟩ ↦ by
    set p := (invSqCoprimeEquiv τ).symm x
    have hx : (x : ℂ) = (((p.1.1 : ℂ) * (τ : ℂ) + p.1.2) ^ 2)⁻¹ :=
      congrArg Subtype.val ((invSqCoprimeEquiv τ).apply_symm_apply x).symm
    have he : (e (k, x) : ℂ) = ((k : ℂ) + 1) * ((p.1.1 : ℂ) * (τ : ℂ) + p.1.2) :=
      coe_coprimePosHalfEquiv τ k p
    rw [he, hx, mul_pow, div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
  have hsum : Summable fun q : ℕ × X ↦ ‖g q.1 q.2 - 1‖ :=
    (e.summable_iff.mpr (summable_norm_weierstrassFactor_posHalf τ.periodPair z)).congr
      fun q ↦ by simp [g, harg q]
  have hm_uncurry : Multipliable (Function.uncurry g) :=
    (multipliable_one_add_of_summable hsum).congr fun ⟨k, x⟩ ↦ by simp [Function.uncurry, g]
  have hm_inner : ∀ k : ℕ, Multipliable (g k) := fun k ↦
    (multipliable_one_add_of_summable (hsum.prod_factor k)).congr fun _ ↦ by simp [g]
  have hm_outer : Multipliable (fun k : ℕ ↦ ∏' x : X, g k x) :=
    (hm_uncurry.hasProd.prod_fiberwise fun k ↦ (hm_inner k).hasProd).multipliable
  have hsig : τ.periodPair.weierstrassSigma z = z * ∏' k : ℕ, ∏' x : X, g k x := by
    rw [weierstrassSigma_eq_mul_tprod_posHalf τ.periodPair z, ← e.tprod_eq]
    congr 1
    calc (∏' q : ℕ × X, (1 - z ^ 2 / (e q : ℂ) ^ 2) * cexp (z ^ 2 / (e q : ℂ) ^ 2))
        = ∏' q : ℕ × X, Function.uncurry g q := tprod_congr fun q ↦ by
            simp [Function.uncurry, g, harg q]
      _ = ∏' (k : ℕ) (x : X), g k x := hm_uncurry.tprod_prod_uncurry hm_inner
  have hz0 : z ≠ 0 := fun h0 ↦ hz (h0 ▸ τ.periodPair.lattice.zero_mem)
  have hσ_ne : τ.periodPair.weierstrassSigma z ≠ 0 :=
    mt (τ.periodPair.weierstrassSigma_eq_zero_iff z).mp hz
  have houter_ne : (∏' k : ℕ, ∏' x : X, g k x) ≠ 0 := fun h0 ↦
    hσ_ne (by rw [hsig, h0, mul_zero])
  have hinner_ne : ∀ k : ℕ, (∏' x : X, g k x) ≠ 0 := fun k ↦ by
    have hfac_ne : ∀ x : X, g k x ≠ 0 := fun ⟨x, m, n, hcop, hx⟩ h0 ↦ by
      subst hx
      dsimp [g] at h0
      rcases mul_eq_zero.mp h0 with hlin | hexp
      · have hk_ne : ((k : ℂ) + 1) ≠ 0 := by norm_cast
        have hmn_ne : (m : ℂ) * (τ : ℂ) + n ≠ 0 := mul_coe_add_ne_zero_of_gcd_eq_one τ hcop
        have h1 : z ^ 2 * (((m : ℂ) * (τ : ℂ) + n) ^ 2)⁻¹ / ((k : ℂ) + 1) ^ 2 = 1 :=
          (sub_eq_zero.mp hlin).symm
        have hsq : z ^ 2 = (((k : ℂ) + 1) * ((m : ℂ) * (τ : ℂ) + n)) ^ 2 := by
          field_simp [hk_ne, hmn_ne] at h1 ⊢; exact h1
        have hmem : ((k : ℂ) + 1) * ((m : ℂ) * (τ : ℂ) + n) ∈ τ.periodPair.lattice := by
          have heq : ((k : ℂ) + 1) * ((m : ℂ) * (τ : ℂ) + n) =
              ((((k : ℤ) + 1) * m : ℤ) : ℂ) * (τ : ℂ) + ((((k : ℤ) + 1) * n : ℤ) : ℂ) := by
            push_cast; ring
          rw [heq]; exact τ.intCast_mul_add_intCast_mem_lattice_periodPair _ _
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
        · exact hz hmem
        · exact hz (τ.periodPair.lattice.neg_mem hmem)
      · exact Complex.exp_ne_zero _ hexp
    simpa [g] using tprod_one_add_ne_zero_of_summable
      (fun x ↦ by simpa [g] using hfac_ne x) (hsum.prod_factor k)
  have hquot : z / τ.periodPair.weierstrassSigma z = (∏' k : ℕ, ∏' x : X, g k x)⁻¹ := by
    rw [hsig]; field_simp [hz0, houter_ne]
  rw [hquot, ← hm_outer.tprod_inv₀ houter_ne]
  refine tprod_congr fun k ↦ ?_
  rw [← (hm_inner k).tprod_inv₀ (hinner_ne k)]
  refine tprod_congr fun x ↦ ?_
  simp only [g, mul_inv, Complex.exp_neg]

end Papers.arxiv_2502_02432

end
