module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Bilyk, Johann S. Brauchart, "On the
   lower bounds for the spherical cap discrepancy", arXiv:2502.15984,
   https://arxiv.org/abs/2502.15984. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15984.Defs

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Special Functions, Closed-Interval Binomial Series, and Gautschi Bounds

Establishes the special-function identities and inequalities from `arXiv:2502.15984`:
1. **Binomial-Pochhammer coefficients** $a_m(\alpha) = -\frac{(-\alpha/2)_m}{m!}$, their Gamma
   representation, strict positivity, strict monotonicity, and exact telescoping tail evaluation
   $\sum_{m=K}^\infty a_m(\alpha) = \frac{\Gamma(K - \alpha/2)}{\Gamma(1 - \alpha/2)\,\Gamma(K)}$.
2. **Closed-interval binomial series** for $(1 - t)^{\alpha/2}$ on $[-1, 1]$ ($0 < \alpha < 2$)
   and the resulting absolutely convergent inner-product series for $\|\mathbf{x} -
   \mathbf{y}\|^\alpha$ and $\|\mathbf{x} - \mathbf{y}\|$ on $\mathbb{S}^d$.
3. **Gautschi-type strict Gamma/Pochhammer inequalities** proved from the log-convexity of
   $\Gamma$: $a_m(1) > \frac{1}{2\sqrt{\pi}} m^{-3/2}$, the even-tail lower and upper bounds,
   and $\frac{(1/2)_r}{((d+1)/2)_r} < \frac{\Gamma((d+1)/2)}{\Gamma(1/2)} r^{-d/2}$.

## Main declarations

* `Papers.arxiv_2502_15984.binomCoeff`, `Papers.arxiv_2502_15984.binomTailTerm`,
  `Papers.arxiv_2502_15984.hasSum_binomCoeff_from`,
  `Papers.arxiv_2502_15984.tsum_binomCoeff_from`,
  `Papers.arxiv_2502_15984.summable_binomCoeff`.
* `Papers.arxiv_2502_15984.hasSum_one_sub_rpow_Icc`,
  `Papers.arxiv_2502_15984.hasSum_norm_sub_rpow_sphere`,
  `Papers.arxiv_2502_15984.hasSum_norm_sub_sphere`.
* `Papers.arxiv_2502_15984.binomCoeff_one_gt`,
  `Papers.arxiv_2502_15984.binomTailTerm_one_gt`,
  `Papers.arxiv_2502_15984.tsum_binomCoeff_one_two_mul_gt`,
  `Papers.arxiv_2502_15984.tsum_binomCoeff_one_two_mul_le`,
  `Papers.arxiv_2502_15984.pochhammer_half_div_lt`.

## Source correspondence

* `Lower_bound_spherical_discrepancy_d_sphere_03.tex` (`arXiv:2502.15984`):
  `\label{eq:coef}`,
  Appendix `\label{app:proof.lem:sum.asymptotics.alpha}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_15984

open MeasureTheory Set Filter
open scoped Nat RealInnerProductSpace Topology

/-! ### Section 1: Binomial-Pochhammer coefficients and telescoping tail sums -/

/-- Positive binomial-series coefficient $a_m(\alpha) = \frac{-(-\alpha/2)_m}{m!}$ ($m \ge 1$). -/
def binomCoeff (α : ℝ) (m : ℕ) : ℝ :=
  -pochhammer (-α / 2) m / (m ! : ℝ)

theorem binomCoeff_def (α : ℝ) (m : ℕ) :
    binomCoeff α m = -pochhammer (-α / 2) m / (m ! : ℝ) := by
  rfl

@[simp]
theorem binomCoeff_zero (α : ℝ) : binomCoeff α 0 = -1 := by
  simp [binomCoeff_def]

@[simp]
theorem binomCoeff_one_idx (α : ℝ) : binomCoeff α 1 = α / 2 := by
  rw [binomCoeff_def, pochhammer_one]
  norm_num
  ring

/-- Step recurrence $a_{m+1}(\alpha) = \frac{m - \alpha/2}{m + 1} a_m(\alpha)$. -/
theorem binomCoeff_succ (α : ℝ) (m : ℕ) :
    binomCoeff α (m + 1) = (((m : ℝ) - α / 2) / ((m : ℝ) + 1)) * binomCoeff α m := by
  rw [binomCoeff_def, binomCoeff_def, pochhammer_succ, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hm1, hfac]
  ring

/-- Relation $(-1)^m \binom{\alpha/2}{m} = -a_m(\alpha)$. -/
theorem neg_one_pow_mul_choose_half_eq_neg_binomCoeff (α : ℝ) (m : ℕ) :
    (-1 : ℝ) ^ m * Ring.choose (α / 2) m = -binomCoeff α m := by
  rw [neg_one_pow_mul_choose_eq_pochhammer, binomCoeff_def, neg_div, neg_div, neg_neg]

/-- For $0 < \alpha < 2$ and $m \ge 1$, the coefficient $a_m(\alpha)$ is strictly positive. -/
theorem binomCoeff_pos {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {m : ℕ} (hm : 1 ≤ m) :
    0 < binomCoeff α m := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [binomCoeff_one_idx]
    linarith
  | succ k hk ih =>
    rw [binomCoeff_succ]
    have hk_cast : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact mul_pos (div_pos (by linarith) (by positivity)) ih

/-- For $0 < \alpha < 2$, $m \mapsto a_m(\alpha)$ is strictly decreasing for $m \ge 1$. -/
theorem binomCoeff_strictAntiOn {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    StrictAntiOn (binomCoeff α) (Ici 1) := by
  intro a ha b hb hab
  clear hb
  have ha1 : 1 ≤ a := mem_Ici.mp ha
  have hstep : ∀ k : ℕ, 1 ≤ k → binomCoeff α (k + 1) < binomCoeff α k := by
    intro k hk
    have hpos := binomCoeff_pos hα0 hα2 hk
    rw [binomCoeff_succ]
    have hlt : ((k : ℝ) - α / 2) / ((k : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    exact mul_lt_of_lt_one_left hpos hlt
  have hle : a + 1 ≤ b := Nat.succ_le_of_lt hab
  clear hab
  induction b, hle using Nat.le_induction with
  | base => exact hstep a ha1
  | succ k hk ih => exact lt_trans (hstep k (by omega)) ih

/-- Gamma representation $a_m(\alpha) = \frac{\alpha}{2\,\Gamma(1 - \alpha/2)}
\frac{\Gamma(m - \alpha/2)}{\Gamma(m + 1)}$ for $0 < \alpha < 2$ and $m \ge 1$. -/
theorem binomCoeff_eq_gamma {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {m : ℕ} (hm : 1 ≤ m) :
    binomCoeff α m =
      (α / (2 * Real.Gamma (1 - α / 2))) *
        (Real.Gamma ((m : ℝ) - α / 2) / Real.Gamma ((m : ℝ) + 1)) := by
  have hne0 : -α / 2 ≠ 0 := by linarith
  have hG1 : Real.Gamma (-α / 2 + 1) = (-α / 2) * Real.Gamma (-α / 2) :=
    Real.Gamma_add_one hne0
  have h1sub : -α / 2 + 1 = 1 - α / 2 := by ring
  rw [h1sub] at hG1
  have hGpos : 0 < Real.Gamma (1 - α / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hGneg_ne : Real.Gamma (-α / 2) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hG1; exact hGpos.ne' hG1
  have ha : ∀ k < m, -α / 2 + (k : ℝ) ≠ 0 := by
    intro k _
    rcases eq_or_ne k 0 with rfl | hk0
    · simp; linarith
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
      linarith
  have _ := hm
  have hfac_gamma : (m ! : ℝ) = Real.Gamma ((m : ℝ) + 1) :=
    (Real.Gamma_nat_eq_factorial m).symm
  rw [binomCoeff_def, pochhammer_eq_gamma_div_gamma m ha hGneg_ne, hfac_gamma,
    show -α / 2 + (m : ℝ) = (m : ℝ) - α / 2 by ring, hG1]
  have hGm1 : Real.Gamma ((m : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hGneg_ne, hne0, hGm1]

/-- Special case $\alpha = 1$: $\frac{-(-1/2)_m}{m!} = \frac{1}{2\sqrt{\pi}}
\frac{\Gamma(m - 1/2)}{\Gamma(m + 1)}$ for $m \ge 1$. -/
theorem binomCoeff_one_eq_gamma {m : ℕ} (hm : 1 ≤ m) :
    binomCoeff 1 m =
      (1 / (2 * Real.sqrt Real.pi)) *
        (Real.Gamma ((m : ℝ) - 1 / 2) / Real.Gamma ((m : ℝ) + 1)) := by
  rw [binomCoeff_eq_gamma zero_lt_one (by norm_num) hm,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.Gamma_one_half_eq]

/-- Telescoping antiderivative $b_m(\alpha) = \frac{\Gamma(m - \alpha/2)}{\Gamma(1 - \alpha/2)\,
\Gamma(m)}$ for the binomial tail sum. -/
def binomTailTerm (α : ℝ) (m : ℕ) : ℝ :=
  Real.Gamma ((m : ℝ) - α / 2) / (Real.Gamma (1 - α / 2) * Real.Gamma (m : ℝ))

theorem binomTailTerm_def (α : ℝ) (m : ℕ) :
    binomTailTerm α m =
      Real.Gamma ((m : ℝ) - α / 2) / (Real.Gamma (1 - α / 2) * Real.Gamma (m : ℝ)) := by
  rfl

@[simp]
theorem binomTailTerm_one (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2) :
    binomTailTerm α 1 = 1 := by
  have _ := hα0
  have hG : Real.Gamma (1 - α / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [binomTailTerm_def, Nat.cast_one, Real.Gamma_one, mul_one, div_self hG]

/-- Exact relation $a_m(\alpha) = \frac{\alpha}{2 m}\,b_m(\alpha)$ for $0 < \alpha < 2$ and
$m \ge 1$. -/
theorem binomCoeff_eq_div_mul_binomTailTerm {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {m : ℕ} (hm : 1 ≤ m) :
    binomCoeff α m = (α / (2 * (m : ℝ))) * binomTailTerm α m := by
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hG1 : Real.Gamma (1 - α / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGm : Real.Gamma (m : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hm_pos).ne'
  rw [binomCoeff_eq_gamma hα0 hα2 hm, binomTailTerm_def, Real.Gamma_add_one hm_pos.ne']
  field_simp [hG1, hGm, hm_pos.ne']

/-- Exact telescoping difference $b_m(\alpha) - b_{m+1}(\alpha) = a_m(\alpha)$ for $m \ge 1$. -/
theorem binomTailTerm_sub_succ {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {m : ℕ} (hm : 1 ≤ m) :
    binomTailTerm α m - binomTailTerm α (m + 1) = binomCoeff α m := by
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_sub : 0 < (m : ℝ) - α / 2 := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hG1 : Real.Gamma (1 - α / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGm : Real.Gamma (m : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hm_pos).ne'
  rw [binomTailTerm_def, binomTailTerm_def, binomCoeff_eq_gamma hα0 hα2 hm, Nat.cast_succ,
    show (m : ℝ) + 1 - α / 2 = ((m : ℝ) - α / 2) + 1 by ring,
    Real.Gamma_add_one hm_sub.ne', Real.Gamma_add_one hm_pos.ne']
  field_simp [hG1, hGm, hm_pos.ne']
  ring

/-- Log-convexity upper bound $\Gamma(m - \beta) \le (m - 1)^{-\beta}\,\Gamma(m)$ for
$0 < \beta < 1$ and $m \ge 2$. -/
theorem gamma_sub_le_rpow_mul_gamma {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {m : ℕ} (hm : 2 ≤ m) :
    Real.Gamma ((m : ℝ) - β) ≤ ((m : ℝ) - 1) ^ (-β) * Real.Gamma (m : ℝ) := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : 0 < (m : ℝ) - 1 := by linarith
  have ht : 0 < (m : ℝ) := by linarith
  have hconv := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hs ht hβ0
    (by linarith : 0 < 1 - β) (by ring)
  have hlin : β * ((m : ℝ) - 1) + (1 - β) * (m : ℝ) = (m : ℝ) - β := by ring
  rw [hlin] at hconv
  have hGm : Real.Gamma (m : ℝ) = ((m : ℝ) - 1) * Real.Gamma ((m : ℝ) - 1) := by
    conv_lhs => rw [show (m : ℝ) = ((m : ℝ) - 1) + 1 by ring]
    exact Real.Gamma_add_one hs.ne'
  have hGm1 : Real.Gamma ((m : ℝ) - 1) = ((m : ℝ) - 1)⁻¹ * Real.Gamma (m : ℝ) := by
    rw [hGm, inv_mul_cancel_left₀ hs.ne']
  have hGm_pos : 0 < Real.Gamma (m : ℝ) := Real.Gamma_pos_of_pos ht
  calc Real.Gamma ((m : ℝ) - β)
      ≤ Real.Gamma ((m : ℝ) - 1) ^ β * Real.Gamma (m : ℝ) ^ (1 - β) := hconv
    _ = (((m : ℝ) - 1)⁻¹ * Real.Gamma (m : ℝ)) ^ β * Real.Gamma (m : ℝ) ^ (1 - β) := by
        rw [hGm1]
    _ = ((m : ℝ) - 1)⁻¹ ^ β * (Real.Gamma (m : ℝ) ^ β * Real.Gamma (m : ℝ) ^ (1 - β)) := by
        rw [Real.mul_rpow (inv_nonneg.mpr hs.le) hGm_pos.le, mul_assoc]
    _ = ((m : ℝ) - 1) ^ (-β) * Real.Gamma (m : ℝ) := by
        rw [Real.inv_rpow hs.le, ← Real.rpow_neg hs.le, ← Real.rpow_add hGm_pos,
          add_sub_cancel, Real.rpow_one]

/-- For $0 < \alpha < 2$, `binomTailTerm α m → 0` as $m \to \infty$. -/
theorem tendsto_binomTailTerm_zero {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    Tendsto (binomTailTerm α) atTop (𝓝 0) := by
  have hβ0 : 0 < α / 2 := by linarith
  have hβ1 : α / 2 < 1 := by linarith
  have hG1 : 0 < Real.Gamma (1 - α / 2) := Real.Gamma_pos_of_pos (by linarith)
  have htend : Tendsto (fun m : ℕ ↦ (Real.Gamma (1 - α / 2))⁻¹ * ((m : ℝ) - 1) ^ (-(α / 2)))
      atTop (𝓝 0) := by
    rw [show (0 : ℝ) = (Real.Gamma (1 - α / 2))⁻¹ * 0 by ring]
    refine Tendsto.const_mul _ ?_
    exact (tendsto_rpow_neg_atTop hβ0).comp
      (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    rw [binomTailTerm_def]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
      (mul_nonneg hG1.le (Real.Gamma_pos_of_pos (by linarith)).le)
  · filter_upwards [eventually_ge_atTop 2] with m hm
    rw [binomTailTerm_def]
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hGm : 0 < Real.Gamma (m : ℝ) := Real.Gamma_pos_of_pos (by linarith)
    have hle := gamma_sub_le_rpow_mul_gamma hβ0 hβ1 hm
    calc Real.Gamma ((m : ℝ) - α / 2) / (Real.Gamma (1 - α / 2) * Real.Gamma (m : ℝ))
        ≤ (((m : ℝ) - 1) ^ (-(α / 2)) * Real.Gamma (m : ℝ)) /
            (Real.Gamma (1 - α / 2) * Real.Gamma (m : ℝ)) := by
          gcongr
      _ = (Real.Gamma (1 - α / 2))⁻¹ * ((m : ℝ) - 1) ^ (-(α / 2)) := by
          field_simp [hG1.ne', hGm.ne']

/-- Exact tail identity $\sum_{k=0}^\infty a_{K+k}(\alpha) = \frac{\Gamma(K - \alpha/2)}
{\Gamma(1 - \alpha/2)\,\Gamma(K)}$ for $0 < \alpha < 2$ and $K \ge 1$. -/
theorem hasSum_binomCoeff_from {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {K : ℕ} (hK : 1 ≤ K) :
    HasSum (fun k : ℕ ↦ binomCoeff α (K + k)) (binomTailTerm α K) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg
    (fun k ↦ (binomCoeff_pos hα0 hα2 (by omega)).le)]
  have hsum : ∀ n : ℕ, ∑ k ∈ Finset.range n, binomCoeff α (K + k) =
      binomTailTerm α K - binomTailTerm α (n + K) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.add_comm n K,
        ← binomTailTerm_sub_succ hα0 hα2 (by omega : 1 ≤ K + n),
        show n + 1 + K = K + n + 1 by omega]
      ring
  simp_rw [hsum]
  have hlim := (tendsto_const_nhds (x := binomTailTerm α K)).sub
    ((tendsto_binomTailTerm_zero hα0 hα2).comp (tendsto_add_atTop_nat K))
  rwa [sub_zero] at hlim

/-- Closed-form `tsum` evaluation $\sum_{k=0}^\infty a_{K+k}(\alpha) = b_K(\alpha)$. -/
theorem tsum_binomCoeff_from {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {K : ℕ} (hK : 1 ≤ K) :
    (∑' k : ℕ, binomCoeff α (K + k)) = binomTailTerm α K :=
  (hasSum_binomCoeff_from hα0 hα2 hK).tsum_eq

/-- Summability of `binomCoeff α` for $0 < \alpha < 2$. -/
theorem summable_binomCoeff {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    Summable (binomCoeff α) := by
  rw [← summable_nat_add_iff 1]
  simpa [Nat.add_comm] using (hasSum_binomCoeff_from hα0 hα2 le_rfl).summable

/-! ### Section 2: Binomial series on $[-1, 1]$ and Euclidean distance expansion -/

/-- Absolute and exact convergence of the binomial series
$\sum_{m=0}^\infty (-1)^m \binom{\alpha/2}{m} t^m = (1 - t)^{\alpha/2}$ across the entire closed
interval $t \in [-1, 1]$ for $0 < \alpha < 2$. -/
theorem hasSum_one_sub_rpow_Icc {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ m * Ring.choose (α / 2) m * t ^ m)
      ((1 - t) ^ (α / 2)) := by
  let c : ℕ → ℝ := fun m ↦ (-1 : ℝ) ^ m * Ring.choose (α / 2) m
  have hc_norm : Summable (fun m : ℕ ↦ ‖c m‖) := by
    rw [← summable_nat_add_iff 1]
    refine (summable_binomCoeff hα0 hα2 |>.comp_injective (add_left_injective 1)).congr fun k ↦ ?_
    dsimp only [c, Function.comp_apply]
    rw [neg_one_pow_mul_choose_half_eq_neg_binomCoeff, norm_neg,
      Real.norm_of_nonneg (binomCoeff_pos hα0 hα2 (by omega)).le, Nat.add_comm]
  have hbound : ∀ m : ℕ, ∀ x ∈ Icc (-1 : ℝ) 1, ‖c m * x ^ m‖ ≤ ‖c m‖ := by
    intro m x hx
    rw [norm_mul, Real.norm_eq_abs (x ^ m), abs_pow]
    have hx1 : |x| ≤ 1 := abs_le.mpr hx
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) hx1)
  have hcont_sum : ContinuousOn (fun x : ℝ ↦ ∑' m : ℕ, c m * x ^ m) (Icc (-1 : ℝ) 1) :=
    continuousOn_tsum (fun m ↦ Continuous.continuousOn (by fun_prop)) hc_norm hbound
  have hcont_rhs : ContinuousOn (fun x : ℝ ↦ (1 - x) ^ (α / 2)) (Icc (-1 : ℝ) 1) :=
    ContinuousOn.rpow_const (by fun_prop) fun _ _ ↦ Or.inr (by linarith)
  have heq_open : EqOn (fun x : ℝ ↦ ∑' m : ℕ, c m * x ^ m)
      (fun x : ℝ ↦ (1 - x) ^ (α / 2)) (Ioo (-1 : ℝ) 1) := by
    intro x hx
    have hmem : -x ∈ Metric.eball (0 : ℝ) 1 := by
      rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, abs_neg]
      have hxabs : |x| < 1 := abs_lt.mpr ⟨hx.1, hx.2⟩
      exact ENNReal.ofReal_lt_one.mpr hxabs
    have hp := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := α / 2)).hasSum hmem
    rw [zero_add, ← sub_eq_add_neg] at hp
    have hcongr : (fun m : ℕ ↦ (binomialSeries ℝ (α / 2) m fun _ ↦ -x)) =
        fun m : ℕ ↦ c m * x ^ m := by
      ext m
      rw [binomialSeries_apply]
      simp only [List.ofFn_const, List.prod_replicate, smul_eq_mul, c]
      rw [neg_eq_neg_one_mul x, mul_pow]
      ring
    rw [hcongr] at hp
    exact hp.tsum_eq
  have heq_closed : EqOn (fun x : ℝ ↦ ∑' m : ℕ, c m * x ^ m)
      (fun x : ℝ ↦ (1 - x) ^ (α / 2)) (Icc (-1 : ℝ) 1) := by
    have hcl : Icc (-1 : ℝ) 1 ⊆ closure (Ioo (-1 : ℝ) 1) := by
      rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    exact heq_open.of_subset_closure hcont_sum hcont_rhs Ioo_subset_Icc_self hcl
  have hsum_t : Summable (fun m : ℕ ↦ c m * t ^ m) :=
    Summable.of_norm_bounded hc_norm fun m ↦ hbound m t ht
  have htsum_eq : (∑' m : ℕ, c m * t ^ m) = (1 - t) ^ (α / 2) := heq_closed ht
  rw [← htsum_eq]
  exact hsum_t.hasSum

/-- Inner-product bounds $\langle \mathbf{x}, \mathbf{y} \rangle \in [-1, 1]$ on
$\mathbb{S}^d$. -/
theorem inner_mem_Icc_of_spherePt {d : ℕ} (x y : SpherePt d) :
    ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ ∈
      Icc (-1 : ℝ) 1 := by
  have h := abs_real_inner_le_norm (x : EuclideanSpace ℝ (Fin (d + 1)))
    (y : EuclideanSpace ℝ (Fin (d + 1)))
  rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, mul_one] at h
  exact abs_le.mp h

/-- Self inner product $\langle \mathbf{x}, \mathbf{x} \rangle = 1$ on $\mathbb{S}^d$. -/
theorem inner_self_spherePt {d : ℕ} (x : SpherePt d) :
    ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (x : EuclideanSpace ℝ (Fin (d + 1)))⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow]

/-- Squared chord identity $\|\mathbf{x} - \mathbf{y}\|^2 = 2 - 2\langle \mathbf{x}, \mathbf{y}
\rangle$ on $\mathbb{S}^d$. -/
theorem norm_sub_sq_spherePt {d : ℕ} (x y : SpherePt d) :
    ‖(x : EuclideanSpace ℝ (Fin (d + 1))) - (y : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 =
      2 - 2 * ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
  rw [norm_sub_sq_real, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y]
  ring

/-- Power-distance expansion on $\mathbb{S}^d$ for $0 < \alpha < 2$:
$$\|\mathbf{x} - \mathbf{y}\|^\alpha = 2^{\alpha/2} \sum_{m=0}^\infty (-1)^m \binom{\alpha/2}{m}
  \langle \mathbf{x}, \mathbf{y} \rangle^m.$$ -/
theorem hasSum_norm_sub_rpow_sphere {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (x y : SpherePt d) :
    HasSum
      (fun m : ℕ ↦
        (2 : ℝ) ^ (α / 2) *
          ((-1 : ℝ) ^ m * Ring.choose (α / 2) m *
            ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
              (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m))
      (‖(x : EuclideanSpace ℝ (Fin (d + 1))) - (y : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ α) := by
  set t := ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫
  have ht := inner_mem_Icc_of_spherePt x y
  have h1t : 0 ≤ 1 - t := by linarith [ht.2]
  have hnorm : ‖(x : EuclideanSpace ℝ (Fin (d + 1))) -
      (y : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ α =
      (2 : ℝ) ^ (α / 2) * (1 - t) ^ (α / 2) := by
    have hsq := norm_sub_sq_spherePt x y
    have hnn := norm_nonneg ((x : EuclideanSpace ℝ (Fin (d + 1))) -
      (y : EuclideanSpace ℝ (Fin (d + 1))))
    have h2 : ‖(x : EuclideanSpace ℝ (Fin (d + 1))) -
        (y : EuclideanSpace ℝ (Fin (d + 1)))‖ = (2 * (1 - t)) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq hnn]
      congr 1
      linarith
    rw [h2, ← Real.rpow_mul (by positivity), show (1 : ℝ) / 2 * α = α / 2 by ring,
      Real.mul_rpow two_pos.le h1t]
  rw [hnorm]
  exact (hasSum_one_sub_rpow_Icc hα0 hα2 ht).mul_left ((2 : ℝ) ^ (α / 2))

/-- Euclidean distance series expansion on $\mathbb{S}^d$:
$$\|\mathbf{x} - \mathbf{y}\| = \sqrt{2} \sum_{m=0}^\infty (-1)^m \binom{1/2}{m}
  \langle \mathbf{x}, \mathbf{y} \rangle^m.$$ -/
theorem hasSum_norm_sub_sphere {d : ℕ} (x y : SpherePt d) :
    HasSum
      (fun m : ℕ ↦
        Real.sqrt 2 *
          ((-1 : ℝ) ^ m * Ring.choose (1 / 2 : ℝ) m *
            ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
              (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m))
      ‖(x : EuclideanSpace ℝ (Fin (d + 1))) - (y : EuclideanSpace ℝ (Fin (d + 1)))‖ := by
  have h := hasSum_norm_sub_rpow_sphere zero_lt_one (by norm_num : (1 : ℝ) < 2) x y
  rwa [Real.rpow_one, ← Real.sqrt_eq_rpow] at h

/-! ### Section 3: Gautschi inequalities and even-tail bounds -/

/-- Strict Gautschi lower bound $\frac{-(-1/2)_m}{m!} > \frac{1}{2\sqrt{\pi}}\,\frac{1}{m^{3/2}}$
for all $m \ge 1$. -/
theorem binomCoeff_one_gt {m : ℕ} (hm : 1 ≤ m) :
    1 / (2 * Real.sqrt Real.pi * (m : ℝ) ^ ((3 : ℝ) / 2)) < binomCoeff 1 m := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : 0 < (m : ℝ) := by linarith
  have hs : 0 < (m : ℝ) - 1 / 2 := by linarith
  have ht : 0 < (m : ℝ) + 1 / 2 := by linarith
  have hconv := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hs ht
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) * ((m : ℝ) - 1 / 2) + (1 / 2 : ℝ) * ((m : ℝ) + 1 / 2) = (m : ℝ) by ring]
    at hconv
  have hGadd : Real.Gamma ((m : ℝ) + 1 / 2) =
      ((m : ℝ) - 1 / 2) * Real.Gamma ((m : ℝ) - 1 / 2) := by
    rw [show (m : ℝ) + 1 / 2 = ((m : ℝ) - 1 / 2) + 1 by ring]
    exact Real.Gamma_add_one hs.ne'
  have hGs_pos : 0 < Real.Gamma ((m : ℝ) - 1 / 2) := Real.Gamma_pos_of_pos hs
  have hGm_lt : Real.Gamma (m : ℝ) < Real.sqrt (m : ℝ) * Real.Gamma ((m : ℝ) - 1 / 2) := by
    calc Real.Gamma (m : ℝ)
        ≤ Real.Gamma ((m : ℝ) - 1 / 2) ^ (1 / 2 : ℝ) *
            Real.Gamma ((m : ℝ) + 1 / 2) ^ (1 / 2 : ℝ) := hconv
      _ = Real.sqrt ((m : ℝ) - 1 / 2) * Real.Gamma ((m : ℝ) - 1 / 2) := by
          rw [hGadd, Real.mul_rpow hs.le hGs_pos.le, ← mul_assoc,
            mul_comm (Real.Gamma ((m : ℝ) - 1 / 2) ^ (1 / 2 : ℝ)), mul_assoc,
            ← Real.rpow_add hGs_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one,
            ← Real.sqrt_eq_rpow]
      _ < Real.sqrt (m : ℝ) * Real.Gamma ((m : ℝ) - 1 / 2) :=
          mul_lt_mul_of_pos_right (Real.sqrt_lt_sqrt hs.le (by linarith)) hGs_pos
  have hGm_pos : 0 < Real.Gamma (m : ℝ) := Real.Gamma_pos_of_pos hm_pos
  have hGm1 : Real.Gamma ((m : ℝ) + 1) = (m : ℝ) * Real.Gamma (m : ℝ) :=
    Real.Gamma_add_one hm_pos.ne'
  have hrpow : (m : ℝ) ^ ((3 : ℝ) / 2) = (m : ℝ) * Real.sqrt (m : ℝ) := by
    rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by ring, Real.rpow_add hm_pos,
      Real.rpow_one]
  rw [binomCoeff_one_eq_gamma hm, hGm1, hrpow]
  have hsq_pi : 0 < 2 * Real.sqrt Real.pi := by positivity
  have hsq_m : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  rw [show 1 / (2 * Real.sqrt Real.pi * ((m : ℝ) * Real.sqrt (m : ℝ))) =
    (1 / (2 * Real.sqrt Real.pi)) * (1 / ((m : ℝ) * Real.sqrt (m : ℝ))) by ring]
  refine mul_lt_mul_of_pos_left ?_ (div_pos one_pos hsq_pi)
  rw [div_lt_div_iff₀ (mul_pos hm_pos hsq_m) (mul_pos hm_pos hGm_pos)]
  nlinarith

/-- Strict Gautschi lower bound `1 / √(π K) < binomTailTerm 1 K` for $K \ge 1$. -/
theorem binomTailTerm_one_gt {K : ℕ} (hK : 1 ≤ K) :
    1 / Real.sqrt (Real.pi * (K : ℝ)) < binomTailTerm 1 K := by
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have h := binomCoeff_one_gt hK
  rw [binomCoeff_one_eq_gamma hK, Real.Gamma_add_one hK_pos.ne',
    show (K : ℝ) ^ ((3 : ℝ) / 2) = (K : ℝ) * Real.sqrt (K : ℝ) by
      rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by ring, Real.rpow_add hK_pos,
        Real.rpow_one]] at h
  rw [binomTailTerm_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.Gamma_one_half_eq,
    Real.sqrt_mul Real.pi_pos.le]
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hGK : 0 < Real.Gamma (K : ℝ) := Real.Gamma_pos_of_pos hK_pos
  have hsqK : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_pos
  have h1 : 1 / (Real.sqrt Real.pi * Real.sqrt (K : ℝ)) =
      (2 * (K : ℝ)) * (1 / (2 * Real.sqrt Real.pi * ((K : ℝ) * Real.sqrt (K : ℝ)))) := by
    field_simp [hpi.ne', hsqK.ne', hK_pos.ne']
  have h2 : Real.Gamma ((K : ℝ) - 1 / 2) / (Real.sqrt Real.pi * Real.Gamma (K : ℝ)) =
      (2 * (K : ℝ)) * ((1 / (2 * Real.sqrt Real.pi)) *
        (Real.Gamma ((K : ℝ) - 1 / 2) / ((K : ℝ) * Real.Gamma (K : ℝ)))) := by
    field_simp [hpi.ne', hGK.ne', hK_pos.ne']
  rw [h1, h2]
  exact mul_lt_mul_of_pos_left h (by positivity)

/-- Even-index tail lower bound
$\sum_{r=M}^\infty \frac{-(-1/2)_{2r}}{(2r)!} > \frac{1}{2\sqrt{2\pi}}\,\frac{1}{M^{1/2}}$ for
all $M \ge 1$. -/
theorem tsum_binomCoeff_one_two_mul_gt {M : ℕ} (hM : 1 ≤ M) :
    1 / (2 * Real.sqrt 2 * Real.sqrt Real.pi * (M : ℝ) ^ ((1 : ℝ) / 2)) <
      ∑' r : ℕ, binomCoeff 1 (2 * (M + r)) := by
  have hsum_even : Summable (fun r : ℕ ↦ binomCoeff 1 (2 * (M + r))) := by
    refine (summable_binomCoeff zero_lt_one (by norm_num)).comp_injective ?_
    intro a b hab
    dsimp only at hab
    omega
  let tele : ℕ → ℝ := fun r ↦
    (1 / (2 * Real.sqrt 2 * Real.sqrt Real.pi)) *
      (1 / Real.sqrt ((M + r : ℕ) : ℝ) - 1 / Real.sqrt ((M + r + 1 : ℕ) : ℝ))
  have hstep : ∀ r : ℕ, tele r < binomCoeff 1 (2 * (M + r)) := by
    intro r
    dsimp only [tele]
    set k : ℕ := M + r
    have hk : 1 ≤ k := by omega
    have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk1_pos : 0 < (k : ℝ) + 1 := by positivity
    have hgt := binomCoeff_one_gt (m := 2 * k) (by omega)
    have h2k : ((2 * k : ℕ) : ℝ) ^ ((3 : ℝ) / 2) =
        2 * Real.sqrt 2 * ((k : ℝ) * Real.sqrt (k : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow two_pos.le hk_pos.le,
        show (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 by
          rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by ring, Real.rpow_add two_pos,
            Real.rpow_one],
        show (k : ℝ) ^ ((3 : ℝ) / 2) = (k : ℝ) * Real.sqrt (k : ℝ) by
          rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by ring, Real.rpow_add hk_pos,
            Real.rpow_one]]
    rw [h2k] at hgt
    refine lt_trans ?_ hgt
    have hc : 0 < 2 * Real.sqrt 2 * Real.sqrt Real.pi := by positivity
    have hdiff : 1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) <
        1 / (2 * ((k : ℝ) * Real.sqrt (k : ℝ))) := by
      rw [Nat.cast_succ]
      have hsk : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
      have hsk1 : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr hk1_pos
      have hsum_pos : 0 < Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ) := by positivity
      have hconj : 1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k : ℝ) + 1) =
          1 / ((Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ)) *
            (Real.sqrt (k : ℝ) * Real.sqrt ((k : ℝ) + 1))) := by
        have hdiff_sq : (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) *
            (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ)) = 1 := by
          calc (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) *
                  (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ))
              = Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) -
                  Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) := by ring
            _ = ((k : ℝ) + 1) - (k : ℝ) := by
                  rw [Real.mul_self_sqrt hk1_pos.le, Real.mul_self_sqrt hk_pos.le]
            _ = 1 := by ring
        field_simp [hsk.ne', hsk1.ne', hsum_pos.ne']
        linarith
      rw [hconj]
      refine one_div_lt_one_div_of_lt (by positivity) ?_
      have hle_sq : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) :=
        Real.sqrt_le_sqrt (by linarith)
      have h1 : (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ)) *
          (Real.sqrt (k : ℝ) * Real.sqrt ((k : ℝ) + 1)) =
          ((k : ℝ) + 1) * Real.sqrt (k : ℝ) + (k : ℝ) * Real.sqrt ((k : ℝ) + 1) := by
        have hk_sq := Real.mul_self_sqrt hk_pos.le
        have hk1_sq := Real.mul_self_sqrt hk1_pos.le
        nlinarith
      rw [h1]
      have hge : (k : ℝ) * Real.sqrt (k : ℝ) ≤ (k : ℝ) * Real.sqrt ((k : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hle_sq hk_pos.le
      linarith
    have h_eq : (1 / (2 * Real.sqrt 2 * Real.sqrt Real.pi)) *
        (1 / (2 * ((k : ℝ) * Real.sqrt (k : ℝ)))) =
        1 / (2 * Real.sqrt Real.pi * (2 * Real.sqrt 2 * ((k : ℝ) * Real.sqrt (k : ℝ)))) := by
      ring
    rw [← h_eq]
    exact mul_lt_mul_of_pos_left hdiff (div_pos one_pos hc)
  have htele_nn : ∀ r : ℕ, 0 ≤ tele r := by
    intro r
    dsimp only [tele]
    refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
      (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ (M + r)))
  have htele_sum : HasSum tele
      (1 / (2 * Real.sqrt 2 * Real.sqrt Real.pi * (M : ℝ) ^ ((1 : ℝ) / 2))) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg htele_nn]
    have hpart : ∀ n : ℕ, ∑ r ∈ Finset.range n, tele r =
        (1 / (2 * Real.sqrt 2 * Real.sqrt Real.pi)) *
          (1 / Real.sqrt (M : ℝ) - 1 / Real.sqrt ((n + M : ℕ) : ℝ)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp only [tele]
        rw [show M + n + 1 = n + 1 + M by omega, show M + n = n + M by omega]
        ring
    simp_rw [hpart]
    have ht0 : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt ((n + M : ℕ) : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n + M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat M))
      refine h1.congr' (Eventually.of_forall fun n ↦ ?_)
      dsimp only
      have hpos : 0 ≤ ((n + M : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [Real.rpow_neg hpos, ← Real.sqrt_eq_rpow, one_div]
    have hlim := ((tendsto_const_nhds (x := 1 / Real.sqrt (M : ℝ))).sub ht0).const_mul
      (1 / (2 * Real.sqrt 2 * Real.sqrt Real.pi))
    have hlim_eq : (1 / (2 * Real.sqrt 2 * Real.sqrt Real.pi)) * (1 / Real.sqrt (M : ℝ) - 0) =
        1 / (2 * Real.sqrt 2 * Real.sqrt Real.pi * (M : ℝ) ^ ((1 : ℝ) / 2)) := by
      rw [sub_zero, Real.sqrt_eq_rpow (M : ℝ)]
      ring
    rwa [hlim_eq] at hlim
  rw [← htele_sum.tsum_eq]
  exact Summable.tsum_lt_tsum (i := 0) (fun r ↦ (hstep r).le) (hstep 0) htele_sum.summable
    hsum_even

/-- Upper bound $\sum_{r=M}^\infty a_{2r}(1) \le \frac{5}{8}\,b_{2M}(1)$ for all $M \ge 1$. -/
theorem tsum_binomCoeff_one_two_mul_le {M : ℕ} (hM : 1 ≤ M) :
    (∑' r : ℕ, binomCoeff 1 (2 * (M + r))) ≤ (5 / 8 : ℝ) * binomTailTerm 1 (2 * M) := by
  let f : ℕ → ℝ := fun m ↦ binomCoeff 1 (2 * M + m)
  have hsum_all : Summable f :=
    (hasSum_binomCoeff_from zero_lt_one (by norm_num) (by omega : 1 ≤ 2 * M)).summable
  have hsum_even : Summable (fun r : ℕ ↦ f (2 * r)) :=
    hsum_all.comp_injective (mul_right_injective₀ (by norm_num : 2 ≠ 0))
  have hsum_odd : Summable (fun r : ℕ ↦ f (2 * r + 1)) :=
    hsum_all.comp_injective fun a b hab ↦ by omega
  have heven_odd :
      (∑' r : ℕ, f (2 * r)) + (∑' r : ℕ, f (2 * r + 1)) = binomTailTerm 1 (2 * M) := by
    rw [tsum_even_add_odd hsum_even hsum_odd,
      tsum_binomCoeff_from zero_lt_one (by norm_num) (by omega : 1 ≤ 2 * M)]
  have hshift := hsum_even.tsum_eq_zero_add
  have hzero : f (2 * 0) = binomCoeff 1 (2 * M) := by simp [f]
  rw [hzero] at hshift
  have hanti := binomCoeff_strictAntiOn zero_lt_one (by norm_num)
  have hle_odd : (∑' r : ℕ, f (2 * (r + 1))) ≤ ∑' r : ℕ, f (2 * r + 1) := by
    refine Summable.tsum_le_tsum (fun r ↦ ?_)
      (hsum_even.comp_injective (add_left_injective 1)) hsum_odd
    exact (hanti (mem_Ici.mpr (by omega : 1 ≤ 2 * M + (2 * r + 1)))
      (mem_Ici.mpr (by omega : 1 ≤ 2 * M + 2 * (r + 1))) (by omega)).le
  have ha2M : binomCoeff 1 (2 * M) ≤ (1 / 4 : ℝ) * binomTailTerm 1 (2 * M) := by
    rw [binomCoeff_eq_div_mul_binomTailTerm zero_lt_one (by norm_num) (by omega : 1 ≤ 2 * M),
      Nat.cast_mul, Nat.cast_ofNat]
    have hM_pos : 0 < (2 * (M : ℝ)) := by positivity
    have hbt : 0 < binomTailTerm 1 (2 * M) := by
      rw [binomTailTerm_def, Nat.cast_mul, Nat.cast_ofNat]
      refine div_pos (Real.Gamma_pos_of_pos ?_)
        (mul_pos (Real.Gamma_pos_of_pos (by norm_num)) (Real.Gamma_pos_of_pos hM_pos))
      have : (1 : ℝ) ≤ M := by exact_mod_cast hM
      linarith
    refine mul_le_mul_of_nonneg_right ?_ hbt.le
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    rw [show 2 * (2 * (M : ℝ)) = 4 * (M : ℝ) by ring]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hcongr : (∑' r : ℕ, binomCoeff 1 (2 * (M + r))) = ∑' r : ℕ, f (2 * r) :=
    tsum_congr fun r ↦ by dsimp only [f]; rw [Nat.mul_add]
  rw [hcongr]
  linarith

private lemma gamma_half_div_lt {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) :
    Real.Gamma ((r : ℝ) + 1 / 2) / Real.Gamma ((r : ℝ) + ((d : ℝ) + 1) / 2) <
      1 / (r : ℝ) ^ ((d : ℝ) / 2) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hr_pos : 0 < (r : ℝ) := by linarith
    match d with
    | 0 => omega
    | 1 =>
      rw [Nat.cast_one, show (r : ℝ) + (1 + 1) / 2 = (r : ℝ) + 1 by ring, ← Real.sqrt_eq_rpow]
      have hle := gamma_sub_le_rpow_mul_gamma (β := 1 / 2) (by norm_num) (by norm_num)
        (m := r + 2) (by omega)
      rw [Nat.cast_add, Nat.cast_ofNat,
        show (r : ℝ) + 2 - 1 / 2 = ((r : ℝ) + 1 / 2) + 1 by ring,
        Real.Gamma_add_one (by positivity),
        show (r : ℝ) + 2 - 1 = (r : ℝ) + 1 by ring,
        show (r : ℝ) + 2 = ((r : ℝ) + 1) + 1 by ring,
        Real.Gamma_add_one (by positivity)] at hle
      have hsq_r1 : ((r : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * ((r : ℝ) + 1) =
          Real.sqrt ((r : ℝ) + 1) := by
        rw [Real.sqrt_eq_rpow, show ((r : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * ((r : ℝ) + 1) =
          ((r : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * ((r : ℝ) + 1) ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add (by positivity)]
        congr 1; ring
      rw [← mul_assoc, hsq_r1] at hle
      have hGr1 : 0 < Real.Gamma ((r : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
      have hdiv_le : Real.Gamma ((r : ℝ) + 1 / 2) / Real.Gamma ((r : ℝ) + 1) ≤
          Real.sqrt ((r : ℝ) + 1) / ((r : ℝ) + 1 / 2) := by
        rw [div_le_div_iff₀ hGr1 (by positivity)]
        linarith
      refine lt_of_le_of_lt hdiv_le ?_
      have hsqr : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hr_pos
      rw [div_lt_div_iff₀ (by positivity) hsqr, one_mul, ← Real.sqrt_mul (by positivity)]
      have hlt_sq : Real.sqrt (((r : ℝ) + 1) * (r : ℝ)) <
          Real.sqrt (((r : ℝ) + 1 / 2) ^ 2) :=
        Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
      rwa [Real.sqrt_sq (by positivity)] at hlt_sq
    | 2 =>
      rw [Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one,
        show (r : ℝ) + (2 + 1) / 2 = ((r : ℝ) + 1 / 2) + 1 by ring,
        Real.Gamma_add_one (by positivity),
        mul_comm ((r : ℝ) + 1 / 2), div_mul_eq_div_div,
        div_self (Real.Gamma_pos_of_pos (by positivity)).ne']
      exact one_div_lt_one_div_of_lt hr_pos (by linarith)
    | d' + 3 =>
      have hprev := ih (d' + 1) (by omega) (by omega)
      have hd'_pos : 0 < (((d' + 1 : ℕ) : ℝ) + 1) / 2 := by positivity
      rw [show ((d' + 3 : ℕ) : ℝ) = ((d' + 1 : ℕ) : ℝ) + 2 by push_cast; ring,
        show (r : ℝ) + (((d' + 1 : ℕ) : ℝ) + 2 + 1) / 2 =
          ((r : ℝ) + (((d' + 1 : ℕ) : ℝ) + 1) / 2) + 1 by ring,
        Real.Gamma_add_one (by positivity),
        show (((d' + 1 : ℕ) : ℝ) + 2) / 2 = ((d' + 1 : ℕ) : ℝ) / 2 + 1 by ring,
        Real.rpow_add hr_pos, Real.rpow_one,
        mul_comm ((r : ℝ) + (((d' + 1 : ℕ) : ℝ) + 1) / 2), ← div_div,
        show (Real.Gamma ((r : ℝ) + 1 / 2) /
          Real.Gamma ((r : ℝ) + (((d' + 1 : ℕ) : ℝ) + 1) / 2)) /
          ((r : ℝ) + (((d' + 1 : ℕ) : ℝ) + 1) / 2) =
          (Real.Gamma ((r : ℝ) + 1 / 2) /
            Real.Gamma ((r : ℝ) + (((d' + 1 : ℕ) : ℝ) + 1) / 2)) *
            (1 / ((r : ℝ) + (((d' + 1 : ℕ) : ℝ) + 1) / 2)) by ring,
        show 1 / ((r : ℝ) ^ (((d' + 1 : ℕ) : ℝ) / 2) * (r : ℝ)) =
          (1 / (r : ℝ) ^ (((d' + 1 : ℕ) : ℝ) / 2)) * (1 / (r : ℝ)) by ring]
      refine mul_lt_mul'' hprev ?_ (by positivity) (by positivity)
      exact one_div_lt_one_div_of_lt hr_pos (by linarith)

/-- Strict upper bound $\frac{(1/2)_r}{((d+1)/2)_r} < \frac{\Gamma(\frac{d+1}{2})}
{\Gamma(\frac{1}{2})} \frac{1}{r^{d/2}}$ for all $d \ge 1$ and $r \ge 1$. -/
theorem pochhammer_half_div_lt {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) :
    pochhammer (1 / 2) r / pochhammer (((d : ℝ) + 1) / 2) r <
      (Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma (1 / 2)) * (1 / (r : ℝ) ^ ((d : ℝ) / 2)) := by
  have h1 : pochhammer (1 / 2) r =
      Real.Gamma ((r : ℝ) + 1 / 2) / Real.Gamma (1 / 2) := by
    rw [pochhammer_eq_gamma_div_gamma r (fun k _ ↦ by positivity)
      (Real.Gamma_pos_of_pos (by norm_num)).ne', add_comm]
  have h2 : pochhammer (((d : ℝ) + 1) / 2) r =
      Real.Gamma ((r : ℝ) + ((d : ℝ) + 1) / 2) / Real.Gamma (((d : ℝ) + 1) / 2) := by
    rw [pochhammer_eq_gamma_div_gamma r (fun k _ ↦ by positivity)
      (Real.Gamma_pos_of_pos (by positivity)).ne', add_comm]
  have hG1 : 0 < Real.Gamma (1 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hGd : 0 < Real.Gamma (((d : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hGrd : 0 < Real.Gamma ((r : ℝ) + ((d : ℝ) + 1) / 2) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hrew : pochhammer (1 / 2) r / pochhammer (((d : ℝ) + 1) / 2) r =
      (Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma (1 / 2)) *
        (Real.Gamma ((r : ℝ) + 1 / 2) / Real.Gamma ((r : ℝ) + ((d : ℝ) + 1) / 2)) := by
    rw [h1, h2]
    field_simp [hG1.ne', hGd.ne', hGrd.ne']
  rw [hrew]
  exact mul_lt_mul_of_pos_left (gamma_half_div_lt hd hr) (div_pos hGd hG1)

end Papers.arxiv_2502_15984
