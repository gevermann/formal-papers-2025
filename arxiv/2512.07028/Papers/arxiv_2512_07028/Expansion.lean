module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Halina Wiśniewska, "Some inequalities for
   Gurland's ratio of the gamma functions", arXiv:2512.07028,
   https://arxiv.org/abs/2512.07028. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07028.Product

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Finite Hurwitz-Zeta Expansion and Bilateral Inequalities for Gurland's Ratio

Main theorems and corollaries of Halina Wiśniewska, *"Some inequalities for Gurland's ratio of the
gamma functions"* (`arXiv:2512.07028`, Section 2): the Maclaurin expansion of `-\ln(1 - c)` with
Lagrange remainder (`(\ref{t5})`), the finite `m`-term Hurwitz-zeta expansion of
`\ln \mathcal{G}_\star(x, y)` with explicit remainder bounds (Theorem 1, `\ref{tw-zmi}`),
uniform remainder bounds and convergence when `Q(x, y) < 1` (Corollary 1, `\ref{wn1}`), bilateral
upper and lower bounds (Corollary 2, `\ref{wn2}`), and intermediate-value localization of the
mean-value parameter `t(x, y)` (Corollary 3, `\ref{wn3}`).

## Main declarations

* `Papers.arxiv_2512_07028.neg_log_one_sub_lagrange_remainder`,
  `Papers.arxiv_2512_07028.neg_log_one_sub_sub_partial_sum_bounds`,
  `Papers.arxiv_2512_07028.neg_log_one_sub_sub_partial_sum_strict_bounds`:
  Maclaurin expansion of `-\ln(1 - c)` with Lagrange remainder `\frac{1}{m}(1 - \theta)^{-m} c^m`
  for `\theta \in (0, c)` and two-sided remainder bounds for `0 \le c < 1`.
* `Papers.arxiv_2512_07028.tsum_gurlandLogPartialSum_eq`,
  `Papers.arxiv_2512_07028.exists_lagrange_seq_gurlandLogRemainder`,
  `Papers.arxiv_2512_07028.gurlandStarRatio_log_expansion`,
  `Papers.arxiv_2512_07028.gurlandLogRemainder_nonneg`,
  `Papers.arxiv_2512_07028.gurlandLogRemainder_le_errorBound`,
  `Papers.arxiv_2512_07028.gurlandLogRemainder_pos_of_ne`,
  `Papers.arxiv_2512_07028.gurlandLogRemainder_lt_errorBound_of_ne`,
  `Papers.arxiv_2512_07028.gurlandRatio_eq_mul_exp_expansion`:
  Theorem 1 (`\ref{tw-zmi}`): finite expansion of `\ln \mathcal{G}_\star(x, y)` and
  exponential identity for `\mathcal{G}(x, y)`.
* `Papers.arxiv_2512_07028.gurlandLogRemainder_le_unifBound`,
  `Papers.arxiv_2512_07028.tendsto_gurlandUnifBound_zero`,
  `Papers.arxiv_2512_07028.gurlandRatioQ_one_two_lt_one`,
  `Papers.arxiv_2512_07028.tendsto_gurlandLogPartialSum`,
  `Papers.arxiv_2512_07028.hasSum_gurlandLogSeries`,
  `Papers.arxiv_2512_07028.tsum_gurlandLogSeries_eq_log_gurlandStarRatio`:
  Corollary 1 (`\ref{wn1}`): uniform remainder bound `V_m(x, y)` and series convergence under
  `Q(x, y) < 1`.
* `Papers.arxiv_2512_07028.hurwitzZetaReal_two_le_log_gurlandStarRatio`,
  `Papers.arxiv_2512_07028.log_gurlandStarRatio_le_hurwitzZetaReal_two`,
  `Papers.arxiv_2512_07028.gurlandStarRatio_log_bilateral_bounds`,
  `Papers.arxiv_2512_07028.hurwitzZetaReal_two_lt_log_gurlandStarRatio_of_ne`,
  `Papers.arxiv_2512_07028.log_gurlandStarRatio_lt_hurwitzZetaReal_two_of_ne`:
  Corollary 2 (`\ref{wn2}`): non-strict and strict bilateral bounds for `\ln \mathcal{G}_\star`.
* `Papers.arxiv_2512_07028.exists_mem_Icc_log_gurlandStarRatio_eq`,
  `Papers.arxiv_2512_07028.existsUnique_mem_Ioo_log_gurlandStarRatio_eq`,
  `Papers.arxiv_2512_07028.gurlandMeanParam`,
  `Papers.arxiv_2512_07028.gurlandMeanParam_mem_Icc`,
  `Papers.arxiv_2512_07028.gurlandMeanParam_spec`,
  `Papers.arxiv_2512_07028.gurlandMeanParam_mem_Ioo_of_ne`,
  `Papers.arxiv_2512_07028.gurlandMeanParam_eq_of_ne`,
  `Papers.arxiv_2512_07028.gurlandMeanParam_self`,
  `Papers.arxiv_2512_07028.gurlandMeanParam_symm`:
  Corollary 3 (`\ref{wn3}`): closed-interval existence for all `x, y > 0`, open-interval
  existence and uniqueness for `x \ne y`, and properties of the canonical parameter `t(x, y)`.

## Source correspondence

* `Inequalities_for_Gurlands_ratio.tex` (`arXiv:2512.07028`):
  - Eq. `(\ref{t5})` (l. 205): `Papers.arxiv_2512_07028.neg_log_one_sub_lagrange_remainder`.
  - Theorem 1 (`\ref{tw-zmi}`, ll. 89–97, `(\ref{dwie-gw})`, `(\ref{p5})`, `(\ref{j-1})`,
    `(\ref{pp0})`, `(\ref{pp11})`, and ll. 276–280):
    `Papers.arxiv_2512_07028.exists_lagrange_seq_gurlandLogRemainder`,
    `Papers.arxiv_2512_07028.gurlandStarRatio_log_expansion`,
    `Papers.arxiv_2512_07028.gurlandRatio_eq_mul_exp_expansion`.
  - Corollary 1 (`\ref{wn1}`, ll. 101–117, `(\ref{pp2})`):
    `Papers.arxiv_2512_07028.gurlandLogRemainder_le_unifBound`,
    `Papers.arxiv_2512_07028.tendsto_gurlandLogPartialSum`,
    `Papers.arxiv_2512_07028.hasSum_gurlandLogSeries`.
  - Corollary 2 (`\ref{wn2}`, ll. 121–126):
    `Papers.arxiv_2512_07028.hurwitzZetaReal_two_le_log_gurlandStarRatio`,
    `Papers.arxiv_2512_07028.log_gurlandStarRatio_le_hurwitzZetaReal_two`,
    `Papers.arxiv_2512_07028.gurlandStarRatio_log_bilateral_bounds`.
  - Corollary 3 (`\ref{wn3}`, ll. 130–135 & proof l. 392):
    `Papers.arxiv_2512_07028.exists_mem_Icc_log_gurlandStarRatio_eq`,
    `Papers.arxiv_2512_07028.existsUnique_mem_Ioo_log_gurlandStarRatio_eq`,
    `Papers.arxiv_2512_07028.gurlandMeanParam`.

## Formalization notes

See `Papers/arxiv_2512_07028/Errata.lean` and `Papers/arxiv_2512_07028/README.md` regarding the
diagonal case `x = y > 0` in Corollary 3 (`\ref{wn3}`, `Inequalities_for_Gurlands_ratio.tex:131`).
-/

public section

namespace Papers.arxiv_2512_07028

open Filter Finset Set Topology

/-! ### Maclaurin Remainder of `-ln(1 - c)` (`(\ref{t5})`) -/

private lemma hasDerivAt_neg_log_one_sub_sub_partial_sum (m : ℕ) {t : ℝ} (ht : t < 1) :
    HasDerivAt
      (fun u : ℝ ↦ -Real.log (1 - u) - ∑ k ∈ Finset.Ico 1 m, (1 / (k : ℝ)) * u ^ k)
      (t ^ (m - 1) / (1 - t)) t := by
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht.ne'
  have hlog : HasDerivAt (fun u : ℝ ↦ -Real.log (1 - u)) (1 / (1 - t)) t := by
    have h := (((hasDerivAt_id' t).const_sub (1 : ℝ)).log h1t).neg
    convert h using 1
    ring
  have hsum : HasDerivAt
      (fun u : ℝ ↦ ∑ k ∈ Finset.Ico 1 m, (1 / (k : ℝ)) * u ^ k)
      (∑ k ∈ Finset.Ico 1 m, t ^ (k - 1)) t := by
    refine HasDerivAt.fun_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h := (hasDerivAt_pow k t).const_mul (1 / (k : ℝ))
    convert h using 1
    field_simp
  have hgeom : (1 - t) * ∑ k ∈ Finset.Ico 1 m, t ^ (k - 1) = 1 - t ^ (m - 1) := by
    have hshift : ∑ k ∈ Finset.Ico 1 m, t ^ (k - 1) = ∑ j ∈ Finset.range (m - 1), t ^ j := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
    rw [hshift, mul_comm, geom_sum_mul_neg]
  have hderiv_eq : 1 / (1 - t) - ∑ k ∈ Finset.Ico 1 m, t ^ (k - 1) = t ^ (m - 1) / (1 - t) := by
    rw [div_sub' h1t]
    congr 1
    linarith [hgeom]
  rw [← hderiv_eq]
  exact hlog.sub hsum

/-- Maclaurin expansion of `-\ln(1 - c)` with Lagrange remainder (`(\ref{t5})`, l. 205):
for `0 < c < 1` and `m ≥ 1`, there exists `\theta \in (0, c)` such that
`-\ln(1 - c) = \sum_{k=1}^{m-1} \frac{c^k}{k} + \frac{1}{m}(1 - \theta)^{-m} c^m`. -/
theorem neg_log_one_sub_lagrange_remainder {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1) :
    ∃ θ ∈ Set.Ioo 0 c,
      -Real.log (1 - c) =
        (∑ k ∈ Finset.Ico 1 m, (1 / (k : ℝ)) * c ^ k) +
          (1 / (m : ℝ)) * (1 - θ) ^ (-(m : ℝ)) * c ^ m := by
  let g : ℝ → ℝ := fun u ↦ -Real.log (1 - u) - ∑ k ∈ Finset.Ico 1 m, (1 / (k : ℝ)) * u ^ k
  let h : ℝ → ℝ := fun u ↦ (1 / (m : ℝ)) * u ^ m
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hg_cont : ContinuousOn g (Set.Icc 0 c) := by
    refine ContinuousOn.sub ?_ (by fun_prop)
    refine ContinuousOn.neg (ContinuousOn.log ?_ ?_)
    · exact (continuous_const.sub continuous_id).continuousOn
    · intro u hu
      have hu1 : u ≤ c := (Set.mem_Icc.mp hu).2
      linarith
  have hh_cont : ContinuousOn h (Set.Icc 0 c) :=
    (continuous_const.mul (continuous_pow m)).continuousOn
  have hg_deriv : ∀ u ∈ Set.Ioo 0 c, HasDerivAt g (u ^ (m - 1) / (1 - u)) u := by
    intro u hu
    exact hasDerivAt_neg_log_one_sub_sub_partial_sum m ((Set.mem_Ioo.mp hu).2.trans hc1)
  have hh_deriv : ∀ u ∈ Set.Ioo 0 c, HasDerivAt h (u ^ (m - 1)) u := by
    intro u _
    have hd := (hasDerivAt_pow m u).const_mul (1 / (m : ℝ))
    convert hd using 1
    field_simp
  obtain ⟨θ₁, hθ₁_mem, hratio⟩ :=
    exists_ratio_hasDerivAt_eq_ratio_slope g (fun u ↦ u ^ (m - 1) / (1 - u)) hc0 hg_cont hg_deriv
      h (fun u ↦ u ^ (m - 1)) hh_cont hh_deriv
  have hg0 : g 0 = 0 := by
    have hsum0 : ∑ k ∈ Finset.Ico 1 m, (1 / (k : ℝ)) * (0 : ℝ) ^ k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk0 : k ≠ 0 := by
        have := (Finset.mem_Ico.mp hk).1
        omega
      simp [hk0]
    dsimp only [g]
    rw [hsum0]
    simp
  have hh0 : h 0 = 0 := by
    have hm_ne : m ≠ 0 := by omega
    simp [h, hm_ne]
  have hθ₁_pos : 0 < θ₁ := (Set.mem_Ioo.mp hθ₁_mem).1
  have hθ₁_lt_c : θ₁ < c := (Set.mem_Ioo.mp hθ₁_mem).2
  have hθ₁_pow_ne : θ₁ ^ (m - 1) ≠ 0 := pow_ne_zero _ hθ₁_pos.ne'
  rw [hg0, hh0, sub_zero, sub_zero] at hratio
  have hgc : g c = (1 / (m : ℝ)) * (1 - θ₁)⁻¹ * c ^ m := by
    have hmul : g c * θ₁ ^ (m - 1) = (h c * (1 - θ₁)⁻¹) * θ₁ ^ (m - 1) := by
      calc
        g c * θ₁ ^ (m - 1) = h c * (θ₁ ^ (m - 1) / (1 - θ₁)) := hratio.symm
        _ = (h c * (1 - θ₁)⁻¹) * θ₁ ^ (m - 1) := by ring
    have heq := mul_right_cancel₀ hθ₁_pow_ne hmul
    rw [heq]
    simp only [h]
    ring
  let φ : ℝ → ℝ := fun u ↦ (1 - u) ^ (-(m : ℝ))
  have hφ_cont : ContinuousOn φ (Set.Icc 0 c) := by
    refine ContinuousOn.rpow_const ?_ (fun u hu ↦ Or.inl ?_)
    · exact (continuous_const.sub continuous_id).continuousOn
    · have hu1 : u ≤ c := (Set.mem_Icc.mp hu).2
      linarith
  have hφ0 : φ 0 = 1 := by simp [φ]
  have h1θ₁_pos : 0 < 1 - θ₁ := by linarith
  have h1c_pos : 0 < 1 - c := by linarith
  have hgt1 : 1 < (1 - θ₁)⁻¹ := (one_lt_inv₀ h1θ₁_pos).mpr (by linarith)
  have hlt_inv : (1 - θ₁)⁻¹ < (1 - c)⁻¹ := inv_strictAnti₀ h1c_pos (by linarith)
  have hinv_le : (1 - c)⁻¹ ≤ φ c := by
    have hpow_le : (1 - c) ^ m ≤ (1 - c) ^ 1 :=
      pow_le_pow_of_le_one h1c_pos.le (by linarith) hm
    rw [pow_one] at hpow_le
    simp only [φ, Real.rpow_neg h1c_pos.le, Real.rpow_natCast]
    exact inv_anti₀ (pow_pos h1c_pos m) hpow_le
  have hmem_iv : (1 - θ₁)⁻¹ ∈ Set.Icc (φ 0) (φ c) :=
    ⟨by linarith, hlt_inv.le.trans hinv_le⟩
  obtain ⟨θ, hθ_icc, hφθ⟩ := intermediate_value_Icc hc0.le hφ_cont hmem_iv
  have hθ_ne0 : θ ≠ 0 := fun h0 ↦ by
    rw [h0, hφ0] at hφθ
    linarith
  have hθ_nec : θ ≠ c := fun hc_eq ↦ by
    rw [hc_eq] at hφθ
    linarith
  refine ⟨θ, ⟨lt_of_le_of_ne (Set.mem_Icc.mp hθ_icc).1 hθ_ne0.symm,
    lt_of_le_of_ne (Set.mem_Icc.mp hθ_icc).2 hθ_nec⟩, ?_⟩
  have hgc' : -Real.log (1 - c) = (∑ k ∈ Finset.Ico 1 m, (1 / (k : ℝ)) * c ^ k) + g c := by
    simp [g]
  rw [hgc', hgc, ← hφθ]

/-- Two-sided remainder bounds for `-\ln(1 - c) - \sum_{k=1}^{m-1} c^k / k` (`0 ≤ c < 1`,
`m ≥ 1`). -/
theorem neg_log_one_sub_sub_partial_sum_bounds {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c < 1) :
    0 ≤ -Real.log (1 - c) - ∑ k ∈ Finset.Ico 1 m, (1 / (k : ℝ)) * c ^ k ∧
      -Real.log (1 - c) - ∑ k ∈ Finset.Ico 1 m, (1 / (k : ℝ)) * c ^ k ≤
        (1 / (m : ℝ)) * (c / (1 - c)) ^ m := by
  rcases eq_or_lt_of_le hc0 with rfl | hc_pos
  · have hsum0 : ∑ k ∈ Finset.Ico 1 m, (1 / (k : ℝ)) * (0 : ℝ) ^ k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk0 : k ≠ 0 := by
        have := (Finset.mem_Ico.mp hk).1
        omega
      simp [hk0]
    have hm0 : m ≠ 0 := by omega
    rw [hsum0]
    simp [hm0]
  · obtain ⟨θ, hθ_mem, hexp⟩ := neg_log_one_sub_lagrange_remainder hm hc_pos hc1
    have hθ0 : 0 < θ := (Set.mem_Ioo.mp hθ_mem).1
    have hθc : θ < c := (Set.mem_Ioo.mp hθ_mem).2
    have h1θ : 0 < 1 - θ := by linarith
    have h1c : 0 < 1 - c := by linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrem : -Real.log (1 - c) - ∑ k ∈ Finset.Ico 1 m, (1 / (k : ℝ)) * c ^ k =
        (1 / (m : ℝ)) * (1 - θ) ^ (-(m : ℝ)) * c ^ m := by
      linarith
    rw [hrem]
    refine ⟨by positivity, ?_⟩
    have hpow : (1 - θ) ^ (-(m : ℝ)) ≤ (1 - c) ^ (-(m : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos h1c (by linarith) (by linarith : -(m : ℝ) ≤ 0)
    have hrhs : (1 / (m : ℝ)) * (1 - c) ^ (-(m : ℝ)) * c ^ m =
        (1 / (m : ℝ)) * (c / (1 - c)) ^ m := by
      rw [Real.rpow_neg h1c.le, Real.rpow_natCast, div_pow]
      ring
    rw [← hrhs]
    gcongr

/-- Strict two-sided remainder bounds for `0 < c < 1` and `m ≥ 1`. -/
theorem neg_log_one_sub_sub_partial_sum_strict_bounds {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1) :
    0 < -Real.log (1 - c) - ∑ k ∈ Finset.Ico 1 m, (1 / (k : ℝ)) * c ^ k ∧
      -Real.log (1 - c) - ∑ k ∈ Finset.Ico 1 m, (1 / (k : ℝ)) * c ^ k <
        (1 / (m : ℝ)) * (c / (1 - c)) ^ m := by
  obtain ⟨θ, hθ_mem, hexp⟩ := neg_log_one_sub_lagrange_remainder hm hc0 hc1
  have hθ0 : 0 < θ := (Set.mem_Ioo.mp hθ_mem).1
  have hθc : θ < c := (Set.mem_Ioo.mp hθ_mem).2
  have h1θ : 0 < 1 - θ := by linarith
  have h1c : 0 < 1 - c := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrem : -Real.log (1 - c) - ∑ k ∈ Finset.Ico 1 m, (1 / (k : ℝ)) * c ^ k =
      (1 / (m : ℝ)) * (1 - θ) ^ (-(m : ℝ)) * c ^ m := by
    linarith
  rw [hrem]
  refine ⟨by positivity, ?_⟩
  have hpow : (1 - θ) ^ (-(m : ℝ)) < (1 - c) ^ (-(m : ℝ)) := by
    rw [Real.rpow_neg h1θ.le, Real.rpow_neg h1c.le, Real.rpow_natCast, Real.rpow_natCast]
    exact inv_strictAnti₀ (pow_pos h1c m) (pow_lt_pow_left₀ (by linarith) h1c.le (by omega))
  have hrhs : (1 / (m : ℝ)) * (1 - c) ^ (-(m : ℝ)) * c ^ m =
      (1 / (m : ℝ)) * (c / (1 - c)) ^ m := by
    rw [Real.rpow_neg h1c.le, Real.rpow_natCast, div_pow]
    ring
  rw [← hrhs]
  have hcm_pos : 0 < c ^ m := pow_pos hc0 m
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hpow (by positivity)) hcm_pos

/-! ### Theorem 1: Finite Hurwitz-Zeta Expansion (`\ref{tw-zmi}`) -/

private lemma summable_gurlandRatioCoeff_pow {k : ℕ} (hk : 1 ≤ k) {x y : ℝ} (hx : 0 < x)
    (hy : 0 < y) :
    Summable fun n : ℕ+ ↦ gurlandRatioCoeff n x y ^ k := by
  have h2k : (1 : ℝ) < (2 * k : ℕ) := by exact_mod_cast show 1 < 2 * k by omega
  have hm_pos : 0 < 1 + (x + y) / 2 := by linarith
  have hsum_z := (summable_hurwitzZetaReal h2k hm_pos).mul_left (((x - y) / 2) ^ (2 * k))
  simp_rw [gurlandRatioCoeff_def]
  refine (summable_pnat_iff_summable_succ
    (f := fun n : ℕ ↦ (((x - y) / 2) ^ 2 / ((n : ℝ) + (x + y) / 2) ^ 2) ^ k)).mpr ?_
  refine hsum_z.congr fun n ↦ ?_
  rw [div_pow, div_pow, ← pow_mul, ← pow_mul, Real.rpow_neg (by positivity), Real.rpow_natCast,
    div_eq_mul_inv, div_pow, div_eq_mul_inv]
  congr 1
  congr 1
  push_cast
  ring

private lemma summable_gurlandLogPartialSum_term (m : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Summable fun n : ℕ+ ↦
      ∑ k ∈ Finset.Ico 1 m, (1 / (k : ℝ)) * gurlandRatioCoeff n x y ^ k := by
  refine summable_sum fun k hk ↦ ?_
  exact (summable_gurlandRatioCoeff_pow (Finset.mem_Ico.mp hk).1 hx hy).mul_left _

private lemma tsum_gurlandRatioCoeff_pow_eq (k : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (∑' n : ℕ+, gurlandRatioCoeff n x y ^ k) =
      ((x - y) / 2) ^ (2 * k) * hurwitzZetaReal (2 * (k : ℝ)) (1 + (x + y) / 2) := by
  have heq : (fun n : ℕ+ ↦ gurlandRatioCoeff n x y ^ k) =
      fun n : ℕ+ ↦ ((x - y) / 2) ^ (2 * k) *
        (((n : ℕ) : ℝ) + (x + y) / 2) ^ (-(2 * (k : ℝ))) := by
    ext n
    have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
    rw [gurlandRatioCoeff_def, div_pow, ← pow_mul, ← pow_mul,
      Real.rpow_neg (by positivity), show 2 * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, div_eq_mul_inv]
  rw [heq, tsum_mul_left, tsum_pnat_inv_add_pow_eq_hurwitzZetaReal k ((x + y) / 2)]

/-- Summation-interchange identity `(\ref{pp11})` (l. 256):
`\sum_{n=1}^\infty \sum_{k=1}^{m-1} \frac{c_n(x,y)^k}{k} = S_m(x, y)` for `x, y > 0`. -/
theorem tsum_gurlandLogPartialSum_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (m : ℕ) :
    (∑' n : ℕ+, ∑ k ∈ Finset.Ico 1 m, (1 / (k : ℝ)) * gurlandRatioCoeff n x y ^ k) =
      gurlandLogPartialSum m x y := by
  rw [Summable.tsum_finsetSum]
  · rw [gurlandLogPartialSum_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [tsum_mul_left, tsum_gurlandRatioCoeff_pow_eq k hx hy]
    ring
  · intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    exact (summable_gurlandRatioCoeff_pow hk1 hx hy).mul_left _

private lemma log_gurlandFactor_eq_neg_log_one_sub (n : ℕ+) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (gurlandFactor n x y) = -Real.log (1 - gurlandRatioCoeff n x y) := by
  have hc1 : 0 < 1 - gurlandRatioCoeff n x y :=
    sub_pos.mpr (gurlandRatioCoeff_lt_one n hx hy)
  rw [gurlandFactor_eq_one_sub_inv n hx hy, Real.log_inv]

/-- Lagrange-remainder series representation of `R_m(x, y)` from the proof of Theorem 1
(`(\ref{p5})`–`(\ref{j-1})`, ll. 214–227): for `x, y > 0` with `x ≠ y` and `m ≥ 2`, there exists
a sequence `\theta_n \in (0, c_n(x, y))` such that
`R_m(x, y) = \sum_{n=1}^\infty \frac{1}{m}\left(\frac{c_n(x, y)}{1 - \theta_n}\right)^m`. -/
theorem exists_lagrange_seq_gurlandLogRemainder {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y)
    {m : ℕ} (hm : 2 ≤ m) :
    ∃ θ : ℕ+ → ℝ,
      (∀ n : ℕ+, θ n ∈ Set.Ioo 0 (gurlandRatioCoeff n x y)) ∧
      HasSum (fun n : ℕ+ ↦ (1 / (m : ℝ)) * (gurlandRatioCoeff n x y / (1 - θ n)) ^ m)
        (gurlandLogRemainder m x y) := by
  have hm1 : 1 ≤ m := le_trans (by decide) hm
  have hex : ∀ n : ℕ+, ∃ θ ∈ Set.Ioo 0 (gurlandRatioCoeff n x y),
      Real.log (gurlandFactor n x y) -
          (∑ k ∈ Finset.Ico 1 m, (1 / (k : ℝ)) * gurlandRatioCoeff n x y ^ k) =
        (1 / (m : ℝ)) * (gurlandRatioCoeff n x y / (1 - θ)) ^ m := by
    intro n
    obtain ⟨θ, hθ_mem, hexp⟩ := neg_log_one_sub_lagrange_remainder hm1
      (gurlandRatioCoeff_pos_of_ne n hx hy hne) (gurlandRatioCoeff_lt_one n hx hy)
    refine ⟨θ, hθ_mem, ?_⟩
    have h1θ : 0 < 1 - θ := by
      have hlt := (Set.mem_Ioo.mp hθ_mem).2.trans (gurlandRatioCoeff_lt_one n hx hy)
      linarith
    rw [log_gurlandFactor_eq_neg_log_one_sub n hx hy]
    have hsub : -Real.log (1 - gurlandRatioCoeff n x y) -
        ∑ k ∈ Finset.Ico 1 m, (1 / (k : ℝ)) * gurlandRatioCoeff n x y ^ k =
        (1 / (m : ℝ)) * (1 - θ) ^ (-(m : ℝ)) * gurlandRatioCoeff n x y ^ m := by
      linarith
    rw [hsub, Real.rpow_neg h1θ.le, Real.rpow_natCast, div_pow, div_eq_mul_inv]
    ring
  choose θ hθ_mem hθ_eq using hex
  refine ⟨θ, hθ_mem, ?_⟩
  have hdiff : HasSum
      (fun n : ℕ+ ↦ Real.log (gurlandFactor n x y) -
        ∑ k ∈ Finset.Ico 1 m, (1 / (k : ℝ)) * gurlandRatioCoeff n x y ^ k)
      (gurlandLogRemainder m x y) := by
    rw [gurlandLogRemainder_def]
    have hs1 := hasSum_log_gurlandFactor hx hy
    have hs2 : HasSum
        (fun n : ℕ+ ↦ ∑ k ∈ Finset.Ico 1 m, (1 / (k : ℝ)) * gurlandRatioCoeff n x y ^ k)
        (gurlandLogPartialSum m x y) := by
      rw [← tsum_gurlandLogPartialSum_eq hx hy m]
      exact (summable_gurlandLogPartialSum_term m hx hy).hasSum
    exact hs1.sub hs2
  exact hdiff.congr_fun fun n ↦ (hθ_eq n).symm

/-- Non-negativity of the remainder `R_m(x, y) ≥ 0` in Theorem 1 (`\ref{tw-zmi}`)
for all `x, y > 0` and `m ≥ 2`. -/
theorem gurlandLogRemainder_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {m : ℕ} (hm : 2 ≤ m) :
    0 ≤ gurlandLogRemainder m x y := by
  have hm1 : 1 ≤ m := le_trans (by decide) hm
  rw [gurlandLogRemainder_def, ← tsum_log_gurlandFactor_eq_log_gurlandStarRatio hx hy,
    ← tsum_gurlandLogPartialSum_eq hx hy m]
  have hs1 : Summable fun n : ℕ+ ↦ Real.log (gurlandFactor n x y) :=
    summable_log_gurlandFactor hx hy
  have hs2 := summable_gurlandLogPartialSum_term m hx hy
  rw [← hs1.tsum_sub hs2]
  refine tsum_nonneg fun n ↦ ?_
  rw [log_gurlandFactor_eq_neg_log_one_sub n hx hy]
  exact (neg_log_one_sub_sub_partial_sum_bounds hm1
    (gurlandRatioCoeff_nonneg n x y) (gurlandRatioCoeff_lt_one n hx hy)).1

/-- Remainder upper bound `R_m(x, y) ≤ \varepsilon_m(x, y)` in Theorem 1 (`\ref{tw-zmi}`)
for all `x, y > 0` and `m ≥ 2`. -/
theorem gurlandLogRemainder_le_errorBound {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {m : ℕ}
    (hm : 2 ≤ m) :
    gurlandLogRemainder m x y ≤ gurlandErrorBound m x y := by
  have hm1 : 1 ≤ m := le_trans (by decide) hm
  rw [gurlandLogRemainder_def, ← tsum_log_gurlandFactor_eq_log_gurlandStarRatio hx hy,
    ← tsum_gurlandLogPartialSum_eq hx hy m, gurlandErrorBound_def, ← tsum_mul_left]
  have hs1 : Summable fun n : ℕ+ ↦ Real.log (gurlandFactor n x y) :=
    summable_log_gurlandFactor hx hy
  have hs2 := summable_gurlandLogPartialSum_term m hx hy
  have hs3 : Summable fun n : ℕ+ ↦
      (1 / (m : ℝ)) * ((x - y) / 2) ^ (2 * m) *
        ((((n : ℕ) : ℝ) + x) ^ m * (((n : ℕ) : ℝ) + y) ^ m)⁻¹ :=
    (summable_inv_mul_add_pow hm1 hx hy).mul_left _
  rw [← hs1.tsum_sub hs2]
  refine (hs1.sub hs2).tsum_le_tsum (fun n ↦ ?_) hs3
  rw [log_gurlandFactor_eq_neg_log_one_sub n hx hy]
  have hb := (neg_log_one_sub_sub_partial_sum_bounds hm1
    (gurlandRatioCoeff_nonneg n x y) (gurlandRatioCoeff_lt_one n hx hy)).2
  have hdiv : gurlandRatioCoeff n x y / (1 - gurlandRatioCoeff n x y) =
      ((x - y) / 2) ^ 2 / (((n : ℝ) + x) * ((n : ℝ) + y)) :=
    gurlandRatioCoeff_div_one_sub n hx hy
  have hrhs : (1 / (m : ℝ)) * (gurlandRatioCoeff n x y / (1 - gurlandRatioCoeff n x y)) ^ m =
      (1 / (m : ℝ)) * ((x - y) / 2) ^ (2 * m) *
        ((((n : ℕ) : ℝ) + x) ^ m * (((n : ℝ) : ℝ) + y) ^ m)⁻¹ := by
    rw [hdiv, div_pow, ← pow_mul, mul_comm 2 m, mul_pow, div_eq_mul_inv]
    ring
  rwa [hrhs] at hb

/-- Strict positivity `0 < R_m(x, y)` in Theorem 1 when `x, y > 0`, `x ≠ y`, and `m ≥ 2`. -/
theorem gurlandLogRemainder_pos_of_ne {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) {m : ℕ}
    (hm : 2 ≤ m) :
    0 < gurlandLogRemainder m x y := by
  have hm1 : 1 ≤ m := le_trans (by decide) hm
  rw [gurlandLogRemainder_def, ← tsum_log_gurlandFactor_eq_log_gurlandStarRatio hx hy,
    ← tsum_gurlandLogPartialSum_eq hx hy m]
  have hs1 : Summable fun n : ℕ+ ↦ Real.log (gurlandFactor n x y) :=
    summable_log_gurlandFactor hx hy
  have hs2 := summable_gurlandLogPartialSum_term m hx hy
  rw [← hs1.tsum_sub hs2]
  have hterm1 : 0 < Real.log (gurlandFactor 1 x y) -
      ∑ k ∈ Finset.Ico 1 m, (1 / (k : ℝ)) * gurlandRatioCoeff 1 x y ^ k := by
    rw [log_gurlandFactor_eq_neg_log_one_sub 1 hx hy]
    exact (neg_log_one_sub_sub_partial_sum_strict_bounds hm1
      (gurlandRatioCoeff_pos_of_ne 1 hx hy hne) (gurlandRatioCoeff_lt_one 1 hx hy)).1
  refine lt_of_lt_of_le hterm1 ((hs1.sub hs2).le_tsum 1 fun n _ ↦ ?_)
  rw [log_gurlandFactor_eq_neg_log_one_sub n hx hy]
  exact (neg_log_one_sub_sub_partial_sum_bounds hm1
    (gurlandRatioCoeff_nonneg n x y) (gurlandRatioCoeff_lt_one n hx hy)).1

/-- Strict remainder upper bound `R_m(x, y) < \varepsilon_m(x, y)` when `x, y > 0`, `x ≠ y`,
and `m ≥ 2` (`(\ref{pp0})`, l. 239). -/
theorem gurlandLogRemainder_lt_errorBound_of_ne {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y)
    {m : ℕ} (hm : 2 ≤ m) :
    gurlandLogRemainder m x y < gurlandErrorBound m x y := by
  have hm1 : 1 ≤ m := le_trans (by decide) hm
  rw [gurlandLogRemainder_def, ← tsum_log_gurlandFactor_eq_log_gurlandStarRatio hx hy,
    ← tsum_gurlandLogPartialSum_eq hx hy m, gurlandErrorBound_def, ← tsum_mul_left]
  have hs1 : Summable fun n : ℕ+ ↦ Real.log (gurlandFactor n x y) :=
    summable_log_gurlandFactor hx hy
  have hs2 := summable_gurlandLogPartialSum_term m hx hy
  have hs3 : Summable fun n : ℕ+ ↦
      (1 / (m : ℝ)) * ((x - y) / 2) ^ (2 * m) *
        ((((n : ℕ) : ℝ) + x) ^ m * (((n : ℕ) : ℝ) + y) ^ m)⁻¹ :=
    (summable_inv_mul_add_pow hm1 hx hy).mul_left _
  rw [← hs1.tsum_sub hs2]
  have hpoint : ∀ n : ℕ+,
      Real.log (gurlandFactor n x y) -
        (∑ k ∈ Finset.Ico 1 m, (1 / (k : ℝ)) * gurlandRatioCoeff n x y ^ k) ≤
      (1 / (m : ℝ)) * ((x - y) / 2) ^ (2 * m) *
        ((((n : ℕ) : ℝ) + x) ^ m * (((n : ℝ) : ℝ) + y) ^ m)⁻¹ := by
    intro n
    rw [log_gurlandFactor_eq_neg_log_one_sub n hx hy]
    have hb := (neg_log_one_sub_sub_partial_sum_bounds hm1
      (gurlandRatioCoeff_nonneg n x y) (gurlandRatioCoeff_lt_one n hx hy)).2
    have hdiv := gurlandRatioCoeff_div_one_sub n hx hy
    have hrhs : (1 / (m : ℝ)) * (gurlandRatioCoeff n x y / (1 - gurlandRatioCoeff n x y)) ^ m =
        (1 / (m : ℝ)) * ((x - y) / 2) ^ (2 * m) *
          ((((n : ℕ) : ℝ) + x) ^ m * (((n : ℝ) : ℝ) + y) ^ m)⁻¹ := by
      rw [hdiv, div_pow, ← pow_mul, mul_comm 2 m, mul_pow, div_eq_mul_inv]
      ring
    rwa [hrhs] at hb
  have hstrict1 :
      Real.log (gurlandFactor 1 x y) -
        (∑ k ∈ Finset.Ico 1 m, (1 / (k : ℝ)) * gurlandRatioCoeff 1 x y ^ k) <
      (1 / (m : ℝ)) * ((x - y) / 2) ^ (2 * m) *
        (((((1 : ℕ+) : ℕ) : ℝ) + x) ^ m * ((((1 : ℕ+) : ℕ) : ℝ) + y) ^ m)⁻¹ := by
    rw [log_gurlandFactor_eq_neg_log_one_sub 1 hx hy]
    have hb := (neg_log_one_sub_sub_partial_sum_strict_bounds hm1
      (gurlandRatioCoeff_pos_of_ne 1 hx hy hne) (gurlandRatioCoeff_lt_one 1 hx hy)).2
    have hdiv := gurlandRatioCoeff_div_one_sub 1 hx hy
    have hrhs : (1 / (m : ℝ)) * (gurlandRatioCoeff 1 x y / (1 - gurlandRatioCoeff 1 x y)) ^ m =
        (1 / (m : ℝ)) * ((x - y) / 2) ^ (2 * m) *
          (((((1 : ℕ+) : ℕ) : ℝ) + x) ^ m * ((((1 : ℕ+) : ℕ) : ℝ) + y) ^ m)⁻¹ := by
      rw [hdiv, div_pow, ← pow_mul, mul_comm 2 m, mul_pow, div_eq_mul_inv]
      ring
    rwa [hrhs] at hb
  exact (hs1.sub hs2).tsum_lt_tsum hpoint hstrict1 hs3

/-- **Theorem 1** (`\ref{tw-zmi}`, ll. 89–97): for all `x, y > 0` and integers `m ≥ 2`,
$$\ln \mathcal{G}_\star(x, y) = \sum_{k=1}^{m-1} \frac{1}{k}\left(\frac{x-y}{2}\right)^{2k}
\zeta\left(2k, 1 + \frac{x+y}{2}\right) + R_m(x, y)$$
with `0 ≤ R_m(x, y) ≤ \varepsilon_m(x, y)`. -/
theorem gurlandStarRatio_log_expansion {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {m : ℕ} (hm : 2 ≤ m) :
    Real.log (gurlandStarRatio x y) = gurlandLogPartialSum m x y + gurlandLogRemainder m x y ∧
      0 ≤ gurlandLogRemainder m x y ∧
      gurlandLogRemainder m x y ≤ gurlandErrorBound m x y :=
  ⟨by rw [gurlandLogRemainder_def]; ring,
    gurlandLogRemainder_nonneg hx hy hm,
    gurlandLogRemainder_le_errorBound hx hy hm⟩

/-- Exponential representation of the classical Gurland ratio from the proof of Theorem 1
(ll. 276–280):
`\mathcal{G}(x, y) = \frac{(x+y)^2}{4xy} \exp(S_m(x, y) + R_m(x, y))` for `x, y > 0`, `m ≥ 2`. -/
theorem gurlandRatio_eq_mul_exp_expansion {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {m : ℕ}
    (hm : 2 ≤ m) :
    gurlandRatio x y =
      ((x + y) ^ 2 / (4 * x * y)) *
        Real.exp (gurlandLogPartialSum m x y + gurlandLogRemainder m x y) := by
  have hsum : gurlandLogPartialSum m x y + gurlandLogRemainder m x y =
      Real.log (gurlandStarRatio x y) :=
    (gurlandStarRatio_log_expansion hx hy hm).1.symm
  rw [hsum, Real.exp_log (gurlandStarRatio_pos (by linarith) (by linarith)),
    gurlandStarRatio_eq_mul_gurlandRatio hx.ne' hy.ne' (by positivity)]
  have hxy : 4 * x * y ≠ 0 := by positivity
  have hxpy : (x + y) ^ 2 ≠ 0 := by positivity
  field_simp

/-! ### Corollary 1: Uniform Remainder Bound and Convergence (`\ref{wn1}`) -/

/-- Uniform integral-test remainder bound (`(\ref{pp2})`, l. 113 & l. 330): for all `x, y > 0`
and integers `m ≥ 2`, `0 ≤ \ln \mathcal{G}_\star(x, y) - S_m(x, y) ≤ V_m(x, y)`. -/
theorem gurlandLogRemainder_le_unifBound {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {m : ℕ}
    (hm : 2 ≤ m) :
    0 ≤ gurlandLogRemainder m x y ∧ gurlandLogRemainder m x y ≤ gurlandUnifBound m x y := by
  have hm1 : 1 ≤ m := le_trans (by decide) hm
  refine ⟨gurlandLogRemainder_nonneg hx hy hm, ?_⟩
  refine (gurlandLogRemainder_le_errorBound hx hy hm).trans ?_
  rw [gurlandErrorBound_def, gurlandUnifBound_def, gurlandRatioQ_def]
  have hs : 0 ≤ Real.sqrt (x * y) := Real.sqrt_nonneg _
  have h1s : 0 < 1 + Real.sqrt (x * y) := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : 0 < 2 * (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hseries_le :
      (∑' n : ℕ+, ((((n : ℕ) : ℝ) + x) ^ m * (((n : ℕ) : ℝ) + y) ^ m)⁻¹) ≤
        ∑' n : ℕ+, (((n : ℕ) : ℝ) + Real.sqrt (x * y)) ^ (-(2 * (m : ℝ))) := by
    have h2m : (1 : ℝ) < (2 * m : ℕ) := by exact_mod_cast show 1 < 2 * m by omega
    have hsum_r : Summable fun n : ℕ+ ↦
        (((n : ℕ) : ℝ) + Real.sqrt (x * y)) ^ (-(2 * (m : ℝ))) := by
      refine (summable_pnat_iff_summable_succ
        (f := fun n : ℕ ↦ ((n : ℝ) + Real.sqrt (x * y)) ^ (-(2 * (m : ℝ))))).mpr ?_
      simpa [Nat.cast_add, Nat.cast_one, add_assoc] using summable_hurwitzZetaReal h2m h1s
    refine (summable_inv_mul_add_pow hm1 hx hy).tsum_le_tsum (fun n ↦ ?_) hsum_r
    have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
    have hpow := pow_le_pow_left₀ (by positivity)
      (add_sqrt_sq_le_add_mul_add hn.le hx.le hy.le) m
    rw [Real.rpow_neg (by positivity), show 2 * (m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, ← mul_pow, pow_mul]
    exact inv_anti₀ (by positivity) hpow
  have hint := tsum_pnat_inv_add_pow_le hm1 hs
  have hcoeff_nonneg : 0 ≤ (1 / (m : ℝ)) * ((x - y) / 2) ^ (2 * m) := by
    rw [pow_mul]
    exact mul_nonneg (by positivity) (pow_nonneg (sq_nonneg _) m)
  have hprod_le :
      (1 / (m : ℝ)) * ((x - y) / 2) ^ (2 * m) *
        (∑' n : ℕ+, ((((n : ℕ) : ℝ) + x) ^ m * (((n : ℕ) : ℝ) + y) ^ m)⁻¹) ≤
      (1 / (m : ℝ)) * ((x - y) / 2) ^ (2 * m) *
        (1 / (1 + Real.sqrt (x * y)) ^ (2 * m) +
          1 / ((2 * (m : ℝ) - 1) * (1 + Real.sqrt (x * y)) ^ (2 * m - 1))) :=
    mul_le_mul_of_nonneg_left (hseries_le.trans hint) hcoeff_nonneg
  refine hprod_le.trans_eq ?_
  have hdiff_abs : ((x - y) / 2) ^ (2 * m) = (|x - y| / 2) ^ (2 * m) := by
    rw [pow_mul, pow_mul, ← sq_abs ((x - y) / 2), abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hdiff_abs, div_pow, div_pow, mul_pow]
  have h1s_sub : (1 + Real.sqrt (x * y)) ^ (2 * m) =
      (1 + Real.sqrt (x * y)) * (1 + Real.sqrt (x * y)) ^ (2 * m - 1) := by
    have hexp : 2 * m = (2 * m - 1) + 1 := by omega
    conv_lhs => rw [hexp, pow_succ']
  rw [h1s_sub]
  field_simp [hm_pos.ne', hm1_pos.ne', h1s.ne',
    (pow_ne_zero (2 * m - 1) h1s.ne' : (1 + Real.sqrt (x * y)) ^ (2 * m - 1) ≠ 0)]

/-- Vanishing of the uniform remainder bound `V_m(x, y) → 0` as `m → ∞` when `Q(x, y) < 1`. -/
theorem tendsto_gurlandUnifBound_zero {x y : ℝ} (hQ : gurlandRatioQ x y < 1) :
    Tendsto (fun m : ℕ ↦ gurlandUnifBound m x y) atTop (𝓝 0) := by
  have hQ0 : 0 ≤ gurlandRatioQ x y := gurlandRatioQ_nonneg x y
  have hQsq0 : 0 ≤ gurlandRatioQ x y ^ 2 := sq_nonneg _
  have hQsq1 : gurlandRatioQ x y ^ 2 < 1 := by nlinarith
  have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h2 : Tendsto (fun m : ℕ ↦ (gurlandRatioQ x y ^ 2) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hQsq0 hQsq1
  have h3 : Tendsto (fun m : ℕ ↦ (1 : ℝ) + (1 + Real.sqrt (x * y)) / (2 * (m : ℝ) - 1))
      atTop (𝓝 1) := by
    have hden : Tendsto (fun m : ℕ ↦ 2 * (m : ℝ) - 1) atTop atTop :=
      Tendsto.atTop_add (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
        tendsto_const_nhds
    have hdiv : Tendsto (fun m : ℕ ↦ (1 + Real.sqrt (x * y)) / (2 * (m : ℝ) - 1))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    simpa using tendsto_const_nhds.add hdiv
  have hprod : Tendsto
      (fun m : ℕ ↦ (1 / (m : ℝ)) * (gurlandRatioQ x y ^ 2) ^ m *
        (1 + (1 + Real.sqrt (x * y)) / (2 * (m : ℝ) - 1)))
      atTop (𝓝 (0 * 0 * 1)) :=
    (h1.mul h2).mul h3
  rw [zero_mul, zero_mul] at hprod
  refine hprod.congr fun m ↦ ?_
  rw [gurlandUnifBound_def, pow_mul]

/-- Non-degenerate off-diagonal witness for Corollary 1 (`\ref{wn1}`):
at `(x, y) = (1, 2)`, `x, y > 0`, `x ≠ y`, and `Q(1, 2) = 1 / (2(1 + √2)) < 1`. -/
theorem gurlandRatioQ_one_two_lt_one : gurlandRatioQ 1 2 < 1 := by
  rw [gurlandRatioQ_def]
  have hsq : 0 ≤ Real.sqrt (1 * 2) := Real.sqrt_nonneg _
  have hden : 0 < 2 * (1 + Real.sqrt (1 * 2)) := by linarith
  rw [div_lt_one hden]
  have habs : |(1 : ℝ) - 2| = 1 := by norm_num
  linarith

/-- **Corollary 1** (`\ref{wn1}`, ll. 101–117, limit form): if `x, y > 0` and
`Q(x, y) = \frac{|x - y|}{2(1 + \sqrt{xy})} < 1`, then `S_m(x, y) → \ln \mathcal{G}_\star(x, y)`
as `m → ∞`. -/
theorem tendsto_gurlandLogPartialSum {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hQ : gurlandRatioQ x y < 1) :
    Tendsto (fun m : ℕ ↦ gurlandLogPartialSum m x y) atTop
      (𝓝 (Real.log (gurlandStarRatio x y))) := by
  have hrem0 : Tendsto (fun m : ℕ ↦ gurlandLogRemainder m x y) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_gurlandUnifBound_zero hQ)
    · filter_upwards [eventually_ge_atTop 2] with m hm
      exact (gurlandLogRemainder_le_unifBound hx hy hm).1
    · filter_upwards [eventually_ge_atTop 2] with m hm
      exact (gurlandLogRemainder_le_unifBound hx hy hm).2
  have hlim : Tendsto (fun m : ℕ ↦ Real.log (gurlandStarRatio x y) - gurlandLogRemainder m x y)
      atTop (𝓝 (Real.log (gurlandStarRatio x y) - 0)) :=
    tendsto_const_nhds.sub hrem0
  rw [sub_zero] at hlim
  refine hlim.congr fun m ↦ ?_
  rw [gurlandLogRemainder_def]
  ring

/-- **Corollary 1** (`\ref{wn1}`, infinite-series form): if `x, y > 0` and `Q(x, y) < 1`, then
$$\sum_{k=1}^{\infty} \frac{1}{k}\left(\frac{x-y}{2}\right)^{2k}
\zeta\left(2k, 1 + \frac{x+y}{2}\right) = \ln \mathcal{G}_\star(x, y).$$ -/
theorem hasSum_gurlandLogSeries {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hQ : gurlandRatioQ x y < 1) :
    HasSum
      (fun k : ℕ+ ↦ (1 / ((k : ℕ) : ℝ)) * ((x - y) / 2) ^ (2 * (k : ℕ)) *
        hurwitzZetaReal (2 * ((k : ℕ) : ℝ)) (1 + (x + y) / 2))
      (Real.log (gurlandStarRatio x y)) := by
  let a : ℕ → ℝ := fun k ↦ (1 / (k : ℝ)) * ((x - y) / 2) ^ (2 * k) *
    hurwitzZetaReal (2 * (k : ℝ)) (1 + (x + y) / 2)
  refine (hasSum_pnat_iff_hasSum_succ (f := a)).mpr ?_
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hshift : Tendsto (fun n : ℕ ↦ gurlandLogPartialSum (n + 1) x y) atTop
        (𝓝 (Real.log (gurlandStarRatio x y))) :=
      (tendsto_gurlandLogPartialSum hx hy hQ).comp (tendsto_add_atTop_nat 1)
    refine hshift.congr fun n ↦ ?_
    rw [gurlandLogPartialSum_def, Finset.sum_Ico_eq_sum_range]
    simp only [add_tsub_cancel_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [a, add_comm 1 j]
  · intro n
    have h2n : (1 : ℝ) < 2 * ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast show 1 < 2 * (n + 1) by omega
    have hz := hurwitzZetaReal_pos h2n (by linarith : 0 < 1 + (x + y) / 2)
    have hpow : 0 ≤ ((x - y) / 2) ^ (2 * (n + 1)) := by
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg _) (n + 1)
    dsimp only [a]
    positivity

/-- Value form of `hasSum_gurlandLogSeries`:
`\sum_{k=1}^\infty \frac{1}{k}((x-y)/2)^{2k}\zeta(2k, 1+(x+y)/2) = \ln \mathcal{G}_\star(x, y)`. -/
theorem tsum_gurlandLogSeries_eq_log_gurlandStarRatio {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hQ : gurlandRatioQ x y < 1) :
    (∑' k : ℕ+, (1 / ((k : ℕ) : ℝ)) * ((x - y) / 2) ^ (2 * (k : ℕ)) *
      hurwitzZetaReal (2 * ((k : ℕ) : ℝ)) (1 + (x + y) / 2)) =
      Real.log (gurlandStarRatio x y) :=
  (hasSum_gurlandLogSeries hx hy hQ).tsum_eq

/-! ### Corollary 2: Bilateral Inequalities (`\ref{wn2}`) -/

/-- **Corollary 2** (`\ref{wn2}`, ll. 121–126, lower bound): for all `x, y > 0`,
`\left(\frac{x-y}{2}\right)^2 \zeta\left(2, 1 + \frac{x+y}{2}\right)
\le \ln \mathcal{G}_\star(x, y)`. -/
theorem hurwitzZetaReal_two_le_log_gurlandStarRatio {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ((x - y) / 2) ^ 2 * hurwitzZetaReal 2 (1 + (x + y) / 2) ≤
      Real.log (gurlandStarRatio x y) := by
  have hexp := gurlandStarRatio_log_expansion hx hy (m := 2) le_rfl
  rw [gurlandLogPartialSum_two] at hexp
  linarith [hexp.1, hexp.2.1]

/-- Strict lower bound in Corollary 2 when `x, y > 0` and `x ≠ y`. -/
theorem hurwitzZetaReal_two_lt_log_gurlandStarRatio_of_ne {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hne : x ≠ y) :
    ((x - y) / 2) ^ 2 * hurwitzZetaReal 2 (1 + (x + y) / 2) <
      Real.log (gurlandStarRatio x y) := by
  have hrem := gurlandLogRemainder_pos_of_ne hx hy hne (m := 2) le_rfl
  rw [gurlandLogRemainder_def, gurlandLogPartialSum_two] at hrem
  linarith

/-- **Corollary 2** (`\ref{wn2}`, ll. 121–126, upper bound): for all `x, y > 0`,
`\ln \mathcal{G}_\star(x, y) \le
\left(\frac{x-y}{2}\right)^2 \zeta\left(2, 1 + \sqrt{xy}\right)`. -/
theorem log_gurlandStarRatio_le_hurwitzZetaReal_two {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (gurlandStarRatio x y) ≤
      ((x - y) / 2) ^ 2 * hurwitzZetaReal 2 (1 + Real.sqrt (x * y)) := by
  have hs : 0 ≤ Real.sqrt (x * y) := Real.sqrt_nonneg _
  have hsum_B : Summable fun n : ℕ+ ↦ gurlandExcessTerm n x y := by
    have hsum_z := (summable_pnat_iff_summable_succ
      (f := fun n : ℕ ↦ ((n : ℝ) + Real.sqrt (x * y)) ^ (-(2 : ℝ)))).mpr
      (by simpa [Nat.cast_add, Nat.cast_one, add_assoc] using
        summable_hurwitzZetaReal (by norm_num : (1 : ℝ) < 2) (by linarith))
    refine (hsum_z.mul_left (((x - y) / 2) ^ 2)).of_nonneg_of_le
      (fun n ↦ gurlandExcessTerm_nonneg n hx hy) (fun n ↦ ?_)
    simpa [Nat.cast_add, Nat.cast_one, add_assoc] using
      gurlandExcessTerm_le_inv_add_sqrt_sq n hx hy
  have hsum_z2 : Summable fun n : ℕ+ ↦
      ((x - y) / 2) ^ 2 * (((n : ℕ) : ℝ) + Real.sqrt (x * y)) ^ (-(2 : ℝ)) := by
    have hsum_z := (summable_pnat_iff_summable_succ
      (f := fun n : ℕ ↦ ((n : ℝ) + Real.sqrt (x * y)) ^ (-(2 : ℝ)))).mpr
      (by simpa [Nat.cast_add, Nat.cast_one, add_assoc] using
        summable_hurwitzZetaReal (by norm_num : (1 : ℝ) < 2) (by linarith))
    exact hsum_z.mul_left (((x - y) / 2) ^ 2)
  rw [← tsum_log_gurlandFactor_eq_log_gurlandStarRatio hx hy]
  calc
    (∑' n : ℕ+, Real.log (gurlandFactor n x y))
      ≤ ∑' n : ℕ+, gurlandExcessTerm n x y := by
        refine (summable_log_gurlandFactor hx hy).tsum_le_tsum (fun n ↦ ?_) hsum_B
        rw [gurlandFactor_eq_one_add_excessTerm n hx hy]
        have hpos : 0 < 1 + gurlandExcessTerm n x y := by
          linarith [gurlandExcessTerm_nonneg n hx hy]
        linarith [Real.log_le_sub_one_of_pos hpos]
    _ ≤ ∑' n : ℕ+, ((x - y) / 2) ^ 2 * (((n : ℕ) : ℝ) + Real.sqrt (x * y)) ^ (-(2 : ℝ)) :=
        hsum_B.tsum_le_tsum (fun n ↦ gurlandExcessTerm_le_inv_add_sqrt_sq n hx hy) hsum_z2
    _ = ((x - y) / 2) ^ 2 * hurwitzZetaReal 2 (1 + Real.sqrt (x * y)) := by
        rw [tsum_mul_left]
        have h1 : (2 : ℝ) = 2 * ((1 : ℕ) : ℝ) := by norm_num
        rw [h1, tsum_pnat_inv_add_pow_eq_hurwitzZetaReal 1 (Real.sqrt (x * y))]

/-- **Corollary 2** (`\ref{wn2}`, ll. 121–126, bilateral form): for all `x, y > 0`,
$$\left(\frac{x-y}{2}\right)^2 \zeta\left(2, 1 + \frac{x+y}{2}\right)
\le \ln \mathcal{G}_\star(x, y)
\le \left(\frac{x-y}{2}\right)^2 \zeta\left(2, 1 + \sqrt{xy}\right).$$ -/
theorem gurlandStarRatio_log_bilateral_bounds {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ((x - y) / 2) ^ 2 * hurwitzZetaReal 2 (1 + (x + y) / 2) ≤ Real.log (gurlandStarRatio x y) ∧
      Real.log (gurlandStarRatio x y) ≤
        ((x - y) / 2) ^ 2 * hurwitzZetaReal 2 (1 + Real.sqrt (x * y)) :=
  ⟨hurwitzZetaReal_two_le_log_gurlandStarRatio hx hy,
    log_gurlandStarRatio_le_hurwitzZetaReal_two hx hy⟩

/-- Strict upper bound in Corollary 2 when `x, y > 0` and `x ≠ y`. -/
theorem log_gurlandStarRatio_lt_hurwitzZetaReal_two_of_ne {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hne : x ≠ y) :
    Real.log (gurlandStarRatio x y) <
      ((x - y) / 2) ^ 2 * hurwitzZetaReal 2 (1 + Real.sqrt (x * y)) := by
  have hs : 0 ≤ Real.sqrt (x * y) := Real.sqrt_nonneg _
  have hsum_B : Summable fun n : ℕ+ ↦ gurlandExcessTerm n x y := by
    have hsum_z := (summable_pnat_iff_summable_succ
      (f := fun n : ℕ ↦ ((n : ℝ) + Real.sqrt (x * y)) ^ (-(2 : ℝ)))).mpr
      (by simpa [Nat.cast_add, Nat.cast_one, add_assoc] using
        summable_hurwitzZetaReal (by norm_num : (1 : ℝ) < 2) (by linarith))
    refine (hsum_z.mul_left (((x - y) / 2) ^ 2)).of_nonneg_of_le
      (fun n ↦ gurlandExcessTerm_nonneg n hx hy) (fun n ↦ ?_)
    simpa [Nat.cast_add, Nat.cast_one, add_assoc] using
      gurlandExcessTerm_le_inv_add_sqrt_sq n hx hy
  have hsum_z2 : Summable fun n : ℕ+ ↦
      ((x - y) / 2) ^ 2 * (((n : ℕ) : ℝ) + Real.sqrt (x * y)) ^ (-(2 : ℝ)) := by
    have hsum_z := (summable_pnat_iff_summable_succ
      (f := fun n : ℕ ↦ ((n : ℝ) + Real.sqrt (x * y)) ^ (-(2 : ℝ)))).mpr
      (by simpa [Nat.cast_add, Nat.cast_one, add_assoc] using
        summable_hurwitzZetaReal (by norm_num : (1 : ℝ) < 2) (by linarith))
    exact hsum_z.mul_left (((x - y) / 2) ^ 2)
  rw [← tsum_log_gurlandFactor_eq_log_gurlandStarRatio hx hy]
  have hlt1 : Real.log (gurlandFactor 1 x y) < gurlandExcessTerm 1 x y := by
    rw [gurlandFactor_eq_one_add_excessTerm 1 hx hy]
    have hB1 : 0 < gurlandExcessTerm 1 x y := gurlandExcessTerm_pos_of_ne 1 hx hy hne
    have hne1 : 1 + gurlandExcessTerm 1 x y ≠ 1 := by linarith
    linarith [Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 + gurlandExcessTerm 1 x y) hne1]
  have htsum1 :
      (∑' n : ℕ+, Real.log (gurlandFactor n x y)) < ∑' n : ℕ+, gurlandExcessTerm n x y := by
    refine (summable_log_gurlandFactor hx hy).tsum_lt_tsum (fun n ↦ ?_) hlt1 hsum_B
    rw [gurlandFactor_eq_one_add_excessTerm n hx hy]
    have hpos : 0 < 1 + gurlandExcessTerm n x y := by
      linarith [gurlandExcessTerm_nonneg n hx hy]
    linarith [Real.log_le_sub_one_of_pos hpos]
  have htsum2 :
      (∑' n : ℕ+, gurlandExcessTerm n x y) ≤
        ∑' n : ℕ+, ((x - y) / 2) ^ 2 * (((n : ℕ) : ℝ) + Real.sqrt (x * y)) ^ (-(2 : ℝ)) :=
    hsum_B.tsum_le_tsum (fun n ↦ gurlandExcessTerm_le_inv_add_sqrt_sq n hx hy) hsum_z2
  refine (htsum1.trans_le htsum2).trans_eq ?_
  rw [tsum_mul_left]
  have h1 : (2 : ℝ) = 2 * ((1 : ℕ) : ℝ) := by norm_num
  rw [h1, tsum_pnat_inv_add_pow_eq_hurwitzZetaReal 1 (Real.sqrt (x * y))]

/-! ### Corollary 3: Mean-Value Parameter Localization (`\ref{wn3}`) -/

private lemma sqrt_mul_le_half_add {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.sqrt (x * y) ≤ (x + y) / 2 := by
  have hsq : Real.sqrt (x * y) ^ 2 = x * y := Real.sq_sqrt (mul_nonneg hx.le hy.le)
  have ham : 2 * Real.sqrt (x * y) ≤ x + y := two_mul_le_add_of_sq_le_mul hx.le hy.le hsq.le
  linarith

/-- **Corollary 3** (`\ref{wn3}`, proof l. 392, closed-interval form): for all `x, y > 0`, there
exists `t ∈ [\sqrt{xy}, \frac{x+y}{2}]` such that
`\ln \mathcal{G}_\star(x, y) = \left(\frac{x-y}{2}\right)^2 \zeta(2, 1 + t)`. -/
theorem exists_mem_Icc_log_gurlandStarRatio_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∃ t ∈ Set.Icc (Real.sqrt (x * y)) ((x + y) / 2),
      Real.log (gurlandStarRatio x y) = ((x - y) / 2) ^ 2 * hurwitzZetaReal 2 (1 + t) := by
  let f : ℝ → ℝ := fun t ↦ ((x - y) / 2) ^ 2 * hurwitzZetaReal 2 (1 + t)
  have hab : Real.sqrt (x * y) ≤ (x + y) / 2 := sqrt_mul_le_half_add hx hy
  have hsub : Set.Icc (Real.sqrt (x * y)) ((x + y) / 2) ⊆ Set.Ici (0 : ℝ) := by
    intro t ht
    exact le_trans (Real.sqrt_nonneg _) (Set.mem_Icc.mp ht).1
  have hcont : ContinuousOn f (Set.Icc (Real.sqrt (x * y)) ((x + y) / 2)) :=
    continuousOn_const.mul ((continuousOn_hurwitzZetaReal_one_add (by norm_num)).mono hsub)
  have hmem : Real.log (gurlandStarRatio x y) ∈
      Set.Icc (f ((x + y) / 2)) (f (Real.sqrt (x * y))) :=
    ⟨hurwitzZetaReal_two_le_log_gurlandStarRatio hx hy,
      log_gurlandStarRatio_le_hurwitzZetaReal_two hx hy⟩
  obtain ⟨t, ht_icc, ht_eq⟩ := intermediate_value_Icc' hab hcont hmem
  exact ⟨t, ht_icc, ht_eq.symm⟩

/-- **Corollary 3** (`\ref{wn3}`, l. 131, repaired open-interval existence and uniqueness):
for all `x, y > 0` with `x ≠ y`, there exists a unique `t ∈ (\sqrt{xy}, \frac{x+y}{2})` such that
`\ln \mathcal{G}_\star(x, y) = \left(\frac{x-y}{2}\right)^2 \zeta(2, 1 + t)`. -/
theorem existsUnique_mem_Ioo_log_gurlandStarRatio_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hne : x ≠ y) :
    ∃! t : ℝ, t ∈ Set.Ioo (Real.sqrt (x * y)) ((x + y) / 2) ∧
      Real.log (gurlandStarRatio x y) = ((x - y) / 2) ^ 2 * hurwitzZetaReal 2 (1 + t) := by
  obtain ⟨t, ht_icc, ht_eq⟩ := exists_mem_Icc_log_gurlandStarRatio_eq hx hy
  have hlt_lo : ((x - y) / 2) ^ 2 * hurwitzZetaReal 2 (1 + (x + y) / 2) <
      ((x - y) / 2) ^ 2 * hurwitzZetaReal 2 (1 + t) := by
    rw [← ht_eq]
    exact hurwitzZetaReal_two_lt_log_gurlandStarRatio_of_ne hx hy hne
  have hlt_hi : ((x - y) / 2) ^ 2 * hurwitzZetaReal 2 (1 + t) <
      ((x - y) / 2) ^ 2 * hurwitzZetaReal 2 (1 + Real.sqrt (x * y)) := by
    rw [← ht_eq]
    exact log_gurlandStarRatio_lt_hurwitzZetaReal_two_of_ne hx hy hne
  have ht_ne_lo : t ≠ Real.sqrt (x * y) := fun h0 ↦ by
    rw [h0] at hlt_hi
    exact lt_irrefl _ hlt_hi
  have ht_ne_hi : t ≠ (x + y) / 2 := fun h1 ↦ by
    rw [h1] at hlt_lo
    exact lt_irrefl _ hlt_lo
  have ht_ioo : t ∈ Set.Ioo (Real.sqrt (x * y)) ((x + y) / 2) :=
    ⟨lt_of_le_of_ne (Set.mem_Icc.mp ht_icc).1 ht_ne_lo.symm,
      lt_of_le_of_ne (Set.mem_Icc.mp ht_icc).2 ht_ne_hi⟩
  refine ⟨t, ⟨ht_ioo, ht_eq⟩, ?_⟩
  intro s ⟨hs_ioo, hs_eq⟩
  have hanti : StrictAntiOn (fun u : ℝ ↦ hurwitzZetaReal 2 (1 + u)) (Set.Ioi (-1)) :=
    strictAntiOn_hurwitzZetaReal_one_add (by norm_num)
  have hs_ioi : s ∈ Set.Ioi (-1) := by
    have h0 : 0 ≤ Real.sqrt (x * y) := Real.sqrt_nonneg _
    have hs_gt : Real.sqrt (x * y) < s := (Set.mem_Ioo.mp hs_ioo).1
    exact Set.mem_Ioi.mpr (by linarith)
  have ht_ioi : t ∈ Set.Ioi (-1) := by
    have h0 : 0 ≤ Real.sqrt (x * y) := Real.sqrt_nonneg _
    have ht_gt : Real.sqrt (x * y) < t := (Set.mem_Ioo.mp ht_ioo).1
    exact Set.mem_Ioi.mpr (by linarith)
  have hsq_ne : ((x - y) / 2) ^ 2 ≠ 0 := by
    have hsub_ne : (x - y) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) two_ne_zero
    exact pow_ne_zero 2 hsub_ne
  have hzeta_eq : hurwitzZetaReal 2 (1 + s) = hurwitzZetaReal 2 (1 + t) :=
    mul_left_cancel₀ hsq_ne (hs_eq.symm.trans ht_eq)
  exact hanti.injOn hs_ioi ht_ioi hzeta_eq

/-- Canonical mean-value parameter `t(x, y)` from Corollary 3 (`\ref{wn3}`), chosen in
`[\sqrt{xy}, \frac{x+y}{2}]` for `x, y > 0` (and uniquely in `(\sqrt{xy}, \frac{x+y}{2})`
when `x ≠ y`). -/
noncomputable def gurlandMeanParam (x y : ℝ) : ℝ := by
  classical
  exact if h : 0 < x ∧ 0 < y then
    (exists_mem_Icc_log_gurlandStarRatio_eq h.1 h.2).choose
  else
    (x + y) / 2

theorem gurlandMeanParam_mem_Icc {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    gurlandMeanParam x y ∈ Set.Icc (Real.sqrt (x * y)) ((x + y) / 2) := by
  classical
  unfold gurlandMeanParam
  split_ifs with h
  · exact (exists_mem_Icc_log_gurlandStarRatio_eq hx hy).choose_spec.1
  · exact absurd ⟨hx, hy⟩ h

theorem gurlandMeanParam_spec {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (gurlandStarRatio x y) =
      ((x - y) / 2) ^ 2 * hurwitzZetaReal 2 (1 + gurlandMeanParam x y) := by
  classical
  unfold gurlandMeanParam
  split_ifs with h
  · exact (exists_mem_Icc_log_gurlandStarRatio_eq hx hy).choose_spec.2
  · exact absurd ⟨hx, hy⟩ h

theorem gurlandMeanParam_mem_Ioo_of_ne {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    gurlandMeanParam x y ∈ Set.Ioo (Real.sqrt (x * y)) ((x + y) / 2) := by
  have hicc := gurlandMeanParam_mem_Icc hx hy
  have hspec := gurlandMeanParam_spec hx hy
  have hlt_lo : ((x - y) / 2) ^ 2 * hurwitzZetaReal 2 (1 + (x + y) / 2) <
      ((x - y) / 2) ^ 2 * hurwitzZetaReal 2 (1 + gurlandMeanParam x y) := by
    rw [← hspec]
    exact hurwitzZetaReal_two_lt_log_gurlandStarRatio_of_ne hx hy hne
  have hlt_hi : ((x - y) / 2) ^ 2 * hurwitzZetaReal 2 (1 + gurlandMeanParam x y) <
      ((x - y) / 2) ^ 2 * hurwitzZetaReal 2 (1 + Real.sqrt (x * y)) := by
    rw [← hspec]
    exact log_gurlandStarRatio_lt_hurwitzZetaReal_two_of_ne hx hy hne
  have hne_lo : gurlandMeanParam x y ≠ Real.sqrt (x * y) := fun h0 ↦ by
    rw [h0] at hlt_hi
    exact lt_irrefl _ hlt_hi
  have hne_hi : gurlandMeanParam x y ≠ (x + y) / 2 := fun h1 ↦ by
    rw [h1] at hlt_lo
    exact lt_irrefl _ hlt_lo
  exact ⟨lt_of_le_of_ne (Set.mem_Icc.mp hicc).1 hne_lo.symm,
    lt_of_le_of_ne (Set.mem_Icc.mp hicc).2 hne_hi⟩

theorem gurlandMeanParam_eq_of_ne {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y)
    (ht_ioo : t ∈ Set.Ioo (Real.sqrt (x * y)) ((x + y) / 2))
    (ht_eq : Real.log (gurlandStarRatio x y) = ((x - y) / 2) ^ 2 * hurwitzZetaReal 2 (1 + t)) :
    gurlandMeanParam x y = t :=
  (existsUnique_mem_Ioo_log_gurlandStarRatio_eq hx hy hne).unique
    ⟨gurlandMeanParam_mem_Ioo_of_ne hx hy hne, gurlandMeanParam_spec hx hy⟩
    ⟨ht_ioo, ht_eq⟩

@[simp, grind =]
theorem gurlandMeanParam_self {x : ℝ} (hx : 0 < x) : gurlandMeanParam x x = x := by
  have hicc := gurlandMeanParam_mem_Icc hx hx
  rw [← sq, Real.sqrt_sq hx.le, show (x + x) / 2 = x by ring, Set.Icc_self,
    Set.mem_singleton_iff] at hicc
  exact hicc

theorem gurlandMeanParam_symm {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    gurlandMeanParam x y = gurlandMeanParam y x := by
  rcases eq_or_ne x y with rfl | hne
  · rfl
  · refine gurlandMeanParam_eq_of_ne hx hy hne ?_ ?_
    · have hioo := gurlandMeanParam_mem_Ioo_of_ne hy hx hne.symm
      rwa [mul_comm y x, add_comm y x] at hioo
    · rw [gurlandStarRatio_symm,
        show (x - y) / 2 = -((y - x) / 2) by ring, neg_sq]
      exact gurlandMeanParam_spec hy hx

end Papers.arxiv_2512_07028
