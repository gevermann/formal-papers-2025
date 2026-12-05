module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tserendorj Batbold, "On the $\ell_p$ and
   $\ell_{p,q}$ norms of Cauchy-Toeplitz matrices", arXiv:2501.17566 (v1),
   https://arxiv.org/abs/2501.17566. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Odd Zeta Tail Bounds and Critical Exponents

This module establishes the analytic prerequisites under standard Lean axioms for bounding the
$\ell_p$ and $\ell_{p,q}$ norms of the Cauchy-Toeplitz matrix
$T_n = [2 / (1 + 2(i - j))]_{i,j=1}^n$:

1. Evaluation of the odd reciprocal power series $\sum_{k=0}^{\infty} (2k + 1)^{-p}$ as
   $(1 - 2^{-p}) \zeta(p)$ for real $p > 1$, together with strict two-sided finite-sum remainder
   estimates and the right-hand divergence $((2^p - 1) \zeta(p)) \to +\infty$ as $p \to 1^+$.
2. Existence, uniqueness, root enclosure $(1, 2)$, and strict sign trichotomy for the critical
   exponent $\delta \approx 1.40485$ solving $2^\delta + 6^\delta = 3^{\delta + 1} + 1$.
3. Existence, uniqueness, root enclosure $(3/2, 2)$, and strict sign trichotomy for the critical
   exponent $\mu \approx 1.6181$ solving
   $(1 - 2^{-\mu}) \zeta(\mu) = 2^{\mu - 1} (1/2 + 1/(2^\mu - 1))$.

## Main declarations

* `Papers.arxiv_2501_17566.summable_odd_rpow_neg`,
  `Papers.arxiv_2501_17566.hasSum_odd_rpow_neg`,
  `Papers.arxiv_2501_17566.tsum_odd_rpow_neg`,
  `Papers.arxiv_2501_17566.tendsto_sum_Icc_odd_rpow_neg`: summability, closed-form evaluation,
  and partial-sum convergence of $\sum_{k=0}^\infty (2k+1)^{-p}$.
* `Papers.arxiv_2501_17566.sum_Icc_odd_rpow_gt_zeta_sub`,
  `Papers.arxiv_2501_17566.sum_Icc_odd_rpow_ge_zeta_sub`,
  `Papers.arxiv_2501_17566.sum_Icc_odd_rpow_lt_zeta_sub`,
  `Papers.arxiv_2501_17566.tendsto_two_rpow_sub_one_mul_zeta_nhdsWithin_one`: two-sided tail
  bounds for $\sum_{k=1}^n (2k - 1)^{-p}$ and divergence of $(2^p - 1)\zeta(p)$ as $p \to 1^+$.
* `Papers.arxiv_2501_17566.criticalDelta`,
  `Papers.arxiv_2501_17566.existsUnique_criticalDelta`: the unique real root $\delta \in (1, 2)$
  of $2^\delta + 6^\delta = 3^{\delta + 1} + 1$ and sign characterization of
  $3 - 2^p + 3^{-p} - (2/3)^p$.
* `Papers.arxiv_2501_17566.criticalMu`,
  `Papers.arxiv_2501_17566.existsUnique_criticalMu`: the unique root $\mu \in (3/2, 2)$ on
  $(1, \infty)$ of $(1 - 2^{-\mu}) \zeta(\mu) = 2^{\mu - 1} (1/2 + 1/(2^\mu - 1))$ and its sign
  characterization.

## Source correspondence

* `main.tex`, Lemma 2: `existsUnique_criticalDelta`,
  `criticalDelta`, `three_sub_two_rpow_pos_of_lt_criticalDelta`,
  `three_sub_two_rpow_neg_of_criticalDelta_lt`, `three_sub_two_rpow_nonpos_iff`.
* `main.tex`, Lemma 3: `existsUnique_criticalMu`,
  `criticalMu`, `one_sub_two_rpow_inv_mul_zeta_gt_of_lt_criticalMu`,
  `one_sub_two_rpow_inv_mul_zeta_lt_of_criticalMu_lt`, `one_sub_two_rpow_inv_mul_zeta_le_iff`.
* `main.tex`, odd-zeta series and Hermite-Hadamard / monotone tail
  estimates in Theorem 2 (and the $p \to 1^+$ divergence noted after Eq. (2)):
  `summable_odd_rpow_neg`, `hasSum_odd_rpow_neg`, `tsum_odd_rpow_neg`,
  `tendsto_sum_Icc_odd_rpow_neg`, `sum_Icc_odd_rpow_gt_zeta_sub`, `sum_Icc_odd_rpow_ge_zeta_sub`,
  `sum_Icc_odd_rpow_lt_zeta_sub`, `tendsto_two_rpow_sub_one_mul_zeta_nhdsWithin_one`.
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2501_17566

/-! ### Section 1: Odd Dirichlet Series and Integral Tail Bounds -/

/-- For `1 < p`, the odd reciprocal power series `∑ k, 1 / (2k + 1) ^ p` is summable. -/
theorem summable_odd_rpow_neg {p : ℝ} (hp : 1 < p) :
    Summable (fun k : ℕ ↦ (1 : ℝ) / (2 * (k : ℝ) + 1) ^ p) := by
  have hζ : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ p) := by
    refine (TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hp).summable.congr fun n ↦ ?_
    rw [Real.rpow_neg (by positivity), one_div]
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := mul_right_injective₀ two_ne_zero
  refine (hζ.comp_injective hinj).congr fun k ↦ ?_
  dsimp
  push_cast
  rfl

/-- For `1 < p`, the odd reciprocal power series `∑ k, 1 / (2k + 1) ^ p` sums to
`(1 - 1 / 2 ^ p) * Re ζ(p)`. -/
theorem hasSum_odd_rpow_neg {p : ℝ} (hp : 1 < p) :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / (2 * (k : ℝ) + 1) ^ p)
      ((1 - 1 / (2 : ℝ) ^ p) * (riemannZeta (p : ℂ)).re) := by
  set F : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ p
  have hF : HasSum F (riemannZeta (p : ℂ)).re := by
    refine (TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hp).congr_fun fun n ↦ ?_
    simp only [F, Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1), one_div]
  have h_even_idx : (fun k : ℕ ↦ F (2 * k)) = fun k : ℕ ↦ (1 : ℝ) / (2 * (k : ℝ) + 1) ^ p := by
    ext k; simp [F]
  have h_odd_idx : (fun k : ℕ ↦ F (2 * k + 1)) = fun k : ℕ ↦ (1 / (2 : ℝ) ^ p) * F k := by
    ext k
    simp only [F]
    have hk : ((2 * k + 1 : ℕ) : ℝ) + 1 = 2 * ((k : ℝ) + 1) := by push_cast; ring
    rw [hk, Real.mul_rpow zero_le_two (by positivity)]
    ring
  have he : HasSum (fun k : ℕ ↦ F (2 * k))
      (∑' k : ℕ, (1 : ℝ) / (2 * (k : ℝ) + 1) ^ p) := by
    rw [h_even_idx]
    exact (summable_odd_rpow_neg hp).hasSum
  have ho : HasSum (fun k : ℕ ↦ F (2 * k + 1))
      ((1 / (2 : ℝ) ^ p) * (riemannZeta (p : ℂ)).re) := by
    rw [h_odd_idx]
    exact hF.mul_left _
  have h_eq : (∑' k : ℕ, (1 : ℝ) / (2 * (k : ℝ) + 1) ^ p) +
      (1 / (2 : ℝ) ^ p) * (riemannZeta (p : ℂ)).re = (riemannZeta (p : ℂ)).re :=
    (he.even_add_odd ho).unique hF
  have h_val : (∑' k : ℕ, (1 : ℝ) / (2 * (k : ℝ) + 1) ^ p) =
      (1 - 1 / (2 : ℝ) ^ p) * (riemannZeta (p : ℂ)).re := by linarith
  rw [← h_val]
  exact (summable_odd_rpow_neg hp).hasSum

/-- Closed-form evaluation of `∑' k, 1 / (2k + 1) ^ p` in terms of `riemannZeta` for `1 < p`. -/
theorem tsum_odd_rpow_neg {p : ℝ} (hp : 1 < p) :
    (∑' k : ℕ, (1 : ℝ) / (2 * (k : ℝ) + 1) ^ p) =
      (1 - 1 / (2 : ℝ) ^ p) * (riemannZeta (p : ℂ)).re :=
  (hasSum_odd_rpow_neg hp).tsum_eq

private lemma sum_Icc_odd_eq_sum_range (n : ℕ) (p : ℝ) :
    (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (2 * (k : ℝ) - 1) ^ p) =
      ∑ k ∈ Finset.range n, (1 : ℝ) / (2 * (k : ℝ) + 1) ^ p := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hmem : n + 1 ∉ Finset.Icc 1 n := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hmem, Finset.sum_range_succ, ih, add_comm]
    have harg : 2 * ((n + 1 : ℕ) : ℝ) - 1 = 2 * (n : ℝ) + 1 := by push_cast; ring
    rw [harg]

private lemma odd_zeta_sub_sum_Icc_eq_tsum (n : ℕ) {p : ℝ} (hp : 1 < p) :
    (1 - 1 / (2 : ℝ) ^ p) * (riemannZeta (p : ℂ)).re -
        (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (2 * (k : ℝ) - 1) ^ p) =
      ∑' k : ℕ, (1 : ℝ) / (2 * ((n + k : ℕ) : ℝ) + 1) ^ p := by
  rw [sum_Icc_odd_eq_sum_range, ← tsum_odd_rpow_neg hp,
    ← (summable_odd_rpow_neg hp).sum_add_tsum_nat_add n]
  ring_nf
  congr 1 with k
  rw [Nat.add_comm]

/-- The partial sums `∑ k ∈ Icc 1 n, 1 / (2k - 1) ^ p` converge to `(1 - 1 / 2 ^ p) * Re ζ(p)` as
`n → ∞` for `1 < p`. -/
theorem tendsto_sum_Icc_odd_rpow_neg {p : ℝ} (hp : 1 < p) :
    Filter.Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (2 * (k : ℝ) - 1) ^ p)
      Filter.atTop (nhds ((1 - 1 / (2 : ℝ) ^ p) * (riemannZeta (p : ℂ)).re)) := by
  simp_rw [sum_Icc_odd_eq_sum_range]
  exact (hasSum_odd_rpow_neg hp).tendsto_sum_nat

private lemma sum_range_sub_eq (a : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range N, (a k - a (k + 1))) = a 0 - a N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma summable_and_tsum_telescope {a : ℕ → ℝ} (hanti : ∀ k, a (k + 1) ≤ a k)
    (hnonneg : ∀ k, 0 ≤ a k) (htend : Tendsto a atTop (nhds 0)) :
    Summable (fun k : ℕ ↦ a k - a (k + 1)) ∧
      (∑' k : ℕ, (a k - a (k + 1))) = a 0 := by
  have hterm : ∀ k, 0 ≤ a k - a (k + 1) := fun k ↦ sub_nonneg.mpr (hanti k)
  have hsum_le : ∀ N, (∑ k ∈ Finset.range N, (a k - a (k + 1))) ≤ a 0 := fun N ↦ by
    rw [sum_range_sub_eq]
    linarith [hnonneg N]
  have hs : Summable (fun k : ℕ ↦ a k - a (k + 1)) := summable_of_sum_range_le hterm hsum_le
  have ht : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (a k - a (k + 1))) atTop (nhds (a 0)) := by
    simp_rw [sum_range_sub_eq]
    simpa using tendsto_const_nhds.sub htend
  exact ⟨hs, tendsto_nhds_unique hs.hasSum.tendsto_sum_nat ht⟩

private lemma hasDerivAt_antideriv_rpow {p u : ℝ} (hp : 1 < p) (hu : 0 < u) :
    HasDerivAt (fun x : ℝ ↦ -x ^ (1 - p) / (p - 1)) ((1 : ℝ) / u ^ p) u := by
  have hp1 : p - 1 ≠ 0 := by linarith
  have hd := ((Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl hu.ne')).neg).div_const (p - 1)
  convert hd using 1
  have hexp : 1 - p - 1 = -p := by ring
  rw [hexp, Real.rpow_neg hu.le, one_div]
  field_simp [hp1]
  ring

private lemma midpoint_rpow_lt_secant {p c : ℝ} (hp : 1 < p) (hc : 1 < c) :
    (1 : ℝ) / c ^ p < ((c - 1) ^ (1 - p) - (c + 1) ^ (1 - p)) / (2 * (p - 1)) := by
  let ξ : ℝ → ℝ := fun t ↦ (c + t) ^ (-p) + (c - t) ^ (-p)
  let ξ' : ℝ → ℝ := fun t ↦ p * ((c - t) ^ (-p - 1) - (c + t) ^ (-p - 1))
  have hξ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ξ (ξ' t) t := by
    intro t ht
    have hct1 : 0 < c + t := by linarith [ht.1]
    have hct2 : 0 < c - t := by linarith [ht.2]
    have hd1 := (Real.hasDerivAt_rpow_const (p := -p) (Or.inl hct1.ne')).comp t
      ((hasDerivAt_id t).const_add c)
    have hd2 := (Real.hasDerivAt_rpow_const (p := -p) (Or.inl hct2.ne')).comp t
      ((hasDerivAt_id t).const_sub c)
    convert hd1.add hd2 using 1
    · ext s; rfl
    · dsimp only [ξ']; ring
  have hξ_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 2 * c ^ (-p) < ξ t := by
    intro t ht
    have hcont : ContinuousOn ξ (Set.Icc 0 t) := fun s hs ↦
      (hξ_deriv s ⟨hs.1, hs.2.trans ht.2.le⟩).continuousAt.continuousWithinAt
    have hder : ∀ s ∈ Set.Ioo 0 t, HasDerivAt ξ (ξ' s) s := fun s hs ↦
      hξ_deriv s ⟨hs.1.le, (hs.2.trans ht.2).le⟩
    obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope ξ ξ' ht.1 hcont hder
    have hcs1 : 0 < c - s := by linarith [hs.2, ht.2]
    have hcs2 : c - s < c + s := by linarith [hs.1]
    have hrpow : (c - s) ^ (p + 1) < (c + s) ^ (p + 1) :=
      Real.rpow_lt_rpow hcs1.le hcs2 (by linarith)
    have hinv : (c + s) ^ (-p - 1) < (c - s) ^ (-p - 1) := by
      have heq1 : (c + s) ^ (-p - 1) = 1 / (c + s) ^ (p + 1) := by
        rw [show -p - 1 = -(p + 1) by ring, Real.rpow_neg (by linarith), one_div]
      have heq2 : (c - s) ^ (-p - 1) = 1 / (c - s) ^ (p + 1) := by
        rw [show -p - 1 = -(p + 1) by ring, Real.rpow_neg hcs1.le, one_div]
      rw [heq1, heq2]
      exact one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos hcs1 _) hrpow
    have hξ's : 0 < ξ' s := mul_pos (by linarith) (sub_pos.mpr hinv)
    have hdiff : 0 < ξ t - ξ 0 := by
      rw [eq_div_iff (by linarith [ht.1] : t - 0 ≠ 0)] at hslope
      nlinarith [ht.1]
    have hξ0 : ξ 0 = 2 * c ^ (-p) := by simp [ξ]; ring
    linarith
  let ϕ : ℝ → ℝ := fun u ↦ -u ^ (1 - p) / (p - 1)
  let Ψ : ℝ → ℝ := fun t ↦ ϕ (c + t) - ϕ (c - t) - 2 * c ^ (-p) * t
  let Ψ' : ℝ → ℝ := fun t ↦ ξ t - 2 * c ^ (-p)
  have hΨ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Ψ (Ψ' t) t := by
    intro t ht
    have hct1 : 0 < c + t := by linarith [ht.1]
    have hct2 : 0 < c - t := by linarith [ht.2]
    have hd1 := (hasDerivAt_antideriv_rpow hp hct1).comp t ((hasDerivAt_id t).const_add c)
    have hd2 := (hasDerivAt_antideriv_rpow hp hct2).comp t ((hasDerivAt_id t).const_sub c)
    have hd3 := (hasDerivAt_id t).const_mul (2 * c ^ (-p))
    convert (hd1.sub hd2).sub hd3 using 1
    · ext s; rfl
    · dsimp only [Ψ', ξ]
      rw [Real.rpow_neg hct1.le, Real.rpow_neg hct2.le, one_div, one_div]
      ring
  have hΨ_cont : ContinuousOn Ψ (Set.Icc 0 1) := fun t ht ↦
    (hΨ_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope Ψ Ψ' zero_lt_one hΨ_cont
    (fun s hs ↦ hΨ_deriv s ⟨hs.1.le, hs.2.le⟩)
  have hΨ't : 0 < Ψ' t := sub_pos.mpr (hξ_pos t ht)
  have hΨ0 : Ψ 0 = 0 := by simp [Ψ]
  have hΨ1_pos : 0 < Ψ 1 := by
    rw [hΨ0, sub_zero, sub_zero, div_one] at hslope
    linarith
  have hc_pos : 0 < c := by linarith
  have hc_neg : c ^ (-p) = 1 / c ^ p := by rw [Real.rpow_neg hc_pos.le, one_div]
  have hϕ_diff : ϕ (c + 1) - ϕ (c - 1) =
      ((c - 1) ^ (1 - p) - (c + 1) ^ (1 - p)) / (p - 1) := by
    dsimp only [ϕ]
    ring
  have h1 : 2 * (1 / c ^ p) < ((c - 1) ^ (1 - p) - (c + 1) ^ (1 - p)) / (p - 1) := by
    dsimp only [Ψ] at hΨ1_pos
    rw [hϕ_diff, hc_neg] at hΨ1_pos
    linarith
  have hdiv : ((c - 1) ^ (1 - p) - (c + 1) ^ (1 - p)) / (2 * (p - 1)) =
      (((c - 1) ^ (1 - p) - (c + 1) ^ (1 - p)) / (p - 1)) / 2 := by
    rw [div_div, mul_comm (p - 1) 2]
  rw [hdiv]
  linarith

private lemma left_rpow_gt_secant {p u : ℝ} (hp : 1 < p) (hu : 0 < u) :
    (u ^ (1 - p) - (u + 2) ^ (1 - p)) / (2 * (p - 1)) < (1 : ℝ) / u ^ p := by
  let ϕ : ℝ → ℝ := fun x ↦ -x ^ (1 - p) / (p - 1)
  have hderiv : ∀ x ∈ Set.Icc u (u + 2), HasDerivAt ϕ ((1 : ℝ) / x ^ p) x := fun x hx ↦
    hasDerivAt_antideriv_rpow hp (by linarith [hx.1])
  have hcont : ContinuousOn ϕ (Set.Icc u (u + 2)) := fun x hx ↦
    (hderiv x hx).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ϕ (fun x ↦ (1 : ℝ) / x ^ p)
    (by linarith : u < u + 2) hcont (fun x hx ↦ hderiv x ⟨hx.1.le, hx.2.le⟩)
  have hup : u ^ p < c ^ p := Real.rpow_lt_rpow hu.le hc.1 (by linarith)
  have hlt : (1 : ℝ) / c ^ p < (1 : ℝ) / u ^ p :=
    one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos hu p) hup
  have hsec : (ϕ (u + 2) - ϕ u) / ((u + 2) - u) =
      (u ^ (1 - p) - (u + 2) ^ (1 - p)) / (2 * (p - 1)) := by
    dsimp only [ϕ]
    have hp1 : p - 1 ≠ 0 := by linarith
    field_simp [hp1]
    ring
  linarith

private lemma tendsto_nat_add_atTop (n : ℕ) : Tendsto (fun k : ℕ ↦ ((n + k : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp
    (Filter.tendsto_atTop.mpr fun B ↦ Filter.eventually_atTop.mpr ⟨B, fun _ hk ↦ by omega⟩)

/-- Strict Hermite-Hadamard midpoint lower bound on the partial odd zeta sum
`∑ k ∈ Icc 1 n, 1 / (2k - 1) ^ p` for `1 ≤ n` and `1 < p`. -/
theorem sum_Icc_odd_rpow_gt_zeta_sub {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 < p) :
    (1 - 1 / (2 : ℝ) ^ p) * (riemannZeta (p : ℂ)).re -
        1 / ((2 : ℝ) ^ p * (p - 1) * (n : ℝ) ^ (p - 1)) <
      ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (2 * (k : ℝ) - 1) ^ p := by
  let b : ℕ → ℝ := fun k ↦ (2 * ((n + k : ℕ) : ℝ)) ^ (1 - p) / (2 * (p - 1))
  have hb_step : ∀ k : ℕ,
      (1 : ℝ) / (2 * ((n + k : ℕ) : ℝ) + 1) ^ p < b k - b (k + 1) := by
    intro k
    set c : ℝ := 2 * ((n + k : ℕ) : ℝ) + 1
    have hc : 1 < c := by
      have hnk : (1 : ℝ) ≤ ((n + k : ℕ) : ℝ) := by
        exact_mod_cast le_trans hn (Nat.le_add_right n k)
      linarith
    have hmid := midpoint_rpow_lt_secant hp hc
    have hc1 : c - 1 = 2 * ((n + k : ℕ) : ℝ) := by simp [c]
    have hc2 : c + 1 = 2 * ((n + (k + 1) : ℕ) : ℝ) := by simp [c]; ring
    have hbk : b k - b (k + 1) = ((c - 1) ^ (1 - p) - (c + 1) ^ (1 - p)) / (2 * (p - 1)) := by
      simp only [b, hc1, hc2]
      ring
    rwa [← hbk] at hmid
  have hb_anti : ∀ k, b (k + 1) ≤ b k := fun k ↦ by
    have hpos : 0 < (1 : ℝ) / (2 * ((n + k : ℕ) : ℝ) + 1) ^ p := by positivity
    linarith [hb_step k]
  have hb_nonneg : ∀ k, 0 ≤ b k := fun k ↦ by
    dsimp only [b]
    exact div_nonneg (Real.rpow_nonneg (by positivity) _) (by linarith)
  have hb_tend : Tendsto b atTop (nhds 0) := by
    have hlin : Tendsto (fun k : ℕ ↦ 2 * ((n + k : ℕ) : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop zero_lt_two (tendsto_nat_add_atTop n)
    have hrpow : Tendsto (fun k : ℕ ↦ (2 * ((n + k : ℕ) : ℝ)) ^ (1 - p)) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < p - 1)).comp hlin |>.congr fun k ↦ by
        simp [show -(p - 1) = 1 - p by ring]
    simpa [b, zero_div] using hrpow.div_const (2 * (p - 1))
  obtain ⟨hb_sum, hb_tsum⟩ := summable_and_tsum_telescope hb_anti hb_nonneg hb_tend
  have hlt : (∑' k : ℕ, (1 : ℝ) / (2 * ((n + k : ℕ) : ℝ) + 1) ^ p) < b 0 := by
    rw [← hb_tsum]
    exact Summable.tsum_lt_tsum_of_nonneg (i := 0) (fun k ↦ by positivity)
      (fun k ↦ (hb_step k).le) (hb_step 0) hb_sum
  have hb0 : b 0 = 1 / ((2 : ℝ) ^ p * (p - 1) * (n : ℝ) ^ (p - 1)) := by
    have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn
    have hp1 : p - 1 ≠ 0 := by linarith
    dsimp only [b]
    rw [Nat.add_zero, Real.mul_rpow zero_le_two hn_pos.le]
    have h2 : (2 : ℝ) ^ (1 - p) * (2 : ℝ) ^ p = 2 := by
      rw [← Real.rpow_add zero_lt_two]
      norm_num
    have hn_pow : (n : ℝ) ^ (1 - p) * (n : ℝ) ^ (p - 1) = 1 := by
      rw [← Real.rpow_add hn_pos]
      simp
    rw [div_eq_div_iff (by positivity) (by positivity)]
    calc
      (2 : ℝ) ^ (1 - p) * (n : ℝ) ^ (1 - p) * ((2 : ℝ) ^ p * (p - 1) * (n : ℝ) ^ (p - 1))
        = ((2 : ℝ) ^ (1 - p) * (2 : ℝ) ^ p) *
            ((n : ℝ) ^ (1 - p) * (n : ℝ) ^ (p - 1)) * (p - 1) := by ring
      _ = 1 * (2 * (p - 1)) := by rw [h2, hn_pow]; ring
  rw [← odd_zeta_sub_sum_Icc_eq_tsum n hp, hb0] at hlt
  linarith

/-- Non-strict Hermite-Hadamard midpoint lower bound on `∑ k ∈ Icc 1 n, 1 / (2k - 1) ^ p` for
`1 ≤ n` and `1 < p`. -/
theorem sum_Icc_odd_rpow_ge_zeta_sub {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 < p) :
    (1 - 1 / (2 : ℝ) ^ p) * (riemannZeta (p : ℂ)).re -
        1 / ((2 : ℝ) ^ p * (p - 1) * (n : ℝ) ^ (p - 1)) ≤
      ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (2 * (k : ℝ) - 1) ^ p :=
  (sum_Icc_odd_rpow_gt_zeta_sub hn hp).le

/-- Strict monotone-comparison upper bound on the partial odd zeta sum
`∑ k ∈ Icc 1 n, 1 / (2k - 1) ^ p` for `n : ℕ` and `1 < p`. -/
theorem sum_Icc_odd_rpow_lt_zeta_sub (n : ℕ) {p : ℝ} (hp : 1 < p) :
    ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (2 * (k : ℝ) - 1) ^ p <
      (1 - 1 / (2 : ℝ) ^ p) * (riemannZeta (p : ℂ)).re -
        1 / (2 * (p - 1) * (2 * (n : ℝ) + 1) ^ (p - 1)) := by
  let a : ℕ → ℝ := fun k ↦ (2 * ((n + k : ℕ) : ℝ) + 1) ^ (1 - p) / (2 * (p - 1))
  have ha_step : ∀ k : ℕ,
      a k - a (k + 1) < (1 : ℝ) / (2 * ((n + k : ℕ) : ℝ) + 1) ^ p := by
    intro k
    set u : ℝ := 2 * ((n + k : ℕ) : ℝ) + 1
    have hu : 0 < u := by positivity
    have hsec := left_rpow_gt_secant hp hu
    have hu2 : u + 2 = 2 * ((n + (k + 1) : ℕ) : ℝ) + 1 := by simp [u]; ring
    have hak : a k - a (k + 1) = (u ^ (1 - p) - (u + 2) ^ (1 - p)) / (2 * (p - 1)) := by
      simp only [a, u, hu2]
      ring
    rwa [← hak] at hsec
  have ha_anti : ∀ k, a (k + 1) ≤ a k := fun k ↦ by
    set u : ℝ := 2 * ((n + k : ℕ) : ℝ) + 1
    have hu : u < u + 2 := by linarith
    have hrpow : (u + 2) ^ (1 - p) ≤ u ^ (1 - p) := by
      have heq1 : (u + 2) ^ (1 - p) = 1 / (u + 2) ^ (p - 1) := by
        rw [show 1 - p = -(p - 1) by ring, Real.rpow_neg (by positivity), one_div]
      have heq2 : u ^ (1 - p) = 1 / u ^ (p - 1) := by
        rw [show 1 - p = -(p - 1) by ring, Real.rpow_neg (by positivity), one_div]
      rw [heq1, heq2]
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) hu.le (by linarith))
    have hu2 : u + 2 = 2 * ((n + (k + 1) : ℕ) : ℝ) + 1 := by simp [u]; ring
    dsimp only [a]
    rw [← hu2]
    exact div_le_div_of_nonneg_right hrpow (by linarith)
  have ha_nonneg : ∀ k, 0 ≤ a k := fun k ↦
    div_nonneg (Real.rpow_nonneg (by positivity) _) (by linarith)
  have ha_tend : Tendsto a atTop (nhds 0) := by
    have hlin : Tendsto (fun k : ℕ ↦ 2 * ((n + k : ℕ) : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1
        (Tendsto.const_mul_atTop zero_lt_two (tendsto_nat_add_atTop n))
    have hrpow : Tendsto (fun k : ℕ ↦ (2 * ((n + k : ℕ) : ℝ) + 1) ^ (1 - p)) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < p - 1)).comp hlin |>.congr fun k ↦ by
        simp [show -(p - 1) = 1 - p by ring]
    simpa [a, zero_div] using hrpow.div_const (2 * (p - 1))
  obtain ⟨_, ha_tsum⟩ := summable_and_tsum_telescope ha_anti ha_nonneg ha_tend
  have htail_sum : Summable (fun k : ℕ ↦ (1 : ℝ) / (2 * ((n + k : ℕ) : ℝ) + 1) ^ p) := by
    have hs := (summable_nat_add_iff n).mpr (summable_odd_rpow_neg hp)
    exact hs.congr fun k ↦ by rw [Nat.add_comm]
  have hlt : a 0 < ∑' k : ℕ, (1 : ℝ) / (2 * ((n + k : ℕ) : ℝ) + 1) ^ p := by
    rw [← ha_tsum]
    exact Summable.tsum_lt_tsum_of_nonneg (i := 0) (fun k ↦ sub_nonneg.mpr (ha_anti k))
      (fun k ↦ (ha_step k).le) (ha_step 0) htail_sum
  have ha0 : a 0 = 1 / (2 * (p - 1) * (2 * (n : ℝ) + 1) ^ (p - 1)) := by
    have hp1 : p - 1 ≠ 0 := by linarith
    have hn_pow : (2 * (n : ℝ) + 1) ^ (p - 1) ≠ 0 := by positivity
    dsimp only [a]
    rw [Nat.add_zero, show 1 - p = -(p - 1) by ring, Real.rpow_neg (by positivity)]
    field_simp [hp1, hn_pow]
  rw [← odd_zeta_sub_sum_Icc_eq_tsum n hp, ha0] at hlt
  linarith

/-- As `p → 1⁺`, the product `(2 ^ p - 1) * Re ζ(p)` diverges to `+∞`. -/
theorem tendsto_two_rpow_sub_one_mul_zeta_nhdsWithin_one :
    Filter.Tendsto (fun p : ℝ ↦ ((2 : ℝ) ^ p - 1) * (riemannZeta (p : ℂ)).re)
      (nhdsWithin 1 (Set.Ioi 1)) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  set M : ℝ := max B 1
  have hM : 0 < M := lt_max_of_lt_right zero_lt_one
  set δ : ℝ := min (1 / (6 * M)) 1
  have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
  have hmem : Set.Ioo (1 : ℝ) (1 + δ) ∈ nhdsWithin (1 : ℝ) (Set.Ioi 1) :=
    Filter.inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith)))
  filter_upwards [hmem] with p hp
  have hp1 : 1 < p := hp.1
  have hp2 : p < 2 := by linarith [hp.2, min_le_right (1 / (6 * M)) 1]
  have hp_δ : p - 1 < 1 / (6 * M) := by linarith [hp.2, min_le_left (1 / (6 * M)) 1]
  have hlow := sum_Icc_odd_rpow_lt_zeta_sub 1 hp1
  have hsum1 : (∑ k ∈ Finset.Icc (1 : ℕ) 1, (1 : ℝ) / (2 * (k : ℝ) - 1) ^ p) = 1 := by
    rw [Finset.Icc_self, Finset.sum_singleton]
    push_cast
    norm_num
  rw [hsum1] at hlow
  have h3pow : (3 : ℝ) ^ (p - 1) ≤ 3 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (y := p - 1) (z := 1)
      (by norm_num : (1 : ℝ) ≤ 3) (by linarith)
  have hden : 2 * (p - 1) * (2 * ((1 : ℕ) : ℝ) + 1) ^ (p - 1) ≤ 6 * (p - 1) := by
    push_cast
    norm_num
    nlinarith
  have hfrac : 1 / (6 * (p - 1)) ≤ 1 / (2 * (p - 1) * (2 * ((1 : ℕ) : ℝ) + 1) ^ (p - 1)) :=
    one_div_le_one_div_of_le (by positivity) hden
  have hM_le : M ≤ 1 / (6 * (p - 1)) := by
    rw [le_div_iff₀ (by linarith : 0 < 6 * (p - 1))]
    rw [lt_div_iff₀ (by positivity : 0 < 6 * M)] at hp_δ
    nlinarith
  have h2p : (2 : ℝ) ≤ (2 : ℝ) ^ p := by
    simpa using Real.rpow_le_rpow_of_exponent_le (y := 1) (z := p) one_le_two hp1.le
  have h2p_pos : 0 < (2 : ℝ) ^ p := by positivity
  have hzeta_odd : M < (1 - 1 / (2 : ℝ) ^ p) * (riemannZeta (p : ℂ)).re := by linarith
  have hid : ((2 : ℝ) ^ p - 1) * (riemannZeta (p : ℂ)).re =
      (2 : ℝ) ^ p * ((1 - 1 / (2 : ℝ) ^ p) * (riemannZeta (p : ℂ)).re) := by
    field_simp [h2p_pos.ne']
  have hBM : B ≤ M := le_max_left B 1
  rw [hid]
  nlinarith

/-! ### Section 2: Critical Root `criticalDelta` -/

private lemma hasDerivAt_const_rpow {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a ^ t) (a ^ x * Real.log a) x :=
  (Real.hasStrictDerivAt_const_rpow ha x).hasDerivAt

private lemma hasDerivAt_inv_const_rpow {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 : ℝ) / a ^ t) (-(Real.log a / a ^ x)) x := by
  have hpos : a ^ x ≠ 0 := (Real.rpow_pos_of_pos ha x).ne'
  convert (hasDerivAt_const_rpow ha x).inv hpos using 1
  · ext t; simp [one_div]
  · field_simp [hpos]

private lemma strictAntiOn_Ici_of_hasDerivAt_neg {f f' : ℝ → ℝ} {a : ℝ}
    (hd : ∀ x ∈ Set.Ici a, HasDerivAt f (f' x) x) (hneg : ∀ x, a < x → f' x < 0) :
    StrictAntiOn f (Set.Ici a) := by
  intro x hx y _ hxy
  have hcont : ContinuousOn f (Set.Icc x y) := fun t ht ↦
    (hd t (le_trans hx ht.1)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hxy hcont
    (fun t ht ↦ hd t (le_trans hx ht.1.le))
  have hc_neg : f' c < 0 := hneg c (lt_of_le_of_lt hx hc.1)
  rw [eq_div_iff (sub_ne_zero.mpr hxy.ne')] at hslope
  nlinarith

private noncomputable def deltaGap (p : ℝ) : ℝ :=
  3 - (2 : ℝ) ^ p + 1 / (3 : ℝ) ^ p - (2 / 3 : ℝ) ^ p

private lemma deltaGap_mul_three_rpow (p : ℝ) :
    deltaGap p * (3 : ℝ) ^ p = (3 : ℝ) ^ (p + 1) + 1 - ((2 : ℝ) ^ p + (6 : ℝ) ^ p) := by
  have h3p : (3 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) p).ne'
  have h3_succ : (3 : ℝ) * (3 : ℝ) ^ p = (3 : ℝ) ^ (p + 1) := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3) p 1, Real.rpow_one, mul_comm]
  have h6 : (2 : ℝ) ^ p * (3 : ℝ) ^ p = (6 : ℝ) ^ p := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have h23 : (2 / 3 : ℝ) ^ p * (3 : ℝ) ^ p = (2 : ℝ) ^ p := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  dsimp only [deltaGap]
  calc
    (3 - (2 : ℝ) ^ p + 1 / (3 : ℝ) ^ p - (2 / 3 : ℝ) ^ p) * (3 : ℝ) ^ p
      = 3 * (3 : ℝ) ^ p - (2 : ℝ) ^ p * (3 : ℝ) ^ p + (1 / (3 : ℝ) ^ p) * (3 : ℝ) ^ p -
          (2 / 3 : ℝ) ^ p * (3 : ℝ) ^ p := by ring
    _ = (3 : ℝ) ^ (p + 1) + 1 - ((2 : ℝ) ^ p + (6 : ℝ) ^ p) := by
      rw [h3_succ, h6, h23, one_div_mul_cancel h3p]
      ring

private lemma deltaGap_eq_zero_iff_eq (p : ℝ) :
    deltaGap p = 0 ↔ (2 : ℝ) ^ p + (6 : ℝ) ^ p = (3 : ℝ) ^ (p + 1) + 1 := by
  have h3p : (3 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) p).ne'
  rw [← mul_eq_zero_iff_right h3p, deltaGap_mul_three_rpow]
  constructor <;> intro h <;> linarith

private lemma deltaGap_pos_of_le_one {p : ℝ} (hp : p ≤ 1) : 0 < deltaGap p := by
  rcases le_or_gt 0 p with hp0 | hp0
  · have h2 : (2 : ℝ) ^ p ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (y := p) (z := 1) one_le_two hp
    have h23 : (2 / 3 : ℝ) ^ p ≤ 1 := by
      simpa using Real.rpow_le_rpow (by norm_num) (by norm_num : (2 / 3 : ℝ) ≤ 1) hp0
    have h3 : 0 < 1 / (3 : ℝ) ^ p := by positivity
    dsimp only [deltaGap]
    linarith
  · have h3p : 0 < (3 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
    suffices 0 < deltaGap p * (3 : ℝ) ^ p from (mul_pos_iff_of_pos_right h3p).mp this
    rw [deltaGap_mul_three_rpow]
    rcases le_or_gt (-1 : ℝ) p with hpm1 | hpm1
    · have h2 : (2 : ℝ) ^ p < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hp0
      have h6 : (6 : ℝ) ^ p < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 6) hp0
      have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ (p + 1) :=
        Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 3) (by linarith)
      linarith
    · have h2 : (2 : ℝ) ^ p < 1 / 2 := by
        have := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hpm1
        rwa [show (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 by norm_num] at this
      have h6 : (6 : ℝ) ^ p < 1 / 6 := by
        have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 6) hpm1
        rwa [show (6 : ℝ) ^ (-1 : ℝ) = 1 / 6 by norm_num] at this
      have h3 : 0 < (3 : ℝ) ^ (p + 1) := Real.rpow_pos_of_pos (by norm_num) (p + 1)
      linarith

private lemma hasDerivAt_deltaGap (p : ℝ) :
    HasDerivAt deltaGap
      (-(2 : ℝ) ^ p * Real.log 2 - Real.log 3 / (3 : ℝ) ^ p -
        (2 / 3 : ℝ) ^ p * Real.log (2 / 3)) p := by
  have hd1 := (hasDerivAt_const p (3 : ℝ)).sub (hasDerivAt_const_rpow zero_lt_two p)
  have hd2 := hd1.add (hasDerivAt_inv_const_rpow (by norm_num : (0 : ℝ) < 3) p)
  have hd3 := hd2.sub (hasDerivAt_const_rpow (by norm_num : (0 : ℝ) < 2 / 3) p)
  convert hd3 using 1
  · ext t; simp [deltaGap, one_div]
  · ring

private lemma strictAntiOn_deltaGap : StrictAntiOn deltaGap (Set.Ici 1) := by
  let g' : ℝ → ℝ := fun p ↦
    -(2 : ℝ) ^ p * Real.log 2 - Real.log 3 / (3 : ℝ) ^ p - (2 / 3 : ℝ) ^ p * Real.log (2 / 3)
  refine strictAntiOn_Ici_of_hasDerivAt_neg (f' := g') (fun p _ ↦ hasDerivAt_deltaGap p)
    fun p hp ↦ ?_
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog3_lt : Real.log 3 < 3 * Real.log 2 := by
    have h8 : 3 * Real.log 2 = Real.log 8 := by
      have := Real.log_pow (2 : ℝ) 3
      norm_num at this
      linarith
    rw [h8]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have h3p : (3 : ℝ) ≤ (3 : ℝ) ^ p := by
    simpa using Real.rpow_le_rpow_of_exponent_le (y := 1) (z := p) (by norm_num : (1 : ℝ) ≤ 3) hp.le
  have hdiv : Real.log 3 / (3 : ℝ) ^ p < Real.log 2 := by
    have hle : Real.log 3 / (3 : ℝ) ^ p ≤ Real.log 3 / 3 :=
      div_le_div_of_nonneg_left hlog3_pos.le (by norm_num) h3p
    linarith
  have hlog23 : Real.log (2 / 3) = Real.log 2 - Real.log 3 :=
    Real.log_div (by norm_num) (by norm_num)
  have hpow23 : (2 / 3 : ℝ) ^ p = (2 : ℝ) ^ p / (3 : ℝ) ^ p :=
    Real.div_rpow (by norm_num) (by norm_num) p
  have h2p : 0 < (2 : ℝ) ^ p := by positivity
  have h23p : 0 < (2 : ℝ) ^ p / (3 : ℝ) ^ p := by positivity
  have h3div : 0 < Real.log 3 / (3 : ℝ) ^ p := by positivity
  have hid : g' p = -(2 : ℝ) ^ p * (Real.log 2 - Real.log 3 / (3 : ℝ) ^ p) -
      Real.log 3 / (3 : ℝ) ^ p - ((2 : ℝ) ^ p / (3 : ℝ) ^ p) * Real.log 2 := by
    dsimp only [g']
    rw [hlog23, hpow23]
    ring
  rw [hid]
  nlinarith

/-- There exists a unique real root `d` of `2 ^ d + 6 ^ d = 3 ^ (d + 1) + 1`. -/
theorem existsUnique_criticalDelta :
    ∃! d : ℝ, (2 : ℝ) ^ d + (6 : ℝ) ^ d = (3 : ℝ) ^ (d + 1) + 1 := by
  have hg1 : deltaGap 1 = 2 / 3 := by simp [deltaGap]; norm_num
  have hg2 : deltaGap 2 = -4 / 3 := by simp [deltaGap]; norm_num
  have hcont : ContinuousOn deltaGap (Set.Icc 1 2) := fun p _ ↦
    (hasDerivAt_deltaGap p).continuousAt.continuousWithinAt
  have hmem : (0 : ℝ) ∈ Set.Icc (deltaGap 2) (deltaGap 1) := by
    rw [hg1, hg2]
    constructor <;> norm_num
  obtain ⟨d, hd_Icc, hd0⟩ := intermediate_value_Icc' one_le_two hcont hmem
  refine ⟨d, (deltaGap_eq_zero_iff_eq d).mp hd0, fun y hy ↦ ?_⟩
  have hy0 : deltaGap y = 0 := (deltaGap_eq_zero_iff_eq y).mpr hy
  have hy1 : 1 ≤ y := by
    by_contra hlt
    exact (deltaGap_pos_of_le_one (le_of_not_ge hlt)).ne' hy0
  exact strictAntiOn_deltaGap.injOn hy1 hd_Icc.1 (hy0.trans hd0.symm)

/-- The unique critical exponent `δ ≈ 1.40485` solving `2 ^ δ + 6 ^ δ = 3 ^ (δ + 1) + 1`. -/
noncomputable def criticalDelta : ℝ := existsUnique_criticalDelta.choose

/-- Defining equation for `criticalDelta`: `2 ^ δ + 6 ^ δ = 3 ^ (δ + 1) + 1`. -/
theorem criticalDelta_spec :
    (2 : ℝ) ^ criticalDelta + (6 : ℝ) ^ criticalDelta = (3 : ℝ) ^ (criticalDelta + 1) + 1 :=
  existsUnique_criticalDelta.choose_spec.1

/-- Uniqueness of `criticalDelta` among all real numbers. -/
theorem criticalDelta_unique {d : ℝ}
    (hd : (2 : ℝ) ^ d + (6 : ℝ) ^ d = (3 : ℝ) ^ (d + 1) + 1) : d = criticalDelta :=
  existsUnique_criticalDelta.choose_spec.2 d hd

private lemma deltaGap_criticalDelta : deltaGap criticalDelta = 0 :=
  (deltaGap_eq_zero_iff_eq criticalDelta).mpr criticalDelta_spec

/-- The critical exponent `criticalDelta` satisfies `1 < criticalDelta`. -/
theorem one_lt_criticalDelta : 1 < criticalDelta := by
  by_contra hle
  exact (deltaGap_pos_of_le_one (not_lt.mp hle)).ne' deltaGap_criticalDelta

/-- The critical exponent `criticalDelta` satisfies `criticalDelta < 2`. -/
theorem criticalDelta_lt_two : criticalDelta < 2 := by
  have hg2 : deltaGap 2 < 0 := by simp [deltaGap]; norm_num
  by_contra hge
  have h2le : 2 ≤ criticalDelta := not_lt.mp hge
  rcases eq_or_lt_of_le h2le with h_eq | h_lt
  · have h0 := deltaGap_criticalDelta
    rw [← h_eq] at h0
    exact hg2.ne h0
  · have := strictAntiOn_deltaGap (by norm_num : (2 : ℝ) ∈ Set.Ici 1)
      (le_trans one_le_two h2le) h_lt
    linarith [deltaGap_criticalDelta]

/-- For `1 ≤ p < criticalDelta`, the quantity `3 - 2 ^ p + 1 / 3 ^ p - (2 / 3) ^ p` is strictly
positive. -/
theorem three_sub_two_rpow_pos_of_lt_criticalDelta {p : ℝ} (hp1 : 1 ≤ p) (hp : p < criticalDelta) :
    0 < 3 - (2 : ℝ) ^ p + 1 / (3 : ℝ) ^ p - (2 / 3 : ℝ) ^ p := by
  change 0 < deltaGap p
  rw [← deltaGap_criticalDelta]
  exact strictAntiOn_deltaGap hp1 one_lt_criticalDelta.le hp

/-- For `criticalDelta < p`, the quantity `3 - 2 ^ p + 1 / 3 ^ p - (2 / 3) ^ p` is strictly
negative. -/
theorem three_sub_two_rpow_neg_of_criticalDelta_lt {p : ℝ} (hp : criticalDelta < p) :
    3 - (2 : ℝ) ^ p + 1 / (3 : ℝ) ^ p - (2 / 3 : ℝ) ^ p < 0 := by
  change deltaGap p < 0
  rw [← deltaGap_criticalDelta]
  exact strictAntiOn_deltaGap one_lt_criticalDelta.le (one_lt_criticalDelta.le.trans hp.le) hp

/-- The quantity `3 - 2 ^ p + 1 / 3 ^ p - (2 / 3) ^ p` vanishes if and only if
`p = criticalDelta`. -/
theorem three_sub_two_rpow_eq_zero_iff {p : ℝ} :
    3 - (2 : ℝ) ^ p + 1 / (3 : ℝ) ^ p - (2 / 3 : ℝ) ^ p = 0 ↔ p = criticalDelta := by
  change deltaGap p = 0 ↔ p = criticalDelta
  rw [deltaGap_eq_zero_iff_eq]
  exact ⟨criticalDelta_unique, fun h ↦ h ▸ criticalDelta_spec⟩

/-- For `1 ≤ p`, `3 - 2 ^ p + 1 / 3 ^ p - (2 / 3) ^ p ≤ 0` holds if and only if
`criticalDelta ≤ p`. -/
theorem three_sub_two_rpow_nonpos_iff {p : ℝ} (hp1 : 1 ≤ p) :
    3 - (2 : ℝ) ^ p + 1 / (3 : ℝ) ^ p - (2 / 3 : ℝ) ^ p ≤ 0 ↔ criticalDelta ≤ p := by
  change deltaGap p ≤ 0 ↔ criticalDelta ≤ p
  rw [← deltaGap_criticalDelta]
  exact strictAntiOn_deltaGap.le_iff_ge hp1 one_lt_criticalDelta.le

/-! ### Section 3: Critical Root `criticalMu` -/

private noncomputable def muGap (p : ℝ) : ℝ :=
  (1 - 1 / (2 : ℝ) ^ p) * (riemannZeta (p : ℂ)).re -
    (2 : ℝ) ^ (p - 1) * (1 / 2 + 1 / ((2 : ℝ) ^ p - 1))

private noncomputable def muHead (p : ℝ) : ℝ :=
  1 + 1 / (3 : ℝ) ^ p + 1 / (5 : ℝ) ^ p + 1 / (7 : ℝ) ^ p + 1 / (9 : ℝ) ^ p -
    (2 : ℝ) ^ (p - 1) * (1 / 2 + 1 / ((2 : ℝ) ^ p - 1))

private noncomputable def muTail (p : ℝ) : ℝ :=
  ∑' k : ℕ, (1 : ℝ) / (2 * ((k + 5 : ℕ) : ℝ) + 1) ^ p

private lemma muGap_eq_head_add_tail {p : ℝ} (hp : 1 < p) :
    muGap p = muHead p + muTail p := by
  have hsplit := (summable_odd_rpow_neg hp).sum_add_tsum_nat_add 5
  rw [tsum_odd_rpow_neg hp] at hsplit
  have hsum5 : (∑ k ∈ Finset.range 5, (1 : ℝ) / (2 * (k : ℝ) + 1) ^ p) =
      1 + 1 / (3 : ℝ) ^ p + 1 / (5 : ℝ) ^ p + 1 / (7 : ℝ) ^ p + 1 / (9 : ℝ) ^ p := by
    simp [Finset.sum_range_succ]
    norm_num
  dsimp only [muGap, muHead, muTail]
  linarith

private lemma antitoneOn_muTail : AntitoneOn muTail (Set.Ioi 1) := by
  intro p hp q hq hpq
  have hsp : Summable (fun k : ℕ ↦ (1 : ℝ) / (2 * ((k + 5 : ℕ) : ℝ) + 1) ^ p) :=
    (summable_nat_add_iff 5).mpr (summable_odd_rpow_neg hp)
  have hsq : Summable (fun k : ℕ ↦ (1 : ℝ) / (2 * ((k + 5 : ℕ) : ℝ) + 1) ^ q) :=
    (summable_nat_add_iff 5).mpr (summable_odd_rpow_neg hq)
  refine Summable.tsum_le_tsum (fun k ↦ ?_) hsq hsp
  have hm : (1 : ℝ) ≤ 2 * ((k + 5 : ℕ) : ℝ) + 1 := by
    have : (0 : ℝ) ≤ ((k + 5 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  exact one_div_le_one_div_of_le (by positivity) (Real.rpow_le_rpow_of_exponent_le hm hpq)

private lemma rpow_lt_of_lt_three_halves {a b p : ℝ} (ha : 1 < a) (hb : 0 < b)
    (hp : p < 3 / 2) (hsq : a ^ (3 : ℕ) ≤ b ^ (2 : ℕ)) : a ^ p < b := by
  have h1 : (a ^ p) ^ (2 : ℕ) = a ^ (p * 2) := by
    rw [← Real.rpow_natCast (a ^ p) 2, ← Real.rpow_mul (by linarith)]
    norm_cast
  have h2 : a ^ (p * 2) < a ^ (3 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt ha (by linarith)
  have h3 : a ^ (3 : ℝ) = a ^ (3 : ℕ) := by norm_cast
  rw [h3] at h2
  have hsq_lt : (a ^ p) ^ (2 : ℕ) < b ^ (2 : ℕ) := by linarith
  by_contra! hle
  have := pow_le_pow_left₀ hb.le hle 2
  linarith

private lemma mul_log_two_div_lt_log_div_rpow {k : ℕ} {a b p : ℝ} (ha : 1 < a) (hb : 0 < b)
    (hp : p < 3 / 2) (hpow : (2 : ℝ) ^ k < a) (hsq : a ^ (3 : ℕ) ≤ b ^ (2 : ℕ)) :
    (k : ℝ) * Real.log 2 / b < Real.log a / a ^ p := by
  have hlog : (k : ℝ) * Real.log 2 < Real.log a := by
    rw [← Real.log_pow]; exact Real.log_lt_log (by positivity) hpow
  have hap : a ^ p < b := rpow_lt_of_lt_three_halves ha hb hp hsq
  exact lt_trans (div_lt_div_of_pos_right hlog hb)
    (div_lt_div_of_pos_left (Real.log_pos ha) (by positivity) hap)

private lemma strictAntiOn_muHead : StrictAntiOn muHead (Set.Ici 1) := by
  have hrhs_eq : ∀ p : ℝ, (2 : ℝ) ^ p ≠ 1 →
      (2 : ℝ) ^ (p - 1) * (1 / 2 + 1 / ((2 : ℝ) ^ p - 1)) =
        (2 : ℝ) ^ p / 4 + 1 / 2 + 1 / (2 * ((2 : ℝ) ^ p - 1)) := by
    intro p hu1
    have hsub : (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ p / 2 := by
      rw [Real.rpow_sub_one two_ne_zero p]
    have hu_ne : (2 : ℝ) ^ p - 1 ≠ 0 := sub_ne_zero.mpr hu1
    rw [hsub]
    field_simp [hu_ne]
    ring
  let f₀' : ℝ → ℝ := fun p ↦
    -(Real.log 3 / (3 : ℝ) ^ p + Real.log 5 / (5 : ℝ) ^ p +
        Real.log 7 / (7 : ℝ) ^ p + Real.log 9 / (9 : ℝ) ^ p) +
      ((2 : ℝ) ^ p / (2 * ((2 : ℝ) ^ p - 1) ^ (2 : ℕ)) - (2 : ℝ) ^ p / 4) * Real.log 2
  have hd : ∀ p ∈ Set.Ici (1 : ℝ), HasDerivAt muHead (f₀' p) p := by
    intro p hp
    have hu_gt : (1 : ℝ) < (2 : ℝ) ^ p := by
      have : (2 : ℝ) ≤ (2 : ℝ) ^ p := by
        simpa using Real.rpow_le_rpow_of_exponent_le (y := 1) (z := p) one_le_two hp
      linarith
    let alt : ℝ → ℝ := fun t ↦
      1 + 1 / (3 : ℝ) ^ t + 1 / (5 : ℝ) ^ t + 1 / (7 : ℝ) ^ t + 1 / (9 : ℝ) ^ t -
        ((2 : ℝ) ^ t / 4 + 1 / 2 + 1 / (2 * ((2 : ℝ) ^ t - 1)))
    have hev : alt =ᶠ[𝓝 p] muHead := by
      have hev_gt : ∀ᶠ t in 𝓝 p, (1 : ℝ) < (2 : ℝ) ^ t :=
        (hasDerivAt_const_rpow zero_lt_two p).continuousAt.eventually (lt_mem_nhds hu_gt)
      filter_upwards [hev_gt] with t ht
      dsimp only [alt, muHead]
      rw [hrhs_eq t ht.ne']
    have hd_sum := ((((hasDerivAt_const p (1 : ℝ)).add
      (hasDerivAt_inv_const_rpow (by norm_num : (0 : ℝ) < 3) p)).add
      (hasDerivAt_inv_const_rpow (by norm_num : (0 : ℝ) < 5) p)).add
      (hasDerivAt_inv_const_rpow (by norm_num : (0 : ℝ) < 7) p)).add
      (hasDerivAt_inv_const_rpow (by norm_num : (0 : ℝ) < 9) p)
    have hd_u := hasDerivAt_const_rpow zero_lt_two p
    have hden_ne : 2 * ((2 : ℝ) ^ p - 1) ≠ 0 := by linarith
    have hd_inv := ((hd_u.sub_const 1).const_mul (2 : ℝ)).inv hden_ne
    have hd_rhs := ((hd_u.div_const 4).add (hasDerivAt_const p (1 / 2 : ℝ))).add hd_inv
    have hd_alt : HasDerivAt alt (f₀' p) p := by
      convert hd_sum.sub hd_rhs using 1
      · ext t; simp [alt, one_div]
      · dsimp only [f₀']
        have hu_sub_ne : (2 : ℝ) ^ p - 1 ≠ 0 := by linarith
        field_simp [hu_sub_ne]
        ring
    exact hd_alt.congr_of_eventuallyEq hev.symm
  refine strictAntiOn_Ici_of_hasDerivAt_neg hd fun p hp ↦ ?_
  set u : ℝ := (2 : ℝ) ^ p
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsum_pos : 0 < Real.log 3 / (3 : ℝ) ^ p + Real.log 5 / (5 : ℝ) ^ p +
      Real.log 7 / (7 : ℝ) ^ p + Real.log 9 / (9 : ℝ) ^ p := by
    have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have h5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
    have h7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
    have h9 : 0 < Real.log 9 := Real.log_pos (by norm_num)
    positivity
  rcases le_or_gt (3 / 2 : ℝ) p with hp32 | hp32
  · have hu32 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ u :=
      Real.rpow_le_rpow_of_exponent_le one_le_two hp32
    have h52 : (5 / 2 : ℝ) < (2 : ℝ) ^ (3 / 2 : ℝ) := by
      have hpos : 0 ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by positivity
      have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = 8 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two]
        norm_num
      nlinarith
    have hu_gt : 5 / 2 < u := lt_of_lt_of_le h52 hu32
    have hu_pos : 0 < u := by linarith
    have hsq_gt : 4 < 2 * (u - 1) ^ (2 : ℕ) := by nlinarith
    have hneg_term : u / (2 * (u - 1) ^ (2 : ℕ)) - u / 4 < 0 := by
      have : u / (2 * (u - 1) ^ (2 : ℕ)) < u / 4 :=
        div_lt_div_of_pos_left hu_pos (by norm_num) hsq_gt
      linarith
    dsimp only [f₀']
    change -(Real.log 3 / (3 : ℝ) ^ p + Real.log 5 / (5 : ℝ) ^ p +
        Real.log 7 / (7 : ℝ) ^ p + Real.log 9 / (9 : ℝ) ^ p) +
      (u / (2 * (u - 1) ^ (2 : ℕ)) - u / 4) * Real.log 2 < 0
    nlinarith
  · have hu2 : 2 ≤ u := by
      simpa [u] using Real.rpow_le_rpow_of_exponent_le (y := 1) (z := p) one_le_two hp.le
    have hub : u / (2 * (u - 1) ^ (2 : ℕ)) - u / 4 ≤ 1 / 2 := by
      have hu1 : 0 < u - 1 := by linarith
      rw [div_sub_div _ _ (by positivity) (by norm_num), div_le_iff₀ (by positivity)]
      nlinarith
    have ht3 : Real.log 2 / 6 < Real.log 3 / (3 : ℝ) ^ p := by
      simpa using mul_log_two_div_lt_log_div_rpow (k := 1) (by norm_num) (by norm_num) hp32
        (by norm_num) (by norm_num)
    have ht5 : 2 * Real.log 2 / 12 < Real.log 5 / (5 : ℝ) ^ p := by
      simpa using mul_log_two_div_lt_log_div_rpow (k := 2) (by norm_num) (by norm_num) hp32
        (by norm_num) (by norm_num)
    have ht7 : 2 * Real.log 2 / 19 < Real.log 7 / (7 : ℝ) ^ p := by
      simpa using mul_log_two_div_lt_log_div_rpow (k := 2) (by norm_num) (by norm_num) hp32
        (by norm_num) (by norm_num)
    have ht9 : 3 * Real.log 2 / 27 < Real.log 9 / (9 : ℝ) ^ p := by
      simpa using mul_log_two_div_lt_log_div_rpow (k := 3) (by norm_num) (by norm_num) hp32
        (by norm_num) (by norm_num)
    dsimp only [f₀']
    change -(Real.log 3 / (3 : ℝ) ^ p + Real.log 5 / (5 : ℝ) ^ p +
        Real.log 7 / (7 : ℝ) ^ p + Real.log 9 / (9 : ℝ) ^ p) +
      (u / (2 * (u - 1) ^ (2 : ℕ)) - u / 4) * Real.log 2 < 0
    nlinarith

private lemma strictAntiOn_muGap : StrictAntiOn muGap (Set.Ioi 1) := by
  intro p hp q hq hpq
  rw [muGap_eq_head_add_tail hp, muGap_eq_head_add_tail hq]
  exact add_lt_add_of_lt_of_le
    (strictAntiOn_muHead (le_of_lt hp) (le_of_lt hq) hpq)
    (antitoneOn_muTail hp hq hpq.le)

private lemma continuousOn_muGap : ContinuousOn muGap (Set.Ioi 1) := by
  intro p hp
  have hp_ne : (p : ℂ) ≠ 1 := by exact_mod_cast (ne_of_gt hp)
  have hζ : ContinuousAt (fun t : ℝ ↦ (riemannZeta (t : ℂ)).re) p :=
    Complex.continuous_re.continuousAt.comp
      ((differentiableAt_riemannZeta hp_ne).continuousAt.comp
        Complex.continuous_ofReal.continuousAt)
  have h2p_gt : (1 : ℝ) < (2 : ℝ) ^ p := Real.one_lt_rpow one_lt_two (by linarith [hp.out])
  have h2p_cont : ContinuousAt (fun t : ℝ ↦ (2 : ℝ) ^ t) p :=
    (hasDerivAt_const_rpow zero_lt_two p).continuousAt
  have h2pm1_cont : ContinuousAt (fun t : ℝ ↦ (2 : ℝ) ^ (t - 1)) p :=
    ((hasDerivAt_const_rpow zero_lt_two (p - 1)).comp p
      ((hasDerivAt_id p).sub_const 1)).continuousAt
  have h1 : ContinuousAt (fun t : ℝ ↦ (1 - 1 / (2 : ℝ) ^ t) * (riemannZeta (t : ℂ)).re) p :=
    (continuousAt_const.sub (continuousAt_const.div h2p_cont (by positivity))).mul hζ
  have h2 : ContinuousAt (fun t : ℝ ↦ (2 : ℝ) ^ (t - 1) * (1 / 2 + 1 / ((2 : ℝ) ^ t - 1))) p :=
    h2pm1_cont.mul (continuousAt_const.add
      (continuousAt_const.div (h2p_cont.sub continuousAt_const) (by linarith)))
  exact (h1.sub h2).continuousWithinAt

private lemma muGap_three_halves_pos : 0 < muGap (3 / 2) := by
  have hlow := sum_Icc_odd_rpow_lt_zeta_sub 1 (p := 3 / 2) (by norm_num)
  have hsum1 : (∑ k ∈ Finset.Icc (1 : ℕ) 1, (1 : ℝ) / (2 * (k : ℝ) - 1) ^ (3 / 2 : ℝ)) = 1 := by
    rw [Finset.Icc_self, Finset.sum_singleton]
    push_cast
    norm_num
  rw [hsum1] at hlow
  have h3_half_lt : (3 : ℝ) ^ (1 / 2 : ℝ) < 7 / 4 := by
    have hpos : 0 ≤ (3 : ℝ) ^ (1 / 2 : ℝ) := by positivity
    have hsq : ((3 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = 3 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    nlinarith
  have htail_lb : 4 / 7 <
      1 / (2 * ((3 / 2 : ℝ) - 1) * (2 * ((1 : ℕ) : ℝ) + 1) ^ ((3 / 2 : ℝ) - 1)) := by
    push_cast
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, show 2 * (1 : ℝ) + 1 = 3 by norm_num,
      show 2 * (1 / 2 : ℝ) * (3 : ℝ) ^ (1 / 2 : ℝ) = (3 : ℝ) ^ (1 / 2 : ℝ) by ring]
    have hpos : 0 < (3 : ℝ) ^ (1 / 2 : ℝ) := by positivity
    rw [div_lt_div_iff₀ (by norm_num) hpos]
    linarith
  have hzeta_lb :
      11 / 7 < (1 - 1 / (2 : ℝ) ^ (3 / 2 : ℝ)) * (riemannZeta ((3 / 2 : ℝ) : ℂ)).re := by
    linarith
  set s : ℝ := (2 : ℝ) ^ (1 / 2 : ℝ)
  have hs_pos : 0 ≤ s := by positivity
  have hs_sq : s ^ (2 : ℕ) = 2 := by
    dsimp only [s]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two]
    norm_num
  have hs_lb : 7 / 5 < s := by nlinarith
  have hs_ub : s < 17 / 12 := by nlinarith
  have h2_32 : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * s := by
    dsimp only [s]
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add zero_lt_two, Real.rpow_one]
  have h2_half : (2 : ℝ) ^ ((3 / 2 : ℝ) - 1) = s := by
    dsimp only [s]
    congr 1
    norm_num
  have hinv_ub : 1 / ((2 : ℝ) ^ (3 / 2 : ℝ) - 1) < 5 / 9 := by
    rw [h2_32, div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hrhs_ub : (2 : ℝ) ^ ((3 / 2 : ℝ) - 1) * (1 / 2 + 1 / ((2 : ℝ) ^ (3 / 2 : ℝ) - 1)) <
      323 / 216 := by
    rw [h2_half]
    nlinarith
  dsimp only [muGap]
  linarith

private lemma muGap_two_neg : muGap 2 < 0 := by
  have hub := sum_Icc_odd_rpow_gt_zeta_sub (n := 1) le_rfl (p := 2) (by norm_num)
  have hsum1 : (∑ k ∈ Finset.Icc (1 : ℕ) 1, (1 : ℝ) / (2 * (k : ℝ) - 1) ^ (2 : ℝ)) = 1 := by
    rw [Finset.Icc_self, Finset.sum_singleton]
    push_cast
    norm_num
  rw [hsum1] at hub
  have hrem :
      1 / ((2 : ℝ) ^ (2 : ℝ) * ((2 : ℝ) - 1) * ((1 : ℕ) : ℝ) ^ ((2 : ℝ) - 1)) = 1 / 4 := by
    norm_num
  rw [hrem] at hub
  have hrhs : (2 : ℝ) ^ ((2 : ℝ) - 1) * (1 / 2 + 1 / ((2 : ℝ) ^ (2 : ℝ) - 1)) = 5 / 3 := by
    norm_num
  dsimp only [muGap]
  linarith

/-- There exists a unique real root `m > 1` of
`(1 - 1 / 2 ^ m) * Re ζ(m) = 2 ^ (m - 1) * (1 / 2 + 1 / (2 ^ m - 1))`. -/
theorem existsUnique_criticalMu :
    ∃! m : ℝ, 1 < m ∧
      (1 - 1 / (2 : ℝ) ^ m) * (riemannZeta (m : ℂ)).re =
        (2 : ℝ) ^ (m - 1) * (1 / 2 + 1 / ((2 : ℝ) ^ m - 1)) := by
  have hsub : Set.Icc (3 / 2 : ℝ) 2 ⊆ Set.Ioi 1 := fun x hx ↦ Set.mem_Ioi.mpr (by linarith [hx.1])
  have hcont : ContinuousOn muGap (Set.Icc (3 / 2) 2) := continuousOn_muGap.mono hsub
  have hmem : (0 : ℝ) ∈ Set.Icc (muGap 2) (muGap (3 / 2)) :=
    ⟨muGap_two_neg.le, muGap_three_halves_pos.le⟩
  obtain ⟨m, hm_Icc, hm0⟩ := intermediate_value_Icc' (by norm_num : (3 / 2 : ℝ) ≤ 2) hcont hmem
  have hm1 : 1 < m := hsub hm_Icc
  have hmeq : (1 - 1 / (2 : ℝ) ^ m) * (riemannZeta (m : ℂ)).re =
      (2 : ℝ) ^ (m - 1) * (1 / 2 + 1 / ((2 : ℝ) ^ m - 1)) := sub_eq_zero.mp hm0
  refine ⟨m, ⟨hm1, hmeq⟩, fun y ⟨hy1, hyeq⟩ ↦ ?_⟩
  have hy0 : muGap y = 0 := sub_eq_zero.mpr hyeq
  exact strictAntiOn_muGap.injOn hy1 hm1 (hy0.trans hm0.symm)

/-- The unique critical exponent `μ ≈ 1.6181` on `(1, ∞)` solving
`(1 - 1 / 2 ^ μ) * Re ζ(μ) = 2 ^ (μ - 1) * (1 / 2 + 1 / (2 ^ μ - 1))`. -/
noncomputable def criticalMu : ℝ := existsUnique_criticalMu.choose

/-- The critical exponent `criticalMu` satisfies `1 < criticalMu`. -/
theorem one_lt_criticalMu : 1 < criticalMu :=
  existsUnique_criticalMu.choose_spec.1.1

/-- Defining equation for `criticalMu`:
`(1 - 1 / 2 ^ μ) * Re ζ(μ) = 2 ^ (μ - 1) * (1 / 2 + 1 / (2 ^ μ - 1))`. -/
theorem criticalMu_spec :
    (1 - 1 / (2 : ℝ) ^ criticalMu) * (riemannZeta (criticalMu : ℂ)).re =
      (2 : ℝ) ^ (criticalMu - 1) * (1 / 2 + 1 / ((2 : ℝ) ^ criticalMu - 1)) :=
  existsUnique_criticalMu.choose_spec.1.2

/-- Uniqueness of `criticalMu` among all real numbers `m > 1`. -/
theorem criticalMu_unique {m : ℝ} (hm1 : 1 < m)
    (hm : (1 - 1 / (2 : ℝ) ^ m) * (riemannZeta (m : ℂ)).re =
      (2 : ℝ) ^ (m - 1) * (1 / 2 + 1 / ((2 : ℝ) ^ m - 1))) : m = criticalMu :=
  existsUnique_criticalMu.choose_spec.2 m ⟨hm1, hm⟩

private lemma muGap_criticalMu : muGap criticalMu = 0 :=
  sub_eq_zero.mpr criticalMu_spec

/-- The critical exponent `criticalMu` satisfies `3 / 2 < criticalMu`. -/
theorem three_halves_lt_criticalMu : 3 / 2 < criticalMu := by
  by_contra hle
  have hle' : criticalMu ≤ 3 / 2 := not_lt.mp hle
  rcases eq_or_lt_of_le hle' with h_eq | h_lt
  · have h0 := muGap_criticalMu
    rw [h_eq] at h0
    exact muGap_three_halves_pos.ne' h0
  · have := strictAntiOn_muGap one_lt_criticalMu (by norm_num : (1 : ℝ) < 3 / 2) h_lt
    linarith [muGap_criticalMu, muGap_three_halves_pos]

/-- The critical exponent `criticalMu` satisfies `criticalMu < 2`. -/
theorem criticalMu_lt_two : criticalMu < 2 := by
  by_contra hge
  have hge' : 2 ≤ criticalMu := not_lt.mp hge
  rcases eq_or_lt_of_le hge' with h_eq | h_lt
  · have h0 := muGap_criticalMu
    rw [← h_eq] at h0
    exact muGap_two_neg.ne h0
  · have := strictAntiOn_muGap (by norm_num : (1 : ℝ) < 2) one_lt_criticalMu h_lt
    linarith [muGap_criticalMu, muGap_two_neg]

/-- For `1 < p < criticalMu`, `(1 - 1 / 2 ^ p) * Re ζ(p)` strictly exceeds
`2 ^ (p - 1) * (1 / 2 + 1 / (2 ^ p - 1))`. -/
theorem one_sub_two_rpow_inv_mul_zeta_gt_of_lt_criticalMu {p : ℝ} (hp1 : 1 < p)
    (hp : p < criticalMu) :
    (2 : ℝ) ^ (p - 1) * (1 / 2 + 1 / ((2 : ℝ) ^ p - 1)) <
      (1 - 1 / (2 : ℝ) ^ p) * (riemannZeta (p : ℂ)).re := by
  have h := strictAntiOn_muGap hp1 one_lt_criticalMu hp
  rw [muGap_criticalMu] at h
  exact sub_pos.mp h

/-- For `criticalMu < p`, `(1 - 1 / 2 ^ p) * Re ζ(p)` is strictly smaller than
`2 ^ (p - 1) * (1 / 2 + 1 / (2 ^ p - 1))`. -/
theorem one_sub_two_rpow_inv_mul_zeta_lt_of_criticalMu_lt {p : ℝ} (hp : criticalMu < p) :
    (1 - 1 / (2 : ℝ) ^ p) * (riemannZeta (p : ℂ)).re <
      (2 : ℝ) ^ (p - 1) * (1 / 2 + 1 / ((2 : ℝ) ^ p - 1)) := by
  have hp1 : 1 < p := lt_trans one_lt_criticalMu hp
  have h := strictAntiOn_muGap one_lt_criticalMu hp1 hp
  rw [muGap_criticalMu] at h
  exact sub_neg.mp h

/-- For `1 < p`, `(1 - 1 / 2 ^ p) * Re ζ(p) ≤ 2 ^ (p - 1) * (1 / 2 + 1 / (2 ^ p - 1))` holds if
and only if `criticalMu ≤ p`. -/
theorem one_sub_two_rpow_inv_mul_zeta_le_iff {p : ℝ} (hp1 : 1 < p) :
    (1 - 1 / (2 : ℝ) ^ p) * (riemannZeta (p : ℂ)).re ≤
        (2 : ℝ) ^ (p - 1) * (1 / 2 + 1 / ((2 : ℝ) ^ p - 1)) ↔
      criticalMu ≤ p := by
  rw [← sub_nonpos]
  change muGap p ≤ 0 ↔ criticalMu ≤ p
  rw [← muGap_criticalMu]
  exact strictAntiOn_muGap.le_iff_ge hp1 one_lt_criticalMu

end Papers.arxiv_2501_17566
