module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Karl Dilcher, Christophe Vignat,
"Powers of the arcsine and infinite classes of series involving central binomial coefficients",
arXiv:2511.18032 (v1), https://arxiv.org/abs/2511.18032. Original paper copyright (c) 2025
Karl Dilcher, Christophe Vignat, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.GammaBinomial
public import Papers.arxiv_2511_18032.PowerSeriesTransform

import PaperLib.Combinatorics.Enumerative.CentralBinomial
import Papers.arxiv_2511_18032.FirstPower
import Papers.arxiv_2511_18032.FourthPower

/-!
# Limit Expressions for Powers of `π` and Shifted Central-Binomial Power Series

This module formalizes Section 8 (`\label{sec:7}`, "Some limit expressions") of Dilcher and Vignat
(`arXiv:2511.18032v1`). Specifically, we establish:

1. **Asymptotic series limits for powers of `π` (`π`, `π ^ 2`, `π ^ 3`, `π ^ 4`)**: unconditional
   `Filter.atTop` limits over all `n : ℕ` for four families of shifted central-binomial infinite
   series scaled by `2 ^ (n + 1) / Real.gammaChoose n (n / 2)` and
   `2 ^ (n + 3) / Real.gammaChoose n (n / 2)`, combining the even- and odd-index boundary
   evaluations at `x = 1` with Legendre's duplication identity for half-integer Gamma-binomial
   coefficients.
2. **Explicit two-sided central binomial bounds**: for every `k ≥ 1`, the chained inequalities
   `4 ^ k / √(π * k) * (7 / 8) ≤ 4 ^ k / √(π * k) * (1 - 1 / (8 * k)) < (2 * k).choose k <
   4 ^ k / √(π * k)`.
3. **Locally uniform and pointwise power-series limits on `(-1, 1)`**: as `n → ∞`,
   `(2n + 1) ∑_{k = 0}^∞ ((2k).choose k / (2k + 2n + 1)) (x / 2)^{2k} → 1 / √(1 - x ^ 2)` and
   `(2n + 1) ∑_{k = 1}^∞ (2x)^{2k - 1} / ((2k).choose k * k * (2k + 2n)) →
   Real.arcsin x / √(1 - x ^ 2)` uniformly on every compact subset of `(-1, 1)`, locally uniformly
   on `(-1, 1)`, and pointwise for all `|x| < 1`.

## Main declarations (in `namespace Papers.arxiv_2511_18032`)

* `tendsto_scaled_tsum_centralBinom_eq_pi`: scaled shifted central-binomial series limit equal
  to `Real.pi`.
* `tendsto_scaled_tsum_four_pow_div_centralBinom_eq_pi_sq`: scaled reciprocal central-binomial
  series limit equal to `Real.pi ^ 2`.
* `tendsto_scaled_tsum_oddHarmonicSq_eq_pi_cube`: scaled odd-harmonic central-binomial series
  limit equal to `Real.pi ^ 3`.
* `tendsto_scaled_tsum_evenHarmonicSq_eq_pi_fourth`: scaled even-harmonic reciprocal
  central-binomial series limit equal to `Real.pi ^ 4`.
* `four_pow_div_sqrt_pi_mul_seven_eighths_le`,
  `four_pow_div_sqrt_pi_mul_one_sub_lt_centralBinom`,
  `centralBinom_lt_four_pow_div_sqrt_pi`: explicit two-sided bounds on `((2 * k).choose k : ℝ)`
  for `1 ≤ k`.
* `tendstoUniformlyOn_odd_mul_tsum_centralBinom_half_pow`,
  `tendstoLocallyUniformlyOn_odd_mul_tsum_centralBinom_half_pow`,
  `tendsto_odd_mul_tsum_centralBinom_half_pow`: compact-uniform, locally uniform, and pointwise
  limits to `1 / √(1 - x ^ 2)` on `(-1, 1)`.
* `tendstoUniformlyOn_odd_mul_tsum_two_mul_pow_div_centralBinom`,
  `tendstoLocallyUniformlyOn_odd_mul_tsum_two_mul_pow_div_centralBinom`,
  `tendsto_odd_mul_tsum_two_mul_pow_div_centralBinom`: compact-uniform, locally uniform, and
  pointwise limits to `Real.arcsin x / √(1 - x ^ 2)` on `(-1, 1)`.

## Source correspondence

* `\label{cor:7.1}`:
  - `\label{4.16}`: `tendsto_scaled_tsum_centralBinom_eq_pi`.
  - `\label{4.17}` (and `\label{1.3}`):
    `tendsto_scaled_tsum_four_pow_div_centralBinom_eq_pi_sq`.
  - `\label{5.20}`: `tendsto_scaled_tsum_oddHarmonicSq_eq_pi_cube`.
  - `\label{6.15}`: `tendsto_scaled_tsum_evenHarmonicSq_eq_pi_fourth`.
* `\label{7.10}`: `four_pow_div_sqrt_pi_mul_seven_eighths_le`,
  `four_pow_div_sqrt_pi_mul_one_sub_lt_centralBinom`,
  `centralBinom_lt_four_pow_div_sqrt_pi`.
* `\label{cor:7.2}`:
  - `\label{7.8}`: `tendstoUniformlyOn_odd_mul_tsum_centralBinom_half_pow`,
    `tendstoLocallyUniformlyOn_odd_mul_tsum_centralBinom_half_pow`,
    `tendsto_odd_mul_tsum_centralBinom_half_pow`.
  - `\label{7.9}`: `tendstoUniformlyOn_odd_mul_tsum_two_mul_pow_div_centralBinom`,
    `tendstoLocallyUniformlyOn_odd_mul_tsum_two_mul_pow_div_centralBinom`,
    `tendsto_odd_mul_tsum_two_mul_pow_div_centralBinom`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_18032

noncomputable section

open Filter Finset Real
open scoped Topology

/-! ### Auxiliary parity, Gamma-binomial, and partial-sum limit lemmas -/

private lemma tendsto_atTop_of_even_of_odd {u : ℕ → ℝ} {L : ℝ}
    (heven : Filter.Tendsto (fun m : ℕ ↦ u (2 * m)) Filter.atTop (nhds L))
    (hodd : Filter.Tendsto (fun m : ℕ ↦ u (2 * m + 1)) Filter.atTop (nhds L)) :
    Filter.Tendsto u Filter.atTop (nhds L) := by
  rw [Filter.tendsto_iff_forall_eventually_mem] at heven hodd ⊢
  intro s hs
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (heven s hs)
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp (hodd s hs)
  refine Filter.eventually_atTop.mpr ⟨2 * (M₀ + M₁) + 1, fun n hn ↦ ?_⟩
  rcases n.even_or_odd' with ⟨m, rfl | rfl⟩
  · exact hM₀ m (by omega)
  · exact hM₁ m (by omega)

private lemma gammaChoose_half_ne_zero (n : ℕ) :
    Real.gammaChoose (n : ℝ) ((n : ℝ) / 2) ≠ 0 := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  exact Real.gammaChoose_ne_zero (by linarith) (by linarith) (by linarith)

private lemma even_gammaChoose_half_eq (m : ℕ) :
    Real.gammaChoose ((2 * m : ℕ) : ℝ) (((2 * m : ℕ) : ℝ) / 2) = ((2 * m).choose m : ℝ) := by
  have hdiv : ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
  rw [hdiv, Real.gammaChoose_natCast]

private lemma centralBinom_cast_ne_zero (m : ℕ) : ((2 * m).choose m : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.centralBinom_eq_two_mul_choose m ▸ (Nat.centralBinom_pos m).ne')

private lemma odd_prefactor_mul_eq_pi (m : ℕ) :
    2 ^ (2 * m + 1) / Real.gammaChoose ((2 * m + 1 : ℕ) : ℝ) (((2 * m + 1 : ℕ) : ℝ) / 2) *
      (2 ^ (2 * m + 1) / (((2 * m + 1 : ℕ) : ℝ) * ((2 * m).choose m : ℝ))) = Real.pi := by
  have h := odd_gammaChoose_half_eq (n := 2 * m + 1) ⟨m, rfl⟩
  rw [show 2 * m + 1 - 1 = 2 * m by omega, show (2 * m) / 2 = m by omega] at h
  rw [h]
  have hgc : Real.gammaChoose ((2 * m + 1 : ℕ) : ℝ) (((2 * m + 1 : ℕ) : ℝ) / 2) ≠ 0 :=
    gammaChoose_half_ne_zero (2 * m + 1)
  have h2 : (2 : ℝ) ^ (2 * m + 1) ≠ 0 := by positivity
  field_simp [hgc, h2]

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, f j = ∑ j ∈ Finset.range m, f (j + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih, Finset.sum_range_succ]

private lemma sum_Ico_add_sum_Icc (f : ℕ → ℝ) {a r m : ℕ} (har : a ≤ r) (hrm : r ≤ m) :
    (∑ j ∈ Finset.Ico a r, f j) + ∑ j ∈ Finset.Icc r m, f j = ∑ j ∈ Finset.Icc a m, f j := by
  have hdisj : Disjoint (Finset.Ico a r) (Finset.Icc r m) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [Finset.mem_Ico, Finset.mem_Icc] at hx1 hx2; omega
  have hunion : Finset.Ico a r ∪ Finset.Icc r m = Finset.Icc a m := by
    ext x; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [← Finset.sum_union hdisj, hunion]

private lemma tendsto_sum_Icc_inv_sq :
    Filter.Tendsto (fun m : ℕ ↦ ∑ j ∈ Finset.Icc 1 m, 1 / (j : ℝ) ^ 2)
      Filter.atTop (nhds (Real.pi ^ 2 / 6)) :=
  hasSum_inv_nat_sq_succ.tendsto_sum_nat.congr fun m ↦
    (sum_Icc_one_eq_sum_range (fun j ↦ 1 / (j : ℝ) ^ 2) m).symm

private lemma tendsto_sum_Icc_four_pow_div_centralBinom_sq :
    Filter.Tendsto
      (fun m : ℕ ↦ ∑ j ∈ Finset.Icc 1 m, 4 ^ j / (((2 * j).choose j : ℝ) * (j : ℝ) ^ 2))
      Filter.atTop (nhds (Real.pi ^ 2 / 2)) := by
  have h := (hasSum_arcsin_sq (x := 1) (by norm_num)).mul_left 2
  have hlim : 2 * Real.arcsin 1 ^ 2 = Real.pi ^ 2 / 2 := by rw [Real.arcsin_one]; ring
  rw [hlim] at h
  have h' : HasSum
      (fun k : ℕ ↦ 4 ^ (k + 1) / (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2))
      (Real.pi ^ 2 / 2) :=
    h.congr_fun fun k ↦ by rw [mul_one, pow_mul]; norm_num; ring
  exact h'.tendsto_sum_nat.congr fun m ↦
    (sum_Icc_one_eq_sum_range
      (fun j ↦ 4 ^ j / (((2 * j).choose j : ℝ) * (j : ℝ) ^ 2)) m).symm

private lemma tendsto_sum_Icc_four_pow_evenHarmonicSq_div_centralBinom_sq :
    Filter.Tendsto
      (fun m : ℕ ↦ ∑ r ∈ Finset.Icc 1 m,
        4 ^ r * evenHarmonicSq r / (((2 * r).choose r : ℝ) * (r : ℝ) ^ 2))
      Filter.atTop (nhds (Real.pi ^ 4 / 96)) := by
  have h := (hasSum_arcsin_fourth (x := 1) (by norm_num)).mul_left (1 / 6 : ℝ)
  have hlim : (1 / 6 : ℝ) * Real.arcsin 1 ^ 4 = Real.pi ^ 4 / 96 := by rw [Real.arcsin_one]; ring
  rw [hlim] at h
  have h' : HasSum
      (fun k : ℕ ↦ 4 ^ (k + 1) * evenHarmonicSq (k + 1) /
        (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2))
      (Real.pi ^ 4 / 96) :=
    h.congr_fun fun k ↦ by rw [one_pow, mul_one]; ring
  exact h'.tendsto_sum_nat.congr fun m ↦
    (sum_Icc_one_eq_sum_range
      (fun r ↦ 4 ^ r * evenHarmonicSq r / (((2 * r).choose r : ℝ) * (r : ℝ) ^ 2)) m).symm

private lemma tendsto_sum_Icc_centralBinom_div_odd_four_pow :
    Filter.Tendsto
      (fun m : ℕ ↦ ∑ j ∈ Finset.Icc 0 m, ((2 * j).choose j : ℝ) / ((2 * (j : ℝ) + 1) * 4 ^ j))
      Filter.atTop (nhds (Real.pi / 2)) := by
  have h := hasSum_arcsin (x := 1) (by norm_num)
  rw [Real.arcsin_one] at h
  have h' : HasSum (fun j : ℕ ↦ ((2 * j).choose j : ℝ) / ((2 * (j : ℝ) + 1) * 4 ^ j))
      (Real.pi / 2) :=
    h.congr_fun fun j ↦ by rw [one_pow, mul_one_div, div_div, mul_comm (4 ^ j)]
  exact (h'.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)).congr fun m ↦ by
    simp only [Function.comp_apply, Nat.range_succ_eq_Icc_zero]

private lemma tendsto_sum_Icc_centralBinom_oddHarmonicSq_div_odd_four_pow :
    Filter.Tendsto
      (fun m : ℕ ↦ ∑ r ∈ Finset.Icc 0 m,
        ((2 * r).choose r : ℝ) * oddHarmonicSq r / ((2 * (r : ℝ) + 1) * 4 ^ r))
      Filter.atTop (nhds (Real.pi ^ 3 / 48)) := by
  have h := (hasSum_arcsin_cube (x := 1) (by norm_num)).mul_left (1 / 6 : ℝ)
  have hlim : (1 / 6 : ℝ) * Real.arcsin 1 ^ 3 = Real.pi ^ 3 / 48 := by rw [Real.arcsin_one]; ring
  rw [hlim] at h
  have h' : HasSum
      (fun r : ℕ ↦ ((2 * r).choose r : ℝ) * oddHarmonicSq r / ((2 * (r : ℝ) + 1) * 4 ^ r))
      (Real.pi ^ 3 / 48) :=
    h.congr_fun fun r ↦ by rw [one_pow, mul_one]; ring
  exact (h'.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)).congr fun m ↦ by
    simp only [Function.comp_apply, Nat.range_succ_eq_Icc_zero]

/-! ### Limits involving powers of `π` -/

/-- As `n → ∞`, the scaled shifted central-binomial series
`(2 ^ (n + 1) / gammaChoose n (n / 2)) * ∑' k, (2k).choose k / (4^k * (2k + n + 1))`
converges to `π` (and in fact equals `π` for every `n : ℕ`). -/
theorem tendsto_scaled_tsum_centralBinom_eq_pi :
    Filter.Tendsto
      (fun n : ℕ ↦ 2 ^ (n + 1) / Real.gammaChoose (n : ℝ) ((n : ℝ) / 2) *
        ∑' k : ℕ, ((2 * k).choose k : ℝ) / (4 ^ k * (2 * (k : ℝ) + (n : ℝ) + 1)))
      Filter.atTop (nhds Real.pi) := by
  refine tendsto_const_nhds.congr fun n ↦ ?_
  rw [tsum_centralBinom_div_four_pow n]
  have hgc : Real.gammaChoose (n : ℝ) ((n : ℝ) / 2) ≠ 0 := gammaChoose_half_ne_zero n
  have h2 : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
  field_simp [hgc, h2]

/-- As `n → ∞`, the scaled shifted reciprocal central-binomial series
`(2 ^ (n + 1) / gammaChoose n (n / 2)) * ∑' k, 4^(k + 1) / ((2(k + 1)).choose (k + 1) * (k + 1) *
(2(k + 1) + n))` converges to `π ^ 2`. -/
theorem tendsto_scaled_tsum_four_pow_div_centralBinom_eq_pi_sq :
    Filter.Tendsto
      (fun n : ℕ ↦ 2 ^ (n + 1) / Real.gammaChoose (n : ℝ) ((n : ℝ) / 2) *
        ∑' k : ℕ, 4 ^ (k + 1) /
          (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
            (2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ))))
      Filter.atTop (nhds (Real.pi ^ 2)) := by
  refine tendsto_atTop_of_even_of_odd ?_ ?_
  · have hlim : (1 / 2 : ℝ) * (Real.pi ^ 2 + 2 * (Real.pi ^ 2 / 2)) = Real.pi ^ 2 := by ring
    rw [← hlim]
    refine ((tendsto_const_nhds.add
      (tendsto_sum_Icc_four_pow_div_centralBinom_sq.const_mul 2)).const_mul (1 / 2 : ℝ)).congr
      fun m ↦ ?_
    rw [tsum_four_pow_div_centralBinom_even (even_two_mul m), even_gammaChoose_half_eq m,
      show (2 * m) / 2 = m by omega, pow_add (2 : ℝ) (2 * m) 1, pow_add (2 : ℝ) (2 * m) 2]
    have hc : ((2 * m).choose m : ℝ) ≠ 0 := centralBinom_cast_ne_zero m
    have h2 : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
    field_simp [hc, h2]
  · have hlim : 2 * Real.pi * (Real.pi / 2) = Real.pi ^ 2 := by ring
    rw [← hlim]
    refine (tendsto_sum_Icc_centralBinom_div_odd_four_pow.const_mul (2 * Real.pi)).congr fun m ↦ ?_
    rw [tsum_four_pow_div_centralBinom_odd ⟨m, rfl⟩,
      show 2 * m + 1 - 1 = 2 * m by omega, show (2 * m) / 2 = m by omega,
      show 2 * m + 1 + 1 = (2 * m + 1) + 1 from rfl, pow_succ' (2 : ℝ) (2 * m + 1)]
    have hpre := odd_prefactor_mul_eq_pi m
    have hcomm : (((2 * m).choose m : ℝ) * ((2 * m + 1 : ℕ) : ℝ)) =
        ((2 * m + 1 : ℕ) : ℝ) * ((2 * m).choose m : ℝ) := mul_comm _ _
    rw [hcomm]
    linear_combination -2 *
      (∑ j ∈ Finset.Icc 0 m, ((2 * j).choose j : ℝ) / ((2 * (j : ℝ) + 1) * 4 ^ j)) * hpre

/-- As `n → ∞`, the scaled odd-harmonic central-binomial series
`2 * (2 ^ (n + 3) / gammaChoose n (n / 2)) * ∑' k, (2k).choose k * oddHarmonicSq k /
(4^k * (2k + n + 1))` converges to `π ^ 3`. -/
theorem tendsto_scaled_tsum_oddHarmonicSq_eq_pi_cube :
    Filter.Tendsto
      (fun n : ℕ ↦ 2 * (2 ^ (n + 3) / Real.gammaChoose (n : ℝ) ((n : ℝ) / 2)) *
        ∑' k : ℕ, ((2 * k).choose k : ℝ) * oddHarmonicSq k /
          (4 ^ k * (2 * (k : ℝ) + (n : ℝ) + 1)))
      Filter.atTop (nhds (Real.pi ^ 3)) := by
  have htsum_eq : ∀ n : ℕ,
      (∑' k : ℕ, ((2 * k).choose k : ℝ) * oddHarmonicSq k /
        (4 ^ k * (2 * (k : ℝ) + (n : ℝ) + 1))) =
      ∑' k : ℕ, ((2 * k).choose k : ℝ) * oddHarmonicSq k /
        (4 ^ k * (2 * (k : ℝ) + 1 + (n : ℝ))) :=
    fun n ↦ tsum_congr fun k ↦ by ring_nf
  refine tendsto_atTop_of_even_of_odd ?_ ?_
  · have hlim : 2 * (Real.pi ^ 3 / 6 + Real.pi * (Real.pi ^ 2 / 2 - Real.pi ^ 2 / 6)) =
        Real.pi ^ 3 := by ring
    rw [← hlim]
    refine ((tendsto_const_nhds.add
      ((tendsto_sum_Icc_four_pow_div_centralBinom_sq.sub tendsto_sum_Icc_inv_sq).const_mul
        Real.pi)).const_mul 2).congr fun m ↦ ?_
    rw [htsum_eq, tsum_centralBinom_oddHarmonicSq_at_one_even (even_two_mul m),
      even_gammaChoose_half_eq m, show (2 * m) / 2 = m by omega]
    have hsplit : (∑ j ∈ Finset.Icc 1 m,
        (4 ^ j / ((2 * j).choose j : ℝ) - 1) * (1 / (j : ℝ) ^ 2)) =
        (∑ j ∈ Finset.Icc 1 m, 4 ^ j / (((2 * j).choose j : ℝ) * (j : ℝ) ^ 2)) -
          ∑ j ∈ Finset.Icc 1 m, 1 / (j : ℝ) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit]
    have hc : ((2 * m).choose m : ℝ) ≠ 0 := centralBinom_cast_ne_zero m
    have h2 : (2 : ℝ) ^ (2 * m + 3) ≠ 0 := by positivity
    field_simp [hc, h2]
  · have hlim : 8 * Real.pi * (Real.pi / 2 * (Real.pi / 2) - Real.pi ^ 2 / 8) =
        Real.pi ^ 3 := by ring
    rw [← hlim]
    have hodd_sum : Filter.Tendsto
        (fun m : ℕ ↦ ∑ j ∈ Finset.Icc 0 m, 1 / (2 * (j : ℝ) + 1) ^ 2)
        Filter.atTop (nhds (Real.pi ^ 2 / 8)) :=
      (tendsto_oddHarmonicSq_atTop.comp (Filter.tendsto_add_atTop_nat 1)).congr fun m ↦ by
        simp only [Function.comp_apply, oddHarmonicSq_def, Nat.range_succ_eq_Icc_zero]
    refine (((tendsto_sum_Icc_centralBinom_div_odd_four_pow.const_mul (Real.pi / 2)).sub
      hodd_sum).const_mul (8 * Real.pi)).congr fun m ↦ ?_
    rw [htsum_eq, tsum_centralBinom_oddHarmonicSq_at_one_odd ⟨m, rfl⟩,
      show 2 * m + 1 - 1 = 2 * m by omega, show (2 * m) / 2 = m by omega]
    have hpre := odd_prefactor_mul_eq_pi m
    have hp1 : (2 : ℝ) ^ (2 * m + 1 + 3) = 8 * 2 ^ (2 * m + 1) := by
      rw [pow_add (2 : ℝ) (2 * m + 1) 3]; norm_num; ring
    have hp2 : (2 : ℝ) ^ (2 * m) = (1 / 2 : ℝ) * 2 ^ (2 * m + 1) := by
      rw [pow_succ' 2 (2 * m)]; ring
    rw [hp1, hp2, mul_div_assoc (1 / 2 : ℝ)]
    linear_combination -8 * (Real.pi / 2 *
        (∑ j ∈ Finset.Icc 0 m, ((2 * j).choose j : ℝ) / ((2 * (j : ℝ) + 1) * 4 ^ j)) -
      ∑ j ∈ Finset.Icc 0 m, 1 / (2 * (j : ℝ) + 1) ^ 2) * hpre

private lemma double_sum_even_split (m : ℕ) :
    (∑ r ∈ Finset.Icc 1 m, (∑ j ∈ Finset.Icc r m, 1 / (j : ℝ) ^ 2) *
      (4 ^ r / (((2 * r).choose r : ℝ) * (r : ℝ) ^ 2))) =
    (∑ j ∈ Finset.Icc 1 m, 1 / (j : ℝ) ^ 2) *
        (∑ r ∈ Finset.Icc 1 m, 4 ^ r / (((2 * r).choose r : ℝ) * (r : ℝ) ^ 2)) -
      4 * ∑ r ∈ Finset.Icc 1 m,
        4 ^ r * evenHarmonicSq r / (((2 * r).choose r : ℝ) * (r : ℝ) ^ 2) := by
  have hcongr : (∑ r ∈ Finset.Icc 1 m, (∑ j ∈ Finset.Icc r m, 1 / (j : ℝ) ^ 2) *
      (4 ^ r / (((2 * r).choose r : ℝ) * (r : ℝ) ^ 2))) =
      ∑ r ∈ Finset.Icc 1 m,
        ((∑ j ∈ Finset.Icc 1 m, 1 / (j : ℝ) ^ 2) *
            (4 ^ r / (((2 * r).choose r : ℝ) * (r : ℝ) ^ 2)) -
          4 * (4 ^ r * evenHarmonicSq r / (((2 * r).choose r : ℝ) * (r : ℝ) ^ 2))) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    obtain ⟨hr1, hrm⟩ := Finset.mem_Icc.mp hr
    have hpart := sum_Ico_add_sum_Icc (fun j ↦ 1 / (j : ℝ) ^ 2) hr1 hrm
    have hinner : (∑ j ∈ Finset.Icc r m, 1 / (j : ℝ) ^ 2) =
        (∑ j ∈ Finset.Icc 1 m, 1 / (j : ℝ) ^ 2) - 4 * evenHarmonicSq r := by
      linarith [evenHarmonicSq_eq_quarter_sum r, hpart]
    rw [hinner]; ring
  rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private lemma double_sum_odd_split (m : ℕ) :
    (∑ r ∈ Finset.Icc 0 m,
      (Real.pi ^ 2 / 8 - ∑ j ∈ Finset.Icc r m, 1 / (2 * (j : ℝ) + 1) ^ 2) *
        (((2 * r).choose r : ℝ) / ((2 * (r : ℝ) + 1) * 4 ^ r))) =
    (Real.pi ^ 2 / 8 - oddHarmonicSq (m + 1)) *
        (∑ r ∈ Finset.Icc 0 m, ((2 * r).choose r : ℝ) / ((2 * (r : ℝ) + 1) * 4 ^ r)) +
      ∑ r ∈ Finset.Icc 0 m,
        ((2 * r).choose r : ℝ) * oddHarmonicSq r / ((2 * (r : ℝ) + 1) * 4 ^ r) := by
  have hcongr : (∑ r ∈ Finset.Icc 0 m,
      (Real.pi ^ 2 / 8 - ∑ j ∈ Finset.Icc r m, 1 / (2 * (j : ℝ) + 1) ^ 2) *
        (((2 * r).choose r : ℝ) / ((2 * (r : ℝ) + 1) * 4 ^ r))) =
      ∑ r ∈ Finset.Icc 0 m,
        ((Real.pi ^ 2 / 8 - oddHarmonicSq (m + 1)) *
            (((2 * r).choose r : ℝ) / ((2 * (r : ℝ) + 1) * 4 ^ r)) +
          ((2 * r).choose r : ℝ) * oddHarmonicSq r / ((2 * (r : ℝ) + 1) * 4 ^ r)) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    obtain ⟨hr0, hrm⟩ := Finset.mem_Icc.mp hr
    have hpart := sum_Ico_add_sum_Icc (fun j ↦ 1 / (2 * (j : ℝ) + 1) ^ 2) hr0 hrm
    rw [Nat.Ico_zero_eq_range, ← Nat.range_succ_eq_Icc_zero m,
      ← oddHarmonicSq_def r, ← oddHarmonicSq_def (m + 1)] at hpart
    have hinner : (∑ j ∈ Finset.Icc r m, 1 / (2 * (j : ℝ) + 1) ^ 2) =
        oddHarmonicSq (m + 1) - oddHarmonicSq r := by linarith
    rw [hinner]; ring
  rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- As `n → ∞`, the scaled even-harmonic reciprocal central-binomial series
`6 * (2 ^ (n + 3) / gammaChoose n (n / 2)) * ∑' k, 4^(k + 1) * evenHarmonicSq (k + 1) /
((2(k + 1)).choose (k + 1) * (k + 1) * (2(k + 1) + n))` converges to `π ^ 4`. -/
theorem tendsto_scaled_tsum_evenHarmonicSq_eq_pi_fourth :
    Filter.Tendsto
      (fun n : ℕ ↦ 6 * (2 ^ (n + 3) / Real.gammaChoose (n : ℝ) ((n : ℝ) / 2)) *
        ∑' k : ℕ, 4 ^ (k + 1) * evenHarmonicSq (k + 1) /
          (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
            (2 * ((k + 1 : ℕ) : ℝ) + (n : ℝ))))
      Filter.atTop (nhds (Real.pi ^ 4)) := by
  refine tendsto_atTop_of_even_of_odd ?_ ?_
  · have hlim : 3 * (Real.pi ^ 4 / 12 + Real.pi ^ 2 * (Real.pi ^ 2 / 2 - Real.pi ^ 2 / 6) -
        2 * ((Real.pi ^ 2 / 6) * (Real.pi ^ 2 / 2) - 4 * (Real.pi ^ 4 / 96))) =
        Real.pi ^ 4 := by ring
    rw [← hlim]
    have h1 := tendsto_sum_Icc_four_pow_div_centralBinom_sq.sub tendsto_sum_Icc_inv_sq
    have h2 := (tendsto_sum_Icc_inv_sq.mul tendsto_sum_Icc_four_pow_div_centralBinom_sq).sub
      (tendsto_sum_Icc_four_pow_evenHarmonicSq_div_centralBinom_sq.const_mul 4)
    refine (((tendsto_const_nhds.add (h1.const_mul (Real.pi ^ 2))).sub
      (h2.const_mul 2)).const_mul 3).congr fun m ↦ ?_
    rw [tsum_four_pow_evenHarmonicSq_at_one_even (even_two_mul m),
      even_gammaChoose_half_eq m, show (2 * m) / 2 = m by omega, double_sum_even_split m]
    have hsplit : (∑ j ∈ Finset.Icc 1 m,
        (4 ^ j / ((2 * j).choose j : ℝ) - 1) * (1 / (j : ℝ) ^ 2)) =
        (∑ j ∈ Finset.Icc 1 m, 4 ^ j / (((2 * j).choose j : ℝ) * (j : ℝ) ^ 2)) -
          ∑ j ∈ Finset.Icc 1 m, 1 / (j : ℝ) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit, show 2 * m + 4 = (2 * m + 3) + 1 by omega, pow_succ (2 : ℝ) (2 * m + 3)]
    have hc : ((2 * m).choose m : ℝ) ≠ 0 := centralBinom_cast_ne_zero m
    have h2p : (2 : ℝ) ^ (2 * m + 3) ≠ 0 := by positivity
    field_simp [hc, h2p]
    ring
  · have hlim : 48 * Real.pi * ((Real.pi ^ 2 / 8 - Real.pi ^ 2 / 8) * (Real.pi / 2) +
        Real.pi ^ 3 / 48) = Real.pi ^ 4 := by ring
    rw [← hlim]
    have hG : Filter.Tendsto (fun m : ℕ ↦ oddHarmonicSq (m + 1))
        Filter.atTop (nhds (Real.pi ^ 2 / 8)) :=
      tendsto_oddHarmonicSq_atTop.comp (Filter.tendsto_add_atTop_nat 1)
    have hinner := (((tendsto_const_nhds (x := Real.pi ^ 2 / 8)).sub hG).mul
      tendsto_sum_Icc_centralBinom_div_odd_four_pow).add
      tendsto_sum_Icc_centralBinom_oddHarmonicSq_div_odd_four_pow
    refine (hinner.const_mul (48 * Real.pi)).congr fun m ↦ ?_
    rw [tsum_four_pow_evenHarmonicSq_at_one_odd ⟨m, rfl⟩,
      show 2 * m + 1 - 1 = 2 * m by omega, show (2 * m) / 2 = m by omega, double_sum_odd_split m]
    have hpre := odd_prefactor_mul_eq_pi m
    have hp1 : (2 : ℝ) ^ (2 * m + 1 + 3) = 8 * 2 ^ (2 * m + 1) := by
      rw [pow_add (2 : ℝ) (2 * m + 1) 3]; norm_num; ring
    rw [hp1]
    linear_combination -48 * ((Real.pi ^ 2 / 8 - oddHarmonicSq (m + 1)) *
        (∑ r ∈ Finset.Icc 0 m, ((2 * r).choose r : ℝ) / ((2 * (r : ℝ) + 1) * 4 ^ r)) +
      ∑ r ∈ Finset.Icc 0 m,
        ((2 * r).choose r : ℝ) * oddHarmonicSq r / ((2 * (r : ℝ) + 1) * 4 ^ r)) * hpre

/-! ### Explicit two-sided bounds on central binomial coefficients -/

/-- Lower comparison `4 ^ k / √(π * k) * (7 / 8) ≤ 4 ^ k / √(π * k) * (1 - 1 / (8 * k))` for every
`1 ≤ k`. -/
theorem four_pow_div_sqrt_pi_mul_seven_eighths_le {k : ℕ} (hk : 1 ≤ k) :
    4 ^ k / √(Real.pi * (k : ℝ)) * (7 / 8 : ℝ) ≤
      4 ^ k / √(Real.pi * (k : ℝ)) * (1 - 1 / (8 * (k : ℝ))) := by
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hinv : 1 / (8 * (k : ℝ)) ≤ (1 / 8 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private def lowerCentralBinomWallis (k : ℕ) : ℝ :=
  4 ^ (2 * k) * (1 - 1 / (8 * (k : ℝ))) ^ 2 / ((k : ℝ) * ((2 * k).choose k : ℝ) ^ 2)

private lemma lowerCentralBinomWallis_eq {k : ℕ} (hk : 1 ≤ k) :
    lowerCentralBinomWallis k =
      4 ^ (2 * k) * (8 * (k : ℝ) - 1) ^ 2 / (64 * (k : ℝ) ^ 3 * ((2 * k).choose k : ℝ) ^ 2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hc : ((2 * k).choose k : ℝ) ≠ 0 := centralBinom_cast_ne_zero k
  dsimp [lowerCentralBinomWallis]
  field_simp [hk_pos.ne', hc]
  ring

private lemma lowerCentralBinomWallis_lt_succ {k : ℕ} (hk : 1 ≤ k) :
    lowerCentralBinomWallis k < lowerCentralBinomWallis (k + 1) := by
  rw [lowerCentralBinomWallis_eq hk, lowerCentralBinomWallis_eq (by omega : 1 ≤ k + 1)]
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hc_pos : (0 : ℝ) < ((2 * k).choose k : ℝ) :=
    Nat.cast_pos.mpr (Nat.centralBinom_eq_two_mul_choose k ▸ Nat.centralBinom_pos k)
  have hstep_nat := congr_arg (Nat.cast : ℕ → ℝ) (Nat.succ_mul_centralBinom_succ k)
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at hstep_nat
  push_cast at hstep_nat ⊢
  have hden2 : 64 * ((k : ℝ) + 1) ^ 3 * ((2 * (k + 1)).choose (k + 1) : ℝ) ^ 2 =
      256 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) ^ 2 * ((2 * k).choose k : ℝ) ^ 2 := by
    have hsq : (((k : ℝ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℝ)) ^ 2 =
        (2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ)) ^ 2 := by rw [hstep_nat]
    linear_combination 64 * ((k : ℝ) + 1) * hsq
  have h4pow : (4 : ℝ) ^ (2 * (k + 1)) = 16 * 4 ^ (2 * k) := by
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; norm_num; ring
  rw [h4pow, hden2, show 8 * ((k : ℝ) + 1) - 1 = 8 * (k : ℝ) + 7 by ring]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hpoly : (8 * (k : ℝ) + 7) ^ 2 * (4 * (k : ℝ) ^ 3) -
      (8 * (k : ℝ) - 1) ^ 2 * (((k : ℝ) + 1) * (2 * (k : ℝ) + 1) ^ 2) =
      8 * (k : ℝ) ^ 2 + 11 * (k : ℝ) - 1 := by ring
  have hpos_poly : 0 < (8 * (k : ℝ) + 7) ^ 2 * (4 * (k : ℝ) ^ 3) -
      (8 * (k : ℝ) - 1) ^ 2 * (((k : ℝ) + 1) * (2 * (k : ℝ) + 1) ^ 2) := by
    rw [hpoly]; nlinarith
  have hfactor : 16 * 4 ^ (2 * k) * (8 * (k : ℝ) + 7) ^ 2 *
        (64 * (k : ℝ) ^ 3 * ((2 * k).choose k : ℝ) ^ 2) -
      4 ^ (2 * k) * (8 * (k : ℝ) - 1) ^ 2 *
        (256 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) ^ 2 * ((2 * k).choose k : ℝ) ^ 2) =
      256 * 4 ^ (2 * k) * ((2 * k).choose k : ℝ) ^ 2 *
        ((8 * (k : ℝ) + 7) ^ 2 * (4 * (k : ℝ) ^ 3) -
          (8 * (k : ℝ) - 1) ^ 2 * (((k : ℝ) + 1) * (2 * (k : ℝ) + 1) ^ 2)) := by ring
  have hpos_coef : (0 : ℝ) < 256 * 4 ^ (2 * k) * ((2 * k).choose k : ℝ) ^ 2 := by positivity
  nlinarith [mul_pos hpos_coef hpos_poly]

private lemma tendsto_lowerCentralBinomWallis :
    Filter.Tendsto lowerCentralBinomWallis Filter.atTop (nhds Real.pi) := by
  have hinv2 : Filter.Tendsto (fun k : ℕ ↦ 1 / (2 * (k : ℝ))) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hinv8 : Filter.Tendsto (fun k : ℕ ↦ 1 / (8 * (k : ℝ))) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 8))
  have h1 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / (2 * (k : ℝ))) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv2
  have h2 : Filter.Tendsto (fun k : ℕ ↦ (1 - 1 / (8 * (k : ℝ))) ^ 2) Filter.atTop (nhds 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv8).pow 2
  have hmain := ((Real.Wallis.tendsto_W_nhds_pi_div_two.const_mul 2).mul h1).mul h2
  have hlim : 2 * (Real.pi / 2) * 1 * 1 = Real.pi := by ring
  rw [hlim] at hmain
  refine hmain.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hc : ((2 * k).choose k : ℝ) ≠ 0 := centralBinom_cast_ne_zero k
  have h2k1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  rw [Nat.wallis_W_eq_four_pow_div_centralBinom_sq, Nat.centralBinom_eq_two_mul_choose]
  dsimp [lowerCentralBinomWallis]
  field_simp [hk_pos.ne', hc, h2k1]

/-- Strict lower bound `4 ^ k / √(π * k) * (1 - 1 / (8 * k)) < (2 * k).choose k` for every
`1 ≤ k`. -/
theorem four_pow_div_sqrt_pi_mul_one_sub_lt_centralBinom {k : ℕ} (hk : 1 ≤ k) :
    4 ^ k / √(Real.pi * (k : ℝ)) * (1 - 1 / (8 * (k : ℝ))) < ((2 * k).choose k : ℝ) := by
  let f : ℕ → ℝ := fun m ↦ lowerCentralBinomWallis (m + 1)
  have hf_mono : StrictMono f :=
    strictMono_nat_of_lt_succ fun m ↦ lowerCentralBinomWallis_lt_succ (Nat.succ_pos m)
  have hf_tendsto : Filter.Tendsto f Filter.atTop (nhds Real.pi) :=
    tendsto_lowerCentralBinomWallis.comp (Filter.tendsto_add_atTop_nat 1)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hle : f (m + 1) ≤ Real.pi :=
    ge_of_tendsto hf_tendsto (Filter.eventually_atTop.mpr ⟨m + 1, fun j hj ↦ hf_mono.monotone hj⟩)
  have hlt_pi : lowerCentralBinomWallis (m + 1) < Real.pi :=
    (hf_mono (Nat.lt_succ_self m)).trans_le hle
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpim_pos : (0 : ℝ) < Real.pi * ((m + 1 : ℕ) : ℝ) := mul_pos hpi_pos hm_pos
  have hc_pos : (0 : ℝ) < ((2 * (m + 1)).choose (m + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.centralBinom_eq_two_mul_choose (m + 1) ▸ Nat.centralBinom_pos (m + 1))
  have hden_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) * ((2 * (m + 1)).choose (m + 1) : ℝ) ^ 2 := by
    positivity
  have hmul : 4 ^ (2 * (m + 1)) * (1 - 1 / (8 * ((m + 1 : ℕ) : ℝ))) ^ 2 <
      Real.pi * ((m + 1 : ℕ) : ℝ) * ((2 * (m + 1)).choose (m + 1) : ℝ) ^ 2 := by
    have h1 := (div_lt_iff₀ hden_pos).mp hlt_pi
    linarith
  have hsq : (4 ^ (m + 1) / √(Real.pi * ((m + 1 : ℕ) : ℝ)) *
      (1 - 1 / (8 * ((m + 1 : ℕ) : ℝ)))) ^ 2 < ((2 * (m + 1)).choose (m + 1) : ℝ) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt hpim_pos.le, div_mul_eq_mul_div, div_lt_iff₀ hpim_pos,
      show ((4 : ℝ) ^ (m + 1)) ^ 2 = 4 ^ (2 * (m + 1)) by rw [mul_comm, pow_mul]]
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 hc_pos.le hsq

/-- Strict upper bound `(2 * k).choose k < 4 ^ k / √(π * k)` for every `1 ≤ k`. -/
theorem centralBinom_lt_four_pow_div_sqrt_pi {k : ℕ} (hk : 1 ≤ k) :
    ((2 * k).choose k : ℝ) < 4 ^ k / √(Real.pi * (k : ℝ)) :=
  Nat.two_mul_choose_lt_four_pow_div_sqrt_pi_mul hk

/-! ### Uniform and pointwise limit expressions on `(-1, 1)` -/

private lemma exists_abs_bound_on_compact_sub_Ioo {K : Set ℝ}
    (hKsub : K ⊆ Set.Ioo (-1 : ℝ) 1) (hK : IsCompact K) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ x ∈ K, |x| ≤ r := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, le_rfl, zero_lt_one, fun _ hx ↦ hx.elim⟩
  · obtain ⟨x₀, hx₀, hx₀_max⟩ := hK.exists_isMaxOn hKne continuous_abs.continuousOn
    exact ⟨|x₀|, abs_nonneg x₀, abs_lt.mpr (hKsub hx₀), fun x hx ↦ hx₀_max hx⟩

private lemma tendstoUniformlyOn_of_le_tendsto_zero {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {K : Set ℝ}
    {B : ℕ → ℝ} (hB : Filter.Tendsto B Filter.atTop (nhds 0))
    (hbound : ∀ n : ℕ, ∀ x ∈ K, |f x - F n x| ≤ B n) :
    TendstoUniformlyOn F f Filter.atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_order.mp hB).2 ε hε] with n hn x hx
  rw [Real.dist_eq]
  exact (hbound n x hx).trans_lt hn

private lemma summable_linear_mul_pow_even {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ ↦ (2 * (k : ℝ) + 1) * r ^ (2 * k)) := by
  have hr2_lt : ‖r ^ 2‖ < 1 := by
    rw [Real.norm_of_nonneg (sq_nonneg r)]
    exact pow_lt_one₀ hr0 hr1 (by norm_num)
  have h1 : Summable (fun k : ℕ ↦ (k : ℝ) * (r ^ 2) ^ k) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hr2_lt
  have h0 : Summable (fun k : ℕ ↦ (r ^ 2) ^ k) :=
    summable_geometric_of_lt_one (sq_nonneg r) (pow_lt_one₀ hr0 hr1 (by norm_num))
  exact ((h1.mul_left 2).add h0).congr fun k ↦ by rw [pow_mul]; ring

private lemma tendsto_inv_two_mul_add_one_mul_const (C : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ 1 / (2 * (n : ℝ) + 1) * C) Filter.atTop (nhds 0) := by
  have h0 : Filter.Tendsto (fun n : ℕ ↦ 1 / (2 * (n : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds)
  simpa using h0.mul_const C

/-- As `n → ∞`, `(2n + 1) ∑' k, ((2k).choose k / (2k + 2n + 1)) * (x / 2)^{2k}` converges to
`1 / √(1 - x ^ 2)` uniformly on every compact subset `K ⊆ (-1, 1)`. -/
theorem tendstoUniformlyOn_odd_mul_tsum_centralBinom_half_pow {K : Set ℝ}
    (hKsub : K ⊆ Set.Ioo (-1 : ℝ) 1) (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun (n : ℕ) (x : ℝ) ↦ (2 * (n : ℝ) + 1) *
        ∑' k : ℕ, ((2 * k).choose k : ℝ) / (2 * (k : ℝ) + 2 * (n : ℝ) + 1) *
          (x / 2) ^ (2 * k))
      (fun x : ℝ ↦ 1 / √(1 - x ^ 2)) Filter.atTop K := by
  obtain ⟨r, hr0, hr1, hrK⟩ := exists_abs_bound_on_compact_sub_Ioo hKsub hK
  have hmaj_sum : Summable (fun k : ℕ ↦ 2 * (k : ℝ) * r ^ (2 * k)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
      (summable_linear_mul_pow_even hr0 hr1)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine tendstoUniformlyOn_of_le_tendsto_zero
    (tendsto_inv_two_mul_add_one_mul_const (∑' k : ℕ, 2 * (k : ℝ) * r ^ (2 * k)))
    fun n x hxK ↦ ?_
  have hx_le_r : |x| ≤ r := hrK x hxK
  have hx_lt_one : |x| < 1 := hx_le_r.trans_lt hr1
  have hfull := hasSum_centralBinom_mul_half_pow hx_lt_one
  let a : ℕ → ℝ := fun k ↦ ((2 * k).choose k : ℝ) * (x / 2) ^ (2 * k)
  have ha_nonneg : ∀ k : ℕ, 0 ≤ a k := fun k ↦ by
    dsimp [a]; rw [pow_mul]; positivity
  have ha_le : ∀ k : ℕ, a k ≤ r ^ (2 * k) := fun k ↦ by
    have hcb : ((2 * k).choose k : ℝ) ≤ 4 ^ k := by
      exact_mod_cast Nat.centralBinom_le_four_pow k
    have hpow : (x / 2) ^ (2 * k) = |x| ^ (2 * k) / 4 ^ k := by
      rw [div_pow, pow_mul x 2 k, ← sq_abs x, ← pow_mul |x| 2 k, pow_mul 2 2 k]; norm_num
    calc a k = (((2 * k).choose k : ℝ) / 4 ^ k) * |x| ^ (2 * k) := by
          dsimp [a]; rw [hpow]; ring
      _ ≤ 1 * r ^ (2 * k) :=
          mul_le_mul ((div_le_one (by positivity)).mpr hcb)
            (pow_le_pow_left₀ (abs_nonneg x) hx_le_r (2 * k)) (by positivity) zero_le_one
      _ = r ^ (2 * k) := one_mul _
  let b : ℕ → ℝ := fun k ↦
    ((2 * k).choose k : ℝ) / (2 * (k : ℝ) + 2 * (n : ℝ) + 1) * (x / 2) ^ (2 * k)
  have hb_sum : Summable b := by
    refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hfull.summable
    · dsimp [b]; rw [pow_mul]; positivity
    · have hden : (1 : ℝ) ≤ 2 * (k : ℝ) + 2 * (n : ℝ) + 1 := by
        have := Nat.cast_nonneg (α := ℝ) k; have := Nat.cast_nonneg (α := ℝ) n; linarith
      calc b k = a k / (2 * (k : ℝ) + 2 * (n : ℝ) + 1) := by dsimp [a, b]; ring
        _ ≤ a k / 1 := div_le_div_of_nonneg_left (ha_nonneg k) zero_lt_one hden
        _ = a k := div_one _
  have hdiff_eq : 1 / √(1 - x ^ 2) - (2 * (n : ℝ) + 1) * ∑' k : ℕ, b k =
      ∑' k : ℕ, (2 * (k : ℝ) / (2 * (k : ℝ) + 2 * (n : ℝ) + 1)) * a k := by
    rw [← hfull.tsum_eq, ← tsum_mul_left, ← hfull.summable.tsum_sub (hb_sum.mul_left _)]
    refine tsum_congr fun k ↦ ?_
    have hden : (2 * (k : ℝ) + 2 * (n : ℝ) + 1) ≠ 0 := by positivity
    dsimp [a, b]; field_simp [hden]; ring
  have hterm_nonneg : ∀ k : ℕ, 0 ≤ (2 * (k : ℝ) / (2 * (k : ℝ) + 2 * (n : ℝ) + 1)) * a k :=
    fun k ↦ mul_nonneg (by positivity) (ha_nonneg k)
  have hterm_le : ∀ k : ℕ,
      (2 * (k : ℝ) / (2 * (k : ℝ) + 2 * (n : ℝ) + 1)) * a k ≤
        (1 / (2 * (n : ℝ) + 1)) * (2 * (k : ℝ) * r ^ (2 * k)) := fun k ↦ by
    have hcoef : 2 * (k : ℝ) / (2 * (k : ℝ) + 2 * (n : ℝ) + 1) ≤
        2 * (k : ℝ) / (2 * (n : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by have := Nat.cast_nonneg (α := ℝ) k; linarith)
    calc (2 * (k : ℝ) / (2 * (k : ℝ) + 2 * (n : ℝ) + 1)) * a k
        ≤ (2 * (k : ℝ) / (2 * (n : ℝ) + 1)) * r ^ (2 * k) :=
          mul_le_mul hcoef (ha_le k) (ha_nonneg k) (by positivity)
      _ = (1 / (2 * (n : ℝ) + 1)) * (2 * (k : ℝ) * r ^ (2 * k)) := by ring
  have hdiff_sum : Summable (fun k : ℕ ↦ (2 * (k : ℝ) / (2 * (k : ℝ) + 2 * (n : ℝ) + 1)) * a k) :=
    Summable.of_nonneg_of_le hterm_nonneg hterm_le (hmaj_sum.mul_left _)
  rw [hdiff_eq, abs_of_nonneg (tsum_nonneg hterm_nonneg), ← tsum_mul_left]
  exact hdiff_sum.tsum_le_tsum hterm_le (hmaj_sum.mul_left _)

/-- Locally uniform convergence on `(-1, 1)` of
`(2n + 1) ∑' k, ((2k).choose k / (2k + 2n + 1)) * (x / 2)^{2k}` to `1 / √(1 - x ^ 2)` as
`n → ∞`. -/
theorem tendstoLocallyUniformlyOn_odd_mul_tsum_centralBinom_half_pow :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (x : ℝ) ↦ (2 * (n : ℝ) + 1) *
        ∑' k : ℕ, ((2 * k).choose k : ℝ) / (2 * (k : ℝ) + 2 * (n : ℝ) + 1) *
          (x / 2) ^ (2 * k))
      (fun x : ℝ ↦ 1 / √(1 - x ^ 2)) Filter.atTop (Set.Ioo (-1 : ℝ) 1) :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_Ioo).mpr fun _ hKsub hK ↦
    tendstoUniformlyOn_odd_mul_tsum_centralBinom_half_pow hKsub hK

/-- Pointwise convergence `(2n + 1) ∑' k, ((2k).choose k / (2k + 2n + 1)) * (x / 2)^{2k} →
1 / √(1 - x ^ 2)` as `n → ∞` for every `x` with `|x| < 1`. -/
theorem tendsto_odd_mul_tsum_centralBinom_half_pow {x : ℝ} (hx : |x| < 1) :
    Filter.Tendsto
      (fun n : ℕ ↦ (2 * (n : ℝ) + 1) *
        ∑' k : ℕ, ((2 * k).choose k : ℝ) / (2 * (k : ℝ) + 2 * (n : ℝ) + 1) *
          (x / 2) ^ (2 * k))
      Filter.atTop (nhds (1 / √(1 - x ^ 2))) :=
  tendstoLocallyUniformlyOn_odd_mul_tsum_centralBinom_half_pow.tendsto_at (abs_lt.mp hx)

private lemma two_pow_odd_div_centralBinom_succ_le_one (k : ℕ) :
    (2 : ℝ) ^ (2 * k + 1) / (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) ≤ 1 := by
  have hnat := Nat.four_pow_le_two_mul_self_mul_centralBinom (k + 1) (Nat.succ_pos k)
  rw [Nat.centralBinom_eq_two_mul_choose] at hnat
  have h2pow : 2 * 2 ^ (2 * k + 1) = 4 ^ (k + 1) := by
    rw [← pow_succ', show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]; norm_num
  have hle_nat : 2 ^ (2 * k + 1) ≤ (2 * (k + 1)).choose (k + 1) * (k + 1) := by
    nlinarith
  have hc_pos : (0 : ℝ) < ((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) :=
    mul_pos (Nat.cast_pos.mpr
      (Nat.centralBinom_eq_two_mul_choose (k + 1) ▸ Nat.centralBinom_pos (k + 1))) (by positivity)
  rw [div_le_one hc_pos]
  exact_mod_cast hle_nat

/-- As `n → ∞`, `(2n + 1) ∑' k, (2x)^{2(k + 1) - 1} / ((2(k + 1)).choose (k + 1) * (k + 1) *
(2(k + 1) + 2n))` converges to `Real.arcsin x / √(1 - x ^ 2)` uniformly on every compact subset
`K ⊆ (-1, 1)`. -/
theorem tendstoUniformlyOn_odd_mul_tsum_two_mul_pow_div_centralBinom {K : Set ℝ}
    (hKsub : K ⊆ Set.Ioo (-1 : ℝ) 1) (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun (n : ℕ) (x : ℝ) ↦ (2 * (n : ℝ) + 1) *
        ∑' k : ℕ, (2 * x) ^ (2 * (k + 1) - 1) /
          (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
            (2 * ((k + 1 : ℕ) : ℝ) + 2 * (n : ℝ))))
      (fun x : ℝ ↦ Real.arcsin x / √(1 - x ^ 2)) Filter.atTop K := by
  obtain ⟨r, hr0, hr1, hrK⟩ := exists_abs_bound_on_compact_sub_Ioo hKsub hK
  have hmaj_sum : Summable (fun k : ℕ ↦ (2 * (k : ℝ) + 1) * r ^ (2 * k + 1)) :=
    ((summable_linear_mul_pow_even hr0 hr1).mul_left r).congr fun k ↦ by rw [pow_succ]; ring
  refine tendstoUniformlyOn_of_le_tendsto_zero
    (tendsto_inv_two_mul_add_one_mul_const (∑' k : ℕ, (2 * (k : ℝ) + 1) * r ^ (2 * k + 1)))
    fun n x hxK ↦ ?_
  have hx_le_r : |x| ≤ r := hrK x hxK
  have hx_lt_one : |x| < 1 := hx_le_r.trans_lt hr1
  have hfull := hasSum_arcsin_div_sqrt hx_lt_one
  let a : ℕ → ℝ := fun k ↦
    (2 * x) ^ (2 * (k + 1) - 1) / (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ))
  have ha_norm : ∀ k : ℕ, ‖a k‖ ≤ r ^ (2 * k + 1) := fun k ↦ by
    have hexp : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have hc_pos : (0 : ℝ) < ((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) :=
      mul_pos (Nat.cast_pos.mpr
        (Nat.centralBinom_eq_two_mul_choose (k + 1) ▸ Nat.centralBinom_pos (k + 1)))
        (by positivity)
    rw [Real.norm_eq_abs]
    dsimp only [a]
    rw [hexp, abs_div, abs_pow, abs_mul, abs_of_pos zero_lt_two, mul_pow,
      abs_of_pos hc_pos, ← div_mul_eq_mul_div]
    calc ((2 : ℝ) ^ (2 * k + 1) / (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ))) *
          |x| ^ (2 * k + 1)
        ≤ 1 * r ^ (2 * k + 1) :=
          mul_le_mul (two_pow_odd_div_centralBinom_succ_le_one k)
            (pow_le_pow_left₀ (abs_nonneg x) hx_le_r (2 * k + 1)) (by positivity) zero_le_one
      _ = r ^ (2 * k + 1) := one_mul _
  let b : ℕ → ℝ := fun k ↦
    (2 * x) ^ (2 * (k + 1) - 1) /
      (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
        (2 * ((k + 1 : ℕ) : ℝ) + 2 * (n : ℝ)))
  have hr_odd_sum : Summable (fun k : ℕ ↦ r ^ (2 * k + 1)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hmaj_sum
    exact le_mul_of_one_le_left (by positivity)
      (by have := Nat.cast_nonneg (α := ℝ) k; linarith)
  have hb_sum : Summable b := by
    refine Summable.of_norm_bounded hr_odd_sum fun k ↦ ?_
    have hden : (1 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) + 2 * (n : ℝ) := by
      have := Nat.cast_nonneg (α := ℝ) k; have := Nat.cast_nonneg (α := ℝ) n; push_cast; linarith
    have hrew : b k = a k / (2 * ((k + 1 : ℕ) : ℝ) + 2 * (n : ℝ)) := by
      dsimp only [a, b]; rw [div_div]
    rw [hrew, norm_div,
      Real.norm_of_nonneg (show 0 ≤ 2 * ((k + 1 : ℕ) : ℝ) + 2 * (n : ℝ) by positivity)]
    exact (div_le_self (norm_nonneg _) hden).trans (ha_norm k)
  have hdiff_eq : Real.arcsin x / √(1 - x ^ 2) - (2 * (n : ℝ) + 1) * ∑' k : ℕ, b k =
      ∑' k : ℕ, ((2 * (k : ℝ) + 1) / (2 * ((k + 1 : ℕ) : ℝ) + 2 * (n : ℝ))) * a k := by
    have hfull' : HasSum a (Real.arcsin x / √(1 - x ^ 2)) := hfull
    rw [← hfull'.tsum_eq, ← tsum_mul_left, ← hfull'.summable.tsum_sub (hb_sum.mul_left _)]
    refine tsum_congr fun k ↦ ?_
    have hrew : b k = a k / (2 * ((k + 1 : ℕ) : ℝ) + 2 * (n : ℝ)) := by
      dsimp only [a, b]; rw [div_div]
    have hcast : 2 * ((k + 1 : ℕ) : ℝ) + 2 * (n : ℝ) =
        (2 * (n : ℝ) + 1) + (2 * (k : ℝ) + 1) := by push_cast; ring
    have hden : ((2 * (n : ℝ) + 1) + (2 * (k : ℝ) + 1)) ≠ 0 := by positivity
    rw [hrew, hcast]
    have hfrac : (2 * (n : ℝ) + 1) * (a k / ((2 * (n : ℝ) + 1) + (2 * (k : ℝ) + 1))) =
        ((2 * (n : ℝ) + 1) / ((2 * (n : ℝ) + 1) + (2 * (k : ℝ) + 1))) * a k := by ring
    rw [hfrac, ← one_sub_mul]
    congr 1
    field_simp [hden]
    ring
  have hterm_norm : ∀ k : ℕ,
      ‖((2 * (k : ℝ) + 1) / (2 * ((k + 1 : ℕ) : ℝ) + 2 * (n : ℝ))) * a k‖ ≤
        (1 / (2 * (n : ℝ) + 1)) * ((2 * (k : ℝ) + 1) * r ^ (2 * k + 1)) := fun k ↦ by
    have hcoef_nonneg : 0 ≤ (2 * (k : ℝ) + 1) / (2 * ((k + 1 : ℕ) : ℝ) + 2 * (n : ℝ)) := by
      positivity
    have hcoef_le : (2 * (k : ℝ) + 1) / (2 * ((k + 1 : ℕ) : ℝ) + 2 * (n : ℝ)) ≤
        (2 * (k : ℝ) + 1) / (2 * (n : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by have := Nat.cast_nonneg (α := ℝ) k; push_cast; linarith)
    rw [norm_mul, Real.norm_of_nonneg hcoef_nonneg]
    calc ((2 * (k : ℝ) + 1) / (2 * ((k + 1 : ℕ) : ℝ) + 2 * (n : ℝ))) * ‖a k‖
        ≤ ((2 * (k : ℝ) + 1) / (2 * (n : ℝ) + 1)) * r ^ (2 * k + 1) :=
          mul_le_mul hcoef_le (ha_norm k) (norm_nonneg _) (by positivity)
      _ = (1 / (2 * (n : ℝ) + 1)) * ((2 * (k : ℝ) + 1) * r ^ (2 * k + 1)) := by ring
  have hdiff_norm_sum : Summable
      (fun k : ℕ ↦ ‖((2 * (k : ℝ) + 1) / (2 * ((k + 1 : ℕ) : ℝ) + 2 * (n : ℝ))) * a k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_norm (hmaj_sum.mul_left _)
  rw [hdiff_eq, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hdiff_norm_sum).trans
    ((hdiff_norm_sum.tsum_le_tsum hterm_norm (hmaj_sum.mul_left _)).trans_eq tsum_mul_left)

/-- Locally uniform convergence on `(-1, 1)` of `(2n + 1) ∑' k, (2x)^{2(k + 1) - 1} /
((2(k + 1)).choose (k + 1) * (k + 1) * (2(k + 1) + 2n))` to `Real.arcsin x / √(1 - x ^ 2)` as
`n → ∞`. -/
theorem tendstoLocallyUniformlyOn_odd_mul_tsum_two_mul_pow_div_centralBinom :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (x : ℝ) ↦ (2 * (n : ℝ) + 1) *
        ∑' k : ℕ, (2 * x) ^ (2 * (k + 1) - 1) /
          (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
            (2 * ((k + 1 : ℕ) : ℝ) + 2 * (n : ℝ))))
      (fun x : ℝ ↦ Real.arcsin x / √(1 - x ^ 2)) Filter.atTop (Set.Ioo (-1 : ℝ) 1) :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_Ioo).mpr fun _ hKsub hK ↦
    tendstoUniformlyOn_odd_mul_tsum_two_mul_pow_div_centralBinom hKsub hK

/-- Pointwise convergence `(2n + 1) ∑' k, (2x)^{2(k + 1) - 1} / ((2(k + 1)).choose (k + 1) *
(k + 1) * (2(k + 1) + 2n)) → Real.arcsin x / √(1 - x ^ 2)` as `n → ∞` for every `x` with
`|x| < 1`. -/
theorem tendsto_odd_mul_tsum_two_mul_pow_div_centralBinom {x : ℝ} (hx : |x| < 1) :
    Filter.Tendsto
      (fun n : ℕ ↦ (2 * (n : ℝ) + 1) *
        ∑' k : ℕ, (2 * x) ^ (2 * (k + 1) - 1) /
          (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
            (2 * ((k + 1 : ℕ) : ℝ) + 2 * (n : ℝ))))
      Filter.atTop (nhds (Real.arcsin x / √(1 - x ^ 2))) :=
  tendstoLocallyUniformlyOn_odd_mul_tsum_two_mul_pow_div_centralBinom.tendsto_at (abs_lt.mp hx)

end

end Papers.arxiv_2511_18032
