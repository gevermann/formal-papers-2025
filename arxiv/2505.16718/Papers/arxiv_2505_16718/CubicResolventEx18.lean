module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Barry, "$d$-orthogonal polynomials,
   Fuss-Catalan matrices and lattice paths", arXiv:2505.16718, https://arxiv.org/abs/2505.16718.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_16718.FurtherDirections

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Analytic Convergence and Trigonometric Generating Functions for Example 21

This module proves that for all real `x` with `|x| ≤ 1 / 8`, the formal power series
`(ex18NewRiordan ℝ).g` and `(ex18NewRiordan ℝ).f` of Example 21 in Section 9 of Paul Barry,
*$d$-orthogonal polynomials, Fuss-Catalan matrices and lattice paths* (`arXiv:2505.16718v1`) are
absolutely summable, and that for every `x ∈ (0, 1 / 8)` their convergent real sums equal the
closed-form Viète trigonometric functions `ex18RealG x` and `ex18RealF x` under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2505_16718.summable_ex18NewRiordan_g`,
  `Papers.arxiv_2505_16718.summable_ex18NewRiordan_f`: absolute summability of the generating
  series `(ex18NewRiordan ℝ).g` and `(ex18NewRiordan ℝ).f` on `|x| ≤ 1 / 8`.
- `Papers.arxiv_2505_16718.tsum_ex18NewRiordan_f_eq`,
  `Papers.arxiv_2505_16718.tsum_ex18NewRiordan_g_eq`: exact identity between the convergent real
  generating series `∑' n, coeff n ((ex18NewRiordan ℝ).f) * x ^ n` and `ex18RealF x` (respectively
  `.g` and `ex18RealG x`) for all `x ∈ Set.Ioo 0 (1 / 8)`.

## Source correspondence

- Section 9, Example 21 (lines 1293–1296): `summable_ex18NewRiordan_g`,
  `summable_ex18NewRiordan_f`, `tsum_ex18NewRiordan_f_eq`, `tsum_ex18NewRiordan_g_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_16718

open scoped PowerSeries

private theorem ex18_sum_range_cauchy_le_mul {u v : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hv : ∀ j, 0 ≤ v j) (N : ℕ) :
    ∑ n ∈ Finset.range N, (∑ k ∈ Finset.range (n + 1), u k * v (n - k)) ≤
      (∑ i ∈ Finset.range N, u i) * (∑ j ∈ Finset.range N, v j) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  let S := (Finset.range N).sigma (fun n ↦ Finset.range (n + 1))
  let f : (n : ℕ) × ℕ → ℕ × ℕ := fun p ↦ (p.2, p.1 - p.2)
  have hsigma :
      ∑ n ∈ Finset.range N, (∑ k ∈ Finset.range (n + 1), u k * v (n - k)) =
        ∑ p ∈ S, u (f p).1 * v (f p).2 := by
    rw [Finset.sum_sigma']
  have hinj : Set.InjOn f (S : Set ((n : ℕ) × ℕ)) := by
    intro a ha b hb hab
    rcases Finset.mem_sigma.mp ha with ⟨_, ha2⟩
    rcases Finset.mem_sigma.mp hb with ⟨_, hb2⟩
    have hak : a.2 ≤ a.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha2)
    have hbk : b.2 ≤ b.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb2)
    have h1 : a.2 = b.2 := congrArg Prod.fst hab
    have h2 : a.1 - a.2 = b.1 - b.2 := congrArg Prod.snd hab
    have ha1 : a.1 = b.1 := by omega
    exact Sigma.ext ha1 (heq_of_eq h1)
  have him : S.image f ⊆ Finset.range N ×ˢ Finset.range N := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
    have hn : p.1 < N := Finset.mem_range.mp hp1
    have hk : p.2 < p.1 + 1 := Finset.mem_range.mp hp2
    dsimp [f]
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  rw [hsigma, ← Finset.sum_image (f := fun q : ℕ × ℕ ↦ u q.1 * v q.2) hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg him (fun q _ _ ↦ mul_nonneg (hu q.1) (hv q.2))

private theorem ex18NewRiordan_g_eq_poly :
    let G : ℝ⟦X⟧ := (ex18NewRiordan ℝ).g
    let U : ℝ⟦X⟧ := PowerSeries.X * G
    G = 1 + 2 * U + 2 * U ^ 2 + U ^ 3 := by
  intro G U
  have hcub := (ex18NewRiordan_cubic_equations ℝ).2.1
  change (1 + PowerSeries.X * G) * (1 + PowerSeries.X * G + PowerSeries.X ^ 2 * G ^ 2) = G at hcub
  dsimp [U]
  linear_combination -hcub

private theorem coeff_ex18NewRiordan_g_zero :
    PowerSeries.coeff 0 (ex18NewRiordan ℝ).g = 1 := by
  have h := congrArg (PowerSeries.coeff 0) ex18NewRiordan_g_eq_poly
  simpa [pow_succ] using h

private theorem coeff_ex18NewRiordan_g_nonneg :
    ∀ n : ℕ, 0 ≤ PowerSeries.coeff n (ex18NewRiordan ℝ).g := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · rw [coeff_ex18NewRiordan_g_zero]; norm_num
    · let G : ℝ⟦X⟧ := (ex18NewRiordan ℝ).g
      let U : ℝ⟦X⟧ := PowerSeries.X * G
      have hU_nonneg : ∀ j ≤ m + 1, 0 ≤ PowerSeries.coeff j U := by
        intro j hj
        rcases j with _ | k
        · simp [U]
        · dsimp [U]
          rw [PowerSeries.coeff_succ_X_mul]
          exact ih k (by omega)
      have hU2_nonneg : ∀ i ≤ m + 1, 0 ≤ PowerSeries.coeff i (U ^ 2) := by
        intro i hi
        rw [sq, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
            PowerSeries.coeff a U * PowerSeries.coeff b U) i]
        refine Finset.sum_nonneg fun k hk ↦ ?_
        have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact mul_nonneg (hU_nonneg k (by omega)) (hU_nonneg (i - k) (by omega))
      have hU3_nonneg : 0 ≤ PowerSeries.coeff (m + 1) (U ^ 3) := by
        rw [show U ^ 3 = U * U ^ 2 by ring, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
            PowerSeries.coeff a U * PowerSeries.coeff b (U ^ 2)) (m + 1)]
        refine Finset.sum_nonneg fun k hk ↦ ?_
        have hkm : k ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact mul_nonneg (hU_nonneg k hkm) (hU2_nonneg (m + 1 - k) (by omega))
      have hrec := congrArg (PowerSeries.coeff (m + 1)) ex18NewRiordan_g_eq_poly
      change PowerSeries.coeff (m + 1) G =
        PowerSeries.coeff (m + 1) (1 + 2 * U + 2 * U ^ 2 + U ^ 3) at hrec
      rw [map_add, map_add, map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m),
        zero_add] at hrec
      have h2U : PowerSeries.coeff (m + 1) (2 * U) = 2 * PowerSeries.coeff (m + 1) U := by simp
      have h2U2 : PowerSeries.coeff (m + 1) (2 * U ^ 2) =
          2 * PowerSeries.coeff (m + 1) (U ^ 2) := by simp
      rw [h2U, h2U2] at hrec
      have h1 := hU_nonneg (m + 1) le_rfl
      have h2 := hU2_nonneg (m + 1) le_rfl
      change 0 ≤ PowerSeries.coeff (m + 1) G
      linarith

private theorem partialSum_ex18NewRiordan_g_le_two {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 8) :
    ∀ N : ℕ, ∑ n ∈ Finset.range N, PowerSeries.coeff n (ex18NewRiordan ℝ).g * x ^ n ≤ 2 := by
  let G : ℝ⟦X⟧ := (ex18NewRiordan ℝ).g
  let U : ℝ⟦X⟧ := PowerSeries.X * G
  let u : ℕ → ℝ := fun n ↦ PowerSeries.coeff n U * x ^ n
  let u2 : ℕ → ℝ := fun n ↦ PowerSeries.coeff n (U ^ 2) * x ^ n
  let u3 : ℕ → ℝ := fun n ↦ PowerSeries.coeff n (U ^ 3) * x ^ n
  have hu_nonneg : ∀ n, 0 ≤ u n := by
    intro n
    rcases n with _ | k
    · simp [u, U]
    · dsimp [u, U]
      rw [PowerSeries.coeff_succ_X_mul]
      exact mul_nonneg (coeff_ex18NewRiordan_g_nonneg k) (pow_nonneg hx0 (k + 1))
  have hu2_eq : ∀ n, u2 n = ∑ k ∈ Finset.range (n + 1), u k * u (n - k) := by
    intro n
    dsimp [u2, u]
    rw [sq, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ PowerSeries.coeff a U * PowerSeries.coeff b U) n,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : x ^ n = x ^ k * x ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hkn]
    rw [hpow]; ring
  have hu2_nonneg : ∀ n, 0 ≤ u2 n := fun n ↦ by
    rw [hu2_eq]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hu_nonneg k) (hu_nonneg (n - k))
  have hu3_eq : ∀ n, u3 n = ∑ k ∈ Finset.range (n + 1), u k * u2 (n - k) := by
    intro n
    dsimp [u3, u2, u]
    rw [show U ^ 3 = U * U ^ 2 by ring, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ PowerSeries.coeff a U * PowerSeries.coeff b (U ^ 2)) n,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : x ^ n = x ^ k * x ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hkn]
    rw [hpow]; ring
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    let S : ℝ := ∑ n ∈ Finset.range N, PowerSeries.coeff n G * x ^ n
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun n _ ↦
      mul_nonneg (coeff_ex18NewRiordan_g_nonneg n) (pow_nonneg hx0 n)
    have hu_sum : ∑ n ∈ Finset.range (N + 1), u n = x * S := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      have hu0 : u 0 = 0 := by simp [u, U]
      rw [hu0, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [u, U]
      rw [PowerSeries.coeff_succ_X_mul, pow_succ']
      ring
    have hu2_sum : ∑ n ∈ Finset.range (N + 1), u2 n ≤ (x * S) ^ 2 := by
      calc
        ∑ n ∈ Finset.range (N + 1), u2 n
            = ∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (n + 1), u k * u (n - k) := by
              simp_rw [hu2_eq]
        _ ≤ (∑ i ∈ Finset.range (N + 1), u i) * (∑ j ∈ Finset.range (N + 1), u j) :=
              ex18_sum_range_cauchy_le_mul hu_nonneg hu_nonneg (N + 1)
        _ = (x * S) ^ 2 := by rw [hu_sum]; ring
    have hu3_sum : ∑ n ∈ Finset.range (N + 1), u3 n ≤ (x * S) ^ 3 := by
      calc
        ∑ n ∈ Finset.range (N + 1), u3 n
            = ∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (n + 1), u k * u2 (n - k) := by
              simp_rw [hu3_eq]
        _ ≤ (∑ i ∈ Finset.range (N + 1), u i) * (∑ j ∈ Finset.range (N + 1), u2 j) :=
              ex18_sum_range_cauchy_le_mul hu_nonneg hu2_nonneg (N + 1)
        _ ≤ (x * S) * (x * S) ^ 2 := by
              rw [hu_sum]
              exact mul_le_mul_of_nonneg_left hu2_sum (mul_nonneg hx0 hS_nonneg)
        _ = (x * S) ^ 3 := by ring
    have hterm : ∀ n, PowerSeries.coeff n G * x ^ n =
        (if n = 0 then (1 : ℝ) else 0) + 2 * u n + 2 * u2 n + u3 n := by
      intro n
      have hrec := congrArg (PowerSeries.coeff n) ex18NewRiordan_g_eq_poly
      change PowerSeries.coeff n G = PowerSeries.coeff n (1 + 2 * U + 2 * U ^ 2 + U ^ 3) at hrec
      have h2U : PowerSeries.coeff n (2 * U) = 2 * PowerSeries.coeff n U := by simp
      have h2U2 : PowerSeries.coeff n (2 * U ^ 2) = 2 * PowerSeries.coeff n (U ^ 2) := by simp
      rw [map_add, map_add, map_add, PowerSeries.coeff_one, h2U, h2U2] at hrec
      dsimp [u, u2, u3]
      rw [hrec]
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simp [hn]; ring
    have hsplit : ∑ n ∈ Finset.range (N + 1), PowerSeries.coeff n G * x ^ n =
        1 + 2 * (∑ n ∈ Finset.range (N + 1), u n) +
          2 * (∑ n ∈ Finset.range (N + 1), u2 n) + (∑ n ∈ Finset.range (N + 1), u3 n) := by
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 : (∑ n ∈ Finset.range (N + 1), if n = 0 then (1 : ℝ) else 0) = 1 := by
        simp [Finset.mem_range]
      rw [h1]
    rw [hsplit, hu_sum]
    have ht_nonneg : 0 ≤ x * S := mul_nonneg hx0 hS_nonneg
    have ht_le : x * S ≤ 1 / 4 := by nlinarith [ih]
    have hsq_le : (x * S) ^ 2 ≤ 1 / 16 := by nlinarith
    have hcub_le : (x * S) ^ 3 ≤ 1 / 64 := by nlinarith
    linarith

/-- For every real `x` with `|x| ≤ 1 / 8`, the generating series `(ex18NewRiordan ℝ).g` is
absolutely summable at `x`. -/
theorem summable_ex18NewRiordan_g {x : ℝ} (hx : |x| ≤ 1 / 8) :
    Summable fun n : ℕ ↦ PowerSeries.coeff n (ex18NewRiordan ℝ).g * x ^ n := by
  have habs : Summable fun n : ℕ ↦ ‖PowerSeries.coeff n (ex18NewRiordan ℝ).g * x ^ n‖ := by
    refine summable_of_sum_range_le (c := 2) (fun _ ↦ norm_nonneg _) fun N ↦ ?_
    calc
      ∑ n ∈ Finset.range N, ‖PowerSeries.coeff n (ex18NewRiordan ℝ).g * x ^ n‖
          = ∑ n ∈ Finset.range N, PowerSeries.coeff n (ex18NewRiordan ℝ).g * |x| ^ n := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [Real.norm_eq_abs, abs_mul, abs_pow,
              abs_of_nonneg (coeff_ex18NewRiordan_g_nonneg n)]
      _ ≤ 2 := partialSum_ex18NewRiordan_g_le_two (abs_nonneg x) hx N
  exact habs.of_norm

/-- For every real `x` with `|x| ≤ 1 / 8`, the generating series `(ex18NewRiordan ℝ).f` is
absolutely summable at `x`. -/
theorem summable_ex18NewRiordan_f {x : ℝ} (hx : |x| ≤ 1 / 8) :
    Summable fun n : ℕ ↦ PowerSeries.coeff n (ex18NewRiordan ℝ).f * x ^ n := by
  have hfg := (ex18NewRiordan_cubic_equations ℝ).1
  have hg := summable_ex18NewRiordan_g hx
  rw [← summable_nat_add_iff 2]
  have heq : (fun n : ℕ ↦ PowerSeries.coeff (n + 2) (ex18NewRiordan ℝ).f * x ^ (n + 2)) =
      fun n : ℕ ↦ x ^ 2 * (PowerSeries.coeff n (ex18NewRiordan ℝ).g * x ^ n) := by
    ext n
    rw [hfg]
    have hc : PowerSeries.coeff (n + 2)
        (PowerSeries.X * (1 + PowerSeries.X * (ex18NewRiordan ℝ).g)) =
        PowerSeries.coeff n (ex18NewRiordan ℝ).g := by
      rw [PowerSeries.coeff_succ_X_mul]; simp
    rw [hc, pow_add]; ring
  rw [heq]
  exact hg.mul_left (x ^ 2)

private theorem tsum_ex18NewRiordan_cubic {x : ℝ} (hx : |x| ≤ 1 / 8) :
    let gSum : ℝ := ∑' n : ℕ, PowerSeries.coeff n (ex18NewRiordan ℝ).g * x ^ n
    let fSum : ℝ := ∑' n : ℕ, PowerSeries.coeff n (ex18NewRiordan ℝ).f * x ^ n
    fSum = x * (1 + x * gSum) ∧
      (1 + x * gSum) * (1 + x * gSum + x ^ 2 * gSum ^ 2) = gSum ∧
      fSum ^ 3 - x * fSum ^ 2 + x * (x - 1) * fSum + x ^ 2 = 0 := by
  intro gSum fSum
  let G : ℝ⟦X⟧ := (ex18NewRiordan ℝ).g
  let U : ℝ⟦X⟧ := PowerSeries.X * G
  let u : ℕ → ℝ := fun n ↦ PowerSeries.coeff n U * x ^ n
  let u2 : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range (n + 1), u k * u (n - k)
  let u3 : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range (n + 1), u k * u2 (n - k)
  have hg_sum : Summable fun n : ℕ ↦ PowerSeries.coeff n G * x ^ n := summable_ex18NewRiordan_g hx
  have hu_step : ∀ n : ℕ, u (n + 1) = x * (PowerSeries.coeff n G * x ^ n) := by
    intro n
    dsimp [u, U]
    rw [PowerSeries.coeff_succ_X_mul, pow_succ']; ring
  have hu_abs : Summable fun n : ℕ ↦ ‖u n‖ := by
    rw [← summable_nat_add_iff 1]
    have hnorm : (fun n : ℕ ↦ ‖u (n + 1)‖) =
        fun n : ℕ ↦ |x| * ‖PowerSeries.coeff n G * x ^ n‖ := by
      ext n; rw [hu_step, norm_mul, Real.norm_eq_abs]
    rw [hnorm]
    have hg_abs : Summable fun n : ℕ ↦ ‖PowerSeries.coeff n G * x ^ n‖ := by
      refine summable_of_sum_range_le (c := 2) (fun _ ↦ norm_nonneg _) fun N ↦ ?_
      calc
        ∑ n ∈ Finset.range N, ‖PowerSeries.coeff n G * x ^ n‖
            = ∑ n ∈ Finset.range N, PowerSeries.coeff n G * |x| ^ n := by
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              rw [Real.norm_eq_abs, abs_mul, abs_pow,
                abs_of_nonneg (coeff_ex18NewRiordan_g_nonneg n)]
        _ ≤ 2 := partialSum_ex18NewRiordan_g_le_two (abs_nonneg x) hx N
    exact hg_abs.mul_left |x|
  have hu_sum : Summable u := hu_abs.of_norm
  have hu2_abs : Summable fun n : ℕ ↦ ‖u2 n‖ :=
    summable_norm_sum_mul_range_of_summable_norm hu_abs hu_abs
  have hu2_sum : Summable u2 := hu2_abs.of_norm
  have hu3_abs : Summable fun n : ℕ ↦ ‖u3 n‖ :=
    summable_norm_sum_mul_range_of_summable_norm hu_abs hu2_abs
  have hu3_sum : Summable u3 := hu3_abs.of_norm
  have hu_tsum : (∑' n : ℕ, u n) = x * gSum := by
    rw [hu_sum.tsum_eq_zero_add]
    have hu0 : u 0 = 0 := by simp [u, U]
    rw [hu0, zero_add]
    simp_rw [hu_step]
    exact tsum_mul_left
  have hu2_tsum : (∑' n : ℕ, u2 n) = (x * gSum) ^ 2 := by
    have hc := (tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hu_abs hu_abs).symm
    change (∑' n : ℕ, u2 n) = (∑' n : ℕ, u n) * (∑' n : ℕ, u n) at hc
    rw [hc, hu_tsum, sq]
  have hu3_tsum : (∑' n : ℕ, u3 n) = (x * gSum) ^ 3 := by
    have hc := (tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hu_abs hu2_abs).symm
    change (∑' n : ℕ, u3 n) = (∑' n : ℕ, u n) * (∑' n : ℕ, u2 n) at hc
    rw [hc, hu_tsum, hu2_tsum]; ring
  have h1_sum : Summable (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ite_eq_right (Finset.notMem_singleton.mp hn)
  have h1_tsum : (∑' n : ℕ, if n = 0 then (1 : ℝ) else 0) = 1 := by
    rw [tsum_eq_single 0 (fun n hn ↦ ite_eq_right hn)]; simp
  have hu2_coeff : ∀ n, u2 n = PowerSeries.coeff n (U ^ 2) * x ^ n := by
    intro n
    dsimp [u2, u]
    rw [sq, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ PowerSeries.coeff a U * PowerSeries.coeff b U) n,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : x ^ n = x ^ k * x ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hkn]
    rw [hpow]; ring
  have hu3_coeff : ∀ n, u3 n = PowerSeries.coeff n (U ^ 3) * x ^ n := by
    intro n
    dsimp [u3, u]
    simp_rw [hu2_coeff]
    rw [show U ^ 3 = U * U ^ 2 by ring, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ PowerSeries.coeff a U * PowerSeries.coeff b (U ^ 2)) n,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : x ^ n = x ^ k * x ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hkn]
    rw [hpow]; ring
  have hg_term : ∀ n, PowerSeries.coeff n G * x ^ n =
      (if n = 0 then (1 : ℝ) else 0) + 2 * u n + 2 * u2 n + u3 n := by
    intro n
    have hrec := congrArg (PowerSeries.coeff n) ex18NewRiordan_g_eq_poly
    change PowerSeries.coeff n G = PowerSeries.coeff n (1 + 2 * U + 2 * U ^ 2 + U ^ 3) at hrec
    have h2U : PowerSeries.coeff n (2 * U) = 2 * PowerSeries.coeff n U := by simp
    have h2U2 : PowerSeries.coeff n (2 * U ^ 2) = 2 * PowerSeries.coeff n (U ^ 2) := by simp
    rw [map_add, map_add, map_add, PowerSeries.coeff_one, h2U, h2U2] at hrec
    rw [hu2_coeff, hu3_coeff]; dsimp [u]
    rw [hrec]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn]; ring
  have hg_cub : (1 + x * gSum) * (1 + x * gSum + x ^ 2 * gSum ^ 2) = gSum := by
    have hs12 : Summable (fun n ↦ (if n = 0 then (1 : ℝ) else 0) + 2 * u n) :=
      h1_sum.add (hu_sum.mul_left 2)
    have hs123 : Summable (fun n ↦ (if n = 0 then (1 : ℝ) else 0) + 2 * u n + 2 * u2 n) :=
      hs12.add (hu2_sum.mul_left 2)
    have hg_val : gSum = 1 + 2 * (x * gSum) + 2 * (x * gSum) ^ 2 + (x * gSum) ^ 3 := by
      calc
        gSum = ∑' n : ℕ, ((if n = 0 then (1 : ℝ) else 0) + 2 * u n + 2 * u2 n + u3 n) :=
              tsum_congr hg_term
        _ = 1 + 2 * (x * gSum) + 2 * (x * gSum) ^ 2 + (x * gSum) ^ 3 := by
              rw [hs123.tsum_add hu3_sum, hs12.tsum_add (hu2_sum.mul_left 2),
                h1_sum.tsum_add (hu_sum.mul_left 2), tsum_mul_left, tsum_mul_left,
                h1_tsum, hu_tsum, hu2_tsum, hu3_tsum]
    linear_combination -hg_val
  have hf_eq : fSum = x * (1 + x * gSum) := by
    have hf_sum := summable_ex18NewRiordan_f hx
    have hfg := (ex18NewRiordan_cubic_equations ℝ).1
    have hf0 : PowerSeries.coeff 0 (ex18NewRiordan ℝ).f * x ^ 0 = 0 := by
      rw [hfg]; simp
    have hf1 : PowerSeries.coeff 1 (ex18NewRiordan ℝ).f * x ^ 1 = x := by
      rw [hfg, PowerSeries.coeff_succ_X_mul]; simp
    have hf2 : ∀ n : ℕ, PowerSeries.coeff (n + 2) (ex18NewRiordan ℝ).f * x ^ (n + 2) =
        x ^ 2 * (PowerSeries.coeff n G * x ^ n) := by
      intro n
      have hc : PowerSeries.coeff (n + 2) (ex18NewRiordan ℝ).f = PowerSeries.coeff n G := by
        rw [hfg, PowerSeries.coeff_succ_X_mul]; simp [G]
      rw [hc, pow_add]; ring
    have hshift1 : Summable (fun n : ℕ ↦
        PowerSeries.coeff (n + 1) (ex18NewRiordan ℝ).f * x ^ (n + 1)) :=
      (summable_nat_add_iff 1).mpr hf_sum
    calc
      fSum = PowerSeries.coeff 0 (ex18NewRiordan ℝ).f * x ^ 0 +
          ∑' n : ℕ, PowerSeries.coeff (n + 1) (ex18NewRiordan ℝ).f * x ^ (n + 1) :=
            hf_sum.tsum_eq_zero_add
      _ = PowerSeries.coeff 0 (ex18NewRiordan ℝ).f * x ^ 0 +
          (PowerSeries.coeff 1 (ex18NewRiordan ℝ).f * x ^ 1 +
            ∑' n : ℕ, PowerSeries.coeff (n + 2) (ex18NewRiordan ℝ).f * x ^ (n + 2)) := by
            rw [hshift1.tsum_eq_zero_add]
      _ = x + ∑' n : ℕ, x ^ 2 * (PowerSeries.coeff n G * x ^ n) := by
            rw [hf0, hf1, zero_add]; simp_rw [hf2]
      _ = x + x ^ 2 * gSum := by rw [tsum_mul_left]
      _ = x * (1 + x * gSum) := by ring
  refine ⟨hf_eq, hg_cub, ?_⟩
  rw [hf_eq]
  linear_combination x ^ 3 * hg_cub

/-- **Analytic generating-function identity for `(ex18NewRiordan ℝ).f` in Example 21**:
for every `x ∈ (0, 1 / 8)`, the convergent power series of `(ex18NewRiordan ℝ).f` equals the
closed-form trigonometric function `ex18RealF x`. -/
theorem tsum_ex18NewRiordan_f_eq {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (1 / 8)) :
    (∑' n : ℕ, PowerSeries.coeff n (ex18NewRiordan ℝ).f * x ^ n) = ex18RealF x := by
  obtain ⟨hx0, hx8⟩ := hx
  have hxabs : |x| ≤ 1 / 8 := by rw [abs_of_pos hx0]; linarith
  let gSum : ℝ := ∑' n : ℕ, PowerSeries.coeff n (ex18NewRiordan ℝ).g * x ^ n
  let fSum : ℝ := ∑' n : ℕ, PowerSeries.coeff n (ex18NewRiordan ℝ).f * x ^ n
  obtain ⟨hf_eq, _, hfcub⟩ := tsum_ex18NewRiordan_cubic hxabs
  change fSum = x * (1 + x * gSum) at hf_eq
  change fSum ^ 3 - x * fSum ^ 2 + x * (x - 1) * fSum + x ^ 2 = 0 at hfcub
  have hftrig_cub := (ex18Real_satisfies_cubic_equations ⟨hx0, hx8⟩).2.2
  have hg_sum := summable_ex18NewRiordan_g hxabs
  have hg_lo : 1 ≤ gSum := by
    have hle := hg_sum.le_tsum 0 fun n _ ↦
      mul_nonneg (coeff_ex18NewRiordan_g_nonneg n) (pow_nonneg hx0.le n)
    simpa [gSum, coeff_ex18NewRiordan_g_zero] using hle
  have hg_hi : gSum ≤ 2 := Real.tsum_le_of_sum_range_le
    (fun n ↦ mul_nonneg (coeff_ex18NewRiordan_g_nonneg n) (pow_nonneg hx0.le n))
    (partialSum_ex18NewRiordan_g_le_two hx0.le hx8.le)
  let u₁ : ℝ := fSum - x / 3
  let u₂ : ℝ := ex18RealF x - x / 3
  let B : ℝ := x * (3 - 2 * x) / 9
  have hu1_pos : 0 < u₁ := by
    dsimp [u₁]; rw [hf_eq]; nlinarith
  have hu1_lt_x : u₁ < x := by
    dsimp [u₁]; rw [hf_eq]; nlinarith
  have hu1_sq_lt : u₁ ^ 2 < B := by
    have h1 : u₁ ^ 2 < x ^ 2 := by nlinarith
    have h2 : x ^ 2 < (1 / 8 : ℝ) * x := by nlinarith
    have h3 : (1 / 8 : ℝ) * x < B := by dsimp [B]; nlinarith
    linarith
  let arg : ℝ := (7 * x + 18) * Real.sqrt (x * (3 - 2 * x)) / (2 * (2 * x - 3) ^ 2)
  let θ : ℝ := (1 / 3 : ℝ) * Real.arcsin arg
  have hθ_lo : -Real.pi / 6 ≤ θ := by
    have ha := Real.neg_pi_div_two_le_arcsin arg
    dsimp [θ]; linarith
  have hθ_hi : θ ≤ Real.pi / 6 := by
    have ha := Real.arcsin_le_pi_div_two arg
    dsimp [θ]; linarith
  have hsin_lo : -(1 / 2 : ℝ) ≤ Real.sin θ := by
    have hval : -(1 / 2 : ℝ) = Real.sin (-Real.pi / 6) := by
      rw [show -Real.pi / 6 = -(Real.pi / 6) by ring, Real.sin_neg, Real.sin_pi_div_six]
    rw [hval]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ_lo
  have hsin_hi : Real.sin θ ≤ 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ_hi
  have hsin_sq : Real.sin θ ^ 2 ≤ 1 / 4 := by nlinarith
  have hu2_sq_le : u₂ ^ 2 ≤ B := by
    have hu2_eq : u₂ = (2 / 3 : ℝ) * Real.sqrt (x * (3 - 2 * x)) * Real.sin θ := by
      dsimp [u₂, θ, arg]; rw [ex18RealF_def]; ring
    have hsq_sqrt : Real.sqrt (x * (3 - 2 * x)) ^ 2 = x * (3 - 2 * x) :=
      Real.sq_sqrt (by nlinarith)
    have hpos : 0 ≤ x * (3 - 2 * x) := by nlinarith
    calc
      u₂ ^ 2 = (4 / 9 : ℝ) * Real.sqrt (x * (3 - 2 * x)) ^ 2 * Real.sin θ ^ 2 := by
            rw [hu2_eq]; ring
      _ = (4 / 9 : ℝ) * (x * (3 - 2 * x)) * Real.sin θ ^ 2 := by rw [hsq_sqrt]
      _ ≤ (4 / 9 : ℝ) * (x * (3 - 2 * x)) * (1 / 4) := by nlinarith
      _ = B := by dsimp [B]; ring
  have hquad_neg : u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2 - x * (3 - 2 * x) / 3 < 0 := by
    have h3B : x * (3 - 2 * x) / 3 = 3 * B := by dsimp [B]; ring
    rw [h3B]
    nlinarith [sq_nonneg (u₁ - u₂)]
  have hfac : (fSum - ex18RealF x) * (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2 - x * (3 - 2 * x) / 3) = 0 := by
    have hid : (fSum - ex18RealF x) * (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2 - x * (3 - 2 * x) / 3) =
        (fSum ^ 3 - x * fSum ^ 2 + x * (x - 1) * fSum + x ^ 2) -
          (ex18RealF x ^ 3 - x * ex18RealF x ^ 2 + x * (x - 1) * ex18RealF x + x ^ 2) := by
      dsimp [u₁, u₂]; ring
    rw [hid, hfcub, hftrig_cub, sub_self]
  rcases mul_eq_zero.mp hfac with heq | hzero
  · exact sub_eq_zero.mp heq
  · exfalso; linarith

/-- **Analytic generating-function identity for `(ex18NewRiordan ℝ).g` in Example 21**:
for every `x ∈ (0, 1 / 8)`, the convergent power series of `(ex18NewRiordan ℝ).g` equals the
closed-form trigonometric function `ex18RealG x`. -/
theorem tsum_ex18NewRiordan_g_eq {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (1 / 8)) :
    (∑' n : ℕ, PowerSeries.coeff n (ex18NewRiordan ℝ).g * x ^ n) = ex18RealG x := by
  obtain ⟨hx0, hx8⟩ := hx
  have hxabs : |x| ≤ 1 / 8 := by rw [abs_of_pos hx0]; linarith
  have hf_tsum := tsum_ex18NewRiordan_f_eq ⟨hx0, hx8⟩
  have hf_eq := (tsum_ex18NewRiordan_cubic hxabs).1
  have hf_trig := (ex18Real_satisfies_cubic_equations ⟨hx0, hx8⟩).1
  have hcomb : x * (1 + x * (∑' n : ℕ, PowerSeries.coeff n (ex18NewRiordan ℝ).g * x ^ n)) =
      x * (1 + x * ex18RealG x) := hf_eq.symm.trans (hf_tsum.trans hf_trig)
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hx0)
  apply mul_left_cancel₀ hx2
  linear_combination hcomb

end Papers.arxiv_2505_16718
