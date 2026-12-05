module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kavita Dhanda, Alan Haynes, Silmi Prasala,
   "Counting $2\times 2$ matrices with fixed determinant and bounded coefficients",
   arXiv:2509.16890, https://arxiv.org/abs/2509.16890, DOI:
   https://doi.org/10.1017/s0305004126101881. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.ReciprocalDivisorMoment
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.NumberTheory.ArithmeticFunction.TotientSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Elementary Arithmetic Sums and Coprime Interval Counts

This module develops the elementary analytic number theory estimates underlying the determinant
counting asymptotics of Dhanda, Haynes, and Prasala (`arXiv:2509.16890`):

1. **Normalized Euler totient partial sums**: defines
   `totientRatioSum N = ∑ n ∈ Finset.Icc 1 N, (n.totient : ℝ) / (n : ℝ)` with basic recurrence
   and monotonicity API, and proves the explicit Möbius--Basel asymptotic
   `|totientRatioSum N - 6 / π ^ 2 * N| ≤ 2 + log N` for `N ≥ 1` together with its real-cutoff
   corollaries at `⌊X⌋₊` for `1 ≤ X` and `0 ≤ X`.
2. **Symmetric coprime integer interval counts**: defines `coprimeIccFinset q Y` and
   `coprimeIccCount q Y` counting integers `a ∈ [-Y, Y]` coprime to `q`, and proves the
   explicit Möbius-inversion estimate
   `|(coprimeIccCount q Y : ℝ) - 2 * Y * φ(q) / q| ≤ 2 ^ ω(q)` for `q ≥ 1` and `0 ≤ Y`.
3. **Divisor-count, `2 ^ ω(n)`, and reciprocal-divisor-sum bounds**: proves pointwise and cumulative
   estimates for `2 ^ n.primeFactors.card`, `n.divisors.card`, and `Nat.reciprocalDivisorSum n`,
   as well as summability and uniform divisor-sum boundedness of `d(m) / m ^ (1 + ε)` for `ε > 0`.

## Main declarations

- `totientRatioSum`, `totientRatioSum_def`, `totientRatioSum_zero`, `totientRatioSum_one`,
  `totientRatioSum_succ`, `totientRatioSum_nonneg`, `totientRatioSum_mono`, `totientRatioSum_two`:
  normalized Euler totient partial sum and its basic API.
- `abs_totientRatioSum_sub_le`, `abs_totientRatioSum_natFloor_sub_le`,
  `abs_totientRatioSum_natFloor_sub_le_of_nonneg`: explicit asymptotic error bounds for
  `totientRatioSum` at natural and real cutoffs.
- `coprimeIccFinset`, `coprimeIccFinset_def`, `mem_coprimeIccFinset_of_nonneg`,
  `coprimeIccFinset_eq_empty_of_lt_zero`, `coprimeIccCount`, `coprimeIccCount_def`,
  `coprimeIccCount_eq_zero_of_lt_zero`, `coprimeIccCount_six_three`: symmetric coprime integer
  interval finset and count.
- `abs_coprimeIccCount_sub_le`: explicit Möbius-inversion asymptotic for `coprimeIccCount`.
- `two_pow_card_primeFactors_le_card_divisors`, `sum_Icc_card_divisors_le`,
  `sum_Icc_natFloor_card_divisors_le`, `sum_Icc_two_pow_card_primeFactors_le`,
  `sum_Icc_natFloor_two_pow_card_primeFactors_le`: pointwise and cumulative bounds on `d(n)` and
  `2 ^ ω(n)`.
- `reciprocalDivisorSum_le_card_divisors`, `reciprocalDivisorSum_le_one_add_log`,
  `card_divisors_le_two_mul_sqrt`: pointwise bounds on `Nat.reciprocalDivisorSum` and
  `n.divisors.card` (alongside Mathlib's `Nat.card_divisors_le_self`).
- `summable_card_divisors_div_rpow`, `exists_sum_divisors_card_div_rpow_le`: summability and
  uniform divisor-sum bound for `d(m) / m ^ (1 + ε)`.

## Source correspondence

`DetsV1.5.tex`:
- Proof of `\label{thm.Main0}`:
  `totientRatioSum`, `abs_totientRatioSum_sub_le`, `abs_totientRatioSum_natFloor_sub_le`,
  `abs_totientRatioSum_natFloor_sub_le_of_nonneg`, `coprimeIccFinset`, `coprimeIccCount`,
  `abs_coprimeIccCount_sub_le`, `two_pow_card_primeFactors_le_card_divisors`,
  `sum_Icc_card_divisors_le`, `sum_Icc_natFloor_card_divisors_le`,
  `sum_Icc_two_pow_card_primeFactors_le`, `sum_Icc_natFloor_two_pow_card_primeFactors_le`,
  `reciprocalDivisorSum_le_card_divisors`, `reciprocalDivisorSum_le_one_add_log`,
  `card_divisors_le_two_mul_sqrt`, `summable_card_divisors_div_rpow`,
  `exists_sum_divisors_card_div_rpow_le`.
- Proof of `\label{thm.Main1}`:
  `totientRatioSum`, `abs_totientRatioSum_sub_le`, `coprimeIccCount`,
  `abs_coprimeIccCount_sub_le`, `sum_Icc_two_pow_card_primeFactors_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_16890

/-! ### Shared Private Helpers -/

section Helpers

private lemma sum_Icc_inv_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Icc 1 N, (d : ℝ)⁻¹ ≤ 1 + Real.log (N : ℝ) := by
  have hset : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hharm : 1 + ∑ d ∈ Finset.Icc 2 N, (d : ℝ)⁻¹ = (harmonic N : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    rw [hset, Finset.sum_insert (by simp)]
    norm_num
  rw [hset, Finset.sum_insert (by simp)]
  norm_num
  linarith [hharm, harmonic_le_one_add_log N]

private lemma card_filter_Icc_dvd_eq_div {d : ℕ} (hd : 1 ≤ d) (N : ℕ) :
    ((Finset.Icc 1 N).filter (d ∣ ·)).card = N / d := by
  have hbij : ((Finset.Icc 1 N).filter (d ∣ ·)).card = (Finset.Icc 1 (N / d)).card := by
    refine Finset.card_bij (fun n _ ↦ n / d) ?_ ?_ ?_
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, hdvd⟩
      rcases Finset.mem_Icc.mp hnI with ⟨hn1, hnN⟩
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hdvd) hd, Nat.div_le_div_right hnN⟩
    · intro n₁ hn₁ n₂ hn₂ hq
      have hd₁ : d ∣ n₁ := (Finset.mem_filter.mp hn₁).2
      have hd₂ : d ∣ n₂ := (Finset.mem_filter.mp hn₂).2
      rw [← Nat.mul_div_cancel' hd₁, hq, Nat.mul_div_cancel' hd₂]
    · intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
      refine ⟨d * k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd hk1, ?_⟩,
        dvd_mul_right d k⟩, Nat.mul_div_right k hd⟩
      exact (Nat.mul_le_mul_left d hkN).trans (Nat.mul_div_le N d)
  rw [hbij, Nat.card_Icc, Nat.add_sub_cancel]

private lemma sum_Icc_sum_divisors_eq (N : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, f d) =
      ∑ d ∈ Finset.Icc 1 N, f d * ((N / d : ℕ) : ℝ) := by
  have hexpand : ∀ n ∈ Finset.Icc 1 N,
      ∑ d ∈ n.divisors, f d = ∑ d ∈ Finset.Icc 1 N, if d ∣ n then f d else 0 := by
    intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨hdvd, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hdvd hn1,
      (Nat.le_of_dvd hn1 hdvd).trans hnN⟩, hdvd⟩, fun ⟨_, hdvd⟩ ↦ ⟨hdvd, by omega⟩⟩
  calc ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, f d
      = ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N, if d ∣ n then f d else 0 :=
        Finset.sum_congr rfl hexpand
    _ = ∑ d ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, if d ∣ n then f d else 0 :=
        Finset.sum_comm
    _ = ∑ d ∈ Finset.Icc 1 N, f d * ((N / d : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          card_filter_Icc_dvd_eq_div hd1 N, mul_comm]

private lemma totient_div_eq_sum_divisors_moebius_div {n : ℕ} (hn : 1 ≤ n) :
    (n.totient : ℝ) / (n : ℝ) =
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : (n.totient : ℝ) =
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * ((n / d : ℕ) : ℝ) := by
    rw [← Nat.sum_divisorsAntidiagonal
      (f := fun d m ↦ (ArithmeticFunction.moebius d : ℝ) * (m : ℝ))]
    exact_mod_cast Nat.cast_totient_eq_sum_moebius n
  rw [hcast, Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
  rw [Nat.cast_div hd_dvd hd_ne]
  field_simp [hn_ne, hd_ne]

end Helpers

/-! ### Normalized Euler Totient Partial Sums -/

section TotientRatioSum

/-- The normalized Euler totient partial sum
`∑ n ∈ Finset.Icc 1 N, (n.totient : ℝ) / (n : ℝ)`. -/
noncomputable def totientRatioSum (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, (n.totient : ℝ) / (n : ℝ)

/-- Definitional unfolding of `Nat.totientRatioSum`. -/
theorem totientRatioSum_def (N : ℕ) :
    totientRatioSum N = ∑ n ∈ Finset.Icc 1 N, (n.totient : ℝ) / (n : ℝ) :=
  rfl

@[simp, grind =]
theorem totientRatioSum_zero : totientRatioSum 0 = 0 := by
  simp [totientRatioSum_def]

@[simp, grind =]
theorem totientRatioSum_one : totientRatioSum 1 = 1 := by
  simp [totientRatioSum_def]

/-- Step recurrence for `Nat.totientRatioSum` at `N + 1`. -/
theorem totientRatioSum_succ (N : ℕ) :
    totientRatioSum (N + 1) =
      totientRatioSum N + ((N + 1).totient : ℝ) / ((N + 1 : ℕ) : ℝ) := by
  rw [totientRatioSum_def, totientRatioSum_def, Finset.sum_Icc_succ_top (by omega)]

/-- `Nat.totientRatioSum N` is nonnegative for every `N : ℕ`. -/
theorem totientRatioSum_nonneg (N : ℕ) : 0 ≤ totientRatioSum N :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- `Nat.totientRatioSum` is monotone on `ℕ`. -/
theorem totientRatioSum_mono : Monotone totientRatioSum := fun _ _ hab ↦
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hab) fun _ _ _ ↦ by positivity

private lemma abs_sum_moebius_div_sq_tail_le {N : ℕ} (hN : 1 ≤ N) :
    |∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 -
        6 / Real.pi ^ 2| ≤ (N : ℝ)⁻¹ := by
  have hsplit := ArithmeticFunction.summable_moebius_div_sq.sum_add_tsum_nat_add (N + 1)
  have hset : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hrange : (∑ d ∈ Finset.range (N + 1), (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) =
      ∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 := by
    rw [hset, Finset.sum_insert (by simp)]
    simp
  rw [hrange, ArithmeticFunction.tsum_moebius_div_sq] at hsplit
  have hdiff : ∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 -
        6 / Real.pi ^ 2 =
      -∑' k : ℕ, (ArithmeticFunction.moebius (k + (N + 1)) : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2 := by
    linarith
  rw [hdiff, abs_neg]
  have hnorm_sum : Summable fun k : ℕ ↦
      ‖(ArithmeticFunction.moebius (k + (N + 1)) : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2‖ :=
    (summable_nat_add_iff (N + 1)).mpr ArithmeticFunction.summable_norm_moebius_div_sq
  have hbound : ‖∑' k : ℕ,
        (ArithmeticFunction.moebius (k + (N + 1)) : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2‖ ≤
      ∑' k : ℕ, ‖(ArithmeticFunction.moebius (k + (N + 1)) : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2‖ :=
    norm_tsum_le_tsum_norm hnorm_sum
  rw [Real.norm_eq_abs] at hbound
  refine hbound.trans ?_
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have htel : HasSum (fun k : ℕ ↦ ((N + k : ℕ) : ℝ)⁻¹ - ((N + k + 1 : ℕ) : ℝ)⁻¹)
      ((N : ℝ)⁻¹) := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ ?_) _).mpr ?_
    · have hk1 : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_pos_left hN k
      have hk2 : ((N + k : ℕ) : ℝ) ≤ ((N + k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      exact sub_nonneg.mpr (inv_anti₀ hk1 hk2)
    · have hpart : ∀ m : ℕ,
          (∑ k ∈ Finset.range m, (((N + k : ℕ) : ℝ)⁻¹ - ((N + k + 1 : ℕ) : ℝ)⁻¹)) =
            (N : ℝ)⁻¹ - ((N + m : ℕ) : ℝ)⁻¹ := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          simp only [Nat.cast_add, Nat.cast_one]
          ring
      simp_rw [hpart]
      have ht : Filter.Tendsto (fun m : ℕ ↦ ((N + m : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
        simpa only [Nat.cast_add] using
          Filter.tendsto_atTop_add_const_left Filter.atTop (N : ℝ) tendsto_natCast_atTop_atTop
      have htend : Filter.Tendsto (fun m : ℕ ↦ ((N + m : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp ht
      simpa using tendsto_const_nhds.sub htend
  rw [← htel.tsum_eq]
  refine Summable.tsum_le_tsum (fun k ↦ ?_) hnorm_sum htel.summable
  have hk_nonneg : (0 : ℝ) ≤ ((k + (N + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg hk_nonneg]
  have hmu : |(ArithmeticFunction.moebius (k + (N + 1)) : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k + (N + 1))
  have hden : ((N + k : ℕ) : ℝ) * ((N + k + 1 : ℕ) : ℝ) ≤ ((k + (N + 1) : ℕ) : ℝ) ^ 2 := by
    have h1 : ((N + k : ℕ) : ℝ) ≤ ((k + (N + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : N + k ≤ k + (N + 1))
    have h2 : ((N + k + 1 : ℕ) : ℝ) ≤ ((k + (N + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : N + k + 1 ≤ k + (N + 1))
    nlinarith
  have hpos1 : (0 : ℝ) < ((N + k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.add_pos_left hN k)
  have hpos2 : (0 : ℝ) < ((N + k + 1 : ℕ) : ℝ) := by positivity
  calc |(ArithmeticFunction.moebius (k + (N + 1)) : ℝ)| / ((k + (N + 1) : ℕ) : ℝ) ^ 2
      ≤ 1 / ((k + (N + 1) : ℕ) : ℝ) ^ 2 := div_le_div_of_nonneg_right hmu (by positivity)
    _ ≤ 1 / (((N + k : ℕ) : ℝ) * ((N + k + 1 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left zero_le_one (mul_pos hpos1 hpos2) hden
    _ = ((N + k : ℕ) : ℝ)⁻¹ - ((N + k + 1 : ℕ) : ℝ)⁻¹ := by
        field_simp [hpos1.ne', hpos2.ne']
        push_cast
        ring

private lemma abs_nat_div_sub_div_le_one (N : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    |((N / d : ℕ) : ℝ) - (N : ℝ) / (d : ℝ)| ≤ 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hle : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos]
    exact_mod_cast Nat.div_mul_le_self N d
  have hlt : (N : ℝ) / (d : ℝ) < ((N / d : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hd_pos]
    have hnat : N < (N / d + 1) * d := by
      linarith [Nat.lt_div_mul_add (a := N) (b := d) hd, Nat.add_one_mul (N / d) d]
    exact_mod_cast hnat
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Explicit Möbius--Basel asymptotic for `Nat.totientRatioSum`: for every integer `N ≥ 1`,
`|totientRatioSum N - 6 / π ^ 2 * N| ≤ 2 + log N`. -/
theorem abs_totientRatioSum_sub_le {N : ℕ} (hN : 1 ≤ N) :
    |totientRatioSum N - 6 / Real.pi ^ 2 * (N : ℝ)| ≤ 2 + Real.log (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum : totientRatioSum N =
      ∑ d ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) * ((N / d : ℕ) : ℝ) := by
    rw [totientRatioSum_def]
    calc ∑ n ∈ Finset.Icc 1 N, (n.totient : ℝ) / (n : ℝ)
        = ∑ n ∈ Finset.Icc 1 N,
            ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) :=
          Finset.sum_congr rfl fun n hn ↦
            totient_div_eq_sum_divisors_moebius_div (Finset.mem_Icc.mp hn).1
      _ = ∑ d ∈ Finset.Icc 1 N,
            ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) * ((N / d : ℕ) : ℝ) :=
          sum_Icc_sum_divisors_eq N _
  have hdecomp : totientRatioSum N - 6 / Real.pi ^ 2 * (N : ℝ) =
      (N : ℝ) *
        (∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 -
          6 / Real.pi ^ 2) +
      ∑ d ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) *
        (((N / d : ℕ) : ℝ) - (N : ℝ) / (d : ℝ)) := by
    rw [hsum, mul_sub, Finset.mul_sum]
    have hsplit :
        (∑ d ∈ Finset.Icc 1 N, (N : ℝ) * ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2)) +
          ∑ d ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) *
            (((N / d : ℕ) : ℝ) - (N : ℝ) / (d : ℝ)) =
        ∑ d ∈ Finset.Icc 1 N,
          ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) * ((N / d : ℕ) : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      ring
    linarith [hsplit]
  rw [hdecomp]
  have htail : |(N : ℝ) *
      (∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 -
        6 / Real.pi ^ 2)| ≤ 1 := by
    rw [abs_mul, abs_of_pos hN_pos]
    calc (N : ℝ) *
          |∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 -
            6 / Real.pi ^ 2|
        ≤ (N : ℝ) * (N : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (abs_sum_moebius_div_sq_tail_le hN) hN_pos.le
      _ = 1 := mul_inv_cancel₀ hN_pos.ne'
  have hfrac : |∑ d ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) *
      (((N / d : ℕ) : ℝ) - (N : ℝ) / (d : ℝ))| ≤ 1 + Real.log (N : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun d hd ↦ ?_).trans (sum_Icc_inv_le_one_add_log hN)
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    rw [abs_mul, abs_div, abs_of_pos hd_pos]
    have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    have hrem := abs_nat_div_sub_div_le_one N hd1
    calc |(ArithmeticFunction.moebius d : ℝ)| / (d : ℝ) *
          |((N / d : ℕ) : ℝ) - (N : ℝ) / (d : ℝ)|
        ≤ (1 / (d : ℝ)) * 1 :=
          mul_le_mul (div_le_div_of_nonneg_right hmu hd_pos.le) hrem (abs_nonneg _) (by positivity)
      _ = (d : ℝ)⁻¹ := by ring
  linarith [abs_add_le
    ((N : ℝ) * (∑ d ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 -
      6 / Real.pi ^ 2))
    (∑ d ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) *
      (((N / d : ℕ) : ℝ) - (N : ℝ) / (d : ℝ))), htail, hfrac]

private lemma six_div_pi_sq_le_one : 6 / Real.pi ^ 2 ≤ 1 := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsq : (6 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
  exact (div_le_one (by positivity [Real.pi_pos])).mpr hsq

/-- Real-cutoff asymptotic for `Nat.totientRatioSum` when `1 ≤ X`:
`|totientRatioSum ⌊X⌋₊ - 6 / π ^ 2 * X| ≤ 3 + log X`. -/
theorem abs_totientRatioSum_natFloor_sub_le {X : ℝ} (hX : 1 ≤ X) :
    |totientRatioSum ⌊X⌋₊ - 6 / Real.pi ^ 2 * X| ≤ 3 + Real.log X := by
  have hfloor1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX)
  have hfloor_pos : (0 : ℝ) < (⌊X⌋₊ : ℝ) := Nat.cast_pos.mpr hfloor1
  have hfloor_le : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hlt_succ : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
  have hmain := abs_totientRatioSum_sub_le hfloor1
  have hlog : Real.log (⌊X⌋₊ : ℝ) ≤ Real.log X := Real.log_le_log hfloor_pos hfloor_le
  have h6_nonneg : 0 ≤ 6 / Real.pi ^ 2 := by positivity [Real.pi_pos]
  have hinterp : |6 / Real.pi ^ 2 * (⌊X⌋₊ : ℝ) - 6 / Real.pi ^ 2 * X| ≤ 1 := by
    have heq : 6 / Real.pi ^ 2 * (⌊X⌋₊ : ℝ) - 6 / Real.pi ^ 2 * X =
        -(6 / Real.pi ^ 2 * (X - (⌊X⌋₊ : ℝ))) := by ring
    rw [heq, abs_neg, abs_mul, abs_of_nonneg h6_nonneg, abs_of_nonneg (by linarith)]
    nlinarith [six_div_pi_sq_le_one]
  have htri : |totientRatioSum ⌊X⌋₊ - 6 / Real.pi ^ 2 * X| ≤
      |totientRatioSum ⌊X⌋₊ - 6 / Real.pi ^ 2 * (⌊X⌋₊ : ℝ)| +
        |6 / Real.pi ^ 2 * (⌊X⌋₊ : ℝ) - 6 / Real.pi ^ 2 * X| := by
    have hsplit : totientRatioSum ⌊X⌋₊ - 6 / Real.pi ^ 2 * X =
        (totientRatioSum ⌊X⌋₊ - 6 / Real.pi ^ 2 * (⌊X⌋₊ : ℝ)) +
          (6 / Real.pi ^ 2 * (⌊X⌋₊ : ℝ) - 6 / Real.pi ^ 2 * X) := by ring
    rw [hsplit]
    exact abs_add_le _ _
  linarith

/-- Uniform real-cutoff asymptotic for `Nat.totientRatioSum` valid for all `0 ≤ X`
(including `X ∈ [0, 1)`):
`|totientRatioSum ⌊X⌋₊ - 6 / π ^ 2 * X| ≤ 3 + log (max 1 X)`. -/
theorem abs_totientRatioSum_natFloor_sub_le_of_nonneg {X : ℝ} (hX : 0 ≤ X) :
    |totientRatioSum ⌊X⌋₊ - 6 / Real.pi ^ 2 * X| ≤ 3 + Real.log (max 1 X) := by
  rcases le_or_gt 1 X with h1 | hlt1
  · rw [max_eq_right h1]
    exact abs_totientRatioSum_natFloor_sub_le h1
  · rw [Nat.floor_eq_zero.mpr hlt1, totientRatioSum_zero, zero_sub, abs_neg,
      max_eq_left hlt1.le, Real.log_one, add_zero]
    have h6_nonneg : 0 ≤ 6 / Real.pi ^ 2 := by positivity [Real.pi_pos]
    rw [abs_of_nonneg (mul_nonneg h6_nonneg hX)]
    nlinarith [six_div_pi_sq_le_one]

/-- Concrete evaluation witness: `totientRatioSum 2 = 3 / 2`. -/
theorem totientRatioSum_two : totientRatioSum 2 = 3 / 2 := by
  rw [totientRatioSum_succ 1, totientRatioSum_one]
  norm_num

end TotientRatioSum

/-! ### Symmetric Coprime Integer Interval Count -/

section CoprimeIcc

/-- The finite set of integers `a ∈ [-Y, Y]` coprime to `q` (empty when `Y < 0`). -/
noncomputable def coprimeIccFinset (q : ℕ) (Y : ℝ) : Finset ℤ :=
  if Y < 0 then ∅
  else (Finset.Icc (-(⌊Y⌋₊ : ℤ)) (⌊Y⌋₊ : ℤ)).filter fun a ↦ Int.gcd a q = 1

/-- Definitional unfolding of `Int.coprimeIccFinset`. -/
theorem coprimeIccFinset_def (q : ℕ) (Y : ℝ) :
    coprimeIccFinset q Y =
      if Y < 0 then ∅
      else (Finset.Icc (-(⌊Y⌋₊ : ℤ)) (⌊Y⌋₊ : ℤ)).filter fun a ↦ Int.gcd a q = 1 :=
  rfl

/-- When `Y < 0`, `Int.coprimeIccFinset q Y` is empty. -/
theorem coprimeIccFinset_eq_empty_of_lt_zero {q : ℕ} {Y : ℝ} (hY : Y < 0) :
    coprimeIccFinset q Y = ∅ := by
  simp only [coprimeIccFinset_def, hY, ↓reduceIte]

@[simp, grind =]
theorem mem_coprimeIccFinset_of_nonneg {q : ℕ} {Y : ℝ} (hY : 0 ≤ Y) {a : ℤ} :
    a ∈ coprimeIccFinset q Y ↔ |(a : ℝ)| ≤ Y ∧ Int.gcd a q = 1 := by
  have hnot : ¬ Y < 0 := not_lt.mpr hY
  simp only [coprimeIccFinset_def, hnot, ↓reduceIte, Finset.mem_filter, Finset.mem_Icc]
  refine and_congr_left fun _ ↦ ?_
  have habs_int : (-(⌊Y⌋₊ : ℤ) ≤ a ∧ a ≤ (⌊Y⌋₊ : ℤ)) ↔ a.natAbs ≤ ⌊Y⌋₊ := by
    omega
  have hcast_abs : ((a.natAbs : ℕ) : ℝ) = |(a : ℝ)| := by
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a <;>
    · have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      simp [abs_of_nonneg hnn]
  rw [habs_int, Nat.le_floor_iff hY, hcast_abs]

/-- The number of integers `a ∈ [-Y, Y]` coprime to `q` (`0` when `Y < 0`). -/
noncomputable def coprimeIccCount (q : ℕ) (Y : ℝ) : ℕ :=
  (coprimeIccFinset q Y).card

/-- Definitional unfolding of `Int.coprimeIccCount`. -/
theorem coprimeIccCount_def (q : ℕ) (Y : ℝ) :
    coprimeIccCount q Y = (coprimeIccFinset q Y).card :=
  rfl

/-- When `Y < 0`, `Int.coprimeIccCount q Y = 0`. -/
theorem coprimeIccCount_eq_zero_of_lt_zero {q : ℕ} {Y : ℝ} (hY : Y < 0) :
    coprimeIccCount q Y = 0 := by
  rw [coprimeIccCount_def, coprimeIccFinset_eq_empty_of_lt_zero hY, Finset.card_empty]

private lemma indicator_gcd_eq_one_sum_moebius {q : ℕ} (hq : 1 ≤ q) (a : ℤ) :
    (if Int.gcd a q = 1 then (1 : ℝ) else 0) =
      ∑ d ∈ q.divisors, if (d : ℤ) ∣ a then (ArithmeticFunction.moebius d : ℝ) else 0 := by
  have hg_pos : 0 < Int.gcd a q := Nat.gcd_pos_of_pos_right a.natAbs hq
  have hmz : (∑ d ∈ (Int.gcd a q).divisors, (ArithmeticFunction.moebius d : ℤ)) =
      if Int.gcd a q = 1 then 1 else 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℤ ↦ f (Int.gcd a q))
      ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
    exact h
  have hmzR : (∑ d ∈ (Int.gcd a q).divisors, (ArithmeticFunction.moebius d : ℝ)) =
      if Int.gcd a q = 1 then 1 else 0 := by
    have hr := congrArg (Int.cast : ℤ → ℝ) hmz
    split_ifs at hr ⊢ <;> simpa using hr
  rw [← hmzR, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter]
  have hgcd_eq : Int.gcd a q = Nat.gcd a.natAbs q := by
    simp [Int.gcd]
  rw [hgcd_eq]
  refine ⟨fun ⟨hd_gcd, _⟩ ↦ ⟨⟨(Nat.dvd_gcd_iff.mp hd_gcd).2, by omega⟩,
    Int.ofNat_dvd_left.mpr (Nat.dvd_gcd_iff.mp hd_gcd).1⟩,
    fun ⟨⟨hd_q, _⟩, hd_a⟩ ↦ ⟨Nat.dvd_gcd (Int.ofNat_dvd_left.mp hd_a) hd_q, hg_pos.ne'⟩⟩

private lemma card_filter_symm_Icc_dvd (M : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ((Finset.Icc (-(M : ℤ)) (M : ℤ)).filter fun a : ℤ ↦ (d : ℤ) ∣ a).card =
      2 * (M / d) + 1 := by
  let K : ℕ := M / d
  have hbij : ((Finset.Icc (-(M : ℤ)) (M : ℤ)).filter fun a : ℤ ↦ (d : ℤ) ∣ a).card =
      (Finset.Icc (-(K : ℤ)) (K : ℤ)).card := by
    refine Finset.card_bij (fun a _ ↦ a / (d : ℤ)) ?_ ?_ ?_
    · intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haI, k, rfl⟩
      rcases Finset.mem_Icc.mp haI with ⟨hlo, hhi⟩
      have hd_ne : (d : ℤ) ≠ 0 := by omega
      rw [Int.mul_ediv_cancel_left k hd_ne]
      have hnat : k.natAbs ≤ K := by
        refine (Nat.le_div_iff_mul_le hd).mpr ?_
        have hmul_abs : k.natAbs * d ≤ M := by
          have : ((d : ℤ) * k).natAbs ≤ M := by omega
          rwa [Int.natAbs_mul, Int.natAbs_natCast, mul_comm] at this
        exact hmul_abs
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a₁ ha₁ a₂ ha₂ hdiv
      have hd₁ : (d : ℤ) ∣ a₁ := (Finset.mem_filter.mp ha₁).2
      have hd₂ : (d : ℤ) ∣ a₂ := (Finset.mem_filter.mp ha₂).2
      rw [← Int.ediv_mul_cancel hd₁, hdiv, Int.ediv_mul_cancel hd₂]
    · intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hlo, hhi⟩
      have hd_ne : (d : ℤ) ≠ 0 := by omega
      have hnat : k.natAbs * d ≤ M := by
        have hkK : k.natAbs ≤ K := by omega
        exact (Nat.le_div_iff_mul_le hd).mp hkK
      have hprod : ((d : ℤ) * k).natAbs ≤ M := by
        rwa [Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
      refine ⟨(d : ℤ) * k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        dvd_mul_right (d : ℤ) k⟩, Int.mul_ediv_cancel_left k hd_ne⟩
  rw [hbij, Int.card_Icc]
  omega

private lemma abs_two_mul_div_add_one_sub_le {Y : ℝ} (hY : 0 ≤ Y) {d : ℕ} (hd : 1 ≤ d) :
    |((2 * (⌊Y⌋₊ / d) + 1 : ℕ) : ℝ) - 2 * Y / (d : ℝ)| ≤ 1 := by
  set K : ℕ := ⌊Y⌋₊ / d
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hlo : (K : ℝ) ≤ Y / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos]
    calc (K : ℝ) * (d : ℝ) = ((K * d : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (⌊Y⌋₊ : ℝ) := by exact_mod_cast Nat.div_mul_le_self ⌊Y⌋₊ d
      _ ≤ Y := Nat.floor_le hY
  have hhi : Y / (d : ℝ) < (K : ℝ) + 1 := by
    by_contra hge
    push Not at hge
    have hmul : (((K + 1) * d : ℕ) : ℝ) ≤ Y := by
      have h1 := (le_div_iff₀ hd_pos).mp hge
      push_cast
      linarith
    have hfl : (K + 1) * d ≤ ⌊Y⌋₊ := Nat.le_floor hmul
    have hdiv : K + 1 ≤ ⌊Y⌋₊ / d := (Nat.le_div_iff_mul_le hd).mpr hfl
    omega
  have hcast : ((2 * K + 1 : ℕ) : ℝ) = 2 * (K : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  have h2 : 2 * (Y / (d : ℝ)) = 2 * Y / (d : ℝ) := by ring
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma prime_mem_of_dvd_prod {s : Finset ℕ} (hs : ∀ r ∈ s, r.Prime) {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ ∏ r ∈ s, r) : p ∈ s := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty] at hdvd
    exact absurd (Nat.dvd_one.mp hdvd) hp.ne_one
  | @insert q t hq ih =>
    rw [Finset.prod_insert hq] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpq | hpt
    · have hqp : q.Prime := hs q (Finset.mem_insert_self q t)
      exact ((Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq) ▸ Finset.mem_insert_self q t
    · exact Finset.mem_insert_of_mem (ih (fun r hr ↦ hs r (Finset.mem_insert_of_mem hr)) hpt)

private lemma squarefree_prod_of_forall_prime {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert p t hp ih =>
    have hp_prime : p.Prime := hs p (Finset.mem_insert_self p t)
    have ht_prime : ∀ r ∈ t, r.Prime := fun r hr ↦ hs r (Finset.mem_insert_of_mem hr)
    rw [Finset.prod_insert hp, Nat.squarefree_mul_iff]
    exact ⟨hp_prime.coprime_iff_not_dvd.mpr fun hdvd ↦
      hp (prime_mem_of_dvd_prod ht_prime hp_prime hdvd), hp_prime.squarefree, ih ht_prime⟩

private lemma sum_divisors_abs_moebius_eq {q : ℕ} (hq : 1 ≤ q) :
    ∑ d ∈ q.divisors, |(ArithmeticFunction.moebius d : ℝ)| =
      (2 : ℝ) ^ q.primeFactors.card := by
  have habs : ∀ d ∈ q.divisors,
      |(ArithmeticFunction.moebius d : ℝ)| = if Squarefree d then 1 else 0 := by
    intro d _
    by_cases hd : Squarefree d
    · simp only [hd, ↓reduceIte, ArithmeticFunction.moebius_apply_of_squarefree]
      norm_cast
      simp [abs_pow]
    · simp only [hd, ↓reduceIte, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hd,
        Int.cast_zero, abs_zero]
  rw [Finset.sum_congr rfl habs, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : (q.divisors.filter Squarefree).card = q.primeFactors.powerset.card := by
    symm
    refine Finset.card_bij (fun s _ ↦ ∏ p ∈ s, p) ?_ ?_ ?_
    · intro s hs
      have hsub : s ⊆ q.primeFactors := Finset.mem_powerset.mp hs
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, by omega⟩,
        squarefree_prod_of_forall_prime fun p hp ↦ Nat.prime_of_mem_primeFactors (hsub hp)⟩
      exact (Finset.prod_dvd_prod_of_subset s q.primeFactors id hsub).trans
        (Nat.prod_primeFactors_dvd q)
    · intro s₁ hs₁ s₂ hs₂ heq
      have hsub₁ : s₁ ⊆ q.primeFactors := Finset.mem_powerset.mp hs₁
      have hsub₂ : s₂ ⊆ q.primeFactors := Finset.mem_powerset.mp hs₂
      have hp₁ : (∏ p ∈ s₁, p).primeFactors = s₁ :=
        Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors (hsub₁ hp)
      have hp₂ : (∏ p ∈ s₂, p).primeFactors = s₂ :=
        Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors (hsub₂ hp)
      rw [← hp₁, ← hp₂, heq]
    · intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hd_mem, hd_sq⟩
      have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors hd_mem
      refine ⟨d.primeFactors,
        Finset.mem_powerset.mpr (Nat.primeFactors_mono hd_dvd (by omega)),
        Nat.prod_primeFactors_of_squarefree hd_sq⟩
  rw [hcard, Finset.card_powerset]
  push_cast
  rfl

/-- Explicit Möbius-inversion asymptotic for the number of coprime integers in `[-Y, Y]`:
for every `q ≥ 1` and `0 ≤ Y`,
`|(coprimeIccCount q Y : ℝ) - 2 * Y * (q.totient : ℝ) / (q : ℝ)| ≤ 2 ^ q.primeFactors.card`. -/
theorem abs_coprimeIccCount_sub_le {q : ℕ} (hq : 1 ≤ q) {Y : ℝ} (hY : 0 ≤ Y) :
    |(coprimeIccCount q Y : ℝ) - 2 * Y * (q.totient : ℝ) / (q : ℝ)| ≤
      (2 : ℝ) ^ q.primeFactors.card := by
  let I : Finset ℤ := Finset.Icc (-(⌊Y⌋₊ : ℤ)) (⌊Y⌋₊ : ℤ)
  have hcount : (coprimeIccCount q Y : ℝ) =
      ∑ d ∈ q.divisors,
        (ArithmeticFunction.moebius d : ℝ) * ((2 * (⌊Y⌋₊ / d) + 1 : ℕ) : ℝ) := by
    have hnot : ¬ Y < 0 := not_lt.mpr hY
    simp only [coprimeIccCount_def, coprimeIccFinset_def, hnot, ↓reduceIte]
    have hsum1 : ((I.filter fun a ↦ Int.gcd a q = 1).card : ℝ) =
        ∑ a ∈ I, if Int.gcd a q = 1 then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum1]
    calc ∑ a ∈ I, (if Int.gcd a q = 1 then (1 : ℝ) else 0)
        = ∑ a ∈ I, ∑ d ∈ q.divisors,
            if (d : ℤ) ∣ a then (ArithmeticFunction.moebius d : ℝ) else 0 :=
          Finset.sum_congr rfl fun a _ ↦ indicator_gcd_eq_one_sum_moebius hq a
      _ = ∑ d ∈ q.divisors, ∑ a ∈ I,
            if (d : ℤ) ∣ a then (ArithmeticFunction.moebius d : ℝ) else 0 :=
          Finset.sum_comm
      _ = ∑ d ∈ q.divisors,
            (ArithmeticFunction.moebius d : ℝ) * ((2 * (⌊Y⌋₊ / d) + 1 : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
            card_filter_symm_Icc_dvd ⌊Y⌋₊ hd1, mul_comm]
  have hmain : 2 * Y * (q.totient : ℝ) / (q : ℝ) =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) * (2 * Y / (d : ℝ)) := by
    have hmul : 2 * Y * (q.totient : ℝ) / (q : ℝ) = 2 * Y * ((q.totient : ℝ) / (q : ℝ)) :=
      mul_div_assoc (2 * Y) _ _
    rw [hmul, totient_div_eq_sum_divisors_moebius_div hq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    ring
  rw [hcount, hmain, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← sum_divisors_abs_moebius_eq hq]
  refine Finset.sum_le_sum fun d hd ↦ ?_
  have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
  have hsub : (ArithmeticFunction.moebius d : ℝ) * ((2 * (⌊Y⌋₊ / d) + 1 : ℕ) : ℝ) -
        (ArithmeticFunction.moebius d : ℝ) * (2 * Y / (d : ℝ)) =
      (ArithmeticFunction.moebius d : ℝ) *
        (((2 * (⌊Y⌋₊ / d) + 1 : ℕ) : ℝ) - 2 * Y / (d : ℝ)) := by ring
  rw [hsub, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_two_mul_div_add_one_sub_le hY hd1)

/-- Concrete evaluation witness: the integers in `[-3, 3]` coprime to `6` are `-1` and `1`,
so `coprimeIccCount 6 3 = 2`. -/
theorem coprimeIccCount_six_three : coprimeIccCount 6 3 = 2 := by
  have hnot : ¬ (3 : ℝ) < 0 := by norm_num
  simp only [coprimeIccCount_def, coprimeIccFinset_def, hnot, ↓reduceIte]
  have hfl : ⌊(3 : ℝ)⌋₊ = 3 := by norm_num
  rw [hfl]
  decide

end CoprimeIcc

/-! ### Divisor-Count, Prime-Factor, and Reciprocal-Divisor Bounds -/

section DivisorEstimates

/-- For every integer `n ≥ 1`, the number of subsets of distinct prime factors of `n` is at most
the number of positive divisors of `n`: `2 ^ ω(n) ≤ d(n)`. -/
theorem two_pow_card_primeFactors_le_card_divisors {n : ℕ} (hn : 1 ≤ n) :
    2 ^ n.primeFactors.card ≤ n.divisors.card := by
  rw [← Finset.card_powerset]
  refine Finset.card_le_card_of_injOn (fun s ↦ ∏ p ∈ s, p)
    (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ heq ↦ ?_)
  · rw [Finset.mem_coe, Finset.mem_powerset] at hs
    rw [Finset.mem_coe, Nat.mem_divisors]
    exact ⟨(Finset.prod_dvd_prod_of_subset s n.primeFactors id hs).trans
      (Nat.prod_primeFactors_dvd n), by omega⟩
  · rw [Finset.mem_coe, Finset.mem_powerset] at hs₁ hs₂
    dsimp only at heq
    have hp₁ : (∏ p ∈ s₁, p).primeFactors = s₁ :=
      Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors (hs₁ hp)
    have hp₂ : (∏ p ∈ s₂, p).primeFactors = s₂ :=
      Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors (hs₂ hp)
    rw [← hp₁, ← hp₂, heq]

/-- Cumulative divisor-count bound over `Finset.Icc 1 N`: for every `N ≥ 1`,
`∑ n ∈ Finset.Icc 1 N, d(n) ≤ N * (1 + log N)`. -/
theorem sum_Icc_card_divisors_le {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ)) ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) := by
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hexpand : (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ)) =
      ∑ d ∈ Finset.Icc 1 N, ((N / d : ℕ) : ℝ) := by
    calc (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ))
        = ∑ n ∈ Finset.Icc 1 N, ∑ _d ∈ n.divisors, (1 : ℝ) := by simp
      _ = ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) * ((N / d : ℕ) : ℝ) :=
          sum_Icc_sum_divisors_eq N fun _ ↦ (1 : ℝ)
      _ = ∑ d ∈ Finset.Icc 1 N, ((N / d : ℕ) : ℝ) := by simp
  rw [hexpand]
  calc ∑ d ∈ Finset.Icc 1 N, ((N / d : ℕ) : ℝ)
      ≤ ∑ d ∈ Finset.Icc 1 N, (N : ℝ) * (d : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
        rw [← div_eq_mul_inv, le_div_iff₀ hd_pos]
        exact_mod_cast Nat.div_mul_le_self N d
    _ = (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, (d : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_Icc_inv_le_one_add_log hN) hN_nonneg

/-- Real-cutoff cumulative divisor-count bound valid for all `0 ≤ Y`:
`∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, d(n) ≤ Y * (1 + log (max 1 Y))`. -/
theorem sum_Icc_natFloor_card_divisors_le {Y : ℝ} (hY : 0 ≤ Y) :
    (∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (n.divisors.card : ℝ)) ≤ Y * (1 + Real.log (max 1 Y)) := by
  rcases le_or_gt 1 Y with h1 | hlt1
  · have hfl1 : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by exact_mod_cast h1)
    have hfl_pos : (0 : ℝ) < (⌊Y⌋₊ : ℝ) := Nat.cast_pos.mpr hfl1
    have hfl_le : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le hY
    have hlog_nonneg : 0 ≤ Real.log (⌊Y⌋₊ : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hfl1)
    have hlog_le : Real.log (⌊Y⌋₊ : ℝ) ≤ Real.log Y := Real.log_le_log hfl_pos hfl_le
    rw [max_eq_right h1]
    calc (∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (n.divisors.card : ℝ))
        ≤ (⌊Y⌋₊ : ℝ) * (1 + Real.log (⌊Y⌋₊ : ℝ)) := sum_Icc_card_divisors_le hfl1
      _ ≤ Y * (1 + Real.log Y) :=
          mul_le_mul hfl_le (by linarith) (by linarith) hY
  · rw [Nat.floor_eq_zero.mpr hlt1, max_eq_left hlt1.le, Real.log_one, add_zero, mul_one]
    simpa using hY

/-- Cumulative bound on `2 ^ ω(n)` over `Finset.Icc 1 N`: for every `N ≥ 1`,
`∑ n ∈ Finset.Icc 1 N, 2 ^ ω(n) ≤ N * (1 + log N)`. -/
theorem sum_Icc_two_pow_card_primeFactors_le {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (2 : ℝ) ^ n.primeFactors.card) ≤
      (N : ℝ) * (1 + Real.log (N : ℝ)) := by
  refine (Finset.sum_le_sum fun n hn ↦ ?_).trans (sum_Icc_card_divisors_le hN)
  exact_mod_cast two_pow_card_primeFactors_le_card_divisors (Finset.mem_Icc.mp hn).1

/-- Real-cutoff cumulative bound on `2 ^ ω(n)` valid for all `0 ≤ Y`:
`∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, 2 ^ ω(n) ≤ Y * (1 + log (max 1 Y))`. -/
theorem sum_Icc_natFloor_two_pow_card_primeFactors_le {Y : ℝ} (hY : 0 ≤ Y) :
    (∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (2 : ℝ) ^ n.primeFactors.card) ≤
      Y * (1 + Real.log (max 1 Y)) := by
  refine (Finset.sum_le_sum fun n hn ↦ ?_).trans (sum_Icc_natFloor_card_divisors_le hY)
  exact_mod_cast two_pow_card_primeFactors_le_card_divisors (Finset.mem_Icc.mp hn).1

/-- Pointwise bound `Nat.reciprocalDivisorSum n ≤ n.divisors.card` for all `n : ℕ`. -/
theorem reciprocalDivisorSum_le_card_divisors (n : ℕ) :
    Nat.reciprocalDivisorSum n ≤ (n.divisors.card : ℝ) := by
  rw [Nat.reciprocalDivisorSum_def]
  calc ∑ d ∈ n.divisors, (d : ℝ)⁻¹
      ≤ ∑ _d ∈ n.divisors, (1 : ℝ) := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
        exact inv_le_one_of_one_le₀ hd1
    _ = (n.divisors.card : ℝ) := by simp

/-- Logarithmic upper bound `Nat.reciprocalDivisorSum n ≤ 1 + log n` for every `n ≥ 1`. -/
theorem reciprocalDivisorSum_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    Nat.reciprocalDivisorSum n ≤ 1 + Real.log (n : ℝ) := by
  rw [Nat.reciprocalDivisorSum_def]
  have hsub : n.divisors ⊆ Finset.Icc 1 n := fun d hd ↦
    Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
    (sum_Icc_inv_le_one_add_log hn)

/-- Elementary square-root divisor bound `n.divisors.card ≤ 2 * √n` for every `n : ℕ`
(including `n = 0`, where both sides vanish). -/
theorem card_divisors_le_two_mul_sqrt (n : ℕ) :
    (n.divisors.card : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · let s : ℕ := n.sqrt
    have hsplit : n.divisors.card =
        (n.divisors.filter (· ≤ s)).card + (n.divisors.filter fun d ↦ ¬ d ≤ s).card :=
      (Finset.card_filter_add_card_filter_not (· ≤ s)).symm
    have hlow : (n.divisors.filter (· ≤ s)).card ≤ s := by
      have hsub : n.divisors.filter (· ≤ s) ⊆ Finset.Icc 1 s := fun d hd ↦ by
        rcases Finset.mem_filter.mp hd with ⟨hd_div, hds⟩
        exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd_div, hds⟩
      simpa using Finset.card_le_card hsub
    have hhigh : (n.divisors.filter fun d ↦ ¬ d ≤ s).card ≤ s := by
      have hinj : (n.divisors.filter fun d ↦ ¬ d ≤ s).card ≤ (Finset.Icc 1 s).card := by
        refine Finset.card_le_card_of_injOn (fun d ↦ n / d)
          (fun d hd ↦ ?_) (fun d₁ hd₁ d₂ hd₂ heq ↦ ?_)
        · rw [Finset.mem_coe, Finset.mem_filter] at hd
          rcases hd with ⟨hd_mem, hgt⟩
          have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd_mem
          have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd_mem
          have hq_pos : 1 ≤ n / d := Nat.div_pos (Nat.divisor_le hd_mem) hd_pos
          have hq_le : n / d ≤ s := by
            by_contra hq_gt
            have h1 : s + 1 ≤ d := by omega
            have h2 : s + 1 ≤ n / d := by omega
            have hmul : (s + 1) * (s + 1) ≤ n :=
              (Nat.mul_le_mul h1 h2).trans_eq (Nat.mul_div_cancel' hd_dvd)
            exact absurd hmul (not_le.mpr (Nat.lt_succ_sqrt n))
          exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩)
        · rw [Finset.mem_coe, Finset.mem_filter] at hd₁ hd₂
          dsimp only at heq
          have hdvd₁ : d₁ ∣ n := Nat.dvd_of_mem_divisors hd₁.1
          have hdvd₂ : d₂ ∣ n := Nat.dvd_of_mem_divisors hd₂.1
          rw [← Nat.div_div_self hdvd₁ hn0, heq, Nat.div_div_self hdvd₂ hn0]
      simpa using hinj
    have hnat : n.divisors.card ≤ 2 * s := by omega
    have hs_le : (s : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg s)]
      refine Real.sqrt_le_sqrt ?_
      have hsq : s * s ≤ n := Nat.sqrt_le n
      exact_mod_cast (by simpa [sq] using hsq : s ^ 2 ≤ n)
    calc (n.divisors.card : ℝ)
        ≤ ((2 * s : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = 2 * (s : ℝ) := by push_cast; rfl
      _ ≤ 2 * Real.sqrt (n : ℝ) := by linarith

/-- For every `ε > 0`, the Dirichlet series `∑' d : ℕ, d.divisors.card / d ^ (1 + ε)` is
summable. -/
theorem summable_card_divisors_div_rpow {ε : ℝ} (hε : 0 < ε) :
    Summable fun d : ℕ ↦ (d.divisors.card : ℝ) / (d : ℝ) ^ (1 + ε) := by
  obtain ⟨C, hC_pos, hC⟩ := TauCeti.exists_pos_card_divisors_le_rpow (half_pos hε)
  have hp : Summable fun d : ℕ ↦ C * ((d : ℝ) ^ (1 + ε / 2))⁻¹ :=
    (Real.summable_nat_rpow_inv.mpr (by linarith)).mul_left C
  refine Summable.of_nonneg_of_le (fun d ↦ by positivity) (fun d ↦ ?_) hp
  rcases eq_or_ne d 0 with rfl | hd0
  · simp [Real.zero_rpow (by linarith : 1 + ε / 2 ≠ 0)]
  · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
    calc (d.divisors.card : ℝ) / (d : ℝ) ^ (1 + ε)
        ≤ (C * (d : ℝ) ^ (ε / 2)) / (d : ℝ) ^ (1 + ε) :=
          div_le_div_of_nonneg_right (hC d) (by positivity)
      _ = C * ((d : ℝ) ^ (ε / 2) * (d : ℝ) ^ (-(1 + ε))) := by
          rw [div_eq_mul_inv, mul_assoc, Real.rpow_neg hd_pos.le]
      _ = C * ((d : ℝ) ^ (1 + ε / 2))⁻¹ := by
          rw [← Real.rpow_add hd_pos, ← Real.rpow_neg hd_pos.le]
          congr 2
          ring

/-- For every `ε > 0`, there exists `C > 0` uniformly bounding
`∑ d ∈ n.divisors, d.divisors.card / d ^ (1 + ε) ≤ C` for all `n : ℕ`. -/
theorem exists_sum_divisors_card_div_rpow_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ n : ℕ,
      ∑ d ∈ n.divisors, (d.divisors.card : ℝ) / (d : ℝ) ^ (1 + ε) ≤ C := by
  let f : ℕ → ℝ := fun d ↦ (d.divisors.card : ℝ) / (d : ℝ) ^ (1 + ε)
  have hf : Summable f := summable_card_divisors_div_rpow hε
  have hf_nonneg : ∀ d : ℕ, 0 ≤ f d := fun d ↦ by dsimp [f]; positivity
  have h1_le : 1 ≤ ∑' d : ℕ, f d := by
    have h1 : f 1 = 1 := by simp [f]
    linarith [hf.le_tsum 1 fun d _ ↦ hf_nonneg d]
  exact ⟨∑' d : ℕ, f d, by linarith, fun n ↦ hf.sum_le_tsum n.divisors fun d _ ↦ hf_nonneg d⟩

end DivisorEstimates

end Papers.arxiv_2509_16890
