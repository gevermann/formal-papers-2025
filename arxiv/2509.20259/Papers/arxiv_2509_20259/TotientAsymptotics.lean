module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jonathan Chapman and Akshat Mudgal, "Counting 2 x 2 integer matrices with a given determinant",
   arXiv:2509.20259, https://arxiv.org/abs/2509.20259. Original paper copyright (c) 2026
   Jonathan Chapman and Akshat Mudgal, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Totient

import PaperLib.NumberTheory.ArithmeticFunction.TotientSum
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.ZetaValues

/-!
# Counting $2 \times 2$ Integer Matrices with a Given Determinant: Weighted Totient Asymptotics

This module formalises Abel partial summation and the asymptotic partial sum estimates for
weighted Euler totient sums used in Chapman and Mudgal (`arXiv:2509.20259`), proved under standard
Lean axioms:

1. **Abel partial summation**: finite summation by parts on `[1, M]` (`sum_Icc_mul_abel`).
2. **Reciprocal totient sum**: $\sum_{1 \le u \le M} \varphi(u) / u = (6/\pi^2) M + O(\log(M + 2))$
   (`exists_abs_sum_totient_div_sub_le`).
3. **Quadratic weighted totient sum**:
   $\sum_{1 \le u \le M} \varphi(u) / u^2 = (6/\pi^2) \log M + O(1)$
   (`exists_abs_sum_totient_div_sq_sub_le`).
-/

@[expose] public section

namespace Papers.arxiv_2509_20259

/-! ### Abel Summation and Asymptotic Weighted Totient Sums -/

private lemma cast_totient_div_eq_sum_moebius {q : ℕ} (hq : 1 ≤ q) :
    (q.totient : ℝ) / (q : ℝ) =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (q.totient : ℤ) =
      ∑ x ∈ q.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 * (x.2 : ℤ) :=
    Nat.cast_totient_eq_sum_moebius q
  have h2 : (q.totient : ℝ) =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) * ((q / d : ℕ) : ℝ) := by
    have hr : (q.totient : ℝ) =
        ∑ x ∈ q.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℝ) * (x.2 : ℝ) := by
      exact_mod_cast h1
    rw [hr]
    exact Nat.sum_divisorsAntidiagonal
      (fun d k ↦ (ArithmeticFunction.moebius d : ℝ) * (k : ℝ))
  rw [h2, Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd_ne]
  field_simp [hq_ne, hd_ne]

private lemma sum_Icc_mul_abel (a b : ℕ → ℝ) (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, a n * b n) =
      (∑ k ∈ Finset.Icc 1 M, a k) * b M +
        ∑ n ∈ Finset.Icc 1 (M - 1), (∑ k ∈ Finset.Icc 1 n, a k) * (b n - b (n + 1)) := by
  induction M with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1 + 1),
        Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1),
        Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1),
        Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      ring

private lemma abs_sum_moebius_div_sq_sub_le {M : ℕ} (hM : 1 ≤ M) :
    |∑ d ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 -
        6 / Real.pi ^ 2| ≤ (M : ℝ)⁻¹ := by
  have hnorm : Summable fun n : ℕ ↦ ‖(ArithmeticFunction.moebius n : ℝ) / (n : ℝ) ^ 2‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hasSum_zeta_two.summable
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
  have hsplit := hnorm.of_norm.sum_add_tsum_nat_add (M + 1)
  have hset : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hset, Finset.sum_insert (by simp), ArithmeticFunction.tsum_moebius_div_sq] at hsplit
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
    zero_add] at hsplit
  have hdiff : ∑ d ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 -
        6 / Real.pi ^ 2 =
      -∑' k : ℕ, (ArithmeticFunction.moebius (k + (M + 1)) : ℝ) /
        ((k + (M + 1) : ℕ) : ℝ) ^ 2 := by linarith
  rw [hdiff, abs_neg]
  have hnorm_tail := (summable_nat_add_iff (M + 1)).mpr hnorm
  have hbound : ‖∑' k : ℕ, (ArithmeticFunction.moebius (k + (M + 1)) : ℝ) /
        ((k + (M + 1) : ℕ) : ℝ) ^ 2‖ ≤
      ∑' k : ℕ, ‖(ArithmeticFunction.moebius (k + (M + 1)) : ℝ) /
        ((k + (M + 1) : ℕ) : ℝ) ^ 2‖ := norm_tsum_le_tsum_norm hnorm_tail
  rw [Real.norm_eq_abs] at hbound
  refine hbound.trans ?_
  have htel : HasSum (fun k : ℕ ↦ ((M + k : ℕ) : ℝ)⁻¹ - ((M + k + 1 : ℕ) : ℝ)⁻¹)
      ((M : ℝ)⁻¹) := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ ?_) _).mpr ?_
    · exact sub_nonneg.mpr (inv_anti₀ (by positivity) (by exact_mod_cast Nat.le_succ (M + k)))
    · have hpart : ∀ n : ℕ,
          (∑ k ∈ Finset.range n, (((M + k : ℕ) : ℝ)⁻¹ - ((M + k + 1 : ℕ) : ℝ)⁻¹)) =
            (M : ℝ)⁻¹ - ((M + n : ℕ) : ℝ)⁻¹ := by
        intro n; induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, ih]; simp [Nat.cast_add]; ring
      simp_rw [hpart]
      have ht : Filter.Tendsto (fun n : ℕ ↦ ((M + n : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
        simpa only [Nat.cast_add] using
          Filter.tendsto_atTop_add_const_left Filter.atTop (M : ℝ) tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp ht)
  rw [← htel.tsum_eq]
  refine Summable.tsum_le_tsum (fun k ↦ ?_) hnorm_tail htel.summable
  rw [Real.norm_eq_abs, abs_div, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (k + (M + 1)) : (0 : ℝ) ≤ ((k + (M + 1) : ℕ) : ℝ))]
  have hmu : |(ArithmeticFunction.moebius (k + (M + 1)) : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k + (M + 1))
  have hpos1 : (0 : ℝ) < ((M + k : ℕ) : ℝ) := by positivity
  have hpos2 : (0 : ℝ) < ((M + k + 1 : ℕ) : ℝ) := by positivity
  have hden : ((M + k : ℕ) : ℝ) * ((M + k + 1 : ℕ) : ℝ) ≤ ((k + (M + 1) : ℕ) : ℝ) ^ 2 := by
    have h1 : ((M + k : ℕ) : ℝ) ≤ ((k + (M + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : M + k ≤ k + (M + 1))
    have h2 : ((M + k + 1 : ℕ) : ℝ) ≤ ((k + (M + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : M + k + 1 ≤ k + (M + 1))
    nlinarith
  calc |(ArithmeticFunction.moebius (k + (M + 1)) : ℝ)| / ((k + (M + 1) : ℕ) : ℝ) ^ 2
      ≤ 1 / ((k + (M + 1) : ℕ) : ℝ) ^ 2 := div_le_div_of_nonneg_right hmu (by positivity)
    _ ≤ 1 / (((M + k : ℕ) : ℝ) * ((M + k + 1 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left zero_le_one (mul_pos hpos1 hpos2) hden
    _ = ((M + k : ℕ) : ℝ)⁻¹ - ((M + k + 1 : ℕ) : ℝ)⁻¹ := by
        have ha : ((M + k : ℕ) : ℝ) ≠ 0 := hpos1.ne'
        have hb : ((M + k + 1 : ℕ) : ℝ) ≠ 0 := hpos2.ne'
        field_simp [ha, hb]; push_cast; ring

private lemma sum_totient_div_eq_sum_moebius (M : ℕ) :
    ∑ u ∈ Finset.Icc 1 M, (u.totient : ℝ) / (u : ℝ) =
      ∑ d ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) * ((M / d : ℕ) : ℝ) := by
  rw [Finset.sum_congr rfl fun u hu ↦ cast_totient_div_eq_sum_moebius (Finset.mem_Icc.mp hu).1]
  let S := Finset.Icc 1 M
  have lhs_eq : (∑ u ∈ S, ∑ d ∈ u.divisors, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) =
      ∑ p ∈ S.sigma fun u ↦ u.divisors, (ArithmeticFunction.moebius p.2 : ℝ) / (p.2 : ℝ) :=
    Finset.sum_sigma' S (fun u ↦ u.divisors)
      (fun _ d ↦ (ArithmeticFunction.moebius d : ℝ) / (d : ℝ))
  have rhs_eq : (∑ d ∈ S, ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) * ((M / d : ℕ) : ℝ)) =
      ∑ p ∈ S.sigma fun d ↦ Finset.Icc 1 (M / d),
        (ArithmeticFunction.moebius p.1 : ℝ) / (p.1 : ℝ) := by
    have hmul : ∀ d ∈ S, ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) * ((M / d : ℕ) : ℝ) =
        ∑ _m ∈ Finset.Icc 1 (M / d), (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) := by
      intro d _; rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl hmul]
    exact Finset.sum_sigma' S (fun d ↦ Finset.Icc 1 (M / d))
      (fun d _ ↦ (ArithmeticFunction.moebius d : ℝ) / (d : ℝ))
  rw [lhs_eq, rhs_eq]
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors, S] at hp ⊢
    rcases hp with ⟨⟨_, huM⟩, ⟨hdu, _⟩⟩
    have hd_pos : 0 < p.2 := Nat.pos_of_dvd_of_pos hdu (by omega)
    refine ⟨⟨hd_pos, (Nat.le_of_dvd (by omega) hdu).trans huM⟩,
      Nat.div_pos (Nat.le_of_dvd (by omega) hdu) hd_pos, Nat.div_le_div_right huM⟩
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [Finset.mem_sigma, Nat.mem_divisors, S] at hp₁ hp₂
    have hd : p₁.2 = p₂.2 := congrArg Sigma.fst h
    have hq : p₁.1 / p₁.2 = p₂.1 / p₂.2 := by simpa [hd] using (Sigma.ext_iff.mp h).2
    have hu : p₁.1 = p₂.1 := by
      rw [← Nat.mul_div_cancel' hp₁.2.1, ← Nat.mul_div_cancel' hp₂.2.1, hq, hd]
    exact Sigma.ext hu (heq_of_eq hd)
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_Icc, S] at hq
    rcases hq with ⟨⟨hd1, _⟩, ⟨hm1, hmM⟩⟩
    refine ⟨⟨q.1 * q.2, q.1⟩, ?_, Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left q.2 hd1))⟩
    have hmulM : q.1 * q.2 ≤ M :=
      ((Nat.le_div_iff_mul_le hd1).mp hmM).trans' (by rw [mul_comm])
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1 hm1, hmulM⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right q.1 q.2, (Nat.mul_pos hd1 hm1).ne'⟩⟩
  · intro _ _; rfl

/-- Asymptotic formula for `∑_{1 ≤ u ≤ M} φ(u) / u`: there exists `C > 0` such that
`|∑_{1 ≤ u ≤ M} φ(u)/u - (6/π²) M| ≤ C log(M + 2)` for all `M ≥ 1`. -/
theorem exists_abs_sum_totient_div_sub_le :
    ∃ C > 0, ∀ M : ℕ, 1 ≤ M →
      |∑ u ∈ Finset.Icc 1 M, (u.totient : ℝ) / (u : ℝ) - (6 / Real.pi ^ 2) * (M : ℝ)| ≤
        C * Real.log ((M : ℝ) + 2) := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨2 / Real.log 3 + 1, by positivity, fun M hM ↦ ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hlogM3 : Real.log 3 ≤ Real.log ((M : ℝ) + 2) :=
    Real.log_le_log (by norm_num) (by linarith [(by exact_mod_cast hM : (1 : ℝ) ≤ (M : ℝ))])
  have h1_le : 1 ≤ Real.log ((M : ℝ) + 2) / Real.log 3 := (one_le_div hlog3).mpr hlogM3
  have hdecomp : ∑ u ∈ Finset.Icc 1 M, (u.totient : ℝ) / (u : ℝ) - (6 / Real.pi ^ 2) * (M : ℝ) =
      (M : ℝ) * (∑ d ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 -
        6 / Real.pi ^ 2) +
      ∑ d ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) *
        (((M / d : ℕ) : ℝ) - (M : ℝ) / (d : ℝ)) := by
    rw [sum_totient_div_eq_sum_moebius]
    have hsum1 : (M : ℝ) * ∑ d ∈ Finset.Icc 1 M,
          (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 =
        ∑ d ∈ Finset.Icc 1 M,
          ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) * ((M : ℝ) / (d : ℝ)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ ↦ by ring
    rw [mul_sub, hsum1, sub_add_eq_add_sub, ← Finset.sum_add_distrib]
    have hsplit : ∑ d ∈ Finset.Icc 1 M,
        (((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) * ((M : ℝ) / (d : ℝ)) +
          ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) *
            (((M / d : ℕ) : ℝ) - (M : ℝ) / (d : ℝ))) =
        ∑ d ∈ Finset.Icc 1 M,
          ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) * ((M / d : ℕ) : ℝ) :=
      Finset.sum_congr rfl fun d _ ↦ by ring
    rw [hsplit]; ring
  rw [hdecomp]
  have hterm1 : |(M : ℝ) * (∑ d ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 -
      6 / Real.pi ^ 2)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hM_pos.le]
    calc (M : ℝ) * |∑ d ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 -
          6 / Real.pi ^ 2|
        ≤ (M : ℝ) * (M : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (abs_sum_moebius_div_sq_sub_le hM) hM_pos.le
      _ = 1 := mul_inv_cancel₀ hM_pos.ne'
  have hterm2 : |∑ d ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) *
      (((M / d : ℕ) : ℝ) - (M : ℝ) / (d : ℝ))| ≤ 1 + Real.log ((M : ℝ) + 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ d ∈ Finset.Icc 1 M, |((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) *
            (((M / d : ℕ) : ℝ) - (M : ℝ) / (d : ℝ))|
        ≤ ∑ d ∈ Finset.Icc 1 M, (d : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
          rw [abs_mul, abs_div, abs_of_nonneg hd_pos.le]
          have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
          have hfrac : |((M / d : ℕ) : ℝ) - (M : ℝ) / (d : ℝ)| ≤ 1 := by
            rw [abs_le]
            have hle : ((M / d : ℕ) : ℝ) ≤ (M : ℝ) / (d : ℝ) := by
              rw [le_div_iff₀ hd_pos]; exact_mod_cast Nat.div_mul_le_self M d
            have hgt : (M : ℝ) / (d : ℝ) - 1 ≤ ((M / d : ℕ) : ℝ) := by
              rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
              have hlt : M < (M / d + 1) * d := by
                linarith [Nat.lt_div_mul_add (a := M) (b := d) hd1, Nat.add_one_mul (M / d) d]
              exact_mod_cast hlt.le
            exact ⟨by linarith, by linarith⟩
          calc |(ArithmeticFunction.moebius d : ℝ)| / (d : ℝ) *
                |((M / d : ℕ) : ℝ) - (M : ℝ) / (d : ℝ)|
              ≤ (1 / (d : ℝ)) * 1 := mul_le_mul
                (div_le_div_of_nonneg_right hmu hd_pos.le) hfrac (abs_nonneg _) (by positivity)
            _ = (d : ℝ)⁻¹ := by ring
      _ = (harmonic M : ℝ) := by rw [harmonic_eq_sum_Icc]; simp [Rat.cast_sum]
      _ ≤ 1 + Real.log (M : ℝ) := harmonic_le_one_add_log M
      _ ≤ 1 + Real.log ((M : ℝ) + 2) := by gcongr; linarith
  calc |(M : ℝ) * (∑ d ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 -
          6 / Real.pi ^ 2) +
        ∑ d ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) *
          (((M / d : ℕ) : ℝ) - (M : ℝ) / (d : ℝ))|
      ≤ |(M : ℝ) * (∑ d ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 -
          6 / Real.pi ^ 2)| +
        |∑ d ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) *
          (((M / d : ℕ) : ℝ) - (M : ℝ) / (d : ℝ))| := abs_add_le _ _
    _ ≤ 1 + (1 + Real.log ((M : ℝ) + 2)) := add_le_add hterm1 hterm2
    _ = 2 * 1 + Real.log ((M : ℝ) + 2) := by ring
    _ ≤ 2 * (Real.log ((M : ℝ) + 2) / Real.log 3) + Real.log ((M : ℝ) + 2) := by gcongr
    _ = (2 / Real.log 3 + 1) * Real.log ((M : ℝ) + 2) := by ring

private lemma sum_Icc_inv_sq_le_pi_sq_div_six (a b : ℕ) :
    ∑ k ∈ Finset.Icc a b, ((k : ℝ) ^ 2)⁻¹ ≤ Real.pi ^ 2 / 6 := by
  have hsub : Finset.Icc a b ⊆ Finset.range (b + 1) := by
    intro x hx; simp only [Finset.mem_Icc, Finset.mem_range] at hx ⊢; omega
  calc ∑ k ∈ Finset.Icc a b, ((k : ℝ) ^ 2)⁻¹
      ≤ ∑ k ∈ Finset.range (b + 1), ((k : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = ∑ k ∈ Finset.range (b + 1), 1 / (k : ℝ) ^ 2 := by simp only [one_div]
    _ ≤ ∑' k : ℕ, 1 / (k : ℝ) ^ 2 :=
        hasSum_zeta_two.summable.sum_le_tsum (Finset.range (b + 1)) (fun _ _ ↦ by positivity)
    _ = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq

private lemma sum_Icc_succ_inv_eq (M : ℕ) (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Icc 1 (M - 1), ((n + 1 : ℕ) : ℝ)⁻¹ = (harmonic M : ℝ) - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  have hbij : ∑ n ∈ Finset.Icc 1 m, ((n + 1 : ℕ) : ℝ)⁻¹ =
      ∑ k ∈ Finset.Icc 2 (m + 1), (k : ℝ)⁻¹ := by
    refine Finset.sum_bij (fun n _ ↦ n + 1)
      (fun n hn ↦ by simp only [Finset.mem_Icc] at hn ⊢; omega) (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ by
        simp only [Finset.mem_Icc] at hk
        exact ⟨k - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun _ _ ↦ rfl)
  have hsplit : ∑ k ∈ Finset.Icc 1 (m + 1), (k : ℝ)⁻¹ =
      1 + ∑ k ∈ Finset.Icc 2 (m + 1), (k : ℝ)⁻¹ := by
    have hset : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hset, Finset.sum_insert (by simp)]; simp
  have hH : (harmonic (m + 1) : ℝ) = ∑ k ∈ Finset.Icc 1 (m + 1), (k : ℝ)⁻¹ := by
    rw [harmonic_eq_sum_Icc]; simp [Rat.cast_sum]
  rw [hbij, hH, hsplit]; ring

private lemma sum_Icc_inv_sqrt_diff_le_one (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 (M - 1),
      ((Real.sqrt (n : ℝ))⁻¹ - (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹) ≤ 1 := by
  have htel : ∀ m : ℕ,
      ∑ n ∈ Finset.Icc 1 m, ((Real.sqrt (n : ℝ))⁻¹ - (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹) =
        1 - (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ := by
    intro m; induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; ring
  rw [htel (M - 1)]
  have hnonneg : 0 ≤ (Real.sqrt (((M - 1 + 1 : ℕ) : ℝ)))⁻¹ := by positivity
  linarith

private lemma sqrt_div_sq_le_six_inv_sqrt_diff {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (n : ℝ) / (n : ℝ) ^ 2 ≤
      6 * ((Real.sqrt (n : ℝ))⁻¹ - (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set s₁ : ℝ := Real.sqrt (n : ℝ)
  set s₂ : ℝ := Real.sqrt ((n + 1 : ℕ) : ℝ)
  have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr hn_pos
  have hs₂_pos : 0 < s₂ := Real.sqrt_pos.mpr hn1_pos
  have hs₁_sq : s₁ ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hs₂_sq : s₂ ^ 2 = (n : ℝ) + 1 := by
    dsimp [s₂]; rw [Real.sq_sqrt hn1_pos.le]; push_cast; ring
  have hpoly : 6 * s₁ ^ 3 ≤ (6 * s₁ ^ 2 - 1) * s₂ := by
    have hsq_ineq : (6 * s₁ ^ 3) ^ 2 ≤ ((6 * s₁ ^ 2 - 1) * s₂) ^ 2 := by
      have hL : (6 * s₁ ^ 3) ^ 2 = 36 * (n : ℝ) ^ 3 := by
        calc (6 * s₁ ^ 3) ^ 2 = 36 * (s₁ ^ 2) ^ 3 := by ring
          _ = 36 * (n : ℝ) ^ 3 := by rw [hs₁_sq]
      have hR : ((6 * s₁ ^ 2 - 1) * s₂) ^ 2 = (6 * (n : ℝ) - 1) ^ 2 * ((n : ℝ) + 1) := by
        calc ((6 * s₁ ^ 2 - 1) * s₂) ^ 2 = (6 * s₁ ^ 2 - 1) ^ 2 * s₂ ^ 2 := by ring
          _ = (6 * (n : ℝ) - 1) ^ 2 * ((n : ℝ) + 1) := by rw [hs₁_sq, hs₂_sq]
      rw [hL, hR]
      nlinarith [sq_nonneg (n : ℝ), sq_nonneg ((n : ℝ) - 1)]
    have hsum_pos : 0 < 6 * s₁ ^ 3 + (6 * s₁ ^ 2 - 1) * s₂ := by
      have : 1 ≤ s₁ ^ 2 := by linarith
      nlinarith
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  have h1 : 6 * (s₁⁻¹ - s₂⁻¹) * (n : ℝ) ^ 2 = 6 * s₁ ^ 3 * (s₂ - s₁) / s₂ := by
    have hne1 : s₁ ≠ 0 := hs₁_pos.ne'
    have hne2 : s₂ ≠ 0 := hs₂_pos.ne'
    rw [← hs₁_sq]; field_simp [hne1, hne2]
  rw [h1, le_div_iff₀ hs₂_pos]
  nlinarith

/-- Asymptotic formula for `∑_{1 ≤ u ≤ M} φ(u) / u^2`: there exists `C > 0` such that
`|∑_{1 ≤ u ≤ M} φ(u)/u^2 - (6/π²) log M| ≤ C` for all `M ≥ 1`. -/
theorem exists_abs_sum_totient_div_sq_sub_le :
    ∃ C > 0, ∀ M : ℕ, 1 ≤ M →
      |∑ u ∈ Finset.Icc 1 M, (u.totient : ℝ) / (u : ℝ) ^ 2 - (6 / Real.pi ^ 2) * Real.log (M : ℝ)| ≤
        C := by
  obtain ⟨C₀, hC₀, hT⟩ := Nat.exists_abs_totientPartialSum_sub_le
  let α : ℝ := 3 / Real.pi ^ 2
  have hα_pos : 0 < α := by positivity [Real.pi_pos]
  let E : ℕ → ℝ := fun n ↦ (Nat.totientPartialSum n : ℝ) - α * (n : ℝ) ^ 2
  let B : ℝ := |1 - α| + 2 * C₀
  have hE_sqrt : ∀ n : ℕ, 1 ≤ n → |E n| ≤ B * (n : ℝ) * Real.sqrt (n : ℝ) := by
    intro n hn
    rcases eq_or_ne n 1 with rfl | hn1
    · dsimp [E, B]; simp only [Nat.totientPartialSum_one, Nat.cast_one, one_pow, mul_one,
        Real.sqrt_one]
      linarith [abs_nonneg (1 - α)]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hs_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
        have hsq : (n : ℝ) = Real.sqrt (n : ℝ) ^ 2 := (Real.sq_sqrt hn_pos.le).symm
        conv_lhs => rw [hsq]
        rw [Real.log_pow]
        have := Real.log_le_sub_one_of_pos hs_pos
        push_cast; linarith
      calc |E n| ≤ C₀ * (n : ℝ) * Real.log (n : ℝ) := hT n (by omega)
        _ ≤ C₀ * (n : ℝ) * (2 * Real.sqrt (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = 2 * C₀ * (n : ℝ) * Real.sqrt (n : ℝ) := by ring
        _ ≤ B * (n : ℝ) * Real.sqrt (n : ℝ) := by
            dsimp [B]; nlinarith [abs_nonneg (1 - α), mul_nonneg hn_pos.le hs_pos.le]
  let C : ℝ := 3 * α + α * (Real.pi ^ 2 / 6) + B + 18 * B
  refine ⟨C, by positivity, fun M hM ↦ ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hsum_eq : ∑ u ∈ Finset.Icc 1 M, (u.totient : ℝ) / (u : ℝ) ^ 2 =
      (Nat.totientPartialSum M : ℝ) * ((M : ℝ) ^ 2)⁻¹ +
        ∑ n ∈ Finset.Icc 1 (M - 1), (Nat.totientPartialSum n : ℝ) *
          (((n : ℝ) ^ 2)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    simpa [div_eq_mul_inv, Nat.totientPartialSum_def] using
      sum_Icc_mul_abel (fun n ↦ (n.totient : ℝ)) (fun n ↦ ((n : ℝ) ^ 2)⁻¹) M
  have hT_eq : ∀ n : ℕ, (Nat.totientPartialSum n : ℝ) = α * (n : ℝ) ^ 2 + E n := fun n ↦ by
    dsimp [E]; ring
  rw [hsum_eq, hT_eq M]
  simp_rw [hT_eq]
  have hsplit_sum :
      (∑ n ∈ Finset.Icc 1 (M - 1), (α * (n : ℝ) ^ 2 + E n) *
          (((n : ℝ) ^ 2)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹)) =
        α * (∑ n ∈ Finset.Icc 1 (M - 1),
          (2 * ((n + 1 : ℕ) : ℝ)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹)) +
        ∑ n ∈ Finset.Icc 1 (M - 1), E n * (((n : ℝ) ^ 2)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have halg : (n : ℝ) ^ 2 * (((n : ℝ) ^ 2)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) =
        2 * ((n + 1 : ℕ) : ℝ)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
      field_simp [hn_ne, hn1_ne]; push_cast; ring
    calc (α * (n : ℝ) ^ 2 + E n) * (((n : ℝ) ^ 2)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹)
        = α * ((n : ℝ) ^ 2 * (((n : ℝ) ^ 2)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹)) +
            E n * (((n : ℝ) ^ 2)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by ring
      _ = α * (2 * ((n + 1 : ℕ) : ℝ)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) +
            E n * (((n : ℝ) ^ 2)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by rw [halg]
  have hzeta_part : ∑ n ∈ Finset.Icc 1 (M - 1), (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ Real.pi ^ 2 / 6 := by
    have hbij : ∑ n ∈ Finset.Icc 1 (M - 1), (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ =
        ∑ k ∈ Finset.Icc 2 M, ((k : ℝ) ^ 2)⁻¹ :=
      Finset.sum_bij (fun n _ ↦ n + 1)
        (fun n hn ↦ by simp only [Finset.mem_Icc] at hn ⊢; omega) (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ by
          simp only [Finset.mem_Icc] at hk
          exact ⟨k - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun _ _ ↦ rfl)
    rw [hbij]; exact sum_Icc_inv_sq_le_pi_sq_div_six 2 M
  have herr_sum :
      |∑ n ∈ Finset.Icc 1 (M - 1), E n * (((n : ℝ) ^ 2)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹)| ≤
        18 * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ n ∈ Finset.Icc 1 (M - 1), |E n * (((n : ℝ) ^ 2)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹)|
        ≤ ∑ n ∈ Finset.Icc 1 (M - 1),
            18 * B * ((Real.sqrt (n : ℝ))⁻¹ - (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
          have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
          have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          have hdiff_nonneg : 0 ≤ (((n : ℝ) ^ 2)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
            sub_nonneg.mpr (inv_anti₀ (by positivity)
              (by exact_mod_cast Nat.pow_le_pow_left (Nat.le_succ n) 2))
          have hdiff_le : (((n : ℝ) ^ 2)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) ≤ 3 / (n : ℝ) ^ 3 := by
            have hne1 : (n : ℝ) ≠ 0 := hn_pos.ne'
            have hne2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := hn1_pos.ne'
            have halg : (((n : ℝ) ^ 2)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) =
                (2 * (n : ℝ) + 1) / ((n : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) := by
              field_simp [hne1, hne2]; push_cast; ring
            rw [halg, div_le_div_iff₀ (by positivity) (by positivity)]
            push_cast; nlinarith [sq_nonneg (n : ℝ), sq_nonneg ((n : ℝ) - 1)]
          rw [abs_mul, abs_of_nonneg hdiff_nonneg]
          calc |E n| * (((n : ℝ) ^ 2)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹)
              ≤ (B * (n : ℝ) * Real.sqrt (n : ℝ)) * (3 / (n : ℝ) ^ 3) :=
                mul_le_mul (hE_sqrt n hn1) hdiff_le hdiff_nonneg (by positivity)
            _ = 3 * B * (Real.sqrt (n : ℝ) / (n : ℝ) ^ 2) := by
                have hne : (n : ℝ) ≠ 0 := hn_pos.ne'; field_simp [hne]
            _ ≤ 3 * B * (6 * ((Real.sqrt (n : ℝ))⁻¹ - (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹)) :=
                mul_le_mul_of_nonneg_left (sqrt_div_sq_le_six_inv_sqrt_diff hn1) (by positivity)
            _ = 18 * B * ((Real.sqrt (n : ℝ))⁻¹ - (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹) := by ring
      _ = 18 * B * ∑ n ∈ Finset.Icc 1 (M - 1),
            ((Real.sqrt (n : ℝ))⁻¹ - (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹) := by rw [← Finset.mul_sum]
      _ ≤ 18 * B * 1 :=
          mul_le_mul_of_nonneg_left (sum_Icc_inv_sqrt_diff_le_one M) (by positivity)
      _ = 18 * B := by ring
  have hharm_log : |(harmonic M : ℝ) - Real.log (M : ℝ)| ≤ 1 := by
    rw [abs_le]
    have h1 : Real.log (M : ℝ) ≤ Real.log ((M + 1 : ℕ) : ℝ) :=
      Real.log_le_log hM_pos (by exact_mod_cast Nat.le_succ M)
    exact ⟨by linarith [h1, log_add_one_le_harmonic M], by linarith [harmonic_le_one_add_log M]⟩
  have hfirst_term : (α * (M : ℝ) ^ 2 + E M) * ((M : ℝ) ^ 2)⁻¹ = α + E M * ((M : ℝ) ^ 2)⁻¹ := by
    have hne : (M : ℝ) ≠ 0 := hM_pos.ne'; field_simp [hne]
  have hE_M : |E M * ((M : ℝ) ^ 2)⁻¹| ≤ B := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg (M : ℝ)))]
    have hsqrt_le : Real.sqrt (M : ℝ) ≤ (M : ℝ) := by
      have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      nlinarith [Real.sq_sqrt hM_pos.le, Real.sqrt_nonneg (M : ℝ)]
    calc |E M| * ((M : ℝ) ^ 2)⁻¹
        ≤ (B * (M : ℝ) * Real.sqrt (M : ℝ)) * ((M : ℝ) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (hE_sqrt M hM) (inv_nonneg.mpr (sq_nonneg (M : ℝ)))
      _ ≤ (B * (M : ℝ) * (M : ℝ)) * ((M : ℝ) ^ 2)⁻¹ := by gcongr
      _ = B := by have hne : (M : ℝ) ≠ 0 := hM_pos.ne'; field_simp [hne]
  rw [hsplit_sum, hfirst_term]
  have hmain_rew :
      (α + E M * ((M : ℝ) ^ 2)⁻¹ +
        (α * ∑ n ∈ Finset.Icc 1 (M - 1), (2 * ((n + 1 : ℕ) : ℝ)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) +
          ∑ n ∈ Finset.Icc 1 (M - 1), E n * (((n : ℝ) ^ 2)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹))) -
        (6 / Real.pi ^ 2) * Real.log (M : ℝ) =
      2 * α * ((harmonic M : ℝ) - Real.log (M : ℝ)) - α -
        α * ∑ n ∈ Finset.Icc 1 (M - 1), (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ +
        E M * ((M : ℝ) ^ 2)⁻¹ +
        ∑ n ∈ Finset.Icc 1 (M - 1), E n * (((n : ℝ) ^ 2)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_Icc_succ_inv_eq M hM]
    have h6pi : (6 / Real.pi ^ 2) = 2 * α := by dsimp [α]; ring
    rw [h6pi]; ring
  rw [hmain_rew]
  have hzeta_nonneg : 0 ≤ ∑ n ∈ Finset.Icc 1 (M - 1), (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have htri1 :
      |2 * α * ((harmonic M : ℝ) - Real.log (M : ℝ)) - α -
          α * ∑ n ∈ Finset.Icc 1 (M - 1), (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹| ≤
        3 * α + α * (Real.pi ^ 2 / 6) := by
    have h1 := abs_sub (2 * α * ((harmonic M : ℝ) - Real.log (M : ℝ)) - α)
      (α * ∑ n ∈ Finset.Icc 1 (M - 1), (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹)
    have h2 := abs_sub (2 * α * ((harmonic M : ℝ) - Real.log (M : ℝ))) α
    have h3 : |2 * α * ((harmonic M : ℝ) - Real.log (M : ℝ))| ≤ 2 * α := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * α)]
      exact (mul_le_mul_of_nonneg_left hharm_log (by positivity)).trans_eq (mul_one _)
    have h4 : |α * ∑ n ∈ Finset.Icc 1 (M - 1), (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹| ≤
        α * (Real.pi ^ 2 / 6) := by
      rw [abs_mul, abs_of_pos hα_pos, abs_of_nonneg hzeta_nonneg]
      exact mul_le_mul_of_nonneg_left hzeta_part hα_pos.le
    rw [abs_of_pos hα_pos] at h2
    linarith
  have ha1 := abs_add_le
    (2 * α * ((harmonic M : ℝ) - Real.log (M : ℝ)) - α -
      α * ∑ n ∈ Finset.Icc 1 (M - 1), (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ + E M * ((M : ℝ) ^ 2)⁻¹)
    (∑ n ∈ Finset.Icc 1 (M - 1), E n * (((n : ℝ) ^ 2)⁻¹ - (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹))
  have ha2 := abs_add_le
    (2 * α * ((harmonic M : ℝ) - Real.log (M : ℝ)) - α -
      α * ∑ n ∈ Finset.Icc 1 (M - 1), (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹)
    (E M * ((M : ℝ) ^ 2)⁻¹)
  dsimp [C]; linarith

end Papers.arxiv_2509_20259
