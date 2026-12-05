module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Camilo Barreto, Melissa Beerbower, Jennifer
   Elder, Pamela E. Harris, Lucy Martinez, José L. Ramírez, Samuel Ramírez, Grant Shirley,
   Julio C. Vásquez, "Lucky Cars in Fubini Rankings and Unit Fubini Rankings",
   arXiv:2510.27574, https://arxiv.org/abs/2510.27574. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27574.Defs
public import Papers.arxiv_2510_27574.FubiniPartitions
public import Papers.arxiv_2510_27574.UnitIntervalBijection
public import PaperLib.Combinatorics.Enumerative.OrderedBellAsymptotics
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Lucky Polynomials, Expectations, EGFs, Weakly Increasing Fubini Rankings, and UPF Transfers

Formalizes Section 2 (`main.tex:365-441`), Section 2.1 (`main.tex:444-561`), and the unit
interval parking function transfers (`main.tex:218, 651-668`) of `arXiv:2510.27574` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `FR_n`: lucky polynomial, expected lucky count and
  `~ n / (2 * log 2)`,
  `PowerSeries` bridge, and univariate / bivariate real and complex EGFs.
* `FR_n^↑`: jump-set bijection, binomial count `C(n - 1, k - 1)` (`1 ≤ n, 1 ≤ k`), cardinality
  `2 ^ (n - 1)`, recurrence, lucky
  polynomial `q * (q + 1) ^ (n - 1)`, expectation `(n + 1) / 2`,
  and `PowerSeries` / real / complex EGFs.
* `UPF_n`, `UPF_n^↑`: lucky counts, cardinalities, polynomials, expectations, and asymptotics.
-/

public section

namespace Papers.arxiv_2510_27574

open Filter Finset
open scoped Asymptotics PowerSeries Topology

private lemma sum_range_mul_eq_sum_Icc (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) * f k = ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * f k := by
  rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)]
  have hIco : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by ext k; simp
  simp [hIco]

private lemma hasSum_row_mul {𝕂 : Type*} [Field 𝕂] [TopologicalSpace 𝕂]
    (c : ℕ → ℕ → ℕ) (hc : ∀ n k, n < k → c n k = 0) (q x : 𝕂) (n : ℕ) :
    HasSum (fun k : ℕ ↦ (c n k : 𝕂) * q ^ k * x ^ n / (n.factorial : 𝕂))
      ((∑ k ∈ Finset.range (n + 1), (c n k : 𝕂) * q ^ k) * x ^ n / (n.factorial : 𝕂)) := by
  have hfin : HasSum (fun k : ℕ ↦ (c n k : 𝕂) * q ^ k * x ^ n / (n.factorial : 𝕂))
      (∑ k ∈ Finset.range (n + 1), (c n k : 𝕂) * q ^ k * x ^ n / (n.factorial : 𝕂)) :=
    hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      have hlt : n < k := by simp only [Finset.mem_range, not_lt] at hk; omega
      simp [hc n k hlt]
  simpa only [div_eq_mul_inv, ← Finset.sum_mul] using hfin

private lemma hasSum_prod_div_factorial_complex (c : ℕ → ℕ → ℕ) (hc : ∀ n k, n < k → c n k = 0)
    {q z S : ℂ}
    (hR : Summable fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1), (c n k : ℝ) * ‖q‖ ^ k) * ‖z‖ ^ n / (n.factorial : ℝ))
    (hC : HasSum (fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1), (c n k : ℂ) * q ^ k) * z ^ n / (n.factorial : ℂ)) S) :
    HasSum (fun p : ℕ × ℕ ↦ (c p.1 p.2 : ℂ) * q ^ p.2 * z ^ p.1 / (p.1.factorial : ℂ)) S := by
  let g : ℕ × ℕ → ℂ := fun p ↦ (c p.1 p.2 : ℂ) * q ^ p.2 * z ^ p.1 / (p.1.factorial : ℂ)
  have hnorm : ∀ n : ℕ, HasSum (fun k : ℕ ↦ ‖g (n, k)‖)
      ((∑ k ∈ Finset.range (n + 1), (c n k : ℝ) * ‖q‖ ^ k) * ‖z‖ ^ n / (n.factorial : ℝ)) :=
    fun n ↦ by simpa [g] using hasSum_row_mul c hc ‖q‖ ‖z‖ n
  have hrow : Summable (fun n : ℕ ↦ ∑' k : ℕ, ‖g (n, k)‖) := by
    simpa only [funext fun n ↦ (hnorm n).tsum_eq] using hR
  have hprod : Summable g := Summable.of_norm
    ((summable_prod_of_nonneg fun p ↦ norm_nonneg (g p)).mpr ⟨fun n ↦ (hnorm n).summable, hrow⟩)
  have htsum : ∑' p : ℕ × ℕ, g p = S := by
    rw [hprod.tsum_prod, show (fun n : ℕ ↦ ∑' k : ℕ, g (n, k)) =
        fun n ↦ (∑ k ∈ Finset.range (n + 1), (c n k : ℂ) * q ^ k) * z ^ n / (n.factorial : ℂ)
      from funext fun n ↦ (hasSum_row_mul c hc q z n).tsum_eq]
    exact hC.tsum_eq
  exact htsum ▸ hprod.hasSum

private lemma hasSum_real_of_complex {ι : Type*} (f : ι → ℝ) {S : ℝ}
    (hC : HasSum (fun i ↦ (f i : ℂ)) (S : ℂ)) : HasSum f S := by
  have hR := (Complex.hasSum_re hC).congr_fun fun i ↦ Complex.ofReal_re (f i)
  rwa [Complex.ofReal_re] at hR

/-! ### 1. Lucky polynomial, expectation, asymptotics, and EGF for `FR_n` -/

section FubiniPolyAndEgf

/-- Lucky polynomial `L_{FR_n}(q) = ∑ k ≤ n, k! * S(n, k) * q ^ k`. -/
theorem luckyPoly_fubiniRankings_eq {R : Type*} [CommSemiring R] (n : ℕ) :
    luckyPoly R (fubiniRankings n) =
      ∑ k ∈ Finset.range (n + 1),
        ((k.factorial * n.stirlingSecond k : ℕ) : Polynomial R) *
          (Polynomial.X : Polynomial R) ^ k := by
  rw [luckyPoly_eq_sum_filter]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← fubiniLuckyCount_def, fubiniLuckyCount_eq_factorial_mul_stirlingSecond]

/-- Base case `L_{FR_0}(q) = 1`. -/
theorem luckyPoly_fubiniRankings_zero {R : Type*} [CommSemiring R] :
    luckyPoly R (fubiniRankings 0) = 1 := by simp [luckyPoly_fubiniRankings_eq]

/-- Pointwise evaluation of `L_{FR_n}(q)` at `q : R`. -/
theorem eval_luckyPoly_fubiniRankings_eq {R : Type*} [CommSemiring R] (n : ℕ) (q : R) :
    (luckyPoly R (fubiniRankings n)).eval q =
      ∑ k ∈ Finset.range (n + 1), ((k.factorial * n.stirlingSecond k : ℕ) : R) * q ^ k := by
  rw [luckyPoly_fubiniRankings_eq, Polynomial.eval_finsetSum]; simp

/-- Exact expected lucky count in `fubiniRankings n`. -/
theorem expectedLucky_fubiniRankings_eq (n : ℕ) :
    expectedLucky (fubiniRankings n) =
      (∑ k ∈ Finset.Icc 1 n, (k * k.factorial * n.stirlingSecond k : ℝ)) /
        (Nat.orderedBell n : ℝ) := by
  rw [expectedLucky_eq_sum_filter, card_fubiniRankings_eq_orderedBell,
    sum_range_mul_eq_sum_Icc (fun k ↦
      (((fubiniRankings n).filter fun x ↦ luckyCount x = k).card : ℝ)) n]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← fubiniLuckyCount_def, fubiniLuckyCount_eq_factorial_mul_stirlingSecond]; push_cast; ring

/-- Asymptotic `𝔼[lucky(α) : α ∈ FR_n] ~ n / (2 * log 2)`. -/
theorem isEquivalent_expectedLucky_fubiniRankings :
    (fun n : ℕ ↦ expectedLucky (fubiniRankings n)) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) / (2 * Real.log 2)) := by
  rw [show (fun n : ℕ ↦ expectedLucky (fubiniRankings n)) = fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1), (k : ℝ) * (k.factorial : ℝ) * (n.stirlingSecond k : ℝ)) /
        (Nat.orderedBell n : ℝ) from funext fun n ↦ by
    rw [expectedLucky_fubiniRankings_eq]; congr 1
    simpa only [Nat.cast_mul, mul_assoc] using
      (sum_range_mul_eq_sum_Icc (fun k ↦ (k.factorial : ℝ) * (n.stirlingSecond k : ℝ)) n).symm]
  exact Nat.isEquivalent_sum_mul_factorial_mul_stirlingSecond_div_orderedBell

/-- Formal `PowerSeries` bridge from `fubiniLuckyCount` to `PowerSeries.fubiniEgf`. -/
theorem fubiniLuckyCount_powerSeries_eq_fubiniEgf {R : Type*} [CommRing R] [Algebra ℚ R] (q : R) :
    (PowerSeries.mk fun n ↦ ∑ k ∈ Finset.range (n + 1),
      algebraMap ℚ R ((fubiniLuckyCount n k : ℚ) / (n.factorial : ℚ)) * q ^ k) =
      PowerSeries.fubiniEgf q := by
  ext n; simp [fubiniLuckyCount_eq_factorial_mul_stirlingSecond]

/-- Formal `PowerSeries` identity `(∑ f_FR(n, k) q^k X^n / n!) * (1 - q (exp R - 1)) = 1`. -/
theorem fubiniLuckyCount_powerSeries_mul_one_sub {R : Type*} [CommRing R] [Algebra ℚ R] (q : R) :
    (PowerSeries.mk fun n ↦ ∑ k ∈ Finset.range (n + 1),
      algebraMap ℚ R ((fubiniLuckyCount n k : ℚ) / (n.factorial : ℚ)) * q ^ k) *
        (1 - PowerSeries.C q * (PowerSeries.exp R - 1)) = 1 := by
  rw [fubiniLuckyCount_powerSeries_eq_fubiniEgf]; exact PowerSeries.fubiniEgf_mul_one_sub q

/-- Formal `PowerSeries` inverse formula for `L_{FR_n}(q)`. -/
theorem luckyPoly_fubiniRankings_powerSeries_eq_inv {K : Type*} [Field K] [CharZero K] (q : K) :
    (PowerSeries.mk fun n ↦ (luckyPoly K (fubiniRankings n)).eval q / (n.factorial : K)) =
      (1 - PowerSeries.C q * (PowerSeries.exp K - 1))⁻¹ := by
  rw [← PowerSeries.fubiniEgf_eq_inv]; ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_fubiniEgf, eval_luckyPoly_fubiniRankings_eq,
    div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [eq_ratCast]; push_cast; ring

/-- Formal `PowerSeries` bridge from `(fubiniRankings n).card` to `PowerSeries.orderedBellEgf`. -/
theorem card_fubiniRankings_powerSeries_eq_orderedBellEgf {R : Type*} [CommRing R] [Algebra ℚ R] :
    (PowerSeries.mk fun n ↦
      algebraMap ℚ R (((fubiniRankings n).card : ℚ) / (n.factorial : ℚ))) =
      PowerSeries.orderedBellEgf R := by
  ext n; simp [card_fubiniRankings_eq_orderedBell]

/-- Formal `PowerSeries` identity `(∑ |FR_n| X^n / n!) * (2 - exp R) = 1`. -/
theorem card_fubiniRankings_powerSeries_mul_two_sub_exp {R : Type*} [CommRing R] [Algebra ℚ R] :
    (PowerSeries.mk fun n ↦
      algebraMap ℚ R (((fubiniRankings n).card : ℚ) / (n.factorial : ℚ))) *
        (2 - PowerSeries.exp R) = 1 := by
  rw [card_fubiniRankings_powerSeries_eq_orderedBellEgf]
  exact PowerSeries.orderedBellEgf_mul_two_sub_exp

/-- Formal `PowerSeries` inverse formula for `(fubiniRankings n).card`. -/
theorem card_fubiniRankings_powerSeries_eq_inv {K : Type*} [Field K] [CharZero K] :
    (PowerSeries.mk fun n ↦ ((fubiniRankings n).card : K) / (n.factorial : K)) =
      (2 - PowerSeries.exp K)⁻¹ := by
  rw [← PowerSeries.orderedBellEgf_eq_inv]; ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_orderedBellEgf, card_fubiniRankings_eq_orderedBell,
    eq_ratCast]; push_cast; rfl

/-- Real univariate EGF for `fubiniLuckyCount`. -/
theorem hasSum_fubiniLuckyCount_div_factorial {t q : ℝ} (hq : (Real.exp |t| - 1) * |q| < 1) :
    HasSum (fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1), (fubiniLuckyCount n k : ℝ) * q ^ k) *
        t ^ n / (n.factorial : ℝ)) (1 / (1 - q * (Real.exp t - 1))) := by
  refine (Real.hasSum_fubiniEgf hq).congr_fun fun n ↦ ?_
  congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fubiniLuckyCount_eq_factorial_mul_stirlingSecond, Nat.cast_mul]

/-- Complex univariate EGF for `fubiniLuckyCount`. -/
theorem hasSum_fubiniLuckyCount_div_factorial_complex {z q : ℂ}
    (hq : (Real.exp ‖z‖ - 1) * ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1), (fubiniLuckyCount n k : ℂ) * q ^ k) *
        z ^ n / (n.factorial : ℂ)) (1 / (1 - q * (Complex.exp z - 1))) := by
  refine (Complex.hasSum_fubiniEgf hq).congr_fun fun n ↦ ?_
  congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fubiniLuckyCount_eq_factorial_mul_stirlingSecond, Nat.cast_mul]

/-- Complex bivariate (`ℕ × ℕ`) EGF for `fubiniLuckyCount`. -/
theorem hasSum_fubiniLuckyCount_prod_div_factorial_complex {z q : ℂ}
    (hq : (Real.exp ‖z‖ - 1) * ‖q‖ < 1) :
    HasSum (fun p : ℕ × ℕ ↦
      (fubiniLuckyCount p.1 p.2 : ℂ) * q ^ p.2 * z ^ p.1 / (p.1.factorial : ℂ))
      (1 / (1 - q * (Complex.exp z - 1))) := by
  have hq_abs : (Real.exp |‖z‖| - 1) * |‖q‖| < 1 := by
    simpa [abs_of_nonneg (norm_nonneg z), abs_of_nonneg (norm_nonneg q)] using hq
  exact hasSum_prod_div_factorial_complex fubiniLuckyCount
    (fun _ _ h ↦ fubiniLuckyCount_eq_zero_of_lt h)
    (hasSum_fubiniLuckyCount_div_factorial hq_abs).summable
    (hasSum_fubiniLuckyCount_div_factorial_complex hq)

/-- Real bivariate (`ℕ × ℕ`) EGF for `fubiniLuckyCount`. -/
theorem hasSum_fubiniLuckyCount_prod_div_factorial {t q : ℝ} (hq : (Real.exp |t| - 1) * |q| < 1) :
    HasSum (fun p : ℕ × ℕ ↦
      (fubiniLuckyCount p.1 p.2 : ℝ) * q ^ p.2 * t ^ p.1 / (p.1.factorial : ℝ))
      (1 / (1 - q * (Real.exp t - 1))) :=
  hasSum_real_of_complex _ <| by
    simpa [← Complex.ofReal_exp] using
      hasSum_fubiniLuckyCount_prod_div_factorial_complex (z := (t : ℂ)) (q := (q : ℂ))
        (by simpa using hq)

/-- Real EGF for `(fubiniRankings n).card`. -/
theorem hasSum_card_fubiniRankings_div_factorial {t : ℝ} (ht : |t| < Real.log 2) :
    HasSum (fun n : ℕ ↦ ((fubiniRankings n).card : ℝ) * t ^ n / (n.factorial : ℝ))
      (1 / (2 - Real.exp t)) := by
  simpa only [card_fubiniRankings_eq_orderedBell] using Real.hasSum_orderedBell_div_factorial ht

/-- Complex EGF for `(fubiniRankings n).card`. -/
theorem hasSum_card_fubiniRankings_div_factorial_complex {z : ℂ} (hz : ‖z‖ < Real.log 2) :
    HasSum (fun n : ℕ ↦ ((fubiniRankings n).card : ℂ) * z ^ n / (n.factorial : ℂ))
      (1 / (2 - Complex.exp z)) := by
  simpa only [card_fubiniRankings_eq_orderedBell] using
    Complex.hasSum_orderedBell_div_factorial hz

end FubiniPolyAndEgf

/-! ### 2. Weakly increasing Fubini rankings (`FR_n^↑`) -/

section WeaklyIncreasingFubini

private def jumpVal {m : ℕ} (S : Finset (Fin m)) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if h : i < m then if (⟨i, h⟩ : Fin m) ∈ S then i + 1 else jumpVal S i else
      jumpVal S i

private lemma jumpVal_le {m : ℕ} (S : Finset (Fin m)) : ∀ i : ℕ, jumpVal S i ≤ i
  | 0 => le_rfl
  | i + 1 => by dsimp [jumpVal]; split_ifs <;> have := jumpVal_le S i <;> omega

private lemma jumpVal_mono {m : ℕ} (S : Finset (Fin m)) {a b : ℕ} (hab : a ≤ b) :
    jumpVal S a ≤ jumpVal S b := by
  induction hab with
  | refl => exact le_rfl
  | @step k _ ih => dsimp [jumpVal]; have := jumpVal_le S k; split_ifs <;> omega

private def jumpRank {m : ℕ} (S : Finset (Fin m)) (i : Fin (m + 1)) : Fin (m + 1) :=
  ⟨jumpVal S i.1, Nat.lt_of_le_of_lt (jumpVal_le S i.1) i.2⟩

private lemma monotone_jumpRank {m : ℕ} (S : Finset (Fin m)) : Monotone (jumpRank S) :=
  fun _ _ hab ↦ Fin.le_def.mpr (jumpVal_mono S (Fin.le_def.mp hab))

private lemma isFubiniRanking_jumpRank {m : ℕ} (S : Finset (Fin m)) :
    IsFubiniRanking (jumpRank S) := by
  rw [isFubiniRanking_iff]; intro i; obtain ⟨k, hik⟩ : ∃ k : ℕ, i.1 = k := ⟨i.1, rfl⟩
  induction k generalizing i with
  | zero =>
    have h0 : jumpVal S i.1 = 0 := by rw [hik]; rfl
    have hfilt : (Finset.univ.filter fun j : Fin (m + 1) ↦ jumpRank S j < jumpRank S i) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ by
        have hlt := Fin.lt_def.mp (Finset.mem_filter.mp hj).2; dsimp [jumpRank] at hlt; omega
    rw [hfilt, Finset.card_empty]; exact h0.symm
  | succ k ih =>
    have hkm : k < m := by omega
    by_cases hmem : (⟨k, hkm⟩ : Fin m) ∈ S
    · have hval : (jumpRank S i).1 = k + 1 := by
        dsimp [jumpRank]; rw [hik, jumpVal]; simp [hkm, hmem]
      have hfilt :
          (Finset.univ.filter fun j : Fin (m + 1) ↦ jumpRank S j < jumpRank S i) = Iio i := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_Iio, Fin.lt_def, hval]
        refine ⟨fun hj ↦ by_contra fun hnot ↦ ?_, fun hj ↦ (jumpVal_le S j.1).trans_lt (hik ▸ hj)⟩
        have hge : jumpVal S (k + 1) ≤ jumpVal S j.1 :=
          jumpVal_mono S (hik ▸ Nat.le_of_not_lt hnot)
        have hkv : jumpVal S (k + 1) = k + 1 := by dsimp [jumpVal]; simp [hkm, hmem]
        dsimp [jumpRank] at hj; omega
      rw [hfilt, Fin.card_Iio, hik, hval]
    · have hsame : jumpRank S i = jumpRank S ⟨k, by omega⟩ := Fin.ext <| by
        dsimp [jumpRank]; rw [hik, jumpVal]; simp [hkm, hmem]
      rw [hsame]; exact ih ⟨k, by omega⟩ rfl

private def jumpSet {m : ℕ} (x : Fin (m + 1) → Fin (m + 1)) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦ x i.castSucc ≠ x i.succ

private lemma jumpRank_jumpSet {m : ℕ} {x : Fin (m + 1) → Fin (m + 1)}
    (hx : IsFubiniRanking x) (hm : Monotone x) : jumpRank (jumpSet x) = x := by
  ext i; obtain ⟨k, hik⟩ : ∃ k : ℕ, i.1 = k := ⟨i.1, rfl⟩; dsimp [jumpRank]
  induction k generalizing i with
  | zero =>
    have hfilt : (Finset.univ.filter fun j : Fin (m + 1) ↦ x j < x i) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ not_lt_of_ge
        (hm (Fin.le_def.mpr (by rw [hik]; exact Nat.zero_le j.1))) (mem_filter.mp hj).2
    have hx0 := isFubiniRanking_iff.mp hx i
    rw [hfilt, card_empty] at hx0; rw [hik, jumpVal, hx0]
  | succ k ih =>
    have hkm : k < m := by omega
    let i₀ : Fin m := ⟨k, hkm⟩
    have his : i = i₀.succ := Fin.ext (by simpa [i₀] using hik)
    by_cases hmem : i₀ ∈ jumpSet x
    · have hlt_succ : x i₀.castSucc < x i₀.succ :=
        lt_of_le_of_ne (hm (Fin.castSucc_le_succ i₀)) (mem_filter.mp hmem).2
      have hfilt : (Finset.univ.filter fun j : Fin (m + 1) ↦ x j < x i) = Iio i := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_Iio]
        refine ⟨fun hj ↦ by_contra fun hnot ↦ not_lt_of_ge (hm (not_lt.mp hnot)) hj, fun hj ↦ ?_⟩
        exact (hm (Fin.le_def.mpr (by have := Fin.lt_def.mp hj; dsimp [i₀]; omega))).trans_lt
          (his ▸ hlt_succ)
      have hcard := isFubiniRanking_iff.mp hx i
      rw [hfilt, Fin.card_Iio] at hcard; rw [hik, jumpVal]
      have hmem' : (⟨k, hkm⟩ : Fin m) ∈ jumpSet x := hmem
      simp [hkm, hmem']; omega
    · have heq : x i₀.castSucc = x i := by
        rw [his]; by_contra hne; exact hmem (mem_filter.mpr ⟨mem_univ _, hne⟩)
      have hih : jumpVal (jumpSet x) k = (x i₀.castSucc).1 := ih i₀.castSucc rfl
      have hmem' : (⟨k, hkm⟩ : Fin m) ∉ jumpSet x := hmem
      have hstep : jumpVal (jumpSet x) (k + 1) = jumpVal (jumpSet x) k := by
        dsimp [jumpVal]; simp [hkm, hmem']
      rw [hik, hstep]; exact hih.trans (congrArg Fin.val heq)

private lemma jumpSet_jumpRank {m : ℕ} (S : Finset (Fin m)) : jumpSet (jumpRank S) = S := by
  ext i; simp only [jumpSet, mem_filter, mem_univ, true_and, Fin.ext_iff.ne]
  dsimp [jumpRank, jumpVal]; have hi : i.1 < m := i.2; have hle := jumpVal_le S i.1
  simp only [hi, ↓reduceDIte]; split_ifs with hmem
  · exact ⟨fun _ ↦ hmem, fun _ ↦ by omega⟩
  · exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hmem⟩

private lemma luckyCount_eq_card_jumpSet_add_one {m : ℕ} {x : Fin (m + 1) → Fin (m + 1)}
    (hx : IsFubiniRanking x) (hm : Monotone x) :
    luckyCount x = (jumpSet x).card + 1 := by
  have hcars :
      luckyCars x = insert (0 : Fin (m + 1)) ((jumpSet x).map (Fin.succEmb m)) := by
    ext t; cases t using Fin.cases with
    | zero => simpa using zero_mem_luckyCars x (Nat.succ_pos m)
    | succ i =>
      rw [mem_luckyCars_iff_of_isFubiniRanking hx, mem_insert, Finset.mem_map]
      simp only [Fin.succ_ne_zero, Fin.succEmb, Function.Embedding.coeFn_mk, Fin.succ_inj,
        exists_eq_right, false_or, jumpSet, mem_filter, mem_univ, true_and]
      refine ⟨fun h ↦ h i.castSucc (@Fin.castSucc_lt_succ m i), fun h j hj hxj ↦ ?_⟩
      have hlt : x i.castSucc < x i.succ := lt_of_le_of_ne (hm (Fin.castSucc_le_succ i)) h
      have hle : j ≤ i.castSucc := Fin.le_def.mpr (Nat.lt_succ_iff.mp (Fin.lt_def.mp hj))
      exact (hm hle |>.trans_lt hlt).ne hxj
  rw [luckyCount_def, hcars, card_insert_of_notMem (by simp), card_map]

/-- Vanishing of `f_FR^↑(n, k)` when `n < k`. -/
theorem weakIncFubiniLuckyCount_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    weakIncFubiniLuckyCount n k = 0 := by
  rw [weakIncFubiniLuckyCount_def, card_eq_zero, eq_empty_iff_forall_notMem]
  intro x hx; have hle := luckyCount_le x; have heq := (mem_filter.mp hx).2; omega

/-- Base value `f_FR^↑(0, 0) = 1`. -/
theorem weakIncFubiniLuckyCount_zero_zero : weakIncFubiniLuckyCount 0 0 = 1 := by
  rw [weakIncFubiniLuckyCount_def, ← Fintype.card_coe]
  have huni : Unique {x : Fin 0 → Fin 0 //
      x ∈ (weaklyIncFubiniRankings 0).filter fun x ↦ luckyCount x = 0} :=
    ⟨⟨⟨Fin.elim0, mem_filter.mpr ⟨mem_weaklyIncFubiniRankings.mpr
        ⟨isFubiniRanking_iff.mpr fun i ↦ i.elim0, fun a ↦ a.elim0⟩,
        luckyCount_zero _⟩⟩⟩,
      fun _ ↦ Subtype.ext (funext fun i ↦ i.elim0)⟩
  exact Fintype.card_unique

/-- Vanishing of `f_FR^↑(n + 1, 0)` for every `n : ℕ`. -/
theorem weakIncFubiniLuckyCount_succ_zero (n : ℕ) : weakIncFubiniLuckyCount (n + 1) 0 = 0 := by
  rw [weakIncFubiniLuckyCount_def, card_eq_zero, eq_empty_iff_forall_notMem]
  intro x hx; have h1 := one_le_luckyCount x (Nat.succ_pos n)
  have h0 := (mem_filter.mp hx).2; omega

/-- Binomial formula `f_FR^↑(n, k) = C(n - 1, k - 1)` for `1 ≤ n` and `1 ≤ k`. -/
theorem weakIncFubiniLuckyCount_eq_choose {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    weakIncFubiniLuckyCount n k = (n - 1).choose (k - 1) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  rcases Nat.exists_eq_add_of_le' hk with ⟨j, rfl⟩
  have heq : weakIncFubiniLuckyCount (m + 1) (j + 1) =
      ((Finset.univ : Finset (Fin m)).powersetCard j).card := by
    rw [weakIncFubiniLuckyCount_def]
    refine card_bij (fun x _ ↦ jumpSet x) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ h ↦ ?_)
      (fun S hS ↦ ?_)
    · have hfm := mem_weaklyIncFubiniRankings.mp (mem_filter.mp hx).1
      have hlc := luckyCount_eq_card_jumpSet_add_one hfm.1 hfm.2
      have hcard := (mem_filter.mp hx).2; exact mem_powersetCard.mpr ⟨subset_univ _, by omega⟩
    · have h₁ := mem_weaklyIncFubiniRankings.mp (mem_filter.mp hx₁).1
      have h₂ := mem_weaklyIncFubiniRankings.mp (mem_filter.mp hx₂).1
      rw [← jumpRank_jumpSet h₁.1 h₁.2, ← jumpRank_jumpSet h₂.1 h₂.2, h]
    · refine ⟨jumpRank S, mem_filter.mpr
        ⟨mem_weaklyIncFubiniRankings.mpr ⟨isFubiniRanking_jumpRank S, monotone_jumpRank S⟩, ?_⟩,
        jumpSet_jumpRank S⟩
      rw [luckyCount_eq_card_jumpSet_add_one (isFubiniRanking_jumpRank S) (monotone_jumpRank S),
        jumpSet_jumpRank, (mem_powersetCard.mp hS).2]
  rw [heq, card_powersetCard, card_univ, Fintype.card_fin]; simp

private lemma sum_weakIncFubiniLuckyCount_eq_card (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), weakIncFubiniLuckyCount n k =
      (weaklyIncFubiniRankings n).card := by
  have hmaps :
      ∀ x ∈ weaklyIncFubiniRankings n, luckyCount x ∈ Finset.range (n + 1) :=
    fun x _ ↦ mem_range.mpr (Nat.lt_succ_of_le (luckyCount_le x))
  rw [card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [weakIncFubiniLuckyCount_def]

/-- Total cardinality `|FR_n^↑| = 2 ^ (n - 1)`. -/
theorem card_weaklyIncFubiniRankings (n : ℕ) :
    (weaklyIncFubiniRankings n).card = 2 ^ (n - 1) := by
  rw [← sum_weakIncFubiniLuckyCount_eq_card]
  cases n with
  | zero => simp [weakIncFubiniLuckyCount_zero_zero]
  | succ m =>
    rw [sum_range_succ', weakIncFubiniLuckyCount_succ_zero, add_zero, Nat.succ_sub_one]
    simp_rw [weakIncFubiniLuckyCount_eq_choose (Nat.succ_pos m) (Nat.succ_pos _),
      Nat.succ_sub_one]
    exact Nat.sum_range_choose m

/-- Pascal recurrence for `f_FR^↑(n, k)` with `1 ≤ n` and `1 ≤ k`. -/
theorem weakIncFubiniLuckyCount_rec {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    weakIncFubiniLuckyCount n k =
      weakIncFubiniLuckyCount (n - 1) k + weakIncFubiniLuckyCount (n - 1) (k - 1) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  rcases Nat.exists_eq_add_of_le' hk with ⟨j, rfl⟩
  simp only [Nat.add_sub_cancel]
  rcases m with _ | m <;> rcases j with _ | j
  · rw [weakIncFubiniLuckyCount_eq_choose le_rfl le_rfl,
      weakIncFubiniLuckyCount_eq_zero_of_lt Nat.zero_lt_one, weakIncFubiniLuckyCount_zero_zero]
    decide
  · simp [weakIncFubiniLuckyCount_eq_zero_of_lt (by omega : 1 < j + 2),
      weakIncFubiniLuckyCount_eq_zero_of_lt (by omega : 0 < j + 2),
      weakIncFubiniLuckyCount_eq_zero_of_lt (by omega : 0 < j + 1)]
  · rw [weakIncFubiniLuckyCount_succ_zero, add_zero,
      weakIncFubiniLuckyCount_eq_choose (by omega) le_rfl,
      weakIncFubiniLuckyCount_eq_choose (by omega) le_rfl]; simp
  · rw [weakIncFubiniLuckyCount_eq_choose (by omega) (by omega),
      weakIncFubiniLuckyCount_eq_choose (by omega) (by omega),
      weakIncFubiniLuckyCount_eq_choose (by omega) (by omega)]
    simpa [Nat.succ_sub_one, add_comm] using Nat.choose_succ_succ m j

/-- Empty-ranking base case `L_{FR_0^↑}(q) = 1`. -/
theorem luckyPoly_weaklyIncFubiniRankings_zero {R : Type*} [CommSemiring R] :
    luckyPoly R (weaklyIncFubiniRankings 0) = 1 := by
  rw [luckyPoly_eq_sum_filter, range_one, sum_singleton, ← weakIncFubiniLuckyCount_def,
    weakIncFubiniLuckyCount_zero_zero]; simp

/-- Closed form `L_{FR_n^↑}(q) = q * (q + 1) ^ (n - 1)` for `1 ≤ n`. -/
theorem luckyPoly_weaklyIncFubiniRankings_eq {R : Type*} [CommSemiring R] {n : ℕ}
    (hn : 1 ≤ n) :
    luckyPoly R (weaklyIncFubiniRankings n) =
      (Polynomial.X : Polynomial R) * (Polynomial.X + 1) ^ (n - 1) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  rw [luckyPoly_eq_sum_filter, Nat.add_sub_cancel, sum_range_succ']
  simp_rw [← weakIncFubiniLuckyCount_def]; rw [weakIncFubiniLuckyCount_succ_zero]
  simp only [Nat.cast_zero, pow_zero, zero_mul, add_zero]
  have hterm : ∑ k ∈ Finset.range (m + 1),
      ((weakIncFubiniLuckyCount (m + 1) (k + 1) : ℕ) : Polynomial R) *
        (Polynomial.X : Polynomial R) ^ (k + 1) = (Polynomial.X : Polynomial R) *
      ∑ k ∈ Finset.range (m + 1),
        (Polynomial.X : Polynomial R) ^ k * 1 ^ (m - k) * ((m.choose k : ℕ) : Polynomial R) := by
    rw [mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [weakIncFubiniLuckyCount_eq_choose (Nat.succ_pos m) (Nat.succ_pos k)]
    simp only [Nat.succ_sub_one, one_pow, mul_one, pow_succ']; ring
  rw [hterm, ← add_pow]

/-- Expected lucky count `𝔼[lucky(α) : α ∈ FR_n^↑] = (n + 1) / 2` for `1 ≤ n`. -/
theorem expectedLucky_weaklyIncFubiniRankings_eq {n : ℕ} (hn : 1 ≤ n) :
    expectedLucky (weaklyIncFubiniRankings n) = ((n : ℝ) + 1) / 2 := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  rw [expectedLucky_eq_eval_derivative_div, luckyPoly_weaklyIncFubiniRankings_eq (R := ℝ) hn,
    Nat.add_sub_cancel]
  cases m with
  | zero => simp
  | succ m =>
    have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
    simp [Polynomial.derivative_mul, Polynomial.derivative_pow]; field_simp; ring

private lemma sum_weakIncFubiniLuckyCount_mul_pow_succ {R : Type*} [CommSemiring R] (q : R)
    (m : ℕ) :
    ∑ k ∈ Finset.range (m + 2), (weakIncFubiniLuckyCount (m + 1) k : R) * q ^ k =
      q * (1 + q) ^ m := by
  have hev := congrArg (Polynomial.eval q)
    (luckyPoly_weaklyIncFubiniRankings_eq (R := R) (Nat.succ_pos m))
  rw [eval_luckyPoly_eq_sum_filter, Nat.succ_sub_one] at hev
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one] at hev
  rw [add_comm q 1] at hev; simpa only [← weakIncFubiniLuckyCount_def] using hev

/-- Formal `PowerSeries` relation for `weakIncFubiniLuckyCount`. -/
theorem one_add_C_mul_weakIncFubiniLuckyCount_powerSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (q : R) :
    (1 + PowerSeries.C q) * (PowerSeries.mk fun n ↦ ∑ k ∈ Finset.range (n + 1),
      algebraMap ℚ R ((weakIncFubiniLuckyCount n k : ℚ) / (n.factorial : ℚ)) * q ^ k) =
      1 + PowerSeries.C q * PowerSeries.rescale (1 + q) (PowerSeries.exp R) := by
  ext n
  rw [show (1 + PowerSeries.C q : R⟦X⟧) = PowerSeries.C (1 + q) by rw [map_add, map_one],
    PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  cases n with
  | zero => simp [weakIncFubiniLuckyCount_zero_zero]
  | succ m =>
    have hfac : ∀ k : ℕ,
        algebraMap ℚ R ((weakIncFubiniLuckyCount (m + 1) k : ℚ) / ((m + 1).factorial : ℚ)) *
          q ^ k = ((weakIncFubiniLuckyCount (m + 1) k : R) * q ^ k) *
            algebraMap ℚ R (1 / ((m + 1).factorial : ℚ)) := fun k ↦ by
      rw [div_eq_mul_one_div, map_mul, map_natCast, mul_right_comm]
    rw [Finset.sum_congr rfl fun k _ ↦ hfac k, ← Finset.sum_mul,
      sum_weakIncFubiniLuckyCount_mul_pow_succ, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero m h).elim), zero_add]; ring

/-- Formal `PowerSeries` closed form for `L_{FR_n^↑}(q)` when `1 + q ≠ 0`. -/
theorem luckyPoly_weaklyIncFubiniRankings_powerSeries_eq {K : Type*} [Field K] [CharZero K]
    {q : K} (hq : 1 + q ≠ 0) :
    (PowerSeries.mk fun n ↦
        (luckyPoly K (weaklyIncFubiniRankings n)).eval q / (n.factorial : K)) =
      PowerSeries.C (1 + q)⁻¹ *
        (1 + PowerSeries.C q * PowerSeries.rescale (1 + q) (PowerSeries.exp K)) := by
  rw [show (PowerSeries.mk fun n ↦
        (luckyPoly K (weaklyIncFubiniRankings n)).eval q / (n.factorial : K)) =
      PowerSeries.mk fun n ↦ ∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ K ((weakIncFubiniLuckyCount n k : ℚ) / (n.factorial : ℚ)) * q ^ k by
    ext n; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, eval_luckyPoly_eq_sum_filter,
      div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← weakIncFubiniLuckyCount_def, eq_ratCast]; push_cast; ring]
  rw [← one_add_C_mul_weakIncFubiniLuckyCount_powerSeries q, ← mul_assoc,
    show (1 + PowerSeries.C q : K⟦X⟧) = PowerSeries.C (1 + q) by rw [map_add, map_one],
    ← map_mul, inv_mul_cancel₀ hq, map_one, one_mul]

/-- Formal `PowerSeries` relation for `(weaklyIncFubiniRankings n).card`. -/
theorem two_mul_card_weaklyIncFubiniRankings_powerSeries {R : Type*} [CommRing R] [Algebra ℚ R] :
    (2 : R⟦X⟧) * (PowerSeries.mk fun n ↦
      algebraMap ℚ R (((weaklyIncFubiniRankings n).card : ℚ) / (n.factorial : ℚ))) =
      1 + PowerSeries.rescale 2 (PowerSeries.exp R) := by
  have h1 := one_add_C_mul_weakIncFubiniLuckyCount_powerSeries (R := R) 1
  rw [show (PowerSeries.mk fun n ↦ ∑ k ∈ Finset.range (n + 1),
      algebraMap ℚ R ((weakIncFubiniLuckyCount n k : ℚ) / (n.factorial : ℚ)) * (1 : R) ^ k) =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (((weaklyIncFubiniRankings n).card : ℚ) / (n.factorial : ℚ)) by
    ext n; simp only [PowerSeries.coeff_mk, one_pow, mul_one, ← map_sum, div_eq_mul_inv,
      ← Finset.sum_mul, ← Nat.cast_sum, sum_weakIncFubiniLuckyCount_eq_card]] at h1
  simpa only [map_one, one_mul, one_add_one_eq_two,
    show (1 + 1 : R⟦X⟧) = (2 : R⟦X⟧) by norm_num] using h1

/-- Formal `PowerSeries` closed form for `(weaklyIncFubiniRankings n).card`. -/
theorem card_weaklyIncFubiniRankings_powerSeries_eq {K : Type*} [Field K] [CharZero K] :
    (PowerSeries.mk fun n ↦ ((weaklyIncFubiniRankings n).card : K) / (n.factorial : K)) =
      PowerSeries.C (2 : K)⁻¹ * (1 + PowerSeries.rescale 2 (PowerSeries.exp K)) := by
  rw [show (PowerSeries.mk fun n ↦ ((weaklyIncFubiniRankings n).card : K) / (n.factorial : K)) =
      PowerSeries.mk fun n ↦
        algebraMap ℚ K (((weaklyIncFubiniRankings n).card : ℚ) / (n.factorial : ℚ)) by
    ext n; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, eq_ratCast]; push_cast; rfl]
  rw [← two_mul_card_weaklyIncFubiniRankings_powerSeries (R := K), ← mul_assoc,
    show (2 : K⟦X⟧) = PowerSeries.C (2 : K) by rw [map_ofNat], ← map_mul,
    inv_mul_cancel₀ (by norm_num : (2 : K) ≠ 0), map_one, one_mul]

/-- Complex univariate EGF for `weakIncFubiniLuckyCount` when `1 + q ≠ 0`. -/
theorem hasSum_weakIncFubiniLuckyCount_div_factorial_complex {q : ℂ} (hq : 1 + q ≠ 0) (z : ℂ) :
    HasSum (fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1), (weakIncFubiniLuckyCount n k : ℂ) * q ^ k) * z ^ n /
        (n.factorial : ℂ))
      ((1 + Complex.exp ((1 + q) * z) * q) / (1 + q)) := by
  have hexp :
      HasSum (fun n : ℕ ↦ ((1 + q) * z) ^ n / (n.factorial : ℂ)) (Complex.exp ((1 + q) * z)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp_of_mem_ball (𝕂 := ℂ) ((1 + q) * z)
      (by rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)
  have hcomb := (hasSum_ite_eq (0 : ℕ) (1 / (1 + q))).add (hexp.mul_left (q / (1 + q)))
  rw [show 1 / (1 + q) + q / (1 + q) * Complex.exp ((1 + q) * z) =
      (1 + Complex.exp ((1 + q) * z) * q) / (1 + q) by ring] at hcomb
  refine hcomb.congr_fun fun n ↦ ?_
  cases n with
  | zero => simp [weakIncFubiniLuckyCount_zero_zero]; field_simp
  | succ m =>
    rw [sum_weakIncFubiniLuckyCount_mul_pow_succ]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add, mul_pow,
      pow_succ' (1 + q) m]; field_simp

/-- Real univariate EGF for `weakIncFubiniLuckyCount` when `1 + q ≠ 0`. -/
theorem hasSum_weakIncFubiniLuckyCount_div_factorial {q : ℝ} (hq : 1 + q ≠ 0) (x : ℝ) :
    HasSum (fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1), (weakIncFubiniLuckyCount n k : ℝ) * q ^ k) * x ^ n /
        (n.factorial : ℝ))
      ((1 + Real.exp ((1 + q) * x) * q) / (1 + q)) :=
  hasSum_real_of_complex _ <| by
    simpa [Complex.ofReal_exp] using
      hasSum_weakIncFubiniLuckyCount_div_factorial_complex (q := (q : ℂ))
        (by exact_mod_cast hq) (x : ℂ)

/-- Complex bivariate (`ℕ × ℕ`) EGF for `weakIncFubiniLuckyCount` when `1 + q ≠ 0`. -/
theorem hasSum_weakIncFubiniLuckyCount_prod_div_factorial_complex {q : ℂ} (hq : 1 + q ≠ 0)
    (z : ℂ) :
    HasSum (fun p : ℕ × ℕ ↦
      (weakIncFubiniLuckyCount p.1 p.2 : ℂ) * q ^ p.2 * z ^ p.1 / (p.1.factorial : ℂ))
      ((1 + Complex.exp ((1 + q) * z) * q) / (1 + q)) :=
  hasSum_prod_div_factorial_complex weakIncFubiniLuckyCount
    (fun _ _ h ↦ weakIncFubiniLuckyCount_eq_zero_of_lt h)
    (hasSum_weakIncFubiniLuckyCount_div_factorial (by positivity) ‖z‖).summable
    (hasSum_weakIncFubiniLuckyCount_div_factorial_complex hq z)

/-- Real bivariate (`ℕ × ℕ`) EGF for `weakIncFubiniLuckyCount` when `1 + q ≠ 0`. -/
theorem hasSum_weakIncFubiniLuckyCount_prod_div_factorial {q : ℝ} (hq : 1 + q ≠ 0) (x : ℝ) :
    HasSum (fun p : ℕ × ℕ ↦
      (weakIncFubiniLuckyCount p.1 p.2 : ℝ) * q ^ p.2 * x ^ p.1 / (p.1.factorial : ℝ))
      ((1 + Real.exp ((1 + q) * x) * q) / (1 + q)) :=
  hasSum_real_of_complex _ <| by
    simpa [Complex.ofReal_exp] using
      hasSum_weakIncFubiniLuckyCount_prod_div_factorial_complex (q := (q : ℂ))
        (by exact_mod_cast hq) (x : ℂ)

/-- Real EGF for `(weaklyIncFubiniRankings n).card`. -/
theorem hasSum_card_weaklyIncFubiniRankings_div_factorial (x : ℝ) :
    HasSum (fun n : ℕ ↦ ((weaklyIncFubiniRankings n).card : ℝ) * x ^ n / (n.factorial : ℝ))
      ((1 + Real.exp (2 * x)) / 2) := by
  have h1 := hasSum_weakIncFubiniLuckyCount_div_factorial (q := 1) (by norm_num) x
  rw [show (1 + Real.exp ((1 + 1) * x) * 1) / (1 + 1) = (1 + Real.exp (2 * x)) / 2 by ring_nf]
    at h1
  refine h1.congr_fun fun n ↦ ?_; simp [← Nat.cast_sum, sum_weakIncFubiniLuckyCount_eq_card]

/-- Complex EGF for `(weaklyIncFubiniRankings n).card`. -/
theorem hasSum_card_weaklyIncFubiniRankings_div_factorial_complex (z : ℂ) :
    HasSum (fun n : ℕ ↦ ((weaklyIncFubiniRankings n).card : ℂ) * z ^ n / (n.factorial : ℂ))
      ((1 + Complex.exp (2 * z)) / 2) := by
  have h1 := hasSum_weakIncFubiniLuckyCount_div_factorial_complex (q := 1) (by norm_num) z
  rw [show (1 + Complex.exp ((1 + 1) * z) * 1) / (1 + 1) =
      (1 + Complex.exp (2 * z)) / 2 by ring_nf] at h1
  refine h1.congr_fun fun n ↦ ?_; simp [← Nat.cast_sum, sum_weakIncFubiniLuckyCount_eq_card]

end WeaklyIncreasingFubini

/-! ### 3. Transfers to unit interval parking functions (`UPF_n`, `UPF_n^↑`) and witnesses -/

section UnitIntervalTransfers

/-- `f_UPF(n, k) = k! * S(n, k)` (`main.tex:663`). -/
theorem upfLuckyCount_eq_factorial_mul_stirlingSecond (n k : ℕ) :
    upfLuckyCount n k = k.factorial * n.stirlingSecond k := by
  rw [upfLuckyCount_eq_fubiniLuckyCount, fubiniLuckyCount_eq_factorial_mul_stirlingSecond]

/-- `|UPF_n| = orderedBell n` (`main.tex:651`). -/
theorem card_unitIntervalParkingFunctions_eq_orderedBell (n : ℕ) :
    (Combinatorics.unitIntervalParkingFunctions n).card = Nat.orderedBell n := by
  rw [card_unitIntervalParkingFunctions_eq_card_fubiniRankings, card_fubiniRankings_eq_orderedBell]

/-- Transfer of the lucky polynomial `L_{UPF_n}(q) = L_{FR_n}(q)` (`main.tex:218, 661`). -/
theorem luckyPoly_unitIntervalParkingFunctions_eq_fubiniRankings {R : Type*} [CommSemiring R]
    (n : ℕ) :
    luckyPoly R (Combinatorics.unitIntervalParkingFunctions n) =
      luckyPoly R (fubiniRankings n) := by
  rw [luckyPoly_eq_sum_filter, luckyPoly_eq_sum_filter]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← upfLuckyCount_def, ← fubiniLuckyCount_def, upfLuckyCount_eq_fubiniLuckyCount]

/-- Transfer of expected lucky cars `𝔼[lucky(α) : α ∈ UPF_n] = 𝔼[lucky(α) : α ∈ FR_n]`
(`main.tex:218, 661`). -/
theorem expectedLucky_unitIntervalParkingFunctions_eq_fubiniRankings (n : ℕ) :
    expectedLucky (Combinatorics.unitIntervalParkingFunctions n) =
      expectedLucky (fubiniRankings n) := by
  rw [expectedLucky_eq_sum_filter, expectedLucky_eq_sum_filter,
    card_unitIntervalParkingFunctions_eq_card_fubiniRankings]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← upfLuckyCount_def, ← fubiniLuckyCount_def, upfLuckyCount_eq_fubiniLuckyCount]

/-- Asymptotic `𝔼[lucky(α) : α ∈ UPF_n] ~ n / (2 * log 2)` (`main.tex:218, 661`). -/
theorem isEquivalent_expectedLucky_unitIntervalParkingFunctions :
    (fun n : ℕ ↦ expectedLucky (Combinatorics.unitIntervalParkingFunctions n)) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) / (2 * Real.log 2)) := by
  simpa only [expectedLucky_unitIntervalParkingFunctions_eq_fubiniRankings] using
    isEquivalent_expectedLucky_fubiniRankings

/-- Binomial formula `f_UPF^↑(n, k) = C(n - 1, k - 1)` for `1 ≤ n` and `1 ≤ k`
(`main.tex:668`). -/
theorem weakIncUpfLuckyCount_eq_choose {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    weakIncUpfLuckyCount n k = (n - 1).choose (k - 1) := by
  rw [weakIncUpfLuckyCount_eq_weakIncFubiniLuckyCount, weakIncFubiniLuckyCount_eq_choose hn hk]

/-- Total cardinality `|UPF_n^↑| = 2 ^ (n - 1)` (`main.tex:667`). -/
theorem card_weaklyIncUnitIntervalPFs_eq (n : ℕ) :
    (weaklyIncUnitIntervalPFs n).card = 2 ^ (n - 1) := by
  rw [card_weaklyIncUnitIntervalPFs_eq_card_weaklyIncFubiniRankings, card_weaklyIncFubiniRankings]

private lemma luckyPoly_weaklyIncUnitIntervalPFs_eq_fubini {R : Type*} [CommSemiring R] (n : ℕ) :
    luckyPoly R (weaklyIncUnitIntervalPFs n) = luckyPoly R (weaklyIncFubiniRankings n) := by
  rw [luckyPoly_eq_sum_filter, luckyPoly_eq_sum_filter]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← weakIncUpfLuckyCount_def, ← weakIncFubiniLuckyCount_def,
    weakIncUpfLuckyCount_eq_weakIncFubiniLuckyCount]

/-- Empty-ranking base case `L_{UPF_0^↑}(q) = 1` (`main.tex:667`). -/
theorem luckyPoly_weaklyIncUnitIntervalPFs_zero {R : Type*} [CommSemiring R] :
    luckyPoly R (weaklyIncUnitIntervalPFs 0) = 1 := by
  rw [luckyPoly_weaklyIncUnitIntervalPFs_eq_fubini, luckyPoly_weaklyIncFubiniRankings_zero]

/-- Closed form `L_{UPF_n^↑}(q) = q * (q + 1) ^ (n - 1)` for `1 ≤ n` (`main.tex:667`). -/
theorem luckyPoly_weaklyIncUnitIntervalPFs_eq {R : Type*} [CommSemiring R] {n : ℕ}
    (hn : 1 ≤ n) :
    luckyPoly R (weaklyIncUnitIntervalPFs n) =
      (Polynomial.X : Polynomial R) * (Polynomial.X + 1) ^ (n - 1) := by
  rw [luckyPoly_weaklyIncUnitIntervalPFs_eq_fubini, luckyPoly_weaklyIncFubiniRankings_eq hn]

/-- Expected lucky count `𝔼[lucky(α) : α ∈ UPF_n^↑] = (n + 1) / 2` for `1 ≤ n`
(`main.tex:667`). -/
theorem expectedLucky_weaklyIncUnitIntervalPFs_eq {n : ℕ} (hn : 1 ≤ n) :
    expectedLucky (weaklyIncUnitIntervalPFs n) = ((n : ℝ) + 1) / 2 := by
  have heq :
      expectedLucky (weaklyIncUnitIntervalPFs n) = expectedLucky (weaklyIncFubiniRankings n) := by
    rw [expectedLucky_eq_sum_filter, expectedLucky_eq_sum_filter,
      card_weaklyIncUnitIntervalPFs_eq_card_weaklyIncFubiniRankings]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← weakIncUpfLuckyCount_def, ← weakIncFubiniLuckyCount_def,
      weakIncUpfLuckyCount_eq_weakIncFubiniLuckyCount]
  rw [heq, expectedLucky_weaklyIncFubiniRankings_eq hn]

/-- Concrete witnesses matching `main.tex:375-377, 468, 485`. -/
theorem fubiniPolyAndInc_witness :
    (luckyPoly ℕ (fubiniRankings 1) = Polynomial.X) ∧
      (luckyPoly ℕ (fubiniRankings 2) = 2 * Polynomial.X ^ 2 + Polynomial.X) ∧
      (luckyPoly ℕ (fubiniRankings 3) =
        6 * Polynomial.X ^ 3 + 6 * Polynomial.X ^ 2 + Polynomial.X) ∧
      weakIncFubiniLuckyCount 1 1 = 1 ∧
      weakIncFubiniLuckyCount 5 2 = 4 ∧
      (weaklyIncFubiniRankings 5).card = 16 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : Nat.stirlingSecond 1 1 = 1 := by decide
    simp [luckyPoly_fubiniRankings_eq, sum_range_succ, Nat.stirlingSecond_succ_zero, h1]
  · have h2 : Nat.stirlingSecond 2 1 = 1 ∧ Nat.stirlingSecond 2 2 = 1 := by decide
    simp [luckyPoly_fubiniRankings_eq, sum_range_succ, Nat.stirlingSecond_succ_zero,
      h2.1, h2.2]; ring
  · have h3 : Nat.stirlingSecond 3 1 = 1 ∧ Nat.stirlingSecond 3 2 = 3 ∧
        Nat.stirlingSecond 3 3 = 1 := by decide
    simp [luckyPoly_fubiniRankings_eq, sum_range_succ, Nat.stirlingSecond_succ_zero,
      h3.1, h3.2.1, h3.2.2]; ring
  · rw [weakIncFubiniLuckyCount_eq_choose le_rfl le_rfl]; decide
  · rw [weakIncFubiniLuckyCount_eq_choose (by decide) (by decide)]; decide
  · rw [card_weaklyIncFubiniRankings]; decide

end UnitIntervalTransfers

end Papers.arxiv_2510_27574
