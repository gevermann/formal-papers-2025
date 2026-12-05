module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hartosh Singh Bal, "Constancy of an
   Infinite Cyclotomic Product via Ramanujan Sums", arXiv:2511.16975 (v2),
   https://arxiv.org/abs/2511.16975v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16975.TwoSquaresAndTheta
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Section 3 Infinite Cyclotomic Products and the `π / 4` Quotient Identity

Unconditional formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of the Section 3 logarithmic, paired infinite-product, and `π / 4` cyclotomic
quotient identities from Hartosh Singh Bal, *"Constancy of an Infinite Cyclotomic Product via
Ramanujan Sums"* (`arXiv:2511.16975v2`, `arxivupdate__1_.tex`,
Section 3, lines 328–386).

Main declarations in `Papers.arxiv_2511_16975`:
`section3_logarithmic_identity`, `section3_paired_logarithmic_identity`,
`section3_paired_logarithmic_identity_ofReal`, `section3_infinite_product_identity`,
`section3_infinite_product_identity_ofReal`, `section3PiDivFourDenominator`,
`section3PiDivFourDenominator_def`, `tendsto_section3PiDivFourDenominator`,
`section3_pi_div_four_numerator_ne_zero_of_Ioo`,
`section3_pi_div_four_denominator_ne_zero_of_Ioo`, `section3_pi_div_four_identity`, and
`section3_pi_div_four_identity_of_Ioo`.
-/

open Filter Topology

namespace Papers.arxiv_2511_16975

public section

private lemma card_divisors_filter_le (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((n + 1).divisors.filter p).card ≤ n + 1 := by
  have hsub : (n + 1).divisors.filter p ⊆ Finset.Icc 1 (n + 1) := fun d hd ↦ by
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    exact Finset.mem_Icc.mpr
      ⟨Nat.pos_of_dvd_of_pos hd.1.1 (Nat.succ_pos n), Nat.le_of_dvd (Nat.succ_pos n) hd.1.1⟩
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma exists_bound_alternating_odd_ramanujanSum_div :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n M : ℕ),
      |∑ i ∈ Finset.range (M + 1),
        (-1 : ℝ) ^ i * (ArithmeticFunction.ramanujanSum (n + 1) (2 * i + 1) : ℝ) /
          (2 * i + 1 : ℝ)| ≤ B * ((n + 1 : ℕ) : ℝ) := by
  have hrange : Tendsto (fun K : ℕ ↦ ∑ j ∈ Finset.range K,
        (-1 : ℝ) ^ j * (ArithmeticFunction.moebius (2 * j + 1) : ℝ) / (2 * j + 1 : ℝ))
      atTop (𝓝 (4 / Real.pi)) := by
    have h0 := ArithmeticFunction.oddMoebiusAlternatingReciprocalSumEq
    rw [ArithmeticFunction.OddMoebiusAlternatingReciprocalSumEq_def, tendsto_atTop'] at h0
    rw [tendsto_atTop']
    intro s hs; obtain ⟨N₀, hN₀⟩ := h0 s hs
    refine ⟨N₀ + 1, fun K hK ↦ ?_⟩
    obtain ⟨J, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
    exact hN₀ J (by omega)
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hrange).subset_closedBall 0
  refine ⟨max C 0, le_max_right C 0, fun n M ↦ ?_⟩
  have hB : ∀ K : ℕ, |∑ j ∈ Finset.range K, (-1 : ℝ) ^ j *
      (ArithmeticFunction.moebius (2 * j + 1) : ℝ) / (2 * j + 1 : ℝ)| ≤ max C 0 := fun K ↦ by
    have hmem := hC ⟨K, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    exact hmem.trans (le_max_left C 0)
  rw [ArithmeticFunction.sum_range_alternating_odd_ramanujanSum_div_eq (Nat.succ_pos n) M]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm_le : ∀ d ∈ (n + 1).divisors.filter Odd,
      |(-1 : ℝ) ^ ((d - 1) / 2) *
        ∑ j ∈ (Finset.range (M + 1)).filter (fun j ↦ (2 * j + 1) * d ≤ 2 * M + 1),
          (-1 : ℝ) ^ j * (ArithmeticFunction.moebius (2 * j + 1) : ℝ) / (2 * j + 1 : ℝ)| ≤
        max C 0 := fun d hd ↦ by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hdpos : 0 < d := (Finset.mem_filter.mp hd).2.pos
    rw [show (Finset.range (M + 1)).filter (fun j ↦ (2 * j + 1) * d ≤ 2 * M + 1) =
        Finset.range (((2 * M + 1) / d + 1) / 2) by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; constructor
      · rintro ⟨_, hle⟩
        have := (Nat.le_div_iff_mul_le hdpos).mpr hle; omega
      · intro hlt
        have hle := (Nat.le_div_iff_mul_le hdpos).mp (by omega : 2 * j + 1 ≤ (2 * M + 1) / d)
        have := Nat.le_mul_of_pos_right (2 * j + 1) hdpos; exact ⟨by omega, hle⟩]
    exact hB _
  calc ∑ d ∈ (n + 1).divisors.filter Odd, _
      ≤ ∑ _d ∈ (n + 1).divisors.filter Odd, max C 0 := Finset.sum_le_sum hterm_le
    _ = (((n + 1).divisors.filter Odd).card : ℝ) * max C 0 := by simp
    _ ≤ ((n + 1 : ℕ) : ℝ) * max C 0 := by
        gcongr; exact Nat.cast_le.mpr (card_divisors_filter_le n Odd)
    _ = max C 0 * ((n + 1 : ℕ) : ℝ) := mul_comm _ _

private lemma ramanujan_twoSquares_identity_complex {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun M : ℕ ↦ (Real.pi : ℂ) * ∑ i ∈ Finset.range (M + 1),
        (-1 : ℂ) ^ i * (ArithmeticFunction.ramanujanSum n (2 * i + 1) : ℂ) /
          ((2 * i + 1 : ℕ) : ℂ))
      atTop (𝓝 (twoSquaresCount n : ℂ)) := by
  have hR := (Complex.continuous_ofReal.tendsto (twoSquaresCount n : ℝ)).comp
    (ramanujan_twoSquares_identity hn)
  refine hR.congr fun M ↦ ?_
  dsimp only [Function.comp_apply]; push_cast; rfl

private lemma summable_pi_mul_norm_pow {z : ℂ} (hz : ‖z‖ < 1) (C : ℝ) :
    Summable (fun n : ℕ ↦ C * ‖z‖ ^ (n + 1)) :=
  ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg z) hz)).mul_left C

private lemma sum_tsum_eq_tsum_sum_nat {α : Type*} (s : Finset ℕ) (f : ℕ → α → ℂ)
    (hf : ∀ i ∈ s, Summable (f i)) :
    (∑ i ∈ s, ∑' a, f i a) = ∑' a, ∑ i ∈ s, f i a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj),
      ← (hf i (Finset.mem_insert_self i s)).tsum_add
        (summable_sum fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]
    exact tsum_congr fun a ↦ (Finset.sum_insert hi (f := fun j ↦ f j a)).symm

/-- Section 3 logarithmic convergence identity on `‖z‖ < 1`:
`π * ∑_{i=0}^M (-1)^{i+1} log Φ̂_{2i+1}(z) / (2i + 1) →
  4 * ∑_{i=0}^∞ (-1)^{i+1} log(1 - z^{2i+1}) / (2i + 1)`. -/
theorem section3_logarithmic_identity {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun M : ℕ ↦ (Real.pi : ℂ) * ∑ i ∈ Finset.range (M + 1),
        (-1 : ℂ) ^ (i + 1) * (logPhiHat (2 * i + 1) z / ((2 * i + 1 : ℕ) : ℂ)))
      atTop (𝓝 (4 * ∑' i : ℕ, (-1 : ℂ) ^ (i + 1) *
        (Complex.log (1 - z ^ (2 * i + 1)) / ((2 * i + 1 : ℕ) : ℂ)))) := by
  let f : ℕ → ℕ → ℂ := fun i n ↦
    (((-1 : ℂ) ^ i * (ArithmeticFunction.ramanujanSum (n + 1) (2 * i + 1) : ℂ) /
      ((2 * i + 1 : ℕ) : ℂ)) / ((n + 1 : ℕ) : ℂ)) * z ^ (n + 1)
  have hf_summ : ∀ i : ℕ, Summable (f i) := fun i ↦ by
    have h0 := (summable_ramanujanSum_div_mul_pow (Nat.succ_pos (2 * i)) hz).mul_left
      ((-1 : ℂ) ^ i / ((2 * i + 1 : ℕ) : ℂ))
    refine h0.congr fun n ↦ ?_
    dsimp only [f]; ring
  have hterm_eq : ∀ i : ℕ,
      (-1 : ℂ) ^ (i + 1) * (logPhiHat (2 * i + 1) z / ((2 * i + 1 : ℕ) : ℂ)) =
        ∑' n : ℕ, f i n := fun i ↦ by
    rw [logPhiHat_def, show (-1 : ℂ) ^ (i + 1) *
        ((-∑' n : ℕ, ((ArithmeticFunction.ramanujanSum (n + 1) (2 * i + 1) : ℂ) /
          ((n + 1 : ℕ) : ℂ)) * z ^ (n + 1)) / ((2 * i + 1 : ℕ) : ℂ)) =
        ((-1 : ℂ) ^ i / ((2 * i + 1 : ℕ) : ℂ)) *
          ∑' n : ℕ, ((ArithmeticFunction.ramanujanSum (n + 1) (2 * i + 1) : ℂ) /
            ((n + 1 : ℕ) : ℂ)) * z ^ (n + 1) by rw [pow_succ]; ring, ← tsum_mul_left]
    exact tsum_congr fun n ↦ by dsimp only [f]; ring
  have hrew : ∀ M : ℕ,
      (Real.pi : ℂ) * ∑ i ∈ Finset.range (M + 1),
        (-1 : ℂ) ^ (i + 1) * (logPhiHat (2 * i + 1) z / ((2 * i + 1 : ℕ) : ℂ)) =
      ∑' n : ℕ,
        (((Real.pi : ℂ) * ∑ i ∈ Finset.range (M + 1),
          (-1 : ℂ) ^ i * (ArithmeticFunction.ramanujanSum (n + 1) (2 * i + 1) : ℂ) /
            ((2 * i + 1 : ℕ) : ℂ)) / ((n + 1 : ℕ) : ℂ)) * z ^ (n + 1) := by
    intro M
    simp_rw [hterm_eq]
    rw [sum_tsum_eq_tsum_sum_nat (Finset.range (M + 1)) f (fun i _ ↦ hf_summ i), ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    dsimp only [f]
    rw [← Finset.sum_mul, ← Finset.sum_div]
    ring
  rw [four_mul_tsum_alternating_log_one_sub_odd_pow hz]
  simp_rw [hrew]
  obtain ⟨B, _, hunif⟩ := exists_bound_alternating_odd_ramanujanSum_div
  refine tendsto_tsum_of_dominated_convergence (summable_pi_mul_norm_pow hz (Real.pi * B))
    (fun n ↦ ?_) (Filter.Eventually.of_forall fun M n ↦ ?_)
  · exact ((ramanujan_twoSquares_identity_complex (Nat.succ_pos n)).div_const
      ((n + 1 : ℕ) : ℂ)).mul_const (z ^ (n + 1))
  · have hcast :
        (Real.pi : ℂ) * ∑ i ∈ Finset.range (M + 1),
          (-1 : ℂ) ^ i * (ArithmeticFunction.ramanujanSum (n + 1) (2 * i + 1) : ℂ) /
            ((2 * i + 1 : ℕ) : ℂ) =
        ((Real.pi * ∑ i ∈ Finset.range (M + 1),
          (-1 : ℝ) ^ i * (ArithmeticFunction.ramanujanSum (n + 1) (2 * i + 1) : ℝ) /
            (2 * i + 1 : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    rw [hcast, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast,
      abs_mul, abs_of_pos Real.pi_pos, norm_pow]
    calc Real.pi * |∑ i ∈ Finset.range (M + 1),
          (-1 : ℝ) ^ i * (ArithmeticFunction.ramanujanSum (n + 1) (2 * i + 1) : ℝ) /
            (2 * i + 1 : ℝ)| / ((n + 1 : ℕ) : ℝ) * ‖z‖ ^ (n + 1)
        ≤ Real.pi * (B * ((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) * ‖z‖ ^ (n + 1) := by
          gcongr; exact hunif n M
      _ = Real.pi * B * ‖z‖ ^ (n + 1) := by field_simp [hn1_pos.ne']

private lemma sum_range_paired_eq_sum_range_two_mul (f : ℕ → ℂ) (M : ℕ) :
    ∑ i ∈ Finset.range (M + 1), (f (2 * i + 1) - f (2 * i)) =
      ∑ k ∈ Finset.range (2 * (M + 1)), (-1 : ℂ) ^ (k + 1) * f k := by
  induction M with
  | zero => simp [Finset.sum_range_succ]; ring
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (M + 2) = (2 * (M + 1) + 1) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : (-1 : ℂ) ^ (2 * (M + 1) + 1) = -1 := by
      rw [pow_succ, show 2 * (M + 1) = 2 * (M + 1) from rfl, pow_mul]; norm_num
    have h2 : (-1 : ℂ) ^ (2 * (M + 1) + 1 + 1) = 1 := by
      rw [show 2 * (M + 1) + 1 + 1 = 2 * (M + 2) by omega, pow_mul]; norm_num
    rw [h1, h2]
    ring

private lemma norm_pow_odd_lt_one {z : ℂ} (hz : ‖z‖ < 1) (k : ℕ) :
    ‖z ^ (2 * k + 1)‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg z) hz (Nat.succ_ne_zero _)

private lemma one_sub_pow_odd_ne_zero {z : ℂ} (hz : ‖z‖ < 1) (k : ℕ) :
    1 - z ^ (2 * k + 1) ≠ 0 := by
  intro h0
  have h1 : z ^ (2 * k + 1) = 1 := (sub_eq_zero.mp h0).symm
  have hnorm := norm_pow_odd_lt_one hz k
  rw [h1, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

private lemma summable_alternating_log_one_sub_odd_pow {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun i : ℕ ↦
      (-1 : ℂ) ^ (i + 1) * (Complex.log (1 - z ^ (2 * i + 1)) / ((2 * i + 1 : ℕ) : ℂ))) := by
  have h1mz : 0 < 1 - ‖z‖ := sub_pos.mpr hz
  have hgeom : Summable (fun i : ℕ ↦ ((1 - ‖z‖)⁻¹ / 2 + 1) * ‖z‖ ^ (2 * i + 1)) := by
    have h0 : Summable (fun i : ℕ ↦ ‖z‖ ^ (2 * i + 1)) := by
      refine Summable.of_nonneg_of_le (fun i ↦ pow_nonneg (norm_nonneg z) _) (fun i ↦ ?_)
        (summable_geometric_of_lt_one (norm_nonneg z) hz)
      exact pow_le_pow_of_le_one (norm_nonneg z) hz.le (by omega)
    exact h0.mul_left ((1 - ‖z‖)⁻¹ / 2 + 1)
  refine Summable.of_norm_bounded hgeom fun i ↦ ?_
  have h1 := Complex.norm_log_one_add_le (norm_neg (z ^ (2 * i + 1)) ▸ norm_pow_odd_lt_one hz i)
  rw [← sub_eq_add_neg, norm_neg, norm_pow] at h1
  have hpow_le : ‖z‖ ^ (2 * i + 1) ≤ ‖z‖ := pow_le_of_le_one (norm_nonneg z) hz.le (by omega)
  have hpow_sq : (‖z‖ ^ (2 * i + 1)) ^ 2 ≤ ‖z‖ ^ (2 * i + 1) := by
    rw [sq]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg z) _) (hpow_le.trans hz.le)
  have hinv : (1 - ‖z‖ ^ (2 * i + 1))⁻¹ ≤ (1 - ‖z‖)⁻¹ :=
    inv_anti₀ h1mz (by linarith)
  have hinv_nn : 0 ≤ (1 - ‖z‖ ^ (2 * i + 1))⁻¹ := by
    have hlt := norm_pow_odd_lt_one hz i
    rw [norm_pow] at hlt
    positivity
  have hbound : ‖Complex.log (1 - z ^ (2 * i + 1))‖ ≤
      ((1 - ‖z‖)⁻¹ / 2 + 1) * ‖z‖ ^ (2 * i + 1) := by
    calc ‖Complex.log (1 - z ^ (2 * i + 1))‖
        ≤ (‖z‖ ^ (2 * i + 1)) ^ 2 * (1 - ‖z‖ ^ (2 * i + 1))⁻¹ / 2 + ‖z‖ ^ (2 * i + 1) := h1
      _ ≤ ‖z‖ ^ (2 * i + 1) * (1 - ‖z‖)⁻¹ / 2 + ‖z‖ ^ (2 * i + 1) := by gcongr
      _ = ((1 - ‖z‖)⁻¹ / 2 + 1) * ‖z‖ ^ (2 * i + 1) := by ring
  have hi1 : (1 : ℝ) ≤ ((2 * i + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos _)
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_div, Complex.norm_natCast]
  exact (div_le_self (norm_nonneg _) hi1).trans hbound

private lemma tendsto_two_mul_succ_atTop : Tendsto (fun M : ℕ ↦ 2 * (M + 1)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun M hM ↦ by omega⟩

private lemma tendsto_two_mul_add_one_atTop : Tendsto (fun M : ℕ ↦ 2 * M + 1) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun M hM ↦ by omega⟩

/-- Section 3 paired `(4i + 3, 4i + 1)` logarithmic convergence identities on `‖z‖ < 1`. -/
theorem section3_paired_logarithmic_identity {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun M : ℕ ↦ ∑ i ∈ Finset.range (M + 1),
        ((4 : ℂ) / ((4 * i + 3 : ℕ) : ℂ) * Complex.log (1 - z ^ (4 * i + 3)) -
         (4 : ℂ) / ((4 * i + 1 : ℕ) : ℂ) * Complex.log (1 - z ^ (4 * i + 1))))
      atTop (𝓝 (4 * ∑' i : ℕ, (-1 : ℂ) ^ (i + 1) *
        (Complex.log (1 - z ^ (2 * i + 1)) / ((2 * i + 1 : ℕ) : ℂ)))) ∧
    Tendsto (fun M : ℕ ↦ ∑ i ∈ Finset.range (M + 1),
        ((Real.pi : ℂ) / ((4 * i + 3 : ℕ) : ℂ) * logPhiHat (4 * i + 3) z -
         (Real.pi : ℂ) / ((4 * i + 1 : ℕ) : ℂ) * logPhiHat (4 * i + 1) z))
      atTop (𝓝 (4 * ∑' i : ℕ, (-1 : ℂ) ^ (i + 1) *
        (Complex.log (1 - z ^ (2 * i + 1)) / ((2 * i + 1 : ℕ) : ℂ)))) := by
  refine ⟨?_, ?_⟩
  · have hsum :=
      ((summable_alternating_log_one_sub_odd_pow hz).hasSum.tendsto_sum_nat.comp
        tendsto_two_mul_succ_atTop).const_mul (4 : ℂ)
    refine hsum.congr fun M ↦ ?_
    dsimp only [Function.comp_apply]
    calc 4 * ∑ k ∈ Finset.range (2 * (M + 1)),
          (-1 : ℂ) ^ (k + 1) * (Complex.log (1 - z ^ (2 * k + 1)) / ((2 * k + 1 : ℕ) : ℂ))
        = ∑ k ∈ Finset.range (2 * (M + 1)),
            (-1 : ℂ) ^ (k + 1) *
              ((4 : ℂ) / ((2 * k + 1 : ℕ) : ℂ) * Complex.log (1 - z ^ (2 * k + 1))) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ i ∈ Finset.range (M + 1),
            ((4 : ℂ) / ((4 * i + 3 : ℕ) : ℂ) * Complex.log (1 - z ^ (4 * i + 3)) -
             (4 : ℂ) / ((4 * i + 1 : ℕ) : ℂ) * Complex.log (1 - z ^ (4 * i + 1))) := by
            rw [← sum_range_paired_eq_sum_range_two_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have ha : 2 * (2 * i + 1) + 1 = 4 * i + 3 := by omega
            have hb : 2 * (2 * i) + 1 = 4 * i + 1 := by omega
            rw [ha, hb]
  · have hlog := (section3_logarithmic_identity hz).comp tendsto_two_mul_add_one_atTop
    refine hlog.congr fun M ↦ ?_
    dsimp only [Function.comp_apply]
    rw [show 2 * M + 1 + 1 = 2 * (M + 1) by omega]
    calc (Real.pi : ℂ) * ∑ k ∈ Finset.range (2 * (M + 1)),
          (-1 : ℂ) ^ (k + 1) * (logPhiHat (2 * k + 1) z / ((2 * k + 1 : ℕ) : ℂ))
        = ∑ k ∈ Finset.range (2 * (M + 1)),
            (-1 : ℂ) ^ (k + 1) *
              ((Real.pi : ℂ) / ((2 * k + 1 : ℕ) : ℂ) * logPhiHat (2 * k + 1) z) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ i ∈ Finset.range (M + 1),
            ((Real.pi : ℂ) / ((4 * i + 3 : ℕ) : ℂ) * logPhiHat (4 * i + 3) z -
             (Real.pi : ℂ) / ((4 * i + 1 : ℕ) : ℂ) * logPhiHat (4 * i + 1) z) := by
            rw [← sum_range_paired_eq_sum_range_two_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have ha : 2 * (2 * i + 1) + 1 = 4 * i + 3 := by omega
            have hb : 2 * (2 * i) + 1 = 4 * i + 1 := by omega
            rw [ha, hb]

/-- Section 3 paired `(4i + 3, 4i + 1)` logarithmic convergence identities for `x ∈ (-1, 1)`,
using principal complex logarithms of `Φ_{4i+3}(x)` and `Φ̂_{4i+1}(x)`. -/
theorem section3_paired_logarithmic_identity_ofReal {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    Tendsto (fun M : ℕ ↦ ∑ i ∈ Finset.range (M + 1),
        ((4 : ℂ) / ((4 * i + 3 : ℕ) : ℂ) * Complex.log (1 - (x : ℂ) ^ (4 * i + 3)) -
         (4 : ℂ) / ((4 * i + 1 : ℕ) : ℂ) * Complex.log (1 - (x : ℂ) ^ (4 * i + 1))))
      atTop (𝓝 (4 * ∑' i : ℕ, (-1 : ℂ) ^ (i + 1) *
        (Complex.log (1 - (x : ℂ) ^ (2 * i + 1)) / ((2 * i + 1 : ℕ) : ℂ)))) ∧
    Tendsto (fun M : ℕ ↦ ∑ i ∈ Finset.range (M + 1),
        ((Real.pi : ℂ) / ((4 * i + 3 : ℕ) : ℂ) *
          Complex.log ((Polynomial.cyclotomic (4 * i + 3) ℂ).eval (x : ℂ)) -
         (Real.pi : ℂ) / ((4 * i + 1 : ℕ) : ℂ) * Complex.log (phiHat (4 * i + 1) (x : ℂ))))
      atTop (𝓝 (4 * ∑' i : ℕ, (-1 : ℂ) ^ (i + 1) *
        (Complex.log (1 - (x : ℂ) ^ (2 * i + 1)) / ((2 * i + 1 : ℕ) : ℂ)))) := by
  have hx_norm : ‖(x : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using abs_lt.mpr hx
  have h := section3_paired_logarithmic_identity hx_norm
  refine ⟨h.1, h.2.congr fun M ↦ Finset.sum_congr rfl fun i _ ↦ ?_⟩
  rw [logPhiHat_ofReal_eq_log_cyclotomic (by omega : 2 ≤ 4 * i + 3) hx,
    logPhiHat_ofReal_eq_log (by omega : 1 ≤ 4 * i + 1) hx]

/-- Section 3 paired infinite product identity on `‖z‖ < 1`: both the `(1 - z^n)` product and
the cyclotomic `phiHatRpow` product converge to the same exponential limit. -/
theorem section3_infinite_product_identity {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun M : ℕ ↦ ∏ i ∈ Finset.range (M + 1),
        ((1 - z ^ (4 * i + 3)) ^ ((4 : ℂ) / ((4 * i + 3 : ℕ) : ℂ)) /
         (1 - z ^ (4 * i + 1)) ^ ((4 : ℂ) / ((4 * i + 1 : ℕ) : ℂ))))
      atTop (𝓝 (Complex.exp (4 * ∑' i : ℕ, (-1 : ℂ) ^ (i + 1) *
        (Complex.log (1 - z ^ (2 * i + 1)) / ((2 * i + 1 : ℕ) : ℂ))))) ∧
    Tendsto (fun M : ℕ ↦ ∏ i ∈ Finset.range (M + 1),
        (phiHatRpow (4 * i + 3) (Real.pi / ((4 * i + 3 : ℕ) : ℝ)) z /
         phiHatRpow (4 * i + 1) (Real.pi / ((4 * i + 1 : ℕ) : ℝ)) z))
      atTop (𝓝 (Complex.exp (4 * ∑' i : ℕ, (-1 : ℂ) ^ (i + 1) *
        (Complex.log (1 - z ^ (2 * i + 1)) / ((2 * i + 1 : ℕ) : ℂ))))) := by
  have hlog := section3_paired_logarithmic_identity hz
  refine ⟨?_, ?_⟩
  · have hexp := (Complex.continuous_exp.tendsto _).comp hlog.1
    refine hexp.congr fun M ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have h3 : 1 - z ^ (4 * i + 3) ≠ 0 := by
      simpa [show 2 * (2 * i + 1) + 1 = 4 * i + 3 by omega] using
        one_sub_pow_odd_ne_zero hz (2 * i + 1)
    have h1 : 1 - z ^ (4 * i + 1) ≠ 0 := by
      simpa [show 2 * (2 * i) + 1 = 4 * i + 1 by omega] using
        one_sub_pow_odd_ne_zero hz (2 * i)
    rw [Complex.exp_sub, Complex.cpow_def_of_ne_zero h3, Complex.cpow_def_of_ne_zero h1]
    congr 2 <;> ring
  · have hexp := (Complex.continuous_exp.tendsto _).comp hlog.2
    refine hexp.congr fun M ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Complex.exp_sub, phiHatRpow_eq_exp_mul_logPhiHat, phiHatRpow_eq_exp_mul_logPhiHat]
    push_cast
    rfl

/-- Section 3 paired infinite product identity for real `x ∈ (-1, 1)` with principal complex
powers of `Φ_{4i+3}(x)` and `Φ̂_{4i+1}(x)`. -/
theorem section3_infinite_product_identity_ofReal {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    Tendsto (fun M : ℕ ↦ ∏ i ∈ Finset.range (M + 1),
        ((1 - (x : ℂ) ^ (4 * i + 3)) ^ ((4 : ℂ) / ((4 * i + 3 : ℕ) : ℂ)) /
         (1 - (x : ℂ) ^ (4 * i + 1)) ^ ((4 : ℂ) / ((4 * i + 1 : ℕ) : ℂ))))
      atTop (𝓝 (Complex.exp (4 * ∑' i : ℕ, (-1 : ℂ) ^ (i + 1) *
        (Complex.log (1 - (x : ℂ) ^ (2 * i + 1)) / ((2 * i + 1 : ℕ) : ℂ))))) ∧
    Tendsto (fun M : ℕ ↦ ∏ i ∈ Finset.range (M + 1),
        (((Polynomial.cyclotomic (4 * i + 3) ℂ).eval (x : ℂ)) ^
          ((Real.pi / ((4 * i + 3 : ℕ) : ℝ) : ℝ) : ℂ) /
         (phiHat (4 * i + 1) (x : ℂ)) ^
          ((Real.pi / ((4 * i + 1 : ℕ) : ℝ) : ℝ) : ℂ)))
      atTop (𝓝 (Complex.exp (4 * ∑' i : ℕ, (-1 : ℂ) ^ (i + 1) *
        (Complex.log (1 - (x : ℂ) ^ (2 * i + 1)) / ((2 * i + 1 : ℕ) : ℂ))))) := by
  have hx_norm : ‖(x : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using abs_lt.mpr hx
  have h := section3_infinite_product_identity hx_norm
  refine ⟨h.1, h.2.congr fun M ↦ Finset.prod_congr rfl fun i _ ↦ ?_⟩
  rw [phiHatRpow_ofReal_eq_cyclotomic_cpow (by omega : 2 ≤ 4 * i + 3) _ hx,
    phiHatRpow_ofReal_eq_cpow (by omega : 1 ≤ 4 * i + 1) _ hx]

/-- Ordered partial-sum limit of `∑_{i ≥ 0} (-1)^{i+1} log Φ̂_{2i+1}(z) / (2i + 1)` on
`‖z‖ < 1`, forming the denominator of the Section 3 `π / 4` quotient identity. -/
noncomputable def section3PiDivFourDenominator (z : ℂ) : ℂ :=
  Filter.limUnder Filter.atTop (fun M : ℕ ↦ ∑ i ∈ Finset.range (M + 1),
    (-1 : ℂ) ^ (i + 1) * (logPhiHat (2 * i + 1) z / ((2 * i + 1 : ℕ) : ℂ)))

/-- Definitional formula for `section3PiDivFourDenominator`. -/
theorem section3PiDivFourDenominator_def (z : ℂ) :
    section3PiDivFourDenominator z =
      Filter.limUnder Filter.atTop (fun M : ℕ ↦ ∑ i ∈ Finset.range (M + 1),
        (-1 : ℂ) ^ (i + 1) * (logPhiHat (2 * i + 1) z / ((2 * i + 1 : ℕ) : ℂ))) := by rfl

/-- Convergence of the partial sums to `section3PiDivFourDenominator z` on `‖z‖ < 1`. -/
theorem tendsto_section3PiDivFourDenominator {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun M : ℕ ↦ ∑ i ∈ Finset.range (M + 1),
        (-1 : ℂ) ^ (i + 1) * (logPhiHat (2 * i + 1) z / ((2 * i + 1 : ℕ) : ℂ)))
      atTop (𝓝 (section3PiDivFourDenominator z)) := by
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have htend :
      Tendsto (fun M : ℕ ↦ ∑ i ∈ Finset.range (M + 1),
          (-1 : ℂ) ^ (i + 1) * (logPhiHat (2 * i + 1) z / ((2 * i + 1 : ℕ) : ℂ)))
        atTop (𝓝 ((4 * ∑' i : ℕ, (-1 : ℂ) ^ (i + 1) *
          (Complex.log (1 - z ^ (2 * i + 1)) / ((2 * i + 1 : ℕ) : ℂ))) / (Real.pi : ℂ))) := by
    refine ((section3_logarithmic_identity hz).div_const (Real.pi : ℂ)).congr fun M ↦ ?_
    field_simp [hpi0]
  rw [section3PiDivFourDenominator_def, htend.limUnder_eq]
  exact htend

private lemma pi_mul_section3PiDivFourDenominator {z : ℂ} (hz : ‖z‖ < 1) :
    (Real.pi : ℂ) * section3PiDivFourDenominator z =
      4 * ∑' i : ℕ, (-1 : ℂ) ^ (i + 1) *
        (Complex.log (1 - z ^ (2 * i + 1)) / ((2 * i + 1 : ℕ) : ℂ)) :=
  tendsto_nhds_unique ((tendsto_section3PiDivFourDenominator hz).const_mul (Real.pi : ℂ))
    (section3_logarithmic_identity hz)

/-- Non-vanishing of the `π / 4` numerator `∑_{i ≥ 0} (-1)^{i+1} log(1 - x^{2i+1}) / (2i + 1)`
for every real `x ∈ (0, 1)`. -/
theorem section3_pi_div_four_numerator_ne_zero_of_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (∑' i : ℕ, (-1 : ℂ) ^ (i + 1) *
      (Complex.log (1 - (x : ℂ) ^ (2 * i + 1)) / ((2 * i + 1 : ℕ) : ℂ))) ≠ 0 := by
  have hx_norm : ‖(x : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
  have hC := summable_alternating_log_one_sub_odd_pow hx_norm
  have hcast : ∀ i : ℕ,
      (-1 : ℂ) ^ (i + 1) *
        (Complex.log (1 - (x : ℂ) ^ (2 * i + 1)) / ((2 * i + 1 : ℕ) : ℂ)) =
      (((-1 : ℝ) ^ (i + 1) *
        (Real.log (1 - x ^ (2 * i + 1)) / ((2 * i + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
    intro i
    have hpos : 0 < 1 - x ^ (2 * i + 1) := by
      have : x ^ (2 * i + 1) < 1 := pow_lt_one₀ hx.1.le hx.2 (Nat.succ_ne_zero _)
      linarith
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_log hpos.le]
    push_cast
    rfl
  let g : ℕ → ℝ := fun i ↦
    (-1 : ℝ) ^ (i + 1) * (Real.log (1 - x ^ (2 * i + 1)) / ((2 * i + 1 : ℕ) : ℝ))
  have hsummR : Summable g := by
    refine (Complex.reCLM.summable hC).congr fun i ↦ ?_
    rw [hcast i]
    exact Complex.ofReal_re _
  have hpair_pos : ∀ j : ℕ, 0 < g (2 * j) + g (2 * j + 1) := by
    intro j
    dsimp only [g]
    have hs1 : (-1 : ℝ) ^ (2 * j + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have hs2 : (-1 : ℝ) ^ (2 * j + 1 + 1) = 1 := by
      rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, pow_mul]; norm_num
    rw [hs1, hs2, neg_one_mul, one_mul, neg_add_eq_sub]
    have h0a : 0 < 1 - x ^ (2 * (2 * j) + 1) := by
      have : x ^ (2 * (2 * j) + 1) < 1 := pow_lt_one₀ hx.1.le hx.2 (Nat.succ_ne_zero _)
      linarith
    have hpow : x ^ (2 * (2 * j + 1) + 1) < x ^ (2 * (2 * j) + 1) :=
      pow_lt_pow_right_of_lt_one₀ hx.1 hx.2 (by omega)
    have hlog_lt : Real.log (1 - x ^ (2 * (2 * j) + 1)) <
        Real.log (1 - x ^ (2 * (2 * j + 1) + 1)) :=
      Real.log_lt_log h0a (by linarith)
    have hpos_x2 : 0 < x ^ (2 * (2 * j + 1) + 1) := pow_pos hx.1 _
    have hlog_neg : Real.log (1 - x ^ (2 * (2 * j + 1) + 1)) < 0 :=
      Real.log_neg (by linarith) (by linarith)
    have hd1 : (0 : ℝ) < ((2 * (2 * j) + 1 : ℕ) : ℝ) := by positivity
    have hd2 : ((2 * (2 * j) + 1 : ℕ) : ℝ) < ((2 * (2 * j + 1) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * (2 * j) + 1 < 2 * (2 * j + 1) + 1)
    have h1 : (-Real.log (1 - x ^ (2 * (2 * j + 1) + 1))) / ((2 * (2 * j + 1) + 1 : ℕ) : ℝ) <
        (-Real.log (1 - x ^ (2 * (2 * j) + 1))) / ((2 * (2 * j) + 1 : ℕ) : ℝ) := by
      have hpos_neg : 0 < -Real.log (1 - x ^ (2 * (2 * j + 1) + 1)) := by linarith
      calc (-Real.log (1 - x ^ (2 * (2 * j + 1) + 1))) / ((2 * (2 * j + 1) + 1 : ℕ) : ℝ)
          < (-Real.log (1 - x ^ (2 * (2 * j + 1) + 1))) / ((2 * (2 * j) + 1 : ℕ) : ℝ) :=
            div_lt_div_of_pos_left hpos_neg hd1 hd2
        _ < (-Real.log (1 - x ^ (2 * (2 * j) + 1))) / ((2 * (2 * j) + 1 : ℕ) : ℝ) :=
            div_lt_div_of_pos_right (by linarith) hd1
    rw [neg_div, neg_div] at h1
    linarith
  have heven : Summable (fun j : ℕ ↦ g (2 * j)) :=
    hsummR.comp_injective (fun a b h ↦ by omega)
  have hodd : Summable (fun j : ℕ ↦ g (2 * j + 1)) :=
    hsummR.comp_injective (fun a b h ↦ by omega)
  have hre_pos : 0 < (∑' i : ℕ, (-1 : ℂ) ^ (i + 1) *
      (Complex.log (1 - (x : ℂ) ^ (2 * i + 1)) / ((2 * i + 1 : ℕ) : ℂ))).re := by
    rw [Complex.re_tsum hC, show (∑' i : ℕ, _) = ∑' i : ℕ, g i from
        tsum_congr fun i ↦ by rw [hcast i, Complex.ofReal_re],
      ← tsum_even_add_odd heven hodd, ← heven.tsum_add hodd]
    exact (heven.add hodd).tsum_pos (fun j ↦ (hpair_pos j).le) 0 (hpair_pos 0)
  intro h0
  rw [h0, Complex.zero_re] at hre_pos
  exact lt_irrefl 0 hre_pos

/-- Non-vanishing of the `π / 4` cyclotomic denominator `section3PiDivFourDenominator x` for
every real `x ∈ (0, 1)`. -/
theorem section3_pi_div_four_denominator_ne_zero_of_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    section3PiDivFourDenominator (x : ℂ) ≠ 0 := by
  intro hden0
  have hx_norm : ‖(x : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
  have hmul := pi_mul_section3PiDivFourDenominator hx_norm
  rw [hden0, mul_zero] at hmul
  have hnum0 : (∑' i : ℕ, (-1 : ℂ) ^ (i + 1) *
      (Complex.log (1 - (x : ℂ) ^ (2 * i + 1)) / ((2 * i + 1 : ℕ) : ℂ))) = 0 := by
    apply mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0)
    rw [← hmul, mul_zero]
  exact section3_pi_div_four_numerator_ne_zero_of_Ioo hx hnum0

/-- Section 3 `π / 4` cyclotomic quotient identity on `‖z‖ < 1` wherever
`section3PiDivFourDenominator z ≠ 0`. -/
theorem section3_pi_div_four_identity {z : ℂ} (hz : ‖z‖ < 1)
    (hden : section3PiDivFourDenominator z ≠ 0) :
    ((Real.pi / 4 : ℝ) : ℂ) =
      (∑' i : ℕ, (-1 : ℂ) ^ (i + 1) *
        (Complex.log (1 - z ^ (2 * i + 1)) / ((2 * i + 1 : ℕ) : ℂ))) /
        section3PiDivFourDenominator z := by
  have hmul := pi_mul_section3PiDivFourDenominator hz
  rw [Complex.ofReal_div, show ((4 : ℝ) : ℂ) = (4 : ℂ) from rfl, eq_div_iff hden]
  linear_combination hmul / 4

/-- Section 3 `π / 4` cyclotomic quotient identity unconditionally for every real `x ∈ (0, 1)`. -/
theorem section3_pi_div_four_identity_of_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ((Real.pi / 4 : ℝ) : ℂ) =
      (∑' i : ℕ, (-1 : ℂ) ^ (i + 1) *
        (Complex.log (1 - (x : ℂ) ^ (2 * i + 1)) / ((2 * i + 1 : ℕ) : ℂ))) /
        section3PiDivFourDenominator (x : ℂ) := by
  have hx_norm : ‖(x : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
  exact section3_pi_div_four_identity hx_norm (section3_pi_div_four_denominator_ne_zero_of_Ioo hx)

end

end Papers.arxiv_2511_16975
