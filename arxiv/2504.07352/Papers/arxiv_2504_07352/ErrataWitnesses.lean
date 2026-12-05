module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Interesting Deformed
   $q$-Series Involving The Central Fibonomial Coefficient", arXiv:2504.07352,
   https://arxiv.org/abs/2504.07352. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07352.Section4_Fibonomial
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Sections 1–5 Errata Counterexample Witnesses (`arXiv:2504.07352v1`)

This module provides Lean 4 counterexample and non-summability witnesses on canonical
mathematical carriers (`ℝ`, `ℂ`, `ℚ`, `Nat.choose`, `TauCeti.qPochhammer`,
`TauCeti.qPochhammerInf`, `QAnalogue.qBinom`, `QCalculus.basicHypergeom`,
`QCalculus.deformedBasicHypergeom`, `QCalculus.deformedQExp`, `LucasSequence.fibConst`,
`LucasSequence.fibRatio`, and `LucasSequence.genFibonomial`) for discrepancies across Sections 1–5
of Ronald Orozco López, *Interesting Deformed $q$-Series Involving The Central Fibonomial
Coefficient* (`arXiv:2504.07352v1`, `main.tex` L62–790). Section 6
specialization witnesses live in `Papers.«arxiv-2504.07352».ErrataSpecializations`.

## Main declarations

* Section 1: `erratum1_eqn_iden1_counterexample` (`eqn_iden1` L66 sign discrepancy at `x = 0`),
  `erratum2_eqn_iden5_rhs_ne_corrected` and `erratum2_eqn_iden5_counterexample` (`eqn_iden5` L70
  sign error in `ln 4 - 1` vs `1 - ln 4` at `x = 3 / 16`).
* Section 2: `erratum3_qPochhammer_two_mul_counterexample` (L106 missing square on `q` in the
  second factor of `(a; q)_{2n}` at `(a, q, n) = (1/2, 1/2, 2)`).
* Section 3: `erratum4_eqn_gAndrews_counterexample`,
  `erratum4_eqn_gAndrews_andrews_at_q_counterexample`, and
  `erratum4_eqn_gAndrews_pole_counterexample` (`eqn_gAndrews` L264 & L298 sign omission on `x` and
  missing nonvanishing hypothesis `(-x; q)_∞ ≠ 0`).
* Section 4: `erratum5_genFibonomial_half_counterexample` (`eqn1_bino_(1/2)` L391 factor
  discrepancy at `(s, t, n) = (3, -2, 0)`) and `erratum5_eqn3_bino_half_branch_counterexample`
  (`eqn3_bino_(1/2)` L392 principal square-root branch discrepancy at `(s, t, n) = (1, 2, 1)`).
* Section 5.1: `erratum6_rr_half_series_not_summable` (L460–463 divergence when `‖q^(-α)‖ ≥ 1`,
  witnessed at `(s, t, α, u, x) = (3, -2, 1/2, 1, 0)`).
* Section 5.2: `erratum7_theo_dfg_iden1_counterexample` (`theo_dfg_iden1` L470–478),
  `erratum8_theo_dfg_iden5_counterexample` (`theo_dfg_iden5` L620–627),
  `erratum9_theo_dfg_iden7_counterexample` (`theo_dfg_iden7` L702–716), and
  `erratum10_theo_dfg_iden8_counterexample` (`theo_dfg_iden8` L754–761).
-/

@[expose] public section

namespace Papers.arxiv_2504_07352

/-! ### Shared canonical parameter helpers at `(s, t) = (3, -2)` -/

private lemma fibConst_three_neg_two :
    LucasSequence.fibConst (3 : ℂ) (-2) = 2 := by
  have h := LucasSequence.fibConst_real_eq (s := (3 : ℝ)) (t := (-2 : ℝ)) (by norm_num)
  norm_num at h
  exact h

private lemma fibConstConj_three_neg_two :
    LucasSequence.fibConstConj (3 : ℂ) (-2) = 1 := by
  have h := LucasSequence.fibConstConj_real_eq (s := (3 : ℝ)) (t := (-2 : ℝ)) (by norm_num)
  norm_num at h
  exact h

private lemma fibRatio_three_neg_two :
    LucasSequence.fibRatio (3 : ℂ) (-2) = 1 / 2 := by
  rw [LucasSequence.fibRatio_def, fibConst_three_neg_two, fibConstConj_three_neg_two, one_div]

private lemma half_cpow_half_eq_ofReal :
    ((1 / 2 : ℂ) ^ (1 / 2 : ℂ)) = ((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (1 / 2 : ℝ),
    ← Real.sqrt_eq_rpow]

private lemma two_cpow_half_eq_ofReal :
    ((2 : ℂ) ^ (1 / 2 : ℂ)) = ((Real.sqrt (2 : ℝ) : ℝ) : ℂ) := by
  rw [show (2 : ℂ) ^ (1 / 2 : ℂ) = ((2 : ℝ) : ℂ) ^ ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2) (1 / 2 : ℝ),
    ← Real.sqrt_eq_rpow]

private lemma half_cpow_neg_half_eq_ofReal :
    ((1 / 2 : ℂ) ^ (-(1 / 2 : ℂ))) = ((Real.sqrt (2 : ℝ) : ℝ) : ℂ) := by
  rw [Complex.cpow_neg, half_cpow_half_eq_ofReal, ← Complex.ofReal_inv]
  congr 1
  rw [Real.sqrt_div (by norm_num), Real.sqrt_one, one_div, inv_inv]

private lemma sqrt_four_cpow_half :
    (-(-2 : ℂ) * 2) ^ (1 / 2 : ℂ) = 2 := by
  rw [show (-(-2 : ℂ) * 2) = ((4 : ℝ) : ℂ) by norm_num,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 4) (1 / 2 : ℝ), ← Real.sqrt_eq_rpow,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

private lemma sqrt_two_gt_one : (1 : ℝ) < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

private lemma sqrt_half_lt_one : Real.sqrt (1 / 2 : ℝ) < 1 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private lemma qBinom_half_two_one :
    QAnalogue.qBinom (1 / 2 : ℂ) 2 1 = 3 / 2 := by
  calc QAnalogue.qBinom (1 / 2 : ℂ) 2 1
      = (1 / 2 : ℂ) ^ 1 * QAnalogue.qBinom (1 / 2 : ℂ) 1 1 +
          QAnalogue.qBinom (1 / 2 : ℂ) 1 0 := QAnalogue.qBinom_succ_succ _ 1 0
    _ = 3 / 2 := by
        rw [QAnalogue.qBinom_self, QAnalogue.qBinom_zero_right]
        norm_num

private lemma one_sub_sqrt_half_ne_zero :
    1 - (1 / 2 : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by
  rw [half_cpow_half_eq_ofReal, show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
  linarith [sqrt_half_lt_one]

private lemma half_sqrt_diff_prod :
    (1 - (1 / 2 : ℂ) ^ (1 / 2 : ℂ)) * (1 + (1 / 2 : ℂ) ^ (1 / 2 : ℂ)) = 1 / 2 := by
  have h2 : ((1 / 2 : ℂ) ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = 1 / 2 := by
    rw [← Complex.cpow_nat_mul]; norm_num
  linear_combination -h2

private lemma inv_one_add_sqrt_half :
    (1 + (1 / 2 : ℂ) ^ (1 / 2 : ℂ))⁻¹ = 2 * (1 - (1 / 2 : ℂ) ^ (1 / 2 : ℂ)) := by
  rw [inv_eq_iff_eq_inv]
  have h := half_sqrt_diff_prod
  apply eq_inv_of_mul_eq_one_left
  linear_combination 2 * h

private lemma qPochhammer_half_pos (n : ℕ) :
    0 < TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) n :=
  TauCeti.qPochhammer_pos (by norm_num) (by norm_num) (by norm_num) n

private lemma qPochhammer_half_le_one (n : ℕ) :
    TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) n ≤ 1 := by
  rw [TauCeti.qPochhammer_def]
  refine Finset.prod_le_one₀ (fun k _ ↦ ?_) (fun k _ ↦ ?_)
  · have hp : (1 / 2 : ℝ) * (1 / 2) ^ k ≤ 1 / 2 := by
      have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    linarith
  · have hp : 0 ≤ (1 / 2 : ℝ) * (1 / 2) ^ k := by positivity
    linarith

private lemma qPochhammer_half_succ_le_half (n : ℕ) :
    TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) (n + 1) ≤ 1 / 2 := by
  rw [TauCeti.qPochhammer_succ_left]
  have h1 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  rw [h1]
  have hle : TauCeti.qPochhammer ((1 / 2 : ℝ) * (1 / 2)) (1 / 2) n ≤ 1 := by
    rw [TauCeti.qPochhammer_def]
    refine Finset.prod_le_one₀ (fun k _ ↦ ?_) (fun k _ ↦ ?_)
    · have hp : (1 / 2 : ℝ) * (1 / 2) * (1 / 2) ^ k ≤ 1 / 4 := by
        have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      linarith
    · have hp : 0 ≤ (1 / 2 : ℝ) * (1 / 2) * (1 / 2) ^ k := by positivity
      linarith
  linarith

private lemma qPochhammerInf_half_le_half :
    TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2) ≤ 1 / 2 := by
  have ht : Filter.Tendsto (fun n : ℕ ↦ TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) (n + 1))
      Filter.atTop (nhds (TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2))) :=
    (TauCeti.tendsto_qPochhammer (by norm_num : ‖(1 / 2 : ℝ)‖ < 1) (1 / 2 : ℝ)).comp
      (Filter.tendsto_add_atTop_nat 1)
  exact le_of_tendsto ht (Filter.Eventually.of_forall qPochhammer_half_succ_le_half)

private lemma three_halves_le_qPochhammerInf_neg_half :
    (3 / 2 : ℝ) ≤ TauCeti.qPochhammerInf (-(1 / 2 : ℝ)) (1 / 2) := by
  have ht : Filter.Tendsto (fun n : ℕ ↦ TauCeti.qPochhammer (-(1 / 2 : ℝ)) (1 / 2) (n + 1))
      Filter.atTop (nhds (TauCeti.qPochhammerInf (-(1 / 2 : ℝ)) (1 / 2))) :=
    (TauCeti.tendsto_qPochhammer (by norm_num : ‖(1 / 2 : ℝ)‖ < 1) (-(1 / 2 : ℝ))).comp
      (Filter.tendsto_add_atTop_nat 1)
  refine ge_of_tendsto ht (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [TauCeti.qPochhammer_succ_left]
  have h1 : 1 - -(1 / 2 : ℝ) = 3 / 2 := by norm_num
  rw [h1]
  have hge : (1 : ℝ) ≤ TauCeti.qPochhammer (-(1 / 2 : ℝ) * (1 / 2)) (1 / 2) n := by
    rw [TauCeti.qPochhammer_def]
    refine Finset.one_le_prod₀ fun k _ ↦ ?_
    have hp : 0 ≤ (1 / 2 : ℝ) * (1 / 2) * (1 / 2) ^ k := by positivity
    linarith
  linarith

private lemma summable_neg_one_pow_half_choose_two :
    Summable fun k : ℕ ↦ (-1 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k.choose 2) := by
  have hgeom : Summable fun k : ℕ ↦ (2 : ℝ) * (1 / 2 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
  refine Summable.of_norm_bounded hgeom fun k ↦ ?_
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_of_nonneg (by positivity)]
  rcases k with _ | _ | m
  · norm_num
  · norm_num
  · have hle : m + 1 ≤ (m + 2).choose 2 := by
      rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by norm_num)]
      have hsub : m + 2 - 1 = m + 1 := by omega
      rw [hsub]
      nlinarith
    calc (1 / 2 : ℝ) ^ ((m + 2).choose 2)
        ≤ (1 / 2 : ℝ) ^ (m + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
      _ = (2 : ℝ) * (1 / 2 : ℝ) ^ (m + 2) := by rw [pow_succ, pow_succ]; ring

private lemma norm_tsum_neg_one_pow_half_tail_le :
    ‖∑' k : ℕ, (-1 : ℝ) ^ (k + 4) * (1 / 2 : ℝ) ^ ((k + 4).choose 2)‖ ≤ 1 / 32 := by
  have htail_sum : Summable fun k : ℕ ↦ (-1 : ℝ) ^ (k + 4) * (1 / 2 : ℝ) ^ ((k + 4).choose 2) :=
    summable_neg_one_pow_half_choose_two.comp_injective (add_left_injective 4)
  have hgeom : Summable fun k : ℕ ↦ (1 / 64 : ℝ) * (1 / 2 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 64)
  have hbound : ∀ k : ℕ,
      ‖(-1 : ℝ) ^ (k + 4) * (1 / 2 : ℝ) ^ ((k + 4).choose 2)‖ ≤
        (1 / 64 : ℝ) * (1 / 2 : ℝ) ^ k := fun k ↦ by
    have hpow_le : 6 + k ≤ (k + 4).choose 2 := by
      rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by norm_num)]
      have hsub : k + 4 - 1 = k + 3 := by omega
      rw [hsub]
      nlinarith
    have hpow : (1 / 2 : ℝ) ^ ((k + 4).choose 2) ≤ (1 / 2 : ℝ) ^ (6 + k) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hpow_le
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (by positivity)]
    calc (1 / 2 : ℝ) ^ ((k + 4).choose 2)
        ≤ (1 / 2 : ℝ) ^ (6 + k) := hpow
      _ = (1 / 64 : ℝ) * (1 / 2 : ℝ) ^ k := by rw [pow_add]; norm_num
  have h1 := norm_tsum_le_tsum_norm htail_sum.norm
  have h2 := htail_sum.norm.tsum_le_tsum hbound hgeom
  have h3 : (∑' k : ℕ, (1 / 64 : ℝ) * (1 / 2 : ℝ) ^ k) = 1 / 32 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  exact h1.trans (h2.trans h3.le)

/-! ### Erratum 1: Classical Lehmer First Identity Sign -/

/-- Counterexample witness for the sign discrepancy in the first classical Lehmer series: at
`x = 0`, the series evaluates to `-1` while `Real.sqrt (1 + 0)` equals `1`. -/
theorem erratum1_eqn_iden1_counterexample :
    (∑' n : ℕ, (Nat.choose (2 * n) n : ℝ) *
      ((-1 : ℝ) ^ n / ((2 : ℝ) ^ (2 * n) * (2 * (n : ℝ) - 1))) * (0 : ℝ) ^ n) ≠
      Real.sqrt (1 + 0) := by
  have hlhs :
      (∑' n : ℕ, (Nat.choose (2 * n) n : ℝ) *
        ((-1 : ℝ) ^ n / ((2 : ℝ) ^ (2 * n) * (2 * (n : ℝ) - 1))) * (0 : ℝ) ^ n) = -1 := by
    rw [tsum_eq_single 0]
    · norm_num
    · intro n hn
      rw [zero_pow hn, mul_zero]
  rw [hlhs]
  norm_num

/-! ### Erratum 2: Classical Lehmer Fifth Identity Linear Term -/

/-- Comparison witness showing that `x * (Real.log 4 - 1)` and `x * (1 - Real.log 4)` in the fifth
classical Lehmer closed form differ at `x = 3 / 16` because `1 < Real.log 4`. -/
theorem erratum2_eqn_iden5_rhs_ne_corrected :
    let x : ℝ := 3 / 16
    2 * x * Real.log ((1 - Real.sqrt (1 - 4 * x)) / x) + Real.sqrt (1 - 4 * x) / 2 +
        x * (Real.log 4 - 1) - 1 / 2 ≠
      2 * x * Real.log ((1 - Real.sqrt (1 - 4 * x)) / x) + Real.sqrt (1 - 4 * x) / 2 +
        x * (1 - Real.log 4) - 1 / 2 := by
  dsimp only
  have hlog : 1 < Real.log (4 : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num))
  intro h
  linarith

/-- Direct counterexample witness for the fifth classical Lehmer series with `x * (Real.log 4 - 1)`:
at `x = 3 / 16`, the series is at most `27 / 256`, whereas the unnegated linear-term expression
exceeds `1 / 8`. -/
theorem erratum2_eqn_iden5_counterexample :
    let x : ℝ := 3 / 16
    x * (∑' n : ℕ, (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) /
        (((n : ℝ) + 1) * ((n : ℝ) + 2)) * x ^ (n + 1)) ≠
      2 * x * Real.log ((1 - Real.sqrt (1 - 4 * x)) / x) + Real.sqrt (1 - 4 * x) / 2 +
        x * (Real.log 4 - 1) - 1 / 2 := by
  dsimp only
  let x : ℝ := 3 / 16
  let f : ℕ → ℝ := fun n ↦
    x * ((Nat.choose (2 * (n + 1)) (n + 1) : ℝ) /
      (((n : ℝ) + 1) * ((n : ℝ) + 2)) * x ^ (n + 1))
  have hf_nonneg : ∀ n : ℕ, 0 ≤ f n := fun n ↦ by positivity
  have hchoose_le : ∀ m : ℕ, (Nat.choose (2 * m) m : ℝ) ≤ 4 ^ m := fun m ↦ by
    have hnat : Nat.choose (2 * m) m ≤ 2 ^ (2 * m) := by
      have hm : m < 2 * m + 1 := by omega
      calc Nat.choose (2 * m) m
          ≤ ∑ k ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) k :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hm)
        _ = 2 ^ (2 * m) := Nat.sum_range_choose (2 * m)
    have hr : (Nat.choose (2 * m) m : ℝ) ≤ (2 ^ (2 * m) : ℕ) := by exact_mod_cast hnat
    simpa [pow_mul] using hr
  have hf_bound : ∀ n : ℕ, f (n + 1) ≤ (9 / 512 : ℝ) * (3 / 4 : ℝ) ^ n := fun n ↦ by
    dsimp only [f, x]
    have hch := hchoose_le (n + 2)
    have hden : (6 : ℝ) ≤ (((n + 1 : ℕ) : ℝ) + 1) * (((n + 1 : ℕ) : ℝ) + 2) := by
      push_cast
      nlinarith
    have hpow : (4 : ℝ) ^ (n + 2) * (3 / 16 : ℝ) ^ (n + 2) = (3 / 4 : ℝ) ^ (n + 2) := by
      rw [← mul_pow]
      norm_num
    calc (3 / 16 : ℝ) * ((Nat.choose (2 * (n + 1 + 1)) (n + 1 + 1) : ℝ) /
            ((((n + 1 : ℕ) : ℝ) + 1) * (((n + 1 : ℕ) : ℝ) + 2)) *
            (3 / 16 : ℝ) ^ (n + 1 + 1))
        ≤ (3 / 16 : ℝ) * ((4 : ℝ) ^ (n + 2) / 6 * (3 / 16 : ℝ) ^ (n + 2)) := by
          have hm : Nat.choose (2 * (n + 1 + 1)) (n + 1 + 1) = Nat.choose (2 * (n + 2)) (n + 2) :=
            rfl
          rw [hm]
          gcongr
      _ = (1 / 32 : ℝ) * ((4 : ℝ) ^ (n + 2) * (3 / 16 : ℝ) ^ (n + 2)) := by ring
      _ = (1 / 32 : ℝ) * (3 / 4 : ℝ) ^ (n + 2) := by rw [hpow]
      _ = (9 / 512 : ℝ) * (3 / 4 : ℝ) ^ n := by
          rw [pow_add]
          norm_num
          ring
  have hgeom : Summable fun n : ℕ ↦ (9 / 512 : ℝ) * (3 / 4 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (9 / 512)
  have hf_succ_sum : Summable fun n : ℕ ↦ f (n + 1) :=
    Summable.of_nonneg_of_le (fun n ↦ hf_nonneg (n + 1)) hf_bound hgeom
  have hf_sum : Summable f := (summable_nat_add_iff 1).mp hf_succ_sum
  have hlhs_le : (3 / 16 : ℝ) * (∑' n : ℕ, (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) /
        (((n : ℝ) + 1) * ((n : ℝ) + 2)) * (3 / 16 : ℝ) ^ (n + 1)) ≤ 27 / 256 := by
    rw [← tsum_mul_left]
    change ∑' n : ℕ, f n ≤ 27 / 256
    rw [hf_sum.tsum_eq_zero_add]
    have hf0 : f 0 = 9 / 256 := by
      dsimp only [f, x]
      norm_num [Nat.choose_two_right]
    have htail : ∑' n : ℕ, f (n + 1) ≤ 18 / 256 := by
      have h1 := hf_succ_sum.tsum_le_tsum hf_bound hgeom
      have h2 : (∑' n : ℕ, (9 / 512 : ℝ) * (3 / 4 : ℝ) ^ n) = 18 / 256 := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
      linarith
    linarith
  have hrhs_gt : (1 / 8 : ℝ) <
      2 * (3 / 16 : ℝ) * Real.log ((1 - Real.sqrt (1 - 4 * (3 / 16))) / (3 / 16)) +
        Real.sqrt (1 - 4 * (3 / 16)) / 2 + (3 / 16) * (Real.log 4 - 1) - 1 / 2 := by
    have hsq : Real.sqrt (1 - 4 * (3 / 16 : ℝ)) = 1 / 2 := by
      rw [show 1 - 4 * (3 / 16 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]
    have harg : (1 - (1 / 2 : ℝ)) / (3 / 16) = 8 / 3 := by norm_num
    rw [harg]
    have hlog_comb :
        2 * (3 / 16 : ℝ) * Real.log (8 / 3) + (1 / 2) / 2 + (3 / 16) * (Real.log 4 - 1) - 1 / 2 =
          (3 / 16) * Real.log (256 / 9) - 7 / 16 := by
      have hlog1 : 2 * Real.log (8 / 3 : ℝ) = Real.log ((8 / 3 : ℝ) ^ 2) := by
        rw [Real.log_pow]; norm_num
      have hlog2 : Real.log ((8 / 3 : ℝ) ^ 2) + Real.log 4 = Real.log (256 / 9 : ℝ) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      linarith
    rw [hlog_comb]
    have hexp3 : Real.exp 3 < 256 / 9 := by
      have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      have hpow3 : (Real.exp 1) ^ 3 < (2.72 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
      linarith [hpow3]
    have hlog3 : 3 < Real.log (256 / 9 : ℝ) := by
      rw [← Real.log_exp 3]
      exact Real.log_lt_log (Real.exp_pos 3) hexp3
    linarith
  linarith

/-! ### Erratum 3: $q$-Pochhammer Duplication Formula -/

/-- Counterexample witness showing that `(a; q)_{2n}` is not equal to `(a; q^2)_n (a q; q)_n`
(with `q` instead of `q^2` in the second factor), instantiated at `(a, q, n) = (1/2, 1/2, 2)`. -/
theorem erratum3_qPochhammer_two_mul_counterexample :
    TauCeti.qPochhammer (1 / 2 : ℚ) (1 / 2) (2 * 2) ≠
      TauCeti.qPochhammer (1 / 2 : ℚ) ((1 / 2) ^ 2) 2 *
        TauCeti.qPochhammer ((1 / 2 : ℚ) * (1 / 2)) (1 / 2) 2 := by
  norm_num [TauCeti.qPochhammer_succ]

/-! ### Erratum 4: Andrews-Type ${}_1\phi_1$ Transformation and Pole Condition -/

/-- Counterexample witness showing that omitting the minus sign on `x` in `{}_1\phi_1(a; 0; q, x)`
fails even when `(-x; q)_∞ ≠ 0`, `‖a‖ < 1`, and `‖q‖ < 1`, witnessed at `(a, q, x) = (0, 1/2, 1/2)`.
-/
theorem erratum4_eqn_gAndrews_counterexample :
    QCalculus.phi11 (0 : ℝ) 0 (1 / 2) (1 / 2) ≠
      TauCeti.qPochhammerInf (-(1 / 2 : ℝ)) (1 / 2) * TauCeti.qPochhammerInf 0 (1 / 2) *
        QCalculus.phi21 0 0 (-(1 / 2)) (1 / 2) 0 := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have ha : ‖(0 : ℝ)‖ < 1 := by norm_num
  have hx : TauCeti.qPochhammerInf (-(-(1 / 2 : ℝ))) (1 / 2) ≠ 0 := by
    rw [neg_neg]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  have hlhs : QCalculus.phi11 (0 : ℝ) 0 (1 / 2) (1 / 2) =
      TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2) := by
    have h := cor_gAndrews_repaired (a := (0 : ℝ)) (q := 1 / 2) (x := -(1 / 2)) hq ha hx
    rw [neg_neg] at h
    rw [h, TauCeti.qPochhammerInf_zero_left, mul_one, QCalculus.phi21_def,
      QCalculus.basicHypergeom_def, tsum_eq_single 0]
    · simp
    · intro k hk
      rw [QCalculus.basicHypergeomTerm_def, zero_pow hk, mul_zero]
  have hrhs : TauCeti.qPochhammerInf (-(1 / 2 : ℝ)) (1 / 2) * TauCeti.qPochhammerInf 0 (1 / 2) *
      QCalculus.phi21 0 0 (-(1 / 2)) (1 / 2) 0 =
      TauCeti.qPochhammerInf (-(1 / 2 : ℝ)) (1 / 2) := by
    rw [TauCeti.qPochhammerInf_zero_left, mul_one, QCalculus.phi21_def,
      QCalculus.basicHypergeom_def, tsum_eq_single 0]
    · simp
    · intro k hk
      rw [QCalculus.basicHypergeomTerm_def, zero_pow hk, mul_zero]
  rw [hlhs, hrhs]
  linarith [qPochhammerInf_half_le_half, three_halves_le_qPochhammerInf_neg_half]

/-- Counterexample witness showing that substituting `x = q = 1 / 2` into the unnegated
`${}_1\phi_1(a; 0; q, x)` identity at `a = 0` yields unequal sides. -/
theorem erratum4_eqn_gAndrews_andrews_at_q_counterexample :
    QCalculus.phi11 (0 : ℝ) 0 (1 / 2) (1 / 2) ≠
      TauCeti.qPochhammerInf (-(1 / 2 : ℝ)) (1 / 2) *
        TauCeti.qPochhammerInf ((0 : ℝ) * (1 / 2)) ((1 / 2) ^ 2) := by
  have h := erratum4_eqn_gAndrews_counterexample
  rw [TauCeti.qPochhammerInf_zero_left, mul_one, QCalculus.phi21_def,
    QCalculus.basicHypergeom_def, tsum_eq_single 0] at h
  · simpa using h
  · intro k hk
    rw [QCalculus.basicHypergeomTerm_def, zero_pow hk, mul_zero]

/-- Sharpness witness for the nonvanishing hypothesis `(-x; q)_∞ ≠ 0` in `cor_gAndrews_repaired`
at `(a, q, x) = (1/2, 1/2, -1)`, where `(-x; q)_∞ = (1; 1/2)_∞ = 0` makes the right-hand side
vanish while `{}_1\phi_1(1/2; 0; 1/2, 1) > 0`. -/
theorem erratum4_eqn_gAndrews_pole_counterexample :
    QCalculus.phi11 (1 / 2 : ℝ) 0 (1 / 2) (-(-1)) ≠
      TauCeti.qPochhammerInf (-(-1 : ℝ)) (1 / 2) * TauCeti.qPochhammerInf (1 / 2) (1 / 2) *
        QCalculus.phi21 0 0 (-(-1)) (1 / 2) (1 / 2) := by
  have hrhs :
      TauCeti.qPochhammerInf (-(-1 : ℝ)) (1 / 2) * TauCeti.qPochhammerInf (1 / 2) (1 / 2) *
          QCalculus.phi21 0 0 (-(-1)) (1 / 2) (1 / 2) = 0 := by
    have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
    have hz : TauCeti.qPochhammerInf (1 : ℝ) (1 / 2) = 0 := by
      have hrec := TauCeti.qPochhammerInf_eq_mul_shift hq (1 : ℝ)
      rw [sub_self, zero_mul] at hrec
      exact hrec
    rw [neg_neg, hz, zero_mul, zero_mul]
  rw [hrhs]
  have hlhs :
      QCalculus.phi11 (1 / 2 : ℝ) 0 (1 / 2) (-(-1)) =
        ∑' k : ℕ, (-1 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k.choose 2) := by
    rw [QCalculus.phi11_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    have hqp : TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) k ≠ 0 :=
      (qPochhammer_half_pos k).ne'
    rw [neg_neg, one_pow, mul_one, TauCeti.qPochhammer_zero_left, mul_one, div_self hqp, one_mul]
  rw [hlhs, ← summable_neg_one_pow_half_choose_two.sum_add_tsum_nat_add 4]
  have hhead : (∑ k ∈ Finset.range 4, (-1 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k.choose 2)) = 3 / 8 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hc0 : (0 : ℕ).choose 2 = 0 := by decide
    have hc1 : (1 : ℕ).choose 2 = 0 := by decide
    have hc2 : (2 : ℕ).choose 2 = 1 := by decide
    have hc3 : (3 : ℕ).choose 2 = 3 := by decide
    rw [hc0, hc1, hc2, hc3]
    norm_num
  have hneg : -(1 / 32 : ℝ) ≤
      ∑' k : ℕ, (-1 : ℝ) ^ (k + 4) * (1 / 2 : ℝ) ^ ((k + 4).choose 2) :=
    (abs_le.mp (by simpa only [Real.norm_eq_abs] using norm_tsum_neg_one_pow_half_tail_le)).1
  have hpos : 0 <
      (∑ k ∈ Finset.range 4, (-1 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k.choose 2)) +
        ∑' k : ℕ, (-1 : ℝ) ^ (k + 4) * (1 / 2 : ℝ) ^ ((k + 4).choose 2) := by
    rw [hhead]
    linarith [hneg]
  exact hpos.ne'

/-! ### Erratum 5: Half-Integer Generalized Fibonomial Identities -/

/-- Counterexample witness for the $\alpha = 1 / 2$ central $q$-binomial factorization without the
leading minus sign and with $(\varphi_{s,t}^{1/2})^{-3n+1}$: at `(s, t) = (3, -2)` (`φ = 2`,
`q = 1/2`) and `n = 0`, the left-hand side is `1` whereas the unnegated expression has negative
real part. -/
theorem erratum5_genFibonomial_half_counterexample :
    let s : ℂ := 3
    let t : ℂ := -2
    let φ := LucasSequence.fibConst s t
    let q := LucasSequence.fibRatio s t
    let n : ℕ := 0
    LucasSequence.genFibonomial s t (1 / 2 : ℂ) n ≠
      QAnalogue.qBinom q (2 * n) n *
        ((φ ^ (1 / 2 : ℂ)) ^ (-3 * (n : ℂ) + 1) * (-1 : ℂ) ^ n *
          (-t) ^ (-(((n : ℂ) - 1) ^ 2 / 2)) * (1 - q ^ (1 / 2 : ℂ))) /
        (TauCeti.qPochhammer (-q) q n * TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q n *
          (1 - (q ^ (1 / 2 : ℂ)) ^ (2 * (n : ℤ) - 1))) := by
  dsimp only
  rw [LucasSequence.genFibonomial_zero, fibConst_three_neg_two, fibRatio_three_neg_two]
  simp only [QAnalogue.qBinom_zero_right, Nat.cast_zero, mul_zero, zero_add,
    Complex.cpow_one, pow_zero, zero_sub, TauCeti.qPochhammer_zero, one_mul, mul_one,
    zpow_neg, zpow_one]
  rw [show (-(-2 : ℂ)) = 2 by norm_num,
    show -((-1 : ℂ) ^ 2 / 2) = -(1 / 2 : ℂ) by norm_num]
  have h2sq : (2 : ℂ) ^ (1 / 2 : ℂ) * (2 : ℂ) ^ (-(1 / 2 : ℂ)) = 1 := by
    rw [← Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0)]
    simp
  have hinv : ((1 / 2 : ℂ) ^ (1 / 2 : ℂ))⁻¹ = (1 / 2 : ℂ) ^ (-(1 / 2 : ℂ)) := by
    rw [Complex.cpow_neg]
  rw [h2sq, one_mul, hinv, half_cpow_half_eq_ofReal, half_cpow_neg_half_eq_ofReal]
  intro h
  have hre := congrArg Complex.re h
  have hrhs_eq :
      ((1 - ((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ)) / (1 - ((Real.sqrt 2 : ℝ) : ℂ))).re =
        (1 - Real.sqrt (1 / 2 : ℝ)) / (1 - Real.sqrt 2) := by
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [Complex.one_re, hrhs_eq] at hre
  have hnum : 0 < 1 - Real.sqrt (1 / 2 : ℝ) := sub_pos.mpr sqrt_half_lt_one
  have hden : 1 - Real.sqrt 2 < 0 := sub_neg.mpr sqrt_two_gt_one
  have hdiv : (1 - Real.sqrt (1 / 2 : ℝ)) / (1 - Real.sqrt 2) < 0 :=
    div_neg_of_pos_of_neg hnum hden
  linarith

/-- Branch-cut witness for the $\alpha = 1 / 2$ $q$-Pochhammer factorization when $t > 0$
(`q < 0`): at `(s, t, n) = (1, 2, 1)` (where `φ = 2` and `q = -1/2`), writing `(q⁻¹)^(1/2)` in
place of `q^(-1/2)` flips the sign of the imaginary part under the principal complex square root
and makes the identity fail. -/
theorem erratum5_eqn3_bino_half_branch_counterexample :
    let s : ℂ := 1
    let t : ℂ := 2
    let φ := LucasSequence.fibConst s t
    let q := LucasSequence.fibRatio s t
    let n : ℕ := 1
    LucasSequence.genFibonomial s t (1 / 2 : ℂ) n ≠
      (TauCeti.qPochhammer ((q⁻¹) ^ (1 / 2 : ℂ)) q n / TauCeti.qPochhammer q q n) *
        (-(φ ^ (-(1 / 2 : ℂ)) * q ^ (1 / 2 : ℂ))) ^ n *
        (-t) ^ (-(n.choose 2 : ℤ)) := by
  dsimp only
  have hφ : LucasSequence.fibConst (1 : ℂ) 2 = 2 := by
    have h := LucasSequence.fibConst_real_eq (s := (1 : ℝ)) (t := (2 : ℝ)) (by norm_num)
    rw [show (1 : ℝ) ^ 2 + 4 * 2 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
    norm_num at h
    exact h
  have hφ' : LucasSequence.fibConstConj (1 : ℂ) 2 = -1 := by
    have h := LucasSequence.fibConstConj_real_eq (s := (1 : ℝ)) (t := (2 : ℝ)) (by norm_num)
    rw [show (1 : ℝ) ^ 2 + 4 * 2 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
    norm_num at h
    exact h
  have hq : LucasSequence.fibRatio (1 : ℂ) 2 = -(1 / 2) := by
    rw [LucasSequence.fibRatio_def, hφ, hφ']
    norm_num
  have hlhs : LucasSequence.genFibonomial (1 : ℂ) 2 (1 / 2 : ℂ) 1 =
      (TauCeti.qPochhammer (LucasSequence.fibRatio (1 : ℂ) 2 ^ (-(1 / 2 : ℂ)))
          (LucasSequence.fibRatio (1 : ℂ) 2) 1 /
        TauCeti.qPochhammer (LucasSequence.fibRatio (1 : ℂ) 2)
          (LucasSequence.fibRatio (1 : ℂ) 2) 1) *
        (-(LucasSequence.fibConst (1 : ℂ) 2 ^ (-(1 / 2 : ℂ)) *
          LucasSequence.fibRatio (1 : ℂ) 2 ^ (1 / 2 : ℂ))) ^ 1 *
        (-2 : ℂ) ^ (-((1 : ℕ).choose 2 : ℤ)) := by
    simpa using eqn3_bino_half (s := 1) (t := 2) (by norm_num) (by norm_num) (by norm_num) 1
  rw [hlhs, hφ, hq]
  simp only [TauCeti.qPochhammer_one, pow_one]
  rw [show (1 : ℕ).choose 2 = 0 by decide, Int.ofNat_zero, neg_zero, zpow_zero, mul_one, mul_one]
  have hfac_ne : -((2 : ℂ) ^ (-(1 / 2 : ℂ)) * (-(1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) ≠ 0 := by
    refine neg_ne_zero.mpr (mul_ne_zero ?_ ?_)
    · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
    · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  have hden_ne : (1 - -(1 / 2 : ℂ)) ≠ 0 := by norm_num
  intro heq
  have hdiv := mul_right_cancel₀ hfac_ne heq
  have hnum := (div_left_inj₀ hden_ne).mp hdiv
  have hpow : (-(1 / 2 : ℂ)) ^ (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℂ))⁻¹) ^ (1 / 2 : ℂ) := by
    linear_combination -hnum
  have him_lhs : ((-(1 / 2 : ℂ)) ^ (-(1 / 2 : ℂ))).im < 0 := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.exp_im]
    have hlog_im : (Complex.log (-(1 / 2 : ℂ)) * -(1 / 2 : ℂ)).im = -(Real.pi / 2) := by
      have harg := Complex.arg_ofReal_of_neg (x := -(1 / 2 : ℝ)) (by norm_num)
      have hc : (-(1 / 2 : ℂ)) = Complex.ofReal (-(1 / 2 : ℝ)) := by push_cast; ring
      rw [hc, Complex.mul_im, Complex.log_im, harg]
      norm_num
      ring
    rw [hlog_im, Real.sin_neg, Real.sin_pi_div_two]
    linarith [Real.exp_pos (Complex.log (-(1 / 2 : ℂ)) * -(1 / 2 : ℂ)).re]
  have him_rhs : 0 < (((-(1 / 2 : ℂ))⁻¹) ^ (1 / 2 : ℂ)).im := by
    rw [show (-(1 / 2 : ℂ))⁻¹ = (-2 : ℂ) by norm_num,
      Complex.cpow_def_of_ne_zero (by norm_num), Complex.exp_im]
    have hlog_im : (Complex.log (-2 : ℂ) * (1 / 2 : ℂ)).im = Real.pi / 2 := by
      have harg : Complex.arg ((-2 : ℝ) : ℂ) = Real.pi :=
        Complex.arg_ofReal_of_neg (x := (-2 : ℝ)) (by norm_num)
      rw [show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num, Complex.mul_im,
        Complex.log_im, harg]
      norm_num
      ring
    rw [hlog_im, Real.sin_pi_div_two, mul_one]
    exact Real.exp_pos _
  have him_eq := congrArg Complex.im hpow
  linarith

/-! ### Erratum 6: Deformed $q$-Exponential Representation Convergence -/

/-- Non-summability witness for the deformed $q$-exponential series representation of
$\mathbf{R}_\alpha$: for `(s, t) = (3, -2)` (`q = 1/2`), `α = 1/2` (`α ∉ ℕ`), `u = 1`, and `x = 0`,
the terms do not tend to `0` (`‖q^(-α)‖ = √2 > 1`), so the series is not summable. -/
theorem erratum6_rr_half_series_not_summable :
    let s : ℂ := 3
    let t : ℂ := -2
    let φ := LucasSequence.fibConst s t
    let q := LucasSequence.fibRatio s t
    let α : ℂ := 1 / 2
    let u : ℂ := 1
    let x : ℂ := 0
    ¬ Summable fun n : ℕ ↦
      (q ^ (-α * (n : ℂ)) / TauCeti.qPochhammer q q n) *
        QCalculus.deformedQExp q (-u / t) (-(φ ^ (α - 1)) * q ^ (α + (n : ℂ)) * x) := by
  dsimp only
  rw [fibRatio_three_neg_two]
  intro hs
  have hnorm := hs.tendsto_atTop_zero.norm
  rw [norm_zero] at hnorm
  have hge : ∀ n : ℕ, (1 : ℝ) ≤
      ‖((1 / 2 : ℂ) ^ (-(1 / 2 : ℂ) * (n : ℂ)) / TauCeti.qPochhammer (1 / 2 : ℂ) (1 / 2) n) *
        QCalculus.deformedQExp (1 / 2 : ℂ) (-(1 : ℂ) / -2)
          (-(LucasSequence.fibConst 3 (-2) ^ ((1 / 2 : ℂ) - 1)) *
            (1 / 2 : ℂ) ^ ((1 / 2 : ℂ) + (n : ℂ)) * 0)‖ := fun n ↦ by
    rw [mul_zero, QCalculus.deformedQExp_zero_right, mul_one, norm_div]
    have hnum : (1 : ℝ) ≤ ‖(1 / 2 : ℂ) ^ (-(1 / 2 : ℂ) * (n : ℂ))‖ := by
      have hexp : -(1 / 2 : ℂ) * (n : ℂ) = (((-(n : ℝ) / 2 : ℝ)) : ℂ) := by
        push_cast; ring
      rw [hexp, Complex.norm_cpow_of_ne_zero (by norm_num : (1 / 2 : ℂ) ≠ 0),
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one,
        show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by norm_num) (by norm_num)
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) (by norm_num))
    have hden_pos : 0 < TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) n := qPochhammer_half_pos n
    have hden_le : TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) n ≤ 1 := qPochhammer_half_le_one n
    have hden_eq : ‖TauCeti.qPochhammer (1 / 2 : ℂ) (1 / 2) n‖ =
        TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) n := by
      have hcast : TauCeti.qPochhammer (1 / 2 : ℂ) (1 / 2) n =
          ((TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) n : ℝ) : ℂ) := by
        simpa using (TauCeti.map_qPochhammer Complex.ofRealHom (1 / 2 : ℝ) (1 / 2) n).symm
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
    rw [hden_eq]
    exact (one_le_div hden_pos).mpr (hden_le.trans hnum)
  have h1 := le_of_tendsto_of_tendsto' tendsto_const_nhds hnorm hge
  linarith

/-! ### Erratum 7: First Deformed $q$-Lehmer Identity -/

/-- Counterexample witness for the first deformed $q$-Lehmer series without the leading minus sign
and with $\varphi_{s,t}^{1/2}$ in the denominator: at `(s, t, u, x) = (3, -2, 1, 0)`, the series
evaluates to `1 / (1 - √2) < 0` while the unnegated expression evaluates to `1 / (1 - 1 / √2) > 0`.
-/
theorem erratum7_theo_dfg_iden1_counterexample :
    let s : ℂ := 3
    let t : ℂ := -2
    let u : ℂ := 1
    let x : ℂ := 0
    let φ := LucasSequence.fibConst s t
    let q := LucasSequence.fibRatio s t
    (∑' n : ℕ, QAnalogue.qBinom q (2 * n) n *
      (((-1 : ℂ) ^ n * (-u / t) ^ (n.choose 2)) /
        (TauCeti.qPochhammer (-q) q n * TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q n *
          (1 - (q ^ (1 / 2 : ℂ)) ^ (2 * (n : ℤ) - 1)))) *
      (φ ^ (-(3 / 2 : ℂ)) * (-t) ^ (1 / 2 : ℂ) * x) ^ n) ≠
      ((-t) ^ (1 / 2 : ℂ) / ((1 - q ^ (1 / 2 : ℂ)) * φ ^ (1 / 2 : ℂ))) *
        QCalculus.deformedBasicHypergeom ![q ^ (-(1 / 2 : ℂ))] ![] q (-u / t)
          (-(φ ^ (-(1 / 2 : ℂ))) * q ^ (1 / 2 : ℂ) * x) := by
  dsimp only
  rw [fibConst_three_neg_two, fibRatio_three_neg_two]
  have hlhs :
      (∑' n : ℕ, QAnalogue.qBinom (1 / 2 : ℂ) (2 * n) n *
        (((-1 : ℂ) ^ n * (-(1 : ℂ) / -2) ^ (n.choose 2)) /
          (TauCeti.qPochhammer (-(1 / 2 : ℂ)) (1 / 2) n *
            TauCeti.qPochhammer (-((1 / 2 : ℂ) ^ (1 / 2 : ℂ))) (1 / 2) n *
            (1 - ((1 / 2 : ℂ) ^ (1 / 2 : ℂ)) ^ (2 * (n : ℤ) - 1)))) *
        ((2 : ℂ) ^ (-(3 / 2 : ℂ)) * (-(-2 : ℂ)) ^ (1 / 2 : ℂ) * 0) ^ n) =
        1 / (1 - ((Real.sqrt 2 : ℝ) : ℂ)) := by
    rw [tsum_eq_single 0]
    · simp only [QAnalogue.qBinom_zero_right, pow_zero, Nat.choose_zero_succ,
        TauCeti.qPochhammer_zero, one_mul, mul_one, mul_zero]
      rw [show (2 * ((0 : ℕ) : ℤ) - 1) = -(1 : ℤ) by norm_num, zpow_neg, zpow_one]
      have hinv : ((1 / 2 : ℂ) ^ (1 / 2 : ℂ))⁻¹ = (1 / 2 : ℂ) ^ (-(1 / 2 : ℂ)) := by
        rw [Complex.cpow_neg]
      rw [hinv, half_cpow_neg_half_eq_ofReal]
    · intro n hn
      rw [mul_zero, zero_pow hn, mul_zero]
  have hrhs :
      ((-(-2 : ℂ)) ^ (1 / 2 : ℂ) / ((1 - (1 / 2 : ℂ) ^ (1 / 2 : ℂ)) * (2 : ℂ) ^ (1 / 2 : ℂ))) *
        QCalculus.deformedBasicHypergeom ![(1 / 2 : ℂ) ^ (-(1 / 2 : ℂ))] ![] (1 / 2)
          (-(1 : ℂ) / -2) (-((2 : ℂ) ^ (-(1 / 2 : ℂ))) * (1 / 2 : ℂ) ^ (1 / 2 : ℂ) * 0) =
        1 / (1 - ((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ)) := by
    rw [mul_zero, QCalculus.deformedBasicHypergeom_zero_right, mul_one,
      show (-(-2 : ℂ)) = 2 by norm_num, two_cpow_half_eq_ofReal, half_cpow_half_eq_ofReal]
    have h2ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by linarith [sqrt_two_gt_one])
    field_simp [h2ne]
  rw [hlhs, hrhs]
  intro h
  have hre := congrArg Complex.re h
  have hl_re : (1 / (1 - ((Real.sqrt 2 : ℝ) : ℂ))).re = 1 / (1 - Real.sqrt 2) := by
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]
  have hr_re : (1 / (1 - ((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ))).re =
      1 / (1 - Real.sqrt (1 / 2 : ℝ)) := by
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hl_re, hr_re] at hre
  have hl_neg : 1 / (1 - Real.sqrt 2) < 0 :=
    div_neg_of_pos_of_neg one_pos (sub_neg.mpr sqrt_two_gt_one)
  have hr_pos : 0 < 1 / (1 - Real.sqrt (1 / 2 : ℝ)) :=
    div_pos one_pos (sub_pos.mpr sqrt_half_lt_one)
  linarith

/-! ### Erratum 8: Fifth Deformed $q$-Lehmer Identity -/

/-- Counterexample witness for the fifth deformed $q$-Lehmer series with $(1 - q)^2$ instead of
$(1 - q)^3$ in the denominator: at `(s, t, u, x) = (3, -2, 0, 1/10)`, setting `u = 0` truncates
both sides to elementary expressions differing by a factor of `1 - q = 1 / 2`. -/
theorem erratum8_theo_dfg_iden5_counterexample :
    (∑' m : ℕ,
      let n := m + 1
      QAnalogue.qBinom (LucasSequence.fibRatio (3 : ℂ) (-2)) (2 * n) n *
        ((-(0 : ℂ) / -2) ^ (n.choose 2) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio (3 : ℂ) (-2)) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio (3 : ℂ) (-2))
              (LucasSequence.fibRatio (3 : ℂ) (-2)) n *
            (1 - LucasSequence.fibRatio (3 : ℂ) (-2) ^ n) *
            (1 - LucasSequence.fibRatio (3 : ℂ) (-2) ^ (n + 1)))) *
        (4 * (1 / 10 : ℂ) / (-(-2 : ℂ) * LucasSequence.fibConst 3 (-2)) ^ (1 / 2 : ℂ)) ^ n) ≠
      (4 * (1 - LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 2 : ℂ)) * (1 / 10 : ℂ) /
        ((1 - LucasSequence.fibRatio (3 : ℂ) (-2)) ^ 2 *
          (1 + LucasSequence.fibRatio (3 : ℂ) (-2)) *
          (-(-2 : ℂ) * LucasSequence.fibConst 3 (-2)) ^ (1 / 2 : ℂ))) *
        QCalculus.deformedBasicHypergeom
          ![LucasSequence.fibRatio (3 : ℂ) (-2) * LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 2 : ℂ),
            LucasSequence.fibRatio (3 : ℂ) (-2), LucasSequence.fibRatio (3 : ℂ) (-2)]
          ![LucasSequence.fibRatio (3 : ℂ) (-2) ^ 2, LucasSequence.fibRatio (3 : ℂ) (-2) ^ 3]
          (LucasSequence.fibRatio (3 : ℂ) (-2)) (-(0 : ℂ) / -2)
          (-4 * 0 * (1 / 10 : ℂ) /
            (-2 * (-(-2 : ℂ) * LucasSequence.fibConst 3 (-2)) ^ (1 / 2 : ℂ))) := by
  rw [fibConst_three_neg_two, fibRatio_three_neg_two]
  have h0_arg : -(0 : ℂ) / -2 = 0 := by norm_num
  have hlhs :
      (∑' m : ℕ,
        QAnalogue.qBinom (1 / 2 : ℂ) (2 * (m + 1)) (m + 1) *
          ((-(0 : ℂ) / -2) ^ ((m + 1).choose 2) /
            (TauCeti.qPochhammer (-((1 / 2 : ℂ) ^ (1 / 2 : ℂ))) (1 / 2) (m + 1) *
              TauCeti.qPochhammer (-(1 / 2 : ℂ)) (1 / 2) (m + 1) *
              (1 - (1 / 2 : ℂ) ^ (m + 1)) * (1 - (1 / 2 : ℂ) ^ (m + 1 + 1)))) *
          (4 * (1 / 10 : ℂ) / (-(-2 : ℂ) * 2) ^ (1 / 2 : ℂ)) ^ (m + 1)) =
        (16 / 15 : ℂ) * (1 - (1 / 2 : ℂ) ^ (1 / 2 : ℂ)) := by
    rw [h0_arg, sqrt_four_cpow_half, tsum_eq_single 0]
    · simp only [zero_add, TauCeti.qPochhammer_one, pow_one]
      rw [show (1 : ℕ).choose 2 = 0 by decide, pow_zero, qBinom_half_two_one]
      have hd :
          ((1 - -((1 / 2 : ℂ) ^ (1 / 2 : ℂ))) * (1 - -(1 / 2 : ℂ)) * (1 - (1 / 2 : ℂ)) *
            (1 - (1 / 2 : ℂ) ^ (1 + 1)))⁻¹ =
            (32 / 9 : ℂ) * (1 - (1 / 2 : ℂ) ^ (1 / 2 : ℂ)) := by
        have h1 :
            (1 - -((1 / 2 : ℂ) ^ (1 / 2 : ℂ))) * (1 - -(1 / 2 : ℂ)) * (1 - (1 / 2 : ℂ)) *
              (1 - (1 / 2 : ℂ) ^ (1 + 1)) =
              (9 / 16 : ℂ) * (1 + (1 / 2 : ℂ) ^ (1 / 2 : ℂ)) := by
          have hpow : (1 / 2 : ℂ) ^ (1 + 1) = 1 / 4 := by norm_num
          rw [hpow]; ring
        rw [h1, mul_inv, inv_one_add_sqrt_half]
        norm_num; ring
      rw [one_div ((1 - -((1 / 2 : ℂ) ^ (1 / 2 : ℂ))) * _ * _ * _), hd]
      ring
    · intro m hm
      have hpos : 0 < (m + 1).choose 2 := by
        rw [Nat.choose_two_right]
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
        exact Nat.div_pos (by simp only [Nat.add_one_sub_one]; nlinarith) (by norm_num)
      rw [zero_pow hpos.ne', zero_div, mul_zero, zero_mul]
  have hrhs :
      (4 * (1 - (1 / 2 : ℂ) ^ (1 / 2 : ℂ)) * (1 / 10 : ℂ) /
          ((1 - (1 / 2 : ℂ)) ^ 2 * (1 + 1 / 2) * (-(-2 : ℂ) * 2) ^ (1 / 2 : ℂ))) *
        QCalculus.deformedBasicHypergeom ![(1 / 2 : ℂ) * (1 / 2 : ℂ) ^ (1 / 2 : ℂ), 1 / 2, 1 / 2]
          ![(1 / 2 : ℂ) ^ 2, (1 / 2 : ℂ) ^ 3] (1 / 2) (-(0 : ℂ) / -2)
          (-4 * 0 * (1 / 10 : ℂ) / (-2 * (-(-2 : ℂ) * 2) ^ (1 / 2 : ℂ))) =
        (8 / 15 : ℂ) * (1 - (1 / 2 : ℂ) ^ (1 / 2 : ℂ)) := by
    rw [show (-4 * (0 : ℂ) * (1 / 10 : ℂ) / (-2 * (-(-2 : ℂ) * 2) ^ (1 / 2 : ℂ))) = 0 by simp,
      QCalculus.deformedBasicHypergeom_zero_right, mul_one, sqrt_four_cpow_half]
    ring
  rw [hlhs, hrhs]
  intro h
  have h2 : (16 / 15 : ℂ) - 8 / 15 = 0 := by
    apply mul_right_cancel₀ one_sub_sqrt_half_ne_zero; linear_combination h
  norm_num at h2

/-! ### Erratum 9: Seventh Deformed $q$-Lehmer Identity -/

/-- Counterexample witness for the seventh deformed $q$-Lehmer series omitting $(1 - q)$ in its
first right-hand term: at `(s, t, u, x) = (3, -2, 0, 1/10)`, setting `u = 0` truncates both sides
to elementary expressions differing by a factor of `1 - q = 1 / 2`. -/
theorem erratum9_theo_dfg_iden7_counterexample :
    (∑' m : ℕ,
      let n := m + 1
      QAnalogue.qBinom (LucasSequence.fibRatio (3 : ℂ) (-2)) (2 * n) n *
        ((1 - LucasSequence.fibRatio (3 : ℂ) (-2) ^ n) ^ 2 * (-(0 : ℂ) / -2) ^ (n.choose 2) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio (3 : ℂ) (-2)) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio (3 : ℂ) (-2))
              (LucasSequence.fibRatio (3 : ℂ) (-2)) n)) *
        (4 * (1 / 10 : ℂ) / (-(-2 : ℂ) * LucasSequence.fibConst 3 (-2)) ^ (1 / 2 : ℂ)) ^ n) ≠
      (4 * (1 - LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 2 : ℂ)) * (1 / 10 : ℂ) /
        (-(-2 : ℂ) * LucasSequence.fibConst 3 (-2)) ^ (1 / 2 : ℂ)) *
        QCalculus.deformedBasicHypergeom
          ![LucasSequence.fibRatio (3 : ℂ) (-2) * LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 2 : ℂ)]
          ![] (LucasSequence.fibRatio (3 : ℂ) (-2)) (-(0 : ℂ) / -2)
          (-4 * LucasSequence.fibRatio (3 : ℂ) (-2) * 0 * (1 / 10 : ℂ) /
            (-2 * (-(-2 : ℂ) * LucasSequence.fibConst 3 (-2)) ^ (1 / 2 : ℂ))) +
      (4 ^ 2 * TauCeti.qPochhammer (LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 2 : ℂ))
          (LucasSequence.fibRatio (3 : ℂ) (-2)) 2 * 0 * (1 / 10 : ℂ) ^ 2 /
          ((-2 : ℂ) ^ 2 * LucasSequence.fibConst 3 (-2))) *
        QCalculus.deformedBasicHypergeom
          ![LucasSequence.fibRatio (3 : ℂ) (-2) ^ 2 *
            LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 2 : ℂ)]
          ![] (LucasSequence.fibRatio (3 : ℂ) (-2)) (-(0 : ℂ) / -2)
          (-4 * (0 : ℂ) ^ 2 * (1 / 10 : ℂ) /
            ((-2 : ℂ) ^ 2 * (-(-2 : ℂ) * LucasSequence.fibConst 3 (-2)) ^ (1 / 2 : ℂ))) := by
  rw [fibConst_three_neg_two, fibRatio_three_neg_two]
  have h0_arg : -(0 : ℂ) / -2 = 0 := by norm_num
  have hlhs :
      (∑' m : ℕ,
        QAnalogue.qBinom (1 / 2 : ℂ) (2 * (m + 1)) (m + 1) *
          ((1 - (1 / 2 : ℂ) ^ (m + 1)) ^ 2 * (-(0 : ℂ) / -2) ^ ((m + 1).choose 2) /
            (TauCeti.qPochhammer (-((1 / 2 : ℂ) ^ (1 / 2 : ℂ))) (1 / 2) (m + 1) *
              TauCeti.qPochhammer (-(1 / 2 : ℂ)) (1 / 2) (m + 1))) *
          (4 * (1 / 10 : ℂ) / (-(-2 : ℂ) * 2) ^ (1 / 2 : ℂ)) ^ (m + 1)) =
        (1 / 10 : ℂ) * (1 - (1 / 2 : ℂ) ^ (1 / 2 : ℂ)) := by
    rw [h0_arg, sqrt_four_cpow_half, tsum_eq_single 0]
    · simp only [zero_add, TauCeti.qPochhammer_one, pow_one]
      rw [show (1 : ℕ).choose 2 = 0 by decide, pow_zero, qBinom_half_two_one]
      have hd :
          ((1 - -((1 / 2 : ℂ) ^ (1 / 2 : ℂ))) * (1 - -(1 / 2 : ℂ)))⁻¹ =
            (4 / 3 : ℂ) * (1 - (1 / 2 : ℂ) ^ (1 / 2 : ℂ)) := by
        have h1 : (1 - -((1 / 2 : ℂ) ^ (1 / 2 : ℂ))) * (1 - -(1 / 2 : ℂ)) =
            (3 / 2 : ℂ) * (1 + (1 / 2 : ℂ) ^ (1 / 2 : ℂ)) := by ring
        rw [h1, mul_inv, inv_one_add_sqrt_half]; norm_num; ring
      rw [div_eq_mul_inv ((1 - 1 / 2 : ℂ) ^ 2 * 1) _, hd]; ring
    · intro m hm
      have hpos : 0 < (m + 1).choose 2 := by
        rw [Nat.choose_two_right]
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
        exact Nat.div_pos (by simp only [Nat.add_one_sub_one]; nlinarith) (by norm_num)
      rw [zero_pow hpos.ne', mul_zero, zero_div, mul_zero, zero_mul]
  have hrhs :
      (4 * (1 - (1 / 2 : ℂ) ^ (1 / 2 : ℂ)) * (1 / 10 : ℂ) / (-(-2 : ℂ) * 2) ^ (1 / 2 : ℂ)) *
          QCalculus.deformedBasicHypergeom ![(1 / 2 : ℂ) * (1 / 2 : ℂ) ^ (1 / 2 : ℂ)] ![] (1 / 2)
            (-(0 : ℂ) / -2) (-4 * (1 / 2) * 0 * (1 / 10) / (-2 * (-(-2 : ℂ) * 2) ^ (1 / 2 : ℂ))) +
        (4 ^ 2 * TauCeti.qPochhammer ((1 / 2 : ℂ) ^ (1 / 2 : ℂ)) (1 / 2) 2 * 0 * (1 / 10 : ℂ) ^ 2 /
            ((-2 : ℂ) ^ 2 * 2)) *
          QCalculus.deformedBasicHypergeom
            ![(1 / 2 : ℂ) ^ 2 * (1 / 2 : ℂ) ^ (1 / 2 : ℂ)] ![] (1 / 2) (-(0 : ℂ) / -2)
            (-4 * 0 ^ 2 * (1 / 10 : ℂ) / ((-2 : ℂ) ^ 2 * (-(-2 : ℂ) * 2) ^ (1 / 2 : ℂ))) =
        (1 / 5 : ℂ) * (1 - (1 / 2 : ℂ) ^ (1 / 2 : ℂ)) := by
    rw [show (-4 * (1 / 2 : ℂ) * 0 * (1 / 10) / (-2 * (-(-2 : ℂ) * 2) ^ (1 / 2 : ℂ))) = 0 by simp,
      QCalculus.deformedBasicHypergeom_zero_right, mul_one, sqrt_four_cpow_half]
    simp only [mul_zero, zero_mul, zero_div, add_zero]; ring
  rw [hlhs, hrhs]
  intro h
  have h2 : (1 / 10 : ℂ) - 1 / 5 = 0 := by
    apply mul_right_cancel₀ one_sub_sqrt_half_ne_zero; linear_combination h
  norm_num at h2

/-! ### Erratum 10: Eighth Deformed $q$-Lehmer Identity -/

/-- Counterexample witness for the eighth deformed $q$-Lehmer series starting at `n = 1` without
the factor `x` on the left-hand side: at `(s, t, u, x) = (3, -2, 0, 1/10)`, the series collapses
to its `n = 1` term (`< 1 / 50` in real part) while the right-hand side exceeds `1 / 5`. -/
theorem erratum10_theo_dfg_iden8_counterexample :
    (∑' m : ℕ,
      let n := m + 1
      QAnalogue.qBinom (LucasSequence.fibRatio (3 : ℂ) (-2)) (2 * n) n *
        ((-(0 : ℂ) / -2) ^ (n.choose 2) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio (3 : ℂ) (-2)) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio (3 : ℂ) (-2))
              (LucasSequence.fibRatio (3 : ℂ) (-2)) n *
            (1 - LucasSequence.fibRatio (3 : ℂ) (-2) ^ (2 * n + 1)))) *
        (4 * (1 / 10 : ℂ) ^ 2 / (-(-2 : ℂ) * LucasSequence.fibConst 3 (-2)) ^ (1 / 2 : ℂ)) ^ n) ≠
      ((1 / 10 : ℂ) / (1 - LucasSequence.fibRatio (3 : ℂ) (-2))) *
        QCalculus.deformedBasicHypergeom
          ![LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 2 : ℂ),
            LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 2 : ℂ),
            -(LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 2 : ℂ))]
          ![LucasSequence.fibRatio (3 : ℂ) (-2) * LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 2 : ℂ),
            -(LucasSequence.fibRatio (3 : ℂ) (-2) *
              LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 2 : ℂ))]
          (LucasSequence.fibRatio (3 : ℂ) (-2)) (-(0 : ℂ) / -2)
          (-4 * (1 / 10 : ℂ) ^ 2 / (-2 * LucasSequence.fibConst 3 (-2) ^ (1 / 2 : ℂ))) := by
  rw [fibConst_three_neg_two, fibRatio_three_neg_two]
  have h0_arg : -(0 : ℂ) / -2 = 0 := by norm_num
  have hlhs_re :
      (∑' m : ℕ,
        QAnalogue.qBinom (1 / 2 : ℂ) (2 * (m + 1)) (m + 1) *
          ((-(0 : ℂ) / -2) ^ ((m + 1).choose 2) /
            (TauCeti.qPochhammer (-((1 / 2 : ℂ) ^ (1 / 2 : ℂ))) (1 / 2) (m + 1) *
              TauCeti.qPochhammer (-(1 / 2 : ℂ)) (1 / 2) (m + 1) *
              (1 - (1 / 2 : ℂ) ^ (2 * (m + 1) + 1)))) *
          (4 * (1 / 10 : ℂ) ^ 2 / (-(-2 : ℂ) * 2) ^ (1 / 2 : ℂ)) ^ (m + 1)).re < 1 / 50 := by
    rw [h0_arg, sqrt_four_cpow_half, tsum_eq_single 0]
    · simp only [zero_add, TauCeti.qPochhammer_one, pow_one]
      rw [show (1 : ℕ).choose 2 = 0 by decide, pow_zero, qBinom_half_two_one,
        half_cpow_half_eq_ofReal]
      have hcast :
          ((3 / 2 : ℂ) * (1 / ((1 - -((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ)) *
            (1 - -(1 / 2 : ℂ)) * (1 - (1 / 2 : ℂ) ^ (2 * 1 + 1)))) *
            (4 * (1 / 10 : ℂ) ^ 2 / 2)).re =
            (4 / 175 : ℝ) / (1 + Real.sqrt (1 / 2 : ℝ)) := by
        have h1 : (1 - -((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ)) =
            ((1 + Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; ring
        have h2 : (1 - -(1 / 2 : ℂ)) = (3 / 2 : ℂ) := by norm_num
        have h3 : (1 - (1 / 2 : ℂ) ^ (2 * 1 + 1)) = (7 / 8 : ℂ) := by norm_num
        rw [h1, h2, h3]
        have hs : (((1 + Real.sqrt (1 / 2 : ℝ) : ℝ)) : ℂ) ≠ 0 := by
          rw [Complex.ofReal_ne_zero]; linarith [Real.sqrt_nonneg (1 / 2 : ℝ)]
        have hc :
            (3 / 2 : ℂ) * (1 / (((1 + Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ) *
                (3 / 2 : ℂ) * (7 / 8 : ℂ))) * (4 * (1 / 10 : ℂ) ^ 2 / 2) =
              (((4 / 175 : ℝ) / (1 + Real.sqrt (1 / 2 : ℝ)) : ℝ) : ℂ) := by
          push_cast; field_simp [hs]; ring
        rw [hc, Complex.ofReal_re]
      rw [hcast]
      have hsqrt_gt : (1 / 2 : ℝ) < Real.sqrt (1 / 2 : ℝ) := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      have hlt2 : (4 / 175 : ℝ) / (1 + Real.sqrt (1 / 2 : ℝ)) < (4 / 175 : ℝ) / (3 / 2) :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
      linarith
    · intro m hm
      have hpos : 0 < (m + 1).choose 2 := by
        rw [Nat.choose_two_right]
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
        exact Nat.div_pos (by simp only [Nat.add_one_sub_one]; nlinarith) (by norm_num)
      rw [zero_pow hpos.ne', zero_div, mul_zero, zero_mul]
  have hrhs_re :
      (1 / 5 : ℝ) ≤
        ((1 / 10 : ℂ) / (1 - 1 / 2) *
          QCalculus.deformedBasicHypergeom
            ![(1 / 2 : ℂ) ^ (1 / 2 : ℂ), (1 / 2 : ℂ) ^ (1 / 2 : ℂ), -((1 / 2 : ℂ) ^ (1 / 2 : ℂ))]
            ![(1 / 2 : ℂ) * (1 / 2 : ℂ) ^ (1 / 2 : ℂ), -((1 / 2 : ℂ) * (1 / 2 : ℂ) ^ (1 / 2 : ℂ))]
            (1 / 2) (-(0 : ℂ) / -2) (-4 * (1 / 10 : ℂ) ^ 2 / (-2 * (2 : ℂ) ^ (1 / 2 : ℂ)))).re := by
    rw [h0_arg, QCalculus.deformedBasicHypergeom_def, tsum_eq_sum (s := Finset.range 2)]
    · rw [Finset.sum_range_succ, Finset.sum_range_one, QCalculus.deformedBasicHypergeomTerm_zero,
        QCalculus.deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
        Fin.prod_univ_three, Fin.prod_univ_two]
      have hexp : ((1 : ℤ) + (2 : ℕ) - (3 : ℕ)) = (0 : ℤ) := rfl
      simp only [hexp, zpow_zero, mul_one, pow_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, TauCeti.qPochhammer_one]
      rw [show (1 : ℕ).choose 2 = 0 by decide, pow_zero, one_mul]
      have hden : (1 - (1 / 2 : ℂ) * (1 / 2 : ℂ) ^ (1 / 2 : ℂ)) *
          (1 + (1 / 2 : ℂ) * (1 / 2 : ℂ) ^ (1 / 2 : ℂ)) = 7 / 8 := by
        have h2 : ((1 / 2 : ℂ) ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = 1 / 2 := by
          rw [← Complex.cpow_nat_mul]; norm_num
        linear_combination -h2 / 4
      have hterm :
          (1 - (1 / 2 : ℂ) ^ (1 / 2 : ℂ)) * (1 - (1 / 2 : ℂ) ^ (1 / 2 : ℂ)) *
              (1 + (1 / 2 : ℂ) ^ (1 / 2 : ℂ)) /
            ((1 - (1 / 2 : ℂ)) * ((1 - (1 / 2 : ℂ) * (1 / 2 : ℂ) ^ (1 / 2 : ℂ)) *
              (1 + (1 / 2 : ℂ) * (1 / 2 : ℂ) ^ (1 / 2 : ℂ)))) *
            (-4 * (1 / 10 : ℂ) ^ 2 / (-2 * (2 : ℂ) ^ (1 / 2 : ℂ))) =
            (((8 / 350 : ℝ) * (1 - Real.sqrt (1 / 2 : ℝ)) / Real.sqrt 2 : ℝ) : ℂ) := by
        have hr1 : (1 - (1 / 2 : ℂ) ^ (1 / 2 : ℂ)) * (1 - (1 / 2 : ℂ) ^ (1 / 2 : ℂ)) *
            (1 + (1 / 2 : ℂ) ^ (1 / 2 : ℂ)) =
            (1 / 2 : ℂ) * (1 - (1 / 2 : ℂ) ^ (1 / 2 : ℂ)) := by
          linear_combination (1 - (1 / 2 : ℂ) ^ (1 / 2 : ℂ)) * half_sqrt_diff_prod
        rw [hr1, hden, half_cpow_half_eq_ofReal, two_cpow_half_eq_ofReal]
        push_cast
        have hs2 : Real.sqrt 2 ≠ 0 := by linarith [sqrt_two_gt_one]
        field_simp [hs2]
        ring
      rw [show (1 / 10 : ℂ) / (1 - (1 / 2 : ℂ)) = ((1 / 5 : ℝ) : ℂ) by norm_num,
        show (1 - -((1 / 2 : ℂ) ^ (1 / 2 : ℂ))) = 1 + (1 / 2 : ℂ) ^ (1 / 2 : ℂ) by ring,
        show (1 - -((1 / 2 : ℂ) * (1 / 2 : ℂ) ^ (1 / 2 : ℂ))) =
          1 + (1 / 2 : ℂ) * (1 / 2 : ℂ) ^ (1 / 2 : ℂ) by ring,
        hterm, show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.ofReal_re]
      have hpos : 0 ≤ (8 / 350 : ℝ) * (1 - Real.sqrt (1 / 2 : ℝ)) / Real.sqrt 2 := by
        have h1 : 0 ≤ 1 - Real.sqrt (1 / 2 : ℝ) := sub_nonneg.mpr sqrt_half_lt_one.le
        have h2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
        positivity
      nlinarith
    · intro k hk
      rw [Finset.mem_range, not_lt] at hk
      have hpos : 0 < k.choose 2 := by
        rw [Nat.choose_two_right]
        rcases k with _ | _ | m
        · omega
        · omega
        · simp only [Nat.add_one_sub_one]; exact Nat.div_pos (by nlinarith) (by norm_num)
      rw [QCalculus.deformedBasicHypergeomTerm_def, zero_pow hpos.ne', zero_mul]
  intro h
  have hre := congrArg Complex.re h
  linarith

end Papers.arxiv_2504_07352
