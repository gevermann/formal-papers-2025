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

public import PaperLib.Analysis.QCalculus.Deformed
public import PaperLib.NumberTheory.FibonacciPolynomial.Fibonomial

/-!
# Section 6 Errata Counterexample Witnesses for arXiv:2504.07352v1

This module provides Lean 4 counterexample and divergence witnesses on canonical mathematical
carriers (`ℝ`, `ℂ`, `TauCeti.qPochhammer`, `TauCeti.qPochhammerInf`, `QAnalogue.qBinom`,
`QCalculus.basicHypergeom`, `QCalculus.deformedBasicHypergeom`, `QCalculus.phi32`,
`LucasSequence.fibConst`, `LucasSequence.fibRatio`, and `LucasSequence.stCatalan`) for
discrepancies across Section 6 (`main.tex` L792–1257) of Ronald Orozco López, *Interesting
Deformed $q$-Series Involving The Central Fibonomial Coefficient* (`arXiv:2504.07352v1`).

## Main declarations

* Section 6.1 (Euler-Type 1): `erratum11_sec5_1_L802_counterexample` (L802, `-x` vs `4 x`),
  `erratum11_sec5_1_L869_counterexample` (L868–875, `n = 1` shift and missing `x`).
* Section 6.2 (Euler-Type 2): `erratum11_sec5_2_L885_not_summable` (L885, divergent
  `{}_2\phi_1(0, 0; ...; q, q^(-1/2))`), `erratum11_sec5_2_L895_counterexample` (L895, Andrews
  specialization sign and `(-√q; q^2)_∞`), `erratum11_sec6_2_L898_counterexample` (L898–900,
  `4 x = √(-t) q` and `-x` sign), `erratum11_sec5_2_L967_counterexample` (L966–973).
* Section 6.3 (Rogers--Ramanujan-Type): `erratum11_sec5_3_L1066_counterexample` (L1065–1072).
* Section 6.4 (Exton-Type): `erratum11_sec6_4_L1089_counterexample` (L1089–1096, omitted sign
  negation in `{}_2\phi_2`), `erratum11_sec5_4_L1163_counterexample` (L1162–1169).
* Section 6.5 (`(s, t)`-Catalan): `erratum11_sec6_5_L1187_not_summable` (L1187–1194, divergence
  at `(s, t, x) = (1, 1, 1)`), `erratum11_sec5_5_L1250_counterexample` (L1249–1256).
-/

@[expose] public section

namespace Papers.arxiv_2504_07352

/-! ### Private Helpers for `(3, -2)` and Elementary Real Product Bounds -/

private lemma fibConst_three_neg_two_spec :
    LucasSequence.fibConst (3 : ℂ) (-2) = 2 := by
  have h := LucasSequence.fibConst_real_eq (s := (3 : ℝ)) (t := (-2 : ℝ)) (by norm_num)
  norm_num at h
  exact h

private lemma fibConstConj_three_neg_two_spec :
    LucasSequence.fibConstConj (3 : ℂ) (-2) = 1 := by
  have h := LucasSequence.fibConstConj_real_eq (s := (3 : ℝ)) (t := (-2 : ℝ)) (by norm_num)
  norm_num at h
  exact h

private lemma fibRatio_three_neg_two_spec :
    LucasSequence.fibRatio (3 : ℂ) (-2) = 1 / 2 := by
  rw [LucasSequence.fibRatio_def, fibConst_three_neg_two_spec,
    fibConstConj_three_neg_two_spec, one_div]

private lemma half_cpow_half_eq_ofReal_spec :
    ((1 / 2 : ℂ) ^ (1 / 2 : ℂ)) = ((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (1 / 2 : ℝ),
    ← Real.sqrt_eq_rpow]

private lemma two_cpow_half_eq_ofReal_spec :
    ((2 : ℂ) ^ (1 / 2 : ℂ)) = ((Real.sqrt (2 : ℝ) : ℝ) : ℂ) := by
  rw [show (2 : ℂ) ^ (1 / 2 : ℂ) = ((2 : ℝ) : ℂ) ^ ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2) (1 / 2 : ℝ),
    ← Real.sqrt_eq_rpow]

private lemma half_cpow_neg_half_eq_ofReal_spec :
    ((1 / 2 : ℂ) ^ (-(1 / 2 : ℂ))) = ((Real.sqrt (2 : ℝ) : ℝ) : ℂ) := by
  rw [Complex.cpow_neg, half_cpow_half_eq_ofReal_spec, ← Complex.ofReal_inv]
  congr 1
  rw [Real.sqrt_div (by norm_num), Real.sqrt_one, one_div, inv_inv]

private lemma sqrt_four_cpow_half_spec :
    (-(-2 : ℂ) * 2) ^ (1 / 2 : ℂ) = 2 := by
  rw [show (-(-2 : ℂ) * 2) = ((4 : ℝ) : ℂ) by norm_num,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 4) (1 / 2 : ℝ), ← Real.sqrt_eq_rpow,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

private lemma sqrt_two_gt_one_spec : (1 : ℝ) < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

private lemma sqrt_half_lt_one_spec : Real.sqrt (1 / 2 : ℝ) < 1 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private lemma qPochhammer_half_pos_spec (n : ℕ) :
    0 < TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) n :=
  TauCeti.qPochhammer_pos (by norm_num) (by norm_num) (by norm_num) n

private lemma qPochhammerInf_ofReal_spec {a q : ℝ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (a : ℂ) (q : ℂ) = ((TauCeti.qPochhammerInf a q : ℝ) : ℂ) := by
  have hqC : ‖(q : ℂ)‖ < 1 := by simpa using hq
  have h1 : Filter.Tendsto (fun n : ℕ ↦ ((TauCeti.qPochhammer a q n : ℝ) : ℂ))
      Filter.atTop (nhds (TauCeti.qPochhammerInf (a : ℂ) (q : ℂ))) :=
    (TauCeti.tendsto_qPochhammer hqC (a : ℂ)).congr fun n ↦ by
      simpa using (TauCeti.map_qPochhammer Complex.ofRealHom a q n).symm
  have h2 : Filter.Tendsto (fun n : ℕ ↦ ((TauCeti.qPochhammer a q n : ℝ) : ℂ))
      Filter.atTop (nhds ((TauCeti.qPochhammerInf a q : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (TauCeti.tendsto_qPochhammer hq a)
  exact tendsto_nhds_unique h1 h2

private lemma one_le_qPochhammerInf_of_nonpos_spec {a q : ℝ}
    (ha : a ≤ 0) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (1 : ℝ) ≤ TauCeti.qPochhammerInf a q := by
  have hq : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq0] using hq1
  refine ge_of_tendsto (TauCeti.tendsto_qPochhammer hq a) (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [TauCeti.qPochhammer_def]
  refine Finset.one_le_prod₀ fun k _ ↦ ?_
  have hp : a * q ^ k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha (pow_nonneg hq0 k)
  linarith

private lemma qPochhammer_sqrt_half_div_half_pos_spec (n : ℕ) :
    0 < TauCeti.qPochhammer (Real.sqrt (1 / 2 : ℝ)) (1 / 2) n /
      TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) n :=
  div_pos (TauCeti.qPochhammer_pos sqrt_half_lt_one_spec (by norm_num) (by norm_num) n)
    (qPochhammer_half_pos_spec n)

private lemma qPochhammer_sqrt_half_div_half_le_one_spec (n : ℕ) :
    TauCeti.qPochhammer (Real.sqrt (1 / 2 : ℝ)) (1 / 2) n /
      TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) n ≤ 1 := by
  rw [div_le_one (qPochhammer_half_pos_spec n), TauCeti.qPochhammer_def, TauCeti.qPochhammer_def]
  refine Finset.prod_le_prod₀ (fun k _ ↦ ?_) (fun k _ ↦ ?_)
  · have hp : Real.sqrt (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k ≤ Real.sqrt (1 / 2 : ℝ) :=
      mul_le_of_le_one_right (Real.sqrt_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
    linarith [sqrt_half_lt_one_spec]
  · have hhalf : (1 / 2 : ℝ) < Real.sqrt (1 / 2 : ℝ) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hp : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k ≤ Real.sqrt (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right hhalf.le (pow_nonneg (by norm_num) k)
    linarith

private lemma qBinom_div_neg_qPochhammer_eq_spec (n : ℕ) :
    QAnalogue.qBinom (1 / 2 : ℂ) (2 * n) n *
        (1 / (TauCeti.qPochhammer (-((1 / 2 : ℂ) ^ (1 / 2 : ℂ))) (1 / 2) n *
          TauCeti.qPochhammer (-(1 / 2 : ℂ)) (1 / 2) n)) =
      ((TauCeti.qPochhammer (Real.sqrt (1 / 2 : ℝ)) (1 / 2) n /
          TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) n : ℝ) : ℂ) := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  rw [LucasSequence.qBinom_two_mul_self_eq_qPochhammer hq n]
  have h1 : TauCeti.qPochhammer (-((1 / 2 : ℂ) ^ (1 / 2 : ℂ))) (1 / 2) n ≠ 0 := by
    rw [TauCeti.qPochhammer_ne_zero_iff]
    intro k _ hk
    have hnorm : ‖-((1 / 2 : ℂ) ^ (1 / 2 : ℂ)) * (1 / 2 : ℂ) ^ k‖ < 1 := by
      rw [norm_mul, norm_neg, half_cpow_half_eq_ofReal_spec, Complex.norm_real, norm_pow,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      exact (mul_le_of_le_one_right (Real.sqrt_nonneg _)
        (pow_le_one₀ (by norm_num) (by norm_num))).trans_lt sqrt_half_lt_one_spec
    rw [hk, norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  have h2 : TauCeti.qPochhammer (-(1 / 2 : ℂ)) (1 / 2) n ≠ 0 := by
    rw [TauCeti.qPochhammer_ne_zero_iff]
    intro k _ hk
    have hnorm : ‖-(1 / 2 : ℂ) * (1 / 2 : ℂ) ^ k‖ < 1 := by
      rw [norm_mul, norm_neg, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      exact (mul_le_of_le_one_right (by norm_num)
        (pow_le_one₀ (by norm_num) (by norm_num))).trans_lt (by norm_num)
    rw [hk, norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  have hcancel :
      (TauCeti.qPochhammer ((1 / 2 : ℂ) ^ (1 / 2 : ℂ)) (1 / 2) n *
          TauCeti.qPochhammer (-((1 / 2 : ℂ) ^ (1 / 2 : ℂ))) (1 / 2) n *
          TauCeti.qPochhammer (-(1 / 2 : ℂ)) (1 / 2) n /
        TauCeti.qPochhammer (1 / 2 : ℂ) (1 / 2) n) *
        (1 / (TauCeti.qPochhammer (-((1 / 2 : ℂ) ^ (1 / 2 : ℂ))) (1 / 2) n *
          TauCeti.qPochhammer (-(1 / 2 : ℂ)) (1 / 2) n)) =
        TauCeti.qPochhammer ((1 / 2 : ℂ) ^ (1 / 2 : ℂ)) (1 / 2) n /
          TauCeti.qPochhammer (1 / 2 : ℂ) (1 / 2) n := by
    field_simp [h1, h2]
  rw [hcancel, half_cpow_half_eq_ofReal_spec]
  have hc1 : TauCeti.qPochhammer ((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ) (1 / 2) n =
      ((TauCeti.qPochhammer (Real.sqrt (1 / 2 : ℝ)) (1 / 2) n : ℝ) : ℂ) := by
    simpa using (TauCeti.map_qPochhammer Complex.ofRealHom (Real.sqrt (1 / 2 : ℝ)) (1 / 2) n).symm
  have hc2 : TauCeti.qPochhammer (1 / 2 : ℂ) (1 / 2) n =
      ((TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) n : ℝ) : ℂ) := by
    simpa using (TauCeti.map_qPochhammer Complex.ofRealHom (1 / 2 : ℝ) (1 / 2) n).symm
  rw [hc1, hc2, Complex.ofReal_div]

private lemma one_sub_sum_le_prod_spec {x : ℕ → ℝ}
    (hx0 : ∀ k, 0 ≤ x k) (hx1 : ∀ k, x k ≤ 1) (n : ℕ) :
    1 - ∑ k ∈ Finset.range n, x k ≤ ∏ k ∈ Finset.range n, (1 - x k) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, Finset.prod_range_succ]
      have hsum0 : 0 ≤ ∑ k ∈ Finset.range n, x k := Finset.sum_nonneg fun k _ ↦ hx0 k
      have h1x : 0 ≤ 1 - x n := sub_nonneg.mpr (hx1 n)
      have hx0n : 0 ≤ x n := hx0 n
      have h1 : 1 - (∑ k ∈ Finset.range n, x k + x n) ≤
          (1 - ∑ k ∈ Finset.range n, x k) * (1 - x n) := by nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_right ih h1x)

private lemma sec6_tsum_zero_ne_two_mul_basicHypergeom_zero
    {a : ℕ → ℂ} {r s : ℕ} (α : Fin r → ℂ) (β : Fin s → ℂ) (q : ℂ) :
    (∑' m : ℕ, a m * (0 : ℂ) ^ (m + 1)) ≠
      (1 / (1 - (1 / 2 : ℂ))) * QCalculus.basicHypergeom α β q 0 := by
  have hlhs : (∑' m : ℕ, a m * (0 : ℂ) ^ (m + 1)) = 0 := by
    have hz : ∀ m : ℕ, a m * (0 : ℂ) ^ (m + 1) = 0 := fun m ↦ by
      simp [zero_pow (Nat.succ_ne_zero m)]
    simp_rw [hz, tsum_zero]
  have hrhs : (1 / (1 - (1 / 2 : ℂ))) * QCalculus.basicHypergeom α β q 0 = 2 := by
    rw [QCalculus.basicHypergeom_def, tsum_eq_single 0]
    · simp; norm_num
    · intro k hk; rw [QCalculus.basicHypergeomTerm_def, zero_pow hk, mul_zero]
  rw [hlhs, hrhs]
  norm_num

/-! ### Section 6 Discrepancy Witnesses -/

/-- Counterexample witness for Euler-Type 1 identity 2 where `-x` replaces `4 x` on the left-hand
side: at `(s, t, x) = (3, -2, 1/10)`, the left-hand side has norm at most `20 / 19` while the
right-hand side exceeds `39 / 35`. -/
theorem erratum11_sec5_1_L802_counterexample :
    let s : ℂ := 3
    let t : ℂ := -2
    let x : ℂ := 1 / 10
    let φ := LucasSequence.fibConst s t
    let q := LucasSequence.fibRatio s t
    (∑' n : ℕ, QAnalogue.qBinom q (2 * n) n *
      (1 / (TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q n * TauCeti.qPochhammer (-q) q n)) *
      (-x / (-t * φ) ^ (1 / 2 : ℂ)) ^ n) ≠
      TauCeti.qPochhammerInf (4 * x * (-q / (t * φ)) ^ (1 / 2 : ℂ)) q /
        TauCeti.qPochhammerInf (4 * x / (-t * φ) ^ (1 / 2 : ℂ)) q := by
  dsimp only
  rw [fibConst_three_neg_two_spec, fibRatio_three_neg_two_spec]
  have h8sq : (-(1 / 2 : ℂ) / (-2 * 2)) ^ (1 / 2 : ℂ) =
      (((1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [show -(1 / 2 : ℂ) / (-2 * 2) = (((1 / 4 : ℝ) * (1 / 2 : ℝ) : ℝ) : ℂ) by norm_num,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 1 / 4 * (1 / 2)) (1 / 2 : ℝ),
      ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num),
      show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [sqrt_four_cpow_half_spec, h8sq]
  have hlhs_norm :
      ‖∑' n : ℕ, QAnalogue.qBinom (1 / 2 : ℂ) (2 * n) n *
          (1 / (TauCeti.qPochhammer (-((1 / 2 : ℂ) ^ (1 / 2 : ℂ))) (1 / 2) n *
            TauCeti.qPochhammer (-(1 / 2 : ℂ)) (1 / 2) n)) *
          (-(1 / 10 : ℂ) / 2) ^ n‖ ≤ 20 / 19 := by
    have hgeom : Summable fun n : ℕ ↦ (1 / 20 : ℝ) ^ n :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hbound : ∀ n : ℕ,
        ‖QAnalogue.qBinom (1 / 2 : ℂ) (2 * n) n *
            (1 / (TauCeti.qPochhammer (-((1 / 2 : ℂ) ^ (1 / 2 : ℂ))) (1 / 2) n *
              TauCeti.qPochhammer (-(1 / 2 : ℂ)) (1 / 2) n)) *
            (-(1 / 10 : ℂ) / 2) ^ n‖ ≤ (1 / 20 : ℝ) ^ n := fun n ↦ by
      rw [qBinom_div_neg_qPochhammer_eq_spec n, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (qPochhammer_sqrt_half_div_half_pos_spec n).le, norm_pow,
        show ‖-(1 / 10 : ℂ) / 2‖ = (1 / 20 : ℝ) by norm_num]
      exact mul_le_of_le_one_left (by positivity) (qPochhammer_sqrt_half_div_half_le_one_spec n)
    have hsum_norm : Summable fun n : ℕ ↦
        ‖QAnalogue.qBinom (1 / 2 : ℂ) (2 * n) n *
            (1 / (TauCeti.qPochhammer (-((1 / 2 : ℂ) ^ (1 / 2 : ℂ))) (1 / 2) n *
              TauCeti.qPochhammer (-(1 / 2 : ℂ)) (1 / 2) n)) *
            (-(1 / 10 : ℂ) / 2) ^ n‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hgeom
    calc ‖∑' n : ℕ, _‖
        ≤ ∑' n : ℕ, ‖_‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' n : ℕ, (1 / 20 : ℝ) ^ n := hsum_norm.tsum_le_tsum hbound hgeom
      _ = 20 / 19 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hrhs_gt : (39 / 35 : ℝ) <
      (TauCeti.qPochhammerInf (4 * (1 / 10 : ℂ) * (((1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ))
          (1 / 2) /
        TauCeti.qPochhammerInf (4 * (1 / 10 : ℂ) / 2) (1 / 2)).re := by
    have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
    have hz : ‖(1 / 5 : ℝ)‖ < 1 := by norm_num
    have hqb := QCalculus.tsum_qBinomial (Real.sqrt (1 / 2 : ℝ)) hq hz
    have harg1 : (4 * (1 / 10 : ℂ) * (((1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ)) =
        ((Real.sqrt (1 / 2 : ℝ) * (1 / 5 : ℝ) : ℝ) : ℂ) := by
      push_cast; ring
    have harg2 : (4 * (1 / 10 : ℂ) / 2) = ((1 / 5 : ℝ) : ℂ) := by norm_num
    rw [harg1, harg2, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      qPochhammerInf_ofReal_spec hq, qPochhammerInf_ofReal_spec hq,
      ← Complex.ofReal_div, Complex.ofReal_re, ← hqb]
    have hsum := QCalculus.summable_qBinomial_term (Real.sqrt (1 / 2 : ℝ)) hq hz
    have hnonneg : ∀ n : ℕ, 0 ≤ TauCeti.qPochhammer (Real.sqrt (1 / 2 : ℝ)) (1 / 2) n /
        TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) n * (1 / 5 : ℝ) ^ n := fun n ↦
      mul_nonneg (qPochhammer_sqrt_half_div_half_pos_spec n).le (by positivity)
    have hle := hsum.sum_le_tsum (Finset.range 2) fun n _ ↦ hnonneg n
    have hsum2 : (∑ n ∈ Finset.range 2,
        TauCeti.qPochhammer (Real.sqrt (1 / 2 : ℝ)) (1 / 2) n /
          TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) n * (1 / 5 : ℝ) ^ n) =
        1 + 2 * (1 - Real.sqrt (1 / 2 : ℝ)) / 5 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      norm_num [TauCeti.qPochhammer_one]
      ring
    have hsq_lt : Real.sqrt (1 / 2 : ℝ) < 5 / 7 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 7)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  intro h
  have hre_le : (TauCeti.qPochhammerInf
      (4 * (1 / 10 : ℂ) * (((1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ)) (1 / 2) /
      TauCeti.qPochhammerInf (4 * (1 / 10 : ℂ) / 2) (1 / 2)).re ≤ 20 / 19 := by
    rw [← h]
    exact (Complex.re_le_norm _).trans hlhs_norm
  linarith

/-- Non-summability witness for the Euler-Type 2 intermediate `{}_2\phi_1` series: at
`(s, t) = (3, -2)` (`q = 1/2`, `φ = 2`) and `x = 1` (so `φ^(-3/2) √(-t) x = q`), the series has
argument `q^(-1/2)` of norm `√2 > 1`, so its terms do not tend to `0`. -/
theorem erratum11_sec5_2_L885_not_summable :
    let s : ℂ := 3
    let t : ℂ := -2
    let x : ℂ := 1
    let φ := LucasSequence.fibConst s t
    let q := LucasSequence.fibRatio s t
    ¬ Summable (QCalculus.basicHypergeomTerm ![0, 0]
      ![-(φ ^ (-(3 / 2 : ℂ)) * (-t) ^ (1 / 2 : ℂ) * x)] q (q ^ (-(1 / 2 : ℂ)))) := by
  dsimp only
  rw [fibConst_three_neg_two_spec, fibRatio_three_neg_two_spec]
  have hb : (2 : ℂ) ^ (-(3 / 2 : ℂ)) * (-(-2 : ℂ)) ^ (1 / 2 : ℂ) * 1 = 1 / 2 := by
    rw [mul_one, show (-(-2 : ℂ)) = 2 by norm_num,
      ← Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0)]
    norm_num [Complex.cpow_neg, Complex.cpow_one]
  rw [hb]
  intro hs
  have hlim := hs.tendsto_atTop_zero.norm
  rw [norm_zero] at hlim
  have hge : ∀ n : ℕ, (1 : ℝ) ≤
      ‖QCalculus.basicHypergeomTerm ![0, 0] ![-(1 / 2 : ℂ)] (1 / 2) ((1 / 2 : ℂ) ^ (-(1 / 2 : ℂ)))
        n‖ := fun n ↦ by
    rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_two, Fin.prod_univ_one]
    have hexp : ((1 : ℤ) + (1 : ℕ) - (2 : ℕ)) = (0 : ℤ) := rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, TauCeti.qPochhammer_zero_left, mul_one,
      hexp, zpow_zero]
    rw [norm_mul, norm_div, norm_one, norm_pow, half_cpow_neg_half_eq_ofReal_spec,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← QCalculus.qPochhammer_sq_sq,
      show (1 / 2 : ℂ) ^ 2 = ((1 / 4 : ℝ) : ℂ) by norm_num]
    have hcast : TauCeti.qPochhammer ((1 / 4 : ℝ) : ℂ) ((1 / 4 : ℝ) : ℂ) n =
        ((TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 4) n : ℝ) : ℂ) := by
      simpa using (TauCeti.map_qPochhammer Complex.ofRealHom (1 / 4 : ℝ) (1 / 4) n).symm
    rw [hcast, Complex.norm_real]
    have hpos : 0 < TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 4) n :=
      TauCeti.qPochhammer_pos (by norm_num) (by norm_num) (by norm_num) n
    have hle : TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 4) n ≤ 1 := by
      rw [TauCeti.qPochhammer_def]
      refine Finset.prod_le_one₀ (fun k _ ↦ ?_) (fun k _ ↦ ?_)
      · have hp : (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k ≤ 1 / 4 := by
          have h1 : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith
        linarith
      · have hp : 0 ≤ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by positivity
        linarith
    rw [Real.norm_of_nonneg hpos.le, one_div, inv_mul_eq_div]
    have hpow : (1 : ℝ) ≤ (Real.sqrt 2) ^ n := one_le_pow₀ sqrt_two_gt_one_spec.le
    exact (one_le_div hpos).mpr (hle.trans hpow)
  have h1 := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hge
  linarith

/-- Counterexample witness for the first Euler-Type 2 Andrews specialization: at `(s, t) = (3, -2)`,
the left-hand side is strictly negative while the `(-√q; q^2)_∞` right-hand side is strictly
positive. -/
theorem erratum11_sec5_2_L895_counterexample :
    let s : ℂ := 3
    let t : ℂ := -2
    let φ := LucasSequence.fibConst s t
    let q := LucasSequence.fibRatio s t
    (∑' n : ℕ, QAnalogue.qBinom q (2 * n) n *
      ((-1 : ℂ) ^ n * q ^ ((n + 1).choose 2) /
        (TauCeti.qPochhammer (-q) q n * TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q n *
          (1 - (q ^ (1 / 2 : ℂ)) ^ (2 * (n : ℤ) - 1))))) ≠
      ((-t) ^ (1 / 2 : ℂ) / ((1 - q ^ (1 / 2 : ℂ)) * φ ^ (1 / 2 : ℂ))) *
        TauCeti.qPochhammerInf (-q) q *
        TauCeti.qPochhammerInf (-(q ^ (1 / 2 : ℂ))) (q ^ 2) := by
  dsimp only
  rw [fibConst_three_neg_two_spec, fibRatio_three_neg_two_spec]
  have hrhs_gt : (1 : ℝ) <
      (((-(-2 : ℂ)) ^ (1 / 2 : ℂ) /
          ((1 - (1 / 2 : ℂ) ^ (1 / 2 : ℂ)) * (2 : ℂ) ^ (1 / 2 : ℂ))) *
        TauCeti.qPochhammerInf (-(1 / 2 : ℂ)) (1 / 2) *
        TauCeti.qPochhammerInf (-((1 / 2 : ℂ) ^ (1 / 2 : ℂ))) ((1 / 2) ^ 2)).re := by
    rw [show (-(-2 : ℂ)) = 2 by norm_num, two_cpow_half_eq_ofReal_spec,
      half_cpow_half_eq_ofReal_spec]
    have h2ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by linarith [sqrt_two_gt_one_spec])
    have hpre : ((Real.sqrt 2 : ℝ) : ℂ) /
        ((1 - ((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ)) * ((Real.sqrt 2 : ℝ) : ℂ)) =
        ((1 / (1 - Real.sqrt (1 / 2 : ℝ)) : ℝ) : ℂ) := by
      push_cast; field_simp [h2ne]
    rw [hpre, show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by norm_num,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      show -((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ) = ((-Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ) by
        push_cast; rfl,
      show ((1 / 2 : ℝ) : ℂ) ^ 2 = (((1 / 4 : ℝ) : ℝ) : ℂ) by norm_num,
      qPochhammerInf_ofReal_spec (by norm_num : ‖(1 / 2 : ℝ)‖ < 1),
      qPochhammerInf_ofReal_spec (by norm_num : ‖(1 / 4 : ℝ)‖ < 1),
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    have h1 : 1 < 1 / (1 - Real.sqrt (1 / 2 : ℝ)) := by
      rw [one_lt_div (sub_pos.mpr sqrt_half_lt_one_spec)]
      linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)]
    have h2 : 1 ≤ TauCeti.qPochhammerInf (-(1 / 2 : ℝ)) (1 / 2) :=
      one_le_qPochhammerInf_of_nonpos_spec (by norm_num) (by norm_num) (by norm_num)
    have h3 : 1 ≤ TauCeti.qPochhammerInf (-Real.sqrt (1 / 2 : ℝ)) (1 / 4) :=
      one_le_qPochhammerInf_of_nonpos_spec (neg_nonpos.mpr (Real.sqrt_nonneg _))
        (by norm_num) (by norm_num)
    have h12 : 1 < 1 / (1 - Real.sqrt (1 / 2 : ℝ)) *
        TauCeti.qPochhammerInf (-(1 / 2 : ℝ)) (1 / 2) :=
      lt_of_lt_of_le h1 (le_mul_of_one_le_right (by linarith) h2)
    exact lt_of_lt_of_le h12 (le_mul_of_one_le_right (by linarith) h3)
  let f : ℕ → ℂ := fun n ↦ QAnalogue.qBinom (1 / 2 : ℂ) (2 * n) n *
    ((-1 : ℂ) ^ n * (1 / 2 : ℂ) ^ ((n + 1).choose 2) /
      (TauCeti.qPochhammer (-(1 / 2 : ℂ)) (1 / 2) n *
        TauCeti.qPochhammer (-((1 / 2 : ℂ) ^ (1 / 2 : ℂ))) (1 / 2) n *
        (1 - ((1 / 2 : ℂ) ^ (1 / 2 : ℂ)) ^ (2 * (n : ℤ) - 1))))
  have hf_real : ∀ n : ℕ, ∃ r : ℝ, f n = (r : ℂ) ∧
      (n = 0 → r = 1 / (1 - Real.sqrt 2)) ∧
      (n = 1 → r = -1) ∧
      (2 ≤ n → |r| ≤ (1 / 2 : ℝ) ^ n) := fun n ↦ by
    have hsimp : f n =
        ((TauCeti.qPochhammer (Real.sqrt (1 / 2 : ℝ)) (1 / 2) n /
            TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) n : ℝ) : ℂ) *
          ((-1 : ℂ) ^ n * (1 / 2 : ℂ) ^ ((n + 1).choose 2) /
            (1 - ((1 / 2 : ℂ) ^ (1 / 2 : ℂ)) ^ (2 * (n : ℤ) - 1))) := by
      dsimp only [f]
      rw [← qBinom_div_neg_qPochhammer_eq_spec n]
      have hcomm : TauCeti.qPochhammer (-(1 / 2 : ℂ)) (1 / 2) n *
          TauCeti.qPochhammer (-((1 / 2 : ℂ) ^ (1 / 2 : ℂ))) (1 / 2) n =
          TauCeti.qPochhammer (-((1 / 2 : ℂ) ^ (1 / 2 : ℂ))) (1 / 2) n *
          TauCeti.qPochhammer (-(1 / 2 : ℂ)) (1 / 2) n := mul_comm _ _
      rw [hcomm, mul_one_div]
      have hmul : ∀ a b c d : ℂ, a * (b / (c * d)) = (a / c) * (b / d) := fun a b c d ↦ by
        rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv, div_eq_mul_inv]
        ring
      exact hmul _ _ _ _
    rcases n with _ | _ | k
    · refine ⟨1 / (1 - Real.sqrt 2), ?_, fun _ ↦ rfl, fun h ↦ by omega, fun h ↦ by omega⟩
      rw [hsimp]
      simp only [TauCeti.qPochhammer_zero, div_one, Complex.ofReal_one, one_mul, pow_zero,
        Nat.zero_add, Nat.cast_zero, mul_zero, zero_sub, zpow_neg, zpow_one]
      rw [show (1 : ℕ).choose 2 = 0 by decide, pow_zero]
      have hinv : ((1 / 2 : ℂ) ^ (1 / 2 : ℂ))⁻¹ = (1 / 2 : ℂ) ^ (-(1 / 2 : ℂ)) := by
        rw [Complex.cpow_neg]
      rw [hinv, half_cpow_neg_half_eq_ofReal_spec]; push_cast; ring
    · refine ⟨-1, ?_, fun h ↦ by omega, fun _ ↦ rfl, fun h ↦ by omega⟩
      rw [hsimp, TauCeti.qPochhammer_one, TauCeti.qPochhammer_one, pow_one,
        show ((1 : ℕ) : ℤ) = 1 by rfl, show (2 * (1 : ℤ) - 1) = (1 : ℤ) by norm_num, zpow_one,
        show (1 + 1 : ℕ).choose 2 = 1 by decide, pow_one, half_cpow_half_eq_ofReal_spec]
      have hne : 1 - Real.sqrt (1 / 2 : ℝ) ≠ 0 := (sub_pos.mpr sqrt_half_lt_one_spec).ne'
      have hqp : (((1 - Real.sqrt (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ)) : ℝ) : ℂ) *
          (-((1 / 2 : ℝ) : ℂ) / ((1 - Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ)) =
          (((-1 : ℝ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_div, ← Complex.ofReal_mul]
        congr 1; field_simp [hne]; ring
      rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_sub]
      convert hqp using 2
      simp
    · let m := k + 2
      have hm_eq : (2 * (m : ℤ) - 1) = ((2 * m - 1 : ℕ) : ℤ) := by omega
      let r : ℝ := (TauCeti.qPochhammer (Real.sqrt (1 / 2 : ℝ)) (1 / 2) m /
          TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) m) *
        ((-1 : ℝ) ^ m * (1 / 2 : ℝ) ^ ((m + 1).choose 2) /
          (1 - (Real.sqrt (1 / 2 : ℝ)) ^ (2 * m - 1)))
      refine ⟨r, ?_, fun h ↦ by omega, fun h ↦ by omega, fun _ ↦ ?_⟩
      · rw [hsimp, hm_eq, zpow_natCast, half_cpow_half_eq_ofReal_spec]
        dsimp only [r]; push_cast; rfl
      · dsimp only [r]
        have hpos_q := qPochhammer_sqrt_half_div_half_pos_spec m
        have hle_q := qPochhammer_sqrt_half_div_half_le_one_spec m
        have hpow_le : m + 1 ≤ (m + 1).choose 2 := by
          rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by norm_num)]
          have hsub : m + 1 - 1 = m := by omega
          have hm2 : 2 ≤ m := by omega
          rw [hsub]
          exact Nat.mul_le_mul_left (m + 1) hm2
        have hhalf_pow : (1 / 2 : ℝ) ^ ((m + 1).choose 2) ≤ (1 / 2 : ℝ) ^ (m + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hpow_le
        have hden_ge : (1 / 2 : ℝ) ≤ 1 - (Real.sqrt (1 / 2 : ℝ)) ^ (2 * m - 1) := by
          have h1 : (Real.sqrt (1 / 2 : ℝ)) ^ (2 * m - 1) ≤ Real.sqrt (1 / 2 : ℝ) ^ 2 :=
            pow_le_pow_of_le_one (Real.sqrt_nonneg _) sqrt_half_lt_one_spec.le (by omega)
          rw [Real.sq_sqrt (by norm_num)] at h1; linarith
        have hden_pos : 0 < 1 - (Real.sqrt (1 / 2 : ℝ)) ^ (2 * m - 1) := by linarith
        rw [abs_mul, abs_of_pos hpos_q, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
          one_mul, abs_of_nonneg (by positivity), abs_of_pos hden_pos]
        calc (TauCeti.qPochhammer (Real.sqrt (1 / 2 : ℝ)) (1 / 2) m /
              TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) m) *
            ((1 / 2 : ℝ) ^ ((m + 1).choose 2) / (1 - (Real.sqrt (1 / 2 : ℝ)) ^ (2 * m - 1)))
            ≤ 1 * ((1 / 2 : ℝ) ^ (m + 1) / (1 / 2 : ℝ)) := by gcongr
          _ = (1 / 2 : ℝ) ^ m := by rw [one_mul, pow_succ, mul_div_cancel_right₀ _ (by norm_num)]
  have hsum_f : Summable f := by
    have hgeom : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
        (add_left_injective 2)
    have htail : Summable fun k : ℕ ↦ f (k + 2) := by
      refine Summable.of_norm_bounded hgeom fun k ↦ ?_
      obtain ⟨r, hr, _, _, hbd⟩ := hf_real (k + 2)
      rw [hr, Complex.norm_real, Real.norm_eq_abs]
      exact hbd (by omega)
    exact (summable_nat_add_iff 2).mp htail
  have hlhs_neg : (∑' n : ℕ, f n).re < 0 := by
    rw [← hsum_f.sum_add_tsum_nat_add 2, Complex.add_re, Finset.sum_range_succ,
      Finset.sum_range_one]
    obtain ⟨r0, hr0, h0, _, _⟩ := hf_real 0
    obtain ⟨r1, hr1, _, h1, _⟩ := hf_real 1
    have hsum_tail : Summable fun k : ℕ ↦ f (k + 2) := (summable_nat_add_iff 2).mpr hsum_f
    have hgeom : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
        (add_left_injective 2)
    have hbound : ∀ k : ℕ, ‖f (k + 2)‖ ≤ (1 / 2 : ℝ) ^ (k + 2) := fun k ↦ by
      obtain ⟨r, hr, _, _, hbd⟩ := hf_real (k + 2)
      rw [hr, Complex.norm_real, Real.norm_eq_abs]
      exact hbd (by omega)
    have htail_le : (∑' k : ℕ, f (k + 2)).re ≤ 1 / 2 := by
      have h1 := (Complex.re_le_norm _).trans (norm_tsum_le_tsum_norm hsum_tail.norm)
      have h2 := hsum_tail.norm.tsum_le_tsum hbound hgeom
      have h3 : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 2)) = 1 / 2 := by
        have hsp : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2)) =
            fun k : ℕ ↦ (1 / 4 : ℝ) * (1 / 2) ^ k :=
          funext fun k ↦ by rw [pow_add]; norm_num; ring
        rw [hsp, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
      linarith
    rw [hr0, hr1, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re, h0 rfl, h1 rfl]
    have hneg0 : 1 / (1 - Real.sqrt 2) < 0 :=
      div_neg_of_pos_of_neg one_pos (sub_neg.mpr sqrt_two_gt_one_spec)
    linarith
  intro h
  have hre := congrArg Complex.re h
  change (∑' n : ℕ, f n).re = _ at hre
  linarith

/-- Counterexample witness for the second Euler-Type 2 Andrews specialization (`4 x = √(-t) q`
omitting `√φ` and `-x` in the summand): at `(s, t) = (3, -2)` and `x = √2 / 8`, the left-hand
side has real part strictly less than `1` whereas the right-hand side exceeds `1`. -/
theorem erratum11_sec6_2_L898_counterexample :
    let s : ℂ := 3
    let t : ℂ := -2
    let φ := LucasSequence.fibConst s t
    let q := LucasSequence.fibRatio s t
    let x : ℂ := (-t) ^ (1 / 2 : ℂ) * q / 4
    (∑' n : ℕ, QAnalogue.qBinom q (2 * n) n *
      (q ^ (n.choose 2) /
        (TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q n * TauCeti.qPochhammer (-q) q n)) *
      (-x / (-t * φ) ^ (1 / 2 : ℂ)) ^ n) ≠
      TauCeti.qPochhammerInf (-q) q *
        TauCeti.qPochhammerInf (q * q ^ (1 / 2 : ℂ)) (q ^ 2) := by
  dsimp only
  rw [fibConst_three_neg_two_spec, fibRatio_three_neg_two_spec, sqrt_four_cpow_half_spec,
    show (-(-2 : ℂ)) = 2 by norm_num, two_cpow_half_eq_ofReal_spec, half_cpow_half_eq_ofReal_spec]
  let fR : ℕ → ℝ := fun n ↦
    (TauCeti.qPochhammer (Real.sqrt (1 / 2 : ℝ)) (1 / 2) n /
        TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) n) *
      (1 / 2 : ℝ) ^ (n.choose 2) * (-(Real.sqrt 2 / 16)) ^ n
  have hterm : ∀ n : ℕ,
      QAnalogue.qBinom (1 / 2 : ℂ) (2 * n) n *
          ((1 / 2 : ℂ) ^ (n.choose 2) /
            (TauCeti.qPochhammer (-((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ)) (1 / 2) n *
              TauCeti.qPochhammer (-(1 / 2 : ℂ)) (1 / 2) n)) *
          (-(((Real.sqrt 2 : ℝ) : ℂ) * (1 / 2) / 4) / 2) ^ n = (fR n : ℂ) := fun n ↦ by
    have heq := qBinom_div_neg_qPochhammer_eq_spec n
    rw [half_cpow_half_eq_ofReal_spec] at heq
    have hsplit :
        QAnalogue.qBinom (1 / 2 : ℂ) (2 * n) n *
            ((1 / 2 : ℂ) ^ (n.choose 2) /
              (TauCeti.qPochhammer (-((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ)) (1 / 2) n *
                TauCeti.qPochhammer (-(1 / 2 : ℂ)) (1 / 2) n)) =
          (QAnalogue.qBinom (1 / 2 : ℂ) (2 * n) n *
            (1 / (TauCeti.qPochhammer (-((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ)) (1 / 2) n *
              TauCeti.qPochhammer (-(1 / 2 : ℂ)) (1 / 2) n))) * (1 / 2 : ℂ) ^ (n.choose 2) := by
      ring
    rw [hsplit, heq, show -(((Real.sqrt 2 : ℝ) : ℂ) * (1 / 2) / 4) / 2 =
      ((-(Real.sqrt 2 / 16) : ℝ) : ℂ) by push_cast; ring]
    dsimp only [fR]
    push_cast
    rfl
  have hbound_tail : ∀ k : ℕ, |fR (k + 2)| ≤ (1 / 8 : ℝ) ^ (k + 2) := fun k ↦ by
    dsimp only [fR]
    have hq_pos := qPochhammer_sqrt_half_div_half_pos_spec (k + 2)
    have hq_le := qPochhammer_sqrt_half_div_half_le_one_spec (k + 2)
    have hhalf_le : (1 / 2 : ℝ) ^ ((k + 2).choose 2) ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    have hsqrt_le : Real.sqrt 2 / 16 ≤ 1 / 8 := by
      have hsq2 : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      linarith
    rw [abs_mul, abs_mul, abs_of_pos hq_pos, abs_of_nonneg (by positivity), abs_pow, abs_neg,
      abs_of_nonneg (by positivity)]
    calc (TauCeti.qPochhammer (Real.sqrt (1 / 2 : ℝ)) (1 / 2) (k + 2) /
            TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) (k + 2)) *
          (1 / 2 : ℝ) ^ ((k + 2).choose 2) * (Real.sqrt 2 / 16) ^ (k + 2)
        ≤ 1 * 1 * (1 / 8 : ℝ) ^ (k + 2) := by gcongr
      _ = (1 / 8 : ℝ) ^ (k + 2) := by ring
  have hgeom : Summable fun k : ℕ ↦ (1 / 8 : ℝ) ^ (k + 2) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (add_left_injective 2)
  have htail_sum : Summable fun k : ℕ ↦ fR (k + 2) :=
    Summable.of_norm_bounded hgeom fun k ↦ by simpa [Real.norm_eq_abs] using hbound_tail k
  have hfR_sum : Summable fR := (summable_nat_add_iff 2).mp htail_sum
  have hlhs_re :
      (∑' n : ℕ, QAnalogue.qBinom (1 / 2 : ℂ) (2 * n) n *
        ((1 / 2 : ℂ) ^ (n.choose 2) /
          (TauCeti.qPochhammer (-((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ)) (1 / 2) n *
            TauCeti.qPochhammer (-(1 / 2 : ℂ)) (1 / 2) n)) *
        (-(((Real.sqrt 2 : ℝ) : ℂ) * (1 / 2) / 4) / 2) ^ n).re < 1 := by
    have hts : (∑' n : ℕ, (fR n : ℂ)) = ((∑' n : ℕ, fR n : ℝ) : ℂ) := by
      simpa using (hfR_sum.hasSum.map Complex.ofRealHom Complex.continuous_ofReal).tsum_eq
    rw [tsum_congr hterm, hts, Complex.ofReal_re, ← hfR_sum.sum_add_tsum_nat_add 2,
      Finset.sum_range_succ, Finset.sum_range_one]
    have hf0 : fR 0 = 1 := by simp [fR]
    have hf1 : fR 1 = -(Real.sqrt 2 - 1) / 8 := by
      dsimp only [fR]
      rw [TauCeti.qPochhammer_one, TauCeti.qPochhammer_one, show (1 : ℕ).choose 2 = 0 by decide,
        pow_zero, pow_one, mul_one]
      have hsq_half : Real.sqrt (1 / 2 : ℝ) * Real.sqrt 2 = 1 := by
        rw [← Real.sqrt_mul (by norm_num)]; norm_num
      calc (1 - Real.sqrt (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ)) * -(Real.sqrt 2 / 16)
          = -(Real.sqrt 2 - Real.sqrt (1 / 2 : ℝ) * Real.sqrt 2) / 8 := by ring
        _ = -(Real.sqrt 2 - 1) / 8 := by rw [hsq_half]
    have hsqrt_gt : (7 / 5 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hf1_lt : fR 1 < -(1 / 20 : ℝ) := by rw [hf1]; linarith
    have htail_le : (∑' k : ℕ, fR (k + 2)) ≤ 1 / 56 := by
      have h1 : (∑' k : ℕ, fR (k + 2)) ≤ ∑' k : ℕ, |fR (k + 2)| :=
        htail_sum.tsum_le_tsum (fun k ↦ le_abs_self _) htail_sum.abs
      have h2 : (∑' k : ℕ, |fR (k + 2)|) ≤ ∑' k : ℕ, (1 / 8 : ℝ) ^ (k + 2) :=
        htail_sum.abs.tsum_le_tsum hbound_tail hgeom
      have h3 : (∑' k : ℕ, (1 / 8 : ℝ) ^ (k + 2)) = 1 / 56 := by
        have hsp : (fun k : ℕ ↦ (1 / 8 : ℝ) ^ (k + 2)) =
            fun k : ℕ ↦ (1 / 64 : ℝ) * (1 / 8) ^ k :=
          funext fun k ↦ by rw [pow_add]; norm_num; ring
        rw [hsp, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
      linarith
    linarith
  have hrhs_re : (1 : ℝ) <
      (TauCeti.qPochhammerInf (-(1 / 2 : ℂ)) (1 / 2) *
        TauCeti.qPochhammerInf ((1 / 2 : ℂ) * ((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ))
          ((1 / 2 : ℂ) ^ 2)).re := by
    have hq1 : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
    have hq2 : ‖(1 / 4 : ℝ)‖ < 1 := by norm_num
    rw [show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by norm_num,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      show ((1 / 2 : ℝ) : ℂ) * ((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ) =
        (((1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      show ((1 / 2 : ℝ) : ℂ) ^ 2 = ((1 / 4 : ℝ) : ℂ) by norm_num,
      qPochhammerInf_ofReal_spec hq1, qPochhammerInf_ofReal_spec hq2,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    have hleft : (135 / 64 : ℝ) ≤ TauCeti.qPochhammerInf (-(1 / 2 : ℝ)) (1 / 2) := by
      have ht : Filter.Tendsto (fun n : ℕ ↦ TauCeti.qPochhammer (-(1 / 2 : ℝ)) (1 / 2) (n + 3))
          Filter.atTop (nhds (TauCeti.qPochhammerInf (-(1 / 2 : ℝ)) (1 / 2))) :=
        (TauCeti.tendsto_qPochhammer hq1 (-(1 / 2 : ℝ))).comp (Filter.tendsto_add_atTop_nat 3)
      refine ge_of_tendsto ht (Filter.Eventually.of_forall fun n ↦ ?_)
      rw [TauCeti.qPochhammer_succ_left, TauCeti.qPochhammer_succ_left,
        TauCeti.qPochhammer_succ_left]
      have htail : (1 : ℝ) ≤ TauCeti.qPochhammer (-(1 / 2 : ℝ) * (1 / 2) * (1 / 2) * (1 / 2))
          (1 / 2) n := by
        rw [TauCeti.qPochhammer_def]
        refine Finset.one_le_prod₀ fun k _ ↦ ?_
        have hp : 0 ≤ (1 / 16 : ℝ) * (1 / 2) ^ k := by positivity
        linarith
      nlinarith
    have hright : (1 / 2 : ℝ) ≤ TauCeti.qPochhammerInf ((1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ))
        (1 / 4) := by
      have hsq_lt : Real.sqrt (1 / 2 : ℝ) < 3 / 4 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      have hx0 : ∀ k : ℕ, 0 ≤ ((1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ)) * (1 / 4 : ℝ) ^ k := fun k ↦
        by positivity
      have hx1 : ∀ k : ℕ, ((1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ)) * (1 / 4 : ℝ) ^ k ≤ 1 := fun k ↦ by
        have hp : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith [Real.sqrt_nonneg (1 / 2 : ℝ)]
      refine ge_of_tendsto (TauCeti.tendsto_qPochhammer hq2 _)
        (Filter.Eventually.of_forall fun n ↦ ?_)
      rw [TauCeti.qPochhammer_def]
      have hbern := one_sub_sum_le_prod_spec hx0 hx1 n
      have hsum_le : ∑ k ∈ Finset.range n,
          ((1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ)) * (1 / 4 : ℝ) ^ k ≤ 1 / 2 := by
        have h1 : ∑ k ∈ Finset.range n, ((1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ)) * (1 / 4 : ℝ) ^ k ≤
            ∑ k ∈ Finset.range n, (3 / 8 : ℝ) * (1 / 4 : ℝ) ^ k := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          gcongr
          linarith
        have hgeom4 : Summable fun k : ℕ ↦ (3 / 8 : ℝ) * (1 / 4 : ℝ) ^ k :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (3 / 8)
        have h2 := hgeom4.sum_le_tsum (Finset.range n) fun k _ ↦ by positivity
        have h3 : (∑' k : ℕ, (3 / 8 : ℝ) * (1 / 4 : ℝ) ^ k) = 1 / 2 := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num
        linarith
      linarith
    nlinarith
  intro h
  have hre := congrArg Complex.re h
  linarith

/-- Counterexample witness for Euler-Type 1 identity 8 starting at `n = 1`: at
`(s, t, x) = (3, -2, 0)`, the left-hand side collapses to `0`, whereas the right-hand side without
the `x` factor evaluates to `1 / (1 - q) = 2`. -/
theorem erratum11_sec5_1_L869_counterexample :
    (∑' m : ℕ,
      let n := m + 1
      QAnalogue.qBinom (LucasSequence.fibRatio (3 : ℂ) (-2)) (2 * n) n *
        (1 / (TauCeti.qPochhammer (-(LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 2 : ℂ)))
            (LucasSequence.fibRatio (3 : ℂ) (-2)) n *
          TauCeti.qPochhammer (-LucasSequence.fibRatio (3 : ℂ) (-2))
            (LucasSequence.fibRatio (3 : ℂ) (-2)) n *
          (1 - LucasSequence.fibRatio (3 : ℂ) (-2) ^ (2 * n + 1)))) *
        (4 * (0 : ℂ) ^ 2 / (-(-2 : ℂ) * LucasSequence.fibConst 3 (-2)) ^ (1 / 2 : ℂ)) ^ n) ≠
      (1 / (1 - LucasSequence.fibRatio (3 : ℂ) (-2))) *
        QCalculus.phi32 (LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 2 : ℂ))
          (LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 2 : ℂ))
          (-(LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 2 : ℂ)))
          (LucasSequence.fibRatio (3 : ℂ) (-2) *
            LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 2 : ℂ))
          (-(LucasSequence.fibRatio (3 : ℂ) (-2) *
            LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 2 : ℂ)))
          (LucasSequence.fibRatio (3 : ℂ) (-2))
          (-4 * (0 : ℂ) ^ 2 / (-2 * LucasSequence.fibConst 3 (-2) ^ (1 / 2 : ℂ))) := by
  rw [fibRatio_three_neg_two_spec, QCalculus.phi32_def,
    show (-4 * (0 : ℂ) ^ 2 / (-2 * LucasSequence.fibConst 3 (-2) ^ (1 / 2 : ℂ))) = 0 by simp,
    show (4 * (0 : ℂ) ^ 2 / (-(-2 : ℂ) * LucasSequence.fibConst 3 (-2)) ^ (1 / 2 : ℂ)) = 0 by simp]
  exact sec6_tsum_zero_ne_two_mul_basicHypergeom_zero _ _ _

/-- Counterexample witness for Euler-Type 2 identity 8 starting at `n = 1`: at
`(s, t, x) = (3, -2, 0)`, the left-hand side vanishes while the right-hand side without the `x`
factor evaluates to `1 / (1 - q) = 2`. -/
theorem erratum11_sec5_2_L967_counterexample :
    (∑' m : ℕ,
      let n := m + 1
      QAnalogue.qBinom (LucasSequence.fibRatio (3 : ℂ) (-2)) (2 * n) n *
        (LucasSequence.fibRatio (3 : ℂ) (-2) ^ (n.choose 2) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio (3 : ℂ) (-2)) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio (3 : ℂ) (-2))
              (LucasSequence.fibRatio (3 : ℂ) (-2)) n *
            (1 - LucasSequence.fibRatio (3 : ℂ) (-2) ^ (2 * n + 1)))) *
        (4 * (0 : ℂ) ^ 2 / (-(-2 : ℂ) * LucasSequence.fibConst 3 (-2)) ^ (1 / 2 : ℂ)) ^ n) ≠
      (1 / (1 - LucasSequence.fibRatio (3 : ℂ) (-2))) * QCalculus.basicHypergeom
        ![LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 2 : ℂ),
          LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 2 : ℂ),
          -(LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 2 : ℂ))]
        ![LucasSequence.fibRatio (3 : ℂ) (-2) *
            LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 2 : ℂ),
          -(LucasSequence.fibRatio (3 : ℂ) (-2) *
            LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 2 : ℂ)), 0]
        (LucasSequence.fibRatio (3 : ℂ) (-2))
        (-4 * (0 : ℂ) ^ 2 / (-2 * LucasSequence.fibConst 3 (-2) ^ (1 / 2 : ℂ))) := by
  rw [fibRatio_three_neg_two_spec,
    show (-4 * (0 : ℂ) ^ 2 / (-2 * LucasSequence.fibConst 3 (-2) ^ (1 / 2 : ℂ))) = 0 by simp,
    show (4 * (0 : ℂ) ^ 2 / (-(-2 : ℂ) * LucasSequence.fibConst 3 (-2)) ^ (1 / 2 : ℂ)) = 0 by simp]
  exact sec6_tsum_zero_ne_two_mul_basicHypergeom_zero _ _ _

/-- Counterexample witness for Rogers--Ramanujan-Type identity 8 starting at `n = 1`: at
`(s, t, x) = (3, -2, 0)`, the left-hand side vanishes while the right-hand side without the `x`
factor evaluates to `1 / (1 - q) = 2`. -/
theorem erratum11_sec5_3_L1066_counterexample :
    (∑' m : ℕ,
      let n := m + 1
      QAnalogue.qBinom (LucasSequence.fibRatio (3 : ℂ) (-2)) (2 * n) n *
        (LucasSequence.fibRatio (3 : ℂ) (-2) ^ (n ^ 2 + n + 1) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio (3 : ℂ) (-2)) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio (3 : ℂ) (-2))
              (LucasSequence.fibRatio (3 : ℂ) (-2)) n *
            (1 - LucasSequence.fibRatio (3 : ℂ) (-2) ^ (2 * n + 1)))) *
        (4 * (0 : ℂ) ^ 2 / (-(-2 : ℂ) * LucasSequence.fibConst 3 (-2)) ^ (1 / 2 : ℂ)) ^ n) ≠
      (1 / (1 - LucasSequence.fibRatio (3 : ℂ) (-2))) * QCalculus.basicHypergeom
        ![LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 2 : ℂ),
          LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 2 : ℂ),
          -(LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 2 : ℂ))]
        ![LucasSequence.fibRatio (3 : ℂ) (-2) *
            LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 2 : ℂ),
          -(LucasSequence.fibRatio (3 : ℂ) (-2) *
            LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 2 : ℂ)), 0, 0]
        (LucasSequence.fibRatio (3 : ℂ) (-2))
        (-4 * LucasSequence.fibRatio (3 : ℂ) (-2) ^ 2 * (0 : ℂ) ^ 2 /
          (-2 * LucasSequence.fibConst 3 (-2) ^ (1 / 2 : ℂ))) := by
  rw [fibRatio_three_neg_two_spec,
    show (-4 * (1 / 2 : ℂ) ^ 2 * (0 : ℂ) ^ 2 /
      (-2 * LucasSequence.fibConst 3 (-2) ^ (1 / 2 : ℂ))) = 0 by simp,
    show (4 * (0 : ℂ) ^ 2 / (-(-2 : ℂ) * LucasSequence.fibConst 3 (-2)) ^ (1 / 2 : ℂ)) = 0 by simp]
  exact sec6_tsum_zero_ne_two_mul_basicHypergeom_zero _ _ _

/-- Counterexample witness for Exton-Type identity 2 omitting the sign flip in `{}_2\phi_2`: at
`(s, t, x) = (3, -2, 1/20)`, the left-hand side has real part at least `1` while the unnegated
right-hand side has real part strictly less than `1`. -/
theorem erratum11_sec6_4_L1089_counterexample :
    let s : ℂ := 3
    let t : ℂ := -2
    let x : ℂ := 1 / 20
    let φ := LucasSequence.fibConst s t
    let q := LucasSequence.fibRatio s t
    (∑' n : ℕ, QAnalogue.qBinom q (2 * n) n *
      ((q ^ (1 / 2 : ℂ)) ^ (n.choose 2) /
        (TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q n * TauCeti.qPochhammer (-q) q n) *
        (4 * x / (-t * φ) ^ (1 / 2 : ℂ)) ^ n)) ≠
      QCalculus.basicHypergeom
        ![q ^ (1 / 4 : ℂ), -(q ^ (1 / 4 : ℂ))] ![-(q ^ (1 / 2 : ℂ)), 0]
        (q ^ (1 / 2 : ℂ)) (4 * x / (-t * φ) ^ (1 / 2 : ℂ)) := by
  dsimp only
  rw [fibConst_three_neg_two_spec, fibRatio_three_neg_two_spec, sqrt_four_cpow_half_spec,
    show 4 * (1 / 20 : ℂ) / 2 = (1 / 10 : ℂ) by norm_num]
  set sqqR : ℝ := Real.sqrt (1 / 2 : ℝ)
  set q4R : ℝ := Real.sqrt sqqR
  have hsqq_pos : 0 < sqqR := Real.sqrt_pos.mpr (by norm_num)
  have hsqq_lt : sqqR < 3 / 4 := by
    dsimp only [sqqR]
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hq4_nonneg : 0 ≤ q4R := Real.sqrt_nonneg _
  have hq4_sq : q4R ^ 2 = sqqR := Real.sq_sqrt hsqq_pos.le
  have hq4_lt : q4R < 1 := by
    dsimp only [q4R]
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hq4_cpow : ((1 / 2 : ℂ) ^ (1 / 4 : ℂ)) = (q4R : ℂ) := by
    have h14 : (1 / 4 : ℂ) = (((1 / 2 : ℝ) * (1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; norm_num
    rw [h14, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 1 / 2) ((1 / 2 : ℝ) * (1 / 2 : ℝ)),
      mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), ← Real.sqrt_eq_rpow,
      ← Real.sqrt_eq_rpow]
  have hsqq_cpow : ((1 / 2 : ℂ) ^ (1 / 2 : ℂ)) = (sqqR : ℂ) := half_cpow_half_eq_ofReal_spec
  let lR : ℕ → ℝ := fun n ↦
    (TauCeti.qPochhammer sqqR (1 / 2) n / TauCeti.qPochhammer (1 / 2) (1 / 2) n) *
      sqqR ^ (n.choose 2) * (1 / 10 : ℝ) ^ n
  have hl_eq : ∀ n : ℕ,
      QAnalogue.qBinom (1 / 2 : ℂ) (2 * n) n *
          (((1 / 2 : ℂ) ^ (1 / 2 : ℂ)) ^ (n.choose 2) /
            (TauCeti.qPochhammer (-((1 / 2 : ℂ) ^ (1 / 2 : ℂ))) (1 / 2) n *
              TauCeti.qPochhammer (-(1 / 2 : ℂ)) (1 / 2) n) *
            (1 / 10 : ℂ) ^ n) = (lR n : ℂ) := fun n ↦ by
    have hsplit :
        QAnalogue.qBinom (1 / 2 : ℂ) (2 * n) n *
            (((1 / 2 : ℂ) ^ (1 / 2 : ℂ)) ^ (n.choose 2) /
              (TauCeti.qPochhammer (-((1 / 2 : ℂ) ^ (1 / 2 : ℂ))) (1 / 2) n *
                TauCeti.qPochhammer (-(1 / 2 : ℂ)) (1 / 2) n) *
              (1 / 10 : ℂ) ^ n) =
          (QAnalogue.qBinom (1 / 2 : ℂ) (2 * n) n *
            (1 / (TauCeti.qPochhammer (-((1 / 2 : ℂ) ^ (1 / 2 : ℂ))) (1 / 2) n *
              TauCeti.qPochhammer (-(1 / 2 : ℂ)) (1 / 2) n))) *
            ((1 / 2 : ℂ) ^ (1 / 2 : ℂ)) ^ (n.choose 2) * (1 / 10 : ℂ) ^ n := by ring
    rw [hsplit, qBinom_div_neg_qPochhammer_eq_spec n, hsqq_cpow]
    dsimp only [lR]; push_cast; rfl
  have hl_nonneg : ∀ n : ℕ, 0 ≤ lR n := fun n ↦ by
    dsimp only [lR]
    exact mul_nonneg (mul_nonneg (qPochhammer_sqrt_half_div_half_pos_spec n).le (by positivity))
      (by positivity)
  have hl_bound : ∀ n : ℕ, lR n ≤ (1 / 10 : ℝ) ^ n := fun n ↦ by
    dsimp only [lR]
    have hq_le := qPochhammer_sqrt_half_div_half_le_one_spec n
    have hpow : sqqR ^ (n.choose 2) ≤ 1 := pow_le_one₀ hsqq_pos.le (by linarith)
    calc (TauCeti.qPochhammer sqqR (1 / 2) n / TauCeti.qPochhammer (1 / 2) (1 / 2) n) *
          sqqR ^ (n.choose 2) * (1 / 10 : ℝ) ^ n
        ≤ 1 * 1 * (1 / 10 : ℝ) ^ n := by gcongr
      _ = (1 / 10 : ℝ) ^ n := by ring
  have hl_sum : Summable lR :=
    Summable.of_nonneg_of_le hl_nonneg hl_bound
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hlhs_re : (1 : ℝ) ≤
      (∑' n : ℕ, QAnalogue.qBinom (1 / 2 : ℂ) (2 * n) n *
        (((1 / 2 : ℂ) ^ (1 / 2 : ℂ)) ^ (n.choose 2) /
          (TauCeti.qPochhammer (-((1 / 2 : ℂ) ^ (1 / 2 : ℂ))) (1 / 2) n *
            TauCeti.qPochhammer (-(1 / 2 : ℂ)) (1 / 2) n) *
          (1 / 10 : ℂ) ^ n)).re := by
    have hts : (∑' n : ℕ, (lR n : ℂ)) = ((∑' n : ℕ, lR n : ℝ) : ℂ) := by
      simpa using (hl_sum.hasSum.map Complex.ofRealHom Complex.continuous_ofReal).tsum_eq
    rw [tsum_congr hl_eq, hts, Complex.ofReal_re]
    have h0 : lR 0 = 1 := by simp [lR]
    simpa [h0] using hl_sum.le_tsum 0 (fun n _ ↦ hl_nonneg n)
  let rR : ℕ → ℝ := fun k ↦
    QCalculus.basicHypergeomTerm ![q4R, -q4R] ![-sqqR, 0] sqqR (1 / 10) k
  have hr_eq : ∀ k : ℕ,
      QCalculus.basicHypergeomTerm ![(1 / 2 : ℂ) ^ (1 / 4 : ℂ), -((1 / 2 : ℂ) ^ (1 / 4 : ℂ))]
        ![-((1 / 2 : ℂ) ^ (1 / 2 : ℂ)), 0] ((1 / 2 : ℂ) ^ (1 / 2 : ℂ)) (1 / 10) k =
        (rR k : ℂ) := fun k ↦ by
    dsimp only [rR]
    rw [hq4_cpow, hsqq_cpow, QCalculus.basicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
      Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, show ((1 : ℤ) + (2 : ℕ) - (2 : ℕ)) = 1
      from rfl, zpow_one]
    have hm1 : TauCeti.qPochhammer (q4R : ℂ) (sqqR : ℂ) k =
        ((TauCeti.qPochhammer q4R sqqR k : ℝ) : ℂ) := by
      simpa using (TauCeti.map_qPochhammer Complex.ofRealHom q4R sqqR k).symm
    have hm2 : TauCeti.qPochhammer (-(q4R : ℂ)) (sqqR : ℂ) k =
        ((TauCeti.qPochhammer (-q4R) sqqR k : ℝ) : ℂ) := by
      simpa using (TauCeti.map_qPochhammer Complex.ofRealHom (-q4R) sqqR k).symm
    have hm3 : TauCeti.qPochhammer (sqqR : ℂ) (sqqR : ℂ) k =
        ((TauCeti.qPochhammer sqqR sqqR k : ℝ) : ℂ) := by
      simpa using (TauCeti.map_qPochhammer Complex.ofRealHom sqqR sqqR k).symm
    have hm4 : TauCeti.qPochhammer (-(sqqR : ℂ)) (sqqR : ℂ) k =
        ((TauCeti.qPochhammer (-sqqR) sqqR k : ℝ) : ℂ) := by
      simpa using (TauCeti.map_qPochhammer Complex.ofRealHom (-sqqR) sqqR k).symm
    have hm5 : TauCeti.qPochhammer (0 : ℂ) (sqqR : ℂ) k =
        ((TauCeti.qPochhammer (0 : ℝ) sqqR k : ℝ) : ℂ) := by simp
    rw [hm1, hm2, hm3, hm4, hm5]
    push_cast; rfl
  have hr_tail_bound : ∀ m : ℕ, |rR (m + 2)| ≤ 3 * (1 / 10 : ℝ) ^ (m + 2) := fun m ↦ by
    dsimp only [rR]
    rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, TauCeti.qPochhammer_zero_left, mul_one,
      show ((1 : ℤ) + (2 : ℕ) - (2 : ℕ)) = 1 from rfl, zpow_one]
    have hnum_eq : TauCeti.qPochhammer q4R sqqR (m + 2) * TauCeti.qPochhammer (-q4R) sqqR (m + 2) =
        ∏ j ∈ Finset.range (m + 2), (1 - (q4R * sqqR ^ j) ^ 2) := by
      rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      ring
    have hnum_nonneg : 0 ≤ TauCeti.qPochhammer q4R sqqR (m + 2) *
        TauCeti.qPochhammer (-q4R) sqqR (m + 2) := by
      rw [hnum_eq]
      refine Finset.prod_nonneg fun j _ ↦ ?_
      have h1 : q4R * sqqR ^ j ≤ 1 :=
        (mul_le_of_le_one_right hq4_nonneg (pow_le_one₀ hsqq_pos.le (by linarith))).trans hq4_lt.le
      nlinarith [mul_nonneg hq4_nonneg (pow_nonneg hsqq_pos.le j)]
    have hnum_le : TauCeti.qPochhammer q4R sqqR (m + 2) *
        TauCeti.qPochhammer (-q4R) sqqR (m + 2) ≤ 1 := by
      rw [hnum_eq]
      refine Finset.prod_le_one₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
      · have h1 : q4R * sqqR ^ j ≤ 1 :=
          (mul_le_of_le_one_right hq4_nonneg (pow_le_one₀ hsqq_pos.le (by linarith))).trans
            hq4_lt.le
        nlinarith [mul_nonneg hq4_nonneg (pow_nonneg hsqq_pos.le j)]
      · nlinarith [mul_nonneg hq4_nonneg (pow_nonneg hsqq_pos.le j)]
    have hden_eq : TauCeti.qPochhammer sqqR sqqR (m + 2) *
        TauCeti.qPochhammer (-sqqR) sqqR (m + 2) =
        TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) (m + 2) := by
      rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, TauCeti.qPochhammer_def,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hsq2 : sqqR ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
      calc (1 - sqqR * sqqR ^ j) * (1 - (-sqqR) * sqqR ^ j)
          = 1 - sqqR ^ 2 * (sqqR ^ 2) ^ j := by rw [← pow_mul]; ring
        _ = 1 - (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j := by rw [hsq2]
    have hden_ge : (1 / 4 : ℝ) ≤ TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) (m + 2) := by
      rw [TauCeti.qPochhammer_succ_left, TauCeti.qPochhammer_succ_left]
      have hx0 : ∀ j : ℕ, 0 ≤ (1 / 2 : ℝ) * (1 / 2) * (1 / 2) * (1 / 2 : ℝ) ^ j := fun j ↦
        by positivity
      have hx1 : ∀ j : ℕ, (1 / 2 : ℝ) * (1 / 2) * (1 / 2) * (1 / 2 : ℝ) ^ j ≤ 1 := fun j ↦ by
        have hp : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have hbern := one_sub_sum_le_prod_spec hx0 hx1 m
      have hsum_le : ∑ j ∈ Finset.range m,
          (1 / 2 : ℝ) * (1 / 2) * (1 / 2) * (1 / 2 : ℝ) ^ j ≤ 1 / 4 := by
        have hgeom2 : Summable fun j : ℕ ↦ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ j :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 8)
        have h1 : ∑ j ∈ Finset.range m, (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ j ≤
            ∑' j : ℕ, (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ j :=
          hgeom2.sum_le_tsum (Finset.range m) fun j _ ↦ by positivity
        have h2 : (∑' j : ℕ, (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ j) = 1 / 4 := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num
        have hsp : ∑ j ∈ Finset.range m, (1 / 2 : ℝ) * (1 / 2) * (1 / 2) * (1 / 2 : ℝ) ^ j =
            ∑ j ∈ Finset.range m, (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ j := by
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        linarith
      rw [TauCeti.qPochhammer_def]
      nlinarith
    have hpow_ch : sqqR ^ ((m + 2).choose 2) ≤ 3 / 4 := by
      have h1 : 1 ≤ (m + 2).choose 2 := by
        rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by norm_num)]
        have hsub : m + 2 - 1 = m + 1 := by omega
        rw [hsub]
        nlinarith
      have h2 : sqqR ^ ((m + 2).choose 2) ≤ sqqR ^ 1 :=
        pow_le_pow_of_le_one hsqq_pos.le (by linarith) h1
      rw [pow_one] at h2
      linarith
    rw [hden_eq, abs_mul, abs_mul, abs_div, abs_of_nonneg hnum_nonneg,
      abs_of_pos (qPochhammer_half_pos_spec (m + 2)), abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    calc (TauCeti.qPochhammer q4R sqqR (m + 2) * TauCeti.qPochhammer (-q4R) sqqR (m + 2) /
            TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) (m + 2)) *
          sqqR ^ ((m + 2).choose 2) * (1 / 10 : ℝ) ^ (m + 2)
        ≤ (1 / (1 / 4 : ℝ)) * (3 / 4 : ℝ) * (1 / 10 : ℝ) ^ (m + 2) := by gcongr
      _ = 3 * (1 / 10 : ℝ) ^ (m + 2) := by ring
  have hgeom10 : Summable fun m : ℕ ↦ 3 * (1 / 10 : ℝ) ^ (m + 2) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (add_left_injective 2)).mul_left 3
  have hr_tail_sum : Summable fun m : ℕ ↦ rR (m + 2) :=
    Summable.of_norm_bounded hgeom10 fun m ↦ by simpa [Real.norm_eq_abs] using hr_tail_bound m
  have hr_sum : Summable rR := (summable_nat_add_iff 2).mp hr_tail_sum
  have hrhs_re :
      (QCalculus.basicHypergeom
          ![(1 / 2 : ℂ) ^ (1 / 4 : ℂ), -((1 / 2 : ℂ) ^ (1 / 4 : ℂ))]
          ![-((1 / 2 : ℂ) ^ (1 / 2 : ℂ)), 0] ((1 / 2 : ℂ) ^ (1 / 2 : ℂ)) (1 / 10)).re < 1 := by
    have hts : (∑' k : ℕ, (rR k : ℂ)) = ((∑' k : ℕ, rR k : ℝ) : ℂ) := by
      simpa using (hr_sum.hasSum.map Complex.ofRealHom Complex.continuous_ofReal).tsum_eq
    rw [QCalculus.basicHypergeom_def, tsum_congr hr_eq, hts, Complex.ofReal_re,
      ← hr_sum.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
    have hr0 : rR 0 = 1 := by simp [rR]
    have hr1 : rR 1 < -(2 / 35 : ℝ) := by
      dsimp only [rR]
      rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_two, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, TauCeti.qPochhammer_one, sub_zero,
        pow_one, mul_one, show ((1 : ℤ) + (2 : ℕ) - (2 : ℕ)) = 1 from rfl, zpow_one,
        show (1 : ℕ).choose 2 = 0 by decide, pow_zero]
      have hnum : (1 - q4R) * (1 - -q4R) = 1 - sqqR := by rw [← hq4_sq]; ring
      have hden : (1 - sqqR) * (1 - -sqqR) = (1 - sqqR) * (1 + sqqR) := by ring
      have h1sqq : 1 - sqqR ≠ 0 := by linarith
      rw [hnum, hden]
      have hval : (1 - sqqR) / ((1 - sqqR) * (1 + sqqR)) * (-1 : ℝ) * (1 / 10 : ℝ) =
          -(1 / (10 * (1 + sqqR))) := by
        field_simp [h1sqq]
      rw [hval]
      have hdiv : (2 / 35 : ℝ) < 1 / (10 * (1 + sqqR)) := by
        rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
        linarith
      linarith
    have htail_le : (∑' m : ℕ, rR (m + 2)) ≤ 1 / 30 := by
      have h1 : (∑' m : ℕ, rR (m + 2)) ≤ ∑' m : ℕ, |rR (m + 2)| :=
        hr_tail_sum.tsum_le_tsum (fun m ↦ le_abs_self _) hr_tail_sum.abs
      have h2 : (∑' m : ℕ, |rR (m + 2)|) ≤ ∑' m : ℕ, 3 * (1 / 10 : ℝ) ^ (m + 2) :=
        hr_tail_sum.abs.tsum_le_tsum hr_tail_bound hgeom10
      have h3 : (∑' m : ℕ, 3 * (1 / 10 : ℝ) ^ (m + 2)) = 1 / 30 := by
        have hsp : (fun m : ℕ ↦ 3 * (1 / 10 : ℝ) ^ (m + 2)) =
            fun m : ℕ ↦ (3 / 100 : ℝ) * (1 / 10) ^ m :=
          funext fun m ↦ by rw [pow_add]; norm_num; ring
        rw [hsp, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
      linarith
    linarith
  intro h
  have hre := congrArg Complex.re h
  linarith

/-- Divergence witness for `(s, t)`-Catalan identity 3 outside `‖φ^2‖ < 1`: at classical Fibonacci
parameters `(s, t, x) = (1, 1, 1)`, both the `LucasSequence.stCatalan` series and the right-hand
deformed basic hypergeometric series have terms of norm at least `1` for `n ≥ 5`, so neither is
summable. -/
theorem erratum11_sec6_5_L1187_not_summable :
    let s : ℂ := 1
    let t : ℂ := 1
    let x : ℂ := 1
    let φ := LucasSequence.fibConst s t
    let q := LucasSequence.fibRatio s t
    (¬ Summable fun n : ℕ ↦
      LucasSequence.stCatalan s t n /
        (TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q n * TauCeti.qPochhammer (-q) q n) *
        (4 * x / (-t * φ) ^ (1 / 2 : ℂ)) ^ n) ∧
    (¬ Summable (QCalculus.deformedBasicHypergeomTerm ![q ^ (1 / 2 : ℂ), q] ![q ^ 2] q
      (φ ^ 2) (4 * x / (-t * φ) ^ (1 / 2 : ℂ)))) := by
  dsimp only
  set φ : ℂ := LucasSequence.fibConst (1 : ℂ) 1
  set φ' : ℂ := LucasSequence.fibConstConj (1 : ℂ) 1
  set q : ℂ := LucasSequence.fibRatio (1 : ℂ) 1
  have hdisc : (0 : ℝ) < (1 : ℝ) ^ 2 + 4 * 1 := by norm_num
  have hq_norm : ‖q‖ < 1 := LucasSequence.norm_fibRatio_lt_one_of_real (by norm_num) hdisc
  have hφ_re : φ = (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) := by
    have h := LucasSequence.fibConst_real_eq (s := (1 : ℝ)) (t := (1 : ℝ)) hdisc.le
    norm_num at h
    dsimp only [φ]
    push_cast
    exact h
  have hφ'_re : φ' = (((1 - Real.sqrt 5) / 2 : ℝ) : ℂ) := by
    have h := LucasSequence.fibConstConj_real_eq (s := (1 : ℝ)) (t := (1 : ℝ)) hdisc.le
    norm_num at h
    dsimp only [φ']
    push_cast
    exact h
  have hq_re : q = (((1 - Real.sqrt 5) / (1 + Real.sqrt 5) : ℝ) : ℂ) := by
    dsimp only [q]
    rw [LucasSequence.fibRatio_def]
    change φ' / φ = _
    rw [hφ_re, hφ'_re]
    push_cast; field_simp
  have hsq5_gt : (2 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsq5_lt : Real.sqrt 5 < 5 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hφR_gt : (3 / 2 : ℝ) < (1 + Real.sqrt 5) / 2 := by linarith
  have hφR_lt : (1 + Real.sqrt 5) / 2 < 2 := by linarith
  have hφ0 : φ ≠ 0 := by rw [hφ_re, Complex.ofReal_ne_zero]; linarith
  have hq0 : q ≠ 0 := by
    rw [hq_re, Complex.ofReal_ne_zero]
    exact div_ne_zero (by linarith) (by linarith)
  have h1q : 1 - q ≠ 0 := by
    intro h
    have hnorm1 : ‖q‖ = 1 := by rw [(sub_eq_zero.mp h).symm, norm_one]
    linarith
  have hq_half : ‖q‖ < 1 / 2 := by
    rw [hq_re, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_neg (by linarith : 1 - Real.sqrt 5 < 0),
      abs_of_pos (by linarith : 0 < 1 + Real.sqrt 5), neg_sub, div_lt_iff₀ (by linarith)]
    linarith
  have hsqq_lt : ‖q ^ (1 / 2 : ℂ)‖ < 3 / 4 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_of_ne_zero hq0,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one, ← Real.sqrt_eq_rpow]
    have h1 : Real.sqrt ‖q‖ < Real.sqrt (1 / 2 : ℝ) := Real.sqrt_lt_sqrt (norm_nonneg _) hq_half
    have h2 : Real.sqrt (1 / 2 : ℝ) < 3 / 4 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have hterm_eq : ∀ n : ℕ,
      LucasSequence.stCatalan (1 : ℂ) 1 n /
          (TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q n * TauCeti.qPochhammer (-q) q n) *
          (4 * (1 : ℂ) / (-(1 : ℂ) * φ) ^ (1 / 2 : ℂ)) ^ n =
        QCalculus.deformedBasicHypergeomTerm ![q ^ (1 / 2 : ℂ), q] ![q ^ 2] q (φ ^ 2)
          (4 * (1 : ℂ) / (-(1 : ℂ) * φ) ^ (1 / 2 : ℂ)) n := fun n ↦ by
    have hz_eq : 4 * (1 : ℂ) / (-(1 : ℂ) * φ) ^ (1 / 2 : ℂ) = 4 / (-φ) ^ (1 / 2 : ℂ) := by simp
    set z : ℂ := 4 / (-φ) ^ (1 / 2 : ℂ)
    have hcat := LucasSequence.stCatalan_eq_qBinom (s := 1) (t := 1) (by norm_num) hdisc n
    change LucasSequence.stCatalan (1 : ℂ) 1 n =
      QAnalogue.qBinom q (2 * n) n * φ ^ (2 * n.choose 2) * (1 - q) / (1 - q ^ (n + 1)) at hcat
    have hnsq_ne : TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q n ≠ 0 := by
      rw [TauCeti.qPochhammer_ne_zero_iff]
      intro k _ hk
      have hlt : ‖-(q ^ (1 / 2 : ℂ)) * q ^ k‖ < 1 := by
        rw [norm_mul, norm_neg, norm_pow]
        exact (mul_le_of_le_one_right (norm_nonneg _)
          (pow_le_one₀ (norm_nonneg _) hq_norm.le)).trans_lt (by linarith)
      rw [hk, norm_one] at hlt
      exact lt_irrefl 1 hlt
    have hnq_ne : TauCeti.qPochhammer (-q) q n ≠ 0 := by
      rw [TauCeti.qPochhammer_ne_zero_iff]
      intro k _ hk
      have hlt : ‖-q * q ^ k‖ < 1 := by
        rw [norm_mul, norm_neg, norm_pow]
        exact (mul_le_of_le_one_right (norm_nonneg _)
          (pow_le_one₀ (norm_nonneg _) hq_norm.le)).trans_lt hq_norm
      rw [hk, norm_one] at hlt
      exact lt_irrefl 1 hlt
    have hqq_ne : TauCeti.qPochhammer q q n ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq_norm n
    have h1qn : 1 - q ^ (n + 1) ≠ 0 := by
      intro h
      have hpow : ‖q‖ ^ (n + 1) = 1 := by rw [← norm_pow, (sub_eq_zero.mp h).symm, norm_one]
      have hlt : ‖q‖ ^ (n + 1) < 1 := pow_lt_one₀ (norm_nonneg _) hq_norm (Nat.succ_ne_zero n)
      linarith
    have hqb := LucasSequence.qBinom_two_mul_self_eq_qPochhammer hq_norm n
    have hq2_rel : (1 - q) * TauCeti.qPochhammer (q ^ 2) q n =
        TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)) := by
      have h1 : TauCeti.qPochhammer q q (n + 1) = (1 - q) * TauCeti.qPochhammer (q ^ 2) q n := by
        rw [TauCeti.qPochhammer_succ_left, sq]
      have h2 : TauCeti.qPochhammer q q (n + 1) =
          TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)) := by
        rw [TauCeti.qPochhammer_succ, ← pow_succ']
      exact h1.symm.trans h2
    have hq2_ne : TauCeti.qPochhammer (q ^ 2) q n ≠ 0 := by
      rw [TauCeti.qPochhammer_ne_zero_iff]
      intro k _ hk
      have hlt : ‖q ^ 2 * q ^ k‖ < 1 := by
        rw [norm_mul, norm_pow, norm_pow]
        have h1 : ‖q‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hq_norm.le
        have h2 : ‖q‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hq_norm two_ne_zero
        exact (mul_le_of_le_one_right (by positivity) h1).trans_lt h2
      rw [hk, norm_one] at hlt
      exact lt_irrefl 1 hlt
    have hexp : ((1 : ℤ) + (1 : ℕ) - (2 : ℕ)) = (0 : ℤ) := rfl
    rw [hz_eq]
    change LucasSequence.stCatalan (1 : ℂ) 1 n /
          (TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q n * TauCeti.qPochhammer (-q) q n) * z ^ n =
        QCalculus.deformedBasicHypergeomTerm ![q ^ (1 / 2 : ℂ), q] ![q ^ 2] q (φ ^ 2) z n
    rw [hcat, hqb, QCalculus.deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
      Fin.prod_univ_two, Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hexp, zpow_zero, mul_one]
    have hq_frac :
        (TauCeti.qPochhammer (q ^ (1 / 2 : ℂ)) q n *
            TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q n * TauCeti.qPochhammer (-q) q n /
            TauCeti.qPochhammer q q n) *
          ((1 - q) / (1 - q ^ (n + 1))) /
          (TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q n * TauCeti.qPochhammer (-q) q n) =
        TauCeti.qPochhammer (q ^ (1 / 2 : ℂ)) q n * TauCeti.qPochhammer q q n /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (q ^ 2) q n) := by
      have hq2_frac : (1 - q) / (1 - q ^ (n + 1)) =
          TauCeti.qPochhammer q q n / TauCeti.qPochhammer (q ^ 2) q n := by
        rw [div_eq_div_iff h1qn hq2_ne]
        exact hq2_rel
      rw [hq2_frac]
      field_simp [hnsq_ne, hnq_ne, hqq_ne, hq2_ne]
    calc (TauCeti.qPochhammer (q ^ (1 / 2 : ℂ)) q n *
            TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q n * TauCeti.qPochhammer (-q) q n /
            TauCeti.qPochhammer q q n) * φ ^ (2 * n.choose 2) * (1 - q) / (1 - q ^ (n + 1)) /
          (TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q n * TauCeti.qPochhammer (-q) q n) * z ^ n
        = φ ^ (2 * n.choose 2) *
            ((TauCeti.qPochhammer (q ^ (1 / 2 : ℂ)) q n *
                TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q n * TauCeti.qPochhammer (-q) q n /
                TauCeti.qPochhammer q q n) *
              ((1 - q) / (1 - q ^ (n + 1))) /
              (TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q n * TauCeti.qPochhammer (-q) q n) *
              z ^ n) := by ring
      _ = (φ ^ 2) ^ (n.choose 2) *
            (TauCeti.qPochhammer (q ^ (1 / 2 : ℂ)) q n * TauCeti.qPochhammer q q n /
              (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (q ^ 2) q n) * z ^ n) := by
            rw [hq_frac, pow_mul]
  have hrhs_not_sum :
      ¬ Summable (QCalculus.deformedBasicHypergeomTerm ![q ^ (1 / 2 : ℂ), q] ![q ^ 2] q
        (φ ^ 2) (4 * (1 : ℂ) / (-(1 : ℂ) * φ) ^ (1 / 2 : ℂ))) := by
    have hz_eq : 4 * (1 : ℂ) / (-(1 : ℂ) * φ) ^ (1 / 2 : ℂ) = 4 / (-φ) ^ (1 / 2 : ℂ) := by simp
    rw [hz_eq]
    intro hs
    have hlim := (hs.tendsto_atTop_zero.norm).comp (Filter.tendsto_add_atTop_nat 5)
    rw [norm_zero] at hlim
    have hge : ∀ k : ℕ, (1 : ℝ) ≤
        ‖QCalculus.deformedBasicHypergeomTerm ![q ^ (1 / 2 : ℂ), q] ![q ^ 2] q
          (φ ^ 2) (4 / (-φ) ^ (1 / 2 : ℂ)) (k + 5)‖ := fun k ↦ by
      set n := k + 5
      have hexp : ((1 : ℤ) + (1 : ℕ) - (2 : ℕ)) = (0 : ℤ) := rfl
      rw [QCalculus.deformedBasicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def,
        Fin.prod_univ_two, Fin.prod_univ_one]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hexp, zpow_zero, mul_one]
      have hqq_ne : TauCeti.qPochhammer q q n ≠ 0 :=
        QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq_norm n
      have hcancel : TauCeti.qPochhammer (q ^ (1 / 2 : ℂ)) q n * TauCeti.qPochhammer q q n /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (q ^ 2) q n) =
          TauCeti.qPochhammer (q ^ (1 / 2 : ℂ)) q n / TauCeti.qPochhammer (q ^ 2) q n := by
        field_simp [hqq_ne]
      rw [hcancel]
      have hnum_ge : (1 / 4 : ℝ) ^ n ≤ ‖TauCeti.qPochhammer (q ^ (1 / 2 : ℂ)) q n‖ := by
        rw [TauCeti.qPochhammer_def, Complex.norm_prod]
        calc (1 / 4 : ℝ) ^ n = ∏ _j ∈ Finset.range n, (1 / 4 : ℝ) := by
              rw [Finset.prod_const, Finset.card_range]
          _ ≤ ∏ j ∈ Finset.range n, ‖1 - q ^ (1 / 2 : ℂ) * q ^ j‖ := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun j _ ↦ ?_
              have hle : ‖q ^ (1 / 2 : ℂ) * q ^ j‖ ≤ 3 / 4 := by
                rw [norm_mul, norm_pow]
                exact (mul_le_of_le_one_right (norm_nonneg _)
                  (pow_le_one₀ (norm_nonneg _) hq_norm.le)).trans hsqq_lt.le
              have hsub := norm_sub_norm_le (1 : ℂ) (q ^ (1 / 2 : ℂ) * q ^ j)
              rw [norm_one] at hsub
              linarith
      have hden_pos : 0 < ‖TauCeti.qPochhammer (q ^ 2) q n‖ := by
        rw [norm_pos_iff, TauCeti.qPochhammer_ne_zero_iff]
        intro j _ hj
        have hlt : ‖q ^ 2 * q ^ j‖ < 1 := by
          rw [norm_mul, norm_pow, norm_pow]
          exact (mul_le_of_le_one_right (by positivity)
            (pow_le_one₀ (norm_nonneg _) hq_norm.le)).trans_lt
            (pow_lt_one₀ (norm_nonneg _) hq_norm two_ne_zero)
        rw [hj, norm_one] at hlt
        exact lt_irrefl 1 hlt
      have hden_le : ‖TauCeti.qPochhammer (q ^ 2) q n‖ ≤ (2 : ℝ) ^ n := by
        rw [TauCeti.qPochhammer_def, Complex.norm_prod]
        calc ∏ j ∈ Finset.range n, ‖1 - q ^ 2 * q ^ j‖
            ≤ ∏ _j ∈ Finset.range n, (2 : ℝ) := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
              have hle : ‖q ^ 2 * q ^ j‖ ≤ 1 := by
                rw [norm_mul, norm_pow, norm_pow]
                exact (mul_le_of_le_one_right (by positivity)
                  (pow_le_one₀ (norm_nonneg _) hq_norm.le)).trans
                  (pow_le_one₀ (norm_nonneg _) hq_norm.le)
              calc ‖1 - q ^ 2 * q ^ j‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ 2 * q ^ j‖ := norm_sub_le _ _
                _ ≤ 1 + 1 := by rw [norm_one]; linarith
                _ = 2 := by norm_num
          _ = (2 : ℝ) ^ n := by rw [Finset.prod_const, Finset.card_range]
      have harg_ge : (2 : ℝ) ≤ ‖4 / (-φ) ^ (1 / 2 : ℂ)‖ := by
        have hbase_ne : -φ ≠ 0 := neg_ne_zero.mpr hφ0
        have hbase_norm : ‖-φ‖ = (1 + Real.sqrt 5) / 2 := by
          rw [norm_neg, hφ_re, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        have hsqrt_lt : ‖(-φ) ^ (1 / 2 : ℂ)‖ < 2 := by
          rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
            Complex.norm_cpow_of_ne_zero hbase_ne, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
            Real.exp_zero, div_one, ← Real.sqrt_eq_rpow, hbase_norm]
          have hlt2 : Real.sqrt ((1 + Real.sqrt 5) / 2) < Real.sqrt 4 :=
            Real.sqrt_lt_sqrt (by linarith) (by linarith)
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hlt2
          exact hlt2
        have hsqrt_pos : 0 < ‖(-φ) ^ (1 / 2 : ℂ)‖ :=
          norm_pos_iff.mpr (Complex.cpow_ne_zero_iff.mpr (Or.inl hbase_ne))
        rw [norm_div, show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num]
        exact (le_div_iff₀ hsqrt_pos).mpr (by linarith)
      have hφ2_ge : (2 : ℝ) ≤ ‖φ‖ ^ 2 := by
        rw [hφ_re, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        nlinarith
      have hch_ge : 2 * n ≤ n.choose 2 := by
        rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by norm_num)]
        have hsub : n - 1 = k + 4 := rfl
        rw [hsub]
        dsimp [n]
        nlinarith
      have hpow_phi : (4 : ℝ) ^ n ≤ (‖φ‖ ^ 2) ^ (n.choose 2) := by
        calc (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
          _ ≤ (2 : ℝ) ^ (n.choose 2) := pow_le_pow_right₀ (by norm_num) hch_ge
          _ ≤ (‖φ‖ ^ 2) ^ (n.choose 2) := pow_le_pow_left₀ (by norm_num) hφ2_ge _
      have hfrac : (1 / 8 : ℝ) ^ n ≤
          ‖TauCeti.qPochhammer (q ^ (1 / 2 : ℂ)) q n‖ / ‖TauCeti.qPochhammer (q ^ 2) q n‖ := by
        rw [show (1 / 8 : ℝ) ^ n = (1 / 4 : ℝ) ^ n / (2 : ℝ) ^ n by rw [← div_pow]; norm_num]
        exact div_le_div₀ (by positivity) hnum_ge hden_pos hden_le
      have hpow_arg : (2 : ℝ) ^ n ≤ ‖4 / (-φ) ^ (1 / 2 : ℂ)‖ ^ n :=
        pow_le_pow_left₀ (by norm_num) harg_ge _
      have hnorm_q : ‖TauCeti.qPochhammer (q ^ (1 / 2 : ℂ)) q n / TauCeti.qPochhammer (q ^ 2) q n‖ =
          ‖TauCeti.qPochhammer (q ^ (1 / 2 : ℂ)) q n‖ / ‖TauCeti.qPochhammer (q ^ 2) q n‖ :=
        norm_div _ _
      calc (1 : ℝ) = (4 : ℝ) ^ n * ((1 / 8 : ℝ) ^ n * (2 : ℝ) ^ n) := by
            rw [← mul_pow, ← mul_pow]; norm_num
        _ ≤ (‖φ‖ ^ 2) ^ (n.choose 2) *
            (‖TauCeti.qPochhammer (q ^ (1 / 2 : ℂ)) q n‖ /
              ‖TauCeti.qPochhammer (q ^ 2) q n‖ *
              ‖4 / (-φ) ^ (1 / 2 : ℂ)‖ ^ n) := by gcongr
        _ = ‖(φ ^ 2) ^ (n.choose 2) *
            (TauCeti.qPochhammer (q ^ (1 / 2 : ℂ)) q n / TauCeti.qPochhammer (q ^ 2) q n *
              (4 / (-φ) ^ (1 / 2 : ℂ)) ^ n)‖ := by
            rw [norm_mul, norm_mul, hnorm_q, norm_pow, norm_pow, norm_pow]
    have h1 := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hge
    linarith
  refine ⟨fun hs ↦ hrhs_not_sum (hs.congr hterm_eq), hrhs_not_sum⟩

/-- Counterexample witness for Exton-Type identity 8 starting at `n = 1`: at
`(s, t, x) = (3, -2, 0)`, the left-hand side vanishes while the right-hand side without the `x`
factor evaluates to `1 / (1 - q) = 2`. -/
theorem erratum11_sec5_4_L1163_counterexample :
    (∑' m : ℕ,
      let n := m + 1
      QAnalogue.qBinom (LucasSequence.fibRatio (3 : ℂ) (-2)) (2 * n) n *
        (LucasSequence.fibRatio (3 : ℂ) (-2) ^ ((n.choose 2 : ℂ) / 2) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio (3 : ℂ) (-2)) n *
            TauCeti.qPochhammer (-LucasSequence.fibRatio (3 : ℂ) (-2))
              (LucasSequence.fibRatio (3 : ℂ) (-2)) n *
            (1 - LucasSequence.fibRatio (3 : ℂ) (-2) ^ (2 * n + 1)))) *
        (4 * (0 : ℂ) ^ 2 / (-(-2 : ℂ) * LucasSequence.fibConst 3 (-2)) ^ (1 / 2 : ℂ)) ^ n) ≠
      (1 / (1 - LucasSequence.fibRatio (3 : ℂ) (-2))) * QCalculus.basicHypergeom
        ![LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 4 : ℂ),
          -(LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 4 : ℂ)),
          LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 4 : ℂ),
          -(LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 4 : ℂ)),
          Complex.I * LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 4 : ℂ),
          -Complex.I * LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 4 : ℂ)]
        ![LucasSequence.fibRatio (3 : ℂ) (-2) ^ (3 / 4 : ℂ),
          -(LucasSequence.fibRatio (3 : ℂ) (-2) ^ (3 / 4 : ℂ)),
          Complex.I * LucasSequence.fibRatio (3 : ℂ) (-2) ^ (3 / 4 : ℂ),
          -Complex.I * LucasSequence.fibRatio (3 : ℂ) (-2) ^ (3 / 4 : ℂ),
          -(LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 2 : ℂ)), 0]
        (LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 2 : ℂ))
        (-4 * (0 : ℂ) ^ 2 / (-2 * LucasSequence.fibConst 3 (-2) ^ (1 / 2 : ℂ))) := by
  rw [fibRatio_three_neg_two_spec,
    show (-4 * (0 : ℂ) ^ 2 / (-2 * LucasSequence.fibConst 3 (-2) ^ (1 / 2 : ℂ))) = 0 by simp,
    show (4 * (0 : ℂ) ^ 2 / (-(-2 : ℂ) * LucasSequence.fibConst 3 (-2)) ^ (1 / 2 : ℂ)) = 0 by simp]
  exact sec6_tsum_zero_ne_two_mul_basicHypergeom_zero _ _ _

/-- Counterexample witness for `(s, t)`-Catalan identity 8 starting at `n = 1`: at
`(s, t, x) = (3, -2, 0)`, the left-hand side involving `LucasSequence.stCatalan` vanishes,
whereas the right-hand side without the `x` factor evaluates to `1`. -/
theorem erratum11_sec5_5_L1250_counterexample :
    let s : ℂ := 3
    let t : ℂ := -2
    let x : ℂ := 0
    let φ := LucasSequence.fibConst s t
    let q := LucasSequence.fibRatio s t
    (∑' m : ℕ,
      let n := m + 1
      LucasSequence.stCatalan s t n *
        ((1 - q ^ (n + 1)) /
          (TauCeti.qPochhammer (-(q ^ (1 / 2 : ℂ))) q n * TauCeti.qPochhammer (-q) q n *
            (1 - q ^ (2 * n + 1)))) *
        (4 * x ^ 2 / (-t * φ) ^ (1 / 2 : ℂ)) ^ n) ≠
      QCalculus.deformedBasicHypergeom
        ![q ^ (1 / 2 : ℂ), q ^ (1 / 2 : ℂ), -(q ^ (1 / 2 : ℂ))]
        ![q * q ^ (1 / 2 : ℂ), -(q * q ^ (1 / 2 : ℂ))]
        q (φ ^ 2) (-4 * x ^ 2 / (t * φ ^ (1 / 2 : ℂ))) := by
  dsimp only
  have hlhs :
      (∑' m : ℕ, LucasSequence.stCatalan (3 : ℂ) (-2) (m + 1) *
        ((1 - LucasSequence.fibRatio 3 (-2) ^ (m + 1 + 1)) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio 3 (-2) ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio 3 (-2)) (m + 1) *
            TauCeti.qPochhammer (-LucasSequence.fibRatio 3 (-2)) (LucasSequence.fibRatio 3 (-2))
              (m + 1) *
            (1 - LucasSequence.fibRatio 3 (-2) ^ (2 * (m + 1) + 1)))) *
        (4 * (0 : ℂ) ^ 2 / (-(-2 : ℂ) * LucasSequence.fibConst 3 (-2)) ^ (1 / 2 : ℂ)) ^ (m + 1)) =
        0 := by
    have hz : ∀ m : ℕ, LucasSequence.stCatalan (3 : ℂ) (-2) (m + 1) *
        ((1 - LucasSequence.fibRatio 3 (-2) ^ (m + 1 + 1)) /
          (TauCeti.qPochhammer (-(LucasSequence.fibRatio 3 (-2) ^ (1 / 2 : ℂ)))
              (LucasSequence.fibRatio 3 (-2)) (m + 1) *
            TauCeti.qPochhammer (-LucasSequence.fibRatio 3 (-2)) (LucasSequence.fibRatio 3 (-2))
              (m + 1) *
            (1 - LucasSequence.fibRatio 3 (-2) ^ (2 * (m + 1) + 1)))) *
        (4 * (0 : ℂ) ^ 2 / (-(-2 : ℂ) * LucasSequence.fibConst 3 (-2)) ^ (1 / 2 : ℂ)) ^ (m + 1) =
        0 := fun m ↦ by simp [zero_pow (Nat.succ_ne_zero m)]
    simp_rw [hz, tsum_zero]
  have hrhs :
      QCalculus.deformedBasicHypergeom
        ![LucasSequence.fibRatio (3 : ℂ) (-2) ^ (1 / 2 : ℂ),
          LucasSequence.fibRatio 3 (-2) ^ (1 / 2 : ℂ),
          -(LucasSequence.fibRatio 3 (-2) ^ (1 / 2 : ℂ))]
        ![LucasSequence.fibRatio 3 (-2) * LucasSequence.fibRatio 3 (-2) ^ (1 / 2 : ℂ),
          -(LucasSequence.fibRatio 3 (-2) * LucasSequence.fibRatio 3 (-2) ^ (1 / 2 : ℂ))]
        (LucasSequence.fibRatio 3 (-2)) (LucasSequence.fibConst 3 (-2) ^ 2)
        (-4 * (0 : ℂ) ^ 2 / (-2 * LucasSequence.fibConst 3 (-2) ^ (1 / 2 : ℂ))) = 1 := by
    rw [show (-4 * (0 : ℂ) ^ 2 / (-2 * LucasSequence.fibConst 3 (-2) ^ (1 / 2 : ℂ))) = 0 by simp,
      QCalculus.deformedBasicHypergeom_zero_right]
  rw [hlhs, hrhs]; norm_num

end Papers.arxiv_2504_07352
