module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Garvan, Avi Mukhopadhyay,
   "Transformation of Third Order Mock Theta Functions and New $q$-Series Identities",
   arXiv:2510.21157, https://arxiv.org/abs/2510.21157. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21157.ThetaQuotient
import PaperLib.Analysis.QCalculus.QGauss
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# $3$-Dissections of the Eta-Quotient and Appell–Lerch Series

Formalization of Section 3.3 (`lem:eta3diss`) and Section 3.4 (`lem:mudiss`, parts (i)–(v))
of Frank Garvan and Avi Mukhopadhyay, *Transformation of third order mock theta functions and
new $q$-series identities* (`arXiv:2510.21157`):

- The $3$-dissection of the eta-quotient
  $\frac{E(q)^2 E(q^4)^2}{E(q^2)^2 E(q^6)} = e_0(q^3) - 2 q e_1(q^3) + q^2 e_2(q^3)$
  (Lemma 3.2).
- The $3$-way residue split and $3$-dissections of $Y_0(q)$ and $Y_1(q)$, together with
  component relations (i)–(v) of Lemma 3.3.

## Main declarations

* `Papers.arxiv_2510_21157.eta_quotient_three_dissection`: Lemma 3.2 (`lem:eta3diss`).
* `Papers.arxiv_2510_21157.appellSum_three_split`,
  `Papers.arxiv_2510_21157.appellSumY0_three_dissection`,
  `Papers.arxiv_2510_21157.appellSumY1_three_dissection`.
* `Papers.arxiv_2510_21157.appellSumY0_sub_appellSumY2` (`lem:mudiss` (i)),
  `Papers.arxiv_2510_21157.appellSumY00_div_eulerProd` (`lem:mudiss` (ii)),
  `Papers.arxiv_2510_21157.appellSumY01_div_eulerProd` (`lem:mudiss` (iii)),
  `Papers.arxiv_2510_21157.appellSumY10_eq_zero` &
  `Papers.arxiv_2510_21157.appellSumY11_eq_zero` (`lem:mudiss` (iv)),
  `Papers.arxiv_2510_21157.appellSumY12_div_eulerProd` (`lem:mudiss` (v)).

## Source correspondence

Corresponds to Section 3.3 (`lem:eta3diss`, lines 751–806) and Section 3.4 (`lem:mudiss`,
lines 813–895) of `MockThetaWWatson.tex` (`arXiv:2510.21157`).

## Formalization Notes

None.
-/

public section

open Complex Filter Topology
open scoped Real

namespace Papers.arxiv_2510_21157

/-! ### 1. $q$-Pochhammer $3$-Splitting and Pentagonal / Triangular Theta Identities -/

private lemma norm_pow_lt_one_pos {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) (hm : 0 < m := by omega) :
    ‖q ^ m‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'

private lemma qPochhammerInf_three_split {a Q : ℂ} (hQ : ‖Q‖ < 1) :
    TauCeti.qPochhammerInf a Q =
      TauCeti.qPochhammerInf a (Q ^ 3) *
        TauCeti.qPochhammerInf (a * Q) (Q ^ 3) *
        TauCeti.qPochhammerInf (a * Q ^ 2) (Q ^ 3) :=
  QCalculus.qPochhammerInf_eq_mul_cube a hQ

private lemma qPochhammerInf_two_split {a Q : ℂ} (hQ : ‖Q‖ < 1) :
    TauCeti.qPochhammerInf a Q =
      TauCeti.qPochhammerInf a (Q ^ 2) * TauCeti.qPochhammerInf (a * Q) (Q ^ 2) :=
  QCalculus.qPochhammerInf_eq_mul_even_odd a hQ

private lemma qPochhammerInf_neg_self_eq_div {Q : ℂ} (hQ : ‖Q‖ < 1) :
    TauCeti.qPochhammerInf (-Q) Q = eulerProd (Q ^ 2) / eulerProd Q := by
  have h := QCalculus.qPochhammerInf_sq_eq_mul_neg Q hQ
  rw [← eulerProd_def (Q ^ 2), ← eulerProd_def Q] at h
  have hne1 := eulerProd_ne_zero hQ
  field_simp [hne1]
  linear_combination -h

private lemma qPochhammerInf_neg_odd_eq_div {Q : ℂ} (hQ : ‖Q‖ < 1) :
    TauCeti.qPochhammerInf (-Q) (Q ^ 2) =
      eulerProd (Q ^ 2) ^ 2 / (eulerProd Q * eulerProd (Q ^ 4)) := by
  have hne1 := eulerProd_ne_zero hQ
  have hne2 := eulerProd_ne_zero (norm_pow_lt_one_pos hQ 2)
  have hne4 := eulerProd_ne_zero (norm_pow_lt_one_pos hQ 4)
  have hsplit := QCalculus.qPochhammerInf_eq_mul_even_odd (-Q) (by simpa using hQ : ‖-Q‖ < 1)
  rw [neg_sq, show (-Q) * (-Q) = Q ^ 2 by ring, ← eulerProd_def (-Q),
    ← eulerProd_def (Q ^ 2), eulerProd_neg_eq hQ] at hsplit
  field_simp [hne1, hne2, hne4] at hsplit ⊢
  linear_combination -hsplit

private lemma two_mul_pentagonal_div (n : ℤ) : 2 * (n * (3 * n + 1) / 2) = 3 * n ^ 2 + n := by
  have heven : Even (n * (3 * n + 1)) := by
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (3 * (k + k) + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩
  obtain ⟨u, hu⟩ := heven
  have h2 : n * (3 * n + 1) = 2 * u := by linarith
  rw [h2, Int.mul_ediv_cancel_left _ (by norm_num)]
  linarith [show n * (3 * n + 1) = 3 * n ^ 2 + n by ring]

private lemma tsum_pentagonal_alternating {Q : ℂ} (hq0 : Q ≠ 0) (hq : ‖Q‖ < 1) :
    (∑' n : ℤ, (-1 : ℂ) ^ n * Q ^ (n * (3 * n + 1) / 2)) = eulerProd Q := by
  let w : ℂ := Complex.sqrt Q
  have hw_sq : w ^ 2 = Q := Complex.sq_sqrt Q
  have hw0 : w ≠ 0 := fun h ↦ hq0 (by rw [← hw_sq, h]; ring)
  have hw_norm : ‖w‖ < 1 := by
    have hsq : ‖w‖ ^ 2 < 1 ^ 2 := by
      rw [← norm_pow, hw_sq, one_pow]; exact hq
    nlinarith [norm_nonneg w]
  have hw3 : ‖w ^ 3‖ < 1 := norm_pow_lt_one_pos hw_norm 3
  have hjtp := jacobi_triple_product_qPochhammer hw3 hw0
  have hterm : ∀ n : ℤ,
      (-1 : ℂ) ^ n * Q ^ (n * (3 * n + 1) / 2) = (-1 : ℂ) ^ n * w ^ n * (w ^ 3) ^ (n ^ 2) := by
    intro n
    rw [← hw_sq, ← zpow_natCast w 2, ← zpow_mul, show ((2 : ℕ) : ℤ) * (n * (3 * n + 1) / 2) =
        3 * n ^ 2 + n by push_cast; exact two_mul_pentagonal_div n,
      ← zpow_natCast w 3, ← zpow_mul, mul_assoc, ← zpow_add₀ hw0]
    congr 2; push_cast; ring
  have hw6 : (w ^ 3) ^ 2 = Q ^ 3 := by
    calc (w ^ 3) ^ 2 = (w ^ 2) ^ 3 := by ring
      _ = Q ^ 3 := by rw [hw_sq]
  have h1 : w ^ 3 * w = Q ^ 2 := by
    calc w ^ 3 * w = (w ^ 2) ^ 2 := by ring
      _ = Q ^ 2 := by rw [hw_sq]
  have h2 : w ^ 3 / w = Q := by
    rw [div_eq_iff hw0]; calc w ^ 3 = w ^ 2 * w := by ring
      _ = Q * w := by rw [hw_sq]
  have hsplit3 := qPochhammerInf_three_split (a := Q) (Q := Q) hq
  simp_rw [hterm]
  rw [← hjtp, hw6, h1, h2, eulerProd_def, hsplit3]
  rw [show Q * Q = Q ^ 2 by ring, show Q * Q ^ 2 = Q ^ 3 by ring]
  ring

private lemma tsum_pentagonal_unsigned {Q : ℂ} (hq0 : Q ≠ 0) (hq : ‖Q‖ < 1) :
    (∑' n : ℤ, Q ^ (n * (3 * n + 1) / 2)) =
      eulerProd (Q ^ 2) * eulerProd (Q ^ 3) ^ 2 / (eulerProd (Q ^ 6) * eulerProd Q) := by
  let w : ℂ := Complex.sqrt Q
  have hw_sq : w ^ 2 = Q := Complex.sq_sqrt Q
  have hw0 : w ≠ 0 := fun h ↦ hq0 (by rw [← hw_sq, h]; ring)
  have hw_norm : ‖w‖ < 1 := by
    have hsq : ‖w‖ ^ 2 < 1 ^ 2 := by
      rw [← norm_pow, hw_sq, one_pow]; exact hq
    nlinarith [norm_nonneg w]
  have hw3 : ‖w ^ 3‖ < 1 := norm_pow_lt_one_pos hw_norm 3
  have hjtp := jacobi_triple_product_qPochhammer hw3 (neg_ne_zero.mpr hw0)
  have hterm : ∀ n : ℤ,
      Q ^ (n * (3 * n + 1) / 2) = (-1 : ℂ) ^ n * (-w) ^ n * (w ^ 3) ^ (n ^ 2) := by
    intro n
    have hneg : (-w) ^ n = (-1 : ℂ) ^ n * w ^ n := by rw [neg_eq_neg_one_mul, mul_zpow]
    have hsq1 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul, zpow_two]; norm_num
    rw [hneg, ← mul_assoc, hsq1, one_mul, ← hw_sq, ← zpow_natCast w 2, ← zpow_mul,
      show ((2 : ℕ) : ℤ) * (n * (3 * n + 1) / 2) = 3 * n ^ 2 + n by
        push_cast; exact two_mul_pentagonal_div n,
      ← zpow_natCast w 3, ← zpow_mul, ← zpow_add₀ hw0]
    congr 1; push_cast; ring
  have hw6 : (w ^ 3) ^ 2 = Q ^ 3 := by
    calc (w ^ 3) ^ 2 = (w ^ 2) ^ 3 := by ring
      _ = Q ^ 3 := by rw [hw_sq]
  have h1 : w ^ 3 * (-w) = -Q ^ 2 := by
    calc w ^ 3 * (-w) = -(w ^ 2) ^ 2 := by ring
      _ = -Q ^ 2 := by rw [hw_sq]
  have h2 : w ^ 3 / (-w) = -Q := by
    rw [div_eq_iff (neg_ne_zero.mpr hw0)]
    calc w ^ 3 = w ^ 2 * w := by ring
      _ = -Q * -w := by rw [hw_sq]; ring
  have hsplit3 := qPochhammerInf_three_split (a := -Q) (Q := Q) hq
  rw [qPochhammerInf_neg_self_eq_div hq,
    show -Q * Q = -Q ^ 2 by ring, show -Q * Q ^ 2 = -Q ^ 3 by ring,
    qPochhammerInf_neg_self_eq_div (norm_pow_lt_one_pos hq 3),
    show (Q ^ 3) ^ 2 = Q ^ 6 by ring] at hsplit3
  have hne1 := eulerProd_ne_zero hq
  have hne2 := eulerProd_ne_zero (norm_pow_lt_one_pos hq 2)
  have hne3 := eulerProd_ne_zero (norm_pow_lt_one_pos hq 3)
  have hne6 := eulerProd_ne_zero (norm_pow_lt_one_pos hq 6)
  simp_rw [hterm]
  rw [← hjtp, hw6, h1, h2, ← eulerProd_def]
  have hprod : TauCeti.qPochhammerInf (-Q) (Q ^ 3) * TauCeti.qPochhammerInf (-Q ^ 2) (Q ^ 3) =
      eulerProd (Q ^ 2) * eulerProd (Q ^ 3) / (eulerProd Q * eulerProd (Q ^ 6)) := by
    field_simp [hne1, hne2, hne3, hne6] at hsplit3 ⊢
    linear_combination -hsplit3
  calc eulerProd (Q ^ 3) * TauCeti.qPochhammerInf (-Q ^ 2) (Q ^ 3) *
        TauCeti.qPochhammerInf (-Q) (Q ^ 3)
      = eulerProd (Q ^ 3) *
          (TauCeti.qPochhammerInf (-Q) (Q ^ 3) * TauCeti.qPochhammerInf (-Q ^ 2) (Q ^ 3)) := by
        ring
    _ = eulerProd (Q ^ 3) *
          (eulerProd (Q ^ 2) * eulerProd (Q ^ 3) / (eulerProd Q * eulerProd (Q ^ 6))) := by
        rw [hprod]
    _ = _ := by field_simp [hne1, hne2, hne3, hne6]

private lemma tsum_quad_six_sub_three {Q : ℂ} (hq0 : Q ≠ 0) (hq : ‖Q‖ < 1) :
    (∑' m : ℤ, Q ^ (6 * m ^ 2 - 3 * m)) = eulerProd (Q ^ 6) ^ 2 / eulerProd (Q ^ 3) := by
  have hq3 : ‖Q ^ 3‖ < 1 := norm_pow_lt_one_pos hq 3
  have hq6 : ‖Q ^ 6‖ < 1 := norm_pow_lt_one_pos hq 6
  have hjtp := jacobi_triple_product_qPochhammer hq6 (neg_ne_zero.mpr (zpow_ne_zero (-3) hq0))
  have hterm : ∀ m : ℤ,
      Q ^ (6 * m ^ 2 - 3 * m) = (-1 : ℂ) ^ m * (-(Q ^ (-3 : ℤ))) ^ m * (Q ^ 6) ^ (m ^ 2) := by
    intro m
    have hneg : (-(Q ^ (-3 : ℤ))) ^ m = (-1 : ℂ) ^ m * (Q ^ (-3 : ℤ)) ^ m := by
      rw [neg_eq_neg_one_mul, mul_zpow]
    have hsq1 : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
      rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul, zpow_two]; norm_num
    rw [hneg, ← mul_assoc, hsq1, one_mul, ← zpow_mul, ← zpow_natCast Q 6, ← zpow_mul,
      ← zpow_add₀ hq0]
    congr 1; push_cast; ring
  have h1 : Q ^ 6 * (-(Q ^ (-3 : ℤ))) = -Q ^ 3 := by
    rw [mul_neg, ← zpow_natCast Q 6, ← zpow_add₀ hq0,
      show ((6 : ℕ) : ℤ) + (-3 : ℤ) = ((3 : ℕ) : ℤ) by norm_num, zpow_natCast]
  have h2 : Q ^ 6 / (-(Q ^ (-3 : ℤ))) = -Q ^ 9 := by
    rw [div_neg, zpow_neg, div_inv_eq_mul, show (Q ^ (3 : ℤ)) = Q ^ 3 by rfl]
    ring
  have hsplit2 := qPochhammerInf_two_split (a := -Q ^ 3) (Q := Q ^ 6) hq6
  have h36 : TauCeti.qPochhammerInf (-Q ^ 3) (Q ^ 6) =
      eulerProd (Q ^ 6) ^ 2 / (eulerProd (Q ^ 3) * eulerProd (Q ^ 12)) := by
    have h := qPochhammerInf_neg_odd_eq_div hq3
    rw [show (Q ^ 3) ^ 2 = Q ^ 6 by ring, show (Q ^ 3) ^ 4 = Q ^ 12 by ring] at h
    exact h
  rw [show -Q ^ 3 * Q ^ 6 = -Q ^ 9 by ring, show (Q ^ 6) ^ 2 = Q ^ 12 by ring, h36] at hsplit2
  have hne3 := eulerProd_ne_zero hq3
  have hne6 := eulerProd_ne_zero hq6
  have hne12 := eulerProd_ne_zero (norm_pow_lt_one_pos hq 12)
  simp_rw [hterm]
  rw [← hjtp, show (Q ^ 6) ^ 2 = Q ^ 12 by ring, h1, h2, ← eulerProd_def]
  calc eulerProd (Q ^ 12) * TauCeti.qPochhammerInf (-Q ^ 3) (Q ^ 12) *
        TauCeti.qPochhammerInf (-Q ^ 9) (Q ^ 12)
      = eulerProd (Q ^ 12) *
          (TauCeti.qPochhammerInf (-Q ^ 3) (Q ^ 12) *
            TauCeti.qPochhammerInf (-Q ^ 9) (Q ^ 12)) := by ring
    _ = eulerProd (Q ^ 12) *
          (eulerProd (Q ^ 6) ^ 2 / (eulerProd (Q ^ 3) * eulerProd (Q ^ 12))) := by
        rw [← hsplit2]
    _ = eulerProd (Q ^ 6) ^ 2 / eulerProd (Q ^ 3) := by
        field_simp [hne3, hne6, hne12]

private lemma tsum_triangular_two_quad {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (∑' n : ℤ, q ^ (2 * n ^ 2 + n)) = eulerProd (q ^ 2) ^ 2 / eulerProd q := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_pos hq 2
  have hjtp := jacobi_triple_product_qPochhammer hq2 (neg_ne_zero.mpr hq0)
  have hterm : ∀ n : ℤ, q ^ (2 * n ^ 2 + n) = (-1 : ℂ) ^ n * (-q) ^ n * (q ^ 2) ^ (n ^ 2) := by
    intro n
    have hneg : (-q) ^ n = (-1 : ℂ) ^ n * q ^ n := by rw [neg_eq_neg_one_mul, mul_zpow]
    have hsq1 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul, zpow_two]; norm_num
    rw [hneg, ← mul_assoc, hsq1, one_mul, ← zpow_natCast q 2, ← zpow_mul, ← zpow_add₀ hq0]
    congr 1; push_cast; ring
  have h1 : q ^ 2 * (-q) = -q ^ 3 := by ring
  have h2 : q ^ 2 / (-q) = -q := by field_simp [hq0]
  have hsplit2 := qPochhammerInf_two_split (a := -q) (Q := q ^ 2) hq2
  rw [show -q * q ^ 2 = -q ^ 3 by ring, show (q ^ 2) ^ 2 = q ^ 4 by ring,
    qPochhammerInf_neg_odd_eq_div hq] at hsplit2
  simp_rw [hterm]
  rw [← hjtp, show (q ^ 2) ^ 2 = q ^ 4 by ring, h1, h2, ← eulerProd_def]
  calc eulerProd (q ^ 4) * TauCeti.qPochhammerInf (-q ^ 3) (q ^ 4) *
        TauCeti.qPochhammerInf (-q) (q ^ 4)
      = eulerProd (q ^ 4) *
          (TauCeti.qPochhammerInf (-q) (q ^ 4) * TauCeti.qPochhammerInf (-q ^ 3) (q ^ 4)) := by
        ring
    _ = eulerProd (q ^ 4) * (eulerProd (q ^ 2) ^ 2 / (eulerProd q * eulerProd (q ^ 4))) := by
        rw [← hsplit2]
    _ = eulerProd (q ^ 2) ^ 2 / eulerProd q := by
        have hne1 := eulerProd_ne_zero hq
        have hne2 := eulerProd_ne_zero hq2
        have hne4 := eulerProd_ne_zero (norm_pow_lt_one_pos hq 4)
        field_simp [hne1, hne2, hne4]

private lemma summable_quad_pos_nat {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {a b c : ℤ}
    (ha : 0 < a) : Summable fun n : ℕ ↦ ‖q‖ ^ (a * (n : ℤ) ^ 2 + b * (n : ℤ) + c) := by
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hgeo := summable_geometric_of_lt_one (norm_nonneg q) hq
  let N : ℕ := (|b| + |c| + 2).toNat
  let sN : Finset ℕ := Finset.range (N + 1)
  have hsN : sN.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  let g : ℕ → ℝ := fun k ↦ ‖q‖ ^ (a * (k : ℤ) ^ 2 + b * (k : ℤ) + c) / ‖q‖ ^ k
  let C : ℝ := sN.sup' hsN g + 1
  have hC1 : 1 ≤ C := by
    have h0 : 0 ≤ sN.sup' hsN g :=
      (Finset.le_sup' g (Finset.mem_range.mpr (Nat.succ_pos _))).trans'
        (by dsimp only [g]; positivity)
    linarith
  refine (hgeo.mul_left C).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  by_cases hn : n ≤ N
  · have hmem : n ∈ sN := Finset.mem_range.mpr (by omega)
    have hle : g n ≤ C := (Finset.le_sup' g hmem).trans (le_add_of_nonneg_right zero_le_one)
    dsimp only [g] at hle
    rw [div_le_iff₀ (pow_pos hq_pos n)] at hle
    linarith
  · rw [← zpow_natCast ‖q‖ n]
    refine (zpow_le_zpow_right_of_le_one₀ hq_pos hq.le ?_).trans
      (le_mul_of_one_le_left (by positivity) hC1)
    have hN_ge : |b| + |c| + 2 ≤ (N : ℤ) := by
      dsimp only [N]; rw [Int.toNat_of_nonneg (by positivity)]
    have hn_gt : (N : ℤ) < (n : ℤ) := by exact_mod_cast (by omega : N < n)
    have hb : -|b| ≤ b := neg_abs_le b
    have hc : -|c| ≤ c := neg_abs_le c
    have ha1 : (1 : ℤ) ≤ a := by omega
    have hquad : (0 : ℤ) ≤ (a - 1) * (n : ℤ) ^ 2 := by positivity
    have hlin : (N : ℤ) * (n : ℤ) + b * (n : ℤ) + c ≥ (n : ℤ) := by
      have h1 : (|b| + |c| + 2) * (n : ℤ) ≤ (N : ℤ) * (n : ℤ) :=
        mul_le_mul_of_nonneg_right hN_ge (by positivity)
      have h2 : -|b| * (n : ℤ) ≤ b * (n : ℤ) :=
        mul_le_mul_of_nonneg_right hb (by positivity)
      have h3 : |c| * 1 ≤ |c| * (n : ℤ) :=
        mul_le_mul_of_nonneg_left (by omega) (abs_nonneg c)
      linarith
    have hsq : (N : ℤ) * (n : ℤ) ≤ (n : ℤ) ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hn_gt.le (by positivity)
    have ha_sq : (n : ℤ) ^ 2 ≤ a * (n : ℤ) ^ 2 := by nlinarith [sq_nonneg (n : ℤ)]
    linarith

private lemma summable_quad_pos {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {a b c : ℤ}
    (ha : 0 < a) : Summable fun n : ℤ ↦ q ^ (a * n ^ 2 + b * n + c) := by
  refine Summable.of_norm ?_
  have hpos := summable_quad_pos_nat hq0 hq (b := b) (c := c) ha
  have hneg : Summable fun n : ℕ ↦ ‖q‖ ^ (a * (-(n : ℤ)) ^ 2 + b * (-(n : ℤ)) + c) := by
    refine (summable_quad_pos_nat hq0 hq (b := -b) (c := c) ha).congr fun n ↦ ?_
    congr 1; ring
  have hboth : Summable fun n : ℤ ↦ ‖q‖ ^ (a * n ^ 2 + b * n + c) :=
    summable_int_iff_summable_nat_and_neg.mpr ⟨hpos, hneg⟩
  exact hboth.congr fun n ↦ (norm_zpow q (a * n ^ 2 + b * n + c)).symm

private lemma triangular_three_dissection {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    eulerProd (q ^ 2) ^ 2 / eulerProd q =
      (eulerProd (q ^ 6) * eulerProd (q ^ 9) ^ 2 / (eulerProd (q ^ 18) * eulerProd (q ^ 3))) +
        q * (eulerProd (q ^ 18) ^ 2 / eulerProd (q ^ 9)) := by
  have hq3_0 : q ^ 3 ≠ 0 := pow_ne_zero 3 hq0
  have hq3 : ‖q ^ 3‖ < 1 := norm_pow_lt_one_pos hq 3
  have hsum_all' : Summable fun n : ℤ ↦ q ^ (2 * n ^ 2 + n) := by
    simpa only [one_mul, add_zero] using summable_quad_pos hq0 hq (a := 2) (b := 1) (c := 0) two_pos
  have hsplit3 := TauCeti.tsum_int_eq_sum_fin_tsum hsum_all' 3
  rw [Fin.sum_univ_three] at hsplit3
  simp only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_one, Nat.cast_one,
    Fin.val_two, Nat.cast_ofNat] at hsplit3
  have hs0 : (∑' m : ℤ, q ^ (2 * (m * 3) ^ 2 + m * 3)) =
      ∑' r : ℤ, (q ^ 3) ^ ((2 * r) * (3 * (2 * r) + 1) / 2) := by
    refine tsum_congr fun m ↦ ?_
    have hexp : (2 * m) * (3 * (2 * m) + 1) / 2 = 6 * m ^ 2 + m := by
      have h2 := two_mul_pentagonal_div (2 * m)
      linarith
    rw [hexp, ← zpow_natCast q 3, ← zpow_mul]
    congr 1; push_cast; ring
  have hs1 : (∑' m : ℤ, q ^ (2 * (m * 3 + 1) ^ 2 + (m * 3 + 1))) =
      ∑' r : ℤ, (q ^ 3) ^ ((2 * r + 1) * (3 * (2 * r + 1) + 1) / 2) := by
    rw [← ((Equiv.neg ℤ).trans (Equiv.addRight (-1 : ℤ))).tsum_eq
      (f := fun r : ℤ ↦ (q ^ 3) ^ ((2 * r + 1) * (3 * (2 * r + 1) + 1) / 2))]
    refine tsum_congr fun m ↦ ?_
    simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight, ← sub_eq_add_neg]
    have hexp : (2 * (-m - 1) + 1) * (3 * (2 * (-m - 1) + 1) + 1) / 2 =
        6 * m ^ 2 + 5 * m + 1 := by
      have h2 := two_mul_pentagonal_div (2 * (-m - 1) + 1)
      have halg : 3 * (2 * (-m - 1) + 1) ^ 2 + (2 * (-m - 1) + 1) =
          2 * (6 * m ^ 2 + 5 * m + 1) := by ring
      linarith
    rw [hexp, ← zpow_natCast q 3, ← zpow_mul]
    congr 1; push_cast; ring
  have hsum_pent : Summable fun r : ℤ ↦ (q ^ 3) ^ (r * (3 * r + 1) / 2) := by
    refine Summable.of_norm ?_
    have hq_pos : 0 < ‖q ^ 3‖ := norm_pos_iff.mpr hq3_0
    have hgeo := summable_geometric_of_lt_one (norm_nonneg (q ^ 3)) hq3
    refine summable_int_iff_summable_nat_and_neg.mpr
      ⟨hgeo.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_,
       (hgeo.mul_left ‖q ^ 3‖⁻¹).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_⟩
    · rw [norm_zpow, ← zpow_natCast ‖q ^ 3‖ n]
      refine zpow_le_zpow_right_of_le_one₀ hq_pos hq3.le ?_
      have h2 := two_mul_pentagonal_div (n : ℤ)
      nlinarith
    · rw [norm_zpow, ← zpow_neg_one, ← zpow_natCast ‖q ^ 3‖ n, ← zpow_add₀ hq_pos.ne']
      refine zpow_le_zpow_right_of_le_one₀ hq_pos hq3.le ?_
      have h2 := two_mul_pentagonal_div (-(n : ℤ))
      nlinarith
  have hP0 : (∑' m : ℤ, q ^ (2 * (m * 3) ^ 2 + m * 3)) +
      (∑' m : ℤ, q ^ (2 * (m * 3 + 1) ^ 2 + (m * 3 + 1))) =
      eulerProd (q ^ 6) * eulerProd (q ^ 9) ^ 2 / (eulerProd (q ^ 18) * eulerProd (q ^ 3)) := by
    rw [hs0, hs1]
    have h2 := TauCeti.tsum_int_eq_sum_fin_tsum hsum_pent 2
    rw [Fin.sum_univ_two] at h2
    simp only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_one, Nat.cast_one] at h2
    have h2' : (∑' n : ℤ, (q ^ 3) ^ (n * (3 * n + 1) / 2)) =
        (∑' r : ℤ, (q ^ 3) ^ ((2 * r) * (3 * (2 * r) + 1) / 2)) +
          ∑' r : ℤ, (q ^ 3) ^ ((2 * r + 1) * (3 * (2 * r + 1) + 1) / 2) := by
      rw [h2]
      congr 1 <;> refine tsum_congr fun r ↦ ?_ <;> (congr 2; ring)
    rw [← h2', tsum_pentagonal_unsigned hq3_0 hq3,
      show (q ^ 3) ^ 2 = q ^ 6 by ring, show (q ^ 3) ^ 3 = q ^ 9 by ring,
      show (q ^ 3) ^ 6 = q ^ 18 by ring]
  have hP1 : (∑' m : ℤ, q ^ (2 * (m * 3 + 2) ^ 2 + (m * 3 + 2))) =
      q * (eulerProd (q ^ 18) ^ 2 / eulerProd (q ^ 9)) := by
    rw [← (Equiv.addRight (-1 : ℤ)).tsum_eq]
    have hcongr : (∑' m : ℤ,
        q ^ (2 * ((m + -1) * 3 + 2) ^ 2 + ((m + -1) * 3 + 2))) =
        ∑' m : ℤ, q * (q ^ 3) ^ (6 * m ^ 2 - 3 * m) := by
      refine tsum_congr fun m ↦ ?_
      nth_rw 2 [← zpow_one q]
      rw [← zpow_natCast q 3, ← zpow_mul, ← zpow_add₀ hq0]
      congr 1; push_cast; ring
    rw [show (∑' m : ℤ, q ^ (2 * ((Equiv.addRight (-1 : ℤ)) m * 3 + 2) ^ 2 +
          ((Equiv.addRight (-1 : ℤ)) m * 3 + 2))) =
        ∑' m : ℤ, q ^ (2 * ((m + -1) * 3 + 2) ^ 2 + ((m + -1) * 3 + 2)) from rfl,
      hcongr, tsum_mul_left, tsum_quad_six_sub_three hq3_0 hq3,
      show (q ^ 3) ^ 6 = q ^ 18 by ring, show (q ^ 3) ^ 3 = q ^ 9 by ring]
  rw [← tsum_triangular_two_quad hq0 hq, hsplit3, hP0, hP1]

/-! ### 2. $3$-Dissection of the Eta-Quotient (Lemma 3.2) -/

/-- $3$-dissection of the eta-quotient (`lem:eta3diss`, Section 3.3): for $0 < \lVert q \rVert < 1$,
$\frac{E(q)^2 E(q^4)^2}{E(q^2)^2 E(q^6)} = e_0(q^3) - 2 q e_1(q^3) + q^2 e_2(q^3)$. -/
theorem eta_quotient_three_dissection {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    eulerProd q ^ 2 * eulerProd (q ^ 4) ^ 2 / (eulerProd (q ^ 2) ^ 2 * eulerProd (q ^ 6)) =
      etaQuotientDissectE0 (q ^ 3) - 2 * q * etaQuotientDissectE1 (q ^ 3) +
        q ^ 2 * etaQuotientDissectE2 (q ^ 3) := by
  have hneg_tri := triangular_three_dissection (neg_ne_zero.mpr hq0) (by simpa using hq)
  have hq_sq : (-q) ^ 2 = q ^ 2 := by ring
  have hq_3 : (-q) ^ 3 = -q ^ 3 := by ring
  have hq_6 : (-q) ^ 6 = q ^ 6 := by ring
  have hq_9 : (-q) ^ 9 = -q ^ 9 := by ring
  have hq_18 : (-q) ^ 18 = q ^ 18 := by ring
  rw [hq_sq, hq_3, hq_6, hq_9, hq_18] at hneg_tri
  have hneg1 := eulerProd_neg_eq hq
  have hneg3 := eulerProd_neg_eq (norm_pow_lt_one_pos hq 3)
  have hneg9 := eulerProd_neg_eq (norm_pow_lt_one_pos hq 9)
  have hpow12 : (q ^ 3) ^ 4 = q ^ 12 := by ring
  have hpow6 : (q ^ 3) ^ 2 = q ^ 6 := by ring
  have hpow36 : (q ^ 9) ^ 4 = q ^ 36 := by ring
  have hpow18 : (q ^ 9) ^ 2 = q ^ 18 := by ring
  rw [hpow12, hpow6] at hneg3
  rw [hpow36, hpow18] at hneg9
  rw [hneg1, hneg3, hneg9] at hneg_tri
  have hne1 := eulerProd_ne_zero hq
  have hne2 := eulerProd_ne_zero (norm_pow_lt_one_pos hq 2)
  have hne3 := eulerProd_ne_zero (norm_pow_lt_one_pos hq 3)
  have hne4 := eulerProd_ne_zero (norm_pow_lt_one_pos hq 4)
  have hne6 := eulerProd_ne_zero (norm_pow_lt_one_pos hq 6)
  have hne9 := eulerProd_ne_zero (norm_pow_lt_one_pos hq 9)
  have hne12 := eulerProd_ne_zero (norm_pow_lt_one_pos hq 12)
  have hne18 := eulerProd_ne_zero (norm_pow_lt_one_pos hq 18)
  have hne36 := eulerProd_ne_zero (norm_pow_lt_one_pos hq 36)
  have hdelta :
      eulerProd (q ^ 2) ^ 2 / (eulerProd (q ^ 2) ^ 3 / (eulerProd q * eulerProd (q ^ 4))) =
        eulerProd q * eulerProd (q ^ 4) / eulerProd (q ^ 2) := by
    field_simp [hne1, hne2, hne4]
  rw [hdelta] at hneg_tri
  have hsq := congrArg (fun x : ℂ ↦ x ^ 2 / eulerProd (q ^ 6)) hneg_tri
  rw [etaQuotientDissectE0_def, etaQuotientDissectE1_def, etaQuotientDissectE2_def,
    show (q ^ 3) ^ 6 = q ^ 18 by ring, show (q ^ 3) ^ 4 = q ^ 12 by ring,
    show (q ^ 3) ^ 12 = q ^ 36 by ring, show (q ^ 3) ^ 3 = q ^ 9 by ring,
    show (q ^ 3) ^ 2 = q ^ 6 by ring]
  field_simp [hne1, hne2, hne3, hne4, hne6, hne9, hne12, hne18, hne36] at hsq ⊢
  linear_combination hsq

/-! ### 3. $3$-Dissection of the Appell–Lerch Sum (Lemma 3.3, Parts (i)–(v)) -/

private lemma exists_lower_bound_one_add_zpow_lin {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (a b : ℤ) (ha : a ≠ 0) (hq_ne : ∀ n : ℤ, q ^ (a * n + b) ≠ -1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℤ, δ ≤ ‖1 + q ^ (a * n + b)‖ := by
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have ha_abs : 0 < a.natAbs := Int.natAbs_pos.mpr ha
  have hqa : ‖q‖ ^ a.natAbs < 1 := pow_lt_one₀ (norm_nonneg q) hq ha_abs.ne'
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).const_mul (‖q‖ ^ b)))
    (1 / 2) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).const_mul (‖q‖ ^ (-b))))
    (1 / 2) (by norm_num)
  let M : ℕ := max N₁ N₂ + b.natAbs + 1
  let F : Finset ℤ := Finset.Icc (-(M : ℤ)) M
  have hF_ne : F.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let m : ℝ := F.inf' hF_ne fun n ↦ ‖1 + q ^ (a * n + b)‖
  have hm : 0 < m := (Finset.lt_inf'_iff hF_ne).mpr fun n _ ↦
    norm_pos_iff.mpr fun hzero ↦ hq_ne n (eq_neg_of_add_eq_zero_right hzero)
  refine ⟨min (1 / 2) m, lt_min (by norm_num) hm, fun n ↦ ?_⟩
  by_cases hn : n ∈ F
  · exact (min_le_right _ _).trans (Finset.inf'_le _ hn)
  · refine (min_le_left _ _).trans ?_
    simp only [F, Finset.mem_Icc, not_and_or, not_le] at hn
    have hM1 : N₁ ≤ M := by dsimp only [M]; omega
    have hM2 : N₂ ≤ M := by dsimp only [M]; omega
    have hM_lt : (M : ℤ) < |n| := by
      rcases hn with hlt | hgt
      · rw [abs_of_neg (by omega)]; omega
      · rw [abs_of_nonneg (by omega)]; omega
    have han_abs : (M : ℤ) < |a * n| := by
      have h1 : (a.natAbs : ℤ) ≥ 1 := by exact_mod_cast ha_abs
      have h3 : (M : ℤ) < (a.natAbs : ℤ) * |n| := by nlinarith
      rw [abs_mul, ← Int.natCast_natAbs a]
      exact h3
    have hb_abs : -|b| ≤ b ∧ b ≤ |b| := ⟨neg_abs_le b, le_abs_self b⟩
    have hb_nat : |b| = (b.natAbs : ℤ) := (Int.natCast_natAbs b).symm
    rcases le_or_gt 0 (a * n + b) with hexp | hexp
    · have han_pos : 0 ≤ a * n := by
        by_contra hlt
        push Not at hlt
        rw [abs_of_neg hlt] at han_abs
        dsimp only [M] at han_abs; omega
      have han : (N₁ : ℤ) ≤ a * n := by
        rw [abs_of_nonneg han_pos] at han_abs
        dsimp only [M] at han_abs; omega
      have h := hN₁ N₁ le_rfl
      rw [Real.dist_eq, abs_lt] at h
      have hnorm : ‖q ^ (a * n + b)‖ < 1 / 2 := by
        rw [norm_zpow, zpow_add₀ hq_pos.ne']
        calc ‖q‖ ^ (a * n) * ‖q‖ ^ b = ‖q‖ ^ b * ‖q‖ ^ (a * n) := mul_comm _ _
          _ ≤ ‖q‖ ^ b * ‖q‖ ^ (N₁ : ℤ) :=
              mul_le_mul_of_nonneg_left (zpow_le_zpow_right_of_le_one₀ hq_pos hq.le han)
                (by positivity)
          _ < 1 / 2 := by rw [zpow_natCast]; linarith
      calc (1 / 2 : ℝ) ≤ ‖(1 : ℂ)‖ - ‖-q ^ (a * n + b)‖ := by
            rw [norm_neg, norm_one]; linarith
        _ ≤ ‖(1 : ℂ) - (-q ^ (a * n + b))‖ := norm_sub_norm_le _ _
        _ = ‖1 + q ^ (a * n + b)‖ := by ring_nf
    · have han_neg : a * n < 0 := by
        by_contra hge
        push Not at hge
        rw [abs_of_nonneg hge] at han_abs
        dsimp only [M] at han_abs; omega
      have hk : (N₂ : ℤ) ≤ -(a * n) := by
        rw [abs_of_neg han_neg] at han_abs
        dsimp only [M] at han_abs; omega
      have h := hN₂ N₂ le_rfl
      rw [Real.dist_eq, abs_lt] at h
      have hinv_norm : ‖(q ^ (a * n + b))⁻¹‖ < 1 / 2 := by
        rw [norm_inv, norm_zpow, ← zpow_neg, show -(a * n + b) = -b + -(a * n) by ring,
          zpow_add₀ hq_pos.ne']
        calc ‖q‖ ^ (-b) * ‖q‖ ^ (-(a * n))
            ≤ ‖q‖ ^ (-b) * ‖q‖ ^ (N₂ : ℤ) :=
              mul_le_mul_of_nonneg_left (zpow_le_zpow_right_of_le_one₀ hq_pos hq.le hk)
                (by positivity)
          _ < 1 / 2 := by rw [zpow_natCast]; linarith
      have hpos : 0 < ‖q ^ (a * n + b)‖ := norm_pos_iff.mpr (zpow_ne_zero _ hq0)
      have hgt2 : 2 < ‖q ^ (a * n + b)‖ := by
        rw [norm_inv, inv_lt_comm₀ hpos (by norm_num : (0 : ℝ) < 1 / 2)] at hinv_norm
        linarith
      calc (1 / 2 : ℝ) ≤ ‖q ^ (a * n + b)‖ - ‖(-1 : ℂ)‖ := by
            rw [norm_neg, norm_one]; linarith
        _ ≤ ‖q ^ (a * n + b) - (-1 : ℂ)‖ := norm_sub_norm_le _ _
        _ = ‖1 + q ^ (a * n + b)‖ := by ring_nf

private lemma summable_appell_quad {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (a b c d e : ℤ) (ha : 0 < a) (hd : d ≠ 0) (hq_ne : ∀ n : ℤ, q ^ (d * n + e) ≠ -1) :
    Summable fun n : ℤ ↦ (-1 : ℂ) ^ n * q ^ (a * n ^ 2 + b * n + c) / (1 + q ^ (d * n + e)) := by
  obtain ⟨δ, hδ, hlow⟩ := exists_lower_bound_one_add_zpow_lin hq0 hq d e hd hq_ne
  refine ((summable_quad_pos hq0 hq (a := a) (b := b) (c := c) ha).norm.mul_left
    δ⁻¹).of_norm_bounded fun n ↦ ?_
  rw [norm_div, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ (hlow n)) (norm_nonneg _)

/-- $3$-way residue decomposition of the Appell–Lerch series (`lem:mudiss`, Eq. (3.11)):
for $0 < \lVert q \rVert < 1$ with $q^{2n+1} \ne -1$ for all $n \in \mathbb{Z}$,
$\sum_{n=-\infty}^{\infty} \frac{(-1)^n \zeta_3^n q^{n^2 + n}}{1 + q^{2n+1}} =
Y_0(q) + \zeta_3 Y_1(q) + \zeta_3^2 Y_2(q)$. -/
theorem appellSum_three_split {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hq_odd : ∀ n : ℤ, q ^ (2 * n + 1) ≠ -1) :
    (∑' n : ℤ, (-1 : ℂ) ^ n * (rootOfUnity 3) ^ n * q ^ (n ^ 2 + n) / (1 + q ^ (2 * n + 1))) =
      appellSumY 0 q + rootOfUnity 3 * appellSumY 1 q + rootOfUnity 3 ^ 2 * appellSumY 2 q := by
  have hsum : Summable fun n : ℤ ↦
      (-1 : ℂ) ^ n * (rootOfUnity 3) ^ n * q ^ (n ^ 2 + n) / (1 + q ^ (2 * n + 1)) := by
    have hsum0 := summable_appell_quad hq0 hq 1 1 0 2 1 one_pos (by norm_num) hq_odd
    refine hsum0.norm.of_norm_bounded fun n ↦ ?_
    simp only [norm_div, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, add_zero]
    have hzeta_norm : ‖rootOfUnity 3‖ = 1 := by
      rw [rootOfUnity_def, Complex.norm_exp]
      simp [mul_assoc]
    rw [hzeta_norm, one_zpow, one_mul]
  have hzeta3 : rootOfUnity 3 ^ 3 = 1 := by
    rw [rootOfUnity_def, ← Complex.exp_nat_mul]
    push_cast
    rw [show (3 : ℂ) * (2 * π * I / 3) = 2 * π * I by ring, Complex.exp_two_pi_mul_I]
  have hsplit := TauCeti.tsum_int_eq_sum_fin_tsum hsum 3
  rw [Fin.sum_univ_three] at hsplit
  simp only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_one, Nat.cast_one,
    Fin.val_two, Nat.cast_ofNat] at hsplit
  have hterm_j : ∀ j : ℤ,
      (∑' m : ℤ, (-1 : ℂ) ^ (m * 3 + j) * (rootOfUnity 3) ^ (m * 3 + j) *
        q ^ ((m * 3 + j) ^ 2 + (m * 3 + j)) / (1 + q ^ (2 * (m * 3 + j) + 1))) =
      (rootOfUnity 3) ^ j * appellSumY j q := by
    intro j
    rw [appellSumY_def, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hz_pow : (rootOfUnity 3) ^ (m * 3 + j) = (rootOfUnity 3) ^ j := by
      rw [zpow_add₀ (by rw [rootOfUnity_def]; exact Complex.exp_ne_zero _),
        show m * 3 = (3 : ℕ) * m by ring, zpow_mul, zpow_natCast, hzeta3, one_zpow, one_mul]
    simp only [appellSumTerm_def]
    rw [hz_pow, show m * 3 = 3 * m by ring]
    ring
  have h0' := hterm_j 0; simp only [add_zero, zpow_zero, one_mul] at h0'
  have h1' := hterm_j 1; simp only [zpow_one] at h1'
  have h2' := hterm_j 2; simp only [zpow_two] at h2'
  rw [hsplit, h0', h1', h2']
  ring

/-- $3$-dissection of $Y_0(q)$ (`lem:mudiss`, Eq. (3.12)):
$Y_0(q) = Y_{00}(q^3) + q Y_{01}(q^3) + q^2 Y_{02}(q^3)$. -/
theorem appellSumY0_three_dissection {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hq6 : ∀ n : ℤ, q ^ (6 * n + 1) ≠ -1) :
    appellSumY 0 q =
      appellSumY00 (q ^ 3) + q * appellSumY01 (q ^ 3) + q ^ 2 * appellSumY02 (q ^ 3) := by
  have hq3_0 : q ^ 3 ≠ 0 := pow_ne_zero 3 hq0
  have hq3 : ‖q ^ 3‖ < 1 := norm_pow_lt_one_pos hq 3
  have hq18 : ∀ n : ℤ, (q ^ 3) ^ (6 * n + 1) ≠ -1 := fun n h ↦ by
    have hnorm := congrArg norm h
    rw [norm_neg, norm_one, norm_zpow, norm_pow, ← zpow_natCast ‖q‖ 3, ← zpow_mul] at hnorm
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · have hgt : ‖q‖ ^ (0 : ℤ) < ‖q‖ ^ ((3 : ℤ) * (6 * n + 1)) :=
        (zpow_lt_zpow_iff_right_of_lt_one₀ (norm_pos_iff.mpr hq0) hq).mpr (by omega)
      rw [zpow_zero] at hgt; push_cast at hnorm; linarith
    · rw [mul_zero, zero_add, mul_one, zpow_natCast] at hnorm
      have hlt : ‖q‖ ^ 3 < 1 := pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
      linarith
    · have hlt : ‖q‖ ^ ((3 : ℤ) * (6 * n + 1)) < ‖q‖ ^ (0 : ℤ) :=
        (zpow_lt_zpow_iff_right_of_lt_one₀ (norm_pos_iff.mpr hq0) hq).mpr (by omega)
      rw [zpow_zero] at hlt; push_cast at hnorm; linarith
  have hs00 : Summable fun n : ℤ ↦
      (-1 : ℂ) ^ n * (q ^ 3) ^ (3 * n ^ 2 + n) / (1 + (q ^ 3) ^ (6 * n + 1)) := by
    simpa only [one_mul, add_zero] using summable_appell_quad hq3_0 hq3 3 1 0 6 1
      (by norm_num) (by norm_num) hq18
  have hs01 : Summable fun n : ℤ ↦
      q * -((-1 : ℂ) ^ n * (q ^ 3) ^ (3 * n ^ 2 + 3 * n) / (1 + (q ^ 3) ^ (6 * n + 1))) := by
    refine ((summable_appell_quad hq3_0 hq3 3 3 0 6 1
      (by norm_num) (by norm_num) hq18).neg.mul_left q).congr fun n ↦ ?_
    simp only [add_zero]
  have hs02 : Summable fun n : ℤ ↦
      q ^ 2 * ((-1 : ℂ) ^ n * (q ^ 3) ^ (3 * n ^ 2 + 5 * n) / (1 + (q ^ 3) ^ (6 * n + 1))) := by
    refine ((summable_appell_quad hq3_0 hq3 3 5 0 6 1
      (by norm_num) (by norm_num) hq18).mul_left (q ^ 2)).congr fun n ↦ ?_
    simp only [add_zero]
  rw [appellSumY_def, appellSumY00_def, appellSumY01_def, appellSumY02_def,
    ← tsum_neg, ← tsum_mul_left, ← tsum_mul_left, ← hs00.tsum_add hs01,
    ← (hs00.add hs01).tsum_add hs02]
  refine tsum_congr fun n ↦ ?_
  simp only [appellSumTerm_def, add_zero]
  have hsign : (-1 : ℂ) ^ (3 * n) = (-1 : ℂ) ^ n := by
    rw [zpow_mul, show (-1 : ℂ) ^ (3 : ℤ) = -1 by norm_num]
  have h1 : 1 + q ^ (6 * n + 1) ≠ 0 := fun h ↦ hq6 n (eq_neg_of_add_eq_zero_right h)
  have h2 : 1 + (q ^ 3) ^ (6 * n + 1) ≠ 0 := fun h ↦ hq18 n (eq_neg_of_add_eq_zero_right h)
  have hident : (1 + q ^ (6 * n + 1)) * (1 - q ^ (6 * n + 1) + q ^ (12 * n + 2)) =
      1 + q ^ (18 * n + 3) := by
    have ha : q ^ (12 * n + 2) = q ^ (6 * n + 1) * q ^ (6 * n + 1) := by
      rw [← zpow_add₀ hq0]; congr 1; ring
    have hb : q ^ (18 * n + 3) = q ^ (6 * n + 1) * (q ^ (6 * n + 1) * q ^ (6 * n + 1)) := by
      rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; ring
    rw [ha, hb]; ring
  have hp_den : q ^ (2 * (3 * n) + 1) = q ^ (6 * n + 1) := by congr 1; ring
  have hp0 : (q ^ 3) ^ (3 * n ^ 2 + n) = q ^ (9 * n ^ 2 + 3 * n) := by
    rw [← zpow_natCast q 3, ← zpow_mul]; congr 1; push_cast; ring
  have hp1 : q * (q ^ 3) ^ (3 * n ^ 2 + 3 * n) = q ^ (9 * n ^ 2 + 3 * n) * q ^ (6 * n + 1) := by
    nth_rw 1 [← zpow_one q]
    rw [← zpow_natCast q 3, ← zpow_mul, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
    congr 1; push_cast; ring
  have hp2 : q ^ 2 * (q ^ 3) ^ (3 * n ^ 2 + 5 * n) =
      q ^ (9 * n ^ 2 + 3 * n) * q ^ (12 * n + 2) := by
    rw [← zpow_natCast q 2, ← zpow_natCast q 3, ← zpow_mul, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
    congr 1; push_cast; ring
  have hp3 : q ^ ((3 * n) ^ 2 + 3 * n) = q ^ (9 * n ^ 2 + 3 * n) := by congr 1; ring
  have hp6 : (q ^ 3) ^ (6 * n + 1) = q ^ (18 * n + 3) := by
    rw [← zpow_natCast q 3, ← zpow_mul]; congr 1; push_cast; ring
  rw [hp6] at h2
  rw [hsign, hp_den, hp0, hp3, hp6]
  have hterm1 : q * -((-1 : ℂ) ^ n * (q ^ 3) ^ (3 * n ^ 2 + 3 * n) / (1 + q ^ (18 * n + 3))) =
      -((-1 : ℂ) ^ n * (q ^ (9 * n ^ 2 + 3 * n) * q ^ (6 * n + 1)) / (1 + q ^ (18 * n + 3))) := by
    rw [← hp1]; ring
  have hterm2 : q ^ 2 * ((-1 : ℂ) ^ n * (q ^ 3) ^ (3 * n ^ 2 + 5 * n) / (1 + q ^ (18 * n + 3))) =
      (-1 : ℂ) ^ n * (q ^ (9 * n ^ 2 + 3 * n) * q ^ (12 * n + 2)) / (1 + q ^ (18 * n + 3)) := by
    rw [← hp2]; ring
  rw [hterm1, hterm2]
  field_simp [h1, h2]
  rw [← hident]
  ring

/-- $3$-dissection of $Y_1(q)$ (`lem:mudiss`, Eq. (3.12) & part (iv)):
$Y_1(q) = Y_{10}(q^3) + q Y_{11}(q^3) + q^2 Y_{12}(q^3)$. -/
theorem appellSumY1_three_dissection {q : ℂ} (hq0 : q ≠ 0) :
    appellSumY 1 q =
      appellSumY10 (q ^ 3) + q * appellSumY11 (q ^ 3) + q ^ 2 * appellSumY12 (q ^ 3) := by
  rw [appellSumY_def, appellSumY10_def, appellSumY11_def, appellSumY12_def,
    mul_zero, add_zero, zero_add, ← tsum_neg, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp only [appellSumTerm_def]
  have hsign : (-1 : ℂ) ^ (3 * n + 1) = -((-1 : ℂ) ^ n) := by
    rw [zpow_add₀ (by norm_num), zpow_mul, show (-1 : ℂ) ^ (3 : ℤ) = -1 by norm_num, zpow_one]
    ring
  have hp1 : q ^ 2 * (q ^ 3) ^ (3 * n ^ 2 + 3 * n) = q ^ ((3 * n + 1) ^ 2 + (3 * n + 1)) := by
    rw [← zpow_natCast q 2, ← zpow_natCast q 3, ← zpow_mul, ← zpow_add₀ hq0]
    congr 1; push_cast; ring
  have hp2 : (q ^ 3) ^ (2 * n + 1) = q ^ (2 * (3 * n + 1) + 1) := by
    rw [← zpow_natCast q 3, ← zpow_mul]; congr 1; push_cast; ring
  rw [hsign, hp2]
  calc -((-1 : ℂ) ^ n) * q ^ ((3 * n + 1) ^ 2 + (3 * n + 1)) / (1 + q ^ (2 * (3 * n + 1) + 1))
      = -((-1 : ℂ) ^ n) * (q ^ 2 * (q ^ 3) ^ (3 * n ^ 2 + 3 * n)) /
          (1 + q ^ (2 * (3 * n + 1) + 1)) := by rw [hp1]
    _ = _ := by ring

/-- Lemma 3.3(i) (`lem:mudiss`): $Y_0(q) - Y_2(q) = E(q^6)$. -/
theorem appellSumY0_sub_appellSumY2 {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hq6 : ∀ n : ℤ, q ^ (6 * n + 1) ≠ -1) :
    appellSumY 0 q - appellSumY 2 q = eulerProd (q ^ 6) := by
  have hq6_0 : q ^ 6 ≠ 0 := pow_ne_zero 6 hq0
  have hq6_norm : ‖q ^ 6‖ < 1 := norm_pow_lt_one_pos hq 6
  have hs0 : Summable fun n : ℤ ↦
      (-1 : ℂ) ^ n * q ^ (9 * n ^ 2 + 3 * n) / (1 + q ^ (6 * n + 1)) := by
    simpa only [add_zero] using summable_appell_quad hq0 hq 9 3 0 6 1
      (by norm_num) (by norm_num) hq6
  have hs2 : Summable fun n : ℤ ↦
      -((-1 : ℂ) ^ n * q ^ (9 * n ^ 2 + 9 * n + 1) / (1 + q ^ (6 * n + 1))) :=
    (summable_appell_quad hq0 hq 9 9 1 6 1 (by norm_num) (by norm_num) hq6).neg
  have hY0 : appellSumY 0 q =
      ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (9 * n ^ 2 + 3 * n) / (1 + q ^ (6 * n + 1)) := by
    rw [appellSumY_def]
    refine tsum_congr fun n ↦ ?_
    simp only [appellSumTerm_def, add_zero]
    have hsign : (-1 : ℂ) ^ (3 * n) = (-1 : ℂ) ^ n := by
      rw [zpow_mul, show (-1 : ℂ) ^ (3 : ℤ) = -1 by norm_num]
    have he1 : (3 * n) ^ 2 + 3 * n = 9 * n ^ 2 + 3 * n := by ring
    have he2 : 2 * (3 * n) + 1 = 6 * n + 1 := by ring
    rw [hsign, he1, he2]
  have hY2 : appellSumY 2 q =
      ∑' n : ℤ, -((-1 : ℂ) ^ n * q ^ (9 * n ^ 2 + 9 * n + 1) / (1 + q ^ (6 * n + 1))) := by
    rw [appellSumY_def, ← ((Equiv.neg ℤ).trans (Equiv.addRight (-1 : ℤ))).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight, ← sub_eq_add_neg,
      appellSumTerm_def]
    have hsign : (-1 : ℂ) ^ (3 * (-n - 1) + 2) = -((-1 : ℂ) ^ n) := by
      have hexp : 3 * (-n - 1) + 2 = -(3 * n) + -1 := by ring
      rw [hexp, zpow_add₀ (by norm_num), zpow_neg_one, zpow_neg, zpow_mul,
        show (-1 : ℂ) ^ (3 : ℤ) = -1 by norm_num]
      have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
        rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul, zpow_two]; norm_num
      have hinv : ((-1 : ℂ) ^ n)⁻¹ = (-1 : ℂ) ^ n := inv_eq_of_mul_eq_one_right hsq
      rw [hinv]; ring
    have hnum : q ^ ((3 * (-n - 1) + 2) ^ 2 + (3 * (-n - 1) + 2)) = q ^ (9 * n ^ 2 + 3 * n) := by
      congr 1; ring
    have hden : q ^ (2 * (3 * (-n - 1) + 2) + 1) = (q ^ (6 * n + 1))⁻¹ := by
      rw [← zpow_neg]; congr 1; ring
    have hq_ne : q ^ (6 * n + 1) ≠ 0 := zpow_ne_zero _ hq0
    have h1_ne : 1 + q ^ (6 * n + 1) ≠ 0 := fun h ↦ hq6 n (eq_neg_of_add_eq_zero_right h)
    have hden_eq : 1 + (q ^ (6 * n + 1))⁻¹ = (1 + q ^ (6 * n + 1)) / q ^ (6 * n + 1) := by
      field_simp [hq_ne]; ring
    have hmul : q ^ (9 * n ^ 2 + 3 * n) * q ^ (6 * n + 1) = q ^ (9 * n ^ 2 + 9 * n + 1) := by
      rw [← zpow_add₀ hq0]; congr 1; ring
    rw [hsign, hnum, hden, hden_eq, div_div_eq_mul_div]
    calc -((-1 : ℂ) ^ n) * q ^ (9 * n ^ 2 + 3 * n) * q ^ (6 * n + 1) / (1 + q ^ (6 * n + 1))
        = -((-1 : ℂ) ^ n * (q ^ (9 * n ^ 2 + 3 * n) * q ^ (6 * n + 1)) /
            (1 + q ^ (6 * n + 1))) := by ring
      _ = -((-1 : ℂ) ^ n * q ^ (9 * n ^ 2 + 9 * n + 1) / (1 + q ^ (6 * n + 1))) := by rw [hmul]
  rw [hY0, hY2, sub_eq_add_neg, ← tsum_neg, ← hs0.tsum_add hs2.neg]
  have hcongr : (∑' n : ℤ,
      ((-1 : ℂ) ^ n * q ^ (9 * n ^ 2 + 3 * n) / (1 + q ^ (6 * n + 1)) +
        -(-((-1 : ℂ) ^ n * q ^ (9 * n ^ 2 + 9 * n + 1) / (1 + q ^ (6 * n + 1)))))) =
      ∑' n : ℤ, (-1 : ℂ) ^ n * (q ^ 6) ^ (n * (3 * n + 1) / 2) := by
    refine tsum_congr fun n ↦ ?_
    have h1_ne : 1 + q ^ (6 * n + 1) ≠ 0 := fun h ↦ hq6 n (eq_neg_of_add_eq_zero_right h)
    have hexp : ((6 : ℕ) : ℤ) * (n * (3 * n + 1) / 2) = 9 * n ^ 2 + 3 * n := by
      have h2 := two_mul_pentagonal_div n
      push_cast; linarith
    have hmul : q ^ (9 * n ^ 2 + 3 * n) * q ^ (6 * n + 1) = q ^ (9 * n ^ 2 + 9 * n + 1) := by
      rw [← zpow_add₀ hq0]; congr 1; ring
    rw [← zpow_natCast q 6, ← zpow_mul, hexp, ← hmul, neg_neg]
    field_simp [h1_ne]
  rw [hcongr, tsum_pentagonal_alternating hq6_0 hq6_norm]

/-- Lemma 3.3(ii) (`lem:mudiss`): $Y_{00}(q) / E(q^2) = \frac{1}{2}(e_0(q) + 1)$. -/
theorem appellSumY00_div_eulerProd {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hq6 : ∀ n : ℤ, q ^ (6 * n + 1) ≠ -1) :
    appellSumY00 q / eulerProd (q ^ 2) = (1 / 2) * (etaQuotientDissectE0 q + 1) := by
  have hq2_0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hq3_0 : q ^ 3 ≠ 0 := pow_ne_zero 3 hq0
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_pos hq 2
  have hq3 : ‖q ^ 3‖ < 1 := norm_pow_lt_one_pos hq 3
  have hq6_norm : ‖q ^ 6‖ < 1 := norm_pow_lt_one_pos hq 6
  have hne1 := eulerProd_ne_zero hq
  have hne2 := eulerProd_ne_zero hq2
  have hne3 := eulerProd_ne_zero hq3
  have hne4 := eulerProd_ne_zero (norm_pow_lt_one_pos hq 4)
  have hne6 := eulerProd_ne_zero hq6_norm
  have hne12 := eulerProd_ne_zero (norm_pow_lt_one_pos hq 12)
  have htid := theta_quotient_identity hq3_0 hq3 hq0 fun n h ↦ hq6 n (by
    nth_rw 1 [← zpow_one q] at h
    rw [← zpow_natCast q 3, ← zpow_mul, ← zpow_add₀ hq0] at h
    convert h using 2; push_cast; ring)
  have hprod1 : jacobiThetaProd q (q ^ 6) =
      eulerProd q * eulerProd (q ^ 6) ^ 2 / (eulerProd (q ^ 2) * eulerProd (q ^ 3)) := by
    have hs := qPochhammerInf_three_split (a := q) (Q := q ^ 2) hq2
    rw [show q * q ^ 2 = q ^ 3 by ring, show q * (q ^ 2) ^ 2 = q ^ 5 by ring,
      show (q ^ 2) ^ 3 = q ^ 6 by ring] at hs
    have hq12 : TauCeti.qPochhammerInf q (q ^ 2) = eulerProd q / eulerProd (q ^ 2) := by
      have hsp := QCalculus.qPochhammerInf_eq_mul_even_odd q hq
      rw [show q * q = q ^ 2 by ring, ← eulerProd_def q, ← eulerProd_def (q ^ 2)] at hsp
      field_simp [hne2] at hsp ⊢
      exact hsp.symm
    have h36 : TauCeti.qPochhammerInf (q ^ 3) (q ^ 6) = eulerProd (q ^ 3) / eulerProd (q ^ 6) := by
      have hsp := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 3) hq3
      rw [show q ^ 3 * q ^ 3 = q ^ 6 by ring, show (q ^ 3) ^ 2 = q ^ 6 by ring,
        ← eulerProd_def (q ^ 3), ← eulerProd_def (q ^ 6)] at hsp
      field_simp [hne6] at hsp ⊢
      exact hsp.symm
    have hq_inv : q⁻¹ * q ^ 6 = q ^ 5 := by field_simp [hq0]
    rw [jacobiThetaProd_def, hq_inv]
    rw [hq12, h36] at hs
    have h15 : TauCeti.qPochhammerInf q (q ^ 6) * TauCeti.qPochhammerInf (q ^ 5) (q ^ 6) =
        eulerProd q * eulerProd (q ^ 6) / (eulerProd (q ^ 2) * eulerProd (q ^ 3)) := by
      field_simp [hne1, hne2, hne3, hne6] at hs ⊢
      linear_combination -hs
    calc TauCeti.qPochhammerInf q (q ^ 6) * TauCeti.qPochhammerInf (q ^ 5) (q ^ 6) *
          eulerProd (q ^ 6)
        = (eulerProd q * eulerProd (q ^ 6) / (eulerProd (q ^ 2) * eulerProd (q ^ 3))) *
            eulerProd (q ^ 6) := by rw [h15]
      _ = _ := by field_simp [hne2, hne3]
  have hprod2 : jacobiThetaProd (-q ^ 4) (q ^ 6) =
      eulerProd (q ^ 4) * eulerProd (q ^ 6) ^ 2 / (eulerProd (q ^ 2) * eulerProd (q ^ 12)) := by
    have hs := qPochhammerInf_three_split (a := -q ^ 2) (Q := q ^ 2) hq2
    rw [show -q ^ 2 * q ^ 2 = -q ^ 4 by ring, show -q ^ 2 * (q ^ 2) ^ 2 = -q ^ 6 by ring,
      show (q ^ 2) ^ 3 = q ^ 6 by ring, qPochhammerInf_neg_self_eq_div hq2,
      qPochhammerInf_neg_self_eq_div hq6_norm, show (q ^ 2) ^ 2 = q ^ 4 by ring,
      show (q ^ 6) ^ 2 = q ^ 12 by ring] at hs
    have hq_inv : (-q ^ 4)⁻¹ * q ^ 6 = -q ^ 2 := by field_simp [pow_ne_zero 4 hq0]
    rw [jacobiThetaProd_def, hq_inv]
    have h24 : TauCeti.qPochhammerInf (-q ^ 4) (q ^ 6) * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 6) =
        eulerProd (q ^ 4) * eulerProd (q ^ 6) / (eulerProd (q ^ 2) * eulerProd (q ^ 12)) := by
      field_simp [hne2, hne4, hne6, hne12] at hs ⊢
      linear_combination -hs
    calc TauCeti.qPochhammerInf (-q ^ 4) (q ^ 6) * TauCeti.qPochhammerInf (-q ^ 2) (q ^ 6) *
          eulerProd (q ^ 6)
        = (eulerProd (q ^ 4) * eulerProd (q ^ 6) / (eulerProd (q ^ 2) * eulerProd (q ^ 12))) *
            eulerProd (q ^ 6) := by rw [h24]
      _ = _ := by field_simp [hne2, hne12]
  have hprod3 : thetaThree (q ^ 3) =
      eulerProd (q ^ 6) ^ 5 / (eulerProd (q ^ 3) ^ 2 * eulerProd (q ^ 12) ^ 2) := by
    rw [thetaThree_eq_jacobiThetaProd hq3, jacobiThetaProd_def,
      show (-q ^ 3)⁻¹ * (q ^ 3) ^ 2 = -q ^ 3 by field_simp [hq3_0],
      qPochhammerInf_neg_odd_eq_div hq3,
      show (q ^ 3) ^ 2 = q ^ 6 by ring, show (q ^ 3) ^ 4 = q ^ 12 by ring]
    field_simp [hne3, hne6, hne12]
  have hprod4 : jacobiThetaProd (-q) (q ^ 6) =
      eulerProd (q ^ 2) ^ 2 * eulerProd (q ^ 3) * eulerProd (q ^ 12) /
        (eulerProd q * eulerProd (q ^ 4) * eulerProd (q ^ 6)) := by
    have hs := qPochhammerInf_three_split (a := -q) (Q := q ^ 2) hq2
    have h36 : TauCeti.qPochhammerInf (-q ^ 3) (q ^ 6) =
        eulerProd (q ^ 6) ^ 2 / (eulerProd (q ^ 3) * eulerProd (q ^ 12)) := by
      have h := qPochhammerInf_neg_odd_eq_div hq3
      rw [show (q ^ 3) ^ 2 = q ^ 6 by ring, show (q ^ 3) ^ 4 = q ^ 12 by ring] at h
      exact h
    rw [show -q * q ^ 2 = -q ^ 3 by ring, show -q * (q ^ 2) ^ 2 = -q ^ 5 by ring,
      show (q ^ 2) ^ 3 = q ^ 6 by ring, qPochhammerInf_neg_odd_eq_div hq, h36] at hs
    have hq_inv : (-q)⁻¹ * q ^ 6 = -q ^ 5 := by field_simp [hq0]
    rw [jacobiThetaProd_def, hq_inv]
    have h15 : TauCeti.qPochhammerInf (-q) (q ^ 6) * TauCeti.qPochhammerInf (-q ^ 5) (q ^ 6) =
        eulerProd (q ^ 2) ^ 2 * eulerProd (q ^ 3) * eulerProd (q ^ 12) /
          (eulerProd q * eulerProd (q ^ 4) * eulerProd (q ^ 6) ^ 2) := by
      field_simp [hne1, hne2, hne3, hne4, hne6, hne12] at hs ⊢
      linear_combination -hs
    calc TauCeti.qPochhammerInf (-q) (q ^ 6) * TauCeti.qPochhammerInf (-q ^ 5) (q ^ 6) *
          eulerProd (q ^ 6)
        = (eulerProd (q ^ 2) ^ 2 * eulerProd (q ^ 3) * eulerProd (q ^ 12) /
            (eulerProd q * eulerProd (q ^ 4) * eulerProd (q ^ 6) ^ 2)) *
            eulerProd (q ^ 6) := by rw [h15]
      _ = _ := by field_simp [hne1, hne4, hne6]
  rw [show (q ^ 3) ^ 2 = q ^ 6 by ring, show -q * q ^ 3 = -q ^ 4 by ring,
    hprod1, hprod2, hprod3, hprod4] at htid
  have hrhs : (eulerProd q * eulerProd (q ^ 6) ^ 2 / (eulerProd (q ^ 2) * eulerProd (q ^ 3)) *
        (eulerProd (q ^ 4) * eulerProd (q ^ 6) ^ 2 / (eulerProd (q ^ 2) * eulerProd (q ^ 12))) *
        (eulerProd (q ^ 6) ^ 5 / (eulerProd (q ^ 3) ^ 2 * eulerProd (q ^ 12) ^ 2))) /
      (eulerProd (q ^ 2) ^ 2 * eulerProd (q ^ 3) * eulerProd (q ^ 12) /
        (eulerProd q * eulerProd (q ^ 4) * eulerProd (q ^ 6))) =
      etaQuotientDissectE0 q * eulerProd (q ^ 2) := by
    rw [etaQuotientDissectE0_def]
    field_simp [hne1, hne2, hne3, hne4, hne6, hne12]
  rw [hrhs] at htid
  have hs00 : Summable fun n : ℤ ↦
      (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + n) / (1 + q ^ (6 * n + 1)) := by
    simpa only [one_mul, add_zero] using summable_appell_quad hq0 hq 3 1 0 6 1
      (by norm_num) (by norm_num) hq6
  have hspent : Summable fun n : ℤ ↦ -((-1 : ℂ) ^ n * (q ^ 2) ^ (n * (3 * n + 1) / 2)) := by
    refine (summable_quad_pos hq0 hq (a := 3) (b := 1) (c := 0)
      (by norm_num)).norm.of_norm_bounded fun n ↦ ?_
    simp only [norm_neg, norm_mul, norm_zpow, norm_one, one_zpow, one_mul, add_zero, norm_pow]
    rw [← zpow_natCast ‖q‖ 2, ← zpow_mul, show ((2 : ℕ) : ℤ) * (n * (3 * n + 1) / 2) =
      3 * n ^ 2 + n by push_cast; exact two_mul_pentagonal_div n]
  have hdiff : 2 * appellSumY00 q - eulerProd (q ^ 2) =
      etaQuotientDissectE0 q * eulerProd (q ^ 2) := by
    rw [← htid, appellSumY00_def, ← tsum_pentagonal_alternating hq2_0 hq2, sub_eq_add_neg,
      ← tsum_neg, ← tsum_mul_left, ← (hs00.mul_left 2).tsum_add hspent]
    refine tsum_congr fun n ↦ ?_
    have hexp : ((2 : ℕ) : ℤ) * (n * (3 * n + 1) / 2) = 3 * n ^ 2 + n := by
      push_cast; exact two_mul_pentagonal_div n
    have h1_ne : 1 + q ^ (6 * n + 1) ≠ 0 := fun h ↦ hq6 n (eq_neg_of_add_eq_zero_right h)
    have hq3_sq : (q ^ 3) ^ (n ^ 2) * q ^ n = q ^ (3 * n ^ 2 + n) := by
      rw [← zpow_natCast q 3, ← zpow_mul, ← zpow_add₀ hq0]; congr 1
    have hq3_2n : q * (q ^ 3) ^ (2 * n) = q ^ (6 * n + 1) := by
      nth_rw 1 [← zpow_one q]
      rw [← zpow_natCast q 3, ← zpow_mul, ← zpow_add₀ hq0]; congr 1; push_cast; ring
    rw [← zpow_natCast q 2, ← zpow_mul, hexp, hq3_2n]
    calc 2 * ((-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + n) / (1 + q ^ (6 * n + 1))) +
          -((-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + n))
        = (-1 : ℂ) ^ n * q ^ (3 * n ^ 2 + n) * (1 - q ^ (6 * n + 1)) / (1 + q ^ (6 * n + 1)) := by
          field_simp [h1_ne]; ring
      _ = (-1 : ℂ) ^ n * ((q ^ 3) ^ (n ^ 2) * q ^ n) * (1 - q ^ (6 * n + 1)) /
            (1 + q ^ (6 * n + 1)) := by rw [hq3_sq]
      _ = _ := by ring
  field_simp [hne2]
  linear_combination hdiff

/-- Lemma 3.3(iii) (`lem:mudiss`): $Y_{01}(q) / E(q^2) = -e_1(q)$. -/
theorem appellSumY01_div_eulerProd {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hq6 : ∀ n : ℤ, q ^ (6 * n + 1) ≠ -1) :
    appellSumY01 q / eulerProd (q ^ 2) = -etaQuotientDissectE1 q := by
  have hq6_0 : q ^ 6 ≠ 0 := pow_ne_zero 6 hq0
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_pos hq 2
  have hq3 : ‖q ^ 3‖ < 1 := norm_pow_lt_one_pos hq 3
  have hq6_norm : ‖q ^ 6‖ < 1 := norm_pow_lt_one_pos hq 6
  have hne1 := eulerProd_ne_zero hq
  have hne2 := eulerProd_ne_zero hq2
  have hne3 := eulerProd_ne_zero hq3
  have hne4 := eulerProd_ne_zero (norm_pow_lt_one_pos hq 4)
  have hne6 := eulerProd_ne_zero hq6_norm
  have hne12 := eulerProd_ne_zero (norm_pow_lt_one_pos hq 12)
  have hcr := crank_generating_identity hq6_0 hq6_norm (neg_ne_zero.mpr hq0) fun n h ↦ hq6 n (by
    rw [← zpow_natCast q 6, ← zpow_mul] at h
    have hmul : q * q ^ (((6 : ℕ) : ℤ) * n) = -1 := by linear_combination -h
    nth_rw 1 [← zpow_one q] at hmul
    rw [← zpow_add₀ hq0] at hmul
    convert hmul using 2; push_cast; ring)
  have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq6_norm (-q)
  have h1q : 1 - (-q) = 1 + q := by ring
  have h1q_ne : 1 + q ≠ 0 := fun h ↦ hq6 0 (by simpa using eq_neg_of_add_eq_zero_right h)
  rw [h1q] at hshift
  have hhs := qPochhammerInf_three_split (a := -q) (Q := q ^ 2) hq2
  have h36 : TauCeti.qPochhammerInf (-q ^ 3) (q ^ 6) =
      eulerProd (q ^ 6) ^ 2 / (eulerProd (q ^ 3) * eulerProd (q ^ 12)) := by
    have h := qPochhammerInf_neg_odd_eq_div hq3
    rw [show (q ^ 3) ^ 2 = q ^ 6 by ring, show (q ^ 3) ^ 4 = q ^ 12 by ring] at h
    exact h
  rw [show -q * q ^ 2 = -q ^ 3 by ring, show -q * (q ^ 2) ^ 2 = -q ^ 5 by ring,
    show (q ^ 2) ^ 3 = q ^ 6 by ring, qPochhammerInf_neg_odd_eq_div hq, h36] at hhs
  have hinv : (-q)⁻¹ * q ^ 6 = -q ^ 5 := by field_simp [hq0]
  rw [hinv, h1q] at hcr
  have hsum_eq : (∑' n : ℤ, (-1 : ℂ) ^ n * (q ^ 6) ^ (n * (n + 1) / 2) / (1 - -q * (q ^ 6) ^ n)) =
      -appellSumY01 q := by
    rw [appellSumY01_def, neg_neg]
    refine tsum_congr fun n ↦ ?_
    have hexp : ((6 : ℕ) : ℤ) * (n * (n + 1) / 2) = 3 * n ^ 2 + 3 * n := by
      have heven : Even (n * (n + 1)) := by
        rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (k + k + 1), by ring⟩
        · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
      obtain ⟨u, hu⟩ := heven
      have h2 : n * (n + 1) = 2 * u := by linarith
      rw [h2, Int.mul_ediv_cancel_left _ (by norm_num)]
      push_cast; linarith [show n * (n + 1) = n ^ 2 + n by ring]
    have hden : 1 - -q * (q ^ 6) ^ n = 1 + q ^ (6 * n + 1) := by
      rw [neg_mul, sub_neg_eq_add, ← zpow_natCast q 6, ← zpow_mul]
      nth_rw 1 [← zpow_one q]
      rw [← zpow_add₀ hq0]
      congr 2; push_cast; ring
    rw [hden, ← zpow_natCast q 6, ← zpow_mul, hexp]
  rw [hsum_eq] at hcr
  have hprod_ne1 : TauCeti.qPochhammerInf (-q * q ^ 6) (q ^ 6) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq6_norm (by
      rw [norm_mul, norm_neg, norm_pow]
      nlinarith [norm_nonneg q, pow_lt_one₀ (norm_nonneg q) hq (by norm_num : 6 ≠ 0)])
  have hprod_ne2 : TauCeti.qPochhammerInf (-q ^ 5) (q ^ 6) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq6_norm (by
      rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num))
  have hY01_eq : -appellSumY01 q =
      eulerProd (q ^ 6) ^ 2 / (TauCeti.qPochhammerInf (-q) (q ^ 6) *
        TauCeti.qPochhammerInf (-q ^ 5) (q ^ 6)) := by
    rw [hshift]
    field_simp [hne6, h1q_ne, hprod_ne1, hprod_ne2] at hcr ⊢
    linear_combination -hcr
  have hden15 : TauCeti.qPochhammerInf (-q) (q ^ 6) * TauCeti.qPochhammerInf (-q ^ 5) (q ^ 6) =
      eulerProd (q ^ 2) ^ 2 * eulerProd (q ^ 3) * eulerProd (q ^ 12) /
        (eulerProd q * eulerProd (q ^ 4) * eulerProd (q ^ 6) ^ 2) := by
    field_simp [hne1, hne2, hne3, hne4, hne6, hne12] at hhs ⊢
    linear_combination -hhs
  rw [hden15] at hY01_eq
  rw [etaQuotientDissectE1_def]
  field_simp [hne1, hne2, hne3, hne4, hne6, hne12] at hY01_eq ⊢
  linear_combination -hY01_eq

/-- Lemma 3.3(iv) (`lem:mudiss`): $Y_{10}(q) = 0$. -/
theorem appellSumY10_eq_zero (q : ℂ) : appellSumY10 q = 0 := appellSumY10_def q

/-- Lemma 3.3(iv) (`lem:mudiss`): $Y_{11}(q) = 0$. -/
theorem appellSumY11_eq_zero (q : ℂ) : appellSumY11 q = 0 := appellSumY11_def q

/-- Lemma 3.3(v) (`lem:mudiss`): $Y_{12}(q) / E(q^2) = -\omega(-q)$. -/
theorem appellSumY12_div_eulerProd {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hq_odd : ∀ n : ℤ, q ^ (2 * n + 1) ≠ -1) :
    appellSumY12 q / eulerProd (q ^ 2) = -mockThetaOmega (-q) := by
  have hw := watson_omega_identity (neg_ne_zero.mpr hq0) (by simpa using hq) fun n h ↦ hq_odd n (by
    have hpow : (-q) ^ (2 * n + 1) = -(q ^ (2 * n + 1)) := by
      rw [neg_eq_neg_one_mul, mul_zpow]
      have hsign : (-1 : ℂ) ^ (2 * n + 1) = -1 := by
        rw [zpow_add₀ (by norm_num), zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow, zpow_one,
          one_mul]
      rw [hsign]; ring
    rw [hpow] at h
    linear_combination -h)
  have hsq : (-q) ^ 2 = q ^ 2 := by ring
  rw [hsq] at hw
  have hsum : (∑' n : ℤ, (-1 : ℂ) ^ n * (-q) ^ (3 * n * (n + 1)) / (1 - (-q) ^ (2 * n + 1))) =
      -appellSumY12 q := by
    rw [appellSumY12_def, neg_neg]
    refine tsum_congr fun n ↦ ?_
    have heven : (-q) ^ (3 * n * (n + 1)) = q ^ (3 * n ^ 2 + 3 * n) := by
      have hev : Even (n * (n + 1)) := by
        rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (k + k + 1), by ring⟩
        · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
      obtain ⟨u, hu⟩ := hev
      have h2 : 3 * n * (n + 1) = 2 * (3 * u) := by linarith
      rw [h2, zpow_mul, zpow_two, neg_mul_neg, ← zpow_two, ← zpow_mul]
      congr 1; linarith [show n * (n + 1) = n ^ 2 + n by ring]
    have hodd : (-q) ^ (2 * n + 1) = -(q ^ (2 * n + 1)) := by
      rw [neg_eq_neg_one_mul, mul_zpow]
      have hsign : (-1 : ℂ) ^ (2 * n + 1) = -1 := by
        rw [zpow_add₀ (by norm_num), zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow, zpow_one,
          one_mul]
      rw [hsign]; ring
    rw [heven, hodd]
    ring
  rw [hsum] at hw
  have hne2 := eulerProd_ne_zero (norm_pow_lt_one_pos hq 2)
  field_simp [hne2] at hw ⊢
  linear_combination hw

end Papers.arxiv_2510_21157
