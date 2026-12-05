module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Wolfdieter Lang, "On Positive Integer Descartes-Steiner Curvature Quintuplets",
   arXiv:2503.08631 (v1), https://arxiv.org/abs/2503.08631. Original paper copyright (c) 2025
   Wolfdieter Lang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2503_08631.Basic
public import Papers.arxiv_2503_08631.IndefiniteOrbits
public import Papers.arxiv_2503_08631.DefiniteForms
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Distinct-Curvature $DS$-Triples with Super-Root ($q > c_3$)

This module formalizes Section 4 Case iii ($q = c_3 + k > c_3$, $k \ge 1$) of Wolfdieter Lang,
*On Positive Integer Descartes-Steiner Curvature Quintuplets* (`arXiv:2503.08631v1`), under
standard Lean axioms: Equation (63), Lemmata 20–23, an unconditional proof of Lang's Family II
curvature conjecture ($c_3 < c_2$ at $i = i'' + 1$), counterexamples at $a = 113$ and $a = 41$ to
the standalone inequality $X'(3 X' - 4 \widehat{Y}') + t^2 \ge 0$, Proposition 9 with the
complete four-type classification (including coprime-improper Type d), counterexamples
$[55, 67, 82]$ and $[77, 128, 149]$, and Example 14.

## Main declarations

* `caseIII_quad_disj`, `caseIII_quad_iff`, `caseIII_k_bounds`, `caseIII_not_t_eq_zero`,
  `caseIII_not_case_b`, `isDSTriple_caseIII_of_pell`, `caseIII_curvatures_from_pell`:
  Case iii quadratic reductions, Equation (63), Lemmata 20–22, and bidirectional Pell
  parametrization.
* `caseIII_not_X_ge_Yhat`, `caseIII_not_Yhat_neg`, `caseIII_familyI_exclude`,
  `caseIII_familyII_exclude_nonpos_and_ge_two`, `caseIII_familyII_conjecture_true`,
  `caseIII_conjecture_ineq_counterexample_113`, `caseIII_conjecture_ineq_counterexample_41`:
  Lemma 23 orbit exclusions, unconditional proof of the Family II curvature conjecture, and
  disproof of Lang's standalone inequality.
* `caseIII_gcd_eq_gcd`, `caseIII_gcd_one_iff_coprime`, `IsCaseIIIFactorization`,
  `caseIII_type_classification`, `caseIII_unique_familyI_rep`:
  greatest common divisor identity, complete four-type classification (Proposition 9), and unique
  Family I representation in all four types.
* `caseIII_type_d_counterexample_55_67_82`, `caseIII_type_d_b_one_583_610_658`,
  `caseIII_type_d_b_two_12_148_157`, `caseIII_shared_prime_counterexample_77_128_149`,
  `example_14_type_a_578`, `example_14_type_a_697`, `example_14_type_a_4913`,
  `example_14_type_a_11849`, `example_14_type_b_657`, `example_14_type_b_369`,
  `example_14_type_b_44217`, `example_14_type_b_106641`, `example_14_type_c_1666`,
  `example_14_type_c_4361`, `example_14_type_c_28322`:
  Proposition 9 counterexamples and Example 14 verifications.

## Source correspondence

`arXiv:2503.08631v1` (`DescartesSteiner.tex`, Section 4 Case iii, lines 1081–1260):

* Equation (63) and Lemmata 20–22 (lines 1081–1114): `caseIII_quad_disj`, `caseIII_quad_iff`,
  `caseIII_k_bounds`, `caseIII_not_t_eq_zero`, `caseIII_not_case_b`,
  `isDSTriple_caseIII_of_pell`, `caseIII_curvatures_from_pell`.
* Lemma 23 and Family II Conjecture (lines 1118–1155): `caseIII_not_X_ge_Yhat`,
  `caseIII_not_Yhat_neg`, `caseIII_familyI_exclude`,
  `caseIII_familyII_exclude_nonpos_and_ge_two`, `caseIII_familyII_conjecture_true`,
  `caseIII_conjecture_ineq_counterexample_113`, `caseIII_conjecture_ineq_counterexample_41`.
* Proposition 9 and Example 14 (lines 1156–1260): `caseIII_gcd_one_iff_coprime`,
  `caseIII_type_classification`, `caseIII_unique_familyI_rep`,
  `caseIII_type_d_counterexample_55_67_82`, `caseIII_type_d_b_one_583_610_658`,
  `caseIII_type_d_b_two_12_148_157`, `caseIII_shared_prime_counterexample_77_128_149`,
  and the `example_14_*` theorems.
-/

public section

namespace Papers.arxiv_2503_08631

open Matrix
open scoped MatrixGroups

/-! ### Case i–iii Quadratic Reductions, Equation (63), and Lemmata 20–22 -/

/-- Quadratic reformulation of $q^2 = x y + (q - k)(x + y)$ ($0 < x < y$, $1 \le k < q$) as the
integer root equation $x^2 + y^2 + 6 x y - 4 (x + y) k = t^2$ with $2 q = x + y \pm t$. -/
theorem caseIII_quad_disj {x y k q : ℕ} (hkq : k < q) :
    q ^ 2 = x * y + (q - k) * (x + y) ↔
      ∃ t : ℕ, (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + 6 * (x : ℤ) * (y : ℤ) -
          4 * ((x : ℤ) + y) * k = (t : ℤ) ^ 2 ∧
        (2 * (q : ℤ) = (x : ℤ) + y + t ∨ 2 * (q : ℤ) = (x : ℤ) + y - t) := by
  have hk_le : k ≤ q := hkq.le
  constructor
  · intro heq
    have heqZ : (q : ℤ) ^ 2 = (x : ℤ) * y + ((q : ℤ) - k) * ((x : ℤ) + y) := by
      zify [hk_le] at heq ⊢; exact heq
    have hsq : (2 * (q : ℤ) - ((x : ℤ) + y)) ^ 2 =
        (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + 6 * (x : ℤ) * (y : ℤ) - 4 * ((x : ℤ) + y) * k := by
      linear_combination 4 * heqZ
    set d : ℤ := 2 * (q : ℤ) - ((x : ℤ) + y)
    refine ⟨d.natAbs, ?_, ?_⟩
    · rw [← hsq, Int.natAbs_sq]
    · rcases le_or_gt 0 d with hd | hd
      · left; rw [Int.natAbs_of_nonneg hd]; dsimp [d]; ring
      · right; rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (by omega : 0 ≤ -d)]; dsimp [d]; ring
  · rintro ⟨t, ht, hq_eq⟩
    have hdiff : (2 * (q : ℤ) - ((x : ℤ) + y)) ^ 2 = (t : ℤ) ^ 2 := by
      rcases hq_eq with h | h
      · rw [show 2 * (q : ℤ) - ((x : ℤ) + y) = (t : ℤ) by linarith]
      · rw [show 2 * (q : ℤ) - ((x : ℤ) + y) = -(t : ℤ) by linarith, neg_sq]
    have heqZ : 4 * ((q : ℤ) ^ 2 - (x : ℤ) * y - ((q : ℤ) - k) * ((x : ℤ) + y)) = 0 := by
      linear_combination hdiff - ht
    have hZ : (q : ℤ) ^ 2 = (x : ℤ) * y + ((q : ℤ) - k) * ((x : ℤ) + y) := by linarith
    zify [hk_le]; exact hZ

/-- Complete Case iii quadratic equivalence when $y < c_3 = q - k$ ($0 < x < y$, $1 \le k$):
Case b ($2 q = x + y - t$) and $t = 0$ are excluded, leaving $2 q = x + y + t$ with $t > 0$. -/
theorem caseIII_quad_iff {x y k q : ℕ} (hx : 0 < x) (hxy : x < y) (hk : 1 ≤ k) (hyc : y < q - k) :
    q ^ 2 = x * y + (q - k) * (x + y) ↔
      ∃ t : ℕ, 0 < t ∧ x ^ 2 + y ^ 2 + 6 * x * y - 4 * (x + y) * k = t ^ 2 ∧
        2 * q = x + y + t := by
  have hkq : k < q := by omega
  have h2q_gt : x + y + 2 * k < 2 * q := by omega
  rw [caseIII_quad_disj hkq]
  constructor
  · rintro ⟨t, ht_sq, h2q_disj⟩
    have ht_pos : 0 < t := by
      rcases h2q_disj with h | h <;> omega
    have ht_nat : x ^ 2 + y ^ 2 + 6 * x * y - 4 * (x + y) * k = t ^ 2 := by
      have hge : 4 * (x + y) * k ≤ x ^ 2 + y ^ 2 + 6 * x * y := by
        have : (0 : ℤ) ≤ (t : ℤ) ^ 2 := sq_nonneg _
        linarith
      zify [hge]; exact ht_sq
    rcases h2q_disj with h | h
    · exact ⟨t, ht_pos, ht_nat, by omega⟩
    · omega
  · rintro ⟨t, ht_pos, ht_nat, h2q⟩
    have hge : 4 * (x + y) * k ≤ x ^ 2 + y ^ 2 + 6 * x * y := by
      by_contra hlt
      have hlt' : x ^ 2 + y ^ 2 + 6 * x * y < 4 * (x + y) * k := Nat.lt_of_not_le hlt
      have h0 : x ^ 2 + y ^ 2 + 6 * x * y - 4 * (x + y) * k = 0 := Nat.sub_eq_zero_of_le hlt'.le
      rw [h0] at ht_nat
      nlinarith
    refine ⟨t, ?_, Or.inl (by omega)⟩
    have hZ : ((x ^ 2 + y ^ 2 + 6 * x * y - 4 * (x + y) * k : ℕ) : ℤ) = ((t ^ 2 : ℕ) : ℤ) := by
      exact_mod_cast ht_nat
    zify [hge] at hZ; exact hZ

/-- **Lemma 20** (`DescartesSteiner.tex`, lines 1094–1107): upper bounds on $k$ from
$X^2 - 2 \widehat{Y}^2 = -(t^2 + 2 k^2) = -a$ with $a = 2 \widehat{Y}^2 - X^2$. For $t \ge 0$
one has $2 \le a$, $2 k^2 \le a$, $k \le \sqrt{a / 2}$, and $k \le \lfloor \sqrt{a / 2} \rfloor$;
for $t > 0$ one has $2 k^2 + 1 \le a$, $k \le \sqrt{(a - 1) / 2}$, and $k < \sqrt{a / 2}$; for
$t \ge 2$ one has $k < \sqrt{(a - 1) / 2}$. -/
theorem caseIII_k_bounds {X Yhat t k : ℤ} {a : ℕ} (ht : 0 ≤ t) (hk : 1 ≤ k)
    (heq : X ^ 2 - 2 * Yhat ^ 2 = -(t ^ 2 + 2 * k ^ 2)) (ha : (a : ℤ) = 2 * Yhat ^ 2 - X ^ 2) :
    2 ≤ a ∧ 2 * k ^ 2 ≤ (a : ℤ) ∧ (k : ℝ) ≤ Real.sqrt ((a : ℝ) / 2) ∧
      k ≤ ⌊Real.sqrt ((a : ℝ) / 2)⌋ ∧
      (0 < t → 2 * k ^ 2 + 1 ≤ (a : ℤ) ∧ (k : ℝ) ≤ Real.sqrt (((a : ℝ) - 1) / 2) ∧
        (k : ℝ) < Real.sqrt ((a : ℝ) / 2)) ∧
      (1 < t → (k : ℝ) < Real.sqrt (((a : ℝ) - 1) / 2)) := by
  have ha_eq : (a : ℤ) = t ^ 2 + 2 * k ^ 2 := by linarith
  have ha_ge : 2 ≤ a := by
    have : 2 ≤ (a : ℤ) := by nlinarith [sq_nonneg t]
    exact_mod_cast this
  have h2k : 2 * k ^ 2 ≤ (a : ℤ) := by nlinarith [sq_nonneg t]
  have h2kR : (k : ℝ) ^ 2 ≤ (a : ℝ) / 2 := by
    have hR : 2 * (k : ℝ) ^ 2 ≤ (a : ℝ) := by exact_mod_cast h2k
    linarith
  have hk_le_sqrt : (k : ℝ) ≤ Real.sqrt ((a : ℝ) / 2) :=
    Real.le_sqrt_of_sq_le h2kR
  have hk_le_floor : k ≤ ⌊Real.sqrt ((a : ℝ) / 2)⌋ :=
    Int.le_floor.mpr hk_le_sqrt
  refine ⟨ha_ge, h2k, hk_le_sqrt, hk_le_floor, fun ht_pos ↦ ?_, fun ht_gt1 ↦ ?_⟩
  · have ht2 : 1 ≤ t ^ 2 := by nlinarith
    have h2k1 : 2 * k ^ 2 + 1 ≤ (a : ℤ) := by linarith
    have hle1 : (k : ℝ) ^ 2 ≤ ((a : ℝ) - 1) / 2 := by
      have hR : 2 * (k : ℝ) ^ 2 + 1 ≤ (a : ℝ) := by exact_mod_cast h2k1
      linarith
    have hlt2 : (k : ℝ) ^ 2 < (a : ℝ) / 2 := by linarith
    exact ⟨h2k1, Real.le_sqrt_of_sq_le hle1, Real.lt_sqrt_of_sq_lt hlt2⟩
  · have ht2 : 4 ≤ t ^ 2 := by nlinarith
    have hlt1 : (k : ℝ) ^ 2 < ((a : ℝ) - 1) / 2 := by
      have hR : 2 * (k : ℝ) ^ 2 + 4 ≤ (a : ℝ) := by exact_mod_cast (by linarith : 2 * k ^ 2 + 4 ≤ a)
      linarith
    exact Real.lt_sqrt_of_sq_lt hlt1

/-- Counterexample at $a = 73$ ($t = 1$) to the literal strict inequality $k < \sqrt{(a - 1) / 2}$
stated in Lemma 20 (`DescartesSteiner.tex`, line 1107). -/
theorem caseIII_k_lt_sqrt_sub_one_counterexample_73 :
    (5 : ℤ) ^ 2 - 2 * 7 ^ 2 = -((1 : ℤ) ^ 2 + 2 * 6 ^ 2) ∧
      (1 : ℤ) ^ 2 + 2 * 6 ^ 2 = 73 ∧ (6 : ℝ) = Real.sqrt (((73 : ℝ) - 1) / 2) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [show ((73 : ℝ) - 1) / 2 = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **Lemma 21** (`DescartesSteiner.tex`, lines 1102–1105): when $t = 0$, $X > 0$, $k \ge 1$, and
$q > 0$, any solution to $X^2 - 2 \widehat{Y}^2 = -2 k^2$ has $0 < c_3$ and $c_3 < c_2$
(excluding $c_2 < c_3$). -/
theorem caseIII_not_t_eq_zero {X Yhat k q c₂ c₃ : ℤ} (hX : 0 < X) (hk : 1 ≤ k) (hq : 0 < q)
    (heq : X ^ 2 - 2 * Yhat ^ 2 = -2 * k ^ 2) (h2q : 2 * q = Yhat + k)
    (hc₃ : 2 * c₃ = Yhat - k) (hc₂ : 2 * c₂ = Yhat + k + X) :
    0 < c₃ ∧ c₃ < c₂ := by
  have hprod : 2 * (Yhat - k) * (Yhat + k) = X ^ 2 := by linear_combination -heq
  have hX2 : 0 < X ^ 2 := sq_pos_of_pos hX
  have hYk_pos : 0 < Yhat + k := by omega
  have hYm_pos : 0 < Yhat - k := by nlinarith
  exact ⟨by omega, by omega⟩

/-- **Lemma 22** (`DescartesSteiner.tex`, lines 1109–1112): Case b ($2 q = \widehat{Y} + k - t$
with $t > 0$) never yields $c_2 < c_3$, since $2 c_2 - 2 c_3 = 2 k + X + t > 0$. -/
theorem caseIII_not_case_b {X Yhat t k q c₂ c₃ : ℤ} (ht : 0 < t) (hX : 0 < X) (hk : 1 ≤ k)
    (h2q : 2 * q = Yhat + k - t) (hc₃ : 2 * c₃ = Yhat - k - t) (hc₂ : 2 * c₂ = Yhat + k + X) :
    c₃ < c₂ ∧ c₃ = q - k := by
  exact ⟨by omega, by omega⟩

private theorem even_add_sub_of_caseIII_pell {X Yhat t k : ℤ}
    (heq : X ^ 2 - 2 * Yhat ^ 2 = -(t ^ 2 + 2 * k ^ 2)) :
    Even (Yhat + k - X) ∧ Even (Yhat + k + X) ∧ Even (Yhat + t - k) ∧ Even (Yhat + t + k) := by
  have sq_mod2 (u : ℤ) : u ^ 2 % 2 = u % 2 := by
    rcases Int.even_or_odd u with ⟨m, hm⟩ | ⟨m, hm⟩ <;> [rw [hm]; rw [hm]] <;> ring_nf <;> omega
  have hX2 := sq_mod2 X; have ht2 := sq_mod2 t; have hY2 := sq_mod2 Yhat; have hk2 := sq_mod2 k
  have hmod : X ^ 2 + t ^ 2 = 2 * (Yhat ^ 2 - k ^ 2) := by linarith
  have hXt : X % 2 = t % 2 := by omega
  have hYk : (Yhat + k) % 2 = X % 2 := by
    rcases Int.even_or_odd X with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
      rcases Int.even_or_odd t with ⟨b, hb⟩ | ⟨b, hb⟩ <;>
      [rw [ha, hb] at hmod; rw [ha, hb] at hmod; rw [ha, hb] at hmod; rw [ha, hb] at hmod] <;>
      ring_nf at hmod <;> omega
  refine ⟨Int.even_iff.mpr (by omega), Int.even_iff.mpr (by omega),
    Int.even_iff.mpr (by omega), Int.even_iff.mpr (by omega)⟩

private theorem caseIII_pell_dsQuadSum_aux {c₁ c₂ c₃ X Yhat t k : ℕ}
    (hXY : X < Yhat + k) (hXt : X + 2 * k < t)
    (heq : (X : ℤ) ^ 2 - 2 * (Yhat : ℤ) ^ 2 = -((t : ℤ) ^ 2 + 2 * k ^ 2))
    (hc₁ : c₁ = (Yhat + k - X) / 2) (hc₂ : c₂ = (Yhat + k + X) / 2)
    (hc₃ : c₃ = (Yhat + t - k) / 2) :
    2 * c₁ = Yhat + k - X ∧ 2 * c₂ = Yhat + k + X ∧ 2 * c₃ = Yhat + t - k ∧
      dsQuadSum c₁ c₂ c₃ = (c₃ + k) ^ 2 := by
  obtain ⟨hev1, hev2, hev3, _⟩ := even_add_sub_of_caseIII_pell heq
  rw [Int.even_iff] at hev1 hev2 hev3
  have hev1N : (Yhat + k - X) % 2 = 0 := by zify [hXY.le] at *; exact_mod_cast hev1
  have hev2N : (Yhat + k + X) % 2 = 0 := by exact_mod_cast hev2
  have hev3N : (Yhat + t - k) % 2 = 0 := by
    zify [show k ≤ Yhat + t by omega] at *; exact_mod_cast hev3
  have hc1N : 2 * c₁ = Yhat + k - X := by omega
  have hc2N : 2 * c₂ = Yhat + k + X := by omega
  have hc3N : 2 * c₃ = Yhat + t - k := by omega
  have h1Z : 2 * (c₁ : ℤ) = (Yhat : ℤ) + k - X := by zify [hXY.le] at hc1N; exact hc1N
  have h2Z : 2 * (c₂ : ℤ) = (Yhat : ℤ) + k + X := by exact_mod_cast hc2N
  have h3Z : 2 * (c₃ : ℤ) = (Yhat : ℤ) + t - k := by
    zify [show k ≤ Yhat + t by omega] at hc3N; exact hc3N
  have h4 : 4 * (((c₁ : ℤ) * c₂ + c₁ * c₃ + c₂ * c₃) - ((c₃ : ℤ) + k) ^ 2) =
      (2 * (c₁ : ℤ)) * (2 * (c₂ : ℤ)) + (2 * (c₃ : ℤ)) * (2 * (c₁ : ℤ) + 2 * (c₂ : ℤ)) -
        (2 * (c₃ : ℤ) + 2 * k) ^ 2 := by ring
  rw [h1Z, h2Z, h3Z] at h4
  have h4_zero : 4 * (((c₁ : ℤ) * c₂ + c₁ * c₃ + c₂ * c₃) - ((c₃ : ℤ) + k) ^ 2) = 0 := by
    linear_combination h4 - heq
  have hq_sqZ : (dsQuadSum c₁ c₂ c₃ : ℤ) = ((c₃ + k : ℕ) : ℤ) ^ 2 := by
    rw [cast_dsQuadSum]; push_cast; linarith
  exact ⟨hc1N, hc2N, hc3N, by exact_mod_cast hq_sqZ⟩

/-- Forward Case iii construction: any natural parameters $(X, \widehat{Y}, t, k)$ satisfying the
Equation (63) inequalities and $X^2 - 2 \widehat{Y}^2 = -(t^2 + 2 k^2)$ yield a strictly
increasing $DS$-triple with `dsRoot c₁ c₂ c₃ = c₃ + k` and explicit fourth curvatures. -/
theorem isDSTriple_caseIII_of_pell {c₁ c₂ c₃ X Yhat t k : ℕ}
    (hX : 0 < X) (hk : 1 ≤ k) (hXY : X < Yhat + k)
    (hXt : X + 2 * k < t) (heq : (X : ℤ) ^ 2 - 2 * (Yhat : ℤ) ^ 2 = -((t : ℤ) ^ 2 + 2 * k ^ 2))
    (hc₁ : c₁ = (Yhat + k - X) / 2) (hc₂ : c₂ = (Yhat + k + X) / 2)
    (hc₃ : c₃ = (Yhat + t - k) / 2) :
    IsDSTriple c₁ c₂ c₃ ∧ c₁ < c₂ ∧ c₂ < c₃ ∧ c₃ < dsRoot c₁ c₂ c₃ ∧
      dsRoot c₁ c₂ c₃ = c₃ + k ∧
      fourthCurvatureMinus c₁ c₂ c₃ = ((Yhat : ℤ) - t - k) / 2 ∧
      fourthCurvaturePlus c₁ c₂ c₃ = (5 * (Yhat : ℤ) + 3 * t + 3 * k) / 2 := by
  obtain ⟨hc1N, hc2N, hc3N, hq_sq⟩ := caseIII_pell_dsQuadSum_aux hXY hXt heq hc₁ hc₂ hc₃
  have hc₁_pos : 0 < c₁ := by omega
  have hc₁₂ : c₁ < c₂ := by omega
  have hc₂₃ : c₂ < c₃ := by omega
  have hds := IsDSTriple.of_dsQuadSum_eq_sq hc₁_pos hc₁₂.le hc₂₃.le hq_sq
  have hroot : dsRoot c₁ c₂ c₃ = c₃ + k := dsRoot_eq_of_dsQuadSum_eq_sq hq_sq
  have hc₄m : fourthCurvatureMinus c₁ c₂ c₃ = ((Yhat : ℤ) - t - k) / 2 := by
    rw [fourthCurvatureMinus_eq_of_dsQuadSum_eq_sq hq_sq]; omega
  have hc₄p : fourthCurvaturePlus c₁ c₂ c₃ = (5 * (Yhat : ℤ) + 3 * t + 3 * k) / 2 := by
    rw [fourthCurvaturePlus_eq_of_dsQuadSum_eq_sq hq_sq]; omega
  exact ⟨hds, hc₁₂, hc₂₃, by omega, hroot, hc₄m, hc₄p⟩

/-- Complete bidirectional parametrization of distinct Case iii $DS$-triples ($c_1 < c_2 < c_3 < q$)
in terms of $(X, \widehat{Y}, t, k) \in \mathbb{N}_+^4$ solving
$X^2 - 2 \widehat{Y}^2 = -(t^2 + 2 k^2)$ with $X < \widehat{Y} + k$ and $X + 2 k < t$. -/
theorem caseIII_curvatures_from_pell (c₁ c₂ c₃ : ℕ) :
    (IsDSTriple c₁ c₂ c₃ ∧ c₁ < c₂ ∧ c₂ < c₃ ∧ c₃ < dsRoot c₁ c₂ c₃) ↔
      ∃ X Yhat t k : ℕ,
        0 < X ∧ 0 < Yhat ∧ 0 < t ∧ 1 ≤ k ∧ X < Yhat + k ∧ X + 2 * k < t ∧
          (X : ℤ) ^ 2 - 2 * (Yhat : ℤ) ^ 2 = -((t : ℤ) ^ 2 + 2 * (k : ℤ) ^ 2) ∧
          Even (Yhat + k - X) ∧
          c₁ = (Yhat + k - X) / 2 ∧ c₂ = (Yhat + k + X) / 2 ∧
          c₃ = (Yhat + t - k) / 2 ∧ dsRoot c₁ c₂ c₃ = c₃ + k := by
  constructor
  · rintro ⟨hds, h₁₂, h₂₃, h₃q⟩
    have hc₁_pos : 0 < c₁ := hds.pos₁
    set q := dsRoot c₁ c₂ c₃
    set X := c₂ - c₁
    set k := q - c₃
    set Y := c₁ + c₂
    set t := 2 * q - Y
    have hX_pos : 0 < X := by omega
    have hk_pos : 1 ≤ k := by omega
    have hXt : X + 2 * k < t := by omega
    have ht_pos : 0 < t := by omega
    have hq_sqN : q ^ 2 = dsQuadSum c₁ c₂ c₃ := hds.dsRoot_sq
    have hq_sq : (q : ℤ) ^ 2 = (c₁ : ℤ) * c₂ + c₁ * c₃ + c₂ * c₃ := by
      rw [← cast_dsQuadSum (R := ℤ)]; exact_mod_cast hq_sqN
    have h1Z : (X : ℤ) = (c₂ : ℤ) - c₁ := by omega
    have hYZ : (Y : ℤ) = (c₁ : ℤ) + c₂ := by omega
    have hkZ : (k : ℤ) = (q : ℤ) - c₃ := by omega
    have htZ : (t : ℤ) = 2 * (q : ℤ) - Y := by omega
    have heqZ : (X : ℤ) ^ 2 - 2 * ((Y : ℤ) - k) ^ 2 = -((t : ℤ) ^ 2 + 2 * (k : ℤ) ^ 2) := by
      rw [h1Z, htZ, hYZ, hkZ]; linear_combination 4 * hq_sq
    have hYhat_gt_k : (k : ℤ) < (Y : ℤ) - k := by
      have hX2 : (0 : ℤ) < (X : ℤ) ^ 2 := sq_pos_of_pos (by exact_mod_cast hX_pos)
      have ht2 : (0 : ℤ) < (t : ℤ) ^ 2 := sq_pos_of_pos (by exact_mod_cast ht_pos)
      have hsq : (k : ℤ) ^ 2 < ((Y : ℤ) - k) ^ 2 := by linarith
      have hsum : (0 : ℤ) < (Y : ℤ) := by exact_mod_cast (Nat.add_pos_left hds.pos₁ c₂)
      nlinarith
    have hk_lt_Y : k < Y := by omega
    have hYhat_pos : 0 < Y - k := by omega
    have hYhatZ : ((Y - k : ℕ) : ℤ) = (Y : ℤ) - k := by omega
    refine ⟨X, Y - k, t, k, hX_pos, hYhat_pos, ht_pos, hk_pos, by omega, hXt, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
    · rwa [hYhatZ]
    · exact ⟨c₁, by omega⟩
    · omega
    · omega
    · omega
    · exact show q = c₃ + k by omega
  · rintro ⟨X, Yhat, t, k, hX, _, _, hk, hXY, hXt, heq, _, hc₁, hc₂, hc₃, _⟩
    have h := isDSTriple_caseIII_of_pell hX hk hXY hXt heq hc₁ hc₂ hc₃
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-! ### Lemma 23, Unconditional Family II Proof, and Inequality Counterexamples -/

/-- **Unconditional universal Case iii bound** (`DescartesSteiner.tex`, Section 4 Case iii):
for ANY integers $X, \widehat{Y}, t, k$ with $0 < \widehat{Y} \le X$, $0 \le t$, $1 \le k$, and
$X^2 - 2 \widehat{Y}^2 = -(t^2 + 2 k^2)$, we have
$(X + 2 k)^2 - t^2 = 2 (X^2 - \widehat{Y}^2) + 4 k X + 6 k^2 > 0$, hence $t - 2 k < X$
(so $c_3 < c_2$ and $c_2 < c_3$ is impossible). -/
theorem caseIII_not_X_ge_Yhat {X Yhat t k : ℤ} (hY : 0 < Yhat) (hYX : Yhat ≤ X) (ht : 0 ≤ t)
    (hk : 1 ≤ k) (heq : X ^ 2 - 2 * Yhat ^ 2 = -(t ^ 2 + 2 * k ^ 2)) :
    (X + 2 * k) ^ 2 - t ^ 2 = 2 * (X ^ 2 - Yhat ^ 2) + 4 * k * X + 6 * k ^ 2 ∧
      0 < (X + 2 * k) ^ 2 - t ^ 2 ∧ t - 2 * k < X := by
  have hid : (X + 2 * k) ^ 2 - t ^ 2 = 2 * (X ^ 2 - Yhat ^ 2) + 4 * k * X + 6 * k ^ 2 := by
    linear_combination -heq
  have hXY2 : 0 ≤ X ^ 2 - Yhat ^ 2 := by nlinarith
  have hkX : 0 < k * X := by nlinarith
  have hk2 : 0 < k ^ 2 := by nlinarith
  have hpos : 0 < (X + 2 * k) ^ 2 - t ^ 2 := by linarith
  have hlt : t < X + 2 * k := by nlinarith
  exact ⟨hid, hpos, by linarith⟩

/-- Negative-$\widehat{Y}$ exclusion: if $\widehat{Y} < 0$, $X \ne 0$, $k \ge 1$, and
$X^2 - 2 \widehat{Y}^2 = -(t^2 + 2 k^2)$, then $\widehat{Y} + k < 0$, ruling out $Y > 0$. -/
theorem caseIII_not_Yhat_neg {X Yhat t k : ℤ} (hY : Yhat < 0) (hX : X ≠ 0) (hk : 1 ≤ k)
    (heq : X ^ 2 - 2 * Yhat ^ 2 = -(t ^ 2 + 2 * k ^ 2)) : Yhat + k < 0 := by
  have hX2 : 0 < X ^ 2 := sq_pos_of_ne_zero hX
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have hsq : k ^ 2 < Yhat ^ 2 := by linarith
  nlinarith

private theorem pellAutoPrimeSL_step_sub (X' Y' i : ℤ) :
    (((matrixAutoPrimeSL ^ i : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![X', Y']) 0 =
      3 * (((matrixAutoPrimeSL ^ (i - 1) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![X', Y']) 0 +
      4 * (((matrixAutoPrimeSL ^ (i - 1) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![X', Y']) 1 ∧
    (((matrixAutoPrimeSL ^ i : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![X', Y']) 1 =
      2 * (((matrixAutoPrimeSL ^ (i - 1) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![X', Y']) 0 +
      3 * (((matrixAutoPrimeSL ^ (i - 1) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ
        ![X', Y']) 1 := by
  have hpow : matrixAutoPrimeSL ^ i = matrixAutoPrimeSL * matrixAutoPrimeSL ^ (i - 1) := by
    conv_lhs => rw [show i = 1 + (i - 1) by ring, zpow_add, zpow_one]
  rw [hpow, SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, matrixAutoPrimeSL_mulVec_vec]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact ⟨trivial, trivial⟩

private theorem gt_of_two_mul_sq_lt {k d t wp0 wp1 : ℤ} (hk : 1 ≤ k)
    (hwp0 : 0 < wp0) (hwp1 : 0 < wp1) (hd : d = wp0 + wp1)
    (hwp_eq : wp0 ^ 2 - 2 * wp1 ^ 2 = -(t ^ 2 + 2 * k ^ 2)) : k < d := by
  have hid : 2 * d ^ 2 - (t ^ 2 + 2 * k ^ 2) = wp0 * (3 * wp0 + 4 * wp1) := by
    rw [hd]; linear_combination -hwp_eq
  have hsq : 2 * k ^ 2 < 2 * d ^ 2 := by nlinarith [sq_nonneg t]
  nlinarith

private theorem orbit_pos_exclude_aux_abs {u₀ v₀ t k i : ℤ} (ht : 0 ≤ t) (hk : 1 ≤ k)
    (hi : 0 < i) (hu_ne : u₀ ≠ 0) (hv : 0 < v₀) (huv : |u₀| < v₀)
    (heq₀ : u₀ ^ 2 - 2 * v₀ ^ 2 = -(t ^ 2 + 2 * k ^ 2)) :
    let w := ((matrixAutoPrimeSL ^ i : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![u₀, v₀]
    0 < w 1 ∧ w 1 < w 0 ∧
      ((2 ≤ i ∨ 0 < u₀) → k < w 0 - w 1 ∧ ¬ (w 0 < w 1 + k)) ∧
      t - 2 * k < w 0 := by
  dsimp only
  let w := ((matrixAutoPrimeSL ^ i : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![u₀, v₀]
  let wp := ((matrixAutoPrimeSL ^ (i - 1) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![u₀, v₀]
  have hneg : u₀ ^ 2 - 2 * v₀ ^ 2 < 0 := by nlinarith [sq_nonneg t]
  have hwp_eq : wp 0 ^ 2 - 2 * wp 1 ^ 2 = -(t ^ 2 + 2 * k ^ 2) :=
    (matrixAutoPrimeSL_zpow_snd_pos hv hneg (i - 1)).2.trans heq₀
  have hw_eq : w 0 ^ 2 - 2 * w 1 ^ 2 = -(t ^ 2 + 2 * k ^ 2) :=
    (matrixAutoPrimeSL_zpow_snd_pos hv hneg i).2.trans heq₀
  obtain ⟨hw0, hw1⟩ := pellAutoPrimeSL_step_sub u₀ v₀ i
  change w 0 = 3 * wp 0 + 4 * wp 1 at hw0
  change w 1 = 2 * wp 0 + 3 * wp 1 at hw1
  have hwsub : w 0 - w 1 = wp 0 + wp 1 := by omega
  have hwp_reg_of_pos (hpos : 0 < i - 1) : 0 < wp 1 ∧ wp 1 < wp 0 := by
    rcases lt_or_gt_of_ne hu_ne with hu_neg | hu_pos
    · have h0' : 0 < -u₀ := by omega
      have hxy' : -u₀ < v₀ := by rwa [abs_of_neg hu_neg] at huv
      simpa [familyIIOrbit_def, wp] using (familyIIOrbit_regions h0' hxy' (i - 1)).2.1 hpos
    · have hxy' : u₀ < v₀ := by rwa [abs_of_pos hu_pos] at huv
      simpa [familyIOrbit_def, wp] using (familyIOrbit_regions hu_pos hxy' (i - 1)).2.1 hpos
  have hwp_zero (h0 : i - 1 = 0) : wp 0 = u₀ ∧ wp 1 = v₀ := by
    dsimp [wp]
    rw [h0, zpow_zero, SpecialLinearGroup.coe_one, Matrix.one_mulVec]
    exact ⟨rfl, rfl⟩
  have hw_pos : 0 < w 1 ∧ w 1 < w 0 := by
    rcases eq_or_lt_of_le (by omega : 0 ≤ i - 1) with h0 | hpos
    · obtain ⟨hwp0, hwp1⟩ := hwp_zero h0.symm; have := abs_lt.mp huv; omega
    · obtain ⟨h1, h2⟩ := hwp_reg_of_pos hpos; omega
  have hXge := caseIII_not_X_ge_Yhat hw_pos.1 hw_pos.2.le ht hk hw_eq
  refine ⟨hw_pos.1, hw_pos.2, fun hcase ↦ ?_, hXge.2.2⟩
  have hwp_both_pos : 0 < wp 0 ∧ 0 < wp 1 := by
    rcases hcase with hi2 | hu_pos
    · obtain ⟨h1, h2⟩ := hwp_reg_of_pos (by omega); exact ⟨h1.trans h2, h1⟩
    · rcases eq_or_lt_of_le (by omega : 0 ≤ i - 1) with h0 | hpos
      · obtain ⟨hwp0, hwp1⟩ := hwp_zero h0.symm; omega
      · obtain ⟨h1, h2⟩ := hwp_reg_of_pos hpos; exact ⟨h1.trans h2, h1⟩
  have hgt_k : k < w 0 - w 1 :=
    gt_of_two_mul_sq_lt hk hwp_both_pos.1 hwp_both_pos.2 hwsub hwp_eq
  refine ⟨hgt_k, ?_⟩
  change k < (((matrixAutoPrimeSL ^ i : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![u₀, v₀]) 0 -
      (((matrixAutoPrimeSL ^ i : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![u₀, v₀]) 1 at hgt_k
  omega

/-- **Lemma 23a** (`DescartesSteiner.tex`, lines 1128–1137): along a Family I orbit generated from
$0 < X' < \widehat{Y}'$ with $X'^2 - 2 \widehat{Y}'^2 = -(t^2 + 2 k^2)$, every $i > 0$ satisfies
$X_i - \widehat{Y}_i > k$ (so $X_i < \widehat{Y}_i + k$ fails and $t - 2 k < X_i$), and every
$i < 0$ after common sign flip $(X, \widehat{Y}) = (-X_i, -\widehat{Y}_i)$ satisfies
$\widehat{Y} + k < 0$ (so $X < \widehat{Y} + k$ fails). -/
theorem caseIII_familyI_exclude {X' Yhat' t k i : ℤ} (hX' : 0 < X') (hXY' : X' < Yhat')
    (ht : 0 ≤ t) (hk : 1 ≤ k) (heq : X' ^ 2 - 2 * Yhat' ^ 2 = -(t ^ 2 + 2 * k ^ 2)) :
    (0 < i →
      let X := familyIOrbit X' Yhat' i 0
      let Yhat := familyIOrbit X' Yhat' i 1
      0 < Yhat ∧ Yhat < X ∧ k < X - Yhat ∧ ¬ (X < Yhat + k) ∧ t - 2 * k < X) ∧
    (i < 0 →
      let X := -familyIOrbit X' Yhat' i 0
      let Yhat := -familyIOrbit X' Yhat' i 1
      0 < X ∧ Yhat < 0 ∧ Yhat + k < 0 ∧ k < X - Yhat ∧ ¬ (X < Yhat + k)) := by
  have hY' : 0 < Yhat' := hX'.trans hXY'
  have habs : |X'| < Yhat' := by rwa [abs_of_pos hX']
  have hneg : X' ^ 2 - 2 * Yhat' ^ 2 < 0 := by nlinarith [sq_nonneg t]
  refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
  · have h := orbit_pos_exclude_aux_abs ht hk hi hX'.ne' hY' habs heq
    have h2 := h.2.2.1 (Or.inr hX')
    simpa only [familyIOrbit_def] using ⟨h.1, h.2.1, h2.1, h2.2, h.2.2.2⟩
  · have hreg := (familyIOrbit_regions hX' hXY' i).2.2 hi
    have horb_eq := (matrixAutoPrimeSL_zpow_snd_pos hY' hneg i).2.trans heq
    rw [← familyIOrbit_def] at horb_eq
    have heq_flip : (-familyIOrbit X' Yhat' i 0) ^ 2 - 2 * (-familyIOrbit X' Yhat' i 1) ^ 2 =
        -(t ^ 2 + 2 * k ^ 2) := by linear_combination horb_eq
    have hX_pos : 0 < -familyIOrbit X' Yhat' i 0 := by omega
    have hY_neg : -familyIOrbit X' Yhat' i 1 < 0 := by omega
    have hYk := caseIII_not_Yhat_neg hY_neg hX_pos.ne' hk heq_flip
    exact ⟨hX_pos, hY_neg, hYk, by omega, by omega⟩

/-- **Lemma 23b** (`DescartesSteiner.tex`, lines 1138–1143, 1153–1154): along a conjugate
Family II orbit generated from $0 < X' < \widehat{Y}'$, every $i \le 0$ (after common sign flip)
satisfies $\widehat{Y} + k < 0$, and every $i \ge 2$ satisfies $X_i - \widehat{Y}_i > k$ and
$t - 2 k < X_i$. -/
theorem caseIII_familyII_exclude_nonpos_and_ge_two {X' Yhat' t k i : ℤ} (hX' : 0 < X')
    (hXY' : X' < Yhat') (ht : 0 ≤ t) (hk : 1 ≤ k)
    (heq : X' ^ 2 - 2 * Yhat' ^ 2 = -(t ^ 2 + 2 * k ^ 2)) :
    (i ≤ 0 →
      let X := -familyIIOrbit X' Yhat' i 0
      let Yhat := -familyIIOrbit X' Yhat' i 1
      0 < X ∧ Yhat < 0 ∧ Yhat + k < 0 ∧ k < X - Yhat ∧ ¬ (X < Yhat + k)) ∧
    (2 ≤ i →
      let X := familyIIOrbit X' Yhat' i 0
      let Yhat := familyIIOrbit X' Yhat' i 1
      0 < Yhat ∧ Yhat < X ∧ k < X - Yhat ∧ ¬ (X < Yhat + k) ∧ t - 2 * k < X) := by
  have hY' : 0 < Yhat' := hX'.trans hXY'
  have habs : |-X'| < Yhat' := by rwa [abs_neg, abs_of_pos hX']
  have heq_neg : (-X') ^ 2 - 2 * Yhat' ^ 2 = -(t ^ 2 + 2 * k ^ 2) := by
    linear_combination heq
  have hneg : (-X') ^ 2 - 2 * Yhat' ^ 2 < 0 := by nlinarith [sq_nonneg t]
  refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
  · have hsigns : familyIIOrbit X' Yhat' i 0 < 0 ∧ 0 < familyIIOrbit X' Yhat' i 1 := by
      rcases eq_or_lt_of_le hi with rfl | hlt
      · have h0 := (familyIIOrbit_regions hX' hXY' 0).1 rfl
        exact ⟨h0.1, lt_trans h0.2.1 h0.2.2⟩
      · have hlt' := (familyIIOrbit_regions hX' hXY' i).2.2 hlt
        exact ⟨hlt'.1, hlt'.2.1⟩
    have horb_eq := (matrixAutoPrimeSL_zpow_snd_pos hY' hneg i).2.trans heq_neg
    rw [← familyIIOrbit_def] at horb_eq
    have heq_flip : (-familyIIOrbit X' Yhat' i 0) ^ 2 - 2 * (-familyIIOrbit X' Yhat' i 1) ^ 2 =
        -(t ^ 2 + 2 * k ^ 2) := by linear_combination horb_eq
    have hX_pos : 0 < -familyIIOrbit X' Yhat' i 0 := by omega
    have hY_neg : -familyIIOrbit X' Yhat' i 1 < 0 := by omega
    have hYk := caseIII_not_Yhat_neg hY_neg hX_pos.ne' hk heq_flip
    exact ⟨hX_pos, hY_neg, hYk, by omega, by omega⟩
  · have h := orbit_pos_exclude_aux_abs ht hk (by omega : 0 < i) (neg_ne_zero.mpr hX'.ne')
      hY' habs heq_neg
    have h2 := h.2.2.1 (Or.inl hi)
    simpa only [familyIIOrbit_def] using ⟨h.1, h.2.1, h2.1, h2.2, h.2.2.2⟩

/-- **Unconditional proof of Lang's Family II Conjecture** (`DescartesSteiner.tex`, lines
1125, 1147–1152): for the first positive Family II element $i = i'' + 1$
($X_1 = -3 X' + 4 \widehat{Y}'$, $\widehat{Y}_1 = -2 X' + 3 \widehat{Y}'$) generated from ANY
$0 < X' < \widehat{Y}'$ with $X'^2 - 2 \widehat{Y}'^2 = -(t^2 + 2 k^2)$ ($t \ge 0$, $k \ge 1$),
we have $0 < \widehat{Y}_1 < X_1$, $(X_1 + 2 k)^2 - t^2 > 0$, and $t - 2 k < X_1$. Hence $c_3 < c_2$
holds unconditionally for every positive Family II solution (proper or improper), even when
$0 < X_1 < \widehat{Y}_1 + k$. -/
theorem caseIII_familyII_conjecture_true {X' Yhat' t k : ℤ} (hX' : 0 < X') (hXY' : X' < Yhat')
    (ht : 0 ≤ t) (hk : 1 ≤ k) (heq : X' ^ 2 - 2 * Yhat' ^ 2 = -(t ^ 2 + 2 * k ^ 2)) :
    let X := familyIIOrbit X' Yhat' 1 0
    let Yhat := familyIIOrbit X' Yhat' 1 1
    X = -3 * X' + 4 * Yhat' ∧ Yhat = -2 * X' + 3 * Yhat' ∧
      0 < Yhat ∧ Yhat < X ∧ 0 < (X + 2 * k) ^ 2 - t ^ 2 ∧ t - 2 * k < X ∧
      ∀ c₂ c₃ : ℤ, 2 * c₂ = Yhat + k + X → 2 * c₃ = Yhat + t - k → c₃ < c₂ := by
  dsimp only
  have hX_eq : familyIIOrbit X' Yhat' 1 0 = -3 * X' + 4 * Yhat' := by
    rw [familyIIOrbit_one]; rfl
  have hY_eq : familyIIOrbit X' Yhat' 1 1 = -2 * X' + 3 * Yhat' := by
    rw [familyIIOrbit_one]; rfl
  have hY_pos : 0 < familyIIOrbit X' Yhat' 1 1 := by rw [hY_eq]; omega
  have hYX : familyIIOrbit X' Yhat' 1 1 < familyIIOrbit X' Yhat' 1 0 := by
    rw [hX_eq, hY_eq]; omega
  have heq1 : (familyIIOrbit X' Yhat' 1 0) ^ 2 - 2 * (familyIIOrbit X' Yhat' 1 1) ^ 2 =
      -(t ^ 2 + 2 * k ^ 2) := by
    rw [hX_eq, hY_eq]; linear_combination heq
  have hXge := caseIII_not_X_ge_Yhat hY_pos hYX.le ht hk heq1
  refine ⟨hX_eq, hY_eq, hY_pos, hYX, hXge.2.1, hXge.2.2, fun c₂ c₃ hc₂ hc₃ ↦ ?_⟩
  omega

/-- Counterexample at prime $a = 113 \equiv 1 \pmod 8$ ($t - 2 k = 1 > 0$) to Lang's standalone
inequality $X'(3 X' - 4 \widehat{Y}') + t^2 \ge 0$ (`DescartesSteiner.tex`, line 1151):
$(X', \widehat{Y}') = (7, 9)$, $(t, k) = (9, 4)$ gives $0 < X_1 = 15 < 17 = \widehat{Y}_1 + k$,
$t - 2 k = 1 > 0$, and $7(21 - 36) + 81 = -24 < 0$, while $c_2 = 16 > 9 = c_3$. -/
theorem caseIII_conjecture_ineq_counterexample_113 :
    Nat.Prime 113 ∧ 113 % 8 = 1 ∧
      (7, 9) ∈ posFundProperIndefSolutions 113 ∧
      (9, 4) ∈ posProperDefSolutions 113 ∧
      0 < (9 : ℤ) - 2 * 4 ∧
      familyIIOrbit 7 9 1 = ![15, 13] ∧
      (0 : ℤ) < 15 ∧ (15 : ℤ) < 13 + 4 ∧
      (7 : ℤ) * (3 * 7 - 4 * 9) + 9 ^ 2 = -24 ∧
      (7 : ℤ) * (3 * 7 - 4 * 9) + 9 ^ 2 < 0 ∧
      IsDSTriple 1 9 16 ∧ dsRoot 1 9 16 = 13 ∧
      ((13 + 4 - 15) / 2 = 1 ∧ (13 + 4 + 15) / 2 = 16 ∧ (13 + 9 - 4) / 2 = 9) := by
  refine ⟨by decide, by decide, ?_, ?_, by norm_num, ?_, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_, by decide⟩
  · rw [mem_posFundProperIndefSolutions]; exact ⟨by decide, by decide, by decide, by norm_num⟩
  · rw [mem_posProperDefSolutions]; exact ⟨by decide, by decide, by decide, by decide⟩
  · rw [familyIIOrbit_one]; norm_num
  · exact IsDSTriple.of_dsQuadSum_eq_sq (q := 13) (by decide) (by decide) (by decide) (by decide)
  · exact dsRoot_eq_of_dsQuadSum_eq_sq (by decide)

/-- Counterexample at prime $a = 41 \equiv 1 \pmod 8$ to Lang's standalone inequality
$X'(3 X' - 4 \widehat{Y}') + t^2 \ge 0$: $(X', \widehat{Y}') = (3, 5)$, $(t, k) = (3, 4)$ gives
$X_1 = 11 < 13 = \widehat{Y}_1 + k$ and $3(9 - 20) + 9 = -24 < 0$, while $c_2 = 12 > 4 = c_3$. -/
theorem caseIII_conjecture_ineq_counterexample_41 :
    Nat.Prime 41 ∧ 41 % 8 = 1 ∧
      (3, 5) ∈ posFundProperIndefSolutions 41 ∧
      (3, 4) ∈ posProperDefSolutions 41 ∧
      familyIIOrbit 3 5 1 = ![11, 9] ∧
      (0 : ℤ) < 11 ∧ (11 : ℤ) < 9 + 4 ∧
      (3 : ℤ) * (3 * 3 - 4 * 5) + 3 ^ 2 = -24 ∧
      (3 : ℤ) * (3 * 3 - 4 * 5) + 3 ^ 2 < 0 ∧
      IsDSTriple 1 4 12 ∧ dsRoot 1 4 12 = 8 ∧
      ((9 + 4 - 11) / 2 = 1 ∧ (9 + 4 + 11) / 2 = 12 ∧ (9 + 3 - 4) / 2 = 4) := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, ?_, by decide⟩
  · rw [mem_posFundProperIndefSolutions]; exact ⟨by decide, by decide, by decide, by norm_num⟩
  · rw [mem_posProperDefSolutions]; exact ⟨by decide, by decide, by decide, by decide⟩
  · rw [familyIIOrbit_one]; norm_num
  · exact IsDSTriple.of_dsQuadSum_eq_sq (q := 8) (by decide) (by decide) (by decide) (by decide)
  · exact dsRoot_eq_of_dsQuadSum_eq_sq (by decide)

/-! ### Proposition 9: Coprimality Equivalence and Complete Four-Type Classification -/

/-- Exact greatest common divisor equality $\gcd(c_1, c_2, c_3) = \gcd(\gcd(X, \widehat{Y}),
\gcd(t, k))$ for any Case iii parametrization. -/
theorem caseIII_gcd_eq_gcd {c₁ c₂ c₃ X Yhat t k : ℕ} (hk : 1 ≤ k) (hXY : X < Yhat + k)
    (hXt : X + 2 * k < t) (heq : (X : ℤ) ^ 2 - 2 * (Yhat : ℤ) ^ 2 = -((t : ℤ) ^ 2 + 2 * k ^ 2))
    (hc₁ : c₁ = (Yhat + k - X) / 2) (hc₂ : c₂ = (Yhat + k + X) / 2)
    (hc₃ : c₃ = (Yhat + t - k) / 2) :
    (c₁.gcd c₂).gcd c₃ = (X.gcd Yhat).gcd (t.gcd k) := by
  obtain ⟨hc1N, hc2N, hc3N, hq_sq⟩ := caseIII_pell_dsQuadSum_aux hXY hXt heq hc₁ hc₂ hc₃
  set d₁ := (c₁.gcd c₂).gcd c₃
  set d₂ := (X.gcd Yhat).gcd (t.gcd k)
  refine Nat.dvd_antisymm ?_ ?_
  · have hd₁ : d₁ ∣ c₁ := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have hd₂ : d₁ ∣ c₂ := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hd₃ : d₁ ∣ c₃ := Nat.gcd_dvd_right _ _
    have hd_sq : d₁ ^ 2 ∣ dsQuadSum c₁ c₂ c₃ := by
      rw [dsQuadSum_def]
      exact dvd_add (dvd_add (by rw [sq]; exact mul_dvd_mul hd₁ hd₂)
        (by rw [sq]; exact mul_dvd_mul hd₁ hd₃)) (by rw [sq]; exact mul_dvd_mul hd₂ hd₃)
    have hd_q : d₁ ∣ c₃ + k := (Nat.pow_dvd_pow_iff two_ne_zero).mp (hq_sq ▸ hd_sq)
    have hd_k : d₁ ∣ k := (Nat.dvd_add_right hd₃).mp hd_q
    have hd_X : d₁ ∣ X := by rw [show X = c₂ - c₁ by omega]; exact Nat.dvd_sub hd₂ hd₁
    have hd_Y : d₁ ∣ Yhat :=
      (Nat.dvd_add_right hd_k).mp (by rw [show k + Yhat = c₁ + c₂ by omega]; exact dvd_add hd₁ hd₂)
    have hd_t : d₁ ∣ t := (Nat.dvd_add_right (dvd_add hd₁ hd₂)).mp
      (by rw [show c₁ + c₂ + t = 2 * (c₃ + k) by omega]; exact dvd_mul_of_dvd_right hd_q 2)
    exact Nat.dvd_gcd (Nat.dvd_gcd hd_X hd_Y) (Nat.dvd_gcd hd_t hd_k)
  · have hd₂_pos : 0 < d₂ :=
      Nat.gcd_pos_of_pos_right _ (Nat.gcd_pos_of_pos_right _ hk)
    obtain ⟨X', hX'⟩ := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    obtain ⟨Y', hY'⟩ := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    obtain ⟨t', ht'⟩ := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    obtain ⟨k', hk'⟩ := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    change X = d₂ * X' at hX'; change Yhat = d₂ * Y' at hY'
    change t = d₂ * t' at ht'; change k = d₂ * k' at hk'
    have heq' : (X' : ℤ) ^ 2 - 2 * (Y' : ℤ) ^ 2 = -((t' : ℤ) ^ 2 + 2 * (k' : ℤ) ^ 2) := by
      have hdZ : (0 : ℤ) < (d₂ : ℤ) ^ 2 := pow_pos (by exact_mod_cast hd₂_pos) 2
      have hmul : (d₂ : ℤ) ^ 2 * ((X' : ℤ) ^ 2 - 2 * (Y' : ℤ) ^ 2) =
          (d₂ : ℤ) ^ 2 * (-((t' : ℤ) ^ 2 + 2 * (k' : ℤ) ^ 2)) := by
        calc (d₂ : ℤ) ^ 2 * ((X' : ℤ) ^ 2 - 2 * (Y' : ℤ) ^ 2)
            = (X : ℤ) ^ 2 - 2 * (Yhat : ℤ) ^ 2 := by rw [hX', hY']; push_cast; ring
          _ = -((t : ℤ) ^ 2 + 2 * (k : ℤ) ^ 2) := heq
          _ = (d₂ : ℤ) ^ 2 * (-((t' : ℤ) ^ 2 + 2 * (k' : ℤ) ^ 2)) := by
            rw [ht', hk']; push_cast; ring
      exact mul_left_cancel₀ hdZ.ne' hmul
    obtain ⟨hev1', hev2', hev3', _⟩ := even_add_sub_of_caseIII_pell heq'
    rw [Int.even_iff] at hev1' hev2' hev3'
    have hXY' : X' ≤ Y' + k' := Nat.le_of_mul_le_mul_left
      (by rw [Nat.mul_add, ← hY', ← hk', ← hX']; exact hXY.le) hd₂_pos
    have hkt' : k' ≤ Y' + t' := Nat.le_of_mul_le_mul_left
      (by rw [Nat.mul_add, ← hY', ← ht', ← hk']; omega) hd₂_pos
    obtain ⟨u₁, hu₁⟩ : 2 ∣ Y' + k' - X' := ⟨(Y' + k' - X') / 2, by zify [hXY'] at *; omega⟩
    obtain ⟨u₂, hu₂⟩ : 2 ∣ Y' + k' + X' := ⟨(Y' + k' + X') / 2, by omega⟩
    obtain ⟨u₃, hu₃⟩ : 2 ∣ Y' + t' - k' := ⟨(Y' + t' - k') / 2, by zify [hkt'] at *; omega⟩
    have hc₁_eq : c₁ = d₂ * u₁ := by
      have : 2 * c₁ = 2 * (d₂ * u₁) := by
        rw [hc1N, hX', hY', hk', ← Nat.mul_add, ← Nat.mul_sub, hu₁]; ring
      omega
    have hc₂_eq : c₂ = d₂ * u₂ := by
      have : 2 * c₂ = 2 * (d₂ * u₂) := by rw [hc2N, hX', hY', hk', ← mul_add, ← mul_add, hu₂]; ring
      omega
    have hc₃_eq : c₃ = d₂ * u₃ := by
      have : 2 * c₃ = 2 * (d₂ * u₃) := by
        rw [hc3N, hY', ht', hk', ← Nat.mul_add, ← Nat.mul_sub, hu₃]; ring
      omega
    exact Nat.dvd_gcd (Nat.dvd_gcd ⟨u₁, hc₁_eq⟩ ⟨u₂, hc₂_eq⟩) ⟨u₃, hc₃_eq⟩

/-- Primitivity equivalence for Case iii: $\gcd(c_1, c_2, c_3) = 1$ if and only if
$\gcd(X, \widehat{Y})$ and $\gcd(t, k)$ are coprime. -/
theorem caseIII_gcd_one_iff_coprime {c₁ c₂ c₃ X Yhat t k : ℕ} (hk : 1 ≤ k) (hXY : X < Yhat + k)
    (hXt : X + 2 * k < t) (heq : (X : ℤ) ^ 2 - 2 * (Yhat : ℤ) ^ 2 = -((t : ℤ) ^ 2 + 2 * k ^ 2))
    (hc₁ : c₁ = (Yhat + k - X) / 2) (hc₂ : c₂ = (Yhat + k + X) / 2)
    (hc₃ : c₃ = (Yhat + t - k) / 2) :
    (c₁.gcd c₂).gcd c₃ = 1 ↔ (Int.gcd (X : ℤ) (Yhat : ℤ)).Coprime (Int.gcd (t : ℤ) (k : ℤ)) := by
  rw [caseIII_gcd_eq_gcd hk hXY hXt heq hc₁ hc₂ hc₃]
  simp only [Int.gcd_natCast_natCast, Nat.Coprime]

/-- Combined factorization predicate for a primitive Case iii ($q > c_3$) $DS$-triple
$(c_1, c_2, c_3)$ arising from $a = g_1^2 g_2^2 b$, proper Family I representative
$(X', \widehat{Y}') \in \mathrm{posFundProperIndefSolutions}(g_2^2 b)$, and proper positive
definite solution $(t', k') \in \mathrm{posProperDefSolutions}(g_1^2 b)$. -/
def IsCaseIIIFactorization (c₁ c₂ c₃ g₁ g₂ b X' Yhat' t' k' : ℕ) : Prop :=
  g₁.Coprime g₂ ∧ Odd g₁ ∧ Odd g₂ ∧ 1 ≤ b ∧
    (∀ p ∈ g₁.primeFactors, p % 8 = 1 ∨ p % 8 = 3) ∧
    (∀ p ∈ g₂.primeFactors, p % 8 = 1 ∨ p % 8 = 7) ∧
    (¬ (4 ∣ b) ∧ ∀ p ∈ b.primeFactors, p ≠ 2 → p % 8 = 1) ∧
    (X', Yhat') ∈ posFundProperIndefSolutions (g₂ ^ 2 * b) ∧
    (t', k') ∈ posProperDefSolutions (g₁ ^ 2 * b) ∧
    g₁ * X' + 2 * (g₂ * k') < g₂ * t' ∧
    c₁ = (g₁ * Yhat' + g₂ * k' - g₁ * X') / 2 ∧
    c₂ = (g₁ * Yhat' + g₂ * k' + g₁ * X') / 2 ∧
    c₃ = (g₁ * Yhat' + g₂ * t' - g₂ * k') / 2

theorem isCaseIIIFactorization_def (c₁ c₂ c₃ g₁ g₂ b X' Yhat' t' k' : ℕ) :
    IsCaseIIIFactorization c₁ c₂ c₃ g₁ g₂ b X' Yhat' t' k' =
      (g₁.Coprime g₂ ∧ Odd g₁ ∧ Odd g₂ ∧ 1 ≤ b ∧
        (∀ p ∈ g₁.primeFactors, p % 8 = 1 ∨ p % 8 = 3) ∧
        (∀ p ∈ g₂.primeFactors, p % 8 = 1 ∨ p % 8 = 7) ∧
        (¬ (4 ∣ b) ∧ ∀ p ∈ b.primeFactors, p ≠ 2 → p % 8 = 1) ∧
        (X', Yhat') ∈ posFundProperIndefSolutions (g₂ ^ 2 * b) ∧
        (t', k') ∈ posProperDefSolutions (g₁ ^ 2 * b) ∧
        g₁ * X' + 2 * (g₂ * k') < g₂ * t' ∧
        c₁ = (g₁ * Yhat' + g₂ * k' - g₁ * X') / 2 ∧
        c₂ = (g₁ * Yhat' + g₂ * k' + g₁ * X') / 2 ∧
        c₃ = (g₁ * Yhat' + g₂ * t' - g₂ * k') / 2) := by
  rfl

@[simp, grind =]
theorem isCaseIIIFactorization_iff (c₁ c₂ c₃ g₁ g₂ b X' Yhat' t' k' : ℕ) :
    IsCaseIIIFactorization c₁ c₂ c₃ g₁ g₂ b X' Yhat' t' k' ↔
      g₁.Coprime g₂ ∧ Odd g₁ ∧ Odd g₂ ∧ 1 ≤ b ∧
        (∀ p ∈ g₁.primeFactors, p % 8 = 1 ∨ p % 8 = 3) ∧
        (∀ p ∈ g₂.primeFactors, p % 8 = 1 ∨ p % 8 = 7) ∧
        (¬ (4 ∣ b) ∧ ∀ p ∈ b.primeFactors, p ≠ 2 → p % 8 = 1) ∧
        (X', Yhat') ∈ posFundProperIndefSolutions (g₂ ^ 2 * b) ∧
        (t', k') ∈ posProperDefSolutions (g₁ ^ 2 * b) ∧
        g₁ * X' + 2 * (g₂ * k') < g₂ * t' ∧
        c₁ = (g₁ * Yhat' + g₂ * k' - g₁ * X') / 2 ∧
        c₂ = (g₁ * Yhat' + g₂ * k' + g₁ * X') / 2 ∧
        c₃ = (g₁ * Yhat' + g₂ * t' - g₂ * k') / 2 := by
  rfl

private theorem isCaseIIIFactorization_witness {c₁ c₂ c₃ g₁ g₂ b X' Yhat' t' k' : ℕ}
    (hcop : g₁.Coprime g₂) (hodd₁ : Odd g₁) (hodd₂ : Odd g₂) (hb : 1 ≤ b)
    (hX' : 0 < X') (hXY' : X' < Yhat') (hcopXY : X'.Coprime Yhat')
    (heq_indef : (X' : ℤ) ^ 2 - 2 * (Yhat' : ℤ) ^ 2 = -((g₂ ^ 2 * b : ℕ) : ℤ))
    (ht' : 0 < t') (hk' : 0 < k') (hcoptk : t'.Coprime k')
    (heq_def : t' ^ 2 + 2 * k' ^ 2 = g₁ ^ 2 * b)
    (hXt : g₁ * X' + 2 * (g₂ * k') < g₂ * t')
    (hc₁ : c₁ = (g₁ * Yhat' + g₂ * k' - g₁ * X') / 2)
    (hc₂ : c₂ = (g₁ * Yhat' + g₂ * k' + g₁ * X') / 2)
    (hc₃ : c₃ = (g₁ * Yhat' + g₂ * t' - g₂ * k') / 2) :
    IsCaseIIIFactorization c₁ c₂ c₃ g₁ g₂ b X' Yhat' t' k' ∧ 2 ≤ g₂ ^ 2 * b := by
  have hge2_indef : 2 ≤ g₂ ^ 2 * b := by
    have heqZ : (X' : ℤ) ^ 2 - 2 * (Yhat' : ℤ) ^ 2 = -((g₂ : ℤ) ^ 2 * b) := by
      simpa only [Nat.cast_mul, Nat.cast_pow] using heq_indef
    zify
    nlinarith only [heqZ, show (1 : ℤ) ≤ X' by exact_mod_cast hX',
      show (X' : ℤ) + 1 ≤ Yhat' by exact_mod_cast hXY']
  have hge2_def : 2 ≤ g₁ ^ 2 * b := by nlinarith only [heq_def, ht', hk']
  have hcond_indef := (exists_properIndef_iff hge2_indef).mp
    ⟨(X' : ℤ), (Yhat' : ℤ), Nat.isCoprime_iff_coprime.mpr hcopXY,
      by exact_mod_cast (hX'.trans hXY'), heq_indef⟩
  have hcond_def := (exists_properDef_iff hge2_def).mp
    ⟨(t' : ℤ), (k' : ℤ), Nat.isCoprime_iff_coprime.mpr hcoptk,
      by exact_mod_cast hk', by exact_mod_cast heq_def⟩
  have hg₁_primes : ∀ p ∈ g₁.primeFactors, p % 8 = 1 ∨ p % 8 = 3 := fun p hp ↦
    hcond_def.2 p (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      dvd_mul_of_dvd_left (dvd_pow (Nat.dvd_of_mem_primeFactors hp) two_ne_zero) b,
      by positivity⟩) fun h2 ↦ by
        have := h2 ▸ Nat.dvd_of_mem_primeFactors hp; rw [Nat.odd_iff] at hodd₁; omega
  have hg₂_primes : ∀ p ∈ g₂.primeFactors, p % 8 = 1 ∨ p % 8 = 7 := fun p hp ↦
    hcond_indef.2 p (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      dvd_mul_of_dvd_left (dvd_pow (Nat.dvd_of_mem_primeFactors hp) two_ne_zero) b,
      by positivity⟩) fun h2 ↦ by
        have := h2 ▸ Nat.dvd_of_mem_primeFactors hp; rw [Nat.odd_iff] at hodd₂; omega
  have hb_not4 : ¬ (4 ∣ b) := fun h4 ↦ hcond_def.1 (dvd_mul_of_dvd_right h4 (g₁ ^ 2))
  have hb_primes : ∀ p ∈ b.primeFactors, p ≠ 2 → p % 8 = 1 := fun p hp hp2 ↦ by
    have h1 := hcond_indef.2 p (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) (g₂ ^ 2), by positivity⟩) hp2
    have h2 := hcond_def.2 p (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) (g₁ ^ 2), by positivity⟩) hp2
    omega
  rw [isCaseIIIFactorization_iff]
  exact ⟨⟨hcop, hodd₁, hodd₂, hb, hg₁_primes, hg₂_primes, ⟨hb_not4, hb_primes⟩,
    mem_posFundProperIndefSolutions.mpr ⟨hX', hXY', hcopXY, heq_indef⟩,
    mem_posProperDefSolutions.mpr ⟨ht', hk', hcoptk, heq_def⟩, hXt, hc₁, hc₂, hc₃⟩,
    hge2_indef⟩

private theorem caseIII_factorization_aux {c₁ c₂ c₃ X Yhat t k : ℕ}
    (hprim : IsPrimitiveDSTriple c₁ c₂ c₃) (hX : 0 < X) (hY : 0 < Yhat) (ht : 0 < t)
    (hk : 1 ≤ k) (hXY : X < Yhat + k) (hXt : X + 2 * k < t)
    (heq : (X : ℤ) ^ 2 - 2 * (Yhat : ℤ) ^ 2 = -((t : ℤ) ^ 2 + 2 * (k : ℤ) ^ 2))
    (hc₁ : c₁ = (Yhat + k - X) / 2) (hc₂ : c₂ = (Yhat + k + X) / 2)
    (hc₃ : c₃ = (Yhat + t - k) / 2) {g₁ g₂ b X' Yhat' t' k' : ℕ}
    (hg₁ : g₁ = X.gcd Yhat) (hg₂ : g₂ = t.gcd k)
    (hb : b = (t ^ 2 + 2 * k ^ 2) / (g₁ * g₂) ^ 2)
    (hX' : X' = X / g₁) (hYhat' : Yhat' = Yhat / g₁) (ht' : t' = t / g₂) (hk' : k' = k / g₂) :
    IsCaseIIIFactorization c₁ c₂ c₃ g₁ g₂ b X' Yhat' t' k' ∧
      2 ≤ g₂ ^ 2 * b ∧
      t' ^ 2 + 2 * k' ^ 2 = g₁ ^ 2 * b ∧
      (X' : ℤ) ^ 2 - 2 * (Yhat' : ℤ) ^ 2 = -((g₂ ^ 2 * b : ℕ) : ℤ) := by
  have hcop_g : g₁.Coprime g₂ := by
    rw [hg₁, hg₂]
    have h := (caseIII_gcd_one_iff_coprime hk hXY hXt heq hc₁ hc₂ hc₃).mp hprim.gcd_eq_one
    simpa only [Int.gcd_natCast_natCast] using h
  have hX_lt_Yhat : X < Yhat := by
    by_contra! hYX
    have hbad := (caseIII_not_X_ge_Yhat (by exact_mod_cast hY) (by exact_mod_cast hYX)
      (by exact_mod_cast ht.le) (by exact_mod_cast hk) heq).2.2
    omega
  have hg₁_pos : 0 < g₁ := hg₁ ▸ Nat.gcd_pos_of_pos_left Yhat hX
  have hg₂_pos : 0 < g₂ := hg₂ ▸ Nat.gcd_pos_of_pos_right t hk
  have hX_mul : g₁ * X' = X := by rw [hX', hg₁]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_left X Yhat)
  have hY_mul : g₁ * Yhat' = Yhat := by
    rw [hYhat', hg₁]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_right X Yhat)
  have ht_mul : g₂ * t' = t := by rw [ht', hg₂]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_left t k)
  have hk_mul : g₂ * k' = k := by rw [hk', hg₂]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_right t k)
  have hcop_XY' : X'.Coprime Yhat' := by
    have h := Nat.gcd_mul_left g₁ X' Yhat'
    rw [hX_mul, hY_mul, ← hg₁] at h
    exact Nat.eq_of_mul_eq_mul_left hg₁_pos (h.symm.trans (Nat.mul_one g₁).symm)
  have hcop_tk' : t'.Coprime k' := by
    have h := Nat.gcd_mul_left g₂ t' k'
    rw [ht_mul, hk_mul, ← hg₂] at h
    exact Nat.eq_of_mul_eq_mul_left hg₂_pos (h.symm.trans (Nat.mul_one g₂).symm)
  have hodd₁ : Odd g₁ := by
    rw [Nat.odd_iff]; by_contra h2
    have hd2_g1 : 2 ∣ g₁ := by omega
    obtain ⟨a, ha⟩ := dvd_trans hd2_g1 (hg₁ ▸ Nat.gcd_dvd_left X Yhat)
    have hd2_Y : 2 ∣ Yhat := dvd_trans hd2_g1 (hg₁ ▸ Nat.gcd_dvd_right X Yhat)
    obtain ⟨hev1, _, _, _⟩ := even_add_sub_of_caseIII_pell heq; rw [Int.even_iff] at hev1
    have hd2_k : 2 ∣ k := by omega
    have hd2_t : 2 ∣ t := by
      rcases Nat.even_or_odd t with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨m, by omega⟩
      · exfalso; rw [ha, hm] at heq; push_cast at heq; ring_nf at heq; omega
    have := Nat.dvd_gcd hd2_g1 (hg₂ ▸ Nat.dvd_gcd hd2_t hd2_k); rw [hcop_g] at this; omega
  have hodd₂ : Odd g₂ := by
    rw [Nat.odd_iff]; by_contra h2
    have hd2_g2 : 2 ∣ g₂ := by omega
    obtain ⟨a, ha⟩ := dvd_trans hd2_g2 (hg₂ ▸ Nat.gcd_dvd_left t k)
    have hd2_k : 2 ∣ k := dvd_trans hd2_g2 (hg₂ ▸ Nat.gcd_dvd_right t k)
    have hd2_X : 2 ∣ X := by
      rcases Nat.even_or_odd X with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨m, by omega⟩
      · exfalso; rw [ha, hm] at heq; push_cast at heq; ring_nf at heq; omega
    obtain ⟨hev1, _, _, _⟩ := even_add_sub_of_caseIII_pell heq; rw [Int.even_iff] at hev1
    have hd2_Y : 2 ∣ Yhat := by omega
    have := Nat.dvd_gcd (hg₁ ▸ Nat.dvd_gcd hd2_X hd2_Y) hd2_g2; rw [hcop_g] at this; omega
  have ha_indef : ((t ^ 2 + 2 * k ^ 2 : ℕ) : ℤ) = 2 * (Yhat : ℤ) ^ 2 - (X : ℤ) ^ 2 := by
    push_cast; linarith only [heq]
  have hd_g1_a : g₁ ^ 2 ∣ t ^ 2 + 2 * k ^ 2 := by
    have haZ : ((t ^ 2 + 2 * k ^ 2 : ℕ) : ℤ) =
        (g₁ : ℤ) ^ 2 * (2 * (Yhat' : ℤ) ^ 2 - (X' : ℤ) ^ 2) := by
      rw [ha_indef, ← hX_mul, ← hY_mul]; push_cast; ring
    have hpos_rhs : 0 ≤ 2 * (Yhat' : ℤ) ^ 2 - (X' : ℤ) ^ 2 := by
      nlinarith only [haZ, show (0 : ℤ) < (g₁ : ℤ) ^ 2 by positivity,
        show (0 : ℤ) < ((t ^ 2 + 2 * k ^ 2 : ℕ) : ℤ) by positivity]
    refine ⟨(2 * (Yhat' : ℤ) ^ 2 - (X' : ℤ) ^ 2).toNat, ?_⟩
    zify; rw [Int.toNat_of_nonneg hpos_rhs]; exact haZ
  have hd_g2_a : g₂ ^ 2 ∣ t ^ 2 + 2 * k ^ 2 :=
    ⟨t' ^ 2 + 2 * k' ^ 2, by rw [← ht_mul, ← hk_mul]; ring⟩
  have hd_prod_a : (g₁ * g₂) ^ 2 ∣ t ^ 2 + 2 * k ^ 2 := by
    rw [mul_pow]; exact (hcop_g.pow 2 2).mul_dvd_of_dvd_of_dvd hd_g1_a hd_g2_a
  have ha_eq : g₁ ^ 2 * g₂ ^ 2 * b = t ^ 2 + 2 * k ^ 2 := by
    rw [hb, ← mul_pow]; exact Nat.mul_div_cancel' hd_prod_a
  have hb_pos : 1 ≤ b := Nat.pos_of_ne_zero fun hb0 ↦ by
    rw [hb0, mul_zero] at ha_eq; nlinarith only [ha_eq, hk]
  have heq_indef : (X' : ℤ) ^ 2 - 2 * (Yhat' : ℤ) ^ 2 = -((g₂ ^ 2 * b : ℕ) : ℤ) := by
    have hg1_posZ : (0 : ℤ) < (g₁ : ℤ) ^ 2 := pow_pos (by exact_mod_cast hg₁_pos) 2
    have hmul : (g₁ : ℤ) ^ 2 * ((X' : ℤ) ^ 2 - 2 * (Yhat' : ℤ) ^ 2) =
        (g₁ : ℤ) ^ 2 * (-((g₂ ^ 2 * b : ℕ) : ℤ)) := by
      calc (g₁ : ℤ) ^ 2 * ((X' : ℤ) ^ 2 - 2 * (Yhat' : ℤ) ^ 2)
          = (X : ℤ) ^ 2 - 2 * (Yhat : ℤ) ^ 2 := by rw [← hX_mul, ← hY_mul]; push_cast; ring
        _ = -((t ^ 2 + 2 * k ^ 2 : ℕ) : ℤ) := by push_cast; exact heq
        _ = -((g₁ ^ 2 * g₂ ^ 2 * b : ℕ) : ℤ) := by rw [← ha_eq]
        _ = (g₁ : ℤ) ^ 2 * (-((g₂ ^ 2 * b : ℕ) : ℤ)) := by push_cast; ring
    exact mul_left_cancel₀ hg1_posZ.ne' hmul
  have heq_def : t' ^ 2 + 2 * k' ^ 2 = g₁ ^ 2 * b := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hg₂_pos 2)
    calc g₂ ^ 2 * (t' ^ 2 + 2 * k' ^ 2) = t ^ 2 + 2 * k ^ 2 := by rw [← ht_mul, ← hk_mul]; ring
      _ = g₁ ^ 2 * g₂ ^ 2 * b := ha_eq.symm
      _ = g₂ ^ 2 * (g₁ ^ 2 * b) := by ring
  have hX'_pos : 0 < X' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hX_mul; omega
  have hXY' : X' < Yhat' := Nat.lt_of_mul_lt_mul_left (by rwa [hX_mul, hY_mul])
  have ht'_pos : 0 < t' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at ht_mul; omega
  have hk'_pos : 0 < k' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hk_mul; omega
  obtain ⟨hfac, hge2_indef⟩ := isCaseIIIFactorization_witness (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
    hcop_g hodd₁ hodd₂ hb_pos hX'_pos hXY' hcop_XY' heq_indef ht'_pos hk'_pos hcop_tk' heq_def
    (by rw [hX_mul, hk_mul, ht_mul]; exact hXt) (by rw [hc₁, hY_mul, hk_mul, hX_mul])
    (by rw [hc₂, hY_mul, hk_mul, hX_mul]) (by rw [hc₃, hY_mul, ht_mul, hk_mul])
  exact ⟨hfac, hge2_indef, heq_def, heq_indef⟩

/-- **Proposition 9 (Complete 4-Type Classification)**: a triple $(c_1, c_2, c_3)$ is a primitive
distinct Case iii $DS$-triple ($c_1 < c_2 < c_3 < q$) if and only if it arises from one of the four
mutually exclusive types — Type a ($g_1 = g_2 = 1$, $b \ge 3$), Type b ($g_1 > 1$, $g_2 = 1$,
$b \ge 3$), Type c ($g_1 = 1$, $g_2 > 1$, $b \ge 3$), or coprime-improper Type d ($g_1 > 1$,
$g_2 > 1$, $b \ge 1$) — where $(X', \widehat{Y}') \in \mathrm{posFundProperIndefSolutions}(g_2^2 b)$
is always the unique Family I $0 < X' < \widehat{Y}'$ orbit representative. -/
theorem caseIII_type_classification (c₁ c₂ c₃ : ℕ) :
    (IsPrimitiveDSTriple c₁ c₂ c₃ ∧ c₁ < c₂ ∧ c₂ < c₃ ∧ c₃ < dsRoot c₁ c₂ c₃) ↔
      ∃ g₁ g₂ b X' Yhat' t' k' : ℕ,
        IsCaseIIIFactorization c₁ c₂ c₃ g₁ g₂ b X' Yhat' t' k' ∧
          ((g₁ = 1 ∧ g₂ = 1 ∧ 3 ≤ b) ∨
           (1 < g₁ ∧ g₂ = 1 ∧ 3 ≤ b) ∨
           (g₁ = 1 ∧ 1 < g₂ ∧ 3 ≤ b) ∨
           (1 < g₁ ∧ 1 < g₂)) := by
  constructor
  · rintro ⟨hprim, h₁₂, h₂₃, h₃q⟩
    obtain ⟨X, Yhat, t, k, hX, hY, ht, hk, hXY, hXt, heq, _, hc₁, hc₂, hc₃, _⟩ :=
      (caseIII_curvatures_from_pell c₁ c₂ c₃).mp ⟨hprim.isDSTriple, h₁₂, h₂₃, h₃q⟩
    obtain ⟨hfac, _, heq_def, heq_indef⟩ :=
      caseIII_factorization_aux hprim hX hY ht hk hXY hXt heq hc₁ hc₂ hc₃
        rfl rfl rfl rfl rfl rfl rfl
    have hmem_indef := hfac.2.2.2.2.2.2.2.1
    have hmem_def := hfac.2.2.2.2.2.2.2.2.1
    obtain ⟨hX'_pos, hXY', _, _⟩ := mem_posFundProperIndefSolutions.mp hmem_indef
    obtain ⟨ht'_pos, hk'_pos, _, _⟩ := mem_posProperDefSolutions.mp hmem_def
    dsimp only at hX'_pos hXY' ht'_pos hk'_pos
    have hg₁_pos : 1 ≤ X.gcd Yhat := Nat.gcd_pos_of_pos_left Yhat hX
    have hg₂_pos : 1 ≤ t.gcd k := Nat.gcd_pos_of_pos_right t hk
    refine ⟨X.gcd Yhat, t.gcd k, (t ^ 2 + 2 * k ^ 2) / (X.gcd Yhat * t.gcd k) ^ 2,
      X / X.gcd Yhat, Yhat / X.gcd Yhat, t / t.gcd k, k / t.gcd k, hfac, ?_⟩
    have h3_def (h1 : X.gcd Yhat = 1) :
        3 ≤ (t ^ 2 + 2 * k ^ 2) / (X.gcd Yhat * t.gcd k) ^ 2 := by
      have hlhs : 3 ≤ (t / t.gcd k) ^ 2 + 2 * (k / t.gcd k) ^ 2 := by
        nlinarith only [ht'_pos, hk'_pos]
      have hrhs : X.gcd Yhat ^ 2 * ((t ^ 2 + 2 * k ^ 2) / (X.gcd Yhat * t.gcd k) ^ 2) =
          (t ^ 2 + 2 * k ^ 2) / (X.gcd Yhat * t.gcd k) ^ 2 := by
        conv_lhs => lhs; rw [h1, one_pow]
        exact one_mul _
      linarith only [hlhs, hrhs, heq_def]
    have h3_indef (h2 : t.gcd k = 1) :
        3 ≤ (t ^ 2 + 2 * k ^ 2) / (X.gcd Yhat * t.gcd k) ^ 2 := by
      have hge7 : (7 : ℤ) ≤ 2 * ((Yhat / X.gcd Yhat : ℕ) : ℤ) ^ 2 -
          ((X / X.gcd Yhat : ℕ) : ℤ) ^ 2 := by
        nlinarith only [show (1 : ℤ) ≤ (X / X.gcd Yhat : ℕ) by exact_mod_cast hX'_pos,
          show ((X / X.gcd Yhat : ℕ) : ℤ) + 1 ≤ (Yhat / X.gcd Yhat : ℕ) by exact_mod_cast hXY']
      have hrhs : (((t.gcd k ^ 2 * ((t ^ 2 + 2 * k ^ 2) /
          (X.gcd Yhat * t.gcd k) ^ 2) : ℕ) : ℤ)) =
          (((t ^ 2 + 2 * k ^ 2) / (X.gcd Yhat * t.gcd k) ^ 2 : ℕ) : ℤ) := by
        conv_lhs => arg 1; lhs; rw [h2, one_pow]
        rw [one_mul]
      have h7 : (7 : ℤ) ≤ ((t ^ 2 + 2 * k ^ 2) / (X.gcd Yhat * t.gcd k) ^ 2 : ℕ) := by
        linarith only [hge7, hrhs, heq_indef]
      omega
    rcases eq_or_lt_of_le hg₁_pos with hg₁_1 | hg₁_gt <;>
      rcases eq_or_lt_of_le hg₂_pos with hg₂_1 | hg₂_gt
    · exact Or.inl ⟨hg₁_1.symm, hg₂_1.symm, h3_def hg₁_1.symm⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hg₁_1.symm, hg₂_gt, h3_def hg₁_1.symm⟩))
    · exact Or.inr (Or.inl ⟨hg₁_gt, hg₂_1.symm, h3_indef hg₂_1.symm⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨hg₁_gt, hg₂_gt⟩))
  · rintro ⟨g₁, g₂, b, X', Yhat', t', k', hfac, _⟩
    rw [isCaseIIIFactorization_iff] at hfac
    obtain ⟨hcop_g, hodd₁, hodd₂, _, _, _, _, hmem_indef, hmem_def, hXt, hc₁, hc₂, hc₃⟩ := hfac
    obtain ⟨hX'_pos, hXY', hcop_XY', heq_indef⟩ := mem_posFundProperIndefSolutions.mp hmem_indef
    obtain ⟨ht'_pos, hk'_pos, hcop_tk', heq_def⟩ := mem_posProperDefSolutions.mp hmem_def
    have hg₁_pos : 0 < g₁ := by rw [Nat.odd_iff] at hodd₁; omega
    have hg₂_pos : 0 < g₂ := by rw [Nat.odd_iff] at hodd₂; omega
    have hX_pos : 0 < g₁ * X' := Nat.mul_pos hg₁_pos hX'_pos
    have hk_pos : 1 ≤ g₂ * k' := Nat.mul_pos hg₂_pos hk'_pos
    have hXY : g₁ * X' < g₁ * Yhat' + g₂ * k' := by
      have : g₁ * X' < g₁ * Yhat' := Nat.mul_lt_mul_of_pos_left hXY' hg₁_pos
      omega
    have heq : ((g₁ * X' : ℕ) : ℤ) ^ 2 - 2 * ((g₁ * Yhat' : ℕ) : ℤ) ^ 2 =
        -(((g₂ * t' : ℕ) : ℤ) ^ 2 + 2 * ((g₂ * k' : ℕ) : ℤ) ^ 2) := by
      have hdefZ : (t' : ℤ) ^ 2 + 2 * (k' : ℤ) ^ 2 = ((g₁ ^ 2 * b : ℕ) : ℤ) := by
        exact_mod_cast heq_def
      calc ((g₁ * X' : ℕ) : ℤ) ^ 2 - 2 * ((g₁ * Yhat' : ℕ) : ℤ) ^ 2
          = (g₁ : ℤ) ^ 2 * ((X' : ℤ) ^ 2 - 2 * (Yhat' : ℤ) ^ 2) := by push_cast; ring
        _ = -(g₁ : ℤ) ^ 2 * ((g₂ ^ 2 * b : ℕ) : ℤ) := by rw [heq_indef]; ring
        _ = -(g₂ : ℤ) ^ 2 * ((g₁ ^ 2 * b : ℕ) : ℤ) := by push_cast; ring
        _ = -(g₂ : ℤ) ^ 2 * ((t' : ℤ) ^ 2 + 2 * (k' : ℤ) ^ 2) := by rw [hdefZ]
        _ = -(((g₂ * t' : ℕ) : ℤ) ^ 2 + 2 * ((g₂ * k' : ℕ) : ℤ) ^ 2) := by push_cast; ring
    have hds := isDSTriple_caseIII_of_pell hX_pos hk_pos hXY hXt heq hc₁ hc₂ hc₃
    have hgcd_eq : (c₁.gcd c₂).gcd c₃ = 1 := by
      rw [caseIII_gcd_one_iff_coprime hk_pos hXY hXt heq hc₁ hc₂ hc₃]
      simp only [Int.gcd_natCast_natCast]
      have hg₁_eq : (g₁ * X').gcd (g₁ * Yhat') = g₁ := by rw [Nat.gcd_mul_left, hcop_XY', mul_one]
      have hg₂_eq : (g₂ * t').gcd (g₂ * k') = g₂ := by rw [Nat.gcd_mul_left, hcop_tk', mul_one]
      rwa [hg₁_eq, hg₂_eq]
    exact ⟨(isPrimitiveDSTriple_iff c₁ c₂ c₃).mpr ⟨hds.1, hgcd_eq⟩, hds.2.1, hds.2.2.1, hds.2.2.2.1⟩

/-- **Unique Family I representation across all 4 Case iii types**: for every primitive Case iii
$DS$-triple $(c_1, c_2, c_3)$, its reduced indefinite coordinates $(X', \widehat{Y}')$ belong to
$\mathrm{posFundProperIndefSolutions}(g_2^2 b)$ and coincide uniquely with the $i = 0$ Family I
orbit element `familyIOrbit X' Yhat' 0`. -/
theorem caseIII_unique_familyI_rep {c₁ c₂ c₃ : ℕ} (hprim : IsPrimitiveDSTriple c₁ c₂ c₃)
    (h₁₂ : c₁ < c₂) (h₂₃ : c₂ < c₃) (h₃q : c₃ < dsRoot c₁ c₂ c₃) :
    let X := c₂ - c₁
    let k := dsRoot c₁ c₂ c₃ - c₃
    let Yhat := c₁ + c₂ - k
    let t := 2 * dsRoot c₁ c₂ c₃ - (c₁ + c₂)
    let g₁ := X.gcd Yhat
    let g₂ := t.gcd k
    let b := (t ^ 2 + 2 * k ^ 2) / (g₁ * g₂) ^ 2
    let X' := X / g₁
    let Yhat' := Yhat / g₁
    (X', Yhat') ∈ posFundProperIndefSolutions (g₂ ^ 2 * b) ∧
      (X : ℤ) = (g₁ : ℤ) * familyIOrbit X' Yhat' 0 0 ∧
      (Yhat : ℤ) = (g₁ : ℤ) * familyIOrbit X' Yhat' 0 1 ∧
      ∀ n : ℤ, ∀ p ∈ fundProperIndefSolutions (g₂ ^ 2 * b),
        ![(X' : ℤ), (Yhat' : ℤ)] =
            ((matrixAutoPrimeSL ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![p.1, p.2] →
          n = 0 ∧ p = ((X' : ℤ), (Yhat' : ℤ)) ∧ 0 < p.1 := by
  dsimp only
  obtain ⟨X, Yhat, t, k, hX, hY, ht, hk, hXY, hXt, heq, _, hc₁, hc₂, hc₃, hroot⟩ :=
    (caseIII_curvatures_from_pell c₁ c₂ c₃).mp ⟨hprim.isDSTriple, h₁₂, h₂₃, h₃q⟩
  obtain ⟨hc1N, hc2N, hc3N, _⟩ := caseIII_pell_dsQuadSum_aux hXY hXt heq hc₁ hc₂ hc₃
  have hX_eq : c₂ - c₁ = X := by omega
  have hk_eq : (c₃ + k) - c₃ = k := by omega
  have hY_eq : c₁ + c₂ - k = Yhat := by omega
  have ht_eq : 2 * (c₃ + k) - (c₁ + c₂) = t := by omega
  rw [hroot, hk_eq, hX_eq, hY_eq, ht_eq]
  obtain ⟨hfac, hge2, _, _⟩ := caseIII_factorization_aux hprim hX hY ht hk hXY hXt heq
    hc₁ hc₂ hc₃ rfl rfl rfl rfl rfl rfl rfl
  rw [isCaseIIIFactorization_iff] at hfac
  have hmem := hfac.2.2.2.2.2.2.2.1
  obtain ⟨hX'_pos, hXY', hcop_XY', heq_indef⟩ := mem_posFundProperIndefSolutions.mp hmem
  dsimp only at hX'_pos hXY' hcop_XY'
  have hX_mul : X.gcd Yhat * (X / X.gcd Yhat) = X :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left X Yhat)
  have hY_mul : X.gcd Yhat * (Yhat / X.gcd Yhat) = Yhat :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right X Yhat)
  have hmem_fund : (((X / X.gcd Yhat : ℕ) : ℤ), ((Yhat / X.gcd Yhat : ℕ) : ℤ)) ∈
      fundProperIndefSolutions ((t.gcd k) ^ 2 *
        ((t ^ 2 + 2 * k ^ 2) / (X.gcd Yhat * t.gcd k) ^ 2)) :=
    mem_fundProperIndefSolutions.mpr ⟨Nat.isCoprime_iff_coprime.mpr hcop_XY',
      by dsimp only; rw [abs_of_pos (Nat.cast_pos.mpr hX'_pos)]; exact Int.ofNat_lt.mpr hXY',
      by dsimp only; exact Nat.cast_pos.mpr (hX'_pos.trans hXY'), heq_indef⟩
  refine ⟨hmem, by rw [familyIOrbit_zero_fst, ← Int.natCast_mul, hX_mul],
    by rw [familyIOrbit_zero_snd, ← Int.natCast_mul, hY_mul], fun n p hp hvec ↦ ?_⟩
  have huniq := existsUnique_zpow_fundProperIndefSolutions hge2
    (Nat.isCoprime_iff_coprime.mpr hcop_XY') (by exact_mod_cast (hX'_pos.trans hXY')) heq_indef
  have h0 : ((0 : ℤ), (((X / X.gcd Yhat : ℕ) : ℤ), ((Yhat / X.gcd Yhat : ℕ) : ℤ))) = (n, p) :=
    huniq.unique ⟨hmem_fund, by simp⟩ ⟨hp, hvec⟩
  have hn0 : n = 0 := (Prod.mk.inj h0).1.symm
  have hp_eq : p = (((X / X.gcd Yhat : ℕ) : ℤ), ((Yhat / X.gcd Yhat : ℕ) : ℤ)) :=
    (Prod.mk.inj h0).2.symm
  exact ⟨hn0, hp_eq, by rw [hp_eq]; dsimp only; exact Nat.cast_pos.mpr hX'_pos⟩

/-! ### Proposition 9 Counterexamples and Example 14 -/

private theorem caseIII_triple_fac_witness (c₁ c₂ c₃ q g₁ g₂ b X' Yhat' t' k' : ℕ)
    (c₄m c₄p : ℤ) (hc₁p : 0 < c₁ := by decide) (h₁₂ : c₁ < c₂ := by decide)
    (h₂₃ : c₂ < c₃ := by decide) (h₃q : c₃ < q := by decide)
    (hq : dsQuadSum c₁ c₂ c₃ = q ^ 2 := by decide) (hgcd : (c₁.gcd c₂).gcd c₃ = 1 := by decide)
    (hc₄m : (c₁ : ℤ) + c₂ + c₃ - 2 * q = c₄m := by decide)
    (hc₄p : (c₁ : ℤ) + c₂ + c₃ + 2 * q = c₄p := by decide)
    (hcop : g₁.Coprime g₂ := by decide) (hodd₁ : Odd g₁ := by decide)
    (hodd₂ : Odd g₂ := by decide) (hb : 1 ≤ b := by decide)
    (hX' : 0 < X' := by decide) (hXY' : X' < Yhat' := by decide)
    (hcopXY : X'.Coprime Yhat' := by decide)
    (heq_indef : (X' : ℤ) ^ 2 - 2 * (Yhat' : ℤ) ^ 2 = -((g₂ ^ 2 * b : ℕ) : ℤ) := by decide)
    (ht' : 0 < t' := by decide) (hk' : 0 < k' := by decide) (hcoptk : t'.Coprime k' := by decide)
    (heq_def : t' ^ 2 + 2 * k' ^ 2 = g₁ ^ 2 * b := by decide)
    (hXt : g₁ * X' + 2 * (g₂ * k') < g₂ * t' := by decide)
    (hc₁ : c₁ = (g₁ * Yhat' + g₂ * k' - g₁ * X') / 2 := by decide)
    (hc₂ : c₂ = (g₁ * Yhat' + g₂ * k' + g₁ * X') / 2 := by decide)
    (hc₃ : c₃ = (g₁ * Yhat' + g₂ * t' - g₂ * k') / 2 := by decide) :
    IsPrimitiveDSTriple c₁ c₂ c₃ ∧ c₁ < c₂ ∧ c₂ < c₃ ∧ c₃ < dsRoot c₁ c₂ c₃ ∧
      dsRoot c₁ c₂ c₃ = q ∧ fourthCurvatureMinus c₁ c₂ c₃ = c₄m ∧
      fourthCurvaturePlus c₁ c₂ c₃ = c₄p ∧
      IsCaseIIIFactorization c₁ c₂ c₃ g₁ g₂ b X' Yhat' t' k' := by
  have hr := dsRoot_eq_of_dsQuadSum_eq_sq hq
  refine ⟨IsPrimitiveDSTriple.of_dsQuadSum_eq_sq hc₁p h₁₂.le h₂₃.le hq hgcd,
    h₁₂, h₂₃, hr ▸ h₃q, hr, ?_, ?_, ?_⟩
  · rw [fourthCurvatureMinus_eq_of_dsQuadSum_eq_sq hq]; exact hc₄m
  · rw [fourthCurvaturePlus_eq_of_dsQuadSum_eq_sq hq]; exact hc₄p
  · exact (isCaseIIIFactorization_witness hcop hodd₁ hodd₂ hb hX' hXY' hcopXY heq_indef
      ht' hk' hcoptk heq_def hXt hc₁ hc₂ hc₃).1

private theorem eq_of_subset_posFundProperIndefSolutions {a : ℕ} (ha : 3 ≤ a)
    {S : Finset (ℕ × ℕ)} (hsub : S ⊆ posFundProperIndefSolutions a) (hne : S.Nonempty)
    (hcard : 2 ^ (primeFactorsMod8Count 1 a + primeFactorsMod8Count 7 a - 1) ≤ S.card) :
    posFundProperIndefSolutions a = S := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨h1, h2, h3, h4⟩ := mem_posFundProperIndefSolutions.mp (hsub hp)
  have hsol : (fundProperIndefSolutions a).Nonempty := ⟨((p.1 : ℤ), (p.2 : ℤ)),
    mem_fundProperIndefSolutions.mpr ⟨Nat.isCoprime_iff_coprime.mpr h3,
      by dsimp only; rw [abs_of_pos (Nat.cast_pos.mpr h1)]; exact Int.ofNat_lt.mpr h2,
      by dsimp only; exact Nat.cast_pos.mpr (h1.trans h2), h4⟩⟩
  have hc := (card_posFundProperIndefSolutions ha hsol).2.2
  exact (Finset.eq_of_subset_of_card_le hsub (hc.trans_le hcard)).symm

private theorem eq_of_subset_posProperDefSolutions {a : ℕ} (ha : 3 ≤ a)
    {S : Finset (ℕ × ℕ)} (hsub : S ⊆ posProperDefSolutions a) (hne : S.Nonempty)
    (hcard : 2 ^ (primeFactorsMod8Count 1 a + primeFactorsMod8Count 3 a - 1) ≤ S.card) :
    posProperDefSolutions a = S := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨h1, h2, h3, h4⟩ := mem_posProperDefSolutions.mp (hsub hp)
  have hsol : (properDefSolutions a).Nonempty := ⟨((p.1 : ℤ), (p.2 : ℤ)),
    mem_properDefSolutions.mpr ⟨Nat.isCoprime_iff_coprime.mpr h3,
      by dsimp only; exact Nat.cast_pos.mpr h2, by dsimp only; exact_mod_cast h4⟩⟩
  have hc := (card_posProperDefSolutions ha hsol).2.2
  exact (Finset.eq_of_subset_of_card_le hsub (hc.trans_le hcard)).symm

private theorem primeFactorsMod8Count_prime_ite {r p : ℕ} (hp : Nat.Prime p) :
    primeFactorsMod8Count r p = if p % 8 = r then 1 else 0 := by
  split_ifs with h
  · exact primeFactorsMod8Count_prime_of_eq hp h
  · exact primeFactorsMod8Count_prime_of_ne hp h

private theorem mod8Sum_pow1 (a p e r₁ r₂ s : ℕ) (hap : a = p ^ e := by decide)
    (he : 0 < e := by decide) (hp : Nat.Prime p := by decide)
    (hs : (if p % 8 = r₁ then 1 else 0) + (if p % 8 = r₂ then 1 else 0) = s := by decide) :
    primeFactorsMod8Count r₁ a + primeFactorsMod8Count r₂ a = s := by
  rw [hap, primeFactorsMod8Count_pow he, primeFactorsMod8Count_pow he,
    primeFactorsMod8Count_prime_ite hp, primeFactorsMod8Count_prime_ite hp, hs]

private theorem mod8Sum_pow2 (a p e q f r₁ r₂ s : ℕ) (hap : a = p ^ e * q ^ f := by decide)
    (he : 0 < e := by decide) (hf : 0 < f := by decide) (hp : Nat.Prime p := by decide)
    (hq : Nat.Prime q := by decide) (hcop : p.Coprime q := by decide)
    (hs : (if p % 8 = r₁ then 1 else 0) + (if q % 8 = r₁ then 1 else 0) +
      ((if p % 8 = r₂ then 1 else 0) + (if q % 8 = r₂ then 1 else 0)) = s := by decide) :
    primeFactorsMod8Count r₁ a + primeFactorsMod8Count r₂ a = s := by
  have h (r : ℕ) : primeFactorsMod8Count r a =
      (if p % 8 = r then 1 else 0) + (if q % 8 = r then 1 else 0) := by
    rw [hap, primeFactorsMod8Count_mul_of_coprime (hcop.pow e f), primeFactorsMod8Count_pow he,
      primeFactorsMod8Count_pow hf, primeFactorsMod8Count_prime_ite hp,
      primeFactorsMod8Count_prime_ite hq]
  rw [h r₁, h r₂, hs]

private theorem mod8Sum_pow3 (a p e q f u g r₁ r₂ s : ℕ)
    (hap : a = p ^ e * q ^ f * u ^ g := by decide) (he : 0 < e := by decide)
    (hf : 0 < f := by decide) (hg : 0 < g := by decide) (hp : Nat.Prime p := by decide)
    (hq : Nat.Prime q := by decide) (hu : Nat.Prime u := by decide)
    (hpq : p.Coprime q := by decide) (hpu : p.Coprime u := by decide)
    (hqu : q.Coprime u := by decide)
    (hs : (if p % 8 = r₁ then 1 else 0) + (if q % 8 = r₁ then 1 else 0) +
      (if u % 8 = r₁ then 1 else 0) + ((if p % 8 = r₂ then 1 else 0) +
      (if q % 8 = r₂ then 1 else 0) + (if u % 8 = r₂ then 1 else 0)) = s := by decide) :
    primeFactorsMod8Count r₁ a + primeFactorsMod8Count r₂ a = s := by
  have h (r : ℕ) : primeFactorsMod8Count r a =
      (if p % 8 = r then 1 else 0) + (if q % 8 = r then 1 else 0) +
        (if u % 8 = r then 1 else 0) := by
    rw [hap, primeFactorsMod8Count_mul_of_coprime ((hpu.pow e g).mul_left (hqu.pow f g)),
      primeFactorsMod8Count_mul_of_coprime (hpq.pow e f), primeFactorsMod8Count_pow he,
      primeFactorsMod8Count_pow hf, primeFactorsMod8Count_pow hg,
      primeFactorsMod8Count_prime_ite hp, primeFactorsMod8Count_prime_ite hq,
      primeFactorsMod8Count_prime_ite hu]
  rw [h r₁, h r₂, hs]

private theorem posIndef_singleton (a x y : ℕ)
    (hcnt : primeFactorsMod8Count 1 a + primeFactorsMod8Count 7 a = 1)
    (ha : 3 ≤ a := by decide) (hx : 0 < x := by decide) (hxy : x < y := by decide)
    (hcop : x.Coprime y := by decide)
    (heq : (x : ℤ) ^ 2 - 2 * (y : ℤ) ^ 2 = -(a : ℤ) := by decide) :
    posFundProperIndefSolutions a = {(x, y)} := by
  refine eq_of_subset_posFundProperIndefSolutions ha
    (Finset.singleton_subset_iff.mpr (mem_posFundProperIndefSolutions.mpr ⟨hx, hxy, hcop, heq⟩))
    (by simp) ?_
  rw [hcnt, Finset.card_singleton]; decide

private theorem posIndef_pair (a x₁ y₁ x₂ y₂ : ℕ)
    (hcnt : primeFactorsMod8Count 1 a + primeFactorsMod8Count 7 a = 2)
    (ha : 3 ≤ a := by decide) (hne : (x₁, y₁) ≠ (x₂, y₂) := by decide)
    (hx₁ : 0 < x₁ := by decide) (hxy₁ : x₁ < y₁ := by decide) (hcop₁ : x₁.Coprime y₁ := by decide)
    (heq₁ : (x₁ : ℤ) ^ 2 - 2 * (y₁ : ℤ) ^ 2 = -(a : ℤ) := by decide)
    (hx₂ : 0 < x₂ := by decide) (hxy₂ : x₂ < y₂ := by decide) (hcop₂ : x₂.Coprime y₂ := by decide)
    (heq₂ : (x₂ : ℤ) ^ 2 - 2 * (y₂ : ℤ) ^ 2 = -(a : ℤ) := by decide) :
    posFundProperIndefSolutions a = {(x₁, y₁), (x₂, y₂)} := by
  refine eq_of_subset_posFundProperIndefSolutions ha (Finset.insert_subset_iff.mpr
    ⟨mem_posFundProperIndefSolutions.mpr ⟨hx₁, hxy₁, hcop₁, heq₁⟩, Finset.singleton_subset_iff.mpr
      (mem_posFundProperIndefSolutions.mpr ⟨hx₂, hxy₂, hcop₂, heq₂⟩)⟩) (by simp) ?_
  rw [hcnt, Finset.card_pair hne]; decide

private theorem posDef_singleton (a t k : ℕ)
    (hcnt : primeFactorsMod8Count 1 a + primeFactorsMod8Count 3 a = 1)
    (ha : 3 ≤ a := by decide) (ht : 0 < t := by decide) (hk : 0 < k := by decide)
    (hcop : t.Coprime k := by decide) (heq : t ^ 2 + 2 * k ^ 2 = a := by decide) :
    posProperDefSolutions a = {(t, k)} := by
  refine eq_of_subset_posProperDefSolutions ha
    (Finset.singleton_subset_iff.mpr (mem_posProperDefSolutions.mpr ⟨ht, hk, hcop, heq⟩))
    (by simp) ?_
  rw [hcnt, Finset.card_singleton]; decide

private theorem posDef_pair (a t₁ k₁ t₂ k₂ : ℕ)
    (hcnt : primeFactorsMod8Count 1 a + primeFactorsMod8Count 3 a = 2)
    (ha : 3 ≤ a := by decide) (hne : (t₁, k₁) ≠ (t₂, k₂) := by decide)
    (ht₁ : 0 < t₁ := by decide) (hk₁ : 0 < k₁ := by decide) (hcop₁ : t₁.Coprime k₁ := by decide)
    (heq₁ : t₁ ^ 2 + 2 * k₁ ^ 2 = a := by decide) (ht₂ : 0 < t₂ := by decide)
    (hk₂ : 0 < k₂ := by decide) (hcop₂ : t₂.Coprime k₂ := by decide)
    (heq₂ : t₂ ^ 2 + 2 * k₂ ^ 2 = a := by decide) :
    posProperDefSolutions a = {(t₁, k₁), (t₂, k₂)} := by
  refine eq_of_subset_posProperDefSolutions ha (Finset.insert_subset_iff.mpr
    ⟨mem_posProperDefSolutions.mpr ⟨ht₁, hk₁, hcop₁, heq₁⟩, Finset.singleton_subset_iff.mpr
      (mem_posProperDefSolutions.mpr ⟨ht₂, hk₂, hcop₂, heq₂⟩)⟩) (by simp) ?_
  rw [hcnt, Finset.card_pair hne]; decide

private theorem posDef_four (a t₁ k₁ t₂ k₂ t₃ k₃ t₄ k₄ : ℕ)
    (hcnt : primeFactorsMod8Count 1 a + primeFactorsMod8Count 3 a = 3)
    (ha : 3 ≤ a := by decide)
    (hcard : ({(t₁, k₁), (t₂, k₂), (t₃, k₃), (t₄, k₄)} : Finset (ℕ × ℕ)).card = 4 := by
      decide)
    (ht₁ : 0 < t₁ := by decide) (hk₁ : 0 < k₁ := by decide) (hcop₁ : t₁.Coprime k₁ := by decide)
    (heq₁ : t₁ ^ 2 + 2 * k₁ ^ 2 = a := by decide) (ht₂ : 0 < t₂ := by decide)
    (hk₂ : 0 < k₂ := by decide) (hcop₂ : t₂.Coprime k₂ := by decide)
    (heq₂ : t₂ ^ 2 + 2 * k₂ ^ 2 = a := by decide) (ht₃ : 0 < t₃ := by decide)
    (hk₃ : 0 < k₃ := by decide) (hcop₃ : t₃.Coprime k₃ := by decide)
    (heq₃ : t₃ ^ 2 + 2 * k₃ ^ 2 = a := by decide) (ht₄ : 0 < t₄ := by decide)
    (hk₄ : 0 < k₄ := by decide) (hcop₄ : t₄.Coprime k₄ := by decide)
    (heq₄ : t₄ ^ 2 + 2 * k₄ ^ 2 = a := by decide) :
    posProperDefSolutions a = {(t₁, k₁), (t₂, k₂), (t₃, k₃), (t₄, k₄)} := by
  refine eq_of_subset_posProperDefSolutions ha (Finset.insert_subset_iff.mpr
    ⟨mem_posProperDefSolutions.mpr ⟨ht₁, hk₁, hcop₁, heq₁⟩, Finset.insert_subset_iff.mpr
      ⟨mem_posProperDefSolutions.mpr ⟨ht₂, hk₂, hcop₂, heq₂⟩, Finset.insert_subset_iff.mpr
        ⟨mem_posProperDefSolutions.mpr ⟨ht₃, hk₃, hcop₃, heq₃⟩, Finset.singleton_subset_iff.mpr
          (mem_posProperDefSolutions.mpr ⟨ht₄, hk₄, hcop₄, heq₄⟩)⟩⟩⟩) (by simp) ?_
  rw [hcnt, hcard]; decide

/-- **Proposition 9 Type d Counterexample**: the primitive distinct Case iii $DS$-triple
$[55, 67, 82]$ ($q = 117 > 82$, $k = 35$, $[c_{4,-}, c_{4,+}] = [-30, 438]$) has $g_1 = 3$,
$g_2 = 7$, $b = 34$, $(X', \widehat{Y}') = (4, 29)$, and $(t', k') = (16, 5)$ ($a = 14994$),
disproving the claim that only Types a, b, and c occur. -/
theorem caseIII_type_d_counterexample_55_67_82 :
    IsPrimitiveDSTriple 55 67 82 ∧ 55 < 67 ∧ 67 < 82 ∧ 82 < dsRoot 55 67 82 ∧
      dsRoot 55 67 82 = 117 ∧ fourthCurvatureMinus 55 67 82 = -30 ∧
      fourthCurvaturePlus 55 67 82 = 438 ∧
      IsCaseIIIFactorization 55 67 82 3 7 34 4 29 16 5 ∧ (1 < 3 ∧ 1 < 7) := by
  have ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    caseIII_triple_fac_witness 55 67 82 117 3 7 34 4 29 16 5 (-30) 438
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, by decide⟩

/-- Type d counterexample with $b = 1$: $[583, 610, 658]$ ($q = 1068$) arises from $g_1 = 27$,
$g_2 = 41$, $b = 1$, $(X', \widehat{Y}') = (1, 29)$, and $(t', k') = (23, 10)$. -/
theorem caseIII_type_d_b_one_583_610_658 :
    IsPrimitiveDSTriple 583 610 658 ∧ 583 < 610 ∧ 610 < 658 ∧ 658 < dsRoot 583 610 658 ∧
      dsRoot 583 610 658 = 1068 ∧
      IsCaseIIIFactorization 583 610 658 27 41 1 1 29 23 10 ∧ (1 < 27 ∧ 1 < 41) := by
  have ⟨h1, h2, h3, h4, h5, _, _, h8⟩ :=
    caseIII_triple_fac_witness 583 610 658 1068 27 41 1 1 29 23 10 (-285) 3987
  exact ⟨h1, h2, h3, h4, h5, h8, by decide⟩

/-- Type d counterexample with $b = 2$: $[12, 148, 157]$ ($q = 164$) arises from $g_1 = 17$,
$g_2 = 7$, $b = 2$, $(X', \widehat{Y}') = (8, 9)$, and $(t', k') = (24, 1)$. -/
theorem caseIII_type_d_b_two_12_148_157 :
    IsPrimitiveDSTriple 12 148 157 ∧ 12 < 148 ∧ 148 < 157 ∧ 157 < dsRoot 12 148 157 ∧
      dsRoot 12 148 157 = 164 ∧
      IsCaseIIIFactorization 12 148 157 17 7 2 8 9 24 1 ∧ (1 < 17 ∧ 1 < 7) := by
  have ⟨h1, h2, h3, h4, h5, _, _, h8⟩ :=
    caseIII_triple_fac_witness 12 148 157 164 17 7 2 8 9 24 1 (-11) 645
  exact ⟨h1, h2, h3, h4, h5, h8, by decide⟩

/-- **Proposition 9 Shared-Prime Counterexample**: in Type b triple $[77, 128, 149]$
($q = 201$, $[c_{4,-}, c_{4,+}] = [-48, 756]$, $a = 44217 = 51^2 \cdot 17$), the prime
$17 \equiv 1 \pmod 8$ divides both $A = g_1 = 51$ and $\tilde{a} = b = 17$. -/
theorem caseIII_shared_prime_counterexample_77_128_149 :
    IsPrimitiveDSTriple 77 128 149 ∧ 77 < 128 ∧ 128 < 149 ∧ 149 < dsRoot 77 128 149 ∧
      dsRoot 77 128 149 = 201 ∧ fourthCurvatureMinus 77 128 149 = -48 ∧
      fourthCurvaturePlus 77 128 149 = 756 ∧
      IsCaseIIIFactorization 77 128 149 51 1 17 1 3 197 52 ∧
      (Nat.Prime 17 ∧ 17 % 8 = 1 ∧ 17 ∣ 51 ∧ 17 ∣ 17) := by
  have ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    caseIII_triple_fac_witness 77 128 149 201 51 1 17 1 3 197 52 (-48) 756
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, by decide⟩

/-- **Example 14 Type a i)** ($a = 578 = 2 \cdot 17^2$): unique $(X, \widehat{Y}) = (12, 19)$,
$(t, k) = (24, 1)$, triple $[4, 16, 21]$ ($[-3, 85]$), and Family II $(40, 33)$ failing
$X < t - 2 k = 22$. -/
theorem example_14_type_a_578 :
    posFundProperIndefSolutions 578 = {(12, 19)} ∧
      posProperDefSolutions 578 = {(24, 1)} ∧
      IsPrimitiveDSTriple 4 16 21 ∧ dsRoot 4 16 21 = 22 ∧
      fourthCurvatureMinus 4 16 21 = -3 ∧ fourthCurvaturePlus 4 16 21 = 85 ∧
      IsCaseIIIFactorization 4 16 21 1 1 578 12 19 24 1 ∧
      familyIIOrbit 12 19 1 = ![40, 33] ∧ ¬ ((40 : ℤ) < 24 - 2 * 1) := by
  have ⟨h1, _, _, _, h5, h6, h7, h8⟩ :=
    caseIII_triple_fac_witness 4 16 21 22 1 1 578 12 19 24 1 (-3) 85
  exact ⟨posIndef_singleton 578 12 19 (mod8Sum_pow2 578 2 1 17 2 1 7 1),
    posDef_singleton 578 24 1 (mod8Sum_pow2 578 2 1 17 2 1 3 1), h1, h5, h6, h7, h8,
    by rw [familyIIOrbit_one]; norm_num, by omega⟩

/-- **Example 14 Type a ii)** ($a = 697 = 17 \cdot 41$): two Family I solutions $(5, 19)$ and
$(19, 23)$, two $(t, k)$ pairs $(25, 6)$ and $(7, 18)$, leaving only $[10, 15, 19]$ ($[-6, 94]$),
while Family II elements $(61, 47)$ and $(35, 31)$ fail $X < 13$. -/
theorem example_14_type_a_697 :
    posFundProperIndefSolutions 697 = {(5, 19), (19, 23)} ∧
      posProperDefSolutions 697 = {(25, 6), (7, 18)} ∧
      (7 : ℤ) - 2 * 18 < 0 ∧ ¬ ((19 : ℤ) < 25 - 2 * 6) ∧
      IsPrimitiveDSTriple 10 15 19 ∧ dsRoot 10 15 19 = 25 ∧
      fourthCurvatureMinus 10 15 19 = -6 ∧ fourthCurvaturePlus 10 15 19 = 94 ∧
      IsCaseIIIFactorization 10 15 19 1 1 697 5 19 25 6 ∧
      familyIIOrbit 5 19 1 = ![61, 47] ∧ ¬ ((61 : ℤ) < 25 - 2 * 6) ∧
      familyIIOrbit 19 23 1 = ![35, 31] ∧ ¬ ((35 : ℤ) < 25 - 2 * 6) := by
  have ⟨h1, _, _, _, h5, h6, h7, h8⟩ :=
    caseIII_triple_fac_witness 10 15 19 25 1 1 697 5 19 25 6 (-6) 94
  exact ⟨posIndef_pair 697 5 19 19 23 (mod8Sum_pow2 697 17 1 41 1 1 7 2),
    posDef_pair 697 25 6 7 18 (mod8Sum_pow2 697 17 1 41 1 1 3 2), by omega, by omega, h1, h5, h6,
    h7, h8, by rw [familyIIOrbit_one]; norm_num, by omega,
    by rw [familyIIOrbit_one]; norm_num, by omega⟩

/-- **Example 14 Type a iii)** ($a = 4913 = 17^3$): $(X, \widehat{Y}) = (55, 63)$ and
$(t, k) = (45, 38)$ with $t - 2 k = -31 < 0$, so no Type a triple arises; Family II $(87, 79)$
satisfies $0 < 87 < 79 + 38$ yet fails $87 < -31$. -/
theorem example_14_type_a_4913 :
    posFundProperIndefSolutions 4913 = {(55, 63)} ∧
      posProperDefSolutions 4913 = {(45, 38)} ∧ ((45 : ℤ) - 2 * 38 < 0) ∧
      (∀ c₁ c₂ c₃ X' Yhat' t' k',
        IsCaseIIIFactorization c₁ c₂ c₃ 1 1 4913 X' Yhat' t' k' → False) ∧
      familyIIOrbit 55 63 1 = ![87, 79] ∧ (0 < 87 ∧ 87 < 79 + 38) ∧
      ¬ ((87 : ℤ) < 45 - 2 * 38) := by
  have hdef := posDef_singleton 4913 45 38 (mod8Sum_pow1 4913 17 3 1 3 1)
  refine ⟨posIndef_singleton 4913 55 63 (mod8Sum_pow1 4913 17 3 1 7 1), hdef, by omega, ?_,
    by rw [familyIIOrbit_one]; norm_num, by decide, by omega⟩
  intro c₁ c₂ c₃ X' Yhat' t' k' hfac
  rw [isCaseIIIFactorization_iff] at hfac
  obtain ⟨_, _, _, _, _, _, _, _, hm2, hXt, _⟩ := hfac
  rw [one_pow, one_mul, hdef, Finset.mem_singleton] at hm2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm2; omega

/-- **Example 14 Type a iv)** ($a = 11849 = 17^2 \cdot 41$): $(X, \widehat{Y}) \in \{(3, 77),
(101, 105)\}$, $(t, k) \in \{(93, 40), (99, 32)\}$, giving $[57, 60, 65]$ ($q = 105$, $[-28, 392]$)
and $[53, 56, 72]$ ($q = 104$, $[-27, 389]$); Family II $(299, 225)$ and $(117, 113)$ fail. -/
theorem example_14_type_a_11849 :
    posFundProperIndefSolutions 11849 = {(3, 77), (101, 105)} ∧
      posProperDefSolutions 11849 = {(93, 40), (99, 32)} ∧
      (¬ (101 + 2 * 40 < 93) ∧ ¬ (101 + 2 * 32 < 99)) ∧
      IsPrimitiveDSTriple 57 60 65 ∧ dsRoot 57 60 65 = 105 ∧
      fourthCurvatureMinus 57 60 65 = -28 ∧ fourthCurvaturePlus 57 60 65 = 392 ∧
      IsCaseIIIFactorization 57 60 65 1 1 11849 3 77 93 40 ∧
      IsPrimitiveDSTriple 53 56 72 ∧ dsRoot 53 56 72 = 104 ∧
      fourthCurvatureMinus 53 56 72 = -27 ∧ fourthCurvaturePlus 53 56 72 = 389 ∧
      IsCaseIIIFactorization 53 56 72 1 1 11849 3 77 99 32 ∧
      familyIIOrbit 3 77 1 = ![299, 225] ∧ familyIIOrbit 101 105 1 = ![117, 113] ∧
      (¬ ((299 : ℤ) < 35) ∧ ¬ ((117 : ℤ) < 35)) := by
  have ⟨h1a, _, _, _, h5a, h6a, h7a, h8a⟩ :=
    caseIII_triple_fac_witness 57 60 65 105 1 1 11849 3 77 93 40 (-28) 392
  have ⟨h1b, _, _, _, h5b, h6b, h7b, h8b⟩ :=
    caseIII_triple_fac_witness 53 56 72 104 1 1 11849 3 77 99 32 (-27) 389
  exact ⟨posIndef_pair 11849 3 77 101 105 (mod8Sum_pow2 11849 17 2 41 1 1 7 2),
    posDef_pair 11849 93 40 99 32 (mod8Sum_pow2 11849 17 2 41 1 1 3 2), by omega,
    h1a, h5a, h6a, h7a, h8a, h1b, h5b, h6b, h7b, h8b, by rw [familyIIOrbit_one]; norm_num,
    by rw [familyIIOrbit_one]; norm_num, by omega⟩

/-- **Example 14 Type b i)** ($a = 3^2 \cdot 73 = 657$): $A = 3$, $\tilde{a} = 73$,
$(X', \widehat{Y}') = (5, 7)$, $(t, k) \in \{(25, 4), (23, 8)\}$, yielding $[5, 20, 21]$
($[-4, 96]$), and Family II $(13, 11)$ fails. -/
theorem example_14_type_b_657 :
    posFundProperIndefSolutions 73 = {(5, 7)} ∧
      posProperDefSolutions 657 = {(25, 4), (23, 8)} ∧ ¬ (3 * 5 + 2 * 8 < 23) ∧
      IsPrimitiveDSTriple 5 20 21 ∧ dsRoot 5 20 21 = 25 ∧
      fourthCurvatureMinus 5 20 21 = -4 ∧ fourthCurvaturePlus 5 20 21 = 96 ∧
      IsCaseIIIFactorization 5 20 21 3 1 73 5 7 25 4 ∧
      familyIIOrbit 5 7 1 = ![13, 11] ∧ (1 : ℤ) - 2 * 6 < 0 ∧ ¬ (3 * 13 < 25 - 2 * 4) := by
  have ⟨h1, _, _, _, h5, h6, h7, h8⟩ :=
    caseIII_triple_fac_witness 5 20 21 25 3 1 73 5 7 25 4 (-4) 96
  exact ⟨posIndef_singleton 73 5 7 (mod8Sum_pow1 73 73 1 1 7 1),
    posDef_pair 657 25 4 23 8 (mod8Sum_pow2 657 3 2 73 1 1 3 2), by decide,
    h1, h5, h6, h7, h8, by rw [familyIIOrbit_one]; norm_num, by omega, by omega⟩

/-- **Example 14 Type b minimal instance** ($a = 3^2 \cdot 41 = 369$): $A = 3$, $\tilde{a} = 41$,
$(X', \widehat{Y}') = (3, 5)$, $(t, k) \in \{(13, 10), (19, 2)\}$, yielding $[4, 13, 16]$
($q = 18$, $[-3, 69]$). -/
theorem example_14_type_b_369 :
    posFundProperIndefSolutions 41 = {(3, 5)} ∧
      posProperDefSolutions 369 = {(13, 10), (19, 2)} ∧
      IsPrimitiveDSTriple 4 13 16 ∧ dsRoot 4 13 16 = 18 ∧
      fourthCurvatureMinus 4 13 16 = -3 ∧ fourthCurvaturePlus 4 13 16 = 69 ∧
      IsCaseIIIFactorization 4 13 16 3 1 41 3 5 19 2 := by
  have ⟨h1, _, _, _, h5, h6, h7, h8⟩ :=
    caseIII_triple_fac_witness 4 13 16 18 3 1 41 3 5 19 2 (-3) 69
  exact ⟨posIndef_singleton 41 3 5 (mod8Sum_pow1 41 41 1 1 7 1),
    posDef_pair 369 13 10 19 2 (mod8Sum_pow2 369 3 2 41 1 1 3 2), h1, h5, h6, h7, h8⟩

/-- **Example 14 Type b ii–iii)** ($a = 3^2 \cdot 17^3 = 44217$): $(t, k) \in \{(107, 128),
(197, 52)\}$; splitting $A = 51, \tilde{a} = 17$ yields $[77, 128, 149]$ ($[-48, 756]$), while
splitting $A = 3, \tilde{a} = 4913$ yields no $DS$-triple; Family II $(9, 7)$, $(459, 357)$, and
$(261, 237)$ fail. -/
theorem example_14_type_b_44217 :
    posProperDefSolutions 44217 = {(107, 128), (197, 52)} ∧
      posFundProperIndefSolutions 17 = {(1, 3)} ∧
      posFundProperIndefSolutions 4913 = {(55, 63)} ∧
      IsPrimitiveDSTriple 77 128 149 ∧ dsRoot 77 128 149 = 201 ∧
      fourthCurvatureMinus 77 128 149 = -48 ∧ fourthCurvaturePlus 77 128 149 = 756 ∧
      IsCaseIIIFactorization 77 128 149 51 1 17 1 3 197 52 ∧
      (∀ c₁ c₂ c₃ X' Yhat' t' k',
        IsCaseIIIFactorization c₁ c₂ c₃ 3 1 4913 X' Yhat' t' k' → False) ∧
      familyIIOrbit 1 3 1 = ![9, 7] ∧ familyIIOrbit 55 63 1 = ![87, 79] ∧
      ((3 : ℤ) - 2 * 2 < 0 ∧ ¬ (51 * 9 < (197 : ℤ) - 2 * 52) ∧
        ¬ (3 * 87 < (197 : ℤ) - 2 * 52)) := by
  have hdef := posDef_pair 44217 107 128 197 52 (mod8Sum_pow2 44217 3 2 17 3 1 3 2)
  have hind4913 := example_14_type_a_4913.1
  have h := caseIII_shared_prime_counterexample_77_128_149
  refine ⟨hdef, posIndef_singleton 17 1 3 (mod8Sum_pow1 17 17 1 1 7 1), hind4913, h.1,
    h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, ?_,
    by rw [familyIIOrbit_one]; norm_num, by rw [familyIIOrbit_one]; norm_num, by omega⟩
  intro c₁ c₂ c₃ X' Yhat' t' k' hfac
  rw [isCaseIIIFactorization_iff] at hfac
  obtain ⟨_, _, _, _, _, _, _, hm1, hm2, hXt, _⟩ := hfac
  rw [one_pow, one_mul, hind4913, Finset.mem_singleton] at hm1
  rw [show 3 ^ 2 * 4913 = 44217 by norm_num, hdef, Finset.mem_insert,
    Finset.mem_singleton] at hm2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm1
  rcases hm2 with h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;> omega

/-- **Example 14 Type b iv)** ($a = 3^2 \cdot 17^2 \cdot 41 = 106641$): all four proper $(t, k)$
solutions $(29, 230), (67, 226), (227, 166), (253, 146)$ have $t < 2 k$, so neither splitting
$(A, \tilde{a}) = (51, 41)$ nor $(3, 11849)$ yields a $DS$-triple; Family II elements
$(11, 9)$ (scaled $(561, 459)$) and $(897, 675)$, $(351, 339)$ fail. -/
theorem example_14_type_b_106641 :
    posProperDefSolutions 106641 = {(29, 230), (67, 226), (227, 166), (253, 146)} ∧
      posFundProperIndefSolutions 41 = {(3, 5)} ∧
      posFundProperIndefSolutions 11849 = {(3, 77), (101, 105)} ∧
      (∀ c₁ c₂ c₃ X' Yhat' t' k',
        IsCaseIIIFactorization c₁ c₂ c₃ 51 1 41 X' Yhat' t' k' → False) ∧
      (∀ c₁ c₂ c₃ X' Yhat' t' k',
        IsCaseIIIFactorization c₁ c₂ c₃ 3 1 11849 X' Yhat' t' k' → False) ∧
      familyIIOrbit 3 5 1 = ![11, 9] ∧ 51 * 11 = 561 ∧ 51 * 9 = 459 ∧
      3 * 299 = 897 ∧ 3 * 225 = 675 ∧ 3 * 117 = 351 ∧ 3 * 113 = 339 := by
  have hdef := posDef_four 106641 29 230 67 226 227 166 253 146
    (mod8Sum_pow3 106641 3 2 17 2 41 1 1 3 3)
  have hno {g₁ b : ℕ} (hb : g₁ ^ 2 * b = 106641) :
      ∀ c₁ c₂ c₃ X' Yhat' t' k', IsCaseIIIFactorization c₁ c₂ c₃ g₁ 1 b X' Yhat' t' k' → False := by
    intro c₁ c₂ c₃ X' Yhat' t' k' hfac
    rw [isCaseIIIFactorization_iff] at hfac
    obtain ⟨_, _, _, _, _, _, _, _, hm2, hXt, _⟩ := hfac
    rw [hb, hdef] at hm2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm2
    rcases hm2 with h | h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;> omega
  exact ⟨hdef, example_14_type_b_369.1, example_14_type_a_11849.1, hno (by norm_num),
    hno (by norm_num), by rw [familyIIOrbit_one]; norm_num, by decide⟩

/-- **Example 14 Type c i)** ($a = 7^2 \cdot 34 = 1666$): $A = 7$, $\tilde{a} = 34$,
$(\tilde{t}, \tilde{k}) = (4, 3)$ giving $(t, k) = (28, 21)$ with $t - 2 k = -14 < 0$, so
$(X, \widehat{Y}) \in \{(4, 29), (16, 31)\}$ yields no $DS$-triple; Family II $(104, 79)$ and
$(76, 61)$ fail. -/
theorem example_14_type_c_1666 :
    posProperDefSolutions 34 = {(4, 3)} ∧
      posFundProperIndefSolutions 1666 = {(4, 29), (16, 31)} ∧
      (∀ c₁ c₂ c₃ X' Yhat' t' k',
        IsCaseIIIFactorization c₁ c₂ c₃ 1 7 34 X' Yhat' t' k' → False) ∧
      familyIIOrbit 4 29 1 = ![104, 79] ∧ familyIIOrbit 16 31 1 = ![76, 61] := by
  have hdef := posDef_singleton 34 4 3 (mod8Sum_pow2 34 2 1 17 1 1 3 1)
  refine ⟨hdef, posIndef_pair 1666 4 29 16 31 (mod8Sum_pow3 1666 7 2 2 1 17 1 1 7 2), ?_,
    by rw [familyIIOrbit_one]; norm_num, by rw [familyIIOrbit_one]; norm_num⟩
  intro c₁ c₂ c₃ X' Yhat' t' k' hfac
  rw [isCaseIIIFactorization_iff] at hfac
  obtain ⟨_, _, _, _, _, _, _, _, hm2, hXt, _⟩ := hfac
  rw [one_pow, one_mul, hdef, Finset.mem_singleton] at hm2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm2; omega

/-- **Example 14 Type c ii)** (minimal Type c instance, $a = 7^2 \cdot 89 = 4361$): $A = 7$,
$\tilde{a} = 89$, $(\tilde{t}, \tilde{k}) = (9, 2)$, $(X, \widehat{Y}) \in \{(29, 51), (51, 59)\}$,
yielding $[18, 47, 50]$ ($[-13, 243]$); Family II $(117, 95)$ and $(83, 75)$ fail $X < 35$. -/
theorem example_14_type_c_4361 :
    posProperDefSolutions 89 = {(9, 2)} ∧
      posFundProperIndefSolutions 4361 = {(29, 51), (51, 59)} ∧
      ¬ (51 + 2 * (7 * 2) < 7 * 9) ∧
      IsPrimitiveDSTriple 18 47 50 ∧ dsRoot 18 47 50 = 64 ∧
      fourthCurvatureMinus 18 47 50 = -13 ∧ fourthCurvaturePlus 18 47 50 = 243 ∧
      IsCaseIIIFactorization 18 47 50 1 7 89 29 51 9 2 ∧
      familyIIOrbit 29 51 1 = ![117, 95] ∧ familyIIOrbit 51 59 1 = ![83, 75] ∧
      (¬ ((117 : ℤ) < 7 * 9 - 2 * (7 * 2)) ∧ ¬ ((83 : ℤ) < 7 * 9 - 2 * (7 * 2))) := by
  have ⟨h1, _, _, _, h5, h6, h7, h8⟩ :=
    caseIII_triple_fac_witness 18 47 50 64 1 7 89 29 51 9 2 (-13) 243
  exact ⟨posDef_singleton 89 9 2 (mod8Sum_pow1 89 89 1 1 3 1),
    posIndef_pair 4361 29 51 51 59 (mod8Sum_pow2 4361 7 2 89 1 1 7 2), by decide,
    h1, h5, h6, h7, h8, by rw [familyIIOrbit_one]; norm_num,
    by rw [familyIIOrbit_one]; norm_num, by omega⟩

/-- **Example 14 Type c iii)** ($a = 7^2 \cdot 17^2 \cdot 2 = 28322$): the splittings
$A = 119, \tilde{a} = 2$ and $A = 17, \tilde{a} = 98$ fail (`posProperDefSolutions 2 = ∅`,
`properDefSolutions 98 = ∅`), while $A = 7, \tilde{a} = 578$ gives $(t, k) = (168, 7)$ and
two primitive $DS$-triples $[43, 87, 142]$ ($[-26, 570]$) and $[24, 120, 149]$ ($[-19, 605]$).
Also verifies the true first positive Family II elements `(360, 281)` and `(260, 219)` vs. the
source erratum values `(624, 457)` (which is `familyIOrbit 44 123 1`) and `(220, 219)`
($220^2 - 2 \cdot 219^2 = -47522 \ne -28322$). -/
theorem example_14_type_c_28322 :
    posProperDefSolutions 2 = ∅ ∧ properDefSolutions 98 = ∅ ∧
      posProperDefSolutions 578 = {(24, 1)} ∧
      posFundProperIndefSolutions 28322 = {(44, 123), (96, 137)} ∧
      IsPrimitiveDSTriple 43 87 142 ∧ dsRoot 43 87 142 = 149 ∧
      fourthCurvatureMinus 43 87 142 = -26 ∧ fourthCurvaturePlus 43 87 142 = 570 ∧
      IsCaseIIIFactorization 43 87 142 1 7 578 44 123 24 1 ∧
      IsPrimitiveDSTriple 24 120 149 ∧ dsRoot 24 120 149 = 156 ∧
      fourthCurvatureMinus 24 120 149 = -19 ∧ fourthCurvaturePlus 24 120 149 = 605 ∧
      IsCaseIIIFactorization 24 120 149 1 7 578 96 137 24 1 ∧
      familyIIOrbit 44 123 1 = ![360, 281] ∧ familyIOrbit 44 123 1 = ![624, 457] ∧
      familyIIOrbit 96 137 1 = ![260, 219] ∧ (220 : ℤ) ^ 2 - 2 * 219 ^ 2 = -47522 ∧
      (¬ ((360 : ℤ) < 154) ∧ ¬ ((260 : ℤ) < 154)) := by
  have h98 : properDefSolutions 98 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨hc, hk, heq⟩ := mem_properDefSolutions.mp hp
    have hcond := (exists_properDef_iff (a := 98) (by decide)).mp ⟨p.1, p.2, hc, hk, heq⟩
    have h7 : 7 % 8 = 1 ∨ 7 % 8 = 3 :=
      hcond.2 7 (Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩) (by decide)
    omega
  have ⟨h1a, _, _, _, h5a, h6a, h7a, h8a⟩ :=
    caseIII_triple_fac_witness 43 87 142 149 1 7 578 44 123 24 1 (-26) 570
  have ⟨h1b, _, _, _, h5b, h6b, h7b, h8b⟩ :=
    caseIII_triple_fac_witness 24 120 149 156 1 7 578 96 137 24 1 (-19) 605
  exact ⟨properDefSolutions_two.2, h98, example_14_type_a_578.2.1,
    posIndef_pair 28322 44 123 96 137 (mod8Sum_pow3 28322 7 2 17 2 2 1 1 7 2),
    h1a, h5a, h6a, h7a, h8a, h1b, h5b, h6b, h7b, h8b,
    by rw [familyIIOrbit_one]; norm_num, by rw [familyIOrbit_one]; norm_num,
    by rw [familyIIOrbit_one]; norm_num, by norm_num, by omega⟩

end Papers.arxiv_2503_08631

end
