module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihiro Higashitani, Masato Konoike,
   Norihiro Nakashima, Satoshi Ono, "Characteristic quasi-polynomials of deletions of Shi
   arrangements of type C and type D", arXiv:2509.02043, https://arxiv.org/abs/2509.02043.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02043.Defs
public import Papers.arxiv_2509_02043.ShiArrangement
public import Papers.arxiv_2509_02043.TypeDBijection
public import Papers.arxiv_2509_02043.TypeBBasic
public import Papers.arxiv_2509_02043.TypeBCoord
public import Papers.arxiv_2509_02043.TypeBFlat
public import Papers.arxiv_2509_02043.TypeBDiff
public import Papers.arxiv_2509_02043.TypeBDiffOne
public import Papers.arxiv_2509_02043.TypeBSumZero
public import Papers.arxiv_2509_02043.TypeBSumOne
public import Papers.arxiv_2509_02043.TypeD
public import Papers.arxiv_2509_02043.PeriodCollapseC

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Period Collapse for Type B and Type D Shi Arrangement Deletions

Formalizes the polynomiality (period `1`) of the type `B` and type `D` Shi arrangements `B_m`
and `D_m`, the deletion-to-restriction reductions and Type `D` ↔ Type `B` shifted period-`1`
bridge (`main.tex` lines 1720 and 1756), the parallel-pair classification and mod-`q`
disjointness for `B_m`, the Type `B` period-collapse classifications (`[HN2024]` Corollaries
1.4 and 1.6), and the Type `D` single-deletion and parallel double-deletion period-collapse
classifications (Corollaries 1.8(2) and 1.9(2)) from Akihiro Higashitani, Masato Konoike,
Norihiro Nakashima, and Satoshi Ono, *Characteristic quasi-polynomials of deletions of Shi
arrangements of type C and type D* (`arXiv:2509.02043`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_02043.eventuallyIsQuasiPolynomialOfPeriod_one_shiTypeB`,
  `Papers.arxiv_2509_02043.minEventualQuasiPeriod_shiTypeB_eq_one`,
  `Papers.arxiv_2509_02043.eventuallyIsQuasiPolynomialOfPeriod_one_shiTypeD`,
  `Papers.arxiv_2509_02043.minEventualQuasiPeriod_shiTypeD_eq_one`: eventual period `1` of
  `B_m` and `D_m`.
- `Papers.arxiv_2509_02043.eventuallyIsQuasiPolynomialOfPeriod_shiTypeB_erase_iff_res`,
  `Papers.arxiv_2509_02043.eventuallyIsQuasiPolynomialOfPeriod_shiTypeD_erase_iff_res`,
  `Papers.arxiv_2509_02043.eventuallyIsQuasiPolynomialOfPeriod_shiTypeD_erase_iff_shiTypeB`,
  `Papers.arxiv_2509_02043.isParallel_iff_of_mem_shiTypeB`,
  `Papers.arxiv_2509_02043.disjoint_modHyperplaneSet_of_isParallel_shiTypeB`,
  `Papers.arxiv_2509_02043.eventuallyIsQuasiPolynomialOfPeriod_shiTypeD_sdiff_pair_iff_shiTypeB`:
  deletion-to-restriction reductions, Type `B` parallel pairs, and Type `D` ↔ Type `B` bridge.
- `Papers.arxiv_2509_02043.periodCollapse_shiTypeB_erase_iff`,
  `Papers.arxiv_2509_02043.minEventualQuasiPeriod_shiTypeB_erase_eq_one_iff`,
  `Papers.arxiv_2509_02043.periodCollapse_shiTypeB_sdiff_pair_iff`,
  `Papers.arxiv_2509_02043.minEventualQuasiPeriod_shiTypeB_sdiff_pair_eq_one_iff`:
  period collapse for single and parallel double deletions of `B_m`.
- `Papers.arxiv_2509_02043.periodCollapse_shiTypeD_erase_iff`,
  `Papers.arxiv_2509_02043.minEventualQuasiPeriod_shiTypeD_erase_eq_one_iff`,
  `Papers.arxiv_2509_02043.periodCollapse_shiTypeD_sdiff_pair_iff`,
  `Papers.arxiv_2509_02043.minEventualQuasiPeriod_shiTypeD_sdiff_pair_eq_one_iff`:
  period collapse for single and parallel double deletions of `D_m` (Corollaries 1.8(2) and
  1.9(2)).

## Source correspondence

- `main.tex` lines 277–301 and lines 1720–1760:
  `eventuallyIsQuasiPolynomialOfPeriod_shiTypeD_erase_iff_shiTypeB`,
  `eventuallyIsQuasiPolynomialOfPeriod_shiTypeD_sdiff_pair_iff_shiTypeB`,
  `periodCollapse_shiTypeD_erase_iff`, `minEventualQuasiPeriod_shiTypeD_erase_eq_one_iff`,
  `periodCollapse_shiTypeD_sdiff_pair_iff`,
  `minEventualQuasiPeriod_shiTypeD_sdiff_pair_eq_one_iff`.

## Formalization Notes

None in this module. (The upstream `B_m^{x_i = 0}` restriction formula in `TypeBCoord` has
period `1` for every `i : Fin m`, so the Type `B` and Type `D` period-collapse classifications
hold identically.)
-/

public section

namespace Papers.arxiv_2509_02043

open Polynomial

/-! ### 1. Polynomial helpers and baseline period `1` for `shiTypeB` and `shiTypeD` -/

private noncomputable def shiftPoly (m : ℕ) : ℤ[X] :=
  X - C (2 * m : ℤ)

private lemma eval_shiftPoly_natCast {m q : ℕ} (hq : 2 * m ≤ q) :
    (shiftPoly m).eval (q : ℤ) = ((q - 2 * m : ℕ) : ℤ) := by
  simp only [shiftPoly, eval_sub, eval_X, eval_C]
  omega

private lemma eval_shiftPoly_at (m : ℕ) :
    (shiftPoly m).eval (2 * m + 1 : ℤ) = 1 := by
  simp only [shiftPoly, eval_sub, eval_X, eval_C]
  ring

private lemma eq_of_eventuallyIsQuasiPolynomialOfPeriod_one_odd_even
    {f : ℕ → ℤ} (hf : EventuallyIsQuasiPolynomialOfPeriod ℤ 1 f)
    {N : ℕ} {P_odd P_even : ℤ[X]}
    (hodd : ∀ q : ℕ, N ≤ q → Odd q → f q = P_odd.eval (q : ℤ))
    (heven : ∀ q : ℕ, N ≤ q → Even q → f q = P_even.eval (q : ℤ)) :
    P_odd = P_even := by
  obtain ⟨M, Q, hQ⟩ := eventuallyIsQuasiPolynomialOfPeriod_one_iff.mp hf
  set K := max N M
  have hPQ_odd : P_odd = Q := by
    refine Polynomial.eq_of_infinite_eval_eq P_odd Q ?_
    have hinf : (Set.range (fun k : ℕ ↦ ((2 * (K + k) + 1 : ℕ) : ℤ))).Infinite :=
      Set.infinite_range_of_injective fun a b hab ↦ by omega
    refine hinf.mono ?_
    rintro z ⟨k, rfl⟩
    have hle : N ≤ 2 * (K + k) + 1 := by omega
    have hleM : M ≤ 2 * (K + k) + 1 := by omega
    have ho : Odd (2 * (K + k) + 1) := ⟨K + k, by ring⟩
    exact (hodd _ hle ho).symm.trans (hQ _ hleM)
  have hPQ_even : P_even = Q := by
    refine Polynomial.eq_of_infinite_eval_eq P_even Q ?_
    have hinf : (Set.range (fun k : ℕ ↦ ((2 * (K + k) : ℕ) : ℤ))).Infinite :=
      Set.infinite_range_of_injective fun a b hab ↦ by omega
    refine hinf.mono ?_
    rintro z ⟨k, rfl⟩
    have hle : N ≤ 2 * (K + k) := by omega
    have hleM : M ≤ 2 * (K + k) := by omega
    have he : Even (2 * (K + k)) := ⟨K + k, by ring⟩
    exact (heven _ hle he).symm.trans (hQ _ hleM)
  exact hPQ_odd.trans hPQ_even.symm

private lemma eval_at_eq_of_eventually_one
    {f : ℕ → ℤ} (hf : EventuallyIsQuasiPolynomialOfPeriod ℤ 1 f)
    {N : ℕ} {P_odd P_even : ℤ[X]}
    (hodd : ∀ q : ℕ, N ≤ q → Odd q → f q = P_odd.eval (q : ℤ))
    (heven : ∀ q : ℕ, N ≤ q → Even q → f q = P_even.eval (q : ℤ))
    (z : ℤ) : P_odd.eval z = P_even.eval z :=
  congrArg (eval z) (eq_of_eventuallyIsQuasiPolynomialOfPeriod_one_odd_even hf hodd heven)

private lemma pow_le_pow_add_one {t a b : ℕ} (hab : a ≤ b) :
    (t + 1) ^ a ≤ (t + 2) ^ b :=
  le_trans (Nat.pow_le_pow_left (by omega) a) (Nat.pow_le_pow_right (by omega) hab)

private lemma eq_of_three_pow_mul_two_pow_eq {a b : ℕ} (h : 3 ^ b * 2 ^ a = 3 ^ a * 2 ^ b) :
    a = b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hmul : 3 ^ a * 2 ^ a * 3 ^ (b - a) = 3 ^ a * 2 ^ a * 2 ^ (b - a) := by
      calc 3 ^ a * 2 ^ a * 3 ^ (b - a) = (3 ^ a * 3 ^ (b - a)) * 2 ^ a := by ring
        _ = 3 ^ (a + (b - a)) * 2 ^ a := by rw [pow_add]
        _ = 3 ^ b * 2 ^ a := by rw [Nat.add_sub_cancel' hab.le]
        _ = 3 ^ a * 2 ^ b := h
        _ = 3 ^ a * 2 ^ (a + (b - a)) := by rw [Nat.add_sub_cancel' hab.le]
        _ = 3 ^ a * 2 ^ a * 2 ^ (b - a) := by rw [pow_add]; ring
    have hpow := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ a * 2 ^ a) hmul
    exact (Nat.ne_of_lt (Nat.pow_lt_pow_left (by omega) (by omega : b - a ≠ 0)) hpow.symm).elim
  · rfl
  · have hmul : 3 ^ b * 2 ^ b * 2 ^ (a - b) = 3 ^ b * 2 ^ b * 3 ^ (a - b) := by
      calc 3 ^ b * 2 ^ b * 2 ^ (a - b) = 3 ^ b * (2 ^ b * 2 ^ (a - b)) := by ring
        _ = 3 ^ b * 2 ^ (b + (a - b)) := by rw [pow_add]
        _ = 3 ^ b * 2 ^ a := by rw [Nat.add_sub_cancel' hba.le]
        _ = 3 ^ a * 2 ^ b := h
        _ = 3 ^ (b + (a - b)) * 2 ^ b := by rw [Nat.add_sub_cancel' hba.le]
        _ = 3 ^ b * 2 ^ b * 3 ^ (a - b) := by rw [pow_add]; ring
    have hpow := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ b * 2 ^ b) hmul
    exact (Nat.ne_of_lt (Nat.pow_lt_pow_left (by omega) (by omega : a - b ≠ 0)) hpow).elim

private lemma strictMono_three_pow_sub_two_pow :
    StrictMono (fun k : ℕ ↦ (3 : ℤ) ^ k - 2 ^ k) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    have hle : (2 : ℤ) ^ k ≤ 3 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have hpos : (0 : ℤ) < 3 ^ k := by positivity
    rw [pow_succ, pow_succ]
    linarith

/-- The characteristic quasi-polynomial of the type `B` Shi arrangement `B_m` eventually agrees
with a single polynomial (period `1`) for all `m : ℕ`. -/
theorem eventuallyIsQuasiPolynomialOfPeriod_one_shiTypeB (m : ℕ) :
    EventuallyIsQuasiPolynomialOfPeriod ℤ 1 (fun q ↦ (charQuasiPoly (shiTypeB m) q : ℤ)) := by
  rw [eventuallyIsQuasiPolynomialOfPeriod_one_iff]
  refine ⟨2 * m + 1, shiftPoly m ^ m, fun q hq ↦ ?_⟩
  rw [charQuasiPoly_shiTypeB hq, Nat.cast_pow, eval_pow,
    eval_shiftPoly_natCast (m := m) (q := q) (by omega)]

/-- The minimal eventual quasi-period of the characteristic quasi-polynomial of `B_m` is `1`. -/
theorem minEventualQuasiPeriod_shiTypeB_eq_one (m : ℕ) :
    minEventualQuasiPeriod ℤ (fun q ↦ (charQuasiPoly (shiTypeB m) q : ℤ)) = 1 :=
  minEventualQuasiPeriod_eq_one_iff_eventuallyIsQuasiPolynomialOfPeriod_one.mpr
    (eventuallyIsQuasiPolynomialOfPeriod_one_shiTypeB m)

/-- The characteristic quasi-polynomial of the type `D` Shi arrangement `D_m` eventually agrees
with a single polynomial (period `1`) for all `m : ℕ`. -/
theorem eventuallyIsQuasiPolynomialOfPeriod_one_shiTypeD (m : ℕ) :
    EventuallyIsQuasiPolynomialOfPeriod ℤ 1 (fun q ↦ (charQuasiPoly (shiTypeD m) q : ℤ)) := by
  rw [eventuallyIsQuasiPolynomialOfPeriod_one_iff]
  refine ⟨2 * m + 1, (shiftPoly m + 2) ^ m, fun q hq ↦ ?_⟩
  rw [charQuasiPoly_shiTypeD (by omega) (by omega), Nat.cast_pow, eval_pow, eval_add, eval_ofNat,
    eval_shiftPoly_natCast (m := m) (q := q) (by omega)]
  push_cast; rfl

/-- The minimal eventual quasi-period of the characteristic quasi-polynomial of `D_m` is `1`. -/
theorem minEventualQuasiPeriod_shiTypeD_eq_one (m : ℕ) :
    minEventualQuasiPeriod ℤ (fun q ↦ (charQuasiPoly (shiTypeD m) q : ℤ)) = 1 :=
  minEventualQuasiPeriod_eq_one_iff_eventuallyIsQuasiPolynomialOfPeriod_one.mpr
    (eventuallyIsQuasiPolynomialOfPeriod_one_shiTypeD m)

/-! ### 2. Deletion-to-restriction reductions, `shiTypeB` parallel pairs, and Type `D` bridge -/

/-- Period collapse for a single deletion `B_m \ {H}` (`H ∈ B_m`) is equivalent to period collapse
for the restriction `(B_m)^H`. -/
theorem eventuallyIsQuasiPolynomialOfPeriod_shiTypeB_erase_iff_res
    {m : ℕ} [DecidableEq (IntegralHyperplane m)] {H : IntegralHyperplane m}
    (hH : H ∈ shiTypeB m) :
    EventuallyIsQuasiPolynomialOfPeriod ℤ 1
        (fun q ↦ (charQuasiPoly ((shiTypeB m).erase H) q : ℤ)) ↔
      EventuallyIsQuasiPolynomialOfPeriod ℤ 1
        (fun q ↦ (resCharQuasiPoly (shiTypeB m) H q : ℤ)) := by
  have hb := eventuallyIsQuasiPolynomialOfPeriod_one_shiTypeB m
  have hdel : ∀ q : ℕ, 1 ≤ q →
      (charQuasiPoly ((shiTypeB m).erase H) q : ℤ) =
        (charQuasiPoly (shiTypeB m) q : ℤ) + (resCharQuasiPoly (shiTypeB m) H q : ℤ) := by
    intro q hq
    have hq0 : 0 < q := by omega
    have hnat := charQuasiPoly_erase_eq_add_resCharQuasiPoly hH
      (fun H' hH' hne ↦ not_ratHyperplane_subset_of_mem_shiTypeB hH hH' hne) hq0
    exact_mod_cast hnat
  constructor
  · intro hd
    refine (hd.sub hb).congr_eventually (M := 1) fun q hq ↦ ?_
    rw [hdel q hq]; ring
  · intro hr
    exact (hb.add hr).congr_eventually (M := 1) fun q hq ↦ (hdel q hq).symm

/-- Period collapse for a single deletion `D_m \ {H}` (`H ∈ D_m`) is equivalent to period collapse
for the restriction `(D_m)^H`. -/
theorem eventuallyIsQuasiPolynomialOfPeriod_shiTypeD_erase_iff_res
    {m : ℕ} [DecidableEq (IntegralHyperplane m)] {H : IntegralHyperplane m}
    (hH : H ∈ shiTypeD m) :
    EventuallyIsQuasiPolynomialOfPeriod ℤ 1
        (fun q ↦ (charQuasiPoly ((shiTypeD m).erase H) q : ℤ)) ↔
      EventuallyIsQuasiPolynomialOfPeriod ℤ 1
        (fun q ↦ (resCharQuasiPoly (shiTypeD m) H q : ℤ)) := by
  have hd_one := eventuallyIsQuasiPolynomialOfPeriod_one_shiTypeD m
  have hdel : ∀ q : ℕ, 1 ≤ q →
      (charQuasiPoly ((shiTypeD m).erase H) q : ℤ) =
        (charQuasiPoly (shiTypeD m) q : ℤ) + (resCharQuasiPoly (shiTypeD m) H q : ℤ) := by
    intro q hq
    have hq0 : 0 < q := by omega
    have hnat := charQuasiPoly_erase_eq_add_resCharQuasiPoly hH
      (fun H' hH' hne ↦ not_ratHyperplane_subset_of_mem_shiTypeD hH hH' hne) hq0
    exact_mod_cast hnat
  constructor
  · intro hd
    refine (hd.sub hd_one).congr_eventually (M := 1) fun q hq ↦ ?_
    rw [hdel q hq]; ring
  · intro hr
    exact (hd_one.add hr).congr_eventually (M := 1) fun q hq ↦ (hdel q hq).symm

private lemma eventually_one_shift_two_iff {f g : ℕ → ℤ} {N : ℕ}
    (hfg : ∀ q : ℕ, N ≤ q → g q = f (q + 2)) :
    EventuallyIsQuasiPolynomialOfPeriod ℤ 1 f ↔ EventuallyIsQuasiPolynomialOfPeriod ℤ 1 g := by
  rw [eventuallyIsQuasiPolynomialOfPeriod_one_iff, eventuallyIsQuasiPolynomialOfPeriod_one_iff]
  constructor
  · rintro ⟨M, P, hP⟩
    refine ⟨max N M, P.comp (X + C 2), fun q hq ↦ ?_⟩
    rw [hfg q (le_trans (le_max_left _ _) hq), hP (q + 2) (by omega), eval_comp, eval_add,
      eval_X, eval_C, Nat.cast_add, Nat.cast_ofNat]
  · rintro ⟨M, P, hP⟩
    refine ⟨max N M + 2, P.comp (X - C 2), fun q hq ↦ ?_⟩
    have hq2 : max N M ≤ q - 2 := by omega
    have hqeq : q = (q - 2) + 2 := by omega
    have hcast : ((q - 2 : ℕ) : ℤ) = (q : ℤ) - 2 := by omega
    conv_lhs => rw [hqeq]
    rw [← hfg (q - 2) (le_trans (le_max_left _ _) hq2),
      hP (q - 2) (le_trans (le_max_right _ _) hq2), eval_comp, eval_sub, eval_X, eval_C, hcast]

private lemma eventually_one_flat_diffZero {m : ℕ} (i j : Fin m) (hij : i < j) :
    EventuallyIsQuasiPolynomialOfPeriod ℤ 1 (fun q ↦
      (flatResCharQuasiPoly (shiTypeBInsertNegOne j) (shiDiffZeroNegOneFlat i j) (q + 2) : ℤ)) := by
  rw [eventuallyIsQuasiPolynomialOfPeriod_one_iff]
  refine ⟨2 * m,
    ((shiftPoly m + 1) ^ (m - (i.1 + 2)) * (shiftPoly m + 2) ^ i.1).comp (X + C 2),
    fun q hq ↦ ?_⟩
  rw [flatResCharQuasiPoly_shiDiffZeroNegOneFlat i j hij (by omega), eval_comp, eval_add, eval_X,
    eval_C, show (q : ℤ) + 2 = ((q + 2 : ℕ) : ℤ) by push_cast; rfl]
  simp only [eval_add, eval_mul, eval_pow, eval_one, eval_ofNat,
    eval_shiftPoly_natCast (m := m) (q := q + 2) (by omega)]
  push_cast; rfl

private lemma eventually_one_flat_sumOne {m : ℕ} (i j : Fin m) (hij : i < j) :
    EventuallyIsQuasiPolynomialOfPeriod ℤ 1 (fun q ↦
      (flatResCharQuasiPoly (shiTypeBInsertNegOne j) (shiSumOneNegOneFlat i j) (q + 2) : ℤ)) := by
  rw [eventuallyIsQuasiPolynomialOfPeriod_one_iff]
  refine ⟨2 * m, (shiftPoly m ^ i.1 * (shiftPoly m + 1) ^ (m - (i.1 + 2))).comp (X + C 2),
    fun q hq ↦ ?_⟩
  rw [flatResCharQuasiPoly_shiSumOneNegOneFlat i j hij (by omega), eval_comp, eval_add, eval_X,
    eval_C, show (q : ℤ) + 2 = ((q + 2 : ℕ) : ℤ) by push_cast; rfl]
  simp only [eval_add, eval_mul, eval_pow, eval_one,
    eval_shiftPoly_natCast (m := m) (q := q + 2) (by omega)]
  push_cast; rfl

private lemma res_shiTypeD_add_period_one_eq_shiTypeB_add_two {m : ℕ} {H : IntegralHyperplane m}
    (hH : H ∈ shiTypeD m) :
    ∃ f : ℕ → ℤ, EventuallyIsQuasiPolynomialOfPeriod ℤ 1 f ∧ ∀ q : ℕ, 1 ≤ q →
      (resCharQuasiPoly (shiTypeD m) H q : ℤ) + f q =
        (resCharQuasiPoly (shiTypeB m) H (q + 2) : ℤ) := by
  obtain ⟨i, j, hij, rfl | rfl | rfl | rfl⟩ := mem_shiTypeD_iff.mp hH
  · refine ⟨fun q ↦ (flatResCharQuasiPoly (shiTypeBInsertNegOne j)
        (shiDiffZeroNegOneFlat i j) (q + 2) : ℤ),
      eventually_one_flat_diffZero i j hij, fun q hq ↦ ?_⟩
    dsimp only
    exact_mod_cast resCharQuasiPoly_shiTypeD_diffHyp_zero_add_flatRes hij hq
  · refine ⟨0, ?_, fun q hq ↦ ?_⟩
    · rw [eventuallyIsQuasiPolynomialOfPeriod_one_iff]
      exact ⟨0, 0, fun _ _ ↦ by simp⟩
    · simp [resCharQuasiPoly_shiTypeD_diffHyp_one_eq hij hq]
  · refine ⟨0, ?_, fun q hq ↦ ?_⟩
    · rw [eventuallyIsQuasiPolynomialOfPeriod_one_iff]
      exact ⟨0, 0, fun _ _ ↦ by simp⟩
    · simp [resCharQuasiPoly_shiTypeD_sumHyp_zero_eq hij hq]
  · refine ⟨fun q ↦ (flatResCharQuasiPoly (shiTypeBInsertNegOne j)
        (shiSumOneNegOneFlat i j) (q + 2) : ℤ),
      eventually_one_flat_sumOne i j hij, fun q hq ↦ ?_⟩
    dsimp only
    exact_mod_cast resCharQuasiPoly_shiTypeD_sumHyp_one_add_flatRes hij hq

/-- For `H ∈ D_m`, the single deletion `D_m \ {H}` has eventual quasi-period `1` if and only if
`B_m \ {H}` has eventual quasi-period `1`. -/
theorem eventuallyIsQuasiPolynomialOfPeriod_shiTypeD_erase_iff_shiTypeB
    {m : ℕ} [DecidableEq (IntegralHyperplane m)] {H : IntegralHyperplane m}
    (hH : H ∈ shiTypeD m) :
    EventuallyIsQuasiPolynomialOfPeriod ℤ 1
        (fun q ↦ (charQuasiPoly ((shiTypeD m).erase H) q : ℤ)) ↔
      EventuallyIsQuasiPolynomialOfPeriod ℤ 1
        (fun q ↦ (charQuasiPoly ((shiTypeB m).erase H) q : ℤ)) := by
  rw [eventuallyIsQuasiPolynomialOfPeriod_shiTypeD_erase_iff_res hH,
    eventuallyIsQuasiPolynomialOfPeriod_shiTypeB_erase_iff_res (shiTypeD_subset_shiTypeB m hH)]
  obtain ⟨f, hf, hrel⟩ := res_shiTypeD_add_period_one_eq_shiTypeB_add_two hH
  conv_rhs => rw [eventually_one_shift_two_iff
    (g := fun q ↦ (resCharQuasiPoly (shiTypeB m) H (q + 2) : ℤ)) (N := 0) fun _ _ ↦ rfl]
  constructor
  · intro hr
    exact (hr.add hf).congr_eventually (M := 1) fun q hq ↦ hrel q hq
  · intro hb
    refine (hb.sub hf).congr_eventually (M := 1) fun q hq ↦ ?_
    rw [← hrel q hq]; ring

private def supportSetB {m : ℕ} (H : IntegralHyperplane m) : Set (Fin m) :=
  {r : Fin m | (Pi.single r (1 : ℚ) : Fin m → ℚ) ∉ H.direction}

private lemma mem_supportSetB_coordHyp {m : ℕ} (i r : Fin m) (c : ℤ) :
    r ∈ supportSetB (coordHyp i c) ↔ r = i := by
  rw [supportSetB, Set.mem_ofPred_eq, coordHyp_def, mem_direction_mkHyperplane,
    Finset.sum_eq_single i (fun s _ hs ↦ by simp [Pi.single_eq_of_ne hs.symm])
      (fun h ↦ (h (Finset.mem_univ i)).elim)]
  by_cases hri : r = i <;> simp [hri]

private lemma mem_supportSetB_diffHyp {m : ℕ} {a b : Fin m} (hab : a < b) (r : Fin m) (c : ℤ) :
    r ∈ supportSetB (diffHyp a b c) ↔ r = a ∨ r = b := by
  rw [supportSetB, Set.mem_ofPred_eq, diffHyp_def, mem_direction_mkHyperplane]
  have hsum : ∑ s : Fin m,
      ((HyperplaneArrangement.braidForm ℤ a b (Pi.single s 1) : ℤ) : ℚ) *
        (Pi.single r (1 : ℚ) : Fin m → ℚ) s =
      (Pi.single r (1 : ℚ) : Fin m → ℚ) a - (Pi.single r (1 : ℚ) : Fin m → ℚ) b := by
    simp only [HyperplaneArrangement.braidForm_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single a (fun s _ hs ↦ by simp [Pi.single_eq_of_ne hs.symm])
        (fun h ↦ (h (Finset.mem_univ a)).elim),
      Finset.sum_eq_single b (fun s _ hs ↦ by simp [Pi.single_eq_of_ne hs.symm])
        (fun h ↦ (h (Finset.mem_univ b)).elim)]
    simp
  rw [hsum]
  by_cases hra : r = a
  · subst hra; simp [Pi.single_eq_of_ne hab.ne']
  · by_cases hrb : r = b
    · subst hrb; simp [Pi.single_eq_of_ne hab.ne]
    · simp [hra, hrb]

private lemma mem_supportSetB_sumHyp {m : ℕ} {a b : Fin m} (hab : a < b) (r : Fin m) (c : ℤ) :
    r ∈ supportSetB (sumHyp a b c) ↔ r = a ∨ r = b := by
  rw [supportSetB, Set.mem_ofPred_eq, sumHyp_def, mem_direction_mkHyperplane]
  have hsum : ∑ s : Fin m,
      ((((LinearMap.proj (R := ℤ) (φ := fun _ : Fin m ↦ ℤ) a +
          LinearMap.proj (R := ℤ) (φ := fun _ : Fin m ↦ ℤ) b)
        (Pi.single s 1)) : ℤ) : ℚ) * (Pi.single r (1 : ℚ) : Fin m → ℚ) s =
      (Pi.single r (1 : ℚ) : Fin m → ℚ) a + (Pi.single r (1 : ℚ) : Fin m → ℚ) b := by
    simp only [LinearMap.add_apply, LinearMap.proj_apply, Int.cast_add, add_mul,
      Finset.sum_add_distrib]
    rw [Finset.sum_eq_single a (fun s _ hs ↦ by simp [Pi.single_eq_of_ne hs.symm])
        (fun h ↦ (h (Finset.mem_univ a)).elim),
      Finset.sum_eq_single b (fun s _ hs ↦ by simp [Pi.single_eq_of_ne hs.symm])
        (fun h ↦ (h (Finset.mem_univ b)).elim)]
    simp
  rw [hsum]
  by_cases hra : r = a
  · subst hra; simp [Pi.single_eq_of_ne hab.ne']
  · by_cases hrb : r = b
    · subst hrb; simp [Pi.single_eq_of_ne hab.ne]
    · simp [hra, hrb]

private lemma not_supportB_eq_shiTypeD {m : ℕ} {H G : IntegralHyperplane m} {i : Fin m}
    (hH : ∀ r : Fin m, r ∈ supportSetB H ↔ r = i) (hGD : G ∈ shiTypeD m)
    (hsupp : ∀ r : Fin m, r ∈ supportSetB H ↔ r ∈ supportSetB G) : False := by
  obtain ⟨a, b, hab, hD⟩ := mem_shiTypeD_iff.mp hGD
  have mem_supp : ∀ r : Fin m, r ∈ supportSetB G ↔ r = a ∨ r = b := fun r ↦ by
    rcases hD with rfl | rfl | rfl | rfl
    · exact mem_supportSetB_diffHyp hab r 0
    · exact mem_supportSetB_diffHyp hab r 1
    · exact mem_supportSetB_sumHyp hab r 0
    · exact mem_supportSetB_sumHyp hab r 1
  have ha : a = i := (hH a).mp ((hsupp a).mpr ((mem_supp a).mpr (Or.inl rfl)))
  have hb : b = i := (hH b).mp ((hsupp b).mpr ((mem_supp b).mpr (Or.inr rfl)))
  exact hab.ne (ha.trans hb.symm)

private lemma coordHyp_notMem_shiTypeD {m : ℕ} (i : Fin m) (c : ℤ) :
    coordHyp i c ∉ shiTypeD m := fun hmem ↦
  not_supportB_eq_shiTypeD (fun r ↦ mem_supportSetB_coordHyp i r c) hmem fun _ ↦ Iff.rfl

private lemma pair_mem_shiTypeD_of_pair_eq {m : ℕ} [DecidableEq (IntegralHyperplane m)]
    {H H' X Y : IntegralHyperplane m} (hX : X ∈ shiTypeD m) (hY : Y ∈ shiTypeD m)
    (hpair : ({H, H'} : Finset (IntegralHyperplane m)) = {X, Y}) :
    H ∈ shiTypeD m ∧ H' ∈ shiTypeD m := by
  have hmH : H ∈ ({X, Y} : Finset (IntegralHyperplane m)) := hpair ▸ Finset.mem_insert_self H _
  have hmH' : H' ∈ ({X, Y} : Finset (IntegralHyperplane m)) :=
    hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self H')
  rcases Finset.mem_insert.mp hmH with rfl | hHY <;>
    rcases Finset.mem_insert.mp hmH' with rfl | hH'Y
  · exact ⟨hX, hX⟩
  · rw [Finset.mem_singleton.mp hH'Y]; exact ⟨hX, hY⟩
  · rw [Finset.mem_singleton.mp hHY]; exact ⟨hY, hX⟩
  · rw [Finset.mem_singleton.mp hHY, Finset.mem_singleton.mp hH'Y]; exact ⟨hY, hY⟩

/-- Classification of parallel pairs in `shiTypeB m`: two hyperplanes `H, H' ∈ shiTypeB m` are
parallel iff `{H, H'}` is `{x_i = 0, x_i = 1}` for some `i`, or a parallel pair in
`shiTypeD m`. -/
theorem isParallel_iff_of_mem_shiTypeB {m : ℕ} [DecidableEq (IntegralHyperplane m)]
    {H H' : IntegralHyperplane m} (hH : H ∈ shiTypeB m) (hH' : H' ∈ shiTypeB m) :
    H.IsParallel H' ↔
      (∃ i : Fin m, ({H, H'} : Finset (IntegralHyperplane m)) =
        {coordHyp i 0, coordHyp i 1}) ∨
      (∃ i j : Fin m, i < j ∧
        (({H, H'} : Finset (IntegralHyperplane m)) = {diffHyp i j 0, diffHyp i j 1} ∨
         ({H, H'} : Finset (IntegralHyperplane m)) = {sumHyp i j 0, sumHyp i j 1})) := by
  constructor
  · intro hpar
    have hne := hpar.ne
    obtain ⟨_, _, hdir, _⟩ := (IntegralHyperplane.isParallel_def H H').mp hpar
    have hsupp : ∀ r : Fin m, r ∈ supportSetB H ↔ r ∈ supportSetB H' :=
      fun r ↦ by simp [supportSetB, hdir]
    rcases mem_shiTypeB_iff.mp hH with ⟨i, rfl | rfl⟩ | hHD <;>
      rcases mem_shiTypeB_iff.mp hH' with ⟨i', rfl | rfl⟩ | hH'D
    · have hi : i' = i := (mem_supportSetB_coordHyp i i' 0).mp
        ((hsupp i').mpr ((mem_supportSetB_coordHyp i' i' 0).mpr rfl))
      exact (hne (hi ▸ rfl)).elim
    · have hi : i' = i := (mem_supportSetB_coordHyp i i' 0).mp
        ((hsupp i').mpr ((mem_supportSetB_coordHyp i' i' 1).mpr rfl))
      subst hi; exact Or.inl ⟨i', rfl⟩
    · exact (not_supportB_eq_shiTypeD (fun r ↦ mem_supportSetB_coordHyp i r 0) hH'D hsupp).elim
    · have hi : i' = i := (mem_supportSetB_coordHyp i i' 1).mp
        ((hsupp i').mpr ((mem_supportSetB_coordHyp i' i' 0).mpr rfl))
      subst hi; exact Or.inl ⟨i', Finset.pair_comm _ _⟩
    · have hi : i' = i := (mem_supportSetB_coordHyp i i' 1).mp
        ((hsupp i').mpr ((mem_supportSetB_coordHyp i' i' 1).mpr rfl))
      exact (hne (hi ▸ rfl)).elim
    · exact (not_supportB_eq_shiTypeD (fun r ↦ mem_supportSetB_coordHyp i r 1) hH'D hsupp).elim
    · exact (not_supportB_eq_shiTypeD (fun r ↦ mem_supportSetB_coordHyp i' r 0) hHD
        fun r ↦ (hsupp r).symm).elim
    · exact (not_supportB_eq_shiTypeD (fun r ↦ mem_supportSetB_coordHyp i' r 1) hHD
        fun r ↦ (hsupp r).symm).elim
    · exact Or.inr ((isParallel_iff_of_mem_shiTypeD hHD hH'D).mp hpar)
  · rintro (⟨i, hpair⟩ | ⟨i, j, hij, hpair | hpair⟩)
    · have h01 : coordHyp i 0 ≠ coordHyp i 1 := by
        intro heq
        have h0 : (0 : Fin m → ℚ) ∈ (coordHyp i 1).ratHyperplane := by rw [← heq]; simp
        simp at h0
      have hpar01 : (coordHyp i 0).IsParallel (coordHyp i 1) := by
        refine (IntegralHyperplane.isParallel_def _ _).mpr
          ⟨isNonzeroLinear_coordHyp i 0, isNonzeroLinear_coordHyp i 1, ?_, ?_⟩
        · ext v; rw [coordHyp_def, coordHyp_def, mem_direction_mkHyperplane,
            mem_direction_mkHyperplane]
        · rw [Set.disjoint_left]; intro x hx0 hx1
          simp only [mem_ratHyperplane_coordHyp, Int.cast_zero, Int.cast_one] at hx0 hx1
          linarith
      have hcard : ({H, H'} : Finset (IntegralHyperplane m)).card = 2 :=
        hpair.symm ▸ Finset.card_pair h01
      have hne : H ≠ H' := fun h ↦ by simp [h] at hcard
      have hmH : H ∈ ({coordHyp i 0, coordHyp i 1} : Finset (IntegralHyperplane m)) :=
        hpair ▸ Finset.mem_insert_self H _
      have hmH' : H' ∈ ({coordHyp i 0, coordHyp i 1} : Finset (IntegralHyperplane m)) :=
        hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self H')
      rcases Finset.mem_insert.mp hmH with rfl | hH1 <;>
        rcases Finset.mem_insert.mp hmH' with rfl | hH'1
      · exact (hne rfl).elim
      · rw [Finset.mem_singleton.mp hH'1]; exact hpar01
      · rw [Finset.mem_singleton.mp hH1]; exact hpar01.symm
      · rw [Finset.mem_singleton.mp hH1, Finset.mem_singleton.mp hH'1] at hne
        exact (hne rfl).elim
    · have ⟨hHD, hH'D⟩ := pair_mem_shiTypeD_of_pair_eq
        (mem_shiTypeD_iff.mpr ⟨i, j, hij, Or.inl rfl⟩)
        (mem_shiTypeD_iff.mpr ⟨i, j, hij, Or.inr (Or.inl rfl)⟩) hpair
      exact (isParallel_iff_of_mem_shiTypeD hHD hH'D).mpr ⟨i, j, hij, Or.inl hpair⟩
    · have ⟨hHD, hH'D⟩ := pair_mem_shiTypeD_of_pair_eq
        (mem_shiTypeD_iff.mpr ⟨i, j, hij, Or.inr (Or.inr (Or.inl rfl))⟩)
        (mem_shiTypeD_iff.mpr ⟨i, j, hij, Or.inr (Or.inr (Or.inr rfl))⟩) hpair
      exact (isParallel_iff_of_mem_shiTypeD hHD hH'D).mpr ⟨i, j, hij, Or.inr hpair⟩

/-- Parallel hyperplanes in `shiTypeB m` have disjoint mod-`q` loci for every `q ≥ 2`. -/
theorem disjoint_modHyperplaneSet_of_isParallel_shiTypeB {m q : ℕ}
    {H H' : IntegralHyperplane m}
    (hH : H ∈ shiTypeB m) (hH' : H' ∈ shiTypeB m) (hpar : H.IsParallel H') (hq : 2 ≤ q) :
    Disjoint (modHyperplaneSet H q) (modHyperplaneSet H' q) := by
  classical
  have : Fact (1 < q) := ⟨hq⟩
  have h10 : (1 : ZMod q) ≠ 0 := one_ne_zero
  rcases (isParallel_iff_of_mem_shiTypeB hH hH').mp hpar with
    ⟨i, hpair⟩ | ⟨i, j, hij, hpair | hpair⟩
  · have hd : Disjoint (modHyperplaneSet (coordHyp i 0) q)
        (modHyperplaneSet (coordHyp i 1) q) := by
      rw [Set.disjoint_left]; intro x hx0 hx1
      simp only [mem_modHyperplaneSet_coordHyp, Int.cast_zero, Int.cast_one] at hx0 hx1
      exact h10 (hx1.symm.trans hx0)
    have hmH : H ∈ ({coordHyp i 0, coordHyp i 1} : Finset (IntegralHyperplane m)) :=
      hpair ▸ Finset.mem_insert_self H _
    have hmH' : H' ∈ ({coordHyp i 0, coordHyp i 1} : Finset (IntegralHyperplane m)) :=
      hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self H')
    rcases Finset.mem_insert.mp hmH with rfl | hH1 <;>
      rcases Finset.mem_insert.mp hmH' with rfl | hH'1
    · exact (hpar.ne rfl).elim
    · rw [Finset.mem_singleton.mp hH'1]; exact hd
    · rw [Finset.mem_singleton.mp hH1]; exact hd.symm
    · rw [Finset.mem_singleton.mp hH1, Finset.mem_singleton.mp hH'1] at hpar
      exact (hpar.ne rfl).elim
  · have ⟨hHD, hH'D⟩ := pair_mem_shiTypeD_of_pair_eq
      (mem_shiTypeD_iff.mpr ⟨i, j, hij, Or.inl rfl⟩)
      (mem_shiTypeD_iff.mpr ⟨i, j, hij, Or.inr (Or.inl rfl)⟩) hpair
    exact disjoint_modHyperplaneSet_of_isParallel_shiTypeD hHD hH'D hpar hq
  · have ⟨hHD, hH'D⟩ := pair_mem_shiTypeD_of_pair_eq
      (mem_shiTypeD_iff.mpr ⟨i, j, hij, Or.inr (Or.inr (Or.inl rfl))⟩)
      (mem_shiTypeD_iff.mpr ⟨i, j, hij, Or.inr (Or.inr (Or.inr rfl))⟩) hpair
    exact disjoint_modHyperplaneSet_of_isParallel_shiTypeD hHD hH'D hpar hq

private lemma eventuallyIsQuasiPolynomialOfPeriod_shiTypeB_sdiff_pair_iff_res
    {m : ℕ} [DecidableEq (IntegralHyperplane m)] {H H' : IntegralHyperplane m}
    (hH : H ∈ shiTypeB m) (hH' : H' ∈ shiTypeB m) (hpar : H.IsParallel H') :
    EventuallyIsQuasiPolynomialOfPeriod ℤ 1
        (fun q ↦ (charQuasiPoly ((shiTypeB m) \ {H, H'}) q : ℤ)) ↔
      EventuallyIsQuasiPolynomialOfPeriod ℤ 1
        (fun q ↦ (resCharQuasiPoly (shiTypeB m) H q : ℤ) +
          (resCharQuasiPoly (shiTypeB m) H' q : ℤ)) := by
  have hb := eventuallyIsQuasiPolynomialOfPeriod_one_shiTypeB m
  have hdel : ∀ q : ℕ, 2 ≤ q →
      (charQuasiPoly ((shiTypeB m) \ {H, H'}) q : ℤ) =
        (charQuasiPoly (shiTypeB m) q : ℤ) +
          ((resCharQuasiPoly (shiTypeB m) H q : ℤ) +
            (resCharQuasiPoly (shiTypeB m) H' q : ℤ)) := by
    intro q hq
    have hq0 : 0 < q := by omega
    have hdisj := disjoint_modHyperplaneSet_of_isParallel_shiTypeB hH hH' hpar hq
    have hnat := charQuasiPoly_sdiff_pair_eq_add hH hH' hpar.ne hdisj
      (fun G hG hne ↦ not_ratHyperplane_subset_of_mem_shiTypeB hH hG hne)
      (fun G hG hne ↦ not_ratHyperplane_subset_of_mem_shiTypeB hH' hG hne) hq0
    have hz : (charQuasiPoly ((shiTypeB m) \ {H, H'}) q : ℤ) =
        (charQuasiPoly (shiTypeB m) q : ℤ) + (resCharQuasiPoly (shiTypeB m) H q : ℤ) +
          (resCharQuasiPoly (shiTypeB m) H' q : ℤ) := by exact_mod_cast hnat
    linarith
  constructor
  · intro hd
    refine (hd.sub hb).congr_eventually (M := 2) fun q hq ↦ ?_
    rw [hdel q hq]; ring
  · intro hr
    exact (hb.add hr).congr_eventually (M := 2) fun q hq ↦ (hdel q hq).symm

private lemma eventuallyIsQuasiPolynomialOfPeriod_shiTypeD_sdiff_pair_iff_res
    {m : ℕ} [DecidableEq (IntegralHyperplane m)] {H H' : IntegralHyperplane m}
    (hH : H ∈ shiTypeD m) (hH' : H' ∈ shiTypeD m) (hpar : H.IsParallel H') :
    EventuallyIsQuasiPolynomialOfPeriod ℤ 1
        (fun q ↦ (charQuasiPoly ((shiTypeD m) \ {H, H'}) q : ℤ)) ↔
      EventuallyIsQuasiPolynomialOfPeriod ℤ 1
        (fun q ↦ (resCharQuasiPoly (shiTypeD m) H q : ℤ) +
          (resCharQuasiPoly (shiTypeD m) H' q : ℤ)) := by
  have hd_one := eventuallyIsQuasiPolynomialOfPeriod_one_shiTypeD m
  have hdel : ∀ q : ℕ, 2 ≤ q →
      (charQuasiPoly ((shiTypeD m) \ {H, H'}) q : ℤ) =
        (charQuasiPoly (shiTypeD m) q : ℤ) +
          ((resCharQuasiPoly (shiTypeD m) H q : ℤ) +
            (resCharQuasiPoly (shiTypeD m) H' q : ℤ)) := by
    intro q hq
    have hq0 : 0 < q := by omega
    have hdisj := disjoint_modHyperplaneSet_of_isParallel_shiTypeD hH hH' hpar hq
    have hnat := charQuasiPoly_sdiff_pair_eq_add hH hH' hpar.ne hdisj
      (fun G hG hne ↦ not_ratHyperplane_subset_of_mem_shiTypeD hH hG hne)
      (fun G hG hne ↦ not_ratHyperplane_subset_of_mem_shiTypeD hH' hG hne) hq0
    have hz : (charQuasiPoly ((shiTypeD m) \ {H, H'}) q : ℤ) =
        (charQuasiPoly (shiTypeD m) q : ℤ) + (resCharQuasiPoly (shiTypeD m) H q : ℤ) +
          (resCharQuasiPoly (shiTypeD m) H' q : ℤ) := by exact_mod_cast hnat
    linarith
  constructor
  · intro hd
    refine (hd.sub hd_one).congr_eventually (M := 2) fun q hq ↦ ?_
    rw [hdel q hq]; ring
  · intro hr
    exact (hd_one.add hr).congr_eventually (M := 2) fun q hq ↦ (hdel q hq).symm

/-- For parallel `H, H' ∈ D_m`, the double deletion `D_m \ {H, H'}` has eventual quasi-period `1`
if and only if `B_m \ {H, H'}` has eventual quasi-period `1`. -/
theorem eventuallyIsQuasiPolynomialOfPeriod_shiTypeD_sdiff_pair_iff_shiTypeB
    {m : ℕ} [DecidableEq (IntegralHyperplane m)] {H H' : IntegralHyperplane m}
    (hH : H ∈ shiTypeD m) (hH' : H' ∈ shiTypeD m) (hpar : H.IsParallel H') :
    EventuallyIsQuasiPolynomialOfPeriod ℤ 1
        (fun q ↦ (charQuasiPoly ((shiTypeD m) \ {H, H'}) q : ℤ)) ↔
      EventuallyIsQuasiPolynomialOfPeriod ℤ 1
        (fun q ↦ (charQuasiPoly ((shiTypeB m) \ {H, H'}) q : ℤ)) := by
  rw [eventuallyIsQuasiPolynomialOfPeriod_shiTypeD_sdiff_pair_iff_res hH hH' hpar,
    eventuallyIsQuasiPolynomialOfPeriod_shiTypeB_sdiff_pair_iff_res
      (shiTypeD_subset_shiTypeB m hH) (shiTypeD_subset_shiTypeB m hH') hpar]
  obtain ⟨f, hf, hrel⟩ := res_shiTypeD_add_period_one_eq_shiTypeB_add_two hH
  obtain ⟨f', hf', hrel'⟩ := res_shiTypeD_add_period_one_eq_shiTypeB_add_two hH'
  have hsum : ∀ q : ℕ, 1 ≤ q →
      (resCharQuasiPoly (shiTypeD m) H q : ℤ) +
          (resCharQuasiPoly (shiTypeD m) H' q : ℤ) + (f q + f' q) =
        (resCharQuasiPoly (shiTypeB m) H (q + 2) : ℤ) +
          (resCharQuasiPoly (shiTypeB m) H' (q + 2) : ℤ) := fun q hq ↦ by
    rw [← hrel q hq, ← hrel' q hq]; ring
  conv_rhs => rw [eventually_one_shift_two_iff
    (g := fun q ↦ (resCharQuasiPoly (shiTypeB m) H (q + 2) : ℤ) +
      (resCharQuasiPoly (shiTypeB m) H' (q + 2) : ℤ)) (N := 0) fun _ _ ↦ rfl]
  constructor
  · intro hr
    exact (hr.add (hf.add hf')).congr_eventually (M := 1) fun q hq ↦ hsum q hq
  · intro hb
    refine (hb.sub (hf.add hf')).congr_eventually (M := 1) fun q hq ↦ ?_
    rw [← hsum q hq]; ring

/-! ### 3. Type B period collapse (`[HN2024]` Corollaries 1.4 and 1.6) -/

private lemma period_one_res_b_coordHyp_zero {m : ℕ} (i : Fin m) :
    EventuallyIsQuasiPolynomialOfPeriod ℤ 1
      (fun q ↦ (resCharQuasiPoly (shiTypeB m) (coordHyp i 0) q : ℤ)) := by
  rw [eventuallyIsQuasiPolynomialOfPeriod_one_iff]
  refine ⟨2 * m + 1, (shiftPoly m + 1) ^ (m - (i.1 + 1)) * (shiftPoly m + 2) ^ i.1,
    fun q hq ↦ ?_⟩
  rw [resCharQuasiPoly_shiTypeB_coordHyp_zero i hq]
  simp only [eval_add, eval_mul, eval_pow, eval_one, eval_ofNat,
    eval_shiftPoly_natCast (m := m) (q := q) (by omega)]
  push_cast; rfl

private lemma period_one_res_b_coordHyp_one {m : ℕ} (i : Fin m) :
    EventuallyIsQuasiPolynomialOfPeriod ℤ 1
      (fun q ↦ (resCharQuasiPoly (shiTypeB m) (coordHyp i 1) q : ℤ)) := by
  rw [eventuallyIsQuasiPolynomialOfPeriod_one_iff]
  refine ⟨2 * m + 1, shiftPoly m ^ i.1 * (shiftPoly m + 1) ^ (m - (i.1 + 1)), fun q hq ↦ ?_⟩
  rw [resCharQuasiPoly_shiTypeB_coordHyp_one i hq]
  simp only [eval_add, eval_mul, eval_pow, eval_one,
    eval_shiftPoly_natCast (m := m) (q := q) (by omega)]
  push_cast; rfl

private lemma period_one_res_b_diffHyp_one {m : ℕ} {i j : Fin m} (hij : i < j) :
    EventuallyIsQuasiPolynomialOfPeriod ℤ 1
      (fun q ↦ (resCharQuasiPoly (shiTypeB m) (diffHyp i j 1) q : ℤ)) := by
  rw [eventuallyIsQuasiPolynomialOfPeriod_one_iff]
  refine ⟨2 * m + 1, shiftPoly m ^ (m + i.1 - j.1) * (shiftPoly m + 1) ^ (j.1 - i.1 - 1),
    fun q hq ↦ ?_⟩
  rw [resCharQuasiPoly_shiTypeB_diffHyp_one i j hij hq]
  simp only [eval_add, eval_mul, eval_pow, eval_one,
    eval_shiftPoly_natCast (m := m) (q := q) (by omega)]
  push_cast; rfl

private noncomputable def bDiffZeroOddPoly (m : ℕ) (i j : Fin m) : ℤ[X] :=
  (shiftPoly m + 1) ^ (j.1 - i.1 - 1) * (shiftPoly m + 2) ^ (m - (j.1 + 1)) *
    ((shiftPoly m + 2) ^ (i.1 + 1) - (shiftPoly m + 1) ^ i.1)

private noncomputable def bDiffZeroEvenPoly (m : ℕ) (i j : Fin m) : ℤ[X] :=
  (shiftPoly m + 1) ^ (j.1 - i.1 - 1) * (shiftPoly m + 2) ^ i.1 *
    ((shiftPoly m + 2) ^ (m - j.1) - (shiftPoly m + 1) ^ (m - (j.1 + 1)))

private lemma res_b_diffHyp_zero_eq_odd {m : ℕ} {i j : Fin m} (hij : i < j)
    {q : ℕ} (hq : 2 * m + 1 ≤ q) (ho : Odd q) :
    (resCharQuasiPoly (shiTypeB m) (diffHyp i j 0) q : ℤ) =
      (bDiffZeroOddPoly m i j).eval (q : ℤ) := by
  rw [resCharQuasiPoly_shiTypeB_diffHyp_zero i j hij hq, ite_eq_left_iff.mpr fun h ↦ absurd ho h,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (pow_le_pow_add_one (by omega))]
  simp only [bDiffZeroOddPoly, eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_ofNat,
    eval_shiftPoly_natCast (m := m) (q := q) (by omega)]
  push_cast; rfl

private lemma res_b_diffHyp_zero_eq_even {m : ℕ} {i j : Fin m} (hij : i < j)
    {q : ℕ} (hq : 2 * m + 1 ≤ q) (he : Even q) :
    (resCharQuasiPoly (shiTypeB m) (diffHyp i j 0) q : ℤ) =
      (bDiffZeroEvenPoly m i j).eval (q : ℤ) := by
  have hle : m - (j.1 + 1) ≤ m - j.1 := by have := j.2; omega
  rw [resCharQuasiPoly_shiTypeB_diffHyp_zero i j hij hq,
    ite_eq_right_iff.mpr fun ho ↦ absurd he (Nat.not_even_iff_odd.mpr ho),
    Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (pow_le_pow_add_one hle)]
  simp only [bDiffZeroEvenPoly, eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_ofNat,
    eval_shiftPoly_natCast (m := m) (q := q) (by omega)]
  push_cast; rfl

private lemma period_one_res_b_diffHyp_zero_iff {m : ℕ} {i j : Fin m} (hij : i < j) :
    EventuallyIsQuasiPolynomialOfPeriod ℤ 1
        (fun q ↦ (resCharQuasiPoly (shiTypeB m) (diffHyp i j 0) q : ℤ)) ↔
      i.1 + j.1 + 1 = m := by
  have hj : j.1 < m := j.2
  constructor
  · intro hf
    have hev := eval_at_eq_of_eventually_one hf (N := 2 * m + 1)
      (P_odd := bDiffZeroOddPoly m i j) (P_even := bDiffZeroEvenPoly m i j)
      (fun _ hq ho ↦ res_b_diffHyp_zero_eq_odd hij hq ho)
      (fun _ hq he ↦ res_b_diffHyp_zero_eq_even hij hq he) (2 * m + 1 : ℤ)
    simp only [bDiffZeroOddPoly, bDiffZeroEvenPoly, eval_add, eval_sub, eval_mul, eval_pow,
      eval_one, eval_ofNat, eval_shiftPoly_at] at hev
    norm_num only at hev
    rw [mul_assoc, mul_assoc] at hev
    have hcancel := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ (j.1 - i.1 - 1) ≠ 0) hev
    rw [show (3 : ℤ) ^ (i.1 + 1) = 3 * 3 ^ i.1 by rw [pow_succ'] ,
      show m - j.1 = m - (j.1 + 1) + 1 by omega,
      show (3 : ℤ) ^ (m - (j.1 + 1) + 1) = 3 * 3 ^ (m - (j.1 + 1)) by rw [pow_succ']] at hcancel
    have hpowZ : ((3 ^ (m - (j.1 + 1)) * 2 ^ i.1 : ℕ) : ℤ) =
        ((3 ^ i.1 * 2 ^ (m - (j.1 + 1)) : ℕ) : ℤ) := by
      push_cast; linarith
    have hexp := eq_of_three_pow_mul_two_pow_eq (Int.ofNat.inj hpowZ)
    omega
  · intro hm
    have h1 : m - (j.1 + 1) = i.1 := by omega
    have h2 : m - j.1 = i.1 + 1 := by omega
    have hpoly : bDiffZeroOddPoly m i j = bDiffZeroEvenPoly m i j := by
      simp only [bDiffZeroOddPoly, bDiffZeroEvenPoly, h1, h2]
    rw [eventuallyIsQuasiPolynomialOfPeriod_one_iff]
    refine ⟨2 * m + 1, bDiffZeroOddPoly m i j, fun q hq ↦ ?_⟩
    by_cases ho : Odd q
    · exact res_b_diffHyp_zero_eq_odd hij hq ho
    · rw [res_b_diffHyp_zero_eq_even hij hq (Nat.not_odd_iff_even.mp ho), hpoly]

private noncomputable def bSumZeroOddPoly (m : ℕ) (i j : Fin m) : ℤ[X] :=
  if i.1 = 0 then
    shiftPoly m ^ (m - j.1) * (shiftPoly m + 1) ^ (j.1 - 1)
  else
    shiftPoly m ^ (m - (j.1 + 1)) * (shiftPoly m + 1) ^ (j.1 - i.1) *
      ((shiftPoly m + 2) ^ i.1 - (shiftPoly m + 1) ^ (i.1 - 1))

private noncomputable def bSumZeroEvenPoly (m : ℕ) (i j : Fin m) : ℤ[X] :=
  shiftPoly m ^ (m - j.1) * (shiftPoly m + 1) ^ (j.1 - i.1 - 1) * (shiftPoly m + 2) ^ i.1

private lemma res_b_sumHyp_zero_eq_odd {m : ℕ} {i j : Fin m} (hij : i < j)
    {q : ℕ} (hq : 2 * m + 1 ≤ q) (ho : Odd q) :
    (resCharQuasiPoly (shiTypeB m) (sumHyp i j 0) q : ℤ) =
      (bSumZeroOddPoly m i j).eval (q : ℤ) := by
  rw [resCharQuasiPoly_shiTypeB_sumHyp_zero i j hij hq, ite_eq_left_iff.mpr fun h ↦ absurd ho h]
  by_cases hi0 : i.1 = 0
  · simp only [hi0, ↓reduceIte, bSumZeroOddPoly, eval_add, eval_mul, eval_pow, eval_one,
      eval_shiftPoly_natCast (m := m) (q := q) (by omega)]
    push_cast; rfl
  · simp only [hi0, ↓reduceIte, bSumZeroOddPoly]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (pow_le_pow_add_one (by omega))]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_ofNat,
      eval_shiftPoly_natCast (m := m) (q := q) (by omega)]
    push_cast; rfl

private lemma res_b_sumHyp_zero_eq_even {m : ℕ} {i j : Fin m} (hij : i < j)
    {q : ℕ} (hq : 2 * m + 1 ≤ q) (he : Even q) :
    (resCharQuasiPoly (shiTypeB m) (sumHyp i j 0) q : ℤ) =
      (bSumZeroEvenPoly m i j).eval (q : ℤ) := by
  rw [resCharQuasiPoly_shiTypeB_sumHyp_zero i j hij hq,
    ite_eq_right_iff.mpr fun ho ↦ absurd he (Nat.not_even_iff_odd.mpr ho)]
  simp only [bSumZeroEvenPoly, eval_add, eval_mul, eval_pow, eval_one, eval_ofNat,
    eval_shiftPoly_natCast (m := m) (q := q) (by omega)]
  push_cast; rfl

private lemma period_one_res_b_sumHyp_zero_iff {m : ℕ} {i j : Fin m} (hij : i < j) :
    EventuallyIsQuasiPolynomialOfPeriod ℤ 1
        (fun q ↦ (resCharQuasiPoly (shiTypeB m) (sumHyp i j 0) q : ℤ)) ↔
      i.1 = 0 := by
  constructor
  · intro hf
    by_contra hi0
    have hev := eval_at_eq_of_eventually_one hf (N := 2 * m + 1)
      (P_odd := bSumZeroOddPoly m i j) (P_even := bSumZeroEvenPoly m i j)
      (fun _ hq ho ↦ res_b_sumHyp_zero_eq_odd hij hq ho)
      (fun _ hq he ↦ res_b_sumHyp_zero_eq_even hij hq he) (2 * m + 1 : ℤ)
    simp only [bSumZeroOddPoly, bSumZeroEvenPoly, hi0, ↓reduceIte, eval_add, eval_sub, eval_mul,
      eval_pow, eval_one, eval_ofNat, eval_shiftPoly_at, one_pow, one_mul] at hev
    norm_num only at hev
    set d := j.1 - i.1 - 1
    have hsub : j.1 - i.1 = d + 1 := by have : i.1 < j.1 := hij; omega
    have hi_sub : i.1 = (i.1 - 1) + 1 := by omega
    have h2i : (2 : ℤ) * 2 ^ (i.1 - 1) = 2 ^ i.1 := by
      conv_rhs => rw [hi_sub, pow_succ']
    have h2i' : (2 : ℤ) * 2 ^ d * 2 ^ (i.1 - 1) = 2 ^ d * 2 ^ i.1 := by
      rw [← h2i]; ring
    rw [hsub, pow_succ'] at hev
    have hfac : (2 : ℤ) ^ d * (2 * 3 ^ i.1 - 2 ^ i.1) = (2 : ℤ) ^ d * 3 ^ i.1 := by
      linarith
    have hcancel := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ d ≠ 0) hfac
    have hpowZ : ((3 ^ i.1 : ℕ) : ℤ) = ((2 ^ i.1 : ℕ) : ℤ) := by push_cast; linarith
    have hpowN := Int.ofNat.inj hpowZ
    exact Nat.ne_of_lt (Nat.pow_lt_pow_left (by omega : 2 < 3) hi0) hpowN.symm
  · intro hi0
    have hpoly : bSumZeroOddPoly m i j = bSumZeroEvenPoly m i j := by
      simp [bSumZeroOddPoly, bSumZeroEvenPoly, hi0]
    rw [eventuallyIsQuasiPolynomialOfPeriod_one_iff]
    refine ⟨2 * m + 1, bSumZeroOddPoly m i j, fun q hq ↦ ?_⟩
    by_cases ho : Odd q
    · exact res_b_sumHyp_zero_eq_odd hij hq ho
    · rw [res_b_sumHyp_zero_eq_even hij hq (Nat.not_odd_iff_even.mp ho), hpoly]

private noncomputable def bSumOneOddPoly (m : ℕ) (i j : Fin m) : ℤ[X] :=
  shiftPoly m ^ i.1 * (shiftPoly m + 1) ^ (j.1 - i.1) * (shiftPoly m + 2) ^ (m - (j.1 + 1))

private noncomputable def bSumOneEvenPoly (m : ℕ) (i j : Fin m) : ℤ[X] :=
  shiftPoly m ^ i.1 * (shiftPoly m + 1) ^ (j.1 - i.1 - 1) *
    ((shiftPoly m + 2) ^ (m - j.1) - (shiftPoly m + 1) ^ (m - (j.1 + 1)))

private lemma res_b_sumHyp_one_eq_odd {m : ℕ} {i j : Fin m} (hij : i < j)
    {q : ℕ} (hq : 2 * m + 1 ≤ q) (ho : Odd q) :
    (resCharQuasiPoly (shiTypeB m) (sumHyp i j 1) q : ℤ) =
      (bSumOneOddPoly m i j).eval (q : ℤ) := by
  rw [resCharQuasiPoly_shiTypeB_sumHyp_one i j hij hq, ite_eq_left_iff.mpr fun h ↦ absurd ho h]
  simp only [bSumOneOddPoly, eval_add, eval_mul, eval_pow, eval_one, eval_ofNat,
    eval_shiftPoly_natCast (m := m) (q := q) (by omega)]
  push_cast; rfl

private lemma res_b_sumHyp_one_eq_even {m : ℕ} {i j : Fin m} (hij : i < j)
    {q : ℕ} (hq : 2 * m + 1 ≤ q) (he : Even q) :
    (resCharQuasiPoly (shiTypeB m) (sumHyp i j 1) q : ℤ) =
      (bSumOneEvenPoly m i j).eval (q : ℤ) := by
  have hle : m - (j.1 + 1) ≤ m - j.1 := by have := j.2; omega
  rw [resCharQuasiPoly_shiTypeB_sumHyp_one i j hij hq,
    ite_eq_right_iff.mpr fun ho ↦ absurd he (Nat.not_even_iff_odd.mpr ho),
    Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (pow_le_pow_add_one hle)]
  simp only [bSumOneEvenPoly, eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_ofNat,
    eval_shiftPoly_natCast (m := m) (q := q) (by omega)]
  push_cast; rfl

private lemma period_one_res_b_sumHyp_one_iff {m : ℕ} {i j : Fin m} (hij : i < j) :
    EventuallyIsQuasiPolynomialOfPeriod ℤ 1
        (fun q ↦ (resCharQuasiPoly (shiTypeB m) (sumHyp i j 1) q : ℤ)) ↔
      j.1 + 1 = m := by
  have hj : j.1 < m := j.2
  constructor
  · intro hf
    have hev := eval_at_eq_of_eventually_one hf (N := 2 * m + 1)
      (P_odd := bSumOneOddPoly m i j) (P_even := bSumOneEvenPoly m i j)
      (fun _ hq ho ↦ res_b_sumHyp_one_eq_odd hij hq ho)
      (fun _ hq he ↦ res_b_sumHyp_one_eq_even hij hq he) (2 * m + 1 : ℤ)
    simp only [bSumOneOddPoly, bSumOneEvenPoly, eval_add, eval_sub, eval_mul, eval_pow, eval_one,
      eval_ofNat, eval_shiftPoly_at, one_pow, one_mul] at hev
    norm_num only at hev
    set d := j.1 - i.1 - 1
    have hsub : j.1 - i.1 = d + 1 := by have : i.1 < j.1 := hij; omega
    have hm_sub : m - j.1 = m - (j.1 + 1) + 1 := by omega
    rw [hsub, pow_succ', hm_sub, pow_succ'] at hev
    have hfac : (2 : ℤ) ^ d * (2 * 3 ^ (m - (j.1 + 1))) =
        (2 : ℤ) ^ d * (3 * 3 ^ (m - (j.1 + 1)) - 2 ^ (m - (j.1 + 1))) := by
      linarith
    have hcancel := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ d ≠ 0) hfac
    have hpowZ : ((3 ^ (m - (j.1 + 1)) : ℕ) : ℤ) = ((2 ^ (m - (j.1 + 1)) : ℕ) : ℤ) := by
      push_cast; linarith
    have hpowN := Int.ofNat.inj hpowZ
    have hzero : m - (j.1 + 1) = 0 := by
      by_contra hne
      exact Nat.ne_of_lt (Nat.pow_lt_pow_left (by omega : 2 < 3) hne) hpowN.symm
    omega
  · intro hm
    have h1 : m - (j.1 + 1) = 0 := by omega
    have h2 : m - j.1 = 1 := by omega
    have hsub : j.1 - i.1 = (j.1 - i.1 - 1) + 1 := by have : i.1 < j.1 := hij; omega
    have hpoly : bSumOneOddPoly m i j = bSumOneEvenPoly m i j := by
      dsimp only [bSumOneOddPoly, bSumOneEvenPoly]
      rw [h1, h2]
      conv_lhs => rw [hsub, pow_succ]
      ring
    rw [eventuallyIsQuasiPolynomialOfPeriod_one_iff]
    refine ⟨2 * m + 1, bSumOneOddPoly m i j, fun q hq ↦ ?_⟩
    by_cases ho : Odd q
    · exact res_b_sumHyp_one_eq_odd hij hq ho
    · rw [res_b_sumHyp_one_eq_even hij hq (Nat.not_odd_iff_even.mp ho), hpoly]

/-- Period collapse for a single deletion `B_m \ {H}` (`H ∈ B_m`, `[HN2024]` Corollary 1.4).
In 0-based `Fin m`, `x_1 + x_j = 0` (`2 ≤ j ≤ m`) corresponds to `i.1 = 0`, and `x_i + x_m = 1`
(`1 ≤ i ≤ m - 1`) corresponds to `j.1 + 1 = m`. -/
theorem periodCollapse_shiTypeB_erase_iff
    {m : ℕ} [DecidableEq (IntegralHyperplane m)] {H : IntegralHyperplane m}
    (hH : H ∈ shiTypeB m) :
    EventuallyIsQuasiPolynomialOfPeriod ℤ 1
        (fun q ↦ (charQuasiPoly ((shiTypeB m).erase H) q : ℤ)) ↔
      (∃ i : Fin m, H = coordHyp i 0 ∨ H = coordHyp i 1) ∨
      (∃ i j : Fin m, i < j ∧ H = diffHyp i j 0 ∧ i.1 + j.1 + 1 = m) ∨
      (∃ i j : Fin m, i < j ∧ H = diffHyp i j 1) ∨
      (∃ i j : Fin m, i < j ∧ H = sumHyp i j 0 ∧ i.1 = 0) ∨
      (∃ i j : Fin m, i < j ∧ H = sumHyp i j 1 ∧ j.1 + 1 = m) := by
  rw [eventuallyIsQuasiPolynomialOfPeriod_shiTypeB_erase_iff_res hH]
  constructor
  · intro hf
    rcases mem_shiTypeB_iff.mp hH with ⟨i, rfl | rfl⟩ | hD
    · exact Or.inl ⟨i, Or.inl rfl⟩
    · exact Or.inl ⟨i, Or.inr rfl⟩
    · obtain ⟨i, j, hij, rfl | rfl | rfl | rfl⟩ := mem_shiTypeD_iff.mp hD
      · exact Or.inr (Or.inl ⟨i, j, hij, rfl, (period_one_res_b_diffHyp_zero_iff hij).mp hf⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨i, j, hij, rfl, (period_one_res_b_sumHyp_zero_iff hij).mp hf⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          ⟨i, j, hij, rfl, (period_one_res_b_sumHyp_one_iff hij).mp hf⟩)))
  · rintro (⟨i, rfl | rfl⟩ | ⟨i, j, hij, rfl, hm⟩ | ⟨i, j, hij, rfl⟩ |
      ⟨i, j, hij, rfl, hi0⟩ | ⟨i, j, hij, rfl, hjm⟩)
    · exact period_one_res_b_coordHyp_zero i
    · exact period_one_res_b_coordHyp_one i
    · exact (period_one_res_b_diffHyp_zero_iff hij).mpr hm
    · exact period_one_res_b_diffHyp_one hij
    · exact (period_one_res_b_sumHyp_zero_iff hij).mpr hi0
    · exact (period_one_res_b_sumHyp_one_iff hij).mpr hjm

/-- Minimal eventual quasi-period version of `[HN2024]` Corollary 1.4 for `B_m \ {H}`. -/
theorem minEventualQuasiPeriod_shiTypeB_erase_eq_one_iff
    {m : ℕ} [DecidableEq (IntegralHyperplane m)] {H : IntegralHyperplane m}
    (hH : H ∈ shiTypeB m) :
    minEventualQuasiPeriod ℤ (fun q ↦ (charQuasiPoly ((shiTypeB m).erase H) q : ℤ)) = 1 ↔
      (∃ i : Fin m, H = coordHyp i 0 ∨ H = coordHyp i 1) ∨
      (∃ i j : Fin m, i < j ∧ H = diffHyp i j 0 ∧ i.1 + j.1 + 1 = m) ∨
      (∃ i j : Fin m, i < j ∧ H = diffHyp i j 1) ∨
      (∃ i j : Fin m, i < j ∧ H = sumHyp i j 0 ∧ i.1 = 0) ∨
      (∃ i j : Fin m, i < j ∧ H = sumHyp i j 1 ∧ j.1 + 1 = m) :=
  minEventualQuasiPeriod_eq_one_iff_eventuallyIsQuasiPolynomialOfPeriod_one.trans
    (periodCollapse_shiTypeB_erase_iff hH)

private lemma res_b_add_eq_of_pair_eq {m : ℕ} [DecidableEq (IntegralHyperplane m)]
    {H H' X Y : IntegralHyperplane m} (hne : H ≠ H')
    (hpair : ({H, H'} : Finset (IntegralHyperplane m)) = {X, Y}) (q : ℕ) :
    (resCharQuasiPoly (shiTypeB m) H q : ℤ) + (resCharQuasiPoly (shiTypeB m) H' q : ℤ) =
      (resCharQuasiPoly (shiTypeB m) X q : ℤ) + (resCharQuasiPoly (shiTypeB m) Y q : ℤ) := by
  have hmH : H ∈ ({X, Y} : Finset (IntegralHyperplane m)) := hpair ▸ Finset.mem_insert_self H _
  have hmH' : H' ∈ ({X, Y} : Finset (IntegralHyperplane m)) :=
    hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self H')
  rcases Finset.mem_insert.mp hmH with rfl | hHY <;>
    rcases Finset.mem_insert.mp hmH' with rfl | hH'Y
  · exact (hne rfl).elim
  · rw [Finset.mem_singleton.mp hH'Y]
  · rw [Finset.mem_singleton.mp hHY, add_comm]
  · rw [Finset.mem_singleton.mp hHY, Finset.mem_singleton.mp hH'Y] at hne
    exact (hne rfl).elim

private lemma period_one_res_b_add_diffHyp_iff {m : ℕ} {i j : Fin m} (hij : i < j) :
    EventuallyIsQuasiPolynomialOfPeriod ℤ 1
        (fun q ↦ (resCharQuasiPoly (shiTypeB m) (diffHyp i j 0) q : ℤ) +
          (resCharQuasiPoly (shiTypeB m) (diffHyp i j 1) q : ℤ)) ↔
      i.1 + j.1 + 1 = m := by
  have h1 := period_one_res_b_diffHyp_one (m := m) hij
  rw [← period_one_res_b_diffHyp_zero_iff (m := m) hij]
  constructor
  · intro hadd
    refine (hadd.sub h1).congr_eventually (M := 0) fun _ _ ↦ by ring
  · intro h0
    exact h0.add h1

private lemma period_one_res_b_add_sumHyp_iff {m : ℕ} {i j : Fin m} (hij : i < j) :
    EventuallyIsQuasiPolynomialOfPeriod ℤ 1
        (fun q ↦ (resCharQuasiPoly (shiTypeB m) (sumHyp i j 0) q : ℤ) +
          (resCharQuasiPoly (shiTypeB m) (sumHyp i j 1) q : ℤ)) ↔
      i.1 + j.1 + 1 = m := by
  have hj : j.1 < m := j.2
  constructor
  · intro hf
    let P_odd : ℤ[X] := bSumZeroOddPoly m i j + bSumOneOddPoly m i j
    let P_even : ℤ[X] := bSumZeroEvenPoly m i j + bSumOneEvenPoly m i j
    have hev := eval_at_eq_of_eventually_one hf (N := 2 * m + 1)
      (P_odd := P_odd) (P_even := P_even)
      (fun _ hq ho ↦ by
        rw [res_b_sumHyp_zero_eq_odd hij hq ho, res_b_sumHyp_one_eq_odd hij hq ho, ← eval_add])
      (fun _ hq he ↦ by
        rw [res_b_sumHyp_zero_eq_even hij hq he, res_b_sumHyp_one_eq_even hij hq he, ← eval_add])
      (2 * m + 1 : ℤ)
    by_cases hi0 : i.1 = 0
    · simp only [P_odd, P_even, bSumZeroOddPoly, bSumZeroEvenPoly, bSumOneOddPoly,
        bSumOneEvenPoly, hi0, ↓reduceIte, Nat.sub_zero, eval_add, eval_sub, eval_mul, eval_pow,
        eval_one, eval_ofNat, eval_shiftPoly_at, one_pow, one_mul, pow_zero, mul_one] at hev
      norm_num only at hev
      have hj1 : j.1 = (j.1 - 1) + 1 := by have : i.1 < j.1 := hij; omega
      have hm_sub : m - j.1 = m - (j.1 + 1) + 1 := by omega
      have h2j : (2 : ℤ) ^ j.1 = 2 * 2 ^ (j.1 - 1) := by
        conv_lhs => rw [hj1, pow_succ']
      have h3m : (3 : ℤ) ^ (m - j.1) = 3 * 3 ^ (m - (j.1 + 1)) := by rw [hm_sub, pow_succ']
      rw [h2j, h3m] at hev
      have hfac : (2 : ℤ) ^ (j.1 - 1) * (2 * 3 ^ (m - (j.1 + 1))) =
          (2 : ℤ) ^ (j.1 - 1) * (3 * 3 ^ (m - (j.1 + 1)) - 2 ^ (m - (j.1 + 1))) := by
        linarith
      have hcancel := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ (j.1 - 1) ≠ 0) hfac
      have hpowZ : ((3 ^ (m - (j.1 + 1)) : ℕ) : ℤ) = ((2 ^ (m - (j.1 + 1)) : ℕ) : ℤ) := by
        push_cast; linarith
      have hpowN := Int.ofNat.inj hpowZ
      have hzero : m - (j.1 + 1) = 0 := by
        by_contra hne
        exact Nat.ne_of_lt (Nat.pow_lt_pow_left (by omega : 2 < 3) hne) hpowN.symm
      omega
    · simp only [P_odd, P_even, bSumZeroOddPoly, bSumZeroEvenPoly, bSumOneOddPoly,
        bSumOneEvenPoly, hi0, ↓reduceIte, eval_add, eval_sub, eval_mul, eval_pow, eval_one,
        eval_ofNat, eval_shiftPoly_at, one_pow, one_mul] at hev
      norm_num only at hev
      set d := j.1 - i.1 - 1
      have hsub : j.1 - i.1 = d + 1 := by have : i.1 < j.1 := hij; omega
      have hi_sub : i.1 = (i.1 - 1) + 1 := by omega
      have hm_sub : m - j.1 = m - (j.1 + 1) + 1 := by omega
      have h2j : (2 : ℤ) ^ (j.1 - i.1) = 2 * 2 ^ d := by rw [hsub, pow_succ']
      have h3m : (3 : ℤ) ^ (m - j.1) = 3 * 3 ^ (m - (j.1 + 1)) := by rw [hm_sub, pow_succ']
      have h2i : (2 : ℤ) * 2 ^ (i.1 - 1) = 2 ^ i.1 := by
        conv_rhs => rw [hi_sub, pow_succ']
      rw [h2j, h3m] at hev
      have h2i' : (2 : ℤ) * 2 ^ d * 2 ^ (i.1 - 1) = 2 ^ d * 2 ^ i.1 := by
        rw [← h2i]; ring
      have hfac : (2 : ℤ) ^ d * (2 * 3 ^ i.1 - 2 ^ i.1 + 2 * 3 ^ (m - (j.1 + 1))) =
          (2 : ℤ) ^ d * (3 ^ i.1 + (3 * 3 ^ (m - (j.1 + 1)) - 2 ^ (m - (j.1 + 1)))) := by
        linarith
      have hcancel := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ d ≠ 0) hfac
      have hpoweq : (3 : ℤ) ^ i.1 - 2 ^ i.1 =
          (3 : ℤ) ^ (m - (j.1 + 1)) - 2 ^ (m - (j.1 + 1)) := by linarith
      have hexp := strictMono_three_pow_sub_two_pow.injective hpoweq
      omega
  · intro hm
    by_cases hi0 : i.1 = 0
    · have hj1 : j.1 + 1 = m := by omega
      exact ((period_one_res_b_sumHyp_zero_iff hij).mpr hi0).add
        ((period_one_res_b_sumHyp_one_iff hij).mpr hj1)
    · have h1 : m - (j.1 + 1) = i.1 := by omega
      have h2 : m - j.1 = i.1 + 1 := by omega
      have hsub : j.1 - i.1 = (j.1 - i.1 - 1) + 1 := by have : i.1 < j.1 := hij; omega
      have hi_sub : i.1 = (i.1 - 1) + 1 := by omega
      have hjd : (shiftPoly m + 1) ^ (j.1 - i.1) =
          (shiftPoly m + 1) ^ (j.1 - i.1 - 1) * (shiftPoly m + 1) := by
        conv_lhs => rw [hsub, pow_succ]
      have hp : (shiftPoly m + 1) ^ i.1 =
          (shiftPoly m + 1) ^ (i.1 - 1) * (shiftPoly m + 1) := by
        conv_lhs => rw [hi_sub, pow_succ]
      let P : ℤ[X] := shiftPoly m ^ i.1 * (shiftPoly m + 1) ^ (j.1 - i.1) *
        (2 * (shiftPoly m + 2) ^ i.1 - (shiftPoly m + 1) ^ (i.1 - 1))
      have hsumO : bSumZeroOddPoly m i j + bSumOneOddPoly m i j = P := by
        simp only [bSumZeroOddPoly, bSumOneOddPoly, hi0, ↓reduceIte, h1, P]; ring
      have hsumE : bSumZeroEvenPoly m i j + bSumOneEvenPoly m i j = P := by
        dsimp only [bSumZeroEvenPoly, bSumOneEvenPoly, P]
        rw [h1, h2, hjd, hp, pow_succ (shiftPoly m) i.1, pow_succ (shiftPoly m + 2) i.1]
        ring
      rw [eventuallyIsQuasiPolynomialOfPeriod_one_iff]
      refine ⟨2 * m + 1, P, fun q hq ↦ ?_⟩
      by_cases ho : Odd q
      · rw [res_b_sumHyp_zero_eq_odd hij hq ho, res_b_sumHyp_one_eq_odd hij hq ho, ← eval_add,
          hsumO]
      · have he := Nat.not_odd_iff_even.mp ho
        rw [res_b_sumHyp_zero_eq_even hij hq he, res_b_sumHyp_one_eq_even hij hq he, ← eval_add,
          hsumE]

/-- Period collapse for a parallel double deletion `B_m \ {H, H'}` (`[HN2024]` Corollary 1.6).
In 0-based `Fin m`, the condition `x_i ± x_{m+1-i}` (`1 ≤ i < m + 1 - i ≤ m`) becomes `i < j`
with `i.1 + j.1 + 1 = m`. -/
theorem periodCollapse_shiTypeB_sdiff_pair_iff
    {m : ℕ} [DecidableEq (IntegralHyperplane m)] {H H' : IntegralHyperplane m}
    (hH : H ∈ shiTypeB m) (hH' : H' ∈ shiTypeB m) (hpar : H.IsParallel H') :
    EventuallyIsQuasiPolynomialOfPeriod ℤ 1
        (fun q ↦ (charQuasiPoly ((shiTypeB m) \ {H, H'}) q : ℤ)) ↔
      (∃ i : Fin m, ({H, H'} : Finset _) = {coordHyp i 0, coordHyp i 1}) ∨
      (∃ i j : Fin m, i < j ∧ ({H, H'} : Finset _) = {diffHyp i j 0, diffHyp i j 1} ∧
        i.1 + j.1 + 1 = m) ∨
      (∃ i j : Fin m, i < j ∧ ({H, H'} : Finset _) = {sumHyp i j 0, sumHyp i j 1} ∧
        i.1 + j.1 + 1 = m) := by
  rw [eventuallyIsQuasiPolynomialOfPeriod_shiTypeB_sdiff_pair_iff_res hH hH' hpar]
  constructor
  · intro hf
    rcases (isParallel_iff_of_mem_shiTypeB hH hH').mp hpar with
      ⟨i, hpair⟩ | ⟨i, j, hij, hpair | hpair⟩
    · exact Or.inl ⟨i, hpair⟩
    · have hf' : EventuallyIsQuasiPolynomialOfPeriod ℤ 1
          (fun q ↦ (resCharQuasiPoly (shiTypeB m) (diffHyp i j 0) q : ℤ) +
            (resCharQuasiPoly (shiTypeB m) (diffHyp i j 1) q : ℤ)) := by
        simpa only [funext (res_b_add_eq_of_pair_eq hpar.ne hpair)] using hf
      exact Or.inr (Or.inl ⟨i, j, hij, hpair, (period_one_res_b_add_diffHyp_iff hij).mp hf'⟩)
    · have hf' : EventuallyIsQuasiPolynomialOfPeriod ℤ 1
          (fun q ↦ (resCharQuasiPoly (shiTypeB m) (sumHyp i j 0) q : ℤ) +
            (resCharQuasiPoly (shiTypeB m) (sumHyp i j 1) q : ℤ)) := by
        simpa only [funext (res_b_add_eq_of_pair_eq hpar.ne hpair)] using hf
      exact Or.inr (Or.inr ⟨i, j, hij, hpair, (period_one_res_b_add_sumHyp_iff hij).mp hf'⟩)
  · rintro (⟨i, hpair⟩ | ⟨i, j, hij, hpair, hm⟩ | ⟨i, j, hij, hpair, hm⟩)
    · simpa only [funext (res_b_add_eq_of_pair_eq hpar.ne hpair)] using
        (period_one_res_b_coordHyp_zero i).add (period_one_res_b_coordHyp_one i)
    · simpa only [funext (res_b_add_eq_of_pair_eq hpar.ne hpair)] using
        (period_one_res_b_add_diffHyp_iff hij).mpr hm
    · simpa only [funext (res_b_add_eq_of_pair_eq hpar.ne hpair)] using
        (period_one_res_b_add_sumHyp_iff hij).mpr hm

/-- Minimal eventual quasi-period version of `[HN2024]` Corollary 1.6 for `B_m \ {H, H'}`. -/
theorem minEventualQuasiPeriod_shiTypeB_sdiff_pair_eq_one_iff
    {m : ℕ} [DecidableEq (IntegralHyperplane m)] {H H' : IntegralHyperplane m}
    (hH : H ∈ shiTypeB m) (hH' : H' ∈ shiTypeB m) (hpar : H.IsParallel H') :
    minEventualQuasiPeriod ℤ (fun q ↦ (charQuasiPoly ((shiTypeB m) \ {H, H'}) q : ℤ)) = 1 ↔
      (∃ i : Fin m, ({H, H'} : Finset _) = {coordHyp i 0, coordHyp i 1}) ∨
      (∃ i j : Fin m, i < j ∧ ({H, H'} : Finset _) = {diffHyp i j 0, diffHyp i j 1} ∧
        i.1 + j.1 + 1 = m) ∨
      (∃ i j : Fin m, i < j ∧ ({H, H'} : Finset _) = {sumHyp i j 0, sumHyp i j 1} ∧
        i.1 + j.1 + 1 = m) :=
  minEventualQuasiPeriod_eq_one_iff_eventuallyIsQuasiPolynomialOfPeriod_one.trans
    (periodCollapse_shiTypeB_sdiff_pair_iff hH hH' hpar)

/-! ### 4. Type D period collapse (Corollaries 1.8(2) and 1.9(2)) -/

/-- For `H ∈ D_m`, the characteristic quasi-polynomial of the deletion `D_m \ {H}` collapses to a
polynomial (period `1`) if and only if (in 0-based `Fin m`, corresponding to `1 ≤ i ≤ m` with
`j = m + 1 - i` in 1-based indexing) `H = {x_i - x_j = 0}` with `i < j` and `i + j + 1 = m`,
`H = {x_i - x_j = 1}` with `i < j`, `H = {x_0 + x_j = 0}` with `0 < j`, or `H = {x_i + x_{m-1} = 1}`
with `i < m - 1` (Corollary 1.8(2)). -/
theorem periodCollapse_shiTypeD_erase_iff
    {m : ℕ} [DecidableEq (IntegralHyperplane m)] {H : IntegralHyperplane m}
    (hH : H ∈ shiTypeD m) :
    EventuallyIsQuasiPolynomialOfPeriod ℤ 1
        (fun q ↦ (charQuasiPoly ((shiTypeD m).erase H) q : ℤ)) ↔
      (∃ i j : Fin m, i < j ∧ H = diffHyp i j 0 ∧ i.1 + j.1 + 1 = m) ∨
      (∃ i j : Fin m, i < j ∧ H = diffHyp i j 1) ∨
      (∃ i j : Fin m, i < j ∧ H = sumHyp i j 0 ∧ i.1 = 0) ∨
      (∃ i j : Fin m, i < j ∧ H = sumHyp i j 1 ∧ j.1 + 1 = m) := by
  rw [eventuallyIsQuasiPolynomialOfPeriod_shiTypeD_erase_iff_shiTypeB hH,
    periodCollapse_shiTypeB_erase_iff (shiTypeD_subset_shiTypeB m hH)]
  constructor
  · rintro (⟨i, h0 | h1⟩ | hrest)
    · exact (coordHyp_notMem_shiTypeD i 0 (h0 ▸ hH)).elim
    · exact (coordHyp_notMem_shiTypeD i 1 (h1 ▸ hH)).elim
    · exact hrest
  · exact Or.inr

/-- Minimal eventual quasi-period version of Corollary 1.8(2) for `D_m \ {H}`. -/
theorem minEventualQuasiPeriod_shiTypeD_erase_eq_one_iff
    {m : ℕ} [DecidableEq (IntegralHyperplane m)] {H : IntegralHyperplane m}
    (hH : H ∈ shiTypeD m) :
    minEventualQuasiPeriod ℤ (fun q ↦ (charQuasiPoly ((shiTypeD m).erase H) q : ℤ)) = 1 ↔
      (∃ i j : Fin m, i < j ∧ H = diffHyp i j 0 ∧ i.1 + j.1 + 1 = m) ∨
      (∃ i j : Fin m, i < j ∧ H = diffHyp i j 1) ∨
      (∃ i j : Fin m, i < j ∧ H = sumHyp i j 0 ∧ i.1 = 0) ∨
      (∃ i j : Fin m, i < j ∧ H = sumHyp i j 1 ∧ j.1 + 1 = m) :=
  minEventualQuasiPeriod_eq_one_iff_eventuallyIsQuasiPolynomialOfPeriod_one.trans
    (periodCollapse_shiTypeD_erase_iff hH)

/-- For parallel hyperplanes `H, H' ∈ D_m`, the characteristic quasi-polynomial of the double
deletion `D_m \ {H, H'}` collapses to a polynomial (period `1`) if and only if (in 0-based
`Fin m`, corresponding to `1 ≤ i < m + 1 - i ≤ m` in 1-based indexing) `{H, H'}` is
`{x_i - x_j = 0, x_i - x_j = 1}` or `{x_i + x_j = 0, x_i + x_j = 1}` for some `i < j` with
`i + j + 1 = m` (Corollary 1.9(2)). -/
theorem periodCollapse_shiTypeD_sdiff_pair_iff
    {m : ℕ} [DecidableEq (IntegralHyperplane m)] {H H' : IntegralHyperplane m}
    (hH : H ∈ shiTypeD m) (hH' : H' ∈ shiTypeD m) (hpar : H.IsParallel H') :
    EventuallyIsQuasiPolynomialOfPeriod ℤ 1
        (fun q ↦ (charQuasiPoly ((shiTypeD m) \ {H, H'}) q : ℤ)) ↔
      (∃ i j : Fin m, i < j ∧ ({H, H'} : Finset _) = {diffHyp i j 0, diffHyp i j 1} ∧
        i.1 + j.1 + 1 = m) ∨
      (∃ i j : Fin m, i < j ∧ ({H, H'} : Finset _) = {sumHyp i j 0, sumHyp i j 1} ∧
        i.1 + j.1 + 1 = m) := by
  rw [eventuallyIsQuasiPolynomialOfPeriod_shiTypeD_sdiff_pair_iff_shiTypeB hH hH' hpar,
    periodCollapse_shiTypeB_sdiff_pair_iff (shiTypeD_subset_shiTypeB m hH)
      (shiTypeD_subset_shiTypeB m hH') hpar]
  constructor
  · rintro (⟨i, hpair⟩ | hrest)
    · exfalso
      have h0 : coordHyp i 0 ∈ ({H, H'} : Finset (IntegralHyperplane m)) := by
        rw [hpair]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp h0 with h0H | h0H'
      · exact coordHyp_notMem_shiTypeD i 0 (h0H ▸ hH)
      · exact coordHyp_notMem_shiTypeD i 0 (Finset.mem_singleton.mp h0H' ▸ hH')
    · exact hrest
  · exact Or.inr

/-- Minimal eventual quasi-period version of Corollary 1.9(2) for `D_m \ {H, H'}`. -/
theorem minEventualQuasiPeriod_shiTypeD_sdiff_pair_eq_one_iff
    {m : ℕ} [DecidableEq (IntegralHyperplane m)] {H H' : IntegralHyperplane m}
    (hH : H ∈ shiTypeD m) (hH' : H' ∈ shiTypeD m) (hpar : H.IsParallel H') :
    minEventualQuasiPeriod ℤ (fun q ↦ (charQuasiPoly ((shiTypeD m) \ {H, H'}) q : ℤ)) = 1 ↔
      (∃ i j : Fin m, i < j ∧ ({H, H'} : Finset _) = {diffHyp i j 0, diffHyp i j 1} ∧
        i.1 + j.1 + 1 = m) ∨
      (∃ i j : Fin m, i < j ∧ ({H, H'} : Finset _) = {sumHyp i j 0, sumHyp i j 1} ∧
        i.1 + j.1 + 1 = m) :=
  minEventualQuasiPeriod_eq_one_iff_eventuallyIsQuasiPolynomialOfPeriod_one.trans
    (periodCollapse_shiTypeD_sdiff_pair_iff hH hH' hpar)

end Papers.arxiv_2509_02043
