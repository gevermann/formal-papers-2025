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
public import Papers.arxiv_2509_02043.TypeCSingle
public import Papers.arxiv_2509_02043.TypeCPairDiff
public import Papers.arxiv_2509_02043.TypeCPairSum

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-!
# Period Collapse for Type C Shi Arrangement Deletions

Formalizes the polynomiality (period `1`) of the type `C` Shi arrangement `C_m`, the reduction
of single-deletion period collapse to restriction period collapse, and the classifications of
period collapse for single deletions (Corollary 1.8(1)) and parallel double deletions
(Corollary 1.9(1)) from Akihiro Higashitani, Masato Konoike, Norihiro Nakashima, and Satoshi Ono,
*Characteristic quasi-polynomials of deletions of Shi arrangements of type C and type D*
(`arXiv:2509.02043`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_02043.eventuallyIsQuasiPolynomialOfPeriod_one_shiTypeC`,
  `Papers.arxiv_2509_02043.minEventualQuasiPeriod_shiTypeC_eq_one`: eventual period `1` of
  `C_m`.
- `minEventualQuasiPeriod_eq_one_iff_eventuallyIsQuasiPolynomialOfPeriod_one` (in
  `Papers.arxiv_2509_02043`),
  `Papers.arxiv_2509_02043.eventuallyIsQuasiPolynomialOfPeriod_shiTypeC_erase_iff_res`: general
  period-`1` equivalences and deletion-to-restriction reduction.
- `Papers.arxiv_2509_02043.periodCollapse_shiTypeC_erase_iff`,
  `Papers.arxiv_2509_02043.minEventualQuasiPeriod_shiTypeC_erase_eq_one_iff`: single-deletion
  period collapse for `C_m` (Corollary 1.8(1)).
- `Papers.arxiv_2509_02043.periodCollapse_shiTypeC_sdiff_pair_iff`,
  `Papers.arxiv_2509_02043.minEventualQuasiPeriod_shiTypeC_sdiff_pair_eq_one_iff`: parallel
  double-deletion period collapse for `C_m` (Corollary 1.9(1)).

## Source correspondence

- `main.tex` lines 269–295 and lines 1687–1754:
  `periodCollapse_shiTypeC_erase_iff`, `minEventualQuasiPeriod_shiTypeC_erase_eq_one_iff`,
  `periodCollapse_shiTypeC_sdiff_pair_iff`,
  `minEventualQuasiPeriod_shiTypeC_sdiff_pair_eq_one_iff`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_02043

open Polynomial

/-! ### 1. Polynomial period-1 helpers and `shiTypeC` polynomiality -/

/-- A sequence `f : ℕ → ℤ` has minimal eventual quasi-period `1` if and only if it is eventually
quasi-polynomial of period `1`. -/
theorem minEventualQuasiPeriod_eq_one_iff_eventuallyIsQuasiPolynomialOfPeriod_one {f : ℕ → ℤ} :
    minEventualQuasiPeriod ℤ f = 1 ↔ EventuallyIsQuasiPolynomialOfPeriod ℤ 1 f := by
  constructor
  · intro h
    have hpos : 0 < minEventualQuasiPeriod ℤ f := by omega
    have hspec := minEventualQuasiPeriod_spec (minEventualQuasiPeriod_pos_iff.mp hpos)
    rwa [h] at hspec
  · intro hf
    have hle := minEventualQuasiPeriod_le_of_period hf
    have hpos := minEventualQuasiPeriod_pos hf.eventuallyIsQuasiPolynomial
    omega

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

/-- The characteristic quasi-polynomial of the type `C` Shi arrangement `C_m` eventually agrees
with a single polynomial (period `1`) for all `m : ℕ`. -/
theorem eventuallyIsQuasiPolynomialOfPeriod_one_shiTypeC (m : ℕ) :
    EventuallyIsQuasiPolynomialOfPeriod ℤ 1 (fun q ↦ (charQuasiPoly (shiTypeC m) q : ℤ)) := by
  rw [eventuallyIsQuasiPolynomialOfPeriod_one_iff]
  refine ⟨2 * m + 1, shiftPoly m ^ m, fun q hq ↦ ?_⟩
  rw [charQuasiPoly_shiTypeC hq, Nat.cast_pow, eval_pow,
    eval_shiftPoly_natCast (m := m) (q := q) (by omega)]

/-- The minimal eventual quasi-period of the characteristic quasi-polynomial of `C_m` is `1`. -/
theorem minEventualQuasiPeriod_shiTypeC_eq_one (m : ℕ) :
    minEventualQuasiPeriod ℤ (fun q ↦ (charQuasiPoly (shiTypeC m) q : ℤ)) = 1 :=
  minEventualQuasiPeriod_eq_one_iff_eventuallyIsQuasiPolynomialOfPeriod_one.mpr
    (eventuallyIsQuasiPolynomialOfPeriod_one_shiTypeC m)

/-! ### 2. Single-deletion period collapse (Corollary 1.8(1)) -/

/-- Period collapse for a single deletion `C_m \ {H}` (`H ∈ C_m`) is equivalent to period collapse
for the restriction `(C_m)^H`. -/
theorem eventuallyIsQuasiPolynomialOfPeriod_shiTypeC_erase_iff_res
    {m : ℕ} [DecidableEq (IntegralHyperplane m)] {H : IntegralHyperplane m}
    (hH : H ∈ shiTypeC m) :
    EventuallyIsQuasiPolynomialOfPeriod ℤ 1
        (fun q ↦ (charQuasiPoly ((shiTypeC m).erase H) q : ℤ)) ↔
      EventuallyIsQuasiPolynomialOfPeriod ℤ 1
        (fun q ↦ (resCharQuasiPoly (shiTypeC m) H q : ℤ)) := by
  have hc := eventuallyIsQuasiPolynomialOfPeriod_one_shiTypeC m
  have hdel : ∀ q : ℕ, 1 ≤ q →
      (charQuasiPoly ((shiTypeC m).erase H) q : ℤ) =
        (charQuasiPoly (shiTypeC m) q : ℤ) + (resCharQuasiPoly (shiTypeC m) H q : ℤ) := by
    intro q hq
    have hq0 : 0 < q := by omega
    have hnat := charQuasiPoly_erase_eq_add_resCharQuasiPoly hH
      (fun H' hH' hne ↦ not_ratHyperplane_subset_of_mem_shiTypeC hH hH' hne) hq0
    exact_mod_cast hnat
  constructor
  · intro hd
    refine (hd.sub hc).congr_eventually (M := 1) fun q hq ↦ ?_
    rw [hdel q hq]; ring
  · intro hr
    exact (hc.add hr).congr_eventually (M := 1) fun q hq ↦ (hdel q hq).symm

private lemma not_period_one_res_doubleCoordHyp_zero {m : ℕ} (i : Fin m) :
    ¬ EventuallyIsQuasiPolynomialOfPeriod ℤ 1
      (fun q ↦ (resCharQuasiPoly (shiTypeC m) (doubleCoordHyp i 0) q : ℤ)) := by
  intro hf
  let P_odd : ℤ[X] := shiftPoly m ^ (m - (i.1 + 1)) * (shiftPoly m + 1) ^ i.1
  let P_even : ℤ[X] := 2 * shiftPoly m ^ (m - (i.1 + 1)) * (shiftPoly m + 1) ^ i.1
  have hev := eval_at_eq_of_eventually_one hf (N := 2 * m + 1) (P_odd := P_odd) (P_even := P_even)
    (fun q hq ho ↦ by
      rw [resCharQuasiPoly_shiTypeC_doubleCoordHyp_zero i hq]
      simp only [ho, ↓reduceIte, P_odd, eval_add, eval_mul, eval_pow, eval_one,
        eval_shiftPoly_natCast (m := m) (q := q) (by omega)]
      push_cast; rfl)
    (fun q hq he ↦ by
      rw [resCharQuasiPoly_shiTypeC_doubleCoordHyp_zero i hq]
      simp only [Nat.not_odd_iff_even.mpr he, ↓reduceIte, P_even, eval_add, eval_mul,
        eval_ofNat, eval_pow, eval_one, eval_shiftPoly_natCast (m := m) (q := q) (by omega)]
      push_cast; rfl)
    (2 * m + 1 : ℤ)
  simp only [P_odd, P_even, eval_add, eval_mul, eval_ofNat, eval_pow, eval_one,
    eval_shiftPoly_at, one_pow, one_mul, mul_one] at hev
  norm_num only at hev
  have hpos : (0 : ℤ) < 2 ^ i.1 := by positivity
  linarith

private lemma not_period_one_res_doubleCoordHyp_one {m : ℕ} (i : Fin m) :
    ¬ EventuallyIsQuasiPolynomialOfPeriod ℤ 1
      (fun q ↦ (resCharQuasiPoly (shiTypeC m) (doubleCoordHyp i 1) q : ℤ)) := by
  intro hf
  let P_odd : ℤ[X] := shiftPoly m ^ i.1 * (shiftPoly m + 1) ^ (m - (i.1 + 1))
  have hev := eval_at_eq_of_eventually_one hf (N := 2 * m + 1) (P_odd := P_odd) (P_even := 0)
    (fun q hq ho ↦ by
      rw [resCharQuasiPoly_shiTypeC_doubleCoordHyp_one i hq]
      simp only [ho, ↓reduceIte, P_odd, eval_add, eval_mul, eval_pow, eval_one,
        eval_shiftPoly_natCast (m := m) (q := q) (by omega)]
      push_cast; rfl)
    (fun q hq he ↦ by
      rw [resCharQuasiPoly_shiTypeC_doubleCoordHyp_one i hq]
      simp [Nat.not_odd_iff_even.mpr he])
    (2 * m + 1 : ℤ)
  simp only [P_odd, eval_add, eval_mul, eval_pow, eval_one, eval_shiftPoly_at,
    one_pow, one_mul, eval_zero] at hev
  norm_num only at hev
  have hpos : (0 : ℤ) < 2 ^ (m - (i.1 + 1)) := by positivity
  linarith

private lemma period_one_res_diffHyp_zero {m : ℕ} {i j : Fin m} (hij : i < j) :
    EventuallyIsQuasiPolynomialOfPeriod ℤ 1
      (fun q ↦ (resCharQuasiPoly (shiTypeC m) (diffHyp i j 0) q : ℤ)) := by
  rw [eventuallyIsQuasiPolynomialOfPeriod_one_iff]
  refine ⟨2 * m + 1, (shiftPoly m + 1) ^ (j.1 - i.1 - 1) * (shiftPoly m + 2) ^ (m - j.1 + i.1),
    fun q hq ↦ ?_⟩
  rw [resCharQuasiPoly_shiTypeC_diffHyp_zero i j hij hq]
  simp only [eval_add, eval_mul, eval_pow, eval_one, eval_ofNat,
    eval_shiftPoly_natCast (m := m) (q := q) (by omega)]
  push_cast; rfl

private lemma period_one_res_diffHyp_one {m : ℕ} {i j : Fin m} (hij : i < j) :
    EventuallyIsQuasiPolynomialOfPeriod ℤ 1
      (fun q ↦ (resCharQuasiPoly (shiTypeC m) (diffHyp i j 1) q : ℤ)) := by
  rw [eventuallyIsQuasiPolynomialOfPeriod_one_iff]
  refine ⟨2 * m + 1, shiftPoly m ^ (m - j.1 + i.1) * (shiftPoly m + 1) ^ (j.1 - i.1 - 1),
    fun q hq ↦ ?_⟩
  rw [resCharQuasiPoly_shiTypeC_diffHyp_one i j hij hq]
  simp only [eval_add, eval_mul, eval_pow, eval_one,
    eval_shiftPoly_natCast (m := m) (q := q) (by omega)]
  push_cast; rfl

private noncomputable def sumHypZeroOddPoly (m : ℕ) (i j : Fin m) : ℤ[X] :=
  shiftPoly m ^ (m - (j.1 + 1)) * (shiftPoly m + 1) ^ (j.1 - i.1) * (shiftPoly m + 2) ^ i.1

private noncomputable def sumHypZeroEvenPoly (m : ℕ) (i j : Fin m) : ℤ[X] :=
  shiftPoly m ^ (m - (j.1 + 1)) * (shiftPoly m + 1) ^ (j.1 - i.1 - 1) *
    (shiftPoly m + 2) ^ (i.1 + 1)

private noncomputable def sumHypOneOddPoly (m : ℕ) (i j : Fin m) : ℤ[X] :=
  shiftPoly m ^ i.1 * (shiftPoly m + 1) ^ (j.1 - i.1) * (shiftPoly m + 2) ^ (m - (j.1 + 1))

private noncomputable def sumHypOneEvenPoly (m : ℕ) (i j : Fin m) : ℤ[X] :=
  shiftPoly m ^ (i.1 + 1) * (shiftPoly m + 1) ^ (j.1 - i.1 - 1) *
    (shiftPoly m + 2) ^ (m - (j.1 + 1))

private lemma res_sumHyp_zero_eq_odd {m : ℕ} {i j : Fin m} (hij : i < j)
    {q : ℕ} (hq : 2 * m + 1 ≤ q) (ho : Odd q) :
    (resCharQuasiPoly (shiTypeC m) (sumHyp i j 0) q : ℤ) =
      (sumHypZeroOddPoly m i j).eval (q : ℤ) := by
  rw [resCharQuasiPoly_shiTypeC_sumHyp_zero i j hij hq]
  simp only [ho, ↓reduceIte, sumHypZeroOddPoly, eval_add, eval_mul, eval_pow, eval_one,
    eval_ofNat, eval_shiftPoly_natCast (m := m) (q := q) (by omega)]
  push_cast; rfl

private lemma res_sumHyp_zero_eq_even {m : ℕ} {i j : Fin m} (hij : i < j)
    {q : ℕ} (hq : 2 * m + 1 ≤ q) (he : Even q) :
    (resCharQuasiPoly (shiTypeC m) (sumHyp i j 0) q : ℤ) =
      (sumHypZeroEvenPoly m i j).eval (q : ℤ) := by
  rw [resCharQuasiPoly_shiTypeC_sumHyp_zero i j hij hq]
  simp only [Nat.not_odd_iff_even.mpr he, ↓reduceIte, sumHypZeroEvenPoly, eval_add, eval_mul,
    eval_pow, eval_one, eval_ofNat, eval_shiftPoly_natCast (m := m) (q := q) (by omega)]
  push_cast; rfl

private lemma res_sumHyp_one_eq_odd {m : ℕ} {i j : Fin m} (hij : i < j)
    {q : ℕ} (hq : 2 * m + 1 ≤ q) (ho : Odd q) :
    (resCharQuasiPoly (shiTypeC m) (sumHyp i j 1) q : ℤ) =
      (sumHypOneOddPoly m i j).eval (q : ℤ) := by
  rw [resCharQuasiPoly_shiTypeC_sumHyp_one i j hij hq]
  simp only [ho, ↓reduceIte, sumHypOneOddPoly, eval_add, eval_mul, eval_pow, eval_one,
    eval_ofNat, eval_shiftPoly_natCast (m := m) (q := q) (by omega)]
  push_cast; rfl

private lemma res_sumHyp_one_eq_even {m : ℕ} {i j : Fin m} (hij : i < j)
    {q : ℕ} (hq : 2 * m + 1 ≤ q) (he : Even q) :
    (resCharQuasiPoly (shiTypeC m) (sumHyp i j 1) q : ℤ) =
      (sumHypOneEvenPoly m i j).eval (q : ℤ) := by
  rw [resCharQuasiPoly_shiTypeC_sumHyp_one i j hij hq]
  simp only [Nat.not_odd_iff_even.mpr he, ↓reduceIte, sumHypOneEvenPoly, eval_add, eval_mul,
    eval_pow, eval_one, eval_ofNat, eval_shiftPoly_natCast (m := m) (q := q) (by omega)]
  push_cast; rfl

private lemma not_period_one_res_sumHyp_zero {m : ℕ} {i j : Fin m} (hij : i < j) :
    ¬ EventuallyIsQuasiPolynomialOfPeriod ℤ 1
      (fun q ↦ (resCharQuasiPoly (shiTypeC m) (sumHyp i j 0) q : ℤ)) := by
  intro hf
  have hev := eval_at_eq_of_eventually_one hf (N := 2 * m + 1)
    (P_odd := sumHypZeroOddPoly m i j) (P_even := sumHypZeroEvenPoly m i j)
    (fun _ hq ho ↦ res_sumHyp_zero_eq_odd hij hq ho)
    (fun _ hq he ↦ res_sumHyp_zero_eq_even hij hq he) (2 * m + 1 : ℤ)
  simp only [sumHypZeroOddPoly, sumHypZeroEvenPoly, eval_add, eval_mul, eval_pow, eval_one,
    eval_ofNat, eval_shiftPoly_at, one_pow, one_mul] at hev
  norm_num only at hev
  set d := j.1 - i.1 - 1
  have hsub : j.1 - i.1 = d + 1 := by have : i.1 < j.1 := hij; omega
  rw [hsub, pow_succ, pow_succ] at hev
  have hpos : (0 : ℤ) < 2 ^ d * 3 ^ i.1 := by positivity
  linarith

private lemma not_period_one_res_sumHyp_one {m : ℕ} {i j : Fin m} (hij : i < j) :
    ¬ EventuallyIsQuasiPolynomialOfPeriod ℤ 1
      (fun q ↦ (resCharQuasiPoly (shiTypeC m) (sumHyp i j 1) q : ℤ)) := by
  intro hf
  have hev := eval_at_eq_of_eventually_one hf (N := 2 * m + 1)
    (P_odd := sumHypOneOddPoly m i j) (P_even := sumHypOneEvenPoly m i j)
    (fun _ hq ho ↦ res_sumHyp_one_eq_odd hij hq ho)
    (fun _ hq he ↦ res_sumHyp_one_eq_even hij hq he) (2 * m + 1 : ℤ)
  simp only [sumHypOneOddPoly, sumHypOneEvenPoly, eval_add, eval_mul, eval_pow, eval_one,
    eval_ofNat, eval_shiftPoly_at, one_pow, one_mul] at hev
  norm_num only at hev
  set d := j.1 - i.1 - 1
  have hsub : j.1 - i.1 = d + 1 := by have : i.1 < j.1 := hij; omega
  rw [hsub, pow_succ] at hev
  have hpos : (0 : ℤ) < 2 ^ d * 3 ^ (m - (j.1 + 1)) := by positivity
  linarith

/-- For a hyperplane `H ∈ C_m`, the characteristic quasi-polynomial of the deletion `C_m \ {H}`
collapses to a polynomial (period `1`) if and only if `H = {x_i - x_j = 0}` or
`H = {x_i - x_j = 1}` for some `i < j` (Corollary 1.8(1)). -/
theorem periodCollapse_shiTypeC_erase_iff
    {m : ℕ} [DecidableEq (IntegralHyperplane m)] {H : IntegralHyperplane m}
    (hH : H ∈ shiTypeC m) :
    EventuallyIsQuasiPolynomialOfPeriod ℤ 1
        (fun q ↦ (charQuasiPoly ((shiTypeC m).erase H) q : ℤ)) ↔
      ∃ i j : Fin m, i < j ∧ (H = diffHyp i j 0 ∨ H = diffHyp i j 1) := by
  rw [eventuallyIsQuasiPolynomialOfPeriod_shiTypeC_erase_iff_res hH]
  constructor
  · intro hf
    rcases mem_shiTypeC_iff.mp hH with ⟨i, rfl | rfl⟩ | hD
    · exact (not_period_one_res_doubleCoordHyp_zero i hf).elim
    · exact (not_period_one_res_doubleCoordHyp_one i hf).elim
    · obtain ⟨i, j, hij, rfl | rfl | rfl | rfl⟩ := mem_shiTypeD_iff.mp hD
      · exact ⟨i, j, hij, Or.inl rfl⟩
      · exact ⟨i, j, hij, Or.inr rfl⟩
      · exact (not_period_one_res_sumHyp_zero hij hf).elim
      · exact (not_period_one_res_sumHyp_one hij hf).elim
  · rintro ⟨i, j, hij, rfl | rfl⟩
    · exact period_one_res_diffHyp_zero hij
    · exact period_one_res_diffHyp_one hij

/-- Minimal eventual quasi-period version of Corollary 1.8(1): for `H ∈ C_m`, the minimal
eventual quasi-period of `|M((C_m \ {H})_q)|` equals `1` if and only if `H = {x_i - x_j = 0}` or
`H = {x_i - x_j = 1}` for some `i < j`. -/
theorem minEventualQuasiPeriod_shiTypeC_erase_eq_one_iff
    {m : ℕ} [DecidableEq (IntegralHyperplane m)] {H : IntegralHyperplane m}
    (hH : H ∈ shiTypeC m) :
    minEventualQuasiPeriod ℤ (fun q ↦ (charQuasiPoly ((shiTypeC m).erase H) q : ℤ)) = 1 ↔
      ∃ i j : Fin m, i < j ∧ (H = diffHyp i j 0 ∨ H = diffHyp i j 1) :=
  minEventualQuasiPeriod_eq_one_iff_eventuallyIsQuasiPolynomialOfPeriod_one.trans
    (periodCollapse_shiTypeC_erase_iff hH)

/-! ### 3. Parallel double-deletion period collapse (Corollary 1.9(1)) -/

private lemma eventuallyIsQuasiPolynomialOfPeriod_shiTypeC_sdiff_pair_iff_res
    {m : ℕ} [DecidableEq (IntegralHyperplane m)] {H H' : IntegralHyperplane m}
    (hH : H ∈ shiTypeC m) (hH' : H' ∈ shiTypeC m) (hpar : H.IsParallel H') :
    EventuallyIsQuasiPolynomialOfPeriod ℤ 1
        (fun q ↦ (charQuasiPoly ((shiTypeC m) \ {H, H'}) q : ℤ)) ↔
      EventuallyIsQuasiPolynomialOfPeriod ℤ 1
        (fun q ↦ (resCharQuasiPoly (shiTypeC m) H q : ℤ) +
          (resCharQuasiPoly (shiTypeC m) H' q : ℤ)) := by
  have hc := eventuallyIsQuasiPolynomialOfPeriod_one_shiTypeC m
  have hdel : ∀ q : ℕ, 2 ≤ q →
      (charQuasiPoly ((shiTypeC m) \ {H, H'}) q : ℤ) =
        (charQuasiPoly (shiTypeC m) q : ℤ) +
          ((resCharQuasiPoly (shiTypeC m) H q : ℤ) +
            (resCharQuasiPoly (shiTypeC m) H' q : ℤ)) := by
    intro q hq
    have hq0 : 0 < q := by omega
    have hdisj := disjoint_modHyperplaneSet_of_isParallel_shiTypeC hH hH' hpar hq
    have hnat := charQuasiPoly_sdiff_pair_eq_add hH hH' hpar.ne hdisj
      (fun G hG hne ↦ not_ratHyperplane_subset_of_mem_shiTypeC hH hG hne)
      (fun G hG hne ↦ not_ratHyperplane_subset_of_mem_shiTypeC hH' hG hne) hq0
    have hz : (charQuasiPoly ((shiTypeC m) \ {H, H'}) q : ℤ) =
        (charQuasiPoly (shiTypeC m) q : ℤ) + (resCharQuasiPoly (shiTypeC m) H q : ℤ) +
          (resCharQuasiPoly (shiTypeC m) H' q : ℤ) := by exact_mod_cast hnat
    linarith
  constructor
  · intro hd
    refine (hd.sub hc).congr_eventually (M := 2) fun q hq ↦ ?_
    rw [hdel q hq]; ring
  · intro hr
    exact (hc.add hr).congr_eventually (M := 2) fun q hq ↦ (hdel q hq).symm

private lemma res_add_eq_of_pair_eq {m : ℕ} [DecidableEq (IntegralHyperplane m)]
    {H H' X Y : IntegralHyperplane m} (hne : H ≠ H')
    (hpair : ({H, H'} : Finset (IntegralHyperplane m)) = {X, Y}) (q : ℕ) :
    (resCharQuasiPoly (shiTypeC m) H q : ℤ) + (resCharQuasiPoly (shiTypeC m) H' q : ℤ) =
      (resCharQuasiPoly (shiTypeC m) X q : ℤ) + (resCharQuasiPoly (shiTypeC m) Y q : ℤ) := by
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

private lemma period_one_res_add_doubleCoordHyp_iff {m : ℕ} (i : Fin m) :
    EventuallyIsQuasiPolynomialOfPeriod ℤ 1
        (fun q ↦ (resCharQuasiPoly (shiTypeC m) (doubleCoordHyp i 0) q : ℤ) +
          (resCharQuasiPoly (shiTypeC m) (doubleCoordHyp i 1) q : ℤ)) ↔
      2 * i.1 + 1 = m := by
  constructor
  · intro hf
    let P_odd : ℤ[X] :=
      shiftPoly m ^ (m - (i.1 + 1)) * (shiftPoly m + 1) ^ i.1 +
        shiftPoly m ^ i.1 * (shiftPoly m + 1) ^ (m - (i.1 + 1))
    let P_even : ℤ[X] := 2 * shiftPoly m ^ (m - (i.1 + 1)) * (shiftPoly m + 1) ^ i.1
    have hev := eval_at_eq_of_eventually_one hf (N := 2 * m + 1)
      (P_odd := P_odd) (P_even := P_even)
      (fun q hq ho ↦ by
        rw [resCharQuasiPoly_shiTypeC_doubleCoordHyp_zero i hq,
          resCharQuasiPoly_shiTypeC_doubleCoordHyp_one i hq]
        simp only [ho, ↓reduceIte, P_odd, eval_add, eval_mul, eval_pow, eval_one,
          eval_shiftPoly_natCast (m := m) (q := q) (by omega)]
        push_cast; rfl)
      (fun q hq he ↦ by
        rw [resCharQuasiPoly_shiTypeC_doubleCoordHyp_zero i hq,
          resCharQuasiPoly_shiTypeC_doubleCoordHyp_one i hq]
        simp only [Nat.not_odd_iff_even.mpr he, ↓reduceIte, P_even, eval_add, eval_mul,
          eval_ofNat, eval_pow, eval_one, eval_shiftPoly_natCast (m := m) (q := q) (by omega)]
        push_cast; ring)
      (2 * m + 1 : ℤ)
    simp only [P_odd, P_even, eval_add, eval_mul, eval_ofNat, eval_pow, eval_one,
      eval_shiftPoly_at, one_pow, one_mul, mul_one] at hev
    norm_num only at hev
    have hpowZ : ((2 ^ (m - (i.1 + 1)) : ℕ) : ℤ) = ((2 ^ i.1 : ℕ) : ℤ) := by
      push_cast; linarith
    have hpowN : 2 ^ (m - (i.1 + 1)) = 2 ^ i.1 := Int.ofNat.inj hpowZ
    have hexp := Nat.pow_right_injective (by norm_num : 2 ≤ 2) hpowN
    have hi : i.1 < m := i.2
    omega
  · intro hm
    have hsub : m - (i.1 + 1) = i.1 := by omega
    rw [eventuallyIsQuasiPolynomialOfPeriod_one_iff]
    refine ⟨2 * m + 1, 2 * shiftPoly m ^ i.1 * (shiftPoly m + 1) ^ i.1, fun q hq ↦ ?_⟩
    rw [resCharQuasiPoly_shiTypeC_doubleCoordHyp_zero i hq,
      resCharQuasiPoly_shiTypeC_doubleCoordHyp_one i hq, hsub]
    simp only [eval_add, eval_mul, eval_ofNat, eval_pow, eval_one,
      eval_shiftPoly_natCast (m := m) (q := q) (by omega)]
    split_ifs <;> · push_cast; ring

private lemma period_one_res_add_diffHyp {m : ℕ} {i j : Fin m} (hij : i < j) :
    EventuallyIsQuasiPolynomialOfPeriod ℤ 1
      (fun q ↦ (resCharQuasiPoly (shiTypeC m) (diffHyp i j 0) q : ℤ) +
        (resCharQuasiPoly (shiTypeC m) (diffHyp i j 1) q : ℤ)) :=
  (period_one_res_diffHyp_zero hij).add (period_one_res_diffHyp_one hij)

private lemma period_one_res_add_sumHyp_iff {m : ℕ} {i j : Fin m} (hij : i < j) :
    EventuallyIsQuasiPolynomialOfPeriod ℤ 1
        (fun q ↦ (resCharQuasiPoly (shiTypeC m) (sumHyp i j 0) q : ℤ) +
          (resCharQuasiPoly (shiTypeC m) (sumHyp i j 1) q : ℤ)) ↔
      i.1 + j.1 + 1 = m := by
  constructor
  · intro hf
    let P_odd : ℤ[X] := sumHypZeroOddPoly m i j + sumHypOneOddPoly m i j
    let P_even : ℤ[X] := sumHypZeroEvenPoly m i j + sumHypOneEvenPoly m i j
    have hev := eval_at_eq_of_eventually_one hf (N := 2 * m + 1)
      (P_odd := P_odd) (P_even := P_even)
      (fun _ hq ho ↦ by
        rw [res_sumHyp_zero_eq_odd hij hq ho, res_sumHyp_one_eq_odd hij hq ho, ← eval_add])
      (fun _ hq he ↦ by
        rw [res_sumHyp_zero_eq_even hij hq he, res_sumHyp_one_eq_even hij hq he, ← eval_add])
      (2 * m + 1 : ℤ)
    simp only [P_odd, P_even, sumHypZeroOddPoly, sumHypZeroEvenPoly, sumHypOneOddPoly,
      sumHypOneEvenPoly, eval_add, eval_mul, eval_pow, eval_one, eval_ofNat,
      eval_shiftPoly_at, one_pow, one_mul] at hev
    norm_num only at hev
    set d := j.1 - i.1 - 1
    have hsub : j.1 - i.1 = d + 1 := by have : i.1 < j.1 := hij; omega
    rw [hsub, pow_succ, pow_succ] at hev
    have hfac : (2 : ℤ) ^ d * (2 * 3 ^ i.1 + 2 * 3 ^ (m - (j.1 + 1))) =
        (2 : ℤ) ^ d * (3 * 3 ^ i.1 + 3 ^ (m - (j.1 + 1))) := by
      linarith
    have hcancel := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ d ≠ 0) hfac
    have hpowZ : ((3 ^ (m - (j.1 + 1)) : ℕ) : ℤ) = ((3 ^ i.1 : ℕ) : ℤ) := by
      push_cast; linarith
    have hpowN : 3 ^ (m - (j.1 + 1)) = 3 ^ i.1 := Int.ofNat.inj hpowZ
    have hexp := Nat.pow_right_injective (by norm_num : 2 ≤ 3) hpowN
    have hj : j.1 < m := j.2
    omega
  · intro hm
    have hsubm : m - (j.1 + 1) = i.1 := by omega
    set d := j.1 - i.1 - 1
    have hsubj : j.1 - i.1 = d + 1 := by have : i.1 < j.1 := hij; omega
    let P : ℤ[X] :=
      2 * shiftPoly m ^ i.1 * (shiftPoly m + 1) ^ (j.1 - i.1) * (shiftPoly m + 2) ^ i.1
    have hsumO : sumHypZeroOddPoly m i j + sumHypOneOddPoly m i j = P := by
      simp only [sumHypZeroOddPoly, sumHypOneOddPoly, P, hsubm]; ring
    have hsumE : sumHypZeroEvenPoly m i j + sumHypOneEvenPoly m i j = P := by
      have hsub1 : j.1 - i.1 - 1 = d := rfl
      dsimp only [sumHypZeroEvenPoly, sumHypOneEvenPoly, P]
      rw [hsubm, hsub1, hsubj, pow_succ]
      ring
    rw [eventuallyIsQuasiPolynomialOfPeriod_one_iff]
    refine ⟨2 * m + 1, P, fun q hq ↦ ?_⟩
    by_cases ho : Odd q
    · rw [res_sumHyp_zero_eq_odd hij hq ho, res_sumHyp_one_eq_odd hij hq ho, ← eval_add, hsumO]
    · have he := Nat.not_odd_iff_even.mp ho
      rw [res_sumHyp_zero_eq_even hij hq he, res_sumHyp_one_eq_even hij hq he, ← eval_add, hsumE]

/-- For parallel hyperplanes `H, H' ∈ C_m`, the characteristic quasi-polynomial of the double
deletion `C_m \ {H, H'}` collapses to a polynomial (period `1`) if and only if `{H, H'}` is
`{2 x_i = 0, 2 x_i = 1}` with `2 i + 1 = m` (in 0-based indexing),
`{x_i - x_j = 0, x_i - x_j = 1}` for `i < j`, or `{x_i + x_j = 0, x_i + x_j = 1}` for `i < j`
with `i + j + 1 = m` (Corollary 1.9(1)). -/
theorem periodCollapse_shiTypeC_sdiff_pair_iff
    {m : ℕ} [DecidableEq (IntegralHyperplane m)] {H H' : IntegralHyperplane m}
    (hH : H ∈ shiTypeC m) (hH' : H' ∈ shiTypeC m) (hpar : H.IsParallel H') :
    EventuallyIsQuasiPolynomialOfPeriod ℤ 1
        (fun q ↦ (charQuasiPoly ((shiTypeC m) \ {H, H'}) q : ℤ)) ↔
      (∃ i : Fin m, ({H, H'} : Finset _) = {doubleCoordHyp i 0, doubleCoordHyp i 1} ∧
        2 * i.1 + 1 = m) ∨
      (∃ i j : Fin m, i < j ∧ ({H, H'} : Finset _) = {diffHyp i j 0, diffHyp i j 1}) ∨
      (∃ i j : Fin m, i < j ∧ ({H, H'} : Finset _) = {sumHyp i j 0, sumHyp i j 1} ∧
        i.1 + j.1 + 1 = m) := by
  rw [eventuallyIsQuasiPolynomialOfPeriod_shiTypeC_sdiff_pair_iff_res hH hH' hpar]
  constructor
  · intro hf
    rcases (isParallel_iff_of_mem_shiTypeC hH hH').mp hpar with
      ⟨i, hpair⟩ | ⟨i, j, hij, hpair | hpair⟩
    · have hf' : EventuallyIsQuasiPolynomialOfPeriod ℤ 1
          (fun q ↦ (resCharQuasiPoly (shiTypeC m) (doubleCoordHyp i 0) q : ℤ) +
            (resCharQuasiPoly (shiTypeC m) (doubleCoordHyp i 1) q : ℤ)) := by
        simpa only [funext (res_add_eq_of_pair_eq hpar.ne hpair)] using hf
      exact Or.inl ⟨i, hpair, (period_one_res_add_doubleCoordHyp_iff i).mp hf'⟩
    · exact Or.inr (Or.inl ⟨i, j, hij, hpair⟩)
    · have hf' : EventuallyIsQuasiPolynomialOfPeriod ℤ 1
          (fun q ↦ (resCharQuasiPoly (shiTypeC m) (sumHyp i j 0) q : ℤ) +
            (resCharQuasiPoly (shiTypeC m) (sumHyp i j 1) q : ℤ)) := by
        simpa only [funext (res_add_eq_of_pair_eq hpar.ne hpair)] using hf
      exact Or.inr (Or.inr ⟨i, j, hij, hpair, (period_one_res_add_sumHyp_iff hij).mp hf'⟩)
  · rintro (⟨i, hpair, hm⟩ | ⟨i, j, hij, hpair⟩ | ⟨i, j, hij, hpair, hm⟩)
    · simpa only [funext (res_add_eq_of_pair_eq hpar.ne hpair)] using
        (period_one_res_add_doubleCoordHyp_iff i).mpr hm
    · simpa only [funext (res_add_eq_of_pair_eq hpar.ne hpair)] using
        period_one_res_add_diffHyp hij
    · simpa only [funext (res_add_eq_of_pair_eq hpar.ne hpair)] using
        (period_one_res_add_sumHyp_iff hij).mpr hm

/-- Minimal eventual quasi-period version of Corollary 1.9(1): for parallel `H, H' ∈ C_m`, the
minimal eventual quasi-period of `|M((C_m \ {H, H'})_q)|` equals `1` if and only if `{H, H'}` is
one of the collapsing parallel pairs. -/
theorem minEventualQuasiPeriod_shiTypeC_sdiff_pair_eq_one_iff
    {m : ℕ} [DecidableEq (IntegralHyperplane m)] {H H' : IntegralHyperplane m}
    (hH : H ∈ shiTypeC m) (hH' : H' ∈ shiTypeC m) (hpar : H.IsParallel H') :
    minEventualQuasiPeriod ℤ (fun q ↦ (charQuasiPoly ((shiTypeC m) \ {H, H'}) q : ℤ)) = 1 ↔
      (∃ i : Fin m, ({H, H'} : Finset _) = {doubleCoordHyp i 0, doubleCoordHyp i 1} ∧
        2 * i.1 + 1 = m) ∨
      (∃ i j : Fin m, i < j ∧ ({H, H'} : Finset _) = {diffHyp i j 0, diffHyp i j 1}) ∨
      (∃ i j : Fin m, i < j ∧ ({H, H'} : Finset _) = {sumHyp i j 0, sumHyp i j 1} ∧
        i.1 + j.1 + 1 = m) :=
  minEventualQuasiPeriod_eq_one_iff_eventuallyIsQuasiPolynomialOfPeriod_one.trans
    (periodCollapse_shiTypeC_sdiff_pair_iff hH hH' hpar)

end Papers.arxiv_2509_02043
