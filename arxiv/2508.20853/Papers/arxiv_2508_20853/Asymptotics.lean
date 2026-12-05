module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Ingrid Vukusic, "Bounds for
   sets of remainders", arXiv:2508.20853 (v1), https://arxiv.org/abs/2508.20853v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2508_20853.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2508_20853.PrimeCountBound
import Papers.arxiv_2508_20853.PrimeSqTail

/-!
# Asymptotics for Remainder Counts (`arXiv:2508.20853`)

Complete formalization of Section 3 and the asymptotic main theorem of Omkar Baraskar and
Ingrid Vukusic, *Bounds for sets of remainders* (`arXiv:2508.20853v1`,
`main.tex`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Sieve sets and inclusion-exclusion interval counting**:
  - `Papers.arxiv_2508_20853.sieveResidueSet`,
    `Papers.arxiv_2508_20853.sieveResidueSet_def`,
    `Papers.arxiv_2508_20853.mem_sieveResidueSet_iff`: integers $D_p$ divisible by $p$ and not
    divisible by any prime $q < p$.
  - `Papers.arxiv_2508_20853.sieveResidueIcc`,
    `Papers.arxiv_2508_20853.sieveResidueIcc_def`,
    `Papers.arxiv_2508_20853.mem_sieveResidueIcc_iff`,
    `Papers.arxiv_2508_20853.sieveIccError`,
    `Papers.arxiv_2508_20853.card_sieveResidueIcc_eq_main_add_error`,
    `Papers.arxiv_2508_20853.abs_sieveIccError_le`: inclusion-exclusion count of
    $D_p \cap [a + 1, a + t]$ with error bound $|E(a, t, p)| \le 2^{\pi(p - 1)}$.
- **Prime decomposition of nonzero remainders**:
  - `Papers.arxiv_2508_20853.remainderPrimePart`,
    `Papers.arxiv_2508_20853.remainderPrimePart_def`,
    `Papers.arxiv_2508_20853.mem_remainderPrimePart_iff`,
    `Papers.arxiv_2508_20853.remainderSet_erase_zero_eq_biUnion`,
    `Papers.arxiv_2508_20853.pairwiseDisjoint_remainderPrimePart`,
    `Papers.arxiv_2508_20853.remainderCount_sub_one_eq_sum_card_remainderPrimePart`: partition
    $S(n) \setminus \{0\} = \bigsqcup_{p < n} R_p(n)$.
  - `Papers.arxiv_2508_20853.shiftedSieveSet`,
    `Papers.arxiv_2508_20853.shiftedSieveSet_def`,
    `Papers.arxiv_2508_20853.mem_shiftedSieveSet_iff`,
    `Papers.arxiv_2508_20853.shiftedSieveSet_eq_sieveResidueIcc`,
    `Papers.arxiv_2508_20853.card_shiftedSieveSet_eq_card_remainderPrimePart`,
    `Papers.arxiv_2508_20853.card_shiftedSieveSet_le_two_mul_div_sq`: shifted sieve sets
    $M_p(n)$ with $|M_p(n)| = |R_p(n)|$ and $|M_p(n)| \le 2 n / p^2$.
- **Threshold error decomposition and main asymptotic theorem**:
  - `Papers.arxiv_2508_20853.asympThreshold`,
    `Papers.arxiv_2508_20853.asympCutoff`,
    `Papers.arxiv_2508_20853.asympErrOne`,
    `Papers.arxiv_2508_20853.asympErrTwo`,
    `Papers.arxiv_2508_20853.asympErrThree`,
    `Papers.arxiv_2508_20853.remainderCount_eq_const_mul_add_errors`,
    `Papers.arxiv_2508_20853.abs_asympErrOne_le`,
    `Papers.arxiv_2508_20853.abs_asympErrTwo_le`,
    `Papers.arxiv_2508_20853.abs_asympErrThree_le`,
    `Papers.arxiv_2508_20853.two_pow_primeCounting_floor_log_le_sqrt`: threshold decomposition
    at $X(n) = \log n$ and explicit error bounds.
  - `Papers.arxiv_2508_20853.remainderCount_sub_const_mul_isBigO`,
    `Papers.arxiv_2508_20853.tendsto_remainderCount_div_atTop`:
    $s(n) = c \cdot n + O(n / (\log n \log \log n))$ and $\lim_{n \to \infty} s(n) / n = c$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2508.20853v1`):
- Section 2 (`\label{thm:asymp}`, lines 199–208): `remainderCount_sub_const_mul_isBigO`,
  `tendsto_remainderCount_div_atTop`.
- Section 3 (`\label{sec:asymp}`, lines 300–530):
  - `\label{eq:Dp}` (lines 305–310): `sieveResidueSet`, `sieveResidueIcc`.
  - `\label{lem:Dp}` (lines 315–356): `sieveIccError`,
    `card_sieveResidueIcc_eq_main_add_error`, `abs_sieveIccError_le`.
  - `\label{eq:S-R}` (lines 398–425): `remainderPrimePart`,
    `remainderSet_erase_zero_eq_biUnion`, `pairwiseDisjoint_remainderPrimePart`,
    `remainderCount_sub_one_eq_sum_card_remainderPrimePart`, `shiftedSieveSet`,
    `card_shiftedSieveSet_eq_card_remainderPrimePart`.
  - `\label{eq:sn_1}`, `\label{eq:E3}`
    (lines 430–525): `asympThreshold`, `asympCutoff`, `asympErrOne`, `asympErrTwo`,
    `asympErrThree`, `remainderCount_eq_const_mul_add_errors`, `abs_asympErrOne_le`,
    `abs_asympErrTwo_le`, `abs_asympErrThree_le`, `two_pow_primeCounting_floor_log_le_sqrt`,
    `remainderCount_sub_const_mul_isBigO`, `tendsto_remainderCount_div_atTop`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_20853

/-! ### Sieve sets `D_p` and inclusion-exclusion interval counting -/

/-- The set `D_p` of integers divisible by `p` and not divisible by any prime `q < p`. -/
def sieveResidueSet (p : ℕ) : Set ℤ :=
  {m : ℤ | (p : ℤ) ∣ m ∧ ∀ q ∈ Nat.primesBelow p, ¬ ((q : ℤ) ∣ m)}

/-- Definitional unfolding lemma for `sieveResidueSet`. -/
theorem sieveResidueSet_def (p : ℕ) :
    sieveResidueSet p = {m : ℤ | (p : ℤ) ∣ m ∧ ∀ q ∈ Nat.primesBelow p, ¬ ((q : ℤ) ∣ m)} := by
  rfl

/-- Membership characterization for `sieveResidueSet p`. -/
@[simp, grind =]
theorem mem_sieveResidueSet_iff {p : ℕ} {m : ℤ} :
    m ∈ sieveResidueSet p ↔ (p : ℤ) ∣ m ∧ ∀ q ∈ Nat.primesBelow p, ¬ ((q : ℤ) ∣ m) := by
  rfl

/-- The finite intersection `D_p ∩ [a + 1, a + t]` of integers in `Finset.Icc (a + 1) (a + t)`
divisible by `p` and coprime to every prime `q < p`. -/
def sieveResidueIcc (a t p : ℕ) : Finset ℤ :=
  (Finset.Icc ((a : ℤ) + 1) ((a : ℤ) + (t : ℤ))).filter
    (fun m ↦ (p : ℤ) ∣ m ∧ ∀ q ∈ Nat.primesBelow p, ¬ ((q : ℤ) ∣ m))

/-- Definitional unfolding lemma for `sieveResidueIcc`. -/
theorem sieveResidueIcc_def (a t p : ℕ) :
    sieveResidueIcc a t p =
      (Finset.Icc ((a : ℤ) + 1) ((a : ℤ) + (t : ℤ))).filter
        (fun m ↦ (p : ℤ) ∣ m ∧ ∀ q ∈ Nat.primesBelow p, ¬ ((q : ℤ) ∣ m)) := by
  rfl

/-- Membership characterization for `sieveResidueIcc a t p`. -/
@[simp, grind =]
theorem mem_sieveResidueIcc_iff {a t p : ℕ} {m : ℤ} :
    m ∈ sieveResidueIcc a t p ↔
      m ∈ Finset.Icc ((a : ℤ) + 1) ((a : ℤ) + (t : ℤ)) ∧ m ∈ sieveResidueSet p := by
  simp [sieveResidueIcc, sieveResidueSet]

private lemma prod_primesBelow_subset_pos {p : ℕ} {S : Finset ℕ} (hS : S ⊆ Nat.primesBelow p) :
    0 < ∏ q ∈ S, q :=
  Finset.prod_pos fun _ hq ↦ (Nat.prime_of_mem_primesBelow (hS hq)).pos

private lemma coprime_prod_of_forall_coprime {a : ℕ} {S : Finset ℕ}
    (h : ∀ q ∈ S, Nat.Coprime a q) : Nat.Coprime a (∏ q ∈ S, q) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [Finset.prod_insert hx]
    exact (h x (Finset.mem_insert_self x S)).mul_right
      (ih fun q hq ↦ h q (Finset.mem_insert_of_mem hq))

private lemma coprime_and_dvd_prod_primesBelow_subset {p : ℕ} (hp : p.Prime) {S : Finset ℕ}
    (hS : S ⊆ Nat.primesBelow p) :
    Nat.Coprime p (∏ q ∈ S, q) ∧
      ∀ m : ℤ, (((∏ q ∈ S, q : ℕ) : ℤ) ∣ m ↔ ∀ q ∈ S, (q : ℤ) ∣ m) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert a S ha ih =>
    have ha_mem : a ∈ Nat.primesBelow p := hS (Finset.mem_insert_self a S)
    have hS' : S ⊆ Nat.primesBelow p := fun q hq ↦ hS (Finset.mem_insert_of_mem hq)
    obtain ⟨hcopS, hdvdS⟩ := ih hS'
    have ha_prime : a.Prime := Nat.prime_of_mem_primesBelow ha_mem
    have ha_lt : a < p := Nat.lt_of_mem_primesBelow ha_mem
    have hpa_cop : Nat.Coprime p a := (Nat.coprime_primes hp ha_prime).mpr (by omega)
    have haS_cop : Nat.Coprime a (∏ q ∈ S, q) := by
      refine coprime_prod_of_forall_coprime fun q hq ↦ ?_
      have hq_prime : q.Prime := Nat.prime_of_mem_primesBelow (hS' hq)
      have hne : a ≠ q := fun heq ↦ ha (heq ▸ hq)
      exact (Nat.coprime_primes ha_prime hq_prime).mpr hne
    rw [Finset.prod_insert ha]
    refine ⟨hpa_cop.mul_right hcopS, fun m ↦ ?_⟩
    rw [Nat.cast_mul, Finset.forall_mem_insert]
    have hcopZ : IsCoprime (a : ℤ) ((∏ q ∈ S, q : ℕ) : ℤ) := haS_cop.isCoprime
    constructor
    · intro h
      exact ⟨dvd_of_mul_right_dvd h, (hdvdS m).mp (dvd_of_mul_left_dvd h)⟩
    · rintro ⟨ha_dvd, hS_dvd⟩
      exact hcopZ.mul_dvd ha_dvd ((hdvdS m).mpr hS_dvd)

private lemma card_Icc_nat_filter_dvd (N d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 N).filter (d ∣ ·)).card = N / d := by
  have heq : (Finset.Icc 1 N).filter (d ∣ ·) = (Finset.Icc 1 (N / d)).image (d * ·) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hm1, hmN⟩, ⟨q, rfl⟩⟩
      refine ⟨q, ⟨?_, ?_⟩, rfl⟩
      · by_contra hq0
        have hqz : q = 0 := by omega
        subst hqz
        omega
      · exact (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact hmN)
    · rintro ⟨q, ⟨hq1, hqle⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos hd hq1, ?_⟩, ⟨q, rfl⟩⟩
      have h := (Nat.le_div_iff_mul_le hd).mp hqle
      linarith [mul_comm q d]
  rw [heq, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega : d ≠ 0)),
    Nat.card_Icc]
  exact Nat.add_sub_cancel (N / d) 1

private lemma card_Icc_int_filter_dvd (a t d : ℕ) (hd : 0 < d) :
    ((Finset.Icc ((a : ℤ) + 1) ((a : ℤ) + (t : ℤ))).filter (fun m ↦ (d : ℤ) ∣ m)).card =
      (a + t) / d - a / d := by
  have heq :
      (Finset.Icc ((a : ℤ) + 1) ((a : ℤ) + (t : ℤ))).filter (fun m ↦ (d : ℤ) ∣ m) =
        ((Finset.Icc (a + 1) (a + t)).filter (d ∣ ·)).image Nat.cast := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hm1, hm2⟩, hdvd⟩
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ m)
      exact ⟨k, ⟨⟨by omega, by omega⟩, Int.ofNat_dvd.mp hdvd⟩, rfl⟩
    · rintro ⟨k, ⟨⟨hk1, hk2⟩, hdvd⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, Int.ofNat_dvd.mpr hdvd⟩
  rw [heq, Finset.card_image_of_injective _ Nat.cast_injective]
  have hunion :
      (Finset.Icc 1 a).filter (d ∣ ·) ∪ (Finset.Icc (a + 1) (a + t)).filter (d ∣ ·) =
        (Finset.Icc 1 (a + t)).filter (d ∣ ·) := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    omega
  have hdisj :
      Disjoint ((Finset.Icc 1 a).filter (d ∣ ·)) ((Finset.Icc (a + 1) (a + t)).filter (d ∣ ·)) :=
    Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk1 hk2
      omega
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, card_Icc_nat_filter_dvd a d hd,
    card_Icc_nat_filter_dvd (a + t) d hd] at hcard
  omega

private lemma card_sieveResidueIcc_eq_sum (a t : ℕ) {p : ℕ} (hp : p.Prime) :
    ((sieveResidueIcc a t p).card : ℝ) =
      ∑ S ∈ (Nat.primesBelow p).powerset,
        (-1 : ℝ) ^ S.card *
          ((((a + t) / (p * ∏ q ∈ S, q) - a / (p * ∏ q ∈ S, q) : ℕ)) : ℝ) := by
  classical
  let I : Finset ℤ :=
    (Finset.Icc ((a : ℤ) + 1) ((a : ℤ) + (t : ℤ))).filter (fun m ↦ (p : ℤ) ∣ m)
  have hcard_int :
      ((sieveResidueIcc a t p).card : ℤ) =
        ∑ m ∈ I, ∏ q ∈ Nat.primesBelow p, (if (q : ℤ) ∣ m then (0 : ℤ) else 1) := by
    have hfilter :
        sieveResidueIcc a t p = I.filter (fun m ↦ ∀ q ∈ Nat.primesBelow p, ¬ ((q : ℤ) ∣ m)) := by
      ext m
      simp only [sieveResidueIcc, I, Finset.mem_filter]
      tauto
    rw [hfilter, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hall : ∀ q ∈ Nat.primesBelow p, ¬ ((q : ℤ) ∣ m)
    · have hprod : ∏ q ∈ Nat.primesBelow p, (if (q : ℤ) ∣ m then (0 : ℤ) else 1) = 1 :=
        Finset.prod_eq_one fun q hq ↦ ite_eq_right_iff.mpr fun hd ↦ absurd hd (hall q hq)
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hall hnot, hprod, Nat.cast_one]
    · push Not at hall
      obtain ⟨q₀, hq₀, hdvd₀⟩ := hall
      have hprod : ∏ q ∈ Nat.primesBelow p, (if (q : ℤ) ∣ m then (0 : ℤ) else 1) = 0 :=
        Finset.prod_eq_zero hq₀ (ite_eq_left_iff.mpr fun hnd ↦ absurd hdvd₀ hnd)
      have hnot : ¬ ∀ q ∈ Nat.primesBelow p, ¬ ((q : ℤ) ∣ m) := fun h ↦ h q₀ hq₀ hdvd₀
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, hprod, Nat.cast_zero]
  have hprod_expand :
      ∀ m : ℤ,
        ∏ q ∈ Nat.primesBelow p, (if (q : ℤ) ∣ m then (0 : ℤ) else 1) =
          ∑ S ∈ (Nat.primesBelow p).powerset,
            (-1 : ℤ) ^ S.card * (if ∀ q ∈ S, (q : ℤ) ∣ m then (1 : ℤ) else 0) := by
    intro m
    have hcongr :
        ∏ q ∈ Nat.primesBelow p, (if (q : ℤ) ∣ m then (0 : ℤ) else 1) =
          ∏ q ∈ Nat.primesBelow p, (1 + if (q : ℤ) ∣ m then (-1 : ℤ) else 0) := by
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      split_ifs <;> ring
    rw [hcongr, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hall : ∀ q ∈ S, (q : ℤ) ∣ m
    · have hp1 : ∏ q ∈ S, (if (q : ℤ) ∣ m then (-1 : ℤ) else 0) = (-1 : ℤ) ^ S.card := by
        calc ∏ q ∈ S, (if (q : ℤ) ∣ m then (-1 : ℤ) else 0)
            = ∏ _q ∈ S, (-1 : ℤ) :=
              Finset.prod_congr rfl fun q hq ↦ ite_eq_left_iff.mpr fun hnd ↦ absurd (hall q hq) hnd
          _ = (-1 : ℤ) ^ S.card := Finset.prod_const (-1 : ℤ)
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hall hnot, hp1, mul_one]
    · push Not at hall
      obtain ⟨q₀, hq₀, hndvd₀⟩ := hall
      have hp0 : ∏ q ∈ S, (if (q : ℤ) ∣ m then (-1 : ℤ) else 0) = 0 :=
        Finset.prod_eq_zero hq₀ (ite_eq_right_iff.mpr fun hd ↦ absurd hd hndvd₀)
      have hnot : ¬ ∀ q ∈ S, (q : ℤ) ∣ m := fun h ↦ hndvd₀ (h q₀ hq₀)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, hp0, mul_zero]
  simp_rw [hprod_expand] at hcard_int
  rw [Finset.sum_comm] at hcard_int
  have hcard_real : ((sieveResidueIcc a t p).card : ℝ) = (((sieveResidueIcc a t p).card : ℤ) : ℝ) :=
    by norm_cast
  rw [hcard_real, hcard_int, Int.cast_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hS_sub : S ⊆ Nat.primesBelow p := Finset.mem_powerset.mp hS
  obtain ⟨hcop, hdvd_prod⟩ := coprime_and_dvd_prod_primesBelow_subset hp hS_sub
  have hd_pos : 0 < p * ∏ q ∈ S, q := Nat.mul_pos hp.pos (prod_primesBelow_subset_pos hS_sub)
  have hinner :
      ∑ m ∈ I, (-1 : ℤ) ^ S.card * (if ∀ q ∈ S, (q : ℤ) ∣ m then (1 : ℤ) else 0) =
        (-1 : ℤ) ^ S.card * (((a + t) / (p * ∏ q ∈ S, q) - a / (p * ∏ q ∈ S, q) : ℕ) : ℤ) := by
    rw [← Finset.mul_sum, ← Finset.sum_filter]
    have hfilter_eq :
        I.filter (fun m ↦ ∀ q ∈ S, (q : ℤ) ∣ m) =
          (Finset.Icc ((a : ℤ) + 1) ((a : ℤ) + (t : ℤ))).filter
            (fun m ↦ ((p * ∏ q ∈ S, q : ℕ) : ℤ) ∣ m) := by
      ext m
      simp only [I, Finset.mem_filter, Nat.cast_mul]
      have hcopZ : IsCoprime (p : ℤ) ((∏ q ∈ S, q : ℕ) : ℤ) := hcop.isCoprime
      constructor
      · rintro ⟨⟨hm_icc, hp_dvd⟩, hS_dvd⟩
        exact ⟨hm_icc, hcopZ.mul_dvd hp_dvd ((hdvd_prod m).mpr hS_dvd)⟩
      · rintro ⟨hm_icc, hmul_dvd⟩
        exact ⟨⟨hm_icc, dvd_of_mul_right_dvd hmul_dvd⟩,
          (hdvd_prod m).mp (dvd_of_mul_left_dvd hmul_dvd)⟩
    rw [hfilter_eq, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_Icc_int_filter_dvd a t (p * ∏ q ∈ S, q) hd_pos]
  rw [hinner]
  push_cast
  ring

private lemma prod_one_div_natCast (S : Finset ℕ) :
    (∏ q ∈ S, (1 / (q : ℝ))) = 1 / ((∏ q ∈ S, q : ℕ) : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Nat.cast_mul, one_div_mul_one_div]

private lemma mainTerm_eq_sum (t : ℕ) {p : ℕ} (hp : p.Prime) :
    (t : ℝ) * (1 / (p : ℝ)) * eulerSieveFactor p =
      ∑ S ∈ (Nat.primesBelow p).powerset,
        (-1 : ℝ) ^ S.card * ((t : ℝ) / ((p * ∏ q ∈ S, q : ℕ) : ℝ)) := by
  rw [eulerSieveFactor_def]
  have hprod :
      ∏ q ∈ Nat.primesBelow p, (1 - 1 / (q : ℝ)) =
        ∑ S ∈ (Nat.primesBelow p).powerset,
          (-1 : ℝ) ^ S.card * (1 / ((∏ q ∈ S, q : ℕ) : ℝ)) := by
    have hcongr :
        ∏ q ∈ Nat.primesBelow p, (1 - 1 / (q : ℝ)) =
          ∏ q ∈ Nat.primesBelow p, (1 + -(1 / (q : ℝ))) := by
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      ring
    rw [hcongr, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hprod_neg :
        ∏ q ∈ S, -(1 / (q : ℝ)) = (-1 : ℝ) ^ S.card * ∏ q ∈ S, (1 / (q : ℝ)) := by
      have h1 : ∀ q ∈ S, -(1 / (q : ℝ)) = (-1 : ℝ) * (1 / (q : ℝ)) := fun q _ ↦ by ring
      rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const]
    rw [hprod_neg, prod_one_div_natCast]
  rw [hprod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  push_cast
  field_simp [hp_ne]

private lemma floor_diff_sub_real_diff_abs_le_one (a t d : ℕ) (hd : 0 < d) :
    |((((a + t) / d - a / d : ℕ)) : ℝ) - (t : ℝ) / (d : ℝ)| ≤ 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hle_div : a / d ≤ (a + t) / d := Nat.div_le_div_right (Nat.le_add_right a t)
  have hcast :
      ((((a + t) / d - a / d : ℕ)) : ℝ) = (((a + t) / d : ℕ) : ℝ) - ((a / d : ℕ) : ℝ) :=
    Nat.cast_sub hle_div
  have h1_lo : ((a + t : ℕ) : ℝ) - (d : ℝ) < (((a + t) / d : ℕ) : ℝ) * (d : ℝ) := by
    have hlt : a + t < d * ((a + t) / d + 1) := Nat.lt_mul_div_succ (a + t) hd
    have hlt_r : ((a + t : ℕ) : ℝ) < (d : ℝ) * ((((a + t) / d : ℕ) : ℝ) + 1) := by
      exact_mod_cast hlt
    linarith
  have h1_hi : (((a + t) / d : ℕ) : ℝ) * (d : ℝ) ≤ ((a + t : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (a + t) d
  have h2_lo : (a : ℝ) - (d : ℝ) < ((a / d : ℕ) : ℝ) * (d : ℝ) := by
    have hlt : a < d * (a / d + 1) := Nat.lt_mul_div_succ a hd
    have hlt_r : (a : ℝ) < (d : ℝ) * (((a / d : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
    linarith
  have h2_hi : ((a / d : ℕ) : ℝ) * (d : ℝ) ≤ (a : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self a d
  push_cast at h1_lo h1_hi
  have hdiv_cancel : (t : ℝ) / (d : ℝ) * (d : ℝ) = (t : ℝ) := div_mul_cancel₀ _ hd_pos.ne'
  rw [hcast, abs_le]
  constructor
  · have hmul :
        (-1 : ℝ) * (d : ℝ) ≤
          ((((a + t) / d : ℕ) : ℝ) - ((a / d : ℕ) : ℝ) - (t : ℝ) / (d : ℝ)) * (d : ℝ) := by
      nlinarith
    exact le_of_mul_le_mul_right hmul hd_pos
  · have hmul :
        ((((a + t) / d : ℕ) : ℝ) - ((a / d : ℕ) : ℝ) - (t : ℝ) / (d : ℝ)) * (d : ℝ) ≤
          (1 : ℝ) * (d : ℝ) := by
      nlinarith
    exact le_of_mul_le_mul_right hmul hd_pos

/-- The inclusion-exclusion error term `E(a, t, p)` in counting `D_p ∩ [a + 1, a + t]`. -/
noncomputable def sieveIccError (a t p : ℕ) : ℝ :=
  ((sieveResidueIcc a t p).card : ℝ) - (t : ℝ) * (1 / (p : ℝ)) * eulerSieveFactor p

/-- Exact decomposition of `|D_p ∩ [a + 1, a + t]|` into its main Euler-sieve term plus
`sieveIccError a t p`. -/
theorem card_sieveResidueIcc_eq_main_add_error (a t p : ℕ) :
    ((sieveResidueIcc a t p).card : ℝ) =
      (t : ℝ) * (1 / (p : ℝ)) * eulerSieveFactor p + sieveIccError a t p := by
  dsimp only [sieveIccError]
  ring

/-- For every prime `p` and integers `a, t`, the sieve interval error satisfies
`|sieveIccError a t p| ≤ 2 ^ Nat.primeCounting (p - 1)`. -/
theorem abs_sieveIccError_le (a t : ℕ) {p : ℕ} (hp : p.Prime) :
    |sieveIccError a t p| ≤ (2 : ℝ) ^ Nat.primeCounting (p - 1) := by
  rw [sieveIccError, card_sieveResidueIcc_eq_sum a t hp, mainTerm_eq_sum t hp,
    ← Finset.sum_sub_distrib]
  calc |∑ S ∈ (Nat.primesBelow p).powerset,
          ((-1 : ℝ) ^ S.card *
              ((((a + t) / (p * ∏ q ∈ S, q) - a / (p * ∏ q ∈ S, q) : ℕ)) : ℝ) -
            (-1 : ℝ) ^ S.card * ((t : ℝ) / ((p * ∏ q ∈ S, q : ℕ) : ℝ)))|
      ≤ ∑ S ∈ (Nat.primesBelow p).powerset,
          |(-1 : ℝ) ^ S.card *
              ((((a + t) / (p * ∏ q ∈ S, q) - a / (p * ∏ q ∈ S, q) : ℕ)) : ℝ) -
            (-1 : ℝ) ^ S.card * ((t : ℝ) / ((p * ∏ q ∈ S, q : ℕ) : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ (Nat.primesBelow p).powerset, (1 : ℝ) := by
        refine Finset.sum_le_sum fun S hS ↦ ?_
        have hS_sub : S ⊆ Nat.primesBelow p := Finset.mem_powerset.mp hS
        have hd_pos : 0 < p * ∏ q ∈ S, q :=
          Nat.mul_pos hp.pos (prod_primesBelow_subset_pos hS_sub)
        have hfac :
            (-1 : ℝ) ^ S.card *
                ((((a + t) / (p * ∏ q ∈ S, q) - a / (p * ∏ q ∈ S, q) : ℕ)) : ℝ) -
              (-1 : ℝ) ^ S.card * ((t : ℝ) / ((p * ∏ q ∈ S, q : ℕ) : ℝ)) =
            (-1 : ℝ) ^ S.card *
              (((((a + t) / (p * ∏ q ∈ S, q) - a / (p * ∏ q ∈ S, q) : ℕ)) : ℝ) -
                (t : ℝ) / ((p * ∏ q ∈ S, q : ℕ) : ℝ)) := by ring
        rw [hfac, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact floor_diff_sub_real_diff_abs_le_one a t (p * ∏ q ∈ S, q) hd_pos
    _ = (2 : ℝ) ^ Nat.primeCounting (p - 1) := by
        rw [Finset.sum_const, Finset.card_powerset, Nat.primesBelow_card_eq_primeCounting',
          ← Nat.primeCounting_sub_one, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]

/-! ### Prime decomposition `R_p(n)` and shifted sieve sets `M_p(n)` -/

/-- The subset `R_p(n)` of nonzero remainders `r ∈ S(n) \ {0}` for which `p` is the least
prime factor of `n - r`. -/
def remainderPrimePart (n p : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ((n - p) / (p + 1))).filter
    (fun r ↦ p ∣ n - r ∧ ∀ q ∈ Nat.primesBelow p, ¬ (q ∣ n - r))

/-- Definitional unfolding lemma for `remainderPrimePart`. -/
theorem remainderPrimePart_def (n p : ℕ) :
    remainderPrimePart n p =
      (Finset.Icc 1 ((n - p) / (p + 1))).filter
        (fun r ↦ p ∣ n - r ∧ ∀ q ∈ Nat.primesBelow p, ¬ (q ∣ n - r)) := by
  rfl

/-- Membership characterization for `remainderPrimePart n p`. -/
@[simp, grind =]
theorem mem_remainderPrimePart_iff {n p r : ℕ} :
    r ∈ remainderPrimePart n p ↔
      1 ≤ r ∧ r ≤ (n - p) / (p + 1) ∧ p ∣ n - r ∧ ∀ q ∈ Nat.primesBelow p, ¬ (q ∣ n - r) := by
  simp [remainderPrimePart, and_assoc]

/-- The nonzero remainder set `S(n) \ {0}` decomposes as the union of `R_p(n)` over primes
`p < n`. -/
theorem remainderSet_erase_zero_eq_biUnion (n : ℕ) :
    (remainderSet n).erase 0 = (Nat.primesBelow n).biUnion (remainderPrimePart n) := by
  ext r
  simp only [Finset.mem_erase, Finset.mem_biUnion, Nat.mem_primesBelow, mem_remainderPrimePart_iff]
  constructor
  · rintro ⟨hr0, hrS⟩
    have hr_half : r < n / 2 := lt_half_of_mem_remainderSet hrS
    obtain ⟨k, hkmem, hkr⟩ := (mem_remainderSet_iff_exists_properDivisor hr_half).mp hrS
    obtain ⟨⟨q, hq⟩, hlt⟩ := Nat.mem_properDivisors.mp hkmem
    have hq2 : 2 ≤ q := by
      rcases q with _ | _ | q
      · simp at hq; omega
      · simp at hq; omega
      · omega
    have hnr_ge : 2 ≤ n - r := by omega
    let p := (n - r).minFac
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd : p ∣ n - r := Nat.minFac_dvd (n - r)
    have hq_min_prime : q.minFac.Prime := Nat.minFac_prime (by omega)
    have hq_min_dvd_nr : q.minFac ∣ n - r := dvd_trans (Nat.minFac_dvd q) ⟨k, by linarith⟩
    have hp_le_qmin : p ≤ q.minFac := Nat.minFac_le_of_dvd hq_min_prime.two_le hq_min_dvd_nr
    have hp_le_q : p ≤ q := hp_le_qmin.trans (Nat.minFac_le (by omega))
    have hp_mul : p * (r + 1) ≤ n - r := by
      calc p * (r + 1) ≤ q * k := Nat.mul_le_mul hp_le_q hkr
        _ = n - r := by linarith
    have hp_lt_n : p < n := by
      have h2p : p * 2 ≤ p * (r + 1) := Nat.mul_le_mul_left p (by omega)
      omega
    have hmul_p1 : r * (p + 1) ≤ n - p := by
      have h1 : p * r + p ≤ n - r := by linarith
      have h2 : r * (p + 1) = p * r + r := by ring
      omega
    have hr_le : r ≤ (n - p) / (p + 1) :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos p)).mpr hmul_p1
    refine ⟨p, ⟨hp_lt_n, hp_prime⟩, by omega, hr_le, hp_dvd, fun q' hq' hdvd' ↦ ?_⟩
    have hp_le' : p ≤ q' := Nat.minFac_le_of_dvd hq'.2.two_le hdvd'
    have hq'_lt : q' < p := hq'.1
    omega
  · rintro ⟨p, ⟨hp_lt_n, hp_prime⟩, hr1, hr_le, ⟨k, hk⟩, _⟩
    have hmul : r * (p + 1) ≤ n - p := (Nat.le_div_iff_mul_le (Nat.succ_pos p)).mp hr_le
    have hpk : p * (r + 1) ≤ p * k := by
      have h1 : p * (r + 1) + r = r * (p + 1) + p := by ring
      omega
    have hkr : r + 1 ≤ k := Nat.le_of_mul_le_mul_left hpk hp_prime.pos
    have hp2 : 2 ≤ p := hp_prime.two_le
    have hnr_ge : 2 * (r + 1) ≤ n - r := by nlinarith
    have hr_half : r < n / 2 := by omega
    have hk_lt : k < n - r := by nlinarith
    refine ⟨by omega, (mem_remainderSet_iff_exists_properDivisor hr_half).mpr ?_⟩
    exact ⟨k, Nat.mem_properDivisors.mpr ⟨⟨p, by linarith⟩, hk_lt⟩, hkr⟩

/-- The parts `R_p(n)` for distinct primes `p < n` are pairwise disjoint. -/
theorem pairwiseDisjoint_remainderPrimePart (n : ℕ) :
    ((Nat.primesBelow n : Set ℕ)).PairwiseDisjoint (remainderPrimePart n) := by
  intro p₁ hp₁ p₂ hp₂ hne
  refine Finset.disjoint_left.mpr fun r hr1 hr2 ↦ ?_
  obtain ⟨_, _, hdvd1, hno1⟩ := mem_remainderPrimePart_iff.mp hr1
  obtain ⟨_, _, hdvd2, hno2⟩ := mem_remainderPrimePart_iff.mp hr2
  rcases lt_trichotomy p₁ p₂ with hlt | rfl | hgt
  · exact hno2 p₁ (Nat.mem_primesBelow.mpr ⟨hlt, Nat.prime_of_mem_primesBelow hp₁⟩) hdvd1
  · exact hne rfl
  · exact hno1 p₂ (Nat.mem_primesBelow.mpr ⟨hgt, Nat.prime_of_mem_primesBelow hp₂⟩) hdvd2

/-- For every `n ≥ 2`, `s(n) - 1 = ∑_{p < n} |R_p(n)|`. -/
theorem remainderCount_sub_one_eq_sum_card_remainderPrimePart {n : ℕ} (hn : 2 ≤ n) :
    remainderCount n - 1 = ∑ p ∈ Nat.primesBelow n, (remainderPrimePart n p).card := by
  rw [← card_remainderSet_erase_zero hn, remainderSet_erase_zero_eq_biUnion,
    Finset.card_biUnion (pairwiseDisjoint_remainderPrimePart n)]

/-- The shifted sieve set `M_p(n) = D_p ∩ [n - ⌊(n - p)/(p + 1)⌋, n - 1]`. -/
def shiftedSieveSet (n p : ℕ) : Finset ℤ :=
  (Finset.Icc ((n : ℤ) - ((n - p) / (p + 1) : ℕ)) ((n : ℤ) - 1)).filter
    (fun m ↦ (p : ℤ) ∣ m ∧ ∀ q ∈ Nat.primesBelow p, ¬ ((q : ℤ) ∣ m))

/-- Definitional unfolding lemma for `shiftedSieveSet`. -/
theorem shiftedSieveSet_def (n p : ℕ) :
    shiftedSieveSet n p =
      (Finset.Icc ((n : ℤ) - ((n - p) / (p + 1) : ℕ)) ((n : ℤ) - 1)).filter
        (fun m ↦ (p : ℤ) ∣ m ∧ ∀ q ∈ Nat.primesBelow p, ¬ ((q : ℤ) ∣ m)) := by
  rfl

/-- Membership characterization for `shiftedSieveSet n p`. -/
@[simp, grind =]
theorem mem_shiftedSieveSet_iff {n p : ℕ} {m : ℤ} :
    m ∈ shiftedSieveSet n p ↔
      m ∈ Finset.Icc ((n : ℤ) - ((n - p) / (p + 1) : ℕ)) ((n : ℤ) - 1) ∧
        m ∈ sieveResidueSet p := by
  simp [shiftedSieveSet, sieveResidueSet]

/-- For `0 < p < n`, `shiftedSieveSet n p` coincides with `sieveResidueIcc a t p` where
`t = (n - p) / (p + 1)` and `a = n - t - 1`. -/
theorem shiftedSieveSet_eq_sieveResidueIcc {n p : ℕ} (hp : 0 < p) (hpn : p < n) :
    shiftedSieveSet n p =
      sieveResidueIcc (n - (n - p) / (p + 1) - 1) ((n - p) / (p + 1)) p := by
  have hnp : n - p + p = n := Nat.sub_add_cancel hpn.le
  have ht_le0 : (n - p) / (p + 1) ≤ n - p := Nat.div_le_self (n - p) (p + 1)
  ext m
  simp only [mem_shiftedSieveSet_iff, mem_sieveResidueIcc_iff, Finset.mem_Icc]
  generalize (n - p) / (p + 1) = t at ht_le0 ⊢
  constructor
  · rintro ⟨⟨hm1, hm2⟩, hmD⟩
    exact ⟨⟨by omega, by omega⟩, hmD⟩
  · rintro ⟨⟨hm1, hm2⟩, hmD⟩
    exact ⟨⟨by omega, by omega⟩, hmD⟩

/-- For `p < n`, `|M_p(n)| = |R_p(n)|`. -/
theorem card_shiftedSieveSet_eq_card_remainderPrimePart {n p : ℕ} (hpn : p < n) :
    (shiftedSieveSet n p).card = (remainderPrimePart n p).card := by
  have ht_le : (n - p) / (p + 1) ≤ n - p := Nat.div_le_self (n - p) (p + 1)
  have hn_sub_p : ((n - p : ℕ) : ℤ) = (n : ℤ) - (p : ℤ) := Nat.cast_sub hpn.le
  have himage :
      shiftedSieveSet n p =
        (remainderPrimePart n p).image (fun r : ℕ ↦ (n : ℤ) - (r : ℤ)) := by
    ext m
    simp only [mem_shiftedSieveSet_iff, mem_sieveResidueSet_iff, Finset.mem_Icc, Finset.mem_image,
      mem_remainderPrimePart_iff]
    constructor
    · rintro ⟨⟨hm1, hm2⟩, hp_dvd, hno⟩
      obtain ⟨r, hr_eq⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ (n : ℤ) - m)
      have hr_le_n : r ≤ n := by omega
      have hcast_nr : ((n - r : ℕ) : ℤ) = (n : ℤ) - (r : ℤ) := Nat.cast_sub hr_le_n
      have hnr_eq_m : ((n - r : ℕ) : ℤ) = m := by linarith
      refine ⟨r, ⟨by omega, by omega, Int.ofNat_dvd.mp (hnr_eq_m.symm ▸ hp_dvd), fun q hq hdvd ↦
        hno q hq (hnr_eq_m ▸ Int.ofNat_dvd.mpr hdvd)⟩, by linarith⟩
    · rintro ⟨r, ⟨hr1, hr2, hp_dvd, hno⟩, rfl⟩
      have hcast_nr : ((n - r : ℕ) : ℤ) = (n : ℤ) - (r : ℤ) := Nat.cast_sub (by omega)
      refine ⟨⟨by omega, by omega⟩, hcast_nr ▸ Int.ofNat_dvd.mpr hp_dvd, fun q hq hdvd ↦
        hno q hq (Int.ofNat_dvd.mp (hcast_nr.symm ▸ hdvd))⟩
  rw [himage, Finset.card_image_of_injective]
  intro r₁ r₂ h
  have h1 : (r₁ : ℤ) = (r₂ : ℤ) := by linarith
  exact Int.ofNat.inj h1

/-- Trivial prime-square upper bound `|M_p(n)| ≤ 2 n / p^2` for primes `p < n`. -/
theorem card_shiftedSieveSet_le_two_mul_div_sq {n p : ℕ} (hp : p.Prime) (hpn : p < n) :
    ((shiftedSieveSet n p).card : ℝ) ≤ 2 * (n : ℝ) / ((p : ℝ) ^ 2) := by
  by_cases hempty : (shiftedSieveSet n p).card = 0
  · rw [hempty, Nat.cast_zero]
    positivity
  · obtain ⟨m₀, hm₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hempty)
    rw [shiftedSieveSet_eq_sieveResidueIcc hp.pos hpn] at hm₀ ⊢
    rw [mem_sieveResidueIcc_iff, mem_sieveResidueSet_iff, Finset.mem_Icc] at hm₀
    have hp2 : 2 ≤ p := hp.two_le
    have hnp : n - p + p = n := Nat.sub_add_cancel hpn.le
    have ht_le0 : (n - p) / (p + 1) ≤ n - p := Nat.div_le_self (n - p) (p + 1)
    have ht_mul0 : ((n - p) / (p + 1)) * (p + 1) ≤ n - p := Nat.div_mul_le_self (n - p) (p + 1)
    generalize (n - p) / (p + 1) = t at ht_le0 ht_mul0 hm₀ ⊢
    generalize ha_eq : n - t - 1 = a at hm₀ ⊢
    obtain ⟨⟨hm₀_lo, hm₀_hi⟩, hp_dvd₀, hno₀⟩ := hm₀
    obtain ⟨k₀, hk₀⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ m₀)
    subst hk₀
    obtain ⟨q₀, hq₀⟩ := Int.ofNat_dvd.mp hp_dvd₀
    have hk₀_lt_n : k₀ < n := by omega
    have hq₀_ne_zero : q₀ ≠ 0 := by
      intro hqz
      subst hqz
      omega
    have hq₀_ne_one : q₀ ≠ 1 := by
      intro hq1
      subst hq1
      simp only [mul_one] at hq₀
      have h1 : a + 1 ≤ p := by omega
      have hnp1 : 1 ≤ n - p := by omega
      have h2 : n - p ≤ t := by omega
      have h3 : 3 * t ≤ t * (p + 1) := by nlinarith
      omega
    have hq₀_ge_two : 2 ≤ q₀ := by omega
    have hp_le_q₀ : p ≤ q₀ := by
      have hmin_prime : q₀.minFac.Prime := Nat.minFac_prime hq₀_ne_one
      have hmin_dvd : q₀.minFac ∣ k₀ := dvd_trans (Nat.minFac_dvd q₀) ⟨p, by linarith⟩
      by_contra hlt
      push Not at hlt
      have hmin_lt : q₀.minFac < p :=
        lt_of_le_of_lt (Nat.minFac_le (Nat.pos_of_ne_zero hq₀_ne_zero)) hlt
      exact hno₀ q₀.minFac (Nat.mem_primesBelow.mpr ⟨hmin_lt, hmin_prime⟩)
        (Int.ofNat_dvd.mpr hmin_dvd)
    have hp_sq_lt_n : p ^ 2 < n := by
      have h1 : p ^ 2 ≤ p * q₀ := by nlinarith
      omega
    have hsub_dvd :
        sieveResidueIcc a t p ⊆
          (Finset.Icc ((a : ℤ) + 1) ((a : ℤ) + (t : ℤ))).filter (fun m ↦ (p : ℤ) ∣ m) := by
      intro m hm
      rw [mem_sieveResidueIcc_iff, mem_sieveResidueSet_iff] at hm
      exact Finset.mem_filter.mpr ⟨hm.1, hm.2.1⟩
    have hcard_le_div : (sieveResidueIcc a t p).card ≤ t / p + 1 := by
      refine (Finset.card_le_card hsub_dvd).trans ?_
      rw [card_Icc_int_filter_dvd a t p hp.pos]
      have h1 : a < p * (a / p + 1) := Nat.lt_mul_div_succ a hp.pos
      have h2 : t < p * (t / p + 1) := Nat.lt_mul_div_succ t hp.pos
      have h3 : a + t < (a / p + t / p + 2) * p := by nlinarith
      have h4 : (a + t) / p < a / p + t / p + 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr h3
      generalize (a + t) / p = q3 at h4 ⊢
      generalize a / p = q1 at h4 ⊢
      generalize t / p = q2 at h4 ⊢
      omega
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hp_sq_pos : (0 : ℝ) < (p : ℝ) ^ 2 := sq_pos_of_pos hp_pos
    have ht_le_div : (t : ℝ) ≤ (n : ℝ) / (p : ℝ) := by
      have h1 : t * p ≤ t * (p + 1) := Nat.mul_le_mul_left t (Nat.le_succ p)
      have h2 : t * p ≤ n := by omega
      have h2_r : (t : ℝ) * (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
      exact (le_div_iff₀ hp_pos).mpr h2_r
    have ht_div_le : ((t / p : ℕ) : ℝ) ≤ (n : ℝ) / ((p : ℝ) ^ 2) := by
      have h1 : ((t / p : ℕ) : ℝ) * (p : ℝ) ≤ (t : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self t p
      have h2 : (t : ℝ) * (p : ℝ) ≤ (n : ℝ) := (le_div_iff₀ hp_pos).mp ht_le_div
      rw [le_div_iff₀ hp_sq_pos]
      nlinarith
    have hone_le : (1 : ℝ) ≤ (n : ℝ) / ((p : ℝ) ^ 2) := by
      rw [le_div_iff₀ hp_sq_pos]
      have h1 : (p : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hp_sq_lt_n.le
      linarith
    have hcard_real : ((sieveResidueIcc a t p).card : ℝ) ≤ ((t / p : ℕ) : ℝ) + 1 := by
      exact_mod_cast hcard_le_div
    have htwo_eq :
        2 * (n : ℝ) / ((p : ℝ) ^ 2) = (n : ℝ) / ((p : ℝ) ^ 2) + (n : ℝ) / ((p : ℝ) ^ 2) := by
      ring
    linarith

/-! ### Threshold error decomposition and Theorem 1 -/

/-- The threshold function `X(n) = log n`. -/
noncomputable def asympThreshold (n : ℕ) : ℝ :=
  Real.log (n : ℝ)

/-- The integer prime cutoff `⌈X(n)⌉₊ = ⌈log n⌉₊`. -/
noncomputable def asympCutoff (n : ℕ) : ℕ :=
  ⌈asympThreshold n⌉₊

/-- The large-prime tail error `E_1(n) = 1 + ∑_{X ≤ p < n} |M_p(n)|`. -/
noncomputable def asympErrOne (n : ℕ) : ℝ :=
  1 + ∑ p ∈ Nat.primesBelow n \ Nat.primesBelow (asympCutoff n),
    ((shiftedSieveSet n p).card : ℝ)

/-- The small-prime truncation and sieve error `E_2(n)`. -/
noncomputable def asympErrTwo (n : ℕ) : ℝ :=
  -(∑ p ∈ Nat.primesBelow (asympCutoff n),
      (1 / ((p : ℝ) + 1) + (((n - p) % (p + 1) : ℕ) : ℝ) / (((p : ℝ) + 1) * (p : ℝ))) *
        eulerSieveFactor p) +
    ∑ p ∈ Nat.primesBelow (asympCutoff n),
      sieveIccError (n - (n - p) / (p + 1) - 1) ((n - p) / (p + 1)) p

/-- The density-series tail error
`E_3(n) = -n * ∑'_{p ≥ X} (1 / (p(p + 1))) * eulerSieveFactor p`. -/
noncomputable def asympErrThree (n : ℕ) : ℝ :=
  -(n : ℝ) *
    ∑' p : Nat.Primes,
      if asympCutoff n ≤ (p : ℕ) then
        1 / ((p : ℝ) * ((p : ℝ) + 1)) * eulerSieveFactor (p : ℕ)
      else 0

private lemma log_gt_three_of_ge_twenty_seven {n : ℕ} (hn : 27 ≤ n) : 3 < Real.log (n : ℝ) := by
  have hn_ge : (3 : ℝ) ^ (3 : ℕ) ≤ (n : ℝ) := by
    have h27 : 3 ^ 3 ≤ n := by omega
    exact_mod_cast h27
  have hlog := Real.log_le_log (by positivity) hn_ge
  rw [Real.log_pow] at hlog
  norm_num at hlog
  linarith [Real.log_three_gt_d9]

private lemma asympCutoff_le_of_ge_twenty_seven {n : ℕ} (hn : 27 ≤ n) : asympCutoff n ≤ n := by
  dsimp only [asympCutoff, asympThreshold]
  refine Nat.ceil_le.mpr ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  linarith [Real.log_le_sub_one_of_pos hn_pos]

private lemma two_le_floor_log_sub_one_of_ge_twenty_seven {n : ℕ} (hn : 27 ≤ n) :
    2 ≤ ⌊Real.log (n : ℝ)⌋₊ - 1 := by
  have h3 : 3 ≤ ⌊Real.log (n : ℝ)⌋₊ := Nat.le_floor (log_gt_three_of_ge_twenty_seven hn).le
  omega

private lemma asympCutoff_sub_one_le_floor_log {n : ℕ} (hn : 27 ≤ n) :
    asympCutoff n - 1 ≤ ⌊Real.log (n : ℝ)⌋₊ := by
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith [log_gt_three_of_ge_twenty_seven hn]
  have hceil_pos : 0 < asympCutoff n := Nat.ceil_pos.mpr hlog_pos
  have hlt : ((asympCutoff n - 1 : ℕ) : ℝ) < Real.log (n : ℝ) := by
    have h1 := Nat.ceil_lt_add_one hlog_pos.le
    have h2 : ((asympCutoff n - 1 : ℕ) : ℝ) + 1 = (asympCutoff n : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hceil_pos
    dsimp only [asympCutoff, asympThreshold] at h2 ⊢
    linarith
  exact Nat.le_floor hlt.le

/-- Exact decomposition `s(n) = c * n + E_1(n) + E_2(n) + E_3(n)` for all `n ≥ 27`. -/
theorem remainderCount_eq_const_mul_add_errors {n : ℕ} (hn : 27 ≤ n) :
    (remainderCount n : ℝ) =
      remainderDensityConst * (n : ℝ) + asympErrOne n + asympErrTwo n + asympErrThree n := by
  have hn2 : 2 ≤ n := by omega
  have hcut_le : asympCutoff n ≤ n := asympCutoff_le_of_ge_twenty_seven hn
  have hsub : Nat.primesBelow (asympCutoff n) ⊆ Nat.primesBelow n := by
    intro p hp
    exact Nat.mem_primesBelow.mpr
      ⟨lt_of_lt_of_le (Nat.lt_of_mem_primesBelow hp) hcut_le, Nat.prime_of_mem_primesBelow hp⟩
  have hcount :
      (remainderCount n : ℝ) = 1 + ∑ p ∈ Nat.primesBelow n, ((shiftedSieveSet n p).card : ℝ) := by
    have h1 : remainderCount n = 1 + ∑ p ∈ Nat.primesBelow n, (remainderPrimePart n p).card := by
      have h2 := remainderCount_sub_one_eq_sum_card_remainderPrimePart hn2
      have h3 : 1 ≤ remainderCount n := remainderCount_pos_iff.mpr hn2
      omega
    rw [h1, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [card_shiftedSieveSet_eq_card_remainderPrimePart (Nat.lt_of_mem_primesBelow hp)]
  have hsplit_sum :
      ∑ p ∈ Nat.primesBelow n, ((shiftedSieveSet n p).card : ℝ) =
        (∑ p ∈ Nat.primesBelow (asympCutoff n), ((shiftedSieveSet n p).card : ℝ)) +
          ∑ p ∈ Nat.primesBelow n \ Nat.primesBelow (asympCutoff n),
            ((shiftedSieveSet n p).card : ℝ) := by
    have hs := Finset.sum_sdiff_eq_sub (f := fun p ↦ ((shiftedSieveSet n p).card : ℝ)) hsub
    linarith
  have hsmall_sum :
      ∑ p ∈ Nat.primesBelow (asympCutoff n), ((shiftedSieveSet n p).card : ℝ) =
        (n : ℝ) *
            ∑ p ∈ Nat.primesBelow (asympCutoff n),
              1 / ((p : ℝ) * ((p : ℝ) + 1)) * eulerSieveFactor p +
          asympErrTwo n := by
    have hterm :
        ∀ p ∈ Nat.primesBelow (asympCutoff n),
          ((shiftedSieveSet n p).card : ℝ) =
            (n : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) + 1)) * eulerSieveFactor p) -
              (1 / ((p : ℝ) + 1) +
                  (((n - p) % (p + 1) : ℕ) : ℝ) / (((p : ℝ) + 1) * (p : ℝ))) *
                eulerSieveFactor p +
              sieveIccError (n - (n - p) / (p + 1) - 1) ((n - p) / (p + 1)) p := by
      intro p hp
      have hpn : p < n := Nat.lt_of_mem_primesBelow (hsub hp)
      have hp_prime : p.Prime := Nat.prime_of_mem_primesBelow hp
      rw [shiftedSieveSet_eq_sieveResidueIcc hp_prime.pos hpn,
        card_sieveResidueIcc_eq_main_add_error]
      congr 1
      have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
      have hp1_ne : (p : ℝ) + 1 ≠ 0 := by positivity
      have hdm : (p + 1) * ((n - p) / (p + 1)) + (n - p) % (p + 1) = n - p :=
        Nat.div_add_mod (n - p) (p + 1)
      have hdm_r :
          (((p + 1 : ℕ) : ℝ) * (((n - p) / (p + 1) : ℕ) : ℝ) +
            (((n - p) % (p + 1) : ℕ) : ℝ)) = ((n - p : ℕ) : ℝ) := by
        exact_mod_cast hdm
      have hnp_r : ((n - p : ℕ) : ℝ) = (n : ℝ) - (p : ℝ) := by
        exact_mod_cast Nat.cast_sub hpn.le
      push_cast at hdm_r
      have ht_real :
          (((n - p) / (p + 1) : ℕ) : ℝ) =
            ((n : ℝ) - (p : ℝ) - (((n - p) % (p + 1) : ℕ) : ℝ)) / ((p : ℝ) + 1) := by
        rw [eq_div_iff hp1_ne]
        linarith
      rw [ht_real]
      field_simp [hp_ne, hp1_ne]
      ring
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, asympErrTwo]
    ring
  have hconst_split := remainderDensityConst_eq_sum_primesBelow_add_tsum (asympCutoff n)
  dsimp only [asympErrOne, asympErrThree]
  rw [hcount, hsplit_sum, hsmall_sum, hconst_split]
  ring

private lemma floor_log_sub_one_mul_log_ge {n : ℕ} (hn : 27 ≤ n) :
    (1 / 12 : ℝ) * (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) ≤
      ((⌊Real.log (n : ℝ)⌋₊ - 1 : ℕ) : ℝ) * Real.log ((⌊Real.log (n : ℝ)⌋₊ - 1 : ℕ) : ℝ) := by
  have hlog_gt3 : 3 < Real.log (n : ℝ) := log_gt_three_of_ge_twenty_seven hn
  have hm_ge2 : 2 ≤ ⌊Real.log (n : ℝ)⌋₊ - 1 := two_le_floor_log_sub_one_of_ge_twenty_seven hn
  have hm_ge2_r : (2 : ℝ) ≤ ((⌊Real.log (n : ℝ)⌋₊ - 1 : ℕ) : ℝ) := by exact_mod_cast hm_ge2
  have hfl_gt : Real.log (n : ℝ) - 1 < (⌊Real.log (n : ℝ)⌋₊ : ℝ) := Nat.sub_one_lt_floor _
  have hm_cast : ((⌊Real.log (n : ℝ)⌋₊ - 1 : ℕ) : ℝ) = (⌊Real.log (n : ℝ)⌋₊ : ℝ) - 1 := by
    exact_mod_cast Nat.cast_sub (by omega : 1 ≤ ⌊Real.log (n : ℝ)⌋₊)
  have hthird_le : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ ((⌊Real.log (n : ℝ)⌋₊ - 1 : ℕ) : ℝ) := by
    linarith
  have hlogm_ge2 : Real.log 2 ≤ Real.log ((⌊Real.log (n : ℝ)⌋₊ - 1 : ℕ) : ℝ) :=
    Real.log_le_log (by norm_num) hm_ge2_r
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hloglog_nn : 0 ≤ Real.log (Real.log (n : ℝ)) :=
    Real.log_nonneg (by linarith : (1 : ℝ) ≤ Real.log (n : ℝ))
  have hloglog_le_logm :
      (1 / 4 : ℝ) * Real.log (Real.log (n : ℝ)) ≤ Real.log ((⌊Real.log (n : ℝ)⌋₊ - 1 : ℕ) : ℝ) := by
    by_cases hlt9 : Real.log (n : ℝ) < 9
    · have h1 : Real.log (Real.log (n : ℝ)) ≤ Real.log ((2 : ℝ) ^ (4 : ℕ)) :=
        Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < (n : ℝ)))
          (by norm_num; linarith)
      rw [Real.log_pow] at h1
      norm_num at h1
      linarith
    · push Not at hlt9
      have hloglog_ge : 3 * Real.log 2 ≤ Real.log (Real.log (n : ℝ)) := by
        have h8 : (2 : ℝ) ^ (3 : ℕ) ≤ Real.log (n : ℝ) := by norm_num; linarith
        have h1 := Real.log_le_log (by positivity) h8
        rw [Real.log_pow] at h1
        norm_num at h1
        exact h1
      have hlog3_lt : Real.log 3 ≤ 2 * Real.log 2 := by
        have h34 : (3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ) := by norm_num
        have h1 := Real.log_le_log (by norm_num) h34
        rw [Real.log_pow] at h1
        norm_num at h1
        exact h1
      have h1 := Real.log_le_log (by positivity) hthird_le
      rw [show (1 / 3 : ℝ) * Real.log (n : ℝ) = Real.log (n : ℝ) / 3 by ring,
        Real.log_div (by linarith) (by norm_num)] at h1
      linarith
  have hlogm_nn : 0 ≤ Real.log ((⌊Real.log (n : ℝ)⌋₊ - 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by linarith)
  nlinarith

private lemma log_le_sqrt_of_ge_256 {n : ℕ} (hn : 256 ≤ n) :
    Real.log (n : ℝ) ≤ Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h4 : (4 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h256 : (4 : ℝ) ^ (4 : ℕ) ≤ (n : ℝ) := by
      norm_num
      exact_mod_cast hn
    have h1 := Real.rpow_le_rpow (by positivity) h256 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [← Real.rpow_natCast (4 : ℝ) 4, ← Real.rpow_mul (by norm_num),
      show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
  have heq : Real.log (n : ℝ) = 4 * Real.log ((n : ℝ) ^ (1 / 4 : ℝ)) := by
    rw [Real.log_rpow hn_pos]; ring
  have hle1 : 4 * Real.log ((n : ℝ) ^ (1 / 4 : ℝ)) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ))]
  have hsq : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (n : ℝ) := by
    rw [← Real.rpow_add hn_pos, Real.sqrt_eq_rpow]
    norm_num
  have hmul : 4 * (n : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← hsq]
    have hnn : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hn_pos.le (1 / 4 : ℝ)
    nlinarith
  linarith

private lemma log_mul_log_log_le_self {n : ℕ} (hn : 27 ≤ n) :
    Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_gt3 : 3 < Real.log (n : ℝ) := log_gt_three_of_ge_twenty_seven hn
  have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos hn_pos]
  have hloglog_le_one : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by linarith) hlog_le_n
  have hloglog_nn : 0 ≤ Real.log (Real.log (n : ℝ)) :=
    Real.log_nonneg (by linarith : (1 : ℝ) ≤ Real.log (n : ℝ))
  by_cases hn256 : 256 ≤ n
  · have hsqrt := log_le_sqrt_of_ge_256 hn256
    have hsq_eq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have hsqrt_nn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg (n : ℝ)
    nlinarith
  · push Not at hn256
    have hlog_le6 : Real.log (n : ℝ) ≤ 6 := by
      have h256 : (n : ℝ) ≤ (2 : ℝ) ^ (8 : ℕ) := by
        norm_num
        exact_mod_cast hn256.le
      have h1 := Real.log_le_log hn_pos h256
      rw [Real.log_pow] at h1
      norm_num at h1
      linarith [Real.log_two_lt_d9]
    have hloglog_le : Real.log (Real.log (n : ℝ)) ≤ 3 := by
      have h1 := Real.log_le_log (by linarith) hlog_le6
      have h68 : (6 : ℝ) ≤ (2 : ℝ) ^ (3 : ℕ) := by norm_num
      have h2 := Real.log_le_log (by norm_num) h68
      rw [Real.log_pow] at h2
      norm_num at h2
      linarith [Real.log_two_lt_d9]
    have hn_ge27 : (27 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith

private lemma tail_primes_ge_cutoff_le_sqTail_sub_one {n : ℕ} (hn : 27 ≤ n) (f : Nat.Primes → ℝ)
    (hf_nn : ∀ p : Nat.Primes, 0 ≤ f p)
    (hf_le : ∀ p : Nat.Primes, asympCutoff n ≤ (p : ℕ) → f p ≤ 1 / ((p : ℝ) ^ 2)) :
    (∑' p : Nat.Primes, if asympCutoff n ≤ (p : ℕ) then f p else 0) ≤
      ∑' p : Nat.Primes, if ⌊Real.log (n : ℝ)⌋₊ - 1 < (p : ℕ) then 1 / ((p : ℝ) ^ 2) else 0 := by
  have hm_ge2 : 2 ≤ ⌊Real.log (n : ℝ)⌋₊ - 1 := two_le_floor_log_sub_one_of_ge_twenty_seven hn
  have hsum_lhs : Summable (fun p : Nat.Primes ↦ if asympCutoff n ≤ (p : ℕ) then f p else 0) := by
    refine Summable.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_) (summable_primeSqTail_gt 0)
    · split_ifs
      · exact hf_nn p
      · exact le_rfl
    · split_ifs with h1 h2
      · exact hf_le p h1
      · exact absurd p.prop.pos h2
      · positivity
      · exact le_rfl
  refine hsum_lhs.tsum_le_tsum (fun p ↦ ?_) (summable_primeSqTail_gt (⌊Real.log (n : ℝ)⌋₊ - 1))
  by_cases hcut : asympCutoff n ≤ (p : ℕ)
  · have hgt : ⌊Real.log (n : ℝ)⌋₊ - 1 < (p : ℕ) := by
      have hfl_le : (⌊Real.log (n : ℝ)⌋₊ : ℝ) ≤ (asympCutoff n : ℝ) :=
        (Nat.floor_le (by linarith [log_gt_three_of_ge_twenty_seven hn])).trans
          (Nat.le_ceil _)
      have hfl_nat : ⌊Real.log (n : ℝ)⌋₊ ≤ asympCutoff n := by exact_mod_cast hfl_le
      omega
    simp only [hcut, ↓reduceIte, hgt]
    exact hf_le p hcut
  · simp only [hcut, ↓reduceIte]
    split_ifs <;> positivity

/-- Bound `|E_1(n)| = O(n / (log n * log log n))` for `n ≥ 27`. -/
theorem abs_asympErrOne_le :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ n : ℕ, 27 ≤ n →
      |asympErrOne n| ≤ C₁ * (n : ℝ) / (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_primeSqTail_le
  refine ⟨24 * C + 1, by positivity, fun n hn ↦ ?_⟩
  have hlog_gt3 : 3 < Real.log (n : ℝ) := log_gt_three_of_ge_twenty_seven hn
  have hden_pos : 0 < Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) :=
    mul_pos (by linarith) (Real.log_pos (by linarith : (1 : ℝ) < Real.log (n : ℝ)))
  have herr_nn : 0 ≤ asympErrOne n := by
    rw [asympErrOne]
    have hsum_nn :
        0 ≤ ∑ p ∈ Nat.primesBelow n \ Nat.primesBelow (asympCutoff n),
          ((shiftedSieveSet n p).card : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    linarith
  rw [abs_of_nonneg herr_nn]
  let S : Finset Nat.Primes :=
    (Nat.primesBelow n \ Nat.primesBelow (asympCutoff n)).subtype Nat.Prime
  have hfin_eq :
      ∑ p ∈ Nat.primesBelow n \ Nat.primesBelow (asympCutoff n),
          ((shiftedSieveSet n p).card : ℝ) =
        ∑ p ∈ S, if asympCutoff n ≤ (p : ℕ) then ((shiftedSieveSet n (p : ℕ)).card : ℝ) else 0 := by
    have hmap :
        S.map (Function.Embedding.subtype Nat.Prime) =
          Nat.primesBelow n \ Nat.primesBelow (asympCutoff n) :=
      Finset.subtype_map_of_mem fun _ hq ↦ Nat.prime_of_mem_primesBelow (Finset.mem_sdiff.mp hq).1
    rw [← hmap, Finset.sum_map]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_sdiff := Finset.mem_sdiff.mp (Finset.mem_subtype.mp hp)
    have hnot_lt : ¬ (p : ℕ) < asympCutoff n := fun hlt ↦
      hp_sdiff.2 (Nat.mem_primesBelow.mpr ⟨hlt, p.prop⟩)
    simp [Nat.le_of_not_lt hnot_lt]
  have hfin_le_tsum :
      (∑ p ∈ S, if asympCutoff n ≤ (p : ℕ) then ((shiftedSieveSet n (p : ℕ)).card : ℝ) else 0) ≤
        ∑' p : Nat.Primes,
          if asympCutoff n ≤ (p : ℕ) then 2 * (n : ℝ) / (((p : ℕ) : ℝ) ^ 2) else 0 := by
    have hsum_rhs :
        Summable (fun p : Nat.Primes ↦
          if asympCutoff n ≤ (p : ℕ) then 2 * (n : ℝ) / (((p : ℕ) : ℝ) ^ 2) else 0) := by
      have h1 := (summable_primeSqTail_gt 0).mul_left (2 * (n : ℝ))
      refine Summable.of_nonneg_of_le (fun p ↦ by split_ifs <;> positivity) (fun p ↦ ?_) h1
      split_ifs with h1' h2'
      · rw [mul_one_div]
      · exact absurd p.prop.pos h2'
      · positivity
      · simp
    calc (∑ p ∈ S, if asympCutoff n ≤ (p : ℕ) then ((shiftedSieveSet n (p : ℕ)).card : ℝ) else 0)
        ≤ ∑ p ∈ S, if asympCutoff n ≤ (p : ℕ) then 2 * (n : ℝ) / (((p : ℕ) : ℝ) ^ 2) else 0 := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          split_ifs with hcut
          · have hlt_n : (p : ℕ) < n :=
              Nat.lt_of_mem_primesBelow (Finset.mem_sdiff.mp (Finset.mem_subtype.mp hp)).1
            exact card_shiftedSieveSet_le_two_mul_div_sq p.prop hlt_n
          · exact le_rfl
      _ ≤ ∑' p : Nat.Primes,
            if asympCutoff n ≤ (p : ℕ) then 2 * (n : ℝ) / (((p : ℕ) : ℝ) ^ 2) else 0 :=
          hsum_rhs.sum_le_tsum S (fun p _ ↦ by split_ifs <;> positivity)
  have htsum_eq :
      (∑' p : Nat.Primes,
          if asympCutoff n ≤ (p : ℕ) then 2 * (n : ℝ) / (((p : ℕ) : ℝ) ^ 2) else 0) =
        (2 * (n : ℝ)) *
          ∑' p : Nat.Primes,
            if asympCutoff n ≤ (p : ℕ) then 1 / (((p : ℕ) : ℝ) ^ 2) else 0 := by
    rw [← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    split_ifs <;> ring
  have htail :=
    tail_primes_ge_cutoff_le_sqTail_sub_one hn (fun p ↦ 1 / (((p : ℕ) : ℝ) ^ 2))
      (fun _ ↦ by positivity) (fun _ _ ↦ le_rfl)
  have hsq := hC (⌊Real.log (n : ℝ)⌋₊ - 1) (two_le_floor_log_sub_one_of_ge_twenty_seven hn)
  have hfl_den := floor_log_sub_one_mul_log_ge hn
  have hfl_pos :
      0 < ((⌊Real.log (n : ℝ)⌋₊ - 1 : ℕ) : ℝ) * Real.log ((⌊Real.log (n : ℝ)⌋₊ - 1 : ℕ) : ℝ) := by
    linarith
  have hdiv_fl :
      C / (((⌊Real.log (n : ℝ)⌋₊ - 1 : ℕ) : ℝ) * Real.log ((⌊Real.log (n : ℝ)⌋₊ - 1 : ℕ) : ℝ)) ≤
        12 * C / (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    rw [div_le_div_iff₀ hfl_pos hden_pos]
    nlinarith
  have hone_le :
      (1 : ℝ) ≤ (n : ℝ) / (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    rw [le_div_iff₀ hden_pos]
    linarith [log_mul_log_log_le_self hn]
  have hprod_le :
      (2 * (n : ℝ)) *
          (∑' p : Nat.Primes, if asympCutoff n ≤ (p : ℕ) then 1 / (((p : ℕ) : ℝ) ^ 2) else 0) ≤
        (24 * C) * (n : ℝ) / (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    calc (2 * (n : ℝ)) *
            (∑' p : Nat.Primes, if asympCutoff n ≤ (p : ℕ) then 1 / (((p : ℕ) : ℝ) ^ 2) else 0)
        ≤ (2 * (n : ℝ)) * (12 * C / (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left (htail.trans (hsq.trans hdiv_fl)) (by positivity)
      _ = (24 * C) * (n : ℝ) / (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by ring
  rw [asympErrOne]
  have hadd_eq :
      (24 * C + 1) * (n : ℝ) / (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) =
        (24 * C) * (n : ℝ) / (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) +
          (n : ℝ) / (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by ring
  linarith

private lemma primeCounting_le_self (k : ℕ) : Nat.primeCounting k ≤ k := by
  rw [Nat.primeCounting, ← Nat.primesBelow_card_eq_primeCounting']
  have hsub : Nat.primesBelow (k + 1) ⊆ Finset.Ico 1 (k + 1) := by
    intro p hp
    exact Finset.mem_Ico.mpr
      ⟨(Nat.prime_of_mem_primesBelow hp).pos, Nat.lt_of_mem_primesBelow hp⟩
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma sum_two_pow_primeCounting_primesBelow_le (M : ℕ) :
    (∑ p ∈ Nat.primesBelow M, (2 : ℝ) ^ Nat.primeCounting (p - 1)) ≤
      (2 : ℝ) ^ Nat.primeCounting (M - 1) := by
  induction M with
  | zero =>
    simp
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · by_cases hmp : m.Prime
      · have hins : Nat.primesBelow (m + 1) = insert m (Nat.primesBelow m) := by
          ext q
          simp only [Nat.mem_primesBelow, Finset.mem_insert]
          constructor
          · rintro ⟨hq1, hqp⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hq1 with hlt | rfl
            · exact Or.inr ⟨hlt, hqp⟩
            · exact Or.inl rfl
          · rintro (hqm | ⟨hlt, hqp⟩)
            · rw [hqm]
              exact ⟨Nat.lt_succ_self m, hmp⟩
            · exact ⟨Nat.lt_succ_of_lt hlt, hqp⟩
        have hnot_mem : m ∉ Nat.primesBelow m := by simp [Nat.mem_primesBelow]
        rw [hins, Finset.sum_insert hnot_mem, Nat.add_sub_cancel]
        have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm0)
        have hpi_step : Nat.primeCounting m = Nat.primeCounting (m - 1) + 1 := by
          rw [Nat.primeCounting_sub_one, ← hm1, Nat.primeCounting_eq_primeCounting'_succ]
          simp [Nat.primeCounting', Nat.count_succ, hm1, hmp]
        rw [hpi_step, pow_succ]
        linarith
      · have heq : Nat.primesBelow (m + 1) = Nat.primesBelow m := by
          ext q
          simp only [Nat.mem_primesBelow]
          constructor
          · rintro ⟨hq1, hqp⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hq1 with hlt | rfl
            · exact ⟨hlt, hqp⟩
            · exact absurd hqp hmp
          · rintro ⟨hlt, hqp⟩
            exact ⟨Nat.lt_succ_of_lt hlt, hqp⟩
        rw [heq, Nat.add_sub_cancel]
        have hmono : Nat.primeCounting (m - 1) ≤ Nat.primeCounting m :=
          Nat.monotone_primeCounting (Nat.sub_le m 1)
        have hpow_le : (2 : ℝ) ^ Nat.primeCounting (m - 1) ≤ (2 : ℝ) ^ Nat.primeCounting m :=
          pow_le_pow_right₀ (by norm_num) hmono
        exact ih.trans hpow_le

/-- Bound `|E_2(n)| ≤ log n + 2 ^ π(⌊log n⌋₊)` for all `n ≥ 27`. -/
theorem abs_asympErrTwo_le {n : ℕ} (hn : 27 ≤ n) :
    |asympErrTwo n| ≤ Real.log (n : ℝ) + (2 : ℝ) ^ Nat.primeCounting ⌊Real.log (n : ℝ)⌋₊ := by
  have hcut_sub_le : asympCutoff n - 1 ≤ ⌊Real.log (n : ℝ)⌋₊ :=
    asympCutoff_sub_one_le_floor_log hn
  have hfirst_le :
      |-(∑ p ∈ Nat.primesBelow (asympCutoff n),
          (1 / ((p : ℝ) + 1) + (((n - p) % (p + 1) : ℕ) : ℝ) / (((p : ℝ) + 1) * (p : ℝ))) *
            eulerSieveFactor p)| ≤ Real.log (n : ℝ) := by
    rw [abs_neg]
    have hsum_nn :
        0 ≤ ∑ p ∈ Nat.primesBelow (asympCutoff n),
          (1 / ((p : ℝ) + 1) + (((n - p) % (p + 1) : ℕ) : ℝ) / (((p : ℝ) + 1) * (p : ℝ))) *
            eulerSieveFactor p :=
      Finset.sum_nonneg fun p _ ↦ mul_nonneg (by positivity) (eulerSieveFactor_nonneg p)
    rw [abs_of_nonneg hsum_nn]
    calc ∑ p ∈ Nat.primesBelow (asympCutoff n),
            (1 / ((p : ℝ) + 1) + (((n - p) % (p + 1) : ℕ) : ℝ) / (((p : ℝ) + 1) * (p : ℝ))) *
              eulerSieveFactor p
        ≤ ∑ _p ∈ Nat.primesBelow (asympCutoff n), (1 : ℝ) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp_prime : p.Prime := Nat.prime_of_mem_primesBelow hp
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
          have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
          have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by linarith
          have hrem_lt : (((n - p) % (p + 1) : ℕ) : ℝ) ≤ (p : ℝ) + 1 := by
            have h1 : (n - p) % (p + 1) < p + 1 := Nat.mod_lt (n - p) (Nat.succ_pos p)
            exact_mod_cast h1.le
          have hdiv1 : 1 / ((p : ℝ) + 1) ≤ 1 / 3 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
          have hdiv2 :
              (((n - p) % (p + 1) : ℕ) : ℝ) / (((p : ℝ) + 1) * (p : ℝ)) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (mul_pos hp1_pos hp_pos) (by norm_num)]
            nlinarith
          have hsieve_le := eulerSieveFactor_le_one p
          have hsieve_nn := eulerSieveFactor_nonneg p
          nlinarith
      _ = ((Nat.primesBelow (asympCutoff n)).card : ℝ) := by simp
      _ ≤ (⌊Real.log (n : ℝ)⌋₊ : ℝ) := by
          rw [Nat.primesBelow_card_eq_primeCounting', ← Nat.primeCounting_sub_one]
          have h1 : Nat.primeCounting (asympCutoff n - 1) ≤ Nat.primeCounting ⌊Real.log (n : ℝ)⌋₊ :=
            Nat.monotone_primeCounting hcut_sub_le
          have h2 : Nat.primeCounting ⌊Real.log (n : ℝ)⌋₊ ≤ ⌊Real.log (n : ℝ)⌋₊ :=
            primeCounting_le_self _
          exact_mod_cast h1.trans h2
      _ ≤ Real.log (n : ℝ) := Nat.floor_le (by linarith [log_gt_three_of_ge_twenty_seven hn])
  have hsecond_le :
      |∑ p ∈ Nat.primesBelow (asympCutoff n),
          sieveIccError (n - (n - p) / (p + 1) - 1) ((n - p) / (p + 1)) p| ≤
        (2 : ℝ) ^ Nat.primeCounting ⌊Real.log (n : ℝ)⌋₊ := by
    calc |∑ p ∈ Nat.primesBelow (asympCutoff n),
            sieveIccError (n - (n - p) / (p + 1) - 1) ((n - p) / (p + 1)) p|
        ≤ ∑ p ∈ Nat.primesBelow (asympCutoff n),
            |sieveIccError (n - (n - p) / (p + 1) - 1) ((n - p) / (p + 1)) p| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ Nat.primesBelow (asympCutoff n), (2 : ℝ) ^ Nat.primeCounting (p - 1) :=
          Finset.sum_le_sum fun p hp ↦
            abs_sieveIccError_le _ _ (Nat.prime_of_mem_primesBelow hp)
      _ ≤ (2 : ℝ) ^ Nat.primeCounting (asympCutoff n - 1) :=
          sum_two_pow_primeCounting_primesBelow_le (asympCutoff n)
      _ ≤ (2 : ℝ) ^ Nat.primeCounting ⌊Real.log (n : ℝ)⌋₊ :=
          pow_le_pow_right₀ (by norm_num) (Nat.monotone_primeCounting hcut_sub_le)
  rw [asympErrTwo]
  linarith [abs_add_le
    (-(∑ p ∈ Nat.primesBelow (asympCutoff n),
        (1 / ((p : ℝ) + 1) + (((n - p) % (p + 1) : ℕ) : ℝ) / (((p : ℝ) + 1) * (p : ℝ))) *
          eulerSieveFactor p))
    (∑ p ∈ Nat.primesBelow (asympCutoff n),
      sieveIccError (n - (n - p) / (p + 1) - 1) ((n - p) / (p + 1)) p)]

/-- Bound `|E_3(n)| = O(n / (log n * log log n))` for `n ≥ 27`. -/
theorem abs_asympErrThree_le :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ n : ℕ, 27 ≤ n →
      |asympErrThree n| ≤ C₃ * (n : ℝ) / (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_primeSqTail_le
  refine ⟨12 * C, by positivity, fun n hn ↦ ?_⟩
  have hlog_gt3 : 3 < Real.log (n : ℝ) := log_gt_three_of_ge_twenty_seven hn
  have hden_pos : 0 < Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) :=
    mul_pos (by linarith) (Real.log_pos (by linarith))
  have htsum_nn :
      0 ≤ ∑' p : Nat.Primes,
        if asympCutoff n ≤ (p : ℕ) then
          1 / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) + 1)) * eulerSieveFactor (p : ℕ)
        else 0 :=
    tsum_nonneg fun p ↦ by
      split_ifs
      · exact mul_nonneg (by positivity) (eulerSieveFactor_nonneg (p : ℕ))
      · exact le_rfl
  rw [asympErrThree, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg htsum_nn]
  have htail :=
    tail_primes_ge_cutoff_le_sqTail_sub_one hn
      (fun p ↦ 1 / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) + 1)) * eulerSieveFactor (p : ℕ))
      (fun p ↦ mul_nonneg (by positivity) (eulerSieveFactor_nonneg (p : ℕ)))
      (fun p _ ↦ by
        have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
        have hp_sq_pos : (0 : ℝ) < ((p : ℕ) : ℝ) ^ 2 := sq_pos_of_pos hp_pos
        have hfrac :
            1 / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) + 1)) ≤ 1 / (((p : ℕ) : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left (by norm_num) hp_sq_pos (by nlinarith)
        have h1 :
            1 / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) + 1)) * eulerSieveFactor (p : ℕ) ≤
              1 / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) + 1)) := by
          simpa using mul_le_mul_of_nonneg_left (eulerSieveFactor_le_one (p : ℕ)) (by positivity)
        exact h1.trans hfrac)
  have hsq := hC (⌊Real.log (n : ℝ)⌋₊ - 1) (two_le_floor_log_sub_one_of_ge_twenty_seven hn)
  have hfl_den := floor_log_sub_one_mul_log_ge hn
  have hfl_pos :
      0 < ((⌊Real.log (n : ℝ)⌋₊ - 1 : ℕ) : ℝ) * Real.log ((⌊Real.log (n : ℝ)⌋₊ - 1 : ℕ) : ℝ) := by
    linarith
  have hdiv_fl :
      C / (((⌊Real.log (n : ℝ)⌋₊ - 1 : ℕ) : ℝ) * Real.log ((⌊Real.log (n : ℝ)⌋₊ - 1 : ℕ) : ℝ)) ≤
        12 * C / (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    rw [div_le_div_iff₀ hfl_pos hden_pos]
    nlinarith
  calc (n : ℝ) *
          (∑' p : Nat.Primes,
            if asympCutoff n ≤ (p : ℕ) then
              1 / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) + 1)) * eulerSieveFactor (p : ℕ)
            else 0)
      ≤ (n : ℝ) * (12 * C / (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left (htail.trans (hsq.trans hdiv_fl)) (Nat.cast_nonneg n)
    _ = (12 * C) * (n : ℝ) / (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by ring

/-- For `n ≥ 6561`, `2 ^ π(⌊log n⌋₊) ≤ √n`. -/
theorem two_pow_primeCounting_floor_log_le_sqrt {n : ℕ} (hn : 6561 ≤ n) :
    (2 : ℝ) ^ Nat.primeCounting ⌊Real.log (n : ℝ)⌋₊ ≤ Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge : (3 : ℝ) ^ (8 : ℕ) ≤ (n : ℝ) := by
    have h6561 : 3 ^ 8 ≤ n := by omega
    exact_mod_cast h6561
  have hlog_ge8 : 8 < Real.log (n : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hn_ge
    rw [Real.log_pow] at h1
    norm_num at h1
    linarith [Real.log_three_gt_d9]
  set k := ⌊Real.log (n : ℝ)⌋₊
  have hk8 : 8 ≤ k := Nat.le_floor hlog_ge8.le
  have hk2 : 2 ≤ k := by omega
  have hlogk_gt2 : 2 < Real.log (k : ℝ) := by
    have hk_ge : (2 : ℝ) ^ (3 : ℕ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ^ 3 ≤ k)
    have h1 := Real.log_le_log (by positivity) hk_ge
    rw [Real.log_pow] at h1
    norm_num at h1
    linarith [Real.log_two_gt_d9]
  have hpi_ub := primeCounting_le_one_point_three_mul_div_log hk2
  have hk_le_logn : (k : ℝ) ≤ Real.log (n : ℝ) := Nat.floor_le (by linarith)
  have hpi_le : (Nat.primeCounting k : ℝ) ≤ (13 / 20 : ℝ) * Real.log (n : ℝ) := by
    have h1 : (13 / 10 : ℝ) * (k : ℝ) / Real.log (k : ℝ) ≤ (13 / 10 : ℝ) * Real.log (n : ℝ) / 2 :=
      div_le_div₀ (by positivity) (by nlinarith) (by norm_num) hlogk_gt2.le
    linarith
  have hlog_lhs :
      Real.log ((2 : ℝ) ^ Nat.primeCounting k) ≤ Real.log (Real.sqrt (n : ℝ)) := by
    rw [Real.log_pow, Real.log_sqrt hn_pos.le]
    have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hl2_lt : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
    have hpi_nn : (0 : ℝ) ≤ (Nat.primeCounting k : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hpos_lhs : 0 < (2 : ℝ) ^ Nat.primeCounting k := by positivity
  have hpos_rhs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  rw [← Real.exp_log hpos_lhs, ← Real.exp_log hpos_rhs]
  exact Real.exp_le_exp.mpr hlog_lhs

private lemma sqrt_le_mul_div_log_mul_log_log {n : ℕ} (hn : 6561 ≤ n) :
    Real.sqrt (n : ℝ) ≤ 64 * (n : ℝ) / (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_gt3 : 3 < Real.log (n : ℝ) := log_gt_three_of_ge_twenty_seven (by omega)
  have hden_pos : 0 < Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) :=
    mul_pos (by linarith) (Real.log_pos (by linarith))
  have hlog_le8 : Real.log (n : ℝ) ≤ 8 * (n : ℝ) ^ (1 / 8 : ℝ) := by
    have heq : Real.log (n : ℝ) = 8 * Real.log ((n : ℝ) ^ (1 / 8 : ℝ)) := by
      rw [Real.log_rpow hn_pos]; ring
    have hle1 : Real.log ((n : ℝ) ^ (1 / 8 : ℝ)) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 8 : ℝ))]
    linarith
  have hlog_sq : Real.log (n : ℝ) ^ 2 ≤ 64 * Real.sqrt (n : ℝ) := by
    have hsq1 : Real.log (n : ℝ) ^ 2 ≤ (8 * (n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hlog_le8 2
    have hquarter_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    have hpow_eq : ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]
      norm_num
    have hsqrt_eq : Real.sqrt (n : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hn_pos, Real.sqrt_eq_rpow]
      norm_num
    have h1 : (n : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt (n : ℝ) := by nlinarith
    linarith [show (8 * (n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 = 64 * ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 by ring]
  have hloglog_le : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by linarith) (by linarith [Real.log_le_sub_one_of_pos hn_pos])
  rw [le_div_iff₀ hden_pos]
  have hsq_sqrt : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  have hlog_prod_le : Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) ^ 2 := by
    nlinarith
  nlinarith [Real.sqrt_nonneg (n : ℝ)]

private lemma log_le_sqrt_of_ge_6561 {n : ℕ} (hn : 6561 ≤ n) :
    Real.log (n : ℝ) ≤ Real.sqrt (n : ℝ) :=
  log_le_sqrt_of_ge_256 (by omega)

/-- Main asymptotic formula (Theorem 1):
`s(n) - c * n = O(n / (log n * log log n))` as `n → ∞`. -/
theorem remainderCount_sub_const_mul_isBigO :
    (fun n : ℕ ↦ (remainderCount n : ℝ) - remainderDensityConst * (n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) / (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := abs_asympErrOne_le
  obtain ⟨C₃, hC₃_pos, hC₃⟩ := abs_asympErrThree_le
  refine Asymptotics.IsBigO.of_bound (C₁ + C₃ + 128) ?_
  filter_upwards [Filter.eventually_ge_atTop 6561] with n hn
  have hn27 : 27 ≤ n := by omega
  have hlog_gt3 : 3 < Real.log (n : ℝ) := log_gt_three_of_ge_twenty_seven hn27
  have hrhs_nn : 0 ≤ (n : ℝ) / (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
    div_nonneg (Nat.cast_nonneg n) (mul_nonneg (by linarith) (Real.log_pos (by linarith)).le)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hrhs_nn]
  have hdecomp :
      (remainderCount n : ℝ) - remainderDensityConst * (n : ℝ) =
        asympErrOne n + asympErrTwo n + asympErrThree n := by
    linarith [remainderCount_eq_const_mul_add_errors hn27]
  rw [hdecomp]
  have he1 := hC₁ n hn27
  have he2 := abs_asympErrTwo_le hn27
  have he3 := hC₃ n hn27
  have hpow := two_pow_primeCounting_floor_log_le_sqrt hn
  have hlog_sqrt := log_le_sqrt_of_ge_6561 hn
  have hsqrt_ub := sqrt_le_mul_div_log_mul_log_log hn
  have htri1 := abs_add_le (asympErrOne n + asympErrTwo n) (asympErrThree n)
  have htri2 := abs_add_le (asympErrOne n) (asympErrTwo n)
  have hsum_eq :
      (C₁ + C₃ + 128) * ((n : ℝ) / (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) =
        C₁ * (n : ℝ) / (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) +
          C₃ * (n : ℝ) / (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) +
          2 * (64 * (n : ℝ) / (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) := by
    ring
  linarith

/-- Limiting remainder density (Theorem 1):
`lim_{n → ∞} s(n) / n = c`. -/
theorem tendsto_remainderCount_div_atTop :
    Filter.Tendsto (fun n : ℕ ↦ (remainderCount n : ℝ) / (n : ℝ))
      Filter.atTop (nhds remainderDensityConst) := by
  obtain ⟨C, hC⟩ := remainderCount_sub_const_mul_isBigO.bound
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim_log : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim_loglog :
      Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hlim_log
  have hlim_prod :
      Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))
        Filter.atTop Filter.atTop :=
    hlim_log.atTop_mul_atTop₀ hlim_loglog
  have hlim_ub :
      Filter.Tendsto (fun n : ℕ ↦ C / (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))))
        Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlim_prod
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_ub
  filter_upwards [hC, Filter.eventually_ge_atTop 27] with n hCn hn27
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_gt3 : 3 < Real.log (n : ℝ) := log_gt_three_of_ge_twenty_seven hn27
  have hrhs_nn : 0 ≤ (n : ℝ) / (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
    div_nonneg hn_pos.le (mul_nonneg (by linarith) (Real.log_pos (by linarith)).le)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hrhs_nn] at hCn
  rw [Real.norm_eq_abs]
  have hsub :
      (remainderCount n : ℝ) / (n : ℝ) - remainderDensityConst =
        ((remainderCount n : ℝ) - remainderDensityConst * (n : ℝ)) / (n : ℝ) := by
    field_simp [hn_pos.ne']
  rw [hsub, abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
  have hmul_eq :
      C / (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) * (n : ℝ) =
        C * ((n : ℝ) / (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) := by ring
  linarith

end Papers.arxiv_2508_20853
