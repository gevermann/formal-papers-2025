module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "On Erdős problem #648",
   arXiv:2503.22691, https://arxiv.org/abs/2503.22691. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.AbundancyEulerProduct
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Lattice.Nat

import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Fin.Basic

/-!
# Admissible Sequences and the Function g(n) for Erdős Problem #648

This module formalizes the basic definitions and elementary properties of admissible sequences and
the extremal length function $g(n)$ from Stijn Cambie, "On Erdős problem #648"
(`arXiv:2503.22691`). A sequence $0 < a_1 < a_2 < \dots < a_t \le n$ of integers is admissible if
$P(a_i) > P(a_{i+1})$ for all $1 \le i < t$, where $P(m)$ denotes the greatest prime factor of $m$
(`Nat.greatestPrimeFactor`).

## Main declarations

- `IsAdmissibleSeq`: predicate for admissible sequences $a : \mathrm{Fin}\; t \to \mathbb{N}$
  bounded by $n$, together with `isAdmissibleSeq_def`, `isAdmissibleSeq_iff`, and structural API
  (`IsAdmissibleSeq.greatestPrimeFactor_strictAnti`, `IsAdmissibleSeq.two_le_of_two_le`,
  `IsAdmissibleSeq.length_le`, `IsAdmissibleSeq.length_le_succ_primeCounting`).
- `erdos648G`: the extremal length
  $g(n) = \sup \{t \mid \exists a,\; \mathrm{IsAdmissibleSeq}\; n\; t\; a\}$, together with
  `isGreatest_admissibleLength`, `exists_isAdmissibleSeq_erdos648G`, `erdos648G_le`,
  `erdos648G_mono`, small exact values and lower bounds (`erdos648G_zero`, `erdos648G_one`,
  `erdos648G_two`, `erdos648G_four`, `three_le_erdos648G_eight`), and `erdos648G_eq_sSup_two_le`.

## Source correspondence

- `main.tex` (`arXiv:2503.22691`), opening problem formulation:
  `IsAdmissibleSeq` and `erdos648G`, along with elementary structural properties and small values.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_22691

/-- An admissible sequence of length `t` bounded by `n`: positive strictly increasing integers
$0 < a_0 < a_1 < \dots < a_{t-1} \le n$ whose greatest prime factors strictly decrease,
$P(a_{i+1}) < P(a_i)$. -/
def IsAdmissibleSeq (n t : ℕ) (a : Fin t → ℕ) : Prop :=
  (∀ i : Fin t, 0 < a i) ∧ StrictMono a ∧ (∀ i : Fin t, a i ≤ n) ∧
    (∀ (i : ℕ) (hi : i + 1 < t),
      (a ⟨i + 1, hi⟩).greatestPrimeFactor <
        (a ⟨i, Nat.lt_of_succ_lt hi⟩).greatestPrimeFactor)

/-- Definitional unfolding of `IsAdmissibleSeq`. -/
theorem isAdmissibleSeq_def (n t : ℕ) (a : Fin t → ℕ) :
    IsAdmissibleSeq n t a =
      ((∀ i : Fin t, 0 < a i) ∧ StrictMono a ∧ (∀ i : Fin t, a i ≤ n) ∧
        (∀ (i : ℕ) (hi : i + 1 < t),
          (a ⟨i + 1, hi⟩).greatestPrimeFactor <
            (a ⟨i, Nat.lt_of_succ_lt hi⟩).greatestPrimeFactor)) :=
  rfl

/-- Characterization of `IsAdmissibleSeq` by its four defining conditions. -/
@[simp, grind =]
theorem isAdmissibleSeq_iff {n t : ℕ} {a : Fin t → ℕ} :
    IsAdmissibleSeq n t a ↔
      (∀ i : Fin t, 0 < a i) ∧ StrictMono a ∧ (∀ i : Fin t, a i ≤ n) ∧
        (∀ (i : ℕ) (hi : i + 1 < t),
          (a ⟨i + 1, hi⟩).greatestPrimeFactor <
            (a ⟨i, Nat.lt_of_succ_lt hi⟩).greatestPrimeFactor) :=
  Iff.rfl

/-- Every term of an admissible sequence is positive. -/
theorem IsAdmissibleSeq.pos {n t : ℕ} {a : Fin t → ℕ}
    (h : IsAdmissibleSeq n t a) (i : Fin t) : 0 < a i :=
  h.1 i

/-- An admissible sequence is strictly increasing. -/
theorem IsAdmissibleSeq.strictMono {n t : ℕ} {a : Fin t → ℕ}
    (h : IsAdmissibleSeq n t a) : StrictMono a :=
  h.2.1

/-- Every term of an admissible sequence bounded by `n` is at most `n`. -/
theorem IsAdmissibleSeq.le {n t : ℕ} {a : Fin t → ℕ}
    (h : IsAdmissibleSeq n t a) (i : Fin t) : a i ≤ n :=
  h.2.2.1 i

/-- The greatest prime factors along an admissible sequence are strictly decreasing. -/
theorem IsAdmissibleSeq.greatestPrimeFactor_strictAnti {n t : ℕ} {a : Fin t → ℕ}
    (h : IsAdmissibleSeq n t a) : StrictAnti fun i ↦ (a i).greatestPrimeFactor := by
  match t, a, h with
  | 0, _, _ => exact fun i ↦ Fin.elim0 i
  | _ + 1, _, h => exact Fin.strictAnti_iff_succ_lt.mpr fun i ↦ h.2.2.2 i.1 i.succ.isLt

/-- Characterization of `IsAdmissibleSeq` using `StrictAnti` on `greatestPrimeFactor`. -/
theorem isAdmissibleSeq_iff_strictAnti {n t : ℕ} {a : Fin t → ℕ} :
    IsAdmissibleSeq n t a ↔
      (∀ i : Fin t, 0 < a i) ∧ StrictMono a ∧ (∀ i : Fin t, a i ≤ n) ∧
        StrictAnti fun i ↦ (a i).greatestPrimeFactor := by
  refine ⟨fun h ↦ ⟨h.pos, h.strictMono, h.le, h.greatestPrimeFactor_strictAnti⟩, ?_⟩
  rintro ⟨hpos, hmono, hle, hanti⟩
  exact ⟨hpos, hmono, hle, fun i hi ↦ hanti (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))⟩

/-- Every non-final term of an admissible sequence is at least $2$. -/
theorem IsAdmissibleSeq.two_le_of_lt_last {n t : ℕ} {a : Fin t → ℕ}
    (h : IsAdmissibleSeq n t a) {i : Fin t} (hi : i.1 + 1 < t) : 2 ≤ a i := by
  have hlt_a : a i < a ⟨i.1 + 1, hi⟩ := h.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
  have hpos_i : 0 < a i := h.pos i
  have h2_succ : 2 ≤ a ⟨i.1 + 1, hi⟩ := by omega
  have hpr_succ : (a ⟨i.1 + 1, hi⟩).greatestPrimeFactor.Prime :=
    Nat.greatestPrimeFactor_prime h2_succ
  have hlt_gpf : (a ⟨i.1 + 1, hi⟩).greatestPrimeFactor < (a i).greatestPrimeFactor :=
    h.2.2.2 i.1 hi
  have hne0 : (a i).greatestPrimeFactor ≠ 0 := by have h2 := hpr_succ.two_le; omega
  by_contra! hlt2
  have ha1 : a i = 1 := by omega
  simp [ha1] at hne0

/-- In any admissible sequence of length at least $2$, every term is at least $2$. -/
theorem IsAdmissibleSeq.two_le_of_two_le {n t : ℕ} {a : Fin t → ℕ}
    (h : IsAdmissibleSeq n t a) (ht : 2 ≤ t) (i : Fin t) : 2 ≤ a i := by
  by_cases hi : i.1 + 1 < t
  · exact h.two_le_of_lt_last hi
  · have hi_pos : 0 < i.1 := by omega
    have hlt : (⟨0, by omega⟩ : Fin t) < i := Fin.mk_lt_mk.mpr hi_pos
    have h0 : 0 < a ⟨0, by omega⟩ := h.pos _
    have hlt_a := h.strictMono hlt
    omega

/-- In any admissible sequence of length at least $2$, every term has prime greatest prime
factor. -/
theorem IsAdmissibleSeq.greatestPrimeFactor_prime_of_two_le {n t : ℕ} {a : Fin t → ℕ}
    (h : IsAdmissibleSeq n t a) (ht : 2 ≤ t) (i : Fin t) :
    (a i).greatestPrimeFactor.Prime :=
  Nat.greatestPrimeFactor_prime (h.two_le_of_two_le ht i)

/-- In any admissible sequence of length at least $2$, every greatest prime factor divides the
corresponding term. -/
theorem IsAdmissibleSeq.greatestPrimeFactor_dvd_of_two_le {n t : ℕ} {a : Fin t → ℕ}
    (h : IsAdmissibleSeq n t a) (ht : 2 ≤ t) (i : Fin t) :
    (a i).greatestPrimeFactor ∣ a i :=
  Nat.greatestPrimeFactor_dvd (h.two_le_of_two_le ht i)

/-- Monotonicity of `IsAdmissibleSeq` in the upper bound `n`. -/
theorem IsAdmissibleSeq.mono {n m t : ℕ} {a : Fin t → ℕ}
    (hnm : n ≤ m) (h : IsAdmissibleSeq n t a) : IsAdmissibleSeq m t a :=
  ⟨h.pos, h.strictMono, fun i ↦ (h.le i).trans hnm, h.2.2.2⟩

/-- The length of any admissible sequence bounded by `n` is at most `n`. -/
theorem IsAdmissibleSeq.length_le {n t : ℕ} {a : Fin t → ℕ}
    (h : IsAdmissibleSeq n t a) : t ≤ n := by
  have hsub : Finset.univ.image a ⊆ Finset.Icc 1 n := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Icc.mpr ⟨h.pos i, h.le i⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ h.strictMono.injective, Finset.card_univ,
    Fintype.card_fin, Nat.card_Icc] at hcard
  omega

/-- Any admissible sequence of length at least $2$ bounded by `n` has length at most $\pi(n)$. -/
theorem IsAdmissibleSeq.length_le_primeCounting_of_two_le {n t : ℕ} {a : Fin t → ℕ}
    (h : IsAdmissibleSeq n t a) (ht : 2 ≤ t) : t ≤ Nat.primeCounting n := by
  let f : Fin t → ℕ := fun i ↦ (a i).greatestPrimeFactor
  have hsub : Finset.univ.image f ⊆ Nat.primesLE n := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    have h2 : 2 ≤ a i := h.two_le_of_two_le ht i
    have hpr : (a i).greatestPrimeFactor.Prime := Nat.greatestPrimeFactor_prime h2
    have hle : (a i).greatestPrimeFactor ≤ n :=
      (Nat.le_of_dvd (h.pos i) (Nat.greatestPrimeFactor_dvd h2)).trans (h.le i)
    exact Nat.mem_primesLE.mpr ⟨hle, hpr⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ h.greatestPrimeFactor_strictAnti.injective,
    Finset.card_univ, Fintype.card_fin, Nat.primesLE_card_eq_primeCounting] at hcard
  exact hcard

/-- Any admissible sequence bounded by `n` has length at most $\pi(n) + 1$. -/
theorem IsAdmissibleSeq.length_le_succ_primeCounting {n t : ℕ} {a : Fin t → ℕ}
    (h : IsAdmissibleSeq n t a) : t ≤ Nat.primeCounting n + 1 := by
  by_cases ht : 2 ≤ t
  · exact (h.length_le_primeCounting_of_two_le ht).trans (Nat.le_succ _)
  · omega

/-- The extremal length $g(n)$ of an admissible sequence bounded by $n$. -/
noncomputable def erdos648G (n : ℕ) : ℕ :=
  sSup {t : ℕ | ∃ a : Fin t → ℕ, IsAdmissibleSeq n t a}

/-- Definitional unfolding of `erdos648G`. -/
theorem erdos648G_def (n : ℕ) :
    erdos648G n = sSup {t : ℕ | ∃ a : Fin t → ℕ, IsAdmissibleSeq n t a} :=
  rfl

/-- The set of lengths of admissible sequences bounded by `n` is bounded above by `n`. -/
theorem bddAbove_admissibleLength (n : ℕ) :
    BddAbove {t : ℕ | ∃ a : Fin t → ℕ, IsAdmissibleSeq n t a} :=
  ⟨n, fun _ ⟨_, h⟩ ↦ h.length_le⟩

/-- The set of lengths of admissible sequences bounded by `n` is nonempty (witnessed by $t = 0$). -/
theorem admissibleLength_nonempty (n : ℕ) :
    {t : ℕ | ∃ a : Fin t → ℕ, IsAdmissibleSeq n t a}.Nonempty :=
  ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
    fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩

/-- `erdos648G n` is the greatest length of an admissible sequence bounded by `n`. -/
theorem isGreatest_admissibleLength (n : ℕ) :
    IsGreatest {t : ℕ | ∃ a : Fin t → ℕ, IsAdmissibleSeq n t a} (erdos648G n) :=
  ⟨Nat.sSup_mem (admissibleLength_nonempty n) (bddAbove_admissibleLength n),
    fun _ ht ↦ le_csSup (bddAbove_admissibleLength n) ht⟩

/-- Every admissible sequence bounded by `n` has length at most `erdos648G n`. -/
theorem le_erdos648G_of_isAdmissibleSeq {n t : ℕ} {a : Fin t → ℕ}
    (h : IsAdmissibleSeq n t a) : t ≤ erdos648G n :=
  le_csSup (bddAbove_admissibleLength n) ⟨a, h⟩

/-- There exists an admissible sequence bounded by `n` attaining length `erdos648G n`. -/
theorem exists_isAdmissibleSeq_erdos648G (n : ℕ) :
    ∃ a : Fin (erdos648G n) → ℕ, IsAdmissibleSeq n (erdos648G n) a :=
  (isGreatest_admissibleLength n).1

/-- Upper bound `erdos648G n ≤ n`. -/
theorem erdos648G_le (n : ℕ) : erdos648G n ≤ n := by
  obtain ⟨a, ha⟩ := exists_isAdmissibleSeq_erdos648G n
  exact ha.length_le

/-- Monotonicity of `erdos648G`. -/
theorem erdos648G_mono : Monotone erdos648G := by
  intro n m hnm
  obtain ⟨a, ha⟩ := exists_isAdmissibleSeq_erdos648G n
  exact le_erdos648G_of_isAdmissibleSeq (ha.mono hnm)

/-- `erdos648G 0 = 0`. -/
theorem erdos648G_zero : erdos648G 0 = 0 :=
  Nat.eq_zero_of_le_zero (erdos648G_le 0)

/-- For every `n ≥ 1`, `1 ≤ erdos648G n`. -/
theorem one_le_erdos648G {n : ℕ} (hn : 1 ≤ n) : 1 ≤ erdos648G n := by
  refine le_erdos648G_of_isAdmissibleSeq (a := fun _ ↦ 1) ?_
  exact ⟨fun _ ↦ Nat.zero_lt_one, fun i j hij ↦ by omega, fun _ ↦ hn, fun _ hi ↦ by omega⟩

/-- `erdos648G 1 = 1`. -/
theorem erdos648G_one : erdos648G 1 = 1 :=
  le_antisymm (erdos648G_le 1) (one_le_erdos648G le_rfl)

/-- `erdos648G 2 = 1`. -/
theorem erdos648G_two : erdos648G 2 = 1 := by
  refine le_antisymm ?_ (one_le_erdos648G (by decide))
  by_contra! hgt
  obtain ⟨a, ha⟩ := exists_isAdmissibleSeq_erdos648G 2
  have hle := ha.length_le_primeCounting_of_two_le hgt
  have hpi : Nat.primeCounting 2 = 1 := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    decide
  omega

/-- `erdos648G 4 = 2`, attained by the sequence `(3, 4)` with $P(3) = 3 > 2 = P(4)$. -/
theorem erdos648G_four : erdos648G 4 = 2 := by
  refine le_antisymm ?_ ?_
  · by_cases h2 : 2 ≤ erdos648G 4
    · obtain ⟨a, ha⟩ := exists_isAdmissibleSeq_erdos648G 4
      have hle := ha.length_le_primeCounting_of_two_le h2
      have hpi : Nat.primeCounting 4 = 2 := by
        rw [← Nat.primesLE_card_eq_primeCounting]
        decide
      omega
    · omega
  · refine le_erdos648G_of_isAdmissibleSeq (a := ![3, 4]) ?_
    have hp3 : (3 : ℕ).greatestPrimeFactor = 3 := Nat.prime_three.greatestPrimeFactor
    have hp4 : (4 : ℕ).greatestPrimeFactor = 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, Nat.greatestPrimeFactor_pow (by decide)]
      exact Nat.prime_two.greatestPrimeFactor
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact Fin.forall_fin_two.mpr ⟨by decide, by decide⟩
    · exact Fin.strictMono_iff_lt_succ.mpr (by decide)
    · exact Fin.forall_fin_two.mpr ⟨by decide, by decide⟩
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      simp [hp3, hp4]

private lemma greatestPrimeFactor_six : (6 : ℕ).greatestPrimeFactor = 3 := by
  rw [Nat.greatestPrimeFactor_eq_iff (by decide)]
  refine ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_three, ⟨2, rfl⟩, by decide⟩, fun q hq ↦ ?_⟩
  obtain ⟨hqp, hdvd, _⟩ := Nat.mem_primeFactors.mp hq
  rcases hqp.dvd_mul.mp (show q ∣ 2 * 3 from hdvd) with hq2 | hq3
  · exact (Nat.le_of_dvd (by decide) hq2).trans (by decide)
  · exact Nat.le_of_dvd (by decide) hq3

/-- `3 ≤ erdos648G 8`, witnessed by `(5, 6, 8)` with $P(5) = 5 > P(6) = 3 > P(8) = 2$. -/
theorem three_le_erdos648G_eight : 3 ≤ erdos648G 8 := by
  refine le_erdos648G_of_isAdmissibleSeq (a := ![5, 6, 8]) ?_
  have hp5 : (5 : ℕ).greatestPrimeFactor = 5 := Nat.prime_five.greatestPrimeFactor
  have hp8 : (8 : ℕ).greatestPrimeFactor = 2 := by
    rw [show (8 : ℕ) = 2 ^ 3 by decide, Nat.greatestPrimeFactor_pow (by decide)]
    exact Nat.prime_two.greatestPrimeFactor
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · exact Fin.strictMono_iff_lt_succ.mpr (by decide)
  · decide
  · intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · simp [hp5, greatestPrimeFactor_six]
    · simp [greatestPrimeFactor_six, hp8]

/-- For `n ≥ 2`, `erdos648G n` is unchanged by requiring all terms of the sequence to satisfy
$2 \le a_i$. -/
theorem erdos648G_eq_sSup_two_le {n : ℕ} (hn : 2 ≤ n) :
    erdos648G n =
      sSup {t : ℕ | ∃ a : Fin t → ℕ, (∀ i, 2 ≤ a i) ∧ IsAdmissibleSeq n t a} := by
  rw [erdos648G_def]
  congr 1
  ext t
  constructor
  · rintro ⟨a, ha⟩
    rcases lt_trichotomy t 1 with ht0 | rfl | ht2
    · have ht0' : t = 0 := by omega
      subst ht0'
      exact ⟨a, fun i ↦ Fin.elim0 i, ha⟩
    · refine ⟨fun _ ↦ 2, fun _ ↦ le_rfl, ?_⟩
      exact ⟨fun _ ↦ Nat.zero_lt_two, fun i j hij ↦ by omega, fun _ ↦ hn, fun _ hi ↦ by omega⟩
    · exact ⟨a, ha.two_le_of_two_le (by omega), ha⟩
  · exact fun ⟨a, ha⟩ ↦ ⟨a, ha.2⟩

end Papers.arxiv_2503_22691
