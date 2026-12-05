module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cindy Li, David Offner, Iris Ye, "Minimum
   packing density for sets of four integers", arXiv:2501.01571,
   https://arxiv.org/abs/2501.01571. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01571.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Periodic and Forward-Periodic Densities (`arXiv:2501.01571`)

This module formalizes the density formulas for periodic subsets of $\mathbb{Z}$ and the
asymptotic interval density limit for $a$-forward-periodic subsets of $\mathbb{Z}$ from
`arXiv:2501.01571`. All results are proved under standard Lean axioms using the public APIs from
`Papers.arxiv_2501_01571.Defs`.

## Main declarations

- `ncard_inter_Ico_eq_of_periodic`: translation invariance of $|A \cap [c, c + p)|$ for
  $p$-periodic subsets $A \subseteq \mathbb{Z}$.
- `intervalDensity_periodic_eq`: equality of interval densities $d(A, c, c + p) = d(A, a, a + p)$
  for $p$-periodic sets.
- `hasDensity_of_periodic`: every $p$-periodic set $A \subseteq \mathbb{Z}$ has asymptotic
  density $d(A) = d(A, a, a + p)$.
- `hasDensity_seven_multiples`: $d(\{7n : n \in \mathbb{Z}\}) = 1 / 7$.
- `tendsto_intervalDensity_zero_int_of_isForwardPeriodic`,
  `tendsto_intervalDensity_zero_of_isForwardPeriodic`: if $A$ is $a$-forward-periodic with period
  $b - a > 0$, then $\lim_{n \to \infty} d(A, 0, n) = d(A, a, b)$.

## Source correspondence

- `main.tex`, Section 1 (Introduction): density of $7\mathbb{Z}$
  (`L106`).
- `main.tex`, Section 3: periodic set density
  (`L206-211`) and Lemma `\label{Ainf_FP2}` (`L256-272`).
-/

public section

namespace Papers.arxiv_2501_01571

open Filter Set
open scoped Topology

/-! ### Interval cardinality splitting and bounds -/

section IntervalCard

/-- The cardinality of `A ∩ Set.Ico a b` is at most `(b - a).toNat`. -/
theorem ncard_inter_Ico_le (A : Set ℤ) (a b : ℤ) :
    (A ∩ Set.Ico a b).ncard ≤ (b - a).toNat := by
  have hfin : (Set.Ico a b).Finite := Set.finite_Ico a b
  calc (A ∩ Set.Ico a b).ncard
      ≤ (Set.Ico a b).ncard := Set.ncard_le_ncard Set.inter_subset_right hfin
    _ = ((Finset.Ico a b : Finset ℤ) : Set ℤ).ncard := by
      congr 1; ext x; simp
    _ = (Finset.Ico a b).card := Set.ncard_coe_finset _
    _ = (b - a).toNat := Int.card_Ico a b

/-- Splitting the cardinality of `A ∩ Set.Ico a c` at an intermediate point `b`. -/
theorem ncard_inter_Ico_split (A : Set ℤ) {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    (A ∩ Set.Ico a c).ncard = (A ∩ Set.Ico a b).ncard + (A ∩ Set.Ico b c).ncard := by
  have hunion : A ∩ Set.Ico a c = (A ∩ Set.Ico a b) ∪ (A ∩ Set.Ico b c) := by
    ext x
    by_cases hx : x ∈ A <;> simp only [hx, Set.mem_inter_iff, Set.mem_Ico, Set.mem_union,
      true_and, false_and, false_or]
    omega
  have hdisj : Disjoint (A ∩ Set.Ico a b) (A ∩ Set.Ico b c) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [Set.mem_inter_iff, Set.mem_Ico] at hx1 hx2
    omega
  rw [hunion]
  exact Set.ncard_union_eq hdisj
    ((Set.finite_Ico a b).subset Set.inter_subset_right)
    ((Set.finite_Ico b c).subset Set.inter_subset_right)

end IntervalCard

/-! ### Periodic set density -/

section PeriodicDensity

private theorem mod_shift_mem_iff {A : Set ℤ} {p : ℤ} (hper : Function.Periodic (· ∈ A) p)
    (a x : ℤ) : a + (x - a) % p ∈ A ↔ x ∈ A := by
  have hsum : a + (x - a) % p + ((x - a) / p) * p = x := by
    have hdiv := Int.emod_add_ediv_mul (x - a) p
    linarith
  have hper' := (hper.int_mul ((x - a) / p)) (a + (x - a) % p)
  simp only [Int.cast_id] at hper'
  rw [hsum] at hper'
  exact (eq_iff_iff.mp hper').symm

private theorem mod_shift_roundtrip {p : ℤ} {c x : ℤ} (hxc : x ∈ Set.Ico c (c + p))
    (a : ℤ) : c + (a + (x - a) % p - c) % p = x := by
  have hmem : 0 ≤ x - c ∧ x - c < p := by
    simp only [Set.mem_Ico] at hxc
    omega
  have hdiff : a + (x - a) % p - c = (x - c) + (-((x - a) / p)) * p := by
    have hdiv := Int.emod_add_ediv_mul (x - a) p
    linarith
  rw [hdiff, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hmem.1 hmem.2]
  ring

/-- For a $p$-periodic set $A \subseteq \mathbb{Z}$ with $p > 0$, any two half-open intervals of
length $p$ contain the same number of elements of $A$. -/
theorem ncard_inter_Ico_eq_of_periodic {A : Set ℤ} {p : ℤ} (hp : 0 < p)
    (hper : Function.Periodic (· ∈ A) p) (a c : ℤ) :
    (A ∩ Set.Ico c (c + p)).ncard = (A ∩ Set.Ico a (a + p)).ncard := by
  refine Set.ncard_congr (fun x _ ↦ a + (x - a) % p) ?_ ?_ ?_
  · rintro x ⟨hxA, hxI⟩
    refine ⟨(mod_shift_mem_iff hper a x).mpr hxA, ?_⟩
    simp only [Set.mem_Ico]
    exact ⟨by linarith [Int.emod_nonneg (x - a) hp.ne'],
      by linarith [Int.emod_lt_of_pos (x - a) hp]⟩
  · rintro x₁ x₂ ⟨_, hx₁⟩ ⟨_, hx₂⟩ heq
    have h1 := mod_shift_roundtrip hx₁ a
    have h2 := mod_shift_roundtrip hx₂ a
    rw [heq] at h1
    exact h1.symm.trans h2
  · rintro y ⟨hyA, hyI⟩
    refine ⟨c + (y - c) % p, ⟨(mod_shift_mem_iff hper c y).mpr hyA, ?_⟩, ?_⟩
    · simp only [Set.mem_Ico]
      exact ⟨by linarith [Int.emod_nonneg (y - c) hp.ne'],
        by linarith [Int.emod_lt_of_pos (y - c) hp]⟩
    · exact mod_shift_roundtrip hyI c

/-- For a $p$-periodic set $A \subseteq \mathbb{Z}$ with $p > 0$, the interval density over any
interval of length $p$ is invariant under translation. -/
theorem intervalDensity_periodic_eq {A : Set ℤ} {p : ℤ} (hp : 0 < p)
    (hper : Function.Periodic (· ∈ A) p) (a c : ℤ) :
    intervalDensity A c (c + p) = intervalDensity A a (a + p) := by
  rw [intervalDensity_def, intervalDensity_def, ncard_inter_Ico_eq_of_periodic hp hper a c]
  have hlen : c + p - c = a + p - a := by ring
  rw [hlen]

/-- Counting elements of a $p$-periodic set over $q$ consecutive blocks of length $p$. -/
theorem ncard_inter_Ico_add_nat_mul_eq_of_periodic {A : Set ℤ} {p : ℤ} (hp : 0 < p)
    (hper : Function.Periodic (· ∈ A) p) (a b : ℤ) (q : ℕ) :
    (A ∩ Set.Ico b (b + (q : ℤ) * p)).ncard = q * (A ∩ Set.Ico a (a + p)).ncard := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : b ≤ b + (q : ℤ) * p := by nlinarith
    have h2 : b + (q : ℤ) * p ≤ b + ((q + 1 : ℕ) : ℤ) * p := by
      push_cast
      linarith
    rw [ncard_inter_Ico_split A h1 h2, ih,
      show b + ((q + 1 : ℕ) : ℤ) * p = (b + (q : ℤ) * p) + p by push_cast; ring,
      ncard_inter_Ico_eq_of_periodic hp hper a (b + (q : ℤ) * p)]
    ring

/-- Every $p$-periodic subset $A \subseteq \mathbb{Z}$ with $p > 0$ has asymptotic density equal
to $d(A, a, a + p)$ for any $a \in \mathbb{Z}$. -/
theorem hasDensity_of_periodic {A : Set ℤ} {p : ℤ} (hp : 0 < p)
    (hper : Function.Periodic (· ∈ A) p) (a : ℤ) :
    HasDensity A (intervalDensity A a (a + p)) := by
  refine hasDensity_iff_tendsto.mpr ?_
  set m : ℕ := p.toNat
  have hm_coe : (m : ℤ) = p := Int.toNat_of_nonneg hp.le
  have hm_pos : 0 < m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  set c : ℕ := (A ∩ Set.Ico a (a + p)).ncard
  have hdens : intervalDensity A a (a + p) = (c : ℝ) / (m : ℝ) := by
    rw [intervalDensity_def]
    have hp_coe : ((a + p - a : ℤ) : ℝ) = (m : ℝ) := by
      rw [show a + p - a = p by ring, ← hm_coe]
      norm_cast
    rw [hp_coe]
  rw [hdens]
  have hlow : ∀ n : ℕ,
      (c : ℝ) / (m : ℝ) - (c : ℝ) / (2 * (n : ℝ) + 1) ≤ symmIntervalRatio A n := by
    intro n
    set L : ℕ := 2 * n + 1
    set q : ℕ := L / m
    set r : ℕ := L % m
    have hdiv : q * m + r = L := by rw [mul_comm]; exact Nat.div_add_mod L m
    have hr : r < m := Nat.mod_lt L hm_pos
    have hIcc : Set.Icc (-(n : ℤ)) (n : ℤ) = Set.Ico (-(n : ℤ)) (-(n : ℤ) + (L : ℤ)) := by
      ext x
      simp only [Set.mem_Icc, Set.mem_Ico]
      push_cast [L]
      omega
    have h1 : -(n : ℤ) ≤ -(n : ℤ) + (q : ℤ) * p := by nlinarith
    have h2 : -(n : ℤ) + (q : ℤ) * p ≤ -(n : ℤ) + (L : ℤ) := by
      have hqm : (q : ℤ) * p ≤ (L : ℤ) := by
        rw [← hm_coe]
        exact_mod_cast show q * m ≤ L by omega
      linarith
    have hcard_ge : q * c ≤ (A ∩ Set.Icc (-(n : ℤ)) (n : ℤ)).ncard := by
      rw [hIcc, ncard_inter_Ico_split A h1 h2,
        ncard_inter_Ico_add_nat_mul_eq_of_periodic hp hper a (-(n : ℤ)) q]
      exact Nat.le_add_right _ _
    have hL_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
    have hL_coe : (L : ℝ) = 2 * (n : ℝ) + 1 := by push_cast [L]; ring
    have hqmR : (q : ℝ) * (m : ℝ) + (r : ℝ) = 2 * (n : ℝ) + 1 := by
      rw [← hL_coe]
      exact_mod_cast hdiv
    have hrR : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hr.le
    have hcardR : (q : ℝ) * (c : ℝ) ≤ ((A ∩ Set.Icc (-(n : ℤ)) (n : ℤ)).ncard : ℝ) := by
      exact_mod_cast hcard_ge
    have hnum : (2 * (n : ℝ) + 1 - (m : ℝ)) * (c : ℝ) ≤
        ((A ∩ Set.Icc (-(n : ℤ)) (n : ℤ)).ncard : ℝ) * (m : ℝ) := by
      nlinarith
    calc (c : ℝ) / (m : ℝ) - (c : ℝ) / (2 * (n : ℝ) + 1)
        = ((2 * (n : ℝ) + 1 - (m : ℝ)) * (c : ℝ)) / ((m : ℝ) * (2 * (n : ℝ) + 1)) := by
          field_simp
      _ ≤ (((A ∩ Set.Icc (-(n : ℤ)) (n : ℤ)).ncard : ℝ) * (m : ℝ)) /
            ((m : ℝ) * (2 * (n : ℝ) + 1)) := by
          exact div_le_div_of_nonneg_right hnum (by positivity)
      _ = symmIntervalRatio A n := by
          rw [symmIntervalRatio_def]
          field_simp
  have hupp : ∀ n : ℕ,
      symmIntervalRatio A n ≤ (c : ℝ) / (m : ℝ) + (m : ℝ) / (2 * (n : ℝ) + 1) := by
    intro n
    set L : ℕ := 2 * n + 1
    set q : ℕ := L / m
    set r : ℕ := L % m
    have hdiv : q * m + r = L := by rw [mul_comm]; exact Nat.div_add_mod L m
    have hr : r < m := Nat.mod_lt L hm_pos
    have hIcc : Set.Icc (-(n : ℤ)) (n : ℤ) = Set.Ico (-(n : ℤ)) (-(n : ℤ) + (L : ℤ)) := by
      ext x
      simp only [Set.mem_Icc, Set.mem_Ico]
      push_cast [L]
      omega
    have h1 : -(n : ℤ) ≤ -(n : ℤ) + (q : ℤ) * p := by nlinarith
    have h2 : -(n : ℤ) + (q : ℤ) * p ≤ -(n : ℤ) + (L : ℤ) := by
      have hqm : (q : ℤ) * p ≤ (L : ℤ) := by
        rw [← hm_coe]
        exact_mod_cast show q * m ≤ L by omega
      linarith
    have hrem : (A ∩ Set.Ico (-(n : ℤ) + (q : ℤ) * p) (-(n : ℤ) + (L : ℤ))).ncard ≤ m := by
      refine (ncard_inter_Ico_le A _ _).trans ?_
      have hdivZ : (q : ℤ) * p + (r : ℤ) = (L : ℤ) := by
        rw [← hm_coe]
        exact_mod_cast hdiv
      have hsub : (-(n : ℤ) + (L : ℤ) - (-(n : ℤ) + (q : ℤ) * p)).toNat = r := by
        have h' : -(n : ℤ) + (L : ℤ) - (-(n : ℤ) + (q : ℤ) * p) = (r : ℤ) := by linarith
        rw [h', Int.toNat_natCast]
      rw [hsub]
      exact hr.le
    have hcard_le : (A ∩ Set.Icc (-(n : ℤ)) (n : ℤ)).ncard ≤ q * c + m := by
      rw [hIcc, ncard_inter_Ico_split A h1 h2,
        ncard_inter_Ico_add_nat_mul_eq_of_periodic hp hper a (-(n : ℤ)) q]
      exact Nat.add_le_add_left hrem _
    have hL_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
    have hL_coe : (L : ℝ) = 2 * (n : ℝ) + 1 := by push_cast [L]; ring
    have hqmR : (q : ℝ) * (m : ℝ) + (r : ℝ) = 2 * (n : ℝ) + 1 := by
      rw [← hL_coe]
      exact_mod_cast hdiv
    have hcardR : ((A ∩ Set.Icc (-(n : ℤ)) (n : ℤ)).ncard : ℝ) ≤ (q : ℝ) * (c : ℝ) + (m : ℝ) := by
      exact_mod_cast hcard_le
    have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hnum : ((A ∩ Set.Icc (-(n : ℤ)) (n : ℤ)).ncard : ℝ) * (m : ℝ) ≤
        (2 * (n : ℝ) + 1) * (c : ℝ) + (m : ℝ) * (m : ℝ) := by
      nlinarith
    calc symmIntervalRatio A n
        = (((A ∩ Set.Icc (-(n : ℤ)) (n : ℤ)).ncard : ℝ) * (m : ℝ)) /
            ((m : ℝ) * (2 * (n : ℝ) + 1)) := by
          rw [symmIntervalRatio_def]
          field_simp
      _ ≤ ((2 * (n : ℝ) + 1) * (c : ℝ) + (m : ℝ) * (m : ℝ)) / ((m : ℝ) * (2 * (n : ℝ) + 1)) := by
          exact div_le_div_of_nonneg_right hnum (by positivity)
      _ = (c : ℝ) / (m : ℝ) + (m : ℝ) / (2 * (n : ℝ) + 1) := by
          field_simp
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) := by
    refine tendsto_inv_atTop_zero.comp ?_
    exact Filter.tendsto_atTop_mono (fun n : ℕ ↦ by linarith)
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht_low : Filter.Tendsto (fun n : ℕ ↦ (c : ℝ) / (m : ℝ) - (c : ℝ) / (2 * (n : ℝ) + 1))
      Filter.atTop (nhds ((c : ℝ) / (m : ℝ))) := by
    have hmul := (tendsto_const_nhds (x := (c : ℝ))).mul hinv
    simpa [div_eq_mul_inv] using tendsto_const_nhds.sub hmul
  have ht_upp : Filter.Tendsto (fun n : ℕ ↦ (c : ℝ) / (m : ℝ) + (m : ℝ) / (2 * (n : ℝ) + 1))
      Filter.atTop (nhds ((c : ℝ) / (m : ℝ))) := by
    have hmul := (tendsto_const_nhds (x := (m : ℝ))).mul hinv
    simpa [div_eq_mul_inv] using tendsto_const_nhds.add hmul
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht_low ht_upp hlow hupp

/-- The set of multiples of $7$ in $\mathbb{Z}$ has asymptotic density $1/7$. -/
theorem hasDensity_seven_multiples :
    HasDensity {x : ℤ | ∃ n : ℤ, 7 * n = x} ((1 : ℝ) / 7) := by
  set S : Set ℤ := {x : ℤ | ∃ n : ℤ, 7 * n = x}
  have hper : Function.Periodic (· ∈ S) 7 := by
    intro x
    apply propext
    simp only [S, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n - 1, by omega⟩
    · rintro ⟨n, hn⟩
      exact ⟨n + 1, by omega⟩
  have hdens := hasDensity_of_periodic (by decide : (0 : ℤ) < 7) hper 0
  have hinter : S ∩ Set.Ico 0 (0 + 7) = {0} := by
    ext x
    simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨n, rfl⟩, h0, h7⟩
      omega
    · rintro rfl
      exact ⟨⟨0, by norm_num⟩, by norm_num, by norm_num⟩
  have hval : intervalDensity S 0 (0 + 7) = (1 : ℝ) / 7 := by
    rw [intervalDensity_def, hinter, Set.ncard_singleton]
    norm_num
  rwa [hval] at hdens

end PeriodicDensity

/-! ### Forward-periodic interval density limit -/

section ForwardPeriodicLimit

/-- Shifting a length-$p$ interval forward by $j \cdot p$ preserves the intersection cardinality
with an $a$-forward-periodic set of period $p$. -/
theorem ncard_inter_Ico_shift_of_isForwardPeriodic {A : Set ℤ} {a p : ℤ}
    (hfp : IsForwardPeriodic A a p) (j : ℕ) :
    (A ∩ Set.Ico (a + (j : ℤ) * p) (a + ((j + 1 : ℕ) : ℤ) * p)).ncard =
      (A ∩ Set.Ico a (a + p)).ncard := by
  symm
  refine Set.ncard_congr (fun x _ ↦ x + (j : ℤ) * p) ?_ ?_ ?_
  · rintro x ⟨hxA, hxI⟩
    simp only [Set.mem_Ico] at hxI
    refine ⟨?_, ?_⟩
    · have hmem := hfp.add_nat_mul_mem_iff (i := x - a) (by omega) j
      rw [show a + (x - a) + (j : ℤ) * p = x + (j : ℤ) * p by ring,
        show a + (x - a) = x by ring] at hmem
      exact hmem.mpr hxA
    · simp only [Set.mem_Ico]
      push_cast
      constructor <;> linarith
  · rintro x₁ x₂ _ _ heq
    linarith
  · rintro y ⟨hyA, hyI⟩
    simp only [Set.mem_Ico] at hyI
    refine ⟨y - (j : ℤ) * p, ⟨?_, ?_⟩, by ring⟩
    · have hmem := hfp.add_nat_mul_mem_iff (i := y - (j : ℤ) * p - a) (by omega) j
      rw [show a + (y - (j : ℤ) * p - a) + (j : ℤ) * p = y by ring,
        show a + (y - (j : ℤ) * p - a) = y - (j : ℤ) * p by ring] at hmem
      exact hmem.mp hyA
    · simp only [Set.mem_Ico]
      push_cast at hyI
      constructor <;> linarith

/-- Counting elements of an $a$-forward-periodic set over $q$ consecutive blocks starting at
$a + k \cdot p$. -/
theorem ncard_inter_Ico_add_nat_mul_of_isForwardPeriodic {A : Set ℤ} {a p : ℤ}
    (hfp : IsForwardPeriodic A a p) (k q : ℕ) :
    (A ∩ Set.Ico (a + (k : ℤ) * p) (a + ((k + q : ℕ) : ℤ) * p)).ncard =
      q * (A ∩ Set.Ico a (a + p)).ncard := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hp := hfp.pos
    have h1 : a + (k : ℤ) * p ≤ a + ((k + q : ℕ) : ℤ) * p := by
      push_cast
      nlinarith
    have h2 : a + ((k + q : ℕ) : ℤ) * p ≤ a + ((k + (q + 1) : ℕ) : ℤ) * p := by
      push_cast
      linarith
    rw [ncard_inter_Ico_split A h1 h2, ih,
      show k + (q + 1) = (k + q) + 1 by ring,
      ncard_inter_Ico_shift_of_isForwardPeriodic hfp (k + q)]
    ring

/-- If $A \subseteq \mathbb{Z}$ is $a$-forward-periodic with period $b - a > 0$, then
$\lim_{n \to \infty} d(A, 0, n) = d(A, a, b)$ as $n \to \infty$ over $\mathbb{Z}$. -/
theorem tendsto_intervalDensity_zero_int_of_isForwardPeriodic {A : Set ℤ} {a b : ℤ}
    (hab : a < b) (hfp : IsForwardPeriodic A a (b - a)) :
    Filter.Tendsto (fun n : ℤ ↦ intervalDensity A 0 n)
      Filter.atTop (nhds (intervalDensity A a b)) := by
  set p : ℤ := b - a
  have hp : 0 < p := by omega
  set m : ℕ := p.toNat
  have hm_coe : (m : ℤ) = p := Int.toNat_of_nonneg hp.le
  have hm_pos : 0 < m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  set k₀ : ℕ := (-a).toNat
  set a₀ : ℤ := a + (k₀ : ℤ) * p
  have ha₀_nonneg : 0 ≤ a₀ := by
    by_cases ha : 0 ≤ a
    · have hk0 : k₀ = 0 := by omega
      simp [a₀, hk0, ha]
    · have hk0 : (k₀ : ℤ) = -a := by omega
      have h1 : (1 : ℤ) ≤ p := by omega
      dsimp [a₀]
      rw [hk0]
      nlinarith
  set c : ℕ := (A ∩ Set.Ico a b).ncard
  have hba : a + p = b := by dsimp [p]; ring
  have hdens : intervalDensity A a b = (c : ℝ) / (m : ℝ) := by
    rw [intervalDensity_def]
    have hp_coe : ((b - a : ℤ) : ℝ) = (m : ℝ) := by
      rw [show (b - a : ℤ) = p by rfl, ← hm_coe]
      norm_cast
    rw [hp_coe]
  rw [hdens]
  have hlow : ∀ᶠ n : ℤ in Filter.atTop,
      (c : ℝ) / (m : ℝ) - (((a₀ : ℝ) + (m : ℝ)) * (c : ℝ) / (m : ℝ)) / (n : ℝ) ≤
        intervalDensity A 0 n := by
    filter_upwards [Filter.eventually_ge_atTop (a₀ + 1)] with n hn
    have hn_pos : 0 < n := by omega
    have hnR : (0 : ℝ) < (n : ℝ) := Int.cast_pos.mpr hn_pos
    set q : ℕ := ((n - a₀) / p).toNat
    set r : ℤ := (n - a₀) % p
    have hq_nonneg : 0 ≤ (n - a₀) / p := Int.ediv_nonneg (by omega) hp.le
    have hq_coe : (q : ℤ) = (n - a₀) / p := Int.toNat_of_nonneg hq_nonneg
    have hdiv : (q : ℤ) * p + r = n - a₀ := by
      have h := Int.mul_ediv_add_emod (n - a₀) p
      rw [hq_coe]
      linarith
    have hr_nonneg : 0 ≤ r := Int.emod_nonneg (n - a₀) hp.ne'
    have hr_lt : r < p := Int.emod_lt_of_pos (n - a₀) hp
    have h1 : 0 ≤ a₀ := ha₀_nonneg
    have h2 : a₀ ≤ a₀ + (q : ℤ) * p := by nlinarith
    have h3 : a₀ + (q : ℤ) * p ≤ n := by linarith
    have hmid : a₀ + (q : ℤ) * p = a + ((k₀ + q : ℕ) : ℤ) * p := by
      dsimp [a₀]
      ring
    have hcard_ge : q * c ≤ (A ∩ Set.Ico 0 n).ncard := by
      rw [ncard_inter_Ico_split A h1 (h2.trans h3), ncard_inter_Ico_split A h2 h3]
      have hblock : (A ∩ Set.Ico a₀ (a₀ + (q : ℤ) * p)).ncard = q * c := by
        rw [hmid]
        dsimp [a₀]
        simpa [c, hba] using ncard_inter_Ico_add_nat_mul_of_isForwardPeriodic hfp k₀ q
      omega
    have hcardR : (q : ℝ) * (c : ℝ) ≤ ((A ∩ Set.Ico 0 n).ncard : ℝ) := by
      exact_mod_cast hcard_ge
    have hdivR : (q : ℝ) * (m : ℝ) + (r : ℝ) = (n : ℝ) - (a₀ : ℝ) := by
      rw [← hm_coe] at hdiv
      exact_mod_cast hdiv
    have hrR : (r : ℝ) ≤ (m : ℝ) := by
      rw [← hm_coe] at hr_lt
      exact_mod_cast hr_lt.le
    have hnum : ((n : ℝ) - (a₀ : ℝ) - (m : ℝ)) * (c : ℝ) ≤
        ((A ∩ Set.Ico 0 n).ncard : ℝ) * (m : ℝ) := by
      nlinarith
    calc (c : ℝ) / (m : ℝ) - (((a₀ : ℝ) + (m : ℝ)) * (c : ℝ) / (m : ℝ)) / (n : ℝ)
        = (((n : ℝ) - (a₀ : ℝ) - (m : ℝ)) * (c : ℝ)) / ((m : ℝ) * (n : ℝ)) := by
          field_simp
          ring
      _ ≤ (((A ∩ Set.Ico 0 n).ncard : ℝ) * (m : ℝ)) / ((m : ℝ) * (n : ℝ)) := by
          exact div_le_div_of_nonneg_right hnum (by positivity)
      _ = intervalDensity A 0 n := by
          rw [intervalDensity_def]
          have hsub0 : ((n - 0 : ℤ) : ℝ) = (n : ℝ) := by simp
          rw [hsub0]
          field_simp
  have hupp : ∀ᶠ n : ℤ in Filter.atTop,
      intervalDensity A 0 n ≤ (c : ℝ) / (m : ℝ) + ((a₀ : ℝ) + (m : ℝ)) / (n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (a₀ + 1)] with n hn
    have hn_pos : 0 < n := by omega
    have hnR : (0 : ℝ) < (n : ℝ) := Int.cast_pos.mpr hn_pos
    set q : ℕ := ((n - a₀) / p).toNat
    set r : ℤ := (n - a₀) % p
    have hq_nonneg : 0 ≤ (n - a₀) / p := Int.ediv_nonneg (by omega) hp.le
    have hq_coe : (q : ℤ) = (n - a₀) / p := Int.toNat_of_nonneg hq_nonneg
    have hdiv : (q : ℤ) * p + r = n - a₀ := by
      have h := Int.mul_ediv_add_emod (n - a₀) p
      rw [hq_coe]
      linarith
    have hr_nonneg : 0 ≤ r := Int.emod_nonneg (n - a₀) hp.ne'
    have hr_lt : r < p := Int.emod_lt_of_pos (n - a₀) hp
    have h1 : 0 ≤ a₀ := ha₀_nonneg
    have h2 : a₀ ≤ a₀ + (q : ℤ) * p := by nlinarith
    have h3 : a₀ + (q : ℤ) * p ≤ n := by linarith
    have hmid : a₀ + (q : ℤ) * p = a + ((k₀ + q : ℕ) : ℤ) * p := by
      dsimp [a₀]
      ring
    have hhead : (A ∩ Set.Ico 0 a₀).ncard ≤ a₀.toNat := by
      simpa using ncard_inter_Ico_le A 0 a₀
    have htail : (A ∩ Set.Ico (a₀ + (q : ℤ) * p) n).ncard ≤ m := by
      refine (ncard_inter_Ico_le A _ _).trans ?_
      have hsub : n - (a₀ + (q : ℤ) * p) = r := by linarith
      rw [hsub]
      omega
    have hblock : (A ∩ Set.Ico a₀ (a₀ + (q : ℤ) * p)).ncard = q * c := by
      rw [hmid]
      dsimp [a₀]
      simpa [c, hba] using ncard_inter_Ico_add_nat_mul_of_isForwardPeriodic hfp k₀ q
    have hcard_le : (A ∩ Set.Ico 0 n).ncard ≤ a₀.toNat + q * c + m := by
      rw [ncard_inter_Ico_split A h1 (h2.trans h3), ncard_inter_Ico_split A h2 h3, hblock]
      omega
    have ha₀_coe : (a₀.toNat : ℝ) = (a₀ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg ha₀_nonneg
    have hcardR : ((A ∩ Set.Ico 0 n).ncard : ℝ) ≤ (a₀ : ℝ) + (q : ℝ) * (c : ℝ) + (m : ℝ) := by
      have h' : ((A ∩ Set.Ico 0 n).ncard : ℝ) ≤ ((a₀.toNat + q * c + m : ℕ) : ℝ) :=
        Nat.cast_le.mpr hcard_le
      push_cast at h'
      rwa [ha₀_coe] at h'
    have hdivR : (q : ℝ) * (m : ℝ) + (r : ℝ) = (n : ℝ) - (a₀ : ℝ) := by
      rw [← hm_coe] at hdiv
      exact_mod_cast hdiv
    have hrR_nonneg : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_nonneg
    have ha₀R_nonneg : (0 : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast ha₀_nonneg
    have hnum : ((A ∩ Set.Ico 0 n).ncard : ℝ) * (m : ℝ) ≤
        (n : ℝ) * (c : ℝ) + ((a₀ : ℝ) + (m : ℝ)) * (m : ℝ) := by
      nlinarith
    calc intervalDensity A 0 n
        = (((A ∩ Set.Ico 0 n).ncard : ℝ) * (m : ℝ)) / ((m : ℝ) * (n : ℝ)) := by
          rw [intervalDensity_def]
          have hsub0 : ((n - 0 : ℤ) : ℝ) = (n : ℝ) := by simp
          rw [hsub0]
          field_simp
      _ ≤ ((n : ℝ) * (c : ℝ) + ((a₀ : ℝ) + (m : ℝ)) * (m : ℝ)) / ((m : ℝ) * (n : ℝ)) := by
          exact div_le_div_of_nonneg_right hnum (by positivity)
      _ = (c : ℝ) / (m : ℝ) + ((a₀ : ℝ) + (m : ℝ)) / (n : ℝ) := by
          field_simp
  have hinv : Filter.Tendsto (fun n : ℤ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_intCast_atTop_atTop (R := ℝ))
  have ht_low : Filter.Tendsto
      (fun n : ℤ ↦ (c : ℝ) / (m : ℝ) - (((a₀ : ℝ) + (m : ℝ)) * (c : ℝ) / (m : ℝ)) / (n : ℝ))
      Filter.atTop (nhds ((c : ℝ) / (m : ℝ))) := by
    have hmul := (tendsto_const_nhds (x := ((a₀ : ℝ) + (m : ℝ)) * (c : ℝ) / (m : ℝ))).mul hinv
    simpa [div_eq_mul_inv] using tendsto_const_nhds.sub hmul
  have ht_upp : Filter.Tendsto
      (fun n : ℤ ↦ (c : ℝ) / (m : ℝ) + ((a₀ : ℝ) + (m : ℝ)) / (n : ℝ))
      Filter.atTop (nhds ((c : ℝ) / (m : ℝ))) := by
    have hmul := (tendsto_const_nhds (x := (a₀ : ℝ) + (m : ℝ))).mul hinv
    simpa [div_eq_mul_inv] using tendsto_const_nhds.add hmul
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_low ht_upp hlow hupp

/-- If $A \subseteq \mathbb{Z}$ is $a$-forward-periodic with period $b - a > 0$, then
$\lim_{n \to \infty} d(A, 0, n) = d(A, a, b)$ as $n \to \infty$ over $\mathbb{N}$. -/
theorem tendsto_intervalDensity_zero_of_isForwardPeriodic {A : Set ℤ} {a b : ℤ}
    (hab : a < b) (hfp : IsForwardPeriodic A a (b - a)) :
    Filter.Tendsto (fun n : ℕ ↦ intervalDensity A 0 (n : ℤ))
      Filter.atTop (nhds (intervalDensity A a b)) :=
  (tendsto_intervalDensity_zero_int_of_isForwardPeriodic hab hfp).comp
    (tendsto_natCast_atTop_atTop (R := ℤ))

end ForwardPeriodicLimit

end Papers.arxiv_2501_01571
