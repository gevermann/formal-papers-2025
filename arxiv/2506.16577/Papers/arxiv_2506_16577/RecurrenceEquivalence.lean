module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Heinrich Mora, Noah A. Rosenberg, "An
   nth-cousin mating model and the n-anacci numbers", arXiv:2506.16577 (v1),
   https://arxiv.org/abs/2506.16577v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16577.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Equivalence of the Pedigree and Modified $n$-anacci Recurrences

This module formalizes Section 3 and the structural consequences of Section 2 of Elisa Heinrich
Mora and Noah A. Rosenberg, *An $n$th-cousin mating model and the $n$-anacci numbers*
(`arXiv:2506.16577v1`), under standard Lean axioms.

We prove Proposition 1, establishing that for every shared-ancestor
depth $g \ge 2$ and every generation $t \ge 0$, Lachance's two-term pedigree recurrence
$A_t = 2 A_{t-1} - A_{t-g}$ coincides with the inhomogeneous $n$-anacci-like recurrence
$B_t = (\sum_{i=1}^{g-1} B_{t-i}) + 2$, and extend this equality to all $g \in \mathbb{N}$. As
consequences, we establish positivity, monotonicity, strict monotonicity for $g \ge 2$, the exact
generation threshold $t \ge g + 1$ at which inbreeding strictly reduces distinct ancestor counts
below $2^t$, the natural-number lift `ancestorsNat`, the first-cousin linear closed form
$A_t = 2t$, Corollary 2 expressing the second-cousin sequence ($g = 3$) as $A_t = 2 f_{t+2} - 2$
in terms of `Nat.fib`, the general homogeneous order-$n$ shift law for $(n - 1) A_{t+1} + 2$, and
concrete verification of Table 1 at generation $t = 10$.

## Main declarations

* `Papers.arxiv_2506_16577.ancestors_add_one_eq`,
  `Papers.arxiv_2506_16577.modifiedNacci_add_one_eq`,
  `Papers.arxiv_2506_16577.ancestors_eq_modifiedNacci`,
  `Papers.arxiv_2506_16577.ancestors_eq_modifiedNacci_all`: base-case evaluations at
  $t = g + 1$ and full equivalence $A_t = B_t$.
* `Papers.arxiv_2506_16577.ancestors_self_eq_sum_add_two`,
  `Papers.arxiv_2506_16577.ancestors_eq_sum_add_two_of_ge`: unified inhomogeneous recurrence
  $A_t = (\sum_{i=1}^{g-1} A_{t-i}) + 2$ valid across the entire range $t \ge g$ for $g \ge 1$.
* `Papers.arxiv_2506_16577.one_le_ancestors`, `Papers.arxiv_2506_16577.ancestors_pos`,
  `Papers.arxiv_2506_16577.two_le_ancestors`, `Papers.arxiv_2506_16577.ancestorsNat`,
  `Papers.arxiv_2506_16577.ancestors_mono`, `Papers.arxiv_2506_16577.ancestors_strictMono`,
  `Papers.arxiv_2506_16577.ancestors_le_two_pow`,
  `Papers.arxiv_2506_16577.ancestors_lt_two_pow_iff`: positivity, natural-number lift,
  monotonicity, and exact inbreeding duplication threshold $t \ge g + 1$.
* `Papers.arxiv_2506_16577.ancestors_two_eq_two_mul`,
  `Papers.arxiv_2506_16577.ancestors_three_eq_two_mul_fib_sub_two`,
  `Papers.arxiv_2506_16577.ancestorsNat_three_eq_two_mul_fib_sub_two`,
  `Papers.arxiv_2506_16577.ancestors_three_zero_ne_two_mul_fib_sub_two`: first-cousin linear
  growth $A_t = 2t$ and second-cousin Fibonacci formula $A_t = 2 f_{t+2} - 2$ for $t \ge 1$.
* `Papers.arxiv_2506_16577.shifted_ancestors_homog_rec`,
  `Papers.arxiv_2506_16577.table1_generation_ten`: homogeneous order-$n$ $n$-anacci recurrence
  for the affine shift $(n - 1) A_{t+1} + 2$ and generation-$10$ pedigree counts.

## Source correspondence

* Section 1, Section 2.1, Section 2.2, and Figure 2:
  `one_le_ancestors`, `ancestors_pos`, `two_le_ancestors`, `ancestorsNat`, `ancestorsNat_def`,
  `natCast_ancestorsNat`, `ancestorsNat_pos`, `ancestorsNat_of_le`,
  `ancestorsNat_sub_le_two_mul`, `ancestorsNat_of_gt`, `ancestors_mono`, `ancestors_strictMono`,
  `ancestors_strictMonoOn`, `ancestors_le_two_pow`, `ancestors_lt_two_pow_iff`.
* Section 3, Proposition 1 and equation (5): `ancestors_add_one_eq`, `modifiedNacci_add_one_eq`,
  `ancestors_eq_modifiedNacci`, `ancestors_eq_modifiedNacci_all`,
  `ancestors_self_eq_sum_add_two`, `ancestors_eq_sum_add_two_of_ge`.
* Section 3, Corollary 2, Table 1, and Section 6:
  `ancestors_two_eq_two_mul`, `ancestors_three_eq_two_mul_fib_sub_two`, `one_le_fib_add_two`,
  `ancestorsNat_three_eq_two_mul_fib_sub_two`, `ancestors_three_zero_ne_two_mul_fib_sub_two`,
  `shifted_ancestors_homog_rec`, `table1_generation_ten`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_16577

/-! ### 1. Equivalence of $A_t$ and $B_t$ -/

private lemma sum_Ico_two_pow_add_two {g : ℕ} (hg : 1 ≤ g) :
    (∑ j ∈ Finset.Ico 1 g, (2 : ℤ) ^ j) + 2 = (2 : ℤ) ^ g := by
  induction g with
  | zero => omega
  | succ g ih =>
    rcases eq_zero_or_pos g with rfl | hg'
    · simp
    · rw [Finset.sum_Ico_succ_top hg', add_right_comm, ih hg', pow_succ]
      ring

private lemma insert_one_Icc_two (m : ℕ) (hm : 1 ≤ m) :
    insert 1 (Finset.Icc 2 m) = Finset.Icc 1 m := by
  ext k
  simp only [Finset.mem_insert, Finset.mem_Icc]
  omega

private lemma insert_right_Icc_two {g : ℕ} (hg : 2 ≤ g) :
    insert g (Finset.Icc 2 (g - 1)) = Finset.Icc 2 g := by
  ext k
  simp only [Finset.mem_insert, Finset.mem_Icc]
  omega

/-- At the first post-duplication generation `t = g + 1` (`g ≥ 2`), the pedigree recurrence yields
`ancestors g (g + 1) = 2 * (2 ^ g - 1)`. -/
theorem ancestors_add_one_eq {g : ℕ} (hg : 2 ≤ g) :
    ancestors g (g + 1) = 2 * ((2 : ℤ) ^ g - 1) := by
  rw [ancestors_of_gt (by omega) (by omega), Nat.add_sub_cancel, show g + 1 - g = 1 by omega,
    ancestors_of_le le_rfl, ancestors_one (by omega)]
  ring

/-- At `t = g + 1` (`g ≥ 2`), the modified $n$-anacci recurrence yields
`modifiedNacci g (g + 1) = 2 * (2 ^ g - 1)`. -/
theorem modifiedNacci_add_one_eq {g : ℕ} (hg : 2 ≤ g) :
    modifiedNacci g (g + 1) = 2 * ((2 : ℤ) ^ g - 1) := by
  rw [modifiedNacci_of_gt (by omega) (by omega)]
  have hbij : (∑ i ∈ Finset.Icc 1 (g - 1), modifiedNacci g (g + 1 - i)) =
      ∑ j ∈ Finset.Ico 2 (g + 1), (2 : ℤ) ^ j := by
    refine Finset.sum_bij (fun i _ ↦ g + 1 - i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Icc] at hi
      rw [Finset.mem_Ico]
      omega
    · intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.mem_Icc] at hi₁ hi₂
      omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      refine ⟨g + 1 - j, ?_, ?_⟩
      · rw [Finset.mem_Icc]
        omega
      · omega
    · intro i hi
      rw [Finset.mem_Icc] at hi
      exact modifiedNacci_of_le (by omega)
  rw [hbij]
  have hsplit : ∑ j ∈ Finset.Ico 1 (g + 1), (2 : ℤ) ^ j =
      (2 : ℤ) ^ 1 + ∑ j ∈ Finset.Ico 2 (g + 1), (2 : ℤ) ^ j := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  have htot := sum_Ico_two_pow_add_two (show 1 ≤ g + 1 by omega)
  rw [hsplit, pow_one, pow_succ] at htot
  linarith

/-- For every `g ≥ 2` and every generation `t`, the pedigree ancestor count `ancestors g t` equals
the modified $n$-anacci sequence `modifiedNacci g t`. -/
theorem ancestors_eq_modifiedNacci {g : ℕ} (hg : 2 ≤ g) (t : ℕ) :
    ancestors g t = modifiedNacci g t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases le_or_gt t g with htg | hgt
    · rw [ancestors_of_le htg, modifiedNacci_of_le htg]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | hgt1
      · rw [ancestors_add_one_eq hg, modifiedNacci_add_one_eq hg]
      · set x := t - g - 1
        have hx : 1 ≤ x := by omega
        have ht_eq : t = g + x + 1 := by omega
        rw [ht_eq]
        have hA_step : ancestors g (g + x + 1) =
            2 * ((∑ j ∈ Finset.Icc 1 (g - 1), ancestors g (x + j)) + 2) -
              ancestors g (x + 1) := by
          rw [ancestors_of_gt (by omega) (by omega), Nat.add_sub_cancel,
            show g + x + 1 - g = x + 1 by omega, ih (g + x) (by omega),
            modifiedNacci_of_gt (by omega) (by omega)]
          have hsumA : (∑ i ∈ Finset.Icc 1 (g - 1), modifiedNacci g (g + x - i)) =
              ∑ j ∈ Finset.Icc 1 (g - 1), ancestors g (x + j) := by
            refine Finset.sum_bij (fun i _ ↦ g - i) ?_ ?_ ?_ ?_
            · intro i hi
              rw [Finset.mem_Icc] at hi ⊢
              omega
            · intro i₁ hi₁ i₂ hi₂ heq
              rw [Finset.mem_Icc] at hi₁ hi₂
              omega
            · intro j hj
              rw [Finset.mem_Icc] at hj
              refine ⟨g - j, ?_, ?_⟩
              · rw [Finset.mem_Icc]
                omega
              · omega
            · intro i hi
              rw [Finset.mem_Icc] at hi
              rw [← ih (g + x - i) (by omega)]
              congr 1
              omega
          rw [hsumA]
        have hB_step : modifiedNacci g (g + x + 1) =
            (∑ j ∈ Finset.Icc 2 g, ancestors g (x + j)) + 2 := by
          rw [modifiedNacci_of_gt (by omega) (by omega)]
          have hsumB : (∑ i ∈ Finset.Icc 1 (g - 1), modifiedNacci g (g + x + 1 - i)) =
              ∑ j ∈ Finset.Icc 2 g, ancestors g (x + j) := by
            refine Finset.sum_bij (fun i _ ↦ g + 1 - i) ?_ ?_ ?_ ?_
            · intro i hi
              rw [Finset.mem_Icc] at hi ⊢
              omega
            · intro i₁ hi₁ i₂ hi₂ heq
              rw [Finset.mem_Icc] at hi₁ hi₂
              omega
            · intro j hj
              rw [Finset.mem_Icc] at hj
              refine ⟨g + 1 - j, ?_, ?_⟩
              · rw [Finset.mem_Icc]
                omega
              · omega
            · intro i hi
              rw [Finset.mem_Icc] at hi
              rw [← ih (g + x + 1 - i) (by omega)]
              congr 1
              omega
          rw [hsumB]
        have h1_not_mem : 1 ∉ Finset.Icc 2 (g - 1) := by simp
        have hg_not_mem : g ∉ Finset.Icc 2 (g - 1) := by
          rw [Finset.mem_Icc]
          omega
        have hsplit1 : (∑ j ∈ Finset.Icc 1 (g - 1), ancestors g (x + j)) =
            ancestors g (x + 1) + ∑ j ∈ Finset.Icc 2 (g - 1), ancestors g (x + j) := by
          rw [← insert_one_Icc_two (g - 1) (by omega), Finset.sum_insert h1_not_mem]
        have hsplit2 : (∑ j ∈ Finset.Icc 2 g, ancestors g (x + j)) =
            ancestors g (x + g) + ∑ j ∈ Finset.Icc 2 (g - 1), ancestors g (x + j) := by
          rw [← insert_right_Icc_two hg, Finset.sum_insert hg_not_mem]
        have hlast : ((∑ j ∈ Finset.Icc 1 (g - 1), ancestors g (x + j)) + 2) -
            ancestors g (x + g) = 0 := by
          have hsum_last : (∑ j ∈ Finset.Icc 1 (g - 1), ancestors g (x + j)) =
              ∑ i ∈ Finset.Icc 1 (g - 1), modifiedNacci g (x + g - i) := by
            refine Finset.sum_bij (fun j _ ↦ g - j) ?_ ?_ ?_ ?_
            · intro j hj
              rw [Finset.mem_Icc] at hj ⊢
              omega
            · intro j₁ hj₁ j₂ hj₂ heq
              rw [Finset.mem_Icc] at hj₁ hj₂
              omega
            · intro i hi
              rw [Finset.mem_Icc] at hi
              refine ⟨g - i, ?_, ?_⟩
              · rw [Finset.mem_Icc]
                omega
              · omega
            · intro j hj
              rw [Finset.mem_Icc] at hj
              rw [ih (x + j) (by omega)]
              congr 1
              omega
          rw [hsum_last, ih (x + g) (by omega),
            ← modifiedNacci_of_gt (by omega) (show g < x + g by omega), sub_self]
        have hdiff : ancestors g (g + x + 1) - modifiedNacci g (g + x + 1) =
            ((∑ j ∈ Finset.Icc 1 (g - 1), ancestors g (x + j)) + 2) - ancestors g (x + g) := by
          rw [hA_step, hB_step, hsplit1, hsplit2]
          ring
        rw [hlast] at hdiff
        exact sub_eq_zero.mp hdiff

/-- Unconditional equality `ancestors g t = modifiedNacci g t` across all `g, t : ℕ`, including
the degenerate `g = 0` and sib-mating `g = 1` regimes. -/
theorem ancestors_eq_modifiedNacci_all (g t : ℕ) :
    ancestors g t = modifiedNacci g t := by
  rcases eq_zero_or_pos g with rfl | hg0
  · rw [ancestors_zero_left, modifiedNacci_zero_left]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hg0) with rfl | hg2
    · rcases eq_zero_or_pos t with rfl | ht
      · rw [ancestors_zero, modifiedNacci_zero]
      · rw [ancestors_eq_two_of_one ht, modifiedNacci_one_of_pos ht]
    · exact ancestors_eq_modifiedNacci hg2 t

/-- At the boundary generation `t = g` (`g ≥ 1`), `ancestors g g` already satisfies the
inhomogeneous sum identity `ancestors g g = (∑ i ∈ Finset.Icc 1 (g - 1), ancestors g (g - i)) + 2`.
-/
theorem ancestors_self_eq_sum_add_two {g : ℕ} (hg : 1 ≤ g) :
    ancestors g g = (∑ i ∈ Finset.Icc 1 (g - 1), ancestors g (g - i)) + 2 := by
  rw [ancestors_of_le le_rfl]
  have hbij : (∑ i ∈ Finset.Icc 1 (g - 1), ancestors g (g - i)) =
      ∑ j ∈ Finset.Ico 1 g, (2 : ℤ) ^ j := by
    refine Finset.sum_bij (fun i _ ↦ g - i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Icc] at hi
      rw [Finset.mem_Ico]
      omega
    · intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.mem_Icc] at hi₁ hi₂
      omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      refine ⟨g - j, ?_, ?_⟩
      · rw [Finset.mem_Icc]
        omega
      · omega
    · intro i hi
      exact ancestors_of_le (by omega)
  rw [hbij, sum_Ico_two_pow_add_two hg]

/-- Unified inhomogeneous recurrence `ancestors g t = (∑ i ∈ Finset.Icc 1 (g - 1), A_{t - i}) + 2`
valid for all `g ≥ 1` and `t ≥ g`. -/
theorem ancestors_eq_sum_add_two_of_ge {g t : ℕ} (hg : 1 ≤ g) (ht : g ≤ t) :
    ancestors g t = (∑ i ∈ Finset.Icc 1 (g - 1), ancestors g (t - i)) + 2 := by
  rcases eq_or_lt_of_le ht with rfl | hgt
  · exact ancestors_self_eq_sum_add_two hg
  · rw [ancestors_eq_modifiedNacci_all, modifiedNacci_of_gt hg hgt]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ancestors_eq_modifiedNacci_all]

/-! ### 2. Positivity, Natural-Number Lift, Monotonicity, and Inbreeding Threshold -/

/-- Every generation has at least one distinct ancestor: `1 ≤ ancestors g t`. -/
theorem one_le_ancestors (g t : ℕ) : 1 ≤ ancestors g t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases eq_zero_or_pos g with rfl | hg
    · rw [ancestors_zero_left]
      exact one_le_pow₀ (by norm_num)
    · rcases le_or_gt t g with htg | hgt
      · rw [ancestors_of_le htg]
        exact one_le_pow₀ (by norm_num)
      · rw [ancestors_eq_sum_add_two_of_ge hg hgt.le]
        have hnonneg : 0 ≤ ∑ i ∈ Finset.Icc 1 (g - 1), ancestors g (t - i) := by
          refine Finset.sum_nonneg fun i hi ↦ ?_
          rw [Finset.mem_Icc] at hi
          have h1 := ih (t - i) (by omega)
          omega
        omega

/-- Strict positivity `0 < ancestors g t` for all `g, t : ℕ`. -/
theorem ancestors_pos (g t : ℕ) : 0 < ancestors g t := by
  have h := one_le_ancestors g t
  omega

/-- Every ancestral generation `t ≥ 1` has at least two distinct ancestors. -/
theorem two_le_ancestors {g t : ℕ} (ht : 1 ≤ t) : 2 ≤ ancestors g t := by
  rcases eq_zero_or_pos g with rfl | hg
  · rw [ancestors_zero_left]
    calc
      (2 : ℤ) = (2 : ℤ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℤ) ^ t := pow_le_pow_right₀ (by norm_num) ht
  · rcases le_or_gt t g with htg | hgt
    · rw [ancestors_of_le htg]
      calc
        (2 : ℤ) = (2 : ℤ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℤ) ^ t := pow_le_pow_right₀ (by norm_num) ht
    · rw [ancestors_eq_sum_add_two_of_ge hg hgt.le]
      have hnonneg : 0 ≤ ∑ i ∈ Finset.Icc 1 (g - 1), ancestors g (t - i) :=
        Finset.sum_nonneg fun i _ ↦ (ancestors_pos g (t - i)).le
      omega

/-- Natural-number lift of the distinct pedigree ancestor count `ancestors g t`. -/
def ancestorsNat (g t : ℕ) : ℕ :=
  (ancestors g t).toNat

/-- Explicit `Int.toNat` formula for `ancestorsNat`. -/
theorem ancestorsNat_def (g t : ℕ) : ancestorsNat g t = (ancestors g t).toNat := by
  rfl

/-- Coercing `ancestorsNat g t` back to `ℤ` recovers `ancestors g t` without loss. -/
@[simp, grind =]
theorem natCast_ancestorsNat (g t : ℕ) : (ancestorsNat g t : ℤ) = ancestors g t := by
  rw [ancestorsNat_def, Int.toNat_of_nonneg (ancestors_pos g t).le]

/-- Strict positivity `0 < ancestorsNat g t` in `ℕ`. -/
theorem ancestorsNat_pos (g t : ℕ) : 0 < ancestorsNat g t := by
  have h := ancestors_pos g t
  rw [← natCast_ancestorsNat] at h
  omega

/-- In generations `t ≤ g`, `ancestorsNat g t = 2 ^ t`. -/
theorem ancestorsNat_of_le {g t : ℕ} (ht : t ≤ g) : ancestorsNat g t = 2 ^ t := by
  have h : (ancestorsNat g t : ℤ) = ((2 ^ t : ℕ) : ℤ) := by
    rw [natCast_ancestorsNat, ancestors_of_le ht, Nat.cast_pow, Nat.cast_ofNat]
  exact Int.ofNat.inj h

/-- Guard inequality `ancestorsNat g (t - g) ≤ 2 * ancestorsNat g (t - 1)` ensuring natural-number
subtraction in the pedigree recurrence never truncates for `1 ≤ g < t`. -/
theorem ancestorsNat_sub_le_two_mul {g t : ℕ} (hg : 1 ≤ g) (ht : g < t) :
    ancestorsNat g (t - g) ≤ 2 * ancestorsNat g (t - 1) := by
  have hpos := ancestors_pos g t
  rw [ancestors_of_gt hg ht, ← natCast_ancestorsNat, ← natCast_ancestorsNat] at hpos
  omega

/-- Natural-number two-term recurrence `ancestorsNat g t = 2 * A_{t - 1} - A_{t - g}` for
`1 ≤ g < t`. -/
theorem ancestorsNat_of_gt {g t : ℕ} (hg : 1 ≤ g) (ht : g < t) :
    ancestorsNat g t = 2 * ancestorsNat g (t - 1) - ancestorsNat g (t - g) := by
  have hle := ancestorsNat_sub_le_two_mul hg ht
  have h : (ancestorsNat g t : ℤ) =
      ((2 * ancestorsNat g (t - 1) - ancestorsNat g (t - g) : ℕ) : ℤ) := by
    rw [natCast_ancestorsNat, ancestors_of_gt hg ht, Int.ofNat_sub hle, Nat.cast_mul,
      Nat.cast_ofNat, natCast_ancestorsNat, natCast_ancestorsNat]
  exact Int.ofNat.inj h

/-- For `g ≥ 2`, the distinct ancestor count strictly increases across every generation:
`StrictMono (ancestors g)`. -/
theorem ancestors_strictMono {g : ℕ} (hg : 2 ≤ g) : StrictMono (ancestors g) := by
  refine strictMono_nat_of_lt_succ fun t ↦ ?_
  rcases le_or_gt (t + 1) g with htg | hgt
  · rw [ancestors_of_le (by omega), ancestors_of_le htg, pow_succ]
    have hpos : 0 < (2 : ℤ) ^ t := pow_pos (by norm_num) t
    omega
  · rw [ancestors_eq_sum_add_two_of_ge (by omega) hgt.le]
    have hmem : 1 ∈ Finset.Icc 1 (g - 1) := by
      rw [Finset.mem_Icc]
      omega
    rw [← Finset.add_sum_erase _ _ hmem, Nat.add_sub_cancel]
    have hnonneg :
        0 ≤ ∑ i ∈ (Finset.Icc 1 (g - 1)).erase 1, ancestors g (t + 1 - i) :=
      Finset.sum_nonneg fun i _ ↦ (ancestors_pos g (t + 1 - i)).le
    omega

/-- Restriction of `ancestors_strictMono` to `Set.Ici 0` for `g ≥ 2`. -/
theorem ancestors_strictMonoOn {g : ℕ} (hg : 2 ≤ g) :
    StrictMonoOn (ancestors g) (Set.Ici 0) :=
  (ancestors_strictMono hg).strictMonoOn _

/-- For every parameter `g : ℕ`, `ancestors g` is nondecreasing with generation `t`. -/
theorem ancestors_mono (g : ℕ) : Monotone (ancestors g) := by
  rcases eq_zero_or_pos g with rfl | hg0
  · intro a b hab
    rw [ancestors_zero_left, ancestors_zero_left]
    exact pow_le_pow_right₀ (by norm_num) hab
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hg0) with rfl | hg2
    · refine monotone_nat_of_le_succ fun t ↦ ?_
      rcases eq_zero_or_pos t with rfl | ht
      · rw [ancestors_zero, ancestors_eq_two_of_one le_rfl]
        norm_num
      · rw [ancestors_eq_two_of_one ht, ancestors_eq_two_of_one (by omega)]
    · exact (ancestors_strictMono hg2).monotone

/-- Distinct inbred ancestor counts never exceed the outbred upper bound `2 ^ t`. -/
theorem ancestors_le_two_pow (g t : ℕ) : ancestors g t ≤ (2 : ℤ) ^ t := by
  induction t with
  | zero =>
    rw [ancestors_zero, pow_zero]
  | succ t ih =>
    rcases eq_zero_or_pos g with rfl | hg
    · rw [ancestors_zero_left]
    · rcases le_or_gt (t + 1) g with htg | hgt
      · rw [ancestors_of_le htg]
      · rw [ancestors_of_gt hg hgt, Nat.add_sub_cancel, pow_succ]
        have h1 := one_le_ancestors g (t + 1 - g)
        omega

/-- For `g ≥ 1`, distinct genealogical ancestors number strictly fewer than `2 ^ t` if and only if
`g + 1 ≤ t`, pinpointing `t = g + 1 = n + 2` as the exact first generation with ancestor
duplication. -/
theorem ancestors_lt_two_pow_iff {g t : ℕ} (hg : 1 ≤ g) :
    ancestors g t < (2 : ℤ) ^ t ↔ g + 1 ≤ t := by
  constructor
  · intro hlt
    by_contra hnot
    have hle : t ≤ g := by omega
    rw [ancestors_of_le hle] at hlt
    exact lt_irrefl _ hlt
  · intro hge
    have ht1 : 1 ≤ t := by omega
    have hrec := ancestors_of_gt hg (show g < t by omega)
    have hprev := ancestors_le_two_pow g (t - 1)
    have hdup := one_le_ancestors g (t - g)
    have hpow : 2 * (2 : ℤ) ^ (t - 1) = (2 : ℤ) ^ t := by
      conv_rhs => rw [← Nat.sub_add_cancel ht1, pow_succ']
    omega

/-! ### 3. First-Cousin Linear Formula ($g = 2$) and Second-Cousin Fibonacci Formula ($g = 3$) -/

/-- Under first-cousin mating (`n = 1`, `g = 2`), `ancestors 2 t = 2 * t` for every `t ≥ 1`. -/
theorem ancestors_two_eq_two_mul {t : ℕ} (ht : 1 ≤ t) : ancestors 2 t = 2 * (t : ℤ) := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases eq_zero_or_pos t with rfl | ht'
    · rw [ancestors_one (by omega)]
      norm_num
    · rw [ancestors_eq_sum_add_two_of_ge (by omega) (show 2 ≤ t + 1 by omega)]
      simp only [Nat.reduceSub, Finset.Icc_self, Finset.sum_singleton, Nat.add_sub_cancel]
      rw [ih ht', Nat.cast_add, Nat.cast_one]
      ring

/-- Under second-cousin mating (`n = 2`, `g = 3`), the ancestor sequence satisfies
`ancestors 3 t = 2 * Nat.fib (t + 2) - 2` for every generation `t ≥ 1`. -/
theorem ancestors_three_eq_two_mul_fib_sub_two {t : ℕ} (ht : 1 ≤ t) :
    ancestors 3 t = 2 * (Nat.fib (t + 2) : ℤ) - 2 := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    match t with
    | 0 => omega
    | 1 =>
      rw [ancestors_one (by omega)]
      decide
    | 2 =>
      rw [ancestors_of_le (by omega)]
      decide
    | 3 =>
      rw [ancestors_of_le le_rfl]
      decide
    | c + 4 =>
      have hrec : ancestors 3 (c + 4) = ancestors 3 (c + 3) + ancestors 3 (c + 2) + 2 := by
        rw [ancestors_eq_modifiedNacci (by omega) (c + 4),
          modifiedNacci_of_gt (by omega) (by omega)]
        have hIcc : Finset.Icc 1 (3 - 1) = ({1, 2} : Finset ℕ) := by decide
        rw [hIcc, Finset.sum_pair (by decide), show c + 4 - 1 = c + 3 by omega,
          show c + 4 - 2 = c + 2 by omega, ← ancestors_eq_modifiedNacci (by omega),
          ← ancestors_eq_modifiedNacci (by omega)]
      rw [hrec, ih (c + 3) (by omega) (by omega), ih (c + 2) (by omega) (by omega)]
      have hfib : Nat.fib (c + 4 + 2) = Nat.fib (c + 2 + 2) + Nat.fib (c + 3 + 2) := by
        simpa [Nat.add_assoc] using Nat.fib_add_two (n := c + 4)
      rw [hfib, Nat.cast_add]
      ring

/-- Positivity guard `1 ≤ Nat.fib (t + 2)` for `t ≥ 1`. -/
theorem one_le_fib_add_two {t : ℕ} (ht : 1 ≤ t) : 1 ≤ Nat.fib (t + 2) := by
  have hmono := Nat.fib_mono (show 1 ≤ t + 2 by omega)
  simpa using hmono

/-- Natural-number formulation of the second-cousin Fibonacci identity:
`ancestorsNat 3 t = 2 * Nat.fib (t + 2) - 2` for `t ≥ 1`. -/
theorem ancestorsNat_three_eq_two_mul_fib_sub_two {t : ℕ} (ht : 1 ≤ t) :
    ancestorsNat 3 t = 2 * Nat.fib (t + 2) - 2 := by
  have hfib := one_le_fib_add_two ht
  have hle : 2 ≤ 2 * Nat.fib (t + 2) := by omega
  have h : (ancestorsNat 3 t : ℤ) = ((2 * Nat.fib (t + 2) - 2 : ℕ) : ℤ) := by
    rw [natCast_ancestorsNat, ancestors_three_eq_two_mul_fib_sub_two ht, Int.ofNat_sub hle,
      Nat.cast_mul, Nat.cast_ofNat]
  exact Int.ofNat.inj h

/-- At `t = 0`, `ancestors 3 0 = 1 ≠ 0 = 2 * Nat.fib 2 - 2`, confirming that the `1 ≤ t`
hypothesis in `ancestors_three_eq_two_mul_fib_sub_two` cannot be dropped. -/
theorem ancestors_three_zero_ne_two_mul_fib_sub_two :
    ancestors 3 0 ≠ 2 * (Nat.fib (0 + 2) : ℤ) - 2 := by
  rw [ancestors_zero]
  decide

/-! ### 4. Homogeneous Shift Law and Generation-10 Pedigree Counts -/

/-- For every cousin degree `n ≥ 2` (`g = n + 1`), the affine-shifted sequence
`t ↦ (n - 1) * ancestors (n + 1) (t + 1) + 2` satisfies the homogeneous order-`n` $n$-anacci
recurrence across all `t : ℕ`. -/
theorem shifted_ancestors_homog_rec {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    ((n - 1 : ℕ) : ℤ) * ancestors (n + 1) (t + 1 + n) + 2 =
      ∑ j ∈ Finset.range n, (((n - 1 : ℕ) : ℤ) * ancestors (n + 1) (t + 1 + j) + 2) := by
  rw [ancestors_eq_sum_add_two_of_ge (by omega) (show n + 1 ≤ t + 1 + n by omega),
    Nat.add_sub_cancel]
  have hbij : (∑ i ∈ Finset.Icc 1 n, ancestors (n + 1) (t + 1 + n - i)) =
      ∑ j ∈ Finset.range n, ancestors (n + 1) (t + 1 + j) := by
    refine Finset.sum_bij (fun i _ ↦ n - i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Icc] at hi
      rw [Finset.mem_range]
      omega
    · intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.mem_Icc] at hi₁ hi₂
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨n - j, ?_, ?_⟩
      · rw [Finset.mem_Icc]
        omega
      · omega
    · intro i hi
      rw [Finset.mem_Icc] at hi
      congr 1
      omega
  rw [hbij, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast]
  ring

/-- Exact generation-`10` pedigree ancestor counts across cousin degrees `n = 0, 1, 2, 3, 4, 5`
(`g = 1, 2, 3, 4, 5, 6`). -/
theorem table1_generation_ten :
    ancestors 1 10 = 2 ∧ ancestors 2 10 = 20 ∧ ancestors 3 10 = 286 ∧
      ancestors 4 10 = 652 ∧ ancestors 5 10 = 864 ∧ ancestors 6 10 = 960 := by
  have hg1 : ancestors 1 10 = 2 := ancestors_eq_two_of_one (by omega)
  have hg2 : ancestors 2 10 = 20 := by
    rw [ancestors_two_eq_two_mul (by omega)]
    norm_num
  have hg3 : ancestors 3 10 = 286 := by
    rw [ancestors_three_eq_two_mul_fib_sub_two (by omega)]
    decide
  have h4_5 : ancestors 4 5 = 30 := by
    rw [ancestors_of_gt (by omega) (by omega), show 5 - 1 = 4 from rfl, show 5 - 4 = 1 from rfl,
      ancestors_of_le le_rfl, ancestors_of_le (by omega)]
    norm_num
  have h4_6 : ancestors 4 6 = 56 := by
    rw [ancestors_of_gt (by omega) (by omega), show 6 - 1 = 5 from rfl, show 6 - 4 = 2 from rfl,
      h4_5, ancestors_of_le (by omega)]
    norm_num
  have h4_7 : ancestors 4 7 = 104 := by
    rw [ancestors_of_gt (by omega) (by omega), show 7 - 1 = 6 from rfl, show 7 - 4 = 3 from rfl,
      h4_6, ancestors_of_le (by omega)]
    norm_num
  have h4_8 : ancestors 4 8 = 192 := by
    rw [ancestors_of_gt (by omega) (by omega), show 8 - 1 = 7 from rfl, show 8 - 4 = 4 from rfl,
      h4_7, ancestors_of_le le_rfl]
    norm_num
  have h4_9 : ancestors 4 9 = 354 := by
    rw [ancestors_of_gt (by omega) (by omega), show 9 - 1 = 8 from rfl, show 9 - 4 = 5 from rfl,
      h4_8, h4_5]
    norm_num
  have hg4 : ancestors 4 10 = 652 := by
    rw [ancestors_of_gt (by omega) (by omega), show 10 - 1 = 9 from rfl,
      show 10 - 4 = 6 from rfl, h4_9, h4_6]
    norm_num
  have h5_6 : ancestors 5 6 = 62 := by
    rw [ancestors_of_gt (by omega) (by omega), show 6 - 1 = 5 from rfl, show 6 - 5 = 1 from rfl,
      ancestors_of_le le_rfl, ancestors_of_le (by omega)]
    norm_num
  have h5_7 : ancestors 5 7 = 120 := by
    rw [ancestors_of_gt (by omega) (by omega), show 7 - 1 = 6 from rfl, show 7 - 5 = 2 from rfl,
      h5_6, ancestors_of_le (by omega)]
    norm_num
  have h5_8 : ancestors 5 8 = 232 := by
    rw [ancestors_of_gt (by omega) (by omega), show 8 - 1 = 7 from rfl, show 8 - 5 = 3 from rfl,
      h5_7, ancestors_of_le (by omega)]
    norm_num
  have h5_9 : ancestors 5 9 = 448 := by
    rw [ancestors_of_gt (by omega) (by omega), show 9 - 1 = 8 from rfl, show 9 - 5 = 4 from rfl,
      h5_8, ancestors_of_le (by omega)]
    norm_num
  have hg5 : ancestors 5 10 = 864 := by
    rw [ancestors_of_gt (by omega) (by omega), show 10 - 1 = 9 from rfl,
      show 10 - 5 = 5 from rfl, h5_9, ancestors_of_le le_rfl]
    norm_num
  have h6_7 : ancestors 6 7 = 126 := by
    rw [ancestors_of_gt (by omega) (by omega), show 7 - 1 = 6 from rfl, show 7 - 6 = 1 from rfl,
      ancestors_of_le le_rfl, ancestors_of_le (by omega)]
    norm_num
  have h6_8 : ancestors 6 8 = 248 := by
    rw [ancestors_of_gt (by omega) (by omega), show 8 - 1 = 7 from rfl, show 8 - 6 = 2 from rfl,
      h6_7, ancestors_of_le (by omega)]
    norm_num
  have h6_9 : ancestors 6 9 = 488 := by
    rw [ancestors_of_gt (by omega) (by omega), show 9 - 1 = 8 from rfl, show 9 - 6 = 3 from rfl,
      h6_8, ancestors_of_le (by omega)]
    norm_num
  have hg6 : ancestors 6 10 = 960 := by
    rw [ancestors_of_gt (by omega) (by omega), show 10 - 1 = 9 from rfl,
      show 10 - 6 = 4 from rfl, h6_9, ancestors_of_le (by omega)]
    norm_num
  exact ⟨hg1, hg2, hg3, hg4, hg5, hg6⟩

end Papers.arxiv_2506_16577
