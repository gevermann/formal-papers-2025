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
public import Papers.arxiv_2501_01571.Density
public import Papers.arxiv_2501_01571.UpperBound
public import Papers.arxiv_2501_01571.GreedyPacking

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Main Theorem and Worked Greedy Examples (`arXiv:2501.01571`)

This module completes the formalization of Cindy Li, David Offner, and Iris Ye,
*Minimum packing density for sets of four integers* (`arXiv:2501.01571`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `inv_ncard_diffSet_le_packingDensity`: $d_p(S) \ge 1 / |\mathrm{diff}(S)|$ for every finite
  nonempty $S \subseteq \mathbb{Z}$ (Corollary `\label{gp_thm}`).
- `le_packingDensity_zero_one_four_six`: $d_p(\{0, 1, 4, 6\}) \ge 1 / 7$ (Corollary
  `\label{lowerbound}`).
- `packingDensity_ge_one_seventh_of_ncard_eq_four`: $d_p(S) \ge 1 / 7$ for every $4$-element
  subset $S \subseteq \mathbb{Z}$ (Main Theorem `\label{main_thm}`, first part).
- `packingDensity_zero_one_four_six`: $d_p(\{0, 1, 4, 6\}) = 1 / 7$ (Main Theorem
  `\label{main_thm}`, second part).
- `main_theorem`: bundled statement of Main Theorem `\label{main_thm}`, including non-vacuity of
  the cardinality-$4$ witness $\{0, 1, 4, 6\}$.
- `greedySeq_zero_one_four_six`, `greedyInfSet_zero_one_four_six`,
  `greedyPeriodicSet_zero_one_four_six`: verification that the greedy packing algorithm on
  $\{0, 1, 4, 6\}$ produces $7\mathbb{Z}$, achieving the optimal density $1 / 7$.
- `greedySeq_zero_four_five_eq`, `greedyInfSet_zero_four_five`,
  `isForwardPeriodic_greedyInfSet_zero_four_five`, `greedyPeriodicSet_zero_four_five`: full
  verification of the worked example $S = \{0, 4, 5\}$.

## Source correspondence

- `main.tex`, Section 1 (Introduction): Main Theorem
  `\label{main_thm}` (`L120-123`).
- `main.tex`, Section 3: worked example
  $S = \{0, 4, 5\}$ (`L204, 212, 282`), Corollary `\label{gp_thm}` (`L314-320`), Corollary
  `\label{lowerbound}` (`L324-333`), greedy remark on $\{0, 1, 4, 6\}$ (`L335`), and proof of
  Main Theorem (`L338-347`).

## Formalization Notes

None (Corollary `\label{gp_thm}` includes the tacit nonemptiness hypothesis `S.Nonempty` so
that $|\mathrm{diff}(S)| \ge 1$ and $1 / |\mathrm{diff}(S)|$ has nonzero denominator).
-/

public section

namespace Papers.arxiv_2501_01571

open Set
open scoped Pointwise

/-! ### Helper for exact greedy-sequence identification -/

section GreedyHelpers

private theorem greedySeq_eq_of_mem_of_notMem {S : Set ℤ} (hS : S.Finite) {i k : ℕ}
    (hlt : ∀ x : ℕ, x < k → (x : ℤ) ∈ (greedyFinset S hS i : Set ℤ) + diffSet S)
    (hk : (k : ℤ) ∉ (greedyFinset S hS i : Set ℤ) + diffSet S) :
    greedySeq S hS i = k := by
  apply le_antisymm
  · by_contra hgt
    exact hk (lt_greedySeq_imp_mem_add_diffSet hS (Nat.lt_of_not_ge hgt))
  · by_contra hlt'
    exact greedySeq_notMem_add_diffSet hS i (hlt _ (Nat.lt_of_not_ge hlt'))

end GreedyHelpers

/-! ### General greedy lower bound and Main Theorem -/

section MainResults

/-- Every finite nonempty set $S \subseteq \mathbb{Z}$ satisfies
$d_p(S) \ge 1 / |\mathrm{diff}(S)|$. -/
theorem inv_ncard_diffSet_le_packingDensity {S : Set ℤ} (hS : S.Finite) (hSne : S.Nonempty) :
    1 / ((diffSet S).ncard : ℝ) ≤ packingDensity S := by
  obtain ⟨A, hpack, d, hdens, hlb⟩ :=
    exists_isPacking_hasDensity_ge_inv_ncard_diffSet hS hSne
  exact le_packingDensity_of_isPacking hpack (hdens.upperDensity_eq ▸ hlb)

/-- Lower bound $d_p(\{0, 1, 4, 6\}) \ge 1 / 7$. -/
theorem le_packingDensity_zero_one_four_six :
    (1 : ℝ) / 7 ≤ packingDensity ({0, 1, 4, 6} : Set ℤ) := by
  have hfin : ({0, 1, 4, 6} : Set ℤ).Finite := Set.toFinite _
  have hne : ({0, 1, 4, 6} : Set ℤ).Nonempty := ⟨0, by simp⟩
  have hcard : (diffSet ({0, 1, 4, 6} : Set ℤ)).ncard = 7 := by
    rw [diffSet_zero_one_four_six]
    have hcoe : (({0, 1, 2, 3, 4, 5, 6} : Finset ℤ) : Set ℤ) =
        ({0, 1, 2, 3, 4, 5, 6} : Set ℤ) := by
      simp
    rw [← hcoe, Set.ncard_coe_finset]
    decide
  have hlb := inv_ncard_diffSet_le_packingDensity hfin hne
  rw [hcard] at hlb
  norm_num at hlb
  exact hlb

/-- For any $4$-element subset $S \subseteq \mathbb{Z}$, $d_p(S) \ge 1 / 7$. -/
theorem packingDensity_ge_one_seventh_of_ncard_eq_four {S : Set ℤ} (hS : S.ncard = 4) :
    (1 : ℝ) / 7 ≤ packingDensity S := by
  have hfin : S.Finite := Set.finite_of_ncard_pos (by omega)
  have hne : S.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have hdiff_pos : 0 < (diffSet S).ncard := ncard_diffSet_pos hfin hne
  have hdiff_le : (diffSet S).ncard ≤ 7 := ncard_diffSet_le_seven_of_ncard_eq_four hS
  have hdiff_posR : (0 : ℝ) < ((diffSet S).ncard : ℝ) := Nat.cast_pos.mpr hdiff_pos
  have hdiff_leR : ((diffSet S).ncard : ℝ) ≤ 7 := by exact_mod_cast hdiff_le
  have hinv : (1 : ℝ) / 7 ≤ 1 / ((diffSet S).ncard : ℝ) :=
    one_div_le_one_div_of_le hdiff_posR hdiff_leR
  exact hinv.trans (inv_ncard_diffSet_le_packingDensity hfin hne)

/-- The set $\{0, 1, 4, 6\}$ has cardinality $4$. -/
theorem ncard_zero_one_four_six : ({0, 1, 4, 6} : Set ℤ).ncard = 4 := by
  have hcoe : (({0, 1, 4, 6} : Finset ℤ) : Set ℤ) = ({0, 1, 4, 6} : Set ℤ) := by
    simp
  rw [← hcoe, Set.ncard_coe_finset]
  decide

/-- The set $\{0, 1, 4, 6\}$ has packing density $1 / 7$. -/
theorem packingDensity_zero_one_four_six :
    packingDensity ({0, 1, 4, 6} : Set ℤ) = 1 / 7 :=
  le_antisymm packingDensity_zero_one_four_six_le le_packingDensity_zero_one_four_six

/-- Main Theorem: every $4$-element subset $S \subseteq \mathbb{Z}$ satisfies $d_p(S) \ge 1 / 7$,
and $\{0, 1, 4, 6\}$ is a $4$-element set achieving $d_p(\{0, 1, 4, 6\}) = 1 / 7$. -/
theorem main_theorem :
    (∀ S : Set ℤ, S.ncard = 4 → (1 : ℝ) / 7 ≤ packingDensity S) ∧
      ({0, 1, 4, 6} : Set ℤ).ncard = 4 ∧
      packingDensity ({0, 1, 4, 6} : Set ℤ) = 1 / 7 :=
  ⟨fun _ hS ↦ packingDensity_ge_one_seventh_of_ncard_eq_four hS,
    ncard_zero_one_four_six, packingDensity_zero_one_four_six⟩

end MainResults

/-! ### Greedy algorithm remarks and worked examples -/

section WorkedExamples

/-- For $S = \{0, 1, 4, 6\}$, the greedy packing sequence satisfies $t_i = 7i$ for all
$i \in \mathbb{N}$. -/
theorem greedySeq_zero_one_four_six (hS : ({0, 1, 4, 6} : Set ℤ).Finite) (i : ℕ) :
    greedySeq ({0, 1, 4, 6} : Set ℤ) hS i = 7 * i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    apply greedySeq_eq_of_mem_of_notMem hS
    · intro x hx
      rw [Set.mem_add]
      let q : ℕ := x / 7
      let r : ℕ := x % 7
      have hq : q < i := Nat.div_lt_of_lt_mul (by linarith)
      have hr : r < 7 := Nat.mod_lt x (by decide)
      have hdiv : 7 * q + r = x := Nat.div_add_mod x 7
      have hq_mem : (7 * (q : ℤ)) ∈ (greedyFinset ({0, 1, 4, 6} : Set ℤ) hS i : Set ℤ) := by
        rw [Finset.mem_coe, mem_greedyFinset_iff_exists hS]
        refine ⟨q, hq, ?_⟩
        rw [ih q hq]
        push_cast
        ring
      have hr_mem : (r : ℤ) ∈ diffSet ({0, 1, 4, 6} : Set ℤ) := by
        rw [diffSet_zero_one_four_six]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        omega
      refine ⟨7 * (q : ℤ), hq_mem, (r : ℤ), hr_mem, ?_⟩
      exact_mod_cast hdiv
    · rw [Set.mem_add]
      rintro ⟨p, hp, d, hd, hpd⟩
      rw [Finset.mem_coe, mem_greedyFinset_iff_exists hS] at hp
      obtain ⟨j, hj, rfl⟩ := hp
      rw [ih j hj] at hpd
      rw [diffSet_zero_one_four_six] at hd
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- For $S = \{0, 1, 4, 6\}$, the limiting greedy set $A_\infty$ consists of the nonnegative
multiples of $7$. -/
theorem greedyInfSet_zero_one_four_six (hS : ({0, 1, 4, 6} : Set ℤ).Finite) :
    greedyInfSet ({0, 1, 4, 6} : Set ℤ) hS = {x : ℤ | ∃ n : ℕ, 7 * (n : ℤ) = x} := by
  ext x
  rw [mem_greedyInfSet_iff_exists]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    rw [greedySeq_zero_one_four_six hS i]
    push_cast
    ring
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    rw [greedySeq_zero_one_four_six hS n]
    push_cast
    ring

/-- For $S = \{0, 1, 4, 6\}$, $A_\infty$ is $0$-forward-periodic with period $7$. -/
theorem isForwardPeriodic_greedyInfSet_zero_one_four_six
    (hS : ({0, 1, 4, 6} : Set ℤ).Finite) :
    IsForwardPeriodic (greedyInfSet ({0, 1, 4, 6} : Set ℤ) hS) 0 7 := by
  rw [isForwardPeriodic_iff]
  refine ⟨by norm_num, fun i hi ↦ ?_⟩
  rw [greedyInfSet_zero_one_four_six hS]
  simp only [Set.mem_ofPred_eq, zero_add]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n + 1, by push_cast; ring⟩
  · rintro ⟨n, hn⟩
    have hn_pos : 1 ≤ n := by omega
    refine ⟨n - 1, ?_⟩
    have hcoe : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    rw [hcoe]
    linarith

/-- For $S = \{0, 1, 4, 6\}$, the periodic greedy set with parameters $(a, b) = (0, 7)$ equals
$7\mathbb{Z}$, which is $S$-packing and achieves density $1 / 7 = d_p(\{0, 1, 4, 6\})$. -/
theorem greedyPeriodicSet_zero_one_four_six (hS : ({0, 1, 4, 6} : Set ℤ).Finite) :
    greedyPeriodicSet ({0, 1, 4, 6} : Set ℤ) hS 0 7 = {x : ℤ | ∃ n : ℤ, 7 * n = x} ∧
      IsPacking ({0, 1, 4, 6} : Set ℤ) (greedyPeriodicSet ({0, 1, 4, 6} : Set ℤ) hS 0 7) ∧
      HasDensity (greedyPeriodicSet ({0, 1, 4, 6} : Set ℤ) hS 0 7) (1 / 7) := by
  have heq : greedyPeriodicSet ({0, 1, 4, 6} : Set ℤ) hS 0 7 = {x : ℤ | ∃ n : ℤ, 7 * n = x} := by
    ext x
    rw [mem_greedyPeriodicSet_iff, greedyInfSet_zero_one_four_six hS]
    simp only [Set.mem_ofPred_eq, zero_add, sub_zero]
    constructor
    · rintro ⟨n, hn⟩
      have hmod0 : x % 7 = 0 := by omega
      exact ⟨x / 7, by omega⟩
    · rintro ⟨n, rfl⟩
      exact ⟨0, by omega⟩
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]
    exact isPacking_zero_one_four_six_seven_multiples
  · rw [heq]
    exact hasDensity_seven_multiples

/-- Closed form for the greedy packing sequence on $S = \{0, 4, 5\}$: $t_{2k} = 8k$ and
$t_{2k+1} = 8k + 2$. -/
theorem greedySeq_zero_four_five_eq (hS : ({0, 4, 5} : Set ℤ).Finite) (i : ℕ) :
    greedySeq ({0, 4, 5} : Set ℤ) hS i = 8 * (i / 2) + 2 * (i % 2) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    apply greedySeq_eq_of_mem_of_notMem hS
    · intro x hx
      rw [Set.mem_add]
      let q : ℕ := x / 8
      let r : ℕ := x % 8
      have hdiv : 8 * q + r = x := Nat.div_add_mod x 8
      have hr : r < 8 := Nat.mod_lt x (by decide)
      have h2q : 2 * q < i := by omega
      by_cases hrc : r = 0 ∨ r = 1 ∨ r = 4 ∨ r = 5
      · have hq_mem :
            ((8 * q : ℕ) : ℤ) ∈ (greedyFinset ({0, 4, 5} : Set ℤ) hS i : Set ℤ) := by
          rw [Finset.mem_coe, mem_greedyFinset_iff_exists hS]
          refine ⟨2 * q, h2q, ?_⟩
          rw [ih (2 * q) h2q]
          push_cast
          omega
        have hr_mem : (r : ℤ) ∈ diffSet ({0, 4, 5} : Set ℤ) := by
          rw [diffSet_zero_four_five]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          omega
        refine ⟨((8 * q : ℕ) : ℤ), hq_mem, (r : ℤ), hr_mem, ?_⟩
        exact_mod_cast hdiv
      · have hr2 : r = 2 ∨ r = 3 ∨ r = 6 ∨ r = 7 := by omega
        have h2q1 : 2 * q + 1 < i := by omega
        have hq_mem :
            ((8 * q + 2 : ℕ) : ℤ) ∈ (greedyFinset ({0, 4, 5} : Set ℤ) hS i : Set ℤ) := by
          rw [Finset.mem_coe, mem_greedyFinset_iff_exists hS]
          refine ⟨2 * q + 1, h2q1, ?_⟩
          rw [ih (2 * q + 1) h2q1]
          push_cast
          omega
        have hd_mem : ((r - 2 : ℕ) : ℤ) ∈ diffSet ({0, 4, 5} : Set ℤ) := by
          rw [diffSet_zero_four_five]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          omega
        refine ⟨((8 * q + 2 : ℕ) : ℤ), hq_mem, ((r - 2 : ℕ) : ℤ), hd_mem, ?_⟩
        push_cast
        omega
    · rw [Set.mem_add]
      rintro ⟨p, hp, d, hd, hpd⟩
      rw [Finset.mem_coe, mem_greedyFinset_iff_exists hS] at hp
      obtain ⟨j, hj, rfl⟩ := hp
      rw [ih j hj] at hpd
      rw [diffSet_zero_four_five] at hd
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> omega

/-- For $S = \{0, 4, 5\}$, the limiting greedy set $A_\infty$ is $\{x \ge 0 : x \equiv 0 \text{ or }
2 \pmod{8}\}$. -/
theorem greedyInfSet_zero_four_five (hS : ({0, 4, 5} : Set ℤ).Finite) :
    greedyInfSet ({0, 4, 5} : Set ℤ) hS = {x : ℤ | 0 ≤ x ∧ (x % 8 = 0 ∨ x % 8 = 2)} := by
  ext x
  rw [mem_greedyInfSet_iff_exists]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, rfl⟩
    rw [greedySeq_zero_four_five_eq hS i]
    exact ⟨Int.natCast_nonneg _, by omega⟩
  · rintro ⟨hx0, hmod⟩
    let q : ℕ := (x / 8).toNat
    have hq_coe : (q : ℤ) = x / 8 := Int.toNat_of_nonneg (Int.ediv_nonneg hx0 (by norm_num))
    rcases hmod with h0 | h2
    · refine ⟨2 * q, ?_⟩
      rw [greedySeq_zero_four_five_eq hS (2 * q)]
      push_cast
      omega
    · refine ⟨2 * q + 1, ?_⟩
      rw [greedySeq_zero_four_five_eq hS (2 * q + 1)]
      push_cast
      omega

/-- For $S = \{0, 4, 5\}$, $A_\infty$ is $0$-forward-periodic with period $8$. -/
theorem isForwardPeriodic_greedyInfSet_zero_four_five (hS : ({0, 4, 5} : Set ℤ).Finite) :
    IsForwardPeriodic (greedyInfSet ({0, 4, 5} : Set ℤ) hS) 0 8 := by
  rw [isForwardPeriodic_iff]
  refine ⟨by norm_num, fun i hi ↦ ?_⟩
  rw [greedyInfSet_zero_four_five hS]
  simp only [Set.mem_ofPred_eq, zero_add]
  omega

/-- For $S = \{0, 4, 5\}$, the periodic greedy set with parameters $(a, b) = (0, 8)$ equals
$\{x \in \mathbb{Z} : x \equiv 0 \text{ or } 2 \pmod{8}\}$ and is $S$-packing with density
$1 / 4$. -/
theorem greedyPeriodicSet_zero_four_five (hS : ({0, 4, 5} : Set ℤ).Finite) :
    greedyPeriodicSet ({0, 4, 5} : Set ℤ) hS 0 8 =
        {x : ℤ | x % 8 = 0 ∨ x % 8 = 2} ∧
      IsPacking ({0, 4, 5} : Set ℤ) (greedyPeriodicSet ({0, 4, 5} : Set ℤ) hS 0 8) ∧
      HasDensity (greedyPeriodicSet ({0, 4, 5} : Set ℤ) hS 0 8) (1 / 4) := by
  have heq : greedyPeriodicSet ({0, 4, 5} : Set ℤ) hS 0 8 =
      {x : ℤ | x % 8 = 0 ∨ x % 8 = 2} := by
    ext x
    rw [mem_greedyPeriodicSet_iff, greedyInfSet_zero_four_five hS]
    simp only [Set.mem_ofPred_eq, zero_add, sub_zero]
    omega
  have hfp := isForwardPeriodic_greedyInfSet_zero_four_five hS
  have hpack : IsPacking ({0, 4, 5} : Set ℤ) (greedyPeriodicSet ({0, 4, 5} : Set ℤ) hS 0 8) :=
    isPacking_greedyPeriodicSet hS (by norm_num) hfp
  have hdens := hasDensity_greedyPeriodicSet hS (a := 0) (b := 8)
    (by norm_num) hfp
  have hinter : greedyInfSet ({0, 4, 5} : Set ℤ) hS ∩ Set.Ico 0 8 = {0, 2} := by
    ext x
    rw [greedyInfSet_zero_four_five hS]
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    omega
  have hid : intervalDensity (greedyInfSet ({0, 4, 5} : Set ℤ) hS) 0 8 = 1 / 4 := by
    rw [intervalDensity_def, hinter]
    have hcard : ({0, 2} : Set ℤ).ncard = 2 := by
      have hcoe : (({0, 2} : Finset ℤ) : Set ℤ) = ({0, 2} : Set ℤ) := by simp
      rw [← hcoe, Set.ncard_coe_finset]
      decide
    rw [hcard]
    norm_num
  rw [hid] at hdens
  exact ⟨heq, hpack, hdens⟩

end WorkedExamples

/-! ### Non-vacuity and sharpness checks on `{0, 1, 2, 3}` and `{0, 1, 4, 6}` -/

section NonVacuity

/-- For $S = \{0, 1, 2, 3\}$ (a non-extremal $4$-element set), $\mathrm{diff}(S) = \{0, 1, 2, 3\}$
and $d_p(S) = 1 / 4 \ge 1 / 7$. -/
theorem packingDensity_zero_one_two_three :
    ({0, 1, 2, 3} : Set ℤ).ncard = 4 ∧
      packingDensity ({0, 1, 2, 3} : Set ℤ) = 1 / 4 := by
  have hnc : ({0, 1, 2, 3} : Set ℤ).ncard = 4 := by
    have hcoe : (({0, 1, 2, 3} : Finset ℤ) : Set ℤ) = ({0, 1, 2, 3} : Set ℤ) := by simp
    rw [← hcoe, Set.ncard_coe_finset]
    decide
  have hdiff : diffSet ({0, 1, 2, 3} : Set ℤ) = {0, 1, 2, 3} := by
    ext d
    simp only [mem_diffSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, hs, t, ht, hts, rfl⟩
      rcases hs with rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl <;> omega
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by simp, 0, by simp, by omega, by omega⟩
      · exact ⟨1, by simp, 0, by simp, by omega, by omega⟩
      · exact ⟨2, by simp, 0, by simp, by omega, by omega⟩
      · exact ⟨3, by simp, 0, by simp, by omega, by omega⟩
  have hsub : Set.Icc (0 : ℤ) 3 ⊆ diffSet ({0, 1, 2, 3} : Set ℤ) := by
    intro d hd
    rw [Set.mem_Icc] at hd
    rw [hdiff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  have hub := packingDensity_le_of_Icc_subset_diffSet (S := {0, 1, 2, 3}) (n := 3) (by omega) hsub
  norm_num at hub
  have hfin : ({0, 1, 2, 3} : Set ℤ).Finite := Set.toFinite _
  have hne : ({0, 1, 2, 3} : Set ℤ).Nonempty := ⟨0, by simp⟩
  have hlb := inv_ncard_diffSet_le_packingDensity hfin hne
  rw [hdiff, hnc] at hlb
  norm_num at hlb
  exact ⟨hnc, le_antisymm hub hlb⟩

end NonVacuity

end Papers.arxiv_2501_01571
