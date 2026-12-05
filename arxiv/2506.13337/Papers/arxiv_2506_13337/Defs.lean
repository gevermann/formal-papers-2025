module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robbert Fokkink, Gandhar Joshi,
   "Anti-recurrence sequences", arXiv:2506.13337, https://arxiv.org/abs/2506.13337. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Chain
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Basic Definitions, Step Lower Bound, and Mex Lists for Anti-Recurrence Sequences

This module formalizes the core definitions, step-size bound, and minimal excluded value (`mex`)
building blocks from Section 1 of Robbert Fokkink and Gandhar Joshi, *Anti-recurrence sequences*
(`arXiv:2506.13337`, Section 1, lines 192–277).

Following the paper's convention that automatic sequences start at index `0`, all sequences are
indexed from `0 : ℕ`: `A n` corresponds to $A_{n+1}$, `B i` corresponds to $B_{i+1}$, and
`BSubseq k B j n = B (n * k + j)` corresponds to $B_{n+1}^{j+1}$ for `j : Fin k`.

## Main declarations

- `trace`, `kappa`, `initTerm`: the trace $\tau = \sum_{j=0}^{k-1} a_j$, linear slope
  $\kappa = k\tau + 1$, and initial weighted sum $\sum_{j=0}^{k-1} (j + 1) a_j$ of a positive
  linear form `a : Fin k → ℕ`.
- `AreComplementary`, `IsAntiRecurrence`, `BSubseq`: complementary strictly increasing positive
  integer sequences, anti-recurrence pairs, and $B$-block subsequences.
- `antiRecurrence_step_ge`, `antiRecurrence_step_eq_iff`,
  `antiRecurrence_step_eq_iff_union_interval`, `antiRecurrence_step_gt_of_not_consecutive`: lower
  bound $A_{n+1} - A_n \ge k\tau$, exact consecutive-interval characterization of equality, and
  strictness when one block is not an interval.
- `mexPos`, `takeMexList`: minimal excluded positive integer and sequential extraction of the next
  `m` excluded positive integers from a finite set.

## Source correspondence

- `\label{eq:1}` (`antirecurrence.tex`): `AreComplementary`,
  `IsAntiRecurrence`, `BSubseq`.
- `\label{lem:2}` (`antirecurrence.tex`):
  `antiRecurrence_step_ge`, `antiRecurrence_step_eq_iff`,
  `antiRecurrence_step_eq_iff_union_interval`, `antiRecurrence_step_gt_of_not_consecutive`.
- Section 1 `mex` definition (`antirecurrence.tex`, lines 232–237):
  `mexPos`, `takeMexList`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_13337

open scoped BigOperators

/-! ### Linear forms, trace, complementary sequences, and anti-recurrence -/

section BasicDefs

/-- The **trace** $\tau = \sum_{j=0}^{k-1} a_j$ of a `k`-dimensional vector `a : Fin k → ℕ`. -/
def trace {k : ℕ} (a : Fin k → ℕ) : ℕ :=
  ∑ j : Fin k, a j

/-- Definitional unfolding of `trace`. -/
theorem trace_def {k : ℕ} (a : Fin k → ℕ) : trace a = ∑ j : Fin k, a j :=
  (rfl)

/-- If every entry of `a : Fin k → ℕ` is positive, then `k ≤ trace a`. -/
theorem le_trace {k : ℕ} {a : Fin k → ℕ} (ha : ∀ j, 0 < a j) : k ≤ trace a := by
  calc
    k = ∑ _j : Fin k, 1 := by simp
    _ ≤ ∑ j : Fin k, a j := Finset.sum_le_sum fun j _ ↦ ha j

/-- The linear slope $\kappa = k\tau + 1$ associated to a `k`-dimensional vector `a` of trace
$\tau$. -/
def kappa {k : ℕ} (a : Fin k → ℕ) : ℕ :=
  k * trace a + 1

/-- Definitional unfolding of `kappa`. -/
theorem kappa_def {k : ℕ} (a : Fin k → ℕ) : kappa a = k * trace a + 1 :=
  (rfl)

/-- If every entry of `a : Fin k → ℕ` is positive, then `k ^ 2 + 1 ≤ kappa a`. -/
theorem sq_add_one_le_kappa {k : ℕ} {a : Fin k → ℕ} (ha : ∀ j, 0 < a j) :
    k ^ 2 + 1 ≤ kappa a := by
  rw [kappa_def, sq]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left k (le_trace ha)) 1

/-- The initial weighted sum $\sum_{j=0}^{k-1} (j + 1) a_j$, which equals the first
anti-recurrence term $A_1$ when `2 ≤ k` and every entry of `a` is positive. -/
def initTerm {k : ℕ} (a : Fin k → ℕ) : ℕ :=
  ∑ j : Fin k, (j.1 + 1) * a j

/-- Definitional unfolding of `initTerm`. -/
theorem initTerm_def {k : ℕ} (a : Fin k → ℕ) :
    initTerm a = ∑ j : Fin k, (j.1 + 1) * a j :=
  (rfl)

/-- Two sequences `A, B : ℕ → ℕ` are **complementary** on the positive natural numbers if both are
strictly increasing, take values `≥ 1`, and their ranges partition `{m : ℕ | 1 ≤ m}`. -/
def AreComplementary (A B : ℕ → ℕ) : Prop :=
  StrictMono A ∧ StrictMono B ∧ (∀ n, 1 ≤ A n) ∧ (∀ n, 1 ≤ B n) ∧
    Disjoint (Set.range A) (Set.range B) ∧ Set.range A ∪ Set.range B = {m : ℕ | 1 ≤ m}

/-- Definitional unfolding of `AreComplementary`. -/
theorem areComplementary_def (A B : ℕ → ℕ) :
    AreComplementary A B =
      (StrictMono A ∧ StrictMono B ∧ (∀ n, 1 ≤ A n) ∧ (∀ n, 1 ≤ B n) ∧
        Disjoint (Set.range A) (Set.range B) ∧ Set.range A ∪ Set.range B = {m : ℕ | 1 ≤ m}) :=
  (rfl)

/-- Constructor for `AreComplementary A B`. -/
theorem AreComplementary.intro {A B : ℕ → ℕ}
    (hA : StrictMono A) (hB : StrictMono B) (hA1 : ∀ n, 1 ≤ A n) (hB1 : ∀ n, 1 ≤ B n)
    (hdisj : Disjoint (Set.range A) (Set.range B))
    (hunion : Set.range A ∪ Set.range B = {m : ℕ | 1 ≤ m}) :
    AreComplementary A B :=
  ⟨hA, hB, hA1, hB1, hdisj, hunion⟩

/-- Strict monotonicity of `A` from `AreComplementary A B`. -/
theorem AreComplementary.strictMono_A {A B : ℕ → ℕ} (h : AreComplementary A B) : StrictMono A :=
  h.1

/-- Strict monotonicity of `B` from `AreComplementary A B`. -/
theorem AreComplementary.strictMono_B {A B : ℕ → ℕ} (h : AreComplementary A B) : StrictMono B :=
  h.2.1

/-- Positivity `1 ≤ A n` from `AreComplementary A B`. -/
theorem AreComplementary.one_le_A {A B : ℕ → ℕ} (h : AreComplementary A B) (n : ℕ) : 1 ≤ A n :=
  h.2.2.1 n

/-- Positivity `1 ≤ B n` from `AreComplementary A B`. -/
theorem AreComplementary.one_le_B {A B : ℕ → ℕ} (h : AreComplementary A B) (n : ℕ) : 1 ≤ B n :=
  h.2.2.2.1 n

/-- Disjointness of ranges from `AreComplementary A B`. -/
theorem AreComplementary.disjoint {A B : ℕ → ℕ} (h : AreComplementary A B) :
    Disjoint (Set.range A) (Set.range B) :=
  h.2.2.2.2.1

/-- Partition identity on `{m | 1 ≤ m}` from `AreComplementary A B`. -/
theorem AreComplementary.union_eq {A B : ℕ → ℕ} (h : AreComplementary A B) :
    Set.range A ∪ Set.range B = {m : ℕ | 1 ≤ m} :=
  h.2.2.2.2.2

/-- A sequence `A : ℕ → ℕ` is an **anti-recurrence sequence** for the linear form `a : Fin k → ℕ`
with complementary non-anti-recurrence sequence `B : ℕ → ℕ` if `AreComplementary A B` holds and
$A_n = \sum_{j=0}^{k-1} a_j B_{nk + j}$ for every `n : ℕ`. -/
def IsAntiRecurrence {k : ℕ} (a : Fin k → ℕ) (A B : ℕ → ℕ) : Prop :=
  AreComplementary A B ∧ ∀ n, A n = ∑ j : Fin k, a j * B (n * k + j)

/-- Definitional unfolding of `IsAntiRecurrence`. -/
theorem isAntiRecurrence_def {k : ℕ} (a : Fin k → ℕ) (A B : ℕ → ℕ) :
    IsAntiRecurrence a A B =
      (AreComplementary A B ∧ ∀ n, A n = ∑ j : Fin k, a j * B (n * k + j)) :=
  (rfl)

/-- Constructor for `IsAntiRecurrence a A B`. -/
theorem IsAntiRecurrence.intro {k : ℕ} {a : Fin k → ℕ} {A B : ℕ → ℕ}
    (hcomp : AreComplementary A B) (heq : ∀ n, A n = ∑ j : Fin k, a j * B (n * k + j)) :
    IsAntiRecurrence a A B :=
  ⟨hcomp, heq⟩

/-- Extraction of `AreComplementary A B` from `IsAntiRecurrence a A B`. -/
theorem IsAntiRecurrence.areComplementary {k : ℕ} {a : Fin k → ℕ} {A B : ℕ → ℕ}
    (h : IsAntiRecurrence a A B) : AreComplementary A B :=
  h.1

/-- Extraction of the linear recurrence sum identity from `IsAntiRecurrence a A B`. -/
theorem IsAntiRecurrence.eq_sum {k : ℕ} {a : Fin k → ℕ} {A B : ℕ → ℕ}
    (h : IsAntiRecurrence a A B) (n : ℕ) : A n = ∑ j : Fin k, a j * B (n * k + j) :=
  h.2 n

/-- Strict monotonicity of `A` from `IsAntiRecurrence a A B`. -/
theorem IsAntiRecurrence.strictMono_A {k : ℕ} {a : Fin k → ℕ} {A B : ℕ → ℕ}
    (h : IsAntiRecurrence a A B) : StrictMono A :=
  h.1.1

/-- Strict monotonicity of `B` from `IsAntiRecurrence a A B`. -/
theorem IsAntiRecurrence.strictMono_B {k : ℕ} {a : Fin k → ℕ} {A B : ℕ → ℕ}
    (h : IsAntiRecurrence a A B) : StrictMono B :=
  h.1.2.1

/-- Positivity `1 ≤ A n` from `IsAntiRecurrence a A B`. -/
theorem IsAntiRecurrence.one_le_A {k : ℕ} {a : Fin k → ℕ} {A B : ℕ → ℕ}
    (h : IsAntiRecurrence a A B) (n : ℕ) : 1 ≤ A n :=
  h.1.2.2.1 n

/-- Positivity `1 ≤ B n` from `IsAntiRecurrence a A B`. -/
theorem IsAntiRecurrence.one_le_B {k : ℕ} {a : Fin k → ℕ} {A B : ℕ → ℕ}
    (h : IsAntiRecurrence a A B) (n : ℕ) : 1 ≤ B n :=
  h.1.2.2.2.1 n

/-- Disjointness of ranges from `IsAntiRecurrence a A B`. -/
theorem IsAntiRecurrence.disjoint {k : ℕ} {a : Fin k → ℕ} {A B : ℕ → ℕ}
    (h : IsAntiRecurrence a A B) : Disjoint (Set.range A) (Set.range B) :=
  h.1.2.2.2.2.1

/-- Partition identity on `{m | 1 ≤ m}` from `IsAntiRecurrence a A B`. -/
theorem IsAntiRecurrence.union_eq {k : ℕ} {a : Fin k → ℕ} {A B : ℕ → ℕ}
    (h : IsAntiRecurrence a A B) : Set.range A ∪ Set.range B = {m : ℕ | 1 ≤ m} :=
  h.1.2.2.2.2.2

/-- The `j`-th subsequence $B_n^j = B(nk + j)$ of the non-anti-recurrence sequence `B`. -/
def BSubseq (k : ℕ) (B : ℕ → ℕ) (j : Fin k) (n : ℕ) : ℕ :=
  B (n * k + j)

/-- Definitional unfolding of `BSubseq`. -/
theorem bSubseq_def (k : ℕ) (B : ℕ → ℕ) (j : Fin k) (n : ℕ) :
    BSubseq k B j n = B (n * k + j) :=
  (rfl)

/-- Rewriting the anti-recurrence relation in terms of the `k` subsequences `BSubseq k B j`. -/
theorem IsAntiRecurrence.eq_sum_bSubseq {k : ℕ} {a : Fin k → ℕ} {A B : ℕ → ℕ}
    (h : IsAntiRecurrence a A B) (n : ℕ) :
    A n = ∑ j : Fin k, a j * BSubseq k B j n :=
  h.2 n

end BasicDefs

/-! ### Step lower bound between successive anti-recurrence terms -/

section StepBound

private lemma strictMono_add_le {B : ℕ → ℕ} (hB : StrictMono B) (m d : ℕ) :
    B m + d ≤ B (m + d) := by
  have := hB.add_le_nat d m
  rw [Nat.add_comm d m, Nat.add_comm d (B m)] at this
  exact this

private lemma antiRecurrence_sub_eq_sum {k : ℕ} {a : Fin k → ℕ} {A B : ℕ → ℕ}
    (h : IsAntiRecurrence a A B) (n : ℕ) :
    A (n + 1) - A n = ∑ j : Fin k, a j * (B ((n + 1) * k + j) - B (n * k + j)) := by
  have hB : StrictMono B := h.1.2.1
  have hleA : A n ≤ A (n + 1) := h.1.1.monotone (Nat.le_succ n)
  zify [hleA]
  rw [h.2 (n + 1), h.2 n]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hleB : B (n * k + j) ≤ B ((n + 1) * k + j) :=
    hB.monotone (by rw [Nat.add_mul, one_mul]; omega)
  zify [hleB]
  ring

/-- Successive terms of an anti-recurrence sequence satisfy the step lower bound
$A_{n+1} - A_n \ge k\tau$. -/
theorem antiRecurrence_step_ge {k : ℕ} {a : Fin k → ℕ} {A B : ℕ → ℕ}
    (h : IsAntiRecurrence a A B) (n : ℕ) :
    k * trace a ≤ A (n + 1) - A n := by
  have hB : StrictMono B := h.1.2.1
  rw [antiRecurrence_sub_eq_sum h n]
  calc
    k * trace a = ∑ j : Fin k, a j * k := by
      rw [trace_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ∑ j : Fin k, a j * (B ((n + 1) * k + j) - B (n * k + j)) := by
      refine Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_left (a j) ?_
      have h1 : B (n * k + j) + k ≤ B ((n * k + j) + k) := strictMono_add_le hB (n * k + j) k
      have h2 : (n * k + j) + k = (n + 1) * k + j := by rw [Nat.add_mul, one_mul]; omega
      rw [h2] at h1
      omega

/-- When every entry of `a` is positive, equality $A_{n+1} - A_n = k\tau$ holds if and only if
$B_{(n+1)k + j} = B_{nk + j} + k$ for every `j : Fin k`. -/
theorem antiRecurrence_step_eq_iff {k : ℕ} {a : Fin k → ℕ} {A B : ℕ → ℕ}
    (ha : ∀ j, 0 < a j) (h : IsAntiRecurrence a A B) (n : ℕ) :
    A (n + 1) - A n = k * trace a ↔
      ∀ j : Fin k, B ((n + 1) * k + j) = B (n * k + j) + k := by
  have hB : StrictMono B := h.1.2.1
  have hstep : ∀ j : Fin k, B (n * k + j) + k ≤ B ((n + 1) * k + j) := fun j ↦ by
    have h1 := strictMono_add_le hB (n * k + j) k
    have h2 : (n * k + j) + k = (n + 1) * k + j := by rw [Nat.add_mul, one_mul]; omega
    rwa [h2] at h1
  constructor
  · intro heq j
    by_contra hne
    have hgt : k + 1 ≤ B ((n + 1) * k + j) - B (n * k + j) := by
      have := hstep j; omega
    have hsum_gt :
        k * trace a + 1 ≤ ∑ i : Fin k, a i * (B ((n + 1) * k + i) - B (n * k + i)) := by
      have hterm : a j * k + 1 ≤ a j * (B ((n + 1) * k + j) - B (n * k + j)) := by
        have haj : 1 ≤ a j := ha j
        nlinarith
      have hother :
          ∑ i ∈ Finset.univ.erase j, a i * k ≤
            ∑ i ∈ Finset.univ.erase j, a i * (B ((n + 1) * k + i) - B (n * k + i)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have := hstep i
        exact Nat.mul_le_mul_left (a i) (by omega)
      have hsplit1 :
          ∑ i : Fin k, a i * k = a j * k + ∑ i ∈ Finset.univ.erase j, a i * k :=
        (Finset.add_sum_erase Finset.univ (fun i ↦ a i * k) (Finset.mem_univ j)).symm
      have hsplit2 :
          ∑ i : Fin k, a i * (B ((n + 1) * k + i) - B (n * k + i)) =
            a j * (B ((n + 1) * k + j) - B (n * k + j)) +
              ∑ i ∈ Finset.univ.erase j, a i * (B ((n + 1) * k + i) - B (n * k + i)) :=
        (Finset.add_sum_erase Finset.univ
          (fun i ↦ a i * (B ((n + 1) * k + i) - B (n * k + i))) (Finset.mem_univ j)).symm
      have hkt : k * trace a = ∑ i : Fin k, a i * k := by
        rw [trace_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      omega
    rw [antiRecurrence_sub_eq_sum h n] at heq
    omega
  · intro hall
    rw [antiRecurrence_sub_eq_sum h n, trace_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hall j, Nat.add_sub_cancel_left]
    ring

/-- When `1 ≤ k` and every entry of `a` is positive, equality $A_{n+1} - A_n = k\tau$ holds if
and only if the two consecutive $B$-blocks form a single contiguous interval of length `2 * k`. -/
theorem antiRecurrence_step_eq_iff_union_interval {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℕ}
    {A B : ℕ → ℕ} (ha : ∀ j, 0 < a j) (h : IsAntiRecurrence a A B) (n : ℕ) :
    A (n + 1) - A n = k * trace a ↔
      ∀ r < 2 * k, B (n * k + r) = B (n * k) + r := by
  rw [antiRecurrence_step_eq_iff ha h n]
  have hB : StrictMono B := h.1.2.1
  constructor
  · intro hall r hr
    let jlast : Fin k := ⟨k - 1, by omega⟩
    have h0 : B (n * k + k) = B (n * k) + k := by
      simpa [Nat.add_mul, one_mul] using hall ⟨0, hk⟩
    have hlast : B (n * k + (2 * k - 1)) = B (n * k + (k - 1)) + k := by
      have := hall jlast
      have hi1 : (n + 1) * k + (k - 1) = n * k + (2 * k - 1) := by
        rw [Nat.add_mul, one_mul]; omega
      simpa [jlast, hi1] using this
    have hmono1 : B (n * k) + (k - 1) ≤ B (n * k + (k - 1)) :=
      strictMono_add_le hB (n * k) (k - 1)
    have hmono2 : B (n * k + (k - 1)) + 1 ≤ B (n * k + k) := by
      have := strictMono_add_le hB (n * k + (k - 1)) 1
      have hi : n * k + (k - 1) + 1 = n * k + k := by omega
      rwa [hi] at this
    have hend : B (n * k + (2 * k - 1)) = B (n * k) + (2 * k - 1) := by omega
    have hlo : B (n * k) + r ≤ B (n * k + r) := strictMono_add_le hB (n * k) r
    have hhi : B (n * k + r) + (2 * k - 1 - r) ≤ B (n * k + (2 * k - 1)) := by
      have := strictMono_add_le hB (n * k + r) (2 * k - 1 - r)
      have hi : n * k + r + (2 * k - 1 - r) = n * k + (2 * k - 1) := by omega
      rwa [hi] at this
    omega
  · intro hint j
    have h1 := hint j.1 (by omega)
    have h2 := hint (k + j.1) (by omega)
    have hi : (n + 1) * k + j.1 = n * k + (k + j.1) := by rw [Nat.add_mul, one_mul]; omega
    rw [hi, h2, h1]
    omega

/-- If one of the two consecutive $B$-blocks for `n` and `n + 1` is not an interval, then the step
inequality is strict: $k\tau < A_{n+1} - A_n$. -/
theorem antiRecurrence_step_gt_of_not_consecutive {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ}
    {A B : ℕ → ℕ} (ha : ∀ j, 0 < a j) (h : IsAntiRecurrence a A B) (n : ℕ)
    (hne : ¬(B (n * k + (k - 1)) = B (n * k) + (k - 1) ∧
      B ((n + 1) * k + (k - 1)) = B ((n + 1) * k) + (k - 1))) :
    k * trace a < A (n + 1) - A n := by
  refine lt_of_le_of_ne (antiRecurrence_step_ge h n) fun heq ↦ hne ?_
  have hint := (antiRecurrence_step_eq_iff_union_interval (by omega) ha h n).mp heq.symm
  have h1 := hint (k - 1) (by omega)
  have h2 := hint k (by omega)
  have h3 := hint (2 * k - 1) (by omega)
  have hi2 : (n + 1) * k = n * k + k := by rw [Nat.add_mul, one_mul]
  have hi3 : (n + 1) * k + (k - 1) = n * k + (2 * k - 1) := by rw [Nat.add_mul, one_mul]; omega
  rw [hi3, hi2]
  omega

end StepBound

/-! ### Minimal excluded positive integer (`mex`) and sequential extraction -/

section MexList

/-- The **minimal excluded positive integer**
$\mathrm{mex}(S) = \min(\mathbb{N}_{\ge 1} \setminus S)$. -/
noncomputable def mexPos (S : Set ℕ) : ℕ :=
  sInf ({m : ℕ | 1 ≤ m} \ S)

/-- Definitional unfolding of `mexPos`. -/
theorem mexPos_def (S : Set ℕ) : mexPos S = sInf ({m : ℕ | 1 ≤ m} \ S) :=
  (rfl)

private lemma diff_nonempty_of_finite {S : Set ℕ} (hS : S.Finite) :
    ({m : ℕ | 1 ≤ m} \ S).Nonempty := by
  obtain ⟨B, hB⟩ := hS.bddAbove
  refine ⟨max 1 (B + 1), le_max_left 1 (B + 1), fun hmem ↦ ?_⟩
  have := hB hmem
  omega

/-- For any finite set `S : Set ℕ`, `mexPos S` belongs to `{m | 1 ≤ m} \ S`. -/
theorem mexPos_mem_diff {S : Set ℕ} (hS : S.Finite) :
    mexPos S ∈ {m : ℕ | 1 ≤ m} \ S :=
  Nat.sInf_mem (diff_nonempty_of_finite hS)

/-- For any finite set `S : Set ℕ`, `1 ≤ mexPos S`. -/
theorem one_le_mexPos {S : Set ℕ} (hS : S.Finite) : 1 ≤ mexPos S :=
  (mexPos_mem_diff hS).1

/-- For any finite set `S : Set ℕ`, `mexPos S ∉ S`. -/
theorem mexPos_notMem {S : Set ℕ} (hS : S.Finite) : mexPos S ∉ S :=
  (mexPos_mem_diff hS).2

/-- Every positive integer strictly less than `mexPos S` belongs to `S`. -/
theorem mem_of_lt_mexPos {S : Set ℕ} {m : ℕ} (hm1 : 1 ≤ m) (hm : m < mexPos S) :
    m ∈ S := by
  by_contra hnot
  have hle : mexPos S ≤ m := Nat.sInf_le ⟨hm1, hnot⟩
  omega

/-- Characterization of `mexPos S`: if `1 ≤ x`, `x ∉ S`, and every positive integer `< x` lies in
`S`, then `mexPos S = x`. -/
theorem mexPos_eq_of_spec {S : Set ℕ} {x : ℕ} (hx1 : 1 ≤ x) (hxS : x ∉ S)
    (hprev : ∀ m, 1 ≤ m → m < x → m ∈ S) :
    mexPos S = x := by
  refine le_antisymm (Nat.sInf_le ⟨hx1, hxS⟩) ?_
  by_contra hlt
  push Not at hlt
  have hmem : mexPos S ∈ {m : ℕ | 1 ≤ m} \ S := Nat.sInf_mem ⟨x, hx1, hxS⟩
  exact hmem.2 (hprev (mexPos S) hmem.1 hlt)

/-- Sequential extraction of the next `m` minimal excluded positive values from a finite set
`S : Finset ℕ`. -/
noncomputable def takeMexList : ℕ → Finset ℕ → List ℕ
  | 0, _ => []
  | m + 1, S =>
      let x := mexPos (S : Set ℕ)
      x :: takeMexList m (insert x S)

/-- Definitional unfolding of `takeMexList` at `0`. -/
@[simp, grind =]
theorem takeMexList_zero (S : Finset ℕ) : takeMexList 0 S = [] :=
  (rfl)

/-- Definitional unfolding of `takeMexList` at `m + 1`. -/
theorem takeMexList_succ (m : ℕ) (S : Finset ℕ) :
    takeMexList (m + 1) S =
      mexPos (S : Set ℕ) :: takeMexList m (insert (mexPos (S : Set ℕ)) S) :=
  (rfl)

/-- The list `takeMexList m S` has exact length `m`. -/
@[simp, grind =]
theorem length_takeMexList (m : ℕ) (S : Finset ℕ) : (takeMexList m S).length = m := by
  induction m generalizing S with
  | zero => rfl
  | succ m ih => simp [takeMexList_succ, ih]

/-- Every element of `takeMexList m S` is `≥ 1` and not in `S`. -/
theorem mem_takeMexList_prop {m : ℕ} {S : Finset ℕ} {y : ℕ} (hy : y ∈ takeMexList m S) :
    1 ≤ y ∧ y ∉ S := by
  induction m generalizing S with
  | zero => simp at hy
  | succ m ih =>
    rw [takeMexList_succ, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨one_le_mexPos S.finite_toSet, mexPos_notMem S.finite_toSet⟩
    · obtain ⟨h1, hnot⟩ := ih hy
      rw [Finset.mem_insert, not_or] at hnot
      exact ⟨h1, hnot.2⟩

/-- Every element of `takeMexList m S` is at least `mexPos (S : Set ℕ)`. -/
theorem mexPos_le_of_mem_takeMexList {m : ℕ} {S : Finset ℕ} {y : ℕ}
    (hy : y ∈ takeMexList m S) :
    mexPos (S : Set ℕ) ≤ y := by
  obtain ⟨hy1, hyS⟩ := mem_takeMexList_prop hy
  exact Nat.sInf_le ⟨hy1, hyS⟩

/-- Every element of `takeMexList m (insert (mexPos S) S)` is strictly greater than `mexPos S`. -/
theorem lt_of_mem_takeMexList_insert {m : ℕ} {S : Finset ℕ} {y : ℕ}
    (hy : y ∈ takeMexList m (insert (mexPos (S : Set ℕ)) S)) :
    mexPos (S : Set ℕ) < y := by
  obtain ⟨hy1, hyIns⟩ := mem_takeMexList_prop hy
  rw [Finset.mem_insert, not_or] at hyIns
  have hle : mexPos (S : Set ℕ) ≤ y := Nat.sInf_le ⟨hy1, hyIns.2⟩
  exact lt_of_le_of_ne hle (Ne.symm hyIns.1)

/-- The list `takeMexList m S` is strictly increasing (`List.Pairwise (· < ·)`). -/
theorem pairwise_lt_takeMexList (m : ℕ) (S : Finset ℕ) :
    (takeMexList m S).Pairwise (· < ·) := by
  induction m generalizing S with
  | zero => simp
  | succ m ih =>
    rw [takeMexList_succ, List.pairwise_cons]
    exact ⟨fun y hy ↦ lt_of_mem_takeMexList_insert hy, ih _⟩

/-- Indexing `takeMexList m S` is strictly monotone in `i < m`. -/
theorem getElem_takeMexList_strictMono (m : ℕ) (S : Finset ℕ) {i j : ℕ}
    (hi : i < m) (hj : j < m) (hij : i < j) :
    (takeMexList m S)[i]'(by simp [hi]) < (takeMexList m S)[j]'(by simp [hj]) :=
  List.pairwise_iff_getElem.mp (pairwise_lt_takeMexList m S) i j (by simp [hi]) (by simp [hj]) hij

/-- Every positive integer strictly below an element of `takeMexList m S` lies in
`S ∪ (takeMexList m S).toFinset`. -/
theorem mem_union_takeMexList_of_lt {m : ℕ} {S : Finset ℕ} {y z : ℕ}
    (hy : y ∈ takeMexList m S) (hz1 : 1 ≤ z) (hzy : z < y) :
    z ∈ S ∪ (takeMexList m S).toFinset := by
  induction m generalizing S with
  | zero => simp at hy
  | succ m ih =>
    rw [takeMexList_succ, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact Finset.mem_union_left _ (mem_of_lt_mexPos hz1 hzy)
    · have hrec := ih hy
      rw [takeMexList_succ, List.toFinset_cons]
      simpa [Finset.insert_union, Finset.union_insert] using hrec

end MexList

end Papers.arxiv_2506_13337
