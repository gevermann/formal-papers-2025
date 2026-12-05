module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoit Cloitre, "On a Family of Nested
   Recurrences and Their Arithmetical Solutions", arXiv:2506.00093 (2025-05-30),
   https://arxiv.org/abs/2506.00093. Original paper copyright (c) 2025 Benoit Cloitre, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2506_00093.ArithmeticalLemmas

import Mathlib.Tactic.Linarith

/-!
# Main Theorem: Unique Solution to the Nested Recurrence

This module formalizes Section 3 of Benoit Cloitre,
*On a Family of Nested Recurrences and Their Arithmetical Solutions* (`arXiv:2506.00093`):

- The nested recurrence predicate `SatisfiesNestedRecurrence m a`:
  $a(1) = 1$ and $a(n + 1) = n - a^{(m)}(n) + a^{(m+1)}(n)$ for all $n \ge 1$.
- Existence (`aSol_satisfiesNestedRecurrence`) and uniqueness
  (`eq_aSol_of_satisfiesNestedRecurrence`, `existsUnique_pnat_nestedRecurrence`) proving that
  $a_{\mathrm{sol}}(n) = n - h(n)$ is the unique solution for $m \ge 1$.
- Explicit floor-formula corollary for any solution (`eq_explicit_floor_of_nestedRecurrence`).

## Main declarations

- `Arxiv250600093.SatisfiesNestedRecurrence`, `Arxiv250600093.satisfiesNestedRecurrence_def`,
  `Arxiv250600093.satisfiesNestedRecurrence_iff`
- `Arxiv250600093.aSol_satisfiesNestedRecurrence`, `Arxiv250600093.aSol_recurrence_int`
- `Arxiv250600093.eq_aSol_of_satisfiesNestedRecurrence`,
  `Arxiv250600093.satisfiesNestedRecurrence_iff_eq_aSol`
- `Arxiv250600093.aSolPNat`, `Arxiv250600093.existsUnique_pnat_nestedRecurrence`
- `Arxiv250600093.eq_explicit_floor_of_nestedRecurrence`

## Source correspondence

- `nested_V4.tex`, Section 3:
  - `\label{eq:main_recurrence_intro_std}`: `SatisfiesNestedRecurrence`.
  - `\label{thm:main_article}`: `aSol_satisfiesNestedRecurrence`,
    `eq_aSol_of_satisfiesNestedRecurrence`, `satisfiesNestedRecurrence_iff_eq_aSol`,
    `existsUnique_pnat_nestedRecurrence`, `eq_explicit_floor_of_nestedRecurrence`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Arxiv250600093

section MainTheorem

/-- Predicate asserting that $a : \mathbb{N} \to \mathbb{N}$ satisfies the initial condition
$a(1) = 1$ and the nested recurrence $a(n + 1) = n - a^{(m)}(n) + a^{(m+1)}(n)$ for all
$n \ge 1$. -/
def SatisfiesNestedRecurrence (m : ℕ) (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ ∀ n : ℕ, 1 ≤ n → a (n + 1) = n - a^[m] n + a^[m + 1] n

/-- Defining formula for `SatisfiesNestedRecurrence`. -/
theorem satisfiesNestedRecurrence_def (m : ℕ) (a : ℕ → ℕ) :
    SatisfiesNestedRecurrence m a =
      (a 1 = 1 ∧ ∀ n : ℕ, 1 ≤ n → a (n + 1) = n - a^[m] n + a^[m + 1] n) := rfl

/-- Unfolding characterization of `SatisfiesNestedRecurrence`. -/
@[simp, grind =]
theorem satisfiesNestedRecurrence_iff (m : ℕ) (a : ℕ → ℕ) :
    SatisfiesNestedRecurrence m a ↔
      a 1 = 1 ∧ ∀ n : ℕ, 1 ≤ n → a (n + 1) = n - a^[m] n + a^[m + 1] n := Iff.rfl

/-- Existence: for $m \ge 1$, `aSol m` satisfies `SatisfiesNestedRecurrence m`. -/
theorem aSol_satisfiesNestedRecurrence {m : ℕ} (hm : 1 ≤ m) :
    SatisfiesNestedRecurrence m (aSol m) := by
  refine ⟨aSol_one m, fun n hn ↦ ?_⟩
  have hx1 : 1 ≤ (aSol m)^[m] n := one_le_iterate_aSol m m hn
  have hxle : (aSol m)^[m] n ≤ n := iterate_aSol_le m m n
  have hnext : (aSol m)^[m + 1] n = (aSol m)^[m] n - hSeq m ((aSol m)^[m] n) := by
    rw [Function.iterate_succ_apply', aSol_def]
  have hh_lt : hSeq m ((aSol m)^[m] n) < (aSol m)^[m] n := hSeq_lt hx1
  have hkey := hSeq_succ_eq_hSeq_iterate_add_one hm hn
  have hlt_succ : hSeq m (n + 1) < n + 1 := hSeq_lt (by omega)
  rw [aSol_def, hnext, hkey]
  omega

/-- Integer-valued recurrence identity for `aSol m` when $m \ge 1$ and $n \ge 1$. -/
theorem aSol_recurrence_int {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (aSol m (n + 1) : ℤ) =
      (n : ℤ) - ((aSol m)^[m] n : ℤ) + ((aSol m)^[m + 1] n : ℤ) := by
  have hrec := (aSol_satisfiesNestedRecurrence hm).2 n hn
  have hle : (aSol m)^[m] n ≤ n := iterate_aSol_le m m n
  rw [hrec, Nat.cast_add, Nat.cast_sub hle]

private lemma iterate_eq_aSol_of_prefix {m n : ℕ} {a : ℕ → ℕ}
    (hpref : ∀ j : ℕ, 1 ≤ j → j ≤ n → a j = aSol m j) (hn : 1 ≤ n) (r : ℕ) :
    a^[r] n = (aSol m)^[r] n := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact hpref _ (one_le_iterate_aSol m r hn) (iterate_aSol_le m r n)

/-- Uniqueness: for $m \ge 1$, any sequence satisfying `SatisfiesNestedRecurrence m` agrees
with `aSol m` for all $n \ge 1$. -/
theorem eq_aSol_of_satisfiesNestedRecurrence {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ}
    (ha : SatisfiesNestedRecurrence m a) : ∀ n : ℕ, 1 ≤ n → a n = aSol m n := by
  rcases ha with ⟨ha1, harec⟩
  have hsol := aSol_satisfiesNestedRecurrence hm
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hgt
    · rw [ha1, aSol_one]
    · obtain ⟨k, hk_eq⟩ := Nat.exists_eq_add_of_le' hgt
      have hk1 : 1 ≤ k + 1 := by omega
      have hnk : n = (k + 1) + 1 := by omega
      rw [hnk]
      have hpref : ∀ j : ℕ, 1 ≤ j → j ≤ k + 1 → a j = aSol m j := fun j hj1 hjk ↦
        ih j (by omega) hj1
      have hm_eq := iterate_eq_aSol_of_prefix hpref hk1 m
      have hm1_eq := iterate_eq_aSol_of_prefix hpref hk1 (m + 1)
      rw [harec (k + 1) hk1, hsol.2 (k + 1) hk1, hm_eq, hm1_eq]

/-- Characterization: for $m \ge 1$, `SatisfiesNestedRecurrence m a` holds if and only if
$a(n) = a_{\mathrm{sol}}(n)$ for all $n \ge 1$. -/
theorem satisfiesNestedRecurrence_iff_eq_aSol {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} :
    SatisfiesNestedRecurrence m a ↔ ∀ n : ℕ, 1 ≤ n → a n = aSol m n := by
  constructor
  · exact eq_aSol_of_satisfiesNestedRecurrence hm
  · intro heq
    have hsol := aSol_satisfiesNestedRecurrence hm
    refine ⟨by rw [heq 1 le_rfl, hsol.1], fun n hn ↦ ?_⟩
    have hpref : ∀ j : ℕ, 1 ≤ j → j ≤ n → a j = aSol m j := fun j hj1 _ ↦ heq j hj1
    have hm_eq := iterate_eq_aSol_of_prefix hpref hn m
    have hm1_eq := iterate_eq_aSol_of_prefix hpref hn (m + 1)
    rw [heq (n + 1) (by omega), hsol.2 n hn, hm_eq, hm1_eq]

/-- Restriction of `aSol m` to positive integers $\mathbb{Z}^+ = \mathbb{N}^+$. -/
def aSolPNat (m : ℕ) (n : ℕ+) : ℕ+ :=
  ⟨aSol m n, one_le_aSol n.pos⟩

/-- Defining formula for `aSolPNat`. -/
@[simp, grind =]
theorem coe_aSolPNat (m : ℕ) (n : ℕ+) : (aSolPNat m n : ℕ) = aSol m n := rfl

private def pnatLift (f : ℕ+ → ℕ+) (k : ℕ) : ℕ :=
  if hk : 1 ≤ k then (f ⟨k, hk⟩ : ℕ) else 0

private lemma pnatLift_coe (f : ℕ+ → ℕ+) (n : ℕ+) : pnatLift f n = f n := by
  simp only [pnatLift, Nat.succ_le_of_lt n.pos, ↓reduceDIte]
  have h_eta : (⟨(n : ℕ), n.pos⟩ : ℕ+) = n := Subtype.eta n n.pos
  rw [h_eta]

private lemma iterate_pnatLift (f : ℕ+ → ℕ+) (r : ℕ) (n : ℕ+) :
    (pnatLift f)^[r] n = (f^[r] n : ℕ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, pnatLift_coe]

/-- Existence and uniqueness on $\mathbb{Z}^+$: for $m \ge 1$, there is a unique sequence
$a : \mathbb{N}^+ \to \mathbb{N}^+$ with $a(1) = 1$ satisfying the nested recurrence for all
$n \in \mathbb{N}^+$. -/
theorem existsUnique_pnat_nestedRecurrence {m : ℕ} (hm : 1 ≤ m) :
    ∃! a : ℕ+ → ℕ+, a 1 = 1 ∧
      ∀ n : ℕ+, (a ⟨n + 1, Nat.succ_pos n⟩ : ℕ) =
        (n : ℕ) - (a^[m] n : ℕ) + (a^[m + 1] n : ℕ) := by
  have hiter_sol : ∀ r : ℕ, ∀ n : ℕ+, ((aSolPNat m)^[r] n : ℕ) = (aSol m)^[r] n := by
    intro r n
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coe_aSolPNat, ih]
  refine ⟨aSolPNat m, ⟨Subtype.ext (aSol_one m), fun n ↦ ?_⟩, fun a ⟨ha1, harec⟩ ↦ ?_⟩
  · have hsol := (aSol_satisfiesNestedRecurrence hm).2 n n.pos
    rw [coe_aSolPNat m ⟨(n : ℕ) + 1, Nat.succ_pos n⟩, hiter_sol m n, hiter_sol (m + 1) n]
    exact hsol
  · have haNat : SatisfiesNestedRecurrence m (pnatLift a) := by
      refine ⟨?_, fun n hn ↦ ?_⟩
      · have h1 : pnatLift a ((1 : ℕ+) : ℕ) = (a 1 : ℕ) := pnatLift_coe a 1
        rw [PNat.val_ofNat] at h1
        rw [h1, ha1, PNat.val_ofNat]
      · have hrec := harec ⟨n, hn⟩
        have hm_eq := iterate_pnatLift a m ⟨n, hn⟩
        have hm1_eq := iterate_pnatLift a (m + 1) ⟨n, hn⟩
        change (pnatLift a)^[m] n = (a^[m] ⟨n, hn⟩ : ℕ) at hm_eq
        change (pnatLift a)^[m + 1] n = (a^[m + 1] ⟨n, hn⟩ : ℕ) at hm1_eq
        have hsucc_eq : pnatLift a (n + 1) = (a ⟨n + 1, Nat.succ_pos n⟩ : ℕ) := by
          simpa using pnatLift_coe a ⟨n + 1, Nat.succ_pos n⟩
        rw [hsucc_eq, hm_eq, hm1_eq]
        exact hrec
    funext n
    apply Subtype.ext
    have heq := eq_aSol_of_satisfiesNestedRecurrence hm haNat n n.pos
    rwa [pnatLift_coe] at heq

/-- Explicit floor-formula corollary: for $m \ge 1$, any solution to the nested recurrence
satisfies the explicit floor formula for all $n \ge 1$. -/
theorem eq_explicit_floor_of_nestedRecurrence {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ}
    (ha : SatisfiesNestedRecurrence m a) {n : ℕ} (hn : 1 ≤ n) :
    a n =
      n - Nat.floor (((m : ℝ) - 2 +
        Real.sqrt (((m : ℝ) - 2) ^ 2 + 8 * (m : ℝ) * ((n : ℝ) - 1))) / (2 * (m : ℝ))) := by
  rw [eq_aSol_of_satisfiesNestedRecurrence hm ha n hn, aSol_eq_natFloor hm hn]

end MainTheorem

end Arxiv250600093
