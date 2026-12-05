/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wonjun Chae, Yun-seong Ji, Kisuk Kim,
   Kyoungmin Kim, Byeong-Kweon Oh, Jongheun Yoon, "Sums of squares of integers except for a
   fixed one", arXiv:2504.03467 (v1), https://arxiv.org/abs/2504.03467. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ENat.Lattice
public import Mathlib.NumberTheory.SumFourSquares
public import PaperLib.NumberTheory.QuadraticForm.ThreeSquares.Defs
public import PaperLib.NumberTheory.QuadraticForm.ThreeSquares.GaussLegendre

/-!
# Core Definitions and Structural Lemmas for `arXiv:2504.03467v1`

This module defines the sets $S_\rho$, $\Sigma_\rho(n)$, $I(\rho)$, $N(\rho)$, and the
invariants $k_\rho(n)$ and $M(\rho)$ from Section 1 and Section 3 of
*Sums of squares of integers except for a fixed one* (`arXiv:2504.03467v1`), together with
their foundational API, the determination of $I(\rho)$ (including $I(1)$ of size $12$),
universal lower bound $4 \le M(\rho)$, four-square $2$-adic scaling/descent lemmas, and
the $d$-shift three-square replacement criterion used across Sections 2 and 3.
-/

public section

namespace Papers.arxiv_2504_03467

open Finset BigOperators

/-! ### Core Definitions (Section 1) -/

/-- The set $S_\rho = \{n \in \mathbb{N} \mid n \ne \rho\}$ of nonnegative integers other than
$\rho$. -/
def S (ρ : ℕ) : Set ℕ := {x : ℕ | x ≠ ρ}

/-- Definition lemma for `S`. -/
theorem S_def (ρ : ℕ) : S ρ = {x : ℕ | x ≠ ρ} := by rfl

/-- Membership characterization for `S ρ`. -/
@[simp] theorem mem_S_iff {ρ x : ℕ} : x ∈ S ρ ↔ x ≠ ρ := by rfl

/-- Zero belongs to $S_\rho$ for every positive integer $\rho$. -/
theorem zero_mem_S {ρ : ℕ} (hρ : 0 < ρ) : 0 ∈ S ρ := Nat.ne_of_lt hρ

/-- One belongs to $S_\rho$ whenever $\rho \ge 2$. -/
theorem one_mem_S {ρ : ℕ} (hρ : 2 ≤ ρ) : 1 ∈ S ρ := by
  simp only [mem_S_iff]; omega

/-- Predicate asserting that $n$ is a sum of $m$ squares of elements of $S_\rho$. -/
def IsSumSquaresExcept (ρ n m : ℕ) : Prop :=
  ∃ x : Fin m → ℕ, (∀ i, x i ∈ S ρ) ∧ (∑ i, x i ^ 2) = n

/-- Definition lemma for `IsSumSquaresExcept`. -/
theorem isSumSquaresExcept_def (ρ n m : ℕ) :
    IsSumSquaresExcept ρ n m = ∃ x : Fin m → ℕ, (∀ i, x i ∈ S ρ) ∧ (∑ i, x i ^ 2) = n := by rfl

/-- Unfolding equivalence for `IsSumSquaresExcept`. -/
theorem isSumSquaresExcept_iff {ρ n m : ℕ} :
    IsSumSquaresExcept ρ n m ↔ ∃ x : Fin m → ℕ, (∀ i, x i ∈ S ρ) ∧ (∑ i, x i ^ 2) = n := by rfl

/-- The set $\Sigma_\rho(n)$ of counts $m$ such that $n$ is a sum of $m$ squares of elements
of $S_\rho$. -/
def Sigma (ρ n : ℕ) : Set ℕ := {m : ℕ | IsSumSquaresExcept ρ n m}

/-- Definition lemma for `Sigma`. -/
theorem Sigma_def (ρ n : ℕ) : Sigma ρ n = {m : ℕ | IsSumSquaresExcept ρ n m} := by rfl

/-- Membership characterization for `Sigma ρ n`. -/
@[simp] theorem mem_Sigma_iff {ρ n m : ℕ} : m ∈ Sigma ρ n ↔ IsSumSquaresExcept ρ n m := by rfl

/-- The minimum number $k_\rho(n) \in \mathbb{N}\cup\{\infty\}$ of squares from $S_\rho$
summing to $n$, taking value $\infty$ (`⊤ : ℕ∞`) when $\Sigma_\rho(n) = \varnothing$. -/
noncomputable def k (ρ n : ℕ) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' Sigma ρ n)

/-- Definition lemma for `k`. -/
theorem k_def (ρ n : ℕ) : k ρ n = sInf ((Nat.cast : ℕ → ℕ∞) '' Sigma ρ n) := by rfl

/-- The set $I(\rho)$ of positive integers $n$ not representable as a sum of squares in
$S_\rho$ (i.e. $k_\rho(n) = \infty$). -/
def I (ρ : ℕ) : Set ℕ := {n : ℕ | 0 < n ∧ k ρ n = ⊤}

/-- Definition lemma for `I`. -/
theorem I_def (ρ : ℕ) : I ρ = {n : ℕ | 0 < n ∧ k ρ n = ⊤} := by rfl

/-- Membership characterization for `I ρ`. -/
@[simp] theorem mem_I_iff {ρ n : ℕ} : n ∈ I ρ ↔ 0 < n ∧ k ρ n = ⊤ := by rfl

/-- The invariant $M(\rho) = \sup \{k_\rho(n) \mid n \in \mathbb{Z}_{>0},\, n \notin I(\rho)\}$
(equal to $\max \{k_\rho(n) \mid n > 0,\, n \notin I(\rho)\}$ once bounded). -/
noncomputable def M (ρ : ℕ) : ℕ∞ :=
  sSup ((fun n ↦ k ρ n) '' {n : ℕ | 0 < n ∧ n ∉ I ρ})

/-- Definition lemma for `M`. -/
theorem M_def (ρ : ℕ) : M ρ = sSup ((fun n ↦ k ρ n) '' {n : ℕ | 0 < n ∧ n ∉ I ρ}) := by rfl

/-- The exceptional set $N(\rho)$ for even $\rho = 2^{a+1}$:
$\{2\rho^2, 6\rho^2, 10\rho^2, 14\rho^2, 30\rho^2, 46\rho^2,
  6(\rho/2)^2, 14(\rho/2)^2, 22(\rho/2)^2, 30(\rho/2)^2\}$. -/
def N (ρ : ℕ) : Finset ℕ :=
  {2 * ρ ^ 2, 6 * ρ ^ 2, 10 * ρ ^ 2, 14 * ρ ^ 2, 30 * ρ ^ 2, 46 * ρ ^ 2,
   6 * (ρ / 2) ^ 2, 14 * (ρ / 2) ^ 2, 22 * (ρ / 2) ^ 2, 30 * (ρ / 2) ^ 2}

/-- Definition lemma for `N`. -/
theorem N_def (ρ : ℕ) :
    N ρ = {2 * ρ ^ 2, 6 * ρ ^ 2, 10 * ρ ^ 2, 14 * ρ ^ 2, 30 * ρ ^ 2, 46 * ρ ^ 2,
      6 * (ρ / 2) ^ 2, 14 * (ρ / 2) ^ 2, 22 * (ρ / 2) ^ 2, 30 * (ρ / 2) ^ 2} := by rfl

/-- Membership characterization for `N ρ`. -/
@[simp] theorem mem_N_iff {ρ n : ℕ} :
    n ∈ N ρ ↔ n = 2 * ρ ^ 2 ∨ n = 6 * ρ ^ 2 ∨ n = 10 * ρ ^ 2 ∨ n = 14 * ρ ^ 2 ∨
      n = 30 * ρ ^ 2 ∨ n = 46 * ρ ^ 2 ∨ n = 6 * (ρ / 2) ^ 2 ∨ n = 14 * (ρ / 2) ^ 2 ∨
      n = 22 * (ρ / 2) ^ 2 ∨ n = 30 * (ρ / 2) ^ 2 := by
  simp [N_def]

/-! ### Explicit Small-Count Characterizations of `IsSumSquaresExcept` -/

/-- `n` is a sum of `0` squares in `S ρ` iff `n = 0`. -/
@[simp] theorem isSumSquaresExcept_zero_iff {ρ n : ℕ} :
    IsSumSquaresExcept ρ n 0 ↔ n = 0 := by
  constructor
  · rintro ⟨x, -, hx⟩; simp at hx; exact hx.symm
  · rintro rfl; exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, by simp⟩

/-- `n` is a sum of `1` square in `S ρ` iff `∃ a ≠ ρ, a ^ 2 = n`. -/
theorem isSumSquaresExcept_one_iff {ρ n : ℕ} :
    IsSumSquaresExcept ρ n 1 ↔ ∃ a : ℕ, a ≠ ρ ∧ a ^ 2 = n := by
  constructor
  · rintro ⟨x, hx, hsum⟩
    exact ⟨x 0, hx 0, by simpa using hsum⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨![a], fun i ↦ ?_, by simp⟩
    fin_cases i; exact ha

/-- `n` is a sum of `2` squares in `S ρ` iff `∃ a b, a ≠ ρ ∧ b ≠ ρ ∧ a ^ 2 + b ^ 2 = n`. -/
theorem isSumSquaresExcept_two_iff {ρ n : ℕ} :
    IsSumSquaresExcept ρ n 2 ↔ ∃ a b : ℕ, a ≠ ρ ∧ b ≠ ρ ∧ a ^ 2 + b ^ 2 = n := by
  constructor
  · rintro ⟨x, hx, hsum⟩
    exact ⟨x 0, x 1, hx 0, hx 1, by simpa [Fin.sum_univ_two] using hsum⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨![a, b], fun i ↦ ?_, by simp [Fin.sum_univ_two]⟩
    fin_cases i <;> assumption

/-- `n` is a sum of `3` squares in `S ρ` iff `∃ a b c, ... ∧ a ^ 2 + b ^ 2 + c ^ 2 = n`. -/
theorem isSumSquaresExcept_three_iff {ρ n : ℕ} :
    IsSumSquaresExcept ρ n 3 ↔
      ∃ a b c : ℕ, a ≠ ρ ∧ b ≠ ρ ∧ c ≠ ρ ∧ a ^ 2 + b ^ 2 + c ^ 2 = n := by
  constructor
  · rintro ⟨x, hx, hsum⟩
    refine ⟨x 0, x 1, x 2, hx 0, hx 1, hx 2, ?_⟩
    simpa [Fin.sum_univ_three, add_assoc] using hsum
  · rintro ⟨a, b, c, ha, hb, hc, rfl⟩
    refine ⟨![a, b, c], fun i ↦ ?_, ?_⟩
    · fin_cases i <;> assumption
    · simp [Fin.sum_univ_three, add_assoc]

/-- `n` is a sum of `4` squares in `S ρ` iff
`∃ a b c d : ℕ, a ≠ ρ ∧ b ≠ ρ ∧ c ≠ ρ ∧ d ≠ ρ ∧ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n`. -/
theorem isSumSquaresExcept_four_iff {ρ n : ℕ} :
    IsSumSquaresExcept ρ n 4 ↔
      ∃ a b c d : ℕ, a ≠ ρ ∧ b ≠ ρ ∧ c ≠ ρ ∧ d ≠ ρ ∧ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n := by
  constructor
  · rintro ⟨x, hx, hsum⟩
    refine ⟨x 0, x 1, x 2, x 3, hx 0, hx 1, hx 2, hx 3, ?_⟩
    simpa [Fin.sum_univ_four, add_assoc] using hsum
  · rintro ⟨a, b, c, d, ha, hb, hc, hd, rfl⟩
    refine ⟨![a, b, c, d], fun i ↦ ?_, ?_⟩
    · fin_cases i <;> assumption
    · simp [Fin.sum_univ_four, add_assoc]

/-- Integer-coordinate characterization of `IsSumSquaresExcept ρ n 4` using absolute values. -/
theorem isSumSquaresExcept_four_of_int {ρ n : ℕ} {a b c d : ℤ}
    (ha : a.natAbs ≠ ρ) (hb : b.natAbs ≠ ρ) (hc : c.natAbs ≠ ρ) (hd : d.natAbs ≠ ρ)
    (hsum : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (n : ℤ)) :
    IsSumSquaresExcept ρ n 4 := by
  rw [isSumSquaresExcept_four_iff]
  refine ⟨a.natAbs, b.natAbs, c.natAbs, d.natAbs, ha, hb, hc, hd, ?_⟩
  zify
  simpa [sq_abs] using hsum

/-- `n` is a sum of `5` squares in `S ρ`. -/
theorem isSumSquaresExcept_five_iff {ρ n : ℕ} :
    IsSumSquaresExcept ρ n 5 ↔
      ∃ a b c d e : ℕ, a ≠ ρ ∧ b ≠ ρ ∧ c ≠ ρ ∧ d ≠ ρ ∧ e ≠ ρ ∧
        a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 = n := by
  constructor
  · rintro ⟨x, hx, hsum⟩
    refine ⟨x 0, x 1, x 2, x 3, x 4, hx 0, hx 1, hx 2, hx 3, hx 4, ?_⟩
    simpa [Fin.sum_univ_five, add_assoc] using hsum
  · rintro ⟨a, b, c, d, e, ha, hb, hc, hd, he, rfl⟩
    refine ⟨![a, b, c, d, e], fun i ↦ ?_, ?_⟩
    · fin_cases i <;> assumption
    · simp [Fin.sum_univ_five, add_assoc]

/-- `n` is a sum of `6` squares in `S ρ`. -/
theorem isSumSquaresExcept_six_iff {ρ n : ℕ} :
    IsSumSquaresExcept ρ n 6 ↔
      ∃ a b c d e f : ℕ, a ≠ ρ ∧ b ≠ ρ ∧ c ≠ ρ ∧ d ≠ ρ ∧ e ≠ ρ ∧ f ≠ ρ ∧
        a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 = n := by
  constructor
  · rintro ⟨x, hx, hsum⟩
    refine ⟨x 0, x 1, x 2, x 3, x 4, x 5, hx 0, hx 1, hx 2, hx 3, hx 4, hx 5, ?_⟩
    simpa [Fin.sum_univ_six, add_assoc] using hsum
  · rintro ⟨a, b, c, d, e, f, ha, hb, hc, hd, he, hf, rfl⟩
    refine ⟨![a, b, c, d, e, f], fun i ↦ ?_, ?_⟩
    · fin_cases i <;> assumption
    · simp [Fin.sum_univ_six, add_assoc]

/-- `n` is a sum of `7` squares in `S ρ`. -/
theorem isSumSquaresExcept_seven_iff {ρ n : ℕ} :
    IsSumSquaresExcept ρ n 7 ↔
      ∃ a b c d e f g : ℕ, a ≠ ρ ∧ b ≠ ρ ∧ c ≠ ρ ∧ d ≠ ρ ∧ e ≠ ρ ∧ f ≠ ρ ∧ g ≠ ρ ∧
        a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 + g ^ 2 = n := by
  constructor
  · rintro ⟨x, hx, hsum⟩
    refine ⟨x 0, x 1, x 2, x 3, x 4, x 5, x 6, hx 0, hx 1, hx 2, hx 3, hx 4, hx 5, hx 6, ?_⟩
    simpa [Fin.sum_univ_seven, add_assoc] using hsum
  · rintro ⟨a, b, c, d, e, f, g, ha, hb, hc, hd, he, hf, hg, rfl⟩
    refine ⟨![a, b, c, d, e, f, g], fun i ↦ ?_, ?_⟩
    · fin_cases i <;> assumption
    · simp [Fin.sum_univ_seven, add_assoc]

/-- `n` is a sum of `8` squares in `S ρ`. -/
theorem isSumSquaresExcept_eight_iff {ρ n : ℕ} :
    IsSumSquaresExcept ρ n 8 ↔
      ∃ a b c d e f g h : ℕ, a ≠ ρ ∧ b ≠ ρ ∧ c ≠ ρ ∧ d ≠ ρ ∧ e ≠ ρ ∧ f ≠ ρ ∧ g ≠ ρ ∧ h ≠ ρ ∧
        a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 + g ^ 2 + h ^ 2 = n := by
  constructor
  · rintro ⟨x, hx, hsum⟩
    refine ⟨x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7,
      hx 0, hx 1, hx 2, hx 3, hx 4, hx 5, hx 6, hx 7, ?_⟩
    simpa [Fin.sum_univ_eight, add_assoc] using hsum
  · rintro ⟨a, b, c, d, e, f, g, h, ha, hb, hc, hd, he, hf, hg, hh, rfl⟩
    refine ⟨![a, b, c, d, e, f, g, h], fun i ↦ ?_, ?_⟩
    · fin_cases i <;> assumption
    · simp [Fin.sum_univ_eight, add_assoc]

/-! ### Monotonicity, Concatenation, and `k`/`M` Interface Lemmas -/

/-- Adding two representations concatenates their lengths. -/
theorem IsSumSquaresExcept.add {ρ n₁ n₂ m₁ m₂ : ℕ}
    (h₁ : IsSumSquaresExcept ρ n₁ m₁) (h₂ : IsSumSquaresExcept ρ n₂ m₂) :
    IsSumSquaresExcept ρ (n₁ + n₂) (m₁ + m₂) := by
  rcases h₁ with ⟨x₁, hx₁, hs₁⟩
  rcases h₂ with ⟨x₂, hx₂, hs₂⟩
  refine ⟨Fin.append x₁ x₂, fun i ↦ ?_, ?_⟩
  · refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simpa using hx₁ j
    · simpa using hx₂ j
  · rw [Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right, hs₁, hs₂]

/-- For `ρ > 0`, `0 ∈ S ρ` allows padding a representation of length `m` to length `m' ≥ m`. -/
theorem IsSumSquaresExcept.mono {ρ n m m' : ℕ} (hρ : 0 < ρ) (hmm' : m ≤ m')
    (h : IsSumSquaresExcept ρ n m) : IsSumSquaresExcept ρ n m' := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmm'
  have h0 : IsSumSquaresExcept ρ 0 r :=
    ⟨fun _ ↦ 0, fun _ ↦ zero_mem_S hρ, by simp⟩
  simpa using h.add h0

/-- Appending one square `a ^ 2` with `a ≠ ρ` increases length by `1`. -/
theorem IsSumSquaresExcept.add_sq {ρ n m a : ℕ}
    (h : IsSumSquaresExcept ρ n m) (ha : a ≠ ρ) :
    IsSumSquaresExcept ρ (n + a ^ 2) (m + 1) :=
  h.add (isSumSquaresExcept_one_iff.mpr ⟨a, ha, rfl⟩)

/-- Scaling every base by `s > 0` scales `ρ` by `s` and `n` by `s ^ 2`. -/
theorem IsSumSquaresExcept.mul_sq {ρ n m s : ℕ} (hs : 0 < s)
    (h : IsSumSquaresExcept ρ n m) : IsSumSquaresExcept (s * ρ) (s ^ 2 * n) m := by
  rcases h with ⟨x, hx, hsum⟩
  refine ⟨fun i ↦ s * x i, fun i ↦ ?_, ?_⟩
  · simp only [mem_S_iff] at hx ⊢
    intro heq
    exact hx i (Nat.eq_of_mul_eq_mul_left hs heq)
  · simp_rw [mul_pow, ← Finset.mul_sum, hsum]

/-- `k ρ n = ⊤` iff `Sigma ρ n` is empty. -/
theorem k_eq_top_iff {ρ n : ℕ} : k ρ n = ⊤ ↔ Sigma ρ n = ∅ := by
  rw [k_def, sInf_eq_top]
  constructor
  · intro h
    ext m
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hm
    have := h (m : ℕ∞) ⟨m, hm, rfl⟩
    exact WithTop.coe_ne_top this
  · intro h a ha
    rcases ha with ⟨m, hm, rfl⟩
    rw [h] at hm
    exact hm.elim

/-- `k ρ n ≠ ⊤` iff `Sigma ρ n` is nonempty. -/
theorem k_ne_top_iff {ρ n : ℕ} : k ρ n ≠ ⊤ ↔ (Sigma ρ n).Nonempty := by
  rw [ne_eq, k_eq_top_iff, Set.nonempty_iff_ne_empty]

/-- If `m ∈ Sigma ρ n`, then `k ρ n ≤ m`. -/
theorem k_le_of_isSumSquaresExcept {ρ n m : ℕ} (h : IsSumSquaresExcept ρ n m) :
    k ρ n ≤ (m : ℕ∞) :=
  sInf_le ⟨m, h, rfl⟩

/-- For `ρ > 0`, `k ρ n ≤ m` iff `IsSumSquaresExcept ρ n m`. -/
theorem k_le_iff {ρ n m : ℕ} (hρ : 0 < ρ) :
    k ρ n ≤ (m : ℕ∞) ↔ IsSumSquaresExcept ρ n m := by
  constructor
  · intro hle
    have hne : (Sigma ρ n).Nonempty := by
      rw [← k_ne_top_iff]
      intro htop
      rw [htop] at hle
      exact absurd hle (not_le.mpr (WithTop.coe_lt_top m))
    classical
    let m₀ := Nat.find hne
    have hm₀ : IsSumSquaresExcept ρ n m₀ := Nat.find_spec hne
    have hm₀_le : ∀ j ∈ Sigma ρ n, m₀ ≤ j := fun j hj ↦ Nat.find_min' hne hj
    have hk_eq : k ρ n = (m₀ : ℕ∞) := by
      apply le_antisymm
      · exact k_le_of_isSumSquaresExcept hm₀
      · refine le_sInf ?_
        rintro _ ⟨j, hj, rfl⟩
        exact Nat.cast_le.mpr (hm₀_le j hj)
    rw [hk_eq, Nat.cast_le] at hle
    exact hm₀.mono hρ hle
  · exact k_le_of_isSumSquaresExcept

/-- For `ρ > 0`, `m < k ρ n` iff `¬ IsSumSquaresExcept ρ n m`. -/
theorem lt_k_iff {ρ n m : ℕ} (hρ : 0 < ρ) :
    (m : ℕ∞) < k ρ n ↔ ¬ IsSumSquaresExcept ρ n m := by
  rw [← not_le, k_le_iff hρ]

/-- For `ρ > 0`, `m + 1 ≤ k ρ n` iff `¬ IsSumSquaresExcept ρ n m`. -/
theorem succ_le_k_iff {ρ n m : ℕ} (hρ : 0 < ρ) :
    ((m + 1 : ℕ) : ℕ∞) ≤ k ρ n ↔ ¬ IsSumSquaresExcept ρ n m := by
  rw [← lt_k_iff hρ]
  cases h : k ρ n with
  | top => simp
  | coe r =>
    simp only [Nat.cast_le, Nat.cast_lt]
    omega

/-- For `ρ > 0`, `k ρ n = m` iff `IsSumSquaresExcept ρ n m` and
`∀ j < m, ¬ IsSumSquaresExcept ρ n j`. -/
theorem k_eq_coe_iff {ρ n m : ℕ} (hρ : 0 < ρ) :
    k ρ n = (m : ℕ∞) ↔ IsSumSquaresExcept ρ n m ∧ ∀ j < m, ¬ IsSumSquaresExcept ρ n j := by
  constructor
  · intro h
    refine ⟨(k_le_iff hρ).mp h.le, fun j hj ↦ ?_⟩
    exact (lt_k_iff hρ).mp (by rw [h]; exact Nat.cast_lt.mpr hj)
  · rintro ⟨hm, hlt⟩
    apply le_antisymm (k_le_of_isSumSquaresExcept hm)
    cases m with
    | zero => exact bot_le
    | succ m' => exact (succ_le_k_iff hρ).mpr (hlt m' (Nat.lt_succ_self m'))

/-- Characterization of `k ρ n = m + 1` for `ρ > 0`. -/
theorem k_eq_succ_iff {ρ n m : ℕ} (hρ : 0 < ρ) :
    k ρ n = ((m + 1 : ℕ) : ℕ∞) ↔
      IsSumSquaresExcept ρ n (m + 1) ∧ ¬ IsSumSquaresExcept ρ n m := by
  rw [k_eq_coe_iff hρ]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2 m (Nat.lt_succ_self m)⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun j hj hrep ↦ ?_⟩⟩
  exact h2 (hrep.mono hρ (Nat.lt_succ_iff.mp hj))

/-- `M ρ ≤ c` whenever every positive integer `n ∉ I ρ` satisfies `k ρ n ≤ c`. -/
theorem M_le_of_forall {ρ : ℕ} {c : ℕ∞} (h : ∀ n, 0 < n → n ∉ I ρ → k ρ n ≤ c) :
    M ρ ≤ c := by
  rw [M_def]
  refine sSup_le ?_
  rintro _ ⟨n, ⟨hn, hI⟩, rfl⟩
  exact h n hn hI

/-- `k ρ n ≤ M ρ` for every positive integer `n ∉ I ρ`. -/
theorem k_le_M {ρ n : ℕ} (hn : 0 < n) (hI : n ∉ I ρ) : k ρ n ≤ M ρ := by
  rw [M_def]
  exact le_sSup ⟨n, ⟨hn, hI⟩, rfl⟩

/-- `M ρ = c` when every `n > 0` outside `I ρ` has `k ρ n ≤ c` and some witness attains `c`. -/
theorem M_eq_of_bounds {ρ : ℕ} {c : ℕ∞}
    (hle : ∀ n, 0 < n → n ∉ I ρ → k ρ n ≤ c)
    (hwit : ∃ n, 0 < n ∧ n ∉ I ρ ∧ c ≤ k ρ n) :
    M ρ = c := by
  apply le_antisymm (M_le_of_forall hle)
  rcases hwit with ⟨n, hn, hI, hc⟩
  exact hc.trans (k_le_M hn hI)

/-! ### Determination of `I(ρ)` and Universal Lower Bound `4 ≤ M(ρ)` -/

/-- For every `ρ ≥ 2`, `I(ρ) = ∅` because `n = 1² + ⋯ + 1²` (`n` times) and `1 ∈ S_ρ`. -/
theorem I_eq_empty_of_two_le {ρ : ℕ} (hρ : 2 ≤ ρ) : I ρ = ∅ := by
  ext n
  simp only [mem_I_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro _
  rw [← ne_eq, k_ne_top_iff]
  refine ⟨n, fun _ ↦ 1, fun _ ↦ one_mem_S hρ, ?_⟩
  simp

/-- Every `n ≥ 24` is a nonnegative integer combination of `4 = 2²` and `9 = 3²`, hence a sum
of squares of integers in `S_1`. -/
theorem isSumSquaresExcept_one_of_ge_twentyFour {n : ℕ} (hn : 24 ≤ n) :
    ∃ m, IsSumSquaresExcept 1 n m := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h28 : 28 ≤ n
    · obtain ⟨m, hm⟩ := ih (n - 4) (by omega) (by omega)
      refine ⟨m + 1, ?_⟩
      have hadd : IsSumSquaresExcept 1 (n - 4 + 2 ^ 2) (m + 1) :=
        hm.add_sq (a := 2) (by decide)
      rwa [show n - 4 + 2 ^ 2 = n by omega] at hadd
    · interval_cases n
      · exact ⟨6, isSumSquaresExcept_six_iff.mpr ⟨2, 2, 2, 2, 2, 2, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide⟩⟩
      · exact ⟨1, isSumSquaresExcept_one_iff.mpr ⟨5, by decide, by decide⟩⟩
      · exact ⟨4, isSumSquaresExcept_four_iff.mpr ⟨3, 3, 2, 2, by decide, by decide, by decide,
          by decide, by decide⟩⟩
      · exact ⟨3, isSumSquaresExcept_three_iff.mpr ⟨3, 3, 3, by decide, by decide, by decide,
          by decide⟩⟩

/-- None of the 12 integers `{1, 2, 3, 5, 6, 7, 10, 11, 14, 15, 19, 23}` is a sum of squares
in `S_1`. -/
private theorem not_isSumSquaresExcept_one_of_mem_I1 :
    ∀ n ∈ ({1, 2, 3, 5, 6, 7, 10, 11, 14, 15, 19, 23} : Finset ℕ),
      ∀ m, ¬ IsSumSquaresExcept 1 n m := by
  intro n hn m hrep
  induction m generalizing n with
  | zero =>
    rw [isSumSquaresExcept_zero_iff] at hrep
    subst hrep; simp at hn
  | succ m ih =>
    rcases hrep with ⟨x, hx, hsum⟩
    have hsplit : (∑ i : Fin m, x i.castSucc ^ 2) + x (Fin.last m) ^ 2 = n := by
      have := Fin.sum_univ_castSucc (fun i : Fin (m + 1) ↦ x i ^ 2)
      linarith
    have hprev : IsSumSquaresExcept 1 (∑ i : Fin m, x i.castSucc ^ 2) m :=
      ⟨fun i ↦ x i.castSucc, fun i ↦ hx i.castSucc, rfl⟩
    set r := ∑ i : Fin m, x i.castSucc ^ 2
    set a := x (Fin.last m)
    have ha : a ≠ 1 := hx (Fin.last m)
    have hn_le : n ≤ 23 := by fin_cases hn <;> decide
    have ha_le : a ≤ 4 := by
      by_contra h
      have : 25 ≤ a ^ 2 := by nlinarith
      omega
    have hr_mem : r ∈ ({1, 2, 3, 5, 6, 7, 10, 11, 14, 15, 19, 23} : Finset ℕ) := by
      have ha_cases : a = 0 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
      have hle_a : a ^ 2 ≤ n := by omega
      have hr_eq : r = n - a ^ 2 := by omega
      rw [hr_eq]
      rcases ha_cases with ha_eq | ha_eq | ha_eq | ha_eq <;>
        (rw [ha_eq] at hle_a ⊢; fin_cases hn <;> first | omega | decide)
    exact ih r hr_mem hprev

/-- The exceptional unrepresentable set for $\rho = 1$:
$I(1) = \{1, 2, 3, 5, 6, 7, 10, 11, 14, 15, 19, 23\}$. -/
theorem I_one :
    I 1 = ({1, 2, 3, 5, 6, 7, 10, 11, 14, 15, 19, 23} : Set ℕ) := by
  ext n
  simp only [mem_I_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn_pos, htop⟩
    by_contra hnot
    have hle23 : n < 24 := by
      by_contra h24
      obtain ⟨m, hm⟩ := isSumSquaresExcept_one_of_ge_twentyFour (Nat.not_lt.mp h24)
      exact k_ne_top_iff.mpr ⟨m, hm⟩ htop
    have hrep : ∃ m, IsSumSquaresExcept 1 n m := by
      interval_cases n
      · exact absurd (by omega) hnot
      · exact absurd (by omega) hnot
      · exact absurd (by omega) hnot
      · exact ⟨1, isSumSquaresExcept_one_iff.mpr ⟨2, by decide, by decide⟩⟩
      · exact absurd (by omega) hnot
      · exact absurd (by omega) hnot
      · exact absurd (by omega) hnot
      · exact ⟨2, isSumSquaresExcept_two_iff.mpr ⟨2, 2, by decide, by decide, by decide⟩⟩
      · exact ⟨1, isSumSquaresExcept_one_iff.mpr ⟨3, by decide, by decide⟩⟩
      · exact absurd (by omega) hnot
      · exact absurd (by omega) hnot
      · exact ⟨3, isSumSquaresExcept_three_iff.mpr ⟨2, 2, 2, by decide, by decide, by decide,
          by decide⟩⟩
      · exact ⟨2, isSumSquaresExcept_two_iff.mpr ⟨3, 2, by decide, by decide, by decide⟩⟩
      · exact absurd (by omega) hnot
      · exact absurd (by omega) hnot
      · exact ⟨1, isSumSquaresExcept_one_iff.mpr ⟨4, by decide, by decide⟩⟩
      · exact ⟨3, isSumSquaresExcept_three_iff.mpr ⟨3, 2, 2, by decide, by decide, by decide,
          by decide⟩⟩
      · exact ⟨2, isSumSquaresExcept_two_iff.mpr ⟨3, 3, by decide, by decide, by decide⟩⟩
      · exact absurd (by omega) hnot
      · exact ⟨2, isSumSquaresExcept_two_iff.mpr ⟨4, 2, by decide, by decide, by decide⟩⟩
      · exact ⟨4, isSumSquaresExcept_four_iff.mpr ⟨3, 2, 2, 2, by decide, by decide, by decide,
          by decide, by decide⟩⟩
      · exact ⟨3, isSumSquaresExcept_three_iff.mpr ⟨3, 3, 2, by decide, by decide, by decide,
          by decide⟩⟩
      · exact absurd (by omega) hnot
    exact k_ne_top_iff.mpr hrep htop
  · intro hn
    have hfin : n ∈ ({1, 2, 3, 5, 6, 7, 10, 11, 14, 15, 19, 23} : Finset ℕ) := by
      simpa using hn
    refine ⟨by fin_cases hfin <;> decide, ?_⟩
    rw [k_eq_top_iff, Set.eq_empty_iff_forall_notMem]
    exact fun m hm ↦ not_isSumSquaresExcept_one_of_mem_I1 n hfin m hm

/-- For every `ρ > 0`, `M(ρ) ≥ 4` (witnessed by `n = 7` for `ρ ≥ 2` and `n = 28` for `ρ = 1`). -/
theorem four_le_M {ρ : ℕ} (hρ : 0 < ρ) : (4 : ℕ∞) ≤ M ρ := by
  by_cases h1 : ρ = 1
  · subst h1
    have h28_rep : IsSumSquaresExcept 1 28 4 :=
      isSumSquaresExcept_four_iff.mpr ⟨4, 2, 2, 2, by decide, by decide, by decide, by decide,
        by decide⟩
    have h28_notI : 28 ∉ I 1 := by
      simp [mem_I_iff, k_ne_top_iff.mpr ⟨4, h28_rep⟩]
    have h28_not3 : ¬ IsSumSquaresExcept 1 28 3 := by
      rintro ⟨x, -, hsum⟩
      have h3 : (28 : ℕ).IsSumThreeSquares :=
        (Nat.isSumThreeSquares_iff 28).mpr
          ⟨x 0, x 1, x 2, by simpa [Fin.sum_univ_three, add_assoc] using hsum⟩
      exact (Nat.isSumThreeSquares_iff_not_isThreeSquareExceptional 28).mp h3 ⟨1, 0, by decide⟩
    have h4le : (4 : ℕ∞) ≤ k 1 28 := (succ_le_k_iff (by decide)).mpr h28_not3
    exact h4le.trans (k_le_M (by decide) h28_notI)
  · have h2 : 2 ≤ ρ := by omega
    have h7_notI : 7 ∉ I ρ := by rw [I_eq_empty_of_two_le h2]; simp
    have h7_not3 : ¬ IsSumSquaresExcept ρ 7 3 := by
      rintro ⟨x, -, hsum⟩
      have h3 : (7 : ℕ).IsSumThreeSquares :=
        (Nat.isSumThreeSquares_iff 7).mpr
          ⟨x 0, x 1, x 2, by simpa [Fin.sum_univ_three, add_assoc] using hsum⟩
      exact (Nat.isSumThreeSquares_iff_not_isThreeSquareExceptional 7).mp h3 ⟨0, 0, by decide⟩
    have h4le : (4 : ℕ∞) ≤ k ρ 7 := (succ_le_k_iff hρ).mpr h7_not3
    exact h4le.trans (k_le_M (by decide) h7_notI)

/-- If every positive integer `n` is a sum of 4 squares in `S_ρ`, then `M(ρ) = 4` (for `ρ ≥ 2`). -/
theorem M_eq_four_of_forall_four {ρ : ℕ} (hρ : 2 ≤ ρ)
    (h : ∀ n : ℕ, 0 < n → IsSumSquaresExcept ρ n 4) : M ρ = 4 := by
  apply le_antisymm
  · exact M_le_of_forall fun n hn _ ↦ k_le_of_isSumSquaresExcept (h n hn)
  · exact four_le_M (by omega)

/-! ### Four-Square Parity, Scaling, and 2-Adic Descent Lemmas -/

/-- Absolute value of an odd integer is an odd natural number. -/
private theorem odd_natAbs_of_odd {x : ℤ} (hx : Odd x) : Odd x.natAbs := by
  rcases hx with ⟨k, rfl⟩
  rw [Nat.odd_iff]
  omega

/-- Any `n < ρ²` is automatically a sum of 4 squares in `S_ρ` by Lagrange's four-square theorem. -/
theorem isSumSquaresExcept_four_of_lt_sq {ρ n : ℕ} (hn : n < ρ ^ 2) :
    IsSumSquaresExcept ρ n 4 := by
  obtain ⟨a, b, c, d, hsum⟩ := Nat.sum_four_squares n
  rw [isSumSquaresExcept_four_iff]
  refine ⟨a, b, c, d, ?_, ?_, ?_, ?_, hsum⟩
  all_goals intro heq; subst heq; nlinarith

/-- If `n ≡ 3 (mod 8)` and `ρ` is even and positive, then `n` is a sum of 4 squares in `S_ρ`
(using `0` and three odd integers). -/
theorem isSumSquaresExcept_four_of_mod_eight_eq_three_of_even {ρ n : ℕ}
    (hρ : 0 < ρ) (heven : Even ρ) (hn : n % 8 = 3) :
    IsSumSquaresExcept ρ n 4 := by
  obtain ⟨x, y, z, hx, hy, hz, hxyz⟩ :=
    Nat.exists_odd_sq_add_sq_add_sq_eq_eight_mul_add_three (n / 8)
  refine isSumSquaresExcept_four_of_int (a := 0) (b := x) (c := y) (d := z)
    (by simp; omega) ?_ ?_ ?_ ?_
  · intro heq; rcases heven with ⟨r, rfl⟩
    have hxodd : Odd x.natAbs := odd_natAbs_of_odd hx
    rw [heq] at hxodd; exact Nat.not_odd_iff_even.mpr ⟨r, rfl⟩ hxodd
  · intro heq; rcases heven with ⟨r, rfl⟩
    have hyodd : Odd y.natAbs := odd_natAbs_of_odd hy
    rw [heq] at hyodd; exact Nat.not_odd_iff_even.mpr ⟨r, rfl⟩ hyodd
  · intro heq; rcases heven with ⟨r, rfl⟩
    have hzodd : Odd z.natAbs := odd_natAbs_of_odd hz
    rw [heq] at hzodd; exact Nat.not_odd_iff_even.mpr ⟨r, rfl⟩ hzodd
  · have hdiv : 8 * ((n / 8 : ℕ) : ℤ) + 3 = (n : ℤ) := by omega
    linarith

/-- If `n ≡ 7 (mod 8)` and `ρ ≥ 4` is even, then `n` is a sum of 4 squares in `S_ρ`
(using `2` and three odd integers). -/
theorem isSumSquaresExcept_four_of_mod_eight_eq_seven_of_even {ρ n : ℕ}
    (hρ : 4 ≤ ρ) (heven : Even ρ) (hn : n % 8 = 7) :
    IsSumSquaresExcept ρ n 4 := by
  obtain ⟨x, y, z, hx, hy, hz, hxyz⟩ :=
    Nat.exists_odd_sq_add_sq_add_sq_eq_eight_mul_add_three (n / 8)
  refine isSumSquaresExcept_four_of_int (a := 2) (b := x) (c := y) (d := z)
    (by simp; omega) ?_ ?_ ?_ ?_
  · intro heq; rcases heven with ⟨r, rfl⟩
    have hxodd : Odd x.natAbs := odd_natAbs_of_odd hx
    rw [heq] at hxodd; exact Nat.not_odd_iff_even.mpr ⟨r, rfl⟩ hxodd
  · intro heq; rcases heven with ⟨r, rfl⟩
    have hyodd : Odd y.natAbs := odd_natAbs_of_odd hy
    rw [heq] at hyodd; exact Nat.not_odd_iff_even.mpr ⟨r, rfl⟩ hyodd
  · intro heq; rcases heven with ⟨r, rfl⟩
    have hzodd : Odd z.natAbs := odd_natAbs_of_odd hz
    rw [heq] at hzodd; exact Nat.not_odd_iff_even.mpr ⟨r, rfl⟩ hzodd
  · have hdiv : 8 * ((n / 8 : ℕ) : ℤ) + 7 = (n : ℤ) := by omega
    linarith

/-- Every `n ≡ 4 (mod 8)` is a sum of four odd squares. -/
theorem exists_four_odd_squares_of_mod_eight_eq_four {n : ℕ} (hn : n % 8 = 4) :
    ∃ a b c d : ℕ, Odd a ∧ Odd b ∧ Odd c ∧ Odd d ∧ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n := by
  obtain ⟨x, y, z, hx, hy, hz, hxyz⟩ :=
    Nat.exists_odd_sq_add_sq_add_sq_eq_eight_mul_add_three (n / 8)
  refine ⟨1, x.natAbs, y.natAbs, z.natAbs, odd_one,
    odd_natAbs_of_odd hx, odd_natAbs_of_odd hy, odd_natAbs_of_odd hz, ?_⟩
  zify
  simp only [sq_abs]
  have hdiv : 8 * ((n / 8 : ℕ) : ℤ) + 4 = (n : ℤ) := by omega
  linarith

/-- If `n ≡ 4 (mod 8)` and `ρ` is even, then `n` is a sum of 4 squares in `S_ρ`. -/
theorem isSumSquaresExcept_four_of_mod_eight_eq_four_of_even {ρ n : ℕ}
    (heven : Even ρ) (hn : n % 8 = 4) : IsSumSquaresExcept ρ n 4 := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hsum⟩ := exists_four_odd_squares_of_mod_eight_eq_four hn
  rw [isSumSquaresExcept_four_iff]
  refine ⟨a, b, c, d, ?_, ?_, ?_, ?_, hsum⟩
  all_goals intro heq; subst heq; exact (Nat.not_odd_iff_even.mpr heven) ‹Odd _›

/-- If `4 ∣ n` and `ρ` is odd, then `n` is a sum of 4 squares in `S_ρ` (all four bases even). -/
theorem isSumSquaresExcept_four_of_four_dvd_of_odd {ρ n : ℕ}
    (hodd : Odd ρ) (hdvd : 4 ∣ n) : IsSumSquaresExcept ρ n 4 := by
  obtain ⟨m, rfl⟩ := hdvd
  obtain ⟨a, b, c, d, hsum⟩ := Nat.sum_four_squares m
  rw [isSumSquaresExcept_four_iff]
  refine ⟨2 * a, 2 * b, 2 * c, 2 * d, ?_, ?_, ?_, ?_, by linarith⟩
  all_goals intro heq; rw [← heq] at hodd; exact Nat.not_odd_iff_even.mpr (even_two_mul _) hodd

/-- If `8 ∣ a² + b² + c² + d²`, then `a, b, c, d` are all even. -/
theorem even_of_eight_dvd_sum_four_sq {a b c d : ℕ}
    (h8 : 8 ∣ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) :
    Even a ∧ Even b ∧ Even c ∧ Even d := by
  have ha := Nat.sq_emod_eight_mem a
  have hb := Nat.sq_emod_eight_mem b
  have hc := Nat.sq_emod_eight_mem c
  have hd := Nat.sq_emod_eight_mem d
  have hmod : (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) % 8 = 0 := Nat.mod_eq_zero_of_dvd h8
  have ha0 : a ^ 2 % 8 ≠ 1 := by omega
  have hb0 : b ^ 2 % 8 ≠ 1 := by omega
  have hc0 : c ^ 2 % 8 ≠ 1 := by omega
  have hd0 : d ^ 2 % 8 ≠ 1 := by omega
  have to_even : ∀ x : ℕ, x ^ 2 % 8 ≠ 1 → Even x := fun x hx ↦ by
    rcases Nat.even_or_odd x with he | ho
    · exact he
    · exact absurd (Nat.odd_sq_emod_eight ho) hx
  exact ⟨to_even a ha0, to_even b hb0, to_even c hc0, to_even d hd0⟩

/-- If `2 ∣ t`, then `4 * t` is a sum of 4 squares in `S_{2 * ρ}` iff `t` is a sum of 4 squares
in `S_ρ` (2-adic descent for `8 ∣ 4 * t`). -/
theorem isSumSquaresExcept_four_four_mul_iff {ρ t : ℕ} (ht : 2 ∣ t) :
    IsSumSquaresExcept (2 * ρ) (4 * t) 4 ↔ IsSumSquaresExcept ρ t 4 := by
  constructor
  · intro h
    rw [isSumSquaresExcept_four_iff] at h ⊢
    rcases h with ⟨a, b, c, d, ha, hb, hc, hd, hsum⟩
    have h8 : 8 ∣ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
      rcases ht with ⟨u, rfl⟩
      rw [hsum]; exact ⟨u, by ring⟩
    obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩, ⟨c', hc'⟩, ⟨d', hd'⟩⟩ := even_of_eight_dvd_sum_four_sq h8
    refine ⟨a', b', c', d', by omega, by omega, by omega, by omega, ?_⟩
    nlinarith
  · intro h
    simpa [show (2 : ℕ) ^ 2 = 4 by decide] using h.mul_sq (s := 2) (by decide)

/-- Iterated 2-adic descent: if `2 ∣ t`, then `4^s * t` is a sum of 4 squares in `S_{2^s * ρ}`
iff `t` is a sum of 4 squares in `S_ρ`. -/
theorem isSumSquaresExcept_four_four_pow_mul_iff {ρ t : ℕ} (ht : 2 ∣ t) (s : ℕ) :
    IsSumSquaresExcept (2 ^ s * ρ) (4 ^ s * t) 4 ↔ IsSumSquaresExcept ρ t 4 := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h2 : 2 ∣ 4 ^ s * t := dvd_mul_of_dvd_right ht _
    have hpow2 : 2 ^ (s + 1) * ρ = 2 * (2 ^ s * ρ) := by ring
    have hpow4 : 4 ^ (s + 1) * t = 4 * (4 ^ s * t) := by ring
    rw [hpow2, hpow4, isSumSquaresExcept_four_four_mul_iff h2, ih]

/-- Every positive integer `n` factors as `4 ^ s * t` with `0 < t` and `¬ 4 ∣ t`. -/
theorem exists_four_pow_mul_not_four_dvd {n : ℕ} (hn : 0 < n) :
    ∃ s t : ℕ, 0 < t ∧ ¬ 4 ∣ t ∧ n = 4 ^ s * t := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h4 : 4 ∣ n
    · obtain ⟨m, rfl⟩ := h4
      have hm_pos : 0 < m := by omega
      obtain ⟨s, t, ht_pos, ht4, hmt⟩ := ih m (by omega) hm_pos
      exact ⟨s + 1, t, ht_pos, ht4, by rw [hmt]; ring⟩
    · exact ⟨0, n, hn, h4, by simp⟩

/-- Every positive integer `ρ` factors as `2 ^ k * r` with `Odd r`. -/
theorem exists_two_pow_mul_odd {ρ : ℕ} (hρ : 0 < ρ) :
    ∃ k r : ℕ, Odd r ∧ ρ = 2 ^ k * r := by
  induction ρ using Nat.strong_induction_on with
  | ind ρ ih =>
    by_cases h2 : 2 ∣ ρ
    · obtain ⟨m, rfl⟩ := h2
      have hm_pos : 0 < m := by omega
      obtain ⟨k, r, hr, hmr⟩ := ih m (by omega) hm_pos
      exact ⟨k + 1, r, hr, by rw [hmr]; ring⟩
    · exact ⟨0, ρ, Nat.not_even_iff_odd.mp (by simpa [even_iff_two_dvd] using h2), by simp⟩

/-! ### Reusable `d`-Shift Three-Square Replacement Lemmas -/

/-- If `n ≥ d²`, `d ≠ ρ`, `n - d²` is a sum of 3 squares, and `ρ² + d²`, `2ρ² + d²`, `3ρ² + d²`
are sums of `2`, `3`, `4` squares in `S_ρ` respectively, then `n` is a sum of 4 squares in `S_ρ`. -/
theorem isSumSquaresExcept_four_of_shift {ρ n d : ℕ}
    (hd_ne : d ≠ ρ) (hd_le : d ^ 2 ≤ n)
    (h3 : (n - d ^ 2).IsSumThreeSquares)
    (hr2 : IsSumSquaresExcept ρ (ρ ^ 2 + d ^ 2) 2)
    (hr3 : IsSumSquaresExcept ρ (2 * ρ ^ 2 + d ^ 2) 3)
    (hr4 : IsSumSquaresExcept ρ (3 * ρ ^ 2 + d ^ 2) 4) :
    IsSumSquaresExcept ρ n 4 := by
  obtain ⟨x, y, z, hxyz⟩ := (Nat.isSumThreeSquares_iff (n - d ^ 2)).mp h3
  have hn_eq : x ^ 2 + y ^ 2 + z ^ 2 + d ^ 2 = n := by omega
  by_cases hx : x = ρ <;> by_cases hy : y = ρ <;> by_cases hz : z = ρ
  · rw [hx, hy, hz] at hn_eq
    have : 3 * ρ ^ 2 + d ^ 2 = n := by linarith
    rwa [← this]
  · subst hx hy
    obtain ⟨u, v, w, hu, hv, hw, huvw⟩ := isSumSquaresExcept_three_iff.mp hr3
    exact isSumSquaresExcept_four_iff.mpr ⟨z, u, v, w, hz, hu, hv, hw, by linarith⟩
  · subst hx hz
    obtain ⟨u, v, w, hu, hv, hw, huvw⟩ := isSumSquaresExcept_three_iff.mp hr3
    exact isSumSquaresExcept_four_iff.mpr ⟨y, u, v, w, hy, hu, hv, hw, by linarith⟩
  · subst hx
    obtain ⟨u, v, hu, hv, huv⟩ := isSumSquaresExcept_two_iff.mp hr2
    exact isSumSquaresExcept_four_iff.mpr ⟨y, z, u, v, hy, hz, hu, hv, by linarith⟩
  · subst hy hz
    obtain ⟨u, v, w, hu, hv, hw, huvw⟩ := isSumSquaresExcept_three_iff.mp hr3
    exact isSumSquaresExcept_four_iff.mpr ⟨x, u, v, w, hx, hu, hv, hw, by linarith⟩
  · subst hy
    obtain ⟨u, v, hu, hv, huv⟩ := isSumSquaresExcept_two_iff.mp hr2
    exact isSumSquaresExcept_four_iff.mpr ⟨x, z, u, v, hx, hz, hu, hv, by linarith⟩
  · subst hz
    obtain ⟨u, v, hu, hv, huv⟩ := isSumSquaresExcept_two_iff.mp hr2
    exact isSumSquaresExcept_four_iff.mpr ⟨x, y, u, v, hx, hy, hu, hv, by linarith⟩
  · exact isSumSquaresExcept_four_iff.mpr ⟨x, y, z, d, hx, hy, hz, hd_ne, hn_eq⟩

/-- Variant of `isSumSquaresExcept_four_of_shift` when `3 * ρ² + d² ≠ n` (e.g. by mod-4
obstruction), so the `hr4` replacement is unnecessary. -/
theorem isSumSquaresExcept_four_of_shift_of_ne_three_sq {ρ n d : ℕ}
    (hd_ne : d ≠ ρ) (hd_le : d ^ 2 ≤ n)
    (h3 : (n - d ^ 2).IsSumThreeSquares)
    (hr2 : IsSumSquaresExcept ρ (ρ ^ 2 + d ^ 2) 2)
    (hr3 : IsSumSquaresExcept ρ (2 * ρ ^ 2 + d ^ 2) 3)
    (hne4 : 3 * ρ ^ 2 + d ^ 2 ≠ n) :
    IsSumSquaresExcept ρ n 4 := by
  obtain ⟨x, y, z, hxyz⟩ := (Nat.isSumThreeSquares_iff (n - d ^ 2)).mp h3
  have hn_eq : x ^ 2 + y ^ 2 + z ^ 2 + d ^ 2 = n := by omega
  by_cases hx : x = ρ <;> by_cases hy : y = ρ <;> by_cases hz : z = ρ
  · subst hx hy hz; exfalso; exact hne4 (by linarith)
  · subst hx hy
    obtain ⟨u, v, w, hu, hv, hw, huvw⟩ := isSumSquaresExcept_three_iff.mp hr3
    exact isSumSquaresExcept_four_iff.mpr ⟨z, u, v, w, hz, hu, hv, hw, by linarith⟩
  · subst hx hz
    obtain ⟨u, v, w, hu, hv, hw, huvw⟩ := isSumSquaresExcept_three_iff.mp hr3
    exact isSumSquaresExcept_four_iff.mpr ⟨y, u, v, w, hy, hu, hv, hw, by linarith⟩
  · subst hx
    obtain ⟨u, v, hu, hv, huv⟩ := isSumSquaresExcept_two_iff.mp hr2
    exact isSumSquaresExcept_four_iff.mpr ⟨y, z, u, v, hy, hz, hu, hv, by linarith⟩
  · subst hy hz
    obtain ⟨u, v, w, hu, hv, hw, huvw⟩ := isSumSquaresExcept_three_iff.mp hr3
    exact isSumSquaresExcept_four_iff.mpr ⟨x, u, v, w, hx, hu, hv, hw, by linarith⟩
  · subst hy
    obtain ⟨u, v, hu, hv, huv⟩ := isSumSquaresExcept_two_iff.mp hr2
    exact isSumSquaresExcept_four_iff.mpr ⟨x, z, u, v, hx, hz, hu, hv, by linarith⟩
  · subst hz
    obtain ⟨u, v, hu, hv, huv⟩ := isSumSquaresExcept_two_iff.mp hr2
    exact isSumSquaresExcept_four_iff.mpr ⟨x, y, u, v, hx, hy, hu, hv, by linarith⟩
  · exact isSumSquaresExcept_four_iff.mpr ⟨x, y, z, d, hx, hy, hz, hd_ne, hn_eq⟩

/-- When `m % 8 ∈ {1, 2, 3, 5, 6}`, `m` is a sum of three squares by Gauss–Legendre. -/
theorem isSumThreeSquares_of_mod_eight_good {m : ℕ}
    (hm : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) :
    m.IsSumThreeSquares := by
  rcases hm with h | h | h | h | h
  · exact Nat.isSumThreeSquares_of_mod_four_eq_one (by omega)
  · exact Nat.isSumThreeSquares_of_mod_four_eq_two (by omega)
  · exact Nat.isSumThreeSquares_of_mod_eight_eq_three h
  · exact Nat.isSumThreeSquares_of_mod_four_eq_one (by omega)
  · exact Nat.isSumThreeSquares_of_mod_four_eq_two (by omega)

end Papers.arxiv_2504_03467
