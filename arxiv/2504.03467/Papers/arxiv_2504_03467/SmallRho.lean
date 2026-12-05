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

public import Papers.arxiv_2504_03467.Defs

/-!
# Small-$\rho$ Determinations ($\rho \in \{1, 2, 3, 4, 5\}$) for `arXiv:2504.03467v1`

This module formalizes the complete determination of $k_\rho(n)$ and $M(\rho)$ for
$\rho \in \{1, 2, 3, 4, 5\}$ under standard Lean axioms:
- $M(1) = 6$, together with the full classification of $k_1(n)$ (and the $6$-square bound outside
  $I(1)$);
- $M(2) = 8$, $M(3) = 6$, $M(4) = 5$, and $M(5) = 5$, together with the exact four-square
  exceptional sets and exact classifications of $k_\rho(n)$ for every positive integer $n$.

All finite checks are kernel-verified through the computable bounded-search decider
`canSumSqExcept` with both soundness and completeness proved, combined with analytic $d$-shift
three-square reductions and $2$-adic descent lemmas from `Defs.lean`.
-/

public section

namespace Papers.arxiv_2504_03467

open Finset BigOperators

/-! ### Kernel-Reducible Integer Square Root and Bounded-Search Decider -/

/-- Binary-search step for the kernel-reducible integer square root. -/
@[expose] def isqrtSearch (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo + 1 then lo
    else
      let mid := (lo + hi) / 2
      if mid * mid ≤ n then isqrtSearch n fuel mid hi
      else isqrtSearch n fuel lo mid

/-- Kernel-reducible integer square root `⌊√n⌋`, using pure structural binary search so `decide`
reduces it in `O(log n)` steps. -/
@[expose] def isqrt (n : ℕ) : ℕ :=
  isqrtSearch n n 0 (n + 1)

/-- Loop invariant for `isqrtSearch`. -/
private theorem isqrtSearch_spec {n fuel lo hi : ℕ}
    (hlo : lo * lo ≤ n) (hhi : n < hi * hi) (hlen : hi - lo ≤ fuel + 1) :
    let r := isqrtSearch n fuel lo hi
    r * r ≤ n ∧ n < (r + 1) * (r + 1) := by
  induction fuel generalizing lo hi with
  | zero =>
    simp only [isqrtSearch]
    have hhi_le : hi ≤ lo + 1 := by omega
    exact ⟨hlo, lt_of_lt_of_le hhi (Nat.mul_le_mul hhi_le hhi_le)⟩
  | succ fuel ih =>
    simp only [isqrtSearch]
    split_ifs with hstop hmid
    · exact ⟨hlo, lt_of_lt_of_le hhi (Nat.mul_le_mul hstop hstop)⟩
    · exact ih hmid hhi (by omega)
    · exact ih hlo (Nat.lt_of_not_le hmid) (by omega)

/-- Specification of `isqrt`: `isqrt n ^ 2 ≤ n < (isqrt n + 1) ^ 2`. -/
theorem isqrt_spec (n : ℕ) : isqrt n * isqrt n ≤ n ∧ n < (isqrt n + 1) * (isqrt n + 1) :=
  isqrtSearch_spec (Nat.zero_le n) (by nlinarith) (by omega)

/-- Equivalence `a ≤ isqrt n ↔ a * a ≤ n`. -/
theorem le_isqrt_iff {a n : ℕ} : a ≤ isqrt n ↔ a * a ≤ n := by
  have ⟨h1, h2⟩ := isqrt_spec n
  constructor
  · intro h; exact (Nat.mul_le_mul h h).trans h1
  · intro h; by_contra hlt; have : isqrt n + 1 ≤ a := by omega
    have : (isqrt n + 1) * (isqrt n + 1) ≤ a * a := Nat.mul_le_mul this this
    omega

/-- If `a * a = n`, then `isqrt n = a`. -/
theorem isqrt_eq_of_sq {a n : ℕ} (h : a * a = n) : isqrt n = a := by
  have ⟨h1, h2⟩ := isqrt_spec n
  nlinarith

/-- Check whether `p x = true` for some `x` in the half-open interval `[lo, lo + len)`,
searching downwards from `lo + len - 1` to `lo`. -/
@[expose] def anyRange (p : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => false
  | len + 1 => p (lo + len) || anyRange p lo len

/-- Characterization of `anyRange p lo len = true`. -/
theorem anyRange_eq_true {p : ℕ → Bool} {lo len : ℕ} :
    anyRange p lo len = true ↔ ∃ x, lo ≤ x ∧ x < lo + len ∧ p x = true := by
  induction len with
  | zero =>
    simp only [anyRange, Bool.false_eq_true, Nat.add_zero, false_iff, not_exists, not_and]
    intro x h1 h2
    omega
  | succ len ih =>
    simp only [anyRange, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨x, hx1, hx2, hp⟩)
      · exact ⟨lo + len, Nat.le_add_right _ _, Nat.lt_succ_self _, h⟩
      · exact ⟨x, hx1, Nat.lt_succ_of_lt hx2, hp⟩
    · rintro ⟨x, hx1, hx2, hp⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hx2) with rfl | hlt
      · exact Or.inl hp
      · exact Or.inr ⟨x, hx1, hlt, hp⟩

/-- Computable decider checking whether `n` is a sum of `m` squares `lo ≤ x₁ ≤ ⋯ ≤ xₘ` of
elements of `S ρ`. -/
@[expose] def canSumSqExcept (ρ n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => n == 0
  | 1, lo =>
    let s := isqrt n
    decide (lo ≤ s) && s * s == n && s != ρ
  | m + 2, lo =>
    let hi := isqrt (n / (m + 2))
    anyRange (fun x ↦ x != ρ && canSumSqExcept ρ (n - x * x) (m + 1) x) lo (hi + 1 - lo)

/-- Soundness of `canSumSqExcept`: if `canSumSqExcept ρ n m lo = true`, then `n` is a sum of `m`
squares in `S ρ`. -/
theorem canSumSqExcept_sound {ρ n m lo : ℕ} (h : canSumSqExcept ρ n m lo = true) :
    IsSumSquaresExcept ρ n m := by
  induction m generalizing n lo with
  | zero =>
    simp only [canSumSqExcept, beq_iff_eq] at h
    exact isSumSquaresExcept_zero_iff.mpr h
  | succ m ih =>
    cases m with
    | zero =>
      simp only [canSumSqExcept, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at h
      rcases h with ⟨⟨_, hsq⟩, hne⟩
      exact isSumSquaresExcept_one_iff.mpr ⟨isqrt n, hne, by simpa [sq] using hsq⟩
    | succ m =>
      simp only [canSumSqExcept, anyRange_eq_true, Bool.and_eq_true, bne_iff_ne] at h
      rcases h with ⟨x, hlo, hlt, hxne, hrec⟩
      have hxle : x ≤ isqrt (n / (m + 2)) := by omega
      have hxx_div : x * x ≤ n / (m + 2) := le_isqrt_iff.mp hxle
      have hmul_le : (m + 2) * (x * x) ≤ n :=
        (Nat.mul_le_mul_left (m + 2) hxx_div).trans (Nat.mul_div_le n (m + 2))
      have hxx_le : x * x ≤ n := by nlinarith
      have hadd := (ih hrec).add_sq hxne
      have hsum : n - x * x + x ^ 2 = n := by
        rw [sq]
        exact Nat.sub_add_cancel hxx_le
      rwa [hsum] at hadd

/-- Strong completeness helper for `canSumSqExcept` with lower bound `lo`. -/
private theorem canSumSqExcept_complete_aux {ρ n m lo : ℕ}
    (h : ∃ x : Fin m → ℕ, (∀ i, lo ≤ x i ∧ x i ≠ ρ) ∧ (∑ i, x i ^ 2) = n) :
    canSumSqExcept ρ n m lo = true := by
  induction m generalizing n lo with
  | zero =>
    rcases h with ⟨_, _, hsum⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    simp [canSumSqExcept, hsum.symm]
  | succ m ih =>
    cases m with
    | zero =>
      rcases h with ⟨x, hx, hsum⟩
      have h0 := hx 0
      have hsq : x 0 * x 0 = n := by simpa [sq] using hsum
      have hsqrt : isqrt n = x 0 := isqrt_eq_of_sq hsq
      simp [canSumSqExcept, hsqrt, h0.1, h0.2, hsq]
    | succ m =>
      rcases h with ⟨x, hx, hsum⟩
      obtain ⟨i₀, -, hmin⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
      set a := x i₀
      have ha_lo : lo ≤ a := (hx i₀).1
      have ha_ne : a ≠ ρ := (hx i₀).2
      have hmul_le : (m + 2) * (a * a) ≤ n := by
        calc
          (m + 2) * (a * a) = ∑ _ : Fin (m + 2), a ^ 2 := by
            simp [sq, Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ i : Fin (m + 2), x i ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hle : a ≤ x i := hmin i (Finset.mem_univ i)
            nlinarith
          _ = n := hsum
      have ha_div : a * a ≤ n / (m + 2) := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
      have ha_hi : a ≤ isqrt (n / (m + 2)) := le_isqrt_iff.mpr ha_div
      have hsplit : a ^ 2 + ∑ j : Fin (m + 1), x (i₀.succAbove j) ^ 2 = n := by
        rw [← hsum]
        exact (Fin.sum_univ_succAbove (fun i ↦ x i ^ 2) i₀).symm
      have hrec_sum : (∑ j : Fin (m + 1), x (i₀.succAbove j) ^ 2) = n - a * a := by
        rw [sq] at hsplit
        omega
      have hrec : canSumSqExcept ρ (n - a * a) (m + 1) a = true :=
        ih ⟨fun j ↦ x (i₀.succAbove j),
          fun j ↦ ⟨hmin _ (Finset.mem_univ _), (hx _).2⟩, hrec_sum⟩
      simp only [canSumSqExcept, anyRange_eq_true, Bool.and_eq_true, bne_iff_ne]
      exact ⟨a, ha_lo, by omega, ha_ne, hrec⟩

/-- Completeness of `canSumSqExcept`: if `n` is a sum of `m` squares in `S ρ`, then
`canSumSqExcept ρ n m 0 = true`. -/
theorem canSumSqExcept_complete {ρ n m : ℕ} (h : IsSumSquaresExcept ρ n m) :
    canSumSqExcept ρ n m 0 = true := by
  rcases isSumSquaresExcept_iff.mp h with ⟨x, hx, hsum⟩
  exact canSumSqExcept_complete_aux ⟨x, fun i ↦ ⟨Nat.zero_le _, mem_S_iff.mp (hx i)⟩, hsum⟩

/-- Equivalence between `IsSumSquaresExcept ρ n m` and `canSumSqExcept ρ n m 0 = true`. -/
theorem isSumSquaresExcept_iff_canSumSqExcept {ρ n m : ℕ} :
    IsSumSquaresExcept ρ n m ↔ canSumSqExcept ρ n m 0 = true :=
  ⟨canSumSqExcept_complete, canSumSqExcept_sound⟩

/-! ### Finite Range and List Verification Helpers -/

/-- Balanced binary-tree checker verifying `p n = true` for all `n ∈ [lo, lo + 2 ^ d)`
with recursion depth `d`. -/
private def allPow2 (p : ℕ → Bool) : ℕ → ℕ → Bool
  | lo, 0 => p lo
  | lo, d + 1 => allPow2 p lo d && allPow2 p (lo + 2 ^ d) d

/-- Characterization of `allPow2 p lo d = true`. -/
private theorem allPow2_eq_true {p : ℕ → Bool} {lo d : ℕ} :
    allPow2 p lo d = true ↔ ∀ n, lo ≤ n → n < lo + 2 ^ d → p n = true := by
  induction d generalizing lo with
  | zero =>
    simp only [allPow2, pow_zero]
    constructor
    · intro h n h1 h2
      have : n = lo := by omega
      rwa [this]
    · intro h
      exact h lo (le_refl _) (by omega)
  | succ d ih =>
    simp only [allPow2, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ n hn1 hn2
      by_cases hmid : n < lo + 2 ^ d
      · exact h1 n hn1 hmid
      · exact h2 n (by omega) (by rw [pow_succ] at hn2; omega)
    · intro h
      refine ⟨fun n hn1 hn2 ↦ h n hn1 (by rw [pow_succ]; omega),
        fun n hn1 hn2 ↦ h n (by omega) (by rw [pow_succ]; omega)⟩

/-- Extract `IsSumSquaresExcept ρ n m` for `n ∈ L` from a list-wide `decide` check. -/
private theorem isSumSquaresExcept_of_list_all {ρ m : ℕ} {L : List ℕ}
    (hL : L.all (fun n ↦ canSumSqExcept ρ n m 0) = true) {n : ℕ} (hn : n ∈ L) :
    IsSumSquaresExcept ρ n m :=
  canSumSqExcept_sound (List.all_eq_true.mp hL n hn)

/-- Extract `¬ IsSumSquaresExcept ρ n m` for `n ∈ L` from a list-wide `decide` check. -/
private theorem not_isSumSquaresExcept_of_list_all {ρ m : ℕ} {L : List ℕ}
    (hL : L.all (fun n ↦ !canSumSqExcept ρ n m 0) = true) {n : ℕ} (hn : n ∈ L) :
    ¬ IsSumSquaresExcept ρ n m := by
  intro hrep
  have hfalse := List.all_eq_true.mp hL n hn
  rw [canSumSqExcept_complete hrep] at hfalse
  cases hfalse

/-- Deduce `k ρ n = m + 1` for every `n ∈ L` from two list-wide `decide` checks. -/
private theorem k_eq_succ_of_list_all {ρ m : ℕ} (hρ : 0 < ρ) {L : List ℕ}
    (hpos : L.all (fun n ↦ canSumSqExcept ρ n (m + 1) 0) = true)
    (hneg : L.all (fun n ↦ !canSumSqExcept ρ n m 0) = true)
    {n : ℕ} (hn : n ∈ L) :
    k ρ n = ((m + 1 : ℕ) : ℕ∞) := by
  rw [k_eq_succ_iff hρ]
  exact ⟨isSumSquaresExcept_of_list_all hpos hn, not_isSumSquaresExcept_of_list_all hneg hn⟩

/-! ### Case $\rho = 1$ -/

/-- Exact characterization of four-square representability in $S_1$ for positive integers:
every positive integer outside the $18$-element exceptional set is a sum of four squares in
$S_1$. -/
theorem isSumSquaresExcept_one_four_iff {n : ℕ} (hn : 0 < n) :
    IsSumSquaresExcept 1 n 4 ↔
      n ∉ ({1, 2, 3, 5, 6, 7, 10, 11, 14, 15, 19, 23, 30, 35, 39, 46, 51, 55} : Finset ℕ) := by
  let excL : List ℕ := [1, 2, 3, 5, 6, 7, 10, 11, 14, 15, 19, 23, 30, 35, 39, 46, 51, 55]
  constructor
  · intro hrep hmem
    have hneg : excL.all (fun m ↦ !canSumSqExcept 1 m 4 0) = true := by decide
    have hmL : n ∈ excL := by simpa [excL] using hmem
    exact not_isSumSquaresExcept_of_list_all hneg hmL hrep
  · intro hnot
    by_cases h4 : 4 ∣ n
    · exact isSumSquaresExcept_four_of_four_dvd_of_odd odd_one h4
    · by_cases h169 : 169 ≤ n ∧ n % 8 = 7
      · refine isSumSquaresExcept_four_of_shift (d := 13) (by decide) (by omega) ?_ ?_ ?_ ?_
        · exact isSumThreeSquares_of_mod_eight_good (by omega)
        · exact isSumSquaresExcept_two_iff.mpr ⟨7, 11, by decide, by decide, by decide⟩
        · exact isSumSquaresExcept_three_iff.mpr
            ⟨3, 9, 9, by decide, by decide, by decide, by decide⟩
        · exact isSumSquaresExcept_four_iff.mpr
            ⟨0, 6, 6, 10, by decide, by decide, by decide, by decide, by decide⟩
      · by_cases h64 : 64 ≤ n ∧ n % 8 ≠ 7
        · refine isSumSquaresExcept_four_of_shift (d := 8) (by decide) (by omega) ?_ ?_ ?_ ?_
          · exact isSumThreeSquares_of_mod_eight_good (by omega)
          · exact isSumSquaresExcept_two_iff.mpr ⟨4, 7, by decide, by decide, by decide⟩
          · exact isSumSquaresExcept_three_iff.mpr
              ⟨4, 5, 5, by decide, by decide, by decide, by decide⟩
          · exact isSumSquaresExcept_four_iff.mpr
              ⟨0, 3, 3, 7, by decide, by decide, by decide, by decide, by decide⟩
        · have hall : allPow2
              (fun m ↦ decide (169 ≤ m) || m % 4 == 0 || (decide (64 ≤ m) && m % 8 != 7) ||
                excL.contains m || canSumSqExcept 1 m 4 0) 1 8 = true := by decide
          have hm := allPow2_eq_true.mp hall n hn (by omega)
          have hnotL : n ∉ excL := by simpa [excL] using hnot
          have hlt169 : ¬ 169 ≤ n := by omega
          have hmod4 : n % 4 ≠ 0 := by omega
          exact canSumSqExcept_sound (by simpa [hlt169, hmod4, h64, hnotL] using hm)

/-- Complete classification of $k_1(n)$ for all positive integers $n$. -/
theorem k_one_classification {n : ℕ} (hn : 0 < n) :
    (n ∈ ({1, 2, 3, 5, 6, 7, 10, 11, 14, 15, 19, 23} : Finset ℕ) → k 1 n = ⊤) ∧
    (n ∈ ({39, 55} : Finset ℕ) → k 1 n = 6) ∧
    (n ∈ ({30, 35, 46, 51} : Finset ℕ) → k 1 n = 5) ∧
    (n ∉ ({1, 2, 3, 5, 6, 7, 10, 11, 14, 15, 19, 23, 30, 35, 39, 46, 51, 55} : Finset ℕ) →
      k 1 n ≤ 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hmem
    have hI : n ∈ I 1 := by
      rw [I_one]
      simpa using hmem
    exact (mem_I_iff.mp hI).2
  · intro hmem
    have hpos : ([39, 55] : List ℕ).all (fun m ↦ canSumSqExcept 1 m 6 0) = true := by decide
    have hneg : ([39, 55] : List ℕ).all (fun m ↦ !canSumSqExcept 1 m 5 0) = true := by decide
    exact k_eq_succ_of_list_all (m := 5) (by decide) hpos hneg (by simpa using hmem)
  · intro hmem
    have hpos : ([30, 35, 46, 51] : List ℕ).all (fun m ↦ canSumSqExcept 1 m 5 0) = true := by
      decide
    have hneg : ([30, 35, 46, 51] : List ℕ).all (fun m ↦ !canSumSqExcept 1 m 4 0) = true := by
      decide
    exact k_eq_succ_of_list_all (m := 4) (by decide) hpos hneg (by simpa using hmem)
  · intro hnot
    exact k_le_of_isSumSquaresExcept ((isSumSquaresExcept_one_four_iff hn).mpr hnot)

/-- Every positive integer outside $I(1)$ is a sum of six squares of integers in $S_1$, and
$M(1) = 6$. -/
theorem theorem_2_2 :
    (∀ n : ℕ, 0 < n → n ∉ I 1 → IsSumSquaresExcept 1 n 6) ∧ M 1 = 6 := by
  have hle : ∀ n : ℕ, 0 < n → n ∉ I 1 → k 1 n ≤ 6 := by
    intro n hn hnotI
    obtain ⟨-, h6, h5, h4⟩ := k_one_classification hn
    by_cases hA : n ∈ ({39, 55} : Finset ℕ)
    · rw [h6 hA]
    · by_cases hB : n ∈ ({30, 35, 46, 51} : Finset ℕ)
      · rw [h5 hB]; decide
      · have hnotI' : n ∉ ({1, 2, 3, 5, 6, 7, 10, 11, 14, 15, 19, 23} : Finset ℕ) := by
          intro hmem
          apply hnotI
          rw [I_one]
          simpa using hmem
        have hnotAll :
            n ∉ ({1, 2, 3, 5, 6, 7, 10, 11, 14, 15, 19, 23, 30, 35, 39, 46, 51, 55} : Finset ℕ) :=
          by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB hnotI' ⊢
            omega
        exact (h4 hnotAll).trans (by decide)
  refine ⟨fun n hn hnotI ↦ (k_le_iff (by decide)).mp (hle n hn hnotI), ?_⟩
  refine M_eq_of_bounds hle ⟨39, by decide, ?_, ?_⟩
  · rw [I_one]; simp
  · have h39 := (k_one_classification (n := 39) (by decide)).2.1 (by simp)
    rw [h39]

/-! ### Case $\rho = 2$ -/

/-- Exact characterization of four-square representability in $S_2$ for positive integers. -/
theorem isSumSquaresExcept_two_four_iff {n : ℕ} (hn : 0 < n) :
    IsSumSquaresExcept 2 n 4 ↔
      n ∉ ({5, 6, 7, 8, 13, 14, 15, 21, 22, 23, 24, 29, 30, 31, 40, 56, 120, 184} : Finset ℕ) := by
  let excOddL : List ℕ := [5, 6, 7, 13, 14, 15, 21, 22, 23, 29, 30, 31]
  by_cases h4 : 4 ∣ n
  · obtain ⟨m, rfl⟩ := h4
    have hm_pos : 0 < m := by omega
    by_cases hm4 : 4 ∣ m
    · obtain ⟨r, rfl⟩ := hm4
      have hrep : IsSumSquaresExcept 2 (4 * (4 * r)) 4 := by
        obtain ⟨a, b, c, d, hsum⟩ := Nat.sum_four_squares r
        exact isSumSquaresExcept_four_iff.mpr
          ⟨4 * a, 4 * b, 4 * c, 4 * d, by omega, by omega, by omega, by omega, by linarith⟩
      have hnot :
          4 * (4 * r) ∉
            ({5, 6, 7, 8, 13, 14, 15, 21, 22, 23, 24, 29, 30, 31, 40, 56, 120, 184} : Finset ℕ) :=
        by simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      exact iff_of_true hrep hnot
    · by_cases hm2 : 2 ∣ m
      · have hdesc : IsSumSquaresExcept 2 (4 * m) 4 ↔ IsSumSquaresExcept 1 m 4 := by
          simpa using isSumSquaresExcept_four_four_mul_iff (ρ := 1) (t := m) hm2
        rw [hdesc, isSumSquaresExcept_one_four_iff hm_pos]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      · have hmod : (4 * m) % 8 = 4 := by omega
        have hrep : IsSumSquaresExcept 2 (4 * m) 4 :=
          isSumSquaresExcept_four_of_mod_eight_eq_four_of_even even_two hmod
        have hnot :
            4 * m ∉
              ({5, 6, 7, 8, 13, 14, 15, 21, 22, 23, 24, 29, 30, 31, 40, 56, 120, 184} : Finset ℕ) :=
          by simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        exact iff_of_true hrep hnot
  · constructor
    · intro hrep hmem
      have hmL : n ∈ excOddL := by
        simp only [excOddL, List.mem_cons, List.not_mem_nil, or_false]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        omega
      have hneg : excOddL.all (fun m ↦ !canSumSqExcept 2 m 4 0) = true := by decide
      exact not_isSumSquaresExcept_of_list_all hneg hmL hrep
    · intro hnot
      by_cases h81 : 81 ≤ n ∧ n % 8 = 7
      · refine isSumSquaresExcept_four_of_shift (d := 9) (by decide) (by omega) ?_ ?_ ?_ ?_
        · exact isSumThreeSquares_of_mod_eight_good (by omega)
        · exact isSumSquaresExcept_two_iff.mpr ⟨6, 7, by decide, by decide, by decide⟩
        · exact isSumSquaresExcept_three_iff.mpr
            ⟨0, 5, 8, by decide, by decide, by decide, by decide⟩
        · exact isSumSquaresExcept_four_iff.mpr
            ⟨4, 4, 5, 6, by decide, by decide, by decide, by decide, by decide⟩
      · by_cases h256 : 256 ≤ n ∧ n % 8 ≠ 7
        · refine isSumSquaresExcept_four_of_shift (d := 16) (by decide) (by omega) ?_ ?_ ?_ ?_
          · exact isSumThreeSquares_of_mod_eight_good (by omega)
          · exact isSumSquaresExcept_two_iff.mpr ⟨8, 14, by decide, by decide, by decide⟩
          · exact isSumSquaresExcept_three_iff.mpr
              ⟨8, 10, 10, by decide, by decide, by decide, by decide⟩
          · exact isSumSquaresExcept_four_iff.mpr
              ⟨0, 6, 6, 14, by decide, by decide, by decide, by decide, by decide⟩
        · have hall : allPow2
              (fun m ↦ m % 4 == 0 || (decide (81 ≤ m) && m % 8 == 7) || excOddL.contains m ||
                canSumSqExcept 2 m 4 0) 0 8 = true := by decide
          have hm := allPow2_eq_true.mp hall n (Nat.zero_le n) (by omega)
          have hnotL : n ∉ excOddL := by
            intro hmem
            apply hnot
            simp only [excOddL, List.mem_cons, List.not_mem_nil, or_false] at hmem
            simp only [Finset.mem_insert, Finset.mem_singleton]
            omega
          have hmod4 : n % 4 ≠ 0 := by omega
          exact canSumSqExcept_sound (by simpa [hmod4, h81, hnotL] using hm)

/-- Complete classification of $k_2(n)$ for all positive integers $n$. -/
theorem k_two_classification {n : ℕ} (hn : 0 < n) :
    (n ∈ ({8, 24} : Finset ℕ) → k 2 n = 8) ∧
    (n ∈ ({7, 15, 23, 31} : Finset ℕ) → k 2 n = 7) ∧
    (n ∈ ({6, 14, 22, 30} : Finset ℕ) → k 2 n = 6) ∧
    (n ∈ ({5, 13, 21, 29, 40, 56, 120, 184} : Finset ℕ) → k 2 n = 5) ∧
    (n ∉ ({5, 6, 7, 8, 13, 14, 15, 21, 22, 23, 24, 29, 30, 31, 40, 56, 120, 184} : Finset ℕ) →
      k 2 n ≤ 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hmem
    have hpos : ([8, 24] : List ℕ).all (fun m ↦ canSumSqExcept 2 m 8 0) = true := by decide
    have hneg : ([8, 24] : List ℕ).all (fun m ↦ !canSumSqExcept 2 m 7 0) = true := by decide
    exact k_eq_succ_of_list_all (m := 7) (by decide) hpos hneg (by simpa using hmem)
  · intro hmem
    have hpos : ([7, 15, 23, 31] : List ℕ).all (fun m ↦ canSumSqExcept 2 m 7 0) = true := by decide
    have hneg : ([7, 15, 23, 31] : List ℕ).all (fun m ↦ !canSumSqExcept 2 m 6 0) = true := by
      decide
    exact k_eq_succ_of_list_all (m := 6) (by decide) hpos hneg (by simpa using hmem)
  · intro hmem
    have hpos : ([6, 14, 22, 30] : List ℕ).all (fun m ↦ canSumSqExcept 2 m 6 0) = true := by decide
    have hneg : ([6, 14, 22, 30] : List ℕ).all (fun m ↦ !canSumSqExcept 2 m 5 0) = true := by
      decide
    exact k_eq_succ_of_list_all (m := 5) (by decide) hpos hneg (by simpa using hmem)
  · intro hmem
    refine (k_eq_succ_iff (m := 4) (by decide : 0 < 2)).mpr ⟨?_, ?_⟩
    · have hpos :
          ([5, 13, 21, 29, 40, 56, 120, 184] : List ℕ).all (fun m ↦ canSumSqExcept 2 m 5 0) =
            true := by decide
      exact isSumSquaresExcept_of_list_all hpos (by simpa using hmem)
    · rw [isSumSquaresExcept_two_four_iff hn, not_not]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
      omega
  · intro hnot
    exact k_le_of_isSumSquaresExcept ((isSumSquaresExcept_two_four_iff hn).mpr hnot)

/-- Value of the invariant $M(2) = 8$. -/
theorem M_two : M 2 = 8 := by
  have hle : ∀ n : ℕ, 0 < n → n ∉ I 2 → k 2 n ≤ 8 := by
    intro n hn _
    obtain ⟨h8, h7, h6, h5, h4⟩ := k_two_classification hn
    by_cases hA : n ∈ ({8, 24} : Finset ℕ)
    · rw [h8 hA]
    · by_cases hB : n ∈ ({7, 15, 23, 31} : Finset ℕ)
      · rw [h7 hB]; decide
      · by_cases hC : n ∈ ({6, 14, 22, 30} : Finset ℕ)
        · rw [h6 hC]; decide
        · by_cases hD : n ∈ ({5, 13, 21, 29, 40, 56, 120, 184} : Finset ℕ)
          · rw [h5 hD]; decide
          · have hnotAll :
                n ∉ ({5, 6, 7, 8, 13, 14, 15, 21, 22, 23, 24, 29, 30, 31, 40, 56, 120, 184} :
                  Finset ℕ) := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB hC hD ⊢
              omega
            exact (h4 hnotAll).trans (by decide)
  refine M_eq_of_bounds hle ⟨8, by decide, ?_, ?_⟩
  · rw [I_eq_empty_of_two_le (by decide)]; simp
  · have h8 := (k_two_classification (n := 8) (by decide)).1 (by simp)
    rw [h8]

/-! ### Case $\rho = 3$ -/

/-- Exact characterization of four-square representability in $S_3$ for positive integers. -/
theorem isSumSquaresExcept_three_four_iff {n : ℕ} (hn : 0 < n) :
    IsSumSquaresExcept 3 n 4 ↔
      n ∉ ({11, 14, 15, 23, 35, 47, 59, 71, 95} : Finset ℕ) := by
  let excL : List ℕ := [11, 14, 15, 23, 35, 47, 59, 71, 95]
  constructor
  · intro hrep hmem
    have hneg : excL.all (fun m ↦ !canSumSqExcept 3 m 4 0) = true := by decide
    exact not_isSumSquaresExcept_of_list_all hneg (by simpa [excL] using hmem) hrep
  · intro hnot
    by_cases h4 : 4 ∣ n
    · exact isSumSquaresExcept_four_of_four_dvd_of_odd (by decide : Odd 3) h4
    · by_cases h441 : 441 ≤ n ∧ n % 8 = 7
      · refine isSumSquaresExcept_four_of_shift (d := 21) (by decide) (by omega) ?_ ?_ ?_ ?_
        · exact isSumThreeSquares_of_mod_eight_good (by omega)
        · exact isSumSquaresExcept_two_iff.mpr ⟨15, 15, by decide, by decide, by decide⟩
        · exact isSumSquaresExcept_three_iff.mpr
            ⟨1, 13, 17, by decide, by decide, by decide, by decide⟩
        · exact isSumSquaresExcept_four_iff.mpr
            ⟨0, 0, 12, 18, by decide, by decide, by decide, by decide, by decide⟩
      · by_cases h256 : 256 ≤ n ∧ n % 8 ≠ 7
        · refine isSumSquaresExcept_four_of_shift (d := 16) (by decide) (by omega) ?_ ?_ ?_ ?_
          · exact isSumThreeSquares_of_mod_eight_good (by omega)
          · exact isSumSquaresExcept_two_iff.mpr ⟨11, 12, by decide, by decide, by decide⟩
          · exact isSumSquaresExcept_three_iff.mpr
              ⟨0, 7, 15, by decide, by decide, by decide, by decide⟩
          · exact isSumSquaresExcept_four_iff.mpr
              ⟨0, 9, 9, 11, by decide, by decide, by decide, by decide, by decide⟩
        · have hall : allPow2
              (fun m ↦ decide (441 ≤ m) || m % 4 == 0 || (decide (256 ≤ m) && m % 8 != 7) ||
                excL.contains m || canSumSqExcept 3 m 4 0) 1 9 = true := by decide
          have hm := allPow2_eq_true.mp hall n hn (by omega)
          have hnotL : n ∉ excL := by simpa [excL] using hnot
          have hlt441 : ¬ 441 ≤ n := by omega
          have hmod4 : n % 4 ≠ 0 := by omega
          exact canSumSqExcept_sound (by simpa [hlt441, hmod4, h256, hnotL] using hm)

/-- Complete classification of $k_3(n)$ for all positive integers $n$. -/
theorem k_three_classification {n : ℕ} (hn : 0 < n) :
    (n = 15 → k 3 n = 6) ∧
    (n ∈ ({11, 14, 23, 35, 47, 59, 71, 95} : Finset ℕ) → k 3 n = 5) ∧
    (n ∉ ({11, 14, 15, 23, 35, 47, 59, 71, 95} : Finset ℕ) → k 3 n ≤ 4) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    refine (k_eq_succ_iff (m := 5) (by decide : 0 < 3)).mpr ⟨?_, fun hrep ↦ ?_⟩
    · exact canSumSqExcept_sound (by decide : canSumSqExcept 3 15 6 0 = true)
    · have hfalse : canSumSqExcept 3 15 5 0 = false := by decide
      rw [canSumSqExcept_complete hrep] at hfalse
      cases hfalse
  · intro hmem
    refine (k_eq_succ_iff (m := 4) (by decide : 0 < 3)).mpr ⟨?_, ?_⟩
    · have hpos :
          ([11, 14, 23, 35, 47, 59, 71, 95] : List ℕ).all (fun m ↦ canSumSqExcept 3 m 5 0) =
            true := by decide
      exact isSumSquaresExcept_of_list_all hpos (by simpa using hmem)
    · rw [isSumSquaresExcept_three_four_iff hn, not_not]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
      omega
  · intro hnot
    exact k_le_of_isSumSquaresExcept ((isSumSquaresExcept_three_four_iff hn).mpr hnot)

/-- Value of the invariant $M(3) = 6$. -/
theorem M_three : M 3 = 6 := by
  have hle : ∀ n : ℕ, 0 < n → n ∉ I 3 → k 3 n ≤ 6 := by
    intro n hn _
    obtain ⟨h6, h5, h4⟩ := k_three_classification hn
    by_cases h15 : n = 15
    · rw [h6 h15]
    · by_cases hA : n ∈ ({11, 14, 23, 35, 47, 59, 71, 95} : Finset ℕ)
      · rw [h5 hA]; decide
      · have hnotAll : n ∉ ({11, 14, 15, 23, 35, 47, 59, 71, 95} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hA ⊢
          omega
        exact (h4 hnotAll).trans (by decide)
  refine M_eq_of_bounds hle ⟨15, by decide, ?_, ?_⟩
  · rw [I_eq_empty_of_two_le (by decide)]; simp
  · have h15 := (k_three_classification (n := 15) (by decide)).1 rfl
    rw [h15]

/-! ### Case $\rho = 4$ -/

/-- Explicit enumeration of the ten-element exceptional set $N(4)$. -/
theorem N_four_eq : N 4 = {24, 32, 56, 88, 96, 120, 160, 224, 480, 736} := by
  rw [N_def]
  decide

/-- Exact characterization of four-square representability in $S_4$ for positive integers:
every positive integer outside $N(4)$ is a sum of four squares in $S_4$. -/
theorem isSumSquaresExcept_four_four_iff {n : ℕ} (hn : 0 < n) :
    IsSumSquaresExcept 4 n 4 ↔ n ∉ N 4 := by
  by_cases h4 : 4 ∣ n
  · obtain ⟨m, rfl⟩ := h4
    have hm_pos : 0 < m := by omega
    by_cases hm4 : 4 ∣ m
    · obtain ⟨r, rfl⟩ := hm4
      have hr_pos : 0 < r := by omega
      by_cases hr4 : 4 ∣ r
      · obtain ⟨u, rfl⟩ := hr4
        have hrep : IsSumSquaresExcept 4 (4 * (4 * (4 * u))) 4 := by
          obtain ⟨a, b, c, d, hsum⟩ := Nat.sum_four_squares u
          exact isSumSquaresExcept_four_iff.mpr
            ⟨8 * a, 8 * b, 8 * c, 8 * d, by omega, by omega, by omega, by omega, by linarith⟩
        have hnot : 4 * (4 * (4 * u)) ∉ N 4 := by
          rw [N_four_eq]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        exact iff_of_true hrep hnot
      · by_cases hr2 : 2 ∣ r
        · have hdesc : IsSumSquaresExcept 4 (4 * (4 * r)) 4 ↔ IsSumSquaresExcept 1 r 4 := by
            have h := isSumSquaresExcept_four_four_pow_mul_iff (ρ := 1) (t := r) hr2 2
            simpa [show 4 * (4 * r) = 4 ^ 2 * r by ring] using h
          rw [hdesc, isSumSquaresExcept_one_four_iff hr_pos, N_four_eq]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        · have hmod : (4 * r) % 8 = 4 := by omega
          obtain ⟨a, b, c, d, ha, hb, hc, hd, hsum⟩ :=
            exists_four_odd_squares_of_mod_eight_eq_four hmod
          have hne2 : ∀ x : ℕ, Odd x → 2 * x ≠ 4 := fun x hx heq ↦ by
            have : x = 2 := by omega
            subst this
            exact Nat.not_odd_iff_even.mpr even_two hx
          have hrep : IsSumSquaresExcept 4 (4 * (4 * r)) 4 :=
            isSumSquaresExcept_four_iff.mpr
              ⟨2 * a, 2 * b, 2 * c, 2 * d, hne2 a ha, hne2 b hb, hne2 c hc, hne2 d hd, by linarith⟩
          have hnot : 4 * (4 * r) ∉ N 4 := by
            rw [N_four_eq]
            simp only [Finset.mem_insert, Finset.mem_singleton]
            omega
          exact iff_of_true hrep hnot
    · by_cases hm2 : 2 ∣ m
      · have hdesc : IsSumSquaresExcept 4 (4 * m) 4 ↔ IsSumSquaresExcept 2 m 4 := by
          simpa using isSumSquaresExcept_four_four_mul_iff (ρ := 2) (t := m) hm2
        rw [hdesc, isSumSquaresExcept_two_four_iff hm_pos, N_four_eq]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      · have hmod : (4 * m) % 8 = 4 := by omega
        have hrep : IsSumSquaresExcept 4 (4 * m) 4 :=
          isSumSquaresExcept_four_of_mod_eight_eq_four_of_even (by decide : Even 4) hmod
        have hnot : 4 * m ∉ N 4 := by
          rw [N_four_eq]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        exact iff_of_true hrep hnot
  · have hnot : n ∉ N 4 := by
      rw [N_four_eq]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    refine iff_of_true ?_ hnot
    by_cases hmod3 : n % 8 = 3
    · exact isSumSquaresExcept_four_of_mod_eight_eq_three_of_even (by decide) (by decide) hmod3
    · by_cases hmod7 : n % 8 = 7
      · exact isSumSquaresExcept_four_of_mod_eight_eq_seven_of_even (by decide) (by decide) hmod7
      · by_cases h324 : 324 ≤ n
        · refine isSumSquaresExcept_four_of_shift (d := 18) (by decide) (by omega) ?_ ?_ ?_ ?_
          · exact isSumThreeSquares_of_mod_eight_good (by omega)
          · exact isSumSquaresExcept_two_iff.mpr ⟨12, 14, by decide, by decide, by decide⟩
          · exact isSumSquaresExcept_three_iff.mpr
              ⟨0, 10, 16, by decide, by decide, by decide, by decide⟩
          · exact isSumSquaresExcept_four_iff.mpr
              ⟨1, 1, 3, 19, by decide, by decide, by decide, by decide, by decide⟩
        · have hall : allPow2
              (fun m ↦ decide (324 ≤ m) || m % 4 == 0 || m % 8 == 3 || m % 8 == 7 ||
                canSumSqExcept 4 m 4 0) 0 9 = true := by decide
          have hm := allPow2_eq_true.mp hall n (Nat.zero_le n) (by omega)
          have hmod4 : n % 4 ≠ 0 := by omega
          exact canSumSqExcept_sound (by simpa [h324, hmod4, hmod3, hmod7] using hm)

/-- Complete classification of $k_4(n)$ for all positive integers $n$. -/
theorem k_four_classification {n : ℕ} (hn : 0 < n) :
    (n ∈ N 4 → k 4 n = 5) ∧ (n ∉ N 4 → k 4 n ≤ 4) := by
  refine ⟨?_, ?_⟩
  · intro hmem
    refine (k_eq_succ_iff (m := 4) (by decide : 0 < 4)).mpr
      ⟨?_, fun h4 ↦ ((isSumSquaresExcept_four_four_iff hn).mp h4) hmem⟩
    rw [N_four_eq] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isSumSquaresExcept_five_iff.mpr
        ⟨1, 1, 2, 3, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · exact isSumSquaresExcept_five_iff.mpr
        ⟨1, 1, 1, 2, 5, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · exact isSumSquaresExcept_five_iff.mpr
        ⟨1, 1, 1, 2, 7, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · exact isSumSquaresExcept_five_iff.mpr
        ⟨1, 1, 1, 2, 9, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · exact isSumSquaresExcept_five_iff.mpr
        ⟨1, 1, 2, 3, 9, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · exact isSumSquaresExcept_five_iff.mpr
        ⟨1, 1, 1, 6, 9, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · exact isSumSquaresExcept_five_iff.mpr
        ⟨1, 1, 1, 6, 11, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · exact isSumSquaresExcept_five_iff.mpr
        ⟨1, 1, 1, 5, 14, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · exact isSumSquaresExcept_five_iff.mpr
        ⟨1, 1, 1, 6, 21, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · exact isSumSquaresExcept_five_iff.mpr
        ⟨1, 1, 1, 2, 27, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · intro hnot
    exact k_le_of_isSumSquaresExcept ((isSumSquaresExcept_four_four_iff hn).mpr hnot)

/-- Value of the invariant $M(4) = 5$. -/
theorem M_four : M 4 = 5 := by
  have hle : ∀ n : ℕ, 0 < n → n ∉ I 4 → k 4 n ≤ 5 := by
    intro n hn _
    obtain ⟨h5, h4⟩ := k_four_classification hn
    by_cases hmem : n ∈ N 4
    · rw [h5 hmem]
    · exact (h4 hmem).trans (by decide)
  refine M_eq_of_bounds hle ⟨24, by decide, ?_, ?_⟩
  · rw [I_eq_empty_of_two_le (by decide)]; simp
  · have h24 := (k_four_classification (n := 24) (by decide)).1 (by rw [N_four_eq]; simp)
    rw [h24]

/-! ### Case $\rho = 5$ -/

/-- Exact characterization of four-square representability in $S_5$ for positive integers:
every positive integer other than $79$ is a sum of four squares in $S_5$. -/
theorem isSumSquaresExcept_five_four_iff {n : ℕ} (hn : 0 < n) :
    IsSumSquaresExcept 5 n 4 ↔ n ≠ 79 := by
  constructor
  · rintro hrep rfl
    have hfalse : canSumSqExcept 5 79 4 0 = false := by decide
    rw [canSumSqExcept_complete hrep] at hfalse
    cases hfalse
  · intro hne
    by_cases h4 : 4 ∣ n
    · exact isSumSquaresExcept_four_of_four_dvd_of_odd (by decide : Odd 5) h4
    · by_cases h100 : 100 ≤ n ∧ n % 8 = 7
      · refine isSumSquaresExcept_four_of_shift (d := 10) (by decide) (by omega) ?_ ?_ ?_ ?_
        · exact isSumThreeSquares_of_mod_eight_good (by omega)
        · exact isSumSquaresExcept_two_iff.mpr ⟨2, 11, by decide, by decide, by decide⟩
        · exact isSumSquaresExcept_three_iff.mpr
            ⟨1, 7, 10, by decide, by decide, by decide, by decide⟩
        · exact isSumSquaresExcept_four_iff.mpr
            ⟨1, 1, 2, 13, by decide, by decide, by decide, by decide, by decide⟩
      · by_cases h144 : 144 ≤ n ∧ n % 8 ≠ 7
        · refine isSumSquaresExcept_four_of_shift (d := 12) (by decide) (by omega) ?_ ?_ ?_ ?_
          · exact isSumThreeSquares_of_mod_eight_good (by omega)
          · exact isSumSquaresExcept_two_iff.mpr ⟨0, 13, by decide, by decide, by decide⟩
          · exact isSumSquaresExcept_three_iff.mpr
              ⟨1, 7, 12, by decide, by decide, by decide, by decide⟩
          · exact isSumSquaresExcept_four_iff.mpr
              ⟨0, 1, 7, 13, by decide, by decide, by decide, by decide, by decide⟩
        · have hall : allPow2
              (fun m ↦ decide (144 ≤ m) || m % 4 == 0 || m == 79 ||
                (decide (100 ≤ m) && m % 8 == 7) || canSumSqExcept 5 m 4 0) 1 8 = true := by
            decide
          have hm := allPow2_eq_true.mp hall n hn (by omega)
          have hlt144 : ¬ 144 ≤ n := by omega
          have hmod4 : n % 4 ≠ 0 := by omega
          exact canSumSqExcept_sound (by simpa [hlt144, hmod4, hne, h100] using hm)

/-- Complete classification of $k_5(n)$ for all positive integers $n$. -/
theorem k_five_classification {n : ℕ} (hn : 0 < n) :
    (n = 79 → k 5 n = 5) ∧ (n ≠ 79 → k 5 n ≤ 4) := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    refine (k_eq_succ_iff (m := 4) (by decide : 0 < 5)).mpr
      ⟨isSumSquaresExcept_five_iff.mpr
        ⟨1, 1, 2, 3, 8, by decide, by decide, by decide, by decide, by decide, by decide⟩,
      fun h4 ↦ ((isSumSquaresExcept_five_four_iff hn).mp h4) rfl⟩
  · intro hne
    exact k_le_of_isSumSquaresExcept ((isSumSquaresExcept_five_four_iff hn).mpr hne)

/-- Value of the invariant $M(5) = 5$. -/
theorem M_five : M 5 = 5 := by
  have hle : ∀ n : ℕ, 0 < n → n ∉ I 5 → k 5 n ≤ 5 := by
    intro n hn _
    obtain ⟨h5, h4⟩ := k_five_classification hn
    by_cases h79 : n = 79
    · rw [h5 h79]
    · exact (h4 h79).trans (by decide)
  refine M_eq_of_bounds hle ⟨79, by decide, ?_, ?_⟩
  · rw [I_eq_empty_of_two_le (by decide)]; simp
  · have h79 := (k_five_classification (n := 79) (by decide)).1 rfl
    rw [h79]

end Papers.arxiv_2504_03467
