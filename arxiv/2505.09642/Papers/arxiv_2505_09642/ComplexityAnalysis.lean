module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Mezzini, Fernando Cuartero Gomez,
   Jose Javier Paulet Gonzalez, Hernan Indibil de la Cruz Calvo, Vicente Pascual, Fernando L.
   Pelayo, "Experimental algorithms for the dualization problem", arXiv:2505.09642,
   https://arxiv.org/abs/2505.09642. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2505_09642.Preliminaries

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Data.Nat.Choose.Central

/-!
# Complexity Analysis, Refutations, and Repairs for Section 2 Theorems

This module rigorously analyzes the two complexity theorems recalled in Section 2 of
*Experimental algorithms for the dualization problem* (`arXiv:2505.09642`, `main.tex:141-155`)
under standard Lean axioms:

1. **Theorem `polynomial-dual` (`main.tex:143-145`)** claims that the asymptotic complexity of
   Algorithm Dual (`2^n · n · N`, or even its `2^{n-1}` loop iterations) is `O(N^2 log N)`:
   - **Refutation on sparse self-dual PIDNFs** (`starCliqueDNF`, `N = n`, all `n` variables active,
     self-dual, satisfying `eq:intersect`): `not_isBigO_algorithmDualIterations_starClique` and
     `not_isBigO_algorithmDualCost_starClique` prove Algorithm Dual is super-polynomial in `N`
     (in particular not `O(N^2 log N)`).
   - **Universal Sperner refutation** (`not_isBigO_algorithmDualCost_of_isIrredundantPosDNF`,
     `not_isBigO_algorithmDualCost_majorityDNF`): by Sperner's theorem (`IsAntichain.sperner`)
     and `Nat.choose_middle_mul_sqrt_le_two_pow`, every PIDNF on `n` variables satisfies
     `N · √(n + 1) ≤ 2^n`, so `2^n · n · N` is **never** `O(N^2 log N)` for any sequence of
     PIDNFs with `N ≥ 2` — even for the maximum-size majority family `majorityDNF (2k + 1)` of
     Lemma `number_of_implicants`.
   - **Sharp repair** (`algorithmDualCost_isBigO_of_two_pow_le_poly`,
     `algorithmDualCost_majorityDNF_isBigO`): whenever `2^n ≤ C · N^d` (a lower bound on `N`,
     opposite in direction to `N = O(2^n)`), Algorithm Dual runs in `O(N^{d+1} log N)`; on the
     majority family `majorityDNF (2k + 1)`, its cost is `O(N^2 (log N)^2)` (and `O(N^3)`),
     genuinely polynomial in `N`.

2. **Unlabeled Complexity Theorem & deduction (`main.tex:146-154`)**:
   - **Refutation of the quasi-polynomial-to-polynomial deduction (`main.tex:146`)**:
     `not_isBigO_quasipoly_log_of_poly`, `not_isBigO_quasipoly_log_div_loglog_of_poly`, and
     `not_isBigO_fkBound_of_poly` prove that for `N(n) = n^k` (`k ≥ 1`), neither `N^{log N}`,
     nor `N^{log N / log log N}`, nor `Finset.fkBound (n^k)` is `O(n^C)` for any fixed `C`
     (refuting the claimed reduction `O(N^{o(log N)}) = O(n^{k^2})`).
   - **Refutation of the `N = O(2^n)` lower-bound & Algorithm Dual claims (`main.tex:146,152`)**:
     every PIDNF satisfies `N ≤ 2^n` (`card_le_two_pow_of_isIrredundantPosDNF`), yet
     `fkDualize_singleton_calls_le` shows `Finset.fkDualize` takes at most `2` calls on a
     1-term PIDNF (refuting the `Ω(2^n)` lower bound under `N = O(2^n)`), while
     `not_isBigO_algorithmDualIterations_starClique` shows Algorithm Dual is exponential in `N`
     on self-dual PIDNFs satisfying `N = n ≤ 2^n`.
-/

public section

namespace Papers.arxiv_2505_09642

open Asymptotics Cslib Filter Finset

section CostModel

/-- Number of loop iterations in Step 1 of Algorithm Dual (`main.tex:132,142`): `2^{n-1}`. -/
def algorithmDualIterations (n : ℕ) : ℕ :=
  2 ^ (n - 1)

/-- Elementary operation cost of Algorithm Dual (`main.tex:142`): `2^n` evaluations of `f`, each
scanning `N` terms over `n` variables, giving `2^n · (n · N)`. -/
def algorithmDualCost (n N : ℕ) : ℕ :=
  2 ^ n * (n * N)

/-- Evaluation of `algorithmDualIterations`. -/
theorem algorithmDualIterations_eq (n : ℕ) : algorithmDualIterations n = 2 ^ (n - 1) := by
  unfold algorithmDualIterations
  rfl

/-- Evaluation of `algorithmDualCost`. -/
theorem algorithmDualCost_eq (n N : ℕ) : algorithmDualCost n N = 2 ^ n * (n * N) := by
  unfold algorithmDualCost
  rfl

end CostModel

section StarCliqueFamily

/-- Explicit sparse self-dual PIDNF on `n ≥ 3` variables:
`F_n = {{0, i} | 1 ≤ i < n} ∪ {{1, …, n - 1}}`, with `|F_n| = n` terms and all `n` variables
active. For `n < 3`, defined as `∅`. -/
def starCliqueDNF (n : ℕ) : Finset (Finset (Fin n)) :=
  if h : 3 ≤ n then
    let zero : Fin n := ⟨0, by omega⟩
    ((Finset.univ.erase zero).image fun i ↦ ({zero, i} : Finset (Fin n))) ∪
      {Finset.univ.erase zero}
  else
    ∅

/-- Membership characterization for `starCliqueDNF n` when `3 ≤ n`. -/
theorem mem_starCliqueDNF_iff {n : ℕ} (hn : 3 ≤ n) {e : Finset (Fin n)} :
    e ∈ starCliqueDNF n ↔
      (∃ i : Fin n, i ≠ ⟨0, by omega⟩ ∧ e = {⟨0, by omega⟩, i}) ∨
        e = Finset.univ.erase ⟨0, by omega⟩ := by
  rw [starCliqueDNF, dite_eq_left hn]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
    Finset.mem_singleton]
  constructor
  · rintro (⟨i, hi, rfl⟩ | rfl)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr rfl
  · rintro (⟨i, hi, rfl⟩ | rfl)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr rfl

/-- `starCliqueDNF n` has exactly `n` terms for every `n ≥ 3`. -/
theorem card_starCliqueDNF {n : ℕ} (hn : 3 ≤ n) : (starCliqueDNF n).card = n := by
  let zero : Fin n := ⟨0, by omega⟩
  have hdef : starCliqueDNF n =
      ((Finset.univ.erase zero).image fun i ↦ ({zero, i} : Finset (Fin n))) ∪
        {Finset.univ.erase zero} := by
    simp [starCliqueDNF, hn, zero]
  rw [hdef]
  have hnotmem : Finset.univ.erase zero ∉
      (Finset.univ.erase zero).image (fun i ↦ ({zero, i} : Finset (Fin n))) := by
    intro hmem
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    have hz : zero ∈ ({zero, i} : Finset (Fin n)) := by simp
    rw [hi] at hz
    exact (Finset.mem_erase.mp hz).1 rfl
  have hdisj : Disjoint
      ((Finset.univ.erase zero).image fun i ↦ ({zero, i} : Finset (Fin n)))
      {Finset.univ.erase zero} :=
    Finset.disjoint_singleton_right.mpr hnotmem
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
  have hinj : Set.InjOn (fun i : Fin n ↦ ({zero, i} : Finset (Fin n)))
      (Finset.univ.erase zero : Set (Fin n)) := by
    intro i hi j hj heq
    dsimp only at heq
    have hi0 : i ≠ zero := (Finset.mem_erase.mp hi).1
    have hj0 : j ≠ zero := (Finset.mem_erase.mp hj).1
    have hmem : i ∈ ({zero, j} : Finset (Fin n)) := heq ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem.resolve_left hi0
  rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ zero),
    Finset.card_univ, Fintype.card_fin]
  omega

/-- Every variable in `Fin n` appears in `starCliqueDNF n` (`V(F_n) = univ`) for `n ≥ 3`. -/
theorem vertexSet_starCliqueDNF {n : ℕ} (hn : 3 ≤ n) :
    vertexSet (starCliqueDNF n) = Finset.univ := by
  let zero : Fin n := ⟨0, by omega⟩
  let one : Fin n := ⟨1, by omega⟩
  ext v
  simp only [mem_vertexSet_iff, Finset.mem_univ, iff_true]
  by_cases hv : v = zero
  · subst hv
    refine ⟨{zero, one}, (mem_starCliqueDNF_iff hn).mpr (Or.inl ⟨one, ?_, rfl⟩), by simp⟩
    intro h
    have : (1 : ℕ) = 0 := congrArg Fin.val h
    omega
  · exact ⟨{zero, v}, (mem_starCliqueDNF_iff hn).mpr (Or.inl ⟨v, hv, rfl⟩), by simp⟩

/-- `starCliqueDNF n` is an irredundant positive DNF (PIDNF) for every `n ≥ 3`. -/
theorem isIrredundantPosDNF_starCliqueDNF {n : ℕ} (hn : 3 ≤ n) :
    IsIrredundantPosDNF (starCliqueDNF n) := by
  let zero : Fin n := ⟨0, by omega⟩
  rw [isIrredundantPosDNF_iff_isAntichain]
  intro e₁ he₁ e₂ he₂ hne hsub
  rcases (mem_starCliqueDNF_iff hn).mp he₁ with ⟨i, hi0, rfl⟩ | rfl <;>
  rcases (mem_starCliqueDNF_iff hn).mp he₂ with ⟨j, hj0, rfl⟩ | rfl
  · have hi_in : i ∈ ({zero, j} : Finset (Fin n)) := hsub (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi_in
    have hij : i = j := hi_in.resolve_left hi0
    exact hne (by subst hij; rfl)
  · have hz : zero ∈ Finset.univ.erase zero := hsub (by simp [zero])
    exact (Finset.mem_erase.mp hz).1 rfl
  · have hcard1 : (Finset.univ.erase zero).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ zero), Finset.card_univ, Fintype.card_fin]
    have hcard2 : ({zero, j} : Finset (Fin n)).card ≤ 2 := by
      exact (Finset.card_insert_le zero {j}).trans (by simp)
    have hsub_ne : (Finset.univ.erase zero) ⊆ ({j} : Finset (Fin n)) := by
      intro x hx
      have hx' : x ∈ ({zero, j} : Finset (Fin n)) := hsub hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
      exact Finset.mem_singleton.mpr (hx'.resolve_left (Finset.mem_erase.mp hx).1)
    have hle := Finset.card_le_card hsub_ne
    rw [Finset.card_singleton, hcard1] at hle
    omega
  · exact hne rfl

/-- `starCliqueDNF n` satisfies the pairwise intersection property `eq:intersect` for `n ≥ 3`. -/
theorem areMutuallyIntersecting_starCliqueDNF {n : ℕ} (hn : 3 ≤ n) :
    Finset.AreMutuallyIntersecting (starCliqueDNF n) (starCliqueDNF n) := by
  let zero : Fin n := ⟨0, by omega⟩
  let one : Fin n := ⟨1, by omega⟩
  rw [Finset.areMutuallyIntersecting_iff]
  intro e₁ he₁ e₂ he₂
  rcases (mem_starCliqueDNF_iff hn).mp he₁ with ⟨i, hi0, rfl⟩ | rfl <;>
  rcases (mem_starCliqueDNF_iff hn).mp he₂ with ⟨j, hj0, rfl⟩ | rfl
  · exact ⟨zero, by simp [zero]⟩
  · exact ⟨i, Finset.mem_inter.mpr ⟨by simp, Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩⟩⟩
  · exact ⟨j, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩, by simp⟩⟩
  · refine ⟨one, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ one⟩,
      Finset.mem_erase.mpr ⟨?_, Finset.mem_univ one⟩⟩⟩
    · intro h; have : (1 : ℕ) = 0 := congrArg Fin.val h; omega
    · intro h; have : (1 : ℕ) = 0 := congrArg Fin.val h; omega

/-- `starCliqueDNF n` represents a self-dual positive Boolean function for every `n ≥ 3`. -/
theorem isSelfDual_starCliqueDNF {n : ℕ} (hn : 3 ≤ n) :
    IsSelfDual (evalPosDNF (starCliqueDNF n)) := by
  let zero : Fin n := ⟨0, by omega⟩
  rw [isSelfDual_iff]
  intro x
  have hchar : ∀ y : BitString n,
      evalPosDNF (starCliqueDNF n) y = true ↔
        (y zero = true ∧ ∃ i : Fin n, i ≠ zero ∧ y i = true) ∨
          (∀ i : Fin n, i ≠ zero → y i = true) := by
    intro y
    rw [evalPosDNF_eq_true_iff]
    constructor
    · rintro ⟨e, he, hy⟩
      rcases (mem_starCliqueDNF_iff hn).mp he with ⟨i, hi0, rfl⟩ | rfl
      · exact Or.inl ⟨hy zero (by simp [zero]), i, hi0, hy i (by simp)⟩
      · exact Or.inr fun i hi0 ↦ hy i (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩)
    · rintro (⟨hy0, i, hi0, hyi⟩ | hall)
      · refine ⟨{zero, i}, (mem_starCliqueDNF_iff hn).mpr (Or.inl ⟨i, hi0, rfl⟩), ?_⟩
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption
      · refine ⟨Finset.univ.erase zero, (mem_starCliqueDNF_iff hn).mpr (Or.inr rfl), ?_⟩
        intro k hk
        exact hall k (Finset.mem_erase.mp hk).1
  apply Bool.eq_iff_iff.mpr
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hchar x, hchar (complVec x)]
  cases hx0 : x zero
  · simp only [Bool.false_eq_true, false_and, false_or, complVec_apply, hx0, Bool.not_false,
      true_and, not_or, not_exists, not_and, Bool.not_eq_true, Bool.not_eq_false']
    constructor
    · intro hall
      refine ⟨fun i hi0 ↦ ?_, fun hnot ↦ ?_⟩
      · exact hall i hi0
      · let one : Fin n := ⟨1, by omega⟩
        have hone : one ≠ zero := fun h ↦ by have : (1 : ℕ) = 0 := congrArg Fin.val h; omega
        have h1 := hall one hone
        have h2 := hnot one hone
        simp [h1] at h2
    · rintro ⟨h1, _⟩ i hi0
      have hi := h1 i hi0
      simpa using hi
  · simp only [true_and, complVec_apply, hx0, Bool.not_true, Bool.false_eq_true, false_and,
      false_or, not_forall, Bool.not_eq_true, Bool.not_eq_false']
    constructor
    · rintro (⟨i, hi0, hxi⟩ | hall)
      · exact ⟨i, hi0, by simp [hxi]⟩
      · let one : Fin n := ⟨1, by omega⟩
        have hone : one ≠ zero := fun h ↦ by have : (1 : ℕ) = 0 := congrArg Fin.val h; omega
        exact ⟨one, hone, by simp [hall one hone]⟩
    · rintro ⟨i, hi0, hxi⟩
      exact Or.inl ⟨i, hi0, by simpa using hxi⟩

end StarCliqueFamily

section SpernerBoundsAndRefutations

/-- Every PIDNF on `n` variables has at most `n.choose (n / 2)` terms (Sperner's theorem via
`Mathlib.Combinatorics.SetFamily.LYM`). -/
theorem card_le_choose_half_of_isIrredundantPosDNF {n : ℕ} {F : Finset (Finset (Fin n))}
    (hF : IsIrredundantPosDNF F) :
    F.card ≤ n.choose (n / 2) := by
  have hanti := (isIrredundantPosDNF_iff_isAntichain F).mp hF
  simpa [Fintype.card_fin] using hanti.sperner

/-- Every PIDNF on `n` variables satisfies `|F| · √(n + 1) ≤ 2^n` (combining Sperner's theorem
with `Nat.choose_middle_mul_sqrt_le_two_pow` from `TauCeti.Data.Nat.Choose.Central`). -/
theorem card_mul_sqrt_le_two_pow_of_isIrredundantPosDNF {n : ℕ} {F : Finset (Finset (Fin n))}
    (hF : IsIrredundantPosDNF F) :
    (F.card : ℝ) * Real.sqrt (n + 1) ≤ (2 : ℝ) ^ n := by
  have h1 : (F.card : ℝ) ≤ (n.choose (n / 2) : ℝ) := by
    exact_mod_cast card_le_choose_half_of_isIrredundantPosDNF hF
  have h2 := Nat.choose_middle_mul_sqrt_le_two_pow n
  calc
    (F.card : ℝ) * Real.sqrt (n + 1) ≤ (n.choose (n / 2) : ℝ) * Real.sqrt (n + 1) :=
      mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
    _ ≤ (2 : ℝ) ^ n := h2

/-- Every PIDNF on `n` variables satisfies `|F| ≤ 2^n` (so the condition `N = O(2^n)` of
`main.tex:142,146,152` holds unconditionally for all PIDNFs). -/
theorem card_le_two_pow_of_isIrredundantPosDNF {n : ℕ} {F : Finset (Finset (Fin n))}
    (hF : IsIrredundantPosDNF F) :
    F.card ≤ 2 ^ n := by
  calc
    F.card ≤ n.choose (n / 2) := card_le_choose_half_of_isIrredundantPosDNF hF
    _ ≤ 2 ^ n := Nat.choose_le_two_pow n (n / 2)

/-- **Refutation of Theorem `polynomial-dual` (`main.tex:143-145`) and Theorem 7 Bullet 2
(`main.tex:152`) for Algorithm Dual on sparse self-dual PIDNFs**: on the self-dual PIDNF family
`starCliqueDNF n` (with `N = n = O(2^n)` and `V(F_n) = univ`), even the loop iteration count
`2^{n-1}` of Algorithm Dual is not `O(N^d)` for any degree `d : ℕ`. -/
theorem not_isBigO_algorithmDualIterations_starClique (d : ℕ) :
    ¬ (fun n : ℕ ↦ (algorithmDualIterations n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ ((starCliqueDNF n).card : ℝ) ^ d) := by
  intro hO
  rw [isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N₀, hN₀⟩ := hC
  let C' : ℝ := max C 0
  have hle : ∀ n ≥ max N₀ 3, (2 : ℝ) ^ (n - 1) ≤ C' * (n : ℝ) ^ d := by
    intro n hn
    have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
    have h := hN₀ n (le_trans (le_max_left _ _) hn)
    rw [algorithmDualIterations_eq, card_starCliqueDNF hn3, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at h
    have hpow : ((2 ^ (n - 1) : ℕ) : ℝ) = (2 : ℝ) ^ (n - 1) := by push_cast; rfl
    rw [hpow] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ d / (2 : ℝ) ^ n) atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)
  have hpos : 0 < (2 * (C' + 1) : ℝ)⁻¹ := by positivity
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp htend) _ hpos
  let n : ℕ := max (max N₀ 3) N₁
  have hn0 : max N₀ 3 ≤ n := le_max_left _ _
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn0
  have hlt := hN₁ n (le_max_right _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
  have hbound := hle n hn0
  have h2pow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hC1_pos : (0 : ℝ) < 2 * (C' + 1) := by positivity
  have hmul : (n : ℝ) ^ d * (2 * (C' + 1)) < (2 : ℝ) ^ n := by
    have h1 := (div_lt_iff₀ hpow_pos).mp hlt
    rw [inv_mul_eq_div, lt_div_iff₀ hC1_pos] at h1
    exact h1
  have hnd : (0 : ℝ) ≤ (n : ℝ) ^ d := by positivity
  nlinarith

/-- **Direct refutation of Theorem `polynomial-dual` (`main.tex:143-145`) on `starCliqueDNF`**:
the cost `2^n · n · N` of Algorithm Dual is not `O(N^2 log N)` on `starCliqueDNF`. -/
theorem not_isBigO_algorithmDualCost_starClique :
    ¬ (fun n : ℕ ↦ (algorithmDualCost n (starCliqueDNF n).card : ℝ)) =O[atTop]
      (fun n : ℕ ↦ ((starCliqueDNF n).card : ℝ) ^ 2 * Real.log ((starCliqueDNF n).card : ℝ)) := by
  intro hO
  apply not_isBigO_algorithmDualIterations_starClique 3
  rw [isBigO_iff] at hO ⊢
  obtain ⟨C, hC⟩ := hO
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N₀, hN₀⟩ := hC
  refine ⟨max C 0, Filter.eventually_atTop.mpr ⟨max N₀ 3, fun n hn ↦ ?_⟩⟩
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have h := hN₀ n (le_trans (le_max_left _ _) hn)
  rw [algorithmDualCost_eq, card_starCliqueDNF hn3] at h
  rw [algorithmDualIterations_eq, card_starCliqueDNF hn3]
  have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n)
    linarith
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hnorm_lhs : ‖((2 ^ n * (n * n) : ℕ) : ℝ)‖ = (2 : ℝ) ^ n * (n : ℝ) ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    push_cast
    ring
  have hnorm_rhs : ‖(n : ℝ) ^ 2 * Real.log (n : ℝ)‖ = (n : ℝ) ^ 2 * Real.log (n : ℝ) :=
    abs_of_nonneg (by positivity)
  rw [hnorm_lhs, hnorm_rhs] at h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  have h2pow : ((2 ^ (n - 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
    have : 2 ^ (n - 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (Nat.sub_le n 1)
    exact_mod_cast this
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have h1 : (2 : ℝ) ^ n * (n : ℝ) ^ 2 ≤ max C 0 * ((n : ℝ) ^ 2 * (n : ℝ)) := by
    calc
      (2 : ℝ) ^ n * (n : ℝ) ^ 2 ≤ C * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := h
      _ ≤ max C 0 * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max C 0 * ((n : ℝ) ^ 2 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le (by positivity)) hC0
  have h2 : (2 : ℝ) ^ n ≤ max C 0 * (n : ℝ) := by
    nlinarith
  have hn_le_cube : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith [sq_nonneg ((n : ℝ) - 1)]
  calc
    ((2 ^ (n - 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := h2pow
    _ ≤ max C 0 * (n : ℝ) := h2
    _ ≤ max C 0 * (n : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hn_le_cube hC0

/-- **Universal Sperner refutation of Theorem `polynomial-dual` (`main.tex:143-145`)**: for
*every* sequence of PIDNFs `F n` on `n` variables with `|F n| ≥ 2` eventually (no matter how
large `|F n|` is!), Algorithm Dual's cost `2^n · n · |F n|` is **not** `O(|F n|^2 log |F n|)`. -/
theorem not_isBigO_algorithmDualCost_of_isIrredundantPosDNF
    (F : ∀ n : ℕ, Finset (Finset (Fin n)))
    (hF : ∀ᶠ n in atTop, IsIrredundantPosDNF (F n) ∧ 2 ≤ (F n).card) :
    ¬ (fun n : ℕ ↦ (algorithmDualCost n (F n).card : ℝ)) =O[atTop]
      (fun n : ℕ ↦ ((F n).card : ℝ) ^ 2 * Real.log ((F n).card : ℝ)) := by
  intro hO
  rw [isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  have hboth := hF.and hC
  rw [Filter.eventually_atTop] at hboth
  obtain ⟨N₀, hN₀⟩ := hboth
  let C' : ℝ := max C 1
  have hC'pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let n : ℕ := max (max N₀ 2) (Nat.ceil (C' ^ 2) + 1)
  have hnN₀ : N₀ ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
  have hnC : C' ^ 2 < (n : ℝ) + 1 := by
    have h1 : Nat.ceil (C' ^ 2) + 1 ≤ n := le_max_right _ _
    have h2 : C' ^ 2 ≤ (Nat.ceil (C' ^ 2) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (C' ^ 2) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith
  obtain ⟨⟨hirr, hcard2⟩, hbound⟩ := hN₀ n hnN₀
  let N : ℕ := (F n).card
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_le : (N : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast card_le_two_pow_of_isIrredundantPosDNF hirr
  have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hlog_le : Real.log (N : ℝ) ≤ (n : ℝ) := by
    have h1 : Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ n) := Real.log_le_log hN_pos hN_le
    have h2 : Real.log ((2 : ℝ) ^ n) = (n : ℝ) * Real.log 2 := by rw [Real.log_pow]
    have h3 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hn_nonneg : (0 : ℝ) ≤ n := by positivity
    nlinarith
  rw [algorithmDualCost_eq, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at hbound
  have hcost_eq : ((2 ^ n * (n * N) : ℕ) : ℝ) = (2 : ℝ) ^ n * (n : ℝ) * (N : ℝ) := by
    push_cast; ring
  rw [hcost_eq] at hbound
  have hstep1 : (2 : ℝ) ^ n * (n : ℝ) * (N : ℝ) ≤ C' * ((N : ℝ) ^ 2 * (n : ℝ)) := by
    calc
      (2 : ℝ) ^ n * (n : ℝ) * (N : ℝ) ≤ C * ((N : ℝ) ^ 2 * Real.log (N : ℝ)) := hbound
      _ ≤ C' * ((N : ℝ) ^ 2 * Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ C' * ((N : ℝ) ^ 2 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le (by positivity))
          (le_of_lt hC'pos)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h2_le_CN : (2 : ℝ) ^ n ≤ C' * (N : ℝ) := by
    have hprod_pos : (0 : ℝ) < (n : ℝ) * (N : ℝ) := mul_pos hn_pos hN_pos
    have hrew : (2 : ℝ) ^ n * ((n : ℝ) * (N : ℝ)) ≤ (C' * (N : ℝ)) * ((n : ℝ) * (N : ℝ)) := by
      nlinarith
    exact le_of_mul_le_mul_right hrew hprod_pos
  have hsperner : (N : ℝ) * Real.sqrt ((n : ℝ) + 1) ≤ (2 : ℝ) ^ n :=
    card_mul_sqrt_le_two_pow_of_isIrredundantPosDNF hirr
  have hsqrt_le : Real.sqrt ((n : ℝ) + 1) ≤ C' := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hmul : (2 : ℝ) ^ n * Real.sqrt ((n : ℝ) + 1) ≤ C' * (2 : ℝ) ^ n := by
      calc
        (2 : ℝ) ^ n * Real.sqrt ((n : ℝ) + 1) ≤ (C' * (N : ℝ)) * Real.sqrt ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right h2_le_CN (Real.sqrt_nonneg _)
        _ = C' * ((N : ℝ) * Real.sqrt ((n : ℝ) + 1)) := by ring
        _ ≤ C' * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left hsperner (le_of_lt hC'pos)
    nlinarith
  have hsq : (n : ℝ) + 1 ≤ C' ^ 2 := by
    have hnn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    calc
      (n : ℝ) + 1 = (Real.sqrt ((n : ℝ) + 1)) ^ 2 := (Real.sq_sqrt hnn).symm
      _ ≤ C' ^ 2 := by nlinarith [Real.sqrt_nonneg ((n : ℝ) + 1)]
  linarith

/-- **Refutation of Theorem `polynomial-dual` on the paper's majority family (`main.tex:142-145`)**:
even on the maximum-size self-dual PIDNF `majorityDNF (2k + 1)` of Lemma `number_of_implicants`,
Algorithm Dual's cost `2^{2k+1} · (2k+1) · N` is **not** `O(N^2 log N)`. -/
theorem not_isBigO_algorithmDualCost_majorityDNF :
    ¬ (fun k : ℕ ↦ (algorithmDualCost (2 * k + 1) (majorityDNF (2 * k + 1)).card : ℝ)) =O[atTop]
      (fun k : ℕ ↦ ((majorityDNF (2 * k + 1)).card : ℝ) ^ 2 *
        Real.log ((majorityDNF (2 * k + 1)).card : ℝ)) := by
  intro hO
  rw [isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  rw [Filter.eventually_atTop] at hC
  obtain ⟨K₀, hK₀⟩ := hC
  let C' : ℝ := max C 1
  have hC'pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let k : ℕ := max (max K₀ 1) (Nat.ceil (C' ^ 2) + 1)
  have hk0 : K₀ ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
  have hbound := hK₀ k hk0
  let n : ℕ := 2 * k + 1
  let N : ℕ := (majorityDNF n).card
  have hirr : IsIrredundantPosDNF (majorityDNF n) := isIrredundantPosDNF_majorityDNF n
  have hN_ge : 2 ≤ N := by
    have hcard : N = (2 * k + 1).choose k := by
      have h1 : N = n.choose (k + 1) := by
        simpa [N, n, show (2 * k + 1 + 1) / 2 = k + 1 by omega] using card_majorityDNF n
      rw [h1]
      have hsym := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
      simpa [n, show 2 * k + 1 - k = k + 1 by omega] using hsym
    have h4pow : 4 ^ k ≤ (k + 1) * N := by
      rw [hcard]
      exact Nat.four_pow_le_add_one_mul_choose k
    have h4ge : 2 * (k + 1) ≤ 4 ^ k := by
      have haux : ∀ m : ℕ, 1 ≤ m → 2 * (m + 1) ≤ 4 ^ m := by
        intro m
        induction m with
        | zero => omega
        | succ j ih =>
          intro _
          by_cases hj : j = 0
          · subst hj; norm_num
          · have hih := ih (by omega)
            rw [pow_succ']
            omega
      exact haux k hk1
    nlinarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_le : (N : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast card_le_two_pow_of_isIrredundantPosDNF hirr
  have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hlog_le : Real.log (N : ℝ) ≤ (n : ℝ) := by
    have h1 : Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ n) := Real.log_le_log hN_pos hN_le
    have h2 : Real.log ((2 : ℝ) ^ n) = (n : ℝ) * Real.log 2 := by rw [Real.log_pow]
    have h3 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hn_nonneg : (0 : ℝ) ≤ n := by positivity
    nlinarith
  change ‖(algorithmDualCost n N : ℝ)‖ ≤ C * ‖(N : ℝ) ^ 2 * Real.log (N : ℝ)‖ at hbound
  rw [algorithmDualCost_eq, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at hbound
  have hcost_eq : ((2 ^ n * (n * N) : ℕ) : ℝ) = (2 : ℝ) ^ n * (n : ℝ) * (N : ℝ) := by
    push_cast; ring
  rw [hcost_eq] at hbound
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h2_le_CN : (2 : ℝ) ^ n ≤ C' * (N : ℝ) := by
    have hstep1 : (2 : ℝ) ^ n * (n : ℝ) * (N : ℝ) ≤ C' * ((N : ℝ) ^ 2 * (n : ℝ)) := by
      calc
        (2 : ℝ) ^ n * (n : ℝ) * (N : ℝ) ≤ C * ((N : ℝ) ^ 2 * Real.log (N : ℝ)) := hbound
        _ ≤ C' * ((N : ℝ) ^ 2 * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ C' * ((N : ℝ) ^ 2 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le (by positivity))
            (le_of_lt hC'pos)
    have hprod_pos : (0 : ℝ) < (n : ℝ) * (N : ℝ) := mul_pos hn_pos hN_pos
    exact le_of_mul_le_mul_right (by nlinarith) hprod_pos
  have hsperner := card_mul_sqrt_le_two_pow_of_isIrredundantPosDNF hirr
  have hsqrt_le : Real.sqrt ((n : ℝ) + 1) ≤ C' := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hmul : (2 : ℝ) ^ n * Real.sqrt ((n : ℝ) + 1) ≤ C' * (2 : ℝ) ^ n := by
      calc
        (2 : ℝ) ^ n * Real.sqrt ((n : ℝ) + 1) ≤ (C' * (N : ℝ)) * Real.sqrt ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right h2_le_CN (Real.sqrt_nonneg _)
        _ = C' * ((N : ℝ) * Real.sqrt ((n : ℝ) + 1)) := by ring
        _ ≤ C' * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left hsperner (le_of_lt hC'pos)
    nlinarith
  have hsq : (n : ℝ) + 1 ≤ C' ^ 2 := by
    calc
      (n : ℝ) + 1 = (Real.sqrt ((n : ℝ) + 1)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ C' ^ 2 := by nlinarith [Real.sqrt_nonneg ((n : ℝ) + 1)]
  have hkC : C' ^ 2 < (k : ℝ) := by
    have h1 : Nat.ceil (C' ^ 2) + 1 ≤ k := le_max_right _ _
    have h2 : C' ^ 2 ≤ (Nat.ceil (C' ^ 2) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (C' ^ 2) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h1
    linarith
  have hn_ge_k : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show k ≤ 2 * k + 1 by omega)
  linarith

end SpernerBoundsAndRefutations

section SharpRepairs

/-- **Sharp repair of Theorem `polynomial-dual` & Theorem 7 Bullet 2 (`main.tex:142-154`)**:
when the number of terms `N(n)` satisfies a *lower* bound `2^n ≤ C · N(n)^d` (`d ≥ 1`, opposite to
the vacuous upper bound `N = O(2^n)`), Algorithm Dual runs in `O(N(n)^{d+1} · log N(n))`, which is
genuinely polynomial in `N(n)`. -/
theorem algorithmDualCost_isBigO_of_two_pow_le_poly {N : ℕ → ℕ} {d : ℕ} (hd : 1 ≤ d)
    {C : ℝ} (hC : 0 < C)
    (hlb : ∀ᶠ n in atTop, (2 : ℝ) ^ n ≤ C * (N n : ℝ) ^ d)
    (hge2 : ∀ᶠ n in atTop, 2 ≤ N n) :
    (fun n : ℕ ↦ (algorithmDualCost n (N n) : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (N n : ℝ) ^ (d + 1) * Real.log (N n : ℝ)) := by
  rw [isBigO_iff]
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let K : ℝ := C * ((d : ℝ) + max (Real.log C) 0 / Real.log 2) / Real.log 2
  have hK_nonneg : 0 ≤ K := by positivity
  refine ⟨K, ?_⟩
  have hev := (hlb.and hge2).and (Filter.eventually_ge_atTop 1)
  filter_upwards [hev] with n ⟨⟨h2le, hN2⟩, _⟩
  have hNpos : (0 : ℝ) < (N n : ℝ) := by exact_mod_cast (by omega : 0 < N n)
  have hlogN_ge : Real.log 2 ≤ Real.log (N n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN2)
  have hlogN_pos : (0 : ℝ) < Real.log (N n : ℝ) := lt_of_lt_of_le hlog2 hlogN_ge
  have hlog_ineq : (n : ℝ) * Real.log 2 ≤ Real.log C + (d : ℝ) * Real.log (N n : ℝ) := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ n) h2le
    rw [Real.log_pow, Real.log_mul (ne_of_gt hC) (by positivity), Real.log_pow] at h1
    exact h1
  have hlogC_bound : Real.log C ≤ (max (Real.log C) 0 / Real.log 2) * Real.log (N n : ℝ) := by
    have h1 : Real.log C ≤ max (Real.log C) 0 := le_max_left _ _
    have h2 : max (Real.log C) 0 = (max (Real.log C) 0 / Real.log 2) * Real.log 2 := by
      field_simp
    have h3 : (max (Real.log C) 0 / Real.log 2) * Real.log 2 ≤
        (max (Real.log C) 0 / Real.log 2) * Real.log (N n : ℝ) :=
      mul_le_mul_of_nonneg_left hlogN_ge (by positivity)
    linarith
  have hn_le : (n : ℝ) ≤
      (((d : ℝ) + max (Real.log C) 0 / Real.log 2) / Real.log 2) * Real.log (N n : ℝ) := by
    have hsum : (n : ℝ) * Real.log 2 ≤
        ((d : ℝ) + max (Real.log C) 0 / Real.log 2) * Real.log (N n : ℝ) := by
      nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact hsum
  rw [algorithmDualCost_eq, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have hcost_eq : ((2 ^ n * (n * N n) : ℕ) : ℝ) = (2 : ℝ) ^ n * (n : ℝ) * (N n : ℝ) := by
    push_cast; ring
  rw [hcost_eq]
  have hpow_succ : (N n : ℝ) ^ d * (N n : ℝ) = (N n : ℝ) ^ (d + 1) := by rw [pow_succ]
  calc
    (2 : ℝ) ^ n * (n : ℝ) * (N n : ℝ)
        ≤ (C * (N n : ℝ) ^ d) * (n : ℝ) * (N n : ℝ) := by
          gcongr
    _ = C * (N n : ℝ) ^ (d + 1) * (n : ℝ) := by
          rw [← hpow_succ]; ring
    _ ≤ C * (N n : ℝ) ^ (d + 1) *
        ((((d : ℝ) + max (Real.log C) 0 / Real.log 2) / Real.log 2) * Real.log (N n : ℝ)) := by
          gcongr
    _ = K * ((N n : ℝ) ^ (d + 1) * Real.log (N n : ℝ)) := by
          simp only [K]; ring

/-- **Sharp positive bound on Lemma 5's majority family (`main.tex:142`)**: although Algorithm Dual
is not `O(N^2 log N)` on `majorityDNF (2k + 1)`, its cost `2^{2k+1} · (2k+1) · N` *is* polynomial
in `N`, satisfying `O(N^2 (log N)^2)` (and hence `O(N^3)`). -/
theorem algorithmDualCost_majorityDNF_isBigO :
    (fun k : ℕ ↦ (algorithmDualCost (2 * k + 1) (majorityDNF (2 * k + 1)).card : ℝ)) =O[atTop]
      (fun k : ℕ ↦ ((majorityDNF (2 * k + 1)).card : ℝ) ^ 2 *
        (Real.log ((majorityDNF (2 * k + 1)).card : ℝ)) ^ 2) := by
  rw [isBigO_iff]
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(64 : ℝ) / (Real.log 2) ^ 2, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨4, fun k hk ↦ ?_⟩
  let n : ℕ := 2 * k + 1
  let N : ℕ := (majorityDNF n).card
  have hN_eq : N = (2 * k + 1).choose k := by
    have hcard : N = (2 * k + 1).choose (k + 1) := by
      simpa [N, n, show (2 * k + 1 + 1) / 2 = k + 1 by omega] using card_majorityDNF n
    rw [hcard]
    have hsym := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
    simpa [show 2 * k + 1 - k = k + 1 by omega] using hsym
  have h4pow : 4 ^ k ≤ (k + 1) * N := by
    rw [hN_eq]
    exact Nat.four_pow_le_add_one_mul_choose k
  have h2n_le : (2 : ℝ) ^ n ≤ 2 * ((k : ℝ) + 1) * (N : ℝ) := by
    have hnat : 2 ^ (2 * k + 1) ≤ 2 * (k + 1) * N := by
      have hpow : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
        rw [pow_succ', pow_mul]
        norm_num
      rw [hpow]
      nlinarith
    exact_mod_cast hnat
  have h2k_le_N : 2 ^ k ≤ N := by
    have hpow2 : 2 ^ k * 2 ^ k = 4 ^ k := by
      rw [← mul_pow]; norm_num
    have hkp1_le : k + 1 ≤ 2 ^ k := by
      have : ∀ m : ℕ, m + 1 ≤ 2 ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ j ih =>
          rw [pow_succ']
          omega
      exact this k
    have hmul : (k + 1) * 2 ^ k ≤ (k + 1) * N := by
      calc
        (k + 1) * 2 ^ k ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ hkp1_le
        _ = 4 ^ k := hpow2
        _ ≤ (k + 1) * N := h4pow
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := le_trans Nat.one_le_two_pow h2k_le_N
    exact_mod_cast (by omega : 0 < N)
  have hlogN_ge : (k : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    have h1 : (2 : ℝ) ^ k ≤ (N : ℝ) := by exact_mod_cast h2k_le_N
    have h2 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) h1
    simpa [Real.log_pow] using h2
  have hk_le_log : (k : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2]
    exact hlogN_ge
  have hkp1_le : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    linarith
  have hn_le : (n : ℝ) ≤ 4 * (k : ℝ) := by
    have hn_eq : (n : ℝ) = 2 * (k : ℝ) + 1 := by simp [n]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    linarith
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := by
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) * Real.log 2 := by positivity
    linarith
  change ‖(algorithmDualCost n N : ℝ)‖ ≤
    (64 / (Real.log 2) ^ 2) * ‖(N : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ 2‖
  rw [algorithmDualCost_eq, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have hcost_eq : ((2 ^ n * (n * N) : ℕ) : ℝ) = (2 : ℝ) ^ n * (n : ℝ) * (N : ℝ) := by
    push_cast; ring
  rw [hcost_eq]
  have hksq : (k : ℝ) ^ 2 ≤ (Real.log (N : ℝ) / Real.log 2) ^ 2 := by
    nlinarith [hk_le_log]
  calc
    (2 : ℝ) ^ n * (n : ℝ) * (N : ℝ)
        ≤ (2 * ((k : ℝ) + 1) * (N : ℝ)) * (4 * (k : ℝ)) * (N : ℝ) := by
          gcongr
    _ ≤ (2 * (2 * (k : ℝ)) * (N : ℝ)) * (4 * (k : ℝ)) * (N : ℝ) := by
          gcongr
    _ = 16 * (N : ℝ) ^ 2 * (k : ℝ) ^ 2 := by ring
    _ ≤ 64 * (N : ℝ) ^ 2 * (Real.log (N : ℝ) / Real.log 2) ^ 2 := by
          have h1 : 16 * (N : ℝ) ^ 2 * (k : ℝ) ^ 2 ≤
              16 * (N : ℝ) ^ 2 * (Real.log (N : ℝ) / Real.log 2) ^ 2 := by
            gcongr
          nlinarith [sq_nonneg ((N : ℝ) * (Real.log (N : ℝ) / Real.log 2))]
    _ = 64 / (Real.log 2) ^ 2 * ((N : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ 2) := by
          rw [div_pow]; ring

end SharpRepairs

section QuasipolynomialAndLowerBoundRefutations

/-- Elementary square-root upper bound on logarithm: `log t ≤ 2 * √t` for every `t > 0`. -/
private lemma log_le_two_mul_sqrt {t : ℝ} (ht : 0 < t) : Real.log t ≤ 2 * Real.sqrt t := by
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have h1 : Real.log (Real.sqrt t) ≤ Real.sqrt t - 1 := Real.log_le_sub_one_of_pos hsqrt_pos
  have h2 : Real.log t = 2 * Real.log (Real.sqrt t) := by
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt (le_of_lt ht)
    conv_lhs => rw [← hsq]
    rw [Real.log_pow]
    norm_num
  linarith

/-- **Refutation of the quasi-polynomial-to-polynomial deduction (`main.tex:146`)**: for
`N(n) = n^k` (`k ≥ 1`), the Fredman–Khachiyan bound `N^{log N / log log N}` (which is
`N^{o(log N)}`) is **not** `O(n^C)` for any fixed exponent `C : ℕ` (in particular,
`O(N^{o(log N)}) ≠ O(n^{k^2})`). -/
theorem not_isBigO_quasipoly_log_div_loglog_of_poly {k : ℕ} (hk : 1 ≤ k) (C : ℕ) :
    ¬ (fun n : ℕ ↦
        ((n ^ k : ℕ) : ℝ) ^
          (Real.log ((n ^ k : ℕ) : ℝ) / Real.log (Real.log ((n ^ k : ℕ) : ℝ)))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ C) := by
  intro hO
  rw [isBigO_iff] at hO
  obtain ⟨M, hM⟩ := hO
  rw [Filter.eventually_atTop] at hM
  obtain ⟨N₀, hN₀⟩ := hM
  let M' : ℝ := max M 1
  let B : ℝ := 2 * ((C : ℝ) + 1)
  let t₀ : ℝ := max (B ^ 2) 4
  let n : ℕ := max (max N₀ (Nat.ceil M' + 2)) (Nat.ceil (Real.exp t₀) + 1)
  have hnN₀ : N₀ ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hnM : M' < (n : ℝ) := by
    have h1 : Nat.ceil M' + 2 ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
    have h2 : M' ≤ (Nat.ceil M' : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil M' : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith
  have hn_gt_exp : Real.exp t₀ < (n : ℝ) := by
    have h1 : Nat.ceil (Real.exp t₀) + 1 ≤ n := le_max_right _ _
    have h2 : Real.exp t₀ ≤ (Nat.ceil (Real.exp t₀) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (Real.exp t₀) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith
  have ht₀_ge : (4 : ℝ) ≤ t₀ := le_max_right _ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (Real.exp_pos t₀) hn_gt_exp
  have hn_gt_one : (1 : ℝ) < (n : ℝ) := by
    have h1 : (1 : ℝ) < Real.exp t₀ := Real.one_lt_exp_iff.mpr (by linarith)
    linarith
  have hlogn_gt : t₀ < Real.log (n : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos t₀) hn_gt_exp
    rwa [Real.log_exp] at this
  let t : ℝ := Real.log ((n ^ k : ℕ) : ℝ)
  have ht_eq : t = (k : ℝ) * Real.log (n : ℝ) := by
    simp only [t, Nat.cast_pow, Real.log_pow]
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have ht_ge_t₀ : t₀ ≤ t := by
    rw [ht_eq]
    nlinarith
  have ht_pos : 0 < t := by linarith
  have ht_gt_one : 1 < t := by linarith
  have hlogt_pos : 0 < Real.log t := Real.log_pos ht_gt_one
  have hlogt_le : Real.log t ≤ 2 * Real.sqrt t := log_le_two_mul_sqrt ht_pos
  have hexp_ge : (C : ℝ) + 1 ≤ t / Real.log t := by
    have hsqrt_ge : B ≤ Real.sqrt t := by
      have hBsq : B ^ 2 ≤ t := le_trans (le_max_left _ _) ht_ge_t₀
      have hBnn : 0 ≤ B := by positivity
      calc
        B = Real.sqrt (B ^ 2) := (Real.sqrt_sq hBnn).symm
        _ ≤ Real.sqrt t := Real.sqrt_le_sqrt hBsq
    have h1 : Real.sqrt t / 2 ≤ t / Real.log t := by
      rw [div_le_div_iff₀ (by norm_num) hlogt_pos]
      have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (le_of_lt ht_pos)
      nlinarith
    have h2 : (C : ℝ) + 1 = B / 2 := by simp only [B]; ring
    linarith
  have hbound := hN₀ n hnN₀
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
    abs_of_nonneg (by positivity)] at hbound
  have hbase_ge : (n : ℝ) ≤ ((n ^ k : ℕ) : ℝ) := by
    have : n ≤ n ^ k := Nat.le_self_pow (by omega) n
    exact_mod_cast this
  have hpow_ge : (n : ℝ) ^ ((C : ℝ) + 1) ≤ ((n ^ k : ℕ) : ℝ) ^ (t / Real.log t) := by
    calc
      (n : ℝ) ^ ((C : ℝ) + 1) ≤ (n : ℝ) ^ (t / Real.log t) :=
        Real.rpow_le_rpow_of_exponent_le (le_of_lt hn_gt_one) hexp_ge
      _ ≤ ((n ^ k : ℕ) : ℝ) ^ (t / Real.log t) :=
        Real.rpow_le_rpow (le_of_lt hn_pos) hbase_ge (by positivity)
  have hpow_eq : (n : ℝ) ^ ((C : ℝ) + 1) = (n : ℝ) ^ C * (n : ℝ) := by
    rw [Real.rpow_add hn_pos, Real.rpow_natCast, Real.rpow_one]
  have hC_pos : (0 : ℝ) < (n : ℝ) ^ C := by positivity
  have hMle : M * (n : ℝ) ^ C ≤ M' * (n : ℝ) ^ C :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hC_pos)
  have hstrict : M' * (n : ℝ) ^ C < (n : ℝ) ^ C * (n : ℝ) := by nlinarith
  linarith

/-- **Refutation of `N^{log N} = O(n^{k^2})` (`main.tex:146`)**: for `N(n) = n^k` (`k ≥ 1`),
`N^{log N}` is not `O(n^C)` for any fixed exponent `C : ℕ`. -/
theorem not_isBigO_quasipoly_log_of_poly {k : ℕ} (hk : 1 ≤ k) (C : ℕ) :
    ¬ (fun n : ℕ ↦ ((n ^ k : ℕ) : ℝ) ^ (Real.log ((n ^ k : ℕ) : ℝ))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ C) := by
  intro hO
  apply not_isBigO_quasipoly_log_div_loglog_of_poly hk C
  refine IsBigO.trans ?_ hO
  rw [isBigO_iff]
  refine ⟨1, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨Nat.ceil (Real.exp (Real.exp 1)) + 1, fun n hn ↦ ?_⟩
  have hbase_ge : Real.exp (Real.exp 1) ≤ ((n ^ k : ℕ) : ℝ) := by
    have h1 : Real.exp (Real.exp 1) ≤ (Nat.ceil (Real.exp (Real.exp 1)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp (Real.exp 1)) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (Real.exp (Real.exp 1)) ≤ n)
    have h3 : (n : ℝ) ≤ ((n ^ k : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_self_pow (by omega) n
    linarith
  have hn1 : (1 : ℝ) ≤ ((n ^ k : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) < Real.exp (Real.exp 1) :=
      Real.one_lt_exp_iff.mpr (Real.exp_pos 1)
    linarith
  have hlog_ge : Real.exp 1 ≤ Real.log ((n ^ k : ℕ) : ℝ) := by
    have h1 := Real.log_le_log (Real.exp_pos _) hbase_ge
    rwa [Real.log_exp] at h1
  have hll_ge1 : (1 : ℝ) ≤ Real.log (Real.log ((n ^ k : ℕ) : ℝ)) := by
    have h1 := Real.log_le_log (Real.exp_pos 1) hlog_ge
    rwa [Real.log_exp] at h1
  have hdiv_le : Real.log ((n ^ k : ℕ) : ℝ) / Real.log (Real.log ((n ^ k : ℕ) : ℝ)) ≤
      Real.log ((n ^ k : ℕ) : ℝ) :=
    div_le_self (le_trans (le_of_lt (Real.exp_pos 1)) hlog_ge) hll_ge1
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
    abs_of_nonneg (Real.rpow_nonneg (by positivity) _), one_mul]
  exact Real.rpow_le_rpow_of_exponent_le hn1 hdiv_le

/-- **Refutation for `PaperLib`'s `Finset.fkBound` (`main.tex:146`)**: for `N(n) = n^k` (`k ≥ 1`),
`Finset.fkBound (n^k)` is not `O(n^C)` for any fixed exponent `C : ℕ`. -/
theorem not_isBigO_fkBound_of_poly {k : ℕ} (hk : 1 ≤ k) (C : ℕ) :
    ¬ (fun n : ℕ ↦ (Finset.fkBound (n ^ k) : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ C) := by
  intro hO
  rw [isBigO_iff] at hO
  obtain ⟨M, hM⟩ := hO
  rw [Filter.eventually_atTop] at hM
  obtain ⟨N₀, hN₀⟩ := hM
  let n : ℕ := max (max N₀ (Nat.ceil (max M 1) + 2)) (2 ^ (C + 2))
  have hnN₀ : N₀ ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hn_ge4 : 4 ≤ n ^ k := by
    have h4 : 4 ≤ 2 ^ (C + 2) := by
      calc
        4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (C + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hn4 : 4 ≤ n := le_trans h4 (le_max_right _ _)
    exact le_trans hn4 (Nat.le_self_pow (by omega) n)
  have hclog : C + 2 ≤ Nat.clog 2 (n ^ k) := by
    have hpow : 2 ^ (C + 2) ≤ n ^ k :=
      le_trans (le_max_right _ _) (Nat.le_self_pow (by omega) n)
    by_contra hlt
    push Not at hlt
    have h1 : n ^ k ≤ 2 ^ Nat.clog 2 (n ^ k) := Nat.le_pow_clog (by omega) (n ^ k)
    have h2 : 2 ^ Nat.clog 2 (n ^ k) < 2 ^ (C + 2) := Nat.pow_lt_pow_right (by omega) hlt
    omega
  have hfk : Finset.fkBound (n ^ k) = (n ^ k) ^ (2 * Nat.clog 2 (n ^ k) + 2) := by
    rw [Finset.fkBound_def]
    simp [show ¬ n ^ k < 4 by omega]
  have hge_pow : n ^ (C + 1) ≤ Finset.fkBound (n ^ k) := by
    rw [hfk]
    have hbase : n ≤ n ^ k := Nat.le_self_pow (by omega) n
    calc
      n ^ (C + 1) ≤ (n ^ k) ^ (C + 1) := Nat.pow_le_pow_left hbase _
      _ ≤ (n ^ k) ^ (2 * Nat.clog 2 (n ^ k) + 2) :=
        Nat.pow_le_pow_right (by omega) (by omega)
  have hbound := hN₀ n hnN₀
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)] at hbound
  have hge_real : (n : ℝ) ^ C * (n : ℝ) ≤ (Finset.fkBound (n ^ k) : ℝ) := by
    have h1 : ((n ^ (C + 1) : ℕ) : ℝ) ≤ (Finset.fkBound (n ^ k) : ℝ) := by exact_mod_cast hge_pow
    simpa [pow_succ] using h1
  have hnM : max M 1 < (n : ℝ) := by
    have h1 : Nat.ceil (max M 1) + 2 ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
    have h2 : max M 1 ≤ (Nat.ceil (max M 1) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (max M 1) : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith
  have hnC_pos : (0 : ℝ) < (n : ℝ) ^ C := by positivity
  have hMle : M * (n : ℝ) ^ C ≤ max M 1 * (n : ℝ) ^ C :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hnC_pos)
  nlinarith

/-- **Refutation of the `Ω(2^n)` lower bound under `N = O(2^n)` (`main.tex:146`)**: the singleton
PIDNF `F_n = {{0}}` on `n ≥ 1` variables has `N = 1 ≤ 2^n`, yet `Finset.fkDualize` dualizes `F_n`
in at most `2` recursive calls (constant, not `Ω(2^n)`). -/
theorem fkDualize_singleton_calls_le {n : ℕ} (hn : 1 ≤ n) :
    let F : Finset (Finset (Fin n)) := {{⟨0, by omega⟩}}
    F.card = 1 ∧ F.card ≤ 2 ^ n ∧ (Finset.fkDualize F).2 ≤ 2 := by
  let zero : Fin n := ⟨0, by omega⟩
  let F : Finset (Finset (Fin n)) := {{zero}}
  have htd : F.transversalDual = F := by
    ext T
    rw [Finset.mem_transversalDual_iff, Finset.isMinimalTransversal_iff]
    simp only [Finset.isTransversal_iff, F, Finset.mem_singleton, forall_eq]
    constructor
    · rintro ⟨⟨x, hx⟩, hmin⟩
      obtain ⟨hxT, hx0⟩ := Finset.mem_inter.mp hx
      rw [Finset.mem_singleton] at hx0
      subst hx0
      by_contra hne
      have hssub : ({zero} : Finset (Fin n)) ⊂ T :=
        (Finset.singleton_subset_iff.mpr hxT).ssubset_of_ne (Ne.symm hne)
      exact hmin {zero} hssub ⟨zero, by simp⟩
    · rintro rfl
      refine ⟨⟨zero, by simp⟩, fun T' hssub hT' ↦ ?_⟩
      obtain ⟨x, hx⟩ := hT'
      obtain ⟨hxT', hx0⟩ := Finset.mem_inter.mp hx
      rw [Finset.mem_singleton] at hx0
      subst hx0
      exact hssub.ne (Finset.Subset.antisymm hssub.subset (Finset.singleton_subset_iff.mpr hxT'))
  have hcalls := Finset.fkDualize_calls_le F
  rw [htd] at hcalls
  have hcard : F.card = 1 := by simp [F]
  rw [hcard] at hcalls
  have hfk1 : Finset.fkBound 1 = 1 := by simp [Finset.fkBound_def]
  rw [mul_one, hfk1] at hcalls
  exact ⟨hcard, by simpa [hcard] using Nat.one_le_two_pow, by omega⟩

end QuasipolynomialAndLowerBoundRefutations

end Papers.arxiv_2505_09642
