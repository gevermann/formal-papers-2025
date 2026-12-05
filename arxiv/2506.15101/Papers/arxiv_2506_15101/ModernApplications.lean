module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel M. Aguilera, "On the Modern
   Structure of the Gauss-Landau Theorem", arXiv:2506.15101, https://arxiv.org/abs/2506.15101.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Order.LandauAsymptotic
public import PaperLib.GroupTheory.Order.MinMax
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Papers.arxiv_2506_15101.GaussLandau
public import TauCeti.GroupTheory.Perm.Partition

import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.Fin

/-!
# Modern Applications of the Gauss–Landau Theorem

This module formalizes the modern applications and worked examples of the Gauss–Landau theorem:
- Unique disjoint cycle decomposition and order of permutations in `S_n`;
- The worked `S_{40}` example with disjoint cycles of lengths `24` and `16`;
- Landau's maximal-order function `g(n) = f(n)` (`Equiv.Perm.landau n`) and its partition-LCM
  characterization, together with Landau's asymptotic behavior `log f(x) / sqrt(x log x) → 1`;
- Full partition enumeration and classical and modern solutions for `n = 5`;
- Landau's 1958 three-variable GCD/LCM distributive identity via the prime-exponent median identity
  `exponent_median_identity`;
- The textbook example `gcd(60, 90) = 30` via the prime-exponent formula.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2506_15101

public section

/-! ### Permutation cycle decomposition and order -/

/-- Every permutation `π` of a finite type `α` decomposes uniquely as a product of pairwise
disjoint cycles, whose full cycle lengths (including 1-cycles for fixed points) are positive and
sum to `Fintype.card α`, and the order of `π` equals the LCM of its cycle lengths. -/
theorem permutation_cycle_decomposition_and_order_fintype {α : Type*} [Fintype α]
    [DecidableEq α] (π : Equiv.Perm α) :
    (∀ c ∈ π.cycleFactorsFinset, c.IsCycle) ∧
    (π.cycleFactorsFinset : Set (Equiv.Perm α)).Pairwise Equiv.Perm.Disjoint ∧
    π.cycleFactorsFinset.noncommProd id
      (fun _ h₁ _ h₂ hne ↦
        (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint π h₁ h₂ hne).commute) = π ∧
    (∀ C : Finset (Equiv.Perm α),
      (∀ c ∈ C, c.IsCycle) →
      ∀ hdisj : (C : Set (Equiv.Perm α)).Pairwise Equiv.Perm.Disjoint,
      C.noncommProd id (fun _ h₁ _ h₂ hne ↦ (hdisj h₁ h₂ hne).commute) = π →
      C = π.cycleFactorsFinset) ∧
    (∀ a ∈ π.fullCycleType, 0 < a) ∧
    π.fullCycleType.sum = Fintype.card α ∧
    orderOf π = π.fullCycleType.lcm ∧
    orderOf π = π.cycleType.lcm := by
  refine ⟨fun c hc ↦ (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1,
    Equiv.Perm.cycleFactorsFinset_pairwise_disjoint π,
    Equiv.Perm.cycleFactorsFinset_noncommProd π _,
    fun C hC hdisj hprod ↦ ?_,
    fun _ ha ↦ Equiv.Perm.pos_of_mem_fullCycleType ha,
    Equiv.Perm.sum_fullCycleType π,
    ?_,
    (Equiv.Perm.lcm_cycleType π).symm⟩
  · exact (Equiv.Perm.cycleFactorsFinset_eq_finset.mpr ⟨hC, hdisj, hprod⟩).symm
  · rw [Equiv.Perm.fullCycleType_def, Equiv.Perm.lcm_parts_partition]

/-- Specialization of unique disjoint cycle decomposition and the LCM order formula to the
symmetric group `S_n = Equiv.Perm (Fin n)`. -/
theorem permutation_cycle_decomposition_and_order {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (∀ c ∈ π.cycleFactorsFinset, c.IsCycle) ∧
    (π.cycleFactorsFinset : Set (Equiv.Perm (Fin n))).Pairwise Equiv.Perm.Disjoint ∧
    π.cycleFactorsFinset.noncommProd id
      (fun _ h₁ _ h₂ hne ↦
        (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint π h₁ h₂ hne).commute) = π ∧
    (∀ C : Finset (Equiv.Perm (Fin n)),
      (∀ c ∈ C, c.IsCycle) →
      ∀ hdisj : (C : Set (Equiv.Perm (Fin n))).Pairwise Equiv.Perm.Disjoint,
      C.noncommProd id (fun _ h₁ _ h₂ hne ↦ (hdisj h₁ h₂ hne).commute) = π →
      C = π.cycleFactorsFinset) ∧
    (∀ a ∈ π.fullCycleType, 0 < a) ∧
    π.fullCycleType.sum = n ∧
    orderOf π = π.fullCycleType.lcm ∧
    orderOf π = π.cycleType.lcm := by
  simpa [Fintype.card_fin] using permutation_cycle_decomposition_and_order_fintype π

/-! ### Worked problem: `S_{40}` with disjoint cycles of lengths 24 and 16 -/

/-- Computation of `Nat.lcm 24 16 = 48` via the two-number Gauss–Landau formula over
`P = {2, 3}` with `24 = 2 ^ 3 * 3 ^ 1` and `16 = 2 ^ 4 * 3 ^ 0`. -/
theorem lcm_24_16_via_gauss_landau : Nat.lcm 24 16 = 48 := by
  let P : Finset ℕ := {2, 3}
  have hP : ∀ p ∈ P, p.Prime := by
    intro p hp
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
  let α : ℕ → ℕ := fun p ↦ if p = 2 then 3 else if p = 3 then 1 else 0
  let β : ℕ → ℕ := fun p ↦ if p = 2 then 4 else 0
  have h24 : 24 = ∏ p ∈ P, p ^ α p := by
    simp [P, α]
  have h16 : 16 = ∏ p ∈ P, p ^ β p := by
    simp [P, β]
  rw [lcm_eq_prod_max hP h24 h16]
  simp [P, α, β]

private theorem isCycle_sumCongr_left {α β : Type*} {σ : Equiv.Perm α} (hσ : σ.IsCycle) :
    (Equiv.Perm.sumCongr σ (1 : Equiv.Perm β)).IsCycle := by
  obtain ⟨x, hx, hsame⟩ := hσ
  refine ⟨Sum.inl x, ?_, fun y hy ↦ ?_⟩
  · simpa using hx
  · cases y with
    | inl a =>
      have ha : σ a ≠ a := by simpa using hy
      obtain ⟨k, rfl⟩ := hsame ha
      refine ⟨k, ?_⟩
      have hzpow : Equiv.Perm.sumCongr σ (1 : Equiv.Perm β) ^ k =
          Equiv.Perm.sumCongr (σ ^ k) (1 : Equiv.Perm β) := by
        simpa [Equiv.Perm.sumCongrHom] using
          (map_zpow (Equiv.Perm.sumCongrHom α β) (σ, (1 : Equiv.Perm β)) k).symm
      change (Equiv.Perm.sumCongr σ (1 : Equiv.Perm β) ^ k) (Sum.inl x) = Sum.inl ((σ ^ k) x)
      rw [hzpow]
      simp
    | inr b =>
      simp at hy

private theorem isCycle_sumCongr_right {α β : Type*} {τ : Equiv.Perm β} (hτ : τ.IsCycle) :
    (Equiv.Perm.sumCongr (1 : Equiv.Perm α) τ).IsCycle := by
  obtain ⟨y, hy, hsame⟩ := hτ
  refine ⟨Sum.inr y, ?_, fun x hx ↦ ?_⟩
  · simpa using hy
  · cases x with
    | inl a =>
      simp at hx
    | inr b =>
      have hb : τ b ≠ b := by simpa using hx
      obtain ⟨k, rfl⟩ := hsame hb
      refine ⟨k, ?_⟩
      have hzpow : Equiv.Perm.sumCongr (1 : Equiv.Perm α) τ ^ k =
          Equiv.Perm.sumCongr (1 : Equiv.Perm α) (τ ^ k) := by
        simpa [Equiv.Perm.sumCongrHom] using
          (map_zpow (Equiv.Perm.sumCongrHom α β) ((1 : Equiv.Perm α), τ) k).symm
      change (Equiv.Perm.sumCongr (1 : Equiv.Perm α) τ ^ k) (Sum.inr y) = Sum.inr ((τ ^ k) y)
      rw [hzpow]
      simp

private theorem card_support_sumCongr_left {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (σ : Equiv.Perm α) :
    (Equiv.Perm.sumCongr σ (1 : Equiv.Perm β)).support.card = σ.support.card := by
  have heq : (Equiv.Perm.sumCongr σ (1 : Equiv.Perm β)).support =
      σ.support.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext x
    cases x with
    | inl a => simp [Equiv.Perm.mem_support]
    | inr b => simp [Equiv.Perm.mem_support]
  rw [heq, Finset.card_map]

private theorem card_support_sumCongr_right {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (τ : Equiv.Perm β) :
    (Equiv.Perm.sumCongr (1 : Equiv.Perm α) τ).support.card = τ.support.card := by
  have heq : (Equiv.Perm.sumCongr (1 : Equiv.Perm α) τ).support =
      τ.support.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x
    cases x with
    | inl a => simp [Equiv.Perm.mem_support]
    | inr b => simp [Equiv.Perm.mem_support]
  rw [heq, Finset.card_map]

private theorem finRotate_support_eq_univ {m : ℕ} (hm : 2 ≤ m) :
    (finRotate m).support = Finset.univ := by
  ext i
  simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  by_cases hi : i.val < k + 1
  · intro heq
    have hval := congrArg Fin.val heq
    have hrot : (finRotate (k + 2) i).val = i.val + 1 := by
      have h1 := finRotate_of_lt (n := k + 1) hi
      have hi' : i = ⟨i.val, hi.trans_le (Nat.le_succ _)⟩ := rfl
      rw [hi', h1]
    omega
  · have hlast : i = Fin.last (k + 1) := by
      ext
      simp only [Fin.val_last]
      omega
    subst hlast
    rw [finRotate_last]
    intro heq
    have hval := congrArg Fin.val heq
    simp at hval

/-- There exists a permutation `π ∈ S_{40}` consisting of two disjoint cycles of lengths `24`
and `16`, constructed explicitly from `finRotate 24` and `finRotate 16` via
`Equiv.Perm.sumCongr` and `finSumFinEquiv`. -/
theorem exists_perm_fin40_cycleType_24_16 :
    ∃ π : Equiv.Perm (Fin 40), π.fullCycleType = {24, 16} ∧ π.cycleType = {24, 16} := by
  let σ₁ : Equiv.Perm (Fin 24 ⊕ Fin 16) := Equiv.Perm.sumCongr (finRotate 24) 1
  let σ₂ : Equiv.Perm (Fin 24 ⊕ Fin 16) := Equiv.Perm.sumCongr 1 (finRotate 16)
  let σ : Equiv.Perm (Fin 24 ⊕ Fin 16) := Equiv.Perm.sumCongr (finRotate 24) (finRotate 16)
  have hmul : σ = σ₁ * σ₂ := by
    ext x
    cases x <;> simp [σ, σ₁, σ₂]
  have hdisj : σ₁.Disjoint σ₂ := by
    intro x
    cases x with
    | inl a => right; simp [σ₂]
    | inr b => left; simp [σ₁]
  have hc₁ : σ₁.IsCycle := isCycle_sumCongr_left (isCycle_finRotate_of_le (by decide))
  have hc₂ : σ₂.IsCycle := isCycle_sumCongr_right (isCycle_finRotate_of_le (by decide))
  have hct₁ : σ₁.cycleType = {24} := by
    rw [hc₁.cycleType, card_support_sumCongr_left, finRotate_support_eq_univ (by decide)]
    simp
  have hct₂ : σ₂.cycleType = {16} := by
    rw [hc₂.cycleType, card_support_sumCongr_right, finRotate_support_eq_univ (by decide)]
    simp
  have hct : σ.cycleType = {24, 16} := by
    rw [hmul, Equiv.Perm.Disjoint.cycleType_mul hdisj, hct₁, hct₂]
    rfl
  have hsupp : σ.support = Finset.univ := by
    ext x
    simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
    cases x <;> simp [σ]
  have hfct : σ.fullCycleType = {24, 16} := by
    rw [Equiv.Perm.fullCycleType_eq_cycleType hsupp, hct]
  refine ⟨finSumFinEquiv.permCongr σ, ?_, ?_⟩
  · rw [Equiv.Perm.fullCycleType_permCongr, hfct]
  · rw [Equiv.Perm.cycleType_permCongr, hct]

/-- Any permutation `π ∈ S_{40}` with full cycle type `{24, 16}` has order `48`, satisfies
`π ^ 48 = 1`, and has `48` as the least positive exponent killing `π`. -/
theorem orderOf_perm_fin40_cycles_24_16 {π : Equiv.Perm (Fin 40)}
    (hπ : π.fullCycleType = {24, 16}) :
    orderOf π = 48 ∧ π ^ 48 = 1 ∧ ∀ m : ℕ, 0 < m → π ^ m = 1 → 48 ≤ m := by
  have hord : orderOf π = 48 := by
    have hdec := (permutation_cycle_decomposition_and_order π).2.2.2.2.2.2.1
    rw [hdec, hπ]
    change (24 ::ₘ ({16} : Multiset ℕ)).lcm = 48
    rw [Multiset.lcm_cons, Multiset.lcm_singleton]
    exact lcm_24_16_via_gauss_landau
  refine ⟨hord, ?_, fun m hm hpow ↦ ?_⟩
  · rw [← hord]
    exact pow_orderOf_eq_one π
  · rw [← hord]
    exact orderOf_le_of_pow_eq_one hm hpow

/-! ### Landau's function and partition-LCM characterization -/

/-- `Equiv.Perm.landau n` is the greatest order of a permutation in `S_n = Equiv.Perm (Fin n)`. -/
theorem isGreatest_landau_orderOf (n : ℕ) :
    IsGreatest {k : ℕ | ∃ π : Equiv.Perm (Fin n), orderOf π = k} (Equiv.Perm.landau n) := by
  refine ⟨Equiv.Perm.exists_orderOf_eq_landau n, ?_⟩
  rintro k ⟨π, rfl⟩
  exact Equiv.Perm.orderOf_le_landau π

/-- `Equiv.Perm.landau n` is the greatest LCM of the parts of any integer partition of `n`. -/
theorem isGreatest_landau_partition_lcm (n : ℕ) :
    IsGreatest {k : ℕ | ∃ p : Nat.Partition n, p.parts.lcm = k} (Equiv.Perm.landau n) := by
  have hset : {k : ℕ | ∃ p : Nat.Partition n, p.parts.lcm = k} =
      {k : ℕ | ∃ π : Equiv.Perm (Fin n), orderOf π = k} := by
    ext k
    simp only [Set.mem_ofPred_eq]
    have hiff := @Equiv.Perm.exists_orderOf_eq_iff (Fin n) _ k
    rw [Nat.card_fin] at hiff
    exact hiff.symm
  rw [hset]
  exact isGreatest_landau_orderOf n

/-- Finite supremum form of Landau's function over all integer partitions of `n`. -/
theorem landau_eq_sup_partition_lcm (n : ℕ) :
    Equiv.Perm.landau n =
      (Finset.univ : Finset (Nat.Partition n)).sup fun p ↦ p.parts.lcm := by
  have hG := isGreatest_landau_partition_lcm n
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := hG.1
    rw [← hp]
    exact Finset.le_sup (f := fun q : Nat.Partition n ↦ q.parts.lcm) (Finset.mem_univ p)
  · refine Finset.sup_le fun p _ ↦ ?_
    exact hG.2 ⟨p, rfl⟩

/-- `sSup` form of Landau's function over the set of partition LCMs of `n`. -/
theorem landau_eq_sSup_partition_lcm (n : ℕ) :
    Equiv.Perm.landau n = sSup {k : ℕ | ∃ p : Nat.Partition n, p.parts.lcm = k} :=
  (isGreatest_landau_partition_lcm n).csSup_eq.symm

/-! ### Landau's asymptotic behavior -/

/-- Landau's asymptotic theorem for `g(n) = f(n)` along the natural numbers:
`log g(n) / sqrt(n log n) → 1` as `n → ∞`. -/
theorem landau_asymptotic_nat :
    Filter.Tendsto
      (fun n : ℕ ↦ Real.log (Equiv.Perm.landau n : ℝ) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
      Filter.atTop (nhds 1) :=
  Equiv.Perm.tendsto_log_landau_div_sqrt_mul_log

/-- Landau's asymptotic theorem for `f(⌊x⌋)` along the reals:
`log f(⌊x⌋) / sqrt(x log x) → 1` as `x → ∞`. -/
theorem landau_asymptotic_real :
    Filter.Tendsto
      (fun x : ℝ ↦ Real.log (Equiv.Perm.landau ⌊x⌋₊ : ℝ) / Real.sqrt (x * Real.log x))
      Filter.atTop (nhds 1) :=
  Equiv.Perm.tendsto_log_landau_floor_div_sqrt_mul_log

/-! ### Worked problem: `n = 5` partition enumeration, classical and modern solutions -/

private theorem multiset_pos_sum_eq_zero {m : Multiset ℕ} (hpos : ∀ a ∈ m, 0 < a)
    (hsum : m.sum = 0) : m = 0 := by
  induction m using Multiset.induction_on with
  | empty => rfl
  | cons a s _ =>
    have ha : 0 < a := hpos a (Multiset.mem_cons_self a s)
    rw [Multiset.sum_cons] at hsum
    omega

private theorem multiset_pos_sum_eq_one {m : Multiset ℕ} (hpos : ∀ a ∈ m, 0 < a)
    (hsum : m.sum = 1) : m = {1} := by
  induction m using Multiset.induction_on with
  | empty => simp at hsum
  | cons a s _ =>
    have ha : 0 < a := hpos a (Multiset.mem_cons_self a s)
    have hspos : ∀ b ∈ s, 0 < b := fun b hb ↦ hpos b (Multiset.mem_cons_of_mem hb)
    rw [Multiset.sum_cons] at hsum
    have ha1 : a = 1 := by omega
    have hs0 : s.sum = 0 := by omega
    rw [ha1, multiset_pos_sum_eq_zero hspos hs0]
    rfl

private theorem multiset_pos_sum_eq_two {m : Multiset ℕ} (hpos : ∀ a ∈ m, 0 < a)
    (hsum : m.sum = 2) : m = {2} ∨ m = {1, 1} := by
  induction m using Multiset.induction_on with
  | empty => simp at hsum
  | cons a s _ =>
    have ha : 0 < a := hpos a (Multiset.mem_cons_self a s)
    have hspos : ∀ b ∈ s, 0 < b := fun b hb ↦ hpos b (Multiset.mem_cons_of_mem hb)
    rw [Multiset.sum_cons] at hsum
    have ha_cases : a = 1 ∨ a = 2 := by omega
    rcases ha_cases with rfl | rfl
    · right
      rw [multiset_pos_sum_eq_one hspos (by omega)]
      rfl
    · left
      rw [multiset_pos_sum_eq_zero hspos (by omega)]
      rfl

private theorem multiset_pos_sum_eq_three {m : Multiset ℕ} (hpos : ∀ a ∈ m, 0 < a)
    (hsum : m.sum = 3) : m = {3} ∨ m = {2, 1} ∨ m = {1, 1, 1} := by
  induction m using Multiset.induction_on with
  | empty => simp at hsum
  | cons a s _ =>
    have ha : 0 < a := hpos a (Multiset.mem_cons_self a s)
    have hspos : ∀ b ∈ s, 0 < b := fun b hb ↦ hpos b (Multiset.mem_cons_of_mem hb)
    rw [Multiset.sum_cons] at hsum
    have ha_cases : a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases ha_cases with rfl | rfl | rfl
    · rcases multiset_pos_sum_eq_two hspos (by omega) with rfl | rfl
      · right; left; exact Multiset.cons_swap 1 2 0
      · right; right; rfl
    · right; left
      rw [multiset_pos_sum_eq_one hspos (by omega)]
      rfl
    · left
      rw [multiset_pos_sum_eq_zero hspos (by omega)]
      rfl

private theorem multiset_pos_sum_eq_four {m : Multiset ℕ} (hpos : ∀ a ∈ m, 0 < a)
    (hsum : m.sum = 4) :
    m = {4} ∨ m = {3, 1} ∨ m = {2, 2} ∨ m = {2, 1, 1} ∨ m = {1, 1, 1, 1} := by
  induction m using Multiset.induction_on with
  | empty => simp at hsum
  | cons a s _ =>
    have ha : 0 < a := hpos a (Multiset.mem_cons_self a s)
    have hspos : ∀ b ∈ s, 0 < b := fun b hb ↦ hpos b (Multiset.mem_cons_of_mem hb)
    rw [Multiset.sum_cons] at hsum
    have ha_cases : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
    rcases ha_cases with rfl | rfl | rfl | rfl
    · rcases multiset_pos_sum_eq_three hspos (by omega) with rfl | rfl | rfl
      · right; left; exact Multiset.cons_swap 1 3 0
      · right; right; right; left; exact Multiset.cons_swap 1 2 {1}
      · right; right; right; right; rfl
    · rcases multiset_pos_sum_eq_two hspos (by omega) with rfl | rfl
      · right; right; left; rfl
      · right; right; right; left; rfl
    · right; left
      rw [multiset_pos_sum_eq_one hspos (by omega)]
      rfl
    · left
      rw [multiset_pos_sum_eq_zero hspos (by omega)]
      rfl

private theorem multiset_pos_sum_eq_five {m : Multiset ℕ} (hpos : ∀ a ∈ m, 0 < a)
    (hsum : m.sum = 5) :
    m = {5} ∨ m = {4, 1} ∨ m = {3, 2} ∨ m = {3, 1, 1} ∨
      m = {2, 2, 1} ∨ m = {2, 1, 1, 1} ∨ m = {1, 1, 1, 1, 1} := by
  induction m using Multiset.induction_on with
  | empty => simp at hsum
  | cons a s _ =>
    have ha : 0 < a := hpos a (Multiset.mem_cons_self a s)
    have hspos : ∀ b ∈ s, 0 < b := fun b hb ↦ hpos b (Multiset.mem_cons_of_mem hb)
    rw [Multiset.sum_cons] at hsum
    have ha_cases : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
    rcases ha_cases with rfl | rfl | rfl | rfl | rfl
    · rcases multiset_pos_sum_eq_four hspos (by omega) with rfl | rfl | rfl | rfl | rfl
      · right; left; exact Multiset.cons_swap 1 4 0
      · right; right; right; left; exact Multiset.cons_swap 1 3 {1}
      · right; right; right; right; left
        exact (Multiset.cons_swap 1 2 {2}).trans (congrArg (2 ::ₘ ·) (Multiset.cons_swap 1 2 0))
      · right; right; right; right; right; left; exact Multiset.cons_swap 1 2 {1, 1}
      · right; right; right; right; right; right; rfl
    · rcases multiset_pos_sum_eq_three hspos (by omega) with rfl | rfl | rfl
      · right; right; left; exact Multiset.cons_swap 2 3 0
      · right; right; right; right; left; rfl
      · right; right; right; right; right; left; rfl
    · rcases multiset_pos_sum_eq_two hspos (by omega) with rfl | rfl
      · right; right; left; rfl
      · right; right; right; left; rfl
    · right; left
      rw [multiset_pos_sum_eq_one hspos (by omega)]
      rfl
    · left
      rw [multiset_pos_sum_eq_zero hspos (by omega)]
      rfl

/-- Exact enumeration of all 7 integer partitions of `5`. -/
theorem partition_five_parts_image :
    (Finset.univ : Finset (Nat.Partition 5)).image Nat.Partition.parts =
      {{5}, {4, 1}, {3, 2}, {3, 1, 1}, {2, 2, 1}, {2, 1, 1, 1}, {1, 1, 1, 1, 1}} := by
  ext m
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨p, rfl⟩
    exact multiset_pos_sum_eq_five (fun _ ha ↦ p.parts_pos ha) p.parts_sum
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨⟨{5}, by simp, by simp⟩, rfl⟩
    · exact ⟨⟨{4, 1}, by simp, by simp⟩, rfl⟩
    · exact ⟨⟨{3, 2}, by simp, by simp⟩, rfl⟩
    · exact ⟨⟨{3, 1, 1}, by simp, by simp⟩, rfl⟩
    · exact ⟨⟨{2, 2, 1}, by simp, by simp⟩, rfl⟩
    · exact ⟨⟨{2, 1, 1, 1}, by simp, by simp⟩, rfl⟩
    · exact ⟨⟨{1, 1, 1, 1, 1}, by simp, by simp⟩, rfl⟩

/-- The number of integer partitions of `5` is `7`. -/
theorem card_partition_five : Fintype.card (Nat.Partition 5) = 7 := by
  have hinj : Function.Injective (Nat.Partition.parts : Nat.Partition 5 → Multiset ℕ) :=
    fun _ _ h ↦ Nat.Partition.ext h
  rw [← Finset.card_univ, ← Finset.card_image_of_injective _ hinj, partition_five_parts_image]
  decide

/-- Table of least common multiples for all 7 integer partitions of `5`. -/
theorem partition_five_lcm_table :
    ({5} : Multiset ℕ).lcm = 5 ∧
    ({4, 1} : Multiset ℕ).lcm = 4 ∧
    ({3, 2} : Multiset ℕ).lcm = 6 ∧
    ({3, 1, 1} : Multiset ℕ).lcm = 3 ∧
    ({2, 2, 1} : Multiset ℕ).lcm = 2 ∧
    ({2, 1, 1, 1} : Multiset ℕ).lcm = 2 ∧
    ({1, 1, 1, 1, 1} : Multiset ℕ).lcm = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Multiset.lcm_singleton]
    rfl
  · simp [Multiset.lcm_cons, Multiset.lcm_singleton]
  · change (3 ::ₘ ({2} : Multiset ℕ)).lcm = 6
    rw [Multiset.lcm_cons, Multiset.lcm_singleton]
    decide
  · simp [Multiset.lcm_cons, Multiset.lcm_singleton]
  · simp [Multiset.lcm_cons, Multiset.lcm_singleton]
  · simp [Multiset.lcm_cons, Multiset.lcm_singleton]
  · simp [Multiset.lcm_cons, Multiset.lcm_singleton]

/-- Classical solution for `f(5) = 6`: evaluating the supremum of partition LCMs over the
complete enumeration of all 7 partitions of `5`. -/
theorem landau_five_classical : Equiv.Perm.landau 5 = 6 := by
  rw [landau_eq_sup_partition_lcm 5]
  have hsup :
      ((Finset.univ : Finset (Nat.Partition 5)).sup fun p ↦ p.parts.lcm) =
        ((Finset.univ : Finset (Nat.Partition 5)).image Nat.Partition.parts).sup Multiset.lcm := by
    rw [Finset.sup_image]
    rfl
  rw [hsup, partition_five_parts_image]
  obtain ⟨h5, h41, h32, h311, h221, h2111, h11111⟩ := partition_five_lcm_table
  simp only [Finset.sup_insert, Finset.sup_singleton, h5, h41, h32, h311, h221, h2111, h11111]
  decide

/-- The prime exponent vector of `3` is `(0, 1, 0, 0, ...)`. -/
theorem primeExponentVec_three :
    primeExponentVec 3 = fun j ↦ if j = 1 then 1 else 0 := by
  funext j
  rw [primeExponentVec_apply]
  split_ifs with hj
  · subst hj
    rw [Nat.nth_prime_one_eq_three]
    exact Nat.Prime.factorization_self Nat.prime_three
  · have hne : Nat.nth Nat.Prime j ≠ 3 := by
      rw [← Nat.nth_prime_one_eq_three]
      intro heq
      exact hj (Nat.nth_injective Nat.infinite_setOfPred_prime heq)
    rw [Nat.prime_three.factorization, Finsupp.single_eq_of_ne hne]

/-- The prime exponent vector of `2` is `(1, 0, 0, 0, ...)`. -/
theorem primeExponentVec_two :
    primeExponentVec 2 = fun j ↦ if j = 0 then 1 else 0 := by
  funext j
  rw [primeExponentVec_apply]
  split_ifs with hj
  · subst hj
    rw [Nat.nth_prime_zero_eq_two]
    exact Nat.Prime.factorization_self Nat.prime_two
  · have hne : Nat.nth Nat.Prime j ≠ 2 := by
      rw [← Nat.nth_prime_zero_eq_two]
      intro heq
      exact hj (Nat.nth_injective Nat.infinite_setOfPred_prime heq)
    rw [Nat.prime_two.factorization, Finsupp.single_eq_of_ne hne]

/-- Modern solution for `lcm(3, 2) = 6` via the infinite-product Gauss–Landau theorem and the
prime exponent vectors of `3` and `2`. -/
theorem lcm_three_two_modern :
    Nat.lcm 3 2 =
      ∏ᶠ j : ℕ, (Nat.nth Nat.Prime j) ^ max (primeExponentVec 3 j) (primeExponentVec 2 j) ∧
    Nat.lcm 3 2 = 6 := by
  have hprod :
      Nat.lcm 3 2 =
        ∏ᶠ j : ℕ, (Nat.nth Nat.Prime j) ^ max (primeExponentVec 3 j) (primeExponentVec 2 j) := by
    let a : Bool → ℕ := fun b ↦ if b then 3 else 2
    have hne : (Finset.univ : Finset Bool).Nonempty := ⟨true, Finset.mem_univ _⟩
    have ha : ∀ b ∈ (Finset.univ : Finset Bool), 0 < a b := by
      intro b _
      cases b <;> decide
    have hmod := gauss_landau_modern_lcm hne ha
    have hlcm : (Finset.univ : Finset Bool).lcm a = Nat.lcm 3 2 := by
      rw [show (Finset.univ : Finset Bool) = {true, false} by decide]
      simp [a, Finset.lcm_insert, Finset.lcm_singleton]
      rfl
    rw [hlcm] at hmod
    rw [hmod]
    refine finprod_congr fun j ↦ ?_
    congr 1
  refine ⟨hprod, ?_⟩
  rw [hprod, primeExponentVec_three, primeExponentVec_two]
  have hsub :
      Function.mulSupport
          (fun j : ℕ ↦
            (Nat.nth Nat.Prime j) ^ max (if j = 1 then 1 else 0) (if j = 0 then 1 else 0)) ⊆
        (({0, 1} : Finset ℕ) : Set ℕ) := by
    intro j hj
    simp only [Function.mem_mulSupport] at hj
    by_contra hnot
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    obtain ⟨hj0, hj1⟩ := hnot
    simp [hj0, hj1] at hj
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
  simp [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]

/-! ### Problem (Landau, 1958): 3-variable GCD/LCM distributive identity -/

/-- Prime-exponent median identity underlying Landau's 1958 problem. -/
theorem exponent_median_identity (α β γ : ℕ) :
    min (max α β) (min (max β γ) (max α γ)) =
      max (min α β) (max (min β γ) (min α γ)) := by
  omega

/-- Landau's 1958 three-variable GCD/LCM identity for positive natural numbers, proved by
comparing prime-power exponents via `eq_finprod_prime` and `exponent_median_identity`. -/
theorem landau_1958_pos {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Nat.gcd (Nat.lcm a b) (Nat.gcd (Nat.lcm b c) (Nat.lcm a c)) =
      Nat.lcm (Nat.gcd a b) (Nat.lcm (Nat.gcd b c) (Nat.gcd a c)) := by
  have hab_lcm : 0 < Nat.lcm a b := Nat.lcm_pos ha hb
  have hbc_lcm : 0 < Nat.lcm b c := Nat.lcm_pos hb hc
  have hac_lcm : 0 < Nat.lcm a c := Nat.lcm_pos ha hc
  have hbc_ac_gcd : 0 < Nat.gcd (Nat.lcm b c) (Nat.lcm a c) :=
    Nat.gcd_pos_of_pos_left _ hbc_lcm
  have hlhs_pos : 0 < Nat.gcd (Nat.lcm a b) (Nat.gcd (Nat.lcm b c) (Nat.lcm a c)) :=
    Nat.gcd_pos_of_pos_left _ hab_lcm
  have hab_gcd : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ ha
  have hbc_gcd : 0 < Nat.gcd b c := Nat.gcd_pos_of_pos_left _ hb
  have hac_gcd : 0 < Nat.gcd a c := Nat.gcd_pos_of_pos_left _ ha
  have hbc_ac_lcm : 0 < Nat.lcm (Nat.gcd b c) (Nat.gcd a c) :=
    Nat.lcm_pos hbc_gcd hac_gcd
  have hrhs_pos : 0 < Nat.lcm (Nat.gcd a b) (Nat.lcm (Nat.gcd b c) (Nat.gcd a c)) :=
    Nat.lcm_pos hab_gcd hbc_ac_lcm
  rw [eq_finprod_prime hlhs_pos, eq_finprod_prime hrhs_pos]
  congr 1
  funext p
  congr 1
  rw [Nat.factorization_gcd hab_lcm.ne' hbc_ac_gcd.ne', Finsupp.inf_apply,
    Nat.factorization_lcm ha.ne' hb.ne', Finsupp.sup_apply,
    Nat.factorization_gcd hbc_lcm.ne' hac_lcm.ne', Finsupp.inf_apply,
    Nat.factorization_lcm hb.ne' hc.ne', Finsupp.sup_apply,
    Nat.factorization_lcm ha.ne' hc.ne', Finsupp.sup_apply,
    Nat.factorization_lcm hab_gcd.ne' hbc_ac_lcm.ne', Finsupp.sup_apply,
    Nat.factorization_gcd ha.ne' hb.ne', Finsupp.inf_apply,
    Nat.factorization_lcm hbc_gcd.ne' hac_gcd.ne', Finsupp.sup_apply,
    Nat.factorization_gcd hb.ne' hc.ne', Finsupp.inf_apply,
    Nat.factorization_gcd ha.ne' hc.ne', Finsupp.inf_apply]
  exact exponent_median_identity (a.factorization p) (b.factorization p) (c.factorization p)

/-- Landau's 1958 three-variable GCD/LCM identity for all natural numbers `a, b, c : ℕ`. -/
theorem landau_1958 (a b c : ℕ) :
    Nat.gcd (Nat.lcm a b) (Nat.gcd (Nat.lcm b c) (Nat.lcm a c)) =
      Nat.lcm (Nat.gcd a b) (Nat.lcm (Nat.gcd b c) (Nat.gcd a c)) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [Nat.lcm_eq_right (Nat.gcd_dvd_right b c)]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [Nat.lcm_eq_left (Nat.gcd_dvd_right a c)]
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp only [Nat.lcm_zero_right, Nat.gcd_zero_right]
    rw [Nat.lcm_comm b a,
      Nat.lcm_eq_right (dvd_trans (Nat.gcd_dvd_left a b) (Nat.dvd_lcm_left a b))]
  exact landau_1958_pos ha hb hc

/-! ### Textbook example: `gcd(60, 90) = 30` -/

/-- Computation of `Nat.gcd 60 90 = 30` via the two-number Gauss–Landau formula over
`P = {2, 3, 5}` with `60 = 2 ^ 2 * 3 ^ 1 * 5 ^ 1` and `90 = 2 ^ 1 * 3 ^ 2 * 5 ^ 1`. -/
theorem gcd_60_90_via_gauss_landau : Nat.gcd 60 90 = 30 := by
  let P : Finset ℕ := {2, 3, 5}
  have hP : ∀ p ∈ P, p.Prime := by
    intro p hp
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact Nat.prime_five
  let α : ℕ → ℕ := fun p ↦ if p = 2 then 2 else if p = 3 then 1 else if p = 5 then 1 else 0
  let β : ℕ → ℕ := fun p ↦ if p = 2 then 1 else if p = 3 then 2 else if p = 5 then 1 else 0
  have h60 : 60 = ∏ p ∈ P, p ^ α p := by
    simp [P, α]
  have h90 : 90 = ∏ p ∈ P, p ^ β p := by
    simp [P, β]
  rw [gcd_eq_prod_min hP h60 h90]
  simp [P, α, β]

end

end Papers.arxiv_2506_15101
