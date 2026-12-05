module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Aniket Murhekar, "Existence of
   2-EFX Allocations of Chores", arXiv:2507.19461, https://arxiv.org/abs/2507.19461. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19461.Defs
import Papers.arxiv_2507_19461.EREquilibrium
import Papers.arxiv_2507_19461.Framework
import Papers.arxiv_2507_19461.MPBExistence
import Papers.arxiv_2507_19461.Prelims
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Applications of the Framework: 2-EFX, 4-EFX, and Small-Chores EFX Allocations

This module formalizes Sections 4.1, 4.2, and 4.4 of Jugal Garg and Aniket Murhekar,
*"Existence of 2-EFX Allocations of Chores"* (`arXiv:2507.19461`):

* **Lemma 3 (`ChoreInstance.mpb_pef1_is_two_efx_friendly`, `lem:2ef`, `main.tex:477-499`)**:
  Every complete integral MPB + `pEF1` allocation `(X, p)` (with `n ≤ m`) is `2`-EFX-friendly.
* **Theorem 4 (`ChoreInstance.exists_two_efx`, `thm:2efx`, `main.tex:471-473`)**:
  Every chore division instance with positive additive disutilities (`0 < n`) admits a complete
  `2`-EFX allocation.
* **Theorem 7 (`ChoreInstance.exists_efx_small_chores` and
  `ChoreInstance.exists_efx_small_chores_keeping_singletons`, `thm:small`, `main.tex:597-608`)**:
  When `m ≤ 2n` (`0 < n`), a complete exact `EFX` allocation always exists via the two-phase
  reverse/forward round-robin algorithm and the ordered framework theorem; moreover, for
  `n < m ≤ 2n` and any subset `A` with `m - n ≤ n - |A|`, every agent gets at least one chore and
  every agent in `A` receives a singleton bundle.
* **Theorem 5 (`ChoreInstance.four_efx_from_er_equilibrium` and `ChoreInstance.exists_four_efx`,
  `thm:4efx`, `main.tex:508-543`)**:
  Given an earning-restricted competitive equilibrium with `e_i = 1` and `c_j = 1 / 2`, rounding
  and re-allocating high-priced chores produces a `4`-EFX-friendly allocation and hence a complete
  `4`-EFX allocation; combined with Theorem 1 and Theorem 7, every chore instance (`0 < n`) admits
  a complete `4`-EFX allocation.
-/

public section

namespace Papers.arxiv_2507_19461

open Cslib.GameTheory.FairDivision.Indivisible BundleAllocation

namespace ChoreInstance

variable {n m : ℕ} (I : ChoreInstance n m)

/-! ### Section 4.1: Lemma 3 (`lem:2ef`) and Theorem 4 (`thm:2efx`) -/

/-- **Lemma 3 (`lem:2ef`, `main.tex:477-499`)**: If `(X, p)` is a complete integral MPB allocation
that is `pEF1` (with `n ≤ m`, ensuring every agent has a nonempty bundle), then `X` is
`2`-EFX-friendly. -/
theorem mpb_pef1_is_two_efx_friendly (hnm : n ≤ m)
    {X : BundleAllocation n m} {p : Fin m → ℝ}
    (hXcomp : X.IsComplete) (hXmpb : I.IsMPB X p) (hXpef1 : IsPEF1 p X) :
    I.IsEFXFriendly 2 X := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine (I.isEFXFriendly_iff).2 ⟨∅, Fin.elim0, (I.isEFXFriendlyWith_iff).2 ?_⟩
    exact ⟨hXcomp, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hp_pos : ∀ j : Fin m, 0 < p j := ((I.isMPB_iff).1 hXmpb).1
  have hp_nn : ∀ j : Fin m, 0 ≤ p j := fun j ↦ (hp_pos j).le
  have hXne : ∀ i : Fin n, (X.bundle i).Nonempty :=
    nonempty_bundle_of_isPEF1 hp_pos hXcomp hXpef1 hnm
  let ρ : ℝ := (Finset.univ.image fun i : Fin n ↦ priceSum p (X.bundle i)).min'
    (Finset.univ_nonempty.image _)
  have hρ_le : ∀ i : Fin n, ρ ≤ priceSum p (X.bundle i) := fun i ↦
    Finset.min'_le _ _
      (Finset.mem_image_of_mem (fun x : Fin n ↦ priceSum p (X.bundle x)) (Finset.mem_univ i))
  have hpef1_le_ρ : ∀ i : Fin n, priceExclMax p (X.bundle i) ≤ ρ := by
    intro i
    obtain ⟨h0, _, hh0⟩ := Finset.mem_image.1
      ((Finset.univ.image fun x : Fin n ↦ priceSum p (X.bundle x)).min'_mem
        (Finset.univ_nonempty.image _))
    dsimp only [ρ]
    rw [← hh0]
    exact (isPEF1_iff_priceExclMax hp_nn).1 hXpef1 i h0
  let topChore : Fin n → Fin m := fun i ↦ (exists_eq_priceExclMax p (hXne i)).choose
  have htop_mem : ∀ i : Fin n, topChore i ∈ X.bundle i := fun i ↦
    (exists_eq_priceExclMax p (hXne i)).choose_spec.1
  have htop_excl : ∀ i : Fin n,
      priceSum p (X.bundle i \ {topChore i}) = priceExclMax p (X.bundle i) := fun i ↦
    (exists_eq_priceExclMax p (hXne i)).choose_spec.2
  have htop_pmax : ∀ (i : Fin n), ∀ j ∈ X.bundle i, p j ≤ p (topChore i) := by
    intro i j hj
    have hle := priceExclMax_le_sdiff_singleton p hj
    rw [← htop_excl i, priceSum_sdiff_singleton_eq p (htop_mem i),
      priceSum_sdiff_singleton_eq p hj] at hle
    linarith
  have htop_dmax : ∀ (i : Fin n), ∀ j ∈ X.bundle i,
      I.disutility i j ≤ I.disutility i (topChore i) := by
    intro i j hj
    rw [← I.mpbRatio_mul_price_eq_of_mem hXmpb hj,
      ← I.mpbRatio_mul_price_eq_of_mem hXmpb (htop_mem i)]
    exact mul_le_mul_of_nonneg_left (htop_pmax i j hj) (I.mpbRatio_pos hp_pos i).le
  let NH : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ ρ < p (topChore i)
  have hN0_p : ∀ i ∉ NH, priceSum p (X.bundle i) ≤ 2 * ρ := by
    intro i hiN0
    have hp_le : p (topChore i) ≤ ρ :=
      not_lt.1 fun hlt ↦ hiN0 (Finset.mem_filter.2 ⟨Finset.mem_univ i, hlt⟩)
    have hsplit := priceSum_sdiff_singleton_eq p (htop_mem i)
    rw [htop_excl i] at hsplit
    linarith [hpef1_le_ρ i]
  have hNH_S_p : ∀ i ∈ NH, priceSum p (X.bundle i \ {topChore i}) ≤ ρ := fun i _ ↦
    (htop_excl i).le.trans (hpef1_le_ρ i)
  have hNH_top_p : ∀ h ∈ NH, ρ < p (topChore h) := fun h hh ↦ (Finset.mem_filter.1 hh).2
  refine (I.isEFXFriendly_iff).2 ⟨NH, topChore, (I.isEFXFriendlyWith_iff).2 ?_⟩
  refine ⟨hXcomp, hXne, fun i ↦ ⟨htop_mem i, htop_dmax i⟩, ?_, ?_, ?_, ?_⟩
  · intro i hiN0 k _
    have hα := (I.mpbRatio_pos hp_pos i).le
    calc
      I.bundleDisutility i (X.bundle i)
          = I.mpbRatio p i * priceSum p (X.bundle i) :=
            I.bundleDisutility_eq_mpbRatio_mul_priceSum hXmpb Finset.Subset.rfl
      _ ≤ I.mpbRatio p i * (2 * ρ) := mul_le_mul_of_nonneg_left (hN0_p i hiN0) hα
      _ = 2 * (I.mpbRatio p i * ρ) := by ring
      _ ≤ 2 * (I.mpbRatio p i * priceSum p (X.bundle k)) := by
            nlinarith [hρ_le k]
      _ ≤ 2 * I.bundleDisutility i (X.bundle k) := by
            linarith [I.mpbRatio_mul_priceSum_le_bundleDisutility hp_pos i (X.bundle k)]
  · intro i hiN0 h hhNH
    have hα := (I.mpbRatio_pos hp_pos i).le
    calc
      I.bundleDisutility i (X.bundle i)
          = I.mpbRatio p i * priceSum p (X.bundle i) :=
            I.bundleDisutility_eq_mpbRatio_mul_priceSum hXmpb Finset.Subset.rfl
      _ ≤ I.mpbRatio p i * (2 * ρ) := mul_le_mul_of_nonneg_left (hN0_p i hiN0) hα
      _ = 2 * (I.mpbRatio p i * ρ) := by ring
      _ ≤ 2 * (I.mpbRatio p i * p (topChore h)) := by
            nlinarith [hNH_top_p h hhNH]
      _ ≤ 2 * I.disutility i (topChore h) := by
            linarith [I.mpbRatio_mul_price_le hp_pos i (topChore h)]
  · intro i hiNH k _
    have hα := (I.mpbRatio_pos hp_pos i).le
    calc
      I.bundleDisutility i (X.bundle i \ {topChore i})
          = I.mpbRatio p i * priceSum p (X.bundle i \ {topChore i}) :=
            I.bundleDisutility_eq_mpbRatio_mul_priceSum hXmpb Finset.sdiff_subset
      _ ≤ I.mpbRatio p i * ρ := mul_le_mul_of_nonneg_left (hNH_S_p i hiNH) hα
      _ ≤ I.mpbRatio p i * priceSum p (X.bundle k) :=
            mul_le_mul_of_nonneg_left (hρ_le k) hα
      _ ≤ (2 - 1) * I.bundleDisutility i (X.bundle k) := by
            rw [show (2 : ℝ) - 1 = 1 by norm_num, one_mul]
            exact I.mpbRatio_mul_priceSum_le_bundleDisutility hp_pos i (X.bundle k)
  · intro i hiNH h hhNH
    have hα := (I.mpbRatio_pos hp_pos i).le
    calc
      I.bundleDisutility i (X.bundle i \ {topChore i})
          = I.mpbRatio p i * priceSum p (X.bundle i \ {topChore i}) :=
            I.bundleDisutility_eq_mpbRatio_mul_priceSum hXmpb Finset.sdiff_subset
      _ ≤ I.mpbRatio p i * ρ := mul_le_mul_of_nonneg_left (hNH_S_p i hiNH) hα
      _ ≤ I.mpbRatio p i * p (topChore h) :=
            mul_le_mul_of_nonneg_left (hNH_top_p h hhNH).le hα
      _ ≤ (2 - 1) * I.disutility i (topChore h) := by
            rw [show (2 : ℝ) - 1 = 1 by norm_num, one_mul]
            exact I.mpbRatio_mul_price_le hp_pos i (topChore h)

/-- **Theorem 4 (`thm:2efx`, `main.tex:471-473`)**: For any chore division instance with positive
additive disutilities (`0 < n`), a complete `2`-EFX allocation always exists. -/
theorem exists_two_efx (hn : 0 < n) :
    ∃ X : BundleAllocation n m, X.IsComplete ∧ I.IsLambdaEFX 2 X := by
  by_cases hmn : m ≤ n
  · obtain ⟨X, hXcomp, hEFX⟩ := I.exists_efx_of_le hmn
    exact ⟨X, hXcomp, I.isLambdaEFX_mono (by norm_num : (1 : ℝ) ≤ 2) ((I.isEFX_iff).1 hEFX)⟩
  · have hnm : n ≤ m := by omega
    obtain ⟨X, p, hXcomp, hXmpb, hXpef1⟩ := I.exists_mpb_pef1 hn
    have hfr := I.mpb_pef1_is_two_efx_friendly hnm hXcomp hXmpb hXpef1
    exact I.exists_lambdaEFX_of_isEFXFriendly (by norm_num : (1 : ℝ) ≤ 2) hfr

/-! ### Section 4.4: Small Number of Chores (`thm:small`, `main.tex:597-608`) -/

/-- Remaining chores before turn `k` in a sequential round-robin procedure with turn order
`seq : Fin m → Fin n`. -/
private noncomputable def rrRem (seq : Fin m → Fin n) : ℕ → Finset (Fin m)
  | 0 => Finset.univ
  | k + 1 =>
    if hk : k < m then
      if hne : (rrRem seq k).Nonempty then
        (rrRem seq k).erase (I.bestChore (seq ⟨k, hk⟩) (rrRem seq k) hne)
      else ∅
    else ∅

private theorem rrRem_card (seq : Fin m → Fin n) :
    ∀ k ≤ m, (I.rrRem seq k).card = m - k := by
  intro k hk
  induction k with
  | zero => simp [rrRem]
  | succ k ih =>
    have hlt : k < m := by omega
    have hne : (I.rrRem seq k).Nonempty := Finset.card_pos.1 (by rw [ih (by omega)]; omega)
    have hmem : I.bestChore (seq ⟨k, hlt⟩) (I.rrRem seq k) hne ∈ I.rrRem seq k :=
      I.bestChore_mem (seq ⟨k, hlt⟩) (I.rrRem seq k) hne
    rw [rrRem, dite_eq_left hlt, dite_eq_left hne, Finset.card_erase_of_mem hmem, ih (by omega)]
    omega

private theorem rrRem_nonempty (seq : Fin m → Fin n) (t : Fin m) :
    (I.rrRem seq t.val).Nonempty :=
  Finset.card_pos.1 (by rw [I.rrRem_card seq t.val t.isLt.le]; have := t.isLt; omega)

/-- Chore picked on turn `t : Fin m` in the round-robin sequence `seq`. -/
private noncomputable def rrPick (seq : Fin m → Fin n) (t : Fin m) : Fin m :=
  I.bestChore (seq t) (I.rrRem seq t.val) (I.rrRem_nonempty seq t)

private theorem rrPick_mem_rrRem (seq : Fin m → Fin n) (t : Fin m) :
    I.rrPick seq t ∈ I.rrRem seq t.val :=
  I.bestChore_mem (seq t) (I.rrRem seq t.val) (I.rrRem_nonempty seq t)

private theorem rrRem_antitone (seq : Fin m → Fin n) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (hk2 : k₂ ≤ m) :
    I.rrRem seq k₂ ⊆ I.rrRem seq k₁ := by
  induction hk with
  | refl => exact Finset.Subset.rfl
  | @step k hle ih =>
    have hlt : k < m := by omega
    have hne : (I.rrRem seq k).Nonempty :=
      Finset.card_pos.1 (by rw [I.rrRem_card seq k (by omega)]; omega)
    refine Finset.Subset.trans ?_ (ih (by omega))
    rw [rrRem, dite_eq_left hlt, dite_eq_left hne]
    exact Finset.erase_subset _ _

private theorem rrPick_notMem_rrRem_of_lt (seq : Fin m → Fin n) {t : Fin m} {k : ℕ}
    (htk : t.val < k) (hkm : k ≤ m) :
    I.rrPick seq t ∉ I.rrRem seq k := by
  have hsub : I.rrRem seq k ⊆ I.rrRem seq (t.val + 1) := I.rrRem_antitone seq htk hkm
  intro hIn
  have h1 := hsub hIn
  have hne : (I.rrRem seq t.val).Nonempty := I.rrRem_nonempty seq t
  rw [rrRem, dite_eq_left t.isLt, dite_eq_left hne] at h1
  exact Finset.notMem_erase _ _ h1

private theorem rrPick_bijective (seq : Fin m → Fin n) : Function.Bijective (I.rrPick seq) := by
  refine Finite.injective_iff_bijective.1 fun t₁ t₂ hEq ↦ ?_
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact I.rrPick_notMem_rrRem_of_lt seq hlt t₂.isLt.le (hEq ▸ I.rrPick_mem_rrRem seq t₂)
  · exact I.rrPick_notMem_rrRem_of_lt seq hgt t₁.isLt.le (hEq.symm ▸ I.rrPick_mem_rrRem seq t₁)

private theorem rrPick_disutility_le (seq : Fin m → Fin n) {t₁ t₂ : Fin m} (hle : t₁.val ≤ t₂.val) :
    I.disutility (seq t₁) (I.rrPick seq t₁) ≤ I.disutility (seq t₁) (I.rrPick seq t₂) :=
  I.bestChore_le (seq t₁) (I.rrRem_nonempty seq t₁)
    (I.rrRem_antitone seq hle t₂.isLt.le (I.rrPick_mem_rrRem seq t₂))

/-- Permutation of `Fin n` placing a subset `S : Finset (Fin n)` into the prefix
`{0, ..., S.card - 1}`. -/
private theorem exists_equiv_prefix {k : ℕ} (S : Finset (Fin k)) :
    ∃ ord : Fin k ≃ Fin k, ∀ t : Fin k, ord t ∈ S ↔ t.val < S.card := by
  classical
  let e1 : Fin S.card ≃ {x : Fin k // x ∈ S} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let e2 : Fin Sᶜ.card ≃ {x : Fin k // x ∉ S} :=
    ((Fintype.equivFinOfCardEq (Fintype.card_coe Sᶜ)).symm).trans
      (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl)
  have hsum : S.card + Sᶜ.card = k := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  let ord : Fin k ≃ Fin k :=
    ((finCongr hsum.symm).trans finSumFinEquiv.symm).trans
      ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ S)))
  refine ⟨ord, fun t ↦ ?_⟩
  by_cases ht : t.val < S.card
  · have hEq : finSumFinEquiv.symm (finCongr hsum.symm t) = Sum.inl ⟨t.val, ht⟩ := by
      apply finSumFinEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact Fin.ext (by simp)
    have hval : ord t = (e1 ⟨t.val, ht⟩).1 := by
      simp only [ord, Equiv.trans_apply, hEq, Equiv.sumCongr_apply, Sum.map_inl,
        Equiv.sumCompl_apply_inl]
    simp [ht, hval, (e1 ⟨t.val, ht⟩).2]
  · have hge : S.card ≤ t.val := Nat.le_of_not_lt ht
    have hlt2 : t.val - S.card < Sᶜ.card := by have := t.isLt; omega
    have hEq : finSumFinEquiv.symm (finCongr hsum.symm t) = Sum.inr ⟨t.val - S.card, hlt2⟩ := by
      apply finSumFinEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact Fin.ext (by simp; omega)
    have hval : ord t = (e2 ⟨t.val - S.card, hlt2⟩).1 := by
      simp only [ord, Equiv.trans_apply, hEq, Equiv.sumCongr_apply, Sum.map_inr,
        Equiv.sumCompl_apply_inr]
    simp [ht, hval, (e2 ⟨t.val - S.card, hlt2⟩).2]

/-- Strengthened **Theorem 7 (`thm:small`, `main.tex:597-608`)** for `n < m ≤ 2n`: for any subset
`A : Finset (Fin n)` with `m - n ≤ n - A.card`, the two-phase round-robin construction followed
by Algorithm 1 produces a complete exact `EFX` allocation in which every agent receives at least
one chore and every agent in `A` receives a singleton bundle. (Used in the `|H| > n` branch of
Theorem 5, `main.tex:525`.) -/
theorem exists_efx_small_chores_keeping_singletons (hn : 0 < n) (hgt : n < m) (hle : m ≤ 2 * n)
    (A : Finset (Fin n)) (hA : m - n ≤ n - A.card) :
    ∃ Z : BundleAllocation n m,
      Z.IsComplete ∧ I.IsEFX Z ∧ (∀ k : Fin n, (Z.bundle k).Nonempty) ∧
        ∀ k ∈ A, (Z.bundle k).card = 1 := by
  classical
  obtain ⟨ord, hord⟩ := exists_equiv_prefix Aᶜ
  let r : ℕ := m - n
  have hr_pos : 1 ≤ r := by omega
  have hr_le : r ≤ n := by omega
  have hrm : r + n = m := by omega
  -- Two-phase round-robin sequence: turns `0..r-1` in reverse `ord (r-1)..ord 0`,
  -- turns `r..m-1` in forward `ord 0..ord (n-1)`
  let seq : Fin m → Fin n := fun t ↦
    if ht : t.val < r then ord ⟨r - 1 - t.val, by omega⟩
    else ord ⟨t.val - r, by have := t.isLt; omega⟩
  let ePick : Equiv (Fin m) (Fin m) := Equiv.ofBijective (I.rrPick seq) (I.rrPick_bijective seq)
  let assign : Fin m → Fin n := fun c ↦ seq (ePick.symm c)
  let Y : BundleAllocation n m := ofAssignment assign
  have hassign_pick : ∀ t : Fin m, assign (I.rrPick seq t) = seq t := fun t ↦ by
    dsimp only [assign]
    have h1 : ePick.symm (I.rrPick seq t) = t := ePick.symm_apply_apply t
    rw [h1]
  let lowCh : ∀ s : Fin n, s.val < r → Fin m := fun s hs ↦ I.rrPick seq ⟨r - 1 - s.val, by omega⟩
  let highCh : Fin n → Fin m := fun s ↦ I.rrPick seq ⟨r + s.val, by have := s.isLt; omega⟩
  have hseq_low : ∀ (s : Fin n) (hs : s.val < r),
      seq ⟨r - 1 - s.val, by omega⟩ = ord s := fun s hs ↦ by
    dsimp only [seq]
    rw [dite_eq_left (by omega : r - 1 - s.val < r)]
    congr 1; exact Fin.ext (by dsimp only; omega)
  have hseq_high : ∀ s : Fin n, seq ⟨r + s.val, by have := s.isLt; omega⟩ = ord s := fun s ↦ by
    dsimp only [seq]
    rw [dite_eq_right (by omega : ¬ (r + s.val < r))]
    congr 1; exact Fin.ext (by dsimp only; omega)
  have hY_bundle_lt : ∀ (s : Fin n) (hs : s.val < r),
      Y.bundle (ord s) = {lowCh s hs, highCh s} := by
    intro s hs
    ext c
    rw [mem_ofAssignment, Finset.mem_insert, Finset.mem_singleton]
    let t := ePick.symm c
    have hc : c = I.rrPick seq t := (ePick.apply_symm_apply c).symm
    rw [hc, hassign_pick t]
    constructor
    · intro hseqEq
      by_cases ht : t.val < r
      · dsimp only [seq] at hseqEq
        rw [dite_eq_left ht] at hseqEq
        have hv := congrArg Fin.val (ord.injective hseqEq)
        dsimp only at hv
        left; exact congrArg (I.rrPick seq) (Fin.ext (by dsimp only; omega))
      · dsimp only [seq] at hseqEq
        rw [dite_eq_right ht] at hseqEq
        have hv := congrArg Fin.val (ord.injective hseqEq)
        dsimp only at hv
        right; exact congrArg (I.rrPick seq) (Fin.ext (by dsimp only; omega))
    · rintro (hEq | hEq)
      · have htEq : t = ⟨r - 1 - s.val, by omega⟩ := (I.rrPick_bijective seq).1 hEq
        rw [htEq, hseq_low s hs]
      · have htEq : t = ⟨r + s.val, by have := s.isLt; omega⟩ := (I.rrPick_bijective seq).1 hEq
        rw [htEq, hseq_high s]
  have hY_bundle_ge : ∀ (s : Fin n), r ≤ s.val → Y.bundle (ord s) = {highCh s} := by
    intro s hs
    ext c
    rw [mem_ofAssignment, Finset.mem_singleton]
    let t := ePick.symm c
    have hc : c = I.rrPick seq t := (ePick.apply_symm_apply c).symm
    rw [hc, hassign_pick t]
    constructor
    · intro hseqEq
      by_cases ht : t.val < r
      · dsimp only [seq] at hseqEq
        rw [dite_eq_left ht] at hseqEq
        have hv := congrArg Fin.val (ord.injective hseqEq)
        dsimp only at hv; omega
      · dsimp only [seq] at hseqEq
        rw [dite_eq_right ht] at hseqEq
        have hv := congrArg Fin.val (ord.injective hseqEq)
        dsimp only at hv
        exact congrArg (I.rrPick seq) (Fin.ext (by dsimp only; omega))
    · intro hEq
      have htEq : t = ⟨r + s.val, by have := s.isLt; omega⟩ := (I.rrPick_bijective seq).1 hEq
      rw [htEq, hseq_high s]
  let topChore : Fin n → Fin m := fun a ↦ highCh (ord.symm a)
  have htop_ord : ∀ s : Fin n, topChore (ord s) = highCh s := fun s ↦ by
    dsimp only [topChore]; rw [ord.symm_apply_apply]
  have hlow_ne_high : ∀ (s : Fin n) (hs : s.val < r), lowCh s hs ≠ highCh s := fun s hs hEq ↦ by
    have hv := congrArg Fin.val ((I.rrPick_bijective seq).1 hEq)
    dsimp only at hv; omega
  have hS_lt : ∀ (s : Fin n) (hs : s.val < r),
      Y.bundle (ord s) \ {topChore (ord s)} = {lowCh s hs} := by
    intro s hs
    rw [hY_bundle_lt s hs, htop_ord s]
    ext c
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hne⟩
      · rfl
      · exact absurd rfl hne
    · rintro rfl; exact ⟨Or.inl rfl, hlow_ne_high s hs⟩
  have hS_ge : ∀ (s : Fin n), r ≤ s.val → Y.bundle (ord s) \ {topChore (ord s)} = ∅ := by
    intro s hs
    rw [hY_bundle_ge s hs, htop_ord s, Finset.sdiff_self]
  have hcard_univ : (Finset.univ : Finset (Fin n)).card = n := by
    rw [Finset.card_univ, Fintype.card_fin]
  let ordU : Fin (Finset.univ : Finset (Fin n)).card ≃ (Finset.univ : Finset (Fin n)) :=
    { toFun := fun t ↦ ⟨ord ⟨t.val, by have := t.isLt; omega⟩, Finset.mem_univ _⟩
      invFun := fun a ↦ ⟨(ord.symm a.1).val, by have := (ord.symm a.1).isLt; omega⟩
      left_inv := fun t ↦ Fin.ext (by
        have h := congrArg Fin.val (ord.symm_apply_apply ⟨t.val, by have := t.isLt; omega⟩)
        exact h)
      right_inv := fun a ↦ Subtype.ext (ord.apply_symm_apply a.1) }
  have hordU_val : ∀ t : Fin (Finset.univ : Finset (Fin n)).card,
      (ordU t).1 = ord ⟨t.val, by have := t.isLt; omega⟩ := fun _ ↦ rfl
  have hOrdWeak : I.IsOrderedWeaklyEFXFriendlyWith 1 Y Finset.univ topChore ordU := by
    rw [I.isOrderedWeaklyEFXFriendlyWith_iff]
    refine ⟨isComplete_ofAssignment assign, fun a ↦ ?_, fun a ↦ ?_, fun t ↦ ?_,
      fun i hi ↦ absurd (Finset.mem_univ i) hi, fun i hi ↦ absurd (Finset.mem_univ i) hi,
      fun i _ k hk ↦ absurd (Finset.mem_univ k) hk, fun i _ h _ ↦ ?_⟩
    · let s := ord.symm a
      have ha : ord s = a := ord.apply_symm_apply a
      rw [← ha]
      by_cases hs : s.val < r
      · rw [hY_bundle_lt s hs]; exact ⟨lowCh s hs, Finset.mem_insert_self _ _⟩
      · rw [hY_bundle_ge s (Nat.le_of_not_lt hs)]; exact ⟨highCh s, Finset.mem_singleton_self _⟩
    · let s := ord.symm a
      have ha : ord s = a := ord.apply_symm_apply a
      rw [← ha, htop_ord s]
      by_cases hs : s.val < r
      · rw [hY_bundle_lt s hs]
        refine ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), fun c hc ↦ ?_⟩
        rcases Finset.mem_insert.1 hc with rfl | hc'
        · have hle' := I.rrPick_disutility_le seq
            (t₁ := ⟨r - 1 - s.val, by omega⟩) (t₂ := ⟨r + s.val, by have := s.isLt; omega⟩)
            (by dsimp only; omega)
          rwa [hseq_low s hs] at hle'
        · rw [Finset.mem_singleton.1 hc']
      · rw [hY_bundle_ge s (Nat.le_of_not_lt hs)]
        refine ⟨Finset.mem_singleton_self _, fun c hc ↦ ?_⟩
        rw [Finset.mem_singleton.1 hc]
    · let s : Fin n := ⟨t.val, by have := t.isLt; omega⟩
      rw [hordU_val t]
      by_cases hs : s.val < r
      · right
        refine ⟨lowCh s hs, by rw [hS_lt s hs]; exact Finset.mem_singleton_self _, ?_, ?_, ?_⟩
        · intro u hut c hc
          let su : Fin n := ⟨u.val, by have := u.isLt; omega⟩
          have hsu_lt : su.val < r := by
            have : u.val ≤ t.val := hut
            dsimp only [s, su] at *; omega
          rw [hordU_val u, hS_lt su hsu_lt, Finset.mem_singleton] at hc
          rw [hc]
          have hle' := I.rrPick_disutility_le seq
            (t₁ := ⟨r - 1 - s.val, by omega⟩) (t₂ := ⟨r - 1 - su.val, by omega⟩)
            (by have : u.val ≤ t.val := hut; dsimp only [s, su] at *; omega)
          rwa [hseq_low s hs] at hle'
        · intro a ha; exact absurd (Finset.mem_univ a) ha
        · intro c hc
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hc
          let sa := ord.symm a
          have hle' := I.rrPick_disutility_le seq
            (t₁ := ⟨r - 1 - s.val, by omega⟩) (t₂ := ⟨r + sa.val, by have := sa.isLt; omega⟩)
            (by dsimp only; omega)
          rwa [hseq_low s hs] at hle'
      · left; exact hS_ge s (Nat.le_of_not_lt hs)
    · let s := ord.symm i
      have hi : ord s = i := ord.apply_symm_apply i
      rw [← hi, sub_self, zero_mul]
      by_cases hs : s.val < r
      · rw [hS_lt s hs, I.exclMinDisutility_singleton]
      · rw [hS_ge s (Nat.le_of_not_lt hs), I.exclMinDisutility_empty]
  have hres := I.ordered_weak_framework_theorem (le_refl 1) hOrdWeak
  let htop : ∀ i ∈ (Finset.univ : Finset (Fin n)), topChore i ∈ Y.bundle i :=
    fun i _ ↦ (((I.isOrderedWeaklyEFXFriendlyWith_iff).1 hOrdWeak).2.2.1 i).1
  refine ⟨I.algMain 1 Y Finset.univ topChore ordU htop, hres.1, (I.isEFX_iff).2 hres.2.1,
    hres.2.2.1, fun k hkA ↦ ?_⟩
  let s := ord.symm k
  have hk_eq : ord s = k := ord.apply_symm_apply k
  have hs_not_lt : ¬ s.val < Aᶜ.card := by
    intro hlt
    have hkAc : k ∈ Aᶜ := hk_eq ▸ (hord s).2 hlt
    exact (Finset.mem_compl.1 hkAc) hkA
  have hAc_card : Aᶜ.card = n - A.card := by
    have := Finset.card_add_card_compl A
    rw [Fintype.card_fin] at this; omega
  have hs_ge_r : r ≤ s.val := by omega
  let t : Fin (Finset.univ : Finset (Fin n)).card :=
    ⟨s.val, by rw [Finset.card_univ, Fintype.card_fin]; exact s.isLt⟩
  have ht_eq : (ordU t).1 = k := by
    rw [hordU_val t]; exact hk_eq
  rw [← ht_eq]
  exact hres.2.2.2 t (by rw [hordU_val t]; exact hS_ge s hs_ge_r)

/-- **Theorem 7 (`thm:small`, `main.tex:597-608`)**: For any chore division instance with positive
additive disutilities where `m ≤ 2n` (`0 < n`), a complete exact `EFX` allocation always exists. -/
theorem exists_efx_small_chores (hn : 0 < n) (hle : m ≤ 2 * n) :
    ∃ X : BundleAllocation n m, X.IsComplete ∧ I.IsEFX X := by
  by_cases hmn : m ≤ n
  · exact I.exists_efx_of_le hmn
  · obtain ⟨Z, hcomp, hEFX, _, _⟩ :=
      I.exists_efx_small_chores_keeping_singletons hn (by omega) hle ∅ (by simp; omega)
    exact ⟨Z, hcomp, hEFX⟩

/-! ### Section 4.2: Computing `4`-EFX Allocations (`thm:4efx`, `main.tex:508-543`) -/

/-- Helper: when `|S| ≥ 2`, `d_i(S) ≤ 2 · \hat{d}_i(S)`. -/
private theorem bundleDisutility_le_two_mul_exclMinDisutility (i : Fin n) {S : Finset (Fin m)}
    (hcard : 2 ≤ S.card) :
    I.bundleDisutility i S ≤ 2 * I.exclMinDisutility i S := by
  obtain ⟨j0, hj0, hj0Eq⟩ :=
    I.exists_eq_exclMinDisutility (i := i) (Finset.card_pos.1 (by omega : 0 < S.card))
  have hdiff_ne : (S \ {j0}).Nonempty := Finset.card_pos.1 (by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hj0), Finset.card_singleton]
    omega)
  obtain ⟨j1, hj1⟩ := hdiff_ne
  have hj1S : j1 ∈ S := (Finset.mem_sdiff.1 hj1).1
  have hj0_le_j1 : I.disutility i j0 ≤ I.disutility i j1 := by
    have h1 := I.bundleDisutility_sdiff_singleton_le_exclMinDisutility (i := i) hj1S
    rw [← hj0Eq, I.bundleDisutility_sdiff_singleton_eq (i := i) hj1S,
      I.bundleDisutility_sdiff_singleton_eq (i := i) hj0] at h1
    linarith
  have hj1_le_diff : I.disutility i j1 ≤ I.bundleDisutility i (S \ {j0}) := by
    rw [← I.bundleDisutility_singleton]
    exact I.bundleDisutility_mono i (Finset.singleton_subset_iff.2 hj1)
  have hsplit := I.bundleDisutility_sdiff_singleton_eq (i := i) hj0
  rw [hj0Eq] at hsplit
  linarith

/-- **Theorem 5 (algorithmic reduction from an ER equilibrium, `thm:4efx`, `main.tex:508-543`)**:
Given an earning-restricted competitive equilibrium `(x0, p)` with `e_i = 1` and `c_j = 1 / 2`
(`0 < n`), rounding `(x0, p)` and re-allocating high-priced chores produces a `4`-EFX-friendly
allocation and hence a complete `4`-EFX allocation. -/
theorem four_efx_from_er_equilibrium (hn : 0 < n)
    {x0 : Fin n → Fin m → ℝ} {p : Fin m → ℝ}
    (hER : I.IsEREquilibrium (fun _ ↦ 1) (fun _ ↦ 1 / 2) x0 p) :
    ∃ Y : BundleAllocation n m, Y.IsComplete ∧ I.IsLambdaEFX 4 Y := by
  classical
  have hround := I.round_er_equilibrium hn hER
  let H : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ (1 / 2 : ℝ) < p j
  obtain ⟨hH_card, X, hXcomp, hXmpb, hP1, hP2, hP3, hP4, hP5⟩ := hround
  have hp_pos : ∀ j : Fin m, 0 < p j := ((I.isMPB_iff).1 hXmpb).1
  have hp_nn : ∀ j : Fin m, 0 ≤ p j := fun j ↦ (hp_pos j).le
  have hlow_le : ∀ i : Fin n, priceSum p (X.bundle i \ H) ≤ 3 / 2 := by
    intro i
    have hle2 := hP1 i
    interval_cases h : (X.bundle i ∩ H).card
    · exact hP4 i h
    · linarith [hP3 i h]
    · linarith [hP2 i h]
  have hH_gt_half : ∀ j ∈ H, (1 / 2 : ℝ) < p j := fun j hj ↦ (Finset.mem_filter.1 hj).2
  have hL_le_half : ∀ j ∉ H, p j ≤ 1 / 2 := fun j hj ↦
    not_lt.1 fun hlt ↦ hj (Finset.mem_filter.2 ⟨Finset.mem_univ j, hlt⟩)
  have hlow_lt_high : ∀ (i : Fin n), ∀ c ∈ X.bundle i \ H, ∀ j ∈ H,
      I.disutility i c < I.disutility i j := by
    intro i c hc j hj
    have hcX : c ∈ X.bundle i := (Finset.mem_sdiff.1 hc).1
    have hcNotH : c ∉ H := (Finset.mem_sdiff.1 hc).2
    have hα_pos : 0 < I.mpbRatio p i := I.mpbRatio_pos hp_pos i
    calc
      I.disutility i c = I.mpbRatio p i * p c := (I.mpbRatio_mul_price_eq_of_mem hXmpb hcX).symm
      _ ≤ I.mpbRatio p i * (1 / 2) := mul_le_mul_of_nonneg_left (hL_le_half c hcNotH) hα_pos.le
      _ < I.mpbRatio p i * p j := mul_lt_mul_of_pos_left (hH_gt_half j hj) hα_pos
      _ ≤ I.disutility i j := I.mpbRatio_mul_price_le hp_pos i j
  -- Helper to assemble `Y_i = (X_i \ H) ∪ Z_i` from any complete partition `Z` of `H`
  let mkY : (Z : Fin n → Finset (Fin m)) →
      (∀ i, Z i ⊆ H) → (Pairwise fun a b ↦ Disjoint (Z a) (Z b)) → BundleAllocation n m :=
    fun Z hZH hZdisj ↦
    { bundle := fun i ↦ (X.bundle i \ H) ∪ Z i
      pairwiseDisjoint := fun a b hab ↦ by
        dsimp only
        rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
        exact ⟨⟨(X.pairwiseDisjoint hab).mono Finset.sdiff_subset Finset.sdiff_subset,
          Finset.disjoint_left.2 fun _ hx hy ↦ (Finset.mem_sdiff.1 hx).2 (hZH b hy)⟩,
          ⟨Finset.disjoint_right.2 fun _ hx hy ↦ (Finset.mem_sdiff.1 hx).2 (hZH a hy),
            hZdisj hab⟩⟩ }
  have hmkY_comp : ∀ (Z : Fin n → Finset (Fin m)) (hZH : ∀ i, Z i ⊆ H)
      (hZdisj : Pairwise fun a b ↦ Disjoint (Z a) (Z b))
      (hZcov : ∀ j ∈ H, ∃ i : Fin n, j ∈ Z i),
      (mkY Z hZH hZdisj).IsComplete := by
    intro Z hZH hZdisj hZcov j
    by_cases hjH : j ∈ H
    · obtain ⟨i, hi⟩ := hZcov j hjH
      exact ⟨i, Finset.mem_union_right _ hi⟩
    · obtain ⟨i, hi⟩ := hXcomp j
      exact ⟨i, Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hi, hjH⟩)⟩
  let eH : Fin H.card ≃ {j : Fin m // j ∈ H} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe H)).symm
  let embH : Fin H.card ↪ Fin m := ⟨fun c ↦ (eH c).1, Subtype.val_injective.comp eH.injective⟩
  have hembH_mem : ∀ c : Fin H.card, embH c ∈ H := fun c ↦ (eH c).2
  by_cases hHn : H.card ≤ n
  · -- Case 1: `|H| ≤ n` (`N_H^2 = ∅`)
    let B : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦
      priceSum p (X.bundle k \ H) < 1 / 2
    have hB_le_H : B.card ≤ H.card := by
      have hdisj : (B : Set (Fin n)).PairwiseDisjoint (fun k ↦ X.bundle k ∩ H) :=
        fun a _ b _ hab ↦ (X.pairwiseDisjoint hab).mono Finset.inter_subset_left
          Finset.inter_subset_left
      calc
        B.card = ∑ _k ∈ B, 1 := by simp
        _ ≤ ∑ k ∈ B, (X.bundle k ∩ H).card := Finset.sum_le_sum fun k hk ↦ by
            refine Finset.card_pos.2 ?_
            by_contra hEmp
            rw [Finset.not_nonempty_iff_eq_empty] at hEmp
            have hEq : X.bundle k \ H = X.bundle k :=
              Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_iff_inter_eq_empty.2 hEmp)
            have hlt := (Finset.mem_filter.1 hk).2
            rw [hEq] at hlt
            linarith [hP5 k]
        _ = (B.biUnion fun k ↦ X.bundle k ∩ H).card := (Finset.card_biUnion hdisj).symm
        _ ≤ H.card := Finset.card_le_card (Finset.biUnion_subset.2 fun _ _ ↦
            Finset.inter_subset_right)
    obtain ⟨ord, hord⟩ := exists_equiv_prefix B
    let Z : Fin n → Finset (Fin m) := fun i ↦
      if hi : (ord.symm i).val < H.card then {embH ⟨(ord.symm i).val, hi⟩} else ∅
    have hZH : ∀ i : Fin n, Z i ⊆ H := fun i ↦ by
      dsimp only [Z]; split_ifs with hi
      · exact Finset.singleton_subset_iff.2 (hembH_mem _)
      · exact Finset.empty_subset H
    have hZdisj : Pairwise fun a b ↦ Disjoint (Z a) (Z b) := by
      intro a b hab
      dsimp only [Z]
      split_ifs with ha hb
      · rw [Finset.disjoint_singleton]
        intro hEq
        have hv := congrArg Fin.val (embH.injective hEq)
        dsimp only at hv
        exact hab (ord.symm.injective (Fin.ext hv))
      · exact Finset.disjoint_empty_right _
      · exact Finset.disjoint_empty_left _
      · exact Finset.disjoint_empty_left _
    have hZcov : ∀ j ∈ H, ∃ i : Fin n, j ∈ Z i := by
      intro j hj
      let c : Fin H.card := eH.symm ⟨j, hj⟩
      let i : Fin n := ord ⟨c.val, lt_of_lt_of_le c.isLt hHn⟩
      refine ⟨i, ?_⟩
      have hsym : ord.symm i = ⟨c.val, lt_of_lt_of_le c.isLt hHn⟩ := ord.symm_apply_apply _
      dsimp only [Z]
      rw [dite_eq_left (by rw [hsym]; exact c.isLt)]
      refine Finset.mem_singleton.2 ?_
      have hcEq : (⟨(ord.symm i).val, by rw [hsym]; exact c.isLt⟩ : Fin H.card) = c :=
        Fin.ext (by simp [hsym])
      rw [hcEq]
      exact (congrArg Subtype.val (eH.apply_symm_apply ⟨j, hj⟩)).symm
    let Y : BundleAllocation n m := mkY Z hZH hZdisj
    let NH : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (ord.symm i).val < H.card
    have hN0_Z : ∀ i ∉ NH, Z i = ∅ := fun i hi ↦ by
      have hnot : ¬ (ord.symm i).val < H.card := fun hlt ↦
        hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, hlt⟩)
      dsimp only [Z]; exact dite_eq_right hnot
    have hN0_Y : ∀ i ∉ NH, Y.bundle i = X.bundle i \ H := fun i hi ↦ by
      change (X.bundle i \ H) ∪ Z i = X.bundle i \ H
      rw [hN0_Z i hi, Finset.union_empty]
    have hN0_ge_half : ∀ i ∉ NH, (1 / 2 : ℝ) ≤ priceSum p (X.bundle i \ H) := by
      intro i hi
      have hge : H.card ≤ (ord.symm i).val :=
        Nat.le_of_not_lt fun hlt ↦ hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, hlt⟩)
      have hiNotB : i ∉ B := by
        have h1 := hord (ord.symm i)
        rw [ord.apply_symm_apply] at h1
        intro hiB; have := h1.1 hiB; omega
      exact not_lt.1 fun hlt ↦ hiNotB (Finset.mem_filter.2 ⟨Finset.mem_univ i, hlt⟩)
    have hYne : ∀ i : Fin n, (Y.bundle i).Nonempty := by
      intro i
      by_cases hi : i ∈ NH
      · have hlt : (ord.symm i).val < H.card := (Finset.mem_filter.1 hi).2
        refine ⟨embH ⟨(ord.symm i).val, hlt⟩, Finset.mem_union_right _ ?_⟩
        dsimp only [Z]; rw [dite_eq_left hlt]; exact Finset.mem_singleton_self _
      · rw [hN0_Y i hi]
        by_contra hEmp
        rw [Finset.not_nonempty_iff_eq_empty] at hEmp
        have h1 := hN0_ge_half i hi
        rw [hEmp, priceSum_empty] at h1; linarith
    let topChore : Fin n → Fin m := fun i ↦
      if hi : (ord.symm i).val < H.card then embH ⟨(ord.symm i).val, hi⟩
      else (Finset.exists_max_image (Y.bundle i) (I.disutility i) (hYne i)).choose
    have htop_NH : ∀ i ∈ NH, topChore i ∈ H ∧ Z i = {topChore i} := fun i hi ↦ by
      have hlt : (ord.symm i).val < H.card := (Finset.mem_filter.1 hi).2
      dsimp only [topChore, Z]
      rw [dite_eq_left hlt, dite_eq_left hlt]
      exact ⟨hembH_mem _, rfl⟩
    have hNH_S : ∀ i ∈ NH, Y.bundle i \ {topChore i} = X.bundle i \ H := fun i hi ↦ by
      obtain ⟨htopH, hZeq⟩ := htop_NH i hi
      change ((X.bundle i \ H) ∪ Z i) \ {topChore i} = X.bundle i \ H
      rw [hZeq, Finset.union_sdiff_cancel_right]
      exact Finset.disjoint_singleton_right.2 fun hIn ↦ (Finset.mem_sdiff.1 hIn).2 htopH
    have hYfr : I.IsEFXFriendlyWith 4 Y NH topChore := by
      rw [I.isEFXFriendlyWith_iff]
      refine ⟨hmkY_comp Z hZH hZdisj hZcov, hYne, fun i ↦ ?_, ?_, ?_, ?_, ?_⟩
      · by_cases hi : i ∈ NH
        · obtain ⟨htopH, hZeq⟩ := htop_NH i hi
          refine ⟨Finset.mem_union_right _ (hZeq ▸ Finset.mem_singleton_self _), fun c hc ↦ ?_⟩
          rcases Finset.mem_union.1 hc with hcL | hcZ
          · exact (hlow_lt_high i c hcL (topChore i) htopH).le
          · rw [hZeq, Finset.mem_singleton] at hcZ; rw [hcZ]
        · have hnot : ¬ (ord.symm i).val < H.card := fun hlt ↦
            hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, hlt⟩)
          dsimp only [topChore]; rw [dite_eq_right hnot]
          exact (Finset.exists_max_image (Y.bundle i) (I.disutility i) (hYne i)).choose_spec
      · intro i hiN0 k hkN0
        have hα := (I.mpbRatio_pos hp_pos i).le
        rw [hN0_Y i hiN0, hN0_Y k hkN0,
          I.bundleDisutility_eq_mpbRatio_mul_priceSum hXmpb Finset.sdiff_subset]
        have h1 := hlow_le i
        have h2 := hN0_ge_half k hkN0
        have h3 := I.mpbRatio_mul_priceSum_le_bundleDisutility hp_pos i (X.bundle k \ H)
        nlinarith
      · intro i hiN0 h hhNH
        have hα := (I.mpbRatio_pos hp_pos i).le
        rw [hN0_Y i hiN0, I.bundleDisutility_eq_mpbRatio_mul_priceSum hXmpb Finset.sdiff_subset]
        have h1 := hlow_le i
        have h2 := hH_gt_half (topChore h) (htop_NH h hhNH).1
        have h3 := I.mpbRatio_mul_price_le hp_pos i (topChore h)
        nlinarith
      · intro i hiNH k hkN0
        have hα := (I.mpbRatio_pos hp_pos i).le
        rw [hNH_S i hiNH, hN0_Y k hkN0,
          I.bundleDisutility_eq_mpbRatio_mul_priceSum hXmpb Finset.sdiff_subset]
        have h1 := hlow_le i
        have h2 := hN0_ge_half k hkN0
        have h3 := I.mpbRatio_mul_priceSum_le_bundleDisutility hp_pos i (X.bundle k \ H)
        nlinarith
      · intro i hiNH h hhNH
        have hα := (I.mpbRatio_pos hp_pos i).le
        rw [hNH_S i hiNH, I.bundleDisutility_eq_mpbRatio_mul_priceSum hXmpb Finset.sdiff_subset]
        have h1 := hlow_le i
        have h2 := hH_gt_half (topChore h) (htop_NH h hhNH).1
        have h3 := I.mpbRatio_mul_price_le hp_pos i (topChore h)
        nlinarith
    exact I.exists_lambdaEFX_of_isEFXFriendly (by norm_num : (1 : ℝ) ≤ 4)
      ((I.isEFXFriendly_iff).2 ⟨NH, topChore, hYfr⟩)
  · -- Case 2: `n < |H| ≤ 2n` (`N_L = ∅`)
    have hH_gt_n : n < H.card := by omega
    let A : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦
      (1 : ℝ) < priceSum p (X.bundle k \ H)
    have hA_zero : ∀ k ∈ A, (X.bundle k ∩ H).card = 0 := by
      intro k hk
      have hgt1 : (1 : ℝ) < priceSum p (X.bundle k \ H) := (Finset.mem_filter.1 hk).2
      have hle2 := hP1 k
      interval_cases h : (X.bundle k ∩ H).card
      · rfl
      · linarith [hP3 k h]
      · linarith [hP2 k h]
    have hA_bound : H.card - n ≤ n - A.card := by
      have hdisj : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
          (fun k ↦ X.bundle k ∩ H) :=
        fun a _ b _ hab ↦ (X.pairwiseDisjoint hab).mono Finset.inter_subset_left
          Finset.inter_subset_left
      have hbi : Finset.univ.biUnion (fun k : Fin n ↦ X.bundle k ∩ H) = H := by
        ext j
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
        exact ⟨fun ⟨_, _, hjH⟩ ↦ hjH, fun hjH ↦ let ⟨k, hk⟩ := hXcomp j; ⟨k, hk, hjH⟩⟩
      have hH_le : H.card ≤ 2 * Aᶜ.card := by
        calc
          H.card = (Finset.univ.biUnion fun k : Fin n ↦ X.bundle k ∩ H).card := by rw [hbi]
          _ = ∑ k : Fin n, (X.bundle k ∩ H).card := Finset.card_biUnion hdisj
          _ = ∑ k ∈ Aᶜ, (X.bundle k ∩ H).card := by
                rw [← Finset.sum_subset (Finset.subset_univ Aᶜ)]
                intro k _ hk
                have hkA : k ∈ A := by
                  by_contra hnot; exact hk (Finset.mem_compl.2 hnot)
                exact hA_zero k hkA
          _ ≤ ∑ _k ∈ Aᶜ, 2 := Finset.sum_le_sum fun k _ ↦ hP1 k
          _ = 2 * Aᶜ.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hAc : A.card + Aᶜ.card = n := by
        rw [Finset.card_add_card_compl, Fintype.card_fin]
      omega
    let IH : ChoreInstance n H.card :=
      { disutility := fun i c ↦ I.disutility i (embH c)
        disutility_pos := fun i c ↦ I.disutility_pos i (embH c) }
    obtain ⟨Z0, hZ0comp, hZ0efx, hZ0ne, hZ0A⟩ :=
      IH.exists_efx_small_chores_keeping_singletons hn hH_gt_n hH_card A hA_bound
    let Z : Fin n → Finset (Fin m) := fun i ↦ (Z0.bundle i).map embH
    have hZH : ∀ i : Fin n, Z i ⊆ H := fun i j hj ↦ by
      obtain ⟨c, _, rfl⟩ := Finset.mem_map.1 hj
      exact hembH_mem c
    have hZdisj : Pairwise fun a b ↦ Disjoint (Z a) (Z b) := fun a b hab ↦
      (Finset.disjoint_map embH).2 (Z0.pairwiseDisjoint hab)
    have hZcov : ∀ j ∈ H, ∃ i : Fin n, j ∈ Z i := by
      intro j hj
      let c : Fin H.card := eH.symm ⟨j, hj⟩
      obtain ⟨i, hi⟩ := hZ0comp c
      refine ⟨i, Finset.mem_map.2 ⟨c, hi, ?_⟩⟩
      exact congrArg Subtype.val (eH.apply_symm_apply ⟨j, hj⟩)
    have hZne : ∀ i : Fin n, (Z i).Nonempty := fun i ↦ (hZ0ne i).map
    have hZcard : ∀ i : Fin n, (Z i).card = (Z0.bundle i).card := fun i ↦ Finset.card_map embH
    have hZdis : ∀ (i k : Fin n),
        I.bundleDisutility i (Z k) = IH.bundleDisutility i (Z0.bundle k) := fun i k ↦ by
      rw [I.bundleDisutility_eq_sum, IH.bundleDisutility_eq_sum, Finset.sum_map]
    have hZ_efx : ∀ (i k : Fin n),
        I.exclMinDisutility i (Z i) ≤ I.bundleDisutility i (Z k) := by
      intro i k
      have hle_Z : I.exclMinDisutility i (Z i) ≤ IH.exclMinDisutility i (Z0.bundle i) := by
        obtain ⟨j, hj, hjEq⟩ := I.exists_eq_exclMinDisutility (i := i) (hZne i)
        obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 hj
        rw [← hjEq]
        have hmap' : Z i \ {embH c} = (Z0.bundle i \ {c}).map embH := by
          ext x; simp only [Z, Finset.mem_sdiff, Finset.mem_map, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨d, hd, rfl⟩, hne⟩
            exact ⟨d, ⟨hd, fun hEq ↦ hne (congrArg embH hEq)⟩, rfl⟩
          · rintro ⟨d, ⟨hd, hne⟩, rfl⟩
            exact ⟨⟨d, hd, rfl⟩, fun hEq ↦ hne (embH.injective hEq)⟩
        rw [hmap', I.bundleDisutility_eq_sum, Finset.sum_map, ← IH.bundleDisutility_eq_sum]
        exact IH.bundleDisutility_sdiff_singleton_le_exclMinDisutility (i := i) hc
      have h1 : IH.exclMinDisutility i (Z0.bundle i) ≤ IH.bundleDisutility i (Z0.bundle k) :=
        by
          have h := ((IH.isLambdaEFXFor_iff_exclMin zero_le_one).1
            ((IH.isLambdaEFX_iff).1 ((IH.isEFX_iff).1 hZ0efx) i) k)
          rwa [one_mul] at h
      rw [hZdis i k]
      exact hle_Z.trans h1
    have hα_le_2Z : ∀ (i k : Fin n), I.mpbRatio p i ≤ 2 * I.bundleDisutility i (Z k) := by
      intro i k
      obtain ⟨j, hj⟩ := hZne k
      have h1 : I.mpbRatio p i * (1 / 2) ≤ I.disutility i j :=
        (mul_le_mul_of_nonneg_left (hH_gt_half j (hZH k hj)).le (I.mpbRatio_pos hp_pos i).le).trans
          (I.mpbRatio_mul_price_le hp_pos i j)
      have h2 : I.disutility i j ≤ I.bundleDisutility i (Z k) := by
        rw [← I.bundleDisutility_singleton]
        exact I.bundleDisutility_mono i (Finset.singleton_subset_iff.2 hj)
      linarith
    let Y : BundleAllocation n m := mkY Z hZH hZdisj
    let NH : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (Z i).card = 1
    have hYne : ∀ i : Fin n, (Y.bundle i).Nonempty := fun i ↦
      (hZne i).mono Finset.subset_union_right
    let topChore : Fin n → Fin m := fun i ↦
      if hi : (Z i).card = 1 then (Finset.card_eq_one.1 hi).choose
      else (Finset.exists_max_image (Y.bundle i) (I.disutility i) (hYne i)).choose
    have htop_NH : ∀ i ∈ NH, topChore i ∈ H ∧ Z i = {topChore i} := fun i hi ↦ by
      have hc1 : (Z i).card = 1 := (Finset.mem_filter.1 hi).2
      have hZeq : Z i = {topChore i} := by
        dsimp only [topChore]; rw [dite_eq_left hc1]
        exact (Finset.card_eq_one.1 hc1).choose_spec
      exact ⟨hZH i (hZeq ▸ Finset.mem_singleton_self _), hZeq⟩
    have hNH_S : ∀ i ∈ NH, Y.bundle i \ {topChore i} = X.bundle i \ H := fun i hi ↦ by
      obtain ⟨htopH, hZeq⟩ := htop_NH i hi
      change ((X.bundle i \ H) ∪ Z i) \ {topChore i} = X.bundle i \ H
      rw [hZeq, Finset.union_sdiff_cancel_right]
      exact Finset.disjoint_singleton_right.2 fun hIn ↦ (Finset.mem_sdiff.1 hIn).2 htopH
    have hN0_bound : ∀ (i : Fin n), i ∉ NH → ∀ k : Fin n,
        I.bundleDisutility i (Y.bundle i) ≤ 4 * I.bundleDisutility i (Z k) := by
      intro i hiN0 k
      have hcard_ne1 : (Z i).card ≠ 1 := fun h1 ↦
        hiN0 (Finset.mem_filter.2 ⟨Finset.mem_univ i, h1⟩)
      have hcard_ge2 : 2 ≤ (Z i).card := by
        have hpos : 0 < (Z i).card := Finset.card_pos.2 (hZne i)
        omega
      have hiNotA : i ∉ A := fun hiA ↦ hcard_ne1 ((hZcard i).trans (hZ0A i hiA))
      have hlow1 : priceSum p (X.bundle i \ H) ≤ 1 :=
        not_lt.1 fun hlt ↦ hiNotA (Finset.mem_filter.2 ⟨Finset.mem_univ i, hlt⟩)
      have hdisj : Disjoint (X.bundle i \ H) (Z i) :=
        Finset.disjoint_left.2 fun _ hx hy ↦ (Finset.mem_sdiff.1 hx).2 (hZH i hy)
      have hYsum : I.bundleDisutility i (Y.bundle i) =
          I.bundleDisutility i (X.bundle i \ H) + I.bundleDisutility i (Z i) :=
        I.bundleDisutility_union_of_disjoint i hdisj
      have h1 : I.bundleDisutility i (X.bundle i \ H) ≤ I.mpbRatio p i := by
        rw [I.bundleDisutility_eq_mpbRatio_mul_priceSum hXmpb Finset.sdiff_subset]
        exact mul_le_of_le_one_right (I.mpbRatio_pos hp_pos i).le hlow1
      have h2 := I.bundleDisutility_le_two_mul_exclMinDisutility i hcard_ge2
      have h3 := hZ_efx i k
      have h4 := hα_le_2Z i k
      linarith
    have hYfr : I.IsEFXFriendlyWith 4 Y NH topChore := by
      rw [I.isEFXFriendlyWith_iff]
      refine ⟨hmkY_comp Z hZH hZdisj hZcov, hYne, fun i ↦ ?_, ?_, ?_, ?_, ?_⟩
      · by_cases hi : i ∈ NH
        · obtain ⟨htopH, hZeq⟩ := htop_NH i hi
          refine ⟨Finset.mem_union_right _ (hZeq ▸ Finset.mem_singleton_self _), fun c hc ↦ ?_⟩
          rcases Finset.mem_union.1 hc with hcL | hcZ
          · exact (hlow_lt_high i c hcL (topChore i) htopH).le
          · rw [hZeq, Finset.mem_singleton] at hcZ; rw [hcZ]
        · have hnot : (Z i).card ≠ 1 := fun h1 ↦
            hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h1⟩)
          dsimp only [topChore]; rw [dite_eq_right hnot]
          exact (Finset.exists_max_image (Y.bundle i) (I.disutility i) (hYne i)).choose_spec
      · intro i hiN0 k _
        exact (hN0_bound i hiN0 k).trans (mul_le_mul_of_nonneg_left
          (I.bundleDisutility_mono i Finset.subset_union_right) (by norm_num))
      · intro i hiN0 h hhNH
        have h1 := hN0_bound i hiN0 h
        rwa [(htop_NH h hhNH).2, I.bundleDisutility_singleton] at h1
      · intro i hiNH k _
        have hα := (I.mpbRatio_pos hp_pos i).le
        rw [hNH_S i hiNH, I.bundleDisutility_eq_mpbRatio_mul_priceSum hXmpb Finset.sdiff_subset]
        have h1 := hlow_le i
        have h2 := hα_le_2Z i k
        have h3 := I.bundleDisutility_mono i (Finset.subset_union_right : Z k ⊆ Y.bundle k)
        nlinarith
      · intro i hiNH h hhNH
        have hα := (I.mpbRatio_pos hp_pos i).le
        rw [hNH_S i hiNH, I.bundleDisutility_eq_mpbRatio_mul_priceSum hXmpb Finset.sdiff_subset]
        have h1 := hlow_le i
        have h2 := hα_le_2Z i h
        rw [(htop_NH h hhNH).2, I.bundleDisutility_singleton] at h2
        nlinarith
    exact I.exists_lambdaEFX_of_isEFXFriendly (by norm_num : (1 : ℝ) ≤ 4)
      ((I.isEFXFriendly_iff).2 ⟨NH, topChore, hYfr⟩)

/-- **Theorem 5 (unconditional existence, `thm:4efx`, `main.tex:508-543`)**: For any chore division
instance with positive additive disutilities (`0 < n`), a complete `4`-EFX allocation always
exists. -/
theorem exists_four_efx (hn : 0 < n) :
    ∃ X : BundleAllocation n m, X.IsComplete ∧ I.IsLambdaEFX 4 X := by
  by_cases hle : m ≤ 2 * n
  · obtain ⟨X, hXcomp, hEFX⟩ := I.exists_efx_small_chores hn hle
    exact ⟨X, hXcomp, I.isLambdaEFX_mono (by norm_num : (1 : ℝ) ≤ 4) ((I.isEFX_iff).1 hEFX)⟩
  · have hsum : ∑ _i : Fin n, (1 : ℝ) ≤ ∑ _j : Fin m, (1 / 2 : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hgt : (2 * n : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 * n ≤ m)
      linarith
    obtain ⟨x0, p, hER⟩ := (I.exists_er_equilibrium_iff hn (e := fun _ ↦ 1) (c := fun _ ↦ 1 / 2)
      (fun _ ↦ zero_lt_one) (fun _ ↦ by norm_num)).2 hsum
    exact I.four_efx_from_er_equilibrium hn hER

end ChoreInstance

/-! ### Non-degenerate joint-hypothesis non-vacuity witnesses -/

/-- Concrete non-uniform `{1, 2}`-bivalued `3`-agent, `5`-chore instance witnessing joint
non-vacuity of `ChoreInstance`, `IsOneKBivalued`, `IsBivalued`, `IsEFXFriendly`,
`IsWeaklyEFXFriendly`, `IsEREquilibrium`, and all main existence theorems. -/
private noncomputable def witnessInstance : ChoreInstance 3 5 where
  disutility i j := if (i.val + j.val) % 2 = 0 then 1 else 2
  disutility_pos i j := by split_ifs <;> norm_num

private example : witnessInstance.IsOneKBivalued 2 ∧ witnessInstance.IsBivalued := by
  refine ⟨(witnessInstance.isOneKBivalued_iff).2 ⟨by norm_num, fun i j ↦ ?_⟩,
    (witnessInstance.isBivalued_iff).2 ⟨1, 2, zero_lt_one, by norm_num, fun i j ↦ ?_⟩⟩
  · dsimp only [witnessInstance]; split_ifs <;> simp
  · dsimp only [witnessInstance]; split_ifs <;> simp

private example : ∃ (X : BundleAllocation 3 5), X.IsComplete ∧
    witnessInstance.IsLambdaEFX 2 X ∧ witnessInstance.IsLambdaEFX 4 X := by
  obtain ⟨X, hcomp, h2⟩ := witnessInstance.exists_two_efx (by norm_num)
  exact ⟨X, hcomp, h2, witnessInstance.isLambdaEFX_mono (by norm_num) h2⟩

private example : ∃ (X : BundleAllocation 3 5), X.IsComplete ∧
    witnessInstance.IsEFX X :=
  witnessInstance.exists_efx_small_chores (by norm_num) (by norm_num)

private example : ∃ (x0 : Fin 3 → Fin 7 → ℝ) (p : Fin 7 → ℝ) (Y : BundleAllocation 3 7),
    let I7 : ChoreInstance 3 7 :=
      { disutility := fun i j ↦ if (i.val + j.val) % 3 = 0 then 1 else 3
        disutility_pos := fun i j ↦ by split_ifs <;> norm_num }
    I7.IsEREquilibrium (fun _ ↦ 1) (fun _ ↦ 1 / 2) x0 p ∧ Y.IsComplete ∧ I7.IsLambdaEFX 4 Y := by
  let I7 : ChoreInstance 3 7 :=
    { disutility := fun i j ↦ if (i.val + j.val) % 3 = 0 then 1 else 3
      disutility_pos := fun i j ↦ by split_ifs <;> norm_num }
  have hsum : ∑ _i : Fin 3, (1 : ℝ) ≤ ∑ _j : Fin 7, (1 / 2 : ℝ) := by norm_num
  obtain ⟨x0, p, hER⟩ := (I7.exists_er_equilibrium_iff (by norm_num) (e := fun _ ↦ 1)
    (c := fun _ ↦ 1 / 2) (fun _ ↦ zero_lt_one) (fun _ ↦ by norm_num)).2 hsum
  obtain ⟨Y, hcomp, h4⟩ := I7.four_efx_from_er_equilibrium (by norm_num) hER
  exact ⟨x0, p, Y, hER, hcomp, h4⟩

end Papers.arxiv_2507_19461
