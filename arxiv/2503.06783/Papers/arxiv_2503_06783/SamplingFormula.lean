module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Bercu, Stefano Favaro, "A new look
   on large deviations and concentration inequalities for the Ewens-Pitman model",
   arXiv:2503.06783, https://arxiv.org/abs/2503.06783. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_06783.Model

import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Ewens--Pitman Sampling Formula

Proves the joint distribution of the block-size counts $(K_{1,n}, \ldots, K_{n,n})$ under the
Chinese restaurant process trajectory measure $\mathbb{P}_{\alpha,\theta}$ for all
$\alpha \in (0, 1)$, $\theta > -\alpha$, and $n \ge 1$, both in the $\theta$-cancelled form valid
at $\theta = 0$ and in the classical Ewens--Pitman sampling formula (`\eqref{epsm}`) for
$\theta \ne 0$.

## Main declarations

- `Papers.arxiv_2503_06783.ep_sampling_formula_cancelled`: joint distribution of
  $(K_{1,n}, \ldots, K_{n,n})$ for all $\theta > -\alpha$ (including $\theta = 0$).
- `Papers.arxiv_2503_06783.ep_sampling_formula`: Ewens--Pitman sampling formula (`\eqref{epsm}`)
  for $\theta \ne 0$.

## Source correspondence

Corresponds to `main.tex` (arXiv:2503.06783):
- Section 1 (Equation `\eqref{epsm}`, line 269): `ep_sampling_formula_cancelled`,
  `ep_sampling_formula`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_06783

open Filter Finset MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal Nat Topology

private def blockCountsOf {n : ℕ} (Q : Finpartition (Finset.Icc 1 n)) (r : ℕ) : ℕ :=
  #{C ∈ Q.parts | C.card = r}

private lemma blockCountsOf_newBlock (n : ℕ) (P : PartitionN n) (r : ℕ) :
    blockCountsOf (newBlockPartition n P) r =
      if r = 1 then blockCountsOf P 1 + 1 else blockCountsOf P r := by
  simp only [blockCountsOf, newBlockPartition_parts, Finset.filter_insert]
  have hnot : ({n + 2} : Finset ℕ) ∉ P.parts :=
    fun h ↦ notMem_of_mem_parts h (Finset.mem_singleton_self _)
  by_cases hr1 : r = 1
  · subst hr1
    simp [hnot]
  · have hne : (1 : ℕ) ≠ r := Ne.symm hr1
    simp [hr1, hne]

private lemma blockCountsOf_joinBlock (n : ℕ) (P : PartitionN n) (C : Finset ℕ) (hC : C ∈ P.parts)
    (r : ℕ) :
    blockCountsOf (joinBlockPartition n P C hC) r =
      if r = C.card + 1 then blockCountsOf P (C.card + 1) + 1
      else if r = C.card then blockCountsOf P C.card - 1
      else blockCountsOf P r := by
  have hins_card : (insert (n + 2) C).card = C.card + 1 :=
    Finset.card_insert_of_notMem (notMem_of_mem_parts hC)
  have hnot : insert (n + 2) C ∉ P.parts.erase C := insert_notMem_erase n P C
  simp only [blockCountsOf, joinBlockPartition_parts, Finset.filter_insert, hins_card]
  by_cases hr1 : r = C.card + 1
  · subst hr1
    have hnot2 : insert (n + 2) C ∉ ({C_1 ∈ P.parts | C_1.card = C.card + 1}.erase C) :=
      fun h ↦ notMem_of_mem_parts (Finset.mem_filter.1 (Finset.mem_of_mem_erase h)).1
        (Finset.mem_insert_self _ _)
    have hnot3 : C ∉ ({C_1 ∈ P.parts | C_1.card = C.card + 1}) :=
      fun h ↦ by have := (Finset.mem_filter.1 h).2; omega
    simp only [↓reduceIte, Finset.filter_erase]
    rw [Finset.card_insert_of_notMem hnot2, Finset.erase_eq_of_notMem hnot3]
  · have hr1' : ¬ C.card + 1 = r := Ne.symm hr1
    simp only [hr1', ↓reduceIte, hr1]
    by_cases hr2 : r = C.card
    · subst hr2
      simp only [Finset.filter_erase]
      exact Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hC, rfl⟩)
    · have hr2' : ¬ C.card = r := Ne.symm hr2
      simp [hr2, hr2', Finset.filter_erase]

private lemma blockCountsOf_eq_zero_of_gt {n : ℕ} (Q : Finpartition (Finset.Icc 1 n)) {r : ℕ}
    (hr : n < r) : blockCountsOf Q r = 0 := by
  rw [blockCountsOf, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro C hC _
  have hle : C.card ≤ n := (Finset.card_le_card (Q.le hC)).trans_eq (by simp)
  omega

private def decrCountOne (k : ℕ → ℕ) (r : ℕ) : ℕ :=
  if r = 1 then k 1 - 1 else k r

private def shiftCount (k : ℕ → ℕ) (s r : ℕ) : ℕ :=
  if r = s + 1 then k (s + 1) - 1 else if r = s then k s + 1 else k r

private lemma sum_icc_succ_eq_add (n : ℕ) (f : ℕ → ℕ) :
    ∑ r ∈ Finset.Icc 1 (n + 1), f r = (∑ r ∈ Finset.Icc 1 n, f r) + f (n + 1) := by
  have h : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h, Finset.sum_insert (by simp), add_comm]

private lemma prod_icc_succ_eq_mul (n : ℕ) (f : ℕ → ℝ) :
    ∏ r ∈ Finset.Icc 1 (n + 1), f r = (∏ r ∈ Finset.Icc 1 n, f r) * f (n + 1) := by
  have h : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h, Finset.prod_insert (by simp), mul_comm]

private lemma sum_icc_succ_eq_one_add (n : ℕ) (f : ℕ → ℕ) :
    ∑ r ∈ Finset.Icc 1 (n + 1), f r = f 1 + ∑ s ∈ Finset.Icc 1 n, f (s + 1) := by
  have h1 : Finset.Icc 1 (n + 1) = insert 1 (Finset.Icc 2 (n + 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h1, Finset.sum_insert (by simp)]
  congr 1
  refine Finset.sum_bij (fun r _ ↦ r - 1)
    (fun r hr ↦ by
      rw [Finset.mem_Icc] at hr ⊢
      omega)
    (fun r₁ hr₁ r₂ hr₂ h ↦ by
      rw [Finset.mem_Icc] at hr₁ hr₂
      omega)
    (fun s hs ↦ by
      rw [Finset.mem_Icc] at hs
      refine ⟨s + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩)
    (fun r hr ↦ by
      rw [Finset.mem_Icc] at hr
      exact congrArg f (by omega))

private lemma blockCountsOf_newBlock_iff {n : ℕ} (P : PartitionN n) (k : ℕ → ℕ)
    (hk : ∑ r ∈ Finset.Icc 1 (n + 2), r * k r = n + 2) :
    (∀ r ∈ Finset.Icc 1 (n + 2), blockCountsOf (newBlockPartition n P) r = k r) ↔
      1 ≤ k 1 ∧ ∀ r ∈ Finset.Icc 1 (n + 1), blockCountsOf P r = decrCountOne k r := by
  constructor
  · intro hall
    have hk1 : 1 ≤ k 1 := by
      have h := hall 1 (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)
      rw [blockCountsOf_newBlock] at h
      simp only [↓reduceIte] at h
      omega
    refine ⟨hk1, fun r hr ↦ ?_⟩
    have h := hall r (Finset.Icc_subset_Icc_right (Nat.le_succ _) hr)
    rw [blockCountsOf_newBlock] at h
    dsimp only [decrCountOne]
    by_cases hr1 : r = 1
    · subst hr1; simp only [↓reduceIte] at h ⊢; omega
    · simp only [hr1, ↓reduceIte] at h ⊢; exact h
  · rintro ⟨hk1, hP⟩ r hr
    rw [blockCountsOf_newBlock]
    by_cases hrn : r = n + 2
    · subst hrn
      have hne : n + 2 ≠ 1 := by omega
      simp only [hne, ↓reduceIte]
      rw [blockCountsOf_eq_zero_of_gt P (by omega : n + 1 < n + 2)]
      have hsum := hk
      rw [sum_icc_succ_eq_one_add] at hsum
      have hle : (n + 2) * k (n + 2) ≤ ∑ s ∈ Finset.Icc 1 (n + 1), (s + 1) * k (s + 1) :=
        Finset.single_le_sum (f := fun s ↦ (s + 1) * k (s + 1)) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
      set S := ∑ s ∈ Finset.Icc 1 (n + 1), (s + 1) * k (s + 1)
      have hk1' : 1 ≤ 1 * k 1 := by omega
      have hkn2 : (n + 2) * k (n + 2) ≤ n + 1 := by omega
      nlinarith
    · have hr' : r ∈ Finset.Icc 1 (n + 1) := by simp only [Finset.mem_Icc] at hr ⊢; omega
      have h := hP r hr'
      dsimp only [decrCountOne] at h
      by_cases hr1 : r = 1
      · subst hr1; simp only [↓reduceIte] at h ⊢; omega
      · simp only [hr1, ↓reduceIte] at h ⊢; exact h

private lemma blockCountsOf_joinBlock_iff {n : ℕ} (P : PartitionN n) (C : Finset ℕ)
    (hC : C ∈ P.parts) (k : ℕ → ℕ) (hk : ∑ r ∈ Finset.Icc 1 (n + 2), r * k r = n + 2) :
    (∀ r ∈ Finset.Icc 1 (n + 2), blockCountsOf (joinBlockPartition n P C hC) r = k r) ↔
      1 ≤ k (C.card + 1) ∧ ∀ r ∈ Finset.Icc 1 (n + 1),
        blockCountsOf P r = shiftCount k C.card r := by
  have hC_icc : C.card ∈ Finset.Icc 1 (n + 1) := mem_icc_of_mem_parts hC
  have hC_pos : 1 ≤ C.card := (Finset.mem_Icc.1 hC_icc).1
  have hC_le : C.card ≤ n + 1 := (Finset.mem_Icc.1 hC_icc).2
  constructor
  · intro hall
    have hk_succ : 1 ≤ k (C.card + 1) := by
      have h := hall (C.card + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      rw [blockCountsOf_joinBlock] at h
      simp only [↓reduceIte] at h
      omega
    refine ⟨hk_succ, fun r hr ↦ ?_⟩
    have h := hall r (Finset.Icc_subset_Icc_right (Nat.le_succ _) hr)
    rw [blockCountsOf_joinBlock] at h
    have hmemC : 1 ≤ blockCountsOf P C.card :=
      Finset.card_pos.2 ⟨C, Finset.mem_filter.2 ⟨hC, rfl⟩⟩
    dsimp only [shiftCount]
    by_cases hr1 : r = C.card + 1
    · subst hr1
      simp only [↓reduceIte] at h ⊢
      omega
    · simp only [hr1, ↓reduceIte] at h ⊢
      by_cases hr2 : r = C.card
      · subst hr2; simp only [↓reduceIte] at h ⊢; omega
      · simp only [hr2, ↓reduceIte] at h ⊢; exact h
  · rintro ⟨hk_succ, hP⟩ r hr
    rw [blockCountsOf_joinBlock]
    by_cases hrn : r = n + 2
    · subst hrn
      by_cases hCn : C.card = n + 1
      · simp only [hCn, ↓reduceIte]
        rw [blockCountsOf_eq_zero_of_gt P (by omega : n + 1 < n + 2)]
        have hsum := hk
        rw [sum_icc_succ_eq_add (n + 1)] at hsum
        change (∑ j ∈ Finset.Icc 1 (n + 1), j * k j) + (n + 2) * k (n + 2) = n + 2 at hsum
        set S := ∑ j ∈ Finset.Icc 1 (n + 1), j * k j
        have hle : (n + 2) * k (n + 2) ≤ n + 2 := by omega
        have hk_le : k (n + 2) ≤ 1 := by nlinarith
        have hk_pos : 1 ≤ k (n + 2) := by
          have h_eq : C.card + 1 = n + 2 := by omega
          rwa [h_eq] at hk_succ
        omega
      · have hne1 : n + 2 ≠ C.card + 1 := by omega
        have hne2 : n + 2 ≠ C.card := by omega
        simp only [hne1, hne2, ↓reduceIte]
        rw [blockCountsOf_eq_zero_of_gt P (by omega : n + 1 < n + 2)]
        have hsum := hk
        rw [sum_icc_succ_eq_add (n + 1)] at hsum
        change (∑ j ∈ Finset.Icc 1 (n + 1), j * k j) + (n + 2) * k (n + 2) = n + 2 at hsum
        have hle : (C.card + 1) * k (C.card + 1) ≤ ∑ j ∈ Finset.Icc 1 (n + 1), j * k j :=
          Finset.single_le_sum (f := fun j ↦ j * k j) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
        have hpos : 2 ≤ (C.card + 1) * k (C.card + 1) := by nlinarith
        set S := ∑ j ∈ Finset.Icc 1 (n + 1), j * k j
        have hkn2 : (n + 2) * k (n + 2) ≤ n := by omega
        nlinarith
    · have hr' : r ∈ Finset.Icc 1 (n + 1) := by simp only [Finset.mem_Icc] at hr ⊢; omega
      have h := hP r hr'
      have hmemC : 1 ≤ blockCountsOf P C.card :=
        Finset.card_pos.2 ⟨C, Finset.mem_filter.2 ⟨hC, rfl⟩⟩
      dsimp only [shiftCount] at h
      by_cases hr1 : r = C.card + 1
      · subst hr1
        simp only [↓reduceIte] at h ⊢
        omega
      · simp only [hr1, ↓reduceIte] at h ⊢
        by_cases hr2 : r = C.card
        · subst hr2; simp only [↓reduceIte] at h ⊢; omega
        · simp only [hr2, ↓reduceIte] at h ⊢; exact h

private lemma k_top_eq_zero_of_one {m : ℕ} {k : ℕ → ℕ}
    (hk : ∑ r ∈ Finset.Icc 1 (m + 2), r * k r = m + 2) (hk1 : 1 ≤ k 1) :
    k (m + 2) = 0 := by
  have hsum := hk
  rw [sum_icc_succ_eq_one_add] at hsum
  have hle : (m + 2) * k (m + 2) ≤ ∑ s ∈ Finset.Icc 1 (m + 1), (s + 1) * k (s + 1) :=
    Finset.single_le_sum (f := fun s ↦ (s + 1) * k (s + 1)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
  set S := ∑ s ∈ Finset.Icc 1 (m + 1), (s + 1) * k (s + 1)
  have hkm : (m + 2) * k (m + 2) ≤ m + 1 := by omega
  nlinarith

private lemma shiftCount_top_eq_zero {m s : ℕ} {k : ℕ → ℕ}
    (hk : ∑ r ∈ Finset.Icc 1 (m + 2), r * k r = m + 2)
    (hs : s ∈ Finset.Icc 1 (m + 1)) (hks1 : 1 ≤ k (s + 1)) :
    shiftCount k s (m + 2) = 0 := by
  have hs1 : 1 ≤ s := (Finset.mem_Icc.1 hs).1
  have hsn : s ≤ m + 1 := (Finset.mem_Icc.1 hs).2
  by_cases hsn_eq : s = m + 1
  · subst hsn_eq
    have hsum := hk
    rw [sum_icc_succ_eq_add (m + 1)] at hsum
    change (∑ j ∈ Finset.Icc 1 (m + 1), j * k j) + (m + 2) * k (m + 2) = m + 2 at hsum
    set S := ∑ j ∈ Finset.Icc 1 (m + 1), j * k j
    have hle : (m + 2) * k (m + 2) ≤ m + 2 := by omega
    have hk_le : k (m + 2) ≤ 1 := by nlinarith
    have hk_pos : 1 ≤ k (m + 2) := hks1
    have hk_eq : k (m + 2) = 1 := by omega
    simp [shiftCount, hk_eq]
  · have hsum := hk
    rw [sum_icc_succ_eq_add (m + 1)] at hsum
    change (∑ j ∈ Finset.Icc 1 (m + 1), j * k j) + (m + 2) * k (m + 2) = m + 2 at hsum
    have hle : (s + 1) * k (s + 1) ≤ ∑ j ∈ Finset.Icc 1 (m + 1), j * k j :=
      Finset.single_le_sum (f := fun j ↦ j * k j) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    have hpos : 2 ≤ (s + 1) * k (s + 1) := by nlinarith
    set S := ∑ j ∈ Finset.Icc 1 (m + 1), j * k j
    have hkn : (m + 2) * k (m + 2) ≤ m := by omega
    have hkn_zero : k (m + 2) = 0 := by nlinarith
    have hne1 : m + 2 ≠ s + 1 := by omega
    have hne2 : m + 2 ≠ s := by omega
    simp [shiftCount, hne1, hne2, hkn_zero]

private lemma sum_mul_decrCountOne {m : ℕ} {k : ℕ → ℕ}
    (hk : ∑ r ∈ Finset.Icc 1 (m + 2), r * k r = m + 2) (hk1 : 1 ≤ k 1) :
    ∑ r ∈ Finset.Icc 1 (m + 1), r * decrCountOne k r = m + 1 := by
  have hkn2 := k_top_eq_zero_of_one hk hk1
  have hsum := hk
  rw [sum_icc_succ_eq_add, hkn2, mul_zero, add_zero] at hsum
  have h1 : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h1, Finset.sum_insert (by simp)] at hsum ⊢
  have hrest : ∑ r ∈ Finset.Icc 2 (m + 1), r * decrCountOne k r =
      ∑ r ∈ Finset.Icc 2 (m + 1), r * k r :=
    Finset.sum_congr rfl fun r hr ↦ by
      have hr1 : r ≠ 1 := by have := (Finset.mem_Icc.1 hr).1; omega
      simp [decrCountOne, hr1]
  rw [hrest]
  simp only [decrCountOne, ↓reduceIte]
  set S := ∑ r ∈ Finset.Icc 2 (m + 1), r * k r
  omega

private lemma sum_mul_shiftCount {m s : ℕ} {k : ℕ → ℕ}
    (hk : ∑ r ∈ Finset.Icc 1 (m + 2), r * k r = m + 2)
    (hs : s ∈ Finset.Icc 1 (m + 1)) (hks1 : 1 ≤ k (s + 1)) :
    ∑ r ∈ Finset.Icc 1 (m + 1), r * shiftCount k s r = m + 1 := by
  have htop := shiftCount_top_eq_zero hk hs hks1
  rw [← add_zero (∑ r ∈ Finset.Icc 1 (m + 1), r * shiftCount k s r), ← mul_zero (m + 2), ← htop,
    ← sum_icc_succ_eq_add]
  have hs_mem : s ∈ Finset.Icc 1 (m + 2) := Finset.Icc_subset_Icc_right (Nat.le_succ _) hs
  have hs1_mem : s + 1 ∈ Finset.Icc 1 (m + 2) :=
    Finset.mem_Icc.2 ⟨by have := (Finset.mem_Icc.1 hs).1; omega,
      by have := (Finset.mem_Icc.1 hs).2; omega⟩
  have hdecomp : ∀ f : ℕ → ℕ,
      ∑ r ∈ Finset.Icc 1 (m + 2), r * f r =
        s * f s + (s + 1) * f (s + 1) +
          ∑ r ∈ ((Finset.Icc 1 (m + 2)).erase s).erase (s + 1), r * f r := by
    intro f
    rw [← Finset.add_sum_erase _ (fun r ↦ r * f r) hs_mem,
      ← Finset.add_sum_erase _ (fun r ↦ r * f r) (Finset.mem_erase.2 ⟨by omega, hs1_mem⟩),
      add_assoc]
  have h_orig : s * k s + (s + 1) * k (s + 1) +
      ∑ r ∈ ((Finset.Icc 1 (m + 2)).erase s).erase (s + 1), r * k r = m + 2 :=
    (hdecomp k).symm.trans hk
  rw [hdecomp (shiftCount k s)]
  have hrest : ∑ r ∈ ((Finset.Icc 1 (m + 2)).erase s).erase (s + 1), r * shiftCount k s r =
      ∑ r ∈ ((Finset.Icc 1 (m + 2)).erase s).erase (s + 1), r * k r :=
    Finset.sum_congr rfl fun r hr ↦ by
      have hr1 : r ≠ s + 1 := (Finset.mem_erase.1 hr).1
      have hr2 : r ≠ s := (Finset.mem_erase.1 (Finset.mem_erase.1 hr).2).1
      simp [shiftCount, hr1, hr2]
  have hs_ne : s ≠ s + 1 := by omega
  rw [hrest]
  simp only [shiftCount, hs_ne, ↓reduceIte]
  have h_alg : s * (k s + 1) + (s + 1) * (k (s + 1) - 1) + 1 =
      s * k s + (s + 1) * k (s + 1) := by
    have h_eq : k (s + 1) = (k (s + 1) - 1) + 1 := by omega
    conv_rhs => rw [h_eq]
    ring
  set R := ∑ r ∈ ((Finset.Icc 1 (m + 2)).erase s).erase (s + 1), r * k r
  omega

private noncomputable def epMultinomialCoeff (n : ℕ) (k : ℕ → ℕ) : ℝ :=
  (n ! : ℝ) / ∏ r ∈ Finset.Icc 1 n, (r ! : ℝ) ^ k r * ((k r)! : ℝ)

private noncomputable def epPartitionProb (α θ : ℝ) (n : ℕ) (k : ℕ → ℕ) : ℝ :=
  α ^ (∑ r ∈ Finset.Icc 1 n, k r - 1) *
    (ascPochhammer ℝ (∑ r ∈ Finset.Icc 1 n, k r - 1)).eval (θ / α + 1) /
    (ascPochhammer ℝ (n - 1)).eval (θ + 1) *
    ∏ r ∈ Finset.Icc 1 n, ((ascPochhammer ℝ (r - 1)).eval (1 - α)) ^ k r

private lemma epMultinomialCoeff_mul_epPartitionProb (α θ : ℝ) (n : ℕ) (k : ℕ → ℕ) :
    epMultinomialCoeff n k * epPartitionProb α θ n k =
      (n ! : ℝ) *
        (α ^ (∑ r ∈ Finset.Icc 1 n, k r - 1) *
          (ascPochhammer ℝ (∑ r ∈ Finset.Icc 1 n, k r - 1)).eval (θ / α + 1)) /
        (ascPochhammer ℝ (n - 1)).eval (θ + 1) *
        ∏ r ∈ Finset.Icc 1 n,
          ((ascPochhammer ℝ (r - 1)).eval (1 - α) / (r ! : ℝ)) ^ k r / ((k r)! : ℝ) := by
  simp only [epMultinomialCoeff, epPartitionProb]
  have hprod : (∏ r ∈ Finset.Icc 1 n, ((ascPochhammer ℝ (r - 1)).eval (1 - α)) ^ k r) /
      (∏ r ∈ Finset.Icc 1 n, (r ! : ℝ) ^ k r * ((k r)! : ℝ)) =
      ∏ r ∈ Finset.Icc 1 n,
        ((ascPochhammer ℝ (r - 1)).eval (1 - α) / (r ! : ℝ)) ^ k r / ((k r)! : ℝ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [div_pow, div_div]
  rw [← hprod]
  ring

private lemma epMultinomialCoeff_decrCountOne {m : ℕ} {k : ℕ → ℕ}
    (hk : ∑ r ∈ Finset.Icc 1 (m + 2), r * k r = m + 2) (hk1 : 1 ≤ k 1) :
    epMultinomialCoeff (m + 1) (decrCountOne k) =
      ((1 * (k 1 : ℝ)) / (m + 2 : ℝ)) * epMultinomialCoeff (m + 2) k := by
  have hkn2 := k_top_eq_zero_of_one hk hk1
  let d : (ℕ → ℕ) → ℕ → ℝ := fun f r ↦ (r ! : ℝ) ^ f r * ((f r)! : ℝ)
  have hd_prod : ∏ r ∈ Finset.Icc 1 (m + 2), d k r =
      (k 1 : ℝ) * ∏ r ∈ Finset.Icc 1 (m + 1), d (decrCountOne k) r := by
    rw [prod_icc_succ_eq_mul]
    have hd_top : d k (m + 2) = 1 := by simp [d, hkn2]
    rw [hd_top, mul_one]
    have h1 : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
    have hrest : ∏ r ∈ Finset.Icc 2 (m + 1), d k r =
        ∏ r ∈ Finset.Icc 2 (m + 1), d (decrCountOne k) r :=
      Finset.prod_congr rfl fun r hr ↦ by
        have hr1 : r ≠ 1 := by have := (Finset.mem_Icc.1 hr).1; omega
        simp [d, decrCountOne, hr1]
    rw [hrest, ← mul_assoc]
    congr 1
    have hfac1 : (k 1)! = k 1 * (k 1 - 1)! := by
      have hk1_eq : k 1 = (k 1 - 1) + 1 := by omega
      conv_lhs => rw [hk1_eq, Nat.factorial_succ]
      rw [← hk1_eq]
    simp only [d, decrCountOne, ↓reduceIte, Nat.factorial_one, Nat.cast_one, one_pow, one_mul,
      hfac1, Nat.cast_mul]
  simp only [epMultinomialCoeff]
  change ((m + 1)! : ℝ) / ∏ r ∈ Finset.Icc 1 (m + 1), d (decrCountOne k) r =
    ((1 * (k 1 : ℝ)) / (m + 2 : ℝ)) * (((m + 2)! : ℝ) / ∏ r ∈ Finset.Icc 1 (m + 2), d k r)
  rw [hd_prod, Nat.factorial_succ (m + 1), Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hk1_ne : (k 1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : k 1 ≠ 0)
  have hm2_ne : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
  have hd_ne : ∏ r ∈ Finset.Icc 1 (m + 1), d (decrCountOne k) r ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun r _ ↦ by positivity
  field_simp [hk1_ne, hm2_ne, hd_ne]
  push_cast; ring

private lemma epMultinomialCoeff_shiftCount {m s : ℕ} {k : ℕ → ℕ}
    (hk : ∑ r ∈ Finset.Icc 1 (m + 2), r * k r = m + 2)
    (hs : s ∈ Finset.Icc 1 (m + 1)) (hks1 : 1 ≤ k (s + 1)) :
    (shiftCount k s s : ℝ) * epMultinomialCoeff (m + 1) (shiftCount k s) =
      (((s + 1 : ℝ) * (k (s + 1) : ℝ)) / (m + 2 : ℝ)) * epMultinomialCoeff (m + 2) k := by
  have htop := shiftCount_top_eq_zero hk hs hks1
  let d : (ℕ → ℕ) → ℕ → ℝ := fun f r ↦ (r ! : ℝ) ^ f r * ((f r)! : ℝ)
  have hs_mem : s ∈ Finset.Icc 1 (m + 2) := Finset.Icc_subset_Icc_right (Nat.le_succ _) hs
  have hs1_mem : s + 1 ∈ Finset.Icc 1 (m + 2) :=
    Finset.mem_Icc.2 ⟨by have := (Finset.mem_Icc.1 hs).1; omega,
      by have := (Finset.mem_Icc.1 hs).2; omega⟩
  have hd_prod : ((s + 1 : ℝ) * (k (s + 1) : ℝ)) *
      ∏ r ∈ Finset.Icc 1 (m + 1), d (shiftCount k s) r =
      (k s + 1 : ℝ) * ∏ r ∈ Finset.Icc 1 (m + 2), d k r := by
    have hd_top : d (shiftCount k s) (m + 2) = 1 := by simp [d, htop]
    have h_lhs_prod : (∏ r ∈ Finset.Icc 1 (m + 1), d (shiftCount k s) r) *
        d (shiftCount k s) (m + 2) = ∏ r ∈ Finset.Icc 1 (m + 2), d (shiftCount k s) r :=
      (prod_icc_succ_eq_mul (m + 1) (d (shiftCount k s))).symm
    have h_lhs_eq : ∏ r ∈ Finset.Icc 1 (m + 1), d (shiftCount k s) r =
        ∏ r ∈ Finset.Icc 1 (m + 2), d (shiftCount k s) r := by
      rw [← h_lhs_prod, hd_top, mul_one]
    rw [h_lhs_eq]
    have hs_ne : s ≠ s + 1 := by omega
    have hdecomp : ∀ f : ℕ → ℕ,
        ∏ r ∈ Finset.Icc 1 (m + 2), d f r =
          (d f s * d f (s + 1)) * ∏ r ∈ ((Finset.Icc 1 (m + 2)).erase s).erase (s + 1), d f r := by
      intro f
      have h1 := Finset.mul_prod_erase (Finset.Icc 1 (m + 2)) (d f) hs_mem
      have h2 := Finset.mul_prod_erase ((Finset.Icc 1 (m + 2)).erase s) (d f)
        (Finset.mem_erase.2 ⟨hs_ne.symm, hs1_mem⟩)
      rw [← h1, ← h2]
      ring
    rw [hdecomp (shiftCount k s), hdecomp k]
    have hrest : ∏ r ∈ ((Finset.Icc 1 (m + 2)).erase s).erase (s + 1), d (shiftCount k s) r =
        ∏ r ∈ ((Finset.Icc 1 (m + 2)).erase s).erase (s + 1), d k r :=
      Finset.prod_congr rfl fun r hr ↦ by
        have hr1 : r ≠ s + 1 := (Finset.mem_erase.1 hr).1
        have hr2 : r ≠ s := (Finset.mem_erase.1 (Finset.mem_erase.1 hr).2).1
        simp [d, shiftCount, hr1, hr2]
    rw [hrest, ← mul_assoc ((s + 1 : ℝ) * (k (s + 1) : ℝ)), ← mul_assoc ((k s + 1 : ℝ))]
    refine congrArg (· * ∏ r ∈ ((Finset.Icc 1 (m + 2)).erase s).erase (s + 1), d k r) ?_
    have hfac_ks : ((k s + 1)! : ℝ) = ((k s : ℝ) + 1) * ((k s)! : ℝ) := by
      rw [Nat.factorial_succ (k s), Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hfac_ks1 : ((k (s + 1))! : ℝ) = (k (s + 1) : ℝ) * ((k (s + 1) - 1)! : ℝ) := by
      rw [← Nat.cast_mul, Nat.mul_factorial_pred (by omega : k (s + 1) ≠ 0)]
    have hfac_s1 : ((s + 1)! : ℝ) = ((s : ℝ) + 1) * (s ! : ℝ) := by
      rw [Nat.factorial_succ s, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hpow_ks1 : ((s + 1)! : ℝ) ^ k (s + 1) =
        ((s + 1)! : ℝ) ^ (k (s + 1) - 1) * ((s + 1)! : ℝ) := by
      have h_eq : k (s + 1) = (k (s + 1) - 1) + 1 := by omega
      conv_lhs => rw [h_eq, pow_succ]
    dsimp only [d]
    simp only [shiftCount, hs_ne, ↓reduceIte]
    rw [pow_succ (s ! : ℝ), hfac_ks, hfac_ks1, hpow_ks1, hfac_s1]
    ring
  have hshift_s : (shiftCount k s s : ℝ) = (k s : ℝ) + 1 := by
    simp [shiftCount]
  simp only [epMultinomialCoeff, hshift_s]
  set F1 := ((m + 1)! : ℝ)
  set P1 := ∏ r ∈ Finset.Icc 1 (m + 1), d (shiftCount k s) r
  set P2 := ∏ r ∈ Finset.Icc 1 (m + 2), d k r
  change ((k s : ℝ) + 1) * (F1 / P1) =
    (((s + 1 : ℝ) * (k (s + 1) : ℝ)) / ((m : ℝ) + 2)) * (((m + 2)! : ℝ) / P2)
  have hm_fac : ((m + 2)! : ℝ) = ((m : ℝ) + 2) * F1 := by
    change ((m + 1 + 1)! : ℝ) = ((m : ℝ) + 2) * ((m + 1)! : ℝ)
    rw [Nat.factorial_succ (m + 1), Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    ring
  rw [hm_fac]
  have hd1_ne : P1 ≠ 0 := Finset.prod_ne_zero_iff.2 fun r _ ↦ by positivity
  have hd2_ne : P2 ≠ 0 := Finset.prod_ne_zero_iff.2 fun r _ ↦ by positivity
  have hm2_ne : (m : ℝ) + 2 ≠ 0 := by positivity
  have hd_prod' : ((s : ℝ) + 1) * (k (s + 1) : ℝ) * P1 = ((k s : ℝ) + 1) * P2 := by
    simpa [Nat.cast_add, Nat.cast_one] using hd_prod
  field_simp [hd1_ne, hd2_ne, hm2_ne]
  linear_combination -F1 * hd_prod'

private lemma epPartitionProb_decrCountOne {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ)
    {m : ℕ} {k : ℕ → ℕ} (hk : ∑ r ∈ Finset.Icc 1 (m + 2), r * k r = m + 2) (hk1 : 1 ≤ k 1) :
    ((θ + α * (∑ r ∈ Finset.Icc 1 (m + 1), decrCountOne k r : ℕ)) / ((m + 1 : ℝ) + θ)) *
      epPartitionProb α θ (m + 1) (decrCountOne k) = epPartitionProb α θ (m + 2) k := by
  have hkn2 := k_top_eq_zero_of_one hk hk1
  have hsum_k₀ : ∑ r ∈ Finset.Icc 1 (m + 1), decrCountOne k r + 1 =
      ∑ r ∈ Finset.Icc 1 (m + 2), k r := by
    rw [sum_icc_succ_eq_one_add, sum_icc_succ_eq_one_add]
    have hrest : ∑ s ∈ Finset.Icc 1 m, decrCountOne k (s + 1) =
        ∑ s ∈ Finset.Icc 1 m, k (s + 1) :=
      Finset.sum_congr rfl fun s hs ↦ by
        have hs1 : 1 ≤ s := (Finset.mem_Icc.1 hs).1
        have hne : s + 1 ≠ 1 := by omega
        simp only [decrCountOne, hne, ↓reduceIte]
    rw [hrest]
    simp only [decrCountOne, ↓reduceIte]
    rw [sum_icc_succ_eq_add m (fun s ↦ k (s + 1)), hkn2, add_zero]
    set S := ∑ s ∈ Finset.Icc 1 m, k (s + 1)
    omega
  have hK_ge2 : 2 ≤ ∑ r ∈ Finset.Icc 1 (m + 2), k r := by
    by_contra hlt
    have h1_mem : 1 ∈ Finset.Icc 1 (m + 2) := Finset.mem_Icc.2 ⟨le_rfl, by omega⟩
    have hk1_le : k 1 ≤ ∑ r ∈ Finset.Icc 1 (m + 2), k r :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h1_mem
    have hk1_eq : k 1 = 1 := by omega
    have hzero : ∀ r ∈ Finset.Icc 1 (m + 2), r ≠ 1 → k r = 0 := by
      intro r hr hr1; by_contra hne
      have h12 : k 1 + k r ≤ ∑ s ∈ Finset.Icc 1 (m + 2), k s :=
        Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) h1_mem hr hr1.symm
      omega
    have hsum_eq : ∑ r ∈ Finset.Icc 1 (m + 2), r * k r = 1 := by
      rw [Finset.sum_eq_single 1]
      · simp [hk1_eq]
      · intro r hr hr1; simp [hzero r hr hr1]
      · intro habs; exact False.elim (habs h1_mem)
    omega
  have hprod : ∏ r ∈ Finset.Icc 1 (m + 1),
      ((ascPochhammer ℝ (r - 1)).eval (1 - α)) ^ decrCountOne k r =
      ∏ r ∈ Finset.Icc 1 (m + 2), ((ascPochhammer ℝ (r - 1)).eval (1 - α)) ^ k r := by
    conv_rhs => rw [prod_icc_succ_eq_mul, hkn2, pow_zero, mul_one]
    have h1 : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
    simp only [Nat.sub_self, ascPochhammer_zero, Polynomial.eval_one, one_pow, one_mul]
    exact Finset.prod_congr rfl fun r hr ↦ by
      have hr1 : r ≠ 1 := by have := (Finset.mem_Icc.1 hr).1; omega
      simp [decrCountOne, hr1]
  have hK0_eq : ∑ r ∈ Finset.Icc 1 (m + 1), decrCountOne k r =
      (∑ r ∈ Finset.Icc 1 (m + 2), k r) - 1 := by omega
  have hK_sub : ∑ r ∈ Finset.Icc 1 (m + 2), k r - 1 =
      (∑ r ∈ Finset.Icc 1 (m + 1), decrCountOne k r - 1) + 1 := by omega
  simp only [epPartitionProb]
  rw [hprod, hK_sub, pow_succ, ascPochhammer_succ_right, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast, hK0_eq]
  have hK_ge1 : 1 ≤ ∑ r ∈ Finset.Icc 1 (m + 2), k r := by omega
  have hcast_K : (((∑ r ∈ Finset.Icc 1 (m + 2), k r) - 1 : ℕ) : ℝ) =
      (∑ r ∈ Finset.Icc 1 (m + 2), k r : ℕ) - 1 := by
    rw [Nat.cast_sub hK_ge1, Nat.cast_one]
  have hden_succ : (ascPochhammer ℝ (m + 2 - 1)).eval (θ + 1) =
      (ascPochhammer ℝ (m + 1 - 1)).eval (θ + 1) * ((m + 1 : ℝ) + θ) := by
    have hm_sub : m + 2 - 1 = (m + 1 - 1) + 1 := by omega
    rw [hm_sub, ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast]
    simp only [Nat.add_sub_cancel]
    ring
  rw [hden_succ, hcast_K]
  set K_tot := (∑ r ∈ Finset.Icc 1 (m + 2), k r : ℕ)
  have hK_tot_cast : (K_tot : ℝ) - 1 = 1 + ((K_tot - 1 - 1 : ℕ) : ℝ) := by
    have hK_eq2 : K_tot = (K_tot - 1 - 1) + 2 := by omega
    conv_lhs => rw [hK_eq2]
    push_cast; ring
  rw [hK_tot_cast]
  set P_eval := (ascPochhammer ℝ (K_tot - 1 - 1)).eval (θ / α + 1)
  set D_eval := (ascPochhammer ℝ (m + 1 - 1)).eval (θ + 1)
  set B_prod := ∏ r ∈ Finset.Icc 1 (m + 2), ((ascPochhammer ℝ (r - 1)).eval (1 - α)) ^ k r
  have hα_ne : α ≠ 0 := hα0.ne'
  have hm_ne : (m + 1 : ℝ) + θ ≠ 0 := (crp_denom_pos hα1 hθ m).ne'
  have hden_ne : D_eval ≠ 0 := (ascPochhammer_pos (m + 1 - 1) (θ + 1) (by linarith)).ne'
  field_simp [hα_ne, hm_ne, hden_ne]
  ring

private lemma epPartitionProb_shiftCount {α θ : ℝ} (hα1 : α < 1) (hθ : -α < θ)
    {m s : ℕ} {k : ℕ → ℕ} (hk : ∑ r ∈ Finset.Icc 1 (m + 2), r * k r = m + 2)
    (hs : s ∈ Finset.Icc 1 (m + 1)) (hks1 : 1 ≤ k (s + 1)) :
    (((s : ℝ) - α) / ((m + 1 : ℝ) + θ)) * epPartitionProb α θ (m + 1) (shiftCount k s) =
      epPartitionProb α θ (m + 2) k := by
  have hs1 : 1 ≤ s := (Finset.mem_Icc.1 hs).1
  have htop := shiftCount_top_eq_zero hk hs hks1
  have hs_mem : s ∈ Finset.Icc 1 (m + 2) := Finset.Icc_subset_Icc_right (Nat.le_succ _) hs
  have hs1_mem : s + 1 ∈ Finset.Icc 1 (m + 2) :=
    Finset.mem_Icc.2 ⟨by omega, by have := (Finset.mem_Icc.1 hs).2; omega⟩
  have hsum_ks : ∑ r ∈ Finset.Icc 1 (m + 1), shiftCount k s r =
      ∑ r ∈ Finset.Icc 1 (m + 2), k r := by
    rw [← add_zero (∑ r ∈ Finset.Icc 1 (m + 1), shiftCount k s r), ← htop,
      ← sum_icc_succ_eq_add]
    have hdecomp : ∀ f : ℕ → ℕ,
        ∑ r ∈ Finset.Icc 1 (m + 2), f r =
          f s + f (s + 1) + ∑ r ∈ ((Finset.Icc 1 (m + 2)).erase s).erase (s + 1), f r := by
      intro f
      rw [← Finset.add_sum_erase _ f hs_mem,
        ← Finset.add_sum_erase _ f (Finset.mem_erase.2 ⟨by omega, hs1_mem⟩), add_assoc]
    rw [hdecomp (shiftCount k s), hdecomp k]
    have hrest : ∑ r ∈ ((Finset.Icc 1 (m + 2)).erase s).erase (s + 1), shiftCount k s r =
        ∑ r ∈ ((Finset.Icc 1 (m + 2)).erase s).erase (s + 1), k r :=
      Finset.sum_congr rfl fun r hr ↦ by
        have hr1 : r ≠ s + 1 := (Finset.mem_erase.1 hr).1
        have hr2 : r ≠ s := (Finset.mem_erase.1 (Finset.mem_erase.1 hr).2).1
        simp [shiftCount, hr1, hr2]
    have hs_ne : s ≠ s + 1 := by omega
    simp only [shiftCount, hs_ne, ↓reduceIte]
    trans (k s + 1 + (k (s + 1) - 1) +
        ∑ r ∈ ((Finset.Icc 1 (m + 2)).erase s).erase (s + 1), k r)
    · congr 1
    · set R := ∑ r ∈ ((Finset.Icc 1 (m + 2)).erase s).erase (s + 1), k r
      omega
  let p : ℕ → ℝ := fun r ↦ (ascPochhammer ℝ (r - 1)).eval (1 - α)
  have hprod : ((s : ℝ) - α) * ∏ r ∈ Finset.Icc 1 (m + 1), (p r) ^ shiftCount k s r =
      ∏ r ∈ Finset.Icc 1 (m + 2), (p r) ^ k r := by
    rw [← mul_one (∏ r ∈ Finset.Icc 1 (m + 1), (p r) ^ shiftCount k s r),
      ← pow_zero (p (m + 2)), ← htop, ← prod_icc_succ_eq_mul]
    have hdecomp : ∀ f : ℕ → ℕ,
        ∏ r ∈ Finset.Icc 1 (m + 2), (p r) ^ f r =
          (p s) ^ f s * (p (s + 1)) ^ f (s + 1) *
            ∏ r ∈ ((Finset.Icc 1 (m + 2)).erase s).erase (s + 1), (p r) ^ f r := by
      intro f
      rw [← Finset.mul_prod_erase _ (fun r ↦ (p r) ^ f r) hs_mem,
        ← Finset.mul_prod_erase _ (fun r ↦ (p r) ^ f r)
          (Finset.mem_erase.2 ⟨by omega, hs1_mem⟩), mul_assoc]
    rw [hdecomp (shiftCount k s), hdecomp k]
    have hrest : ∏ r ∈ ((Finset.Icc 1 (m + 2)).erase s).erase (s + 1),
        (p r) ^ shiftCount k s r =
        ∏ r ∈ ((Finset.Icc 1 (m + 2)).erase s).erase (s + 1), (p r) ^ k r :=
      Finset.prod_congr rfl fun r hr ↦ by
        have hr1 : r ≠ s + 1 := (Finset.mem_erase.1 hr).1
        have hr2 : r ≠ s := (Finset.mem_erase.1 (Finset.mem_erase.1 hr).2).1
        simp [shiftCount, hr1, hr2]
    rw [hrest, ← mul_assoc, ← mul_assoc]
    congr 1
    have hpoch : p (s + 1) = p s * ((s : ℝ) - α) := by
      have hs_eq : s = (s - 1) + 1 := by omega
      have hs_cast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub hs1, Nat.cast_one]
      simp only [p, Nat.add_sub_cancel]
      conv_lhs => rw [hs_eq]
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_natCast, hs_cast]
      ring
    have hs_ne : s ≠ s + 1 := by omega
    have hpow_b : p (s + 1) ^ k (s + 1) = p (s + 1) ^ (k (s + 1) - 1) * p (s + 1) := by
      have hk_eq : k (s + 1) = (k (s + 1) - 1) + 1 := by omega
      conv_lhs => rw [hk_eq, pow_succ]
    simp only [shiftCount, hs_ne, ↓reduceIte]
    rw [pow_succ, hpow_b, hpoch]
    set a := p s
    set b := p (s + 1)
    ring
  simp only [epPartitionProb, hsum_ks]
  have hden_succ : (ascPochhammer ℝ (m + 2 - 1)).eval (θ + 1) =
      (ascPochhammer ℝ (m + 1 - 1)).eval (θ + 1) * ((m + 1 : ℝ) + θ) := by
    have hm_sub : m + 2 - 1 = (m + 1 - 1) + 1 := by omega
    rw [hm_sub, ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast]
    simp only [Nat.add_sub_cancel]
    ring
  rw [hden_succ]
  set N_num := α ^ (∑ r ∈ Finset.Icc 1 (m + 2), k r - 1) *
    (ascPochhammer ℝ (∑ r ∈ Finset.Icc 1 (m + 2), k r - 1)).eval (θ / α + 1)
  set D_num := (ascPochhammer ℝ (m + 1 - 1)).eval (θ + 1)
  set Prod1 := ∏ r ∈ Finset.Icc 1 (m + 1), (p r) ^ shiftCount k s r
  set Prod2 := ∏ r ∈ Finset.Icc 1 (m + 2), (p r) ^ k r
  have hm_ne : (m + 1 : ℝ) + θ ≠ 0 := (crp_denom_pos hα1 hθ m).ne'
  have hD_ne : D_num ≠ 0 := (ascPochhammer_pos (m + 1 - 1) (θ + 1) (by linarith)).ne'
  have hprod' : ((s : ℝ) - α) * Prod1 = Prod2 := hprod
  field_simp [hm_ne, hD_ne]
  linear_combination N_num * hprod'

private lemma measureReal_blockSizeCount_succ_eq_sum {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : -α < θ) (m : ℕ) (k : ℕ → ℕ)
    (hk : ∑ r ∈ Finset.Icc 1 (m + 2), r * k r = m + 2) :
    (epMeasure α θ).real {ω | ∀ r ∈ Finset.Icc 1 (m + 2), blockSizeCount r (m + 2) ω = k r} =
      (if 1 ≤ k 1 then
        ((θ + α * (∑ r ∈ Finset.Icc 1 (m + 1), decrCountOne k r : ℕ)) / ((m + 1 : ℝ) + θ)) *
          (epMeasure α θ).real
            {ω | ∀ r ∈ Finset.Icc 1 (m + 1), blockSizeCount r (m + 1) ω = decrCountOne k r}
      else 0) +
      ∑ s ∈ Finset.Icc 1 (m + 1),
        (if 1 ≤ k (s + 1) then
          ((shiftCount k s s : ℝ) * (((s : ℝ) - α) / ((m + 1 : ℝ) + θ))) *
            (epMeasure α θ).real
              {ω | ∀ r ∈ Finset.Icc 1 (m + 1), blockSizeCount r (m + 1) ω = shiftCount k s r}
        else 0) := by
  classical
  let ind : PartitionN (m + 1) → ℝ := fun Q ↦
    if ∀ r ∈ Finset.Icc 1 (m + 2), blockCountsOf Q r = k r then 1 else 0
  have hind_int : ∫ ω, ind (ω (m + 1)) ∂epMeasure α θ =
      (epMeasure α θ).real {ω | ∀ r ∈ Finset.Icc 1 (m + 2), blockSizeCount r (m + 2) ω = k r} := by
    have heq : (fun ω : EPΩ ↦ ind (ω (m + 1))) =
        Set.indicator {ω : EPΩ | ∀ r ∈ Finset.Icc 1 (m + 2), blockSizeCount r (m + 2) ω = k r}
          (fun _ ↦ (1 : ℝ)) := by
      ext ω; simp [ind, blockSizeCount_def, blockCountsOf, Set.indicator]
    have hmeas : MeasurableSet
        {ω : EPΩ | ∀ r ∈ Finset.Icc 1 (m + 2), blockSizeCount r (m + 2) ω = k r} :=
      (measurable_pi_apply (m + 1)) (MeasurableSet.of_discrete (s :=
        {Q : PartitionN (m + 1) | ∀ r ∈ Finset.Icc 1 (m + 2), blockCountsOf Q r = k r}))
    rw [heq, integral_indicator_const 1 hmeas, smul_eq_mul, mul_one]
  have hfiber : ∀ (target : ℕ → ℕ),
      ∑ P : PartitionN m, (epMeasure α θ).real {ω | ω m = P} *
        (if ∀ r ∈ Finset.Icc 1 (m + 1), blockCountsOf P r = target r then 1 else 0) =
      (epMeasure α θ).real
        {ω | ∀ r ∈ Finset.Icc 1 (m + 1), blockSizeCount r (m + 1) ω = target r} := by
    intro target
    rw [← integral_comp_eval_eq_sum]
    have heq : (fun ω : EPΩ ↦
        if ∀ r ∈ Finset.Icc 1 (m + 1), blockCountsOf (ω m) r = target r then (1 : ℝ) else 0) =
        Set.indicator
          {ω : EPΩ | ∀ r ∈ Finset.Icc 1 (m + 1), blockSizeCount r (m + 1) ω = target r}
          (fun _ ↦ (1 : ℝ)) := by
      ext ω; simp [blockSizeCount_def, blockCountsOf, Set.indicator]
    have hmeas : MeasurableSet
        {ω : EPΩ | ∀ r ∈ Finset.Icc 1 (m + 1), blockSizeCount r (m + 1) ω = target r} :=
      (measurable_pi_apply m) (MeasurableSet.of_discrete (s :=
        {P : PartitionN m | ∀ r ∈ Finset.Icc 1 (m + 1), blockCountsOf P r = target r}))
    rw [heq, integral_indicator_const 1 hmeas, smul_eq_mul, mul_one]
  have hinner : ∀ P : PartitionN m,
      ∫ Q, ind Q ∂(crpStepPMF α θ m P).toMeasure =
        (if 1 ≤ k 1 then
          ((θ + α * (∑ r ∈ Finset.Icc 1 (m + 1), decrCountOne k r : ℕ)) / ((m + 1 : ℝ) + θ)) *
            (if ∀ r ∈ Finset.Icc 1 (m + 1), blockCountsOf P r = decrCountOne k r then 1 else 0)
        else 0) +
        ∑ s ∈ Finset.Icc 1 (m + 1),
          (if 1 ≤ k (s + 1) then
            ((shiftCount k s s : ℝ) * (((s : ℝ) - α) / ((m + 1 : ℝ) + θ))) *
              (if ∀ r ∈ Finset.Icc 1 (m + 1), blockCountsOf P r = shiftCount k s r then 1 else 0)
          else 0) := by
    intro P
    rw [integral_crpStepPMF hα0 hα1 hθ m P ind]
    congr 1
    · dsimp only [ind]
      by_cases hk1 : 1 ≤ k 1
      · simp only [hk1, ↓reduceIte]
        by_cases hP : ∀ r ∈ Finset.Icc 1 (m + 1), blockCountsOf P r = decrCountOne k r
        · have hall := (blockCountsOf_newBlock_iff P k hk).2 ⟨hk1, hP⟩
          have hPcard : P.parts.card = ∑ r ∈ Finset.Icc 1 (m + 1), decrCountOne k r := by
            rw [Finset.card_eq_sum_card_fiberwise (t := Finset.Icc 1 (m + 1)) (f := Finset.card)
              (fun _ hC ↦ mem_icc_of_mem_parts hC)]
            exact Finset.sum_congr rfl fun r hr ↦ hP r hr
          simp only [eq_true hall, eq_true hP, ↓reduceIte, mul_one, crpNewWeight_def, ← hPcard]
        · have hnot : ¬ ∀ r ∈ Finset.Icc 1 (m + 2),
              blockCountsOf (newBlockPartition m P) r = k r :=
            fun hall ↦ hP ((blockCountsOf_newBlock_iff P k hk).1 hall).2
          split_ifs; ring
      · have hnot : ¬ ∀ r ∈ Finset.Icc 1 (m + 2),
            blockCountsOf (newBlockPartition m P) r = k r :=
          fun hall ↦ hk1 ((blockCountsOf_newBlock_iff P k hk).1 hall).1
        split_ifs; ring
    · have hfib_C := Finset.sum_fiberwise_of_maps_to
        (s := P.parts.attach) (t := Finset.Icc 1 (m + 1))
        (g := fun C : P.parts ↦ C.1.card)
        (f := fun C : P.parts ↦ crpJoinWeight α θ m C.1.card * ind (joinBlockPartition m P C.1 C.2))
        (fun C _ ↦ mem_icc_of_mem_parts C.2)
      rw [← hfib_C]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      by_cases hks : 1 ≤ k (s + 1)
      · simp only [hks, ↓reduceIte]
        by_cases hP : ∀ r ∈ Finset.Icc 1 (m + 1), blockCountsOf P r = shiftCount k s r
        · split_ifs
          rw [mul_one]
          have hterm : ∀ C ∈ P.parts.attach.filter (fun C : P.parts ↦ C.1.card = s),
              crpJoinWeight α θ m C.1.card * ind (joinBlockPartition m P C.1 C.2) =
                crpJoinWeight α θ m s := by
            intro C hC
            have hCs : C.1.card = s := (Finset.mem_filter.1 hC).2
            have hall : ∀ r ∈ Finset.Icc 1 (m + 2),
                blockCountsOf (joinBlockPartition m P C.1 C.2) r = k r :=
              (blockCountsOf_joinBlock_iff P C.1 C.2 k hk).2 ⟨hCs ▸ hks, hCs ▸ hP⟩
            dsimp only [ind]
            simp only [eq_true hall, ↓reduceIte, mul_one, hCs]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
          have hcard_filt : (P.parts.attach.filter (fun C : P.parts ↦ C.1.card = s)).card =
              shiftCount k s s := by
            have h1 : (P.parts.attach.filter (fun C : P.parts ↦ C.1.card = s)).card =
                blockCountsOf P s := by
              rw [blockCountsOf]
              refine Finset.card_bij (fun C _ ↦ C.1)
                (fun C hC ↦ Finset.mem_filter.2 ⟨C.2, (Finset.mem_filter.1 hC).2⟩)
                (fun _ _ _ _ h ↦ Subtype.ext h)
                (fun C hC ↦ ⟨⟨C, (Finset.mem_filter.1 hC).1⟩,
                  Finset.mem_filter.2 ⟨Finset.mem_attach _ _, (Finset.mem_filter.1 hC).2⟩, rfl⟩)
            rw [h1, hP s hs]
          rw [hcard_filt, crpJoinWeight_def]
        · split_ifs
          rw [mul_zero]
          refine Finset.sum_eq_zero fun C hC ↦ ?_
          have hCs : C.1.card = s := (Finset.mem_filter.1 hC).2
          have hnot : ¬ ∀ r ∈ Finset.Icc 1 (m + 2),
              blockCountsOf (joinBlockPartition m P C.1 C.2) r = k r :=
            fun hall ↦ hP (hCs ▸ ((blockCountsOf_joinBlock_iff P C.1 C.2 k hk).1 hall).2)
          dsimp only [ind]
          split_ifs
          rw [mul_zero]
      · split_ifs
        refine Finset.sum_eq_zero fun C hC ↦ ?_
        have hCs : C.1.card = s := (Finset.mem_filter.1 hC).2
        have hnot : ¬ ∀ r ∈ Finset.Icc 1 (m + 2),
            blockCountsOf (joinBlockPartition m P C.1 C.2) r = k r :=
          fun hall ↦ hks (hCs ▸ ((blockCountsOf_joinBlock_iff P C.1 C.2 k hk).1 hall).1)
        dsimp only [ind]
        split_ifs
        rw [mul_zero]
  let g : PartitionN m → ℝ := fun P ↦ ∫ Q, ind Q ∂(crpStepPMF α θ m P).toMeasure
  have h_step_eval : ∫ ω, ind (ω (m + 1)) ∂epMeasure α θ =
      ∑ P : PartitionN m, (epMeasure α θ).real {ω | ω m = P} * g P := by
    calc ∫ ω, ind (ω (m + 1)) ∂epMeasure α θ
        = ∫ ω, g (ω m) ∂epMeasure α θ := integral_eval_succ α θ m ind
      _ = ∑ P : PartitionN m, (epMeasure α θ).real {ω | ω m = P} * g P :=
          integral_comp_eval_eq_sum α θ m g
  rw [← hind_int, h_step_eval]
  refine Eq.trans (Finset.sum_congr rfl fun P _ ↦ congrArg _ (hinner P)) ?_
  simp_rw [mul_add, Finset.sum_add_distrib, mul_sum]
  congr 1
  · by_cases hk1 : 1 ≤ k 1
    · simp only [hk1, ↓reduceIte, mul_left_comm, ← Finset.mul_sum, hfiber]
    · simp [hk1]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hks : 1 ≤ k (s + 1)
    · simp only [hks, ↓reduceIte, mul_left_comm, ← Finset.mul_sum, hfiber]
    · simp [hks]

/-- General $\theta$-cancelled Ewens--Pitman sampling formula for the joint distribution of
block-size counts $(K_{1,n}, \ldots, K_{n,n})$, valid for all $1 \le n$, $\alpha \in (0, 1)$,
and $\theta > -\alpha$ (including $\theta = 0$). -/
theorem ep_sampling_formula_cancelled {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ)
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ → ℕ) (hk : ∑ r ∈ Finset.Icc 1 n, r * k r = n) :
    (epMeasure α θ).real {ω | ∀ r ∈ Finset.Icc 1 n, blockSizeCount r n ω = k r} =
      (n ! : ℝ) *
        (α ^ (∑ r ∈ Finset.Icc 1 n, k r - 1) *
          (ascPochhammer ℝ (∑ r ∈ Finset.Icc 1 n, k r - 1)).eval (θ / α + 1)) /
        (ascPochhammer ℝ (n - 1)).eval (θ + 1) *
        ∏ r ∈ Finset.Icc 1 n,
          ((ascPochhammer ℝ (r - 1)).eval (1 - α) / (r ! : ℝ)) ^ k r / ((k r)! : ℝ) := by
  rw [← epMultinomialCoeff_mul_epPartitionProb]
  induction n, hn using Nat.le_induction generalizing k with
  | base =>
    have hk1 : k 1 = 1 := by simpa using hk
    have huniv : {ω : EPΩ | ∀ r ∈ Finset.Icc 1 1, blockSizeCount r 1 ω = k r} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Finset.mem_Icc]
      intro r hr
      have hr1 : r = 1 := by omega
      subst hr1
      rw [hk1, blockSizeCount_def, partitionAt_succ, parts_partitionN_zero (ω 0)]
      simp [Finset.filter_singleton]
    have huniv_real : (epMeasure α θ).real Set.univ = 1 := by simp [Measure.real]
    have hsum1 : ∑ r ∈ Finset.Icc 1 1, k r = 1 := by simp [hk1]
    rw [huniv, huniv_real, epMultinomialCoeff, epPartitionProb, hsum1]
    simp [hk1, ascPochhammer_zero]
  | succ n hn ih =>
    cases n with
    | zero => omega
    | succ m =>
      rw [measureReal_blockSizeCount_succ_eq_sum hα0 hα1 hθ m k hk]
      have hterm1 : (if 1 ≤ k 1 then
          ((θ + α * (∑ r ∈ Finset.Icc 1 (m + 1), decrCountOne k r : ℕ)) / ((m + 1 : ℝ) + θ)) *
            (epMeasure α θ).real
              {ω | ∀ r ∈ Finset.Icc 1 (m + 1), blockSizeCount r (m + 1) ω = decrCountOne k r}
        else 0) = ((1 * (k 1 : ℝ)) / (m + 2 : ℝ)) *
          (epMultinomialCoeff (m + 2) k * epPartitionProb α θ (m + 2) k) := by
        by_cases hk1 : 1 ≤ k 1
        · simp only [hk1, ↓reduceIte]
          rw [ih (decrCountOne k) (sum_mul_decrCountOne hk hk1)]
          calc ((θ + α * (∑ r ∈ Finset.Icc 1 (m + 1), decrCountOne k r : ℕ)) / ((m + 1 : ℝ) + θ)) *
                (epMultinomialCoeff (m + 1) (decrCountOne k) *
                  epPartitionProb α θ (m + 1) (decrCountOne k))
            _ = epMultinomialCoeff (m + 1) (decrCountOne k) *
                  (((θ + α * (∑ r ∈ Finset.Icc 1 (m + 1), decrCountOne k r : ℕ)) /
                    ((m + 1 : ℝ) + θ)) * epPartitionProb α θ (m + 1) (decrCountOne k)) := by ring
            _ = (((1 * (k 1 : ℝ)) / (m + 2 : ℝ)) * epMultinomialCoeff (m + 2) k) *
                  epPartitionProb α θ (m + 2) k := by
                rw [epMultinomialCoeff_decrCountOne hk hk1,
                  epPartitionProb_decrCountOne hα0 hα1 hθ hk hk1]
            _ = _ := by ring
        · have hk1_zero : k 1 = 0 := by omega
          simp [hk1_zero]
      have hterm2 : ∑ s ∈ Finset.Icc 1 (m + 1),
          (if 1 ≤ k (s + 1) then
            ((shiftCount k s s : ℝ) * (((s : ℝ) - α) / ((m + 1 : ℝ) + θ))) *
              (epMeasure α θ).real
                {ω | ∀ r ∈ Finset.Icc 1 (m + 1), blockSizeCount r (m + 1) ω = shiftCount k s r}
          else 0) =
          (∑ s ∈ Finset.Icc 1 (m + 1), ((s + 1 : ℝ) * (k (s + 1) : ℝ)) / (m + 2 : ℝ)) *
            (epMultinomialCoeff (m + 2) k * epPartitionProb α θ (m + 2) k) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        by_cases hks : 1 ≤ k (s + 1)
        · simp only [hks, ↓reduceIte]
          rw [ih (shiftCount k s) (sum_mul_shiftCount hk hs hks)]
          calc ((shiftCount k s s : ℝ) * (((s : ℝ) - α) / ((m + 1 : ℝ) + θ))) *
                (epMultinomialCoeff (m + 1) (shiftCount k s) *
                  epPartitionProb α θ (m + 1) (shiftCount k s))
            _ = ((shiftCount k s s : ℝ) * epMultinomialCoeff (m + 1) (shiftCount k s)) *
                  ((((s : ℝ) - α) / ((m + 1 : ℝ) + θ)) *
                    epPartitionProb α θ (m + 1) (shiftCount k s)) := by ring
            _ = ((((s + 1 : ℝ) * (k (s + 1) : ℝ)) / (m + 2 : ℝ)) *
                  epMultinomialCoeff (m + 2) k) * epPartitionProb α θ (m + 2) k := by
                rw [epMultinomialCoeff_shiftCount hk hs hks,
                  epPartitionProb_shiftCount hα1 hθ hk hs hks]
            _ = _ := by ring
        · have hks_zero : k (s + 1) = 0 := by omega
          simp [hks_zero]
      rw [hterm1, hterm2, ← add_mul]
      have hsum_tot : (1 * (k 1 : ℝ)) / (m + 2 : ℝ) +
          ∑ s ∈ Finset.Icc 1 (m + 1), ((s + 1 : ℝ) * (k (s + 1) : ℝ)) / (m + 2 : ℝ) = 1 := by
        rw [← Finset.sum_div, ← add_div]
        have hkR : (1 : ℝ) * (k 1 : ℝ) +
            ∑ s ∈ Finset.Icc 1 (m + 1), (s + 1 : ℝ) * (k (s + 1) : ℝ) = (m + 2 : ℝ) := by
          have hkN : 1 * k 1 + ∑ s ∈ Finset.Icc 1 (m + 1), (s + 1) * k (s + 1) = m + 2 := by
            rw [← sum_icc_succ_eq_one_add (m + 1) (fun r ↦ r * k r)]
            exact hk
          exact_mod_cast hkN
        rw [hkR, div_self (by positivity)]
      rw [hsum_tot, one_mul]

/-- Ewens--Pitman sampling formula (`\eqref{epsm}`) for the joint distribution of block-size
counts $(K_{1,n}, \ldots, K_{n,n})$ when $\theta \neq 0$. -/
theorem ep_sampling_formula {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ)
    (hθ0 : θ ≠ 0) {n : ℕ} (hn : 1 ≤ n) (k : ℕ → ℕ)
    (hk : ∑ r ∈ Finset.Icc 1 n, r * k r = n) :
    (epMeasure α θ).real {ω | ∀ r ∈ Finset.Icc 1 n, blockSizeCount r n ω = k r} =
      (n ! : ℝ) *
        ((ascPochhammer ℝ (∑ r ∈ Finset.Icc 1 n, k r)).eval (θ / α) /
          (ascPochhammer ℝ n).eval θ) *
        ∏ r ∈ Finset.Icc 1 n,
          (α * (ascPochhammer ℝ (r - 1)).eval (1 - α) / (r ! : ℝ)) ^ k r / ((k r)! : ℝ) := by
  rw [ep_sampling_formula_cancelled hα0 hα1 hθ hn k hk]
  set K := ∑ r ∈ Finset.Icc 1 n, k r
  have hK_pos : 1 ≤ K := by
    by_contra hlt
    have hK0 : K = 0 := by omega
    have hzero : ∀ r ∈ Finset.Icc 1 n, k r = 0 := fun r hr ↦ by
      have hle : k r ≤ K := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hr
      omega
    have hsum0 : ∑ r ∈ Finset.Icc 1 n, r * k r = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by simp [hzero r hr]
    omega
  have hK_eq : K = (K - 1) + 1 := (Nat.sub_add_cancel hK_pos).symm
  have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  have hpoch_K : (ascPochhammer ℝ K).eval (θ / α) =
      (θ / α) * (ascPochhammer ℝ (K - 1)).eval (θ / α + 1) := by
    conv_lhs => rw [hK_eq]
    rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  have hpoch_n : (ascPochhammer ℝ n).eval θ =
      θ * (ascPochhammer ℝ (n - 1)).eval (θ + 1) := by
    conv_lhs => rw [hn_eq]
    rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  have hprod : ∏ r ∈ Finset.Icc 1 n,
      (α * (ascPochhammer ℝ (r - 1)).eval (1 - α) / (r ! : ℝ)) ^ k r / ((k r)! : ℝ) =
      α ^ K * ∏ r ∈ Finset.Icc 1 n,
        ((ascPochhammer ℝ (r - 1)).eval (1 - α) / (r ! : ℝ)) ^ k r / ((k r)! : ℝ) := by
    have hterm : ∀ r,
        (α * (ascPochhammer ℝ (r - 1)).eval (1 - α) / (r ! : ℝ)) ^ k r / ((k r)! : ℝ) =
        α ^ k r * (((ascPochhammer ℝ (r - 1)).eval (1 - α) / (r ! : ℝ)) ^ k r / ((k r)! : ℝ)) := by
      intro r; rw [mul_div_assoc, mul_pow, mul_div_assoc]
    simp_rw [hterm, Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_pow_eq_pow_sum (Finset.Icc 1 n) k α
  rw [hpoch_K, hpoch_n, hprod]
  have hpow_K : α ^ K = α ^ (K - 1) * α := by conv_lhs => rw [hK_eq, pow_succ]
  rw [hpow_K]
  have hα_ne : α ≠ 0 := hα0.ne'
  have hden_ne : (ascPochhammer ℝ (n - 1)).eval (θ + 1) ≠ 0 :=
    (ascPochhammer_pos (n - 1) (θ + 1) (by linarith)).ne'
  field_simp [hα_ne, hθ0, hden_ne]

end Papers.arxiv_2503_06783
