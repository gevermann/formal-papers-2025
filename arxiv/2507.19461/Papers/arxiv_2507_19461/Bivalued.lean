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
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2507_19461.BivaluedMPB
import Papers.arxiv_2507_19461.Framework
import Papers.arxiv_2507_19461.Prelims

/-!
# Bivalued Instances: Lemma 4 and Theorem 6 (`(2 - 1/k)`-EFX and PO)

This module formalizes Section 5 of Garg and Murhekar, *"Existence of 2-EFX Allocations of
Chores"* (`arXiv:2507.19461`, `main.tex:550-592`):

1. **Lemma 4 (`ChoreInstance.bivalued_pef1_is_weakly_efx_friendly`, `main.tex:561-589`)**: If a
   complete `{1, k}`-priced MPB + pEF1 allocation `X` (`k > 1`, `n ≤ m`) is not `(2 - 1/k)`-EFX,
   then `X` is weakly `(2 - 1/k)`-EFX-friendly.
2. **MPB preservation (`main.tex:591`) & Theorem 6 (`ChoreInstance.exists_bivalued_efx_po`,
   `ChoreInstance.exists_bivalued_efx_po_general`, `thm:bivalued`, `main.tex:554-556`)**:
   Algorithm 1 preserves the MPB condition on bivalued instances and yields a complete
   `(2 - 1/k)`-EFX and `fPO` (hence `PO`) allocation for every `{1, k}`-bivalued instance, as
   well as the scaling corollary for arbitrary `{a, b}`-bivalued instances.
-/

public section

namespace Papers.arxiv_2507_19461

open Cslib.GameTheory.FairDivision.Indivisible BundleAllocation ChoreInstance

/-- **Lemma 4 (`main.tex:561-589`)**: Let `I` be a `{1, k}`-bivalued chore instance (`k > 1`,
`n ≤ m`), and let `(X, p)` be a complete integral MPB + pEF1 allocation with `p_j ∈ {1, k}`.
If `X` is not `(2 - 1/k)`-EFX, then `X` is weakly `(2 - 1/k)`-EFX-friendly, witnessed by
`NH = {i | p (topChore i) = k ∧ 2 ≤ |X_i|}` and `topChore i ∈ argmax_{j ∈ X_i} p_j`. -/
theorem ChoreInstance.bivalued_pef1_is_weakly_efx_friendly {n m : ℕ} (I : ChoreInstance n m)
    {k : ℝ} (hk : 1 < k) (hbiv : I.IsOneKBivalued k) (hnm : n ≤ m)
    {X : BundleAllocation n m} {p : Fin m → ℝ}
    (hXcomp : X.IsComplete) (hXmpb : I.IsMPB X p) (hXpef1 : IsPEF1 p X)
    (hp1k : ∀ j : Fin m, p j = 1 ∨ p j = k) (hnotEFX : ¬ I.IsLambdaEFX (2 - 1 / k) X) :
    ∃ (NH : Finset (Fin n)) (topChore : Fin n → Fin m),
      I.IsWeaklyEFXFriendlyWith (2 - 1 / k) X NH topChore ∧
      (∀ i ∈ NH, p (topChore i) = k) ∧
      (∀ i ∈ NH, ∀ j ∈ X.bundle i \ {topChore i}, p j = 1 ∧ I.disutility i j = 1) ∧
      (∀ i ∈ NH, I.disutility i (topChore i) = k) ∧
      (∀ i ∈ NH, ∀ c : Fin m, 1 ≤ I.disutility i c / p c) ∧
      (∀ i ∈ NH, I.exclMinDisutility i (X.bundle i \ {topChore i}) < k - 1) := by
  classical
  have hk0 : 0 < k := by linarith
  have hp_pos : ∀ j : Fin m, 0 < p j := ((I.isMPB_iff).1 hXmpb).1
  have hp_nn : ∀ j : Fin m, 0 ≤ p j := fun j ↦ (hp_pos j).le
  have hbiv' := ((I.isOneKBivalued_iff).1 hbiv).2
  have hlam_gt1 : 1 < 2 - 1 / k := by
    have : 1 / k < 1 := (div_lt_one hk0).2 hk
    linarith
  have hlam_nn : 0 ≤ 2 - 1 / k := by linarith
  have hn : 0 < n := by
    by_contra hn0
    have hnEq : n = 0 := by omega
    subst hnEq
    exact hnotEFX ((I.isLambdaEFX_iff).2 fun i ↦ Fin.elim0 i)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hnotPEFX : ¬ IsAlphaPEFX p (2 - 1 / k) X := fun hpefx ↦
    hnotEFX (I.mpb_pefx_implies_efx_fpo hlam_nn hXcomp hXmpb hpefx).1
  let ρ : ℝ := (Finset.univ.image fun i : Fin n ↦ priceSum p (X.bundle i)).min'
    (Finset.univ_nonempty.image _)
  have hρ_le : ∀ i : Fin n, ρ ≤ priceSum p (X.bundle i) := fun i ↦
    Finset.min'_le _ _
      (Finset.mem_image_of_mem (fun x : Fin n ↦ priceSum p (X.bundle x)) (Finset.mem_univ i))
  have hXne : ∀ i : Fin n, (X.bundle i).Nonempty :=
    nonempty_bundle_of_isPEF1 hp_pos hXcomp hXpef1 hnm
  have hρ_ge1 : 1 ≤ ρ := by
    refine Finset.le_min' _ _ _ fun y hy ↦ ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨j, hj⟩ := hXne i
    calc
      (1 : ℝ) ≤ p j := by rcases hp1k j with h | h <;> linarith
      _ = priceSum p {j} := (priceSum_singleton p j).symm
      _ ≤ priceSum p (X.bundle i) := priceSum_mono hp_nn (Finset.singleton_subset_iff.2 hj)
  have hpef1_le_ρ : ∀ i : Fin n, priceExclMax p (X.bundle i) ≤ ρ := by
    intro i
    obtain ⟨h0, _, hh0⟩ := Finset.mem_image.1
      ((Finset.univ.image fun x : Fin n ↦ priceSum p (X.bundle x)).min'_mem
        (Finset.univ_nonempty.image _))
    dsimp only [ρ]
    rw [← hh0]
    exact (isPEF1_iff_priceExclMax hp_nn).1 hXpef1 i h0
  have hρ_lt_k : ρ < k := by
    rw [isAlphaPEFX_iff_priceExclMin hp_nn hlam_nn] at hnotPEFX
    push Not at hnotPEFX
    obtain ⟨i, h, hgt⟩ := hnotPEFX
    have hdiff : priceExclMin p (X.bundle i) ≤ priceExclMax p (X.bundle i) + (k - 1) := by
      obtain ⟨jMin, hjMin, hjMinEq⟩ := exists_eq_priceExclMin p (hXne i)
      obtain ⟨jMax, hjMax, hjMaxEq⟩ := exists_eq_priceExclMax p (hXne i)
      rw [← hjMinEq, ← hjMaxEq, priceSum_sdiff_singleton_eq p hjMin,
        priceSum_sdiff_singleton_eq p hjMax]
      have h1 : 1 ≤ p jMin := by rcases hp1k jMin with h1 | h1 <;> linarith
      have h2 : p jMax ≤ k := by rcases hp1k jMax with h2 | h2 <;> linarith
      linarith
    have hle1 : (2 - 1 / k) * ρ < ρ + (k - 1) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hρ_le h) hlam_nn)
        (hgt.trans_le (hdiff.trans (by linarith [hpef1_le_ρ i])))
    have hmul : (k - 1) * ρ < (k - 1) * k := by
      have h1 := mul_lt_mul_of_pos_right hle1 hk0
      field_simp at h1; nlinarith
    exact lt_of_mul_lt_mul_left hmul (by linarith)
  have hex_top : ∀ i : Fin n, ∃ j ∈ X.bundle i, ∀ c ∈ X.bundle i, p c ≤ p j := fun i ↦
    Finset.exists_max_image (X.bundle i) p (hXne i)
  let topChore : Fin n → Fin m := fun i ↦ (hex_top i).choose
  have htop_mem : ∀ i : Fin n, topChore i ∈ X.bundle i := fun i ↦ (hex_top i).choose_spec.1
  have htop_pmax : ∀ i : Fin n, ∀ c ∈ X.bundle i, p c ≤ p (topChore i) :=
    fun i ↦ (hex_top i).choose_spec.2
  have htop_sdiff_eq : ∀ i : Fin n,
      priceSum p (X.bundle i \ {topChore i}) = priceExclMax p (X.bundle i) := by
    intro i
    apply le_antisymm
    · obtain ⟨jM, hjM, hjMEq⟩ := exists_eq_priceExclMax p (hXne i)
      rw [← hjMEq, priceSum_sdiff_singleton_eq p (htop_mem i), priceSum_sdiff_singleton_eq p hjM]
      linarith [htop_pmax i jM hjM]
    · exact priceExclMax_le_sdiff_singleton p (htop_mem i)
  let NH : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
    p (topChore i) = k ∧ 2 ≤ (X.bundle i).card
  have hNH_S_ne : ∀ i ∈ NH, (X.bundle i \ {topChore i}).Nonempty := by
    intro i hi
    have h2 : 2 ≤ (X.bundle i).card := (Finset.mem_filter.1 hi).2.2
    refine Finset.card_pos.1 ?_
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 (htop_mem i)),
      Finset.card_singleton]
    omega
  have hNH_S_p1 : ∀ i ∈ NH, ∀ j ∈ X.bundle i \ {topChore i}, p j = 1 := by
    intro i hi j hj
    rcases hp1k j with hp1 | hpk
    · exact hp1
    · exfalso
      have h1 : k ≤ priceSum p (X.bundle i \ {topChore i}) := by
        rw [← hpk, ← priceSum_singleton p j]
        exact priceSum_mono hp_nn (Finset.singleton_subset_iff.2 hj)
      rw [htop_sdiff_eq i] at h1
      linarith [hpef1_le_ρ i]
  have hNH_char : ∀ i ∈ NH,
      (∀ j ∈ X.bundle i \ {topChore i}, I.disutility i j = 1) ∧
      I.disutility i (topChore i) = k ∧
      (∀ c : Fin m, 1 ≤ I.disutility i c / p c) := by
    intro i hi
    have hpk : p (topChore i) = k := (Finset.mem_filter.1 hi).2.1
    obtain ⟨j0, hj0⟩ := hNH_S_ne i hi
    have hj0B : j0 ∈ X.bundle i := (Finset.mem_sdiff.1 hj0).1
    have hj0p : p j0 = 1 := hNH_S_p1 i hi j0 hj0
    have hmpb := ((I.isMPB_iff).1 hXmpb).2 i
    have heq_ratio : I.disutility i (topChore i) / k = I.disutility i j0 / 1 := by
      apply le_antisymm
      · simpa [hpk, hj0p] using hmpb (topChore i) (htop_mem i) j0
      · simpa [hpk, hj0p] using hmpb j0 hj0B (topChore i)
    have htop_dk : I.disutility i (topChore i) = k := by
      rcases hbiv' i (topChore i) with h1 | hk'
      · rw [h1, div_one] at heq_ratio
        have : 1 / k < 1 := (div_lt_one hk0).2 hk
        rcases hbiv' i j0 with hj1 | hjk <;> linarith
      · exact hk'
    have hα1 : ∀ c : Fin m, 1 ≤ I.disutility i c / p c := fun c ↦ by
      have h1 := hmpb (topChore i) (htop_mem i) c
      rw [htop_dk, hpk, div_self hk0.ne'] at h1
      exact h1
    refine ⟨fun j hj ↦ ?_, htop_dk, hα1⟩
    have h1 := hmpb j (Finset.mem_sdiff.1 hj).1 (topChore i)
    rw [hNH_S_p1 i hi j hj, div_one, htop_dk, hpk, div_self hk0.ne'] at h1
    rcases hbiv' i j with hd1 | hdk
    · exact hd1
    · linarith
  have hmpb_excl_eq : ∀ (i : Fin n) {S : Finset (Fin m)}, S ⊆ X.bundle i →
      I.exclMinDisutility i S = I.mpbRatio p i * priceExclMin p S := by
    intro i S hSsub
    have hα_pos : 0 < I.mpbRatio p i := I.mpbRatio_pos hp_pos i
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp
    · apply le_antisymm
      · obtain ⟨j, hjS, hjEq⟩ := I.exists_eq_exclMinDisutility hSne
        rw [← hjEq, I.bundleDisutility_eq_mpbRatio_mul_priceSum hXmpb
          (Finset.sdiff_subset.trans hSsub)]
        exact mul_le_mul_of_nonneg_left (priceSum_sdiff_singleton_le_priceExclMin p hjS) hα_pos.le
      · obtain ⟨j, hjS, hjEq⟩ := exists_eq_priceExclMin p hSne
        rw [← hjEq, ← I.bundleDisutility_eq_mpbRatio_mul_priceSum hXmpb
          (Finset.sdiff_subset.trans hSsub)]
        exact I.bundleDisutility_sdiff_singleton_le_exclMinDisutility hjS
  have hN0_excl_le : ∀ i ∉ NH, priceExclMin p (X.bundle i) ≤ ρ := by
    intro i hiNot
    by_cases hcard1 : (X.bundle i).card ≤ 1
    · obtain ⟨j, hj⟩ := hXne i
      have h1 : (X.bundle i).card = 1 := le_antisymm hcard1 (Finset.card_pos.2 ⟨j, hj⟩)
      obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h1
      rw [hx, priceExclMin_singleton]; linarith
    · have hpNotK : p (topChore i) ≠ k := fun hpk ↦
        hiNot (Finset.mem_filter.2 ⟨Finset.mem_univ i, hpk, by omega⟩)
      have hp1_top : p (topChore i) = 1 := (hp1k (topChore i)).resolve_right hpNotK
      have hall1 : ∀ c ∈ X.bundle i, p c = 1 := fun c hc ↦ by
        rcases hp1k c with h1 | hk'
        · exact h1
        · linarith [htop_pmax i c hc]
      obtain ⟨j, hj, hjEq⟩ := exists_eq_priceExclMin p (hXne i)
      have hEq : priceExclMin p (X.bundle i) = priceExclMax p (X.bundle i) := by
        obtain ⟨jM, hjM, hjMEq⟩ := exists_eq_priceExclMax p (hXne i)
        rw [← hjEq, ← hjMEq, priceSum_sdiff_singleton_eq p hj, priceSum_sdiff_singleton_eq p hjM,
          hall1 j hj, hall1 jM hjM]
      rw [hEq]; exact hpef1_le_ρ i
  have hNH_excl_le : ∀ i ∈ NH, priceExclMin p (X.bundle i \ {topChore i}) ≤ ρ - 1 := by
    intro i hi
    obtain ⟨j, hj, hjEq⟩ := exists_eq_priceExclMin p (hNH_S_ne i hi)
    rw [← hjEq, priceSum_sdiff_singleton_eq p hj, hNH_S_p1 i hi j hj, htop_sdiff_eq i]
    linarith [hpef1_le_ρ i]
  have hρ_ineq_ρ : ρ - 1 ≤ (2 - 1 / k - 1) * ρ := by
    have h1 : (ρ - 1) * k ≤ (k - 1) * ρ := by nlinarith
    have h2 : (2 - 1 / k - 1) * ρ * k = (k - 1) * ρ := by field_simp; ring
    have h3 : (ρ - 1) * k ≤ (2 - 1 / k - 1) * ρ * k := by linarith
    exact le_of_mul_le_mul_right h3 hk0
  have hρ_ineq_k : ρ - 1 ≤ (2 - 1 / k - 1) * k := by
    have hEq : (2 - 1 / k - 1) * k = k - 1 := by field_simp; ring
    linarith
  refine ⟨NH, topChore, ?_, fun i hi ↦ (Finset.mem_filter.1 hi).2.1,
    fun i hi j hj ↦ ⟨hNH_S_p1 i hi j hj, (hNH_char i hi).1 j hj⟩,
    fun i hi ↦ (hNH_char i hi).2.1, fun i hi ↦ (hNH_char i hi).2.2, ?_⟩
  · rw [I.isWeaklyEFXFriendlyWith_iff]
    refine ⟨hXcomp, hXne, fun i ↦ ⟨htop_mem i, fun j hj ↦ ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← I.mpbRatio_mul_price_eq_of_mem hXmpb hj,
        ← I.mpbRatio_mul_price_eq_of_mem hXmpb (htop_mem i)]
      exact mul_le_mul_of_nonneg_left (htop_pmax i j hj) (I.mpbRatio_pos hp_pos i).le
    · intro i hi
      obtain ⟨c₀, hc₀⟩ := hNH_S_ne i hi
      refine ⟨c₀, hc₀, (I.isLowestChore_iff).2 fun c ↦ ?_⟩
      rw [(hNH_char i hi).1 c₀ hc₀]
      rcases hbiv' i c with h1 | hk' <;> linarith
    · intro i hiNot h _
      have hα_pos := (I.mpbRatio_pos hp_pos i).le
      rw [hmpb_excl_eq i Finset.Subset.rfl]
      calc
        I.mpbRatio p i * priceExclMin p (X.bundle i)
            ≤ I.mpbRatio p i * ρ := mul_le_mul_of_nonneg_left (hN0_excl_le i hiNot) hα_pos
        _ ≤ I.mpbRatio p i * ((2 - 1 / k) * priceSum p (X.bundle h)) :=
            mul_le_mul_of_nonneg_left
              ((hρ_le h).trans (le_mul_of_one_le_left (priceSum_nonneg hp_nn _) hlam_gt1.le)) hα_pos
        _ = (2 - 1 / k) * (I.mpbRatio p i * priceSum p (X.bundle h)) := by ring
        _ ≤ (2 - 1 / k) * I.bundleDisutility i (X.bundle h) :=
            mul_le_mul_of_nonneg_left (I.mpbRatio_mul_priceSum_le_bundleDisutility hp_pos i _)
              hlam_nn
    · intro i hiNot h hhNH
      have hα_pos := (I.mpbRatio_pos hp_pos i).le
      have hpk : p (topChore h) = k := (Finset.mem_filter.1 hhNH).2.1
      rw [hmpb_excl_eq i Finset.Subset.rfl]
      calc
        I.mpbRatio p i * priceExclMin p (X.bundle i)
            ≤ I.mpbRatio p i * ρ := mul_le_mul_of_nonneg_left (hN0_excl_le i hiNot) hα_pos
        _ ≤ I.mpbRatio p i * ((2 - 1 / k) * p (topChore h)) :=
            mul_le_mul_of_nonneg_left (by rw [hpk]; nlinarith) hα_pos
        _ = (2 - 1 / k) * (I.mpbRatio p i * p (topChore h)) := by ring
        _ ≤ (2 - 1 / k) * I.disutility i (topChore h) :=
            mul_le_mul_of_nonneg_left (I.mpbRatio_mul_price_le hp_pos i _) hlam_nn
    · intro i hi h _
      have hα_pos := (I.mpbRatio_pos hp_pos i).le
      rw [hmpb_excl_eq i Finset.sdiff_subset]
      calc
        I.mpbRatio p i * priceExclMin p (X.bundle i \ {topChore i})
            ≤ I.mpbRatio p i * (ρ - 1) := mul_le_mul_of_nonneg_left (hNH_excl_le i hi) hα_pos
        _ ≤ I.mpbRatio p i * ((2 - 1 / k - 1) * ρ) :=
            mul_le_mul_of_nonneg_left hρ_ineq_ρ hα_pos
        _ ≤ I.mpbRatio p i * ((2 - 1 / k - 1) * priceSum p (X.bundle h)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hρ_le h) (by linarith)) hα_pos
        _ = (2 - 1 / k - 1) * (I.mpbRatio p i * priceSum p (X.bundle h)) := by ring
        _ ≤ (2 - 1 / k - 1) * I.bundleDisutility i (X.bundle h) :=
            mul_le_mul_of_nonneg_left (I.mpbRatio_mul_priceSum_le_bundleDisutility hp_pos i _)
              (by linarith)
    · intro i hi h hhNH
      have hα_pos := (I.mpbRatio_pos hp_pos i).le
      have hpk : p (topChore h) = k := (Finset.mem_filter.1 hhNH).2.1
      rw [hmpb_excl_eq i Finset.sdiff_subset]
      calc
        I.mpbRatio p i * priceExclMin p (X.bundle i \ {topChore i})
            ≤ I.mpbRatio p i * (ρ - 1) := mul_le_mul_of_nonneg_left (hNH_excl_le i hi) hα_pos
        _ ≤ I.mpbRatio p i * ((2 - 1 / k - 1) * p (topChore h)) :=
            mul_le_mul_of_nonneg_left (by rw [hpk]; exact hρ_ineq_k) hα_pos
        _ = (2 - 1 / k - 1) * (I.mpbRatio p i * p (topChore h)) := by ring
        _ ≤ (2 - 1 / k - 1) * I.disutility i (topChore h) :=
            mul_le_mul_of_nonneg_left (I.mpbRatio_mul_price_le hp_pos i _) (by linarith)
  · intro i hi
    have hα_eq1 : I.mpbRatio p i = 1 := by
      have h1 := I.mpbRatio_mul_price_eq_of_mem hXmpb (htop_mem i)
      rw [(hNH_char i hi).2.1, (Finset.mem_filter.1 hi).2.1] at h1
      exact mul_right_cancel₀ hk0.ne' (by linarith)
    rw [hmpb_excl_eq i Finset.sdiff_subset, hα_eq1, one_mul]
    linarith [hNH_excl_le i hi]

/-- MPB preservation of Algorithm 1 on `{1, k}`-bivalued instances (`main.tex:591`). -/
private theorem algMain_isMPB_bivalued {n m : ℕ} (I : ChoreInstance n m)
    {k : ℝ} (hk : 1 < k) (hbiv : I.IsOneKBivalued k)
    {Y : BundleAllocation n m} {p : Fin m → ℝ} {NH : Finset (Fin n)} {topChore : Fin n → Fin m}
    (hY : I.IsWeaklyEFXFriendlyWith (2 - 1 / k) Y NH topChore)
    (hYmpb : I.IsMPB Y p) (hp1k : ∀ j : Fin m, p j = 1 ∨ p j = k)
    (hNH_pk : ∀ i ∈ NH, p (topChore i) = k)
    (hNH_S : ∀ i ∈ NH, ∀ j ∈ Y.bundle i \ {topChore i}, p j = 1 ∧ I.disutility i j = 1)
    (hNH_α1 : ∀ i ∈ NH, ∀ c : Fin m, 1 ≤ I.disutility i c / p c)
    (hNH_excl : ∀ i ∈ NH, I.exclMinDisutility i (Y.bundle i \ {topChore i}) < k - 1)
    (ord : Fin NH.card ≃ NH) :
    let htop : ∀ i ∈ NH, topChore i ∈ Y.bundle i :=
      fun i _ ↦ (((I.isWeaklyEFXFriendlyWith_iff).1 hY).2.2.1 i).1
    I.IsMPB (I.algMain (2 - 1 / k) Y NH topChore ord htop) p := by
  classical
  intro htop
  have hk0 : 0 < k := by linarith
  have hlam_ge1 : 1 ≤ 2 - 1 / k := by have : 1 / k < 1 := (div_lt_one hk0).2 hk; linarith
  have hlam_pos : 0 < 2 - 1 / k := by linarith
  have hp_pos : ∀ j : Fin m, 0 < p j := ((I.isMPB_iff).1 hYmpb).1
  have hbiv' := ((I.isOneKBivalued_iff).1 hbiv).2
  have hYne : ∀ i : Fin n, (Y.bundle i).Nonempty := ((I.isWeaklyEFXFriendlyWith_iff).1 hY).2.1
  let H := NH.image topChore
  let hcard := card_image_topChore htop
  let X := I.phase2State (2 - 1 / k) Y NH topChore ord htop
  have hH_pk : ∀ c ∈ H, p c = k := by
    intro c hc; obtain ⟨a, haNH, rfl⟩ := Finset.mem_image.1 hc; exact hNH_pk a haNH
  have hH_mpb : ∀ i ∈ NH, ∀ c ∈ H, I.disutility i c = k ∧
      ∀ j : Fin m, I.disutility i c / p c ≤ I.disutility i j / p j := by
    intro i hi c hc
    have hpc := hH_pk c hc
    have hle1 : 1 ≤ I.disutility i c / p c := hNH_α1 i hi c
    have hdk : I.disutility i c = k := by
      rcases hbiv' i c with h1 | hk'
      · rw [h1, hpc] at hle1
        have : 1 / k < 1 := (div_lt_one hk0).2 hk; linarith
      · exact hk'
    refine ⟨hdk, fun j ↦ ?_⟩
    rw [hdk, hpc, div_self hk0.ne']
    exact hNH_α1 i hi j
  suffices h : ∀ step ≤ NH.card, I.IsMPB (X step) p ∧ ∀ h' : Fin n, ((X step).bundle h').Nonempty by
    rw [I.algMain_eq_phase2State]
    exact (h NH.card (le_refl _)).1
  intro step hstep
  induction step with
  | zero =>
    have hX0 : X 0 = I.phase1Alloc Y NH topChore ord htop :=
      I.phase2State_zero (2 - 1 / k) Y NH topChore ord htop
    rw [hX0]
    refine ⟨(I.isMPB_iff).2 ⟨hp_pos, fun i j hj c ↦ ?_⟩, fun i ↦ ?_⟩
    · by_cases hi : i ∈ NH
      · let t := ord.symm ⟨i, hi⟩
        have ht : (ord t).1 = i := congrArg Subtype.val (ord.apply_symm_apply ⟨i, hi⟩)
        rw [← ht, I.phase1Alloc_bundle_ord htop t] at hj
        rcases Finset.mem_insert.1 hj with rfl | hjS
        · exact (hH_mpb i hi _ (I.phase1Pick_mem NH H ord hcard t)).2 c
        · exact ((I.isMPB_iff).1 hYmpb).2 i j (Finset.mem_sdiff.1 (ht ▸ hjS)).1 c
      · rw [I.phase1Alloc_bundle_notMem htop hi] at hj
        exact ((I.isMPB_iff).1 hYmpb).2 i j hj c
    · by_cases hi : i ∈ NH
      · let t := ord.symm ⟨i, hi⟩
        have ht : (ord t).1 = i := congrArg Subtype.val (ord.apply_symm_apply ⟨i, hi⟩)
        rw [← ht, I.phase1Alloc_bundle_ord htop t]
        exact ⟨_, Finset.mem_insert_self _ _⟩
      · rw [I.phase1Alloc_bundle_notMem htop hi]
        exact hYne i
  | succ step ih =>
    obtain ⟨hmpb_prev, hne_prev⟩ := ih (by omega)
    have hlt : step < NH.card := by omega
    let t : Fin NH.card := ⟨step, hlt⟩
    let i : Fin n := (ord t).1
    let ji : Fin m := I.phase1Pick NH H ord hcard t
    let Si : Finset (Fin m) := Y.bundle i \ {topChore i}
    have hXi_eq : (X step).bundle i = insert ji Si :=
      I.phase2State_weak_tail hlam_ge1 hY ord (by omega) t (le_refl step)
    have hji_mem_H : ji ∈ H := I.phase1Pick_mem NH H ord hcard t
    have hji_mem_Xi : ji ∈ (X step).bundle i := hXi_eq ▸ Finset.mem_insert_self _ _
    have hXsucc : X (step + 1) = I.phase2Step (2 - 1 / k) NH H ord hcard (X step) t :=
      I.phase2State_succ (2 - 1 / k) Y NH topChore ord htop hlt
    by_cases hiEFX : I.IsLambdaEFXFor (2 - 1 / k) (X step) i
    · have hEq : X (step + 1) = X step := by rw [hXsucc, I.phase2Step_of_isLambdaEFXFor hiEFX]
      rw [hEq]; exact ⟨hmpb_prev, hne_prev⟩
    · let l : Fin n := I.mostEnvied (X step) i
      have hlam0 : 0 ≤ 2 - 1 / k := by linarith
      have hiEFX' := hiEFX
      rw [I.isLambdaEFXFor_iff_exclMin hlam0] at hiEFX'
      push Not at hiEFX'
      obtain ⟨q, hq⟩ := hiEFX'
      have hlt_l : (2 - 1 / k) * I.bundleDisutility i ((X step).bundle l) <
          I.exclMinDisutility i ((X step).bundle i) :=
        lt_of_le_of_lt
          (mul_le_mul_of_nonneg_left (I.bundleDisutility_mostEnvied_le (X step) i q) hlam0) hq
      have hil : i ≠ l := by
        intro hEq
        rw [← hEq] at hlt_l
        have h1 := I.exclMinDisutility_le_bundleDisutility i ((X step).bundle i)
        have h2 := le_mul_of_one_le_left (I.bundleDisutility_nonneg i ((X step).bundle i)) hlam_ge1
        linarith
      have hSwap : X (step + 1) = choreSwap (X step) i l ji hji_mem_Xi hil := by
        rw [hXsucc, I.phase2Step_of_not_isLambdaEFXFor hiEFX hji_mem_Xi hil]
      have hSi_ne : Si.Nonempty := by
        obtain ⟨c0, hc0, _⟩ := ((I.isWeaklyEFXFriendlyWith_iff).1 hY).2.2.2.1 i (ord t).2
        exact ⟨c0, hc0⟩
      have hji_not_Si : ji ∉ Si := I.phase1Pick_notMem_sdiff htop t t
      have hXi_excl : I.exclMinDisutility i ((X step).bundle i) =
          I.exclMinDisutility i Si + k := by
        obtain ⟨c0, hc0⟩ := hSi_ne
        have hmin : ∀ c ∈ Si ∪ {ji}, I.disutility i c0 ≤ I.disutility i c := by
          intro c hc
          rw [(hNH_S i (ord t).2 c0 hc0).2]
          rcases hbiv' i c with h1 | hk' <;> linarith
        have hEqU : (X step).bundle i = Si ∪ {ji} := by rw [hXi_eq, Finset.union_singleton]
        rw [hEqU, I.exclMinDisutility_union_of_min_in_left
          (Finset.disjoint_singleton_right.2 hji_not_Si) hc0 hmin,
          I.bundleDisutility_singleton, (hH_mpb i (ord t).2 ji hji_mem_H).1]
      have hdi_Xl_lt_k : I.bundleDisutility i ((X step).bundle l) < k := by
        have hmul_k : (2 - 1 / k) * k = 2 * k - 1 := by field_simp
        have hlt_2k1 : I.exclMinDisutility i ((X step).bundle i) < (2 - 1 / k) * k := by
          rw [hXi_excl, hmul_k]; linarith [hNH_excl i (ord t).2]
        exact lt_of_mul_lt_mul_left (hlt_l.trans hlt_2k1) hlam0
      have hXl_mpb_i : ∀ c ∈ (X step).bundle l, p c = 1 ∧ I.disutility i c = 1 := by
        intro c hc
        have hle_sum : I.disutility i c ≤ I.bundleDisutility i ((X step).bundle l) := by
          rw [← I.bundleDisutility_singleton]
          exact I.bundleDisutility_mono i (Finset.singleton_subset_iff.2 hc)
        have hdc1 : I.disutility i c = 1 := by
          rcases hbiv' i c with h1 | hk'
          · exact h1
          · linarith
        have hpc1 : p c = 1 := by
          rcases hp1k c with h1 | hk'
          · exact h1
          · have h1 := hNH_α1 i (ord t).2 c
            rw [hdc1, hk'] at h1
            have : 1 / k < 1 := (div_lt_one hk0).2 hk
            linarith
        exact ⟨hpc1, hdc1⟩
      -- `l` owns a price-1 chore, so `α_l ≥ 1`, hence `ji` (`p ji = k`) is in `MPB_l(p)`!
      have hl_mpb_ji : ∀ c : Fin m, I.disutility l ji / p ji ≤ I.disutility l c / p c := by
        obtain ⟨c0, hc0⟩ := hne_prev l
        have hc0_p1 : p c0 = 1 := (hXl_mpb_i c0 hc0).1
        have h1 : ∀ c : Fin m, 1 ≤ I.disutility l c / p c := fun c ↦ by
          have hmpb_l := ((I.isMPB_iff).1 hmpb_prev).2 l c0 hc0 c
          rw [hc0_p1, div_one] at hmpb_l
          have hdc0_ge1 : 1 ≤ I.disutility l c0 := by rcases hbiv' l c0 with h | h <;> linarith
          exact hdc0_ge1.trans hmpb_l
        have hji_pk : p ji = k := hH_pk ji hji_mem_H
        have hji_le1 : I.disutility l ji / p ji ≤ 1 := by
          rw [hji_pk]
          rcases hbiv' l ji with hd1 | hdk
          · rw [hd1]; exact ((div_lt_one hk0).2 hk).le
          · rw [hdk, div_self hk0.ne']
        exact fun c ↦ hji_le1.trans (h1 c)
      rw [hSwap]
      refine ⟨(I.isMPB_iff).2 ⟨hp_pos, fun h c hc c' ↦ ?_⟩, fun h ↦ ?_⟩
      · by_cases hhi : h = i
        · subst hhi
          rw [choreSwap_bundle_left_eq_union] at hc
          rcases Finset.mem_union.1 hc with hcS | hcL
          · exact ((I.isMPB_iff).1 hmpb_prev).2 i c (Finset.mem_sdiff.1 hcS).1 c'
          · obtain ⟨hpc1, hdc1⟩ := hXl_mpb_i c hcL
            rw [hdc1, hpc1, div_one]
            exact hNH_α1 i (ord t).2 c'
        · by_cases hhl : h = l
          · subst hhl
            rw [choreSwap_bundle_right, Finset.mem_singleton] at hc
            subst hc; exact hl_mpb_ji c'
          · rw [choreSwap_bundle_other _ _ _ _ hhi hhl] at hc
            exact ((I.isMPB_iff).1 hmpb_prev).2 h c hc c'
      · by_cases hhi : h = i
        · subst hhi
          rw [choreSwap_bundle_left_eq_union]
          exact (hne_prev l).mono Finset.subset_union_right
        · by_cases hhl : h = l
          · subst hhl; rw [choreSwap_bundle_right]; exact ⟨ji, Finset.mem_singleton_self ji⟩
          · rw [choreSwap_bundle_other _ _ _ _ hhi hhl]; exact hne_prev h

/-- **Theorem 6 (`thm:bivalued`, `main.tex:554-556`, Wu–Zhang–Zhou 2025)**: For any
`{1, k}`-bivalued chore division instance (`1 ≤ k`, `0 < n`), a complete `(2 - 1/k)`-EFX and
`fPO` (hence `PO`) allocation always exists. -/
theorem ChoreInstance.exists_bivalued_efx_po {n m : ℕ} (I : ChoreInstance n m)
    (hn : 0 < n) {k : ℝ} (hk : 1 ≤ k) (hbiv : I.IsOneKBivalued k) :
    ∃ X : BundleAllocation n m,
      X.IsComplete ∧ I.IsLambdaEFX (2 - 1 / k) X ∧ I.IsFPO X ∧ I.IsPO X := by
  classical
  have hk0 : 0 < k := by linarith
  have hlam_ge1 : 1 ≤ 2 - 1 / k := by
    have : 1 / k ≤ 1 := (div_le_one hk0).2 hk
    linarith
  have hlam_nn : 0 ≤ 2 - 1 / k := by linarith
  obtain ⟨X, p, hXcomp, hXmpb, hXpef1, hp1k⟩ := I.exists_bivalued_mpb_pef1 hn hk hbiv
  by_cases hEFX : I.IsLambdaEFX (2 - 1 / k) X
  · have hFPO : I.IsFPO X := I.first_welfare_theorem_integral hXcomp hXmpb
    exact ⟨X, hXcomp, hEFX, hFPO, I.isPO_of_isFPO hFPO⟩
  · have hk_gt : 1 < k := by
      rcases eq_or_lt_of_le hk with rfl | hgt
      · exfalso
        have hpef1' : IsAlphaPEFX p 1 X := by
          rw [isAlphaPEFX_iff_priceExclMin (fun j ↦ ((I.isMPB_iff).1 hXmpb).1 j |>.le) zero_le_one]
          intro i h
          have hp_eq1 : ∀ j : Fin m, p j = 1 := fun j ↦ (hp1k j).elim id id
          have hEq : priceExclMin p (X.bundle i) = priceExclMax p (X.bundle i) := by
            rcases (X.bundle i).eq_empty_or_nonempty with hEmp | hNe
            · simp [hEmp]
            · obtain ⟨j1, hj1, hj1Eq⟩ := exists_eq_priceExclMin p hNe
              obtain ⟨j2, hj2, hj2Eq⟩ := exists_eq_priceExclMax p hNe
              rw [← hj1Eq, ← hj2Eq, priceSum_sdiff_singleton_eq p hj1,
                priceSum_sdiff_singleton_eq p hj2, hp_eq1 j1, hp_eq1 j2]
          rw [one_mul, hEq]
          exact (isPEF1_iff_priceExclMax (fun j ↦ ((I.isMPB_iff).1 hXmpb).1 j |>.le)).1 hXpef1 i h
        have h1efx := (I.mpb_pefx_implies_efx_fpo zero_le_one hXcomp hXmpb hpef1').1
        have h21 : (2 - 1 / (1 : ℝ)) = 1 := by norm_num
        rw [h21] at hEFX
        exact hEFX h1efx
      · exact hgt
    have hnm : n ≤ m := by
      by_contra hlt
      have hex_emp : ∃ h : Fin n, X.bundle h = ∅ := by
        by_contra hall
        push Not at hall
        have hsum : n ≤ m := by
          have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n)) X.bundle :=
            fun a _ b _ hab ↦ X.pairwiseDisjoint hab
          calc n = ∑ _i : Fin n, 1 := by simp
            _ ≤ ∑ i : Fin n, (X.bundle i).card :=
                Finset.sum_le_sum fun i _ ↦ Finset.card_pos.2 (hall i)
            _ = (Finset.univ.biUnion X.bundle).card := (Finset.card_biUnion hdisj).symm
            _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
            _ = m := Fintype.card_fin m
        omega
      obtain ⟨h0, hh0⟩ := hex_emp
      have hcard1 : ∀ i : Fin n, (X.bundle i).card ≤ 1 := by
        intro i
        have hp_pos := ((I.isMPB_iff).1 hXmpb).1
        have hle := (isPEF1_iff_priceExclMax (fun j ↦ (hp_pos j).le)).1 hXpef1 i h0
        rw [hh0, priceSum_empty] at hle
        by_contra hgt1
        obtain ⟨j1, hj1, hj1Eq⟩ :=
          exists_eq_priceExclMax p (Finset.card_pos.1 (by omega : 0 < (X.bundle i).card))
        have hne_diff : (X.bundle i \ {j1}).Nonempty := by
          refine Finset.card_pos.1 ?_
          rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hj1),
            Finset.card_singleton]
          omega
        obtain ⟨j2, hj2⟩ := hne_diff
        have hpos : 0 < priceSum p (X.bundle i \ {j1}) := by
          rw [priceSum_eq_sum]
          exact Finset.sum_pos (fun c _ ↦ hp_pos c) ⟨j2, hj2⟩
        linarith
      exact hEFX ((I.isLambdaEFX_iff).2 fun i ↦ I.isLambdaEFXFor_of_card_le_one hlam_nn (hcard1 i))
    obtain ⟨NH, topChore, hWeak, hNH_pk, hNH_S, _, hNH_α1, hNH_excl⟩ :=
      I.bivalued_pef1_is_weakly_efx_friendly hk_gt hbiv hnm hXcomp hXmpb hXpef1 hp1k hEFX
    obtain ⟨ord⟩ : Nonempty (Fin NH.card ≃ NH) :=
      ⟨(Fintype.equivFinOfCardEq (Fintype.card_coe NH)).symm⟩
    let htop : ∀ i ∈ NH, topChore i ∈ X.bundle i :=
      fun i _ ↦ (((I.isWeaklyEFXFriendlyWith_iff).1 hWeak).2.2.1 i).1
    let X' := I.algMain (2 - 1 / k) X NH topChore ord htop
    have hres := I.strong_framework_theorem hlam_ge1 hWeak ord
    have hmpb' : I.IsMPB X' p :=
      algMain_isMPB_bivalued I hk_gt hbiv hWeak hXmpb hp1k hNH_pk hNH_S hNH_α1 hNH_excl ord
    have hFPO' : I.IsFPO X' := I.first_welfare_theorem_integral hres.1 hmpb'
    exact ⟨X', hres.1, hres.2, hFPO', I.isPO_of_isFPO hFPO'⟩

/-- General `{a, b}`-bivalued corollary of **Theorem 6 (`thm:bivalued`, `main.tex:550,554-556`)**:
for any `{a, b}`-bivalued chore instance (`0 < a`, `0 < b`, `0 < n`), letting
`k = max (b / a) (a / b)`, there exists a complete `(2 - 1/k)`-EFX and `fPO` (hence `PO`)
allocation. -/
theorem ChoreInstance.exists_bivalued_efx_po_general {n m : ℕ} (I : ChoreInstance n m)
    (hn : 0 < n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hbiv : ∀ (i : Fin n) (j : Fin m), I.disutility i j = a ∨ I.disutility i j = b) :
    let k : ℝ := max (b / a) (a / b)
    ∃ X : BundleAllocation n m,
      X.IsComplete ∧ I.IsLambdaEFX (2 - 1 / k) X ∧ I.IsFPO X ∧ I.IsPO X := by
  intro k
  let s : ℝ := min a b
  have hs_pos : 0 < s := lt_min ha hb
  have hk_eq : k = max a b / s := by
    dsimp only [k, s]
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, max_eq_right hab, max_eq_left]
      have h1 : a / b ≤ 1 := (div_le_one hb).2 hab
      have h2 : 1 ≤ b / a := (one_le_div ha).2 hab
      linarith
    · rw [min_eq_right hba, max_eq_left hba, max_eq_right]
      have h1 : b / a ≤ 1 := (div_le_one ha).2 hba
      have h2 : 1 ≤ a / b := (one_le_div hb).2 hba
      linarith
  have hk_ge1 : 1 ≤ k := by
    rw [hk_eq]
    exact (one_le_div hs_pos).2 (le_trans (min_le_left a b) (le_max_left a b))
  let I' : ChoreInstance n m :=
    ⟨fun i j ↦ I.disutility i j / s, fun i j ↦ div_pos (I.disutility_pos i j) hs_pos⟩
  have hbiv' : I'.IsOneKBivalued k := by
    rw [I'.isOneKBivalued_iff]
    refine ⟨hk_ge1, fun i j ↦ ?_⟩
    rcases hbiv i j with hEq | hEq <;> dsimp only [I']
    · rcases le_total a b with hab | hba
      · left; rw [hEq]; dsimp only [s]; rw [min_eq_left hab, div_self ha.ne']
      · right; rw [hEq, hk_eq]; dsimp only [s]; rw [max_eq_left hba]
    · rcases le_total a b with hab | hba
      · right; rw [hEq, hk_eq]; dsimp only [s]; rw [max_eq_right hab]
      · left; rw [hEq]; dsimp only [s]; rw [min_eq_right hba, div_self hb.ne']
  obtain ⟨X, hcomp, hefx', hfpo', _⟩ := I'.exists_bivalued_efx_po hn hk_ge1 hbiv'
  have hbundle_scale : ∀ (i : Fin n) (S : Finset (Fin m)),
      I'.bundleDisutility i S = I.bundleDisutility i S / s := fun i S ↦ by
    rw [I'.bundleDisutility_eq_sum, I.bundleDisutility_eq_sum, Finset.sum_div]
  have hfrac_scale : ∀ (x : Fin n → Fin m → ℝ) (i : Fin n),
      I'.fracDisutility x i = I.fracDisutility x i / s := fun x i ↦ by
    rw [I'.fracDisutility_eq_sum, I.fracDisutility_eq_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [I']; ring
  have hefx : I.IsLambdaEFX (2 - 1 / k) X := by
    rw [I.isLambdaEFX_iff]
    intro i
    rw [I.isLambdaEFXFor_iff]
    intro h j hj
    have h1 := (I'.isLambdaEFXFor_iff).1 ((I'.isLambdaEFX_iff).1 hefx' i) h j hj
    rw [hbundle_scale, hbundle_scale, ← mul_div_assoc] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 hs_pos.le
    rwa [div_mul_cancel₀ _ hs_pos.ne', div_mul_cancel₀ _ hs_pos.ne'] at h2
  have hfpo : I.IsFPO X := by
    rw [I.isFPO_iff]
    refine ⟨hcomp, (I.isFPOFrac_iff).2 ⟨isFractionalAllocation_toFractional hcomp, ?_⟩⟩
    rintro ⟨y, hy, hle, i, hlt⟩
    have hfpoFrac' := ((I'.isFPOFrac_iff).1 ((I'.isFPO_iff).1 hfpo').2).2
    refine hfpoFrac' ⟨y, hy, fun h ↦ ?_, i, ?_⟩
    · rw [hfrac_scale, hfrac_scale]
      exact div_le_div_of_nonneg_right (hle h) hs_pos.le
    · rw [hfrac_scale, hfrac_scale]
      exact div_lt_div_of_pos_right hlt hs_pos
  exact ⟨X, hcomp, hefx, hfpo, I.isPO_of_isFPO hfpo⟩

end Papers.arxiv_2507_19461
