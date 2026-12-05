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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Framework for Approximate-EFX Allocations of Chores

This module formalizes Section 3 of Garg and Murhekar, *"Existence of 2-EFX Allocations of
Chores"* (`arXiv:2507.19461`):

* **Algorithm 1 (`alg:main`, `main.tex:307-333`)**: `phase1Alloc` (round-robin reallocation of
  the high-disutility chore set `H` among agents in `N_H`) and `phase2State` / `algMain`
  (ordered chore swaps eliminating `λ`-EFX-envy in at most `2n` iterations).
* **Lemma 2 (`lem:invariants`, `main.tex:342-430`)**: `phase2_invariants`, proving invariants
  (i)–(iii) for every iteration of Phase 2 on a `λ`-EFX-friendly input (`λ ≥ 1`).
* **Theorem 2 (`thm:framework`, `main.tex:433-438`)**: `framework_theorem`, showing that
  Algorithm 1 returns a complete `λ`-EFX allocation on any `λ`-EFX-friendly input.
* **Theorem 3 (`thm:strong`, `main.tex:454-459`)**: `strong_framework_theorem`, showing that
  Algorithm 1 returns a complete `λ`-EFX allocation on any weakly `λ`-EFX-friendly input,
  derived from a unified ordered prefix-minimum version `ordered_weak_framework_theorem` that
  also covers the `m ≤ 2n` application (`thm:small`) and tracks singleton-bundle preservation.
-/

public section

namespace Papers.arxiv_2507_19461

open Cslib.GameTheory.FairDivision.Indivisible

namespace ChoreInstance

variable {n m : ℕ} (I : ChoreInstance n m)

/-! ### Phase 1: Round-robin re-allocation of `H` -/

/-- Canonical lowest-disutility chore for agent `i` in a nonempty set `rem`, breaking ties by
smallest chore index. -/
noncomputable def bestChore (i : Fin n) (rem : Finset (Fin m)) (hrem : rem.Nonempty) : Fin m :=
  let minD := (rem.image (I.disutility i)).min' (hrem.image _)
  (rem.filter fun j ↦ I.disutility i j = minD).min' <| by
    obtain ⟨j, hj, hjd⟩ := Finset.mem_image.1 ((rem.image (I.disutility i)).min'_mem (hrem.image _))
    exact ⟨j, Finset.mem_filter.2 ⟨hj, hjd⟩⟩

private theorem bestChore_spec (i : Fin n) (rem : Finset (Fin m)) (hrem : rem.Nonempty) :
    I.bestChore i rem hrem ∈ rem ∧
      I.disutility i (I.bestChore i rem hrem) =
        (rem.image (I.disutility i)).min' (hrem.image _) := by
  let minD := (rem.image (I.disutility i)).min' (hrem.image _)
  have hne : (rem.filter fun j ↦ I.disutility i j = minD).Nonempty := by
    obtain ⟨j, hj, hjd⟩ := Finset.mem_image.1 ((rem.image (I.disutility i)).min'_mem (hrem.image _))
    exact ⟨j, Finset.mem_filter.2 ⟨hj, hjd⟩⟩
  exact Finset.mem_filter.1 ((rem.filter fun j ↦ I.disutility i j = minD).min'_mem hne)

theorem bestChore_mem (i : Fin n) (rem : Finset (Fin m)) (hrem : rem.Nonempty) :
    I.bestChore i rem hrem ∈ rem :=
  (I.bestChore_spec i rem hrem).1

theorem bestChore_le (i : Fin n) {rem : Finset (Fin m)} (hrem : rem.Nonempty)
    {j : Fin m} (hj : j ∈ rem) :
    I.disutility i (I.bestChore i rem hrem) ≤ I.disutility i j := by
  rw [(I.bestChore_spec i rem hrem).2]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hj)

/-- Remaining chores in `H` after `t` round-robin picks of Phase 1 of Algorithm 1
(`main.tex:319-323`). -/
noncomputable def phase1Rem (NH : Finset (Fin n)) (H : Finset (Fin m))
    (ord : Fin NH.card ≃ NH) : ℕ → Finset (Fin m)
  | 0 => H
  | t + 1 =>
    if ht : t < NH.card then
      if hne : (phase1Rem NH H ord t).Nonempty then
        phase1Rem NH H ord t \ {I.bestChore (ord ⟨t, ht⟩).1 (phase1Rem NH H ord t) hne}
      else ∅
    else ∅

theorem phase1Rem_zero (NH : Finset (Fin n)) (H : Finset (Fin m)) (ord : Fin NH.card ≃ NH) :
    I.phase1Rem NH H ord 0 = H := by rfl

private theorem card_phase1Rem (NH : Finset (Fin n)) (H : Finset (Fin m))
    (ord : Fin NH.card ≃ NH) (hcard : H.card = NH.card) :
    ∀ t ≤ NH.card, (I.phase1Rem NH H ord t).card = NH.card - t
  | 0, _ => by simpa [phase1Rem] using hcard
  | t + 1, ht => by
    have ih := card_phase1Rem NH H ord hcard t (by omega)
    have hlt : t < NH.card := by omega
    have hne : (I.phase1Rem NH H ord t).Nonempty := Finset.card_pos.1 (by omega)
    rw [phase1Rem, dite_eq_left hlt, dite_eq_left hne]
    have hmem := I.bestChore_mem (ord ⟨t, hlt⟩).1 (I.phase1Rem NH H ord t) hne
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hmem), Finset.card_singleton, ih]
    omega

private theorem phase1Rem_antitone (NH : Finset (Fin n)) (H : Finset (Fin m))
    (ord : Fin NH.card ≃ NH) :
    ∀ {s t : ℕ}, s ≤ t → t ≤ NH.card → I.phase1Rem NH H ord t ⊆ I.phase1Rem NH H ord s := by
  intro s t hst ht
  induction hst with
  | refl => exact Finset.Subset.rfl
  | step hle ih =>
    rename_i k
    have hlt : k < NH.card := by omega
    have ih' := ih (by omega)
    rw [phase1Rem, dite_eq_left hlt]
    split_ifs
    · exact Finset.sdiff_subset.trans ih'
    · exact Finset.empty_subset _

theorem phase1Rem_nonempty (NH : Finset (Fin n)) (H : Finset (Fin m))
    (ord : Fin NH.card ≃ NH) (hcard : H.card = NH.card) (t : Fin NH.card) :
    (I.phase1Rem NH H ord t.val).Nonempty :=
  Finset.card_pos.1 (by have := I.card_phase1Rem NH H ord hcard t.val t.isLt.le; omega)

/-- The chore `j_t ∈ H` picked by agent `ord t` in Phase 1 of Algorithm 1
(`main.tex:320-323`). -/
noncomputable def phase1Pick (NH : Finset (Fin n)) (H : Finset (Fin m))
    (ord : Fin NH.card ≃ NH) (hcard : H.card = NH.card) (t : Fin NH.card) : Fin m :=
  I.bestChore (ord t).1 (I.phase1Rem NH H ord t.val) (I.phase1Rem_nonempty NH H ord hcard t)

theorem phase1Pick_mem_rem_of_le (NH : Finset (Fin n)) (H : Finset (Fin m))
    (ord : Fin NH.card ≃ NH) (hcard : H.card = NH.card) {s t : Fin NH.card} (hst : s ≤ t) :
    I.phase1Pick NH H ord hcard t ∈ I.phase1Rem NH H ord s.val :=
  I.phase1Rem_antitone NH H ord hst t.isLt.le
    (I.bestChore_mem _ _ (I.phase1Rem_nonempty NH H ord hcard t))

theorem phase1Pick_mem (NH : Finset (Fin n)) (H : Finset (Fin m))
    (ord : Fin NH.card ≃ NH) (hcard : H.card = NH.card) (t : Fin NH.card) :
    I.phase1Pick NH H ord hcard t ∈ H := by
  have hsub := I.phase1Rem_antitone NH H ord (Nat.zero_le t.val) t.isLt.le
  rw [phase1Rem_zero] at hsub
  exact hsub (I.bestChore_mem _ _ (I.phase1Rem_nonempty NH H ord hcard t))

theorem phase1Pick_injective (NH : Finset (Fin n)) (H : Finset (Fin m))
    (ord : Fin NH.card ≃ NH) (hcard : H.card = NH.card) :
    Function.Injective (I.phase1Pick NH H ord hcard) := by
  have hlt_ne {a b : Fin NH.card} (hab : a < b)
      (heq : I.phase1Pick NH H ord hcard a = I.phase1Pick NH H ord hcard b) : False := by
    have hmem : I.phase1Pick NH H ord hcard b ∈ I.phase1Rem NH H ord (a.val + 1) :=
      I.phase1Rem_antitone NH H ord hab b.isLt.le
        (I.bestChore_mem _ _ (I.phase1Rem_nonempty NH H ord hcard b))
    rw [phase1Rem, dite_eq_left a.isLt,
      dite_eq_left (I.phase1Rem_nonempty NH H ord hcard a)] at hmem
    exact (Finset.mem_sdiff.1 hmem).2 (Finset.mem_singleton.2 heq.symm)
  intro a b hab
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact (hlt_ne hlt hab).elim
  · rfl
  · exact (hlt_ne hgt hab.symm).elim

theorem phase1Pick_le_of_le (NH : Finset (Fin n)) (H : Finset (Fin m))
    (ord : Fin NH.card ≃ NH) (hcard : H.card = NH.card) {s t : Fin NH.card} (hst : s ≤ t) :
    I.disutility (ord s).1 (I.phase1Pick NH H ord hcard s) ≤
      I.disutility (ord s).1 (I.phase1Pick NH H ord hcard t) :=
  I.bestChore_le (ord s).1 (I.phase1Rem_nonempty NH H ord hcard s)
    (I.phase1Pick_mem_rem_of_le NH H ord hcard hst)

theorem image_phase1Pick_eq (NH : Finset (Fin n)) (H : Finset (Fin m))
    (ord : Fin NH.card ≃ NH) (hcard : H.card = NH.card) :
    Finset.univ.image (I.phase1Pick NH H ord hcard) = H := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro c hc
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hc
    exact I.phase1Pick_mem NH H ord hcard t
  · rw [Finset.card_image_of_injective _ (I.phase1Pick_injective NH H ord hcard),
      Finset.card_univ, Fintype.card_fin, hcard]

/-- Cardinality of `H = NH.image topChore` equals `NH.card` when `topChore i ∈ Y.bundle i`. -/
theorem card_image_topChore {Y : BundleAllocation n m} {NH : Finset (Fin n)}
    {topChore : Fin n → Fin m} (htop : ∀ i ∈ NH, topChore i ∈ Y.bundle i) :
    (NH.image topChore).card = NH.card := by
  refine Finset.card_image_of_injOn fun a ha b hb hab ↦ ?_
  exact Y.eq_of_mem_bundle (htop a ha) (hab ▸ htop b hb)

/-- The allocation `X^0` produced by Phase 1 of Algorithm 1 (`main.tex:318-323`): agents in `N_0`
keep `Y_i`, while each agent `ord t ∈ N_H` receives `(Y_{ord t} \ {topChore (ord t)}) ∪ {j_t}`. -/
noncomputable def phase1Alloc (Y : BundleAllocation n m) (NH : Finset (Fin n))
    (topChore : Fin n → Fin m) (ord : Fin NH.card ≃ NH)
    (htop : ∀ i ∈ NH, topChore i ∈ Y.bundle i) : BundleAllocation n m where
  bundle k :=
    if hk : k ∈ NH then
      insert (I.phase1Pick NH (NH.image topChore) ord (card_image_topChore htop)
        (ord.symm ⟨k, hk⟩)) (Y.bundle k \ {topChore k})
    else Y.bundle k
  pairwiseDisjoint a b hab := by
    dsimp only
    have hH_disj : ∀ (k : Fin n) (c : Fin m), c ∈ NH.image topChore →
        c ∉ (if k ∈ NH then Y.bundle k \ {topChore k} else Y.bundle k) := by
      intro k c hc
      obtain ⟨h, hhNH, rfl⟩ := Finset.mem_image.1 hc
      split_ifs with hk
      · intro hmem
        obtain ⟨hm1, hm2⟩ := Finset.mem_sdiff.1 hmem
        have hkh : k = h := Y.eq_of_mem_bundle hm1 (htop h hhNH)
        exact Finset.notMem_singleton.1 hm2 (congrArg topChore hkh.symm)
      · intro hmem
        have hkh : k = h := Y.eq_of_mem_bundle hmem (htop h hhNH)
        exact hk (hkh ▸ hhNH)
    have hcard := card_image_topChore htop
    by_cases ha : a ∈ NH <;> by_cases hb : b ∈ NH
    · rw [dite_eq_left ha, dite_eq_left hb]
      refine Finset.disjoint_insert_left.2 ⟨?_, Finset.disjoint_insert_right.2 ⟨?_, ?_⟩⟩
      · intro hmem
        rcases Finset.mem_insert.1 hmem with hEq | hIn
        · have htEq := I.phase1Pick_injective NH _ ord hcard hEq
          have hsub : (⟨a, ha⟩ : NH) = ⟨b, hb⟩ := ord.symm.injective htEq
          exact hab (congrArg Subtype.val hsub)
        · have hnot := hH_disj b _ (I.phase1Pick_mem NH _ ord hcard (ord.symm ⟨a, ha⟩))
          rw [ite_eq_left hb] at hnot
          exact hnot hIn
      · have hnot := hH_disj a _ (I.phase1Pick_mem NH _ ord hcard (ord.symm ⟨b, hb⟩))
        rw [ite_eq_left ha] at hnot
        exact hnot
      · exact (Y.pairwiseDisjoint hab).mono Finset.sdiff_subset Finset.sdiff_subset
    · rw [dite_eq_left ha, dite_eq_right hb]
      refine Finset.disjoint_insert_left.2
        ⟨?_, (Y.pairwiseDisjoint hab).mono_left Finset.sdiff_subset⟩
      have hnot := hH_disj b _ (I.phase1Pick_mem NH _ ord hcard (ord.symm ⟨a, ha⟩))
      rw [ite_eq_right hb] at hnot
      exact hnot
    · rw [dite_eq_right ha, dite_eq_left hb]
      refine Finset.disjoint_insert_right.2
        ⟨?_, (Y.pairwiseDisjoint hab).mono_right Finset.sdiff_subset⟩
      have hnot := hH_disj a _ (I.phase1Pick_mem NH _ ord hcard (ord.symm ⟨b, hb⟩))
      rw [ite_eq_right ha] at hnot
      exact hnot
    · rw [dite_eq_right ha, dite_eq_right hb]
      exact Y.pairwiseDisjoint hab

theorem phase1Alloc_bundle_notMem {Y : BundleAllocation n m} {NH : Finset (Fin n)}
    {topChore : Fin n → Fin m} {ord : Fin NH.card ≃ NH}
    (htop : ∀ i ∈ NH, topChore i ∈ Y.bundle i) {k : Fin n} (hk : k ∉ NH) :
    (I.phase1Alloc Y NH topChore ord htop).bundle k = Y.bundle k :=
  dite_eq_right hk

theorem phase1Alloc_bundle_ord {Y : BundleAllocation n m} {NH : Finset (Fin n)}
    {topChore : Fin n → Fin m} {ord : Fin NH.card ≃ NH}
    (htop : ∀ i ∈ NH, topChore i ∈ Y.bundle i) (t : Fin NH.card) :
    (I.phase1Alloc Y NH topChore ord htop).bundle (ord t).1 =
      insert (I.phase1Pick NH (NH.image topChore) ord (card_image_topChore htop) t)
        (Y.bundle (ord t).1 \ {topChore (ord t).1}) := by
  change (if hk : (ord t).1 ∈ NH then _ else _) = _
  rw [dite_eq_left (ord t).2]
  have hsymm : ord.symm ⟨(ord t).1, (ord t).2⟩ = t := ord.symm_apply_apply t
  rw [hsymm]

theorem phase1Pick_notMem_sdiff {Y : BundleAllocation n m} {NH : Finset (Fin n)}
    {topChore : Fin n → Fin m} {ord : Fin NH.card ≃ NH}
    (htop : ∀ i ∈ NH, topChore i ∈ Y.bundle i) (s t : Fin NH.card) :
    I.phase1Pick NH (NH.image topChore) ord (card_image_topChore htop) t ∉
      Y.bundle (ord s).1 \ {topChore (ord s).1} := by
  have hmemH := I.phase1Pick_mem NH (NH.image topChore) ord (card_image_topChore htop) t
  obtain ⟨h, hhNH, hEq⟩ := Finset.mem_image.1 hmemH
  intro hIn
  obtain ⟨hInB, hne⟩ := Finset.mem_sdiff.1 hIn
  rw [← hEq] at hInB hne
  have heq_ag : (ord s).1 = h := Y.eq_of_mem_bundle hInB (htop h hhNH)
  exact Finset.notMem_singleton.1 hne (congrArg topChore heq_ag.symm)

theorem isComplete_phase1Alloc {Y : BundleAllocation n m} {NH : Finset (Fin n)}
    {topChore : Fin n → Fin m} {ord : Fin NH.card ≃ NH}
    (htop : ∀ i ∈ NH, topChore i ∈ Y.bundle i) (hY : Y.IsComplete) :
    (I.phase1Alloc Y NH topChore ord htop).IsComplete := by
  intro c
  by_cases hcH : c ∈ NH.image topChore
  · rw [← I.image_phase1Pick_eq NH (NH.image topChore) ord (card_image_topChore htop)] at hcH
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hcH
    exact ⟨(ord t).1, by rw [I.phase1Alloc_bundle_ord htop t]; exact Finset.mem_insert_self _ _⟩
  · obtain ⟨k, hkc⟩ := hY c
    refine ⟨k, ?_⟩
    by_cases hk : k ∈ NH
    · change c ∈ if h : k ∈ NH then _ else _
      rw [dite_eq_left hk]
      refine Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨hkc, ?_⟩)
      exact Finset.notMem_singleton.2 fun hEq ↦
        hcH (Finset.mem_image.2 ⟨k, hk, hEq.symm⟩)
    · rw [I.phase1Alloc_bundle_notMem htop hk]
      exact hkc

/-! ### Phase 2: Ordered chore swaps (Algorithm 1, `main.tex:324-331`) -/

/-- The agent `ℓ ∈ argmin_{h ∈ N} d_i(X_h)` most envied by agent `i` in allocation `X`,
breaking ties by smallest agent index (`main.tex:297,327`). -/
noncomputable def mostEnvied (X : BundleAllocation n m) (i : Fin n) : Fin n :=
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  let minD := (Finset.univ.image fun h : Fin n ↦ I.bundleDisutility i (X.bundle h)).min'
    (hne.image _)
  (Finset.univ.filter fun h : Fin n ↦ I.bundleDisutility i (X.bundle h) = minD).min' <| by
    obtain ⟨h, _, hh⟩ := Finset.mem_image.1
      ((Finset.univ.image fun h : Fin n ↦ I.bundleDisutility i (X.bundle h)).min'_mem
        (hne.image _))
    exact ⟨h, Finset.mem_filter.2 ⟨Finset.mem_univ h, hh⟩⟩

theorem bundleDisutility_mostEnvied_le (X : BundleAllocation n m) (i h : Fin n) :
    I.bundleDisutility i (X.bundle (I.mostEnvied X i)) ≤ I.bundleDisutility i (X.bundle h) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  let minD := (Finset.univ.image fun k : Fin n ↦ I.bundleDisutility i (X.bundle k)).min'
    (hne.image _)
  have hfne : (Finset.univ.filter fun k : Fin n ↦
      I.bundleDisutility i (X.bundle k) = minD).Nonempty := by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.1
      ((Finset.univ.image fun k : Fin n ↦ I.bundleDisutility i (X.bundle k)).min'_mem
        (hne.image _))
    exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩⟩
  have heq : I.bundleDisutility i (X.bundle (I.mostEnvied X i)) = minD :=
    (Finset.mem_filter.1
      ((Finset.univ.filter fun k : Fin n ↦ I.bundleDisutility i (X.bundle k) = minD).min'_mem
        hfne)).2
  rw [heq]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ h))

/-- One iteration `t : Fin NH.card` of Phase 2 of Algorithm 1 (`main.tex:325-330`): if agent
`i = ord t` is not `λ`-EFX in `X`, perform an `(i, ℓ)` chore swap with `ℓ = mostEnvied I X i`
and chore `j_t = phase1Pick t`. -/
noncomputable def phase2Step (lam : ℝ) (NH : Finset (Fin n)) (H : Finset (Fin m))
    (ord : Fin NH.card ≃ NH) (hcard : H.card = NH.card)
    (X : BundleAllocation n m) (t : Fin NH.card) : BundleAllocation n m := by
  classical
  let i := (ord t).1
  let l := I.mostEnvied X i
  let j := I.phase1Pick NH H ord hcard t
  exact if ¬ I.IsLambdaEFXFor lam X i then
    if hj : j ∈ X.bundle i then
      if hil : i ≠ l then choreSwap X i l j hj hil else X
    else X
  else X

theorem phase2Step_of_isLambdaEFXFor {lam : ℝ} {NH : Finset (Fin n)} {H : Finset (Fin m)}
    {ord : Fin NH.card ≃ NH} {hcard : H.card = NH.card} {X : BundleAllocation n m}
    {t : Fin NH.card} (h : I.IsLambdaEFXFor lam X (ord t).1) :
    I.phase2Step lam NH H ord hcard X t = X := by
  classical
  unfold phase2Step
  simp [h]

theorem phase2Step_of_not_isLambdaEFXFor {lam : ℝ} {NH : Finset (Fin n)} {H : Finset (Fin m)}
    {ord : Fin NH.card ≃ NH} {hcard : H.card = NH.card} {X : BundleAllocation n m}
    {t : Fin NH.card} (hnot : ¬ I.IsLambdaEFXFor lam X (ord t).1)
    (hj : I.phase1Pick NH H ord hcard t ∈ X.bundle (ord t).1)
    (hil : (ord t).1 ≠ I.mostEnvied X (ord t).1) :
    I.phase2Step lam NH H ord hcard X t =
      choreSwap X (ord t).1 (I.mostEnvied X (ord t).1)
        (I.phase1Pick NH H ord hcard t) hj hil := by
  classical
  dsimp only [phase2Step]
  rw [ite_eq_left hnot, dite_eq_left hj, dite_eq_left hil]

/-- State `X^k` after `k` iterations (`0 ≤ k ≤ NH.card`) of Phase 2 of Algorithm 1
(`main.tex:341`). -/
noncomputable def phase2State (lam : ℝ) (Y : BundleAllocation n m) (NH : Finset (Fin n))
    (topChore : Fin n → Fin m) (ord : Fin NH.card ≃ NH)
    (htop : ∀ i ∈ NH, topChore i ∈ Y.bundle i) : ℕ → BundleAllocation n m
  | 0 => I.phase1Alloc Y NH topChore ord htop
  | k + 1 =>
    if hk : k < NH.card then
      I.phase2Step lam NH (NH.image topChore) ord (card_image_topChore htop)
        (phase2State lam Y NH topChore ord htop k) ⟨k, hk⟩
    else phase2State lam Y NH topChore ord htop k

theorem phase2State_zero (lam : ℝ) (Y : BundleAllocation n m) (NH : Finset (Fin n))
    (topChore : Fin n → Fin m) (ord : Fin NH.card ≃ NH)
    (htop : ∀ i ∈ NH, topChore i ∈ Y.bundle i) :
    I.phase2State lam Y NH topChore ord htop 0 = I.phase1Alloc Y NH topChore ord htop := by rfl

theorem phase2State_succ (lam : ℝ) (Y : BundleAllocation n m) (NH : Finset (Fin n))
    (topChore : Fin n → Fin m) (ord : Fin NH.card ≃ NH)
    (htop : ∀ i ∈ NH, topChore i ∈ Y.bundle i) {k : ℕ} (hk : k < NH.card) :
    I.phase2State lam Y NH topChore ord htop (k + 1) =
      I.phase2Step lam NH (NH.image topChore) ord (card_image_topChore htop)
        (I.phase2State lam Y NH topChore ord htop k) ⟨k, hk⟩ := by
  rw [phase2State, dite_eq_left hk]

/-- Final allocation returned by **Algorithm 1 (`alg:main`, `main.tex:307-333`)** after `|N_H|`
Phase 1 picks and `|N_H|` Phase 2 swap iterations (`2 |N_H| ≤ 2 n` total iterations). -/
noncomputable def algMain (lam : ℝ) (Y : BundleAllocation n m) (NH : Finset (Fin n))
    (topChore : Fin n → Fin m) (ord : Fin NH.card ≃ NH)
    (htop : ∀ i ∈ NH, topChore i ∈ Y.bundle i) : BundleAllocation n m :=
  I.phase2State lam Y NH topChore ord htop NH.card

theorem algMain_eq_phase2State (lam : ℝ) (Y : BundleAllocation n m) (NH : Finset (Fin n))
    (topChore : Fin n → Fin m) (ord : Fin NH.card ≃ NH)
    (htop : ∀ i ∈ NH, topChore i ∈ Y.bundle i) :
    I.algMain lam Y NH topChore ord htop = I.phase2State lam Y NH topChore ord htop NH.card := by
  rfl

theorem algMain_iterations_le (NH : Finset (Fin n)) : 2 * NH.card ≤ 2 * n := by
  have hle : NH.card ≤ n := by
    calc NH.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ NH
      _ = n := Fintype.card_fin n
  omega

/-! ### Helper: `mostEnvied` is distinct from an envious agent -/

private theorem ne_mostEnvied_of_not_isLambdaEFXFor {lam : ℝ} (hlam : 1 ≤ lam)
    {X : BundleAllocation n m} {i : Fin n} (hnot : ¬ I.IsLambdaEFXFor lam X i) :
    i ≠ I.mostEnvied X i ∧
      lam * I.bundleDisutility i (X.bundle (I.mostEnvied X i)) <
        I.exclMinDisutility i (X.bundle i) := by
  have hlam0 : 0 ≤ lam := by linarith
  rw [I.isLambdaEFXFor_iff_exclMin hlam0] at hnot
  push Not at hnot
  obtain ⟨h, hh⟩ := hnot
  have hlt : lam * I.bundleDisutility i (X.bundle (I.mostEnvied X i)) <
      I.exclMinDisutility i (X.bundle i) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (I.bundleDisutility_mostEnvied_le X i h) hlam0) hh
  refine ⟨?_, hlt⟩
  intro hEq
  rw [← hEq] at hlt
  have h1 : I.exclMinDisutility i (X.bundle i) ≤ I.bundleDisutility i (X.bundle i) :=
    I.exclMinDisutility_le_bundleDisutility i _
  have h2 : I.bundleDisutility i (X.bundle i) ≤ lam * I.bundleDisutility i (X.bundle i) :=
    le_mul_of_one_le_left (I.bundleDisutility_nonneg i _) hlam
  linarith

/-! ### Lemma 2 & Theorem 2: Analysis for `λ`-EFX-friendly allocations (`main.tex:342-438`) -/

private theorem phase2_strong_loop {lam : ℝ} (hlam : 1 ≤ lam)
    {Y : BundleAllocation n m} {NH : Finset (Fin n)} {topChore : Fin n → Fin m}
    (hY : I.IsEFXFriendlyWith lam Y NH topChore) (ord : Fin NH.card ≃ NH) :
    let htop : ∀ i ∈ NH, topChore i ∈ Y.bundle i :=
      fun i _ ↦ (((I.isEFXFriendlyWith_iff).1 hY).2.2.1 i).1
    let H := NH.image topChore
    let hcard := card_image_topChore htop
    let X : ℕ → BundleAllocation n m := I.phase2State lam Y NH topChore ord htop
    ∀ k ≤ NH.card,
      (X k).IsComplete ∧
      (∀ t : Fin NH.card, k ≤ t.val →
        (X k).bundle (ord t).1 =
          insert (I.phase1Pick NH H ord hcard t) (Y.bundle (ord t).1 \ {topChore (ord t).1})) ∧
      (∀ h : Fin n,
        (∃ c ∈ H, c ∈ (X k).bundle h) ∨ (∃ a ∉ NH, Y.bundle a ⊆ (X k).bundle h)) ∧
      (∀ h : Fin n,
        (∃ s : Fin NH.card, s.val < k ∧ (X k).bundle h = {I.phase1Pick NH H ord hcard s}) ∨
        (h ∉ NH ∧ (X k).bundle h = Y.bundle h) ∨
        (∃ s : Fin NH.card, h = (ord s).1 ∧
          (X k).bundle h =
            insert (I.phase1Pick NH H ord hcard s) (Y.bundle h \ {topChore h})) ∨
        (∃ s : Fin NH.card, s.val < k ∧ h = (ord s).1 ∧
          I.bundleDisutility h ((X k).bundle h) ≤
            lam * I.disutility h (I.phase1Pick NH H ord hcard s))) ∧
      (∀ h : Fin n, (h ∉ NH ∨ ∃ s : Fin NH.card, s.val < k ∧ h = (ord s).1) →
        I.IsLambdaEFXFor lam (X k) h) := by
  intro htop H hcard X
  obtain ⟨hYcomp, hYne, hYtop, hP1, hP2, hP3, hP4⟩ := (I.isEFXFriendlyWith_iff).1 hY
  have hlam0 : 0 ≤ lam := by linarith
  have hlam_pos : 0 < lam := by linarith
  -- Lower bound helper: any bundle containing `c ∈ H` or `Y_a` (`a ∉ NH`) bounds `d_i(S_i)`
  have hSi_le_of_struct : ∀ (B : Finset (Fin m)) (i : Fin n), i ∈ NH →
      ((∃ c ∈ H, c ∈ B) ∨ (∃ a ∉ NH, Y.bundle a ⊆ B)) →
      I.bundleDisutility i (Y.bundle i \ {topChore i}) ≤ (lam - 1) * I.bundleDisutility i B := by
    intro B i hiNH hst
    rcases hst with ⟨c, hcH, hcB⟩ | ⟨a, haN0, haB⟩
    · obtain ⟨h, hhNH, rfl⟩ := Finset.mem_image.1 hcH
      calc
        I.bundleDisutility i (Y.bundle i \ {topChore i})
            ≤ (lam - 1) * I.disutility i (topChore h) := hP4 i hiNH h hhNH
        _ = (lam - 1) * I.bundleDisutility i {topChore h} := by rw [I.bundleDisutility_singleton]
        _ ≤ (lam - 1) * I.bundleDisutility i B :=
            mul_le_mul_of_nonneg_left
              (I.bundleDisutility_mono i (Finset.singleton_subset_iff.2 hcB)) (by linarith)
    · calc
        I.bundleDisutility i (Y.bundle i \ {topChore i})
            ≤ (lam - 1) * I.bundleDisutility i (Y.bundle a) := hP3 i hiNH a haN0
        _ ≤ (lam - 1) * I.bundleDisutility i B :=
            mul_le_mul_of_nonneg_left (I.bundleDisutility_mono i haB) (by linarith)
  intro k hk
  induction k with
  | zero =>
    have hX0 : X 0 = I.phase1Alloc Y NH topChore ord htop :=
      I.phase2State_zero lam Y NH topChore ord htop
    refine ⟨I.isComplete_phase1Alloc htop hYcomp, ?_, ?_, ?_, ?_⟩
    · intro t _
      exact I.phase1Alloc_bundle_ord htop t
    · intro h
      by_cases hh : h ∈ NH
      · left
        let t := ord.symm ⟨h, hh⟩
        have ht : (ord t).1 = h := congrArg Subtype.val (ord.apply_symm_apply ⟨h, hh⟩)
        refine ⟨I.phase1Pick NH H ord hcard t, I.phase1Pick_mem NH H ord hcard t, ?_⟩
        rw [hX0, ← ht, I.phase1Alloc_bundle_ord htop t]
        exact Finset.mem_insert_self _ _
      · right
        exact ⟨h, hh, by rw [hX0, I.phase1Alloc_bundle_notMem htop hh]⟩
    · intro h
      by_cases hh : h ∈ NH
      · right; right; left
        let t := ord.symm ⟨h, hh⟩
        have ht : (ord t).1 = h := congrArg Subtype.val (ord.apply_symm_apply ⟨h, hh⟩)
        refine ⟨t, ht.symm, ?_⟩
        rw [hX0, ← ht, I.phase1Alloc_bundle_ord htop t]
      · right; left
        exact ⟨hh, by rw [hX0, I.phase1Alloc_bundle_notMem htop hh]⟩
    · intro h hh
      rcases hh with hhN0 | ⟨s, hs, _⟩
      · refine I.isLambdaEFXFor_of_bundleDisutility_le fun k ↦ ?_
        rw [hX0, I.phase1Alloc_bundle_notMem htop hhN0]
        by_cases hkNH : k ∈ NH
        · let t := ord.symm ⟨k, hkNH⟩
          have ht : (ord t).1 = k := congrArg Subtype.val (ord.apply_symm_apply ⟨k, hkNH⟩)
          have hjmem : I.phase1Pick NH H ord hcard t ∈ H := I.phase1Pick_mem NH H ord hcard t
          obtain ⟨a, haNH, haEq⟩ := Finset.mem_image.1 hjmem
          calc
            I.bundleDisutility h (Y.bundle h)
                ≤ lam * I.disutility h (topChore a) := hP2 h hhN0 a haNH
            _ = lam * I.bundleDisutility h {I.phase1Pick NH H ord hcard t} := by
                rw [haEq, I.bundleDisutility_singleton]
            _ ≤ lam * I.bundleDisutility h ((I.phase1Alloc Y NH topChore ord htop).bundle k) := by
                refine mul_le_mul_of_nonneg_left (I.bundleDisutility_mono h ?_) hlam0
                rw [← ht, I.phase1Alloc_bundle_ord htop t]
                exact Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)
        · rw [I.phase1Alloc_bundle_notMem htop hkNH]
          exact hP1 h hhN0 k hkNH
      · omega
  | succ k ih =>
    obtain ⟨hComp, hTail, hStruct, hHist, hEFX⟩ := ih (by omega)
    have hklt : k < NH.card := by omega
    let t : Fin NH.card := ⟨k, hklt⟩
    let i : Fin n := (ord t).1
    let ji : Fin m := I.phase1Pick NH H ord hcard t
    let Si : Finset (Fin m) := Y.bundle i \ {topChore i}
    have hXi_eq : (X k).bundle i = insert ji Si := hTail t (le_refl k)
    have hji_not_Si : ji ∉ Si := I.phase1Pick_notMem_sdiff htop t t
    have hji_mem_Xi : ji ∈ (X k).bundle i := hXi_eq ▸ Finset.mem_insert_self _ _
    have hXsucc : X (k + 1) = I.phase2Step lam NH H ord hcard (X k) t :=
      I.phase2State_succ lam Y NH topChore ord htop hklt
    by_cases hiEFX : I.IsLambdaEFXFor lam (X k) i
    · -- No swap in iteration `t`: `X (k + 1) = X k`
      have hEq : X (k + 1) = X k := by
        rw [hXsucc, I.phase2Step_of_isLambdaEFXFor hiEFX]
      rw [hEq]
      refine ⟨hComp, fun s hs ↦ hTail s (by omega), hStruct, ?_, ?_⟩
      · intro h
        rcases hHist h with ⟨s, hs, hB⟩ | hN0 | hUnt | ⟨s, hs, hO, hBd⟩
        · exact Or.inl ⟨s, by omega, hB⟩
        · exact Or.inr (Or.inl hN0)
        · exact Or.inr (Or.inr (Or.inl hUnt))
        · exact Or.inr (Or.inr (Or.inr ⟨s, by omega, hO, hBd⟩))
      · intro h hh
        rcases hh with hhN0 | ⟨s, hs, rfl⟩
        · exact hEFX h (Or.inl hhN0)
        · by_cases hsk : s.val < k
          · exact hEFX _ (Or.inr ⟨s, hsk, rfl⟩)
          · have hseq : s = t := Fin.ext (show s.val = k by omega)
            rw [hseq]
            exact hiEFX
    · -- `(i, l)` swap occurs in iteration `t`
      let l : Fin n := I.mostEnvied (X k) i
      obtain ⟨hil, hlt_excl⟩ := I.ne_mostEnvied_of_not_isLambdaEFXFor hlam hiEFX
      have hSwap : X (k + 1) = choreSwap (X k) i l ji hji_mem_Xi hil := by
        rw [hXsucc, I.phase2Step_of_not_isLambdaEFXFor hiEFX hji_mem_Xi hil]
      -- First prove `l ∉ {ord s | k ≤ s.val}` (Invariant (i) step!)
      have hl_not_tail : ∀ s : Fin NH.card, k ≤ s.val → l ≠ (ord s).1 := by
        intro s hs hEq
        have hXs : (X k).bundle (ord s).1 =
            insert (I.phase1Pick NH H ord hcard s) (Y.bundle (ord s).1 \ {topChore (ord s).1}) :=
          hTail s hs
        have hji_le_js : I.disutility i ji ≤ I.disutility i (I.phase1Pick NH H ord hcard s) :=
          I.phase1Pick_le_of_le NH H ord hcard (show t ≤ s from hs)
        have hjs_memH : I.phase1Pick NH H ord hcard s ∈ H := I.phase1Pick_mem NH H ord hcard s
        obtain ⟨a, haNH, haEq⟩ := Finset.mem_image.1 hjs_memH
        have hSi_le_js : I.bundleDisutility i Si ≤
            (lam - 1) * I.disutility i (I.phase1Pick NH H ord hcard s) := by
          rw [← haEq]
          exact hP4 i (ord t).2 a haNH
        have hXi_le_Xs : I.bundleDisutility i ((X k).bundle i) ≤
            lam * I.bundleDisutility i ((X k).bundle (ord s).1) := by
          have hdis_js : I.disutility i (I.phase1Pick NH H ord hcard s) ≤
              I.bundleDisutility i ((X k).bundle (ord s).1) := by
            rw [← I.bundleDisutility_singleton]
            refine I.bundleDisutility_mono i (Finset.singleton_subset_iff.2 ?_)
            rw [hXs]; exact Finset.mem_insert_self _ _
          have hXi_sum : I.bundleDisutility i ((X k).bundle i) =
              I.disutility i ji + I.bundleDisutility i Si := by
            rw [hXi_eq, I.bundleDisutility_insert hji_not_Si]
          nlinarith
        have hlt' : lam * I.bundleDisutility i ((X k).bundle (ord s).1) <
            I.bundleDisutility i ((X k).bundle i) := by
          rw [← hEq]
          exact hlt_excl.trans_le (I.exclMinDisutility_le_bundleDisutility i _)
        linarith
      -- Key algebra for Invariant (ii): `d_i(X^{k+1}_i) ≤ λ · d_i(j_i)` and `i` is `λ`-EFX
      have hdisj_Si_Xl : Disjoint Si ((X k).bundle l) := by
        have hsub : Si ⊆ (X k).bundle i := by
          rw [hXi_eq]; exact Finset.subset_insert _ _
        exact ((X k).pairwiseDisjoint hil).mono_left hsub
      have hXsucc_i : (X (k + 1)).bundle i = Si ∪ (X k).bundle l := by
        rw [hSwap, choreSwap_bundle_left_eq_union, hXi_eq, Finset.insert_eq,
          Finset.union_sdiff_cancel_left (Finset.disjoint_singleton_left.2 hji_not_Si)]
      have hXsucc_l : (X (k + 1)).bundle l = {ji} := by
        rw [hSwap, choreSwap_bundle_right]
      have hXsucc_other : ∀ h : Fin n, h ≠ i → h ≠ l → (X (k + 1)).bundle h = (X k).bundle h :=
        fun h hhi hhl ↦ by rw [hSwap, choreSwap_bundle_other _ _ _ _ hhi hhl]
      have hdi_Xsucc_i : I.bundleDisutility i ((X (k + 1)).bundle i) =
          I.bundleDisutility i Si + I.bundleDisutility i ((X k).bundle l) := by
        rw [hXsucc_i, I.bundleDisutility_union_of_disjoint i hdisj_Si_Xl]
      have hdi_Xi_sum : I.bundleDisutility i ((X k).bundle i) =
          I.disutility i ji + I.bundleDisutility i Si := by
        rw [hXi_eq, I.bundleDisutility_insert hji_not_Si]
      have hSi_le_ji : I.bundleDisutility i Si ≤ (lam - 1) * I.disutility i ji := by
        obtain ⟨a, haNH, haEq⟩ := Finset.mem_image.1 (I.phase1Pick_mem NH H ord hcard t)
        have hEq' : topChore a = ji := haEq
        rw [← hEq']
        exact hP4 i (ord t).2 a haNH
      have hdi_bound_ji : I.bundleDisutility i ((X (k + 1)).bundle i) ≤
          lam * I.disutility i ji := by
        have hlt_Xl : lam * I.bundleDisutility i ((X k).bundle l) <
            I.disutility i ji + I.bundleDisutility i Si := by
          rw [← hdi_Xi_sum]
          exact hlt_excl.trans_le (I.exclMinDisutility_le_bundleDisutility i _)
        -- Multiply by `lam > 0`: `lam * (d(Si) + d(Xl)) ≤ lam^2 * d(ji)`
        have hmul : lam * I.bundleDisutility i ((X (k + 1)).bundle i) ≤
            lam * (lam * I.disutility i ji) := by
          rw [hdi_Xsucc_i]
          nlinarith
        exact le_of_mul_le_mul_left hmul hlam_pos
      have hi_EFX_succ : I.IsLambdaEFXFor lam (X (k + 1)) i := by
        refine I.isLambdaEFXFor_of_bundleDisutility_le fun h ↦ ?_
        by_cases hhi : h = i
        · subst hhi
          exact le_mul_of_one_le_left (I.bundleDisutility_nonneg i _) hlam
        · by_cases hhl : h = l
          · subst hhl
            rw [hXsucc_l, I.bundleDisutility_singleton]
            exact hdi_bound_ji
          · rw [hXsucc_other h hhi hhl, hdi_Xsucc_i]
            have h1 : I.bundleDisutility i ((X k).bundle l) ≤
                I.bundleDisutility i ((X k).bundle h) :=
              I.bundleDisutility_mostEnvied_le (X k) i h
            have h2 : I.bundleDisutility i Si ≤
                (lam - 1) * I.bundleDisutility i ((X k).bundle h) :=
              hSi_le_of_struct ((X k).bundle h) i (ord t).2 (hStruct h)
            linarith
      -- Assemble all 5 inductive conclusions for `k + 1`
      refine ⟨hSwap ▸ isComplete_choreSwap hji_mem_Xi hil hComp, ?_, ?_, ?_, ?_⟩
      · -- (1) Tail untouched
        intro s hs
        have hsi : (ord s).1 ≠ i := fun hEq ↦ by
          have hs_eq_t : s = t := ord.injective (Subtype.ext hEq)
          have : s.val = k := congrArg Fin.val hs_eq_t
          omega
        have hsl : (ord s).1 ≠ l := (hl_not_tail s (by omega)).symm
        rw [hXsucc_other (ord s).1 hsi hsl]
        exact hTail s (by omega)
      · -- (2) Structural lower bound
        intro h
        by_cases hhi : h = i
        · subst hhi
          rcases hStruct l with ⟨c, hcH, hcl⟩ | ⟨a, haN0, hal⟩
          · left; exact ⟨c, hcH, hXsucc_i ▸ Finset.mem_union_right _ hcl⟩
          · right; exact ⟨a, haN0, hal.trans (hXsucc_i ▸ Finset.subset_union_right)⟩
        · by_cases hhl : h = l
          · subst hhl
            left
            exact ⟨ji, I.phase1Pick_mem NH H ord hcard t, hXsucc_l ▸ Finset.mem_singleton_self ji⟩
          · rw [hXsucc_other h hhi hhl]
            exact hStruct h
      · -- (3) History dichotomy
        intro h
        by_cases hhi : h = i
        · subst hhi
          right; right; right
          exact ⟨t, Nat.lt_succ_self k, rfl, hdi_bound_ji⟩
        · by_cases hhl : h = l
          · subst hhl
            left
            exact ⟨t, Nat.lt_succ_self k, hXsucc_l⟩
          · rw [hXsucc_other h hhi hhl]
            rcases hHist h with ⟨s, hs, hB⟩ | hN0 | hUnt | ⟨s, hs, hO, hBd⟩
            · exact Or.inl ⟨s, by omega, hB⟩
            · exact Or.inr (Or.inl hN0)
            · exact Or.inr (Or.inr (Or.inl hUnt))
            · exact Or.inr (Or.inr (Or.inr ⟨s, by omega, hO, hBd⟩))
      · -- (4) Invariant (iii): `N_0 ∪ [k + 1]` are `λ`-EFX
        intro h hh
        by_cases hhi : h = i
        · subst hhi; exact hi_EFX_succ
        · by_cases hhl : h = l
          · subst hhl
            refine I.isLambdaEFXFor_of_card_le_one hlam0 ?_
            rw [hXsucc_l, Finset.card_singleton]
          · -- `h ∈ N_0 ∪ [k]`, `h ≠ i`, `h ≠ l`, so `X^{k+1}_h = X^k_h`
            have hh_prev : h ∉ NH ∨ ∃ s : Fin NH.card, s.val < k ∧ h = (ord s).1 := by
              rcases hh with hhN0 | ⟨s, hs, rfl⟩
              · exact Or.inl hhN0
              · right
                refine ⟨s, ?_, rfl⟩
                by_contra hge
                have hseq : s = t := Fin.ext (show s.val = k by omega)
                exact hhi (congrArg (fun x ↦ (ord x).1) hseq)
            have hhEFX_prev : I.IsLambdaEFXFor lam (X k) h := hEFX h hh_prev
            have hXh_eq : (X (k + 1)).bundle h = (X k).bundle h := hXsucc_other h hhi hhl
            rw [I.isLambdaEFXFor_iff]
            intro q c hc
            rw [hXh_eq] at hc ⊢
            by_cases hql : q = l
            · -- Check `q = l`, where `X^{k+1}_l = {ji}` (5 cases from `main.tex:405-427`)
              subst hql
              rw [hXsucc_l, I.bundleDisutility_singleton]
              rcases hHist h with ⟨s, _, hB⟩ | ⟨hhN0, hB⟩ | ⟨s, hO, hB⟩ | ⟨s, hs, hO, hBd⟩
              · -- `h` previously received a `(k', h)` swap so `|X^k_h| = 1`
                have hdiff0 : (X k).bundle h \ {c} = ∅ := by
                  rw [hB] at hc ⊢
                  rw [Finset.mem_singleton.1 hc, Finset.sdiff_self]
                rw [hdiff0, I.bundleDisutility_empty]
                exact mul_nonneg hlam0 (I.disutility_pos h ji).le
              · -- `h ∈ N_0` untouched
                obtain ⟨a, haNH, haEq⟩ := Finset.mem_image.1 (I.phase1Pick_mem NH H ord hcard t)
                calc
                  I.bundleDisutility h ((X k).bundle h \ {c})
                      ≤ I.bundleDisutility h ((X k).bundle h) :=
                        I.bundleDisutility_mono h Finset.sdiff_subset
                  _ = I.bundleDisutility h (Y.bundle h) := by rw [hB]
                  _ ≤ lam * I.disutility h (topChore a) := hP2 h hhN0 a haNH
                  _ = lam * I.disutility h ji := by rw [haEq]
              · -- `h = ord s ∈ N_H` untouched (`s.val < k` since `h ∈ N_0 ∪ [k]` and `h ∈ NH`)
                have hsk : s.val < k := by
                  rcases hh_prev with hhN0 | ⟨s', hs', hO'⟩
                  · exact absurd (hO ▸ (ord s).2) hhN0
                  · have : s = s' := ord.injective (Subtype.ext (hO.symm.trans hO'))
                    exact this ▸ hs'
                have hjs_le_ji : I.disutility h (I.phase1Pick NH H ord hcard s) ≤
                    I.disutility h ji := by
                  rw [hO]
                  exact I.phase1Pick_le_of_le NH H ord hcard (show s ≤ t from Nat.le_of_lt hsk)
                obtain ⟨a, haNH, haEq⟩ := Finset.mem_image.1 (I.phase1Pick_mem NH H ord hcard t)
                have hSh_le : I.bundleDisutility h (Y.bundle h \ {topChore h}) ≤
                    (lam - 1) * I.disutility h ji := by
                  have hEq' : topChore a = ji := haEq
                  rw [← hEq']
                  exact hP4 h (hO ▸ (ord s).2) a haNH
                have hnot : I.phase1Pick NH H ord hcard s ∉ Y.bundle h \ {topChore h} := by
                  rw [hO]; exact I.phase1Pick_notMem_sdiff htop s s
                calc
                  I.bundleDisutility h ((X k).bundle h \ {c})
                      ≤ I.bundleDisutility h ((X k).bundle h) :=
                        I.bundleDisutility_mono h Finset.sdiff_subset
                  _ = I.disutility h (I.phase1Pick NH H ord hcard s) +
                        I.bundleDisutility h (Y.bundle h \ {topChore h}) := by
                        rw [hB, I.bundleDisutility_insert hnot]
                  _ ≤ I.disutility h ji + (lam - 1) * I.disutility h ji := by linarith
                  _ = lam * I.disutility h ji := by ring
              · -- `h = ord s ∈ N_H` swapped in step `s < k`
                have hjs_le_ji : I.disutility h (I.phase1Pick NH H ord hcard s) ≤
                    I.disutility h ji := by
                  rw [hO]
                  exact I.phase1Pick_le_of_le NH H ord hcard (show s ≤ t from Nat.le_of_lt hs)
                calc
                  I.bundleDisutility h ((X k).bundle h \ {c})
                      ≤ I.bundleDisutility h ((X k).bundle h) :=
                        I.bundleDisutility_mono h Finset.sdiff_subset
                  _ ≤ lam * I.disutility h (I.phase1Pick NH H ord hcard s) := hBd
                  _ ≤ lam * I.disutility h ji := mul_le_mul_of_nonneg_left hjs_le_ji hlam0
            · -- `q ≠ l`: either `q = i` (`X^{k+1}_i ⊇ X^k_l`) or `X^{k+1}_q = X^k_q`
              by_cases hqi : q = i
              · subst hqi
                calc
                  I.bundleDisutility h ((X k).bundle h \ {c})
                      ≤ lam * I.bundleDisutility h ((X k).bundle l) :=
                        (I.isLambdaEFXFor_iff).1 hhEFX_prev l c hc
                  _ ≤ lam * I.bundleDisutility h ((X (k + 1)).bundle i) :=
                        mul_le_mul_of_nonneg_left
                          (I.bundleDisutility_mono h (hXsucc_i ▸ Finset.subset_union_right)) hlam0
              · rw [hXsucc_other q hqi hql]
                exact (I.isLambdaEFXFor_iff).1 hhEFX_prev q c hc

/-- **Lemma 2 (`lem:invariants`, `main.tex:342-430`)**: For every iteration `t : Fin NH.card`
(0-indexed, corresponding to `i = t.val + 1 ∈ [r]`) of Phase 2 of Algorithm 1 on a
`λ`-EFX-friendly input (`λ ≥ 1`):
(i) before iteration `t`, no agent `ord s` (`s ≥ t`) has participated in a swap;
(ii) if agent `ord t` participates in a swap in iteration `t`, then `ord t` is `λ`-EFX after
the swap and satisfies `d_{ord t}(X^{t+1}_{ord t}) ≤ λ · d_{ord t}(j_t)`;
(iii) after iteration `t`, every agent in `N_0 ∪ {ord s | s ≤ t}` is `λ`-EFX. -/
theorem phase2_invariants {lam : ℝ} (hlam : 1 ≤ lam)
    {Y : BundleAllocation n m} {NH : Finset (Fin n)} {topChore : Fin n → Fin m}
    (hY : I.IsEFXFriendlyWith lam Y NH topChore) (ord : Fin NH.card ≃ NH) (t : Fin NH.card) :
    let htop : ∀ i ∈ NH, topChore i ∈ Y.bundle i :=
      fun i _ ↦ (((I.isEFXFriendlyWith_iff).1 hY).2.2.1 i).1
    let H := NH.image topChore
    let hcard := card_image_topChore htop
    let X := I.phase2State lam Y NH topChore ord htop
    (∀ s : Fin NH.card, t ≤ s →
      (X t.val).bundle (ord s).1 =
        insert (I.phase1Pick NH H ord hcard s) (Y.bundle (ord s).1 \ {topChore (ord s).1})) ∧
    (¬ I.IsLambdaEFXFor lam (X t.val) (ord t).1 →
      I.IsLambdaEFXFor lam (X (t.val + 1)) (ord t).1 ∧
        I.bundleDisutility (ord t).1 ((X (t.val + 1)).bundle (ord t).1) ≤
          lam * I.disutility (ord t).1 (I.phase1Pick NH H ord hcard t)) ∧
    (∀ h : Fin n, (h ∉ NH ∨ ∃ s : Fin NH.card, s ≤ t ∧ h = (ord s).1) →
      I.IsLambdaEFXFor lam (X (t.val + 1)) h) := by
  intro htop H hcard X
  have hprev := I.phase2_strong_loop hlam hY ord t.val t.isLt.le
  have hnext := I.phase2_strong_loop hlam hY ord (t.val + 1) t.isLt
  refine ⟨fun s hs ↦ hprev.2.1 s hs, fun hnot ↦ ?_, fun h hh ↦ hnext.2.2.2.2 h ?_⟩
  · refine ⟨hnext.2.2.2.2 (ord t).1 (Or.inr ⟨t, Nat.lt_succ_self t.val, rfl⟩), ?_⟩
    -- Extract the swap bound directly from `hnot` and `phase2_strong_loop`
    have hXi_eq : (X t.val).bundle (ord t).1 =
        insert (I.phase1Pick NH H ord hcard t) (Y.bundle (ord t).1 \ {topChore (ord t).1}) :=
      hprev.2.1 t (le_refl t.val)
    have hj_mem : I.phase1Pick NH H ord hcard t ∈ (X t.val).bundle (ord t).1 :=
      hXi_eq ▸ Finset.mem_insert_self _ _
    obtain ⟨hil, hlt_excl⟩ := I.ne_mostEnvied_of_not_isLambdaEFXFor hlam hnot
    have hSwap : X (t.val + 1) =
        choreSwap (X t.val) (ord t).1 (I.mostEnvied (X t.val) (ord t).1)
          (I.phase1Pick NH H ord hcard t) hj_mem hil := by
      dsimp only [X]
      rw [I.phase2State_succ lam Y NH topChore ord htop t.isLt,
        I.phase2Step_of_not_isLambdaEFXFor hnot hj_mem hil]
    have hji_not_Si := I.phase1Pick_notMem_sdiff (ord := ord) htop t t
    have hdisj : Disjoint (Y.bundle (ord t).1 \ {topChore (ord t).1})
        ((X t.val).bundle (I.mostEnvied (X t.val) (ord t).1)) :=
      ((X t.val).pairwiseDisjoint hil).mono_left (hXi_eq ▸ Finset.subset_insert _ _)
    have hXsucc_i : (X (t.val + 1)).bundle (ord t).1 =
        (Y.bundle (ord t).1 \ {topChore (ord t).1}) ∪
          (X t.val).bundle (I.mostEnvied (X t.val) (ord t).1) := by
      rw [hSwap, choreSwap_bundle_left_eq_union, hXi_eq, Finset.insert_eq,
        Finset.union_sdiff_cancel_left (Finset.disjoint_singleton_left.2 hji_not_Si)]
    have hdi_sum : I.bundleDisutility (ord t).1 ((X (t.val + 1)).bundle (ord t).1) =
        I.bundleDisutility (ord t).1 (Y.bundle (ord t).1 \ {topChore (ord t).1}) +
          I.bundleDisutility (ord t).1 ((X t.val).bundle (I.mostEnvied (X t.val) (ord t).1)) := by
      rw [hXsucc_i, I.bundleDisutility_union_of_disjoint _ hdisj]
    have hXi_sum : I.bundleDisutility (ord t).1 ((X t.val).bundle (ord t).1) =
        I.disutility (ord t).1 (I.phase1Pick NH H ord hcard t) +
          I.bundleDisutility (ord t).1 (Y.bundle (ord t).1 \ {topChore (ord t).1}) := by
      rw [hXi_eq, I.bundleDisutility_insert hji_not_Si]
    obtain ⟨a, haNH, haEq⟩ := Finset.mem_image.1 (I.phase1Pick_mem NH H ord hcard t)
    have hSi_le : I.bundleDisutility (ord t).1 (Y.bundle (ord t).1 \ {topChore (ord t).1}) ≤
        (lam - 1) * I.disutility (ord t).1 (I.phase1Pick NH H ord hcard t) := by
      rw [← haEq]
      exact ((I.isEFXFriendlyWith_iff).1 hY).2.2.2.2.2.2 (ord t).1 (ord t).2 a haNH
    have hlt_Xl : lam * I.bundleDisutility (ord t).1
        ((X t.val).bundle (I.mostEnvied (X t.val) (ord t).1)) <
        I.disutility (ord t).1 (I.phase1Pick NH H ord hcard t) +
          I.bundleDisutility (ord t).1 (Y.bundle (ord t).1 \ {topChore (ord t).1}) := by
      rw [← hXi_sum]
      exact hlt_excl.trans_le (I.exclMinDisutility_le_bundleDisutility _ _)
    have hmul : lam * I.bundleDisutility (ord t).1 ((X (t.val + 1)).bundle (ord t).1) ≤
        lam * (lam * I.disutility (ord t).1 (I.phase1Pick NH H ord hcard t)) := by
      rw [hdi_sum]; nlinarith
    exact le_of_mul_le_mul_left hmul (by linarith)
  · rcases hh with hhN0 | ⟨s, hs, rfl⟩
    · exact Or.inl hhN0
    · exact Or.inr ⟨s, Nat.lt_succ_of_le hs, rfl⟩

/-- **Theorem 2 (`thm:framework`, `main.tex:433-438`)**: Given a `λ`-EFX-friendly allocation `Y`
(`λ ≥ 1`), Algorithm 1 returns a complete `λ`-EFX allocation (in `2 |N_H| ≤ 2n` iterations). -/
theorem framework_theorem {lam : ℝ} (hlam : 1 ≤ lam)
    {Y : BundleAllocation n m} {NH : Finset (Fin n)} {topChore : Fin n → Fin m}
    (hY : I.IsEFXFriendlyWith lam Y NH topChore) (ord : Fin NH.card ≃ NH) :
    let htop : ∀ i ∈ NH, topChore i ∈ Y.bundle i :=
      fun i _ ↦ (((I.isEFXFriendlyWith_iff).1 hY).2.2.1 i).1
    (I.algMain lam Y NH topChore ord htop).IsComplete ∧
      I.IsLambdaEFX lam (I.algMain lam Y NH topChore ord htop) := by
  intro htop
  have hfin := I.phase2_strong_loop hlam hY ord NH.card (le_refl _)
  refine ⟨hfin.1, (I.isLambdaEFX_iff).2 fun h ↦ hfin.2.2.2.2 h ?_⟩
  by_cases hh : h ∈ NH
  · right
    let s := ord.symm ⟨h, hh⟩
    exact ⟨s, s.isLt, (congrArg Subtype.val (ord.apply_symm_apply ⟨h, hh⟩)).symm⟩
  · exact Or.inl hh

/-- Existential corollary of **Theorem 2 (`thm:framework`, `main.tex:433-438`)**: if a
`λ`-EFX-friendly allocation exists (`λ ≥ 1`), then a complete `λ`-EFX allocation exists. -/
theorem exists_lambdaEFX_of_isEFXFriendly {lam : ℝ} (hlam : 1 ≤ lam)
    {Y : BundleAllocation n m} (hY : I.IsEFXFriendly lam Y) :
    ∃ X : BundleAllocation n m, X.IsComplete ∧ I.IsLambdaEFX lam X := by
  obtain ⟨NH, topChore, hY'⟩ := (I.isEFXFriendly_iff).1 hY
  have hord : Nonempty (Fin NH.card ≃ NH) := ⟨(Fintype.equivFinOfCardEq (Fintype.card_coe NH)).symm⟩
  obtain ⟨ord⟩ := hord
  let htop : ∀ i ∈ NH, topChore i ∈ Y.bundle i :=
    fun i _ ↦ (((I.isEFXFriendlyWith_iff).1 hY').2.2.1 i).1
  exact ⟨I.algMain lam Y NH topChore ord htop, I.framework_theorem hlam hY' ord⟩

/-! ### Ordered Weakly `λ`-EFX-Friendly Allocations & Theorem 3 (`main.tex:443-459`) -/

/-- Ordered prefix-minimum weakening of `IsWeaklyEFXFriendlyWith` for a fixed agent ordering
`ord : Fin NH.card ≃ NH`: for each `t : Fin NH.card`, either `S_{ord t} = ∅` or `S_{ord t}`
contains a chore minimizing `d_{ord t}` across `(⋃_{s ≤ t} S_{ord s}) ∪ (⋃_{a ∉ NH} Y_a) ∪ H`.
This unifies literal weakly `λ`-EFX-friendly allocations (`thm:strong`, `main.tex:454`) and the
two-phase round-robin construction for `m ≤ 2n` (`thm:small`, `main.tex:597-608`). -/
def IsOrderedWeaklyEFXFriendlyWith (lam : ℝ) (Y : BundleAllocation n m) (NH : Finset (Fin n))
    (topChore : Fin n → Fin m) (ord : Fin NH.card ≃ NH) : Prop :=
  Y.IsComplete ∧
    (∀ i : Fin n, (Y.bundle i).Nonempty) ∧
    (∀ i : Fin n, topChore i ∈ Y.bundle i ∧
      ∀ j ∈ Y.bundle i, I.disutility i j ≤ I.disutility i (topChore i)) ∧
    (∀ t : Fin NH.card,
      Y.bundle (ord t).1 \ {topChore (ord t).1} = ∅ ∨
        ∃ c₀ ∈ Y.bundle (ord t).1 \ {topChore (ord t).1},
          (∀ s : Fin NH.card, s ≤ t →
            ∀ c ∈ Y.bundle (ord s).1 \ {topChore (ord s).1},
              I.disutility (ord t).1 c₀ ≤ I.disutility (ord t).1 c) ∧
          (∀ a ∉ NH, ∀ c ∈ Y.bundle a, I.disutility (ord t).1 c₀ ≤ I.disutility (ord t).1 c) ∧
          (∀ c ∈ NH.image topChore, I.disutility (ord t).1 c₀ ≤ I.disutility (ord t).1 c)) ∧
    (∀ i ∉ NH, ∀ k ∉ NH,
      I.exclMinDisutility i (Y.bundle i) ≤ lam * I.bundleDisutility i (Y.bundle k)) ∧
    (∀ i ∉ NH, ∀ h ∈ NH,
      I.exclMinDisutility i (Y.bundle i) ≤ lam * I.disutility i (topChore h)) ∧
    (∀ i ∈ NH, ∀ k ∉ NH,
      I.exclMinDisutility i (Y.bundle i \ {topChore i}) ≤
        (lam - 1) * I.bundleDisutility i (Y.bundle k)) ∧
    (∀ i ∈ NH, ∀ h ∈ NH,
      I.exclMinDisutility i (Y.bundle i \ {topChore i}) ≤
        (lam - 1) * I.disutility i (topChore h))

theorem isOrderedWeaklyEFXFriendlyWith_iff {lam : ℝ} {Y : BundleAllocation n m}
    {NH : Finset (Fin n)} {topChore : Fin n → Fin m} {ord : Fin NH.card ≃ NH} :
    I.IsOrderedWeaklyEFXFriendlyWith lam Y NH topChore ord ↔
      Y.IsComplete ∧
        (∀ i : Fin n, (Y.bundle i).Nonempty) ∧
        (∀ i : Fin n, topChore i ∈ Y.bundle i ∧
          ∀ j ∈ Y.bundle i, I.disutility i j ≤ I.disutility i (topChore i)) ∧
        (∀ t : Fin NH.card,
          Y.bundle (ord t).1 \ {topChore (ord t).1} = ∅ ∨
            ∃ c₀ ∈ Y.bundle (ord t).1 \ {topChore (ord t).1},
              (∀ s : Fin NH.card, s ≤ t →
                ∀ c ∈ Y.bundle (ord s).1 \ {topChore (ord s).1},
                  I.disutility (ord t).1 c₀ ≤ I.disutility (ord t).1 c) ∧
              (∀ a ∉ NH, ∀ c ∈ Y.bundle a,
                I.disutility (ord t).1 c₀ ≤ I.disutility (ord t).1 c) ∧
              (∀ c ∈ NH.image topChore,
                I.disutility (ord t).1 c₀ ≤ I.disutility (ord t).1 c)) ∧
        (∀ i ∉ NH, ∀ k ∉ NH,
          I.exclMinDisutility i (Y.bundle i) ≤ lam * I.bundleDisutility i (Y.bundle k)) ∧
        (∀ i ∉ NH, ∀ h ∈ NH,
          I.exclMinDisutility i (Y.bundle i) ≤ lam * I.disutility i (topChore h)) ∧
        (∀ i ∈ NH, ∀ k ∉ NH,
          I.exclMinDisutility i (Y.bundle i \ {topChore i}) ≤
            (lam - 1) * I.bundleDisutility i (Y.bundle k)) ∧
        (∀ i ∈ NH, ∀ h ∈ NH,
          I.exclMinDisutility i (Y.bundle i \ {topChore i}) ≤
            (lam - 1) * I.disutility i (topChore h)) :=
  Iff.rfl

/-- Every literal weakly `λ`-EFX-friendly allocation (`def:weak-efx-friendly`) satisfies
`IsOrderedWeaklyEFXFriendlyWith` for every ordering `ord : Fin NH.card ≃ NH`. -/
theorem isOrderedWeaklyEFXFriendlyWith_of_isWeaklyEFXFriendlyWith {lam : ℝ}
    {Y : BundleAllocation n m} {NH : Finset (Fin n)} {topChore : Fin n → Fin m}
    (hY : I.IsWeaklyEFXFriendlyWith lam Y NH topChore) (ord : Fin NH.card ≃ NH) :
    I.IsOrderedWeaklyEFXFriendlyWith lam Y NH topChore ord := by
  obtain ⟨hComp, hNe, hTop, hLow, hP1, hP2, hP3, hP4⟩ := (I.isWeaklyEFXFriendlyWith_iff).1 hY
  rw [I.isOrderedWeaklyEFXFriendlyWith_iff]
  refine ⟨hComp, hNe, hTop, fun t ↦ Or.inr ?_, hP1, hP2, hP3, hP4⟩
  obtain ⟨c₀, hc₀, hlow⟩ := hLow (ord t).1 (ord t).2
  have hlow' := (I.isLowestChore_iff).1 hlow
  exact ⟨c₀, hc₀, fun _ _ c _ ↦ hlow' c, fun _ _ c _ ↦ hlow' c, fun c _ ↦ hlow' c⟩

private theorem phase2_ordered_weak_loop {lam : ℝ} (hlam : 1 ≤ lam)
    {Y : BundleAllocation n m} {NH : Finset (Fin n)} {topChore : Fin n → Fin m}
    {ord : Fin NH.card ≃ NH} (hY : I.IsOrderedWeaklyEFXFriendlyWith lam Y NH topChore ord) :
    let htop : ∀ i ∈ NH, topChore i ∈ Y.bundle i :=
      fun i _ ↦ (((I.isOrderedWeaklyEFXFriendlyWith_iff).1 hY).2.2.1 i).1
    let H := NH.image topChore
    let hcard := card_image_topChore htop
    let X : ℕ → BundleAllocation n m := I.phase2State lam Y NH topChore ord htop
    let prefixPool : ℕ → Finset (Fin m) := fun k ↦
      H ∪ (Finset.univ.filter fun a : Fin n ↦ a ∉ NH).biUnion Y.bundle ∪
        (Finset.univ.filter fun s : Fin NH.card ↦ s.val < k).biUnion
          fun s ↦ Y.bundle (ord s).1 \ {topChore (ord s).1}
    ∀ k ≤ NH.card,
      (X k).IsComplete ∧
      (∀ t : Fin NH.card, k ≤ t.val →
        (X k).bundle (ord t).1 =
          insert (I.phase1Pick NH H ord hcard t) (Y.bundle (ord t).1 \ {topChore (ord t).1})) ∧
      (∀ h : Fin n,
        (∃ c ∈ H, c ∈ (X k).bundle h) ∨ (∃ a ∉ NH, Y.bundle a ⊆ (X k).bundle h)) ∧
      (∀ h : Fin n, (h ∉ NH ∨ ∃ s : Fin NH.card, s.val < k ∧ h = (ord s).1) →
        (X k).bundle h ⊆ prefixPool k) ∧
      (∀ h : Fin n,
        (∃ s : Fin NH.card, s.val < k ∧ (X k).bundle h = {I.phase1Pick NH H ord hcard s}) ∨
        (h ∉ NH ∧ (X k).bundle h = Y.bundle h) ∨
        (∃ s : Fin NH.card, h = (ord s).1 ∧
          (X k).bundle h =
            insert (I.phase1Pick NH H ord hcard s) (Y.bundle h \ {topChore h})) ∨
        (∃ s : Fin NH.card, s.val < k ∧ h = (ord s).1 ∧
          I.exclMinDisutility h ((X k).bundle h) ≤
            lam * I.disutility h (I.phase1Pick NH H ord hcard s))) ∧
      (∀ h : Fin n, (h ∉ NH ∨ ∃ s : Fin NH.card, s.val < k ∧ h = (ord s).1) →
        I.IsLambdaEFXFor lam (X k) h) ∧
      (∀ t : Fin NH.card, Y.bundle (ord t).1 \ {topChore (ord t).1} = ∅ →
        ((X k).bundle (ord t).1).card = 1) := by
  intro htop H hcard X prefixPool
  obtain ⟨hYcomp, hYne, hYtop, hPrefMin, hP1, hP2, hP3, hP4⟩ :=
    (I.isOrderedWeaklyEFXFriendlyWith_iff).1 hY
  have hlam0 : 0 ≤ lam := by linarith
  have hlam_pos : 0 < lam := by linarith
  have hpool_mono : ∀ {a b : ℕ}, a ≤ b → prefixPool a ⊆ prefixPool b := by
    intro a b hab c hc
    rcases Finset.mem_union.1 hc with hc1 | hc2
    · exact Finset.mem_union_left _ hc1
    · refine Finset.mem_union_right _ ?_
      obtain ⟨s, hs, hcs⟩ := Finset.mem_biUnion.1 hc2
      exact Finset.mem_biUnion.2 ⟨s, Finset.mem_filter.2
        ⟨Finset.mem_univ s, lt_of_lt_of_le (Finset.mem_filter.1 hs).2 hab⟩, hcs⟩
  have hSi_le_of_struct : ∀ (B : Finset (Fin m)) (i : Fin n), i ∈ NH →
      ((∃ c ∈ H, c ∈ B) ∨ (∃ a ∉ NH, Y.bundle a ⊆ B)) →
      I.exclMinDisutility i (Y.bundle i \ {topChore i}) ≤
        (lam - 1) * I.bundleDisutility i B := by
    intro B i hiNH hst
    rcases hst with ⟨c, hcH, hcB⟩ | ⟨a, haN0, haB⟩
    · obtain ⟨h, hhNH, rfl⟩ := Finset.mem_image.1 hcH
      calc
        I.exclMinDisutility i (Y.bundle i \ {topChore i})
            ≤ (lam - 1) * I.disutility i (topChore h) := hP4 i hiNH h hhNH
        _ = (lam - 1) * I.bundleDisutility i {topChore h} := by rw [I.bundleDisutility_singleton]
        _ ≤ (lam - 1) * I.bundleDisutility i B :=
            mul_le_mul_of_nonneg_left
              (I.bundleDisutility_mono i (Finset.singleton_subset_iff.2 hcB)) (by linarith)
    · calc
        I.exclMinDisutility i (Y.bundle i \ {topChore i})
            ≤ (lam - 1) * I.bundleDisutility i (Y.bundle a) := hP3 i hiNH a haN0
        _ ≤ (lam - 1) * I.bundleDisutility i B :=
            mul_le_mul_of_nonneg_left (I.bundleDisutility_mono i haB) (by linarith)
  -- Helper: if `S_t` is nonempty, `exclMinDisutility (S_t ∪ T) = exclMinDisutility S_t + d(T)`
  -- for any `T ⊆ prefixPool t.val` disjoint from `S_t`.
  have hexcl_union : ∀ (t : Fin NH.card) (T : Finset (Fin m)),
      Disjoint (Y.bundle (ord t).1 \ {topChore (ord t).1}) T →
      T ⊆ prefixPool t.val →
      (Y.bundle (ord t).1 \ {topChore (ord t).1}).Nonempty →
      I.exclMinDisutility (ord t).1 ((Y.bundle (ord t).1 \ {topChore (ord t).1}) ∪ T) =
        I.exclMinDisutility (ord t).1 (Y.bundle (ord t).1 \ {topChore (ord t).1}) +
          I.bundleDisutility (ord t).1 T := by
    intro t T hdisj hTsub hSne
    rcases hPrefMin t with hEmp | ⟨c₀, hc₀S, hminS, hminN0, hminH⟩
    · exact absurd hEmp hSne.ne_empty
    · refine I.exclMinDisutility_union_of_min_in_left hdisj hc₀S fun c hc ↦ ?_
      rcases Finset.mem_union.1 hc with hcS | hcT
      · exact hminS t (le_refl t) c hcS
      · have hcpool := hTsub hcT
        rcases Finset.mem_union.1 hcpool with hc1 | hc2
        · rcases Finset.mem_union.1 hc1 with hcH | hcN0
          · exact hminH c hcH
          · obtain ⟨a, ha, hca⟩ := Finset.mem_biUnion.1 hcN0
            exact hminN0 a (Finset.mem_filter.1 ha).2 c hca
        · obtain ⟨s, hs, hcs⟩ := Finset.mem_biUnion.1 hc2
          exact hminS s (Nat.le_of_lt (Finset.mem_filter.1 hs).2) c hcs
  intro k hk
  induction k with
  | zero =>
    have hX0 : X 0 = I.phase1Alloc Y NH topChore ord htop :=
      I.phase2State_zero lam Y NH topChore ord htop
    refine ⟨I.isComplete_phase1Alloc htop hYcomp, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t _; exact I.phase1Alloc_bundle_ord htop t
    · intro h
      by_cases hh : h ∈ NH
      · left
        let t := ord.symm ⟨h, hh⟩
        have ht : (ord t).1 = h := congrArg Subtype.val (ord.apply_symm_apply ⟨h, hh⟩)
        refine ⟨I.phase1Pick NH H ord hcard t, I.phase1Pick_mem NH H ord hcard t, ?_⟩
        rw [hX0, ← ht, I.phase1Alloc_bundle_ord htop t]
        exact Finset.mem_insert_self _ _
      · right
        exact ⟨h, hh, by rw [hX0, I.phase1Alloc_bundle_notMem htop hh]⟩
    · intro h hh
      rcases hh with hhN0 | ⟨s, hs, _⟩
      · rw [hX0, I.phase1Alloc_bundle_notMem htop hhN0]
        intro c hc
        refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        exact Finset.mem_biUnion.2 ⟨h, Finset.mem_filter.2 ⟨Finset.mem_univ h, hhN0⟩, hc⟩
      · omega
    · intro h
      by_cases hh : h ∈ NH
      · right; right; left
        let t := ord.symm ⟨h, hh⟩
        have ht : (ord t).1 = h := congrArg Subtype.val (ord.apply_symm_apply ⟨h, hh⟩)
        refine ⟨t, ht.symm, ?_⟩
        rw [hX0, ← ht, I.phase1Alloc_bundle_ord htop t]
      · right; left
        exact ⟨hh, by rw [hX0, I.phase1Alloc_bundle_notMem htop hh]⟩
    · intro h hh
      rcases hh with hhN0 | ⟨s, hs, _⟩
      · rw [I.isLambdaEFXFor_iff_exclMin hlam0]
        intro q
        rw [hX0, I.phase1Alloc_bundle_notMem htop hhN0]
        by_cases hqNH : q ∈ NH
        · let t := ord.symm ⟨q, hqNH⟩
          have ht : (ord t).1 = q := congrArg Subtype.val (ord.apply_symm_apply ⟨q, hqNH⟩)
          obtain ⟨a, haNH, haEq⟩ := Finset.mem_image.1 (I.phase1Pick_mem NH H ord hcard t)
          calc
            I.exclMinDisutility h (Y.bundle h)
                ≤ lam * I.disutility h (topChore a) := hP2 h hhN0 a haNH
            _ = lam * I.bundleDisutility h {I.phase1Pick NH H ord hcard t} := by
                rw [haEq, I.bundleDisutility_singleton]
            _ ≤ lam * I.bundleDisutility h ((I.phase1Alloc Y NH topChore ord htop).bundle q) := by
                refine mul_le_mul_of_nonneg_left (I.bundleDisutility_mono h ?_) hlam0
                rw [← ht, I.phase1Alloc_bundle_ord htop t]
                exact Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)
        · rw [I.phase1Alloc_bundle_notMem htop hqNH]
          exact hP1 h hhN0 q hqNH
      · omega
    · intro t hEmp
      rw [hX0, I.phase1Alloc_bundle_ord htop t, hEmp]
      exact Finset.card_singleton _
  | succ k ih =>
    obtain ⟨hComp, hTail, hStruct, hPool, hHist, hEFX, hCard1⟩ := ih (by omega)
    have hklt : k < NH.card := by omega
    let t : Fin NH.card := ⟨k, hklt⟩
    let i : Fin n := (ord t).1
    let ji : Fin m := I.phase1Pick NH H ord hcard t
    let Si : Finset (Fin m) := Y.bundle i \ {topChore i}
    have hXi_eq : (X k).bundle i = insert ji Si := hTail t (le_refl k)
    have hji_not_Si : ji ∉ Si := I.phase1Pick_notMem_sdiff htop t t
    have hji_mem_Xi : ji ∈ (X k).bundle i := hXi_eq ▸ Finset.mem_insert_self _ _
    have hXsucc : X (k + 1) = I.phase2Step lam NH H ord hcard (X k) t :=
      I.phase2State_succ lam Y NH topChore ord htop hklt
    by_cases hiEFX : I.IsLambdaEFXFor lam (X k) i
    · have hEq : X (k + 1) = X k := by rw [hXsucc, I.phase2Step_of_isLambdaEFXFor hiEFX]
      rw [hEq]
      refine ⟨hComp, fun s hs ↦ hTail s (by omega), hStruct, ?_, ?_, ?_, hCard1⟩
      · intro h hh
        rcases hh with hhN0 | ⟨s, hs, rfl⟩
        · exact (hPool h (Or.inl hhN0)).trans (hpool_mono (Nat.le_succ k))
        · by_cases hsk : s.val < k
          · exact (hPool _ (Or.inr ⟨s, hsk, rfl⟩)).trans (hpool_mono (Nat.le_succ k))
          · have hseq : s = t := Fin.ext (show s.val = k by omega)
            rw [hseq, hXi_eq]
            intro c hc
            rcases Finset.mem_insert.1 hc with rfl | hcS
            · exact Finset.mem_union_left _
                (Finset.mem_union_left _ (I.phase1Pick_mem NH H ord hcard t))
            · exact Finset.mem_union_right _
                (Finset.mem_biUnion.2 ⟨t, Finset.mem_filter.2
                  ⟨Finset.mem_univ t, Nat.lt_succ_self k⟩, hcS⟩)
      · intro h
        rcases hHist h with ⟨s, hs, hB⟩ | hN0 | hUnt | ⟨s, hs, hO, hBd⟩
        · exact Or.inl ⟨s, by omega, hB⟩
        · exact Or.inr (Or.inl hN0)
        · exact Or.inr (Or.inr (Or.inl hUnt))
        · exact Or.inr (Or.inr (Or.inr ⟨s, by omega, hO, hBd⟩))
      · intro h hh
        rcases hh with hhN0 | ⟨s, hs, rfl⟩
        · exact hEFX h (Or.inl hhN0)
        · by_cases hsk : s.val < k
          · exact hEFX _ (Or.inr ⟨s, hsk, rfl⟩)
          · have hseq : s = t := Fin.ext (show s.val = k by omega)
            rw [hseq]; exact hiEFX
    · -- Swap occurs in step `t`, forcing `Si.Nonempty` (if `Si = ∅`, `|X^k_i| = 1`, already EFX)
      have hSi_ne : Si.Nonempty := by
        rcases Si.eq_empty_or_nonempty with hEmp | hNe
        · exfalso
          apply hiEFX
          refine I.isLambdaEFXFor_of_card_le_one hlam0 ?_
          rw [hXi_eq, hEmp]
          exact (Finset.card_singleton ji).le
        · exact hNe
      let l : Fin n := I.mostEnvied (X k) i
      obtain ⟨hil, hlt_excl⟩ := I.ne_mostEnvied_of_not_isLambdaEFXFor hlam hiEFX
      have hSwap : X (k + 1) = choreSwap (X k) i l ji hji_mem_Xi hil := by
        rw [hXsucc, I.phase2Step_of_not_isLambdaEFXFor hiEFX hji_mem_Xi hil]
      have hXi_excl : I.exclMinDisutility i ((X k).bundle i) =
          I.exclMinDisutility i Si + I.disutility i ji := by
        have hdisj_ji : Disjoint Si {ji} := Finset.disjoint_singleton_right.2 hji_not_Si
        have hsub_ji : ({ji} : Finset (Fin m)) ⊆ prefixPool k :=
          Finset.singleton_subset_iff.2
            (Finset.mem_union_left _ (Finset.mem_union_left _ (I.phase1Pick_mem NH H ord hcard t)))
        have hEq_un : (X k).bundle i = Si ∪ {ji} := by
          rw [hXi_eq, Finset.union_singleton]
        rw [hEq_un, hexcl_union t {ji} hdisj_ji hsub_ji hSi_ne, I.bundleDisutility_singleton]
      -- Prove `l ∉ {ord s | k ≤ s.val}`
      have hl_not_tail : ∀ s : Fin NH.card, k ≤ s.val → l ≠ (ord s).1 := by
        intro s hs hEq
        have hXs := hTail s hs
        have hji_le_js : I.disutility i ji ≤ I.disutility i (I.phase1Pick NH H ord hcard s) :=
          I.phase1Pick_le_of_le NH H ord hcard (show t ≤ s from hs)
        obtain ⟨a, haNH, haEq⟩ := Finset.mem_image.1 (I.phase1Pick_mem NH H ord hcard s)
        have hSi_le_js : I.exclMinDisutility i Si ≤
            (lam - 1) * I.disutility i (I.phase1Pick NH H ord hcard s) := by
          rw [← haEq]; exact hP4 i (ord t).2 a haNH
        have hdis_js : I.disutility i (I.phase1Pick NH H ord hcard s) ≤
            I.bundleDisutility i ((X k).bundle (ord s).1) := by
          rw [← I.bundleDisutility_singleton]
          refine I.bundleDisutility_mono i (Finset.singleton_subset_iff.2 ?_)
          rw [hXs]; exact Finset.mem_insert_self _ _
        have hle : I.exclMinDisutility i ((X k).bundle i) ≤
            lam * I.bundleDisutility i ((X k).bundle (ord s).1) := by
          rw [hXi_excl]; nlinarith
        dsimp only [l] at hEq
        rw [hEq] at hlt_excl
        linarith
      -- Therefore `l ∈ N_0 ∪ [k]`, so `(X k).bundle l ⊆ prefixPool k`!
      have hl_prev : l ∉ NH ∨ ∃ s : Fin NH.card, s.val < k ∧ l = (ord s).1 := by
        by_cases hlNH : l ∈ NH
        · right
          let s := ord.symm ⟨l, hlNH⟩
          have hs : (ord s).1 = l := congrArg Subtype.val (ord.apply_symm_apply ⟨l, hlNH⟩)
          refine ⟨s, ?_, hs.symm⟩
          by_contra hge
          exact hl_not_tail s (by omega) hs.symm
        · exact Or.inl hlNH
      have hXl_pool : (X k).bundle l ⊆ prefixPool k := hPool l hl_prev
      have hdisj_Si_Xl : Disjoint Si ((X k).bundle l) :=
        ((X k).pairwiseDisjoint hil).mono_left (hXi_eq ▸ Finset.subset_insert _ _)
      have hXsucc_i : (X (k + 1)).bundle i = Si ∪ (X k).bundle l := by
        rw [hSwap, choreSwap_bundle_left_eq_union, hXi_eq, Finset.insert_eq,
          Finset.union_sdiff_cancel_left (Finset.disjoint_singleton_left.2 hji_not_Si)]
      have hXsucc_l : (X (k + 1)).bundle l = {ji} := by rw [hSwap, choreSwap_bundle_right]
      have hXsucc_other : ∀ h : Fin n, h ≠ i → h ≠ l → (X (k + 1)).bundle h = (X k).bundle h :=
        fun h hhi hhl ↦ by rw [hSwap, choreSwap_bundle_other _ _ _ _ hhi hhl]
      have hexcl_Xsucc_i : I.exclMinDisutility i ((X (k + 1)).bundle i) =
          I.exclMinDisutility i Si + I.bundleDisutility i ((X k).bundle l) := by
        rw [hXsucc_i]
        exact hexcl_union t ((X k).bundle l) hdisj_Si_Xl hXl_pool hSi_ne
      have hSi_le_ji : I.exclMinDisutility i Si ≤ (lam - 1) * I.disutility i ji := by
        obtain ⟨a, haNH, haEq⟩ := Finset.mem_image.1 (I.phase1Pick_mem NH H ord hcard t)
        have hEq' : topChore a = ji := haEq
        rw [← hEq']; exact hP4 i (ord t).2 a haNH
      have hexcl_bound_ji : I.exclMinDisutility i ((X (k + 1)).bundle i) ≤
          lam * I.disutility i ji := by
        have hmul : lam * I.exclMinDisutility i ((X (k + 1)).bundle i) ≤
            lam * (lam * I.disutility i ji) := by
          rw [hexcl_Xsucc_i]
          rw [hXi_excl] at hlt_excl
          nlinarith
        exact le_of_mul_le_mul_left hmul hlam_pos
      have hi_EFX_succ : I.IsLambdaEFXFor lam (X (k + 1)) i := by
        rw [I.isLambdaEFXFor_iff_exclMin hlam0]
        intro h
        by_cases hhi : h = i
        · subst hhi
          exact (I.exclMinDisutility_le_bundleDisutility i _).trans
            (le_mul_of_one_le_left (I.bundleDisutility_nonneg i _) hlam)
        · by_cases hhl : h = l
          · subst hhl
            rw [hXsucc_l, I.bundleDisutility_singleton]
            exact hexcl_bound_ji
          · rw [hXsucc_other h hhi hhl, hexcl_Xsucc_i]
            have h1 : I.bundleDisutility i ((X k).bundle l) ≤
                I.bundleDisutility i ((X k).bundle h) :=
              I.bundleDisutility_mostEnvied_le (X k) i h
            have h2 : I.exclMinDisutility i Si ≤
                (lam - 1) * I.bundleDisutility i ((X k).bundle h) :=
              hSi_le_of_struct ((X k).bundle h) i (ord t).2 (hStruct h)
            linarith
      refine ⟨hSwap ▸ isComplete_choreSwap hji_mem_Xi hil hComp, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- (1) Tail untouched
        intro s hs
        have hsi : (ord s).1 ≠ i := fun hEq ↦ by
          have : s.val = k := congrArg Fin.val (ord.injective (Subtype.ext hEq))
          omega
        have hsl : (ord s).1 ≠ l := (hl_not_tail s (by omega)).symm
        rw [hXsucc_other (ord s).1 hsi hsl]
        exact hTail s (by omega)
      · -- (2) Structural lower bound
        intro h
        by_cases hhi : h = i
        · subst hhi
          rcases hStruct l with ⟨c, hcH, hcl⟩ | ⟨a, haN0, hal⟩
          · left; exact ⟨c, hcH, hXsucc_i ▸ Finset.mem_union_right _ hcl⟩
          · right; exact ⟨a, haN0, hal.trans (hXsucc_i ▸ Finset.subset_union_right)⟩
        · by_cases hhl : h = l
          · subst hhl
            left
            exact ⟨ji, I.phase1Pick_mem NH H ord hcard t, hXsucc_l ▸ Finset.mem_singleton_self ji⟩
          · rw [hXsucc_other h hhi hhl]
            exact hStruct h
      · -- (3) Prefix pool containment
        intro h hh
        by_cases hhi : h = i
        · subst hhi
          rw [hXsucc_i]
          refine Finset.union_subset ?_ (hXl_pool.trans (hpool_mono (Nat.le_succ k)))
          intro c hc
          exact Finset.mem_union_right _
            (Finset.mem_biUnion.2 ⟨t, Finset.mem_filter.2
              ⟨Finset.mem_univ t, Nat.lt_succ_self k⟩, hc⟩)
        · by_cases hhl : h = l
          · subst hhl
            rw [hXsucc_l]
            exact Finset.singleton_subset_iff.2
              (Finset.mem_union_left _
                (Finset.mem_union_left _ (I.phase1Pick_mem NH H ord hcard t)))
          · rw [hXsucc_other h hhi hhl]
            have hh_prev : h ∉ NH ∨ ∃ s : Fin NH.card, s.val < k ∧ h = (ord s).1 := by
              rcases hh with hhN0 | ⟨s, hs, rfl⟩
              · exact Or.inl hhN0
              · right
                refine ⟨s, ?_, rfl⟩
                by_contra hge
                exact hhi (congrArg (fun x ↦ (ord x).1) (Fin.ext (show s.val = k by omega) : s = t))
            exact (hPool h hh_prev).trans (hpool_mono (Nat.le_succ k))
      · -- (4) History dichotomy
        intro h
        by_cases hhi : h = i
        · subst hhi
          right; right; right
          exact ⟨t, Nat.lt_succ_self k, rfl, hexcl_bound_ji⟩
        · by_cases hhl : h = l
          · subst hhl
            left; exact ⟨t, Nat.lt_succ_self k, hXsucc_l⟩
          · rw [hXsucc_other h hhi hhl]
            rcases hHist h with ⟨s, hs, hB⟩ | hN0 | hUnt | ⟨s, hs, hO, hBd⟩
            · exact Or.inl ⟨s, by omega, hB⟩
            · exact Or.inr (Or.inl hN0)
            · exact Or.inr (Or.inr (Or.inl hUnt))
            · exact Or.inr (Or.inr (Or.inr ⟨s, by omega, hO, hBd⟩))
      · -- (5) Processed agents are `λ`-EFX
        intro h hh
        by_cases hhi : h = i
        · subst hhi; exact hi_EFX_succ
        · by_cases hhl : h = l
          · subst hhl
            refine I.isLambdaEFXFor_of_card_le_one hlam0 ?_
            rw [hXsucc_l, Finset.card_singleton]
          · have hh_prev : h ∉ NH ∨ ∃ s : Fin NH.card, s.val < k ∧ h = (ord s).1 := by
              rcases hh with hhN0 | ⟨s, hs, rfl⟩
              · exact Or.inl hhN0
              · right
                refine ⟨s, ?_, rfl⟩
                by_contra hge
                exact hhi (congrArg (fun x ↦ (ord x).1) (Fin.ext (show s.val = k by omega) : s = t))
            have hhEFX_prev : I.IsLambdaEFXFor lam (X k) h := hEFX h hh_prev
            have hXh_eq : (X (k + 1)).bundle h = (X k).bundle h := hXsucc_other h hhi hhl
            rw [I.isLambdaEFXFor_iff_exclMin hlam0]
            intro q
            rw [hXh_eq]
            by_cases hql : q = l
            · subst hql
              rw [hXsucc_l, I.bundleDisutility_singleton]
              rcases hHist h with ⟨s, _, hB⟩ | ⟨hhN0, hB⟩ | ⟨s, hO, hB⟩ | ⟨s, hs, hO, hBd⟩
              · rw [hB, I.exclMinDisutility_singleton]
                exact mul_nonneg hlam0 (I.disutility_pos h ji).le
              · obtain ⟨a, haNH, haEq⟩ := Finset.mem_image.1 (I.phase1Pick_mem NH H ord hcard t)
                have hEq' : topChore a = ji := haEq
                rw [hB, ← hEq']
                exact hP2 h hhN0 a haNH
              · have hsk : s.val < k := by
                  rcases hh_prev with hhN0 | ⟨s', hs', hO'⟩
                  · exact absurd (hO ▸ (ord s).2) hhN0
                  · exact (ord.injective (Subtype.ext (hO.symm.trans hO'))) ▸ hs'
                rcases (Y.bundle h \ {topChore h}).eq_empty_or_nonempty with hEmp | hSne
                · rw [hB, hEmp]
                  change I.exclMinDisutility h {I.phase1Pick NH H ord hcard s} ≤ _
                  rw [I.exclMinDisutility_singleton]
                  exact mul_nonneg hlam0 (I.disutility_pos h ji).le
                · have hjs_le_ji : I.disutility h (I.phase1Pick NH H ord hcard s) ≤
                      I.disutility h ji := by
                    rw [hO]
                    exact I.phase1Pick_le_of_le NH H ord hcard (show s ≤ t from Nat.le_of_lt hsk)
                  obtain ⟨a, haNH, haEq⟩ := Finset.mem_image.1 (I.phase1Pick_mem NH H ord hcard t)
                  have hSh_le : I.exclMinDisutility h (Y.bundle h \ {topChore h}) ≤
                      (lam - 1) * I.disutility h ji := by
                    have hEq' : topChore a = ji := haEq
                    rw [← hEq']; exact hP4 h (hO ▸ (ord s).2) a haNH
                  have hdisj_js : Disjoint (Y.bundle h \ {topChore h})
                      {I.phase1Pick NH H ord hcard s} := by
                    rw [Finset.disjoint_singleton_right, hO]
                    exact I.phase1Pick_notMem_sdiff htop s s
                  have hsub_js : ({I.phase1Pick NH H ord hcard s} : Finset (Fin m)) ⊆
                      prefixPool s.val :=
                    Finset.singleton_subset_iff.2
                      (Finset.mem_union_left _
                        (Finset.mem_union_left _ (I.phase1Pick_mem NH H ord hcard s)))
                  have hXh_excl : I.exclMinDisutility h ((X k).bundle h) =
                      I.exclMinDisutility h (Y.bundle h \ {topChore h}) +
                        I.disutility h (I.phase1Pick NH H ord hcard s) := by
                    rw [hB, ← Finset.union_singleton, hO]
                    simpa only [I.bundleDisutility_singleton] using
                      hexcl_union s {I.phase1Pick NH H ord hcard s}
                        (hO ▸ hdisj_js) hsub_js (hO ▸ hSne)
                  rw [hXh_excl]
                  linarith
              · have hjs_le_ji : I.disutility h (I.phase1Pick NH H ord hcard s) ≤
                    I.disutility h ji := by
                  rw [hO]
                  exact I.phase1Pick_le_of_le NH H ord hcard (show s ≤ t from Nat.le_of_lt hs)
                exact hBd.trans (mul_le_mul_of_nonneg_left hjs_le_ji hlam0)
            · by_cases hqi : q = i
              · subst hqi
                calc
                  I.exclMinDisutility h ((X k).bundle h)
                      ≤ lam * I.bundleDisutility h ((X k).bundle l) :=
                        (I.isLambdaEFXFor_iff_exclMin hlam0).1 hhEFX_prev l
                  _ ≤ lam * I.bundleDisutility h ((X (k + 1)).bundle i) :=
                        mul_le_mul_of_nonneg_left
                          (I.bundleDisutility_mono h (hXsucc_i ▸ Finset.subset_union_right)) hlam0
              · rw [hXsucc_other q hqi hql]
                exact (I.isLambdaEFXFor_iff_exclMin hlam0).1 hhEFX_prev q
      · -- (6) Agents with `S_s = ∅` keep singleton bundles forever!
        intro s hsEmp
        by_cases hsi : (ord s).1 = i
        · exfalso
          rw [hsi] at hsEmp
          exact hSi_ne.ne_empty hsEmp
        · by_cases hsl : (ord s).1 = l
          · rw [hsl, hXsucc_l, Finset.card_singleton]
          · rw [hXsucc_other (ord s).1 hsi hsl]
            exact hCard1 s hsEmp

/-- Unified ordered prefix-minimum framework theorem: Algorithm 1 returns a complete `λ`-EFX
allocation on any `IsOrderedWeaklyEFXFriendlyWith` input (`λ ≥ 1`), and every agent `ord t`
with empty low bundle `Y_{ord t} \ {topChore (ord t)} = ∅` ends with a singleton bundle. -/
theorem ordered_weak_framework_theorem {lam : ℝ} (hlam : 1 ≤ lam)
    {Y : BundleAllocation n m} {NH : Finset (Fin n)} {topChore : Fin n → Fin m}
    {ord : Fin NH.card ≃ NH} (hY : I.IsOrderedWeaklyEFXFriendlyWith lam Y NH topChore ord) :
    let htop : ∀ i ∈ NH, topChore i ∈ Y.bundle i :=
      fun i _ ↦ (((I.isOrderedWeaklyEFXFriendlyWith_iff).1 hY).2.2.1 i).1
    (I.algMain lam Y NH topChore ord htop).IsComplete ∧
      I.IsLambdaEFX lam (I.algMain lam Y NH topChore ord htop) ∧
      (∀ h : Fin n, ((I.algMain lam Y NH topChore ord htop).bundle h).Nonempty) ∧
      (∀ t : Fin NH.card, Y.bundle (ord t).1 \ {topChore (ord t).1} = ∅ →
        ((I.algMain lam Y NH topChore ord htop).bundle (ord t).1).card = 1) := by
  intro htop
  have hfin := I.phase2_ordered_weak_loop hlam hY NH.card (le_refl _)
  refine ⟨hfin.1, (I.isLambdaEFX_iff).2 fun h ↦ hfin.2.2.2.2.2.1 h ?_, fun h ↦ ?_, hfin.2.2.2.2.2.2⟩
  · by_cases hh : h ∈ NH
    · right
      let s := ord.symm ⟨h, hh⟩
      exact ⟨s, s.isLt, (congrArg Subtype.val (ord.apply_symm_apply ⟨h, hh⟩)).symm⟩
    · exact Or.inl hh
  · rcases hfin.2.2.1 h with ⟨c, _, hc⟩ | ⟨a, _, haSub⟩
    · exact ⟨c, hc⟩
    · exact (((I.isOrderedWeaklyEFXFriendlyWith_iff).1 hY).2.1 a).mono haSub

/-- **Theorem 3 (`thm:strong`, `main.tex:454-459`)**: Given a weakly `λ`-EFX-friendly allocation
`Y` (`λ ≥ 1`), Algorithm 1 returns a complete `λ`-EFX allocation (in `2 |N_H| ≤ 2n` iterations). -/
theorem strong_framework_theorem {lam : ℝ} (hlam : 1 ≤ lam)
    {Y : BundleAllocation n m} {NH : Finset (Fin n)} {topChore : Fin n → Fin m}
    (hY : I.IsWeaklyEFXFriendlyWith lam Y NH topChore) (ord : Fin NH.card ≃ NH) :
    let htop : ∀ i ∈ NH, topChore i ∈ Y.bundle i :=
      fun i _ ↦ (((I.isWeaklyEFXFriendlyWith_iff).1 hY).2.2.1 i).1
    (I.algMain lam Y NH topChore ord htop).IsComplete ∧
      I.IsLambdaEFX lam (I.algMain lam Y NH topChore ord htop) := by
  intro htop
  have hord := I.isOrderedWeaklyEFXFriendlyWith_of_isWeaklyEFXFriendlyWith hY ord
  have hres := I.ordered_weak_framework_theorem hlam hord
  exact ⟨hres.1, hres.2.1⟩

/-- Existential corollary of **Theorem 3 (`thm:strong`, `main.tex:454-459`)**: if a weakly
`λ`-EFX-friendly allocation exists (`λ ≥ 1`), then a complete `λ`-EFX allocation exists. -/
theorem exists_lambdaEFX_of_isWeaklyEFXFriendly {lam : ℝ} (hlam : 1 ≤ lam)
    {Y : BundleAllocation n m} (hY : I.IsWeaklyEFXFriendly lam Y) :
    ∃ X : BundleAllocation n m, X.IsComplete ∧ I.IsLambdaEFX lam X := by
  obtain ⟨NH, topChore, hY'⟩ := (I.isWeaklyEFXFriendly_iff).1 hY
  obtain ⟨ord⟩ : Nonempty (Fin NH.card ≃ NH) :=
    ⟨(Fintype.equivFinOfCardEq (Fintype.card_coe NH)).symm⟩
  let htop : ∀ i ∈ NH, topChore i ∈ Y.bundle i :=
    fun i _ ↦ (((I.isWeaklyEFXFriendlyWith_iff).1 hY').2.2.1 i).1
  exact ⟨I.algMain lam Y NH topChore ord htop, I.strong_framework_theorem hlam hY' ord⟩

/-- Phase 2 invariant helper exposing the `X^k` bundle of untouched agents `ord t` (`k ≤ t.val`)
and the `exclMinDisutility` bound, used for verifying MPB preservation on bivalued instances. -/
theorem phase2State_weak_tail {lam : ℝ} (hlam : 1 ≤ lam)
    {Y : BundleAllocation n m} {NH : Finset (Fin n)} {topChore : Fin n → Fin m}
    (hY : I.IsWeaklyEFXFriendlyWith lam Y NH topChore) (ord : Fin NH.card ≃ NH)
    {k : ℕ} (hk : k ≤ NH.card) (t : Fin NH.card) (hkt : k ≤ t.val) :
    let htop : ∀ i ∈ NH, topChore i ∈ Y.bundle i :=
      fun i _ ↦ (((I.isWeaklyEFXFriendlyWith_iff).1 hY).2.2.1 i).1
    (I.phase2State lam Y NH topChore ord htop k).bundle (ord t).1 =
      insert (I.phase1Pick NH (NH.image topChore) ord (card_image_topChore htop) t)
        (Y.bundle (ord t).1 \ {topChore (ord t).1}) :=
  (I.phase2_ordered_weak_loop hlam
    (I.isOrderedWeaklyEFXFriendlyWith_of_isWeaklyEFXFriendlyWith hY ord) k hk).2.1 t hkt

end ChoreInstance

end Papers.arxiv_2507_19461
