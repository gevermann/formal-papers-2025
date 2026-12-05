module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chijul B. Tripathy, "The Bottleneck Birthday
   Problem", arXiv:2512.00101 (v2), https://arxiv.org/abs/2512.00101. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2512_00101.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.NormNum

/-!
# Restricted Stirling Numbers of the Second Kind and BBP Stirling Formula

This module formalizes Section 3.3 and Section 3.4 of Chijul B. Tripathy,
*The Bottleneck Birthday Problem* (`arXiv:2512.00101` v2):

- Unlabeled set partitions `setPartitions n k` and $r$-restricted set partitions
  `restrictedSetPartitions n k r` of `Fin n` into `k` nonempty subsets of size at most `r`,
  defined over Mathlib's `Finpartition (Finset.univ : Finset (Fin n))`.
- $r$-restricted Stirling numbers of the second kind `restrictedStirling2 n k r`
  (${n \brace k}_{\le r}$), connection to `Nat.stirlingSecond n k` (${n \brace k}$) and its
  piecewise recurrence, base cases, diagonal identity ${n \brace n}_{\le r} = 1$, and exact
  examples ${4 \brace 2} = 7$ (`stirlingSecond_four_two`), ${4 \brace 2}_{\le 3} = 7`,
  ${5 \brace 2}_{\le 3} = 10$, and ${5 \brace 3}_{\le 3} = 25$.
- Fiber-partition identity `(surjectiveBoundedConfigs k n r).card = k! * {n \brace k}_{\le r}`,
  three-term recurrence for `restrictedStirling2`, and exact-$k$-day count `countingWays m n k r`.
- Section 3.4 formulas `configCount_eq_sum_restrictedStirling2` and
  `bbpProb_eq_sum_restrictedStirling2`.
-/

public section

namespace Papers.arxiv_2512_00101

open scoped BigOperators

/-! ### Unlabeled Set Partitions & $r$-Restricted Stirling Numbers of the Second Kind -/

/-- Unlabeled partitions of `Fin n` into `k` nonempty blocks each of size at most `r`. -/
noncomputable def restrictedSetPartitions (n k r : ℕ) :
    Finset (Finpartition (Finset.univ : Finset (Fin n))) :=
  Finset.univ.filter (fun P => P.parts.card = k ∧ ∀ B ∈ P.parts, B.card ≤ r)

/-- Unlabeled partitions of `Fin n` into `k` nonempty blocks (unrestricted block size). -/
noncomputable def setPartitions (n k : ℕ) :
    Finset (Finpartition (Finset.univ : Finset (Fin n))) :=
  Finset.univ.filter (fun P => P.parts.card = k)

/-- The $r$-restricted Stirling number of the second kind ${n \brace k}_{\le r}$ (`Section 3.3`),
counting unlabeled partitions of `n` distinct objects into `k` nonempty subsets of size `≤ r`. -/
noncomputable def restrictedStirling2 (n k r : ℕ) : ℕ :=
  (restrictedSetPartitions n k r).card

theorem restrictedStirling2_eq_card (n k r : ℕ) :
    restrictedStirling2 n k r = (restrictedSetPartitions n k r).card := by
  rfl

theorem mem_restrictedSetPartitions {n k r : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} :
    P ∈ restrictedSetPartitions n k r ↔
      P.parts.card = k ∧ ∀ B ∈ P.parts, B.card ≤ r := by
  simp [restrictedSetPartitions]

theorem mem_setPartitions {n k : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} :
    P ∈ setPartitions n k ↔ P.parts.card = k := by
  simp [setPartitions]

theorem restrictedSetPartitions_eq_setPartitions_of_le {n k r : ℕ} (hn : n ≤ r) :
    restrictedSetPartitions n k r = setPartitions n k := by
  ext P
  rw [mem_restrictedSetPartitions, mem_setPartitions]
  constructor
  · exact And.left
  · intro hcard
    refine ⟨hcard, fun B _ => ?_⟩
    exact (Finset.card_le_univ B).trans (by rw [Fintype.card_fin]; exact hn)

theorem restrictedStirling2_eq_card_setPartitions_of_le {n k r : ℕ} (hn : n ≤ r) :
    restrictedStirling2 n k r = (setPartitions n k).card := by
  rw [restrictedStirling2_eq_card, restrictedSetPartitions_eq_setPartitions_of_le hn]

/-! ### Base Cases & Bounds for `restrictedStirling2` -/

@[simp]
theorem restrictedStirling2_zero_zero (r : ℕ) : restrictedStirling2 0 0 r = 1 := by
  let P₀ : Finpartition (Finset.univ : Finset (Fin 0)) :=
    (Finpartition.empty (Finset (Fin 0))).copy Finset.univ_eq_empty.symm
  have huniv : restrictedSetPartitions 0 0 r = {P₀} := by
    ext P
    rw [mem_restrictedSetPartitions, Finset.mem_singleton]
    constructor
    · intro _
      apply Finpartition.ext
      rw [Finpartition.parts_eq_empty_iff.mpr Finset.univ_eq_empty,
        Finpartition.parts_eq_empty_iff.mpr Finset.univ_eq_empty]
    · rintro rfl
      simp [P₀]
  rw [restrictedStirling2_eq_card, huniv, Finset.card_singleton]

@[simp]
theorem restrictedStirling2_zero_left {k : ℕ} (hk : 0 < k) (r : ℕ) :
    restrictedStirling2 0 k r = 0 := by
  rw [restrictedStirling2_eq_card]
  refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_)
  intro P hP
  rw [mem_restrictedSetPartitions] at hP
  have hempty : P.parts = ∅ := Finpartition.parts_eq_empty_iff.mpr Finset.univ_eq_empty
  rw [hempty, Finset.card_empty] at hP
  omega

@[simp]
theorem restrictedStirling2_zero_right {n : ℕ} (hn : 0 < n) (r : ℕ) :
    restrictedStirling2 n 0 r = 0 := by
  rw [restrictedStirling2_eq_card]
  refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_)
  intro P hP
  rw [mem_restrictedSetPartitions] at hP
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hpne : P.parts.Nonempty := P.parts_nonempty hne.ne_empty
  have hpos : 0 < P.parts.card := Finset.card_pos.mpr hpne
  omega

theorem restrictedStirling2_eq_zero_of_gt_mul {n k r : ℕ} (h : k * r < n) :
    restrictedStirling2 n k r = 0 := by
  rw [restrictedStirling2_eq_card]
  refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_)
  intro P hP
  rcases mem_restrictedSetPartitions.mp hP with ⟨hcard, hle⟩
  have hsum : n = ∑ B ∈ P.parts, B.card := by
    rw [P.sum_card_parts, Finset.card_univ, Fintype.card_fin]
  have hbound : ∑ B ∈ P.parts, B.card ≤ ∑ _B ∈ P.parts, r := Finset.sum_le_sum hle
  simp only [Finset.sum_const, hcard, smul_eq_mul] at hbound
  omega

theorem restrictedStirling2_eq_zero_of_lt {n k r : ℕ} (h : n < k) :
    restrictedStirling2 n k r = 0 := by
  rw [restrictedStirling2_eq_card]
  refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_)
  intro P hP
  have hcard : P.parts.card = k := (mem_restrictedSetPartitions.mp hP).1
  have hle : P.parts.card ≤ n := by
    simpa [Finset.card_univ, Fintype.card_fin] using P.card_parts_le_card
  omega

/-! ### Surjective Bounded Configurations & Fiber-Partition Bijection -/

/-- Configurations of `n` people onto `k` days that are surjective (every day occupied) and
respect cap `r`. -/
def surjectiveBoundedConfigs (k n r : ℕ) : Finset (BirthdayConfig k n) :=
  (bottleneckConfigs k n r).filter Function.Surjective

theorem mem_surjectiveBoundedConfigs {k n r : ℕ} {ω : BirthdayConfig k n} :
    ω ∈ surjectiveBoundedConfigs k n r ↔ RespectsBottleneck r ω ∧ Function.Surjective ω := by
  simp [surjectiveBoundedConfigs]

theorem surjective_iff_one_le_dayOccupancy {k n : ℕ} {ω : BirthdayConfig k n} :
    Function.Surjective ω ↔ ∀ j : Fin k, 1 ≤ dayOccupancy ω j := by
  constructor
  · intro hsurj j
    rw [dayOccupancy_eq_card_filter]
    obtain ⟨i, hi⟩ := hsurj j
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  · intro hpos j
    have hne : (Finset.univ.filter (fun i : Fin n => ω i = j)).Nonempty := by
      apply Finset.card_pos.mp
      rw [← dayOccupancy_eq_card_filter]
      exact hpos j
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩

/-- The fiber subset $\{i \in \mathrm{Fin}\,n \mid \omega(i) = j\}$ of day `j`. -/
def fiberBlock {k n : ℕ} (ω : BirthdayConfig k n) (j : Fin k) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => ω i = j)

@[simp]
theorem mem_fiberBlock {k n : ℕ} {ω : BirthdayConfig k n} {j : Fin k} {i : Fin n} :
    i ∈ fiberBlock ω j ↔ ω i = j := by
  simp [fiberBlock]

@[simp]
theorem card_fiberBlock {k n : ℕ} (ω : BirthdayConfig k n) (j : Fin k) :
    (fiberBlock ω j).card = dayOccupancy ω j :=
  (dayOccupancy_eq_card_filter ω j).symm

/-- Unlabeled partition induced by the nonempty fibers of a configuration `ω`. -/
def fiberPartition {k n : ℕ} (ω : BirthdayConfig k n) :
    Finpartition (Finset.univ : Finset (Fin n)) :=
  Finpartition.ofExistsUnique ((Finset.univ.image (fiberBlock ω)).filter Finset.Nonempty)
    (fun _ _ => Finset.subset_univ _)
    (fun i _ => by
      refine ⟨fiberBlock ω (ω i), ?_, ?_⟩
      · refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩,
          mem_fiberBlock.mpr rfl⟩
        exact ⟨i, mem_fiberBlock.mpr rfl⟩
      · rintro B ⟨hB, hiB⟩
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hB).1 with ⟨j, _, rfl⟩
        have hij : ω i = j := mem_fiberBlock.mp hiB
        subst hij
        rfl)
    (by
      simp only [Finset.mem_filter, not_and]
      intro _
      exact Finset.not_nonempty_empty)

theorem parts_fiberPartition {k n : ℕ} (ω : BirthdayConfig k n) :
    (fiberPartition ω).parts = (Finset.univ.image (fiberBlock ω)).filter Finset.Nonempty := by
  rfl

theorem parts_fiberPartition_of_surjective {k n : ℕ} {ω : BirthdayConfig k n}
    (hsurj : Function.Surjective ω) :
    (fiberPartition ω).parts = Finset.univ.image (fiberBlock ω) := by
  rw [parts_fiberPartition]
  ext B
  simp only [Finset.mem_filter, and_iff_left_iff_imp]
  intro hB
  rcases Finset.mem_image.mp hB with ⟨j, _, rfl⟩
  obtain ⟨i, hi⟩ := hsurj j
  exact ⟨i, mem_fiberBlock.mpr hi⟩

theorem fiberBlock_injective_of_surjective {k n : ℕ} {ω : BirthdayConfig k n}
    (hsurj : Function.Surjective ω) : Function.Injective (fiberBlock ω) := by
  intro j₁ j₂ heq
  obtain ⟨i, hi⟩ := hsurj j₁
  have hmem : i ∈ fiberBlock ω j₁ := mem_fiberBlock.mpr hi
  rw [heq] at hmem
  exact hi.symm.trans (mem_fiberBlock.mp hmem)

theorem fiberPartition_mem_restrictedSetPartitions {k n r : ℕ} {ω : BirthdayConfig k n}
    (hω : ω ∈ surjectiveBoundedConfigs k n r) :
    fiberPartition ω ∈ restrictedSetPartitions n k r := by
  rcases mem_surjectiveBoundedConfigs.mp hω with ⟨hbott, hsurj⟩
  rw [mem_restrictedSetPartitions, parts_fiberPartition_of_surjective hsurj]
  have hinj := fiberBlock_injective_of_surjective hsurj
  refine ⟨?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · intro B hB
    rcases Finset.mem_image.mp hB with ⟨j, _, rfl⟩
    rw [card_fiberBlock]
    exact respectsBottleneck_iff.mp hbott j

/-- Construct a configuration `Fin n → Fin k` from an enumeration `e : Fin k ≃ ↥P.parts` of
`P.parts`. -/
def configOfBlockEquiv {n k : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (e : Fin k ≃ ↥P.parts) : BirthdayConfig k n :=
  fun i => e.symm ⟨P.part i, P.part_mem.mpr (Finset.mem_univ i)⟩

theorem configOfBlockEquiv_eq_iff {n k : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} (e : Fin k ≃ ↥P.parts)
    (i : Fin n) (j : Fin k) :
    configOfBlockEquiv P e i = j ↔ i ∈ (e j).1 := by
  constructor
  · intro heq
    have hsub : ⟨P.part i, P.part_mem.mpr (Finset.mem_univ i)⟩ = e j :=
      e.symm_apply_eq.mp heq
    have hpart : P.part i = (e j).1 := congr_arg Subtype.val hsub
    rw [← hpart]
    exact P.mem_part (Finset.mem_univ i)
  · intro hij
    have hpart : P.part i = (e j).1 := P.part_eq_of_mem (e j).2 hij
    apply e.symm_apply_eq.mpr
    exact Subtype.ext hpart

theorem fiberBlock_configOfBlockEquiv {n k : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} (e : Fin k ≃ ↥P.parts) (j : Fin k) :
    fiberBlock (configOfBlockEquiv P e) j = (e j).1 := by
  ext i
  simp [configOfBlockEquiv_eq_iff e]

theorem configOfBlockEquiv_mem_surjectiveBoundedConfigs {n k r : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))}
    (hP : P ∈ restrictedSetPartitions n k r) (e : Fin k ≃ ↥P.parts) :
    configOfBlockEquiv P e ∈ surjectiveBoundedConfigs k n r := by
  have hle : ∀ B ∈ P.parts, B.card ≤ r := (mem_restrictedSetPartitions.mp hP).2
  rw [mem_surjectiveBoundedConfigs, respectsBottleneck_iff, surjective_iff_one_le_dayOccupancy]
  constructor
  · intro j
    rw [← card_fiberBlock, fiberBlock_configOfBlockEquiv e j]
    exact hle (e j).1 (e j).2
  · intro j
    rw [← card_fiberBlock, fiberBlock_configOfBlockEquiv e j]
    exact Finset.card_pos.mpr (P.nonempty_of_mem_parts (e j).2)

theorem fiberPartition_configOfBlockEquiv {n k : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} (e : Fin k ≃ ↥P.parts) :
    fiberPartition (configOfBlockEquiv P e) = P := by
  have hsurj : Function.Surjective (configOfBlockEquiv P e) := by
    rw [surjective_iff_one_le_dayOccupancy]
    intro j
    rw [← card_fiberBlock, fiberBlock_configOfBlockEquiv e j]
    exact Finset.card_pos.mpr (P.nonempty_of_mem_parts (e j).2)
  apply Finpartition.ext
  rw [parts_fiberPartition_of_surjective hsurj]
  ext B
  simp only [Finset.mem_image, Finset.mem_univ, true_and, fiberBlock_configOfBlockEquiv e]
  constructor
  · rintro ⟨j, rfl⟩
    exact (e j).2
  · intro hB
    exact ⟨e.symm ⟨B, hB⟩, by simp⟩

/-- Number of surjective `r`-bounded configurations of `n` people onto `k` days equals
$k! {n \brace k}_{\le r}$ (`Section 3.4`, line 290). -/
theorem card_surjectiveBoundedConfigs (k n r : ℕ) :
    (surjectiveBoundedConfigs k n r).card = k.factorial * restrictedStirling2 n k r := by
  have hmaps :
      ∀ ω ∈ surjectiveBoundedConfigs k n r, fiberPartition ω ∈ restrictedSetPartitions n k r :=
    fun _ hω => fiberPartition_mem_restrictedSetPartitions hω
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  rw [hfib, restrictedStirling2_eq_card]
  have hconst :
      ∀ P ∈ restrictedSetPartitions n k r,
        ((surjectiveBoundedConfigs k n r).filter (fun ω => fiberPartition ω = P)).card =
          k.factorial := by
    intro P hP
    have hP_card : Fintype.card ↥P.parts = k := by
      rw [Fintype.card_coe]
      exact (mem_restrictedSetPartitions.mp hP).1
    have hperm_card : (Finset.univ : Finset (Fin k ≃ ↥P.parts)).card = k.factorial := by
      rw [Finset.card_univ]
      let eP : ↥P.parts ≃ Fin k := Fintype.equivFinOfCardEq hP_card
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin k)) eP),
        Fintype.card_perm, Fintype.card_fin]
    rw [← hperm_card]
    symm
    refine Finset.card_bij
      (fun e _ => configOfBlockEquiv P e) ?_ ?_ ?_
    · intro e _
      exact Finset.mem_filter.mpr
        ⟨configOfBlockEquiv_mem_surjectiveBoundedConfigs hP e,
          fiberPartition_configOfBlockEquiv e⟩
    · intro e₁ _ e₂ _ heq
      apply Equiv.ext
      intro j
      apply Subtype.ext
      have hfb₁ := fiberBlock_configOfBlockEquiv e₁ j
      have hfb₂ := fiberBlock_configOfBlockEquiv e₂ j
      rw [heq] at hfb₁
      exact hfb₁.symm.trans hfb₂
    · intro ω hω
      rcases Finset.mem_filter.mp hω with ⟨hω_surj, hω_part⟩
      rcases mem_surjectiveBoundedConfigs.mp hω_surj with ⟨_, hsurj⟩
      have hinj_fb := fiberBlock_injective_of_surjective hsurj
      have hparts : (fiberPartition ω).parts = P.parts := congr_arg Finpartition.parts hω_part
      rw [parts_fiberPartition_of_surjective hsurj] at hparts
      let f : Fin k → ↥P.parts := fun j =>
        ⟨fiberBlock ω j, hparts ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
      have hf_inj : Function.Injective f := fun j₁ j₂ h => hinj_fb (congr_arg Subtype.val h)
      have hf_bij : Function.Bijective f :=
        (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by rw [Fintype.card_fin, hP_card]⟩
      let eω : Fin k ≃ ↥P.parts := Equiv.ofBijective f hf_bij
      refine ⟨eω, Finset.mem_univ _, ?_⟩
      funext i
      refine (configOfBlockEquiv_eq_iff eω i (ω i)).mpr ?_
      change i ∈ fiberBlock ω (ω i)
      exact mem_fiberBlock.mpr rfl
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### Step Recurrence for `surjectiveBoundedConfigs` and `restrictedStirling2` -/

private theorem card_last_zero_surjective (k' n r : ℕ) :
    ((bottleneckConfigs (k' + 1) n r).filter
      (fun u => dayOccupancy u (Fin.last k') = 0 ∧
        ∀ j : Fin k', 1 ≤ dayOccupancy u j.castSucc)).card =
      (surjectiveBoundedConfigs k' n r).card := by
  symm
  refine Finset.card_bij
    (fun ω' _ i => (ω' i).castSucc) ?_ ?_ ?_
  · intro ω' hω'
    rcases mem_surjectiveBoundedConfigs.mp hω' with ⟨hbott, hsurj⟩
    have hcast_occ : ∀ j : Fin k',
        dayOccupancy (fun i : Fin n => (ω' i).castSucc) j.castSucc = dayOccupancy ω' j := by
      intro j
      rw [dayOccupancy_eq_card_filter, dayOccupancy_eq_card_filter]
      refine congr_arg Finset.card ?_
      ext i
      simp [Fin.castSucc_inj]
    have hlast_occ : dayOccupancy (fun i : Fin n => (ω' i).castSucc) (Fin.last k') = 0 := by
      rw [dayOccupancy_eq_card_filter]
      simp [Fin.castSucc_ne_last]
    refine Finset.mem_filter.mpr ⟨mem_bottleneckConfigs.mpr ?_, hlast_occ, ?_⟩
    · rw [respectsBottleneck_iff]
      intro j
      refine Fin.lastCases ?_ ?_ j
      · rw [hlast_occ]
        exact Nat.zero_le r
      · intro j₀
        rw [hcast_occ j₀]
        exact respectsBottleneck_iff.mp hbott j₀
    · intro j₀
      rw [hcast_occ j₀]
      exact surjective_iff_one_le_dayOccupancy.mp hsurj j₀
  · intro ω₁ _ ω₂ _ heq
    funext i
    exact Fin.castSucc_inj.mp (congr_fun heq i)
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_bott, hu_last, hu_pos⟩
    have hne_last : ∀ i : Fin n, u i ≠ Fin.last k' := by
      intro i heq
      have hmem : i ∈ Finset.univ.filter (fun x : Fin n => u x = Fin.last k') :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩
      have hcard_pos : 0 < dayOccupancy u (Fin.last k') := by
        rw [dayOccupancy_eq_card_filter]
        exact Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    let ω' : BirthdayConfig k' n := fun i => (u i).castPred (hne_last i)
    have hcast_eq : (fun i : Fin n => (ω' i).castSucc) = u := by
      funext i
      exact Fin.castSucc_castPred (u i) (hne_last i)
    have hocc_eq : ∀ j₀ : Fin k', dayOccupancy ω' j₀ = dayOccupancy u j₀.castSucc := by
      intro j₀
      rw [dayOccupancy_eq_card_filter, dayOccupancy_eq_card_filter]
      refine congr_arg Finset.card ?_
      ext i
      rw [← hcast_eq]
      simp [Fin.castSucc_inj]
    refine ⟨ω', mem_surjectiveBoundedConfigs.mpr ⟨?_, ?_⟩, hcast_eq⟩
    · rw [respectsBottleneck_iff]
      intro j₀
      rw [hocc_eq j₀]
      exact respectsBottleneck_iff.mp (mem_bottleneckConfigs.mp hu_bott) j₀.castSucc
    · rw [surjective_iff_one_le_dayOccupancy]
      intro j₀
      rw [hocc_eq j₀]
      exact hu_pos j₀

private theorem card_day_zero_surjective (k' n r : ℕ) (d : Fin (k' + 1)) :
    ((bottleneckConfigs (k' + 1) n r).filter
      (fun u => dayOccupancy u d = 0 ∧ ∀ j : Fin (k' + 1), j ≠ d → 1 ≤ dayOccupancy u j)).card =
      (surjectiveBoundedConfigs k' n r).card := by
  rw [← card_last_zero_surjective k' n r]
  let σ : Fin (k' + 1) ≃ Fin (k' + 1) := Equiv.swap d (Fin.last k')
  refine Finset.card_bij (fun u _ => σ ∘ u) ?_ ?_ ?_
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_bott, hu_zero, hu_pos⟩
    refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
    · rw [mem_bottleneckConfigs] at hu_bott ⊢
      exact (respectsBottleneck_postcomp_equiv σ).mpr hu_bott
    · have hpost := dayOccupancy_postcomp_equiv σ u d
      simpa [σ] using hpost.trans hu_zero
    · intro j₀
      have hne_last : j₀.castSucc ≠ Fin.last k' := Fin.castSucc_ne_last j₀
      have hpre : σ.symm j₀.castSucc ≠ d := by
        intro heq
        apply hne_last
        have h1 := congr_arg σ heq
        simp [σ] at h1
      have hpost := dayOccupancy_postcomp_equiv σ u (σ.symm j₀.castSucc)
      rw [σ.apply_symm_apply] at hpost
      rw [hpost]
      exact hu_pos (σ.symm j₀.castSucc) hpre
  · intro u₁ _ u₂ _ heq
    funext i
    exact σ.injective (congr_fun heq i)
  · intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hv_bott, hv_last, hv_pos⟩
    refine ⟨σ.symm ∘ v, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
      · rw [mem_bottleneckConfigs] at hv_bott ⊢
        exact (respectsBottleneck_postcomp_equiv σ.symm).mpr hv_bott
      · have hpost := dayOccupancy_postcomp_equiv σ.symm v (Fin.last k')
        simpa [σ] using hpost.trans hv_last
      · intro j hjd
        have hne_last : σ j ≠ Fin.last k' := by
          intro heq
          apply hjd
          rw [← σ.symm_apply_apply j, heq]
          simp [σ]
        let j₀ : Fin k' := (σ j).castPred hne_last
        have hj₀ : j₀.castSucc = σ j := Fin.castSucc_castPred (σ j) hne_last
        have hpost := dayOccupancy_postcomp_equiv σ.symm v (σ j)
        have hsymm : σ.symm (σ j) = j := σ.symm_apply_apply j
        rw [hsymm] at hpost
        rw [hpost, ← hj₀]
        exact hv_pos j₀
    · funext i
      simp

private theorem card_last_eq_cap_surjective (k' n r : ℕ) (hr : 1 ≤ r) :
    ((surjectiveBoundedConfigs (k' + 1) n r).filter
      (fun u => dayOccupancy u (Fin.last k') = r)).card =
      n.choose r * (surjectiveBoundedConfigs k' (n - r) r).card := by
  by_cases hnr : r ≤ n
  · have hbij :
        ((surjectiveBoundedConfigs (k' + 1) n r).filter
          (fun u => dayOccupancy u (Fin.last k') = r)).card =
          (Finset.powersetCard r (Finset.univ : Finset (Fin n)) ×ˢ
            surjectiveBoundedConfigs k' (n - r) r).card := by
      refine Finset.card_bij
        (fun u hu =>
          let S := Finset.univ.filter (fun i : Fin n => u i = Fin.last k')
          let hlast : S.card = r :=
            (dayOccupancy_eq_card_filter u (Fin.last k')).symm.trans (Finset.mem_filter.mp hu).2
          (S, restrictFromCompl S hlast u
            (fun i hi => fun heq => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩))))
        ?_ ?_ ?_
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨hu_surj, hlast_occ⟩
        rcases mem_surjectiveBoundedConfigs.mp hu_surj with ⟨hu_bott, hu_s⟩
        let S := Finset.univ.filter (fun i : Fin n => u i = Fin.last k')
        have hlast : S.card = r :=
          (dayOccupancy_eq_card_filter u (Fin.last k')).symm.trans hlast_occ
        have hmerge := mergeLastDay_restrictFromCompl u hlast_occ
        refine Finset.mem_product.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hlast⟩, ?_⟩
        rw [mem_surjectiveBoundedConfigs, respectsBottleneck_iff,
          surjective_iff_one_le_dayOccupancy]
        constructor
        · intro j₀
          rw [← dayOccupancy_mergeLastDay_castSucc S hlast _ j₀]
          dsimp only
          have hcongr :
              restrictFromCompl S hlast u
                (fun i hi => fun heq => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)) =
                restrictFromCompl S (dayOccupancy_eq_card_filter u (Fin.last k') ▸ hlast_occ) u
                  (fun i hi => by simpa [S] using hi) := rfl
          rw [hcongr, hmerge]
          exact respectsBottleneck_iff.mp hu_bott j₀.castSucc
        · intro j₀
          rw [← dayOccupancy_mergeLastDay_castSucc S hlast _ j₀]
          dsimp only
          have hcongr :
              restrictFromCompl S hlast u
                (fun i hi => fun heq => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)) =
                restrictFromCompl S (dayOccupancy_eq_card_filter u (Fin.last k') ▸ hlast_occ) u
                  (fun i hi => by simpa [S] using hi) := rfl
          rw [hcongr, hmerge]
          exact surjective_iff_one_le_dayOccupancy.mp hu_s j₀.castSucc
      · intro u₁ hu₁ u₂ hu₂ heq
        have hlast₁ : dayOccupancy u₁ (Fin.last k') = r := (Finset.mem_filter.mp hu₁).2
        have hlast₂ : dayOccupancy u₂ (Fin.last k') = r := (Finset.mem_filter.mp hu₂).2
        have hfst :
            Finset.univ.filter (fun i : Fin n => u₁ i = Fin.last k') =
              Finset.univ.filter (fun i : Fin n => u₂ i = Fin.last k') :=
          congr_arg (@Prod.fst (Finset (Fin n)) (BirthdayConfig k' (n - r))) heq
        have hsnd :=
          congr_arg (@Prod.snd (Finset (Fin n)) (BirthdayConfig k' (n - r))) heq
        have hpair :
            splitLastDayEquiv k' n r ⟨u₁, hlast₁⟩ = splitLastDayEquiv k' n r ⟨u₂, hlast₂⟩ := by
          rw [splitLastDayEquiv_apply, splitLastDayEquiv_apply]
          exact Prod.ext (Subtype.ext hfst) hsnd
        exact congr_arg Subtype.val ((splitLastDayEquiv k' n r).injective hpair)
      · intro p hp
        rcases p with ⟨S, ω'⟩
        rcases Finset.mem_product.mp hp with ⟨hS_mem, hω'_mem⟩
        have hS : S.card = r := (Finset.mem_powersetCard.mp hS_mem).2
        rcases mem_surjectiveBoundedConfigs.mp hω'_mem with ⟨hω'_bott, hω'_surj⟩
        refine ⟨mergeLastDay S hS ω', ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨mem_surjectiveBoundedConfigs.mpr ⟨?_, ?_⟩,
            dayOccupancy_mergeLastDay_last S hS ω'⟩
          · rw [respectsBottleneck_iff]
            intro j
            refine Fin.lastCases ?_ ?_ j
            · rw [dayOccupancy_mergeLastDay_last]
            · intro j₀
              rw [dayOccupancy_mergeLastDay_castSucc]
              exact respectsBottleneck_iff.mp hω'_bott j₀
          · rw [surjective_iff_one_le_dayOccupancy]
            intro j
            refine Fin.lastCases ?_ ?_ j
            · rw [dayOccupancy_mergeLastDay_last]
              exact hr
            · intro j₀
              rw [dayOccupancy_mergeLastDay_castSucc]
              exact surjective_iff_one_le_dayOccupancy.mp hω'_surj j₀
        · dsimp only
          let S' := Finset.univ.filter (fun i : Fin n => mergeLastDay S hS ω' i = Fin.last k')
          have hfilter : S' = S := filter_mergeLastDay_eq_last S hS ω'
          refine Prod.ext hfilter ?_
          have hS' : S'.card = r :=
            (dayOccupancy_eq_card_filter (mergeLastDay S hS ω') (Fin.last k')).symm.trans
              (dayOccupancy_mergeLastDay_last S hS ω')
          have hcongr :
              restrictFromCompl S' hS' (mergeLastDay S hS ω')
                (fun i hi => fun heq => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)) =
                restrictFromCompl S hS (mergeLastDay S hS ω')
                  (fun _ hi => mergeLastDay_ne_last_of_notMem S hS ω' hi) :=
            restrictFromCompl_congr hfilter hS' hS (mergeLastDay S hS ω') _ _
          exact hcongr.trans (restrictFromCompl_mergeLastDay S hS ω')
    rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · have hlt : n < r := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, zero_mul]
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_)
    intro u hu
    have hlast := (Finset.mem_filter.mp hu).2
    have hle := dayOccupancy_le_people u (Fin.last k')
    omega

private theorem card_day_eq_cap_surjective (k' n r : ℕ) (hr : 1 ≤ r) (d : Fin (k' + 1)) :
    ((surjectiveBoundedConfigs (k' + 1) n r).filter (fun u => dayOccupancy u d = r)).card =
      n.choose r * (surjectiveBoundedConfigs k' (n - r) r).card := by
  rw [← card_last_eq_cap_surjective k' n r hr]
  let σ : Fin (k' + 1) ≃ Fin (k' + 1) := Equiv.swap d (Fin.last k')
  refine Finset.card_bij (fun u _ => σ ∘ u) ?_ ?_ ?_
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_surj, hu_cap⟩
    rcases mem_surjectiveBoundedConfigs.mp hu_surj with ⟨hu_bott, hu_s⟩
    refine Finset.mem_filter.mpr ⟨mem_surjectiveBoundedConfigs.mpr ⟨?_, σ.surjective.comp hu_s⟩, ?_⟩
    · exact (respectsBottleneck_postcomp_equiv σ).mpr hu_bott
    · have hpost := dayOccupancy_postcomp_equiv σ u d
      simpa [σ] using hpost.trans hu_cap
  · intro u₁ _ u₂ _ heq
    funext i
    exact σ.injective (congr_fun heq i)
  · intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hv_surj, hv_cap⟩
    rcases mem_surjectiveBoundedConfigs.mp hv_surj with ⟨hv_bott, hv_s⟩
    refine ⟨σ.symm ∘ v, ?_, ?_⟩
    · refine Finset.mem_filter.mpr
        ⟨mem_surjectiveBoundedConfigs.mpr ⟨?_, σ.symm.surjective.comp hv_s⟩, ?_⟩
      · exact (respectsBottleneck_postcomp_equiv σ.symm).mpr hv_bott
      · have hpost := dayOccupancy_postcomp_equiv σ.symm v (Fin.last k')
        simpa [σ] using hpost.trans hv_cap
    · funext i
      simp

theorem card_surjectiveBoundedConfigs_succ (k' n r : ℕ) (hr : 1 ≤ r) :
    (surjectiveBoundedConfigs (k' + 1) (n + 1) r).card +
        (k' + 1) * n.choose r * (surjectiveBoundedConfigs k' (n - r) r).card =
      (k' + 1) * (surjectiveBoundedConfigs k' n r).card +
        (k' + 1) * (surjectiveBoundedConfigs (k' + 1) n r).card := by
  let S₁ :=
    (surjectiveBoundedConfigs (k' + 1) (n + 1) r).filter
      (fun ω => dayOccupancy (fun i : Fin n => ω i.castSucc) (ω (Fin.last n)) = 0)
  let S₂ :=
    (surjectiveBoundedConfigs (k' + 1) (n + 1) r).filter
      (fun ω => ¬ dayOccupancy (fun i : Fin n => ω i.castSucc) (ω (Fin.last n)) = 0)
  have hsplit : (surjectiveBoundedConfigs (k' + 1) (n + 1) r).card = S₁.card + S₂.card := by
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro ω h₁ h₂
      exact (Finset.mem_filter.mp h₂).2 (Finset.mem_filter.mp h₁).2
    have hunion : S₁ ∪ S₂ = surjectiveBoundedConfigs (k' + 1) (n + 1) r := by
      ext ω
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hS₁ : S₁.card = (k' + 1) * (surjectiveBoundedConfigs k' n r).card := by
    have hmaps : ∀ ω ∈ S₁, ω (Fin.last n) ∈ (Finset.univ : Finset (Fin (k' + 1))) :=
      fun _ _ => Finset.mem_univ _
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib_eq :
        ∀ d ∈ (Finset.univ : Finset (Fin (k' + 1))),
          (S₁.filter (fun ω => ω (Fin.last n) = d)).card =
            (surjectiveBoundedConfigs k' n r).card := by
      intro d _
      rw [← card_day_zero_surjective k' n r d]
      refine Finset.card_bij (fun ω _ i => ω i.castSucc) ?_ ?_ ?_
      · intro ω hω
        rcases Finset.mem_filter.mp hω with ⟨hω₁, hd_eq⟩
        rcases Finset.mem_filter.mp hω₁ with ⟨hω_surj, hzero⟩
        rcases mem_surjectiveBoundedConfigs.mp hω_surj with ⟨hbott, hsurj⟩
        rw [hd_eq] at hzero
        have hsnoc := snoc_init_last ω
        rw [hd_eq] at hsnoc
        refine Finset.mem_filter.mpr ⟨mem_bottleneckConfigs.mpr ?_, hzero, ?_⟩
        · rw [respectsBottleneck_iff]
          intro j
          have hj := respectsBottleneck_iff.mp hbott j
          rw [← hsnoc, dayOccupancy_snoc] at hj
          omega
        · intro j hjd
          have hj := surjective_iff_one_le_dayOccupancy.mp hsurj j
          rw [← hsnoc, dayOccupancy_snoc] at hj
          simp only [Ne.symm hjd, ↓reduceIte, add_zero] at hj
          exact hj
      · intro ω₁ hω₁ ω₂ hω₂ heq
        have hd₁ := (Finset.mem_filter.mp hω₁).2
        have hd₂ := (Finset.mem_filter.mp hω₂).2
        rw [← snoc_init_last ω₁, ← snoc_init_last ω₂, heq, hd₁, hd₂]
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨hu_bott, hu_zero, hu_pos⟩
        refine ⟨Fin.snoc (α := fun _ => Fin (k' + 1)) u d, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩,
            Fin.snoc_last (α := fun _ => Fin (k' + 1)) d u⟩
          · rw [mem_surjectiveBoundedConfigs, respectsBottleneck_iff,
              surjective_iff_one_le_dayOccupancy]
            constructor
            · intro j
              rw [dayOccupancy_snoc]
              rcases eq_or_ne d j with rfl | hdj
              · simp [hu_zero, hr]
              · simp only [hdj, ↓reduceIte, add_zero]
                exact respectsBottleneck_iff.mp (mem_bottleneckConfigs.mp hu_bott) j
            · intro j
              rw [dayOccupancy_snoc]
              rcases eq_or_ne d j with rfl | hdj
              · simp [hu_zero]
              · simp only [hdj, ↓reduceIte, add_zero]
                exact hu_pos j (Ne.symm hdj)
          · have hinit :
                (fun i : Fin n => Fin.snoc (α := fun _ => Fin (k' + 1)) u d i.castSucc) = u := by
              funext i
              exact Fin.snoc_castSucc (α := fun _ => Fin (k' + 1)) d u i
            rw [hinit, Fin.snoc_last (α := fun _ => Fin (k' + 1)) d u]
            exact hu_zero
        · funext i
          exact Fin.snoc_castSucc (α := fun _ => Fin (k' + 1)) d u i
    rw [Finset.sum_congr rfl hfib_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  have hS₂ :
      S₂.card + (k' + 1) * n.choose r * (surjectiveBoundedConfigs k' (n - r) r).card =
        (k' + 1) * (surjectiveBoundedConfigs (k' + 1) n r).card := by
    let P_all := surjectiveBoundedConfigs (k' + 1) n r ×ˢ (Finset.univ : Finset (Fin (k' + 1)))
    let P_lt := P_all.filter (fun p => dayOccupancy p.1 p.2 ≠ r)
    let P_eq := P_all.filter (fun p => dayOccupancy p.1 p.2 = r)
    have hP_split : P_lt.card + P_eq.card = P_all.card := by
      have hdisj : Disjoint P_lt P_eq := by
        rw [Finset.disjoint_left]
        intro p h₁ h₂
        exact (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
      have hunion : P_lt ∪ P_eq = P_all := by
        ext p
        simp only [P_lt, P_eq, Finset.mem_union, Finset.mem_filter]
        tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hPall_card : P_all.card = (k' + 1) * (surjectiveBoundedConfigs (k' + 1) n r).card := by
      simp [P_all, Finset.card_product, mul_comm]
    have hPlt_eq_S₂ : S₂.card = P_lt.card := by
      refine Finset.card_bij
        (fun ω _ => (fun i : Fin n => ω i.castSucc, ω (Fin.last n))) ?_ ?_ ?_
      · intro ω hω
        rcases Finset.mem_filter.mp hω with ⟨hω_surj, hnonzero⟩
        rcases mem_surjectiveBoundedConfigs.mp hω_surj with ⟨hbott, hsurj⟩
        have hsnoc := snoc_init_last ω
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨mem_surjectiveBoundedConfigs.mpr ⟨?_, ?_⟩, Finset.mem_univ _⟩,
            ?_⟩
        · rw [respectsBottleneck_iff]
          intro j
          dsimp only
          have hj := respectsBottleneck_iff.mp hbott j
          rw [← hsnoc, dayOccupancy_snoc] at hj
          omega
        · rw [surjective_iff_one_le_dayOccupancy]
          intro j
          dsimp only
          rcases eq_or_ne (ω (Fin.last n)) j with hlast | hlast
          · rw [← hlast]
            exact Nat.one_le_iff_ne_zero.mpr hnonzero
          · have hj := surjective_iff_one_le_dayOccupancy.mp hsurj j
            rw [← hsnoc, dayOccupancy_snoc] at hj
            simp only [hlast, ↓reduceIte, add_zero] at hj
            exact hj
        · dsimp only
          let dLast := ω (Fin.last n)
          have hj := respectsBottleneck_iff.mp hbott dLast
          conv at hj =>
            arg 1
            rw [← hsnoc]
          rw [dayOccupancy_snoc] at hj
          have hite : (if ω (Fin.last n) = dLast then 1 else 0) = 1 := by
            simp [dLast]
          rw [hite] at hj
          dsimp only [dLast] at hj
          omega
      · intro ω₁ _ ω₂ _ heq
        have hfst : (fun i : Fin n => ω₁ i.castSucc) = (fun i : Fin n => ω₂ i.castSucc) :=
          congr_arg Prod.fst heq
        have hsnd : ω₁ (Fin.last n) = ω₂ (Fin.last n) :=
          congr_arg Prod.snd heq
        rw [← snoc_init_last ω₁, ← snoc_init_last ω₂, hfst, hsnd]
      · intro p hp
        rcases p with ⟨u, d⟩
        rcases Finset.mem_filter.mp hp with ⟨hp_all, hner⟩
        rcases mem_surjectiveBoundedConfigs.mp (Finset.mem_product.mp hp_all).1 with
          ⟨hu_bott, hu_surj⟩
        dsimp only at hner
        have hdu_le : dayOccupancy u d ≤ r := respectsBottleneck_iff.mp hu_bott d
        have hdu_lt : dayOccupancy u d + 1 ≤ r := by omega
        have hinit :
            (fun i : Fin n => Fin.snoc (α := fun _ => Fin (k' + 1)) u d i.castSucc) = u := by
          funext i
          exact Fin.snoc_castSucc (α := fun _ => Fin (k' + 1)) d u i
        refine ⟨Fin.snoc (α := fun _ => Fin (k' + 1)) u d, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨mem_surjectiveBoundedConfigs.mpr ⟨?_, ?_⟩, ?_⟩
          · rw [respectsBottleneck_iff]
            intro j
            rw [dayOccupancy_snoc]
            rcases eq_or_ne d j with rfl | hdj
            · simp only [↓reduceIte]
              exact hdu_lt
            · simp only [hdj, ↓reduceIte, add_zero]
              exact respectsBottleneck_iff.mp hu_bott j
          · rw [surjective_iff_one_le_dayOccupancy]
            intro j
            rw [dayOccupancy_snoc]
            have hge : 1 ≤ dayOccupancy u j := surjective_iff_one_le_dayOccupancy.mp hu_surj j
            exact le_trans hge (Nat.le_add_right _ _)
          · rw [hinit, Fin.snoc_last (α := fun _ => Fin (k' + 1)) d u]
            have hge : 1 ≤ dayOccupancy u d := surjective_iff_one_le_dayOccupancy.mp hu_surj d
            omega
        · exact Prod.ext hinit (Fin.snoc_last (α := fun _ => Fin (k' + 1)) d u)
    have hPeq_card :
        P_eq.card = (k' + 1) * n.choose r * (surjectiveBoundedConfigs k' (n - r) r).card := by
      have hmaps : ∀ p ∈ P_eq, p.2 ∈ (Finset.univ : Finset (Fin (k' + 1))) :=
        fun _ _ => Finset.mem_univ _
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      have hfib_cap :
          ∀ d ∈ (Finset.univ : Finset (Fin (k' + 1))),
            (P_eq.filter (fun p => p.2 = d)).card =
              n.choose r * (surjectiveBoundedConfigs k' (n - r) r).card := by
        intro d _
        rw [← card_day_eq_cap_surjective k' n r hr d]
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hp_eq, rfl⟩
          rcases Finset.mem_filter.mp hp_eq with ⟨hp_all, hcap⟩
          exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hp_all).1, hcap⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          have hd₁ := (Finset.mem_filter.mp hp₁).2
          have hd₂ := (Finset.mem_filter.mp hp₂).2
          exact Prod.ext heq (hd₁.trans hd₂.symm)
        · intro u hu
          rcases Finset.mem_filter.mp hu with ⟨hu_surj, hu_cap⟩
          refine ⟨(u, d), ?_, rfl⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu_surj, Finset.mem_univ d⟩, hu_cap⟩,
              rfl⟩
      rw [Finset.sum_congr rfl hfib_cap, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_assoc]
    rw [hPlt_eq_S₂, ← hPeq_card, hP_split, hPall_card]
  omega

/-- Additive three-term recurrence for $r$-restricted Stirling numbers (`Section 3.3`, Eq. 9):
$${n + 1 \brace k + 1}_{\le r} + \binom{n}{r} {n - r \brace k}_{\le r}
  = {n \brace k}_{\le r} + (k + 1) {n \brace k + 1}_{\le r}.$$ -/
theorem restrictedStirling2_succ_succ_add (n k r : ℕ) (hr : 1 ≤ r) :
    restrictedStirling2 (n + 1) (k + 1) r + n.choose r * restrictedStirling2 (n - r) k r =
      restrictedStirling2 n k r + (k + 1) * restrictedStirling2 n (k + 1) r := by
  have hcard := card_surjectiveBoundedConfigs_succ k n r hr
  rw [card_surjectiveBoundedConfigs, card_surjectiveBoundedConfigs,
    card_surjectiveBoundedConfigs, card_surjectiveBoundedConfigs] at hcard
  have hfact : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
  have hpos : 0 < (k + 1).factorial := Nat.factorial_pos (k + 1)
  refine Nat.eq_of_mul_eq_mul_left hpos ?_
  calc
    (k + 1).factorial *
        (restrictedStirling2 (n + 1) (k + 1) r + n.choose r * restrictedStirling2 (n - r) k r) =
      (k + 1).factorial * restrictedStirling2 (n + 1) (k + 1) r +
        (k + 1) * n.choose r * (k.factorial * restrictedStirling2 (n - r) k r) := by
      rw [hfact]
      ring
    _ = (k + 1) * (k.factorial * restrictedStirling2 n k r) +
        (k + 1) * ((k + 1).factorial * restrictedStirling2 n (k + 1) r) := hcard
    _ = (k + 1).factorial *
        (restrictedStirling2 n k r + (k + 1) * restrictedStirling2 n (k + 1) r) := by
      rw [hfact]
      ring

/-- Diagonal identity ${n \brace n}_{\le r} = 1$ for $r \ge 1$ (`Section 3.3`, line 273). -/
@[simp]
theorem restrictedStirling2_self (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    restrictedStirling2 n n r = 1 := by
  induction n with
  | zero => exact restrictedStirling2_zero_zero r
  | succ n ih =>
    have hrec := restrictedStirling2_succ_succ_add n n r hr
    have hlt₁ : n < n + 1 := Nat.lt_succ_self n
    by_cases hn0 : n = 0
    · subst hn0
      have hc : (0 : ℕ).choose r = 0 := Nat.choose_eq_zero_of_lt hr
      rw [hc, zero_mul, add_zero, restrictedStirling2_zero_zero,
        restrictedStirling2_zero_left (Nat.succ_pos 0), mul_zero, add_zero] at hrec
      exact hrec
    · have hsub_lt : n - r < n := Nat.sub_lt (Nat.pos_of_ne_zero hn0) hr
      rw [restrictedStirling2_eq_zero_of_lt hsub_lt, mul_zero, add_zero, ih,
        restrictedStirling2_eq_zero_of_lt hlt₁, mul_zero, add_zero] at hrec
      exact hrec

/-- Complete piecewise recurrence for ${n \brace k}_{\le r}$ in `ℤ` (`Section 3.3`, Eq. 10). -/
theorem restrictedStirling2_recurrence_int (n k r : ℕ) (hr : 1 ≤ r) :
    (restrictedStirling2 n k r : ℤ) =
      if (n = 0 ∧ 0 < k) ∨ (0 < n ∧ k = 0) ∨ (k * r < n) then 0
      else if n = 0 ∧ k = 0 then 1
      else
        (restrictedStirling2 (n - 1) (k - 1) r : ℤ) +
          (k : ℤ) * (restrictedStirling2 (n - 1) k r : ℤ) -
          ((n - 1).choose r : ℤ) * (restrictedStirling2 (n - 1 - r) (k - 1) r : ℤ) := by
  split_ifs with hzero horig
  · rcases hzero with ⟨rfl, hk⟩ | ⟨hn, rfl⟩ | hgt
    · simp [restrictedStirling2_zero_left hk]
    · simp [restrictedStirling2_zero_right hn]
    · simp [restrictedStirling2_eq_zero_of_gt_mul hgt]
  · rcases horig with ⟨rfl, rfl⟩
    simp
  · obtain ⟨n', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
    simp only [Nat.add_sub_cancel]
    have hadd := restrictedStirling2_succ_succ_add n' k' r hr
    have hint :
        (restrictedStirling2 (n' + 1) (k' + 1) r : ℤ) +
          (n'.choose r : ℤ) * (restrictedStirling2 (n' - r) k' r : ℤ) =
          (restrictedStirling2 n' k' r : ℤ) +
            ((k' + 1 : ℕ) : ℤ) * (restrictedStirling2 n' (k' + 1) r : ℤ) := by
      exact_mod_cast hadd
    push_cast at hint ⊢
    linarith

/-- Fuel-driven structural recurrence for ${n \brace k}_{\le r}$ enabling fast kernel reduction. -/
@[expose] def restrictedStirling2Fuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | _ + 1, 0, 0, _ => 1
  | _ + 1, 0, _ + 1, _ => 0
  | _ + 1, _ + 1, 0, _ => 0
  | fuel + 1, n + 1, k + 1, r =>
      restrictedStirling2Fuel fuel n k r + (k + 1) * restrictedStirling2Fuel fuel n (k + 1) r -
        n.choose r * restrictedStirling2Fuel fuel (n - r) k r

/-- Fast executable evaluator for ${n \brace k}_{\le r}$. -/
@[expose] def restrictedStirling2Exec (n k r : ℕ) : ℕ :=
  restrictedStirling2Fuel (n + 1) n k r

theorem restrictedStirling2Fuel_eq (fuel n k : ℕ) {r : ℕ} (hr : 1 ≤ r) (hfn : n < fuel) :
    restrictedStirling2 n k r = restrictedStirling2Fuel fuel n k r := by
  induction fuel generalizing n k with
  | zero => omega
  | succ fuel ih =>
    rcases n with _ | n'
    · rcases k with _ | k'
      · exact restrictedStirling2_zero_zero r
      · exact restrictedStirling2_zero_left (Nat.succ_pos k') r
    · rcases k with _ | k'
      · exact restrictedStirling2_zero_right (Nat.succ_pos n') r
      · simp only [restrictedStirling2Fuel]
        have hn'_lt : n' < fuel := by omega
        have hsub_lt : n' - r < fuel := Nat.lt_of_le_of_lt (Nat.sub_le n' r) hn'_lt
        rw [← ih n' k' hn'_lt, ← ih n' (k' + 1) hn'_lt, ← ih (n' - r) k' hsub_lt]
        have hadd := restrictedStirling2_succ_succ_add n' k' r hr
        omega

theorem restrictedStirling2_eq_exec (n k : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    restrictedStirling2 n k r = restrictedStirling2Exec n k r :=
  restrictedStirling2Fuel_eq (n + 1) n k hr (Nat.lt_succ_self n)

/-! ### Connection to Unrestricted `Nat.stirlingSecond` & Examples -/

/-- Unlabeled set partitions of `Fin n` into `k` nonempty blocks have cardinality
`Nat.stirlingSecond n k` (`Section 3.3`, line 239). -/
theorem card_setPartitions_eq_stirlingSecond (n k : ℕ) :
    (setPartitions n k).card = n.stirlingSecond k := by
  induction n generalizing k with
  | zero =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [← restrictedStirling2_eq_card_setPartitions_of_le le_rfl, restrictedStirling2_zero_zero]
      rfl
    · rw [← restrictedStirling2_eq_card_setPartitions_of_le le_rfl,
        restrictedStirling2_zero_left hk]
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk.ne'
      rfl
  | succ n ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [← restrictedStirling2_eq_card_setPartitions_of_le le_rfl,
        restrictedStirling2_zero_right (Nat.succ_pos n), Nat.stirlingSecond_succ_zero]
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk.ne'
      have hr : 1 ≤ n + 1 := Nat.succ_pos n
      have hrec := restrictedStirling2_succ_succ_add n k' (n + 1) hr
      have hc : n.choose (n + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)
      rw [hc, zero_mul, add_zero,
        restrictedStirling2_eq_card_setPartitions_of_le le_rfl,
        restrictedStirling2_eq_card_setPartitions_of_le (Nat.le_succ n),
        restrictedStirling2_eq_card_setPartitions_of_le (Nat.le_succ n),
        ih k', ih (k' + 1)] at hrec
      rw [Nat.stirlingSecond_succ_succ]
      omega

/-- Piecewise recurrence for `Nat.stirlingSecond` (`Section 3.3`, lines 244–249). -/
theorem stirlingSecond_piecewise_recurrence (n k : ℕ) :
    n.stirlingSecond k =
      if (n = 0 ∧ 0 < k) ∨ (0 < n ∧ k = 0) then 0
      else if (n = 0 ∧ k = 0) ∨ (0 < n ∧ k = 1) then 1
      else (n - 1).stirlingSecond (k - 1) + k * (n - 1).stirlingSecond k := by
  split_ifs with hzero hone
  · rcases hzero with ⟨rfl, hk⟩ | ⟨hn, rfl⟩
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk.ne'
      rfl
    · obtain ⟨n', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
      exact Nat.stirlingSecond_succ_zero n'
  · rcases hone with ⟨rfl, rfl⟩ | ⟨hn, rfl⟩
    · rfl
    · obtain ⟨n', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
      exact Nat.stirlingSecond_one_right n'
  · obtain ⟨n', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
    simp only [Nat.add_sub_cancel]
    rw [Nat.stirlingSecond_succ_succ, add_comm]

/-- Example `${4 \brace 2} = 7$` (`Section 3.3`, line 239). -/
theorem stirlingSecond_four_two :
    (setPartitions 4 2).card = 7 ∧ Nat.stirlingSecond 4 2 = 7 := by
  rw [card_setPartitions_eq_stirlingSecond]
  decide

/-- Example `${4 \brace 2}_{\le 3} = 7$` (`Section 3.3`, line 260). -/
theorem restrictedStirling2_four_two_three : restrictedStirling2 4 2 3 = 7 := by
  rw [restrictedStirling2_eq_exec 4 2 (by decide : 1 ≤ 3)]
  decide

/-- Example `${5 \brace 2}_{\le 3} = 10$` (`Section 3.3`, line 260). -/
theorem restrictedStirling2_five_two_three : restrictedStirling2 5 2 3 = 10 := by
  rw [restrictedStirling2_eq_exec 5 2 (by decide : 1 ≤ 3)]
  decide

/-- Example `${5 \brace 3}_{\le 3} = 25$` (`Section 3.3`, line 260). -/
theorem restrictedStirling2_five_three_three : restrictedStirling2 5 3 3 = 25 := by
  rw [restrictedStirling2_eq_exec 5 3 (by decide : 1 ≤ 3)]
  decide

/-! ### Section 3.4: Exact-$k$-Day Configurations & Restricted Stirling BBP Formula -/

/-- Number of ways $T(m, n, k, r)$ in which `n` people's birthdays occupy **exactly `k` distinct
days** out of `m` days so that no day exceeds `r` birthdays (`Section 3.2` & `Section 3.4`). -/
def countingWays (m n k r : ℕ) : ℕ :=
  ((bottleneckConfigs m n r).filter (fun ω => (Finset.univ.image ω).card = k)).card

theorem countingWays_eq_card (m n k r : ℕ) :
    countingWays m n k r =
      ((bottleneckConfigs m n r).filter (fun ω => (Finset.univ.image ω).card = k)).card := by
  rfl

/-- Embed a surjective `k`-day configuration into `m` days along a `k`-subset `D ⊆ Fin m`. -/
def embedOntoDays {m n k : ℕ} (D : Finset (Fin m)) (hD : D.card = k)
    (ω' : BirthdayConfig k n) : BirthdayConfig m n :=
  fun i => (D.orderIsoOfFin hD (ω' i)).1

/-- Exact factorization $T(m, n, k, r) = \binom{m}{k} k! {n \brace k}_{\le r}$ (`Section 3.4`). -/
theorem countingWays_eq_choose_mul_factorial_mul_restrictedStirling2 (m n k r : ℕ) :
    countingWays m n k r = m.choose k * k.factorial * restrictedStirling2 n k r := by
  rw [countingWays_eq_card, mul_assoc, ← card_surjectiveBoundedConfigs k n r]
  let S := (bottleneckConfigs m n r).filter (fun ω => (Finset.univ.image ω).card = k)
  have hmaps :
      ∀ ω ∈ S, Finset.univ.image ω ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)) := by
    intro ω hω
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hω).2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib :
      ∀ D ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)),
        (S.filter (fun ω => Finset.univ.image ω = D)).card =
          (surjectiveBoundedConfigs k n r).card := by
    intro D hD_mem
    have hD : D.card = k := (Finset.mem_powersetCard.mp hD_mem).2
    let e := D.orderIsoOfFin hD
    symm
    refine Finset.card_bij (fun ω' _ => embedOntoDays D hD ω') ?_ ?_ ?_
    · intro ω' hω'
      rcases mem_surjectiveBoundedConfigs.mp hω' with ⟨hbott, hsurj⟩
      have himg : Finset.univ.image (embedOntoDays D hD ω') = D := by
        ext d
        simp only [Finset.mem_image, Finset.mem_univ, true_and, embedOntoDays]
        constructor
        · rintro ⟨i, rfl⟩
          exact (e (ω' i)).2
        · intro hd
          obtain ⟨i, hi⟩ := hsurj (e.symm ⟨d, hd⟩)
          exact ⟨i, by simp [hi, e]⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_bottleneckConfigs.mpr ?_, ?_⟩, himg⟩
      · rw [respectsBottleneck_iff]
        intro d
        by_cases hd : d ∈ D
        · let j : Fin k := e.symm ⟨d, hd⟩
          have hocc : dayOccupancy (embedOntoDays D hD ω') d = dayOccupancy ω' j := by
            rw [dayOccupancy_eq_card_filter, dayOccupancy_eq_card_filter]
            refine congr_arg Finset.card ?_
            ext i
            rw [Finset.mem_filter, Finset.mem_filter]
            simp only [Finset.mem_univ, true_and, embedOntoDays]
            constructor
            · intro heq
              have hsub : e (ω' i) = ⟨d, hd⟩ := Subtype.ext heq
              simpa [j, e] using congr_arg e.symm hsub
            · intro heq
              rw [heq]
              simp [j, e]
          rw [hocc]
          exact respectsBottleneck_iff.mp hbott j
        · have hzero : dayOccupancy (embedOntoDays D hD ω') d = 0 := by
            rw [dayOccupancy_eq_card_filter]
            refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_)
            intro i hi
            have heq := (Finset.mem_filter.mp hi).2
            exact hd (heq ▸ (e (ω' i)).2)
          rw [hzero]
          exact Nat.zero_le r
      · rw [himg, hD]
    · intro ω₁ _ ω₂ _ heq
      funext i
      have hval : (e (ω₁ i)).1 = (e (ω₂ i)).1 := congr_fun heq i
      exact e.injective (Subtype.ext hval)
    · intro ω hω
      rcases Finset.mem_filter.mp hω with ⟨hω_S, himg⟩
      have hbott := mem_bottleneckConfigs.mp (Finset.mem_filter.mp hω_S).1
      let ω' : BirthdayConfig k n := fun i =>
        e.symm ⟨ω i, himg ▸ Finset.mem_image_of_mem ω (Finset.mem_univ i)⟩
      have hemb : embedOntoDays D hD ω' = ω := by
        funext i
        simp [embedOntoDays, ω', e]
      have hocc_eq : ∀ j : Fin k, dayOccupancy ω' j = dayOccupancy ω (e j).1 := by
        intro j
        rw [dayOccupancy_eq_card_filter, dayOccupancy_eq_card_filter]
        refine congr_arg Finset.card ?_
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ω']
        constructor
        · intro hj
          have h1 := congr_arg e hj
          simpa using congr_arg Subtype.val h1
        · intro hj
          exact e.symm_apply_eq.mpr (Subtype.ext hj)
      refine ⟨ω', mem_surjectiveBoundedConfigs.mpr ⟨?_, ?_⟩, hemb⟩
      · rw [respectsBottleneck_iff]
        intro j
        rw [hocc_eq j]
        exact respectsBottleneck_iff.mp hbott (e j).1
      · rw [surjective_iff_one_le_dayOccupancy]
        intro j
        rw [hocc_eq j, dayOccupancy_eq_card_filter]
        have hd_mem : (e j).1 ∈ Finset.univ.image ω := by
          rw [himg]
          exact (e j).2
        rcases Finset.mem_image.mp hd_mem with ⟨i, _, hi⟩
        exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- Partition of `configCount m n r` across exact occupied day counts
$\lceil n / r \rceil \le k \le \min(m, n)$ (`Section 3.2`, Eq. 6 & `Section 3.4`). -/
theorem configCount_eq_sum_countingWays (m n r : ℕ) (hr : 1 ≤ r) :
    configCount m n r =
      ∑ k ∈ Finset.Icc ⌈(n : ℝ) / (r : ℝ)⌉₊ (min m n), countingWays m n k r := by
  rw [configCount_eq_card]
  have hmaps :
      ∀ ω ∈ bottleneckConfigs m n r,
        (Finset.univ.image ω).card ∈ Finset.Icc ⌈(n : ℝ) / (r : ℝ)⌉₊ (min m n) := by
    intro ω hω
    rw [Finset.mem_Icc]
    have hle_m : (Finset.univ.image ω).card ≤ m := by
      simpa using Finset.card_le_univ (Finset.univ.image ω)
    have hle_n : (Finset.univ.image ω).card ≤ n := by
      simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := ω)
    refine ⟨?_, le_min hle_m hle_n⟩
    rw [Nat.ceil_le]
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    rw [div_le_iff₀ hr_pos]
    have hbott := respectsBottleneck_iff.mp (mem_bottleneckConfigs.mp hω)
    have hsub :
        ∑ j : Fin m, dayOccupancy ω j =
          ∑ j ∈ Finset.univ.image ω, dayOccupancy ω j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro j _ hj_not
      rw [dayOccupancy_eq_card_filter]
      refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_)
      intro i hi
      exact hj_not (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩)
    have hsum : n ≤ (Finset.univ.image ω).card * r := by
      calc
        n = ∑ j : Fin m, dayOccupancy ω j := (sum_dayOccupancy_eq ω).symm
        _ = ∑ j ∈ Finset.univ.image ω, dayOccupancy ω j := hsub
        _ ≤ ∑ _j ∈ Finset.univ.image ω, r := Finset.sum_le_sum (fun j _ => hbott j)
        _ = (Finset.univ.image ω).card * r := by simp
    exact_mod_cast hsum
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  rfl

/-- **Restricted Stirling Formula for Valid Configuration Count** (`Section 3.4`, Equation 11):
$$N = \sum_{k = \lceil n / r \rceil}^{\min(m, n)} \binom{m}{k} k! {n \brace k}_{\le r}.$$ -/
theorem configCount_eq_sum_restrictedStirling2 (m n r : ℕ) (hr : 1 ≤ r) :
    configCount m n r =
      ∑ k ∈ Finset.Icc ⌈(n : ℝ) / (r : ℝ)⌉₊ (min m n),
        m.choose k * k.factorial * restrictedStirling2 n k r := by
  rw [configCount_eq_sum_countingWays m n r hr]
  refine Finset.sum_congr rfl ?_
  intro k _
  exact countingWays_eq_choose_mul_factorial_mul_restrictedStirling2 m n k r

/-- **Restricted Stirling Formula for BBP Probability** (`Section 3.4`):
$$P(m, n, r) = \frac{1}{m^n} \sum_{k = \lceil n / r \rceil}^{\min(m, n)}
\binom{m}{k} k! {n \brace k}_{\le r}.$$ -/
theorem bbpProb_eq_sum_restrictedStirling2 (m n r : ℕ) (hr : 1 ≤ r) :
    bbpProb m n r =
      (1 / (m : ℝ) ^ n) *
        ∑ k ∈ Finset.Icc ⌈(n : ℝ) / (r : ℝ)⌉₊ (min m n),
          (m.choose k : ℝ) * (k.factorial : ℝ) * (restrictedStirling2 n k r : ℝ) := by
  rw [bbpProb_eq_div, configCount_eq_sum_restrictedStirling2 m n r hr]
  push_cast
  ring

end Papers.arxiv_2512_00101

end
