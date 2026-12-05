module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El-Mehdi Mehiri, "Block-Separated
   Overpartitions: Fibonacci Structure and Euler Factorization", arXiv:2511.16580 (v2),
   https://arxiv.org/abs/2511.16580v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Overpartition.GeneratingSeries
public import Mathlib.Data.Matrix.Basic

import PaperLib.Combinatorics.Enumerative.Partition
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Chain

/-!
# Block-Separated Overpartitions: Core Definitions, Automaton, and Transfer Matrix

Core definitions, canonical overpartition embeddings, block generating series `S_j(q)`, two-state
automaton transitions, and `2 × 2` transfer matrices `M_j(q)` and `\widehat{M}_j(q)` for
block-separated overpartitions.

## Main declarations

- `Papers.arxiv_2511_16580.distinctPartsList`,
  `Papers.arxiv_2511_16580.distinctPartsListAsc`,
  `Papers.arxiv_2511_16580.parts_eq_sum_distinctPartsList`: decreasing and increasing lists of
  distinct parts of a partition `p : Nat.Partition n` and its block decomposition.
- `Papers.arxiv_2511_16580.IsBlockSeparatedOverpartition`,
  `Papers.arxiv_2511_16580.blockSeparatedOverpartitions`,
  `Papers.arxiv_2511_16580.blockSeparatedCount`,
  `Papers.arxiv_2511_16580.blockSeparatedSeries`,
  `Papers.arxiv_2511_16580.hasSum_blockSeparatedSeries`,
  `Papers.arxiv_2511_16580.blockSeparatedSeries_eq_tsum`: block-separated overpartitions, their
  counting function `b(n)`, and ordinary generating series `\mathcal{F}(q)`.
- `Papers.arxiv_2511_16580.card_partition_le_blockSeparatedCount`,
  `Papers.arxiv_2511_16580.blockSeparatedCount_le_overpartitionCount`: sandwich bounds
  `p(n) ≤ b(n) ≤ \overline{p}(n)`.
- `Papers.arxiv_2511_16580.blockGenSeries`: block generating series `S_j(q) = \sum_{m ≥ 1} q^{jm}`
  with `hasSum_blockGenSeries`, `hasSum_blockGenSeries_Ici`, `blockGenSeries_mul_one_sub`, and
  rational `Ring.inverse` / field inverse forms.
- `Papers.arxiv_2511_16580.BlockChoice`, `Papers.arxiv_2511_16580.transitionState`,
  `Papers.arxiv_2511_16580.choiceWeight`, `Papers.arxiv_2511_16580.transferMatrix`,
  `Papers.arxiv_2511_16580.normalizedTransferMatrix`: the two-state automaton and transfer
  matrices `M_j(q)` and `\widehat{M}_j(q)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2511.16580v2`) and
`automata.tex`:

- Definition (`main.tex:192-211`): `IsBlockSeparatedOverpartition`,
  `one_le_count_of_mem_distinctPartsList`, `parts_eq_sum_distinctPartsList`,
  `isBlockSeparatedOverpartition_iff_indicator`, `isBlockSeparatedOverpartition_iff_between`,
  `blockSeparatedOverpartitions`, `blockSeparatedCount`, `blockSeparatedSeries`,
  `hasSum_blockSeparatedSeries`, `blockSeparatedSeries_eq_tsum`.
- Inequalities (`main.tex:251-253`): `card_partition_le_blockSeparatedCount`,
  `blockSeparatedCount_le_overpartitionCount`.
- Definition (`main.tex:228-234`): `blockGenSeries`, `hasSum_blockGenSeries`,
  `hasSum_blockGenSeries_Ici`, `blockGenSeries_eq_pow_mul_ringInverse`,
  `blockGenSeries_eq_pow_mul_inv`.
- Definition `\label{def:states}` (`main.tex:450-464`), Remark (`main.tex:466-471`),
  Proposition `\label{prop:transition}` (`main.tex:473-501`), and Figure `\label{fig:automaton}`
  (`automata.tex:1-46`): `BlockChoice`, `transitionState`, `choiceWeight`,
  `transitionState_zero_absent`, `transitionState_zero_plain`, `transitionState_zero_overlined`,
  `transitionState_one_absent`, `transitionState_one_plain`, `transitionState_one_overlined`,
  `transition_prop`.
- Lemma `\label{def:Mj}` (`main.tex:548-601`): `transferMatrix`,
  `transferMatrix_eq_entries`, `transferMatrix_eq_inv_entries`, `normalizedTransferMatrix`,
  `one_sub_pow_smul_transferMatrix`.
-/

public section

namespace Papers.arxiv_2511_16580

open PowerSeries
open scoped Finset PowerSeries PowerSeries.WithPiTopology

/-! ### Distinct Part Lists and Block-Separated Overpartitions -/

/-- Decreasing list `d₁ > d₂ > ⋯ > dᵣ` of distinct part sizes of `p : Nat.Partition n`. -/
@[expose] def distinctPartsList {n : ℕ} (p : Nat.Partition n) : List ℕ :=
  p.parts.toFinset.sort (· ≥ ·)

theorem distinctPartsList_def {n : ℕ} (p : Nat.Partition n) :
    distinctPartsList p = p.parts.toFinset.sort (· ≥ ·) := rfl

/-- Increasing list `dᵣ < ⋯ < d₁` of distinct part sizes of `p : Nat.Partition n`. -/
@[expose] def distinctPartsListAsc {n : ℕ} (p : Nat.Partition n) : List ℕ :=
  p.parts.toFinset.sort (· ≤ ·)

theorem distinctPartsListAsc_def {n : ℕ} (p : Nat.Partition n) :
    distinctPartsListAsc p = p.parts.toFinset.sort (· ≤ ·) := rfl

@[simp, grind =]
theorem mem_distinctPartsList {n : ℕ} {p : Nat.Partition n} {d : ℕ} :
    d ∈ distinctPartsList p ↔ d ∈ p.parts := by
  simp [distinctPartsList_def]

@[simp, grind =]
theorem mem_distinctPartsListAsc {n : ℕ} {p : Nat.Partition n} {d : ℕ} :
    d ∈ distinctPartsListAsc p ↔ d ∈ p.parts := by
  simp [distinctPartsListAsc_def]

@[simp]
theorem length_distinctPartsList {n : ℕ} (p : Nat.Partition n) :
    (distinctPartsList p).length = p.parts.toFinset.card :=
  Finset.length_sort _

@[simp]
theorem length_distinctPartsListAsc {n : ℕ} (p : Nat.Partition n) :
    (distinctPartsListAsc p).length = p.parts.toFinset.card :=
  Finset.length_sort _

theorem sortedGT_distinctPartsList {n : ℕ} (p : Nat.Partition n) :
    (distinctPartsList p).SortedGT :=
  Finset.sortedGT_sort _

theorem sortedLT_distinctPartsListAsc {n : ℕ} (p : Nat.Partition n) :
    (distinctPartsListAsc p).SortedLT :=
  Finset.sortedLT_sort _

theorem distinctPartsList_reverse {n : ℕ} (p : Nat.Partition n) :
    (distinctPartsList p).reverse = distinctPartsListAsc p := by
  have hperm : List.Perm (distinctPartsList p).reverse (distinctPartsListAsc p) := by
    rw [distinctPartsList_def, distinctPartsListAsc_def, ← Multiset.coe_eq_coe,
      Multiset.coe_reverse, Finset.sort_eq, Finset.sort_eq]
  refine hperm.eq_of_pairwise (fun a b _ _ h1 h2 ↦ le_antisymm h1 h2) ?_
    (Finset.pairwise_sort _ _)
  rw [List.pairwise_reverse]
  simp [distinctPartsList_def]

theorem distinctPartsListAsc_reverse {n : ℕ} (p : Nat.Partition n) :
    (distinctPartsListAsc p).reverse = distinctPartsList p := by
  rw [← distinctPartsList_reverse, List.reverse_reverse]

/-- Every distinct part size `d` in `distinctPartsList p` appears with multiplicity `m_i ≥ 1`. -/
theorem one_le_count_of_mem_distinctPartsList {n : ℕ} {p : Nat.Partition n} {d : ℕ}
    (hd : d ∈ distinctPartsList p) : 1 ≤ p.parts.count d :=
  Multiset.one_le_count_iff_mem.mpr (mem_distinctPartsList.mp hd)

/-- Block decomposition `\lambda = d_1^{m_1} + \cdots + d_r^{m_r}` along the decreasing list
`d_1 > d_2 > \cdots > d_r` of distinct parts of `p`, where `m_i = p.parts.count d_i ≥ 1`. -/
theorem parts_eq_sum_distinctPartsList {n : ℕ} (p : Nat.Partition n) :
    p.parts = ((distinctPartsList p).map fun d ↦ Multiset.replicate (p.parts.count d) d).sum := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, distinctPartsList_def, Finset.sort_eq]
  ext a
  rw [Multiset.count_sum]
  simp only [Multiset.count_replicate]
  change p.parts.count a = ∑ d ∈ p.parts.toFinset, if d = a then p.parts.count d else 0
  rw [Finset.sum_ite_eq']
  split_ifs with ha
  · rfl
  · exact Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr ha)

private theorem isChain_symm_iff_reverse {α : Type*} {R : α → α → Prop}
    (hR : ∀ a b, R a b → R b a) : ∀ l : List α, l.reverse.IsChain R ↔ l.IsChain R
  | [] => by simp
  | [a] => by simp
  | a :: b :: t => by
    rw [List.reverse_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.isChain_append_cons_cons, List.isChain_cons_cons]
    have ih := isChain_symm_iff_reverse hR (b :: t)
    rw [List.reverse_cons] at ih
    simp only [ih, List.isChain_singleton, and_true]
    constructor
    · rintro ⟨ht, hba⟩
      exact ⟨hR b a hba, ht⟩
    · rintro ⟨hab, ht⟩
      exact ⟨ht, hR a b hab⟩

/-- A pair `(p, S)` is a *block-separated overpartition* of `n` if `S` marks a subset of the
distinct parts of `p` (`p.IsOverpartition S`) such that no two consecutive distinct blocks (in
decreasing order) are both in `S`. -/
@[expose] def IsBlockSeparatedOverpartition {n : ℕ} (p : Nat.Partition n) (S : Finset ℕ) : Prop :=
  p.IsOverpartition S ∧ (distinctPartsList p).IsChain (fun a b ↦ ¬ (a ∈ S ∧ b ∈ S))

theorem isBlockSeparatedOverpartition_def {n : ℕ} (p : Nat.Partition n) (S : Finset ℕ) :
    IsBlockSeparatedOverpartition p S ↔
      p.IsOverpartition S ∧ (distinctPartsList p).IsChain (fun a b ↦ ¬ (a ∈ S ∧ b ∈ S)) :=
  Iff.rfl

@[simp, grind =]
theorem isBlockSeparatedOverpartition_iff {n : ℕ} {p : Nat.Partition n} {S : Finset ℕ} :
    IsBlockSeparatedOverpartition p S ↔
      p.IsOverpartition S ∧
        (distinctPartsList p).IsChain (fun a b ↦ ¬ (a ∈ S ∧ b ∈ S)) :=
  Iff.rfl

theorem isBlockSeparatedOverpartition_iff_chain_asc {n : ℕ} {p : Nat.Partition n}
    {S : Finset ℕ} :
    IsBlockSeparatedOverpartition p S ↔
      p.IsOverpartition S ∧
        (distinctPartsListAsc p).IsChain (fun a b ↦ ¬ (a ∈ S ∧ b ∈ S)) := by
  rw [isBlockSeparatedOverpartition_iff, ← distinctPartsList_reverse,
    isChain_symm_iff_reverse (fun _ _ h ⟨hb, ha⟩ ↦ h ⟨ha, hb⟩)]

private theorem isChain_not_both_iff_getElem {l : List ℕ} {S : Finset ℕ} :
    l.IsChain (fun a b ↦ ¬ (a ∈ S ∧ b ∈ S)) ↔
      ∀ (i : ℕ) (hi : i + 1 < l.length), ¬ (l[i] ∈ S ∧ l[i + 1] ∈ S) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      rw [List.isChain_cons_cons, ih]
      constructor
      · rintro ⟨hab, ht⟩ i hi
        cases i with
        | zero => exact hab
        | succ k => exact ht k (by simpa using hi)
      · intro h
        refine ⟨h 0 (by simp), fun k hk ↦ h (k + 1) (by simpa using hk)⟩

/-- Indicator characterization matching Definition 1 (`x_i x_{i+1} = 0` for `1 ≤ i < r` along
the decreasing block list `d₁ > d₂ > ⋯ > dᵣ`). -/
theorem isBlockSeparatedOverpartition_iff_indicator {n : ℕ} {p : Nat.Partition n}
    {S : Finset ℕ} :
    IsBlockSeparatedOverpartition p S ↔
      p.IsOverpartition S ∧
        ∀ (i : ℕ) (hi : i + 1 < (distinctPartsList p).length),
          (if (distinctPartsList p)[i] ∈ S then (1 : ℕ) else 0) *
            (if (distinctPartsList p)[i + 1] ∈ S then (1 : ℕ) else 0) = 0 := by
  rw [isBlockSeparatedOverpartition_iff, isChain_not_both_iff_getElem]
  refine and_congr_right fun _ ↦ forall₂_congr fun i hi ↦ ?_
  by_cases h1 : (distinctPartsList p)[i] ∈ S <;>
    by_cases h2 : (distinctPartsList p)[i + 1] ∈ S <;> simp [h1, h2]

private theorem pairwise_lt_between_iff {l : List ℕ} (hl : l.Pairwise (· < ·)) {S : Finset ℕ} :
    l.IsChain (fun a b ↦ ¬ (a ∈ S ∧ b ∈ S)) ↔
      ∀ a ∈ S, a ∈ l → ∀ b ∈ S, b ∈ l → a < b → ∃ c ∈ l, a < c ∧ c < b := by
  induction l with
  | nil => simp
  | cons x t ih =>
    have hcons := List.pairwise_cons.mp hl
    have hxt : ∀ z ∈ t, x < z := hcons.1
    have ht : t.Pairwise (· < ·) := hcons.2
    cases t with
    | nil =>
      simp only [List.isChain_singleton, List.mem_singleton, true_iff]
      rintro a _ rfl b _ rfl hlt
      omega
    | cons y t' =>
      rw [List.isChain_cons_cons, ih ht]
      have hxy : x < y := hxt y (by simp)
      have hyt_all : ∀ z ∈ y :: t', y ≤ z := fun z hz ↦ by
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact le_rfl
        · exact ((List.pairwise_cons.mp ht).1 z hz').le
      constructor
      · rintro ⟨hnot, htail⟩ a haS hal b hbS hbl hab
        rcases List.mem_cons.mp hal with hax | hat
        · subst hax
          rcases List.mem_cons.mp hbl with hbx | hbt
          · omega
          · rcases List.mem_cons.mp hbt with rfl | hbt'
            · exact absurd ⟨haS, hbS⟩ hnot
            · exact ⟨y, by simp, hxy, (List.pairwise_cons.mp ht).1 b hbt'⟩
        · have hxa : x < a := hxt a hat
          rcases List.mem_cons.mp hbl with hbx | hbt
          · omega
          · obtain ⟨c, hct, hac, hcb⟩ := htail a haS hat b hbS hbt hab
            exact ⟨c, List.mem_cons_of_mem x hct, hac, hcb⟩
      · intro hbet
        refine ⟨fun ⟨hxS, hyS⟩ ↦ ?_, fun a haS hat b hbS hbt hab ↦ ?_⟩
        · obtain ⟨c, hcm, hxc, hcy⟩ := hbet x hxS (by simp) y hyS (by simp) hxy
          rcases List.mem_cons.mp hcm with hcx | hct
          · omega
          · have := hyt_all c hct
            omega
        · have hxa : x < a := hxt a hat
          obtain ⟨c, hcm, hac, hcb⟩ := hbet a haS (by simp [hat]) b hbS (by simp [hbt]) hab
          rcases List.mem_cons.mp hcm with hcx | hct
          · omega
          · exact ⟨c, hct, hac, hcb⟩

/-- Betweenness characterization: an overpartition `(p, S)` is block-separated if and only if
between any two overlined parts `a < b` in `S`, there lies an intermediate part `c ∈ p.parts`. -/
theorem isBlockSeparatedOverpartition_iff_between {n : ℕ} {p : Nat.Partition n}
    {S : Finset ℕ} :
    IsBlockSeparatedOverpartition p S ↔
      p.IsOverpartition S ∧ ∀ a ∈ S, ∀ b ∈ S, a < b → ∃ c ∈ p.parts, a < c ∧ c < b := by
  rw [isBlockSeparatedOverpartition_iff_chain_asc]
  have hpw : (distinctPartsListAsc p).Pairwise (· < ·) := (sortedLT_distinctPartsListAsc p).pairwise
  refine ⟨fun ⟨hO, hC⟩ ↦ ⟨hO, fun a ha b hb hab ↦ ?_⟩, fun ⟨hO, hB⟩ ↦ ⟨hO, ?_⟩⟩
  · have hal : a ∈ distinctPartsListAsc p :=
      mem_distinctPartsListAsc.mpr (Multiset.mem_toFinset.mp (hO ha))
    have hbl : b ∈ distinctPartsListAsc p :=
      mem_distinctPartsListAsc.mpr (Multiset.mem_toFinset.mp (hO hb))
    obtain ⟨c, hcm, hac, hcb⟩ := (pairwise_lt_between_iff hpw).mp hC a ha hal b hb hbl hab
    exact ⟨c, mem_distinctPartsListAsc.mp hcm, hac, hcb⟩
  · rw [pairwise_lt_between_iff hpw]
    intro a ha _ b hb _ hab
    obtain ⟨c, hcm, hac, hcb⟩ := hB a ha b hb hab
    exact ⟨c, mem_distinctPartsListAsc.mpr hcm, hac, hcb⟩

/-- Decidability of `IsBlockSeparatedOverpartition`. -/
scoped instance instDecidableIsBlockSeparatedOverpartition {n : ℕ} (p : Nat.Partition n)
    (S : Finset ℕ) : Decidable (IsBlockSeparatedOverpartition p S) :=
  decidable_of_iff
    (p.IsOverpartition S ∧
      ∀ a ∈ S, ∀ b ∈ S, a < b → ∃ c ∈ p.parts.toFinset, a < c ∧ c < b)
    (by
      rw [isBlockSeparatedOverpartition_iff_between]
      simp only [Multiset.mem_toFinset])

/-- A plain partition `(p, ∅)` is always a block-separated overpartition. -/
theorem isBlockSeparatedOverpartition_empty {n : ℕ} (p : Nat.Partition n) :
    IsBlockSeparatedOverpartition p ∅ :=
  isBlockSeparatedOverpartition_iff_between.mpr ⟨by simp, by simp⟩

/-- Every block-separated overpartition is in particular an overpartition. -/
theorem IsBlockSeparatedOverpartition.isOverpartition {n : ℕ} {p : Nat.Partition n}
    {S : Finset ℕ} (h : IsBlockSeparatedOverpartition p S) : p.IsOverpartition S :=
  (isBlockSeparatedOverpartition_iff.mp h).1

/-- The finite set `\mathcal{B}(n)` of all block-separated overpartitions of `n`. -/
@[expose] def blockSeparatedOverpartitions (n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  (Nat.Partition.overpartitions n).filter fun x ↦ IsBlockSeparatedOverpartition x.1 x.2

theorem blockSeparatedOverpartitions_def (n : ℕ) :
    blockSeparatedOverpartitions n =
      (Nat.Partition.overpartitions n).filter fun x ↦ IsBlockSeparatedOverpartition x.1 x.2 :=
  rfl

@[simp, grind =]
theorem mem_blockSeparatedOverpartitions {n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ blockSeparatedOverpartitions n ↔ IsBlockSeparatedOverpartition x.1 x.2 := by
  rw [blockSeparatedOverpartitions_def, Finset.mem_filter, Nat.Partition.mem_overpartitions]
  exact ⟨And.right, fun h ↦ ⟨h.isOverpartition, h⟩⟩

/-- The block-separated overpartition counting function `b(n) = |\mathcal{B}(n)|`. -/
@[expose] def blockSeparatedCount (n : ℕ) : ℕ :=
  (blockSeparatedOverpartitions n).card

theorem blockSeparatedCount_def (n : ℕ) :
    blockSeparatedCount n = (blockSeparatedOverpartitions n).card := rfl

/-- Sandwich lower bound `p(n) ≤ b(n)`: every ordinary partition embeds as `(p, ∅)`. -/
theorem card_partition_le_blockSeparatedCount (n : ℕ) :
    Fintype.card (Nat.Partition n) ≤ blockSeparatedCount n := by
  rw [blockSeparatedCount_def, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun p ↦ (p, ∅)) (fun p _ ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
  · exact mem_blockSeparatedOverpartitions.mpr (isBlockSeparatedOverpartition_empty p)
  · exact (Prod.mk.inj h).1

/-- Sandwich upper bound `b(n) ≤ \overline{p}(n)`. -/
theorem blockSeparatedCount_le_overpartitionCount (n : ℕ) :
    blockSeparatedCount n ≤ Nat.Partition.overpartitionCount n := by
  rw [blockSeparatedCount_def, Nat.Partition.overpartitionCount_def]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Ordinary generating series `\mathcal{F}(q) = \sum_{n ≥ 0} b(n) q^n` in `R⟦X⟧`. -/
noncomputable def blockSeparatedSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (blockSeparatedCount n : R)

theorem blockSeparatedSeries_def (R : Type*) [Semiring R] :
    blockSeparatedSeries R = PowerSeries.mk fun n ↦ (blockSeparatedCount n : R) := by
  unfold blockSeparatedSeries; rfl

@[simp, grind =]
theorem coeff_blockSeparatedSeries (R : Type*) [Semiring R] (n : ℕ) :
    (blockSeparatedSeries R).coeff n = (blockSeparatedCount n : R) := by
  rw [blockSeparatedSeries_def, PowerSeries.coeff_mk]

@[simp]
theorem constantCoeff_blockSeparatedSeries (R : Type*) [Semiring R] :
    (blockSeparatedSeries R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_blockSeparatedSeries]
  have h1 : blockSeparatedCount 0 = 1 := by
    have hlow := card_partition_le_blockSeparatedCount 0
    have hup := blockSeparatedCount_le_overpartitionCount 0
    rw [Fintype.card_unique] at hlow
    rw [Nat.Partition.overpartitionCount_zero] at hup
    omega
  rw [h1, Nat.cast_one]

@[simp]
theorem map_blockSeparatedSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (blockSeparatedSeries R) = blockSeparatedSeries S :=
  PowerSeries.ext fun _ ↦ by simp

/-- Formal power series expansion `\mathcal{F}(q) = \sum_{n ≥ 0} b(n) q^n` in
`PowerSeries.WithPiTopology`. -/
theorem hasSum_blockSeparatedSeries (R : Type*) [Semiring R] [TopologicalSpace R] :
    HasSum (fun n : ℕ ↦ (blockSeparatedCount n : R) • (X : R⟦X⟧) ^ n)
      (blockSeparatedSeries R) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  simp_rw [PowerSeries.coeff_smul, PowerSeries.coeff_X_pow, smul_eq_mul, mul_ite, mul_one,
    mul_zero, coeff_blockSeparatedSeries]
  refine (hasSum_ite_eq d (blockSeparatedCount d : R)).congr_fun fun n ↦ ?_
  by_cases h : n = d
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Equality form `\mathcal{F}(q) = \sum' n, b(n) q^n` over a Hausdorff semiring `R`. -/
theorem blockSeparatedSeries_eq_tsum (R : Type*) [Semiring R] [TopologicalSpace R] [T2Space R] :
    blockSeparatedSeries R = ∑' n : ℕ, (blockSeparatedCount n : R) • (X : R⟦X⟧) ^ n :=
  (hasSum_blockSeparatedSeries R).tsum_eq.symm

/-! ### Block Generating Series `S_j(q)` -/

/-- The block generating series `S_j(q) = \sum_{m ≥ 1} q^{jm}` for positive integer `j`.
For `j = 0`, `blockGenSeries R 0 = 0`. -/
noncomputable def blockGenSeries (R : Type*) [Semiring R] (j : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if 0 < j ∧ 0 < n ∧ j ∣ n then 1 else 0

theorem blockGenSeries_def (R : Type*) [Semiring R] (j : ℕ) :
    blockGenSeries R j =
      PowerSeries.mk fun n ↦ if 0 < j ∧ 0 < n ∧ j ∣ n then 1 else 0 := by
  unfold blockGenSeries; rfl

@[simp, grind =]
theorem coeff_blockGenSeries (R : Type*) [Semiring R] (j n : ℕ) :
    (blockGenSeries R j).coeff n = if 0 < j ∧ 0 < n ∧ j ∣ n then (1 : R) else 0 := by
  rw [blockGenSeries_def, PowerSeries.coeff_mk]

@[simp]
theorem blockGenSeries_zero (R : Type*) [Semiring R] :
    blockGenSeries R 0 = 0 := by
  ext n; simp

@[simp]
theorem constantCoeff_blockGenSeries (R : Type*) [Semiring R] (j : ℕ) :
    (blockGenSeries R j).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_blockGenSeries]; simp

@[simp]
theorem map_blockGenSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (j : ℕ) :
    PowerSeries.map f (blockGenSeries R j) = blockGenSeries S j := by
  ext n; simp only [PowerSeries.coeff_map, coeff_blockGenSeries]; split_ifs <;> simp

/-- For `j ≥ 1`, all coefficients of `S_j(q)` below degree `j` vanish. -/
theorem coeff_blockGenSeries_of_lt {R : Type*} [Semiring R] {j n : ℕ} (hn : n < j) :
    (blockGenSeries R j).coeff n = 0 := by
  rw [coeff_blockGenSeries, ite_eq_right]
  rintro ⟨_, hpos, hdvd⟩
  exact absurd (Nat.le_of_dvd hpos hdvd) (not_le_of_gt hn)

/-- Order lower bound `j ≤ (S_j(q)).order` for `j ≥ 1`. -/
theorem le_order_blockGenSeries {R : Type*} [Semiring R] (j : ℕ) :
    (j : ℕ∞) ≤ (blockGenSeries R j).order := by
  rw [PowerSeries.le_order_iff]
  intro k hk
  exact coeff_blockGenSeries_of_lt (Nat.cast_lt.mp hk)

/-- For `j ≥ 1`, `S_j(q)` is the infinite sum `\sum_{m ≥ 0} q^{j(m + 1)}` in
`PowerSeries.WithPiTopology`. -/
theorem hasSum_blockGenSeries {R : Type*} [Semiring R] [TopologicalSpace R] {j : ℕ}
    (hj : 0 < j) :
    HasSum (fun m : ℕ ↦ (X : R⟦X⟧) ^ (j * (m + 1))) (blockGenSeries R j) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  simp_rw [PowerSeries.coeff_X_pow, coeff_blockGenSeries]
  by_cases hd : 0 < j ∧ 0 < d ∧ j ∣ d
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hd h)]
    rcases hd.2.2 with ⟨k, hk⟩
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp at hk; omega
      · exact hkpos
    have hsingle := hasSum_ite_eq (k - 1) (1 : R)
    refine hsingle.congr_fun fun m ↦ ?_
    have hm : d = j * (m + 1) ↔ m = k - 1 := by
      constructor
      · intro heq
        have hmul : j * k = j * (m + 1) := hk.symm.trans heq
        have := Nat.eq_of_mul_eq_mul_left hj hmul
        omega
      · intro heq; subst heq; rw [Nat.sub_add_cancel hk0, hk]
    simp only [hm]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd)]
    refine hasSum_zero.congr_fun fun m ↦ ?_
    rw [eq_comm, ite_eq_right]
    intro heq
    apply hd
    exact ⟨hj, heq ▸ Nat.mul_pos hj (Nat.succ_pos m), m + 1, heq⟩

/-- Equality form `S_j(q) = \sum' m, q^{j(m + 1)}` over a Hausdorff semiring `R`. -/
theorem blockGenSeries_eq_tsum {R : Type*} [Semiring R] [TopologicalSpace R] [T2Space R]
    {j : ℕ} (hj : 0 < j) :
    blockGenSeries R j = ∑' m : ℕ, (X : R⟦X⟧) ^ (j * (m + 1)) :=
  (hasSum_blockGenSeries hj).tsum_eq.symm

/-- Subtype-indexed form `S_j(q) = \sum_{m ≥ 1} q^{jm}` in `PowerSeries.WithPiTopology` for
`j ≥ 1`. -/
theorem hasSum_blockGenSeries_Ici (R : Type*) [Semiring R] [TopologicalSpace R] {j : ℕ}
    (hj : 0 < j) :
    HasSum (fun m : {m : ℕ // 1 ≤ m} ↦ (X : R⟦X⟧) ^ (j * m.1)) (blockGenSeries R j) := by
  let e : ℕ ≃ {m : ℕ // 1 ≤ m} :=
    { toFun := fun m ↦ ⟨m + 1, Nat.succ_pos m⟩
      invFun := fun m ↦ m.1 - 1
      left_inv := fun m ↦ Nat.add_sub_cancel m 1
      right_inv := fun m ↦ Subtype.ext (Nat.sub_add_cancel m.2) }
  exact (e.hasSum_iff (f := fun m : {m : ℕ // 1 ≤ m} ↦ (X : R⟦X⟧) ^ (j * m.1))).mp
    (hasSum_blockGenSeries hj)

/-- Denominator-free identity `S_j(q) * (1 - q^j) = q^j` for `j ≥ 1`. -/
theorem blockGenSeries_mul_one_sub {R : Type*} [CommRing R] {j : ℕ} (hj : 0 < j) :
    blockGenSeries R j * (1 - X ^ j) = X ^ j := by
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', coeff_blockGenSeries,
    coeff_blockGenSeries, PowerSeries.coeff_X_pow]
  by_cases hn : j ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn h)]
    by_cases hne : n = j
    · subst hne
      simp [hj]
    · have hpos : 0 < n := by omega
      have hnpos : 0 < n - j := by omega
      by_cases hdvd : j ∣ n
      · have hdvd' : j ∣ n - j := Nat.dvd_sub hdvd (dvd_refl j)
        simp [hj, hpos, hnpos, hdvd, hdvd', hne]
      · have hndvd' : ¬ j ∣ n - j := fun h ↦ by
          have hdvd_n := dvd_add h (dvd_refl j)
          rw [Nat.sub_add_cancel hn] at hdvd_n
          exact hdvd hdvd_n
        simp [hj, hpos, hnpos, hdvd, hndvd', hne]
  · have hlt : n < j := Nat.lt_of_not_le hn
    have hnot : ¬ (0 < j ∧ 0 < n ∧ j ∣ n) := by
      rintro ⟨_, hpos, hdvd⟩
      exact absurd (Nat.le_of_dvd hpos hdvd) hn
    simp [hn, hlt.ne, hnot]

/-- Denominator-free identity `(1 + S_j(q)) * (1 - q^j) = 1` for `j ≥ 1`. -/
theorem one_add_blockGenSeries_mul_one_sub {R : Type*} [CommRing R] {j : ℕ} (hj : 0 < j) :
    (1 + blockGenSeries R j) * (1 - X ^ j) = 1 := by
  rw [add_mul, one_mul, blockGenSeries_mul_one_sub hj, sub_add_cancel]

/-- Rational expression `1 + S_j(q) = Ring.inverse (1 - q^j)` over any commutative ring `R`. -/
theorem one_add_blockGenSeries_eq_ringInverse {R : Type*} [CommRing R] {j : ℕ} (hj : 0 < j) :
    1 + blockGenSeries R j = Ring.inverse (1 - X ^ j : R⟦X⟧) := by
  have hu : IsUnit (1 - X ^ j : R⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [hj.ne']
  calc
    1 + blockGenSeries R j
        = (1 + blockGenSeries R j) * ((1 - X ^ j) * Ring.inverse (1 - X ^ j)) := by
            rw [Ring.mul_inverse_cancel _ hu, mul_one]
    _ = ((1 + blockGenSeries R j) * (1 - X ^ j)) * Ring.inverse (1 - X ^ j) := by
            rw [mul_assoc]
    _ = Ring.inverse (1 - X ^ j) := by
            rw [one_add_blockGenSeries_mul_one_sub hj, one_mul]

/-- Rational expression `S_j(q) = q^j * Ring.inverse (1 - q^j)` over any commutative ring `R`.
-/
theorem blockGenSeries_eq_pow_mul_ringInverse {R : Type*} [CommRing R] {j : ℕ} (hj : 0 < j) :
    blockGenSeries R j = X ^ j * Ring.inverse (1 - X ^ j : R⟦X⟧) := by
  have hu : IsUnit (1 - X ^ j : R⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [hj.ne']
  calc
    blockGenSeries R j
        = blockGenSeries R j * ((1 - X ^ j) * Ring.inverse (1 - X ^ j)) := by
            rw [Ring.mul_inverse_cancel _ hu, mul_one]
    _ = (blockGenSeries R j * (1 - X ^ j)) * Ring.inverse (1 - X ^ j) := by
            rw [mul_assoc]
    _ = X ^ j * Ring.inverse (1 - X ^ j) := by
            rw [blockGenSeries_mul_one_sub hj]

/-- Field inverse expression `1 + S_j(q) = (1 - q^j)⁻¹` for `j ≥ 1`. -/
theorem one_add_blockGenSeries_eq_inv {K : Type*} [Field K] {j : ℕ} (hj : 0 < j) :
    1 + blockGenSeries K j = (1 - X ^ j : K⟦X⟧)⁻¹ := by
  have hcc : PowerSeries.constantCoeff (1 - X ^ j : K⟦X⟧) ≠ 0 := by simp [hj.ne']
  calc
    1 + blockGenSeries K j
        = (1 + blockGenSeries K j) * ((1 - X ^ j) * (1 - X ^ j)⁻¹) := by
            rw [PowerSeries.mul_inv_cancel _ hcc, mul_one]
    _ = ((1 + blockGenSeries K j) * (1 - X ^ j)) * (1 - X ^ j)⁻¹ := by rw [mul_assoc]
    _ = (1 - X ^ j)⁻¹ := by rw [one_add_blockGenSeries_mul_one_sub hj, one_mul]

/-- Field inverse expression `S_j(q) = q^j * (1 - q^j)⁻¹` for `j ≥ 1`. -/
theorem blockGenSeries_eq_pow_mul_inv {K : Type*} [Field K] {j : ℕ} (hj : 0 < j) :
    blockGenSeries K j = X ^ j * (1 - X ^ j : K⟦X⟧)⁻¹ := by
  have hcc : PowerSeries.constantCoeff (1 - X ^ j : K⟦X⟧) ≠ 0 := by simp [hj.ne']
  calc
    blockGenSeries K j
        = blockGenSeries K j * ((1 - X ^ j) * (1 - X ^ j)⁻¹) := by
            rw [PowerSeries.mul_inv_cancel _ hcc, mul_one]
    _ = (blockGenSeries K j * (1 - X ^ j)) * (1 - X ^ j)⁻¹ := by rw [mul_assoc]
    _ = X ^ j * (1 - X ^ j)⁻¹ := by rw [blockGenSeries_mul_one_sub hj]

/-! ### Two-State Automaton and Transfer Matrix `M_j(q)` -/

/-- The three combinatorial choices at part-size `j ≥ 1` (Proposition `prop:transition`):
- `absent`: no parts of size `j` appear;
- `plain`: at least one `j` appears, first occurrence not overlined;
- `overlined`: at least one `j` appears, first occurrence overlined. -/
inductive BlockChoice : Type
  | absent
  | plain
  | overlined
  deriving DecidableEq

/-- `Fintype` instance for `BlockChoice`. -/
scoped instance instFintypeBlockChoice : Fintype BlockChoice where
  elems := {.absent, .plain, .overlined}
  complete c := by cases c <;> simp

/-- State transition function of the two-state automaton (Definition `def:states`,
Proposition `prop:transition`, and Figure `fig:automaton`). State `0` denotes that the last
present block (if any) is plain; state `1` denotes that the last present block is overlined.
Choosing `overlined` from state `1` is forbidden (`none`). -/
@[expose] def transitionState : Fin 2 → BlockChoice → Option (Fin 2)
  | 0, .absent => some 0
  | 0, .plain => some 0
  | 0, .overlined => some 1
  | 1, .absent => some 1
  | 1, .plain => some 0
  | 1, .overlined => none

@[simp, grind =]
theorem transitionState_zero_absent : transitionState 0 .absent = some 0 := rfl

@[simp, grind =]
theorem transitionState_zero_plain : transitionState 0 .plain = some 0 := rfl

@[simp, grind =]
theorem transitionState_zero_overlined : transitionState 0 .overlined = some 1 := rfl

@[simp, grind =]
theorem transitionState_one_absent : transitionState 1 .absent = some 1 := rfl

@[simp, grind =]
theorem transitionState_one_plain : transitionState 1 .plain = some 0 := rfl

@[simp, grind =]
theorem transitionState_one_overlined : transitionState 1 .overlined = none := rfl

/-- Generating-series weight of a `BlockChoice` at part-size `j`: `1` for `absent`, and `S_j(q)`
for `plain` or `overlined`. -/
noncomputable def choiceWeight (R : Type*) [Semiring R] (j : ℕ) : BlockChoice → R⟦X⟧
  | .absent => 1
  | .plain => blockGenSeries R j
  | .overlined => blockGenSeries R j

@[simp, grind =]
theorem choiceWeight_absent (R : Type*) [Semiring R] (j : ℕ) :
    choiceWeight R j .absent = 1 := by
  unfold choiceWeight; rfl

@[simp, grind =]
theorem choiceWeight_plain (R : Type*) [Semiring R] (j : ℕ) :
    choiceWeight R j .plain = blockGenSeries R j := by
  unfold choiceWeight; rfl

@[simp, grind =]
theorem choiceWeight_overlined (R : Type*) [Semiring R] (j : ℕ) :
    choiceWeight R j .overlined = blockGenSeries R j := by
  unfold choiceWeight; rfl

/-- Transition rules of Proposition `prop:transition`:
- `absent` preserves any state `a` with weight `1`;
- `plain` transitions from any state `a` to state `0` with weight `S_j(q)`;
- `overlined` is permitted iff `a = 0`, transitioning to state `1` with weight `S_j(q)`. -/
theorem transition_prop (R : Type*) [Semiring R] (j : ℕ) (a : Fin 2) :
    transitionState a .absent = some a ∧
      choiceWeight R j .absent = 1 ∧
    transitionState a .plain = some 0 ∧
      choiceWeight R j .plain = blockGenSeries R j ∧
    (transitionState a .overlined = some 1 ↔ a = 0) ∧
      choiceWeight R j .overlined = blockGenSeries R j := by
  fin_cases a <;> simp

/-- The `2 × 2` transfer matrix `M_j(q)` whose `(a, b)` entry is the sum of generating-series
weights over all permitted choices moving from state `a` to state `b` at part-size `j`. -/
noncomputable def transferMatrix (R : Type*) [Semiring R] (j : ℕ) : Matrix (Fin 2) (Fin 2) R⟦X⟧ :=
  Matrix.of fun a b ↦
    ∑ c : BlockChoice, if transitionState a c = some b then choiceWeight R j c else 0

theorem transferMatrix_def (R : Type*) [Semiring R] (j : ℕ) (a b : Fin 2) :
    transferMatrix R j a b =
      ∑ c : BlockChoice, if transitionState a c = some b then choiceWeight R j c else 0 := by
  unfold transferMatrix; rfl

private theorem sum_blockChoice {R : Type*} [Semiring R] (f : BlockChoice → R⟦X⟧) :
    (∑ c : BlockChoice, f c) = f .absent + f .plain + f .overlined := by
  have h : (Finset.univ : Finset BlockChoice) = {.absent, .plain, .overlined} := by
    ext c; cases c <;> simp
  rw [h, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
    add_assoc]

/-- Lemma `def:Mj` (first matrix identity): `M_j(q) = [[1 + S_j(q), S_j(q)], [S_j(q), 1]]`. -/
theorem transferMatrix_eq_entries (R : Type*) [Semiring R] (j : ℕ) :
    transferMatrix R j =
      Matrix.of ![![1 + blockGenSeries R j, blockGenSeries R j],
        ![blockGenSeries R j, 1]] := by
  ext a b
  rw [transferMatrix_def, sum_blockChoice]
  fin_cases a <;> fin_cases b <;> simp

@[simp]
theorem transferMatrix_zero_zero (R : Type*) [Semiring R] (j : ℕ) :
    transferMatrix R j 0 0 = 1 + blockGenSeries R j := by
  rw [transferMatrix_eq_entries]; rfl

@[simp]
theorem transferMatrix_zero_one (R : Type*) [Semiring R] (j : ℕ) :
    transferMatrix R j 0 1 = blockGenSeries R j := by
  rw [transferMatrix_eq_entries]; rfl

@[simp]
theorem transferMatrix_one_zero (R : Type*) [Semiring R] (j : ℕ) :
    transferMatrix R j 1 0 = blockGenSeries R j := by
  rw [transferMatrix_eq_entries]; rfl

@[simp]
theorem transferMatrix_one_one (R : Type*) [Semiring R] (j : ℕ) :
    transferMatrix R j 1 1 = 1 := by
  rw [transferMatrix_eq_entries]; rfl

/-- Lemma `def:Mj` (rational `Ring.inverse` form over any commutative ring `R`, for `j ≥ 1`). -/
theorem transferMatrix_eq_ringInverse_entries (R : Type*) [CommRing R] {j : ℕ} (hj : 0 < j) :
    transferMatrix R j =
      Matrix.of ![![Ring.inverse (1 - X ^ j : R⟦X⟧),
          X ^ j * Ring.inverse (1 - X ^ j : R⟦X⟧)],
        ![X ^ j * Ring.inverse (1 - X ^ j : R⟦X⟧), 1]] := by
  rw [transferMatrix_eq_entries, one_add_blockGenSeries_eq_ringInverse hj,
    blockGenSeries_eq_pow_mul_ringInverse hj]

/-- Lemma `def:Mj` (field inverse form over any field `K`, for `j ≥ 1`). -/
theorem transferMatrix_eq_inv_entries (K : Type*) [Field K] {j : ℕ} (hj : 0 < j) :
    transferMatrix K j =
      Matrix.of ![![(1 - X ^ j : K⟦X⟧)⁻¹, X ^ j * (1 - X ^ j : K⟦X⟧)⁻¹],
        ![X ^ j * (1 - X ^ j : K⟦X⟧)⁻¹, 1]] := by
  rw [transferMatrix_eq_entries, one_add_blockGenSeries_eq_inv hj, blockGenSeries_eq_pow_mul_inv hj]

/-! ### Normalized Transfer Matrix `\widehat{M}_j(q)` and Normalized Recurrence -/

/-- The normalized transfer matrix `\widehat{M}_j(q) = (1 - q^j) M_j(q)` of Theorem 3
(`thm:euler-factorization`, `main.tex:753-762`). -/
noncomputable def normalizedTransferMatrix (R : Type*) [CommRing R] (j : ℕ) :
    Matrix (Fin 2) (Fin 2) R⟦X⟧ :=
  Matrix.of ![![1, X ^ j], ![X ^ j, 1 - X ^ j]]

theorem normalizedTransferMatrix_def (R : Type*) [CommRing R] (j : ℕ) :
    normalizedTransferMatrix R j = Matrix.of ![![1, X ^ j], ![X ^ j, 1 - X ^ j]] := by
  unfold normalizedTransferMatrix; rfl

@[simp]
theorem normalizedTransferMatrix_zero_zero (R : Type*) [CommRing R] (j : ℕ) :
    normalizedTransferMatrix R j 0 0 = 1 := by
  rw [normalizedTransferMatrix_def]; rfl

@[simp]
theorem normalizedTransferMatrix_zero_one (R : Type*) [CommRing R] (j : ℕ) :
    normalizedTransferMatrix R j 0 1 = X ^ j := by
  rw [normalizedTransferMatrix_def]; rfl

@[simp]
theorem normalizedTransferMatrix_one_zero (R : Type*) [CommRing R] (j : ℕ) :
    normalizedTransferMatrix R j 1 0 = X ^ j := by
  rw [normalizedTransferMatrix_def]; rfl

@[simp]
theorem normalizedTransferMatrix_one_one (R : Type*) [CommRing R] (j : ℕ) :
    normalizedTransferMatrix R j 1 1 = 1 - X ^ j := by
  rw [normalizedTransferMatrix_def]; rfl

/-- Normalization relation `(1 - q^j) • M_j(q) = \widehat{M}_j(q)` for `j ≥ 1`. -/
theorem one_sub_pow_smul_transferMatrix (R : Type*) [CommRing R] {j : ℕ} (hj : 0 < j) :
    (1 - X ^ j : R⟦X⟧) • transferMatrix R j = normalizedTransferMatrix R j := by
  refine Matrix.ext fun a b ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  fin_cases a <;> fin_cases b
  · change (1 - X ^ j) * transferMatrix R j 0 0 = normalizedTransferMatrix R j 0 0
    rw [transferMatrix_zero_zero, normalizedTransferMatrix_zero_zero, mul_comm,
      one_add_blockGenSeries_mul_one_sub hj]
  · change (1 - X ^ j) * transferMatrix R j 0 1 = normalizedTransferMatrix R j 0 1
    rw [transferMatrix_zero_one, normalizedTransferMatrix_zero_one, mul_comm,
      blockGenSeries_mul_one_sub hj]
  · change (1 - X ^ j) * transferMatrix R j 1 0 = normalizedTransferMatrix R j 1 0
    rw [transferMatrix_one_zero, normalizedTransferMatrix_one_zero, mul_comm,
      blockGenSeries_mul_one_sub hj]
  · change (1 - X ^ j) * transferMatrix R j 1 1 = normalizedTransferMatrix R j 1 1
    rw [transferMatrix_one_one, normalizedTransferMatrix_one_one, mul_one]

/-- Initial row vector `(1, 0)` representing starting in state `0` with no blocks. -/
noncomputable def initialStateVec (R : Type*) [Semiring R] : Fin 2 → R⟦X⟧ := ![1, 0]

/-- Final column vector `(1, 1)^T` summing over both terminal states. -/
noncomputable def finalStateVec (R : Type*) [Semiring R] : Fin 2 → R⟦X⟧ := ![1, 1]

@[simp]
theorem initialStateVec_zero (R : Type*) [Semiring R] : initialStateVec R 0 = 1 := by
  unfold initialStateVec; rfl

@[simp]
theorem initialStateVec_one (R : Type*) [Semiring R] : initialStateVec R 1 = 0 := by
  unfold initialStateVec; rfl

@[simp]
theorem finalStateVec_zero (R : Type*) [Semiring R] : finalStateVec R 0 = 1 := by
  unfold finalStateVec; rfl

@[simp]
theorem finalStateVec_one (R : Type*) [Semiring R] : finalStateVec R 1 = 1 := by
  unfold finalStateVec; rfl

/-- The normalized recurrence sequence `(\widehat{F}_0^{(n)}, \widehat{F}_1^{(n)})` from
Theorem 3 (`thm:euler-factorization`, `main.tex:725-729`):
`\widehat{F}_0^{(n)} = \widehat{F}_0^{(n-1)} + q^n \widehat{F}_1^{(n-1)}`,
`\widehat{F}_1^{(n)} = q^n \widehat{F}_0^{(n-1)} + (1 - q^n) \widehat{F}_1^{(n-1)}`,
starting from `(1, 0)`. -/
noncomputable def normalizedSeq (R : Type*) [CommRing R] : ℕ → R⟦X⟧ × R⟦X⟧
  | 0 => (1, 0)
  | n + 1 =>
    ((normalizedSeq R n).1 + X ^ (n + 1) * (normalizedSeq R n).2,
      X ^ (n + 1) * (normalizedSeq R n).1 + (1 - X ^ (n + 1)) * (normalizedSeq R n).2)

@[simp]
theorem normalizedSeq_zero (R : Type*) [CommRing R] :
    normalizedSeq R 0 = (1, 0) := by
  unfold normalizedSeq; rfl

@[simp]
theorem normalizedSeq_succ (R : Type*) [CommRing R] (n : ℕ) :
    normalizedSeq R (n + 1) =
      ((normalizedSeq R n).1 + X ^ (n + 1) * (normalizedSeq R n).2,
        X ^ (n + 1) * (normalizedSeq R n).1 + (1 - X ^ (n + 1)) * (normalizedSeq R n).2) := by
  conv_lhs => unfold normalizedSeq

end Papers.arxiv_2511_16580

