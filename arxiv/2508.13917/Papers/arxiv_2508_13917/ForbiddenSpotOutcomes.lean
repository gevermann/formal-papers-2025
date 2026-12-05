module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Ferreri, Pamela E. Harris, Lucy
   Martinez, Eric Swartz, "Enumerating Vector Parking Functions and their Outcomes Based on
   Specified Lucky Cars", arXiv:2508.13917, https://arxiv.org/abs/2508.13917. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13917.ForbiddenSpotOne

import Mathlib.Algebra.BigOperators.Fin

/-!
# Vector Parking Outcomes with Spot `2` or Spot `3` Unavailable

This module formalizes shifted lucky car sets and single-unavailable-spot outcome recurrences for
spots `s = 2` and `s = 3` from Ferreri–Harris–Martinez–Swartz (`arXiv:2508.13917`), building on
the spot-`1`-unavailable formulas in `ForbiddenSpotOne`. All results are proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2508_13917.shiftIndex_lt`,
  `Papers.arxiv_2508_13917.shiftLuckySet`,
  `Papers.arxiv_2508_13917.shiftLuckySet_def`,
  `Papers.arxiv_2508_13917.mem_shiftLuckySet`,
  `Papers.arxiv_2508_13917.mem_shiftLuckySet_iff_orderIso`,
  `Papers.arxiv_2508_13917.card_shiftLuckySet`,
  `Papers.arxiv_2508_13917.shiftLuckySetOne`,
  `Papers.arxiv_2508_13917.shiftLuckySetOne_def`,
  `Papers.arxiv_2508_13917.mem_shiftLuckySetOne_iff_orderIso`,
  `Papers.arxiv_2508_13917.shiftLuckySetPair`,
  `Papers.arxiv_2508_13917.shiftLuckySetPair_def`,
  `Papers.arxiv_2508_13917.shiftLuckySetPair_of_ne`,
  `Papers.arxiv_2508_13917.example_shiftLuckySet_5_0_3_4`:
  shifted lucky car sets `I_S` obtained by deleting `S` and reindexing `Fin n \ S` in increasing
  order, together with single-element, two-element, and concrete specializations.
* `Papers.arxiv_2508_13917.forbiddenSpotOutcomeCount`,
  `Papers.arxiv_2508_13917.forbiddenSpotOutcomeCount_def`,
  `Papers.arxiv_2508_13917.forbiddenSpotOutcomeCount_one`,
  `Papers.arxiv_2508_13917.forbiddenSpotOutcomeCount_one_pow`:
  single-forbidden-spot outcome count `c_s(n, I)` and closed formulas for `c_1(n, I)`.
* `Papers.arxiv_2508_13917.forbiddenSpotOutcomeCount_two`:
  recurrence `c_2(n, I) = ∑ i ∈ I, c_1(n - 1, I_{(i)})` when spot `2` is unavailable.
* `Papers.arxiv_2508_13917.forbiddenSpotOutcomeCount_three`:
  recurrence `c_3(n, I) = ∑ i ∈ I, c_2(n - 1, I_{(i)}) +`
  `∑ i ∈ I, ∑ s > i (s ∉ I), c_1(n - 2, I_{(i, s)})` when spot `3` is unavailable.

## Source correspondence

* `Article.tex` (`arXiv:2508.13917`):
  - Section 3.2.2 (`L819–869`):
    - Definition 3.12 and Example 3.13 (`L822–836`):
      `shiftIndex_lt`, `shiftLuckySet`, `shiftLuckySetOne`, `example_shiftLuckySet_5_0_3_4`.
    - Definition 3.14 and Example 3.15 (`L839–846`):
      `forbiddenSpotOutcomeCount`, `forbiddenSpotOutcomeCount_one`,
      `forbiddenSpotOutcomeCount_one_pow`.
    - Theorem 3.16 (`\label{thm:count for outcomes with forbidden spot two}`, `L849–869`):
      `forbiddenSpotOutcomeCount_two`.
  - Section 3.2.3 (`L871–896`, Theorem 3.17):
    `shiftLuckySetPair`, `forbiddenSpotOutcomeCount_three`.
-/

public section

namespace Papers.arxiv_2508_13917

open Combinatorics

/-! ### Shifted lucky sets, single-forbidden-spot counts, and spots `2` and `3` -/

section ShiftedLuckySetsAndRecurrences

private lemma card_sdiff_Iic_eq {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    (S.filter (· ≤ i)).card + ((Finset.univ \ S).filter (· ≤ i)).card = i.1 + 1 := by
  have hunion : (S.filter (· ≤ i)) ∪ ((Finset.univ \ S).filter (· ≤ i)) =
      Finset.univ.filter (· ≤ i) := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
      true_and]; tauto
  have hdisj : Disjoint (S.filter (· ≤ i)) ((Finset.univ \ S).filter (· ≤ i)) :=
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx₂).1).2 (Finset.mem_filter.mp hx₁).1
  have hIic : (Finset.univ.filter fun x : Fin n ↦ x ≤ i).card = i.1 + 1 := by
    rw [← Finset.card_range (i.1 + 1)]
    exact Finset.card_bij (fun x _ ↦ x.1)
      (fun x hx ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hx).2))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hm)) i.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ (Finset.mem_range.mp hm)⟩, rfl⟩)
  rw [← Finset.card_union_of_disjoint hdisj, hunion, hIic]

private lemma shiftIndex_eq_card_lt {n : ℕ} (S : Finset (Fin n)) {i : Fin n} (hi : i ∉ S) :
    i.1 - (S.filter (· ≤ i)).card = ((Finset.univ \ S).filter (· < i)).card := by
  have hsum := card_sdiff_Iic_eq S i
  have hins : (Finset.univ \ S).filter (· ≤ i) = insert i ((Finset.univ \ S).filter (· < i)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_insert]
    exact ⟨fun ⟨hxS, hle⟩ ↦ (eq_or_lt_of_le hle).elim Or.inl (fun hlt ↦ Or.inr ⟨hxS, hlt⟩),
      fun h ↦ h.elim (fun hxi ↦ ⟨hxi ▸ hi, hxi.le⟩) (fun ⟨hxS, hlt⟩ ↦ ⟨hxS, hlt.le⟩)⟩
  have hnot : i ∉ (Finset.univ \ S).filter (· < i) := by simp
  rw [hins, Finset.card_insert_of_notMem hnot] at hsum; omega

/-- Index bound for shifting an element `i ∉ S` of `Fin n` after removing `S`. -/
theorem shiftIndex_lt {n : ℕ} (S : Finset (Fin n)) {i : Fin n} (hi : i ∉ S) :
    i.1 - (S.filter (· ≤ i)).card < n - S.card := by
  rw [shiftIndex_eq_card_lt S hi]
  have hcard : (Finset.univ \ S).card = n - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  rw [← hcard]; refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ ?_⟩
  exact (lt_irrefl i) (Finset.mem_filter.mp
    (hsub (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩))).2

/-- Given a lucky car set `I : Finset (Fin n)` and a removed car set `S : Finset (Fin n)`,
`shiftLuckySet I S` shifts each car `i ∈ I \ S` down by `(S.filter (· ≤ i)).card` into
`Fin (n - S.card)`. -/
def shiftLuckySet {n : ℕ} (I S : Finset (Fin n)) : Finset (Fin (n - S.card)) :=
  (I \ S).attach.image fun i ↦
    ⟨i.1.1 - (S.filter (· ≤ i.1)).card, shiftIndex_lt S (Finset.mem_sdiff.mp i.2).2⟩

/-- Definitional unfolding of `shiftLuckySet`. -/
theorem shiftLuckySet_def {n : ℕ} (I S : Finset (Fin n)) :
    shiftLuckySet I S = (I \ S).attach.image fun i ↦
      ⟨i.1.1 - (S.filter (· ≤ i.1)).card, shiftIndex_lt S (Finset.mem_sdiff.mp i.2).2⟩ := by rfl

/-- Membership characterization for `shiftLuckySet`. -/
@[simp, grind =]
theorem mem_shiftLuckySet {n : ℕ} (I S : Finset (Fin n)) (x : Fin (n - S.card)) :
    x ∈ shiftLuckySet I S ↔ ∃ i ∈ I \ S, i.1 - (S.filter (· ≤ i)).card = x.1 := by
  simp [shiftLuckySet_def, Fin.ext_iff]

private lemma strictMono_fin_eq {m : ℕ} {f : Fin m → Fin m} (hf : StrictMono f) (x : Fin m) :
    f x = x := by
  have hge : ∀ (a : ℕ) (ha : a < m), a ≤ (f ⟨a, ha⟩).1 := fun a ↦ by
    induction a with
    | zero => intro _; exact Nat.zero_le _
    | succ a ih =>
      intro ha; have := ih (Nat.lt_of_succ_lt ha)
      have hlt := Fin.lt_def.mp (hf (Fin.lt_def.mpr (Nat.lt_succ_self a) :
        (⟨a, Nat.lt_of_succ_lt ha⟩ : Fin m) < ⟨a + 1, ha⟩)); omega
  have hle : ∀ (d a : ℕ) (ha : a < m), a + d = m - 1 → (f ⟨a, ha⟩).1 ≤ a := fun d ↦ by
    induction d with
    | zero => intro a ha _; have := (f ⟨a, ha⟩).2; omega
    | succ d ih =>
      intro a ha had; have ha1 : a + 1 < m := by omega
      have hlt := Fin.lt_def.mp (hf (Fin.lt_def.mpr (Nat.lt_succ_self a) :
        (⟨a, ha⟩ : Fin m) < ⟨a + 1, ha1⟩))
      have := ih (a + 1) ha1 (by omega); omega
  exact Fin.ext (le_antisymm (hle (m - 1 - x.1) x.1 x.2 (by omega)) (hge x.1 x.2))

/-- Order-isomorphism characterization of `shiftLuckySet`: `r ∈ shiftLuckySet I S` if and only if
the `r`-th element of `Finset.univ \ S` belongs to `I`. -/
theorem mem_shiftLuckySet_iff_orderIso {n : ℕ} (I S : Finset (Fin n))
    (hcard : (Finset.univ \ S).card = n - S.card) (r : Fin (n - S.card)) :
    r ∈ shiftLuckySet I S ↔ ((Finset.univ \ S).orderIsoOfFin hcard r).1 ∈ I := by
  let e : Fin (n - S.card) ≃o ↥(Finset.univ \ S) := (Finset.univ \ S).orderIsoOfFin hcard
  let g : ↥(Finset.univ \ S) → Fin (n - S.card) := fun y ↦
    ⟨y.1.1 - (S.filter (· ≤ y.1)).card, shiftIndex_lt S (Finset.mem_sdiff.mp y.2).2⟩
  have hg_mono : StrictMono g := fun y₁ y₂ h12 ↦ by
    rw [Fin.lt_def]; dsimp only [g]
    rw [shiftIndex_eq_card_lt S (Finset.mem_sdiff.mp y₁.2).2,
      shiftIndex_eq_card_lt S (Finset.mem_sdiff.mp y₂.2).2]
    refine Finset.card_lt_card ⟨fun z hz ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.trans h12⟩, fun hsub ↦ ?_⟩
    exact (lt_irrefl y₁.1) (Finset.mem_filter.mp
      (hsub (Finset.mem_filter.mpr ⟨y₁.2, h12⟩))).2
  have hcomp_id : ∀ x, g (e x) = x := strictMono_fin_eq (hg_mono.comp e.strictMono)
  rw [mem_shiftLuckySet]; constructor
  · rintro ⟨i, hiIS, hi_eq⟩
    obtain ⟨hiI, hiS⟩ := Finset.mem_sdiff.mp hiIS
    let y : ↥(Finset.univ \ S) := ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiS⟩⟩
    have hgy : g y = e.symm y := by simpa using hcomp_id (e.symm y)
    have hr_eq : e.symm y = r := Fin.ext (by rw [← hgy]; exact hi_eq)
    have her : (e r).1 = i := by rw [← hr_eq, e.apply_symm_apply]
    exact her ▸ hiI
  · intro herI
    exact ⟨(e r).1, Finset.mem_sdiff.mpr ⟨herI, (Finset.mem_sdiff.mp (e r).2).2⟩,
      congrArg Fin.val (hcomp_id r)⟩

/-- Cardinality of `shiftLuckySet I S` equals `(I \ S).card`. -/
@[simp, grind =]
theorem card_shiftLuckySet {n : ℕ} (I S : Finset (Fin n)) :
    (shiftLuckySet I S).card = (I \ S).card := by
  have hcard : (Finset.univ \ S).card = n - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  let e : Fin (n - S.card) ≃o ↥(Finset.univ \ S) := (Finset.univ \ S).orderIsoOfFin hcard
  refine Finset.card_bij (fun r _ ↦ (e r).1)
    (fun r hr ↦ Finset.mem_sdiff.mpr
      ⟨(mem_shiftLuckySet_iff_orderIso I S hcard r).mp hr, (Finset.mem_sdiff.mp (e r).2).2⟩)
    (fun _ _ _ _ h ↦ e.injective (Subtype.ext h)) (fun i hi ↦ ?_)
  let y : ↥(Finset.univ \ S) :=
    ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hi).2⟩⟩
  refine ⟨e.symm y, (mem_shiftLuckySet_iff_orderIso I S hcard _).mpr ?_, by simp [y]⟩
  change (e (e.symm y)).1 ∈ I; rw [e.apply_symm_apply]; exact (Finset.mem_sdiff.mp hi).1

/-- Single-element lucky-set index shift `I_{(i)} : Finset (Fin (n - 1))`. -/
def shiftLuckySetOne {n : ℕ} (I : Finset (Fin n)) (i : Fin n) : Finset (Fin (n - 1)) :=
  (shiftLuckySet I {i}).map (finCongr (by rw [Finset.card_singleton])).toEmbedding

/-- Definitional unfolding of `shiftLuckySetOne`. -/
theorem shiftLuckySetOne_def {n : ℕ} (I : Finset (Fin n)) (i : Fin n) :
    shiftLuckySetOne I i =
      (shiftLuckySet I {i}).map (finCongr (by rw [Finset.card_singleton])).toEmbedding := by rfl

/-- Membership in `shiftLuckySetOne I i` via `(Finset.univ \ {i}).orderIsoOfFin`. -/
theorem mem_shiftLuckySetOne_iff_orderIso {n : ℕ} (I : Finset (Fin n)) (i : Fin n)
    (hcard : (Finset.univ \ ({i} : Finset (Fin n))).card = n - 1) (r : Fin (n - 1)) :
    r ∈ shiftLuckySetOne I i ↔
      ((Finset.univ \ ({i} : Finset (Fin n))).orderIsoOfFin hcard r).1 ∈ I := by
  have hc1 : ({i} : Finset (Fin n)).card = 1 := Finset.card_singleton i
  have hc' : (Finset.univ \ ({i} : Finset (Fin n))).card = n - ({i} : Finset (Fin n)).card := by
    rw [hc1]; exact hcard
  let r' : Fin (n - ({i} : Finset (Fin n)).card) := ⟨r.1, hc1.symm ▸ r.2⟩
  have hmem : r ∈ shiftLuckySetOne I i ↔ r' ∈ shiftLuckySet I {i} := by
    rw [shiftLuckySetOne_def]; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨a, ha, heq⟩ ↦ (Fin.ext (by simpa using congrArg Fin.val heq) : a = r') ▸ ha,
      fun hr' ↦ ⟨r', hr', rfl⟩⟩
  have hemb := Finset.orderEmbOfFin_unique hcard
    (f := fun k : Fin (n - 1) ↦
      ((Finset.univ \ ({i} : Finset (Fin n))).orderIsoOfFin hc' ⟨k.1, hc1.symm ▸ k.2⟩).1)
    (fun k ↦ ((Finset.univ \ ({i} : Finset (Fin n))).orderIsoOfFin hc' _).2)
    (fun a b hab ↦
      ((Finset.univ \ ({i} : Finset (Fin n))).orderIsoOfFin hc').lt_iff_lt.mpr (Fin.lt_def.mpr hab))
  rw [hmem, mem_shiftLuckySet_iff_orderIso I {i} hc',
    (congrFun hemb r).trans (Finset.coe_orderIsoOfFin_apply _ hcard r).symm]

/-- Two-element lucky-set index shift `I_{(i, s)} : Finset (Fin (n - 2))` for distinct removed
cars `i ≠ s` (returning `∅` in the unused degenerate case `i = s`). -/
def shiftLuckySetPair {n : ℕ} (I : Finset (Fin n)) (i s : Fin n) : Finset (Fin (n - 2)) :=
  if hne : i ≠ s then
    (shiftLuckySet I {i, s}).map (finCongr (by rw [Finset.card_pair hne])).toEmbedding
  else ∅

/-- Definitional unfolding of `shiftLuckySetPair`. -/
theorem shiftLuckySetPair_def {n : ℕ} (I : Finset (Fin n)) (i s : Fin n) :
    shiftLuckySetPair I i s =
      if hne : i ≠ s then
        (shiftLuckySet I {i, s}).map (finCongr (by rw [Finset.card_pair hne])).toEmbedding
      else ∅ := by rfl

/-- For `i ≠ s`, `shiftLuckySetPair I i s` coincides with `shiftLuckySet I {i, s}` cast to
`Fin (n - 2)`. -/
@[simp]
theorem shiftLuckySetPair_of_ne {n : ℕ} (I : Finset (Fin n)) {i s : Fin n} (hne : i ≠ s) :
    shiftLuckySetPair I i s =
      (shiftLuckySet I {i, s}).map (finCongr (by rw [Finset.card_pair hne])).toEmbedding := by
  rw [shiftLuckySetPair_def]; split_ifs; rfl

private lemma mem_shiftLuckySetPair_iff_orderIso {n : ℕ} (I : Finset (Fin n)) {i s : Fin n}
    (hne : i ≠ s) (hcard : (Finset.univ \ ({i, s} : Finset (Fin n))).card = n - 2)
    (r : Fin (n - 2)) :
    r ∈ shiftLuckySetPair I i s ↔
      ((Finset.univ \ ({i, s} : Finset (Fin n))).orderIsoOfFin hcard r).1 ∈ I := by
  have hc2 : ({i, s} : Finset (Fin n)).card = 2 := Finset.card_pair hne
  have hc' : (Finset.univ \ ({i, s} : Finset (Fin n))).card =
      n - ({i, s} : Finset (Fin n)).card := by rw [hc2]; exact hcard
  let r' : Fin (n - ({i, s} : Finset (Fin n)).card) := ⟨r.1, hc2.symm ▸ r.2⟩
  have hmem : r ∈ shiftLuckySetPair I i s ↔ r' ∈ shiftLuckySet I {i, s} := by
    rw [shiftLuckySetPair_of_ne I hne]; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨a, ha, heq⟩ ↦ (Fin.ext (by simpa using congrArg Fin.val heq) : a = r') ▸ ha,
      fun hr' ↦ ⟨r', hr', rfl⟩⟩
  have hemb := Finset.orderEmbOfFin_unique hcard
    (f := fun k : Fin (n - 2) ↦
      ((Finset.univ \ ({i, s} : Finset (Fin n))).orderIsoOfFin hc' ⟨k.1, hc2.symm ▸ k.2⟩).1)
    (fun k ↦ ((Finset.univ \ ({i, s} : Finset (Fin n))).orderIsoOfFin hc' _).2)
    (fun a b hab ↦ ((Finset.univ \ ({i, s} : Finset (Fin n))).orderIsoOfFin hc').lt_iff_lt.mpr
      (Fin.lt_def.mpr hab))
  rw [hmem, mem_shiftLuckySet_iff_orderIso I {i, s} hc',
    (congrFun hemb r).trans (Finset.coe_orderIsoOfFin_apply _ hcard r).symm]

private lemma shiftLuckySetOne_shiftLuckySetOne {n : ℕ} (I : Finset (Fin n)) {i s : Fin n}
    (hne : i ≠ s) (hcard1 : (Finset.univ \ ({i} : Finset (Fin n))).card = n - 1) :
    let e₁ := (Finset.univ \ ({i} : Finset (Fin n))).orderIsoOfFin hcard1
    let s' := e₁.symm ⟨s, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hne.symm]⟩⟩
    shiftLuckySetOne (shiftLuckySetOne I i) s' = shiftLuckySetPair I i s := by
  intro e₁ s'
  have hcard2 : (Finset.univ \ ({s'} : Finset (Fin (n - 1)))).card = n - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_singleton]; omega
  have hcard_pair : (Finset.univ \ ({i, s} : Finset (Fin n))).card = n - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hne]
  let e₂ := (Finset.univ \ ({s'} : Finset (Fin (n - 1)))).orderIsoOfFin hcard2
  have hemb := Finset.orderEmbOfFin_unique hcard_pair
    (f := fun u : Fin (n - 2) ↦ (e₁ (e₂ u).1).1)
    (fun u ↦ by
      have h1 : (e₁ (e₂ u).1).1 ≠ i := by simpa using (Finset.mem_sdiff.mp (e₁ (e₂ u).1).2).2
      have h2 : (e₁ (e₂ u).1).1 ≠ s := fun heq ↦ by
        have hs'_ne : (e₂ u).1 ≠ s' := by simpa using (Finset.mem_sdiff.mp (e₂ u).2).2
        have hsub : e₁ (e₂ u).1 = ⟨s, Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ _, by simp [hne.symm]⟩⟩ := Subtype.ext heq
        exact hs'_ne (by simpa [s'] using congrArg e₁.symm hsub)
      simp [h1, h2])
    (fun a b hab ↦ e₁.lt_iff_lt.mpr (e₂.lt_iff_lt.mpr hab))
  ext u
  rw [mem_shiftLuckySetOne_iff_orderIso _ s' hcard2 u,
    mem_shiftLuckySetOne_iff_orderIso I i hcard1 (e₂ u).1,
    mem_shiftLuckySetPair_iff_orderIso I hne hcard_pair u,
    (Finset.coe_orderIsoOfFin_apply _ hcard_pair u).trans (congrFun hemb u).symm]

/-- For `n = 5` and `I = {0, 3, 4}` (`{1, 4, 5}` in 1-indexed notation), shifting by `{0, 2}`,
`{3}`, and `{1, 2}` yields `{1, 2}`, `{0, 3}`, and `{0, 1, 2}` respectively. -/
theorem example_shiftLuckySet_5_0_3_4 :
    let I : Finset (Fin 5) := {0, 3, 4}
    have h1 : 5 - ({0, 2} : Finset (Fin 5)).card = 3 := by simp
    have h2 : 5 - ({3} : Finset (Fin 5)).card = 4 := by simp
    have h3 : 5 - ({1, 2} : Finset (Fin 5)).card = 3 := by simp
    (shiftLuckySet I ({0, 2} : Finset (Fin 5))).map (finCongr h1).toEmbedding = {1, 2} ∧
      (shiftLuckySet I ({3} : Finset (Fin 5))).map (finCongr h2).toEmbedding = {0, 3} ∧
      (shiftLuckySet I ({1, 2} : Finset (Fin 5))).map (finCongr h3).toEmbedding = {0, 1, 2} := by
  decide

/-- The number `c_s(n, I)` of outcomes of `u`-parking functions of length `n` with lucky car set
`I` when spot `s ∈ [1, n + 1]` is the unique unavailable spot on `[1, n + 1]`. -/
def forbiddenSpotOutcomeCount (s n : ℕ) (hs1 : 1 ≤ s) (hsn : s ≤ n + 1)
    (I : Finset (Fin n)) : ℕ :=
  (uOutcomeSet (forbiddenSpotVector n s hs1 hsn)
    (forbiddenSpotVector_pos n s hs1 hsn)
    (monotone_forbiddenSpotVector n s hs1 hsn) I).card

/-- Definitional unfolding of `forbiddenSpotOutcomeCount`. -/
theorem forbiddenSpotOutcomeCount_def (s n : ℕ) (hs1 : 1 ≤ s) (hsn : s ≤ n + 1)
    (I : Finset (Fin n)) :
    forbiddenSpotOutcomeCount s n hs1 hsn I =
      (uOutcomeSet (forbiddenSpotVector n s hs1 hsn)
        (forbiddenSpotVector_pos n s hs1 hsn)
        (monotone_forbiddenSpotVector n s hs1 hsn) I).card := by rfl

/-- Product formula for `c_1(n, I) = forbiddenSpotOutcomeCount 1 n`. -/
theorem forbiddenSpotOutcomeCount_one (n : ℕ) (hsn : 1 ≤ n + 1) (I : Finset (Fin n)) :
    forbiddenSpotOutcomeCount 1 n le_rfl hsn I =
      I.card.factorial * ∏ j ∈ Finset.univ \ I, ((I.filter (· ≤ j)).card + 1) :=
  card_uOutcomeSet_forbiddenSpotOne n I

/-- Power formula for `c_1(n, I) = forbiddenSpotOutcomeCount 1 n` when `1 ≤ I.card`. -/
theorem forbiddenSpotOutcomeCount_one_pow {n : ℕ} (hsn : 1 ≤ n + 1) {I : Finset (Fin n)}
    (hI : 1 ≤ I.card) :
    let k := I.card
    let i_ord : Fin k → ℕ := fun r ↦ (I.orderIsoOfFin rfl r).1 + 1
    forbiddenSpotOutcomeCount 1 n le_rfl hsn I =
      (∏ r : Fin (k - 1),
          (r.1 + 2) ^ (i_ord ⟨r.1 + 1, Nat.add_lt_of_lt_sub r.2⟩ -
            i_ord ⟨r.1, lt_of_lt_of_le r.2 (Nat.sub_le k 1)⟩)) *
        (k + 1) ^ (n - i_ord ⟨k - 1, Nat.sub_lt hI Nat.one_pos⟩) :=
  card_uOutcomeSet_forbiddenSpotOne_pow hI

private def tailPermFwdMap {n : ℕ} (hn : 0 < n) (i : Fin n)
    (hcard : (Finset.univ \ ({i} : Finset (Fin n))).card = n - 1)
    (π : {π : Equiv.Perm (Fin n) // π ⟨0, hn⟩ = i}) (t : Fin (n - 1)) : Fin (n - 1) :=
  ((Finset.univ \ ({i} : Finset (Fin n))).orderIsoOfFin hcard).symm
    ⟨π.1 ⟨t.1 + 1, by omega⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      Finset.mem_singleton.not.mpr fun h ↦
        Nat.succ_ne_zero t.1 (Fin.mk.inj (π.1.injective (h.trans π.2.symm)))⟩⟩

private lemma tailPermFwdMap_injective {n : ℕ} (hn : 0 < n) (i : Fin n)
    (hcard : (Finset.univ \ ({i} : Finset (Fin n))).card = n - 1)
    (π : {π : Equiv.Perm (Fin n) // π ⟨0, hn⟩ = i}) :
    Function.Injective (tailPermFwdMap hn i hcard π) := fun t₁ t₂ h ↦ by
  have hsub := ((Finset.univ \ ({i} : Finset (Fin n))).orderIsoOfFin hcard).symm.injective h
  have hfin := congrArg Fin.val (π.1.injective (congrArg Subtype.val hsub))
  exact Fin.ext (by dsimp only at hfin; omega)

private noncomputable def tailPermToFun {n : ℕ} (hn : 0 < n) (i : Fin n)
    (hcard : (Finset.univ \ ({i} : Finset (Fin n))).card = n - 1)
    (π : {π : Equiv.Perm (Fin n) // π ⟨0, hn⟩ = i}) : Equiv.Perm (Fin (n - 1)) :=
  Equiv.ofBijective (tailPermFwdMap hn i hcard π)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨tailPermFwdMap_injective hn i hcard π, rfl⟩)

private def tailPermBwdMap {n : ℕ} (i : Fin n)
    (hcard : (Finset.univ \ ({i} : Finset (Fin n))).card = n - 1)
    (τ : Equiv.Perm (Fin (n - 1))) (r : Fin n) : Fin n :=
  if hr : r.1 = 0 then i
  else (((Finset.univ \ ({i} : Finset (Fin n))).orderIsoOfFin hcard) (τ ⟨r.1 - 1, by omega⟩)).1

private lemma tailPermBwdMap_injective {n : ℕ} (i : Fin n)
    (hcard : (Finset.univ \ ({i} : Finset (Fin n))).card = n - 1)
    (τ : Equiv.Perm (Fin (n - 1))) :
    Function.Injective (tailPermBwdMap i hcard τ) := fun r₁ r₂ h ↦ by
  let e := (Finset.univ \ ({i} : Finset (Fin n))).orderIsoOfFin hcard
  dsimp only [tailPermBwdMap] at h; split_ifs at h with h1 h2 h2
  · exact Fin.ext (h1.trans h2.symm)
  · exact absurd h.symm (Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp (e _).2).2)
  · exact absurd h (Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp (e _).2).2)
  · have hfin := congrArg Fin.val (τ.injective (e.injective (Subtype.ext h)))
    exact Fin.ext (by dsimp only at hfin; omega)

private noncomputable def tailPermInvFun {n : ℕ} (hn : 0 < n) (i : Fin n)
    (hcard : (Finset.univ \ ({i} : Finset (Fin n))).card = n - 1)
    (τ : Equiv.Perm (Fin (n - 1))) : {π : Equiv.Perm (Fin n) // π ⟨0, hn⟩ = i} :=
  ⟨Equiv.ofBijective (tailPermBwdMap i hcard τ)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨tailPermBwdMap_injective i hcard τ, rfl⟩),
   by change tailPermBwdMap i hcard τ ⟨0, hn⟩ = i; simp [tailPermBwdMap]⟩

private lemma tailPerm_left_inv {n : ℕ} (hn : 0 < n) (i : Fin n)
    (hcard : (Finset.univ \ ({i} : Finset (Fin n))).card = n - 1)
    (π : {π : Equiv.Perm (Fin n) // π ⟨0, hn⟩ = i}) :
    tailPermInvFun hn i hcard (tailPermToFun hn i hcard π) = π := by
  ext1; apply Equiv.ext; intro r
  change tailPermBwdMap i hcard (tailPermToFun hn i hcard π) r = π.1 r
  dsimp only [tailPermBwdMap]; split_ifs with hr
  · exact π.2.symm.trans (congrArg π.1 (Fin.ext hr.symm))
  · change (((Finset.univ \ {i}).orderIsoOfFin hcard) (tailPermFwdMap hn i hcard π _)).1 = π.1 r
    rw [tailPermFwdMap, OrderIso.apply_symm_apply]
    exact congrArg π.1 (Fin.ext (by dsimp only; omega))

private lemma tailPerm_right_inv {n : ℕ} (hn : 0 < n) (i : Fin n)
    (hcard : (Finset.univ \ ({i} : Finset (Fin n))).card = n - 1)
    (τ : Equiv.Perm (Fin (n - 1))) :
    tailPermToFun hn i hcard (tailPermInvFun hn i hcard τ) = τ := by
  apply Equiv.ext; intro t
  let e := (Finset.univ \ ({i} : Finset (Fin n))).orderIsoOfFin hcard
  apply e.injective; apply Subtype.ext
  change (e (tailPermFwdMap hn i hcard (tailPermInvFun hn i hcard τ) t)).1 = (e (τ t)).1
  rw [tailPermFwdMap, OrderIso.apply_symm_apply]
  change tailPermBwdMap i hcard τ ⟨t.1 + 1, _⟩ = (e (τ t)).1
  dsimp only [tailPermBwdMap]; by_cases hr : t.1 + 1 = 0
  · omega
  · simp only [hr, ↓reduceDIte]
    exact congrArg (fun k ↦ (e (τ k)).1) (Fin.ext (by dsimp only; omega))

private noncomputable def tailPermEquiv {n : ℕ} (hn : 0 < n) (i : Fin n)
    (hcard : (Finset.univ \ ({i} : Finset (Fin n))).card = n - 1) :
    {π : Equiv.Perm (Fin n) // π ⟨0, hn⟩ = i} ≃ Equiv.Perm (Fin (n - 1)) :=
  ⟨tailPermToFun hn i hcard, tailPermInvFun hn i hcard,
    tailPerm_left_inv hn i hcard, tailPerm_right_inv hn i hcard⟩

private lemma tailPermEquiv_apply_val {n : ℕ} (hn : 0 < n) (i : Fin n)
    (hcard : (Finset.univ \ ({i} : Finset (Fin n))).card = n - 1)
    (π : {π : Equiv.Perm (Fin n) // π ⟨0, hn⟩ = i}) (t : Fin (n - 1)) :
    (((Finset.univ \ ({i} : Finset (Fin n))).orderIsoOfFin hcard)
      (tailPermEquiv hn i hcard π t)).1 = π.1 ⟨t.1 + 1, by omega⟩ := by
  change (((Finset.univ \ {i}).orderIsoOfFin hcard) (tailPermFwdMap hn i hcard π t)).1 = _
  rw [tailPermFwdMap, OrderIso.apply_symm_apply]

/-- For `1 ≤ n` and any lucky car set `I : Finset (Fin n)`, the number of outcomes with spot `2`
unavailable satisfies `c_2(n, I) = ∑ i ∈ I, c_1(n - 1, I_{(i)})`. -/
theorem forbiddenSpotOutcomeCount_two {n : ℕ} (hn : 1 ≤ n) (I : Finset (Fin n)) :
    forbiddenSpotOutcomeCount 2 n (by decide) (by omega) I =
      ∑ i ∈ I, forbiddenSpotOutcomeCount 1 (n - 1) le_rfl (by omega) (shiftLuckySetOne I i) := by
  classical
  have hn_pos : 0 < n := hn
  rw [forbiddenSpotOutcomeCount_def, card_uOutcomeSet_eq_card_forbiddenPermSet]
  have hmaps : ∀ π ∈ forbiddenPermSet 2 n I, π ⟨0, hn_pos⟩ ∈ I :=
    fun π hπ ↦ (mem_forbiddenPermSet.mp hπ).1 hn_pos (by decide)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [forbiddenSpotOutcomeCount_def, card_uOutcomeSet_eq_card_forbiddenPermSet]
  have hcard1 : (Finset.univ \ ({i} : Finset (Fin n))).card = n - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_singleton]
  let e := (Finset.univ \ ({i} : Finset (Fin n))).orderIsoOfFin hcard1
  let eqv := tailPermEquiv hn_pos i hcard1
  refine Finset.card_bij (fun π hπ ↦ eqv ⟨π, (Finset.mem_filter.mp hπ).2⟩) ?_ ?_ ?_
  · intro π hπ; obtain ⟨hπ_mem, hπ0⟩ := Finset.mem_filter.mp hπ
    obtain ⟨_, hπd⟩ := mem_forbiddenPermSet.mp hπ_mem
    refine mem_forbiddenPermSet.mpr ⟨fun _ hs1 ↦ absurd hs1 (lt_irrefl 1), fun t ht _ hlt ↦ ?_⟩
    rw [mem_shiftLuckySetOne_iff_orderIso I i hcard1]
    have ht1 : (e (eqv ⟨π, hπ0⟩ ⟨t.1 + 1, ht⟩)).1 = π ⟨(t.1 + 1) + 1, by omega⟩ :=
      tailPermEquiv_apply_val hn_pos i hcard1 ⟨π, hπ0⟩ ⟨t.1 + 1, ht⟩
    have ht0 : (e (eqv ⟨π, hπ0⟩ t)).1 = π ⟨t.1 + 1, by omega⟩ :=
      tailPermEquiv_apply_val hn_pos i hcard1 ⟨π, hπ0⟩ t
    have hlt_π : π ⟨(t.1 + 1) + 1, by omega⟩ < π ⟨t.1 + 1, by omega⟩ := by
      rw [← ht1, ← ht0]; exact e.lt_iff_lt.mpr hlt
    rw [ht1]; exact hπd ⟨t.1 + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) hlt_π
  · intro π₁ _ π₂ _ heq; exact congrArg Subtype.val (eqv.injective heq)
  · intro τ hτ; obtain ⟨_, hτd⟩ := mem_forbiddenPermSet.mp hτ
    let π := eqv.symm τ
    refine ⟨π.1, Finset.mem_filter.mpr ⟨mem_forbiddenPermSet.mpr ⟨fun _ _ ↦ by rw [π.2]; exact hi,
      fun r hr hne2 hlt ↦ ?_⟩, π.2⟩, eqv.apply_symm_apply τ⟩
    have hr_pos : 0 < r.1 := by omega
    let t : Fin (n - 1) := ⟨r.1 - 1, by omega⟩
    have ht : t.1 + 1 < n - 1 := by dsimp only [t]; omega
    have ht1 : (e (τ ⟨t.1 + 1, ht⟩)).1 = π.1 ⟨r.1 + 1, hr⟩ := by
      rw [← eqv.apply_symm_apply τ, tailPermEquiv_apply_val hn_pos i hcard1 π]
      exact congrArg π.1 (Fin.ext (by dsimp only [t]; omega))
    have ht0 : (e (τ t)).1 = π.1 r := by
      rw [← eqv.apply_symm_apply τ, tailPermEquiv_apply_val hn_pos i hcard1 π]
      exact congrArg π.1 (Fin.ext (by dsimp only [t]; omega))
    have hlt_τ : τ ⟨t.1 + 1, ht⟩ < τ t := by
      rw [← e.lt_iff_lt, Subtype.mk_lt_mk, ht1, ht0]; exact hlt
    have hm := hτd t ht (by omega) hlt_τ
    rwa [mem_shiftLuckySetOne_iff_orderIso I i hcard1, ht1] at hm

/-- For `2 ≤ n` and any lucky car set `I : Finset (Fin n)`, the number of outcomes with spot `3`
unavailable satisfies `c_3(n, I) = (∑ i ∈ I, c_2(n - 1, I_{(i)})) +`
`∑ i ∈ I, ∑ s ∈ (univ \ I).filter (i < ·), c_1(n - 2, I_{(i, s)})`. -/
theorem forbiddenSpotOutcomeCount_three {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin n)) :
    forbiddenSpotOutcomeCount 3 n (by decide) (by omega) I =
      (∑ i ∈ I, forbiddenSpotOutcomeCount 2 (n - 1) (by decide) (by omega)
          (shiftLuckySetOne I i)) +
        ∑ i ∈ I, ∑ s ∈ (Finset.univ \ I).filter (i < ·),
          forbiddenSpotOutcomeCount 1 (n - 2) le_rfl (by omega) (shiftLuckySetPair I i s) := by
  classical
  have hn_pos : 0 < n := by omega
  have hn1_pos : 0 < n - 1 := by omega
  rw [forbiddenSpotOutcomeCount_def, card_uOutcomeSet_eq_card_forbiddenPermSet,
    ← Finset.sum_add_distrib]
  have hmaps : ∀ π ∈ forbiddenPermSet 3 n I, π ⟨0, hn_pos⟩ ∈ I :=
    fun π hπ ↦ (mem_forbiddenPermSet.mp hπ).1 hn_pos (by decide)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hcard1 : (Finset.univ \ ({i} : Finset (Fin n))).card = n - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_singleton]
  let e₁ := (Finset.univ \ ({i} : Finset (Fin n))).orderIsoOfFin hcard1
  let eqv₁ := tailPermEquiv hn_pos i hcard1
  let F := (forbiddenPermSet 3 n I).filter fun π ↦ π ⟨0, hn_pos⟩ = i
  let F₁ := F.filter fun π ↦ π ⟨1, hn⟩ ∈ I
  let F₂ := F.filter fun π ↦ π ⟨1, hn⟩ ∉ I
  have hF_split : F.card = F₁.card + F₂.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext π; simp only [F₁, F₂, Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]
      exact fun _ h1 h2 ↦ (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [hF_split]; congr 1
  · rw [forbiddenSpotOutcomeCount_def, card_uOutcomeSet_eq_card_forbiddenPermSet]
    refine Finset.card_bij
      (fun π hπ ↦ eqv₁ ⟨π, (Finset.mem_filter.mp (Finset.mem_filter.mp hπ).1).2⟩) ?_ ?_ ?_
    · intro π hπ
      obtain ⟨hπF, hπ1⟩ := Finset.mem_filter.mp hπ
      obtain ⟨hπ_mem, hπ0⟩ := Finset.mem_filter.mp hπF
      obtain ⟨_, hπd⟩ := mem_forbiddenPermSet.mp hπ_mem
      refine mem_forbiddenPermSet.mpr ⟨fun _ _ ↦ ?_, fun t ht _ hlt ↦ ?_⟩
      · rw [mem_shiftLuckySetOne_iff_orderIso I i hcard1,
          tailPermEquiv_apply_val hn_pos i hcard1 ⟨π, hπ0⟩ ⟨0, hn1_pos⟩]; exact hπ1
      · rw [mem_shiftLuckySetOne_iff_orderIso I i hcard1]
        have ht1 : (e₁ (eqv₁ ⟨π, hπ0⟩ ⟨t.1 + 1, ht⟩)).1 = π ⟨(t.1 + 1) + 1, by omega⟩ :=
          tailPermEquiv_apply_val hn_pos i hcard1 ⟨π, hπ0⟩ ⟨t.1 + 1, ht⟩
        have ht0 : (e₁ (eqv₁ ⟨π, hπ0⟩ t)).1 = π ⟨t.1 + 1, by omega⟩ :=
          tailPermEquiv_apply_val hn_pos i hcard1 ⟨π, hπ0⟩ t
        have hlt_π : π ⟨(t.1 + 1) + 1, by omega⟩ < π ⟨t.1 + 1, by omega⟩ := by
          rw [← ht1, ← ht0]; exact e₁.lt_iff_lt.mpr hlt
        rw [ht1]
        exact hπd ⟨t.1 + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) hlt_π
    · intro π₁ _ π₂ _ heq; exact congrArg Subtype.val (eqv₁.injective heq)
    · intro τ hτ
      obtain ⟨hτ0, hτd⟩ := mem_forbiddenPermSet.mp hτ
      let π := eqv₁.symm τ
      have hπ1_I : π.1 ⟨1, hn⟩ ∈ I := by
        have h0 := (mem_shiftLuckySetOne_iff_orderIso I i hcard1 _).mp (hτ0 hn1_pos (by decide))
        rwa [← eqv₁.apply_symm_apply τ, tailPermEquiv_apply_val hn_pos i hcard1 π ⟨0, hn1_pos⟩]
          at h0
      refine ⟨π.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_forbiddenPermSet.mpr
        ⟨fun _ _ ↦ by rw [π.2]; exact hi, fun r hr hne3 hlt ↦ ?_⟩, π.2⟩, hπ1_I⟩,
        eqv₁.apply_symm_apply τ⟩
      rcases eq_or_ne r.1 0 with hr0 | hr_ne0
      · have hr1 : (⟨r.1 + 1, hr⟩ : Fin n) = ⟨1, hn⟩ := Fin.ext (by dsimp only; omega)
        rw [hr1]; exact hπ1_I
      · let t : Fin (n - 1) := ⟨r.1 - 1, by omega⟩
        have ht : t.1 + 1 < n - 1 := by dsimp only [t]; omega
        have ht1 : (e₁ (τ ⟨t.1 + 1, ht⟩)).1 = π.1 ⟨r.1 + 1, hr⟩ := by
          rw [← eqv₁.apply_symm_apply τ, tailPermEquiv_apply_val hn_pos i hcard1 π]
          exact congrArg π.1 (Fin.ext (by dsimp only [t]; omega))
        have ht0 : (e₁ (τ t)).1 = π.1 r := by
          rw [← eqv₁.apply_symm_apply τ, tailPermEquiv_apply_val hn_pos i hcard1 π]
          exact congrArg π.1 (Fin.ext (by dsimp only [t]; omega))
        have hlt_τ : τ ⟨t.1 + 1, ht⟩ < τ t := by
          rw [← e₁.lt_iff_lt, Subtype.mk_lt_mk, ht1, ht0]; exact hlt
        have hm := hτd t ht (by dsimp only [t]; omega) hlt_τ
        rwa [mem_shiftLuckySetOne_iff_orderIso I i hcard1, ht1] at hm
  · have hmaps₂ : ∀ π ∈ F₂, π ⟨1, hn⟩ ∈ (Finset.univ \ I).filter (i < ·) := fun π hπ ↦ by
      obtain ⟨hπF, hπ1_not⟩ := Finset.mem_filter.mp hπ
      obtain ⟨hπ_mem, hπ0⟩ := Finset.mem_filter.mp hπF
      obtain ⟨_, hπd⟩ := mem_forbiddenPermSet.mp hπ_mem
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hπ1_not⟩, ?_⟩
      have hle : i ≤ π ⟨1, hn⟩ := not_lt.mp fun hlt ↦
        hπ1_not (hπd ⟨0, hn_pos⟩ hn (by dsimp only; omega) (by rwa [hπ0]))
      exact lt_of_le_of_ne hle fun heq ↦ by
        have := Fin.mk.inj (π.injective (hπ0.trans heq)); omega
    rw [Finset.card_eq_sum_card_fiberwise hmaps₂]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    obtain ⟨hs_sdiff, his_lt⟩ := Finset.mem_filter.mp hs
    have hs_notI : s ∉ I := (Finset.mem_sdiff.mp hs_sdiff).2
    have hne_is : i ≠ s := his_lt.ne
    let s' : Fin (n - 1) := e₁.symm ⟨s, Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, Finset.mem_singleton.not.mpr hne_is.symm⟩⟩
    have hcard2 : (Finset.univ \ ({s'} : Finset (Fin (n - 1)))).card = n - 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_singleton]; omega
    let e₂ := (Finset.univ \ ({s'} : Finset (Fin (n - 1)))).orderIsoOfFin hcard2
    let eqv₂ := tailPermEquiv hn1_pos s' hcard2
    have hshift_eq : shiftLuckySetOne (shiftLuckySetOne I i) s' = shiftLuckySetPair I i s :=
      shiftLuckySetOne_shiftLuckySetOne I hne_is hcard1
    rw [forbiddenSpotOutcomeCount_def, card_uOutcomeSet_eq_card_forbiddenPermSet, ← hshift_eq]
    have hτ0_eq : ∀ (π : Equiv.Perm (Fin n)) (hπ0 : π ⟨0, hn_pos⟩ = i)
        (hπ1 : π ⟨1, hn⟩ = s), eqv₁ ⟨π, hπ0⟩ ⟨0, hn1_pos⟩ = s' := fun π hπ0 hπ1 ↦ by
      apply e₁.injective; apply Subtype.ext
      rw [tailPermEquiv_apply_val hn_pos i hcard1 ⟨π, hπ0⟩ ⟨0, hn1_pos⟩,
        OrderIso.apply_symm_apply]; exact hπ1
    refine Finset.card_bij
      (fun π hπ ↦ eqv₂ ⟨eqv₁ ⟨π,
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hπ).1).1).2⟩,
        hτ0_eq π _ (Finset.mem_filter.mp hπ).2⟩) ?_ ?_ ?_
    · intro π hπ
      obtain ⟨hπF₂, hπ1⟩ := Finset.mem_filter.mp hπ
      obtain ⟨hπF, _⟩ := Finset.mem_filter.mp hπF₂
      obtain ⟨hπ_mem, hπ0⟩ := Finset.mem_filter.mp hπF
      obtain ⟨_, hπd⟩ := mem_forbiddenPermSet.mp hπ_mem
      let τ := eqv₁ ⟨π, hπ0⟩; let hτ0 := hτ0_eq π hπ0 hπ1
      refine mem_forbiddenPermSet.mpr ⟨fun _ hs1 ↦ absurd hs1 (lt_irrefl 1),
        fun u hu _ hlt ↦ ?_⟩
      rw [mem_shiftLuckySetOne_iff_orderIso _ s' hcard2,
        mem_shiftLuckySetOne_iff_orderIso I i hcard1]
      have hu1 : (e₁ (e₂ (eqv₂ ⟨τ, hτ0⟩ ⟨u.1 + 1, hu⟩)).1).1 = π ⟨u.1 + 3, by omega⟩ := by
        rw [tailPermEquiv_apply_val hn1_pos s' hcard2 ⟨τ, hτ0⟩ ⟨u.1 + 1, hu⟩,
          tailPermEquiv_apply_val hn_pos i hcard1 ⟨π, hπ0⟩]
      have hu0 : (e₁ (e₂ (eqv₂ ⟨τ, hτ0⟩ u)).1).1 = π ⟨u.1 + 2, by omega⟩ := by
        rw [tailPermEquiv_apply_val hn1_pos s' hcard2 ⟨τ, hτ0⟩ u,
          tailPermEquiv_apply_val hn_pos i hcard1 ⟨π, hπ0⟩]
      have hlt_π : π ⟨(u.1 + 2) + 1, by omega⟩ < π ⟨u.1 + 2, by omega⟩ := by
        change π ⟨u.1 + 3, by omega⟩ < π ⟨u.1 + 2, by omega⟩
        rw [← hu1, ← hu0]; exact e₁.lt_iff_lt.mpr (e₂.lt_iff_lt.mpr hlt)
      rw [hu1]; exact hπd ⟨u.1 + 2, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) hlt_π
    · intro π₁ _ π₂ _ heq
      exact congrArg Subtype.val (eqv₁.injective (congrArg Subtype.val (eqv₂.injective heq)))
    · intro υ hυ
      obtain ⟨_, hυd⟩ := mem_forbiddenPermSet.mp hυ
      let τ := eqv₂.symm υ; let π := eqv₁.symm τ.1
      have hπ1 : π.1 ⟨1, hn⟩ = s := by
        have h1 := tailPermEquiv_apply_val hn_pos i hcard1 π ⟨0, hn1_pos⟩
        rw [eqv₁.apply_symm_apply, τ.2] at h1
        exact h1.symm.trans (congrArg Subtype.val (e₁.apply_symm_apply _))
      refine ⟨π.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨mem_forbiddenPermSet.mpr ⟨fun _ _ ↦ by rw [π.2]; exact hi, fun r hr hne3 hlt ↦ ?_⟩, π.2⟩,
        by rw [hπ1]; exact hs_notI⟩, hπ1⟩, ?_⟩
      · rcases eq_or_ne r.1 0 with hr0 | hr_ne0
        · have hr_eq : r = ⟨0, hn_pos⟩ := Fin.ext hr0
          have hr1_eq : (⟨r.1 + 1, hr⟩ : Fin n) = ⟨1, hn⟩ := Fin.ext (by dsimp only; omega)
          have h0 : π.1 r = i := (congrArg π.1 hr_eq).trans π.2
          have h1 : π.1 ⟨r.1 + 1, hr⟩ = s := (congrArg π.1 hr1_eq).trans hπ1
          rw [h0, h1] at hlt
          exact absurd (his_lt.trans hlt) (lt_irrefl i)
        · let u : Fin (n - 2) := ⟨r.1 - 2, by omega⟩
          have hu : u.1 + 1 < n - 2 := by dsimp only [u]; omega
          have hu1 : (e₁ (e₂ (υ ⟨u.1 + 1, hu⟩)).1).1 = π.1 ⟨r.1 + 1, hr⟩ := by
            rw [← eqv₂.apply_symm_apply υ,
              tailPermEquiv_apply_val hn1_pos s' hcard2 τ ⟨u.1 + 1, hu⟩,
              ← eqv₁.apply_symm_apply τ.1, tailPermEquiv_apply_val hn_pos i hcard1 π]
            exact congrArg π.1 (Fin.ext (by dsimp only [u]; omega))
          have hu0 : (e₁ (e₂ (υ u)).1).1 = π.1 r := by
            rw [← eqv₂.apply_symm_apply υ, tailPermEquiv_apply_val hn1_pos s' hcard2 τ u,
              ← eqv₁.apply_symm_apply τ.1, tailPermEquiv_apply_val hn_pos i hcard1 π]
            exact congrArg π.1 (Fin.ext (by dsimp only [u]; omega))
          have hlt_υ : υ ⟨u.1 + 1, hu⟩ < υ u := by
            rw [← e₂.lt_iff_lt, Subtype.mk_lt_mk, ← e₁.lt_iff_lt, Subtype.mk_lt_mk, hu1, hu0]
            exact hlt
          have hm := hυd u hu (by omega) hlt_υ
          rwa [mem_shiftLuckySetOne_iff_orderIso _ s' hcard2,
            mem_shiftLuckySetOne_iff_orderIso I i hcard1, hu1] at hm
      · have hsub : (⟨eqv₁ ⟨π.1, π.2⟩, hτ0_eq π.1 π.2 hπ1⟩ :
            {σ : Equiv.Perm (Fin (n - 1)) // σ ⟨0, hn1_pos⟩ = s'}) = τ :=
          Subtype.ext (eqv₁.apply_symm_apply τ.1)
        rw [hsub, eqv₂.apply_symm_apply]

end ShiftedLuckySetsAndRecurrences

end Papers.arxiv_2508_13917
