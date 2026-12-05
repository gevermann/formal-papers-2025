module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hopkins, James A. Sellers,
   "Overpartitions and Kaur, Rana, and Eyyunni's mex sequences", arXiv:2505.22588,
   https://arxiv.org/abs/2505.22588. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.ColoredPartition
public import PaperLib.Combinatorics.Overpartition.Basic
public import PaperLib.Combinatorics.Young.FrobeniusSymbol

/-!
# Definitions for Overpartitions and Mex Sequences

Core definitions and basic API for the partition families, overpartitions, mex sequences,
no-gap partitions, and part-wise addition studied in Brian Hopkins and James A. Sellers,
*Overpartitions and Kaur, Rana, and Eyyunni's Mex Sequences* (`arXiv:2505.22588`).

All objects are stated directly on canonical shared carriers:
- `Nat.Partition n` for ordinary partitions, `Nat.Partition.mex` for the minimal excludant,
- `Nat.Partition.overpartitions n` (`Nat.Partition n × Finset ℕ`) for overpartitions,
- `Combinatorics.ColoredPartition` for two-colored odd-part partitions.

## Main declarations

- `Papers.arxiv_2505_22588.mexSeqLen`: length in `ℕ∞` of the longest sequence of consecutive
  missing positive integers starting at `p.mex` (`⊤` when no part exceeds `p.mex`).
- `Papers.arxiv_2505_22588.HasMexSeqAtLeast`, `Papers.arxiv_2505_22588.mexPartitions`,
  `Papers.arxiv_2505_22588.mexPartitionCount`: partitions `P_r^{\mathrm{mex}}(n)` with mex
  sequence of length at least `r`, monotonicity in `r`, and `P_1^{\mathrm{mex}}(n) = P(n)`.
- `Papers.arxiv_2505_22588.noEvenLtPartitions`, `Papers.arxiv_2505_22588.noEvenLtCount`:
  partitions `P_e^{>r}(n)` with no even part less than `r`.
- `Papers.arxiv_2505_22588.oddTwoColorWeight`, `Papers.arxiv_2505_22588.oddTwoColorPartitions`,
  `Papers.arxiv_2505_22588.oddTwoColorCount`: two-colored odd-part partitions
  `P_{o,2}^{>r}(n)` with parts greater than `r` occurring in two colors.
- `Papers.arxiv_2505_22588.IsRestrictedOverpartition`,
  `Papers.arxiv_2505_22588.restrictedOverpartitions`,
  `Papers.arxiv_2505_22588.restrictedOverpartitionCount`: overpartitions `\overline{P}_r(n)`
  whose non-overlined parts are strictly greater than `r` and congruent to `r + 1` modulo `2`.
- `Papers.arxiv_2505_22588.HasNoGaps`, `Papers.arxiv_2505_22588.noGapsPartitions`:
  partitions in which every integer from `1` to the largest part appears at least once.
- `Papers.arxiv_2505_22588.partwiseAdd`: part-wise addition `λ ⊕ μ` of partitions sorted
  weakly decreasing.

## Source correspondence

Source file: `HS_KaurRanaEyyunni_0526.tex` (`arXiv:2505.22588`):
- Section 1, Definition 1.1 (`L82-84`): `Nat.Partition.mex` (upstream canonical carrier).
- Section 1, Definition 1.2 (`L90-92`): `mexSeqLen`, `mexSeqLen_eq_top_iff`,
  `le_mexSeqLen_iff`.
- Section 1, Example 1.3 (`L96-100`): `example_mex_four`, `example_mex_nine_four`,
  `example_mex_four_three_two_one`.
- Section 1, Definition 1.4 (`L104-107`) and remarks (`L109`): `HasMexSeqAtLeast`,
  `mexPartitions`, `mexPartitionCount`, `mexPartitions_succ_subset`, `mexPartitions_one`.
- Section 1, Definition 1.6 (`L121-125`): `noEvenLtPartitions`, `noEvenLtCount`,
  `oddTwoColorWeight`, `oddTwoColorPartitions`, `oddTwoColorCount`.
- Section 1, no-gaps observation (`L157-162`): `HasNoGaps`, `noGapsPartitions`,
  `hasNoGaps_iff_mexSeqLen_eq_top`.
- Section 2, Definition 2.2 (`\label{opr}`, `L229-231`): `IsRestrictedOverpartition`,
  `restrictedOverpartitions`, `restrictedOverpartitionCount`.
- Section 2, part-wise combination (`L241`): `partwiseAdd`, `partwiseAdd_example`.

## Formalization Notes

None for the definitions in this file. See `README.md#formalization-notes` for proof-step
discrepancies in Section 2.
-/

public section

namespace Papers.arxiv_2505_22588

open Nat.Partition

/-! ### Part-wise addition of lists and partitions -/

/-- Element-wise sum of two lists of natural numbers, padding the shorter list with zeros. -/
@[expose] def listPartwiseAdd : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: listPartwiseAdd xs ys

theorem listPartwiseAdd_def :
    (∀ ys, listPartwiseAdd [] ys = ys) ∧
    (∀ xs, listPartwiseAdd xs [] = xs) ∧
    (∀ x xs y ys, listPartwiseAdd (x :: xs) (y :: ys) = (x + y) :: listPartwiseAdd xs ys) :=
  ⟨fun _ ↦ rfl, fun xs ↦ by cases xs <;> rfl, fun _ _ _ _ ↦ rfl⟩

@[simp]
theorem listPartwiseAdd_nil_left (ys : List ℕ) : listPartwiseAdd [] ys = ys := rfl

@[simp]
theorem listPartwiseAdd_nil_right (xs : List ℕ) : listPartwiseAdd xs [] = xs := by
  cases xs <;> rfl

@[simp]
theorem listPartwiseAdd_cons_cons (x y : ℕ) (xs ys : List ℕ) :
    listPartwiseAdd (x :: xs) (y :: ys) = (x + y) :: listPartwiseAdd xs ys := rfl

/-- Commutativity of `listPartwiseAdd`. -/
theorem listPartwiseAdd_comm (xs ys : List ℕ) :
    listPartwiseAdd xs ys = listPartwiseAdd ys xs := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys => simp [add_comm, ih]

/-- Length of `listPartwiseAdd xs ys` is `max xs.length ys.length`. -/
@[simp]
theorem length_listPartwiseAdd (xs ys : List ℕ) :
    (listPartwiseAdd xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys => simp [ih]

/-- Indexing into `listPartwiseAdd xs ys` via `getElem?` and `Option.getD 0` sums the entries. -/
@[simp]
theorem getElem?_getD_listPartwiseAdd (xs ys : List ℕ) (k : ℕ) :
    (listPartwiseAdd xs ys)[k]?.getD 0 = xs[k]?.getD 0 + ys[k]?.getD 0 := by
  induction xs generalizing ys k with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      cases k with
      | zero => simp
      | succ k => simpa using ih ys k

/-- Indexing into `listPartwiseAdd xs ys` (with default `0`) sums the entries. -/
theorem getD_listPartwiseAdd (xs ys : List ℕ) (k : ℕ) :
    (listPartwiseAdd xs ys).getD k 0 = xs.getD k 0 + ys.getD k 0 := by
  simp only [List.getD_eq_getElem?_getD, getElem?_getD_listPartwiseAdd]

/-- Sum of `listPartwiseAdd xs ys` equals `xs.sum + ys.sum`. -/
@[simp]
theorem sum_listPartwiseAdd (xs ys : List ℕ) :
    (listPartwiseAdd xs ys).sum = xs.sum + ys.sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [listPartwiseAdd_cons_cons, List.sum_cons, ih]
      omega

/-- Every element of `listPartwiseAdd xs ys` is positive if all elements of `xs` and `ys` are. -/
theorem pos_of_mem_listPartwiseAdd {xs ys : List ℕ}
    (hxs : ∀ a ∈ xs, 0 < a) (hys : ∀ b ∈ ys, 0 < b) {c : ℕ}
    (hc : c ∈ listPartwiseAdd xs ys) : 0 < c := by
  induction xs generalizing ys with
  | nil => exact hys c hc
  | cons x xs ih =>
    cases ys with
    | nil => exact hxs c hc
    | cons y ys =>
      simp only [listPartwiseAdd_cons_cons, List.mem_cons] at hc
      rcases hc with rfl | hc
      · have hx := hxs x (by simp); omega
      · exact ih (fun a ha ↦ hxs a (by simp [ha])) (fun b hb ↦ hys b (by simp [hb])) hc

/-- `listPartwiseAdd` preserves weakly decreasing order (`List.Pairwise (· ≥ ·)`). -/
theorem pairwise_ge_listPartwiseAdd {xs ys : List ℕ}
    (hxs : xs.Pairwise (· ≥ ·)) (hys : ys.Pairwise (· ≥ ·)) :
    (listPartwiseAdd xs ys).Pairwise (· ≥ ·) := by
  induction xs generalizing ys with
  | nil => simpa using hys
  | cons x xs ih =>
    cases ys with
    | nil => simpa using hxs
    | cons y ys =>
      rw [listPartwiseAdd_cons_cons, List.pairwise_cons]
      rw [List.pairwise_cons] at hxs hys
      refine ⟨fun c hc ↦ ?_, ih hxs.2 hys.2⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      have hget : (listPartwiseAdd xs ys)[k] = (listPartwiseAdd xs ys).getD k 0 :=
        (List.getD_eq_getElem (listPartwiseAdd xs ys) 0 hk).symm
      rw [hget, getD_listPartwiseAdd]
      have hx_le : xs.getD k 0 ≤ x := by
        by_cases hkx : k < xs.length
        · rw [List.getD_eq_getElem _ _ hkx]
          exact hxs.1 _ (List.getElem_mem hkx)
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hkx)]
          exact Nat.zero_le x
      have hy_le : ys.getD k 0 ≤ y := by
        by_cases hky : k < ys.length
        · rw [List.getD_eq_getElem _ _ hky]
          exact hys.1 _ (List.getElem_mem hky)
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hky)]
          exact Nat.zero_le y
      omega

/-- Part-wise sum `p ⊕ q` of partitions `p : Nat.Partition m` and `q : Nat.Partition k`,
formed by adding their weakly decreasing part lists element-wise (padding with zeros). -/
@[expose] def partwiseAdd {m k : ℕ} (p : Nat.Partition m) (q : Nat.Partition k) :
    Nat.Partition (m + k) where
  parts := listPartwiseAdd (p.parts.sort (· ≥ ·)) (q.parts.sort (· ≥ ·))
  parts_pos := by
    intro a ha
    rw [Multiset.mem_coe] at ha
    exact pos_of_mem_listPartwiseAdd
      (fun x hx ↦ p.parts_pos ((Multiset.mem_sort _).mp hx))
      (fun y hy ↦ q.parts_pos ((Multiset.mem_sort _).mp hy)) ha
  parts_sum := by
    rw [Multiset.sum_coe, sum_listPartwiseAdd]
    have hp : (p.parts.sort (· ≥ ·)).sum = m := by
      rw [← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]
    have hq : (q.parts.sort (· ≥ ·)).sum = k := by
      rw [← Multiset.sum_coe, Multiset.sort_eq, q.parts_sum]
    rw [hp, hq]

theorem partwiseAdd_def {m k : ℕ} (p : Nat.Partition m) (q : Nat.Partition k) :
    (partwiseAdd p q).parts =
      (listPartwiseAdd (p.parts.sort (· ≥ ·)) (q.parts.sort (· ≥ ·)) : Multiset ℕ) :=
  rfl

/-- Sorting the parts of `partwiseAdd p q` weakly decreasingly yields `listPartwiseAdd` directly. -/
@[simp]
theorem sort_parts_partwiseAdd {m k : ℕ} (p : Nat.Partition m) (q : Nat.Partition k) :
    (partwiseAdd p q).parts.sort (· ≥ ·) =
      listPartwiseAdd (p.parts.sort (· ≥ ·)) (q.parts.sort (· ≥ ·)) := by
  have hpw := pairwise_ge_listPartwiseAdd
    (Multiset.pairwise_sort p.parts (· ≥ ·)) (Multiset.pairwise_sort q.parts (· ≥ ·))
  exact List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 ↦ by omega)
    (Multiset.pairwise_sort _ _) hpw
    (Multiset.coe_eq_coe.mp (Multiset.sort_eq (partwiseAdd p q).parts _))

/-- Part-wise addition is commutative up to the arithmetic cast `m + k = k + m`. -/
theorem partwiseAdd_parts_comm {m k : ℕ} (p : Nat.Partition m) (q : Nat.Partition k) :
    (partwiseAdd p q).parts = (partwiseAdd q p).parts := by
  simp [partwiseAdd_def, listPartwiseAdd_comm]

/-- Adding the empty partition of `0` on the right preserves the multiset of parts. -/
@[simp]
theorem partwiseAdd_zero_right_parts {m : ℕ} (p : Nat.Partition m) (q : Nat.Partition 0) :
    (partwiseAdd p q).parts = p.parts := by
  rw [partwiseAdd_def, Nat.Partition.partition_zero_parts]
  simp [Multiset.sort_eq]

/-- Adding the empty partition of `0` on the left preserves the multiset of parts. -/
@[simp]
theorem partwiseAdd_zero_left_parts {k : ℕ} (p : Nat.Partition 0) (q : Nat.Partition k) :
    (partwiseAdd p q).parts = q.parts := by
  rw [partwiseAdd_parts_comm, partwiseAdd_zero_right_parts]

/-! ### Minimal excludant sequences and `P_r^{\mathrm{mex}}(n)` -/

/-- A partition `p` has a **mex sequence of length at least `r`** if none of the `r` consecutive
integers `p.mex, p.mex + 1, ..., p.mex + r - 1` appears as a part of `p`. -/
@[expose] def HasMexSeqAtLeast (r : ℕ) {n : ℕ} (p : Nat.Partition n) : Prop :=
  ∀ j < r, p.mex + j ∉ p.parts

theorem hasMexSeqAtLeast_def (r : ℕ) {n : ℕ} (p : Nat.Partition n) :
    HasMexSeqAtLeast r p ↔ ∀ j < r, p.mex + j ∉ p.parts := Iff.rfl

@[simp, grind =]
theorem hasMexSeqAtLeast_iff {r n : ℕ} {p : Nat.Partition n} :
    HasMexSeqAtLeast r p ↔ ∀ j < r, p.mex + j ∉ p.parts := Iff.rfl

/-- Decidability of `HasMexSeqAtLeast` (classical, since `Nat.Partition.mex` uses `Nat.find`). -/
noncomputable instance instDecidableHasMexSeqAtLeast (r : ℕ) {n : ℕ} (p : Nat.Partition n) :
    Decidable (HasMexSeqAtLeast r p) := by
  classical exact inferInstance

/-- The minimal excludant `p.mex` is always positive. -/
theorem mex_pos {n : ℕ} (p : Nat.Partition n) : 0 < p.mex :=
  (Nat.Partition.mex_eq_iff (p := p).mp rfl).1

/-- The minimal excludant `p.mex` does not occur as a part of `p`. -/
theorem mex_notMem_parts {n : ℕ} (p : Nat.Partition n) : p.mex ∉ p.parts := by
  have h := (Nat.Partition.mex_eq_iff (p := p).mp rfl).2.1
  exact Multiset.count_eq_zero.mp h

/-- Every positive integer strictly below `p.mex` occurs as a part of `p`. -/
theorem mem_parts_of_pos_of_lt_mex {n t : ℕ} {p : Nat.Partition n}
    (ht0 : 0 < t) (htm : t < p.mex) : t ∈ p.parts := by
  have h := (Nat.Partition.mex_eq_iff (p := p).mp rfl).2.2 t ht0 htm
  exact Multiset.count_pos.mp h

/-- Characterization of `p.mex = m` via membership in `p.parts`. -/
theorem mex_eq_iff_mem {n m : ℕ} {p : Nat.Partition n} :
    p.mex = m ↔ 0 < m ∧ m ∉ p.parts ∧ ∀ t, 0 < t → t < m → t ∈ p.parts := by
  rw [Nat.Partition.mex_eq_iff]
  simp only [Multiset.count_eq_zero, Multiset.count_pos]

/-- Length in `ℕ∞` of the **mex sequence** of `p`: the longest sequence of consecutive missing
integers starting at `p.mex`, or `⊤` when `p` has no part strictly larger than `p.mex`. -/
@[expose] noncomputable def mexSeqLen {n : ℕ} (p : Nat.Partition n) : ℕ∞ :=
  @dite ℕ∞ (∃ k, p.mex < k ∧ k ∈ p.parts) (Classical.propDecidable _)
    (fun h ↦ ((@Nat.find (fun k ↦ p.mex < k ∧ k ∈ p.parts)
      (Classical.decPred _) h - p.mex : ℕ) : ℕ∞))
    (fun _ ↦ ⊤)

theorem mexSeqLen_def {n : ℕ} (p : Nat.Partition n) :
    mexSeqLen p =
      @dite ℕ∞ (∃ k, p.mex < k ∧ k ∈ p.parts) (Classical.propDecidable _)
        (fun h ↦ ((@Nat.find (fun k ↦ p.mex < k ∧ k ∈ p.parts)
          (Classical.decPred _) h - p.mex : ℕ) : ℕ∞))
        (fun _ ↦ ⊤) :=
  rfl

/-- The mex sequence of `p` is infinite (`mexSeqLen p = ⊤`) if and only if no part of `p` exceeds
`p.mex`. -/
theorem mexSeqLen_eq_top_iff {n : ℕ} {p : Nat.Partition n} :
    mexSeqLen p = ⊤ ↔ ∀ k ∈ p.parts, k < p.mex := by
  by_cases h : ∃ k, p.mex < k ∧ k ∈ p.parts
  · rw [mexSeqLen_def, dite_eq_left h]
    simp only [ENat.natCast_ne_top, false_iff]
    push Not
    obtain ⟨k, hlt, hk⟩ := h
    exact ⟨k, hk, hlt.le⟩
  · rw [mexSeqLen_def, dite_eq_right h]
    simp only [true_iff]
    intro k hk
    by_contra! hge
    rcases eq_or_lt_of_le hge with rfl | hlt
    · exact mex_notMem_parts p hk
    · exact h ⟨k, hlt, hk⟩

/-- `mexSeqLen p = (r : ℕ∞)` if and only if `p.mex + j ∉ p.parts` for all `j < r` and
`p.mex + r ∈ p.parts`. -/
theorem mexSeqLen_eq_coe_iff {n r : ℕ} {p : Nat.Partition n} :
    mexSeqLen p = (r : ℕ∞) ↔ (∀ j < r, p.mex + j ∉ p.parts) ∧ p.mex + r ∈ p.parts := by
  by_cases h : ∃ k, p.mex < k ∧ k ∈ p.parts
  · rw [mexSeqLen_def, dite_eq_left h, Nat.cast_inj]
    set m := @Nat.find (fun k ↦ p.mex < k ∧ k ∈ p.parts) (Classical.decPred _) h
    have hm : p.mex < m ∧ m ∈ p.parts :=
      @Nat.find_spec (fun k ↦ p.mex < k ∧ k ∈ p.parts) (Classical.decPred _) h
    constructor
    · intro hr
      have hm_eq : m = p.mex + r := by omega
      refine ⟨fun j hj hmem ↦ ?_, hm_eq ▸ hm.2⟩
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · exact mex_notMem_parts p (by simpa using hmem)
      · have hle : m ≤ p.mex + j :=
          @Nat.find_min' (fun k ↦ p.mex < k ∧ k ∈ p.parts) (Classical.decPred _) h _
            ⟨by omega, hmem⟩
        omega
    · rintro ⟨hmiss, hmem⟩
      have hrpos : 0 < r := by
        by_contra hr0
        have hr_eq : r = 0 := by omega
        subst hr_eq
        exact mex_notMem_parts p (by simpa using hmem)
      have hle : m ≤ p.mex + r :=
        @Nat.find_min' (fun k ↦ p.mex < k ∧ k ∈ p.parts) (Classical.decPred _) h _
          ⟨by omega, hmem⟩
      have hge : p.mex + r ≤ m := by
        by_contra hlt
        have hj : m - p.mex < r := by omega
        have hEq : p.mex + (m - p.mex) = m := by omega
        have hm' : p.mex + (m - p.mex) ∈ p.parts := hEq.symm ▸ hm.2
        exact hmiss (m - p.mex) hj hm'
      omega
  · rw [mexSeqLen_def, dite_eq_right h]
    simp only [ENat.top_ne_natCast, false_iff]
    rintro ⟨_, hmem⟩
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · exact mex_notMem_parts p (by simpa using hmem)
    · exact h ⟨p.mex + r, by omega, hmem⟩

/-- A partition `p` satisfies `(r : ℕ∞) ≤ mexSeqLen p` if and only if `HasMexSeqAtLeast r p`. -/
theorem le_mexSeqLen_iff {r n : ℕ} {p : Nat.Partition n} :
    (r : ℕ∞) ≤ mexSeqLen p ↔ HasMexSeqAtLeast r p := by
  rw [hasMexSeqAtLeast_iff]
  by_cases h : ∃ k, p.mex < k ∧ k ∈ p.parts
  · rw [mexSeqLen_def, dite_eq_left h, Nat.cast_le]
    set m := @Nat.find (fun k ↦ p.mex < k ∧ k ∈ p.parts) (Classical.decPred _) h
    have hm : p.mex < m ∧ m ∈ p.parts :=
      @Nat.find_spec (fun k ↦ p.mex < k ∧ k ∈ p.parts) (Classical.decPred _) h
    constructor
    · intro hr j hj hmem
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · exact mex_notMem_parts p (by simpa using hmem)
      · have hle : m ≤ p.mex + j :=
          @Nat.find_min' (fun k ↦ p.mex < k ∧ k ∈ p.parts) (Classical.decPred _) h _
            ⟨by omega, hmem⟩
        omega
    · intro hmiss
      by_contra hlt
      have hj : m - p.mex < r := by omega
      have hEq : p.mex + (m - p.mex) = m := by omega
      have hm' : p.mex + (m - p.mex) ∈ p.parts := hEq.symm ▸ hm.2
      exact hmiss (m - p.mex) hj hm'
  · rw [mexSeqLen_def, dite_eq_right h]
    simp only [le_top, true_iff]
    intro j _ hmem
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact mex_notMem_parts p (by simpa using hmem)
    · exact h ⟨p.mex + j, by omega, hmem⟩

/-- The finite set `P_r^{\mathrm{mex}}(n)` of partitions of `n` whose mex sequence has length at
least `r`. -/
@[expose] noncomputable def mexPartitions (r n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter (HasMexSeqAtLeast r)

theorem mexPartitions_def (r n : ℕ) :
    mexPartitions r n = Finset.univ.filter (HasMexSeqAtLeast r) := rfl

@[simp, grind =]
theorem mem_mexPartitions {r n : ℕ} {p : Nat.Partition n} :
    p ∈ mexPartitions r n ↔ HasMexSeqAtLeast r p := by
  simp [mexPartitions_def]

/-- Equivalent membership characterization in `mexPartitions r n` via `mexSeqLen`. -/
theorem mem_mexPartitions_iff_le_mexSeqLen {r n : ℕ} {p : Nat.Partition n} :
    p ∈ mexPartitions r n ↔ (r : ℕ∞) ≤ mexSeqLen p := by
  rw [mem_mexPartitions, le_mexSeqLen_iff]

/-- The counting function `p_r^{\mathrm{mex}}(n) = |P_r^{\mathrm{mex}}(n)|`. -/
@[expose] noncomputable def mexPartitionCount (r n : ℕ) : ℕ := (mexPartitions r n).card

theorem mexPartitionCount_def (r n : ℕ) :
    mexPartitionCount r n = (mexPartitions r n).card := rfl

/-- Monotonicity of `P_r^{\mathrm{mex}}(n)`: `P_{r+1}^{\mathrm{mex}}(n) ⊆ P_r^{\mathrm{mex}}(n)`. -/
theorem mexPartitions_succ_subset (r n : ℕ) :
    mexPartitions (r + 1) n ⊆ mexPartitions r n := by
  intro p hp
  rw [mem_mexPartitions, hasMexSeqAtLeast_iff] at hp ⊢
  intro j hj
  exact hp j (by omega)

/-- Every partition of `n` has a mex sequence of length at least `1`, so `P_1^{\mathrm{mex}}(n)`
is the set of all partitions of `n`. -/
@[simp]
theorem mexPartitions_one (n : ℕ) :
    mexPartitions 1 n = (Finset.univ : Finset (Nat.Partition n)) := by
  ext p
  simp only [mem_mexPartitions, hasMexSeqAtLeast_iff, Finset.mem_univ, iff_true]
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  simpa using mex_notMem_parts p

/-- For every `n`, `p_1^{\mathrm{mex}}(n) = p(n)`. -/
@[simp]
theorem mexPartitionCount_one (n : ℕ) :
    mexPartitionCount 1 n = Fintype.card (Nat.Partition n) := by
  rw [mexPartitionCount_def, mexPartitions_one, Finset.card_univ]

/-- The unique empty partition of `0` belongs to `P_r^{\mathrm{mex}}(0)` for all `r`. -/
@[simp]
theorem mexPartitions_zero (r : ℕ) : mexPartitions r 0 = {default} := by
  ext p
  simp only [mem_mexPartitions, hasMexSeqAtLeast_iff, Finset.mem_singleton]
  constructor
  · intro _; exact Subsingleton.elim p default
  · rintro rfl j _
    simp [Nat.Partition.partition_zero_parts]

@[simp]
theorem mexPartitionCount_zero (r : ℕ) : mexPartitionCount r 0 = 1 := by
  rw [mexPartitionCount_def, mexPartitions_zero, Finset.card_singleton]

/-! ### Partitions with no gaps -/

/-- A partition `p` has **no gaps** if every positive integer `t` up to its largest part occurs in
`p` (equivalently, every `t` with `1 ≤ t ≤ a` for some `a ∈ p.parts` satisfies `t ∈ p.parts`). -/
@[expose] def HasNoGaps {n : ℕ} (p : Nat.Partition n) : Prop :=
  ∀ a ∈ p.parts, ∀ t, 0 < t → t ≤ a → t ∈ p.parts

theorem hasNoGaps_def {n : ℕ} (p : Nat.Partition n) :
    HasNoGaps p ↔ ∀ a ∈ p.parts, ∀ t, 0 < t → t ≤ a → t ∈ p.parts := Iff.rfl

@[simp, grind =]
theorem hasNoGaps_iff {n : ℕ} {p : Nat.Partition n} :
    HasNoGaps p ↔ ∀ a ∈ p.parts, ∀ t, 0 < t → t ≤ a → t ∈ p.parts := Iff.rfl

/-- Decidability of `HasNoGaps`. -/
instance instDecidableHasNoGaps {n : ℕ} (p : Nat.Partition n) : Decidable (HasNoGaps p) :=
  decidable_of_iff (∀ a ∈ p.parts.toFinset, Finset.Icc 1 a ⊆ p.parts.toFinset) (by
    simp only [Finset.subset_iff, Multiset.mem_toFinset, Finset.mem_Icc, hasNoGaps_iff]
    exact ⟨fun h a ha t ht0 hta ↦ h a ha ⟨ht0, hta⟩,
      fun h a ha t ht ↦ h a ha t ht.1 ht.2⟩)

/-- The finite set of partitions of `n` with no gaps. -/
@[expose] def noGapsPartitions (n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter HasNoGaps

theorem noGapsPartitions_def (n : ℕ) :
    noGapsPartitions n = Finset.univ.filter HasNoGaps := rfl

@[simp, grind =]
theorem mem_noGapsPartitions {n : ℕ} {p : Nat.Partition n} :
    p ∈ noGapsPartitions n ↔ HasNoGaps p := by
  simp [noGapsPartitions_def]

/-- A partition has no gaps if and only if its mex sequence is infinite (`mexSeqLen p = ⊤`). -/
theorem hasNoGaps_iff_mexSeqLen_eq_top {n : ℕ} {p : Nat.Partition n} :
    HasNoGaps p ↔ mexSeqLen p = ⊤ := by
  rw [hasNoGaps_iff, mexSeqLen_eq_top_iff]
  constructor
  · intro h k hk
    by_contra! hge
    exact mex_notMem_parts p (h k hk p.mex (mex_pos p) hge)
  · intro h a ha t ht0 hta
    exact mem_parts_of_pos_of_lt_mex ht0 (lt_of_le_of_lt hta (h a ha))

/-- Every partition with no gaps belongs to `P_r^{\mathrm{mex}}(n)` for every `r`. -/
theorem mem_mexPartitions_of_hasNoGaps {r n : ℕ} {p : Nat.Partition n} (hp : HasNoGaps p) :
    p ∈ mexPartitions r n := by
  rw [mem_mexPartitions_iff_le_mexSeqLen, hasNoGaps_iff_mexSeqLen_eq_top.mp hp]
  exact le_top

/-! ### Partitions `P_e^{>r}(n)` and two-colored partitions `P_{o,2}^{>r}(n)` -/

/-- The finite set `P_e^{>r}(n)` of partitions of `n` in which no even integer strictly less than
`r` is allowed to be a part. -/
@[expose] def noEvenLtPartitions (r n : ℕ) : Finset (Nat.Partition n) :=
  Nat.Partition.restricted n (fun a ↦ Even a → r ≤ a)

theorem noEvenLtPartitions_def (r n : ℕ) :
    noEvenLtPartitions r n = Nat.Partition.restricted n (fun a ↦ Even a → r ≤ a) := rfl

@[simp, grind =]
theorem mem_noEvenLtPartitions {r n : ℕ} {p : Nat.Partition n} :
    p ∈ noEvenLtPartitions r n ↔ ∀ a ∈ p.parts, Even a → r ≤ a := by
  simp [noEvenLtPartitions_def, Nat.Partition.restricted]

/-- The counting function `p_e^{>r}(n) = |P_e^{>r}(n)|`. -/
@[expose] def noEvenLtCount (r n : ℕ) : ℕ := (noEvenLtPartitions r n).card

theorem noEvenLtCount_def (r n : ℕ) : noEvenLtCount r n = (noEvenLtPartitions r n).card := rfl

/-- Color multiplicity sequence defining `P_{o,2}^{>r}(n)`: odd parts have `2` colors if strictly
greater than `r`, `1` color if at most `r`, and even parts have `0` colors (disallowed). -/
@[expose] def oddTwoColorWeight (r m : ℕ) : ℕ :=
  if Odd m then (if r < m then 2 else 1) else 0

theorem oddTwoColorWeight_def (r m : ℕ) :
    oddTwoColorWeight r m = if Odd m then (if r < m then 2 else 1) else 0 := rfl

@[simp]
theorem oddTwoColorWeight_of_even {r m : ℕ} (hm : Even m) : oddTwoColorWeight r m = 0 := by
  simp [oddTwoColorWeight_def, Nat.not_odd_iff_even.mpr hm]

@[simp]
theorem oddTwoColorWeight_of_odd_le {r m : ℕ} (hm : Odd m) (hle : m ≤ r) :
    oddTwoColorWeight r m = 1 := by
  simp [oddTwoColorWeight_def, hm, Nat.not_lt.mpr hle]

@[simp]
theorem oddTwoColorWeight_of_odd_gt {r m : ℕ} (hm : Odd m) (hgt : r < m) :
    oddTwoColorWeight r m = 2 := by
  simp [oddTwoColorWeight_def, hm, hgt]

/-- Canonical carrier for `P_{o,2}^{>r}(n)`: colored partitions of `n` into odd parts where parts
greater than `r` come in two colors (`0` and `1`) and odd parts `≤ r` have color `0`. -/
abbrev OddTwoColorPartition (r n : ℕ) : Type :=
  Combinatorics.ColoredPartition (oddTwoColorWeight r) n

/-- The counting function `p_{o,2}^{>r}(n) = |P_{o,2}^{>r}(n)|`. -/
@[expose] noncomputable def oddTwoColorCount (r n : ℕ) : ℕ :=
  Fintype.card (OddTwoColorPartition r n)

theorem oddTwoColorCount_def (r n : ℕ) :
    oddTwoColorCount r n = Fintype.card (OddTwoColorPartition r n) := rfl

/-- Bridge to `Combinatorics.weightedPartitionCount`. -/
theorem oddTwoColorCount_eq_weightedPartitionCount (r n : ℕ) :
    oddTwoColorCount r n = Combinatorics.weightedPartitionCount (oddTwoColorWeight r) n :=
  Combinatorics.card_coloredPartition (oddTwoColorWeight r) n

/-! ### Restricted overpartitions `\overline{P}_r(n)` -/

/-- Predicate characterizing overpartitions `(p, S) ∈ \overline{P}_r(n)`: `(p, S)` is an
overpartition of `n` whose non-overlined parts `p.parts - S.val` are all strictly greater than `r`
and have the same parity as `r + 1`. -/
@[expose] def IsRestrictedOverpartition (r : ℕ) {n : ℕ}
    (x : Nat.Partition n × Finset ℕ) : Prop :=
  Nat.Partition.IsOverpartition x.1 x.2 ∧
    ∀ a ∈ x.1.parts - x.2.val, r < a ∧ a % 2 = (r + 1) % 2

theorem isRestrictedOverpartition_def (r : ℕ) {n : ℕ} (x : Nat.Partition n × Finset ℕ) :
    IsRestrictedOverpartition r x ↔
      Nat.Partition.IsOverpartition x.1 x.2 ∧
        ∀ a ∈ x.1.parts - x.2.val, r < a ∧ a % 2 = (r + 1) % 2 := Iff.rfl

@[simp, grind =]
theorem isRestrictedOverpartition_iff {r n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    IsRestrictedOverpartition r x ↔
      x.2 ⊆ x.1.parts.toFinset ∧ ∀ a ∈ x.1.parts - x.2.val, r < a ∧ a % 2 = (r + 1) % 2 := Iff.rfl

/-- Decidability of `IsRestrictedOverpartition`. -/
instance instDecidableIsRestrictedOverpartition (r : ℕ) {n : ℕ}
    (x : Nat.Partition n × Finset ℕ) : Decidable (IsRestrictedOverpartition r x) :=
  decidable_of_iff
    (x.2 ⊆ x.1.parts.toFinset ∧ ∀ a ∈ x.1.parts - x.2.val, r < a ∧ a % 2 = (r + 1) % 2)
    isRestrictedOverpartition_iff.symm

/-- The finite set `\overline{P}_r(n)` of overpartitions of `n` where non-overlined parts are
strictly greater than `r` and have the same parity as `r + 1`. -/
@[expose] def restrictedOverpartitions (r n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  (Nat.Partition.overpartitions n).filter (fun x ↦
    ∀ a ∈ x.1.parts - x.2.val, r < a ∧ a % 2 = (r + 1) % 2)

theorem restrictedOverpartitions_def (r n : ℕ) :
    restrictedOverpartitions r n =
      (Nat.Partition.overpartitions n).filter (fun x ↦
        ∀ a ∈ x.1.parts - x.2.val, r < a ∧ a % 2 = (r + 1) % 2) := rfl

@[simp, grind =]
theorem mem_restrictedOverpartitions {r n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ restrictedOverpartitions r n ↔ IsRestrictedOverpartition r x := by
  simp [restrictedOverpartitions_def, isRestrictedOverpartition_iff]

/-- The counting function `\overline{p}_r(n) = |\overline{P}_r(n)|`. -/
@[expose] def restrictedOverpartitionCount (r n : ℕ) : ℕ := (restrictedOverpartitions r n).card

theorem restrictedOverpartitionCount_def (r n : ℕ) :
    restrictedOverpartitionCount r n = (restrictedOverpartitions r n).card := rfl

/-- Characterization of `r = 1`: non-overlined parts are even (since every partition part is
positive, `Even a` implies `1 < a`). -/
theorem isRestrictedOverpartition_one_iff {n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    IsRestrictedOverpartition 1 x ↔
      Nat.Partition.IsOverpartition x.1 x.2 ∧ ∀ a ∈ x.1.parts - x.2.val, Even a := by
  rw [isRestrictedOverpartition_iff, Nat.Partition.isOverpartition_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun a ha ↦ ?_
  have hapos : 0 < a := x.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha)
  rw [Nat.even_iff]
  omega

private theorem sigma_sub_both_ext {α : Type*} {f g : α → ℕ}
    {P : ∀ a, Nat.Partition (f a) → Prop} {Q : ∀ a, Nat.Partition (g a) → Prop}
    {x y : Σ a : α, {p : Nat.Partition (f a) // P a p} × {q : Nat.Partition (g a) // Q a q}}
    (h1 : x.1 = y.1) (h2 : x.2.1.1.parts = y.2.1.1.parts) (h3 : x.2.2.1.parts = y.2.2.1.parts) :
    x = y := by
  obtain ⟨a₁, ⟨p₁, _⟩, ⟨q₁, _⟩⟩ := x
  obtain ⟨a₂, ⟨p₂, _⟩, ⟨q₂, _⟩⟩ := y
  dsimp at h1 h2 h3
  subst h1
  exact congrArg (Sigma.mk a₁)
    (Prod.ext (Subtype.ext (Nat.Partition.ext h2)) (Subtype.ext (Nat.Partition.ext h3)))

/-- Canonical splitting of `\overline{P}_r(n)` into pairs `(λ, μ)` of a distinct-part partition
`λ` of `k ≤ n` and a partition `μ` of `n - k` whose parts are `> r` and `≡ r + 1 (mod 2)`. -/
def restrictedOverpartitionsEquiv (r n : ℕ) :
    {x // x ∈ restrictedOverpartitions r n} ≃
      Σ k : Fin (n + 1),
        {p // p ∈ Nat.Partition.distincts k.1} ×
          {q // q ∈ Nat.Partition.restricted (n - k.1) (fun a ↦ r < a ∧ a % 2 = (r + 1) % 2)} where
  toFun x :=
    let hx := mem_restrictedOverpartitions.mp x.2
    let y := Nat.Partition.overpartitionsEquiv n ⟨x.1, Nat.Partition.mem_overpartitions.mpr hx.1⟩
    ⟨y.1, y.2.1, ⟨y.2.2, by
      simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and,
        Nat.Partition.overpartitionsEquiv_apply_snd_snd_parts, y]
      exact hx.2⟩⟩
  invFun y :=
    let x := (Nat.Partition.overpartitionsEquiv n).symm ⟨y.1, y.2.1, y.2.2.1⟩
    ⟨x.1, by
      rw [mem_restrictedOverpartitions, isRestrictedOverpartition_iff]
      refine ⟨Nat.Partition.mem_overpartitions.mp x.2, ?_⟩
      have hparts : x.1.1.parts - x.1.2.val = y.2.2.1.parts := by
        simp only [x, Nat.Partition.overpartitionsEquiv_symm_apply_fst_parts,
          Nat.Partition.overpartitionsEquiv_symm_apply_snd]
        have hnodup : y.2.1.1.parts.Nodup := by
          have hy := y.2.1.2
          simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          exact hy
        have hdedup : y.2.1.1.parts.toFinset.val = y.2.1.1.parts :=
          Multiset.dedup_eq_self.mpr hnodup
        rw [hdedup, add_tsub_cancel_left]
      rw [hparts]
      have hy := y.2.2.2
      simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact hy⟩
  left_inv x := by
    apply Subtype.ext
    dsimp only
    set y := Nat.Partition.overpartitionsEquiv n
      ⟨x.1, Nat.Partition.mem_overpartitions.mpr (mem_restrictedOverpartitions.mp x.2).1⟩
    have hy : (⟨y.1, y.2.1, y.2.2⟩ :
        Σ k : Fin (n + 1), {p // p ∈ Nat.Partition.distincts k.1} × Nat.Partition (n - k.1)) =
        y := by
      rcases y with ⟨a, b, c⟩; rfl
    rw [hy]
    exact congrArg Subtype.val ((Nat.Partition.overpartitionsEquiv n).symm_apply_apply _)
  right_inv y := by
    obtain ⟨k, ⟨d, hd⟩, ⟨q, hq⟩⟩ := y
    dsimp only
    have h := (Nat.Partition.overpartitionsEquiv n).apply_symm_apply ⟨k, ⟨d, hd⟩, q⟩
    refine sigma_sub_both_ext ?_ ?_ ?_ <;> dsimp only
    · exact congrArg Sigma.fst h
    · exact congrArg (fun z ↦ z.2.1.1.parts) h
    · exact congrArg (fun z ↦ z.2.2.parts) h

@[simp]
theorem restrictedOverpartitionsEquiv_apply_fst_val (r n : ℕ)
    (x : {x // x ∈ restrictedOverpartitions r n}) :
    (restrictedOverpartitionsEquiv r n x).1.1 = x.1.2.sum id := by
  dsimp [restrictedOverpartitionsEquiv]
  exact Nat.Partition.overpartitionsEquiv_apply_fst_val n _

@[simp]
theorem restrictedOverpartitionsEquiv_apply_snd_fst_parts (r n : ℕ)
    (x : {x // x ∈ restrictedOverpartitions r n}) :
    (restrictedOverpartitionsEquiv r n x).2.1.1.parts = x.1.2.val := by
  dsimp [restrictedOverpartitionsEquiv]
  exact Nat.Partition.overpartitionsEquiv_apply_snd_fst_parts n _

@[simp]
theorem restrictedOverpartitionsEquiv_apply_snd_snd_parts (r n : ℕ)
    (x : {x // x ∈ restrictedOverpartitions r n}) :
    (restrictedOverpartitionsEquiv r n x).2.2.1.parts = x.1.1.parts - x.1.2.val := by
  dsimp [restrictedOverpartitionsEquiv]
  exact Nat.Partition.overpartitionsEquiv_apply_snd_snd_parts n _

@[simp]
theorem restrictedOverpartitionsEquiv_symm_apply_fst_parts (r n : ℕ)
    (y : Σ k : Fin (n + 1),
      {p // p ∈ Nat.Partition.distincts k.1} ×
        {q // q ∈ Nat.Partition.restricted (n - k.1) (fun a ↦ r < a ∧ a % 2 = (r + 1) % 2)}) :
    ((restrictedOverpartitionsEquiv r n).symm y).1.1.parts = y.2.1.1.parts + y.2.2.1.parts := by
  dsimp [restrictedOverpartitionsEquiv]
  exact Nat.Partition.overpartitionsEquiv_symm_apply_fst_parts n ⟨y.1, y.2.1, y.2.2.1⟩

@[simp]
theorem restrictedOverpartitionsEquiv_symm_apply_snd (r n : ℕ)
    (y : Σ k : Fin (n + 1),
      {p // p ∈ Nat.Partition.distincts k.1} ×
        {q // q ∈ Nat.Partition.restricted (n - k.1) (fun a ↦ r < a ∧ a % 2 = (r + 1) % 2)}) :
    ((restrictedOverpartitionsEquiv r n).symm y).1.2 = y.2.1.1.parts.toFinset := by
  dsimp [restrictedOverpartitionsEquiv]
  exact Nat.Partition.overpartitionsEquiv_symm_apply_snd n ⟨y.1, y.2.1, y.2.2.1⟩

/-! ### Concrete Examples from Section 1 and Section 2 -/

/-- Helper constructor building a `Nat.Partition n` from a concrete list of positive integers. -/
@[expose] def partitionOfList (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) : Nat.Partition l.sum where
  parts := l
  parts_pos ha := hl _ (Multiset.mem_coe.mp ha)
  parts_sum := Multiset.sum_coe l

@[simp]
theorem partitionOfList_parts (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) :
    (partitionOfList l hl).parts = (l : Multiset ℕ) := rfl

/-- Section 1 Example (a): the partition `(4)` has `mex = 1` and mex sequence `(1, 2, 3)` (length
`3`). -/
theorem example_mex_four :
    let p : Nat.Partition 4 := partitionOfList [4] (by decide)
    p.mex = 1 ∧ mexSeqLen p = 3 := by
  dsimp only
  set p : Nat.Partition 4 := partitionOfList [4] (by decide)
  have hm : p.mex = 1 := mex_eq_iff_mem.mpr ⟨by decide, by decide, fun t _ _ ↦ by omega⟩
  refine ⟨hm, mexSeqLen_eq_coe_iff.mpr ⟨fun j hj ↦ ?_, ?_⟩⟩
  · rw [hm]; interval_cases j <;> decide
  · rw [hm]; decide

/-- Section 1 Example (b): the partition `(9, 4, 4, 3, 1)` has `mex = 2` and mex sequence `(2)`
(length `1`). -/
theorem example_mex_nine_four :
    let p : Nat.Partition 21 := partitionOfList [9, 4, 4, 3, 1] (by decide)
    p.mex = 2 ∧ mexSeqLen p = 1 := by
  dsimp only
  set p : Nat.Partition 21 := partitionOfList [9, 4, 4, 3, 1] (by decide)
  have hm : p.mex = 2 := mex_eq_iff_mem.mpr ⟨by decide, by decide, fun t ht1 ht2 ↦ by
    have : t = 1 := by omega
    subst this; decide⟩
  refine ⟨hm, mexSeqLen_eq_coe_iff.mpr ⟨fun j hj ↦ ?_, ?_⟩⟩
  · rw [hm]
    obtain rfl : j = 0 := by omega
    decide
  · rw [hm]; decide

/-- Section 1 Example (c): the partition `(4, 3, 3, 3, 2, 1, 1)` has `mex = 5` and an infinite mex
sequence (`mexSeqLen = ⊤`). -/
theorem example_mex_four_three_two_one :
    let p : Nat.Partition 17 := partitionOfList [4, 3, 3, 3, 2, 1, 1] (by decide)
    p.mex = 5 ∧ mexSeqLen p = ⊤ := by
  dsimp only
  set p : Nat.Partition 17 := partitionOfList [4, 3, 3, 3, 2, 1, 1] (by decide)
  have hm : p.mex = 5 := mex_eq_iff_mem.mpr ⟨by decide, by decide, fun t ht1 ht2 ↦ by
    interval_cases t <;> decide⟩
  refine ⟨hm, mexSeqLen_eq_top_iff.mpr fun k hk ↦ ?_⟩
  rw [hm]
  have hk' : k ∈ ([4, 3, 3, 3, 2, 1, 1] : List ℕ) := Multiset.mem_coe.mp hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
  omega

/-- Section 2 part-wise combination example: `(4, 2) ⊕ (5, 1, 1) = (9, 3, 1)`. -/
theorem partwiseAdd_example :
    partwiseAdd (partitionOfList [4, 2] (by decide)) (partitionOfList [5, 1, 1] (by decide)) =
      partitionOfList [9, 3, 1] (by decide) := by
  ext1
  have h1 : (partitionOfList [4, 2] (by decide)).parts.sort (· ≥ ·) = [4, 2] := by
    refine List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 ↦ by omega)
      (Multiset.pairwise_sort _ _) (by decide)
      (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _))
  have h2 : (partitionOfList [5, 1, 1] (by decide)).parts.sort (· ≥ ·) = [5, 1, 1] := by
    refine List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 ↦ by omega)
      (Multiset.pairwise_sort _ _) (by decide)
      (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _))
  rw [partwiseAdd_def, h1, h2]
  rfl

end Papers.arxiv_2505_22588
