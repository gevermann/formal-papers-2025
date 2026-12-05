module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Fuchs, Alexandre Kirillov,
   "Representations of the group of two-diagonal triangular matrices", arXiv:2507.03769,
   https://arxiv.org/abs/2507.03769v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03769.Flocks

import Mathlib.Data.Fintype.Card

/-!
# Explicit Correspondence Between Flocks and Sparse Containers

Explicit bijection between `Flock n` and sparse subsets `{I : Finset (Fin n) // IsSparseSubset n I}`
(containers $C(I)$), rank-offset element formulas, tail-boundary and dotted-boundary reconstructions
from $I$, and small-$n$ / concrete flock benchmarks, proved under standard Lean axioms.

## Main declarations

- `evenTwoRank`, `oddGeTwoRank`, `evenFlockSparse`, `oddFlockSparse`: sparse subsets of `Fin n`
  assigned to even and odd flocks, together with `evenFlockSparse_elem_val` and
  `oddFlockSparse_elem_val`.
- `mem_evenFlock_tail_boundaries_iff`, `mem_oddFlock_tail_boundaries_iff`,
  `mem_evenFlock_dotted_boundaries_iff`, `mem_oddFlock_dotted_boundaries_iff`: reconstruction of
  tail boundaries and dotted boundaries from the sparse subset.
- `flockContainerEquiv`: explicit equivalence between `Flock n` and
  `{I : Finset (Fin n) // IsSparseSubset n I}`.
- `flock_small_n_counts`, `flock_paper_examples`: exact counts for `1 ≤ n ≤ 7` and concrete flock
  and container verifications for $n = 6, 11, 12$, proved under standard Lean axioms.

## Source correspondence

Source file: `twodiagonal5new.tex` (`arXiv:2507.03769v1`),
Sections 5.3.3–5.3.5 (lines 1249–1751).
-/

public section

namespace Papers.arxiv_2507_03769

/-! ### Explicit Correspondence Between Flocks and Sparse Subsets -/

private def tailEndMinusOne {n : ℕ} (hn : 1 ≤ n) (T : Composition n) (r : Fin T.length) : Fin n :=
  ⟨T.sizeUpTo (r.1 + 1) - 1,
    Nat.lt_of_le_of_lt (Nat.sub_le_sub_right (T.sizeUpTo_le _) 1) (Nat.sub_lt hn Nat.one_pos)⟩

private theorem tailEndMinusOne_val {n : ℕ} (hn : 1 ≤ n) (T : Composition n) (r : Fin T.length) :
    (tailEndMinusOne hn T r).1 = T.sizeUpTo r.1 + T.blocksFun r - 1 := by
  change T.sizeUpTo (r.1 + 1) - 1 = _; rw [T.sizeUpTo_succ' r]

private theorem tailEndMinusOne_strictMono {n : ℕ} (hn : 1 ≤ n) (T : Composition n) :
    StrictMono (tailEndMinusOne hn T) := by
  intro q r hqr
  change T.sizeUpTo (q.1 + 1) - 1 < T.sizeUpTo (r.1 + 1) - 1
  have h1 : 1 ≤ T.sizeUpTo (q.1 + 1) := by have := T.sizeUpTo_strict_mono q.2; omega
  have h2 := T.monotone_sizeUpTo (show q.1 + 1 ≤ r.1 by change q < r at hqr; omega)
  have h3 := T.sizeUpTo_strict_mono r.2
  omega

/-- Number of `2`-blocks strictly preceding block `r` in `T`. -/
def evenTwoRank {n : ℕ} (T : Composition n) (r : Fin T.length) : ℕ :=
  ((Finset.univ : Finset (Fin T.length)).filter (fun q ↦ q < r ∧ T.blocksFun q = 2)).card

/-- Number of blocks `≥ 2` strictly preceding block `r` in `T`. -/
def oddGeTwoRank {n : ℕ} (T : Composition n) (r : Fin T.length) : ℕ :=
  ((Finset.univ : Finset (Fin T.length)).filter (fun q ↦ q < r ∧ 2 ≤ T.blocksFun q)).card

/-- Sparse subset of `Fin n` assigned to an even flock `F : EvenFlock n`: each `2`-block `r` of
`F.tail` contributes `F.tail.sizeUpTo (r + 1) - 1`. -/
def evenFlockSparse {n : ℕ} (hn : 1 ≤ n) (F : EvenFlock n) : Finset (Fin n) :=
  ((Finset.univ : Finset (Fin F.tail.length)).filter
    (fun r ↦ F.tail.blocksFun r = 2)).image (tailEndMinusOne hn F.tail)

/-- Sparse subset of `Fin n` assigned to an odd flock `F : OddFlock n`: `0` (representing `1` in
`{1, ..., n}`) together with `F.tail.sizeUpTo (r + 1) - 1` for each block `r` of `F.tail` of size
`≥ 2` (the `3`-block and all `2`-blocks). -/
def oddFlockSparse {n : ℕ} (hn : 1 ≤ n) (F : OddFlock n) : Finset (Fin n) :=
  insert ⟨0, hn⟩
    (((Finset.univ : Finset (Fin F.tail.length)).filter
      (fun r ↦ 2 ≤ F.tail.blocksFun r)).image (tailEndMinusOne hn F.tail))

private theorem blocksFun_eq_one_of_eq_ones {n : ℕ} {T : Composition n}
    (h1 : T = Composition.ones n) (r : Fin T.length) : T.blocksFun r = 1 := by
  have hm := T.blocksFun_mem_blocks r
  rw [congrArg Composition.blocks h1] at hm
  exact List.eq_of_mem_replicate hm

/-- The trivial even flock `Composition.ones n` maps to `∅` (`C()`). -/
@[simp] theorem evenFlockSparse_ones {n : ℕ} (hn : 1 ≤ n) :
    evenFlockSparse hn ⟨Composition.ones n, isEvenFlockTail_ones n⟩ = ∅ := by
  let F₀ : EvenFlock n := ⟨Composition.ones n, isEvenFlockTail_ones n⟩
  change evenFlockSparse hn F₀ = ∅
  ext i; simp only [evenFlockSparse, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.notMem_empty, iff_false, not_exists, not_and]
  intro r hr _; have := blocksFun_eq_one_of_eq_ones F₀.tail_def r; omega

/-- The trivial odd flock `Composition.ones n` maps to `{⟨0, hn⟩}` (`C(1)`). -/
@[simp] theorem oddFlockSparse_ones {n : ℕ} (hn : 1 ≤ n) :
    oddFlockSparse hn ⟨Composition.ones n, isOddFlockHead_ones n⟩ = {⟨0, hn⟩} := by
  let F₀ : OddFlock n := ⟨Composition.ones n, isOddFlockHead_ones n⟩
  have hT : F₀.tail = Composition.ones n :=
    oddToTail_eq_self_of_isOddFlockTail (isOddFlockTail_ones n)
  change oddFlockSparse hn F₀ = {⟨0, hn⟩}
  ext i; simp only [oddFlockSparse, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_singleton, or_iff_left_iff_imp, forall_exists_index,
    and_imp]
  intro r hr _; have := blocksFun_eq_one_of_eq_ones hT r; omega

private theorem sizeUpTo_eq_add_card_two_of_ones_twos {n : ℕ} {T : Composition n}
    (hT : IsEvenFlockTail T) :
    ∀ m ≤ T.length, T.sizeUpTo m = m +
      ((Finset.univ : Finset (Fin T.length)).filter (fun q ↦ q.1 < m ∧ T.blocksFun q = 2)).card
  | 0, _ => by simp
  | m + 1, hm => by
    let r : Fin T.length := ⟨m, hm⟩
    have hsz : T.sizeUpTo (m + 1) = T.sizeUpTo m + T.blocksFun r := T.sizeUpTo_succ' r
    let S₀ := (Finset.univ : Finset (Fin T.length)).filter (fun q ↦ q.1 < m ∧ T.blocksFun q = 2)
    let S₁ := (Finset.univ : Finset (Fin T.length)).filter
      (fun q ↦ q.1 < m + 1 ∧ T.blocksFun q = 2)
    have ih : T.sizeUpTo m = m + S₀.card :=
      sizeUpTo_eq_add_card_two_of_ones_twos hT m (Nat.le_of_succ_le hm)
    rcases hT (T.blocksFun r) (T.blocksFun_mem_blocks r) with h1 | h2
    · have hS : S₁ = S₀ := by
        ext q; simp only [S₁, S₀, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨hlt, hq2⟩ ↦ ⟨?_, hq2⟩, fun ⟨hlt, hq2⟩ ↦ ⟨by omega, hq2⟩⟩
        by_contra hge; have hqm : q = r := Fin.ext (by dsimp [r]; omega)
        rw [hqm, h1] at hq2; omega
      change T.sizeUpTo (m + 1) = m + 1 + S₁.card
      rw [hsz, ih, h1, hS]; omega
    · have hS : S₁ = insert r S₀ := by
        ext q; simp only [S₁, S₀, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hlt, hq2⟩
          by_cases hqm : q.1 = m
          · exact Or.inl (Fin.ext hqm)
          · exact Or.inr ⟨by omega, hq2⟩
        · rintro (rfl | ⟨hlt, hq2⟩)
          · exact ⟨Nat.lt_succ_self m, h2⟩
          · exact ⟨by omega, hq2⟩
      have hr_not : r ∉ S₀ := by simp [S₀, r]
      change T.sizeUpTo (m + 1) = m + 1 + S₁.card
      rw [hsz, ih, h2, hS, Finset.card_insert_of_notMem hr_not]; omega

/-- Rank-offset formula for even flocks: for every `2`-block `r` of `F.tail`, its image in
`evenFlockSparse hn F` has 0-indexed value `r.1 + evenTwoRank F.tail r + 1` (corresponding to
1-indexed `s + m` where `s = r.1 + 1` and `m = evenTwoRank F.tail r + 1`). -/
theorem evenFlockSparse_elem_val {n : ℕ} (hn : 1 ≤ n) (F : EvenFlock n) (r : Fin F.tail.length)
    (hr : F.tail.blocksFun r = 2) :
    ⟨r.1 + evenTwoRank F.tail r + 1, by
      have h := sizeUpTo_eq_add_card_two_of_ones_twos F.isEvenFlockTail r.1 r.2.le
      have hle := F.tail.sizeUpTo_le (r.1 + 1)
      rw [F.tail.sizeUpTo_succ' r, hr] at hle
      change r.1 + evenTwoRank F.tail r + 1 < n
      have her : evenTwoRank F.tail r =
          ((Finset.univ : Finset (Fin F.tail.length)).filter
            (fun q ↦ q.1 < r.1 ∧ F.tail.blocksFun q = 2)).card := rfl
      omega⟩ ∈ evenFlockSparse hn F := by
  have hsz := sizeUpTo_eq_add_card_two_of_ones_twos F.isEvenFlockTail r.1 r.2.le
  have hval : (tailEndMinusOne hn F.tail r).1 = r.1 + evenTwoRank F.tail r + 1 := by
    rw [tailEndMinusOne_val, hr, hsz]; rfl
  refine Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩, Fin.ext hval⟩

/-- Tail-boundary characterization of `evenFlockSparse`: `b : Fin (n + 1)` is a boundary of
`F.tail` if and only if `b` does not lie in `evenFlockSparse hn F`. -/
theorem mem_evenFlock_tail_boundaries_iff {n : ℕ} (hn : 1 ≤ n) (F : EvenFlock n)
    (b : Fin (n + 1)) :
    b ∈ F.tail.boundaries ↔ ∀ hb : b.1 < n, (⟨b.1, hb⟩ : Fin n) ∉ evenFlockSparse hn F := by
  by_cases hbn : b.1 = n
  · have hb_last : b = Fin.last n := Fin.ext hbn
    rw [hb_last]
    exact ⟨fun _ hb ↦ absurd hb (Nat.lt_irrefl n),
      fun _ ↦ F.tail.toCompositionAsSet.getLast_mem⟩
  · have hb : b.1 < n := by have := b.2; omega
    let i : Fin n := ⟨b.1, hb⟩
    let r : Fin F.tail.length := F.tail.index i
    have hlo : F.tail.sizeUpTo r.1 ≤ b.1 := F.tail.sizeUpTo_index_le i
    have hhi : b.1 < F.tail.sizeUpTo (r.1 + 1) := F.tail.lt_sizeUpTo_index_succ i
    have hsucc : F.tail.sizeUpTo (r.1 + 1) = F.tail.sizeUpTo r.1 + F.tail.blocksFun r :=
      F.tail.sizeUpTo_succ' r
    simp only [hb, forall_true_left]
    by_cases hbd_eq : b.1 = F.tail.sizeUpTo r.1
    · have hmem_bd : b ∈ F.tail.boundaries := by
        rw [mem_boundaries_iff_sizeUpTo]; exact ⟨r.1, r.2.le, hbd_eq.symm⟩
      refine ⟨fun _ hsp ↦ ?_, fun _ ↦ hmem_bd⟩
      rcases Finset.mem_image.mp hsp with ⟨q, hq, hqi⟩
      have hq2 : F.tail.blocksFun q = 2 := (Finset.mem_filter.mp hq).2
      have hv : F.tail.sizeUpTo q.1 + 1 = F.tail.sizeUpTo r.1 := by
        have hv0 := congrArg Fin.val hqi; dsimp [i] at hv0
        rw [tailEndMinusOne_val, hq2] at hv0; omega
      rcases le_or_gt (q.1 + 1) r.1 with hle | hgt
      · have hm := F.tail.monotone_sizeUpTo hle
        rw [F.tail.sizeUpTo_succ' q, hq2] at hm; omega
      · have hm := F.tail.monotone_sizeUpTo (show r.1 ≤ q.1 by omega); omega
    · have hr2 : F.tail.blocksFun r = 2 := by
        rcases F.isEvenFlockTail _ (F.tail.blocksFun_mem_blocks r) with h1 | h2
        · omega
        · exact h2
      have hin_sp : (⟨b.1, hb⟩ : Fin n) ∈ evenFlockSparse hn F := by
        refine Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr2⟩, ?_⟩
        ext; dsimp; rw [tailEndMinusOne_val, hr2]; omega
      have hnot_bd : b ∉ F.tail.boundaries := by
        rw [mem_boundaries_iff_sizeUpTo]; rintro ⟨k, hk, hsz⟩
        rcases le_or_gt k r.1 with hle | hgt
        · have := F.tail.monotone_sizeUpTo hle; omega
        · have hm := F.tail.monotone_sizeUpTo (show r.1 + 1 ≤ k by omega)
          rw [hsucc, hr2] at hm; omega
      exact ⟨fun h ↦ absurd h hnot_bd, fun h ↦ absurd hin_sp h⟩

/-- `0` never belongs to `evenFlockSparse hn F`. -/
@[simp] theorem zero_notMem_evenFlockSparse {n : ℕ} (hn : 1 ≤ n) (F : EvenFlock n) :
    (⟨0, hn⟩ : Fin n) ∉ evenFlockSparse hn F :=
  (mem_evenFlock_tail_boundaries_iff hn F 0).mp F.tail.toCompositionAsSet.zero_mem hn

/-- `evenFlockSparse hn F` is a sparse subset of `Fin n`. -/
theorem isSparseSubset_evenFlockSparse {n : ℕ} (hn : 1 ≤ n) (F : EvenFlock n) :
    IsSparseSubset n (evenFlockSparse hn F) := by
  rw [isSparseSubset_iff_forall_succ_notMem]
  intro i hi hlt
  rcases Finset.mem_image.mp hi with ⟨r, hr, rfl⟩
  have hr2 : F.tail.blocksFun r = 2 := (Finset.mem_filter.mp hr).2
  have hbd : (⟨(tailEndMinusOne hn F.tail r).1 + 1, Nat.lt_succ_of_lt hlt⟩ : Fin (n + 1)) ∈
      F.tail.boundaries := by
    rw [mem_boundaries_iff_sizeUpTo]
    refine ⟨r.1 + 1, r.2, ?_⟩
    dsimp only; rw [tailEndMinusOne_val, hr2, F.tail.sizeUpTo_succ' r, hr2]; omega
  exact (mem_evenFlock_tail_boundaries_iff hn F _).mp hbd hlt

/-- `(evenFlockSparse hn F).card = orbitHalfDim F.tail`. -/
@[simp] theorem card_evenFlockSparse {n : ℕ} (hn : 1 ≤ n) (F : EvenFlock n) :
    (evenFlockSparse hn F).card = orbitHalfDim F.tail := by
  rw [evenFlockSparse,
    Finset.card_image_of_injective _ (tailEndMinusOne_strictMono hn F.tail).injective,
    ← evenPartCount_eq_orbitHalfDim_of_isEvenFlockTail F.isEvenFlockTail, evenPartCount_def]
  have hbij : ((Finset.univ : Finset (Fin F.tail.length)).filter
      (fun r ↦ F.tail.blocksFun r = 2)).card =
      F.tail.blocks.countP (fun x ↦ decide (x = 2)) := by
    conv_rhs => rw [← F.tail.ofFn_blocksFun, List.countP_ofFn]
    simp
  rw [hbij]
  refine List.countP_congr fun x hx ↦ ?_
  rcases F.isEvenFlockTail x hx with rfl | rfl <;> decide

/-- `evenFlockSparse hn` is injective. -/
theorem evenFlockSparse_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (evenFlockSparse hn) := by
  intro F₁ F₂ h
  have hbd : F₁.tail.boundaries = F₂.tail.boundaries := by
    ext b; rw [mem_evenFlock_tail_boundaries_iff hn F₁, mem_evenFlock_tail_boundaries_iff hn F₂, h]
  have hT : F₁.tail = F₂.tail :=
    (compositionEquiv n).injective (CompositionAsSet.ext hbd)
  exact EvenFlock.ext hT

/-- Dotted-boundary characterization for even flocks: `b ∈ F.tail.boundaries \ F.head.boundaries`
if and only if `b + 1` belongs to `evenFlockSparse hn F` and is strictly greater than its minimum
element. -/
theorem mem_evenFlock_dotted_boundaries_iff {n : ℕ} (hn : 1 ≤ n) (F : EvenFlock n)
    (b : Fin (n + 1)) :
    b ∈ F.tail.boundaries \ F.head.boundaries ↔
      ∃ i ∈ evenFlockSparse hn F, (∃ j ∈ evenFlockSparse hn F, j < i) ∧ b.1 + 1 = i.1 := by
  rw [Finset.mem_sdiff]
  constructor
  · rintro ⟨hbT, hbH⟩
    have hbn : b ≠ Fin.last n := fun heq ↦ hbH (heq ▸ F.head.toCompositionAsSet.getLast_mem)
    obtain ⟨k, hk, hsz⟩ := (mem_boundaries_iff_sizeUpTo F.tail b).mp hbT
    have hk_lt : k < F.tail.length := by
      by_contra hge; have hkeq : k = F.tail.length := by omega
      subst hkeq; rw [F.tail.sizeUpTo_length] at hsz
      exact hbn (Fin.ext hsz.symm)
    let r : Fin F.tail.length := ⟨k, hk_lt⟩
    have hbr : b = F.tail.boundary r.castSucc := Fin.ext hsz.symm
    rw [hbr, EvenFlock.head_def, evenToHead_boundary_castSucc_mem_iff F.isEvenFlockTail] at hbH
    push Not at hbH
    obtain ⟨hr_ne1, q, hqr, hq_ne1⟩ := hbH
    have hr2 : F.tail.blocksFun r = 2 :=
      (F.isEvenFlockTail _ (F.tail.blocksFun_mem_blocks r)).resolve_left hr_ne1
    have hq2 : F.tail.blocksFun q = 2 :=
      (F.isEvenFlockTail _ (F.tail.blocksFun_mem_blocks q)).resolve_left hq_ne1
    refine ⟨tailEndMinusOne hn F.tail r,
      Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr2⟩, rfl⟩,
      ⟨tailEndMinusOne hn F.tail q,
        Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq2⟩, rfl⟩,
        tailEndMinusOne_strictMono hn F.tail hqr⟩, ?_⟩
    rw [tailEndMinusOne_val, hr2]; dsimp [r]; omega
  · rintro ⟨i, hi, ⟨j, hj, hji⟩, hbi⟩
    rcases Finset.mem_image.mp hi with ⟨r, hr, rfl⟩
    rcases Finset.mem_image.mp hj with ⟨q, hq, rfl⟩
    have hr2 : F.tail.blocksFun r = 2 := (Finset.mem_filter.mp hr).2
    have hq2 : F.tail.blocksFun q = 2 := (Finset.mem_filter.mp hq).2
    have hqr : q < r := by
      by_contra hge
      have hle := (tailEndMinusOne_strictMono hn F.tail).monotone (le_of_not_gt hge)
      exact not_lt_of_ge hle hji
    have hbr : b = F.tail.boundary r.castSucc := by
      ext; change b.1 = F.tail.sizeUpTo r.1
      rw [tailEndMinusOne_val, hr2] at hbi; omega
    rw [hbr, EvenFlock.head_def, evenToHead_boundary_castSucc_mem_iff F.isEvenFlockTail]
    refine ⟨Finset.mem_map.mpr ⟨r.castSucc, Finset.mem_univ _, rfl⟩, ?_⟩
    push Not; exact ⟨by omega, q, hqr, by omega⟩

/-- `0` always belongs to `oddFlockSparse hn F`. -/
@[simp] theorem zero_mem_oddFlockSparse {n : ℕ} (hn : 1 ≤ n) (F : OddFlock n) :
    (⟨0, hn⟩ : Fin n) ∈ oddFlockSparse hn F :=
  Finset.mem_insert_self _ _

private theorem oddFlock_blocks_mem_one_two_three {n : ℕ} (F : OddFlock n) :
    ∀ x ∈ F.tail.blocks, x = 1 ∨ x = 2 ∨ x = 3 := by
  rcases (isOddFlockTail_iff F.tail).mp F.isOddFlockTail with h1 | ⟨_, a, rest, hblk, hrest⟩
  · intro x hx; rw [h1] at hx; exact Or.inl (List.eq_of_mem_replicate hx)
  · intro x hx; rw [hblk, List.mem_append, List.mem_cons] at hx
    rcases hx with ha | rfl | hr
    · exact Or.inl (List.eq_of_mem_replicate ha)
    · exact Or.inr (Or.inr rfl)
    · exact (hrest x hr).elim Or.inl (Or.inr ∘ Or.inl)

private theorem oddFlockSparse_erase_zero {n : ℕ} (hn : 1 ≤ n) (F : OddFlock n) :
    (oddFlockSparse hn F).erase ⟨0, hn⟩ =
      ((Finset.univ : Finset (Fin F.tail.length)).filter
        (fun r ↦ 2 ≤ F.tail.blocksFun r)).image (tailEndMinusOne hn F.tail) := by
  rw [oddFlockSparse, Finset.erase_insert]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
  intro r hr heq
  have hv := congrArg Fin.val heq
  rw [tailEndMinusOne_val] at hv; dsimp at hv; omega

private theorem getElem_replicate_append_cons :
    ∀ (a k : ℕ) (rest : List ℕ), a < k → (hlt : k < (List.replicate a 1 ++ 3 :: rest).length) →
      (List.replicate a 1 ++ 3 :: rest)[k] ∈ rest
  | 0, 0, _, hk, _ => by omega
  | 0, _ + 1, _, _, _ => List.getElem_mem _
  | _ + 1, 0, _, hk, _ => by omega
  | a + 1, k + 1, rest, hk, hlt =>
    getElem_replicate_append_cons a k rest (by omega) (by simpa [List.replicate_succ] using hlt)

private theorem oddFlockTail_blocksFun_cases {n : ℕ} {T : Composition n} {a : ℕ} {rest : List ℕ}
    (hblk : T.blocks = List.replicate a 1 ++ 3 :: rest) (hrest : ∀ x ∈ rest, x = 1 ∨ x = 2) :
    ∃ ha : a < T.length,
      (∀ q : Fin T.length, q.1 < a → T.blocksFun q = 1) ∧
      T.blocksFun ⟨a, ha⟩ = 3 ∧
      (∀ q : Fin T.length, a < q.1 → T.blocksFun q = 1 ∨ T.blocksFun q = 2) := by
  have ha : a < T.length := by change a < T.blocks.length; rw [hblk]; simp
  refine ⟨ha, fun q hq ↦ ?_, ?_, fun q hq ↦ ?_⟩
  · change T.blocks[q.1] = 1
    have hg : T.blocks[q.1] = (List.replicate a 1 ++ 3 :: rest)[q.1]'(hblk ▸ q.2) := by simp [hblk]
    rw [hg, List.getElem_append_left (by simp [hq]), List.getElem_replicate]
  · change T.blocks[a] = 3
    have hg : T.blocks[a] = (List.replicate a 1 ++ 3 :: rest)[a]'(hblk ▸ ha) := by simp [hblk]
    rw [hg, List.getElem_append_right (by simp)]; simp
  · have hg : T.blocks[q.1] = (List.replicate a 1 ++ 3 :: rest)[q.1]'(hblk ▸ q.2) := by simp [hblk]
    change T.blocks[q.1] = 1 ∨ T.blocks[q.1] = 2; rw [hg]
    exact hrest _ (getElem_replicate_append_cons a q.1 rest hq (hblk ▸ q.2))

private theorem sizeUpTo_oddFlock_of_ge_two {n : ℕ} (F : OddFlock n) (r : Fin F.tail.length)
    (hr : 2 ≤ F.tail.blocksFun r) :
    F.tail.sizeUpTo (r.1 + 1) - 1 = r.1 + oddGeTwoRank F.tail r + 2 := by
  rcases (isOddFlockTail_iff F.tail).mp F.isOddFlockTail with h1 | ⟨_, a, rest, hblk, hrest⟩
  · have := blocksFun_eq_one_of_eq_ones h1 r; omega
  · obtain ⟨hlen_gt, hget_lt, hget_a, hget_gt⟩ := oddFlockTail_blocksFun_cases hblk hrest
    have hra : a ≤ r.1 := by by_contra hlt; have := hget_lt r (by omega); omega
    have hsa : F.tail.sizeUpTo a = a := by
      simp only [Composition.sizeUpTo, hblk]; rw [List.take_left' (by simp)]; simp
    have hSa : ((Finset.univ : Finset (Fin F.tail.length)).filter
        (fun q ↦ q.1 < a ∧ 2 ≤ F.tail.blocksFun q)) = ∅ := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]; intro hq; rw [hget_lt q hq]; omega
    by_cases hreq : r.1 = a
    · have hr_fin : r = ⟨a, hlen_gt⟩ := Fin.ext hreq
      subst hr_fin
      have ho0 : oddGeTwoRank F.tail ⟨a, hlen_gt⟩ = 0 := by
        change ((Finset.univ : Finset (Fin F.tail.length)).filter
          (fun q ↦ q.1 < a ∧ 2 ≤ F.tail.blocksFun q)).card = 0
        rw [hSa, Finset.card_empty]
      rw [F.tail.sizeUpTo_succ' ⟨a, hlen_gt⟩, hsa, hget_a, ho0]; omega
    · have hgt_a : a < r.1 := by omega
      have hinv : ∀ d : ℕ, a + 1 + d ≤ F.tail.length →
          F.tail.sizeUpTo (a + 1 + d) = a + 1 + d +
            ((Finset.univ : Finset (Fin F.tail.length)).filter
              (fun q ↦ q.1 < a + 1 + d ∧ 2 ≤ F.tail.blocksFun q)).card + 1 := by
        intro d; induction d with
        | zero =>
          intro _
          have hS1 : ((Finset.univ : Finset (Fin F.tail.length)).filter
              (fun q ↦ q.1 < a + 1 ∧ 2 ≤ F.tail.blocksFun q)) = {⟨a, hlen_gt⟩} := by
            ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨hlt, hge⟩
              by_cases hqa : q.1 = a; · exact Fin.ext hqa
              have := hget_lt q (by omega); omega
            · rintro rfl; exact ⟨Nat.lt_succ_self a, by rw [hget_a]; omega⟩
          simp only [Nat.add_zero]
          rw [F.tail.sizeUpTo_succ' ⟨a, hlen_gt⟩, hsa, hget_a, hS1, Finset.card_singleton]
        | succ d ih =>
          intro hd_le
          have hm : a + 1 + d < F.tail.length := by omega
          let qd : Fin F.tail.length := ⟨a + 1 + d, hm⟩
          let S₀ := (Finset.univ : Finset (Fin F.tail.length)).filter
            (fun q ↦ q.1 < a + 1 + d ∧ 2 ≤ F.tail.blocksFun q)
          let S₁ := (Finset.univ : Finset (Fin F.tail.length)).filter
            (fun q ↦ q.1 < a + 1 + (d + 1) ∧ 2 ≤ F.tail.blocksFun q)
          have ih' : F.tail.sizeUpTo (a + 1 + d) = a + 1 + d + S₀.card + 1 := ih (Nat.le_of_lt hm)
          have hsz_succ : F.tail.sizeUpTo (a + 1 + (d + 1)) =
              F.tail.sizeUpTo (a + 1 + d) + F.tail.blocksFun qd := F.tail.sizeUpTo_succ' qd
          rcases hget_gt qd (by dsimp [qd]; omega) with h1' | h2'
          · have hS : S₁ = S₀ := by
              ext q; simp only [S₁, S₀, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨fun ⟨hlt, hge⟩ ↦ ⟨?_, hge⟩, fun ⟨hlt, hge⟩ ↦ ⟨by omega, hge⟩⟩
              by_contra hge'; have hqq : q = qd := Fin.ext (by dsimp [qd]; omega)
              rw [hqq, h1'] at hge; omega
            change F.tail.sizeUpTo (a + 1 + (d + 1)) = a + 1 + (d + 1) + S₁.card + 1
            rw [hsz_succ, ih', h1', hS]; omega
          · have hS : S₁ = insert qd S₀ := by
              ext q; simp only [S₁, S₀, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
                true_and]
              constructor
              · rintro ⟨hlt, hge⟩
                by_cases hqq : q.1 = a + 1 + d
                · exact Or.inl (Fin.ext hqq)
                · exact Or.inr ⟨by omega, hge⟩
              · rintro (rfl | ⟨hlt, hge⟩)
                · exact ⟨by dsimp [qd]; omega, by rw [h2']⟩
                · exact ⟨by omega, hge⟩
            have hnot : qd ∉ S₀ := by simp [S₀, qd]
            change F.tail.sizeUpTo (a + 1 + (d + 1)) = a + 1 + (d + 1) + S₁.card + 1
            rw [hsz_succ, ih', h2', hS, Finset.card_insert_of_notMem hnot]; omega
      have hr2 : F.tail.blocksFun r = 2 := by
        rcases hget_gt r hgt_a with h1' | h2' <;> omega
      have hsz_r := hinv (r.1 - (a + 1)) (by have := r.2; omega)
      rw [show a + 1 + (r.1 - (a + 1)) = r.1 by omega] at hsz_r
      rw [F.tail.sizeUpTo_succ' r, hr2, hsz_r]; rfl

/-- Rank-offset formula for odd flocks: for every block `r` of `F.tail` with `2 ≤ F.tail.blocksFun
r`, its image in `oddFlockSparse hn F` has 0-indexed value `r.1 + oddGeTwoRank F.tail r + 2`
(corresponding to 1-indexed `s + (m + 1)` where `s = r.1 + 1` and `m = oddGeTwoRank F.tail r + 1`).
-/
theorem oddFlockSparse_elem_val {n : ℕ} (hn : 1 ≤ n) (F : OddFlock n) (r : Fin F.tail.length)
    (hr : 2 ≤ F.tail.blocksFun r) :
    ⟨r.1 + oddGeTwoRank F.tail r + 2, by
      have h := sizeUpTo_oddFlock_of_ge_two F r hr
      have hle := F.tail.sizeUpTo_le (r.1 + 1)
      have hpos : 1 ≤ F.tail.sizeUpTo (r.1 + 1) := by
        have := F.tail.sizeUpTo_strict_mono r.2; omega
      omega⟩ ∈ oddFlockSparse hn F := by
  have hval : (tailEndMinusOne hn F.tail r).1 = r.1 + oddGeTwoRank F.tail r + 2 :=
    sizeUpTo_oddFlock_of_ge_two F r hr
  refine Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩, Fin.ext hval⟩)

/-- Tail-boundary characterization of `oddFlockSparse`: let `J = (oddFlockSparse hn F).erase 0`; `b
: Fin (n + 1)` is a boundary of `F.tail` iff `b ∉ J` and `b + 1` is not the minimum element of `J`.
-/
theorem mem_oddFlock_tail_boundaries_iff {n : ℕ} (hn : 1 ≤ n) (F : OddFlock n)
    (b : Fin (n + 1)) :
    b ∈ F.tail.boundaries ↔
      (∀ hb : b.1 < n, (⟨b.1, hb⟩ : Fin n) ∉ (oddFlockSparse hn F).erase ⟨0, hn⟩) ∧
        ¬ (∃ i ∈ (oddFlockSparse hn F).erase ⟨0, hn⟩,
          (∀ j ∈ (oddFlockSparse hn F).erase ⟨0, hn⟩, i ≤ j) ∧ b.1 + 1 = i.1) := by
  rw [oddFlockSparse_erase_zero]
  let J := ((Finset.univ : Finset (Fin F.tail.length)).filter
    (fun r ↦ 2 ≤ F.tail.blocksFun r)).image (tailEndMinusOne hn F.tail)
  change b ∈ F.tail.boundaries ↔
    (∀ hb : b.1 < n, (⟨b.1, hb⟩ : Fin n) ∉ J) ∧ ¬ (∃ i ∈ J, (∀ j ∈ J, i ≤ j) ∧ b.1 + 1 = i.1)
  have hmin_iff : ∀ r : Fin F.tail.length, 2 ≤ F.tail.blocksFun r →
      ((∀ j ∈ J, tailEndMinusOne hn F.tail r ≤ j) ↔ F.tail.blocksFun r = 3) := by
    intro r hr
    rcases (isOddFlockTail_iff F.tail).mp F.isOddFlockTail with h1 | ⟨_, a, rest, hblk, hrest⟩
    · have := blocksFun_eq_one_of_eq_ones h1 r; omega
    · obtain ⟨ha_lt, hlt_a, hTa, hgt_a⟩ := oddFlockTail_blocksFun_cases hblk hrest
      constructor
      · intro hmin
        have ha_mem : tailEndMinusOne hn F.tail ⟨a, ha_lt⟩ ∈ J := Finset.mem_image.mpr
          ⟨⟨a, ha_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩
        have hle := hmin _ ha_mem
        have hra : r.1 ≤ a := by
          by_contra hgt
          have hlt := tailEndMinusOne_strictMono hn F.tail
            (show (⟨a, ha_lt⟩ : Fin F.tail.length) < r by change a < r.1; omega)
          exact not_lt_of_ge hle hlt
        have hreq : r = ⟨a, ha_lt⟩ := Fin.ext (by
          by_contra hne; change r.1 ≠ a at hne; have := hlt_a r (by omega); omega)
        rw [hreq, hTa]
      · intro hr3 j hj
        have hreq : r = ⟨a, ha_lt⟩ := Fin.ext (by
          rcases Nat.lt_trichotomy r.1 a with hlt | heq | hgt
          · have := hlt_a r hlt; omega
          · exact heq
          · rcases hgt_a r hgt with h | h <;> omega)
        rcases Finset.mem_image.mp hj with ⟨q, hq, rfl⟩
        have hq_ge : 2 ≤ F.tail.blocksFun q := (Finset.mem_filter.mp hq).2
        have hqa : (⟨a, ha_lt⟩ : Fin F.tail.length) ≤ q := by
          change a ≤ q.1; by_contra hlt; have := hlt_a q (by omega); omega
        rw [hreq]; exact (tailEndMinusOne_strictMono hn F.tail).monotone hqa
  by_cases hbn : b.1 = n
  · have hb_last : b = Fin.last n := Fin.ext hbn
    rw [hb_last]
    refine ⟨fun _ ↦ ⟨fun hb ↦ absurd hb (Nat.lt_irrefl n), ?_⟩,
      fun _ ↦ F.tail.toCompositionAsSet.getLast_mem⟩
    rintro ⟨i, _, _, hi⟩; have := i.2; change n + 1 = i.1 at hi; omega
  · have hb : b.1 < n := by have := b.2; omega
    let i₀ : Fin n := ⟨b.1, hb⟩
    let r : Fin F.tail.length := F.tail.index i₀
    have hlo : F.tail.sizeUpTo r.1 ≤ b.1 := F.tail.sizeUpTo_index_le i₀
    have hhi : b.1 < F.tail.sizeUpTo (r.1 + 1) := F.tail.lt_sizeUpTo_index_succ i₀
    have hsucc : F.tail.sizeUpTo (r.1 + 1) = F.tail.sizeUpTo r.1 + F.tail.blocksFun r :=
      F.tail.sizeUpTo_succ' r
    simp only [hb, forall_true_left]
    by_cases hbd_eq : b.1 = F.tail.sizeUpTo r.1
    · have hmem_bd : b ∈ F.tail.boundaries := by
        rw [mem_boundaries_iff_sizeUpTo]; exact ⟨r.1, r.2.le, hbd_eq.symm⟩
      refine ⟨fun _ ↦ ⟨fun hJ ↦ ?_, ?_⟩, fun _ ↦ hmem_bd⟩
      · rcases Finset.mem_image.mp hJ with ⟨q, hq, hqi⟩
        have hq_ge : 2 ≤ F.tail.blocksFun q := (Finset.mem_filter.mp hq).2
        have hv := congrArg Fin.val hqi; rw [tailEndMinusOne_val] at hv; dsimp at hv
        rcases le_or_gt (q.1 + 1) r.1 with hle | hgt
        · have hm := F.tail.monotone_sizeUpTo hle
          rw [F.tail.sizeUpTo_succ' q] at hm; omega
        · have hm := F.tail.monotone_sizeUpTo (show r.1 ≤ q.1 by omega)
          rcases oddFlock_blocks_mem_one_two_three F _ (F.tail.blocksFun_mem_blocks q)
            with h | h | h <;> omega
      · rintro ⟨i, hiJ, hmin, hbi⟩
        rcases Finset.mem_image.mp hiJ with ⟨q, hq, rfl⟩
        have hq_ge : 2 ≤ F.tail.blocksFun q := (Finset.mem_filter.mp hq).2
        have hq3 : F.tail.blocksFun q = 3 := (hmin_iff q hq_ge).mp hmin
        rw [tailEndMinusOne_val, hq3] at hbi
        rcases le_or_gt (q.1 + 1) r.1 with hle | hgt
        · have hm := F.tail.monotone_sizeUpTo hle
          rw [F.tail.sizeUpTo_succ' q, hq3] at hm; omega
        · have hm := F.tail.monotone_sizeUpTo (show r.1 ≤ q.1 by omega); omega
    · have hnot_bd : b ∉ F.tail.boundaries := by
        rw [mem_boundaries_iff_sizeUpTo]; rintro ⟨k, hk, hsz⟩
        rcases le_or_gt k r.1 with hle | hgt
        · have := F.tail.monotone_sizeUpTo hle; omega
        · have := F.tail.monotone_sizeUpTo (show r.1 + 1 ≤ k by omega); omega
      refine ⟨fun h ↦ absurd h hnot_bd, fun ⟨hnoJ, hnoMin⟩ ↦ False.elim ?_⟩
      rcases oddFlock_blocks_mem_one_two_three F _ (F.tail.blocksFun_mem_blocks r) with h1 | h2 | h3
      · omega
      · apply hnoJ
        refine Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, by omega⟩, ?_⟩
        ext; dsimp; rw [tailEndMinusOne_val, h2]; omega
      · by_cases hb_end : b.1 = F.tail.sizeUpTo r.1 + 2
        · apply hnoJ
          refine Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, by omega⟩, ?_⟩
          ext; dsimp; rw [tailEndMinusOne_val, h3]; omega
        · apply hnoMin
          refine ⟨tailEndMinusOne hn F.tail r,
            Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, by omega⟩, rfl⟩,
            (hmin_iff r (by omega)).mpr h3, ?_⟩
          rw [tailEndMinusOne_val, h3]; omega

/-- `oddFlockSparse hn F` is a sparse subset of `Fin n`. -/
theorem isSparseSubset_oddFlockSparse {n : ℕ} (hn : 1 ≤ n) (F : OddFlock n) :
    IsSparseSubset n (oddFlockSparse hn F) := by
  rw [isSparseSubset_iff_forall_succ_notMem]
  intro i hi hlt
  have hne0 : (⟨i.1 + 1, hlt⟩ : Fin n) ≠ ⟨0, hn⟩ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp at hv; omega
  have hmem_er : (⟨i.1 + 1, hlt⟩ : Fin n) ∈ oddFlockSparse hn F ↔
      (⟨i.1 + 1, hlt⟩ : Fin n) ∈ (oddFlockSparse hn F).erase ⟨0, hn⟩ := by
    simp [Finset.mem_erase, hne0]
  rw [hmem_er]
  rcases Finset.mem_insert.mp hi with rfl | hi_img
  · rw [oddFlockSparse_erase_zero]
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
    intro r hr heq
    have hv := congrArg Fin.val heq
    change F.tail.sizeUpTo (r.1 + 1) - 1 = 0 + 1 at hv
    rw [sizeUpTo_oddFlock_of_ge_two F r hr] at hv; omega
  · rcases Finset.mem_image.mp hi_img with ⟨r, hr, rfl⟩
    have hr_ge : 2 ≤ F.tail.blocksFun r := (Finset.mem_filter.mp hr).2
    have hbd : (⟨(tailEndMinusOne hn F.tail r).1 + 1, Nat.lt_succ_of_lt hlt⟩ : Fin (n + 1)) ∈
        F.tail.boundaries := by
      rw [mem_boundaries_iff_sizeUpTo]
      refine ⟨r.1 + 1, r.2, ?_⟩
      dsimp only; rw [tailEndMinusOne_val, F.tail.sizeUpTo_succ' r]; omega
    exact ((mem_oddFlock_tail_boundaries_iff hn F _).mp hbd).1 hlt

/-- `(oddFlockSparse hn F).card = orbitHalfDim F.head + 1`. -/
@[simp] theorem card_oddFlockSparse {n : ℕ} (hn : 1 ≤ n) (F : OddFlock n) :
    (oddFlockSparse hn F).card = orbitHalfDim F.head + 1 := by
  have h0_not : (⟨0, hn⟩ : Fin n) ∉
      ((Finset.univ : Finset (Fin F.tail.length)).filter
        (fun r ↦ 2 ≤ F.tail.blocksFun r)).image (tailEndMinusOne hn F.tail) := by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
    intro r hr heq; have hv := congrArg Fin.val heq
    change F.tail.sizeUpTo (r.1 + 1) - 1 = 0 at hv
    rw [sizeUpTo_oddFlock_of_ge_two F r hr] at hv; omega
  rw [oddFlockSparse, Finset.card_insert_of_notMem h0_not,
    Finset.card_image_of_injective _ (tailEndMinusOne_strictMono hn F.tail).injective]
  have hcnt : ((Finset.univ : Finset (Fin F.tail.length)).filter
      (fun r ↦ 2 ≤ F.tail.blocksFun r)).card =
      F.tail.blocks.countP (fun x ↦ decide (2 ≤ x)) := by
    conv_rhs => rw [← F.tail.ofFn_blocksFun, List.countP_ofFn]
    simp
  rw [hcnt]
  by_cases hk0 : orbitHalfDim F.head = 0
  · rw [(F.eq_ones_of_orbitHalfDim_eq_zero hk0).2.1, hk0]
    have hc0 : (Composition.ones n).blocks.countP (fun x ↦ decide (2 ≤ x)) = 0 :=
      List.countP_eq_zero.mpr fun x hx ↦ by rw [List.eq_of_mem_replicate hx]; decide
    rw [hc0]
  · have hk1 : 1 ≤ orbitHalfDim F.head := by omega
    have hdiff := F.tail_length_sub_head_length hk1
    have hlen_H := F.head_length
    have h1_cnt : F.tail.blocks.countP (fun x ↦ decide (x = 1)) + 1 = oddPartCount F.head := by
      rcases (isOddFlockTail_iff F.tail).mp F.isOddFlockTail with h1 | ⟨_, a, rest, hblk, hrest⟩
      · have h0 := congrArg orbitHalfDim h1
        rw [orbitHalfDim_ones, F.orbitHalfDim_tail] at h0; omega
      · have hod_T := F.oddPartCount_tail
        rw [oddPartCount_def, hblk] at hod_T; rw [hblk]
        have ha1 : (List.replicate a 1).countP (fun x ↦ decide (x = 1)) = a := by
          rw [List.countP_eq_length.mpr fun x hx ↦ by simp [List.eq_of_mem_replicate hx]]
          exact List.length_replicate
        have ha_od : (List.replicate a 1).countP (fun x ↦ decide (Odd x)) = a := by
          rw [List.countP_eq_length.mpr fun x hx ↦ by simp [List.eq_of_mem_replicate hx]]
          exact List.length_replicate
        have hr_eq : rest.countP (fun x ↦ decide (x = 1)) =
            rest.countP (fun x ↦ decide (Odd x)) :=
          List.countP_congr fun x hx ↦ by rcases hrest x hx with rfl | rfl <;> decide
        have ho3 : Odd 3 := by decide
        have h3ne1 : ¬ (3 = 1) := by decide
        simp only [List.countP_append, List.countP_cons, ha1, ha_od, hr_eq, ho3, decide_true,
          h3ne1, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hod_T ⊢; omega
    have hsplit_len : F.tail.length =
        F.tail.blocks.countP (fun x ↦ decide (2 ≤ x)) +
          F.tail.blocks.countP (fun x ↦ decide (x = 1)) := by
      change F.tail.blocks.length = _
      rw [List.length_eq_countP_add_countP (fun x ↦ decide (2 ≤ x))]
      congr 1; refine List.countP_congr fun x hx ↦ ?_
      have := F.tail.blocks_pos hx
      by_cases hx2 : 2 ≤ x <;> simp [hx2] <;> omega
    have hle_HT : F.head.length ≤ F.tail.length := by
      have hc := Finset.card_le_card
        (compositionRefines_iff_boundaries_subset.mp F.head_refines_tail)
      simp only [Composition.boundaries, Finset.card_map, Finset.card_univ, Fintype.card_fin] at hc
      omega
    have hev0 : evenPartCount F.head = 0 := by
      rw [evenPartCount_def, List.countP_eq_zero]
      intro x hx; simp [Nat.not_even_iff_odd.mpr (F.isOddFlockHead x hx)]
    have := evenPartCount_add_oddPartCount F.head
    have := two_mul_orbitHalfDim F.head; have := oddPartCount_le F.head; omega

/-- `oddFlockSparse hn` is injective. -/
theorem oddFlockSparse_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (oddFlockSparse hn) := by
  intro F₁ F₂ h
  have hbd : F₁.tail.boundaries = F₂.tail.boundaries := by
    ext b; rw [mem_oddFlock_tail_boundaries_iff hn F₁, mem_oddFlock_tail_boundaries_iff hn F₂, h]
  have hT : F₁.tail = F₂.tail := (compositionEquiv n).injective (CompositionAsSet.ext hbd)
  exact (oddFlockTailEquiv n).injective (Subtype.ext (by simpa using hT))

/-- Dotted-boundary characterization for odd flocks: let `J = (oddFlockSparse hn F).erase 0`; `b ∈
F.tail.boundaries \ F.head.boundaries` iff `b + 1 ∈ J` and is strictly greater than the minimum
element of `J`. -/
theorem mem_oddFlock_dotted_boundaries_iff {n : ℕ} (hn : 1 ≤ n) (F : OddFlock n)
    (b : Fin (n + 1)) :
    b ∈ F.tail.boundaries \ F.head.boundaries ↔
      ∃ i ∈ (oddFlockSparse hn F).erase ⟨0, hn⟩,
        (∃ j ∈ (oddFlockSparse hn F).erase ⟨0, hn⟩, j < i) ∧ b.1 + 1 = i.1 := by
  rw [Finset.mem_sdiff, oddFlockSparse_erase_zero]
  constructor
  · rintro ⟨hbT, hbH⟩
    have hbn : b ≠ Fin.last n := fun heq ↦ hbH (heq ▸ F.head.toCompositionAsSet.getLast_mem)
    obtain ⟨k, hk, hsz⟩ := (mem_boundaries_iff_sizeUpTo F.tail b).mp hbT
    have hk_lt : k < F.tail.length := by
      by_contra hge; have hkeq : k = F.tail.length := by omega
      subst hkeq; rw [F.tail.sizeUpTo_length] at hsz; exact hbn (Fin.ext hsz.symm)
    let r : Fin F.tail.length := ⟨k, hk_lt⟩
    have hbr : b = F.tail.boundary r.castSucc := Fin.ext hsz.symm
    rw [hbr, F.tail_boundary_castSucc_mem_head_iff, not_not] at hbH
    rcases (isOddFlockTail_iff F.tail).mp F.isOddFlockTail with h1 | ⟨_, a, rest, hblk, hrest⟩
    · have := blocksFun_eq_one_of_eq_ones h1 r; omega
    · obtain ⟨ha_lt, hlt_a, hTa, _⟩ := oddFlockTail_blocksFun_cases hblk hrest
      have har : (⟨a, ha_lt⟩ : Fin F.tail.length) < r := by
        change a < r.1
        rcases Nat.lt_trichotomy r.1 a with hlt | heq | hgt
        · have := hlt_a r hlt; omega
        · have hre : r = ⟨a, ha_lt⟩ := Fin.ext heq; rw [hre, hTa] at hbH; omega
        · exact hgt
      refine ⟨tailEndMinusOne hn F.tail r,
        Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, by omega⟩, rfl⟩,
        ⟨tailEndMinusOne hn F.tail ⟨a, ha_lt⟩,
          Finset.mem_image.mpr
            ⟨⟨a, ha_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩,
          tailEndMinusOne_strictMono hn F.tail har⟩, ?_⟩
      rw [tailEndMinusOne_val, hbH]; dsimp [r]; omega
  · rintro ⟨i, hi, ⟨j, hj, hji⟩, hbi⟩
    rcases Finset.mem_image.mp hi with ⟨r, hr, rfl⟩
    rcases Finset.mem_image.mp hj with ⟨q, hq, rfl⟩
    have hr_ge : 2 ≤ F.tail.blocksFun r := (Finset.mem_filter.mp hr).2
    have hq_ge : 2 ≤ F.tail.blocksFun q := (Finset.mem_filter.mp hq).2
    have hqr : q < r := by
      by_contra hge
      exact not_lt_of_ge ((tailEndMinusOne_strictMono hn F.tail).monotone (le_of_not_gt hge)) hji
    have hr2 : F.tail.blocksFun r = 2 := by
      rcases (isOddFlockTail_iff F.tail).mp F.isOddFlockTail with h1 | ⟨_, a, rest, hblk, hrest⟩
      · have := blocksFun_eq_one_of_eq_ones h1 r; omega
      · obtain ⟨_, hlt_a, _, hgt_a⟩ := oddFlockTail_blocksFun_cases hblk hrest
        have hqa : a ≤ q.1 := by by_contra hlt; have := hlt_a q (by omega); omega
        rcases hgt_a r (lt_of_le_of_lt hqa hqr) with h1' | h2' <;> omega
    have hbr : b = F.tail.boundary r.castSucc := by
      ext; change b.1 = F.tail.sizeUpTo r.1; rw [tailEndMinusOne_val, hr2] at hbi; omega
    rw [hbr, F.tail_boundary_castSucc_mem_head_iff]
    exact ⟨Finset.mem_map.mpr ⟨r.castSucc, Finset.mem_univ _, rfl⟩, not_not.mpr hr2⟩

private def flockToSparse {n : ℕ} (hn : 1 ≤ n) :
    Flock n → {I : Finset (Fin n) // IsSparseSubset n I}
  | Sum.inl F => ⟨evenFlockSparse hn F, isSparseSubset_evenFlockSparse hn F⟩
  | Sum.inr F => ⟨oddFlockSparse hn F, isSparseSubset_oddFlockSparse hn F⟩

private theorem flockToSparse_bijective {n : ℕ} (hn : 1 ≤ n) :
    Function.Bijective (flockToSparse hn) := by
  refine (Fintype.bijective_iff_injective_and_card (flockToSparse hn)).mpr ⟨?_, ?_⟩
  · intro x y hxy
    have hval := congrArg Subtype.val hxy
    rcases x with F₁ | F₁ <;> rcases y with F₂ | F₂
    · exact congrArg Sum.inl (evenFlockSparse_injective hn hval)
    · exfalso; change evenFlockSparse hn F₁ = oddFlockSparse hn F₂ at hval
      have h0 := zero_mem_oddFlockSparse hn F₂
      rw [← hval] at h0; exact zero_notMem_evenFlockSparse hn F₁ h0
    · exfalso; change oddFlockSparse hn F₁ = evenFlockSparse hn F₂ at hval
      have h0 := zero_mem_oddFlockSparse hn F₁
      rw [hval] at h0; exact zero_notMem_evenFlockSparse hn F₂ h0
    · exact congrArg Sum.inr (oddFlockSparse_injective hn hval)
  · rw [card_flock hn, Fintype.card_subtype, card_sparseSubsets]

/-- Explicit bijection between `Flock n` and sparse subsets (containers) of `Fin n`. -/
noncomputable def flockContainerEquiv {n : ℕ} (hn : 1 ≤ n) :
    Flock n ≃ {I : Finset (Fin n) // IsSparseSubset n I} :=
  Equiv.ofBijective (flockToSparse hn) (flockToSparse_bijective hn)

/-- On an even flock `Sum.inl F`, `flockContainerEquiv` yields `evenFlockSparse hn F`. -/
@[simp, grind =] theorem flockContainerEquiv_inl_coe {n : ℕ} (hn : 1 ≤ n) (F : EvenFlock n) :
    ((flockContainerEquiv hn (Sum.inl F)) : Finset (Fin n)) = evenFlockSparse hn F := by rfl

/-- On an odd flock `Sum.inr F`, `flockContainerEquiv` yields `oddFlockSparse hn F`. -/
@[simp, grind =] theorem flockContainerEquiv_inr_coe {n : ℕ} (hn : 1 ≤ n) (F : OddFlock n) :
    ((flockContainerEquiv hn (Sum.inr F)) : Finset (Fin n)) = oddFlockSparse hn F := by rfl

/-! ### Small-`n` Enumerations and Worked Examples -/

/-- Exact flock counts `(EvenFlock n, OddFlock n, Flock n)` for `1 ≤ n ≤ 7`, matching $F_{n+1}$,
$F_n$, and $F_{n+2}$ ($13 + 8 = 21$ for $n = 6$ and $21 + 13 = 34$ for $n = 7$). -/
theorem flock_small_n_counts :
    (Fintype.card (EvenFlock 1) = 1 ∧ Fintype.card (OddFlock 1) = 1 ∧ Fintype.card (Flock 1) = 2) ∧
    (Fintype.card (EvenFlock 2) = 2 ∧ Fintype.card (OddFlock 2) = 1 ∧ Fintype.card (Flock 2) = 3) ∧
    (Fintype.card (EvenFlock 3) = 3 ∧ Fintype.card (OddFlock 3) = 2 ∧ Fintype.card (Flock 3) = 5) ∧
    (Fintype.card (EvenFlock 4) = 5 ∧ Fintype.card (OddFlock 4) = 3 ∧ Fintype.card (Flock 4) = 8) ∧
    (Fintype.card (EvenFlock 5) = 8 ∧ Fintype.card (OddFlock 5) = 5 ∧ Fintype.card (Flock 5) = 13) ∧
    (Fintype.card (EvenFlock 6) = 13 ∧ Fintype.card (OddFlock 6) = 8 ∧
      Fintype.card (Flock 6) = 21) ∧
    (Fintype.card (EvenFlock 7) = 21 ∧ Fintype.card (OddFlock 7) = 13 ∧
      Fintype.card (Flock 7) = 34) :=
  ⟨⟨card_evenFlock (by omega), card_oddFlock (by omega), card_flock (by omega)⟩,
    ⟨card_evenFlock (by omega), card_oddFlock (by omega), card_flock (by omega)⟩,
    ⟨card_evenFlock (by omega), card_oddFlock (by omega), card_flock (by omega)⟩,
    ⟨card_evenFlock (by omega), card_oddFlock (by omega), card_flock (by omega)⟩,
    ⟨card_evenFlock (by omega), card_oddFlock (by omega), card_flock (by omega)⟩,
    ⟨card_evenFlock (by omega), card_oddFlock (by omega), card_flock (by omega)⟩,
    ⟨card_evenFlock (by omega), card_oddFlock (by omega), card_flock (by omega)⟩⟩

/-- Concrete flock and container benchmarks for $n = 11$ (even tail `[1, 2, 2, 1, 2, 1, 2]`, head
`[1, 4, 3, 3]`, $k = 4$, container `{2, 4, 7, 10}`), $n = 12$ (odd head `[3, 1, 5, 3]`, tail `[3,
1, 1, 2, 2, 1, 2]`, $k = 4$), and $n = 6$ (odd head `[1, 5]`, tail `[1, 3, 2]`, container `{0, 3,
5}`). -/
theorem flock_paper_examples :
    (let F₁₁ : EvenFlock 11 := ⟨⟨[1, 2, 2, 1, 2, 1, 2], by decide, by decide⟩, by decide⟩
     F₁₁.head.blocks = [1, 4, 3, 3] ∧ orbitHalfDim F₁₁.tail = 4 ∧ F₁₁.carrier.card = 8 ∧
       evenFlockSparse (by omega) F₁₁ =
         {⟨2, by omega⟩, ⟨4, by omega⟩, ⟨7, by omega⟩, ⟨10, by omega⟩}) ∧
    (let F₁₂ : OddFlock 12 := ⟨⟨[3, 1, 5, 3], by decide, by decide⟩, by decide⟩
     F₁₂.tail.blocks = [3, 1, 1, 2, 2, 1, 2] ∧ orbitHalfDim F₁₂.head = 4 ∧ F₁₂.carrier.card = 8) ∧
    (let F₆ : OddFlock 6 := ⟨⟨[1, 5], by decide, by decide⟩, by decide⟩
     F₆.tail.blocks = [1, 3, 2] ∧ F₆.carrier.card = 2 ∧
       oddFlockSparse (by omega) F₆ = {⟨0, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩}) := by
  let F₁₁ : EvenFlock 11 := ⟨⟨[1, 2, 2, 1, 2, 1, 2], by decide, by decide⟩, by decide⟩
  let F₁₂ : OddFlock 12 := ⟨⟨[3, 1, 5, 3], by decide, by decide⟩, by decide⟩
  let F₆ : OddFlock 6 := ⟨⟨[1, 5], by decide, by decide⟩, by decide⟩
  have hk₁₁ : orbitHalfDim F₁₁.tail = 4 := by rw [orbitHalfDim_def, oddPartCount_def]; decide
  have hk₁₂ : orbitHalfDim F₁₂.head = 4 := by rw [orbitHalfDim_def, oddPartCount_def]; decide
  have hk₆ : orbitHalfDim F₆.head = 2 := by rw [orbitHalfDim_def, oddPartCount_def]; decide
  refine ⟨⟨by decide, hk₁₁, ?_, by decide⟩, ⟨by decide, hk₁₂, ?_⟩, ⟨by decide, ?_, by decide⟩⟩
  · change F₁₁.carrier.card = 8; rw [F₁₁.card_carrier, hk₁₁]; decide
  · change F₁₂.carrier.card = 8; rw [F₁₂.card_carrier, hk₁₂]; decide
  · change F₆.carrier.card = 2; rw [F₆.card_carrier, hk₆]; decide

end Papers.arxiv_2507_03769
