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

public import Papers.arxiv_2507_03769.EvenFlocks

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum

/-!
# Odd-Type Flocks, Combined Flocks, and Weighted Partition Counts

Theory of odd-type flocks (`OddFlock n`), the combined flock type
`Flock n = EvenFlock n ⊕ OddFlock n`, refinement-interval partitions of `Composition n`, Fibonacci
enumerations $F_n$ and $F_{n+2}$, Hasse cube sizes $2^{k-1}$, and weighted carrier-cardinality sums,
proved under standard Lean axioms.

## Main declarations

- `IsOddFlockHead`, `IsOddFlockTail`, `isOddFlockTail_iff`, `oddToHead`, `oddToTail`: odd-flock
  head/tail predicates and projections.
- `OddFlock`, `oddFlockTailEquiv`, `OddFlock.tail_boundary_castSucc_mem_head_iff`: canonical type of
  odd-type flocks of `n`, equivalence with odd-flock tails, and dotted-boundary characterization.
- `existsUnique_oddFlock_of_isOddType`, `card_oddFlock`, `OddFlock.card_carrier`: unique odd-flock
  membership for odd-type compositions, Fibonacci count `Nat.fib n`, and Hasse cube cardinality
  `2 ^ (orbitHalfDim F.head - 1)`.
- `Flock`, `card_flock`, `existsUnique_flock_of_ne_ones`, `mem_flock_carrier_ones_iff`,
  `sum_evenFlock_card_carrier`, `sum_oddFlock_card_carrier`, `sum_flock_card_carrier`: combined
  flocks of `n`, Fibonacci count `Nat.fib (n + 2)`, unique flock away from `Composition.ones n`,
  double membership of `Composition.ones n`, and weighted sums `qEven n`, `qOdd n`, and
  `2 ^ (n - 1) + 1`.

## Source correspondence

Source file: `twodiagonal5new.tex` (`arXiv:2507.03769v1`),
Sections 5.3.1–5.3.4 (lines 1185–1737).
-/

public section

namespace Papers.arxiv_2507_03769

/-! ### Odd-Type Flocks -/

/-- A composition `H : Composition n` is an odd-flock head if every block of `H` is odd. -/
@[expose] def IsOddFlockHead {n : ℕ} (H : Composition n) : Prop := ∀ x ∈ H.blocks, Odd x

/-- Unfolding lemma for `IsOddFlockHead`. -/
theorem isOddFlockHead_def {n : ℕ} (H : Composition n) :
    IsOddFlockHead H = (∀ x ∈ H.blocks, Odd x) := by rfl

/-- Decidability of `IsOddFlockHead`. -/
instance instDecidablePredIsOddFlockHead (n : ℕ) : DecidablePred (@IsOddFlockHead n) :=
  fun H ↦ decidable_of_iff (∀ x ∈ H.blocks, Odd x) (by rw [isOddFlockHead_def])

/-- `Composition.ones n` is an odd-flock head. -/
@[simp] theorem isOddFlockHead_ones (n : ℕ) : IsOddFlockHead (Composition.ones n) :=
  fun _ hx ↦ (List.eq_of_mem_replicate hx) ▸ odd_one

/-- Every odd-flock head has odd type. -/
theorem IsOddFlockHead.isOddType {n : ℕ} {H : Composition n} (hH : IsOddFlockHead H) :
    IsOddType H := isOddType_of_forall_odd hH

/-- A composition `T : Composition n` is an odd-flock tail if either `T = Composition.ones n`, or
its first block `> 1` equals `3` and all blocks after that `3` lie in `{1, 2}`. -/
@[expose] def IsOddFlockTail {n : ℕ} (T : Composition n) : Prop :=
  match T.blocks.dropWhile (· == 1) with
  | [] => True | b :: rest => b = 3 ∧ ∀ x ∈ rest, x = 1 ∨ x = 2

/-- Unfolding lemma for `IsOddFlockTail`. -/
theorem isOddFlockTail_def {n : ℕ} (T : Composition n) :
    IsOddFlockTail T =
      match T.blocks.dropWhile (· == 1) with
      | [] => True | b :: rest => b = 3 ∧ ∀ x ∈ rest, x = 1 ∨ x = 2 := by rfl

/-- Decidability of `IsOddFlockTail`. -/
instance instDecidablePredIsOddFlockTail (n : ℕ) : DecidablePred (@IsOddFlockTail n) :=
  fun T ↦ by
    rw [isOddFlockTail_def]
    cases T.blocks.dropWhile (· == 1) with
    | nil => exact instDecidableTrue
    | cons _ _ => exact instDecidableAnd

/-- `Composition.ones n` is an odd-flock tail. -/
@[simp] theorem isOddFlockTail_ones (n : ℕ) : IsOddFlockTail (Composition.ones n) := by
  have hd : (Composition.ones n).blocks.dropWhile (· == 1) = [] :=
    dropWhile_beq_one_eq_nil.mpr fun _ hx ↦ List.eq_of_mem_replicate hx
  rw [isOddFlockTail_def, hd]; trivial

/-- Every odd-flock tail has odd type. -/
theorem IsOddFlockTail.isOddType {n : ℕ} {T : Composition n} (hT : IsOddFlockTail T) :
    IsOddType T := by
  rw [isOddType_def, list_find_bne_one_eq_dropWhile]; rw [isOddFlockTail_def] at hT
  cases hd : T.blocks.dropWhile (· == 1) with
  | nil => simp
  | cons b rest => rw [hd] at hT; dsimp only [List.head?_cons]; rw [hT.1]; exact ⟨1, rfl⟩

/-- Structural characterization of `IsOddFlockTail`. -/
theorem isOddFlockTail_iff {n : ℕ} (T : Composition n) :
    IsOddFlockTail T ↔
      T = Composition.ones n ∨
        (IsOddType T ∧ ∃ (a : ℕ) (rest : List ℕ),
          T.blocks = List.replicate a 1 ++ 3 :: rest ∧ ∀ x ∈ rest, x = 1 ∨ x = 2) := by
  constructor
  · intro hT; have ho := hT.isOddType; rw [isOddFlockTail_def] at hT
    cases hd : T.blocks.dropWhile (· == 1) with
    | nil => exact Or.inl (Composition.eq_ones_iff.mpr (dropWhile_beq_one_eq_nil.mp hd))
    | cons b rest =>
      rw [hd] at hT; rcases hT with ⟨rfl, hrest⟩
      refine Or.inr ⟨ho, (T.blocks.takeWhile (· == 1)).length, rest, ?_, hrest⟩
      have htw := list_takeWhile_beq_one T.blocks
      conv_lhs => rw [← List.takeWhile_append_dropWhile (p := (· == 1)) (l := T.blocks)]
      rw [hd, ← htw]
  · rintro (rfl | ⟨_, a, rest, hblk, hrest⟩)
    · exact isOddFlockTail_ones n
    · rw [isOddFlockTail_def, hblk, dropWhile_replicate_one_append]; exact ⟨rfl, hrest⟩

/-- Block list of `oddToHead`, applying `mergeOddRun` to nonempty block lists. -/
@[expose] def oddHeadBlocks : List ℕ → List ℕ
  | [] => [] | b :: bs => mergeOddRun b bs

/-- Maps a composition `P : Composition n` to its odd-flock head by combining each odd block with
all immediately following even blocks. -/
@[expose] def oddToHead {n : ℕ} (P : Composition n) : Composition n where
  blocks := oddHeadBlocks P.blocks
  blocks_pos {x} hx := by
    cases hb : P.blocks with
    | nil => simp [oddHeadBlocks, hb] at hx
    | cons b bs =>
      rw [hb] at hx; dsimp only [oddHeadBlocks] at hx
      exact mergeOddRun_pos (P.blocks_pos (hb ▸ List.mem_cons_self))
        (fun z hz ↦ P.blocks_pos (hb ▸ List.mem_cons_of_mem _ hz)) x hx
  blocks_sum := by
    cases hb : P.blocks with
    | nil => simpa [oddHeadBlocks, hb] using P.blocks_sum
    | cons b bs =>
      have hs := P.blocks_sum; rw [hb, List.sum_cons] at hs
      simp [oddHeadBlocks, mergeOddRun_sum, hs]

/-- Subdivides an odd block `b` into `3 :: List.replicate ((b - 3) / 2) 2`, and even `b` via
`evenTailBlock`. -/
@[expose] def oddFirstTailBlock (b : ℕ) : List ℕ :=
  if Odd b then 3 :: List.replicate ((b - 3) / 2) 2 else evenTailBlock b

/-- Block list of `oddToTail`, keeping leading `1`s and splitting the first remaining block via
`oddFirstTailBlock` and the rest via `evenTailBlocks`. -/
@[expose] def oddTailBlocks (l : List ℕ) : List ℕ :=
  l.takeWhile (· == 1) ++
    match l.dropWhile (· == 1) with
    | [] => [] | b :: bs => oddFirstTailBlock b ++ evenTailBlocks bs

private theorem oddFirstTailBlock_props {b : ℕ} (hb0 : 0 < b) (hb1 : b ≠ 1) :
    oddFirstTailBlock b ≠ [] ∧ (∀ x ∈ oddFirstTailBlock b, x = 1 ∨ x = 2 ∨ x = 3) ∧
    (∀ z ∈ (oddFirstTailBlock b).tail, z = 2) ∧ (oddFirstTailBlock b).sum = b := by
  rw [oddFirstTailBlock]; split_ifs with ho
  · rcases ho with ⟨d, rfl⟩
    refine ⟨by simp, fun x hx ↦ ?_, fun z hz ↦ List.eq_of_mem_replicate hz, by simp; omega⟩
    exact (List.mem_cons.mp hx).elim (fun h ↦ Or.inr (Or.inr h))
      (fun hm ↦ Or.inr (Or.inl (List.eq_of_mem_replicate hm)))
  · rcases Nat.not_odd_iff_even.mp ho with ⟨d, rfl⟩
    have hrep : evenTailBlock (d + d) = 2 :: List.replicate (d - 1) 2 := by
      have he2 : Even (d + d) := ⟨d, rfl⟩
      simp only [evenTailBlock_def, he2, ↓reduceIte, show (d + d) / 2 = d by omega]
      rw [← List.replicate_succ, show d - 1 + 1 = d by omega]
    refine ⟨by rw [hrep]; simp, fun x hx ↦ ?_, fun z hz ↦ ?_, evenTailBlock_sum (d + d)⟩
    · rcases evenTailBlock_mem_ones_twos (d + d) x hx with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    · rw [hrep, List.tail_cons] at hz; exact List.eq_of_mem_replicate hz

/-- Maps a composition `P : Composition n` to its odd-flock tail by replacing the first odd block
`≥ 3` with `3 :: List.replicate ((b - 3) / 2) 2`, every other odd block `2d + 1` with `1 ::
List.replicate d 2`, and every even block `2d` with `List.replicate d 2`. -/
@[expose] def oddToTail {n : ℕ} (P : Composition n) : Composition n where
  blocks := oddTailBlocks P.blocks
  blocks_pos {x} hx := by
    simp only [oddTailBlocks, List.mem_append] at hx; rcases hx with h1 | h2
    · rw [list_takeWhile_beq_one] at h1; have := List.eq_of_mem_replicate h1; omega
    · cases hd : P.blocks.dropWhile (· == 1) with
      | nil => simp [hd] at h2
      | cons b bs =>
        rw [hd, List.mem_append] at h2
        have hb0 : 0 < b := P.blocks_pos (by
          rw [← List.takeWhile_append_dropWhile (p := (· == 1)) (l := P.blocks), hd]; simp)
        rcases h2 with hb_mem | hbs_mem
        · rcases (oddFirstTailBlock_props hb0 (head_ne_one_of_dropWhile_eq_cons hd)).2.1 x hb_mem
            with rfl | rfl | rfl <;> omega
        · rcases evenTailBlocks_mem_ones_twos bs x hbs_mem with rfl | rfl <;> omega
  blocks_sum := by
    have hsplit := congrArg List.sum
      (List.takeWhile_append_dropWhile (p := (· == 1)) (l := P.blocks))
    rw [List.sum_append, P.blocks_sum] at hsplit; simp only [oddTailBlocks, List.sum_append]
    cases hd : P.blocks.dropWhile (· == 1) with
    | nil => rw [hd] at hsplit; simpa using hsplit
    | cons b bs =>
      have hb0 : 0 < b := P.blocks_pos (by
        rw [← List.takeWhile_append_dropWhile (p := (· == 1)) (l := P.blocks), hd]; simp)
      rw [hd, List.sum_cons] at hsplit
      rw [List.sum_append,
        (oddFirstTailBlock_props hb0 (head_ne_one_of_dropWhile_eq_cons hd)).2.2.2,
        evenTailBlocks_sum]; omega

private def oddTailSubdivision (l : List ℕ) : List (List ℕ) :=
  (l.takeWhile (· == 1)).map (fun x ↦ [x]) ++
    match l.dropWhile (· == 1) with
    | [] => [] | b :: bs => oddFirstTailBlock b :: bs.map evenTailBlock

private theorem oddTailSubdivision_props {n : ℕ} (P : Composition n) :
    (∀ u ∈ oddTailSubdivision P.blocks, u ≠ [] ∧ ∀ z ∈ u.tail, z = 2) ∧
    (oddTailSubdivision P.blocks).map List.sum = P.blocks ∧
    (oddTailSubdivision P.blocks).flatten = (oddToTail P).blocks := by
  have hG₁ : ∀ u ∈ (P.blocks.takeWhile (· == 1)).map (fun x ↦ [x]),
      u ≠ [] ∧ ∀ z ∈ u.tail, z = 2 := by
    intro u hu; rcases List.mem_map.mp hu with ⟨_, _, rfl⟩; simp
  cases hd : P.blocks.dropWhile (· == 1) with
  | nil =>
    refine ⟨by simp [oddTailSubdivision, hd], ?_, ?_⟩
    · conv_rhs => rw [← List.takeWhile_append_dropWhile (p := (· == 1)) (l := P.blocks)]
      simp only [oddTailSubdivision, hd, List.append_nil]; exact map_singleton_sum _
    · simp [oddTailSubdivision, oddToTail, oddTailBlocks, hd, map_singleton_flatten]
  | cons b bs =>
    have hb0 : 0 < b := P.blocks_pos (by
      rw [← List.takeWhile_append_dropWhile (p := (· == 1)) (l := P.blocks), hd]; simp)
    obtain ⟨hb_ne, _, hb_tl, hb_sum⟩ :=
      oddFirstTailBlock_props hb0 (head_ne_one_of_dropWhile_eq_cons hd)
    refine ⟨fun u hu ↦ ?_, ?_, ?_⟩
    · simp only [oddTailSubdivision, hd, List.mem_append, List.mem_cons] at hu
      rcases hu with h1 | rfl | h3
      · exact hG₁ u h1
      · exact ⟨hb_ne, hb_tl⟩
      · rcases List.mem_map.mp h3 with ⟨x, hx, rfl⟩
        have hx0 : 0 < x := P.blocks_pos (by
          rw [← List.takeWhile_append_dropWhile (p := (· == 1)) (l := P.blocks), hd]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ hx))
        refine ⟨by intro hnil; have hs := evenTailBlock_sum x; rw [hnil] at hs; simp at hs; omega,
          fun z hz ↦ ?_⟩
        rw [evenTailBlock_def] at hz; split_ifs at hz with hex
        · rcases hex with ⟨d, rfl⟩
          rw [show (d + d) / 2 = ((d + d) / 2 - 1) + 1 by omega, List.replicate_succ,
            List.tail_cons] at hz
          exact List.eq_of_mem_replicate hz
        · exact List.eq_of_mem_replicate hz
    · conv_rhs => rw [← List.takeWhile_append_dropWhile (p := (· == 1)) (l := P.blocks)]
      simp only [oddTailSubdivision, hd, List.map_append, List.map_cons]
      rw [map_singleton_sum, hb_sum, map_sum_map_evenTailBlock]
    · simp [oddTailSubdivision, oddToTail, oddTailBlocks, hd, map_singleton_flatten,
        evenTailBlocks_def]

/-- `oddToHead P` always precedes `P`. -/
theorem oddToHead_compositionRefines {n : ℕ} (P : Composition n) :
    CompositionRefines (oddToHead P) P := by
  rw [compositionRefines_iff_exists_blocks_subdivision]
  cases hb : P.blocks with
  | nil => exact ⟨[], by simp [oddToHead, oddHeadBlocks, hb], by simp⟩
  | cons b bs =>
    obtain ⟨_, hsum, hflat⟩ := mergeOddRunGroups_props [b] bs (by simp) (by simp)
    exact ⟨mergeOddRunGroups [b] bs, by simpa [oddToHead, oddHeadBlocks, hb] using hsum,
      by simpa [hb] using hflat⟩

/-- Every composition `P` precedes `oddToTail P`. -/
theorem compositionRefines_oddToTail {n : ℕ} (P : Composition n) :
    CompositionRefines P (oddToTail P) := by
  obtain ⟨_, hsum, hflat⟩ := oddTailSubdivision_props P
  exact compositionRefines_iff_exists_blocks_subdivision.mpr ⟨_, hsum, hflat⟩

/-- Whenever `P` has odd type, `oddToHead P` is an odd-flock head. -/
theorem isOddFlockHead_oddToHead {n : ℕ} {P : Composition n} (hP : IsOddType P) :
    IsOddFlockHead (oddToHead P) := by
  intro x hx; change x ∈ oddHeadBlocks P.blocks at hx
  cases hb : P.blocks with
  | nil => simp [oddHeadBlocks, hb] at hx
  | cons b bs =>
    rw [hb] at hx; dsimp only [oddHeadBlocks] at hx
    have hob : Odd b := by
      by_cases hb1 : b = 1; · exact hb1 ▸ odd_one
      · rw [isOddType_def, hb] at hP; simpa [bne_iff_ne.mpr hb1] using hP
    obtain ⟨y, ys, hrun, hpar, hodd, _⟩ := mergeOddRun_spec b bs
    rw [hrun] at hx
    rcases List.mem_cons.mp hx with rfl | hys
    · rw [← Nat.not_even_iff_odd] at hob ⊢; exact fun hy ↦ hob (hpar.mp hy)
    · exact hodd x hys

/-- Whenever `P` has odd type, `oddToTail P` is an odd-flock tail. -/
theorem isOddFlockTail_oddToTail {n : ℕ} {P : Composition n} (hP : IsOddType P) :
    IsOddFlockTail (oddToTail P) := by
  rw [isOddFlockTail_def]
  change match (oddTailBlocks P.blocks).dropWhile (· == 1) with
    | [] => True | b :: rest => b = 3 ∧ ∀ x ∈ rest, x = 1 ∨ x = 2
  cases hd : P.blocks.dropWhile (· == 1) with
  | nil =>
    have hnone : (P.blocks.takeWhile (· == 1)).dropWhile (· == 1) = [] := by
      rw [list_takeWhile_beq_one]
      exact dropWhile_beq_one_eq_nil.mpr fun _ hx ↦ List.eq_of_mem_replicate hx
    simp [oddTailBlocks, hd, hnone]
  | cons b bs =>
    have hob : Odd b := by
      rw [isOddType_def, list_find_bne_one_eq_dropWhile, hd] at hP; exact hP
    have hdrop : (P.blocks.takeWhile (· == 1) ++
        (3 :: (List.replicate ((b - 3) / 2) 2 ++ evenTailBlocks bs))).dropWhile (· == 1) =
        3 :: (List.replicate ((b - 3) / 2) 2 ++ evenTailBlocks bs) := by
      rw [list_takeWhile_beq_one, dropWhile_replicate_one_append]; rfl
    simp only [oddTailBlocks, hd, oddFirstTailBlock, hob, ↓reduceIte, List.cons_append, hdrop]
    refine ⟨trivial, fun x hx ↦ ?_⟩
    rcases List.mem_append.mp hx with hr | he
    · exact Or.inr (List.eq_of_mem_replicate hr)
    · exact evenTailBlocks_mem_ones_twos bs x he

/-- `oddToHead` is the identity on odd-flock heads. -/
@[simp] theorem oddToHead_eq_self_of_isOddFlockHead {n : ℕ} {H : Composition n}
    (hH : IsOddFlockHead H) : oddToHead H = H := by
  ext1; change oddHeadBlocks H.blocks = H.blocks
  cases hb : H.blocks with
  | nil => rfl
  | cons b bs =>
    exact mergeOddRun_eq_cons_of_forall_odd b fun z hz ↦ hH z (hb ▸ List.mem_cons_of_mem _ hz)

/-- `oddToTail` is the identity on odd-flock tails. -/
@[simp] theorem oddToTail_eq_self_of_isOddFlockTail {n : ℕ} {T : Composition n}
    (hT : IsOddFlockTail T) : oddToTail T = T := by
  rcases (isOddFlockTail_iff T).mp hT with rfl | ⟨_, a, rest, hblk, hrest⟩
  · ext1; change oddTailBlocks (Composition.ones n).blocks = (Composition.ones n).blocks
    have hd : (Composition.ones n).blocks.dropWhile (· == 1) = [] :=
      dropWhile_beq_one_eq_nil.mpr fun _ hx ↦ List.eq_of_mem_replicate hx
    conv_rhs => rw [← List.takeWhile_append_dropWhile (p := (· == 1))
      (l := (Composition.ones n).blocks)]
    rw [oddTailBlocks, hd, List.append_nil]
  · ext1; change oddTailBlocks T.blocks = T.blocks
    have htw : (List.replicate a 1 ++ 3 :: rest).takeWhile (· == 1) = List.replicate a 1 := by
      rw [takeWhile_replicate_one_append]; simp
    have hdw : (List.replicate a 1 ++ 3 :: rest).dropWhile (· == 1) = 3 :: rest := by
      rw [dropWhile_replicate_one_append]; rfl
    rw [hblk, oddTailBlocks, htw, hdw]; dsimp only
    have ho3 : Odd 3 := by decide
    simp [oddFirstTailBlock, ho3, evenTailBlocks_eq_self_of_ones_twos hrest]

private theorem oddHeadBlocks_replicate_one_cons :
    ∀ (a b : ℕ) (bs : List ℕ), ¬ Even b →
      oddHeadBlocks (List.replicate a 1 ++ b :: bs) = List.replicate a 1 ++ mergeOddRun b bs
  | 0, b, bs, _ => rfl
  | a + 1, b, bs, hnb => by
    have hne1 : ¬ Even 1 := by decide
    have ih := oddHeadBlocks_replicate_one_cons a b bs hnb
    rcases a with _ | a'
    · simp [oddHeadBlocks, mergeOddRun_cons, hnb]
    · simp only [List.replicate_succ, List.cons_append] at ih ⊢
      dsimp only [oddHeadBlocks] at ih ⊢
      simp only [mergeOddRun_cons, hne1, ↓reduceIte]
      exact congrArg (1 :: ·) ih

/-- When `P` has odd type, `oddToTail (oddToHead P) = oddToTail P`. -/
@[simp] theorem oddToTail_oddToHead_of_isOddType {n : ℕ} {P : Composition n}
    (hP : IsOddType P) : oddToTail (oddToHead P) = oddToTail P := by
  cases hd : P.blocks.dropWhile (· == 1) with
  | nil =>
    have hP1 : P = Composition.ones n :=
      Composition.eq_ones_iff.mpr (dropWhile_beq_one_eq_nil.mp hd)
    rw [hP1, oddToHead_eq_self_of_isOddFlockHead (isOddFlockHead_ones n)]
  | cons b bs =>
    ext1; change oddTailBlocks (oddHeadBlocks P.blocks) = oddTailBlocks P.blocks
    let a := (P.blocks.takeWhile (· == 1)).length
    have hP_blk : P.blocks = List.replicate a 1 ++ b :: bs := by
      conv_lhs => rw [← List.takeWhile_append_dropWhile (p := (· == 1)) (l := P.blocks)]
      rw [hd, ← list_takeWhile_beq_one P.blocks]
    have hob : Odd b := by rw [isOddType_def, list_find_bne_one_eq_dropWhile, hd] at hP; exact hP
    have hb_ne1 := head_ne_one_of_dropWhile_eq_cons hd
    have hb0 : 0 < b := P.blocks_pos (by rw [hP_blk]; simp)
    have hb3 : 3 ≤ b := by rcases hob with ⟨d, rfl⟩; omega
    obtain ⟨y, ys, hrun, hpar, _, hby⟩ := mergeOddRun_spec b bs
    have hoy : Odd y := by
      rw [← Nat.not_even_iff_odd] at hob ⊢; exact fun hy ↦ hob (hpar.mp hy)
    have hy3 : 3 ≤ y := by omega
    have hH_blk : oddHeadBlocks P.blocks = List.replicate a 1 ++ y :: ys := by
      rw [hP_blk, oddHeadBlocks_replicate_one_cons a b bs (Nat.not_even_iff_odd.mpr hob), hrun]
    have htwP : P.blocks.takeWhile (· == 1) = List.replicate a 1 := list_takeWhile_beq_one P.blocks
    have htwH : (List.replicate a 1 ++ y :: ys).takeWhile (· == 1) = List.replicate a 1 := by
      rw [takeWhile_replicate_one_append]; simp [beq_false_of_ne (show y ≠ 1 by omega)]
    have hdwH : (List.replicate a 1 ++ y :: ys).dropWhile (· == 1) = y :: ys := by
      rw [dropWhile_replicate_one_append, List.dropWhile_cons]
      simp [beq_false_of_ne (show y ≠ 1 by omega)]
    rw [hH_blk, oddTailBlocks, htwH, hdwH]; conv_rhs => rw [oddTailBlocks, htwP, hd]
    dsimp only; simp only [oddFirstTailBlock, hob, hoy, ↓reduceIte, List.cons_append]
    congr 2
    have hdecomp : ∀ x : ℕ, Odd x → 3 ≤ x →
        evenTailBlock x = 1 :: 2 :: List.replicate ((x - 3) / 2) 2 := fun x hox hx3 ↦ by
      have hnex : ¬ Even x := Nat.not_even_iff_odd.mpr hox
      rcases hox with ⟨d, rfl⟩
      simp only [evenTailBlock_def, hnex, ↓reduceIte]
      rw [show (2 * d + 1) / 2 = ((2 * d + 1 - 3) / 2) + 1 by omega, List.replicate_succ]
    have hmerge := evenTailBlocks_mergeOddRun b bs
    rw [hrun, evenTailBlocks_cons, evenTailBlocks_cons, hdecomp y hoy hy3, hdecomp b hob hb3]
      at hmerge
    simpa using hmerge

/-- If `H` is an odd-flock head, `oddToHead (oddToTail H) = H`. -/
@[simp] theorem oddToHead_oddToTail_of_isOddFlockHead {n : ℕ} {H : Composition n}
    (hH : IsOddFlockHead H) : oddToHead (oddToTail H) = H := by
  cases hd : H.blocks.dropWhile (· == 1) with
  | nil =>
    have hH1 : H = Composition.ones n :=
      Composition.eq_ones_iff.mpr (dropWhile_beq_one_eq_nil.mp hd)
    rw [hH1, oddToTail_eq_self_of_isOddFlockTail (isOddFlockTail_ones n),
      oddToHead_eq_self_of_isOddFlockHead (isOddFlockHead_ones n)]
  | cons b bs =>
    ext1; change oddHeadBlocks (oddTailBlocks H.blocks) = H.blocks
    let a := (H.blocks.takeWhile (· == 1)).length
    have hH_blk : H.blocks = List.replicate a 1 ++ b :: bs := by
      conv_lhs => rw [← List.takeWhile_append_dropWhile (p := (· == 1)) (l := H.blocks)]
      rw [hd, ← list_takeWhile_beq_one H.blocks]
    have hob : Odd b := hH b (by rw [hH_blk]; simp)
    have htw : H.blocks.takeWhile (· == 1) = List.replicate a 1 := list_takeWhile_beq_one H.blocks
    have hT_blk : oddTailBlocks H.blocks =
        List.replicate a 1 ++ 3 :: (List.replicate ((b - 3) / 2) 2 ++ evenTailBlocks bs) := by
      rw [oddTailBlocks, htw, hd]; simp [oddFirstTailBlock, hob]
    have hne3 : ¬ Even 3 := by decide
    have hodd_bs : ∀ z ∈ bs, Odd z := fun z hz ↦
      hH z (by rw [hH_blk]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hz))
    rw [hT_blk, oddHeadBlocks_replicate_one_cons a 3 _ hne3,
      mergeOddRun_replicate_two_append 3 ((b - 3) / 2) (evenTailBlocks bs),
      show 3 + 2 * ((b - 3) / 2) = b by
        have := H.blocks_pos (by rw [hH_blk]; simp : b ∈ H.blocks)
        have := head_ne_one_of_dropWhile_eq_cons hd
        rcases hob with ⟨d, rfl⟩; omega,
      mergeOddRun_evenTailBlocks_of_forall_odd b hodd_bs, ← hH_blk]

/-- When `P` has odd type, `oddToTail P` preserves `oddPartCount`. -/
@[simp] theorem oddPartCount_oddToTail_of_isOddType {n : ℕ} {P : Composition n}
    (hP : IsOddType P) : oddPartCount (oddToTail P) = oddPartCount P := by
  rw [oddPartCount_def, oddPartCount_def]
  change (oddTailBlocks P.blocks).countP _ = P.blocks.countP _
  conv_rhs => rw [← List.takeWhile_append_dropWhile (p := (· == 1)) (l := P.blocks)]
  simp only [oddTailBlocks, List.countP_append]; congr 1
  cases hd : P.blocks.dropWhile (· == 1) with
  | nil => rfl
  | cons b bs =>
    have hob : Odd b := by rw [isOddType_def, list_find_bne_one_eq_dropWhile, hd] at hP; exact hP
    have hrep : ∀ d : ℕ, (List.replicate d 2).countP (fun x ↦ decide (Odd x)) = 0 := fun d ↦
      List.countP_eq_zero.mpr fun x hx ↦ by rw [List.eq_of_mem_replicate hx]; decide
    have ho3 : Odd 3 := by decide
    simp [oddFirstTailBlock, hob, ho3, hrep, evenTailBlocks_countP_odd]

/-- An odd-type flock of `n`, represented canonically by its all-odd head composition. -/
@[expose] def OddFlock (n : ℕ) : Type := {H : Composition n // IsOddFlockHead H}

/-- Extensionality for `OddFlock n`. -/
@[ext] theorem OddFlock.ext {n : ℕ} {F₁ F₂ : OddFlock n} (h : F₁.1 = F₂.1) : F₁ = F₂ :=
  Subtype.ext h

/-- Decidable equality on `OddFlock n`. -/
instance instDecidableEqOddFlock (n : ℕ) : DecidableEq (OddFlock n) :=
  inferInstanceAs (DecidableEq {H : Composition n // IsOddFlockHead H})

/-- Finite-type instance on `OddFlock n`. -/
instance instFintypeOddFlock (n : ℕ) : Fintype (OddFlock n) :=
  inferInstanceAs (Fintype {H : Composition n // IsOddFlockHead H})

/-- The all-odd head composition of an odd flock `F : OddFlock n`. -/
@[expose] def OddFlock.head {n : ℕ} (F : OddFlock n) : Composition n := F.1

/-- The tail composition of an odd flock `F : OddFlock n`. -/
@[expose] def OddFlock.tail {n : ℕ} (F : OddFlock n) : Composition n := oddToTail F.head

/-- The refinement interval `[F.head, F.tail]` of compositions belonging to `F : OddFlock n`. -/
def OddFlock.carrier {n : ℕ} (F : OddFlock n) : Finset (Composition n) :=
  compositionInterval F.head F.tail

/-- Unfolding lemma for `OddFlock.head`. -/
@[simp, grind =] theorem OddFlock.head_def {n : ℕ} (F : OddFlock n) : F.head = F.1 := by rfl

/-- Unfolding lemma for `OddFlock.tail`. -/
theorem OddFlock.tail_def {n : ℕ} (F : OddFlock n) : F.tail = oddToTail F.head := by rfl

/-- Unfolding lemma for `OddFlock.carrier`. -/
theorem OddFlock.carrier_def {n : ℕ} (F : OddFlock n) :
    F.carrier = compositionInterval F.head F.tail := by rfl

/-- Membership in `F.carrier` holds iff `F.head ≼ P` and `P ≼ F.tail`. -/
@[simp, grind =] theorem OddFlock.mem_carrier_iff {n : ℕ} {F : OddFlock n} {P : Composition n} :
    P ∈ F.carrier ↔ CompositionRefines F.head P ∧ CompositionRefines P F.tail :=
  mem_compositionInterval_iff

/-- `F.head` satisfies `IsOddFlockHead`. -/
theorem OddFlock.isOddFlockHead {n : ℕ} (F : OddFlock n) : IsOddFlockHead F.head := F.2

/-- `F.tail` satisfies `IsOddFlockTail`. -/
theorem OddFlock.isOddFlockTail {n : ℕ} (F : OddFlock n) : IsOddFlockTail F.tail :=
  isOddFlockTail_oddToTail F.isOddFlockHead.isOddType

/-- `oddToHead F.tail = F.head` for every `F : OddFlock n`. -/
@[simp] theorem OddFlock.oddToHead_tail {n : ℕ} (F : OddFlock n) :
    oddToHead F.tail = F.head := oddToHead_oddToTail_of_isOddFlockHead F.isOddFlockHead

/-- `F.head` precedes `F.tail`. -/
theorem OddFlock.head_refines_tail {n : ℕ} (F : OddFlock n) :
    CompositionRefines F.head F.tail := compositionRefines_oddToTail F.head

/-- `F.head` belongs to `F.carrier`. -/
theorem OddFlock.head_mem_carrier {n : ℕ} (F : OddFlock n) : F.head ∈ F.carrier :=
  OddFlock.mem_carrier_iff.mpr ⟨compositionRefines_refl _, F.head_refines_tail⟩

/-- `F.tail` belongs to `F.carrier`. -/
theorem OddFlock.tail_mem_carrier {n : ℕ} (F : OddFlock n) : F.tail ∈ F.carrier :=
  OddFlock.mem_carrier_iff.mpr ⟨F.head_refines_tail, compositionRefines_refl _⟩

/-- `oddPartCount F.tail = oddPartCount F.head`. -/
@[simp] theorem OddFlock.oddPartCount_tail {n : ℕ} (F : OddFlock n) :
    oddPartCount F.tail = oddPartCount F.head :=
  oddPartCount_oddToTail_of_isOddType F.isOddFlockHead.isOddType

/-- `orbitHalfDim F.tail = orbitHalfDim F.head`. -/
@[simp] theorem OddFlock.orbitHalfDim_tail {n : ℕ} (F : OddFlock n) :
    orbitHalfDim F.tail = orbitHalfDim F.head := by
  rw [orbitHalfDim_def, orbitHalfDim_def, F.oddPartCount_tail]

/-- Equivalence between `OddFlock n` and odd-flock tails `{T // IsOddFlockTail T}`. -/
def oddFlockTailEquiv (n : ℕ) : OddFlock n ≃ {T : Composition n // IsOddFlockTail T} where
  toFun F := ⟨F.tail, F.isOddFlockTail⟩
  invFun T := ⟨oddToHead T.1, isOddFlockHead_oddToHead T.2.isOddType⟩
  left_inv F := OddFlock.ext F.oddToHead_tail
  right_inv T := Subtype.ext <| by
    change oddToTail (oddToHead T.1) = T.1
    rw [oddToTail_oddToHead_of_isOddType T.2.isOddType, oddToTail_eq_self_of_isOddFlockTail T.2]

/-- Applying `oddFlockTailEquiv` returns `F.tail`. -/
@[simp, grind =] theorem oddFlockTailEquiv_apply_coe {n : ℕ} (F : OddFlock n) :
    ((oddFlockTailEquiv n F) : Composition n) = F.tail := by rfl

/-- Dotted boundaries of an odd flock: `F.tail.boundary r.castSucc` belongs to `F.head.boundaries`
if and only if `F.tail.blocksFun r ≠ 2`. -/
theorem OddFlock.tail_boundary_castSucc_mem_head_iff {n : ℕ} (F : OddFlock n)
    (r : Fin F.tail.length) :
    F.tail.boundary r.castSucc ∈ F.head.boundaries ↔ F.tail.blocksFun r ≠ 2 := by
  obtain ⟨hG, hsum, hflat⟩ := oddTailSubdivision_props F.head
  have hflat' : (oddTailSubdivision F.head.blocks).flatten = F.tail.blocks := hflat
  have hne : ∀ u ∈ oddTailSubdivision F.head.blocks, u ≠ [] := fun u hu ↦ (hG u hu).1
  obtain ⟨k, hk, j, hj, hr_eq⟩ := exists_subdivision_coords r.1 (by rw [hflat']; exact r.2)
  have hr_fin : r = ⟨(oddTailSubdivision F.head.blocks |>.take k).flatten.length + j,
      subdivision_index_lt hflat' hk hj⟩ := Fin.ext hr_eq
  obtain ⟨hget, hbd_iff⟩ := subdivision_get_and_boundary hne hsum hflat' hk hj
  rw [← hr_fin] at hget hbd_iff; rw [hbd_iff]
  constructor
  · rintro rfl
    let u := (oddTailSubdivision F.head.blocks)[k]
    have hmem : u ∈ oddTailSubdivision F.head.blocks := List.getElem_mem hk
    simp only [oddTailSubdivision, List.mem_append] at hmem
    have hhd_odd : Odd (u[0]'hj) := by
      rcases hmem with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨x, hx, heq⟩
        rw [list_takeWhile_beq_one] at hx
        have hxeq := List.eq_of_mem_replicate hx
        have hu1 : u[0]'hj = x := by simp [← heq]
        rw [hu1, hxeq]; exact odd_one
      · cases hd : F.head.blocks.dropWhile (· == 1) with
        | nil => rw [hd] at h2; simp at h2
        | cons b bs =>
          rw [hd, List.mem_cons] at h2
          rcases h2 with heq | hm
          · have hob : Odd b := F.isOddFlockHead b (by
              rw [← List.takeWhile_append_dropWhile (p := (· == 1)) (l := F.head.blocks), hd]; simp)
            have hu3 : u[0]'hj = 3 := by simp [heq, oddFirstTailBlock, hob]
            rw [hu3]; decide
          · rcases List.mem_map.mp hm with ⟨x, hx, heq⟩
            have hox : Odd x := F.isOddFlockHead x (by
              rw [← List.takeWhile_append_dropWhile (p := (· == 1)) (l := F.head.blocks), hd]
              exact List.mem_append_right _ (List.mem_cons_of_mem _ hx))
            have hu1 : u[0]'hj = 1 := by
              simp [← heq, evenTailBlock_def, Nat.not_even_iff_odd.mpr hox]
            rw [hu1]; exact odd_one
    rw [hget]; intro h2; change u[0]'hj = 2 at h2; rw [h2] at hhd_odd
    exact absurd hhd_odd (by decide)
  · intro hne2; by_contra hj_ne
    have h2 : F.tail.blocksFun r = 2 := by
      rw [hget]; exact (hG _ (List.getElem_mem hk)).2 _ (getElem_mem_tail hj hj_ne)
    exact hne2 h2

/-- Every composition `P ∈ F.carrier` has `oddPartCount P = oddPartCount F.head`. -/
theorem OddFlock.oddPartCount_eq_of_mem_carrier {n : ℕ} {F : OddFlock n} {P : Composition n}
    (hP : P ∈ F.carrier) : oddPartCount P = oddPartCount F.head :=
  oddPartCount_eq_on_interval F.oddPartCount_tail.symm hP

/-- Every composition `P ∈ F.carrier` has `orbitHalfDim P = orbitHalfDim F.head`. -/
theorem OddFlock.orbitHalfDim_eq_of_mem_carrier {n : ℕ} {F : OddFlock n} {P : Composition n}
    (hP : P ∈ F.carrier) : orbitHalfDim P = orbitHalfDim F.head :=
  orbitHalfDim_eq_on_interval F.oddPartCount_tail.symm hP

/-- Every composition `P ∈ F.carrier` satisfies `oddToTail P = F.tail` and `IsOddType P`. -/
theorem OddFlock.oddToTail_eq_and_isOddType_of_mem_carrier {n : ℕ} {F : OddFlock n}
    {P : Composition n} (hP : P ∈ F.carrier) :
    oddToTail P = F.tail ∧ IsOddType P := by
  obtain ⟨hHP, hPT⟩ := OddFlock.mem_carrier_iff.mp hP
  have hHP_bd := compositionRefines_iff_boundaries_subset.mp hHP
  rcases (isOddFlockTail_iff F.tail).mp F.isOddFlockTail with hT_ones | ⟨_, a, rest, hT_blk, hrest⟩
  · have hH_ones : F.head = Composition.ones n := by
      rw [← F.oddToHead_tail, hT_ones,
        oddToHead_eq_self_of_isOddFlockHead (isOddFlockHead_ones n)]
    rw [hH_ones] at hHP
    have hP_ones := compositionRefines_antisymm (compositionRefines_ones P) hHP
    rw [hP_ones, hT_ones]
    exact ⟨oddToTail_eq_self_of_isOddFlockTail (isOddFlockTail_ones n), isOddType_ones n⟩
  · obtain ⟨U, hU_sum, hU_flat⟩ := compositionRefines_iff_exists_blocks_subdivision.mp hPT
    have hU_ne : ∀ u ∈ U, u ≠ [] := fun u hu hnil ↦ by
      have h0 : (0 : ℕ) ∈ P.blocks := hU_sum ▸ List.mem_map.mpr ⟨u, hu, by simp [hnil]⟩
      exact absurd (P.blocks_pos h0) (by omega)
    have hU_tail_two : ∀ u ∈ U, ∀ z ∈ u.tail, z = 2 := fun u hu ↦ by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
      exact subdivision_tail_eq_two hHP_bd hU_ne hU_sum hU_flat
        (fun r hnot ↦ not_not.mp ((F.tail_boundary_castSucc_mem_head_iff r).not.mp hnot)) hk
    obtain ⟨b, bs, hrun, _, _, hb3⟩ := mergeOddRun_spec 3 rest
    have hH_blk : F.head.blocks = List.replicate a 1 ++ b :: bs := by
      rw [← F.oddToHead_tail]; change oddHeadBlocks F.tail.blocks = _
      rw [hT_blk, oddHeadBlocks_replicate_one_cons a 3 rest (by decide), hrun]
    obtain ⟨L, hL_sum, hL_flat⟩ := compositionRefines_iff_exists_blocks_subdivision.mp hHP
    have hL_pos : ∀ v ∈ L, ∀ x ∈ v, 0 < x := fun v hv x hx ↦
      P.blocks_pos (hL_flat ▸ List.mem_flatten.mpr ⟨v, hv, hx⟩)
    obtain ⟨hL₂_sum, hL₂_flat⟩ :=
      drop_sublists_of_replicate_one a L (b :: bs) hL_pos (hL_sum.trans hH_blk)
    rcases hL₂_fl : (L.drop a).flatten with _ | ⟨c, cs⟩
    · have hs := congrArg List.sum hL₂_sum; rw [← List.sum_flatten, hL₂_fl] at hs; simp at hs; omega
    · have hP_blk : P.blocks = List.replicate a 1 ++ c :: cs := by rw [← hL_flat, hL₂_flat, hL₂_fl]
      have hU_pos : ∀ u ∈ U, ∀ x ∈ u, 0 < x := fun u hu x hx ↦
        F.tail.blocks_pos (hU_flat ▸ List.mem_flatten.mpr ⟨u, hu, hx⟩)
      let U₂ := U.drop a
      obtain ⟨hU₂_sum, hU_fl⟩ :=
        drop_sublists_of_replicate_one a U (c :: cs) hU_pos (hU_sum.trans hP_blk)
      change U₂.map List.sum = c :: cs at hU₂_sum
      have hU₂_flat : U₂.flatten = 3 :: rest :=
        List.append_cancel_left (hU_fl.symm.trans (hU_flat.trans hT_blk))
      rcases hU₂_eq : U₂ with _ | ⟨u₀, us⟩
      · rw [hU₂_eq] at hU₂_sum; simp at hU₂_sum
      · rw [hU₂_eq, List.map_cons, List.cons.injEq] at hU₂_sum
        rcases hU₂_sum with ⟨hu₀_sum, hus_sum⟩
        have hu₀_mem : u₀ ∈ U := List.mem_of_mem_drop (hU₂_eq ▸ List.mem_cons_self)
        rcases hu₀_cons : u₀ with _ | ⟨x₀, xs₀⟩
        · exact absurd hu₀_cons (hU_ne u₀ hu₀_mem)
        · rw [hU₂_eq, hu₀_cons, List.flatten_cons, List.cons_append, List.cons.injEq] at hU₂_flat
          rcases hU₂_flat with ⟨rfl, hrest_eq⟩
          obtain ⟨d₀, hxs₀⟩ : ∃ d₀, xs₀ = List.replicate d₀ 2 :=
            ⟨xs₀.length, eq_replicate_two_of_forall_eq_two (by
              have := hU_tail_two u₀ hu₀_mem; simpa [hu₀_cons] using this)⟩
          have hc_eq : c = 3 + 2 * d₀ := by
            rw [← hu₀_sum, hu₀_cons, hxs₀, List.sum_cons, List.sum_replicate, smul_eq_mul]; omega
          have hoc : Odd c := ⟨d₀ + 1, by omega⟩
          have hP_odd : IsOddType P := by
            rw [isOddType_def, list_find_bne_one_eq_dropWhile, hP_blk,
              dropWhile_replicate_one_append, List.dropWhile_cons,
              beq_false_of_ne (show c ≠ 1 by omega)]
            exact hoc
          have hus_tail : evenTailBlocks cs = us.flatten := by
            change (cs.map evenTailBlock).flatten = us.flatten
            rw [← hus_sum, List.map_map]; congr 1
            refine List.ext_getElem (by simp) fun k _ hk₂ ↦ ?_
            simp only [List.getElem_map, Function.comp_apply]
            have hvk_U : us[k] ∈ U :=
              List.mem_of_mem_drop (hU₂_eq ▸ List.mem_cons_of_mem _ (List.getElem_mem hk₂))
            have hhd : ∀ q ∈ us[k].head?, q = 1 ∨ q = 2 := by
              intro q hq; rcases hgk : us[k] with _ | ⟨q0, qs⟩
              · exact absurd hgk (hU_ne _ hvk_U)
              · rw [hgk, List.head?_cons, Option.mem_def, Option.some.injEq] at hq; rw [← hq]
                refine hrest q0 (hrest_eq ▸ List.mem_append_right _ ?_)
                exact List.mem_flatten.mpr ⟨us[k], List.getElem_mem hk₂, hgk ▸ List.mem_cons_self⟩
            exact evenTailBlock_sum_of_head_ones_twos (hU_ne _ hvk_U) hhd (hU_tail_two _ hvk_U)
          refine ⟨?_, hP_odd⟩
          ext1; change oddTailBlocks P.blocks = F.tail.blocks
          have htw : (List.replicate a 1 ++ c :: cs).takeWhile (· == 1) = List.replicate a 1 := by
            rw [takeWhile_replicate_one_append]; simp [beq_false_of_ne (show c ≠ 1 by omega)]
          have hdw : (List.replicate a 1 ++ c :: cs).dropWhile (· == 1) = c :: cs := by
            rw [dropWhile_replicate_one_append, List.dropWhile_cons]
            simp [beq_false_of_ne (show c ≠ 1 by omega)]
          rw [hP_blk, oddTailBlocks, htw, hdw]; dsimp only
          rw [oddFirstTailBlock, ite_eq_left_iff.mpr fun hno ↦ absurd hoc hno,
            show (c - 3) / 2 = d₀ by omega, ← hxs₀, hus_tail, List.cons_append, hrest_eq, hT_blk]

/-- Every composition `P ∈ F.carrier` has odd type. -/
theorem OddFlock.isOddType_of_mem_carrier {n : ℕ} {F : OddFlock n} {P : Composition n}
    (hP : P ∈ F.carrier) : IsOddType P :=
  (OddFlock.oddToTail_eq_and_isOddType_of_mem_carrier hP).2

/-- Every composition `P ∈ F.carrier` has `oddToTail P = F.tail`. -/
theorem OddFlock.oddToTail_eq_of_mem_carrier {n : ℕ} {F : OddFlock n} {P : Composition n}
    (hP : P ∈ F.carrier) : oddToTail P = F.tail :=
  (OddFlock.oddToTail_eq_and_isOddType_of_mem_carrier hP).1

/-- Every composition `P ∈ F.carrier` has `oddToHead P = F.head`. -/
theorem OddFlock.oddToHead_eq_of_mem_carrier {n : ℕ} {F : OddFlock n} {P : Composition n}
    (hP : P ∈ F.carrier) : oddToHead P = F.head := by
  have h1 := OddFlock.oddToTail_eq_of_mem_carrier hP
  have hPo := OddFlock.isOddType_of_mem_carrier hP
  have hH := isOddFlockHead_oddToHead hPo
  rw [← oddToHead_oddToTail_of_isOddFlockHead hH, oddToTail_oddToHead_of_isOddType hPo,
    h1, F.oddToHead_tail]

/-- Partition of odd-type compositions into odd flocks: `P` has odd type if and only if `P` belongs
to `F.carrier` for a unique `F : OddFlock n`. -/
theorem existsUnique_oddFlock_of_isOddType {n : ℕ} (P : Composition n) :
    IsOddType P ↔ ∃! F : OddFlock n, P ∈ F.carrier := by
  constructor
  · intro hP
    let F : OddFlock n := ⟨oddToHead P, isOddFlockHead_oddToHead hP⟩
    have hF_tail : F.tail = oddToTail P := oddToTail_oddToHead_of_isOddType hP
    refine ⟨F, OddFlock.mem_carrier_iff.mpr
      ⟨oddToHead_compositionRefines P, hF_tail ▸ compositionRefines_oddToTail P⟩,
      fun F' hF' ↦ OddFlock.ext (by
        have := OddFlock.oddToHead_eq_of_mem_carrier hF'
        exact this.symm)⟩
  · rintro ⟨_, hF, _⟩; exact OddFlock.isOddType_of_mem_carrier hF

/-- For `1 ≤ n`, the number of odd-type flocks of `n` equals `Nat.fib n`. -/
theorem card_oddFlock {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (OddFlock n) = Nat.fib n := by
  change Fintype.card {H : Composition n // IsOddFlockHead H} = Nat.fib n
  rw [Fintype.card_subtype]; exact card_composition_odd_parts hn

/-- For an odd flock `F : OddFlock n`, `F.head.length = n - 2 * orbitHalfDim F.head`. -/
theorem OddFlock.head_length {n : ℕ} (F : OddFlock n) :
    F.head.length = n - 2 * orbitHalfDim F.head := by
  have hev0 : evenPartCount F.head = 0 := by
    rw [evenPartCount_def, List.countP_eq_zero]
    intro x hx; simp [Nat.not_even_iff_odd.mpr (F.isOddFlockHead x hx)]
  have := evenPartCount_add_oddPartCount F.head
  have := two_mul_orbitHalfDim F.head; have := oddPartCount_le F.head; omega

/-- If `orbitHalfDim F.head = 0`, then `F.head = Composition.ones n`, `F.tail = Composition.ones
n`, and `F.carrier = {Composition.ones n}`. -/
theorem OddFlock.eq_ones_of_orbitHalfDim_eq_zero {n : ℕ} (F : OddFlock n)
    (hk : orbitHalfDim F.head = 0) :
    F.head = Composition.ones n ∧ F.tail = Composition.ones n ∧
      F.carrier = {Composition.ones n} := by
  have hH : F.head = Composition.ones n :=
    Composition.eq_ones_iff_length.mpr (by rw [F.head_length, hk]; omega)
  have hT : F.tail = Composition.ones n := by
    rw [OddFlock.tail_def, hH, oddToTail_eq_self_of_isOddFlockTail (isOddFlockTail_ones n)]
  refine ⟨hH, hT, ?_⟩; ext P; rw [OddFlock.mem_carrier_iff, hH, hT, Finset.mem_singleton]
  exact ⟨fun h ↦ compositionRefines_antisymm h.2 h.1,
    fun h ↦ h ▸ ⟨compositionRefines_refl _, compositionRefines_refl _⟩⟩

/-- For `1 ≤ orbitHalfDim F.head`, `F.tail.length - F.head.length = orbitHalfDim F.head - 1`. -/
theorem OddFlock.tail_length_sub_head_length {n : ℕ} (F : OddFlock n)
    (hk : 1 ≤ orbitHalfDim F.head) : F.tail.length - F.head.length = orbitHalfDim F.head - 1 := by
  have hne : F.tail ≠ Composition.ones n := fun hT ↦ by
    have : orbitHalfDim F.tail = 0 := by rw [hT, orbitHalfDim_ones]
    rw [F.orbitHalfDim_tail] at this; omega
  rcases (isOddFlockTail_iff F.tail).mp F.isOddFlockTail with h1 | ⟨_, a, rest, hblk, hrest⟩
  · exact absurd h1 hne
  · have hs := F.tail.blocks_sum; rw [hblk] at hs
    have ha_ev : (List.replicate a 1).countP (fun x ↦ decide (Even x)) = 0 :=
      List.countP_eq_zero.mpr fun x hx ↦ by rw [List.eq_of_mem_replicate hx]; decide
    have ha_od : (List.replicate a 1).countP (fun x ↦ decide (Odd x)) = a := by
      rw [List.countP_eq_length.mpr fun x hx ↦ by simp [List.eq_of_mem_replicate hx]]; simp
    have hsum_T : 2 * evenPartCount F.tail + oddPartCount F.tail + 2 = n := by
      rw [evenPartCount_def, oddPartCount_def, hblk]
      have hne3 : ¬ Even 3 := by decide
      have ho3 : Odd 3 := by decide
      have hr := list_two_mul_even_add_odd_of_ones_twos hrest
      simp only [List.countP_append, List.countP_cons, ha_ev, ha_od, hne3, decide_false,
        Bool.false_eq_true, ↓reduceIte, ho3, decide_true]
      simp only [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one, List.sum_cons] at hs
      omega
    have := evenPartCount_add_oddPartCount F.tail; have := F.head_length
    have := F.oddPartCount_tail
    have := two_mul_orbitHalfDim F.head; have := oddPartCount_le F.head; omega

/-- Cardinality `F.carrier.card = 2 ^ (orbitHalfDim F.head - 1)` for every `F : OddFlock n`. -/
@[simp] theorem OddFlock.card_carrier {n : ℕ} (F : OddFlock n) :
    F.carrier.card = 2 ^ (orbitHalfDim F.head - 1) := by
  by_cases hk : orbitHalfDim F.head = 0
  · rw [(F.eq_ones_of_orbitHalfDim_eq_zero hk).2.2, Finset.card_singleton, hk]; rfl
  · rw [OddFlock.carrier_def, card_compositionInterval F.head_refines_tail,
      F.tail_length_sub_head_length (by omega)]

/-! ### Combined Flocks and Weighted Partition Counts -/

/-- A flock of ordered partitions of `n`, either of even type or of odd type. -/
@[expose] def Flock (n : ℕ) : Type := EvenFlock n ⊕ OddFlock n

/-- Decidable equality on `Flock n`. -/
instance instDecidableEqFlock (n : ℕ) : DecidableEq (Flock n) :=
  inferInstanceAs (DecidableEq (EvenFlock n ⊕ OddFlock n))

/-- Finite-type instance on `Flock n`. -/
instance instFintypeFlock (n : ℕ) : Fintype (Flock n) :=
  inferInstanceAs (Fintype (EvenFlock n ⊕ OddFlock n))

/-- Head composition of `F : Flock n`. -/
def Flock.head {n : ℕ} : Flock n → Composition n
  | Sum.inl F => F.head
  | Sum.inr F => F.head

/-- Tail composition of `F : Flock n`. -/
def Flock.tail {n : ℕ} : Flock n → Composition n
  | Sum.inl F => F.tail
  | Sum.inr F => F.tail

/-- Carrier interval `[F.head, F.tail]` of `F : Flock n`. -/
def Flock.carrier {n : ℕ} : Flock n → Finset (Composition n)
  | Sum.inl F => F.carrier
  | Sum.inr F => F.carrier

/-- Simp lemma for `Flock.head` on `Sum.inl`. -/
@[simp, grind =] theorem Flock.head_inl {n : ℕ} (F : EvenFlock n) :
    Flock.head (Sum.inl F) = F.head := by rfl

/-- Simp lemma for `Flock.head` on `Sum.inr`. -/
@[simp, grind =] theorem Flock.head_inr {n : ℕ} (F : OddFlock n) :
    Flock.head (Sum.inr F) = F.head := by rfl

/-- Simp lemma for `Flock.tail` on `Sum.inl`. -/
@[simp, grind =] theorem Flock.tail_inl {n : ℕ} (F : EvenFlock n) :
    Flock.tail (Sum.inl F) = F.tail := by rfl

/-- Simp lemma for `Flock.tail` on `Sum.inr`. -/
@[simp, grind =] theorem Flock.tail_inr {n : ℕ} (F : OddFlock n) :
    Flock.tail (Sum.inr F) = F.tail := by rfl

/-- Simp lemma for `Flock.carrier` on `Sum.inl`. -/
@[simp, grind =] theorem Flock.carrier_inl {n : ℕ} (F : EvenFlock n) :
    Flock.carrier (Sum.inl F) = F.carrier := by rfl

/-- Simp lemma for `Flock.carrier` on `Sum.inr`. -/
@[simp, grind =] theorem Flock.carrier_inr {n : ℕ} (F : OddFlock n) :
    Flock.carrier (Sum.inr F) = F.carrier := by rfl

/-- Membership in `F.carrier` holds iff `F.head ≼ P` and `P ≼ F.tail`. -/
theorem Flock.mem_carrier_iff {n : ℕ} {F : Flock n} {P : Composition n} :
    P ∈ F.carrier ↔ CompositionRefines F.head P ∧ CompositionRefines P F.tail := by
  rcases F with F | F <;> simp

/-- For `1 ≤ n`, the total number of flocks of `n` equals `Nat.fib (n + 2)`. -/
theorem card_flock {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (Flock n) = Nat.fib (n + 2) := by
  change Fintype.card (EvenFlock n ⊕ OddFlock n) = Nat.fib (n + 2)
  rw [Fintype.card_sum, card_evenFlock hn, card_oddFlock hn, Nat.add_comm, ← Nat.fib_add_two]

/-- Every composition `P ≠ Composition.ones n` belongs to `F.carrier` for a unique `F : Flock n`. -/
theorem existsUnique_flock_of_ne_ones {n : ℕ} {P : Composition n}
    (hP : P ≠ Composition.ones n) : ∃! F : Flock n, P ∈ F.carrier := by
  have hnot_both : ¬ (IsEvenType P ∧ IsOddType P) := by
    rw [isEvenType_and_isOddType_iff]; exact hP
  rcases isEvenType_or_isOddType P with hev | hod
  · have hno_odd : ¬ IsOddType P := fun ho ↦ hnot_both ⟨hev, ho⟩
    obtain ⟨F₀, hF₀, huniq⟩ := (existsUnique_evenFlock_of_isEvenType P).mp hev
    refine ⟨Sum.inl F₀, hF₀, fun F hF ↦ ?_⟩
    rcases F with F₁ | F₂
    · exact congrArg Sum.inl (huniq F₁ hF)
    · exact absurd (OddFlock.isOddType_of_mem_carrier hF) hno_odd
  · have hno_even : ¬ IsEvenType P := fun he ↦ hnot_both ⟨he, hod⟩
    obtain ⟨F₀, hF₀, huniq⟩ := (existsUnique_oddFlock_of_isOddType P).mp hod
    refine ⟨Sum.inr F₀, hF₀, fun F hF ↦ ?_⟩
    rcases F with F₁ | F₂
    · exact absurd (EvenFlock.isEvenType_of_mem_carrier hF) hno_even
    · exact congrArg Sum.inr (huniq F₂ hF)

/-- `Composition.ones n` belongs to `F.carrier` for precisely two distinct flocks: the trivial even
flock `Sum.inl ⟨Composition.ones n, _⟩` and the trivial odd flock `Sum.inr ⟨Composition.ones n,
_⟩`. -/
theorem mem_flock_carrier_ones_iff {n : ℕ} (F : Flock n) :
    Composition.ones n ∈ F.carrier ↔
      F = Sum.inl ⟨Composition.ones n, isEvenFlockTail_ones n⟩ ∨
        F = Sum.inr ⟨Composition.ones n, isOddFlockHead_ones n⟩ := by
  rcases F with F | F
  · simp only [Flock.carrier_inl, reduceCtorEq, or_false]
    constructor
    · intro hmem
      have heq := EvenFlock.evenToTail_eq_of_mem_carrier hmem
      rw [evenToTail_eq_self_of_isEvenFlockTail (isEvenFlockTail_ones n)] at heq
      exact congrArg Sum.inl (Subtype.ext heq.symm)
    · intro h; injection h with hF; rw [hF]; exact EvenFlock.tail_mem_carrier _
  · simp only [Flock.carrier_inr, reduceCtorEq, false_or]
    constructor
    · intro hmem
      have heq := OddFlock.oddToHead_eq_of_mem_carrier hmem
      rw [oddToHead_eq_self_of_isOddFlockHead (isOddFlockHead_ones n)] at heq
      exact congrArg Sum.inr (Subtype.ext heq.symm)
    · intro h; injection h with hF; rw [hF]; exact OddFlock.head_mem_carrier _

/-- Sum of carrier sizes over all even flocks equals `qEven n`. -/
theorem sum_evenFlock_card_carrier (n : ℕ) :
    (∑ F : EvenFlock n, F.carrier.card) = qEven n := by
  rw [qEven_def]
  have hbi : Finset.univ.filter (IsEvenType (n := n)) =
      Finset.univ.biUnion EvenFlock.carrier := by
    ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun hP ↦ let ⟨F, hF, _⟩ := (existsUnique_evenFlock_of_isEvenType P).mp hP; ⟨F, hF⟩,
      fun ⟨_, hF⟩ ↦ EvenFlock.isEvenType_of_mem_carrier hF⟩
  rw [hbi, Finset.card_biUnion]
  intro F₁ _ F₂ _ hne; change Disjoint _ _
  rw [Finset.disjoint_left]; intro P h₁ h₂
  have hev := EvenFlock.isEvenType_of_mem_carrier h₁
  obtain ⟨_, _, huniq⟩ := (existsUnique_evenFlock_of_isEvenType P).mp hev
  exact hne ((huniq F₁ h₁).trans (huniq F₂ h₂).symm)

/-- Sum of carrier sizes over all odd flocks equals `qOdd n`. -/
theorem sum_oddFlock_card_carrier (n : ℕ) :
    (∑ F : OddFlock n, F.carrier.card) = qOdd n := by
  rw [qOdd_def]
  have hbi : Finset.univ.filter (IsOddType (n := n)) =
      Finset.univ.biUnion OddFlock.carrier := by
    ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun hP ↦ let ⟨F, hF, _⟩ := (existsUnique_oddFlock_of_isOddType P).mp hP; ⟨F, hF⟩,
      fun ⟨_, hF⟩ ↦ OddFlock.isOddType_of_mem_carrier hF⟩
  rw [hbi, Finset.card_biUnion]
  intro F₁ _ F₂ _ hne; change Disjoint _ _
  rw [Finset.disjoint_left]; intro P h₁ h₂
  have hod := OddFlock.isOddType_of_mem_carrier h₁
  obtain ⟨_, _, huniq⟩ := (existsUnique_oddFlock_of_isOddType P).mp hod
  exact hne ((huniq F₁ h₁).trans (huniq F₂ h₂).symm)

/-- For `1 ≤ n`, the sum of carrier sizes over all `F : Flock n` equals `2 ^ (n - 1) + 1`
(accounting for the double membership of `Composition.ones n`). -/
theorem sum_flock_card_carrier {n : ℕ} (hn : 1 ≤ n) :
    (∑ F : Flock n, F.carrier.card) = 2 ^ (n - 1) + 1 := by
  change (∑ F : EvenFlock n ⊕ OddFlock n, (Flock.carrier F).card) = 2 ^ (n - 1) + 1
  rw [Fintype.sum_sum_type]
  simp only [Flock.carrier_inl, Flock.carrier_inr, sum_evenFlock_card_carrier,
    sum_oddFlock_card_carrier, qEven_add_qOdd hn]

end Papers.arxiv_2507_03769
