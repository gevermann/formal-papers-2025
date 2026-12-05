module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Vanderkam, "A Computational Proof of
   the Highest-Scoring Boggle Board", arXiv:2507.02117, https://arxiv.org/abs/2507.02117.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Dist
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Boggle Boards, Score Functions, Trie DFS, and Grid Symmetries

This module formalizes the foundational definitions and properties of Boggle boards from
Dan Vanderkam, *"A Computational Proof of the Highest-Scoring Boggle Board"* (`arXiv:2507.02117`):

- The `M × N` Boggle adjacency graph (`boggleGrid`, king's graph with 8-directional adjacency)
  and row-major cell numbering (`rowMajorEquiv`, Table 2).
- Valid simple paths (`IsValidPath`) and their equivalence with Mathlib's `SimpleGraph.Walk.IsPath`,
  together with a computable finite enumeration `validPaths`.
- Boards, board classes `C(L_1, ..., L_{mn})`, single-cell splitting, and alphabet bucket
  partitions (including the 2-, 3-, and 4-bucket partitions of the 26-letter alphabet).
- The three Boggle scoring functions: `boggleScore` (`S(B)`), `dedupMultiboggleScore` (`D(B)`),
  and `multiboggleScore` (`M(B)`), together with the inequality chain `S(B) ≤ D(B) ≤ M(B)` and
  equality `S(B) = D(B) = M(B)` when `B` has no repeated letters.
- The standard Boggle, word-count, and powers-of-two scoring schedules (`standardBoggleScore`,
  `wordCountScore`, `powersOfTwoScore`) and `Qu` tile length (`tileLength`).
- Prefix trees (`Trie`) and the computable depth-first Boggle scorer (`scoreDFS`, Listing 0),
  proved equal to `boggleScore`.
- Graph automorphism invariance of `S`, `D`, and `M`, instantiated with the rectangular (`D_2`)
  and square (`D_4`) symmetries of `boggleGrid`.
-/

public section

namespace Papers.arxiv_2507_02117

/-! ### Boggle Grid Graph and Row-Major Indexing -/

/-- Two cells on an `m × n` grid are Boggle-adjacent if they are distinct and differ by at most
`1` in both row and column coordinates (8-directional / king's graph adjacency). -/
@[expose] def boggleAdj {m n : ℕ} (p q : Fin m × Fin n) : Prop :=
  p ≠ q ∧ Nat.dist p.1.val q.1.val ≤ 1 ∧ Nat.dist p.2.val q.2.val ≤ 1

instance instDecidableRelBoggleAdj {m n : ℕ} : DecidableRel (@boggleAdj m n) := fun p q => by
  unfold boggleAdj
  infer_instance

/-- The `m × n` Boggle board adjacency graph as a `SimpleGraph (Fin m × Fin n)`. -/
@[expose] def boggleGrid (m n : ℕ) : SimpleGraph (Fin m × Fin n) where
  Adj := boggleAdj
  symm := ⟨fun _ _ ⟨hne, hr, hc⟩ => ⟨hne.symm, Nat.dist_comm _ _ ▸ hr, Nat.dist_comm _ _ ▸ hc⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

instance instDecidableRelBoggleGridAdj {m n : ℕ} : DecidableRel (boggleGrid m n).Adj :=
  instDecidableRelBoggleAdj

/-- Row-major indexing `0, ..., m * n - 1` of cells on an `m × n` Boggle board (Table 2). -/
@[expose] def rowMajorEquiv (m n : ℕ) : Fin m × Fin n ≃ Fin (m * n) :=
  finProdFinEquiv

/-! ### Valid Simple Paths and Bridge to `SimpleGraph.Walk.IsPath` -/

/-- A valid Boggle path on a graph `G` is a nonempty duplicate-free list of cells in which
consecutive cells are adjacent in `G`. -/
@[expose] def IsValidPath {ι : Type*} (G : SimpleGraph ι) (p : List ι) : Prop :=
  p ≠ [] ∧ p.Nodup ∧ p.IsChain G.Adj

/-- Helper: extracting a `SimpleGraph.Walk` from a nonempty chain of adjacent vertices. -/
private theorem exists_walk_of_isChain {ι : Type*} {G : SimpleGraph ι} :
    ∀ {p : List ι}, p ≠ [] → p.IsChain G.Adj →
      ∃ (u v : ι) (w : G.Walk u v), w.support = p
  | [], hne, _ => absurd rfl hne
  | [u], _, _ => ⟨u, u, .nil, rfl⟩
  | u :: v :: rest, _, hchain => by
    rw [List.isChain_cons_cons] at hchain
    obtain ⟨u', w_end, w, hw⟩ := exists_walk_of_isChain (List.cons_ne_nil v rest) hchain.2
    have hu' : u' = v := by
      cases w with
      | nil => exact List.cons.inj hw |>.1
      | cons _ _ => exact List.cons.inj hw |>.1
    subst hu'
    exact ⟨u, w_end, .cons hchain.1 w, by rw [SimpleGraph.Walk.support_cons, hw]⟩

/-- Helper: the support of any `SimpleGraph.Walk` is a chain of adjacent vertices. -/
private theorem isChain_adj_support {ι : Type*} {G : SimpleGraph ι} {u v : ι}
    (w : G.Walk u v) : w.support.IsChain G.Adj := by
  induction w with
  | nil => simp
  | cons hadj w ih =>
    rw [SimpleGraph.Walk.support_cons]
    cases w with
    | nil =>
      simp only [SimpleGraph.Walk.support_nil, List.isChain_cons_cons, List.isChain_singleton,
        and_true]
      exact hadj
    | cons h' w' =>
      rw [SimpleGraph.Walk.support_cons] at ih ⊢
      exact List.isChain_cons_cons.2 ⟨hadj, ih⟩

/-- Valid Boggle paths coincide exactly with supports of `SimpleGraph.Walk.IsPath` paths. -/
theorem isValidPath_iff_exists_walk_isPath {ι : Type*} {G : SimpleGraph ι} {p : List ι} :
    IsValidPath G p ↔ ∃ (u v : ι) (w : G.Walk u v), w.IsPath ∧ w.support = p := by
  constructor
  · rintro ⟨hne, hnodup, hchain⟩
    obtain ⟨u, v, w, hw⟩ := exists_walk_of_isChain hne hchain
    exact ⟨u, v, w, SimpleGraph.Walk.IsPath.mk' (hw ▸ hnodup), hw⟩
  · rintro ⟨_, _, w, hpath, rfl⟩
    exact ⟨SimpleGraph.Walk.support_ne_nil w, hpath.support_nodup, isChain_adj_support w⟩

/-- A graph automorphism preserves `IsValidPath`. -/
theorem isValidPath_map_iso {ι : Type*} {G : SimpleGraph ι} (σ : G ≃g G) {p : List ι} :
    IsValidPath G (p.map σ) ↔ IsValidPath G p := by
  unfold IsValidPath
  refine ⟨fun ⟨hne, hnodup, hchain⟩ => ?_, fun ⟨hne, hnodup, hchain⟩ => ?_⟩
  · refine ⟨by simpa using hne, hnodup.of_map _, ?_⟩
    rw [List.isChain_map] at hchain
    exact hchain.imp fun _ _ h => (σ.map_rel_iff).1 h
  · refine ⟨by simpa using hne, hnodup.map σ.injective, ?_⟩
    rw [List.isChain_map]
    exact hchain.imp fun _ _ h => (σ.map_rel_iff).2 h

/-- Computable `Finset` of all valid simple paths of length `k + 1` on a finite graph `G`. -/
@[expose] def validPathsOfLen {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph ι) [DecidableRel G.Adj] : ℕ → Finset (List ι)
  | 0 => Finset.univ.image fun u => [u]
  | k + 1 =>
    (validPathsOfLen G k).biUnion fun p =>
      match p with
      | [] => ∅
      | u :: _ => (Finset.univ.filter fun v => G.Adj v u ∧ v ∉ p).image fun v => v :: p

/-- Membership characterization for `validPathsOfLen`. -/
theorem mem_validPathsOfLen {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph ι) [DecidableRel G.Adj] :
    ∀ {k : ℕ} {p : List ι},
      p ∈ validPathsOfLen G k ↔ IsValidPath G p ∧ p.length = k + 1
  | 0, p => by
    simp only [validPathsOfLen, Finset.mem_image, Finset.mem_univ, true_and, IsValidPath]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨⟨List.cons_ne_nil _ _, List.nodup_singleton u, List.isChain_singleton u⟩, rfl⟩
    · rintro ⟨⟨hne, -, -⟩, hlen⟩
      cases p with
      | nil => exact absurd rfl hne
      | cons u rest =>
        cases rest with
        | nil => exact ⟨u, rfl⟩
        | cons _ _ => simp at hlen
  | k + 1, p => by
    simp only [validPathsOfLen, Finset.mem_biUnion]
    constructor
    · rintro ⟨q, hq, hp⟩
      rw [mem_validPathsOfLen] at hq
      cases q with
      | nil => simp at hp
      | cons u rest =>
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp with ⟨v, ⟨hadj, hvnot⟩, rfl⟩
        refine ⟨⟨List.cons_ne_nil _ _, List.nodup_cons.2 ⟨hvnot, hq.1.2.1⟩,
          List.isChain_cons_cons.2 ⟨hadj, hq.1.2.2⟩⟩, ?_⟩
        simp [hq.2]
    · rintro ⟨⟨hne, hnodup, hchain⟩, hlen⟩
      cases p with
      | nil => exact absurd rfl hne
      | cons v rest =>
        cases rest with
        | nil => simp at hlen
        | cons u tail =>
          rw [List.nodup_cons] at hnodup
          rw [List.isChain_cons_cons] at hchain
          refine ⟨u :: tail, (mem_validPathsOfLen G).2
            ⟨⟨List.cons_ne_nil _ _, hnodup.2, hchain.2⟩, by simpa using hlen⟩, ?_⟩
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨v, ⟨hchain.1, hnodup.1⟩, rfl⟩

/-- Computable `Finset` of all valid simple paths on a finite graph `G`. -/
@[expose] def validPaths {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph ι) [DecidableRel G.Adj] : Finset (List ι) :=
  (Finset.range (Fintype.card ι)).biUnion (validPathsOfLen G)

/-- `p ∈ validPaths G` holds if and only if `p` is a valid simple path on `G`. -/
theorem mem_validPaths {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph ι) [DecidableRel G.Adj] {p : List ι} :
    p ∈ validPaths G ↔ IsValidPath G p := by
  simp only [validPaths, Finset.mem_biUnion, Finset.mem_range, mem_validPathsOfLen]
  constructor
  · rintro ⟨_, _, hp, _⟩
    exact hp
  · intro hp
    have hpos : 0 < p.length := List.length_pos_iff.2 hp.1
    have hcard : p.length ≤ Fintype.card ι := by
      rw [← List.toFinset_card_of_nodup hp.2.1]
      exact Finset.card_le_univ _
    exact ⟨p.length - 1, by omega, hp, by omega⟩

/-! ### Boards, Board Classes, Cell Splitting, and Alphabet Buckets -/

/-- A Boggle board assigns a letter in `α` to each cell in `ι`. -/
abbrev Board (ι α : Type*) := ι → α

/-- A board class assigns a finite set of allowed letters `C i` to each cell `i`
(`C(L_1, ..., L_{mn}) = { B | ∀ i, B_i ∈ L_i }`). -/
abbrev BoardClass (ι α : Type*) := ι → Finset α

/-- Membership of a board `B` in a board class `C`: `B i ∈ C i` for every cell `i`. -/
@[expose] def boardMemClass {ι α : Type*} (B : Board ι α) (C : BoardClass ι α) : Prop :=
  ∀ i, B i ∈ C i

instance instDecidableBoardMemClass {ι α : Type*} [Fintype ι] [DecidableEq α]
    (B : Board ι α) (C : BoardClass ι α) : Decidable (boardMemClass B C) := by
  unfold boardMemClass
  infer_instance

/-- The finite set of all boards belonging to a board class `C`. -/
@[expose] def boardClassFinset {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (C : BoardClass ι α) : Finset (Board ι α) :=
  Fintype.piFinset C

/-- Membership in `boardClassFinset C` is equivalent to `boardMemClass B C`. -/
@[simp]
theorem mem_boardClassFinset {ι α : Type*} [Fintype ι] [DecidableEq ι]
    {B : Board ι α} {C : BoardClass ι α} :
    B ∈ boardClassFinset C ↔ boardMemClass B C :=
  Fintype.mem_piFinset

/-- The number of boards in a board class `C` is the product of the letter-set sizes per cell. -/
theorem card_boardClassFinset {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (C : BoardClass ι α) :
    (boardClassFinset C).card = ∏ i, (C i).card :=
  Fintype.card_piFinset C

/-- Splitting a board class `C` by fixing cell `k` to the singleton `{a}`. -/
@[expose] def splitCell {ι α : Type*} [DecidableEq ι]
    (C : BoardClass ι α) (k : ι) (a : α) : BoardClass ι α :=
  Function.update C k {a}

/-- Evaluation of `splitCell` at the split cell `k`. -/
@[simp]
theorem splitCell_self {ι α : Type*} [DecidableEq ι]
    (C : BoardClass ι α) (k : ι) (a : α) :
    splitCell C k a k = {a} := by
  simp [splitCell]

/-- Evaluation of `splitCell` at a cell `i ≠ k`. -/
@[simp]
theorem splitCell_of_ne {ι α : Type*} [DecidableEq ι]
    (C : BoardClass ι α) {k i : ι} (h : i ≠ k) (a : α) :
    splitCell C k a i = C i := by
  simp [splitCell, h]

/-- A board belongs to `splitCell C k a` iff `B k = a` and `B i ∈ C i` for all `i ≠ k`. -/
theorem boardMemClass_splitCell_iff {ι α : Type*} [DecidableEq ι]
    {B : Board ι α} {C : BoardClass ι α} {k : ι} {a : α} :
    boardMemClass B (splitCell C k a) ↔ B k = a ∧ ∀ i, i ≠ k → B i ∈ C i := by
  constructor
  · intro h
    refine ⟨Finset.mem_singleton.1 (by simpa using h k), fun i hi => ?_⟩
    simpa [splitCell_of_ne C hi a] using h i
  · rintro ⟨hk, hrest⟩ i
    by_cases hi : i = k
    · subst hi; simp [hk]
    · simp [splitCell_of_ne C hi a, hrest i hi]

/-- Splitting a board class on cell `k` partitions `C` over the letters `a ∈ C k`. -/
theorem boardMemClass_iff_exists_splitCell {ι α : Type*} [DecidableEq ι]
    (B : Board ι α) (C : BoardClass ι α) (k : ι) :
    boardMemClass B C ↔ ∃ a ∈ C k, boardMemClass B (splitCell C k a) := by
  constructor
  · intro h
    exact ⟨B k, h k, boardMemClass_splitCell_iff.2 ⟨rfl, fun i _ => h i⟩⟩
  · rintro ⟨a, ha, hsplit⟩ i
    rcases boardMemClass_splitCell_iff.1 hsplit with ⟨hk, hrest⟩
    by_cases hi : i = k
    · subst hi; rwa [hk]
    · exact hrest i hi

/-- Distinct letter choices in `splitCell` yield disjoint board classes. -/
theorem splitCell_disjoint {ι α : Type*} [DecidableEq ι]
    (C : BoardClass ι α) (k : ι) {a b : α} (hab : a ≠ b) (B : Board ι α) :
    ¬(boardMemClass B (splitCell C k a) ∧ boardMemClass B (splitCell C k b)) := by
  rintro ⟨ha, hb⟩
  have h1 := (boardMemClass_splitCell_iff.1 ha).1
  have h2 := (boardMemClass_splitCell_iff.1 hb).1
  exact hab (h1.symm.trans h2)

/-- If at each cell `i` a family `buckets i` covers `α`, then the product of bucket
board classes covers every board `B : Board ι α`. -/
theorem bucketClasses_cover {ι α : Type*}
    (buckets : ι → List (Finset α))
    (hcover : ∀ i (a : α), ∃ s ∈ buckets i, a ∈ s)
    (B : Board ι α) :
    ∃ C : BoardClass ι α, (∀ i, C i ∈ buckets i) ∧ boardMemClass B C := by
  choose f hf_mem hf_in using fun i => hcover i (B i)
  exact ⟨f, hf_mem, hf_in⟩

/-- The 26-letter Boggle alphabet (`0` = `'a'`, ..., `16` = `'q'` representing `"Qu"`, ...,
`25` = `'z'`). -/
abbrev BoggleLetter := Fin 26

/-- The `'q'` (`"Qu"`) tile in the 26-letter Boggle alphabet (index `16`). -/
@[expose] def qTile : BoggleLetter := ⟨16, by decide⟩

/-- The paper's `N = 2` alphabet partition `{aeiosuy, bcdfghjklmnpqrtvwxz}`. -/
@[expose] def letterBuckets2 : List (Finset BoggleLetter) :=
  [ {0, 4, 8, 14, 18, 20, 24},
    {1, 2, 3, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 19, 21, 22, 23, 25} ]

/-- The paper's `N = 3` alphabet partition `{aeijou, bcdfgmpqvwxz, hklnrsty}`. -/
@[expose] def letterBuckets3 : List (Finset BoggleLetter) :=
  [ {0, 4, 8, 9, 14, 20},
    {1, 2, 3, 5, 6, 12, 15, 16, 21, 22, 23, 25},
    {7, 10, 11, 13, 17, 18, 19, 24} ]

/-- The paper's `N = 4` alphabet partition `{aeiou, bdfgjqvwxz, lnrsy, chkmpt}`. -/
@[expose] def letterBuckets4 : List (Finset BoggleLetter) :=
  [ {0, 4, 8, 14, 20},
    {1, 3, 5, 6, 9, 16, 21, 22, 23, 25},
    {11, 13, 17, 18, 24},
    {2, 7, 10, 12, 15, 19} ]

/-- `letterBuckets2` is a pairwise disjoint cover of the 26-letter alphabet. -/
theorem letterBuckets2_isPartition :
    letterBuckets2.Pairwise Disjoint ∧ ∀ a : BoggleLetter, ∃ s ∈ letterBuckets2, a ∈ s := by
  decide

/-- `letterBuckets3` is a pairwise disjoint cover of the 26-letter alphabet. -/
theorem letterBuckets3_isPartition :
    letterBuckets3.Pairwise Disjoint ∧ ∀ a : BoggleLetter, ∃ s ∈ letterBuckets3, a ∈ s := by
  decide

/-- `letterBuckets4` is a pairwise disjoint cover of the 26-letter alphabet. -/
theorem letterBuckets4_isPartition :
    letterBuckets4.Pairwise Disjoint ∧ ∀ a : BoggleLetter, ∃ s ∈ letterBuckets4, a ∈ s := by
  decide

/-! ### Scoring Schedules (`SCORES`) -/

/-- Standard Boggle point schedule by word length:
`0–2 → 0`, `3–4 → 1`, `5 → 2`, `6 → 3`, `7 → 5`, `8+ → 11`. -/
@[expose] def standardBoggleScore : ℕ → ℕ
  | 0 | 1 | 2 => 0
  | 3 | 4 => 1
  | 5 => 2
  | 6 => 3
  | 7 => 5
  | _ => 11

/-- Word-count maximization schedule: every dictionary word of length at least `3` scores `1`
(Section "Extension to maximizing word count"). -/
@[expose] def wordCountScore (len : ℕ) : ℕ :=
  if len < 3 then 0 else 1

/-- Powers-of-two Boggle schedule: `0` for length `< 3`, and `2^(len - 3)` for `len ≥ 3`
(Section "Variation: Powers of Two Boggle"). -/
@[expose] def powersOfTwoScore (len : ℕ) : ℕ :=
  if len < 3 then 0 else 2 ^ (len - 3)

/-- Number of displayed letters contributed by a Boggle tile (`2` for `"Qu"`, `1` otherwise). -/
@[expose] def tileLength (a : BoggleLetter) : ℕ :=
  if a = qTile then 2 else 1

/-- Total letter length of a sequence of Boggle tiles, counting each `"Qu"` tile as 2 letters. -/
@[expose] def boggleWordLength (w : List BoggleLetter) : ℕ :=
  (w.map tileLength).sum

/-- Under powers-of-two Boggle, a 17-letter word (e.g., `"prequalifications"` using 16 tiles with
one `"Qu"`) is worth `16,384` points. -/
theorem powersOfTwoScore_seventeen : powersOfTwoScore 17 = 16384 := by
  decide

/-! ### Boggle Score `S(B)`, Multiboggle Score `M(B)`, and De-duplicated Score `D(B)` -/

section Scores

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
variable (G : SimpleGraph ι) [DecidableRel G.Adj]
variable (dict : Finset (List α)) (wordScore : List α → ℕ)

/-- All valid simple paths on `G` whose spelled word on board `B` belongs to `dict`. -/
@[expose] def validWordPaths (B : Board ι α) : Finset (List ι) :=
  (validPaths G).filter fun p => p.map B ∈ dict

/-- Membership characterization for `validWordPaths`. -/
theorem mem_validWordPaths {B : Board ι α} {p : List ι} :
    p ∈ validWordPaths G dict B ↔ IsValidPath G p ∧ p.map B ∈ dict := by
  simp only [validWordPaths, Finset.mem_filter, mem_validPaths]

/-- The set `Words(B)` of all dictionary words that can be formed on board `B`. -/
@[expose] def boardWords (B : Board ι α) : Finset (List α) :=
  (validWordPaths G dict B).image fun p => p.map B

/-- Membership characterization for `boardWords`. -/
theorem mem_boardWords {B : Board ι α} {w : List α} :
    w ∈ boardWords G dict B ↔ ∃ p, IsValidPath G p ∧ p.map B = w ∧ w ∈ dict := by
  simp only [boardWords, Finset.mem_image, mem_validWordPaths]
  constructor
  · rintro ⟨p, ⟨hp, hmem⟩, rfl⟩
    exact ⟨p, hp, rfl, hmem⟩
  · rintro ⟨p, hp, rfl, hmem⟩
    exact ⟨p, ⟨hp, hmem⟩, rfl⟩

/-- The true Boggle score `S(B) = ∑_{w ∈ Words(B)} wordScore w`. -/
@[expose] def boggleScore (B : Board ι α) : ℕ :=
  ∑ w ∈ boardWords G dict B, wordScore w

/-- The Multiboggle score `M(B)`, counting every valid path to a dictionary word with
multiplicity. -/
@[expose] def multiboggleScore (B : Board ι α) : ℕ :=
  ∑ p ∈ validWordPaths G dict B, wordScore (p.map B)

/-- Computing `multiboggleScore` via a score-preserving bijection from a `Finset` onto
`validWordPaths G dict B`. -/
theorem sum_eq_multiboggleScore {β : Type*} {s : Finset β} {f : β → ℕ} {B : Board ι α}
    (i : ∀ a ∈ s, List ι)
    (hi : ∀ a ha, i a ha ∈ validWordPaths G dict B)
    (i_inj : ∀ a₁ ha₁ a₂ ha₂, i a₁ ha₁ = i a₂ ha₂ → a₁ = a₂)
    (i_surj : ∀ p ∈ validWordPaths G dict B, ∃ a, ∃ ha : a ∈ s, i a ha = p)
    (h : ∀ a ha, f a = wordScore ((i a ha).map B)) :
    ∑ a ∈ s, f a = multiboggleScore G dict wordScore B :=
  Finset.sum_bij i hi i_inj i_surj h

/-- The set of unique `(word, cellSet)` pairs realizable by valid paths on `B`. -/
@[expose] def dedupWords (B : Board ι α) : Finset (List α × Finset ι) :=
  (validWordPaths G dict B).image fun p => (p.map B, p.toFinset)

/-- Membership characterization for `dedupWords`. -/
theorem mem_dedupWords {B : Board ι α} {w : List α} {s : Finset ι} :
    (w, s) ∈ dedupWords G dict B ↔
      ∃ p, IsValidPath G p ∧ p.map B = w ∧ p.toFinset = s ∧ w ∈ dict := by
  simp only [dedupWords, Finset.mem_image, mem_validWordPaths, Prod.mk.injEq]
  constructor
  · rintro ⟨p, ⟨hp, hmem⟩, rfl, rfl⟩
    exact ⟨p, hp, rfl, rfl, hmem⟩
  · rintro ⟨p, hp, rfl, rfl, hmem⟩
    exact ⟨p, ⟨hp, hmem⟩, rfl, rfl⟩

/-- The de-duplicated Multiboggle score `D(B)`, scoring each word once per distinct unordered set
of cells on which it can be formed (Section "De-duplicated Multiboggle"). -/
@[expose] def dedupMultiboggleScore (B : Board ι α) : ℕ :=
  ∑ x ∈ dedupWords G dict B, wordScore x.1

/-- Computing `dedupMultiboggleScore` via a score-preserving bijection from a `Finset` onto
`dedupWords G dict B`. -/
theorem sum_eq_dedupMultiboggleScore {β : Type*} {s : Finset β} {f : β → ℕ} {B : Board ι α}
    (i : ∀ a ∈ s, List α × Finset ι)
    (hi : ∀ a ha, i a ha ∈ dedupWords G dict B)
    (i_inj : ∀ a₁ ha₁ a₂ ha₂, i a₁ ha₁ = i a₂ ha₂ → a₁ = a₂)
    (i_surj : ∀ x ∈ dedupWords G dict B, ∃ a, ∃ ha : a ∈ s, i a ha = x)
    (h : ∀ a ha, f a = wordScore (i a ha).1) :
    ∑ a ∈ s, f a = dedupMultiboggleScore G dict wordScore B :=
  Finset.sum_bij i hi i_inj i_surj h

/-- Helper: summing a nonnegative function over the image of a `Finset` never exceeds the sum
over the domain `Finset`. -/
private theorem sum_image_le_sum {β γ : Type*} [DecidableEq γ]
    (s : Finset β) (f : β → γ) (g : γ → ℕ) :
    ∑ y ∈ s.image f, g y ≤ ∑ x ∈ s, g (f x) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := s) (t := s.image f) (g := f)
    (fun x hx => Finset.mem_image_of_mem f hx)]
  refine Finset.sum_le_sum fun y hy => ?_
  obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.1 hy
  have hx₀' : x₀ ∈ s.filter (fun x => f x = f x₀) := Finset.mem_filter.2 ⟨hx₀, rfl⟩
  exact Finset.single_le_sum (f := fun x => g (f x)) (fun _ _ => Nat.zero_le _) hx₀'

/-- `S(B) ≤ D(B)` for every board `B` (Section "De-duplicated Multiboggle"). -/
theorem boggleScore_le_dedupMultiboggleScore (B : Board ι α) :
    boggleScore G dict wordScore B ≤ dedupMultiboggleScore G dict wordScore B := by
  have himg : boardWords G dict B = (dedupWords G dict B).image Prod.fst := by
    simp [boardWords, dedupWords, Finset.image_image, Function.comp_def]
  rw [boggleScore, himg, dedupMultiboggleScore]
  exact sum_image_le_sum (dedupWords G dict B) Prod.fst wordScore

/-- `D(B) ≤ M(B)` for every board `B` (Section "De-duplicated Multiboggle"). -/
theorem dedupMultiboggleScore_le_multiboggleScore (B : Board ι α) :
    dedupMultiboggleScore G dict wordScore B ≤ multiboggleScore G dict wordScore B := by
  rw [dedupMultiboggleScore, dedupWords, multiboggleScore]
  exact sum_image_le_sum (validWordPaths G dict B) (fun p => (p.map B, p.toFinset))
    (fun x => wordScore x.1)

/-- **Lemma (`M(B) ≥ S(B)`):** The Multiboggle score is always an upper bound on the true Boggle
score `S(B)`. -/
theorem boggleScore_le_multiboggleScore (B : Board ι α) :
    boggleScore G dict wordScore B ≤ multiboggleScore G dict wordScore B :=
  (boggleScore_le_dedupMultiboggleScore G dict wordScore B).trans
    (dedupMultiboggleScore_le_multiboggleScore G dict wordScore B)

/-- If a board `B` has no repeated letters (`Function.Injective B`), then `M(B) = S(B)`. -/
theorem boggleScore_eq_multiboggleScore_of_injective {B : Board ι α}
    (hB : Function.Injective B) :
    boggleScore G dict wordScore B = multiboggleScore G dict wordScore B := by
  rw [boggleScore, boardWords, multiboggleScore]
  exact Finset.sum_image fun p₁ _ p₂ _ h => List.map_injective_iff.2 hB h

/-- If a board `B` has no repeated letters (`Function.Injective B`), then `S(B) = D(B) = M(B)`. -/
theorem dedupMultiboggleScore_eq_boggleScore_of_injective {B : Board ι α}
    (hB : Function.Injective B) :
    dedupMultiboggleScore G dict wordScore B = boggleScore G dict wordScore B := by
  have h1 := boggleScore_le_dedupMultiboggleScore G dict wordScore B
  have h2 := dedupMultiboggleScore_le_multiboggleScore G dict wordScore B
  have h3 := boggleScore_eq_multiboggleScore_of_injective G dict wordScore hB
  omega

end Scores

/-! ### Prefix Trees (Tries) and Listing 0 (`score` DFS) -/

/-- A prefix tree (Trie) over alphabet `α`, with a word-end flag and child map. -/
inductive Trie (α : Type*) where
  | mk (isWord : Bool) (children : List (α × Trie α)) : Trie α

namespace Trie

/-- The empty trie containing no words. -/
@[expose] def empty {α : Type*} : Trie α :=
  .mk false []

/-- Look up the child subtrie for letter `a`, if present. -/
@[expose] def lookup {α : Type*} [DecidableEq α] (a : α) : List (α × Trie α) → Option (Trie α)
  | [] => none
  | (k, t) :: rest => if k = a then some t else lookup a rest

/-- Whether a trie node marks the end of a word. -/
@[expose] def isWord {α : Type*} : Trie α → Bool
  | .mk b _ => b

/-- The child list of a trie node. -/
@[expose] def children {α : Type*} : Trie α → List (α × Trie α)
  | .mk _ cs => cs

/-- Look up the child subtrie of node `t` for letter `a`. -/
@[expose] def child {α : Type*} [DecidableEq α] (t : Trie α) (a : α) : Option (Trie α) :=
  lookup a t.children

/-- Whether a trie contains the word `w`. -/
@[expose] def contains {α : Type*} [DecidableEq α] : Trie α → List α → Bool
  | .mk b _, [] => b
  | .mk _ cs, a :: rest =>
    match lookup a cs with
    | some t => contains t rest
    | none => false

/-- Update or insert a child in a trie's child list. -/
@[expose] def insertChild {α : Type*} [DecidableEq α] (a : α) (f : Trie α → Trie α) :
    List (α × Trie α) → List (α × Trie α)
  | [] => [(a, f Trie.empty)]
  | (k, t) :: rest => if k = a then (k, f t) :: rest else (k, t) :: insertChild a f rest

/-- Insert a word `w` into a trie. -/
@[expose] def insert {α : Type*} [DecidableEq α] : Trie α → List α → Trie α
  | .mk _ cs, [] => .mk true cs
  | .mk b cs, a :: rest => .mk b (insertChild a (fun t => insert t rest) cs)

/-- Build a trie from a list of words. -/
@[expose] def ofList {α : Type*} [DecidableEq α] (ws : List (List α)) : Trie α :=
  ws.foldl insert Trie.empty

/-- Looking up `a` after `insertChild a f` yields `some (f old)`. -/
theorem lookup_insertChild_self {α : Type*} [DecidableEq α] (a : α) (f : Trie α → Trie α)
    (cs : List (α × Trie α)) :
    lookup a (insertChild a f cs) = some (f ((lookup a cs).getD Trie.empty)) := by
  induction cs with
  | nil => simp [insertChild, lookup]
  | cons hd tl ih =>
    rcases hd with ⟨k, t⟩
    by_cases h : k = a
    · subst h; simp [insertChild, lookup]
    · simp [insertChild, lookup, h, ih]

/-- Looking up `b ≠ a` is unaffected by `insertChild a f`. -/
theorem lookup_insertChild_ne {α : Type*} [DecidableEq α] {a b : α} (hab : b ≠ a)
    (f : Trie α → Trie α) (cs : List (α × Trie α)) :
    lookup b (insertChild a f cs) = lookup b cs := by
  induction cs with
  | nil => simp [insertChild, lookup, hab.symm]
  | cons hd tl ih =>
    rcases hd with ⟨k, t⟩
    by_cases hka : k = a
    · subst hka; simp [insertChild, lookup, hab.symm]
    · by_cases hkb : k = b
      · subst hkb; simp [insertChild, lookup, hka]
      · simp [insertChild, lookup, hka, hkb, ih]

/-- The empty trie contains no words. -/
@[simp]
theorem contains_empty {α : Type*} [DecidableEq α] (w : List α) :
    (Trie.empty : Trie α).contains w = false := by
  cases w <;> rfl

/-- Membership characterization after `Trie.insert`. -/
theorem contains_insert {α : Type*} [DecidableEq α] (t : Trie α) (w u : List α) :
    (t.insert w).contains u = (decide (u = w) || t.contains u) := by
  induction w generalizing t u with
  | nil =>
    cases t with
    | mk b cs =>
      cases u with
      | nil => simp [insert, contains]
      | cons a rest => simp [insert, contains]
  | cons a rest ih =>
    cases t with
    | mk b cs =>
      cases u with
      | nil => simp [insert, contains]
      | cons x xs =>
        simp only [insert, contains]
        by_cases hxa : x = a
        · subst hxa
          rw [lookup_insertChild_self]
          cases hlu : lookup x cs with
          | none => simp [ih]
          | some sub => simp [ih]
        · rw [lookup_insertChild_ne hxa]
          simp [hxa]

/-- Membership characterization for `Trie.ofList`. -/
theorem contains_ofList {α : Type*} [DecidableEq α] (ws : List (List α)) (u : List α) :
    (Trie.ofList ws).contains u = true ↔ u ∈ ws := by
  have hgen : ∀ (t : Trie α) (l : List (List α)),
      (l.foldl insert t).contains u = true ↔ u ∈ l ∨ t.contains u = true := by
    intro t l
    induction l generalizing t with
    | nil => simp
    | cons w rest ih =>
      simp only [List.foldl_cons, ih, contains_insert, Bool.or_eq_true, decide_eq_true_eq,
        List.mem_cons]
      tauto
  simpa [ofList] using hgen Trie.empty ws

/-- `contains` on the empty word agrees with the root's `isWord` flag. -/
@[simp]
theorem contains_nil {α : Type*} [DecidableEq α] (t : Trie α) :
    t.contains [] = t.isWord := by
  cases t; rfl

/-- Relating `contains` on a child subtrie to `contains` on the parent trie. -/
theorem contains_cons_eq {α : Type*} [DecidableEq α] (t : Trie α) (a : α) (rest : List α) :
    t.contains (a :: rest) =
      match t.child a with
      | some sub => sub.contains rest
      | none => false := by
  cases t; rfl

end Trie

section ScoreDFS

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
variable (G : SimpleGraph ι) [DecidableRel G.Adj]

/-- Recursive DFS step for Listing 0 (`score`): explores unused adjacent cells in `cells` along
valid Trie prefixes while collecting every newly discovered word into `visited`. -/
@[expose] def scoreDFSStepAux (cells : List ι) (B : Board ι α) :
    ℕ → ι → Trie α → List ι → List α → Finset (List α) → Finset (List α)
  | 0, _, _, _, _, visited => visited
  | fuel + 1, idx, node, used, pref, visited =>
    match node.child (B idx) with
    | none => visited
    | some sub =>
      let w := pref ++ [B idx]
      let visited₁ := if sub.isWord then insert w visited else visited
      let used₁ := idx :: used
      let nbrs := cells.filter fun j => decide (G.Adj idx j ∧ j ∉ used₁)
      nbrs.foldl (fun acc j => scoreDFSStepAux cells B fuel j sub used₁ w acc) visited₁

/-- Listing 0 (`score`): computable DFS with Trie prefix pruning and visited-word deduplication
over a complete list of cells `cells`. -/
@[expose] def scoreDFS (cells : List ι) (trie : Trie α) (wordScore : List α → ℕ)
    (B : Board ι α) : ℕ :=
  let found := cells.foldl
    (fun acc i => scoreDFSStepAux G cells B (Fintype.card ι) i trie [] [] acc) ∅
  ∑ w ∈ found, wordScore w

/-- Auxiliary invariant for `scoreDFSStepAux`: starting from cell `idx` with `used` prefix cells
and Trie node `node`, when `fuel` exceeds the number of remaining unused cells and `cells` covers
all vertices of `G`, the DFS adds exactly the words corresponding to valid simple extensions
starting at `idx` in `node`. -/
private theorem mem_scoreDFSStepAux (cells : List ι) (hcells : ∀ i, i ∈ cells) (B : Board ι α) :
    ∀ (fuel : ℕ) (idx : ι) (node : Trie α) (used : List ι) (pref : List α)
      (visited : Finset (List α)),
      used.Nodup →
      idx ∉ used →
      Fintype.card ι - used.length ≤ fuel →
      ∀ w : List α,
        w ∈ scoreDFSStepAux G cells B fuel idx node used pref visited ↔
          w ∈ visited ∨
            ∃ tail : List ι,
              IsValidPath G (idx :: tail) ∧
              (∀ x ∈ idx :: tail, x ∉ used) ∧
              node.contains ((idx :: tail).map B) = true ∧
              w = pref ++ (idx :: tail).map B
  | 0, idx, _, used, _, _, hnodup, hnot, hfuel, _ => by
    have hcard : (idx :: used).length ≤ Fintype.card ι := by
      rw [← List.toFinset_card_of_nodup (List.nodup_cons.2 ⟨hnot, hnodup⟩)]
      exact Finset.card_le_univ _
    simp only [List.length_cons] at hcard
    omega
  | fuel + 1, idx, node, used, pref, visited, hnodup, hnot, hfuel, w => by
    simp only [scoreDFSStepAux]
    cases hch : node.child (B idx) with
    | none =>
      constructor
      · exact Or.inl
      · rintro (hw | ⟨tail, _, _, hcont, _⟩)
        · exact hw
        · rw [List.map_cons, Trie.contains_cons_eq, hch] at hcont
          simp at hcont
    | some sub =>
      set w₀ := pref ++ [B idx]
      set visited₁ := if sub.isWord then insert w₀ visited else visited
      set used₁ := idx :: used
      set nbrs := cells.filter fun j => decide (G.Adj idx j ∧ j ∉ used₁)
      have hnodup₁ : used₁.Nodup := List.nodup_cons.2 ⟨hnot, hnodup⟩
      have hfuel₁ : Fintype.card ι - used₁.length ≤ fuel := by
        simp only [used₁, List.length_cons]; omega
      have hfold : ∀ (l : List ι) (acc : Finset (List α)),
          (∀ j ∈ l, j ∉ used₁) →
          (w ∈ l.foldl (fun a j => scoreDFSStepAux G cells B fuel j sub used₁ w₀ a) acc ↔
            w ∈ acc ∨
              ∃ j ∈ l, ∃ tail' : List ι,
                IsValidPath G (j :: tail') ∧
                (∀ x ∈ j :: tail', x ∉ used₁) ∧
                sub.contains ((j :: tail').map B) = true ∧
                w = w₀ ++ (j :: tail').map B) := by
        intro l
        induction l with
        | nil => intro acc _; simp
        | cons j js ih =>
          intro acc hjs
          rw [List.foldl_cons, ih _ (fun x hx => hjs x (List.mem_cons_of_mem j hx))]
          rw [mem_scoreDFSStepAux cells hcells B fuel j sub used₁ w₀ acc hnodup₁
            (hjs j List.mem_cons_self) hfuel₁ w]
          constructor
          · rintro ((hw | ⟨tail', ht⟩) | ⟨j', hj', tail', ht⟩)
            · exact Or.inl hw
            · exact Or.inr ⟨j, List.mem_cons_self, tail', ht⟩
            · exact Or.inr ⟨j', List.mem_cons_of_mem j hj', tail', ht⟩
          · rintro (hw | ⟨j', hj', tail', ht⟩)
            · exact Or.inl (Or.inl hw)
            · rcases List.mem_cons.1 hj' with rfl | hj''
              · exact Or.inl (Or.inr ⟨tail', ht⟩)
              · exact Or.inr ⟨j', hj'', tail', ht⟩
      rw [hfold nbrs visited₁ (fun j hj => by
        rw [List.mem_filter, decide_eq_true_eq] at hj; exact hj.2.2)]
      constructor
      · rintro (hv₁ | ⟨j, hj, tail', hval, hdisj, hcont, rfl⟩)
        · by_cases hsub : sub.isWord
          · simp only [visited₁, hsub, ↓reduceIte, Finset.mem_insert] at hv₁
            rcases hv₁ with rfl | hw
            · right
              refine ⟨[], ⟨List.cons_ne_nil _ _, List.nodup_singleton _, List.isChain_singleton _⟩,
                fun x hx => by simpa [List.mem_singleton.1 hx] using hnot, ?_, rfl⟩
              rw [List.map_cons, List.map_nil, Trie.contains_cons_eq, hch]
              cases sub with
              | mk b cs => simpa [Trie.isWord, Trie.contains] using hsub
            · exact Or.inl hw
          · simp only [visited₁, hsub, Bool.false_eq_true, ↓reduceIte] at hv₁
            exact Or.inl hv₁
        · right
          rw [List.mem_filter, decide_eq_true_eq] at hj
          refine ⟨j :: tail', ?_, ?_, ?_, ?_⟩
          · refine ⟨List.cons_ne_nil _ _, List.nodup_cons.2 ⟨?_, hval.2.1⟩,
              List.isChain_cons_cons.2 ⟨hj.2.1, hval.2.2⟩⟩
            intro hmem
            exact hdisj idx hmem List.mem_cons_self
          · intro x hx
            rcases List.mem_cons.1 hx with rfl | hx'
            · exact hnot
            · exact fun hxu => hdisj x hx' (List.mem_cons_of_mem idx hxu)
          · rw [List.map_cons, Trie.contains_cons_eq, hch]
            exact hcont
          · simp [w₀, List.append_assoc]
      · rintro (hw | ⟨tail, hval, hdisj, hcont, rfl⟩)
        · left
          by_cases hsub : sub.isWord <;> simp [visited₁, hsub, hw]
        · rw [List.map_cons, Trie.contains_cons_eq, hch] at hcont
          cases tail with
          | nil =>
            left
            have hsub : sub.isWord = true := by
              cases sub with
              | mk b cs => simpa [Trie.isWord, Trie.contains] using hcont
            simp [visited₁, hsub, w₀]
          | cons j tail' =>
            right
            have hj_adj : G.Adj idx j := (List.isChain_cons_cons.1 hval.2.2).1
            have hj_not_used : j ∉ used₁ := by
              intro hmem
              rcases List.mem_cons.1 hmem with rfl | hju
              · exact (List.nodup_cons.1 hval.2.1).1 List.mem_cons_self
              · exact hdisj j (List.mem_cons_of_mem idx List.mem_cons_self) hju
            refine ⟨j, ?_, tail', ?_, ?_, hcont, ?_⟩
            · simp [nbrs, hcells j, hj_adj, hj_not_used]
            · exact ⟨List.cons_ne_nil _ _, (List.nodup_cons.1 hval.2.1).2,
                (List.isChain_cons_cons.1 hval.2.2).2⟩
            · intro x hx hx1
              rcases List.mem_cons.1 hx1 with rfl | hxu
              · exact (List.nodup_cons.1 hval.2.1).1 hx
              · exact hdisj x (List.mem_cons_of_mem idx hx) hxu
            · simp [w₀, List.append_assoc]

/-- **Correctness of Listing 0 (`score` DFS):** when `cells` contains every vertex of `G` and
`trie` represents `dict`, `scoreDFS` computes the exact Boggle score
`boggleScore G dict wordScore B`. -/
theorem scoreDFS_eq_boggleScore {cells : List ι} (hcells : ∀ i, i ∈ cells)
    {dict : Finset (List α)} {trie : Trie α}
    (htrie : ∀ w, trie.contains w = true ↔ w ∈ dict)
    (wordScore : List α → ℕ) (B : Board ι α) :
    scoreDFS G cells trie wordScore B = boggleScore G dict wordScore B := by
  unfold scoreDFS boggleScore
  dsimp only
  congr 1
  ext w
  have hfold : ∀ (l : List ι) (acc : Finset (List α)),
      w ∈ l.foldl (fun a i => scoreDFSStepAux G cells B (Fintype.card ι) i trie [] [] a) acc ↔
        w ∈ acc ∨
          ∃ i ∈ l, ∃ tail : List ι,
            IsValidPath G (i :: tail) ∧
            trie.contains ((i :: tail).map B) = true ∧
            w = (i :: tail).map B := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons i is ih =>
      intro acc
      rw [List.foldl_cons, ih]
      rw [mem_scoreDFSStepAux G cells hcells B (Fintype.card ι) i trie [] [] acc List.nodup_nil
        (by simp) (by simp) w]
      simp only [List.not_mem_nil, not_false_eq_true, implies_true, true_and, List.nil_append]
      constructor
      · rintro ((hw | ⟨tail, ht⟩) | ⟨j, hj, tail, ht⟩)
        · exact Or.inl hw
        · exact Or.inr ⟨i, List.mem_cons_self, tail, ht⟩
        · exact Or.inr ⟨j, List.mem_cons_of_mem i hj, tail, ht⟩
      · rintro (hw | ⟨j, hj, tail, ht⟩)
        · exact Or.inl (Or.inl hw)
        · rcases List.mem_cons.1 hj with rfl | hj'
          · exact Or.inl (Or.inr ⟨tail, ht⟩)
          · exact Or.inr ⟨j, hj', tail, ht⟩
  rw [hfold, mem_boardWords]
  simp only [Finset.notMem_empty, false_or]
  constructor
  · rintro ⟨i, _, tail, hval, hcont, rfl⟩
    exact ⟨i :: tail, hval, rfl, (htrie _).1 hcont⟩
  · rintro ⟨p, hval, rfl, hmem⟩
    cases p with
    | nil => exact absurd rfl hval.1
    | cons i tail => exact ⟨i, hcells i, tail, hval, (htrie _).2 hmem, rfl⟩

end ScoreDFS

/-! ### Graph Automorphism Invariance and Grid Symmetries (`D_2` and `D_4`) -/

section Symmetries

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
variable {G : SimpleGraph ι} [DecidableRel G.Adj]

/-- Valid word paths on `B ∘ σ` are the images of valid word paths on `B` under `σ.symm`. -/
theorem validWordPaths_comp_iso (σ : G ≃g G) (dict : Finset (List α)) (B : Board ι α) :
    validWordPaths G dict (B ∘ σ) = (validWordPaths G dict B).image (List.map σ.symm) := by
  ext p
  simp only [mem_validWordPaths, Finset.mem_image]
  constructor
  · rintro ⟨hp, hmem⟩
    refine ⟨p.map σ, ⟨(isValidPath_map_iso σ).2 hp, ?_⟩, ?_⟩
    · simpa [List.map_map] using hmem
    · simp [List.map_map]
  · rintro ⟨q, ⟨hq, hmem⟩, rfl⟩
    refine ⟨(isValidPath_map_iso σ.symm).2 hq, ?_⟩
    simpa [List.map_map, Function.comp_def] using hmem

/-- Board words `Words(B)` are invariant under graph automorphisms `σ : G ≃g G`. -/
theorem boardWords_comp_iso (σ : G ≃g G) (dict : Finset (List α)) (B : Board ι α) :
    boardWords G dict (B ∘ σ) = boardWords G dict B := by
  ext w
  simp only [mem_boardWords]
  constructor
  · rintro ⟨p, hp, rfl, hmem⟩
    exact ⟨p.map σ, (isValidPath_map_iso σ).2 hp, by simp [List.map_map], hmem⟩
  · rintro ⟨p, hp, rfl, hmem⟩
    exact ⟨p.map σ.symm, (isValidPath_map_iso σ.symm).2 hp,
      by simp [List.map_map, Function.comp_def], hmem⟩

/-- The true Boggle score `S(B)` is invariant under graph automorphisms `σ : G ≃g G`. -/
theorem boggleScore_comp_iso (σ : G ≃g G) (dict : Finset (List α))
    (wordScore : List α → ℕ) (B : Board ι α) :
    boggleScore G dict wordScore (B ∘ σ) = boggleScore G dict wordScore B := by
  simp only [boggleScore, boardWords_comp_iso]

/-- The Multiboggle score `M(B)` is invariant under graph automorphisms `σ : G ≃g G`. -/
theorem multiboggleScore_comp_iso (σ : G ≃g G) (dict : Finset (List α))
    (wordScore : List α → ℕ) (B : Board ι α) :
    multiboggleScore G dict wordScore (B ∘ σ) = multiboggleScore G dict wordScore B := by
  rw [multiboggleScore, validWordPaths_comp_iso, Finset.sum_image]
  · refine Finset.sum_congr rfl fun q _ => ?_
    simp [List.map_map, Function.comp_def]
  · intro q₁ _ q₂ _ h
    exact List.map_injective_iff.2 σ.symm.injective h

/-- The de-duplicated Multiboggle score `D(B)` is invariant under graph automorphisms `σ : G ≃g G`.
-/
theorem dedupMultiboggleScore_comp_iso (σ : G ≃g G) (dict : Finset (List α))
    (wordScore : List α → ℕ) (B : Board ι α) :
    dedupMultiboggleScore G dict wordScore (B ∘ σ) =
      dedupMultiboggleScore G dict wordScore B := by
  have himg : dedupWords G dict (B ∘ σ) =
      (dedupWords G dict B).image (fun x => (x.1, x.2.image σ.symm)) := by
    ext ⟨w, s⟩
    simp only [mem_dedupWords, Finset.mem_image, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨p, hp, rfl, rfl, hmem⟩
      refine ⟨p.map (B ∘ σ), (p.map σ).toFinset,
        ⟨p.map σ, (isValidPath_map_iso σ).2 hp, by simp [List.map_map], rfl, hmem⟩, rfl, ?_⟩
      ext i
      simp
    · rintro ⟨w', s', ⟨q, hq, rfl, rfl, hmem⟩, rfl, rfl⟩
      refine ⟨q.map σ.symm, (isValidPath_map_iso σ.symm).2 hq,
        by simp [List.map_map, Function.comp_def], ?_, hmem⟩
      ext i
      simp
  rw [dedupMultiboggleScore, himg, Finset.sum_image]
  · rfl
  · rintro ⟨w₁, s₁⟩ _ ⟨w₂, s₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (Finset.image_injective σ.symm.injective h.2)

end Symmetries

/-- Helper: `Fin.rev` preserves `Nat.dist`. -/
private theorem dist_fin_rev {n : ℕ} (a b : Fin n) :
    Nat.dist a.rev.val b.rev.val = Nat.dist a.val b.val := by
  have ha := Fin.val_rev a
  have hb := Fin.val_rev b
  rw [ha, hb, Nat.dist, Nat.dist]
  omega

/-- Horizontal reflection symmetry of an `m × n` Boggle grid (`(r, c) ↦ (r, c.rev)`). -/
@[expose] def gridFlipH (m n : ℕ) : boggleGrid m n ≃g boggleGrid m n where
  toEquiv := Equiv.prodCongr (Equiv.refl (Fin m)) Fin.revPerm
  map_rel_iff' := by
    rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩
    simp only [boggleGrid, boggleAdj, Equiv.prodCongr_apply, Equiv.refl_apply,
      Fin.revPerm_apply, Prod.map_apply, ne_eq, Prod.mk.injEq, Fin.rev_inj, dist_fin_rev]

/-- Vertical reflection symmetry of an `m × n` Boggle grid (`(r, c) ↦ (r.rev, c)`). -/
@[expose] def gridFlipV (m n : ℕ) : boggleGrid m n ≃g boggleGrid m n where
  toEquiv := Equiv.prodCongr Fin.revPerm (Equiv.refl (Fin n))
  map_rel_iff' := by
    rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩
    simp only [boggleGrid, boggleAdj, Equiv.prodCongr_apply, Equiv.refl_apply,
      Fin.revPerm_apply, Prod.map_apply, ne_eq, Prod.mk.injEq, Fin.rev_inj, dist_fin_rev]

/-- 180-degree rotation symmetry of an `m × n` Boggle grid (`(r, c) ↦ (r.rev, c.rev)`). -/
@[expose] def gridRot180 (m n : ℕ) : boggleGrid m n ≃g boggleGrid m n :=
  (gridFlipH m n).trans (gridFlipV m n)

/-- Main-diagonal transpose symmetry of a square `n × n` Boggle grid (`(r, c) ↦ (c, r)`). -/
@[expose] def gridTranspose (n : ℕ) : boggleGrid n n ≃g boggleGrid n n where
  toEquiv := Equiv.prodComm (Fin n) (Fin n)
  map_rel_iff' := by
    rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩
    simp only [boggleGrid, boggleAdj, Equiv.prodComm_apply, Prod.swap, ne_eq, Prod.mk.injEq]
    tauto

/-- 90-degree clockwise rotation symmetry of a square `n × n` Boggle grid. -/
@[expose] def gridRot90 (n : ℕ) : boggleGrid n n ≃g boggleGrid n n :=
  (gridTranspose n).trans (gridFlipH n n)

/-- The 4 rectangular grid symmetries (`D_2 = V_4`) of any `m × n` Boggle board. -/
@[expose] def rectSymmetries (m n : ℕ) : List (boggleGrid m n ≃g boggleGrid m n) :=
  [ SimpleGraph.Iso.refl, gridFlipH m n, gridFlipV m n, gridRot180 m n ]

/-- The 8 dihedral grid symmetries (`D_4`) of any square `n × n` Boggle board. -/
@[expose] def squareSymmetries (n : ℕ) : List (boggleGrid n n ≃g boggleGrid n n) :=
  [ SimpleGraph.Iso.refl,
    gridRot90 n,
    gridRot180 n n,
    (gridRot90 n).symm,
    gridFlipH n n,
    gridFlipV n n,
    gridTranspose n,
    (gridTranspose n).trans (gridRot180 n n) ]

/-- The identity symmetry belongs to `squareSymmetries n`. -/
theorem refl_mem_squareSymmetries (n : ℕ) :
    SimpleGraph.Iso.refl ∈ squareSymmetries n := by
  simp [squareSymmetries]

/-- Horizontal reflection belongs to `squareSymmetries n`. -/
theorem gridFlipH_mem_squareSymmetries (n : ℕ) :
    gridFlipH n n ∈ squareSymmetries n := by
  simp [squareSymmetries]

/-- Vertical reflection belongs to `squareSymmetries n`. -/
theorem gridFlipV_mem_squareSymmetries (n : ℕ) :
    gridFlipV n n ∈ squareSymmetries n := by
  simp [squareSymmetries]

/-- 180-degree rotation belongs to `squareSymmetries n`. -/
theorem gridRot180_mem_squareSymmetries (n : ℕ) :
    gridRot180 n n ∈ squareSymmetries n := by
  simp [squareSymmetries]

/-- For `m ≥ 2` and `n ≥ 2`, the 4 rectangular symmetries are pairwise distinct. -/
theorem rectSymmetries_nodup {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ((rectSymmetries m n).map fun σ => (σ : Fin m × Fin n → Fin m × Fin n)).Nodup := by
  let zm : Fin m := ⟨0, by omega⟩
  let zn : Fin n := ⟨0, by omega⟩
  have h0m : zm.rev ≠ zm := by
    intro h; have := congrArg Fin.val h; simp [zm, Fin.val_rev] at this; omega
  have h0n : zn.rev ≠ zn := by
    intro h; have := congrArg Fin.val h; simp [zn, Fin.val_rev] at this; omega
  have hpt : ((rectSymmetries m n).map fun σ => σ (zm, zn)).Nodup := by
    simp only [rectSymmetries, gridRot180, gridFlipH, gridFlipV, List.map_cons, List.map_nil,
      RelIso.trans_apply, RelIso.refl_apply, RelIso.coe_fn_mk, Equiv.prodCongr_apply,
      Equiv.refl_apply, Fin.revPerm_apply, Prod.map_apply, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true,
      Prod.mk.injEq, true_and]
    exact ⟨⟨h0n.symm, h0m.symm, fun h => h0m h.1.symm⟩,
      ⟨fun h => h0m h.1.symm, h0m.symm⟩, h0n.symm⟩
  exact hpt.of_map (fun f => f (zm, zn))

/-- For `n ≥ 2`, the 8 dihedral symmetries of an `n × n` grid are pairwise distinct. -/
theorem squareSymmetries_nodup {n : ℕ} (hn : 2 ≤ n) :
    ((squareSymmetries n).map fun σ => (σ : Fin n × Fin n → Fin n × Fin n)).Nodup := by
  let z : Fin n := ⟨0, by omega⟩
  let o : Fin n := ⟨1, by omega⟩
  have hzr : z.rev ≠ z := by
    intro h; have := congrArg Fin.val h; simp [z, Fin.val_rev] at this; omega
  have hzo : z ≠ o := by
    intro h; have := congrArg Fin.val h; simp [z, o] at this
  have hrot90_symm : ∀ p : Fin n × Fin n, (gridRot90 n).symm p = (p.2.rev, p.1) := by
    intro p
    rw [RelIso.symm_apply_eq]
    simp [gridRot90, gridTranspose, gridFlipH]
  have hpair : ((squareSymmetries n).map fun σ => (σ (z, z), σ (z, o))).Nodup := by
    simp only [squareSymmetries, List.map_cons, List.map_nil, hrot90_symm]
    simp only [gridRot90, gridRot180, gridFlipH, gridFlipV, gridTranspose,
      RelIso.trans_apply, RelIso.refl_apply, RelIso.coe_fn_mk, Equiv.prodCongr_apply,
      Equiv.refl_apply, Fin.revPerm_apply, Equiv.prodComm_apply, Prod.map_apply,
      Prod.swap_prod_mk, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true, Prod.mk.injEq, Fin.rev_inj]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> intro h
    all_goals
      first
      | exact hzr h.1.symm
      | exact hzr h.1
      | exact hzr h.1.2.symm
      | exact hzr h.1.1.symm
      | exact hzr h.1.1
      | exact hzr h.1.2
      | exact hzo h.2.1
      | exact hzo h.2.2
  exact hpair.of_map (fun f => (f (z, z), f (z, o)))

end Papers.arxiv_2507_02117
