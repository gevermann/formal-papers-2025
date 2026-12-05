module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Liang, "Independent Set Enumeration in
   King Graphs by Tensor Network Contractions", arXiv:2505.12776 (arXiv:2505.12776v2),
   https://arxiv.org/abs/2505.12776v2. Original paper copyright (c) 2025 Kai Liang, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_12776.KingTiling

/-!
# Vertex-Weighted Enumeration and Weighted Wang Tile Definitions

Definitions and basic enumerative identities for Section 4 of Kai Liang,
*Independent Set Enumeration in King Graphs by Tensor Network Contractions* (`arXiv:2505.12776v2`).

## Main declarations

- `Papers.arxiv_2505_12776.kingWeightedCount`,
  `Papers.arxiv_2505_12776.kingWeightedCount_eq_sum_mul`,
  `Papers.arxiv_2505_12776.kingPointedIndepSets`,
  `Papers.arxiv_2505_12776.card_kingPointedIndepSets_eq`:
  vertex-number weighted independent set count `W(m, n)`, transpose symmetry `W(m, n) = W(n, m)`,
  and equivalence with two-colored non-attacking king configurations having one black king and
  remaining white kings.
- `Papers.arxiv_2505_12776.WeightedWangLabel`,
  `Papers.arxiv_2505_12776.WeightedKingMark`,
  `Papers.arxiv_2505_12776.WeightedWangTile`,
  `Papers.arxiv_2505_12776.weightedTopLeftTileSet`,
  `Papers.arxiv_2505_12776.weightedTileSet`,
  `Papers.arxiv_2505_12776.IsValidWeightedWangTiling`,
  `Papers.arxiv_2505_12776.weightedWangTilings`:
  weighted Wang tile alphabet `{♯, 1, ♯', 1'}`, top-left tile set `\mathcal{U}_{00}` (`2` tiles),
  general tile set `\mathcal{U}` (`9` tiles), and valid row-major primed-state tilings of
  `(m + 1) \times (n + 1)`.

## Source correspondence

- Section 4 (`O4_til.tex`): vertex-number weighted enumeration `W(m, n)`, two-colored king
  equivalence, and weighted Wang tile sets `\mathcal{U}_{00}` and `\mathcal{U}` (Section 4.1).

## Formalization Notes

None in the definitions and basic identities formalized here.
-/

@[expose] public section

namespace Papers.arxiv_2505_12776

open Finset

/-! ### Vertex-Weighted Enumeration and Two-Colored King Configurations -/

section WeightedEnumerationDef

/-- Vertex-number weighted independent set enumeration `W(m, n) = \sum_{S} |S|` over all
independent sets `S` of the `m \times n` king graph. -/
def kingWeightedCount (m n : ℕ) : ℕ :=
  ∑ S ∈ kingIndepSets m n, S.card

/-- Definitional unfolding of `Papers.arxiv_2505_12776.kingWeightedCount`. -/
theorem kingWeightedCount_def (m n : ℕ) :
    kingWeightedCount m n = ∑ S ∈ kingIndepSets m n, S.card := rfl

/-- Partitioning independent sets by vertex count yields
`W(m, n) = \sum_{c = 0}^{m n} c \cdot N_{m \times n, c}`. -/
theorem kingWeightedCount_eq_sum_mul (m n : ℕ) :
    kingWeightedCount m n = ∑ c ∈ Finset.range (m * n + 1), c * kingNIndepCount m n c := by
  have hunion :
      (Finset.range (m * n + 1)).biUnion (kingNIndepSets m n) = kingIndepSets m n := by
    ext S
    simp only [Finset.mem_biUnion, Finset.mem_range, mem_kingNIndepSets_iff,
      SimpleGraph.isNIndepSet_iff, mem_kingIndepSets_iff]
    refine ⟨fun ⟨_, _, hS, _⟩ ↦ hS, fun hS ↦ ⟨S.card, ?_, hS, rfl⟩⟩
    have hle : S.card ≤ Fintype.card (Combinatorics.Chessboard.rectBoard m n) :=
      Finset.card_le_univ S
    rw [Combinatorics.Chessboard.card_rectBoard] at hle
    omega
  have hdisj :
      Set.PairwiseDisjoint (Finset.range (m * n + 1) : Set ℕ) (kingNIndepSets m n) := by
    intro c₁ _ c₂ _ hne
    change Disjoint (kingNIndepSets m n c₁) (kingNIndepSets m n c₂)
    rw [Finset.disjoint_left]
    intro S hS₁ hS₂
    rw [mem_kingNIndepSets_iff, SimpleGraph.isNIndepSet_iff] at hS₁ hS₂
    exact hne (hS₁.2.symm.trans hS₂.2)
  rw [kingWeightedCount_def, ← hunion, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [kingNIndepCount_def, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [mem_kingNIndepSets_iff, SimpleGraph.isNIndepSet_iff] at hS
  exact hS.2

/-- A `0 \times n` king graph has empty vertex set, so `W(0, n) = 0`. -/
theorem kingWeightedCount_zero_left (n : ℕ) : kingWeightedCount 0 n = 0 := by
  rw [kingWeightedCount_def]
  refine Finset.sum_eq_zero fun S _ ↦ ?_
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x _
  have hx := Combinatorics.Chessboard.mem_rectBoard_iff.mp x.2
  omega

/-- An `m \times 0` king graph has empty vertex set, so `W(m, 0) = 0`. -/
theorem kingWeightedCount_zero_right (m : ℕ) : kingWeightedCount m 0 = 0 := by
  rw [kingWeightedCount_def]
  refine Finset.sum_eq_zero fun S _ ↦ ?_
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x _
  have hx := Combinatorics.Chessboard.mem_rectBoard_iff.mp x.2
  omega

/-- Transpose symmetry for vertex-weighted enumeration: `W(m, n) = W(n, m)`. -/
theorem kingWeightedCount_comm (m n : ℕ) : kingWeightedCount m n = kingWeightedCount n m := by
  rw [kingWeightedCount_eq_sum_mul, kingWeightedCount_eq_sum_mul, Nat.mul_comm]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [kingNIndepCount_comm]

/-- Non-attacking two-colored king configurations on an `m \times n` chessboard with one black
king `p.2` and remaining white kings `p.1.erase p.2`. -/
def kingPointedIndepSets (m n : ℕ) :
    Finset (Finset (Combinatorics.Chessboard.rectBoard m n) ×
      Combinatorics.Chessboard.rectBoard m n) :=
  (kingIndepSets m n).biUnion fun S ↦ S.image fun k ↦ (S, k)

/-- Definitional unfolding of `Papers.arxiv_2505_12776.kingPointedIndepSets`. -/
theorem kingPointedIndepSets_def (m n : ℕ) :
    kingPointedIndepSets m n =
      (kingIndepSets m n).biUnion fun S ↦ S.image fun k ↦ (S, k) := rfl

/-- Membership characterization for `kingPointedIndepSets`. -/
@[simp, grind =]
theorem mem_kingPointedIndepSets_iff {m n : ℕ}
    {p : Finset (Combinatorics.Chessboard.rectBoard m n) ×
      Combinatorics.Chessboard.rectBoard m n} :
    p ∈ kingPointedIndepSets m n ↔ p.1 ∈ kingIndepSets m n ∧ p.2 ∈ p.1 := by
  rw [kingPointedIndepSets_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨S, hS, hp⟩
    rw [Finset.mem_image] at hp
    rcases hp with ⟨k, hk, rfl⟩
    exact ⟨hS, hk⟩
  · rintro ⟨hS, hk⟩
    exact ⟨p.1, hS, Finset.mem_image.mpr ⟨p.2, hk, Prod.ext rfl rfl⟩⟩

/-- Two-colored king equivalence: the number of pointed independent sets (white kings plus one
distinguished black king) equals `W(m, n)`. -/
theorem card_kingPointedIndepSets_eq (m n : ℕ) :
    (kingPointedIndepSets m n).card = kingWeightedCount m n := by
  rw [kingPointedIndepSets_def, kingWeightedCount_def, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun S _ ↦ ?_
    exact Finset.card_image_of_injective S fun _ _ h ↦ congrArg Prod.snd h
  · intro S₁ _ S₂ _ hne
    change Disjoint (S₁.image fun k ↦ (S₁, k)) (S₂.image fun k ↦ (S₂, k))
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rw [Finset.mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨_, _, rfl⟩
    rcases hp₂ with ⟨_, _, hEq⟩
    exact hne (congrArg Prod.fst hEq).symm

end WeightedEnumerationDef

/-! ### Weighted Wang Tile Alphabet, Tile Sets, and Validity -/

section WeightedWangTileDefs

/-- Edge label alphabet `{♯, 1, ♯', 1'}` for the vertex-weighted Wang tile reduction. -/
inductive WeightedWangLabel
  | sharp
  | one
  | sharpPrime
  | onePrime
  deriving DecidableEq, Repr

/-- Finite enumeration instance for `WeightedWangLabel`. -/
instance instFintypeWeightedWangLabel : Fintype WeightedWangLabel :=
  ⟨{.sharp, .one, .sharpPrime, .onePrime}, fun x ↦ by cases x <;> simp⟩

/-- King-color marker carried by a weighted Wang tile: no king, a white king, or the unique
black king that clears the `'`-state. -/
inductive WeightedKingMark
  | none
  | white
  | black
  deriving DecidableEq, Repr

/-- Finite enumeration instance for `WeightedKingMark`. -/
instance instFintypeWeightedKingMark : Fintype WeightedKingMark :=
  ⟨{.none, .white, .black}, fun x ↦ by cases x <;> simp⟩

/-- A weighted Wang tile carrying edge labels from `{♯, 1, ♯', 1'}` on its four sides and a
`WeightedKingMark` recording no king, a white king, or the black king. -/
@[ext]
structure WeightedWangTile where
  /-- Label on the left edge of the weighted Wang tile. -/
  left : WeightedWangLabel
  /-- Label on the top edge of the weighted Wang tile. -/
  top : WeightedWangLabel
  /-- Label on the bottom edge of the weighted Wang tile. -/
  bottom : WeightedWangLabel
  /-- Label on the right edge of the weighted Wang tile. -/
  right : WeightedWangLabel
  /-- King-color marker carried by this tile (`none`, `white`, or `black`). -/
  kingMark : WeightedKingMark
  deriving DecidableEq, Repr

/-- Finite enumeration instance for `WeightedWangTile`. -/
instance instFintypeWeightedWangTile : Fintype WeightedWangTile :=
  Fintype.ofEquiv
    (WeightedWangLabel × WeightedWangLabel × WeightedWangLabel × WeightedWangLabel ×
      WeightedKingMark)
    { toFun := fun p ↦ ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
      invFun := fun t ↦ (t.left, t.top, t.bottom, t.right, t.kingMark)
      left_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl }

/-- Top-left weighted Wang tile set (`2` tiles) initializing the `'`-state at `(0, 0)`. -/
def weightedTopLeftTileSet : Finset WeightedWangTile :=
  {⟨.sharp, .sharp, .sharp, .sharpPrime, .none⟩,
   ⟨.sharp, .sharp, .sharp, .onePrime, .none⟩}

/-- Definitional unfolding of `Papers.arxiv_2505_12776.weightedTopLeftTileSet`. -/
theorem weightedTopLeftTileSet_def :
    weightedTopLeftTileSet =
      {⟨.sharp, .sharp, .sharp, .sharpPrime, .none⟩,
       ⟨.sharp, .sharp, .sharp, .onePrime, .none⟩} := rfl

/-- Membership characterization for `weightedTopLeftTileSet`. -/
@[simp, grind =]
theorem mem_weightedTopLeftTileSet_iff {t : WeightedWangTile} :
    t ∈ weightedTopLeftTileSet ↔
      t = ⟨.sharp, .sharp, .sharp, .sharpPrime, .none⟩ ∨
      t = ⟨.sharp, .sharp, .sharp, .onePrime, .none⟩ := by
  simp only [weightedTopLeftTileSet_def, Finset.mem_insert, Finset.mem_singleton]

/-- The top-left weighted Wang tile set has exactly `2` tiles. -/
theorem card_weightedTopLeftTileSet : weightedTopLeftTileSet.card = 2 := by decide

/-- General weighted Wang tile set (`9` tiles): `4` unprimed tiles, `4` primed tiles, and `1`
black-king transition tile removing the `'`-state. -/
def weightedTileSet : Finset WeightedWangTile :=
  {⟨.sharp, .sharp, .sharp, .sharp, .none⟩,
   ⟨.sharp, .sharp, .sharp, .one, .none⟩,
   ⟨.one, .sharp, .one, .sharp, .none⟩,
   ⟨.one, .one, .sharp, .sharp, .white⟩,
   ⟨.sharpPrime, .sharp, .sharp, .sharpPrime, .none⟩,
   ⟨.sharpPrime, .sharp, .sharp, .onePrime, .none⟩,
   ⟨.onePrime, .sharp, .one, .sharpPrime, .none⟩,
   ⟨.onePrime, .one, .sharp, .sharpPrime, .white⟩,
   ⟨.onePrime, .one, .sharp, .sharp, .black⟩}

/-- Definitional unfolding of `Papers.arxiv_2505_12776.weightedTileSet`. -/
theorem weightedTileSet_def :
    weightedTileSet =
      {⟨.sharp, .sharp, .sharp, .sharp, .none⟩,
       ⟨.sharp, .sharp, .sharp, .one, .none⟩,
       ⟨.one, .sharp, .one, .sharp, .none⟩,
       ⟨.one, .one, .sharp, .sharp, .white⟩,
       ⟨.sharpPrime, .sharp, .sharp, .sharpPrime, .none⟩,
       ⟨.sharpPrime, .sharp, .sharp, .onePrime, .none⟩,
       ⟨.onePrime, .sharp, .one, .sharpPrime, .none⟩,
       ⟨.onePrime, .one, .sharp, .sharpPrime, .white⟩,
       ⟨.onePrime, .one, .sharp, .sharp, .black⟩} := rfl

/-- Membership characterization for `weightedTileSet`. -/
@[simp, grind =]
theorem mem_weightedTileSet_iff {t : WeightedWangTile} :
    t ∈ weightedTileSet ↔
      t = ⟨.sharp, .sharp, .sharp, .sharp, .none⟩ ∨
      t = ⟨.sharp, .sharp, .sharp, .one, .none⟩ ∨
      t = ⟨.one, .sharp, .one, .sharp, .none⟩ ∨
      t = ⟨.one, .one, .sharp, .sharp, .white⟩ ∨
      t = ⟨.sharpPrime, .sharp, .sharp, .sharpPrime, .none⟩ ∨
      t = ⟨.sharpPrime, .sharp, .sharp, .onePrime, .none⟩ ∨
      t = ⟨.onePrime, .sharp, .one, .sharpPrime, .none⟩ ∨
      t = ⟨.onePrime, .one, .sharp, .sharpPrime, .white⟩ ∨
      t = ⟨.onePrime, .one, .sharp, .sharp, .black⟩ := by
  simp only [weightedTileSet_def, Finset.mem_insert, Finset.mem_singleton]

/-- The general weighted Wang tile set has exactly `9` tiles. -/
theorem card_weightedTileSet : weightedTileSet.card = 9 := by decide

/-- Validity predicate for an `(m + 1) \times (n + 1)` weighted Wang tiling using
`weightedTopLeftTileSet` at `(0, 0)`, `weightedTileSet` elsewhere, `♯` on top/bottom/top-left
boundaries, interior vertical and horizontal edge matching, and row-major `'`-state threading
across row ends terminating at `♯` at `(Fin.last m, Fin.last n)`. -/
def IsValidWeightedWangTiling (m n : ℕ)
    (grid : Fin (m + 1) → Fin (n + 1) → WeightedWangTile) : Prop :=
  (grid 0 0 ∈ weightedTopLeftTileSet ∧
    ∀ (i : Fin (m + 1)) (j : Fin (n + 1)), (i, j) ≠ (0, 0) → grid i j ∈ weightedTileSet) ∧
  ((∀ i : Fin (m + 1), (grid i 0).top = .sharp) ∧
    (∀ i : Fin (m + 1), (grid i (Fin.last n)).bottom = .sharp) ∧
    (∀ (i : Fin (m + 1)) (j : Fin n), (grid i j.castSucc).bottom = (grid i j.succ).top)) ∧
  ((grid 0 0).left = .sharp ∧
    ∀ (i : Fin m) (j : Fin (n + 1)), (grid i.castSucc j).right = (grid i.succ j).left) ∧
  ((∀ j : Fin n,
      ((grid (Fin.last m) j.castSucc).right = .sharp ∨
        (grid (Fin.last m) j.castSucc).right = .sharpPrime) ∧
      (grid 0 j.succ).left = (grid (Fin.last m) j.castSucc).right) ∧
    (grid (Fin.last m) (Fin.last n)).right = .sharp)

/-- Definitional unfolding of `Papers.arxiv_2505_12776.IsValidWeightedWangTiling`. -/
theorem isValidWeightedWangTiling_def (m n : ℕ)
    (grid : Fin (m + 1) → Fin (n + 1) → WeightedWangTile) :
    IsValidWeightedWangTiling m n grid =
      ((grid 0 0 ∈ weightedTopLeftTileSet ∧
        ∀ (i : Fin (m + 1)) (j : Fin (n + 1)), (i, j) ≠ (0, 0) → grid i j ∈ weightedTileSet) ∧
      ((∀ i : Fin (m + 1), (grid i 0).top = .sharp) ∧
        (∀ i : Fin (m + 1), (grid i (Fin.last n)).bottom = .sharp) ∧
        (∀ (i : Fin (m + 1)) (j : Fin n), (grid i j.castSucc).bottom = (grid i j.succ).top)) ∧
      ((grid 0 0).left = .sharp ∧
        ∀ (i : Fin m) (j : Fin (n + 1)), (grid i.castSucc j).right = (grid i.succ j).left) ∧
      ((∀ j : Fin n,
          ((grid (Fin.last m) j.castSucc).right = .sharp ∨
            (grid (Fin.last m) j.castSucc).right = .sharpPrime) ∧
          (grid 0 j.succ).left = (grid (Fin.last m) j.castSucc).right) ∧
        (grid (Fin.last m) (Fin.last n)).right = .sharp)) := rfl

/-- Logical equivalence unfolding `IsValidWeightedWangTiling`. -/
theorem isValidWeightedWangTiling_iff {m n : ℕ}
    {grid : Fin (m + 1) → Fin (n + 1) → WeightedWangTile} :
    IsValidWeightedWangTiling m n grid ↔
      (grid 0 0 ∈ weightedTopLeftTileSet ∧
        ∀ (i : Fin (m + 1)) (j : Fin (n + 1)), (i, j) ≠ (0, 0) → grid i j ∈ weightedTileSet) ∧
      ((∀ i : Fin (m + 1), (grid i 0).top = .sharp) ∧
        (∀ i : Fin (m + 1), (grid i (Fin.last n)).bottom = .sharp) ∧
        (∀ (i : Fin (m + 1)) (j : Fin n), (grid i j.castSucc).bottom = (grid i j.succ).top)) ∧
      ((grid 0 0).left = .sharp ∧
        ∀ (i : Fin m) (j : Fin (n + 1)), (grid i.castSucc j).right = (grid i.succ j).left) ∧
      ((∀ j : Fin n,
          ((grid (Fin.last m) j.castSucc).right = .sharp ∨
            (grid (Fin.last m) j.castSucc).right = .sharpPrime) ∧
          (grid 0 j.succ).left = (grid (Fin.last m) j.castSucc).right) ∧
        (grid (Fin.last m) (Fin.last n)).right = .sharp) := Iff.rfl

/-- Decidability of `IsValidWeightedWangTiling m n`. -/
instance instDecidablePredIsValidWeightedWangTiling (m n : ℕ) :
    DecidablePred (IsValidWeightedWangTiling m n) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Finset of all valid `(m + 1) \times (n + 1)` weighted Wang tilings. -/
def weightedWangTilings (m n : ℕ) :
    Finset (Fin (m + 1) → Fin (n + 1) → WeightedWangTile) :=
  Finset.univ.filter (IsValidWeightedWangTiling m n)

/-- Definitional unfolding of `Papers.arxiv_2505_12776.weightedWangTilings`. -/
theorem weightedWangTilings_def (m n : ℕ) :
    weightedWangTilings m n = Finset.univ.filter (IsValidWeightedWangTiling m n) := rfl

/-- Membership characterization for `weightedWangTilings`. -/
@[simp, grind =]
theorem mem_weightedWangTilings_iff {m n : ℕ}
    {grid : Fin (m + 1) → Fin (n + 1) → WeightedWangTile} :
    grid ∈ weightedWangTilings m n ↔ IsValidWeightedWangTiling m n grid := by
  simp only [weightedWangTilings_def, Finset.mem_filter, Finset.mem_univ, true_and]

end WeightedWangTileDefs

end Papers.arxiv_2505_12776
