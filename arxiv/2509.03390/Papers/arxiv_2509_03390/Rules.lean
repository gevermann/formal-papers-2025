module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Gottlieb, Dawood Khatana, Matjaž
   Krnc, Peter Muršič, Ismael Qureshi, "Row Impartial Terminus", arXiv:2509.03390,
   https://arxiv.org/abs/2509.03390v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_03390/README.md.
-/

public import PaperLib.Combinatorics.ImpartialGame.Grundy
public import PaperLib.Combinatorics.Young.RowLens

/-!
# Row Impartial Terminus: Rules, Explicit Examples, and `k`-RIT Restriction

This module formalizes the game rules and foundational structural properties of Row Impartial
Terminus (`RIT`) and its bounded-row restriction `k-RIT` on `YoungDiagram`, together with the
explicit partition and move examples from the source paper (`arXiv:2509.03390v1`).

## Main declarations

- `Papers.arxiv_2509_03390.ofRows`: constructor building a `YoungDiagram` from a finite
  weakly decreasing tuple of row lengths via `YoungDiagram.ofRowLensFin`, with `@[simp]` row-length
  and cardinality APIs.
- `Papers.arxiv_2509_03390.part1111`, `part211`, `part22`, `part31`, `part4`, and
  `mem_card_four_iff`: the five partitions of `4` and exact classification of `μ.card = 4`.
- `Papers.arxiv_2509_03390.ritRowReduce`, `ritMoveAt`, `ritDigraph`,
  `ritDigraph_adj_iff_row`, `ritRowMove`, `ritOddMove`, `ritEvenMove`,
  `ritDigraph_adj_iff_odd_or_even`, `disjoint_ritOddMove_ritEvenMove`,
  `ritCard_lt_of_adj`, `ritDigraph_wellFounded_flip`, `ritDigraph_isOutLocallyFinite`,
  `ritDigraph_isSink_iff`, `ncard_outNeighborSet_ritDigraph`:
  the `RIT` game digraph, equivalence of the column-level and row-reduction move rules,
  odd/even row-move partition, strict card decrease, reverse well-foundedness, out-local
  finiteness, unique sink `⊥`, and exact out-degree `λ.rowLen 0`.
- `Papers.arxiv_2509_03390.yd5421`, `yd4421`, `yd5321`, `yd5221`, `yd5411`, `yd542`, and
  `ritDigraph_adj_yd5421_iff`: the five legal `RIT` moves from `(5, 4, 2, 1)`.
- `Papers.arxiv_2509_03390.kRitSet`, `kRitDigraph`, `kRitSet_forwardClosed`,
  `kRitDigraph_wellFounded_flip`, `kRitDigraph_isOutLocallyFinite`,
  `kRitDigraph_isPPosition_iff`, `kRitDigraph_grundy`:
  the `k-RIT` induced subdigraph on partitions with at most `k` rows and transfer of
  well-foundedness, out-local finiteness, P-positions, and Grundy values.

## Source correspondence

- `main.tex` (`arXiv:2509.03390v1`):
  - Section 2 (`sec:2`, Partitions & Figure 1): `ofRows`, `part1111`, `part211`, `part22`,
    `part31`, `part4`, `mem_card_four_iff`.
  - Section 3 (`sec:3`, RIT move definition): `ritRowReduce`, `ritMoveAt`, `ritDigraph`,
    `ritDigraph_adj_iff_row`, `ritRowMove`, `ritOddMove`, `ritEvenMove`,
    `ritDigraph_adj_iff_odd_or_even`, `disjoint_ritOddMove_ritEvenMove`,
    `ritDigraph_wellFounded_flip`, `ritDigraph_isOutLocallyFinite`, `ritDigraph_isSink_iff`,
    `ncard_outNeighborSet_ritDigraph`.
  - Section 3 (`fig:ydmoves`, Figure 2): `yd5421`, `yd4421`, `yd5321`, `yd5221`, `yd5411`,
    `yd542`, `ritDigraph_adj_yd5421_iff`, `ncard_outNeighborSet_yd5421`.
  - Section 4 (Figure 3 caption, `k-RIT`): `kRitSet`, `kRitDigraph`, `kRitSet_forwardClosed`,
    `kRitDigraph_wellFounded_flip`, `kRitDigraph_isOutLocallyFinite`,
    `kRitDigraph_isPPosition_iff`, `kRitDigraph_grundy`.

## Formalization Notes

None for the definitions, partition classifications, and move rules of Sections 2–3 and
Figures 1–2 formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2509_03390

open Function

/-! ### 1. Finite row-length constructor and basic Young diagram helpers -/

section OfRows

/-- Construct a `YoungDiagram` from a finite weakly decreasing tuple `f : Fin n → ℕ` of row
lengths, discharging antitonicity automatically on concrete tuples by `decide`. -/
def ofRows {n : ℕ} (f : Fin n → ℕ)
    (hf : Antitone f := by exact Fin.antitone_iff_succ_le.mpr (by decide)) : YoungDiagram :=
  YoungDiagram.ofRowLensFin f hf

/-- Definitional unfolding of `ofRows`. -/
lemma ofRows_def {n : ℕ} (f : Fin n → ℕ) (hf : Antitone f) :
    ofRows f hf = YoungDiagram.ofRowLensFin f hf := rfl

/-- Cell membership in `ofRows f hf`. -/
@[simp]
theorem mem_ofRows_iff {n : ℕ} (f : Fin n → ℕ) (hf : Antitone f) {i j : ℕ} :
    (i, j) ∈ ofRows f hf ↔ ∃ hi : i < n, j < f ⟨i, hi⟩ := by
  rw [ofRows_def, YoungDiagram.mem_ofRowLensFin_iff]

/-- Row `i` of `ofRows f hf` has length `f ⟨i, hi⟩` for `i < n` and `0` otherwise. -/
@[simp]
theorem rowLen_ofRows {n : ℕ} (f : Fin n → ℕ) (hf : Antitone f) (i : ℕ) :
    (ofRows f hf).rowLen i = if hi : i < n then f ⟨i, hi⟩ else 0 := by
  rw [ofRows_def]
  by_cases hi : i < n
  · rw [dite_eq_left hi]
    exact YoungDiagram.rowLen_ofRowLensFin f hf ⟨i, hi⟩
  · rw [dite_eq_right hi]
    exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le f hf (Nat.le_of_not_lt hi)

/-- Cardinality of `ofRows f hf` equals the sum of its prescribed row lengths. -/
@[simp]
theorem card_ofRows {n : ℕ} (f : Fin n → ℕ) (hf : Antitone f) :
    (ofRows f hf).card = ∑ i : Fin n, f i := by
  rw [ofRows_def, YoungDiagram.card_ofRowLensFin]

/-- The number of rows of `ofRows f hf` is at most `n`. -/
theorem colLen_zero_ofRows_le {n : ℕ} (f : Fin n → ℕ) (hf : Antitone f) :
    (ofRows f hf).colLen 0 ≤ n := by
  rw [ofRows_def]
  exact YoungDiagram.colLen_zero_ofRowLensFin_le f hf

/-- When every prescribed row length `f i` is positive, `ofRows f hf` has exactly `n` rows. -/
@[simp]
theorem colLen_zero_ofRows_eq_of_pos {n : ℕ} (f : Fin n → ℕ) (hf : Antitone f)
    (hpos : ∀ i : Fin n, 0 < f i) :
    (ofRows f hf).colLen 0 = n := by
  rw [ofRows_def, YoungDiagram.colLen_ofRowLensFin]
  simp [hpos]

/-- Characterization of `lam.colLen 0 ≤ k`: a diagram has at most `k` rows if and only if its
`k`-th row (0-indexed) is empty. -/
theorem colLen_zero_le_iff_rowLen_eq_zero {lam : YoungDiagram} {k : ℕ} :
    lam.colLen 0 ≤ k ↔ lam.rowLen k = 0 := by
  constructor
  · intro hk
    exact YoungDiagram.rowLen_eq_zero_of_colLen_le hk
  · intro hk
    by_contra hlt
    have hmem : (k, 0) ∈ lam := YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_le hlt)
    have hpos : 0 < lam.rowLen k := YoungDiagram.mem_iff_lt_rowLen.mp hmem
    omega

/-- The number of rows `lam.colLen 0` of any Young diagram `lam` is at most `lam.card`. -/
theorem colLen_zero_le_card (lam : YoungDiagram) : lam.colLen 0 ≤ lam.card := by
  rw [lam.colLen_eq_card]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- A Young diagram equals `⊥` if and only if its top row has length `0`. -/
theorem eq_bot_iff_rowLen_zero {lam : YoungDiagram} : lam = ⊥ ↔ lam.rowLen 0 = 0 := by
  constructor
  · rintro rfl
    exact YoungDiagram.rowLen_bot 0
  · intro h0
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    have hle := lam.rowLen_anti 0 i i.zero_le
    rw [YoungDiagram.rowLen_bot]
    omega

end OfRows

/-! ### 2. Figure 1: The five partitions of `4` -/

section PartitionsOfFour

/-- The partition `(1, 1, 1, 1)` of `4`. -/
def part1111 : YoungDiagram := ofRows ![1, 1, 1, 1]

/-- The partition `(2, 1, 1)` of `4`. -/
def part211 : YoungDiagram := ofRows ![2, 1, 1]

/-- The partition `(2, 2)` of `4`. -/
def part22 : YoungDiagram := ofRows ![2, 2]

/-- The partition `(3, 1)` of `4`. -/
def part31 : YoungDiagram := ofRows ![3, 1]

/-- The partition `(4)` of `4`. -/
def part4 : YoungDiagram := ofRows ![4]

/-- Definitional unfolding of `part1111`. -/
lemma part1111_def : part1111 = ofRows ![1, 1, 1, 1] := rfl

/-- Definitional unfolding of `part211`. -/
lemma part211_def : part211 = ofRows ![2, 1, 1] := rfl

/-- Definitional unfolding of `part22`. -/
lemma part22_def : part22 = ofRows ![2, 2] := rfl

/-- Definitional unfolding of `part31`. -/
lemma part31_def : part31 = ofRows ![3, 1] := rfl

/-- Definitional unfolding of `part4`. -/
lemma part4_def : part4 = ofRows ![4] := rfl

/-- `part1111` has cardinality `4`. -/
@[simp] theorem card_part1111 : part1111.card = 4 := by
  simp [part1111, Fin.sum_univ_four]

/-- `part211` has cardinality `4`. -/
@[simp] theorem card_part211 : part211.card = 4 := by
  simp [part211, Fin.sum_univ_three]

/-- `part22` has cardinality `4`. -/
@[simp] theorem card_part22 : part22.card = 4 := by
  simp [part22, Fin.sum_univ_two]

/-- `part31` has cardinality `4`. -/
@[simp] theorem card_part31 : part31.card = 4 := by
  simp [part31, Fin.sum_univ_two]

/-- `part4` has cardinality `4`. -/
@[simp] theorem card_part4 : part4.card = 4 := by
  simp [part4]

/-- The five Young diagrams of size `4` are pairwise distinct. -/
theorem partitionsOfFour_nodup :
    ([part1111, part211, part22, part31, part4] : List YoungDiagram).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
    intro h <;>
    have h0 := congrArg (fun μ : YoungDiagram ↦ μ.rowLen 0) h <;>
    have h1 := congrArg (fun μ : YoungDiagram ↦ μ.rowLen 1) h <;>
    simp [part1111, part211, part22, part31, part4] at h0 h1

private lemma eq_of_rowLen_four {μ ν : YoungDiagram} (hμ : μ.colLen 0 ≤ 4)
    (hν : ν.colLen 0 ≤ 4)
    (h0 : μ.rowLen 0 = ν.rowLen 0) (h1 : μ.rowLen 1 = ν.rowLen 1)
    (h2 : μ.rowLen 2 = ν.rowLen 2) (h3 : μ.rowLen 3 = ν.rowLen 3) : μ = ν := by
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  rcases Nat.lt_or_ge i 4 with hi | hi
  · interval_cases i <;> assumption
  · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (hμ.trans hi),
      YoungDiagram.rowLen_eq_zero_of_colLen_le (hν.trans hi)]

/-- A Young diagram has cardinality `4` if and only if it is one of the five partitions
`part1111`, `part211`, `part22`, `part31`, or `part4`. -/
theorem mem_card_four_iff (μ : YoungDiagram) :
    μ.card = 4 ↔
      μ = part1111 ∨ μ = part211 ∨ μ = part22 ∨ μ = part31 ∨ μ = part4 := by
  constructor
  · intro hcard
    have hcol : μ.colLen 0 ≤ 4 := (colLen_zero_le_card μ).trans_eq hcard
    have hsum : μ.rowLen 0 + μ.rowLen 1 + μ.rowLen 2 + μ.rowLen 3 = 4 := by
      have h := YoungDiagram.card_eq_sum_range_rowLen μ hcol
      rw [hcard, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one] at h
      omega
    have ha32 : μ.rowLen 3 ≤ μ.rowLen 2 := μ.rowLen_anti 2 3 (by decide)
    have ha21 : μ.rowLen 2 ≤ μ.rowLen 1 := μ.rowLen_anti 1 2 (by decide)
    have ha10 : μ.rowLen 1 ≤ μ.rowLen 0 := μ.rowLen_anti 0 1 (by decide)
    have hle0 : μ.rowLen 0 ≤ 4 := by omega
    have h0_eq : ∃ r0 : ℕ, μ.rowLen 0 = r0 ∧ r0 ≤ 4 := ⟨μ.rowLen 0, rfl, hle0⟩
    rcases h0_eq with ⟨r0, hr0, hr0_le⟩
    interval_cases r0
    · omega
    · have hr1 : μ.rowLen 1 = 1 := by omega
      have hr2 : μ.rowLen 2 = 1 := by omega
      have hr3 : μ.rowLen 3 = 1 := by omega
      left
      exact eq_of_rowLen_four hcol (colLen_zero_ofRows_le _ _)
        (by simpa [part1111] using hr0) (by simpa [part1111] using hr1)
        (by simpa [part1111] using hr2) (by simpa [part1111] using hr3)
    · have hr1_le : μ.rowLen 1 ≤ 2 := by omega
      rcases Nat.eq_or_lt_of_le hr1_le with hr1 | hr1
      · have hr2 : μ.rowLen 2 = 0 := by omega
        have hr3 : μ.rowLen 3 = 0 := by omega
        right; right; left
        exact eq_of_rowLen_four hcol ((colLen_zero_ofRows_le _ _).trans (by decide))
          (by simpa [part22] using hr0) (by simpa [part22] using hr1)
          (by simpa [part22] using hr2) (by simpa [part22] using hr3)
      · have hr1' : μ.rowLen 1 = 1 := by omega
        have hr2 : μ.rowLen 2 = 1 := by omega
        have hr3 : μ.rowLen 3 = 0 := by omega
        right; left
        exact eq_of_rowLen_four hcol ((colLen_zero_ofRows_le _ _).trans (by decide))
          (by simpa [part211] using hr0) (by simpa [part211] using hr1')
          (by simpa [part211] using hr2) (by simpa [part211] using hr3)
    · have hr1 : μ.rowLen 1 = 1 := by omega
      have hr2 : μ.rowLen 2 = 0 := by omega
      have hr3 : μ.rowLen 3 = 0 := by omega
      right; right; right; left
      exact eq_of_rowLen_four hcol ((colLen_zero_ofRows_le _ _).trans (by decide))
        (by simpa [part31] using hr0) (by simpa [part31] using hr1)
        (by simpa [part31] using hr2) (by simpa [part31] using hr3)
    · have hr1 : μ.rowLen 1 = 0 := by omega
      have hr2 : μ.rowLen 2 = 0 := by omega
      have hr3 : μ.rowLen 3 = 0 := by omega
      right; right; right; right
      exact eq_of_rowLen_four hcol ((colLen_zero_ofRows_le _ _).trans (by decide))
        (by simpa [part4] using hr0) (by simpa [part4] using hr1)
        (by simpa [part4] using hr2) (by simpa [part4] using hr3)
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp

end PartitionsOfFour

/-! ### 3. Rules and structural properties of Row Impartial Terminus (`RIT`) -/

section RitRules

/-- Shorten row `i` (0-indexed) of `lam` to length `c`, provided `lam.rowLen (i + 1) ≤ c` and
`c ≤ lam.rowLen i`, preserving the Young diagram lower-set condition. -/
def ritRowReduce (lam : YoungDiagram) (i c : ℕ) (hc_lo : lam.rowLen (i + 1) ≤ c)
    (hc_hi : c ≤ lam.rowLen i) : YoungDiagram where
  cells := lam.cells.filter fun p ↦ p.1 ≠ i ∨ p.2 < c
  isLowerSet := by
    rintro ⟨a₂, b₂⟩ ⟨a₁, b₁⟩ ⟨ha, hb⟩ hmem
    simp only [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells] at hmem ⊢
    refine ⟨lam.up_left_mem ha hb hmem.1, ?_⟩
    rcases eq_or_lt_of_le ha with rfl | hlt
    · rcases hmem.2 with hne | hb₂
      · exact .inl hne
      · exact .inr (lt_of_le_of_lt hb hb₂)
    · by_cases ha₁ : a₁ = i
      · subst ha₁
        have hb₂_lt : b₂ < lam.rowLen a₂ := YoungDiagram.mem_iff_lt_rowLen.mp hmem.1
        have ha₂_le : lam.rowLen a₂ ≤ lam.rowLen (a₁ + 1) := lam.rowLen_anti _ _ hlt
        exact .inr (lt_of_le_of_lt hb (lt_of_lt_of_le hb₂_lt (ha₂_le.trans hc_lo)))
      · exact .inl ha₁

/-- Definitional cell membership in `ritRowReduce`. -/
@[simp]
theorem mem_ritRowReduce_iff {lam : YoungDiagram} {i c : ℕ} {hc_lo : lam.rowLen (i + 1) ≤ c}
    {hc_hi : c ≤ lam.rowLen i} {p : ℕ × ℕ} :
    p ∈ ritRowReduce lam i c hc_lo hc_hi ↔ p ∈ lam ∧ (p.1 ≠ i ∨ p.2 < c) := by
  simp [ritRowReduce, ← YoungDiagram.mem_cells]

/-- Row lengths of `ritRowReduce lam i c hc_lo hc_hi`: row `i` has length `c`, and every other
row `j ≠ i` retains length `lam.rowLen j`. -/
@[simp]
theorem rowLen_ritRowReduce (lam : YoungDiagram) (i c : ℕ) (hc_lo : lam.rowLen (i + 1) ≤ c)
    (hc_hi : c ≤ lam.rowLen i) (j : ℕ) :
    (ritRowReduce lam i c hc_lo hc_hi).rowLen j = if j = i then c else lam.rowLen j := by
  rw [YoungDiagram.rowLen, Nat.find_eq_iff]
  split_ifs with hji
  · subst hji
    refine ⟨?_, fun m hm ↦ ?_⟩
    · simp
    · rw [not_not, mem_ritRowReduce_iff, YoungDiagram.mem_iff_lt_rowLen]
      exact ⟨lt_of_lt_of_le hm hc_hi, .inr hm⟩
  · refine ⟨?_, fun m hm ↦ ?_⟩
    · intro hmem
      rw [mem_ritRowReduce_iff, YoungDiagram.mem_iff_lt_rowLen] at hmem
      exact (Nat.lt_irrefl _) hmem.1
    · rw [not_not, mem_ritRowReduce_iff, YoungDiagram.mem_iff_lt_rowLen]
      exact ⟨hm, .inl hji⟩

/-- The unique `RIT` move from `lam` indexed by `k` with `1 ≤ k ≤ lam.rowLen 0`, shortening the
largest 0-indexed row `i = lam.colLen (k - 1) - 1` of length at least `k` to `k - 1`. -/
def ritMoveAt (lam : YoungDiagram) (k : ℕ) (hk1 : 1 ≤ k) (hk0 : k ≤ lam.rowLen 0) :
    YoungDiagram :=
  have hcol_pos : 0 < lam.colLen (k - 1) := by
    rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
    omega
  have h_hi : k - 1 ≤ lam.rowLen (lam.colLen (k - 1) - 1) := by
    have hmem : (lam.colLen (k - 1) - 1, k - 1) ∈ lam :=
      YoungDiagram.mem_iff_lt_colLen.mpr (Nat.sub_lt hcol_pos Nat.one_pos)
    exact Nat.le_of_lt (YoungDiagram.mem_iff_lt_rowLen.mp hmem)
  have h_lo : lam.rowLen ((lam.colLen (k - 1) - 1) + 1) ≤ k - 1 := by
    rw [Nat.sub_add_cancel hcol_pos]
    by_contra hlt
    have hmem : (lam.colLen (k - 1), k - 1) ∈ lam :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.lt_of_not_le hlt)
    exact (Nat.lt_irrefl _) (YoungDiagram.mem_iff_lt_colLen.mp hmem)
  ritRowReduce lam (lam.colLen (k - 1) - 1) (k - 1) h_lo h_hi

/-- Row lengths of `ritMoveAt lam k hk1 hk0`: row `lam.colLen (k - 1) - 1` becomes `k - 1`, and
all other rows are unchanged. -/
@[simp]
theorem rowLen_ritMoveAt (lam : YoungDiagram) (k : ℕ) (hk1 : 1 ≤ k) (hk0 : k ≤ lam.rowLen 0)
    (j : ℕ) :
    (ritMoveAt lam k hk1 hk0).rowLen j =
      if j = lam.colLen (k - 1) - 1 then k - 1 else lam.rowLen j := by
  unfold ritMoveAt
  exact rowLen_ritRowReduce _ _ _ _ _ j

/-- A 0-indexed row `i` is the largest row of `lam` of length at least `k` (`1 ≤ k`) if and only
if `k ≤ lam.rowLen i` and `lam.rowLen (i + 1) < k`, which holds if and only if
`i + 1 = lam.colLen (k - 1)` (assuming `1 ≤ k`). -/
theorem rowLen_ge_and_succ_lt_iff_eq_colLen_sub_one {lam : YoungDiagram} {k i : ℕ}
    (hk : 1 ≤ k) :
    (k ≤ lam.rowLen i ∧ lam.rowLen (i + 1) < k) ↔
      0 < lam.colLen (k - 1) ∧ i = lam.colLen (k - 1) - 1 := by
  constructor
  · rintro ⟨hi, hsucc⟩
    have hmem : (i, k - 1) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    have hlt : i < lam.colLen (k - 1) := YoungDiagram.mem_iff_lt_colLen.mp hmem
    have hnot : ¬ (i + 1 < lam.colLen (k - 1)) := by
      intro hmem'
      have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hmem')
      omega
    exact ⟨lt_of_le_of_lt i.zero_le hlt, by omega⟩
  · rintro ⟨hpos, rfl⟩
    have hmem : (lam.colLen (k - 1) - 1, k - 1) ∈ lam :=
      YoungDiagram.mem_iff_lt_colLen.mpr (Nat.sub_lt hpos Nat.one_pos)
    have h1 := YoungDiagram.mem_iff_lt_rowLen.mp hmem
    have h2 : ¬ ((lam.colLen (k - 1) - 1) + 1 < lam.colLen (k - 1)) := by omega
    rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen] at h2
    exact ⟨by omega, by omega⟩

/-- Equivalence between `k ≤ lam.rowLen i ∧ lam.rowLen (i + 1) < k` and `i` being the greatest
index `j` with `k ≤ lam.rowLen j`. -/
theorem rowLen_ge_and_succ_lt_iff_isGreatest {lam : YoungDiagram} {k i : ℕ} :
    (k ≤ lam.rowLen i ∧ lam.rowLen (i + 1) < k) ↔
      IsGreatest {j : ℕ | k ≤ lam.rowLen j} i := by
  constructor
  · rintro ⟨hi, hsucc⟩
    refine ⟨hi, fun j hj ↦ ?_⟩
    by_contra hlt
    have hle : i + 1 ≤ j := Nat.lt_of_not_le hlt
    have hrow := lam.rowLen_anti _ _ hle
    exact (Nat.not_le_of_gt hsucc) (hj.trans hrow)
  · rintro ⟨hi, hmax⟩
    refine ⟨hi, ?_⟩
    by_contra hle
    have hmem : i + 1 ∈ {j : ℕ | k ≤ lam.rowLen j} := Nat.le_of_not_lt hle
    have := hmax hmem
    omega

/-- The directed game graph of Row Impartial Terminus (`RIT`) on `YoungDiagram`.
There is an arc `ritDigraph.Adj lam μ` if and only if for some `k` with `1 ≤ k ≤ lam.rowLen 0`
and the largest 0-indexed row `i` satisfying `k ≤ lam.rowLen i` (so `lam.rowLen (i + 1) < k`),
`μ` agrees with `lam` except that row `i` has length `k - 1`. -/
def ritDigraph : Digraph YoungDiagram where
  Adj lam μ :=
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ lam.rowLen 0 ∧
      ∃ i : ℕ, k ≤ lam.rowLen i ∧ lam.rowLen (i + 1) < k ∧
        ∀ j : ℕ, μ.rowLen j = if j = i then k - 1 else lam.rowLen j

/-- Definitional unfolding of `ritDigraph`. -/
lemma ritDigraph_def :
    ritDigraph =
      ⟨fun lam μ ↦
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ lam.rowLen 0 ∧
          ∃ i : ℕ, k ≤ lam.rowLen i ∧ lam.rowLen (i + 1) < k ∧
            ∀ j : ℕ, μ.rowLen j = if j = i then k - 1 else lam.rowLen j⟩ := rfl

/-- Adjacency characterization for `ritDigraph`. -/
@[simp, grind =]
theorem ritDigraph_adj_iff {lam μ : YoungDiagram} :
    ritDigraph.Adj lam μ ↔
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ lam.rowLen 0 ∧
        ∃ i : ℕ, k ≤ lam.rowLen i ∧ lam.rowLen (i + 1) < k ∧
          ∀ j : ℕ, μ.rowLen j = if j = i then k - 1 else lam.rowLen j := .rfl

/-- Characterization of `ritDigraph.Adj` via `ritMoveAt`: `μ` is a legal move from `lam` if and
only if `μ = ritMoveAt lam k hk1 hk0` for some `1 ≤ k ≤ lam.rowLen 0`. -/
theorem ritDigraph_adj_iff_exists_ritMoveAt {lam μ : YoungDiagram} :
    ritDigraph.Adj lam μ ↔
      ∃ (k : ℕ) (hk1 : 1 ≤ k) (hk0 : k ≤ lam.rowLen 0), μ = ritMoveAt lam k hk1 hk0 := by
  constructor
  · rintro ⟨k, hk1, hk0, i, hi, hsucc, hrow⟩
    obtain ⟨_, rfl⟩ := (rowLen_ge_and_succ_lt_iff_eq_colLen_sub_one hk1).mp ⟨hi, hsucc⟩
    refine ⟨k, hk1, hk0, YoungDiagram.rowLen_injective (funext fun j ↦ ?_)⟩
    rw [hrow j, rowLen_ritMoveAt]
  · rintro ⟨k, hk1, hk0, rfl⟩
    have hcol_pos : 0 < lam.colLen (k - 1) := by
      rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
      omega
    obtain ⟨hi, hsucc⟩ := (rowLen_ge_and_succ_lt_iff_eq_colLen_sub_one hk1).mpr ⟨hcol_pos, rfl⟩
    exact ⟨k, hk1, hk0, lam.colLen (k - 1) - 1, hi, hsucc,
      fun j ↦ rowLen_ritMoveAt lam k hk1 hk0 j⟩

/-- Row-reduction characterization of `ritDigraph.Adj`: a legal `RIT` move from `lam` to `μ`
consists of shortening some 0-indexed row `i` to `c` satisfying `lam.rowLen (i + 1) ≤ c` and
`c < lam.rowLen i`, while leaving all other rows unchanged. -/
theorem ritDigraph_adj_iff_row {lam μ : YoungDiagram} :
    ritDigraph.Adj lam μ ↔
      ∃ i c : ℕ, lam.rowLen (i + 1) ≤ c ∧ c < lam.rowLen i ∧
        ∀ j : ℕ, μ.rowLen j = if j = i then c else lam.rowLen j := by
  constructor
  · rintro ⟨k, hk1, _, i, hi, hsucc, hrow⟩
    exact ⟨i, k - 1, by omega, by omega, hrow⟩
  · rintro ⟨i, c, hlo, hhi, hrow⟩
    have hk0 : c + 1 ≤ lam.rowLen 0 := hhi.trans_le (lam.rowLen_anti 0 i i.zero_le)
    refine ⟨c + 1, Nat.succ_pos c, hk0, i, hhi, by omega, fun j ↦ ?_⟩
    simpa using hrow j

/-- An `RIT` move on 0-indexed row `i` (corresponding to row `i + 1` in 1-indexed notation). -/
def ritRowMove (i : ℕ) (lam μ : YoungDiagram) : Prop :=
  ∃ c : ℕ, lam.rowLen (i + 1) ≤ c ∧ c < lam.rowLen i ∧
    ∀ j : ℕ, μ.rowLen j = if j = i then c else lam.rowLen j

/-- Definitional unfolding of `ritRowMove`. -/
lemma ritRowMove_def (i : ℕ) (lam μ : YoungDiagram) :
    ritRowMove i lam μ =
      (∃ c : ℕ, lam.rowLen (i + 1) ≤ c ∧ c < lam.rowLen i ∧
        ∀ j : ℕ, μ.rowLen j = if j = i then c else lam.rowLen j) := rfl

/-- Characterization of `ritRowMove`. -/
@[simp, grind =]
theorem ritRowMove_iff {i : ℕ} {lam μ : YoungDiagram} :
    ritRowMove i lam μ ↔
      ∃ c : ℕ, lam.rowLen (i + 1) ≤ c ∧ c < lam.rowLen i ∧
        ∀ j : ℕ, μ.rowLen j = if j = i then c else lam.rowLen j := .rfl

/-- Under `ritRowMove i lam μ`, row `i` strictly shrinks and all other rows are unchanged. -/
theorem ritRowMove.rowLen_lt {i : ℕ} {lam μ : YoungDiagram} (h : ritRowMove i lam μ) :
    μ.rowLen i < lam.rowLen i := by
  obtain ⟨c, _, hhi, hrow⟩ := h
  simpa [hrow i] using hhi

/-- Under `ritRowMove i lam μ`, every row `j ≠ i` has unchanged length. -/
theorem ritRowMove.rowLen_eq_of_ne {i j : ℕ} {lam μ : YoungDiagram} (h : ritRowMove i lam μ)
    (hj : j ≠ i) : μ.rowLen j = lam.rowLen j := by
  obtain ⟨c, _, _, hrow⟩ := h
  simpa [hj] using hrow j

/-- The row index `i` of a `ritRowMove i lam μ` is uniquely determined by `lam` and `μ`. -/
theorem ritRowMove.eq_of_rowMove {i₁ i₂ : ℕ} {lam μ : YoungDiagram}
    (h₁ : ritRowMove i₁ lam μ) (h₂ : ritRowMove i₂ lam μ) : i₁ = i₂ := by
  by_contra hne
  have hlt := h₁.rowLen_lt
  have heq := h₂.rowLen_eq_of_ne hne
  omega

/-- An `RIT` move on a 1-indexed odd row (0-indexed row `2 * m`). -/
def ritOddMove (lam μ : YoungDiagram) : Prop :=
  ∃ m : ℕ, ritRowMove (2 * m) lam μ

/-- Definitional unfolding of `ritOddMove`. -/
lemma ritOddMove_def (lam μ : YoungDiagram) :
    ritOddMove lam μ = ∃ m : ℕ, ritRowMove (2 * m) lam μ := rfl

/-- Characterization of `ritOddMove`. -/
@[simp, grind =]
theorem ritOddMove_iff {lam μ : YoungDiagram} :
    ritOddMove lam μ ↔ ∃ m : ℕ, ritRowMove (2 * m) lam μ := .rfl

/-- An `RIT` move on a 1-indexed even row (0-indexed row `2 * m + 1`). -/
def ritEvenMove (lam μ : YoungDiagram) : Prop :=
  ∃ m : ℕ, ritRowMove (2 * m + 1) lam μ

/-- Definitional unfolding of `ritEvenMove`. -/
lemma ritEvenMove_def (lam μ : YoungDiagram) :
    ritEvenMove lam μ = ∃ m : ℕ, ritRowMove (2 * m + 1) lam μ := rfl

/-- Characterization of `ritEvenMove`. -/
@[simp, grind =]
theorem ritEvenMove_iff {lam μ : YoungDiagram} :
    ritEvenMove lam μ ↔ ∃ m : ℕ, ritRowMove (2 * m + 1) lam μ := .rfl

/-- Every `RIT` move is either an odd-row move or an even-row move. -/
theorem ritDigraph_adj_iff_odd_or_even {lam μ : YoungDiagram} :
    ritDigraph.Adj lam μ ↔ ritOddMove lam μ ∨ ritEvenMove lam μ := by
  rw [ritDigraph_adj_iff_row]
  constructor
  · rintro ⟨i, c, hlo, hhi, hrow⟩
    rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
    · exact .inl ⟨m, c, hlo, hhi, hrow⟩
    · exact .inr ⟨m, c, hlo, hhi, hrow⟩
  · rintro (⟨m, c, hlo, hhi, hrow⟩ | ⟨m, c, hlo, hhi, hrow⟩)
    · exact ⟨2 * m, c, hlo, hhi, hrow⟩
    · exact ⟨2 * m + 1, c, hlo, hhi, hrow⟩

/-- Odd-row moves and even-row moves are mutually exclusive. -/
theorem disjoint_ritOddMove_ritEvenMove {lam μ : YoungDiagram} :
    ¬ (ritOddMove lam μ ∧ ritEvenMove lam μ) := by
  rintro ⟨⟨m₁, h₁⟩, ⟨m₂, h₂⟩⟩
  have heq := h₁.eq_of_rowMove h₂
  omega

/-- Every `RIT` move produces a strictly contained Young diagram `μ < lam`. -/
theorem rit_lt_of_adj {lam μ : YoungDiagram} (h : ritDigraph.Adj lam μ) : μ < lam := by
  obtain ⟨i, c, _, hhi, hrow⟩ := ritDigraph_adj_iff_row.mp h
  have hle : μ ≤ lam := by
    intro ⟨a, b⟩ hab
    rw [YoungDiagram.mem_iff_lt_rowLen] at hab ⊢
    rw [hrow a] at hab
    split_ifs at hab with ha
    · subst ha
      exact lt_trans hab hhi
    · exact hab
  refine lt_of_le_of_ne hle ?_
  intro heq
  subst heq
  have hrow_i := hrow i
  rw [ite_eq_left rfl] at hrow_i
  omega

/-- Every `RIT` move strictly decreases the number of boxes. -/
theorem ritCard_lt_of_adj {lam μ : YoungDiagram} (h : ritDigraph.Adj lam μ) :
    μ.card < lam.card :=
  Finset.card_lt_card (rit_lt_of_adj h)

/-- The reverse move relation `flip ritDigraph.Adj` is well-founded. -/
theorem ritDigraph_wellFounded_flip : WellFounded (flip ritDigraph.Adj) :=
  Digraph.wellFounded_flip_of_measure (f := YoungDiagram.card) ritCard_lt_of_adj

/-- `ritDigraph` is directed acyclic. -/
theorem ritDigraph_isAcyclic : ritDigraph.IsAcyclic :=
  Digraph.isAcyclic_of_wellFounded_flip ritDigraph_wellFounded_flip

/-- `ritDigraph` is out-locally finite: every partition has only finitely many legal `RIT`
moves. -/
theorem ritDigraph_isOutLocallyFinite : ritDigraph.IsOutLocallyFinite := by
  intro lam
  refine (YoungDiagram.finite_Iic lam).subset fun μ hμ ↦ ?_
  exact Set.mem_Iic.mpr (rit_lt_of_adj hμ).le

/-- The exact out-degree of `lam` in `ritDigraph` is `lam.rowLen 0`. -/
theorem ncard_outNeighborSet_ritDigraph (lam : YoungDiagram) :
    (ritDigraph.outNeighborSet lam).ncard = lam.rowLen 0 := by
  classical
  let f : {k : ℕ // 1 ≤ k ∧ k ≤ lam.rowLen 0} → YoungDiagram :=
    fun k ↦ ritMoveAt lam k.1 k.2.1 k.2.2
  have hinj : Injective f := by
    intro ⟨k₁, hk1, hk0⟩ ⟨k₂, hk2, hk0'⟩ hfeq
    have hrow₁ : ritRowMove (lam.colLen (k₁ - 1) - 1) lam (ritMoveAt lam k₁ hk1 hk0) := by
      have hcol_pos : 0 < lam.colLen (k₁ - 1) := by
        rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
        omega
      have hspec := (rowLen_ge_and_succ_lt_iff_eq_colLen_sub_one hk1).mpr ⟨hcol_pos, rfl⟩
      exact ⟨k₁ - 1, by omega, by omega, fun j ↦ rowLen_ritMoveAt lam k₁ hk1 hk0 j⟩
    have hrow₂ : ritRowMove (lam.colLen (k₂ - 1) - 1) lam (ritMoveAt lam k₂ hk2 hk0') := by
      have hcol_pos : 0 < lam.colLen (k₂ - 1) := by
        rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
        omega
      have hspec := (rowLen_ge_and_succ_lt_iff_eq_colLen_sub_one hk2).mpr ⟨hcol_pos, rfl⟩
      exact ⟨k₂ - 1, by omega, by omega, fun j ↦ rowLen_ritMoveAt lam k₂ hk2 hk0' j⟩
    have hrow₂' : ritRowMove (lam.colLen (k₂ - 1) - 1) lam (ritMoveAt lam k₁ hk1 hk0) := by
      simpa [f, hfeq] using hrow₂
    have hi_eq : lam.colLen (k₁ - 1) - 1 = lam.colLen (k₂ - 1) - 1 :=
      hrow₁.eq_of_rowMove hrow₂'
    have hk_eq : k₁ - 1 = k₂ - 1 := by
      calc k₁ - 1 = (ritMoveAt lam k₁ hk1 hk0).rowLen (lam.colLen (k₁ - 1) - 1) := by
            rw [rowLen_ritMoveAt, ite_eq_left rfl]
        _ = (ritMoveAt lam k₂ hk2 hk0').rowLen (lam.colLen (k₁ - 1) - 1) :=
            congrArg (fun μ : YoungDiagram ↦ μ.rowLen (lam.colLen (k₁ - 1) - 1)) hfeq
        _ = (ritMoveAt lam k₂ hk2 hk0').rowLen (lam.colLen (k₂ - 1) - 1) := by rw [hi_eq]
        _ = k₂ - 1 := by rw [rowLen_ritMoveAt, ite_eq_left rfl]
    have hk_val : k₁ = k₂ := by omega
    exact Subtype.ext hk_val
  have hset : ritDigraph.outNeighborSet lam = Set.range f := by
    ext μ
    simp only [Digraph.mem_outNeighborSet_iff, ritDigraph_adj_iff_exists_ritMoveAt,
      Set.mem_range, Subtype.exists]
    exact ⟨fun ⟨k, hk1, hk0, hμ⟩ ↦ ⟨k, ⟨hk1, hk0⟩, hμ.symm⟩,
      fun ⟨k, ⟨hk1, hk0⟩, hμ⟩ ↦ ⟨k, hk1, hk0, hμ.symm⟩⟩
  rw [hset, Set.ncard_range_of_injective hinj]
  have hnat : Nat.card {k : ℕ // 1 ≤ k ∧ k ≤ lam.rowLen 0} = Nat.card (Fin (lam.rowLen 0)) := by
    refine Nat.card_congr ⟨fun k ↦ ⟨k.1 - 1, by omega⟩,
      fun m ↦ ⟨m.1 + 1, Nat.succ_pos m.1, m.isLt⟩, ?_, ?_⟩
    · intro ⟨k, hk1, _⟩
      exact Subtype.ext (by dsimp; omega)
    · intro ⟨m, _⟩
      exact Fin.ext rfl
  rw [hnat, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The unique terminal position (sink) of `ritDigraph` is the empty diagram `⊥`. -/
@[simp]
theorem ritDigraph_isSink_iff {lam : YoungDiagram} : ritDigraph.IsSink lam ↔ lam = ⊥ := by
  constructor
  · intro hsink
    rw [eq_bot_iff_rowLen_zero]
    by_contra h0
    have hpos : 1 ≤ lam.rowLen 0 := Nat.pos_of_ne_zero h0
    have hadj : ritDigraph.Adj lam (ritMoveAt lam 1 le_rfl hpos) :=
      ritDigraph_adj_iff_exists_ritMoveAt.mpr ⟨1, le_rfl, hpos, rfl⟩
    exact hsink _ hadj
  · rintro rfl μ hadj
    have hlt := ritCard_lt_of_adj hadj
    have hcard : (⊥ : YoungDiagram).card = 0 := rfl
    omega

/-- The empty Young diagram `⊥` is a P-position in `ritDigraph`. -/
@[simp]
theorem ritDigraph_isPPosition_bot :
    ritDigraph.IsPPosition ritDigraph_wellFounded_flip ⊥ :=
  Digraph.isPPosition_of_isSink (ritDigraph_isSink_iff.mpr rfl)

/-- The empty Young diagram `⊥` has Grundy value `0` in `ritDigraph`. -/
theorem ritDigraph_grundy_bot :
    ritDigraph.grundy ritDigraph_wellFounded_flip ritDigraph_isOutLocallyFinite ⊥ = 0 :=
  Digraph.grundy_eq_zero_of_isSink (ritDigraph_isSink_iff.mpr rfl)

end RitRules

/-! ### 4. Figure 2: Explicit moves from `(5, 4, 2, 1)` -/

section FigureTwo

/-- The Young diagram `(5, 4, 2, 1)`. -/
def yd5421 : YoungDiagram := ofRows ![5, 4, 2, 1]

/-- Result of the `k = 5` move on `yd5421`: `(4, 4, 2, 1)`. -/
def yd4421 : YoungDiagram := ofRows ![4, 4, 2, 1]

/-- Result of the `k = 4` move on `yd5421`: `(5, 3, 2, 1)`. -/
def yd5321 : YoungDiagram := ofRows ![5, 3, 2, 1]

/-- Result of the `k = 3` move on `yd5421`: `(5, 2, 2, 1)`. -/
def yd5221 : YoungDiagram := ofRows ![5, 2, 2, 1]

/-- Result of the `k = 2` move on `yd5421`: `(5, 4, 1, 1)`. -/
def yd5411 : YoungDiagram := ofRows ![5, 4, 1, 1]

/-- Result of the `k = 1` move on `yd5421`: `(5, 4, 2)`. -/
def yd542 : YoungDiagram := ofRows ![5, 4, 2]

private lemma rit_yd5421_adj_of_move {i c : ℕ} (hlo : yd5421.rowLen (i + 1) ≤ c)
    (hhi : c < yd5421.rowLen i) {μ : YoungDiagram}
    (hrow : ∀ j : ℕ, μ.rowLen j = if j = i then c else yd5421.rowLen j) :
    ritDigraph.Adj yd5421 μ :=
  ritDigraph_adj_iff_row.mpr ⟨i, c, hlo, hhi, hrow⟩

/-- The five legal `RIT` moves from `(5, 4, 2, 1)` are precisely
`yd4421`, `yd5321`, `yd5221`, `yd5411`, and `yd542`. -/
theorem ritDigraph_adj_yd5421_iff (μ : YoungDiagram) :
    ritDigraph.Adj yd5421 μ ↔
      μ = yd4421 ∨ μ = yd5321 ∨ μ = yd5221 ∨ μ = yd5411 ∨ μ = yd542 := by
  have hr0 : yd5421.rowLen 0 = 5 := by simp [yd5421]
  have hr1 : yd5421.rowLen 1 = 4 := by simp [yd5421]
  have hr2 : yd5421.rowLen 2 = 2 := by simp [yd5421]
  have hr3 : yd5421.rowLen 3 = 1 := by simp [yd5421]
  have hr4 : yd5421.rowLen 4 = 0 := by simp [yd5421]
  constructor
  · intro h
    obtain ⟨i, c, hlo, hhi, hrow⟩ := ritDigraph_adj_iff_row.mp h
    have hi_lt : i < 4 := by
      by_contra hge
      have hle4 : 4 ≤ i := Nat.le_of_not_lt hge
      have h0 : yd5421.rowLen i ≤ yd5421.rowLen 4 := yd5421.rowLen_anti 4 i hle4
      omega
    have hμ_col : μ.colLen 0 ≤ 4 := by
      rw [colLen_zero_le_iff_rowLen_eq_zero, hrow 4]
      split_ifs <;> omega
    interval_cases i
    · norm_num at hlo
      have hc : c = 4 := by omega
      subst hc
      left
      refine eq_of_rowLen_four hμ_col (colLen_zero_ofRows_le _ _) ?_ ?_ ?_ ?_ <;>
        simp [hrow, yd5421, yd4421]
    · norm_num at hlo
      have hc_bounds : c = 2 ∨ c = 3 := by omega
      rcases hc_bounds with rfl | rfl
      · right; right; left
        refine eq_of_rowLen_four hμ_col (colLen_zero_ofRows_le _ _) ?_ ?_ ?_ ?_ <;>
          simp [hrow, yd5421, yd5221]
      · right; left
        refine eq_of_rowLen_four hμ_col (colLen_zero_ofRows_le _ _) ?_ ?_ ?_ ?_ <;>
          simp [hrow, yd5421, yd5321]
    · norm_num at hlo
      have hc : c = 1 := by omega
      subst hc
      right; right; right; left
      refine eq_of_rowLen_four hμ_col (colLen_zero_ofRows_le _ _) ?_ ?_ ?_ ?_ <;>
        simp [hrow, yd5421, yd5411]
    · norm_num at hlo
      have hc : c = 0 := by omega
      subst hc
      right; right; right; right
      refine eq_of_rowLen_four hμ_col ((colLen_zero_ofRows_le _ _).trans (by decide))
        ?_ ?_ ?_ ?_ <;>
        simp [hrow, yd5421, yd542]
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · refine rit_yd5421_adj_of_move (i := 0) (c := 4) (by norm_num; omega) (by omega)
        fun j ↦ ?_
      rcases lt_or_ge j 4 with hj | hj
      · interval_cases j <;> simp [yd5421, yd4421]
      · simp [yd5421, yd4421, show j ≠ 0 by omega, show ¬ j < 4 by omega]
    · refine rit_yd5421_adj_of_move (i := 1) (c := 3) (by norm_num; omega) (by omega)
        fun j ↦ ?_
      rcases lt_or_ge j 4 with hj | hj
      · interval_cases j <;> simp [yd5421, yd5321]
      · simp [yd5421, yd5321, show j ≠ 1 by omega, show ¬ j < 4 by omega]
    · refine rit_yd5421_adj_of_move (i := 1) (c := 2) (by norm_num; omega) (by omega)
        fun j ↦ ?_
      rcases lt_or_ge j 4 with hj | hj
      · interval_cases j <;> simp [yd5421, yd5221]
      · simp [yd5421, yd5221, show j ≠ 1 by omega, show ¬ j < 4 by omega]
    · refine rit_yd5421_adj_of_move (i := 2) (c := 1) (by norm_num; omega) (by omega)
        fun j ↦ ?_
      rcases lt_or_ge j 4 with hj | hj
      · interval_cases j <;> simp [yd5421, yd5411]
      · simp [yd5421, yd5411, show j ≠ 2 by omega, show ¬ j < 4 by omega]
    · refine rit_yd5421_adj_of_move (i := 3) (c := 0) (by norm_num; omega) (by omega)
        fun j ↦ ?_
      rcases lt_or_ge j 4 with hj | hj
      · interval_cases j <;> simp [yd5421, yd542]
      · simp [yd5421, yd542, show j ≠ 3 by omega, show ¬ j < 4 by omega, show ¬ j < 3 by omega]

/-- The out-neighborhood of `(5, 4, 2, 1)` in `ritDigraph` has cardinality `5`. -/
theorem ncard_outNeighborSet_yd5421 : (ritDigraph.outNeighborSet yd5421).ncard = 5 := by
  rw [ncard_outNeighborSet_ritDigraph]
  simp [yd5421]

end FigureTwo

/-! ### 5. The bounded-row restriction `k-RIT` -/

section KRit

/-- The set of Young diagrams with at most `k` rows (`lam.colLen 0 ≤ k`), forming the vertex
set of `k-RIT`. -/
def kRitSet (k : ℕ) : Set YoungDiagram := {lam | lam.colLen 0 ≤ k}

/-- Definitional unfolding of `kRitSet`. -/
lemma kRitSet_def (k : ℕ) : kRitSet k = {lam | lam.colLen 0 ≤ k} := rfl

/-- Membership characterization for `kRitSet`. -/
@[simp, grind =]
theorem mem_kRitSet_iff {k : ℕ} {lam : YoungDiagram} : lam ∈ kRitSet k ↔ lam.colLen 0 ≤ k := .rfl

/-- `kRitSet k` is forward-closed under `RIT` moves. -/
theorem kRitSet_forwardClosed {k : ℕ} {lam μ : YoungDiagram} (hlam : lam ∈ kRitSet k)
    (hadj : ritDigraph.Adj lam μ) : μ ∈ kRitSet k := by
  rw [mem_kRitSet_iff, colLen_zero_le_iff_rowLen_eq_zero] at hlam ⊢
  have hle : μ ≤ lam := (rit_lt_of_adj hadj).le
  have hrow : μ.rowLen k ≤ lam.rowLen k := YoungDiagram.rowLen_le_of_le hle k
  omega

/-- The `k-RIT` game digraph, obtained by restricting `ritDigraph` to partitions with at most `k`
rows. -/
def kRitDigraph (k : ℕ) : Digraph (kRitSet k) := ritDigraph.induce (kRitSet k)

/-- Definitional unfolding of `kRitDigraph`. -/
lemma kRitDigraph_def (k : ℕ) : kRitDigraph k = ritDigraph.induce (kRitSet k) := rfl

/-- Adjacency characterization for `kRitDigraph`. -/
@[simp, grind =]
theorem kRitDigraph_adj_iff {k : ℕ} {x y : kRitSet k} :
    (kRitDigraph k).Adj x y ↔ ritDigraph.Adj x.1 y.1 := by
  rw [kRitDigraph_def, Digraph.induce_adj]

/-- Reverse adjacency of `kRitDigraph k` is well-founded. -/
theorem kRitDigraph_wellFounded_flip (k : ℕ) : WellFounded (flip (kRitDigraph k).Adj) :=
  Subrelation.wf (r := InvImage (flip ritDigraph.Adj) Subtype.val)
    (fun {_ _} h ↦ Digraph.induce_adj.mp h)
    (InvImage.wf Subtype.val ritDigraph_wellFounded_flip)

/-- `kRitDigraph k` is out-locally finite. -/
theorem kRitDigraph_isOutLocallyFinite (k : ℕ) : (kRitDigraph k).IsOutLocallyFinite :=
  ritDigraph_isOutLocallyFinite.induce (kRitSet k)

/-- Because `kRitSet k` is forward-closed, a position `x` is a P-position in `kRitDigraph k` if
and only if `x.1` is a P-position in `ritDigraph`. -/
theorem kRitDigraph_isPPosition_iff (k : ℕ) (x : kRitSet k) :
    (kRitDigraph k).IsPPosition (kRitDigraph_wellFounded_flip k) x ↔
      ritDigraph.IsPPosition ritDigraph_wellFounded_flip x.1 := by
  induction x using (kRitDigraph_wellFounded_flip k).induction with
  | h x ih =>
    rw [Digraph.isPPosition_iff, Digraph.isPPosition_iff]
    constructor
    · intro hx μ hxμ
      have hμ : μ ∈ kRitSet k := kRitSet_forwardClosed x.2 hxμ
      exact (ih ⟨μ, hμ⟩ (kRitDigraph_adj_iff.mpr hxμ)).not.mp
        (hx ⟨μ, hμ⟩ (kRitDigraph_adj_iff.mpr hxμ))
    · intro hx y hxy
      exact (ih y hxy).not.mpr (hx y.1 (kRitDigraph_adj_iff.mp hxy))

/-- Because `kRitSet k` is forward-closed, the Grundy value of `x` in `kRitDigraph k` agrees
with the Grundy value of `x.1` in `ritDigraph`. -/
theorem kRitDigraph_grundy (k : ℕ) (x : kRitSet k) :
    (kRitDigraph k).grundy (kRitDigraph_wellFounded_flip k) (kRitDigraph_isOutLocallyFinite k) x =
      ritDigraph.grundy ritDigraph_wellFounded_flip ritDigraph_isOutLocallyFinite x.1 := by
  induction x using (kRitDigraph_wellFounded_flip k).induction with
  | h x ih =>
    refine Digraph.grundy_eq_iff.mpr ⟨fun y hxy ↦ ?_, fun b hb ↦ ?_⟩
    · rw [ih y hxy]
      exact Digraph.grundy_ne_of_adj (kRitDigraph_adj_iff.mp hxy)
    · obtain ⟨μ, hxμ, hμb⟩ := Digraph.exists_adj_grundy_eq hb
      have hμ : μ ∈ kRitSet k := kRitSet_forwardClosed x.2 hxμ
      exact ⟨⟨μ, hμ⟩, kRitDigraph_adj_iff.mpr hxμ,
        (ih ⟨μ, hμ⟩ (kRitDigraph_adj_iff.mpr hxμ)).trans hμb⟩

end KRit

end Papers.arxiv_2509_03390
