module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Theo Koss, Nicholas Mayers, and Alex Moon, "Two combinatorial puzzles arising from the theory
of Kohnert polynomials", arXiv:2509.17170 (v1), https://arxiv.org/abs/2509.17170v1. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2509_17170.Defs
public import Papers.arxiv_2509_17170.Basic
public import Papers.arxiv_2509_17170.MinBounds
public import Papers.arxiv_2509_17170.RightLowering
public import Papers.arxiv_2509_17170.MaxMoves
public import Papers.arxiv_2509_17170.MinMoves

/-!
# Source Discrepancies and Repaired Statements

Formal counterexample witnesses and repaired theorems documenting three concrete discrepancies in
`Paper.tex` (`arXiv:2509.17170v1`):

1. The piecewise definition of `h(D, c)` in Section `\label{sec:min}` (lines 591–595) omits the
   boundary case `M = r > m_c` from its three strict/disjoint conditions (`M > r`, `m_c ≥ M`,
   `r > M > m_c`).
2. The stopping condition `\mathcal{K}(D_i, r) = D_0` for all `r > 0` in the Maximum Kohnert
   Move Puzzle algorithm box (Section `\label{sec:max}`, line 578) fails whenever `D` is
   non-minimal; the correct stopping condition is `\mathcal{K}(D_i, r) = D_i` for all `r > 0`
   (`IsMinimalDiagram`).
3. In Example `\label{ex:lower}` (line 623), forming `\widehat{D}_1` from `\widehat{D}_2` is
   described as applying moves at rows `3` down to `1`, whereas column `1` has topmost cell
   `(4, 1)` and requires moves at rows `4` down to `1` (matching Figure 6).

## Main declarations

- **Boundary case `M = r > m_c` in `h(D, c)`**:
  `Papers.arxiv_2509_17170.erratumPiecewiseBoundaryDiagram`,
  `Papers.arxiv_2509_17170.erratumPiecewiseBoundary_fails_source_cases`,
  `Papers.arxiv_2509_17170.erratumPiecewiseBoundary_minMaxTopRow_eq`,
  `Papers.arxiv_2509_17170.minMaxTopRow_eq_piecewise_repaired`.
- **Stopping condition in the Maximum Puzzle algorithm**:
  `Papers.arxiv_2509_17170.erratumMaxAlgoDiagram`,
  `Papers.arxiv_2509_17170.erratumMaxAlgo_minimal_ne_initial`,
  `Papers.arxiv_2509_17170.greedyMaxChain_last_isMinimalDiagram`.
- **Row range in Example 4.3**:
  `Papers.arxiv_2509_17170.erratumExLower_rows3_ne`,
  `Papers.arxiv_2509_17170.erratumExLower_rows4_eq`.

## Source correspondence

- `Paper.tex`:
  - Section `\label{sec:min}`, lines 591–595 (piecewise display for `h(D, c)`).
  - Section `\label{sec:max}`, line 578 (Maximum Kohnert Move Puzzle algorithm box).
  - Section `\label{sec:min}`, Example `\label{ex:lower}`, line 623 (rows `3` down to `1` vs
    `4` down to `1`).
-/

public section

namespace Papers.arxiv_2509_17170

/-! ### 1. Missing Boundary Case `M = r > m_c` in `h(D, c)` -/

/-- Counterexample diagram `{(2, 1), (1, 2), (2, 2)}` showing that the piecewise conditions
`M > r`, `m_c ≥ M`, and `r > M > m_c` omit the boundary case `M = r > m_c` at `c = 1`. -/
@[expose] def erratumPiecewiseBoundaryDiagram : Diagram := {(2, 1), (1, 2), (2, 2)}

/-- For `erratumPiecewiseBoundaryDiagram` at column `c = 1`, we have `r = 2`, `M = 2`, and
`m_1 = 1`, so none of the three printed conditions `M > r`, `m_1 ≥ M`, or `r > M > m_1` holds. -/
theorem erratumPiecewiseBoundary_fails_source_cases :
    let D := erratumPiecewiseBoundaryDiagram
    let r := topRowNat D 1
    let M := maxColCountRight D 1
    let m := colCount D 1
    r = 2 ∧ M = 2 ∧ m = 1 ∧ ¬ (M > r) ∧ ¬ (m ≥ M) ∧ ¬ (r > M ∧ M > m) := by
  decide

/-- At `c = 1` of `erratumPiecewiseBoundaryDiagram`, the canonical formula `minMaxTopRow D 1`
returns `2` (matching both `min r (max m_1 M)` and the maximum minimal-diagram top row). -/
theorem erratumPiecewiseBoundary_minMaxTopRow_eq :
    minMaxTopRow erratumPiecewiseBoundaryDiagram 1 = 2 ∧
      (minimalDiagrams erratumPiecewiseBoundaryDiagram).sup (fun D' ↦ topRowNat D' 1) = 2 := by
  constructor
  · decide
  · rw [← minMaxTopRow_eq_max_minimalDiagrams erratumPiecewiseBoundaryDiagram 1 (by decide)]
    decide

/-- Repaired exhaustive piecewise characterization of `h(D, c) = minMaxTopRow D c`, merging the
boundary case `M = r` into `M ≥ r`. -/
theorem minMaxTopRow_eq_piecewise_repaired (D : Diagram) (c : ℕ+) :
    (maxColCountRight D c ≥ topRowNat D c → minMaxTopRow D c = topRowNat D c) ∧
      (colCount D c ≥ maxColCountRight D c → minMaxTopRow D c = colCount D c) ∧
      (topRowNat D c > maxColCountRight D c ∧ maxColCountRight D c > colCount D c →
        minMaxTopRow D c = maxColCountRight D c) := by
  refine ⟨fun h ↦ minMaxTopRow_eq_topRowNat_of_le h,
    fun h ↦ minMaxTopRow_eq_colCount_of_le h, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  rw [minMaxTopRow_def, max_eq_right (le_of_lt h₂), min_eq_right (le_of_lt h₁)]

/-! ### 2. Stopping Condition in the Maximum Kohnert Move Puzzle Algorithm -/

/-- Counterexample diagram `{(2, 1)}` showing that the stopping condition `K(D_i, r) = D₀` for all
`r > 0` in the Maximum Kohnert Move Puzzle algorithm box never holds at a minimal diagram
reached from a non-minimal `D₀`. -/
@[expose] def erratumMaxAlgoDiagram : Diagram := {(2, 1)}

/-- For `D₀ = erratumMaxAlgoDiagram`, its unique minimal diagram `D₁ = {(1, 1)}` satisfies
`IsMinimalDiagram D₁` (i.e., `∀ r, kohnertMove D₁ r = D₁`), yet fails `∀ r, kohnertMove D₁ r = D₀`
and in fact admits no row `r` with `kohnertMove D₁ r = D₀`. -/
theorem erratumMaxAlgo_minimal_ne_initial :
    let D₀ := erratumMaxAlgoDiagram
    let D₁ : Diagram := {(1, 1)}
    D₁ ∈ minimalDiagrams D₀ ∧
      (∀ r : ℕ+, kohnertMove D₁ r = D₁) ∧
      (∀ r : ℕ+, kohnertMove D₁ r ≠ D₀) := by
  have hseq : IsValidKohnertSeq erratumMaxAlgoDiagram ({(1, 1)} : Diagram) [2] := by decide
  have hMin : IsMinimalDiagram ({(1, 1)} : Diagram) := by decide
  refine ⟨mem_minimalDiagrams_iff.mpr ⟨hseq.kohnertLe, hMin⟩, fun r ↦ hMin r, fun r hr ↦ ?_⟩
  rw [hMin r] at hr
  exact absurd hr (by decide)

/-- Repaired stopping condition for the Maximum Kohnert Move Puzzle algorithm: the greedy
sequence terminates at `D_N = (greedyMaxChain D₀).getLast ...`, which satisfies
`IsMinimalDiagram D_N` (`∀ r : ℕ+, kohnertMove D_N r = D_N`). -/
theorem greedyMaxChain_last_isMinimalDiagram (D₀ : Diagram) :
    IsMinimalDiagram (applyMoves D₀ (greedyMaxSeq D₀)) ∧
      (∀ r : ℕ+, kohnertMove (applyMoves D₀ (greedyMaxSeq D₀)) r =
        applyMoves D₀ (greedyMaxSeq D₀)) := by
  have hmem := (mem_minimalDiagrams_iff.mp (applyMoves_greedyMaxSeq_mem_minimalDiagrams D₀)).2
  exact ⟨hmem, hmem⟩

/-! ### 3. Row Range in Example 4.3 (`3 down to 1` vs `4 down to 1`) -/

/-- Applying Kohnert moves at rows `3` down to `1` to `\widehat{D}_2` of `exampleDiagramLower`
leaves cell `(4, 1)` fixed and therefore does not produce `\widehat{D}_1`. -/
theorem erratumExLower_rows3_ne :
    let D₂ := rightLowered exampleDiagramLower 2
    applyMoves D₂ (descendingRowsFrom 3) ≠ rightLowered exampleDiagramLower 1 ∧
      (4, 1) ∈ applyMoves D₂ (descendingRowsFrom 3) := by
  rw [rightLowered_exampleDiagramLower_two, rightLowered_exampleDiagramLower_one]
  decide

/-- Applying Kohnert moves at rows `4` down to `1` to `\widehat{D}_2` of `exampleDiagramLower`
produces `\widehat{D}_1 = {(2, 1), (3, 1), (2, 2), (1, 3), (2, 3), (3, 3), (1, 4), (2, 4)}`. -/
theorem erratumExLower_rows4_eq :
    applyMoves (rightLowered exampleDiagramLower 2) (descendingRowsFrom 4) =
      rightLowered exampleDiagramLower 1 := by
  rw [rightLowered_exampleDiagramLower_two, rightLowered_exampleDiagramLower_one]
  decide

end Papers.arxiv_2509_17170
