module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis Bright, Amadou Keita, Brett Stevens,
   "Myrvold's Results on Orthogonal Triples of 10 × 10 Latin Squares: A SAT Investigation",
   arXiv:2503.10504v2, https://arxiv.org/abs/2503.10504, DOI: https://doi.org/10.37236/13960.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatinSquare.ColumnLatin
public import PaperLib.Combinatorics.LatinSquare.Order4
public import Mathlib.Data.Sym.Sym2

/-!
# Core Definitions for Myrvold Transversal Representation Types and Coloured TRPs

Shared mathematical definitions for `arXiv:2503.10504v2` under standard Lean axioms:
1. Block embeddings (`sigmaIdx`, `omegaIdx`, `whiteSym`, `nonWhiteSym`), order-`4` lower-right
   Latin subsquares (`HasOrder4Subsquare`, `HasOrder4Subsquare.omegaSubsquare`), cell colourings
   (`CellColour`, `decompColour`, `inducedMateColour`), and the canonical order-`4` subsquare
   representatives `omega1` and `omega2`.
2. Myrvold's seven transversal representation types `R, S, T, U, V, W, X` (`MyrvoldType`,
   `MyrvoldType.typeCount`), the `28` unordered pair types (`MyrvoldPairType`), and the `8`
   satisfiable pair types (`IsSatisfiablePairType`).
3. Bundled coloured `10 × 10` Latin squares (`ColouredSquare`), valid Myrvold colourings
   (`ColouredSquare.IsValidColouring`, `ColouredSquare.HasMyrvoldType`), consistent coloured
   transversal representation pairs (`AreColourConsistent`, `IsColouredTRP`,
   `HasMyrvoldPairType`), subsquare consistency (`IsSquareSubsquareConsistentWith`,
   `IsSubsquareConsistentWith`, `IsSubsquareConsistent`), and symmetry-breaking normal form
   (`initialRow1`, `initialRow2`, `initialRow3`, `initialRowColour`,
   `ColouredSquare.IsRowsSorted`, `IsInNormalForm`).
4. Verified Boolean reflection checkers on `Fin 10` for rapid kernel verification of explicit
   `10 × 10` Latin squares and normal-form coloured TRPs.

## Main declarations

- `Papers.«arxiv-2503.10504».CellColour`
- `Papers.«arxiv-2503.10504».HasOrder4Subsquare`
- `Papers.«arxiv-2503.10504».MyrvoldType`
- `Papers.«arxiv-2503.10504».MyrvoldPairType`
- `Papers.«arxiv-2503.10504».IsSatisfiablePairType`
- `Papers.«arxiv-2503.10504».ColouredSquare`
- `Papers.«arxiv-2503.10504».ColouredSquare.IsValidColouring`
- `Papers.«arxiv-2503.10504».ColouredSquare.HasMyrvoldType`
- `Papers.«arxiv-2503.10504».AreColourConsistent`
- `Papers.«arxiv-2503.10504».IsColouredTRP`
- `Papers.«arxiv-2503.10504».IsSubsquareConsistent`
- `Papers.«arxiv-2503.10504».IsInNormalForm`

## Source correspondence

- `main-arxiv.tex` (`arXiv:2503.10504v2`):
  - Section 2.2 (Figure 3, Table 1):
    `CellColour`, `HasOrder4Subsquare`, `decompColour`, `inducedMateColour`, `MyrvoldType`,
    `MyrvoldType.typeCount`, `MyrvoldPairType`, `IsSatisfiablePairType`.
  - Section 4.3: `ColouredSquare`, `ColouredSquare.IsValidColouring`,
    `ColouredSquare.HasMyrvoldType`, `AreColourConsistent`, `IsColouredTRP`,
    `HasMyrvoldPairType`.
  - Section 4.4: `omega1`, `omega2`,
    `IsSquareSubsquareConsistentWith`, `IsSubsquareConsistentWith`, `IsSubsquareConsistent`.
  - Section 4.5 (Definition 3):
    `initialRow1`, `initialRow2`, `initialRow3`, `initialRowColour`,
    `ColouredSquare.IsRowsSorted`, `IsInNormalForm`, `row_lex_lt_iff_col_zero_lt`.
-/

public section

namespace Papers.arxiv_2503_10504

open LatinSquare

/-! ### Cell colours, index embeddings, and order-4 subsquares -/

/-- The three cell colours (`white`, `light`, `dark`) used in Myrvold's decomposition of a
`10 × 10` Latin square with a `4 × 4` subsquare and its transversal representations. -/
inductive CellColour : Type
  | white
  | light
  | dark
  deriving DecidableEq, Repr

/-- Explicit `3`-element `Fintype` structure on `CellColour`. -/
instance instFintypeCellColour : Fintype CellColour where
  elems := {.white, .light, .dark}
  complete c := by cases c <;> decide

@[simp] lemma card_cellColour : Fintype.card CellColour = 3 := by rfl

/-- Embedding of `Fin 6` as the first six indices `{0, 1, 2, 3, 4, 5}` in `Fin 10`. -/
@[expose] def sigmaIdx (i : Fin 6) : Fin 10 := ⟨i.val, by omega⟩

lemma sigmaIdx_def (i : Fin 6) : sigmaIdx i = ⟨i.val, by omega⟩ := by rfl
@[simp] lemma sigmaIdx_val (i : Fin 6) : (sigmaIdx i).val = i.val := by rfl

/-- `sigmaIdx` is injective. -/
theorem sigmaIdx_injective : Function.Injective sigmaIdx := by
  intro a b h
  exact Fin.ext (by simpa using congrArg Fin.val h)

@[simp] lemma sigmaIdx_inj {a b : Fin 6} : sigmaIdx a = sigmaIdx b ↔ a = b :=
  sigmaIdx_injective.eq_iff

/-- Embedding of `Fin 4` as the last four indices `{6, 7, 8, 9}` in `Fin 10`. -/
@[expose] def omegaIdx (i : Fin 4) : Fin 10 := ⟨6 + i.val, by omega⟩

lemma omegaIdx_def (i : Fin 4) : omegaIdx i = ⟨6 + i.val, by omega⟩ := by rfl
@[simp] lemma omegaIdx_val (i : Fin 4) : (omegaIdx i).val = 6 + i.val := by rfl

/-- `omegaIdx` is injective. -/
theorem omegaIdx_injective : Function.Injective omegaIdx := by
  intro a b h
  have hv : 6 + a.val = 6 + b.val := by simpa using congrArg Fin.val h
  exact Fin.ext (by omega)

@[simp] lemma omegaIdx_inj {a b : Fin 4} : omegaIdx a = omegaIdx b ↔ a = b :=
  omegaIdx_injective.eq_iff

/-- Embedding of `Fin 4` as the four white symbols `{0, 1, 2, 3}` in `Fin 10`. -/
@[expose] def whiteSym (s : Fin 4) : Fin 10 := ⟨s.val, by omega⟩

lemma whiteSym_def (s : Fin 4) : whiteSym s = ⟨s.val, by omega⟩ := by rfl
@[simp] lemma whiteSym_val (s : Fin 4) : (whiteSym s).val = s.val := by rfl

/-- `whiteSym` is injective. -/
theorem whiteSym_injective : Function.Injective whiteSym := by
  intro a b h
  exact Fin.ext (by simpa using congrArg Fin.val h)

@[simp] lemma whiteSym_inj {a b : Fin 4} : whiteSym a = whiteSym b ↔ a = b :=
  whiteSym_injective.eq_iff

/-- Embedding of `Fin 6` as the six non-white symbols `{4, 5, 6, 7, 8, 9}` in `Fin 10`. -/
@[expose] def nonWhiteSym (s : Fin 6) : Fin 10 := ⟨4 + s.val, by omega⟩

lemma nonWhiteSym_def (s : Fin 6) : nonWhiteSym s = ⟨4 + s.val, by omega⟩ := by rfl
@[simp] lemma nonWhiteSym_val (s : Fin 6) : (nonWhiteSym s).val = 4 + s.val := by rfl

/-- `nonWhiteSym` is injective. -/
theorem nonWhiteSym_injective : Function.Injective nonWhiteSym := by
  intro a b h
  have hv : 4 + a.val = 4 + b.val := by simpa using congrArg Fin.val h
  exact Fin.ext (by omega)

@[simp] lemma nonWhiteSym_inj {a b : Fin 6} : nonWhiteSym a = nonWhiteSym b ↔ a = b :=
  nonWhiteSym_injective.eq_iff

/-- A `10 × 10` Latin square `L` contains the standard lower-right `4 × 4` Latin subsquare `Ω`
when every cell `(6 + i, 6 + j)` (`i, j : Fin 4`) takes a symbol in `{0, 1, 2, 3}`. -/
def HasOrder4Subsquare (L : LatinSquare (Fin 10)) : Prop :=
  ∀ i j : Fin 4, (L (omegaIdx i) (omegaIdx j)).val < 4

lemma hasOrder4Subsquare_def (L : LatinSquare (Fin 10)) :
    HasOrder4Subsquare L = ∀ i j : Fin 4, (L (omegaIdx i) (omegaIdx j)).val < 4 := by rfl

@[simp] lemma hasOrder4Subsquare_iff {L : LatinSquare (Fin 10)} :
    HasOrder4Subsquare L ↔ ∀ i j : Fin 4, (L (omegaIdx i) (omegaIdx j)).val < 4 := by rfl

/-- Extract the lower-right `4 × 4` Latin subsquare `Ω : LatinSquare (Fin 4)` from a `10 × 10`
Latin square `L` satisfying `HasOrder4Subsquare L`. -/
def HasOrder4Subsquare.omegaSubsquare {L : LatinSquare (Fin 10)} (hL : HasOrder4Subsquare L) :
    LatinSquare (Fin 4) where
  toFun i j := ⟨(L (omegaIdx i) (omegaIdx j)).val, hL i j⟩
  row_bijective i := Finite.injective_iff_bijective.mp fun a b hab ↦ by
    have hv : L (omegaIdx i) (omegaIdx a) = L (omegaIdx i) (omegaIdx b) :=
      Fin.ext (by simpa using congrArg Fin.val hab)
    exact omegaIdx_injective (L.row_injective (omegaIdx i) hv)
  col_bijective j := Finite.injective_iff_bijective.mp fun a b hab ↦ by
    have hv : L (omegaIdx a) (omegaIdx j) = L (omegaIdx b) (omegaIdx j) :=
      Fin.ext (by simpa using congrArg Fin.val hab)
    exact omegaIdx_injective (L.col_injective (omegaIdx j) hv)

@[simp] lemma HasOrder4Subsquare.omegaSubsquare_val {L : LatinSquare (Fin 10)}
    (hL : HasOrder4Subsquare L) (i j : Fin 4) :
    (hL.omegaSubsquare i j).val = (L (omegaIdx i) (omegaIdx j)).val := by rfl

@[simp] lemma HasOrder4Subsquare.whiteSym_omegaSubsquare_apply {L : LatinSquare (Fin 10)}
    (hL : HasOrder4Subsquare L) (i j : Fin 4) :
    whiteSym (hL.omegaSubsquare i j) = L (omegaIdx i) (omegaIdx j) := by
  ext; simp

/-- Decomposition cell colouring of a `10 × 10` Latin square `L`: symbols in `{0, 1, 2, 3}` are
`white`, cells in the upper-left `6 × 6` block `Σ` with symbols in `{4, ..., 9}` are `dark`, and
all remaining cells (in `Δ` and `Γ`) are `light`. -/
def decompColour (L : LatinSquare (Fin 10)) (r c : Fin 10) : CellColour :=
  if (L r c).val < 4 then .white
  else if r.val < 6 ∧ c.val < 6 then .dark
  else .light

lemma decompColour_def (L : LatinSquare (Fin 10)) (r c : Fin 10) :
    decompColour L r c =
      if (L r c).val < 4 then .white
      else if r.val < 6 ∧ c.val < 6 then .dark
      else .light := by rfl

@[simp] lemma decompColour_eq_white_iff {L : LatinSquare (Fin 10)} {r c : Fin 10} :
    decompColour L r c = .white ↔ (L r c).val < 4 := by
  rw [decompColour_def]; split_ifs with h1 h2 <;> simp [h1]

@[simp] lemma decompColour_eq_dark_iff {L : LatinSquare (Fin 10)} {r c : Fin 10} :
    decompColour L r c = .dark ↔ 4 ≤ (L r c).val ∧ r.val < 6 ∧ c.val < 6 := by
  rw [decompColour_def]
  split_ifs with h1 h2
  · simp; omega
  · simp [h2]; omega
  · simp only [false_iff]; omega

@[simp] lemma decompColour_eq_light_iff {L : LatinSquare (Fin 10)} {r c : Fin 10} :
    decompColour L r c = .light ↔ 4 ≤ (L r c).val ∧ (6 ≤ r.val ∨ 6 ≤ c.val) := by
  rw [decompColour_def]
  split_ifs with h1 h2
  · simp; omega
  · simp only [false_iff]; omega
  · simp only [true_iff]; omega

/-- Cell colouring induced on a square `P` from a `10 × 10` square `L`: cell `(i, j)` of `P`
inherits the `decompColour` of the unique cell `(r, j)` in column `j` of `L` with
`L r j = P i j`. -/
noncomputable def inducedMateColour (P L : LatinSquare (Fin 10)) (i j : Fin 10) : CellColour :=
  decompColour L (L.rdiv (P i j) j) j

lemma inducedMateColour_def (P L : LatinSquare (Fin 10)) :
    inducedMateColour P L = fun i j ↦ decompColour L (L.rdiv (P i j) j) j := by rfl

@[simp] lemma inducedMateColour_apply (P L : LatinSquare (Fin 10)) (i j : Fin 10) :
    inducedMateColour P L i j = decompColour L (L.rdiv (P i j) j) j := by rfl

/-- Canonical cyclic order-`4` Latin square `Ω₁ = LatinSquare.order4Rep 0` ($\mathbb{Z}/4\mathbb{Z}$
addition table). -/
@[expose] def omega1 : LatinSquare (Fin 4) := LatinSquare.order4Rep 0

lemma omega1_def : omega1 = LatinSquare.order4Rep 0 := by rfl
@[simp] lemma omega1_apply (i j : Fin 4) : omega1 i j = i + j := by rfl

/-- Canonical Klein four-group order-`4` Latin square `Ω₂ = LatinSquare.order4Rep 1`
($\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ addition table). -/
@[expose] def omega2 : LatinSquare (Fin 4) := LatinSquare.order4Rep 1

lemma omega2_def : omega2 = LatinSquare.order4Rep 1 := by rfl
@[simp] lemma omega2_apply (i j : Fin 4) : omega2 i j = LatinSquare.order4RepOneTable i j := by rfl

/-! ### Myrvold's 7 transversal representation types and 28 pair types -/

/-- Myrvold's seven transversal representation types `R, S, T, U, V, W, X` for a transversal
representation of a `10 × 10` Latin square containing a `4 × 4` Latin subsquare. -/
inductive MyrvoldType : Type
  | R | S | T | U | V | W | X
  deriving DecidableEq, Repr

/-- Explicit `7`-element `Fintype` structure on `MyrvoldType`. -/
instance instFintypeMyrvoldType : Fintype MyrvoldType where
  elems := {.R, .S, .T, .U, .V, .W, .X}
  complete mt := by cases mt <;> decide

@[simp] lemma card_myrvoldType : Fintype.card MyrvoldType = 7 := by rfl

/-- Multiplicity vector `(n₁, n₂, n₃, n₄)` (indexed by `m : Fin 4` corresponding to form
`p_{m+1}`) for each of Myrvold's seven transversal representation types. -/
@[expose] def MyrvoldType.typeCount : MyrvoldType → Fin 4 → ℕ
  | .R => ![8, 0, 0, 2]
  | .S => ![7, 0, 3, 0]
  | .T => ![7, 1, 1, 1]
  | .U => ![6, 2, 2, 0]
  | .V => ![6, 3, 0, 1]
  | .W => ![5, 4, 1, 0]
  | .X => ![4, 6, 0, 0]

lemma MyrvoldType.typeCount_def (mt : MyrvoldType) :
    mt.typeCount = match mt with
      | .R => ![8, 0, 0, 2] | .S => ![7, 0, 3, 0] | .T => ![7, 1, 1, 1]
      | .U => ![6, 2, 2, 0] | .V => ![6, 3, 0, 1] | .W => ![5, 4, 1, 0]
      | .X => ![4, 6, 0, 0] := by cases mt <;> rfl

/-- Sorted row transversal type `k ∈ {1, 2, 3, 4}` at row `i : Fin 10` when rows of a square of
Myrvold type `mt` are arranged in nondecreasing order of transversal form `p_k`. -/
@[expose] def MyrvoldType.sortedRowType (mt : MyrvoldType) (i : Fin 10) : ℕ :=
  if i.val < mt.typeCount 0 then 1
  else if i.val < mt.typeCount 0 + mt.typeCount 1 then 2
  else if i.val < mt.typeCount 0 + mt.typeCount 1 + mt.typeCount 2 then 3
  else 4

lemma MyrvoldType.sortedRowType_def (mt : MyrvoldType) (i : Fin 10) :
    mt.sortedRowType i =
      if i.val < mt.typeCount 0 then 1
      else if i.val < mt.typeCount 0 + mt.typeCount 1 then 2
      else if i.val < mt.typeCount 0 + mt.typeCount 1 + mt.typeCount 2 then 3
      else 4 := by rfl

/-- Unordered pair of Myrvold transversal representation types (`28` unordered pairs in total). -/
abbrev MyrvoldPairType : Type := Sym2 MyrvoldType

/-- The `8` unordered Myrvold pair types `(S,X), (U,U), (U,W), (U,X), (V,X), (W,W), (W,X), (X,X)`
that admit coloured `10 × 10` transversal representation pairs. -/
def IsSatisfiablePairType (p : MyrvoldPairType) : Prop :=
  p = s(.S, .X) ∨ p = s(.U, .U) ∨ p = s(.U, .W) ∨ p = s(.U, .X) ∨
    p = s(.V, .X) ∨ p = s(.W, .W) ∨ p = s(.W, .X) ∨ p = s(.X, .X)

lemma isSatisfiablePairType_def (p : MyrvoldPairType) :
    IsSatisfiablePairType p =
      (p = s(.S, .X) ∨ p = s(.U, .U) ∨ p = s(.U, .W) ∨ p = s(.U, .X) ∨
        p = s(.V, .X) ∨ p = s(.W, .W) ∨ p = s(.W, .X) ∨ p = s(.X, .X)) := by rfl

@[simp] lemma isSatisfiablePairType_iff {p : MyrvoldPairType} :
    IsSatisfiablePairType p ↔
      p = s(.S, .X) ∨ p = s(.U, .U) ∨ p = s(.U, .W) ∨ p = s(.U, .X) ∨
        p = s(.V, .X) ∨ p = s(.W, .W) ∨ p = s(.W, .X) ∨ p = s(.X, .X) := by rfl

/-- Decidability of `IsSatisfiablePairType`. -/
instance instDecidablePredIsSatisfiablePairType : DecidablePred IsSatisfiablePairType :=
  fun p ↦ by rw [isSatisfiablePairType_iff]; infer_instance

/-! ### Coloured squares, coloured TRPs, subsquare consistency, and normal form -/

/-- A `10 × 10` Latin square equipped with a cell colouring `Fin 10 → Fin 10 → CellColour`. -/
@[ext]
structure ColouredSquare : Type where
  /-- The underlying `10 × 10` Latin square on `Fin 10`. -/
  sq : LatinSquare (Fin 10)
  /-- The cell colour (`white`, `light`, or `dark`) at `(i, j)`. -/
  col : Fin 10 → Fin 10 → CellColour

/-- Number `k ∈ {0, ..., 4}` of `white` entries in the last four columns `{6, 7, 8, 9}` of row `i`
(identifying the transversal form `p_k` of row `i`). -/
def ColouredSquare.rowOmegaWhiteCount (P : ColouredSquare) (i : Fin 10) : ℕ :=
  ((Finset.univ : Finset (Fin 4)).filter fun j ↦ P.col i (omegaIdx j) = .white).card

lemma ColouredSquare.rowOmegaWhiteCount_def (P : ColouredSquare) (i : Fin 10) :
    P.rowOmegaWhiteCount i =
      ((Finset.univ : Finset (Fin 4)).filter fun j ↦ P.col i (omegaIdx j) = .white).card := by rfl

/-- Number of `dark` entries in the first six columns `{0, ..., 5}` of row `i`. -/
def ColouredSquare.rowDarkCount (P : ColouredSquare) (i : Fin 10) : ℕ :=
  ((Finset.univ : Finset (Fin 6)).filter fun j ↦ P.col i (sigmaIdx j) = .dark).card

lemma ColouredSquare.rowDarkCount_def (P : ColouredSquare) (i : Fin 10) :
    P.rowDarkCount i =
      ((Finset.univ : Finset (Fin 6)).filter fun j ↦ P.col i (sigmaIdx j) = .dark).card := by rfl

/-- Number of `dark` entries in column `sigmaIdx j` (`j : Fin 6`). -/
def ColouredSquare.colDarkCount (P : ColouredSquare) (j : Fin 6) : ℕ :=
  ((Finset.univ : Finset (Fin 10)).filter fun i ↦ P.col i (sigmaIdx j) = .dark).card

lemma ColouredSquare.colDarkCount_def (P : ColouredSquare) (j : Fin 6) :
    P.colDarkCount j =
      ((Finset.univ : Finset (Fin 10)).filter fun i ↦ P.col i (sigmaIdx j) = .dark).card := by rfl

/-- A coloured `10 × 10` Latin square `P` has a valid Myrvold colouring when:
1. a cell `(i, j)` is `white` iff its symbol is in `{0, 1, 2, 3}`,
2. no `dark` cell occurs in the last four columns `{6, 7, 8, 9}`,
3. each of the first six columns `{0, ..., 5}` contains `2` `dark` cells, and
4. every row `i` has `k ≥ 1` `white` cells in `{6, 7, 8, 9}` and `2k - 2` `dark` cells in
   `{0, ..., 5}`. -/
def ColouredSquare.IsValidColouring (P : ColouredSquare) : Prop :=
  (∀ i j : Fin 10, P.col i j = .white ↔ (P.sq i j).val < 4) ∧
    (∀ (i : Fin 10) (j : Fin 4), P.col i (omegaIdx j) ≠ .dark) ∧
    (∀ j : Fin 6, P.colDarkCount j = 2) ∧
    ∀ i : Fin 10, 1 ≤ P.rowOmegaWhiteCount i ∧ P.rowDarkCount i = 2 * P.rowOmegaWhiteCount i - 2

lemma ColouredSquare.isValidColouring_def (P : ColouredSquare) :
    P.IsValidColouring =
      ((∀ i j : Fin 10, P.col i j = .white ↔ (P.sq i j).val < 4) ∧
        (∀ (i : Fin 10) (j : Fin 4), P.col i (omegaIdx j) ≠ .dark) ∧
        (∀ j : Fin 6, P.colDarkCount j = 2) ∧
        ∀ i : Fin 10,
          1 ≤ P.rowOmegaWhiteCount i ∧ P.rowDarkCount i = 2 * P.rowOmegaWhiteCount i - 2) := by rfl

@[simp] lemma ColouredSquare.isValidColouring_iff {P : ColouredSquare} :
    P.IsValidColouring ↔
      (∀ i j : Fin 10, P.col i j = .white ↔ (P.sq i j).val < 4) ∧
        (∀ (i : Fin 10) (j : Fin 4), P.col i (omegaIdx j) ≠ .dark) ∧
        (∀ j : Fin 6, P.colDarkCount j = 2) ∧
        ∀ i : Fin 10,
          1 ≤ P.rowOmegaWhiteCount i ∧ P.rowDarkCount i = 2 * P.rowOmegaWhiteCount i - 2 := by rfl

/-- Every `dark` cell of a validly coloured square has symbol in `{4, ..., 9}` and column `< 6`. -/
theorem ColouredSquare.IsValidColouring.dark_bounds {P : ColouredSquare}
    (hP : P.IsValidColouring) {i j : Fin 10} (hd : P.col i j = .dark) :
    4 ≤ (P.sq i j).val ∧ j.val < 6 := by
  obtain ⟨hw, hnodark, -, -⟩ := hP
  refine ⟨?_, ?_⟩
  · by_contra hlt
    have hwhite : P.col i j = .white := (hw i j).mpr (by omega)
    exact absurd (hd.symm.trans hwhite) (by decide)
  · by_contra hge
    have hj : j = omegaIdx ⟨j.val - 6, by omega⟩ := Fin.ext (by simp; omega)
    exact hnodark i ⟨j.val - 6, by omega⟩ (hj ▸ hd)

/-- Every row `i` of a validly coloured square has `1 ≤ rowOmegaWhiteCount i ≤ 4`. -/
theorem ColouredSquare.IsValidColouring.rowOmegaWhiteCount_bounds {P : ColouredSquare}
    (hP : P.IsValidColouring) (i : Fin 10) :
    1 ≤ P.rowOmegaWhiteCount i ∧ P.rowOmegaWhiteCount i ≤ 4 := by
  refine ⟨(hP.2.2.2 i).1, ?_⟩
  rw [rowOmegaWhiteCount_def]
  exact le_trans (Finset.card_le_univ _) (by decide)

/-- A coloured square `P` conforms to Myrvold type `mt` when `P.IsValidColouring` holds and for
each `m : Fin 4`, the number of rows of form `p_{m+1}` equals `mt.typeCount m`. -/
def ColouredSquare.HasMyrvoldType (P : ColouredSquare) (mt : MyrvoldType) : Prop :=
  P.IsValidColouring ∧
    ∀ m : Fin 4,
      ((Finset.univ : Finset (Fin 10)).filter fun i ↦ P.rowOmegaWhiteCount i = m.val + 1).card =
        mt.typeCount m

lemma ColouredSquare.hasMyrvoldType_def (P : ColouredSquare) (mt : MyrvoldType) :
    P.HasMyrvoldType mt =
      (P.IsValidColouring ∧
        ∀ m : Fin 4,
          ((Finset.univ : Finset (Fin 10)).filter
            fun i ↦ P.rowOmegaWhiteCount i = m.val + 1).card = mt.typeCount m) := by rfl

@[simp] lemma ColouredSquare.hasMyrvoldType_iff {P : ColouredSquare} {mt : MyrvoldType} :
    P.HasMyrvoldType mt ↔
      P.IsValidColouring ∧
        ∀ m : Fin 4,
          ((Finset.univ : Finset (Fin 10)).filter
            fun i ↦ P.rowOmegaWhiteCount i = m.val + 1).card = mt.typeCount m := by rfl

/-- Two coloured squares `P, Q` have consistent dark colourings across the first six columns when
matching symbols in the same column `j < 6` receive the same dark status. -/
def AreColourConsistent (P Q : ColouredSquare) : Prop :=
  ∀ (i i' : Fin 10) (j : Fin 6),
    P.sq i (sigmaIdx j) = Q.sq i' (sigmaIdx j) →
      (P.col i (sigmaIdx j) = .dark ↔ Q.col i' (sigmaIdx j) = .dark)

lemma areColourConsistent_def (P Q : ColouredSquare) :
    AreColourConsistent P Q =
      ∀ (i i' : Fin 10) (j : Fin 6),
        P.sq i (sigmaIdx j) = Q.sq i' (sigmaIdx j) →
          (P.col i (sigmaIdx j) = .dark ↔ Q.col i' (sigmaIdx j) = .dark) := by rfl

@[simp] lemma areColourConsistent_iff {P Q : ColouredSquare} :
    AreColourConsistent P Q ↔
      ∀ (i i' : Fin 10) (j : Fin 6),
        P.sq i (sigmaIdx j) = Q.sq i' (sigmaIdx j) →
          (P.col i (sigmaIdx j) = .dark ↔ Q.col i' (sigmaIdx j) = .dark) := by rfl

/-- Symmetry of `AreColourConsistent`. -/
theorem AreColourConsistent.symm {P Q : ColouredSquare} (h : AreColourConsistent P Q) :
    AreColourConsistent Q P :=
  fun i i' j heq ↦ (h i' i j heq.symm).symm

/-- `(P, Q)` is a consistent coloured transversal representation pair (coloured TRP) when both `P`
and `Q` are validly coloured, `(P.sq, Q.sq)` is a TRP, and `AreColourConsistent P Q` holds. -/
def IsColouredTRP (P Q : ColouredSquare) : Prop :=
  P.IsValidColouring ∧ Q.IsValidColouring ∧
    P.sq.toColLatinSquare.IsTRP Q.sq.toColLatinSquare ∧ AreColourConsistent P Q

lemma isColouredTRP_def (P Q : ColouredSquare) :
    IsColouredTRP P Q =
      (P.IsValidColouring ∧ Q.IsValidColouring ∧
        P.sq.toColLatinSquare.IsTRP Q.sq.toColLatinSquare ∧ AreColourConsistent P Q) := by rfl

@[simp] lemma isColouredTRP_iff {P Q : ColouredSquare} :
    IsColouredTRP P Q ↔
      P.IsValidColouring ∧ Q.IsValidColouring ∧
        P.sq.toColLatinSquare.IsTRP Q.sq.toColLatinSquare ∧ AreColourConsistent P Q := by rfl

/-- Symmetry of `IsColouredTRP`. -/
theorem IsColouredTRP.symm {P Q : ColouredSquare} (h : IsColouredTRP P Q) : IsColouredTRP Q P :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩

/-- `(P, Q)` has unordered Myrvold pair type `p` when `p = s(mt₁, mt₂)` with `P` of type `mt₁` and
`Q` of type `mt₂`. -/
def HasMyrvoldPairType (P Q : ColouredSquare) (p : MyrvoldPairType) : Prop :=
  ∃ mt₁ mt₂ : MyrvoldType, p = s(mt₁, mt₂) ∧ P.HasMyrvoldType mt₁ ∧ Q.HasMyrvoldType mt₂

lemma hasMyrvoldPairType_def (P Q : ColouredSquare) (p : MyrvoldPairType) :
    HasMyrvoldPairType P Q p =
      ∃ mt₁ mt₂ : MyrvoldType, p = s(mt₁, mt₂) ∧ P.HasMyrvoldType mt₁ ∧ Q.HasMyrvoldType mt₂ := by
  rfl

@[simp] lemma hasMyrvoldPairType_iff {P Q : ColouredSquare} {p : MyrvoldPairType} :
    HasMyrvoldPairType P Q p ↔
      ∃ mt₁ mt₂ : MyrvoldType, p = s(mt₁, mt₂) ∧ P.HasMyrvoldType mt₁ ∧ Q.HasMyrvoldType mt₂ := by
  rfl

/-- A `10 × 10` square `S` is subsquare-consistent with a `4 × 4` square `Ω` when no row `i` of `S`
agrees in columns `{6, 7, 8, 9}` with two distinct entries from the same row `r` of `Ω`. -/
def IsSquareSubsquareConsistentWith (S : LatinSquare (Fin 10)) (Ω : LatinSquare (Fin 4)) : Prop :=
  ∀ (i : Fin 10) (r c₁ c₂ : Fin 4),
    S i (omegaIdx c₁) = whiteSym (Ω r c₁) →
      S i (omegaIdx c₂) = whiteSym (Ω r c₂) → c₁ = c₂

lemma isSquareSubsquareConsistentWith_def (S : LatinSquare (Fin 10)) (Ω : LatinSquare (Fin 4)) :
    IsSquareSubsquareConsistentWith S Ω =
      ∀ (i : Fin 10) (r c₁ c₂ : Fin 4),
        S i (omegaIdx c₁) = whiteSym (Ω r c₁) →
          S i (omegaIdx c₂) = whiteSym (Ω r c₂) → c₁ = c₂ := by rfl

@[simp] lemma isSquareSubsquareConsistentWith_iff {S : LatinSquare (Fin 10)}
    {Ω : LatinSquare (Fin 4)} :
    IsSquareSubsquareConsistentWith S Ω ↔
      ∀ (i : Fin 10) (r c₁ c₂ : Fin 4),
        S i (omegaIdx c₁) = whiteSym (Ω r c₁) →
          S i (omegaIdx c₂) = whiteSym (Ω r c₂) → c₁ = c₂ := by rfl

/-- Pairwise subsquare consistency of `(P, Q)` with a common `4 × 4` subsquare `Ω`. -/
def IsSubsquareConsistentWith (P Q : LatinSquare (Fin 10)) (Ω : LatinSquare (Fin 4)) : Prop :=
  IsSquareSubsquareConsistentWith P Ω ∧ IsSquareSubsquareConsistentWith Q Ω

lemma isSubsquareConsistentWith_def (P Q : LatinSquare (Fin 10)) (Ω : LatinSquare (Fin 4)) :
    IsSubsquareConsistentWith P Q Ω =
      (IsSquareSubsquareConsistentWith P Ω ∧ IsSquareSubsquareConsistentWith Q Ω) := by rfl

@[simp] lemma isSubsquareConsistentWith_iff {P Q : LatinSquare (Fin 10)}
    {Ω : LatinSquare (Fin 4)} :
    IsSubsquareConsistentWith P Q Ω ↔
      IsSquareSubsquareConsistentWith P Ω ∧ IsSquareSubsquareConsistentWith Q Ω := by rfl

/-- `(P, Q)` is subsquare-consistent when it is simultaneously consistent with `omega1` or
simultaneously consistent with `omega2`. -/
def IsSubsquareConsistent (P Q : LatinSquare (Fin 10)) : Prop :=
  IsSubsquareConsistentWith P Q omega1 ∨ IsSubsquareConsistentWith P Q omega2

lemma isSubsquareConsistent_def (P Q : LatinSquare (Fin 10)) :
    IsSubsquareConsistent P Q =
      (IsSubsquareConsistentWith P Q omega1 ∨ IsSubsquareConsistentWith P Q omega2) := by rfl

@[simp] lemma isSubsquareConsistent_iff {P Q : LatinSquare (Fin 10)} :
    IsSubsquareConsistent P Q ↔
      IsSubsquareConsistentWith P Q omega1 ∨ IsSubsquareConsistentWith P Q omega2 := by rfl

/-! ### Normal form (Definition 3) and lexicographic row order -/

/-- First candidate initial row `[0, 1, 2, 4, 5, 6, 3, 7, 8, 9]` in normal form. -/
@[expose] def initialRow1 : Fin 10 → Fin 10 := ![0, 1, 2, 4, 5, 6, 3, 7, 8, 9]

/-- Second candidate initial row `[0, 1, 3, 4, 5, 6, 2, 7, 8, 9]` in normal form. -/
@[expose] def initialRow2 : Fin 10 → Fin 10 := ![0, 1, 3, 4, 5, 6, 2, 7, 8, 9]

/-- Third candidate initial row `[0, 2, 3, 4, 5, 6, 1, 7, 8, 9]` in normal form. -/
@[expose] def initialRow3 : Fin 10 → Fin 10 := ![0, 2, 3, 4, 5, 6, 1, 7, 8, 9]

/-- Canonical cell-colour pattern `[w, w, w, l, l, l, w, l, l, l]` of row `0` of `P` in normal
form. -/
@[expose] def initialRowColour : Fin 10 → CellColour :=
  ![.white, .white, .white, .light, .light, .light, .white, .light, .light, .light]

/-- The rows of a coloured square `P` are sorted by transversal type `p_k` and, within each
transversal type, in strictly increasing lexicographic order. -/
def ColouredSquare.IsRowsSorted (P : ColouredSquare) : Prop :=
  (∀ i i' : Fin 10, i ≤ i' → P.rowOmegaWhiteCount i ≤ P.rowOmegaWhiteCount i') ∧
    ∀ i i' : Fin 10, i < i' → P.rowOmegaWhiteCount i = P.rowOmegaWhiteCount i' →
      List.Lex (· < ·) (List.ofFn (P.sq i)) (List.ofFn (P.sq i'))

lemma ColouredSquare.isRowsSorted_def (P : ColouredSquare) :
    P.IsRowsSorted =
      ((∀ i i' : Fin 10, i ≤ i' → P.rowOmegaWhiteCount i ≤ P.rowOmegaWhiteCount i') ∧
        ∀ i i' : Fin 10, i < i' → P.rowOmegaWhiteCount i = P.rowOmegaWhiteCount i' →
          List.Lex (· < ·) (List.ofFn (P.sq i)) (List.ofFn (P.sq i'))) := by rfl

@[simp] lemma ColouredSquare.isRowsSorted_iff {P : ColouredSquare} :
    P.IsRowsSorted ↔
      (∀ i i' : Fin 10, i ≤ i' → P.rowOmegaWhiteCount i ≤ P.rowOmegaWhiteCount i') ∧
        ∀ i i' : Fin 10, i < i' → P.rowOmegaWhiteCount i = P.rowOmegaWhiteCount i' →
          List.Lex (· < ·) (List.ofFn (P.sq i)) (List.ofFn (P.sq i')) := by rfl

/-- Because column `0` of a Latin square is injective, two distinct rows `i ≠ i'` of any
`S : LatinSquare (Fin (n + 1))` are in strictly increasing lexicographic order if and only if
`S i 0 < S i' 0`. -/
theorem row_lex_lt_iff_col_zero_lt {n : ℕ} (S : LatinSquare (Fin (n + 1))) {i i' : Fin (n + 1)}
    (hne : i ≠ i') :
    List.Lex (· < ·) (List.ofFn (S i)) (List.ofFn (S i')) ↔ S i 0 < S i' 0 := by
  rw [List.ofFn_succ, List.ofFn_succ]
  refine ⟨fun h ↦ ?_, fun h ↦ List.Lex.rel h⟩
  generalize ha : S i 0 = a at h
  generalize hb : S i' 0 = b at h
  cases h with
  | rel hlt => exact hlt
  | cons _ => exact absurd (S.col_injective 0 (ha.trans hb.symm)) hne

/-- A coloured TRP `(P, Q)` is in normal form when the rows of `P` and `Q` are sorted by
transversal type and lexicographically within each type, and row `0` of `P` has colour pattern
`initialRowColour` and symbol vector `initialRow1`, `initialRow2`, or `initialRow3`. -/
def IsInNormalForm (P Q : ColouredSquare) : Prop :=
  P.IsRowsSorted ∧ Q.IsRowsSorted ∧ P.col 0 = initialRowColour ∧
    (P.sq 0 = initialRow1 ∨ P.sq 0 = initialRow2 ∨ P.sq 0 = initialRow3)

lemma isInNormalForm_def (P Q : ColouredSquare) :
    IsInNormalForm P Q =
      (P.IsRowsSorted ∧ Q.IsRowsSorted ∧ P.col 0 = initialRowColour ∧
        (P.sq 0 = initialRow1 ∨ P.sq 0 = initialRow2 ∨ P.sq 0 = initialRow3)) := by rfl

@[simp] lemma isInNormalForm_iff {P Q : ColouredSquare} :
    IsInNormalForm P Q ↔
      P.IsRowsSorted ∧ Q.IsRowsSorted ∧ P.col 0 = initialRowColour ∧
        (P.sq 0 = initialRow1 ∨ P.sq 0 = initialRow2 ∨ P.sq 0 = initialRow3) := by rfl

/-! ### Verified Boolean reflection checkers for explicit `10 × 10` witnesses -/

/-- Decidable Boolean check that a `Fin 10 → Fin 10 → Fin 10` table has duplicate-free rows and
columns. -/
@[expose] def checkLatin10 (M : Fin 10 → Fin 10 → Fin 10) : Bool :=
  (List.finRange 10).all (fun i ↦ decide ((List.finRange 10).map (M i)).Nodup) &&
    (List.finRange 10).all (fun j ↦ decide ((List.finRange 10).map (fun i ↦ M i j)).Nodup)

/-- Construct a `LatinSquare (Fin 10)` from `checkLatin10 M = true`. -/
def latinSquareOfCheck10 (M : Fin 10 → Fin 10 → Fin 10) (h : checkLatin10 M = true) :
    LatinSquare (Fin 10) where
  toFun := M
  row_bijective i := Finite.injective_iff_bijective.mp fun a b hab ↦ by
    have h1 : ((List.finRange 10).map (M i)).Nodup := by
      have hall := (Bool.and_eq_true _ _).mp h |>.1
      rw [List.all_eq_true] at hall
      exact of_decide_eq_true (hall i (List.mem_finRange i))
    exact ((List.nodup_map_iff_inj_on (List.nodup_finRange 10)).mp h1)
      a (List.mem_finRange a) b (List.mem_finRange b) hab
  col_bijective j := Finite.injective_iff_bijective.mp fun a b hab ↦ by
    have h2 : ((List.finRange 10).map (fun i ↦ M i j)).Nodup := by
      have hall := (Bool.and_eq_true _ _).mp h |>.2
      rw [List.all_eq_true] at hall
      exact of_decide_eq_true (hall j (List.mem_finRange j))
    exact ((List.nodup_map_iff_inj_on (List.nodup_finRange 10)).mp h2)
      a (List.mem_finRange a) b (List.mem_finRange b) hab

@[simp] lemma latinSquareOfCheck10_apply (M : Fin 10 → Fin 10 → Fin 10)
    (h : checkLatin10 M = true) (i j : Fin 10) :
    latinSquareOfCheck10 M h i j = M i j := by rfl

/-- Boolean check that `P * Z = Q` in `ColLatinSquare (Fin 10)`, certifying `IsTRP` and
orthogonality of `(Z, Q)`. -/
@[expose] def checkMulEq10 (P Z Q : Fin 10 → Fin 10 → Fin 10) : Bool :=
  (List.finRange 10).all fun i ↦ (List.finRange 10).all fun j ↦ P (Z i j) j == Q i j

/-- If `checkMulEq10 P Z Q = true` for `LatinSquare (Fin 10)`s `P, Z, Q`, then
`P.toColLatinSquare * Z.toColLatinSquare = Q.toColLatinSquare`, `(P, Q)` is a TRP, and `Z` is
orthogonal to `Q`. -/
theorem isTRP_and_orthogonal_of_checkMulEq10 (P Z Q : LatinSquare (Fin 10))
    (h : checkMulEq10 P Z Q = true) :
    P.toColLatinSquare * Z.toColLatinSquare = Q.toColLatinSquare ∧
      P.toColLatinSquare.IsTRP Q.toColLatinSquare ∧ Z.Orthogonal Q := by
  have hmul : P.toColLatinSquare * Z.toColLatinSquare = Q.toColLatinSquare := by
    ext i j
    have hall : ∀ i ∈ List.finRange 10, ∀ j ∈ List.finRange 10, (P (Z i j) j == Q i j) = true := by
      simpa [checkMulEq10] using h
    exact eq_of_beq (hall i (List.mem_finRange i) j (List.mem_finRange j))
  refine ⟨hmul, ?_, ?_⟩
  · exact ColLatinSquare.isTRP_iff_exists_isLatin_mul.mpr
      ⟨Z.toColLatinSquare, ColLatinSquare.isLatin_toColLatinSquare Z, hmul⟩
  · rw [← ColLatinSquare.orthogonal_toColLatinSquare_iff, ← hmul]
    exact (ColLatinSquare.isLatin_toColLatinSquare P).orthogonal_of_mul Z.toColLatinSquare

private lemma countP_finRange_eq_card_filter {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    (List.finRange n).countP (fun x ↦ decide (p x)) =
      ((Finset.univ : Finset (Fin n)).filter p).card := by
  rw [Finset.card_filter]
  have hu : (Finset.univ : Finset (Fin n)) = (List.finRange n).toFinset := by
    ext x; simp
  rw [hu, List.sum_toFinset _ (List.nodup_finRange n), List.countP_eq_length_filter]
  induction (List.finRange n) with
  | nil => simp
  | cons a l ih =>
    by_cases hp : p a <;> simp [hp, ih, Nat.add_comm]

/-- Computable row omega-white count via `List.finRange 4`. -/
@[expose] def fastRowOmegaWhite (col : Fin 10 → Fin 10 → CellColour) (i : Fin 10) : ℕ :=
  (List.finRange 4).countP fun j ↦ decide (col i (omegaIdx j) = .white)

private lemma fastRowOmegaWhite_eq (P : ColouredSquare) (i : Fin 10) :
    fastRowOmegaWhite P.col i = P.rowOmegaWhiteCount i :=
  countP_finRange_eq_card_filter (fun j : Fin 4 ↦ P.col i (omegaIdx j) = .white)

/-- Computable row dark count via `List.finRange 6`. -/
@[expose] def fastRowDark (col : Fin 10 → Fin 10 → CellColour) (i : Fin 10) : ℕ :=
  (List.finRange 6).countP fun j ↦ decide (col i (sigmaIdx j) = .dark)

private lemma fastRowDark_eq (P : ColouredSquare) (i : Fin 10) :
    fastRowDark P.col i = P.rowDarkCount i :=
  countP_finRange_eq_card_filter (fun j : Fin 6 ↦ P.col i (sigmaIdx j) = .dark)

/-- Computable column dark count via `List.finRange 10`. -/
@[expose] def fastColDark (col : Fin 10 → Fin 10 → CellColour) (j : Fin 6) : ℕ :=
  (List.finRange 10).countP fun i ↦ decide (col i (sigmaIdx j) = .dark)

private lemma fastColDark_eq (P : ColouredSquare) (j : Fin 6) :
    fastColDark P.col j = P.colDarkCount j :=
  countP_finRange_eq_card_filter (fun i : Fin 10 ↦ P.col i (sigmaIdx j) = .dark)

/-- Boolean check for `ColouredSquare.HasMyrvoldType P mt`. -/
@[expose] def checkHasMyrvoldType10 (M : Fin 10 → Fin 10 → Fin 10)
    (col : Fin 10 → Fin 10 → CellColour) (mt : MyrvoldType) : Bool :=
  ((List.finRange 10).all fun i ↦ (List.finRange 10).all fun j ↦
      decide (col i j = .white ↔ (M i j).val < 4)) &&
    ((List.finRange 10).all fun i ↦ (List.finRange 4).all fun j ↦
      decide (col i (omegaIdx j) ≠ .dark)) &&
    ((List.finRange 6).all fun j ↦ decide (fastColDark col j = 2)) &&
    ((List.finRange 10).all fun i ↦
      let k := fastRowOmegaWhite col i
      decide (1 ≤ k ∧ fastRowDark col i = 2 * k - 2)) &&
    ((List.finRange 4).all fun m ↦
      decide (((List.finRange 10).countP fun i ↦ decide (fastRowOmegaWhite col i = m.val + 1)) =
        mt.typeCount m))

/-- Soundness of `checkHasMyrvoldType10`. -/
theorem hasMyrvoldType_of_check10 (P : ColouredSquare) (mt : MyrvoldType)
    (h : checkHasMyrvoldType10 P.sq P.col mt = true) : P.HasMyrvoldType mt := by
  simp only [checkHasMyrvoldType10, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨⟨fun i j ↦ h1 i (List.mem_finRange i) j (List.mem_finRange j),
    fun i j ↦ h2 i (List.mem_finRange i) j (List.mem_finRange j),
    fun j ↦ ?_, fun i ↦ ?_⟩, fun m ↦ ?_⟩
  · rw [← fastColDark_eq]
    exact h3 j (List.mem_finRange j)
  · rw [← fastRowOmegaWhite_eq, ← fastRowDark_eq]
    exact h4 i (List.mem_finRange i)
  · have hm := h5 m (List.mem_finRange m)
    have hcnt :
        ((List.finRange 10).countP fun i ↦ decide (fastRowOmegaWhite P.col i = m.val + 1)) =
          ((Finset.univ : Finset (Fin 10)).filter
            fun i ↦ P.rowOmegaWhiteCount i = m.val + 1).card := by
      simp_rw [fastRowOmegaWhite_eq]
      exact countP_finRange_eq_card_filter (fun i : Fin 10 ↦ P.rowOmegaWhiteCount i = m.val + 1)
    exact hcnt.symm.trans hm

/-- Computable Boolean check for `AreColourConsistent P Q`. -/
@[expose] def checkColourConsistent10 (M₁ M₂ : Fin 10 → Fin 10 → Fin 10)
    (c₁ c₂ : Fin 10 → Fin 10 → CellColour) : Bool :=
  (List.finRange 10).all fun i ↦ (List.finRange 10).all fun i' ↦
    (List.finRange 6).all fun j ↦
      decide (M₁ i (sigmaIdx j) = M₂ i' (sigmaIdx j) →
        (c₁ i (sigmaIdx j) = .dark ↔ c₂ i' (sigmaIdx j) = .dark))

/-- Soundness of `checkColourConsistent10`. -/
theorem areColourConsistent_of_check10 (P Q : ColouredSquare)
    (h : checkColourConsistent10 P.sq Q.sq P.col Q.col = true) : AreColourConsistent P Q := by
  simp only [checkColourConsistent10, List.all_eq_true, decide_eq_true_eq] at h
  intro i i' j heq
  exact h i (List.mem_finRange i) i' (List.mem_finRange i') j (List.mem_finRange j) heq

/-- Computable Boolean check for `IsSquareSubsquareConsistentWith S Ω`. -/
@[expose] def checkSquareSubsquareConsistent10 (M : Fin 10 → Fin 10 → Fin 10)
    (Ω : Fin 4 → Fin 4 → Fin 4) : Bool :=
  (List.finRange 10).all fun i ↦ (List.finRange 4).all fun r ↦
    (List.finRange 4).all fun c₁ ↦ (List.finRange 4).all fun c₂ ↦
      decide (M i (omegaIdx c₁) = whiteSym (Ω r c₁) →
        M i (omegaIdx c₂) = whiteSym (Ω r c₂) → c₁ = c₂)

/-- Soundness and completeness of `checkSquareSubsquareConsistent10`. -/
theorem isSquareSubsquareConsistentWith_iff_check10 {S : LatinSquare (Fin 10)}
    {Ω : LatinSquare (Fin 4)} :
    IsSquareSubsquareConsistentWith S Ω ↔ checkSquareSubsquareConsistent10 S Ω = true := by
  simp only [isSquareSubsquareConsistentWith_iff, checkSquareSubsquareConsistent10,
    List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h i _ r _ c₁ _ c₂ _ ↦ h i r c₁ c₂,
    fun h i r c₁ c₂ ↦ h i (List.mem_finRange i) r (List.mem_finRange r)
      c₁ (List.mem_finRange c₁) c₂ (List.mem_finRange c₂)⟩

/-- Computable Boolean check for `IsInNormalForm P Q`. -/
@[expose] def checkNormalForm10 (M₁ M₂ : Fin 10 → Fin 10 → Fin 10)
    (c₁ c₂ : Fin 10 → Fin 10 → CellColour) : Bool :=
  ((List.finRange 10).all fun i ↦ (List.finRange 10).all fun i' ↦
      decide (i ≤ i' → fastRowOmegaWhite c₁ i ≤ fastRowOmegaWhite c₁ i') &&
        decide (i < i' → fastRowOmegaWhite c₁ i = fastRowOmegaWhite c₁ i' → M₁ i 0 < M₁ i' 0)) &&
    ((List.finRange 10).all fun i ↦ (List.finRange 10).all fun i' ↦
      decide (i ≤ i' → fastRowOmegaWhite c₂ i ≤ fastRowOmegaWhite c₂ i') &&
        decide (i < i' → fastRowOmegaWhite c₂ i = fastRowOmegaWhite c₂ i' → M₂ i 0 < M₂ i' 0)) &&
    ((List.finRange 10).all fun j ↦ decide (c₁ 0 j = initialRowColour j)) &&
    (((List.finRange 10).all fun j ↦ decide (M₁ 0 j = initialRow1 j)) ||
      ((List.finRange 10).all fun j ↦ decide (M₁ 0 j = initialRow2 j)) ||
      ((List.finRange 10).all fun j ↦ decide (M₁ 0 j = initialRow3 j)))

/-- Soundness of `checkNormalForm10`. -/
theorem isInNormalForm_of_check10 (P Q : ColouredSquare)
    (h : checkNormalForm10 P.sq Q.sq P.col Q.col = true) : IsInNormalForm P Q := by
  simp only [checkNormalForm10, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨hP, hQ⟩, hcol⟩, hrow⟩ := h
  refine ⟨⟨fun i i' hle ↦ ?_, fun i i' hlt heq ↦ ?_⟩,
    ⟨fun i i' hle ↦ ?_, fun i i' hlt heq ↦ ?_⟩,
    funext fun j ↦ hcol j (List.mem_finRange j), ?_⟩
  · rw [← fastRowOmegaWhite_eq, ← fastRowOmegaWhite_eq]
    exact (hP i (List.mem_finRange i) i' (List.mem_finRange i')).1 hle
  · rw [row_lex_lt_iff_col_zero_lt P.sq (ne_of_lt hlt)]
    refine (hP i (List.mem_finRange i) i' (List.mem_finRange i')).2 hlt ?_
    rwa [fastRowOmegaWhite_eq, fastRowOmegaWhite_eq]
  · rw [← fastRowOmegaWhite_eq, ← fastRowOmegaWhite_eq]
    exact (hQ i (List.mem_finRange i) i' (List.mem_finRange i')).1 hle
  · rw [row_lex_lt_iff_col_zero_lt Q.sq (ne_of_lt hlt)]
    refine (hQ i (List.mem_finRange i) i' (List.mem_finRange i')).2 hlt ?_
    rwa [fastRowOmegaWhite_eq, fastRowOmegaWhite_eq]
  · rcases hrow with (h1 | h2) | h3
    · exact Or.inl (funext fun j ↦ h1 j (List.mem_finRange j))
    · exact Or.inr (Or.inl (funext fun j ↦ h2 j (List.mem_finRange j)))
    · exact Or.inr (Or.inr (funext fun j ↦ h3 j (List.mem_finRange j)))

attribute [nolint defsWithUnderscore]
  fastRowOmegaWhite latinSquareOfCheck10 checkLatin10 instReprMyrvoldType instReprMyrvoldType.repr
  MyrvoldPairType ColouredSquare.IsRowsSorted omega2 checkNormalForm10 IsSubsquareConsistent
  HasOrder4Subsquare.omegaSubsquare checkHasMyrvoldType10 instFintypeMyrvoldType
  IsSubsquareConsistentWith instDecidableEqCellColour MyrvoldType.sortedRowType
  ColouredSquare.rowOmegaWhiteCount instDecidablePredIsSatisfiablePairType checkMulEq10
  AreColourConsistent IsInNormalForm fastColDark checkColourConsistent10
  checkSquareSubsquareConsistent10 IsSquareSubsquareConsistentWith ColouredSquare.sq
  ColouredSquare.colDarkCount HasMyrvoldPairType IsSatisfiablePairType ColouredSquare.rowDarkCount
  IsColouredTRP HasOrder4Subsquare fastRowDark nonWhiteSym ColouredSquare.HasMyrvoldType
  instReprCellColour instReprCellColour.repr initialRow3 ColouredSquare.IsValidColouring omegaIdx
  ColouredSquare.col initialRowColour decompColour initialRow2 MyrvoldType.typeCount initialRow1
  omega1 whiteSym sigmaIdx instDecidableEqMyrvoldType inducedMateColour instFintypeCellColour

end Papers.arxiv_2503_10504
