module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El-Mehdi Mehiri, Mohammed L. Nadji, "The
   Power Contamination Problem on Grids Revisited: Optimality, Combinatorics, and Links to
   Integer Sequences", arXiv:2509.12756, https://arxiv.org/abs/2509.12756. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.PowerContamination
public import PaperLib.Combinatorics.Words.FactorAvoidance
public import PaperLib.Combinatorics.PermutationPattern.SchroderPatterns
public import PaperLib.Combinatorics.PermutationPattern.BursteinConjecture

/-!
# Section 2: Terminology and Special Grid Configurations

This module formalizes Section 2 (`\label{sec:definitions}`) of El-Mehdi Mehiri and
Mohammed L. Nadji, *"The Power Contamination Problem on Grids Revisited: Optimality,
Combinatorics, and Links to Integer Sequences"* (`arXiv:2509.12756`), built on top of the
canonical grid power contamination framework in
`PaperLib.Combinatorics.Grid.PowerContamination`.

## Indexing Convention (`Fin n × Fin m` vs. $[n] \times [m]$)

In `arXiv:2509.12756`, cells of $G(n, m)$ are 1-indexed pairs $(i, j) \in [n] \times [m]$.
On the canonical carrier `Fin n × Fin m`, cells are 0-indexed pairs `(i, j)` representing
1-indexed `(i.val + 1, j.val + 1)`:
- Paper row $1$ (top boundary) is `i.val = 0`, and paper row $n$ (bottom boundary) is
  `i.val + 1 = n` (`i.val = n - 1`).
- Paper column $1$ (left boundary) is `j.val = 0`, and paper column $m$ (right boundary) is
  `j.val + 1 = m` (`j.val = m - 1`).
- Paper **odd columns** $1, 3, 5, \dots$ correspond to **even** 0-indexed coordinates
  `Even j.val` (`j.val = 2 * t`), whereas paper **even columns** $2, 4, 6, \dots$ correspond to
  **odd** 0-indexed coordinates `Odd j.val` (`j.val = 2 * t + 1`).

## Main Definitions

- `ainoucheBouroubiFormula`: the conjectured formula of Ainouche and Bouroubi (2021)
  (Conjecture 1, `\label{conj}`).
- `IsNonemptyRow`, `IsEmptyRow`, `IsNonemptyCol`, `IsCleanCol`, `cleanColFinset`, `cleanColCount`:
  nonempty/empty rows and columns, clean columns, and clean-column counts.
- `IsBoundaryRow`, `IsBoundaryCol`, `IsBoundaryCell`, `IsCornerCell`, `IsInteriorCell`:
  boundary rows/columns and boundary, corner, and interior cells.
- `rectBlock`, `IsRectangle`, `HasTwoContaminatedOuterSides`: rectangular blocks $R[a, b; c, d]$,
  rectangles, and the two-adjacent-outer-sides predicate of Proposition 1(B).
- `mainDiagonal`: the main diagonal $\{(i, i) \mid i \in \mathrm{Fin}\,m\}$ of a square grid.
- `zigZagRowVal`, `zigZagRow`, `zigZagPath`, `IsAlternatingZigZagSet`, `oddAlternatingZigZagSet`,
  `altZigZagWithCorner`: the zig-zag path $Z_{n, m}$, alternating zig-zag subsets, and the
  corner-augmented construction of Proposition 3 (`\label{prop:alternate-zigzag}`).
- `IsSupportedOnOddCols`, `oddColWordSet`, `oddColWordList`, `ternary13AvoidSet`,
  `evenBridgeSet`, `twoRowSuboptimalCleanCount`: odd-column support, word-encoded configurations
  for $G(n, 2k + 1)$, the forbidden ternary factor set $\{13, 31\}$, the bridge closure $D(S)$ of
  Section 5.2, and the parameter $\beta_k$ of Section 5.1.
-/

public section

namespace Papers.arxiv_2509_12756

open Combinatorics.Grid

/-! ### 1. Ainouche–Bouroubi Conjectured Formula (Conjecture 1) -/

/-- The value conjectured by Ainouche and Bouroubi (2021) for $\gamma_c(G(n, m))$
(Conjecture 1, `\label{conj}`, `main.tex:734-743`):
$\max\{\lfloor m/2 \rfloor, \lfloor n/2 \rfloor\} + 1$ when $m$ and $n$ have the same parity, and
$\max\{\lceil m/2 \rceil, \lceil n/2 \rceil\} + 1$ otherwise. -/
def ainoucheBouroubiFormula (n m : ℕ) : ℕ :=
  if n % 2 = m % 2 then
    max (m / 2) (n / 2) + 1
  else
    max ((m + 1) / 2) ((n + 1) / 2) + 1

lemma ainoucheBouroubiFormula_def (n m : ℕ) :
    ainoucheBouroubiFormula n m =
      if n % 2 = m % 2 then max (m / 2) (n / 2) + 1
      else max ((m + 1) / 2) ((n + 1) / 2) + 1 := by rfl

lemma ainoucheBouroubiFormula_comm (n m : ℕ) :
    ainoucheBouroubiFormula n m = ainoucheBouroubiFormula m n := by
  dsimp [ainoucheBouroubiFormula]
  split_ifs <;> omega

/-! ### 2. Nonempty/Empty Rows, Clean Columns, and Clean-Column Counts -/

/-- Row `i` is nonempty with respect to $X \subseteq \mathrm{Fin}\,n \times \mathrm{Fin}\,m$ if
$(i, j) \in X$ for some $j \in \mathrm{Fin}\,m$ (`main.tex:754-755`). -/
def IsNonemptyRow {n m : ℕ} (X : Set (Fin n × Fin m)) (i : Fin n) : Prop :=
  ∃ j : Fin m, (i, j) ∈ X

@[simp, grind =]
lemma isNonemptyRow_iff {n m : ℕ} {X : Set (Fin n × Fin m)} {i : Fin n} :
    IsNonemptyRow X i ↔ ∃ j : Fin m, (i, j) ∈ X := by rfl

/-- Row `i` is empty (clean) with respect to $X \subseteq \mathrm{Fin}\,n \times \mathrm{Fin}\,m$
if $(i, j) \notin X$ for all $j \in \mathrm{Fin}\,m$ (`main.tex:754-755`). -/
def IsEmptyRow {n m : ℕ} (X : Set (Fin n × Fin m)) (i : Fin n) : Prop :=
  ∀ j : Fin m, (i, j) ∉ X

@[simp, grind =]
lemma isEmptyRow_iff {n m : ℕ} {X : Set (Fin n × Fin m)} {i : Fin n} :
    IsEmptyRow X i ↔ ∀ j : Fin m, (i, j) ∉ X := by rfl

lemma not_isNonemptyRow_iff {n m : ℕ} {X : Set (Fin n × Fin m)} {i : Fin n} :
    ¬ IsNonemptyRow X i ↔ IsEmptyRow X i := by
  simp

/-- Column `j` is nonempty with respect to $X \subseteq \mathrm{Fin}\,n \times \mathrm{Fin}\,m$ if
$(i, j) \in X$ for some $i \in \mathrm{Fin}\,n$ (`main.tex:755-757`). -/
def IsNonemptyCol {n m : ℕ} (X : Set (Fin n × Fin m)) (j : Fin m) : Prop :=
  ∃ i : Fin n, (i, j) ∈ X

@[simp, grind =]
lemma isNonemptyCol_iff {n m : ℕ} {X : Set (Fin n × Fin m)} {j : Fin m} :
    IsNonemptyCol X j ↔ ∃ i : Fin n, (i, j) ∈ X := by rfl

/-- Column `j` is empty / clean with respect to $X \subseteq \mathrm{Fin}\,n \times \mathrm{Fin}\,m$
if $(i, j) \notin X$ for all $i \in \mathrm{Fin}\,n$ (`main.tex:756-758`). -/
def IsCleanCol {n m : ℕ} (X : Set (Fin n × Fin m)) (j : Fin m) : Prop :=
  ∀ i : Fin n, (i, j) ∉ X

@[simp, grind =]
lemma isCleanCol_iff {n m : ℕ} {X : Set (Fin n × Fin m)} {j : Fin m} :
    IsCleanCol X j ↔ ∀ i : Fin n, (i, j) ∉ X := by rfl

lemma not_isNonemptyCol_iff {n m : ℕ} {X : Set (Fin n × Fin m)} {j : Fin m} :
    ¬ IsNonemptyCol X j ↔ IsCleanCol X j := by
  simp

/-- The finite set of clean columns of a finite cell configuration `S : Finset (Fin n × Fin m)`. -/
def cleanColFinset {n m : ℕ} (S : Finset (Fin n × Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun j ↦ ∀ i : Fin n, (i, j) ∉ S

@[simp, grind =]
lemma mem_cleanColFinset {n m : ℕ} {S : Finset (Fin n × Fin m)} {j : Fin m} :
    j ∈ cleanColFinset S ↔ IsCleanCol (S : Set (Fin n × Fin m)) j := by
  simp [cleanColFinset]

/-- The number of clean columns of `S : Finset (Fin n × Fin m)`. -/
def cleanColCount {n m : ℕ} (S : Finset (Fin n × Fin m)) : ℕ :=
  (cleanColFinset S).card

lemma cleanColCount_def {n m : ℕ} (S : Finset (Fin n × Fin m)) :
    cleanColCount S = (cleanColFinset S).card := by rfl

/-- The parameter $\beta_k$ (`main.tex:3313-3314`): the number of optimal power contaminating sets
of $G(2, 2k + 1)$ having exactly $k - 1$ clean columns. -/
noncomputable def twoRowSuboptimalCleanCount (k : ℕ) : ℕ :=
  ((Finset.univ.powersetCard (powerContamNumber 2 (2 * k + 1))).filter
    fun S : Finset (Fin 2 × Fin (2 * k + 1)) ↦
      IsPowerContaminatingFinset S ∧ cleanColCount S = k - 1).card

lemma twoRowSuboptimalCleanCount_def (k : ℕ) :
    twoRowSuboptimalCleanCount k =
      ((Finset.univ.powersetCard (powerContamNumber 2 (2 * k + 1))).filter
        fun S : Finset (Fin 2 × Fin (2 * k + 1)) ↦
          IsPowerContaminatingFinset S ∧ cleanColCount S = k - 1).card := by rfl

/-! ### 3. Boundary Rows/Columns and Boundary, Corner, and Interior Cells -/

/-- Row `i : Fin n` is a boundary row if it is the first row (`i.val = 0`) or the last row
(`i.val + 1 = n`, corresponding to 1-indexed row $1$ or row $n$; `main.tex:760`). -/
def IsBoundaryRow {n : ℕ} (i : Fin n) : Prop :=
  i.val = 0 ∨ i.val + 1 = n

@[simp, grind =]
lemma isBoundaryRow_iff {n : ℕ} {i : Fin n} :
    IsBoundaryRow i ↔ i.val = 0 ∨ i.val + 1 = n := by rfl

/-- Column `j : Fin m` is a boundary column if it is the first column (`j.val = 0`) or the last
column (`j.val + 1 = m`, corresponding to 1-indexed column $1$ or column $m$; `main.tex:761`). -/
def IsBoundaryCol {m : ℕ} (j : Fin m) : Prop :=
  j.val = 0 ∨ j.val + 1 = m

@[simp, grind =]
lemma isBoundaryCol_iff {m : ℕ} {j : Fin m} :
    IsBoundaryCol j ↔ j.val = 0 ∨ j.val + 1 = m := by rfl

/-- Cell `u : Fin n × Fin m` is a boundary cell if it lies in a boundary row or a boundary column
(`main.tex:762-763`). -/
def IsBoundaryCell {n m : ℕ} (u : Fin n × Fin m) : Prop :=
  IsBoundaryRow u.1 ∨ IsBoundaryCol u.2

@[simp, grind =]
lemma isBoundaryCell_iff {n m : ℕ} {u : Fin n × Fin m} :
    IsBoundaryCell u ↔ IsBoundaryRow u.1 ∨ IsBoundaryCol u.2 := by rfl

/-- Cell `u : Fin n × Fin m` is a corner cell if it lies in both a boundary row and a boundary
column (`main.tex:764`). -/
def IsCornerCell {n m : ℕ} (u : Fin n × Fin m) : Prop :=
  IsBoundaryRow u.1 ∧ IsBoundaryCol u.2

@[simp, grind =]
lemma isCornerCell_iff {n m : ℕ} {u : Fin n × Fin m} :
    IsCornerCell u ↔ IsBoundaryRow u.1 ∧ IsBoundaryCol u.2 := by rfl

lemma IsCornerCell.isBoundaryCell {n m : ℕ} {u : Fin n × Fin m} (h : IsCornerCell u) :
    IsBoundaryCell u :=
  Or.inl h.1

/-- Cell `u : Fin n × Fin m` is an interior cell if it is not a boundary cell
(`main.tex:764-765`). -/
def IsInteriorCell {n m : ℕ} (u : Fin n × Fin m) : Prop :=
  ¬ IsBoundaryCell u

@[simp, grind =]
lemma isInteriorCell_iff {n m : ℕ} {u : Fin n × Fin m} :
    IsInteriorCell u ↔ 0 < u.1.val ∧ u.1.val + 1 < n ∧ 0 < u.2.val ∧ u.2.val + 1 < m := by
  have h1 := u.1.isLt
  have h2 := u.2.isLt
  dsimp [IsInteriorCell, IsBoundaryCell, IsBoundaryRow, IsBoundaryCol]
  omega

/-! ### 4. Rectangular Blocks and Outer-Side Adjacency -/

/-- The rectangular block $R[a, b; c, d] = \{(i, j) \in \mathrm{Fin}\,n \times \mathrm{Fin}\,m \mid
a \le i \le b,\ c \le j \le d\}$ (`main.tex:766-770`, 0-indexed $a, b, c, d \in \mathbb{N}$). -/
def rectBlock (n m a b c d : ℕ) : Set (Fin n × Fin m) :=
  { u : Fin n × Fin m | a ≤ u.1.val ∧ u.1.val ≤ b ∧ c ≤ u.2.val ∧ u.2.val ≤ d }

@[simp, grind =]
lemma mem_rectBlock {n m a b c d : ℕ} {u : Fin n × Fin m} :
    u ∈ rectBlock n m a b c d ↔ a ≤ u.1.val ∧ u.1.val ≤ b ∧ c ≤ u.2.val ∧ u.2.val ≤ d := by rfl

/-- A set $X \subseteq \mathrm{Fin}\,n \times \mathrm{Fin}\,m$ forms a (perfect) rectangle if
$X = R[a, b; c, d]$ for some $a \le b < n$ and $c \le d < m$ (`main.tex:771-773`). -/
def IsRectangle {n m : ℕ} (X : Set (Fin n × Fin m)) : Prop :=
  ∃ a b c d : ℕ, a ≤ b ∧ b < n ∧ c ≤ d ∧ d < m ∧ X = rectBlock n m a b c d

lemma isRectangle_def {n m : ℕ} (X : Set (Fin n × Fin m)) :
    IsRectangle X ↔
      ∃ a b c d : ℕ, a ≤ b ∧ b < n ∧ c ≤ d ∧ d < m ∧ X = rectBlock n m a b c d := by rfl

/-- Two adjacent outer sides of the rectangular block `rectBlock n m a b c d` exist inside the
ambient $n \times m$ grid and lie entirely in $X$: one horizontal outer side (either row $a - 1$
above when $0 < a \le n$, or row $b + 1$ below when $b + 1 < n$) and one vertical outer side
(either column $c - 1$ to the left when $0 < c \le m$, or column $d + 1$ to the right when
$d + 1 < m$), formalizing the hypothesis of Proposition 1(B) (`\label{prop:rectangular-boundary}`,
`main.tex:1177-1179, 1196-1199`). -/
def HasTwoContaminatedOuterSides {n m : ℕ} (X : Set (Fin n × Fin m)) (a b c d : ℕ) : Prop :=
  ((∃ ha : 0 < a ∧ a ≤ n, ∀ j : Fin m, c ≤ j.val → j.val ≤ d →
      (⟨a - 1, by omega⟩, j) ∈ X) ∨
    (∃ hb : b + 1 < n, ∀ j : Fin m, c ≤ j.val → j.val ≤ d →
      (⟨b + 1, hb⟩, j) ∈ X)) ∧
  ((∃ hc : 0 < c ∧ c ≤ m, ∀ i : Fin n, a ≤ i.val → i.val ≤ b →
      (i, ⟨c - 1, by omega⟩) ∈ X) ∨
    (∃ hd : d + 1 < m, ∀ i : Fin n, a ≤ i.val → i.val ≤ b →
      (i, ⟨d + 1, hd⟩) ∈ X))

lemma hasTwoContaminatedOuterSides_def {n m : ℕ} (X : Set (Fin n × Fin m)) (a b c d : ℕ) :
    HasTwoContaminatedOuterSides X a b c d ↔
      ((∃ ha : 0 < a ∧ a ≤ n, ∀ j : Fin m, c ≤ j.val → j.val ≤ d →
          (⟨a - 1, by omega⟩, j) ∈ X) ∨
        (∃ hb : b + 1 < n, ∀ j : Fin m, c ≤ j.val → j.val ≤ d →
          (⟨b + 1, hb⟩, j) ∈ X)) ∧
      ((∃ hc : 0 < c ∧ c ≤ m, ∀ i : Fin n, a ≤ i.val → i.val ≤ b →
          (i, ⟨c - 1, by omega⟩) ∈ X) ∨
        (∃ hd : d + 1 < m, ∀ i : Fin n, a ≤ i.val → i.val ≤ b →
          (i, ⟨d + 1, hd⟩) ∈ X)) := by rfl

/-! ### 5. Main Diagonal, Zig-Zag Path, and Alternating Zig-Zag Sets -/

/-- The main diagonal $\{(i, i) \mid i \in \mathrm{Fin}\,m\}$ of the square grid $G(m, m)$
(`main.tex:1366-1372`). -/
def mainDiagonal (m : ℕ) : Set (Fin m × Fin m) :=
  { u : Fin m × Fin m | u.1 = u.2 }

@[simp, grind =]
lemma mem_mainDiagonal {m : ℕ} {u : Fin m × Fin m} :
    u ∈ mainDiagonal m ↔ u.1 = u.2 := by rfl

/-- 0-indexed row value of the zig-zag sequence on `n` rows (`n ≥ 2`) at 0-indexed column `j : ℕ`,
following the periodic triangle wave $0, 1, \dots, n - 1, n - 2, \dots, 1, 0, 1, \dots$ of period
$2(n - 1)$ (`main.tex:776-783`). For `n ≤ 1`, this defaults to `0`. -/
def zigZagRowVal (n j : ℕ) : ℕ :=
  if n ≤ 1 then 0
  else
    let r := j % (2 * (n - 1))
    if r < n then r else 2 * (n - 1) - r

lemma zigZagRowVal_def (n j : ℕ) :
    zigZagRowVal n j =
      if n ≤ 1 then 0
      else
        let r := j % (2 * (n - 1))
        if r < n then r else 2 * (n - 1) - r := by rfl

lemma zigZagRowVal_zero (n : ℕ) : zigZagRowVal n 0 = 0 := by
  dsimp [zigZagRowVal]
  split_ifs with h1 h2 <;> omega

lemma zigZagRowVal_of_lt {n j : ℕ} (hn : 1 ≤ n) (hj : j < n) : zigZagRowVal n j = j := by
  dsimp [zigZagRowVal]
  split_ifs with h1 h2
  · omega
  · exact Nat.mod_eq_of_lt (by omega)
  · exfalso
    have hmod : j % (2 * (n - 1)) = j := Nat.mod_eq_of_lt (by omega)
    omega

lemma zigZagRowVal_lt {n : ℕ} (hn : 1 ≤ n) (j : ℕ) : zigZagRowVal n j < n := by
  dsimp [zigZagRowVal]
  split_ifs with h1 h2
  · omega
  · exact h2
  · have hmod : j % (2 * (n - 1)) < 2 * (n - 1) := Nat.mod_lt j (by omega)
    omega

lemma zigZagRowVal_step_natAbs {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    ((zigZagRowVal n (j + 1) : ℤ) - (zigZagRowVal n j : ℤ)).natAbs = 1 := by
  have hp : 0 < 2 * (n - 1) := by omega
  have hr : j % (2 * (n - 1)) < 2 * (n - 1) := Nat.mod_lt j hp
  have hnext : (j + 1) % (2 * (n - 1)) =
      if j % (2 * (n - 1)) + 1 = 2 * (n - 1) then 0 else j % (2 * (n - 1)) + 1 := by
    have h1 : (j + 1) % (2 * (n - 1)) = (j % (2 * (n - 1)) + 1) % (2 * (n - 1)) := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * (n - 1))]
    rw [h1]
    split_ifs with heq
    · rw [heq, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  dsimp [zigZagRowVal]
  rw [hnext]
  generalize j % (2 * (n - 1)) = r at hr ⊢
  split_ifs <;> omega

/-- The row `zigZagRow n hn j : Fin n` visited by the zig-zag path in column `j`
(`main.tex:778`). -/
def zigZagRow (n : ℕ) (hn : 1 ≤ n) (j : ℕ) : Fin n :=
  ⟨zigZagRowVal n j, zigZagRowVal_lt hn j⟩

@[simp, grind =]
lemma val_zigZagRow (n : ℕ) (hn : 1 ≤ n) (j : ℕ) :
    (zigZagRow n hn j).val = zigZagRowVal n j := by rfl

/-- The zig-zag path $Z_{n, m} = \{(\rho_j, j) \mid j \in \mathrm{Fin}\,m\}$ of $G(n, m)$
(`main.tex:776-783`). -/
def zigZagPath (n m : ℕ) (hn : 1 ≤ n) : Set (Fin n × Fin m) :=
  { u : Fin n × Fin m | u.1 = zigZagRow n hn u.2.val }

@[simp, grind =]
lemma mem_zigZagPath {n m : ℕ} {hn : 1 ≤ n} {u : Fin n × Fin m} :
    u ∈ zigZagPath n m hn ↔ u.1 = zigZagRow n hn u.2.val := by rfl

/-- An alternating zig-zag set (`main.tex:784-785`) selects every other cell along `zigZagPath`,
i.e. columns of a fixed parity `b : Fin 2`. -/
def IsAlternatingZigZagSet {n m : ℕ} (hn : 1 ≤ n) (S : Set (Fin n × Fin m)) : Prop :=
  (S = { u : Fin n × Fin m | u ∈ zigZagPath n m hn ∧ Even u.2.val }) ∨
    (S = { u : Fin n × Fin m | u ∈ zigZagPath n m hn ∧ Odd u.2.val })

lemma isAlternatingZigZagSet_def {n m : ℕ} (hn : 1 ≤ n) (S : Set (Fin n × Fin m)) :
    IsAlternatingZigZagSet hn S ↔
      (S = { u : Fin n × Fin m | u ∈ zigZagPath n m hn ∧ Even u.2.val }) ∨
        (S = { u : Fin n × Fin m | u ∈ zigZagPath n m hn ∧ Odd u.2.val }) := by rfl

/-- The odd alternating zig-zag set (`main.tex:785-787`), selecting the 1st, 3rd, 5th, ... cells
of $Z_{n, m}$ (0-indexed columns `Even j.val`). -/
def oddAlternatingZigZagSet (n m : ℕ) (hn : 1 ≤ n) : Set (Fin n × Fin m) :=
  { u : Fin n × Fin m | u ∈ zigZagPath n m hn ∧ Even u.2.val }

@[simp, grind =]
lemma mem_oddAlternatingZigZagSet {n m : ℕ} {hn : 1 ≤ n} {u : Fin n × Fin m} :
    u ∈ oddAlternatingZigZagSet n m hn ↔ u.1 = zigZagRow n hn u.2.val ∧ Even u.2.val := by
  simp [oddAlternatingZigZagSet]

/-- The initial contaminating set constructed in Proposition 3 (`\label{prop:alternate-zigzag}`,
`main.tex:2596-2602`): select cells alternately along the zig-zag path at 1-indexed odd columns
$1, 3, 5, \dots$ (`Even j.val`), always skipping the last column $m$ (`j.val + 1 < m`), and always
including the bottom-right corner cell $(n, m)$ (`(⟨n - 1, _⟩, ⟨m - 1, _⟩)`). -/
def altZigZagWithCorner (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) : Set (Fin n × Fin m) :=
  { u : Fin n × Fin m | u.1 = zigZagRow n hn u.2.val ∧ Even u.2.val ∧ u.2.val + 1 < m } ∪
    { (⟨n - 1, by omega⟩, ⟨m - 1, by omega⟩) }

@[simp, grind =]
lemma mem_altZigZagWithCorner {n m : ℕ} {hn : 1 ≤ n} {hm : 1 ≤ m} {u : Fin n × Fin m} :
    u ∈ altZigZagWithCorner n m hn hm ↔
      (u.1 = zigZagRow n hn u.2.val ∧ Even u.2.val ∧ u.2.val + 1 < m) ∨
        u = (⟨n - 1, by omega⟩, ⟨m - 1, by omega⟩) := by
  dsimp [altZigZagWithCorner]
  rw [Set.mem_union, Set.mem_singleton_iff]
  rfl

/-! ### 6. Odd-Column Support and Word-Encoded Configurations -/

/-- A subset $S \subseteq \mathrm{Fin}\,n \times \mathrm{Fin}\,m$ is supported on the 1-indexed odd
columns (`main.tex:964-965`) if every cell `(i, j) ∈ S` has `Even j.val` (1-indexed column
`j.val + 1` odd). -/
def IsSupportedOnOddCols {n m : ℕ} (S : Set (Fin n × Fin m)) : Prop :=
  ∀ u ∈ S, Even u.2.val

@[simp, grind =]
lemma isSupportedOnOddCols_iff {n m : ℕ} {S : Set (Fin n × Fin m)} :
    IsSupportedOnOddCols S ↔ ∀ u ∈ S, Even u.2.val := by rfl

/-- Finite-set version of the Configuration $S(w) = \{(w_t, 2t) \mid t \in \mathrm{Fin}\,(k + 1)\}$
on $G(n, 2k + 1)$ placing cell `(w t, ⟨2 * t, _⟩)` in each 1-indexed odd column $2t + 1$
(`main.tex:3369-3373`). -/
def oddColWordFinset {n k : ℕ} (w : Fin (k + 1) → Fin n) : Finset (Fin n × Fin (2 * k + 1)) :=
  Finset.univ.map
    ⟨fun t : Fin (k + 1) ↦ (w t, ⟨2 * t.val, by omega⟩),
      fun t₁ t₂ h ↦ Fin.ext (by have := Fin.mk.inj (Prod.mk.inj h).2; omega)⟩

@[simp, grind =]
lemma card_oddColWordFinset {n k : ℕ} (w : Fin (k + 1) → Fin n) :
    (oddColWordFinset w).card = k + 1 := by
  simp [oddColWordFinset]

@[simp, grind =]
lemma mem_oddColWordFinset {n k : ℕ} {w : Fin (k + 1) → Fin n} {u : Fin n × Fin (2 * k + 1)} :
    u ∈ oddColWordFinset w ↔
      ∃ t : Fin (k + 1), u = (w t, ⟨2 * t.val, by omega⟩) := by
  dsimp [oddColWordFinset]
  rw [Finset.mem_map]
  exact ⟨fun ⟨t, _, ht⟩ ↦ ⟨t, ht.symm⟩, fun ⟨t, ht⟩ ↦ ⟨t, Finset.mem_univ t, ht.symm⟩⟩

/-- Set-level odd-column configuration `oddColWordSet w` on $G(n, 2k + 1)$. -/
def oddColWordSet {n k : ℕ} (w : Fin (k + 1) → Fin n) : Set (Fin n × Fin (2 * k + 1)) :=
  (oddColWordFinset w : Set (Fin n × Fin (2 * k + 1)))

lemma oddColWordSet_def {n k : ℕ} (w : Fin (k + 1) → Fin n) :
    oddColWordSet w = (oddColWordFinset w : Set (Fin n × Fin (2 * k + 1))) := by rfl

@[simp, grind =]
lemma mem_oddColWordSet {n k : ℕ} {w : Fin (k + 1) → Fin n} {u : Fin n × Fin (2 * k + 1)} :
    u ∈ oddColWordSet w ↔ ∃ t : Fin (k + 1), u = (w t, ⟨2 * t.val, by omega⟩) := by
  rw [oddColWordSet, Finset.mem_coe, mem_oddColWordFinset]

/-- The word $w_0 w_1 \cdots w_k$ of length $k + 1$ over `Fin n` associated to
`w : Fin (k + 1) → Fin n` (`main.tex:3372`). -/
def oddColWordList {n k : ℕ} (w : Fin (k + 1) → Fin n) : List (Fin n) :=
  List.ofFn w

lemma oddColWordList_def {n k : ℕ} (w : Fin (k + 1) → Fin n) :
    oddColWordList w = List.ofFn w := by rfl

@[simp, grind =]
lemma length_oddColWordList {n k : ℕ} (w : Fin (k + 1) → Fin n) :
    (oddColWordList w).length = k + 1 := by
  simp [oddColWordList]

/-- The forbidden factor set $\{[0, 2], [2, 0]\} \subseteq \mathrm{List}\,(\mathrm{Fin}\,3)$,
corresponding to 1-indexed factors $\{13, 31\}$ over $\{1, 2, 3\}$ (`main.tex:3386-3387`). -/
def ternary13FactorSet : Set (List (Fin 3)) :=
  { [0, 2], [2, 0] }

lemma ternary13FactorSet_def :
    ternary13FactorSet = ({ [0, 2], [2, 0] } : Set (List (Fin 3))) := by rfl

@[simp, grind =]
lemma mem_ternary13FactorSet {f : List (Fin 3)} :
    f ∈ ternary13FactorSet ↔ f = [0, 2] ∨ f = [2, 0] := by
  simp [ternary13FactorSet]

/-- The even-column bridge closure
$D(S) = S \cup \{(r_t, 2t - 1) \mid 1 \le t \le k,\ r_{t-1} = r_t\}$
for an odd-column word configuration on $G(3, 2k + 1)$ (`main.tex:3377-3382`, where 1-indexed even
column $2t$ is 0-indexed `2 * t - 1`). -/
def evenBridgeSet {k : ℕ} (w : Fin (k + 1) → Fin 3) : Set (Fin 3 × Fin (2 * k + 1)) :=
  oddColWordSet w ∪
    { u : Fin 3 × Fin (2 * k + 1) |
      ∃ (t : Fin k),
        w ⟨t.val, by omega⟩ = w ⟨t.val + 1, by omega⟩ ∧
          u = (w ⟨t.val + 1, by omega⟩, ⟨2 * t.val + 1, by omega⟩) }

lemma evenBridgeSet_def {k : ℕ} (w : Fin (k + 1) → Fin 3) :
    evenBridgeSet w =
      oddColWordSet w ∪
        { u : Fin 3 × Fin (2 * k + 1) |
          ∃ (t : Fin k),
            w ⟨t.val, by omega⟩ = w ⟨t.val + 1, by omega⟩ ∧
              u = (w ⟨t.val + 1, by omega⟩, ⟨2 * t.val + 1, by omega⟩) } := by rfl

@[simp, grind =]
lemma mem_evenBridgeSet {k : ℕ} {w : Fin (k + 1) → Fin 3} {u : Fin 3 × Fin (2 * k + 1)} :
    u ∈ evenBridgeSet w ↔
      (∃ t : Fin (k + 1), u = (w t, ⟨2 * t.val, by omega⟩)) ∨
        ∃ t : Fin k,
          w ⟨t.val, by omega⟩ = w ⟨t.val + 1, by omega⟩ ∧
            u = (w ⟨t.val + 1, by omega⟩, ⟨2 * t.val + 1, by omega⟩) := by
  dsimp [evenBridgeSet]
  rw [Set.mem_union, mem_oddColWordSet]
  rfl

end Papers.arxiv_2509_12756
