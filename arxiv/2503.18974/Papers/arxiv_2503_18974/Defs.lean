module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Swastik Bhandari, "A Frequency-Based Algorithm for the Maximal Square Problem in Binary Matrices",
arXiv:2503.18974 (v4), https://arxiv.org/abs/2503.18974. Original paper copyright (c) 2025-2026
Swastik Bhandari, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Binary Matrix Maximal Squares, Standard DP, and Frequency-Based State Machine

This module defines the canonical mathematical objects for maximal square detection in a binary
matrix $M \in \{\mathrm{false}, \mathrm{true}\}^{m \times n}$:
1. Contiguous subrectangles and subsquares of `true` entries (`HasRectOfOnesEndingAt`,
   `HasSquareEndingAt`, `HasSquareOfOnes`), together with exact maximal side length
   `maxSquareSide` and maximal area `maxSquareArea`.
2. Vertical consecutive-ones height `colConsecOnes` and its subrectangle characterization
   `hasRectOfOnesEndingAt_iff_forall_colConsecOnes`.
3. The standard two-dimensional dynamic programming table `stdDP` (`dp_quad` / `dp_lin_1arr`
   recurrence), its maximal side/area summaries `stdDPMaxSide` and `stdDPMaxArea`, and equivalence
   with `maxSquareSide` and `maxSquareArea`.
4. The single-pass frequency-based state transition (Algorithm 1, `\label{alg:freqbased}` in
   `arXiv:2503.18974v4`): `FreqSquareState`, `initFreqSquareState`, `stepCell`, `endRow`,
   `stepRowPrefix`, `stepRow`, `runRowsPrefix`, `runFreqSquare`, `maximalSquareSideAlg`, and
   `maximalSquareAreaAlg`.

## Main declarations (inside `Papers.arxiv_2503_18974.Matrix`)

- `HasRectOfOnesEndingAt`, `HasSquareEndingAt`, `HasSquareOfOnes`,
  `maxSquareSide`, `maxSquareArea`: exact binary matrix subrectangle and maximal
  square definitions and characterization theorems.
- `colConsecOnes`, `le_colConsecOnes_iff`,
  `hasRectOfOnesEndingAt_iff_forall_colConsecOnes`: vertical continuity of ones per column.
- `stdDP`, `stdDPMaxSide`, `stdDPMaxArea`,
  `le_stdDP_iff_hasSquareEndingAt`, `stdDPMaxSide_eq_maxSquareSide`,
  `stdDPMaxArea_eq_maxSquareArea`: standard DP table and correctness.
- `FreqSquareState`, `initFreqSquareState`, `stepCell`, `endRow`,
  `stepRowPrefix`, `stepRow`, `runRowsPrefix`, `runFreqSquare`,
  `maximalSquareSideAlg`, `maximalSquareAreaAlg`: single-pass frequency algorithm.

## Source correspondence

- `main.tex` (`arXiv:2503.18974v4`, Sec. 1–2; `v1` `\label{sec:related_work}` / Eq. (1)):
  `stdDP`, `stdDP_succ_succ_of_true`, `stdDPMaxSide`, `stdDPMaxArea`,
  `stdDPMaxArea_eq_maxSquareArea`.
- `main.tex` (`arXiv:2503.18974v4`, `\label{alg:freqbased}`; `v1` `\label{lst:cpp_code}`,
  `\label{alg:corrected}`):
  `FreqSquareState`, `initFreqSquareState`, `stepCell`, `endRow`,
  `stepRow`, `runFreqSquare`, `maximalSquareSideAlg`,
  `maximalSquareAreaAlg`.
-/

@[expose] public section

namespace Papers.arxiv_2503_18974

namespace Matrix

section Subsquares

/-- Predicate asserting that the contiguous $h \times w$ block of entries ending at bottom-right
corner $(i, j)$ in binary matrix $M \in \{\mathrm{false}, \mathrm{true}\}^{m \times n}$ consists
entirely of `true` entries (holding vacuously when $h = 0$ or $w = 0$). -/
def HasRectOfOnesEndingAt {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (i : Fin m) (j : Fin n) (h w : ℕ) : Prop :=
  ∃ (hh : h ≤ i.1 + 1) (hw : w ≤ j.1 + 1),
    ∀ (dr : Fin h) (dc : Fin w),
      M ⟨i.1 + 1 - h + dr.1, by omega⟩ ⟨j.1 + 1 - w + dc.1, by omega⟩ = true

/-- Definitional equality for `Matrix.HasRectOfOnesEndingAt`. -/
lemma hasRectOfOnesEndingAt_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (i : Fin m) (j : Fin n) (h w : ℕ) :
    HasRectOfOnesEndingAt M i j h w =
      (∃ (hh : h ≤ i.1 + 1) (hw : w ≤ j.1 + 1),
        ∀ (dr : Fin h) (dc : Fin w),
          M ⟨i.1 + 1 - h + dr.1, by omega⟩ ⟨j.1 + 1 - w + dc.1, by omega⟩ = true) :=
  rfl

/-- Characterization of `Matrix.HasRectOfOnesEndingAt` in terms of `Fin` index offsets. -/
lemma hasRectOfOnesEndingAt_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (i : Fin m) (j : Fin n) (h w : ℕ) :
    HasRectOfOnesEndingAt M i j h w ↔
      ∃ (hh : h ≤ i.1 + 1) (hw : w ≤ j.1 + 1),
        ∀ (dr : Fin h) (dc : Fin w),
          M ⟨i.1 + 1 - h + dr.1, by omega⟩ ⟨j.1 + 1 - w + dc.1, by omega⟩ = true :=
  Iff.rfl

instance instDecidableHasRectOfOnesEndingAt {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (i : Fin m) (j : Fin n) (h w : ℕ) : Decidable (HasRectOfOnesEndingAt M i j h w) :=
  if hh : h ≤ i.1 + 1 then
    if hw : w ≤ j.1 + 1 then
      decidable_of_iff
        (∀ (dr : Fin h) (dc : Fin w),
          M ⟨i.1 + 1 - h + dr.1, by omega⟩ ⟨j.1 + 1 - w + dc.1, by omega⟩ = true)
        ⟨fun hM ↦ ⟨hh, hw, hM⟩, fun ⟨_, _, hM⟩ ↦ hM⟩
    else isFalse (fun ⟨_, hw', _⟩ ↦ hw hw')
  else isFalse (fun ⟨hh', _, _⟩ ↦ hh hh')

/-- Height bound implied by `Matrix.HasRectOfOnesEndingAt`. -/
theorem HasRectOfOnesEndingAt.height_le {m n : ℕ} {M : Matrix (Fin m) (Fin n) Bool}
    {i : Fin m} {j : Fin n} {h w : ℕ} (hRect : HasRectOfOnesEndingAt M i j h w) :
    h ≤ i.1 + 1 :=
  hRect.1

/-- Width bound implied by `Matrix.HasRectOfOnesEndingAt`. -/
theorem HasRectOfOnesEndingAt.width_le {m n : ℕ} {M : Matrix (Fin m) (Fin n) Bool}
    {i : Fin m} {j : Fin n} {h w : ℕ} (hRect : HasRectOfOnesEndingAt M i j h w) :
    w ≤ j.1 + 1 :=
  hRect.2.1

/-- Natural-number offset characterization of `Matrix.HasRectOfOnesEndingAt`. -/
theorem hasRectOfOnesEndingAt_iff_nat {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (i : Fin m) (j : Fin n) (h w : ℕ) :
    HasRectOfOnesEndingAt M i j h w ↔
      ∃ (hh : h ≤ i.1 + 1) (hw : w ≤ j.1 + 1),
        ∀ dr dc : ℕ, (hdr : dr < h) → (hdc : dc < w) →
          M ⟨i.1 + 1 - h + dr, by omega⟩ ⟨j.1 + 1 - w + dc, by omega⟩ = true := by
  refine ⟨fun ⟨hh, hw, hM⟩ ↦ ⟨hh, hw, fun dr dc hdr hdc ↦ hM ⟨dr, hdr⟩ ⟨dc, hdc⟩⟩,
    fun ⟨hh, hw, hM⟩ ↦ ⟨hh, hw, fun dr dc ↦ hM dr.1 dc.1 dr.isLt dc.isLt⟩⟩

/-- Every $0 \times w$ rectangle of ones ending at $(i, j)$ with $w \le j + 1$ holds vacuously. -/
@[simp, grind =]
lemma hasRectOfOnesEndingAt_zero_left {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (i : Fin m) (j : Fin n) (w : ℕ) :
    HasRectOfOnesEndingAt M i j 0 w ↔ w ≤ j.1 + 1 := by
  refine ⟨fun hRect ↦ hRect.width_le, fun hw ↦ ⟨Nat.zero_le _, hw, fun dr ↦ dr.elim0⟩⟩

/-- Every $h \times 0$ rectangle of ones ending at $(i, j)$ with $h \le i + 1$ holds vacuously. -/
@[simp, grind =]
lemma hasRectOfOnesEndingAt_zero_right {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (i : Fin m) (j : Fin n) (h : ℕ) :
    HasRectOfOnesEndingAt M i j h 0 ↔ h ≤ i.1 + 1 := by
  refine ⟨fun hRect ↦ hRect.height_le, fun hh ↦ ⟨hh, Nat.zero_le _, fun _ dc ↦ dc.elim0⟩⟩

/-- Downward height-width monotonicity of `Matrix.HasRectOfOnesEndingAt`. -/
theorem HasRectOfOnesEndingAt.mono {m n : ℕ} {M : Matrix (Fin m) (Fin n) Bool}
    {i : Fin m} {j : Fin n} {h₁ h₂ w₁ w₂ : ℕ}
    (hH : h₁ ≤ h₂) (hW : w₁ ≤ w₂) (hRect : HasRectOfOnesEndingAt M i j h₂ w₂) :
    HasRectOfOnesEndingAt M i j h₁ w₁ := by
  rcases hRect with ⟨hh₂, hw₂, hM⟩
  refine ⟨hH.trans hh₂, hW.trans hw₂, fun dr dc ↦ ?_⟩
  have h1 := hM ⟨h₂ - h₁ + dr.1, by omega⟩ ⟨w₂ - w₁ + dc.1, by omega⟩
  convert h1 using 2 <;> exact Fin.ext (by dsimp; omega)

/-- Predicate asserting that binary matrix $M$ contains a $k \times k$ subsquare of `true` entries
with bottom-right corner at $(i, j)$. -/
def HasSquareEndingAt {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (i : Fin m) (j : Fin n) (k : ℕ) : Prop :=
  HasRectOfOnesEndingAt M i j k k

/-- Definitional equality for `Matrix.HasSquareEndingAt`. -/
lemma hasSquareEndingAt_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (i : Fin m) (j : Fin n) (k : ℕ) :
    HasSquareEndingAt M i j k = HasRectOfOnesEndingAt M i j k k := rfl

/-- Unfolding characterization of `Matrix.HasSquareEndingAt`. -/
lemma hasSquareEndingAt_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (i : Fin m) (j : Fin n) (k : ℕ) :
    HasSquareEndingAt M i j k ↔ HasRectOfOnesEndingAt M i j k k := Iff.rfl

instance instDecidableHasSquareEndingAt {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (i : Fin m) (j : Fin n) (k : ℕ) : Decidable (HasSquareEndingAt M i j k) :=
  inferInstanceAs <| Decidable (HasRectOfOnesEndingAt M i j k k)

/-- A $0 \times 0$ subsquare ending at $(i, j)$ always exists. -/
@[simp]
lemma hasSquareEndingAt_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (i : Fin m) (j : Fin n) : HasSquareEndingAt M i j 0 := by
  simp only [hasSquareEndingAt_iff, hasRectOfOnesEndingAt_zero_left, Nat.zero_le]

/-- A $1 \times 1$ subsquare ending at $(i, j)$ exists iff $M_{i,j} = \mathrm{true}$. -/
@[simp, grind =]
lemma hasSquareEndingAt_one_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (i : Fin m) (j : Fin n) :
    HasSquareEndingAt M i j 1 ↔ M i j = true := by
  simp only [hasSquareEndingAt_iff, hasRectOfOnesEndingAt_iff]
  constructor
  · rintro ⟨_, _, hM⟩
    convert hM 0 0 using 2 <;> exact Fin.ext (by simp)
  · intro hM
    refine ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_succ (Nat.zero_le _), fun dr dc ↦ ?_⟩
    have hdr : dr.1 = 0 := by omega
    have hdc : dc.1 = 0 := by omega
    convert hM using 2 <;> exact Fin.ext (by dsimp; omega)

/-- Downward monotonicity of `Matrix.HasSquareEndingAt` in the side length. -/
theorem HasSquareEndingAt.mono {m n : ℕ} {M : Matrix (Fin m) (Fin n) Bool}
    {i : Fin m} {j : Fin n} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (hSq : HasSquareEndingAt M i j k₂) :
    HasSquareEndingAt M i j k₁ :=
  HasRectOfOnesEndingAt.mono hk hk hSq

/-- Splitting the top rows and bottom row of a subsquare ending at $(i, j)$: any
$(k+1)\times(k+1)$ subsquare ending at row $i$ with $k \ge 1$ contains a $k \times k$ subsquare
ending at row $i - 1$. -/
theorem HasSquareEndingAt.exists_prev_row {m n : ℕ} {M : Matrix (Fin m) (Fin n) Bool}
    {i : Fin m} {j : Fin n} {k : ℕ} (hk : 1 ≤ k)
    (hSq : HasSquareEndingAt M i j (k + 1)) :
    ∃ (hi : 0 < i.1) (j' : Fin n),
      HasSquareEndingAt M ⟨i.1 - 1, Nat.lt_trans (Nat.sub_lt hi Nat.one_pos) i.isLt⟩ j' k := by
  rcases hSq with ⟨hiBound, hjBound, hM⟩
  have hi : 0 < i.1 := by omega
  refine ⟨hi, j, by dsimp; omega, by omega, fun dr dc ↦ ?_⟩
  have h1 := hM ⟨dr.1, by omega⟩ ⟨dc.1 + 1, by omega⟩
  convert h1 using 2 <;> exact Fin.ext (by dsimp; omega)

/-- Dynamic programming decomposition (Eq. (1)) for `Matrix.HasSquareEndingAt`: for indices
$i + 1 < m$ and $j + 1 < n$ and side length $k + 1$, a $(k+1)\times(k+1)$ square ends at
$(i + 1, j + 1)$ iff $M_{i+1, j+1} = \mathrm{true}$ and $k \times k$ squares end at
$(i, j + 1)$, $(i + 1, j)$, and $(i, j)$. -/
theorem hasSquareEndingAt_succ_succ_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    {i j : ℕ} (hi : i + 1 < m) (hj : j + 1 < n) (k : ℕ) :
    HasSquareEndingAt M ⟨i + 1, hi⟩ ⟨j + 1, hj⟩ (k + 1) ↔
      M ⟨i + 1, hi⟩ ⟨j + 1, hj⟩ = true ∧
        HasSquareEndingAt M ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨j + 1, hj⟩ k ∧
        HasSquareEndingAt M ⟨i + 1, hi⟩ ⟨j, Nat.lt_of_succ_lt hj⟩ k ∧
        HasSquareEndingAt M ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨j, Nat.lt_of_succ_lt hj⟩ k := by
  constructor
  · intro ⟨hiB, hjB, hM⟩
    dsimp at hiB hjB
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 := hM ⟨k, Nat.lt_succ_self _⟩ ⟨k, Nat.lt_succ_self _⟩
      convert h1 using 2 <;> exact Fin.ext (by dsimp; omega)
    · refine ⟨by dsimp; omega, by dsimp; omega, fun dr dc ↦ ?_⟩
      convert hM ⟨dr.1, by omega⟩ ⟨dc.1 + 1, by omega⟩ using 2 <;>
        exact Fin.ext (by dsimp; omega)
    · refine ⟨by dsimp; omega, by dsimp; omega, fun dr dc ↦ ?_⟩
      convert hM ⟨dr.1 + 1, by omega⟩ ⟨dc.1, by omega⟩ using 2 <;>
        exact Fin.ext (by dsimp; omega)
    · refine ⟨by dsimp; omega, by dsimp; omega, fun dr dc ↦ ?_⟩
      convert hM ⟨dr.1, by omega⟩ ⟨dc.1, by omega⟩ using 2 <;>
        exact Fin.ext (by dsimp; omega)
  · rintro ⟨hCorner, ⟨hiU, hjU, hU⟩, ⟨hiL, hjL, hL⟩, ⟨hiD, hjD, hD⟩⟩
    dsimp at hiU hjU hiL hjL hiD hjD
    refine ⟨by dsimp; omega, by dsimp; omega, fun dr dc ↦ ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp dr.isLt) with hdr | hdr
    · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp dc.isLt) with hdc | hdc
      · convert hCorner using 2 <;> exact Fin.ext (by dsimp; omega)
      · convert hL ⟨k - 1, by omega⟩ ⟨dc.1, hdc⟩ using 2 <;>
          exact Fin.ext (by dsimp; omega)
    · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp dc.isLt) with hdc | hdc
      · convert hU ⟨dr.1, hdr⟩ ⟨k - 1, by omega⟩ using 2 <;>
          exact Fin.ext (by dsimp; omega)
      · convert hD ⟨dr.1, hdr⟩ ⟨dc.1, hdc⟩ using 2 <;>
          exact Fin.ext (by dsimp; omega)

/-- Predicate asserting that binary matrix $M \in \{\mathrm{false}, \mathrm{true}\}^{m \times n}$
contains a contiguous $k \times k$ submatrix consisting entirely of `true` entries
(holding vacuously for $k = 0$, even when $m = 0$ or $n = 0$). -/
def HasSquareOfOnes {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (k : ℕ) : Prop :=
  ∃ (r₀ : Fin (m + 1 - k)) (c₀ : Fin (n + 1 - k)),
    ∀ (dr dc : Fin k), M ⟨r₀.1 + dr.1, by omega⟩ ⟨c₀.1 + dc.1, by omega⟩ = true

/-- Definitional equality for `Matrix.HasSquareOfOnes`. -/
lemma hasSquareOfOnes_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (k : ℕ) :
    HasSquareOfOnes M k =
      (∃ (r₀ : Fin (m + 1 - k)) (c₀ : Fin (n + 1 - k)),
        ∀ (dr dc : Fin k), M ⟨r₀.1 + dr.1, by omega⟩ ⟨c₀.1 + dc.1, by omega⟩ = true) :=
  rfl

/-- Unfolding characterization of `Matrix.HasSquareOfOnes`. -/
lemma hasSquareOfOnes_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (k : ℕ) :
    HasSquareOfOnes M k ↔
      ∃ (r₀ : Fin (m + 1 - k)) (c₀ : Fin (n + 1 - k)),
        ∀ (dr dc : Fin k), M ⟨r₀.1 + dr.1, by omega⟩ ⟨c₀.1 + dc.1, by omega⟩ = true :=
  Iff.rfl

instance instDecidableHasSquareOfOnes {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (k : ℕ) :
    Decidable (HasSquareOfOnes M k) :=
  inferInstanceAs <| Decidable
    (∃ (r₀ : Fin (m + 1 - k)) (c₀ : Fin (n + 1 - k)),
      ∀ (dr dc : Fin k), M ⟨r₀.1 + dr.1, by omega⟩ ⟨c₀.1 + dc.1, by omega⟩ = true)

/-- Natural-number offset characterization of `Matrix.HasSquareOfOnes`. -/
theorem hasSquareOfOnes_iff_nat {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (k : ℕ) :
    HasSquareOfOnes M k ↔
      ∃ (r₀ c₀ : ℕ) (_ : r₀ + k ≤ m) (_ : c₀ + k ≤ n),
        ∀ dr dc : ℕ, (hdr : dr < k) → (hdc : dc < k) →
          M ⟨r₀ + dr, by omega⟩ ⟨c₀ + dc, by omega⟩ = true := by
  constructor
  · rintro ⟨r₀, c₀, hM⟩
    exact ⟨r₀.1, c₀.1, by omega, by omega, fun dr dc hdr hdc ↦ hM ⟨dr, hdr⟩ ⟨dc, hdc⟩⟩
  · rintro ⟨r₀, c₀, hr, hc, hM⟩
    exact ⟨⟨r₀, by omega⟩, ⟨c₀, by omega⟩, fun dr dc ↦
      hM dr.1 dc.1 dr.isLt dc.isLt⟩

/-- Every binary matrix contains a $0 \times 0$ square of ones. -/
@[simp]
lemma hasSquareOfOnes_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    HasSquareOfOnes M 0 := by
  rw [hasSquareOfOnes_iff_nat]
  exact ⟨0, 0, Nat.zero_le m, Nat.zero_le n, fun _ _ hdr _ ↦ absurd hdr (Nat.not_lt_zero _)⟩

/-- Upper bound on the side length of any square of ones in an $m \times n$ binary matrix. -/
theorem HasSquareOfOnes.le_min {m n k : ℕ} {M : Matrix (Fin m) (Fin n) Bool}
    (h : HasSquareOfOnes M k) : k ≤ min m n := by
  rcases h with ⟨r₀, c₀, _⟩
  have hr := r₀.isLt
  have hc := c₀.isLt
  exact Nat.le_min.mpr ⟨by omega, by omega⟩

/-- Downward monotonicity of `Matrix.HasSquareOfOnes` in the side length. -/
theorem HasSquareOfOnes.mono {m n k₁ k₂ : ℕ} {M : Matrix (Fin m) (Fin n) Bool}
    (hk : k₁ ≤ k₂) (h : HasSquareOfOnes M k₂) : HasSquareOfOnes M k₁ := by
  rw [hasSquareOfOnes_iff_nat] at h ⊢
  rcases h with ⟨r₀, c₀, hr, hc, hM⟩
  exact ⟨r₀, c₀, by omega, by omega, fun dr dc hdr hdc ↦ hM dr dc (lt_of_lt_of_le hdr hk)
    (lt_of_lt_of_le hdc hk)⟩

/-- Equivalence between containing a positive-side $k \times k$ square of ones and having some
bottom-right corner $(i, j)$ where a $k \times k$ square of ones ends. -/
theorem hasSquareOfOnes_iff_exists_endingAt {m n k : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (hk : 0 < k) :
    HasSquareOfOnes M k ↔ ∃ (i : Fin m) (j : Fin n), HasSquareEndingAt M i j k := by
  rw [hasSquareOfOnes_iff_nat]
  constructor
  · rintro ⟨r₀, c₀, hr, hc, hM⟩
    refine ⟨⟨r₀ + k - 1, by omega⟩, ⟨c₀ + k - 1, by omega⟩, by dsimp; omega, by dsimp; omega,
      fun dr dc ↦ ?_⟩
    convert hM dr.1 dc.1 dr.isLt dc.isLt using 2 <;> exact Fin.ext (by dsimp; omega)
  · rintro ⟨i, j, hi, hj, hM⟩
    refine ⟨i.1 + 1 - k, j.1 + 1 - k, by omega, by omega, fun dr dc hdr hdc ↦ ?_⟩
    exact hM ⟨dr, hdr⟩ ⟨dc, hdc⟩

/-- Side length of the largest square submatrix of `true` entries in $M$. -/
def maxSquareSide {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) : ℕ :=
  ((Finset.range (min m n + 1)).filter (HasSquareOfOnes M)).sup id

/-- Area of the largest square submatrix of `true` entries in $M$. -/
def maxSquareArea {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) : ℕ :=
  maxSquareSide M * maxSquareSide M

/-- Definitional equality for `Matrix.maxSquareSide`. -/
lemma maxSquareSide_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    maxSquareSide M = ((Finset.range (min m n + 1)).filter (HasSquareOfOnes M)).sup id := rfl

/-- Definitional equality for `Matrix.maxSquareArea`. -/
lemma maxSquareArea_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    maxSquareArea M = maxSquareSide M * maxSquareSide M := rfl

/-- `Matrix.maxSquareSide M` is bounded above by $\min(m, n)$. -/
theorem maxSquareSide_le_min {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    maxSquareSide M ≤ min m n := by
  rw [maxSquareSide_def, Finset.sup_le_iff]
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_range] at hk
  exact hk.2.le_min

/-- Every $k$ satisfying `Matrix.HasSquareOfOnes M k`
satisfies $k \le \mathrm{maxSquareSide}(M)$. -/
theorem le_maxSquareSide_of_hasSquareOfOnes {m n k : ℕ} {M : Matrix (Fin m) (Fin n) Bool}
    (h : HasSquareOfOnes M k) : k ≤ maxSquareSide M := by
  rw [maxSquareSide_def]
  refine Finset.le_sup (f := id) ?_
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨Nat.lt_succ_of_le h.le_min, h⟩

/-- Binary matrix $M$ always contains a square of ones of side `Matrix.maxSquareSide M`. -/
theorem hasSquareOfOnes_maxSquareSide {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    HasSquareOfOnes M (maxSquareSide M) := by
  let S := (Finset.range (min m n + 1)).filter (HasSquareOfOnes M)
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
    hasSquareOfOnes_zero M⟩⟩
  change HasSquareOfOnes M (S.sup id)
  obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup S hS id
  rw [hmax]
  exact (Finset.mem_filter.mp hk).2

/-- Characterization of the maximal square side length by containment:
$k \le \mathrm{maxSquareSide}(M) \iff \mathrm{HasSquareOfOnes}(M, k)$. -/
@[simp, grind =]
theorem le_maxSquareSide_iff {m n k : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    k ≤ maxSquareSide M ↔ HasSquareOfOnes M k :=
  ⟨fun hk ↦ (hasSquareOfOnes_maxSquareSide M).mono hk, le_maxSquareSide_of_hasSquareOfOnes⟩

/-- Exact characterization of `Matrix.maxSquareSide M = k`. -/
theorem maxSquareSide_eq_iff {m n k : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    maxSquareSide M = k ↔ HasSquareOfOnes M k ∧ ¬ HasSquareOfOnes M (k + 1) := by
  constructor
  · rintro rfl
    refine ⟨hasSquareOfOnes_maxSquareSide M, fun hsucc ↦ ?_⟩
    have := le_maxSquareSide_of_hasSquareOfOnes hsucc
    omega
  · rintro ⟨hk, hnk⟩
    have h1 : k ≤ maxSquareSide M := le_maxSquareSide_of_hasSquareOfOnes hk
    by_contra hne
    have hlt : k + 1 ≤ maxSquareSide M := by omega
    exact hnk ((le_maxSquareSide_iff M).mp hlt)

end Subsquares

section ColConsecAndStdDP

/-- Number of consecutive `true` entries ending after row prefix $r \le m$ in column $j$ of $M$. -/
def colConsecOnes {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    (r : ℕ) → r ≤ m → Fin n → ℕ
  | 0, _, _ => 0
  | r + 1, hr, j => if M ⟨r, hr⟩ j then colConsecOnes M r (Nat.le_of_succ_le hr) j + 1 else 0

/-- Base case of `Matrix.colConsecOnes` at prefix length $0$. -/
@[simp, grind =]
lemma colConsecOnes_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (h0 : 0 ≤ m) (j : Fin n) :
    colConsecOnes M 0 h0 j = 0 := rfl

/-- Recurrence of `Matrix.colConsecOnes` at row $r < m$. -/
@[simp, grind =]
lemma colConsecOnes_succ {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    {r : ℕ} (hr : r + 1 ≤ m) (j : Fin n) :
    colConsecOnes M (r + 1) hr j =
      if M ⟨r, hr⟩ j then colConsecOnes M r (Nat.le_of_succ_le hr) j + 1 else 0 := rfl

/-- `Matrix.colConsecOnes M r hr j` is bounded above by the prefix row count $r$. -/
theorem colConsecOnes_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    {r : ℕ} (hr : r ≤ m) (j : Fin n) :
    colConsecOnes M r hr j ≤ r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    rw [colConsecOnes_succ]
    split_ifs
    · exact Nat.succ_le_succ (ih (Nat.le_of_succ_le hr))
    · exact Nat.zero_le _

/-- Characterization of $h \le \mathrm{colConsecOnes}(M, r, j)$ as a vertical column run of $h$
`true` entries ending at row $r - 1$. -/
theorem le_colConsecOnes_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    {r : ℕ} (hr : r ≤ m) (j : Fin n) (h : ℕ) :
    h ≤ colConsecOnes M r hr j ↔
      ∃ (_ : h ≤ r), ∀ dr : Fin h, M ⟨r - h + dr.1, by omega⟩ j = true := by
  induction r generalizing h with
  | zero =>
    rw [colConsecOnes_zero]
    constructor
    · intro hh
      have hh0 : h = 0 := by omega
      subst hh0
      exact ⟨le_rfl, fun dr ↦ dr.elim0⟩
    · rintro ⟨hh, _⟩
      omega
  | succ r ih =>
    rw [colConsecOnes_succ]
    cases h with
    | zero =>
      exact ⟨fun _ ↦ ⟨Nat.zero_le _, fun dr ↦ dr.elim0⟩, fun _ ↦ Nat.zero_le _⟩
    | succ h =>
      by_cases hM : M ⟨r, hr⟩ j = true
      · simp only [hM, ite_true]
        rw [Nat.succ_le_succ_iff, ih (Nat.le_of_succ_le hr) h]
        constructor
        · rintro ⟨hhr, hall⟩
          refine ⟨Nat.succ_le_succ hhr, fun dr ↦ ?_⟩
          rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp dr.isLt) with hdr | hdr
          · convert hM using 2
            exact Fin.ext (by dsimp; omega)
          · convert hall ⟨dr.1, hdr⟩ using 2
            exact Fin.ext (by dsimp; omega)
        · rintro ⟨hhr, hall⟩
          refine ⟨Nat.le_of_succ_le_succ hhr, fun dr ↦ ?_⟩
          convert hall ⟨dr.1, Nat.lt_succ_of_lt dr.isLt⟩ using 2
          exact Fin.ext (by dsimp; omega)
      · simp only [Bool.not_eq_true] at hM
        simp only [hM, Bool.false_eq_true, ite_false]
        constructor
        · intro hbad
          exact absurd hbad (Nat.not_succ_le_zero _)
        · rintro ⟨hhr, hall⟩
          have h1 := hall ⟨h, Nat.lt_succ_self h⟩
          have hidx : (⟨r + 1 - (h + 1) + h, by omega⟩ : Fin m) = ⟨r, hr⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx] at h1
          exact absurd h1 (by simp [hM])

/-- Vertical-continuity characterization of `Matrix.HasRectOfOnesEndingAt`: an $h \times w$ block
of `true` entries ends at $(i, j)$ iff $h \le i + 1$, $w \le j + 1$, and each of the $w$ ending
columns has at least $h$ consecutive `true` entries ending at row $i$. -/
theorem hasRectOfOnesEndingAt_iff_forall_colConsecOnes {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (i : Fin m) (j : Fin n) (h w : ℕ) :
    HasRectOfOnesEndingAt M i j h w ↔
      ∃ (_ : h ≤ i.1 + 1) (hw : w ≤ j.1 + 1),
        ∀ dc : Fin w,
          h ≤ colConsecOnes M (i.1 + 1) i.isLt ⟨j.1 + 1 - w + dc.1, by omega⟩ := by
  constructor
  · rintro ⟨hh, hw, hM⟩
    refine ⟨hh, hw, fun dc ↦ (le_colConsecOnes_iff M i.isLt _ h).mpr ⟨hh, fun dr ↦ hM dr dc⟩⟩
  · rintro ⟨hh, hw, hall⟩
    refine ⟨hh, hw, fun dr dc ↦ ?_⟩
    exact ((le_colConsecOnes_iff M i.isLt _ h).mp (hall dc)).2 dr

/-- Positive-width specialization of `Matrix.hasRectOfOnesEndingAt_iff_forall_colConsecOnes`:
when $0 < w$, the height bound $h \le i + 1$ follows automatically from
$h \le \mathrm{colConsecOnes}$. -/
theorem hasRectOfOnesEndingAt_iff_forall_colConsecOnes_of_pos {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (i : Fin m) (j : Fin n) (h w : ℕ) (hwPos : 0 < w) :
    HasRectOfOnesEndingAt M i j h w ↔
      ∃ (hw : w ≤ j.1 + 1),
        ∀ dc : Fin w,
          h ≤ colConsecOnes M (i.1 + 1) i.isLt ⟨j.1 + 1 - w + dc.1, by omega⟩ := by
  rw [hasRectOfOnesEndingAt_iff_forall_colConsecOnes]
  constructor
  · rintro ⟨_, hw, hall⟩
    exact ⟨hw, hall⟩
  · rintro ⟨hw, hall⟩
    have h0 := hall ⟨0, hwPos⟩
    have hh : h ≤ i.1 + 1 := h0.trans (colConsecOnes_le M i.isLt _)
    exact ⟨hh, hw, hall⟩

/-- Standard two-dimensional dynamic programming recurrence (Eq. (1)): for indices $(i, j)$ inside
$M$, `stdDP M i j` gives the side length of the largest square of `true` entries ending at $(i, j)$,
returning `0` out of bounds or when $M_{i, j} = \mathrm{false}$. -/
def stdDP {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) : ℕ → ℕ → ℕ
  | 0, j => if h : 0 < m ∧ j < n then (if M ⟨0, h.1⟩ ⟨j, h.2⟩ then 1 else 0) else 0
  | i + 1, 0 => if h : i + 1 < m ∧ 0 < n then (if M ⟨i + 1, h.1⟩ ⟨0, h.2⟩ then 1 else 0) else 0
  | i + 1, j + 1 =>
    if h : i + 1 < m ∧ j + 1 < n then
      if M ⟨i + 1, h.1⟩ ⟨j + 1, h.2⟩ then
        min (min (stdDP M i (j + 1)) (stdDP M (i + 1) j)) (stdDP M i j) + 1
      else 0
    else 0

/-- First-row evaluation of `Matrix.stdDP`. -/
@[simp, grind =]
lemma stdDP_zero_left {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (hm : 0 < m) {j : ℕ} (hj : j < n) :
    stdDP M 0 j = if M ⟨0, hm⟩ ⟨j, hj⟩ then 1 else 0 := by
  simp [stdDP, hm, hj]

/-- First-column evaluation of `Matrix.stdDP` beyond row $0$. -/
@[simp, grind =]
lemma stdDP_succ_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    {i : ℕ} (hi : i + 1 < m) (hn : 0 < n) :
    stdDP M (i + 1) 0 = if M ⟨i + 1, hi⟩ ⟨0, hn⟩ then 1 else 0 := by
  simp [stdDP, hi, hn]

/-- Interior dynamic programming recurrence (Eq. (1)) for `Matrix.stdDP`: when
$M_{i+1, j+1} = \mathrm{true}$, $\mathrm{stdDP}(M, i+1, j+1) =
\min(\mathrm{stdDP}(M, i, j+1), \mathrm{stdDP}(M, i+1, j), \mathrm{stdDP}(M, i, j)) + 1$. -/
@[simp, grind =]
lemma stdDP_succ_succ_of_true {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    {i j : ℕ} (hi : i + 1 < m) (hj : j + 1 < n)
    (hM : M ⟨i + 1, hi⟩ ⟨j + 1, hj⟩ = true) :
    stdDP M (i + 1) (j + 1) =
      min (min (stdDP M i (j + 1)) (stdDP M (i + 1) j)) (stdDP M i j) + 1 := by
  simp [stdDP, hi, hj, hM]

/-- Zero evaluation of `Matrix.stdDP` whenever $M_{i, j} = \mathrm{false}$. -/
@[simp, grind =]
lemma stdDP_eq_zero_of_false {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (i : Fin m) (j : Fin n) (hM : M i j = false) :
    stdDP M i.1 j.1 = 0 := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  cases i <;> cases j <;> simp [stdDP, hi, hj, hM]

private lemma le_ite_one_zero_iff_hasSquareEndingAt {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (i : Fin m) (j : Fin n) (hEdge : i.1 = 0 ∨ j.1 = 0) (k : ℕ) :
    k ≤ (if M i j then 1 else 0) ↔ HasSquareEndingAt M i j k := by
  cases k with
  | zero => simp only [Nat.zero_le, hasSquareEndingAt_zero]
  | succ k' =>
    constructor
    · intro hk
      by_cases hM : M i j = true
      · have hk'0 : k' = 0 := by simp [hM] at hk; omega
        subst hk'0
        exact (hasSquareEndingAt_one_iff M i j).mpr hM
      · simp [hM] at hk
    · intro hSq
      have hk'0 : k' = 0 := by
        rcases hEdge with hi0 | hj0
        · have := hSq.height_le; omega
        · have := hSq.width_le; omega
      subst hk'0
      simp [(hasSquareEndingAt_one_iff M i j).mp hSq]

private lemma le_stdDP_iff_hasSquareEndingAt_aux {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    ∀ (r : ℕ) (hr : r < m) (c : ℕ) (hc : c < n) (k : ℕ),
      k ≤ stdDP M r c ↔ HasSquareEndingAt M ⟨r, hr⟩ ⟨c, hc⟩ k := by
  intro r
  induction r with
  | zero =>
    intro hr c hc k
    rw [stdDP_zero_left M hr hc]
    exact le_ite_one_zero_iff_hasSquareEndingAt M ⟨0, hr⟩ ⟨c, hc⟩ (Or.inl rfl) k
  | succ r ihr =>
    intro hr c
    induction c with
    | zero =>
      intro hc k
      rw [stdDP_succ_zero M hr hc]
      exact le_ite_one_zero_iff_hasSquareEndingAt M ⟨r + 1, hr⟩ ⟨0, hc⟩ (Or.inr rfl) k
    | succ c ihc =>
      intro hc k
      cases k with
      | zero => simp only [Nat.zero_le, hasSquareEndingAt_zero]
      | succ k' =>
        by_cases hM : M ⟨r + 1, hr⟩ ⟨c + 1, hc⟩ = true
        · rw [stdDP_succ_succ_of_true M hr hc hM, Nat.succ_le_succ_iff,
            hasSquareEndingAt_succ_succ_iff M hr hc k']
          simp only [hM, true_and, le_min_iff,
            ihr (Nat.lt_of_succ_lt hr) (c + 1) hc k',
            ihc (Nat.lt_of_succ_lt hc) k',
            ihr (Nat.lt_of_succ_lt hr) c (Nat.lt_of_succ_lt hc) k',
            and_assoc]
        · simp only [Bool.not_eq_true] at hM
          rw [stdDP_eq_zero_of_false M ⟨r + 1, hr⟩ ⟨c + 1, hc⟩ hM]
          constructor
          · intro hk
            exact absurd hk (Nat.not_succ_le_zero _)
          · intro hSq
            have hCorner := ((hasSquareEndingAt_succ_succ_iff M hr hc k').mp hSq).1
            exact absurd hCorner (by simp [hM])

/-- Exact geometric characterization of `Matrix.stdDP`: for every $(i, j)$ and $k \in \mathbb{N}$,
$k \le \mathrm{stdDP}(M, i, j)$ iff a $k \times k$ subsquare of `true` entries ends at $(i, j)$. -/
theorem le_stdDP_iff_hasSquareEndingAt {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (i : Fin m) (j : Fin n) (k : ℕ) :
    k ≤ stdDP M i.1 j.1 ↔ HasSquareEndingAt M i j k :=
  le_stdDP_iff_hasSquareEndingAt_aux M i.1 i.isLt j.1 j.isLt k

/-- Maximal side length computed by the standard dynamic programming table `Matrix.stdDP`. -/
def stdDPMaxSide {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) : ℕ :=
  Finset.univ.sup fun p : Fin m × Fin n ↦ stdDP M p.1.1 p.2.1

/-- Maximal square area computed by the standard dynamic programming table `Matrix.stdDP`. -/
def stdDPMaxArea {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) : ℕ :=
  stdDPMaxSide M * stdDPMaxSide M

/-- Definitional equality for `Matrix.stdDPMaxSide`. -/
lemma stdDPMaxSide_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    stdDPMaxSide M = Finset.univ.sup fun p : Fin m × Fin n ↦ stdDP M p.1.1 p.2.1 := rfl

/-- Definitional equality for `Matrix.stdDPMaxArea`. -/
lemma stdDPMaxArea_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    stdDPMaxArea M = stdDPMaxSide M * stdDPMaxSide M := rfl

/-- Equivalence between the standard Eq. (1) dynamic programming maximal side length
`Matrix.stdDPMaxSide` and the geometric maximal square side length `Matrix.maxSquareSide`. -/
theorem stdDPMaxSide_eq_maxSquareSide {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    stdDPMaxSide M = maxSquareSide M := by
  apply le_antisymm
  · rw [stdDPMaxSide_def, Finset.sup_le_iff]
    intro p _
    rcases Nat.eq_zero_or_pos (stdDP M p.1.1 p.2.1) with h0 | hpos
    · rw [h0]
      exact Nat.zero_le _
    · rw [le_maxSquareSide_iff, hasSquareOfOnes_iff_exists_endingAt M hpos]
      exact ⟨p.1, p.2, (le_stdDP_iff_hasSquareEndingAt M p.1 p.2 _).mp le_rfl⟩
  · rcases Nat.eq_zero_or_pos (maxSquareSide M) with h0 | hpos
    · rw [h0]
      exact Nat.zero_le _
    · obtain ⟨i, j, hSq⟩ :=
        (hasSquareOfOnes_iff_exists_endingAt M hpos).mp (hasSquareOfOnes_maxSquareSide M)
      have hle : maxSquareSide M ≤ stdDP M i.1 j.1 :=
        (le_stdDP_iff_hasSquareEndingAt M i j _).mpr hSq
      exact hle.trans (Finset.le_sup (f := fun p : Fin m × Fin n ↦ stdDP M p.1.1 p.2.1)
        (Finset.mem_univ (i, j)))

/-- Equivalence between the standard Eq. (1) dynamic programming maximal area
`Matrix.stdDPMaxArea` and `Matrix.maxSquareArea`. -/
theorem stdDPMaxArea_eq_maxSquareArea {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    stdDPMaxArea M = maxSquareArea M := by
  rw [stdDPMaxArea_def, maxSquareArea_def, stdDPMaxSide_eq_maxSquareSide]

end ColConsecAndStdDP

section FreqSquareAlgorithm

/-- State of the single-pass frequency-based maximal square detection algorithm over $n$ columns. -/
@[ext]
structure FreqSquareState (n : ℕ) where
  /-- Column-wise count of consecutive `true` entries extending upward from the current row. -/
  freq : Fin n → ℕ
  /-- Side length of the largest square of ones confirmed so far. -/
  foundMaxWidth : ℕ
  /-- Horizontal width threshold required to confirm the next larger square. -/
  checkMaxWidth : ℕ
  /-- Vertical height threshold required to confirm the next larger square. -/
  checkMaxHeight : ℕ
  /-- Current horizontal run length of columns satisfying `freq j ≥ checkMaxHeight`. -/
  counter : ℕ

/-- Initial state before scanning row $0$ (`freq = 0`, `foundMaxWidth = 0`,
`checkMaxWidth = checkMaxHeight = 1`, `counter = 0`). -/
def initFreqSquareState (n : ℕ) : FreqSquareState n where
  freq := fun _ ↦ 0
  foundMaxWidth := 0
  checkMaxWidth := 1
  checkMaxHeight := 1
  counter := 0

/-- Column frequency component of `Matrix.initFreqSquareState`. -/
@[simp, grind =]
lemma initFreqSquareState_freq (n : ℕ) : (initFreqSquareState n).freq = fun _ ↦ 0 := rfl

/-- Initial `foundMaxWidth` of `Matrix.initFreqSquareState`. -/
@[simp, grind =]
lemma initFreqSquareState_foundMaxWidth (n : ℕ) : (initFreqSquareState n).foundMaxWidth = 0 := rfl

/-- Initial `checkMaxWidth` of `Matrix.initFreqSquareState`. -/
@[simp, grind =]
lemma initFreqSquareState_checkMaxWidth (n : ℕ) : (initFreqSquareState n).checkMaxWidth = 1 := rfl

/-- Initial `checkMaxHeight` of `Matrix.initFreqSquareState`. -/
@[simp, grind =]
lemma initFreqSquareState_checkMaxHeight (n : ℕ) : (initFreqSquareState n).checkMaxHeight = 1 := rfl

/-- Initial `counter` of `Matrix.initFreqSquareState`. -/
@[simp, grind =]
lemma initFreqSquareState_counter (n : ℕ) : (initFreqSquareState n).counter = 0 := rfl

/-- Single-cell transition of Algorithm 1 / Listing 1 at column $j$ on cell entry `val`. -/
def stepCell {n : ℕ} (s : FreqSquareState n) (j : Fin n) (val : Bool) : FreqSquareState n :=
  if val then
    let f' := s.freq j + 1
    let freq' := Function.update s.freq j f'
    if s.checkMaxHeight ≤ f' then
      let c' := s.counter + 1
      if s.checkMaxWidth = c' then
        { freq := freq'
          foundMaxWidth := s.foundMaxWidth + 1
          checkMaxWidth := s.checkMaxWidth + 1
          checkMaxHeight := s.checkMaxHeight + 1
          counter := 0 }
      else
        { s with
          freq := freq'
          counter := c' }
    else
      { s with
        freq := freq'
        counter := 0 }
  else
    { s with
      freq := Function.update s.freq j 0
      counter := 0 }

/-- Definitional unfolding of `Matrix.stepCell`. -/
lemma stepCell_def {n : ℕ} (s : FreqSquareState n) (j : Fin n) (val : Bool) :
    stepCell s j val =
      if val then
        let f' := s.freq j + 1
        let freq' := Function.update s.freq j f'
        if s.checkMaxHeight ≤ f' then
          let c' := s.counter + 1
          if s.checkMaxWidth = c' then
            { freq := freq'
              foundMaxWidth := s.foundMaxWidth + 1
              checkMaxWidth := s.checkMaxWidth + 1
              checkMaxHeight := s.checkMaxHeight + 1
              counter := 0 }
          else
            { s with
              freq := freq'
              counter := c' }
        else
          { s with
            freq := freq'
            counter := 0 }
      else
        { s with
          freq := Function.update s.freq j 0
          counter := 0 } := rfl

/-- Updated `freq` vector after `Matrix.stepCell`: increments `s.freq j` when `val = true` and
resets `freq j` to `0` when `val = false`. -/
@[simp, grind =]
lemma stepCell_freq {n : ℕ} (s : FreqSquareState n) (j : Fin n) (val : Bool) :
    (stepCell s j val).freq = Function.update s.freq j (if val then s.freq j + 1 else 0) := by
  cases val <;> simp only [stepCell_def]
  · simp
  · split_ifs <;> rfl

/-- Evaluation of `Matrix.stepCell` when `val = false`. -/
@[simp, grind =]
lemma stepCell_false {n : ℕ} (s : FreqSquareState n) (j : Fin n) :
    stepCell s j false = { s with freq := Function.update s.freq j 0, counter := 0 } := rfl

/-- Evaluation of `Matrix.stepCell` when `val = true` and `s.freq j + 1 < s.checkMaxHeight`. -/
lemma stepCell_true_of_lt {n : ℕ} (s : FreqSquareState n) (j : Fin n)
    (hlt : s.freq j + 1 < s.checkMaxHeight) :
    stepCell s j true =
      { s with freq := Function.update s.freq j (s.freq j + 1), counter := 0 } := by
  simp [stepCell_def, Nat.not_le_of_lt hlt]

/-- Evaluation of `Matrix.stepCell` when `val = true`, `s.checkMaxHeight ≤ s.freq j + 1`, and
`s.counter + 1 ≠ s.checkMaxWidth`. -/
lemma stepCell_true_of_le_ne {n : ℕ} (s : FreqSquareState n) (j : Fin n)
    (hle : s.checkMaxHeight ≤ s.freq j + 1) (hne : s.checkMaxWidth ≠ s.counter + 1) :
    stepCell s j true =
      { s with freq := Function.update s.freq j (s.freq j + 1), counter := s.counter + 1 } := by
  simp [stepCell_def, hle, hne]

/-- Evaluation of `Matrix.stepCell` when `val = true`, `s.checkMaxHeight ≤ s.freq j + 1`, and
`s.checkMaxWidth = s.counter + 1` (square confirmation step). -/
lemma stepCell_true_of_trigger {n : ℕ} (s : FreqSquareState n) (j : Fin n)
    (hle : s.checkMaxHeight ≤ s.freq j + 1) (heq : s.checkMaxWidth = s.counter + 1) :
    stepCell s j true =
      { freq := Function.update s.freq j (s.freq j + 1)
        foundMaxWidth := s.foundMaxWidth + 1
        checkMaxWidth := s.checkMaxWidth + 1
        checkMaxHeight := s.checkMaxHeight + 1
        counter := 0 } := by
  simp [stepCell_def, hle, heq]

/-- Monotonicity of `foundMaxWidth` under a single cell transition. -/
theorem stepCell_foundMaxWidth_le {n : ℕ} (s : FreqSquareState n) (j : Fin n) (val : Bool) :
    s.foundMaxWidth ≤ (stepCell s j val).foundMaxWidth := by
  cases val
  · simp [stepCell_false]
  · simp only [stepCell_def, ite_true]
    split_ifs <;> simp

/-- Upper bound on the increment of `foundMaxWidth` under a single cell transition. -/
theorem stepCell_foundMaxWidth_le_succ {n : ℕ} (s : FreqSquareState n) (j : Fin n) (val : Bool) :
    (stepCell s j val).foundMaxWidth ≤ s.foundMaxWidth + 1 := by
  cases val
  · simp [stepCell_false]
  · simp only [stepCell_def, ite_true]
    split_ifs <;> simp

/-- End-of-row counter reset (`counter = 0` at the end of the outer loop body). -/
def endRow {n : ℕ} (s : FreqSquareState n) : FreqSquareState n :=
  { s with counter := 0 }

/-- Definitional equality for `Matrix.endRow`. -/
lemma endRow_def {n : ℕ} (s : FreqSquareState n) :
    endRow s = { s with counter := 0 } := rfl

@[simp, grind =] lemma endRow_freq {n : ℕ} (s : FreqSquareState n) : (endRow s).freq = s.freq := rfl
@[simp, grind =] lemma endRow_foundMaxWidth {n : ℕ} (s : FreqSquareState n) :
    (endRow s).foundMaxWidth = s.foundMaxWidth := rfl
@[simp, grind =] lemma endRow_checkMaxWidth {n : ℕ} (s : FreqSquareState n) :
    (endRow s).checkMaxWidth = s.checkMaxWidth := rfl
@[simp, grind =] lemma endRow_checkMaxHeight {n : ℕ} (s : FreqSquareState n) :
    (endRow s).checkMaxHeight = s.checkMaxHeight := rfl
@[simp, grind =] lemma endRow_counter {n : ℕ} (s : FreqSquareState n) :
    (endRow s).counter = 0 := rfl

/-- Inner loop prefix: processes columns $0, \dots, k - 1$ of `row : Fin n → Bool` starting from
state `s`. -/
def stepRowPrefix {n : ℕ} (s : FreqSquareState n) (row : Fin n → Bool) :
    (k : ℕ) → k ≤ n → FreqSquareState n
  | 0, _ => s
  | k + 1, hk => stepCell (stepRowPrefix s row k (Nat.le_of_succ_le hk)) ⟨k, hk⟩ (row ⟨k, hk⟩)

/-- Base case of `Matrix.stepRowPrefix` at column prefix $0$. -/
@[simp, grind =]
lemma stepRowPrefix_zero {n : ℕ} (s : FreqSquareState n) (row : Fin n → Bool) (h0 : 0 ≤ n) :
    stepRowPrefix s row 0 h0 = s := rfl

/-- Step equation of `Matrix.stepRowPrefix` at column $k < n$. -/
@[simp, grind =]
lemma stepRowPrefix_succ {n : ℕ} (s : FreqSquareState n) (row : Fin n → Bool)
    {k : ℕ} (hk : k + 1 ≤ n) :
    stepRowPrefix s row (k + 1) hk =
      stepCell (stepRowPrefix s row k (Nat.le_of_succ_le hk)) ⟨k, hk⟩ (row ⟨k, hk⟩) := rfl

/-- Processing all $n$ columns of a row followed by the end-of-row counter reset. -/
def stepRow {n : ℕ} (s : FreqSquareState n) (row : Fin n → Bool) : FreqSquareState n :=
  endRow (stepRowPrefix s row n le_rfl)

/-- Definitional equality for `Matrix.stepRow`. -/
lemma stepRow_def {n : ℕ} (s : FreqSquareState n) (row : Fin n → Bool) :
    stepRow s row = endRow (stepRowPrefix s row n le_rfl) := rfl

/-- Equivalence between `Matrix.stepRowPrefix` and `Fin.foldl` over `Fin k`. -/
theorem stepRowPrefix_eq_foldl {n : ℕ} (s : FreqSquareState n) (row : Fin n → Bool)
    {k : ℕ} (hk : k ≤ n) :
    stepRowPrefix s row k hk =
      Fin.foldl k (fun acc j ↦ stepCell acc ⟨j.1, Nat.lt_of_lt_of_le j.isLt hk⟩
        (row ⟨j.1, Nat.lt_of_lt_of_le j.isLt hk⟩)) s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [stepRowPrefix_succ, Fin.foldl_succ_last, ih (Nat.le_of_succ_le hk)]
    rfl

/-- Equivalence between `Matrix.stepRow` and `Matrix.endRow` applied to `Fin.foldl n`. -/
theorem stepRow_eq_foldl {n : ℕ} (s : FreqSquareState n) (row : Fin n → Bool) :
    stepRow s row = endRow (Fin.foldl n (fun acc j ↦ stepCell acc j (row j)) s) := by
  rw [stepRow_def, stepRowPrefix_eq_foldl]

/-- Outer loop prefix: processes rows $0, \dots, r - 1$ of matrix $M$ starting from
`Matrix.initFreqSquareState n`. -/
def runRowsPrefix {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    (r : ℕ) → r ≤ m → FreqSquareState n
  | 0, _ => initFreqSquareState n
  | r + 1, hr => stepRow (runRowsPrefix M r (Nat.le_of_succ_le hr)) (fun j ↦ M ⟨r, hr⟩ j)

/-- Base case of `Matrix.runRowsPrefix` at row prefix $0$. -/
@[simp, grind =]
lemma runRowsPrefix_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (h0 : 0 ≤ m) :
    runRowsPrefix M 0 h0 = initFreqSquareState n := rfl

/-- Step equation of `Matrix.runRowsPrefix` at row $r < m$. -/
@[simp, grind =]
lemma runRowsPrefix_succ {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    {r : ℕ} (hr : r + 1 ≤ m) :
    runRowsPrefix M (r + 1) hr =
      stepRow (runRowsPrefix M r (Nat.le_of_succ_le hr)) (fun j ↦ M ⟨r, hr⟩ j) := rfl

/-- Final algorithm state after scanning all $m$ rows of matrix $M$. -/
def runFreqSquare {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) : FreqSquareState n :=
  runRowsPrefix M m le_rfl

/-- Definitional equality for `Matrix.runFreqSquare`. -/
lemma runFreqSquare_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    runFreqSquare M = runRowsPrefix M m le_rfl := rfl

/-- Equivalence between `Matrix.runRowsPrefix` and `Fin.foldl` over `Fin r`. -/
theorem runRowsPrefix_eq_foldl {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    {r : ℕ} (hr : r ≤ m) :
    runRowsPrefix M r hr =
      Fin.foldl r (fun acc i ↦ stepRow acc (fun j ↦ M ⟨i.1, Nat.lt_of_lt_of_le i.isLt hr⟩ j))
        (initFreqSquareState n) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [runRowsPrefix_succ, Fin.foldl_succ_last, ih (Nat.le_of_succ_le hr)]
    rfl

/-- Equivalence between `Matrix.runFreqSquare` and `Fin.foldl m`. -/
theorem runFreqSquare_eq_foldl {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    runFreqSquare M =
      Fin.foldl m (fun acc i ↦ stepRow acc (fun j ↦ M i j)) (initFreqSquareState n) := by
  rw [runFreqSquare_def, runRowsPrefix_eq_foldl]

/-- Maximal square side length returned by the frequency-based algorithm (`foundMaxWidth`). -/
def maximalSquareSideAlg {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) : ℕ :=
  (runFreqSquare M).foundMaxWidth

/-- Maximal square area returned by Listing 1 / Algorithm 1 (`foundMaxWidth * foundMaxWidth`). -/
def maximalSquareAreaAlg {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) : ℕ :=
  maximalSquareSideAlg M * maximalSquareSideAlg M

/-- Definitional equality for `Matrix.maximalSquareSideAlg`. -/
lemma maximalSquareSideAlg_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    maximalSquareSideAlg M = (runFreqSquare M).foundMaxWidth := rfl

/-- Definitional equality for `Matrix.maximalSquareAreaAlg`. -/
lemma maximalSquareAreaAlg_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    maximalSquareAreaAlg M = maximalSquareSideAlg M * maximalSquareSideAlg M := rfl

end FreqSquareAlgorithm

end Matrix

end Papers.arxiv_2503_18974
