module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Swastik Bhandari, "A Frequency-Based Algorithm for the Maximal Square Problem in Binary Matrices",
arXiv:2503.18974 (v4), https://arxiv.org/abs/2503.18974. Original paper copyright (c) 2025-2026
Swastik Bhandari, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2503_18974.Defs

/-!
# Loop Invariants and Correctness of Frequency-Based Maximal Square Detection

This module formalizes the correctness invariants and soundness/completeness of Algorithm 1
(Section 3.3 of `arXiv:2503.18974v4`; Section 4.1, Theorems 1–2 and
Corollary 1 of the earlier `v1` preprint):
1. **Outer Loop Invariant** (`outer_loop_invariant` / `outer_loop_invariant_at_row`): after
   processing rows $0, \dots, r - 1$ (and in particular row $i$), `freq j` equals the vertical
   consecutive-ones count `colConsecOnes M r _ j`.
2. **Inner Loop Invariant** (`inner_loop_invariant`, `stepCell_trigger_confirms_rect`,
   `stepCell_trigger_confirms_square`): along a fixed row $i$, before a threshold trigger
   fires, `counter` equals the length of the contiguous trailing horizontal run of columns where
   `freq j ≥ checkMaxSideLength`, and whenever `counter` reaches `checkMaxSideLength`, a
   contiguous `checkMaxSideLength × checkMaxSideLength` subrectangle (square) of ones ending at
   $(i, j)$ is confirmed.
3. **Single-Pass Maximal Square Detection Correctness**
   (`maximalSquareSideAlg_eq_maxSquareSide`, `maximalSquareAreaAlg_eq_maxSquareArea`,
   `maximalSquareAreaAlg_eq_stdDPMaxArea`): exact equality between the single-pass algorithm
   output, the geometric maximum, and standard DP.

## Main declarations (inside `Papers.arxiv_2503_18974.Matrix`)

- `HasSquareUpToRow`: existence of a $k \times k$ square of `true` entries ending in rows
  $< r$.
- `outer_loop_invariant`, `outer_loop_invariant_at_row`: Outer Loop Invariant (Sec. 3.3 of `v4`;
  Theorem 1 of `v1`).
- `inner_loop_invariant`, `stepCell_trigger_confirms_rect`,
  `stepCell_trigger_confirms_square`: Inner Loop Invariant and square confirmation (Sec. 3.3 of
  `v4`; Theorem 2 of `v1`).
- `maximalSquareSideAlg_eq_maxSquareSide`, `maximalSquareAreaAlg_eq_maxSquareArea`,
  `maximalSquareSideAlg_eq_stdDPMaxSide`, `maximalSquareAreaAlg_eq_stdDPMaxArea`:
  Single-Pass Maximal Square Detection Correctness (Sec. 3.3 of `v4`; Corollary 1 of `v1`).

## Source correspondence

- `main.tex` (`arXiv:2503.18974v4`, Sec. 3.3; earlier `v1` Theorem 1):
  `outer_loop_invariant`, `outer_loop_invariant_at_row`.
- `main.tex` (`arXiv:2503.18974v4`, Sec. 3.3; earlier `v1` Theorem 2):
  `inner_loop_invariant`, `stepCell_trigger_confirms_rect`,
  `stepCell_trigger_confirms_square`.
- `main.tex` (`arXiv:2503.18974v4`, Sec. 3.3; earlier `v1` Corollary 1):
  `maximalSquareSideAlg_eq_maxSquareSide`, `maximalSquareAreaAlg_eq_maxSquareArea`,
  `maximalSquareSideAlg_eq_stdDPMaxSide`, `maximalSquareAreaAlg_eq_stdDPMaxArea`.
-/

public section

namespace Papers.arxiv_2503_18974

namespace Matrix

section PrefixInvariants

/-- Predicate asserting that $M$ contains a $k \times k$ subsquare of `true` entries ending in some
row strictly before $r$ (holding vacuously for $k = 0$). -/
@[expose] def HasSquareUpToRow {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (r k : ℕ) : Prop :=
  k = 0 ∨ ∃ (i : Fin m) (_ : i.1 < r) (j : Fin n), HasSquareEndingAt M i j k

/-- Definitional equality for `Matrix.HasSquareUpToRow`. -/
lemma hasSquareUpToRow_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (r k : ℕ) :
    HasSquareUpToRow M r k =
      (k = 0 ∨ ∃ (i : Fin m) (_ : i.1 < r) (j : Fin n), HasSquareEndingAt M i j k) := rfl

/-- Only side length $0$ occurs up to row prefix $0$. -/
@[simp, grind =]
lemma hasSquareUpToRow_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (k : ℕ) :
    HasSquareUpToRow M 0 k ↔ k = 0 := by
  rw [hasSquareUpToRow_def]
  constructor
  · rintro (rfl | ⟨i, hi, _⟩)
    · rfl
    · exact absurd hi (Nat.not_lt_zero _)
  · intro hk
    exact Or.inl hk

/-- Upward row-prefix monotonicity of `Matrix.HasSquareUpToRow`. -/
theorem HasSquareUpToRow.mono_row {m n r₁ r₂ k : ℕ} {M : Matrix (Fin m) (Fin n) Bool}
    (hr : r₁ ≤ r₂) (h : HasSquareUpToRow M r₁ k) : HasSquareUpToRow M r₂ k := by
  rcases h with rfl | ⟨i, hi, j, hSq⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨i, lt_of_lt_of_le hi hr, j, hSq⟩

/-- Downward side-length monotonicity of `Matrix.HasSquareUpToRow`. -/
theorem HasSquareUpToRow.mono_side {m n r k₁ k₂ : ℕ} {M : Matrix (Fin m) (Fin n) Bool}
    (hk : k₁ ≤ k₂) (h : HasSquareUpToRow M r k₂) : HasSquareUpToRow M r k₁ := by
  rcases h with rfl | ⟨i, hi, j, hSq⟩
  · exact Or.inl (Nat.eq_zero_of_le_zero hk)
  · exact Or.inr ⟨i, hi, j, hSq.mono hk⟩

/-- Any $(k+1) \times (k+1)$ square ending in rows $< r + 1$ with $k \ge 1$ contains a $k \times k$
square ending in rows $< r$. -/
theorem HasSquareUpToRow.pred_of_succ {m n r k : ℕ} {M : Matrix (Fin m) (Fin n) Bool}
    (hk : 1 ≤ k) (h : HasSquareUpToRow M (r + 1) (k + 1)) :
    HasSquareUpToRow M r k := by
  rcases h with h0 | ⟨i, hi, j, hSq⟩
  · exact absurd h0 (Nat.succ_ne_zero _)
  · obtain ⟨hiPos, j', hPrev⟩ := hSq.exists_prev_row hk
    refine Or.inr ⟨⟨i.1 - 1, Nat.lt_trans (Nat.sub_lt hiPos Nat.one_pos) i.isLt⟩, ?_, j', hPrev⟩
    dsimp
    omega

/-- After all $m$ rows, `Matrix.HasSquareUpToRow M m k` is equivalent to
`Matrix.HasSquareOfOnes M k`. -/
theorem hasSquareUpToRow_m_iff {m n k : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    HasSquareUpToRow M m k ↔ HasSquareOfOnes M k := by
  cases k with
  | zero => simp [hasSquareUpToRow_def]
  | succ k' =>
    rw [hasSquareUpToRow_def, hasSquareOfOnes_iff_exists_endingAt M (Nat.zero_lt_succ k')]
    constructor
    · rintro (h0 | ⟨i, _, j, hSq⟩)
      · exact absurd h0 (Nat.succ_ne_zero _)
      · exact ⟨i, j, hSq⟩
    · rintro ⟨i, j, hSq⟩
      exact Or.inr ⟨i, i.isLt, j, hSq⟩

/-- Monotonicity of `foundMaxWidth` across `Matrix.stepRowPrefix`. -/
theorem stepRowPrefix_foundMaxWidth_le {n : ℕ} (s : FreqSquareState n) (row : Fin n → Bool)
    {k : ℕ} (hk : k ≤ n) :
    s.foundMaxWidth ≤ (stepRowPrefix s row k hk).foundMaxWidth := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [stepRowPrefix_succ]
    exact (ih (Nat.le_of_succ_le hk)).trans (stepCell_foundMaxWidth_le _ _ _)

/-- Monotonicity of `foundMaxWidth` between sub-prefixes `k₁ ≤ k₂ ≤ n` of `Matrix.stepRowPrefix`. -/
theorem stepRowPrefix_foundMaxWidth_mono {n : ℕ} (s : FreqSquareState n) (row : Fin n → Bool)
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ n) :
    (stepRowPrefix s row k₁ (h12.trans hk₂)).foundMaxWidth ≤
      (stepRowPrefix s row k₂ hk₂).foundMaxWidth := by
  induction k₂ with
  | zero =>
    have hk₁ : k₁ = 0 := Nat.eq_zero_of_le_zero h12
    subst hk₁
    exact le_rfl
  | succ k₂ ih =>
    rcases Nat.eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · have hle : k₁ ≤ k₂ := Nat.lt_succ_iff.mp hlt
      rw [stepRowPrefix_succ]
      exact (ih hle (Nat.le_of_succ_le hk₂)).trans (stepCell_foundMaxWidth_le _ _ _)

/-- Monotonicity of `foundMaxWidth` across `Matrix.stepRow`. -/
theorem stepRow_foundMaxWidth_le {n : ℕ} (s : FreqSquareState n) (row : Fin n → Bool) :
    s.foundMaxWidth ≤ (stepRow s row).foundMaxWidth := by
  rw [stepRow_def]
  exact stepRowPrefix_foundMaxWidth_le (startRow s) row le_rfl

/-- Preservation of threshold relations `checkMaxSideLength = foundMaxWidth + 1` and
`counter < checkMaxSideLength` across `Matrix.stepCell`. -/
theorem stepCell_invariant {n : ℕ} (s : FreqSquareState n) (j : Fin n) (val : Bool)
    (hs : s.checkMaxSideLength = s.foundMaxWidth + 1)
    (hc : s.counter < s.checkMaxSideLength) :
    (stepCell s j val).checkMaxSideLength = (stepCell s j val).foundMaxWidth + 1 ∧
      (stepCell s j val).counter < (stepCell s j val).checkMaxSideLength := by
  cases val
  · rw [stepCell_false]
    exact ⟨hs, by dsimp; omega⟩
  · by_cases hlt : s.freq j + 1 < s.checkMaxSideLength
    · rw [stepCell_true_of_lt s j hlt]
      exact ⟨hs, by dsimp; omega⟩
    · have hle : s.checkMaxSideLength ≤ s.freq j + 1 := Nat.le_of_not_lt hlt
      by_cases heq : s.checkMaxSideLength = s.counter + 1
      · rw [stepCell_true_of_trigger s j hle heq]
        dsimp
        omega
      · rw [stepCell_true_of_le_ne s j hle heq]
        dsimp
        omega

/-- Column frequency update invariant across `Matrix.stepRowPrefix`. -/
theorem stepRowPrefix_freq {n : ℕ} (s : FreqSquareState n) (row : Fin n → Bool)
    {k : ℕ} (hk : k ≤ n) (j : Fin n) :
    (stepRowPrefix s row k hk).freq j =
      if j.1 < k then (if row j then s.freq j + 1 else 0) else s.freq j := by
  induction k with
  | zero =>
    simp [stepRowPrefix_zero]
  | succ k ih =>
    rw [stepRowPrefix_succ, stepCell_freq, Function.update_apply]
    by_cases hj : j = ⟨k, hk⟩
    · subst hj
      have hk_lt : k < k + 1 := Nat.lt_succ_self k
      simp [hk_lt, ih (Nat.le_of_succ_le hk)]
    · have hj_ne : j.1 ≠ k := fun h ↦ hj (Fin.ext h)
      have hj_iff : j.1 < k + 1 ↔ j.1 < k := by omega
      simp [hj, hj_iff, ih (Nat.le_of_succ_le hk)]

/-- Column frequency update across a complete row `Matrix.stepRow`. -/
@[simp, grind =]
theorem stepRow_freq {n : ℕ} (s : FreqSquareState n) (row : Fin n → Bool) (j : Fin n) :
    (stepRow s row).freq j = if row j then s.freq j + 1 else 0 := by
  rw [stepRow_def, stepRowPrefix_freq (startRow s) row le_rfl j, startRow_freq]
  simp [j.isLt]

/-- Preservation of threshold relations across `Matrix.stepRowPrefix`. -/
theorem stepRowPrefix_threshold_invariant {n : ℕ} (s : FreqSquareState n) (row : Fin n → Bool)
    {k : ℕ} (hk : k ≤ n)
    (hs : s.checkMaxSideLength = s.foundMaxWidth + 1)
    (hc : s.counter < s.checkMaxSideLength) :
    (stepRowPrefix s row k hk).checkMaxSideLength =
      (stepRowPrefix s row k hk).foundMaxWidth + 1 ∧
      (stepRowPrefix s row k hk).counter < (stepRowPrefix s row k hk).checkMaxSideLength := by
  induction k with
  | zero => exact ⟨hs, hc⟩
  | succ k ih =>
    obtain ⟨hs', hc'⟩ := ih (Nat.le_of_succ_le hk)
    rw [stepRowPrefix_succ]
    exact stepCell_invariant _ ⟨k, hk⟩ (row ⟨k, hk⟩) hs' hc'

/-- **Theorem 1 (Outer Loop Invariant)**: after processing rows $0, \dots, r - 1$ of $M$,
`freq j` equals `Matrix.colConsecOnes M r hr j` for every column $j \in \mathrm{Fin}\,n$. -/
theorem outer_loop_invariant {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    {r : ℕ} (hr : r ≤ m) (j : Fin n) :
    (runRowsPrefix M r hr).freq j = colConsecOnes M r hr j := by
  induction r with
  | zero =>
    rw [runRowsPrefix_zero, initFreqSquareState_freq, colConsecOnes_zero]
  | succ r ih =>
    rw [runRowsPrefix_succ, stepRow_freq, colConsecOnes_succ, ih (Nat.le_of_succ_le hr)]

/-- Row-indexed form of **Theorem 1**: after processing row $i : \mathrm{Fin}\,m$, `freq j`
equals the number of consecutive `true` entries ending at $(i, j)$ in column $j$. -/
theorem outer_loop_invariant_at_row {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (i : Fin m) (j : Fin n) :
    (runRowsPrefix M (i.1 + 1) i.isLt).freq j =
      colConsecOnes M (i.1 + 1) i.isLt j :=
  outer_loop_invariant M i.isLt j

/-- Outer-loop threshold and counter invariants for `Matrix.runRowsPrefix`:
`checkMaxSideLength = foundMaxWidth + 1` and `counter < checkMaxSideLength`. -/
theorem runRowsPrefix_invariants {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    {r : ℕ} (hr : r ≤ m) :
    (runRowsPrefix M r hr).checkMaxSideLength = (runRowsPrefix M r hr).foundMaxWidth + 1 ∧
      (runRowsPrefix M r hr).counter < (runRowsPrefix M r hr).checkMaxSideLength := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨hs, _⟩ := ih (Nat.le_of_succ_le hr)
    have hStart :
        (startRow (runRowsPrefix M r (Nat.le_of_succ_le hr))).checkMaxSideLength =
          (startRow (runRowsPrefix M r (Nat.le_of_succ_le hr))).foundMaxWidth + 1 ∧
        (startRow (runRowsPrefix M r (Nat.le_of_succ_le hr))).counter <
          (startRow (runRowsPrefix M r (Nat.le_of_succ_le hr))).checkMaxSideLength := by
      simp [hs]
    rw [runRowsPrefix_succ, stepRow_def]
    exact stepRowPrefix_threshold_invariant _ (fun j ↦ M ⟨r, hr⟩ j) le_rfl hStart.1 hStart.2

end PrefixInvariants

section InnerLoopAndCorrectness

private lemma stepRowPrefix_runRowsPrefix_threshold_invs {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (i : Fin m) {k : ℕ} (hk : k ≤ n) :
    (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
        (fun j ↦ M i j) k hk).checkMaxSideLength =
      (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
        (fun j ↦ M i j) k hk).foundMaxWidth + 1 ∧
    (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
        (fun j ↦ M i j) k hk).counter <
      (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
        (fun j ↦ M i j) k hk).checkMaxSideLength := by
  obtain ⟨hs, _⟩ := runRowsPrefix_invariants M (Nat.le_of_lt i.isLt)
  exact stepRowPrefix_threshold_invariant _ _ hk (by simpa using hs) (by simp; omega)

/-- **Theorem 2 (Inner Loop Confirmation — General Rectangle & Square)**: at column $j$ of row
$i$, starting from any inner-loop state `s` satisfying the column-run invariant
(`0 < s.checkMaxSideLength`, `s.counter ≤ j.1`, trailing `s.counter` columns prior to $j$ have
`colConsecOnes ≥ s.checkMaxSideLength`, and `s.freq j = colConsecOnes M i.1 _ j`), if
`M i j = true`, `s.checkMaxSideLength ≤ s.freq j + 1`, and `s.counter + 1 = s.checkMaxSideLength`,
then a contiguous `s.checkMaxSideLength × s.checkMaxSideLength` square of `true` entries ending at
$(i, j)$ is confirmed. -/
theorem stepCell_trigger_confirms_rect {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (i : Fin m) (j : Fin n) (s : FreqSquareState n)
    (hsPos : 0 < s.checkMaxSideLength) (hcj : s.counter ≤ j.1)
    (hrun : ∀ dc : Fin s.counter,
      s.checkMaxSideLength ≤ colConsecOnes M (i.1 + 1) i.isLt ⟨j.1 - s.counter + dc.1, by omega⟩)
    (hfreq : s.freq j = colConsecOnes M i.1 (Nat.le_of_lt i.isLt) j)
    (hM : M i j = true)
    (hle : s.checkMaxSideLength ≤ s.freq j + 1)
    (heq : s.checkMaxSideLength = s.counter + 1) :
    HasRectOfOnesEndingAt M i j s.checkMaxSideLength s.checkMaxSideLength := by
  rw [hasRectOfOnesEndingAt_iff_forall_colConsecOnes_of_pos _ _ _ _ _ hsPos]
  refine ⟨by omega, fun dc ↦ ?_⟩
  have hdcLt : dc.1 < s.counter + 1 := by rw [← heq]; exact dc.isLt
  rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hdcLt) with hdc | hdc
  · have hidx : (⟨j.1 + 1 - s.checkMaxSideLength + dc.1, by omega⟩ : Fin n) = j :=
      Fin.ext (by dsimp; omega)
    have hsub : (⟨i.1, i.isLt⟩ : Fin m) = i := Fin.ext rfl
    rw [hidx, colConsecOnes_succ, hsub, hM]
    simpa [← hfreq] using hle
  · have hdc' := hrun ⟨dc.1, hdc⟩
    have hidx : (⟨j.1 + 1 - s.checkMaxSideLength + dc.1, by omega⟩ : Fin n) =
        ⟨j.1 - s.counter + dc.1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx]
    exact hdc'

/-- Square specialization of `Matrix.stepCell_trigger_confirms_rect`. -/
theorem stepCell_trigger_confirms_square {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (i : Fin m) (j : Fin n) (s : FreqSquareState n)
    (hsPos : 0 < s.checkMaxSideLength) (hcj : s.counter ≤ j.1)
    (hrun : ∀ dc : Fin s.counter,
      s.checkMaxSideLength ≤ colConsecOnes M (i.1 + 1) i.isLt ⟨j.1 - s.counter + dc.1, by omega⟩)
    (hfreq : s.freq j = colConsecOnes M i.1 (Nat.le_of_lt i.isLt) j)
    (hM : M i j = true)
    (hle : s.checkMaxSideLength ≤ s.freq j + 1)
    (heq : s.checkMaxSideLength = s.counter + 1) :
    HasSquareEndingAt M i j s.checkMaxSideLength :=
  stepCell_trigger_confirms_rect M i j s hsPos hcj hrun hfreq hM hle heq

private lemma stepRowPrefix_runRowsPrefix_core {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) Bool) (i : Fin m) :
    ∀ (k : ℕ) (hk : k ≤ n),
      ((stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
          (fun j ↦ M i j) k hk).counter ≤ k ∧
        ∀ (dc : ℕ), dc < (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
            (fun j ↦ M i j) k hk).counter →
          ∀ (hc : k - (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
              (fun j ↦ M i j) k hk).counter + dc < n),
            (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
                (fun j ↦ M i j) k hk).checkMaxSideLength ≤
              colConsecOnes M (i.1 + 1) i.isLt
                ⟨k - (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
                  (fun j ↦ M i j) k hk).counter + dc, hc⟩) ∧
      (HasSquareUpToRow M i.1 (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)).foundMaxWidth →
        HasSquareUpToRow M (i.1 + 1)
          (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
            (fun j ↦ M i j) k hk).foundMaxWidth) := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨⟨by simp, fun dc hdc _ ↦ ?_⟩, fun hUp ↦ hUp.mono_row (by omega)⟩
    rw [stepRowPrefix_zero, startRow_counter] at hdc
    exact absurd hdc (Nat.not_lt_zero _)
  | succ k ih =>
    obtain ⟨⟨hck, hrun⟩, hsound⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨hs, hcw⟩ := stepRowPrefix_runRowsPrefix_threshold_invs M i (Nat.le_of_succ_le hk)
    have hfreqk :
        (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
            (fun j ↦ M i j) k (Nat.le_of_succ_le hk)).freq ⟨k, hk⟩ =
          colConsecOnes M i.1 (Nat.le_of_lt i.isLt) ⟨k, hk⟩ := by
      rw [stepRowPrefix_freq, startRow_freq, outer_loop_invariant]
      simp
    have hcolk :
        colConsecOnes M (i.1 + 1) i.isLt ⟨k, hk⟩ =
          if M i ⟨k, hk⟩ then
            (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
              (fun j ↦ M i j) k (Nat.le_of_succ_le hk)).freq ⟨k, hk⟩ + 1
          else 0 := by
      have hsub : (⟨i.1, i.isLt⟩ : Fin m) = i := Fin.ext rfl
      rw [colConsecOnes_succ, hsub, hfreqk]
    rw [stepRowPrefix_succ]
    by_cases hval : M i ⟨k, hk⟩ = true
    · rw [hval]
      by_cases hlt :
          (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
              (fun j ↦ M i j) k (Nat.le_of_succ_le hk)).freq ⟨k, hk⟩ + 1 <
            (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
              (fun j ↦ M i j) k (Nat.le_of_succ_le hk)).checkMaxSideLength
      · rw [stepCell_true_of_lt _ ⟨k, hk⟩ hlt]
        exact ⟨⟨Nat.zero_le _, fun _ hdc _ ↦ absurd hdc (Nat.not_lt_zero _)⟩, hsound⟩
      · have hle :
            (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
                (fun j ↦ M i j) k (Nat.le_of_succ_le hk)).checkMaxSideLength ≤
              (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
                (fun j ↦ M i j) k (Nat.le_of_succ_le hk)).freq ⟨k, hk⟩ + 1 :=
          Nat.le_of_not_lt hlt
        by_cases heq :
            (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
                (fun j ↦ M i j) k (Nat.le_of_succ_le hk)).checkMaxSideLength =
              (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
                (fun j ↦ M i j) k (Nat.le_of_succ_le hk)).counter + 1
        · rw [stepCell_true_of_trigger _ ⟨k, hk⟩ hle heq]
          refine ⟨⟨Nat.zero_le _, fun _ hdc _ ↦ absurd hdc (Nat.not_lt_zero _)⟩, fun _ ↦ ?_⟩
          have hsPos : 0 <
              (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
                (fun j ↦ M i j) k (Nat.le_of_succ_le hk)).checkMaxSideLength := by omega
          have hrunFin : ∀ dc : Fin (stepRowPrefix
                (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
                (fun j ↦ M i j) k (Nat.le_of_succ_le hk)).counter,
              (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
                (fun j ↦ M i j) k (Nat.le_of_succ_le hk)).checkMaxSideLength ≤
                colConsecOnes M (i.1 + 1) i.isLt
                  ⟨k - (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
                    (fun j ↦ M i j) k (Nat.le_of_succ_le hk)).counter + dc.1, by omega⟩ :=
            fun dc ↦ hrun dc.1 dc.isLt (by omega)
          have hSq : HasSquareEndingAt M i ⟨k, hk⟩
              (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
                (fun j ↦ M i j) k (Nat.le_of_succ_le hk)).checkMaxSideLength :=
            stepCell_trigger_confirms_square M i ⟨k, hk⟩ _ hsPos hck hrunFin hfreqk
              hval hle heq
          refine Or.inr ⟨i, Nat.lt_succ_self i.1, ⟨k, hk⟩, ?_⟩
          dsimp
          rwa [← hs]
        · rw [stepCell_true_of_le_ne _ ⟨k, hk⟩ hle heq]
          refine ⟨⟨by dsimp; omega, fun dc hdc hc ↦ ?_⟩, hsound⟩
          dsimp at hdc hc
          rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hdc) with hdcEq | hdcLt
          · have hidx : (⟨k + 1 -
                ((stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
                  (fun j ↦ M i j) k (Nat.le_of_succ_le hk)).counter + 1) + dc,
                hc⟩ : Fin n) = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
            rw [hidx, hcolk, hval]
            simpa using hle
          · have hdc' := hrun dc hdcLt (by omega)
            have hidx : (⟨k + 1 -
                ((stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
                  (fun j ↦ M i j) k (Nat.le_of_succ_le hk)).counter + 1) + dc,
                hc⟩ : Fin n) =
                ⟨k - (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
                  (fun j ↦ M i j) k (Nat.le_of_succ_le hk)).counter + dc, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx]
            exact hdc'
    · have hfalse : M i ⟨k, hk⟩ = false := Bool.eq_false_iff.mpr hval
      rw [hfalse, stepCell_false]
      exact ⟨⟨Nat.zero_le _, fun _ hdc _ ↦ absurd hdc (Nat.not_lt_zero _)⟩, hsound⟩

/-- **Theorem 2 (Inner Loop Invariant)**: along a fixed row $i$ of $M$, starting from the
row-start state `startRow (runRowsPrefix M i.1 _)` (with `counter = 0`) and scanning columns
$0, \dots, k - 1$ (`k ≤ n`), `counter ≤ k`, `counter < checkMaxSideLength`, and the trailing
`counter` columns all satisfy `colConsecOnes ≥ checkMaxSideLength`. -/
theorem inner_loop_invariant {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (i : Fin m)
    {k : ℕ} (hk : k ≤ n) :
    (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
        (fun j ↦ M i j) k hk).counter <
      (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
        (fun j ↦ M i j) k hk).checkMaxSideLength ∧
    ∃ (_ : (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
        (fun j ↦ M i j) k hk).counter ≤ k),
      ∀ dc : Fin (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
          (fun j ↦ M i j) k hk).counter,
        (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
            (fun j ↦ M i j) k hk).checkMaxSideLength ≤
          colConsecOnes M (i.1 + 1) i.isLt
            ⟨k - (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
              (fun j ↦ M i j) k hk).counter + dc.1, by omega⟩ := by
  have h1 := (stepRowPrefix_runRowsPrefix_threshold_invs M i hk).2
  obtain ⟨h2, h3⟩ := (stepRowPrefix_runRowsPrefix_core M i k hk).1
  exact ⟨h1, h2, fun dc ↦ h3 dc.1 dc.isLt (by omega)⟩

private lemma counter_ge_along_valid_run {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    (i : Fin m) (b d : ℕ) (hbd : b + d ≤ n)
    (hNoTrig : (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
      (fun j ↦ M i j) (b + d) hbd).foundMaxWidth =
      (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)).foundMaxWidth)
    (hValid : ∀ c : Fin d,
      (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)).checkMaxSideLength ≤
        colConsecOnes M (i.1 + 1) i.isLt ⟨b + c.1, by omega⟩) :
    d ≤ (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
      (fun j ↦ M i j) (b + d) hbd).counter := by
  induction d with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    have hbd' : b + d ≤ n := Nat.le_of_succ_le hbd
    have hMono1 : (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)).foundMaxWidth ≤
        (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
          (fun j ↦ M i j) (b + d) hbd').foundMaxWidth := by
      simpa using stepRowPrefix_foundMaxWidth_le
        (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt))) _ hbd'
    have hMono2 : (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
          (fun j ↦ M i j) (b + d) hbd').foundMaxWidth ≤
        (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
          (fun j ↦ M i j) (b + (d + 1)) hbd).foundMaxWidth :=
      stepRowPrefix_foundMaxWidth_mono _ _ (Nat.le_succ _) hbd
    have hNoTrig' : (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
          (fun j ↦ M i j) (b + d) hbd').foundMaxWidth =
        (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)).foundMaxWidth :=
      le_antisymm (hMono2.trans hNoTrig.le) hMono1
    have hValid' : ∀ c : Fin d,
        (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)).checkMaxSideLength ≤
          colConsecOnes M (i.1 + 1) i.isLt ⟨b + c.1, by omega⟩ :=
      fun c ↦ hValid ⟨c.1, Nat.lt_succ_of_lt c.isLt⟩
    have ihd := ih hbd' hNoTrig' hValid'
    obtain ⟨hs, _⟩ := stepRowPrefix_runRowsPrefix_threshold_invs M i hbd'
    have hs0 := (runRowsPrefix_invariants M (Nat.le_of_lt i.isLt)).1
    have hSideEq : (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
          (fun j ↦ M i j) (b + d) hbd').checkMaxSideLength =
        (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)).checkMaxSideLength := by
      omega
    have hcol : (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)).checkMaxSideLength ≤
        colConsecOnes M (i.1 + 1) i.isLt ⟨b + d, hbd⟩ :=
      hValid ⟨d, Nat.lt_succ_self d⟩
    have hfreq : (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
          (fun j ↦ M i j) (b + d) hbd').freq ⟨b + d, hbd⟩ =
        colConsecOnes M i.1 (Nat.le_of_lt i.isLt) ⟨b + d, hbd⟩ := by
      rw [stepRowPrefix_freq, startRow_freq, outer_loop_invariant]
      simp
    have hvalTrue : M i ⟨b + d, hbd⟩ = true := by
      by_contra hfalse
      simp only [Bool.not_eq_true] at hfalse
      have hsub : (⟨i.1, i.isLt⟩ : Fin m) = i := Fin.ext rfl
      have hzero : colConsecOnes M (i.1 + 1) i.isLt ⟨b + d, hbd⟩ = 0 := by
        rw [colConsecOnes_succ, hsub, hfalse]
        rfl
      omega
    have hle : (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
          (fun j ↦ M i j) (b + d) hbd').checkMaxSideLength ≤
        (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
          (fun j ↦ M i j) (b + d) hbd').freq ⟨b + d, hbd⟩ + 1 := by
      have hsub : (⟨i.1, i.isLt⟩ : Fin m) = i := Fin.ext rfl
      have hsucc : colConsecOnes M (i.1 + 1) i.isLt ⟨b + d, hbd⟩ =
          (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
            (fun j ↦ M i j) (b + d) hbd').freq ⟨b + d, hbd⟩ + 1 := by
        rw [colConsecOnes_succ, hsub, hvalTrue, ← hfreq]
        simp
      omega
    have hStepEq : stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
          (fun j ↦ M i j) (b + (d + 1)) hbd =
        stepCell (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
          (fun j ↦ M i j) (b + d) hbd') ⟨b + d, hbd⟩ (M i ⟨b + d, hbd⟩) := by
      have hbd1 : b + d + 1 ≤ n := by omega
      have heq1 : stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
          (fun j ↦ M i j) (b + (d + 1)) hbd =
          stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
            (fun j ↦ M i j) (b + d + 1) hbd1 := by
        congr 1
      rw [heq1, stepRowPrefix_succ]
    have hne : (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
          (fun j ↦ M i j) (b + d) hbd').checkMaxSideLength ≠
        (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
          (fun j ↦ M i j) (b + d) hbd').counter + 1 := by
      intro heq
      have hstep : (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
            (fun j ↦ M i j) (b + (d + 1)) hbd).foundMaxWidth =
          (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
            (fun j ↦ M i j) (b + d) hbd').foundMaxWidth + 1 := by
        rw [hStepEq, hvalTrue, stepCell_true_of_trigger _ ⟨b + d, hbd⟩ hle heq]
      omega
    have hstepCounter : (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
          (fun j ↦ M i j) (b + (d + 1)) hbd).counter =
        (stepRowPrefix (startRow (runRowsPrefix M i.1 (Nat.le_of_lt i.isLt)))
          (fun j ↦ M i j) (b + d) hbd').counter + 1 := by
      rw [hStepEq, hvalTrue, stepCell_true_of_le_ne _ ⟨b + d, hbd⟩ hle hne]
    rw [hstepCounter]
    omega

/-- Exact row-prefix invariant connecting `runRowsPrefix` to `HasSquareUpToRow`: for every
row prefix $r \le m$ and side length $k \in \mathbb{N}$, $k \le (\mathrm{runRowsPrefix}\,M\,r).
\mathrm{foundMaxWidth} \iff \mathrm{HasSquareUpToRow}\,M\,r\,k$. -/
theorem le_runRowsPrefix_foundMaxWidth_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool)
    {r : ℕ} (hr : r ≤ m) (k : ℕ) :
    k ≤ (runRowsPrefix M r hr).foundMaxWidth ↔ HasSquareUpToRow M r k := by
  induction r generalizing k with
  | zero =>
    rw [runRowsPrefix_zero, initFreqSquareState_foundMaxWidth, hasSquareUpToRow_zero]
    exact Nat.le_zero
  | succ r ih =>
    have hSound : HasSquareUpToRow M (r + 1) ((runRowsPrefix M (r + 1) hr).foundMaxWidth) := by
      have hSoundPrev : HasSquareUpToRow M r
          ((runRowsPrefix M r (Nat.le_of_succ_le hr)).foundMaxWidth) :=
        (ih (Nat.le_of_succ_le hr) _).mp le_rfl
      rw [runRowsPrefix_succ, stepRow_def]
      exact (stepRowPrefix_runRowsPrefix_core M ⟨r, hr⟩ n le_rfl).2 hSoundPrev
    constructor
    · intro hk
      exact hSound.mono_side hk
    · intro hUp
      cases k with
      | zero => exact Nat.zero_le _
      | succ k' =>
        rcases hUp with h0 | ⟨i, hi, j, hSq⟩
        · exact absurd h0 (Nat.succ_ne_zero _)
        · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hir | hir
          · have hprev : k' + 1 ≤ (runRowsPrefix M r (Nat.le_of_succ_le hr)).foundMaxWidth :=
              (ih (Nat.le_of_succ_le hr) (k' + 1)).mpr (Or.inr ⟨i, hir, j, hSq⟩)
            rw [runRowsPrefix_succ]
            exact hprev.trans (stepRow_foundMaxWidth_le _ _)
          · have hieq : i = ⟨r, hr⟩ := Fin.ext hir
            subst hieq
            have hk'le : k' ≤ (runRowsPrefix M r (Nat.le_of_succ_le hr)).foundMaxWidth := by
              cases k' with
              | zero => exact Nat.zero_le _
              | succ k'' =>
                have hPrevUp : HasSquareUpToRow M r (k'' + 1) :=
                  HasSquareUpToRow.pred_of_succ (Nat.succ_pos k'')
                    (Or.inr ⟨⟨r, hr⟩, Nat.lt_succ_self r, j, hSq⟩)
                exact (ih (Nat.le_of_succ_le hr) (k'' + 1)).mpr hPrevUp
            by_contra hlt
            have hMonoRow := stepRow_foundMaxWidth_le
              (runRowsPrefix M r (Nat.le_of_succ_le hr)) (fun c ↦ M ⟨r, hr⟩ c)
            rw [← runRowsPrefix_succ] at hMonoRow
            have htEq : (runRowsPrefix M r (Nat.le_of_succ_le hr)).foundMaxWidth = k' := by omega
            have hfEq : (runRowsPrefix M (r + 1) hr).foundMaxWidth = k' := by omega
            have hs0Invs := runRowsPrefix_invariants M (Nat.le_of_succ_le hr)
            have hRect : HasRectOfOnesEndingAt M ⟨r, hr⟩ j (k' + 1) (k' + 1) := hSq
            rw [hasRectOfOnesEndingAt_iff_forall_colConsecOnes_of_pos _ _ _ _ _
              (Nat.zero_lt_succ k')] at hRect
            rcases hRect with ⟨hjBound, hallCol⟩
            have hbLe : j.1 + 1 - (k' + 1) + k' ≤ n := by omega
            have hbEq : j.1 + 1 - (k' + 1) + k' = j.1 := by omega
            have hEndEq : (stepRowPrefix (startRow (runRowsPrefix M r (Nat.le_of_succ_le hr)))
                (fun c ↦ M ⟨r, hr⟩ c) n le_rfl).foundMaxWidth =
                (runRowsPrefix M r (Nat.le_of_succ_le hr)).foundMaxWidth := by
              rw [runRowsPrefix_succ, stepRow_def] at hfEq
              omega
            have hNoTrigK : (stepRowPrefix (startRow (runRowsPrefix M r (Nat.le_of_succ_le hr)))
                (fun c ↦ M ⟨r, hr⟩ c) (j.1 + 1 - (k' + 1) + k') hbLe).foundMaxWidth =
                (runRowsPrefix M r (Nat.le_of_succ_le hr)).foundMaxWidth := by
              have h1 := stepRowPrefix_foundMaxWidth_le
                (startRow (runRowsPrefix M r (Nat.le_of_succ_le hr))) (fun c ↦ M ⟨r, hr⟩ c) hbLe
              have h2 := stepRowPrefix_foundMaxWidth_mono
                (startRow (runRowsPrefix M r (Nat.le_of_succ_le hr))) (fun c ↦ M ⟨r, hr⟩ c)
                hbLe le_rfl
              rw [startRow_foundMaxWidth] at h1
              omega
            have hValidK : ∀ c : Fin k',
                (runRowsPrefix M r (Nat.le_of_succ_le hr)).checkMaxSideLength ≤
                  colConsecOnes M (r + 1) hr ⟨j.1 + 1 - (k' + 1) + c.1, by omega⟩ := by
              intro c
              have hc1 := hallCol ⟨c.1, Nat.lt_succ_of_lt c.isLt⟩
              have hcFin : (⟨j.1 + 1 - k'.succ + (⟨c.1, Nat.lt_succ_of_lt c.isLt⟩ : Fin k'.succ).1,
                  by omega⟩ : Fin n) = ⟨j.1 + 1 - (k' + 1) + c.1, by omega⟩ :=
                Fin.ext rfl
              dsimp only [Fin.val_mk] at hc1
              rw [hcFin] at hc1
              exact le_trans (by omega) hc1
            have hCounterGe : k' ≤
                (stepRowPrefix (startRow (runRowsPrefix M r (Nat.le_of_succ_le hr)))
                  (fun c ↦ M ⟨r, hr⟩ c) (j.1 + 1 - (k' + 1) + k') hbLe).counter :=
              counter_ge_along_valid_run M ⟨r, hr⟩ (j.1 + 1 - (k' + 1)) k' hbLe
                hNoTrigK hValidK
            have hsInvs := stepRowPrefix_runRowsPrefix_threshold_invs M ⟨r, hr⟩ hbLe
            dsimp at hsInvs
            have hCounterEq :
                (stepRowPrefix (startRow (runRowsPrefix M r (Nat.le_of_succ_le hr)))
                  (fun c ↦ M ⟨r, hr⟩ c) (j.1 + 1 - (k' + 1) + k') hbLe).counter = k' := by
              omega
            have heqTrig :
                (stepRowPrefix (startRow (runRowsPrefix M r (Nat.le_of_succ_le hr)))
                  (fun c ↦ M ⟨r, hr⟩ c) (j.1 + 1 - (k' + 1) + k') hbLe).checkMaxSideLength =
                (stepRowPrefix (startRow (runRowsPrefix M r (Nat.le_of_succ_le hr)))
                  (fun c ↦ M ⟨r, hr⟩ c) (j.1 + 1 - (k' + 1) + k') hbLe).counter + 1 := by
              omega
            have hcolJ : k' + 1 ≤ colConsecOnes M (r + 1) hr j := by
              have hc1 := hallCol ⟨k', Nat.lt_succ_self k'⟩
              have hidx : (⟨j.1 + 1 - (k' + 1) + k', by omega⟩ : Fin n) = j :=
                Fin.ext (by dsimp; omega)
              rwa [hidx] at hc1
            have hMJ : M ⟨r, hr⟩ j = true := by
              by_contra hfalse
              simp only [Bool.not_eq_true] at hfalse
              have hzero : colConsecOnes M (r + 1) hr j = 0 := by
                rw [colConsecOnes_succ, hfalse]
                rfl
              omega
            have hfreqJ : (stepRowPrefix (startRow (runRowsPrefix M r (Nat.le_of_succ_le hr)))
                (fun c ↦ M ⟨r, hr⟩ c) (j.1 + 1 - (k' + 1) + k') hbLe).freq j =
                colConsecOnes M r (Nat.le_of_succ_le hr) j := by
              have hnot : ¬ j.1 < j.1 + 1 - (k' + 1) + k' := by omega
              rw [stepRowPrefix_freq, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
                startRow_freq, outer_loop_invariant]
            have hleJ : (stepRowPrefix (startRow (runRowsPrefix M r (Nat.le_of_succ_le hr)))
                (fun c ↦ M ⟨r, hr⟩ c) (j.1 + 1 - (k' + 1) + k') hbLe).checkMaxSideLength ≤
                (stepRowPrefix (startRow (runRowsPrefix M r (Nat.le_of_succ_le hr)))
                  (fun c ↦ M ⟨r, hr⟩ c) (j.1 + 1 - (k' + 1) + k') hbLe).freq j + 1 := by
              have hsucc : colConsecOnes M (r + 1) hr j =
                  (stepRowPrefix (startRow (runRowsPrefix M r (Nat.le_of_succ_le hr)))
                    (fun c ↦ M ⟨r, hr⟩ c) (j.1 + 1 - (k' + 1) + k') hbLe).freq j + 1 := by
                rw [colConsecOnes_succ, hMJ, ← hfreqJ]
                simp
              omega
            have hSub : stepRowPrefix (startRow (runRowsPrefix M r (Nat.le_of_succ_le hr)))
                (fun c ↦ M ⟨r, hr⟩ c) j.1 (Nat.le_of_lt j.isLt) =
                stepRowPrefix (startRow (runRowsPrefix M r (Nat.le_of_succ_le hr)))
                  (fun c ↦ M ⟨r, hr⟩ c) (j.1 + 1 - (k' + 1) + k') hbLe := by
              congr 1
              exact hbEq.symm
            have hTrigStep :
                (stepRowPrefix (startRow (runRowsPrefix M r (Nat.le_of_succ_le hr)))
                  (fun c ↦ M ⟨r, hr⟩ c) (j.1 + 1) j.isLt).foundMaxWidth =
                  (stepRowPrefix (startRow (runRowsPrefix M r (Nat.le_of_succ_le hr)))
                    (fun c ↦ M ⟨r, hr⟩ c) (j.1 + 1 - (k' + 1) + k') hbLe).foundMaxWidth + 1 := by
              have hPred : (⟨j.1, j.isLt⟩ : Fin n) = j := Fin.ext rfl
              rw [stepRowPrefix_succ, hPred, hSub, hMJ,
                stepCell_true_of_trigger _ j hleJ heqTrig]
            have hMonoEnd :
                (stepRowPrefix (startRow (runRowsPrefix M r (Nat.le_of_succ_le hr)))
                  (fun c ↦ M ⟨r, hr⟩ c) (j.1 + 1) j.isLt).foundMaxWidth ≤
                (stepRowPrefix (startRow (runRowsPrefix M r (Nat.le_of_succ_le hr)))
                  (fun c ↦ M ⟨r, hr⟩ c) n le_rfl).foundMaxWidth :=
              stepRowPrefix_foundMaxWidth_mono _ _ j.isLt le_rfl
            omega

/-- **Corollary 1 (Single-Pass Maximal Square Detection Correctness — Side Length)**:
the frequency-based algorithm `Matrix.maximalSquareSideAlg M` computes the exact maximal square
side length `Matrix.maxSquareSide M` for every binary matrix
$M \in \{\mathrm{false}, \mathrm{true}\}^{m \times n}$. -/
theorem maximalSquareSideAlg_eq_maxSquareSide {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    maximalSquareSideAlg M = maxSquareSide M := by
  apply le_antisymm
  · rw [le_maxSquareSide_iff, ← hasSquareUpToRow_m_iff]
    exact (le_runRowsPrefix_foundMaxWidth_iff M le_rfl _).mp le_rfl
  · rw [maximalSquareSideAlg_def, runFreqSquare_def, le_runRowsPrefix_foundMaxWidth_iff,
      hasSquareUpToRow_m_iff]
    exact hasSquareOfOnes_maxSquareSide M

/-- **Corollary 1 (Single-Pass Maximal Square Detection Correctness — Area)**:
Listing 1 / Algorithm 1 `Matrix.maximalSquareAreaAlg M` returns the exact maximal square area
`Matrix.maxSquareArea M`. -/
theorem maximalSquareAreaAlg_eq_maxSquareArea {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    maximalSquareAreaAlg M = maxSquareArea M := by
  rw [maximalSquareAreaAlg_def, maxSquareArea_def, maximalSquareSideAlg_eq_maxSquareSide]

/-- Equivalence between `Matrix.maximalSquareSideAlg M` and standard Eq. (1) dynamic programming
`Matrix.stdDPMaxSide M`. -/
theorem maximalSquareSideAlg_eq_stdDPMaxSide {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    maximalSquareSideAlg M = stdDPMaxSide M := by
  rw [maximalSquareSideAlg_eq_maxSquareSide, stdDPMaxSide_eq_maxSquareSide]

/-- Equivalence between `Matrix.maximalSquareAreaAlg M` and standard Eq. (1) dynamic programming
`Matrix.stdDPMaxArea M`. -/
theorem maximalSquareAreaAlg_eq_stdDPMaxArea {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) :
    maximalSquareAreaAlg M = stdDPMaxArea M := by
  rw [maximalSquareAreaAlg_eq_maxSquareArea, stdDPMaxArea_eq_maxSquareArea]

end InnerLoopAndCorrectness

end Matrix

end Papers.arxiv_2503_18974
