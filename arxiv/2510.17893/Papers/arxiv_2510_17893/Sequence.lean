module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Liu, Vadim Ponomarenko, "A Closed Form
   for the Pulsar Sequence", arXiv:2510.17893 (v1), https://arxiv.org/abs/2510.17893. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17893.Lifting

import Mathlib.Tactic.Linarith

/-!
# Pulsar and Dual Sequence Triangular Arrays

Formalization of the spiral-piece partition of an `N × N` grid into `N` Dual pieces and `N - 1`
Pulsar pieces (each lying in a single row or column), the Pulsar sequence triangular array
`p(a, b)` (`1 ≤ b ≤ a`), the Dual sequence triangular array `d_N(a, b)` (`1 ≤ b ≤ a ≤ N`), the
duality identity `d_N(a, b) = N + 1 - p(a, b)`, involution `((p(a, b))_N)_N = p(a, b)`, the
symmetric sum property `p(a, b) + p(a, a + 1 - b) = a + 1`, and the full-puzzle determination from
`p(a, b)` and `d_N(a, b)` from Liu and Ponomarenko (`arXiv:2510.17893v1`, Section "Introduction",
lines 251–600).

## Main declarations

- `Papers.arxiv_2510_17893.pulsarSeq`: the `(a, b)`-th entry `p(a, b)` of the Pulsar sequence
  triangular array (`1 ≤ b ≤ a`).
- `Papers.arxiv_2510_17893.dualSeq`: the `(a, b)`-th entry `d_N(a, b)` of the Dual sequence
  triangular array (`1 ≤ b ≤ a ≤ N`).
- `Papers.arxiv_2510_17893.pulsarSeq_eq_pulsarPuzzle`: agreement of `p(a, b)` with the `a`-th
  Pulsar piece in the unique Pulsar puzzle of any size `N ≥ a + 1`.
- `Papers.arxiv_2510_17893.dualSeq_eq`: `d_N(a, b) = N + 1 - p(a, b)` for `1 ≤ b ≤ a ≤ N`.
- `Papers.arxiv_2510_17893.dualSeq_involutive`: `N + 1 - d_N(a, b) = p(a, b)` for `1 ≤ b ≤ a ≤ N`.
- `Papers.arxiv_2510_17893.pulsarSeq_symm_sum`: `p(a, b) + p(a, a + 1 - b) = a + 1` for
  `1 ≤ b ≤ a`.
- `Papers.arxiv_2510_17893.existsUnique_dualCell_of_isCircled` /
  `existsUnique_pulsarCell_of_not_isCircled`: unique spiral-piece partition of circled and
  uncircled grid cells into `N` Dual pieces and `N - 1` Pulsar pieces.
- `Papers.arxiv_2510_17893.dualCell_same_row_or_col` / `pulsarCell_same_row_or_col`: every
  Dual or Pulsar spiral piece lies in a single row or column.
- `Papers.arxiv_2510_17893.pulsarPuzzle_eq_of_isCircled` /
  `pulsarPuzzle_eq_of_not_isCircled`: full-puzzle entry characterization determining every circled
  and uncircled cell of `pulsarPuzzle N hN` from `pulsarSeq`.

## Source correspondence

Section "Introduction" (`main.tex`, lines 251–600):
- Spiral-piece partition and single-row/column pieces (line 251):
  `existsUnique_dualCell_of_isCircled`, `existsUnique_pulsarCell_of_not_isCircled`,
  `dualCell_same_row_or_col`, `pulsarCell_same_row_or_col`.
- Pulsar and Dual triangular arrays (lines 495–591): `pulsarSeq`, `dualSeq`,
  `pulsarSeq_eq_pulsarPuzzle`.
- Dual identity and involution (line 596): `dualSeq_eq`, `dualSeq_involutive`.
- Symmetric sum property (line 596): `pulsarSeq_symm_sum`.
- Full-puzzle determination from `p(a, b)` and `d_N(a, b)` (line 599):
  `pulsarPuzzle_eq_of_isCircled`, `pulsarPuzzle_eq_of_not_isCircled`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_17893

/-- The `(a, b)`-th entry `p(a, b)` (`1 ≤ b ≤ a`) of the Pulsar sequence triangular array,
defined as the `1`-indexed digit in the `b`-th cell of the `a`-th Pulsar piece of the unique
Pulsar puzzle of size `a + 1`. -/
noncomputable def pulsarSeq (a b : ℕ) : ℕ :=
  if ha : 1 ≤ a then
    (pulsarPuzzle (a + 1) (by omega)
      (pulsarCell a a b).1 (pulsarCell a a b).2).val + 1
  else 0

/-- The `(a, b)`-th entry `d_N(a, b)` (`1 ≤ b ≤ a ≤ N`) of the Dual sequence triangular array
for a puzzle of size `N`, defined as the `1`-indexed digit in the `b`-th cell of the `a`-th Dual
piece of the unique Pulsar puzzle of size `N`. -/
noncomputable def dualSeq (N a b : ℕ) : ℕ :=
  if hN : 1 ≤ N then
    let c := dualCell (N - 1) a b
    (pulsarPuzzle N hN ⟨c.1.val, by have := c.1.isLt; omega⟩
      ⟨c.2.val, by have := c.2.isLt; omega⟩).val + 1
  else 0

private lemma dualCell_cast_fst (m a b : ℕ) :
    (⟨(dualCell (m + 1 - 1) a b).1.val, by
      have := (dualCell (m + 1 - 1) a b).1.isLt; omega⟩ : Fin (m + 1)) =
      (dualCell m a b).1 :=
  Fin.ext (congrArg (fun k ↦ (dualCell k a b).1.val) (Nat.add_sub_cancel m 1))

private lemma dualCell_cast_snd (m a b : ℕ) :
    (⟨(dualCell (m + 1 - 1) a b).2.val, by
      have := (dualCell (m + 1 - 1) a b).2.isLt; omega⟩ : Fin (m + 1)) =
      (dualCell m a b).2 :=
  Fin.ext (congrArg (fun k ↦ (dualCell k a b).2.val) (Nat.add_sub_cancel m 1))

private lemma pulsarCell_cast_fst (m a b : ℕ) :
    (⟨(pulsarCell (m + 1 - 1) a b).1.val, by
      have := (pulsarCell (m + 1 - 1) a b).1.isLt; omega⟩ : Fin (m + 1)) =
      (pulsarCell m a b).1 :=
  Fin.ext (congrArg (fun k ↦ (pulsarCell k a b).1.val) (Nat.add_sub_cancel m 1))

private lemma pulsarCell_cast_snd (m a b : ℕ) :
    (⟨(pulsarCell (m + 1 - 1) a b).2.val, by
      have := (pulsarCell (m + 1 - 1) a b).2.isLt; omega⟩ : Fin (m + 1)) =
      (pulsarCell m a b).2 :=
  Fin.ext (congrArg (fun k ↦ (pulsarCell k a b).2.val) (Nat.add_sub_cancel m 1))

lemma dualSeq_succ (m a b : ℕ) :
    dualSeq (m + 1) a b =
      (pulsarPuzzle (m + 1) (by omega) (dualCell m a b).1 (dualCell m a b).2).val + 1 := by
  have hm : 1 ≤ m + 1 := by omega
  simp only [dualSeq, hm, ↓reduceDIte]
  rw [dualCell_cast_fst, dualCell_cast_snd]

private lemma liftPuzzle_apply {m : ℕ} {L' : LatinSquare (Fin (m + 1))}
    (ht' : HasTieredEntries L') (r c : Fin (m + 2)) :
    liftPuzzle ht' r c = liftGrid L' r c := rfl

/-- For any `N ≥ a + 1` (`1 ≤ b ≤ a`), the `b`-th cell of the `a`-th Pulsar piece in the unique
Pulsar puzzle of size `N` contains `p(a, b)`. -/
theorem pulsarSeq_eq_pulsarPuzzle {N a b : ℕ} (hN : 1 ≤ N) (hb : 1 ≤ b) (hba : b ≤ a)
    (haN : a ≤ N - 1) :
    pulsarSeq a b =
      (pulsarPuzzle N hN ⟨(pulsarCell (N - 1) a b).1.val, by
          have := (pulsarCell (N - 1) a b).1.isLt; omega⟩
        ⟨(pulsarCell (N - 1) a b).2.val, by
          have := (pulsarCell (N - 1) a b).2.isLt; omega⟩).val + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  rw [pulsarCell_cast_fst, pulsarCell_cast_snd]
  induction m generalizing a b with
  | zero => omega
  | succ k ih =>
    by_cases ha : a = k + 1
    · subst ha
      have ha1 : 1 ≤ k + 1 := by omega
      simp only [pulsarSeq, ha1, ↓reduceDIte]
    · simp only [pulsarCell_succ_of_ne ha]
      rw [← liftPuzzle_pulsarPuzzle k]
      simp only [liftPuzzle_apply, liftGrid_rotCW]
      have huncirc : isCircled (k + 1) (pulsarCell k a b).1 (pulsarCell k a b).2 = false :=
        isCircled_pulsarCell hb hba (by omega)
      simp only [huncirc, Bool.false_eq_true, ↓reduceIte]
      exact ih hb hba (by omega) (by omega)

/-- For `1 ≤ b ≤ a`, `p(a, b)` equals one plus the number of uncircled cells in column `b - 1` of
an `a × a` Pulsar grid. -/
lemma pulsarSeq_eq_colUncircledCount {a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) :
    pulsarSeq a b = colUncircledCount a ⟨b - 1, by omega⟩ + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
  have ha1 : 1 ≤ m + 1 := by omega
  simp only [pulsarSeq, ha1, ↓reduceDIte, pulsarCell_succ_self]
  let r' : Fin (m + 1) := ⟨b - 1, by omega⟩
  have hmod : (⟨b % (m + 2), Nat.mod_lt _ (Nat.zero_lt_succ _)⟩ : Fin (m + 2)) =
      ⟨r'.val + 1, Nat.succ_lt_succ r'.isLt⟩ := by
    ext
    dsimp only [r']
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hmod, ← liftPuzzle_pulsarPuzzle m]
  simp only [liftPuzzle_apply, liftGrid_succ_zero]
  rfl

lemma pulsarSeq_bounds {a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) :
    1 ≤ pulsarSeq a b ∧ pulsarSeq a b ≤ a := by
  rw [pulsarSeq_eq_colUncircledCount hb hba]
  have hlt := colUncircledCount_lt a (by omega) ⟨b - 1, by omega⟩
  omega

/-- In an `(m + 1) × (m + 1)` Pulsar grid (`1 ≤ i ≤ m`), symmetric rows `i` and `m + 1 - i` have
uncircled counts summing to `m + 1`. -/
lemma rowUncircledCount_symm_sum {m i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) :
    rowUncircledCount (m + 1) ⟨i, by omega⟩ +
      rowUncircledCount (m + 1) ⟨m + 1 - i, by omega⟩ = m + 1 := by
  induction m using Nat.strong_induction_on generalizing i with
  | ind m ih =>
    rcases m with _ | s
    · omega
    · let i1 : Fin (s + 1) := ⟨i - 1, by omega⟩
      let i2 : Fin (s + 1) := ⟨s + 1 - i, by omega⟩
      have h1 : (⟨i, by omega⟩ : Fin (s + 2)) = ⟨i1.val + 1, Nat.succ_lt_succ i1.isLt⟩ := by
        ext; dsimp only [i1]; omega
      have h2 : (⟨s + 2 - i, by omega⟩ : Fin (s + 2)) =
          ⟨i2.val + 1, Nat.succ_lt_succ i2.isLt⟩ := by
        ext; dsimp only [i2]; omega
      rw [h1, h2, rowUncircledCount_succ, rowUncircledCount_succ]
      have hlast : colUncircledCount (s + 1) ⟨s, by omega⟩ = 0 := by
        change (Finset.univ.filter (fun r : Fin (s + 1) ↦
          isCircled (s + 1) r ⟨(s + 1) - 1, by omega⟩ = false)).card = 0
        rw [Finset.card_eq_zero]
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          isCircled_last_col (s + 1) (by omega) r, Bool.true_eq_false, Finset.notMem_empty]
      by_cases hi_eq1 : i = 1
      · subst hi_eq1
        have hi1_eq : i1 = ⟨0, by omega⟩ := Fin.ext rfl
        have hi2_eq : i2 = ⟨s, by omega⟩ := Fin.ext (by dsimp only [i2]; omega)
        rw [hi1_eq, hi2_eq, hlast]
        cases s with
        | zero =>
          change 1 + ((Finset.univ.filter (fun _ : Fin 1 ↦ true = false)).card + (1 + 0)) = 2
          simp
        | succ t =>
          rw [colUncircledCount_zero]
          omega
      · by_cases hi_eqs : i = s + 1
        · subst hi_eqs
          have hi1_eq : i1 = ⟨s, by omega⟩ := Fin.ext (by dsimp only [i1]; omega)
          have hi2_eq : i2 = ⟨0, by omega⟩ := Fin.ext (by dsimp only [i2]; omega)
          rw [hi1_eq, hi2_eq, hlast]
          cases s with
          | zero => omega
          | succ t =>
            rw [colUncircledCount_zero]
            omega
        · obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
          have hi2_ge : 2 ≤ i := by omega
          have hi_le : i - 1 ≤ t := by omega
          let c1' : Fin (t + 1) := ⟨i - 2, by omega⟩
          let c2' : Fin (t + 1) := ⟨t + 1 - i, by omega⟩
          have hc1 : i1 = ⟨c1'.val + 1, Nat.succ_lt_succ c1'.isLt⟩ := by
            ext; dsimp only [i1, c1']; omega
          have hc2 : i2 = ⟨c2'.val + 1, Nat.succ_lt_succ c2'.isLt⟩ := by
            ext; dsimp only [i2, c2']; omega
          rw [hc1, hc2, colUncircledCount_succ, colUncircledCount_succ]
          have hf1 : (⟨t - c1'.val, by omega⟩ : Fin (t + 1)) =
              ⟨t + 1 - (i - 1), by omega⟩ := by
            ext; dsimp only [c1']; omega
          have hf2 : (⟨t - c2'.val, by omega⟩ : Fin (t + 1)) =
              ⟨i - 1, by omega⟩ := by
            ext; dsimp only [c2']; omega
          rw [hf1, hf2]
          have hih := ih t (by omega) (i := i - 1) (by omega) hi_le
          omega

/-- Duality identity: in any Pulsar puzzle of size `N`, the Dual sequence triangular array
satisfies `d_N(a, b) = N + 1 - p(a, b)` for all `1 ≤ b ≤ a ≤ N`. -/
theorem dualSeq_eq {N a b : ℕ} (hN : 1 ≤ N) (hb : 1 ≤ b) (hba : b ≤ a) (haN : a ≤ N) :
    dualSeq N a b = N + 1 - pulsarSeq a b := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  induction m generalizing a b with
  | zero =>
    have ha1 : a = 1 := by omega
    have hb1 : b = 1 := by omega
    subst ha1 hb1
    have hd : dualSeq 1 1 1 = 1 := by
      rw [dualSeq_succ]
      have h0 : (pulsarPuzzle 1 (by omega) (dualCell 0 1 1).1 (dualCell 0 1 1).2).val < 1 :=
        Fin.isLt _
      omega
    have hp : pulsarSeq 1 1 = 1 := by
      rw [pulsarSeq_eq_colUncircledCount (by omega) (by omega)]
      change (Finset.univ.filter (fun _ : Fin 1 ↦ true = false)).card + 1 = 1
      simp
    rw [hd, hp]
  | succ k ih =>
    rw [dualSeq_succ]
    by_cases ha : a = k + 2
    · subst ha
      have hk2 : 1 ≤ k + 2 := by omega
      simp only [dualCell_succ_self]
      by_cases hbk : b = k + 2
      · subst hbk
        simp only [Nat.sub_self, Nat.zero_mod]
        have htl := (isPulsarPuzzle_pulsarPuzzle (k + 2) hk2).corner_values.2.2
        have htl_val : (pulsarPuzzle (k + 2) hk2 ⟨0, by omega⟩ ⟨0, by omega⟩).val = k + 1 :=
          congrArg Fin.val htl
        have hp_end : pulsarSeq (k + 2) (k + 2) = 1 := by
          rw [pulsarSeq_eq_colUncircledCount (by omega) (by omega)]
          have hlast : colUncircledCount (k + 2) ⟨k + 1, by omega⟩ = 0 := by
            change (Finset.univ.filter (fun r : Fin (k + 2) ↦
              isCircled (k + 2) r ⟨(k + 2) - 1, by omega⟩ = false)).card = 0
            rw [Finset.card_eq_zero]
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              isCircled_last_col (k + 2) (by omega) r, Bool.true_eq_false, Finset.notMem_empty]
          have hk1_eq : (⟨k + 2 - 1, by omega⟩ : Fin (k + 2)) = ⟨k + 1, by omega⟩ := Fin.ext rfl
          rw [hk1_eq, hlast]
        rw [htl_val, hp_end]
        omega
      · let c' : Fin (k + 1) := ⟨k + 1 - b, by omega⟩
        have hmod : (⟨(k + 2 - b) % (k + 2), Nat.mod_lt _ (Nat.zero_lt_succ _)⟩ : Fin (k + 2)) =
            ⟨c'.val + 1, Nat.succ_lt_succ c'.isLt⟩ := by
          ext
          dsimp only [c']
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hmod, ← liftPuzzle_pulsarPuzzle k]
        simp only [liftPuzzle_apply, liftGrid_zero_succ]
        have hidx1 : (⟨k - c'.val, by omega⟩ : Fin (k + 1)) = ⟨b - 1, by omega⟩ := by
          ext; dsimp only [c']; omega
        rw [hidx1, pulsarSeq_eq_colUncircledCount hb (by omega)]
        by_cases hb1 : b = 1
        · subst hb1
          simp only [Nat.sub_self]
          rw [colUncircledCount_zero]
          have hrow0 : rowUncircledCount (k + 1) ⟨0, by omega⟩ = 0 := by
            cases k with
            | zero =>
              change (Finset.univ.filter (fun _ : Fin 1 ↦ true = false)).card = 0
              simp
            | succ t => exact rowUncircledCount_zero t
          omega
        · obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
          let b' : Fin (t + 2) := ⟨b - 2, by omega⟩
          have hc_idx : (⟨b - 1, by omega⟩ : Fin (t + 3)) =
              ⟨b'.val + 1, Nat.succ_lt_succ b'.isLt⟩ := by
            ext; dsimp only [b']; omega
          rw [hc_idx, colUncircledCount_succ]
          have hr_idx : (⟨t + 1 - b'.val, by omega⟩ : Fin (t + 2)) =
              ⟨(t + 1) + 1 - (b - 1), by omega⟩ := by
            ext; dsimp only [b']; omega
          rw [hr_idx]
          have hsum := rowUncircledCount_symm_sum (m := t + 1) (i := b - 1) (by omega) (by omega)
          omega
    · simp only [dualCell_succ_of_ne ha]
      rw [← liftPuzzle_pulsarPuzzle k]
      simp only [liftPuzzle_apply, liftGrid_rotCW]
      have hcirc : isCircled (k + 1) (dualCell k a b).1 (dualCell k a b).2 = true :=
        isCircled_dualCell hb hba (by omega)
      simp only [hcirc, ↓reduceIte]
      have hih := ih hb hba (by omega)
      rw [dualSeq_succ] at hih
      have hp_le := (pulsarSeq_bounds hb hba).2
      omega

/-- Applying the `N`-dual twice recovers the original Pulsar sequence entry:
`N + 1 - d_N(a, b) = p(a, b)`. -/
theorem dualSeq_involutive {N a b : ℕ} (hN : 1 ≤ N) (hb : 1 ≤ b) (hba : b ≤ a) (haN : a ≤ N) :
    N + 1 - dualSeq N a b = pulsarSeq a b := by
  rw [dualSeq_eq hN hb hba haN]
  have hp_le := (pulsarSeq_bounds hb hba).2
  omega

/-- Symmetric sum property: within each row `a` (`1 ≤ b ≤ a`) of the Pulsar sequence triangular
array, `p(a, b) + p(a, a + 1 - b) = a + 1`. -/
theorem pulsarSeq_symm_sum {a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) :
    pulsarSeq a b + pulsarSeq a (a + 1 - b) = a + 1 := by
  rw [pulsarSeq_eq_colUncircledCount hb hba,
    pulsarSeq_eq_colUncircledCount (by omega) (by omega)]
  cases a with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      have hb1 : b = 1 := by omega
      subst hb1
      change (Finset.univ.filter (fun _ : Fin 1 ↦ true = false)).card + 1 +
        ((Finset.univ.filter (fun _ : Fin 1 ↦ true = false)).card + 1) = 2
      simp
    | succ k =>
      have hlast : colUncircledCount (k + 2) ⟨k + 1, by omega⟩ = 0 := by
        change (Finset.univ.filter (fun r : Fin (k + 2) ↦
          isCircled (k + 2) r ⟨(k + 2) - 1, by omega⟩ = false)).card = 0
        rw [Finset.card_eq_zero]
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          isCircled_last_col (k + 2) (by omega) r, Bool.true_eq_false, Finset.notMem_empty]
      by_cases hb1 : b = 1
      · subst hb1
        have heq1 : (⟨1 - 1, by omega⟩ : Fin (k + 2)) = ⟨0, by omega⟩ := Fin.ext rfl
        have heq2 : (⟨k + 1 + 1 + 1 - 1 - 1, by omega⟩ : Fin (k + 2)) =
            ⟨k + 1, by omega⟩ := by
          ext; dsimp only; omega
        rw [heq1, heq2, colUncircledCount_zero, hlast]
      · by_cases hba_eq : b = k + 2
        · subst hba_eq
          have heq1 : (⟨k + 2 - 1, by omega⟩ : Fin (k + 2)) = ⟨k + 1, by omega⟩ := by
            ext; dsimp only; omega
          have heq2 : (⟨k + 1 + 1 + 1 - (k + 2) - 1, by omega⟩ : Fin (k + 2)) =
              ⟨0, by omega⟩ := by
            ext; dsimp only; omega
          rw [heq1, heq2, hlast, colUncircledCount_zero]
          omega
        · let c1' : Fin (k + 1) := ⟨b - 2, by omega⟩
          let c2' : Fin (k + 1) := ⟨k + 1 - b, by omega⟩
          have hc1 : (⟨b - 1, by omega⟩ : Fin (k + 2)) =
              ⟨c1'.val + 1, Nat.succ_lt_succ c1'.isLt⟩ := by
            ext; dsimp only [c1']; omega
          have hc2 : (⟨k + 1 + 1 + 1 - b - 1, by omega⟩ : Fin (k + 2)) =
              ⟨c2'.val + 1, Nat.succ_lt_succ c2'.isLt⟩ := by
            ext; dsimp only [c2']; omega
          rw [hc1, hc2, colUncircledCount_succ, colUncircledCount_succ]
          have hr1 : (⟨k - c1'.val, by omega⟩ : Fin (k + 1)) =
              ⟨k + 1 - (b - 1), by omega⟩ := by
            ext; dsimp only [c1']; omega
          have hr2 : (⟨k - c2'.val, by omega⟩ : Fin (k + 1)) =
              ⟨b - 1, by omega⟩ := by
            ext; dsimp only [c2']; omega
          rw [hr1, hr2]
          have hsum := rowUncircledCount_symm_sum (m := k) (i := b - 1) (by omega) (by omega)
          omega

/-! ### Spiral-Piece Partition and Full-Puzzle Characterization -/

/-- Spiral partition of circled cells (`main.tex` line 251): every circled cell `(r, c)` in an
`(n + 1) × (n + 1)` grid belongs to a unique `a`-th Dual piece (`1 ≤ a ≤ n + 1`) at a unique
position `b` (`1 ≤ b ≤ a`). -/
theorem existsUnique_dualCell_of_isCircled {n : ℕ} {r c : Fin (n + 1)}
    (h : isCircled (n + 1) r c = true) :
    ∃! p : ℕ × ℕ, 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ n + 1 ∧ dualCell n p.1 p.2 = (r, c) := by
  induction n with
  | zero =>
    have hr := r.isLt
    have hc := c.isLt
    refine ⟨(1, 1), ⟨by omega, by omega, by omega, ?_⟩, ?_⟩
    · ext <;> dsimp only <;> omega
    · rintro ⟨a, b⟩ ⟨hb, hba, ha, _⟩
      ext <;> dsimp only <;> omega
  | succ m ih =>
    by_cases hr0 : r.val = 0
    · have hr_eq : r = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hr0
      subst hr_eq
      have hcLt := c.isLt
      refine ⟨(m + 2, m + 2 - c.val), ⟨by omega, by omega, by omega, ?_⟩, ?_⟩
      · simp only [dualCell_succ_self]
        ext
        · rfl
        · dsimp only
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
      · rintro ⟨a, b⟩ ⟨hb, hba, ha, hcell⟩
        by_cases ha_eq : a = m + 2
        · subst ha_eq
          simp only [dualCell_succ_self, Prod.mk.injEq] at hcell
          have hc_val : (m + 2 - b) % (m + 2) = c.val := congrArg Fin.val hcell.2
          rw [Nat.mod_eq_of_lt (by omega)] at hc_val
          ext <;> omega
        · simp only [dualCell_succ_of_ne ha_eq] at hcell
          have hfst : (rotCW m (dualCell m a b)).1.val = (0 : ℕ) :=
            congrArg (fun p ↦ p.1.val) hcell
          simp only [rotCW_fst_val] at hfst
          omega
    · have hc0 : c.val ≠ 0 := by
        intro hc0
        have hc_eq : c = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hc0
        subst hc_eq
        rw [isCircled_zero_col m r (by omega)] at h
        exact Bool.false_ne_true h
      let q := rotCCW m r c (by omega) (by omega)
      have hrot : rotCW m q = (r, c) := rotCW_rotCCW m r c (by omega) (by omega)
      have h1 : (rotCW m q).1 = r := congrArg Prod.fst hrot
      have h2 : (rotCW m q).2 = c := congrArg Prod.snd hrot
      have hcirc_q : isCircled (m + 1) q.1 q.2 = true := by
        rw [← isCircled_rotCW m q, h1, h2]
        exact h
      obtain ⟨p, ⟨hp2, hp21, hp1, hpcell⟩, hpuniq⟩ := ih hcirc_q
      have hp_ne : p.1 ≠ m + 2 := by omega
      refine ⟨p, ⟨hp2, hp21, by omega, ?_⟩, ?_⟩
      · rw [dualCell_succ_of_ne hp_ne, hpcell, hrot]
      · rintro ⟨a, b⟩ ⟨hb, hba, ha, hcell⟩
        by_cases ha_eq : a = m + 2
        · subst ha_eq
          simp only [dualCell_succ_self] at hcell
          have hfst : (0 : ℕ) = r.val := congrArg (fun p ↦ p.1.val) hcell
          omega
        · simp only [dualCell_succ_of_ne ha_eq] at hcell
          have hcell_q : dualCell m a b = (q.1, q.2) :=
            rotCW_injective m (hcell.trans hrot.symm)
          exact hpuniq (a, b) ⟨hb, hba, by omega, hcell_q⟩

/-- Spiral partition of uncircled cells (`main.tex` line 251): every uncircled cell `(r, c)` in an
`(n + 1) × (n + 1)` grid belongs to a unique `a`-th Pulsar piece (`1 ≤ a ≤ n`) at a unique
position `b` (`1 ≤ b ≤ a`). -/
theorem existsUnique_pulsarCell_of_not_isCircled {n : ℕ} {r c : Fin (n + 1)}
    (h : isCircled (n + 1) r c = false) :
    ∃! p : ℕ × ℕ, 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ n ∧ pulsarCell n p.1 p.2 = (r, c) := by
  induction n with
  | zero =>
    rw [isCircled_one] at h
    exact absurd h (by decide)
  | succ m ih =>
    have hr0 : r.val ≠ 0 := by
      intro hr0
      have hr_eq : r = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hr0
      subst hr_eq
      rw [isCircled_zero_row] at h
      exact absurd h (by decide)
    by_cases hc0 : c.val = 0
    · have hc_eq : c = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hc0
      subst hc_eq
      have hrLt := r.isLt
      refine ⟨(m + 1, r.val), ⟨by omega, by omega, by omega, ?_⟩, ?_⟩
      · simp only [pulsarCell_succ_self]
        ext
        · dsimp only
          exact Nat.mod_eq_of_lt hrLt
        · rfl
      · rintro ⟨a, b⟩ ⟨hb, hba, ha, hcell⟩
        by_cases ha_eq : a = m + 1
        · subst ha_eq
          simp only [pulsarCell_succ_self, Prod.mk.injEq] at hcell
          have hr_val : b % (m + 2) = r.val := congrArg Fin.val hcell.1
          rw [Nat.mod_eq_of_lt (by omega)] at hr_val
          ext <;> omega
        · simp only [pulsarCell_succ_of_ne ha_eq] at hcell
          have hsnd : (rotCW m (pulsarCell m a b)).2.val = (0 : ℕ) :=
            congrArg (fun p ↦ p.2.val) hcell
          simp only [rotCW_snd_val] at hsnd
          have hlt := (pulsarCell m a b).1.isLt
          omega
    · let q := rotCCW m r c (by omega) (by omega)
      have hrot : rotCW m q = (r, c) := rotCW_rotCCW m r c (by omega) (by omega)
      have h1 : (rotCW m q).1 = r := congrArg Prod.fst hrot
      have h2 : (rotCW m q).2 = c := congrArg Prod.snd hrot
      have hcirc_q : isCircled (m + 1) q.1 q.2 = false := by
        rw [← isCircled_rotCW m q, h1, h2]
        exact h
      obtain ⟨p, ⟨hp2, hp21, hp1, hpcell⟩, hpuniq⟩ := ih hcirc_q
      have hp_ne : p.1 ≠ m + 1 := by omega
      refine ⟨p, ⟨hp2, hp21, by omega, ?_⟩, ?_⟩
      · rw [pulsarCell_succ_of_ne hp_ne, hpcell, hrot]
      · rintro ⟨a, b⟩ ⟨hb, hba, ha, hcell⟩
        by_cases ha_eq : a = m + 1
        · subst ha_eq
          simp only [pulsarCell_succ_self] at hcell
          have hsnd : (0 : ℕ) = c.val := congrArg (fun p ↦ p.2.val) hcell
          omega
        · simp only [pulsarCell_succ_of_ne ha_eq] at hcell
          have hcell_q : pulsarCell m a b = (q.1, q.2) :=
            rotCW_injective m (hcell.trans hrot.symm)
          exact hpuniq (a, b) ⟨hb, hba, by omega, hcell_q⟩

/-- Each `a`-th Dual piece (`1 ≤ a ≤ n + 1`) lies in a single row or a single column of the
`(n + 1) × (n + 1)` grid (`main.tex` line 251). -/
theorem dualCell_same_row_or_col {n a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ n + 1) :
    (∀ b, 1 ≤ b → b ≤ a → (dualCell n a b).1 = (dualCell n a 1).1) ∨
      (∀ b, 1 ≤ b → b ≤ a → (dualCell n a b).2 = (dualCell n a 1).2) := by
  induction n generalizing a with
  | zero =>
    left
    intro b _ _
    rfl
  | succ m ih =>
    by_cases ha : a = m + 2
    · subst ha
      left
      intro b _ _
      simp only [dualCell_succ_self]
    · simp only [dualCell_succ_of_ne ha]
      rcases ih ha1 (by omega) with hrow | hcol
      · right
        intro b hb1 hba
        ext
        simp only [rotCW_snd_val, hrow b hb1 hba]
      · left
        intro b hb1 hba
        ext
        simp only [rotCW_fst_val, hcol b hb1 hba]

/-- Each `a`-th Pulsar piece (`1 ≤ a ≤ n`) lies in a single row or a single column of the
`(n + 1) × (n + 1)` grid (`main.tex` line 251). -/
theorem pulsarCell_same_row_or_col {n a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ n) :
    (∀ b, 1 ≤ b → b ≤ a → (pulsarCell n a b).1 = (pulsarCell n a 1).1) ∨
      (∀ b, 1 ≤ b → b ≤ a → (pulsarCell n a b).2 = (pulsarCell n a 1).2) := by
  induction n generalizing a with
  | zero => omega
  | succ m ih =>
    by_cases ha : a = m + 1
    · subst ha
      right
      intro b _ _
      simp only [pulsarCell_succ_self]
    · simp only [pulsarCell_succ_of_ne ha]
      rcases ih ha1 (by omega) with hrow | hcol
      · right
        intro b hb1 hba
        ext
        simp only [rotCW_snd_val, hrow b hb1 hba]
      · left
        intro b hb1 hba
        ext
        simp only [rotCW_fst_val, hcol b hb1 hba]

/-- Full-puzzle characterization for circled cells (`main.tex` lines 251, 599): every circled
cell `(r, c)` of the unique size-`N` Pulsar puzzle corresponds to a unique `(a, b)` with
`1 ≤ b ≤ a ≤ N` via `dualCell (N - 1) a b`, and its 1-indexed entry equals `N + 1 - p(a, b)`. -/
theorem pulsarPuzzle_eq_of_isCircled {N : ℕ} (hN : 1 ≤ N) {r c : Fin N}
    (h : isCircled N r c = true) :
    ∃! p : ℕ × ℕ, 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ N ∧
      (dualCell (N - 1) p.1 p.2).1.val = r.val ∧ (dualCell (N - 1) p.1 p.2).2.val = c.val ∧
      (pulsarPuzzle N hN r c).val + 1 = N + 1 - pulsarSeq p.1 p.2 := by
  cases N with
  | zero => omega
  | succ n =>
    obtain ⟨p, ⟨hb, hba, ha, hcell⟩, huniq⟩ := existsUnique_dualCell_of_isCircled h
    have h1 : (dualCell n p.1 p.2).1 = r := congrArg Prod.fst hcell
    have h2 : (dualCell n p.1 p.2).2 = c := congrArg Prod.snd hcell
    have hval : (pulsarPuzzle (n + 1) hN r c).val + 1 = n + 1 + 1 - pulsarSeq p.1 p.2 := by
      have hd_succ := dualSeq_succ n p.1 p.2
      have hd_eq := dualSeq_eq hN hb hba ha
      rw [h1, h2] at hd_succ
      exact hd_succ.symm.trans hd_eq
    refine ⟨p, ⟨hb, hba, ha, congrArg Fin.val h1, congrArg Fin.val h2, hval⟩, ?_⟩
    rintro ⟨a, b⟩ ⟨hb', hba', ha', h1', h2', _⟩
    exact huniq (a, b) ⟨hb', hba', ha', Prod.ext (Fin.ext h1') (Fin.ext h2')⟩

/-- Full-puzzle characterization for uncircled cells (`main.tex` lines 251, 599): every uncircled
cell `(r, c)` of the unique size-`N` Pulsar puzzle corresponds to a unique `(a, b)` with
`1 ≤ b ≤ a ≤ N - 1` via `pulsarCell (N - 1) a b`, and its 1-indexed entry equals `p(a, b)`. -/
theorem pulsarPuzzle_eq_of_not_isCircled {N : ℕ} (hN : 1 ≤ N) {r c : Fin N}
    (h : isCircled N r c = false) :
    ∃! p : ℕ × ℕ, 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ N - 1 ∧
      (pulsarCell (N - 1) p.1 p.2).1.val = r.val ∧ (pulsarCell (N - 1) p.1 p.2).2.val = c.val ∧
      (pulsarPuzzle N hN r c).val + 1 = pulsarSeq p.1 p.2 := by
  cases N with
  | zero => omega
  | succ n =>
    obtain ⟨p, ⟨hb, hba, ha, hcell⟩, huniq⟩ := existsUnique_pulsarCell_of_not_isCircled h
    have h1 : (pulsarCell n p.1 p.2).1 = r := congrArg Prod.fst hcell
    have h2 : (pulsarCell n p.1 p.2).2 = c := congrArg Prod.snd hcell
    have hval : (pulsarPuzzle (n + 1) hN r c).val + 1 = pulsarSeq p.1 p.2 := by
      have hp_eq := pulsarSeq_eq_pulsarPuzzle hN hb hba ha
      have hc1 : (⟨(pulsarCell (n + 1 - 1) p.1 p.2).1.val, by
          have := (pulsarCell (n + 1 - 1) p.1 p.2).1.isLt; omega⟩ : Fin (n + 1)) = r :=
        Fin.ext (congrArg Fin.val h1)
      have hc2 : (⟨(pulsarCell (n + 1 - 1) p.1 p.2).2.val, by
          have := (pulsarCell (n + 1 - 1) p.1 p.2).2.isLt; omega⟩ : Fin (n + 1)) = c :=
        Fin.ext (congrArg Fin.val h2)
      rw [hc1, hc2] at hp_eq
      exact hp_eq.symm
    refine ⟨p, ⟨hb, hba, ha, congrArg Fin.val h1, congrArg Fin.val h2, hval⟩, ?_⟩
    rintro ⟨a, b⟩ ⟨hb', hba', ha', h1', h2', _⟩
    exact huniq (a, b) ⟨hb', hba', ha', Prod.ext (Fin.ext h1') (Fin.ext h2')⟩

end Papers.arxiv_2510_17893
