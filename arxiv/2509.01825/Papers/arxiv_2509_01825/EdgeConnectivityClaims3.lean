module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sonwabile Mafunda, "Size of bipartite
   graphs with given diameter and connectivity constraints", arXiv:2509.01825,
   https://arxiv.org/abs/2509.01825. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01825.EdgeConnectivityClaims
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Structural Claim 3 for `Lemma 4.6` (`\lambda \in \{3, 4\}`)

This module formalizes Claim 3 of `Lemma 4.6` in Mafunda (`arXiv:2509.01825`, Section 5)
for sequences `X : Fin (d + 1) → ℕ` (`d ≥ 6`, `\lambda \in \{3, 4\}`) satisfying `(B1)`–`(B6)`
with no interior layer of size `1` that are not beaten by any other such sequence.

## Main declarations

- `Papers.arxiv_2509_01825.claim3_prop`: Claim 3 (`X i = 2`, `3 ≤ X (i + 1)`, and
  `2 ≤ X j` for all `0 < j.val < d` forces `X (i + 1) + (lam - 2) ≤ X (i + 2)`,
  `X (i + 3) = lam`, `X (i + 4) = 1`, and `i + 4 = d`).

## Source correspondence

- Section 5 (`\label{lem4.6}`, Claim 3).
-/

@[expose] public section

namespace Papers.arxiv_2509_01825

open SimpleGraph Finset

/-! ### Claim 3 (`\lambda \in \{3, 4\}`) -/

/-- Step 2 of Claim 3: `X (i + 4) = 1`. -/
lemma claim3_step2 {n d lam : ℕ} (hd : 6 ≤ d) (hlam : lam = 3 ∨ lam = 4)
    {X : Fin (d + 1) → ℕ} (hB : EdgeConnLayerSeq n d lam X)
    (hno1 : ∀ j : Fin (d + 1), 0 < j.val → j.val < d → 2 ≤ X j)
    (hnot : ∀ Y, EdgeConnLayerSeq n d lam Y →
      (∀ j : Fin (d + 1), 0 < j.val → j.val < d → 2 ≤ Y j) → ¬ SeqBeats Y X)
    {i : Fin (d + 1)} (hi1 : 1 ≤ i.val) (hid : i.val + 4 ≤ d)
    (hprev2 : 2 ≤ X ⟨i.val - 1, by omega⟩)
    (hxi : X i = 2) (hxi1 : 3 ≤ X ⟨i.val + 1, by omega⟩)
    (hxi2_ge2 : 2 ≤ X ⟨i.val + 2, by omega⟩) :
    X ⟨i.val + 4, by omega⟩ = 1 := by
  let i1 : Fin (d + 1) := ⟨i.val + 1, by omega⟩
  let i2 : Fin (d + 1) := ⟨i.val + 2, by omega⟩
  let i3 : Fin (d + 1) := ⟨i.val + 3, by omega⟩
  let i4 : Fin (d + 1) := ⟨i.val + 4, by omega⟩
  have hxi1' : 3 ≤ X i1 := hxi1
  have hxi2' : 2 ≤ X i2 := hxi2_ge2
  have h1_sub : 2 ≤ X i1 - 1 := by omega
  by_contra hne1
  have hne1' : ¬ X i4 = 1 := hne1
  have hxi4_ge2 : 2 ≤ X i4 := by have := edgeConnLayerSeq_pos (by omega) hB i4; omega
  have hi13 : i1 ≠ i3 := Fin.ne_of_val_ne (by simp only [i1, i3]; omega)
  have hB' : EdgeConnLayerSeq n d lam (shiftOne X i1 i3) := by
    refine edgeConnLayerSeq_shiftOne (by omega) hB (by simp only [i1]; omega)
      (by simp only [i1]; omega) (by simp only [i3]; omega) (by simp only [i3]; omega)
      hi13 (by omega) ?_ ?_ ?_ ?_
    · have heq : (⟨i1.val - 1, by simp only [i1]; omega⟩ : Fin (d + 1)) = i :=
        Fin.ext (by simp only [i1]; omega)
      rw [heq, hxi]; omega
    · have heq : (⟨i1.val + 1, by simp only [i1]; omega⟩ : Fin (d + 1)) = i2 :=
        Fin.ext (by simp only [i1, i2])
      rw [heq]
      have hmul : 4 ≤ (X i1 - 1) * X i2 := Nat.mul_le_mul h1_sub hxi2'
      omega
    · intro h0
      have heq : (⟨i1.val - 2, by simp only [i1]; omega⟩ : Fin (d + 1)) =
          ⟨i.val - 1, by omega⟩ :=
        Fin.ext (by simp only [i1]; omega)
      rw [heq]; have := hprev2; omega
    · intro h2
      have heq : (⟨i1.val + 2, h2⟩ : Fin (d + 1)) = i3 := rfl
      rw [heq, shiftOne_apply_target X hi13]
      have := edgeConnLayerSeq_pos (by omega) hB i3; omega
  have hbeat : SeqBeats (shiftOne X i1 i3) X := by
    refine seqBeats_shiftOne_of_le_and_lt hi13 (by omega) (by simp only [i1, i3]; omega) ?_
    have hp1 : seqPrev X i1 = 2 := by
      rw [seqPrev_of_pos _ (by simp only [i1]; omega)]; exact hxi
    have hn1 : seqNext X i1 = X i2 := seqNext_of_lt _ (by simp only [i1]; omega)
    have hp2 : seqPrev (shiftOne X i1 i3) i3 = X i2 :=
      seqPrev_shiftOne_of_pos_of_ne X (by simp only [i3]; omega)
        (by simp only [i1, i3]; omega) (by simp only [i3]; omega)
    have hn2 : seqNext (shiftOne X i1 i3) i3 = X i4 :=
      seqNext_shiftOne_of_lt_of_ne X (by simp only [i3]; omega)
        (by simp only [i1, i3]; omega) (by simp only [i3]; omega)
    rw [hp1, hn1, hp2, hn2]; omega
  exact hnot _ hB' (noInteriorOne_shiftOne hno1 (fun _ _ ↦ hxi1')) hbeat

/-- Step 3 of Claim 3: `X (i + 3) = lam`. -/
lemma claim3_step3 {n d lam : ℕ} (hd : 6 ≤ d) (hlam : lam = 3 ∨ lam = 4)
    {X : Fin (d + 1) → ℕ} (hB : EdgeConnLayerSeq n d lam X)
    (hno1 : ∀ j : Fin (d + 1), 0 < j.val → j.val < d → 2 ≤ X j)
    (hnot : ∀ Y, EdgeConnLayerSeq n d lam Y →
      (∀ j : Fin (d + 1), 0 < j.val → j.val < d → 2 ≤ Y j) → ¬ SeqBeats Y X)
    {i : Fin (d + 1)} (hi1 : 1 ≤ i.val) (hid : i.val + 4 ≤ d)
    (hxi : X i = 2) (hxi1 : 3 ≤ X ⟨i.val + 1, by omega⟩)
    (hxi2_ge2 : 2 ≤ X ⟨i.val + 2, by omega⟩)
    (hxi4_eq1 : X ⟨i.val + 4, by omega⟩ = 1) :
    X ⟨i.val + 3, by omega⟩ = lam := by
  let i1 : Fin (d + 1) := ⟨i.val + 1, by omega⟩
  let i2 : Fin (d + 1) := ⟨i.val + 2, by omega⟩
  let i3 : Fin (d + 1) := ⟨i.val + 3, by omega⟩
  let i4 : Fin (d + 1) := ⟨i.val + 4, by omega⟩
  have hxi1' : 3 ≤ X i1 := hxi1
  have hxi2' : 2 ≤ X i2 := hxi2_ge2
  have hxi4' : X i4 = 1 := hxi4_eq1
  have hge : lam ≤ X i3 := by
    have hb4 := hB.b4 ⟨i.val + 3, by omega⟩
    have hc : (⟨i.val + 3, by omega⟩ : Fin d).castSucc = i3 := rfl
    have hs : (⟨i.val + 3, by omega⟩ : Fin d).succ = i4 := rfl
    rw [hc, hs, hxi4', mul_one] at hb4
    exact hb4
  by_contra hne
  have hne' : ¬ X i3 = lam := hne
  have hi31 : i3 ≠ i1 := Fin.ne_of_val_ne (by simp only [i1, i3]; omega)
  have hB' : EdgeConnLayerSeq n d lam (shiftOne X i3 i1) := by
    refine edgeConnLayerSeq_shiftOne (by omega) hB (by simp only [i3]; omega)
      (by simp only [i3]; omega) (by simp only [i1]; omega) (by simp only [i1]; omega)
      hi31 (by omega) ?_ ?_ ?_ ?_
    · have heq : (⟨i3.val - 1, by simp only [i3]; omega⟩ : Fin (d + 1)) = i2 :=
        Fin.ext (by simp only [i2, i3]; omega)
      rw [heq]
      have hmul : 6 ≤ X i2 * (X i3 - 1) := Nat.mul_le_mul hxi2' (show 3 ≤ X i3 - 1 by omega)
      omega
    · have heq : (⟨i3.val + 1, by simp only [i3]; omega⟩ : Fin (d + 1)) = i4 :=
        Fin.ext (by simp only [i3, i4])
      rw [heq, hxi4', mul_one]; omega
    · intro h0
      have heq : (⟨i3.val - 2, by simp only [i3]; omega⟩ : Fin (d + 1)) = i1 :=
        Fin.ext (by simp only [i1, i3]; omega)
      rw [heq]; omega
    · intro h2
      rw [shiftOne_apply_ne X (Fin.ne_of_val_ne (by simp only [i3]; omega))
        (Fin.ne_of_val_ne (by simp only [i1, i3]; omega))]
      omega
  have hbeat : SeqBeats (shiftOne X i3 i1) X := by
    refine seqBeats_shiftOne_of_lt hi31 (by omega) ?_
    have hp1 : seqPrev X i3 = X i2 := seqPrev_of_pos _ (by simp only [i3]; omega)
    have hn1 : seqNext X i3 = 1 := by
      rw [seqNext_of_lt _ (by simp only [i3]; omega)]; exact hxi4'
    have hp2 : seqPrev (shiftOne X i3 i1) i1 = 2 := by
      rw [seqPrev_shiftOne_of_pos_of_ne X (by simp only [i1]; omega)
        (by simp only [i1, i3]; omega) (by simp only [i1]; omega)]
      have heq : (⟨i1.val - 1, by simp only [i1]; omega⟩ : Fin (d + 1)) = i :=
        Fin.ext (by simp only [i1]; omega)
      rw [heq, hxi]
    have hn2 : seqNext (shiftOne X i3 i1) i1 = X i2 :=
      seqNext_shiftOne_of_lt_of_ne X (by simp only [i1]; omega)
        (by simp only [i1, i3]; omega) (by simp only [i1]; omega)
    rw [hp1, hn1, hp2, hn2]; omega
  exact hnot _ hB' (noInteriorOne_shiftOne hno1 (fun _ _ ↦ by omega)) hbeat

/-- **Claim 3** (repaired under no interior layer of size `1`): If `\lambda \in \{3, 4\}`,
`i.val + 4 ≤ d`, `X i = 2`, `3 ≤ X (i + 1)`, and `2 ≤ X j` for all interior `0 < j.val < d`,
then `X (i + 1) + (lam - 2) ≤ X (i + 2)`, `X (i + 3) = lam`, `X (i + 4) = 1`, and
`i.val + 4 = d`. -/
lemma claim3_prop {n d lam : ℕ} (hd : 6 ≤ d) (hlam : lam = 3 ∨ lam = 4)
    {X : Fin (d + 1) → ℕ} (hB : EdgeConnLayerSeq n d lam X)
    (hno1 : ∀ j : Fin (d + 1), 0 < j.val → j.val < d → 2 ≤ X j)
    (hnot : ∀ Y, EdgeConnLayerSeq n d lam Y →
      (∀ j : Fin (d + 1), 0 < j.val → j.val < d → 2 ≤ Y j) → ¬ SeqBeats Y X)
    {i : Fin (d + 1)} (hid : i.val + 4 ≤ d)
    (hxi : X i = 2) (hxi1 : 3 ≤ X ⟨i.val + 1, by omega⟩) :
    X ⟨i.val + 1, by omega⟩ + (lam - 2) ≤ X ⟨i.val + 2, by omega⟩ ∧
      X ⟨i.val + 3, by omega⟩ = lam ∧
      X ⟨i.val + 4, by omega⟩ = 1 ∧
      i.val + 4 = d := by
  have hi1 : 1 ≤ i.val := by
    by_contra h0
    have h0' : i = 0 := Fin.ext (Nat.eq_zero_of_not_pos h0)
    rw [h0', hB.b1] at hxi; omega
  have hprev2 : 2 ≤ X ⟨i.val - 1, by omega⟩ := by
    have hb4 := hB.b4 ⟨i.val - 1, by omega⟩
    have hc : (⟨i.val - 1, by omega⟩ : Fin d).castSucc = ⟨i.val - 1, by omega⟩ := rfl
    have hs : (⟨i.val - 1, by omega⟩ : Fin d).succ = i :=
      Fin.ext (by simp only [Fin.val_succ]; omega)
    rw [hc, hs, hxi] at hb4; omega
  have hxi2_ge2 : 2 ≤ X ⟨i.val + 2, by omega⟩ :=
    hno1 ⟨i.val + 2, by omega⟩ (by simp) (by simp; omega)
  have hxi4_eq1 := claim3_step2 hd hlam hB hno1 hnot hi1 hid hprev2 hxi hxi1 hxi2_ge2
  have hxi3_eq := claim3_step3 hd hlam hB hno1 hnot hi1 hid hxi hxi1 hxi2_ge2 hxi4_eq1
  let i1 : Fin (d + 1) := ⟨i.val + 1, by omega⟩
  let i2 : Fin (d + 1) := ⟨i.val + 2, by omega⟩
  let i3 : Fin (d + 1) := ⟨i.val + 3, by omega⟩
  have hxi1' : 3 ≤ X i1 := hxi1
  have hxi2' : 2 ≤ X i2 := hxi2_ge2
  have h1_sub : 2 ≤ X i1 - 1 := by omega
  have hxi2_ge : X i1 + (lam - 2) ≤ X i2 := by
    by_contra hlt
    have hi12 : i1 ≠ i2 := Fin.ne_of_val_ne (by simp only [i1, i2]; omega)
    have hB' : EdgeConnLayerSeq n d lam (shiftOne X i1 i2) := by
      refine edgeConnLayerSeq_shiftOne (by omega) hB (by simp only [i1]; omega)
        (by simp only [i1]; omega) (by simp only [i2]; omega) (by simp only [i2]; omega)
        hi12 (by omega) ?_ ?_ ?_ ?_
      · have heq : (⟨i1.val - 1, by simp only [i1]; omega⟩ : Fin (d + 1)) = i :=
          Fin.ext (by simp only [i1]; omega)
        rw [heq, hxi]; omega
      · have heq : (⟨i1.val + 1, by simp only [i1]; omega⟩ : Fin (d + 1)) = i2 :=
          Fin.ext (by simp only [i1, i2])
        rw [heq]
        have hmul : 4 ≤ (X i1 - 1) * X i2 := Nat.mul_le_mul h1_sub hxi2'
        omega
      · intro h0
        have heq : (⟨i1.val - 2, by simp only [i1]; omega⟩ : Fin (d + 1)) = ⟨i.val - 1, by omega⟩ :=
          Fin.ext (by simp only [i1]; omega)
        rw [heq]; have := hprev2; omega
      · intro h2
        have heq : (⟨i1.val + 2, h2⟩ : Fin (d + 1)) = i3 := rfl
        rw [heq, shiftOne_apply_ne X (Fin.ne_of_val_ne (by simp only [i1, i3]; omega))
          (Fin.ne_of_val_ne (by simp only [i2, i3]; omega)), hxi3_eq]
        omega
    have hbeat : SeqBeats (shiftOne X i1 i2) X := by
      refine seqBeats_shiftOne_of_le_and_lt hi12 (by omega) (by simp only [i1, i2]; omega) ?_
      have hp1 : seqPrev X i1 = 2 := by
        rw [seqPrev_of_pos _ (by simp only [i1]; omega)]; exact hxi
      have hn1 : seqNext X i1 = X i2 := seqNext_of_lt _ (by simp only [i1]; omega)
      have hp2 : seqPrev (shiftOne X i1 i2) i2 = X i1 - 1 :=
        seqPrev_shiftOne_succ X (by simp only [i2]; omega) (by simp only [i1, i2])
      have hn2 : seqNext (shiftOne X i1 i2) i2 = lam := by
        rw [seqNext_shiftOne_of_lt_of_ne X (by simp only [i2]; omega)
          (by simp only [i1, i2]; omega) (by simp only [i2]; omega)]
        exact hxi3_eq
      rw [hp1, hn1, hp2, hn2]; omega
    exact hnot _ hB' (noInteriorOne_shiftOne hno1 (fun _ _ ↦ hxi1')) hbeat
  have hid_eq : i.val + 4 = d := by
    by_contra hne_d
    have h4_ge2 := hno1 ⟨i.val + 4, by omega⟩ (by simp) (by simp; omega)
    omega
  exact ⟨hxi2_ge, hxi3_eq, hxi4_eq1, hid_eq⟩

end Papers.arxiv_2509_01825
