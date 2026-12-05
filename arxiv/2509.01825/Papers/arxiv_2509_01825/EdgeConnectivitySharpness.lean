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

public import Papers.arxiv_2509_01825.EdgeConnectivityBounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharpness Realizations and Closed-Form Bounds (`Theorem 4.5` & `Corollary 4.8`)

This module proves the sharpness realizations for **Theorem 4.5** (`d \in \{3, 4, 5\}`) and the
closed-form sharp upper bounds and sharpness witnesses of **Corollary 4.8** (`d \ge 3`,
`\lambda \in \{2, 3, 4\}`) from Mafunda (`arXiv:2509.01825`, Section 5), incorporating the
repaired formulas in `(c)` and `(d)` and the additional `2`-vertex-connectivity hypothesis when
`d \ge 6` and `\lambda \in \{3, 4\}`:

- `Papers.arxiv_2509_01825.theorem4_5_small_diam_sharpness`: extremal sequential join graphs
  achieving the bounds of **Theorem 4.5** for `d \in \{3, 4, 5\}`.
- `Papers.arxiv_2509_01825.corollary4_8_bounds`: **Corollary 4.8**, closed-form upper bounds
  for all `d \ge 3` and `\lambda \in \{2, 3, 4\}`.
- `Papers.arxiv_2509_01825.corollary4_8_sharpness`: sharpness witnesses for **Corollary 4.8**
  across all admissible `(n, d, lam)`.

## Source correspondence

- Section 5.
-/

@[expose] public section

namespace Papers.arxiv_2509_01825

open SimpleGraph Finset

/-- Re-indexes a layer sequence along an equality of diameters `a = b`. -/
def castSeq {a b : ℕ} (h : a = b) (X : Fin (a + 1) → ℕ) : Fin (b + 1) → ℕ :=
  fun i ↦ X (h ▸ i)

/-- Sharpness realization for **Theorem 4.5** (`d \in \{3, 4, 5\}`, `2 ≤ lam`): for every
admissible `(n, d, lam)`, the extremal sequential join graph of `Theorem 4.5` is a
`λ`-edge-connected bipartite graph of order `n` and diameter `d`. -/
theorem theorem4_5_small_diam_sharpness {n d lam : ℕ} (hlam2 : 2 ≤ lam)
    (hd : d = 3 ∨ d = 4 ∨ d = 5)
    (hn : if d = 3 then 2 * lam + 2 ≤ n
      else if d = 4 then 3 * lam + 1 ≤ n
      else 4 * lam ≤ n ∧ lam ≤ ((n - 2 * lam - 2) / 2) * ((n - 2 * lam - 1) / 2)) :
    ∃ X : Fin (d + 1) → ℕ,
      Fintype.card (SeqVert X) = n ∧
      (SeqGraph X).IsBipartite ∧
      (SeqGraph X).diam = d ∧
      (SeqGraph X).IsEdgeConnected lam ∧
      (∀ h3 : d = 3, castSeq h3 X = ![1, (n - 2) / 2, (n - 1) / 2, 1]) ∧
      (∀ h4 : d = 4,
        (n ≤ 4 * lam + 1 → castSeq h4 X = ![1, lam, n - 2 * lam - 2, lam, 1]) ∧
        (¬ n ≤ 4 * lam + 1 → Even n →
          castSeq h4 X = ![1, lam, (n - 4) / 2, (n - 2 * lam) / 2, 1]) ∧
        (¬ n ≤ 4 * lam + 1 → ¬ Even n →
          castSeq h4 X = ![1, lam, (n - 3) / 2, (n - 2 * lam - 1) / 2, 1])) ∧
      (∀ h5 : d = 5,
        castSeq h5 X = ![1, lam, (n - 2 * lam - 2) / 2, (n - 2 * lam - 1) / 2, lam, 1]) := by
  rcases hd with rfl | rfl | rfl
  · simp only [↓reduceIte] at hn
    refine ⟨![1, (n - 2) / 2, (n - 1) / 2, 1], ?_, isBipartite_seqGraph _,
      diam_seqGraph (by omega) ?_, isEdgeConnected_seqGraph ?_ ?_ ?_,
      fun _ ↦ rfl, fun h ↦ by omega, fun h ↦ by omega⟩
    · rw [card_seqVert, Fin.sum_univ_four]; simp; omega
    · intro i; fin_cases i <;> simp <;> omega
    · intro i; fin_cases i <;> simp <;> omega
    · intro i
      fin_cases i <;> dsimp only
      · simp; omega
      · dsimp
        exact le_trans (by omega)
          (Nat.mul_le_mul (show 1 ≤ (n - 2) / 2 by omega) (show lam ≤ (n - 1) / 2 by omega))
      · simp; omega
    · intro i
      fin_cases i <;> simp [seqPrev_def, seqNext_def] <;> omega
  · simp only [show (4 : ℕ) ≠ 3 by omega, ↓reduceIte] at hn
    by_cases hns : n ≤ 4 * lam + 1
    · refine ⟨![1, lam, n - 2 * lam - 2, lam, 1], ?_, isBipartite_seqGraph _,
        diam_seqGraph (by omega) ?_, isEdgeConnected_seqGraph ?_ ?_ ?_,
        fun h ↦ by omega, fun _ ↦ ⟨fun _ ↦ rfl, fun h ↦ absurd hns h, fun h ↦ absurd hns h⟩,
        fun h ↦ by omega⟩
      · rw [card_seqVert, Fin.sum_univ_five]; simp; omega
      · intro i; fin_cases i <;> simp <;> omega
      · intro i; fin_cases i <;> simp <;> omega
      · intro i
        fin_cases i <;> dsimp only
        · simp
        · dsimp; exact Nat.le_mul_of_pos_right lam (by omega)
        · dsimp; exact Nat.le_mul_of_pos_left lam (by omega)
        · simp
      · intro i
        fin_cases i <;> simp [seqPrev_def, seqNext_def] <;> omega
    · by_cases hev : Even n
      · obtain ⟨k, rfl⟩ := hev
        have hev' : Even (k + k) := ⟨k, rfl⟩
        refine ⟨![1, lam, (k + k - 4) / 2, (k + k - 2 * lam) / 2, 1], ?_, isBipartite_seqGraph _,
          diam_seqGraph (by omega) ?_, isEdgeConnected_seqGraph ?_ ?_ ?_,
          fun h ↦ by omega,
          fun _ ↦ ⟨fun h ↦ absurd h hns, fun _ _ ↦ rfl, fun _ h ↦ absurd hev' h⟩,
          fun h ↦ by omega⟩
        · rw [card_seqVert, Fin.sum_univ_five]; simp; omega
        · intro i; fin_cases i <;> simp <;> omega
        · intro i; fin_cases i <;> simp <;> omega
        · intro i
          fin_cases i <;> dsimp only
          · simp
          · dsimp; exact Nat.le_mul_of_pos_right lam (by omega)
          · dsimp
            have h1 : 1 ≤ (k + k - 4) / 2 := by omega
            have h2 : lam ≤ (k + k - 2 * lam) / 2 := by omega
            exact le_trans (by omega) (Nat.mul_le_mul h1 h2)
          · simp; omega
        · intro i
          fin_cases i <;> simp [seqPrev_def, seqNext_def] <;> omega
      · have hodd := Nat.not_even_iff_odd.mp hev
        obtain ⟨k, rfl⟩ := hodd
        refine ⟨![1, lam, (2 * k + 1 - 3) / 2, (2 * k + 1 - 2 * lam - 1) / 2, 1], ?_,
          isBipartite_seqGraph _, diam_seqGraph (by omega) ?_, isEdgeConnected_seqGraph ?_ ?_ ?_,
          fun h ↦ by omega,
          fun _ ↦ ⟨fun h ↦ absurd h hns, fun _ h ↦ absurd h hev, fun _ _ ↦ rfl⟩,
          fun h ↦ by omega⟩
        · rw [card_seqVert, Fin.sum_univ_five]; simp; omega
        · intro i; fin_cases i <;> simp <;> omega
        · intro i; fin_cases i <;> simp <;> omega
        · intro i
          fin_cases i <;> dsimp only
          · simp
          · dsimp; exact Nat.le_mul_of_pos_right lam (by omega)
          · dsimp
            have h1 : 1 ≤ (2 * k + 1 - 3) / 2 := by omega
            have h2 : lam ≤ (2 * k + 1 - 2 * lam - 1) / 2 := by omega
            exact le_trans (by omega) (Nat.mul_le_mul h1 h2)
          · simp; omega
        · intro i
          fin_cases i <;> simp [seqPrev_def, seqNext_def] <;> omega
  · simp only [show (5 : ℕ) ≠ 3 by omega, show (5 : ℕ) ≠ 4 by omega, ↓reduceIte] at hn
    obtain ⟨hn_ge, hn_prod⟩ := hn
    refine ⟨![1, lam, (n - 2 * lam - 2) / 2, (n - 2 * lam - 1) / 2, lam, 1], ?_,
      isBipartite_seqGraph _, diam_seqGraph (by omega) ?_, isEdgeConnected_seqGraph ?_ ?_ ?_,
      fun h ↦ by omega, fun h ↦ by omega, fun _ ↦ rfl⟩
    · rw [card_seqVert, Fin.sum_univ_six]; simp; omega
    · intro i; fin_cases i <;> simp <;> omega
    · intro i; fin_cases i <;> simp <;> omega
    · intro i
      fin_cases i <;> dsimp only
      · simp
      · dsimp; exact Nat.le_mul_of_pos_right lam (by omega)
      · dsimp; exact hn_prod
      · dsimp; exact Nat.le_mul_of_pos_left lam (by omega)
      · simp
    · intro i
      fin_cases i <;> simp [seqPrev_def, seqNext_def] <;> omega

/-! ### `Corollary 4.8` (Closed-Form Sharp Bounds for `d \ge 3`, `\lambda \in \{2, 3, 4\}`) -/

private lemma cor4_8_diam5_arith {m lam n : ℕ}
    (hlam_range : lam = 2 ∨ lam = 3 ∨ lam = 4) (hn_ge : 2 * lam + 2 ≤ n)
    (hle : m ≤ 2 * lam + lam * ((n - 2 * lam - 2) / 2 + (n - 2 * lam - 1) / 2) +
      ((n - 2 * lam - 2) / 2) * ((n - 2 * lam - 1) / 2)) :
    m ≤
      if lam = 2 then
        if Even n then (n - 2) ^ 2 / 4 else (n - 1) * (n - 3) / 4
      else if lam = 3 then
        if Even n then (n - 2) ^ 2 / 4 - 3 else (n - 1) * (n - 3) / 4 - 3
      else
        if Even n then (n - 2) ^ 2 / 4 - 8 else (n - 1) * (n - 3) / 4 - 8 := by
  set a := (n - 2 * lam - 2) / 2
  set b := (n - 2 * lam - 1) / 2
  rcases hlam_range with rfl | rfl | rfl
  · simp only [↓reduceIte]
    by_cases hev : Even n
    · simp only [hev, ↓reduceIte]
      obtain ⟨k, rfl⟩ := hev
      have ea : a = k - 3 := by dsimp [a]; omega
      have eb : b = k - 3 := by dsimp [b]; omega
      have h2 : k + k - 2 = 2 * (k - 1) := by omega
      have esq : (k + k - 2) ^ 2 / 4 = (k - 1) * (k - 1) := by
        have : (k + k - 2) ^ 2 = 4 * ((k - 1) * (k - 1)) := by rw [h2]; ring
        omega
      rw [ea, eb] at hle; rw [esq]
      zify [show 3 ≤ k by omega, show 1 ≤ k by omega] at hle ⊢; nlinarith
    · simp only [hev, ↓reduceIte]
      rw [Nat.not_even_iff_odd] at hev
      obtain ⟨k, rfl⟩ := hev
      have ea : a = k - 3 := by dsimp [a]; omega
      have eb : b = k - 2 := by dsimp [b]; omega
      have h1 : 2 * k + 1 - 1 = 2 * k := by omega
      have h2 : 2 * k + 1 - 3 = 2 * (k - 1) := by omega
      have esq : (2 * k + 1 - 1) * (2 * k + 1 - 3) / 4 = k * (k - 1) := by
        have : (2 * k + 1 - 1) * (2 * k + 1 - 3) = 4 * (k * (k - 1)) := by rw [h1, h2]; ring
        omega
      rw [ea, eb] at hle; rw [esq]
      zify [show 3 ≤ k by omega, show 2 ≤ k by omega, show 1 ≤ k by omega] at hle ⊢; nlinarith
  · simp only [show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]
    by_cases hev : Even n
    · simp only [hev, ↓reduceIte]
      obtain ⟨k, rfl⟩ := hev
      have ea : a = k - 4 := by dsimp [a]; omega
      have eb : b = k - 4 := by dsimp [b]; omega
      have h2 : k + k - 2 = 2 * (k - 1) := by omega
      have esq : (k + k - 2) ^ 2 / 4 - 3 = (k - 1) * (k - 1) - 3 := by
        have : (k + k - 2) ^ 2 = 4 * ((k - 1) * (k - 1)) := by rw [h2]; ring
        omega
      rw [ea, eb] at hle; rw [esq]
      have hk3 : 3 ≤ (k - 1) * (k - 1) := by zify [show 1 ≤ k by omega]; nlinarith
      have hle' : m + 3 ≤ 6 + 3 * (k - 4 + (k - 4)) + (k - 4) * (k - 4) + 3 := by omega
      zify [show 4 ≤ k by omega, show 1 ≤ k by omega] at hle' ⊢
      rw [Nat.cast_sub hk3]; zify [show 1 ≤ k by omega]; nlinarith
    · simp only [hev, ↓reduceIte]
      rw [Nat.not_even_iff_odd] at hev
      obtain ⟨k, rfl⟩ := hev
      have ea : a = k - 4 := by dsimp [a]; omega
      have eb : b = k - 3 := by dsimp [b]; omega
      have h1 : 2 * k + 1 - 1 = 2 * k := by omega
      have h2 : 2 * k + 1 - 3 = 2 * (k - 1) := by omega
      have esq : (2 * k + 1 - 1) * (2 * k + 1 - 3) / 4 - 3 = k * (k - 1) - 3 := by
        have : (2 * k + 1 - 1) * (2 * k + 1 - 3) = 4 * (k * (k - 1)) := by rw [h1, h2]; ring
        omega
      rw [ea, eb] at hle; rw [esq]
      have hk3 : 3 ≤ k * (k - 1) := by zify [show 1 ≤ k by omega]; nlinarith
      have hle' : m + 3 ≤ 6 + 3 * (k - 4 + (k - 3)) + (k - 4) * (k - 3) + 3 := by omega
      zify [show 4 ≤ k by omega, show 3 ≤ k by omega, show 1 ≤ k by omega] at hle' ⊢
      rw [Nat.cast_sub hk3]; zify [show 1 ≤ k by omega]; nlinarith
  · simp only [show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega, ↓reduceIte]
    by_cases hev : Even n
    · simp only [hev, ↓reduceIte]
      obtain ⟨k, rfl⟩ := hev
      have ea : a = k - 5 := by dsimp [a]; omega
      have eb : b = k - 5 := by dsimp [b]; omega
      have h2 : k + k - 2 = 2 * (k - 1) := by omega
      have esq : (k + k - 2) ^ 2 / 4 - 8 = (k - 1) * (k - 1) - 8 := by
        have : (k + k - 2) ^ 2 = 4 * ((k - 1) * (k - 1)) := by rw [h2]; ring
        omega
      rw [ea, eb] at hle; rw [esq]
      have hk8 : 8 ≤ (k - 1) * (k - 1) := by zify [show 1 ≤ k by omega]; nlinarith
      have hle' : m + 8 ≤ 8 + 4 * (k - 5 + (k - 5)) + (k - 5) * (k - 5) + 8 := by omega
      zify [show 5 ≤ k by omega, show 1 ≤ k by omega] at hle' ⊢
      rw [Nat.cast_sub hk8]; zify [show 1 ≤ k by omega]; nlinarith
    · simp only [hev, ↓reduceIte]
      rw [Nat.not_even_iff_odd] at hev
      obtain ⟨k, rfl⟩ := hev
      have ea : a = k - 5 := by dsimp [a]; omega
      have eb : b = k - 4 := by dsimp [b]; omega
      have h1 : 2 * k + 1 - 1 = 2 * k := by omega
      have h2 : 2 * k + 1 - 3 = 2 * (k - 1) := by omega
      have esq : (2 * k + 1 - 1) * (2 * k + 1 - 3) / 4 - 8 = k * (k - 1) - 8 := by
        have : (2 * k + 1 - 1) * (2 * k + 1 - 3) = 4 * (k * (k - 1)) := by rw [h1, h2]; ring
        omega
      rw [ea, eb] at hle; rw [esq]
      have hk8 : 8 ≤ k * (k - 1) := by zify [show 1 ≤ k by omega]; nlinarith
      have hle' : m + 8 ≤ 8 + 4 * (k - 5 + (k - 4)) + (k - 5) * (k - 4) + 8 := by omega
      zify [show 5 ≤ k by omega, show 4 ≤ k by omega, show 1 ≤ k by omega] at hle' ⊢
      rw [Nat.cast_sub hk8]; zify [show 1 ≤ k by omega]; nlinarith

/-- **Corollary 4.8** (`d ≥ 3`, `\lambda \in \{2, 3, 4\}`): Closed-form sharp upper bounds on the
size of a `λ`-edge-connected bipartite graph `G` of order `n` and diameter `d ≥ 3` (incorporating
the repaired formulas in `(c)` and `(d)`, `G.IsVertexConnected 2` when `d \ge 6` and
`\lambda \in \{3, 4\}`, and `(d, \lambda) ≠ (6, 4)` when `n \ge 2d + 8`). -/
theorem corollary4_8_bounds {V : Type*} [Fintype V]
    {n d lam : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hBip : G.IsBipartite) (hconn : G.Connected) (hlam : G.IsEdgeConnected lam)
    (hno1 : 6 ≤ d → 3 ≤ lam → G.IsVertexConnected 2)
    (h64 : lam = 4 → 7 ≤ d ∨ n ≤ 2 * d + 7)
    (hlam_range : lam = 2 ∨ lam = 3 ∨ lam = 4)
    (hn : Fintype.card V = n) (hdiam : G.diam = d) (hd3 : 3 ≤ d) :
    #G.edgeFinset ≤
      if d = 3 then
        if Even n then (n ^ 2 - 4) / 4 else (n ^ 2 - 5) / 4
      else if d = 4 then
        if n ≤ 4 * lam + 1 then 2 * (n - 2 * lam - 1) * lam
        else if Even n then n * (n - 2) / 4 else (n - 1) ^ 2 / 4
      else if d = 5 then
        if lam = 2 then
          if Even n then (n - 2) ^ 2 / 4 else (n - 1) * (n - 3) / 4
        else if lam = 3 then
          if Even n then (n - 2) ^ 2 / 4 - 3 else (n - 1) * (n - 3) / 4 - 3
        else
          if Even n then (n - 2) ^ 2 / 4 - 8 else (n - 1) * (n - 3) / 4 - 8
      else
        if lam = 2 then
          if Odd d then
            2 * (d - 3) + 2 * ((2 * n - 3 * d + 3) / 4 + (2 * n - 3 * d + 5) / 4) +
              ((2 * n - 3 * d + 3) / 4) * ((2 * n - 3 * d + 5) / 4)
          else if 2 * n = 3 * d + 2 then
            2 * (d - 3) + 6
          else
            2 * (d - 3) + 2 * ((2 * n - 3 * d + 6) / 4) + (2 * n - 3 * d + 4) / 4 +
              ((2 * n - 3 * d + 6) / 4) * ((2 * n - 3 * d + 4) / 4)
        else if lam = 3 then
          if n = 2 * d + 2 then 2 * (2 * d + 1)
          else if Odd n then
            (5 * n - 13 - 2 * d) / 2 + ((n - 2 * d + 1) / 2) * ((n - 2 * d + 3) / 2)
          else
            (5 * n - 12 - 2 * d) / 2 + ((n - 2 * d) / 2) * ((n - 2 * d + 4) / 2)
        else
          if n = 2 * d + 6 then 2 * (2 * d + 10)
          else if Odd n then
            3 * (n - 1) - 2 * d + (if d = 6 then (n - 19) / 2 else 0) +
              ((n - 2 * d - 3) / 2) * ((n - 2 * d + 1) / 2)
          else
            3 * (n - 2) - 2 * d + 4 + (if d = 6 then (n - 20) / 2 else 0) +
              ((n - 2 * d - 4) / 2) * ((n - 2 * d + 2) / 2) := by
  by_cases hd3' : d = 3
  · subst hd3'
    have h3 := theorem4_5_small_diam_le G hBip hconn hlam (by omega) hn hdiam (Or.inl rfl)
    simp only [↓reduceIte, card_edgeFinset_seqGraph] at h3 ⊢
    obtain ⟨hn_ge, hle⟩ := h3
    have hf3 : seqF ![1, (n - 2) / 2, (n - 1) / 2, 1] =
        (n - 2) + ((n - 2) / 2) * ((n - 1) / 2) := by
      rw [seqF_def, Fin.sum_univ_three]
      change 1 * ((n - 2) / 2) + ((n - 2) / 2) * ((n - 1) / 2) + ((n - 1) / 2) * 1 = _
      omega
    rw [hf3] at hle
    by_cases hev : Even n
    · simp only [hev, ↓reduceIte]
      obtain ⟨k, rfl⟩ := hev
      have e1 : (k + k - 2) / 2 = k - 1 := by omega
      have e2 : (k + k - 1) / 2 = k - 1 := by omega
      have e3 : ((k + k) ^ 2 - 4) / 4 = k * k - 1 := by
        have : (k + k) ^ 2 = 4 * (k * k) := by ring
        omega
      rw [e1, e2] at hle; rw [e3]
      have hle' : #G.edgeFinset + 2 ≤ (k + k) + (k - 1) * (k - 1) := by omega
      zify [show 1 ≤ k by omega] at hle' ⊢
      rw [Nat.cast_sub (show 1 ≤ k * k by nlinarith)]
      push_cast; nlinarith
    · simp only [hev, ↓reduceIte]
      rw [Nat.not_even_iff_odd] at hev
      obtain ⟨k, rfl⟩ := hev
      have e1 : (2 * k + 1 - 2) / 2 = k - 1 := by omega
      have e2 : (2 * k + 1 - 1) / 2 = k := by omega
      have e3 : ((2 * k + 1) ^ 2 - 5) / 4 = k * k + k - 1 := by
        have : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
        omega
      rw [e1, e2] at hle; rw [e3]
      have hle' : #G.edgeFinset + 1 ≤ 2 * k + (k - 1) * k := by omega
      zify [show 1 ≤ k by omega] at hle' ⊢
      rw [Nat.cast_sub (show 1 ≤ k * k + k by nlinarith)]
      push_cast; ring_nf at hle' ⊢; linarith
  · by_cases hd4' : d = 4
    · subst hd4'
      have h4 :=
        theorem4_5_small_diam_le G hBip hconn hlam (by omega) hn hdiam (Or.inr (Or.inl rfl))
      simp only [show (4 : ℕ) ≠ 3 by omega, ↓reduceIte] at h4 ⊢
      obtain ⟨hn_ge, h4'⟩ := h4
      by_cases hns : n ≤ 4 * lam + 1
      · simp only [hns, ↓reduceIte, card_edgeFinset_seqGraph] at h4' ⊢
        have hf : seqF ![1, lam, n - 2 * lam - 2, lam, 1] = 2 * (n - 2 * lam - 1) * lam := by
          rw [seqF_def, Fin.sum_univ_four]
          change 1 * lam + lam * (n - 2 * lam - 2) + (n - 2 * lam - 2) * lam + lam * 1 = _
          have hsub : n - 2 * lam - 1 = (n - 2 * lam - 2) + 1 := by omega
          rw [hsub]; ring
        rw [hf] at h4'; exact h4'
      · simp only [hns, ↓reduceIte] at h4' ⊢
        by_cases hev : Even n
        · simp only [hev, ↓reduceIte, card_edgeFinset_seqGraph] at h4' ⊢
          obtain ⟨k, rfl⟩ := hev
          have hf : seqF ![1, lam, (k + k - 4) / 2, (k + k - 2 * lam) / 2, 1] =
              (k + k) * (k + k - 2) / 4 := by
            rw [seqF_def, Fin.sum_univ_four]
            change 1 * lam + lam * ((k + k - 4) / 2) +
              ((k + k - 4) / 2) * ((k + k - 2 * lam) / 2) + ((k + k - 2 * lam) / 2) * 1 = _
            have e1 : (k + k - 4) / 2 = k - 2 := by omega
            have e2 : (k + k - 2 * lam) / 2 = k - lam := by omega
            have h2 : k + k - 2 = 2 * (k - 1) := by omega
            have e3 : (k + k) * (k + k - 2) / 4 = k * (k - 1) := by
              have : (k + k) * (k + k - 2) = 4 * (k * (k - 1)) := by rw [h2]; ring
              omega
            rw [e1, e2, e3]
            zify [show 2 ≤ k by omega, show lam ≤ k by omega, show 1 ≤ k by omega]; ring
          rw [hf] at h4'; exact h4'
        · simp only [hev, ↓reduceIte, card_edgeFinset_seqGraph] at h4' ⊢
          rw [Nat.not_even_iff_odd] at hev
          obtain ⟨k, rfl⟩ := hev
          have hf : seqF ![1, lam, (2 * k + 1 - 3) / 2, (2 * k + 1 - 2 * lam - 1) / 2, 1] =
              (2 * k + 1 - 1) ^ 2 / 4 := by
            rw [seqF_def, Fin.sum_univ_four]
            change 1 * lam + lam * ((2 * k + 1 - 3) / 2) +
              ((2 * k + 1 - 3) / 2) * ((2 * k + 1 - 2 * lam - 1) / 2) +
              ((2 * k + 1 - 2 * lam - 1) / 2) * 1 = _
            have e1 : (2 * k + 1 - 3) / 2 = k - 1 := by omega
            have e2 : (2 * k + 1 - 2 * lam - 1) / 2 = k - lam := by omega
            have h1 : 2 * k + 1 - 1 = 2 * k := by omega
            have e3 : (2 * k + 1 - 1) ^ 2 / 4 = k * k := by
              have : (2 * k + 1 - 1) ^ 2 = 4 * (k * k) := by rw [h1]; ring
              omega
            rw [e1, e2, e3]
            zify [show 1 ≤ k by omega, show lam ≤ k by omega]; ring
          rw [hf] at h4'; exact h4'
    · by_cases hd5' : d = 5
      · subst hd5'
        have h5 :=
          theorem4_5_small_diam_le G hBip hconn hlam (by omega) hn hdiam (Or.inr (Or.inr rfl))
        simp only [show (5 : ℕ) ≠ 3 by omega, show (5 : ℕ) ≠ 4 by omega, ↓reduceIte,
          card_edgeFinset_seqGraph] at h5 ⊢
        obtain ⟨hn_ge, hle⟩ := h5
        set a := (n - 2 * lam - 2) / 2
        set b := (n - 2 * lam - 1) / 2
        have hf : seqF ![1, lam, a, b, lam, 1] = 2 * lam + lam * (a + b) + a * b := by
          rw [seqF_def, Fin.sum_univ_five]
          change 1 * lam + lam * a + a * b + b * lam + lam * 1 = _
          ring
        rw [hf] at hle
        exact cor4_8_diam5_arith hlam_range (by omega) hle
      · simp only [hd3', hd4', hd5', ↓reduceIte]
        have h7 := theorem4_7_card_edgeFinset_le G hBip hconn hlam (fun h ↦ hno1 (by omega) h)
          h64 (by omega) hlam_range hn hdiam
        obtain ⟨X, hB, _⟩ :=
          exists_seq_edgeConnLayerSeq_of_isEdgeConnected G hBip hconn hlam (by omega) hn
        have hB' : EdgeConnLayerSeq n d lam (hdiam ▸ X) := by subst hdiam; exact hB
        have hadm : EdgeExtremalAdmissible n d lam :=
          edgeExtremalAdmissible_of_edgeConnLayerSeq (by omega) hlam_range hB'
        rwa [card_edgeFinset_seqGraph, seqF_lambdaExtremalSeq hadm] at h7

/-- Sharpness witness for **Corollary 4.8** (`d ≥ 3`, `\lambda \in \{2, 3, 4\}`): for every
admissible `(n, d, lam)`, there exists a `λ`-edge-connected bipartite graph of order `n` and
diameter `d` (which is also `2`-vertex-connected when `d ≥ 6` and `\lambda \in \{3, 4\}`) whose
edge count equals the exact closed-form bound of `corollary4_8_bounds`. -/
theorem corollary4_8_sharpness {n d lam : ℕ}
    (hlam_range : lam = 2 ∨ lam = 3 ∨ lam = 4)
    (hn_adm :
      (d = 3 ∧ 2 * lam + 2 ≤ n) ∨
      (d = 4 ∧ 3 * lam + 1 ≤ n) ∨
      (d = 5 ∧ 4 * lam ≤ n ∧ lam ≤ ((n - 2 * lam - 2) / 2) * ((n - 2 * lam - 1) / 2)) ∨
      EdgeExtremalAdmissible n d lam) :
    ∃ X : Fin (d + 1) → ℕ,
      Fintype.card (SeqVert X) = n ∧
      (SeqGraph X).IsBipartite ∧
      (SeqGraph X).diam = d ∧
      (SeqGraph X).IsEdgeConnected lam ∧
      (6 ≤ d → 3 ≤ lam → (SeqGraph X).IsVertexConnected 2) ∧
      #(SeqGraph X).edgeFinset =
        if d = 3 then
          if Even n then (n ^ 2 - 4) / 4 else (n ^ 2 - 5) / 4
        else if d = 4 then
          if n ≤ 4 * lam + 1 then 2 * (n - 2 * lam - 1) * lam
          else if Even n then n * (n - 2) / 4 else (n - 1) ^ 2 / 4
        else if d = 5 then
          if lam = 2 then
            if Even n then (n - 2) ^ 2 / 4 else (n - 1) * (n - 3) / 4
          else if lam = 3 then
            if Even n then (n - 2) ^ 2 / 4 - 3 else (n - 1) * (n - 3) / 4 - 3
          else
            if Even n then (n - 2) ^ 2 / 4 - 8 else (n - 1) * (n - 3) / 4 - 8
        else
          if lam = 2 then
            if Odd d then
              2 * (d - 3) + 2 * ((2 * n - 3 * d + 3) / 4 + (2 * n - 3 * d + 5) / 4) +
                ((2 * n - 3 * d + 3) / 4) * ((2 * n - 3 * d + 5) / 4)
            else if 2 * n = 3 * d + 2 then
              2 * (d - 3) + 6
            else
              2 * (d - 3) + 2 * ((2 * n - 3 * d + 6) / 4) + (2 * n - 3 * d + 4) / 4 +
                ((2 * n - 3 * d + 6) / 4) * ((2 * n - 3 * d + 4) / 4)
          else if lam = 3 then
            if n = 2 * d + 2 then 2 * (2 * d + 1)
            else if Odd n then
              (5 * n - 13 - 2 * d) / 2 + ((n - 2 * d + 1) / 2) * ((n - 2 * d + 3) / 2)
            else
              (5 * n - 12 - 2 * d) / 2 + ((n - 2 * d) / 2) * ((n - 2 * d + 4) / 2)
          else
            if n = 2 * d + 6 then 2 * (2 * d + 10)
            else if Odd n then
              3 * (n - 1) - 2 * d + (if d = 6 then (n - 19) / 2 else 0) +
                ((n - 2 * d - 3) / 2) * ((n - 2 * d + 1) / 2)
            else
              3 * (n - 2) - 2 * d + 4 + (if d = 6 then (n - 20) / 2 else 0) +
                ((n - 2 * d - 4) / 2) * ((n - 2 * d + 2) / 2) := by
  have hlam2 : 2 ≤ lam := by rcases hlam_range with rfl | rfl | rfl <;> omega
  rcases hn_adm with ⟨rfl, hn3⟩ | ⟨rfl, hn4⟩ | ⟨rfl, hn5⟩ | hadm
  · obtain ⟨X, hcard, hbip, hdiam, hlamX, hX3, _, _⟩ :=
      theorem4_5_small_diam_sharpness hlam2 (Or.inl rfl) (by simpa using hn3)
    refine ⟨X, hcard, hbip, hdiam, hlamX, fun h ↦ by omega, ?_⟩
    simp only [↓reduceIte, card_edgeFinset_seqGraph]
    have hf3 : seqF ![1, (n - 2) / 2, (n - 1) / 2, 1] =
        (n - 2) + ((n - 2) / 2) * ((n - 1) / 2) := by
      rw [seqF_def, Fin.sum_univ_three]
      change 1 * ((n - 2) / 2) + ((n - 2) / 2) * ((n - 1) / 2) + ((n - 1) / 2) * 1 = _
      omega
    have hX : X = ![1, (n - 2) / 2, (n - 1) / 2, 1] := hX3 rfl
    rw [hX, hf3]
    by_cases hev : Even n
    · simp only [hev, ↓reduceIte]
      obtain ⟨k, rfl⟩ := hev
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have e1 : (k' + 1 + (k' + 1) - 2) / 2 = k' := by omega
      have e2 : (k' + 1 + (k' + 1) - 1) / 2 = k' := by omega
      have e3 : ((k' + 1 + (k' + 1)) ^ 2 - 4) / 4 = k' * (k' + 2) := by
        have : (k' + 1 + (k' + 1)) ^ 2 = 4 * (k' * (k' + 2)) + 4 := by ring
        omega
      have e4 : k' + 1 + (k' + 1) - 2 = 2 * k' := by omega
      rw [e1, e2, e3, e4]; ring
    · simp only [hev, ↓reduceIte]
      rw [Nat.not_even_iff_odd] at hev
      obtain ⟨k, rfl⟩ := hev
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have e1 : (2 * (k' + 1) + 1 - 2) / 2 = k' := by omega
      have e2 : (2 * (k' + 1) + 1 - 1) / 2 = k' + 1 := by omega
      have e3 : ((2 * (k' + 1) + 1) ^ 2 - 5) / 4 = k' * k' + 3 * k' + 1 := by
        have : (2 * (k' + 1) + 1) ^ 2 = 4 * (k' * k' + 3 * k' + 1) + 5 := by ring
        omega
      have e4 : 2 * (k' + 1) + 1 - 2 = 2 * k' + 1 := by omega
      rw [e1, e2, e3, e4]; ring
  · obtain ⟨X, hcard, hbip, hdiam, hlamX, _, hX4, _⟩ :=
      theorem4_5_small_diam_sharpness hlam2 (Or.inr (Or.inl rfl)) (by simpa using hn4)
    refine ⟨X, hcard, hbip, hdiam, hlamX, fun h ↦ by omega, ?_⟩
    simp only [show (4 : ℕ) ≠ 3 by omega, ↓reduceIte, card_edgeFinset_seqGraph]
    obtain ⟨h4a, h4b, h4c⟩ := hX4 rfl
    by_cases hns : n ≤ 4 * lam + 1
    · simp only [hns, ↓reduceIte]
      have hX : X = ![1, lam, n - 2 * lam - 2, lam, 1] := h4a hns
      rw [hX, seqF_def, Fin.sum_univ_four]
      change 1 * lam + lam * (n - 2 * lam - 2) + (n - 2 * lam - 2) * lam + lam * 1 = _
      have hsub : n - 2 * lam - 1 = (n - 2 * lam - 2) + 1 := by omega
      rw [hsub]; ring
    · simp only [hns, ↓reduceIte]
      by_cases hev : Even n
      · simp only [hev, ↓reduceIte]
        have hX : X = ![1, lam, (n - 4) / 2, (n - 2 * lam) / 2, 1] := h4b hns hev
        rw [hX]
        obtain ⟨k, rfl⟩ := hev
        rw [seqF_def, Fin.sum_univ_four]
        change 1 * lam + lam * ((k + k - 4) / 2) +
          ((k + k - 4) / 2) * ((k + k - 2 * lam) / 2) + ((k + k - 2 * lam) / 2) * 1 = _
        have e1 : (k + k - 4) / 2 = k - 2 := by omega
        have e2 : (k + k - 2 * lam) / 2 = k - lam := by omega
        have h2 : k + k - 2 = 2 * (k - 1) := by omega
        have e3 : (k + k) * (k + k - 2) / 4 = k * (k - 1) := by
          have : (k + k) * (k + k - 2) = 4 * (k * (k - 1)) := by rw [h2]; ring
          omega
        rw [e1, e2, e3]
        zify [show 2 ≤ k by omega, show lam ≤ k by omega, show 1 ≤ k by omega]; ring
      · simp only [hev, ↓reduceIte]
        have hX : X = ![1, lam, (n - 3) / 2, (n - 2 * lam - 1) / 2, 1] := h4c hns hev
        rw [hX]
        rw [Nat.not_even_iff_odd] at hev
        obtain ⟨k, rfl⟩ := hev
        rw [seqF_def, Fin.sum_univ_four]
        change 1 * lam + lam * ((2 * k + 1 - 3) / 2) +
          ((2 * k + 1 - 3) / 2) * ((2 * k + 1 - 2 * lam - 1) / 2) +
          ((2 * k + 1 - 2 * lam - 1) / 2) * 1 = _
        have e1 : (2 * k + 1 - 3) / 2 = k - 1 := by omega
        have e2 : (2 * k + 1 - 2 * lam - 1) / 2 = k - lam := by omega
        have h1 : 2 * k + 1 - 1 = 2 * k := by omega
        have e3 : (2 * k + 1 - 1) ^ 2 / 4 = k * k := by
          have : (2 * k + 1 - 1) ^ 2 = 4 * (k * k) := by rw [h1]; ring
          omega
        rw [e1, e2, e3]
        zify [show 1 ≤ k by omega, show lam ≤ k by omega]; ring
  · obtain ⟨X, hcard, hbip, hdiam, hlamX, _, _, hX5⟩ :=
      theorem4_5_small_diam_sharpness hlam2 (Or.inr (Or.inr rfl)) (by simpa using hn5)
    refine ⟨X, hcard, hbip, hdiam, hlamX, fun h ↦ by omega, ?_⟩
    simp only [show (5 : ℕ) ≠ 3 by omega, show (5 : ℕ) ≠ 4 by omega, ↓reduceIte,
      card_edgeFinset_seqGraph]
    have hX : X = ![1, lam, (n - 2 * lam - 2) / 2, (n - 2 * lam - 1) / 2, lam, 1] := hX5 rfl
    rw [hX]
    set a := (n - 2 * lam - 2) / 2
    set b := (n - 2 * lam - 1) / 2
    have hf : seqF ![1, lam, a, b, lam, 1] = 2 * lam + lam * (a + b) + a * b := by
      rw [seqF_def, Fin.sum_univ_five]
      change 1 * lam + lam * a + a * b + b * lam + lam * 1 = _
      ring
    rw [hf]
    exact le_antisymm (cor4_8_diam5_arith hlam_range (by omega) le_rfl) (by
      rcases hlam_range with rfl | rfl | rfl
      · simp only [↓reduceIte]
        by_cases hev : Even n
        · simp only [hev, ↓reduceIte]
          obtain ⟨k, rfl⟩ := hev
          have ea : a = k - 3 := by dsimp [a]; omega
          have eb : b = k - 3 := by dsimp [b]; omega
          have h2 : k + k - 2 = 2 * (k - 1) := by omega
          have esq : (k + k - 2) ^ 2 / 4 = (k - 1) * (k - 1) := by
            have : (k + k - 2) ^ 2 = 4 * ((k - 1) * (k - 1)) := by rw [h2]; ring
            omega
          rw [ea, eb, esq]; zify [show 3 ≤ k by omega, show 1 ≤ k by omega]; nlinarith
        · simp only [hev, ↓reduceIte]
          rw [Nat.not_even_iff_odd] at hev
          obtain ⟨k, rfl⟩ := hev
          have ea : a = k - 3 := by dsimp [a]; omega
          have eb : b = k - 2 := by dsimp [b]; omega
          have h1 : 2 * k + 1 - 1 = 2 * k := by omega
          have h2 : 2 * k + 1 - 3 = 2 * (k - 1) := by omega
          have esq : (2 * k + 1 - 1) * (2 * k + 1 - 3) / 4 = k * (k - 1) := by
            have : (2 * k + 1 - 1) * (2 * k + 1 - 3) = 4 * (k * (k - 1)) := by rw [h1, h2]; ring
            omega
          rw [ea, eb, esq]
          zify [show 3 ≤ k by omega, show 2 ≤ k by omega, show 1 ≤ k by omega]; nlinarith
      · simp only [show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]
        by_cases hev : Even n
        · simp only [hev, ↓reduceIte]
          obtain ⟨k, rfl⟩ := hev
          have ea : a = k - 4 := by dsimp [a]; omega
          have eb : b = k - 4 := by dsimp [b]; omega
          have h2 : k + k - 2 = 2 * (k - 1) := by omega
          have esq : (k + k - 2) ^ 2 / 4 - 3 = (k - 1) * (k - 1) - 3 := by
            have : (k + k - 2) ^ 2 = 4 * ((k - 1) * (k - 1)) := by rw [h2]; ring
            omega
          rw [ea, eb, esq]
          have hk3 : 3 ≤ (k - 1) * (k - 1) := by zify [show 1 ≤ k by omega]; nlinarith
          zify [show 4 ≤ k by omega, show 1 ≤ k by omega, hk3]; nlinarith
        · simp only [hev, ↓reduceIte]
          rw [Nat.not_even_iff_odd] at hev
          obtain ⟨k, rfl⟩ := hev
          have ea : a = k - 4 := by dsimp [a]; omega
          have eb : b = k - 3 := by dsimp [b]; omega
          have h1 : 2 * k + 1 - 1 = 2 * k := by omega
          have h2 : 2 * k + 1 - 3 = 2 * (k - 1) := by omega
          have esq : (2 * k + 1 - 1) * (2 * k + 1 - 3) / 4 - 3 = k * (k - 1) - 3 := by
            have : (2 * k + 1 - 1) * (2 * k + 1 - 3) = 4 * (k * (k - 1)) := by rw [h1, h2]; ring
            omega
          rw [ea, eb, esq]
          have hk3 : 3 ≤ k * (k - 1) := by zify [show 1 ≤ k by omega]; nlinarith
          zify [show 4 ≤ k by omega, show 3 ≤ k by omega, show 1 ≤ k by omega, hk3]; nlinarith
      · simp only [show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega, ↓reduceIte]
        by_cases hev : Even n
        · simp only [hev, ↓reduceIte]
          obtain ⟨k, rfl⟩ := hev
          have ea : a = k - 5 := by dsimp [a]; omega
          have eb : b = k - 5 := by dsimp [b]; omega
          have h2 : k + k - 2 = 2 * (k - 1) := by omega
          have esq : (k + k - 2) ^ 2 / 4 - 8 = (k - 1) * (k - 1) - 8 := by
            have : (k + k - 2) ^ 2 = 4 * ((k - 1) * (k - 1)) := by rw [h2]; ring
            omega
          rw [ea, eb, esq]
          have hk8 : 8 ≤ (k - 1) * (k - 1) := by zify [show 1 ≤ k by omega]; nlinarith
          zify [show 5 ≤ k by omega, show 1 ≤ k by omega, hk8]; nlinarith
        · simp only [hev, ↓reduceIte]
          rw [Nat.not_even_iff_odd] at hev
          obtain ⟨k, rfl⟩ := hev
          have ea : a = k - 5 := by dsimp [a]; omega
          have eb : b = k - 4 := by dsimp [b]; omega
          have h1 : 2 * k + 1 - 1 = 2 * k := by omega
          have h2 : 2 * k + 1 - 3 = 2 * (k - 1) := by omega
          have esq : (2 * k + 1 - 1) * (2 * k + 1 - 3) / 4 - 8 = k * (k - 1) - 8 := by
            have : (2 * k + 1 - 1) * (2 * k + 1 - 3) = 4 * (k * (k - 1)) := by rw [h1, h2]; ring
            omega
          rw [ea, eb, esq]
          have hk8 : 8 ≤ k * (k - 1) := by zify [show 1 ≤ k by omega]; nlinarith
          zify [show 5 ≤ k by omega, show 4 ≤ k by omega, show 1 ≤ k by omega, hk8]; nlinarith)
  · have hd6 := hadm.1
    have hreal := seqGraph_lambdaExtremalSeq_realizes hadm
    have hB := edgeConnLayerSeq_lambdaExtremalSeq hadm
    refine ⟨lambdaExtremalSeq n d lam, hreal.1, hreal.2.1, hreal.2.2.1, hreal.2.2.2, ?_, ?_⟩
    · intro _ hlam3
      have hpos : ∀ i : Fin (d + 1), 0 < lambdaExtremalSeq n d lam i := by
        intro i
        have hi := i.isLt
        by_cases hid : i.val = d
        · rw [(Fin.ext hid : i = Fin.last d), hB.b6]; omega
        · exact hB.b3 (Fin.last d) (by simp; omega) (by rw [hB.b6]; omega) i (by simp; omega)
      refine isVertexConnected_seqGraph (by omega) hpos fun i hi0 hid ↦ ?_
      rcases hadm with ⟨_, ⟨rfl, _⟩ | ⟨rfl, hn3⟩ | ⟨rfl, hn4⟩⟩
      · omega
      · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have hnodd : ¬ Odd (k + k) := by simp
          rw [lambdaExtremalSeq_apply]
          simp only [show (3 : ℕ) ≠ 2 by omega, ↓reduceIte,
            show ¬ (i.val = 0 ∨ i.val = d) by omega, hnodd]
          by_cases h1 : i.val = 1 ∨ i.val + 1 = d
          · simp only [h1, ↓reduceIte]; omega
          · simp only [h1, ↓reduceIte]; split_ifs <;> omega
        · have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
          rw [lambdaExtremalSeq_apply]
          simp only [show (3 : ℕ) ≠ 2 by omega, ↓reduceIte,
            show ¬ (i.val = 0 ∨ i.val = d) by omega, hodd]
          by_cases h1 : i.val = 1 ∨ i.val + 1 = d
          · simp only [h1, ↓reduceIte]; omega
          · simp only [h1, ↓reduceIte]; split_ifs <;> omega
      · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have hnodd : ¬ Odd (k + k) := by simp
          rw [lambdaExtremalSeq_apply]
          simp only [show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega, ↓reduceIte,
            show ¬ (i.val = 0 ∨ i.val = d) by omega, hnodd]
          by_cases h1 : (i.val = 1 ∨ i.val + 1 = d) ∨ i.val = 2
          · rcases h1 with h1 | h2
            · simp only [h1, ↓reduceIte]; omega
            · simp only [h2, ↓reduceIte]; split_ifs <;> omega
          · simp only [not_or.mp h1, ↓reduceIte]; split_ifs <;> omega
        · have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
          rw [lambdaExtremalSeq_apply]
          simp only [show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega, ↓reduceIte,
            show ¬ (i.val = 0 ∨ i.val = d) by omega, hodd]
          by_cases h1 : (i.val = 1 ∨ i.val + 1 = d) ∨ i.val = 2
          · rcases h1 with h1 | h2
            · simp only [h1, ↓reduceIte]; omega
            · simp only [h2, ↓reduceIte]; split_ifs <;> omega
          · simp only [not_or.mp h1, ↓reduceIte]; split_ifs <;> omega
    · rw [card_edgeFinset_seqGraph, seqF_lambdaExtremalSeq hadm]
      simp only [show d ≠ 3 by omega, show d ≠ 4 by omega, show d ≠ 5 by omega, ↓reduceIte]

end Papers.arxiv_2509_01825
