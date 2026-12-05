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

public import Papers.arxiv_2509_01825.EdgeConnectivitySeq
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Structural Claims 1–6 for `Lemma 4.6`

This module formalizes unit-shift invariance helpers (`edgeConnLayerSeq_shiftOne`,
`seqBeats_shiftOne_of_lt`, `seqBeats_shiftOne_of_le_and_lt`) and Claims 1–6 of `Lemma 4.6` in
Mafunda (`arXiv:2509.01825`, Section 5) for sequences `X : Fin (d + 1) → ℕ` satisfying `(B1)`–`(B6)`
that are not beaten by any other `(B1)`–`(B6)` sequence.

## Main declarations

- `Papers.arxiv_2509_01825.claim1_eq_lam`: Claim 1 (`X (i - 1) = 1 → i + 3 ≤ d → X i = lam`).
- `Papers.arxiv_2509_01825.claim2_eq_one`: Claim 2
  (`lam = 2 → X (i - 1) = 2 → i + 4 ≤ d → X i = 1`).
- `Papers.arxiv_2509_01825.claim3_prop`: Claim 3 (`lam ∈ {3, 4}`, `X i = 2`, `3 ≤ X (i + 1)`
  forces the tail structure `(X (i + 1), X (i + 2), lam, 1)` at `i + 4 = d`).
- `Papers.arxiv_2509_01825.claim4_two_le`: Claim 4 (`lam ∈ {3, 4} → 2 ≤ X i` for `0 < i < d`).
- `Papers.arxiv_2509_01825.claim5_prefix`: Claim 5
  (`lam ∈ {3, 4} → (X 0, X 1, X 2) = (1, lam, lam - 1)`).
- `Papers.arxiv_2509_01825.claim6_middle_eq_two`: Claim 6
  (`lam ∈ {3, 4} → X i = 2` for `3 ≤ i ≤ d - 4`).

## Source correspondence

- Section 5 (`\label{lem4.6}`, Claims 1–6).
-/

@[expose] public section

namespace Papers.arxiv_2509_01825

open SimpleGraph Finset

lemma edgeConnLayerSeq_pos {n d lam : ℕ} {X : Fin (d + 1) → ℕ}
    (hd : 1 ≤ d) (hB : EdgeConnLayerSeq n d lam X) (i : Fin (d + 1)) : 0 < X i := by
  by_cases hid : i.val = d
  · rw [(Fin.ext hid : i = Fin.last d), hB.b6]; omega
  · exact hB.b3 (Fin.last d) (by simp; omega) (by rw [hB.b6]; omega) i (by simp; omega)

lemma edgeConnLayerSeq_shiftOne {n d lam : ℕ} {X : Fin (d + 1) → ℕ}
    (hd : 1 ≤ d) (hB : EdgeConnLayerSeq n d lam X) {p q : Fin (d + 1)}
    (hp0 : 0 < p.val) (hpd : p.val < d) (hq0 : 0 < q.val) (hqd : q.val < d)
    (hpq : p ≠ q) (hp2 : 2 ≤ X p)
    (hb4_prev : lam ≤ X ⟨p.val - 1, by omega⟩ * (X p - 1))
    (hb4_next : lam ≤ (X p - 1) * X ⟨p.val + 1, by omega⟩)
    (hb5_prev : ∀ (_ : 0 < p.val - 1), lam ≤ X ⟨p.val - 2, by omega⟩ + (X p - 1))
    (hb5_next : ∀ (h : p.val + 2 < d + 1),
      lam ≤ (X p - 1) + shiftOne X p q ⟨p.val + 2, h⟩) :
    EdgeConnLayerSeq n d lam (shiftOne X p q) where
  b1 := by
    rw [shiftOne_apply_ne X (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)), hB.b1]
  b2 := (sum_shiftOne hpq (by omega)).trans hB.b2
  b3 := by
    have hpos' : ∀ k : Fin (d + 1), 0 < shiftOne X p q k := by
      intro k
      have hk := edgeConnLayerSeq_pos hd hB k
      rw [shiftOne_apply]
      split_ifs <;> omega
    intro i _ _ j _; exact hpos' j
  b4 := by
    intro k
    have hk_lt := k.isLt
    by_cases h1 : k.castSucc = p
    · have hsucc : k.succ = ⟨p.val + 1, by omega⟩ := Fin.ext (by simp [← h1])
      rw [h1, hsucc, shiftOne_apply_self]
      refine hb4_next.trans (Nat.mul_le_mul_left _ ?_)
      rw [shiftOne_apply]
      rw [ite_eq_right (fun h ↦ by have := congrArg Fin.val h; simp at this)]
      split_ifs with hq'
      · rw [← hq']; omega
      · omega
    · by_cases h2 : k.succ = p
      · have hcast : k.castSucc = ⟨p.val - 1, by omega⟩ :=
          Fin.ext (by have := congrArg Fin.val h2; simp at this; simp; omega)
        rw [h2, hcast, shiftOne_apply_self]
        refine hb4_prev.trans (Nat.mul_le_mul_right _ ?_)
        rw [shiftOne_apply]
        rw [ite_eq_right (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)]
        split_ifs with hq'
        · rw [← hq']; omega
        · omega
      · refine (hB.b4 k).trans (Nat.mul_le_mul ?_ ?_)
        · rw [shiftOne_apply, ite_eq_right h1]
          split_ifs with hq'
          · rw [← hq']; omega
          · omega
        · rw [shiftOne_apply, ite_eq_right h2]
          split_ifs with hq'
          · rw [← hq']; omega
          · omega
  b5 := by
    intro i
    have hi_lt := i.isLt
    by_cases h1 : i.val + 1 = p.val
    · rw [seqNext_shiftOne_pred X (by omega) h1]
      by_cases hi0 : 0 < i.val
      · rw [seqPrev_of_pos _ hi0]
        have hle : X ⟨p.val - 2, by omega⟩ ≤ shiftOne X p q ⟨i.val - 1, by omega⟩ := by
          have heq2 : (⟨p.val - 2, by omega⟩ : Fin (d + 1)) = ⟨i.val - 1, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [← heq2, shiftOne_apply]
          rw [ite_eq_right (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)]
          split_ifs with hq'
          · rw [← hq']; omega
          · omega
        have := hb5_prev (by omega)
        omega
      · have hp1 : p.val = 1 := by omega
        have h0 : (⟨p.val - 1, by omega⟩ : Fin (d + 1)) = 0 := Fin.ext (by simp [hp1])
        rw [h0, hB.b1, one_mul] at hb4_prev
        omega
    · by_cases h2 : p.val + 1 = i.val
      · have hi0 : 0 < i.val := by omega
        rw [seqPrev_shiftOne_succ X hi0 h2.symm]
        by_cases hilt : i.val + 1 < d + 1
        · rw [seqNext_of_lt _ hilt]
          have heq2 : (⟨i.val + 1, hilt⟩ : Fin (d + 1)) = ⟨p.val + 2, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [heq2]
          exact hb5_next (by omega)
        · have hlast : (⟨p.val + 1, by omega⟩ : Fin (d + 1)) = Fin.last d :=
            Fin.ext (by simp; omega)
          rw [hlast, hB.b6, mul_one] at hb4_next
          omega
      · refine (hB.b5 i).trans (Nat.add_le_add ?_ ?_)
        · rw [seqPrev_def, seqPrev_def]
          split_ifs with hi0
          · rw [shiftOne_apply]
            rw [ite_eq_right (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)]
            split_ifs with hq'
            · rw [← hq']; omega
            · omega
          · exact le_rfl
        · rw [seqNext_def, seqNext_def]
          split_ifs with hilt
          · rw [shiftOne_apply]
            rw [ite_eq_right (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)]
            split_ifs with hq'
            · rw [← hq']; omega
            · omega
          · exact le_rfl
  b6 := by
    rw [shiftOne_apply_ne X (Fin.ne_of_val_ne (by simp; omega))
      (Fin.ne_of_val_ne (by simp; omega)), hB.b6]

lemma seqBeats_shiftOne_of_lt {d : ℕ} {X : Fin (d + 1) → ℕ} {p q : Fin (d + 1)}
    (hpq : p ≠ q) (hp : 1 ≤ X p)
    (hlt : seqPrev X p + seqNext X p <
      seqPrev (shiftOne X p q) q + seqNext (shiftOne X p q) q) :
    SeqBeats (shiftOne X p q) X := by
  have hf := seqF_shiftOne hpq hp
  left
  omega

lemma seqBeats_shiftOne_of_le_and_lt {d : ℕ} {X : Fin (d + 1) → ℕ} {p q : Fin (d + 1)}
    (hpq : p ≠ q) (hp : 1 ≤ X p) (hpq_lt : p.val < q.val)
    (hle : seqPrev X p + seqNext X p ≤
      seqPrev (shiftOne X p q) q + seqNext (shiftOne X p q) q) :
    SeqBeats (shiftOne X p q) X := by
  have hf := seqF_shiftOne hpq hp
  have hg := seqG_shiftOne hpq hp
  by_cases heq : seqF (shiftOne X p q) = seqF X
  · right; exact ⟨heq.symm, by omega⟩
  · left; omega

lemma noInteriorOne_shiftOne {d : ℕ} {X : Fin (d + 1) → ℕ} {p q : Fin (d + 1)}
    (hno1 : ∀ j : Fin (d + 1), 0 < j.val → j.val < d → 2 ≤ X j)
    (hp3 : 0 < p.val → p.val < d → 3 ≤ X p) :
    ∀ j : Fin (d + 1), 0 < j.val → j.val < d → 2 ≤ shiftOne X p q j := by
  intro j hj0 hjd
  rw [shiftOne_apply]
  split_ifs with h1 h2
  · subst h1; have := hp3 hj0 hjd; omega
  · subst h2; have := hno1 j hj0 hjd; omega
  · exact hno1 j hj0 hjd

/-! ### Claims 1–2 (`\lambda = 2, 3, 4` and `\lambda = 2`) -/

private lemma claim1_exists_beat {n d lam : ℕ} (hd : 6 ≤ d) (hlam : 2 ≤ lam)
    {X : Fin (d + 1) → ℕ} (hB : EdgeConnLayerSeq n d lam X)
    {i : Fin (d + 1)} (hi1 : 1 ≤ i.val) (hid : i.val + 3 ≤ d)
    (hprev1 : X ⟨i.val - 1, by omega⟩ = 1) (hne : X i ≠ lam) :
    ∃ Y, EdgeConnLayerSeq n d lam Y ∧
      (∀ j : Fin (d + 1), 0 < j.val → j.val < d → 2 ≤ X j → 2 ≤ Y j) ∧
      SeqBeats Y X := by
  have hge : lam ≤ X i := by
    have hb4 := hB.b4 ⟨i.val - 1, by omega⟩
    have hc : (⟨i.val - 1, by omega⟩ : Fin d).castSucc = ⟨i.val - 1, by omega⟩ := rfl
    have hs : (⟨i.val - 1, by omega⟩ : Fin d).succ = i := Fin.ext (by simp; omega)
    rw [hc, hs, hprev1, one_mul] at hb4
    exact hb4
  have hgt : lam + 1 ≤ X i := by omega
  let q : Fin (d + 1) := ⟨i.val + 2, by omega⟩
  have hiq : i ≠ q := Fin.ne_of_val_ne (by simp [q])
  have hB' : EdgeConnLayerSeq n d lam (shiftOne X i q) := by
    refine edgeConnLayerSeq_shiftOne (by omega) hB hi1 (by omega) (by simp [q])
      (by simp [q]; omega) hiq (by omega) ?_ ?_ ?_ ?_
    · rw [hprev1, one_mul]; omega
    · have := edgeConnLayerSeq_pos (by omega) hB ⟨i.val + 1, by omega⟩
      have hxi_sub : lam ≤ X i - 1 := by omega
      nlinarith
    · intro h0
      have := edgeConnLayerSeq_pos (by omega) hB ⟨i.val - 2, by omega⟩
      omega
    · intro h2
      have hb5 := hB.b5 ⟨i.val + 1, by omega⟩
      have hp' : seqPrev X ⟨i.val + 1, by omega⟩ = X i := by
        rw [seqPrev_of_pos _ (by simp)]
        exact congrArg X (Fin.ext (by simp))
      have hn' : seqNext X ⟨i.val + 1, by omega⟩ = X ⟨i.val + 2, h2⟩ :=
        seqNext_of_lt _ h2
      rw [hp', hn'] at hb5
      have hq' : shiftOne X i q ⟨i.val + 2, h2⟩ = X ⟨i.val + 2, h2⟩ + 1 :=
        shiftOne_apply_target X hiq
      rw [hq']
      omega
  have hbeat : SeqBeats (shiftOne X i q) X := by
    refine seqBeats_shiftOne_of_le_and_lt hiq (by omega) (by simp [q]) ?_
    have hp1 : seqPrev X i = 1 := by
      rw [seqPrev_of_pos _ (by omega)]; exact hprev1
    have hn1 : seqNext X i = X ⟨i.val + 1, by omega⟩ := seqNext_of_lt _ (by omega)
    have hp2 : seqPrev (shiftOne X i q) q = X ⟨i.val + 1, by omega⟩ :=
      seqPrev_shiftOne_of_pos_of_ne X (by simp [q]) (by simp [q]) (by simp [q])
    have hn2 : seqNext (shiftOne X i q) q = X ⟨i.val + 3, by omega⟩ :=
      seqNext_shiftOne_of_lt_of_ne X (by simp [q]; omega) (by simp [q]; omega) (by simp [q])
    have hpos3 := edgeConnLayerSeq_pos (by omega) hB ⟨i.val + 3, by omega⟩
    rw [hp1, hn1, hp2, hn2]
    omega
  refine ⟨shiftOne X i q, hB', fun j _ _ hj2 ↦ ?_, hbeat⟩
  rw [shiftOne_apply]; split_ifs with h1 h2
  · subst h1; omega
  · subst h2; omega
  · exact hj2

/-- **Claim 1**: If `1 ≤ i.val`, `i.val + 3 ≤ d`, and `X (i - 1) = 1`, then `X i = lam`. -/
lemma claim1_eq_lam {n d lam : ℕ} (hd : 6 ≤ d) (hlam : 2 ≤ lam)
    {X : Fin (d + 1) → ℕ} (hB : EdgeConnLayerSeq n d lam X)
    (hnot : ∀ Y, EdgeConnLayerSeq n d lam Y → ¬ SeqBeats Y X)
    {i : Fin (d + 1)} (hi1 : 1 ≤ i.val) (hid : i.val + 3 ≤ d)
    (hprev1 : X ⟨i.val - 1, by omega⟩ = 1) : X i = lam := by
  by_contra hne
  obtain ⟨Y, hBY, _, hbeat⟩ := claim1_exists_beat hd hlam hB hi1 hid hprev1 hne
  exact hnot Y hBY hbeat

lemma claim1_eq_lam_noInteriorOne {n d lam : ℕ} (hd : 6 ≤ d) (hlam : 2 ≤ lam)
    {X : Fin (d + 1) → ℕ} (hB : EdgeConnLayerSeq n d lam X)
    (h_all2 : ∀ j : Fin (d + 1), 0 < j.val → j.val < d → 2 ≤ X j)
    (hnot : ∀ Y, EdgeConnLayerSeq n d lam Y →
      (∀ j : Fin (d + 1), 0 < j.val → j.val < d → 2 ≤ Y j) → ¬ SeqBeats Y X)
    {i : Fin (d + 1)} (hi1 : 1 ≤ i.val) (hid : i.val + 3 ≤ d)
    (hprev1 : X ⟨i.val - 1, by omega⟩ = 1) : X i = lam := by
  by_contra hne
  obtain ⟨Y, hBY, hY2, hbeat⟩ := claim1_exists_beat hd hlam hB hi1 hid hprev1 hne
  exact hnot Y hBY (fun j hj0 hjd ↦ hY2 j hj0 hjd (h_all2 j hj0 hjd)) hbeat

/-- Case 2.2.1 helper: if `(X (i - 1), X i, X (i + 1), X (i + 2), X (i + 3), X (i + 4)) =
`(2, a, b, 2, 1, c)` with `a, b, c ≥ 2`, replacing `(a, b, 2, 1)` by `(1, 2, b, a)` produces a
`(B1)`–`(B6)` sequence beating `X`. -/
private lemma claim2_case221 {n d : ℕ} (hd : 6 ≤ d)
    {X : Fin (d + 1) → ℕ} (hB : EdgeConnLayerSeq n d 2 X)
    {i : Fin (d + 1)} (hi2 : 2 ≤ i.val) (hid : i.val + 4 ≤ d)
    (hprev2 : X ⟨i.val - 1, by omega⟩ = 2)
    (hxi2 : 2 ≤ X i) (hxi1_ge : 2 ≤ X ⟨i.val + 1, by omega⟩)
    (hxi2_eq : X ⟨i.val + 2, by omega⟩ = 2)
    (hxi3_eq : X ⟨i.val + 3, by omega⟩ = 1)
    (hxi4_ge : 2 ≤ X ⟨i.val + 4, by omega⟩) :
    ∃ Y : Fin (d + 1) → ℕ, EdgeConnLayerSeq n d 2 Y ∧ SeqBeats Y X := by
  let i1 : Fin (d + 1) := ⟨i.val + 1, by omega⟩
  let i2 : Fin (d + 1) := ⟨i.val + 2, by omega⟩
  let i3 : Fin (d + 1) := ⟨i.val + 3, by omega⟩
  let i4 : Fin (d + 1) := ⟨i.val + 4, by omega⟩
  let X' : Fin (d + 1) → ℕ := fun k ↦
    if k = i then 1
    else if k = i1 then 2
    else if k = i2 then X i1
    else if k = i3 then X i
    else X k
  have hne01 : i ≠ i1 := Fin.ne_of_val_ne (by simp [i1])
  have hne02 : i ≠ i2 := Fin.ne_of_val_ne (by simp [i2])
  have hne03 : i ≠ i3 := Fin.ne_of_val_ne (by simp [i3])
  have hne12 : i1 ≠ i2 := Fin.ne_of_val_ne (by simp [i1, i2])
  have hne13 : i1 ≠ i3 := Fin.ne_of_val_ne (by simp [i1, i3])
  have hne23 : i2 ≠ i3 := Fin.ne_of_val_ne (by simp [i2, i3])
  have hX'i : X' i = 1 := by dsimp [X']; rw [ite_eq_left rfl]
  have hX'i1 : X' i1 = 2 := by dsimp [X']; rw [ite_eq_right hne01.symm, ite_eq_left rfl]
  have hX'i2 : X' i2 = X i1 := by
    dsimp [X']; rw [ite_eq_right hne02.symm, ite_eq_right hne12.symm, ite_eq_left rfl]
  have hX'i3 : X' i3 = X i := by
    dsimp [X']; rw [ite_eq_right hne03.symm, ite_eq_right hne13.symm,
      ite_eq_right hne23.symm, ite_eq_left rfl]
  let T : Finset (Fin (d + 1)) := {i, i1, i2, i3}
  have hmemT : ∀ k : Fin (d + 1), k ∈ T ↔
      k.val = i.val ∨ k.val = i.val + 1 ∨ k.val = i.val + 2 ∨ k.val = i.val + 3 := by
    intro k
    simp only [T, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    rfl
  have hX'out : ∀ k ∉ T, X' k = X k := by
    intro k hk
    simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    dsimp [X']
    rw [ite_eq_right hk.1, ite_eq_right hk.2.1, ite_eq_right hk.2.2.1, ite_eq_right hk.2.2.2]
  have hT_sum_X' : ∑ k ∈ T, X' k = 1 + 2 + X i1 + X i := by
    dsimp only [T]
    rw [Finset.sum_insert (by simp [hne01, hne02, hne03]),
      Finset.sum_insert (by simp [hne12, hne13]),
      Finset.sum_pair hne23, hX'i, hX'i1, hX'i2, hX'i3]
    ring
  have hT_sum_X : ∑ k ∈ T, X k = X i + X i1 + 2 + 1 := by
    dsimp only [T]
    rw [Finset.sum_insert (by simp [hne01, hne02, hne03]),
      Finset.sum_insert (by simp [hne12, hne13]),
      Finset.sum_pair hne23, hxi2_eq, hxi3_eq]
    ring
  have hsum' : ∑ k : Fin (d + 1), X' k = n := by
    have h1 := Finset.sum_sdiff (Finset.subset_univ T) (f := X')
    have h2 := Finset.sum_sdiff (Finset.subset_univ T) (f := X)
    have hcongr : ∑ k ∈ Finset.univ \ T, X' k = ∑ k ∈ Finset.univ \ T, X k :=
      Finset.sum_congr rfl (fun k hk ↦ hX'out k (Finset.mem_sdiff.mp hk).2)
    have hb2 := hB.b2
    omega
  refine ⟨X', ?_, ?_⟩
  · refine
      { b1 := by rw [hX'out 0 (by rw [hmemT]; simp; omega), hB.b1]
        b2 := hsum'
        b3 := by
          have hpos' : ∀ k : Fin (d + 1), 0 < X' k := by
            intro k
            have hk := edgeConnLayerSeq_pos (by omega) hB k
            dsimp [X']; split_ifs <;> linarith
          intro r _ _ j _; exact hpos' j
        b4 := by
          intro k
          have hk_lt := k.isLt
          by_cases hc0 : k.val + 1 = i.val
          · have hcs : k.castSucc = ⟨i.val - 1, by omega⟩ := Fin.ext (by simp; omega)
            have hsu : k.succ = i := Fin.ext hc0
            rw [hcs, hsu, hX'out ⟨i.val - 1, by omega⟩ (by rw [hmemT]; simp; omega), hprev2, hX'i]
          · by_cases hc1 : k.val = i.val
            · have hcs : k.castSucc = i := Fin.ext hc1
              have hsu : k.succ = i1 := Fin.ext (by simp [i1, hc1])
              rw [hcs, hsu, hX'i, hX'i1]
            · by_cases hc2 : k.val = i.val + 1
              · have hcs : k.castSucc = i1 := Fin.ext hc2
                have hsu : k.succ = i2 := Fin.ext (by simp [i2, hc2])
                rw [hcs, hsu, hX'i1, hX'i2]; have : 2 ≤ X i1 := hxi1_ge; omega
              · by_cases hc3 : k.val = i.val + 2
                · have hcs : k.castSucc = i2 := Fin.ext hc3
                  have hsu : k.succ = i3 := Fin.ext (by simp [i3, hc3])
                  rw [hcs, hsu, hX'i2, hX'i3]; nlinarith
                · by_cases hc4 : k.val = i.val + 3
                  · have hcs : k.castSucc = i3 := Fin.ext hc4
                    have hsu : k.succ = i4 := Fin.ext (by simp [i4, hc4])
                    rw [hcs, hsu, hX'i3, hX'out i4 (by rw [hmemT]; simp [i4])]
                    nlinarith
                  · rw [hX'out k.castSucc (by rw [hmemT]; simp; omega),
                      hX'out k.succ (by rw [hmemT]; simp; omega)]
                    exact hB.b4 k
        b5 := by
          intro k
          have hk_lt := k.isLt
          by_cases hm1 : k.val + 1 = i.val
          · have hpos_p := edgeConnLayerSeq_pos (by omega) hB ⟨k.val - 1, by omega⟩
            have hp : seqPrev X' k = X' ⟨k.val - 1, by omega⟩ := seqPrev_of_pos _ (by omega)
            have hn' : seqNext X' k = X' i := by
              rw [seqNext_of_lt _ (by omega)]
              exact congrArg X' (Fin.ext hm1)
            rw [hp, hn', hX'out ⟨k.val - 1, by omega⟩ (by rw [hmemT]; simp; omega), hX'i]
            omega
          · by_cases hm0 : k.val = i.val
            · have hp : seqPrev X' k = X' ⟨i.val - 1, by omega⟩ := by
                rw [seqPrev_of_pos _ (by omega)]
                exact congrArg X' (Fin.ext (by simp; omega))
              have hn' : seqNext X' k = X' i1 := by
                rw [seqNext_of_lt _ (by omega)]
                exact congrArg X' (Fin.ext (by simp [i1, hm0]))
              rw [hp, hn', hX'out ⟨i.val - 1, by omega⟩ (by rw [hmemT]; simp; omega), hprev2, hX'i1]
              omega
            · by_cases hm1' : k.val = i.val + 1
              · have hp : seqPrev X' k = X' i := by
                  rw [seqPrev_of_pos _ (by omega)]
                  exact congrArg X' (Fin.ext (by simp; omega))
                have hn' : seqNext X' k = X' i2 := by
                  rw [seqNext_of_lt _ (by omega)]
                  exact congrArg X' (Fin.ext (by simp [i2, hm1']))
                rw [hp, hn', hX'i, hX'i2]; have : 2 ≤ X i1 := hxi1_ge; omega
              · by_cases hm2 : k.val = i.val + 2
                · have hp : seqPrev X' k = X' i1 := by
                    rw [seqPrev_of_pos _ (by omega)]
                    exact congrArg X' (Fin.ext (by simp [i1]; omega))
                  have hn' : seqNext X' k = X' i3 := by
                    rw [seqNext_of_lt _ (by omega)]
                    exact congrArg X' (Fin.ext (by simp [i3, hm2]))
                  rw [hp, hn', hX'i1, hX'i3]; omega
                · by_cases hm3 : k.val = i.val + 3
                  · have hp : seqPrev X' k = X' i2 := by
                      rw [seqPrev_of_pos _ (by omega)]
                      exact congrArg X' (Fin.ext (by simp [i2]; omega))
                    have hn' : seqNext X' k = X' i4 := by
                      rw [seqNext_of_lt _ (by omega)]
                      exact congrArg X' (Fin.ext (by simp [i4, hm3]))
                    rw [hp, hn', hX'i2, hX'out i4 (by rw [hmemT]; simp [i4])]
                    have : 2 ≤ X i1 := hxi1_ge; have : 2 ≤ X i4 := hxi4_ge; omega
                  · by_cases hm4 : k.val = i.val + 4
                    · have hp : seqPrev X' k = X' i3 := by
                        rw [seqPrev_of_pos _ (by omega)]
                        exact congrArg X' (Fin.ext (by simp [i3]; omega))
                      rw [hp, hX'i3]; linarith [hxi2]
                    · have hp_eq : seqPrev X' k = seqPrev X k := by
                        rw [seqPrev_def, seqPrev_def]; split_ifs with h0
                        · exact hX'out _ (by rw [hmemT]; simp; omega)
                        · rfl
                      have hn_eq : seqNext X' k = seqNext X k := by
                        rw [seqNext_def, seqNext_def]; split_ifs with hl
                        · exact hX'out _ (by rw [hmemT]; simp; omega)
                        · rfl
                      rw [hp_eq, hn_eq]; exact hB.b5 k
        b6 := by
          rw [hX'out (Fin.last d) (by rw [hmemT]; simp; omega), hB.b6] }
  · let S : Finset (Fin d) :=
      {⟨i.val - 1, by omega⟩, ⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩,
        ⟨i.val + 2, by omega⟩, ⟨i.val + 3, by omega⟩}
    have hf_out : ∀ k ∈ Finset.univ \ S,
        X' k.castSucc * X' k.succ = X k.castSucc * X k.succ := by
      intro k hk
      simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, true_and, not_or, Fin.ext_iff] at hk
      rw [hX'out k.castSucc (by rw [hmemT]; simp; omega),
        hX'out k.succ (by rw [hmemT]; simp; omega)]
    have hfS_X : ∑ k ∈ S, X k.castSucc * X k.succ =
        2 * X i + X i * X i1 + X i1 * 2 + 2 * 1 + 1 * X i4 := by
      dsimp only [S]
      rw [Finset.sum_insert (by simp [Fin.ext_iff]; omega)]
      rw [Finset.sum_insert (by simp [Fin.ext_iff])]
      rw [Finset.sum_insert (by simp [Fin.ext_iff])]
      rw [Finset.sum_pair (by simp [Fin.ext_iff])]
      have e0 : (⟨i.val - 1, by omega⟩ : Fin d).castSucc = ⟨i.val - 1, by omega⟩ := rfl
      have e1 : (⟨i.val - 1, by omega⟩ : Fin d).succ = i := Fin.ext (by simp; omega)
      have e2 : (⟨i.val, by omega⟩ : Fin d).castSucc = i := rfl
      have e3 : (⟨i.val, by omega⟩ : Fin d).succ = i1 := rfl
      have e4 : (⟨i.val + 1, by omega⟩ : Fin d).castSucc = i1 := rfl
      have e5 : (⟨i.val + 1, by omega⟩ : Fin d).succ = i2 := rfl
      have e6 : (⟨i.val + 2, by omega⟩ : Fin d).castSucc = i2 := rfl
      have e7 : (⟨i.val + 2, by omega⟩ : Fin d).succ = i3 := rfl
      have e8 : (⟨i.val + 3, by omega⟩ : Fin d).castSucc = i3 := rfl
      have e9 : (⟨i.val + 3, by omega⟩ : Fin d).succ = i4 := rfl
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, hprev2, hxi2_eq, hxi3_eq]
      ring
    have hfS_X' : ∑ k ∈ S, X' k.castSucc * X' k.succ =
        2 * 1 + 1 * 2 + 2 * X i1 + X i1 * X i + X i * X i4 := by
      dsimp only [S]
      rw [Finset.sum_insert (by simp [Fin.ext_iff]; omega)]
      rw [Finset.sum_insert (by simp [Fin.ext_iff])]
      rw [Finset.sum_insert (by simp [Fin.ext_iff])]
      rw [Finset.sum_pair (by simp [Fin.ext_iff])]
      have e0 : (⟨i.val - 1, by omega⟩ : Fin d).castSucc = ⟨i.val - 1, by omega⟩ := rfl
      have e1 : (⟨i.val - 1, by omega⟩ : Fin d).succ = i := Fin.ext (by simp; omega)
      have e2 : (⟨i.val, by omega⟩ : Fin d).castSucc = i := rfl
      have e3 : (⟨i.val, by omega⟩ : Fin d).succ = i1 := rfl
      have e4 : (⟨i.val + 1, by omega⟩ : Fin d).castSucc = i1 := rfl
      have e5 : (⟨i.val + 1, by omega⟩ : Fin d).succ = i2 := rfl
      have e6 : (⟨i.val + 2, by omega⟩ : Fin d).castSucc = i2 := rfl
      have e7 : (⟨i.val + 2, by omega⟩ : Fin d).succ = i3 := rfl
      have e8 : (⟨i.val + 3, by omega⟩ : Fin d).castSucc = i3 := rfl
      have e9 : (⟨i.val + 3, by omega⟩ : Fin d).succ = i4 := rfl
      rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9,
        hX'out ⟨i.val - 1, by omega⟩ (by rw [hmemT]; simp; omega),
        hprev2, hX'i, hX'i1, hX'i2, hX'i3,
        hX'out i4 (by rw [hmemT]; simp [i4])]
      ring
    have hf_le : seqF X ≤ seqF X' := by
      have h1 := Finset.sum_sdiff (Finset.subset_univ S)
        (f := fun k : Fin d ↦ X' k.castSucc * X' k.succ)
      have h2 := Finset.sum_sdiff (Finset.subset_univ S)
        (f := fun k : Fin d ↦ X k.castSucc * X k.succ)
      have hcongr : ∑ k ∈ Finset.univ \ S, X' k.castSucc * X' k.succ =
          ∑ k ∈ Finset.univ \ S, X k.castSucc * X k.succ := Finset.sum_congr rfl hf_out
      change ∑ k : Fin d, X k.castSucc * X k.succ ≤ ∑ k : Fin d, X' k.castSucc * X' k.succ
      rw [← h1, ← h2, hcongr, hfS_X, hfS_X']
      nlinarith
    have hg_lt : seqG X < seqG X' := by
      have hg1 := Finset.sum_sdiff (Finset.subset_univ T) (f := fun k : Fin (d + 1) ↦ k.val * X' k)
      have hg2 := Finset.sum_sdiff (Finset.subset_univ T) (f := fun k : Fin (d + 1) ↦ k.val * X k)
      have hcongr : ∑ k ∈ Finset.univ \ T, k.val * X' k = ∑ k ∈ Finset.univ \ T, k.val * X k :=
        Finset.sum_congr rfl fun k hk ↦ by rw [hX'out k (Finset.mem_sdiff.mp hk).2]
      have vi1 : i1.val = i.val + 1 := rfl
      have vi2 : i2.val = i.val + 2 := rfl
      have vi3 : i3.val = i.val + 3 := rfl
      have hT1 : ∑ k ∈ T, k.val * X' k =
          i.val * 1 + (i.val + 1) * 2 + (i.val + 2) * X i1 + (i.val + 3) * X i := by
        dsimp only [T]
        rw [Finset.sum_insert (by simp [hne01, hne02, hne03]),
          Finset.sum_insert (by simp [hne12, hne13]),
          Finset.sum_pair hne23, hX'i, hX'i1, hX'i2, hX'i3, vi1, vi2, vi3]
        ring
      have hT2 : ∑ k ∈ T, k.val * X k =
          i.val * X i + (i.val + 1) * X i1 + (i.val + 2) * 2 + (i.val + 3) * 1 := by
        dsimp only [T]
        rw [Finset.sum_insert (by simp [hne01, hne02, hne03]),
          Finset.sum_insert (by simp [hne12, hne13]),
          Finset.sum_pair hne23, hxi2_eq, hxi3_eq, vi1, vi2, vi3]
        ring
      have hring : (i.val * 1 + (i.val + 1) * 2 + (i.val + 2) * X i1 + (i.val + 3) * X i) + 5 =
          (i.val * X i + (i.val + 1) * X i1 + (i.val + 2) * 2 + (i.val + 3) * 1) +
            (3 * X i + X i1) := by ring
      change ∑ k : Fin (d + 1), k.val * X k < ∑ k : Fin (d + 1), k.val * X' k
      rw [← hg1, ← hg2, hcongr, hT1, hT2]
      have := hxi2; have := hxi1_ge
      linarith
    by_cases heq : seqF X' = seqF X
    · right; exact ⟨heq.symm, hg_lt⟩
    · left; omega

/-- **Claim 2**: If `\lambda = 2`, `1 ≤ i.val`, `i.val + 4 ≤ d`, and `X (i - 1) = 2`, then
`X i = 1`. -/
lemma claim2_eq_one {n d : ℕ} (hd : 6 ≤ d)
    {X : Fin (d + 1) → ℕ} (hB : EdgeConnLayerSeq n d 2 X)
    (hnot : ∀ Y, EdgeConnLayerSeq n d 2 Y → ¬ SeqBeats Y X)
    {i : Fin (d + 1)} (hi1 : 1 ≤ i.val) (hid : i.val + 4 ≤ d)
    (hprev2 : X ⟨i.val - 1, by omega⟩ = 2) : X i = 1 := by
  have hi2 : 2 ≤ i.val := by
    by_contra hlt
    have hi_eq : (⟨i.val - 1, by omega⟩ : Fin (d + 1)) = 0 := Fin.ext (by simp; omega)
    rw [hi_eq, hB.b1] at hprev2
    omega
  have hpos_i := edgeConnLayerSeq_pos (by omega) hB i
  by_contra hne1
  have hxi2 : 2 ≤ X i := by omega
  let i1 : Fin (d + 1) := ⟨i.val + 1, by omega⟩
  let i2 : Fin (d + 1) := ⟨i.val + 2, by omega⟩
  let i3 : Fin (d + 1) := ⟨i.val + 3, by omega⟩
  let i4 : Fin (d + 1) := ⟨i.val + 4, by omega⟩
  by_cases hc1 : X i1 = 1
  · have hxi2_ge : 2 ≤ X i2 := by
      have hb4 := hB.b4 ⟨i.val + 1, by omega⟩
      have hc : (⟨i.val + 1, by omega⟩ : Fin d).castSucc = i1 := rfl
      have hs : (⟨i.val + 1, by omega⟩ : Fin d).succ = i2 := Fin.ext (by simp [i2])
      rw [hc, hs, hc1, one_mul] at hb4
      exact hb4
    have hii1 : i ≠ i1 := Fin.ne_of_val_ne (by simp [i1])
    have hB' : EdgeConnLayerSeq n d 2 (shiftOne X i i1) := by
      by_cases hxi3 : 3 ≤ X i
      · refine edgeConnLayerSeq_shiftOne (by omega) hB (by omega) (by omega)
          (by simp [i1]) (by dsimp only [i1]; omega) hii1 hxi2 ?_ ?_ ?_ ?_
        · rw [hprev2]; omega
        · change 2 ≤ (X i - 1) * X i1; rw [hc1, mul_one]; omega
        · intro h0
          have := edgeConnLayerSeq_pos (by omega) hB ⟨i.val - 2, by omega⟩
          omega
        · intro h2
          have hpos3 := edgeConnLayerSeq_pos (by omega) hB ⟨i.val + 2, h2⟩
          have heq : (⟨i.val + 2, h2⟩ : Fin (d + 1)) = i2 := rfl
          rw [heq, shiftOne_apply_ne X (Fin.ne_of_val_ne (by simp [i2]))
            (Fin.ne_of_val_ne (by simp [i1, i2]))]
          omega
      · have hxi_eq2 : X i = 2 := by omega
        have hX'i : shiftOne X i i1 i = 1 := by rw [shiftOne_apply_self]; omega
        have hX'i1 : shiftOne X i i1 i1 = 2 := by rw [shiftOne_apply_target X hii1]; omega
        have hX'out : ∀ k : Fin (d + 1), k ≠ i → k ≠ i1 → shiftOne X i i1 k = X k :=
          fun _ hki hki1 ↦ shiftOne_apply_ne X hki hki1
        refine {
          b1 := by rw [hX'out 0 (Fin.ne_of_val_ne (by simp; omega))
            (Fin.ne_of_val_ne (by simp [i1])), hB.b1]
          b2 := (sum_shiftOne hii1 (by omega)).trans hB.b2
          b3 := by
            intro a _ _ j _
            have hj := edgeConnLayerSeq_pos (by omega) hB j
            rw [shiftOne_apply]; split_ifs <;> omega
          b4 := by
            intro k
            by_cases hc_p : k.castSucc = ⟨i.val - 1, by omega⟩
            · have hs_p : k.succ = i := Fin.ext (by
                have := congrArg Fin.val hc_p; simp at this; simp; omega)
              rw [hc_p, hs_p, hX'out _ (Fin.ne_of_val_ne (by simp; omega))
                (Fin.ne_of_val_ne (by simp [i1])), hprev2, hX'i]
            · by_cases hc_i : k.castSucc = i
              · have hs_i : k.succ = i1 := Fin.ext (by
                  have := congrArg Fin.val hc_i; simp at this; simp [i1, this])
                rw [hc_i, hs_i, hX'i, hX'i1]
              · by_cases hc_i1 : k.castSucc = i1
                · have hs_i1 : k.succ = i2 := Fin.ext (by
                    have := congrArg Fin.val hc_i1; simp [i1, i2] at *; omega)
                  rw [hc_i1, hs_i1, hX'i1, hX'out i2 (Fin.ne_of_val_ne (by simp [i2]))
                    (Fin.ne_of_val_ne (by simp [i1, i2]))]
                  omega
                · have hne1 : k.castSucc ≠ i := hc_i
                  have hne2 : k.castSucc ≠ i1 := hc_i1
                  have hne3 : k.succ ≠ i := fun h ↦ hc_p (Fin.ext (by
                    have := congrArg Fin.val h; simp at this; simp; omega))
                  have hne4 : k.succ ≠ i1 := fun h ↦ hc_i (Fin.ext (by
                    have := congrArg Fin.val h; simp [i1] at this; simp; omega))
                  rw [hX'out k.castSucc hne1 hne2, hX'out k.succ hne3 hne4]
                  exact hB.b4 k
          b5 := by
            intro k
            have hk_lt := k.isLt
            by_cases hm1 : k.val + 1 = i.val
            · have hp : seqPrev (shiftOne X i i1) k = X ⟨k.val - 1, by omega⟩ :=
                seqPrev_shiftOne_of_pos_of_ne X (by omega) (by simp; omega) (by simp [i1]; omega)
              have hn' : seqNext (shiftOne X i i1) k = 1 := by
                rw [seqNext_shiftOne_pred X (by omega) hm1, hxi_eq2]
              have := edgeConnLayerSeq_pos (by omega) hB ⟨k.val - 1, by omega⟩
              rw [hp, hn']; omega
            · by_cases hm0 : k = i
              · rw [hm0]
                have hp : seqPrev (shiftOne X i i1) i = 2 := by
                  rw [seqPrev_shiftOne_of_pos_of_ne X (by omega) (by simp; omega)
                    (by simp [i1]), hprev2]
                have hn' : seqNext (shiftOne X i i1) i = 2 := by
                  rw [seqNext_of_lt _ (by omega)]
                  have heq : (⟨i.val + 1, by omega⟩ : Fin (d + 1)) = i1 := rfl
                  rw [heq, hX'i1]
                rw [hp, hn']; omega
              · by_cases hm1' : k = i1
                · rw [hm1']
                  have hp : seqPrev (shiftOne X i i1) i1 = 1 := by
                    rw [seqPrev_shiftOne_succ X (by simp [i1]) (by simp [i1]), hxi_eq2]
                  have hn' : seqNext (shiftOne X i i1) i1 = X i2 :=
                    seqNext_shiftOne_of_lt_of_ne X (by simp [i1]; omega)
                      (by simp [i1]; omega) (by simp [i1])
                  rw [hp, hn']; omega
                · by_cases hm2 : k = i2
                  · rw [hm2]
                    have hp : seqPrev (shiftOne X i i1) i2 = 2 := by
                      rw [seqPrev_of_pos _ (by simp [i2])]
                      have heq : (⟨i2.val - 1, by simp [i2]; omega⟩ : Fin (d + 1)) = i1 :=
                        Fin.ext (by simp [i1, i2])
                      rw [heq, hX'i1]
                    rw [hp]; omega
                  · have hki : k.val ≠ i.val := Fin.val_ne_of_ne hm0
                    have hki1 : k.val ≠ i.val + 1 := by
                      simpa [i1] using Fin.val_ne_of_ne hm1'
                    have hki2 : k.val ≠ i.val + 2 := by
                      simpa [i2] using Fin.val_ne_of_ne hm2
                    have hp_eq : seqPrev (shiftOne X i i1) k = seqPrev X k := by
                      rw [seqPrev_def, seqPrev_def]; split_ifs with h0
                      · exact hX'out _ (Fin.ne_of_val_ne (by simp; omega))
                          (Fin.ne_of_val_ne (by simp [i1]; omega))
                      · rfl
                    have hn_eq : seqNext (shiftOne X i i1) k = seqNext X k := by
                      rw [seqNext_def, seqNext_def]; split_ifs with hl
                      · exact hX'out _ (Fin.ne_of_val_ne (by simp; omega))
                          (Fin.ne_of_val_ne (by simp [i1]; omega))
                      · rfl
                    rw [hp_eq, hn_eq]; exact hB.b5 k
          b6 := by
            rw [hX'out (Fin.last d) (Fin.ne_of_val_ne (by simp; omega))
              (Fin.ne_of_val_ne (by simp [i1]; omega)), hB.b6] }
    have hbeat : SeqBeats (shiftOne X i i1) X := by
      refine seqBeats_shiftOne_of_le_and_lt hii1 (by omega) (by simp [i1]) ?_
      have hp1 : seqPrev X i = 2 := by rw [seqPrev_of_pos _ (by omega)]; exact hprev2
      have hn1 : seqNext X i = 1 := by rw [seqNext_of_lt _ (by omega)]; exact hc1
      have hp2 : seqPrev (shiftOne X i i1) i1 = X i - 1 :=
        seqPrev_shiftOne_succ X (by simp [i1]) (by simp [i1])
      have hn2 : seqNext (shiftOne X i i1) i1 = X i2 :=
        seqNext_shiftOne_of_lt_of_ne X (by simp [i1]; omega)
          (by simp [i1]; omega) (by simp [i1])
      rw [hp1, hn1, hp2, hn2]; omega
    exact hnot _ hB' hbeat
  · have hxi1_ge : 2 ≤ X i1 := by have := edgeConnLayerSeq_pos (by omega) hB i1; omega
    by_cases hc3 : 2 ≤ X i3
    · have hii2 : i ≠ i2 := Fin.ne_of_val_ne (by simp [i2])
      have hB' : EdgeConnLayerSeq n d 2 (shiftOne X i i2) := by
        refine edgeConnLayerSeq_shiftOne (by omega) hB (by omega) (by omega)
          (by simp [i2]) (by simp [i2]; omega) hii2 hxi2 ?_ ?_ ?_ ?_
        · rw [hprev2]; omega
        · change 2 ≤ (X i - 1) * X i1
          have hsub1 : 1 ≤ X i - 1 := by omega
          have := hxi1_ge
          nlinarith
        · intro h0
          have := edgeConnLayerSeq_pos (by omega) hB ⟨i.val - 2, by omega⟩
          omega
        · intro h2
          have heq : (⟨i.val + 2, h2⟩ : Fin (d + 1)) = i2 := rfl
          rw [heq, shiftOne_apply_target X hii2]; omega
      have hbeat : SeqBeats (shiftOne X i i2) X := by
        refine seqBeats_shiftOne_of_le_and_lt hii2 (by omega) (by simp [i2]) ?_
        have hp1 : seqPrev X i = 2 := by rw [seqPrev_of_pos _ (by omega)]; exact hprev2
        have hn1 : seqNext X i = X i1 := seqNext_of_lt _ (by omega)
        have hp2 : seqPrev (shiftOne X i i2) i2 = X i1 :=
          seqPrev_shiftOne_of_pos_of_ne X (by simp [i2]) (by simp [i2]) (by simp [i2])
        have hn2 : seqNext (shiftOne X i i2) i2 = X i3 :=
          seqNext_shiftOne_of_lt_of_ne X (by simp [i2]; omega)
            (by simp [i2]; omega) (by simp [i2])
        rw [hp1, hn1, hp2, hn2]; omega
      exact hnot _ hB' hbeat
    · have hxi3_eq : X i3 = 1 := by have := edgeConnLayerSeq_pos (by omega) hB i3; omega
      have hxi2_ge : 2 ≤ X i2 := by
        have hb4 := hB.b4 ⟨i.val + 2, by omega⟩
        have hc : (⟨i.val + 2, by omega⟩ : Fin d).castSucc = i2 := rfl
        have hs : (⟨i.val + 2, by omega⟩ : Fin d).succ = i3 := Fin.ext (by simp [i3])
        rw [hc, hs, hxi3_eq, mul_one] at hb4
        exact hb4
      have hxi4_ge : 2 ≤ X i4 := by
        have hb4 := hB.b4 ⟨i.val + 3, by omega⟩
        have hc : (⟨i.val + 3, by omega⟩ : Fin d).castSucc = i3 := rfl
        have hs : (⟨i.val + 3, by omega⟩ : Fin d).succ = i4 := Fin.ext (by simp [i4])
        rw [hc, hs, hxi3_eq, one_mul] at hb4
        exact hb4
      by_cases hxi2_gt : 3 ≤ X i2
      · have hi2i : i2 ≠ i := Fin.ne_of_val_ne (by simp [i2])
        have hB' : EdgeConnLayerSeq n d 2 (shiftOne X i2 i) := by
          refine edgeConnLayerSeq_shiftOne (by omega) hB (by simp [i2]) (by simp [i2]; omega)
            (by omega) (by omega) hi2i (by omega) ?_ ?_ ?_ ?_
          · change 2 ≤ X i1 * (X i2 - 1)
            have hsub2 : 2 ≤ X i2 - 1 := by omega
            have := hxi1_ge
            nlinarith
          · change 2 ≤ (X i2 - 1) * X i3; rw [hxi3_eq, mul_one]; omega
          · intro h0
            have heq : (⟨i2.val - 2, by omega⟩ : Fin (d + 1)) = i := Fin.ext (by simp [i2])
            rw [heq]; omega
          · intro h2
            have heq : (⟨i2.val + 2, h2⟩ : Fin (d + 1)) = i4 := Fin.ext (by simp [i2, i4])
            rw [heq, shiftOne_apply_ne X (Fin.ne_of_val_ne (by simp [i2, i4]))
              (Fin.ne_of_val_ne (by simp [i4]))]
            omega
        have hbeat : SeqBeats (shiftOne X i2 i) X := by
          refine seqBeats_shiftOne_of_lt hi2i (by omega) ?_
          have hp1 : seqPrev X i2 = X i1 := seqPrev_of_pos _ (by simp [i2])
          have hn1 : seqNext X i2 = 1 := by
            rw [seqNext_of_lt _ (by simp [i2]; omega)]; exact hxi3_eq
          have hp2 : seqPrev (shiftOne X i2 i) i = 2 := by
            rw [seqPrev_shiftOne_of_pos_of_ne X (by omega) (by simp [i2]; omega) (by simp; omega),
              hprev2]
          have hn2 : seqNext (shiftOne X i2 i) i = X i1 :=
            seqNext_shiftOne_of_lt_of_ne X (by omega) (by simp [i2]) (by simp)
          rw [hp1, hn1, hp2, hn2]; omega
        exact hnot _ hB' hbeat
      · have hxi2_eq : X i2 = 2 := by omega
        obtain ⟨Y, hBY, hbeatY⟩ :=
          claim2_case221 hd hB hi2 hid hprev2 hxi2 hxi1_ge hxi2_eq hxi3_eq hxi4_ge
        exact hnot Y hBY hbeatY

end Papers.arxiv_2509_01825
