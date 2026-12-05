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

public import Papers.arxiv_2509_01825.EdgeConnectivityClaims6Aux
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Structural Claim 6 Sharp-Peak Elimination (`\lambda = 4`, `d \ge 7`)

This module eliminates sharp interior peaks `X (s - 1) ≤ X s - 1` at the first drop `s`
(`4 ≤ s ≤ d - 2`, `4 ≤ X s`) for Claim 6 of `Lemma 4.6` in Mafunda (`arXiv:2509.01825`, Section 5).

## Main declarations

- `Papers.arxiv_2509_01825.claim6_lam4_sharp_peak_beat`: eliminates `X (s - 1) ≤ X s - 1` at the
  first drop `s` (`4 ≤ s ≤ d - 2`, `4 ≤ X s`).

## Source correspondence

- Section 5 (`\label{lem4.6}`, Claim 6, `\lambda = 4` case).
-/

@[expose] public section

namespace Papers.arxiv_2509_01825

open SimpleGraph Finset

/-- When `\lambda = 4`, `d ≥ 7`, `X (d - 1) = 4`, and `X k₀ = 2` (`6 ≤ k₀ ≤ d - 2`), the first
index `q ≥ k₀` where `X q = 2` and `3 ≤ X (q + 1)` either satisfies `q = d - 3` (giving `k₀ + 3 = d`
or `k₀ + 4 ≤ d` with `X (d - 3) = 2`, and `3 ≤ X (d - 2)`), or `q = d - 4` (giving `k₀ + 4 ≤ d`,
`X (d - 4) = 2`, `3 ≤ X (d - 3)`, and `5 ≤ X (d - 2)` by Claim 3). -/
private lemma claim6_lam4_tail_two_implications {n d k₀ : ℕ} (hd7 : 7 ≤ d)
    {X : Fin (d + 1) → ℕ} (hB : EdgeConnLayerSeq n d 4 X)
    (h_all2 : ∀ j : Fin (d + 1), 0 < j.val → j.val < d → 2 ≤ X j)
    (hnot : ∀ Y, EdgeConnLayerSeq n d 4 Y →
      (∀ j : Fin (d + 1), 0 < j.val → j.val < d → 2 ≤ Y j) → ¬ SeqBeats Y X)
    (hdm1_eq4 : X ⟨d - 1, by omega⟩ = 4)
    (hk6 : 6 ≤ k₀) (hkd : k₀ ≤ d - 2) (hxk : X ⟨k₀, by omega⟩ = 2) :
    (k₀ + 3 = d ∧ 3 ≤ X ⟨d - 2, by omega⟩) ∨
      (k₀ + 4 ≤ d ∧ X ⟨d - 3, by omega⟩ = 2 ∧ 3 ≤ X ⟨d - 2, by omega⟩) ∨
      (k₀ + 4 ≤ d ∧ X ⟨d - 4, by omega⟩ = 2 ∧
        3 ≤ X ⟨d - 3, by omega⟩ ∧ 5 ≤ X ⟨d - 2, by omega⟩) := by
  have hex_q : ∀ (m k : ℕ) (_hm : d - 2 - k ≤ m) (_hk6 : 6 ≤ k) (hkd : k ≤ d - 2),
      X ⟨k, by omega⟩ = 2 →
      ∃ (q : ℕ) (_hqk : k ≤ q) (_hqd : q ≤ d - 2),
        X ⟨q, by omega⟩ = 2 ∧ 3 ≤ X ⟨q + 1, by omega⟩ := by
    intro m
    induction m with
    | zero =>
      intro k hm hk6 hkd hxk
      have hkeq : k = d - 2 := by omega
      refine ⟨k, le_rfl, hkd, hxk, ?_⟩
      have heq : (⟨k + 1, by omega⟩ : Fin (d + 1)) = ⟨d - 1, by omega⟩ :=
        Fin.ext (by simp [hkeq]; omega)
      rw [heq, hdm1_eq4]; omega
    | succ m ih =>
      intro k hm hk6 hkd hxk
      by_cases h3 : 3 ≤ X ⟨k + 1, by omega⟩
      · exact ⟨k, le_rfl, hkd, hxk, h3⟩
      · have hkeq_ne : k ≠ d - 2 := by
          intro hkeq
          have heq : (⟨k + 1, by omega⟩ : Fin (d + 1)) = ⟨d - 1, by omega⟩ :=
            Fin.ext (by simp [hkeq]; omega)
          rw [heq, hdm1_eq4] at h3; omega
        have hk1_ge2 := h_all2 ⟨k + 1, by omega⟩ (by simp) (by simp; omega)
        obtain ⟨q, hkq, hqd, hxq, hxq1⟩ :=
          ih (k + 1) (by omega) (by omega) (by omega) (by omega)
        exact ⟨q, by omega, hqd, hxq, hxq1⟩
  obtain ⟨q, hkq, hqd, hxq, hxq1⟩ := hex_q (d - 2 - k₀) k₀ le_rfl hk6 hkd hxk
  by_cases hq_dm2 : q = d - 2
  · exfalso
    have hdm2_2 : X ⟨d - 2, by omega⟩ = 2 := by
      have heq : (⟨d - 2, by omega⟩ : Fin (d + 1)) = ⟨q, by omega⟩ :=
        Fin.ext (by simp [hq_dm2])
      rw [heq, hxq]
    have hb5 := hB.b5 ⟨d - 1, by omega⟩
    rw [seqPrev_of_pos _ (by dsimp; omega), seqNext_of_lt _ (by dsimp; omega)] at hb5
    have heq_m : (⟨d - 1 - 1, by omega⟩ : Fin (d + 1)) = ⟨d - 2, by omega⟩ :=
      Fin.ext (by simp; omega)
    have heq_p : (⟨d - 1 + 1, by omega⟩ : Fin (d + 1)) = Fin.last d :=
      Fin.ext (by simp; omega)
    rw [heq_m, heq_p, hdm2_2, hB.b6] at hb5
    omega
  · by_cases hq_dm3 : q = d - 3
    · have hdm2_ge3 : 3 ≤ X ⟨d - 2, by omega⟩ := by
        have heq : (⟨d - 2, by omega⟩ : Fin (d + 1)) = ⟨q + 1, by omega⟩ :=
          Fin.ext (by simp [hq_dm3]; omega)
        rw [heq]; exact hxq1
      by_cases hk_dm3 : k₀ = d - 3
      · left
        exact ⟨by omega, hdm2_ge3⟩
      · right; left
        have hdm3_2 : X ⟨d - 3, by omega⟩ = 2 := by
          have heq : (⟨d - 3, by omega⟩ : Fin (d + 1)) = ⟨q, by omega⟩ :=
            Fin.ext (by simp [hq_dm3])
          rw [heq]; exact hxq
        exact ⟨by omega, hdm3_2, hdm2_ge3⟩
    · right; right
      obtain ⟨h_q12, _, _, hqd4⟩ :=
        claim3_prop (by omega) (Or.inr rfl) hB h_all2 hnot (i := ⟨q, by omega⟩)
          (by simp; omega) hxq hxq1
      dsimp at hqd4
      have hq_eq : q = d - 4 := by omega
      have hdm4_2 : X ⟨d - 4, by omega⟩ = 2 := by
        have heq : (⟨d - 4, by omega⟩ : Fin (d + 1)) = ⟨q, by omega⟩ := Fin.ext hq_eq.symm
        rw [heq]; exact hxq
      have hdm3_ge3 : 3 ≤ X ⟨d - 3, by omega⟩ := by
        have heq : (⟨d - 3, by omega⟩ : Fin (d + 1)) = ⟨q + 1, by omega⟩ :=
          Fin.ext (by simp [hq_eq]; omega)
        rw [heq]; exact hxq1
      have hdm2_ge5 : 5 ≤ X ⟨d - 2, by omega⟩ := by
        have heq1 : (⟨q + 1, by omega⟩ : Fin (d + 1)) = ⟨d - 3, by omega⟩ :=
          Fin.ext (by simp [hq_eq]; omega)
        have heq2 : (⟨q + 2, by omega⟩ : Fin (d + 1)) = ⟨d - 2, by omega⟩ :=
          Fin.ext (by simp [hq_eq]; omega)
        rw [heq1, heq2] at h_q12
        omega
      exact ⟨by omega, hdm4_2, hdm3_ge3, hdm2_ge5⟩


/-- Helper for `claim6_lam4_x3_eq2` when `X (s - 1) ≤ X s - 1` at the first drop `s`
(`4 ≤ s ≤ d - 2`, `4 ≤ X s`). -/
lemma claim6_lam4_sharp_peak_beat {n d s : ℕ} (hd7 : 7 ≤ d)
    {X : Fin (d + 1) → ℕ} (hB : EdgeConnLayerSeq n d 4 X)
    (h_all2 : ∀ j : Fin (d + 1), 0 < j.val → j.val < d → 2 ≤ X j)
    (hnot : ∀ Y, EdgeConnLayerSeq n d 4 Y →
      (∀ j : Fin (d + 1), 0 < j.val → j.val < d → 2 ≤ Y j) → ¬ SeqBeats Y X)
    (h1_eq : X ⟨1, by omega⟩ = 4) (h2_eq : X ⟨2, by omega⟩ = 3)
    (hdm1_eq4 : X ⟨d - 1, by omega⟩ = 4)
    (hs4 : 4 ≤ s) (hsd2 : s ≤ d - 2) (hxs_ge4 : 4 ≤ X ⟨s, by omega⟩)
    (hs_ge3 : ∀ (k : ℕ) (_hk3 : 3 ≤ k) (hks : k ≤ s), 3 ≤ X ⟨k, by omega⟩)
    (hs_mon : ∀ (k : ℕ) (_hk3 : 3 ≤ k) (hks : k < s), X ⟨k, by omega⟩ ≤ X ⟨k + 1, by omega⟩)
    (hs_drop : X ⟨s + 1, by omega⟩ < X ⟨s, by omega⟩)
    (hxs1_ge2 : 2 ≤ X ⟨s + 1, by omega⟩)
    (hstep : ¬ (X ⟨s - 1, by omega⟩ + X ⟨s + 1, by omega⟩ ≤
      (X ⟨s, by omega⟩ - 1) + X ⟨s + 2, by omega⟩))
    (hxsm1_le : X ⟨s - 1, by omega⟩ ≤ X ⟨s, by omega⟩ - 1) : False := by
  have hxsm1_ge3 : 3 ≤ X ⟨s - 1, by omega⟩ := hs_ge3 (s - 1) (by omega) (by omega)
  have hx3_ge3 : 3 ≤ X ⟨3, by omega⟩ := hs_ge3 3 (by omega) (by omega)
  by_cases hxsm1_eq3 : X ⟨s - 1, by omega⟩ = 3
  · -- `X (s - 1) = 3`
    have hxs2_ge1 := edgeConnLayerSeq_pos (by omega) hB ⟨s + 2, by omega⟩
    have hxs1_ge3 : 3 ≤ X ⟨s + 1, by omega⟩ := by
      by_cases hsd2' : s = d - 2
      · have heq : (⟨s + 1, by omega⟩ : Fin (d + 1)) = ⟨d - 1, by omega⟩ :=
          Fin.ext (by simp [hsd2']; omega)
        rw [heq, hdm1_eq4]; omega
      · have := h_all2 ⟨s + 2, by omega⟩ (by simp) (by simp; omega)
        omega
    by_cases hs4' : s = 4
    · -- `s = 4`, `X 3 = 3`, `X 4 ≥ 4`, `X 5 ≥ 3`
      have hx3_eq3 : X ⟨3, by omega⟩ = 3 := by
        have heq : (⟨3, by omega⟩ : Fin (d + 1)) = ⟨s - 1, by omega⟩ :=
          Fin.ext (by simp [hs4'])
        rw [heq]; exact hxsm1_eq3
      have hx4_ge4 : 4 ≤ X ⟨4, by omega⟩ := by
        have heq : (⟨4, by omega⟩ : Fin (d + 1)) = ⟨s, by omega⟩ := Fin.ext hs4'.symm
        rw [heq]; exact hxs_ge4
      have hx5_ge3 : 3 ≤ X ⟨5, by omega⟩ := by
        have heq : (⟨5, by omega⟩ : Fin (d + 1)) = ⟨s + 1, by omega⟩ :=
          Fin.ext (by simp [hs4'])
        rw [heq]; exact hxs1_ge3
      by_cases hx5_eq3 : X ⟨5, by omega⟩ = 3
      · by_cases hx4_ge5 : 5 ≤ X ⟨4, by omega⟩
        · -- Shift `1` left from `4` to `3` (`3 < 4`): `3 + 3 = 6 < 3 + (X 4 - 1)`
          refine claim6_shift_beat 4 3 (by omega) hB h_all2 hnot
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by
              have heq : (⟨4 - 1, by omega⟩ : Fin (d + 1)) = ⟨3, by omega⟩ := rfl
              rw [heq, hx3_eq3]
              have hmul : 12 ≤ 3 * (X ⟨4, by omega⟩ - 1) :=
                Nat.mul_le_mul (le_rfl : 3 ≤ 3) (show 4 ≤ X ⟨4, by omega⟩ - 1 by omega)
              omega)
            (by
              have heq : (⟨4 + 1, by omega⟩ : Fin (d + 1)) = ⟨5, by omega⟩ := rfl
              rw [heq, hx5_eq3]
              have hmul : 12 ≤ (X ⟨4, by omega⟩ - 1) * 3 :=
                Nat.mul_le_mul (show 4 ≤ X ⟨4, by omega⟩ - 1 by omega) (le_rfl : 3 ≤ 3)
              omega)
            (fun h0 ↦ by
              have heq : (⟨4 - 2, by omega⟩ : Fin (d + 1)) = ⟨2, by omega⟩ := rfl
              rw [heq, h2_eq]; omega)
            (fun h2' ↦ by
              rw [shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp; omega))
                (Fin.ne_of_val_ne (by dsimp; omega))]
              have h1 := edgeConnLayerSeq_pos (by omega) hB ⟨4 + 2, h2'⟩
              have h4 : 4 ≤ X ⟨4, by omega⟩ - 1 := by omega
              have := Nat.add_le_add h4 h1; omega)
            (Or.inl ?_)
          have hp1 : seqPrev X ⟨4, by omega⟩ = 3 := by
            rw [seqPrev_of_pos _ (by dsimp; omega)]; exact hx3_eq3
          have hn1 : seqNext X ⟨4, by omega⟩ = 3 := by
            rw [seqNext_of_lt _ (by dsimp; omega)]; exact hx5_eq3
          have hp2 : seqPrev (shiftOne X ⟨4, by omega⟩ ⟨3, by omega⟩) ⟨3, by omega⟩ = 3 := by
            rw [seqPrev_shiftOne_of_pos_of_ne X
              (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
            have heq : (⟨(⟨3, by omega⟩ : Fin (d + 1)).val - 1, by dsimp; omega⟩ : Fin (d + 1)) =
                ⟨2, by omega⟩ := rfl
            rw [heq, h2_eq]
          have hn2 : seqNext (shiftOne X ⟨4, by omega⟩ ⟨3, by omega⟩) ⟨3, by omega⟩ =
              X ⟨4, by omega⟩ - 1 :=
            seqNext_shiftOne_pred X (by dsimp; omega) (by dsimp)
          rw [hp1, hn1, hp2, hn2]; omega
        · have hx4_eq4 : X ⟨4, by omega⟩ = 4 := by omega
          have hx6_ge2 := h_all2 ⟨6, by omega⟩ (by simp) (by simp; omega)
          by_cases hx6_ge3 : 3 ≤ X ⟨6, by omega⟩
          · -- Shift `1` right from `4` to `5` (`4 < 5`): `3 + 3 = 6 ≤ 3 + X 6`
            refine claim6_shift_beat 4 5 (by omega) hB h_all2 hnot
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by
                have heq : (⟨4 - 1, by omega⟩ : Fin (d + 1)) = ⟨3, by omega⟩ := rfl
                rw [heq, hx3_eq3, hx4_eq4]; decide)
              (by
                have heq : (⟨4 + 1, by omega⟩ : Fin (d + 1)) = ⟨5, by omega⟩ := rfl
                rw [heq, hx4_eq4, hx5_eq3]; decide)
              (fun h0 ↦ by
                have heq : (⟨4 - 2, by omega⟩ : Fin (d + 1)) = ⟨2, by omega⟩ := rfl
                rw [heq, h2_eq, hx4_eq4]; decide)
              (fun h2' ↦ by
                have heq : (⟨4 + 2, h2'⟩ : Fin (d + 1)) = ⟨6, by omega⟩ := rfl
                rw [heq, shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp; omega))
                  (Fin.ne_of_val_ne (by dsimp; omega)), hx4_eq4]; omega)
              ?_
            have hp1 : seqPrev X ⟨4, by omega⟩ = 3 := by
              rw [seqPrev_of_pos _ (by dsimp; omega)]; exact hx3_eq3
            have hn1 : seqNext X ⟨4, by omega⟩ = 3 := by
              rw [seqNext_of_lt _ (by dsimp; omega)]; exact hx5_eq3
            have hp2 : seqPrev (shiftOne X ⟨4, by omega⟩ ⟨5, by omega⟩) ⟨5, by omega⟩ = 3 := by
              rw [seqPrev_shiftOne_succ X (by dsimp; omega) (by dsimp), hx4_eq4]
            have hn2 : seqNext (shiftOne X ⟨4, by omega⟩ ⟨5, by omega⟩) ⟨5, by omega⟩ =
                X ⟨6, by omega⟩ :=
              seqNext_shiftOne_of_lt_of_ne X (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
            rw [hp1, hn1, hp2, hn2]
            by_cases hsum : 3 + 3 < 3 + X ⟨6, by omega⟩
            · exact Or.inl hsum
            · exact Or.inr ⟨by omega, by omega⟩
          · have hx6_eq2 : X ⟨6, by omega⟩ = 2 := by omega
            have hd8 : 8 ≤ d := by
              by_contra hlt
              have hd7' : d = 7 := by omega
              have heq : (⟨6, by omega⟩ : Fin (d + 1)) = ⟨d - 1, by omega⟩ :=
                Fin.ext (by simp [hd7'])
              rw [heq, hdm1_eq4] at hx6_eq2; omega
            rcases claim6_lam4_tail_two_implications hd7 hB h_all2 hnot hdm1_eq4
              (by omega) (by omega) hx6_eq2 with
              ⟨hd9, hdm2_ge3⟩ | ⟨hd10, hdm3_2, hdm2_ge3⟩ | ⟨hd10, hdm4_2, _, hdm2_ge5⟩
            · -- `d = 9`, `X 6 = 2`, `3 ≤ X 7`: shift `1` right `4 -> 6` (`4 < 6`)
              refine claim6_shift_beat 4 6 (by omega) hB h_all2 hnot
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (by
                  have heq : (⟨4 - 1, by omega⟩ : Fin (d + 1)) = ⟨3, by omega⟩ := rfl
                  rw [heq, hx3_eq3, hx4_eq4]; decide)
                (by
                  have heq : (⟨4 + 1, by omega⟩ : Fin (d + 1)) = ⟨5, by omega⟩ := rfl
                  rw [heq, hx4_eq4, hx5_eq3]; decide)
                (fun h0 ↦ by
                  have heq : (⟨4 - 2, by omega⟩ : Fin (d + 1)) = ⟨2, by omega⟩ := rfl
                  rw [heq, h2_eq, hx4_eq4]; decide)
                (fun h2' ↦ by
                  rw [shiftOne_apply_target X (Fin.ne_of_val_ne (by dsimp; omega)),
                    hx4_eq4, hx6_eq2]; decide)
                ?_
              have hp1 : seqPrev X ⟨4, by omega⟩ = 3 := by
                rw [seqPrev_of_pos _ (by dsimp; omega)]; exact hx3_eq3
              have hn1 : seqNext X ⟨4, by omega⟩ = 3 := by
                rw [seqNext_of_lt _ (by dsimp; omega)]; exact hx5_eq3
              have hp2 : seqPrev (shiftOne X ⟨4, by omega⟩ ⟨6, by omega⟩) ⟨6, by omega⟩ = 3 := by
                rw [seqPrev_shiftOne_of_pos_of_ne X
                  (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
                have heq :
                    (⟨(⟨6, by omega⟩ : Fin (d + 1)).val - 1, by dsimp; omega⟩ : Fin (d + 1)) =
                      ⟨5, by omega⟩ := rfl
                rw [heq, hx5_eq3]
              have hn2 : seqNext (shiftOne X ⟨4, by omega⟩ ⟨6, by omega⟩) ⟨6, by omega⟩ =
                  X ⟨d - 2, by omega⟩ := by
                rw [seqNext_shiftOne_of_lt_of_ne X
                  (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
                exact congrArg X (Fin.ext (by simp; omega))
              rw [hp1, hn1, hp2, hn2]
              by_cases hsum : 3 + 3 < 3 + X ⟨d - 2, by omega⟩
              · exact Or.inl hsum
              · exact Or.inr ⟨by omega, by omega⟩
            · -- `10 ≤ d`, `X (d - 3) = 2`: shift `1` right `4 -> d - 2` (`4 < d - 2`)
              refine claim6_shift_beat 4 (d - 2) (by omega) hB h_all2 hnot
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (by
                  have heq : (⟨4 - 1, by omega⟩ : Fin (d + 1)) = ⟨3, by omega⟩ := rfl
                  rw [heq, hx3_eq3, hx4_eq4]; decide)
                (by
                  have heq : (⟨4 + 1, by omega⟩ : Fin (d + 1)) = ⟨5, by omega⟩ := rfl
                  rw [heq, hx4_eq4, hx5_eq3]; decide)
                (fun h0 ↦ by
                  have heq : (⟨4 - 2, by omega⟩ : Fin (d + 1)) = ⟨2, by omega⟩ := rfl
                  rw [heq, h2_eq, hx4_eq4]; decide)
                (fun h2' ↦ by
                  have heq : (⟨4 + 2, h2'⟩ : Fin (d + 1)) = ⟨6, by omega⟩ := rfl
                  rw [heq, shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp; omega))
                    (Fin.ne_of_val_ne (by dsimp; omega)), hx4_eq4, hx6_eq2]; decide)
                (Or.inr ⟨?_, by omega⟩)
              have hp1 : seqPrev X ⟨4, by omega⟩ = 3 := by
                rw [seqPrev_of_pos _ (by dsimp; omega)]; exact hx3_eq3
              have hn1 : seqNext X ⟨4, by omega⟩ = 3 := by
                rw [seqNext_of_lt _ (by dsimp; omega)]; exact hx5_eq3
              have hp2 : seqPrev (shiftOne X ⟨4, by omega⟩ ⟨d - 2, by omega⟩)
                  ⟨d - 2, by omega⟩ = 2 := by
                rw [seqPrev_shiftOne_of_pos_of_ne X
                  (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
                have heq :
                    (⟨(⟨d - 2, by omega⟩ : Fin (d + 1)).val - 1, by dsimp; omega⟩ : Fin (d + 1)) =
                      ⟨d - 3, by omega⟩ := Fin.ext (by simp; omega)
                rw [heq, hdm3_2]
              have hn2 : seqNext (shiftOne X ⟨4, by omega⟩ ⟨d - 2, by omega⟩)
                  ⟨d - 2, by omega⟩ = 4 := by
                rw [seqNext_shiftOne_of_lt_of_ne X
                  (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
                have heq :
                    (⟨(⟨d - 2, by omega⟩ : Fin (d + 1)).val + 1, by dsimp; omega⟩ : Fin (d + 1)) =
                      ⟨d - 1, by omega⟩ := Fin.ext (by simp; omega)
                rw [heq, hdm1_eq4]
              rw [hp1, hn1, hp2, hn2]
            · -- `10 ≤ d`, `X (d - 4) = 2`, `5 ≤ X (d - 2)`: shift `1` right `4 -> d - 3`
              refine claim6_shift_beat 4 (d - 3) (by omega) hB h_all2 hnot
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (by
                  have heq : (⟨4 - 1, by omega⟩ : Fin (d + 1)) = ⟨3, by omega⟩ := rfl
                  rw [heq, hx3_eq3, hx4_eq4]; decide)
                (by
                  have heq : (⟨4 + 1, by omega⟩ : Fin (d + 1)) = ⟨5, by omega⟩ := rfl
                  rw [heq, hx4_eq4, hx5_eq3]; decide)
                (fun h0 ↦ by
                  have heq : (⟨4 - 2, by omega⟩ : Fin (d + 1)) = ⟨2, by omega⟩ := rfl
                  rw [heq, h2_eq, hx4_eq4]; decide)
                (fun h2' ↦ by
                  have heq : (⟨4 + 2, h2'⟩ : Fin (d + 1)) = ⟨6, by omega⟩ := rfl
                  rw [heq, shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp; omega))
                    (Fin.ne_of_val_ne (by dsimp; omega)), hx4_eq4, hx6_eq2]; decide)
                (Or.inl ?_)
              have hp1 : seqPrev X ⟨4, by omega⟩ = 3 := by
                rw [seqPrev_of_pos _ (by dsimp; omega)]; exact hx3_eq3
              have hn1 : seqNext X ⟨4, by omega⟩ = 3 := by
                rw [seqNext_of_lt _ (by dsimp; omega)]; exact hx5_eq3
              have hp2 : seqPrev (shiftOne X ⟨4, by omega⟩ ⟨d - 3, by omega⟩)
                  ⟨d - 3, by omega⟩ = 2 := by
                rw [seqPrev_shiftOne_of_pos_of_ne X
                  (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
                have heq :
                    (⟨(⟨d - 3, by omega⟩ : Fin (d + 1)).val - 1, by dsimp; omega⟩ : Fin (d + 1)) =
                      ⟨d - 4, by omega⟩ := Fin.ext (by simp; omega)
                rw [heq, hdm4_2]
              have hn2 : seqNext (shiftOne X ⟨4, by omega⟩ ⟨d - 3, by omega⟩)
                  ⟨d - 3, by omega⟩ = X ⟨d - 2, by omega⟩ :=
                (seqNext_shiftOne_of_lt_of_ne X (p := ⟨4, by omega⟩) (q := ⟨d - 3, by omega⟩)
                  (i := ⟨d - 3, by omega⟩) (by simp; omega) (by simp; omega) (by simp)).trans
                    (congrArg X (Fin.ext (by simp; omega)))
              rw [hp1, hn1, hp2, hn2]; omega
      · -- `4 ≤ X 5`
        by_cases hx5_ge5 : 5 ≤ X ⟨5, by omega⟩
        · -- `5 ≤ X 5`: compare `X 4` vs `X 5`, and `X 6 = 2` vs `3 ≤ X 6`
          by_cases hx4_lt_x5 : X ⟨4, by omega⟩ < X ⟨5, by omega⟩
          · -- `X 4 < X 5`: shift `1` right `3 -> 4` (`3 < 4`), `3 + X 4 ≤ 2 + X 5`
            refine claim6_shift_beat 3 4 (by omega) hB h_all2 hnot
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by
                have heq : (⟨3 - 1, by omega⟩ : Fin (d + 1)) = ⟨2, by omega⟩ := rfl
                rw [heq, h2_eq, hx3_eq3]; decide)
              (by
                have heq : (⟨3 + 1, by omega⟩ : Fin (d + 1)) = ⟨4, by omega⟩ := rfl
                rw [heq, hx3_eq3]; omega)
              (fun h0 ↦ by
                have heq : (⟨3 - 2, by omega⟩ : Fin (d + 1)) = ⟨1, by omega⟩ := rfl
                rw [heq, h1_eq, hx3_eq3]; decide)
              (fun h2' ↦ by
                have heq : (⟨3 + 2, h2'⟩ : Fin (d + 1)) = ⟨5, by omega⟩ := rfl
                rw [heq, shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp; omega))
                  (Fin.ne_of_val_ne (by dsimp; omega)), hx3_eq3]; omega)
              ?_
            have hp1 : seqPrev X ⟨3, by omega⟩ = 3 := by
              rw [seqPrev_of_pos _ (by dsimp; omega)]; exact h2_eq
            have hn1 : seqNext X ⟨3, by omega⟩ = X ⟨4, by omega⟩ :=
              seqNext_of_lt _ (by dsimp; omega)
            have hp2 : seqPrev (shiftOne X ⟨3, by omega⟩ ⟨4, by omega⟩) ⟨4, by omega⟩ = 2 := by
              rw [seqPrev_shiftOne_succ X (by dsimp; omega) (by dsimp), hx3_eq3]
            have hn2 : seqNext (shiftOne X ⟨3, by omega⟩ ⟨4, by omega⟩) ⟨4, by omega⟩ =
                X ⟨5, by omega⟩ :=
              seqNext_shiftOne_of_lt_of_ne X (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
            simp only [hp1, hn1, hp2, hn2]
            by_cases hsum : 3 + X ⟨4, by omega⟩ < 2 + X ⟨5, by omega⟩
            · exact Or.inl hsum
            · exact Or.inr ⟨by omega, by omega⟩
          · -- `5 ≤ X 5 ≤ X 4`
            have hx6_ge2 := h_all2 ⟨6, by omega⟩ (by simp) (by simp; omega)
            by_cases hx6_ge3 : 3 ≤ X ⟨6, by omega⟩
            · -- `3 ≤ X 6`: shift `1` right `3 -> 5` (`3 < 5`), `3 + X 4 ≤ X 4 + X 6`
              refine claim6_shift_beat 3 5 (by omega) hB h_all2 hnot
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (by
                  have heq : (⟨3 - 1, by omega⟩ : Fin (d + 1)) = ⟨2, by omega⟩ := rfl
                  rw [heq, h2_eq, hx3_eq3]; decide)
                (by
                  have heq : (⟨3 + 1, by omega⟩ : Fin (d + 1)) = ⟨4, by omega⟩ := rfl
                  rw [heq, hx3_eq3]; omega)
                (fun h0 ↦ by
                  have heq : (⟨3 - 2, by omega⟩ : Fin (d + 1)) = ⟨1, by omega⟩ := rfl
                  rw [heq, h1_eq, hx3_eq3]; decide)
                (fun h2' ↦ by
                  rw [shiftOne_apply_target X (Fin.ne_of_val_ne (by dsimp; omega)), hx3_eq3]; omega)
                ?_
              have hp1 : seqPrev X ⟨3, by omega⟩ = 3 := by
                rw [seqPrev_of_pos _ (by dsimp; omega)]; exact h2_eq
              have hn1 : seqNext X ⟨3, by omega⟩ = X ⟨4, by omega⟩ :=
                seqNext_of_lt _ (by dsimp; omega)
              have hp2 : seqPrev (shiftOne X ⟨3, by omega⟩ ⟨5, by omega⟩) ⟨5, by omega⟩ =
                  X ⟨4, by omega⟩ :=
                seqPrev_shiftOne_of_pos_of_ne X
                  (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
              have hn2 : seqNext (shiftOne X ⟨3, by omega⟩ ⟨5, by omega⟩) ⟨5, by omega⟩ =
                  X ⟨6, by omega⟩ :=
                seqNext_shiftOne_of_lt_of_ne X (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
              simp only [hp1, hn1, hp2, hn2]
              by_cases hsum : 3 + X ⟨4, by omega⟩ < X ⟨4, by omega⟩ + X ⟨6, by omega⟩
              · exact Or.inl hsum
              · exact Or.inr ⟨by omega, by omega⟩
            · -- `X 6 = 2`: shift `1` left `5 -> 3` (`3 < 5`), `X 4 + 2 < 3 + X 4`
              have hx6_eq2 : X ⟨6, by omega⟩ = 2 := by omega
              refine claim6_shift_beat 5 3 (by omega) hB h_all2 hnot
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (by
                  have heq : (⟨5 - 1, by omega⟩ : Fin (d + 1)) = ⟨4, by omega⟩ := rfl
                  rw [heq]
                  have hmul : 20 ≤ X ⟨4, by omega⟩ * (X ⟨5, by omega⟩ - 1) :=
                    Nat.mul_le_mul (show 5 ≤ X ⟨4, by omega⟩ by omega)
                      (show 4 ≤ X ⟨5, by omega⟩ - 1 by omega)
                  omega)
                (by
                  have heq : (⟨5 + 1, by omega⟩ : Fin (d + 1)) = ⟨6, by omega⟩ := rfl
                  rw [heq, hx6_eq2]; omega)
                (fun h0 ↦ by
                  have heq : (⟨5 - 2, by omega⟩ : Fin (d + 1)) = ⟨3, by omega⟩ := rfl
                  rw [heq, hx3_eq3]; omega)
                (fun h2' ↦ by
                  rw [shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp; omega))
                    (Fin.ne_of_val_ne (by dsimp; omega))]
                  have := edgeConnLayerSeq_pos (by omega) hB ⟨5 + 2, h2'⟩
                  omega)
                (Or.inl ?_)
              have hp1 : seqPrev X ⟨5, by omega⟩ = X ⟨4, by omega⟩ :=
                seqPrev_of_pos _ (by dsimp; omega)
              have hn1 : seqNext X ⟨5, by omega⟩ = 2 := by
                rw [seqNext_of_lt _ (by dsimp; omega)]; exact hx6_eq2
              have hp2 : seqPrev (shiftOne X ⟨5, by omega⟩ ⟨3, by omega⟩) ⟨3, by omega⟩ = 3 := by
                rw [seqPrev_shiftOne_of_pos_of_ne X
                  (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
                have heq :
                    (⟨(⟨3, by omega⟩ : Fin (d + 1)).val - 1, by dsimp; omega⟩ : Fin (d + 1)) =
                      ⟨2, by omega⟩ := rfl
                rw [heq, h2_eq]
              have hn2 : seqNext (shiftOne X ⟨5, by omega⟩ ⟨3, by omega⟩) ⟨3, by omega⟩ =
                  X ⟨4, by omega⟩ :=
                seqNext_shiftOne_of_lt_of_ne X (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
              simp only [hp1, hn1, hp2, hn2]; omega
        · -- `X 5 = 4`
          have hx5_eq4 : X ⟨5, by omega⟩ = 4 := by omega
          by_cases hx4_ge6 : 6 ≤ X ⟨4, by omega⟩
          · -- `6 ≤ X 4`, `X 5 = 4`: shift `1` left from `4` to `3` (`3 < 4`)
            refine claim6_shift_beat 4 3 (by omega) hB h_all2 hnot
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by
                have heq : (⟨4 - 1, by omega⟩ : Fin (d + 1)) = ⟨3, by omega⟩ := rfl
                rw [heq, hx3_eq3]
                have hmul : 15 ≤ 3 * (X ⟨4, by omega⟩ - 1) :=
                  Nat.mul_le_mul (le_rfl : 3 ≤ 3) (show 5 ≤ X ⟨4, by omega⟩ - 1 by omega)
                omega)
              (by
                have heq : (⟨4 + 1, by omega⟩ : Fin (d + 1)) = ⟨5, by omega⟩ := rfl
                rw [heq, hx5_eq4]
                have hmul : 20 ≤ (X ⟨4, by omega⟩ - 1) * 4 :=
                  Nat.mul_le_mul (show 5 ≤ X ⟨4, by omega⟩ - 1 by omega) (le_rfl : 4 ≤ 4)
                omega)
              (fun h0 ↦ by
                have heq : (⟨4 - 2, by omega⟩ : Fin (d + 1)) = ⟨2, by omega⟩ := rfl
                rw [heq, h2_eq]; omega)
              (fun h2' ↦ by
                rw [shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp; omega))
                  (Fin.ne_of_val_ne (by dsimp; omega))]
                have h1 : 1 ≤ X ⟨4 + 2, h2'⟩ := edgeConnLayerSeq_pos (by omega) hB ⟨4 + 2, h2'⟩
                have h5' : 5 ≤ X ⟨4, by omega⟩ - 1 := by omega
                have := Nat.add_le_add h5' h1; omega)
              (Or.inl ?_)
            have hp1 : seqPrev X ⟨4, by omega⟩ = 3 := by
              rw [seqPrev_of_pos _ (by dsimp; omega)]; exact hx3_eq3
            have hn1 : seqNext X ⟨4, by omega⟩ = 4 := by
              rw [seqNext_of_lt _ (by dsimp; omega)]; exact hx5_eq4
            have hp2 : seqPrev (shiftOne X ⟨4, by omega⟩ ⟨3, by omega⟩) ⟨3, by omega⟩ = 3 := by
              rw [seqPrev_shiftOne_of_pos_of_ne X
                (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
              have heq : (⟨(⟨3, by omega⟩ : Fin (d + 1)).val - 1, by dsimp; omega⟩ : Fin (d + 1)) =
                  ⟨2, by omega⟩ := rfl
              rw [heq, h2_eq]
            have hn2 : seqNext (shiftOne X ⟨4, by omega⟩ ⟨3, by omega⟩) ⟨3, by omega⟩ =
                X ⟨4, by omega⟩ - 1 :=
              seqNext_shiftOne_pred X (by dsimp; omega) (by dsimp)
            rw [hp1, hn1, hp2, hn2]; omega
          · -- `4 ≤ X 4 ≤ 5`, `X 5 = 4`: shift `1` right from `4` (`4 < b`)
            have hx6_ge2 := h_all2 ⟨6, by omega⟩ (by simp) (by simp; omega)
            by_cases hx6_ge4 : 4 ≤ X ⟨6, by omega⟩
            · -- `4 ≤ X 6`: shift `1` right `4 -> 5` (`4 < 5`): `3 + 4 = 7 ≤ (X 4 - 1) + X 6`
              refine claim6_shift_beat 4 5 (by omega) hB h_all2 hnot
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (by
                  have heq : (⟨4 - 1, by omega⟩ : Fin (d + 1)) = ⟨3, by omega⟩ := rfl
                  rw [heq, hx3_eq3]
                  have hmul : 9 ≤ 3 * (X ⟨4, by omega⟩ - 1) :=
                    Nat.mul_le_mul (le_rfl : 3 ≤ 3) (Nat.sub_le_sub_right hx4_ge4 1)
                  omega)
                (by
                  have heq : (⟨4 + 1, by omega⟩ : Fin (d + 1)) = ⟨5, by omega⟩ := rfl
                  rw [heq, hx5_eq4]
                  have hmul : 12 ≤ (X ⟨4, by omega⟩ - 1) * 4 :=
                    Nat.mul_le_mul (Nat.sub_le_sub_right hx4_ge4 1) (le_rfl : 4 ≤ 4)
                  omega)
                (fun h0 ↦ by
                  have heq : (⟨4 - 2, by omega⟩ : Fin (d + 1)) = ⟨2, by omega⟩ := rfl
                  rw [heq, h2_eq]; omega)
                (fun h2' ↦ by
                  have heq : (⟨4 + 2, h2'⟩ : Fin (d + 1)) = ⟨6, by omega⟩ := rfl
                  rw [heq, shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp; omega))
                    (Fin.ne_of_val_ne (by dsimp; omega))]; omega)
                ?_
              have hp1 : seqPrev X ⟨4, by omega⟩ = 3 := by
                rw [seqPrev_of_pos _ (by dsimp; omega)]; exact hx3_eq3
              have hn1 : seqNext X ⟨4, by omega⟩ = 4 := by
                rw [seqNext_of_lt _ (by dsimp; omega)]; exact hx5_eq4
              have hp2 : seqPrev (shiftOne X ⟨4, by omega⟩ ⟨5, by omega⟩) ⟨5, by omega⟩ =
                  X ⟨4, by omega⟩ - 1 :=
                seqPrev_shiftOne_succ X (by dsimp; omega) (by dsimp)
              have hn2 : seqNext (shiftOne X ⟨4, by omega⟩ ⟨5, by omega⟩) ⟨5, by omega⟩ =
                  X ⟨6, by omega⟩ :=
                seqNext_shiftOne_of_lt_of_ne X (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
              rw [hp1, hn1, hp2, hn2]
              by_cases hsum : 3 + 4 < X ⟨4, by omega⟩ - 1 + X ⟨6, by omega⟩
              · exact Or.inl hsum
              · exact Or.inr ⟨by omega, by omega⟩
            · by_cases hx6_eq3 : X ⟨6, by omega⟩ = 3
              · -- `X 6 = 3`: shift `1` right `4 -> 6` (`4 < 6`) when `3 ≤ X 7`, else `X 7 = 2`
                by_cases hx7_ge3 : 3 ≤ X ⟨7, by omega⟩
                · refine claim6_shift_beat 4 6 (by omega) hB h_all2 hnot
                    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                    (by
                      have heq : (⟨4 - 1, by omega⟩ : Fin (d + 1)) = ⟨3, by omega⟩ := rfl
                      rw [heq, hx3_eq3]
                      have hmul : 9 ≤ 3 * (X ⟨4, by omega⟩ - 1) :=
                        Nat.mul_le_mul (le_rfl : 3 ≤ 3) (Nat.sub_le_sub_right hx4_ge4 1)
                      omega)
                    (by
                      have heq : (⟨4 + 1, by omega⟩ : Fin (d + 1)) = ⟨5, by omega⟩ := rfl
                      rw [heq, hx5_eq4]
                      have hmul : 12 ≤ (X ⟨4, by omega⟩ - 1) * 4 :=
                        Nat.mul_le_mul (Nat.sub_le_sub_right hx4_ge4 1) (le_rfl : 4 ≤ 4)
                      omega)
                    (fun h0 ↦ by
                      have heq : (⟨4 - 2, by omega⟩ : Fin (d + 1)) = ⟨2, by omega⟩ := rfl
                      rw [heq, h2_eq]; omega)
                    (fun h2' ↦ by
                      have heq : (⟨4 + 2, h2'⟩ : Fin (d + 1)) = ⟨6, by omega⟩ := rfl
                      rw [heq, shiftOne_apply_target X (Fin.ne_of_val_ne (by dsimp; omega)),
                        hx6_eq3]; omega)
                    ?_
                  have hp1 : seqPrev X ⟨4, by omega⟩ = 3 := by
                    rw [seqPrev_of_pos _ (by dsimp; omega)]; exact hx3_eq3
                  have hn1 : seqNext X ⟨4, by omega⟩ = 4 := by
                    rw [seqNext_of_lt _ (by dsimp; omega)]; exact hx5_eq4
                  have hp2 : seqPrev (shiftOne X ⟨4, by omega⟩ ⟨6, by omega⟩)
                      ⟨6, by omega⟩ = 4 := by
                    rw [seqPrev_shiftOne_of_pos_of_ne X
                      (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
                    have heq :
                        (⟨(⟨6, by omega⟩ : Fin (d + 1)).val - 1, by dsimp; omega⟩ : Fin (d + 1)) =
                          ⟨5, by omega⟩ := rfl
                    rw [heq, hx5_eq4]
                  have hn2 : seqNext (shiftOne X ⟨4, by omega⟩ ⟨6, by omega⟩)
                      ⟨6, by omega⟩ = X ⟨7, by omega⟩ :=
                    seqNext_shiftOne_of_lt_of_ne X
                      (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
                  rw [hp1, hn1, hp2, hn2]
                  by_cases hsum : 3 + 4 < 4 + X ⟨7, by omega⟩
                  · exact Or.inl hsum
                  · exact Or.inr ⟨by omega, by omega⟩
                · -- `X 6 = 3`, `X 7 = 2` (hence `d ≥ 9` since `X (d - 1) = 4`)
                  have hd9 : 9 ≤ d := by
                    by_contra hlt9
                    have hd8 : d = 7 ∨ d = 8 := by omega
                    rcases hd8 with rfl | rfl
                    · have : (⟨6, by omega⟩ : Fin 8) = ⟨7 - 1, by omega⟩ := rfl
                      rw [this, hdm1_eq4] at hx6_eq3; omega
                    · have : (⟨7, by omega⟩ : Fin 9) = ⟨8 - 1, by omega⟩ := rfl
                      rw [this, hdm1_eq4] at hx7_ge3; omega
                  have hx7_eq2 : X ⟨7, by omega⟩ = 2 := by
                    have := h_all2 ⟨7, by omega⟩ (by simp) (by simp; omega); omega
                  rcases claim6_lam4_tail_two_implications hd7 hB h_all2 hnot hdm1_eq4
                    (by omega) (by omega) hx7_eq2 with
                    ⟨hd10, hdm2_ge3⟩ | ⟨hd11, hdm3_2, hdm2_ge3⟩ | ⟨hd11, hdm4_2, _, hdm2_ge5⟩
                  · -- `d = 10`, `X 7 = 2`, `X 9 = 4`: shift `1` right `6 -> 8` (`6 < 8`)
                    refine claim6_shift_beat 6 8 (by omega) hB h_all2 hnot
                      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                      (by
                        have heq : (⟨6 - 1, by omega⟩ : Fin (d + 1)) = ⟨5, by omega⟩ := rfl
                        rw [heq, hx5_eq4, hx6_eq3]; decide)
                      (by
                        have heq : (⟨6 + 1, by omega⟩ : Fin (d + 1)) = ⟨7, by omega⟩ := rfl
                        rw [heq, hx6_eq3, hx7_eq2])
                      (fun h0 ↦ by
                        have heq : (⟨6 - 2, by omega⟩ : Fin (d + 1)) = ⟨4, by omega⟩ := rfl
                        rw [heq, hx6_eq3]; omega)
                      (fun h2' ↦ by
                        have heq : (⟨6 + 2, h2'⟩ : Fin (d + 1)) = ⟨8, by omega⟩ := rfl
                        rw [heq, shiftOne_apply_target X (Fin.ne_of_val_ne (by dsimp; omega)),
                          hx6_eq3]
                        have heq' : (⟨8, by omega⟩ : Fin (d + 1)) = ⟨d - 2, by omega⟩ :=
                          Fin.ext (by simp; omega)
                        rw [heq']; omega)
                      ?_
                    have hp1 : seqPrev X ⟨6, by omega⟩ = 4 := by
                      rw [seqPrev_of_pos _ (by dsimp; omega)]; exact hx5_eq4
                    have hn1 : seqNext X ⟨6, by omega⟩ = 2 := by
                      rw [seqNext_of_lt _ (by dsimp; omega)]; exact hx7_eq2
                    have hp2 : seqPrev (shiftOne X ⟨6, by omega⟩ ⟨8, by omega⟩)
                        ⟨8, by omega⟩ = 2 := by
                      rw [seqPrev_shiftOne_of_pos_of_ne X
                        (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
                      have heq :
                          (⟨(⟨8, by omega⟩ : Fin (d + 1)).val - 1, by dsimp; omega⟩ : Fin (d + 1)) =
                            ⟨7, by omega⟩ := rfl
                      rw [heq, hx7_eq2]
                    have hn2 : seqNext (shiftOne X ⟨6, by omega⟩ ⟨8, by omega⟩)
                        ⟨8, by omega⟩ = 4 := by
                      rw [seqNext_shiftOne_of_lt_of_ne X
                        (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
                      exact (Fin.ext (by simp; omega) :
                        (⟨8 + 1, _⟩ : Fin (d + 1)) = ⟨d - 1, by omega⟩) ▸ hdm1_eq4
                    rw [hp1, hn1, hp2, hn2]
                    exact Or.inr ⟨rfl, by omega⟩
                  · -- `11 ≤ d`, `X (d - 3) = 2`: shift `1` right `6 -> d - 2` (`6 < d - 2`)
                    refine claim6_shift_beat 6 (d - 2) (by omega) hB h_all2 hnot
                      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                      (by
                        have heq : (⟨6 - 1, by omega⟩ : Fin (d + 1)) = ⟨5, by omega⟩ := rfl
                        rw [heq, hx5_eq4, hx6_eq3]; decide)
                      (by
                        have heq : (⟨6 + 1, by omega⟩ : Fin (d + 1)) = ⟨7, by omega⟩ := rfl
                        rw [heq, hx6_eq3, hx7_eq2])
                      (fun h0 ↦ by
                        have heq : (⟨6 - 2, by omega⟩ : Fin (d + 1)) = ⟨4, by omega⟩ := rfl
                        rw [heq, hx6_eq3]; omega)
                      (fun h2' ↦ by
                        rw [shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp; omega))
                          (Fin.ne_of_val_ne (by dsimp; omega))]
                        have := h_all2 ⟨6 + 2, h2'⟩ (by simp) (by simp; omega)
                        rw [hx6_eq3]; omega)
                      (Or.inr ⟨?_, by omega⟩)
                    have hp1 : seqPrev X ⟨6, by omega⟩ = 4 := by
                      rw [seqPrev_of_pos _ (by dsimp; omega)]; exact hx5_eq4
                    have hn1 : seqNext X ⟨6, by omega⟩ = 2 := by
                      rw [seqNext_of_lt _ (by dsimp; omega)]; exact hx7_eq2
                    have hp2 : seqPrev (shiftOne X ⟨6, by omega⟩ ⟨d - 2, by omega⟩)
                        ⟨d - 2, by omega⟩ = 2 := by
                      rw [seqPrev_shiftOne_of_pos_of_ne X
                        (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
                      have heq :
                          (⟨(⟨d - 2, by omega⟩ : Fin (d + 1)).val - 1,
                            by dsimp; omega⟩ : Fin (d + 1)) =
                            ⟨d - 3, by omega⟩ := Fin.ext (by simp; omega)
                      rw [heq, hdm3_2]
                    have hn2 : seqNext (shiftOne X ⟨6, by omega⟩ ⟨d - 2, by omega⟩)
                        ⟨d - 2, by omega⟩ = 4 := by
                      rw [seqNext_shiftOne_of_lt_of_ne X
                        (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
                      have heq :
                          (⟨(⟨d - 2, by omega⟩ : Fin (d + 1)).val + 1,
                            by dsimp; omega⟩ : Fin (d + 1)) =
                            ⟨d - 1, by omega⟩ := Fin.ext (by simp; omega)
                      rw [heq, hdm1_eq4]
                    simp only [hp1, hn1, hp2, hn2]
                  · -- `11 ≤ d`, `X (d - 4) = 2`, `5 ≤ X (d - 2)`
                    by_cases hx4_eq4 : X ⟨4, by omega⟩ = 4
                    · -- `X 4 = 4`: shift `1` right `5 -> d - 3` (`5 < d - 3`)
                      refine claim6_shift_beat 5 (d - 3) (by omega) hB h_all2 hnot
                        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                        (by
                          have heq : (⟨5 - 1, by omega⟩ : Fin (d + 1)) = ⟨4, by omega⟩ := rfl
                          rw [heq, hx4_eq4, hx5_eq4]; decide)
                        (by
                          have heq : (⟨5 + 1, by omega⟩ : Fin (d + 1)) = ⟨6, by omega⟩ := rfl
                          rw [heq, hx5_eq4, hx6_eq3]; decide)
                        (fun h0 ↦ by
                          have heq : (⟨5 - 2, by omega⟩ : Fin (d + 1)) = ⟨3, by omega⟩ := rfl
                          rw [heq, hx3_eq3, hx5_eq4]; decide)
                        (fun h2' ↦ by
                          have heq : (⟨5 + 2, h2'⟩ : Fin (d + 1)) = ⟨7, by omega⟩ := rfl
                          rw [heq, shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp; omega))
                            (Fin.ne_of_val_ne (by dsimp; omega)), hx5_eq4, hx7_eq2]; decide)
                        ?_
                      have hp1 : seqPrev X ⟨5, by omega⟩ = 4 := by
                        rw [seqPrev_of_pos _ (by dsimp; omega)]; exact hx4_eq4
                      have hn1 : seqNext X ⟨5, by omega⟩ = 3 := by
                        rw [seqNext_of_lt _ (by dsimp; omega)]; exact hx6_eq3
                      have hp2 : seqPrev (shiftOne X ⟨5, by omega⟩ ⟨d - 3, by omega⟩)
                          ⟨d - 3, by omega⟩ = 2 := by
                        rw [seqPrev_shiftOne_of_pos_of_ne X
                          (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
                        have heq :
                            (⟨(⟨d - 3, by omega⟩ : Fin (d + 1)).val - 1,
                              by dsimp; omega⟩ : Fin (d + 1)) =
                              ⟨d - 4, by omega⟩ := Fin.ext (by simp; omega)
                        rw [heq, hdm4_2]
                      have hn2 : seqNext (shiftOne X ⟨5, by omega⟩ ⟨d - 3, by omega⟩)
                          ⟨d - 3, by omega⟩ = X ⟨d - 2, by omega⟩ :=
                        (seqNext_shiftOne_of_lt_of_ne X
                          (p := ⟨5, by omega⟩) (q := ⟨d - 3, by omega⟩)
                          (i := ⟨d - 3, by omega⟩)
                          (by simp; omega) (by simp; omega) (by simp)).trans
                            (congrArg X (Fin.ext (by simp; omega)))
                      simp only [hp1, hn1, hp2, hn2]
                      by_cases hsum : 4 + 3 < 2 + X ⟨d - 2, by omega⟩
                      · exact Or.inl hsum
                      · exact Or.inr ⟨by omega, by omega⟩
                    · -- `X 4 = 5`: shift `1` right `4 -> d - 3` (`4 < d - 3`)
                      have hx4_eq5 : X ⟨4, by omega⟩ = 5 := by omega
                      refine claim6_shift_beat 4 (d - 3) (by omega) hB h_all2 hnot
                        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                        (by
                          have heq : (⟨4 - 1, by omega⟩ : Fin (d + 1)) = ⟨3, by omega⟩ := rfl
                          rw [heq, hx3_eq3, hx4_eq5]; decide)
                        (by
                          have heq : (⟨4 + 1, by omega⟩ : Fin (d + 1)) = ⟨5, by omega⟩ := rfl
                          rw [heq, hx4_eq5, hx5_eq4]; decide)
                        (fun h0 ↦ by
                          have heq : (⟨4 - 2, by omega⟩ : Fin (d + 1)) = ⟨2, by omega⟩ := rfl
                          rw [heq, h2_eq, hx4_eq5]; decide)
                        (fun h2' ↦ by
                          have heq : (⟨4 + 2, h2'⟩ : Fin (d + 1)) = ⟨6, by omega⟩ := rfl
                          rw [heq, shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp; omega))
                            (Fin.ne_of_val_ne (by dsimp; omega)), hx4_eq5, hx6_eq3]; decide)
                        ?_
                      have hp1 : seqPrev X ⟨4, by omega⟩ = 3 := by
                        rw [seqPrev_of_pos _ (by dsimp; omega)]; exact hx3_eq3
                      have hn1 : seqNext X ⟨4, by omega⟩ = 4 := by
                        rw [seqNext_of_lt _ (by dsimp; omega)]; exact hx5_eq4
                      have hp2 : seqPrev (shiftOne X ⟨4, by omega⟩ ⟨d - 3, by omega⟩)
                          ⟨d - 3, by omega⟩ = 2 := by
                        rw [seqPrev_shiftOne_of_pos_of_ne X
                          (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
                        have heq :
                            (⟨(⟨d - 3, by omega⟩ : Fin (d + 1)).val - 1,
                              by dsimp; omega⟩ : Fin (d + 1)) =
                              ⟨d - 4, by omega⟩ := Fin.ext (by simp; omega)
                        rw [heq, hdm4_2]
                      have hn2 : seqNext (shiftOne X ⟨4, by omega⟩ ⟨d - 3, by omega⟩)
                          ⟨d - 3, by omega⟩ = X ⟨d - 2, by omega⟩ :=
                        (seqNext_shiftOne_of_lt_of_ne X
                          (p := ⟨4, by omega⟩) (q := ⟨d - 3, by omega⟩)
                          (i := ⟨d - 3, by omega⟩)
                          (by simp; omega) (by simp; omega) (by simp)).trans
                            (congrArg X (Fin.ext (by simp; omega)))
                      simp only [hp1, hn1, hp2, hn2]
                      by_cases hsum : 3 + 4 < 2 + X ⟨d - 2, by omega⟩
                      · exact Or.inl hsum
                      · exact Or.inr ⟨by omega, by omega⟩
              · -- `X 6 = 2`
                have hx6_eq2 : X ⟨6, by omega⟩ = 2 := by omega
                have hd8 : 8 ≤ d := by
                  by_contra hlt
                  have hd7' : d = 7 := by omega
                  have heq : (⟨6, by omega⟩ : Fin (d + 1)) = ⟨d - 1, by omega⟩ :=
                    Fin.ext (by simp [hd7'])
                  rw [heq, hdm1_eq4] at hx6_eq2; omega
                rcases claim6_lam4_tail_two_implications hd7 hB h_all2 hnot hdm1_eq4
                  (by omega) (by omega) hx6_eq2 with
                  ⟨hd9, hdm2_ge3⟩ | ⟨hd10, hdm3_2, hdm2_ge3⟩ | ⟨hd10, hdm4_2, _, hdm2_ge5⟩
                · -- `d = 9`, `X 6 = 2`, `3 ≤ X 7`: shift `1` right `4 -> 6` (`4 < 6`)
                  refine claim6_shift_beat 4 6 (by omega) hB h_all2 hnot
                    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                    (by
                      have heq : (⟨4 - 1, by omega⟩ : Fin (d + 1)) = ⟨3, by omega⟩ := rfl
                      rw [heq, hx3_eq3]
                      have hmul : 9 ≤ 3 * (X ⟨4, by omega⟩ - 1) :=
                        Nat.mul_le_mul (le_rfl : 3 ≤ 3) (Nat.sub_le_sub_right hx4_ge4 1)
                      omega)
                    (by
                      have heq : (⟨4 + 1, by omega⟩ : Fin (d + 1)) = ⟨5, by omega⟩ := rfl
                      rw [heq, hx5_eq4]
                      have hmul : 12 ≤ (X ⟨4, by omega⟩ - 1) * 4 :=
                        Nat.mul_le_mul (Nat.sub_le_sub_right hx4_ge4 1) (le_rfl : 4 ≤ 4)
                      omega)
                    (fun h0 ↦ by
                      have heq : (⟨4 - 2, by omega⟩ : Fin (d + 1)) = ⟨2, by omega⟩ := rfl
                      rw [heq, h2_eq]; omega)
                    (fun h2' ↦ by
                      have heq : (⟨4 + 2, h2'⟩ : Fin (d + 1)) = ⟨6, by omega⟩ := rfl
                      rw [heq, shiftOne_apply_target X (Fin.ne_of_val_ne (by dsimp; omega)),
                        hx6_eq2]; omega)
                    ?_
                  have hp1 : seqPrev X ⟨4, by omega⟩ = 3 := by
                    rw [seqPrev_of_pos _ (by dsimp; omega)]; exact hx3_eq3
                  have hn1 : seqNext X ⟨4, by omega⟩ = 4 := by
                    rw [seqNext_of_lt _ (by dsimp; omega)]; exact hx5_eq4
                  have hp2 : seqPrev (shiftOne X ⟨4, by omega⟩ ⟨6, by omega⟩)
                      ⟨6, by omega⟩ = 4 := by
                    rw [seqPrev_shiftOne_of_pos_of_ne X
                      (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
                    have heq :
                        (⟨(⟨6, by omega⟩ : Fin (d + 1)).val - 1, by dsimp; omega⟩ : Fin (d + 1)) =
                          ⟨5, by omega⟩ := rfl
                    rw [heq, hx5_eq4]
                  have hn2 : seqNext (shiftOne X ⟨4, by omega⟩ ⟨6, by omega⟩)
                      ⟨6, by omega⟩ = X ⟨d - 2, by omega⟩ := by
                    rw [seqNext_shiftOne_of_lt_of_ne X
                      (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
                    exact congrArg X (Fin.ext (by simp; omega))
                  simp only [hp1, hn1, hp2, hn2]
                  by_cases hsum : 3 + 4 < 4 + X ⟨d - 2, by omega⟩
                  · exact Or.inl hsum
                  · exact Or.inr ⟨by omega, by omega⟩
                · -- `10 ≤ d`, `X (d - 3) = 2`
                  by_cases hx4_eq4 : X ⟨4, by omega⟩ = 4
                  · -- `X 4 = 4`: shift `1` right `5 -> d - 2` (`5 < d - 2`)
                    refine claim6_shift_beat 5 (d - 2) (by omega) hB h_all2 hnot
                      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                      (by
                        have heq : (⟨5 - 1, by omega⟩ : Fin (d + 1)) = ⟨4, by omega⟩ := rfl
                        rw [heq, hx4_eq4, hx5_eq4]; decide)
                      (by
                        have heq : (⟨5 + 1, by omega⟩ : Fin (d + 1)) = ⟨6, by omega⟩ := rfl
                        rw [heq, hx5_eq4, hx6_eq2]; decide)
                      (fun h0 ↦ by
                        have heq : (⟨5 - 2, by omega⟩ : Fin (d + 1)) = ⟨3, by omega⟩ := rfl
                        rw [heq, hx3_eq3, hx5_eq4]; decide)
                      (fun h2' ↦ by
                        rw [shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp; omega))
                          (Fin.ne_of_val_ne (by dsimp; omega))]
                        have := edgeConnLayerSeq_pos (by omega) hB ⟨5 + 2, h2'⟩
                        rw [hx5_eq4]; omega)
                      (Or.inr ⟨?_, by omega⟩)
                    have hp1 : seqPrev X ⟨5, by omega⟩ = 4 := by
                      rw [seqPrev_of_pos _ (by dsimp; omega)]; exact hx4_eq4
                    have hn1 : seqNext X ⟨5, by omega⟩ = 2 := by
                      rw [seqNext_of_lt _ (by dsimp; omega)]; exact hx6_eq2
                    have hp2 : seqPrev (shiftOne X ⟨5, by omega⟩ ⟨d - 2, by omega⟩)
                        ⟨d - 2, by omega⟩ = 2 := by
                      rw [seqPrev_shiftOne_of_pos_of_ne X
                        (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
                      have heq :
                          (⟨(⟨d - 2, by omega⟩ : Fin (d + 1)).val - 1,
                            by dsimp; omega⟩ : Fin (d + 1)) =
                            ⟨d - 3, by omega⟩ := Fin.ext (by simp; omega)
                      rw [heq, hdm3_2]
                    have hn2 : seqNext (shiftOne X ⟨5, by omega⟩ ⟨d - 2, by omega⟩)
                        ⟨d - 2, by omega⟩ = 4 := by
                      rw [seqNext_shiftOne_of_lt_of_ne X
                        (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
                      have heq :
                          (⟨(⟨d - 2, by omega⟩ : Fin (d + 1)).val + 1,
                            by dsimp; omega⟩ : Fin (d + 1)) =
                            ⟨d - 1, by omega⟩ := Fin.ext (by simp; omega)
                      rw [heq, hdm1_eq4]
                    simp only [hp1, hn1, hp2, hn2]
                  · -- `X 4 = 5`: shift `1` left `5 -> 3` (`3 < 5`), `5 + 2 = 7 < 8 = 3 + 5`
                    have hx4_eq5 : X ⟨4, by omega⟩ = 5 := by omega
                    refine claim6_shift_beat 5 3 (by omega) hB h_all2 hnot
                      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                      (by
                        have heq : (⟨5 - 1, by omega⟩ : Fin (d + 1)) = ⟨4, by omega⟩ := rfl
                        rw [heq, hx4_eq5, hx5_eq4]; decide)
                      (by
                        have heq : (⟨5 + 1, by omega⟩ : Fin (d + 1)) = ⟨6, by omega⟩ := rfl
                        rw [heq, hx5_eq4, hx6_eq2]; decide)
                      (fun h0 ↦ by
                        have heq : (⟨5 - 2, by omega⟩ : Fin (d + 1)) = ⟨3, by omega⟩ := rfl
                        rw [heq, hx3_eq3, hx5_eq4]; decide)
                      (fun h2' ↦ by
                        rw [shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp; omega))
                          (Fin.ne_of_val_ne (by dsimp; omega))]
                        have := edgeConnLayerSeq_pos (by omega) hB ⟨5 + 2, h2'⟩
                        rw [hx5_eq4]; omega)
                      (Or.inl ?_)
                    have hp1 : seqPrev X ⟨5, by omega⟩ = 5 := by
                      rw [seqPrev_of_pos _ (by dsimp; omega)]; exact hx4_eq5
                    have hn1 : seqNext X ⟨5, by omega⟩ = 2 := by
                      rw [seqNext_of_lt _ (by dsimp; omega)]; exact hx6_eq2
                    have hp2 : seqPrev (shiftOne X ⟨5, by omega⟩ ⟨3, by omega⟩)
                        ⟨3, by omega⟩ = 3 := by
                      rw [seqPrev_shiftOne_of_pos_of_ne X
                        (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
                      have heq :
                          (⟨(⟨3, by omega⟩ : Fin (d + 1)).val - 1, by dsimp; omega⟩ : Fin (d + 1)) =
                            ⟨2, by omega⟩ := rfl
                      rw [heq, h2_eq]
                    have hn2 : seqNext (shiftOne X ⟨5, by omega⟩ ⟨3, by omega⟩)
                        ⟨3, by omega⟩ = 5 := by
                      rw [seqNext_shiftOne_of_lt_of_ne X
                        (by dsimp; omega) (by dsimp; omega) (by dsimp; omega), hx4_eq5]
                    simp only [hp1, hn1, hp2, hn2]; decide
                · -- `10 ≤ d`, `X (d - 4) = 2`, `5 ≤ X (d - 2)`: shift `1` right `4 -> d - 3`
                  refine claim6_shift_beat 4 (d - 3) (by omega) hB h_all2 hnot
                    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                    (by
                      have heq : (⟨4 - 1, by omega⟩ : Fin (d + 1)) = ⟨3, by omega⟩ := rfl
                      rw [heq, hx3_eq3]
                      have hmul : 9 ≤ 3 * (X ⟨4, by omega⟩ - 1) :=
                        Nat.mul_le_mul (le_rfl : 3 ≤ 3) (Nat.sub_le_sub_right hx4_ge4 1)
                      omega)
                    (by
                      have heq : (⟨4 + 1, by omega⟩ : Fin (d + 1)) = ⟨5, by omega⟩ := rfl
                      rw [heq, hx5_eq4]
                      have hmul : 12 ≤ (X ⟨4, by omega⟩ - 1) * 4 :=
                        Nat.mul_le_mul (Nat.sub_le_sub_right hx4_ge4 1) (le_rfl : 4 ≤ 4)
                      omega)
                    (fun h0 ↦ by
                      have heq : (⟨4 - 2, by omega⟩ : Fin (d + 1)) = ⟨2, by omega⟩ := rfl
                      rw [heq, h2_eq]; omega)
                    (fun h2' ↦ by
                      have heq : (⟨4 + 2, h2'⟩ : Fin (d + 1)) = ⟨6, by omega⟩ := rfl
                      rw [heq, shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp; omega))
                        (Fin.ne_of_val_ne (by dsimp; omega)), hx6_eq2]; omega)
                    ?_
                  have hp1 : seqPrev X ⟨4, by omega⟩ = 3 := by
                    rw [seqPrev_of_pos _ (by dsimp; omega)]; exact hx3_eq3
                  have hn1 : seqNext X ⟨4, by omega⟩ = 4 := by
                    rw [seqNext_of_lt _ (by dsimp; omega)]; exact hx5_eq4
                  have hp2 : seqPrev (shiftOne X ⟨4, by omega⟩ ⟨d - 3, by omega⟩)
                      ⟨d - 3, by omega⟩ = 2 := by
                    rw [seqPrev_shiftOne_of_pos_of_ne X
                      (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
                    have heq :
                        (⟨(⟨d - 3, by omega⟩ : Fin (d + 1)).val - 1,
                          by dsimp; omega⟩ : Fin (d + 1)) =
                          ⟨d - 4, by omega⟩ := Fin.ext (by simp; omega)
                    rw [heq, hdm4_2]
                  have hn2 : seqNext (shiftOne X ⟨4, by omega⟩ ⟨d - 3, by omega⟩)
                      ⟨d - 3, by omega⟩ = X ⟨d - 2, by omega⟩ :=
                    (seqNext_shiftOne_of_lt_of_ne X (p := ⟨4, by omega⟩) (q := ⟨d - 3, by omega⟩)
                      (i := ⟨d - 3, by omega⟩) (by simp; omega) (by simp; omega) (by simp)).trans
                        (congrArg X (Fin.ext (by simp; omega)))
                  rw [hp1, hn1, hp2, hn2]
                  by_cases hsum : 3 + 4 < 2 + X ⟨d - 2, by omega⟩
                  · exact Or.inl hsum
                  · exact Or.inr ⟨by omega, by omega⟩
    · -- `5 ≤ s`: `X 3 = X 4 = 3`: shift `1` right from `3` to `s` (`3 < s`)
      have hx3_eq3 : X ⟨3, by omega⟩ = 3 := by
        have h3_le : X ⟨3, by omega⟩ ≤ X ⟨s - 1, by omega⟩ := by
          have hind : ∀ (m : ℕ) (_hm3 : 3 ≤ m) (hms : m ≤ s - 1),
              X ⟨3, by omega⟩ ≤ X ⟨m, by omega⟩ := by
            intro m
            induction m with
            | zero => intro h3; omega
            | succ m ihm =>
              intro h3 hms
              by_cases hm3 : m + 1 = 3
              · have : (⟨m + 1, by omega⟩ : Fin (d + 1)) = ⟨3, by omega⟩ := Fin.ext hm3
                rw [this]
              · have := ihm (by omega) (by omega)
                have := hs_mon m (by omega) (by omega)
                omega
          exact hind (s - 1) (by omega) le_rfl
        omega
      have hx4_eq3 : X ⟨4, by omega⟩ = 3 := by
        have h34 := hs_mon 3 (by omega) (by omega)
        have heq34 : (⟨3 + 1, by omega⟩ : Fin (d + 1)) = ⟨4, by omega⟩ := rfl
        rw [heq34] at h34
        have h4_le : X ⟨4, by omega⟩ ≤ X ⟨s - 1, by omega⟩ := by
          have hind : ∀ (m : ℕ) (_hm4 : 4 ≤ m) (hms : m ≤ s - 1),
              X ⟨4, by omega⟩ ≤ X ⟨m, by omega⟩ := by
            intro m
            induction m with
            | zero => intro h4; omega
            | succ m ihm =>
              intro h4 hms
              by_cases hm4 : m + 1 = 4
              · have : (⟨m + 1, by omega⟩ : Fin (d + 1)) = ⟨4, by omega⟩ := Fin.ext hm4
                rw [this]
              · have := ihm (by omega) (by omega)
                have := hs_mon m (by omega) (by omega)
                omega
          exact hind (s - 1) (by omega) le_rfl
        omega
      refine claim6_shift_beat 3 s (by omega) hB h_all2 hnot
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by
          have heq : (⟨3 - 1, by omega⟩ : Fin (d + 1)) = ⟨2, by omega⟩ := rfl
          rw [heq, h2_eq, hx3_eq3]; decide)
        (by
          have heq : (⟨3 + 1, by omega⟩ : Fin (d + 1)) = ⟨4, by omega⟩ := rfl
          rw [heq, hx3_eq3, hx4_eq3]; decide)
        (fun h0 ↦ by
          have heq : (⟨3 - 2, by omega⟩ : Fin (d + 1)) = ⟨1, by omega⟩ := rfl
          rw [heq, h1_eq]; omega)
        (fun h2' ↦ by
          by_cases hs5' : s = 5
          · have heq : (⟨3 + 2, h2'⟩ : Fin (d + 1)) = ⟨s, by omega⟩ := Fin.ext (by simp [hs5'])
            rw [heq, shiftOne_apply_target X (Fin.ne_of_val_ne (by dsimp; omega))]; omega
          · rw [shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp; omega))
              (Fin.ne_of_val_ne (by dsimp; omega))]
            have := h_all2 ⟨3 + 2, h2'⟩ (by simp) (by simp; omega); omega)
        ?_
      have hp1 : seqPrev X ⟨3, by omega⟩ = 3 := by
        rw [seqPrev_of_pos _ (by dsimp; omega)]; exact h2_eq
      have hn1 : seqNext X ⟨3, by omega⟩ = 3 := by
        rw [seqNext_of_lt _ (by dsimp; omega)]; exact hx4_eq3
      have hp2 : seqPrev (shiftOne X ⟨3, by omega⟩ ⟨s, by omega⟩) ⟨s, by omega⟩ =
          X ⟨s - 1, by omega⟩ :=
        seqPrev_shiftOne_of_pos_of_ne X (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
      have hn2 : seqNext (shiftOne X ⟨3, by omega⟩ ⟨s, by omega⟩) ⟨s, by omega⟩ =
          X ⟨s + 1, by omega⟩ :=
        seqNext_shiftOne_of_lt_of_ne X (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
      rw [hp1, hn1, hp2, hn2]
      by_cases hsum : 3 + 3 < X ⟨s - 1, by omega⟩ + X ⟨s + 1, by omega⟩
      · exact Or.inl hsum
      · exact Or.inr ⟨by omega, by omega⟩
  · -- `4 ≤ X (s - 1) ≤ X s - 1`, so `5 ≤ X s` and `3 ≤ X (s + 1)`
    have hxsm1_ge4 : 4 ≤ X ⟨s - 1, by omega⟩ := by omega
    have hxs_ge5 : 5 ≤ X ⟨s, by omega⟩ := by omega
    have hxs2_ge1 := edgeConnLayerSeq_pos (by omega) hB ⟨s + 2, by omega⟩
    have hxs1_ge3 : 3 ≤ X ⟨s + 1, by omega⟩ := by
      by_contra hlt2
      have hxs1_eq2 : X ⟨s + 1, by omega⟩ = 2 := by omega
      have hsd3 : s ≤ d - 3 := by
        by_contra hgt
        have hsd2' : s = d - 2 := by omega
        have : (⟨s + 1, by omega⟩ : Fin (d + 1)) = ⟨d - 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [this, hdm1_eq4] at hxs1_eq2; omega
      have hxs2_ge2 := h_all2 ⟨s + 2, by omega⟩ (by simp) (by simp; omega)
      omega
    by_cases hs4' : s = 4
    · subst hs4'
      set x3 := X ⟨3, by omega⟩
      set x4 := X ⟨4, by omega⟩
      set x5 := X ⟨5, by omega⟩
      set x6 := X ⟨6, by omega⟩
      have ha3 : 4 ≤ x3 := hxsm1_ge4
      have ha34 : x3 ≤ x4 - 1 := hxsm1_le
      have ha45 : x5 < x4 := hs_drop
      have ha5 : 3 ≤ x5 := hxs1_ge3
      have ha6 : 2 ≤ x6 := h_all2 ⟨6, by omega⟩ (by simp) (by simp; omega)
      have hstep' : ¬ (x3 + x5 ≤ (x4 - 1) + x6) := hstep
      by_cases hx6_ge3 : 3 ≤ x6
      · -- `3 ≤ x6`: shift `1` right `3 -> 5` (`3 < 5`), `3 + x4 ≤ x4 + x6`
        refine claim6_shift_beat 3 5 (by omega) hB h_all2 hnot
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by
            have heq : (⟨3 - 1, by omega⟩ : Fin (d + 1)) = ⟨2, by omega⟩ := rfl
            rw [heq, h2_eq]
            have hmul : 9 ≤ 3 * (x3 - 1) :=
              Nat.mul_le_mul (le_rfl : 3 ≤ 3) (show 3 ≤ x3 - 1 by omega)
            omega)
          (by
            have heq : (⟨3 + 1, by omega⟩ : Fin (d + 1)) = ⟨4, by omega⟩ := rfl
            rw [heq]
            change 4 ≤ (x3 - 1) * x4
            have hmul : 15 ≤ (x3 - 1) * x4 :=
              Nat.mul_le_mul (show 3 ≤ x3 - 1 by omega) (show 5 ≤ x4 by omega)
            omega)
          (fun h0 ↦ by
            have heq : (⟨3 - 2, by omega⟩ : Fin (d + 1)) = ⟨1, by omega⟩ := rfl
            rw [heq, h1_eq]; omega)
          (fun h2' ↦ by
            have heq : (⟨3 + 2, h2'⟩ : Fin (d + 1)) = ⟨5, by omega⟩ := rfl
            rw [heq, shiftOne_apply_target X (Fin.ne_of_val_ne (by dsimp; omega))]; omega)
          ?_
        have hp1 : seqPrev X ⟨3, by omega⟩ = 3 := by
          rw [seqPrev_of_pos _ (by dsimp; omega)]; exact h2_eq
        have hn1 : seqNext X ⟨3, by omega⟩ = x4 := seqNext_of_lt _ (by dsimp; omega)
        have hp2 : seqPrev (shiftOne X ⟨3, by omega⟩ ⟨5, by omega⟩) ⟨5, by omega⟩ = x4 :=
          seqPrev_shiftOne_of_pos_of_ne X (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
        have hn2 : seqNext (shiftOne X ⟨3, by omega⟩ ⟨5, by omega⟩) ⟨5, by omega⟩ = x6 :=
          seqNext_shiftOne_of_lt_of_ne X (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
        erw [hp1, hn1, hp2, hn2]
        by_cases hsum : 3 + x4 < x4 + x6
        · exact Or.inl hsum
        · exact Or.inr ⟨by omega, by omega⟩
      · -- `x6 = 2`: `x4 + 2 ≤ x3 + x5`
        have hx6_eq2 : x6 = 2 := by omega
        by_cases h43 : x3 + x5 < 3 + (x4 - 1)
        · -- `x3 + x5 < 3 + (x4 - 1)`: shift `1` left `4 -> 3` (`3 < 4`)
          refine claim6_shift_beat 4 3 (by omega) hB h_all2 hnot
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by
              have heq : (⟨4 - 1, by omega⟩ : Fin (d + 1)) = ⟨3, by omega⟩ := rfl
              rw [heq]
              change 4 ≤ x3 * (x4 - 1)
              have hmul : 16 ≤ x3 * (x4 - 1) :=
                Nat.mul_le_mul (show 4 ≤ x3 by omega) (show 4 ≤ x4 - 1 by omega)
              omega)
            (by
              have heq : (⟨4 + 1, by omega⟩ : Fin (d + 1)) = ⟨5, by omega⟩ := rfl
              rw [heq]
              change 4 ≤ (x4 - 1) * x5
              have hmul : 12 ≤ (x4 - 1) * x5 :=
                Nat.mul_le_mul (show 4 ≤ x4 - 1 by omega) (show 3 ≤ x5 by omega)
              omega)
            (fun h0 ↦ by
              have heq : (⟨4 - 2, by omega⟩ : Fin (d + 1)) = ⟨2, by omega⟩ := rfl
              rw [heq, h2_eq]; omega)
            (fun h2' ↦ by
              rw [shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp; omega))
                (Fin.ne_of_val_ne (by dsimp; omega))]
              change 4 ≤ (x4 - 1) + x6; omega)
            (Or.inl ?_)
          have hp1 : seqPrev X ⟨4, by omega⟩ = x3 := seqPrev_of_pos _ (by dsimp; omega)
          have hn1 : seqNext X ⟨4, by omega⟩ = x5 := seqNext_of_lt _ (by dsimp; omega)
          have hp2 : seqPrev (shiftOne X ⟨4, by omega⟩ ⟨3, by omega⟩) ⟨3, by omega⟩ = 3 := by
            rw [seqPrev_shiftOne_of_pos_of_ne X
              (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
            have heq : (⟨(⟨3, by omega⟩ : Fin (d + 1)).val - 1, by dsimp; omega⟩ : Fin (d + 1)) =
                ⟨2, by omega⟩ := rfl
            rw [heq, h2_eq]
          have hn2 : seqNext (shiftOne X ⟨4, by omega⟩ ⟨3, by omega⟩) ⟨3, by omega⟩ =
              x4 - 1 :=
            seqNext_shiftOne_pred X (by dsimp; omega) (by dsimp)
          exact (congrArg₂ (· + ·) hp1 hn1).trans_lt
            (h43.trans_eq (congrArg₂ (· + ·) hp2.symm hn2.symm))
        · -- `x3 + x5 = x4 + 2`
          by_cases hx5_eq3 : x5 = 3
          · -- `x5 = 3`: shift `1` left `4 -> 2` (`2 < 4`), `x3 + 3 < 4 + x3`
            refine claim6_shift_beat 4 2 (by omega) hB h_all2 hnot
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by
                have heq : (⟨4 - 1, by omega⟩ : Fin (d + 1)) = ⟨3, by omega⟩ := rfl
                rw [heq]
                change 4 ≤ x3 * (x4 - 1)
                have hmul : 16 ≤ x3 * (x4 - 1) :=
                  Nat.mul_le_mul (show 4 ≤ x3 by omega) (show 4 ≤ x4 - 1 by omega)
                omega)
              (by
                have heq : (⟨4 + 1, by omega⟩ : Fin (d + 1)) = ⟨5, by omega⟩ := rfl
                rw [heq]
                change 4 ≤ (x4 - 1) * x5
                have hmul : 12 ≤ (x4 - 1) * x5 :=
                  Nat.mul_le_mul (show 4 ≤ x4 - 1 by omega) (show 3 ≤ x5 by omega)
                omega)
              (fun h0 ↦ by
                have heq : (⟨4 - 2, by omega⟩ : Fin (d + 1)) = ⟨2, by omega⟩ := rfl
                rw [heq, h2_eq]; omega)
              (fun h2' ↦ by
                rw [shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp; omega))
                  (Fin.ne_of_val_ne (by dsimp; omega))]
                change 4 ≤ (x4 - 1) + x6; omega)
              (Or.inl ?_)
            have hp1 : seqPrev X ⟨4, by omega⟩ = x3 := seqPrev_of_pos _ (by dsimp; omega)
            have hn1 : seqNext X ⟨4, by omega⟩ = x5 := seqNext_of_lt _ (by dsimp; omega)
            have hp2 : seqPrev (shiftOne X ⟨4, by omega⟩ ⟨2, by omega⟩) ⟨2, by omega⟩ = 4 := by
              rw [seqPrev_shiftOne_of_pos_of_ne X
                (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
              have heq : (⟨(⟨2, by omega⟩ : Fin (d + 1)).val - 1, by dsimp; omega⟩ : Fin (d + 1)) =
                  ⟨1, by omega⟩ := rfl
              rw [heq, h1_eq]
            have hn2 : seqNext (shiftOne X ⟨4, by omega⟩ ⟨2, by omega⟩) ⟨2, by omega⟩ = x3 :=
              seqNext_shiftOne_of_lt_of_ne X (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
            erw [hp1, hn1, hp2, hn2]; omega
          · -- `4 ≤ x5`, `x6 = 2`: shift `1` left `5 -> 3` (`3 < 5`), `x4 + 2 < 3 + x4`
            refine claim6_shift_beat 5 3 (by omega) hB h_all2 hnot
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by
                have heq : (⟨5 - 1, by omega⟩ : Fin (d + 1)) = ⟨4, by omega⟩ := rfl
                rw [heq]
                change 4 ≤ x4 * (x5 - 1)
                have hmul : 15 ≤ x4 * (x5 - 1) :=
                  Nat.mul_le_mul (show 5 ≤ x4 by omega) (show 3 ≤ x5 - 1 by omega)
                omega)
              (by
                have heq : (⟨5 + 1, by omega⟩ : Fin (d + 1)) = ⟨6, by omega⟩ := rfl
                rw [heq]
                change 4 ≤ (x5 - 1) * x6
                have hmul : 6 ≤ (x5 - 1) * x6 :=
                  Nat.mul_le_mul (show 3 ≤ x5 - 1 by omega) (show 2 ≤ x6 by omega)
                omega)
              (fun h0 ↦ by
                have heq : (⟨5 - 2, by omega⟩ : Fin (d + 1)) = ⟨3, by omega⟩ := rfl
                rw [heq]
                change 4 ≤ x3 + (x5 - 1); omega)
              (fun h2' ↦ by
                rw [shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp; omega))
                  (Fin.ne_of_val_ne (by dsimp; omega))]
                have := edgeConnLayerSeq_pos (by omega) hB ⟨5 + 2, h2'⟩
                change 4 ≤ (x5 - 1) + X ⟨5 + 2, h2'⟩; omega)
              (Or.inl ?_)
            have hp1 : seqPrev X ⟨5, by omega⟩ = x4 := seqPrev_of_pos _ (by dsimp; omega)
            have hn1 : seqNext X ⟨5, by omega⟩ = x6 := seqNext_of_lt _ (by dsimp; omega)
            have hp2 : seqPrev (shiftOne X ⟨5, by omega⟩ ⟨3, by omega⟩) ⟨3, by omega⟩ = 3 := by
              rw [seqPrev_shiftOne_of_pos_of_ne X
                (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
              have heq : (⟨(⟨3, by omega⟩ : Fin (d + 1)).val - 1, by dsimp; omega⟩ : Fin (d + 1)) =
                  ⟨2, by omega⟩ := rfl
              rw [heq, h2_eq]
            have hn2 : seqNext (shiftOne X ⟨5, by omega⟩ ⟨3, by omega⟩) ⟨3, by omega⟩ = x4 :=
              seqNext_shiftOne_of_lt_of_ne X (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
            erw [hp1, hn1, hp2, hn2]; omega
    · -- `5 ≤ s` and `3 ≤ X (s + 1)`
      have hs5 : 5 ≤ s := by omega
      have hx4_ge3 : 3 ≤ X ⟨4, by omega⟩ := hs_ge3 4 (by omega) (by omega)
      by_cases h3s : 3 + X ⟨4, by omega⟩ ≤ X ⟨s - 1, by omega⟩ + X ⟨s + 1, by omega⟩
      · refine claim6_shift_beat 3 s (by omega) hB h_all2 hnot
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by
            have heq : (⟨3 - 1, by omega⟩ : Fin (d + 1)) = ⟨2, by omega⟩ := rfl
            rw [heq, h2_eq]
            have hmul : 6 ≤ 3 * (X ⟨3, by omega⟩ - 1) :=
              Nat.mul_le_mul (le_rfl : 3 ≤ 3) (show 2 ≤ X ⟨3, by omega⟩ - 1 by omega)
            omega)
          (by
            have heq : (⟨3 + 1, by omega⟩ : Fin (d + 1)) = ⟨4, by omega⟩ := rfl
            rw [heq]
            have hmul : 6 ≤ (X ⟨3, by omega⟩ - 1) * X ⟨4, by omega⟩ :=
              Nat.mul_le_mul (show 2 ≤ X ⟨3, by omega⟩ - 1 by omega) hx4_ge3
            omega)
          (fun h0 ↦ by
            have heq : (⟨3 - 2, by omega⟩ : Fin (d + 1)) = ⟨1, by omega⟩ := rfl
            rw [heq, h1_eq]; omega)
          (fun h2' ↦ by
            by_cases hs5' : s = 5
            · have heq : (⟨3 + 2, h2'⟩ : Fin (d + 1)) = ⟨s, by omega⟩ := Fin.ext (by simp [hs5'])
              rw [heq, shiftOne_apply_target X (Fin.ne_of_val_ne (by dsimp; omega))]; omega
            · rw [shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp; omega))
                (Fin.ne_of_val_ne (by dsimp; omega))]
              have := h_all2 ⟨3 + 2, h2'⟩ (by simp) (by simp; omega); omega)
          ?_
        have hp1 : seqPrev X ⟨3, by omega⟩ = 3 := by
          rw [seqPrev_of_pos _ (by dsimp; omega)]; exact h2_eq
        have hn1 : seqNext X ⟨3, by omega⟩ = X ⟨4, by omega⟩ := seqNext_of_lt _ (by dsimp; omega)
        have hp2 : seqPrev (shiftOne X ⟨3, by omega⟩ ⟨s, by omega⟩) ⟨s, by omega⟩ =
            X ⟨s - 1, by omega⟩ :=
          seqPrev_shiftOne_of_pos_of_ne X (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
        have hn2 : seqNext (shiftOne X ⟨3, by omega⟩ ⟨s, by omega⟩) ⟨s, by omega⟩ =
            X ⟨s + 1, by omega⟩ :=
          seqNext_shiftOne_of_lt_of_ne X (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
        rw [hp1, hn1, hp2, hn2]
        by_cases hsum : 3 + X ⟨4, by omega⟩ < X ⟨s - 1, by omega⟩ + X ⟨s + 1, by omega⟩
        · exact Or.inl hsum
        · exact Or.inr ⟨by omega, by omega⟩
      · -- `X 4 = X (s - 1) ≥ 4` and `X (s + 1) = 3`
        have hx4_le_sm1 : X ⟨4, by omega⟩ ≤ X ⟨s - 1, by omega⟩ := by
          have hind : ∀ (m : ℕ) (hm4 : 4 ≤ m) (hms : m ≤ s - 1),
              X ⟨4, by omega⟩ ≤ X ⟨m, by omega⟩ := by
            intro m
            induction m with
            | zero => intro h4; omega
            | succ m ihm =>
              intro h4 hms
              by_cases hm4 : m + 1 = 4
              · have : (⟨m + 1, by omega⟩ : Fin (d + 1)) = ⟨4, by omega⟩ := Fin.ext hm4
                rw [this]
              · have := ihm (by omega) (by omega)
                have := hs_mon m (by omega) (by omega)
                omega
          exact hind (s - 1) (by omega) le_rfl
        have hx4_eq_sm1 : X ⟨4, by omega⟩ = X ⟨s - 1, by omega⟩ := by omega
        have hxs1_eq3 : X ⟨s + 1, by omega⟩ = 3 := by omega
        omega

end Papers.arxiv_2509_01825
