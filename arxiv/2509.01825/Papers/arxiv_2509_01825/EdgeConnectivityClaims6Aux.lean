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

public import Papers.arxiv_2509_01825.EdgeConnectivityClaims6
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Structural Claim 6 Auxiliary Right-Shift Helpers (`\lambda = 4`, `d \ge 7`)

This module isolates the tail-lifting and plateau right-shift helpers for Claim 6 of `Lemma 4.6`
in Mafunda (`arXiv:2509.01825`, Section 5) when `\lambda = 4` and `d ≥ 7`.

## Main declarations

- `Papers.arxiv_2509_01825.claim6_lam4_tail_eq2_beat`: eliminates `X j = 2` for `j ≤ d - 2`
  when `X (j - 1) = 3`, `X (j - 2) = 4`, and `X (d - 1) = 4`.
- `Papers.arxiv_2509_01825.claim6_lam4_plateau_beat`: eliminates interior plateaus of height
  `≥ 4` with `X (t - 1) ≤ X s - 1` and `X (s - 1) + X (s + 1) > (X s - 1) + X (s + 2)`.

## Source correspondence

- Section 5 (`\label{lem4.6}`, Claim 6, `\lambda = 4` case).
-/

@[expose] public section

namespace Papers.arxiv_2509_01825

open SimpleGraph Finset

/-- Helper for Claim 6 (`\lambda = 4`, `d ≥ 7`): if `4 ≤ j ≤ d - 2` has `X (j - 2) = 4`,
`X (j - 1) = 3`, `X j = 2`, and `X (d - 1) = 4`, shifting `1` right from `j - 1` beats `X`. -/
lemma claim6_lam4_tail_eq2_beat {n d j : ℕ} (hd7 : 7 ≤ d)
    {X : Fin (d + 1) → ℕ} (hB : EdgeConnLayerSeq n d 4 X)
    (h_all2 : ∀ k : Fin (d + 1), 0 < k.val → k.val < d → 2 ≤ X k)
    (hnot : ∀ Y, EdgeConnLayerSeq n d 4 Y →
      (∀ k : Fin (d + 1), 0 < k.val → k.val < d → 2 ≤ Y k) → ¬ SeqBeats Y X)
    (hdm1_eq4 : X ⟨d - 1, by omega⟩ = 4)
    (hj4 : 4 ≤ j) (hjd2 : j ≤ d - 2)
    (hjm2_eq4 : X ⟨j - 2, by omega⟩ = 4)
    (hjm1_eq3 : X ⟨j - 1, by omega⟩ = 3)
    (hxj_eq2 : X ⟨j, by omega⟩ = 2) : False := by
  have hex_q : ∃ (q : ℕ) (hjq : j ≤ q) (hqd : q ≤ d - 2),
      (∀ (m : ℕ) (hjm : j ≤ m) (hmq : m ≤ q), X ⟨m, by omega⟩ = 2) ∧
      3 ≤ X ⟨q + 1, by omega⟩ := by
    have hup : ∀ (rem k : ℕ) (hrem : d - 2 - k = rem) (hjk : j ≤ k) (hkd : k ≤ d - 2),
        (∀ (m : ℕ) (hjm : j ≤ m) (hmk : m ≤ k), X ⟨m, by omega⟩ = 2) →
        ∃ (q : ℕ) (hjq : j ≤ q) (hqd : q ≤ d - 2),
          (∀ (m : ℕ) (hjm : j ≤ m) (hmq : m ≤ q), X ⟨m, by omega⟩ = 2) ∧
          3 ≤ X ⟨q + 1, by omega⟩ := by
      intro rem
      induction rem with
      | zero =>
        intro k hrem hjk hkd hall2
        have hkd' : k = d - 2 := by omega
        have hk1_ge3 : 3 ≤ X ⟨k + 1, by omega⟩ := by
          have : (⟨k + 1, by omega⟩ : Fin (d + 1)) = ⟨d - 1, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [this, hdm1_eq4]; decide
        exact ⟨k, hjk, hkd, hall2, hk1_ge3⟩
      | succ rem ih =>
        intro k hrem hjk hkd hall2
        by_cases hk1_ge3 : 3 ≤ X ⟨k + 1, by omega⟩
        · exact ⟨k, hjk, hkd, hall2, hk1_ge3⟩
        · have hxk1_eq2 : X ⟨k + 1, by omega⟩ = 2 := by
            have := h_all2 ⟨k + 1, by omega⟩ (by simp) (by simp; omega); omega
          refine ih (k + 1) (by omega) (by omega) (by omega) fun m hjm hmk ↦ ?_
          by_cases hmk' : m = k + 1
          · subst hmk'; exact hxk1_eq2
          · exact hall2 m hjm (by omega)
    exact hup (d - 2 - j) j rfl le_rfl hjd2 fun m hjm hmj ↦ by
      have hmj' : m = j := by omega
      subst hmj'; exact hxj_eq2
  obtain ⟨q, hjq, hqd, hq_all2, hq1_ge3⟩ := hex_q
  by_cases hqc3 : q + 4 ≤ d
  · have hc3 := claim3_prop (by omega) (Or.inr rfl) hB h_all2 hnot (i := ⟨q, by omega⟩) hqc3
      (hq_all2 q hjq le_rfl) hq1_ge3
    dsimp only [Fin.val_mk] at hc3
    have hq4_eq_d : q + 4 = d := by
      by_contra hne_d
      have := edgeConnLayerSeq_pos (by omega) hB ⟨q + 4, by omega⟩
      have := hc3.2.2.2; omega
    have hdm4_eq2 : X ⟨d - 4, by omega⟩ = 2 := by
      have : (⟨d - 4, by omega⟩ : Fin (d + 1)) = ⟨q, by omega⟩ := Fin.ext (by simp; omega)
      rw [this]; exact hq_all2 q hjq le_rfl
    have hdm3_ge3 : 3 ≤ X ⟨d - 3, by omega⟩ := by
      have : (⟨d - 3, by omega⟩ : Fin (d + 1)) = ⟨q + 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [this]; exact hq1_ge3
    have hdm2_ge5 : 5 ≤ X ⟨d - 2, by omega⟩ := by
      have : (⟨d - 2, by omega⟩ : Fin (d + 1)) = ⟨q + 2, by omega⟩ := Fin.ext (by simp; omega)
      rw [this]; have := hc3.1; omega
    -- Shift `1` right from `j - 1` (`= 3`) to `d - 3` (`≥ 3`) (`j - 1 < d - 3`)
    refine claim6_shift_beat (j - 1) (d - 3) (by omega) hB h_all2 hnot
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by
        have heq : (⟨j - 1 - 1, by omega⟩ : Fin (d + 1)) = ⟨j - 2, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [heq, hjm2_eq4, hjm1_eq3]; decide)
      (by
        have heq : (⟨j - 1 + 1, by omega⟩ : Fin (d + 1)) = ⟨j, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [heq, hxj_eq2, hjm1_eq3])
      (fun h0 ↦ by
        have := h_all2 ⟨j - 1 - 2, by omega⟩ (by simp; omega) (by simp; omega); omega)
      (fun h2' ↦ by
        by_cases hjd3 : j - 1 + 2 = d - 3
        · have heq : (⟨j - 1 + 2, h2'⟩ : Fin (d + 1)) = ⟨d - 3, by omega⟩ :=
            Fin.ext (by simp [hjd3])
          rw [heq, shiftOne_apply_target X (Fin.ne_of_val_ne (by dsimp; omega))]; omega
        · rw [shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp; omega))
            (Fin.ne_of_val_ne (by dsimp; omega))]
          have := h_all2 ⟨j - 1 + 2, h2'⟩ (by simp) (by simp; omega); omega)
      (Or.inl ?_)
    have hp1 : seqPrev X ⟨j - 1, by omega⟩ = 4 := by
      rw [seqPrev_of_pos _ (by dsimp; omega)]
      have heq : (⟨j - 1 - 1, by omega⟩ : Fin (d + 1)) = ⟨j - 2, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [heq, hjm2_eq4]
    have hn1 : seqNext X ⟨j - 1, by omega⟩ = 2 := by
      rw [seqNext_of_lt _ (by dsimp; omega)]
      have heq : (⟨j - 1 + 1, by omega⟩ : Fin (d + 1)) = ⟨j, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [heq, hxj_eq2]
    have hp2 : seqPrev (shiftOne X ⟨j - 1, by omega⟩ ⟨d - 3, by omega⟩) ⟨d - 3, by omega⟩ = 2 := by
      rw [seqPrev_shiftOne_of_pos_of_ne X (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
      have heq :
          (⟨(⟨d - 3, by omega⟩ : Fin (d + 1)).val - 1, by dsimp; omega⟩ : Fin (d + 1)) =
            ⟨d - 4, by omega⟩ := Fin.ext (by simp; omega)
      rw [heq, hdm4_eq2]
    have hn2 : seqNext (shiftOne X ⟨j - 1, by omega⟩ ⟨d - 3, by omega⟩) ⟨d - 3, by omega⟩ =
        X ⟨d - 2, by omega⟩ :=
      (seqNext_shiftOne_of_lt_of_ne X (p := ⟨j - 1, by omega⟩) (q := ⟨d - 3, by omega⟩)
        (i := ⟨d - 3, by omega⟩) (by simp; omega) (by simp; omega) (by simp)).trans
          (congrArg X (Fin.ext (by simp; omega)))
    rw [hp1, hn1, hp2, hn2]; omega
  · -- `q ∈ {d - 3, d - 2}`
    by_cases hjd3 : j ≤ d - 3
    · -- `j ≤ d - 3 ≤ q`: `X (d - 3) = 2`, shift `1` right from `j - 1` (`= 3`) to `d - 2`
      have hdm3_eq2 : X ⟨d - 3, by omega⟩ = 2 := hq_all2 (d - 3) (by omega) (by omega)
      have hdm2_ge2 : 2 ≤ X ⟨d - 2, by omega⟩ :=
        h_all2 ⟨d - 2, by omega⟩ (by simp; omega) (by simp; omega)
      refine claim6_shift_beat (j - 1) (d - 2) (by omega) hB h_all2 hnot
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by
          have heq : (⟨j - 1 - 1, by omega⟩ : Fin (d + 1)) = ⟨j - 2, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [heq, hjm2_eq4, hjm1_eq3]; decide)
        (by
          have heq : (⟨j - 1 + 1, by omega⟩ : Fin (d + 1)) = ⟨j, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [heq, hxj_eq2, hjm1_eq3])
        (fun h0 ↦ by
          have := h_all2 ⟨j - 1 - 2, by omega⟩ (by simp; omega) (by simp; omega); omega)
        (fun h2' ↦ by
          by_cases hjd2' : j - 1 + 2 = d - 2
          · have heq : (⟨j - 1 + 2, h2'⟩ : Fin (d + 1)) = ⟨d - 2, by omega⟩ :=
              Fin.ext (by simp [hjd2'])
            rw [heq, shiftOne_apply_target X (Fin.ne_of_val_ne (by dsimp; omega))]; omega
          · rw [shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp; omega))
              (Fin.ne_of_val_ne (by dsimp; omega))]
            have := h_all2 ⟨j - 1 + 2, h2'⟩ (by simp) (by simp; omega); omega)
        (Or.inr ⟨?_, by omega⟩)
      have hp1 : seqPrev X ⟨j - 1, by omega⟩ = 4 := by
        rw [seqPrev_of_pos _ (by dsimp; omega)]
        have heq : (⟨j - 1 - 1, by omega⟩ : Fin (d + 1)) = ⟨j - 2, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [heq, hjm2_eq4]
      have hn1 : seqNext X ⟨j - 1, by omega⟩ = 2 := by
        rw [seqNext_of_lt _ (by dsimp; omega)]
        have heq : (⟨j - 1 + 1, by omega⟩ : Fin (d + 1)) = ⟨j, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [heq, hxj_eq2]
      have hp2 : seqPrev (shiftOne X ⟨j - 1, by omega⟩ ⟨d - 2, by omega⟩) ⟨d - 2, by omega⟩ =
          2 := by
        rw [seqPrev_shiftOne_of_pos_of_ne X (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
        have heq :
            (⟨(⟨d - 2, by omega⟩ : Fin (d + 1)).val - 1, by dsimp; omega⟩ : Fin (d + 1)) =
              ⟨d - 3, by omega⟩ := Fin.ext (by simp; omega)
        rw [heq, hdm3_eq2]
      have hn2 : seqNext (shiftOne X ⟨j - 1, by omega⟩ ⟨d - 2, by omega⟩) ⟨d - 2, by omega⟩ =
          4 := by
        rw [seqNext_shiftOne_of_lt_of_ne X (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
        have heq :
            (⟨(⟨d - 2, by omega⟩ : Fin (d + 1)).val + 1, by dsimp; omega⟩ : Fin (d + 1)) =
              ⟨d - 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [heq, hdm1_eq4]
      rw [hp1, hn1, hp2, hn2]
    · -- `j = d - 2`: `X (d - 4) = 4`, `X (d - 3) = 3`, `X (d - 2) = 2`, `X (d - 1) = 4`;
      -- shift `1` right from `d - 3` (`= 3`) to `d - 2` (`= 2`)
      have hjd2_eq : j = d - 2 := by omega
      have hdm4_eq4 : X ⟨d - 4, by omega⟩ = 4 := by
        have heq : (⟨d - 4, by omega⟩ : Fin (d + 1)) = ⟨j - 2, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [heq]; exact hjm2_eq4
      have hdm3_eq3 : X ⟨d - 3, by omega⟩ = 3 := by
        have heq : (⟨d - 3, by omega⟩ : Fin (d + 1)) = ⟨j - 1, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [heq]; exact hjm1_eq3
      have hdm2_eq2 : X ⟨d - 2, by omega⟩ = 2 := by
        have heq : (⟨d - 2, by omega⟩ : Fin (d + 1)) = ⟨j, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [heq]; exact hxj_eq2
      refine claim6_shift_beat (d - 3) (d - 2) (by omega) hB h_all2 hnot
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by
          have heq : (⟨d - 3 - 1, by omega⟩ : Fin (d + 1)) = ⟨d - 4, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [heq, hdm4_eq4, hdm3_eq3]; decide)
        (by
          have heq : (⟨d - 3 + 1, by omega⟩ : Fin (d + 1)) = ⟨d - 2, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [heq, hdm2_eq2, hdm3_eq3])
        (fun h0 ↦ by
          have := h_all2 ⟨d - 3 - 2, by omega⟩ (by simp; omega) (by simp; omega); omega)
        (fun h2' ↦ by
          have heq : (⟨d - 3 + 2, h2'⟩ : Fin (d + 1)) = ⟨d - 1, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [heq, shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp; omega))
            (Fin.ne_of_val_ne (by dsimp; omega)), hdm1_eq4]; omega)
        (Or.inr ⟨?_, by omega⟩)
      have hp1 : seqPrev X ⟨d - 3, by omega⟩ = 4 := by
        rw [seqPrev_of_pos _ (by dsimp; omega)]
        have heq : (⟨d - 3 - 1, by omega⟩ : Fin (d + 1)) = ⟨d - 4, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [heq, hdm4_eq4]
      have hn1 : seqNext X ⟨d - 3, by omega⟩ = 2 := by
        rw [seqNext_of_lt _ (by dsimp; omega)]
        have heq : (⟨d - 3 + 1, by omega⟩ : Fin (d + 1)) = ⟨d - 2, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [heq, hdm2_eq2]
      have hp2 : seqPrev (shiftOne X ⟨d - 3, by omega⟩ ⟨d - 2, by omega⟩) ⟨d - 2, by omega⟩ =
          2 := by
        rw [seqPrev_shiftOne_succ X (by dsimp; omega) (by dsimp; omega), hdm3_eq3]
      have hn2 : seqNext (shiftOne X ⟨d - 3, by omega⟩ ⟨d - 2, by omega⟩) ⟨d - 2, by omega⟩ =
          4 := by
        rw [seqNext_shiftOne_of_lt_of_ne X (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
        have heq :
            (⟨(⟨d - 2, by omega⟩ : Fin (d + 1)).val + 1, by dsimp; omega⟩ : Fin (d + 1)) =
              ⟨d - 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [heq, hdm1_eq4]
      rw [hp1, hn1, hp2, hn2]

/-- Helper for `claim6_lam4_x3_eq2` when `X (s - 1) = X s ≥ 4` and a plateau
`X t = X (t + 1) = ... = X s` (`3 ≤ t ≤ s - 1`, `X (t - 1) ≤ X s - 1`) fails the forward
step `X (s - 1) + X (s + 1) ≤ (X s - 1) + X (s + 2)`. -/
lemma claim6_lam4_plateau_beat {n d s t : ℕ} (hd7 : 7 ≤ d)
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
    (ht3 : 3 ≤ t) (hts : t ≤ s - 1)
    (hall_xs : ∀ (j : ℕ) (_hjt : t ≤ j) (hjs : j ≤ s), X ⟨j, by omega⟩ = X ⟨s, by omega⟩)
    (hxtm1_le : X ⟨t - 1, by omega⟩ ≤ X ⟨s, by omega⟩ - 1) : False := by
  by_cases hbal2 : X ⟨t - 1, by omega⟩ ≤ X ⟨s + 2, by omega⟩
  · have hxt_eq : X ⟨t, by omega⟩ = X ⟨s, by omega⟩ := hall_xs t le_rfl (by omega)
    have hxt1_eq : X ⟨t + 1, by omega⟩ = X ⟨s, by omega⟩ :=
      hall_xs (t + 1) (by omega) (by omega)
    have hxtm1_ge2 : 2 ≤ X ⟨t - 1, by omega⟩ :=
      h_all2 ⟨t - 1, by omega⟩ (by simp; omega) (by simp; omega)
    refine claim6_shift_beat t (s + 1) (by omega) hB h_all2 hnot
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by
        have hmul : 6 ≤ X ⟨t - 1, by omega⟩ * (X ⟨t, by omega⟩ - 1) :=
          Nat.mul_le_mul hxtm1_ge2 (show 3 ≤ X ⟨t, by omega⟩ - 1 by omega)
        omega)
      (by
        have hmul : 12 ≤ (X ⟨t, by omega⟩ - 1) * X ⟨t + 1, by omega⟩ :=
          Nat.mul_le_mul (show 3 ≤ X ⟨t, by omega⟩ - 1 by omega) (show 4 ≤ X ⟨t + 1,
            by omega⟩ by omega)
        omega)
      (fun h0 ↦ by have := edgeConnLayerSeq_pos (by omega) hB ⟨t - 2, by omega⟩; omega)
      (fun h2' ↦ by
        by_cases hts1' : t + 2 = s + 1
        · have heq : (⟨t + 2, h2'⟩ : Fin (d + 1)) = ⟨s + 1, by omega⟩ :=
            Fin.ext (by simp [hts1'])
          rw [heq, shiftOne_apply_target X (Fin.ne_of_val_ne (by dsimp; omega))]; omega
        · rw [shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp; omega))
            (Fin.ne_of_val_ne (by dsimp; omega))]
          have := h_all2 ⟨t + 2, h2'⟩ (by simp) (by simp; omega); omega)
      ?_
    have hp1 : seqPrev X ⟨t, by omega⟩ = X ⟨t - 1, by omega⟩ := seqPrev_of_pos _ (by dsimp; omega)
    have hn1 : seqNext X ⟨t, by omega⟩ = X ⟨t + 1, by omega⟩ := seqNext_of_lt _ (by dsimp; omega)
    have hp2 : seqPrev (shiftOne X ⟨t, by omega⟩ ⟨s + 1, by omega⟩) ⟨s + 1, by omega⟩ =
        X ⟨s, by omega⟩ :=
      seqPrev_shiftOne_of_pos_of_ne X (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    have hn2 : seqNext (shiftOne X ⟨t, by omega⟩ ⟨s + 1, by omega⟩) ⟨s + 1, by omega⟩ =
        X ⟨s + 2, by omega⟩ :=
      seqNext_shiftOne_of_lt_of_ne X (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    rw [hp1, hn1, hp2, hn2]
    by_cases hsum : X ⟨t - 1, by omega⟩ + X ⟨t + 1, by omega⟩ <
        X ⟨s, by omega⟩ + X ⟨s + 2, by omega⟩
    · exact Or.inl hsum
    · exact Or.inr ⟨by omega, by omega⟩
  · have hxtm1_ge3 : 3 ≤ X ⟨t - 1, by omega⟩ := by
      by_cases ht3' : t = 3
      · have heq2 : (⟨t - 1, by omega⟩ : Fin (d + 1)) = ⟨2, by omega⟩ :=
          Fin.ext (by simp [ht3'])
        rw [heq2, h2_eq]
      · exact hs_ge3 (t - 1) (by omega) (by omega)
    by_cases hxtm1_ge4 : 4 ≤ X ⟨t - 1, by omega⟩
    · have ht4 : 4 ≤ t := by
        by_contra hlt
        have ht3' : t = 3 := by omega
        have heq2 : (⟨t - 1, by omega⟩ : Fin (d + 1)) = ⟨2, by omega⟩ :=
          Fin.ext (by simp [ht3'])
        rw [heq2, h2_eq] at hxtm1_ge4; omega
      have hxt_eq : X ⟨t, by omega⟩ = X ⟨s, by omega⟩ := hall_xs t le_rfl (by omega)
      have hxtm2_le : X ⟨t - 2, by omega⟩ ≤ X ⟨t - 1, by omega⟩ := by
        by_cases ht4' : t = 4
        · have heq2 : (⟨t - 2, by omega⟩ : Fin (d + 1)) = ⟨2, by omega⟩ :=
            Fin.ext (by simp [ht4'])
          rw [heq2, h2_eq]; omega
        · have := hs_mon (t - 2) (by omega) (by omega)
          have heq : (⟨t - 2 + 1, by omega⟩ : Fin (d + 1)) = ⟨t - 1, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [heq] at this; exact this
      by_cases hts1 : t + 1 ≤ s - 1
      · -- `t + 2 ≤ s`, so `X (t + 2) = X s = X t > X (t - 2)`: shift `1` right `t - 1 -> t + 1`
        have hxt2_eq : X ⟨t + 2, by omega⟩ = X ⟨s, by omega⟩ :=
          hall_xs (t + 2) (by omega) (by omega)
        refine claim6_shift_beat (t - 1) (t + 1) (by omega) hB h_all2 hnot
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by
            have heq : (⟨t - 1 - 1, by omega⟩ : Fin (d + 1)) = ⟨t - 2, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [heq]
            have htm2_ge2 := h_all2 ⟨t - 2, by omega⟩ (by simp; omega) (by simp; omega)
            have hmul : 6 ≤ X ⟨t - 2, by omega⟩ * (X ⟨t - 1, by omega⟩ - 1) :=
              Nat.mul_le_mul htm2_ge2 (show 3 ≤ X ⟨t - 1, by omega⟩ - 1 by omega)
            omega)
          (by
            have heq : (⟨t - 1 + 1, by omega⟩ : Fin (d + 1)) = ⟨t, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [heq]
            have hmul : 12 ≤ (X ⟨t - 1, by omega⟩ - 1) * X ⟨t, by omega⟩ :=
              Nat.mul_le_mul (show 3 ≤ X ⟨t - 1, by omega⟩ - 1 by omega)
                (show 4 ≤ X ⟨t, by omega⟩ by omega)
            omega)
          (fun h0 ↦ by have := edgeConnLayerSeq_pos (by omega) hB ⟨t - 1 - 2, by omega⟩; omega)
          (fun h2' ↦ by
            have heq : (⟨t - 1 + 2, h2'⟩ : Fin (d + 1)) = ⟨t + 1, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [heq, shiftOne_apply_target X (Fin.ne_of_val_ne (by dsimp; omega))]
            have hxt1_ge2 := h_all2 ⟨t + 1, by omega⟩ (by simp) (by simp; omega)
            omega)
          (Or.inl ?_)
        have hp1 : seqPrev X ⟨t - 1, by omega⟩ = X ⟨t - 2, by omega⟩ := by
          rw [seqPrev_of_pos _ (by dsimp; omega)]
          exact congrArg X (Fin.ext (by simp; omega))
        have hn1 : seqNext X ⟨t - 1, by omega⟩ = X ⟨t, by omega⟩ := by
          rw [seqNext_of_lt _ (by dsimp; omega)]
          exact congrArg X (Fin.ext (by simp; omega))
        have hp2 : seqPrev (shiftOne X ⟨t - 1, by omega⟩ ⟨t + 1, by omega⟩) ⟨t + 1, by omega⟩ =
            X ⟨t, by omega⟩ :=
          seqPrev_shiftOne_of_pos_of_ne X (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
        have hn2 : seqNext (shiftOne X ⟨t - 1, by omega⟩ ⟨t + 1, by omega⟩) ⟨t + 1, by omega⟩ =
            X ⟨t + 2, by omega⟩ :=
          seqNext_shiftOne_of_lt_of_ne X (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
        rw [hp1, hn1, hp2, hn2]; omega
      · -- `t = s - 1`: if `s = 5`, `X 3 = X 4 = X 5 ≥ 5` (`3 -> 4`); if `6 ≤ s`, `3 -> s + 1`
        have hts_eq : t = s - 1 := by omega
        have hxsm1_eq : X ⟨s - 1, by omega⟩ = X ⟨s, by omega⟩ := by
          have heq : (⟨s - 1, by omega⟩ : Fin (d + 1)) = ⟨t, by omega⟩ := Fin.ext hts_eq.symm
          rw [heq, hxt_eq]
        have hxsm2_le : X ⟨s - 2, by omega⟩ ≤ X ⟨s, by omega⟩ - 1 := by
          have heq : (⟨s - 2, by omega⟩ : Fin (d + 1)) = ⟨t - 1, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [heq]; exact hxtm1_le
        by_cases hs5' : s = 5
        · -- `s = 5`, `t = 4`, `X 3 = X (t - 1) ≥ 4`, `X 4 = X 5 ≥ 5`: shift `1` right `3 -> 4`!
          have hx3_ge4 : 4 ≤ X ⟨3, by omega⟩ := by
            have heq3 : (⟨3, by omega⟩ : Fin (d + 1)) = ⟨t - 1, by omega⟩ :=
              Fin.ext (by simp [hs5', hts_eq])
            rw [heq3]; exact hxtm1_ge4
          have hx4_ge5 : 5 ≤ X ⟨4, by omega⟩ := by
            have heq4 : (⟨4, by omega⟩ : Fin (d + 1)) = ⟨s - 1, by omega⟩ :=
              Fin.ext (by simp [hs5'])
            rw [heq4, hxsm1_eq]; omega
          have hx5_ge5 : 5 ≤ X ⟨5, by omega⟩ := by
            have heq5 : (⟨5, by omega⟩ : Fin (d + 1)) = ⟨s, by omega⟩ := Fin.ext hs5'.symm
            rw [heq5]; omega
          refine claim6_shift_beat 3 4 (by omega) hB h_all2 hnot
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by
              have heq : (⟨3 - 1, by omega⟩ : Fin (d + 1)) = ⟨2, by omega⟩ := rfl
              rw [heq, h2_eq]
              have hmul : 9 ≤ 3 * (X ⟨3, by omega⟩ - 1) :=
                Nat.mul_le_mul (le_rfl : 3 ≤ 3) (show 3 ≤ X ⟨3, by omega⟩ - 1 by omega)
              omega)
            (by
              have heq : (⟨3 + 1, by omega⟩ : Fin (d + 1)) = ⟨4, by omega⟩ := rfl
              rw [heq]
              have hmul : 15 ≤ (X ⟨3, by omega⟩ - 1) * X ⟨4, by omega⟩ :=
                Nat.mul_le_mul (show 3 ≤ X ⟨3, by omega⟩ - 1 by omega)
                  (show 5 ≤ X ⟨4, by omega⟩ by omega)
              omega)
            (fun h0 ↦ by
              have heq : (⟨3 - 2, by omega⟩ : Fin (d + 1)) = ⟨1, by omega⟩ := rfl
              rw [heq, h1_eq]; omega)
            (fun h2' ↦ by
              rw [shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp; omega))
                (Fin.ne_of_val_ne (by dsimp; omega))]
              have := h_all2 ⟨3 + 2, h2'⟩ (by simp) (by simp; omega); omega)
            ?_
          have hp1 : seqPrev X ⟨3, by omega⟩ = 3 := by
            rw [seqPrev_of_pos _ (by dsimp; omega)]; exact h2_eq
          have hn1 : seqNext X ⟨3, by omega⟩ = X ⟨s, by omega⟩ := by
            rw [seqNext_of_lt _ (by dsimp; omega)]
            have heq : (⟨3 + 1, by omega⟩ : Fin (d + 1)) = ⟨s - 1, by omega⟩ :=
              Fin.ext (by simp [hs5'])
            rw [heq, hxsm1_eq]
          have hp2 : seqPrev (shiftOne X ⟨3, by omega⟩ ⟨4, by omega⟩) ⟨4, by omega⟩ =
              X ⟨3, by omega⟩ - 1 :=
            seqPrev_shiftOne_succ X (by dsimp; omega) (by dsimp)
          have hn2 : seqNext (shiftOne X ⟨3, by omega⟩ ⟨4, by omega⟩) ⟨4, by omega⟩ =
              X ⟨s, by omega⟩ := by
            rw [seqNext_shiftOne_of_lt_of_ne X
              (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
            have heq : (⟨4 + 1, by omega⟩ : Fin (d + 1)) = ⟨s, by omega⟩ :=
              Fin.ext (by simp [hs5'])
            rw [heq]
          rw [hp1, hn1, hp2, hn2]
          by_cases hx3_eq4 : X ⟨3, by omega⟩ = 4
          · exact Or.inr ⟨by rw [hx3_eq4], by omega⟩
          · exact Or.inl (Nat.add_lt_add_right (by omega) _)
        · -- `6 ≤ s`, so `4 ≤ s - 2` and `X 4 ≤ X (s - 2) ≤ X s - 1`:
          -- if `s + 2 = d`, `X (s + 1) = 4` and `3 -> s` (`3 + X 4 < X s + 4`); else `3 -> s + 1`!
          have hx3_ge3 : 3 ≤ X ⟨3, by omega⟩ := hs_ge3 3 (by omega) (by omega)
          have hx4_ge3 : 3 ≤ X ⟨4, by omega⟩ := hs_ge3 4 (by omega) (by omega)
          have hx4_le : X ⟨4, by omega⟩ ≤ X ⟨s - 2, by omega⟩ := by
            have hind : ∀ (m : ℕ) (hm4 : 4 ≤ m) (hms : m ≤ s - 2),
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
            exact hind (s - 2) (by omega) le_rfl
          have hx5_ge3 : 3 ≤ X ⟨5, by omega⟩ := hs_ge3 5 (by omega) (by omega)
          by_cases hsd' : s + 2 = d
          · have hxs1_eq4 : X ⟨s + 1, by omega⟩ = 4 := by
              have heq : (⟨s + 1, by omega⟩ : Fin (d + 1)) = ⟨d - 1, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [heq, hdm1_eq4]
            refine claim6_shift_beat 3 s (by omega) hB h_all2 hnot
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
                  Nat.mul_le_mul (show 2 ≤ X ⟨3, by omega⟩ - 1 by omega)
                    (show 3 ≤ X ⟨4, by omega⟩ by omega)
                omega)
              (fun h0 ↦ by
                have heq : (⟨3 - 2, by omega⟩ : Fin (d + 1)) = ⟨1, by omega⟩ := rfl
                rw [heq, h1_eq]; omega)
              (fun h2' ↦ by
                rw [shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp; omega))
                  (Fin.ne_of_val_ne (by dsimp; omega))]
                have := h_all2 ⟨3 + 2, h2'⟩ (by simp) (by simp; omega); omega)
              (Or.inl ?_)
            have hp1 : seqPrev X ⟨3, by omega⟩ = 3 := by
              rw [seqPrev_of_pos _ (by dsimp; omega)]; exact h2_eq
            have hn1 : seqNext X ⟨3, by omega⟩ = X ⟨4, by omega⟩ :=
              seqNext_of_lt _ (by dsimp; omega)
            have hp2 : seqPrev (shiftOne X ⟨3, by omega⟩ ⟨s, by omega⟩) ⟨s, by omega⟩ =
                X ⟨s, by omega⟩ := by
              rw [seqPrev_shiftOne_of_pos_of_ne X
                (by dsimp; omega) (by dsimp; omega) (by dsimp; omega), hxsm1_eq]
            have hn2 : seqNext (shiftOne X ⟨3, by omega⟩ ⟨s, by omega⟩) ⟨s, by omega⟩ = 4 := by
              rw [seqNext_shiftOne_of_lt_of_ne X
                (by dsimp; omega) (by dsimp; omega) (by dsimp; omega), hxs1_eq4]
            rw [hp1, hn1, hp2, hn2]; omega
          · have hxs2_ge2 : 2 ≤ X ⟨s + 2, by omega⟩ :=
              h_all2 ⟨s + 2, by omega⟩ (by simp) (by simp; omega)
            refine claim6_shift_beat 3 (s + 1) (by omega) hB h_all2 hnot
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
                  Nat.mul_le_mul (show 2 ≤ X ⟨3, by omega⟩ - 1 by omega)
                    (show 3 ≤ X ⟨4, by omega⟩ by omega)
                omega)
              (fun h0 ↦ by
                have heq : (⟨3 - 2, by omega⟩ : Fin (d + 1)) = ⟨1, by omega⟩ := rfl
                rw [heq, h1_eq]; omega)
              (fun h2' ↦ by
                rw [shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp; omega))
                  (Fin.ne_of_val_ne (by dsimp; omega))]
                have := h_all2 ⟨3 + 2, h2'⟩ (by simp) (by simp; omega); omega)
              ?_
            have hp1 : seqPrev X ⟨3, by omega⟩ = 3 := by
              rw [seqPrev_of_pos _ (by dsimp; omega)]; exact h2_eq
            have hn1 : seqNext X ⟨3, by omega⟩ = X ⟨4, by omega⟩ :=
              seqNext_of_lt _ (by dsimp; omega)
            have hp2 : seqPrev (shiftOne X ⟨3, by omega⟩ ⟨s + 1, by omega⟩) ⟨s + 1, by omega⟩ =
                X ⟨s, by omega⟩ :=
              seqPrev_shiftOne_of_pos_of_ne X (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
            have hn2 : seqNext (shiftOne X ⟨3, by omega⟩ ⟨s + 1, by omega⟩) ⟨s + 1, by omega⟩ =
                X ⟨s + 2, by omega⟩ :=
              seqNext_shiftOne_of_lt_of_ne X (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
            rw [hp1, hn1, hp2, hn2]
            by_cases hsum : 3 + X ⟨4, by omega⟩ < X ⟨s, by omega⟩ + X ⟨s + 2, by omega⟩
            · exact Or.inl hsum
            · exact Or.inr ⟨by omega, by omega⟩
    · -- `X (t - 1) = 3`
      have hxtm1_eq3 : X ⟨t - 1, by omega⟩ = 3 := by omega
      by_cases ht3' : t = 3
      · have hx3_eq : X ⟨3, by omega⟩ = X ⟨s, by omega⟩ := hall_xs 3 (by omega) (by omega)
        have hx4_eq : X ⟨4, by omega⟩ = X ⟨s, by omega⟩ := hall_xs 4 (by omega) (by omega)
        by_cases hxs_ge5 : 5 ≤ X ⟨s, by omega⟩
        · by_cases hx5_ge4 : 4 ≤ X ⟨5, by omega⟩
          · -- Shift `1` right from `3` to `4` (`3 < 4`): `3 + X 4 ≤ (X 3 - 1) + X 5`!
            refine claim6_shift_beat 3 4 (by omega) hB h_all2 hnot
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by
                have heq : (⟨3 - 1, by omega⟩ : Fin (d + 1)) = ⟨2, by omega⟩ := rfl
                rw [heq, h2_eq]
                have hmul : 12 ≤ 3 * (X ⟨3, by omega⟩ - 1) :=
                  Nat.mul_le_mul (le_rfl : 3 ≤ 3) (show 4 ≤ X ⟨3, by omega⟩ - 1 by omega)
                omega)
              (by
                have heq : (⟨3 + 1, by omega⟩ : Fin (d + 1)) = ⟨4, by omega⟩ := rfl
                rw [heq]
                have hmul : 20 ≤ (X ⟨3, by omega⟩ - 1) * X ⟨4, by omega⟩ :=
                  Nat.mul_le_mul (show 4 ≤ X ⟨3, by omega⟩ - 1 by omega)
                    (show 5 ≤ X ⟨4, by omega⟩ by omega)
                omega)
              (fun h0 ↦ by
                have heq : (⟨3 - 2, by omega⟩ : Fin (d + 1)) = ⟨1, by omega⟩ := rfl
                rw [heq, h1_eq]; omega)
              (fun h2' ↦ by
                rw [shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp; omega))
                  (Fin.ne_of_val_ne (by dsimp; omega))]
                have := h_all2 ⟨3 + 2, h2'⟩ (by simp) (by simp; omega); omega)
              ?_
            have hp1 : seqPrev X ⟨3, by omega⟩ = 3 := by
              rw [seqPrev_of_pos _ (by dsimp; omega)]; exact h2_eq
            have hn1 : seqNext X ⟨3, by omega⟩ = X ⟨4, by omega⟩ :=
              seqNext_of_lt _ (by dsimp; omega)
            have hp2 : seqPrev (shiftOne X ⟨3, by omega⟩ ⟨4, by omega⟩) ⟨4, by omega⟩ =
                X ⟨3, by omega⟩ - 1 :=
              seqPrev_shiftOne_succ X (by dsimp; omega) (by dsimp)
            have hn2 : seqNext (shiftOne X ⟨3, by omega⟩ ⟨4, by omega⟩) ⟨4, by omega⟩ =
                X ⟨5, by omega⟩ :=
              seqNext_shiftOne_of_lt_of_ne X (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
            rw [hp1, hn1, hp2, hn2]
            by_cases hsum : 3 + X ⟨4, by omega⟩ < X ⟨3, by omega⟩ - 1 + X ⟨5, by omega⟩
            · exact Or.inl hsum
            · exact Or.inr ⟨by omega, by omega⟩
          · -- `X 5 ≤ 3`, so `s = 4` (since `5 ≤ s` gives `X 5 = X s ≥ 5`),
            -- `X 3 = X 4 ≥ 5`, `X 6 ≥ 2`:
            -- shift `1` left from `4` to `2`: `X 3 + X 5 ≤ X 4 + 3 < 4 + X 3`!
            have hs4_eq : s = 4 := by
              by_contra hne4
              have := hall_xs 5 (by omega) (by omega)
              omega
            have hx5_ge2 : 2 ≤ X ⟨5, by omega⟩ :=
              h_all2 ⟨5, by omega⟩ (by simp) (by simp; omega)
            have hx6_ge2 : 2 ≤ X ⟨6, by omega⟩ :=
              h_all2 ⟨6, by omega⟩ (by simp) (by simp; omega)
            refine claim6_shift_beat 4 2 (by omega) hB h_all2 hnot
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by
                have heq : (⟨4 - 1, by omega⟩ : Fin (d + 1)) = ⟨3, by omega⟩ := rfl
                rw [heq]
                have hmul : 20 ≤ X ⟨3, by omega⟩ * (X ⟨4, by omega⟩ - 1) :=
                  Nat.mul_le_mul (show 5 ≤ X ⟨3, by omega⟩ by omega)
                    (show 4 ≤ X ⟨4, by omega⟩ - 1 by omega)
                omega)
              (by
                have heq : (⟨4 + 1, by omega⟩ : Fin (d + 1)) = ⟨5, by omega⟩ := rfl
                rw [heq]
                have hmul : 8 ≤ (X ⟨4, by omega⟩ - 1) * X ⟨5, by omega⟩ :=
                  Nat.mul_le_mul (show 4 ≤ X ⟨4, by omega⟩ - 1 by omega)
                    (show 2 ≤ X ⟨5, by omega⟩ by omega)
                omega)
              (fun h0 ↦ by
                have heq : (⟨4 - 2, by omega⟩ : Fin (d + 1)) = ⟨2, by omega⟩ := rfl
                rw [heq, h2_eq]; omega)
              (fun h2' ↦ by
                rw [shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp; omega))
                  (Fin.ne_of_val_ne (by dsimp; omega))]
                have := h_all2 ⟨4 + 2, h2'⟩ (by simp) (by simp; omega); omega)
              (Or.inl ?_)
            have hp1 : seqPrev X ⟨4, by omega⟩ = X ⟨3, by omega⟩ :=
              seqPrev_of_pos _ (by dsimp; omega)
            have hn1 : seqNext X ⟨4, by omega⟩ = X ⟨5, by omega⟩ :=
              seqNext_of_lt _ (by dsimp; omega)
            have hp2 : seqPrev (shiftOne X ⟨4, by omega⟩ ⟨2, by omega⟩) ⟨2, by omega⟩ = 4 := by
              rw [seqPrev_shiftOne_of_pos_of_ne X
                (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
              exact h1_eq
            have hn2 : seqNext (shiftOne X ⟨4, by omega⟩ ⟨2, by omega⟩) ⟨2, by omega⟩ =
                X ⟨3, by omega⟩ :=
              seqNext_shiftOne_of_lt_of_ne X (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
            rw [hp1, hn1, hp2, hn2]; omega
        · -- `X s = 4`, so `X (s - 1) = 4`, `X (s + 1) ∈ {2, 3}`
          have hxs_eq4 : X ⟨s, by omega⟩ = 4 := by omega
          have hxsm1_eq4 : X ⟨s - 1, by omega⟩ = 4 := by
            rw [hall_xs (s - 1) (by omega) (by omega), hxs_eq4]
          have hxs2_ge2 : 2 ≤ X ⟨s + 2, by omega⟩ := by
            by_cases hsd' : s + 2 = d
            · exfalso
              have heq : (⟨s + 1, by omega⟩ : Fin (d + 1)) = ⟨d - 1, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              have h4' : X ⟨s + 1, by omega⟩ = 4 := by rw [heq, hdm1_eq4]
              have hlt : X ⟨s + 1, by omega⟩ < 4 := by rw [← hxs_eq4]; exact hs_drop
              omega
            · exact h_all2 ⟨s + 2, by omega⟩ (by simp) (by simp; omega)
          by_cases hxs1_eq2 : X ⟨s + 1, by omega⟩ = 2
          · by_cases hs4' : s = 4
            · -- `s = 4`, `X 3 = 4, X 4 = 4, X 5 = 2`: shift `1` left `4 -> 2` (`4 + 2 < 4 + 4`)!
              have hx3_eq4 : X ⟨3, by omega⟩ = 4 := by rw [hx3_eq, hxs_eq4]
              have hx4_eq4 : X ⟨4, by omega⟩ = 4 := by rw [hx4_eq, hxs_eq4]
              have hx5_eq2 : X ⟨5, by omega⟩ = 2 := by
                have heq : (⟨5, by omega⟩ : Fin (d + 1)) = ⟨s + 1, by omega⟩ :=
                  Fin.ext (by simp [hs4'])
                rw [heq, hxs1_eq2]
              refine claim6_shift_beat 4 2 (by omega) hB h_all2 hnot
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (by rw [hx3_eq4, hx4_eq4]; decide)
                (by rw [hx5_eq2, hx4_eq4]; decide)
                (fun h0 ↦ by
                  have heq : (⟨4 - 2, by omega⟩ : Fin (d + 1)) = ⟨2, by omega⟩ := rfl
                  rw [heq, h2_eq, hx4_eq4]; decide)
                (fun h2' ↦ by
                  rw [shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp; omega))
                    (Fin.ne_of_val_ne (by dsimp; omega))]
                  have := edgeConnLayerSeq_pos (by omega) hB ⟨4 + 2, h2'⟩; omega)
                (Or.inl ?_)
              have hp1 : seqPrev X ⟨4, by omega⟩ = 4 := by
                rw [seqPrev_of_pos _ (by dsimp; omega)]; exact hx3_eq4
              have hn1 : seqNext X ⟨4, by omega⟩ = 2 := by
                rw [seqNext_of_lt _ (by dsimp; omega)]; exact hx5_eq2
              have hp2 : seqPrev (shiftOne X ⟨4, by omega⟩ ⟨2, by omega⟩) ⟨2, by omega⟩ = 4 := by
                rw [seqPrev_shiftOne_of_pos_of_ne X (by dsimp; omega) (by dsimp; omega)
                  (by dsimp; omega)]
                exact h1_eq
              have hn2 : seqNext (shiftOne X ⟨4, by omega⟩ ⟨2, by omega⟩) ⟨2, by omega⟩ = 4 := by
                rw [seqNext_shiftOne_of_lt_of_ne X (by dsimp; omega) (by dsimp; omega)
                  (by dsimp; omega)]
                exact hx3_eq4
              rw [hp1, hn1, hp2, hn2]; decide
            · -- `5 ≤ s`, `X 3 = 4, X 4 = 4, X (s - 1) = 4, X s = 4, X (s + 1) = 2`: `s -> 3`!
              refine claim6_shift_beat s 3 (by omega) hB h_all2 hnot
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (by rw [hxsm1_eq4, hxs_eq4]; decide)
                (by rw [hxs1_eq2, hxs_eq4]; decide)
                (fun h0 ↦ by have := edgeConnLayerSeq_pos (by omega) hB ⟨s - 2, by omega⟩; omega)
                (fun h2' ↦ by
                  rw [shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp; omega))
                    (Fin.ne_of_val_ne (by dsimp; omega))]
                  have := edgeConnLayerSeq_pos (by omega) hB ⟨s + 2, h2'⟩; omega)
                (Or.inl ?_)
              have hp1 : seqPrev X ⟨s, by omega⟩ = 4 := by
                rw [seqPrev_of_pos _ (by dsimp; omega)]; exact hxsm1_eq4
              have hn1 : seqNext X ⟨s, by omega⟩ = 2 := by
                rw [seqNext_of_lt _ (by dsimp; omega)]; exact hxs1_eq2
              have hp2 : seqPrev (shiftOne X ⟨s, by omega⟩ ⟨3, by omega⟩) ⟨3, by omega⟩ = 3 := by
                rw [seqPrev_shiftOne_of_pos_of_ne X (by dsimp; omega) (by dsimp; omega)
                  (by dsimp; omega)]
                exact h2_eq
              have hn2 : seqNext (shiftOne X ⟨s, by omega⟩ ⟨3, by omega⟩) ⟨3, by omega⟩ = 4 := by
                rw [seqNext_shiftOne_of_lt_of_ne X (by dsimp; omega) (by dsimp; omega)
                  (by dsimp; omega)]
                rw [hx4_eq, hxs_eq4]
              rw [hp1, hn1, hp2, hn2]; decide
          · have hxs1_lt4 : X ⟨s + 1, by omega⟩ < 4 := by rw [← hxs_eq4]; exact hs_drop
            have hxs1_eq3 : X ⟨s + 1, by omega⟩ = 3 :=
              le_antisymm (Nat.lt_succ_iff.mp hxs1_lt4)
                (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hxs1_ge2 (Ne.symm hxs1_eq2)))
            by_cases hxs2_eq2 : X ⟨s + 2, by omega⟩ = 2
            · have hsd4 : s + 2 ≤ d - 2 := by
                by_contra hgt
                by_cases hsd1 : s + 2 = d - 1
                · have heq : (⟨s + 2, by omega⟩ : Fin (d + 1)) = ⟨d - 1, by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [heq, hdm1_eq4] at hxs2_eq2; omega
                · have hlast : (⟨s + 2, by omega⟩ : Fin (d + 1)) = Fin.last d :=
                    Fin.ext (by dsimp; omega)
                  rw [hlast, hB.b6] at hxs2_eq2; omega
              exact claim6_lam4_tail_eq2_beat hd7 hB h_all2 hnot hdm1_eq4 (by omega) hsd4
                (by
                  have heq : (⟨s + 2 - 2, by omega⟩ : Fin (d + 1)) = ⟨s, by omega⟩ :=
                    Fin.ext (by simp)
                  rw [heq, hxs_eq4])
                (by
                  have heq : (⟨s + 2 - 1, by omega⟩ : Fin (d + 1)) = ⟨s + 1, by omega⟩ :=
                    Fin.ext (by simp)
                  rw [heq, hxs1_eq3])
                hxs2_eq2
            · have hxs2_ge3 : 3 ≤ X ⟨s + 2, by omega⟩ := by omega
              refine claim6_shift_beat s (s + 1) (by omega) hB h_all2 hnot
                (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (by rw [hxsm1_eq4, hxs_eq4]; decide)
                (by rw [hxs1_eq3, hxs_eq4]; decide)
                (fun h0 ↦ by have := edgeConnLayerSeq_pos (by omega) hB ⟨s - 2, by omega⟩; omega)
                (fun h2' ↦ by omega)
                ?_
              have hp1 : seqPrev X ⟨s, by omega⟩ = 4 := by
                rw [seqPrev_of_pos _ (by dsimp; omega)]; exact hxsm1_eq4
              have hn1 : seqNext X ⟨s, by omega⟩ = 3 := by
                rw [seqNext_of_lt _ (by dsimp; omega)]; exact hxs1_eq3
              have hp2 : seqPrev (shiftOne X ⟨s, by omega⟩ ⟨s + 1, by omega⟩)
                  ⟨s + 1, by omega⟩ = 3 := by
                rw [seqPrev_shiftOne_succ X (by dsimp; omega) (by dsimp), hxs_eq4]
              have hn2 : seqNext (shiftOne X ⟨s, by omega⟩ ⟨s + 1, by omega⟩)
                  ⟨s + 1, by omega⟩ = X ⟨s + 2, by omega⟩ :=
                seqNext_shiftOne_of_lt_of_ne X (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
              rw [hp1, hn1, hp2, hn2]
              by_cases hsum : 4 + 3 < 3 + X ⟨s + 2, by omega⟩
              · exact Or.inl hsum
              · exact Or.inr ⟨by omega, by omega⟩
      · -- `4 ≤ t ≤ s - 1`, `X 3 = 3`
        have ht4 : 4 ≤ t := by omega
        have hx3_ge3 : 3 ≤ X ⟨3, by omega⟩ := hs_ge3 3 (by omega) (by omega)
        have hx5_ge3 : 3 ≤ X ⟨5, by omega⟩ := hs_ge3 5 (by omega) (by omega)
        have hxsm1_eq : X ⟨s - 1, by omega⟩ = X ⟨s, by omega⟩ :=
          hall_xs (s - 1) (by omega) (by omega)
        by_cases h_use_3s : X ⟨4, by omega⟩ ≤ X ⟨s, by omega⟩ ∧
            (X ⟨4, by omega⟩ = 3 ∨ 3 ≤ X ⟨s + 1, by omega⟩)
        · -- Shift `1` right from `3` to `s` (`3 < s`): `3 + X 4 ≤ X (s - 1) + X (s + 1)`!
          obtain ⟨h4s, h4or⟩ := h_use_3s
          have hx4_ge3 : 3 ≤ X ⟨4, by omega⟩ := hs_ge3 4 (by omega) (by omega)
          refine claim6_shift_beat 3 s (by omega) hB h_all2 hnot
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
                Nat.mul_le_mul (show 2 ≤ X ⟨3, by omega⟩ - 1 by omega)
                  (show 3 ≤ X ⟨4, by omega⟩ by omega)
              omega)
            (fun h0 ↦ by
              have heq : (⟨3 - 2, by omega⟩ : Fin (d + 1)) = ⟨1, by omega⟩ := rfl
              rw [heq, h1_eq]; omega)
            (fun h2' ↦ by
              by_cases hs5' : 3 + 2 = s
              · have heq : (⟨3 + 2, h2'⟩ : Fin (d + 1)) = ⟨s, by omega⟩ :=
                  Fin.ext (by simp [hs5'])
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
        · -- `t = 4`, `X 3 = 3`, `X 4 = X s ≥ 4`, `X (s + 1) = 2`:
          -- shift `1` left from `s` (`≥ 4`) to `3` (`= 3`): `X s + 2 < 3 + X s`!
          have ht4_eq : t = 4 := by
            by_contra hne4
            have h4_le : X ⟨4, by omega⟩ ≤ X ⟨t - 1, by omega⟩ := by
              have hind : ∀ (m : ℕ) (hm4 : 4 ≤ m) (hmt : m ≤ t - 1),
                  X ⟨4, by omega⟩ ≤ X ⟨m, by omega⟩ := by
                intro m
                induction m with
                | zero => intro h4; omega
                | succ m ihm =>
                  intro h4 hmt
                  by_cases hm4 : m + 1 = 4
                  · have : (⟨m + 1, by omega⟩ : Fin (d + 1)) = ⟨4, by omega⟩ := Fin.ext hm4
                    rw [this]
                  · have := ihm (by omega) (by omega)
                    have := hs_mon m (by omega) (by omega)
                    omega
              exact hind (t - 1) (by omega) le_rfl
            have h4_ge3 : 3 ≤ X ⟨4, by omega⟩ := hs_ge3 4 (by omega) (by omega)
            exact h_use_3s ⟨by omega, Or.inl (by omega)⟩
          have hx3_eq3 : X ⟨3, by omega⟩ = 3 := by
            have heq3 : (⟨3, by omega⟩ : Fin (d + 1)) = ⟨t - 1, by omega⟩ :=
              Fin.ext (by simp [ht4_eq])
            rw [heq3]; exact hxtm1_eq3
          have hx4_eq : X ⟨4, by omega⟩ = X ⟨s, by omega⟩ := hall_xs 4 (by omega) (by omega)
          have hxs1_eq2 : X ⟨s + 1, by omega⟩ = 2 := by
            by_contra hne2
            exact h_use_3s ⟨by omega, Or.inr (by omega)⟩
          refine claim6_shift_beat s 3 (by omega) hB h_all2 hnot
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by
              have hmul : 12 ≤ X ⟨s - 1, by omega⟩ * (X ⟨s, by omega⟩ - 1) :=
                Nat.mul_le_mul (show 4 ≤ X ⟨s - 1, by omega⟩ by omega)
                  (show 3 ≤ X ⟨s, by omega⟩ - 1 by omega)
              omega)
            (by
              have hmul : 6 ≤ (X ⟨s, by omega⟩ - 1) * X ⟨s + 1, by omega⟩ :=
                Nat.mul_le_mul (show 3 ≤ X ⟨s, by omega⟩ - 1 by omega)
                  (show 2 ≤ X ⟨s + 1, by omega⟩ by omega)
              omega)
            (fun h0 ↦ by have := edgeConnLayerSeq_pos (by omega) hB ⟨s - 2, by omega⟩; omega)
            (fun h2' ↦ by
              rw [shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp; omega))
                (Fin.ne_of_val_ne (by dsimp; omega))]
              have := edgeConnLayerSeq_pos (by omega) hB ⟨s + 2, h2'⟩; omega)
            (Or.inl ?_)
          have hp1 : seqPrev X ⟨s, by omega⟩ = X ⟨s - 1, by omega⟩ :=
            seqPrev_of_pos _ (by dsimp; omega)
          have hn1 : seqNext X ⟨s, by omega⟩ = 2 := by
            rw [seqNext_of_lt _ (by dsimp; omega)]; exact hxs1_eq2
          have hp2 : seqPrev (shiftOne X ⟨s, by omega⟩ ⟨3, by omega⟩) ⟨3, by omega⟩ = 3 := by
            rw [seqPrev_shiftOne_of_pos_of_ne X
              (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
            exact h2_eq
          have hn2 : seqNext (shiftOne X ⟨s, by omega⟩ ⟨3, by omega⟩) ⟨3, by omega⟩ =
              X ⟨4, by omega⟩ :=
            seqNext_shiftOne_of_lt_of_ne X (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
          rw [hp1, hn1, hp2, hn2]; omega

end Papers.arxiv_2509_01825
