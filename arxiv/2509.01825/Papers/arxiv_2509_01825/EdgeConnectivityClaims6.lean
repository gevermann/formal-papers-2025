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

public import Papers.arxiv_2509_01825.EdgeConnectivityClaims5
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Structural Claim 6 Helpers (`\lambda = 4`, `d \ge 7` Boundary Peak Cases)

This module formalizes the single-unit shift contradiction helper and the boundary peak
eliminations (`r = d - 1` and `X (d - 2) = 4`) for Claim 6 of `Lemma 4.6` in Mafunda
(`arXiv:2509.01825`, Section 5) when `\lambda = 4` and `d ≥ 7`.

## Main declarations

- `Papers.arxiv_2509_01825.claim6_shift_beat`: shift contradiction helper for `\lambda = 4`.
- `Papers.arxiv_2509_01825.claim6_lam4_max_at_dm1`: excludes `X s ≤ 3` on `{3, ..., d - 2}`.
- `Papers.arxiv_2509_01825.claim6_lam4_dm2_eq4`: excludes `X (d - 2) = 4` with `X s ≤ 4`.

## Source correspondence

- Section 5 (`\label{lem4.6}`, Claim 6, `\lambda = 4` case).
-/

@[expose] public section

namespace Papers.arxiv_2509_01825

open SimpleGraph Finset

/-! ### Claim 6 (`\lambda = 4`, `d \ge 7`) Boundary Helpers -/

/-- Generic single-unit shift contradiction helper for `\lambda = 4` when `X j ≥ 2` on all
interior layers and `X a ≥ 3`. -/
lemma claim6_shift_beat {n d : ℕ} (a b : ℕ) (hd : 1 ≤ d)
    {X : Fin (d + 1) → ℕ} (hB : EdgeConnLayerSeq n d 4 X)
    (h_all2 : ∀ j : Fin (d + 1), 0 < j.val → j.val < d → 2 ≤ X j)
    (hnot : ∀ Y, EdgeConnLayerSeq n d 4 Y →
      (∀ j : Fin (d + 1), 0 < j.val → j.val < d → 2 ≤ Y j) → ¬ SeqBeats Y X)
    (ha0 : 0 < a) (had : a < d) (hb0 : 0 < b) (hbd : b < d) (hab : a ≠ b)
    (ha3 : 3 ≤ X ⟨a, by omega⟩)
    (hB4_prev : 4 ≤ X ⟨a - 1, by omega⟩ * (X ⟨a, by omega⟩ - 1))
    (hB4_next : 4 ≤ (X ⟨a, by omega⟩ - 1) * X ⟨a + 1, by omega⟩)
    (hB5_prev2 : 0 < a - 1 → 4 ≤ X ⟨a - 2, by omega⟩ + (X ⟨a, by omega⟩ - 1))
    (hB5_next2 : ∀ h2 : a + 2 < d + 1,
      4 ≤ (X ⟨a, by omega⟩ - 1) + shiftOne X ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨a + 2, h2⟩)
    (hbeat_cond :
      seqPrev X ⟨a, by omega⟩ + seqNext X ⟨a, by omega⟩ <
        seqPrev (shiftOne X ⟨a, by omega⟩ ⟨b, by omega⟩) ⟨b, by omega⟩ +
        seqNext (shiftOne X ⟨a, by omega⟩ ⟨b, by omega⟩) ⟨b, by omega⟩ ∨
      (seqPrev X ⟨a, by omega⟩ + seqNext X ⟨a, by omega⟩ =
        seqPrev (shiftOne X ⟨a, by omega⟩ ⟨b, by omega⟩) ⟨b, by omega⟩ +
        seqNext (shiftOne X ⟨a, by omega⟩ ⟨b, by omega⟩) ⟨b, by omega⟩ ∧ a < b)) : False := by
  have hne : (⟨a, by omega⟩ : Fin (d + 1)) ≠ ⟨b, by omega⟩ := Fin.ne_of_val_ne hab
  have hB' : EdgeConnLayerSeq n d 4 (shiftOne X ⟨a, by omega⟩ ⟨b, by omega⟩) :=
    edgeConnLayerSeq_shiftOne hd hB ha0 had hb0 hbd hne (by omega)
      hB4_prev hB4_next hB5_prev2 hB5_next2
  have hbeat : SeqBeats (shiftOne X ⟨a, by omega⟩ ⟨b, by omega⟩) X := by
    rcases hbeat_cond with hlt | ⟨heq, hab_lt⟩
    · exact seqBeats_shiftOne_of_lt hne (by omega) hlt
    · exact seqBeats_shiftOne_of_le_and_lt hne (by omega) hab_lt (by omega)
  exact hnot _ hB' (noInteriorOne_shiftOne h_all2 (fun _ _ ↦ by omega)) hbeat

/-- Helper for `claim6_lam4_x3_eq2` when the maximum `M` of `X` on `{3, ..., d - 1}` is attained
uniquely at `r = d - 1`. -/
lemma claim6_lam4_max_at_dm1 {n d : ℕ} (hd7 : 7 ≤ d)
    {X : Fin (d + 1) → ℕ} (hB : EdgeConnLayerSeq n d 4 X)
    (h_all2 : ∀ j : Fin (d + 1), 0 < j.val → j.val < d → 2 ≤ X j)
    (hnot : ∀ Y, EdgeConnLayerSeq n d 4 Y →
      (∀ j : Fin (d + 1), 0 < j.val → j.val < d → 2 ≤ Y j) → ¬ SeqBeats Y X)
    (h1_eq : X ⟨1, by omega⟩ = 4) (h2_eq : X ⟨2, by omega⟩ = 3)
    (hx3_ge3 : 3 ≤ X ⟨3, by omega⟩)
    (hdm1_ge : 4 ≤ X ⟨d - 1, by omega⟩)
    (hstrict : ∀ (s : ℕ) (_hs3 : 3 ≤ s) (hsd : s ≤ d - 2), X ⟨s, by omega⟩ < X ⟨d - 1,
      by omega⟩) : False := by
  by_cases hM5 : 5 ≤ X ⟨d - 1, by omega⟩
  · let p : Fin (d + 1) := ⟨d - 1, by omega⟩
    let q : Fin (d + 1) := ⟨d - 3, by omega⟩
    have hpq : p ≠ q := Fin.ne_of_val_ne (by dsimp only [p, q]; omega)
    have hB' : EdgeConnLayerSeq n d 4 (shiftOne X p q) := by
      refine edgeConnLayerSeq_shiftOne (by omega) hB (by dsimp only [p]; omega)
        (by dsimp only [p]; omega) (by dsimp only [q]; omega) (by dsimp only [q]; omega) hpq
        (by dsimp only [p]; omega) ?_ ?_ ?_ ?_
      · have heq : (⟨p.val - 1, by dsimp only [p]; omega⟩ : Fin (d + 1)) = ⟨d - 2, by omega⟩ :=
          Fin.ext (by dsimp only [p]; omega)
        rw [heq]
        have hdm2 := h_all2 ⟨d - 2, by omega⟩ (by simp; omega) (by simp; omega)
        have hmul : 8 ≤ X ⟨d - 2, by omega⟩ * (X p - 1) :=
          Nat.mul_le_mul hdm2 (show 4 ≤ X p - 1 by dsimp only [p]; omega)
        omega
      · have heq : (⟨p.val + 1, by dsimp only [p]; omega⟩ : Fin (d + 1)) = Fin.last d :=
          Fin.ext (by dsimp only [p]; simp only [Fin.val_last]; omega)
        rw [heq, hB.b6]; dsimp only [p]; omega
      · intro h0
        have := edgeConnLayerSeq_pos (by omega) hB ⟨p.val - 2, by dsimp only [p]; omega⟩
        dsimp only [p]; omega
      · intro h2'; dsimp only [p] at h2'; omega
    have hbeat : SeqBeats (shiftOne X p q) X := by
      refine seqBeats_shiftOne_of_lt hpq (by dsimp only [p]; omega) ?_
      have hp1 : seqPrev X p = X ⟨d - 2, by omega⟩ := by
        rw [seqPrev_of_pos _ (by dsimp only [p]; omega)]
        exact congrArg X (Fin.ext (by dsimp only [p]; omega))
      have hn1 : seqNext X p = 1 := by
        rw [seqNext_of_lt _ (by dsimp only [p]; omega)]
        exact (Fin.ext (by dsimp only [p]; simp only [Fin.val_last]; omega) :
          (⟨p.val + 1, _⟩ : Fin (d + 1)) = Fin.last d) ▸ hB.b6
      have hp2 : seqPrev (shiftOne X p q) q = X ⟨d - 4, by omega⟩ :=
        seqPrev_shiftOne_of_pos_of_ne X (by dsimp only [q]; omega) (by dsimp only [p, q]; omega)
          (by dsimp only [q]; omega)
      have hn2 : seqNext (shiftOne X p q) q = X ⟨d - 2, by omega⟩ :=
        (seqNext_shiftOne_of_lt_of_ne X (p := p) (q := q) (i := q) (by dsimp only [q]; omega)
          (by dsimp only [p, q]; omega) (by dsimp only [q]; omega)).trans
            (congrArg X (Fin.ext (by dsimp only [q]; omega)))
      have hdm4_ge2 := h_all2 ⟨d - 4, by omega⟩ (by simp; omega) (by simp; omega)
      rw [hp1, hn1, hp2, hn2]; omega
    exact hnot _ hB' (noInteriorOne_shiftOne h_all2 (fun _ _ ↦ by dsimp only [p]; omega)) hbeat
  · -- `X (d - 1) = 4`, and `X s ≤ 3` for all `3 ≤ s ≤ d - 2`.
    have hdm1_eq4 : X ⟨d - 1, by omega⟩ = 4 := by omega
    have hs_le3 : ∀ (s : ℕ) (hs3 : 3 ≤ s) (hsd : s ≤ d - 2), X ⟨s, by omega⟩ ≤ 3 := by
      intro s hs3 hsd; have := hstrict s hs3 hsd; omega
    by_cases hx4_eq2 : X ⟨4, by omega⟩ = 2
    · -- Find smallest `q ≥ 4` with `3 ≤ X (q + 1)` (`q ≤ d - 2`)
      have hex_q : ∃ (q : ℕ) (hq4 : 4 ≤ q) (hq2 : q + 2 ≤ d),
          (∀ (s : ℕ) (hs4 : 4 ≤ s) (hsq : s ≤ q), X ⟨s, by omega⟩ = 2) ∧
          3 ≤ X ⟨q + 1, by omega⟩ := by
        have hdown : ∀ (m : ℕ) (s : ℕ) (hs4 : 4 ≤ s) (hsd : s + 2 ≤ d), d - 2 - s = m →
            (∀ (t : ℕ) (ht4 : 4 ≤ t) (hts : t ≤ s), X ⟨t, by omega⟩ = 2) →
            ∃ (q : ℕ) (hq4 : 4 ≤ q) (hq2 : q + 2 ≤ d),
              (∀ (t : ℕ) (ht4 : 4 ≤ t) (htq : t ≤ q), X ⟨t, by omega⟩ = 2) ∧
              3 ≤ X ⟨q + 1, by omega⟩ := by
          intro m
          induction m with
          | zero =>
            intro s hs4 hsd hm ht
            have hsd1 : s + 1 = d - 1 := by omega
            have hnext : 3 ≤ X ⟨s + 1, by omega⟩ := by
              have : (⟨s + 1, by omega⟩ : Fin (d + 1)) = ⟨d - 1, by omega⟩ := Fin.ext hsd1
              rw [this, hdm1_eq4]; omega
            exact ⟨s, hs4, hsd, ht, hnext⟩
          | succ m ihm =>
            intro s hs4 hsd hm ht
            by_cases hnext3 : 3 ≤ X ⟨s + 1, by omega⟩
            · exact ⟨s, hs4, hsd, ht, hnext3⟩
            · have hs1_eq2 : X ⟨s + 1, by omega⟩ = 2 := by
                have := h_all2 ⟨s + 1, by omega⟩ (by simp) (by simp; omega); omega
              have ht' : ∀ (t : ℕ) (ht4 : 4 ≤ t) (htq : t ≤ s + 1), X ⟨t, by omega⟩ = 2 := by
                intro t ht4 htq
                by_cases heq : t = s + 1
                · subst heq; exact hs1_eq2
                · exact ht t ht4 (by omega)
              exact ihm (s + 1) (by omega) (by omega) (by omega) ht'
        exact hdown (d - 6) 4 le_rfl (by omega) (by omega) fun t ht4 htq ↦ by
          have : t = 4 := by omega
          subst this; exact hx4_eq2
      obtain ⟨q, hq4, hq2, hq_eq2, hq1_ge3⟩ := hex_q
      by_cases hqc3 : q + 4 ≤ d
      · have hc3 := claim3_prop (by omega) (Or.inr rfl) hB h_all2 hnot (i := ⟨q, by omega⟩) hqc3
          (hq_eq2 q hq4 le_rfl) hq1_ge3
        have := hs_le3 (q + 2) (by omega) (by omega)
        dsimp only [Fin.val_mk] at hc3
        have := hc3.1; omega
      · -- `q ∈ {d - 2, d - 3}`: shift `1` from `3` (`= 3`) to `q` (`= 2`)
        have hx3_eq3 : X ⟨3, by omega⟩ = 3 := by
          have := hs_le3 3 le_rfl (by omega); exact le_antisymm this hx3_ge3
        refine claim6_shift_beat 3 q (by omega) hB h_all2 hnot
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by
            have heq : (⟨3 - 1, by omega⟩ : Fin (d + 1)) = ⟨2, by omega⟩ := rfl
            rw [heq, h2_eq, hx3_eq3]; omega)
          (by
            have heq : (⟨3 + 1, by omega⟩ : Fin (d + 1)) = ⟨4, by omega⟩ := rfl
            rw [heq, hx4_eq2, hx3_eq3])
          (fun h0 ↦ by
            have heq : (⟨3 - 2, by omega⟩ : Fin (d + 1)) = ⟨1, by omega⟩ := rfl
            rw [heq, h1_eq]; omega)
          (fun h2' ↦ by
            by_cases hq5 : q = 5
            · subst hq5
              rw [shiftOne_apply_target X (Fin.ne_of_val_ne (by dsimp; omega))]
              have := h_all2 ⟨5, by omega⟩ (by simp) (by simp; omega); omega
            · rw [shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp; omega))
                (Fin.ne_of_val_ne (by dsimp; omega))]
              have := h_all2 ⟨3 + 2, by omega⟩ (by simp) (by simp; omega); omega)
          ?_
        have hp1 : seqPrev X ⟨3, by omega⟩ = 3 := by
          rw [seqPrev_of_pos _ (by dsimp; omega)]; exact h2_eq
        have hn1 : seqNext X ⟨3, by omega⟩ = 2 := by
          rw [seqNext_of_lt _ (by dsimp; omega)]; exact hx4_eq2
        have hp2 : seqPrev (shiftOne X ⟨3, by omega⟩ ⟨q, by omega⟩) ⟨q, by omega⟩ = 2 := by
          by_cases hq4' : q = 4
          · subst hq4'
            rw [seqPrev_shiftOne_succ X (by dsimp; omega) (by dsimp)]; omega
          · rw [seqPrev_shiftOne_of_pos_of_ne X (by dsimp; omega) (by dsimp; omega)
              (by dsimp; omega)]
            exact hq_eq2 (q - 1) (by omega) (by omega)
        have hn2 : seqNext (shiftOne X ⟨3, by omega⟩ ⟨q, by omega⟩) ⟨q, by omega⟩ =
            X ⟨q + 1, by omega⟩ :=
          seqNext_shiftOne_of_lt_of_ne X (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
        rw [hp1, hn1, hp2, hn2]; omega
    · -- `X 4 = 3`, `X 5 ≤ 3`: shift `1` from `4` (`= 3`) to `2` (`= 3`)
      have hx4_eq3 : X ⟨4, by omega⟩ = 3 := by
        have h1 := h_all2 ⟨4, by omega⟩ (by simp) (by simp; omega)
        have h2 := hs_le3 4 (by omega) (by omega); omega
      have hx5_le3 : X ⟨5, by omega⟩ ≤ 3 := hs_le3 5 (by omega) (by omega)
      have hx5_ge2 : 2 ≤ X ⟨5, by omega⟩ := h_all2 ⟨5, by omega⟩ (by simp) (by simp; omega)
      refine claim6_shift_beat 4 2 (by omega) hB h_all2 hnot
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by
          have heq : (⟨4 - 1, by omega⟩ : Fin (d + 1)) = ⟨3, by omega⟩ := rfl
          rw [heq]
          have hmul : 6 ≤ X ⟨3, by omega⟩ * (X ⟨4, by omega⟩ - 1) :=
            Nat.mul_le_mul hx3_ge3 (show 2 ≤ X ⟨4, by omega⟩ - 1 by omega)
          omega)
        (by
          have heq : (⟨4 + 1, by omega⟩ : Fin (d + 1)) = ⟨5, by omega⟩ := rfl
          rw [heq]
          have hmul : 4 ≤ (X ⟨4, by omega⟩ - 1) * X ⟨5, by omega⟩ :=
            Nat.mul_le_mul (show 2 ≤ X ⟨4, by omega⟩ - 1 by omega) hx5_ge2
          omega)
        (fun h0 ↦ by
          have heq : (⟨4 - 2, by omega⟩ : Fin (d + 1)) = ⟨2, by omega⟩ := rfl
          rw [heq, h2_eq]; omega)
        (fun h2' ↦ by
          rw [shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp; omega))
            (Fin.ne_of_val_ne (by dsimp; omega))]
          have := h_all2 ⟨4 + 2, by omega⟩ (by simp) (by simp; omega); omega)
        (Or.inl ?_)
      have hp1 : seqPrev X ⟨4, by omega⟩ = X ⟨3, by omega⟩ := seqPrev_of_pos _ (by dsimp; omega)
      have hn1 : seqNext X ⟨4, by omega⟩ = X ⟨5, by omega⟩ := seqNext_of_lt _ (by dsimp; omega)
      have hp2 : seqPrev (shiftOne X ⟨4, by omega⟩ ⟨2, by omega⟩) ⟨2, by omega⟩ = 4 := by
        rw [seqPrev_shiftOne_of_pos_of_ne X (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
        exact h1_eq
      have hn2 : seqNext (shiftOne X ⟨4, by omega⟩ ⟨2, by omega⟩) ⟨2, by omega⟩ =
          X ⟨3, by omega⟩ :=
        seqNext_shiftOne_of_lt_of_ne X (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
      rw [hp1, hn1, hp2, hn2]; omega

/-- Helper for `claim6_lam4_x3_eq2` when `X (d - 1) = X (d - 2) = 4` and `X s ≤ 4` for all
`3 ≤ s ≤ d - 2`. -/
lemma claim6_lam4_dm2_eq4 {n d : ℕ} (hd7 : 7 ≤ d)
    {X : Fin (d + 1) → ℕ} (hB : EdgeConnLayerSeq n d 4 X)
    (h_all2 : ∀ j : Fin (d + 1), 0 < j.val → j.val < d → 2 ≤ X j)
    (hnot : ∀ Y, EdgeConnLayerSeq n d 4 Y →
      (∀ j : Fin (d + 1), 0 < j.val → j.val < d → 2 ≤ Y j) → ¬ SeqBeats Y X)
    (h1_eq : X ⟨1, by omega⟩ = 4) (h2_eq : X ⟨2, by omega⟩ = 3)
    (hx3_ge3 : 3 ≤ X ⟨3, by omega⟩)
    (hdm1_eq4 : X ⟨d - 1, by omega⟩ = 4) (hdm2_eq4 : X ⟨d - 2, by omega⟩ = 4)
    (hle4 : ∀ (s : ℕ), 3 ≤ s → ∀ (hsd : s ≤ d - 2), X ⟨s, by omega⟩ ≤ 4) : False := by
  by_cases hdm3_4 : X ⟨d - 3, by omega⟩ = 4
  · -- Find smallest `t` (`3 ≤ t ≤ d - 3`) with `X j = 4` for all `t ≤ j ≤ d - 2`
    have hex_t : ∃ (t : ℕ) (ht3 : 3 ≤ t) (htd : t ≤ d - 3),
        (∀ (j : ℕ) (hjt : t ≤ j) (hjd : j ≤ d - 2), X ⟨j, by omega⟩ = 4) ∧
        X ⟨t - 1, by omega⟩ ≤ 3 := by
      have hdown : ∀ (k : ℕ) (hk3 : 3 ≤ k) (hkd : k ≤ d - 3),
          (∀ (j : ℕ) (hjk : k ≤ j) (hjd : j ≤ d - 2), X ⟨j, by omega⟩ = 4) →
          ∃ (t : ℕ) (ht3 : 3 ≤ t) (htd : t ≤ d - 3),
            (∀ (j : ℕ) (hjt : t ≤ j) (hjd : j ≤ d - 2), X ⟨j, by omega⟩ = 4) ∧
            X ⟨t - 1, by omega⟩ ≤ 3 := by
        intro k
        induction k with
        | zero => intro h3; omega
        | succ k ihk =>
          intro hk3 hkd hall
          by_cases hk3' : k + 1 = 3
          · refine ⟨3, le_rfl, by omega, fun j hj1 hj2 ↦ hall j (by omega) hj2, ?_⟩
            have heq2 : (⟨3 - 1, by omega⟩ : Fin (d + 1)) = ⟨2, by omega⟩ := rfl
            rw [heq2, h2_eq]
          · by_cases hprev4 : X ⟨k, by omega⟩ = 4
            · refine ihk (by omega) (by omega) fun j hj1 hj2 ↦ ?_
              by_cases hjk : j = k
              · subst hjk; exact hprev4
              · exact hall j (by omega) hj2
            · have hprev_le : X ⟨k, by omega⟩ ≤ 3 := by
                have := hle4 k (by omega) (by omega); omega
              have hkm : (⟨k + 1 - 1, by omega⟩ : Fin (d + 1)) = ⟨k, by omega⟩ :=
                Fin.ext (by simp)
              exact ⟨k + 1, hk3, hkd, hall, by rw [hkm]; exact hprev_le⟩
      exact hdown (d - 3) (by omega) le_rfl fun j hj1 hj2 ↦ by
        by_cases hj3 : j = d - 3
        · subst hj3; exact hdm3_4
        · have hj2' : j = d - 2 := by omega
          subst hj2'; exact hdm2_eq4
    obtain ⟨t, ht3, htd, hall4, htm1_le3⟩ := hex_t
    have hxt_eq4 : X ⟨t, by omega⟩ = 4 := hall4 t le_rfl (by omega)
    have hxt1_eq4 : X ⟨t + 1, by omega⟩ = 4 := hall4 (t + 1) (by omega) (by omega)
    have htm1_ge2 : 2 ≤ X ⟨t - 1, by omega⟩ :=
      h_all2 ⟨t - 1, by omega⟩ (by simp; omega) (by simp; omega)
    refine claim6_shift_beat t (d - 2) (by omega) hB h_all2 hnot
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by
        have hmul : 6 ≤ X ⟨t - 1, by omega⟩ * (X ⟨t, by omega⟩ - 1) :=
          Nat.mul_le_mul htm1_ge2 (show 3 ≤ X ⟨t, by omega⟩ - 1 by omega)
        omega)
      (by
        have hmul : 12 ≤ (X ⟨t, by omega⟩ - 1) * X ⟨t + 1, by omega⟩ :=
          Nat.mul_le_mul (show 3 ≤ X ⟨t, by omega⟩ - 1 by omega)
            (show 4 ≤ X ⟨t + 1, by omega⟩ by omega)
        omega)
      (fun h0 ↦ by have := edgeConnLayerSeq_pos (by omega) hB ⟨t - 2, by omega⟩; omega)
      (fun h2' ↦ by
        by_cases htd4 : t = d - 4
        · subst htd4
          have heq : (⟨d - 4 + 2, h2'⟩ : Fin (d + 1)) = ⟨d - 2, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [heq, shiftOne_apply_target X (Fin.ne_of_val_ne (by dsimp; omega)), hxt_eq4]; omega
        · rw [shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp; omega))
            (Fin.ne_of_val_ne (by dsimp; omega))]
          have := h_all2 ⟨t + 2, by omega⟩ (by simp) (by simp; omega); omega)
      ?_
    have hp1 : seqPrev X ⟨t, by omega⟩ = X ⟨t - 1, by omega⟩ := seqPrev_of_pos _ (by dsimp; omega)
    have hn1 : seqNext X ⟨t, by omega⟩ = 4 := by
      rw [seqNext_of_lt _ (by dsimp; omega)]; exact hxt1_eq4
    have hp2_ge3 : 3 ≤ seqPrev (shiftOne X ⟨t, by omega⟩ ⟨d - 2, by omega⟩) ⟨d - 2, by omega⟩ := by
      by_cases htd3 : t = d - 3
      · subst htd3
        rw [seqPrev_shiftOne_succ X (by dsimp; omega) (by dsimp; omega), hxt_eq4]
      · rw [seqPrev_shiftOne_of_pos_of_ne X (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
        have heq : (⟨(⟨d - 2, by omega⟩ : Fin (d + 1)).val - 1, by dsimp; omega⟩ : Fin (d + 1)) =
            ⟨d - 3, by omega⟩ := Fin.ext (by simp; omega)
        rw [heq, hdm3_4]
        omega
    have hn2 : seqNext (shiftOne X ⟨t, by omega⟩ ⟨d - 2, by omega⟩) ⟨d - 2, by omega⟩ = 4 := by
      rw [seqNext_shiftOne_of_lt_of_ne X (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
      have heq : (⟨(⟨d - 2, by omega⟩ : Fin (d + 1)).val + 1, by dsimp; omega⟩ : Fin (d + 1)) =
          ⟨d - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [heq, hdm1_eq4]
    rw [hp1, hn1, hn2]; omega
  · -- `X (d - 3) ≤ 3`
    have hdm3_le3 : X ⟨d - 3, by omega⟩ ≤ 3 := by
      have := hle4 (d - 3) (by omega) (by omega); omega
    have hdm3_ge2 : 2 ≤ X ⟨d - 3, by omega⟩ :=
      h_all2 ⟨d - 3, by omega⟩ (by simp; omega) (by simp; omega)
    by_cases hdm3_3 : X ⟨d - 3, by omega⟩ = 3
    · by_cases hall_le3 : ∀ (s : ℕ) (hs3 : 3 ≤ s) (hsd : s ≤ d - 3), X ⟨s, by omega⟩ ≤ 3
      · have hx3_3 : X ⟨3, by omega⟩ = 3 := by
          have h1 := h_all2 ⟨3, by omega⟩ (by simp) (by simp; omega)
          have h2 := hall_le3 3 le_rfl (by omega)
          omega
        have hx4_le3 : X ⟨4, by omega⟩ ≤ 3 := hall_le3 4 (by omega) (by omega)
        have hx4_ge2 : 2 ≤ X ⟨4, by omega⟩ := h_all2 ⟨4, by omega⟩ (by simp) (by simp; omega)
        refine claim6_shift_beat 3 (d - 2) (by omega) hB h_all2 hnot
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by
            have heq : (⟨3 - 1, by omega⟩ : Fin (d + 1)) = ⟨2, by omega⟩ := rfl
            rw [heq, h2_eq]; omega)
          (by
            have heq : (⟨3 + 1, by omega⟩ : Fin (d + 1)) = ⟨4, by omega⟩ := rfl
            rw [heq]
            have hmul : 4 ≤ (X ⟨3, by omega⟩ - 1) * X ⟨4, by omega⟩ :=
              Nat.mul_le_mul (show 2 ≤ X ⟨3, by omega⟩ - 1 by omega) hx4_ge2
            omega)
          (fun h0 ↦ by
            have heq : (⟨3 - 2, by omega⟩ : Fin (d + 1)) = ⟨1, by omega⟩ := rfl
            rw [heq, h1_eq]; omega)
          (fun h2' ↦ by
            by_cases hd7' : d = 7
            · subst hd7'
              rw [shiftOne_apply_target X (Fin.ne_of_val_ne (by dsimp; omega)), hdm2_eq4]; omega
            · rw [shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp; omega))
                (Fin.ne_of_val_ne (by dsimp; omega))]
              have := h_all2 ⟨3 + 2, by omega⟩ (by simp) (by simp; omega); omega)
          (Or.inl ?_)
        have hp1 : seqPrev X ⟨3, by omega⟩ = 3 := by
          rw [seqPrev_of_pos _ (by dsimp; omega)]; exact h2_eq
        have hn1 : seqNext X ⟨3, by omega⟩ = X ⟨4, by omega⟩ := seqNext_of_lt _ (by dsimp; omega)
        have hp2 : seqPrev (shiftOne X ⟨3, by omega⟩ ⟨d - 2, by omega⟩) ⟨d - 2, by omega⟩ = 3 := by
          rw [seqPrev_shiftOne_of_pos_of_ne X (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
          have heq : (⟨(⟨d - 2, by omega⟩ : Fin (d + 1)).val - 1, by dsimp; omega⟩ : Fin (d + 1)) =
              ⟨d - 3, by omega⟩ := Fin.ext (by simp; omega)
          rw [heq, hdm3_3]
        have hn2 : seqNext (shiftOne X ⟨3, by omega⟩ ⟨d - 2, by omega⟩) ⟨d - 2, by omega⟩ = 4 := by
          rw [seqNext_shiftOne_of_lt_of_ne X (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
          have heq : (⟨(⟨d - 2, by omega⟩ : Fin (d + 1)).val + 1, by dsimp; omega⟩ : Fin (d + 1)) =
              ⟨d - 1, by omega⟩ := Fin.ext (by simp; omega)
          rw [heq, hdm1_eq4]
        rw [hp1, hn1, hp2, hn2]; omega
      · push Not at hall_le3
        obtain ⟨u0, hu03, hu0d, hu0_gt⟩ := hall_le3
        have hu0d4 : u0 ≤ d - 4 := by
          by_contra hne
          have hu0_eq : u0 = d - 3 := by omega
          subst hu0_eq; omega
        have hu0_4 : X ⟨u0, by omega⟩ = 4 := by
          have := hle4 u0 hu03 (by omega); omega
        have hex_u : ∃ (u : ℕ) (hu3 : 3 ≤ u) (hud : u ≤ d - 4),
            X ⟨u, by omega⟩ = 4 ∧ X ⟨u - 1, by omega⟩ ≤ 3 := by
          have hdown : ∀ (k : ℕ) (hk3 : 3 ≤ k) (hku : k ≤ u0),
              X ⟨k, by omega⟩ = 4 →
              ∃ (u : ℕ) (hu3 : 3 ≤ u) (hud : u ≤ d - 4),
                X ⟨u, by omega⟩ = 4 ∧ X ⟨u - 1, by omega⟩ ≤ 3 := by
            intro k
            induction k with
            | zero => intro h3; omega
            | succ k ihk =>
              intro hk3 hku hxk4
              by_cases hk3' : k + 1 = 3
              · refine ⟨3, le_rfl, by omega, ?_, ?_⟩
                · have : (⟨3, by omega⟩ : Fin (d + 1)) = ⟨k + 1, by omega⟩ := Fin.ext hk3'.symm
                  rw [this, hxk4]
                · have heq2 : (⟨3 - 1, by omega⟩ : Fin (d + 1)) = ⟨2, by omega⟩ := rfl
                  rw [heq2, h2_eq]
              · by_cases hprev4 : X ⟨k, by omega⟩ = 4
                · exact ihk (by omega) (by omega) hprev4
                · have hprev_le : X ⟨k, by omega⟩ ≤ 3 := by
                    have := hle4 k (by omega) (by omega); omega
                  have hkm : (⟨k + 1 - 1, by omega⟩ : Fin (d + 1)) = ⟨k, by omega⟩ :=
                    Fin.ext (by simp)
                  exact ⟨k + 1, hk3, by omega, hxk4, by rw [hkm]; exact hprev_le⟩
          exact hdown u0 hu03 le_rfl hu0_4
        obtain ⟨u, hu3, hud, hxu_4, hxm1_le3⟩ := hex_u
        have hxm1_ge2 : 2 ≤ X ⟨u - 1, by omega⟩ :=
          h_all2 ⟨u - 1, by omega⟩ (by simp; omega) (by simp; omega)
        have hxp1_ge2 : 2 ≤ X ⟨u + 1, by omega⟩ :=
          h_all2 ⟨u + 1, by omega⟩ (by simp) (by simp; omega)
        have hxp1_le4 : X ⟨u + 1, by omega⟩ ≤ 4 := hle4 (u + 1) (by omega) (by omega)
        refine claim6_shift_beat u (d - 2) (by omega) hB h_all2 hnot
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by
            have hmul : 6 ≤ X ⟨u - 1, by omega⟩ * (X ⟨u, by omega⟩ - 1) :=
              Nat.mul_le_mul hxm1_ge2 (show 3 ≤ X ⟨u, by omega⟩ - 1 by omega)
            omega)
          (by
            have hmul : 6 ≤ (X ⟨u, by omega⟩ - 1) * X ⟨u + 1, by omega⟩ :=
              Nat.mul_le_mul (show 3 ≤ X ⟨u, by omega⟩ - 1 by omega) hxp1_ge2
            omega)
          (fun h0 ↦ by have := edgeConnLayerSeq_pos (by omega) hB ⟨u - 2, by omega⟩; omega)
          (fun h2' ↦ by
            by_cases hud4 : u = d - 4
            · subst hud4
              have heq : (⟨d - 4 + 2, h2'⟩ : Fin (d + 1)) = ⟨d - 2, by omega⟩ :=
                Fin.ext (by simp; omega)
              rw [heq, shiftOne_apply_target X (Fin.ne_of_val_ne (by dsimp; omega)), hxu_4]; omega
            · rw [shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp; omega))
                (Fin.ne_of_val_ne (by dsimp; omega))]
              have := h_all2 ⟨u + 2, by omega⟩ (by simp) (by simp; omega); omega)
          ?_
        have hp1 : seqPrev X ⟨u, by omega⟩ = X ⟨u - 1, by omega⟩ :=
          seqPrev_of_pos _ (by dsimp; omega)
        have hn1 : seqNext X ⟨u, by omega⟩ = X ⟨u + 1, by omega⟩ :=
          seqNext_of_lt _ (by dsimp; omega)
        have hp2 : seqPrev (shiftOne X ⟨u, by omega⟩ ⟨d - 2, by omega⟩) ⟨d - 2, by omega⟩ = 3 := by
          rw [seqPrev_shiftOne_of_pos_of_ne X (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
          have heq :
              (⟨(⟨d - 2, by omega⟩ : Fin (d + 1)).val - 1, by dsimp; omega⟩ : Fin (d + 1)) =
                ⟨d - 3, by omega⟩ := Fin.ext (by simp; omega)
          rw [heq, hdm3_3]
        have hn2 : seqNext (shiftOne X ⟨u, by omega⟩ ⟨d - 2, by omega⟩) ⟨d - 2, by omega⟩ = 4 := by
          rw [seqNext_shiftOne_of_lt_of_ne X (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
          have heq :
              (⟨(⟨d - 2, by omega⟩ : Fin (d + 1)).val + 1, by dsimp; omega⟩ : Fin (d + 1)) =
                ⟨d - 1, by omega⟩ := Fin.ext (by simp; omega)
          rw [heq, hdm1_eq4]
        rw [hp1, hn1, hp2, hn2]; omega
    · -- `X (d - 3) = 2`
      have hdm3_2 : X ⟨d - 3, by omega⟩ = 2 := by omega
      have hdm4_ge2 : 2 ≤ X ⟨d - 4, by omega⟩ :=
        h_all2 ⟨d - 4, by omega⟩ (by simp; omega) (by simp; omega)
      have hdm4_le4 : X ⟨d - 4, by omega⟩ ≤ 4 := hle4 (d - 4) (by omega) (by omega)
      by_cases hdm4_2 : X ⟨d - 4, by omega⟩ = 2
      · -- Shift `1` from `d - 2` (`= 4`) to `2` (`= 3`); since `X 3 ≥ 3`, `f` strictly increases
        refine claim6_shift_beat (d - 2) 2 (by omega) hB h_all2 hnot
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by
            have heq : (⟨d - 2 - 1, by omega⟩ : Fin (d + 1)) = ⟨d - 3, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [heq, hdm3_2]; omega)
          (by
            have heq : (⟨d - 2 + 1, by omega⟩ : Fin (d + 1)) = ⟨d - 1, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [heq, hdm1_eq4]; omega)
          (fun h0 ↦ by
            have heq : (⟨d - 2 - 2, by omega⟩ : Fin (d + 1)) = ⟨d - 4, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [heq, hdm4_2]; omega)
          (fun h2' ↦ by
            have heq : (⟨d - 2 + 2, h2'⟩ : Fin (d + 1)) = Fin.last d :=
              Fin.ext (by simp only [Fin.val_last]; omega)
            rw [heq, shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp; omega))
              (Fin.ne_of_val_ne (by dsimp; omega)), hB.b6]
            omega)
          (Or.inl ?_)
        have hp1 : seqPrev X ⟨d - 2, by omega⟩ = 2 := by
          rw [seqPrev_of_pos _ (by dsimp; omega)]
          exact (congrArg X (Fin.ext (by simp; omega))).trans hdm3_2
        have hn1 : seqNext X ⟨d - 2, by omega⟩ = 4 := by
          rw [seqNext_of_lt _ (by dsimp; omega)]
          exact (congrArg X (Fin.ext (by simp; omega))).trans hdm1_eq4
        have hp2 : seqPrev (shiftOne X ⟨d - 2, by omega⟩ ⟨2, by omega⟩) ⟨2, by omega⟩ = 4 := by
          rw [seqPrev_shiftOne_of_pos_of_ne X (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
          exact h1_eq
        have hn2 : seqNext (shiftOne X ⟨d - 2, by omega⟩ ⟨2, by omega⟩) ⟨2, by omega⟩ =
            X ⟨3, by omega⟩ :=
          seqNext_shiftOne_of_lt_of_ne X (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
        rw [hp1, hn1, hp2, hn2]; omega
      · have hdm5_ge2 : 2 ≤ X ⟨d - 5, by omega⟩ :=
          h_all2 ⟨d - 5, by omega⟩ (by simp; omega) (by simp; omega)
        have hdm5_le4 : X ⟨d - 5, by omega⟩ ≤ 4 := by
          by_cases hd7' : d = 7
          · subst hd7'
            have : (⟨7 - 5, by omega⟩ : Fin 8) = ⟨2, by omega⟩ := rfl
            rw [this, h2_eq]; omega
          · exact hle4 (d - 5) (by omega) (by omega)
        refine claim6_shift_beat (d - 4) (d - 2) (by omega) hB h_all2 hnot
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by
            have heq : (⟨d - 4 - 1, by omega⟩ : Fin (d + 1)) = ⟨d - 5, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [heq]
            have hmul : 4 ≤ X ⟨d - 5, by omega⟩ * (X ⟨d - 4, by omega⟩ - 1) :=
              Nat.mul_le_mul hdm5_ge2 (show 2 ≤ X ⟨d - 4, by omega⟩ - 1 by omega)
            omega)
          (by
            have heq : (⟨d - 4 + 1, by omega⟩ : Fin (d + 1)) = ⟨d - 3, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [heq, hdm3_2]; omega)
          (fun h0 ↦ by
            have hge2 := h_all2 ⟨d - 4 - 2, by omega⟩ (by simp; omega) (by simp; omega)
            omega)
          (fun h2' ↦ by
            have heq : (⟨d - 4 + 2, h2'⟩ : Fin (d + 1)) = ⟨d - 2, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [heq, shiftOne_apply_target X (Fin.ne_of_val_ne (by dsimp; omega))]; omega)
          ?_
        have hp1 : seqPrev X ⟨d - 4, by omega⟩ = X ⟨d - 5, by omega⟩ := by
          rw [seqPrev_of_pos _ (by dsimp; omega)]
          exact congrArg X (Fin.ext (by simp; omega))
        have hn1 : seqNext X ⟨d - 4, by omega⟩ = 2 := by
          rw [seqNext_of_lt _ (by dsimp; omega)]
          exact (congrArg X (Fin.ext (by simp; omega))).trans hdm3_2
        have hp2 : seqPrev (shiftOne X ⟨d - 4, by omega⟩ ⟨d - 2, by omega⟩) ⟨d - 2, by omega⟩ =
          2 := by
          rw [seqPrev_shiftOne_of_pos_of_ne X (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
          have heq : (⟨(⟨d - 2, by omega⟩ : Fin (d + 1)).val - 1, by dsimp; omega⟩ : Fin (d + 1)) =
              ⟨d - 3, by omega⟩ := Fin.ext (by simp; omega)
          rw [heq, hdm3_2]
        have hn2 : seqNext (shiftOne X ⟨d - 4, by omega⟩ ⟨d - 2, by omega⟩) ⟨d - 2, by omega⟩ =
          4 := by
          rw [seqNext_shiftOne_of_lt_of_ne X (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
          have heq : (⟨(⟨d - 2, by omega⟩ : Fin (d + 1)).val + 1, by dsimp; omega⟩ : Fin (d + 1)) =
              ⟨d - 1, by omega⟩ := Fin.ext (by simp; omega)
          rw [heq, hdm1_eq4]
        rw [hp1, hn1, hp2, hn2]; omega

end Papers.arxiv_2509_01825
