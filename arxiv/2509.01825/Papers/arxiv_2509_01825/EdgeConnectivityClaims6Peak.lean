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

public import Papers.arxiv_2509_01825.EdgeConnectivityClaims6Sharp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Structural Claim 6 (`\lambda = 4`, `d \ge 7` Interior Peak Exclusion)

This module completes the `\lambda = 4`, `d ≥ 7` peak elimination `X ⟨3, _⟩ = 2` for Claim 6 of
`Lemma 4.6` in Mafunda (`arXiv:2509.01825`, Section 5).

## Main declarations

- `Papers.arxiv_2509_01825.claim6_lam4_x3_eq2`: `X ⟨3, _⟩ = 2` for `\lambda = 4`, `d ≥ 7`.

## Source correspondence

- Section 5 (`\label{lem4.6}`, Claim 6, `\lambda = 4` case).
-/

@[expose] public section

namespace Papers.arxiv_2509_01825

open SimpleGraph Finset

/-- Helper for Claim 6 when `\lambda = 4` and `d ≥ 7`: `X 3 = 2` (no peak of height `≥ 3` can
occur on `{3, ..., d - 4}`). -/
lemma claim6_lam4_x3_eq2 {n d : ℕ} (hd7 : 7 ≤ d)
    {X : Fin (d + 1) → ℕ} (hB : EdgeConnLayerSeq n d 4 X)
    (h_all2 : ∀ j : Fin (d + 1), 0 < j.val → j.val < d → 2 ≤ X j)
    (hnot : ∀ Y, EdgeConnLayerSeq n d 4 Y →
      (∀ j : Fin (d + 1), 0 < j.val → j.val < d → 2 ≤ Y j) → ¬ SeqBeats Y X)
    (h1_eq : X ⟨1, by omega⟩ = 4) (h2_eq : X ⟨2, by omega⟩ = 3) :
    X ⟨3, by omega⟩ = 2 := by
  have hdm1_ge : 4 ≤ X ⟨d - 1, by omega⟩ := by
    have hb4 := hB.b4 ⟨d - 1, by omega⟩
    have hc : (⟨d - 1, by omega⟩ : Fin d).castSucc = ⟨d - 1, by omega⟩ := rfl
    have hs : (⟨d - 1, by omega⟩ : Fin d).succ = Fin.last d := Fin.ext (by simp; omega)
    rw [hc, hs, hB.b6, mul_one] at hb4; exact hb4
  by_contra hne2
  have hx3_ge3 : 3 ≤ X ⟨3, by omega⟩ := by
    have := h_all2 ⟨3, by omega⟩ (by simp) (by simp; omega); omega
  by_cases hM5 : 5 ≤ X ⟨d - 1, by omega⟩
  · refine claim6_shift_beat (d - 1) (d - 3) (by omega) hB h_all2 hnot
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by
        have heq : (⟨d - 1 - 1, by omega⟩ : Fin (d + 1)) = ⟨d - 2, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [heq]
        have hdm2 := h_all2 ⟨d - 2, by omega⟩ (by simp; omega) (by simp; omega)
        have hmul : 8 ≤ X ⟨d - 2, by omega⟩ * (X ⟨d - 1, by omega⟩ - 1) :=
          Nat.mul_le_mul hdm2 (show 4 ≤ X ⟨d - 1, by omega⟩ - 1 by omega)
        omega)
      (by
        have heq : (⟨d - 1 + 1, by omega⟩ : Fin (d + 1)) = Fin.last d :=
          Fin.ext (by simp only [Fin.val_last]; omega)
        rw [heq, hB.b6]; omega)
      (fun h0 ↦ by have := edgeConnLayerSeq_pos (by omega) hB ⟨d - 1 - 2, by omega⟩; omega)
      (fun h2' ↦ by omega)
      (Or.inl ?_)
    have hp1 : seqPrev X ⟨d - 1, by omega⟩ = X ⟨d - 2, by omega⟩ := by
      rw [seqPrev_of_pos _ (by simp; omega)]; exact congrArg X (Fin.ext (by simp; omega))
    have hn1 : seqNext X ⟨d - 1, by omega⟩ = 1 := by
      rw [seqNext_of_lt _ (by simp; omega)]
      exact (Fin.ext (by simp only [Fin.val_last]; omega) :
        (⟨d - 1 + 1, _⟩ : Fin (d + 1)) = Fin.last d) ▸ hB.b6
    have hp2 : seqPrev (shiftOne X ⟨d - 1, by omega⟩ ⟨d - 3, by omega⟩) ⟨d - 3, by omega⟩ =
        X ⟨d - 4, by omega⟩ := by
      rw [seqPrev_shiftOne_of_pos_of_ne X (by simp; omega) (by simp; omega) (by simp; omega)]
      exact congrArg X (Fin.ext (by simp; omega))
    have hn2 : seqNext (shiftOne X ⟨d - 1, by omega⟩ ⟨d - 3, by omega⟩) ⟨d - 3, by omega⟩ =
        X ⟨d - 2, by omega⟩ := by
      rw [seqNext_shiftOne_of_lt_of_ne X (by simp; omega) (by simp; omega) (by simp)]
      exact congrArg X (Fin.ext (by simp; omega))
    have hdm4_ge2 := h_all2 ⟨d - 4, by omega⟩ (by simp; omega) (by simp; omega)
    rw [hp1, hn1, hp2, hn2]; omega
  · have hdm1_eq4 : X ⟨d - 1, by omega⟩ = 4 := by omega
    by_cases h_all_le3 : ∀ (s : ℕ) (hs3 : 3 ≤ s) (hsd : s ≤ d - 2), X ⟨s, by omega⟩ ≤ 3
    · exact claim6_lam4_max_at_dm1 hd7 hB h_all2 hnot h1_eq h2_eq hx3_ge3 hdm1_ge
        fun s hs3 hsd ↦ by have := h_all_le3 s hs3 hsd; omega
    · obtain ⟨R, hR_def⟩ : ∃ R : Finset (Fin (d + 1)),
          R = Finset.univ.filter (fun k : Fin (d + 1) ↦ 3 ≤ k.val ∧ k.val ≤ d - 2) := ⟨_, rfl⟩
      have hR_ne : R.Nonempty := by
        refine ⟨⟨3, by omega⟩, ?_⟩
        rw [hR_def, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by simp, by simp; omega⟩
      let M : ℕ := R.sup' hR_ne X
      have hM_ge : ∀ (k : Fin (d + 1)), 3 ≤ k.val → k.val ≤ d - 2 → X k ≤ M := by
        intro k hk3 hkd
        refine Finset.le_sup' X ?_
        rw [hR_def, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hk3, hkd⟩
      have hM_ge4 : 4 ≤ M := by
        by_contra hlt4
        apply h_all_le3; intro s hs3 hsd
        have := hM_ge ⟨s, by omega⟩ (by simp; omega) (by simp; omega); omega
      have hM4_dm2 : ¬ (M = 4 ∧ X ⟨d - 2, by omega⟩ = 4) := by
        rintro ⟨hM4, hdm2_4⟩
        refine claim6_lam4_dm2_eq4 hd7 hB h_all2 hnot h1_eq h2_eq hx3_ge3 hdm1_eq4 hdm2_4 ?_
        intro s hs3 hsd
        have := hM_ge ⟨s, by omega⟩ (by simp; omega) (by simp; omega); omega
      have hex_r : ∃ (r : ℕ) (hr3 : 3 ≤ r) (hrd : r ≤ d - 2),
          X ⟨r, by omega⟩ = M ∧ ∀ (s : ℕ) (hrs : r < s) (hsd : s ≤ d - 2), X ⟨s, by omega⟩ < M := by
        obtain ⟨k0, hk0R, hk0_eq⟩ := Finset.exists_mem_eq_sup' hR_ne X
        rw [hR_def, Finset.mem_filter] at hk0R
        have hdown : ∀ (m k : ℕ) (_hm : d - 2 - k ≤ m) (_hk3 : 3 ≤ k) (hkd : k ≤ d - 2),
            X ⟨k, by omega⟩ = M →
            ∃ (r : ℕ) (_hr3 : 3 ≤ r) (_hrd : r ≤ d - 2),
              X ⟨r, by omega⟩ = M ∧
              ∀ (s : ℕ) (_hrs : r < s) (_hsd : s ≤ d - 2), X ⟨s, by omega⟩ < M := by
          intro m
          induction m with
          | zero =>
            intro k hm hk3 hkd hxk
            exact ⟨k, hk3, hkd, hxk, fun s hrs hsd ↦ by omega⟩
          | succ m ih =>
            intro k hm hk3 hkd hxk
            by_cases hex_gt : ∃ (s : ℕ) (_hrs : k < s) (_hsd : s ≤ d - 2), X ⟨s, by omega⟩ = M
            · obtain ⟨s, hrs, hsd, hxs⟩ := hex_gt
              exact ih s (by omega) (by omega) hsd hxs
            · refine ⟨k, hk3, hkd, hxk, fun s hrs hsd ↦ ?_⟩
              have hle := hM_ge ⟨s, by omega⟩ (by simp; omega) (by simp; omega)
              by_contra hge
              exact hex_gt ⟨s, hrs, hsd, by omega⟩
        exact hdown (d - 2 - k0.val) k0.val le_rfl hk0R.2.1 hk0R.2.2 hk0_eq.symm
      obtain ⟨r, hr3, hr_le, hxr_eq, hr_max⟩ := hex_r
      have hrd : r < d := by omega
      have hxr1_lt : X ⟨r + 1, by omega⟩ < M := by
        by_cases hrd2 : r = d - 2
        · have : (⟨r + 1, by omega⟩ : Fin (d + 1)) = ⟨d - 1, by omega⟩ := Fin.ext (by simp; omega)
          rw [this, hdm1_eq4]
          by_contra hge4
          have hM4 : M = 4 := by omega
          have hdm2_4 : X ⟨d - 2, by omega⟩ = 4 := by
            have heq : (⟨d - 2, by omega⟩ : Fin (d + 1)) = ⟨r, by omega⟩ := Fin.ext (by simp; omega)
            rw [heq, hxr_eq, hM4]
          exact hM4_dm2 ⟨hM4, hdm2_4⟩
        · exact hr_max (r + 1) (by omega) (by omega)
      have hxr1_ge2 : 2 ≤ X ⟨r + 1, by omega⟩ :=
        h_all2 ⟨r + 1, by omega⟩ (by simp) (by simp; omega)
      have hxrm1_ge2 : 2 ≤ X ⟨r - 1, by omega⟩ :=
        h_all2 ⟨r - 1, by omega⟩ (by simp; omega) (by simp; omega)
      have hxr2_ge1 : 1 ≤ X ⟨r + 2, by omega⟩ :=
        edgeConnLayerSeq_pos (by omega) hB ⟨r + 2, by omega⟩
      have hbal : ¬ (X ⟨r - 1, by omega⟩ ≤ X ⟨r + 2, by omega⟩) := by
        intro hle_bal
        refine claim6_shift_beat r (r + 1) (by omega) hB h_all2 hnot
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by
            have hmul : 6 ≤ X ⟨r - 1, by omega⟩ * (X ⟨r, by omega⟩ - 1) :=
              Nat.mul_le_mul hxrm1_ge2 (show 3 ≤ X ⟨r, by omega⟩ - 1 by omega)
            omega)
          (by
            have hmul : 6 ≤ (X ⟨r, by omega⟩ - 1) * X ⟨r + 1, by omega⟩ :=
              Nat.mul_le_mul (show 3 ≤ X ⟨r, by omega⟩ - 1 by omega) hxr1_ge2
            omega)
          (fun h0 ↦ by have := edgeConnLayerSeq_pos (by omega) hB ⟨r - 2, by omega⟩; omega)
          (fun h2' ↦ by
            rw [shiftOne_apply_ne X (Fin.ne_of_val_ne (by simp))
              (Fin.ne_of_val_ne (by simp))]
            omega)
          ?_
        have hp1 : seqPrev X ⟨r, by omega⟩ = X ⟨r - 1, by omega⟩ :=
          seqPrev_of_pos _ (by simp; omega)
        have hn1 : seqNext X ⟨r, by omega⟩ = X ⟨r + 1, by omega⟩ :=
          seqNext_of_lt _ (by simp; omega)
        have hp2 : seqPrev (shiftOne X ⟨r, by omega⟩ ⟨r + 1, by omega⟩) ⟨r + 1, by omega⟩ =
            X ⟨r, by omega⟩ - 1 := seqPrev_shiftOne_succ X (by simp) (by simp)
        have hn2 : seqNext (shiftOne X ⟨r, by omega⟩ ⟨r + 1, by omega⟩) ⟨r + 1, by omega⟩ =
            X ⟨r + 2, by omega⟩ :=
          seqNext_shiftOne_of_lt_of_ne X (by simp; omega) (by simp; omega) (by simp)
        rw [hp1, hn1, hp2, hn2]
        by_cases hsum : X ⟨r - 1, by omega⟩ + X ⟨r + 1, by omega⟩ <
            X ⟨r, by omega⟩ - 1 + X ⟨r + 2, by omega⟩
        · exact Or.inl hsum
        · exact Or.inr ⟨by omega, by omega⟩
      have hex_s : ∃ (s : ℕ) (hs3 : 3 ≤ s) (hsr : s ≤ r),
          (∀ (k : ℕ) (hk3 : 3 ≤ k) (hks : k ≤ s), 3 ≤ X ⟨k, by omega⟩) ∧
          (∀ (k : ℕ) (hk3 : 3 ≤ k) (hks : k < s), X ⟨k, by omega⟩ ≤ X ⟨k + 1, by omega⟩) ∧
          X ⟨s + 1, by omega⟩ < X ⟨s, by omega⟩ := by
        have hup : ∀ (m k : ℕ) (hm : r - k = m) (hk3 : 3 ≤ k) (hkr : k ≤ r),
            (∀ (j : ℕ) (hj3 : 3 ≤ j) (hjk : j < k), X ⟨j, by omega⟩ ≤ X ⟨j + 1, by omega⟩) →
            ∃ (s : ℕ) (hs3 : 3 ≤ s) (hsr : s ≤ r),
              (∀ (j : ℕ) (hj3 : 3 ≤ j) (hjs : j ≤ s), 3 ≤ X ⟨j, by omega⟩) ∧
              (∀ (j : ℕ) (hj3 : 3 ≤ j) (hjs : j < s),
                X ⟨j, by omega⟩ ≤ X ⟨j + 1, by omega⟩) ∧
              X ⟨s + 1, by omega⟩ < X ⟨s, by omega⟩ := by
          intro m
          induction m with
          | zero =>
            intro k hm hk3 hkr hmon
            have hkr' : k = r := by omega
            rcases hkr'.symm with rfl
            have h3_le : ∀ (j : ℕ) (hj3 : 3 ≤ j) (hjk : j ≤ r), 3 ≤ X ⟨j, by omega⟩ := by
              intro j hj3 hjk
              have hind : ∀ (n' : ℕ) (hn3 : 3 ≤ n') (hnr : n' ≤ r), 3 ≤ X ⟨n', by omega⟩ := by
                intro n'
                induction n' with
                | zero => intro h3'; omega
                | succ n' ihn =>
                  intro hn3 hnr
                  by_cases hn3' : n' + 1 = 3
                  · have : (⟨n' + 1, by omega⟩ : Fin (d + 1)) = ⟨3, by omega⟩ := Fin.ext hn3'
                    rw [this]; exact hx3_ge3
                  · have hle := hmon n' (by omega) (by omega)
                    have := ihn (by omega) (by omega)
                    omega
              exact hind j hj3 hjk
            exact ⟨r, hk3, le_rfl, h3_le, hmon, by rw [hxr_eq]; exact hxr1_lt⟩
          | succ m ihm =>
            intro k hm hk3 hkr hmon
            have h3_le : ∀ (j : ℕ) (hj3 : 3 ≤ j) (hjk : j ≤ k), 3 ≤ X ⟨j, by omega⟩ := by
              intro j hj3 hjk
              have hind : ∀ (n' : ℕ) (hn3 : 3 ≤ n') (hnk : n' ≤ k), 3 ≤ X ⟨n', by omega⟩ := by
                intro n'
                induction n' with
                | zero => intro h3'; omega
                | succ n' ihn =>
                  intro hn3 hnk
                  by_cases hn3' : n' + 1 = 3
                  · have : (⟨n' + 1, by omega⟩ : Fin (d + 1)) = ⟨3, by omega⟩ := Fin.ext hn3'
                    rw [this]; exact hx3_ge3
                  · have hle := hmon n' (by omega) (by omega)
                    have := ihn (by omega) (by omega)
                    omega
              exact hind j hj3 hjk
            by_cases hdrop : X ⟨k + 1, by omega⟩ < X ⟨k, by omega⟩
            · exact ⟨k, hk3, hkr, h3_le, hmon, hdrop⟩
            · refine ihm (k + 1) (by omega) (by omega) (by omega) fun j hj3 hjk ↦ ?_
              by_cases hjk' : j = k
              · subst hjk'; omega
              · exact hmon j hj3 (by omega)
        exact hup (r - 3) 3 rfl le_rfl hr3 (fun j hj3 hjk ↦ by omega)
      obtain ⟨s, hs3, hsr, hs_ge3, hs_mon, hs_drop⟩ := hex_s
      have hxs1_ge2 : 2 ≤ X ⟨s + 1, by omega⟩ :=
        h_all2 ⟨s + 1, by omega⟩ (by simp) (by simp; omega)
      by_cases hxs3 : X ⟨s, by omega⟩ = 3
      · have hs_lt_r : s < r := by
          by_contra hge
          have hsr' : s = r := by omega
          subst hsr'; rw [hxr_eq] at hxs3; omega
        have hxs_eq3 : ∀ (j : ℕ) (hj3 : 3 ≤ j) (hjs : j ≤ s), X ⟨j, by omega⟩ = 3 := by
          intro j hj3 hjs
          have hle : X ⟨j, by omega⟩ ≤ X ⟨s, by omega⟩ := by
            have hind : ∀ (m : ℕ) (hjm : j ≤ m) (hms : m ≤ s), X ⟨j, by omega⟩ ≤ X ⟨m,
              by omega⟩ := by
              intro m
              induction m with
              | zero => intro hjm; omega
              | succ m ihm =>
                intro hjm hms
                by_cases heq : j = m + 1
                · subst heq; exact le_rfl
                · have := ihm (by omega) (by omega)
                  have := hs_mon m (by omega) (by omega)
                  omega
            exact hind s hjs le_rfl
          have := hs_ge3 j hj3 hjs
          omega
        have hxs1_eq2 : X ⟨s + 1, by omega⟩ = 2 := by omega
        have hs1_lt_r : s + 1 < r := by
          by_contra hge
          have hsr' : s + 1 = r := by omega
          have : (⟨s + 1, by omega⟩ : Fin (d + 1)) = ⟨r, by omega⟩ := Fin.ext hsr'
          rw [this, hxr_eq] at hxs1_eq2; omega
        have hsm1_eq3 : X ⟨s - 1, by omega⟩ = 3 := by
          by_cases hs3' : s = 3
          · have : (⟨s - 1, by omega⟩ : Fin (d + 1)) = ⟨2, by omega⟩ := Fin.ext (by simp [hs3'])
            rw [this, h2_eq]
          · exact hxs_eq3 (s - 1) (by omega) (by omega)
        have hex_q : ∃ (q : ℕ) (hqs1 : s + 1 ≤ q) (hqr : q < r),
            (∀ (j : ℕ) (hj1 : s + 1 ≤ j) (hjq : j ≤ q), X ⟨j, by omega⟩ = 2) ∧
            3 ≤ X ⟨q + 1, by omega⟩ := by
          have hup : ∀ (m k : ℕ) (hm : r - 1 - k = m) (hk1 : s + 1 ≤ k) (hkr : k < r),
              (∀ (j : ℕ) (hj1 : s + 1 ≤ j) (hjk : j ≤ k), X ⟨j, by omega⟩ = 2) →
              ∃ (q : ℕ) (hqs1 : s + 1 ≤ q) (hqr : q < r),
                (∀ (j : ℕ) (hj1 : s + 1 ≤ j) (hjq : j ≤ q), X ⟨j, by omega⟩ = 2) ∧
                3 ≤ X ⟨q + 1, by omega⟩ := by
            intro m
            induction m with
            | zero =>
              intro k hm hk1 hkr h2s
              have hkr1 : k + 1 = r := by omega
              have hk1_ge3 : 3 ≤ X ⟨k + 1, by omega⟩ := by
                have : (⟨k + 1, by omega⟩ : Fin (d + 1)) = ⟨r, by omega⟩ := Fin.ext hkr1
                rw [this, hxr_eq]; omega
              exact ⟨k, hk1, hkr, h2s, hk1_ge3⟩
            | succ m ihm =>
              intro k hm hk1 hkr h2s
              by_cases hnext3 : 3 ≤ X ⟨k + 1, by omega⟩
              · exact ⟨k, hk1, hkr, h2s, hnext3⟩
              · have hxk1_eq2 : X ⟨k + 1, by omega⟩ = 2 := by
                  have := h_all2 ⟨k + 1, by omega⟩ (by simp) (by simp; omega); omega
                refine ihm (k + 1) (by omega) (by omega) (by omega) fun j hj1 hj2 ↦ ?_
                by_cases heq : j = k + 1
                · subst heq; exact hxk1_eq2
                · exact h2s j hj1 (by omega)
          exact hup (r - 1 - (s + 1)) (s + 1) rfl le_rfl hs1_lt_r fun j hj1 hj2 ↦ by
            have heq : j = s + 1 := by omega
            subst heq; exact hxs1_eq2
        obtain ⟨q, hqs1, hqr, hq_eq2, hq1_ge3⟩ := hex_q
        by_cases hqc3 : q + 4 ≤ d
        · have hc3 := claim3_prop (by omega) (Or.inr rfl) hB h_all2 hnot (i := ⟨q, by omega⟩) hqc3
            (hq_eq2 q hqs1 le_rfl) hq1_ge3
          dsimp only [Fin.val_mk] at hc3
          have hq4_eq_d : q + 4 = d := by
            by_contra hne_d
            have := edgeConnLayerSeq_pos (by omega) hB ⟨q + 4, by omega⟩
            have := hc3.2.2.2; omega
          have hdm2_ge3 : 3 ≤ X ⟨d - 2, by omega⟩ := by
            have : (⟨d - 2, by omega⟩ : Fin (d + 1)) = ⟨q + 2, by omega⟩ := Fin.ext (by simp; omega)
            rw [this]; have := hc3.1; omega
          have hdm4_eq2 : X ⟨d - 4, by omega⟩ = 2 := by
            have : (⟨d - 4, by omega⟩ : Fin (d + 1)) = ⟨q, by omega⟩ := Fin.ext (by simp; omega)
            rw [this]; exact hq_eq2 q hqs1 le_rfl
          refine claim6_shift_beat s (d - 3) (by omega) hB h_all2 hnot
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by rw [hsm1_eq3, hxs3]; decide)
            (by rw [hxs1_eq2, hxs3])
            (fun h0 ↦ by
              have := h_all2 ⟨s - 2, by omega⟩ (by simp; omega) (by simp; omega); omega)
            (fun h2' ↦ by
              by_cases hsd3 : s + 2 = d - 3
              · rw [show (⟨s + 2, h2'⟩ : Fin (d + 1)) = ⟨d - 3, by omega⟩ from
                  Fin.ext (by simp [hsd3]),
                  shiftOne_apply_target X (Fin.ne_of_val_ne (by simp; omega))]
                have := h_all2 ⟨d - 3, by omega⟩ (by simp; omega) (by simp; omega); omega
              · rw [shiftOne_apply_ne X (Fin.ne_of_val_ne (by simp))
                  (Fin.ne_of_val_ne (by simp; omega))]
                have := h_all2 ⟨s + 2, h2'⟩ (by simp) (by simp; omega); omega)
            ?_
          have hp1 : seqPrev X ⟨s, by omega⟩ = 3 := by
            rw [seqPrev_of_pos _ (by simp; omega)]; exact hsm1_eq3
          have hn1 : seqNext X ⟨s, by omega⟩ = 2 := by
            rw [seqNext_of_lt _ (by simp; omega)]; exact hxs1_eq2
          have hp2 : seqPrev (shiftOne X ⟨s, by omega⟩ ⟨d - 3, by omega⟩)
              ⟨d - 3, by omega⟩ = 2 := by
            have heq : (⟨d - 3 - 1, by omega⟩ : Fin (d + 1)) = ⟨d - 4, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [seqPrev_shiftOne_of_pos_of_ne X (by simp; omega) (by simp; omega) (by simp; omega),
              heq, hdm4_eq2]
          have hn2 : seqNext (shiftOne X ⟨s, by omega⟩ ⟨d - 3, by omega⟩) ⟨d - 3, by omega⟩ =
              X ⟨d - 2, by omega⟩ := by
            rw [seqNext_shiftOne_of_lt_of_ne X (by simp; omega) (by simp; omega) (by simp)]
            exact congrArg X (Fin.ext (by simp; omega))
          rw [hp1, hn1, hp2, hn2]
          by_cases hsum : 3 + 2 < 2 + X ⟨d - 2, by omega⟩
          · exact Or.inl hsum
          · exact Or.inr ⟨by omega, by omega⟩
        · have hxq_ge2 : 2 ≤ X ⟨q, by omega⟩ :=
            h_all2 ⟨q, by omega⟩ (by simp; omega) (by simp; omega)
          refine claim6_shift_beat s q (by omega) hB h_all2 hnot
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by rw [hsm1_eq3, hxs3]; decide)
            (by rw [hxs1_eq2, hxs3])
            (fun h0 ↦ by
              have := h_all2 ⟨s - 2, by omega⟩ (by simp; omega) (by simp; omega); omega)
            (fun h2' ↦ by
              by_cases hqs2 : s + 2 = q
              · rw [show (⟨s + 2, h2'⟩ : Fin (d + 1)) = ⟨q, by omega⟩ from Fin.ext (by simp [hqs2]),
                  shiftOne_apply_target X (Fin.ne_of_val_ne (by simp; omega))]; omega
              · rw [shiftOne_apply_ne X (Fin.ne_of_val_ne (by simp))
                  (Fin.ne_of_val_ne (by simp; omega))]
                have := h_all2 ⟨s + 2, h2'⟩ (by simp) (by simp; omega); omega)
            ?_
          have hp1 : seqPrev X ⟨s, by omega⟩ = 3 := by
            rw [seqPrev_of_pos _ (by simp; omega)]; exact hsm1_eq3
          have hn1 : seqNext X ⟨s, by omega⟩ = 2 := by
            rw [seqNext_of_lt _ (by simp; omega)]; exact hxs1_eq2
          have hp2 : seqPrev (shiftOne X ⟨s, by omega⟩ ⟨q, by omega⟩) ⟨q, by omega⟩ = 2 := by
            by_cases hqs1' : q = s + 1
            · have heq : (⟨q, by omega⟩ : Fin (d + 1)) = ⟨s + 1, by omega⟩ :=
                Fin.ext (by simp [hqs1'])
              simp only [heq]
              rw [seqPrev_shiftOne_succ X (by simp) (by simp), hxs3]
            · rw [seqPrev_shiftOne_of_pos_of_ne X
                (by simp; omega) (by simp; omega) (by simp; omega)]
              exact hq_eq2 (q - 1) (by omega) (by omega)
          have hn2 : seqNext (shiftOne X ⟨s, by omega⟩ ⟨q, by omega⟩) ⟨q, by omega⟩ =
              X ⟨q + 1, by omega⟩ :=
            seqNext_shiftOne_of_lt_of_ne X (by simp; omega) (by simp; omega) (by simp)
          rw [hp1, hn1, hp2, hn2]
          by_cases hsum : 3 + 2 < 2 + X ⟨q + 1, by omega⟩
          · exact Or.inl hsum
          · exact Or.inr ⟨by omega, by omega⟩
      · -- `4 ≤ X s`
        have hxs_ge4 : 4 ≤ X ⟨s, by omega⟩ := by
          have := hs_ge3 s hs3 le_rfl; omega
        have hxsm1_ge2 : 2 ≤ X ⟨s - 1, by omega⟩ :=
          h_all2 ⟨s - 1, by omega⟩ (by simp; omega) (by simp; omega)
        have hxs2_ge1 : 1 ≤ X ⟨s + 2, by omega⟩ :=
          edgeConnLayerSeq_pos (by omega) hB ⟨s + 2, by omega⟩
        by_cases hstep : X ⟨s - 1, by omega⟩ + X ⟨s + 1, by omega⟩ ≤
            (X ⟨s, by omega⟩ - 1) + X ⟨s + 2, by omega⟩
        · refine claim6_shift_beat s (s + 1) (by omega) hB h_all2 hnot
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by
              have hmul : 6 ≤ X ⟨s - 1, by omega⟩ * (X ⟨s, by omega⟩ - 1) :=
                Nat.mul_le_mul hxsm1_ge2 (show 3 ≤ X ⟨s, by omega⟩ - 1 by omega)
              omega)
            (by
              have hmul : 6 ≤ (X ⟨s, by omega⟩ - 1) * X ⟨s + 1, by omega⟩ :=
                Nat.mul_le_mul (show 3 ≤ X ⟨s, by omega⟩ - 1 by omega) hxs1_ge2
              omega)
            (fun h0 ↦ by have := edgeConnLayerSeq_pos (by omega) hB ⟨s - 2, by omega⟩; omega)
            (fun h2' ↦ by
              rw [shiftOne_apply_ne X (Fin.ne_of_val_ne (by simp))
                (Fin.ne_of_val_ne (by simp))]
              omega)
            ?_
          have hp1 : seqPrev X ⟨s, by omega⟩ = X ⟨s - 1, by omega⟩ :=
            seqPrev_of_pos _ (by simp; omega)
          have hn1 : seqNext X ⟨s, by omega⟩ = X ⟨s + 1, by omega⟩ :=
            seqNext_of_lt _ (by simp; omega)
          have hp2 : seqPrev (shiftOne X ⟨s, by omega⟩ ⟨s + 1, by omega⟩) ⟨s + 1, by omega⟩ =
              X ⟨s, by omega⟩ - 1 := seqPrev_shiftOne_succ X (by simp) (by simp)
          have hn2 : seqNext (shiftOne X ⟨s, by omega⟩ ⟨s + 1, by omega⟩) ⟨s + 1, by omega⟩ =
              X ⟨s + 2, by omega⟩ :=
            seqNext_shiftOne_of_lt_of_ne X (by simp; omega) (by simp; omega) (by simp)
          rw [hp1, hn1, hp2, hn2]
          by_cases hsum : X ⟨s - 1, by omega⟩ + X ⟨s + 1, by omega⟩ <
              X ⟨s, by omega⟩ - 1 + X ⟨s + 2, by omega⟩
          · exact Or.inl hsum
          · exact Or.inr ⟨by omega, by omega⟩
        · have hs4 : 4 ≤ s := by
            by_contra hlt
            have hs3' : s = 3 := by omega
            subst hs3'
            have heq2 : (⟨3 - 1, by omega⟩ : Fin (d + 1)) = ⟨2, by omega⟩ := rfl
            have heq4 : (⟨3 + 1, by omega⟩ : Fin (d + 1)) = ⟨4, by omega⟩ := rfl
            have hx5_ge2 := h_all2 ⟨3 + 2, by omega⟩ (by simp) (by simp; omega)
            rw [heq2, h2_eq] at hstep
            rw [heq4] at hs_drop
            have hx4_eq : X ⟨4, by omega⟩ = X ⟨3, by omega⟩ - 1 := by
              change ¬ (3 + X ⟨4, by omega⟩ ≤ (X ⟨3, by omega⟩ - 1) + X ⟨3 + 2, by omega⟩) at hstep
              omega
            refine claim6_shift_beat 3 2 (by omega) hB h_all2 hnot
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
                have hmul : 9 ≤ (X ⟨3, by omega⟩ - 1) * X ⟨4, by omega⟩ :=
                  Nat.mul_le_mul (show 3 ≤ X ⟨3, by omega⟩ - 1 by omega)
                    (show 3 ≤ X ⟨4, by omega⟩ by omega)
                omega)
              (fun h0 ↦ by
                have heq : (⟨3 - 2, by omega⟩ : Fin (d + 1)) = ⟨1, by omega⟩ := rfl
                rw [heq, h1_eq]; omega)
              (fun h2' ↦ by
                rw [shiftOne_apply_ne X (Fin.ne_of_val_ne (by simp))
                  (Fin.ne_of_val_ne (by simp))]
                have := h_all2 ⟨3 + 2, h2'⟩ (by simp) (by simp; omega); omega)
              (Or.inl ?_)
            have hp1 : seqPrev X ⟨3, by omega⟩ = 3 := by
              rw [seqPrev_of_pos _ (by simp)]; exact h2_eq
            have hn1 : seqNext X ⟨3, by omega⟩ = X ⟨4, by omega⟩ :=
              seqNext_of_lt _ (by simp; omega)
            have hp2 : seqPrev (shiftOne X ⟨3, by omega⟩ ⟨2, by omega⟩) ⟨2, by omega⟩ = 4 := by
              rw [seqPrev_shiftOne_of_pos_of_ne X (by simp) (by simp) (by simp)]
              have heq :
                  (⟨(⟨2, by omega⟩ : Fin (d + 1)).val - 1, by simp; omega⟩ : Fin (d + 1)) =
                    ⟨1, by omega⟩ := rfl
              rw [heq, h1_eq]
            have hn2 : seqNext (shiftOne X ⟨3, by omega⟩ ⟨2, by omega⟩) ⟨2, by omega⟩ =
                X ⟨3, by omega⟩ - 1 := seqNext_shiftOne_pred X (by simp; omega) (by simp)
            rw [hp1, hn1, hp2, hn2]; omega
          by_cases hxsm1_eq : X ⟨s - 1, by omega⟩ = X ⟨s, by omega⟩
          · have hex_t : ∃ (t : ℕ) (ht3 : 3 ≤ t) (hts : t ≤ s - 1),
                (∀ (j : ℕ) (hjt : t ≤ j) (hjs : j ≤ s), X ⟨j, by omega⟩ = X ⟨s, by omega⟩) ∧
                X ⟨t - 1, by omega⟩ ≤ X ⟨s, by omega⟩ - 1 := by
              have hdown : ∀ (k : ℕ) (hk3 : 3 ≤ k) (hks : k ≤ s - 1),
                  (∀ (j : ℕ) (hjk : k ≤ j) (hjs : j ≤ s), X ⟨j, by omega⟩ = X ⟨s, by omega⟩) →
                  ∃ (t : ℕ) (ht3 : 3 ≤ t) (hts : t ≤ s - 1),
                    (∀ (j : ℕ) (hjt : t ≤ j) (hjs : j ≤ s), X ⟨j, by omega⟩ = X ⟨s, by omega⟩) ∧
                    X ⟨t - 1, by omega⟩ ≤ X ⟨s, by omega⟩ - 1 := by
                intro k
                induction k with
                | zero => intro h3; omega
                | succ k ihk =>
                  intro hk3 hks hall
                  by_cases hk3' : k + 1 = 3
                  · refine ⟨3, le_rfl, by omega, fun j hj1 hj2 ↦ hall j (by omega) hj2, ?_⟩
                    have heq2 : (⟨3 - 1, by omega⟩ : Fin (d + 1)) = ⟨2, by omega⟩ := rfl
                    rw [heq2, h2_eq]; omega
                  · by_cases hprev_eq : X ⟨k, by omega⟩ = X ⟨s, by omega⟩
                    · refine ihk (by omega) (by omega) fun j hj1 hj2 ↦ ?_
                      by_cases hjk : j = k
                      · subst hjk; exact hprev_eq
                      · exact hall j (by omega) hj2
                    · have hprev_le : X ⟨k, by omega⟩ ≤ X ⟨s, by omega⟩ - 1 := by
                        have hle := hs_mon k (by omega) (by omega)
                        have := hall (k + 1) le_rfl (by omega)
                        omega
                      have hkm : (⟨k + 1 - 1, by omega⟩ : Fin (d + 1)) = ⟨k, by omega⟩ :=
                        Fin.ext (by simp)
                      exact ⟨k + 1, hk3, hks, hall, by rw [hkm]; exact hprev_le⟩
              exact hdown (s - 1) (by omega) le_rfl fun j hj1 hj2 ↦ by
                by_cases hjs : j = s
                · subst hjs; rfl
                · have hjm : j = s - 1 := by omega
                  subst hjm; exact hxsm1_eq
            obtain ⟨t, ht3, hts, hall_xs, hxtm1_le⟩ := hex_t
            exact claim6_lam4_plateau_beat hd7 hB h_all2 hnot h1_eq h2_eq hdm1_eq4
              hs4 (by omega) hxs_ge4 hs_ge3 hs_mon hs_drop hxs1_ge2 hstep ht3 hts hall_xs hxtm1_le
          · have hxsm1_le : X ⟨s - 1, by omega⟩ ≤ X ⟨s, by omega⟩ - 1 := by
              have := hs_mon (s - 1) (by omega) (by omega)
              have heq : (⟨s - 1 + 1, by omega⟩ : Fin (d + 1)) = ⟨s, by omega⟩ :=
                Fin.ext (by simp; omega)
              rw [heq] at this; omega
            exact claim6_lam4_sharp_peak_beat hd7 hB h_all2 hnot h1_eq h2_eq hdm1_eq4
              hs4 (by omega) hxs_ge4 hs_ge3 hs_mon hs_drop hxs1_ge2 hstep hxsm1_le

end Papers.arxiv_2509_01825
