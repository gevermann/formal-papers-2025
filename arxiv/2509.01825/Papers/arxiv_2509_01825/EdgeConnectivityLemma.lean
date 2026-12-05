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

public import Papers.arxiv_2509_01825.EdgeConnectivityClaims6Peak
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extremal Sequence Uniqueness `Lemma 4.6` (`d \ge 6`, `\lambda \in \{2, 3, 4\}`)

This module completes Claims 6–9 and proves `Lemma 4.6` of Mafunda (`arXiv:2509.01825`,
Section 5): if `X : Fin (d + 1) → ℕ` (`d ≥ 6`, `\lambda \in \{2, 3, 4\}`) satisfies `(B1)`–`(B6)`
and is not beaten by any other `(B1)`–`(B6)` sequence, then `X = X_{n,d}^{\lambda}`. Together with
well-foundedness of `SeqBeats` (`seqPotential_lt_of_seqBeats`), this implies
`f(X) \le f(X_{n,d}^{\lambda})` for every `(B1)`–`(B6)` sequence `X`.

## Main declarations

- `Papers.arxiv_2509_01825.claim6_middle_eq_two`: `X i = 2` for `3 ≤ i.val` and `i.val + 4 ≤ d`
  (`\lambda \in \{3, 4\}`).
- `Papers.arxiv_2509_01825.claim7_lam2_odd`: characterization of `X` when `\lambda = 2` and `d`
  is odd.
- `Papers.arxiv_2509_01825.claim8_lam2_even`: characterization of `X` when `\lambda = 2` and `d`
  is even.
- `Papers.arxiv_2509_01825.claim9_lam34`: characterization of `X` when `\lambda \in \{3, 4\}`.
- `Papers.arxiv_2509_01825.lemma4_6_not_beaten_eq_lambdaExtremalSeq`: **Lemma 4.6**.
- `Papers.arxiv_2509_01825.seqF_le_lambdaExtremalSeq_of_edgeConnLayerSeq`: `f(X) \le
  f(X_{n,d}^{\lambda})`.

## Source correspondence

- Section 5 (`\label{lem4.6}`, Claims 6–9).
-/

@[expose] public section

namespace Papers.arxiv_2509_01825

open SimpleGraph Finset

/-! ### Claim 6 (`\lambda \in \{3, 4\}`) -/

/-- **Claim 6** (repaired under no interior layer of size `1`): For `\lambda \in \{3, 4\}` and
`d ≥ 6`, if `2 ≤ X j` for all `0 < j.val < d`, then every interior layer `3 ≤ i.val ≤ d - 4`
has `X i = 2`. -/
lemma claim6_middle_eq_two {n d lam : ℕ} (hd : 6 ≤ d) (hlam : lam = 3 ∨ lam = 4)
    {X : Fin (d + 1) → ℕ} (hB : EdgeConnLayerSeq n d lam X)
    (h_all2 : ∀ j : Fin (d + 1), 0 < j.val → j.val < d → 2 ≤ X j)
    (hnot : ∀ Y, EdgeConnLayerSeq n d lam Y →
      (∀ j : Fin (d + 1), 0 < j.val → j.val < d → 2 ≤ Y j) → ¬ SeqBeats Y X) :
    ∀ i : Fin (d + 1), 3 ≤ i.val → i.val + 4 ≤ d → X i = 2 := by
  obtain ⟨_, h1_eq, h2_eq⟩ := claim5_prefix hd hlam hB h_all2 hnot
  rcases hlam with rfl | rfl
  · have hstrong : ∀ (m : ℕ) (i : Fin (d + 1)),
        i.val = m → 3 ≤ i.val → i.val + 4 ≤ d → X i = 2 := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro i rfl hi3 hid4
        have hxi_ge2 := h_all2 i (by omega) (by omega)
        by_contra hne2
        have hxi_ge3 : 3 ≤ X i := by omega
        have hprev2 : X ⟨i.val - 1, by omega⟩ = 2 := by
          by_cases h3 : i.val = 3
          · have heq : (⟨i.val - 1, by omega⟩ : Fin (d + 1)) = ⟨2, by omega⟩ :=
              Fin.ext (by simp [h3])
            rw [heq, h2_eq]
          · exact ih (i.val - 1) (by omega) ⟨i.val - 1, by omega⟩ rfl
              (by simp; omega) (by simp; omega)
        let im1 : Fin (d + 1) := ⟨i.val - 1, by omega⟩
        have him1 : im1.val = i.val - 1 := rfl
        have hxi_succ : 3 ≤ X ⟨im1.val + 1, by omega⟩ := by
          have heq : (⟨im1.val + 1, by omega⟩ : Fin (d + 1)) = i :=
            Fin.ext (by dsimp only [im1]; omega)
          rw [heq]; exact hxi_ge3
        have hcl := claim3_prop hd (Or.inl rfl) hB h_all2 hnot
          (i := im1) (by omega) hprev2 hxi_succ
        omega
    intro i hi3 hid4; exact hstrong i.val i rfl hi3 hid4
  · by_cases hd6 : d = 6
    · intro i hi3 hid4; omega
    · have hx3_eq2 := claim6_lam4_x3_eq2 (by omega) hB h_all2 hnot h1_eq h2_eq
      have hstrong : ∀ (m : ℕ) (i : Fin (d + 1)),
          i.val = m → 3 ≤ i.val → i.val + 4 ≤ d → X i = 2 := by
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ih =>
          intro i rfl hi3 hid4
          by_cases h3 : i.val = 3
          · have heq : i = ⟨3, by omega⟩ := Fin.ext h3
            rw [heq, hx3_eq2]
          · have hxi_ge2 := h_all2 i (by omega) (by omega)
            by_contra hne2
            have hxi_ge3 : 3 ≤ X i := by omega
            have hprev2 := ih (i.val - 1) (by omega) ⟨i.val - 1, by omega⟩ rfl
              (by simp; omega) (by simp; omega)
            let im1 : Fin (d + 1) := ⟨i.val - 1, by omega⟩
            have him1 : im1.val = i.val - 1 := rfl
            have hxi_succ : 3 ≤ X ⟨im1.val + 1, by omega⟩ := by
              have heq : (⟨im1.val + 1, by omega⟩ : Fin (d + 1)) = i :=
                Fin.ext (by dsimp only [im1]; omega)
              rw [heq]; exact hxi_ge3
            have hcl := claim3_prop hd (Or.inr rfl) hB h_all2 hnot
              (i := im1) (by omega) hprev2 hxi_succ
            omega
      intro i hi3 hid4; exact hstrong i.val i rfl hi3 hid4

/-! ### Alternating Prefix and Summation Helpers for `\lambda = 2` -/

private lemma alt_one_two_prefix_of_not_beaten {n d : ℕ} (hd : 6 ≤ d)
    {X : Fin (d + 1) → ℕ} (hB : EdgeConnLayerSeq n d 2 X)
    (hnot : ∀ Y, EdgeConnLayerSeq n d 2 Y → ¬ SeqBeats Y X) :
    ∀ i : Fin (d + 1), i.val + 4 ≤ d → X i = if Even i.val then 1 else 2 := by
  have hstrong : ∀ (m : ℕ) (i : Fin (d + 1)),
      i.val = m → i.val + 4 ≤ d → X i = if Even i.val then 1 else 2 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro i rfl hid4
      rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ 2 ≤ i.val) with h0 | h1 | h2
      · have heq : i = 0 := Fin.ext h0
        rw [heq, hB.b1]; simp
      · have heq : i = ⟨1, by omega⟩ := Fin.ext h1
        have hp0 : X ⟨(⟨1, by omega⟩ : Fin (d + 1)).val - 1, by dsimp only; omega⟩ = 1 := hB.b1
        rw [heq, claim1_eq_lam hd le_rfl hB hnot (by simp) (by dsimp only; omega) hp0]
        simp
      · rcases Nat.even_or_odd i.val with hev | hod
        · rw [ite_eq_left hev]
          have hodd_m1 : ¬ Even (i.val - 1) := by
            obtain ⟨t, ht⟩ := hev
            exact Nat.not_even_iff_odd.mpr ⟨t - 1, by omega⟩
          have hp2 : X ⟨i.val - 1, by omega⟩ = 2 := by
            rw [ih (i.val - 1) (by omega) ⟨i.val - 1, by omega⟩ rfl (by dsimp only; omega)]
            simp only [ite_eq_right hodd_m1]
          exact claim2_eq_one hd hB hnot (by omega) hid4 hp2
        · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hod)]
          have hev_m1 : Even (i.val - 1) := by
            obtain ⟨t, ht⟩ := hod; exact ⟨t, by omega⟩
          have hp1 : X ⟨i.val - 1, by omega⟩ = 1 := by
            rw [ih (i.val - 1) (by omega) ⟨i.val - 1, by omega⟩ rfl (by dsimp only; omega)]
            simp only [ite_eq_left hev_m1]
          exact claim1_eq_lam hd le_rfl hB hnot (by omega) (by omega) hp1
  intro i hid4; exact hstrong i.val i rfl hid4

private lemma sum_prefix_alt_one_two {N : ℕ} (f : Fin N → ℕ) :
    ∀ (m : ℕ), 2 * m ≤ N →
      (∀ i : Fin N, i.val < 2 * m → f i = if Even i.val then 1 else 2) →
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < 2 * m), f i = 3 * m
  | 0, _, _ => by simp
  | m + 1, hm, hf => by
    let j0 : Fin N := ⟨2 * m, by omega⟩
    let j1 : Fin N := ⟨2 * m + 1, by omega⟩
    let F0 := Finset.univ.filter (fun i : Fin N ↦ i.val < 2 * m)
    let F1 := Finset.univ.filter (fun i : Fin N ↦ i.val < 2 * (m + 1))
    have hF1 : F1 = insert j1 (insert j0 F0) := by
      ext x
      simp only [F1, F0, j0, j1, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Fin.ext_iff]
      omega
    have hj1_not : j1 ∉ insert j0 F0 := by simp [F0, j0, j1, Fin.ext_iff]
    have hj0_not : j0 ∉ F0 := by simp [F0, j0]
    have hrec : ∑ i ∈ F0, f i = 3 * m :=
      sum_prefix_alt_one_two f m (by omega) (fun i hi ↦ hf i (by omega))
    have hj0_val : f j0 = 1 := by
      rw [hf j0 (by simp [j0]), ite_eq_left ⟨m, by simp [j0]; omega⟩]
    have hj1_val : f j1 = 2 := by
      rw [hf j1 (by simp [j1]; omega), ite_eq_right (by simp [j1])]
    change ∑ i ∈ F1, f i = 3 * (m + 1)
    rw [hF1, Finset.sum_insert hj1_not, Finset.sum_insert hj0_not, hj1_val, hj0_val, hrec]
    ring

/-! ### Claim 7 (`\lambda = 2`, `d` odd) -/

private lemma sum_fin3_2k3 {k : ℕ} (f : Fin (2 * k + 8) → ℕ) :
    ∑ j ∈ ({⟨2 * k + 3, by omega⟩, ⟨2 * k + 4, by omega⟩, ⟨2 * k + 5, by omega⟩} :
      Finset (Fin (2 * k + 7))), f j.castSucc * f j.succ =
      f ⟨2 * k + 3, by omega⟩ * f ⟨2 * k + 4, by omega⟩ +
      f ⟨2 * k + 4, by omega⟩ * f ⟨2 * k + 5, by omega⟩ +
      f ⟨2 * k + 5, by omega⟩ * f ⟨2 * k + 6, by omega⟩ := by
  rw [Finset.sum_insert (by simp [Fin.ext_iff]),
    Finset.sum_pair (Fin.ne_of_val_ne (by simp))]
  simp only [Fin.castSucc_mk, Fin.succ_mk]
  ring

/-- **Claim 7**: If `\lambda = 2` and `d ≥ 6` is odd, any `(B1)`–`(B6)` sequence not beaten by any
other `(B1)`–`(B6)` sequence equals `X_{n,d}^{2}`. -/
lemma claim7_lam2_odd {n d : ℕ} (hd : 6 ≤ d) (hodd : Odd d)
    {X : Fin (d + 1) → ℕ} (hB : EdgeConnLayerSeq n d 2 X)
    (hnot : ∀ Y, EdgeConnLayerSeq n d 2 Y → ¬ SeqBeats Y X) :
    X = lambdaExtremalSeq n d 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k + 7 := by
    obtain ⟨t, ht⟩ := hodd; refine ⟨t - 3, by omega⟩
  have halt : ∀ i : Fin (2 * k + 8), i.val ≤ 2 * k + 3 → X i = if Even i.val then 1 else 2 :=
    fun i hi ↦ alt_one_two_prefix_of_not_beaten hd hB hnot i (by omega)
  have hlast : X (Fin.last (2 * k + 7)) = 1 := hB.b6
  have hdm4_eq2 : X ⟨2 * k + 3, by omega⟩ = 2 := by
    rw [halt ⟨2 * k + 3, by omega⟩ (by simp)]
    have hnot_ev : ¬ Even (2 * k + 3) := Nat.not_even_iff_odd.mpr ⟨k + 1, by omega⟩
    simp [hnot_ev]
  have hpen_ge2 : 2 ≤ X ⟨2 * k + 6, by omega⟩ := by
    have hb4 := hB.b4 ⟨2 * k + 6, by omega⟩
    have hc : (⟨2 * k + 6, by omega⟩ : Fin (2 * k + 7)).castSucc = ⟨2 * k + 6, by omega⟩ := rfl
    have hs : (⟨2 * k + 6, by omega⟩ : Fin (2 * k + 7)).succ = Fin.last (2 * k + 7) := rfl
    rw [hc, hs, hlast, mul_one] at hb4; exact hb4
  have hpen_eq2 : X ⟨2 * k + 6, by omega⟩ = 2 := by
    by_contra hne2
    let p : Fin (2 * k + 8) := ⟨2 * k + 6, by omega⟩
    let q : Fin (2 * k + 8) := ⟨2 * k + 4, by omega⟩
    have hpq : p ≠ q := Fin.ne_of_val_ne (by simp [p, q])
    have hB' : EdgeConnLayerSeq n (2 * k + 7) 2 (shiftOne X p q) := by
      refine edgeConnLayerSeq_shiftOne (by omega) hB (by dsimp only [p]; omega)
        (by dsimp only [p]; omega) (by dsimp only [q]; omega) (by dsimp only [q]; omega)
        hpq (by dsimp only [p]; omega) ?_ ?_ ?_ ?_
      · have heq : (⟨p.val - 1, by dsimp only [p]; omega⟩ : Fin (2 * k + 8)) =
            ⟨2 * k + 5, by omega⟩ := rfl
        rw [heq]
        have := edgeConnLayerSeq_pos (by omega) hB ⟨2 * k + 5, by omega⟩
        have hmul : 2 ≤ X ⟨2 * k + 5, by omega⟩ * (X p - 1) :=
          Nat.mul_le_mul (show 1 ≤ X ⟨2 * k + 5, by omega⟩ by omega)
            (show 2 ≤ X p - 1 by dsimp only [p]; omega)
        omega
      · have heq : (⟨p.val + 1, by dsimp only [p]; omega⟩ : Fin (2 * k + 8)) =
            Fin.last (2 * k + 7) := rfl
        rw [heq, hlast]; dsimp only [p]; omega
      · intro h0
        have := edgeConnLayerSeq_pos (by omega) hB ⟨p.val - 2, by dsimp only [p]; omega⟩
        dsimp only [p]; omega
      · intro h2'; simp only [p] at h2'; omega
    have hbeat : SeqBeats (shiftOne X p q) X := by
      refine seqBeats_shiftOne_of_lt hpq (by dsimp only [p]; omega) ?_
      have hp1 : seqPrev X p = X ⟨2 * k + 5, by omega⟩ := by
        rw [seqPrev_of_pos _ (by dsimp only [p]; omega)]
        exact congrArg X (Fin.ext (by dsimp only [p]; omega))
      have hn1 : seqNext X p = 1 := by
        rw [seqNext_of_lt _ (by dsimp only [p]; omega)]; exact hlast
      have hp2 : seqPrev (shiftOne X p q) q = 2 := by
        rw [seqPrev_shiftOne_of_pos_of_ne X (by dsimp only [q]; omega)
          (by dsimp only [p, q]; omega) (by dsimp only [p, q]; omega)]
        have heq : (⟨q.val - 1, by dsimp only [q]; omega⟩ : Fin (2 * k + 8)) =
            ⟨2 * k + 3, by omega⟩ := rfl
        rw [heq, hdm4_eq2]
      have hn2 : seqNext (shiftOne X p q) q = X ⟨2 * k + 5, by omega⟩ :=
        seqNext_shiftOne_of_lt_of_ne X (by dsimp only [q]; omega)
          (by dsimp only [p, q]; omega) (by dsimp only [p, q]; omega)
      rw [hp1, hn1, hp2, hn2]; omega
    exact hnot _ hB' hbeat
  let ia : Fin (2 * k + 8) := ⟨2 * k + 4, by omega⟩
  let ib : Fin (2 * k + 8) := ⟨2 * k + 5, by omega⟩
  let ip : Fin (2 * k + 8) := ⟨2 * k + 6, by omega⟩
  let il : Fin (2 * k + 8) := ⟨2 * k + 7, by omega⟩
  have hlast' : X il = 1 := hlast
  let S : Finset (Fin (2 * k + 8)) := {ia, ib, ip, il}
  have hsum_eq : 3 * k + 9 + X ia + X ib = n := by
    have hS : ∑ i ∈ S, X i = X ia + X ib + 2 + 1 := by
      dsimp only [S]
      rw [Finset.sum_insert (by simp [ia, ib, ip, il, Fin.ext_iff]),
        Finset.sum_insert (by simp [ib, ip, il, Fin.ext_iff]),
        Finset.sum_pair (Fin.ne_of_val_ne (by simp [ip, il])), hpen_eq2, hlast']
      ring
    have hcomp : Finset.univ \ S =
        Finset.univ.filter (fun i : Fin (2 * k + 8) ↦ i.val < 2 * (k + 2)) := by
      ext x
      simp only [S, ia, ib, ip, il, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, true_and, not_or, Finset.mem_filter, Fin.ext_iff]
      have hx := x.isLt; omega
    have htot := hB.b2
    rw [← Finset.sum_sdiff (Finset.subset_univ S), hS, hcomp,
      sum_prefix_alt_one_two X (k + 2) (by omega) (fun i hi ↦ halt i (by omega))] at htot
    omega
  have ha_pos : 1 ≤ X ia := edgeConnLayerSeq_pos (by omega) hB ia
  have hb_pos : 1 ≤ X ib := edgeConnLayerSeq_pos (by omega) hB ib
  have hab_prod : 2 ≤ X ia * X ib := hB.b4 ⟨2 * k + 4, by omega⟩
  have ha_le_b : X ia ≤ X ib := by
    by_contra hgt
    let X' : Fin (2 * k + 8) → ℕ := fun j ↦
      if j = ia then X ib else if j = ib then X ia else X j
    have hiab : ia ≠ ib := Fin.ne_of_val_ne (by simp [ia, ib])
    have hX'a : X' ia = X ib := by dsimp [X']; rw [ite_eq_left rfl]
    have hX'b : X' ib = X ia := by dsimp [X']; rw [ite_eq_right hiab.symm, ite_eq_left rfl]
    have hX'out : ∀ j, j ≠ ia → j ≠ ib → X' j = X j := by
      intro j h1 h2; dsimp [X']; rw [ite_eq_right h1, ite_eq_right h2]
    have hsum' : ∑ j : Fin (2 * k + 8), X' j = n := by
      let T : Finset (Fin (2 * k + 8)) := {ia, ib}
      have h1 := Finset.sum_sdiff (Finset.subset_univ T) (f := X')
      have h2 := Finset.sum_sdiff (Finset.subset_univ T) (f := X)
      have hc : ∑ j ∈ Finset.univ \ T, X' j = ∑ j ∈ Finset.univ \ T, X j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp only [T, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        exact hX'out j hj.2.1 hj.2.2
      have hT1 : ∑ j ∈ T, X' j = X ib + X ia := by
        dsimp [T]; rw [Finset.sum_pair hiab, hX'a, hX'b]
      have hT2 : ∑ j ∈ T, X j = X ia + X ib := by
        dsimp [T]; rw [Finset.sum_pair hiab]
      rw [← h1, hc, hT1, Nat.add_comm (X ib), ← hT2, h2, hB.b2]
    have hB' : EdgeConnLayerSeq n (2 * k + 7) 2 X' :=
      { b1 := by rw [hX'out 0 (Fin.ne_of_val_ne (by simp [ia])) (Fin.ne_of_val_ne (by simp
        [ib])), hB.b1]
        b2 := hsum'
        b3 := by
          intro r _ _ j _
          have hj := edgeConnLayerSeq_pos (by omega) hB j
          dsimp [X']; split_ifs <;> omega
        b4 := by
          intro j
          have hj_lt := j.isLt
          by_cases h1 : j.val = 2 * k + 3
          · have hcs : j.castSucc = ⟨2 * k + 3, by omega⟩ := Fin.ext h1
            have hsu : j.succ = ia := Fin.ext (by simp [ia, h1])
            rw [hcs, hsu,
              hX'out _ (Fin.ne_of_val_ne (by simp [ia])) (Fin.ne_of_val_ne (by simp [ib])),
              hdm4_eq2, hX'a]; omega
          · by_cases h2 : j.val = 2 * k + 4
            · have hcs : j.castSucc = ia := Fin.ext h2
              have hsu : j.succ = ib := Fin.ext (by simp [ib, h2])
              rw [hcs, hsu, hX'a, hX'b, Nat.mul_comm]; exact hab_prod
            · by_cases h3 : j.val = 2 * k + 5
              · have hcs : j.castSucc = ib := Fin.ext h3
                have hsu : j.succ = ip := Fin.ext (by simp [ip, h3])
                rw [hcs, hsu, hX'b, hX'out ip (Fin.ne_of_val_ne (by simp [ia, ip]))
                  (Fin.ne_of_val_ne (by simp [ib, ip])), hpen_eq2]; omega
              · rw [hX'out j.castSucc (Fin.ne_of_val_ne (by simp [ia]; omega))
                    (Fin.ne_of_val_ne (by simp [ib]; omega)),
                  hX'out j.succ (Fin.ne_of_val_ne (by simp [ia]; omega))
                    (Fin.ne_of_val_ne (by simp [ib]; omega))]
                exact hB.b4 j
        b5 := by
          intro j
          have hj_lt := j.isLt
          by_cases h0 : j.val = 0
          · have : j = 0 := Fin.ext h0; rw [this]
            have hp : seqPrev X' 0 = 0 := seqPrev_zero X'
            have hn' : seqNext X' 0 = 2 := by
              rw [seqNext_of_lt _ (by simp),
                hX'out _ (Fin.ne_of_val_ne (by simp [ia])) (Fin.ne_of_val_ne (by simp [ib]))]
              exact halt ⟨1, by omega⟩ (by simp)
            rw [hp, hn']
          · by_cases hl : j.val = 2 * k + 7
            · have : j = il := Fin.ext hl; rw [this]
              have hp : seqPrev X' il = 2 := by
                rw [seqPrev_of_pos _ (by dsimp only [il]; omega)]
                have heq : (⟨il.val - 1, by dsimp only [il]; omega⟩ : Fin (2 * k + 8)) = ip := rfl
                rw [heq, hX'out ip (Fin.ne_of_val_ne (by simp [ia, ip]))
                  (Fin.ne_of_val_ne (by simp [ib, ip])), hpen_eq2]
              have hn' : seqNext X' il = 0 := seqNext_last X'
              rw [hp, hn']
            · have hp_pos : 1 ≤ seqPrev X' j := by
                rw [seqPrev_of_pos _ (by omega)]
                have := edgeConnLayerSeq_pos (by omega) hB ⟨j.val - 1, by omega⟩
                dsimp [X']; split_ifs <;> omega
              have hn_pos : 1 ≤ seqNext X' j := by
                rw [seqNext_of_lt _ (by omega)]
                have := edgeConnLayerSeq_pos (by omega) hB ⟨j.val + 1, by omega⟩
                dsimp [X']; split_ifs <;> omega
              omega
        b6 := by
          rw [show Fin.last (2 * k + 7) = il from rfl,
            hX'out il (Fin.ne_of_val_ne (by simp [ia, il]))
              (Fin.ne_of_val_ne (by simp [ib, il])), hlast'] }
    have hbeat : SeqBeats X' X := by
      let T : Finset (Fin (2 * k + 8)) := {ia, ib}
      have hf_eq : seqF X' = seqF X := by
        let U : Finset (Fin (2 * k + 7)) :=
          {⟨2 * k + 3, by omega⟩, ⟨2 * k + 4, by omega⟩, ⟨2 * k + 5, by omega⟩}
        have h1 := Finset.sum_sdiff (Finset.subset_univ U)
          (f := fun j : Fin (2 * k + 7) ↦ X' j.castSucc * X' j.succ)
        have h2 := Finset.sum_sdiff (Finset.subset_univ U)
          (f := fun j : Fin (2 * k + 7) ↦ X j.castSucc * X j.succ)
        have hc : ∑ j ∈ Finset.univ \ U, X' j.castSucc * X' j.succ =
            ∑ j ∈ Finset.univ \ U, X j.castSucc * X j.succ := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp only [U, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
            not_or, Fin.ext_iff] at hj
          rw [hX'out j.castSucc (Fin.ne_of_val_ne (by simp [ia]; omega))
                (Fin.ne_of_val_ne (by simp [ib]; omega)),
              hX'out j.succ (Fin.ne_of_val_ne (by simp [ia]; omega))
                (Fin.ne_of_val_ne (by simp [ib]; omega))]
        have hU1 : ∑ j ∈ U, X' j.castSucc * X' j.succ =
            2 * X ib + X ib * X ia + X ia * 2 := by
          dsimp only [U]
          rw [sum_fin3_2k3 X',
            hX'out _ (Fin.ne_of_val_ne (by simp [ia])) (Fin.ne_of_val_ne (by simp [ib])),
            hX'out ip (Fin.ne_of_val_ne (by simp [ia, ip])) (Fin.ne_of_val_ne (by simp [ib, ip])),
            hdm4_eq2, hpen_eq2, hX'a, hX'b]
        have hU2 : ∑ j ∈ U, X j.castSucc * X j.succ =
            2 * X ia + X ia * X ib + X ib * 2 := by
          dsimp only [U]
          rw [sum_fin3_2k3 X, hdm4_eq2, hpen_eq2]
        rw [seqF_def, seqF_def, ← h1, ← h2, hc, hU1, hU2]; ring
      have hg_lt : seqG X < seqG X' := by
        rw [seqG_def, seqG_def]
        have h1 := Finset.sum_sdiff (Finset.subset_univ T) (f :=
          fun j : Fin (2 * k + 8) ↦ j.val * X' j)
        have h2 := Finset.sum_sdiff (Finset.subset_univ T) (f :=
          fun j : Fin (2 * k + 8) ↦ j.val * X j)
        have hc : ∑ j ∈ Finset.univ \ T, j.val * X' j = ∑ j ∈ Finset.univ \ T, j.val * X j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp only [T, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          rw [hX'out j hj.2.1 hj.2.2]
        have hT1 : ∑ j ∈ T, j.val * X' j = (2 * k + 4) * X ib + (2 * k + 5) * X ia := by
          dsimp [T]; rw [Finset.sum_pair hiab, hX'a, hX'b]
        have hT2 : ∑ j ∈ T, j.val * X j = (2 * k + 4) * X ia + (2 * k + 5) * X ib := by
          dsimp [T]; rw [Finset.sum_pair hiab]
        rw [← h1, ← h2, hc, hT1, hT2]
        zify; nlinarith
      exact Or.inr ⟨hf_eq.symm, hg_lt⟩
    exact hnot _ hB' hbeat
  have hb_le_a1 : X ib ≤ X ia + 1 := by
    by_contra hgt
    have hba : ib ≠ ia := Fin.ne_of_val_ne (by simp [ia, ib])
    have hB' : EdgeConnLayerSeq n (2 * k + 7) 2 (shiftOne X ib ia) := by
      refine edgeConnLayerSeq_shiftOne (by omega) hB (by dsimp only [ib]; omega)
        (by dsimp only [ib]; omega) (by dsimp only [ia]; omega)
        (by dsimp only [ia]; omega) hba (by omega) ?_ ?_ ?_ ?_
      · have heq : (⟨ib.val - 1, by dsimp only [ib]; omega⟩ : Fin (2 * k + 8)) = ia := rfl
        rw [heq]
        have hmul : 2 ≤ X ia * (X ib - 1) :=
          Nat.mul_le_mul (show 1 ≤ X ia by omega) (show 2 ≤ X ib - 1 by omega)
        omega
      · have heq : (⟨ib.val + 1, by dsimp only [ib]; omega⟩ : Fin (2 * k + 8)) = ip := rfl
        rw [heq, hpen_eq2]; omega
      · intro h0
        have heq : (⟨ib.val - 2, by dsimp only [ib]; omega⟩ : Fin (2 * k + 8)) =
            ⟨2 * k + 3, by omega⟩ := rfl
        rw [heq, hdm4_eq2]; omega
      · intro h2'
        have heq : (⟨ib.val + 2, h2'⟩ : Fin (2 * k + 8)) = il := rfl
        rw [heq, shiftOne_apply_ne X (Fin.ne_of_val_ne (by simp [ib, il]))
          (Fin.ne_of_val_ne (by simp [ia, il])), hlast']
        omega
    have hbeat : SeqBeats (shiftOne X ib ia) X := by
      refine seqBeats_shiftOne_of_lt hba (by omega) ?_
      have hp1 : seqPrev X ib = X ia := seqPrev_of_pos _ (by dsimp only [ib]; omega)
      have hn1 : seqNext X ib = 2 := by
        rw [seqNext_of_lt _ (by dsimp only [ib]; omega)]; exact hpen_eq2
      have hp2 : seqPrev (shiftOne X ib ia) ia = 2 := by
        rw [seqPrev_shiftOne_of_pos_of_ne X (by dsimp only [ia]; omega)
          (by dsimp only [ia, ib]; omega) (by dsimp only [ia, ib]; omega)]
        have heq : (⟨ia.val - 1, by dsimp only [ia]; omega⟩ : Fin (2 * k + 8)) =
            ⟨2 * k + 3, by omega⟩ := rfl
        rw [heq, hdm4_eq2]
      have hn2 : seqNext (shiftOne X ib ia) ia = X ib - 1 :=
        seqNext_shiftOne_pred X (by dsimp only [ia]; omega) (by dsimp only [ia, ib])
      rw [hp1, hn1, hp2, hn2]; omega
    exact hnot _ hB' hbeat
  have ha_val : X ia = (2 * n - 3 * (2 * k + 7) + 3) / 4 := by omega
  have hb_val : X ib = (2 * n - 3 * (2 * k + 7) + 5) / 4 := by omega
  ext i
  have hi := i.isLt
  rw [lambdaExtremalSeq_apply]
  rw [ite_eq_left rfl, ite_eq_left hodd]
  by_cases h_last : i.val = 2 * k + 7
  · rw [ite_eq_left h_last]
    have : i = il := Fin.ext h_last
    rw [this, hlast']
  · rw [ite_eq_right h_last]
    by_cases h_pen : i.val + 1 = 2 * k + 7
    · rw [ite_eq_left h_pen]
      have : i = ip := Fin.ext (by dsimp only [ip]; omega)
      rw [this, hpen_eq2]
    · rw [ite_eq_right h_pen]
      by_cases h_a : i.val + 3 = 2 * k + 7
      · rw [ite_eq_left h_a]
        have : i = ia := Fin.ext (by dsimp only [ia]; omega)
        rw [this, ha_val]
      · rw [ite_eq_right h_a]
        by_cases h_b : i.val + 2 = 2 * k + 7
        · rw [ite_eq_left h_b]
          have : i = ib := Fin.ext (by dsimp only [ib]; omega)
          rw [this, hb_val]
        · rw [ite_eq_right h_b]
          exact halt i (by omega)

/-! ### Claim 8 (`\lambda = 2`, `d` even) -/

/-- **Claim 8**: If `\lambda = 2` and `d ≥ 6` is even, any `(B1)`–`(B6)` sequence not beaten by any
other `(B1)`–`(B6)` sequence equals `X_{n,d}^{2}` (with the corrected formula `(2n - 3d + 4)/2`
for `n_{d-2} + n_{d-1}`). -/
lemma claim8_lam2_even {n d : ℕ} (hd : 6 ≤ d) (heven : Even d)
    {X : Fin (d + 1) → ℕ} (hB : EdgeConnLayerSeq n d 2 X)
    (hnot : ∀ Y, EdgeConnLayerSeq n d 2 Y → ¬ SeqBeats Y X) :
    X = lambdaExtremalSeq n d 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k + 6 := by
    obtain ⟨t, ht⟩ := heven; refine ⟨t - 3, by omega⟩
  have hnot_odd : ¬ Odd (2 * k + 6) := Nat.not_odd_iff_even.mpr heven
  have halt2 : ∀ i : Fin (2 * k + 7), i.val ≤ 2 * k + 2 → X i = if Even i.val then 1 else 2 :=
    fun i hi ↦ alt_one_two_prefix_of_not_beaten hd hB hnot i (by omega)
  have hdm3_eq2 : X ⟨2 * k + 3, by omega⟩ = 2 := by
    have hp1 : X ⟨2 * k + 2, by omega⟩ = 1 := by
      rw [halt2 ⟨2 * k + 2, by omega⟩ (by simp)]
      exact ite_eq_left ⟨k + 1, by ring⟩
    exact claim1_eq_lam hd le_rfl hB hnot (i := ⟨2 * k + 3, by omega⟩)
      (by simp) (by simp) hp1
  have halt3 : ∀ i : Fin (2 * k + 7), i.val ≤ 2 * k + 3 → X i = if Even i.val then 1 else 2 := by
    intro i hi
    by_cases h3 : i.val = 2 * k + 3
    · have : i = ⟨2 * k + 3, by omega⟩ := Fin.ext h3
      rw [this, hdm3_eq2]
      exact (ite_eq_right (Nat.not_even_iff_odd.mpr ⟨k + 1, by ring⟩)).symm
    · exact halt2 i (by omega)
  have hlast : X (Fin.last (2 * k + 6)) = 1 := hB.b6
  let ia : Fin (2 * k + 7) := ⟨2 * k + 4, by omega⟩
  let ib : Fin (2 * k + 7) := ⟨2 * k + 5, by omega⟩
  let il : Fin (2 * k + 7) := ⟨2 * k + 6, by omega⟩
  have hlast' : X il = 1 := hlast
  obtain ⟨S, hS_def⟩ : ∃ S : Finset (Fin (2 * k + 7)), S = {ia, ib, il} := ⟨_, rfl⟩
  have hsum_eq : 3 * k + 7 + X ia + X ib = n := by
    have hS : ∑ i ∈ S, X i = X ia + X ib + 1 := by
      rw [hS_def, Finset.sum_insert (by simp [ia, ib, il, Fin.ext_iff]),
        Finset.sum_pair (Fin.ne_of_val_ne (by dsimp only [ib, il]; omega)), hlast']
      ring
    have hcomp : Finset.univ \ S =
        Finset.univ.filter (fun i : Fin (2 * k + 7) ↦ i.val < 2 * (k + 2)) := by
      ext x
      rw [hS_def]
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, true_and, not_or, Finset.mem_filter, Fin.ext_iff]
      dsimp only [ia, ib, il]
      have hx := x.isLt; omega
    have htot := hB.b2
    rw [← Finset.sum_sdiff (Finset.subset_univ S), hS, hcomp,
      sum_prefix_alt_one_two X (k + 2) (by omega) (fun i hi ↦ halt3 i (by omega))] at htot
    omega
  have ha_pos : 1 ≤ X ia := edgeConnLayerSeq_pos (by omega) hB ia
  have hb_ge2 : 2 ≤ X ib := by
    have hb4 := hB.b4 ⟨2 * k + 5, by omega⟩
    have hc : (⟨2 * k + 5, by omega⟩ : Fin (2 * k + 6)).castSucc = ib := rfl
    have hs : (⟨2 * k + 5, by omega⟩ : Fin (2 * k + 6)).succ = il := rfl
    rw [hc, hs, hlast', mul_one] at hb4; exact hb4
  have hab_vals :
      X ia = (if 2 * n = 3 * (2 * k + 6) + 2 then 1 else (2 * n - 3 * (2 * k + 6) + 6) / 4) ∧
      X ib = (if 2 * n = 3 * (2 * k + 6) + 2 then 2 else (2 * n - 3 * (2 * k + 6) + 4) / 4) := by
    by_cases heq1 : 2 * n = 3 * (2 * k + 6) + 2
    · simp only [heq1, ↓reduceIte]; omega
    · simp only [heq1, ↓reduceIte]
      have hb_le_a : X ib ≤ X ia := by
        by_contra hgt
        have hba : ib ≠ ia := Fin.ne_of_val_ne (by dsimp only [ia, ib]; omega)
        have hB' : EdgeConnLayerSeq n (2 * k + 6) 2 (shiftOne X ib ia) := by
          refine edgeConnLayerSeq_shiftOne (by omega) hB (by dsimp only [ib]; omega)
            (by dsimp only [ib]; omega) (by dsimp only [ia]; omega)
            (by dsimp only [ia]; omega) hba (by omega) ?_ ?_ ?_ ?_
          · have heq : (⟨ib.val - 1, by dsimp only [ib]; omega⟩ : Fin (2 * k + 7)) = ia :=
              Fin.ext (by dsimp only [ia, ib]; omega)
            rw [heq]
            have hmul : 2 ≤ X ia * (X ib - 1) :=
              Nat.mul_le_mul (show 1 ≤ X ia by omega) (show 2 ≤ X ib - 1 by omega)
            omega
          · have heq : (⟨ib.val + 1, by dsimp only [ib]; omega⟩ : Fin (2 * k + 7)) = il := rfl
            rw [heq, hlast']; omega
          · intro h0
            have heq : (⟨ib.val - 2, by dsimp only [ib]; omega⟩ : Fin (2 * k + 7)) =
                ⟨2 * k + 3, by omega⟩ :=
              Fin.ext (by dsimp only [ib]; omega)
            rw [heq, hdm3_eq2]; omega
          · intro h2'; dsimp only [ib] at h2'; omega
        have hbeat : SeqBeats (shiftOne X ib ia) X := by
          refine seqBeats_shiftOne_of_lt hba (by omega) ?_
          have hp1 : seqPrev X ib = X ia := seqPrev_of_pos _ (by dsimp only [ib]; omega)
          have hn1 : seqNext X ib = 1 := by
            rw [seqNext_of_lt _ (by dsimp only [ib]; omega)]; exact hlast'
          have hp2 : seqPrev (shiftOne X ib ia) ia = 2 := by
            rw [seqPrev_shiftOne_of_pos_of_ne X (by dsimp only [ia]; omega)
              (by dsimp only [ia, ib]; omega) (by dsimp only [ia, ib]; omega)]
            have heq : (⟨ia.val - 1, by dsimp only [ia]; omega⟩ : Fin (2 * k + 7)) =
                ⟨2 * k + 3, by omega⟩ := Fin.ext (by dsimp only [ia]; omega)
            rw [heq, hdm3_eq2]
          have hn2 : seqNext (shiftOne X ib ia) ia = X ib - 1 :=
            seqNext_shiftOne_pred X (by dsimp only [ia]; omega) (by dsimp only [ia, ib])
          rw [hp1, hn1, hp2, hn2]; omega
        exact hnot _ hB' hbeat
      have ha_le_b1 : X ia ≤ X ib + 1 := by
        by_contra hgt
        have hab : ia ≠ ib := Fin.ne_of_val_ne (by dsimp only [ia, ib]; omega)
        have hB' : EdgeConnLayerSeq n (2 * k + 6) 2 (shiftOne X ia ib) := by
          refine edgeConnLayerSeq_shiftOne (by omega) hB (by dsimp only [ia]; omega)
            (by dsimp only [ia]; omega) (by dsimp only [ib]; omega)
            (by dsimp only [ib]; omega) hab (by omega) ?_ ?_ ?_ ?_
          · have heq : (⟨ia.val - 1, by dsimp only [ia]; omega⟩ : Fin (2 * k + 7)) =
                ⟨2 * k + 3, by omega⟩ :=
              Fin.ext (by dsimp only [ia]; omega)
            rw [heq, hdm3_eq2]; omega
          · have heq : (⟨ia.val + 1, by dsimp only [ia]; omega⟩ : Fin (2 * k + 7)) = ib := rfl
            rw [heq]
            have hmul : 6 ≤ (X ia - 1) * X ib :=
              Nat.mul_le_mul (show 3 ≤ X ia - 1 by omega) (show 2 ≤ X ib by omega)
            omega
          · intro h0
            have := edgeConnLayerSeq_pos (by omega) hB ⟨ia.val - 2, by dsimp only [ia]; omega⟩
            omega
          · intro h2'
            have heq : (⟨ia.val + 2, h2'⟩ : Fin (2 * k + 7)) = il := rfl
            rw [heq, shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp only [ia, il]; omega))
              (Fin.ne_of_val_ne (by dsimp only [ib, il]; omega)), hlast']
            omega
        have hbeat : SeqBeats (shiftOne X ia ib) X := by
          refine seqBeats_shiftOne_of_le_and_lt hab (by omega) (by dsimp only [ia, ib]; omega) ?_
          have hp1 : seqPrev X ia = 2 := by
            rw [seqPrev_of_pos _ (by dsimp only [ia]; omega)]; exact hdm3_eq2
          have hn1 : seqNext X ia = X ib := seqNext_of_lt _ (by dsimp only [ia]; omega)
          have hp2 : seqPrev (shiftOne X ia ib) ib = X ia - 1 :=
            seqPrev_shiftOne_succ X (by dsimp only [ib]; omega) (by dsimp only [ia, ib])
          have hn2 : seqNext (shiftOne X ia ib) ib = 1 := by
            rw [seqNext_shiftOne_of_lt_of_ne X (by dsimp only [ib]; omega)
              (by dsimp only [ia, ib]; omega) (by dsimp only [ia, ib]; omega)]
            have heq : (⟨ib.val + 1, by dsimp only [ib]; omega⟩ : Fin (2 * k + 7)) = il := rfl
            rw [heq, hlast']
          rw [hp1, hn1, hp2, hn2]; omega
        exact hnot _ hB' hbeat
      constructor <;> omega
  ext i
  have hi := i.isLt
  rw [lambdaExtremalSeq_apply]
  rw [ite_eq_left rfl, ite_eq_right hnot_odd]
  by_cases h_last : i.val = 2 * k + 6
  · rw [ite_eq_left h_last]
    have : i = il := Fin.ext h_last
    rw [this, hlast']
  · rw [ite_eq_right h_last]
    by_cases h_a : i.val + 2 = 2 * k + 6
    · rw [ite_eq_left h_a]
      have : i = ia := Fin.ext (by dsimp only [ia]; omega)
      rw [this, hab_vals.1]
    · rw [ite_eq_right h_a]
      by_cases h_b : i.val + 1 = 2 * k + 6
      · rw [ite_eq_left h_b]
        have : i = ib := Fin.ext (by dsimp only [ib]; omega)
        rw [this, hab_vals.2]
      · rw [ite_eq_right h_b]
        exact halt3 i (by omega)

/-! ### Claim 9 (`\lambda \in \{3, 4\}`) -/

private lemma sum_mid_eq_two {d : ℕ} (hd : 6 ≤ d) (X : Fin (d + 1) → ℕ)
    (hmid : ∀ i : Fin (d + 1), 3 ≤ i.val → i.val + 4 ≤ d → X i = 2) :
    ∀ (m : ℕ), 3 ≤ m → m + 4 ≤ d →
      ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) ↦ 3 ≤ i.val ∧ i.val ≤ m), X i =
        2 * (m - 2)
  | 0, hm3, _ => by omega
  | m + 1, hm3, hmd => by
    by_cases h3 : m + 1 = 3
    · have hm2 : m = 2 := by omega
      subst hm2
      let i3 : Fin (d + 1) := ⟨3, by omega⟩
      have hF : Finset.univ.filter (fun i : Fin (d + 1) ↦ 3 ≤ i.val ∧ i.val ≤ 3) = {i3} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        dsimp only [i3]
        omega
      rw [hF, Finset.sum_singleton, hmid i3 (by dsimp only [i3]; omega) (by dsimp only [i3]; omega)]
    · let im1 : Fin (d + 1) := ⟨m + 1, by omega⟩
      obtain ⟨F0, hF0⟩ : ∃ F0 : Finset (Fin (d + 1)),
          F0 = Finset.univ.filter (fun i : Fin (d + 1) ↦ 3 ≤ i.val ∧ i.val ≤ m) := ⟨_, rfl⟩
      obtain ⟨F1, hF1_def⟩ : ∃ F1 : Finset (Fin (d + 1)),
          F1 = Finset.univ.filter (fun i : Fin (d + 1) ↦ 3 ≤ i.val ∧ i.val ≤ m + 1) := ⟨_, rfl⟩
      have hF1 : F1 = insert im1 F0 := by
        ext x
        rw [hF1_def, hF0]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Fin.ext_iff]
        dsimp only [im1]
        omega
      have him1_not : im1 ∉ F0 := by
        rw [hF0]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; dsimp only [im1]; omega
      have hrec := sum_mid_eq_two hd X hmid m (by omega) (by omega)
      rw [← hF0] at hrec
      rw [← hF1_def, hF1, Finset.sum_insert him1_not,
        hmid im1 (by dsimp only [im1]; omega) (by dsimp only [im1]; omega), hrec]
      omega

/-- **Claim 9** (repaired under no interior layer of size `1`): If `\lambda \in \{3, 4\}` and
`d ≥ 6`, any `(B1)`–`(B6)` sequence with `2 ≤ X j` for all `0 < j.val < d` not beaten by any
other such sequence equals `X_{n,d}^{\lambda}` (with the corrected formula `(n - 2d - 4)/2` for
`n_{d-3}` when `\lambda = 4` and `n \ge 2d + 8` is even). -/
lemma claim9_lam34 {n d lam : ℕ} (hd : 6 ≤ d) (hlam : lam = 3 ∨ lam = 4)
    (h64 : lam = 4 → 7 ≤ d ∨ n ≤ 2 * d + 7)
    {X : Fin (d + 1) → ℕ} (hB : EdgeConnLayerSeq n d lam X)
    (h_all2 : ∀ j : Fin (d + 1), 0 < j.val → j.val < d → 2 ≤ X j)
    (hnot : ∀ Y, EdgeConnLayerSeq n d lam Y →
      (∀ j : Fin (d + 1), 0 < j.val → j.val < d → 2 ≤ Y j) → ¬ SeqBeats Y X) :
    X = lambdaExtremalSeq n d lam := by
  obtain ⟨h0_eq, h1_eq, h2_eq⟩ := claim5_prefix hd hlam hB h_all2 hnot
  have hmid := claim6_middle_eq_two hd hlam hB h_all2 hnot
  have hlast := hB.b6
  have hdm4_ge2 : 2 ≤ X ⟨d - 4, by omega⟩ :=
    h_all2 ⟨d - 4, by omega⟩ (by simp; omega) (by simp; omega)
  have hdm4_lt_lam : X ⟨d - 4, by omega⟩ < lam := by
    by_cases hd6 : d = 6
    · have heq : (⟨d - 4, by omega⟩ : Fin (d + 1)) = ⟨2, by omega⟩ := Fin.ext (by simp; omega)
      rw [heq, h2_eq]; omega
    · have := hmid ⟨d - 4, by omega⟩ (by simp; omega) (by simp; omega)
      omega
  have hdm1_ge : lam ≤ X ⟨d - 1, by omega⟩ := by
    have hb4 := hB.b4 ⟨d - 1, by omega⟩
    have hc : (⟨d - 1, by omega⟩ : Fin d).castSucc = ⟨d - 1, by omega⟩ := rfl
    have hs : (⟨d - 1, by omega⟩ : Fin d).succ = Fin.last d := Fin.ext (by simp; omega)
    rw [hc, hs, hlast, mul_one] at hb4; exact hb4
  have hdm1_eq : X ⟨d - 1, by omega⟩ = lam := by
    by_contra hne
    let p : Fin (d + 1) := ⟨d - 1, by omega⟩
    let q : Fin (d + 1) := ⟨d - 3, by omega⟩
    have hpq : p ≠ q := Fin.ne_of_val_ne (by dsimp only [p, q]; omega)
    have hB' : EdgeConnLayerSeq n d lam (shiftOne X p q) := by
      refine edgeConnLayerSeq_shiftOne (by omega) hB (by dsimp only [p]; omega)
        (by dsimp only [p]; omega) (by dsimp only [q]; omega) (by dsimp only [q]; omega)
        hpq (by dsimp only [p]; omega) ?_ ?_ ?_ ?_
      · have heq : (⟨p.val - 1, by dsimp only [p]; omega⟩ : Fin (d + 1)) = ⟨d - 2, by omega⟩ :=
          Fin.ext (by dsimp only [p]; omega)
        rw [heq]
        have hdm2 := h_all2 ⟨d - 2, by omega⟩ (by simp; omega) (by simp; omega)
        have hmul : 6 ≤ X ⟨d - 2, by omega⟩ * (X p - 1) :=
          Nat.mul_le_mul hdm2 (show 3 ≤ X p - 1 by dsimp only [p]; omega)
        omega
      · have heq : (⟨p.val + 1, by dsimp only [p]; omega⟩ : Fin (d + 1)) = Fin.last d :=
          Fin.ext (by dsimp only [p]; simp only [Fin.val_last]; omega)
        rw [heq, hlast]; dsimp only [p]; omega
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
        have heq : (⟨p.val + 1, by dsimp only [p]; omega⟩ : Fin (d + 1)) = Fin.last d :=
          Fin.ext (by dsimp only [p]; simp only [Fin.val_last]; omega)
        rw [heq, hlast]
      have hp2 : seqPrev (shiftOne X p q) q = X ⟨d - 4, by omega⟩ := by
        rw [seqPrev_shiftOne_of_pos_of_ne X (by dsimp only [q]; omega)
          (by dsimp only [p, q]; omega) (by dsimp only [p, q]; omega)]
        exact congrArg X (Fin.ext (by dsimp only [q]; omega))
      have hn2 : seqNext (shiftOne X p q) q = X ⟨d - 2, by omega⟩ := by
        rw [seqNext_shiftOne_of_lt_of_ne X (by dsimp only [q]; omega)
          (by dsimp only [p, q]; omega) (by dsimp only [p, q]; omega)]
        exact congrArg X (Fin.ext (by dsimp only [q]; omega))
      rw [hp1, hn1, hp2, hn2]; omega
    exact hnot _ hB' (noInteriorOne_shiftOne h_all2 (fun _ _ ↦ by dsimp only [p]; omega)) hbeat
  let i0 : Fin (d + 1) := 0
  let i1 : Fin (d + 1) := ⟨1, by omega⟩
  let i2 : Fin (d + 1) := ⟨2, by omega⟩
  let ia : Fin (d + 1) := ⟨d - 3, by omega⟩
  let ib : Fin (d + 1) := ⟨d - 2, by omega⟩
  let ip : Fin (d + 1) := ⟨d - 1, by omega⟩
  let il : Fin (d + 1) := Fin.last d
  obtain ⟨S, hS_def⟩ : ∃ S : Finset (Fin (d + 1)), S = {i0, i1, i2, ia, ib, ip, il} := ⟨_, rfl⟩
  have hsum_eq : 2 * d + 3 * lam - 11 + X ia + X ib = n := by
    have hS : ∑ i ∈ S, X i = 1 + lam + (lam - 1) + X ia + X ib + lam + 1 := by
      rw [hS_def, Finset.sum_insert (by simp [i0, i1, i2, ia, ib, ip, il, Fin.ext_iff]; omega),
        Finset.sum_insert (by simp [i1, i2, ia, ib, ip, il, Fin.ext_iff]; omega),
        Finset.sum_insert (by simp [i2, ia, ib, ip, il, Fin.ext_iff]; omega),
        Finset.sum_insert (by simp [ia, ib, ip, il, Fin.ext_iff]; omega),
        Finset.sum_insert (by simp [ib, ip, il, Fin.ext_iff]; omega),
        Finset.sum_pair (Fin.ne_of_val_ne
          (by dsimp only [ip, il]; simp only [Fin.val_last]; omega)),
        h0_eq, h1_eq, h2_eq, hdm1_eq, hlast]
      ring
    have hcomp : Finset.univ \ S =
        Finset.univ.filter (fun i : Fin (d + 1) ↦ 3 ≤ i.val ∧ i.val ≤ d - 4) := by
      ext x
      rw [hS_def]
      simp only [Finset.mem_sdiff, Finset.mem_univ,
        Finset.mem_insert, Finset.mem_singleton, true_and, not_or, Finset.mem_filter, Fin.ext_iff]
      dsimp only [i0, i1, i2, ia, ib, ip, il]
      simp only [Fin.val_zero, Fin.val_last]
      have hx := x.isLt; omega
    have htot := hB.b2
    rw [← Finset.sum_sdiff (Finset.subset_univ S), hS, hcomp] at htot
    by_cases hd6 : d = 6
    · have hemp : Finset.univ.filter (fun i : Fin (d + 1) ↦ 3 ≤ i.val ∧ i.val ≤ d - 4) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        omega
      rw [hemp, Finset.sum_empty] at htot; omega
    · rw [sum_mid_eq_two hd X hmid (d - 4) (by omega) (by omega)] at htot; omega
  have ha_ge2 : 2 ≤ X ia := h_all2 ia (by dsimp only [ia]; omega) (by dsimp only [ia]; omega)
  have hb_ge : lam - 1 ≤ X ib := by
    have hb5 := hB.b5 ip
    have hp : seqPrev X ip = X ib := by
      rw [seqPrev_of_pos _ (by dsimp only [ip]; omega)]
      exact congrArg X (Fin.ext (by dsimp only [ib, ip]; omega))
    have hn' : seqNext X ip = 1 := by
      rw [seqNext_of_lt _ (by dsimp only [ip]; omega)]
      have heq : (⟨ip.val + 1, by dsimp only [ip]; omega⟩ : Fin (d + 1)) = il :=
        Fin.ext (by dsimp only [ip, il]; simp only [Fin.val_last]; omega)
      rw [heq]; exact hlast
    rw [hp, hn'] at hb5; omega
  have ha_le_b : X ia ≤ X ib := by
    by_contra hgt
    have hab : ia ≠ ib := Fin.ne_of_val_ne (by dsimp only [ia, ib]; omega)
    have hB' : EdgeConnLayerSeq n d lam (shiftOne X ia ib) := by
      refine edgeConnLayerSeq_shiftOne (by omega) hB (by dsimp only [ia]; omega)
        (by dsimp only [ia]; omega) (by dsimp only [ib]; omega)
        (by dsimp only [ib]; omega) hab (by omega) ?_ ?_ ?_ ?_
      · have heq : (⟨ia.val - 1, by dsimp only [ia]; omega⟩ : Fin (d + 1)) = ⟨d - 4, by omega⟩ :=
          Fin.ext (by dsimp only [ia]; omega)
        rw [heq]
        have hmul : 4 ≤ X ⟨d - 4, by omega⟩ * (X ia - 1) :=
          Nat.mul_le_mul (show 2 ≤ X ⟨d - 4, by omega⟩ by omega) (show 2 ≤ X ia - 1 by omega)
        omega
      · have heq : (⟨ia.val + 1, by dsimp only [ia]; omega⟩ : Fin (d + 1)) = ib :=
          Fin.ext (by dsimp only [ia, ib]; omega)
        rw [heq]
        have hmul : 4 ≤ (X ia - 1) * X ib :=
          Nat.mul_le_mul (show 2 ≤ X ia - 1 by omega) (show 2 ≤ X ib by omega)
        omega
      · intro h0
        have := edgeConnLayerSeq_pos (by omega) hB ⟨ia.val - 2, by dsimp only [ia]; omega⟩
        omega
      · intro h2'
        have heq : (⟨ia.val + 2, h2'⟩ : Fin (d + 1)) = ip := Fin.ext (by dsimp only [ia, ip]; omega)
        rw [heq, shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp only [ia, ip]; omega))
          (Fin.ne_of_val_ne (by dsimp only [ib, ip]; omega)), hdm1_eq]
        omega
    have hbeat : SeqBeats (shiftOne X ia ib) X := by
      refine seqBeats_shiftOne_of_lt hab (by omega) ?_
      have hp1 : seqPrev X ia = X ⟨d - 4, by omega⟩ := by
        rw [seqPrev_of_pos _ (by dsimp only [ia]; omega)]
        exact congrArg X (Fin.ext (by dsimp only [ia]; omega))
      have hn1 : seqNext X ia = X ib := by
        rw [seqNext_of_lt _ (by dsimp only [ia]; omega)]
        exact congrArg X (Fin.ext (by dsimp only [ia, ib]; omega))
      have hp2 : seqPrev (shiftOne X ia ib) ib = X ia - 1 :=
        seqPrev_shiftOne_succ X (by dsimp only [ib]; omega) (by dsimp only [ia, ib]; omega)
      have hn2 : seqNext (shiftOne X ia ib) ib = lam := by
        rw [seqNext_shiftOne_of_lt_of_ne X (by dsimp only [ib]; omega)
          (by dsimp only [ia, ib]; omega) (by dsimp only [ia, ib]; omega)]
        have heq : (⟨ib.val + 1, by dsimp only [ib]; omega⟩ : Fin (d + 1)) = ⟨d - 1, by omega⟩ :=
          Fin.ext (by dsimp only [ib]; omega)
        rw [heq, hdm1_eq]
      rw [hp1, hn1, hp2, hn2]; omega
    exact hnot _ hB' (noInteriorOne_shiftOne h_all2 (fun _ _ ↦ by omega)) hbeat
  have hb_le_a : X ib ≤ X ia + (lam - 1) := by
    by_contra hgt
    have hba : ib ≠ ia := Fin.ne_of_val_ne (by dsimp only [ia, ib]; omega)
    have hB' : EdgeConnLayerSeq n d lam (shiftOne X ib ia) := by
      refine edgeConnLayerSeq_shiftOne (by omega) hB (by dsimp only [ib]; omega)
        (by dsimp only [ib]; omega) (by dsimp only [ia]; omega)
        (by dsimp only [ia]; omega) hba (by omega) ?_ ?_ ?_ ?_
      · have heq : (⟨ib.val - 1, by dsimp only [ib]; omega⟩ : Fin (d + 1)) = ia :=
          Fin.ext (by dsimp only [ia, ib]; omega)
        rw [heq]
        have hmul : 8 ≤ X ia * (X ib - 1) :=
          Nat.mul_le_mul (show 2 ≤ X ia by omega) (show 4 ≤ X ib - 1 by omega)
        omega
      · have heq : (⟨ib.val + 1, by dsimp only [ib]; omega⟩ : Fin (d + 1)) = ip :=
          Fin.ext (by dsimp only [ib, ip]; omega)
        rw [heq, hdm1_eq]
        have hmul : 12 ≤ (X ib - 1) * lam :=
          Nat.mul_le_mul (show 4 ≤ X ib - 1 by omega) (show 3 ≤ lam by omega)
        omega
      · intro h0
        have heq : (⟨ib.val - 2, by dsimp only [ib]; omega⟩ : Fin (d + 1)) = ⟨d - 4, by omega⟩ :=
          Fin.ext (by dsimp only [ib]; omega)
        rw [heq]; omega
      · intro h2'
        have heq : (⟨ib.val + 2, h2'⟩ : Fin (d + 1)) = il :=
          Fin.ext (by dsimp only [ib, il]; simp only [Fin.val_last]; omega)
        rw [heq, shiftOne_apply_ne X
            (Fin.ne_of_val_ne (by dsimp only [ib, il]; simp only [Fin.val_last]; omega))
            (Fin.ne_of_val_ne (by dsimp only [ia, il]; simp only [Fin.val_last]; omega)),
          hlast]
        omega
    have hbeat : SeqBeats (shiftOne X ib ia) X := by
      refine seqBeats_shiftOne_of_lt hba (by omega) ?_
      have hp1 : seqPrev X ib = X ia := by
        rw [seqPrev_of_pos _ (by dsimp only [ib]; omega)]
        exact congrArg X (Fin.ext (by dsimp only [ia, ib]; omega))
      have hn1 : seqNext X ib = lam := by
        rw [seqNext_of_lt _ (by dsimp only [ib]; omega)]
        have heq : (⟨ib.val + 1, by dsimp only [ib]; omega⟩ : Fin (d + 1)) = ip :=
          Fin.ext (by dsimp only [ib, ip]; omega)
        rw [heq, hdm1_eq]
      have hp2 : seqPrev (shiftOne X ib ia) ia = X ⟨d - 4, by omega⟩ := by
        rw [seqPrev_shiftOne_of_pos_of_ne X (by dsimp only [ia]; omega)
          (by dsimp only [ia, ib]; omega) (by dsimp only [ia, ib]; omega)]
        exact congrArg X (Fin.ext (by dsimp only [ia]; omega))
      have hn2 : seqNext (shiftOne X ib ia) ia = X ib - 1 :=
        seqNext_shiftOne_pred X (by dsimp only [ia]; omega) (by dsimp only [ia, ib]; omega)
      rw [hp1, hn1, hp2, hn2]; omega
    exact hnot _ hB' (noInteriorOne_shiftOne h_all2 (fun _ _ ↦ by omega)) hbeat
  rcases hlam with rfl | rfl
  · have h_lam3_gap : 3 ≤ X ia → X ia + 1 ≤ X ib := by
      intro hia3
      by_contra hle
      have hab : ia ≠ ib := Fin.ne_of_val_ne (by dsimp only [ia, ib]; omega)
      have hB' : EdgeConnLayerSeq n d 3 (shiftOne X ia ib) := by
        refine edgeConnLayerSeq_shiftOne (by omega) hB (by dsimp only [ia]; omega)
          (by dsimp only [ia]; omega) (by dsimp only [ib]; omega)
          (by dsimp only [ib]; omega) hab (by omega) ?_ ?_ ?_ ?_
        · have heq : (⟨ia.val - 1, by dsimp only [ia]; omega⟩ : Fin (d + 1)) = ⟨d - 4, by omega⟩ :=
            Fin.ext (by dsimp only [ia]; omega)
          rw [heq]
          have hmul : 4 ≤ X ⟨d - 4, by omega⟩ * (X ia - 1) :=
            Nat.mul_le_mul (show 2 ≤ X ⟨d - 4, by omega⟩ by omega) (show 2 ≤ X ia - 1 by omega)
          omega
        · have heq : (⟨ia.val + 1, by dsimp only [ia]; omega⟩ : Fin (d + 1)) = ib :=
            Fin.ext (by dsimp only [ia, ib]; omega)
          rw [heq]
          have hmul : 6 ≤ (X ia - 1) * X ib :=
            Nat.mul_le_mul (show 2 ≤ X ia - 1 by omega) (show 3 ≤ X ib by omega)
          omega
        · intro h0
          have := h_all2 ⟨ia.val - 2, by dsimp only [ia]; omega⟩
            (by dsimp only [ia]; omega) (by dsimp only [ia]; omega)
          omega
        · intro h2'
          have heq : (⟨ia.val + 2, h2'⟩ : Fin (d + 1)) = ip :=
            Fin.ext (by dsimp only [ia, ip]; omega)
          rw [heq, shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp only [ia, ip]; omega))
            (Fin.ne_of_val_ne (by dsimp only [ib, ip]; omega)), hdm1_eq]
          omega
      have hbeat : SeqBeats (shiftOne X ia ib) X := by
        refine seqBeats_shiftOne_of_le_and_lt hab (by omega) (by dsimp only [ia, ib]; omega) ?_
        have hp1 : seqPrev X ia = X ⟨d - 4, by omega⟩ := by
          rw [seqPrev_of_pos _ (by dsimp only [ia]; omega)]
          exact congrArg X (Fin.ext (by dsimp only [ia]; omega))
        have hn1 : seqNext X ia = X ib := by
          rw [seqNext_of_lt _ (by dsimp only [ia]; omega)]
          exact congrArg X (Fin.ext (by dsimp only [ia, ib]; omega))
        have hp2 : seqPrev (shiftOne X ia ib) ib = X ia - 1 :=
          seqPrev_shiftOne_succ X (by dsimp only [ib]; omega) (by dsimp only [ia, ib]; omega)
        have hn2 : seqNext (shiftOne X ia ib) ib = 3 := by
          rw [seqNext_shiftOne_of_lt_of_ne X (by dsimp only [ib]; omega)
            (by dsimp only [ia, ib]; omega) (by dsimp only [ia, ib]; omega)]
          have heq : (⟨ib.val + 1, by dsimp only [ib]; omega⟩ : Fin (d + 1)) = ⟨d - 1, by omega⟩ :=
            Fin.ext (by dsimp only [ib]; omega)
          rw [heq, hdm1_eq]
        rw [hp1, hn1, hp2, hn2]; omega
      exact hnot _ hB' (noInteriorOne_shiftOne h_all2 (fun _ _ ↦ by omega)) hbeat
    have hgap3 : n ≠ 2 * d + 2 → X ia + 1 ≤ X ib := by
      intro hne
      by_cases h3 : 3 ≤ X ia
      · exact h_lam3_gap h3
      · have := ha_ge2
        omega
    have hab_vals :
        X ia = (if n =
          2 * d + 2 then 2 else if Odd n then (n - 2 * d + 1) / 2 else (n - 2 * d) / 2) ∧
        X ib = (if n =
          2 * d + 2 then 2 else if Odd n then (n - 2 * d + 3) / 2 else (n - 2 * d + 4) / 2) := by
      by_cases heq1 : n = 2 * d + 2
      · simp only [heq1, ↓reduceIte]; constructor <;> omega
      · have := hgap3 heq1
        simp only [heq1, ↓reduceIte]
        rcases Nat.even_or_odd n with ⟨t, ht⟩ | ⟨t, rfl⟩
        · have hn2 : n = 2 * t := by omega
          subst hn2
          have hno : ¬ Odd (2 * t) := Nat.not_odd_iff_even.mpr ⟨t, by ring⟩
          have htd : d + 2 ≤ t := by omega
          simp only [hno, ↓reduceIte]
          have hd1 : (2 * t - 2 * d) / 2 = t - d := by
            rw [show 2 * t - 2 * d = 2 * (t - d) by omega]
            exact Nat.mul_div_cancel_left _ (by decide)
          have hd2 : (2 * t - 2 * d + 4) / 2 = t - d + 2 := by
            rw [show 2 * t - 2 * d + 4 = 2 * (t - d + 2) by omega]
            exact Nat.mul_div_cancel_left _ (by decide)
          rw [hd1, hd2]
          constructor <;> omega
        · have hod : Odd (2 * t + 1) := ⟨t, rfl⟩
          have htd : d + 1 ≤ t := by omega
          simp only [hod, ↓reduceIte]
          have hd1 : (2 * t + 1 - 2 * d + 1) / 2 = t + 1 - d := by
            rw [show 2 * t + 1 - 2 * d + 1 = 2 * (t + 1 - d) by omega]
            exact Nat.mul_div_cancel_left _ (by decide)
          have hd2 : (2 * t + 1 - 2 * d + 3) / 2 = t + 2 - d := by
            rw [show 2 * t + 1 - 2 * d + 3 = 2 * (t + 2 - d) by omega]
            exact Nat.mul_div_cancel_left _ (by decide)
          rw [hd1, hd2]
          constructor <;> omega
    ext i
    have hi := i.isLt
    rw [lambdaExtremalSeq_apply]
    rw [ite_eq_right (by omega), ite_eq_left rfl]
    by_cases h0l : i.val = 0 ∨ i.val = d
    · rw [ite_eq_left h0l]
      rcases h0l with h0 | hl
      · have : i = i0 := Fin.ext h0; rw [this, h0_eq]
      · have : i = il := Fin.ext hl; rw [this, hlast]
    · rw [ite_eq_right h0l]
      by_cases h1p : i.val = 1 ∨ i.val + 1 = d
      · rw [ite_eq_left h1p]
        rcases h1p with h1 | hp
        · have : i = i1 := Fin.ext h1; rw [this, h1_eq]
        · have : i = ip := Fin.ext (by dsimp only [ip]; omega); rw [this, hdm1_eq]
      · rw [ite_eq_right h1p]
        by_cases h_a : i.val + 3 = d
        · rw [ite_eq_left h_a]
          have : i = ia := Fin.ext (by dsimp only [ia]; omega)
          rw [this, hab_vals.1]
        · rw [ite_eq_right h_a]
          by_cases h_b : i.val + 2 = d
          · rw [ite_eq_left h_b]
            have : i = ib := Fin.ext (by dsimp only [ib]; omega)
            rw [this, hab_vals.2]
          · rw [ite_eq_right h_b]
            by_cases h2 : i.val = 2
            · have : i = i2 := Fin.ext h2; rw [this, h2_eq]
            · exact hmid i (by omega) (by omega)
  · have h_lam4_gap : 3 ≤ X ia → X ia + 1 ≤ X ib := by
      intro hia3
      by_contra hle
      have hab : ia ≠ ib := Fin.ne_of_val_ne (by dsimp only [ia, ib]; omega)
      have hB' : EdgeConnLayerSeq n d 4 (shiftOne X ia ib) := by
        refine edgeConnLayerSeq_shiftOne (by omega) hB (by dsimp only [ia]; omega)
          (by dsimp only [ia]; omega) (by dsimp only [ib]; omega)
          (by dsimp only [ib]; omega) hab (by omega) ?_ ?_ ?_ ?_
        · have heq : (⟨ia.val - 1, by dsimp only [ia]; omega⟩ : Fin (d + 1)) = ⟨d - 4, by omega⟩ :=
            Fin.ext (by dsimp only [ia]; omega)
          rw [heq]
          have hmul : 4 ≤ X ⟨d - 4, by omega⟩ * (X ia - 1) :=
            Nat.mul_le_mul (show 2 ≤ X ⟨d - 4, by omega⟩ by omega) (show 2 ≤ X ia - 1 by omega)
          omega
        · have heq : (⟨ia.val + 1, by dsimp only [ia]; omega⟩ : Fin (d + 1)) = ib :=
            Fin.ext (by dsimp only [ia, ib]; omega)
          rw [heq]
          have hmul : 6 ≤ (X ia - 1) * X ib :=
            Nat.mul_le_mul (show 2 ≤ X ia - 1 by omega) (show 3 ≤ X ib by omega)
          omega
        · intro h0
          have := h_all2 ⟨ia.val - 2, by dsimp only [ia]; omega⟩
            (by dsimp only [ia]; omega) (by dsimp only [ia]; omega)
          omega
        · intro h2'
          have heq : (⟨ia.val + 2, h2'⟩ : Fin (d + 1)) = ip :=
            Fin.ext (by dsimp only [ia, ip]; omega)
          rw [heq, shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp only [ia, ip]; omega))
            (Fin.ne_of_val_ne (by dsimp only [ib, ip]; omega)), hdm1_eq]
          omega
      have hbeat : SeqBeats (shiftOne X ia ib) X := by
        refine seqBeats_shiftOne_of_le_and_lt hab (by omega) (by dsimp only [ia, ib]; omega) ?_
        have hp1 : seqPrev X ia = X ⟨d - 4, by omega⟩ := by
          rw [seqPrev_of_pos _ (by dsimp only [ia]; omega)]
          exact congrArg X (Fin.ext (by dsimp only [ia]; omega))
        have hn1 : seqNext X ia = X ib := by
          rw [seqNext_of_lt _ (by dsimp only [ia]; omega)]
          exact congrArg X (Fin.ext (by dsimp only [ia, ib]; omega))
        have hp2 : seqPrev (shiftOne X ia ib) ib = X ia - 1 :=
          seqPrev_shiftOne_succ X (by dsimp only [ib]; omega) (by dsimp only [ia, ib]; omega)
        have hn2 : seqNext (shiftOne X ia ib) ib = 4 := by
          rw [seqNext_shiftOne_of_lt_of_ne X (by dsimp only [ib]; omega)
            (by dsimp only [ia, ib]; omega) (by dsimp only [ia, ib]; omega)]
          have heq : (⟨ib.val + 1, by dsimp only [ib]; omega⟩ : Fin (d + 1)) = ⟨d - 1, by omega⟩ :=
            Fin.ext (by dsimp only [ib]; omega)
          rw [heq, hdm1_eq]
        rw [hp1, hn1, hp2, hn2]; omega
      exact hnot _ hB' (noInteriorOne_shiftOne h_all2 (fun _ _ ↦ by omega)) hbeat
    have hgap : X ia + 1 ≤ X ib := by
      by_cases h3 : 3 ≤ X ia
      · exact h_lam4_gap h3
      · omega
    have hab_vals :
        X ia = (if n =
          2 * d + 6 then 2 else if Odd n then (n - 2 * d - 3) / 2 else (n - 2 * d - 4) / 2) ∧
        X ib = (if n =
          2 * d + 6 then 3 else if Odd n then (n - 2 * d + 1) / 2 else (n - 2 * d + 2) / 2) := by
      by_cases heq1 : n = 2 * d + 6
      · simp only [heq1, ↓reduceIte]; omega
      · simp only [heq1, ↓reduceIte]
        rcases Nat.even_or_odd n with ⟨t, ht⟩ | ⟨t, rfl⟩
        · have hn2 : n = 2 * t := by omega
          subst hn2
          have hno : ¬ Odd (2 * t) := Nat.not_odd_iff_even.mpr ⟨t, by ring⟩
          have htd : d + 4 ≤ t := by omega
          have hd7 : 7 ≤ d := by
            rcases h64 rfl with h | h
            · exact h
            · omega
          have hdm4_eq2 : X ⟨d - 4, by omega⟩ = 2 :=
            hmid ⟨d - 4, by omega⟩ (by simp; omega) (by simp; omega)
          have h_even_gap : X ia + 3 ≤ X ib := by
            by_contra hle
            have hab : ia ≠ ib := Fin.ne_of_val_ne (by dsimp only [ia, ib]; omega)
            have hB' : EdgeConnLayerSeq (2 * t) d 4 (shiftOne X ia ib) := by
              refine edgeConnLayerSeq_shiftOne (by omega) hB (by dsimp only [ia]; omega)
                (by dsimp only [ia]; omega) (by dsimp only [ib]; omega)
                (by dsimp only [ib]; omega) hab (by omega) ?_ ?_ ?_ ?_
              · have heq : (⟨ia.val - 1, by dsimp only [ia]; omega⟩ : Fin (d + 1)) =
                    ⟨d - 4, by omega⟩ := Fin.ext (by dsimp only [ia]; omega)
                rw [heq]
                have hmul : 4 ≤ X ⟨d - 4, by omega⟩ * (X ia - 1) :=
                  Nat.mul_le_mul (show 2 ≤ X ⟨d - 4, by omega⟩ by omega)
                    (show 2 ≤ X ia - 1 by omega)
                omega
              · have heq : (⟨ia.val + 1, by dsimp only [ia]; omega⟩ : Fin (d + 1)) = ib :=
                  Fin.ext (by dsimp only [ia, ib]; omega)
                rw [heq]
                have hmul : 8 ≤ (X ia - 1) * X ib :=
                  Nat.mul_le_mul (show 2 ≤ X ia - 1 by omega) (show 4 ≤ X ib by omega)
                omega
              · intro h0
                have := h_all2 ⟨ia.val - 2, by dsimp only [ia]; omega⟩
                  (by dsimp only [ia]; omega) (by dsimp only [ia]; omega)
                omega
              · intro h2'
                have heq : (⟨ia.val + 2, h2'⟩ : Fin (d + 1)) = ip :=
                  Fin.ext (by dsimp only [ia, ip]; omega)
                rw [heq, shiftOne_apply_ne X (Fin.ne_of_val_ne (by dsimp only [ia, ip]; omega))
                  (Fin.ne_of_val_ne (by dsimp only [ib, ip]; omega)), hdm1_eq]
                omega
            have hbeat : SeqBeats (shiftOne X ia ib) X := by
              refine seqBeats_shiftOne_of_le_and_lt hab (by omega)
                (by dsimp only [ia, ib]; omega) ?_
              have hp1 : seqPrev X ia = X ⟨d - 4, by omega⟩ := by
                rw [seqPrev_of_pos _ (by dsimp only [ia]; omega)]
                exact congrArg X (Fin.ext (by dsimp only [ia]; omega))
              have hn1 : seqNext X ia = X ib := by
                rw [seqNext_of_lt _ (by dsimp only [ia]; omega)]
                exact congrArg X (Fin.ext (by dsimp only [ia, ib]; omega))
              have hp2 : seqPrev (shiftOne X ia ib) ib = X ia - 1 :=
                seqPrev_shiftOne_succ X (by dsimp only [ib]; omega) (by dsimp only [ia, ib]; omega)
              have hn2 : seqNext (shiftOne X ia ib) ib = 4 := by
                rw [seqNext_shiftOne_of_lt_of_ne X (by dsimp only [ib]; omega)
                  (by dsimp only [ia, ib]; omega) (by dsimp only [ia, ib]; omega)]
                have heq :
                    (⟨ib.val + 1, by dsimp only [ib]; omega⟩ : Fin (d + 1)) = ⟨d - 1, by omega⟩ :=
                  Fin.ext (by dsimp only [ib]; omega)
                rw [heq, hdm1_eq]
              rw [hp1, hn1, hp2, hn2]; omega
            exact hnot _ hB' (noInteriorOne_shiftOne h_all2 (fun _ _ ↦ by omega)) hbeat
          simp only [hno, ↓reduceIte]
          have hd1 : (2 * t - 2 * d - 4) / 2 = t - d - 2 := by
            rw [show 2 * t - 2 * d - 4 = 2 * (t - d - 2) by omega]
            exact Nat.mul_div_cancel_left _ (by decide)
          have hd2 : (2 * t - 2 * d + 2) / 2 = t - d + 1 := by
            rw [show 2 * t - 2 * d + 2 = 2 * (t - d + 1) by omega]
            exact Nat.mul_div_cancel_left _ (by decide)
          rw [hd1, hd2]
          constructor <;> omega
        · have hod : Odd (2 * t + 1) := ⟨t, rfl⟩
          have htd : d + 3 ≤ t := by omega
          simp only [hod, ↓reduceIte]
          have hd1 : (2 * t + 1 - 2 * d - 3) / 2 = t - d - 1 := by
            rw [show 2 * t + 1 - 2 * d - 3 = 2 * (t - d - 1) by omega]
            exact Nat.mul_div_cancel_left _ (by decide)
          have hd2 : (2 * t + 1 - 2 * d + 1) / 2 = t + 1 - d := by
            rw [show 2 * t + 1 - 2 * d + 1 = 2 * (t + 1 - d) by omega]
            exact Nat.mul_div_cancel_left _ (by decide)
          rw [hd1, hd2]
          constructor <;> omega
    ext i
    have hi := i.isLt
    rw [lambdaExtremalSeq_apply]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    by_cases h0l : i.val = 0 ∨ i.val = d
    · rw [ite_eq_left h0l]
      rcases h0l with h0 | hl
      · have : i = i0 := Fin.ext h0; rw [this, h0_eq]
      · have : i = il := Fin.ext hl; rw [this, hlast]
    · rw [ite_eq_right h0l]
      by_cases h1p : i.val = 1 ∨ i.val + 1 = d
      · rw [ite_eq_left h1p]
        rcases h1p with h1 | hp
        · have : i = i1 := Fin.ext h1; rw [this, h1_eq]
        · have : i = ip := Fin.ext (by dsimp only [ip]; omega); rw [this, hdm1_eq]
      · rw [ite_eq_right h1p]
        by_cases h2 : i.val = 2
        · rw [ite_eq_left h2]
          have : i = i2 := Fin.ext h2
          rw [this, h2_eq]
        · rw [ite_eq_right h2]
          by_cases h_a : i.val + 3 = d
          · rw [ite_eq_left h_a]
            have : i = ia := Fin.ext (by dsimp only [ia]; omega)
            rw [this, hab_vals.1]
          · rw [ite_eq_right h_a]
            by_cases h_b : i.val + 2 = d
            · rw [ite_eq_left h_b]
              have : i = ib := Fin.ext (by dsimp only [ib]; omega)
              rw [this, hab_vals.2]
            · rw [ite_eq_right h_b]
              exact hmid i (by omega) (by omega)

/-! ### `Lemma 4.6` and Well-Foundedness Reduction -/

private lemma lemma4_6_good_not_beaten_eq {n d lam : ℕ}
    (hadm : EdgeExtremalAdmissible n d lam)
    (h64 : lam = 4 → 7 ≤ d ∨ n ≤ 2 * d + 7)
    {X : Fin (d + 1) → ℕ} (hB : EdgeConnLayerSeq n d lam X)
    (hno1 : 3 ≤ lam → ∀ j : Fin (d + 1), 0 < j.val → j.val < d → 2 ≤ X j)
    (hnot : ∀ Y, EdgeConnLayerSeq n d lam Y →
      (3 ≤ lam → ∀ j : Fin (d + 1), 0 < j.val → j.val < d → 2 ≤ Y j) → ¬ SeqBeats Y X) :
    X = lambdaExtremalSeq n d lam := by
  rcases hadm with ⟨hd6, ⟨rfl, hodd | heven⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
  · exact claim7_lam2_odd hd6 hodd.1 hB (fun Y hBY ↦ hnot Y hBY (fun h ↦ by omega))
  · exact claim8_lam2_even hd6 heven.1 hB (fun Y hBY ↦ hnot Y hBY (fun h ↦ by omega))
  · exact claim9_lam34 hd6 (Or.inl rfl) (fun h ↦ by omega) hB (hno1 (by omega))
      (fun Y hBY hY2 ↦ hnot Y hBY (fun _ ↦ hY2))
  · exact claim9_lam34 hd6 (Or.inr rfl) h64 hB (hno1 (by omega))
      (fun Y hBY hY2 ↦ hnot Y hBY (fun _ ↦ hY2))

/-- **Lemma 4.6** (`d ≥ 6`, `\lambda \in \{2, 3, 4\}`, repaired for `\lambda \in \{3, 4\}` under
no interior layer of size `1` and `(d, \lambda) ≠ (6, 4)` when `n ≥ 2d + 8`): Any sequence `X`
satisfying `(B1)`–`(B6)` that is not beaten by any other `(B1)`–`(B6)` sequence equals
`X_{n,d}^{\lambda}`. -/
theorem lemma4_6_not_beaten_eq_lambdaExtremalSeq {n d lam : ℕ}
    (hadm : EdgeExtremalAdmissible n d lam)
    (h64 : lam = 4 → 7 ≤ d ∨ n ≤ 2 * d + 7)
    {X : Fin (d + 1) → ℕ} (hB : EdgeConnLayerSeq n d lam X)
    (hno1 : 3 ≤ lam → ∀ j : Fin (d + 1), 0 < j.val → j.val < d → 2 ≤ X j)
    (hnot : ∀ Y, EdgeConnLayerSeq n d lam Y → ¬ SeqBeats Y X) :
    X = lambdaExtremalSeq n d lam :=
  lemma4_6_good_not_beaten_eq hadm h64 hB hno1 (fun Y hBY _ ↦ hnot Y hBY)

/-- Well-foundedness reduction for `Lemma 4.6`: every sequence `X` satisfying `(B1)`–`(B6)`
has `f(X) \le f(X_{n,d}^{\lambda})`. -/
theorem seqF_le_lambdaExtremalSeq_of_edgeConnLayerSeq {n d lam : ℕ}
    (hadm : EdgeExtremalAdmissible n d lam)
    (h64 : lam = 4 → 7 ≤ d ∨ n ≤ 2 * d + 7)
    {X : Fin (d + 1) → ℕ} (hB : EdgeConnLayerSeq n d lam X)
    (hno1 : 3 ≤ lam → ∀ j : Fin (d + 1), 0 < j.val → j.val < d → 2 ≤ X j) :
    seqF X ≤ seqF (lambdaExtremalSeq n d lam) := by
  let M : ℕ := d * n * n * (d * n + 1) + d * n
  have hbound : ∀ Y : Fin (d + 1) → ℕ, ∑ i : Fin (d + 1), Y i = n → seqPotential n Y ≤ M := by
    intro Y hsum
    have hf : seqF Y ≤ d * n * n := by
      calc
        seqF Y = ∑ i : Fin d, Y i.castSucc * Y i.succ := rfl
        _ ≤ ∑ _i : Fin d, n * n := by
          refine Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul ?_ ?_
          · exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)).trans_eq hsum
          · exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)).trans_eq hsum
        _ = d * (n * n) := by simp
        _ = d * n * n := by ring
    have hg : seqG Y ≤ d * n := (seqG_le_mul_sum Y).trans_eq (by rw [hsum])
    rw [seqPotential_def]
    have hmul : seqF Y * (d * n + 1) ≤ d * n * n * (d * n + 1) := Nat.mul_le_mul_right _ hf
    omega
  have hwf : ∀ (p : ℕ) (Y : Fin (d + 1) → ℕ),
      M - seqPotential n Y = p → EdgeConnLayerSeq n d lam Y →
        (3 ≤ lam → ∀ j : Fin (d + 1), 0 < j.val → j.val < d → 2 ≤ Y j) →
        seqF Y ≤ seqF (lambdaExtremalSeq n d lam) := by
    intro p
    induction p using Nat.strong_induction_on with
    | ind p ih =>
      intro Y hp hBY hY2
      by_cases hbeat : ∃ Z : Fin (d + 1) → ℕ,
          EdgeConnLayerSeq n d lam Z ∧
          (3 ≤ lam → ∀ j : Fin (d + 1), 0 < j.val → j.val < d → 2 ≤ Z j) ∧
          SeqBeats Z Y
      · obtain ⟨Z, hBZ, hZ2, hZY⟩ := hbeat
        have hlt_pot : seqPotential n Y < seqPotential n Z :=
          seqPotential_lt_of_seqBeats hBY.b2 hZY
        have hle_M : seqPotential n Z ≤ M := hbound Z hBZ.b2
        have hlt : M - seqPotential n Z < p := by omega
        have hle1 : seqF Y ≤ seqF Z := by
          rcases hZY with h1 | ⟨h2, _⟩ <;> omega
        exact hle1.trans (ih (M - seqPotential n Z) hlt Z rfl hBZ hZ2)
      · push Not at hbeat
        have heq := lemma4_6_good_not_beaten_eq hadm h64 hBY hY2 hbeat
        rw [heq]
  exact hwf (M - seqPotential n X) X rfl hB hno1

end Papers.arxiv_2509_01825
