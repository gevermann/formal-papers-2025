module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shihan Kanungo, "Upper Bounds for Sequence
   Saturation", arXiv:2512.17683, https://arxiv.org/abs/2512.17683. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_17683.FiniteBlockAnalogue

/-!
# Counterexample to Unqualified Interior Insertion in the Finite Block Remark

Formalization of the genuine-carrier counterexample showing that the remark following
`\label{thm: infinite sequences}` (L761–771) in Shihan Kanungo, *Upper Bounds for Sequence
Saturation* (`arXiv:2512.17683`), fails without restricting the inserted letter to
`a₁, ..., a_{r-1}` or an interior block letter `t[k] ... t[n - k]`.

Specifically, for the strongly irreducible pattern $u = aabba$ (`[0, 0, 1, 1, 0]`, $r = 2$,
maximal period $p = 1$), inserting the boundary block letter `0` (`Sum.inr ⟨0, _⟩`) anywhere
between $t[k]$ and $t[N - k]$ for $k \ge 2$ preserves $2$-sparsity and avoids $u$.

## Main declarations

* `Papers.arxiv_2512_17683.remark_finiteInfSeqBlock_unqualified_false`: parametric refutation
  across every constant margin `k : ℕ` and all `N ≥ 2 * max k 2 + 1`.
* `Papers.arxiv_2512_17683.remark_finiteInfSeqBlock_aabba_counterexample`: specialized concrete
  instance at `margin = u.length + 2 = 7` and `N = 15`.

All declarations compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2512_17683

open Combinatorics.SequenceSaturation
open scoped List

private lemma getElem_finiteInfSeqBlockWord_two_one (N idx : ℕ)
    (hidx : idx < (finiteInfSeqBlockWord 2 1 N).length) :
    (finiteInfSeqBlockWord 2 1 N)[idx]'hidx =
      if idx % 2 = 0 then Sum.inl 0
      else Sum.inr ⟨idx / 2, by rw [length_finiteInfSeqBlockWord] at hidx; omega⟩ := by
  rw [getElem_finiteInfSeqBlockWord]
  simp only [show (2 : ℕ) ≤ 2 by omega, ↓reduceIte, Nat.mul_one]
  by_cases h0 : idx % 2 = 0
  · simp only [h0, ↓reduceIte]; rfl
  · have hlt : ¬ (idx % 2) % 2 < 2 - 1 := by omega
    simp only [h0, ↓reduceIte, hlt, ↓reduceDIte]

private lemma periodicBlockWord_two_two_contains_aabba :
    ContainsSeqCopyBi (periodicBlockWord 2 2) ([0, 0, 1, 1, 0] : List (Fin 2)) := by
  rw [containsSeqCopyBi_iff]
  let f : Fin 5 → ℤ := ![-1, 0, 1, 3, 4]
  have hf : StrictMono f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [f]
  refine ⟨OrderEmbedding.ofStrictMono f hf, fun i j ↦ ?_⟩
  have hv : ∀ k : Fin 5, periodicBlockWord 2 2 (f k) =
      if k = 2 ∨ k = 3 then Sum.inr () else Sum.inl 0 := fun k ↦ by
    fin_cases k
    · change periodicBlockWord 2 2 (-1) = Sum.inl 0
      simp only [periodicBlockWord_apply, show (2 : ℕ) ≤ 2 by omega, ↓reduceDIte,
        show (-1 : ℤ) < 0 by omega, ↓reduceIte]
      exact congrArg Sum.inl (Fin.ext (by decide))
    · change periodicBlockWord 2 2 0 = Sum.inl 0
      simp [periodicBlockWord_apply]
    · change periodicBlockWord 2 2 1 = Sum.inr ()
      simp [periodicBlockWord_apply]
    · change periodicBlockWord 2 2 3 = Sum.inr ()
      simp [periodicBlockWord_apply]
    · change periodicBlockWord 2 2 4 = Sum.inl 0
      simp only [periodicBlockWord_apply, show (2 : ℕ) ≤ 2 by omega, ↓reduceDIte,
        show ¬ (4 : ℤ) < 0 by omega, ↓reduceIte]
      simp
  simp only [OrderEmbedding.coe_ofStrictMono]
  change ([0, 0, 1, 1, 0] : List (Fin 2))[i.1] = ([0, 0, 1, 1, 0] : List (Fin 2))[j.1] ↔
    periodicBlockWord 2 2 (f i) = periodicBlockWord 2 2 (f j)
  rw [hv i, hv j]
  fin_cases i <;> fin_cases j <;> decide

private lemma insertAt_finiteInfSeqBlock_two_one_isRSparse (N : ℕ) (hN : 2 ≤ N)
    (i : Fin ((finiteInfSeqBlockWord 2 1 N).length + 1)) (hi : 3 ≤ i.1) :
    IsRSparse 2 (insertAt (finiteInfSeqBlockWord 2 1 N) i (Sum.inr ⟨0, by omega⟩)) := by
  let s : List (Fin (2 - 1) ⊕ Fin N) := finiteInfSeqBlockWord 2 1 N
  let a : Fin (2 - 1) ⊕ Fin N := Sum.inr ⟨0, by omega⟩
  rw [isRSparse_iff_forall_lt]
  intro p q hpq hdiff heq
  have hs_len : s.length = 2 * N := by rw [length_finiteInfSeqBlockWord]; ring
  have hw_len : (insertAt s i a).length = 2 * N + 1 := by rw [length_insertAt, hs_len]
  have hp_lt_w : p.1 < 2 * N + 1 := hw_len ▸ p.isLt
  have hq_lt_w : q.1 < 2 * N + 1 := hw_len ▸ q.isLt
  have hp1 : q.1 = p.1 + 1 := by have : p.1 < q.1 := hpq; omega
  have hp_lt_len : p.1 + 1 < (insertAt s i a).length :=
    Nat.lt_of_lt_of_eq (by omega : p.1 + 1 < 2 * N + 1) hw_len.symm
  have hi_le : i.1 ≤ s.length := Nat.lt_succ_iff.mp i.isLt
  have hi_le_2N : i.1 ≤ 2 * N := hs_len ▸ hi_le
  have hget_lt : ∀ t (ht : t < i.1),
      (insertAt s i a)[t]'(Nat.lt_of_lt_of_eq (by omega : t < 2 * N + 1) hw_len.symm) =
        s[t]'(Nat.lt_of_lt_of_eq (by omega : t < 2 * N) hs_len.symm) := fun t ht ↦ by
    simp only [insertAt_def]
    rw [List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take]
  have hget_self : (insertAt s i a)[i.1]'(by rw [length_insertAt]; exact i.isLt) = a := by
    simp only [insertAt_def]
    have htk : (s.take i.1).length = i.1 := List.length_take_of_le hi_le
    rw [List.getElem_append_right (by omega)]
    simp [htk]
  have hget_gt : ∀ t (ht1 : i.1 < t) (ht2 : t < (insertAt s i a).length),
      (insertAt s i a)[t]'ht2 = s[t - 1]'(by rw [length_insertAt] at ht2; omega) :=
    fun t ht1 ht2 ↦ by
      simp only [insertAt_def]
      have htk : (s.take i.1).length = i.1 := List.length_take_of_le hi_le
      rw [List.getElem_append_right (by omega)]
      have hsub : t - (s.take i.1).length = (t - 1 - i.1) + 1 := by omega
      simp only [hsub, List.getElem_cons_succ, List.getElem_drop]
      congr 1; omega
  have h_adj_s : ∀ idx (h1 : idx + 1 < s.length),
      s[idx]'(Nat.lt_trans (Nat.lt_succ_self idx) h1) ≠ s[idx + 1]'h1 :=
    fun idx h1 h ↦ by
      rw [getElem_finiteInfSeqBlockWord_two_one N idx (Nat.lt_trans (Nat.lt_succ_self idx) h1),
        getElem_finiteInfSeqBlockWord_two_one N (idx + 1) h1] at h
      by_cases hm : idx % 2 = 0
      · have hm1 : (idx + 1) % 2 ≠ 0 := by omega
        simp only [hm, hm1, ↓reduceIte] at h
        cases h
      · have hm1 : (idx + 1) % 2 = 0 := by omega
        simp only [hm, hm1, ↓reduceIte] at h
        cases h
  have hq_congr : (insertAt s i a)[q.1]'q.isLt = (insertAt s i a)[p.1 + 1]'hp_lt_len := by
    congr 1
  have hp_eq : (insertAt s i a)[p.1]'p.isLt = (insertAt s i a)[p.1 + 1]'hp_lt_len :=
    heq.trans hq_congr
  by_cases hp_lt_i : p.1 + 1 < i.1
  · rw [hget_lt p.1 (by omega), hget_lt (p.1 + 1) hp_lt_i] at hp_eq
    exact h_adj_s p.1 (Nat.lt_of_lt_of_eq (by omega : p.1 + 1 < 2 * N) hs_len.symm) hp_eq
  · by_cases hp1_eq : p.1 + 1 = i.1
    · have hp_congr : (insertAt s i a)[p.1 + 1]'hp_lt_len =
          (insertAt s i a)[i.1]'(by rw [length_insertAt]; exact i.isLt) := by congr 1
      rw [hget_lt p.1 (by omega), hp_congr, hget_self,
        getElem_finiteInfSeqBlockWord_two_one N p.1
          (Nat.lt_of_lt_of_eq (by omega : p.1 < 2 * N) hs_len.symm)] at hp_eq
      dsimp only [a] at hp_eq
      by_cases hm : p.1 % 2 = 0
      · simp only [hm, ↓reduceIte] at hp_eq; cases hp_eq
      · simp only [hm, ↓reduceIte] at hp_eq
        have hdiv0 : p.1 / 2 = 0 := congrArg Fin.val (Sum.inr.inj hp_eq)
        omega
    · by_cases hp_eq_i : p.1 = i.1
      · have hp_congr : (insertAt s i a)[p.1]'p.isLt =
            (insertAt s i a)[i.1]'(by rw [length_insertAt]; exact i.isLt) := by congr 1
        have hp1_s : p.1 + 1 - 1 < s.length :=
          Nat.lt_of_lt_of_eq (by omega : p.1 + 1 - 1 < 2 * N) hs_len.symm
        have hi_s : i.1 < s.length :=
          Nat.lt_of_lt_of_eq (by omega : i.1 < 2 * N) hs_len.symm
        have hs_congr : s[p.1 + 1 - 1]'hp1_s = s[i.1]'hi_s := by
          simp only [Nat.add_sub_cancel, hp_eq_i]
        rw [hp_congr, hget_self, hget_gt (p.1 + 1) (by omega) hp_lt_len, hs_congr,
          getElem_finiteInfSeqBlockWord_two_one N i.1 hi_s] at hp_eq
        dsimp only [a] at hp_eq
        by_cases hm : i.1 % 2 = 0
        · simp only [hm, ↓reduceIte] at hp_eq; cases hp_eq
        · simp only [hm, ↓reduceIte] at hp_eq
          have hdiv0 : i.1 / 2 = 0 := (congrArg Fin.val (Sum.inr.inj hp_eq)).symm
          omega
      · have hp_s : p.1 - 1 < s.length :=
          Nat.lt_of_lt_of_eq (by omega : p.1 - 1 < 2 * N) hs_len.symm
        have hp1_s : p.1 + 1 - 1 < s.length :=
          Nat.lt_of_lt_of_eq (by omega : p.1 + 1 - 1 < 2 * N) hs_len.symm
        have hs_congr : s[p.1 + 1 - 1]'hp1_s =
            s[(p.1 - 1) + 1]'(Nat.lt_of_lt_of_eq (by omega : p.1 - 1 + 1 < 2 * N) hs_len.symm) := by
          congr 1; omega
        rw [hget_gt p.1 (by omega) p.isLt, hget_gt (p.1 + 1) (by omega) hp_lt_len,
          hs_congr] at hp_eq
        exact h_adj_s (p.1 - 1)
          (Nat.lt_of_lt_of_eq (by omega : p.1 - 1 + 1 < 2 * N) hs_len.symm) hp_eq

private lemma insertAt_finiteInfSeqBlock_two_one_avoids_aabba (N : ℕ) (hN : 1 ≤ N)
    (i : Fin ((finiteInfSeqBlockWord 2 1 N).length + 1)) (hi : 2 ≤ i.1) :
    AvoidsSeq (insertAt (finiteInfSeqBlockWord 2 1 N) i (Sum.inr ⟨0, by omega⟩))
      ([0, 0, 1, 1, 0] : List (Fin 2)) := by
  let s : List (Fin (2 - 1) ⊕ Fin N) := finiteInfSeqBlockWord 2 1 N
  let a : Fin (2 - 1) ⊕ Fin N := Sum.inr ⟨0, by omega⟩
  let w := insertAt s i a
  have hs_len : s.length = 2 * N := by rw [length_finiteInfSeqBlockWord]; ring
  have hw_len : w.length = 2 * N + 1 := by simp only [w, length_insertAt, hs_len]
  have hi_le : i.1 ≤ s.length := Nat.lt_succ_iff.mp i.isLt
  have hi_le_2N : i.1 ≤ 2 * N := hs_len ▸ hi_le
  have hget_lt : ∀ t (ht : t < i.1),
      w[t]'(Nat.lt_of_lt_of_eq (by omega : t < 2 * N + 1) hw_len.symm) =
        s[t]'(Nat.lt_of_lt_of_eq (by omega : t < 2 * N) hs_len.symm) := fun t ht ↦ by
    simp only [w, insertAt_def]
    rw [List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take]
  have hget_self : w[i.1]'(by simp only [w, length_insertAt]; exact i.isLt) = a := by
    simp only [w, insertAt_def]
    have htk : (s.take i.1).length = i.1 := List.length_take_of_le hi_le
    rw [List.getElem_append_right (by omega)]
    simp [htk]
  have hget_gt : ∀ t (ht1 : i.1 < t) (ht2 : t < w.length),
      w[t]'ht2 = s[t - 1]'(by simp only [w, length_insertAt] at ht2; omega) :=
    fun t ht1 ht2 ↦ by
      simp only [w, insertAt_def]
      have htk : (s.take i.1).length = i.1 := List.length_take_of_le hi_le
      rw [List.getElem_append_right (by omega)]
      have hsub : t - (s.take i.1).length = (t - 1 - i.1) + 1 := by omega
      simp only [hsub, List.getElem_cons_succ, List.getElem_drop]
      congr 1; omega
  have hinr_loc : ∀ t : Fin w.length, ∀ m : Fin N, w[t.1] = Sum.inr m →
      (t.1 < i.1 ∧ t.1 = 2 * m.1 + 1) ∨
      (t.1 = i.1 ∧ m.1 = 0) ∨
      (i.1 < t.1 ∧ t.1 = 2 * m.1 + 2) := fun t m hwt ↦ by
    have ht_w : t.1 < 2 * N + 1 := hw_len ▸ t.isLt
    rcases lt_trichotomy t.1 i.1 with hlt | heq | hgt
    · have ht_s : t.1 < s.length := Nat.lt_of_lt_of_eq (by omega : t.1 < 2 * N) hs_len.symm
      rw [hget_lt t.1 hlt, getElem_finiteInfSeqBlockWord_two_one N t.1 ht_s] at hwt
      by_cases hm : t.1 % 2 = 0
      · simp only [hm, ↓reduceIte] at hwt; cases hwt
      · simp only [hm, ↓reduceIte] at hwt
        have hval : t.1 / 2 = m.1 := congrArg Fin.val (Sum.inr.inj hwt)
        left; exact ⟨hlt, by omega⟩
    · have hself : w[t.1]'t.isLt = a := by convert hget_self using 2
      rw [hself] at hwt
      have hval : 0 = m.1 := congrArg Fin.val (Sum.inr.inj hwt)
      right; left; exact ⟨heq, hval.symm⟩
    · have ht1_s : t.1 - 1 < s.length :=
        Nat.lt_of_lt_of_eq (by omega : t.1 - 1 < 2 * N) hs_len.symm
      rw [hget_gt t.1 hgt t.isLt,
        getElem_finiteInfSeqBlockWord_two_one N (t.1 - 1) ht1_s] at hwt
      by_cases hm : (t.1 - 1) % 2 = 0
      · simp only [hm, ↓reduceIte] at hwt; cases hwt
      · simp only [hm, ↓reduceIte] at hwt
        have hval : (t.1 - 1) / 2 = m.1 := congrArg Fin.val (Sum.inr.inj hwt)
        right; right; exact ⟨hgt, by omega⟩
  have hpair_not_pos_inr : ∀ t₁ t₂ : Fin w.length, t₁ < t₂ → w[t₁.1] = w[t₂.1] →
      w[t₁.1] = Sum.inl 0 ∨ w[t₁.1] = Sum.inr ⟨0, by omega⟩ := fun t₁ t₂ hlt heq ↦ by
    rcases h1 : w[t₁.1] with z | m
    · left; exact congrArg Sum.inl (Fin.ext (by omega))
    · right
      rcases eq_or_ne m.1 0 with hm0 | hm0
      · exact congrArg Sum.inr (Fin.ext hm0)
      · exfalso
        have hl1 := hinr_loc t₁ m h1
        have hl2 := hinr_loc t₂ m (heq.symm.trans h1)
        have hlt_val : t₁.1 < t₂.1 := hlt
        rcases hl1 with ⟨h1lt, h1eq⟩ | ⟨_, hm_eq⟩ | ⟨h1gt, h1eq⟩
        · rcases hl2 with ⟨_, h2eq⟩ | ⟨_, hm_eq⟩ | ⟨h2gt, h2eq⟩
          · omega
          · exact hm0 hm_eq
          · omega
        · exact hm0 hm_eq
        · rcases hl2 with ⟨h2lt, _⟩ | ⟨h2eq, _⟩ | ⟨_, h2eq⟩
          · omega
          · omega
          · omega
  intro hcont
  rw [containsSeqCopy_iff_exists_orderEmbedding] at hcont
  obtain ⟨e, he⟩ := hcont
  have he01 : w[(e 0).1] = w[(e 1).1] := (he 0 1).mp (by decide)
  have he04 : w[(e 0).1] = w[(e 4).1] := (he 0 4).mp (by decide)
  have he23 : w[(e 2).1] = w[(e 3).1] := (he 2 3).mp (by decide)
  have he02 : w[(e 0).1] ≠ w[(e 2).1] := fun h ↦ by
    have := (he 0 2).mpr h
    exact absurd this (by decide)
  have he01_lt : e 0 < e 1 := e.strictMono (by decide)
  have he12_lt : e 1 < e 2 := e.strictMono (by decide)
  have he23_lt : e 2 < e 3 := e.strictMono (by decide)
  have he14_lt : e 1 < e 4 := e.strictMono (by decide)
  have hw0_eq : w[(e 0).1] = Sum.inl 0 := by
    rcases hpair_not_pos_inr (e 0) (e 1) he01_lt he01 with h_inl | h_inr
    · exact h_inl
    · exfalso
      have hl0 := hinr_loc (e 0) ⟨0, by omega⟩ h_inr
      have hl1 := hinr_loc (e 1) ⟨0, by omega⟩ (he01.symm.trans h_inr)
      have hl4 := hinr_loc (e 4) ⟨0, by omega⟩ (he04.symm.trans h_inr)
      have h01 : (e 0).1 < (e 1).1 := he01_lt
      have h14 : (e 1).1 < (e 4).1 := he14_lt
      rcases hl0 with ⟨_, h0eq⟩ | ⟨h0eq, _⟩ | ⟨h0gt, h0eq⟩ <;>
        rcases hl1 with ⟨_, h1eq⟩ | ⟨h1eq, _⟩ | ⟨h1gt, h1eq⟩ <;>
        rcases hl4 with ⟨_, h4eq⟩ | ⟨h4eq, _⟩ | ⟨h4gt, h4eq⟩ <;>
        omega
  have hw2_eq : w[(e 2).1] = Sum.inr ⟨0, by omega⟩ := by
    rcases hpair_not_pos_inr (e 2) (e 3) he23_lt he23 with h_inl | h_inr
    · exact absurd (hw0_eq.trans h_inl.symm) he02
    · exact h_inr
  have hl2 := hinr_loc (e 2) ⟨0, by omega⟩ hw2_eq
  have hl3 := hinr_loc (e 3) ⟨0, by omega⟩ (he23.symm.trans hw2_eq)
  have h01 : (e 0).1 < (e 1).1 := he01_lt
  have h12 : (e 1).1 < (e 2).1 := he12_lt
  have h23 : (e 2).1 < (e 3).1 := he23_lt
  rcases hl2 with ⟨_, h2eq⟩ | ⟨h2eq, _⟩ | ⟨h2gt, h2eq⟩ <;>
    rcases hl3 with ⟨_, h3eq⟩ | ⟨h3eq, _⟩ | ⟨h3gt, h3eq⟩ <;>
    omega

/-- Parametric refutation of the unqualified interior-insertion claim in the remark following
`\label{thm: infinite sequences}` (L761–771): for `u = [0, 0, 1, 1, 0]` (`aabba`), `u` is
nonempty, strongly irreducible, has every letter appearing at least twice, has
`distinctLetterCount u = 2` and maximal avoiding period `p = 1`, yet for **every** constant
`k : ℕ` and every `N ≥ 2 * max k 2 + 1`, inserting the boundary letter `Sum.inr ⟨0, _⟩` at
the interior index `i = max k 2 * 2` (between `t[k]` and `t[N - k]`) preserves both
`2`-sparsity and `u`-avoidance. -/
theorem remark_finiteInfSeqBlock_unqualified_false :
    let u : List (Fin 2) := [0, 0, 1, 1, 0]
    u ≠ [] ∧
      IsSeqStronglyIrreducible u ∧
      (∀ x ∈ u, ∃ i j : Fin u.length, i < j ∧ u[i] = x ∧ u[j] = x) ∧
      distinctLetterCount u = 2 ∧
      AvoidsSeqBi (periodicBlockWord 2 1) u ∧
      ContainsSeqCopyBi (periodicBlockWord 2 2) u ∧
      ∀ k N : ℕ, 2 * max k 2 + 1 ≤ N →
        let s := finiteInfSeqBlockWord 2 1 N
        ∃ (i : Fin (s.length + 1)) (a : Fin (2 - 1) ⊕ Fin N),
          k * 2 ≤ i.1 ∧ i.1 ≤ (N - k) * 2 ∧
          IsRSparse 2 (insertAt s i a) ∧ AvoidsSeq (insertAt s i a) u := by
  dsimp only
  have hu_ne : ([0, 0, 1, 1, 0] : List (Fin 2)) ≠ [] := by decide
  have hstr : IsSeqStronglyIrreducible ([0, 0, 1, 1, 0] : List (Fin 2)) := by
    intro a ha b hb hne
    fin_cases a <;> fin_cases b
    · exact absurd rfl hne
    · exact ⟨⟨4, by decide⟩, ⟨2, by decide⟩, by decide, by decide, by decide⟩
    · exact ⟨⟨2, by decide⟩, ⟨0, by decide⟩, by decide, by decide, by decide⟩
    · exact absurd rfl hne
  have hrep : ∀ x ∈ ([0, 0, 1, 1, 0] : List (Fin 2)),
      ∃ i j : Fin ([0, 0, 1, 1, 0] : List (Fin 2)).length,
        i < j ∧ ([0, 0, 1, 1, 0] : List (Fin 2))[i] = x ∧
          ([0, 0, 1, 1, 0] : List (Fin 2))[j] = x := by
    intro x _
    fin_cases x
    · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, by decide, by decide⟩
    · exact ⟨⟨2, by decide⟩, ⟨3, by decide⟩, by decide, by decide, by decide⟩
  have hdist : distinctLetterCount ([0, 0, 1, 1, 0] : List (Fin 2)) = 2 := by
    rw [distinctLetterCount_eq_toFinset_card]; decide
  have hav1_raw :
      AvoidsSeqBi (periodicBlockWord (distinctLetterCount ([0, 0, 1, 1, 0] : List (Fin 2))) 1)
        ([0, 0, 1, 1, 0] : List (Fin 2)) :=
    avoidsSeqBi_periodicBlockWord_one (by rw [hdist]) hrep
  have hav1 : AvoidsSeqBi (periodicBlockWord 2 1) ([0, 0, 1, 1, 0] : List (Fin 2)) := by
    revert hav1_raw
    rw [hdist]
    exact id
  refine ⟨hu_ne, hstr, hrep, hdist, hav1, periodicBlockWord_two_two_contains_aabba,
    fun k N hN ↦ ?_⟩
  have hk2 : 2 ≤ max k 2 := le_max_right k 2
  have hk_le : k ≤ max k 2 := le_max_left k 2
  have hN2 : 2 ≤ N := by omega
  have hmax_le : max k 2 ≤ N - k := by omega
  have hlen : (finiteInfSeqBlockWord 2 1 N).length = 2 * N := by
    rw [length_finiteInfSeqBlockWord]; ring
  let i : Fin ((finiteInfSeqBlockWord 2 1 N).length + 1) := ⟨max k 2 * 2, by omega⟩
  let a : Fin (2 - 1) ⊕ Fin N := Sum.inr ⟨0, by omega⟩
  refine ⟨i, a, Nat.mul_le_mul_right 2 hk_le, Nat.mul_le_mul_right 2 hmax_le, ?_, ?_⟩
  · exact insertAt_finiteInfSeqBlock_two_one_isRSparse N hN2 i (by dsimp [i]; omega)
  · exact insertAt_finiteInfSeqBlock_two_one_avoids_aabba N (by omega) i (by dsimp [i]; omega)

/-- Concrete specialization of `remark_finiteInfSeqBlock_unqualified_false` at the margin
`k = u.length + 2 = 7` and `N = 15`, where inserting `Sum.inr ⟨0, _⟩` at index `14`
(between `t[7]` and `t[8]`) preserves `2`-sparsity and `aabba`-avoidance. -/
theorem remark_finiteInfSeqBlock_aabba_counterexample :
    let u : List (Fin 2) := [0, 0, 1, 1, 0]
    let N : ℕ := 15
    let margin : ℕ := u.length + 2
    let s := finiteInfSeqBlockWord 2 1 N
    let i : Fin (s.length + 1) := ⟨margin * 2, by rw [length_finiteInfSeqBlockWord]; decide⟩
    let a : Fin (2 - 1) ⊕ Fin N := Sum.inr ⟨0, by decide⟩
    margin * 2 ≤ i.1 ∧ i.1 ≤ (N - margin) * 2 ∧
      IsRSparse 2 (insertAt s i a) ∧ AvoidsSeq (insertAt s i a) u := by
  dsimp only
  refine ⟨le_rfl, by decide,
    insertAt_finiteInfSeqBlock_two_one_isRSparse 15 (by decide) _ (by decide),
    insertAt_finiteInfSeqBlock_two_one_avoids_aabba 15 (by decide) _ (by decide)⟩

end Papers.arxiv_2512_17683
