module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shao-Hua Liu, "New $r$-Euler-Mahonian
   Statistics Involving Denert's Statistic", arXiv:2508.12717, https://arxiv.org/abs/2508.12717,
   DOI: https://doi.org/10.37236/15094. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12717.DenertBijection

/-!
# Proof that $(\mathrm{exc}_r, \mathrm{den})$ is $r$-Euler--Mahonian and Table 1 Witness

This module establishes Theorem 1.3 of `arxiv-2508.12717`
(`New_r_Euler_Mahonian_statistics.tex`, Section 3) under standard Lean axioms, together with the
full concrete witness on `Fin 6` / `Fin 7` corresponding to Table 1:

1. **Proof that $(\mathrm{exc}_r, \mathrm{den})$ is $r$-Euler--Mahonian (Section 3)**:
   Using the low-level excedance and non-excedance subsets `rLevelA` and `rLevelB` and the initial
   segment property `mem_rLevelB_sortedPosList_getElem_iff`, we derive
   `rLevelExcedanceSet_phiDen_br`, `rLevelExcedanceSet_phiDen`, `rLevelExcedanceCount_phiDen`, and
   deduce `rLevelExcedanceCount_denert_isREulerMahonian` via Rawlings's step-bijection criterion.
2. **Computational witness (`denertBijection_witness`)**:
   Verifies the `Fin 6` $\to$ `Fin 7` example from Section 3 and Table 1 of `arxiv-2508.12717`,
   including `σ.excedanceSet = {0, 3}`, all seven image words `(phiDen 6 σ c).toWord` for
   $c = 0..6$, inverse recovery `psiDen 6`, and all values of
   $(\mathrm{exc}_r, \mathrm{den})$ across $r = 1..6$.

## Main declarations

* `Papers.arxiv_2508_12717.rLevelA`, `Papers.arxiv_2508_12717.rLevelA_def`,
  `Papers.arxiv_2508_12717.mem_rLevelA_iff`,
  `Papers.arxiv_2508_12717.rLevelB`, `Papers.arxiv_2508_12717.rLevelB_def`,
  `Papers.arxiv_2508_12717.mem_rLevelB_iff`,
  `Papers.arxiv_2508_12717.rLevelExcedanceCount_add_card_rLevelA`,
  `Papers.arxiv_2508_12717.card_rLevelA_add_card_rLevelB`,
  `Papers.arxiv_2508_12717.excedanceCount_add_card_rLevelB`,
  `Papers.arxiv_2508_12717.mem_rLevelB_sortedPosList_getElem_iff`,
  `Papers.arxiv_2508_12717.rLevelExcedanceSet_phiDen_br`,
  `Papers.arxiv_2508_12717.rLevelExcedanceSet_phiDen`,
  `Papers.arxiv_2508_12717.rLevelExcedanceCount_phiDen`,
  `Papers.arxiv_2508_12717.rLevelExcedanceCount_denert_isREulerMahonian`: proof that
  $(\mathrm{exc}_r, \mathrm{den})$ is $r$-Euler--Mahonian.
* `Papers.arxiv_2508_12717.denertBijection_witness`: full Table 1 witness on `Fin 6` / `Fin 7`.

## Source correspondence

- `New_r_Euler_Mahonian_statistics.tex`:
  - `\label{Proof of Theorem 1.3}`,
    `\label{mian-theorem-(excr,den)}`: `rLevelA`, `rLevelB`,
    `rLevelExcedanceCount_add_card_rLevelA`, `card_rLevelA_add_card_rLevelB`,
    `excedanceCount_add_card_rLevelB`, `mem_rLevelB_sortedPosList_getElem_iff`,
    `rLevelExcedanceSet_phiDen_br`, `rLevelExcedanceSet_phiDen`,
    `rLevelExcedanceCount_phiDen`, `rLevelExcedanceCount_denert_isREulerMahonian`.
  - Section 3 example and `\label{Table-1}` (lines 940--978): `denertBijection_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_12717

open Equiv Equiv.Perm

/-! ### Section 3: $(\mathrm{exc}_r, \mathrm{den})$ is $r$-Euler--Mahonian -/

section RLevelExcedanceAndDenert

/-- The finset $A_r(\sigma) = \{i \in \mathrm{Exc}(\sigma) \mid (i : \mathbb{N}) + 1 < r\}$ of
excedances of $\sigma$ strictly below level $r$. -/
def rLevelA {n : ℕ} (σ : Perm (Fin n)) (r : ℕ) : Finset (Fin n) :=
  σ.excedanceSet.filter fun i : Fin n ↦ (i : ℕ) + 1 < r

/-- Definitional expansion of `rLevelA`. -/
lemma rLevelA_def {n : ℕ} (σ : Perm (Fin n)) (r : ℕ) :
    rLevelA σ r = σ.excedanceSet.filter fun i : Fin n ↦ (i : ℕ) + 1 < r := rfl

/-- Membership characterization of `rLevelA`. -/
@[simp, grind =]
theorem mem_rLevelA_iff {n : ℕ} (σ : Perm (Fin n)) (r : ℕ) (i : Fin n) :
    i ∈ rLevelA σ r ↔ i < σ i ∧ (i : ℕ) + 1 < r := by
  simp [rLevelA_def]

/-- The finset $B_r(\sigma) = \{i \in \mathrm{Exc}(\sigma)^c \mid (i : \mathbb{N}) + 1 < r\}$ of
non-excedances of $\sigma$ strictly below level $r$. -/
def rLevelB {n : ℕ} (σ : Perm (Fin n)) (r : ℕ) : Finset (Fin n) :=
  σ.excedanceSetᶜ.filter fun i : Fin n ↦ (i : ℕ) + 1 < r

/-- Definitional expansion of `rLevelB`. -/
lemma rLevelB_def {n : ℕ} (σ : Perm (Fin n)) (r : ℕ) :
    rLevelB σ r = σ.excedanceSetᶜ.filter fun i : Fin n ↦ (i : ℕ) + 1 < r := rfl

/-- Membership characterization of `rLevelB`. -/
@[simp, grind =]
theorem mem_rLevelB_iff {n : ℕ} (σ : Perm (Fin n)) (r : ℕ) (i : Fin n) :
    i ∈ rLevelB σ r ↔ σ i ≤ i ∧ (i : ℕ) + 1 < r := by
  simp [rLevelB_def, not_lt]

/-- Partition of excedances at level `r`:
`σ.rLevelExcedanceCount r + (rLevelA σ r).card = σ.excedanceCount`. -/
theorem rLevelExcedanceCount_add_card_rLevelA {n : ℕ} (σ : Perm (Fin n)) (r : ℕ) :
    σ.rLevelExcedanceCount r + (rLevelA σ r).card = σ.excedanceCount := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := σ.excedanceSet)
    (fun i : Fin n ↦ (i : ℕ) + 1 < r)
  have hfilt : (σ.excedanceSet.filter fun i : Fin n ↦ ¬ (i : ℕ) + 1 < r) =
      σ.rLevelExcedanceSet r := by
    ext i
    simp only [Finset.mem_filter, mem_excedanceSet_iff, not_lt, mem_rLevelExcedanceSet_iff]
  rw [← rLevelA_def, hfilt, ← rLevelExcedanceCount_def, ← excedanceCount_def] at hsplit
  omega

/-- For `1 ≤ r ≤ n + 1`, the low-level excedances and low-level non-excedances partition the
first `r - 1` positions: `(rLevelA σ r).card + (rLevelB σ r).card = r - 1`. -/
theorem card_rLevelA_add_card_rLevelB {n r : ℕ} (σ : Perm (Fin n))
    (hr : 1 ≤ r) (hrn : r ≤ n + 1) :
    (rLevelA σ r).card + (rLevelB σ r).card = r - 1 := by
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) + 1 < r
  have hsplit := Finset.card_filter_add_card_filter_not (s := S)
    (fun i : Fin n ↦ i ∈ σ.excedanceSet)
  have hA : S.filter (fun i : Fin n ↦ i ∈ σ.excedanceSet) = rLevelA σ r := by
    ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, mem_excedanceSet_iff,
      mem_rLevelA_iff, and_comm]
  have hB : S.filter (fun i : Fin n ↦ i ∉ σ.excedanceSet) = rLevelB σ r := by
    ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, mem_excedanceSet_iff,
      not_lt, mem_rLevelB_iff, and_comm]
  have hS_eq : S = Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < r - 1 := by
    ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hS_card : S.card = r - 1 := by
    rw [hS_eq, Fin.card_filter_val_lt, Nat.min_eq_right (by omega)]
  rw [hA, hB, hS_card] at hsplit
  exact hsplit

/-- For `1 ≤ r ≤ n + 1`,
`σ.excedanceCount + (rLevelB σ r).card = σ.rLevelExcedanceCount r + (r - 1)`. -/
theorem excedanceCount_add_card_rLevelB {n r : ℕ} (σ : Perm (Fin n))
    (hr : 1 ≤ r) (hrn : r ≤ n + 1) :
    σ.excedanceCount + (rLevelB σ r).card = σ.rLevelExcedanceCount r + (r - 1) := by
  have h1 := rLevelExcedanceCount_add_card_rLevelA σ r
  have h2 := card_rLevelA_add_card_rLevelB σ hr hrn
  omega

/-- Because `rLevelB σ r` is an initial segment of `σ.excedanceSetᶜ`, the `d0`-th entry of
`sortedPosList σ.excedanceSetᶜ` belongs to `rLevelB σ r` if and only if `d0 < (rLevelB σ r).card`.
-/
theorem mem_rLevelB_sortedPosList_getElem_iff {n : ℕ} (σ : Perm (Fin n)) (r : ℕ)
    {d0 : ℕ} (hd0 : d0 < (sortedPosList σ.excedanceSetᶜ).length) :
    (sortedPosList σ.excedanceSetᶜ)[d0]'hd0 ∈ rLevelB σ r ↔ d0 < (rLevelB σ r).card := by
  let Q := sortedPosList σ.excedanceSetᶜ
  have hpw := List.pairwise_iff_getElem.mp (pairwise_lt_sortedPosList σ.excedanceSetᶜ)
  have hnd := nodup_sortedPosList σ.excedanceSetᶜ
  constructor
  · intro hmem
    have hlt_r : (Q[d0]'hd0 : ℕ) + 1 < r := ((mem_rLevelB_iff σ r _).mp hmem).2
    have hcard : (Finset.univ : Finset (Fin (d0 + 1))).card ≤ (rLevelB σ r).card := by
      refine Finset.card_le_card_of_injOn
        (fun j : Fin (d0 + 1) ↦ Q[j.val]'(lt_of_lt_of_le j.isLt hd0))
        (fun j _ ↦ ?_) (fun j₁ _ j₂ _ heq ↦ Fin.ext (hnd.getElem_inj_iff.mp heq))
      have hj_lt : j.val < Q.length := lt_of_lt_of_le j.isLt hd0
      have hj_Pc : Q[j.val]'hj_lt ∈ σ.excedanceSetᶜ :=
        (mem_sortedPosList_iff σ.excedanceSetᶜ _).mp (List.getElem_mem hj_lt)
      have hj_le_d0 : (Q[j.val]'hj_lt : ℕ) ≤ (Q[d0]'hd0 : ℕ) := by
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ j.isLt) with hlt | heq
        · exact (Fin.lt_def.mp (hpw j.val d0 hj_lt hd0 hlt)).le
        · simp_rw [heq]; exact le_rfl
      exact (mem_rLevelB_iff σ r _).mpr
        ⟨not_lt.mp (by simpa [Finset.mem_compl, mem_excedanceSet_iff] using hj_Pc),
          lt_of_le_of_lt (Nat.succ_le_succ hj_le_d0) hlt_r⟩
    simpa [Finset.card_univ, Fintype.card_fin] using hcard
  · intro hd0_lt
    by_contra hnot
    have hge_r : r ≤ (Q[d0]'hd0 : ℕ) + 1 := by
      have hPc : Q[d0]'hd0 ∈ σ.excedanceSetᶜ :=
        (mem_sortedPosList_iff σ.excedanceSetᶜ _).mp (List.getElem_mem hd0)
      rw [mem_rLevelB_iff] at hnot
      have hle : σ (Q[d0]'hd0) ≤ Q[d0]'hd0 :=
        not_lt.mp (by simpa [Finset.mem_compl, mem_excedanceSet_iff] using hPc)
      dsimp only [Q] at hnot hle ⊢
      omega
    have hsub : rLevelB σ r ⊆ (Q.take d0).toFinset := by
      intro x hx
      have hx_Pc : x ∈ σ.excedanceSetᶜ := by
        rw [rLevelB_def] at hx; exact (Finset.mem_filter.mp hx).1
      have hx_lt_r : (x : ℕ) + 1 < r := ((mem_rLevelB_iff σ r x).mp hx).2
      have hx_Q : x ∈ Q := (mem_sortedPosList_iff σ.excedanceSetᶜ x).mpr hx_Pc
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hx_Q
      have hj_lt_d0 : j < d0 := by
        by_contra hge
        have hle_x : (Q[d0]'hd0 : ℕ) ≤ (x : ℕ) := by
          rcases lt_or_eq_of_le (not_lt.mp hge) with hlt | rfl
          · rw [← hj_eq]; exact (Fin.lt_def.mp (hpw d0 j hd0 hj hlt)).le
          · rw [← hj_eq]
        omega
      rw [List.mem_toFinset, List.mem_iff_getElem]
      refine ⟨j, ?_, ?_⟩
      · rw [List.length_take]; exact Nat.lt_min.mpr ⟨hj_lt_d0, hj⟩
      · rw [List.getElem_take, hj_eq]
    have hle_card : (rLevelB σ r).card ≤ d0 := by
      calc (rLevelB σ r).card ≤ (Q.take d0).toFinset.card := Finset.card_le_card hsub
        _ ≤ (Q.take d0).length := List.toFinset_card_le _
        _ = d0 := List.length_take_of_le hd0.le
    omega

/-- Threshold form of the $r$-level excedance-finset update under `phiDen` splitting at
`(c : ℕ) ≤ σ.excedanceCount + (rLevelB σ r).card`. -/
theorem rLevelExcedanceSet_phiDen_br {m r : ℕ} (σ : Perm (Fin m)) (c : Fin (m + 1)) :
    (phiDen m σ c).rLevelExcedanceSet r =
      if hc : (c : ℕ) ≤ σ.excedanceCount + (rLevelB σ r).card then
        (σ.rLevelExcedanceSet r).map Fin.castSuccEmb
      else
        insert ((sortedPosList σ.excedanceSetᶜ)[(c : ℕ) - σ.excedanceCount - 1]'(by
          rw [length_sortedPosList, Finset.card_compl, Fintype.card_fin, ← excedanceCount_def]
          have := Nat.le_of_lt_succ c.isLt
          omega)).castSucc
          ((σ.rLevelExcedanceSet r).map Fin.castSuccEmb) := by
  have hmem_r : ∀ {n : ℕ} (τ : Perm (Fin n)) (i : Fin n),
      i ∈ τ.rLevelExcedanceSet r ↔ i ∈ τ.excedanceSet ∧ r ≤ (i : ℕ) + 1 := by
    intro n τ i
    rw [mem_rLevelExcedanceSet_iff, mem_excedanceSet_iff]
  by_cases hc_br : (c : ℕ) ≤ σ.excedanceCount + (rLevelB σ r).card
  · rw [dite_eq_left hc_br]
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [hmem_r, Finset.mem_map, Fin.coe_castSuccEmb]
      refine ⟨fun ⟨hlast, _⟩ ↦ absurd hlast (not_mem_excedanceSet_last _),
        fun ⟨j, _, hj⟩ ↦ absurd hj (Fin.castSucc_lt_last j).ne⟩
    · simp only [hmem_r, Finset.mem_map, Fin.coe_castSuccEmb, Fin.castSucc_inj, exists_eq_right,
        Fin.val_castSucc]
      by_cases hc_le : (c : ℕ) ≤ σ.excedanceCount
      · rw [excedanceSet_phiDen_le σ hc_le, Finset.mem_map]
        simp only [Fin.coe_castSuccEmb, Fin.castSucc_inj, exists_eq_right]
      · have hc_gt : σ.excedanceCount < (c : ℕ) := not_le.mp hc_le
        have hd0 : (c : ℕ) - σ.excedanceCount - 1 < (sortedPosList σ.excedanceSetᶜ).length := by
          rw [length_sortedPosList, Finset.card_compl, Fintype.card_fin, ← excedanceCount_def]
          have := Nat.le_of_lt_succ c.isLt; omega
        have hkd_mem :
            (sortedPosList σ.excedanceSetᶜ)[(c : ℕ) - σ.excedanceCount - 1]'hd0 ∈
              rLevelB σ r :=
          (mem_rLevelB_sortedPosList_getElem_iff σ r hd0).mpr (by omega)
        have hkd_lt :
            ((sortedPosList σ.excedanceSetᶜ)[(c : ℕ) - σ.excedanceCount - 1]'hd0 : ℕ) + 1 < r :=
          ((mem_rLevelB_iff σ r _).mp hkd_mem).2
        have hkd_notExc :
            (sortedPosList σ.excedanceSetᶜ)[(c : ℕ) - σ.excedanceCount - 1]'hd0 ∉
              σ.excedanceSet :=
          Finset.mem_compl.mp
            ((mem_sortedPosList_iff σ.excedanceSetᶜ _).mp (List.getElem_mem hd0))
        rw [excedanceSet_phiDen_gt σ hc_gt, Finset.mem_insert, Finset.mem_map]
        simp only [Fin.coe_castSuccEmb, Fin.castSucc_inj, exists_eq_right]
        constructor
        · rintro ⟨rfl | hj, hrj⟩
          · omega
          · exact ⟨hj, hrj⟩
        · rintro ⟨hj, hrj⟩
          exact ⟨Or.inr hj, hrj⟩
  · rw [dite_eq_right hc_br]
    have hc_gt : σ.excedanceCount < (c : ℕ) := by omega
    have hd0 : (c : ℕ) - σ.excedanceCount - 1 < (sortedPosList σ.excedanceSetᶜ).length := by
      rw [length_sortedPosList, Finset.card_compl, Fintype.card_fin, ← excedanceCount_def]
      have := Nat.le_of_lt_succ c.isLt; omega
    have hkd_notB :
        (sortedPosList σ.excedanceSetᶜ)[(c : ℕ) - σ.excedanceCount - 1]'hd0 ∉ rLevelB σ r :=
      fun hm ↦ by
        have hlt := (mem_rLevelB_sortedPosList_getElem_iff σ r hd0).mp hm
        omega
    have hkd_Pc :
        (sortedPosList σ.excedanceSetᶜ)[(c : ℕ) - σ.excedanceCount - 1]'hd0 ∈
          σ.excedanceSetᶜ :=
      (mem_sortedPosList_iff σ.excedanceSetᶜ _).mp (List.getElem_mem hd0)
    have hkd_ge :
        r ≤ ((sortedPosList σ.excedanceSetᶜ)[(c : ℕ) - σ.excedanceCount - 1]'hd0 : ℕ) + 1 := by
      rw [mem_rLevelB_iff] at hkd_notB
      have hle : σ ((sortedPosList σ.excedanceSetᶜ)[(c : ℕ) - σ.excedanceCount - 1]'hd0) ≤
          (sortedPosList σ.excedanceSetᶜ)[(c : ℕ) - σ.excedanceCount - 1]'hd0 :=
        not_lt.mp (by simpa [Finset.mem_compl, mem_excedanceSet_iff] using hkd_Pc)
      omega
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [hmem_r, Finset.mem_insert, Finset.mem_map, Fin.coe_castSuccEmb]
      refine ⟨fun ⟨hlast, _⟩ ↦ absurd hlast (not_mem_excedanceSet_last _),
        fun h ↦ h.elim (fun h1 ↦ absurd h1 (Fin.castSucc_lt_last _).ne')
          (fun ⟨j, _, hj⟩ ↦ absurd hj (Fin.castSucc_lt_last j).ne)⟩
    · rw [hmem_r, excedanceSet_phiDen_gt σ hc_gt, Finset.mem_insert, Finset.mem_insert,
        Finset.mem_map, Finset.mem_map]
      simp only [Fin.coe_castSuccEmb, Fin.castSucc_inj, exists_eq_right, Fin.val_castSucc, hmem_r]
      constructor
      · rintro ⟨rfl | hj, hrj⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hj, hrj⟩
      · rintro (rfl | ⟨hj, hrj⟩)
        · exact ⟨Or.inl rfl, hkd_ge⟩
        · exact ⟨Or.inr hj, hrj⟩

/-- Exact $r$-level excedance-finset update under `phiDen` for `1 ≤ r ≤ m + 1`. -/
theorem rLevelExcedanceSet_phiDen {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m + 1)
    (σ : Perm (Fin m)) (c : Fin (m + 1)) :
    (phiDen m σ c).rLevelExcedanceSet r =
      if hc : (c : ℕ) < σ.rLevelExcedanceCount r + r then
        (σ.rLevelExcedanceSet r).map Fin.castSuccEmb
      else
        insert ((sortedPosList σ.excedanceSetᶜ)[(c : ℕ) - σ.excedanceCount - 1]'(by
          rw [length_sortedPosList, Finset.card_compl, Fintype.card_fin, ← excedanceCount_def]
          have hadd := excedanceCount_add_card_rLevelB σ hr hrm
          have := Nat.le_of_lt_succ c.isLt
          omega)).castSucc
          ((σ.rLevelExcedanceSet r).map Fin.castSuccEmb) := by
  have hadd := excedanceCount_add_card_rLevelB σ hr hrm
  have hiff : (c : ℕ) < σ.rLevelExcedanceCount r + r ↔
      (c : ℕ) ≤ σ.excedanceCount + (rLevelB σ r).card := by omega
  rw [rLevelExcedanceSet_phiDen_br]
  by_cases hc : (c : ℕ) < σ.rLevelExcedanceCount r + r
  · rw [dite_eq_left hc, dite_eq_left (hiff.mp hc)]
  · rw [dite_eq_right hc, dite_eq_right (mt hiff.mpr hc)]

/-- Exact $r$-level excedance-count update under `phiDen` for `1 ≤ r ≤ m + 1`. -/
theorem rLevelExcedanceCount_phiDen {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m + 1)
    (σ : Perm (Fin m)) (c : Fin (m + 1)) :
    (phiDen m σ c).rLevelExcedanceCount r =
      if (c : ℕ) < σ.rLevelExcedanceCount r + r then
        σ.rLevelExcedanceCount r
      else
        σ.rLevelExcedanceCount r + 1 := by
  rw [rLevelExcedanceCount_def, rLevelExcedanceSet_phiDen hr hrm σ c]
  by_cases hc : (c : ℕ) < σ.rLevelExcedanceCount r + r
  · rw [dite_eq_left hc, ite_eq_left hc, Finset.card_map, ← rLevelExcedanceCount_def]
  · rw [dite_eq_right hc, ite_eq_right hc]
    have hnot :
        ((sortedPosList σ.excedanceSetᶜ)[(c : ℕ) - σ.excedanceCount - 1]'(by
          rw [length_sortedPosList, Finset.card_compl, Fintype.card_fin, ← excedanceCount_def]
          have hadd := excedanceCount_add_card_rLevelB σ hr hrm
          have := Nat.le_of_lt_succ c.isLt
          omega)).castSucc ∉ (σ.rLevelExcedanceSet r).map Fin.castSuccEmb := by
      rw [Finset.mem_map]
      rintro ⟨i, hi, heq⟩
      have hi_compl : i ∈ σ.excedanceSetᶜ :=
        (mem_sortedPosList_iff σ.excedanceSetᶜ i).mp
          ((Fin.castSucc_inj.mp heq) ▸ List.getElem_mem _)
      have hi_exc : i ∈ σ.excedanceSet :=
        (mem_excedanceSet_iff σ i).mpr ((mem_rLevelExcedanceSet_iff σ r i).mp hi).1
      exact Finset.mem_compl.mp hi_compl hi_exc
    rw [Finset.card_insert_of_notMem hnot, Finset.card_map, ← rLevelExcedanceCount_def]

/-- For every `1 ≤ r`, the pair `(rLevelExcedanceCount r, denert)` is $r$-Euler--Mahonian over
`Perm (Fin n)` for every `n : ℕ`. -/
theorem rLevelExcedanceCount_denert_isREulerMahonian {r : ℕ} (hr : 1 ≤ r) :
    IsREulerMahonian r (fun _ σ ↦ (σ.rLevelExcedanceCount r, σ.denert)) := by
  refine isREulerMahonian_of_step_bijection hr
    (fun _ σ ↦ (σ.rLevelExcedanceCount r, σ.denert))
    (fun n hn ↦ ?_)
    (fun n hrn ↦ ⟨phiDenEquiv n, fun σ c ↦ ?_⟩)
  · have hzero : (fun σ : Perm (Fin n) ↦ (σ.rLevelExcedanceCount r, σ.denert)) =
        fun σ ↦ (0, σ.denert) := by
      funext σ
      simp [rLevelExcedanceCount_eq_zero_of_le σ hn]
    rw [hzero]
    exact (denert_isMahonian n).comp (fun d ↦ (0, d))
  · simp only [phiDenEquiv_apply]
    exact ⟨rLevelExcedanceCount_phiDen hr (hrn.trans (Nat.le_succ n)) σ c, denert_phiDen σ c⟩

end RLevelExcedanceAndDenert

/-! ### Computational witness on `Fin 6` / `Fin 7` (Table 1) -/

section Witnesses

private lemma sortedPosList_eq_of_toFinset {m : ℕ} {S : Finset (Fin m)} {L : List (Fin m)}
    (hS : S = L.toFinset) (hpw : L.Pairwise (· ≤ ·)) (hnd : L.Nodup) :
    sortedPosList S = L := by
  rw [sortedPosList_def, hS]
  exact (List.toFinset_sort (· ≤ ·) hnd).mpr hpw

private lemma sortedByValPosList_eq_of_toFinset {m : ℕ} {σ : Perm (Fin m)} {S : Finset (Fin m)}
    {V L : List (Fin m)} (hV : S.image σ = V.toFinset) (hpw : V.Pairwise (· ≤ ·))
    (hnd : V.Nodup) (hmap : V.map σ.symm = L) :
    sortedByValPosList σ S = L := by
  rw [sortedByValPosList_def, hV, (List.toFinset_sort (· ≤ ·) hnd).mpr hpw, hmap]

/-- Concrete computational witness on `σ = ofWord [5, 1, 0, 4, 2, 3] (by decide) : Perm (Fin 6)`
($621534$ in $1$-indexed notation) verifying `σ.excedanceSet = {0, 3}`, `σ.excedanceCount`,
`σ.denert`, `σ.rLevelExcedanceCount 2..6`, `psiDen 6 (phiDen 6 σ c) = (σ, c)`, all seven image
words `(phiDen 6 σ c).toWord`, and
`((phiDen 6 σ c).rLevelExcedanceCount 1..6, (phiDen 6 σ c).denert)` for `c = 0..6`. -/
theorem denertBijection_witness :
    let σ : Perm (Fin 6) := ofWord [5, 1, 0, 4, 2, 3] (by decide)
    σ.excedanceSet = {0, 3} ∧ σ.excedanceCount = 2 ∧ σ.denert = 7 ∧
      σ.rLevelExcedanceCount 2 = 1 ∧ σ.rLevelExcedanceCount 3 = 1 ∧
      σ.rLevelExcedanceCount 4 = 1 ∧ σ.rLevelExcedanceCount 5 = 0 ∧
      σ.rLevelExcedanceCount 6 = 0 ∧
      (∀ c : Fin 7, psiDen 6 (phiDen 6 σ c) = (σ, c)) ∧
      (phiDen 6 σ 0).toWord = [5, 1, 0, 4, 2, 3, 6] ∧
      (phiDen 6 σ 1).toWord = [6, 1, 0, 4, 2, 5, 3] ∧
      (phiDen 6 σ 2).toWord = [6, 1, 0, 5, 4, 2, 3] ∧
      (phiDen 6 σ 3).toWord = [5, 6, 1, 4, 0, 2, 3] ∧
      (phiDen 6 σ 4).toWord = [5, 1, 6, 4, 0, 2, 3] ∧
      (phiDen 6 σ 5).toWord = [5, 1, 0, 4, 6, 2, 3] ∧
      (phiDen 6 σ 6).toWord = [5, 1, 0, 4, 2, 6, 3] ∧
      ((phiDen 6 σ 0).rLevelExcedanceCount 1, (phiDen 6 σ 0).rLevelExcedanceCount 2,
        (phiDen 6 σ 0).rLevelExcedanceCount 3, (phiDen 6 σ 0).rLevelExcedanceCount 4,
        (phiDen 6 σ 0).rLevelExcedanceCount 5, (phiDen 6 σ 0).rLevelExcedanceCount 6,
        (phiDen 6 σ 0).denert) = (2, 1, 1, 1, 0, 0, 7) ∧
      ((phiDen 6 σ 1).rLevelExcedanceCount 1, (phiDen 6 σ 1).rLevelExcedanceCount 2,
        (phiDen 6 σ 1).rLevelExcedanceCount 3, (phiDen 6 σ 1).rLevelExcedanceCount 4,
        (phiDen 6 σ 1).rLevelExcedanceCount 5, (phiDen 6 σ 1).rLevelExcedanceCount 6,
        (phiDen 6 σ 1).denert) = (2, 1, 1, 1, 0, 0, 8) ∧
      ((phiDen 6 σ 2).rLevelExcedanceCount 1, (phiDen 6 σ 2).rLevelExcedanceCount 2,
        (phiDen 6 σ 2).rLevelExcedanceCount 3, (phiDen 6 σ 2).rLevelExcedanceCount 4,
        (phiDen 6 σ 2).rLevelExcedanceCount 5, (phiDen 6 σ 2).rLevelExcedanceCount 6,
        (phiDen 6 σ 2).denert) = (2, 1, 1, 1, 0, 0, 9) ∧
      ((phiDen 6 σ 3).rLevelExcedanceCount 1, (phiDen 6 σ 3).rLevelExcedanceCount 2,
        (phiDen 6 σ 3).rLevelExcedanceCount 3, (phiDen 6 σ 3).rLevelExcedanceCount 4,
        (phiDen 6 σ 3).rLevelExcedanceCount 5, (phiDen 6 σ 3).rLevelExcedanceCount 6,
        (phiDen 6 σ 3).denert) = (3, 2, 1, 1, 0, 0, 10) ∧
      ((phiDen 6 σ 4).rLevelExcedanceCount 1, (phiDen 6 σ 4).rLevelExcedanceCount 2,
        (phiDen 6 σ 4).rLevelExcedanceCount 3, (phiDen 6 σ 4).rLevelExcedanceCount 4,
        (phiDen 6 σ 4).rLevelExcedanceCount 5, (phiDen 6 σ 4).rLevelExcedanceCount 6,
        (phiDen 6 σ 4).denert) = (3, 2, 2, 1, 0, 0, 11) ∧
      ((phiDen 6 σ 5).rLevelExcedanceCount 1, (phiDen 6 σ 5).rLevelExcedanceCount 2,
        (phiDen 6 σ 5).rLevelExcedanceCount 3, (phiDen 6 σ 5).rLevelExcedanceCount 4,
        (phiDen 6 σ 5).rLevelExcedanceCount 5, (phiDen 6 σ 5).rLevelExcedanceCount 6,
        (phiDen 6 σ 5).denert) = (3, 2, 2, 2, 1, 0, 12) ∧
      ((phiDen 6 σ 6).rLevelExcedanceCount 1, (phiDen 6 σ 6).rLevelExcedanceCount 2,
        (phiDen 6 σ 6).rLevelExcedanceCount 3, (phiDen 6 σ 6).rLevelExcedanceCount 4,
        (phiDen 6 σ 6).rLevelExcedanceCount 5, (phiDen 6 σ 6).rLevelExcedanceCount 6,
        (phiDen 6 σ 6).denert) = (3, 2, 2, 2, 1, 1, 13) := by
  intro σ
  have hexcSet : σ.excedanceSet = {0, 3} := by decide
  have hexc : σ.excedanceCount = 2 := by decide
  have hden : σ.denert = 7 := by
    simp only [denert_def, Finset.inversions_eq_filter]
    decide
  have hr2 : σ.rLevelExcedanceCount 2 = 1 := by decide
  have hr3 : σ.rLevelExcedanceCount 3 = 1 := by decide
  have hr4 : σ.rLevelExcedanceCount 4 = 1 := by decide
  have hr5 : σ.rLevelExcedanceCount 5 = 0 := by decide
  have hr6 : σ.rLevelExcedanceCount 6 = 0 := by decide
  have hsortP : (σ.excedanceSet.image σ).sort (· ≤ ·) = [4, 5] := by
    rw [show σ.excedanceSet.image σ = ([4, 5] : List (Fin 6)).toFinset by decide]
    exact (List.toFinset_sort (· ≤ ·) (by decide)).mpr (by decide)
  have hQc : sortedPosList σ.excedanceSetᶜ = [1, 2, 4, 5] :=
    sortedPosList_eq_of_toFinset (by decide) (by decide) (by decide)
  have hw0 : (phiDen 6 σ 0).toWord = [5, 1, 0, 4, 2, 3, 6] := by
    rw [phiDen_case1 σ rfl]; decide
  have hw1 : (phiDen 6 σ 1).toWord = [6, 1, 0, 4, 2, 5, 3] := by
    rw [phiDen_case2 σ (by decide) (by rw [hexc]; decide)]
    dsimp only
    simp_rw [hsortP, hexc]
    have hB : sortedByValPosList σ
        (σ.excedanceSet.filter fun i : Fin 6 ↦
          i < [4, 5][2 - ((1 : Fin 7) : ℕ)] ∧
            [4, 5][2 - ((1 : Fin 7) : ℕ)] ≤ σ i) = [0] :=
      sortedByValPosList_eq_of_toFinset (V := [5]) (by decide) (by decide) (by decide) (by decide)
    have hQ : sortedPosList (σ.excedanceSetᶜ.filter fun i : Fin 6 ↦
        [4, 5][2 - ((1 : Fin 7) : ℕ)] ≤ i) = [5] :=
      sortedPosList_eq_of_toFinset (by decide) (by decide) (by decide)
    rw [hB, hQ]; decide
  have hw2 : (phiDen 6 σ 2).toWord = [6, 1, 0, 5, 4, 2, 3] := by
    rw [phiDen_case2 σ (by decide) (by rw [hexc]; decide)]
    dsimp only
    simp_rw [hsortP, hexc]
    have hB : sortedByValPosList σ
        (σ.excedanceSet.filter fun i : Fin 6 ↦
          i < [4, 5][2 - ((2 : Fin 7) : ℕ)] ∧
            [4, 5][2 - ((2 : Fin 7) : ℕ)] ≤ σ i) = [3, 0] :=
      sortedByValPosList_eq_of_toFinset (V := [4, 5])
        (by decide) (by decide) (by decide) (by decide)
    have hQ : sortedPosList (σ.excedanceSetᶜ.filter fun i : Fin 6 ↦
        [4, 5][2 - ((2 : Fin 7) : ℕ)] ≤ i) = [4, 5] :=
      sortedPosList_eq_of_toFinset (by decide) (by decide) (by decide)
    rw [hB, hQ]; decide
  have hw3 : ∀ c : Fin 7, 2 < (c : ℕ) →
      (phiDen 6 σ c).toWord =
        (insertMaxPerm (Fin.last 6) σ *
          (([1, 2, 4, 5].drop ((c : ℕ) - 2 - 1)).map Fin.castSucc ++
            [Fin.last 6]).reverse.formPerm).toWord := by
    intro c hc
    rw [phiDen_case3 σ (by rw [hexc]; exact hc)]
    dsimp only
    rw [hexc, hQc]
  refine ⟨hexcSet, hexc, hden, hr2, hr3, hr4, hr5, hr6, fun c ↦ psiDen_phiDen σ c,
    hw0, hw1, hw2, by rw [hw3 3 (by decide)]; decide, by rw [hw3 4 (by decide)]; decide,
    by rw [hw3 5 (by decide)]; decide, by rw [hw3 6 (by decide)]; decide, ?_⟩
  simp only [rLevelExcedanceCount_phiDen (m := 6) (r := 1) (by omega) (by omega),
    rLevelExcedanceCount_phiDen (m := 6) (r := 2) (by omega) (by omega),
    rLevelExcedanceCount_phiDen (m := 6) (r := 3) (by omega) (by omega),
    rLevelExcedanceCount_phiDen (m := 6) (r := 4) (by omega) (by omega),
    rLevelExcedanceCount_phiDen (m := 6) (r := 5) (by omega) (by omega),
    rLevelExcedanceCount_phiDen (m := 6) (r := 6) (by omega) (by omega),
    rLevelExcedanceCount_one, denert_phiDen, hexc, hden, hr2, hr3, hr4, hr5, hr6]
  norm_num

end Witnesses

end Papers.arxiv_2508_12717
