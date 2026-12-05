module

public import Papers.arxiv_2505_22828.AdjacentSwapStep

import PaperLib.Combinatorics.Derangements.MajorIndex

/-!
# Conjugation Descent Step Bounds and Endpoint Inequalities

This module formalizes the conjugation descent-change bounds (`\ref{les equal 1}` and `\ref{le2}`)
and the repaired characterization of `+2` conjugation steps (`\ref{cor i}`) from Section 3.1 of
Yisca Kares, *The Range of The Des Statistic for Conjugacy Classes in $S_n$*, `arXiv:2505.22828`
(`main.tex`, lines 338–432).

## Main declarations

* `Papers.arxiv_2505_22828.natAbs_sub_descentCount_conj_transposition_le_one`: conjugation by
  `transposition i` changes `descentCount` by at most `1` whenever
  `(conjSwapOverlap π i).card ∈ {1, 2}` or `(conjSwapOverlap π i).card = 0` with non-consecutive
  `π⁻¹ (strand i)` and `π⁻¹ (strandSucc i)`.
* `Papers.arxiv_2505_22828.natAbs_sub_descentCount_conj_transposition_le_two`: unconditional
  conjugation step bound `≤ 2`.
* `Papers.arxiv_2505_22828.exists_conj_descentCount_add_two_not_apply_lt`: counterexample on
  `Fin 5` (`i = 2`) showing that `π (strand i) < π (strandSucc i)` can fail in the interior even
  when conjugation by `transposition i` increases `descentCount` by `2`.
* `Papers.arxiv_2505_22828.conjSwapOverlap_eq_zero_and_inv_succ_of_descentCount_add_two`: when
  conjugation by `transposition i` increases `descentCount` by `2`, `(conjSwapOverlap π i).card =
  0`, `(π⁻¹ (strandSucc i) : ℕ) = (π⁻¹ (strand i) : ℕ) + 1`, and
  `π⁻¹ (strand i) < π⁻¹ (strandSucc i)`.
* `Papers.arxiv_2505_22828.apply_strand_lt_apply_strandSucc_of_descentCount_add_two_of_endpoint`:
  endpoint recovery of `π (strand i) < π (strandSucc i)` when `(i : ℕ) = 0 ∨ (i : ℕ) + 2 = n`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2505.22828`), Section 3.1:

- :
  `Papers.arxiv_2505_22828.natAbs_sub_descentCount_conj_transposition_le_one`.
- :
  `Papers.arxiv_2505_22828.natAbs_sub_descentCount_conj_transposition_le_two`.
- :
  `Papers.arxiv_2505_22828.exists_conj_descentCount_add_two_not_apply_lt`,
  `Papers.arxiv_2505_22828.conjSwapOverlap_eq_zero_and_inv_succ_of_descentCount_add_two`,
  `Papers.arxiv_2505_22828.apply_strand_lt_apply_strandSucc_of_descentCount_add_two_of_endpoint`.

## Formalization Notes

- **Second inequality of  (line 429)**: when
  $\mathrm{des}(s_i^{-1} \pi s_i) - \mathrm{des}(\pi) = 2$, the first conclusion
  $\pi^{-1}(i) < \pi^{-1}(i + 1)$ holds unconditionally
  (`Papers.arxiv_2505_22828.conjSwapOverlap_eq_zero_and_inv_succ_of_descentCount_add_two`),
  whereas the second conclusion $\pi(i) < \pi(i + 1)$ fails in the interior (`Fin 5`, `i = 2`,
  `Papers.arxiv_2505_22828.exists_conj_descentCount_add_two_not_apply_lt`) and is recovered
  under the endpoint condition $i = 0$ or $i + 2 = n$ in 0-indexed coordinates
  (`Papers.arxiv_2505_22828.apply_strand_lt_apply_strandSucc_of_descentCount_add_two_of_endpoint`
  ).
-/

public section

namespace Papers.arxiv_2505_22828

open Equiv Equiv.Perm TauCeti.BraidGroup

section ConjSteps

variable {n : ℕ}

@[local simp]
private lemma transposition_inv (i : Fin (n - 1)) :
    (transposition i)⁻¹ = transposition i :=
  inv_eq_of_mul_eq_one_right (transposition_mul_self i)

private lemma strand_eq_castSucc {m : ℕ} (i : Fin m) :
    strand (n := m + 1) i = i.castSucc := Fin.ext (val_strand (n := m + 1) i)

private lemma strandSucc_eq_succ {m : ℕ} (i : Fin m) :
    strandSucc (n := m + 1) i = i.succ := Fin.ext (val_strandSucc (n := m + 1) i)

private lemma revPerm_conj_transposition {m : ℕ} (i : Fin m) :
    Fin.revPerm * transposition (n := m + 1) i * Fin.revPerm =
      transposition (n := m + 1) (Fin.revPerm i) := by
  rw [transposition_eq_swap_castSucc_succ, transposition_eq_swap_castSucc_succ]
  have h1 : (Fin.revPerm : Perm (Fin (m + 1)))⁻¹ = Fin.revPerm := by
    ext x
    simp [Fin.revPerm_apply]
  have hconj := Equiv.swap_apply_apply (Fin.revPerm : Perm (Fin (m + 1))) i.castSucc i.succ
  rw [h1] at hconj
  rw [← hconj, Fin.revPerm_apply, Fin.revPerm_apply, Fin.rev_castSucc, Fin.rev_succ,
    Fin.revPerm_apply, Equiv.swap_comm]

private lemma finset_card_sub_eq_inter_card_sub {α : Type*} [DecidableEq α]
    {A B S : Finset α} (hagree : ∀ x, x ∉ S → (x ∈ A ↔ x ∈ B)) :
    (B.card : ℤ) - A.card = (B ∩ S).card - (A ∩ S).card := by
  have hsplitA : A.card = (A \ S).card + (A ∩ S).card :=
    (Finset.card_sdiff_add_card_inter A S).symm
  have hsplitB : B.card = (B \ S).card + (B ∩ S).card :=
    (Finset.card_sdiff_add_card_inter B S).symm
  have hsdiff : A \ S = B \ S := by
    ext x
    simp only [Finset.mem_sdiff]
    exact and_congr_left (fun hx ↦ hagree x hx)
  rw [hsdiff] at hsplitA
  omega

private lemma natAbs_card_sub_le_one_of_swap_two {α : Type*} [DecidableEq α] {A B : Finset α}
    {p a b : α} (hagree : ∀ x, x ∉ ({p, a, b} : Finset α) → (x ∈ A ↔ x ∈ B))
    (hpA : p ∈ A) (hpB : p ∉ B) (haA : a ∉ A) (haB : a ∈ B) :
    Int.natAbs ((B.card : ℤ) - A.card) ≤ 1 := by
  let S : Finset α := {p, a, b}
  have hdiff := finset_card_sub_eq_inter_card_sub (A := A) (B := B) (S := S) hagree
  have hA_lo : 1 ≤ (A ∩ S).card :=
    Finset.card_pos.mpr ⟨p, Finset.mem_inter.mpr ⟨hpA, by simp [S]⟩⟩
  have hB_lo : 1 ≤ (B ∩ S).card :=
    Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨haB, by simp [S]⟩⟩
  have hA_sub : A ∩ S ⊆ {p, b} := by
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hxA, hxS⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hxS ⊢
    rcases hxS with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hxA haA
    · exact Or.inr rfl
  have hB_sub : B ∩ S ⊆ {a, b} := by
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hxB, hxS⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hxS ⊢
    rcases hxS with rfl | rfl | rfl
    · exact absurd hxB hpB
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hA_hi : (A ∩ S).card ≤ 2 := (Finset.card_le_card hA_sub).trans Finset.card_le_two
  have hB_hi : (B ∩ S).card ≤ 2 := (Finset.card_le_card hB_sub).trans Finset.card_le_two
  omega

private lemma natAbs_card_sub_le_one_of_two {α : Type*} [DecidableEq α] {A B : Finset α}
    {a b : α} (hagree : ∀ x, x ∉ ({a, b} : Finset α) → (x ∈ A ↔ x ∈ B))
    (haA : a ∈ A) (haB : a ∉ B) (hb : b ∈ A → b ∈ B) :
    Int.natAbs ((B.card : ℤ) - A.card) ≤ 1 := by
  let S : Finset α := {a, b}
  have hdiff := finset_card_sub_eq_inter_card_sub (A := A) (B := B) (S := S) hagree
  have hA_lo : 1 ≤ (A ∩ S).card :=
    Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨haA, by simp [S]⟩⟩
  have hA_hi : (A ∩ S).card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
  have hB_sub : B ∩ S ⊆ {b} := by
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hxB, hxS⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hxS ⊢
    rcases hxS with rfl | rfl
    · exact absurd hxB haB
    · rfl
  have hB_hi : (B ∩ S).card ≤ 1 := (Finset.card_le_card hB_sub).trans (by simp)
  by_cases hbA : b ∈ A
  · have hB_lo : 1 ≤ (B ∩ S).card :=
      Finset.card_pos.mpr ⟨b, Finset.mem_inter.mpr ⟨hb hbA, by simp [S]⟩⟩
    omega
  · have hA_sub : A ∩ S ⊆ {a} := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxA, hxS⟩
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hxS ⊢
      rcases hxS with rfl | rfl
      · rfl
      · exact absurd hxA hbA
    have hA_hi' : (A ∩ S).card ≤ 1 := (Finset.card_le_card hA_sub).trans (by simp)
    omega

private lemma conj_card_one_pab_setup (π : Perm (Fin n)) (i : Fin (n - 1))
    (hD : (conjSwapOverlap π i).card = 1)
    (hcon : AreConsecutiveFin (π⁻¹ (strand i)) (π⁻¹ (strandSucc i)))
    (hmem : π (strand i) = strand i ∨ π (strand i) = strandSucc i) :
    let a := strand i
    let b := strandSucc i
    let π' := (transposition i)⁻¹ * π * transposition i
    ∃ p : Fin n, (p : ℕ) + 1 = (a : ℕ) ∧ (π b ≠ a ∧ π b ≠ b) ∧ π' a = π b ∧
      (∀ x : Fin n, x ∉ ({p, a, b} : Finset (Fin n)) → π' x = π x) ∧
      ((π a = a ∧ π p = b ∧ π' p = a ∧ π' b = b) ∨
        (π a = b ∧ π p = a ∧ π' p = b ∧ π' b = a)) := by
  intro a b π'
  have hval_b : (b : ℕ) = (a : ℕ) + 1 := by simp [a, b]
  have hinv_b_ne : π b ≠ a ∧ π b ≠ b := by
    have hnot : π b ∉ conjSwapOverlap π i := by
      intro hmem'
      have ha_mem : π a ∈ conjSwapOverlap π i :=
        (mem_conjSwapOverlap_iff π i _).mpr ⟨hmem, Or.inl rfl⟩
      have hcard := Finset.one_lt_card.mpr
        ⟨π a, ha_mem, π b, hmem', π.injective.ne (strand_ne_strandSucc i)⟩
      omega
    rw [mem_conjSwapOverlap_iff] at hnot
    push Not at hnot
    exact ⟨fun h1 ↦ (hnot (Or.inl h1)).2 rfl, fun h2 ↦ (hnot (Or.inr h2)).2 rfl⟩
  have hπ'_a : π' a = π b := by
    change ((transposition i)⁻¹ * π * transposition i) a = π b
    rw [transposition_inv, Perm.mul_apply, Perm.mul_apply, transposition_apply_strand,
      transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hinv_b_ne.1 hinv_b_ne.2]
  have hp_ex : ∃ p : Fin n, (p : ℕ) + 1 = (a : ℕ) ∧
      ((π a = a ∧ π p = b ∧ π' p = a ∧ π' b = b) ∨
        (π a = b ∧ π p = a ∧ π' p = b ∧ π' b = a)) := by
    rcases hmem with haa | hab'
    · have hinv_a : π⁻¹ a = a := π.symm_apply_eq.mpr haa.symm
      have hinv_b_ne_b : π⁻¹ b ≠ b := fun h ↦ hinv_b_ne.2 (π.symm_apply_eq.mp h).symm
      have hp_val : (π⁻¹ b : ℕ) + 1 = (a : ℕ) := by
        rcases (areConsecutiveFin_iff (π⁻¹ a) (π⁻¹ b)).mp hcon with h1 | h2
        · exfalso; rw [hinv_a] at h1; exact hinv_b_ne_b (Fin.ext (by omega))
        · rwa [hinv_a] at h2
      refine ⟨π⁻¹ b, hp_val, Or.inl ⟨haa, by simp, ?_, ?_⟩⟩
      · have hp_ne_a : π⁻¹ b ≠ a := fun h ↦ by have := congrArg Fin.val h; omega
        change ((transposition i)⁻¹ * π * transposition i) (π⁻¹ b) = a
        rw [transposition_inv, Perm.mul_apply, Perm.mul_apply, transposition_eq_swap,
          Equiv.swap_apply_of_ne_of_ne hp_ne_a hinv_b_ne_b]
        simp [← transposition_eq_swap, a, b]
      · change ((transposition i)⁻¹ * π * transposition i) b = b
        rw [transposition_inv, Perm.mul_apply, Perm.mul_apply, transposition_apply_strandSucc,
          haa, transposition_apply_strand]
    · have hinv_b : π⁻¹ b = a := π.symm_apply_eq.mpr hab'.symm
      have hinv_a_ne_b : π⁻¹ a ≠ b := fun h ↦ hinv_b_ne.1 (π.symm_apply_eq.mp h).symm
      have hp_val : (π⁻¹ a : ℕ) + 1 = (a : ℕ) := by
        rcases (areConsecutiveFin_iff (π⁻¹ a) (π⁻¹ b)).mp hcon with h1 | h2
        · rwa [hinv_b] at h1
        · exfalso; rw [hinv_b] at h2; exact hinv_a_ne_b (Fin.ext (by omega))
      refine ⟨π⁻¹ a, hp_val, Or.inr ⟨hab', by simp, ?_, ?_⟩⟩
      · have hp_ne_a : π⁻¹ a ≠ a := fun h ↦ by have := congrArg Fin.val h; omega
        change ((transposition i)⁻¹ * π * transposition i) (π⁻¹ a) = b
        rw [transposition_inv, Perm.mul_apply, Perm.mul_apply, transposition_eq_swap,
          Equiv.swap_apply_of_ne_of_ne hp_ne_a hinv_a_ne_b]
        simp [← transposition_eq_swap, a, b]
      · change ((transposition i)⁻¹ * π * transposition i) b = a
        rw [transposition_inv, Perm.mul_apply, Perm.mul_apply, transposition_apply_strandSucc,
          hab', transposition_apply_strandSucc]
  obtain ⟨p, hp_val, hp_cases⟩ := hp_ex
  refine ⟨p, hp_val, hinv_b_ne, hπ'_a, fun x hx ↦ ?_, hp_cases⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  rcases hx with ⟨hxp, hxa, hxb⟩
  have h1 : x ≠ π⁻¹ a := by
    rcases hp_cases with h | h
    · exact fun heq ↦ hxa (heq.trans (π.symm_apply_eq.mpr h.1.symm))
    · exact fun heq ↦ hxp (heq.trans (π.symm_apply_eq.mpr h.2.1.symm))
  have h2 : x ≠ π⁻¹ b := by
    rcases hp_cases with h | h
    · exact fun heq ↦ hxp (heq.trans (π.symm_apply_eq.mpr h.2.1.symm))
    · exact fun heq ↦ hxa (heq.trans (π.symm_apply_eq.mpr h.1.symm))
  dsimp [π']
  rw [← transposition_inv i]
  exact conj_transposition_eq_of_notMem π i (by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hxa, hxb, h1, h2⟩)

private lemma descentSet_agree_of_pab {π π' : Perm (Fin n)} {a b p : Fin n}
    (hval_b : (b : ℕ) = (a : ℕ) + 1) (hp_val : (p : ℕ) + 1 = (a : ℕ))
    (hπ'_pab : ∀ x : Fin n, x ∉ ({p, a, b} : Finset (Fin n)) → π' x = π x)
    (hp_cases : (π a = a ∧ π p = b ∧ π' p = a ∧ π' b = b) ∨
      (π a = b ∧ π p = a ∧ π' p = b ∧ π' b = a))
    (j : Fin n) (hj : j ∉ ({p, a, b} : Finset (Fin n))) :
    j ∈ π.descentSet ↔ j ∈ π'.descentSet := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  rcases hj with ⟨hjp, hja, hjb⟩
  simp only [mem_descentSet_iff, isDescentAt_iff]
  refine exists_congr fun hj_lt ↦ ?_
  let j' : Fin n := ⟨(j : ℕ) + 1, hj_lt⟩
  have hj'_ne_a : j' ≠ a := fun h ↦ hjp (Fin.ext (by
    have hval := congrArg Fin.val h; simp [j'] at hval; omega))
  have hj'_ne_b : j' ≠ b := fun h ↦ hja (Fin.ext (by
    have hval := congrArg Fin.val h; simp [j', hval_b] at hval; omega))
  have hπ_j : π' j = π j := hπ'_pab j (by simp [hjp, hja, hjb])
  by_cases hj'_p : j' = p
  · have hπj_ne : π j ≠ a ∧ π j ≠ b := by
      rcases hp_cases with ⟨h1a, h1p, _, _⟩ | ⟨h2a, h2p, _, _⟩
      · exact ⟨fun h ↦ hja (π.injective (h.trans h1a.symm)),
          fun h ↦ hjp (π.injective (h.trans h1p.symm))⟩
      · exact ⟨fun h ↦ hjp (π.injective (h.trans h2p.symm)),
          fun h ↦ hja (π.injective (h.trans h2a.symm))⟩
    have hlt_ab : a < π j ↔ b < π j := by
      have hne1 : (a : ℕ) ≠ (π j : ℕ) := fun h ↦ hπj_ne.1 (Fin.ext h.symm)
      have hne2 : (b : ℕ) ≠ (π j : ℕ) := fun h ↦ hπj_ne.2 (Fin.ext h.symm)
      rw [Fin.lt_def, Fin.lt_def]
      omega
    change π j' < π j ↔ π' j' < π' j
    rw [hj'_p, hπ_j]
    rcases hp_cases with ⟨_, hπp, hπ'p, _⟩ | ⟨_, hπp, hπ'p, _⟩
    · rw [hπp, hπ'p]; exact hlt_ab.symm
    · rw [hπp, hπ'p]; exact hlt_ab
  · rw [hπ_j, hπ'_pab j' (by simp [hj'_p, hj'_ne_a, hj'_ne_b])]

private lemma natAbs_card_sub_le_one_of_pab_cases {π π' : Perm (Fin n)} {a b p : Fin n}
    (hval_b : (b : ℕ) = (a : ℕ) + 1) (hp_val : (p : ℕ) + 1 = (a : ℕ))
    (hinv_b_ne : π b ≠ a ∧ π b ≠ b) (hπ'_a : π' a = π b)
    (hπ'_pab : ∀ x : Fin n, x ∉ ({p, a, b} : Finset (Fin n)) → π' x = π x)
    (hp_cases : (π a = a ∧ π p = b ∧ π' p = a ∧ π' b = b) ∨
      (π a = b ∧ π p = a ∧ π' p = b ∧ π' b = a)) :
    Int.natAbs ((π'.descentCount : ℤ) - π.descentCount) ≤ 1 := by
  have ha_lt_n : (a : ℕ) + 1 < n := by rw [← hval_b]; exact b.isLt
  have hp_lt_n : (p : ℕ) + 1 < n := by omega
  have hp_succ : (⟨(p : ℕ) + 1, hp_lt_n⟩ : Fin n) = a := Fin.ext hp_val
  have ha_succ : (⟨(a : ℕ) + 1, ha_lt_n⟩ : Fin n) = b := Fin.ext hval_b.symm
  have hab_lt : a < b := Fin.lt_def.mpr (by omega)
  have hagree_pab : ∀ j : Fin n, j ∉ ({p, a, b} : Finset (Fin n)) →
      (j ∈ π.descentSet ↔ j ∈ π'.descentSet) :=
    descentSet_agree_of_pab hval_b hp_val hπ'_pab hp_cases
  have hvb_trich : π b < a ∨ b < π b := by
    rcases lt_trichotomy (π b) a with hlt | heq | hgt
    · exact Or.inl hlt
    · exact absurd heq hinv_b_ne.1
    · rcases lt_trichotomy (π b) b with hlt' | heq' | hgt'
      · exfalso
        have hlt1 : (a : ℕ) < (π b : ℕ) := Fin.lt_def.mp hgt
        have hlt2 : (π b : ℕ) < (b : ℕ) := Fin.lt_def.mp hlt'
        omega
      · exact absurd heq' hinv_b_ne.2
      · exact Or.inr hgt'
  rw [descentCount_def, descentCount_def]
  change Int.natAbs ((π'.descentSet.card : ℤ) - π.descentSet.card) ≤ 1
  rcases hp_cases with ⟨hπa, hπp, hπ'p, hπ'b⟩ | ⟨hπa, hπp, hπ'p, hπ'b⟩
  · rcases hvb_trich with hvb | hbv
    · have hagree_ab : ∀ j : Fin n, j ∉ ({a, b} : Finset (Fin n)) →
          (j ∈ π.descentSet ↔ j ∈ π'.descentSet) := by
        intro j hj
        by_cases hjp : j = p
        · subst hjp
          simp only [mem_descentSet_iff, isDescentAt_iff]
          exact ⟨fun _ ↦ ⟨hp_lt_n, by rw [hp_succ, hπ'_a, hπ'p]; exact hvb⟩,
            fun _ ↦ ⟨hp_lt_n, by rw [hp_succ, hπa, hπp]; exact hab_lt⟩⟩
        · exact hagree_pab j (by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj ⊢
            exact ⟨hjp, hj.1, hj.2⟩)
      have ha_π : a ∈ π.descentSet := by
        rw [mem_descentSet_iff, isDescentAt_iff]; exact ⟨ha_lt_n, by rw [ha_succ, hπa]; exact hvb⟩
      have ha_π' : a ∉ π'.descentSet := by
        rw [mem_descentSet_iff, isDescentAt_iff]; rintro ⟨_, hdesc⟩
        rw [ha_succ, hπ'b, hπ'_a] at hdesc; exact lt_asymm hdesc (hvb.trans hab_lt)
      have hb_imp : b ∈ π.descentSet → b ∈ π'.descentSet := by
        rw [mem_descentSet_iff, isDescentAt_iff, mem_descentSet_iff, isDescentAt_iff]
        rintro ⟨hb_lt, hdesc⟩; refine ⟨hb_lt, ?_⟩
        let b' : Fin n := ⟨(b : ℕ) + 1, hb_lt⟩
        have hb'_val : (b' : ℕ) = (b : ℕ) + 1 := rfl
        have hb'_ne : b' ∉ ({p, a, b} : Finset (Fin n)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff]
          exact ⟨by omega, by omega, by omega⟩
        rw [hπ'_pab b' hb'_ne, hπ'b]; exact hdesc.trans (hvb.trans hab_lt)
      exact natAbs_card_sub_le_one_of_two hagree_ab ha_π ha_π' hb_imp
    · have hp_π : p ∈ π.descentSet := by
        rw [mem_descentSet_iff, isDescentAt_iff]
        exact ⟨hp_lt_n, by rw [hp_succ, hπa, hπp]; exact hab_lt⟩
      have hp_π' : p ∉ π'.descentSet := by
        rw [mem_descentSet_iff, isDescentAt_iff]; rintro ⟨_, hdesc⟩
        rw [hp_succ, hπ'_a, hπ'p] at hdesc; exact lt_asymm hdesc (hab_lt.trans hbv)
      have ha_π : a ∉ π.descentSet := by
        rw [mem_descentSet_iff, isDescentAt_iff]; rintro ⟨_, hdesc⟩
        rw [ha_succ, hπa] at hdesc; exact lt_asymm hdesc (hab_lt.trans hbv)
      have ha_π' : a ∈ π'.descentSet := by
        rw [mem_descentSet_iff, isDescentAt_iff]
        exact ⟨ha_lt_n, by rw [ha_succ, hπ'b, hπ'_a]; exact hbv⟩
      exact natAbs_card_sub_le_one_of_swap_two hagree_pab hp_π hp_π' ha_π ha_π'
  · rcases hvb_trich with hvb | hbv
    · have hp_π : p ∉ π.descentSet := by
        rw [mem_descentSet_iff, isDescentAt_iff]; rintro ⟨_, hdesc⟩
        rw [hp_succ, hπa, hπp] at hdesc; exact lt_asymm hdesc hab_lt
      have hp_π' : p ∈ π'.descentSet := by
        rw [mem_descentSet_iff, isDescentAt_iff]
        exact ⟨hp_lt_n, by rw [hp_succ, hπ'_a, hπ'p]; exact hvb.trans hab_lt⟩
      have ha_π : a ∈ π.descentSet := by
        rw [mem_descentSet_iff, isDescentAt_iff]
        exact ⟨ha_lt_n, by rw [ha_succ, hπa]; exact hvb.trans hab_lt⟩
      have ha_π' : a ∉ π'.descentSet := by
        rw [mem_descentSet_iff, isDescentAt_iff]; rintro ⟨_, hdesc⟩
        rw [ha_succ, hπ'b, hπ'_a] at hdesc; exact lt_asymm hdesc hvb
      have hres := natAbs_card_sub_le_one_of_swap_two
        (fun x hx ↦ (hagree_pab x hx).symm) hp_π' hp_π ha_π' ha_π
      omega
    · have hagree_ab : ∀ j : Fin n, j ∉ ({a, b} : Finset (Fin n)) →
          (j ∈ π'.descentSet ↔ j ∈ π.descentSet) := by
        intro j hj
        by_cases hjp : j = p
        · subst hjp
          simp only [mem_descentSet_iff, isDescentAt_iff]
          exact ⟨fun ⟨_, hdesc⟩ ↦ by
              rw [hp_succ, hπ'_a, hπ'p] at hdesc; exact absurd hdesc (not_lt_of_gt hbv),
            fun ⟨_, hdesc⟩ ↦ by
              rw [hp_succ, hπa, hπp] at hdesc; exact absurd hdesc (not_lt_of_gt hab_lt)⟩
        · exact (hagree_pab j (by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj ⊢
            exact ⟨hjp, hj.1, hj.2⟩)).symm
      have ha_π' : a ∈ π'.descentSet := by
        rw [mem_descentSet_iff, isDescentAt_iff]
        exact ⟨ha_lt_n, by rw [ha_succ, hπ'b, hπ'_a]; exact hab_lt.trans hbv⟩
      have ha_π : a ∉ π.descentSet := by
        rw [mem_descentSet_iff, isDescentAt_iff]; rintro ⟨_, hdesc⟩
        rw [ha_succ, hπa] at hdesc; exact lt_asymm hdesc hbv
      have hb_imp : b ∈ π'.descentSet → b ∈ π.descentSet := by
        rw [mem_descentSet_iff, isDescentAt_iff, mem_descentSet_iff, isDescentAt_iff]
        rintro ⟨hb_lt, hdesc⟩; refine ⟨hb_lt, ?_⟩
        let b' : Fin n := ⟨(b : ℕ) + 1, hb_lt⟩
        have hb'_val : (b' : ℕ) = (b : ℕ) + 1 := rfl
        have hb'_ne : b' ∉ ({p, a, b} : Finset (Fin n)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff]
          exact ⟨by omega, by omega, by omega⟩
        rw [hπ'_pab b' hb'_ne, hπ'b] at hdesc; exact hdesc.trans (hab_lt.trans hbv)
      have hres := natAbs_card_sub_le_one_of_two hagree_ab ha_π' ha_π hb_imp
      omega

private lemma natAbs_sub_descentCount_conj_card_one_of_apply_strand_mem (π : Perm (Fin n))
    (i : Fin (n - 1)) (hD : (conjSwapOverlap π i).card = 1)
    (hcon : AreConsecutiveFin (π⁻¹ (strand i)) (π⁻¹ (strandSucc i)))
    (hmem : π (strand i) = strand i ∨ π (strand i) = strandSucc i) :
    Int.natAbs ((((transposition i)⁻¹ * π * transposition i).descentCount : ℤ) -
      π.descentCount) ≤ 1 := by
  obtain ⟨p, hp_val, hinv_b_ne, hπ'_a, hπ'_pab, hp_cases⟩ :=
    conj_card_one_pab_setup π i hD hcon hmem
  exact natAbs_card_sub_le_one_of_pab_cases (by simp) hp_val hinv_b_ne hπ'_a hπ'_pab hp_cases

/-- If `(conjSwapOverlap π i).card ∈ {1, 2}`, or if `(conjSwapOverlap π i).card = 0` and
`π⁻¹ (strand i), π⁻¹ (strandSucc i)` are not consecutive, then conjugating `π` by
`transposition i` changes the descent count by at most `1`. -/
theorem natAbs_sub_descentCount_conj_transposition_le_one (π : Perm (Fin n)) (i : Fin (n - 1))
    (h : (conjSwapOverlap π i).card = 1 ∨ (conjSwapOverlap π i).card = 2 ∨
      ((conjSwapOverlap π i).card = 0 ∧
        ¬ AreConsecutiveFin (π⁻¹ (strand i)) (π⁻¹ (strandSucc i)))) :
    Int.natAbs ((((transposition i)⁻¹ * π * transposition i).descentCount : ℤ) -
      π.descentCount) ≤ 1 := by
  by_cases hcon : AreConsecutiveFin (π⁻¹ (strand i)) (π⁻¹ (strandSucc i))
  · rcases h with hD1 | hD2 | ⟨_, hnot⟩
    · have hmem : (π (strand i) = strand i ∨ π (strand i) = strandSucc i) ∨
          (π (strandSucc i) = strand i ∨ π (strandSucc i) = strandSucc i) := by
        obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hD1
        have hd_mem : d ∈ conjSwapOverlap π i := by rw [hd]; exact Finset.mem_singleton_self d
        rcases (mem_conjSwapOverlap_iff π i d).mp hd_mem with ⟨hd_s, hd_img⟩
        rcases hd_img with rfl | rfl
        · exact Or.inl hd_s
        · exact Or.inr hd_s
      rcases hmem with hmem1 | hmem2
      · exact natAbs_sub_descentCount_conj_card_one_of_apply_strand_mem π i hD1 hcon hmem1
      · obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
        subst hm
        let i' : Fin (m + 1 - 1) := Fin.revPerm i
        let ρ : Perm (Fin (m + 1)) := Fin.revPerm * π * Fin.revPerm
        have hrev_inv : (Fin.revPerm : Perm (Fin (m + 1)))⁻¹ = Fin.revPerm := by
          ext x
          simp [Fin.revPerm_apply]
        have hdes_ρ : ρ.descentCount = π.descentCount := descentCount_revPerm_mul_revPerm π
        have hdes_conj :
            (((transposition i')⁻¹ * ρ * transposition i').descentCount) =
              (((transposition i)⁻¹ * π * transposition i).descentCount) := by
          have hconj_s : transposition i' = Fin.revPerm * transposition i * Fin.revPerm :=
            (revPerm_conj_transposition i).symm
          have hgoal : (transposition i')⁻¹ * ρ * transposition i' =
              Fin.revPerm * ((transposition i)⁻¹ * π * transposition i) * Fin.revPerm := by
            rw [transposition_inv, transposition_inv, hconj_s]
            ext x
            simp [ρ, Perm.mul_apply, Fin.revPerm_apply]
          rw [hgoal, descentCount_revPerm_mul_revPerm]
        have hi_lt : (i : ℕ) < m := by have := i.isLt; omega
        have hrev_strand : Fin.revPerm (strand i) = strandSucc i' := by
          ext
          simp only [i', Fin.revPerm_apply, val_strand, val_strandSucc, Fin.val_rev]
          omega
        have hrev_strandSucc : Fin.revPerm (strandSucc i) = strand i' := by
          ext
          simp only [i', Fin.revPerm_apply, val_strand, val_strandSucc, Fin.val_rev]
          omega
        have hD_ρ : (conjSwapOverlap ρ i').card = 1 := by
          have himg : conjSwapOverlap ρ i' = (conjSwapOverlap π i).map Fin.revPerm.toEmbedding := by
            have hρ1 : ρ (Fin.revPerm (strandSucc i)) = Fin.revPerm (π (strandSucc i)) := by
              simp [ρ, Perm.mul_apply]
            have hρ2 : ρ (Fin.revPerm (strand i)) = Fin.revPerm (π (strand i)) := by
              simp [ρ, Perm.mul_apply]
            ext x
            rw [Finset.mem_map]
            simp only [Equiv.toEmbedding_apply, mem_conjSwapOverlap_iff]
            rw [← hrev_strandSucc, ← hrev_strand, hρ1, hρ2]
            constructor
            · intro hx
              obtain ⟨y, rfl⟩ := (Fin.revPerm : Perm (Fin (m + 1))).surjective x
              refine ⟨y, ?_, rfl⟩
              rcases hx with ⟨h1 | h1, h2 | h2⟩
              · exact ⟨Or.inr (Fin.revPerm.injective h1), Or.inr (Fin.revPerm.injective h2)⟩
              · exact ⟨Or.inr (Fin.revPerm.injective h1), Or.inl (Fin.revPerm.injective h2)⟩
              · exact ⟨Or.inl (Fin.revPerm.injective h1), Or.inr (Fin.revPerm.injective h2)⟩
              · exact ⟨Or.inl (Fin.revPerm.injective h1), Or.inl (Fin.revPerm.injective h2)⟩
            · rintro ⟨y, ⟨h1 | h1, h2 | h2⟩, rfl⟩
              · exact ⟨Or.inr (congrArg Fin.revPerm h1), Or.inr (congrArg Fin.revPerm h2)⟩
              · exact ⟨Or.inr (congrArg Fin.revPerm h1), Or.inl (congrArg Fin.revPerm h2)⟩
              · exact ⟨Or.inl (congrArg Fin.revPerm h1), Or.inr (congrArg Fin.revPerm h2)⟩
              · exact ⟨Or.inl (congrArg Fin.revPerm h1), Or.inl (congrArg Fin.revPerm h2)⟩
          rw [himg, Finset.card_map, hD1]
        have hcon_ρ : AreConsecutiveFin (ρ⁻¹ (strand i')) (ρ⁻¹ (strandSucc i')) := by
          have hρinv1 : ρ⁻¹ (strand i') = Fin.revPerm (π⁻¹ (strandSucc i)) := by
            simp [ρ, mul_inv_rev, hrev_inv, Perm.mul_apply, ← hrev_strandSucc]
          have hρinv2 : ρ⁻¹ (strandSucc i') = Fin.revPerm (π⁻¹ (strand i)) := by
            simp [ρ, mul_inv_rev, hrev_inv, Perm.mul_apply, ← hrev_strand]
          have hlt1 := (π⁻¹ (strand i)).isLt
          have hlt2 := (π⁻¹ (strandSucc i)).isLt
          rw [hρinv1, hρinv2, areConsecutiveFin_iff]
          rcases (areConsecutiveFin_iff _ _).mp hcon with h1 | h2
          · refine Or.inl ?_
            simp only [Fin.revPerm_apply, Fin.val_rev]
            omega
          · refine Or.inr ?_
            simp only [Fin.revPerm_apply, Fin.val_rev]
            omega
        have hmem_ρ : ρ (strand i') = strand i' ∨ ρ (strand i') = strandSucc i' := by
          have hρ1 : ρ (strand i') = Fin.revPerm (π (strandSucc i)) := by
            simp [ρ, Perm.mul_apply, ← hrev_strandSucc]
          rw [hρ1, ← hrev_strand, ← hrev_strandSucc]
          rcases hmem2 with h1 | h2
          · exact Or.inr (congrArg Fin.revPerm h1)
          · exact Or.inl (congrArg Fin.revPerm h2)
        rw [← hdes_conj, ← hdes_ρ]
        exact natAbs_sub_descentCount_conj_card_one_of_apply_strand_mem ρ i' hD_ρ hcon_ρ hmem_ρ
    · rw [transposition_inv]
      conv_lhs =>
        arg 1; arg 1; arg 1; arg 1
        rhs; rw [← transposition_inv i]
      rw [conj_transposition_card_two π i hD2]
      simp
    · exact absurd hcon hnot
  · rw [transposition_inv, mul_assoc]
    have h1 := descentCount_transposition_mul_of_not_areConsecutiveFin π i hcon
    have h2 := natAbs_sub_descentCount_mul_transposition_le_one (transposition i * π) i
    simpa [mul_assoc, h1] using h2

/-- Unconditionally for every `π : Perm (Fin n)` and `i : Fin (n - 1)`, conjugating `π` by
`transposition i` changes the descent count by at most `2`. -/
theorem natAbs_sub_descentCount_conj_transposition_le_two (π : Perm (Fin n)) (i : Fin (n - 1)) :
    Int.natAbs ((((transposition i)⁻¹ * π * transposition i).descentCount : ℤ) -
      π.descentCount) ≤ 2 := by
  have h1 := natAbs_sub_descentCount_transposition_mul_le_one π i
  have h2 := natAbs_sub_descentCount_mul_transposition_le_one (transposition i * π) i
  rw [transposition_inv]
  omega

/-- Counterexample showing that `π (strand i) < π (strandSucc i)` can fail when conjugating `π`
by `transposition i` increases `descentCount` by `2`: on `Fin 5`, for `π = ![2, 3, 4, 0, 1]`
(one-based `[3, 4, 5, 1, 2]`) and `i = 2`, conjugating by `transposition 2` increases
`descentCount` by `2` (`3 = 1 + 2`) and gives `π⁻¹ (strand 2) < π⁻¹ (strandSucc 2)`, yet
`¬ π (strand 2) < π (strandSucc 2)` (`4 > 0`). -/
theorem exists_conj_descentCount_add_two_not_apply_lt :
    ∃ (π : Perm (Fin 5)) (i : Fin 4),
      ((transposition i)⁻¹ * π * transposition i).descentCount = π.descentCount + 2 ∧
        π⁻¹ (strand i) < π⁻¹ (strandSucc i) ∧
        ¬ π (strand i) < π (strandSucc i) := by
  let π : Perm (Fin 5) := ([0, 2, 4, 1, 3] : List (Fin 5)).formPerm
  have hπ : ∀ x : Fin 5, π x = ![2, 3, 4, 0, 1] x := by decide
  refine ⟨π, 2, ?_, ?_, ?_⟩
  · simp only [transposition_eq_swap_castSucc_succ]
    decide
  · simp only [strand_eq_castSucc, strandSucc_eq_succ]
    decide
  · simp only [strand_eq_castSucc, strandSucc_eq_succ]
    decide

/-- If conjugating `π` by `transposition i` increases `descentCount` by `2`, then
`(conjSwapOverlap π i).card = 0`, `(π⁻¹ (strandSucc i) : ℕ) = (π⁻¹ (strand i) : ℕ) + 1`, and in
particular `π⁻¹ (strand i) < π⁻¹ (strandSucc i)`. -/
theorem conjSwapOverlap_eq_zero_and_inv_succ_of_descentCount_add_two
    (π : Perm (Fin n)) (i : Fin (n - 1))
    (h : ((transposition i)⁻¹ * π * transposition i).descentCount = π.descentCount + 2) :
    (conjSwapOverlap π i).card = 0 ∧
      (π⁻¹ (strandSucc i) : ℕ) = (π⁻¹ (strand i) : ℕ) + 1 ∧
      π⁻¹ (strand i) < π⁻¹ (strandSucc i) := by
  have hle2 : (conjSwapOverlap π i).card ≤ 2 := conjSwapOverlap_card_le_two π i
  have hD0 : (conjSwapOverlap π i).card = 0 := by
    by_contra hne
    have h12 : (conjSwapOverlap π i).card = 1 ∨ (conjSwapOverlap π i).card = 2 := by omega
    have hle1 := natAbs_sub_descentCount_conj_transposition_le_one π i
      (h12.elim Or.inl (fun h2 ↦ Or.inr (Or.inl h2)))
    omega
  have hstep2 := natAbs_sub_descentCount_mul_transposition_le_one (transposition i * π) i
  rw [transposition_inv] at h
  have hge1 : π.descentCount + 1 ≤ (transposition i * π).descentCount := by omega
  have hcon : AreConsecutiveFin (π⁻¹ (strand i)) (π⁻¹ (strandSucc i)) := by
    by_contra hnot
    have heq := descentCount_transposition_mul_of_not_areConsecutiveFin π i hnot
    omega
  have hsucc : (π⁻¹ (strandSucc i) : ℕ) = (π⁻¹ (strand i) : ℕ) + 1 := by
    rcases (areConsecutiveFin_iff _ _).mp hcon with h1 | h2
    · exact h1.symm
    · have hpred := descentCount_transposition_mul_of_inv_pred π i h2.symm
      omega
  exact ⟨hD0, hsucc, Fin.lt_def.mpr (by omega)⟩

private lemma card_filter_succ_eq_le_one (n i : ℕ) :
    (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) + 1 = i).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb ↦ Fin.ext ?_
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  omega

private lemma card_filter_eq_and_lt_le_one {n : ℕ} (b : Fin n) :
    (Finset.univ.filter fun j : Fin n ↦ j = b ∧ (j : ℕ) + 1 < n).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b' hb' ↦ ?_
  exact (Finset.mem_filter.mp ha).2.1.trans (Finset.mem_filter.mp hb').2.1.symm

/-- If conjugating `π` by `transposition i` increases `descentCount` by `2` and `(i : ℕ) = 0` or
`(i : ℕ) + 2 = n`, then `π (strand i) < π (strandSucc i)`. -/
theorem apply_strand_lt_apply_strandSucc_of_descentCount_add_two_of_endpoint
    (π : Perm (Fin n)) (i : Fin (n - 1))
    (h : ((transposition i)⁻¹ * π * transposition i).descentCount = π.descentCount + 2)
    (hend : (i : ℕ) = 0 ∨ (i : ℕ) + 2 = n) :
    π (strand i) < π (strandSucc i) := by
  obtain ⟨hD0, hsucc, _⟩ := conjSwapOverlap_eq_zero_and_inv_succ_of_descentCount_add_two π i h
  have hnot_a : π (strand i) ≠ strand i ∧ π (strand i) ≠ strandSucc i :=
    ⟨conjSwapOverlap_card_zero_notMem π i hD0 (Or.inl rfl) (Or.inl rfl),
      conjSwapOverlap_card_zero_notMem π i hD0 (Or.inl rfl) (Or.inr rfl)⟩
  have hnot_b : π (strandSucc i) ≠ strand i ∧ π (strandSucc i) ≠ strandSucc i :=
    ⟨conjSwapOverlap_card_zero_notMem π i hD0 (Or.inr rfl) (Or.inl rfl),
      conjSwapOverlap_card_zero_notMem π i hD0 (Or.inr rfl) (Or.inr rfl)⟩
  let τ : Perm (Fin n) := transposition i * π
  have hτ_a : τ (strand i) = π (strand i) := by
    change (transposition i) (π (strand i)) = π (strand i)
    rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hnot_a.1 hnot_a.2]
  have hτ_b : τ (strandSucc i) = π (strandSucc i) := by
    change (transposition i) (π (strandSucc i)) = π (strandSucc i)
    rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hnot_b.1 hnot_b.2]
  have hτ_des : τ.descentCount = π.descentCount + 1 :=
    descentCount_transposition_mul_of_inv_succ π i hsucc
  have hτ_step : (τ * transposition i).descentCount = τ.descentCount + 1 := by
    rw [transposition_inv] at h
    change (transposition i * π * transposition i).descentCount = τ.descentCount + 1
    rw [h, hτ_des]
  by_contra hnotlt
  have hgt : π (strandSucc i) < π (strand i) :=
    lt_of_le_of_ne (not_lt.mp hnotlt) (π.injective.ne (strand_ne_strandSucc i)).symm
  let σ : Perm (Fin n) := τ * transposition i
  have hσ_lt : σ (strand i) < σ (strandSucc i) := by
    change τ ((transposition i) (strand i)) < τ ((transposition i) (strandSucc i))
    rw [transposition_apply_strand, transposition_apply_strandSucc, hτ_a, hτ_b]
    exact hgt
  obtain ⟨_, ha_mem, _, hsub2⟩ := mul_transposition_descentSet_bounds hσ_lt
  rw [show σ * transposition i = τ by simp [σ]] at ha_mem hsub2
  have hcard_er : (τ.descentSet.erase (strand i)).card = τ.descentCount - 1 := by
    rw [Finset.card_erase_of_mem ha_mem, descentCount_def]
  have hpos : 1 ≤ τ.descentCount := by
    rw [descentCount_def]
    exact Finset.card_pos.mpr ⟨strand i, ha_mem⟩
  have hcardT :
      ((Finset.univ.filter fun j : Fin n ↦ (j : ℕ) + 1 = (i : ℕ)) ∪
        (Finset.univ.filter fun j : Fin n ↦ j = strandSucc i ∧ (j : ℕ) + 1 < n)).card ≤ 1 := by
    rcases hend with hi0 | hin
    · have hempty1 : (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) + 1 = (i : ℕ)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j _
        omega
      rw [hempty1, Finset.empty_union]
      exact card_filter_eq_and_lt_le_one (strandSucc i)
    · have hempty2 :
          (Finset.univ.filter fun j : Fin n ↦ j = strandSucc i ∧ (j : ℕ) + 1 < n) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro j - ⟨rfl, hlt⟩
        simp only [val_strandSucc] at hlt
        omega
      rw [hempty2, Finset.union_empty]
      exact card_filter_succ_eq_le_one n i
  have hσ_le : σ.descentCount ≤ τ.descentCount := by
    calc σ.descentCount
        = σ.descentSet.card := descentCount_def _
      _ ≤ ((τ.descentSet.erase (strand i)) ∪
          ((Finset.univ.filter fun j : Fin n ↦ (j : ℕ) + 1 = (i : ℕ)) ∪
            (Finset.univ.filter fun j : Fin n ↦ j = strandSucc i ∧ (j : ℕ) + 1 < n))).card :=
          Finset.card_le_card hsub2
      _ ≤ (τ.descentSet.erase (strand i)).card +
          ((Finset.univ.filter fun j : Fin n ↦ (j : ℕ) + 1 = (i : ℕ)) ∪
            (Finset.univ.filter fun j : Fin n ↦ j = strandSucc i ∧ (j : ℕ) + 1 < n)).card :=
          Finset.card_union_le _ _
      _ ≤ (τ.descentCount - 1) + 1 := Nat.add_le_add hcard_er.le hcardT
      _ = τ.descentCount := Nat.sub_add_cancel hpos
  change σ.descentCount = τ.descentCount + 1 at hτ_step
  omega

end ConjSteps

end Papers.arxiv_2505_22828
