module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyao Pan, "Cuntz algebra automorphisms:
   transpositions", arXiv:2507.18358, https://arxiv.org/abs/2507.18358. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Insert
public import Papers.arxiv_2507_18358.Stability

/-!
# Rank-One Stability of Transpositions

This module defines the combinatorial stability condition `IsStableTripleCond` for transpositions
`((a₁, a₂, a₃), (b₁, b₂, b₃))` on words of length `3` and proves that both branches of this
condition yield stable transpositions of rank `1`, formalizing the sufficiency direction `(3) → (2)`
of Theorem 1.1 from Junyao Pan, "Cuntz algebra automorphisms: transpositions"
(`arXiv:2507.18358`), under standard Lean axioms.

## Main declarations

- `IsStableTripleCond`, `isStableTripleCond_def`, `isStableTripleCond_iff`: combinatorial
  characterization of stable transpositions on `Fin 3 → Fin n`.
- `disjoint_pair_iff_ne`, `pair_eq_pair_iff_of_ne`, `pair_eq_pair_of_disjoint`,
  `pair_eq_pair_left_of_disjoint`, `pair_eq_pair_right_of_disjoint`: set-equality and
  disjoint-pair helper lemmas.
- `isStablePermOfRank_one_of_disjoint_ends`: rank-one stability in the disjoint-endpoints regime
  (`{a₁, b₁} ∩ {a₃, b₃} = ∅`, `{a₁, a₂} ≠ {b₂, b₃}`, `{b₁, b₂} ≠ {a₂, a₃}`).
- `isStablePermOfRank_one_of_eq_ends`: rank-one stability in the equal-endpoints regime
  (`a₁ = a₃ = b₁ = b₃` and `a₁ ≠ a₂ ≠ b₂ ≠ b₁`).
- `isStablePermOfRank_one_of_cond`: combined rank-one stability implication `(3) → (2)`.
- `isStablePermOfRank_one_witness_disjoint`, `isStablePermOfRank_one_witness_eq_ends`: concrete
  non-degenerate rank-one witnesses on `Fin 3`.

## Source correspondence

- `Trans6.tex` Section 1, Theorem `pan1-2`, condition `(3)` (lines 166–167):
  `IsStableTripleCond`.
- `Trans6.tex` Section 2, Lemma `pan2-2` (lines 218–239):
  `isStablePermOfRank_one_of_disjoint_ends`.
- `Trans6.tex` Section 2, Lemma `pan2-3` (lines 241–245):
  `isStablePermOfRank_one_of_eq_ends`.
- `Trans6.tex` Section 2, line 250: `isStablePermOfRank_one_of_cond`.
- `Trans6.tex` Section 2, line 321: `pair_eq_pair_of_disjoint`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2507_18358

section ConditionThree

/-- Combinatorial condition characterizing stable transpositions `((a₁, a₂, a₃), (b₁, b₂, b₃))`
on words of length `3`. -/
def IsStableTripleCond {n : ℕ} (a₁ a₂ a₃ b₁ b₂ b₃ : Fin n) : Prop :=
  ((({a₁, b₁} : Set (Fin n)) ∩ {a₃, b₃} = ∅) ∧
      ({a₁, a₂} : Set (Fin n)) ≠ {b₂, b₃} ∧
      ({b₁, b₂} : Set (Fin n)) ≠ {a₂, a₃}) ∨
    (a₁ = a₃ ∧ a₃ = b₁ ∧ b₁ = b₃ ∧ a₁ ≠ a₂ ∧ a₂ ≠ b₂ ∧ b₂ ≠ b₁)

/-- Definitional unfolding equivalence for `IsStableTripleCond`. -/
theorem isStableTripleCond_def {n : ℕ} (a₁ a₂ a₃ b₁ b₂ b₃ : Fin n) :
    IsStableTripleCond a₁ a₂ a₃ b₁ b₂ b₃ ↔
      ((({a₁, b₁} : Set (Fin n)) ∩ {a₃, b₃} = ∅) ∧
          ({a₁, a₂} : Set (Fin n)) ≠ {b₂, b₃} ∧
          ({b₁, b₂} : Set (Fin n)) ≠ {a₂, a₃}) ∨
        (a₁ = a₃ ∧ a₃ = b₁ ∧ b₁ = b₃ ∧ a₁ ≠ a₂ ∧ a₂ ≠ b₂ ∧ b₂ ≠ b₁) :=
  Iff.rfl

/-- Two unordered pairs `{a₁, b₁}` and `{a₃, b₃}` are disjoint if and only if all four
cross-comparisons are distinct. -/
theorem disjoint_pair_iff_ne {α : Type*} (a₁ b₁ a₃ b₃ : α) :
    ({a₁, b₁} : Set α) ∩ {a₃, b₃} = ∅ ↔ a₁ ≠ a₃ ∧ a₁ ≠ b₃ ∧ b₁ ≠ a₃ ∧ b₁ ≠ b₃ := by
  rw [Set.eq_empty_iff_forall_notMem]
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_and]
  constructor
  · intro h
    exact ⟨fun h₁ ↦ h a₁ (Or.inl rfl) (Or.inl h₁),
      fun h₂ ↦ h a₁ (Or.inl rfl) (Or.inr h₂),
      fun h₃ ↦ h b₁ (Or.inr rfl) (Or.inl h₃),
      fun h₄ ↦ h b₁ (Or.inr rfl) (Or.inr h₄)⟩
  · rintro ⟨h₁₃, h₁₄, h₂₃, h₂₄⟩ x (rfl | rfl) (rfl | rfl)
    · exact h₁₃ rfl
    · exact h₁₄ rfl
    · exact h₂₃ rfl
    · exact h₂₄ rfl

/-- When `x ≠ y`, two unordered pairs `{x, u}` and `{v, y}` coincide if and only if
`v = x` and `y = u`. -/
theorem pair_eq_pair_iff_of_ne {α : Type*} {x u v y : α} (hxy : x ≠ y) :
    ({x, u} : Set α) = {v, y} ↔ v = x ∧ y = u := by
  constructor
  · intro h
    have hx : x ∈ ({v, y} : Set α) := by
      rw [← h]
      exact Set.mem_insert x {u}
    have hy : y ∈ ({x, u} : Set α) := by
      rw [h]
      exact Set.mem_insert_of_mem v (Set.mem_singleton y)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    refine ⟨?_, ?_⟩
    · rcases hx with rfl | rfl
      · rfl
      · exact False.elim (hxy rfl)
    · rcases hy with rfl | rfl
      · exact False.elim (hxy rfl)
      · rfl
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Under `{a₁, b₁} ∩ {a₃, b₃} = ∅`, equality of the pairs `{a₁, a₂} = {b₂, b₃}` or
`{b₁, b₂} = {a₂, a₃}` reduces to coordinatewise equality. -/
theorem pair_eq_pair_of_disjoint {α : Type*} {a₁ a₂ a₃ b₁ b₂ b₃ : α}
    (hdisj : ({a₁, b₁} : Set α) ∩ {a₃, b₃} = ∅) :
    (({a₁, a₂} : Set α) = {b₂, b₃} ↔ b₂ = a₁ ∧ b₃ = a₂) ∧
      (({b₁, b₂} : Set α) = {a₂, a₃} ↔ a₂ = b₁ ∧ a₃ = b₂) := by
  have hne := (disjoint_pair_iff_ne a₁ b₁ a₃ b₃).mp hdisj
  exact ⟨pair_eq_pair_iff_of_ne hne.2.1, pair_eq_pair_iff_of_ne hne.2.2.1⟩

/-- Under `{a₁, b₁} ∩ {a₃, b₃} = ∅`, `{a₁, a₂} = {b₂, b₃}` if and only if `b₂ = a₁` and
`b₃ = a₂`. -/
theorem pair_eq_pair_left_of_disjoint {α : Type*} {a₁ a₂ a₃ b₁ b₂ b₃ : α}
    (hdisj : ({a₁, b₁} : Set α) ∩ {a₃, b₃} = ∅) :
    ({a₁, a₂} : Set α) = {b₂, b₃} ↔ b₂ = a₁ ∧ b₃ = a₂ :=
  (pair_eq_pair_of_disjoint hdisj).1

/-- Under `{a₁, b₁} ∩ {a₃, b₃} = ∅`, `{b₁, b₂} = {a₂, a₃}` if and only if `a₂ = b₁` and
`a₃ = b₂`. -/
theorem pair_eq_pair_right_of_disjoint {α : Type*} {a₁ a₂ a₃ b₁ b₂ b₃ : α}
    (hdisj : ({a₁, b₁} : Set α) ∩ {a₃, b₃} = ∅) :
    ({b₁, b₂} : Set α) = {a₂, a₃} ↔ a₂ = b₁ ∧ a₃ = b₂ :=
  (pair_eq_pair_of_disjoint hdisj).2

/-- Characterization of `IsStableTripleCond` in terms of coordinate inequalities. -/
theorem isStableTripleCond_iff {n : ℕ} (a₁ a₂ a₃ b₁ b₂ b₃ : Fin n) :
    IsStableTripleCond a₁ a₂ a₃ b₁ b₂ b₃ ↔
      ((a₁ ≠ a₃ ∧ a₁ ≠ b₃ ∧ b₁ ≠ a₃ ∧ b₁ ≠ b₃) ∧
          ¬(b₂ = a₁ ∧ b₃ = a₂) ∧ ¬(a₂ = b₁ ∧ a₃ = b₂)) ∨
        (a₁ = a₃ ∧ a₃ = b₁ ∧ b₁ = b₃ ∧ a₁ ≠ a₂ ∧ a₂ ≠ b₂ ∧ b₂ ≠ b₁) := by
  rw [isStableTripleCond_def]
  constructor
  · rintro (⟨hdisj, hne₁, hne₂⟩ | heq)
    · left
      refine ⟨(disjoint_pair_iff_ne a₁ b₁ a₃ b₃).mp hdisj, ?_, ?_⟩
      · rwa [← pair_eq_pair_left_of_disjoint hdisj]
      · rwa [← pair_eq_pair_right_of_disjoint hdisj]
    · exact Or.inr heq
  · rintro (⟨hne, hne₁, hne₂⟩ | heq)
    · left
      have hdisj := (disjoint_pair_iff_ne a₁ b₁ a₃ b₃).mpr hne
      refine ⟨hdisj, ?_, ?_⟩
      · rwa [ne_eq, pair_eq_pair_left_of_disjoint hdisj]
      · rwa [ne_eq, pair_eq_pair_right_of_disjoint hdisj]
    · exact Or.inr heq

end ConditionThree

section RankOneSufficiency

private lemma fin3_eq_iff {α : Type*} (x₀ x₁ x₂ y₀ y₁ y₂ : α) :
    ![x₀, x₁, x₂] = ![y₀, y₁, y₂] ↔ x₀ = y₀ ∧ x₁ = y₁ ∧ x₂ = y₂ := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

private lemma fin_append_one_three {α : Type*} (x₁ x₂ x₃ x₄ : α) :
    Fin.append ![x₁] ![x₂, x₃, x₄] = Fin.append ![x₁, x₂, x₃] ![x₄] :=
  (fin_append_head_tail_finOne ![x₁, x₂, x₃] x₄).symm

private lemma fin_append_two_three {α : Type*} (x₁ x₂ x₃ x₄ x₅ : α) :
    Fin.append ![x₁, x₂] ![x₃, x₄, x₅] = Fin.append ![x₁, x₂, x₃] ![x₄, x₅] :=
  (fin_append_head_tail_finTwo ![x₁, x₂, x₃] x₄ x₅).symm

/-- A transposition `((a₁, a₂, a₃), (b₁, b₂, b₃))` satisfying the disjoint-endpoints branch of
the stability condition is stable of rank `1`. -/
theorem isStablePermOfRank_one_of_disjoint_ends {n : ℕ}
    (a₁ a₂ a₃ b₁ b₂ b₃ : Fin n)
    (hab : ![a₁, a₂, a₃] ≠ ![b₁, b₂, b₃])
    (hdisj : ({a₁, b₁} : Set (Fin n)) ∩ {a₃, b₃} = ∅)
    (hne₁ : ({a₁, a₂} : Set (Fin n)) ≠ {b₂, b₃})
    (hne₂ : ({b₁, b₂} : Set (Fin n)) ≠ {a₂, a₃}) :
    IsStablePermOfRank (Equiv.swap ![a₁, a₂, a₃] ![b₁, b₂, b₃]) 1 := by
  let u : Equiv.Perm (Fin 3 → Fin n) := Equiv.swap ![a₁, a₂, a₃] ![b₁, b₂, b₃]
  obtain ⟨ha₁a₃, ha₁b₃, hb₁a₃, hb₁b₃⟩ := (disjoint_pair_iff_ne a₁ b₁ a₃ b₃).mp hdisj
  have h₂₃_a : ∀ x : Fin n, u ![a₂, a₃, x] = ![a₂, a₃, x] := by
    intro x
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h
      rw [fin3_eq_iff] at h
      exact ha₁a₃ (h.1.symm.trans h.2.1.symm)
    · intro h
      rw [fin3_eq_iff] at h
      exact hne₂ ((pair_eq_pair_right_of_disjoint hdisj).mpr ⟨h.1, h.2.1⟩)
  have h₂₃_b : ∀ x : Fin n, u ![b₂, b₃, x] = ![b₂, b₃, x] := by
    intro x
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h
      rw [fin3_eq_iff] at h
      exact hne₁ ((pair_eq_pair_left_of_disjoint hdisj).mpr ⟨h.1, h.2.1⟩)
    · intro h
      rw [fin3_eq_iff] at h
      exact hb₁b₃ (h.1.symm.trans h.2.1.symm)
  have h₃_a : ∀ x y : Fin n, u ![a₃, x, y] = ![a₃, x, y] := by
    intro x y
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h
      rw [fin3_eq_iff] at h
      exact ha₁a₃ h.1.symm
    · intro h
      rw [fin3_eq_iff] at h
      exact hb₁a₃ h.1.symm
  have h₃_b : ∀ x y : Fin n, u ![b₃, x, y] = ![b₃, x, y] := by
    intro x y
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h
      rw [fin3_eq_iff] at h
      exact ha₁b₃ h.1.symm
    · intro h
      rw [fin3_eq_iff] at h
      exact hb₁b₃ h.1.symm
  have h₁ : psi u 1 = wordTensor (psi u 0) (1 : Equiv.Perm (Fin 1 → Fin n)) := by
    rw [psi_one_of_swap hab, psi_zero, wordTensor_swap_inv_one, wordTensor_swap_one_finOne hab]
    refine Finset.noncommProd_congr rfl (fun x _ ↦ ?_) _
    change Equiv.swap (Fin.append ![a₁] (u ![a₂, a₃, x]))
        (Fin.append ![b₁] (u ![b₂, b₃, x])) =
      Equiv.swap (Fin.append ![a₁, a₂, a₃] ![x]) (Fin.append ![b₁, b₂, b₃] ![x])
    rw [h₂₃_a x, h₂₃_b x, fin_append_one_three, fin_append_one_three]
  have h₂ : psi u 2 = wordTensor (psi u 1) (1 : Equiv.Perm (Fin 1 → Fin n)) := by
    rw [psi_two_of_swap hab h₁, h₁, psi_zero, wordTensor_swap_inv_one,
      wordTensor_swap_one_finTwo hab]
    refine Finset.noncommProd_congr rfl (fun p _ ↦ ?_) _
    change Equiv.swap (Fin.append ![a₁, a₂] (u ![a₃, p.1, p.2]))
        (Fin.append ![b₁, b₂] (u ![b₃, p.1, p.2])) =
      Equiv.swap (Fin.append ![a₁, a₂, a₃] ![p.1, p.2])
        (Fin.append ![b₁, b₂, b₃] ![p.1, p.2])
    rw [h₃_a p.1 p.2, h₃_b p.1 p.2, fin_append_two_three, fin_append_two_three]
  exact (isStablePermOfRank_one_iff u).mpr ⟨h₁, h₂⟩

/-- A transposition `((a₁, a₂, a₃), (b₁, b₂, b₃))` satisfying the equal-endpoints branch
`a₁ = a₃ = b₁ = b₃` and `a₁ ≠ a₂ ≠ b₂ ≠ b₁` is stable of rank `1`. -/
theorem isStablePermOfRank_one_of_eq_ends {n : ℕ}
    (a₁ a₂ a₃ b₁ b₂ b₃ : Fin n)
    (hab : ![a₁, a₂, a₃] ≠ ![b₁, b₂, b₃])
    (heq₁ : a₁ = a₃) (heq₂ : a₃ = b₁) (heq₃ : b₁ = b₃)
    (hne₁ : a₁ ≠ a₂) (hne₂ : a₂ ≠ b₂) (hne₃ : b₂ ≠ b₁) :
    IsStablePermOfRank (Equiv.swap ![a₁, a₂, a₃] ![b₁, b₂, b₃]) 1 := by
  let u : Equiv.Perm (Fin 3 → Fin n) := Equiv.swap ![a₁, a₂, a₃] ![b₁, b₂, b₃]
  have h₂₃_a : ∀ x : Fin n, u ![a₂, a₃, x] = ![a₂, a₃, x] := by
    intro x
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h
      rw [fin3_eq_iff] at h
      exact hne₁ h.1.symm
    · intro h
      rw [fin3_eq_iff] at h
      exact hne₁ ((heq₁.trans heq₂).trans h.1.symm)
  have h₂₃_b : ∀ x : Fin n, u ![b₂, b₃, x] = ![b₂, b₃, x] := by
    intro x
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h
      rw [fin3_eq_iff] at h
      exact hne₃ (h.1.trans (heq₁.trans heq₂))
    · intro h
      rw [fin3_eq_iff] at h
      exact hne₃ h.1
  have h₁ : psi u 1 = wordTensor (psi u 0) (1 : Equiv.Perm (Fin 1 → Fin n)) := by
    rw [psi_one_of_swap hab, psi_zero, wordTensor_swap_inv_one, wordTensor_swap_one_finOne hab]
    refine Finset.noncommProd_congr rfl (fun x _ ↦ ?_) _
    change Equiv.swap (Fin.append ![a₁] (u ![a₂, a₃, x]))
        (Fin.append ![b₁] (u ![b₂, b₃, x])) =
      Equiv.swap (Fin.append ![a₁, a₂, a₃] ![x]) (Fin.append ![b₁, b₂, b₃] ![x])
    rw [h₂₃_a x, h₂₃_b x, fin_append_one_three, fin_append_one_three]
  have h₂ : psi u 2 = wordTensor (psi u 1) (1 : Equiv.Perm (Fin 1 → Fin n)) := by
    have hab₂ : ![a₁, a₂, a₃] ≠ ![b₁, b₂, b₃] := fun h ↦ hne₂ (congrFun h 1)
    rw [psi_two_of_swap hab₂ h₁, h₁, psi_zero, wordTensor_swap_inv_one,
      wordTensor_swap_one_finTwo hab₂]
    let e : Fin n × Fin n ≃ Fin n × Fin n := Equiv.swap (a₂, a₃) (b₂, b₃)
    let f : Fin n × Fin n → Equiv.Perm (Fin (3 + 2) → Fin n) :=
      fun p ↦ Equiv.swap (Fin.append ![a₁, a₂, a₃] ![p.1, p.2])
        (Fin.append ![b₁, b₂, b₃] ![p.1, p.2])
    refine (Finset.noncommProd_congr rfl (fun p _ ↦ ?_) _).trans
      (noncommProd_univ_equiv e f (wordTensor_swap_one_finTwo_commute hab₂))
    change Equiv.swap (Fin.append ![a₁, a₂] (u ![a₃, p.1, p.2]))
        (Fin.append ![b₁, b₂] (u ![b₃, p.1, p.2])) = f (e p)
    by_cases hp₁ : p = (a₂, a₃)
    · subst hp₁
      have hua : u ![a₃, a₂, a₃] = ![a₃, b₂, b₃] := by
        have harg : ![a₃, a₂, a₃] = ![a₁, a₂, a₃] := by rw [heq₁]
        have hval : u ![a₁, a₂, a₃] = ![b₁, b₂, b₃] := Equiv.swap_apply_left _ _
        have hout : ![b₁, b₂, b₃] = ![a₃, b₂, b₃] := by rw [heq₂]
        rw [harg, hval, hout]
      have hub : u ![b₃, a₂, a₃] = ![b₃, b₂, b₃] := by
        have harg : ![b₃, a₂, a₃] = ![a₁, a₂, a₃] := by rw [heq₁, heq₂, heq₃]
        have hval : u ![a₁, a₂, a₃] = ![b₁, b₂, b₃] := Equiv.swap_apply_left _ _
        have hout : ![b₁, b₂, b₃] = ![b₃, b₂, b₃] := by rw [heq₃]
        rw [harg, hval, hout]
      have he : e (a₂, a₃) = (b₂, b₃) := Equiv.swap_apply_left (a₂, a₃) (b₂, b₃)
      rw [hua, hub, he]
      dsimp only [f]
      rw [fin_append_two_three, fin_append_two_three]
    · by_cases hp₂ : p = (b₂, b₃)
      · subst hp₂
        have hua : u ![a₃, b₂, b₃] = ![a₃, a₂, a₃] := by
          have harg : ![a₃, b₂, b₃] = ![b₁, b₂, b₃] := by rw [heq₂]
          have hval : u ![b₁, b₂, b₃] = ![a₁, a₂, a₃] := Equiv.swap_apply_right _ _
          have hout : ![a₁, a₂, a₃] = ![a₃, a₂, a₃] := by rw [heq₁]
          rw [harg, hval, hout]
        have hub : u ![b₃, b₂, b₃] = ![b₃, a₂, a₃] := by
          have harg : ![b₃, b₂, b₃] = ![b₁, b₂, b₃] := by rw [heq₃]
          have hval : u ![b₁, b₂, b₃] = ![a₁, a₂, a₃] := Equiv.swap_apply_right _ _
          have hout : ![a₁, a₂, a₃] = ![b₃, a₂, a₃] := by rw [heq₁, heq₂, heq₃]
          rw [harg, hval, hout]
        have he : e (b₂, b₃) = (a₂, a₃) := Equiv.swap_apply_right (a₂, a₃) (b₂, b₃)
        rw [hua, hub, he]
        dsimp only [f]
        rw [fin_append_two_three, fin_append_two_three]
      · have hua : u ![a₃, p.1, p.2] = ![a₃, p.1, p.2] := by
          apply Equiv.swap_apply_of_ne_of_ne
          · intro h
            rw [fin3_eq_iff] at h
            exact hp₁ (Prod.ext h.2.1 h.2.2)
          · intro h
            rw [fin3_eq_iff] at h
            exact hp₂ (Prod.ext h.2.1 h.2.2)
        have hub : u ![b₃, p.1, p.2] = ![b₃, p.1, p.2] := by
          apply Equiv.swap_apply_of_ne_of_ne
          · intro h
            rw [fin3_eq_iff] at h
            exact hp₁ (Prod.ext h.2.1 h.2.2)
          · intro h
            rw [fin3_eq_iff] at h
            exact hp₂ (Prod.ext h.2.1 h.2.2)
        have he : e p = p := Equiv.swap_apply_of_ne_of_ne hp₁ hp₂
        rw [hua, hub, he]
        dsimp only [f]
        rw [fin_append_two_three, fin_append_two_three]
  exact (isStablePermOfRank_one_iff u).mpr ⟨h₁, h₂⟩

/-- Every transposition `((a₁, a₂, a₃), (b₁, b₂, b₃))` satisfying `IsStableTripleCond` is
stable of rank `1`. -/
theorem isStablePermOfRank_one_of_cond {n : ℕ}
    (a₁ a₂ a₃ b₁ b₂ b₃ : Fin n)
    (hab : ![a₁, a₂, a₃] ≠ ![b₁, b₂, b₃])
    (h : IsStableTripleCond a₁ a₂ a₃ b₁ b₂ b₃) :
    IsStablePermOfRank (Equiv.swap ![a₁, a₂, a₃] ![b₁, b₂, b₃]) 1 := by
  rcases (isStableTripleCond_def a₁ a₂ a₃ b₁ b₂ b₃).mp h with
    ⟨hdisj, hne₁, hne₂⟩ | ⟨heq₁, heq₂, heq₃, hne₁, hne₂, hne₃⟩
  · exact isStablePermOfRank_one_of_disjoint_ends a₁ a₂ a₃ b₁ b₂ b₃ hab hdisj hne₁ hne₂
  · exact isStablePermOfRank_one_of_eq_ends a₁ a₂ a₃ b₁ b₂ b₃ hab
      heq₁ heq₂ heq₃ hne₁ hne₂ hne₃

end RankOneSufficiency

section Witnesses

/-- Concrete disjoint-endpoints witness on `Fin 3`: the transposition `((0, 0, 2), (1, 1, 2))`
is stable of rank `1`. -/
theorem isStablePermOfRank_one_witness_disjoint :
    IsStablePermOfRank (Equiv.swap ![(0 : Fin 3), 0, 2] ![1, 1, 2]) 1 := by
  refine isStablePermOfRank_one_of_disjoint_ends (0 : Fin 3) 0 2 1 1 2 (by decide) ?_ ?_ ?_
  · rw [disjoint_pair_iff_ne]
    decide
  · intro h
    have hmem : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := by
      rw [← h]
      exact Set.mem_insert 0 {0}
    revert hmem
    decide
  · intro h
    have hmem : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := by
      rw [← h]
      exact Set.mem_insert 1 {1}
    revert hmem
    decide

/-- Concrete equal-endpoints witness on `Fin 3`: the transposition `((0, 1, 0), (0, 2, 0))` is
stable of rank `1`. -/
theorem isStablePermOfRank_one_witness_eq_ends :
    IsStablePermOfRank (Equiv.swap ![(0 : Fin 3), 1, 0] ![0, 2, 0]) 1 := by
  exact isStablePermOfRank_one_of_eq_ends (0 : Fin 3) 1 0 0 2 0
    (by decide) rfl rfl rfl (by decide) (by decide) (by decide)

end Witnesses

end Papers.arxiv_2507_18358
