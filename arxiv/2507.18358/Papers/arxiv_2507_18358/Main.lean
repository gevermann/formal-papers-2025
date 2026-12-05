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

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2507_18358.RankOne
public import Papers.arxiv_2507_18358.Unstable
public import Papers.arxiv_2507_18358.UnstableOverlap

/-!
# Stability of Transpositions in Length-Three Word Permutations

This module assembles the complete characterization of stable transpositions
`((a₁, a₂, a₃), (b₁, b₂, b₃))` in `Equiv.Perm (Fin 3 → Fin n)`, proving the equivalence of
stability, rank-one stability, and the combinatorial condition `IsStableTripleCond`, together with
explicit tensor product formulas for transpositions and non-vacuity witnesses, formalized from
Junyao Pan, "Cuntz algebra automorphisms: transpositions" (`arXiv:2507.18358`), in Lean with
standard axioms.

## Main declarations

- `wordTensor_swap_inv_one_finOne_eq`: two-equation identity
  `u⁻¹ ⊗ 1 = u ⊗ 1 = ∏ x, ((a, x), (b, x))` for a transposition `u = Equiv.swap a b`.
- `wordTensor_swap_inv_one_finTwo_eq`: two-equation identity
  `u⁻¹ ⊗ 1 ⊗ 1 = u ⊗ 1 ⊗ 1 = ∏ x, ∏ y, ((a, x, y), (b, x, y))` for `u = Equiv.swap a b`.
- `isStableTripleCond_of_isStablePerm`: necessity of `IsStableTripleCond` for stability of a
  transposition `((a₁, a₂, a₃), (b₁, b₂, b₃))`.
- `transposition_stability_tfae`: three-way `List.TFAE` equivalence between stability, rank-one
  stability, and `IsStableTripleCond` for transpositions on length-three words.
- `isStablePerm_swap_iff_cond`: direct equivalence between stability and `IsStableTripleCond`.
- `isStablePermOfRank_one_swap_iff_cond`: direct equivalence between rank-one stability and
  `IsStableTripleCond`.
- `isStablePerm_swap_iff_rank_one`: equivalence showing every stable transposition on length-three
  words has rank one.
- `not_isStablePerm_witness_finTwo`, `two_le_of_swap_triple_ne`: concrete unstable witness on
  `Fin 2` and proof that distinctness of the swapped triples enforces `2 ≤ n`.

## Source correspondence

- `Trans6.tex` Section 1, Theorem 1.1 (, lines 162–168):
  `transposition_stability_tfae`, `isStablePerm_swap_iff_cond`,
  `isStablePermOfRank_one_swap_iff_cond`, and `isStablePerm_swap_iff_rank_one`.
- `Trans6.tex` Section 2, Lemma 2.2 (, lines 195–203):
  `wordTensor_swap_inv_one_finOne_eq` and `wordTensor_swap_inv_one_finTwo_eq`.
- `Trans6.tex` Section 2 (lines 250–337): `isStableTripleCond_of_isStablePerm`.

## Formalization Notes

None in this module; see `Unstable.lean` for the repaired exception in Lemma 2.7.
-/

@[expose] public section

namespace Papers.arxiv_2507_18358

section TensorProducts

/-- Explicit two-equation decomposition for `u⁻¹ ⊗ 1 = u ⊗ 1` when `u = Equiv.swap a b` is a
transposition on words of length `t`. -/
theorem wordTensor_swap_inv_one_finOne_eq {t : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {a b : Fin t → α} (hab : a ≠ b) :
    wordTensor (Equiv.swap a b)⁻¹ (1 : Equiv.Perm (Fin 1 → α)) =
        wordTensor (Equiv.swap a b) (1 : Equiv.Perm (Fin 1 → α)) ∧
      wordTensor (Equiv.swap a b) (1 : Equiv.Perm (Fin 1 → α)) =
        Finset.univ.noncommProd
          (fun x : α ↦ Equiv.swap (Fin.append a ![x]) (Fin.append b ![x]))
          ((wordTensor_swap_one_finOne_commute hab).mono (Set.subset_univ _)) :=
  ⟨wordTensor_swap_inv_one a b, wordTensor_swap_one_finOne hab⟩

/-- Explicit two-equation decomposition for `u⁻¹ ⊗ 1 ⊗ 1 = u ⊗ 1 ⊗ 1` when `u = Equiv.swap a b`
is a transposition on words of length `t`. -/
theorem wordTensor_swap_inv_one_finTwo_eq {t : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {a b : Fin t → α} (hab : a ≠ b) :
    wordTensor (wordTensor (Equiv.swap a b)⁻¹ (1 : Equiv.Perm (Fin 1 → α)))
          (1 : Equiv.Perm (Fin 1 → α)) =
        wordTensor (wordTensor (Equiv.swap a b) (1 : Equiv.Perm (Fin 1 → α)))
          (1 : Equiv.Perm (Fin 1 → α)) ∧
      wordTensor (wordTensor (Equiv.swap a b) (1 : Equiv.Perm (Fin 1 → α)))
          (1 : Equiv.Perm (Fin 1 → α)) =
        Finset.univ.noncommProd
          (fun x : α ↦
            Finset.univ.noncommProd
              (fun y : α ↦ Equiv.swap (Fin.append (Fin.append a ![x]) ![y])
                (Fin.append (Fin.append b ![x]) ![y]))
              ((wordTensor_swap_one_finTwo_inner_commute hab x).mono (Set.subset_univ _)))
          ((wordTensor_swap_one_finTwo_outer_commute hab).mono (Set.subset_univ _)) :=
  ⟨by rw [Equiv.swap_inv], wordTensor_swap_one_finTwo_nested hab⟩

end TensorProducts

section MainTheorem

/-- Any stable transposition `((a₁, a₂, a₃), (b₁, b₂, b₃))` in `Equiv.Perm (Fin 3 → Fin n)`
satisfies the combinatorial stability condition `IsStableTripleCond`. -/
theorem isStableTripleCond_of_isStablePerm {n : ℕ}
    (a₁ a₂ a₃ b₁ b₂ b₃ : Fin n)
    (hab : ![a₁, a₂, a₃] ≠ ![b₁, b₂, b₃])
    (hu : IsStablePerm (Equiv.swap ![a₁, a₂, a₃] ![b₁, b₂, b₃])) :
    IsStableTripleCond a₁ a₂ a₃ b₁ b₂ b₃ := by
  by_contra hcond
  have hnot : ¬(a₁ = a₃ ∧ a₃ = b₁ ∧ b₁ = b₃ ∧ a₁ ≠ a₂ ∧ a₂ ≠ b₂ ∧ b₂ ≠ b₁) :=
    fun heq ↦ hcond ((isStableTripleCond_def a₁ a₂ a₃ b₁ b₂ b₃).mpr (Or.inr heq))
  by_cases hdisj : ({a₁, b₁} : Set (Fin n)) ∩ {a₃, b₃} = ∅
  · by_cases hpair₁ : ({a₁, a₂} : Set (Fin n)) = {b₂, b₃}
    · obtain ⟨hb₂a₁, hb₃a₂⟩ := (pair_eq_pair_left_of_disjoint hdisj).mp hpair₁
      exact not_isStablePerm_of_overlap_right a₁ a₂ a₃ b₁ b₂ b₃ hab hb₂a₁ hb₃a₂ hu
    · by_cases hpair₂ : ({b₁, b₂} : Set (Fin n)) = {a₂, a₃}
      · obtain ⟨ha₂b₁, ha₃b₂⟩ := (pair_eq_pair_right_of_disjoint hdisj).mp hpair₂
        exact not_isStablePerm_of_overlap_left a₁ a₂ a₃ b₁ b₂ b₃ hab ha₂b₁ ha₃b₂ hdisj hu
      · exact hcond ((isStableTripleCond_def a₁ a₂ a₃ b₁ b₂ b₃).mpr
          (Or.inl ⟨hdisj, hpair₁, hpair₂⟩))
  · by_cases ha₁a₃ : a₁ = a₃
    · by_cases ha₁a₂ : a₁ = a₂
      · exact not_isStablePerm_of_eq_all_left a₁ a₂ a₃ b₁ b₂ b₃ hab
          ha₁a₂ (ha₁a₂.symm.trans ha₁a₃) hu
      · exact not_isStablePerm_of_eq_ends_ne_mid a₁ a₂ a₃ b₁ b₂ b₃ hab ha₁a₃ ha₁a₂ hnot hu
    · by_cases hb₁b₃ : b₁ = b₃
      · rw [Equiv.swap_comm] at hu
        by_cases hb₁b₂ : b₁ = b₂
        · exact not_isStablePerm_of_eq_all_left b₁ b₂ b₃ a₁ a₂ a₃ hab.symm
            hb₁b₂ (hb₁b₂.symm.trans hb₁b₃) hu
        · have hnot' : ¬(b₁ = b₃ ∧ b₃ = a₁ ∧ a₁ = a₃ ∧ b₁ ≠ b₂ ∧ b₂ ≠ a₂ ∧ a₂ ≠ a₁) := by
            rintro ⟨hb₁b₃', hb₃a₁', ha₁a₃', hb₁b₂', hb₂a₂', ha₂a₁'⟩
            exact hnot ⟨ha₁a₃', ha₁a₃'.symm.trans (hb₃a₁'.symm.trans hb₁b₃'.symm),
              hb₁b₃', ha₂a₁'.symm, hb₂a₂'.symm, hb₁b₂'.symm⟩
          exact not_isStablePerm_of_eq_ends_ne_mid b₁ b₂ b₃ a₁ a₂ a₃ hab.symm
            hb₁b₃ hb₁b₂ hnot' hu
      · by_cases ha₁b₃ : a₁ = b₃
        · exact not_isStablePerm_of_fst_eq_snd_last a₁ a₂ a₃ b₁ b₂ b₃ hab
            ha₁b₃ ha₁a₃ hb₁b₃ hu
        · have hb₁a₃ : b₁ = a₃ := by
            by_contra hb₁a₃'
            exact hdisj ((disjoint_pair_iff_ne a₁ b₁ a₃ b₃).mpr
              ⟨ha₁a₃, ha₁b₃, hb₁a₃', hb₁b₃⟩)
          rw [Equiv.swap_comm] at hu
          exact not_isStablePerm_of_fst_eq_snd_last b₁ b₂ b₃ a₁ a₂ a₃ hab.symm
            hb₁a₃ hb₁b₃ ha₁a₃ hu

/-- Characterization of stable transpositions on words of length `3`: stability, stability of
rank `1`, and the combinatorial condition `IsStableTripleCond` are equivalent. -/
theorem transposition_stability_tfae {n : ℕ}
    (a₁ a₂ a₃ b₁ b₂ b₃ : Fin n)
    (hab : ![a₁, a₂, a₃] ≠ ![b₁, b₂, b₃]) :
    List.TFAE
      [IsStablePerm (Equiv.swap ![a₁, a₂, a₃] ![b₁, b₂, b₃]),
       IsStablePermOfRank (Equiv.swap ![a₁, a₂, a₃] ![b₁, b₂, b₃]) 1,
       IsStableTripleCond a₁ a₂ a₃ b₁ b₂ b₃] := by
  refine List.tfae_of_forall (b := IsStableTripleCond a₁ a₂ a₃ b₁ b₂ b₃) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨isStableTripleCond_of_isStablePerm a₁ a₂ a₃ b₁ b₂ b₃ hab,
      fun h ↦ (isStablePermOfRank_one_of_cond a₁ a₂ a₃ b₁ b₂ b₃ hab h).isStablePerm⟩
  · exact ⟨fun h ↦ isStableTripleCond_of_isStablePerm a₁ a₂ a₃ b₁ b₂ b₃ hab h.isStablePerm,
      isStablePermOfRank_one_of_cond a₁ a₂ a₃ b₁ b₂ b₃ hab⟩
  · exact Iff.rfl

/-- A transposition `((a₁, a₂, a₃), (b₁, b₂, b₃))` in `Equiv.Perm (Fin 3 → Fin n)` is stable if
and only if it satisfies `IsStableTripleCond`. -/
theorem isStablePerm_swap_iff_cond {n : ℕ}
    (a₁ a₂ a₃ b₁ b₂ b₃ : Fin n)
    (hab : ![a₁, a₂, a₃] ≠ ![b₁, b₂, b₃]) :
    IsStablePerm (Equiv.swap ![a₁, a₂, a₃] ![b₁, b₂, b₃]) ↔
      IsStableTripleCond a₁ a₂ a₃ b₁ b₂ b₃ :=
  (transposition_stability_tfae a₁ a₂ a₃ b₁ b₂ b₃ hab).out 1 3

/-- A transposition `((a₁, a₂, a₃), (b₁, b₂, b₃))` in `Equiv.Perm (Fin 3 → Fin n)` is stable of
rank `1` if and only if it satisfies `IsStableTripleCond`. -/
theorem isStablePermOfRank_one_swap_iff_cond {n : ℕ}
    (a₁ a₂ a₃ b₁ b₂ b₃ : Fin n)
    (hab : ![a₁, a₂, a₃] ≠ ![b₁, b₂, b₃]) :
    IsStablePermOfRank (Equiv.swap ![a₁, a₂, a₃] ![b₁, b₂, b₃]) 1 ↔
      IsStableTripleCond a₁ a₂ a₃ b₁ b₂ b₃ :=
  (transposition_stability_tfae a₁ a₂ a₃ b₁ b₂ b₃ hab).out 2 3

/-- A transposition `((a₁, a₂, a₃), (b₁, b₂, b₃))` in `Equiv.Perm (Fin 3 → Fin n)` is stable if
and only if it is stable of rank `1`. -/
theorem isStablePerm_swap_iff_rank_one {n : ℕ}
    (a₁ a₂ a₃ b₁ b₂ b₃ : Fin n)
    (hab : ![a₁, a₂, a₃] ≠ ![b₁, b₂, b₃]) :
    IsStablePerm (Equiv.swap ![a₁, a₂, a₃] ![b₁, b₂, b₃]) ↔
      IsStablePermOfRank (Equiv.swap ![a₁, a₂, a₃] ![b₁, b₂, b₃]) 1 :=
  (transposition_stability_tfae a₁ a₂ a₃ b₁ b₂ b₃ hab).out 1 2

end MainTheorem

section Witnesses

/-- Concrete non-degenerate unstable witness on `Fin 2`: the transposition
`((0, 0, 0), (0, 0, 1))` is not stable. -/
theorem not_isStablePerm_witness_finTwo :
    ¬ IsStablePerm (Equiv.swap ![(0 : Fin 2), 0, 0] ![0, 0, 1]) :=
  not_isStablePerm_of_eq_all_left (0 : Fin 2) 0 0 0 0 1 (by decide) rfl rfl

/-- Distinctness of two triples `![a₁, a₂, a₃] ≠ ![b₁, b₂, b₃]` in `Fin n` automatically enforces
the standing alphabet-size lower bound `2 ≤ n`. -/
theorem two_le_of_swap_triple_ne {n : ℕ}
    (a₁ a₂ a₃ b₁ b₂ b₃ : Fin n)
    (hab : ![a₁, a₂, a₃] ≠ ![b₁, b₂, b₃]) :
    2 ≤ n := by
  by_contra hlt
  rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
  · exact Fin.elim0 a₁
  · exact hab (Subsingleton.elim _ _)

end Witnesses

end Papers.arxiv_2507_18358
