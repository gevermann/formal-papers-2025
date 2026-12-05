module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabel Detherage, "Curvature of basis
   exchange walks", arXiv:2509.18510, https://arxiv.org/abs/2509.18510. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_18510.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Down-Step Coupling for Basis Exchange Walks

This module formalizes the down-step coupling construction of Section 3.1 of Isabel Detherage,
*"Curvature of basis exchange walks"* (`arXiv:2509.18510`) under standard Lean axioms, using
canonical `Set α` and `[M.Finite]` carriers without extra `[Fintype α]` or `[DecidableEq α]`
hypotheses:
1. Symmetric-difference swap identities `insert_sdiff_singleton_swap_eq` and
   `basisExchangeGraph_sdiff_eq_of_adj`, plus Case-1 neighborhood invariance
   `upNeighbors_eq_of_notMem` and Case-2 symmetry `mem_upNeighbors_symm` / `exchangeJ_symm`.
2. The Case-2 pair coupling `pairCouplingJ` on `u ∈ exchangeJ M S T`, with nonnegativity
   `pairCouplingJ_nonneg`, marginal sum `pairCouplingJ_sum_y`, and symmetry `pairCouplingJ_symm`.
3. The explicit discrete down-step coupling `downStepWeight`, its coupling validity
   `isDiscreteCoupling_downStepWeight`, and the distance bound
   `dist_le_two_of_downStepWeight_pos`.

## Source correspondence

In `arXiv:2509.18510`, Section 3.1:
- Case-1 neighborhood invariance: `mem_upNeighbors_symm`, `upNeighbors_eq_of_notMem`.
- Down-step coupling (Definition 3.2): `pairCouplingJ`, `downStepPairWeight`, `downStepWeight`,
  `isDiscreteCoupling_downStepWeight`, `dist_le_two_of_downStepWeight_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_18510

open MeasureTheory Set
open scoped BigOperators

section DownStepCoupling

variable {α : Type*}

private lemma ite_classical_congr {p q : Prop} {a b : ℝ} (h : p ↔ q) {dq : Decidable q} :
    @ite ℝ p (Classical.propDecidable p) a b = @ite ℝ q dq a b := by
  by_cases hp : p
  · rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun hn ↦ (hn hp).elim,
      (@ite_eq_left_iff _ _ dq _ _).mpr fun hn ↦ (hn (h.mp hp)).elim]
  · rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun hn ↦ (hp hn).elim,
      (@ite_eq_right_iff _ _ dq _ _).mpr fun hn ↦ (hp (h.mpr hn)).elim]

/-- Swapping `t` for `s` after removing a common element `u ∈ S ∩ T` produces the same set
when `S \ T = {s}` and `T \ S = {t}`. -/
theorem insert_sdiff_singleton_swap_eq {S T : Set α} {s t u : α}
    (hs : S \ T = {s}) (ht : T \ S = {t}) (hu : u ∈ S ∩ T) :
    insert t (S \ {u}) = insert s (T \ {u}) := by
  have hs_mem : s ∈ S \ T := hs ▸ Set.mem_singleton s
  have ht_mem : t ∈ T \ S := ht ▸ Set.mem_singleton t
  have hus : u ≠ s := fun h ↦ hs_mem.2 (h ▸ hu.2)
  have hut : u ≠ t := fun h ↦ ht_mem.2 (h ▸ hu.1)
  ext x; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro (rfl | ⟨hxS, hxu⟩)
    · exact Or.inr ⟨ht_mem.1, hut.symm⟩
    · by_cases hxs : x = s
      · exact Or.inl hxs
      · exact Or.inr ⟨by_contra fun hxT ↦ hxs (Set.mem_singleton_iff.mp (hs ▸ ⟨hxS, hxT⟩)), hxu⟩
  · rintro (rfl | ⟨hxT, hxu⟩)
    · exact Or.inr ⟨hs_mem.1, hus.symm⟩
    · by_cases hxt : x = t
      · exact Or.inl hxt
      · exact Or.inr ⟨by_contra fun hxS ↦ hxt (Set.mem_singleton_iff.mp (ht ▸ ⟨hxT, hxS⟩)), hxu⟩

/-- For adjacent bases `S, T` with `S \ T = {s}` and `T \ S = {t}`, deleting the swapped
elements leaves the same common `(rank - 1)`-set `S \ {s} = T \ {t}`. -/
theorem basisExchangeGraph_sdiff_eq_of_adj {M : Matroid α}
    {S T : M.BasisSet} {s t : α} (hs : S.val \ T.val = {s}) (ht : T.val \ S.val = {t}) :
    S.val \ {s} = T.val \ {t} := by
  have hs_mem : s ∈ S.val \ T.val := hs ▸ Set.mem_singleton s
  have ht_mem : t ∈ T.val \ S.val := ht ▸ Set.mem_singleton t
  ext x; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hxS, hxs⟩ ↦
      ⟨by_contra fun hxT ↦ hxs (Set.mem_singleton_iff.mp (hs ▸ ⟨hxS, hxT⟩)),
        fun hxt ↦ ht_mem.2 (hxt ▸ hxS)⟩,
    fun ⟨hxT, hxt⟩ ↦
      ⟨by_contra fun hxS ↦ hxt (Set.mem_singleton_iff.mp (ht ▸ ⟨hxT, hxS⟩)),
        fun hxs ↦ hs_mem.2 (hxs ▸ hxT)⟩⟩

/-- Symmetry of the Case-2 condition: for adjacent bases `S, T` with `S \ T = {s}`, `T \ S = {t}`,
and `u ∈ S ∩ T`, we have `t ∈ M.upNeighbors S.val u ↔ s ∈ M.upNeighbors T.val u`. -/
theorem mem_upNeighbors_symm {M : Matroid α} {S T : M.BasisSet} {s t u : α}
    (hs : S.val \ T.val = {s}) (ht : T.val \ S.val = {t}) (hu : u ∈ S.val ∩ T.val) :
    t ∈ M.upNeighbors S.val u ↔ s ∈ M.upNeighbors T.val u := by
  rw [Matroid.mem_upNeighbors_iff, Matroid.mem_upNeighbors_iff,
    insert_sdiff_singleton_swap_eq hs ht hu]

private lemma upNeighbors_subset_of_notMem {M : Matroid α} {S T : M.BasisSet} {t u : α}
    (ht : T.val \ S.val = {t}) (hu : u ∈ S.val ∩ T.val)
    (htN : t ∉ M.upNeighbors S.val u) :
    M.upNeighbors S.val u ⊆ M.upNeighbors T.val u := by
  classical
  intro x hx
  by_cases hxu : x = u
  · subst hxu; exact Matroid.mem_upNeighbors_self T.isBase hu.2
  · have hBx : M.IsBase (insert x (S.val \ {u})) :=
      (Matroid.mem_upNeighbors_iff M S.val u x).mp hx
    have hx_not_sdiff : x ∉ S.val \ {u} :=
      Set.disjoint_left.mp (Matroid.disjoint_upNeighbors_sdiff S.isBase hu.1) hx
    have hxt : x ≠ t := fun h ↦ htN (h ▸ hx)
    have hxT : x ∉ T.val := fun hxT_mem ↦ by
      have hxS : x ∈ S.val :=
        by_contra fun hxS_not ↦ hxt (Set.mem_singleton_iff.mp (ht ▸ ⟨hxT_mem, hxS_not⟩))
      exact hx_not_sdiff ⟨hxS, hxu⟩
    have hx_diff : x ∈ insert x (S.val \ {u}) \ T.val := ⟨Set.mem_insert x _, hxT⟩
    obtain ⟨z, hz_diff, hB₁, hB₂⟩ := hBx.symmetric_exchange T.isBase hx_diff
    have hzt_or_u : z = t ∨ z = u := by
      by_contra hnot; push Not at hnot
      have hzS : z ∈ S.val :=
        by_contra fun hzS_not ↦ hnot.1 (Set.mem_singleton_iff.mp (ht ▸ ⟨hz_diff.1, hzS_not⟩))
      exact hz_diff.2 (Set.mem_insert_of_mem x ⟨hzS, hnot.2⟩)
    rcases hzt_or_u with rfl | rfl
    · have hB₁_eq : insert z (insert x (S.val \ {u}) \ {x}) = insert z (S.val \ {u}) := by
        ext y; by_cases hyx : y = x <;> simp_all
      rw [hB₁_eq] at hB₁
      exact (htN ((Matroid.mem_upNeighbors_iff M S.val u z).mpr hB₁)).elim
    · rwa [Matroid.mem_upNeighbors_iff]

/-- Case-1 neighborhood invariance: for adjacent bases `S, T` with `S \ T = {s}`, `T \ S = {t}`,
and `u ∈ S ∩ T`, if `t ∉ M.upNeighbors S.val u`, then
`M.upNeighbors S.val u = M.upNeighbors T.val u`. -/
theorem upNeighbors_eq_of_notMem {M : Matroid α} {S T : M.BasisSet} {s t u : α}
    (hs : S.val \ T.val = {s}) (ht : T.val \ S.val = {t}) (hu : u ∈ S.val ∩ T.val)
    (htN : t ∉ M.upNeighbors S.val u) :
    M.upNeighbors S.val u = M.upNeighbors T.val u := by
  have hsN : s ∉ M.upNeighbors T.val u := mt (mem_upNeighbors_symm hs ht hu).mpr htN
  exact Set.Subset.antisymm
    (upNeighbors_subset_of_notMem ht hu htN)
    (upNeighbors_subset_of_notMem hs ⟨hu.2, hu.1⟩ hsN)

/-- Pair-level coupling weight for `u ∈ exchangeJ M S T` on canonical `Set α` neighborhoods. -/
noncomputable def pairCouplingJ (M : Matroid α) (S T : M.BasisSet) (s t u x y : α) : ℝ :=
  let a : ℝ := (M.upNeighbors S.val u).ncard
  let b : ℝ := (M.upNeighbors T.val u).ncard
  let m : ℝ := max a b
  let Iu : Set α := M.upNeighbors S.val u ∩ M.upNeighbors T.val u
  let remMass : ℝ := 1 - (1 + (Iu.ncard : ℝ)) / m
  let remRow : ℝ := a⁻¹ - @ite _ (x = t ∨ x ∈ Iu) (Classical.propDecidable _) m⁻¹ 0
  let remCol : ℝ := b⁻¹ - @ite _ (y = s ∨ y ∈ Iu) (Classical.propDecidable _) m⁻¹ 0
  (M.rank : ℝ)⁻¹ * (
    (@ite _ (x = t ∧ y = s) (Classical.propDecidable _) m⁻¹ 0) +
    (@ite _ (x = y ∧ x ∈ Iu) (Classical.propDecidable _) m⁻¹ 0) +
    (@ite _ (remMass = 0) (Classical.propDecidable _) 0 (remRow * remCol / remMass)))

/-- Definitional formula for `pairCouplingJ`. -/
theorem pairCouplingJ_def (M : Matroid α) (S T : M.BasisSet) (s t u x y : α) :
    pairCouplingJ M S T s t u x y =
      let a : ℝ := (M.upNeighbors S.val u).ncard
      let b : ℝ := (M.upNeighbors T.val u).ncard
      let m : ℝ := max a b
      let Iu : Set α := M.upNeighbors S.val u ∩ M.upNeighbors T.val u
      let remMass : ℝ := 1 - (1 + (Iu.ncard : ℝ)) / m
      let remRow : ℝ := a⁻¹ - @ite _ (x = t ∨ x ∈ Iu) (Classical.propDecidable _) m⁻¹ 0
      let remCol : ℝ := b⁻¹ - @ite _ (y = s ∨ y ∈ Iu) (Classical.propDecidable _) m⁻¹ 0
      (M.rank : ℝ)⁻¹ * (
        (@ite _ (x = t ∧ y = s) (Classical.propDecidable _) m⁻¹ 0) +
        (@ite _ (x = y ∧ x ∈ Iu) (Classical.propDecidable _) m⁻¹ 0) +
        (@ite _ (remMass = 0) (Classical.propDecidable _) 0 (remRow * remCol / remMass))) := by
  rfl

/-- Pairwise down-step/up-step coupling density when `S` drops `u` and adds `x` and `T` drops `v`
and adds `y`, given adjacent swap `S \ T = {s}`, `T \ S = {t}`. -/
noncomputable def downStepPairWeight (M : Matroid α) (S T : M.BasisSet) (s t u x v y : α) : ℝ :=
  @ite _ (u = s ∧ v = t) (Classical.propDecidable _)
    (@ite _ (x = y) (Classical.propDecidable _)
      ((M.rank : ℝ) * ((M.upNeighbors S.val s).ncard : ℝ))⁻¹ 0)
    (@ite _ (u ∈ S.val ∩ T.val ∧ v = u) (Classical.propDecidable _)
      (@ite _ (u ∈ exchangeJ M S T) (Classical.propDecidable _)
        (pairCouplingJ M S T s t u x y)
        (@ite _ (x = y) (Classical.propDecidable _)
          ((M.rank : ℝ) * ((M.upNeighbors S.val u).ncard : ℝ))⁻¹ 0))
      0)

/-- Definitional formula for `downStepPairWeight`. -/
theorem downStepPairWeight_def (M : Matroid α) (S T : M.BasisSet) (s t u x v y : α) :
    downStepPairWeight M S T s t u x v y =
      @ite _ (u = s ∧ v = t) (Classical.propDecidable _)
        (@ite _ (x = y) (Classical.propDecidable _)
          ((M.rank : ℝ) * ((M.upNeighbors S.val s).ncard : ℝ))⁻¹ 0)
        (@ite _ (u ∈ S.val ∩ T.val ∧ v = u) (Classical.propDecidable _)
          (@ite _ (u ∈ exchangeJ M S T) (Classical.propDecidable _)
            (pairCouplingJ M S T s t u x y)
            (@ite _ (x = y) (Classical.propDecidable _)
              ((M.rank : ℝ) * ((M.upNeighbors S.val u).ncard : ℝ))⁻¹ 0))
          0) := by rfl

/-- The **down-step coupling** (`downStepWeight`, Definition 3.2) between the one-step laws of
`M.basisExchangeWalk` at adjacent bases `S` and `T` (`S \ T = {s}` and `T \ S = {t}`). -/
noncomputable def downStepWeight (M : Matroid α) [M.Finite]
    (S T S' T' : M.BasisSet) : ℝ :=
  ∑ s ∈ S.toFinset, ∑ t ∈ T.toFinset,
    @ite _ (S.val \ T.val = {s} ∧ T.val \ S.val = {t}) (Classical.propDecidable _)
      (∑ u ∈ S.toFinset, ∑ x ∈ M.upNeighborsFinset S.val u,
        ∑ v ∈ T.toFinset, ∑ y ∈ M.upNeighborsFinset T.val v,
          @ite _ (insert x (S.val \ {u}) = S'.val ∧ insert y (T.val \ {v}) = T'.val)
            (Classical.propDecidable _) (downStepPairWeight M S T s t u x v y) 0)
      0

/-- Definitional formula for `downStepWeight`. -/
theorem downStepWeight_def (M : Matroid α) [M.Finite] (S T S' T' : M.BasisSet) :
    downStepWeight M S T S' T' =
      ∑ s ∈ S.toFinset, ∑ t ∈ T.toFinset,
        @ite _ (S.val \ T.val = {s} ∧ T.val \ S.val = {t}) (Classical.propDecidable _)
          (∑ u ∈ S.toFinset, ∑ x ∈ M.upNeighborsFinset S.val u,
            ∑ v ∈ T.toFinset, ∑ y ∈ M.upNeighborsFinset T.val v,
              @ite _ (insert x (S.val \ {u}) = S'.val ∧ insert y (T.val \ {v}) = T'.val)
                (Classical.propDecidable _) (downStepPairWeight M S T s t u x v y) 0)
          0 := by rfl

/-- Explicit expansion of `downStepWeight` for a chosen swap `S \ T = {s}`, `T \ S = {t}`. -/
theorem downStepWeight_eq_sum_of_sdiff {M : Matroid α} [M.Finite]
    {S T : M.BasisSet} {s t : α} (hs : S.val \ T.val = {s}) (ht : T.val \ S.val = {t})
    (S' T' : M.BasisSet) :
    downStepWeight M S T S' T' =
      ∑ u ∈ S.toFinset, ∑ x ∈ M.upNeighborsFinset S.val u,
        ∑ v ∈ T.toFinset, ∑ y ∈ M.upNeighborsFinset T.val v,
          @ite _ (insert x (S.val \ {u}) = S'.val ∧ insert y (T.val \ {v}) = T'.val)
            (Classical.propDecidable _) (downStepPairWeight M S T s t u x v y) 0 := by
  have hsS : s ∈ S.toFinset := S.mem_toFinset.mpr (hs ▸ Set.mem_singleton s).1
  have htT : t ∈ T.toFinset := T.mem_toFinset.mpr (ht ▸ Set.mem_singleton t).1
  rw [downStepWeight_def, Finset.sum_eq_single s]
  · rw [Finset.sum_eq_single t]
    · exact (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ (h ⟨hs, ht⟩).elim
    · intro b _ hbt
      exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦
        (hbt (Set.singleton_eq_singleton_iff.mp (h.2.symm.trans ht))).elim
    · intro h; exact (h htT).elim
  · intro a _ has
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦
      (has (Set.singleton_eq_singleton_iff.mp (h.1.symm.trans hs))).elim
  · intro h; exact (h hsS).elim

/-- For `t ∈ T \ S` and `u ∈ S ∩ T`, `t` cannot lie in the shared up-neighborhood
`M.upNeighbors S.val u ∩ M.upNeighbors T.val u`. -/
theorem pairCouplingJ_inter_notMem_right {M : Matroid α}
    {S T : M.BasisSet} {t u : α} (htT : t ∈ T.val) (htS : t ∉ S.val)
    (hu : u ∈ S.val ∩ T.val) :
    t ∉ M.upNeighbors S.val u ∩ M.upNeighbors T.val u := by
  have hut : u ≠ t := fun h ↦ htS (h ▸ hu.1)
  intro h
  exact Set.disjoint_left.mp
    (Matroid.disjoint_upNeighbors_sdiff T.isBase hu.2) h.2 ⟨htT, hut.symm⟩

/-- Cardinality bound showing `1 + |N(S - u) ∩ N(T - u)| ≤ max |N(S - u)| |N(T - u)|` for
`u ∈ exchangeJ M S T`. -/
theorem pairCouplingJ_one_add_ncard_le {M : Matroid α} [M.Finite]
    {S T : M.BasisSet} {t u : α} (htT : t ∈ T.val) (htS : t ∉ S.val)
    (ht : T.val \ S.val = {t}) (hu : u ∈ exchangeJ M S T) :
    1 + ((M.upNeighbors S.val u ∩ M.upNeighbors T.val u).ncard : ℝ) ≤
      max ((M.upNeighbors S.val u).ncard : ℝ) ((M.upNeighbors T.val u).ncard : ℝ) := by
  obtain ⟨hu_inter, htN⟩ := (mem_exchangeJ_of_sdiff ht).mp hu
  have ht_not := pairCouplingJ_inter_notMem_right htT htS hu_inter
  have hsub :
      insert t (M.upNeighbors S.val u ∩ M.upNeighbors T.val u) ⊆ M.upNeighbors S.val u :=
    Set.insert_subset htN Set.inter_subset_left
  have hfin : (M.upNeighbors S.val u ∩ M.upNeighbors T.val u).Finite :=
    (M.finite_upNeighbors S.val u).inter_of_left _
  have hnat : (M.upNeighbors S.val u ∩ M.upNeighbors T.val u).ncard + 1 ≤
      (M.upNeighbors S.val u).ncard := by
    rw [← Set.ncard_insert_of_notMem ht_not hfin]
    exact Set.ncard_le_ncard hsub (M.finite_upNeighbors S.val u)
  have hreal : ((M.upNeighbors S.val u ∩ M.upNeighbors T.val u).ncard : ℝ) + 1 ≤
      ((M.upNeighbors S.val u).ncard : ℝ) := by exact_mod_cast hnat
  linarith [le_max_left ((M.upNeighbors S.val u).ncard : ℝ)
    ((M.upNeighbors T.val u).ncard : ℝ)]

/-- For `u ∈ exchangeJ M S T`, the outgoing element `s` belongs to `M.upNeighbors T.val u`
and lies outside `M.upNeighbors S.val u ∩ M.upNeighbors T.val u`. -/
theorem pairCouplingJ_symm_mem {M : Matroid α}
    {S T : M.BasisSet} {s t u : α}
    (hs : S.val \ T.val = {s}) (ht : T.val \ S.val = {t})
    (hu : u ∈ exchangeJ M S T) :
    s ∈ M.upNeighbors T.val u ∧ s ∉ M.upNeighbors S.val u ∩ M.upNeighbors T.val u := by
  obtain ⟨hu_inter, htN⟩ := (mem_exchangeJ_of_sdiff ht).mp hu
  have hs_mem : s ∈ S.val \ T.val := hs ▸ Set.mem_singleton s
  have hus : u ≠ s := fun h ↦ hs_mem.2 (h ▸ hu_inter.2)
  have hs_NT : s ∈ M.upNeighbors T.val u := (mem_upNeighbors_symm hs ht hu_inter).mp htN
  have hs_not_Iu : s ∉ M.upNeighbors S.val u ∩ M.upNeighbors T.val u := fun h ↦
    Set.disjoint_left.mp (Matroid.disjoint_upNeighbors_sdiff S.isBase hu_inter.1)
      h.1 ⟨hs_mem.1, hus.symm⟩
  exact ⟨hs_NT, hs_not_Iu⟩

/-- Nonnegativity of `pairCouplingJ` whenever `u ∈ exchangeJ M S T`. -/
theorem pairCouplingJ_nonneg {M : Matroid α} [M.Finite]
    {S T : M.BasisSet} {s t u x y : α}
    (ht : T.val \ S.val = {t}) (hu : u ∈ exchangeJ M S T) :
    0 ≤ pairCouplingJ M S T s t u x y := by
  obtain ⟨hu_inter, _⟩ := (mem_exchangeJ_of_sdiff ht).mp hu
  have ht_mem : t ∈ T.val \ S.val := ht ▸ Set.mem_singleton t
  have ha_pos : (0 : ℝ) < (M.upNeighbors S.val u).ncard :=
    Nat.cast_pos.mpr (Matroid.ncard_upNeighbors_pos S.isBase hu_inter.1)
  have hb_pos : (0 : ℝ) < (M.upNeighbors T.val u).ncard :=
    Nat.cast_pos.mpr (Matroid.ncard_upNeighbors_pos T.isBase hu_inter.2)
  have hm_pos : (0 : ℝ) < max ((M.upNeighbors S.val u).ncard : ℝ)
      ((M.upNeighbors T.val u).ncard : ℝ) := lt_of_lt_of_le ha_pos (le_max_left _ _)
  have hremMass : 0 ≤ 1 - (1 + ((M.upNeighbors S.val u ∩
      M.upNeighbors T.val u).ncard : ℝ)) /
      max ((M.upNeighbors S.val u).ncard : ℝ) ((M.upNeighbors T.val u).ncard : ℝ) := by
    rw [sub_nonneg, div_le_one hm_pos]
    exact pairCouplingJ_one_add_ncard_le ht_mem.1 ht_mem.2 ht hu
  have hremRow : 0 ≤ ((M.upNeighbors S.val u).ncard : ℝ)⁻¹ -
      (@ite _ (x = t ∨ x ∈ M.upNeighbors S.val u ∩ M.upNeighbors T.val u)
        (Classical.propDecidable _)
        (max ((M.upNeighbors S.val u).ncard : ℝ)
          ((M.upNeighbors T.val u).ncard : ℝ))⁻¹ 0) := by
    split_ifs
    · exact sub_nonneg.mpr (inv_anti₀ ha_pos (le_max_left _ _))
    · rw [sub_zero]; exact inv_nonneg.mpr ha_pos.le
  have hremCol : 0 ≤ ((M.upNeighbors T.val u).ncard : ℝ)⁻¹ -
      (@ite _ (y = s ∨ y ∈ M.upNeighbors S.val u ∩ M.upNeighbors T.val u)
        (Classical.propDecidable _)
        (max ((M.upNeighbors S.val u).ncard : ℝ)
          ((M.upNeighbors T.val u).ncard : ℝ))⁻¹ 0) := by
    split_ifs
    · exact sub_nonneg.mpr (inv_anti₀ hb_pos (le_max_right _ _))
    · rw [sub_zero]; exact inv_nonneg.mpr hb_pos.le
  rw [pairCouplingJ_def]
  positivity

/-- Marginal sum of `pairCouplingJ` over `y ∈ M.upNeighborsFinset T.val u` for fixed
`x ∈ M.upNeighbors S.val u`. -/
theorem pairCouplingJ_sum_y {M : Matroid α} [M.Finite]
    {S T : M.BasisSet} {s t u x : α}
    (hs : S.val \ T.val = {s}) (ht : T.val \ S.val = {t})
    (hu : u ∈ exchangeJ M S T) (hxS : x ∈ M.upNeighbors S.val u) :
    ∑ y ∈ M.upNeighborsFinset T.val u, pairCouplingJ M S T s t u x y =
      ((M.rank : ℝ) * ((M.upNeighbors S.val u).ncard : ℝ))⁻¹ := by
  classical
  obtain ⟨hu_inter, htN⟩ := (mem_exchangeJ_of_sdiff ht).mp hu
  obtain ⟨hs_NT, hs_not_Iu⟩ := pairCouplingJ_symm_mem hs ht hu
  have ht_mem : t ∈ T.val \ S.val := ht ▸ Set.mem_singleton t
  have ht_not_Iu := pairCouplingJ_inter_notMem_right ht_mem.1 ht_mem.2 hu_inter
  set N_S := M.upNeighbors S.val u
  set N_T := M.upNeighbors T.val u
  set F_T := M.upNeighborsFinset T.val u
  set Iu := N_S ∩ N_T
  set a : ℝ := (N_S.ncard : ℝ)
  set b : ℝ := (N_T.ncard : ℝ)
  set m : ℝ := max a b
  set remMass : ℝ := 1 - (1 + (Iu.ncard : ℝ)) / m
  set remRow : ℝ := a⁻¹ - @ite _ (x = t ∨ x ∈ Iu) (Classical.propDecidable _) m⁻¹ 0
  have ha_pos : 0 < a := Nat.cast_pos.mpr (Matroid.ncard_upNeighbors_pos S.isBase hu_inter.1)
  have hb_pos : 0 < b := Nat.cast_pos.mpr (Matroid.ncard_upNeighbors_pos T.isBase hu_inter.2)
  have hm_pos : 0 < m := lt_of_lt_of_le ha_pos (le_max_left a b)
  have hIu_fin : Iu.Finite := (M.finite_upNeighbors S.val u).inter_of_left _
  have hs_FT : s ∈ F_T := (M.mem_upNeighborsFinset T.val u s).mpr hs_NT
  have hF_T_card : (F_T.card : ℝ) = b := by rw [M.card_upNeighborsFinset]
  have hsum_col :
      ∑ y ∈ F_T, (b⁻¹ - @ite _ (y = s ∨ y ∈ Iu) (Classical.propDecidable _) m⁻¹ 0) =
        remMass := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hF_T_card,
      mul_inv_cancel₀ hb_pos.ne']
    have hind : (∑ y ∈ F_T, @ite _ (y = s ∨ y ∈ Iu) (Classical.propDecidable _) m⁻¹ 0) =
        (1 + (Iu.ncard : ℝ)) / m := by
      let FIu : Finset α := hIu_fin.toFinset
      have hsub : insert s FIu ⊆ F_T := by
        intro y hy
        rw [Finset.mem_insert, Set.Finite.mem_toFinset] at hy
        rw [M.mem_upNeighborsFinset]
        exact hy.elim (fun h ↦ h ▸ hs_NT) fun h ↦ h.2
      have hcongr : (∑ y ∈ F_T, @ite _ (y = s ∨ y ∈ Iu) (Classical.propDecidable _) m⁻¹ 0) =
          ∑ y ∈ F_T, if y ∈ insert s FIu then m⁻¹ else 0 :=
        Finset.sum_congr rfl fun y _ ↦
          ite_classical_congr (by simp only [Finset.mem_insert, Set.Finite.mem_toFinset, FIu])
      have hcard_FIu : FIu.card = Iu.ncard := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      rw [hcongr, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hsub, Finset.sum_const,
        Finset.card_insert_of_notMem ((Set.Finite.mem_toFinset hIu_fin).not.mpr hs_not_Iu),
        hcard_FIu, nsmul_eq_mul]
      push_cast; ring
    rw [hind]
  have hsum_main :
      ∑ y ∈ F_T, ((@ite _ (x = t ∧ y = s) (Classical.propDecidable _) m⁻¹ 0) +
        (@ite _ (x = y ∧ x ∈ Iu) (Classical.propDecidable _) m⁻¹ 0)) =
        @ite _ (x = t ∨ x ∈ Iu) (Classical.propDecidable _) m⁻¹ 0 := by
    rw [Finset.sum_add_distrib]
    by_cases hxt : x = t
    · subst hxt
      have h1 :
          (∑ y ∈ F_T, @ite _ (x = x ∧ y = s) (Classical.propDecidable _) m⁻¹ 0) = m⁻¹ := by
        have hr : (∑ y ∈ F_T, @ite _ (x = x ∧ y = s) (Classical.propDecidable _) m⁻¹ 0) =
            ∑ y ∈ F_T, if y = s then m⁻¹ else 0 :=
          Finset.sum_congr rfl fun y _ ↦ ite_classical_congr (and_iff_right rfl)
        rw [hr, Finset.sum_ite_eq' F_T s, ite_eq_left_iff.mpr fun h ↦ (h hs_FT).elim]
      have h2 : (∑ y ∈ F_T, @ite _ (x = y ∧ x ∈ Iu) (Classical.propDecidable _) m⁻¹ 0) = 0 :=
        Finset.sum_eq_zero fun y _ ↦
          (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr
            fun h ↦ (ht_not_Iu h.2).elim
      rw [h1, h2, add_zero,
        (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ (h (Or.inl rfl)).elim]
    · have h1 : (∑ y ∈ F_T, @ite _ (x = t ∧ y = s) (Classical.propDecidable _) m⁻¹ 0) = 0 :=
        Finset.sum_eq_zero fun y _ ↦
          (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ (hxt h.1).elim
      rw [h1, zero_add]
      by_cases hxI : x ∈ Iu
      · have hxFT : x ∈ F_T := (M.mem_upNeighborsFinset T.val u x).mpr hxI.2
        have hr : (∑ y ∈ F_T, @ite _ (x = y ∧ x ∈ Iu) (Classical.propDecidable _) m⁻¹ 0) =
            ∑ y ∈ F_T, if y = x then m⁻¹ else 0 :=
          Finset.sum_congr rfl fun y _ ↦
            ite_classical_congr ⟨fun h ↦ h.1.symm, fun h ↦ ⟨h.symm, hxI⟩⟩
        rw [hr, Finset.sum_ite_eq' F_T x, ite_eq_left_iff.mpr fun h ↦ (h hxFT).elim,
          (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr
            fun h ↦ (h (Or.inr hxI)).elim]
      · have h2 : (∑ y ∈ F_T, @ite _ (x = y ∧ x ∈ Iu) (Classical.propDecidable _) m⁻¹ 0) = 0 :=
          Finset.sum_eq_zero fun y _ ↦
            (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ (hxI h.2).elim
        rw [h2,
          (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr
            fun h ↦ (h.elim hxt hxI).elim]
  have hrem_term :
      ∑ y ∈ F_T, (@ite _ (remMass = 0) (Classical.propDecidable _) 0
        (remRow * (b⁻¹ - @ite _ (y = s ∨ y ∈ Iu) (Classical.propDecidable _) m⁻¹ 0) /
          remMass)) = remRow := by
    by_cases hrm : remMass = 0
    · rw [Finset.sum_eq_zero fun y _ ↦
        (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ (h hrm).elim]
      have hcard_eq : (1 + (Iu.ncard : ℝ)) = m :=
        (div_eq_one_iff_eq hm_pos.ne').mp (by linarith)
      have hsub_S : insert t Iu ⊆ N_S := Set.insert_subset htN Set.inter_subset_left
      have hle_nat : (insert t Iu).ncard ≤ N_S.ncard :=
        Set.ncard_le_ncard hsub_S (M.finite_upNeighbors S.val u)
      have hcard_ins : (insert t Iu).ncard = Iu.ncard + 1 :=
        Set.ncard_insert_of_notMem ht_not_Iu hIu_fin
      have hreal : (1 + (Iu.ncard : ℝ)) ≤ a := by
        rw [hcard_ins] at hle_nat
        have : ((Iu.ncard + 1 : ℕ) : ℝ) ≤ (N_S.ncard : ℝ) := by exact_mod_cast hle_nat
        push_cast at this; linarith
      have ham_eq : a = m := le_antisymm (le_max_left a b) (hcard_eq ▸ hreal)
      have hnc_eq : (insert t Iu).ncard = N_S.ncard := by
        rw [hcard_ins]
        have hreal' : ((Iu.ncard + 1 : ℕ) : ℝ) = (N_S.ncard : ℝ) := by
          push_cast; linarith [hcard_eq, ham_eq]
        exact_mod_cast hreal'
      have heq_S : insert t Iu = N_S :=
        Set.eq_of_subset_of_ncard_le hsub_S hnc_eq.ge (M.finite_upNeighbors S.val u)
      have hx_mem : x = t ∨ x ∈ Iu := Set.mem_insert_iff.mp (heq_S ▸ hxS)
      dsimp only [remRow]
      rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ (h hx_mem).elim,
        ham_eq, sub_self]
    · simp_rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ (hrm h).elim,
        ← Finset.sum_div, ← Finset.mul_sum]
      rw [hsum_col, mul_div_cancel_right₀ _ hrm]
  have hterm_eq : (∑ y ∈ F_T, ((@ite _ (x = t ∧ y = s) (Classical.propDecidable _) m⁻¹ 0) +
      (@ite _ (x = y ∧ x ∈ Iu) (Classical.propDecidable _) m⁻¹ 0) +
      (@ite _ (remMass = 0) (Classical.propDecidable _) 0
        (remRow * (b⁻¹ - @ite _ (y = s ∨ y ∈ Iu) (Classical.propDecidable _) m⁻¹ 0) /
          remMass)))) =
      (∑ y ∈ F_T, ((@ite _ (x = t ∧ y = s) (Classical.propDecidable _) m⁻¹ 0) +
        (@ite _ (x = y ∧ x ∈ Iu) (Classical.propDecidable _) m⁻¹ 0))) +
      ∑ y ∈ F_T, (@ite _ (remMass = 0) (Classical.propDecidable _) 0
        (remRow * (b⁻¹ - @ite _ (y = s ∨ y ∈ Iu) (Classical.propDecidable _) m⁻¹ 0) /
          remMass)) := Finset.sum_add_distrib
  have hsum_all :
      (∑ y ∈ F_T, ((@ite _ (x = t ∧ y = s) (Classical.propDecidable _) m⁻¹ 0) +
        (@ite _ (x = y ∧ x ∈ Iu) (Classical.propDecidable _) m⁻¹ 0) +
        (@ite _ (remMass = 0) (Classical.propDecidable _) 0
          (remRow * (b⁻¹ - @ite _ (y = s ∨ y ∈ Iu) (Classical.propDecidable _) m⁻¹ 0) /
            remMass)))) = a⁻¹ := by
    rw [hterm_eq, hsum_main, hrem_term]; dsimp only [remRow]; ring
  have hdef_sum : (∑ y ∈ F_T, pairCouplingJ M S T s t u x y) =
      ∑ y ∈ F_T, (M.rank : ℝ)⁻¹ *
        ((@ite _ (x = t ∧ y = s) (Classical.propDecidable _) m⁻¹ 0) +
          (@ite _ (x = y ∧ x ∈ Iu) (Classical.propDecidable _) m⁻¹ 0) +
          (@ite _ (remMass = 0) (Classical.propDecidable _) 0
            (remRow * (b⁻¹ - @ite _ (y = s ∨ y ∈ Iu) (Classical.propDecidable _) m⁻¹ 0) /
              remMass))) :=
    Finset.sum_congr rfl fun y _ ↦ by rw [pairCouplingJ_def]
  calc
    (∑ y ∈ F_T, pairCouplingJ M S T s t u x y)
        = (M.rank : ℝ)⁻¹ * a⁻¹ := by rw [hdef_sum, ← Finset.mul_sum]; congr 1
    _ = ((M.rank : ℝ) * a)⁻¹ := by ring

/-- Simplification of `downStepPairWeight` on the swap pair `(u, v) = (s, t)`. -/
theorem downStepPairWeight_eq_left {M : Matroid α}
    {S T : M.BasisSet} {s t u x v y : α} (h : u = s ∧ v = t) :
    downStepPairWeight M S T s t u x v y =
      @ite _ (x = y) (Classical.propDecidable _)
        ((M.rank : ℝ) * ((M.upNeighbors S.val s).ncard : ℝ))⁻¹ 0 := by
  rw [downStepPairWeight_def,
    (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun hn ↦ (hn h).elim]

/-- Simplification of `downStepPairWeight` on a shared element `v = u ∈ exchangeJ M S T`. -/
theorem downStepPairWeight_eq_mid_J {M : Matroid α}
    {S T : M.BasisSet} {s t u x v y : α} (h1 : ¬ (u = s ∧ v = t))
    (h2 : u ∈ S.val ∩ T.val ∧ v = u) (h3 : u ∈ exchangeJ M S T) :
    downStepPairWeight M S T s t u x v y = pairCouplingJ M S T s t u x y := by
  rw [downStepPairWeight_def,
    (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun hn ↦ (h1 hn).elim,
    (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun hn ↦ (hn h2).elim,
    (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun hn ↦ (hn h3).elim]

/-- Simplification of `downStepPairWeight` on a Case-1 shared element
`v = u ∉ exchangeJ M S T`. -/
theorem downStepPairWeight_eq_mid_notJ {M : Matroid α}
    {S T : M.BasisSet} {s t u x v y : α} (h1 : ¬ (u = s ∧ v = t))
    (h2 : u ∈ S.val ∩ T.val ∧ v = u) (h3 : u ∉ exchangeJ M S T) :
    downStepPairWeight M S T s t u x v y =
      @ite _ (x = y) (Classical.propDecidable _)
        ((M.rank : ℝ) * ((M.upNeighbors S.val u).ncard : ℝ))⁻¹ 0 := by
  rw [downStepPairWeight_def,
    (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun hn ↦ (h1 hn).elim,
    (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun hn ↦ (hn h2).elim,
    (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun hn ↦ (h3 hn).elim]

/-- Vanishing of `downStepPairWeight` outside the `(s, t)` and `(u, u)` diagonal branches. -/
theorem downStepPairWeight_eq_zero {M : Matroid α}
    {S T : M.BasisSet} {s t u x v y : α} (h1 : ¬ (u = s ∧ v = t))
    (h2 : ¬ (u ∈ S.val ∩ T.val ∧ v = u)) :
    downStepPairWeight M S T s t u x v y = 0 := by
  rw [downStepPairWeight_def,
    (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun hn ↦ (h1 hn).elim,
    (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun hn ↦ (h2 hn).elim]

/-- Symmetry of `pairCouplingJ` under swapping `(S, s, x)` with `(T, t, y)`. -/
theorem pairCouplingJ_symm (M : Matroid α) (S T : M.BasisSet) (s t u x y : α) :
    pairCouplingJ M S T s t u x y = pairCouplingJ M T S t s u y x := by
  classical
  have hinter : M.upNeighbors S.val u ∩ M.upNeighbors T.val u =
      M.upNeighbors T.val u ∩ M.upNeighbors S.val u := Set.inter_comm _ _
  have hmax : max ((M.upNeighbors S.val u).ncard : ℝ) ((M.upNeighbors T.val u).ncard : ℝ) =
      max ((M.upNeighbors T.val u).ncard : ℝ) ((M.upNeighbors S.val u).ncard : ℝ) := max_comm _ _
  have hts : (x = t ∧ y = s) ↔ (y = s ∧ x = t) := and_comm
  have hxy : (x = y ∧ x ∈ M.upNeighbors S.val u ∩ M.upNeighbors T.val u) ↔
      (y = x ∧ y ∈ M.upNeighbors T.val u ∩ M.upNeighbors S.val u) := by
    rw [hinter]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h1 ▸ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h1 ▸ h2⟩⟩
  have hite_ts : (@ite _ (x = t ∧ y = s) (Classical.propDecidable _)
      (max ((M.upNeighbors S.val u).ncard : ℝ) ((M.upNeighbors T.val u).ncard : ℝ))⁻¹ 0) =
      @ite _ (y = s ∧ x = t) (Classical.propDecidable _)
        (max ((M.upNeighbors T.val u).ncard : ℝ) ((M.upNeighbors S.val u).ncard : ℝ))⁻¹ 0 := by
    rw [hmax]; exact ite_classical_congr hts
  have hite_xy : (@ite _ (x = y ∧ x ∈ M.upNeighbors S.val u ∩ M.upNeighbors T.val u)
      (Classical.propDecidable _)
      (max ((M.upNeighbors S.val u).ncard : ℝ) ((M.upNeighbors T.val u).ncard : ℝ))⁻¹ 0) =
      @ite _ (y = x ∧ y ∈ M.upNeighbors T.val u ∩ M.upNeighbors S.val u)
        (Classical.propDecidable _)
        (max ((M.upNeighbors T.val u).ncard : ℝ) ((M.upNeighbors S.val u).ncard : ℝ))⁻¹ 0 := by
    rw [hmax]; exact ite_classical_congr hxy
  have hite_x : (@ite _ (x = t ∨ x ∈ M.upNeighbors S.val u ∩ M.upNeighbors T.val u)
      (Classical.propDecidable _)
      (max ((M.upNeighbors S.val u).ncard : ℝ) ((M.upNeighbors T.val u).ncard : ℝ))⁻¹ 0) =
      @ite _ (x = t ∨ x ∈ M.upNeighbors T.val u ∩ M.upNeighbors S.val u)
        (Classical.propDecidable _)
        (max ((M.upNeighbors T.val u).ncard : ℝ) ((M.upNeighbors S.val u).ncard : ℝ))⁻¹ 0 := by
    rw [hinter, hmax]
  have hite_y : (@ite _ (y = s ∨ y ∈ M.upNeighbors S.val u ∩ M.upNeighbors T.val u)
      (Classical.propDecidable _)
      (max ((M.upNeighbors S.val u).ncard : ℝ) ((M.upNeighbors T.val u).ncard : ℝ))⁻¹ 0) =
      @ite _ (y = s ∨ y ∈ M.upNeighbors T.val u ∩ M.upNeighbors S.val u)
        (Classical.propDecidable _)
        (max ((M.upNeighbors T.val u).ncard : ℝ) ((M.upNeighbors S.val u).ncard : ℝ))⁻¹ 0 := by
    rw [hinter, hmax]
  rw [pairCouplingJ_def, pairCouplingJ_def]
  dsimp only
  rw [hite_ts, hite_xy, hite_x, hite_y, hinter, hmax,
    mul_comm (((M.upNeighbors S.val u).ncard : ℝ)⁻¹ - _)
      (((M.upNeighbors T.val u).ncard : ℝ)⁻¹ - _)]

/-- Symmetry of the Case-2 set `exchangeJ` for adjacent bases `S \ T = {s}`, `T \ S = {t}`. -/
theorem exchangeJ_symm {M : Matroid α} {S T : M.BasisSet} {s t : α}
    (hs : S.val \ T.val = {s}) (ht : T.val \ S.val = {t}) :
    exchangeJ M S T = exchangeJ M T S := by
  ext u; rw [mem_exchangeJ_of_sdiff ht, mem_exchangeJ_of_sdiff hs, Set.inter_comm T.val]
  exact and_congr_right fun hu ↦ mem_upNeighbors_symm hs ht hu

private lemma downStepPairWeight_symm {M : Matroid α}
    {S T : M.BasisSet} {s t u x v y : α}
    (hs : S.val \ T.val = {s}) (ht : T.val \ S.val = {t})
    (hu : u ∈ S.val) (hv : v ∈ T.val) :
    downStepPairWeight M S T s t u x v y = downStepPairWeight M T S t s v y u x := by
  have hs_mem : s ∈ S.val \ T.val := hs ▸ Set.mem_singleton s
  have ht_mem : t ∈ T.val \ S.val := ht ▸ Set.mem_singleton t
  by_cases hus : u = s
  · by_cases hvt : v = t
    · have hcard : (M.upNeighbors S.val s).ncard = (M.upNeighbors T.val t).ncard := by
        congr 1; ext z; rw [Matroid.mem_upNeighbors_iff, Matroid.mem_upNeighbors_iff]
        rw [basisExchangeGraph_sdiff_eq_of_adj hs ht]
      rw [downStepPairWeight_eq_left ⟨hus, hvt⟩, downStepPairWeight_eq_left ⟨hvt, hus⟩, hcard]
      exact ite_classical_congr eq_comm
    · have h1L : ¬ (u = s ∧ v = t) := fun h ↦ hvt h.2
      have h2L : ¬ (u ∈ S.val ∩ T.val ∧ v = u) := fun h ↦ hs_mem.2 (hus ▸ h.1.2)
      have h1R : ¬ (v = t ∧ u = s) := fun h ↦ hvt h.1
      have h2R : ¬ (v ∈ T.val ∩ S.val ∧ u = v) := fun h ↦ hs_mem.2 (hus ▸ (h.2 ▸ h.1).1)
      rw [downStepPairWeight_eq_zero h1L h2L, downStepPairWeight_eq_zero h1R h2R]
  · have hu_inter : u ∈ S.val ∩ T.val := ⟨hu, by_contra fun huT ↦
      hus (Set.mem_singleton_iff.mp (hs ▸ ⟨hu, huT⟩))⟩
    have hu_inter' : u ∈ T.val ∩ S.val := ⟨hu_inter.2, hu_inter.1⟩
    by_cases hvt : v = t
    · have h1L : ¬ (u = s ∧ v = t) := fun h ↦ hus h.1
      have h2L : ¬ (u ∈ S.val ∩ T.val ∧ v = u) := fun h ↦ ht_mem.2 (hvt ▸ (h.2 ▸ h.1).1)
      have h1R : ¬ (v = t ∧ u = s) := fun h ↦ hus h.2
      have h2R : ¬ (v ∈ T.val ∩ S.val ∧ u = v) := fun h ↦ ht_mem.2 (hvt ▸ h.1.2)
      rw [downStepPairWeight_eq_zero h1L h2L, downStepPairWeight_eq_zero h1R h2R]
    · have hv_inter : v ∈ T.val ∩ S.val := ⟨hv, by_contra fun hvS ↦
        hvt (Set.mem_singleton_iff.mp (ht ▸ ⟨hv, hvS⟩))⟩
      have h1L : ¬ (u = s ∧ v = t) := fun h ↦ hus h.1
      have h1R : ¬ (v = t ∧ u = s) := fun h ↦ hvt h.1
      by_cases hvu : v = u
      · by_cases huJ : u ∈ exchangeJ M S T
        · have hvJ : v ∈ exchangeJ M T S := by
            rw [hvu, ← exchangeJ_symm hs ht]; exact huJ
          rw [downStepPairWeight_eq_mid_J h1L ⟨hu_inter, hvu⟩ huJ,
            downStepPairWeight_eq_mid_J h1R ⟨hv_inter, hvu.symm⟩ hvJ,
            hvu, pairCouplingJ_symm]
        · have hvJ : v ∉ exchangeJ M T S := by
            rw [hvu, ← exchangeJ_symm hs ht]; exact huJ
          rw [downStepPairWeight_eq_mid_notJ h1L ⟨hu_inter, hvu⟩ huJ,
            downStepPairWeight_eq_mid_notJ h1R ⟨hv_inter, hvu.symm⟩ hvJ]
          have hs_notMem : s ∉ M.upNeighbors T.val u := fun hsN ↦
            huJ ((exchangeJ_symm hs ht).symm ▸
              (mem_exchangeJ_of_sdiff hs).mpr ⟨hu_inter', hsN⟩)
          rw [hvu, upNeighbors_eq_of_notMem ht hs hu_inter' hs_notMem]
          exact ite_classical_congr eq_comm
      · exact (downStepPairWeight_eq_zero h1L fun h ↦ hvu h.2).trans
          (downStepPairWeight_eq_zero h1R fun h ↦ hvu h.2.symm).symm

private lemma downStepWeight_symm {M : Matroid α} [M.Finite]
    {S T : M.BasisSet} {s t : α} (hs : S.val \ T.val = {s}) (ht : T.val \ S.val = {t})
    (S' T' : M.BasisSet) :
    downStepWeight M S T S' T' = downStepWeight M T S T' S' := by
  rw [downStepWeight_eq_sum_of_sdiff hs ht, downStepWeight_eq_sum_of_sdiff ht hs]
  rw [Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun u hu ↦
    Finset.sum_congr rfl fun x _ ↦ ?_
  have hand : (insert x (S.val \ {u}) = S'.val ∧ insert y (T.val \ {v}) = T'.val) ↔
      (insert y (T.val \ {v}) = T'.val ∧ insert x (S.val \ {u}) = S'.val) := and_comm
  by_cases hc : insert x (S.val \ {u}) = S'.val ∧ insert y (T.val \ {v}) = T'.val
  · rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ (h hc).elim,
      (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ (h (hand.mp hc)).elim,
      downStepPairWeight_symm hs ht (S.mem_toFinset.mp hu) (T.mem_toFinset.mp hv)]
  · rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ (hc h).elim,
      (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ (hc (hand.mpr h)).elim]

private lemma downStepWeight_sum_snd {M : Matroid α} [M.Finite]
    (hrk : 0 < M.rank) {S T : M.BasisSet} {s t : α}
    (hs : S.val \ T.val = {s}) (ht : T.val \ S.val = {t}) (S' : M.BasisSet) :
    ∑ T' : M.BasisSet, downStepWeight M S T S' T' =
      (M.basisExchangeWalk hrk S {S'}).toReal := by
  classical
  have hs_mem : s ∈ S.val \ T.val := hs ▸ Set.mem_singleton s
  have ht_mem : t ∈ T.val \ S.val := ht ▸ Set.mem_singleton t
  have htT_fin : t ∈ T.toFinset := T.mem_toFinset.mpr ht_mem.1
  have hst : S.val \ {s} = T.val \ {t} := basisExchangeGraph_sdiff_eq_of_adj hs ht
  simp_rw [downStepWeight_eq_sum_of_sdiff hs ht]
  rw [Finset.sum_comm]
  have h1 : ∀ u ∈ S.toFinset,
      (∑ T' : M.BasisSet, ∑ x ∈ M.upNeighborsFinset S.val u, ∑ v ∈ T.toFinset,
        ∑ y ∈ M.upNeighborsFinset T.val v,
          @ite _ (insert x (S.val \ {u}) = S'.val ∧ insert y (T.val \ {v}) = T'.val)
            (Classical.propDecidable _) (downStepPairWeight M S T s t u x v y) 0) =
      ∑ x ∈ M.upNeighborsFinset S.val u,
        ({S'.val} : Set (Set α)).indicator
          (fun _ ↦ ((M.rank : ℝ) * ((M.upNeighbors S.val u).ncard : ℝ))⁻¹)
          (insert x (S.val \ {u})) := by
    intro u hu
    have huS : u ∈ S.val := S.mem_toFinset.mp hu
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.sum_comm]
    have hxN_S : x ∈ M.upNeighbors S.val u := (M.mem_upNeighborsFinset S.val u x).mp hx
    have h2 :
        (∑ v ∈ T.toFinset, ∑ T' : M.BasisSet, ∑ y ∈ M.upNeighborsFinset T.val v,
          @ite _ (insert x (S.val \ {u}) = S'.val ∧ insert y (T.val \ {v}) = T'.val)
            (Classical.propDecidable _) (downStepPairWeight M S T s t u x v y) 0) =
        if insert x (S.val \ {u}) = S'.val then
          ∑ v ∈ T.toFinset, ∑ y ∈ M.upNeighborsFinset T.val v,
            downStepPairWeight M S T s t u x v y
        else 0 := by
      by_cases hxS' : insert x (S.val \ {u}) = S'.val
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hxS').elim]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        let T₀ : M.BasisSet := Matroid.BasisSet.mk (insert y (T.val \ {v}))
          ((Matroid.mem_upNeighbors_iff M T.val v y).mp
            ((M.mem_upNeighborsFinset T.val v y).mp hy))
        have hT₀_val : T₀.val = insert y (T.val \ {v}) := Matroid.BasisSet.val_mk _ _
        have hiff : ∀ T' : M.BasisSet, insert y (T.val \ {v}) = T'.val ↔ T' = T₀ := fun T' ↦
          ⟨fun h ↦ Matroid.BasisSet.ext (h.symm.trans hT₀_val.symm), fun h ↦ h ▸ hT₀_val.symm⟩
        have hr : (∑ T' : M.BasisSet,
            @ite _ (insert x (S.val \ {u}) = S'.val ∧ insert y (T.val \ {v}) = T'.val)
              (Classical.propDecidable _) (downStepPairWeight M S T s t u x v y) 0) =
            ∑ T' : M.BasisSet,
              if T' = T₀ then downStepPairWeight M S T s t u x v y else 0 :=
          Finset.sum_congr rfl fun T' _ ↦ ite_classical_congr
            ⟨fun h ↦ (hiff T').mp h.2, fun h ↦ ⟨hxS', (hiff T').mpr h⟩⟩
        rw [hr, Finset.sum_ite_eq' Finset.univ T₀,
          ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ T₀)).elim]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hxS' h).elim]
        refine Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun T' _ ↦
          Finset.sum_eq_zero fun y _ ↦ ?_
        exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr
          fun h ↦ (hxS' h.1).elim
    rw [h2]
    by_cases hxS' : insert x (S.val \ {u}) = S'.val
    · simp only [Set.indicator_apply, Set.mem_singleton_iff, hxS', ↓reduceIte]
      by_cases hus : u = s
      · have hsum_v : (∑ v ∈ T.toFinset, ∑ y ∈ M.upNeighborsFinset T.val v,
            downStepPairWeight M S T s t u x v y) =
            ∑ v ∈ T.toFinset,
              if v = t then ((M.rank : ℝ) * ((M.upNeighbors S.val u).ncard : ℝ))⁻¹ else 0 := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases hvt : v = t
          · rw [ite_eq_left_iff.mpr fun h ↦ (h hvt).elim]
            have hr : (∑ y ∈ M.upNeighborsFinset T.val v, downStepPairWeight M S T s t u x v y) =
                ∑ y ∈ M.upNeighborsFinset T.val v,
                  if y = x then
                    ((M.rank : ℝ) * ((M.upNeighbors S.val u).ncard : ℝ))⁻¹
                  else 0 := Finset.sum_congr rfl fun y _ ↦ by
              rw [downStepPairWeight_eq_left ⟨hus, hvt⟩, hus]
              exact ite_classical_congr eq_comm
            have hxN : x ∈ M.upNeighborsFinset T.val v := by
              rw [M.mem_upNeighborsFinset, Matroid.mem_upNeighbors_iff, hvt, ← hst, ← hus]
              exact (Matroid.mem_upNeighbors_iff M S.val u x).mp hxN_S
            rw [hr, Finset.sum_ite_eq' _ x, ite_eq_left_iff.mpr fun h ↦ (h hxN).elim]
          · rw [ite_eq_right_iff.mpr fun h ↦ (hvt h).elim]
            refine Finset.sum_eq_zero fun y _ ↦ ?_
            exact downStepPairWeight_eq_zero (fun h ↦ hvt h.2)
              (fun h ↦ hs_mem.2 (hus ▸ h.1.2))
        rw [hsum_v, Finset.sum_ite_eq' _ t, ite_eq_left_iff.mpr fun h ↦ (h htT_fin).elim]
      · have hu_inter : u ∈ S.val ∩ T.val := ⟨huS, by_contra fun huT ↦
          hus (Set.mem_singleton_iff.mp (hs ▸ ⟨huS, huT⟩))⟩
        have hsum_v : (∑ v ∈ T.toFinset, ∑ y ∈ M.upNeighborsFinset T.val v,
            downStepPairWeight M S T s t u x v y) =
            ∑ v ∈ T.toFinset,
              if v = u then ((M.rank : ℝ) * ((M.upNeighbors S.val u).ncard : ℝ))⁻¹ else 0 := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases hvu : v = u
          · rw [ite_eq_left_iff.mpr fun h ↦ (h hvu).elim]
            by_cases huJ : u ∈ exchangeJ M S T
            · have hr0 : (∑ y ∈ M.upNeighborsFinset T.val v,
                  downStepPairWeight M S T s t u x v y) =
                  ∑ y ∈ M.upNeighborsFinset T.val u, pairCouplingJ M S T s t u x y := by
                subst hvu; refine Finset.sum_congr rfl fun y _ ↦ ?_
                exact downStepPairWeight_eq_mid_J (fun h ↦ hus h.1) ⟨hu_inter, rfl⟩ huJ
              rw [hr0]; exact pairCouplingJ_sum_y hs ht huJ hxN_S
            · have ht_notMem : t ∉ M.upNeighbors S.val u := fun htN ↦
                huJ ((mem_exchangeJ_of_sdiff ht).mpr ⟨hu_inter, htN⟩)
              have hxN : x ∈ M.upNeighborsFinset T.val u := by
                rw [M.mem_upNeighborsFinset, ← upNeighbors_eq_of_notMem hs ht hu_inter ht_notMem]
                exact hxN_S
              have hr0 : (∑ y ∈ M.upNeighborsFinset T.val v,
                  downStepPairWeight M S T s t u x v y) =
                  ∑ y ∈ M.upNeighborsFinset T.val u,
                    if y = x then ((M.rank : ℝ) * ((M.upNeighbors S.val u).ncard : ℝ))⁻¹
                    else 0 := by
                subst hvu; refine Finset.sum_congr rfl fun y _ ↦ ?_
                rw [downStepPairWeight_eq_mid_notJ (fun h ↦ hus h.1) ⟨hu_inter, rfl⟩ huJ]
                exact ite_classical_congr eq_comm
              rw [hr0, Finset.sum_ite_eq' _ x, ite_eq_left_iff.mpr fun h ↦ (h hxN).elim]
          · rw [ite_eq_right_iff.mpr fun h ↦ (hvu h).elim]
            refine Finset.sum_eq_zero fun y _ ↦ ?_
            exact downStepPairWeight_eq_zero (fun h ↦ hus h.1) (fun h ↦ hvu h.2)
        rw [hsum_v, Finset.sum_ite_eq' _ u,
          ite_eq_left_iff.mpr fun h ↦ (h (T.mem_toFinset.mpr hu_inter.2)).elim]
    · simp only [Set.indicator_apply, Set.mem_singleton_iff, hxS', ↓reduceIte]
  rw [Finset.sum_congr rfl h1, Matroid.basisExchangeWalk_apply_singleton_toReal]

/-- The down-step coupling weight `downStepWeight M S T` is a valid discrete coupling between
the one-step transition laws of `M.basisExchangeWalk hrk` at adjacent bases `S` and `T`. -/
theorem isDiscreteCoupling_downStepWeight {M : Matroid α} [M.Finite]
    (hrk : 0 < M.rank) {S T : M.BasisSet}
    (hadj : (Matroid.BasisSet.basisExchangeGraph M).Adj S T) :
    MeasureTheory.IsDiscreteCoupling
      (fun S' ↦ (M.basisExchangeWalk hrk S {S'}).toReal)
      (fun T' ↦ (M.basisExchangeWalk hrk T {T'}).toReal)
      (downStepWeight M S T) := by
  classical
  obtain ⟨s, t, _, _, _, _, _, hs, ht, _⟩ :=
    Matroid.BasisSet.exists_sdiff_eq_of_basisExchangeGraph_adj hadj
  rw [MeasureTheory.isDiscreteCoupling_iff]
  have hnonneg : ∀ u ∈ S.toFinset, ∀ x ∈ M.upNeighborsFinset S.val u,
      ∀ v ∈ T.toFinset, ∀ y ∈ M.upNeighborsFinset T.val v,
      0 ≤ downStepPairWeight M S T s t u x v y := fun u _ x _ v _ y _ ↦ by
    by_cases h1 : u = s ∧ v = t
    · rw [downStepPairWeight_eq_left h1]; split_ifs <;> positivity
    · by_cases h2 : u ∈ S.val ∩ T.val ∧ v = u
      · by_cases h3 : u ∈ exchangeJ M S T
        · rw [downStepPairWeight_eq_mid_J h1 h2 h3]; exact pairCouplingJ_nonneg ht h3
        · rw [downStepPairWeight_eq_mid_notJ h1 h2 h3]; split_ifs <;> positivity
      · rw [downStepPairWeight_eq_zero h1 h2]
  refine ⟨fun S' T' ↦ ?_, downStepWeight_sum_snd hrk hs ht, fun T' ↦ ?_⟩
  · rw [downStepWeight_eq_sum_of_sdiff hs ht]
    refine Finset.sum_nonneg fun u hu ↦ Finset.sum_nonneg fun x hx ↦
      Finset.sum_nonneg fun v hv ↦ Finset.sum_nonneg fun y hy ↦ ?_
    split_ifs
    · exact hnonneg u hu x hx v hv y hy
    · exact le_rfl
  · simp_rw [downStepWeight_symm hs ht _ T']
    exact downStepWeight_sum_snd hrk ht hs T'

/-- Any pair `(X, Y)` receiving positive weight under `downStepWeight M S T` lies at distance
at most `2` in `basisExchangeGraph M`. -/
theorem dist_le_two_of_downStepWeight_pos {M : Matroid α} [M.Finite]
    {S T X Y : M.BasisSet} (hpos : 0 < downStepWeight M S T X Y) :
    (Matroid.BasisSet.basisExchangeGraph M).dist X Y ≤ 2 := by
  classical
  have hadj : (Matroid.BasisSet.basisExchangeGraph M).Adj S T := by
    by_contra hnot
    have hz : downStepWeight M S T X Y = 0 := by
      rw [downStepWeight_def]
      refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
      refine (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun ⟨hs, _⟩ ↦ ?_
      exact (hnot ((Matroid.BasisSet.basisExchangeGraph_adj_iff M S T).mpr
        (hs ▸ Set.encard_singleton s))).elim
    linarith
  obtain ⟨s, t, _, _, _, _, _, hs, ht, hst⟩ :=
    Matroid.BasisSet.exists_sdiff_eq_of_basisExchangeGraph_adj hadj
  rw [downStepWeight_eq_sum_of_sdiff hs ht] at hpos
  obtain ⟨u, _, hux⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  obtain ⟨x, _, hxv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hux
  obtain ⟨v, _, hvy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxv
  obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hvy
  have hcond : (insert x (S.val \ {u}) = X.val ∧ insert y (T.val \ {v}) = Y.val) ∧
      downStepPairWeight M S T s t u x v y ≠ 0 := by
    by_contra hnot; apply hy; split_ifs with hc
    · exfalso; exact hnot ⟨hc, fun h0 ↦ hy (by simp [hc, h0])⟩
    · rfl
  rcases hcond with ⟨⟨hX, hY⟩, hne⟩
  rw [Matroid.BasisSet.basisExchangeGraph_dist_eq]
  by_cases huv : u = s ∧ v = t
  · have hxy : x = y := by
      by_contra hne_xy; apply hne
      rw [downStepPairWeight_eq_left huv,
        (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ (hne_xy h).elim]
    have hXY : X.val = Y.val := by rw [← hX, ← hY, huv.1, huv.2, hxy, hst]
    rw [hXY, Set.sdiff_self, Set.ncard_empty]; decide
  · have huv2 : u ∈ S.val ∩ T.val ∧ v = u := by
      by_contra hnot; exact hne (downStepPairWeight_eq_zero huv hnot)
    have hsub : X.val \ Y.val ⊆ {s, x} := by
      intro z hz
      rw [Set.mem_sdiff, ← hX, ← hY, huv2.2, Set.mem_insert_iff, Set.mem_sdiff,
        Set.mem_singleton_iff] at hz
      rw [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases hz.1 with rfl | ⟨hzS, hzu⟩
      · exact Or.inr rfl
      · by_cases hzs : z = s
        · exact Or.inl hzs
        · have hzT : z ∈ T.val :=
            by_contra fun hzT_not ↦ hzs (Set.mem_singleton_iff.mp (hs ▸ ⟨hzS, hzT_not⟩))
          exact (hz.2 (Set.mem_insert_of_mem y ⟨hzT, hzu⟩)).elim
    exact (Set.ncard_le_ncard hsub ((Set.finite_singleton x).insert s)).trans
      (Set.ncard_insert_le s {x} |>.trans (by simp))

end DownStepCoupling

end Papers.arxiv_2509_18510
