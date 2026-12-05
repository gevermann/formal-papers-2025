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

public import Papers.arxiv_2509_18510.DownStepCoupling

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Down-Step Coupling Expected Distance Bounds

This module establishes the expected graph-distance bounds for the down-step coupling
`downStepWeight` of Section 3 of Isabel Detherage, *"Curvature of basis exchange walks"*
(`arXiv:2509.18510`) under standard Lean axioms:
1. One-step and two-step basis exchange graph distance bounds `dist_insert_sdiff_self_eq_one` and
   `dist_insert_sdiff_le_two`.
2. The Case-2 `pairCouplingJ` expected distance bound `pairCouplingJ_mul_dist_sum_le`.
3. The total down-step coupling expected distance bound `sum_downStepWeight_mul_dist_le`.

## Source correspondence

In `arXiv:2509.18510`, Section 3.2:
- Case-1 and Case-2 expected distance estimates in the proof of Theorem 3.1
  and Corollary 3.2: `dist_insert_sdiff_self_eq_one`, `dist_insert_sdiff_le_two`,
  `pairCouplingJ_mul_dist_sum_le`, `sum_downStepWeight_mul_dist_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_18510

open MeasureTheory Set
open scoped BigOperators

section DownStepDistance

variable {α : Type*}

/-- Inserting the same element `x` into `S \ {u}` and `T \ {u}` for adjacent bases `S \ T = {s}`,
`T \ S = {t}` and common `u ∈ S ∩ T` yields bases at exchange-graph distance `1`. -/
theorem dist_insert_sdiff_self_eq_one {M : Matroid α} [M.RankFinite]
    {S T : M.BasisSet} {s t u x : α}
    (hsS : s ∈ S.val) (hsT : s ∉ T.val) (hst : S.val \ {s} = T.val \ {t})
    (hu : u ∈ S.val ∩ T.val) (hxS : x ∈ M.upNeighbors S.val u)
    (hxT : x ∈ M.upNeighbors T.val u) :
    (Matroid.BasisSet.basisExchangeGraph M).dist
      (Matroid.BasisSet.mk (insert x (S.val \ {u}))
        ((Matroid.mem_upNeighbors_iff M S.val u x).mp hxS))
      (Matroid.BasisSet.mk (insert x (T.val \ {u}))
        ((Matroid.mem_upNeighbors_iff M T.val u x).mp hxT)) =
      1 := by
  rw [Matroid.BasisSet.basisExchangeGraph_dist_eq, Matroid.BasisSet.val_mk,
    Matroid.BasisSet.val_mk]
  have hus : u ≠ s := fun h ↦ hsT (h ▸ hu.2)
  have hx_not_S : x ∉ S.val \ {u} :=
    Set.disjoint_left.mp (Matroid.disjoint_upNeighbors_sdiff S.isBase hu.1) hxS
  have hs_not_x : s ≠ x := fun h ↦ hx_not_S (h ▸ ⟨hsS, hus.symm⟩)
  have hsdiff : insert x (S.val \ {u}) \ insert x (T.val \ {u}) = {s} := by
    ext z
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hz1, hz2⟩ ↦ ?_, ?_⟩
    · rcases hz1 with rfl | ⟨hzS, hzu⟩
      · exact (hz2 (Or.inl rfl)).elim
      · by_contra hzs
        have hz_mem : z ∈ S.val \ {s} := ⟨hzS, hzs⟩
        rw [hst] at hz_mem
        exact hz2 (Or.inr ⟨hz_mem.1, hzu⟩)
    · rintro rfl
      exact ⟨Or.inr ⟨hsS, hus.symm⟩, fun h ↦ h.elim hs_not_x fun h' ↦ hsT h'.1⟩
  rw [hsdiff, Set.ncard_singleton]

/-- Inserting `x ∈ N(S - u)` and `y ∈ N(T - u)` for adjacent bases with `S \ {s} = T \ {t}`
yields bases at exchange-graph distance at most `2`. -/
theorem dist_insert_sdiff_le_two {M : Matroid α} [M.RankFinite]
    {S T : M.BasisSet} {s t u x y : α}
    (hst : S.val \ {s} = T.val \ {t})
    (hxS : x ∈ M.upNeighbors S.val u) (hyT : y ∈ M.upNeighbors T.val u) :
    (Matroid.BasisSet.basisExchangeGraph M).dist
      (Matroid.BasisSet.mk (insert x (S.val \ {u}))
        ((Matroid.mem_upNeighbors_iff M S.val u x).mp hxS))
      (Matroid.BasisSet.mk (insert y (T.val \ {u}))
        ((Matroid.mem_upNeighbors_iff M T.val u y).mp hyT)) ≤
      2 := by
  rw [Matroid.BasisSet.basisExchangeGraph_dist_eq, Matroid.BasisSet.val_mk,
    Matroid.BasisSet.val_mk]
  have hsub : insert x (S.val \ {u}) \ insert y (T.val \ {u}) ⊆ {s, x} := by
    intro z hz
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
    rcases hz.1 with rfl | ⟨hzS, hzu⟩
    · exact Or.inr rfl
    · by_cases hzs : z = s
      · exact Or.inl hzs
      · exfalso
        have hz_mem : z ∈ S.val \ {s} := ⟨hzS, hzs⟩
        rw [hst] at hz_mem
        exact hz.2 (Or.inr ⟨hz_mem.1, hzu⟩)
  exact (Set.ncard_le_ncard hsub ((Set.finite_singleton x).insert s)).trans
    (Set.ncard_insert_le s {x} |>.trans (by simp))

/-- Expected graph distance under `pairCouplingJ` for a Case-2 shared element `u ∈ exchangeJ M S T`.
-/
theorem pairCouplingJ_mul_dist_sum_le {M : Matroid α} [M.Finite]
    {S T : M.BasisSet} {s t u : α}
    (hs : S.val \ T.val = {s}) (ht : T.val \ S.val = {t})
    (hu : u ∈ exchangeJ M S T) :
    ∑ x ∈ (M.upNeighborsFinset S.val u).attach,
      ∑ y ∈ (M.upNeighborsFinset T.val u).attach,
        pairCouplingJ M S T s t u x.1 y.1 *
          ((Matroid.BasisSet.basisExchangeGraph M).dist
            (Matroid.BasisSet.mk (insert x.1 (S.val \ {u}))
              ((Matroid.mem_upNeighbors_iff M S.val u x.1).mp
                ((M.mem_upNeighborsFinset S.val u x.1).mp x.2)))
            (Matroid.BasisSet.mk (insert y.1 (T.val \ {u}))
              ((Matroid.mem_upNeighbors_iff M T.val u y.1).mp
                ((M.mem_upNeighborsFinset T.val u y.1).mp y.2))) : ℝ) ≤
      (M.rank : ℝ)⁻¹ * (2 - (2 + ((M.upNeighbors S.val u ∩
        M.upNeighbors T.val u).ncard : ℝ)) /
        max ((M.upNeighbors S.val u).ncard : ℝ)
          ((M.upNeighbors T.val u).ncard : ℝ)) := by
  classical
  have hs_mem : s ∈ S.val \ T.val := hs ▸ Set.mem_singleton s
  have ht_mem : t ∈ T.val \ S.val := ht ▸ Set.mem_singleton t
  have hst : S.val \ {s} = T.val \ {t} := basisExchangeGraph_sdiff_eq_of_adj hs ht
  obtain ⟨hu_inter, htN⟩ := (mem_exchangeJ_of_sdiff ht).mp hu
  obtain ⟨hs_NT, hs_not_Iu⟩ := pairCouplingJ_symm_mem hs ht hu
  have ht_not_Iu := pairCouplingJ_inter_notMem_right ht_mem.1 ht_mem.2 hu_inter
  set N_S := M.upNeighbors S.val u
  set N_T := M.upNeighbors T.val u
  set F_S := M.upNeighborsFinset S.val u
  set F_T := M.upNeighborsFinset T.val u
  set Iu := N_S ∩ N_T
  have hIu_fin : Iu.Finite := (M.finite_upNeighbors S.val u).inter_of_left _
  set FIu := hIu_fin.toFinset
  set a : ℝ := (N_S.ncard : ℝ)
  set b : ℝ := (N_T.ncard : ℝ)
  set m : ℝ := max a b
  set remMass : ℝ := 1 - (1 + (Iu.ncard : ℝ)) / m
  have ha_pos : 0 < a := Nat.cast_pos.mpr (Matroid.ncard_upNeighbors_pos S.isBase hu_inter.1)
  have hb_pos : 0 < b := Nat.cast_pos.mpr (Matroid.ncard_upNeighbors_pos T.isBase hu_inter.2)
  have hm_pos : 0 < m := lt_of_lt_of_le ha_pos (le_max_left a b)
  have hFIu_card : (FIu.card : ℝ) = (Iu.ncard : ℝ) := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hterm : ∀ x (hx : x ∈ N_S) y (hy : y ∈ N_T),
      pairCouplingJ M S T s t u x y *
        ((Matroid.BasisSet.basisExchangeGraph M).dist
          (Matroid.BasisSet.mk (insert x (S.val \ {u}))
            ((Matroid.mem_upNeighbors_iff M S.val u x).mp hx))
          (Matroid.BasisSet.mk (insert y (T.val \ {u}))
            ((Matroid.mem_upNeighbors_iff M T.val u y).mp hy)) : ℝ) ≤
      (M.rank : ℝ)⁻¹ * ((@ite _ (x = y ∧ x ∈ Iu) (Classical.propDecidable _) m⁻¹ 0) +
        2 * (@ite _ (remMass = 0) (Classical.propDecidable _) 0
          ((a⁻¹ - @ite _ (x = t ∨ x ∈ Iu) (Classical.propDecidable _) m⁻¹ 0) *
           (b⁻¹ - @ite _ (y = s ∨ y ∈ Iu) (Classical.propDecidable _) m⁻¹ 0) / remMass))) := by
    intro x hx y hy
    set remRow : ℝ := a⁻¹ - @ite _ (x = t ∨ x ∈ Iu) (Classical.propDecidable _) m⁻¹ 0
    set remCol : ℝ := b⁻¹ - @ite _ (y = s ∨ y ∈ Iu) (Classical.propDecidable _) m⁻¹ 0
    set remTerm : ℝ :=
      @ite _ (remMass = 0) (Classical.propDecidable _) 0 (remRow * remCol / remMass)
    have hrem_nn : 0 ≤ remTerm := by
      have hrm : 0 ≤ remMass := by
        rw [sub_nonneg, div_le_one hm_pos]
        exact pairCouplingJ_one_add_ncard_le ht_mem.1 ht_mem.2 ht hu
      have hrr : 0 ≤ remRow := by
        dsimp only [remRow]; split_ifs
        · exact sub_nonneg.mpr (inv_anti₀ ha_pos (le_max_left a b))
        · rw [sub_zero]; exact inv_nonneg.mpr ha_pos.le
      have hrc : 0 ≤ remCol := by
        dsimp only [remCol]; split_ifs
        · exact sub_nonneg.mpr (inv_anti₀ hb_pos (le_max_right a b))
        · rw [sub_zero]; exact inv_nonneg.mpr hb_pos.le
      dsimp only [remTerm]; split_ifs
      · exact le_rfl
      · positivity
    have hdist2 : ((Matroid.BasisSet.basisExchangeGraph M).dist
        (Matroid.BasisSet.mk (insert x (S.val \ {u}))
          ((Matroid.mem_upNeighbors_iff M S.val u x).mp hx))
        (Matroid.BasisSet.mk (insert y (T.val \ {u}))
          ((Matroid.mem_upNeighbors_iff M T.val u y).mp hy)) : ℝ) ≤ 2 := by
      exact_mod_cast dist_insert_sdiff_le_two hst hx hy
    by_cases hts_xy : x = t ∧ y = s
    · rcases hts_xy with ⟨rfl, rfl⟩
      have hdist0 : (Matroid.BasisSet.basisExchangeGraph M).dist
          (Matroid.BasisSet.mk (insert x (S.val \ {u}))
            ((Matroid.mem_upNeighbors_iff M S.val u x).mp hx))
          (Matroid.BasisSet.mk (insert y (T.val \ {u}))
            ((Matroid.mem_upNeighbors_iff M T.val u y).mp hy)) = 0 := by
        rw [Matroid.BasisSet.basisExchangeGraph_dist_eq, Matroid.BasisSet.val_mk,
          Matroid.BasisSet.val_mk, insert_sdiff_singleton_swap_eq hs ht hu_inter,
          Set.sdiff_self, Set.ncard_empty]
      rw [hdist0, Nat.cast_zero, mul_zero]
      have h2 : 0 ≤ (@ite _ (x = y ∧ x ∈ Iu) (Classical.propDecidable _) m⁻¹ 0) +
          2 * remTerm := by
        have : 0 ≤ @ite _ (x = y ∧ x ∈ Iu) (Classical.propDecidable _) m⁻¹ 0 := by
          split_ifs <;> positivity
        linarith
      exact mul_nonneg (by positivity) h2
    · by_cases hxyI : x = y ∧ x ∈ Iu
      · rcases hxyI with ⟨rfl, hxI⟩
        have hdist1 : ((Matroid.BasisSet.basisExchangeGraph M).dist
            (Matroid.BasisSet.mk (insert x (S.val \ {u}))
              ((Matroid.mem_upNeighbors_iff M S.val u x).mp hx))
            (Matroid.BasisSet.mk (insert x (T.val \ {u}))
              ((Matroid.mem_upNeighbors_iff M T.val u x).mp hy)) : ℝ) = 1 := by
          exact_mod_cast dist_insert_sdiff_self_eq_one hs_mem.1 hs_mem.2 hst hu_inter hx hy
        rw [hdist1, mul_one]
        have hpc : pairCouplingJ M S T s t u x x = (M.rank : ℝ)⁻¹ * (m⁻¹ + remTerm) := by
          rw [pairCouplingJ_def]
          dsimp only
          rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr
              fun h ↦ (hts_xy h).elim,
            (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr
              fun h ↦ (h ⟨rfl, hxI⟩).elim,
            zero_add]
        rw [hpc, (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr
          fun h ↦ (h ⟨rfl, hxI⟩).elim]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith [inv_nonneg.mpr hm_pos.le]
      · have hpc : pairCouplingJ M S T s t u x y = (M.rank : ℝ)⁻¹ * remTerm := by
          rw [pairCouplingJ_def]
          dsimp only
          rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr
              fun h ↦ (hts_xy h).elim,
            (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr
              fun h ↦ (hxyI h).elim,
            zero_add, zero_add]
        rw [hpc, (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr
          fun h ↦ (hxyI h).elim,
          zero_add, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [mul_comm 2]
        exact mul_le_mul_of_nonneg_left hdist2 hrem_nn
  refine (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
    hterm x.1 ((M.mem_upNeighborsFinset S.val u x.1).mp x.2)
      y.1 ((M.mem_upNeighborsFinset T.val u y.1).mp y.2)).trans_eq ?_
  rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_attach F_T (fun y ↦
      (M.rank : ℝ)⁻¹ * ((@ite _ (x.1 = y ∧ x.1 ∈ Iu) (Classical.propDecidable _) m⁻¹ 0) +
        2 * (@ite _ (remMass = 0) (Classical.propDecidable _) 0
          ((a⁻¹ - @ite _ (x.1 = t ∨ x.1 ∈ Iu) (Classical.propDecidable _) m⁻¹ 0) *
           (b⁻¹ - @ite _ (y = s ∨ y ∈ Iu) (Classical.propDecidable _) m⁻¹ 0) / remMass)))),
    Finset.sum_attach F_S (fun x ↦ ∑ y ∈ F_T,
      (M.rank : ℝ)⁻¹ * ((@ite _ (x = y ∧ x ∈ Iu) (Classical.propDecidable _) m⁻¹ 0) +
        2 * (@ite _ (remMass = 0) (Classical.propDecidable _) 0
          ((a⁻¹ - @ite _ (x = t ∨ x ∈ Iu) (Classical.propDecidable _) m⁻¹ 0) *
           (b⁻¹ - @ite _ (y = s ∨ y ∈ Iu) (Classical.propDecidable _) m⁻¹ 0) / remMass))))]
  simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdiag :
      (∑ x ∈ F_S, ∑ y ∈ F_T, @ite _ (x = y ∧ x ∈ Iu) (Classical.propDecidable _) m⁻¹ 0) =
        (Iu.ncard : ℝ) / m := by
    have h1 : ∀ x ∈ F_S,
        (∑ y ∈ F_T, @ite _ (x = y ∧ x ∈ Iu) (Classical.propDecidable _) m⁻¹ 0) =
          if x ∈ FIu then m⁻¹ else 0 := fun x _ ↦ by
      by_cases hxI : x ∈ Iu
      · have hxT : x ∈ F_T := (M.mem_upNeighborsFinset T.val u x).mpr hxI.2
        have hxFI : x ∈ FIu := (Set.Finite.mem_toFinset hIu_fin).mpr hxI
        have hr : (∑ y ∈ F_T, @ite _ (x = y ∧ x ∈ Iu) (Classical.propDecidable _) m⁻¹ 0) =
            ∑ y ∈ F_T, if y = x then m⁻¹ else 0 :=
          Finset.sum_congr rfl fun y _ ↦ by
            by_cases hyx : y = x
            · rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr
                  fun h ↦ (h ⟨hyx.symm, hxI⟩).elim,
                ite_eq_left_iff.mpr fun h ↦ (h hyx).elim]
            · rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr
                  fun h ↦ (hyx h.1.symm).elim,
                ite_eq_right_iff.mpr fun h ↦ (hyx h).elim]
        rw [hr, Finset.sum_ite_eq' F_T x, ite_eq_left_iff.mpr fun h ↦ (h hxT).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hxFI).elim]
      · have hxFI : x ∉ FIu := (Set.Finite.mem_toFinset hIu_fin).not.mpr hxI
        rw [Finset.sum_eq_zero fun y _ ↦
            (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr
              fun h ↦ (hxI h.2).elim,
          ite_eq_right_iff.mpr fun h ↦ (hxFI h).elim]
    have hsub : FIu ⊆ F_S := fun x hx ↦
      (M.mem_upNeighborsFinset S.val u x).mpr ((Set.Finite.mem_toFinset hIu_fin).mp hx).1
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hsub, Finset.sum_const, nsmul_eq_mul, hFIu_card, div_eq_mul_inv]
  have hrem_sum :
      (∑ x ∈ F_S, ∑ y ∈ F_T, @ite _ (remMass = 0) (Classical.propDecidable _) 0
        ((a⁻¹ - @ite _ (x = t ∨ x ∈ Iu) (Classical.propDecidable _) m⁻¹ 0) *
         (b⁻¹ - @ite _ (y = s ∨ y ∈ Iu) (Classical.propDecidable _) m⁻¹ 0) / remMass)) =
        remMass := by
    by_cases hrm : remMass = 0
    · rw [Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦
        (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ (h hrm).elim, hrm]
    · simp_rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ (hrm h).elim]
      have hcol : ∑ y ∈ F_T,
          (b⁻¹ - @ite _ (y = s ∨ y ∈ Iu) (Classical.propDecidable _) m⁻¹ 0) = remMass := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, M.card_upNeighborsFinset, nsmul_eq_mul,
          mul_inv_cancel₀ hb_pos.ne']
        have hsub : insert s FIu ⊆ F_T := fun y hy ↦ by
          rw [Finset.mem_insert, Set.Finite.mem_toFinset] at hy
          rw [M.mem_upNeighborsFinset]
          exact hy.elim (fun h ↦ h ▸ hs_NT) fun h ↦ h.2
        have hr : (∑ y ∈ F_T, @ite _ (y = s ∨ y ∈ Iu) (Classical.propDecidable _) m⁻¹ 0) =
            ∑ y ∈ F_T, if y ∈ insert s FIu then m⁻¹ else 0 :=
          Finset.sum_congr rfl fun y _ ↦ by
            have hiff : (y = s ∨ y ∈ Iu) ↔ y ∈ insert s FIu := by
              simp only [Finset.mem_insert, Set.Finite.mem_toFinset, FIu]
            by_cases hy : y = s ∨ y ∈ Iu
            · rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr
                  fun h ↦ (h hy).elim,
                ite_eq_left_iff.mpr fun h ↦ (h (hiff.mp hy)).elim]
            · rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr
                  fun h ↦ (hy h).elim,
                ite_eq_right_iff.mpr fun h ↦ (hy (hiff.mpr h)).elim]
        rw [hr, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
          Finset.sum_const, Finset.card_insert_of_notMem
            ((Set.Finite.mem_toFinset hIu_fin).not.mpr hs_not_Iu), nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one, hFIu_card]
        dsimp only [remMass]; ring
      have hrow : ∑ x ∈ F_S,
          (a⁻¹ - @ite _ (x = t ∨ x ∈ Iu) (Classical.propDecidable _) m⁻¹ 0) = remMass := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, M.card_upNeighborsFinset, nsmul_eq_mul,
          mul_inv_cancel₀ ha_pos.ne']
        have hsub : insert t FIu ⊆ F_S := fun x hx ↦ by
          rw [Finset.mem_insert, Set.Finite.mem_toFinset] at hx
          rw [M.mem_upNeighborsFinset]
          exact hx.elim (fun h ↦ h ▸ htN) fun h ↦ h.1
        have hr : (∑ x ∈ F_S, @ite _ (x = t ∨ x ∈ Iu) (Classical.propDecidable _) m⁻¹ 0) =
            ∑ x ∈ F_S, if x ∈ insert t FIu then m⁻¹ else 0 :=
          Finset.sum_congr rfl fun x _ ↦ by
            have hiff : (x = t ∨ x ∈ Iu) ↔ x ∈ insert t FIu := by
              simp only [Finset.mem_insert, Set.Finite.mem_toFinset, FIu]
            by_cases hx : x = t ∨ x ∈ Iu
            · rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr
                  fun h ↦ (h hx).elim,
                ite_eq_left_iff.mpr fun h ↦ (h (hiff.mp hx)).elim]
            · rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr
                  fun h ↦ (hx h).elim,
                ite_eq_right_iff.mpr fun h ↦ (hx (hiff.mpr h)).elim]
        rw [hr, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
          Finset.sum_const, Finset.card_insert_of_notMem
            ((Set.Finite.mem_toFinset hIu_fin).not.mpr ht_not_Iu), nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one, hFIu_card]
        dsimp only [remMass]; ring
      have hinner_eq : ∀ x ∈ F_S,
          (∑ y ∈ F_T, (a⁻¹ - @ite _ (x = t ∨ x ∈ Iu) (Classical.propDecidable _) m⁻¹ 0) *
            (b⁻¹ - @ite _ (y = s ∨ y ∈ Iu) (Classical.propDecidable _) m⁻¹ 0) / remMass) =
          a⁻¹ - @ite _ (x = t ∨ x ∈ Iu) (Classical.propDecidable _) m⁻¹ 0 := fun x _ ↦ by
        rw [← Finset.sum_div, ← Finset.mul_sum, hcol, mul_div_cancel_right₀ _ hrm]
      rw [Finset.sum_congr rfl hinner_eq, hrow]
  rw [hdiag, hrem_sum]
  congr 1; dsimp only [remMass]; ring

/-- Total expected graph-distance upper bound for the down-step coupling `downStepWeight` at
adjacent bases `S \ T = {s}`, `T \ S = {t}`. -/
theorem sum_downStepWeight_mul_dist_le {M : Matroid α} [M.Finite]
    (hrk : 0 < M.rank) {S T : M.BasisSet} {s t : α}
    (hs : S.val \ T.val = {s}) (ht : T.val \ S.val = {t}) :
    ∑ S' : M.BasisSet, ∑ T' : M.BasisSet,
      downStepWeight M S T S' T' * ((Matroid.BasisSet.basisExchangeGraph M).dist S' T' : ℝ) ≤
      1 - 1 / (M.rank : ℝ) + ((exchangeJ M S T).ncard : ℝ) / (M.rank : ℝ) -
        (1 / (M.rank : ℝ)) * ∑ u ∈ exchangeJFinset M S T,
          (2 + ((M.upNeighbors S.val u ∩ M.upNeighbors T.val u).ncard : ℝ)) /
            max ((M.upNeighbors S.val u).ncard : ℝ)
              ((M.upNeighbors T.val u).ncard : ℝ) := by
  classical
  have hs_mem : s ∈ S.val \ T.val := hs ▸ Set.mem_singleton s
  have hst : S.val \ {s} = T.val \ {t} := basisExchangeGraph_sdiff_eq_of_adj hs ht
  simp_rw [downStepWeight_eq_sum_of_sdiff hs ht, Finset.sum_mul]
  let mkS (u : α) (x : ↥(M.upNeighborsFinset S.val u)) : M.BasisSet :=
    Matroid.BasisSet.mk (insert x.1 (S.val \ {u}))
      ((Matroid.mem_upNeighbors_iff M S.val u x.1).mp
        ((M.mem_upNeighborsFinset S.val u x.1).mp x.2))
  let mkT (v : α) (y : ↥(M.upNeighborsFinset T.val v)) : M.BasisSet :=
    Matroid.BasisSet.mk (insert y.1 (T.val \ {v}))
      ((Matroid.mem_upNeighbors_iff M T.val v y.1).mp
        ((M.mem_upNeighborsFinset T.val v y.1).mp y.2))
  have hswap1 :
      (∑ S' : M.BasisSet, ∑ T' : M.BasisSet,
        ∑ u ∈ S.toFinset, ∑ x ∈ M.upNeighborsFinset S.val u,
          ∑ v ∈ T.toFinset, ∑ y ∈ M.upNeighborsFinset T.val v,
            (@ite _ (insert x (S.val \ {u}) = S'.val ∧ insert y (T.val \ {v}) = T'.val)
              (Classical.propDecidable _) (downStepPairWeight M S T s t u x v y) 0) *
              ((Matroid.BasisSet.basisExchangeGraph M).dist S' T' : ℝ)) =
      ∑ u ∈ S.toFinset, ∑ x ∈ M.upNeighborsFinset S.val u,
        ∑ v ∈ T.toFinset, ∑ y ∈ M.upNeighborsFinset T.val v,
          ∑ S' : M.BasisSet, ∑ T' : M.BasisSet,
            (@ite _ (insert x (S.val \ {u}) = S'.val ∧ insert y (T.val \ {v}) = T'.val)
              (Classical.propDecidable _) (downStepPairWeight M S T s t u x v y) 0) *
              ((Matroid.BasisSet.basisExchangeGraph M).dist S' T' : ℝ) := by
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  rw [hswap1]
  have hcollapse :
      (∑ u ∈ S.toFinset, ∑ x ∈ M.upNeighborsFinset S.val u,
        ∑ v ∈ T.toFinset, ∑ y ∈ M.upNeighborsFinset T.val v,
          ∑ S' : M.BasisSet, ∑ T' : M.BasisSet,
            (@ite _ (insert x (S.val \ {u}) = S'.val ∧ insert y (T.val \ {v}) = T'.val)
              (Classical.propDecidable _) (downStepPairWeight M S T s t u x v y) 0) *
              ((Matroid.BasisSet.basisExchangeGraph M).dist S' T' : ℝ)) =
      ∑ u ∈ S.toFinset, ∑ x ∈ (M.upNeighborsFinset S.val u).attach,
        ∑ v ∈ T.toFinset, ∑ y ∈ (M.upNeighborsFinset T.val v).attach,
          downStepPairWeight M S T s t u x.1 v y.1 *
            ((Matroid.BasisSet.basisExchangeGraph M).dist (mkS u x) (mkT v y) : ℝ) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_attach (M.upNeighborsFinset S.val u)]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_attach (M.upNeighborsFinset T.val v)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    let S₀ := mkS u x
    let T₀ := mkT v y
    have hS₀_val : S₀.val = insert x.1 (S.val \ {u}) := Matroid.BasisSet.val_mk _ _
    have hT₀_val : T₀.val = insert y.1 (T.val \ {v}) := Matroid.BasisSet.val_mk _ _
    have hiffS : ∀ S' : M.BasisSet, insert x.1 (S.val \ {u}) = S'.val ↔ S' = S₀ := fun S' ↦
      ⟨fun h ↦ Matroid.BasisSet.ext (h.symm.trans hS₀_val.symm), fun h ↦ h ▸ hS₀_val.symm⟩
    have hiffT : ∀ T' : M.BasisSet, insert y.1 (T.val \ {v}) = T'.val ↔ T' = T₀ := fun T' ↦
      ⟨fun h ↦ Matroid.BasisSet.ext (h.symm.trans hT₀_val.symm), fun h ↦ h ▸ hT₀_val.symm⟩
    have h1 : ∀ S' : M.BasisSet,
        (∑ T' : M.BasisSet,
          (@ite _ (insert x.1 (S.val \ {u}) = S'.val ∧ insert y.1 (T.val \ {v}) = T'.val)
            (Classical.propDecidable _) (downStepPairWeight M S T s t u x.1 v y.1) 0) *
            ((Matroid.BasisSet.basisExchangeGraph M).dist S' T' : ℝ)) =
        if S' = S₀ then
          downStepPairWeight M S T s t u x.1 v y.1 *
            ((Matroid.BasisSet.basisExchangeGraph M).dist S₀ T₀ : ℝ)
        else 0 := fun S' ↦ by
      by_cases hS' : S' = S₀
      · subst hS'
        rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, Finset.sum_eq_single T₀]
        · rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr
            fun h ↦ (h ⟨hS₀_val.symm, hT₀_val.symm⟩).elim]
        · intro T' _ hT'
          rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr
              fun h ↦ (hT' ((hiffT T').mp h.2)).elim, zero_mul]
        · intro h; exact (h (Finset.mem_univ T₀)).elim
      · rw [ite_eq_right_iff.mpr fun h ↦ (hS' h).elim]
        refine Finset.sum_eq_zero fun T' _ ↦ ?_
        rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr
          fun h ↦ (hS' ((hiffS S').mp h.1)).elim, zero_mul]
    rw [Finset.sum_congr rfl fun S' _ ↦ h1 S', Finset.sum_eq_single S₀]
    · rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    · intro S' _ hS'; exact ite_eq_right_iff.mpr fun h ↦ (hS' h).elim
    · intro h; exact (h (Finset.mem_univ S₀)).elim
  rw [hcollapse]
  have hu_bound : ∀ u ∈ S.toFinset,
      (∑ x ∈ (M.upNeighborsFinset S.val u).attach,
        ∑ v ∈ T.toFinset, ∑ y ∈ (M.upNeighborsFinset T.val v).attach,
          downStepPairWeight M S T s t u x.1 v y.1 *
            ((Matroid.BasisSet.basisExchangeGraph M).dist (mkS u x) (mkT v y) : ℝ)) ≤
      if u = s then 0
      else if u ∈ exchangeJ M S T then
        (M.rank : ℝ)⁻¹ * (2 - (2 + ((M.upNeighbors S.val u ∩
          M.upNeighbors T.val u).ncard : ℝ)) /
          max ((M.upNeighbors S.val u).ncard : ℝ)
            ((M.upNeighbors T.val u).ncard : ℝ))
      else (M.rank : ℝ)⁻¹ := by
    intro u hu
    have huS : u ∈ S.val := S.mem_toFinset.mp hu
    by_cases hus : u = s
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hus).elim]
      refine Finset.sum_nonpos fun x _ ↦ Finset.sum_nonpos fun v _ ↦
        Finset.sum_nonpos fun y _ ↦ ?_
      by_cases hvt : v = t
      · by_cases hxy : x.1 = y.1
        · have hset : insert x.1 (S.val \ {u}) = insert y.1 (T.val \ {v}) := by
            rw [hxy]; congr 1
            calc S.val \ {u} = S.val \ {s} := by rw [hus]
              _ = T.val \ {t} := hst
              _ = T.val \ {v} := by rw [hvt]
          have hdist0 :
              (Matroid.BasisSet.basisExchangeGraph M).dist (mkS u x) (mkT v y) = 0 := by
            rw [Matroid.BasisSet.basisExchangeGraph_dist_eq]
            dsimp only [mkS, mkT]
            rw [Matroid.BasisSet.val_mk, Matroid.BasisSet.val_mk, hset, Set.sdiff_self,
              Set.ncard_empty]
          rw [hdist0, Nat.cast_zero, mul_zero]
        · rw [downStepPairWeight_eq_left ⟨hus, hvt⟩,
            (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ (hxy h).elim,
            zero_mul]
      · rw [downStepPairWeight_eq_zero (fun h ↦ hvt h.2) (fun h ↦ hs_mem.2 (hus ▸ h.1.2)),
          zero_mul]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hus h).elim]
      have hu_inter : u ∈ S.val ∩ T.val := ⟨huS, by_contra fun huT ↦
        hus (Set.mem_singleton_iff.mp (hs ▸ ⟨huS, huT⟩))⟩
      have hv_collapse : ∀ x ∈ (M.upNeighborsFinset S.val u).attach,
          (∑ v ∈ T.toFinset, ∑ y ∈ (M.upNeighborsFinset T.val v).attach,
            downStepPairWeight M S T s t u x.1 v y.1 *
              ((Matroid.BasisSet.basisExchangeGraph M).dist (mkS u x) (mkT v y) : ℝ)) =
          ∑ y ∈ (M.upNeighborsFinset T.val u).attach,
            downStepPairWeight M S T s t u x.1 u y.1 *
              ((Matroid.BasisSet.basisExchangeGraph M).dist (mkS u x) (mkT u y) : ℝ) := by
        intro x _
        have h1 : ∀ v ∈ T.toFinset,
            (∑ y ∈ (M.upNeighborsFinset T.val v).attach,
              downStepPairWeight M S T s t u x.1 v y.1 *
                ((Matroid.BasisSet.basisExchangeGraph M).dist (mkS u x) (mkT v y) : ℝ)) =
            if v = u then
              ∑ y ∈ (M.upNeighborsFinset T.val v).attach,
                downStepPairWeight M S T s t u x.1 v y.1 *
                  ((Matroid.BasisSet.basisExchangeGraph M).dist (mkS u x) (mkT v y) : ℝ)
            else 0 := fun v _ ↦ by
          by_cases hvu : v = u
          · rw [ite_eq_left_iff.mpr fun h ↦ (h hvu).elim]
          · rw [ite_eq_right_iff.mpr fun h ↦ (hvu h).elim]
            refine Finset.sum_eq_zero fun y _ ↦ ?_
            rw [downStepPairWeight_eq_zero (fun h ↦ hus h.1) (fun h ↦ hvu h.2), zero_mul]
        rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' _ u,
          ite_eq_left_iff.mpr fun h ↦ (h (T.mem_toFinset.mpr hu_inter.2)).elim]
      rw [Finset.sum_congr rfl hv_collapse]
      by_cases huJ : u ∈ exchangeJ M S T
      · rw [ite_eq_left_iff.mpr fun h ↦ (h huJ).elim]
        have hrewrite :
            (∑ x ∈ (M.upNeighborsFinset S.val u).attach,
              ∑ y ∈ (M.upNeighborsFinset T.val u).attach,
                downStepPairWeight M S T s t u x.1 u y.1 *
                  ((Matroid.BasisSet.basisExchangeGraph M).dist (mkS u x) (mkT u y) : ℝ)) =
            ∑ x ∈ (M.upNeighborsFinset S.val u).attach,
              ∑ y ∈ (M.upNeighborsFinset T.val u).attach,
                pairCouplingJ M S T s t u x.1 y.1 *
                  ((Matroid.BasisSet.basisExchangeGraph M).dist (mkS u x) (mkT u y) : ℝ) := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          rw [downStepPairWeight_eq_mid_J (fun h ↦ hus h.1) ⟨hu_inter, rfl⟩ huJ]
        rw [hrewrite]; exact pairCouplingJ_mul_dist_sum_le hs ht huJ
      · rw [ite_eq_right_iff.mpr fun h ↦ (huJ h).elim]
        have ht_notMem : t ∉ M.upNeighbors S.val u := fun htN ↦
          huJ ((mem_exchangeJ_of_sdiff ht).mpr ⟨hu_inter, htN⟩)
        have hN_eq : M.upNeighbors S.val u = M.upNeighbors T.val u :=
          upNeighbors_eq_of_notMem hs ht hu_inter ht_notMem
        have hsum_eq :
            (∑ x ∈ (M.upNeighborsFinset S.val u).attach,
              ∑ y ∈ (M.upNeighborsFinset T.val u).attach,
                downStepPairWeight M S T s t u x.1 u y.1 *
                  ((Matroid.BasisSet.basisExchangeGraph M).dist (mkS u x) (mkT u y) : ℝ)) =
            ∑ _x ∈ M.upNeighborsFinset S.val u,
              ((M.rank : ℝ) * ((M.upNeighbors S.val u).ncard : ℝ))⁻¹ := by
          rw [← Finset.sum_attach (M.upNeighborsFinset S.val u)]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hx' := (M.mem_upNeighborsFinset S.val u x.1).mp x.2
          have h1 :
              (∑ y ∈ (M.upNeighborsFinset T.val u).attach,
                downStepPairWeight M S T s t u x.1 u y.1 *
                  ((Matroid.BasisSet.basisExchangeGraph M).dist (mkS u x) (mkT u y) : ℝ)) =
              ∑ y ∈ (M.upNeighborsFinset T.val u).attach,
                if y.1 = x.1 then ((M.rank : ℝ) * ((M.upNeighbors S.val u).ncard : ℝ))⁻¹
                else 0 := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            have hy' := (M.mem_upNeighborsFinset T.val u y.1).mp y.2
            rw [downStepPairWeight_eq_mid_notJ (fun h ↦ hus h.1) ⟨hu_inter, rfl⟩ huJ]
            by_cases hyx : y.1 = x.1
            · rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr
                  fun h ↦ (h hyx.symm).elim,
                ite_eq_left_iff.mpr fun h ↦ (h hyx).elim]
              have hy'' : x.1 ∈ M.upNeighbors T.val u := hyx ▸ hy'
              have hmk : mkT u y =
                  Matroid.BasisSet.mk (insert x.1 (T.val \ {u}))
                    ((Matroid.mem_upNeighbors_iff M T.val u x.1).mp hy'') :=
                Matroid.BasisSet.ext (by simp [mkT, hyx])
              have hd : ((Matroid.BasisSet.basisExchangeGraph M).dist
                  (mkS u x) (mkT u y) : ℝ) = 1 := by
                rw [hmk]
                exact_mod_cast
                  dist_insert_sdiff_self_eq_one hs_mem.1 hs_mem.2 hst hu_inter hx' hy''
              rw [hd, mul_one]
            · rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr
                  fun h ↦ (hyx h.symm).elim,
                ite_eq_right_iff.mpr fun h ↦ (hyx h).elim, zero_mul]
          have hxT : x.1 ∈ M.upNeighborsFinset T.val u :=
            (M.mem_upNeighborsFinset T.val u x.1).mpr (hN_eq ▸ hx')
          rw [h1, Finset.sum_attach (M.upNeighborsFinset T.val u)
              (fun y ↦ if y = x.1 then ((M.rank : ℝ) * ((M.upNeighbors S.val u).ncard : ℝ))⁻¹
                else 0),
            Finset.sum_ite_eq' _ x.1, ite_eq_left_iff.mpr fun h ↦ (h hxT).elim]
        rw [hsum_eq, Finset.sum_const, M.card_upNeighborsFinset, nsmul_eq_mul, mul_inv,
          mul_left_comm, mul_inv_cancel₀
            (Nat.cast_ne_zero.mpr (Matroid.ncard_upNeighbors_pos S.isBase huS).ne'), mul_one]
  refine (Finset.sum_le_sum hu_bound).trans_eq ?_
  have hS_split : S.toFinset = insert s (S.toFinset ∩ T.toFinset) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_inter, Matroid.BasisSet.mem_toFinset]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx.elim (fun h ↦ h ▸ hs_mem.1) And.left⟩
    by_cases hxs : x = s
    · exact Or.inl hxs
    · exact Or.inr ⟨hx, by_contra fun hxT ↦ hxs (Set.mem_singleton_iff.mp (hs ▸ ⟨hx, hxT⟩))⟩
  have hs_not_inter : s ∉ S.toFinset ∩ T.toFinset := fun h ↦
    hs_mem.2 (T.mem_toFinset.mp (Finset.mem_inter.mp h).2)
  nth_rw 1 [hS_split]
  rw [Finset.sum_insert hs_not_inter, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, zero_add]
  have h_inter_eq :
      (∑ u ∈ S.toFinset ∩ T.toFinset,
        if u = s then (0 : ℝ)
        else if u ∈ exchangeJ M S T then
          (M.rank : ℝ)⁻¹ * (2 - (2 + ((M.upNeighbors S.val u ∩
            M.upNeighbors T.val u).ncard : ℝ)) /
            max ((M.upNeighbors S.val u).ncard : ℝ)
              ((M.upNeighbors T.val u).ncard : ℝ))
        else (M.rank : ℝ)⁻¹) =
      ∑ u ∈ S.toFinset ∩ T.toFinset,
        if u ∈ exchangeJFinset M S T then
          (M.rank : ℝ)⁻¹ * (2 - (2 + ((M.upNeighbors S.val u ∩
            M.upNeighbors T.val u).ncard : ℝ)) /
            max ((M.upNeighbors S.val u).ncard : ℝ)
              ((M.upNeighbors T.val u).ncard : ℝ))
        else (M.rank : ℝ)⁻¹ := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hus : u ≠ s := fun h ↦ hs_not_inter (h ▸ hu)
    rw [ite_eq_right_iff.mpr fun h ↦ (hus h).elim]
    simp only [mem_exchangeJFinset]
  have hsubJ : exchangeJFinset M S T ⊆ S.toFinset ∩ T.toFinset := fun u hu ↦ by
    have hu' := (exchangeJ_subset_inter M S T) (mem_exchangeJFinset.mp hu)
    exact Finset.mem_inter.mpr ⟨S.mem_toFinset.mpr hu'.1, T.mem_toFinset.mpr hu'.2⟩
  have hfilt1 : (S.toFinset ∩ T.toFinset).filter (· ∈ exchangeJFinset M S T) =
      exchangeJFinset M S T := by
    ext u; simp only [Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsubJ h, h⟩⟩
  have hfilt2 : (S.toFinset ∩ T.toFinset).filter (· ∉ exchangeJFinset M S T) =
      (S.toFinset ∩ T.toFinset) \ exchangeJFinset M S T := by
    ext u; simp only [Finset.mem_filter, Finset.mem_sdiff]
  rw [h_inter_eq, Finset.sum_ite, hfilt1, hfilt2, Finset.sum_const, nsmul_eq_mul]
  have hcard_inter : (S.toFinset ∩ T.toFinset).card = M.rank - 1 := by
    have h1 := congrArg Finset.card hS_split
    rw [Finset.card_insert_of_notMem hs_not_inter, S.card_toFinset] at h1
    omega
  have hcard_J_le : (exchangeJFinset M S T).card ≤ M.rank - 1 :=
    hcard_inter ▸ Finset.card_le_card hsubJ
  have hcard_sdiff : (((S.toFinset ∩ T.toFinset) \ exchangeJFinset M S T).card : ℝ) =
      (M.rank : ℝ) - 1 - (exchangeJ M S T).ncard := by
    have hnat : ((S.toFinset ∩ T.toFinset) \ exchangeJFinset M S T).card =
        (M.rank - 1) - (exchangeJFinset M S T).card := by
      rw [Finset.card_sdiff_of_subset hsubJ, hcard_inter]
    rw [hnat, Nat.cast_sub hcard_J_le, Nat.cast_sub hrk, card_exchangeJFinset]
    simp
  rw [hcard_sdiff]
  simp_rw [mul_sub, sub_mul, one_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, card_exchangeJFinset]
  rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hrk.ne')]
  ring

end DownStepDistance

end Papers.arxiv_2509_18510
