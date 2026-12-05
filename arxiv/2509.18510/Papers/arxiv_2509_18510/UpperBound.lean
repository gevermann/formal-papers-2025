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
# Ollivier–Ricci Curvature Upper Bound and Negative Curvature Criterion

This module formalizes under standard Lean axioms the far-neighborhood separation proposition,
the coupling event probability bounds, the adjacent-basis Ollivier–Ricci curvature upper bound,
and the sufficient condition for strictly negative curvature of the matroid basis exchange walk
in Isabel Detherage, *"Curvature of basis exchange walks"* (`arXiv:2509.18510`):

1. Exchange symmetry for `exchangeJ` and ground-disjointness of `exchangeA`
   (`insert_sdiff_eq_of_mem_exchangeJ`, `mem_upNeighbors_of_mem_exchangeJ`,
   `exchangeJ_symm_of_adj`, `isBase_insert_sdiff_of_mem_exchangeA`, `notMem_of_mem_exchangeA`).
2. Far-neighborhood separation (`neighfar_two_le_dist`, `neighfar_two_le_dist_of_adj_T`,
   `neighfar_two_le_dist_of_adj`) showing that for `u ∈ exchangeJ M S T` and
   `a ∈ exchangeA M S T u`, `S - u + a` has basis-exchange distance at least `2` from every basis
   within distance `1` of `T` except `T - u + s`, `T - t + s` (`= S`), and `T - t + a`.
3. Coupling expected-distance and event bounds (`one_sub_diag_add_far_le_expected_dist`,
   `eq_or_mem_of_basisExchangeWalk_both_pos`, `coupling_far_ge_of_isDiscreteCoupling`,
   `coupling_diag_le_of_isDiscreteCoupling`, `coupling_diag_sub_far_le`) and the pairwise and
   global Ollivier–Ricci upper bounds (`pairOllivierRicci_le`, `ollivierRicci_le`,
   `ollivierRicci_le_of_adj`).
4. The negative-curvature criterion (`pairOllivierRicci_lt_zero_of_sum_gt_one`,
   `ollivierRicci_lt_zero_of_sum_gt_one`, `ollivierRicci_lt_zero_of_exists_adj_sum_gt_one`).

## Source correspondence

In `arXiv:2509.18510`, Section 5:
- Proposition 5.2: `neighfar_two_le_dist`,
  `neighfar_two_le_dist_of_adj_T`, `neighfar_two_le_dist_of_adj`.
- Equations and:
  `coupling_far_ge_of_isDiscreteCoupling`, `eq_or_mem_of_basisExchangeWalk_both_pos`,
  `coupling_diag_le_of_isDiscreteCoupling`, `coupling_diag_sub_far_le`.
- Theorem 5.1: `pairOllivierRicci_le`, `ollivierRicci_le`,
  `ollivierRicci_le_of_adj`.
- Corollary 5.3: `pairOllivierRicci_lt_zero_of_sum_gt_one`,
  `ollivierRicci_lt_zero_of_sum_gt_one`, `ollivierRicci_lt_zero_of_exists_adj_sum_gt_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_18510

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

/-! ### 1. Exchange Symmetry and `exchangeA` Properties -/

section ExchangeSymmetry

variable {α : Type*}

private lemma sdiff_singleton_eq_of_sdiff {M : Matroid α} {S T : M.BasisSet} {s t : α}
    (hs : S.val \ T.val = {s}) (ht : T.val \ S.val = {t}) :
    S.val \ {s} = T.val \ {t} := by
  have hs_mem : s ∈ S.val \ T.val := hs ▸ Set.mem_singleton s
  have ht_mem : t ∈ T.val \ S.val := ht ▸ Set.mem_singleton t
  ext z
  simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hzS, hzs⟩ ↦ ⟨by_contra fun hzT ↦ hzs (Set.mem_singleton_iff.mp (hs ▸ ⟨hzS, hzT⟩)),
      fun hzt ↦ ht_mem.2 (hzt ▸ hzS)⟩,
    fun ⟨hzT, hzt⟩ ↦ ⟨by_contra fun hzS ↦ hzt (Set.mem_singleton_iff.mp (ht ▸ ⟨hzT, hzS⟩)),
      fun hzs ↦ hs_mem.2 (hzs ▸ hzT)⟩⟩

private lemma insert_sdiff_singleton_right_eq {M : Matroid α} {S T : M.BasisSet} {s t : α}
    (hs : S.val \ T.val = {s}) (ht : T.val \ S.val = {t}) :
    insert s (T.val \ {t}) = S.val := by
  have hs_mem : s ∈ S.val \ T.val := hs ▸ Set.mem_singleton s
  rw [← sdiff_singleton_eq_of_sdiff hs ht, Set.insert_sdiff_singleton,
    Set.insert_eq_of_mem hs_mem.1]

private lemma insert_sdiff_eq_of_mem_inter {M : Matroid α} {S T : M.BasisSet} {s t u : α}
    (hs : S.val \ T.val = {s}) (ht : T.val \ S.val = {t}) (hu : u ∈ S.val ∩ T.val) :
    insert t (S.val \ {u}) = insert s (T.val \ {u}) := by
  have hs_mem : s ∈ S.val \ T.val := hs ▸ Set.mem_singleton s
  have ht_mem : t ∈ T.val \ S.val := ht ▸ Set.mem_singleton t
  have hus : u ≠ s := fun h ↦ hs_mem.2 (h ▸ hu.2)
  have hut : u ≠ t := fun h ↦ ht_mem.2 (h ▸ hu.1)
  ext z
  simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro (rfl | ⟨hzS, hzu⟩)
    · exact Or.inr ⟨ht_mem.1, hut.symm⟩
    · by_cases hzs : z = s
      · exact Or.inl hzs
      · exact Or.inr ⟨by_contra fun hzT ↦ hzs (Set.mem_singleton_iff.mp (hs ▸ ⟨hzS, hzT⟩)), hzu⟩
  · rintro (rfl | ⟨hzT, hzu⟩)
    · exact Or.inr ⟨hs_mem.1, hus.symm⟩
    · by_cases hzt : z = t
      · exact Or.inl hzt
      · exact Or.inr ⟨by_contra fun hzS ↦ hzt (Set.mem_singleton_iff.mp (ht ▸ ⟨hzT, hzS⟩)), hzu⟩

/-- When `S \ T = {s}`, `T \ S = {t}`, and `u ∈ exchangeJ M S T`, swapping `u` for `t` in `S`
produces the same set as swapping `u` for `s` in `T`. -/
theorem insert_sdiff_eq_of_mem_exchangeJ {M : Matroid α} {S T : M.BasisSet} {s t u : α}
    (hs : S.val \ T.val = {s}) (ht : T.val \ S.val = {t}) (hu : u ∈ exchangeJ M S T) :
    insert t (S.val \ {u}) = insert s (T.val \ {u}) :=
  insert_sdiff_eq_of_mem_inter hs ht (exchangeJ_subset_inter M S T hu)

/-- Exchange symmetry for `exchangeJ`: if `S \ T = {s}`, `T \ S = {t}`, and
`u ∈ exchangeJ M S T`, then `s ∈ M.upNeighbors T.val u`. -/
theorem mem_upNeighbors_of_mem_exchangeJ {M : Matroid α} {S T : M.BasisSet} {s t u : α}
    (hs : S.val \ T.val = {s}) (ht : T.val \ S.val = {t}) (hu : u ∈ exchangeJ M S T) :
    s ∈ M.upNeighbors T.val u := by
  obtain ⟨hu_inter, htN⟩ := (mem_exchangeJ_of_sdiff ht).mp hu
  rw [M.mem_upNeighbors_iff, ← insert_sdiff_eq_of_mem_inter hs ht hu_inter]
  exact (M.mem_upNeighbors_iff S.val u t).mp htN

/-- Symmetry of `exchangeJ` across any edge `S ~ T` of `Matroid.BasisSet.basisExchangeGraph M`. -/
theorem exchangeJ_symm_of_adj {M : Matroid α} {S T : M.BasisSet}
    (hadj : (Matroid.BasisSet.basisExchangeGraph M).Adj S T) :
    exchangeJ M T S = exchangeJ M S T := by
  obtain ⟨s, t, _, _, _, _, _, hs, ht, _⟩ :=
    Matroid.BasisSet.exists_sdiff_eq_of_basisExchangeGraph_adj hadj
  ext u
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · exact (mem_exchangeJ_of_sdiff ht).mpr
      ⟨Set.inter_comm T.val S.val ▸ exchangeJ_subset_inter M T S hu,
        mem_upNeighbors_of_mem_exchangeJ ht hs hu⟩
  · exact (mem_exchangeJ_of_sdiff hs).mpr
      ⟨Set.inter_comm S.val T.val ▸ exchangeJ_subset_inter M S T hu,
        mem_upNeighbors_of_mem_exchangeJ hs ht hu⟩

/-- For every `a ∈ exchangeA M S T u`, `insert a (S.val \ {u})` is a base of `M`. -/
theorem isBase_insert_sdiff_of_mem_exchangeA {M : Matroid α} {S T : M.BasisSet} {u a : α}
    (ha : a ∈ exchangeA M S T u) : M.IsBase (insert a (S.val \ {u})) :=
  (M.mem_upNeighbors_iff S.val u a).mp (mem_exchangeA_iff.mp ha).1

/-- When `T \ S = {t}`, `u ∈ exchangeJ M S T`, and `a ∈ exchangeA M S T u`, the element `a`
belongs to neither `S` nor `T`. -/
theorem notMem_of_mem_exchangeA {M : Matroid α} {S T : M.BasisSet} {t u a : α}
    (ht : T.val \ S.val = {t}) (hu : u ∈ exchangeJ M S T) (ha : a ∈ exchangeA M S T u) :
    a ∉ S.val ∧ a ∉ T.val := by
  obtain ⟨hu_inter, _⟩ := (mem_exchangeJ_of_sdiff ht).mp hu
  obtain ⟨ha_NS, hat, ha_not_NT⟩ := (mem_exchangeA_of_sdiff ht).mp ha
  have hau : a ≠ u := by
    rintro rfl
    exact ha_not_NT (Matroid.mem_upNeighbors_self T.isBase hu_inter.2)
  have haS : a ∉ S.val := fun h ↦
    Set.disjoint_left.mp (Matroid.disjoint_upNeighbors_sdiff S.isBase hu_inter.1) ha_NS ⟨h, hau⟩
  exact ⟨haS, fun h ↦ hat (Set.mem_singleton_iff.mp (ht ▸ ⟨h, haS⟩))⟩

end ExchangeSymmetry

/-! ### 2. Far-Neighborhood Separation (`Proposition 5.2`) -/

section NeighFar

variable {α : Type*}

private lemma two_le_ncard_of_mem {H : Set α} (hH : H.Finite) {x y : α}
    (hx : x ∈ H) (hy : y ∈ H) (hxy : x ≠ y) : 2 ≤ H.ncard := by
  have hsub : ({x, y} : Set α) ⊆ H := Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)
  calc 2 = ({x, y} : Set α).ncard := (Set.ncard_pair hxy).symm
    _ ≤ H.ncard := Set.ncard_le_ncard hsub hH

/-- Far-neighborhood separation: if `S \ T = {s}`, `T \ S = {t}`, `u ∈ exchangeJ M S T`, and
`a ∈ exchangeA M S T u`, then `S - u + a` has basis-exchange graph distance at least `2` from
every basis `B'` within distance `1` of `T` other than `T - u + s`, `T - t + s`, and
`T - t + a`. -/
theorem neighfar_two_le_dist {M : Matroid α} [M.RankFinite] {S T B' : M.BasisSet}
    {s t u a : α} (hs : S.val \ T.val = {s}) (ht : T.val \ S.val = {t})
    (hu : u ∈ exchangeJ M S T) (ha : a ∈ exchangeA M S T u)
    (hd : (Matroid.BasisSet.basisExchangeGraph M).dist T B' ≤ 1)
    (hne_us : B'.val ≠ insert s (T.val \ {u}))
    (hne_ts : B'.val ≠ insert s (T.val \ {t}))
    (hne_ta : B'.val ≠ insert a (T.val \ {t})) :
    2 ≤ (Matroid.BasisSet.basisExchangeGraph M).dist
      (Matroid.BasisSet.mk (insert a (S.val \ {u})) (isBase_insert_sdiff_of_mem_exchangeA ha))
      B' := by
  let Ba : M.BasisSet :=
    Matroid.BasisSet.mk (insert a (S.val \ {u})) (isBase_insert_sdiff_of_mem_exchangeA ha)
  have hBa : Ba.val = insert a (S.val \ {u}) := Matroid.BasisSet.val_mk _ _
  change 2 ≤ (Matroid.BasisSet.basisExchangeGraph M).dist Ba B'
  rw [Matroid.BasisSet.basisExchangeGraph_dist_eq]
  have hfin_left : (Ba.val \ B'.val).Finite := Ba.isBase.finite.sdiff
  have hfin_right : (B'.val \ Ba.val).Finite := B'.isBase.finite.sdiff
  have hs_mem : s ∈ S.val \ T.val := hs ▸ Set.mem_singleton s
  have ht_mem : t ∈ T.val \ S.val := ht ▸ Set.mem_singleton t
  obtain ⟨hu_inter, _⟩ := (mem_exchangeJ_of_sdiff ht).mp hu
  obtain ⟨_, hat, ha_not_NT⟩ := (mem_exchangeA_of_sdiff ht).mp ha
  obtain ⟨haS, haT⟩ := notMem_of_mem_exchangeA ht hu ha
  have hus : u ≠ s := fun h ↦ hs_mem.2 (h ▸ hu_inter.2)
  have hut : u ≠ t := fun h ↦ ht_mem.2 (h ▸ hu_inter.1)
  have hau : a ≠ u := by
    rintro rfl
    exact ha_not_NT (Matroid.mem_upNeighbors_self T.isBase hu_inter.2)
  have has : s ≠ a := fun h ↦ haS (h ▸ hs_mem.1)
  have hs_Ba : s ∈ Ba.val := hBa ▸ Set.mem_insert_of_mem a ⟨hs_mem.1, hus.symm⟩
  have ha_Ba : a ∈ Ba.val := hBa ▸ Set.mem_insert a _
  rw [Matroid.BasisSet.basisExchangeGraph_dist_eq] at hd
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with hd0 | hd1
  · have hsdiff0 : T.val \ B'.val = ∅ := (Set.ncard_eq_zero T.isBase.finite.sdiff).mp hd0
    have hTB' : T.val = B'.val :=
      T.isBase.eq_of_subset_isBase B'.isBase (Set.sdiff_eq_empty.mp hsdiff0)
    exact two_le_ncard_of_mem hfin_left ⟨hs_Ba, hTB' ▸ hs_mem.2⟩ ⟨ha_Ba, hTB' ▸ haT⟩ has
  · have hadj : (Matroid.BasisSet.basisExchangeGraph M).Adj T B' :=
      (Matroid.BasisSet.basisExchangeGraph_adj_iff_ncard M T B').mpr hd1
    obtain ⟨v, b, hvT, _, hbB', _, _, _, _, hvb⟩ :=
      Matroid.BasisSet.exists_sdiff_eq_of_basisExchangeGraph_adj hadj
    have hB'_eq : B'.val = insert b (T.val \ {v}) := by
      rw [hvb, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hbB']
    have hbN : b ∈ M.upNeighbors T.val v := by
      rw [M.mem_upNeighbors_iff, ← hB'_eq]
      exact B'.isBase
    by_cases hvu : v = u
    · subst hvu
      have hbs : b ≠ s := fun h ↦ hne_us (hB'_eq.trans (h ▸ rfl))
      have hba : b ≠ a := fun h ↦ ha_not_NT (h ▸ hbN)
      have hsB' : s ∉ B'.val := fun h ↦ by
        rw [hB'_eq, Set.mem_insert_iff] at h
        exact h.elim hbs.symm fun h' ↦ hs_mem.2 h'.1
      have haB' : a ∉ B'.val := fun h ↦ by
        rw [hB'_eq, Set.mem_insert_iff] at h
        exact h.elim hba.symm fun h' ↦ haT h'.1
      exact two_le_ncard_of_mem hfin_left ⟨hs_Ba, hsB'⟩ ⟨ha_Ba, haB'⟩ has
    · by_cases hvt : v = t
      · subst hvt
        have hbs : b ≠ s := fun h ↦ hne_ts (hB'_eq.trans (h ▸ rfl))
        have hba : b ≠ a := fun h ↦ hne_ta (hB'_eq.trans (h ▸ rfl))
        have hsB' : s ∉ B'.val := fun h ↦ by
          rw [hB'_eq, Set.mem_insert_iff] at h
          exact h.elim hbs.symm fun h' ↦ hs_mem.2 h'.1
        have haB' : a ∉ B'.val := fun h ↦ by
          rw [hB'_eq, Set.mem_insert_iff] at h
          exact h.elim hba.symm fun h' ↦ haT h'.1
        exact two_le_ncard_of_mem hfin_left ⟨hs_Ba, hsB'⟩ ⟨ha_Ba, haB'⟩ has
      · rw [Ba.isBase.ncard_sdiff_eq B'.isBase]
        have htB' : t ∈ B'.val := hB'_eq ▸ Set.mem_insert_of_mem b ⟨ht_mem.1, Ne.symm hvt⟩
        have huB' : u ∈ B'.val := hB'_eq ▸ Set.mem_insert_of_mem b ⟨hu_inter.2, Ne.symm hvu⟩
        have htBa : t ∉ Ba.val := fun h ↦ by
          rw [hBa, Set.mem_insert_iff] at h
          exact h.elim hat.symm fun h' ↦ ht_mem.2 h'.1
        have huBa : u ∉ Ba.val := fun h ↦ by
          rw [hBa, Set.mem_insert_iff] at h
          exact h.elim hau.symm fun h' ↦ h'.2 rfl
        exact two_le_ncard_of_mem hfin_right ⟨htB', htBa⟩ ⟨huB', huBa⟩ hut.symm

/-- Direct specialization of `neighfar_two_le_dist` to adjacent neighbors `B'` of `T` in
`Matroid.BasisSet.basisExchangeGraph M`. -/
theorem neighfar_two_le_dist_of_adj_T {M : Matroid α} [M.RankFinite] {S T B' : M.BasisSet}
    {s t u a : α} (hs : S.val \ T.val = {s}) (ht : T.val \ S.val = {t})
    (hu : u ∈ exchangeJ M S T) (ha : a ∈ exchangeA M S T u)
    (hadj : (Matroid.BasisSet.basisExchangeGraph M).Adj T B')
    (hne_us : B'.val ≠ insert s (T.val \ {u}))
    (hne_ts : B'.val ≠ insert s (T.val \ {t}))
    (hne_ta : B'.val ≠ insert a (T.val \ {t})) :
    2 ≤ (Matroid.BasisSet.basisExchangeGraph M).dist
      (Matroid.BasisSet.mk (insert a (S.val \ {u})) (isBase_insert_sdiff_of_mem_exchangeA ha))
      B' :=
  neighfar_two_le_dist hs ht hu ha (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).le
    hne_us hne_ts hne_ta

/-- Specialization of `neighfar_two_le_dist` to adjacent neighbors `B'` of `T` writing `B' ≠ S`
in place of `B'.val ≠ insert s (T.val \ {t})`. -/
theorem neighfar_two_le_dist_of_adj {M : Matroid α} [M.RankFinite] {S T B' : M.BasisSet}
    {s t u a : α} (hs : S.val \ T.val = {s}) (ht : T.val \ S.val = {t})
    (hu : u ∈ exchangeJ M S T) (ha : a ∈ exchangeA M S T u)
    (hadj : (Matroid.BasisSet.basisExchangeGraph M).Adj T B')
    (hne_us : B'.val ≠ insert s (T.val \ {u}))
    (hne_S : B' ≠ S)
    (hne_ta : B'.val ≠ insert a (T.val \ {t})) :
    2 ≤ (Matroid.BasisSet.basisExchangeGraph M).dist
      (Matroid.BasisSet.mk (insert a (S.val \ {u})) (isBase_insert_sdiff_of_mem_exchangeA ha))
      B' :=
  neighfar_two_le_dist_of_adj_T hs ht hu ha hadj hne_us
    (fun h ↦ hne_S (Matroid.BasisSet.ext (h.trans (insert_sdiff_singleton_right_eq hs ht))))
    hne_ta

end NeighFar

/-! ### 3. Coupling Event Bounds and Curvature Upper Bound (`Theorem 5.1`) -/

section UpperBound

variable {α : Type*}

private lemma sum_inj_le_univ {V β : Type*} [Fintype V] (I : Finset β)
    (f : ↥I → V) (hf : Function.Injective f) (g : V → ℝ) (hg : ∀ v, 0 ≤ g v) :
    ∑ x : ↥I, g (f x) ≤ ∑ v : V, g v := by
  classical
  rw [← Finset.sum_image (fun x _ y _ hxy ↦ hf hxy)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ ↦ hg v

private lemma add_sum_inj_le_univ {V β : Type*} [Fintype V] (I : Finset β)
    (f : ↥I → V) (hf : Function.Injective f) (v₀ : V) (hv₀ : ∀ x : ↥I, f x ≠ v₀)
    (g : V → ℝ) (hg : ∀ v, 0 ≤ g v) :
    g v₀ + ∑ x : ↥I, g (f x) ≤ ∑ v : V, g v := by
  classical
  have hnotMem : v₀ ∉ (Finset.univ : Finset ↥I).image f := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact hv₀
  rw [← Finset.sum_image (fun x _ y _ hxy ↦ hf hxy), ← Finset.sum_insert hnotMem]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ ↦ hg v

private lemma sum_attach_sigma {β γ : Type*} (I : Finset β) (J : β → Finset γ)
    (f : ↥(I.sigma J) → ℝ) :
    (∑ u ∈ I.attach, ∑ a ∈ (J u.1).attach,
        f ⟨⟨u.1, a.1⟩, Finset.mem_sigma.mpr ⟨u.2, a.2⟩⟩) =
      ∑ p : ↥(I.sigma J), f p := by
  rw [Finset.univ_eq_attach, Finset.sum_sigma']
  refine Finset.sum_bij
    (fun p _ ↦ ⟨⟨p.1.1, p.2.1⟩, Finset.mem_sigma.mpr ⟨p.1.2, p.2.2⟩⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun p₁ _ p₂ _ h ↦ ?_)
    (fun q _ ↦ ⟨⟨⟨q.1.1, (Finset.mem_sigma.mp q.2).1⟩,
      ⟨q.1.2, (Finset.mem_sigma.mp q.2).2⟩⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩, rfl⟩)
    (fun _ _ ↦ rfl)
  rcases p₁ with ⟨⟨u₁, hu₁⟩, ⟨a₁, ha₁⟩⟩
  rcases p₂ with ⟨⟨u₂, hu₂⟩, ⟨a₂, ha₂⟩⟩
  cases Subtype.mk.inj h
  rfl

private lemma basisExchangeWalk_insert_sdiff_toReal {M : Matroid α} [M.Finite]
    (hrk : 0 < M.rank) {B R : M.BasisSet} {v y : α}
    (hv : v ∈ B.val) (hy : y ∉ B.val) (hR : R.val = insert y (B.val \ {v})) :
    (M.basisExchangeWalk hrk B {R}).toReal =
      ((M.rank : ℝ) * ((M.upNeighbors B.val v).ncard : ℝ))⁻¹ := by
  have hBR : B.val \ R.val = {v} := by
    rw [hR]
    ext z
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hzB, hznot⟩ ↦ by_contra fun hzv ↦ hznot (Or.inr ⟨hzB, hzv⟩), ?_⟩
    rintro rfl
    exact ⟨hv, fun h ↦ h.elim (fun hvy ↦ hy (hvy ▸ hv)) fun h' ↦ h'.2 rfl⟩
  rw [M.basisExchangeWalk_apply_of_adj hrk hBR, ENNReal.toReal_inv, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]

private lemma isWeightVec_basisExchangeWalk (M : Matroid α) [M.Finite] (hrk : 0 < M.rank)
    (S : M.BasisSet) :
    MeasureTheory.IsWeightVec (fun X : M.BasisSet ↦ (M.basisExchangeWalk hrk S {X}).toReal) := by
  refine ⟨fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
  have hdisj : PairwiseDisjoint (Finset.univ : Finset M.BasisSet)
      (fun X : M.BasisSet ↦ ({X} : Set M.BasisSet)) :=
    fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
  have hunion : (⋃ X ∈ (Finset.univ : Finset M.BasisSet), ({X} : Set M.BasisSet)) = Set.univ := by
    ext; simp
  rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top (M.basisExchangeWalk hrk S) _),
    ← measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _), hunion,
    measure_univ, ENNReal.toReal_one]

/-- Expected graph distance lower bound `1 - ℙ(d = 0) + ℙ(d ≥ 2) ≤ 𝔼[d(X, Y)]` for any
normalized nonnegative joint distribution `W` on `M.BasisSet × M.BasisSet`. -/
theorem one_sub_diag_add_far_le_expected_dist (M : Matroid α) [M.Finite]
    (W : M.BasisSet → M.BasisSet → ℝ) (hW_nn : ∀ X Y, 0 ≤ W X Y)
    (hW_sum : ∑ X : M.BasisSet, ∑ Y : M.BasisSet, W X Y = 1) :
    1 - (∑ R : M.BasisSet, W R R) +
        (∑ X : M.BasisSet, ∑ Y : M.BasisSet,
          if 2 ≤ (Matroid.BasisSet.basisExchangeGraph M).dist X Y then W X Y else 0) ≤
      ∑ X : M.BasisSet, ∑ Y : M.BasisSet,
        W X Y * ((Matroid.BasisSet.basisExchangeGraph M).dist X Y : ℝ) := by
  classical
  let G := Matroid.BasisSet.basisExchangeGraph M
  have hpt : ∀ X Y : M.BasisSet,
      W X Y - (if X = Y then W X Y else 0) + (if 2 ≤ G.dist X Y then W X Y else 0) ≤
        W X Y * (G.dist X Y : ℝ) := fun X Y ↦ by
    by_cases hXY : X = Y
    · subst hXY
      simp
    · rw [ite_eq_right_iff.mpr fun h ↦ (hXY h).elim, sub_zero]
      have hpos : 1 ≤ G.dist X Y :=
        (Matroid.BasisSet.basisExchangeGraph_reachable M X Y).pos_dist_of_ne hXY
      by_cases h2 : 2 ≤ G.dist X Y
      · rw [ite_eq_left_iff.mpr fun h ↦ (h h2).elim]
        have hle : (2 : ℝ) ≤ (G.dist X Y : ℝ) := by exact_mod_cast h2
        nlinarith [hW_nn X Y]
      · rw [ite_eq_right_iff.mpr fun h ↦ (h2 h).elim, add_zero]
        have hle : (1 : ℝ) ≤ (G.dist X Y : ℝ) := by exact_mod_cast hpos
        nlinarith [hW_nn X Y]
  have hsum_le := Finset.sum_le_sum fun X (_ : X ∈ Finset.univ) ↦
    Finset.sum_le_sum fun Y (_ : Y ∈ Finset.univ) ↦ hpt X Y
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hW_sum] at hsum_le
  have hdiag : (∑ X : M.BasisSet, ∑ Y : M.BasisSet, if X = Y then W X Y else 0) =
      ∑ R : M.BasisSet, W R R := by
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    rw [Finset.sum_ite_eq Finset.univ X (fun Y ↦ W X Y),
      ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ X)).elim]
  rwa [hdiag] at hsum_le

/-- Exhaustive classification of common reachable targets `R` where both `P(S, {R}) > 0` and
`P(T, {R}) > 0` when `S \ T = {s}` and `T \ S = {t}`: either `R = T`, `R = S`,
`R = T - t + a` for `a ∈ N(T - t) \ {s, t}`, or `R = T - u + s` for `u ∈ exchangeJ M S T`. -/
theorem eq_or_mem_of_basisExchangeWalk_both_pos {M : Matroid α} [M.Finite] (hrk : 0 < M.rank)
    {S T R : M.BasisSet} {s t : α} (hs : S.val \ T.val = {s}) (ht : T.val \ S.val = {t})
    (hSR : 0 < M.basisExchangeWalk hrk S {R}) (hTR : 0 < M.basisExchangeWalk hrk T {R}) :
    R = T ∨ R = S ∨
      (∃ a ∈ M.upNeighbors T.val t \ {s, t}, R.val = insert a (T.val \ {t})) ∨
      (∃ u ∈ exchangeJ M S T, R.val = insert s (T.val \ {u})) := by
  by_cases hRT : R = T
  · exact Or.inl hRT
  · by_cases hRS : R = S
    · exact Or.inr (Or.inl hRS)
    · have hs_mem : s ∈ S.val \ T.val := hs ▸ Set.mem_singleton s
      have hst : S.val \ {s} = T.val \ {t} := sdiff_singleton_eq_of_sdiff hs ht
      have hdT_le : (Matroid.BasisSet.basisExchangeGraph M).dist T R ≤ 1 :=
        (M.basisExchangeWalk_apply_pos_iff hrk T R).mp hTR
      have hdT_pos : 1 ≤ (Matroid.BasisSet.basisExchangeGraph M).dist T R :=
        (Matroid.BasisSet.basisExchangeGraph_reachable M T R).pos_dist_of_ne (Ne.symm hRT)
      have hadj_TR : (Matroid.BasisSet.basisExchangeGraph M).Adj T R :=
        SimpleGraph.dist_eq_one_iff_adj.mp (le_antisymm hdT_le hdT_pos)
      obtain ⟨v, y, hvT, hvR, hyR, hyT, _, _, _, hvy⟩ :=
        Matroid.BasisSet.exists_sdiff_eq_of_basisExchangeGraph_adj hadj_TR
      have hR_eq : R.val = insert y (T.val \ {v}) := by
        rw [hvy, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hyR]
      have hyN : y ∈ M.upNeighbors T.val v := by
        rw [M.mem_upNeighbors_iff, ← hR_eq]
        exact R.isBase
      by_cases hvt : v = t
      · subst hvt
        by_cases hys : y = s
        · subst hys
          exact (hRS (Matroid.BasisSet.ext
            (hR_eq.trans (insert_sdiff_singleton_right_eq hs ht)))).elim
        · have hyt : y ≠ v := fun h ↦ hyT (h ▸ hvT)
          have hy_not_st : y ∉ ({s, v} : Set α) := by simp [hys, hyt]
          exact Or.inr (Or.inr (Or.inl ⟨y, ⟨hyN, hy_not_st⟩, hR_eq⟩))
      · have hv_mem : v ∈ T.val \ {t} := ⟨hvT, hvt⟩
        rw [← hst] at hv_mem
        have hvS : v ∈ S.val := hv_mem.1
        have hvs : v ≠ s := fun h ↦ hs_mem.2 (h ▸ hvT)
        have hdS_le : (S.val \ R.val).ncard ≤ 1 := by
          rw [← Matroid.BasisSet.basisExchangeGraph_dist_eq]
          exact (M.basisExchangeWalk_apply_pos_iff hrk S R).mp hSR
        have hsR : s ∈ R.val := by
          by_contra hsR_not
          have h2 := two_le_ncard_of_mem S.isBase.finite.sdiff
            (⟨hs_mem.1, hsR_not⟩ : s ∈ S.val \ R.val) ⟨hvS, hvR⟩ hvs.symm
          omega
        have hys : y = s := by
          rw [hR_eq, Set.mem_insert_iff] at hsR
          exact hsR.elim Eq.symm fun h ↦ (hs_mem.2 h.1).elim
        subst hys
        have hvJ : v ∈ exchangeJ M S T := by
          rw [mem_exchangeJ_of_sdiff ht]
          refine ⟨⟨hvS, hvT⟩, ?_⟩
          rw [M.mem_upNeighbors_iff, insert_sdiff_eq_of_mem_inter hs ht ⟨hvS, hvT⟩, ← hR_eq]
          exact R.isBase
        exact Or.inr (Or.inr (Or.inr ⟨v, hvJ, hR_eq⟩))

private noncomputable def farPairBasis {M : Matroid α} [M.Finite] {S T : M.BasisSet}
    (p : ↥((exchangeJFinset M S T).sigma (exchangeAFinset M S T))) : M.BasisSet :=
  Matroid.BasisSet.mk (insert p.1.2 (S.val \ {p.1.1}))
    (isBase_insert_sdiff_of_mem_exchangeA (mem_exchangeAFinset.mp (Finset.mem_sigma.mp p.2).2))

private lemma val_farPairBasis {M : Matroid α} [M.Finite] {S T : M.BasisSet}
    (p : ↥((exchangeJFinset M S T).sigma (exchangeAFinset M S T))) :
    (farPairBasis p).val = insert p.1.2 (S.val \ {p.1.1}) :=
  Matroid.BasisSet.val_mk _ _

private lemma farPairBasis_injective {M : Matroid α} [M.Finite] {S T : M.BasisSet} {t : α}
    (ht : T.val \ S.val = {t}) :
    Function.Injective (farPairBasis (M := M) (S := S) (T := T)) := by
  intro ⟨⟨u₁, a₁⟩, hp₁⟩ ⟨⟨u₂, a₂⟩, hp₂⟩ heq
  have h₁ := Finset.mem_sigma.mp hp₁
  have h₂ := Finset.mem_sigma.mp hp₂
  have hu₁S : u₁ ∈ S.val :=
    (exchangeJ_subset_inter M S T (mem_exchangeJFinset.mp h₁.1)).1
  have ha₁S : a₁ ∉ S.val :=
    (notMem_of_mem_exchangeA ht (mem_exchangeJFinset.mp h₁.1) (mem_exchangeAFinset.mp h₁.2)).1
  have hset : insert a₁ (S.val \ {u₁}) = insert a₂ (S.val \ {u₂}) := by
    have hval := congrArg Subtype.val heq
    rwa [val_farPairBasis, val_farPairBasis] at hval
  have hu₁_not : u₁ ∉ insert a₁ (S.val \ {u₁}) := fun h ↦
    (Set.mem_insert_iff.mp h).elim (fun h' ↦ ha₁S (h' ▸ hu₁S)) fun h' ↦ h'.2 rfl
  rw [hset] at hu₁_not
  have hu_eq : u₁ = u₂ := by_contra fun hne ↦ hu₁_not (Set.mem_insert_of_mem a₂ ⟨hu₁S, hne⟩)
  subst hu_eq
  have ha₁_mem : a₁ ∈ insert a₂ (S.val \ {u₁}) := hset ▸ Set.mem_insert a₁ _
  have ha_eq : a₁ = a₂ :=
    (Set.mem_insert_iff.mp ha₁_mem).resolve_right fun h ↦ ha₁S h.1
  subst ha_eq
  rfl

/-- Probability lower bound on `{d(X, Y) ≥ 2}` across all pairs `u ∈ exchangeJ M S T` and
`a ∈ exchangeA M S T u` under any discrete coupling `W` of the one-step laws from `S` and `T`. -/
theorem coupling_far_ge_of_isDiscreteCoupling (M : Matroid α) [M.Finite] (hrk : 0 < M.rank)
    {S T : M.BasisSet} {s t : α} (hs : S.val \ T.val = {s}) (ht : T.val \ S.val = {t})
    {W : M.BasisSet → M.BasisSet → ℝ}
    (hW : MeasureTheory.IsDiscreteCoupling
      (fun X ↦ (M.basisExchangeWalk hrk S {X}).toReal)
      (fun Y ↦ (M.basisExchangeWalk hrk T {Y}).toReal) W) :
    (∑ u ∈ (exchangeJFinset M S T).attach, ∑ a ∈ (exchangeAFinset M S T u.1).attach,
      ((M.basisExchangeWalk hrk S
          {Matroid.BasisSet.mk (insert a.1 (S.val \ {u.1}))
            (isBase_insert_sdiff_of_mem_exchangeA (mem_exchangeAFinset.mp a.2))}).toReal -
        W (Matroid.BasisSet.mk (insert a.1 (S.val \ {u.1}))
            (isBase_insert_sdiff_of_mem_exchangeA (mem_exchangeAFinset.mp a.2)))
          (Matroid.BasisSet.mk (insert s (T.val \ {u.1}))
            ((M.mem_upNeighbors_iff T.val u.1 s).mp
              (mem_upNeighbors_of_mem_exchangeJ hs ht (mem_exchangeJFinset.mp u.2)))) -
        W (Matroid.BasisSet.mk (insert a.1 (S.val \ {u.1}))
            (isBase_insert_sdiff_of_mem_exchangeA (mem_exchangeAFinset.mp a.2))) S -
        ∑ Y : M.BasisSet, ({insert a.1 (T.val \ {t})} : Set (Set α)).indicator
          (fun _ ↦ W (Matroid.BasisSet.mk (insert a.1 (S.val \ {u.1}))
            (isBase_insert_sdiff_of_mem_exchangeA (mem_exchangeAFinset.mp a.2))) Y) Y.val)) ≤
      ∑ X : M.BasisSet, ∑ Y : M.BasisSet,
        if 2 ≤ (Matroid.BasisSet.basisExchangeGraph M).dist X Y then W X Y else 0 := by
  classical
  let G := Matroid.BasisSet.basisExchangeGraph M
  have hrow_le : ∀ (u : ↥(exchangeJFinset M S T)) (a : ↥(exchangeAFinset M S T u.1)),
      ((M.basisExchangeWalk hrk S
          {Matroid.BasisSet.mk (insert a.1 (S.val \ {u.1}))
            (isBase_insert_sdiff_of_mem_exchangeA (mem_exchangeAFinset.mp a.2))}).toReal -
        W (Matroid.BasisSet.mk (insert a.1 (S.val \ {u.1}))
            (isBase_insert_sdiff_of_mem_exchangeA (mem_exchangeAFinset.mp a.2)))
          (Matroid.BasisSet.mk (insert s (T.val \ {u.1}))
            ((M.mem_upNeighbors_iff T.val u.1 s).mp
              (mem_upNeighbors_of_mem_exchangeJ hs ht (mem_exchangeJFinset.mp u.2)))) -
        W (Matroid.BasisSet.mk (insert a.1 (S.val \ {u.1}))
            (isBase_insert_sdiff_of_mem_exchangeA (mem_exchangeAFinset.mp a.2))) S -
        ∑ Y : M.BasisSet, ({insert a.1 (T.val \ {t})} : Set (Set α)).indicator
          (fun _ ↦ W (Matroid.BasisSet.mk (insert a.1 (S.val \ {u.1}))
            (isBase_insert_sdiff_of_mem_exchangeA (mem_exchangeAFinset.mp a.2))) Y) Y.val) ≤
      ∑ Y : M.BasisSet,
        if 2 ≤ G.dist (Matroid.BasisSet.mk (insert a.1 (S.val \ {u.1}))
          (isBase_insert_sdiff_of_mem_exchangeA (mem_exchangeAFinset.mp a.2))) Y
        then W (Matroid.BasisSet.mk (insert a.1 (S.val \ {u.1}))
          (isBase_insert_sdiff_of_mem_exchangeA (mem_exchangeAFinset.mp a.2))) Y
        else 0 := fun u a ↦ by
    have huJ : u.1 ∈ exchangeJ M S T := mem_exchangeJFinset.mp u.2
    have haA : a.1 ∈ exchangeA M S T u.1 := mem_exchangeAFinset.mp a.2
    let Fua : M.BasisSet :=
      Matroid.BasisSet.mk (insert a.1 (S.val \ {u.1})) (isBase_insert_sdiff_of_mem_exchangeA haA)
    let Bu : M.BasisSet :=
      Matroid.BasisSet.mk (insert s (T.val \ {u.1}))
        ((M.mem_upNeighbors_iff T.val u.1 s).mp (mem_upNeighbors_of_mem_exchangeJ hs ht huJ))
    change (M.basisExchangeWalk hrk S {Fua}).toReal - W Fua Bu - W Fua S -
        (∑ Y : M.BasisSet, ({insert a.1 (T.val \ {t})} : Set (Set α)).indicator
          (fun _ ↦ W Fua Y) Y.val) ≤
      ∑ Y : M.BasisSet, if 2 ≤ G.dist Fua Y then W Fua Y else 0
    have hpt : ∀ Y : M.BasisSet,
        W Fua Y ≤
          (if 2 ≤ G.dist Fua Y then W Fua Y else 0) +
          (if Y = Bu then W Fua Bu else 0) +
          (if Y = S then W Fua S else 0) +
          ({insert a.1 (T.val \ {t})} : Set (Set α)).indicator (fun _ ↦ W Fua Y) Y.val :=
      fun Y ↦ by
        have h1_nn : 0 ≤ if Y = Bu then W Fua Bu else 0 := by
          split_ifs <;> [exact hW.nonneg Fua Bu; exact le_rfl]
        have h2_nn : 0 ≤ if Y = S then W Fua S else 0 := by
          split_ifs <;> [exact hW.nonneg Fua S; exact le_rfl]
        have h3_nn : 0 ≤ ({insert a.1 (T.val \ {t})} : Set (Set α)).indicator
            (fun _ ↦ W Fua Y) Y.val :=
          Set.indicator_nonneg (fun _ _ ↦ hW.nonneg Fua Y) _
        by_cases hdist : 2 ≤ G.dist Fua Y
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hdist).elim]
          linarith
        · rw [ite_eq_right_iff.mpr fun h ↦ (hdist h).elim, zero_add]
          by_cases hw0 : W Fua Y = 0
          · linarith
          · have hpos_W : 0 < W Fua Y := lt_of_le_of_ne (hW.nonneg Fua Y) (Ne.symm hw0)
            have hPT_pos : 0 < M.basisExchangeWalk hrk T {Y} :=
              (ENNReal.toReal_pos_iff.mp (hpos_W.trans_le (hW.le_right Fua Y))).1
            have hd_TY : G.dist T Y ≤ 1 :=
              (M.basisExchangeWalk_apply_pos_iff hrk T Y).mp hPT_pos
            by_cases hYBu : Y = Bu
            · subst hYBu
              rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
              linarith
            · by_cases hYS : Y = S
              · subst hYS
                rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
                linarith
              · by_cases hYa : Y.val = insert a.1 (T.val \ {t})
                · rw [Set.indicator_of_mem (Set.mem_singleton_iff.mpr hYa)]
                  linarith
                · exfalso
                  exact hdist (neighfar_two_le_dist hs ht huJ haA hd_TY
                    (fun h ↦ hYBu (Matroid.BasisSet.ext
                      (h.trans (Matroid.BasisSet.val_mk _ _).symm)))
                    (fun h ↦ hYS (Matroid.BasisSet.ext
                      (h.trans (insert_sdiff_singleton_right_eq hs ht)))) hYa)
    have hsum := Finset.sum_le_sum fun Y (_ : Y ∈ Finset.univ) ↦ hpt Y
    simp_rw [Finset.sum_add_distrib] at hsum
    have hBu_sum : (∑ Y : M.BasisSet, if Y = Bu then W Fua Bu else 0) = W Fua Bu := by
      rw [Finset.sum_ite_eq' Finset.univ Bu,
        ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ Bu)).elim]
    have hS_sum : (∑ Y : M.BasisSet, if Y = S then W Fua S else 0) = W Fua S := by
      rw [Finset.sum_ite_eq' Finset.univ S,
        ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ S)).elim]
    rw [hW.sum_snd Fua, hBu_sum, hS_sum] at hsum
    linarith
  let gFar : M.BasisSet → ℝ := fun X ↦ ∑ Y : M.BasisSet, if 2 ≤ G.dist X Y then W X Y else 0
  have hgFar_nn : ∀ X : M.BasisSet, 0 ≤ gFar X := fun X ↦
    Finset.sum_nonneg fun Y _ ↦ by split_ifs <;> [exact hW.nonneg X Y; exact le_rfl]
  calc (∑ u ∈ (exchangeJFinset M S T).attach, ∑ a ∈ (exchangeAFinset M S T u.1).attach, _)
      ≤ ∑ u ∈ (exchangeJFinset M S T).attach, ∑ a ∈ (exchangeAFinset M S T u.1).attach,
          gFar (farPairBasis ⟨⟨u.1, a.1⟩, Finset.mem_sigma.mpr ⟨u.2, a.2⟩⟩) :=
        Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun a _ ↦ hrow_le u a
    _ = ∑ p : ↥((exchangeJFinset M S T).sigma (exchangeAFinset M S T)),
          gFar (farPairBasis p) :=
        sum_attach_sigma _ _ (fun p ↦ gFar (farPairBasis p))
    _ ≤ ∑ X : M.BasisSet, gFar X :=
        sum_inj_le_univ _ farPairBasis (farPairBasis_injective ht) gFar hgFar_nn

/-- Probability upper bound on `{d(X, Y) = 0}` decomposing diagonal coupling mass across `T`, `S`,
`T - t + a` (`a ∈ N(T - t) \ {s, t}`), and `T - u + s` (`u ∈ exchangeJ M S T`). -/
theorem coupling_diag_le_of_isDiscreteCoupling (M : Matroid α) [M.Finite] (hrk : 0 < M.rank)
    {S T : M.BasisSet} {s t : α} (hs : S.val \ T.val = {s}) (ht : T.val \ S.val = {t})
    {W : M.BasisSet → M.BasisSet → ℝ}
    (hW : MeasureTheory.IsDiscreteCoupling
      (fun X ↦ (M.basisExchangeWalk hrk S {X}).toReal)
      (fun Y ↦ (M.basisExchangeWalk hrk T {Y}).toReal) W) :
    ∑ R : M.BasisSet, W R R ≤
      W T T + W S S +
        (∑ a ∈ ((M.finite_upNeighbors T.val t).sdiff (t := {s, t})).toFinset.attach,
          W (Matroid.BasisSet.mk (insert a.1 (T.val \ {t}))
              ((M.mem_upNeighbors_iff T.val t a.1).mp
                (((M.finite_upNeighbors T.val t).sdiff.mem_toFinset.mp a.2).1)))
            (Matroid.BasisSet.mk (insert a.1 (T.val \ {t}))
              ((M.mem_upNeighbors_iff T.val t a.1).mp
                (((M.finite_upNeighbors T.val t).sdiff.mem_toFinset.mp a.2).1)))) +
        (∑ u ∈ (exchangeJFinset M S T).attach,
          W (Matroid.BasisSet.mk (insert s (T.val \ {u.1}))
              ((M.mem_upNeighbors_iff T.val u.1 s).mp
                (mem_upNeighbors_of_mem_exchangeJ hs ht (mem_exchangeJFinset.mp u.2))))
            (Matroid.BasisSet.mk (insert s (T.val \ {u.1}))
              ((M.mem_upNeighbors_iff T.val u.1 s).mp
                (mem_upNeighbors_of_mem_exchangeJ hs ht (mem_exchangeJFinset.mp u.2))))) := by
  classical
  let midFin : Finset α := ((M.finite_upNeighbors T.val t).sdiff (t := {s, t})).toFinset
  let Ex : ↥midFin → M.BasisSet := fun a ↦
    Matroid.BasisSet.mk (insert a.1 (T.val \ {t}))
      ((M.mem_upNeighbors_iff T.val t a.1).mp
        (((M.finite_upNeighbors T.val t).sdiff.mem_toFinset.mp a.2).1))
  let Bu : ↥(exchangeJFinset M S T) → M.BasisSet := fun u ↦
    Matroid.BasisSet.mk (insert s (T.val \ {u.1}))
      ((M.mem_upNeighbors_iff T.val u.1 s).mp
        (mem_upNeighbors_of_mem_exchangeJ hs ht (mem_exchangeJFinset.mp u.2)))
  change ∑ R : M.BasisSet, W R R ≤
    W T T + W S S +
      (∑ a ∈ midFin.attach, W (Ex a) (Ex a)) +
      (∑ u ∈ (exchangeJFinset M S T).attach, W (Bu u) (Bu u))
  have hpt : ∀ R : M.BasisSet,
      W R R ≤
        (if R = T then W T T else 0) +
        (if R = S then W S S else 0) +
        (∑ a ∈ midFin.attach, if R = Ex a then W (Ex a) (Ex a) else 0) +
        (∑ u ∈ (exchangeJFinset M S T).attach, if R = Bu u then W (Bu u) (Bu u) else 0) :=
    fun R ↦ by
      have h1 : 0 ≤ if R = T then W T T else 0 := by
        split_ifs <;> [exact hW.nonneg T T; exact le_rfl]
      have h2 : 0 ≤ if R = S then W S S else 0 := by
        split_ifs <;> [exact hW.nonneg S S; exact le_rfl]
      have h3 : 0 ≤ ∑ a ∈ midFin.attach, if R = Ex a then W (Ex a) (Ex a) else 0 :=
        Finset.sum_nonneg fun a _ ↦ by split_ifs <;> [exact hW.nonneg _ _; exact le_rfl]
      have h4 : 0 ≤ ∑ u ∈ (exchangeJFinset M S T).attach,
          if R = Bu u then W (Bu u) (Bu u) else 0 :=
        Finset.sum_nonneg fun u _ ↦ by split_ifs <;> [exact hW.nonneg _ _; exact le_rfl]
      by_cases hw0 : W R R = 0
      · rw [hw0]; linarith
      · have hpos : 0 < W R R := lt_of_le_of_ne (hW.nonneg R R) (Ne.symm hw0)
        have hSR : 0 < M.basisExchangeWalk hrk S {R} :=
          (ENNReal.toReal_pos_iff.mp (hpos.trans_le (hW.le_left R R))).1
        have hTR : 0 < M.basisExchangeWalk hrk T {R} :=
          (ENNReal.toReal_pos_iff.mp (hpos.trans_le (hW.le_right R R))).1
        rcases eq_or_mem_of_basisExchangeWalk_both_pos hrk hs ht hSR hTR with
          rfl | rfl | ⟨a, ha, hRa⟩ | ⟨u, hu, hRu⟩
        · rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]; linarith
        · rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]; linarith
        · have haF : a ∈ midFin := (M.finite_upNeighbors T.val t).sdiff.mem_toFinset.mpr ha
          have hREx : R = Ex ⟨a, haF⟩ :=
            Matroid.BasisSet.ext (hRa.trans (Matroid.BasisSet.val_mk _ _).symm)
          have hle_mid : W R R ≤ ∑ x ∈ midFin.attach,
              if R = Ex x then W (Ex x) (Ex x) else 0 := by
            have hterm : W R R =
                (if R = Ex ⟨a, haF⟩ then W (Ex ⟨a, haF⟩) (Ex ⟨a, haF⟩) else 0) := by
              rw [hREx, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
            rw [hterm]
            exact Finset.single_le_sum
              (f := fun x : ↥midFin ↦ if R = Ex x then W (Ex x) (Ex x) else 0)
              (fun x _ ↦ by split_ifs <;> [exact hW.nonneg _ _; exact le_rfl])
              (Finset.mem_attach _ ⟨a, haF⟩)
          linarith
        · have huF : u ∈ exchangeJFinset M S T := mem_exchangeJFinset.mpr hu
          have hRBu : R = Bu ⟨u, huF⟩ :=
            Matroid.BasisSet.ext (hRu.trans (Matroid.BasisSet.val_mk _ _).symm)
          have hle_j : W R R ≤ ∑ x ∈ (exchangeJFinset M S T).attach,
              if R = Bu x then W (Bu x) (Bu x) else 0 := by
            have hterm : W R R =
                (if R = Bu ⟨u, huF⟩ then W (Bu ⟨u, huF⟩) (Bu ⟨u, huF⟩) else 0) := by
              rw [hRBu, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
            rw [hterm]
            exact Finset.single_le_sum
              (f := fun x : ↥(exchangeJFinset M S T) ↦
                if R = Bu x then W (Bu x) (Bu x) else 0)
              (fun x _ ↦ by split_ifs <;> [exact hW.nonneg _ _; exact le_rfl])
              (Finset.mem_attach _ ⟨u, huF⟩)
          linarith
  have hsum := Finset.sum_le_sum fun R (_ : R ∈ Finset.univ) ↦ hpt R
  simp_rw [Finset.sum_add_distrib] at hsum
  have hT_col : (∑ R : M.BasisSet, if R = T then W T T else 0) = W T T := by
    rw [Finset.sum_ite_eq' Finset.univ T,
      ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ T)).elim]
  have hS_col : (∑ R : M.BasisSet, if R = S then W S S else 0) = W S S := by
    rw [Finset.sum_ite_eq' Finset.univ S,
      ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ S)).elim]
  have hmid_col : (∑ R : M.BasisSet, ∑ a ∈ midFin.attach,
      if R = Ex a then W (Ex a) (Ex a) else 0) =
      ∑ a ∈ midFin.attach, W (Ex a) (Ex a) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_ite_eq' Finset.univ (Ex a),
      ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ (Ex a))).elim]
  have hj_col : (∑ R : M.BasisSet, ∑ u ∈ (exchangeJFinset M S T).attach,
      if R = Bu u then W (Bu u) (Bu u) else 0) =
      ∑ u ∈ (exchangeJFinset M S T).attach, W (Bu u) (Bu u) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_ite_eq' Finset.univ (Bu u),
      ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ (Bu u))).elim]
  rwa [hT_col, hS_col, hmid_col, hj_col] at hsum

/-- Upper bound on `ℙ(d(X, Y) = 0) - ℙ(d(X, Y) ≥ 2)` across any discrete coupling `W` of the
one-step transition laws from adjacent bases `S ~ T`. -/
theorem coupling_diag_sub_far_le (M : Matroid α) [M.Finite] (hrk : 0 < M.rank)
    {S T : M.BasisSet} (hadj : (Matroid.BasisSet.basisExchangeGraph M).Adj S T)
    {W : M.BasisSet → M.BasisSet → ℝ}
    (hW : MeasureTheory.IsDiscreteCoupling
      (fun X ↦ (M.basisExchangeWalk hrk S {X}).toReal)
      (fun Y ↦ (M.basisExchangeWalk hrk T {Y}).toReal) W) :
    (∑ R : M.BasisSet, W R R) -
        (∑ X : M.BasisSet, ∑ Y : M.BasisSet,
          if 2 ≤ (Matroid.BasisSet.basisExchangeGraph M).dist X Y then W X Y else 0) ≤
      1 / (M.rank : ℝ) + (1 / (M.rank : ℝ)) * ∑ u ∈ exchangeJFinset M S T,
        (1 / ((M.upNeighbors T.val u).ncard : ℝ) -
          ((exchangeA M S T u).ncard : ℝ) / ((M.upNeighbors S.val u).ncard : ℝ)) := by
  classical
  obtain ⟨s, t, hsS, hsT, htT, htS, hst_ne, hs, ht, hst⟩ :=
    Matroid.BasisSet.exists_sdiff_eq_of_basisExchangeGraph_adj hadj
  have hdiag := coupling_diag_le_of_isDiscreteCoupling M hrk hs ht hW
  have hfar := coupling_far_ge_of_isDiscreteCoupling M hrk hs ht hW
  let midFin : Finset α := ((M.finite_upNeighbors T.val t).sdiff (t := {s, t})).toFinset
  let Ex : ↥midFin → M.BasisSet := fun x ↦
    Matroid.BasisSet.mk (insert x.1 (T.val \ {t}))
      ((M.mem_upNeighbors_iff T.val t x.1).mp
        (((M.finite_upNeighbors T.val t).sdiff.mem_toFinset.mp x.2).1))
  let Bu : ↥(exchangeJFinset M S T) → M.BasisSet := fun u ↦
    Matroid.BasisSet.mk (insert s (T.val \ {u.1}))
      ((M.mem_upNeighbors_iff T.val u.1 s).mp
        (mem_upNeighbors_of_mem_exchangeJ hs ht (mem_exchangeJFinset.mp u.2)))
  have hNSs_eq : M.upNeighbors S.val s = M.upNeighbors T.val t := by
    ext z
    rw [M.mem_upNeighbors_iff, M.mem_upNeighbors_iff, hst]
  have hT_eq : T.val = insert t (S.val \ {s}) := by
    rw [hst, Set.insert_sdiff_singleton, Set.insert_eq_of_mem htT]
  have hS_eq : S.val = insert s (T.val \ {t}) := (insert_sdiff_singleton_right_eq hs ht).symm
  have hW_TT : W T T ≤ ((M.rank : ℝ) * ((M.upNeighbors T.val t).ncard : ℝ))⁻¹ := by
    have hP : (M.basisExchangeWalk hrk S {T}).toReal =
        ((M.rank : ℝ) * ((M.upNeighbors T.val t).ncard : ℝ))⁻¹ := by
      rw [basisExchangeWalk_insert_sdiff_toReal hrk hsS htS hT_eq, hNSs_eq]
    exact (hW.le_left T T).trans_eq hP
  have hFua_ne_S : ∀ p : ↥((exchangeJFinset M S T).sigma (exchangeAFinset M S T)),
      farPairBasis p ≠ S := fun ⟨⟨u, a⟩, hp⟩ h ↦ by
    have h' := Finset.mem_sigma.mp hp
    have haS := (notMem_of_mem_exchangeA ht (mem_exchangeJFinset.mp h'.1)
      (mem_exchangeAFinset.mp h'.2)).1
    have hval : insert a (S.val \ {u}) = S.val := by
      have hv := congrArg Subtype.val h
      rwa [val_farPairBasis] at hv
    exact haS (hval ▸ Set.mem_insert a _)
  have hW_S : W S S +
      (∑ u ∈ (exchangeJFinset M S T).attach, ∑ a ∈ (exchangeAFinset M S T u.1).attach,
        W (Matroid.BasisSet.mk (insert a.1 (S.val \ {u.1}))
          (isBase_insert_sdiff_of_mem_exchangeA (mem_exchangeAFinset.mp a.2))) S) ≤
      ((M.rank : ℝ) * ((M.upNeighbors T.val t).ncard : ℝ))⁻¹ := by
    have hsig : (∑ u ∈ (exchangeJFinset M S T).attach, ∑ a ∈ (exchangeAFinset M S T u.1).attach,
        W (farPairBasis ⟨⟨u.1, a.1⟩, Finset.mem_sigma.mpr ⟨u.2, a.2⟩⟩) S) =
        ∑ p : ↥((exchangeJFinset M S T).sigma (exchangeAFinset M S T)),
          W (farPairBasis p) S :=
      sum_attach_sigma _ _ (fun p ↦ W (farPairBasis p) S)
    change W S S +
      (∑ u ∈ (exchangeJFinset M S T).attach, ∑ a ∈ (exchangeAFinset M S T u.1).attach,
        W (farPairBasis ⟨⟨u.1, a.1⟩, Finset.mem_sigma.mpr ⟨u.2, a.2⟩⟩) S) ≤ _
    rw [hsig]
    exact (add_sum_inj_le_univ _ farPairBasis (farPairBasis_injective ht) S hFua_ne_S
      (fun X ↦ W X S) (fun X ↦ hW.nonneg X S)).trans_eq
      ((hW.sum_fst S).trans (basisExchangeWalk_insert_sdiff_toReal hrk htT hsT hS_eq))
  have hW_Bu : (∑ u ∈ (exchangeJFinset M S T).attach, W (Bu u) (Bu u)) +
      (∑ u ∈ (exchangeJFinset M S T).attach, ∑ a ∈ (exchangeAFinset M S T u.1).attach,
        W (Matroid.BasisSet.mk (insert a.1 (S.val \ {u.1}))
          (isBase_insert_sdiff_of_mem_exchangeA (mem_exchangeAFinset.mp a.2))) (Bu u)) ≤
      ∑ u ∈ exchangeJFinset M S T,
        ((M.rank : ℝ) * ((M.upNeighbors T.val u).ncard : ℝ))⁻¹ := by
    rw [← Finset.sum_add_distrib]
    have hu_le : ∀ u : ↥(exchangeJFinset M S T),
        W (Bu u) (Bu u) + ∑ a ∈ (exchangeAFinset M S T u.1).attach,
          W (Matroid.BasisSet.mk (insert a.1 (S.val \ {u.1}))
            (isBase_insert_sdiff_of_mem_exchangeA (mem_exchangeAFinset.mp a.2))) (Bu u) ≤
        ((M.rank : ℝ) * ((M.upNeighbors T.val u.1).ncard : ℝ))⁻¹ := fun u ↦ by
      have huJ : u.1 ∈ exchangeJ M S T := mem_exchangeJFinset.mp u.2
      have hu_inter := exchangeJ_subset_inter M S T huJ
      let fa : ↥(exchangeAFinset M S T u.1) → M.BasisSet := fun a ↦
        Matroid.BasisSet.mk (insert a.1 (S.val \ {u.1}))
          (isBase_insert_sdiff_of_mem_exchangeA (mem_exchangeAFinset.mp a.2))
      have hfa_inj : Function.Injective fa := fun a₁ a₂ heq ↦ by
        have h := farPairBasis_injective ht
          (a₁ := ⟨⟨u.1, a₁.1⟩, Finset.mem_sigma.mpr ⟨u.2, a₁.2⟩⟩)
          (a₂ := ⟨⟨u.1, a₂.1⟩, Finset.mem_sigma.mpr ⟨u.2, a₂.2⟩⟩) heq
        have hfst : (⟨u.1, a₁.1⟩ : Sigma fun _ : α ↦ α) = ⟨u.1, a₂.1⟩ := congrArg Subtype.val h
        exact Subtype.ext (eq_of_heq (Sigma.ext_iff.mp hfst).2)
      have hfa_ne : ∀ a : ↥(exchangeAFinset M S T u.1), fa a ≠ Bu u := fun a h ↦ by
        have haT := (notMem_of_mem_exchangeA ht huJ (mem_exchangeAFinset.mp a.2)).2
        have hut : t ≠ u.1 := fun htu ↦ htS (htu ▸ hu_inter.1)
        have hval : insert a.1 (S.val \ {u.1}) = insert s (T.val \ {u.1}) := by
          have hv := congrArg Subtype.val h
          rwa [Matroid.BasisSet.val_mk, Matroid.BasisSet.val_mk] at hv
        have ht_in : t ∈ insert a.1 (S.val \ {u.1}) :=
          hval.symm ▸ Set.mem_insert_of_mem s ⟨htT, hut⟩
        exact (Set.mem_insert_iff.mp ht_in).elim (fun hta ↦ haT (hta ▸ htT))
          fun h' ↦ htS h'.1
      change W (Bu u) (Bu u) + ∑ a ∈ (exchangeAFinset M S T u.1).attach, W (fa a) (Bu u) ≤ _
      rw [← Finset.univ_eq_attach]
      exact (add_sum_inj_le_univ _ fa hfa_inj (Bu u) hfa_ne (fun X ↦ W X (Bu u))
        (fun X ↦ hW.nonneg X (Bu u))).trans_eq
        ((hW.sum_fst (Bu u)).trans (basisExchangeWalk_insert_sdiff_toReal hrk hu_inter.2 hsT
          (Matroid.BasisSet.val_mk _ _)))
    refine (Finset.sum_le_sum fun u _ ↦ hu_le u).trans_eq ?_
    exact Finset.sum_attach (exchangeJFinset M S T)
      (fun u ↦ ((M.rank : ℝ) * ((M.upNeighbors T.val u).ncard : ℝ))⁻¹)
  have hW_mid : (∑ x ∈ midFin.attach, W (Ex x) (Ex x)) +
      (∑ u ∈ (exchangeJFinset M S T).attach, ∑ a ∈ (exchangeAFinset M S T u.1).attach,
        ∑ Y : M.BasisSet, ({insert a.1 (T.val \ {t})} : Set (Set α)).indicator
          (fun _ ↦ W (Matroid.BasisSet.mk (insert a.1 (S.val \ {u.1}))
            (isBase_insert_sdiff_of_mem_exchangeA (mem_exchangeAFinset.mp a.2))) Y) Y.val) ≤
      (((M.upNeighbors T.val t).ncard : ℝ) - 2) *
        ((M.rank : ℝ) * ((M.upNeighbors T.val t).ncard : ℝ))⁻¹ := by
    have hind_le : ∀ (u : ↥(exchangeJFinset M S T)) (a : ↥(exchangeAFinset M S T u.1)),
        (∑ Y : M.BasisSet, ({insert a.1 (T.val \ {t})} : Set (Set α)).indicator
          (fun _ ↦ W (Matroid.BasisSet.mk (insert a.1 (S.val \ {u.1}))
            (isBase_insert_sdiff_of_mem_exchangeA (mem_exchangeAFinset.mp a.2))) Y) Y.val) ≤
        ∑ x ∈ midFin.attach,
          W (Matroid.BasisSet.mk (insert a.1 (S.val \ {u.1}))
            (isBase_insert_sdiff_of_mem_exchangeA (mem_exchangeAFinset.mp a.2))) (Ex x) :=
      fun u a ↦ by
        let Fua : M.BasisSet := Matroid.BasisSet.mk (insert a.1 (S.val \ {u.1}))
          (isBase_insert_sdiff_of_mem_exchangeA (mem_exchangeAFinset.mp a.2))
        change (∑ Y : M.BasisSet, ({insert a.1 (T.val \ {t})} : Set (Set α)).indicator
            (fun _ ↦ W Fua Y) Y.val) ≤ ∑ x ∈ midFin.attach, W Fua (Ex x)
        obtain ⟨haS, haT⟩ :=
          notMem_of_mem_exchangeA ht (mem_exchangeJFinset.mp u.2) (mem_exchangeAFinset.mp a.2)
        have has : a.1 ≠ s := fun h ↦ haS (h ▸ hsS)
        have hat : a.1 ≠ t := fun h ↦ haT (h ▸ htT)
        by_cases haN : a.1 ∈ M.upNeighbors T.val t
        · have ha_mid : a.1 ∈ midFin :=
            (M.finite_upNeighbors T.val t).sdiff.mem_toFinset.mpr ⟨haN, by simp [has, hat]⟩
          let x₀ : ↥midFin := ⟨a.1, ha_mid⟩
          have hY_iff : ∀ Y : M.BasisSet, Y.val = insert a.1 (T.val \ {t}) ↔ Y = Ex x₀ :=
            fun Y ↦ ⟨fun h ↦ Matroid.BasisSet.ext (h.trans (Matroid.BasisSet.val_mk _ _).symm),
              fun h ↦ (congrArg Subtype.val h).trans (Matroid.BasisSet.val_mk _ _)⟩
          have hlhs : (∑ Y : M.BasisSet, ({insert a.1 (T.val \ {t})} : Set (Set α)).indicator
              (fun _ ↦ W Fua Y) Y.val) = W Fua (Ex x₀) := by
            have hcongr : ∀ Y : M.BasisSet, ({insert a.1 (T.val \ {t})} : Set (Set α)).indicator
                (fun _ ↦ W Fua Y) Y.val = if Y = Ex x₀ then W Fua (Ex x₀) else 0 := fun Y ↦ by
              by_cases hY : Y = Ex x₀
              · rw [hY, Set.indicator_of_mem
                  (Set.mem_singleton_iff.mpr ((hY_iff (Ex x₀)).mpr rfl)),
                  ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
              · rw [Set.indicator_of_notMem (fun hm ↦ hY ((hY_iff Y).mp
                  (Set.mem_singleton_iff.mp hm))),
                  ite_eq_right_iff.mpr fun h ↦ (hY h).elim]
            simp_rw [hcongr, Finset.sum_ite_eq' Finset.univ (Ex x₀),
              ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ (Ex x₀))).elim]
          rw [hlhs]
          exact Finset.single_le_sum (f := fun x : ↥midFin ↦ W Fua (Ex x))
            (fun x _ ↦ hW.nonneg Fua (Ex x)) (Finset.mem_attach _ x₀)
        · have hlhs0 : (∑ Y : M.BasisSet, ({insert a.1 (T.val \ {t})} : Set (Set α)).indicator
              (fun _ ↦ W Fua Y) Y.val) = 0 :=
            Finset.sum_eq_zero fun Y _ ↦ Set.indicator_of_notMem (fun h ↦ by
              have hYval : Y.val = insert a.1 (T.val \ {t}) := Set.mem_singleton_iff.mp h
              have hBase : M.IsBase (insert a.1 (T.val \ {t})) := hYval ▸ Y.isBase
              exact haN ((M.mem_upNeighbors_iff T.val t a.1).mpr hBase)) _
          rw [hlhs0]
          exact Finset.sum_nonneg fun x _ ↦ hW.nonneg Fua (Ex x)
    have hstep1 : (∑ u ∈ (exchangeJFinset M S T).attach, ∑ a ∈ (exchangeAFinset M S T u.1).attach,
        ∑ Y : M.BasisSet, ({insert a.1 (T.val \ {t})} : Set (Set α)).indicator
          (fun _ ↦ W (Matroid.BasisSet.mk (insert a.1 (S.val \ {u.1}))
            (isBase_insert_sdiff_of_mem_exchangeA (mem_exchangeAFinset.mp a.2))) Y) Y.val) ≤
        ∑ x ∈ midFin.attach,
          ∑ p : ↥((exchangeJFinset M S T).sigma (exchangeAFinset M S T)),
            W (farPairBasis p) (Ex x) := by
      calc _ ≤ ∑ u ∈ (exchangeJFinset M S T).attach, ∑ a ∈ (exchangeAFinset M S T u.1).attach,
              ∑ x ∈ midFin.attach,
                W (farPairBasis ⟨⟨u.1, a.1⟩, Finset.mem_sigma.mpr ⟨u.2, a.2⟩⟩) (Ex x) :=
            Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun a _ ↦ hind_le u a
        _ = ∑ p : ↥((exchangeJFinset M S T).sigma (exchangeAFinset M S T)),
              ∑ x ∈ midFin.attach, W (farPairBasis p) (Ex x) :=
            sum_attach_sigma _ _ (fun p ↦ ∑ x ∈ midFin.attach, W (farPairBasis p) (Ex x))
        _ = _ := Finset.sum_comm
    have hx_le : ∀ x : ↥midFin,
        W (Ex x) (Ex x) + ∑ p : ↥((exchangeJFinset M S T).sigma (exchangeAFinset M S T)),
          W (farPairBasis p) (Ex x) ≤
        ((M.rank : ℝ) * ((M.upNeighbors T.val t).ncard : ℝ))⁻¹ := fun x ↦ by
      have hx_mem : x.1 ∈ M.upNeighbors T.val t \ {s, t} :=
        (M.finite_upNeighbors T.val t).sdiff.mem_toFinset.mp x.2
      have hxs : x.1 ≠ s := fun h ↦ hx_mem.2 (by simp [h])
      have hxt : x.1 ≠ t := fun h ↦ hx_mem.2 (by simp [h])
      have hxT : x.1 ∉ T.val := fun h ↦
        Set.disjoint_left.mp (Matroid.disjoint_upNeighbors_sdiff T.isBase htT) hx_mem.1 ⟨h, hxt⟩
      have hne_Ex : ∀ p : ↥((exchangeJFinset M S T).sigma (exchangeAFinset M S T)),
          farPairBasis p ≠ Ex x := fun ⟨⟨u, a⟩, hp⟩ h ↦ by
        have huT : u ∈ T.val :=
          (exchangeJ_subset_inter M S T (mem_exchangeJFinset.mp (Finset.mem_sigma.mp hp).1)).2
        have hus : s ≠ u := fun hsu ↦ hsT (hsu ▸ huT)
        have hval : insert a (S.val \ {u}) = insert x.1 (T.val \ {t}) := by
          have hv := congrArg Subtype.val h
          rwa [val_farPairBasis, Matroid.BasisSet.val_mk] at hv
        have hs_in : s ∈ insert x.1 (T.val \ {t}) :=
          hval ▸ Set.mem_insert_of_mem a ⟨hsS, hus⟩
        exact (Set.mem_insert_iff.mp hs_in).elim (fun hsx ↦ hxs hsx.symm) fun h' ↦ hsT h'.1
      exact (add_sum_inj_le_univ _ farPairBasis (farPairBasis_injective ht) (Ex x) hne_Ex
        (fun X ↦ W X (Ex x)) (fun X ↦ hW.nonneg X (Ex x))).trans_eq
        ((hW.sum_fst (Ex x)).trans
          (basisExchangeWalk_insert_sdiff_toReal hrk htT hxT (Matroid.BasisSet.val_mk _ _)))
    have hmid_eq : midFin = M.upNeighborsFinset T.val t \ {s, t} := by
      ext z
      simp [midFin]
    have hsub_st : ({s, t} : Finset α) ⊆ M.upNeighborsFinset T.val t := by
      refine Finset.insert_subset_iff.mpr ⟨?_, Finset.singleton_subset_iff.mpr ?_⟩
      · rw [M.mem_upNeighborsFinset, M.mem_upNeighbors_iff, ← hS_eq]
        exact S.isBase
      · rw [M.mem_upNeighborsFinset]
        exact Matroid.mem_upNeighbors_self T.isBase htT
    have hge2 : 2 ≤ (M.upNeighbors T.val t).ncard := by
      have hle := Finset.card_le_card hsub_st
      rwa [Finset.card_pair hst_ne, M.card_upNeighborsFinset] at hle
    have hcard_mid : midFin.card = (M.upNeighbors T.val t).ncard - 2 := by
      have hadd := Finset.card_sdiff_add_card_eq_card hsub_st
      rw [← hmid_eq, Finset.card_pair hst_ne, M.card_upNeighborsFinset] at hadd
      omega
    calc (∑ x ∈ midFin.attach, W (Ex x) (Ex x)) + _
        ≤ (∑ x ∈ midFin.attach, W (Ex x) (Ex x)) +
            ∑ x ∈ midFin.attach,
              ∑ p : ↥((exchangeJFinset M S T).sigma (exchangeAFinset M S T)),
                W (farPairBasis p) (Ex x) := add_le_add le_rfl hstep1
      _ = ∑ x ∈ midFin.attach,
            (W (Ex x) (Ex x) + ∑ p : ↥((exchangeJFinset M S T).sigma (exchangeAFinset M S T)),
              W (farPairBasis p) (Ex x)) := Finset.sum_add_distrib.symm
      _ ≤ ∑ _x ∈ midFin.attach,
            ((M.rank : ℝ) * ((M.upNeighbors T.val t).ncard : ℝ))⁻¹ :=
          Finset.sum_le_sum fun x _ ↦ hx_le x
      _ = (((M.upNeighbors T.val t).ncard : ℝ) - 2) *
            ((M.rank : ℝ) * ((M.upNeighbors T.val t).ncard : ℝ))⁻¹ := by
          rw [Finset.sum_const, Finset.card_attach, hcard_mid, nsmul_eq_mul, Nat.cast_sub hge2]
          norm_num
  have hFua_mass :
      (∑ u ∈ (exchangeJFinset M S T).attach, ∑ a ∈ (exchangeAFinset M S T u.1).attach,
        (M.basisExchangeWalk hrk S
          {Matroid.BasisSet.mk (insert a.1 (S.val \ {u.1}))
            (isBase_insert_sdiff_of_mem_exchangeA (mem_exchangeAFinset.mp a.2))}).toReal) =
      ∑ u ∈ exchangeJFinset M S T,
        ((exchangeA M S T u).ncard : ℝ) *
          ((M.rank : ℝ) * ((M.upNeighbors S.val u).ncard : ℝ))⁻¹ := by
    have hinner : ∀ u : ↥(exchangeJFinset M S T),
        (∑ a ∈ (exchangeAFinset M S T u.1).attach,
          (M.basisExchangeWalk hrk S
            {Matroid.BasisSet.mk (insert a.1 (S.val \ {u.1}))
              (isBase_insert_sdiff_of_mem_exchangeA (mem_exchangeAFinset.mp a.2))}).toReal) =
        ((exchangeA M S T u.1).ncard : ℝ) *
          ((M.rank : ℝ) * ((M.upNeighbors S.val u.1).ncard : ℝ))⁻¹ := fun u ↦ by
      have huS : u.1 ∈ S.val :=
        (exchangeJ_subset_inter M S T (mem_exchangeJFinset.mp u.2)).1
      have hterm : ∀ a ∈ (exchangeAFinset M S T u.1).attach,
          (M.basisExchangeWalk hrk S
            {Matroid.BasisSet.mk (insert a.1 (S.val \ {u.1}))
              (isBase_insert_sdiff_of_mem_exchangeA (mem_exchangeAFinset.mp a.2))}).toReal =
          ((M.rank : ℝ) * ((M.upNeighbors S.val u.1).ncard : ℝ))⁻¹ := fun a _ ↦ by
        have haS := (notMem_of_mem_exchangeA ht (mem_exchangeJFinset.mp u.2)
          (mem_exchangeAFinset.mp a.2)).1
        exact basisExchangeWalk_insert_sdiff_toReal hrk huS haS (Matroid.BasisSet.val_mk _ _)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_attach,
        card_exchangeAFinset, nsmul_eq_mul]
    rw [Finset.sum_congr rfl fun u _ ↦ hinner u]
    exact Finset.sum_attach (exchangeJFinset M S T)
      (fun u ↦ ((exchangeA M S T u).ncard : ℝ) *
        ((M.rank : ℝ) * ((M.upNeighbors S.val u).ncard : ℝ))⁻¹)
  simp_rw [Finset.sum_sub_distrib] at hfar
  rw [hFua_mass] at hfar
  have hrk_ne : (M.rank : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hrk.ne'
  have hNTt_ne : ((M.upNeighbors T.val t).ncard : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Matroid.ncard_upNeighbors_pos T.isBase htT).ne'
  have halg_head :
      ((M.rank : ℝ) * ((M.upNeighbors T.val t).ncard : ℝ))⁻¹ +
      ((M.rank : ℝ) * ((M.upNeighbors T.val t).ncard : ℝ))⁻¹ +
      (((M.upNeighbors T.val t).ncard : ℝ) - 2) *
        ((M.rank : ℝ) * ((M.upNeighbors T.val t).ncard : ℝ))⁻¹ =
      1 / (M.rank : ℝ) := by
    field_simp
    ring
  have halg_tail :
      (∑ u ∈ exchangeJFinset M S T, ((M.rank : ℝ) * ((M.upNeighbors T.val u).ncard : ℝ))⁻¹) -
      (∑ u ∈ exchangeJFinset M S T, ((exchangeA M S T u).ncard : ℝ) *
        ((M.rank : ℝ) * ((M.upNeighbors S.val u).ncard : ℝ))⁻¹) =
      (1 / (M.rank : ℝ)) * ∑ u ∈ exchangeJFinset M S T,
        (1 / ((M.upNeighbors T.val u).ncard : ℝ) -
          ((exchangeA M S T u).ncard : ℝ) / ((M.upNeighbors S.val u).ncard : ℝ)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    ring
  linarith

private lemma isDiscreteCoupling_of_isCoupling (M : Matroid α) [M.Finite] (hrk : 0 < M.rank)
    (S T : M.BasisSet)
    {π : Measure (SimpleGraph.WithGraphMetric (Matroid.BasisSet.basisExchangeGraph M) ×
      SimpleGraph.WithGraphMetric (Matroid.BasisSet.basisExchangeGraph M))}
    (hπ : TauCeti.IsCoupling π
      (Kernel.stepGraphMeasure (Matroid.BasisSet.basisExchangeGraph M)
        (M.basisExchangeWalk hrk) S)
      (Kernel.stepGraphMeasure (Matroid.BasisSet.basisExchangeGraph M)
        (M.basisExchangeWalk hrk) T)) :
    MeasureTheory.IsDiscreteCoupling
      (fun X ↦ (M.basisExchangeWalk hrk S {X}).toReal)
      (fun Y ↦ (M.basisExchangeWalk hrk T {Y}).toReal)
      (fun X Y ↦ (π {(SimpleGraph.toGraphMetric (Matroid.BasisSet.basisExchangeGraph M) X,
        SimpleGraph.toGraphMetric (Matroid.BasisSet.basisExchangeGraph M) Y)}).toReal) := by
  let G := Matroid.BasisSet.basisExchangeGraph M
  let P := M.basisExchangeWalk hrk
  have := hπ.isProbabilityMeasure
  refine ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun X ↦ ?_, fun Y ↦ ?_⟩
  · have hdisj : PairwiseDisjoint (Finset.univ : Finset M.BasisSet)
        (fun Y : M.BasisSet ↦
          ({(SimpleGraph.toGraphMetric G X, SimpleGraph.toGraphMetric G Y)} :
            Set (SimpleGraph.WithGraphMetric G × SimpleGraph.WithGraphMetric G))) :=
      fun _ _ _ _ hne ↦ by simp [hne]
    have hunion : (⋃ Y ∈ (Finset.univ : Finset M.BasisSet),
        ({(SimpleGraph.toGraphMetric G X, SimpleGraph.toGraphMetric G Y)} :
          Set (SimpleGraph.WithGraphMetric G × SimpleGraph.WithGraphMetric G))) =
        {SimpleGraph.toGraphMetric G X} ×ˢ Set.univ := by
      ext ⟨a, b⟩
      simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_singleton_iff,
        Set.mem_prod, Prod.ext_iff]
      exact ⟨fun ⟨Y, ha, _⟩ ↦ ⟨ha, trivial⟩,
        fun ⟨ha, _⟩ ↦ ⟨SimpleGraph.ofGraphMetric G b, ha, by simp⟩⟩
    rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top π _),
      ← measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _), hunion,
      hπ.measure_prod_univ (measurableSet_singleton _),
      Kernel.stepGraphMeasure_singleton, SimpleGraph.ofGraphMetric_toGraphMetric]
  · have hdisj : PairwiseDisjoint (Finset.univ : Finset M.BasisSet)
        (fun X : M.BasisSet ↦
          ({(SimpleGraph.toGraphMetric G X, SimpleGraph.toGraphMetric G Y)} :
            Set (SimpleGraph.WithGraphMetric G × SimpleGraph.WithGraphMetric G))) :=
      fun _ _ _ _ hne ↦ by simp [hne]
    have hunion : (⋃ X ∈ (Finset.univ : Finset M.BasisSet),
        ({(SimpleGraph.toGraphMetric G X, SimpleGraph.toGraphMetric G Y)} :
          Set (SimpleGraph.WithGraphMetric G × SimpleGraph.WithGraphMetric G))) =
        Set.univ ×ˢ {SimpleGraph.toGraphMetric G Y} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_singleton_iff,
        Set.mem_prod, Prod.ext_iff]
      exact ⟨fun ⟨X, _, hb⟩ ↦ ⟨trivial, hb⟩,
        fun ⟨_, hb⟩ ↦ ⟨SimpleGraph.ofGraphMetric G a, by simp, hb⟩⟩
    rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top π _),
      ← measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _), hunion,
      hπ.measure_univ_prod (measurableSet_singleton _),
      Kernel.stepGraphMeasure_singleton, SimpleGraph.ofGraphMetric_toGraphMetric]

/-- Pairwise Ollivier–Ricci curvature upper bound for any adjacent bases `S ~ T` of a finite
positive-rank matroid `M`. -/
theorem pairOllivierRicci_le (M : Matroid α) [M.Finite] (hrk : 0 < M.rank)
    {S T : M.BasisSet} (hadj : (Matroid.BasisSet.basisExchangeGraph M).Adj S T) :
    Kernel.pairOllivierRicci (Matroid.BasisSet.basisExchangeGraph M)
        (M.basisExchangeWalk hrk) S T ≤
      1 / (M.rank : ℝ) + (1 / (M.rank : ℝ)) * ∑ u ∈ exchangeJFinset M S T,
        (1 / ((M.upNeighbors T.val u).ncard : ℝ) -
          ((exchangeA M S T u).ncard : ℝ) / ((M.upNeighbors S.val u).ncard : ℝ)) := by
  let G := Matroid.BasisSet.basisExchangeGraph M
  let P := M.basisExchangeWalk hrk
  refine Kernel.pairOllivierRicci_le_of_adj_of_forall_isCoupling G P
    (fun X Y _ ↦ Matroid.BasisSet.basisExchangeGraph_reachable M X Y) hadj _ fun π hπ ↦ ?_
  have hW := isDiscreteCoupling_of_isCoupling M hrk S T hπ
  have hsum1 := hW.sum_sum_eq_one (isWeightVec_basisExchangeWalk M hrk S)
  have hexp := one_sub_diag_add_far_le_expected_dist M _ hW.nonneg hsum1
  have hdiff := coupling_diag_sub_far_le M hrk hadj hW
  linarith

/-- Global Ollivier–Ricci curvature upper bound for the basis exchange walk on a finite
positive-rank matroid `M` induced by any pair of adjacent bases `S ~ T`. -/
theorem ollivierRicci_le (M : Matroid α) [M.Finite] (hrk : 0 < M.rank)
    {S T : M.BasisSet} (hadj : (Matroid.BasisSet.basisExchangeGraph M).Adj S T) :
    Kernel.ollivierRicci (Matroid.BasisSet.basisExchangeGraph M)
        (M.basisExchangeWalk hrk) ≤
      ((1 / (M.rank : ℝ) + (1 / (M.rank : ℝ)) * ∑ u ∈ exchangeJFinset M S T,
        (1 / ((M.upNeighbors T.val u).ncard : ℝ) -
          ((exchangeA M S T u).ncard : ℝ) / ((M.upNeighbors S.val u).ncard : ℝ)) : ℝ) :
        WithTop ℝ) :=
  (ollivierRicci_basisExchangeWalk_le_pairOllivierRicci_of_adj M hrk hadj).trans
    (WithTop.coe_le_coe.mpr (pairOllivierRicci_le M hrk hadj))

/-- Any finite-rank matroid admitting adjacent bases in `Matroid.BasisSet.basisExchangeGraph`
has strictly positive rank. -/
theorem rank_pos_of_basisExchangeGraph_adj {M : Matroid α} [M.RankFinite] {S T : M.BasisSet}
    (hadj : (Matroid.BasisSet.basisExchangeGraph M).Adj S T) : 0 < M.rank := by
  obtain ⟨s, _, hsS, _⟩ := Matroid.BasisSet.exists_sdiff_eq_of_basisExchangeGraph_adj hadj
  rw [← S.ncard_eq_rank]
  exact (Set.ncard_pos S.isBase.finite).mpr ⟨s, hsS⟩

/-- Global Ollivier–Ricci curvature upper bound deriving `0 < M.rank` directly from `hadj`. -/
theorem ollivierRicci_le_of_adj (M : Matroid α) [M.Finite] {S T : M.BasisSet}
    (hadj : (Matroid.BasisSet.basisExchangeGraph M).Adj S T) :
    Kernel.ollivierRicci (Matroid.BasisSet.basisExchangeGraph M)
        (M.basisExchangeWalk (rank_pos_of_basisExchangeGraph_adj hadj)) ≤
      ((1 / (M.rank : ℝ) + (1 / (M.rank : ℝ)) * ∑ u ∈ exchangeJFinset M S T,
        (1 / ((M.upNeighbors T.val u).ncard : ℝ) -
          ((exchangeA M S T u).ncard : ℝ) / ((M.upNeighbors S.val u).ncard : ℝ)) : ℝ) :
        WithTop ℝ) :=
  ollivierRicci_le M (rank_pos_of_basisExchangeGraph_adj hadj) hadj

end UpperBound

/-! ### 4. Sufficient Condition for Negative Curvature (`Corollary 5.3`) -/

section NegativeCurvatureCriterion

variable {α : Type*}

/-- Pairwise negative-curvature criterion: if `S ~ T` satisfies
`1 < ∑ u ∈ exchangeJFinset M S T, (|A_u| / |N(S - u)| - 1 / |N(T - u)|)`, then
`pairOllivierRicci S T < 0`. -/
theorem pairOllivierRicci_lt_zero_of_sum_gt_one (M : Matroid α) [M.Finite] (hrk : 0 < M.rank)
    {S T : M.BasisSet} (hadj : (Matroid.BasisSet.basisExchangeGraph M).Adj S T)
    (hsum : 1 < ∑ u ∈ exchangeJFinset M S T,
      (((exchangeA M S T u).ncard : ℝ) / ((M.upNeighbors S.val u).ncard : ℝ) -
        1 / ((M.upNeighbors T.val u).ncard : ℝ))) :
    Kernel.pairOllivierRicci (Matroid.BasisSet.basisExchangeGraph M)
      (M.basisExchangeWalk hrk) S T < 0 := by
  have hub := pairOllivierRicci_le M hrk hadj
  have hk_pos : (0 : ℝ) < M.rank := Nat.cast_pos.mpr hrk
  have hneg :
      (∑ u ∈ exchangeJFinset M S T,
        (1 / ((M.upNeighbors T.val u).ncard : ℝ) -
          ((exchangeA M S T u).ncard : ℝ) / ((M.upNeighbors S.val u).ncard : ℝ))) =
      -(∑ u ∈ exchangeJFinset M S T,
        (((exchangeA M S T u).ncard : ℝ) / ((M.upNeighbors S.val u).ncard : ℝ) -
          1 / ((M.upNeighbors T.val u).ncard : ℝ))) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  rw [hneg] at hub
  have hdiff_neg : 1 - ∑ u ∈ exchangeJFinset M S T,
      (((exchangeA M S T u).ncard : ℝ) / ((M.upNeighbors S.val u).ncard : ℝ) -
        1 / ((M.upNeighbors T.val u).ncard : ℝ)) < 0 := by linarith
  have hrhs_neg : 1 / (M.rank : ℝ) + (1 / (M.rank : ℝ)) * -(∑ u ∈ exchangeJFinset M S T,
      (((exchangeA M S T u).ncard : ℝ) / ((M.upNeighbors S.val u).ncard : ℝ) -
        1 / ((M.upNeighbors T.val u).ncard : ℝ))) < 0 := by
    have h1 : 0 < 1 / (M.rank : ℝ) := one_div_pos.mpr hk_pos
    nlinarith
  exact hub.trans_lt hrhs_neg

/-- Sufficient condition for strictly negative global Ollivier–Ricci curvature of the basis
exchange walk witnessed by a pair of adjacent bases `S ~ T`. -/
theorem ollivierRicci_lt_zero_of_sum_gt_one (M : Matroid α) [M.Finite] (hrk : 0 < M.rank)
    {S T : M.BasisSet} (hadj : (Matroid.BasisSet.basisExchangeGraph M).Adj S T)
    (hsum : 1 < ∑ u ∈ exchangeJFinset M S T,
      (((exchangeA M S T u).ncard : ℝ) / ((M.upNeighbors S.val u).ncard : ℝ) -
        1 / ((M.upNeighbors T.val u).ncard : ℝ))) :
    Kernel.ollivierRicci (Matroid.BasisSet.basisExchangeGraph M) (M.basisExchangeWalk hrk) < 0 :=
  (ollivierRicci_basisExchangeWalk_le_pairOllivierRicci_of_adj M hrk hadj).trans_lt
    (WithTop.coe_lt_coe.mpr (pairOllivierRicci_lt_zero_of_sum_gt_one M hrk hadj hsum))

/-- Existential sufficient condition for strictly negative global Ollivier–Ricci curvature of
the basis exchange walk when there exist adjacent bases `S ~ T` whose `exchangeJ` sum exceeds
`1`. -/
theorem ollivierRicci_lt_zero_of_exists_adj_sum_gt_one (M : Matroid α) [M.Finite]
    (hrk : 0 < M.rank)
    (hex : ∃ S T : M.BasisSet, (Matroid.BasisSet.basisExchangeGraph M).Adj S T ∧
      1 < ∑ u ∈ exchangeJFinset M S T,
        (((exchangeA M S T u).ncard : ℝ) / ((M.upNeighbors S.val u).ncard : ℝ) -
          1 / ((M.upNeighbors T.val u).ncard : ℝ))) :
    Kernel.ollivierRicci (Matroid.BasisSet.basisExchangeGraph M) (M.basisExchangeWalk hrk) < 0 :=
  let ⟨_, _, hadj, hsum⟩ := hex
  ollivierRicci_lt_zero_of_sum_gt_one M hrk hadj hsum

end NegativeCurvatureCriterion

end Papers.arxiv_2509_18510
