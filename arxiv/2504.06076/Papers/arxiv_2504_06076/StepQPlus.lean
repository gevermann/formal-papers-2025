module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Mubayi, Nicholas Spanier,
   "$K_4^-$-free triple systems without large stars in the complement", arXiv:2504.06076 (v1),
   https://arxiv.org/abs/2504.06076v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06076.LightClosure

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Light-Closure Concentration and One-Step Bound for $\mathcal{Q}_{i+1}^+$

This module formalizes, in Lean with standard axioms, coordinate Lipschitz concentration of the
filtered light-closure count `xLight` and the Section 7.5 one-step conditional high-probability
bound on $\neg \mathcal{Q}_{i+1}^+$ for Dhruv Mubayi and Nicholas Spanier,
*"$K_4^-$-free triple systems without large stars in the complement"* (`arXiv:2504.06076v1`).

## Main declarations

- **Coordinate sensitivity and concentration of `xLight`**: `cLight`, `cLight_le_max`,
  `xLight_coord_diff_le`, `sum_cLight_sq_mul_stepCoinParam_le`, `prob_xLight_ge_add_le`,
  `prob_xLight_le_sub_le`.
- **Section 7.5 (`¬ eventQPlus`)**: `eventQPlusEq`, `eventQPlus_of_eventQPlusEq`,
  `stepCoin_not_eventQPlus_le`, `cond_real_not_eventQPlus_le_rpow`.

## Source correspondence

- Section 7.5 (`main.tex` lines 1076–1145): `eventQPlusEq`, `eventQPlus_of_eventQPlusEq`,
  `stepCoin_not_eventQPlus_le`, `cond_real_not_eventQPlus_le_rpow`.
- Section 7.7.1 (`main.tex` lines 1209–1231): `prob_xLight_ge_add_le`, `prob_xLight_le_sub_le`.

## Formalization Notes

- In `arXiv:2504.06076v1`, Section 7.5 (`main.tex` lines 1097–1109) invokes $\mathcal{N}_i^+$
  (`main.tex` line 515), which fails at step `1` with probability tending to `1`
  (`tendsto_prob_eventNPlusOrig_step_one_zero` in `Process.lean`). Using `xLight` from
  `LightClosure.lean` restores uniform coordinate sensitivity `max 3 (6 * zHeavy)` under
  `eventPPair` (`xLight_coord_diff_le`), proving exponential upper- and lower-tail bounds
  (`prob_xLight_ge_add_le`, `prob_xLight_le_sub_le`) and the one-step bound for
  $\mathcal{Q}_{i+1}^+$ (`stepCoin_not_eventQPlus_le`).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2504_06076

/-! ### 1. Coordinate Sensitivity and Concentration of `xLight` -/

section LightConcentration

private theorem log_ge_of_ceil_exp {C : ℝ} {N : ℕ} (h : Nat.ceil (Real.exp C) ≤ N) :
    C ≤ Real.log (N : ℝ) := by
  simpa using Real.log_le_log (Real.exp_pos C) ((Nat.le_ceil _).trans (by exact_mod_cast h))

private lemma abs_card_filter_notMem_sub_le {α : Type*} [DecidableEq α]
    (S U₁ U₂ D : Finset α)
    (h1 : ∀ f ∈ S, f ∉ U₁ → f ∈ U₂ → f ∈ D)
    (h2 : ∀ f ∈ S, f ∉ U₂ → f ∈ U₁ → f ∈ D) :
    |(#(S.filter (· ∉ U₁)) : ℝ) - (#(S.filter (· ∉ U₂)) : ℝ)| ≤ (#D : ℝ) := by
  have hsub1 : S.filter (· ∉ U₁) ⊆ S.filter (· ∉ U₂) ∪ D := fun f hf ↦ by
    rcases mem_filter.mp hf with ⟨hfS, hf1⟩
    by_cases hf2 : f ∈ U₂
    · exact mem_union_right _ (h1 f hfS hf1 hf2)
    · exact mem_union_left _ (mem_filter.mpr ⟨hfS, hf2⟩)
  have hsub2 : S.filter (· ∉ U₂) ⊆ S.filter (· ∉ U₁) ∪ D := fun f hf ↦ by
    rcases mem_filter.mp hf with ⟨hfS, hf2⟩
    by_cases hf1 : f ∈ U₁
    · exact mem_union_right _ (h2 f hfS hf2 hf1)
    · exact mem_union_left _ (mem_filter.mpr ⟨hfS, hf1⟩)
  have hle1 : (#(S.filter (· ∉ U₁)) : ℝ) ≤ (#(S.filter (· ∉ U₂)) : ℝ) + (#D : ℝ) := by
    exact_mod_cast (card_le_card hsub1).trans (card_union_le _ _)
  have hle2 : (#(S.filter (· ∉ U₂)) : ℝ) ≤ (#(S.filter (· ∉ U₁)) : ℝ) + (#D : ℝ) := by
    exact_mod_cast (card_le_card hsub2).trans (card_union_le _ _)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Coordinate Lipschitz sensitivity function `cLight` for `xLight` on `StepCoin st`. -/
noncomputable def cLight (N i : ℕ) (st : NibbleState N) (A B : Finset (Fin N)) (x : Fin N)
    (m : ℕ) : (↥st.openEdges ⊕ ↥st.openEdges) → ℝ
  | Sum.inl e =>
      min (#(sHat st.picked st.openEdges e.1 ∩ linkEdgesBetween st.openEdges A B x) : ℝ)
        (max 3 (6 * zHeavy N i m))
  | Sum.inr e => if e.1 ∈ linkEdgesBetween st.openEdges A B x then 1 else 0

/-- Definitional unfolding of `cLight`. -/
theorem cLight_def (N i : ℕ) (st : NibbleState N) (A B : Finset (Fin N)) (x : Fin N)
    (m : ℕ) (j : ↥st.openEdges ⊕ ↥st.openEdges) :
    cLight N i st A B x m j =
      match j with
      | Sum.inl e =>
          min (#(sHat st.picked st.openEdges e.1 ∩ linkEdgesBetween st.openEdges A B x) : ℝ)
            (max 3 (6 * zHeavy N i m))
      | Sum.inr e => if e.1 ∈ linkEdgesBetween st.openEdges A B x then 1 else 0 := rfl

/-- Uniform upper bound `cLight N i st A B x m j ≤ max 3 (6 * zHeavy N i m)`. -/
theorem cLight_le_max (N i : ℕ) (st : NibbleState N) (A B : Finset (Fin N)) (x : Fin N)
    (m : ℕ) (j : ↥st.openEdges ⊕ ↥st.openEdges) :
    cLight N i st A B x m j ≤ max 3 (6 * zHeavy N i m) := by
  rcases j with e | e
  · exact min_le_right _ _
  · rw [cLight_def]; dsimp only
    split_ifs
    · exact le_trans (by norm_num) (le_max_left 3 _)
    · exact le_trans (by norm_num) (le_max_left 3 _)

/-- Single-coordinate Lipschitz bound for `xLight` on `StepCoin st`. -/
theorem xLight_coord_diff_le {N i : ℕ} {st : NibbleState N} (hst : IsValidState N st)
    (A B : Finset (Fin N)) (x : Fin N) (m : ℕ) :
    ∀ (j : ↥st.openEdges ⊕ ↥st.openEdges) (z z' : StepCoin st),
      (∀ k, k ≠ j → z k = z' k) →
      |xLight N i st A B x m z - xLight N i st A B x m z'| ≤ cLight N i st A B x m j := by
  intro j z z' hzz
  classical
  rcases j with e | e
  · rw [cLight_def]
    let D : Finset (Finset (Fin N)) :=
      (linkEdgesBetween st.openEdges A B x).filter (fun f ↦ e.1 ∈ sHatLight N i st A B x m f)
    have hcard_abs :
        |xLight N i st A B x m z - xLight N i st A B x m z'| ≤ (#D : ℝ) := by
      rw [xLight_def, xLight_def]
      refine abs_card_filter_notMem_sub_le (linkEdgesBetween st.openEdges A B x) _ _ D ?_ ?_
      · intro f hf hnot hz'_mem
        rcases mem_union.mp hz'_mem with hC1 | hY
        · rcases mem_closedOneLight_iff.mp hC1 with ⟨hfO, e₁, he₁⟩
          rcases mem_inter.mp he₁ with ⟨he₁L, he₁G⟩
          have he₁_eq : e₁ = e.1 := by
            by_contra hne
            rcases mem_gammaFromCoin_iff.mp he₁G with ⟨he₁O, hz'1⟩
            have hβ : (Sum.inl ⟨e₁, he₁O⟩ : ↥st.openEdges ⊕ ↥st.openEdges) ≠ Sum.inl e := fun h ↦
              hne (congrArg Subtype.val (Sum.inl.inj h))
            have hz1 : z (Sum.inl ⟨e₁, he₁O⟩) = true := (hzz _ hβ).trans hz'1
            exact hnot (mem_union_left _ (mem_closedOneLight_iff.mpr
              ⟨hfO, e₁, mem_inter.mpr ⟨he₁L, mem_gammaFromCoin_iff.mpr ⟨he₁O, hz1⟩⟩⟩))
          subst he₁_eq
          exact mem_filter.mpr ⟨hf, he₁L⟩
        · rcases mem_yFromCoin_iff.mp hY with ⟨hfO, hz'1⟩
          have hβ : (Sum.inr ⟨f, hfO⟩ : ↥st.openEdges ⊕ ↥st.openEdges) ≠ Sum.inl e := by
            intro h; cases h
          have hz1 : z (Sum.inr ⟨f, hfO⟩) = true := (hzz _ hβ).trans hz'1
          exact absurd (mem_union_right _ (mem_yFromCoin_iff.mpr ⟨hfO, hz1⟩)) hnot
      · intro f hf hnot hz_mem
        rcases mem_union.mp hz_mem with hC1 | hY
        · rcases mem_closedOneLight_iff.mp hC1 with ⟨hfO, e₁, he₁⟩
          rcases mem_inter.mp he₁ with ⟨he₁L, he₁G⟩
          have he₁_eq : e₁ = e.1 := by
            by_contra hne
            rcases mem_gammaFromCoin_iff.mp he₁G with ⟨he₁O, hz1⟩
            have hβ : (Sum.inl ⟨e₁, he₁O⟩ : ↥st.openEdges ⊕ ↥st.openEdges) ≠ Sum.inl e := fun h ↦
              hne (congrArg Subtype.val (Sum.inl.inj h))
            have hz'1 : z' (Sum.inl ⟨e₁, he₁O⟩) = true := (hzz _ hβ).symm.trans hz1
            exact hnot (mem_union_left _ (mem_closedOneLight_iff.mpr
              ⟨hfO, e₁, mem_inter.mpr ⟨he₁L, mem_gammaFromCoin_iff.mpr ⟨he₁O, hz'1⟩⟩⟩))
          subst he₁_eq
          exact mem_filter.mpr ⟨hf, he₁L⟩
        · rcases mem_yFromCoin_iff.mp hY with ⟨hfO, hz1⟩
          have hβ : (Sum.inr ⟨f, hfO⟩ : ↥st.openEdges ⊕ ↥st.openEdges) ≠ Sum.inl e := by
            intro h; cases h
          have hz'1 : z' (Sum.inr ⟨f, hfO⟩) = true := (hzz _ hβ).symm.trans hz1
          exact absurd (mem_union_right _ (mem_yFromCoin_iff.mpr ⟨hfO, hz'1⟩)) hnot
    have hD_le_sHat : (#D : ℝ) ≤
        (#(sHat st.picked st.openEdges e.1 ∩ linkEdgesBetween st.openEdges A B x) : ℝ) := by
      refine Nat.cast_le.mpr (card_le_card fun f hf ↦ ?_)
      rcases mem_filter.mp hf with ⟨hf_link, hfL⟩
      have hfO : f ∈ st.openEdges := (mem_linkEdgesBetween_iff.mp hf_link).1
      have he_sHat : e.1 ∈ sHat st.picked st.openEdges f :=
        sHatLight_subset_sHat N i st A B x m f hfL
      exact mem_inter.mpr ⟨(mem_sHat_comm e.2 hfO).mpr he_sHat, hf_link⟩
    have hD_le_max : (#D : ℝ) ≤ max 3 (6 * zHeavy N i m) := by
      by_cases hxe : x ∈ e.1
      · have hinner : ∀ (u : Fin N),
            #(((insert u e.1).powersetCard 3).filter (fun f ↦ x ∈ f ∧ f ≠ e.1)) ≤ 2 := by
          intro u
          by_cases hue : u ∈ e.1
          · rw [insert_eq_of_mem hue]
            have he3 : #e.1 = 3 := mem_allTriples_iff.mp (hst.openEdges_subset e.2)
            have hempty : ((e.1.powersetCard 3).filter (fun f ↦ x ∈ f ∧ f ≠ e.1)) = ∅ := by
              rw [filter_eq_empty_iff]
              intro f hf hmem
              have hfe := Finset.eq_of_subset_of_card_le (mem_powersetCard.mp hf).1
                (by rw [he3, (mem_powersetCard.mp hf).2])
              exact hmem.2 hfe
            rw [hempty, card_empty]; omega
          · have he3 : #e.1 = 3 := mem_allTriples_iff.mp (hst.openEdges_subset e.2)
            have hsub : ((insert u e.1).powersetCard 3).filter (fun f ↦ x ∈ f ∧ f ≠ e.1) ⊆
                ((e.1.erase x).image (fun y ↦ {x, u, y})) := by
              intro f hf
              rcases mem_filter.mp hf with ⟨hf3, hxf, hfe⟩
              rcases mem_powersetCard.mp hf3 with ⟨hf_sub, hfc⟩
              have huf : u ∈ f := by
                by_contra hu_not
                have hf_sub_e : f ⊆ e.1 := fun t ht ↦ (mem_insert.mp (hf_sub ht)).resolve_left
                  fun htu ↦ hu_not (htu ▸ ht)
                exact hfe (eq_of_subset_of_card_le hf_sub_e (by rw [he3, hfc]))
              have hux : u ≠ x := fun h ↦ hue (h ▸ hxe)
              obtain ⟨y, hy⟩ := (card_eq_one (s := f \ {x, u})).mp
                (by rw [card_sdiff_of_subset (insert_subset_iff.mpr
                  ⟨hxf, singleton_subset_iff.mpr huf⟩), hfc, card_pair hux.symm])
              rcases mem_sdiff.mp (hy ▸ mem_singleton_self y) with ⟨hyf, hy_xu⟩
              have hyx : y ≠ x := fun h ↦ hy_xu (by simp [h])
              have hyu : y ≠ u := fun h ↦ hy_xu (by simp [h])
              have hye : y ∈ e.1 := (mem_insert.mp (hf_sub hyf)).resolve_left hyu
              have hf_eq : f = {x, u, y} := by
                have h3 : #({x, u, y} : Finset (Fin N)) = 3 := by
                  rw [← tripleEdge_def, card_tripleEdge_eq_three_iff]
                  exact ⟨hux.symm, hyx.symm, hyu.symm⟩
                refine (eq_of_subset_of_card_le ?_ (by rw [hfc, h3])).symm
                exact insert_subset_iff.mpr ⟨hxf, insert_subset_iff.mpr
                  ⟨huf, singleton_subset_iff.mpr hyf⟩⟩
              exact mem_image.mpr ⟨y, mem_erase.mpr ⟨hyx, hye⟩, hf_eq.symm⟩
            refine (card_le_card hsub).trans (card_image_le.trans ?_)
            rw [card_erase_of_mem hxe, he3]
        have he3 : #e.1 = 3 := mem_allTriples_iff.mp (hst.openEdges_subset e.2)
        let P_set := e.1.powersetCard 2
        have hP_card : #P_set = 3 := by
          rw [card_powersetCard, he3]; decide
        let P_light := P_set.filter (fun P ↦ P ∉ heavyPairsPicked N i st A B m)
        have hD_sub_light : D ⊆ P_light.biUnion fun P ↦
            (pairSetNeighbors st.picked P ∩ (A ∪ B)).biUnion fun u ↦
              ((insert u e.1).powersetCard 3).filter (fun f ↦ x ∈ f ∧ f ≠ e.1) := by
          intro f hf
          rcases mem_filter.mp hf with ⟨hf_link, heL⟩
          rcases mem_sHatLight_iff.mp heL with ⟨_he_sHat, g, hgP, htr, hlight⟩
          rcases mem_linkEdgesBetween_iff.mp hf_link with ⟨_, hf3, a, haA, b, hbB, rfl⟩
          let P : Finset (Fin N) := g ∩ e.1
          have hlight' : P ∉ heavyPairsPicked N i st A B m := hlight hxe
          obtain ⟨w, hw_not, hun_eq, hwe, _hwg, hge_card⟩ :=
            k4Minus_fourth_vertex_of_tripleEdge hf3 htr
          have hP_mem : P ∈ P_light := mem_filter.mpr
            ⟨mem_powersetCard.mpr ⟨inter_subset_right, hge_card⟩, hlight'⟩
          have hg3 : #g = 3 := mem_allTriples_iff.mp (hst.picked_subset hgP)
          obtain ⟨u, hu⟩ := (card_eq_one (s := g \ P)).mp
            (by rw [card_sdiff_of_subset inter_subset_left, hg3, hge_card])
          rcases mem_sdiff.mp (hu ▸ mem_singleton_self u) with ⟨hug, hu_not_P⟩
          have hu_not_e : u ∉ e.1 := fun hue ↦ hu_not_P (mem_inter.mpr ⟨hug, hue⟩)
          have hins_uP : insert u P = g := by
            refine eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hug, inter_subset_left⟩) ?_
            rw [card_insert_of_notMem hu_not_P, hge_card, hg3]
          have hu_in_un : u ∈ ({x, a, b} : Finset (Fin N)) ∪ e.1 ∪ g := subset_union_right hug
          rw [hun_eq] at hu_in_un
          have he_sub4 : e.1 ⊆ {x, a, b, w} := fun t ht ↦
            hun_eq ▸ subset_union_left (subset_union_right ht)
          have h4_eq_ins : ({x, a, b, w} : Finset (Fin N)) = insert u e.1 := by
            have h_ins_sub : insert u e.1 ⊆ {x, a, b, w} :=
              insert_subset_iff.mpr ⟨hu_in_un, he_sub4⟩
            have h4 : #({x, a, b, w} : Finset (Fin N)) = 4 := by
              have hins : ({x, a, b, w} : Finset (Fin N)) = insert w {x, a, b} := by
                ext t; simp only [mem_insert, mem_singleton]; tauto
              rw [hins, card_insert_of_notMem hw_not, hf3]
            have hins_card : #(insert u e.1) = 4 := by
              rw [card_insert_of_notMem hu_not_e, he3]
            exact (eq_of_subset_of_card_le h_ins_sub (by rw [h4, hins_card])).symm
          have hu_in_ab : u ∈ A ∪ B := by
            simp only [mem_insert, mem_singleton] at hu_in_un
            rcases hu_in_un with rfl | rfl | rfl | rfl
            · exact absurd hxe hu_not_e
            · exact mem_union_left B haA
            · exact mem_union_right A hbB
            · exact absurd hwe hu_not_e
          have hu_mem : u ∈ pairSetNeighbors st.picked P ∩ (A ∪ B) :=
            mem_inter.mpr ⟨mem_pairSetNeighbors_iff.mpr ⟨hu_not_P, hins_uP.symm ▸ hgP⟩, hu_in_ab⟩
          have hf_sub_ins : ({x, a, b} : Finset (Fin N)) ⊆ insert u e.1 := fun t ht ↦ by
            rw [← h4_eq_ins]; simp only [mem_insert, mem_singleton] at ht ⊢; tauto
          have hfe_ne : ({x, a, b} : Finset (Fin N)) ≠ e.1 := (isK4MinusTriple_iff.mp htr).2.2.2.1
          exact mem_biUnion.mpr ⟨P, hP_mem, mem_biUnion.mpr ⟨u, hu_mem,
            mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hf_sub_ins, hf3⟩, by simp, hfe_ne⟩⟩⟩
        have hP_light_card : (#P_light : ℝ) ≤ 3 := by
          have : #P_light ≤ #P_set := card_le_card (filter_subset _ _)
          rw [hP_card] at this
          exact_mod_cast this
        have hP_not_heavy : ∀ P ∈ P_light,
            (#(pairSetNeighbors st.picked P ∩ (A ∪ B)) : ℝ) ≤ zHeavy N i m := by
          intro P hP
          rcases mem_filter.mp hP with ⟨hPP, hnot⟩
          have hP2 : #P = 2 := (mem_powersetCard.mp hPP).2
          by_contra! hgt
          exact hnot (mem_heavyPairsPicked_iff.mpr ⟨hP2, hgt.le⟩)
        have hcard_D_nat : #D ≤ ∑ P ∈ P_light,
            #(pairSetNeighbors st.picked P ∩ (A ∪ B)) * 2 := by
          refine (card_le_card hD_sub_light).trans (card_biUnion_le.trans ?_)
          refine sum_le_sum fun P hP ↦ card_biUnion_le.trans ?_
          refine (sum_le_sum fun u _ ↦ hinner u).trans_eq ?_
          rw [sum_const, smul_eq_mul]
        have hcard_D_R : (#D : ℝ) ≤ ∑ P ∈ P_light,
            (#(pairSetNeighbors st.picked P ∩ (A ∪ B)) : ℝ) * 2 := by
          exact_mod_cast hcard_D_nat
        have hsum_bound : ∑ P ∈ P_light,
            (#(pairSetNeighbors st.picked P ∩ (A ∪ B)) : ℝ) * 2 ≤
            (#P_light : ℝ) * (zHeavy N i m * 2) := by
          refine (sum_le_sum fun P hP ↦ mul_le_mul_of_nonneg_right (hP_not_heavy P hP)
            zero_le_two).trans_eq ?_
          rw [sum_const, nsmul_eq_mul]
        have hz_nn : 0 ≤ zHeavy N i m := by
          rw [zHeavy_def]
          exact mul_nonneg (mul_nonneg (pow_nonneg (sigmaParam_nonneg N) 4)
            (pow_nonneg (qTraj_nonneg N i) 2)) (Nat.cast_nonneg m)
        have h6z : (#D : ℝ) ≤ 6 * zHeavy N i m := by
          have h1 := hcard_D_R.trans hsum_bound
          have h2 := mul_le_mul_of_nonneg_right hP_light_card
            (by positivity : 0 ≤ zHeavy N i m * 2)
          linarith
        exact h6z.trans (le_max_right _ _)
      · have he3 : #e.1 = 3 := mem_allTriples_iff.mp (hst.openEdges_subset e.2)
        have hD_sub_3 : D ⊆ ((insert x e.1).powersetCard 3).filter (fun f ↦ x ∈ f) := by
          intro f hf
          rcases mem_filter.mp hf with ⟨hf_link, heL⟩
          rcases mem_sHatLight_iff.mp heL with ⟨he_sHat, _⟩
          rcases mem_sHat_iff.mp he_sHat with ⟨_, g, _, htr⟩
          rcases mem_linkEdgesBetween_iff.mp hf_link with ⟨_, hf3, a, _, b, _, rfl⟩
          obtain ⟨w, hw_not, hun_eq, _, _, _⟩ :=
            k4Minus_fourth_vertex_of_tripleEdge hf3 htr
          have h4_eq : ({x, a, b} : Finset (Fin N)) ∪ e.1 ∪ g = insert x e.1 := by
            have hins_sub : insert x e.1 ⊆ {x, a, b, w} := by
              refine insert_subset_iff.mpr ⟨by simp, fun t ht ↦ ?_⟩
              exact hun_eq ▸ subset_union_left (subset_union_right ht)
            have h4_1 : #({x, a, b, w} : Finset (Fin N)) = 4 := by
              have hins : ({x, a, b, w} : Finset (Fin N)) = insert w {x, a, b} := by
                ext t; simp only [mem_insert, mem_singleton]; tauto
              rw [hins, card_insert_of_notMem hw_not, hf3]
            have h4_2 : #(insert x e.1) = 4 := by
              rw [card_insert_of_notMem hxe, he3]
            exact hun_eq.trans (eq_of_subset_of_card_le hins_sub (by rw [h4_1, h4_2])).symm
          have hf_sub : ({x, a, b} : Finset (Fin N)) ⊆ insert x e.1 := fun t ht ↦ by
            rw [← h4_eq]
            exact subset_union_left (subset_union_left ht)
          exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hf_sub, hf3⟩, by simp⟩
        have hsub_img : (((insert x e.1).powersetCard 3).filter (fun f ↦ x ∈ f)) ⊆
            (e.1.powersetCard 2).image (insert x) := by
          intro f hf
          rcases mem_filter.mp hf with ⟨hf3, hxf⟩
          rcases mem_powersetCard.mp hf3 with ⟨hf_sub, hfc⟩
          refine mem_image.mpr ⟨f.erase x, mem_powersetCard.mpr ⟨fun t ht ↦ ?_, ?_⟩,
            insert_erase hxf⟩
          · rcases mem_erase.mp ht with ⟨htx, htf⟩
            exact (mem_insert.mp (hf_sub htf)).resolve_left htx
          · rw [card_erase_of_mem hxf, hfc]
        have h3_nat : #D ≤ 3 := by
          refine (card_le_card (hD_sub_3.trans hsub_img)).trans (card_image_le.trans ?_)
          rw [card_powersetCard, he3]; decide
        have h3_R : (#D : ℝ) ≤ 3 := by exact_mod_cast h3_nat
        exact h3_R.trans (le_max_left _ _)
    exact hcard_abs.trans (le_min hD_le_sHat hD_le_max)
  · rw [cLight_def]; dsimp only
    let D : Finset (Finset (Fin N)) :=
      if e.1 ∈ linkEdgesBetween st.openEdges A B x then {e.1} else ∅
    have hD_card : (#D : ℝ) = if e.1 ∈ linkEdgesBetween st.openEdges A B x then 1 else 0 := by
      dsimp only [D]; split_ifs <;> simp
    rw [← hD_card, xLight_def, xLight_def]
    refine abs_card_filter_notMem_sub_le (linkEdgesBetween st.openEdges A B x) _ _ D ?_ ?_
    · intro f hf hnot hz'_mem
      rcases mem_union.mp hz'_mem with hC1 | hY
      · rcases mem_closedOneLight_iff.mp hC1 with ⟨hfO, e₁, he₁⟩
        rcases mem_inter.mp he₁ with ⟨he₁L, he₁G⟩
        rcases mem_gammaFromCoin_iff.mp he₁G with ⟨he₁O, hz'1⟩
        have hβ : (Sum.inl ⟨e₁, he₁O⟩ : ↥st.openEdges ⊕ ↥st.openEdges) ≠ Sum.inr e := by
          intro h; cases h
        have hz1 : z (Sum.inl ⟨e₁, he₁O⟩) = true := (hzz _ hβ).trans hz'1
        exact absurd (mem_union_left _ (mem_closedOneLight_iff.mpr
          ⟨hfO, e₁, mem_inter.mpr ⟨he₁L, mem_gammaFromCoin_iff.mpr ⟨he₁O, hz1⟩⟩⟩)) hnot
      · rcases mem_yFromCoin_iff.mp hY with ⟨hfO, hz1⟩
        have hfe : f = e.1 := by
          by_contra hne
          have hβ : (Sum.inr ⟨f, hfO⟩ : ↥st.openEdges ⊕ ↥st.openEdges) ≠ Sum.inr e := fun h ↦
            hne (congrArg Subtype.val (Sum.inr.inj h))
          have hz_eq : z (Sum.inr ⟨f, hfO⟩) = true := (hzz _ hβ).trans hz1
          exact hnot (mem_union_right _ (mem_yFromCoin_iff.mpr ⟨hfO, hz_eq⟩))
        subst hfe
        dsimp only [D]; simp [hf]
    · intro f hf hnot hz_mem
      rcases mem_union.mp hz_mem with hC1 | hY
      · rcases mem_closedOneLight_iff.mp hC1 with ⟨hfO, e₁, he₁⟩
        rcases mem_inter.mp he₁ with ⟨he₁L, he₁G⟩
        rcases mem_gammaFromCoin_iff.mp he₁G with ⟨he₁O, hz1⟩
        have hβ : (Sum.inl ⟨e₁, he₁O⟩ : ↥st.openEdges ⊕ ↥st.openEdges) ≠ Sum.inr e := by
          intro h; cases h
        have hz_eq : z' (Sum.inl ⟨e₁, he₁O⟩) = true := (hzz _ hβ).symm.trans hz1
        exact absurd (mem_union_left _ (mem_closedOneLight_iff.mpr
          ⟨hfO, e₁, mem_inter.mpr ⟨he₁L, mem_gammaFromCoin_iff.mpr ⟨he₁O, hz_eq⟩⟩⟩)) hnot
      · rcases mem_yFromCoin_iff.mp hY with ⟨hfO, hz1⟩
        have hfe : f = e.1 := by
          by_contra hne
          have hβ : (Sum.inr ⟨f, hfO⟩ : ↥st.openEdges ⊕ ↥st.openEdges) ≠ Sum.inr e := fun h ↦
            hne (congrArg Subtype.val (Sum.inr.inj h))
          have hz_eq : z' (Sum.inr ⟨f, hfO⟩) = true := (hzz _ hβ).symm.trans hz1
          exact hnot (mem_union_right _ (mem_yFromCoin_iff.mpr ⟨hfO, hz_eq⟩))
        subst hfe
        dsimp only [D]; simp [hf]

/-- Variance-proxy upper bound `∑ cLight(α)^2 * p_α ≤ 40 * σ^5 * q_i^4 * π_i * m^3` under `eventP`
and `eventQPlus`. -/
theorem sum_cLight_sq_mul_stepCoinParam_le {Cmin : ℝ} (hCmin : 0 < Cmin) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃β : ℝ⦄, β ∈ Set.Icc (0 : ℝ) betaZero →
      ∀ ⦃n m i : ℕ⦄, Cmin * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) →
      sParamBeta β (n : ℝ) N ≤ (m : ℝ) → i ≤ stepCount β N →
      ∀ ⦃st : NibbleState N⦄, IsValidState N st → eventP N i st → eventQPlus β n N i st →
      ∀ ⦃A B : Finset (Fin N)⦄, Disjoint A B → #A = m → #B = m → ∀ x : Fin N, x ∉ A ∪ B →
        ∑ α : ↥st.openEdges ⊕ ↥st.openEdges,
          (cLight N i st A B x m α) ^ 2 * (stepCoinParam N i st α : ℝ) ≤
          40 * (sigmaParam N) ^ 5 * (qTraj N i) ^ 4 * piTraj N i * (m : ℝ) ^ 3 := by
  obtain ⟨N₁, hN₁⟩ := pHatParam_le_qTraj (β := betaZero) betaZero_pos.le
    (by rw [betaZero_def]; norm_num)
  obtain ⟨N₂, hN₂⟩ := rpow_neg_sub_inv_200_le_qTraj
  obtain ⟨N₃, hN₃⟩ := const_mul_log_le_rpow_of_large (1 / Cmin) (1 / 10 : ℝ) (by norm_num) 20
  refine ⟨max (max N₁ N₂) N₃ + 33, fun N hN β hβ n m i hn hm hi st hst hP hQP
      A B hAB hA hB x hx ↦ ?_⟩
  have hN33 : 33 ≤ N := by omega
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 2 ≤ N))
  have hlog_ge1 : 1 ≤ Real.log (N : ℝ) := by
    have hexp : Real.exp 1 ≤ (N : ℝ) :=
      Real.exp_one_lt_d9.le.trans (by linarith [show (33 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN33])
    simpa using Real.log_le_log (Real.exp_pos 1) hexp
  have hi_beta0 : i ≤ stepCount betaZero N :=
    hi.trans (Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hN_ge1 hβ.2))
  have hn_pos : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) hn
  have hm_pos_r : 0 < (m : ℝ) :=
    lt_of_lt_of_le (sParamBeta_pos β hn_pos (by omega)) hm
  have hm_pos : 0 < m := by exact_mod_cast hm_pos_r
  have hσ_pos : 0 < sigmaParam N := sigmaParam_pos (by omega)
  have hq_pos : 0 < qTraj N i := qTraj_pos N i
  have hpi_ge_σ : sigmaParam N ≤ piTraj N i := by
    simpa [piTraj_zero] using monotone_piTraj N (Nat.zero_le i)
  have hlink_card : (#(linkEdgesBetween st.openEdges A B x) : ℝ) ≤ qTraj N i * (m : ℝ) ^ 2 := by
    have h1 := hQP A B x hAB (by rw [hA]; exact hm) (by rw [hB]; exact hm) hx
    rw [hA, hB] at h1
    exact h1.trans_eq (by ring)
  have hN2_le : N₂ ≤ N := by omega
  have hqi := hN₂ hN2_le hβ hi
  have hqI := hN₂ hN2_le hβ le_rfl
  have hN3_le : N₃ ≤ N := by omega
  have hlog20 := hN₃ hN3_le
  have hlog16 : (1 / Cmin) * (Real.log (N : ℝ)) ^ 16 ≤ (N : ℝ) ^ (1 / 10 : ℝ) := by
    have hpow : (Real.log (N : ℝ)) ^ 16 ≤ (Real.log (N : ℝ)) ^ 20 :=
      pow_le_pow_right₀ hlog_ge1 (by norm_num)
    exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans hlog20
  have h_sqrt_n : Cmin * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) := by
    have h1 : Real.sqrt (N : ℝ) ≤ Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_right hN_pos.le hlog_ge1)
    rw [Real.sqrt_eq_rpow] at h1
    exact (mul_le_mul_of_nonneg_left h1 hCmin.le).trans hn
  have hqI2 : (N : ℝ) ^ (-2 * β - 1 / 100) ≤ (qTraj N (stepCount β N)) ^ 2 := by
    have hp := pow_le_pow_left₀ (Real.rpow_nonneg hN_pos.le _) hqI 2
    rw [← Real.rpow_natCast ((N : ℝ) ^ (-β - 1 / 200)) 2, ← Real.rpow_mul hN_pos.le] at hp
    exact hp.trans_eq' (by congr 1; ring)
  have hqi2 : (N : ℝ) ^ (-2 * β - 1 / 100) ≤ (qTraj N i) ^ 2 := by
    have hp := pow_le_pow_left₀ (Real.rpow_nonneg hN_pos.le _) hqi 2
    rw [← Real.rpow_natCast ((N : ℝ) ^ (-β - 1 / 200)) 2, ← Real.rpow_mul hN_pos.le] at hp
    exact hp.trans_eq' (by congr 1; ring)
  have hβ_le : β ≤ 1 / 100 := by linarith [betaZero_def ▸ hβ.2]
  have hzHeavy_ge_one : 1 ≤ zHeavy N i m := by
    have hm_low : (sigmaParam N) ^ 4 * (qTraj N (stepCount β N)) ^ 2 * (n : ℝ) ≤ (m : ℝ) := by
      rw [sParamBeta_def, sParam_def] at hm; linarith
    have hpow_low : Cmin * (N : ℝ) ^ (1 / 2 - 4 * β - 3 / 100 : ℝ) ≤
        (qTraj N i) ^ 2 * (qTraj N (stepCount β N)) ^ 2 * (n : ℝ) := by
      have h_exp : (N : ℝ) ^ (1 / 2 - 4 * β - 3 / 100 : ℝ) ≤
          (N : ℝ) ^ (-2 * β - 1 / 100) * (N : ℝ) ^ (-2 * β - 1 / 100) *
            (N : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
        exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
      calc Cmin * (N : ℝ) ^ (1 / 2 - 4 * β - 3 / 100 : ℝ)
          ≤ Cmin * ((N : ℝ) ^ (-2 * β - 1 / 100) * (N : ℝ) ^ (-2 * β - 1 / 100) *
              (N : ℝ) ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left h_exp hCmin.le
        _ = (N : ℝ) ^ (-2 * β - 1 / 100) * (N : ℝ) ^ (-2 * β - 1 / 100) *
              (Cmin * (N : ℝ) ^ (1 / 2 : ℝ)) := by ring
        _ ≤ (qTraj N i) ^ 2 * (qTraj N (stepCount β N)) ^ 2 * (n : ℝ) := by
            have h12 := mul_le_mul hqi2 hqI2 (Real.rpow_nonneg hN_pos.le _)
              (pow_nonneg (qTraj_nonneg N i) 2)
            exact mul_le_mul h12 h_sqrt_n (by positivity)
              (mul_nonneg (pow_nonneg (qTraj_nonneg N i) 2) (pow_nonneg (qTraj_nonneg N _) 2))
    have hlog_16_C : (Real.log (N : ℝ)) ^ 16 ≤ Cmin * (N : ℝ) ^ (1 / 10 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hlog16 hCmin.le
      rwa [← mul_assoc, mul_one_div_cancel hCmin.ne', one_mul] at h1
    have h_exp_ge : (N : ℝ) ^ (1 / 10 : ℝ) ≤ (N : ℝ) ^ (1 / 2 - 4 * β - 3 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    have h16_le : (Real.log (N : ℝ)) ^ 16 ≤
        (qTraj N i) ^ 2 * (qTraj N (stepCount β N)) ^ 2 * (n : ℝ) :=
      hlog_16_C.trans ((mul_le_mul_of_nonneg_left h_exp_ge hCmin.le).trans hpow_low)
    rw [zHeavy_def]
    have h1 : (sigmaParam N) ^ 8 * (qTraj N i) ^ 2 *
        ((qTraj N (stepCount β N)) ^ 2 * (n : ℝ)) ≤
        (sigmaParam N) ^ 4 * (qTraj N i) ^ 2 * (m : ℝ) := by
      have hm_le := mul_le_mul_of_nonneg_left hm_low
        (mul_nonneg (pow_nonneg (sigmaParam_nonneg N) 4) (pow_nonneg (qTraj_nonneg N i) 2))
      exact hm_le.trans_eq' (by ring)
    have hσ8 : (sigmaParam N) ^ 8 = ((Real.log (N : ℝ)) ^ 16)⁻¹ := by
      rw [sigmaParam_def, one_div, inv_pow, ← pow_mul]
    have h_ge1 : 1 ≤ (sigmaParam N) ^ 8 * (qTraj N i) ^ 2 *
        ((qTraj N (stepCount β N)) ^ 2 * (n : ℝ)) := by
      rw [hσ8, show ((Real.log (N : ℝ)) ^ 16)⁻¹ * (qTraj N i) ^ 2 *
          ((qTraj N (stepCount β N)) ^ 2 * (n : ℝ)) =
        ((qTraj N i) ^ 2 * (qTraj N (stepCount β N)) ^ 2 * (n : ℝ)) /
          (Real.log (N : ℝ)) ^ 16 by ring,
        one_le_div (pow_pos hlog_pos 16)]
      exact h16_le
    exact h_ge1.trans h1
  have hm_ge_inv : 1 ≤ (sigmaParam N) ^ 6 * (qTraj N i) ^ 2 * (m : ℝ) := by
    have hm_low : (sigmaParam N) ^ 4 * (qTraj N (stepCount β N)) ^ 2 * (n : ℝ) ≤ (m : ℝ) := by
      rw [sParamBeta_def, sParam_def] at hm; linarith
    have h_exp : (N : ℝ) ^ (1 / 10 : ℝ) ≤
        (N : ℝ) ^ (-2 * β - 1 / 100) * (N : ℝ) ^ (-2 * β - 1 / 100) * (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
      exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith [hβ.1])
    have hlog_20_C : (Real.log (N : ℝ)) ^ 20 ≤ Cmin * (N : ℝ) ^ (1 / 10 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hlog20 hCmin.le
      rwa [← mul_assoc, mul_one_div_cancel hCmin.ne', one_mul] at h1
    have h20_le : (Real.log (N : ℝ)) ^ 20 ≤
        (qTraj N i) ^ 2 * (qTraj N (stepCount β N)) ^ 2 * (n : ℝ) := by
      calc (Real.log (N : ℝ)) ^ 20
          ≤ Cmin * (N : ℝ) ^ (1 / 10 : ℝ) := hlog_20_C
        _ ≤ Cmin * ((N : ℝ) ^ (-2 * β - 1 / 100) * (N : ℝ) ^ (-2 * β - 1 / 100) *
              (N : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left h_exp hCmin.le
        _ = (N : ℝ) ^ (-2 * β - 1 / 100) * (N : ℝ) ^ (-2 * β - 1 / 100) *
              (Cmin * (N : ℝ) ^ (1 / 2 : ℝ)) := by ring
        _ ≤ (qTraj N i) ^ 2 * (qTraj N (stepCount β N)) ^ 2 * (n : ℝ) := by
            have h12 := mul_le_mul hqi2 hqI2 (Real.rpow_nonneg hN_pos.le _)
              (pow_nonneg (qTraj_nonneg N i) 2)
            exact mul_le_mul h12 h_sqrt_n (by positivity)
              (mul_nonneg (pow_nonneg (qTraj_nonneg N i) 2) (pow_nonneg (qTraj_nonneg N _) 2))
    have hσ10 : (sigmaParam N) ^ 10 = ((Real.log (N : ℝ)) ^ 20)⁻¹ := by
      rw [sigmaParam_def, one_div, inv_pow, ← pow_mul]
    have h_ge1 : 1 ≤ (sigmaParam N) ^ 10 * (qTraj N i) ^ 2 *
        ((qTraj N (stepCount β N)) ^ 2 * (n : ℝ)) := by
      rw [hσ10, show ((Real.log (N : ℝ)) ^ 20)⁻¹ * (qTraj N i) ^ 2 *
          ((qTraj N (stepCount β N)) ^ 2 * (n : ℝ)) =
        ((qTraj N i) ^ 2 * (qTraj N (stepCount β N)) ^ 2 * (n : ℝ)) /
          (Real.log (N : ℝ)) ^ 20 by ring,
        one_le_div (pow_pos hlog_pos 20)]
      exact h20_le
    refine h_ge1.trans ?_
    have hm_le := mul_le_mul_of_nonneg_left hm_low
      (mul_nonneg (pow_nonneg (sigmaParam_nonneg N) 6) (pow_nonneg (qTraj_nonneg N i) 2))
    exact hm_le.trans_eq' (by ring)
  have hsum_split :
      (∑ α : ↥st.openEdges ⊕ ↥st.openEdges,
        (cLight N i st A B x m α) ^ 2 * (stepCoinParam N i st α : ℝ)) =
      (∑ e : ↥st.openEdges,
        (cLight N i st A B x m (Sum.inl e)) ^ 2 * (stepCoinParam N i st (Sum.inl e) : ℝ)) +
      (∑ e : ↥st.openEdges,
        (cLight N i st A B x m (Sum.inr e)) ^ 2 * (stepCoinParam N i st (Sum.inr e) : ℝ)) :=
    Fintype.sum_sum_type _
  have hmax_le : max 3 (6 * zHeavy N i m) ≤ 6 * zHeavy N i m :=
    max_le (by linarith) le_rfl
  have h_inl_term : ∀ e : ↥st.openEdges,
      (cLight N i st A B x m (Sum.inl e)) ^ 2 * (stepCoinParam N i st (Sum.inl e) : ℝ) ≤
        6 * zHeavy N i m * probParam N *
          (#(sHat st.picked st.openEdges e.1 ∩ linkEdgesBetween st.openEdges A B x) : ℝ) := by
    intro e
    rw [coe_stepCoinParam_inl (by omega)]
    have h1 : cLight N i st A B x m (Sum.inl e) ≤ 6 * zHeavy N i m :=
      (min_le_right _ _).trans hmax_le
    have h2 : cLight N i st A B x m (Sum.inl e) ≤
        (#(sHat st.picked st.openEdges e.1 ∩ linkEdgesBetween st.openEdges A B x) : ℝ) :=
      min_le_left _ _
    have hc_nn : 0 ≤ cLight N i st A B x m (Sum.inl e) := by
      rw [cLight_def]; dsimp only
      exact le_min (Nat.cast_nonneg _) (le_trans (by norm_num) (le_max_left 3 _))
    have h6z_nn : 0 ≤ 6 * zHeavy N i m := by linarith
    have hsq : (cLight N i st A B x m (Sum.inl e)) ^ 2 ≤
        6 * zHeavy N i m *
          (#(sHat st.picked st.openEdges e.1 ∩ linkEdgesBetween st.openEdges A B x) : ℝ) := by
      rw [sq]
      exact mul_le_mul h1 h2 hc_nn h6z_nn
    exact (mul_le_mul_of_nonneg_right hsq (probParam_nonneg N)).trans_eq (by ring)
  have h6zp_nn : 0 ≤ 6 * zHeavy N i m * probParam N :=
    mul_nonneg (by linarith) (probParam_nonneg N)
  have h_sum_inl :
      (∑ e : ↥st.openEdges,
        (cLight N i st A B x m (Sum.inl e)) ^ 2 * (stepCoinParam N i st (Sum.inl e) : ℝ)) ≤
      36 * (sigmaParam N) ^ 5 * (qTraj N i) ^ 4 * piTraj N i * (m : ℝ) ^ 3 := by
    have hsum1 :
        (∑ e : ↥st.openEdges,
          (cLight N i st A B x m (Sum.inl e)) ^ 2 * (stepCoinParam N i st (Sum.inl e) : ℝ)) ≤
        6 * zHeavy N i m * probParam N *
          (6 * qTraj N i * piTraj N i * Real.sqrt (N : ℝ) *
            (#(linkEdgesBetween st.openEdges A B x) : ℝ)) := by
      refine (Finset.sum_le_sum fun e _ ↦ h_inl_term e).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ h6zp_nn
      have h_coe :
          (∑ e : ↥st.openEdges,
            (#(sHat st.picked st.openEdges e.1 ∩ linkEdgesBetween st.openEdges A B x) : ℝ)) =
          ∑ e ∈ st.openEdges,
            (#(sHat st.picked st.openEdges e ∩ linkEdgesBetween st.openEdges A B x) : ℝ) :=
        Finset.sum_coe_sort st.openEdges (fun e ↦
          (#(sHat st.picked st.openEdges e ∩ linkEdgesBetween st.openEdges A B x) : ℝ))
      rw [h_coe]
      exact sum_card_sHat_inter_le hst hP (linkEdgesBetween st.openEdges A B x)
    have hsum2 : 6 * zHeavy N i m * probParam N *
          (6 * qTraj N i * piTraj N i * Real.sqrt (N : ℝ) *
            (#(linkEdgesBetween st.openEdges A B x) : ℝ)) ≤
        6 * zHeavy N i m * probParam N *
          (6 * qTraj N i * piTraj N i * Real.sqrt (N : ℝ) * (qTraj N i * (m : ℝ) ^ 2)) := by
      have hpi_nn : 0 ≤ piTraj N i := piTraj_nonneg N i
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlink_card (by positivity)) h6zp_nn
    refine hsum1.trans (hsum2.trans_eq ?_)
    rw [zHeavy_def, probParam_def]
    have hsq_N : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
    field_simp [hsq_N]; ring
  have hN1_le : N₁ ≤ N := by omega
  have h_inr_term : ∀ e : ↥st.openEdges,
      (cLight N i st A B x m (Sum.inr e)) ^ 2 * (stepCoinParam N i st (Sum.inr e) : ℝ) ≤
        if e.1 ∈ linkEdgesBetween st.openEdges A B x then qTraj N i else 0 := by
    intro e
    rw [coe_stepCoinParam_inr (by omega)]
    by_cases he_link : e.1 ∈ linkEdgesBetween st.openEdges A B x
    · simp only [cLight_def, he_link, ↓reduceIte, one_pow, one_mul]
      exact hN₁ hN1_le hi_beta0 _
    · simp only [cLight_def, he_link, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_mul, le_refl]
  have h_sum_inr :
      (∑ e : ↥st.openEdges,
        (cLight N i st A B x m (Sum.inr e)) ^ 2 * (stepCoinParam N i st (Sum.inr e) : ℝ)) ≤
      (#(linkEdgesBetween st.openEdges A B x) : ℝ) * qTraj N i := by
    refine (Finset.sum_le_sum fun e _ ↦ h_inr_term e).trans ?_
    have h_coe :
        (∑ e : ↥st.openEdges, if e.1 ∈ linkEdgesBetween st.openEdges A B x then qTraj N i else 0) =
        ∑ e ∈ st.openEdges, if e ∈ linkEdgesBetween st.openEdges A B x then qTraj N i else 0 :=
      Finset.sum_coe_sort st.openEdges (fun e ↦
        if e ∈ linkEdgesBetween st.openEdges A B x then qTraj N i else 0)
    rw [h_coe, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (fun f hf ↦ (mem_linkEdgesBetween_iff.mp hf).1),
      Finset.sum_const, nsmul_eq_mul]
  have h_inr_le : (#(linkEdgesBetween st.openEdges A B x) : ℝ) * qTraj N i ≤
      (sigmaParam N) ^ 5 * (qTraj N i) ^ 4 * piTraj N i * (m : ℝ) ^ 3 := by
    have h1 : (#(linkEdgesBetween st.openEdges A B x) : ℝ) * qTraj N i ≤
        (qTraj N i) ^ 2 * (m : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hlink_card hq_pos.le
      exact this.trans_eq (by ring)
    have h2 : (qTraj N i) ^ 2 * (m : ℝ) ^ 2 ≤
        ((sigmaParam N) ^ 6 * (qTraj N i) ^ 2 * (m : ℝ)) * ((qTraj N i) ^ 2 * (m : ℝ) ^ 2) := by
      calc (qTraj N i) ^ 2 * (m : ℝ) ^ 2
          = 1 * ((qTraj N i) ^ 2 * (m : ℝ) ^ 2) := (one_mul _).symm
        _ ≤ ((sigmaParam N) ^ 6 * (qTraj N i) ^ 2 * (m : ℝ)) *
              ((qTraj N i) ^ 2 * (m : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hm_ge_inv (by positivity)
    have h3 : ((sigmaParam N) ^ 6 * (qTraj N i) ^ 2 * (m : ℝ)) *
          ((qTraj N i) ^ 2 * (m : ℝ) ^ 2) =
        (sigmaParam N) ^ 5 * (qTraj N i) ^ 4 * sigmaParam N * (m : ℝ) ^ 3 := by ring
    have h4 : (sigmaParam N) ^ 5 * (qTraj N i) ^ 4 * sigmaParam N * (m : ℝ) ^ 3 ≤
        (sigmaParam N) ^ 5 * (qTraj N i) ^ 4 * piTraj N i * (m : ℝ) ^ 3 := by
      gcongr
    exact h1.trans (h2.trans (h3 ▸ h4))
  rw [hsum_split]
  have hpi_nn : 0 ≤ piTraj N i := piTraj_nonneg N i
  linarith [h_sum_inl, h_sum_inr, h_inr_le, show (0 : ℝ) ≤ (sigmaParam N) ^ 5 * (qTraj N i) ^ 4 *
    piTraj N i * (m : ℝ) ^ 3 by positivity]

/-- Exponential super-polynomial upper-tail bound for `xLight`:
`ℙ(xLight ≥ E[xLight] + t) ≤ exp(-t^2 / (80 σ^5 q_i^4 π_i m^3))`. -/
theorem prob_xLight_ge_add_le {Cmin : ℝ} (hCmin : 0 < Cmin) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃β : ℝ⦄, β ∈ Set.Icc (0 : ℝ) betaZero →
      ∀ ⦃n m i : ℕ⦄, Cmin * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) →
      sParamBeta β (n : ℝ) N ≤ (m : ℝ) → i ≤ stepCount β N →
      ∀ ⦃st : NibbleState N⦄, IsValidState N st → eventP N i st → eventQPlus β n N i st →
      ∀ ⦃A B : Finset (Fin N)⦄, Disjoint A B → #A = m → #B = m → ∀ x : Fin N, x ∉ A ∪ B →
      ∀ ⦃t : ℝ⦄, 0 ≤ t →
        (stepCoinMeasure N i st).real
            {z | (∫ u, xLight N i st A B x m u ∂(stepCoinMeasure N i st)) + t ≤
              xLight N i st A B x m z} ≤
          Real.exp (-t ^ 2 / (80 * (sigmaParam N) ^ 5 * (qTraj N i) ^ 4 *
            piTraj N i * (m : ℝ) ^ 3)) := by
  obtain ⟨N₀, hN₀⟩ := sum_cLight_sq_mul_stepCoinParam_le hCmin
  refine ⟨N₀, fun N hN β hβ n m i hn hm hi st hst hP hQP A B hAB hA hB x hx t ht ↦ ?_⟩
  rw [stepCoinMeasure_def]
  refine (measureReal_ge_add_le_of_antitone_bernoulliPiMeasure (stepCoinParam N i st)
    (antitone_xLight N i st A B x m)
    (xLight_coord_diff_le hst A B x m)
    (hN₀ hN hβ hn hm hi hst hP hQP hAB hA hB x hx) ht).trans_eq ?_
  congr 1; ring

/-- Exponential super-polynomial lower-tail bound for `xLight`:
`ℙ(xLight ≤ E[xLight] - t) ≤ exp(-t^2 / (2 * (40 σ^5 q_i^4 π_i m^3 + C_lip * t)))`
with `C_lip = max 3 (6 * zHeavy N i m)`. -/
theorem prob_xLight_le_sub_le {Cmin : ℝ} (hCmin : 0 < Cmin) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃β : ℝ⦄, β ∈ Set.Icc (0 : ℝ) betaZero →
      ∀ ⦃n m i : ℕ⦄, Cmin * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) →
      sParamBeta β (n : ℝ) N ≤ (m : ℝ) → i ≤ stepCount β N →
      ∀ ⦃st : NibbleState N⦄, IsValidState N st → eventP N i st → eventQPlus β n N i st →
      ∀ ⦃A B : Finset (Fin N)⦄, Disjoint A B → #A = m → #B = m → ∀ x : Fin N, x ∉ A ∪ B →
      ∀ ⦃t : ℝ⦄, 0 ≤ t →
        (stepCoinMeasure N i st).real
            {z | xLight N i st A B x m z ≤
              (∫ u, xLight N i st A B x m u ∂(stepCoinMeasure N i st)) - t} ≤
          Real.exp (-t ^ 2 / (2 * (40 * (sigmaParam N) ^ 5 * (qTraj N i) ^ 4 *
            piTraj N i * (m : ℝ) ^ 3 + max 3 (6 * zHeavy N i m) * t))) := by
  obtain ⟨N₀, hN₀⟩ := sum_cLight_sq_mul_stepCoinParam_le hCmin
  refine ⟨N₀, fun N hN β hβ n m i hn hm hi st hst hP hQP A B hAB hA hB x hx t ht ↦ ?_⟩
  rw [stepCoinMeasure_def]
  exact (measureReal_le_sub_le_bernoulliPiMeasure (stepCoinParam N i st)
    (xLight_coord_diff_le hst A B x m)
    (le_trans (by norm_num) (le_max_left 3 _))
    (cLight_le_max N i st A B x m)
    (hN₀ hN hβ hn hm hi hst hP hQP hAB hA hB x hx) ht).2

end LightConcentration

/-! ### 2. Section 7.5: One-Step Conditional Bound for `\mathcal{Q}_{i+1}^+` -/

section EventQPlusStep

/-- Equal-size restriction `\mathcal{Q}_{i}^{+,=}` of `\mathcal{Q}_i^+` requiring
`|O_i(A, B, x)| ≤ q_i |A| |B|` whenever `Disjoint A B`, `s ≤ #A`, `#A = #B`, and `x ∉ A ∪ B`. -/
def eventQPlusEq (β : ℝ) (n N i : ℕ) (st : NibbleState N) : Prop :=
  ∀ A B : Finset (Fin N), ∀ x : Fin N,
    Disjoint A B → sParamBeta β (n : ℝ) N ≤ (#A : ℝ) → #A = #B → x ∉ A ∪ B →
    (#(linkEdgesBetween st.openEdges A B x) : ℝ) ≤ qTraj N i * (#A : ℝ) * (#B : ℝ)

/-- Definitional unfolding of `eventQPlusEq`. -/
theorem eventQPlusEq_def (β : ℝ) (n N i : ℕ) (st : NibbleState N) :
    eventQPlusEq β n N i st =
      (∀ A B : Finset (Fin N), ∀ x : Fin N,
        Disjoint A B → sParamBeta β (n : ℝ) N ≤ (#A : ℝ) → #A = #B → x ∉ A ∪ B →
        (#(linkEdgesBetween st.openEdges A B x) : ℝ) ≤ qTraj N i * (#A : ℝ) * (#B : ℝ)) := rfl

private theorem eventQPlus_of_eventQPlusEq_ordered {β : ℝ} {n N i : ℕ}
    {st : NibbleState N} (heq : eventQPlusEq β n N i st) :
    ∀ A B : Finset (Fin N), ∀ x : Fin N,
      Disjoint A B → sParamBeta β (n : ℝ) N ≤ (#B : ℝ) → #B ≤ #A → x ∉ A ∪ B →
      (#(linkEdgesBetween st.openEdges A B x) : ℝ) ≤ qTraj N i * (#A : ℝ) * (#B : ℝ) := by
  intro A B x hAB hBs hBA hx
  by_cases hm0 : #B = 0
  · rw [hm0, Nat.cast_zero, mul_zero]
    have hlink0 : linkEdgesBetween st.openEdges A B x = ∅ := by
      ext e; simp only [mem_linkEdgesBetween_iff, notMem_empty, iff_false]
      rintro ⟨_, _, _, _, b, hb, _⟩
      exact (card_eq_zero.mp hm0 ▸ hb) |> notMem_empty b
    simp [hlink0]
  · have hm_pos : 1 ≤ #B := Nat.pos_of_ne_zero hm0
    have havg := choose_mul_card_linkEdgesBetween_eq_sum_powersetCard st.openEdges hAB hx hm_pos
    have havgR : ((#A - 1).choose (#B - 1) : ℝ) * (#(linkEdgesBetween st.openEdges A B x) : ℝ) =
        ∑ A' ∈ A.powersetCard #B, (#(linkEdgesBetween st.openEdges A' B x) : ℝ) := by
      exact_mod_cast havg
    have hsumR : ∑ A' ∈ A.powersetCard #B, (#(linkEdgesBetween st.openEdges A' B x) : ℝ) ≤
        (#(A.powersetCard #B) : ℝ) * (qTraj N i * (#B : ℝ) * (#B : ℝ)) := by
      refine (Finset.sum_le_sum fun A' hA' ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      rcases mem_powersetCard.mp hA' with ⟨hA'sub, hA'card⟩
      have hdisj' : Disjoint A' B := Disjoint.mono_left hA'sub hAB
      have hx' : x ∉ A' ∪ B := fun h ↦ hx (Finset.union_subset_union_left hA'sub h)
      have hA's : sParamBeta β (n : ℝ) N ≤ (#A' : ℝ) := by rwa [hA'card]
      simpa [hA'card] using heq A' B x hdisj' hA's hA'card hx'
    have hcho_pos : (0 : ℝ) < ((#A - 1).choose (#B - 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : #B - 1 ≤ #A - 1)
    have hid_nat : (#A) * ((#A - 1).choose (#B - 1)) = (#A).choose (#B) * (#B) := by
      have h1 := Nat.add_one_mul_choose_eq (#A - 1) (#B - 1)
      have hA1 : (#A - 1) + 1 = #A := by omega
      have hB1 : (#B - 1) + 1 = #B := by omega
      rw [hA1, hB1] at h1
      exact h1
    have hidR : (#A : ℝ) * ((#A - 1).choose (#B - 1) : ℝ) =
        ((#A).choose (#B) : ℝ) * (#B : ℝ) := by
      exact_mod_cast hid_nat
    have hmul : ((#A - 1).choose (#B - 1) : ℝ) * (#(linkEdgesBetween st.openEdges A B x) : ℝ) ≤
        ((#A - 1).choose (#B - 1) : ℝ) * (qTraj N i * (#A : ℝ) * (#B : ℝ)) := by
      calc ((#A - 1).choose (#B - 1) : ℝ) * (#(linkEdgesBetween st.openEdges A B x) : ℝ)
          = ∑ A' ∈ A.powersetCard #B, (#(linkEdgesBetween st.openEdges A' B x) : ℝ) := havgR
        _ ≤ (#(A.powersetCard #B) : ℝ) * (qTraj N i * (#B : ℝ) * (#B : ℝ)) := hsumR
        _ = ((#A).choose (#B) : ℝ) * (#B : ℝ) * (qTraj N i * (#B : ℝ)) := by
            rw [card_powersetCard]; ring
        _ = ((#A : ℝ) * ((#A - 1).choose (#B - 1) : ℝ)) * (qTraj N i * (#B : ℝ)) := by
            rw [hidR]
        _ = ((#A - 1).choose (#B - 1) : ℝ) * (qTraj N i * (#A : ℝ) * (#B : ℝ)) := by ring
    exact le_of_mul_le_mul_left hmul hcho_pos

/-- Reduction of `\mathcal{Q}_i^+` to equal-size subsets `\mathcal{Q}_i^{+,=}` via subset
averaging (`choose_mul_card_linkEdgesBetween_eq_sum_powersetCard`) and symmetry. -/
theorem eventQPlus_of_eventQPlusEq {β : ℝ} {n N i : ℕ} {st : NibbleState N}
    (heq : eventQPlusEq β n N i st) : eventQPlus β n N i st := by
  intro A B x hAB hAs hBs hx
  rcases le_total #B #A with hBA | hAB_card
  · exact eventQPlus_of_eventQPlusEq_ordered heq A B x hAB hBs hBA hx
  · rw [← linkEdgesBetween_comm]
    have h1 := eventQPlus_of_eventQPlusEq_ordered heq B A x hAB.symm hAs hAB_card
      (by rwa [Finset.union_comm])
    exact h1.trans_eq (by ring)

private theorem qPlus_single_tail_le {Cmin : ℝ} (hCmin : 0 < Cmin) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃β : ℝ⦄, β ∈ Set.Icc (0 : ℝ) betaZero →
      ∀ ⦃n m i : ℕ⦄, Cmin * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) →
      sParamBeta β (n : ℝ) N ≤ (m : ℝ) → i ≤ stepCount β N →
      ∀ ⦃st : NibbleState N⦄, IsValidState N st → eventP N i st → eventPPair N i st →
      eventQPlus β n N i st →
      ∀ ⦃A B : Finset (Fin N)⦄, Disjoint A B → #A = m → #B = m → ∀ x : Fin N, x ∉ A ∪ B →
        (stepCoinMeasure N i st).real
            {z | qTraj N (i + 1) * (m : ℝ) ^ 2 <
              (#(linkEdgesBetween (coinToNextState st z).openEdges A B x) : ℝ)} ≤
          Real.exp (-(1 / 20 : ℝ) * (m : ℝ) * (Real.log (N : ℝ)) ^ 3) := by
  obtain ⟨N₁, hN₁⟩ := integral_xLight_bounds hCmin
  obtain ⟨N₂, hN₂⟩ := prob_xLight_ge_add_le hCmin
  refine ⟨max N₁ N₂ + 33,
      fun N hN β hβ n m i hn hm hi st hst hP hPP hQP A B hAB hA hB x hx ↦ ?_⟩
  have hN33 : 33 ≤ N := by omega
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 2 ≤ N))
  have hσ_pos : 0 < sigmaParam N := sigmaParam_pos (by omega)
  have hq_pos : 0 < qTraj N i := qTraj_pos N i
  have hpi_pos : 0 < piTraj N i := piTraj_pos (by omega) i
  have hm_pos : 0 < (m : ℝ) :=
    lt_of_lt_of_le (sParamBeta_pos β (lt_of_lt_of_le (by positivity) hn) (by omega)) hm
  have hN1_le : N₁ ≤ N := by omega
  have hhi_int := (hN₁ hN1_le hβ hn hm hi hst hP hPP hAB hA hB x).2
  have hlink_card : (#(linkEdgesBetween st.openEdges A B x) : ℝ) ≤ qTraj N i * (m : ℝ) ^ 2 := by
    have h1 := hQP A B x hAB (by rw [hA]; exact hm) (by rw [hB]; exact hm) hx
    rw [hA, hB] at h1
    exact h1.trans_eq (by ring)
  by_cases hlow : (#(linkEdgesBetween st.openEdges A B x) : ℝ) ≤ qTraj N (i + 1) * (m : ℝ) ^ 2
  · have hemp : {z : StepCoin st | qTraj N (i + 1) * (m : ℝ) ^ 2 <
        (#(linkEdgesBetween (coinToNextState st z).openEdges A B x) : ℝ)} = ∅ := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hsub : linkEdgesBetween (coinToNextState st z).openEdges A B x ⊆
          linkEdgesBetween st.openEdges A B x := fun f hf ↦ by
        rcases mem_linkEdgesBetween_iff.mp hf with ⟨hfO, hf3, a, ha, b, hb, rfl⟩
        rw [coinToNextState_openEdges] at hfO
        exact mem_linkEdgesBetween_iff.mpr ⟨(mem_sdiff.mp hfO).1, hf3, a, ha, b, hb, rfl⟩
      exact (Nat.cast_le.mpr (card_le_card hsub)).trans hlow
    rw [hemp, measureReal_empty]
    exact (Real.exp_pos _).le
  · push Not at hlow
    have hq_succ_le : qTraj N i ≤ 2 * qTraj N (i + 1) := qTraj_le_two_mul_succ hN33 i
    have hlink_ge_half : (1 / 2 : ℝ) * qTraj N i * (m : ℝ) ^ 2 ≤
        (#(linkEdgesBetween st.openEdges A B x) : ℝ) := by nlinarith
    set L := (#(linkEdgesBetween st.openEdges A B x) : ℝ)
    set t : ℝ := L * (4 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i)
    have ht_nn : 0 ≤ t := by positivity
    have hE_add_t : (∫ u, xLight N i st A B x m u ∂(stepCoinMeasure N i st)) + t ≤
        qTraj N (i + 1) * (m : ℝ) ^ 2 := by
      have h1 : L * (qTraj N (i + 1) / qTraj N i) ≤ qTraj N (i + 1) * (m : ℝ) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right hlink_card
          (div_nonneg (qTraj_nonneg N (i + 1)) hq_pos.le)
        exact hmul.trans_eq (by field_simp [hq_pos.ne'])
      linarith [hhi_int, show L * (qTraj N (i + 1) / qTraj N i -
          4 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i) + t =
        L * (qTraj N (i + 1) / qTraj N i) by ring]
    have hsub_ev : {z : StepCoin st | qTraj N (i + 1) * (m : ℝ) ^ 2 <
        (#(linkEdgesBetween (coinToNextState st z).openEdges A B x) : ℝ)} ⊆
        {z : StepCoin st | (∫ u, xLight N i st A B x m u ∂(stepCoinMeasure N i st)) + t ≤
          xLight N i st A B x m z} := fun z hz ↦ by
      rw [Set.mem_ofPred_eq] at hz ⊢
      have h_open_le : (#(linkEdgesBetween (coinToNextState st z).openEdges A B x) : ℝ) ≤
          x1Count st A B x z := by
        refine Nat.cast_le.mpr (card_le_card fun f hf ↦ ?_)
        rcases mem_linkEdgesBetween_iff.mp hf with ⟨hfO, hf3, a, ha, b, hb, rfl⟩
        rw [coinToNextState_openEdges] at hfO
        rcases mem_sdiff.mp hfO with ⟨hf_open, hf_not⟩
        refine mem_sdiff.mpr ⟨mem_linkEdgesBetween_iff.mpr ⟨hf_open, hf3, a, ha, b, hb, rfl⟩, ?_⟩
        intro hmem
        apply hf_not
        rcases mem_union.mp hmem with hC1 | hY
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hC1))
        · exact mem_union_right _ hY
      exact hE_add_t.trans (hz.le.trans (h_open_le.trans (x1Count_le_xLight N i st A B x m z)))
    have hN2_le : N₂ ≤ N := by omega
    have htail := (measureReal_mono hsub_ev (measure_ne_top _ _)).trans
      (hN₂ hN2_le hβ hn hm hi hst hP hQP hAB hA hB x hx ht_nn)
    refine htail.trans (Real.exp_le_exp.mpr ?_)
    have ht_low : 2 * (sigmaParam N) ^ (3 / 2 : ℝ) * (qTraj N i) ^ 2 * (m : ℝ) ^ 2 ≤ t := by
      have h1 := mul_le_mul_of_nonneg_right hlink_ge_half
        (by positivity : 0 ≤ 4 * (sigmaParam N) ^ (3 / 2 : ℝ) * qTraj N i)
      exact h1.trans_eq' (by ring)
    have ht_sq_low : 4 * (sigmaParam N) ^ 3 * (qTraj N i) ^ 4 * (m : ℝ) ^ 4 ≤ t ^ 2 := by
      have hs := pow_le_pow_left₀ (by positivity) ht_low 2
      have hσ_sq : ((sigmaParam N) ^ (3 / 2 : ℝ)) ^ 2 = (sigmaParam N) ^ 3 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hσ_pos.le]
        norm_num
      have hrew : (2 * (sigmaParam N) ^ (3 / 2 : ℝ) * (qTraj N i) ^ 2 * (m : ℝ) ^ 2) ^ 2 =
          4 * (sigmaParam N) ^ 3 * (qTraj N i) ^ 4 * (m : ℝ) ^ 4 := by
        rw [mul_pow, mul_pow, mul_pow, hσ_sq]; ring
      rwa [hrew] at hs
    have hi_beta0 : i ≤ stepCount betaZero N :=
      hi.trans (Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hN_ge1 hβ.2))
    have hsqrt_pi : Real.sqrt (sigmaParam N) * piTraj N i ≤ 1 :=
      sqrt_sigmaParam_mul_piTraj_le_one betaZero_lt_one.le (by omega) hi_beta0
    have hσ2_pi : (sigmaParam N) ^ 2 * piTraj N i ≤ (sigmaParam N) ^ (3 / 2 : ℝ) := by
      have hσ_eq : (sigmaParam N) ^ 2 =
          (sigmaParam N) ^ (3 / 2 : ℝ) * Real.sqrt (sigmaParam N) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hσ_pos,
          show (3 / 2 : ℝ) + 1 / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]
      rw [hσ_eq, mul_assoc]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hσ_pos.le _) hsqrt_pi
    have hσ_3_2 : (sigmaParam N) ^ (3 / 2 : ℝ) = 1 / (Real.log (N : ℝ)) ^ 3 := by
      rw [sigmaParam_def, one_div, Real.inv_rpow (pow_nonneg hlog_pos.le 2),
        ← Real.rpow_natCast (Real.log (N : ℝ)) 2, ← Real.rpow_mul hlog_pos.le]
      have h3 : ((2 : ℕ) : ℝ) * (3 / 2) = (3 : ℕ) := by norm_num
      rw [h3, Real.rpow_natCast, one_div]
    have hden_pos : 0 < 80 * (sigmaParam N) ^ 5 * (qTraj N i) ^ 4 * piTraj N i * (m : ℝ) ^ 3 := by
      positivity
    have hfrac_low : (1 / 20 : ℝ) * (m : ℝ) * (Real.log (N : ℝ)) ^ 3 ≤
        t ^ 2 / (80 * (sigmaParam N) ^ 5 * (qTraj N i) ^ 4 * piTraj N i * (m : ℝ) ^ 3) := by
      have h1 : (4 * (sigmaParam N) ^ 3 * (qTraj N i) ^ 4 * (m : ℝ) ^ 4) /
          (80 * (sigmaParam N) ^ 5 * (qTraj N i) ^ 4 * piTraj N i * (m : ℝ) ^ 3) ≤
          t ^ 2 / (80 * (sigmaParam N) ^ 5 * (qTraj N i) ^ 4 * piTraj N i * (m : ℝ) ^ 3) :=
        div_le_div_of_nonneg_right ht_sq_low hden_pos.le
      have h2 : (4 * (sigmaParam N) ^ 3 * (qTraj N i) ^ 4 * (m : ℝ) ^ 4) /
          (80 * (sigmaParam N) ^ 5 * (qTraj N i) ^ 4 * piTraj N i * (m : ℝ) ^ 3) =
          (1 / 20 : ℝ) * (m : ℝ) / ((sigmaParam N) ^ 2 * piTraj N i) := by
        field_simp [hσ_pos.ne', hq_pos.ne', hpi_pos.ne', hm_pos.ne']; ring
      have h3 : (1 / 20 : ℝ) * (m : ℝ) * (Real.log (N : ℝ)) ^ 3 ≤
          (1 / 20 : ℝ) * (m : ℝ) / ((sigmaParam N) ^ 2 * piTraj N i) := by
        rw [le_div_iff₀ (by positivity)]
        calc (1 / 20 : ℝ) * (m : ℝ) * (Real.log (N : ℝ)) ^ 3 *
              ((sigmaParam N) ^ 2 * piTraj N i)
            ≤ (1 / 20 : ℝ) * (m : ℝ) * (Real.log (N : ℝ)) ^ 3 *
                (sigmaParam N) ^ (3 / 2 : ℝ) := by
              gcongr
          _ = (1 / 20 : ℝ) * (m : ℝ) := by
              rw [hσ_3_2]; field_simp [(pow_pos hlog_pos 3).ne']
      exact h3.trans (h2 ▸ h1)
    rw [neg_div]
    linarith [hfrac_low]

/-- One-step polynomial tail bound on `¬ eventQPlus`: for `Cmin > 0` and any `K : ℝ`, once `N` is
sufficiently large, for every `β ∈ [0, β_0]`, `Cmin √(N log N) ≤ n`, `i < I`, and `st`
satisfying `IsValidState`, `eventP`, `eventPPair`, and `eventQPlus`,
`(stepCoinMeasure N i st).real {z | ¬ eventQPlus β n N (i + 1) (coinToNextState st z)} ≤
  (N : ℝ) ^ (-K)`. -/
theorem stepCoin_not_eventQPlus_le {Cmin : ℝ} (hCmin : 0 < Cmin) (K : ℝ) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃β : ℝ⦄, β ∈ Set.Icc (0 : ℝ) betaZero →
      ∀ ⦃n i : ℕ⦄, Cmin * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) →
      i < stepCount β N →
      ∀ ⦃st : NibbleState N⦄, IsValidState N st → eventP N i st → eventPPair N i st →
      eventQPlus β n N i st →
        (stepCoinMeasure N i st).real
            {z | ¬ eventQPlus β n N (i + 1) (coinToNextState st z)} ≤ (N : ℝ) ^ (-K) := by
  obtain ⟨N₁, hN₁⟩ := qPlus_single_tail_le hCmin
  obtain ⟨N₂, hN₂⟩ := rpow_neg_sub_inv_200_le_qTraj
  obtain ⟨N₃, hN₃⟩ := const_mul_log_le_rpow_of_large (1 / Cmin) (1 / 10 : ℝ) (by norm_num) 10
  let L_thr : ℝ := max 80 (max (Real.sqrt 80) (40 + 40 * max K 1))
  refine ⟨max (max N₁ N₂) (max N₃ (Nat.ceil (Real.exp L_thr) + 33)),
      fun N hN β hβ n i hn hi st hst hP hPP hQP ↦ ?_⟩
  have hN33 : 33 ≤ N := by
    have := (le_max_right _ _).trans ((le_max_right _ _).trans hN); omega
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 2 ≤ N))
  have hlog_ge_L : L_thr ≤ Real.log (N : ℝ) :=
    log_ge_of_ceil_exp (C := L_thr) (by
      have := (le_max_right _ _).trans ((le_max_right _ _).trans hN); omega)
  have hlog_ge80 : 80 ≤ Real.log (N : ℝ) := (le_max_left _ _).trans hlog_ge_L
  have hlog_ge_K : 40 + 40 * max K 1 ≤ Real.log (N : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hlog_ge_L
  have hn_pos : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) hn
  have h_s_ge_N14 : (N : ℝ) ^ (1 / 4 : ℝ) ≤ sParamBeta β (n : ℝ) N := by
    have hlog10 := hN₃ ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
    have hqI := hN₂ ((le_max_right _ _).trans ((le_max_left _ _).trans hN)) hβ le_rfl
    have hqI2 : (N : ℝ) ^ (-2 * β - 1 / 100) ≤ (qTraj N (stepCount β N)) ^ 2 := by
      have hp := pow_le_pow_left₀ (Real.rpow_nonneg hN_pos.le _) hqI 2
      rw [← Real.rpow_natCast ((N : ℝ) ^ (-β - 1 / 200)) 2, ← Real.rpow_mul hN_pos.le] at hp
      exact hp.trans_eq' (by congr 1; ring)
    have hlog_ge1 : 1 ≤ Real.log (N : ℝ) := by linarith
    have h_sqrt_n : Cmin * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) := by
      have h1 : Real.sqrt (N : ℝ) ≤ Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) :=
        Real.sqrt_le_sqrt (le_mul_of_one_le_right hN_pos.le hlog_ge1)
      rw [Real.sqrt_eq_rpow] at h1
      exact (mul_le_mul_of_nonneg_left h1 hCmin.le).trans hn
    have hlog_8_C : (Real.log (N : ℝ)) ^ 8 ≤ Cmin * (N : ℝ) ^ (1 / 10 : ℝ) := by
      have hpow : (Real.log (N : ℝ)) ^ 8 ≤ (Real.log (N : ℝ)) ^ 10 :=
        pow_le_pow_right₀ hlog_ge1 (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left hlog10 hCmin.le
      rw [← mul_assoc, mul_one_div_cancel hCmin.ne', one_mul] at h2
      exact hpow.trans h2
    have hβ_le : β ≤ 1 / 100 := by linarith [betaZero_def ▸ hβ.2]
    have h_exp : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) ≤
        (N : ℝ) ^ (-2 * β - 1 / 100) * (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
      exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith [hβ.1])
    have hdiv : (Real.log (N : ℝ)) ^ 8 * (N : ℝ) ^ (1 / 4 : ℝ) ≤
        (qTraj N (stepCount β N)) ^ 2 * (n : ℝ) := by
      calc (Real.log (N : ℝ)) ^ 8 * (N : ℝ) ^ (1 / 4 : ℝ)
          ≤ (Cmin * (N : ℝ) ^ (1 / 10 : ℝ)) * (N : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right hlog_8_C (Real.rpow_nonneg hN_pos.le _)
        _ = Cmin * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ)) := by ring
        _ ≤ Cmin * ((N : ℝ) ^ (-2 * β - 1 / 100) * (N : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left h_exp hCmin.le
        _ = (N : ℝ) ^ (-2 * β - 1 / 100) * (Cmin * (N : ℝ) ^ (1 / 2 : ℝ)) := by ring
        _ ≤ (qTraj N (stepCount β N)) ^ 2 * (n : ℝ) :=
            mul_le_mul hqI2 h_sqrt_n (by positivity) (pow_nonneg (qTraj_nonneg N _) 2)
    have hσ4 : (sigmaParam N) ^ 4 = ((Real.log (N : ℝ)) ^ 8)⁻¹ := by
      rw [sigmaParam_def, one_div, inv_pow, ← pow_mul]
    rw [sParamBeta_def, sParam_def, hσ4,
      show (n : ℝ) * ((Real.log (N : ℝ)) ^ 8)⁻¹ * (qTraj N (stepCount β N)) ^ 2 =
        ((qTraj N (stepCount β N)) ^ 2 * (n : ℝ)) / (Real.log (N : ℝ)) ^ 8 by ring,
      le_div_iff₀ (pow_pos hlog_pos 8)]
    exact hdiv.trans_eq' (by ring)
  let I_m : Finset ℕ := Finset.Icc (Nat.ceil (sParamBeta β (n : ℝ) N)) N
  let BadTriple (m : ℕ) : Finset (Fin N × Finset (Fin N) × Finset (Fin N)) :=
    (Finset.univ ×ˢ (((Finset.univ : Finset (Fin N)).powersetCard m) ×ˢ
      ((Finset.univ : Finset (Fin N)).powersetCard m))).filter
      (fun t ↦ Disjoint t.2.1 t.2.2 ∧ t.1 ∉ t.2.1 ∪ t.2.2)
  have hsub_union :
      {z : StepCoin st | ¬ eventQPlus β n N (i + 1) (coinToNextState st z)} ⊆
        ⋃ m ∈ I_m, ⋃ t ∈ BadTriple m,
          {z : StepCoin st | qTraj N (i + 1) * (m : ℝ) ^ 2 <
            (#(linkEdgesBetween (coinToNextState st z).openEdges t.2.1 t.2.2 t.1) : ℝ)} := by
    intro z hz
    rw [Set.mem_ofPred_eq] at hz
    have hnot_eq : ¬ eventQPlusEq β n N (i + 1) (coinToNextState st z) :=
      fun heq ↦ hz (eventQPlus_of_eventQPlusEq heq)
    rw [eventQPlusEq_def] at hnot_eq
    push Not at hnot_eq
    rcases hnot_eq with ⟨A, B, x, hAB, hAs, hAB_card, hx, hgt⟩
    let m := #A
    have hm_ge_s : Nat.ceil (sParamBeta β (n : ℝ) N) ≤ m := Nat.ceil_le.mpr hAs
    have hm_le_N : m ≤ N := (card_le_univ A).trans_eq (Fintype.card_fin N)
    have hm_mem : m ∈ I_m := Finset.mem_Icc.mpr ⟨hm_ge_s, hm_le_N⟩
    have ht_mem : (x, A, B) ∈ BadTriple m := by
      simp only [BadTriple, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨⟨rfl, hAB_card.symm⟩, hAB, hx⟩
    rw [Set.mem_iUnion]
    refine ⟨m, Set.mem_iUnion.mpr ⟨hm_mem, Set.mem_iUnion.mpr
      ⟨(x, A, B), Set.mem_iUnion.mpr ⟨ht_mem, ?_⟩⟩⟩⟩
    rw [Set.mem_ofPred_eq]
    have heq_m : qTraj N (i + 1) * (m : ℝ) ^ 2 =
        qTraj N (i + 1) * (#A : ℝ) * (#B : ℝ) := by
      dsimp only [m]; rw [hAB_card]; ring
    exact heq_m.trans_lt hgt
  have hUnion_le :
      (stepCoinMeasure N i st).real
        {z | ¬ eventQPlus β n N (i + 1) (coinToNextState st z)} ≤
      ∑ m ∈ I_m, ∑ t ∈ BadTriple m,
        (stepCoinMeasure N i st).real
          {z | qTraj N (i + 1) * (m : ℝ) ^ 2 <
            (#(linkEdgesBetween (coinToNextState st z).openEdges t.2.1 t.2.2 t.1) : ℝ)} := by
    refine (measureReal_mono hsub_union (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le I_m _).trans ?_)
    exact Finset.sum_le_sum fun m _ ↦ measureReal_biUnion_finset_le (BadTriple m) _
  have hterm_le : ∀ m ∈ I_m, ∑ t ∈ BadTriple m,
      (stepCoinMeasure N i st).real
        {z | qTraj N (i + 1) * (m : ℝ) ^ 2 <
          (#(linkEdgesBetween (coinToNextState st z).openEdges t.2.1 t.2.2 t.1) : ℝ)} ≤
      (N : ℝ) ^ (-K - 1) := fun m hm_mem ↦ by
    rcases Finset.mem_Icc.mp hm_mem with ⟨hm_ceil, _hm_N⟩
    have hm_s : sParamBeta β (n : ℝ) N ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hm_ceil)
    have hm_pos : 1 ≤ m := by
      have h1 : (1 : ℝ) ≤ (m : ℝ) :=
        (Real.one_le_rpow hN_ge1 (by norm_num)).trans (h_s_ge_N14.trans hm_s)
      exact_mod_cast h1
    have h_each : ∀ t ∈ BadTriple m,
        (stepCoinMeasure N i st).real
          {z | qTraj N (i + 1) * (m : ℝ) ^ 2 <
            (#(linkEdgesBetween (coinToNextState st z).openEdges t.2.1 t.2.2 t.1) : ℝ)} ≤
          Real.exp (-(1 / 20 : ℝ) * (m : ℝ) * (Real.log (N : ℝ)) ^ 3) := by
      intro ⟨x, A, B⟩ ht
      simp only [BadTriple, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        Finset.mem_powersetCard, Finset.subset_univ, true_and] at ht
      exact hN₁ ((le_max_left _ _).trans ((le_max_left _ _).trans hN)) hβ hn hm_s hi.le
        hst hP hPP hQP ht.2.1 ht.1.1 ht.1.2 x ht.2.2
    have hBad_card : (#(BadTriple m) : ℝ) ≤ (N : ℝ) ^ (2 * m + 1) := by
      have hsub : BadTriple m ⊆ Finset.univ ×ˢ
          (((Finset.univ : Finset (Fin N)).powersetCard m) ×ˢ
            ((Finset.univ : Finset (Fin N)).powersetCard m)) := Finset.filter_subset _ _
      have hcard_le : #(BadTriple m) ≤ N * (N.choose m * N.choose m) := by
        simpa [Finset.card_product, Fintype.card_fin, Finset.card_powersetCard] using
          card_le_card hsub
      have hcho_le : N.choose m ≤ N ^ m := by
        have h1 : N.descFactorial m ≤ N ^ m := Nat.descFactorial_le_pow N m
        rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
        have hfac : 1 ≤ m.factorial := Nat.factorial_pos m
        have h2 : 1 * N.choose m ≤ m.factorial * N.choose m := Nat.mul_le_mul_right _ hfac
        rw [one_mul] at h2
        exact h2.trans h1
      have hnat : #(BadTriple m) ≤ N ^ (2 * m + 1) := by
        calc #(BadTriple m) ≤ N * (N.choose m * N.choose m) := hcard_le
          _ ≤ N * (N ^ m * N ^ m) := by gcongr
          _ = N ^ (2 * m + 1) := by ring
      exact_mod_cast hnat
    have hpow_exp : (N : ℝ) ^ (2 * m + 1) =
        Real.exp (((2 * m + 1 : ℕ) : ℝ) * Real.log (N : ℝ)) := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log hN_pos]
    have hexp_bound : Real.exp (((2 * m + 1 : ℕ) : ℝ) * Real.log (N : ℝ)) *
        Real.exp (-(1 / 20 : ℝ) * (m : ℝ) * (Real.log (N : ℝ)) ^ 3) ≤
        (N : ℝ) ^ (-K - 1) := by
      rw [← Real.exp_add, Real.rpow_def_of_pos hN_pos (-K - 1)]
      refine Real.exp_le_exp.mpr ?_
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      have h_lin1 : ((2 * m + 1 : ℕ) : ℝ) * Real.log (N : ℝ) ≤
          3 * (m : ℝ) * Real.log (N : ℝ) := by
        push_cast
        have h21 : 2 * (m : ℝ) + 1 ≤ 3 * (m : ℝ) := by linarith
        exact mul_le_mul_of_nonneg_right h21 hlog_pos.le
      have h_lin2 : 3 * (m : ℝ) * Real.log (N : ℝ) ≤
          (1 / 40 : ℝ) * (m : ℝ) * (Real.log (N : ℝ)) ^ 3 := by
        have h120 : 120 ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith [hlog_ge80]
        have h3 : 3 * Real.log (N : ℝ) ≤ (1 / 40 : ℝ) * (Real.log (N : ℝ)) ^ 3 := by
          calc 3 * Real.log (N : ℝ)
              = (1 / 40 : ℝ) * 120 * Real.log (N : ℝ) := by ring
            _ ≤ (1 / 40 : ℝ) * (Real.log (N : ℝ)) ^ 2 * Real.log (N : ℝ) := by gcongr
            _ = (1 / 40 : ℝ) * (Real.log (N : ℝ)) ^ 3 := by ring
        calc 3 * (m : ℝ) * Real.log (N : ℝ)
            = (m : ℝ) * (3 * Real.log (N : ℝ)) := by ring
          _ ≤ (m : ℝ) * ((1 / 40 : ℝ) * (Real.log (N : ℝ)) ^ 3) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = (1 / 40 : ℝ) * (m : ℝ) * (Real.log (N : ℝ)) ^ 3 := by ring
      have h_lin3 : (max K 1 + 1) * Real.log (N : ℝ) ≤
          (1 / 40 : ℝ) * (m : ℝ) * (Real.log (N : ℝ)) ^ 3 := by
        have h_base : max K 1 + 1 ≤ (1 / 40 : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
          have h1 : 40 * (max K 1 + 1) ≤ (Real.log (N : ℝ)) ^ 2 := by
            have h2 : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith [hlog_ge80]
            linarith [hlog_ge_K]
          linarith
        calc (max K 1 + 1) * Real.log (N : ℝ)
            ≤ (1 / 40 : ℝ) * (Real.log (N : ℝ)) ^ 2 * Real.log (N : ℝ) :=
              mul_le_mul_of_nonneg_right h_base hlog_pos.le
          _ = (1 / 40 : ℝ) * 1 * (Real.log (N : ℝ)) ^ 3 := by ring
          _ ≤ (1 / 40 : ℝ) * (m : ℝ) * (Real.log (N : ℝ)) ^ 3 := by gcongr
      have hK_le : (-K - 1) * Real.log (N : ℝ) ≥ -(max K 1 + 1) * Real.log (N : ℝ) := by
        have h1 : -max K 1 - 1 ≤ -K - 1 := by linarith [le_max_left K 1]
        have h2 := mul_le_mul_of_nonneg_right h1 hlog_pos.le
        linarith
      linarith
    calc ∑ t ∈ BadTriple m,
          (stepCoinMeasure N i st).real
            {z | qTraj N (i + 1) * (m : ℝ) ^ 2 <
              (#(linkEdgesBetween (coinToNextState st z).openEdges t.2.1 t.2.2 t.1) : ℝ)}
        ≤ ∑ _t ∈ BadTriple m,
            Real.exp (-(1 / 20 : ℝ) * (m : ℝ) * (Real.log (N : ℝ)) ^ 3) :=
          Finset.sum_le_sum h_each
      _ = (#(BadTriple m) : ℝ) *
            Real.exp (-(1 / 20 : ℝ) * (m : ℝ) * (Real.log (N : ℝ)) ^ 3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) ^ (2 * m + 1) *
            Real.exp (-(1 / 20 : ℝ) * (m : ℝ) * (Real.log (N : ℝ)) ^ 3) := by
          gcongr
      _ = Real.exp (((2 * m + 1 : ℕ) : ℝ) * Real.log (N : ℝ)) *
            Real.exp (-(1 / 20 : ℝ) * (m : ℝ) * (Real.log (N : ℝ)) ^ 3) := by rw [hpow_exp]
      _ ≤ (N : ℝ) ^ (-K - 1) := hexp_bound
  have hI_m_card : (#I_m : ℝ) ≤ (N : ℝ) := by
    have hnot0 : 0 ∉ I_m := fun h0 ↦ by
      have h0s := (Finset.mem_Icc.mp h0).1
      have hs_pos : 0 < sParamBeta β (n : ℝ) N := sParamBeta_pos β hn_pos (by omega)
      have hc : 1 ≤ Nat.ceil (sParamBeta β (n : ℝ) N) := Nat.ceil_pos.mpr hs_pos
      omega
    have hsub2 : I_m ⊆ Finset.Icc 1 N := fun m hm ↦
      Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h ↦ hnot0 (h ▸ hm), (Finset.mem_Icc.mp hm).2⟩
    have hc : #I_m ≤ N := (card_le_card hsub2).trans (by simp)
    exact_mod_cast hc
  calc (stepCoinMeasure N i st).real
        {z | ¬ eventQPlus β n N (i + 1) (coinToNextState st z)}
      ≤ ∑ m ∈ I_m, ∑ t ∈ BadTriple m,
          (stepCoinMeasure N i st).real
            {z | qTraj N (i + 1) * (m : ℝ) ^ 2 <
              (#(linkEdgesBetween (coinToNextState st z).openEdges t.2.1 t.2.2 t.1) : ℝ)} :=
        hUnion_le
    _ ≤ ∑ _m ∈ I_m, (N : ℝ) ^ (-K - 1) := Finset.sum_le_sum hterm_le
    _ = (#I_m : ℝ) * (N : ℝ) ^ (-K - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * (N : ℝ) ^ (-K - 1) := by gcongr
    _ = (N : ℝ) ^ (-K) := by
        calc (N : ℝ) * (N : ℝ) ^ (-K - 1)
            = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-K - 1) := by rw [Real.rpow_one]
          _ = (N : ℝ) ^ (1 + (-K - 1) : ℝ) := (Real.rpow_add hN_pos 1 (-K - 1)).symm
          _ = (N : ℝ) ^ (-K) := by congr 1; ring

/-- Polynomial-tail conditional probability bound on `nibbleMeasure` for
`¬ eventQPlus β n N (i + 1)` given `goodUpTo δ β n N i`. -/
theorem cond_real_not_eventQPlus_le_rpow {Cmin : ℝ} (hCmin : 0 < Cmin) (K : ℕ) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃β : ℝ⦄, β ∈ Set.Icc (0 : ℝ) betaZero →
      ∀ (δ : ℝ) ⦃n i : ℕ⦄, Cmin * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) →
      ∀ (hi : i < stepCount β N),
      ((nibbleMeasure N (stepCount β N))[|{traj | goodUpTo δ β n N i traj}]).real
          {traj | ¬ eventQPlus β n N (i + 1) (traj ⟨i + 1, Nat.succ_lt_succ hi⟩)} ≤
        (N : ℝ) ^ (-(K : ℝ)) := by
  obtain ⟨N₁, hN₁⟩ := stepCoin_not_eventQPlus_le hCmin (K : ℝ)
  refine ⟨N₁, fun N hN β hβ δ n i hn hi ↦ ?_⟩
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) ^ (-(K : ℝ)) :=
    Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hbridge := cond_real_step_le_of_validTrajectory (N := N) (I := stepCount β N) (i := i) hi
    (A := {traj | goodUpTo δ β n N i traj})
    (fun traj₁ traj₂ h ↦ goodUpTo_depends_le traj₁ traj₂ h)
    (P_st := fun st ↦ StepGoodState δ β n N i st)
    (fun traj htr_val hA ↦ stepGoodState_of_goodUpTo hi.le htr_val hA)
    (B := fun _ st' ↦ ¬ eventQPlus β n N (i + 1) st')
    (ε := (N : ℝ) ^ (-(K : ℝ))) hN_nn
    (fun st _ hgood ↦ by
      rcases hgood.1 with ⟨hst, _, hP, hPP, _, hQP, _⟩
      exact hN₁ hN hβ hn hi hst hP hPP hQP)
  exact hbridge.2

end EventQPlusStep

end Papers.arxiv_2504_06076
