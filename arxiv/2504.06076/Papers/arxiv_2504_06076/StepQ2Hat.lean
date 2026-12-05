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

public import Papers.arxiv_2504_06076.StepQ23

/-!
# Bounded-Overlap and Conditioned Concentration Bounds on $X_2$ for Event $\mathcal{Q}$

This module formalizes, in Lean with standard axioms, the Section 7.7.2 concentration bounds on the
light-witness piece $\hat{X}_2$ and the heavy-root mixed pieces $X_2^A, X_2^B$, combining them with
the deterministic bounds on $X_2^{AB}, X_2^{\mathrm{nr}}$ and the Section 7.7.3 bound on $X_3$ from
`StepQ23.lean` to establish the joint $(X_2, X_3)$ part of Lemma 12 for Dhruv Mubayi and Nicholas
Spanier, *"$K_4^-$-free triple systems without large stars in the complement"*
(`arXiv:2504.06076v1`).

## Main declarations

- **Light-witness bounded-overlap tail ($\hat{X}_2$)**: `stepCoin_x2HatCount_ge_le`.
- **Heavy-root mixed conditioned Chernoff tail ($X_2^A, X_2^B$)**: `stepCoin_x2SubCount_gt_le`.
- **Combined $X_2$ and $(X_2, X_3)$ step tail bounds**:
  `stepCoin_x2Count_gt_thirty_three_le`, `stepCoin_x2Count_gt_le`,
  `stepCoin_x2_and_x3_gt_inter_le`, `stepCoin_not_x2_x3_bounds_le`.

## Source correspondence

- Section 7.6, Lemma 12 (`\label{Q event lemma}`, `main.tex` lines 1151–1160):
  `stepCoin_x2_and_x3_gt_inter_le`, `stepCoin_not_x2_x3_bounds_le`.
- Section 7.7.2 (`main.tex` lines 1263–1316, 1437–1458): `stepCoin_x2HatCount_ge_le`
  (Theorem 8 bounded-overlap bound on $\hat{X}_2$), `stepCoin_x2SubCount_gt_le`
  (conditioned Chernoff bound on $X_2^A$ and $X_2^B$), `stepCoin_x2Count_gt_thirty_three_le`,
  `stepCoin_x2Count_gt_le`.

## Formalization Notes

- In `arXiv:2504.06076v1`, Section 7.7.2 (`main.tex` lines 1437–1450), the bounds on $X_2^A$ and
  $X_2^B$ condition on the unrestricted subset-degree event $\mathcal{N}_{i+1}^+$ (`main.tex`
  line 515) to bound $|N_{\Gamma_{i+1}}(aw) \cap B|$. Because $\mathcal{N}_1^+$ forces
  $\Gamma_1 = \emptyset$ (`prob_eventNPlusOrig_step_one_eq` in `Process.lean`), we replace
  $\mathcal{N}_{i+1}^+$ by subset-split conditioning on `O_x = {e ∈ O_i | x ∈ e}` via
  `measureReal_stepCoin_inter_le_of_cond_subset` together with the unrooted distinct-pair codegree
  event `eventPPair` ($\widetilde{\mathcal{P}}_{i+1}$): any heavy non-root pair $\{w, a\}$ or
  $\{w, b\}$ is bounded deterministically via Lemma 13 (`x2B2Count_le`), while for heavy $\{x, w\}$
  the condition $\{x, w\} \in \mathrm{heavyPairsGamma}$ and $xwa \in \Gamma_{i+1}$ depends only on
  $\Gamma_{i+1} \cap O_x$ (at most $4n$ pairs $(w, a)$ under $\widetilde{\mathcal{P}}_{i+1}$) and
  $wab \in \Gamma_{i+1}$ depends only on the independent complement $\Gamma_{i+1} \setminus O_x$
  (`stepCoin_x2SubCount_gt_le`), giving the sharper constant $33 \le 100$ in Lemma 12.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2504_06076

/-! ### 1. Bounded-Overlap Concentration Bound on Light-Witness Piece $\hat{X}_2$ -/

section BoundedOverlapHat

private abbrev HatIdx (N : ℕ) := (Fin N × Fin N) × Fin N × Fin 3

private def sPair {N : ℕ} (x : Fin N) (α : HatIdx N) : Finset (Finset (Fin N)) :=
  match α.2.2.1 with
  | 0 => {tripleEdge x α.2.1 α.1.1, tripleEdge x α.2.1 α.1.2}
  | 1 => {tripleEdge x α.2.1 α.1.1, tripleEdge α.2.1 α.1.1 α.1.2}
  | _ => {tripleEdge x α.2.1 α.1.2, tripleEdge α.2.1 α.1.1 α.1.2}

private def hatIdxSet {N : ℕ} (st : NibbleState N) (A B : Finset (Fin N)) (x : Fin N) :
    Finset (HatIdx N) :=
  ((A ×ˢ B).filter (fun p ↦ tripleEdge x p.1 p.2 ∈ st.openEdges)).biUnion fun p ↦
    (setR st x p.1 p.2).image (fun w ↦ (p, w, (0 : Fin 3))) ∪
    (setR st p.1 x p.2).image (fun w ↦ (p, w, (1 : Fin 3))) ∪
    (setR st p.2 x p.1).image (fun w ↦ (p, w, (2 : Fin 3)))

private theorem sPair_subset_and_card {N : ℕ} {st : NibbleState N} {A B : Finset (Fin N)}
    {x : Fin N} (hAB : Disjoint A B) (hx : x ∉ A ∪ B) {α : HatIdx N}
    (hα : α ∈ hatIdxSet st A B x) :
    sPair x α ⊆ st.openEdges ∧ #(sPair x α) = 2 := by
  rcases mem_biUnion.mp hα with ⟨⟨a, b⟩, hp, hw_un⟩
  rcases mem_product.mp (mem_filter.mp hp).1 with ⟨ha, hb⟩
  have hab : a ≠ b := fun h ↦ disjoint_left.mp hAB ha (h ▸ hb)
  have hxa : x ≠ a := fun h ↦ hx (mem_union_left B (h ▸ ha))
  have hxb : x ≠ b := fun h ↦ hx (mem_union_right A (h ▸ hb))
  simp only [mem_union, mem_image] at hw_un
  rcases hw_un with (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩
  · rcases mem_setR_iff.mp hw with ⟨hw_not, h1, h2⟩
    simp only [mem_insert, mem_singleton, not_or] at hw_not
    have h1' : tripleEdge x w a ∈ st.openEdges := by rwa [tripleEdge_comm23]
    have h2' : tripleEdge x w b ∈ st.openEdges := by rwa [tripleEdge_comm23]
    have hne : tripleEdge x w a ≠ tripleEdge x w b := fun h ↦ by
      have ha_mem : a ∈ tripleEdge x w b := h ▸ by simp [tripleEdge_def]
      simp [tripleEdge_def, hxa.symm, Ne.symm hw_not.1, hab] at ha_mem
    exact ⟨insert_subset_iff.mpr ⟨h1', singleton_subset_iff.mpr h2'⟩, card_pair hne⟩
  · rcases mem_setR_iff.mp hw with ⟨hw_not, h1, h2⟩
    simp only [mem_insert, mem_singleton, not_or] at hw_not
    have h1' : tripleEdge x w a ∈ st.openEdges := by rwa [tripleEdge_comm23, tripleEdge_comm12]
    have h2' : tripleEdge w a b ∈ st.openEdges := by
      rwa [tripleEdge_comm23, tripleEdge_comm13]
    have hne : tripleEdge x w a ≠ tripleEdge w a b := fun h ↦ by
      have hx_mem : x ∈ tripleEdge w a b := h ▸ by simp [tripleEdge_def]
      simp [tripleEdge_def, Ne.symm hw_not.1, hxa, hxb] at hx_mem
    exact ⟨insert_subset_iff.mpr ⟨h1', singleton_subset_iff.mpr h2'⟩, card_pair hne⟩
  · rcases mem_setR_iff.mp hw with ⟨hw_not, h1, h2⟩
    simp only [mem_insert, mem_singleton, not_or] at hw_not
    have h1' : tripleEdge x w b ∈ st.openEdges := by rwa [tripleEdge_comm23, tripleEdge_comm12]
    have h2' : tripleEdge w a b ∈ st.openEdges := by rwa [tripleEdge_comm13]
    have hne : tripleEdge x w b ≠ tripleEdge w a b := fun h ↦ by
      have hx_mem : x ∈ tripleEdge w a b := h ▸ by simp [tripleEdge_def]
      simp [tripleEdge_def, Ne.symm hw_not.1, hxa, hxb] at hx_mem
    exact ⟨insert_subset_iff.mpr ⟨h1', singleton_subset_iff.mpr h2'⟩, card_pair hne⟩

private theorem card_hatIdxSet_le {N i : ℕ} {st : NibbleState N} (hP : eventP N i st)
    {A B : Finset (Fin N)} {x : Fin N} (hAB : Disjoint A B) (hx : x ∉ A ∪ B) :
    (#(hatIdxSet st A B x) : ℝ) ≤
      3 * (qTraj N i) ^ 2 * (N : ℝ) * (#(linkEdgesBetween st.openEdges A B x) : ℝ) := by
  set P_open := (A ×ˢ B).filter (fun p ↦ tripleEdge x p.1 p.2 ∈ st.openEdges)
  have hP_card : #P_open = #(linkEdgesBetween st.openEdges A B x) := by
    rw [card_linkEdgesBetween_eq_card_filter_product st.openEdges hAB hx]
    rfl
  have hterm : ∀ p ∈ P_open,
      (#((setR st x p.1 p.2).image (fun w ↦ (p, w, (0 : Fin 3))) ∪
         (setR st p.1 x p.2).image (fun w ↦ (p, w, (1 : Fin 3))) ∪
         (setR st p.2 x p.1).image (fun w ↦ (p, w, (2 : Fin 3)))) : ℝ) ≤
        3 * (qTraj N i) ^ 2 * (N : ℝ) := by
    rintro ⟨a, b⟩ hp
    rcases mem_product.mp (mem_filter.mp hp).1 with ⟨ha, hb⟩
    have hab : a ≠ b := fun h ↦ disjoint_left.mp hAB ha (h ▸ hb)
    have hxa : x ≠ a := fun h ↦ hx (mem_union_left B (h ▸ ha))
    have hxb : x ≠ b := fun h ↦ hx (mem_union_right A (h ▸ hb))
    have hr0 := ((eventP_def N i st ▸ hP) x a b
      (card_tripleEdge_eq_three_iff.mpr ⟨hxa, hxb, hab⟩)).1
    have hr1 := ((eventP_def N i st ▸ hP) a x b
      (card_tripleEdge_eq_three_iff.mpr ⟨hxa.symm, hab, hxb⟩)).1
    have hr2 := ((eventP_def N i st ▸ hP) b x a
      (card_tripleEdge_eq_three_iff.mpr ⟨hxb.symm, hab.symm, hxa⟩)).1
    have hnat : #((setR st x a b).image (fun w ↦ ((a, b), w, (0 : Fin 3))) ∪
        (setR st a x b).image (fun w ↦ ((a, b), w, (1 : Fin 3))) ∪
        (setR st b x a).image (fun w ↦ ((a, b), w, (2 : Fin 3)))) ≤
        #(setR st x a b) + #(setR st a x b) + #(setR st b x a) :=
      (card_union_le _ _).trans (Nat.add_le_add
        ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) card_image_le)
    have hcast : (#((setR st x a b).image (fun w ↦ ((a, b), w, (0 : Fin 3))) ∪
        (setR st a x b).image (fun w ↦ ((a, b), w, (1 : Fin 3))) ∪
        (setR st b x a).image (fun w ↦ ((a, b), w, (2 : Fin 3)))) : ℝ) ≤
        (#(setR st x a b) : ℝ) + (#(setR st a x b) : ℝ) + (#(setR st b x a) : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hbi : (#(hatIdxSet st A B x) : ℝ) ≤ ∑ p ∈ P_open, 3 * (qTraj N i) ^ 2 * (N : ℝ) := by
    have h1 : (#(hatIdxSet st A B x) : ℝ) ≤ ∑ p ∈ P_open,
        (#((setR st x p.1 p.2).image (fun w ↦ (p, w, (0 : Fin 3))) ∪
           (setR st p.1 x p.2).image (fun w ↦ (p, w, (1 : Fin 3))) ∪
           (setR st p.2 x p.1).image (fun w ↦ (p, w, (2 : Fin 3)))) : ℝ) := by
      exact_mod_cast card_biUnion_le
    exact h1.trans (Finset.sum_le_sum hterm)
  simpa [Finset.sum_const, nsmul_eq_mul, hP_card, mul_comm, mul_left_comm, mul_assoc] using hbi

private noncomputable def lightActiveIdx {N : ℕ} (i : ℕ) (st : NibbleState N)
    (A B : Finset (Fin N)) (n : ℕ) (x : Fin N) (Γ : Finset (Finset (Fin N))) :
    Finset (HatIdx N) := by
  classical
  let H := heavyPairsGamma N i Γ A B n
  exact (hatIdxSet st A B x).filter fun α ↦ sPair x α ⊆ Γ ∧
    match α.2.2.1 with
    | 0 => ({x, α.2.1} : Finset (Fin N)) ∉ H
    | 1 => ({x, α.2.1} : Finset (Fin N)) ∉ H ∧ ({α.2.1, α.1.1} : Finset (Fin N)) ∉ H
    | _ => ({x, α.2.1} : Finset (Fin N)) ∉ H ∧ ({α.2.1, α.1.2} : Finset (Fin N)) ∉ H

private theorem x2HatCount_le_card_lightActiveIdx {N i n : ℕ} {st : NibbleState N}
    {A B : Finset (Fin N)} {x : Fin N} {Γ : Finset (Finset (Fin N))} (hΓO : Γ ⊆ st.openEdges) :
    x2HatCount i st A B n x Γ ≤ (#(lightActiveIdx i st A B n x Γ) : ℝ) := by
  classical
  have hcov : x2HatSet i st A B n x Γ ⊆
      (lightActiveIdx i st A B n x Γ).image (fun α ↦ tripleEdge x α.1.1 α.1.2) := by
    intro f hf
    rcases mem_x2HatSet_iff.mp hf with ⟨hf_link, a, ha, b, hb, rfl, w, hw_not, hcases⟩
    have hfO : tripleEdge x a b ∈ st.openEdges := (mem_linkEdgesBetween_iff.mp hf_link).1
    have hp : (a, b) ∈ (A ×ˢ B).filter (fun p ↦ tripleEdge x p.1 p.2 ∈ st.openEdges) :=
      mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hfO⟩
    simp only [mem_insert, mem_singleton, not_or] at hw_not
    rcases hcases with ⟨h1, h2, hxw⟩ | ⟨h1, h2, hxw, hwa⟩ | ⟨h1, h2, hxw, hwb⟩
    · have hwR : w ∈ setR st x a b := mem_setR_iff.mpr
        ⟨by simp [hw_not.1, hw_not.2.1, hw_not.2.2],
         by rw [tripleEdge_comm23]; exact hΓO h1, by rw [tripleEdge_comm23]; exact hΓO h2⟩
      have hαL : ((a, b), w, (0 : Fin 3)) ∈ hatIdxSet st A B x :=
        mem_biUnion.mpr ⟨(a, b), hp, mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hwR))⟩
      exact mem_image.mpr ⟨((a, b), w, 0), mem_filter.mpr
        ⟨hαL, insert_subset_iff.mpr ⟨h1, singleton_subset_iff.mpr h2⟩, hxw⟩, rfl⟩
    · have hwR : w ∈ setR st a x b := mem_setR_iff.mpr
        ⟨by simp [hw_not.1, hw_not.2.1, hw_not.2.2],
         by rw [tripleEdge_comm12, tripleEdge_comm23]; exact hΓO h1,
         by rw [tripleEdge_comm23 a b w, tripleEdge_comm12]; exact hΓO h2⟩
      have hαL : ((a, b), w, (1 : Fin 3)) ∈ hatIdxSet st A B x :=
        mem_biUnion.mpr ⟨(a, b), hp, mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hwR))⟩
      exact mem_image.mpr ⟨((a, b), w, 1), mem_filter.mpr
        ⟨hαL, insert_subset_iff.mpr ⟨h1, singleton_subset_iff.mpr h2⟩, hxw, hwa⟩, rfl⟩
    · have hwR : w ∈ setR st b x a := mem_setR_iff.mpr
        ⟨by simp [hw_not.1, hw_not.2.1, hw_not.2.2],
         by rw [tripleEdge_comm12, tripleEdge_comm23]; exact hΓO h1,
         by rw [tripleEdge_comm23, tripleEdge_comm12, tripleEdge_comm23 w b a]; exact hΓO h2⟩
      have hαL : ((a, b), w, (2 : Fin 3)) ∈ hatIdxSet st A B x :=
        mem_biUnion.mpr ⟨(a, b), hp, mem_union_right _ (mem_image_of_mem _ hwR)⟩
      exact mem_image.mpr ⟨((a, b), w, 2), mem_filter.mpr
        ⟨hαL, insert_subset_iff.mpr ⟨h1, singleton_subset_iff.mpr h2⟩, hxw, hwb⟩, rfl⟩
  rw [x2HatCount_def]
  exact_mod_cast (card_le_card hcov).trans card_image_le

private theorem card_lightActiveIdx_mem_sPair_le {N i n : ℕ} {st : NibbleState N}
    (hst : IsValidState N st) {A B : Finset (Fin N)} {x : Fin N}
    (hAB : Disjoint A B) (hx : x ∉ A ∪ B) {Γ : Finset (Finset (Fin N))}
    (hz0 : 0 ≤ zThr N i n) {e : Finset (Fin N)} (heO : e ∈ st.openEdges) :
    (#((lightActiveIdx i st A B n x Γ).filter (fun α ↦ e ∈ sPair x α)) : ℝ) ≤
      36 * zThr N i n + 81 := by
  classical
  set K := lightActiveIdx i st A B n x Γ
  set H := heavyPairsGamma N i Γ A B n
  have he3 : #e = 3 := mem_allTriples_iff.mp ((isValidState_def N st ▸ hst).1.2.1 heO)
  let lightN : Finset (Fin N) → Finset (Fin N) := fun P ↦
    if #P = 2 ∧ P ∉ H then pairSetNeighbors Γ P ∩ (A ∪ B) else ∅
  have hlightN_le : ∀ P : Finset (Fin N), (#(lightN P) : ℝ) ≤ zThr N i n := fun P ↦ by
    dsimp [lightN]
    split_ifs with hP
    · by_contra hgt; push Not at hgt
      exact hP.2 (mem_heavyPairsGamma_iff.mpr ⟨hP.1, hgt.le⟩)
    · simpa using hz0
  set C0a := (e ×ˢ e).biUnion fun wa ↦
    (lightN {x, wa.1}).image fun b ↦ ((wa.2, b), wa.1, (0 : Fin 3))
  set C0b := (e ×ˢ e).biUnion fun wb ↦
    (lightN {x, wb.1}).image fun a ↦ ((a, wb.2), wb.1, (0 : Fin 3))
  set C1a := (e ×ˢ e).biUnion fun wa ↦
    (lightN {wa.1, wa.2}).image fun b ↦ ((wa.2, b), wa.1, (1 : Fin 3))
  set C2b := (e ×ˢ e).biUnion fun wb ↦
    (lightN {wb.1, wb.2}).image fun a ↦ ((a, wb.2), wb.1, (2 : Fin 3))
  set C_wab := ((e ×ˢ e) ×ˢ (e ×ˢ (Finset.univ : Finset (Fin 3))))
  have hcov : K.filter (fun α ↦ e ∈ sPair x α) ⊆ C0a ∪ C0b ∪ C1a ∪ C2b ∪ C_wab := by
    rintro ⟨⟨a, b⟩, w, t⟩ hα
    rcases mem_filter.mp hα with ⟨hαK, heS⟩
    rcases mem_filter.mp hαK with ⟨hαL, hSΓ, hlight⟩
    rcases mem_biUnion.mp hαL with ⟨⟨a', b'⟩, hp, hw_un⟩
    have hab_eq : a = a' ∧ b = b' := by
      simp only [mem_union, mem_image] at hw_un
      rcases hw_un with (⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩ <;>
        exact ⟨congrArg (fun q ↦ q.1.1) h.symm, congrArg (fun q ↦ q.1.2) h.symm⟩
    rcases hab_eq with ⟨rfl, rfl⟩
    rcases mem_product.mp (mem_filter.mp hp).1 with ⟨ha, hb⟩
    have hab : a ≠ b := fun h ↦ disjoint_left.mp hAB ha (h ▸ hb)
    have hxa : x ≠ a := fun h ↦ hx (mem_union_left B (h ▸ ha))
    have hxb : x ≠ b := fun h ↦ hx (mem_union_right A (h ▸ hb))
    have hw_not : w ∉ ({x, a, b} : Finset (Fin N)) := by
      simp only [mem_union, mem_image] at hw_un
      rcases hw_un with (⟨_, hw, h⟩ | ⟨_, hw, h⟩) | ⟨_, hw, h⟩
      · have hw' : w = _ := congrArg (fun q ↦ q.2.1) h.symm
        subst hw'; rcases mem_setR_iff.mp hw with ⟨hwn, _⟩
        intro hm; exact hwn (by simp only [mem_insert, mem_singleton] at hm ⊢; tauto)
      · have hw' : w = _ := congrArg (fun q ↦ q.2.1) h.symm
        subst hw'; rcases mem_setR_iff.mp hw with ⟨hwn, _⟩
        intro hm; exact hwn (by simp only [mem_insert, mem_singleton] at hm ⊢; tauto)
      · have hw' : w = _ := congrArg (fun q ↦ q.2.1) h.symm
        subst hw'; rcases mem_setR_iff.mp hw with ⟨hwn, _⟩
        intro hm; exact hwn (by simp only [mem_insert, mem_singleton] at hm ⊢; tauto)
    simp only [mem_insert, mem_singleton, not_or] at hw_not
    rcases hw_not with ⟨hwx, hwa, hwb⟩
    have hcard_xw : #({x, w} : Finset (Fin N)) = 2 := card_pair (Ne.symm hwx)
    have hcard_wa : #({w, a} : Finset (Fin N)) = 2 := card_pair hwa
    have hcard_wb : #({w, b} : Finset (Fin N)) = 2 := card_pair hwb
    simp only [mem_union]
    fin_cases t
    · dsimp [sPair] at heS hSΓ hlight
      rcases mem_insert.mp heS with rfl | he2
      · have hb_mem : b ∈ lightN {x, w} := by
          dsimp [lightN]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hcard_xw, hlight⟩ h]
          refine mem_inter.mpr ⟨mem_pairSetNeighbors_iff.mpr ⟨by simp [hxb.symm, Ne.symm hwb], ?_⟩,
            mem_union_right A hb⟩
          have h2 := hSΓ (mem_insert_of_mem (mem_singleton_self _))
          convert h2 using 1; rw [tripleEdge_def]; ext; simp only [mem_insert, mem_singleton]; tauto
        have hwa_e : (w, a) ∈ tripleEdge x w a ×ˢ tripleEdge x w a :=
          mem_product.mpr ⟨by simp [tripleEdge_def], by simp [tripleEdge_def]⟩
        exact Or.inl (Or.inl (Or.inl (Or.inl (mem_biUnion.mpr ⟨(w, a), hwa_e,
          mem_image_of_mem _ hb_mem⟩))))
      · obtain rfl := mem_singleton.mp he2
        have ha_mem : a ∈ lightN {x, w} := by
          dsimp [lightN]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hcard_xw, hlight⟩ h]
          refine mem_inter.mpr ⟨mem_pairSetNeighbors_iff.mpr ⟨by simp [hxa.symm, Ne.symm hwa], ?_⟩,
            mem_union_left B ha⟩
          have h1 := hSΓ (mem_insert_self _ _)
          convert h1 using 1; rw [tripleEdge_def]; ext; simp only [mem_insert, mem_singleton]; tauto
        have hwb_e : (w, b) ∈ tripleEdge x w b ×ˢ tripleEdge x w b :=
          mem_product.mpr ⟨by simp [tripleEdge_def], by simp [tripleEdge_def]⟩
        exact Or.inl (Or.inl (Or.inl (Or.inr (mem_biUnion.mpr ⟨(w, b), hwb_e,
          mem_image_of_mem _ ha_mem⟩))))
    · dsimp [sPair] at heS hSΓ hlight
      rcases mem_insert.mp heS with rfl | he2
      · have hb_mem : b ∈ lightN {w, a} := by
          dsimp [lightN]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hcard_wa, hlight.2⟩ h]
          refine mem_inter.mpr ⟨mem_pairSetNeighbors_iff.mpr ⟨by simp [Ne.symm hwb, hab.symm], ?_⟩,
            mem_union_right A hb⟩
          have h2 := hSΓ (mem_insert_of_mem (mem_singleton_self _))
          convert h2 using 1; rw [tripleEdge_def]; ext; simp only [mem_insert, mem_singleton]; tauto
        have hwa_e : (w, a) ∈ tripleEdge x w a ×ˢ tripleEdge x w a :=
          mem_product.mpr ⟨by simp [tripleEdge_def], by simp [tripleEdge_def]⟩
        exact Or.inl (Or.inl (Or.inr (mem_biUnion.mpr ⟨(w, a), hwa_e,
          mem_image_of_mem _ hb_mem⟩)))
      · obtain rfl := mem_singleton.mp he2
        exact Or.inr (mem_product.mpr ⟨mem_product.mpr ⟨by simp [tripleEdge_def],
          by simp [tripleEdge_def]⟩, mem_product.mpr ⟨by simp [tripleEdge_def], mem_univ _⟩⟩)
    · dsimp [sPair] at heS hSΓ hlight
      rcases mem_insert.mp heS with rfl | he2
      · have ha_mem : a ∈ lightN {w, b} := by
          dsimp [lightN]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hcard_wb, hlight.2⟩ h]
          refine mem_inter.mpr ⟨mem_pairSetNeighbors_iff.mpr ⟨by simp [Ne.symm hwa, hab], ?_⟩,
            mem_union_left B ha⟩
          have h2 := hSΓ (mem_insert_of_mem (mem_singleton_self _))
          convert h2 using 1; rw [tripleEdge_def]; ext; simp only [mem_insert, mem_singleton]; tauto
        have hwb_e : (w, b) ∈ tripleEdge x w b ×ˢ tripleEdge x w b :=
          mem_product.mpr ⟨by simp [tripleEdge_def], by simp [tripleEdge_def]⟩
        exact Or.inl (Or.inr (mem_biUnion.mpr ⟨(w, b), hwb_e, mem_image_of_mem _ ha_mem⟩))
      · obtain rfl := mem_singleton.mp he2
        exact Or.inr (mem_product.mpr ⟨mem_product.mpr ⟨by simp [tripleEdge_def],
          by simp [tripleEdge_def]⟩, mem_product.mpr ⟨by simp [tripleEdge_def], mem_univ _⟩⟩)
  have hee_card : #(e ×ˢ e) = 9 := by rw [card_product, he3]
  have h_piece : ∀ (f : Fin N × Fin N → Finset (HatIdx N)),
      (∀ p ∈ e ×ˢ e, (#(f p) : ℝ) ≤ zThr N i n) → (#((e ×ˢ e).biUnion f) : ℝ) ≤ 9 * zThr N i n := by
    intro f hf
    have h1 : (#((e ×ˢ e).biUnion f) : ℝ) ≤ ∑ p ∈ e ×ˢ e, (#(f p) : ℝ) := by
      exact_mod_cast card_biUnion_le
    refine h1.trans ((Finset.sum_le_sum hf).trans ?_)
    rw [Finset.sum_const, hee_card, nsmul_eq_mul]; ring_nf; rfl
  have hC0a : (#C0a : ℝ) ≤ 9 * zThr N i n := h_piece _ fun wa _ ↦
    (Nat.cast_le.mpr card_image_le).trans (hlightN_le _)
  have hC0b : (#C0b : ℝ) ≤ 9 * zThr N i n := h_piece _ fun wb _ ↦
    (Nat.cast_le.mpr card_image_le).trans (hlightN_le _)
  have hC1a : (#C1a : ℝ) ≤ 9 * zThr N i n := h_piece _ fun wa _ ↦
    (Nat.cast_le.mpr card_image_le).trans (hlightN_le _)
  have hC2b : (#C2b : ℝ) ≤ 9 * zThr N i n := h_piece _ fun wb _ ↦
    (Nat.cast_le.mpr card_image_le).trans (hlightN_le _)
  have hCwab : (#C_wab : ℝ) = 81 := by
    have : #C_wab = 81 := by simp [C_wab, card_product, he3]
    exact_mod_cast this
  have htot : (#(K.filter (fun α ↦ e ∈ sPair x α)) : ℝ) ≤
      (#C0a : ℝ) + (#C0b : ℝ) + (#C1a : ℝ) + (#C2b : ℝ) + (#C_wab : ℝ) := by
    have hnat : #(K.filter (fun α ↦ e ∈ sPair x α)) ≤ #C0a + #C0b + #C1a + #C2b + #C_wab :=
      (card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add_right
        ((card_union_le _ _).trans (Nat.add_le_add_right
          ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)) _))
    exact_mod_cast hnat
  linarith

/-- Super-polynomial bounded-overlap concentration bound on `x2HatCount`. -/
theorem stepCoin_x2HatCount_ge_le {δ β C_min C_max : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ betaZero)
    (hC_min : 0 < C_min) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃n i : ℕ⦄,
      C_min * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) →
      (n : ℝ) ≤ C_max * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) →
      i < stepCount β N →
      ∀ ⦃st : NibbleState N⦄, eventG δ β n N i st →
      ∀ ⦃A B : Finset (Fin N)⦄ ⦃x : Fin N⦄,
        Disjoint A B → #A = n → #B = n → x ∉ A ∪ B →
        (stepCoinMeasure N i st).real
          {z | 6 * (sigmaParam N) ^ 2 * qTraj N i *
              (#(linkEdgesBetween st.openEdges A B x) : ℝ) <
              x2HatCount i st A B n x (gammaFromCoin st z)} ≤
          Real.exp (-((n : ℝ) * (Real.log (N : ℝ)) ^ 3 + 2)) := by
  obtain ⟨N₀, hReady⟩ := exists_stepQ23Ready (C_max := C_max) hβ0 hβ1 hC_min
  refine ⟨N₀, fun N hN n i hn_lo hn_hi hi st hG A B x hAB hA hB hx ↦ ?_⟩
  classical
  have hR := hReady hN hn_lo hn_hi hi
  have hN3 : 3 ≤ N := by have := hR.hN33; omega
  rcases eventG_def δ β n N i st ▸ hG with ⟨hst, _, hP, _, _, _, hQ⟩
  set O_set := st.openEdges
  set L := hatIdxSet st A B x
  let S_sub : HatIdx N → Finset ↥O_set := fun α ↦ O_set.attach.filter (fun e ↦ e.1 ∈ sPair x α)
  set C_ov : ℝ := 80 * zThr N i n
  have hz_pos : 0 < zThr N i n := zThr_pos (by omega) hR.hn_pos
  have hC_pos : 0 < C_ov := by positivity
  set F_link := linkEdgesBetween O_set A B x
  set μ_bar : ℝ := 3 * (sigmaParam N) ^ 2 * qTraj N i * (#F_link : ℝ)
  have hF_lo : (1 / 2 : ℝ) * qTraj N i * (n : ℝ) ^ 2 ≤ (#F_link : ℝ) := by
    have htau := half_le_tauTraj hδ0 hδ1 (by omega : 2 ≤ N) hi.le
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right htau (qTraj_nonneg N i)) (sq_nonneg _)).trans
      (hQ A B x hAB hA hB hx).1
  have hμ_pos : 0 < μ_bar := by
    have hq := qTraj_pos N i
    have hσ := sigmaParam_pos (by omega : 2 ≤ N)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hR.hn_pos
    have hF_pos : 0 < (#F_link : ℝ) := lt_of_lt_of_le (by positivity) hF_lo
    positivity
  have hdom : ∀ u : ↥O_set → Bool,
      x2HatCount i st A B n x (subsetFromBool O_set u) ≤
        boundedOverlapMax L S_sub C_ov
          (fun α ↦ ∏ e ∈ S_sub α, bernoulliCoord e u) := by
    intro u
    set Γ := subsetFromBool O_set u
    set K := lightActiveIdx i st A B n x Γ
    have hKL : K ⊆ L := filter_subset _ _
    have hov : (overlapCount S_sub K : ℝ) ≤ C_ov := by
      rw [overlapCount_def]
      rcases K.eq_empty_or_nonempty with hKe | hKne
      · rw [hKe]; simp [hC_pos.le]
      · obtain ⟨β₀, hβ₀, hsup⟩ := exists_mem_eq_sup K hKne
          (fun β ↦ #(K.filter (fun α ↦ ¬ Disjoint (S_sub α) (S_sub β))))
        rw [hsup]
        have hβL : β₀ ∈ L := hKL hβ₀
        rcases sPair_subset_and_card hAB hx hβL with ⟨hβ_sub, hβ_card⟩
        have hsub_cov : K.filter (fun α ↦ ¬ Disjoint (S_sub α) (S_sub β₀)) ⊆
            (sPair x β₀).biUnion (fun e ↦ K.filter (fun α ↦ e ∈ sPair x α)) := by
          intro α hα
          rcases mem_filter.mp hα with ⟨hαK, hnd⟩
          obtain ⟨e, heα, heβ⟩ := not_disjoint_iff.mp hnd
          exact mem_biUnion.mpr ⟨e.1, (mem_filter.mp heβ).2,
            mem_filter.mpr ⟨hαK, (mem_filter.mp heα).2⟩⟩
        have hbi : (#(K.filter (fun α ↦ ¬ Disjoint (S_sub α) (S_sub β₀))) : ℝ) ≤
            ∑ e ∈ sPair x β₀, (#(K.filter (fun α ↦ e ∈ sPair x α)) : ℝ) := by
          exact_mod_cast (card_le_card hsub_cov).trans card_biUnion_le
        have hsum_le : ∑ e ∈ sPair x β₀, (#(K.filter (fun α ↦ e ∈ sPair x α)) : ℝ) ≤
            2 * (36 * zThr N i n + 81) := by
          refine (Finset.sum_le_sum fun e he ↦
            card_lightActiveIdx_mem_sPair_le hst hAB hx hz_pos.le (hβ_sub he)).trans ?_
          rw [Finset.sum_const, hβ_card, nsmul_eq_mul]; norm_num
        have hz24 : 24 ≤ zThr N i n := by rw [zThr_def]; exact hR.hz_ge_24
        dsimp [C_ov]; linarith
    have hK_eq_sum : (#K : ℝ) = ∑ α ∈ K, ∏ e ∈ S_sub α, bernoulliCoord e u := by
      have h1 : ∀ α ∈ K, (∏ e ∈ S_sub α, bernoulliCoord e u) = 1 := fun α hα ↦ by
        refine Finset.prod_eq_one fun e he ↦ ?_
        have heΓ : e.1 ∈ Γ := (mem_filter.mp hα).2.1 (mem_filter.mp he).2
        have hu : u e = true := by simpa [Γ, mem_subsetFromBool_coe] using heΓ
        rw [bernoulliCoord_apply, hu]; simp
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact (x2HatCount_le_card_lightActiveIdx (subsetFromBool_subset O_set u)).trans
      (hK_eq_sum.trans_le (sum_le_boundedOverlapMax (fun α ↦ ∏ e ∈ S_sub α, bernoulliCoord e u)
        hKL hov))
  have hmean_le : (∑ α ∈ L, (gammaSubMeasure N O_set)[fun u ↦
      ∏ e ∈ S_sub α, bernoulliCoord e u]) ≤ μ_bar := by
    have hterm : ∀ α ∈ L, (gammaSubMeasure N O_set)[fun u ↦
        ∏ e ∈ S_sub α, bernoulliCoord e u] = (probParam N) ^ 2 := fun α hα ↦ by
      rcases sPair_subset_and_card hAB hx hα with ⟨hsub, hcard⟩
      have hcard_sub : #(S_sub α) = 2 := by
        rw [← hcard]
        exact card_bij (fun e _ ↦ e.1) (fun e he ↦ (mem_filter.mp he).2)
          (fun _ _ _ _ h ↦ Subtype.ext h) fun f hf ↦
          ⟨⟨f, hsub hf⟩, mem_filter.mpr ⟨mem_attach _ _, hf⟩, rfl⟩
      rw [gammaSubMeasure_def, integral_prod_bernoulliCoord _ (S_sub α)]
      simp_rw [coe_constProbParam hN3]
      rw [Finset.prod_const, hcard_sub]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hp2 : (N : ℝ) * (probParam N) ^ 2 = (sigmaParam N) ^ 2 := by
      rw [probParam_def, div_pow, Real.sq_sqrt hN_pos.le]; field_simp [hN_pos.ne']
    calc (#L : ℝ) * (probParam N) ^ 2
        ≤ (3 * (qTraj N i) ^ 2 * (N : ℝ) * (#F_link : ℝ)) * (probParam N) ^ 2 :=
          mul_le_mul_of_nonneg_right (card_hatIdxSet_le hP hAB hx) (sq_nonneg _)
      _ = 3 * (sigmaParam N) ^ 2 * (qTraj N i) ^ 2 * (#F_link : ℝ) := by
          calc (3 * (qTraj N i) ^ 2 * (N : ℝ) * (#F_link : ℝ)) * (probParam N) ^ 2
              = 3 * ((N : ℝ) * (probParam N) ^ 2) * (qTraj N i) ^ 2 * (#F_link : ℝ) := by ring
            _ = 3 * (sigmaParam N) ^ 2 * (qTraj N i) ^ 2 * (#F_link : ℝ) := by rw [hp2]
      _ ≤ 3 * (sigmaParam N) ^ 2 * qTraj N i * (#F_link : ℝ) := by
          have hq_sq : (qTraj N i) ^ 2 ≤ qTraj N i := by
            calc (qTraj N i) ^ 2 = qTraj N i * qTraj N i := sq _
              _ ≤ 1 * qTraj N i := mul_le_mul_of_nonneg_right (qTraj_le_one N i) (qTraj_nonneg N i)
              _ = qTraj N i := one_mul _
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hq_sq (by positivity)) (Nat.cast_nonneg _)
  have hindep : iIndepFun (bernoulliCoord (J := ↥O_set)) (gammaSubMeasure N O_set) := by
    rw [gammaSubMeasure_def]; exact iIndepFun_bernoulliCoord _
  have hwarnke := (measureReal_boundedOverlapMax_ge_le (L := L) (S := S_sub) (C := C_ov)
    hindep (fun _ ↦ Measurable.of_discrete.aemeasurable)
    (fun e ↦ Filter.Eventually.of_forall (bernoulliCoord_eq_zero_or_one e))
    hmean_le hC_pos.le hμ_pos.le).1
  have hmono : (stepCoinMeasure N i st).real
        {z | 6 * (sigmaParam N) ^ 2 * qTraj N i * (#F_link : ℝ) <
            x2HatCount i st A B n x (gammaFromCoin st z)} ≤
      (gammaSubMeasure N O_set).real
        {u | μ_bar + μ_bar ≤ boundedOverlapMax L S_sub C_ov
          (fun α ↦ ∏ e ∈ S_sub α, bernoulliCoord e u)} := by
    have h1 : (stepCoinMeasure N i st).real
          {z | 6 * (sigmaParam N) ^ 2 * qTraj N i * (#F_link : ℝ) <
              x2HatCount i st A B n x (gammaFromCoin st z)} ≤
        (stepCoinMeasure N i st).real
          {z | 2 * μ_bar ≤ x2HatCount i st A B n x (gammaFromCoin st z)} := by
      refine measureReal_mono fun z hz ↦ ?_
      simp only [Set.mem_ofPred_eq] at hz ⊢
      have h2m : 2 * μ_bar = 6 * (sigmaParam N) ^ 2 * qTraj N i * (#F_link : ℝ) := by
        dsimp [μ_bar]; ring
      linarith
    refine h1.trans ?_
    rw [measureReal_gammaFromCoin_eq_gammaSubMeasure N i st
      (fun Γ ↦ 2 * μ_bar ≤ x2HatCount i st A B n x Γ)]
    refine measureReal_mono fun u hu ↦ ?_
    simp only [Set.mem_ofPred_eq] at hu ⊢
    exact (by linarith [hdom u] : μ_bar + μ_bar ≤
      boundedOverlapMax L S_sub C_ov fun α ↦ ∏ e ∈ S_sub α, bernoulliCoord e u)
  refine hmono.trans (hwarnke.trans (Real.exp_le_exp.mpr ?_))
  have hexp1 : μ_bar / (4 * C_ov) ≤ μ_bar ^ 2 / (2 * C_ov * (μ_bar + μ_bar / 3)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ μ_bar ^ 2 * C_ov := by positivity
    linarith [
      show μ_bar * (2 * C_ov * (μ_bar + μ_bar / 3)) = (8 / 3 : ℝ) * (μ_bar ^ 2 * C_ov) by ring,
      show μ_bar ^ 2 * (4 * C_ov) = 4 * (μ_bar ^ 2 * C_ov) by ring]
  have hμ_lo : (3 / 2 : ℝ) * (sigmaParam N) ^ 2 * (qTraj N i) ^ 2 * (n : ℝ) ^ 2 ≤ μ_bar := by
    dsimp [μ_bar]
    calc (3 / 2 : ℝ) * (sigmaParam N) ^ 2 * (qTraj N i) ^ 2 * (n : ℝ) ^ 2
        = 3 * (sigmaParam N) ^ 2 * qTraj N i * ((1 / 2 : ℝ) * qTraj N i * (n : ℝ) ^ 2) := by ring
      _ ≤ 3 * (sigmaParam N) ^ 2 * qTraj N i * (#F_link : ℝ) :=
          mul_le_mul_of_nonneg_left hF_lo
            (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (qTraj_nonneg N i))
  have hdiv_lo : (3 / 640 : ℝ) * (n : ℝ) * (Real.log (N : ℝ)) ^ 4 ≤ μ_bar / (4 * C_ov) := by
    have hq_pos : 0 < qTraj N i := qTraj_pos N i
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hR.hn_pos
    have hL_pos : 0 < Real.log (N : ℝ) := by linarith [hR.hL_ge]
    refine (le_of_eq ?_).trans
      (div_le_div_of_nonneg_right hμ_lo (mul_nonneg (by norm_num) hC_pos.le))
    dsimp [C_ov]; rw [zThr_def, sigmaParam_def]
    field_simp [hL_pos.ne', hq_pos.ne', hn_pos.ne']; ring
  have hfin : (n : ℝ) * (Real.log (N : ℝ)) ^ 3 + 2 ≤
      μ_bar ^ 2 / (2 * C_ov * (μ_bar + μ_bar / 3)) :=
    hR.hx2hat_exp.trans (hdiv_lo.trans hexp1)
  rw [neg_div]; linarith

end BoundedOverlapHat

/-! ### 2. Conditioned Chernoff Bound on Heavy-Root Mixed Pieces $X_2^A$ and $X_2^B$ -/

section ConditionedHeavyRootSub

private def openRootEdges {N : ℕ} (st : NibbleState N) (x : Fin N) : Finset (Finset (Fin N)) :=
  st.openEdges.filter (fun e ↦ x ∈ e)

private theorem pairSetNeighbors_inter_openRootEdges {N : ℕ} {st : NibbleState N}
    {Γ : Finset (Finset (Fin N))} (hΓ : Γ ⊆ st.openEdges) (x w : Fin N) :
    pairSetNeighbors (Γ ∩ openRootEdges st x) {x, w} = pairSetNeighbors Γ {x, w} := by
  ext y
  simp only [mem_pairSetNeighbors_iff, mem_inter, openRootEdges, mem_filter]
  refine ⟨fun ⟨hy, hΓy, _⟩ ↦ ⟨hy, hΓy⟩, fun ⟨hy, hΓy⟩ ↦ ⟨hy, hΓy, hΓ hΓy, ?_⟩⟩
  exact mem_insert_of_mem (mem_insert_self x {w})

private theorem mem_heavyPairsGamma_inter_openRootEdges_iff {N i n : ℕ} {st : NibbleState N}
    {Γ : Finset (Finset (Fin N))} (hΓ : Γ ⊆ st.openEdges)
    (U V : Finset (Fin N)) (x w : Fin N) :
    ({x, w} : Finset (Fin N)) ∈ heavyPairsGamma N i (Γ ∩ openRootEdges st x) U V n ↔
      ({x, w} : Finset (Fin N)) ∈ heavyPairsGamma N i Γ U V n := by
  simp only [mem_heavyPairsGamma_iff, pairSetNeighbors_inter_openRootEdges hΓ x w]

private noncomputable def x2SubPairs {N : ℕ} (i : ℕ) (U V : Finset (Fin N)) (n : ℕ)
    (x : Fin N) (Γ₁ : Finset (Finset (Fin N))) : Finset (Fin N × Fin N) := by
  classical
  exact (Finset.univ.filter (fun w : Fin N ↦
    w ≠ x ∧ ({x, w} : Finset (Fin N)) ∈ heavyPairsGamma N i Γ₁ U V n)).biUnion fun w ↦
      (pairNeighbors Γ₁ x w ∩ U).image (fun u ↦ (w, u))

private noncomputable def x2SubCand {N : ℕ} (i : ℕ) (st : NibbleState N)
    (U V : Finset (Fin N)) (n : ℕ) (x : Fin N)
    (Γ₁ : Finset (Finset (Fin N))) : Finset (Finset (Fin N)) := by
  classical
  exact ((x2SubPairs i U V n x Γ₁ ×ˢ V).image (fun p ↦ tripleEdge p.1.1 p.1.2 p.2)) ∩
    (st.openEdges \ openRootEdges st x)

private theorem x2SubCand_subset {N i n : ℕ} (st : NibbleState N)
    (U V : Finset (Fin N)) (x : Fin N) (Γ₁ : Finset (Finset (Fin N))) :
    x2SubCand i st U V n x Γ₁ ⊆ st.openEdges \ openRootEdges st x :=
  inter_subset_right

private theorem card_x2SubCand_le {N i n : ℕ} (st : NibbleState N)
    {U V : Finset (Fin N)} (hV : #V = n) (x : Fin N) {Γ₁ : Finset (Finset (Fin N))}
    (hsum : (∑ P ∈ heavyPairsGamma N i Γ₁ U V n,
      (#(pairSetNeighbors Γ₁ P ∩ (U ∪ V)) : ℝ)) ≤ 4 * (n : ℝ)) :
    (#(x2SubCand i st U V n x Γ₁) : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by
  classical
  set H₁ := heavyPairsGamma N i Γ₁ U V n
  set W₁ := Finset.univ.filter (fun w : Fin N ↦ w ≠ x ∧ ({x, w} : Finset (Fin N)) ∈ H₁)
  have hpairs_le : (#(x2SubPairs i U V n x Γ₁) : ℝ) ≤ 4 * (n : ℝ) := by
    have hbi : #(x2SubPairs i U V n x Γ₁) ≤
        ∑ w ∈ W₁, #(pairSetNeighbors Γ₁ {x, w} ∩ (U ∪ V)) := by
      refine card_biUnion_le.trans (Finset.sum_le_sum fun w hw ↦ ?_)
      have hwx : w ≠ x := (mem_filter.mp hw).2.1
      refine card_image_le.trans (card_le_card ?_)
      rw [pairSetNeighbors_pair_eq_pairNeighbors Γ₁ (Ne.symm hwx)]
      exact inter_subset_inter Subset.rfl subset_union_left
    have hcast : (#(x2SubPairs i U V n x Γ₁) : ℝ) ≤
        ∑ w ∈ W₁, (#(pairSetNeighbors Γ₁ {x, w} ∩ (U ∪ V)) : ℝ) := by
      exact_mod_cast hbi
    have hinj : Set.InjOn (fun w : Fin N ↦ ({x, w} : Finset (Fin N))) W₁ := by
      intro w₁ hw₁ w₂ _ hEq
      change ({x, w₁} : Finset (Fin N)) = {x, w₂} at hEq
      have hw₁x : w₁ ≠ x := (mem_filter.mp hw₁).2.1
      have hmem : w₁ ∈ ({x, w₂} : Finset (Fin N)) := by
        rw [← hEq]; exact mem_insert_of_mem (mem_singleton_self _)
      rcases mem_insert.mp hmem with rfl | h
      · exact absurd rfl hw₁x
      · exact mem_singleton.mp h
    have himg_sub : W₁.image (fun w ↦ ({x, w} : Finset (Fin N))) ⊆ H₁ := by
      intro P hP
      rcases mem_image.mp hP with ⟨w, hw, rfl⟩
      exact (mem_filter.mp hw).2.2
    refine hcast.trans ?_
    rw [← Finset.sum_image (f := fun P ↦ (#(pairSetNeighbors Γ₁ P ∩ (U ∪ V)) : ℝ)) hinj]
    exact (Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦ Nat.cast_nonneg _).trans
      hsum
  have hcand_nat : #(x2SubCand i st U V n x Γ₁) ≤ #(x2SubPairs i U V n x Γ₁) * n := by
    calc #(x2SubCand i st U V n x Γ₁)
        ≤ #((x2SubPairs i U V n x Γ₁ ×ˢ V).image (fun p ↦ tripleEdge p.1.1 p.1.2 p.2)) :=
          card_le_card inter_subset_left
      _ ≤ #(x2SubPairs i U V n x Γ₁ ×ˢ V) := card_image_le
      _ = #(x2SubPairs i U V n x Γ₁) * n := by rw [card_product, hV]
  have hcand_real : (#(x2SubCand i st U V n x Γ₁) : ℝ) ≤
      (#(x2SubPairs i U V n x Γ₁) : ℝ) * (n : ℝ) := by exact_mod_cast hcand_nat
  calc (#(x2SubCand i st U V n x Γ₁) : ℝ)
      ≤ (#(x2SubPairs i U V n x Γ₁) : ℝ) * (n : ℝ) := hcand_real
    _ ≤ (4 * (n : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_right hpairs_le (Nat.cast_nonneg n)
    _ = 4 * (n : ℝ) ^ 2 := by ring

private theorem x2SubCount_le_two_mul_cand {N i n : ℕ} {st : NibbleState N}
    {U V : Finset (Fin N)} {x : Fin N} (hUV : Disjoint U V) (hx : x ∉ U ∪ V)
    {Γ : Finset (Finset (Fin N))} (hΓ : Γ ⊆ st.openEdges) :
    x2SubCount i st U V n x Γ ≤
      2 * (#(x2SubCand i st U V n x (Γ ∩ openRootEdges st x) ∩
        (Γ \ openRootEdges st x)) : ℝ) := by
  classical
  set O_x := openRootEdges st x
  set Γ₁ := Γ ∩ O_x
  set Γ₂ := Γ \ O_x
  set C := x2SubCand i st U V n x Γ₁
  let F_edge : Finset (Fin N) → Finset (Finset (Fin N)) := fun e ↦
    ((e ∩ U) ×ˢ (e ∩ V)).image (fun uv ↦ tripleEdge x uv.1 uv.2)
  have hcov : x2SubSet i st U V n x Γ ⊆ (C ∩ Γ₂).biUnion F_edge := by
    intro f hf
    rcases mem_x2SubSet_iff.mp hf with ⟨_, u, hu, v, hv, rfl, w, hw_not, hxwu, hwuv, hxwH⟩
    simp only [mem_insert, mem_singleton, not_or] at hw_not
    rcases hw_not with ⟨hwx, hwu, hwv⟩
    have hxu : x ≠ u := fun h ↦ hx (mem_union_left V (h ▸ hu))
    have hxv : x ≠ v := fun h ↦ hx (mem_union_right U (h ▸ hv))
    have hxwu_1 : tripleEdge x w u ∈ Γ₁ := mem_inter.mpr
      ⟨hxwu, mem_filter.mpr ⟨hΓ hxwu, by simp [tripleEdge_def]⟩⟩
    have hxwH_1 : ({x, w} : Finset (Fin N)) ∈ heavyPairsGamma N i Γ₁ U V n :=
      (mem_heavyPairsGamma_inter_openRootEdges_iff hΓ U V x w).mpr hxwH
    have hwu_pair : (w, u) ∈ x2SubPairs i U V n x Γ₁ :=
      mem_biUnion.mpr ⟨w, mem_filter.mpr ⟨mem_univ w, hwx, hxwH_1⟩,
        mem_image.mpr ⟨u, mem_inter.mpr
          ⟨mem_pairNeighbors_iff.mpr ⟨Ne.symm hwx, hxu.symm, Ne.symm hwu, hxwu_1⟩, hu⟩, rfl⟩⟩
    have hx_not_wuv : x ∉ tripleEdge w u v := by simp [tripleEdge_def, Ne.symm hwx, hxu, hxv]
    have hwuv_not_Ox : tripleEdge w u v ∉ O_x := fun hm ↦ hx_not_wuv (mem_filter.mp hm).2
    have hwuv_C : tripleEdge w u v ∈ C := mem_inter.mpr
      ⟨mem_image.mpr ⟨((w, u), v), mem_product.mpr ⟨hwu_pair, hv⟩, rfl⟩,
       mem_sdiff.mpr ⟨hΓ hwuv, hwuv_not_Ox⟩⟩
    have hwuv_2 : tripleEdge w u v ∈ Γ₂ := mem_sdiff.mpr ⟨hwuv, hwuv_not_Ox⟩
    exact mem_biUnion.mpr ⟨tripleEdge w u v, mem_inter.mpr ⟨hwuv_C, hwuv_2⟩,
      mem_image.mpr ⟨(u, v), mem_product.mpr
        ⟨mem_inter.mpr ⟨by simp [tripleEdge_def], hu⟩,
         mem_inter.mpr ⟨by simp [tripleEdge_def], hv⟩⟩, rfl⟩⟩
  have hF_le : ∀ e ∈ C ∩ Γ₂, #(F_edge e) ≤ 2 := by
    intro e he
    rcases mem_image.mp (mem_inter.mp (mem_inter.mp he).1).1 with ⟨p, _, hp_eq⟩
    have he3 : #e ≤ 3 := by
      rw [← hp_eq, tripleEdge_def]
      calc #({p.1.1, p.1.2, p.2} : Finset (Fin N))
          ≤ #({p.1.2, p.2} : Finset (Fin N)) + 1 := card_insert_le _ _
        _ ≤ #({p.2} : Finset (Fin N)) + 1 + 1 := Nat.add_le_add_right (card_insert_le _ _) 1
        _ = 3 := by simp
    have hdisj_e : Disjoint (e ∩ U) (e ∩ V) := hUV.mono inter_subset_right inter_subset_right
    have hsum_le : #(e ∩ U) + #(e ∩ V) ≤ 3 := by
      rw [← card_union_of_disjoint hdisj_e]
      exact (card_le_card (union_subset inter_subset_left inter_subset_left)).trans he3
    have hprod_le : #(e ∩ U) * #(e ∩ V) ≤ 2 := by
      rcases (by omega : #(e ∩ U) = 0 ∨ #(e ∩ U) = 1 ∨ #(e ∩ U) = 2 ∨ #(e ∩ U) = 3) with
        h | h | h | h <;> simp [h] <;> omega
    exact card_image_le.trans ((card_product _ _).trans_le hprod_le)
  have hnat : #(x2SubSet i st U V n x Γ) ≤ 2 * #(C ∩ Γ₂) := by
    refine (card_le_card hcov).trans (card_biUnion_le.trans ?_)
    calc ∑ e ∈ C ∩ Γ₂, #(F_edge e)
        ≤ ∑ _e ∈ C ∩ Γ₂, 2 := Finset.sum_le_sum hF_le
      _ = 2 * #(C ∩ Γ₂) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [x2SubCount_def]
  exact_mod_cast hnat

/-- Super-polynomial conditioned Chernoff tail bound `≤ exp(-(n * (log N)^3 + 2))` on the
heavy-root mixed closure piece `x2SubCount` intersected with `eventPPair` at step `i + 1`
(instantiated at `(U, V) = (A, B)` for $X_2^A$ and `(U, V) = (B, A)` for $X_2^B$). -/
theorem stepCoin_x2SubCount_gt_le {β C_min C_max : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ betaZero) (hC_min : 0 < C_min) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃n i : ℕ⦄,
      C_min * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) →
      (n : ℝ) ≤ C_max * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) →
      i < stepCount β N →
      ∀ (st : NibbleState N) ⦃U V : Finset (Fin N)⦄ ⦃x : Fin N⦄,
        Disjoint U V → #U = n → #V = n → x ∉ U ∪ V →
        (stepCoinMeasure N i st).real
          {z | 10 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) <
              x2SubCount i st U V n x (gammaFromCoin st z) ∧
            eventPPair N (i + 1) (coinToNextState st z)} ≤
          Real.exp (-((n : ℝ) * (Real.log (N : ℝ)) ^ 3 + 2)) := by
  obtain ⟨N₀, hReady⟩ := exists_stepQ23Ready (C_max := C_max) hβ0 hβ1 hC_min
  refine ⟨N₀, fun N hN n i hn_lo hn_hi hi st U V x hUV hU hV hx ↦ ?_⟩
  classical
  have hR := hReady hN hn_lo hn_hi hi
  have hN3 : 3 ≤ N := by have := hR.hN33; omega
  set O_x := openRootEdges st x
  set μ_up : ℝ := (5 / 2 : ℝ) * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ)
  have hμ0 : 0 ≤ μ_up := mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (by norm_num) (sigmaParam_nonneg N)) (sq_nonneg _)) (Real.sqrt_nonneg _))
    (Nat.cast_nonneg _)
  let A_ev : Finset (Finset (Fin N)) → Prop := fun Γ₁ ↦
    (∑ P ∈ heavyPairsGamma N i Γ₁ U V n, (#(pairSetNeighbors Γ₁ P ∩ (U ∪ V)) : ℝ)) ≤ 4 * (n : ℝ)
  let B_ev : Finset (Finset (Fin N)) → Finset (Finset (Fin N)) → Prop := fun Γ₁ Γ₂ ↦
    2 * μ_up ≤ (#(x2SubCand i st U V n x Γ₁ ∩ Γ₂) : ℝ)
  have hsub_ev :
      {z : StepCoin st | 10 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) <
          x2SubCount i st U V n x (gammaFromCoin st z) ∧
        eventPPair N (i + 1) (coinToNextState st z)} ⊆
      {z | A_ev (gammaFromCoin st z ∩ O_x) ∧
        B_ev (gammaFromCoin st z ∩ O_x) (gammaFromCoin st z \ O_x)} := by
    rintro z ⟨hgt, hPP⟩
    have hΓ_sub : gammaFromCoin st z ⊆ st.openEdges := gammaFromCoin_subset st z
    have hΓ₁_picked : gammaFromCoin st z ∩ O_x ⊆ (coinToNextState st z).picked := by
      rw [coinToNextState_picked]; exact inter_subset_left.trans subset_union_right
    have hsq : 4 * (2 * (n : ℝ)) * (((i + 1 : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ 9) ≤
        (zThr N i n) ^ 2 := by
      rw [zThr_def]; exact hR.hlem13_sq
    have hA : A_ev (gammaFromCoin st z ∩ O_x) :=
      (heavyPairsGamma_card_and_sum_le (by omega) hR.hn_pos hΓ₁_picked hPP hU hV hsq).2.1
    have hcov := x2SubCount_le_two_mul_cand (n := n) (i := i) hUV hx hΓ_sub
    have h10 : 10 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) =
        2 * (2 * μ_up) := by dsimp [μ_up]; ring
    exact ⟨hA, by dsimp [B_ev]; linarith⟩
  refine (measureReal_mono hsub_ev).trans ?_
  refine (measureReal_stepCoin_inter_le_of_cond_subset N i st O_x A_ev B_ev
    (Real.exp_pos _).le fun Γ₁ _ hA₁ ↦ ?_).2
  have hF_sub : x2SubCand i st U V n x Γ₁ ⊆ st.openEdges \ O_x := x2SubCand_subset st U V x Γ₁
  have hF_card : (#(x2SubCand i st U V n x Γ₁) : ℝ) ≤ 4 * (n : ℝ) ^ 2 :=
    card_x2SubCand_le st hV x hA₁
  have hμ_le : probParam N * (#(x2SubCand i st U V n x Γ₁) : ℝ) ≤ μ_up :=
    ((mul_le_mul_of_nonneg_left hF_card (probParam_nonneg N)).trans_eq
      (by ring : probParam N * (4 * (n : ℝ) ^ 2) = 4 * probParam N * (n : ℝ) ^ 2)).trans
      hR.hcand_mean
  refine (gammaSubMeasure_card_inter_ge_le hN3 hF_sub hμ_le hμ0).trans (Real.exp_le_exp.mpr ?_)
  have hdiv : μ_up / 4 =
      (5 / 8 : ℝ) * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) := by
    dsimp [μ_up]; ring
  linarith [hR.hsub_exp]

end ConditionedHeavyRootSub

/-! ### 3. Combined Step Tail Bounds for $X_2$ and $(X_2, X_3)$ in Lemma 12 -/

section CombinedX2X3Bounds

private theorem four_mul_exp_neg_add_two_le (X : ℝ) :
    4 * Real.exp (-(X + 2)) ≤ Real.exp (-X) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul h2 h2 zero_le_two (Real.exp_pos 1).le
      _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
  have h4e : 4 * Real.exp (-2) ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (-2)).le
    rwa [← Real.exp_add, show (2 : ℝ) + -2 = 0 by ring, Real.exp_zero] at hm
  calc 4 * Real.exp (-(X + 2))
      = (4 * Real.exp (-2)) * Real.exp (-X) := by rw [neg_add, Real.exp_add]; ring
    _ ≤ 1 * Real.exp (-X) := mul_le_mul_of_nonneg_right h4e (Real.exp_pos _).le
    _ = Real.exp (-X) := one_mul _

/-- Sharpened one-step upper-tail bound `≤ 3 * exp(-(n * (log N)^3 + 2))` on `x2Count` with
constant `33` (`12 + 1 + 10 + 10`) on the `σ * q_i^2 * √N * n` error term. -/
theorem stepCoin_x2Count_gt_thirty_three_le {δ β C_min C_max : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ betaZero)
    (hC_min : 0 < C_min) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃n i : ℕ⦄,
      C_min * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) →
      (n : ℝ) ≤ C_max * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) →
      i < stepCount β N →
      ∀ ⦃st : NibbleState N⦄, eventG δ β n N i st →
      ∀ ⦃A B : Finset (Fin N)⦄ ⦃x : Fin N⦄,
        Disjoint A B → #A = n → #B = n → x ∉ A ∪ B →
        (stepCoinMeasure N i st).real
          {z | (6 * (sigmaParam N) ^ 2 * qTraj N i *
                (#(linkEdgesBetween st.openEdges A B x) : ℝ) +
              33 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) <
                x2Count st A B x z) ∧
            eventN N (i + 1) (coinToNextState st z) ∧
            eventPPair N (i + 1) (coinToNextState st z)} ≤
          3 * Real.exp (-((n : ℝ) * (Real.log (N : ℝ)) ^ 3 + 2)) := by
  obtain ⟨N₁, hHat⟩ := stepCoin_x2HatCount_ge_le (C_max := C_max) hδ0 hδ1 hβ0 hβ1 hC_min
  obtain ⟨N₂, hSub⟩ := stepCoin_x2SubCount_gt_le (C_max := C_max) hβ0 hβ1 hC_min
  obtain ⟨N₃, hReady⟩ := exists_stepQ23Ready (C_max := C_max) hβ0 hβ1 hC_min
  refine ⟨max (max N₁ N₂) N₃, fun N hN n i hn_lo hn_hi hi st hG A B x hAB hA hB hx ↦ ?_⟩
  have hN₁ : N₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN₂ : N₂ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hR := hReady ((le_max_right _ _).trans hN) hn_lo hn_hi hi
  have hQP : eventQPlus β n N i st := (eventG_def δ β n N i st ▸ hG).2.2.2.2.2.1
  let E_hat : Set (StepCoin st) :=
    {z | 6 * (sigmaParam N) ^ 2 * qTraj N i * (#(linkEdgesBetween st.openEdges A B x) : ℝ) <
      x2HatCount i st A B n x (gammaFromCoin st z)}
  let E_subA : Set (StepCoin st) :=
    {z | 10 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) <
        x2SubCount i st A B n x (gammaFromCoin st z) ∧
      eventPPair N (i + 1) (coinToNextState st z)}
  let E_subB : Set (StepCoin st) :=
    {z | 10 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) <
        x2SubCount i st B A n x (gammaFromCoin st z) ∧
      eventPPair N (i + 1) (coinToNextState st z)}
  have hcov :
      {z : StepCoin st |
        (6 * (sigmaParam N) ^ 2 * qTraj N i * (#(linkEdgesBetween st.openEdges A B x) : ℝ) +
          33 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) <
            x2Count st A B x z) ∧
        eventN N (i + 1) (coinToNextState st z) ∧
        eventPPair N (i + 1) (coinToNextState st z)} ⊆
      E_hat ∪ E_subA ∪ E_subB := by
    rintro z ⟨hgt, hN_next, hPP_next⟩
    by_cases h1 : z ∈ E_hat
    · exact Or.inl (Or.inl h1)
    by_cases h2 : z ∈ E_subA
    · exact Or.inl (Or.inr h2)
    by_cases h3 : z ∈ E_subB
    · exact Or.inr h3
    exfalso
    have hhat_le : x2HatCount i st A B n x (gammaFromCoin st z) ≤
        6 * (sigmaParam N) ^ 2 * qTraj N i * (#(linkEdgesBetween st.openEdges A B x) : ℝ) :=
      le_of_not_gt h1
    have hsubA_le : x2SubCount i st A B n x (gammaFromCoin st z) ≤
        10 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) :=
      le_of_not_gt fun h ↦ h2 ⟨h, hPP_next⟩
    have hsubB_le : x2SubCount i st B A n x (gammaFromCoin st z) ≤
        10 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) :=
      le_of_not_gt fun h ↦ h3 ⟨h, hPP_next⟩
    have hsq : 4 * (2 * (n : ℝ)) * (((i + 1 : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ 9) ≤
        (zThr N i n) ^ 2 := by rw [zThr_def]; exact hR.hlem13_sq
    have hz24 : 24 ≤ zThr N i n := by rw [zThr_def]; exact hR.hz_ge_24
    have hz_q2 : zThr N i n ≤ (qTraj N i) ^ 2 * sigmaParam N * Real.sqrt (N : ℝ) := by
      rw [zThr_def]; exact hR.hz_le_q2
    have hAB_le := x2ABCount_le (by have := hR.hN33; omega) hR.hn_pos hi.le
      hQP hN_next hPP_next hAB hA hB hx hsq hz24 hz_q2
    have hB2_8 := x2B2Count_le (x := x) (by have := hR.hN33; omega) hR.hn_pos
      hPP_next hAB hA hB hsq
    have hB2_le : x2B2Count i st A B n x (gammaFromCoin st z) ≤
        sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) := by
      have h8 : (8 : ℝ) ≤ sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) := by
        linarith [hR.h16_le_q2]
      exact hB2_8.trans (mul_le_mul_of_nonneg_right h8 (Nat.cast_nonneg n))
    have hsum := x2Count_le_sum_pieces i st A B n x z
    linarith
  have h1 := hHat hN₁ hn_lo hn_hi hi hG hAB hA hB hx
  have h2 := hSub hN₂ hn_lo hn_hi hi st hAB hA hB hx
  have h3 := hSub hN₂ hn_lo hn_hi hi st hAB.symm hB hA (union_comm A B ▸ hx)
  calc (stepCoinMeasure N i st).real _
      ≤ (stepCoinMeasure N i st).real (E_hat ∪ E_subA ∪ E_subB) := measureReal_mono hcov
    _ ≤ (stepCoinMeasure N i st).real (E_hat ∪ E_subA) +
          (stepCoinMeasure N i st).real E_subB := measureReal_union_le _ _
    _ ≤ (stepCoinMeasure N i st).real E_hat + (stepCoinMeasure N i st).real E_subA +
          (stepCoinMeasure N i st).real E_subB := by
        linarith [measureReal_union_le E_hat E_subA (μ := stepCoinMeasure N i st)]
    _ ≤ 3 * Real.exp (-((n : ℝ) * (Real.log (N : ℝ)) ^ 3 + 2)) := by linarith

/-- One-step upper-tail bound `≤ Real.exp (-n * (log N)^3)` on `x2Count` at threshold
`6 * σ^2 * q_i * |O_i(A, B, x)| + 100 * σ * q_i^2 * √N * n`. -/
theorem stepCoin_x2Count_gt_le {δ β C_min C_max : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ betaZero)
    (hC_min : 0 < C_min) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃n i : ℕ⦄,
      C_min * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) →
      (n : ℝ) ≤ C_max * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) →
      i < stepCount β N →
      ∀ ⦃st : NibbleState N⦄, eventG δ β n N i st →
      ∀ ⦃A B : Finset (Fin N)⦄ ⦃x : Fin N⦄,
        Disjoint A B → #A = n → #B = n → x ∉ A ∪ B →
        (stepCoinMeasure N i st).real
          {z | (6 * (sigmaParam N) ^ 2 * qTraj N i *
                (#(linkEdgesBetween st.openEdges A B x) : ℝ) +
              100 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) <
                x2Count st A B x z) ∧
            eventN N (i + 1) (coinToNextState st z) ∧
            eventPPair N (i + 1) (coinToNextState st z)} ≤
          Real.exp (-(n : ℝ) * (Real.log (N : ℝ)) ^ 3) := by
  obtain ⟨N₀, hx2⟩ := stepCoin_x2Count_gt_thirty_three_le (C_max := C_max) hδ0 hδ1 hβ0 hβ1 hC_min
  refine ⟨N₀, fun N hN n i hn_lo hn_hi hi st hG A B x hAB hA hB hx ↦ ?_⟩
  have hterm_nn : 0 ≤ sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (sigmaParam_nonneg N) (sq_nonneg _))
      (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)
  have hmono : (stepCoinMeasure N i st).real
        {z | (6 * (sigmaParam N) ^ 2 * qTraj N i *
              (#(linkEdgesBetween st.openEdges A B x) : ℝ) +
            100 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) <
              x2Count st A B x z) ∧
          eventN N (i + 1) (coinToNextState st z) ∧
          eventPPair N (i + 1) (coinToNextState st z)} ≤
      (stepCoinMeasure N i st).real
        {z | (6 * (sigmaParam N) ^ 2 * qTraj N i *
              (#(linkEdgesBetween st.openEdges A B x) : ℝ) +
            33 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) <
              x2Count st A B x z) ∧
          eventN N (i + 1) (coinToNextState st z) ∧
          eventPPair N (i + 1) (coinToNextState st z)} :=
    measureReal_mono fun z ⟨hz, hN1, hPP1⟩ ↦ ⟨by linarith, hN1, hPP1⟩
  have hexp_pos := Real.exp_pos (-((n : ℝ) * (Real.log (N : ℝ)) ^ 3 + 2))
  exact hmono.trans ((hx2 hN hn_lo hn_hi hi hG hAB hA hB hx).trans
    ((by linarith : 3 * Real.exp (-((n : ℝ) * (Real.log (N : ℝ)) ^ 3 + 2)) ≤
      4 * Real.exp (-((n : ℝ) * (Real.log (N : ℝ)) ^ 3 + 2))).trans
      ((four_mul_exp_neg_add_two_le ((n : ℝ) * (Real.log (N : ℝ)) ^ 3)).trans_eq
        (by congr 1; ring))))

/-- Combined `(X_2, X_3)` one-step tail bound: outside failure probability at most
`4 * exp(-(n * (log N)^3 + 2))`, whenever `eventN` and `eventPPair` hold at step `i + 1`,
`x2Count ≤ 6 * σ^2 * q_i * |O_i(A,B,x)| + 33 * σ * q_i^2 * √N * n`,
`x3Count ≤ σ^2 * q_i * |O_i(A,B,x)|`, and `x3Count ≤ σ^2 * q_i^2 * n^2`. -/
theorem stepCoin_x2_and_x3_gt_inter_le {δ β C_min C_max : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ betaZero)
    (hC_min : 0 < C_min) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃n i : ℕ⦄,
      C_min * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) →
      (n : ℝ) ≤ C_max * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) →
      i < stepCount β N →
      ∀ ⦃st : NibbleState N⦄, eventG δ β n N i st →
      ∀ ⦃A B : Finset (Fin N)⦄ ⦃x : Fin N⦄,
        Disjoint A B → #A = n → #B = n → x ∉ A ∪ B →
        (stepCoinMeasure N i st).real
          {z | ¬ (x2Count st A B x z ≤
                6 * (sigmaParam N) ^ 2 * qTraj N i *
                  (#(linkEdgesBetween st.openEdges A B x) : ℝ) +
                33 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) ∧
              x3Count st A B x z ≤
                (sigmaParam N) ^ 2 * qTraj N i *
                  (#(linkEdgesBetween st.openEdges A B x) : ℝ) ∧
              x3Count st A B x z ≤
                (sigmaParam N) ^ 2 * (qTraj N i) ^ 2 * (n : ℝ) ^ 2) ∧
            eventN N (i + 1) (coinToNextState st z) ∧
            eventPPair N (i + 1) (coinToNextState st z)} ≤
          4 * Real.exp (-((n : ℝ) * (Real.log (N : ℝ)) ^ 3 + 2)) := by
  obtain ⟨N₁, hx2⟩ := stepCoin_x2Count_gt_thirty_three_le (C_max := C_max) hδ0 hδ1 hβ0 hβ1 hC_min
  obtain ⟨N₂, hx3⟩ := stepCoin_x3Count_gt_one_le (C_max := C_max) hδ0 hδ1 hβ0 hβ1 hC_min
  refine ⟨max N₁ N₂, fun N hN n i hn_lo hn_hi hi st hG A B x hAB hA hB hx ↦ ?_⟩
  have hQ_hi := ((eventG_def δ β n N i st ▸ hG).2.2.2.2.2.2 A B x hAB hA hB hx).2
  have hF_sq : (sigmaParam N) ^ 2 * qTraj N i * (#(linkEdgesBetween st.openEdges A B x) : ℝ) ≤
      (sigmaParam N) ^ 2 * (qTraj N i) ^ 2 * (n : ℝ) ^ 2 := by
    calc (sigmaParam N) ^ 2 * qTraj N i * (#(linkEdgesBetween st.openEdges A B x) : ℝ)
        ≤ (sigmaParam N) ^ 2 * qTraj N i * (qTraj N i * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hQ_hi (mul_nonneg (sq_nonneg _) (qTraj_nonneg N i))
      _ = (sigmaParam N) ^ 2 * (qTraj N i) ^ 2 * (n : ℝ) ^ 2 := by ring
  let E₂ : Set (StepCoin st) :=
    {z | (6 * (sigmaParam N) ^ 2 * qTraj N i * (#(linkEdgesBetween st.openEdges A B x) : ℝ) +
        33 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) <
          x2Count st A B x z) ∧
      eventN N (i + 1) (coinToNextState st z) ∧
      eventPPair N (i + 1) (coinToNextState st z)}
  let E₃ : Set (StepCoin st) :=
    {z | (sigmaParam N) ^ 2 * qTraj N i * (#(linkEdgesBetween st.openEdges A B x) : ℝ) <
      x3Count st A B x z}
  have hcov :
      {z : StepCoin st | ¬ (x2Count st A B x z ≤
            6 * (sigmaParam N) ^ 2 * qTraj N i *
              (#(linkEdgesBetween st.openEdges A B x) : ℝ) +
            33 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) ∧
          x3Count st A B x z ≤
            (sigmaParam N) ^ 2 * qTraj N i *
              (#(linkEdgesBetween st.openEdges A B x) : ℝ) ∧
          x3Count st A B x z ≤
            (sigmaParam N) ^ 2 * (qTraj N i) ^ 2 * (n : ℝ) ^ 2) ∧
        eventN N (i + 1) (coinToNextState st z) ∧
        eventPPair N (i + 1) (coinToNextState st z)} ⊆ E₂ ∪ E₃ := by
    rintro z ⟨hnot, hN1, hPP1⟩
    by_cases hz2 : z ∈ E₂
    · exact Or.inl hz2
    by_cases hz3 : z ∈ E₃
    · exact Or.inr hz3
    exfalso
    have hx2_le := le_of_not_gt fun h ↦ hz2 ⟨h, hN1, hPP1⟩
    have hx3_le : x3Count st A B x z ≤
        (sigmaParam N) ^ 2 * qTraj N i * (#(linkEdgesBetween st.openEdges A B x) : ℝ) :=
      le_of_not_gt hz3
    exact hnot ⟨hx2_le, hx3_le, hx3_le.trans hF_sq⟩
  have hb2 : (stepCoinMeasure N i st).real E₂ ≤
      3 * Real.exp (-((n : ℝ) * (Real.log (N : ℝ)) ^ 3 + 2)) :=
    hx2 ((le_max_left _ _).trans hN) hn_lo hn_hi hi hG hAB hA hB hx
  have hb3 : (stepCoinMeasure N i st).real E₃ ≤
      Real.exp (-((n : ℝ) * (Real.log (N : ℝ)) ^ 3 + 2)) :=
    (hx3 ((le_max_right _ _).trans hN) hn_lo hn_hi hi hG hAB hA hB hx).trans_eq
      (by congr 1; ring)
  calc (stepCoinMeasure N i st).real _
      ≤ (stepCoinMeasure N i st).real (E₂ ∪ E₃) := measureReal_mono hcov
    _ ≤ (stepCoinMeasure N i st).real E₂ + (stepCoinMeasure N i st).real E₃ :=
        measureReal_union_le _ _
    _ ≤ 4 * Real.exp (-((n : ℝ) * (Real.log (N : ℝ)) ^ 3 + 2)) := by linarith

/-- Combined `(X_2, X_3)` one-step tail bound `≤ exp(-n * (log N)^3)` at thresholds with
constants `(100, 2)`. -/
theorem stepCoin_not_x2_x3_bounds_le {δ β C_min C_max : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ betaZero)
    (hC_min : 0 < C_min) :
    ∃ N₀ : ℕ, ∀ ⦃N : ℕ⦄, N₀ ≤ N → ∀ ⦃n i : ℕ⦄,
      C_min * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) ≤ (n : ℝ) →
      (n : ℝ) ≤ C_max * Real.sqrt ((N : ℝ) * Real.log (N : ℝ)) →
      i < stepCount β N →
      ∀ ⦃st : NibbleState N⦄, eventG δ β n N i st →
      ∀ ⦃A B : Finset (Fin N)⦄ ⦃x : Fin N⦄,
        Disjoint A B → #A = n → #B = n → x ∉ A ∪ B →
        (stepCoinMeasure N i st).real
          {z | ¬ (x2Count st A B x z ≤
                6 * (sigmaParam N) ^ 2 * qTraj N i *
                  (#(linkEdgesBetween st.openEdges A B x) : ℝ) +
                100 * sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) ∧
              x3Count st A B x z ≤
                2 * (sigmaParam N) ^ 2 * qTraj N i *
                  (#(linkEdgesBetween st.openEdges A B x) : ℝ)) ∧
            eventN N (i + 1) (coinToNextState st z) ∧
            eventPPair N (i + 1) (coinToNextState st z)} ≤
          Real.exp (-(n : ℝ) * (Real.log (N : ℝ)) ^ 3) := by
  obtain ⟨N₀, h23⟩ := stepCoin_x2_and_x3_gt_inter_le (C_max := C_max) hδ0 hδ1 hβ0 hβ1 hC_min
  refine ⟨N₀, fun N hN n i hn_lo hn_hi hi st hG A B x hAB hA hB hx ↦ ?_⟩
  have hterm_nn : 0 ≤ sigmaParam N * (qTraj N i) ^ 2 * Real.sqrt (N : ℝ) * (n : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (sigmaParam_nonneg N) (sq_nonneg _))
      (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)
  have hx3_nn : 0 ≤ (sigmaParam N) ^ 2 * qTraj N i *
      (#(linkEdgesBetween st.openEdges A B x) : ℝ) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (qTraj_nonneg N i)) (Nat.cast_nonneg _)
  refine (measureReal_mono ?_).trans ((h23 hN hn_lo hn_hi hi hG hAB hA hB hx).trans
    ((four_mul_exp_neg_add_two_le ((n : ℝ) * (Real.log (N : ℝ)) ^ 3)).trans_eq
      (by congr 1; ring)))
  rintro z ⟨hnot, hN1, hPP1⟩
  exact ⟨fun ⟨h1, h2, _⟩ ↦ hnot ⟨by linarith, by linarith⟩, hN1, hPP1⟩

end CombinedX2X3Bounds

end Papers.arxiv_2504_06076
