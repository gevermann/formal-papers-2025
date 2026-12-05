module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajni Dabas, Samir Khuller, Emilie Rivkin,
   "Capacitated Partition Vertex Cover and Partition Edge Cover", arXiv:2512.17844,
   https://arxiv.org/abs/2512.17844. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_17844.IRMatrix

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extreme-Point Rank Counting for Dynamic `LP-IR` (`lem:count`)

This module proves `lem_count_general`, the unified extreme-point rank counting lemma
(`main.tex:524-571`) for both hard-capacitated (`|W| ≤ |U_1| + ω`) and soft-capacitated
(`|W| ≤ ω`) dynamic `LP-IR` instances.
-/

public section

namespace Papers.arxiv_2512_17844

open Finset Matrix

section IterativeRounding

variable {V : Type*} [Fintype V] [DecidableEq V] {ω : ℕ}

/-! ### Part 3: Extreme-Point Rank Counting (`lem:count`) -/

section RankCounting

variable {I : CPVCInstance V ω}

/-- **Unified Lemma `lem:count` (`main.tex:524-571`)**: at any terminating extreme point `z` of
`LP-IR(S)`, the number of low-fractional vertices `W` satisfies
- `|W| ≤ |U_1| + ω` when `isHard = true` (where `U_1 = {u ∈ U_> | x*_u = 1}`), and
- `|W| ≤ ω` when `isHard = false` (soft-capacitated case, no `x_u ≤ 1` upper-bound rows). -/
theorem lem_count_general (S : IRState I) (isHard : Bool) (hRank : 1 ≤ I.rank)
    (hV : S.Valid I isHard) {z : IRVar I S → ℝ}
    (hvtx : Matrix.IsVertex (irMatrix I S isHard true) (irRhs I S isHard true) z)
    (hterm : S.IsTerminating I (decodeX S z) (decodeY S z)) :
    S.Wset.card ≤
      (if isHard then (S.Uset.filter fun u ↦ decodeX S z u = 1).card else 0) + ω := by
  classical
  set x := decodeX S z
  set y := decodeY S z
  have hF : S.IsLPIRFeasible I isHard x y :=
    (irMatrix_mulVec_le_iff S isHard true hV.Uset_sub z).1 (Matrix.isVertex_iff.1 hvtx).1
  have hf_pos : (0 : ℝ) < (I.rank : ℝ) := by exact_mod_cast (by omega : 0 < I.rank)
  have hinv_pos : (0 : ℝ) < (I.rank : ℝ)⁻¹ := inv_pos.2 hf_pos
  have hinv_le_one : (I.rank : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast hRank)
  have hx_w_pos (w : V) (hw : w ∈ S.Wset) : 0 < x w :=
    lt_of_le_of_ne (hF.x_nonneg w (Finset.mem_sdiff.1 hw).1)
      (Ne.symm (hterm.no_zero w (Finset.mem_sdiff.1 hw).1))
  have hx_w_lt (w : V) (hw : w ∈ S.Wset) : x w < (I.rank : ℝ)⁻¹ :=
    lt_of_le_of_ne (hF.x_ub_W rfl w hw) (hterm.no_boundary w (Finset.mem_sdiff.1 hw).1)
  let tight : Finset (IRRow I S isHard true) :=
    Matrix.tightRows (irMatrix I S isHard true) (irRhs I S isHard true) z
  let wFull (w : V) : Prop :=
    ∀ e ∈ S.remEdges, w ∈ e → y e w = 0 ∨ y e w = x w
  let spanS : Finset (IRRow I S isHard true) :=
    tight.filter fun r ↦
      match r with
      | .cap v => v.1 ∈ S.Uset ∨ ¬ wFull v.1
      | .edgeCov e => (S.Uset.filter fun u ↦ u ∈ e.1).Nonempty
      | _ => True
  have hspan : ∀ d : IRVar I S → ℝ,
      (∀ r ∈ spanS, (irMatrix I S isHard true *ᵥ d) r = 0) →
      ∀ r ∈ tight, (irMatrix I S isHard true *ᵥ d) r = 0 := by
    intro d hd r hr
    by_cases hrs : r ∈ spanS
    · exact hd r hrs
    · simp only [spanS, Finset.mem_filter, hr, true_and] at hrs
      cases r with
      | edgeCov e =>
        have hnoU : ∀ u ∈ S.Uset, u ∉ e.1 := by
          intro u hu hue
          exact hrs ⟨u, Finset.mem_filter.2 ⟨hu, hue⟩⟩
        have hnoW : ∀ w ∈ S.Wset, w ∉ e.1 := by
          intro w hw hwe
          have htight := Matrix.mem_tightRows.1 hr
          rw [irMatrix_mulVec_edgeCov, irRhs_edgeCov] at htight
          have hW_eq : S.incUndec e.1 = S.Wset.filter (fun v ↦ v ∈ e.1) := by
            ext v
            simp only [IRState.mem_incUndec, Finset.mem_filter, IRState.mem_Wset]
            exact ⟨fun ⟨hv, hve⟩ ↦ ⟨⟨hv, fun hu ↦ hnoU v hu hve⟩, hve⟩,
              fun ⟨⟨hv, _⟩, hve⟩ ↦ ⟨hv, hve⟩⟩
          have hsum_lt : ∑ v ∈ S.Wset.filter (fun v ↦ v ∈ e.1), y e.1 v <
              ((S.Wset.filter (fun v ↦ v ∈ e.1)).card : ℝ) * (I.rank : ℝ)⁻¹ := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            refine Finset.sum_lt_sum_of_nonempty ⟨w, Finset.mem_filter.2 ⟨hw, hwe⟩⟩ fun v hv ↦ ?_
            rw [Finset.mem_filter] at hv
            have hlt1 : y e.1 v ≤ x v := hF.coupling e.1 e.2 v (Finset.mem_sdiff.1 hv.1).1 hv.2
            exact hlt1.trans_lt (hx_w_lt v hv.1)
          have hD_le : ∑ v ∈ S.incDec e.1, S.yBar e.1 v ≤
              ((S.incDec e.1).card : ℝ) * (I.rank : ℝ)⁻¹ := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            exact Finset.sum_le_sum fun v hv ↦
              hV.yBar_le_invF e.1 e.2 v (IRState.mem_incDec.1 hv).1
          have hcard_le : (S.Wset.filter (fun v ↦ v ∈ e.1)).card +
              (S.incDec e.1).card ≤ I.rank := by
            have hdisj : Disjoint (S.Wset.filter fun v ↦ v ∈ e.1) (S.incDec e.1) := by
              refine Finset.disjoint_left.2 fun v hv1 hv2 ↦ ?_
              have hv_und : v ∈ S.undecided := (Finset.mem_sdiff.1 (Finset.mem_filter.1 hv1).1).1
              exact (Finset.mem_sdiff.1 hv_und).2 (IRState.mem_incDec.1 hv2).1
            rw [← Finset.card_union_of_disjoint hdisj]
            have hsub : ((S.Wset.filter (fun v ↦ v ∈ e.1) ∪ S.incDec e.1 : Finset V) : Set V) ⊆
                e.1 := by
              intro v hv
              simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_filter,
                IRState.mem_incDec] at hv
              rcases hv with h | h <;> exact h.2
            have he_mem : e.1 ∈ I.H.edgeSet := I.mem_edgeFinset.1 (Finset.mem_sdiff.1 e.2).1
            calc (S.Wset.filter (fun v ↦ v ∈ e.1) ∪ S.incDec e.1).card
                = ((S.Wset.filter (fun v ↦ v ∈ e.1) ∪ S.incDec e.1 : Finset V) : Set V).ncard :=
                  (Set.ncard_coe_finset _).symm
              _ ≤ e.1.ncard := Set.ncard_le_ncard hsub (Set.toFinite e.1)
              _ ≤ I.rank := I.card_le_rank he_mem
          have hcard_R : (((S.Wset.filter (fun v ↦ v ∈ e.1)).card : ℝ) +
              ((S.incDec e.1).card : ℝ)) * (I.rank : ℝ)⁻¹ ≤ 1 := by
            have hc : ((S.Wset.filter (fun v ↦ v ∈ e.1)).card : ℝ) +
                ((S.incDec e.1).card : ℝ) ≤ (I.rank : ℝ) := by exact_mod_cast hcard_le
            calc _ ≤ (I.rank : ℝ) * (I.rank : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hc hinv_pos.le
              _ = 1 := mul_inv_cancel₀ hf_pos.ne'
          rw [hW_eq] at htight
          linarith
        rw [irMatrix_mulVec_edgeCov]
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        rw [IRState.mem_incUndec] at hv
        by_cases hu : v ∈ S.Uset
        · exact absurd hv.2 (hnoU v hu)
        · exact absurd hv.2 (hnoW v (Finset.mem_sdiff.2 ⟨hv.1, hu⟩))
      | cap v =>
        dsimp only at hrs
        push Not at hrs
        obtain ⟨hv_notU, hfull⟩ := hrs
        have hvW : v.1 ∈ S.Wset := Finset.mem_sdiff.2 ⟨v.2, hv_notU⟩
        let Ev := S.remInc v.1
        let B := Ev.filter fun e ↦ y e v.1 = x v.1
        have hAB (e : Set V) (he : e ∈ Ev) :
            (e ∉ B → decodeY S d e v.1 = 0) ∧ (e ∈ B → decodeY S d e v.1 = decodeX S d v.1) := by
          have he' := IRState.mem_remInc.1 he
          have hp : (e, v.1) ∈ S.activePairs := IRState.mem_activePairs.2 ⟨he'.1, he'.2, v.2⟩
          constructor
          · intro hnotB
            have hy0 : y e v.1 = 0 := (hfull e he'.1 he'.2).resolve_right fun h ↦
              hnotB (Finset.mem_filter.2 ⟨he, h⟩)
            have htight_nn :
                IRRow.yNN (isHard := isHard) (hasBox := true) ⟨(e, v.1), hp⟩ ∈ spanS := by
              refine Finset.mem_filter.2 ⟨Matrix.mem_tightRows.2 ?_, trivial⟩
              rw [irMatrix_mulVec_yNN, irRhs_yNN]
              have : z (Sum.inr ⟨(e, v.1), hp⟩) = y e v.1 := (decodeY_of_mem hp).symm
              linarith
            have hd0 := hd _ htight_nn
            rw [irMatrix_mulVec_yNN] at hd0
            rw [decodeY_of_mem hp]
            linarith
          · intro hB
            have hyx : y e v.1 = x v.1 := (Finset.mem_filter.1 hB).2
            have htight_c :
                IRRow.coupling (isHard := isHard) (hasBox := true) ⟨(e, v.1), hp⟩ ∈ spanS := by
              refine Finset.mem_filter.2 ⟨Matrix.mem_tightRows.2 ?_, trivial⟩
              rw [irMatrix_mulVec_coupling, irRhs_coupling]
              change y e v.1 - x v.1 = 0
              linarith
            have hd0 := hd _ htight_c
            rw [irMatrix_mulVec_coupling] at hd0
            linarith
        have hcap_tight := Matrix.mem_tightRows.1 hr
        rw [irMatrix_mulVec_cap, irRhs_cap] at hcap_tight
        have hsum_z : ∑ e ∈ Ev, y e v.1 = (B.card : ℝ) * x v.1 := by
          calc ∑ e ∈ Ev, y e v.1
              = ∑ e ∈ Ev, if e ∈ B then x v.1 else 0 := Finset.sum_congr rfl fun e he ↦ by
                split_ifs with hB
                · exact (Finset.mem_filter.1 hB).2
                · have he' := IRState.mem_remInc.1 he
                  exact (hfull e he'.1 he'.2).resolve_right fun h ↦
                    hB (Finset.mem_filter.2 ⟨he, h⟩)
            _ = ∑ _e ∈ B, x v.1 := by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                  Finset.inter_eq_right.2 (Finset.filter_subset _ _)]
            _ = (B.card : ℝ) * x v.1 := by simp
        have hcap_eq : ((I.cap v.1 - (S.ownedBy v.1).card : ℕ) : ℝ) = (B.card : ℝ) := by
          have hmul : (B.card : ℝ) * x v.1 =
              ((I.cap v.1 - (S.ownedBy v.1).card : ℕ) : ℝ) * x v.1 := by linarith
          exact (mul_right_cancel₀ (hx_w_pos v.1 hvW).ne' hmul).symm
        rw [irMatrix_mulVec_cap, hcap_eq]
        have hsum_d : ∑ e ∈ Ev, decodeY S d e v.1 = (B.card : ℝ) * decodeX S d v.1 := by
          calc ∑ e ∈ Ev, decodeY S d e v.1
              = ∑ e ∈ Ev, if e ∈ B then decodeX S d v.1 else 0 := Finset.sum_congr rfl fun e he ↦ by
                split_ifs with hB
                · exact (hAB e he).2 hB
                · exact (hAB e he).1 hB
            _ = ∑ _e ∈ B, decodeX S d v.1 := by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                  Finset.inter_eq_right.2 (Finset.filter_subset _ _)]
            _ = (B.card : ℝ) * decodeX S d v.1 := by simp
        change (∑ e ∈ Ev, decodeY S d e v.1) - (B.card : ℝ) * decodeX S d v.1 = 0
        rw [hsum_d, sub_self]
      | _ => exact absurd trivial hrs
  have hrank_le : Fintype.card (IRVar I S) ≤ spanS.card :=
    card_le_card_of_tightRows_orthogonal hvtx spanS hspan
  let F_grp : Finset (IRRow I S isHard true) := Finset.univ.image IRRow.groupCov
  let F_capU : Finset (IRRow I S isHard true) :=
    S.Uset.attach.image fun u ↦ IRRow.cap ⟨u.1, hV.Uset_sub u.2⟩
  let F_ubH : Finset (IRRow I S isHard true) :=
    if hh : isHard = true then
      (S.Uset.filter fun u ↦ x u = 1).attach.image
        fun u ↦ IRRow.xUB_hard ⟨u.1, hV.Uset_sub (Finset.mem_filter.1 u.2).1⟩ hh
    else ∅
  let F_edge (e : {e : Set V // e ∈ S.remEdges}) : Finset (IRRow I S isHard true) :=
    spanS.filter fun r ↦
      match r with
      | .edgeCov e' => e' = e
      | .yNN p => p.1.1 = e.1 ∧ p.1.2 ∈ S.Uset
      | _ => False
  let F_W (w : {w : V // w ∈ S.Wset}) : Finset (IRRow I S isHard true) :=
    spanS.filter fun r ↦
      match r with
      | .cap v => v.1 = w.1
      | .coupling p => p.1.2 = w.1
      | .yNN p => p.1.2 = w.1
      | _ => False
  have hspan_sub : spanS ⊆ F_grp ∪ F_capU ∪ F_ubH ∪
      Finset.univ.biUnion F_edge ∪ Finset.univ.biUnion F_W := by
    intro r hr
    have htight : r ∈ tight := (Finset.mem_filter.1 hr).1
    cases r with
    | groupCov g =>
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ g)))))
    | cap v =>
      by_cases hu : v.1 ∈ S.Uset
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ ?_)))
        exact Finset.mem_image.2 ⟨⟨v.1, hu⟩, Finset.mem_attach _ _, rfl⟩
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨⟨v.1, Finset.mem_sdiff.2 ⟨v.2, hu⟩⟩,
          Finset.mem_univ _, Finset.mem_filter.2 ⟨hr, rfl⟩⟩)
    | xUB_hard v hh =>
      have h1 : x v.1 = 1 := by
        have ht := Matrix.mem_tightRows.1 htight
        rwa [irMatrix_mulVec_xUB_hard] at ht
      have hvU : v.1 ∈ S.Uset := by
        by_contra hnotU
        have hlt := hx_w_lt v.1 (Finset.mem_sdiff.2 ⟨v.2, hnotU⟩)
        linarith
      refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
      dsimp only [F_ubH]
      rw [dite_eq_left hh]
      exact Finset.mem_image.2 ⟨⟨v.1, Finset.mem_filter.2 ⟨hvU, h1⟩⟩, Finset.mem_attach _ _, rfl⟩
    | edgeCov e =>
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨e, Finset.mem_univ _, Finset.mem_filter.2 ⟨hr, rfl⟩⟩))
    | yNN p =>
      have hact := IRState.mem_activePairs.1 p.2
      by_cases hu : p.1.2 ∈ S.Uset
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨⟨p.1.1, hact.1⟩, Finset.mem_univ _,
            Finset.mem_filter.2 ⟨hr, rfl, hu⟩⟩))
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨⟨p.1.2, Finset.mem_sdiff.2 ⟨hact.2.2, hu⟩⟩, Finset.mem_univ _,
            Finset.mem_filter.2 ⟨hr, rfl⟩⟩)
    | coupling p =>
      have hact := IRState.mem_activePairs.1 p.2
      by_cases hu : p.1.2 ∈ S.Uset
      · exfalso
        have ht := Matrix.mem_tightRows.1 htight
        rw [irMatrix_mulVec_coupling, irRhs_coupling] at ht
        exact hterm.no_tight_edge p.1.2 hact.2.2 (hF.x_lb_U rfl p.1.2 hu) p.1.1 hact.1 hact.2.1
          (by linarith)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨⟨p.1.2, Finset.mem_sdiff.2 ⟨hact.2.2, hu⟩⟩, Finset.mem_univ _,
            Finset.mem_filter.2 ⟨hr, rfl⟩⟩)
    | xLB v =>
      exfalso
      have ht := Matrix.mem_tightRows.1 htight
      rw [irMatrix_mulVec_xLB, irRhs_xLB] at ht
      have hxv : z (Sum.inl v) = x v.1 := (decodeX_of_mem v.2).symm
      by_cases hu : v.1 ∈ S.Uset
      · simp only [hu, true_and, ↓reduceIte] at ht
        exact hterm.no_boundary v.1 v.2 (by linarith)
      · simp only [hu, true_and, ↓reduceIte] at ht
        exact hterm.no_zero v.1 v.2 (by linarith)
    | xUB_W w hb =>
      exfalso
      have ht := Matrix.mem_tightRows.1 htight
      rw [irMatrix_mulVec_xUB_W, irRhs_xUB_W] at ht
      exact hterm.no_boundary w.1 (Finset.mem_sdiff.1 w.2).1 ht
  have hcard_grp : F_grp.card ≤ ω :=
    Finset.card_image_le.trans_eq (by simp)
  have hcard_capU : F_capU.card ≤ S.Uset.card :=
    Finset.card_image_le.trans_eq (by simp)
  have hcard_ubH : F_ubH.card ≤
      if isHard then (S.Uset.filter fun u ↦ x u = 1).card else 0 := by
    dsimp only [F_ubH]
    split_ifs with hh
    · exact Finset.card_image_le.trans_eq (by simp)
    · simp
  have hcard_edge (e : {e : Set V // e ∈ S.remEdges}) :
      (F_edge e).card ≤ (S.Uset.filter fun u ↦ u ∈ e.1).card := by
    let allE : Finset (IRRow I S isHard true) :=
      insert (IRRow.edgeCov e)
        ((S.Uset.filter fun u ↦ u ∈ e.1).attach.image fun u ↦
          IRRow.yNN ⟨(e.1, u.1), IRState.mem_activePairs.2
            ⟨e.2, (Finset.mem_filter.1 u.2).2, hV.Uset_sub (Finset.mem_filter.1 u.2).1⟩⟩)
    have hsub_all : F_edge e ⊆ allE := by
      intro r hr
      rw [Finset.mem_filter] at hr
      cases r with
      | edgeCov e' =>
        have : e' = e := hr.2; subst this
        exact Finset.mem_insert_self _ _
      | yNN p =>
        obtain ⟨hpe, hpu⟩ := hr.2
        have hact := IRState.mem_activePairs.1 p.2
        refine Finset.mem_insert_of_mem (Finset.mem_image.2
          ⟨⟨p.1.2, Finset.mem_filter.2 ⟨hpu, by rw [← hpe]; exact hact.2.1⟩⟩,
            Finset.mem_attach _ _, ?_⟩)
        congr 1; exact Subtype.ext (Prod.ext hpe.symm rfl)
      | _ => exact absurd hr.2 id
    have hall_le : allE.card ≤ (S.Uset.filter fun u ↦ u ∈ e.1).card + 1 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        (Finset.card_image_le.trans_eq (by simp)) 1)
    by_cases hU_ne : (S.Uset.filter fun u ↦ u ∈ e.1).Nonempty
    · have hssub : F_edge e ⊂ allE := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨hsub_all, fun heq ↦ ?_⟩
        have hcov_in : IRRow.edgeCov e ∈ spanS := by
          have h1 : IRRow.edgeCov e ∈ allE := Finset.mem_insert_self _ _
          rw [← heq] at h1
          exact (Finset.mem_filter.1 h1).1
        have hcov_tight := Matrix.mem_tightRows.1 (Finset.mem_filter.1 hcov_in).1
        rw [irMatrix_mulVec_edgeCov, irRhs_edgeCov] at hcov_tight
        have hyU0 : ∀ u ∈ S.Uset, u ∈ e.1 → y e.1 u = 0 := by
          intro u hu hue
          have hp : (e.1, u) ∈ S.activePairs :=
            IRState.mem_activePairs.2 ⟨e.2, hue, hV.Uset_sub hu⟩
          have hmem : IRRow.yNN (isHard := isHard) (hasBox := true) ⟨(e.1, u), hp⟩ ∈ allE :=
            Finset.mem_insert_of_mem (Finset.mem_image.2
              ⟨⟨u, Finset.mem_filter.2 ⟨hu, hue⟩⟩, Finset.mem_attach _ _, rfl⟩)
          have hin : IRRow.yNN (isHard := isHard) (hasBox := true) ⟨(e.1, u), hp⟩ ∈ tight :=
            (Finset.mem_filter.1 (Finset.mem_filter.1 (heq.symm ▸ hmem)).1).1
          have ht := Matrix.mem_tightRows.1 hin
          rw [irMatrix_mulVec_yNN, irRhs_yNN] at ht
          have : z (Sum.inr ⟨(e.1, u), hp⟩) = y e.1 u := (decodeY_of_mem hp).symm
          linarith
        have hsum_le : ∑ v ∈ S.incUndec e.1, y e.1 v ≤
            ((S.Wset.filter fun v ↦ v ∈ e.1).card : ℝ) * (I.rank : ℝ)⁻¹ := by
          have h1 : ∑ v ∈ S.incUndec e.1, y e.1 v =
              ∑ v ∈ S.Wset.filter (fun v ↦ v ∈ e.1), y e.1 v := by
            refine (Finset.sum_subset ?_ fun v hv hvnot ↦ ?_).symm
            · intro v hv
              rw [Finset.mem_filter] at hv
              exact IRState.mem_incUndec.2 ⟨(Finset.mem_sdiff.1 hv.1).1, hv.2⟩
            · rw [IRState.mem_incUndec] at hv
              have hu : v ∈ S.Uset := by
                by_contra hnot
                exact hvnot (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hv.1, hnot⟩, hv.2⟩)
              exact hyU0 v hu hv.2
          rw [h1, ← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun v hv ↦ by
            rw [Finset.mem_filter] at hv
            exact (hF.coupling e.1 e.2 v (Finset.mem_sdiff.1 hv.1).1 hv.2).trans
              (hF.x_ub_W rfl v hv.1)
        have hD_le : ∑ v ∈ S.incDec e.1, S.yBar e.1 v ≤
            ((S.incDec e.1).card : ℝ) * (I.rank : ℝ)⁻¹ := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun v hv ↦ hV.yBar_le_invF e.1 e.2 v (IRState.mem_incDec.1 hv).1
        have hcard_le : (S.Uset.filter fun v ↦ v ∈ e.1).card +
            (S.Wset.filter fun v ↦ v ∈ e.1).card +
            (S.incDec e.1).card ≤ I.rank := by
          have hUW : (S.Uset.filter fun v ↦ v ∈ e.1).card + (S.Wset.filter fun v ↦ v ∈ e.1).card =
              (S.incUndec e.1).card := by
            have heq_f : (S.Uset.filter fun v ↦ v ∈ e.1) ∪ (S.Wset.filter fun v ↦ v ∈ e.1) =
                S.incUndec e.1 := by
              ext v
              simp only [Finset.mem_union, Finset.mem_filter, IRState.mem_incUndec]
              constructor
              · rintro (⟨hu, hve⟩ | ⟨hw, hve⟩)
                · exact ⟨hV.Uset_sub hu, hve⟩
                · exact ⟨(Finset.mem_sdiff.1 hw).1, hve⟩
              · rintro ⟨hv, hve⟩
                by_cases hu : v ∈ S.Uset
                · exact Or.inl ⟨hu, hve⟩
                · exact Or.inr ⟨Finset.mem_sdiff.2 ⟨hv, hu⟩, hve⟩
            rw [← heq_f, Finset.card_union_of_disjoint
              (Finset.disjoint_filter_filter S.disjoint_Uset_Wset)]
          rw [hUW]
          have hdisj : Disjoint (S.incUndec e.1) (S.incDec e.1) := by
            refine Finset.disjoint_left.2 fun v h1 h2 ↦
              (Finset.mem_sdiff.1 (IRState.mem_incUndec.1 h1).1).2 (IRState.mem_incDec.1 h2).1
          rw [← Finset.card_union_of_disjoint hdisj]
          have hsub : ((S.incUndec e.1 ∪ S.incDec e.1 : Finset V) : Set V) ⊆ e.1 := by
            intro v hv
            simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, IRState.mem_incUndec,
              IRState.mem_incDec] at hv
            rcases hv with h | h <;> exact h.2
          have he_mem : e.1 ∈ I.H.edgeSet := I.mem_edgeFinset.1 (Finset.mem_sdiff.1 e.2).1
          calc (S.incUndec e.1 ∪ S.incDec e.1).card
              = ((S.incUndec e.1 ∪ S.incDec e.1 : Finset V) : Set V).ncard :=
                (Set.ncard_coe_finset _).symm
            _ ≤ e.1.ncard := Set.ncard_le_ncard hsub (Set.toFinite e.1)
            _ ≤ I.rank := I.card_le_rank he_mem
        have hU_pos : (0 : ℝ) < ((S.Uset.filter fun v ↦ v ∈ e.1).card : ℝ) := by
          exact_mod_cast Finset.card_pos.2 hU_ne
        have hsum_cards : (((S.Uset.filter fun v ↦ v ∈ e.1).card : ℝ) +
            ((S.Wset.filter fun v ↦ v ∈ e.1).card : ℝ) +
            ((S.incDec e.1).card : ℝ)) * (I.rank : ℝ)⁻¹ ≤ 1 := by
          have hc : ((S.Uset.filter fun v ↦ v ∈ e.1).card : ℝ) +
              ((S.Wset.filter fun v ↦ v ∈ e.1).card : ℝ) +
              ((S.incDec e.1).card : ℝ) ≤ (I.rank : ℝ) := by exact_mod_cast hcard_le
          calc _ ≤ (I.rank : ℝ) * (I.rank : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hc hinv_pos.le
            _ = 1 := mul_inv_cancel₀ hf_pos.ne'
        have hU_inv_pos : 0 < ((S.Uset.filter fun v ↦ v ∈ e.1).card : ℝ) * (I.rank : ℝ)⁻¹ :=
          mul_pos hU_pos hinv_pos
        linarith
      have hlt := Finset.card_lt_card hssub
      omega
    · have hemp : F_edge e = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro r hr
        rw [Finset.mem_filter] at hr
        cases r with
        | edgeCov e' =>
          have heq : e' = e := hr.2; subst heq
          exact hU_ne (Finset.mem_filter.1 hr.1).2
        | yNN p =>
          obtain ⟨hpe, hpu⟩ := hr.2
          have hact := IRState.mem_activePairs.1 p.2
          exact hU_ne ⟨p.1.2, Finset.mem_filter.2 ⟨hpu, hpe ▸ hact.2.1⟩⟩
        | _ => exact absurd hr.2 id
      simp [hemp]
  have hcard_W (w : {w : V // w ∈ S.Wset}) : (F_W w).card ≤ (S.remInc w.1).card := by
    let Ew := S.remInc w.1
    let pairRows : Finset (IRRow I S isHard true) :=
      (F_W w).filter fun r ↦ match r with | .coupling _ => True | .yNN _ => True | _ => False
    let capRows : Finset (IRRow I S isHard true) :=
      (F_W w).filter fun r ↦ match r with | .cap _ => True | _ => False
    have hsplit : F_W w ⊆ pairRows ∪ capRows := by
      intro r hr
      cases r with
      | cap _ => exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hr, trivial⟩)
      | coupling _ => exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hr, trivial⟩)
      | yNN _ => exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hr, trivial⟩)
      | _ => exact absurd (Finset.mem_filter.1 hr).2 id
    let toE : IRRow I S isHard true → Set V
      | .coupling p => p.1.1
      | .yNN p => p.1.1
      | _ => ∅
    have htoE_maps : ∀ r ∈ pairRows, toE r ∈ Ew := by
      intro r hr
      have hrW := (Finset.mem_filter.1 hr).1
      cases r with
      | coupling p =>
        have hact := IRState.mem_activePairs.1 p.2
        have hpw : p.1.2 = w.1 := (Finset.mem_filter.1 hrW).2
        exact IRState.mem_remInc.2 ⟨hact.1, hpw ▸ hact.2.1⟩
      | yNN p =>
        have hact := IRState.mem_activePairs.1 p.2
        have hpw : p.1.2 = w.1 := (Finset.mem_filter.1 hrW).2
        exact IRState.mem_remInc.2 ⟨hact.1, hpw ▸ hact.2.1⟩
      | _ => exact absurd (Finset.mem_filter.1 hr).2 id
    have htoE_inj : Set.InjOn toE pairRows := by
      intro r₁ hr₁ r₂ hr₂ heq
      have h1W := Finset.mem_filter.1 (Finset.mem_filter.1 hr₁).1
      have h2W := Finset.mem_filter.1 (Finset.mem_filter.1 hr₂).1
      have ht1 := Matrix.mem_tightRows.1 (Finset.mem_filter.1 h1W.1).1
      have ht2 := Matrix.mem_tightRows.1 (Finset.mem_filter.1 h2W.1).1
      cases r₁ with
      | coupling p₁ =>
        cases r₂ with
        | coupling p₂ =>
          congr 1; exact Subtype.ext (Prod.ext heq (h1W.2.trans h2W.2.symm))
        | yNN p₂ =>
          exfalso
          rw [irMatrix_mulVec_coupling, irRhs_coupling] at ht1
          rw [irMatrix_mulVec_yNN, irRhs_yNN] at ht2
          have hp_eq : p₁ = p₂ := Subtype.ext (Prod.ext heq (h1W.2.trans h2W.2.symm))
          have hy0 : y p₁.1.1 p₁.1.2 = 0 := by
            have : z (Sum.inr p₂) = y p₁.1.1 p₁.1.2 := by
              rw [← hp_eq]; exact (decodeY_of_mem p₁.2).symm
            linarith
          have hx0 : x w.1 = 0 := by
            have h12 : p₁.1.2 = w.1 := h1W.2
            change y p₁.1.1 p₁.1.2 - x p₁.1.2 = 0 at ht1
            rw [h12] at ht1 hy0; linarith
          exact (hx_w_pos w.1 w.2).ne' hx0
        | _ => exact absurd (Finset.mem_filter.1 hr₂).2 id
      | yNN p₁ =>
        cases r₂ with
        | yNN p₂ =>
          congr 1; exact Subtype.ext (Prod.ext heq (h1W.2.trans h2W.2.symm))
        | coupling p₂ =>
          exfalso
          rw [irMatrix_mulVec_yNN, irRhs_yNN] at ht1
          rw [irMatrix_mulVec_coupling, irRhs_coupling] at ht2
          have hp_eq : p₁ = p₂ := Subtype.ext (Prod.ext heq (h1W.2.trans h2W.2.symm))
          have hy0 : y p₂.1.1 p₂.1.2 = 0 := by
            have : z (Sum.inr p₁) = y p₂.1.1 p₂.1.2 := by
              rw [hp_eq]; exact (decodeY_of_mem p₂.2).symm
            linarith
          have hx0 : x w.1 = 0 := by
            have h22 : p₂.1.2 = w.1 := h2W.2
            change y p₂.1.1 p₂.1.2 - x p₂.1.2 = 0 at ht2
            rw [h22] at ht2 hy0; linarith
          exact (hx_w_pos w.1 w.2).ne' hx0
        | _ => exact absurd (Finset.mem_filter.1 hr₂).2 id
      | _ => exact absurd (Finset.mem_filter.1 hr₁).2 id
    have hpair_le : pairRows.card ≤ Ew.card :=
      Finset.card_le_card_of_injOn toE htoE_maps htoE_inj
    by_cases hcap_ne : capRows.Nonempty
    · obtain ⟨r0, hr0⟩ := hcap_ne
      have hr0W := Finset.mem_filter.1 (Finset.mem_filter.1 hr0).1
      have hcap_le1 : capRows.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        have haW := Finset.mem_filter.1 (Finset.mem_filter.1 ha).1
        have hbW := Finset.mem_filter.1 (Finset.mem_filter.1 hb).1
        cases a with
        | cap va =>
          cases b with
          | cap vb => congr 1; exact Subtype.ext (haW.2.trans hbW.2.symm)
          | _ => exact absurd (Finset.mem_filter.1 hb).2 id
        | _ => exact absurd (Finset.mem_filter.1 ha).2 id
      have hnot_full : ¬ wFull w.1 := by
        cases r0 with
        | cap v0 =>
          have hv0w : v0.1 = w.1 := hr0W.2
          have hsp := (Finset.mem_filter.1 hr0W.1).2
          dsimp only at hsp
          rw [hv0w] at hsp
          exact hsp.resolve_left (Finset.mem_sdiff.1 w.2).2
        | _ => exact absurd (Finset.mem_filter.1 hr0).2 id
      have hmiss : ∃ e ∈ Ew, e ∉ pairRows.image toE := by
        simp only [wFull, not_forall, not_or] at hnot_full
        obtain ⟨e, heRem, hwe, hne0, hnex⟩ := hnot_full
        refine ⟨e, IRState.mem_remInc.2 ⟨heRem, hwe⟩, fun himg ↦ ?_⟩
        obtain ⟨r, hr, hre⟩ := Finset.mem_image.1 himg
        have hrW := Finset.mem_filter.1 (Finset.mem_filter.1 hr).1
        have htr := Matrix.mem_tightRows.1 (Finset.mem_filter.1 hrW.1).1
        cases r with
        | coupling p =>
          rw [irMatrix_mulVec_coupling, irRhs_coupling] at htr
          have h1 : p.1.1 = e := hre
          have h2 : p.1.2 = w.1 := hrW.2
          change y p.1.1 p.1.2 - x p.1.2 = 0 at htr
          rw [h1, h2] at htr; exact hnex (by linarith)
        | yNN p =>
          rw [irMatrix_mulVec_yNN, irRhs_yNN] at htr
          have h1 : p.1.1 = e := hre
          have h2 : p.1.2 = w.1 := hrW.2
          have hy_eq : z (Sum.inr p) = y e w.1 := by
            have hp_eq : p.1 = (e, w.1) := Prod.ext h1 h2
            have hp_mem : (e, w.1) ∈ S.activePairs := hp_eq ▸ p.2
            have hp_sub : p = ⟨(e, w.1), hp_mem⟩ := Subtype.ext hp_eq
            rw [hp_sub]
            exact (decodeY_of_mem hp_mem).symm
          exact hne0 (by linarith)
        | _ => exact absurd (Finset.mem_filter.1 hr).2 id
      obtain ⟨e0, he0E, he0not⟩ := hmiss
      have himg_sub : pairRows.image toE ⊂ Ew :=
        Finset.ssubset_iff_subset_ne.2 ⟨Finset.image_subset_iff.2 htoE_maps,
          fun heq ↦ he0not (heq.symm ▸ he0E)⟩
      have hlt : pairRows.card < Ew.card := by
        rw [← Finset.card_image_of_injOn htoE_inj]
        exact Finset.card_lt_card himg_sub
      have htot := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
      change (F_W w).card ≤ Ew.card
      omega
    · have hcap0 : capRows = ∅ := Finset.not_nonempty_iff_eq_empty.1 hcap_ne
      have htot := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
      rw [hcap0, Finset.card_empty, add_zero] at htot
      exact htot.trans hpair_le
  have hsum_active : (∑ e : {e : Set V // e ∈ S.remEdges}, (S.Uset.filter fun u ↦ u ∈ e.1).card) +
      (∑ w : {w : V // w ∈ S.Wset}, (S.remInc w.1).card) = S.activePairs.card := by
    have hU_pairs : ∑ e : {e : Set V // e ∈ S.remEdges}, (S.Uset.filter fun u ↦ u ∈ e.1).card =
        (S.activePairs.filter fun p ↦ p.2 ∈ S.Uset).card := by
      rw [Finset.sum_coe_sort S.remEdges (fun e ↦ (S.Uset.filter fun u ↦ u ∈ e).card)]
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun q _ ↦ (q.1, q.2)) ?_ ?_ ?_
      · intro q hq
        rw [Finset.mem_sigma, Finset.mem_filter] at hq
        exact Finset.mem_filter.2
          ⟨IRState.mem_activePairs.2 ⟨hq.1, hq.2.2, hV.Uset_sub hq.2.1⟩, hq.2.1⟩
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        rfl
      · intro p hp
        rw [Finset.mem_filter] at hp
        have hact := IRState.mem_activePairs.1 hp.1
        exact ⟨⟨p.1, p.2⟩, Finset.mem_sigma.2 ⟨hact.1, Finset.mem_filter.2 ⟨hp.2, hact.2.1⟩⟩, rfl⟩
    have hW_pairs : ∑ w : {w : V // w ∈ S.Wset}, (S.remInc w.1).card =
        (S.activePairs.filter fun p ↦ p.2 ∉ S.Uset).card := by
      rw [Finset.sum_coe_sort S.Wset (fun w ↦ (S.remInc w).card)]
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun q _ ↦ (q.2, q.1)) ?_ ?_ ?_
      · intro q hq
        rw [Finset.mem_sigma, IRState.mem_remInc] at hq
        exact Finset.mem_filter.2
          ⟨IRState.mem_activePairs.2 ⟨hq.2.1, hq.2.2, (Finset.mem_sdiff.1 hq.1).1⟩,
            (Finset.mem_sdiff.1 hq.1).2⟩
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        rfl
      · intro p hp
        rw [Finset.mem_filter] at hp
        have hact := IRState.mem_activePairs.1 hp.1
        exact ⟨⟨p.2, p.1⟩, Finset.mem_sigma.2
          ⟨Finset.mem_sdiff.2 ⟨hact.2.2, hp.2⟩, IRState.mem_remInc.2 ⟨hact.1, hact.2.1⟩⟩, rfl⟩
    rw [hU_pairs, hW_pairs, Finset.card_filter_add_card_filter_not]
  have hcard_var : Fintype.card (IRVar I S) =
      S.Uset.card + S.Wset.card + S.activePairs.card := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, IRState.card_undecided_eq hV.Uset_sub]
  have hspan_card : spanS.card ≤
      ω + S.Uset.card + (if isHard then (S.Uset.filter fun u ↦ x u = 1).card else 0) +
        S.activePairs.card := by
    calc spanS.card
        ≤ (F_grp ∪ F_capU ∪ F_ubH ∪ Finset.univ.biUnion F_edge ∪ Finset.univ.biUnion F_W).card :=
          Finset.card_le_card hspan_sub
      _ ≤ F_grp.card + F_capU.card + F_ubH.card +
          (Finset.univ.biUnion F_edge).card + (Finset.univ.biUnion F_W).card := by
          have h1 := Finset.card_union_le (F_grp ∪ F_capU ∪ F_ubH ∪ Finset.univ.biUnion F_edge)
            (Finset.univ.biUnion F_W)
          have h2 := Finset.card_union_le (F_grp ∪ F_capU ∪ F_ubH) (Finset.univ.biUnion F_edge)
          have h3 := Finset.card_union_le (F_grp ∪ F_capU) F_ubH
          have h4 := Finset.card_union_le F_grp F_capU
          omega
      _ ≤ ω + S.Uset.card + (if isHard then (S.Uset.filter fun u ↦ x u = 1).card else 0) +
          (∑ e : {e : Set V // e ∈ S.remEdges}, (F_edge e).card) +
          (∑ w : {w : V // w ∈ S.Wset}, (F_W w).card) := by
          have hb1 := Finset.card_biUnion_le (s := Finset.univ) (t := F_edge)
          have hb2 := Finset.card_biUnion_le (s := Finset.univ) (t := F_W)
          omega
      _ ≤ ω + S.Uset.card + (if isHard then (S.Uset.filter fun u ↦ x u = 1).card else 0) +
          (∑ e : {e : Set V // e ∈ S.remEdges}, (S.Uset.filter fun u ↦ u ∈ e.1).card) +
          (∑ w : {w : V // w ∈ S.Wset}, (S.remInc w.1).card) := by
          have hs1 : ∑ e : {e : Set V // e ∈ S.remEdges}, (F_edge e).card ≤
              ∑ e : {e : Set V // e ∈ S.remEdges}, (S.Uset.filter fun u ↦ u ∈ e.1).card :=
            Finset.sum_le_sum fun e _ ↦ hcard_edge e
          have hs2 : ∑ w : {w : V // w ∈ S.Wset}, (F_W w).card ≤
              ∑ w : {w : V // w ∈ S.Wset}, (S.remInc w.1).card :=
            Finset.sum_le_sum fun w _ ↦ hcard_W w
          exact Nat.add_le_add (Nat.add_le_add_left hs1 _) hs2
      _ = ω + S.Uset.card + (if isHard then (S.Uset.filter fun u ↦ x u = 1).card else 0) +
          S.activePairs.card := by omega
  omega

end RankCounting

end IterativeRounding

end Papers.arxiv_2512_17844
