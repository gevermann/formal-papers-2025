module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludmila Glinskih and Artur Riazanov, "Partial
   Minimum Branching Program Size Problem Is ETH-Hard", lipics-itcs-2025-54, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2025.54. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2025_54.LastTripletSetup
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Lemma 20: Terminal Triplet Has At Least Two Ones

This module completes the proof of Lemma 20 of `lipics-itcs-2025-54`
(`lemma20_last_triplet_at_least_two_ones`): using `TripletBlockSetup` (`LastTripletSetup.lean`),
we establish the universal entry invariant (`lemma20_entry_ge_uFirst`) showing that any execution
path entering triplet `r` must first pass through a node `v₀` at or above `S.uFirst r`, and then
rule out all single-`1` exits to `.sink true`.
-/

namespace Papers.lipics_itcs_2025_54

open Cslib (BitString)
open Cslib.BranchingPrograms Cslib.Circuits

public section

section Lemma20

variable {n : ℕ}

/-- Universal entry invariant: any execution path reaching a node `u` in triplet `r` must first
enter triplet `r` at some node `v₀` with `(S.uFirst r).1 ≤ v₀.1`. -/
private theorem lemma20_entry_ge_uFirst {B : BranchingProgram (Fin (3 * n)) Bool}
    (hoa : IsOnceAppearance B) (hf : ComputesGammaPrime n B.eval)
    (D : TripletDecomposition hoa hf) (S : TripletBlockSetup hoa hf D)
    (w : BitString (3 * n)) (r : Fin n) (u : Fin B.size) (var_u : Fin (3 * n))
    (next_u : Bool → Fin u.1)
    (hreach : ReachesOn B.nodes w B.start u)
    (hst_u : nodesStepLt B.nodes u = .branch var_u next_u)
    (hin : var_u = xIdx (D.kappa (D.blockOrder r)) ∨
           var_u = yIdx (D.blockOrder r) ∨
           var_u = zIdx (D.blockOrder r)) :
    ∃ (v₀ : Fin B.size) (var_v0 : Fin (3 * n)),
      QueriesAt B.nodes v₀ var_v0 ∧
      (posOf B hoa hf var_v0).1 / 3 = r.1 ∧
      (S.uFirst r).1 ≤ v₀.1 ∧
      ReachesOn B.nodes w B.start v₀ ∧
      ReachesOn B.nodes w v₀ u := by
  classical
  let B0 := restrictBP B (fixX n false)
  let Bz1 := restrictBP B (fixZ n true)
  have h14_3 := lemma14_restrictZ_true hoa hf
  have hdiv_u : (posOf B hoa hf var_u).1 / 3 = r.1 := by
    rcases hin with rfl | rfl | rfl
    · exact (D.pos_div_three r).1
    · exact (D.pos_div_three r).2.1
    · exact (D.pos_div_three r).2.2
  rcases exists_triplet_entry hoa hf D ⟨var_u, ⟨next_u, hst_u⟩, hdiv_u⟩ hreach with
      ⟨var_s, hqs, hdiv_s, hrs⟩ |
      ⟨r', u', v₀, var_u', var_v0, next_u', hlt', hru', hstu', hdiv', hstep', hqv0, hdiv0, hrv0⟩
  · have hr0 : r.1 = 0 := by
      let z0 : Fin n := ⟨0, Nat.pos_of_ne_zero fun hn => by subst hn; exact Fin.elim0 r⟩
      have hle0 : (S.uFirst z0).1 ≤ B.start.1 := by
        have := restrictNodes_tgt_le (fixX n false) B.nodes B.start
        change B0.start.1 ≤ B.start.1 at this
        rwa [S.start_eq (by omega)] at this
      have hq_s := qNode_eq_of_queriesAt hoa hf hqs
      have hp_s_le : (posOf B hoa hf var_s).1 ≤ (posOf B hoa hf (yIdx (D.blockOrder z0))).1 ∨
          (posOf B hoa hf var_s).1 ≤ (posOf B hoa hf (zIdx (D.blockOrder z0))).1 := by
        rcases S.pair z0 with ⟨h1, _⟩ | ⟨h1, _⟩
        · left; rw [h1] at hle0
          rcases eq_or_lt_of_le hle0 with hEq | hlt
          · have hvar : var_s = yIdx (D.blockOrder z0) :=
              qNode_injective hf (hq_s.trans (Fin.ext hEq.symm))
            exact hvar ▸ le_rfl
          · exact ((posOf_lt_iff hoa hf _ _).mpr (by rw [hq_s]; exact hlt)).le
        · right; rw [h1] at hle0
          rcases eq_or_lt_of_le hle0 with hEq | hlt
          · have hvar : var_s = zIdx (D.blockOrder z0) :=
              qNode_injective hf (hq_s.trans (Fin.ext hEq.symm))
            exact hvar ▸ le_rfl
          · exact ((posOf_lt_iff hoa hf _ _).mpr (by rw [hq_s]; exact hlt)).le
      have h0y := (D.pos_div_three z0).2.1
      have h0z := (D.pos_div_three z0).2.2
      have hz0 : z0.1 = 0 := rfl
      rw [hz0] at h0y h0z
      rcases hp_s_le with h | h
      · have hd := Nat.div_le_div_right (c := 3) h; omega
      · have hd := Nat.div_le_div_right (c := 3) h; omega
    have hle_uf : (S.uFirst r).1 ≤ B.start.1 := by
      have := restrictNodes_tgt_le (fixX n false) B.nodes B.start
      change B0.start.1 ≤ B.start.1 at this
      rw [S.start_eq (by omega)] at this
      have hr_eq : r = ⟨0, by omega⟩ := Fin.ext hr0
      simpa [hr_eq] using this
    exact ⟨B.start, var_s, hqs, hdiv_s, hle_uf, ReachesOn.refl _, hrs⟩
  · have hrv0_start : ReachesOn B.nodes w B.start v₀ :=
      reachesOn_trans hru' (ReachesOn.step hstu' (by rw [hstep']; exact ReachesOn.refl _))
    have hr'1 : r'.1 + 1 < n := by omega
    have hv0_le_of_tgt0 : (restrictNodes (fixX n false) B.nodes).2 v₀ =
        S.uFirst ⟨r'.1 + 1, hr'1⟩ → (S.uFirst r).1 ≤ v₀.1 := by
      intro htgt
      have h1 := S.mono ⟨r'.1 + 1, hr'1⟩ r (by dsimp; omega)
      have h2 := restrictNodes_tgt_le (fixX n false) B.nodes v₀
      rw [htgt] at h2; exact h1.trans h2
    have hno_B0_const_true_v0 : ¬ (∀ w', B0.nodes.eval w'
        ((restrictNodes (fixX n false) B.nodes).2 v₀) = true) := by
      intro hct
      have hv0_eq : v₀ = qNode B hf var_v0 := (qNode_eq_of_queriesAt hoa hf hqv0).symm
      rcases S.var_of_div r var_v0 hdiv0 with rfl | rfl | rfl
      · have hf0 := B0_eval_xNode_false hoa hf (D.kappa (D.blockOrder r))
        rw [hv0_eq] at hct
        have ht0 := hct (packXYZ' zerosVec zerosVec onesVec)
        change (restrictBP B (fixX n false)).nodes.eval (packXYZ' zerosVec zerosVec onesVec)
          ((restrictNodes (fixX n false) B.nodes).2
            (qNode B hf (xIdx (D.kappa (D.blockOrder r))))) = true at ht0
        rw [ht0] at hf0; cases hf0
      · have hself := restrictNodes_tgt_eq_self_of_queriesAt (fixX n false) B.nodes hqv0 (by simp)
        rw [hself] at hct
        have hsp := S.spec r
        rcases S.pair r with ⟨h1, _⟩ | ⟨_, h2⟩
        · have hr_v0 := S.hr_zeros_uFirst r
          rw [h1, ← hv0_eq] at hr_v0
          have hfalse : B0.nodes.eval zerosVec v₀ = false := by
            rw [← reachesOn_eval hr_v0]; exact S.eval_B0_zeros
          rw [hct zerosVec] at hfalse; cases hfalse
        · obtain ⟨varB, nextB, hstB, _, hB0⟩ := hsp.2.2.2
          have hv0_u2 : v₀ = S.uSecond r := by rw [hv0_eq, ← h2]
          rw [hv0_u2] at hct
          have ht := hct zerosVec
          rw [eval_eq_nodesStepLt B0.nodes zerosVec (S.uSecond r), hstB] at ht
          dsimp only at ht
          have hzB : (zerosVec : BitString (3 * n)) varB = false := rfl
          rw [hzB] at ht
          by_cases hr1 : r.1 + 1 < n
          · simp only [hr1, ↓reduceDIte] at hB0
            rw [hB0] at ht
            have hfl : B0.nodes.eval zerosVec (S.uFirst ⟨r.1 + 1, hr1⟩) = false := by
              rw [← reachesOn_eval (S.hr_zeros_uFirst ⟨r.1 + 1, hr1⟩)]; exact S.eval_B0_zeros
            rw [hfl] at ht; cases ht
          · simp only [hr1, ↓reduceDIte] at hB0
            rw [hB0 zerosVec] at ht; cases ht
      · have hself := restrictNodes_tgt_eq_self_of_queriesAt (fixX n false) B.nodes hqv0 (by simp)
        rw [hself] at hct
        have hsp := S.spec r
        rcases S.pair r with ⟨_, h2⟩ | ⟨h1, _⟩
        · obtain ⟨varB, nextB, hstB, _, hB0⟩ := hsp.2.2.2
          have hv0_u2 : v₀ = S.uSecond r := by rw [hv0_eq, ← h2]
          rw [hv0_u2] at hct
          have ht := hct zerosVec
          rw [eval_eq_nodesStepLt B0.nodes zerosVec (S.uSecond r), hstB] at ht
          dsimp only at ht
          have hzB : (zerosVec : BitString (3 * n)) varB = false := rfl
          rw [hzB] at ht
          by_cases hr1 : r.1 + 1 < n
          · simp only [hr1, ↓reduceDIte] at hB0
            rw [hB0] at ht
            have hfl : B0.nodes.eval zerosVec (S.uFirst ⟨r.1 + 1, hr1⟩) = false := by
              rw [← reachesOn_eval (S.hr_zeros_uFirst ⟨r.1 + 1, hr1⟩)]; exact S.eval_B0_zeros
            rw [hfl] at ht; cases ht
          · simp only [hr1, ↓reduceDIte] at hB0
            rw [hB0 zerosVec] at ht; cases ht
        · have hr_v0 := S.hr_zeros_uFirst r
          rw [h1, ← hv0_eq] at hr_v0
          have hfalse : B0.nodes.eval zerosVec v₀ = false := by
            rw [← reachesOn_eval hr_v0]; exact S.eval_B0_zeros
          rw [hct zerosVec] at hfalse; cases hfalse
    rcases S.var_of_div r' var_u' hdiv' with hux | huy | huz
    · subst hux
      cases hwu' : w (xIdx (D.kappa (D.blockOrder r')))
      · have hu'_eq : u' = qNode B hf (xIdx (D.kappa (D.blockOrder r'))) :=
          (qNode_eq_of_queriesAt hoa hf ⟨next_u', hstu'⟩).symm
        rw [hwu'] at hstep'
        have hq_u'_z1 : QueriesAt Bz1.nodes u' (xIdx (D.kappa (D.blockOrder r'))) :=
          (queriesAt_restrictNodes_iff (fixZ n true) B.nodes _ _).mpr ⟨⟨next_u', hstu'⟩, by simp⟩
        obtain ⟨next_u'_z1, hst_u'_z1⟩ := hq_u'_z1
        obtain ⟨_, hbr_z1⟩ := restrictNodes_branch_next (fixZ n true) B.nodes hstu' hst_u'_z1
        have hy_before_x : (posOf B hoa hf (yIdx (D.blockOrder r'))).1 <
            (posOf B hoa hf (xIdx (D.kappa (D.blockOrder r')))).1 := by
          by_contra hle; push Not at hle
          have hlt_xy : (posOf B hoa hf (xIdx (D.kappa (D.blockOrder r')))).1 <
              (posOf B hoa hf (yIdx (D.blockOrder r'))).1 :=
            Nat.lt_of_le_of_ne hle fun h =>
              xIdx_ne_yIdx _ _ ((posOf B hoa hf).injective (Fin.ext h))
          have hq_yb_z1 : QueriesAt Bz1.nodes (qNode B hf (yIdx (D.blockOrder r')))
              (yIdx (D.blockOrder r')) :=
            (queriesAt_restrictNodes_iff (fixZ n true) B.nodes _ _).mpr
              ⟨queriesAt_qNode hf _, by simp⟩
          have hlt_yb_u' : (qNode B hf (yIdx (D.blockOrder r'))).1 < u'.1 := by
            rw [hu'_eq]; exact (posOf_lt_iff hoa hf _ _).mp hlt_xy
          let SetQ := Finset.univ.filter fun q : Fin Bz1.size =>
            (∃ var, QueriesAt Bz1.nodes q var) ∧ q.1 < u'.1
          have hSne : SetQ.Nonempty := ⟨qNode B hf (yIdx (D.blockOrder r')),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨_, hq_yb_z1⟩, hlt_yb_u'⟩⟩
          let vmax := SetQ.max' hSne
          have hvmax_mem := Finset.mem_filter.mp (Finset.max'_mem SetQ hSne)
          have h0_z1 := h14_3.2.2.2.1 u' vmax _ next_u'_z1 hst_u'_z1 hvmax_mem.2.1 hvmax_mem.2.2
            fun q hq hqlt => Finset.le_max' SetQ q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq,
              hqlt⟩)
          have hyb_le_vmax : (qNode B hf (yIdx (D.blockOrder r'))).1 ≤ vmax.1 :=
            Finset.le_max' SetQ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨_, hq_yb_z1⟩,
              hlt_yb_u'⟩)
          have htgt_v0 : (restrictNodes (fixZ n true) B.nodes).2 v₀ = vmax := by
            rw [← hstep', ← hbr_z1 false]; exact h0_z1
          have hv0_ge_yb : (qNode B hf (yIdx (D.blockOrder r'))).1 ≤ v₀.1 := by
            have := restrictNodes_tgt_le (fixZ n true) B.nodes v₀
            rw [htgt_v0] at this; exact hyb_le_vmax.trans this
          have hv0_eq : v₀ = qNode B hf var_v0 := (qNode_eq_of_queriesAt hoa hf hqv0).symm
          have hlt_v0_yb : v₀.1 < (qNode B hf (yIdx (D.blockOrder r'))).1 := by
            rw [hv0_eq]; exact (posOf_lt_iff hoa hf _ _).mp (by
              have := (D.pos_div_three r').2.1; omega)
          omega
        have hp_succ : (posOf B hoa hf (yIdx (D.blockOrder r'))).1 + 1 =
            (posOf B hoa hf (xIdx (D.kappa (D.blockOrder r')))).1 := by
          rcases D.neighbors (D.blockOrder r') with h | h <;> omega
        obtain ⟨next_yb, hst_yb⟩ := queriesAt_qNode hf (yIdx (D.blockOrder r'))
        have hq_yb_z1 : QueriesAt Bz1.nodes (qNode B hf (yIdx (D.blockOrder r')))
            (yIdx (D.blockOrder r')) :=
          (queriesAt_restrictNodes_iff (fixZ n true) B.nodes _ _).mpr
            ⟨queriesAt_qNode hf _, by simp⟩
        obtain ⟨next_yb_z1, hst_yb_z1⟩ := hq_yb_z1
        have h0_yb_z1 : (next_yb_z1 false).castLE
            (Nat.le_of_lt (qNode B hf (yIdx (D.blockOrder r'))).isLt) = u' := by
          refine h14_3.2.2.2.1 _ u' _ next_yb_z1 hst_yb_z1 ⟨_, ⟨next_u'_z1, hst_u'_z1⟩⟩
            (by rw [hu'_eq]; exact ((posOf_succ_eq_iff hoa hf).mp hp_succ).1) ?_
          intro q ⟨var_q, hqq⟩ hlt_q
          have hqEq := qNode_eq_of_queriesAt hoa hf (queriesAt_restrictNodes _ _ _ _ hqq).1
          by_contra hgt; push Not at hgt
          exact ((posOf_succ_eq_iff hoa hf).mp hp_succ).2 var_q
            ⟨by rw [hqEq, ← hu'_eq]; exact hgt, by rw [hqEq]; exact hlt_q⟩
        obtain ⟨_, hbr_yb_z1⟩ := restrictNodes_branch_next (fixZ n true) B.nodes hst_yb hst_yb_z1
        let cyb0 := (next_yb false).castLE (Nat.le_of_lt (qNode B hf (yIdx (D.blockOrder r'))).isLt)
        have hcyb0_eq : cyb0 = u' := by
          have htgt : (restrictNodes (fixZ n true) B.nodes).2 cyb0 = u' := by
            rw [← hbr_yb_z1 false]; exact h0_yb_z1
          by_contra hne
          have hne' : (restrictNodes (fixZ n true) B.nodes).2 cyb0 ≠ cyb0 := by
            rw [htgt]; exact Ne.symm hne
          obtain ⟨var_c, _, next_c, hqc, _⟩ := restrictNodes_tgt_ne_imp _ _ hne'
          have hq_c := qNode_eq_of_queriesAt hoa hf ⟨next_c, hqc⟩
          have hle : u'.1 ≤ cyb0.1 := by rw [← htgt]; exact restrictNodes_tgt_le _ _ cyb0
          exact ((posOf_succ_eq_iff hoa hf).mp hp_succ).2 var_c
            ⟨by rw [hq_c, ← hu'_eq]; exact Nat.lt_of_le_of_ne hle (fun h => hne (Fin.ext h.symm)),
             by rw [hq_c]; exact (next_yb false).isLt⟩
        have htgt_u'_v0 : (restrictNodes (fixX n false) B.nodes).2 u' =
            (restrictNodes (fixX n false) B.nodes).2 v₀ := by
          rw [← hstep']
          exact restrictNodes_tgt_step_eq (fixX n false) B.nodes hstu' (by simp)
        have htgt_cyb0 : (restrictNodes (fixX n false) B.nodes).2 cyb0 =
            S.uFirst ⟨r'.1 + 1, hr'1⟩ := by
          have hsp' := S.spec r'
          simp only [hr'1, ↓reduceDIte] at hsp'
          rcases S.pair r' with ⟨h1, _⟩ | ⟨_, h2⟩
          · obtain ⟨_, nextA, hstA, _, hA0⟩ := hsp'.2.2.1
            have hstep_gen : ∀ (q : Fin B.size) (nextq : Bool → Fin q.1),
                q = S.uFirst r' →
                nodesStepLt B.nodes q = .branch (yIdx (D.blockOrder r')) nextq →
                (restrictNodes (fixX n false) B.nodes).2
                  ((nextq false).castLE (Nat.le_of_lt q.isLt)) = S.uFirst ⟨r'.1 + 1, hr'1⟩ := by
              rintro q nextq rfl hstq
              obtain ⟨_, hbr0⟩ := restrictNodes_branch_next (fixX n false) B.nodes hstq hstA
              rw [← hbr0 false]
              exact Fin.ext (congrArg Fin.val hA0.2)
            exact hstep_gen _ next_yb h1.symm hst_yb
          · obtain ⟨_, nextB, hstB, _, hB0⟩ := hsp'.2.2.2
            have hstep_gen : ∀ (q : Fin B.size) (nextq : Bool → Fin q.1),
                q = S.uSecond r' →
                nodesStepLt B.nodes q = .branch (yIdx (D.blockOrder r')) nextq →
                (restrictNodes (fixX n false) B.nodes).2
                  ((nextq false).castLE (Nat.le_of_lt q.isLt)) = S.uFirst ⟨r'.1 + 1, hr'1⟩ := by
              rintro q nextq rfl hstq
              obtain ⟨_, hbr0⟩ := restrictNodes_branch_next (fixX n false) B.nodes hstq hstB
              rw [← hbr0 false]
              dsimp only at hB0
              exact Fin.ext (congrArg Fin.val hB0)
            exact hstep_gen _ next_yb h2.symm hst_yb
        exact ⟨v₀, var_v0, hqv0, hdiv0,
          hv0_le_of_tgt0 (htgt_u'_v0.symm.trans (hcyb0_eq ▸ htgt_cyb0)), hrv0_start, hrv0⟩
      · exfalso
        have hu'_eq : u' = qNode B hf (xIdx (D.kappa (D.blockOrder r'))) :=
          (qNode_eq_of_queriesAt hoa hf ⟨next_u', hstu'⟩).symm
        have hown := S.x_one_own_or_sink r' (hu'_eq ▸ next_u') (by cases hu'_eq; exact hstu')
        rw [hwu'] at hstep'
        have hc_eq : ((hu'_eq ▸ next_u') true).castLE
            (Nat.le_of_lt (qNode B hf (xIdx (D.kappa (D.blockOrder r')))).isLt) = v₀ := by
          cases hu'_eq; exact hstep'
        rw [hc_eq] at hown
        rcases hown with hsink_v0 | hv0_z
        · obtain ⟨_, hstv0⟩ := hqv0; rw [hsink_v0] at hstv0; cases hstv0
        · have hvar_eq : var_v0 = zIdx (D.blockOrder r') :=
            qNode_injective hf ((qNode_eq_of_queriesAt hoa hf hqv0).trans hv0_z)
          rw [hvar_eq] at hdiv0
          have := (D.pos_div_three r').2.2
          omega
    · have hsp' := S.spec r'
      simp only [hr'1, ↓reduceDIte] at hsp'
      cases hwu' : w var_u'
      · rw [hwu'] at hstep'
        have htgt0 : (restrictNodes (fixX n false) B.nodes).2 v₀ = S.uFirst ⟨r'.1 + 1, hr'1⟩ := by
          rcases S.pair r' with ⟨h1, _⟩ | ⟨_, h2⟩
          · obtain ⟨_, nextA, hstA, _, hA0⟩ := hsp'.2.2.1
            have hu'_eq : u' = S.uFirst r' := by
              rw [h1]; exact (qNode_eq_of_queriesAt hoa hf (huy ▸ ⟨next_u', hstu'⟩)).symm
            subst hu'_eq
            have hstu'' : nodesStepLt B.nodes (S.uFirst r') =
                .branch (yIdx (D.blockOrder r')) next_u' := huy ▸ hstu'
            obtain ⟨_, hbr0⟩ := restrictNodes_branch_next (fixX n false) B.nodes hstu'' hstA
            rw [← hstep', ← hbr0 false]
            exact Fin.ext (congrArg Fin.val hA0.2)
          · obtain ⟨_, nextB, hstB, _, hB0⟩ := hsp'.2.2.2
            have hu'_eq : u' = S.uSecond r' := by
              rw [h2]; exact (qNode_eq_of_queriesAt hoa hf (huy ▸ ⟨next_u', hstu'⟩)).symm
            subst hu'_eq
            have hstu'' : nodesStepLt B.nodes (S.uSecond r') =
                .branch (yIdx (D.blockOrder r')) next_u' := huy ▸ hstu'
            obtain ⟨_, hbr0⟩ := restrictNodes_branch_next (fixX n false) B.nodes hstu'' hstB
            rw [← hstep', ← hbr0 false]
            dsimp only at hB0
            exact Fin.ext (congrArg Fin.val hB0)
        exact ⟨v₀, var_v0, hqv0, hdiv0, hv0_le_of_tgt0 htgt0, hrv0_start, hrv0⟩
      · exfalso
        rw [hwu'] at hstep'
        rcases S.pair r' with ⟨h1, _⟩ | ⟨_, h2⟩
        · obtain ⟨_, nextA, hstA, hA1, _⟩ := hsp'.2.2.1
          have hu'_eq : u' = S.uFirst r' := by
            rw [h1]; exact (qNode_eq_of_queriesAt hoa hf (huy ▸ ⟨next_u', hstu'⟩)).symm
          subst hu'_eq
          have hstu'' : nodesStepLt B.nodes (S.uFirst r') =
              .branch (yIdx (D.blockOrder r')) next_u' := huy ▸ hstu'
          obtain ⟨_, hbr0⟩ := restrictNodes_branch_next (fixX n false) B.nodes hstu'' hstA
          have htgt : (restrictNodes (fixX n false) B.nodes).2 v₀ = S.uSecond r' := by
            rw [← hstep', ← hbr0 true]
            exact Fin.ext (congrArg Fin.val hA1)
          have hle := restrictNodes_tgt_le (fixX n false) B.nodes v₀
          rw [htgt] at hle
          have hv0_lt : v₀.1 < (S.uSecond r').1 := by
            have hq_v0 := qNode_eq_of_queriesAt hoa hf hqv0
            have hv_u2 : (posOf B hoa hf (zIdx (D.blockOrder r'))).1 <
                (posOf B hoa hf var_v0).1 := by
              have := (D.pos_div_three r').2.2; omega
            have hq_lt := (posOf_lt_iff hoa hf _ _).mp hv_u2
            have h2' : S.uSecond r' = qNode B hf (zIdx (D.blockOrder r')) := by
              rcases S.pair r' with ⟨_, h2''⟩ | ⟨h1'', _⟩
              · exact h2''
              · exfalso; rw [h1] at h1''; exact yIdx_ne_zIdx _ _ (qNode_injective hf h1'')
            rw [h2', ← hq_v0]; exact hq_lt
          omega
        · obtain ⟨_, nextB, hstB, hB1, _⟩ := hsp'.2.2.2
          have hu'_eq : u' = S.uSecond r' := by
            rw [h2]; exact (qNode_eq_of_queriesAt hoa hf (huy ▸ ⟨next_u', hstu'⟩)).symm
          subst hu'_eq
          have hstu'' : nodesStepLt B.nodes (S.uSecond r') =
              .branch (yIdx (D.blockOrder r')) next_u' := huy ▸ hstu'
          obtain ⟨_, hbr0⟩ := restrictNodes_branch_next (fixX n false) B.nodes hstu'' hstB
          refine hno_B0_const_true_v0 fun w' => ?_
          have htgt_v0 : (restrictNodes (fixX n false) B.nodes).2 v₀ =
              (nextB true).castLE (Nat.le_of_lt (S.uSecond r').isLt) := by
            rw [← hstep', ← hbr0 true]
          rw [htgt_v0]; exact hB1 w'
    · have hsp' := S.spec r'
      simp only [hr'1, ↓reduceDIte] at hsp'
      cases hwu' : w var_u'
      · rw [hwu'] at hstep'
        have htgt0 : (restrictNodes (fixX n false) B.nodes).2 v₀ = S.uFirst ⟨r'.1 + 1, hr'1⟩ := by
          rcases S.pair r' with ⟨_, h2⟩ | ⟨h1, _⟩
          · obtain ⟨_, nextB, hstB, _, hB0⟩ := hsp'.2.2.2
            have hu'_eq : u' = S.uSecond r' := by
              rw [h2]; exact (qNode_eq_of_queriesAt hoa hf (huz ▸ ⟨next_u', hstu'⟩)).symm
            subst hu'_eq
            have hstu'' : nodesStepLt B.nodes (S.uSecond r') =
                .branch (zIdx (D.blockOrder r')) next_u' := huz ▸ hstu'
            obtain ⟨_, hbr0⟩ := restrictNodes_branch_next (fixX n false) B.nodes hstu'' hstB
            rw [← hstep', ← hbr0 false]
            dsimp only at hB0
            exact Fin.ext (congrArg Fin.val hB0)
          · obtain ⟨_, nextA, hstA, _, hA0⟩ := hsp'.2.2.1
            have hu'_eq : u' = S.uFirst r' := by
              rw [h1]; exact (qNode_eq_of_queriesAt hoa hf (huz ▸ ⟨next_u', hstu'⟩)).symm
            subst hu'_eq
            have hstu'' : nodesStepLt B.nodes (S.uFirst r') =
                .branch (zIdx (D.blockOrder r')) next_u' := huz ▸ hstu'
            obtain ⟨_, hbr0⟩ := restrictNodes_branch_next (fixX n false) B.nodes hstu'' hstA
            rw [← hstep', ← hbr0 false]
            exact Fin.ext (congrArg Fin.val hA0.2)
        exact ⟨v₀, var_v0, hqv0, hdiv0, hv0_le_of_tgt0 htgt0, hrv0_start, hrv0⟩
      · exfalso
        rw [hwu'] at hstep'
        rcases S.pair r' with ⟨_, h2⟩ | ⟨h1, _⟩
        · obtain ⟨_, nextB, hstB, hB1, _⟩ := hsp'.2.2.2
          have hu'_eq : u' = S.uSecond r' := by
            rw [h2]; exact (qNode_eq_of_queriesAt hoa hf (huz ▸ ⟨next_u', hstu'⟩)).symm
          subst hu'_eq
          have hstu'' : nodesStepLt B.nodes (S.uSecond r') =
              .branch (zIdx (D.blockOrder r')) next_u' := huz ▸ hstu'
          obtain ⟨_, hbr0⟩ := restrictNodes_branch_next (fixX n false) B.nodes hstu'' hstB
          refine hno_B0_const_true_v0 fun w' => ?_
          have htgt_v0 : (restrictNodes (fixX n false) B.nodes).2 v₀ =
              (nextB true).castLE (Nat.le_of_lt (S.uSecond r').isLt) := by
            rw [← hstep', ← hbr0 true]
          rw [htgt_v0]; exact hB1 w'
        · obtain ⟨_, nextA, hstA, hA1, _⟩ := hsp'.2.2.1
          have hu'_eq : u' = S.uFirst r' := by
            rw [h1]; exact (qNode_eq_of_queriesAt hoa hf (huz ▸ ⟨next_u', hstu'⟩)).symm
          subst hu'_eq
          have hstu'' : nodesStepLt B.nodes (S.uFirst r') =
              .branch (zIdx (D.blockOrder r')) next_u' := huz ▸ hstu'
          obtain ⟨_, hbr0⟩ := restrictNodes_branch_next (fixX n false) B.nodes hstu'' hstA
          have htgt : (restrictNodes (fixX n false) B.nodes).2 v₀ = S.uSecond r' := by
            rw [← hstep', ← hbr0 true]
            exact Fin.ext (congrArg Fin.val hA1)
          have hle := restrictNodes_tgt_le (fixX n false) B.nodes v₀
          rw [htgt] at hle
          have hv0_lt : v₀.1 < (S.uSecond r').1 := by
            have hq_v0 := qNode_eq_of_queriesAt hoa hf hqv0
            have hv_u2 : (posOf B hoa hf (yIdx (D.blockOrder r'))).1 <
                (posOf B hoa hf var_v0).1 := by
              have := (D.pos_div_three r').2.1; omega
            have hq_lt := (posOf_lt_iff hoa hf _ _).mp hv_u2
            have h2' : S.uSecond r' = qNode B hf (yIdx (D.blockOrder r')) := by
              rcases S.pair r' with ⟨h1'', _⟩ | ⟨_, h2''⟩
              · exfalso; rw [h1] at h1''; exact yIdx_ne_zIdx _ _ (qNode_injective hf h1'').symm
              · exact h2''
            rw [h2', ← hq_v0]; exact hq_lt
          omega

/-- **Lemma 20**: In any oaBP `B` computing `gammaPrime n` with `TripletDecomposition` `D`, if an
input `w` visits a query node `u` in triplet `r` (`{x_{κ j}, y_j, z_j}` where `j = D.blockOrder r`)
and immediately transitions along `w` to `.sink true`, then at least two of
`{w (xIdx (D.kappa j)), w (yIdx j), w (zIdx j)}` equal `true`. -/
theorem lemma20_last_triplet_at_least_two_ones
    {B : BranchingProgram (Fin (3 * n)) Bool}
    (hoa : IsOnceAppearance B) (hf : ComputesGammaPrime n B.eval)
    (D : TripletDecomposition hoa hf)
    (w : BitString (3 * n)) (r : Fin n) (u : Fin B.size) (var_u : Fin (3 * n))
    (next_u : Bool → Fin u.1)
    (hreach : ReachesOn B.nodes w B.start u)
    (hst_u : nodesStepLt B.nodes u = .branch var_u next_u)
    (hsink : nodesStepLt B.nodes ((next_u (w var_u)).castLE (Nat.le_of_lt u.isLt)) = .sink true)
    (hin : var_u = xIdx (D.kappa (D.blockOrder r)) ∨
           var_u = yIdx (D.blockOrder r) ∨
           var_u = zIdx (D.blockOrder r)) :
    let j := D.blockOrder r
    let i := D.kappa j
    (w (xIdx i) = true ∧ w (yIdx j) = true) ∨
    (w (xIdx i) = true ∧ w (zIdx j) = true) ∨
    (w (yIdx j) = true ∧ w (zIdx j) = true) := by
  classical
  let B0 := restrictBP B (fixX n false)
  let Bz1 := restrictBP B (fixZ n true)
  obtain ⟨S⟩ := exists_tripletBlockSetup hoa hf D
  have h14_3 := lemma14_restrictZ_true hoa hf
  intro j i
  by_contra hnot_two
  push Not at hnot_two
  -- Claim 21: `w var_u = true`.
  have hw_u : w var_u = true := by
    by_contra hf_u
    have hf_u' : w var_u = false := Bool.eq_false_iff.mpr hf_u
    rw [hf_u'] at hsink
    let c0 := (next_u false).castLE (Nat.le_of_lt u.isLt)
    rcases hin with rfl | rfl | rfl
    · have hq_z1 : QueriesAt Bz1.nodes u (xIdx i) :=
        (queriesAt_restrictNodes_iff (fixZ n true) B.nodes _ _).mpr ⟨⟨next_u, hst_u⟩, by simp⟩
      obtain ⟨next_u_z1, hst_u_z1⟩ := hq_z1
      obtain ⟨_, hbr⟩ := restrictNodes_branch_next (fixZ n true) B.nodes hst_u hst_u_z1
      have h0_sink : nodesStepLt Bz1.nodes
          ((next_u_z1 false).castLE (Nat.le_of_lt u.isLt)) = .sink true := by
        have hbr0 : (next_u_z1 false).castLE (Nat.le_of_lt u.isLt) =
            (restrictNodes (fixZ n true) B.nodes).2 c0 := hbr false
        change nodesStepLt (restrictNodes (fixZ n true) B.nodes).1
          ((next_u_z1 false).castLE (Nat.le_of_lt u.isLt)) = .sink true
        rw [hbr0, restrictNodes_tgt_eq_self_of_sink (fixZ n true) B.nodes hsink]
        exact nodesStepLt_restrictNodes_of_sink (fixZ n true) B.nodes hsink
      have hr0 := h14_3.1 u ⟨xIdx i, ⟨next_u_z1, hst_u_z1⟩⟩
      have hev1 : Bz1.eval (fun _ => false) = true := by
        change Bz1.nodes.eval (fun _ => false) Bz1.start = true
        rw [reachesOn_eval hr0, eval_eq_nodesStepLt Bz1.nodes (fun _ => false) u, hst_u_z1]
        dsimp only
        rw [eval_eq_nodesStepLt, h0_sink]
      have hev0 : Bz1.eval (fun _ => false) = false := by
        dsimp [Bz1]
        rw [eval_restrictZ B true]
        refine hf _ false ?_
        have hpk : (fun _ : Fin n => true) = onesVec := rfl
        have hx0 : unpackX' (fun _ : Fin (3 * n) => false) = (zerosVec : BitString n) := rfl
        have hy0 : unpackY' (fun _ : Fin (3 * n) => false) = (zerosVec : BitString n) := rfl
        simp [hx0, hy0, hpk]
      rw [hev1] at hev0; cases hev0
    · have hq_0 : QueriesAt B0.nodes u (yIdx j) :=
        (queriesAt_restrictNodes_iff (fixX n false) B.nodes _ _).mpr ⟨⟨next_u, hst_u⟩, by simp⟩
      obtain ⟨next_u_0, hst_u_0⟩ := hq_0
      obtain ⟨_, hbr⟩ := restrictNodes_branch_next (fixX n false) B.nodes hst_u hst_u_0
      have h0_sink : nodesStepLt B0.nodes
          ((next_u_0 false).castLE (Nat.le_of_lt u.isLt)) = .sink true := by
        have hbr0 : (next_u_0 false).castLE (Nat.le_of_lt u.isLt) =
            (restrictNodes (fixX n false) B.nodes).2 c0 := hbr false
        change nodesStepLt (restrictNodes (fixX n false) B.nodes).1
          ((next_u_0 false).castLE (Nat.le_of_lt u.isLt)) = .sink true
        rw [hbr0, restrictNodes_tgt_eq_self_of_sink (fixX n false) B.nodes hsink]
        exact nodesStepLt_restrictNodes_of_sink (fixX n false) B.nodes hsink
      have hsp := S.spec r
      have hu_eq : u = qNode B hf (yIdx j) := (qNode_eq_of_queriesAt hoa hf ⟨next_u, hst_u⟩).symm
      rcases S.pair r with ⟨h1, _⟩ | ⟨_, h2⟩
      · obtain ⟨_, nextA, hstA, _, hA0⟩ := hsp.2.2.1
        have hu1 : u = S.uFirst r := hu_eq.trans h1.symm
        subst hu1; rw [hst_u_0] at hstA; cases hstA
        by_cases hr1 : r.1 + 1 < n
        · simp only [hr1, ↓reduceDIte] at hA0
          rw [hA0.2] at h0_sink
          rcases S.pair ⟨r.1 + 1, hr1⟩ with ⟨h', _⟩ | ⟨h', _⟩
          · have hq' : QueriesAt B0.nodes (S.uFirst ⟨r.1 + 1, hr1⟩)
                (yIdx (D.blockOrder ⟨r.1 + 1, hr1⟩)) := by
              rw [h']; exact (queriesAt_restrictNodes_iff (fixX n false) B.nodes _ _).mpr
                ⟨queriesAt_qNode hf _, by simp⟩
            obtain ⟨_, hst'⟩ := hq'; rw [hst'] at h0_sink; cases h0_sink
          · have hq' : QueriesAt B0.nodes (S.uFirst ⟨r.1 + 1, hr1⟩)
                (zIdx (D.blockOrder ⟨r.1 + 1, hr1⟩)) := by
              rw [h']; exact (queriesAt_restrictNodes_iff (fixX n false) B.nodes _ _).mpr
                ⟨queriesAt_qNode hf _, by simp⟩
            obtain ⟨_, hst'⟩ := hq'; rw [hst'] at h0_sink; cases h0_sink
        · simp only [hr1, ↓reduceDIte] at hA0
          have hf0 := hA0 zerosVec
          rw [eval_eq_nodesStepLt, h0_sink] at hf0; cases hf0
      · obtain ⟨_, nextB, hstB, _, hB0⟩ := hsp.2.2.2
        have hu2 : u = S.uSecond r := hu_eq.trans h2.symm
        subst hu2; rw [hst_u_0] at hstB; cases hstB
        by_cases hr1 : r.1 + 1 < n
        · simp only [hr1, ↓reduceDIte] at hB0
          rw [hB0] at h0_sink
          rcases S.pair ⟨r.1 + 1, hr1⟩ with ⟨h', _⟩ | ⟨h', _⟩
          · have hq' : QueriesAt B0.nodes (S.uFirst ⟨r.1 + 1, hr1⟩)
                (yIdx (D.blockOrder ⟨r.1 + 1, hr1⟩)) := by
              rw [h']; exact (queriesAt_restrictNodes_iff (fixX n false) B.nodes _ _).mpr
                ⟨queriesAt_qNode hf _, by simp⟩
            obtain ⟨_, hst'⟩ := hq'; rw [hst'] at h0_sink; cases h0_sink
          · have hq' : QueriesAt B0.nodes (S.uFirst ⟨r.1 + 1, hr1⟩)
                (zIdx (D.blockOrder ⟨r.1 + 1, hr1⟩)) := by
              rw [h']; exact (queriesAt_restrictNodes_iff (fixX n false) B.nodes _ _).mpr
                ⟨queriesAt_qNode hf _, by simp⟩
            obtain ⟨_, hst'⟩ := hq'; rw [hst'] at h0_sink; cases h0_sink
        · simp only [hr1, ↓reduceDIte] at hB0
          have hf0 := hB0 zerosVec
          rw [eval_eq_nodesStepLt, h0_sink] at hf0; cases hf0
    · have hq_0 : QueriesAt B0.nodes u (zIdx j) :=
        (queriesAt_restrictNodes_iff (fixX n false) B.nodes _ _).mpr ⟨⟨next_u, hst_u⟩, by simp⟩
      obtain ⟨next_u_0, hst_u_0⟩ := hq_0
      obtain ⟨_, hbr⟩ := restrictNodes_branch_next (fixX n false) B.nodes hst_u hst_u_0
      have h0_sink : nodesStepLt B0.nodes
          ((next_u_0 false).castLE (Nat.le_of_lt u.isLt)) = .sink true := by
        have hbr0 : (next_u_0 false).castLE (Nat.le_of_lt u.isLt) =
            (restrictNodes (fixX n false) B.nodes).2 c0 := hbr false
        change nodesStepLt (restrictNodes (fixX n false) B.nodes).1
          ((next_u_0 false).castLE (Nat.le_of_lt u.isLt)) = .sink true
        rw [hbr0, restrictNodes_tgt_eq_self_of_sink (fixX n false) B.nodes hsink]
        exact nodesStepLt_restrictNodes_of_sink (fixX n false) B.nodes hsink
      have hsp := S.spec r
      have hu_eq : u = qNode B hf (zIdx j) := (qNode_eq_of_queriesAt hoa hf ⟨next_u, hst_u⟩).symm
      rcases S.pair r with ⟨_, h2⟩ | ⟨h1, _⟩
      · obtain ⟨_, nextB, hstB, _, hB0⟩ := hsp.2.2.2
        have hu2 : u = S.uSecond r := hu_eq.trans h2.symm
        subst hu2; rw [hst_u_0] at hstB; cases hstB
        by_cases hr1 : r.1 + 1 < n
        · simp only [hr1, ↓reduceDIte] at hB0
          rw [hB0] at h0_sink
          rcases S.pair ⟨r.1 + 1, hr1⟩ with ⟨h', _⟩ | ⟨h', _⟩
          · have hq' : QueriesAt B0.nodes (S.uFirst ⟨r.1 + 1, hr1⟩)
                (yIdx (D.blockOrder ⟨r.1 + 1, hr1⟩)) := by
              rw [h']; exact (queriesAt_restrictNodes_iff (fixX n false) B.nodes _ _).mpr
                ⟨queriesAt_qNode hf _, by simp⟩
            obtain ⟨_, hst'⟩ := hq'; rw [hst'] at h0_sink; cases h0_sink
          · have hq' : QueriesAt B0.nodes (S.uFirst ⟨r.1 + 1, hr1⟩)
                (zIdx (D.blockOrder ⟨r.1 + 1, hr1⟩)) := by
              rw [h']; exact (queriesAt_restrictNodes_iff (fixX n false) B.nodes _ _).mpr
                ⟨queriesAt_qNode hf _, by simp⟩
            obtain ⟨_, hst'⟩ := hq'; rw [hst'] at h0_sink; cases h0_sink
        · simp only [hr1, ↓reduceDIte] at hB0
          have hf0 := hB0 zerosVec
          rw [eval_eq_nodesStepLt, h0_sink] at hf0; cases hf0
      · obtain ⟨_, nextA, hstA, _, hA0⟩ := hsp.2.2.1
        have hu1 : u = S.uFirst r := hu_eq.trans h1.symm
        subst hu1; rw [hst_u_0] at hstA; cases hstA
        by_cases hr1 : r.1 + 1 < n
        · simp only [hr1, ↓reduceDIte] at hA0
          rw [hA0.2] at h0_sink
          rcases S.pair ⟨r.1 + 1, hr1⟩ with ⟨h', _⟩ | ⟨h', _⟩
          · have hq' : QueriesAt B0.nodes (S.uFirst ⟨r.1 + 1, hr1⟩)
                (yIdx (D.blockOrder ⟨r.1 + 1, hr1⟩)) := by
              rw [h']; exact (queriesAt_restrictNodes_iff (fixX n false) B.nodes _ _).mpr
                ⟨queriesAt_qNode hf _, by simp⟩
            obtain ⟨_, hst'⟩ := hq'; rw [hst'] at h0_sink; cases h0_sink
          · have hq' : QueriesAt B0.nodes (S.uFirst ⟨r.1 + 1, hr1⟩)
                (zIdx (D.blockOrder ⟨r.1 + 1, hr1⟩)) := by
              rw [h']; exact (queriesAt_restrictNodes_iff (fixX n false) B.nodes _ _).mpr
                ⟨queriesAt_qNode hf _, by simp⟩
            obtain ⟨_, hst'⟩ := hq'; rw [hst'] at h0_sink; cases h0_sink
        · simp only [hr1, ↓reduceDIte] at hA0
          have hf0 := hA0 zerosVec
          rw [eval_eq_nodesStepLt, h0_sink] at hf0; cases hf0
  rw [hw_u] at hsink
  obtain ⟨v₀, var_v0, hqv0, hdiv0, hle_uf, _, hrv0_u⟩ :=
    lemma20_entry_ge_uFirst hoa hf D S w r u var_u next_u hreach hst_u hin
  have hv0_eq : v₀ = qNode B hf var_v0 := (qNode_eq_of_queriesAt hoa hf hqv0).symm
  -- Finish the 3 cases for `var_u ∈ {x_i, y_j, z_j}`.
  rcases hin with rfl | rfl | rfl
  · have hwy : w (yIdx j) = false := Bool.eq_false_iff.mpr (hnot_two.1 hw_u)
    have hwz : w (zIdx j) = false := Bool.eq_false_iff.mpr (hnot_two.2.1 hw_u)
    have hu_eq : u = qNode B hf (xIdx i) := (qNode_eq_of_queriesAt hoa hf ⟨next_u, hst_u⟩).symm
    rcases S.var_of_div r var_v0 hdiv0 with rfl | rfl | rfl
    · have hlt_xy : (posOf B hoa hf (xIdx i)).1 < (posOf B hoa hf (yIdx j)).1 := by
        have hba : (S.uSecond r).1 < (S.uFirst r).1 := (S.spec r).1
        rcases S.pair r with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hne : (qNode B hf (xIdx i)).1 ≠ (qNode B hf (yIdx j)).1 := fun h =>
            xIdx_ne_yIdx i j (qNode_injective hf (Fin.ext h))
          rw [hv0_eq, h1] at hle_uf
          dsimp only [i, j] at hle_uf hne ⊢
          exact (posOf_lt_iff hoa hf _ _).mpr (by omega)
        · rw [hv0_eq, h1] at hle_uf
          dsimp only [i, j] at hle_uf ⊢
          exact (posOf_lt_iff hoa hf _ _).mpr (by rw [← h2]; rw [← h1] at hle_uf; omega)
      have hlt_xz : (posOf B hoa hf (xIdx i)).1 < (posOf B hoa hf (zIdx j)).1 := by
        have hba : (S.uSecond r).1 < (S.uFirst r).1 := (S.spec r).1
        rcases S.pair r with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hv0_eq, h1] at hle_uf
          dsimp only [i, j] at hle_uf ⊢
          exact (posOf_lt_iff hoa hf _ _).mpr (by rw [← h2]; rw [← h1] at hle_uf; omega)
        · have hne : (qNode B hf (xIdx i)).1 ≠ (qNode B hf (zIdx j)).1 := fun h =>
            xIdx_ne_zIdx i j (qNode_injective hf (Fin.ext h))
          rw [hv0_eq, h1] at hle_uf
          dsimp only [i, j] at hle_uf hne ⊢
          exact (posOf_lt_iff hoa hf _ _).mpr (by omega)
      refine dagger_of_queriesAt D j ⟨next_u, hst_u⟩ hlt_xy hlt_xz next_u hst_u fun w' => ?_
      rw [eval_eq_nodesStepLt, hsink]
    · have huf_yj : S.uFirst r = qNode B hf (yIdx j) := by
        rcases S.pair r with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact h1
        · exfalso; have hba : (S.uSecond r).1 < (S.uFirst r).1 := (S.spec r).1
          rw [hv0_eq, ← h2] at hle_uf; omega
      have hcons0 : ∀ var bv, fixX n false var = some bv →
          (zerosVec : BitString (3 * n)) var = bv := by
        intro var bv hv
        rcases eq_xIdx_or_yIdx_or_zIdx var with ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩
        · simp only [fixX_xIdx, Option.some.injEq] at hv; subst hv; rfl
        · simp at hv
        · simp at hv
      have hr_yj_0 : ReachesOn B.nodes zerosVec B.start v₀ := by
        rw [hv0_eq, ← huf_yj]
        exact reachesOn_of_reachesOn_restrictNodes (fixX n false) B.nodes hcons0
          (S.hr_zeros_uFirst r)
      let s_flip : BitString (3 * n) := packXYZ' (unitVec i) zerosVec zerosVec
      have hlt_u_v0 : u.1 < v₀.1 := by
        have hle := reachesOn_le hrv0_u
        have hne : u ≠ v₀ := fun h => by
          rw [hu_eq, hv0_eq] at h; exact xIdx_ne_yIdx i j (qNode_injective hf h)
        exact Nat.lt_of_le_of_ne hle (fun h => hne (Fin.ext h))
      have hr_yj_flip : ReachesOn B.nodes s_flip B.start v₀ := by
        refine reachesOn_of_eq_on_sub hr_yj_0 fun q var_q hqq _ hlt_q => ?_
        rcases eq_xIdx_or_yIdx_or_zIdx var_q with ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩
        · by_cases hti : t = i
          · subst hti
            have hEq := qNode_eq_of_queriesAt hoa hf hqq
            rw [← hu_eq] at hEq; omega
          · simp [s_flip, hti]
        · simp [s_flip]
        · simp [s_flip]
      have hr_v0_u_flip : ReachesOn B.nodes s_flip v₀ u := by
        refine reachesOn_of_eq_on_sub hrv0_u fun q var_q hqq hle_q hlt_q => ?_
        have hqEq := qNode_eq_of_queriesAt hoa hf hqq
        have hp_le1 : (posOf B hoa hf (yIdx j)).1 ≤ (posOf B hoa hf var_q).1 := by
          rcases eq_or_lt_of_le hle_q with hEq | hlt
          · rw [qNode_injective hf (hqEq.trans ((Fin.ext hEq).trans hv0_eq))]
          · exact ((posOf_lt_iff hoa hf _ _).mpr (by rw [hqEq, ← hv0_eq]; exact hlt)).le
        have hp_lt2 : (posOf B hoa hf var_q).1 < (posOf B hoa hf (xIdx i)).1 :=
          (posOf_lt_iff hoa hf _ _).mpr (by rw [hqEq, ← hu_eq]; exact hlt_q)
        have hdiv_q : (posOf B hoa hf var_q).1 / 3 = r.1 := by
          have := (D.pos_div_three r).1; have := (D.pos_div_three r).2.1
          dsimp only [i, j] at hp_le1 hp_lt2; omega
        rcases S.var_of_div r var_q hdiv_q with rfl | rfl | rfl
        · dsimp only [i, j] at hp_lt2; omega
        · simp only [s_flip, zerosVec_apply, packXYZ'_yIdx]; exact hwy
        · simp only [s_flip, zerosVec_apply, packXYZ'_zIdx]; exact hwz
      have hev1 : B.eval s_flip = true := by
        change B.nodes.eval s_flip B.start = true
        rw [reachesOn_eval (reachesOn_trans hr_yj_flip hr_v0_u_flip), eval_eq_nodesStepLt, hst_u]
        dsimp only
        have hxi : s_flip (xIdx (D.kappa (D.blockOrder r))) = true := by
          simp [s_flip, i, j]
        rw [hxi, eval_eq_nodesStepLt, hsink]
      have hev0 := hf s_flip false (by simp [s_flip])
      rw [hev1] at hev0; cases hev0
    · let s0 : BitString (3 * n) := packXYZ' onesVec zerosVec zerosVec
      have hr_zj_s0 : ReachesOn B.nodes s0 B.start v₀ := by
        rw [hv0_eq]; exact (reachesOn_onesX_zerosYZ_zNode hoa hf j).2
      have hr_v0_u_s0 : ReachesOn B.nodes s0 v₀ u := by
        refine reachesOn_of_eq_on_sub hrv0_u fun q var_q hqq hle_q hlt_q => ?_
        have hqEq := qNode_eq_of_queriesAt hoa hf hqq
        have hp_le1 : (posOf B hoa hf (zIdx j)).1 ≤ (posOf B hoa hf var_q).1 := by
          rcases eq_or_lt_of_le hle_q with hEq | hlt
          · rw [qNode_injective hf (hqEq.trans ((Fin.ext hEq).trans hv0_eq))]
          · exact ((posOf_lt_iff hoa hf _ _).mpr (by rw [hqEq, ← hv0_eq]; exact hlt)).le
        have hp_lt2 : (posOf B hoa hf var_q).1 < (posOf B hoa hf (xIdx i)).1 :=
          (posOf_lt_iff hoa hf _ _).mpr (by rw [hqEq, ← hu_eq]; exact hlt_q)
        have hdiv_q : (posOf B hoa hf var_q).1 / 3 = r.1 := by
          have := (D.pos_div_three r).1; have := (D.pos_div_three r).2.2
          dsimp only [i, j] at hp_le1 hp_lt2; omega
        rcases S.var_of_div r var_q hdiv_q with rfl | rfl | rfl
        · dsimp only [i, j] at hp_lt2; omega
        · simp only [s0, zerosVec_apply, packXYZ'_yIdx]; exact hwy
        · simp only [s0, zerosVec_apply, packXYZ'_zIdx]; exact hwz
      have hev1 : B.eval s0 = true := by
        change B.nodes.eval s0 B.start = true
        rw [reachesOn_eval (reachesOn_trans hr_zj_s0 hr_v0_u_s0), eval_eq_nodesStepLt, hst_u]
        dsimp only
        have hxi : s0 (xIdx (D.kappa (D.blockOrder r))) = true := by simp [s0]
        rw [hxi, eval_eq_nodesStepLt, hsink]
      have hev0 := hf s0 false (by simp [s0])
      rw [hev1] at hev0; cases hev0
  · have hwx : w (xIdx i) = false := Bool.eq_false_iff.mpr fun h => hnot_two.1 h hw_u
    have hwz : w (zIdx j) = false := Bool.eq_false_iff.mpr (hnot_two.2.2 hw_u)
    have hu_eq : u = qNode B hf (yIdx j) := (qNode_eq_of_queriesAt hoa hf ⟨next_u, hst_u⟩).symm
    have hu_second : S.uFirst r = qNode B hf (zIdx j) ∧ S.uSecond r = qNode B hf (yIdx j) := by
      rcases S.pair r with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exfalso
        obtain ⟨_, nextA, hstA, hA1, _⟩ := (S.spec r).2.2.1
        have hu1 : u = S.uFirst r := hu_eq.trans h1.symm
        subst hu1
        obtain ⟨_, hbr⟩ := restrictNodes_branch_next (fixX n false) B.nodes hst_u hstA
        have h1_sink : nodesStepLt B0.nodes (S.uSecond r) = .sink true := by
          have h_tgt : S.uSecond r = (next_u true).castLE (Nat.le_of_lt (S.uFirst r).isLt) := by
            apply Fin.ext
            have h1' := congrArg Fin.val hA1
            have h2' := congrArg Fin.val (hbr true)
            have h3' := congrArg Fin.val
              (restrictNodes_tgt_eq_self_of_sink (fixX n false) B.nodes hsink)
            exact h1'.symm.trans (h2'.trans h3')
          change nodesStepLt (restrictNodes (fixX n false) B.nodes).1 (S.uSecond r) = .sink true
          rw [h_tgt]
          exact nodesStepLt_restrictNodes_of_sink (fixX n false) B.nodes hsink
        obtain ⟨_, _, hstB, _, _⟩ := (S.spec r).2.2.2
        rw [hstB] at h1_sink; cases h1_sink
      · exact ⟨h1, h2⟩
    have hv0_zj : v₀ = qNode B hf (zIdx j) := by
      rcases S.var_of_div r var_v0 hdiv0 with rfl | rfl | rfl
      · exfalso
        have hba : (S.uSecond r).1 < (S.uFirst r).1 := (S.spec r).1
        rw [hv0_eq, hu_second.1] at hle_uf
        have hlt_xz : (posOf B hoa hf (xIdx i)).1 < (posOf B hoa hf (zIdx j)).1 :=
          (posOf_lt_iff hoa hf _ _).mpr (Nat.lt_of_le_of_ne hle_uf fun h =>
            xIdx_ne_zIdx i j (qNode_injective hf (Fin.ext h.symm)))
        have hlt_zy : (posOf B hoa hf (zIdx j)).1 < (posOf B hoa hf (yIdx j)).1 :=
          (posOf_lt_iff hoa hf _ _).mpr (by rw [← hu_second.1, ← hu_second.2]; exact hba)
        have hnb := D.neighbors j
        dsimp only [i, j] at hlt_xz hlt_zy hnb
        rcases hnb with h | h <;> omega
      · exfalso
        have hba : (S.uSecond r).1 < (S.uFirst r).1 := (S.spec r).1
        rw [hv0_eq, ← hu_second.2] at hle_uf; omega
      · exact hv0_eq
    let w0 : BitString (3 * n) := packXYZ' zerosVec zerosVec zerosVec
    have hr_v0_u_w0 : ReachesOn B.nodes w0 v₀ u := by
      refine reachesOn_of_eq_on_sub hrv0_u fun q var_q hqq hle_q hlt_q => ?_
      have hqEq := qNode_eq_of_queriesAt hoa hf hqq
      have hp1 : (posOf B hoa hf (zIdx j)).1 ≤ (posOf B hoa hf var_q).1 := by
        rcases eq_or_lt_of_le hle_q with hEq | hlt
        · rw [qNode_injective hf (hqEq.trans ((Fin.ext hEq).trans hv0_zj))]
        · exact ((posOf_lt_iff hoa hf _ _).mpr (by rw [hqEq, ← hv0_zj]; exact hlt)).le
      have hp2 : (posOf B hoa hf var_q).1 < (posOf B hoa hf (yIdx j)).1 :=
        (posOf_lt_iff hoa hf _ _).mpr (by rw [hqEq, ← hu_eq]; exact hlt_q)
      have hdiv_q : (posOf B hoa hf var_q).1 / 3 = r.1 := by
        have := (D.pos_div_three r).2.1; have := (D.pos_div_three r).2.2
        dsimp only [j] at hp1 hp2; omega
      rcases S.var_of_div r var_q hdiv_q with rfl | rfl | rfl
      · simp only [w0, zerosVec_apply, packXYZ'_xIdx]; exact hwx
      · dsimp only [j] at hp2; omega
      · simp only [w0, zerosVec_apply, packXYZ'_zIdx]; exact hwz
    have hcons0 : ∀ var bv, fixX n false var = some bv → w0 var = bv := by
      intro var bv hv
      rcases eq_xIdx_or_yIdx_or_zIdx var with ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩
      · simp only [fixX_xIdx, Option.some.injEq] at hv; subst hv; simp [w0]
      · simp at hv
      · simp at hv
    have hr_B0 : ReachesOn B0.nodes w0 (S.uFirst r) (S.uSecond r) := by
      have h1 := reachesOn_restrictNodes (fixX n false) B.nodes hcons0 hr_v0_u_w0
      have hs1 : (restrictNodes (fixX n false) B.nodes).2 v₀ = S.uFirst r := by
        rw [hv0_zj, hu_second.1]
        exact restrictNodes_tgt_eq_self_of_queriesAt _ _ (queriesAt_qNode hf _) (by simp)
      have hs2 : (restrictNodes (fixX n false) B.nodes).2 u = S.uSecond r := by
        rw [hu_eq, hu_second.2]
        exact restrictNodes_tgt_eq_self_of_queriesAt _ _ (queriesAt_qNode hf _) (by simp)
      rwa [hs1, hs2] at h1
    rcases reachesOn_cases hr_B0 with hEq | ⟨varA, nextA, hstA, hrem⟩
    · have hba : (S.uSecond r).1 < (S.uFirst r).1 := (S.spec r).1
      rw [hEq] at hba; exact Nat.lt_irrefl _ hba
    · obtain ⟨_, nextA', hstA', _, hA0⟩ := (S.spec r).2.2.1
      rw [hstA'] at hstA; cases hstA
      have hw0_f : w0 varA = false := by
        rcases eq_xIdx_or_yIdx_or_zIdx varA with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [w0]
      rw [hw0_f] at hrem
      by_cases hr1 : r.1 + 1 < n
      · simp only [hr1, ↓reduceDIte] at hA0
        rw [hA0.2] at hrem
        have hle := reachesOn_le hrem
        have hlt := hA0.1
        omega
      · simp only [hr1, ↓reduceDIte] at hA0
        have hreach_u2 : Reachable B0.nodes
            ((nextA false).castLE (Nat.le_of_lt (S.uFirst r).isLt)) (S.uSecond r) :=
          reachesOn_reachable hrem
        have hoa0 : IsOnceAppearance B0 := isOnceAppearance_restrictBP B (fixX n false) hoa
        obtain ⟨x', _, _, hev_sp⟩ := reachable_splice B0 hoa0 hreach_u2 (fun _ => true)
        have hfl := hA0 x'
        obtain ⟨_, _, hstB, hB1, _⟩ := (S.spec r).2.2.2
        have htr : B0.nodes.eval (fun _ => true) (S.uSecond r) = true := by
          rw [eval_eq_nodesStepLt B0.nodes (fun _ => true) (S.uSecond r), hstB]
          exact hB1 (fun _ => true)
        rw [htr] at hev_sp; rw [hev_sp] at hfl; cases hfl
  · have hwx : w (xIdx i) = false := Bool.eq_false_iff.mpr fun h => hnot_two.2.1 h hw_u
    have hwy : w (yIdx j) = false := Bool.eq_false_iff.mpr fun h => hnot_two.2.2 h hw_u
    have hu_eq : u = qNode B hf (zIdx j) := (qNode_eq_of_queriesAt hoa hf ⟨next_u, hst_u⟩).symm
    have hu_second : S.uFirst r = qNode B hf (yIdx j) ∧ S.uSecond r = qNode B hf (zIdx j) := by
      rcases S.pair r with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact ⟨h1, h2⟩
      · exfalso
        obtain ⟨_, nextA, hstA, hA1, _⟩ := (S.spec r).2.2.1
        have hu1 : u = S.uFirst r := hu_eq.trans h1.symm
        subst hu1
        obtain ⟨_, hbr⟩ := restrictNodes_branch_next (fixX n false) B.nodes hst_u hstA
        have h1_sink : nodesStepLt B0.nodes (S.uSecond r) = .sink true := by
          have h_tgt : S.uSecond r = (next_u true).castLE (Nat.le_of_lt (S.uFirst r).isLt) := by
            apply Fin.ext
            have h1' := congrArg Fin.val hA1
            have h2' := congrArg Fin.val (hbr true)
            have h3' := congrArg Fin.val
              (restrictNodes_tgt_eq_self_of_sink (fixX n false) B.nodes hsink)
            exact h1'.symm.trans (h2'.trans h3')
          change nodesStepLt (restrictNodes (fixX n false) B.nodes).1 (S.uSecond r) = .sink true
          rw [h_tgt]
          exact nodesStepLt_restrictNodes_of_sink (fixX n false) B.nodes hsink
        obtain ⟨_, _, hstB, _, _⟩ := (S.spec r).2.2.2
        rw [hstB] at h1_sink; cases h1_sink
    let w0 : BitString (3 * n) := packXYZ' zerosVec zerosVec zerosVec
    have hcons0 : ∀ var bv, fixX n false var = some bv → w0 var = bv := by
      intro var bv hv
      rcases eq_xIdx_or_yIdx_or_zIdx var with ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩
      · simp only [fixX_xIdx, Option.some.injEq] at hv; subst hv; simp [w0]
      · simp at hv
      · simp at hv
    have hr_uf_us_w0 : ReachesOn B.nodes w0 (S.uFirst r) (S.uSecond r) := by
      have hr_v0_u_w0 : ReachesOn B.nodes w0 v₀ u := by
        refine reachesOn_of_eq_on_sub hrv0_u fun q var_q hqq hle_q hlt_q => ?_
        have hqEq := qNode_eq_of_queriesAt hoa hf hqq
        have hp1 : (posOf B hoa hf var_v0).1 ≤ (posOf B hoa hf var_q).1 := by
          rcases eq_or_lt_of_le hle_q with hEq | hlt
          · rw [qNode_injective hf (hqEq.trans ((Fin.ext hEq).trans hv0_eq))]
          · exact ((posOf_lt_iff hoa hf _ _).mpr (by rw [hqEq, ← hv0_eq]; exact hlt)).le
        have hp2 : (posOf B hoa hf var_q).1 < (posOf B hoa hf (zIdx j)).1 :=
          (posOf_lt_iff hoa hf _ _).mpr (by rw [hqEq, ← hu_eq]; exact hlt_q)
        have hdiv_q : (posOf B hoa hf var_q).1 / 3 = r.1 := by
          have := (D.pos_div_three r).2.2; dsimp only [j] at hp2; omega
        rcases S.var_of_div r var_q hdiv_q with rfl | rfl | rfl
        · simp only [w0, zerosVec_apply, packXYZ'_xIdx]; exact hwx
        · simp only [w0, zerosVec_apply, packXYZ'_yIdx]; exact hwy
        · dsimp only [j] at hp2; omega
      rcases S.var_of_div r var_v0 hdiv0 with rfl | rfl | rfl
      · have hlt_xy : (posOf B hoa hf (xIdx i)).1 < (posOf B hoa hf (yIdx j)).1 := by
          rw [hv0_eq, hu_second.1] at hle_uf
          exact (posOf_lt_iff hoa hf _ _).mpr (Nat.lt_of_le_of_ne hle_uf fun h =>
            xIdx_ne_yIdx i j (qNode_injective hf (Fin.ext h.symm)))
        have hp_succ : (posOf B hoa hf (xIdx i)).1 + 1 = (posOf B hoa hf (yIdx j)).1 := by
          have hnb := D.neighbors j
          dsimp only [i, j] at hlt_xy hnb ⊢
          rcases hnb with h | h <;> omega
        rcases reachesOn_cases hr_v0_u_w0 with hEq | ⟨var_s, next_s, hst_s, hrem⟩
        · exfalso; rw [hv0_eq, hu_eq] at hEq; exact xIdx_ne_zIdx i j (qNode_injective hf hEq)
        · have hvar_s : var_s = xIdx i :=
            query_eq_of_queriesAt ⟨next_s, hst_s⟩ (hv0_eq ▸ queriesAt_qNode hf (xIdx i))
          subst hvar_s
          have hw0_x : w0 (xIdx i) = false := by simp [w0]
          rw [hw0_x] at hrem
          let cx0 := (next_s false).castLE (Nat.le_of_lt v₀.isLt)
          have hq_xi_z1 : QueriesAt Bz1.nodes v₀ (xIdx i) :=
            (queriesAt_restrictNodes_iff (fixZ n true) B.nodes _ _).mpr ⟨⟨next_s, hst_s⟩, by simp⟩
          have hq_yj_z1 : QueriesAt Bz1.nodes (qNode B hf (yIdx j)) (yIdx j) :=
            (queriesAt_restrictNodes_iff (fixZ n true) B.nodes _ _).mpr
              ⟨queriesAt_qNode hf _, by simp⟩
          obtain ⟨next_xi_z1, hst_xi_z1⟩ := hq_xi_z1
          have h0_z1 : (next_xi_z1 false).castLE (Nat.le_of_lt v₀.isLt) = qNode B hf (yIdx j) := by
            refine h14_3.2.2.2.1 v₀ (qNode B hf (yIdx j)) (xIdx i) next_xi_z1 hst_xi_z1
              ⟨yIdx j, hq_yj_z1⟩
                (by rw [hv0_eq]; exact ((posOf_succ_eq_iff hoa hf).mp hp_succ).1) ?_
            intro q ⟨var_q, hqq⟩ hlt_q
            have hqEq := qNode_eq_of_queriesAt hoa hf (queriesAt_restrictNodes _ _ _ _ hqq).1
            by_contra hgt; push Not at hgt
            exact ((posOf_succ_eq_iff hoa hf).mp hp_succ).2 var_q
              ⟨by rw [hqEq]; exact hgt, by rw [hqEq, ← hv0_eq]; exact hlt_q⟩
          obtain ⟨_, hbr_z1⟩ := restrictNodes_branch_next (fixZ n true) B.nodes hst_s hst_xi_z1
          have htgt_cx0 : (restrictNodes (fixZ n true) B.nodes).2 cx0 = qNode B hf (yIdx j) := by
            rw [← hbr_z1 false]; exact h0_z1
          have hcx0_eq : cx0 = qNode B hf (yIdx j) := by
            by_contra hne
            have hne' : (restrictNodes (fixZ n true) B.nodes).2 cx0 ≠ cx0 := by
              rw [htgt_cx0]; exact Ne.symm hne
            obtain ⟨var_c, _, next_c, hqc, _⟩ := restrictNodes_tgt_ne_imp _ _ hne'
            have hq_c := qNode_eq_of_queriesAt hoa hf ⟨next_c, hqc⟩
            have hle : (qNode B hf (yIdx j)).1 ≤ cx0.1 := by
              rw [← htgt_cx0]; exact restrictNodes_tgt_le _ _ cx0
            exact ((posOf_succ_eq_iff hoa hf).mp hp_succ).2 var_c
              ⟨by rw [hq_c]; exact Nat.lt_of_le_of_ne hle (fun h => hne (Fin.ext h.symm)),
               by rw [hq_c, ← hv0_eq]; exact (next_s false).isLt⟩
          rw [hu_second.1, hu_second.2, ← hu_eq, ← hcx0_eq]
          exact hrem
      · rw [hu_second.1, hu_second.2, ← hv0_eq, ← hu_eq]; exact hr_v0_u_w0
      · exfalso; have hba : (S.uSecond r).1 < (S.uFirst r).1 := (S.spec r).1
        rw [hv0_eq, ← hu_second.2] at hle_uf; omega
    have hr_B0 : ReachesOn B0.nodes w0 (S.uFirst r) (S.uSecond r) := by
      have h1 := reachesOn_restrictNodes (fixX n false) B.nodes hcons0 hr_uf_us_w0
      have hs1 : (restrictNodes (fixX n false) B.nodes).2 (S.uFirst r) = S.uFirst r := by
        rw [hu_second.1]
        exact restrictNodes_tgt_eq_self_of_queriesAt _ _ (queriesAt_qNode hf _) (by simp)
      have hs2 : (restrictNodes (fixX n false) B.nodes).2 (S.uSecond r) = S.uSecond r := by
        rw [hu_second.2]
        exact restrictNodes_tgt_eq_self_of_queriesAt _ _ (queriesAt_qNode hf _) (by simp)
      rwa [hs1, hs2] at h1
    rcases reachesOn_cases hr_B0 with hEq | ⟨varA, nextA, hstA, hrem⟩
    · have hba : (S.uSecond r).1 < (S.uFirst r).1 := (S.spec r).1
      rw [hEq] at hba; exact Nat.lt_irrefl _ hba
    · obtain ⟨_, nextA', hstA', _, hA0⟩ := (S.spec r).2.2.1
      rw [hstA'] at hstA; cases hstA
      have hw0_f : w0 varA = false := by
        rcases eq_xIdx_or_yIdx_or_zIdx varA with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [w0]
      rw [hw0_f] at hrem
      by_cases hr1 : r.1 + 1 < n
      · simp only [hr1, ↓reduceDIte] at hA0
        rw [hA0.2] at hrem
        have hle := reachesOn_le hrem
        have hlt := hA0.1
        omega
      · simp only [hr1, ↓reduceDIte] at hA0
        have hreach_u2 : Reachable B0.nodes
            ((nextA false).castLE (Nat.le_of_lt (S.uFirst r).isLt)) (S.uSecond r) :=
          reachesOn_reachable hrem
        have hoa0 : IsOnceAppearance B0 := isOnceAppearance_restrictBP B (fixX n false) hoa
        obtain ⟨x', _, _, hev_sp⟩ := reachable_splice B0 hoa0 hreach_u2 (fun _ => true)
        have hfl := hA0 x'
        obtain ⟨_, _, hstB, hB1, _⟩ := (S.spec r).2.2.2
        have htr : B0.nodes.eval (fun _ => true) (S.uSecond r) = true := by
          rw [eval_eq_nodesStepLt B0.nodes (fun _ => true) (S.uSecond r), hstB]
          exact hB1 (fun _ => true)
        rw [htr] at hev_sp; rw [hev_sp] at hfl; cases hfl

end Lemma20

end

end Papers.lipics_itcs_2025_54
