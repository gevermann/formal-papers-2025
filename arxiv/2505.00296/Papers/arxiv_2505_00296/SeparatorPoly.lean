module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anubhav Dhar, Ashlesha Hota, Palash Dey,
   Sudeshna Kolay, "Minimizing Envy and Maximizing Happiness in Graphical House Allocation",
   arXiv:2505.00296, https://arxiv.org/abs/2505.00296. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00296.Defs
public import Papers.arxiv_2505_00296.ExactUtils
public import Papers.arxiv_2505_00296.RadixCounter
public import Papers.arxiv_2505_00296.SeparatorFind
public import Papers.arxiv_2505_00296.SeparatorCore
public import Papers.arxiv_2505_00296.SeparatorStack
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# Polynomial-Time Step Computability for Algorithm 3 (`exact.tex:184-223`)

This module proves `ComputableInPolyTime` for every core primitive of `SeparatorCore.lean`
and for the explicit-stack transition `sepInnerStep` of `SeparatorStack.lean`.
-/

public section

namespace Papers.arxiv_2505_00296

open Turing.MultiTapeTM

/-! ## Unary-Encoded `betterOHHAAN` -/

theorem computableInPolyTime_betterOHHAAN_unary :
    ComputableInPolyTime
      (fun p : Option SepRes × Option SepRes => betterOHHAAN p.1 p.2)
      (encPair (encOption encSepRes) (encOption encSepRes))
      (encOption encSepRes) := by
  let encOpt := encOption encSepRes
  let encP := encPair encOpt encOpt
  simp_rw [betterOHHAAN_eq]
  refine ComputableInPolyTime.optionElimWithInput
    (ComputableInPolyTime.snd encOpt encOpt)
    (ComputableInPolyTime.fst encOpt encOpt) ?_
  let encPC := encPair encP encSepRes
  refine ComputableInPolyTime.optionElimWithInput
    ((ComputableInPolyTime.fst encOpt encOpt).comp (ComputableInPolyTime.fst encP encSepRes))
    ((ComputableInPolyTime.optionSome encSepRes).comp (ComputableInPolyTime.snd encP encSepRes)) ?_
  let encPCB := encPair encPC encSepRes
  have hc : ComputableInPolyTime (fun q : ((Option SepRes × Option SepRes) × SepRes) × SepRes =>
      q.1.2) encPCB encSepRes :=
    (ComputableInPolyTime.snd encP encSepRes).comp (ComputableInPolyTime.fst encPC encSepRes)
  have hb : ComputableInPolyTime (fun q : ((Option SepRes × Option SepRes) × SepRes) × SepRes =>
      q.2) encPCB encSepRes := ComputableInPolyTime.snd encPC encSepRes
  have hc1 := (ComputableInPolyTime.fst encUnary encUnary).comp
    ((ComputableInPolyTime.fst (encPair encUnary encUnary) (encList encUnary)).comp hc)
  have hc2 := (ComputableInPolyTime.snd encUnary encUnary).comp
    ((ComputableInPolyTime.fst (encPair encUnary encUnary) (encList encUnary)).comp hc)
  have hb1 := (ComputableInPolyTime.fst encUnary encUnary).comp
    ((ComputableInPolyTime.fst (encPair encUnary encUnary) (encList encUnary)).comp hb)
  have hb2 := (ComputableInPolyTime.snd encUnary encUnary).comp
    ((ComputableInPolyTime.fst (encPair encUnary encUnary) (encList encUnary)).comp hb)
  have hcond := ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.unary_lt' hc1 hb1)
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_beq hc1 hb1)
      (ComputableInPolyTime.unary_lt' hb2 hc2))
  exact hcond.ite ((ComputableInPolyTime.optionSome encSepRes).comp hc)
    ((ComputableInPolyTime.optionSome encSepRes).comp hb)

/-! ## Polynomial-Time Computability of Core Subproblem Primitives -/

private theorem polyRawN :
    ComputableInPolyTime (fun r : GHAInstance.RawGHA => r.1.1) GHAInstance.encRawGHA encUnary :=
  (ComputableInPolyTime.fst encUnary encUnary).comp
    (ComputableInPolyTime.fst (encPair encUnary encUnary) (encPair encBits encBits))

private theorem polyRawM :
    ComputableInPolyTime (fun r : GHAInstance.RawGHA => r.1.2) GHAInstance.encRawGHA encUnary :=
  (ComputableInPolyTime.snd encUnary encUnary).comp
    (ComputableInPolyTime.fst (encPair encUnary encUnary) (encPair encBits encBits))

private theorem polyRawAdj :
    ComputableInPolyTime (fun r : GHAInstance.RawGHA => r.2.1) GHAInstance.encRawGHA encBits :=
  (ComputableInPolyTime.fst encBits encBits).comp
    (ComputableInPolyTime.snd (encPair encUnary encUnary) (encPair encBits encBits))

private theorem polyRawPref :
    ComputableInPolyTime (fun r : GHAInstance.RawGHA => r.2.2) GHAInstance.encRawGHA encBits :=
  (ComputableInPolyTime.snd encBits encBits).comp
    (ComputableInPolyTime.snd (encPair encUnary encUnary) (encPair encBits encBits))

theorem computableInPolyTime_rawSubAnnotatedEnvy :
    ComputableInPolyTime
      (fun p : (GHAInstance.RawGHA × SubInst) × List ℕ => rawSubAnnotatedEnvy p.1.1 p.1.2 p.2)
      (encPair (encPair GHAInstance.encRawGHA encSubInst) (encList encUnary))
      encUnary := by
  let encRS := encPair GHAInstance.encRawGHA encSubInst
  let encP := encPair encRS (encList encUnary)
  have hp_rs := ComputableInPolyTime.fst encRS (encList encUnary)
  have hp_al := ComputableInPolyTime.snd encRS (encList encUnary)
  have hp_raw := (ComputableInPolyTime.fst GHAInstance.encRawGHA encSubInst).comp hp_rs
  have hp_sub := (ComputableInPolyTime.snd GHAInstance.encRawGHA encSubInst).comp hp_rs
  have hp_n := polyRawN.comp hp_raw
  have hp_m := polyRawM.comp hp_raw
  have hp_adj := polyRawAdj.comp hp_raw
  have hp_pref := polyRawPref.comp hp_raw
  have hp_AH := (ComputableInPolyTime.fst (encPair (encList encUnary) (encList encUnary))
    (encPair encBits encBits)).comp hp_sub
  have hp_A := (ComputableInPolyTime.fst (encList encUnary) (encList encUnary)).comp hp_AH
  have hp_FB := (ComputableInPolyTime.snd (encPair (encList encUnary) (encList encUnary))
    (encPair encBits encBits)).comp hp_sub
  have hp_B := (ComputableInPolyTime.snd encBits encBits).comp hp_FB
  simp_rw [rawSubAnnotatedEnvy_eq]
  refine (ComputableInPolyTime.length_list encUnary).comp
    (ComputableInPolyTime.filterWithInput hp_A ?_)
  let encQ := encPair encP encUnary
  have hq_p := ComputableInPolyTime.fst encP encUnary
  have hq_a := ComputableInPolyTime.snd encP encUnary
  have hq_m := hp_m.comp hq_p
  have hq_n := hp_n.comp hq_p
  have hq_pref := hp_pref.comp hq_p
  have hq_adj := hp_adj.comp hq_p
  have hq_al := hp_al.comp hq_p
  have hq_ha := ComputableInPolyTime.listGetDWithInput hq_al hq_a 0
  have hq_pidx := ComputableInPolyTime.unary_add.comp
    ((ComputableInPolyTime.unary_mul.comp (hq_a.prod hq_m)).prod hq_ha)
  have hq_notp := ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.bitsGetDWithInput hq_pref hq_pidx false)
  have hq_B := ComputableInPolyTime.bitsGetDWithInput (hp_B.comp hq_p) hq_a false
  have hq_nbr : ComputableInPolyTime
      (fun q : ((GHAInstance.RawGHA × SubInst) × List ℕ) × ℕ =>
        q.1.1.2.1.1.any fun a' =>
          q.1.1.1.2.1.getD (q.2 * q.1.1.1.1.1 + a') false &&
          q.1.1.1.2.2.getD (q.2 * q.1.1.1.1.2 + q.1.2.getD a' 0) false)
      encQ encBool := by
    refine ComputableInPolyTime.anyWithInput (hp_A.comp hq_p) ?_
    have hr_q := ComputableInPolyTime.fst encQ encUnary
    have hr_a' := ComputableInPolyTime.snd encQ encUnary
    have hr_adjIdx := ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_mul.comp ((hq_a.comp hr_q).prod (hq_n.comp hr_q))).prod hr_a')
    have hr_ha' := ComputableInPolyTime.listGetDWithInput (hq_al.comp hr_q) hr_a' 0
    have hr_prefIdx := ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_mul.comp ((hq_a.comp hr_q).prod (hq_m.comp hr_q))).prod hr_ha')
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bitsGetDWithInput (hq_adj.comp hr_q) hr_adjIdx false)
      (ComputableInPolyTime.bitsGetDWithInput (hq_pref.comp hr_q) hr_prefIdx false)
  simp_rw [rawSubEnvious_eq]
  exact ComputableInPolyTime.bool_and' hq_notp (ComputableInPolyTime.bool_or' hq_B hq_nbr)

theorem computableInPolyTime_rawSubHappy :
    ComputableInPolyTime
      (fun p : (GHAInstance.RawGHA × SubInst) × List ℕ => rawSubHappy p.1.1 p.1.2 p.2)
      (encPair (encPair GHAInstance.encRawGHA encSubInst) (encList encUnary))
      encUnary := by
  let encRS := encPair GHAInstance.encRawGHA encSubInst
  let encP := encPair encRS (encList encUnary)
  have hp_rs := ComputableInPolyTime.fst encRS (encList encUnary)
  have hp_al := ComputableInPolyTime.snd encRS (encList encUnary)
  have hp_raw := (ComputableInPolyTime.fst GHAInstance.encRawGHA encSubInst).comp hp_rs
  have hp_sub := (ComputableInPolyTime.snd GHAInstance.encRawGHA encSubInst).comp hp_rs
  have hp_m := (ComputableInPolyTime.snd encUnary encUnary).comp
    ((ComputableInPolyTime.fst (encPair encUnary encUnary) (encPair encBits encBits)).comp hp_raw)
  have hp_pref := (ComputableInPolyTime.snd encBits encBits).comp
    ((ComputableInPolyTime.snd (encPair encUnary encUnary) (encPair encBits encBits)).comp hp_raw)
  have hp_A := (ComputableInPolyTime.fst (encList encUnary) (encList encUnary)).comp
    ((ComputableInPolyTime.fst (encPair (encList encUnary) (encList encUnary))
      (encPair encBits encBits)).comp hp_sub)
  simp_rw [rawSubHappy_eq]
  refine (ComputableInPolyTime.length_list encUnary).comp
    (ComputableInPolyTime.filterWithInput hp_A ?_)
  have hq_p := ComputableInPolyTime.fst encP encUnary
  have hq_a := ComputableInPolyTime.snd encP encUnary
  have hq_ha := ComputableInPolyTime.listGetDWithInput (hp_al.comp hq_p) hq_a 0
  have hq_idx := ComputableInPolyTime.unary_add.comp
    ((ComputableInPolyTime.unary_mul.comp (hq_a.prod (hp_m.comp hq_p))).prod hq_ha)
  exact ComputableInPolyTime.bitsGetDWithInput (hp_pref.comp hq_p) hq_idx false

theorem computableInPolyTime_sepExtractS :
    ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × List ℕ => sepExtractS p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encUnary) encUnary) (encList encUnary))
      (encList encUnary) := by
  let encAK := encPair (encList encUnary) encUnary
  let encP := encPair encAK (encList encUnary)
  have hp_ak := ComputableInPolyTime.fst encAK (encList encUnary)
  have hp_ds := ComputableInPolyTime.snd encAK (encList encUnary)
  have hp_A := (ComputableInPolyTime.fst (encList encUnary) encUnary).comp hp_ak
  have hp_k := (ComputableInPolyTime.snd (encList encUnary) encUnary).comp hp_ak
  simp_rw [sepExtractS_eq]
  refine ComputableInPolyTime.filterWithInput hp_A ?_
  let encQ := encPair encP encUnary
  have hq_p := ComputableInPolyTime.fst encP encUnary
  have hq_a := ComputableInPolyTime.snd encP encUnary
  refine ComputableInPolyTime.anyWithInput (ComputableInPolyTime.range.comp (hp_k.comp hq_p)) ?_
  have hr_q := ComputableInPolyTime.fst encQ encUnary
  have hr_i := ComputableInPolyTime.snd encQ encUnary
  have hr_p := hq_p.comp hr_q
  have hr_di := ComputableInPolyTime.listGetDWithInput (hp_ds.comp hr_p) hr_i 0
  have hr_ad := ComputableInPolyTime.listGetDWithInput (hp_A.comp hr_p) hr_di 0
  exact ComputableInPolyTime.unary_beq hr_ad (hq_a.comp hr_q)

private theorem computableInPolyTime_sepBranchHRem :
    ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × List ℕ => sepBranchHRem p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encUnary) encUnary) (encList encUnary))
      (encList encUnary) := by
  let encHK := encPair (encList encUnary) encUnary
  let encP := encPair encHK (encList encUnary)
  have hp_hk := ComputableInPolyTime.fst encHK (encList encUnary)
  have hp_hs := ComputableInPolyTime.snd encHK (encList encUnary)
  have hp_H := (ComputableInPolyTime.fst (encList encUnary) encUnary).comp hp_hk
  have hp_k := (ComputableInPolyTime.snd (encList encUnary) encUnary).comp hp_hk
  simp_rw [sepBranchHRem_eq]
  refine ComputableInPolyTime.filterWithInput hp_H ?_
  let encQ := encPair encP encUnary
  have hq_p := ComputableInPolyTime.fst encP encUnary
  have hq_h := ComputableInPolyTime.snd encP encUnary
  refine ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.anyWithInput (ComputableInPolyTime.range.comp (hp_k.comp hq_p)) ?_)
  have hr_q := ComputableInPolyTime.fst encQ encUnary
  have hr_i := ComputableInPolyTime.snd encQ encUnary
  have hr_p := hq_p.comp hr_q
  have hr_hi := ComputableInPolyTime.listGetDWithInput (hp_hs.comp hr_p) hr_i 0
  have hr_val := ComputableInPolyTime.listGetDWithInput (hp_H.comp hr_p) hr_hi 0
  exact ComputableInPolyTime.unary_beq hr_val (hq_h.comp hr_q)

private theorem computableInPolyTime_sepBranchH1 :
    ComputableInPolyTime (fun p : List ℕ × List Bool => sepBranchH1 p.1 p.2)
      (encPair (encList encUnary) encBits) (encList encUnary) := by
  let encP := encPair (encList encUnary) encBits
  have hp_R := ComputableInPolyTime.fst (encList encUnary) encBits
  have hp_bs := ComputableInPolyTime.snd (encList encUnary) encBits
  have hfilt : ComputableInPolyTime
      (fun p : List ℕ × List Bool =>
        (List.range p.1.length).filter fun j => p.2.getD j false)
      encP (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput
      (ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list encUnary).comp hp_R)) ?_
    exact ComputableInPolyTime.bitsGetDWithInput
      (hp_bs.comp (ComputableInPolyTime.fst encP encUnary))
      (ComputableInPolyTime.snd encP encUnary) false
  simp_rw [sepBranchH1_eq]
  refine ComputableInPolyTime.mapWithInput hfilt ?_
  exact ComputableInPolyTime.listGetDWithInput
    (hp_R.comp (ComputableInPolyTime.fst encP encUnary))
    (ComputableInPolyTime.snd encP encUnary) 0

private theorem computableInPolyTime_sepBranchH2 :
    ComputableInPolyTime (fun p : List ℕ × List Bool => sepBranchH2 p.1 p.2)
      (encPair (encList encUnary) encBits) (encList encUnary) := by
  let encP := encPair (encList encUnary) encBits
  have hp_R := ComputableInPolyTime.fst (encList encUnary) encBits
  have hp_bs := ComputableInPolyTime.snd (encList encUnary) encBits
  have hfilt : ComputableInPolyTime
      (fun p : List ℕ × List Bool =>
        (List.range p.1.length).filter fun j => !p.2.getD j false)
      encP (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput
      (ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list encUnary).comp hp_R)) ?_
    exact ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.bitsGetDWithInput
      (hp_bs.comp (ComputableInPolyTime.fst encP encUnary))
      (ComputableInPolyTime.snd encP encUnary) false)
  simp_rw [sepBranchH2_eq]
  refine ComputableInPolyTime.mapWithInput hfilt ?_
  exact ComputableInPolyTime.listGetDWithInput
    (hp_R.comp (ComputableInPolyTime.fst encP encUnary))
    (ComputableInPolyTime.snd encP encUnary) 0

theorem computableInPolyTime_sepBranchValid :
    ComputableInPolyTime
      (fun p : ((GHAInstance.RawGHA × SubInst) × (List ℕ × List ℕ)) × (List ℕ × List Bool) =>
        sepBranchValid p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair (encPair (encPair GHAInstance.encRawGHA encSubInst)
        (encPair (encList encUnary) (encList encUnary)))
        (encPair (encList encUnary) encBits))
      encBool := by
  let encRS := encPair GHAInstance.encRawGHA encSubInst
  let encSA := encPair (encList encUnary) (encList encUnary)
  let encL := encPair encRS encSA
  let encBr := encPair (encList encUnary) encBits
  let encP := encPair encL encBr
  have hp_L := ComputableInPolyTime.fst encL encBr
  have hp_br := ComputableInPolyTime.snd encL encBr
  have hp_rs := (ComputableInPolyTime.fst encRS encSA).comp hp_L
  have hp_sa := (ComputableInPolyTime.snd encRS encSA).comp hp_L
  have hp_raw := (ComputableInPolyTime.fst GHAInstance.encRawGHA encSubInst).comp hp_rs
  have hp_sub := (ComputableInPolyTime.snd GHAInstance.encRawGHA encSubInst).comp hp_rs
  have hp_S := (ComputableInPolyTime.fst (encList encUnary) (encList encUnary)).comp hp_sa
  have hp_A1 := (ComputableInPolyTime.snd (encList encUnary) (encList encUnary)).comp hp_sa
  have hp_hs := (ComputableInPolyTime.fst (encList encUnary) encBits).comp hp_br
  have hp_bs := (ComputableInPolyTime.snd (encList encUnary) encBits).comp hp_br
  have hp_m := (ComputableInPolyTime.snd encUnary encUnary).comp
    ((ComputableInPolyTime.fst (encPair encUnary encUnary) (encPair encBits encBits)).comp hp_raw)
  have hp_H := (ComputableInPolyTime.snd (encList encUnary) (encList encUnary)).comp
    ((ComputableInPolyTime.fst (encPair (encList encUnary) (encList encUnary))
      (encPair encBits encBits)).comp hp_sub)
  have hp_F := (ComputableInPolyTime.fst encBits encBits).comp
    ((ComputableInPolyTime.snd (encPair (encList encUnary) (encList encUnary))
      (encPair encBits encBits)).comp hp_sub)
  have hp_k := (ComputableInPolyTime.length_list encUnary).comp hp_S
  have hp_s := (ComputableInPolyTime.length_list encUnary).comp hp_H
  have hp_krng := ComputableInPolyTime.range.comp hp_k
  have hInj : ComputableInPolyTime
      (fun p : ((GHAInstance.RawGHA × SubInst) × (List ℕ × List ℕ)) × (List ℕ × List Bool) =>
        (List.range p.1.2.1.length).all fun i =>
          decide (p.2.1.getD i 0 < p.1.1.2.1.2.length) &&
          (List.range p.1.2.1.length).all fun j =>
            decide (i = j) || !decide (p.2.1.getD i 0 = p.2.1.getD j 0))
      encP encBool := by
    refine ComputableInPolyTime.allWithInput hp_krng ?_
    let encQ := encPair encP encUnary
    have hq_p := ComputableInPolyTime.fst encP encUnary
    have hq_i := ComputableInPolyTime.snd encP encUnary
    have hq_hsi := ComputableInPolyTime.listGetDWithInput (hp_hs.comp hq_p) hq_i 0
    have hq_lt := ComputableInPolyTime.unary_lt' hq_hsi (hp_s.comp hq_p)
    have hq_all : ComputableInPolyTime
        (fun q : (((GHAInstance.RawGHA × SubInst) × (List ℕ × List ℕ)) ×
            (List ℕ × List Bool)) × ℕ =>
          (List.range q.1.1.2.1.length).all fun j =>
            decide (q.2 = j) || !decide (q.1.2.1.getD q.2 0 = q.1.2.1.getD j 0))
        encQ encBool := by
      refine ComputableInPolyTime.allWithInput (hp_krng.comp hq_p) ?_
      have hr_q := ComputableInPolyTime.fst encQ encUnary
      have hr_j := ComputableInPolyTime.snd encQ encUnary
      have hr_hsj := ComputableInPolyTime.listGetDWithInput ((hp_hs.comp hq_p).comp hr_q) hr_j 0
      exact ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.unary_beq (hq_i.comp hr_q) hr_j)
        (ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.unary_beq (hq_hsi.comp hr_q) hr_hsj))
    exact ComputableInPolyTime.bool_and' hq_lt hq_all
  have hFeas : ComputableInPolyTime
      (fun p : ((GHAInstance.RawGHA × SubInst) × (List ℕ × List ℕ)) × (List ℕ × List Bool) =>
        (List.range p.1.2.1.length).all fun i =>
          p.1.1.2.2.1.getD (p.1.2.1.getD i 0 * p.1.1.1.1.2 +
            p.1.1.2.1.2.getD (p.2.1.getD i 0) 0) false)
      encP encBool := by
    refine ComputableInPolyTime.allWithInput hp_krng ?_
    have hq_p := ComputableInPolyTime.fst encP encUnary
    have hq_i := ComputableInPolyTime.snd encP encUnary
    have hq_si := ComputableInPolyTime.listGetDWithInput (hp_S.comp hq_p) hq_i 0
    have hq_hsi := ComputableInPolyTime.listGetDWithInput (hp_hs.comp hq_p) hq_i 0
    have hq_hi := ComputableInPolyTime.listGetDWithInput (hp_H.comp hq_p) hq_hsi 0
    have hq_idx := ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_mul.comp (hq_si.prod (hp_m.comp hq_p))).prod hq_hi)
    exact ComputableInPolyTime.bitsGetDWithInput (hp_F.comp hq_p) hq_idx false
  have hHrem := computableInPolyTime_sepBranchHRem.comp ((hp_H.prod hp_k).prod hp_hs)
  have hH1 := computableInPolyTime_sepBranchH1.comp (hHrem.prod hp_bs)
  have hLen := ComputableInPolyTime.unary_beq
    ((ComputableInPolyTime.length_list encUnary).comp hH1)
    ((ComputableInPolyTime.length_list encUnary).comp hp_A1)
  simp_rw [sepBranchValid_eq]
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hInj hFeas) hLen

private theorem computableInPolyTime_sepInR :
    ComputableInPolyTime
      (fun p : ((GHAInstance.RawGHA × SubInst) × (List ℕ × List ℕ)) × ℕ =>
        sepInR p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encPair GHAInstance.encRawGHA encSubInst)
        (encPair (encList encUnary) (encList encUnary))) encUnary)
      encBool := by
  let encRS := encPair GHAInstance.encRawGHA encSubInst
  let encSH := encPair (encList encUnary) (encList encUnary)
  let encL := encPair encRS encSH
  let encP := encPair encL encUnary
  have hp_L := ComputableInPolyTime.fst encL encUnary
  have hp_idx := ComputableInPolyTime.snd encL encUnary
  have hp_rs := (ComputableInPolyTime.fst encRS encSH).comp hp_L
  have hp_sh := (ComputableInPolyTime.snd encRS encSH).comp hp_L
  have hp_raw := (ComputableInPolyTime.fst GHAInstance.encRawGHA encSubInst).comp hp_rs
  have hp_sub := (ComputableInPolyTime.snd GHAInstance.encRawGHA encSubInst).comp hp_rs
  have hp_S := (ComputableInPolyTime.fst (encList encUnary) (encList encUnary)).comp hp_sh
  have hp_hs := (ComputableInPolyTime.snd (encList encUnary) (encList encUnary)).comp hp_sh
  have hp_n := polyRawN.comp hp_raw
  have hp_m := polyRawM.comp hp_raw
  have hp_adj := polyRawAdj.comp hp_raw
  have hp_pref := polyRawPref.comp hp_raw
  have hp_H := (ComputableInPolyTime.snd (encList encUnary) (encList encUnary)).comp
    ((ComputableInPolyTime.fst (encPair (encList encUnary) (encList encUnary))
      (encPair encBits encBits)).comp hp_sub)
  have hp_B := (ComputableInPolyTime.snd encBits encBits).comp
    ((ComputableInPolyTime.snd (encPair (encList encUnary) (encList encUnary))
      (encPair encBits encBits)).comp hp_sub)
  have hp_a := ComputableInPolyTime.listGetDWithInput hp_S hp_idx 0
  have hp_hsi := ComputableInPolyTime.listGetDWithInput hp_hs hp_idx 0
  have hp_ha := ComputableInPolyTime.listGetDWithInput hp_H hp_hsi 0
  have hp_notp := ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.bitsGetDWithInput hp_pref
      (ComputableInPolyTime.unary_add.comp ((ComputableInPolyTime.unary_mul.comp
        (hp_a.prod hp_m)).prod hp_ha)) false)
  have hp_notB := ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.bitsGetDWithInput hp_B hp_a false)
  have hp_notD : ComputableInPolyTime
      (fun p : ((GHAInstance.RawGHA × SubInst) × (List ℕ × List ℕ)) × ℕ =>
        !((List.range p.1.2.1.length).any fun idx' =>
          p.1.1.1.2.1.getD (p.1.2.1.getD p.2 0 * p.1.1.1.1.1 + p.1.2.1.getD idx' 0) false &&
          p.1.1.1.2.2.getD (p.1.2.1.getD p.2 0 * p.1.1.1.1.2 +
            p.1.1.2.1.2.getD (p.1.2.2.getD idx' 0) 0) false))
      encP encBool := by
    refine ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.anyWithInput
        (ComputableInPolyTime.range.comp
          ((ComputableInPolyTime.length_list encUnary).comp hp_S)) ?_)
    have hq_p := ComputableInPolyTime.fst encP encUnary
    have hq_j := ComputableInPolyTime.snd encP encUnary
    have hq_sj := ComputableInPolyTime.listGetDWithInput (hp_S.comp hq_p) hq_j 0
    have hq_hsj := ComputableInPolyTime.listGetDWithInput (hp_hs.comp hq_p) hq_j 0
    have hq_hj := ComputableInPolyTime.listGetDWithInput (hp_H.comp hq_p) hq_hsj 0
    have hq_adjIdx := ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_mul.comp ((hp_a.comp hq_p).prod (hp_n.comp hq_p))).prod hq_sj)
    have hq_prefIdx := ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_mul.comp ((hp_a.comp hq_p).prod (hp_m.comp hq_p))).prod hq_hj)
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bitsGetDWithInput (hp_adj.comp hq_p) hq_adjIdx false)
      (ComputableInPolyTime.bitsGetDWithInput (hp_pref.comp hq_p) hq_prefIdx false)
  simp_rw [sepInR_eq]
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hp_notp hp_notB) hp_notD

theorem computableInPolyTime_sepBuildChildren :
    ComputableInPolyTime
      (fun p : ((GHAInstance.RawGHA × SubInst) × (List ℕ × (List ℕ × List ℕ))) ×
          (List ℕ × List Bool) =>
        sepBuildChildren p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2)
      (encPair (encPair (encPair GHAInstance.encRawGHA encSubInst)
        (encPair (encList encUnary) (encPair (encList encUnary) (encList encUnary))))
        (encPair (encList encUnary) encBits))
      (encPair encSubInst encSubInst) := by
  let encRS := encPair GHAInstance.encRawGHA encSubInst
  let encA12 := encPair (encList encUnary) (encList encUnary)
  let encSep := encPair (encList encUnary) encA12
  let encL := encPair encRS encSep
  let encBr := encPair (encList encUnary) encBits
  let encP := encPair encL encBr
  have hp_L := ComputableInPolyTime.fst encL encBr
  have hp_br := ComputableInPolyTime.snd encL encBr
  have hp_rs := (ComputableInPolyTime.fst encRS encSep).comp hp_L
  have hp_sep := (ComputableInPolyTime.snd encRS encSep).comp hp_L
  have hp_raw := (ComputableInPolyTime.fst GHAInstance.encRawGHA encSubInst).comp hp_rs
  have hp_sub := (ComputableInPolyTime.snd GHAInstance.encRawGHA encSubInst).comp hp_rs
  have hp_S := (ComputableInPolyTime.fst (encList encUnary) encA12).comp hp_sep
  have hp_A12 := (ComputableInPolyTime.snd (encList encUnary) encA12).comp hp_sep
  have hp_A1 := (ComputableInPolyTime.fst (encList encUnary) (encList encUnary)).comp hp_A12
  have hp_A2 := (ComputableInPolyTime.snd (encList encUnary) (encList encUnary)).comp hp_A12
  have hp_hs := (ComputableInPolyTime.fst (encList encUnary) encBits).comp hp_br
  have hp_bs := (ComputableInPolyTime.snd (encList encUnary) encBits).comp hp_br
  have hp_n := polyRawN.comp hp_raw
  have hp_m := polyRawM.comp hp_raw
  have hp_adj := polyRawAdj.comp hp_raw
  have hp_pref := polyRawPref.comp hp_raw
  have hp_AH := (ComputableInPolyTime.fst (encPair (encList encUnary) (encList encUnary))
    (encPair encBits encBits)).comp hp_sub
  have hp_A := (ComputableInPolyTime.fst (encList encUnary) (encList encUnary)).comp hp_AH
  have hp_H := (ComputableInPolyTime.snd (encList encUnary) (encList encUnary)).comp hp_AH
  have hp_FB := (ComputableInPolyTime.snd (encPair (encList encUnary) (encList encUnary))
    (encPair encBits encBits)).comp hp_sub
  have hp_F := (ComputableInPolyTime.fst encBits encBits).comp hp_FB
  have hp_B := (ComputableInPolyTime.snd encBits encBits).comp hp_FB
  have hp_k := (ComputableInPolyTime.length_list encUnary).comp hp_S
  have hp_s := (ComputableInPolyTime.length_list encUnary).comp hp_A
  have hp_sk := ComputableInPolyTime.unary_sub' hp_s hp_k
  have hp_Hrem := computableInPolyTime_sepBranchHRem.comp ((hp_H.prod hp_k).prod hp_hs)
  have hp_H1 := computableInPolyTime_sepBranchH1.comp (hp_Hrem.prod hp_bs)
  have hp_H2 := computableInPolyTime_sepBranchH2.comp (hp_Hrem.prod hp_bs)
  have hp_Fnew : ComputableInPolyTime
      (fun p : ((GHAInstance.RawGHA × SubInst) × (List ℕ × (List ℕ × List ℕ))) ×
          (List ℕ × List Bool) =>
        (List.range p.1.1.1.1.1).flatMap fun a =>
          (List.range p.1.1.1.1.2).map fun h =>
            p.1.1.2.2.1.getD (a * p.1.1.1.1.2 + h) false &&
            !((List.range p.1.2.1.length).any fun idx =>
              sepInR p.1.1.1 p.1.1.2 p.1.2.1 p.2.1 idx &&
              p.2.2.getD (p.1.1.2.1.1.length - p.1.2.1.length + idx) false &&
              p.1.1.1.2.1.getD (p.1.2.1.getD idx 0 * p.1.1.1.1.1 + a) false &&
              p.1.1.1.2.2.getD (p.1.2.1.getD idx 0 * p.1.1.1.1.2 + h) false))
      encP encBits := by
    refine (bits_encList_polyTime encBool).2.comp ?_
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hp_n) ?_
    let encQA := encPair encP encUnary
    have hqa_p := ComputableInPolyTime.fst encP encUnary
    have hqa_a := ComputableInPolyTime.snd encP encUnary
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp (hp_m.comp hqa_p)) ?_
    let encQAH := encPair encQA encUnary
    have hq_qa := ComputableInPolyTime.fst encQA encUnary
    have hq_h := ComputableInPolyTime.snd encQA encUnary
    have hq_p := hqa_p.comp hq_qa
    have hq_a := hqa_a.comp hq_qa
    have hq_oldF := ComputableInPolyTime.bitsGetDWithInput (hp_F.comp hq_p)
      (ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_mul.comp (hq_a.prod (hp_m.comp hq_p))).prod hq_h)) false
    have hq_forb : ComputableInPolyTime
        (fun q : ((((GHAInstance.RawGHA × SubInst) × (List ℕ × (List ℕ × List ℕ))) ×
            (List ℕ × List Bool)) × ℕ) × ℕ =>
          (List.range q.1.1.1.2.1.length).any fun idx =>
            sepInR q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2.1 q.1.1.2.1 idx &&
            q.1.1.2.2.getD (q.1.1.1.1.2.1.1.length - q.1.1.1.2.1.length + idx) false &&
            q.1.1.1.1.1.2.1.getD (q.1.1.1.2.1.getD idx 0 * q.1.1.1.1.1.1.1 + q.1.2) false &&
            q.1.1.1.1.1.2.2.getD (q.1.1.1.2.1.getD idx 0 * q.1.1.1.1.1.1.2 + q.2) false)
        encQAH encBool := by
      refine ComputableInPolyTime.anyWithInput
        (ComputableInPolyTime.range.comp (hp_k.comp hq_p)) ?_
      have hr_q := ComputableInPolyTime.fst encQAH encUnary
      have hr_idx := ComputableInPolyTime.snd encQAH encUnary
      have hr_p := hq_p.comp hr_q
      have hr_inR := computableInPolyTime_sepInR.comp
        ((((hp_rs.comp hr_p).prod ((hp_S.comp hr_p).prod (hp_hs.comp hr_p)))).prod hr_idx)
      have hr_bs := ComputableInPolyTime.bitsGetDWithInput (hp_bs.comp hr_p)
        (ComputableInPolyTime.unary_add.comp ((hp_sk.comp hr_p).prod hr_idx)) false
      have hr_si := ComputableInPolyTime.listGetDWithInput (hp_S.comp hr_p) hr_idx 0
      have hr_adj := ComputableInPolyTime.bitsGetDWithInput (hp_adj.comp hr_p)
        (ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_mul.comp (hr_si.prod (hp_n.comp hr_p))).prod
            (hq_a.comp hr_q))) false
      have hr_pref := ComputableInPolyTime.bitsGetDWithInput (hp_pref.comp hr_p)
        (ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_mul.comp (hr_si.prod (hp_m.comp hr_p))).prod
            (hq_h.comp hr_q))) false
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hr_inR hr_bs) hr_adj)
        hr_pref
    exact ComputableInPolyTime.bool_and' hq_oldF (ComputableInPolyTime.bool_not.comp hq_forb)
  have hp_Bnew : ComputableInPolyTime
      (fun p : ((GHAInstance.RawGHA × SubInst) × (List ℕ × (List ℕ × List ℕ))) ×
          (List ℕ × List Bool) =>
        (List.range p.1.1.1.1.1).map fun a =>
          p.1.1.2.2.2.getD a false ||
          (List.range p.1.2.1.length).any fun idx =>
            p.1.1.1.2.1.getD (a * p.1.1.1.1.1 + p.1.2.1.getD idx 0) false &&
            p.1.1.1.2.2.getD (a * p.1.1.1.1.2 + p.1.1.2.1.2.getD (p.2.1.getD idx 0) 0) false)
      encP encBits := by
    refine (bits_encList_polyTime encBool).2.comp ?_
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hp_n) ?_
    let encQA := encPair encP encUnary
    have hq_p := ComputableInPolyTime.fst encP encUnary
    have hq_a := ComputableInPolyTime.snd encP encUnary
    have hq_oldB := ComputableInPolyTime.bitsGetDWithInput (hp_B.comp hq_p) hq_a false
    have hq_any : ComputableInPolyTime
        (fun q : (((GHAInstance.RawGHA × SubInst) × (List ℕ × (List ℕ × List ℕ))) ×
            (List ℕ × List Bool)) × ℕ =>
          (List.range q.1.1.2.1.length).any fun idx =>
            q.1.1.1.1.2.1.getD (q.2 * q.1.1.1.1.1.1 + q.1.1.2.1.getD idx 0) false &&
            q.1.1.1.1.2.2.getD (q.2 * q.1.1.1.1.1.2 +
              q.1.1.1.2.1.2.getD (q.1.2.1.getD idx 0) 0) false)
        encQA encBool := by
      refine ComputableInPolyTime.anyWithInput
        (ComputableInPolyTime.range.comp (hp_k.comp hq_p)) ?_
      have hr_q := ComputableInPolyTime.fst encQA encUnary
      have hr_idx := ComputableInPolyTime.snd encQA encUnary
      have hr_p := hq_p.comp hr_q
      have hr_si := ComputableInPolyTime.listGetDWithInput (hp_S.comp hr_p) hr_idx 0
      have hr_hsi := ComputableInPolyTime.listGetDWithInput (hp_hs.comp hr_p) hr_idx 0
      have hr_hi := ComputableInPolyTime.listGetDWithInput (hp_H.comp hr_p) hr_hsi 0
      have hr_adj := ComputableInPolyTime.bitsGetDWithInput (hp_adj.comp hr_p)
        (ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_mul.comp ((hq_a.comp hr_q).prod (hp_n.comp hr_p))).prod
            hr_si)) false
      have hr_pref := ComputableInPolyTime.bitsGetDWithInput (hp_pref.comp hr_p)
        (ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_mul.comp ((hq_a.comp hr_q).prod (hp_m.comp hr_p))).prod
            hr_hi)) false
      exact ComputableInPolyTime.bool_and' hr_adj hr_pref
    exact ComputableInPolyTime.bool_or' hq_oldB hq_any
  simp_rw [sepBuildChildren_eq]
  exact ((hp_A1.prod hp_H1).prod (hp_Fnew.prod hp_Bnew)).prod
    ((hp_A2.prod hp_H2).prod (hp_Fnew.prod hp_Bnew))

theorem computableInPolyTime_sepMergeAlloc :
    ComputableInPolyTime
      (fun p : ((ℕ × (List ℕ × List ℕ)) × (List ℕ × List ℕ)) × (List ℕ × List ℕ) =>
        sepMergeAlloc p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encUnary (encPair (encList encUnary) (encList encUnary)))
        (encPair (encList encUnary) (encList encUnary)))
        (encPair (encList encUnary) (encList encUnary)))
      (encList encUnary) := by
  let encLL := encPair (encList encUnary) (encList encUnary)
  let encNSA := encPair encUnary encLL
  let encL := encPair encNSA encLL
  let encP := encPair encL encLL
  have hp_L := ComputableInPolyTime.fst encL encLL
  have hp_al := ComputableInPolyTime.snd encL encLL
  have hp_nsa := (ComputableInPolyTime.fst encNSA encLL).comp hp_L
  have hp_Hhs := (ComputableInPolyTime.snd encNSA encLL).comp hp_L
  have hp_n := (ComputableInPolyTime.fst encUnary encLL).comp hp_nsa
  have hp_SA := (ComputableInPolyTime.snd encUnary encLL).comp hp_nsa
  have hp_S := (ComputableInPolyTime.fst (encList encUnary) (encList encUnary)).comp hp_SA
  have hp_A1 := (ComputableInPolyTime.snd (encList encUnary) (encList encUnary)).comp hp_SA
  have hp_H := (ComputableInPolyTime.fst (encList encUnary) (encList encUnary)).comp hp_Hhs
  have hp_hs := (ComputableInPolyTime.snd (encList encUnary) (encList encUnary)).comp hp_Hhs
  have hp_al1 := (ComputableInPolyTime.fst (encList encUnary) (encList encUnary)).comp hp_al
  have hp_al2 := (ComputableInPolyTime.snd (encList encUnary) (encList encUnary)).comp hp_al
  simp_rw [sepMergeAlloc_eq]
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hp_n) ?_
  let encQ := encPair encP encUnary
  have hq_p := ComputableInPolyTime.fst encP encUnary
  have hq_a := ComputableInPolyTime.snd encP encUnary
  have hq_krng := ComputableInPolyTime.range.comp
    ((ComputableInPolyTime.length_list encUnary).comp (hp_S.comp hq_p))
  have hq_inS : ComputableInPolyTime
      (fun q : (((ℕ × (List ℕ × List ℕ)) × (List ℕ × List ℕ)) × (List ℕ × List ℕ)) × ℕ =>
        (List.range q.1.1.1.2.1.length).any fun idx =>
          decide (q.1.1.1.2.1.getD idx 0 = q.2)) encQ encBool := by
    refine ComputableInPolyTime.anyWithInput hq_krng ?_
    have hr_q := ComputableInPolyTime.fst encQ encUnary
    have hr_idx := ComputableInPolyTime.snd encQ encUnary
    exact ComputableInPolyTime.unary_beq
      (ComputableInPolyTime.listGetDWithInput ((hp_S.comp hq_p).comp hr_q) hr_idx 0)
      (hq_a.comp hr_q)
  have hq_idxs : ComputableInPolyTime
      (fun q : (((ℕ × (List ℕ × List ℕ)) × (List ℕ × List ℕ)) × (List ℕ × List ℕ)) × ℕ =>
        (List.range q.1.1.1.2.1.length).filter fun idx =>
          decide (q.1.1.1.2.1.getD idx 0 = q.2)) encQ (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput hq_krng ?_
    have hr_q := ComputableInPolyTime.fst encQ encUnary
    have hr_idx := ComputableInPolyTime.snd encQ encUnary
    exact ComputableInPolyTime.unary_beq
      (ComputableInPolyTime.listGetDWithInput ((hp_S.comp hq_p).comp hr_q) hr_idx 0)
      (hq_a.comp hr_q)
  have hq_idx0 := ComputableInPolyTime.listGetDWithInput hq_idxs
    (ComputableInPolyTime.const 0) 0
  have hq_hs0 := ComputableInPolyTime.listGetDWithInput (hp_hs.comp hq_p) hq_idx0 0
  have hq_valS := ComputableInPolyTime.listGetDWithInput (hp_H.comp hq_p) hq_hs0 0
  have hq_inA1 : ComputableInPolyTime
      (fun q : (((ℕ × (List ℕ × List ℕ)) × (List ℕ × List ℕ)) × (List ℕ × List ℕ)) × ℕ =>
        q.1.1.1.2.2.any fun u => decide (u = q.2)) encQ encBool := by
    refine ComputableInPolyTime.anyWithInput (hp_A1.comp hq_p) ?_
    exact ComputableInPolyTime.unary_beq
      (ComputableInPolyTime.snd encQ encUnary)
      (hq_a.comp (ComputableInPolyTime.fst encQ encUnary))
  have hq_val1 := ComputableInPolyTime.listGetDWithInput (hp_al1.comp hq_p) hq_a 0
  have hq_val2 := ComputableInPolyTime.listGetDWithInput (hp_al2.comp hq_p) hq_a 0
  exact hq_inS.ite hq_valS (hq_inA1.ite hq_val1 hq_val2)

/-! ## Polynomial-Time Computability of `mkSepFrame` and `sepInnerStep` -/

theorem computableInPolyTime_mkSepFrame :
    ComputableInPolyTime mkSepFrame encSubInst encSepFrame :=
  ((((ComputableInPolyTime.const 0).prod ComputableInPolyTime.id').prod
    (ComputableInPolyTime.const ((0, ([] : List ℕ)),
      (([] : List ℕ), (([] : List ℕ), ([] : List ℕ)))))).prod
    (ComputableInPolyTime.const ((([] : List ℕ), ([] : List Bool)),
      ((none : Option SepRes), (none : Option SepRes)))))

private theorem computableInPolyTime_sepAdvanceBranch :
    ComputableInPolyTime
      (fun p : (SepFrame × List SepFrame) × Option SepRes => sepAdvanceBranch p.1.1 p.1.2 p.2)
      (encPair (encPair encSepFrame (encList encSepFrame)) (encOption encSepRes))
      encSepStackState := by
  let encFS := encPair encSepFrame (encList encSepFrame)
  let encP := encPair encFS (encOption encSepRes)
  have hp_fs := ComputableInPolyTime.fst encFS (encOption encSepRes)
  have hp_best' := ComputableInPolyTime.snd encFS (encOption encSepRes)
  have hp_fr := (ComputableInPolyTime.fst encSepFrame (encList encSepFrame)).comp hp_fs
  have hp_rest := (ComputableInPolyTime.snd encSepFrame (encList encSepFrame)).comp hp_fs
  have hp_fr1 := (ComputableInPolyTime.fst _ _).comp hp_fr
  have hp_fr2 := (ComputableInPolyTime.snd _ _).comp hp_fr
  have hp_phsub := (ComputableInPolyTime.fst _ _).comp hp_fr1
  have hp_sepData := (ComputableInPolyTime.snd _ _).comp hp_fr1
  have hp_sub := (ComputableInPolyTime.snd encUnary encSubInst).comp hp_phsub
  have hp_A := (ComputableInPolyTime.fst (encList encUnary) (encList encUnary)).comp
    ((ComputableInPolyTime.fst _ _).comp hp_sub)
  have hp_s := (ComputableInPolyTime.length_list encUnary).comp hp_A
  have hp_br := (ComputableInPolyTime.fst (encPair (encList encUnary) encBits) _).comp hp_fr2
  have hnext := computableInPolyTime_nextVcPair.comp (hp_s.prod hp_br)
  simp_rw [sepAdvanceBranch_eq]
  refine ComputableInPolyTime.optionElimWithInput hnext (hp_rest.prod hp_best') ?_
  have hq_p := ComputableInPolyTime.fst encP (encPair (encList encUnary) encBits)
  have hq_br' := ComputableInPolyTime.snd encP (encPair (encList encUnary) encBits)
  have hq_fr' : ComputableInPolyTime
      (fun q : ((SepFrame × List SepFrame) × Option SepRes) × (List ℕ × List Bool) =>
        ((((1, q.1.1.1.1.1.2), q.1.1.1.1.2), (q.2, (q.1.2, (none : Option SepRes))))))
      (encPair encP (encPair (encList encUnary) encBits)) encSepFrame :=
    ((((ComputableInPolyTime.const 1).prod (hp_sub.comp hq_p)).prod (hp_sepData.comp hq_p)).prod
      (hq_br'.prod ((hp_best'.comp hq_p).prod (ComputableInPolyTime.const (none : Option SepRes)))))
  exact (ComputableInPolyTime.cons' hq_fr' (hp_rest.comp hq_p)).prod
    (ComputableInPolyTime.const (none : Option SepRes))

private def sepMergeEval (p : (GHAInstance.RawGHA × SubInst) × List ℕ) : SepRes :=
  ((rawSubAnnotatedEnvy p.1.1 p.1.2 p.2, rawSubHappy p.1.1 p.1.2 p.2), p.2)

private theorem computableInPolyTime_sepMergeEval :
    ComputableInPolyTime sepMergeEval
      (encPair (encPair GHAInstance.encRawGHA encSubInst) (encList encUnary)) encSepRes :=
  (computableInPolyTime_rawSubAnnotatedEnvy.prod computableInPolyTime_rawSubHappy).prod
    (ComputableInPolyTime.snd _ _)

private theorem computableInPolyTime_sepPhase3Inner :
    ComputableInPolyTime
      (fun q : ((GHAInstance.RawGHA × SepStackState) × SepRes) × SepRes =>
        let fr := q.1.1.2.1.getD 0 defaultSepFrame
        let sub := fr.1.1.2
        let alloc := sepMergeAlloc q.1.1.1.1.1 fr.1.2.2.1 fr.1.2.2.2.1 sub.1.2 fr.2.1.1
          q.2.2 q.1.2.2
        betterOHHAAN fr.2.2.1
          (some ((rawSubAnnotatedEnvy q.1.1.1 sub alloc, rawSubHappy q.1.1.1 sub alloc), alloc)))
      (encPair (encPair (encPair GHAInstance.encRawGHA encSepStackState) encSepRes) encSepRes)
      (encOption encSepRes) := by
  let encP := encPair GHAInstance.encRawGHA encSepStackState
  let encQ2 := encPair encP encSepRes
  let encQ1 := encPair encQ2 encSepRes
  have hq1_p : ComputableInPolyTime
      (fun q : ((GHAInstance.RawGHA × SepStackState) × SepRes) × SepRes => q.1.1) encQ1 encP :=
    (ComputableInPolyTime.fst encP encSepRes).comp (ComputableInPolyTime.fst encQ2 encSepRes)
  have hq1_r2 : ComputableInPolyTime
      (fun q : ((GHAInstance.RawGHA × SepStackState) × SepRes) × SepRes => q.1.2)
      encQ1 encSepRes :=
    (ComputableInPolyTime.snd encP encSepRes).comp (ComputableInPolyTime.fst encQ2 encSepRes)
  have hq1_r1 : ComputableInPolyTime
      (fun q : ((GHAInstance.RawGHA × SepStackState) × SepRes) × SepRes => q.2) encQ1 encSepRes :=
    ComputableInPolyTime.snd encQ2 encSepRes
  have hraw : ComputableInPolyTime
      (fun q : ((GHAInstance.RawGHA × SepStackState) × SepRes) × SepRes => q.1.1.1)
      encQ1 GHAInstance.encRawGHA := (ComputableInPolyTime.fst _ _).comp hq1_p
  have hn : ComputableInPolyTime
      (fun q : ((GHAInstance.RawGHA × SepStackState) × SepRes) × SepRes => q.1.1.1.1.1)
      encQ1 encUnary :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hraw)
  have hstk : ComputableInPolyTime
      (fun q : ((GHAInstance.RawGHA × SepStackState) × SepRes) × SepRes => q.1.1.2.1)
      encQ1 (encList encSepFrame) :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hq1_p)
  have hfr : ComputableInPolyTime
      (fun q : ((GHAInstance.RawGHA × SepStackState) × SepRes) × SepRes =>
        q.1.1.2.1.getD 0 defaultSepFrame) encQ1 encSepFrame :=
    ComputableInPolyTime.listGetDWithInput hstk (ComputableInPolyTime.const 0) defaultSepFrame
  have hfr1 := (ComputableInPolyTime.fst _ _).comp hfr
  have hfr2 := (ComputableInPolyTime.snd _ _).comp hfr
  have hsub : ComputableInPolyTime
      (fun q : ((GHAInstance.RawGHA × SepStackState) × SepRes) × SepRes =>
        (q.1.1.2.1.getD 0 defaultSepFrame).1.1.2) encQ1 encSubInst :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hfr1)
  have hH : ComputableInPolyTime
      (fun q : ((GHAInstance.RawGHA × SepStackState) × SepRes) × SepRes =>
        (q.1.1.2.1.getD 0 defaultSepFrame).1.1.2.1.2) encQ1 (encList encUnary) :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hsub)
  have hsep := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hfr1)
  have hS : ComputableInPolyTime
      (fun q : ((GHAInstance.RawGHA × SepStackState) × SepRes) × SepRes =>
        (q.1.1.2.1.getD 0 defaultSepFrame).1.2.2.1) encQ1 (encList encUnary) :=
    (ComputableInPolyTime.fst _ _).comp hsep
  have hA1 : ComputableInPolyTime
      (fun q : ((GHAInstance.RawGHA × SepStackState) × SepRes) × SepRes =>
        (q.1.1.2.1.getD 0 defaultSepFrame).1.2.2.2.1) encQ1 (encList encUnary) :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hsep)
  have hhs : ComputableInPolyTime
      (fun q : ((GHAInstance.RawGHA × SepStackState) × SepRes) × SepRes =>
        (q.1.1.2.1.getD 0 defaultSepFrame).2.1.1) encQ1 (encList encUnary) :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hfr2)
  have hbest : ComputableInPolyTime
      (fun q : ((GHAInstance.RawGHA × SepStackState) × SepRes) × SepRes =>
        (q.1.1.2.1.getD 0 defaultSepFrame).2.2.1) encQ1 (encOption encSepRes) :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hfr2)
  have hal1 : ComputableInPolyTime
      (fun q : ((GHAInstance.RawGHA × SepStackState) × SepRes) × SepRes => q.2.2)
      encQ1 (encList encUnary) := (ComputableInPolyTime.snd _ _).comp hq1_r1
  have hal2 : ComputableInPolyTime
      (fun q : ((GHAInstance.RawGHA × SepStackState) × SepRes) × SepRes => q.1.2.2)
      encQ1 (encList encUnary) := (ComputableInPolyTime.snd _ _).comp hq1_r2
  have hal := computableInPolyTime_sepMergeAlloc.comp
    ((((hn.prod (hS.prod hA1)).prod (hH.prod hhs))).prod (hal1.prod hal2))
  have hcand := (ComputableInPolyTime.optionSome encSepRes).comp
    (computableInPolyTime_sepMergeEval.comp ((hraw.prod hsub).prod hal))
  have hres := computableInPolyTime_betterOHHAAN_unary.comp (hbest.prod hcand)
  have heq :
      (fun q : ((GHAInstance.RawGHA × SepStackState) × SepRes) × SepRes =>
        betterOHHAAN (q.1.1.2.1.getD 0 defaultSepFrame).2.2.1
          (some (sepMergeEval ((q.1.1.1, (q.1.1.2.1.getD 0 defaultSepFrame).1.1.2),
            sepMergeAlloc q.1.1.1.1.1 (q.1.1.2.1.getD 0 defaultSepFrame).1.2.2.1
              (q.1.1.2.1.getD 0 defaultSepFrame).1.2.2.2.1
              (q.1.1.2.1.getD 0 defaultSepFrame).1.1.2.1.2
              (q.1.1.2.1.getD 0 defaultSepFrame).2.1.1 q.2.2 q.1.2.2)))) =
      (fun q : ((GHAInstance.RawGHA × SepStackState) × SepRes) × SepRes =>
        let fr := q.1.1.2.1.getD 0 defaultSepFrame
        let sub := fr.1.1.2
        let alloc := sepMergeAlloc q.1.1.1.1.1 fr.1.2.2.1 fr.1.2.2.2.1 sub.1.2 fr.2.1.1
          q.2.2 q.1.2.2
        betterOHHAAN fr.2.2.1
          (some ((rawSubAnnotatedEnvy q.1.1.1 sub alloc, rawSubHappy q.1.1.1 sub alloc), alloc))) :=
    by funext q; rfl
  exact heq ▸ hres

private theorem computableInPolyTime_sepPhase3Best :
    ComputableInPolyTime
      (fun p : GHAInstance.RawGHA × SepStackState =>
        let fr := p.2.1.getD 0 defaultSepFrame
        let sub := fr.1.1.2
        let best := fr.2.2.1
        p.2.2.elim best fun r2 =>
          fr.2.2.2.elim best fun r1 =>
            let alloc := sepMergeAlloc p.1.1.1 fr.1.2.2.1 fr.1.2.2.2.1 sub.1.2 fr.2.1.1 r1.2 r2.2
            betterOHHAAN best
              (some ((rawSubAnnotatedEnvy p.1 sub alloc, rawSubHappy p.1 sub alloc), alloc)))
      (encPair GHAInstance.encRawGHA encSepStackState) (encOption encSepRes) := by
  let encP := encPair GHAInstance.encRawGHA encSepStackState
  have hp_ss := ComputableInPolyTime.snd GHAInstance.encRawGHA encSepStackState
  have hp_stk := (ComputableInPolyTime.fst (encList encSepFrame) (encOption encSepRes)).comp hp_ss
  have hp_ret := (ComputableInPolyTime.snd (encList encSepFrame) (encOption encSepRes)).comp hp_ss
  have hp_fr := ComputableInPolyTime.listGetDWithInput hp_stk (ComputableInPolyTime.const 0)
    defaultSepFrame
  have hp_opts := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hp_fr)
  have hp_best := (ComputableInPolyTime.fst (encOption encSepRes) (encOption encSepRes)).comp
    hp_opts
  have hp_res1 := (ComputableInPolyTime.snd (encOption encSepRes) (encOption encSepRes)).comp
    hp_opts
  refine ComputableInPolyTime.optionElimWithInput hp_ret hp_best ?_
  have hq2_p := ComputableInPolyTime.fst encP encSepRes
  exact ComputableInPolyTime.optionElimWithInput (hp_res1.comp hq2_p) (hp_best.comp hq2_p)
    computableInPolyTime_sepPhase3Inner

private theorem computableInPolyTime_sepInnerStep_phase3 :
    ComputableInPolyTime
      (fun p : GHAInstance.RawGHA × SepStackState =>
        let fr := p.2.1.getD 0 defaultSepFrame
        let rest := p.2.1.drop 1
        let sub := fr.1.1.2
        let best := fr.2.2.1
        let best' := p.2.2.elim best fun r2 =>
          fr.2.2.2.elim best fun r1 =>
            let alloc := sepMergeAlloc p.1.1.1 fr.1.2.2.1 fr.1.2.2.2.1 sub.1.2 fr.2.1.1 r1.2 r2.2
            betterOHHAAN best
              (some ((rawSubAnnotatedEnvy p.1 sub alloc, rawSubHappy p.1 sub alloc), alloc))
        sepAdvanceBranch fr rest best')
      (encPair GHAInstance.encRawGHA encSepStackState) encSepStackState := by
  let encP := encPair GHAInstance.encRawGHA encSepStackState
  have hp_stk : ComputableInPolyTime (fun p : GHAInstance.RawGHA × SepStackState => p.2.1)
      encP (encList encSepFrame) :=
    (ComputableInPolyTime.fst (encList encSepFrame) (encOption encSepRes)).comp
      (ComputableInPolyTime.snd GHAInstance.encRawGHA encSepStackState)
  have hp_fr : ComputableInPolyTime
      (fun p : GHAInstance.RawGHA × SepStackState => p.2.1.getD 0 defaultSepFrame)
      encP encSepFrame :=
    ComputableInPolyTime.listGetDWithInput hp_stk (ComputableInPolyTime.const 0) defaultSepFrame
  have hp_rest : ComputableInPolyTime
      (fun p : GHAInstance.RawGHA × SepStackState => p.2.1.drop 1)
      encP (encList encSepFrame) :=
    ComputableInPolyTime.listDropWithInput hp_stk (ComputableInPolyTime.const 1)
  have hcomp := computableInPolyTime_sepAdvanceBranch.comp
    ((hp_fr.prod hp_rest).prod computableInPolyTime_sepPhase3Best)
  refine Eq.mp ?_ hcomp
  congr 1

theorem computableInPolyTime_sepInnerStep :
    ComputableInPolyTime (fun p : GHAInstance.RawGHA × SepStackState => sepInnerStep p.1 p.2)
      (encPair GHAInstance.encRawGHA encSepStackState) encSepStackState := by
  let encP := encPair GHAInstance.encRawGHA encSepStackState
  have hp_raw : ComputableInPolyTime (fun p : GHAInstance.RawGHA × SepStackState => p.1)
      encP GHAInstance.encRawGHA :=
    ComputableInPolyTime.fst GHAInstance.encRawGHA encSepStackState
  have hp_ss : ComputableInPolyTime (fun p : GHAInstance.RawGHA × SepStackState => p.2)
      encP encSepStackState :=
    ComputableInPolyTime.snd GHAInstance.encRawGHA encSepStackState
  have hp_stk : ComputableInPolyTime (fun p : GHAInstance.RawGHA × SepStackState => p.2.1)
      encP (encList encSepFrame) :=
    (ComputableInPolyTime.fst (encList encSepFrame) (encOption encSepRes)).comp hp_ss
  have hp_ret : ComputableInPolyTime (fun p : GHAInstance.RawGHA × SepStackState => p.2.2)
      encP (encOption encSepRes) :=
    (ComputableInPolyTime.snd (encList encSepFrame) (encOption encSepRes)).comp hp_ss
  have hp_n : ComputableInPolyTime (fun p : GHAInstance.RawGHA × SepStackState => p.1.1.1)
      encP encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp
      ((ComputableInPolyTime.fst (encPair encUnary encUnary) (encPair encBits encBits)).comp hp_raw)
  have hp_adj : ComputableInPolyTime (fun p : GHAInstance.RawGHA × SepStackState => p.1.2.1)
      encP encBits :=
    (ComputableInPolyTime.fst encBits encBits).comp
      ((ComputableInPolyTime.snd (encPair encUnary encUnary) (encPair encBits encBits)).comp hp_raw)
  have hp_empty : ComputableInPolyTime
      (fun p : GHAInstance.RawGHA × SepStackState => p.2.1.isEmpty) encP encBool :=
    (ComputableInPolyTime.listIsEmpty' encSepFrame).comp hp_stk
  have hp_fr : ComputableInPolyTime
      (fun p : GHAInstance.RawGHA × SepStackState => p.2.1.getD 0 defaultSepFrame)
      encP encSepFrame :=
    ComputableInPolyTime.listGetDWithInput hp_stk (ComputableInPolyTime.const 0) defaultSepFrame
  have hp_rest : ComputableInPolyTime
      (fun p : GHAInstance.RawGHA × SepStackState => p.2.1.drop 1) encP (encList encSepFrame) :=
    ComputableInPolyTime.listDropWithInput hp_stk (ComputableInPolyTime.const 1)
  have hp_fr1 := (ComputableInPolyTime.fst _ _).comp hp_fr
  have hp_fr2 := (ComputableInPolyTime.snd _ _).comp hp_fr
  have hp_phsub := (ComputableInPolyTime.fst _ _).comp hp_fr1
  have hp_sepData := (ComputableInPolyTime.snd _ _).comp hp_fr1
  have hp_phase : ComputableInPolyTime
      (fun p : GHAInstance.RawGHA × SepStackState => (p.2.1.getD 0 defaultSepFrame).1.1.1)
      encP encUnary := (ComputableInPolyTime.fst encUnary encSubInst).comp hp_phsub
  have hp_sub : ComputableInPolyTime
      (fun p : GHAInstance.RawGHA × SepStackState => (p.2.1.getD 0 defaultSepFrame).1.1.2)
      encP encSubInst := (ComputableInPolyTime.snd encUnary encSubInst).comp hp_phsub
  have hp_AH := (ComputableInPolyTime.fst _ _).comp hp_sub
  have hp_A : ComputableInPolyTime
      (fun p : GHAInstance.RawGHA × SepStackState => (p.2.1.getD 0 defaultSepFrame).1.1.2.1.1)
      encP (encList encUnary) :=
    (ComputableInPolyTime.fst (encList encUnary) (encList encUnary)).comp hp_AH
  have hp_H : ComputableInPolyTime
      (fun p : GHAInstance.RawGHA × SepStackState => (p.2.1.getD 0 defaultSepFrame).1.1.2.1.2)
      encP (encList encUnary) :=
    (ComputableInPolyTime.snd (encList encUnary) (encList encUnary)).comp hp_AH
  have hp_s : ComputableInPolyTime
      (fun p : GHAInstance.RawGHA × SepStackState =>
        (p.2.1.getD 0 defaultSepFrame).1.1.2.1.1.length) encP encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp hp_A
  have hp_kds := (ComputableInPolyTime.fst _ _).comp hp_sepData
  have hp_sep := (ComputableInPolyTime.snd _ _).comp hp_sepData
  have hp_k : ComputableInPolyTime
      (fun p : GHAInstance.RawGHA × SepStackState => (p.2.1.getD 0 defaultSepFrame).1.2.1.1)
      encP encUnary := (ComputableInPolyTime.fst encUnary (encList encUnary)).comp hp_kds
  have hp_ds : ComputableInPolyTime
      (fun p : GHAInstance.RawGHA × SepStackState => (p.2.1.getD 0 defaultSepFrame).1.2.1.2)
      encP (encList encUnary) := (ComputableInPolyTime.snd encUnary (encList encUnary)).comp hp_kds
  have hp_S : ComputableInPolyTime
      (fun p : GHAInstance.RawGHA × SepStackState => (p.2.1.getD 0 defaultSepFrame).1.2.2.1)
      encP (encList encUnary) := (ComputableInPolyTime.fst (encList encUnary) _).comp hp_sep
  have hp_A12 := (ComputableInPolyTime.snd (encList encUnary) _).comp hp_sep
  have hp_A1 : ComputableInPolyTime
      (fun p : GHAInstance.RawGHA × SepStackState => (p.2.1.getD 0 defaultSepFrame).1.2.2.2.1)
      encP (encList encUnary) :=
    (ComputableInPolyTime.fst (encList encUnary) (encList encUnary)).comp hp_A12
  have hp_A2 : ComputableInPolyTime
      (fun p : GHAInstance.RawGHA × SepStackState => (p.2.1.getD 0 defaultSepFrame).1.2.2.2.2)
      encP (encList encUnary) :=
    (ComputableInPolyTime.snd (encList encUnary) (encList encUnary)).comp hp_A12
  have hp_br : ComputableInPolyTime
      (fun p : GHAInstance.RawGHA × SepStackState => (p.2.1.getD 0 defaultSepFrame).2.1)
      encP (encPair (encList encUnary) encBits) := (ComputableInPolyTime.fst _ _).comp hp_fr2
  have hp_hs : ComputableInPolyTime
      (fun p : GHAInstance.RawGHA × SepStackState => (p.2.1.getD 0 defaultSepFrame).2.1.1)
      encP (encList encUnary) := (ComputableInPolyTime.fst (encList encUnary) encBits).comp hp_br
  have hp_bs : ComputableInPolyTime
      (fun p : GHAInstance.RawGHA × SepStackState => (p.2.1.getD 0 defaultSepFrame).2.1.2)
      encP encBits := (ComputableInPolyTime.snd (encList encUnary) encBits).comp hp_br
  have hp_opts := (ComputableInPolyTime.snd _ _).comp hp_fr2
  have hp_best : ComputableInPolyTime
      (fun p : GHAInstance.RawGHA × SepStackState => (p.2.1.getD 0 defaultSepFrame).2.2.1)
      encP (encOption encSepRes) :=
    (ComputableInPolyTime.fst (encOption encSepRes) (encOption encSepRes)).comp hp_opts
  have hp_res1 : ComputableInPolyTime
      (fun p : GHAInstance.RawGHA × SepStackState => (p.2.1.getD 0 defaultSepFrame).2.2.2)
      encP (encOption encSepRes) :=
    (ComputableInPolyTime.snd (encOption encSepRes) (encOption encSepRes)).comp hp_opts
  have hmk := computableInPolyTime_mkSepFrame
  -- Base case `s = 0`:
  have hBase : ComputableInPolyTime
      (fun p : GHAInstance.RawGHA × SepStackState =>
        (p.2.1.drop 1, some ((0, 0), List.replicate p.1.1.1 0)))
      encP encSepStackState :=
    hp_rest.prod ((ComputableInPolyTime.optionSome encSepRes).comp
      ((ComputableInPolyTime.const (0, 0)).prod
        (ComputableInPolyTime.replicate hp_n (ComputableInPolyTime.const 0))))
  -- Phase 0:
  have hPhase0 : ComputableInPolyTime
      (fun p : GHAInstance.RawGHA × SepStackState =>
        let fr := p.2.1.getD 0 defaultSepFrame
        let rest := p.2.1.drop 1
        let sub := fr.1.1.2
        let A_sub := sub.1.1
        let s := A_sub.length
        let k := fr.1.2.1.1
        let ds := fr.1.2.1.2
        let S := sepExtractS A_sub k ds
        (rawFindBalancedSplit p.1.1.1 p.1.2.1 A_sub S).elim
          ((nextDigits s ds).elim
            (if decide (k < s) then
              ((((0, sub), ((k + 1, List.replicate (k + 1) 0), fr.1.2.2)), fr.2) :: rest, none)
            else (rest, none))
            (fun ds' => ((((0, sub), ((k, ds'), fr.1.2.2)), fr.2) :: rest, none)))
          (fun sp =>
            ((((1, sub), ((k, ds), (S, sp))),
              ((List.replicate S.length 0, List.replicate s false), (none, none))) :: rest, none)))
      encP encSepStackState := by
    have hS_ext := computableInPolyTime_sepExtractS.comp ((hp_A.prod hp_k).prod hp_ds)
    have hsp := computableInPolyTime_rawFindBalancedSplit.comp
      (((hp_n.prod hp_adj).prod hp_A).prod hS_ext)
    refine ComputableInPolyTime.optionElimWithInput hsp ?_ ?_
    · have hnd := computableInPolyTime_nextDigits.comp (hp_s.prod hp_ds)
      refine ComputableInPolyTime.optionElimWithInput hnd ?_ ?_
      · have hk1 := ComputableInPolyTime.unary_add.comp (hp_k.prod (ComputableInPolyTime.const 1))
        have hrep := ComputableInPolyTime.replicate hk1
          (ComputableInPolyTime.const (encOut := encUnary) 0)
        have hfr_k1 : ComputableInPolyTime
            (fun p : GHAInstance.RawGHA × SepStackState =>
              let fr := p.2.1.getD 0 defaultSepFrame
              (((0, fr.1.1.2), ((fr.1.2.1.1 + 1, List.replicate (fr.1.2.1.1 + 1) 0), fr.1.2.2)),
                fr.2)) encP encSepFrame :=
          ((((ComputableInPolyTime.const 0).prod hp_sub).prod ((hk1.prod hrep).prod hp_sep)).prod
            hp_fr2)
        exact (ComputableInPolyTime.unary_lt' hp_k hp_s).ite
          ((ComputableInPolyTime.cons' hfr_k1 hp_rest).prod
            (ComputableInPolyTime.const (none : Option SepRes)))
          (hp_rest.prod (ComputableInPolyTime.const (none : Option SepRes)))
      · have hq_p := ComputableInPolyTime.fst encP (encList encUnary)
        have hq_ds' := ComputableInPolyTime.snd encP (encList encUnary)
        have hfr_ds' : ComputableInPolyTime
            (fun q : (GHAInstance.RawGHA × SepStackState) × List ℕ =>
              let fr := q.1.2.1.getD 0 defaultSepFrame
              (((0, fr.1.1.2), ((fr.1.2.1.1, q.2), fr.1.2.2)), fr.2))
            (encPair encP (encList encUnary)) encSepFrame :=
          ((((ComputableInPolyTime.const 0).prod (hp_sub.comp hq_p)).prod
            (((hp_k.comp hq_p).prod hq_ds').prod (hp_sep.comp hq_p))).prod (hp_fr2.comp hq_p))
        exact (ComputableInPolyTime.cons' hfr_ds' (hp_rest.comp hq_p)).prod
          (ComputableInPolyTime.const (none : Option SepRes))
    · have hq_p := ComputableInPolyTime.fst encP (encPair (encList encUnary) (encList encUnary))
      have hq_sp := ComputableInPolyTime.snd encP (encPair (encList encUnary) (encList encUnary))
      have hq_S := hS_ext.comp hq_p
      have hq_hs0 := ComputableInPolyTime.replicate
        ((ComputableInPolyTime.length_list encUnary).comp hq_S)
        (ComputableInPolyTime.const (encOut := encUnary) 0)
      have hq_bs0 := (bits_encList_polyTime encBool).2.comp
        (ComputableInPolyTime.replicate (hp_s.comp hq_p) (ComputableInPolyTime.const false))
      have hfr_ph1 : ComputableInPolyTime
          (fun q : (GHAInstance.RawGHA × SepStackState) × (List ℕ × List ℕ) =>
            let fr := q.1.2.1.getD 0 defaultSepFrame
            let sub := fr.1.1.2
            let S := sepExtractS sub.1.1 fr.1.2.1.1 fr.1.2.1.2
            (((1, sub), ((fr.1.2.1.1, fr.1.2.1.2), (S, q.2))),
              ((List.replicate S.length 0, List.replicate sub.1.1.length false),
                ((none : Option SepRes), (none : Option SepRes)))))
          (encPair encP (encPair (encList encUnary) (encList encUnary))) encSepFrame :=
        ((((ComputableInPolyTime.const 1).prod (hp_sub.comp hq_p)).prod
          ((hp_kds.comp hq_p).prod (hq_S.prod hq_sp))).prod
          ((hq_hs0.prod hq_bs0).prod
            (ComputableInPolyTime.const ((none : Option SepRes), (none : Option SepRes)))))
      exact (ComputableInPolyTime.cons' hfr_ph1 (hp_rest.comp hq_p)).prod
        (ComputableInPolyTime.const (none : Option SepRes))
  -- Phase 1:
  have hCh := computableInPolyTime_sepBuildChildren.comp
    (((hp_raw.prod hp_sub).prod hp_sep).prod hp_br)
  have hCh1 := (ComputableInPolyTime.fst encSubInst encSubInst).comp hCh
  have hCh2 := (ComputableInPolyTime.snd encSubInst encSubInst).comp hCh
  have hAdvBest := computableInPolyTime_sepAdvanceBranch.comp ((hp_fr.prod hp_rest).prod hp_best)
  have hPhase1 : ComputableInPolyTime
      (fun p : GHAInstance.RawGHA × SepStackState =>
        let fr := p.2.1.getD 0 defaultSepFrame
        let rest := p.2.1.drop 1
        let sub := fr.1.1.2
        if sepBranchValid p.1 sub fr.1.2.2.1 fr.1.2.2.2.1 fr.2.1.1 fr.2.1.2 then
          let ch := sepBuildChildren p.1 sub fr.1.2.2.1 fr.1.2.2.2.1 fr.1.2.2.2.2 fr.2.1.1 fr.2.1.2
          (mkSepFrame ch.1 :: (((2, sub), fr.1.2), fr.2) :: rest, none)
        else sepAdvanceBranch fr rest fr.2.2.1)
      encP encSepStackState := by
    have hbv := computableInPolyTime_sepBranchValid.comp
      (((hp_raw.prod hp_sub).prod (hp_S.prod hp_A1)).prod hp_br)
    have hfr2 : ComputableInPolyTime
        (fun p : GHAInstance.RawGHA × SepStackState =>
          let fr := p.2.1.getD 0 defaultSepFrame
          (((2, fr.1.1.2), fr.1.2), fr.2)) encP encSepFrame :=
      ((((ComputableInPolyTime.const 2).prod hp_sub).prod hp_sepData).prod hp_fr2)
    have hpush1 := (ComputableInPolyTime.cons' (hmk.comp hCh1)
      (ComputableInPolyTime.cons' hfr2 hp_rest)).prod
      (ComputableInPolyTime.const (encOut := encOption encSepRes) (none : Option SepRes))
    exact hbv.ite hpush1 hAdvBest
  -- Phase 2:
  have hPhase2 : ComputableInPolyTime
      (fun p : GHAInstance.RawGHA × SepStackState =>
        let fr := p.2.1.getD 0 defaultSepFrame
        let rest := p.2.1.drop 1
        let sub := fr.1.1.2
        p.2.2.elim
          (sepAdvanceBranch fr rest fr.2.2.1)
          (fun r1 =>
            let ch := sepBuildChildren p.1 sub fr.1.2.2.1 fr.1.2.2.2.1 fr.1.2.2.2.2
              fr.2.1.1 fr.2.1.2
            (mkSepFrame ch.2 :: (((3, sub), fr.1.2), (fr.2.1, (fr.2.2.1, some r1))) :: rest,
              none)))
      encP encSepStackState := by
    refine ComputableInPolyTime.optionElimWithInput hp_ret hAdvBest ?_
    have hq_p := ComputableInPolyTime.fst encP encSepRes
    have hq_r1 := ComputableInPolyTime.snd encP encSepRes
    have hfr3 : ComputableInPolyTime
        (fun q : (GHAInstance.RawGHA × SepStackState) × SepRes =>
          let fr := q.1.2.1.getD 0 defaultSepFrame
          (((3, fr.1.1.2), fr.1.2), (fr.2.1, (fr.2.2.1, some q.2))))
        (encPair encP encSepRes) encSepFrame :=
      ((((ComputableInPolyTime.const 3).prod (hp_sub.comp hq_p)).prod (hp_sepData.comp hq_p)).prod
        ((hp_br.comp hq_p).prod
          ((hp_best.comp hq_p).prod ((ComputableInPolyTime.optionSome encSepRes).comp hq_r1))))
    exact (ComputableInPolyTime.cons' (hmk.comp (hCh2.comp hq_p))
      (ComputableInPolyTime.cons' hfr3 (hp_rest.comp hq_p))).prod
      (ComputableInPolyTime.const (none : Option SepRes))
  simp_rw [sepInnerStep_eq]
  exact hp_empty.ite hp_ss
    ((ComputableInPolyTime.unary_beq hp_s (ComputableInPolyTime.const 0)).ite hBase
      ((ComputableInPolyTime.unary_beq hp_phase (ComputableInPolyTime.const 0)).ite hPhase0
        ((ComputableInPolyTime.unary_beq hp_phase (ComputableInPolyTime.const 1)).ite hPhase1
          ((ComputableInPolyTime.unary_beq hp_phase (ComputableInPolyTime.const 2)).ite
            hPhase2 computableInPolyTime_sepInnerStep_phase3))))

end Papers.arxiv_2505_00296
