module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyan Akmal, Tomohiro Koana, "Graph
   Coloring Below Guarantees via Co-Triangle Packing", arXiv:2509.12347,
   https://arxiv.org/abs/2509.12347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12347.ModulatorVerifier

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Tape Complexity of the Single-Type Modulator Polynomial Evaluator

This module establishes the `O((|allVals| + 2^p) · poly)` multi-tape Turing machine complexity of
`buildModEntry` and `buildModMatrixFlat` (`ModulatorVerifier.lean`) with zero `4^p` blowup.
-/

public section

namespace Papers.arxiv_2509_12347

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Matrix Entry Complexity (`buildModEntry`) -/

private def posModEntry (G : Graph) (S Vbar : List ℕ) (q p twoP N : ℕ)
    (cliqueTab allVals : List ℕ) (a b : ℕ) : List ℕ :=
  let msk := auxTargetMask G S Vbar a b
  let masked := zipTab (fun r s => r * s) p cliqueTab (maskTable msk)
  zipTab (fun r s => (r * s) % q) p masked (sliceList ((a * N + b) * twoP) twoP allVals)

private lemma computableInO_posModEntry :
    ∃ d, ComputableInO
      (fun x : MatBuildIn × (ℕ × ℕ) =>
        posModEntry x.1.1.1.1 x.1.1.1.2.1 x.1.1.1.2.2 x.1.1.2.1.1 x.1.1.2.1.2
          x.1.1.2.2.1 x.1.1.2.2.2 x.1.2.1 x.1.2.2 x.2.1 x.2.2)
      (encPair
        (encPair
          (encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
            (encPair (encPair encNat encUnary) (encPair encNat encUnary)))
          (encPair (encList encNat) (encList encNat)))
        (encPair encUnary encUnary))
      (encList encNat)
      (fun x => (x.1.2.1.length + x.1.2.2.length + 2 ^ x.1.1.2.1.2 + 2 ^ x.1.1.1.2.1.length + 1) *
        ((encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
            (encPair (encPair encNat encUnary) (encPair encNat encUnary)) x.1.1).length +
          x.2.1 + x.2.2 + (encNat x.1.2.1.length).length + (encNat x.1.2.2.length).length +
          listMax (fun n => (encNat n).length) x.1.2.1 +
          listMax (fun n => (encNat n).length) x.1.2.2 + 1) ^ d)
      (fun x => (x.1.2.1.length + x.1.2.2.length + 2 ^ x.1.1.2.1.2 + 2 ^ x.1.1.1.2.1.length + 1) *
        ((encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
            (encPair (encPair encNat encUnary) (encPair encNat encUnary)) x.1.1).length +
          x.2.1 + x.2.2 + (encNat x.1.2.1.length).length + (encNat x.1.2.2.length).length +
          listMax (fun n => (encNat n).length) x.1.2.1 +
          listMax (fun n => (encNat n).length) x.1.2.2 + 1) ^ d) := by
  let encCfg := encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
    (encPair (encPair encNat encUnary) (encPair encNat encUnary))
  let encTabs := encPair (encList encNat) (encList encNat)
  let encUV := encPair encUnary encUnary
  let encIn := encPair (encPair encCfg encTabs) encUV
  let encSmall := encPair encCfg encUV
  have hsmall : ComputableInO (fun x : MatBuildIn × (ℕ × ℕ) => (x.1.1, x.2)) encIn encSmall
      (fun x => (encIn x).length) (fun x => (encIn x).length) :=
    mono_same (((ComputableInO.fst encCfg encTabs).comp
      (ComputableInO.fst (encPair encCfg encTabs) encUV)).prod
      (ComputableInO.snd (encPair encCfg encTabs) encUV)) 8 fun x => by
      dsimp only [Function.comp_def, encIn]; rw [length_encPair]; omega
  have hcl : ComputableInO (fun x : MatBuildIn × (ℕ × ℕ) => x.1.2.1) encIn (encList encNat)
      (fun x => (encIn x).length) (fun x => (encIn x).length) :=
    mono_same ((ComputableInO.fst (encList encNat) (encList encNat)).comp
      ((ComputableInO.snd encCfg encTabs).comp
        (ComputableInO.fst (encPair encCfg encTabs) encUV))) 8 fun x => by
      dsimp only [Function.comp_def, encIn, encTabs]; rw [length_encPair, length_encPair]; omega
  have hall : ComputableInO (fun x : MatBuildIn × (ℕ × ℕ) => x.1.2.2) encIn (encList encNat)
      (fun x => (encIn x).length) (fun x => (encIn x).length) :=
    mono_same ((ComputableInO.snd (encList encNat) (encList encNat)).comp
      ((ComputableInO.snd encCfg encTabs).comp
        (ComputableInO.fst (encPair encCfg encTabs) encUV))) 8 fun x => by
      dsimp only [Function.comp_def, encIn, encTabs]; rw [length_encPair, length_encPair]; omega
  have hmsk_p : ComputableInPolyTime
      (fun s : ((Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ) =>
        auxTargetMask s.1.1.1 s.1.1.2.1 s.1.1.2.2 s.2.1 s.2.2) encSmall (encList encBool) :=
    polyTime_auxTargetMask.comp (((fst _ _).comp (fst _ _)).pair (snd _ _))
  have hN_p : ComputableInPolyTime
      (fun s : ((Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ) => s.1.2.2.2)
      encSmall encUnary := (snd _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _)))
  have h2p_p : ComputableInPolyTime
      (fun s : ((Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ) => s.1.2.2.1)
      encSmall encNat := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _)))
  have hu_p : ComputableInPolyTime
      (fun s : ((Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ) => s.2.1)
      encSmall encUnary := (fst _ _).comp (snd _ _)
  have hv_p : ComputableInPolyTime
      (fun s : ((Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ) => s.2.2)
      encSmall encUnary := (snd _ _).comp (snd _ _)
  have hslice_p : ComputableInPolyTime
      (fun s : ((Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ) =>
        ((s.2.1 * s.1.2.2.2 + s.2.2) * s.1.2.2.1, s.1.2.2.1)) encSmall (encPair encNat encNat) :=
    (ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hu_p hN_p) hv_p))
      h2p_p).pair h2p_p
  have hP_p : ComputableInPolyTime
      (fun s : ((Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ) => s.1.2.1.2)
      encSmall encUnary := (snd _ _).comp ((fst _ _).comp ((snd _ _).comp (fst _ _)))
  have hQP_p : ComputableInPolyTime
      (fun s : ((Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ) => s.1.2.1)
      encSmall (encPair encNat encUnary) := (fst _ _).comp ((snd _ _).comp (fst _ _))
  obtain ⟨dmsk, _, hdmsk⟩ := hmsk_p.exists_degree
  obtain ⟨dsli, _, hdsli⟩ := hslice_p.exists_degree
  obtain ⟨dP, _, hdP⟩ := hP_p.exists_degree
  obtain ⟨dQP, _, hdQP⟩ := hQP_p.exists_degree
  obtain ⟨dm, hmask⟩ := computableInO_maskTable
  obtain ⟨dz1, hzip1⟩ := computableInO_zipTab encUnit encNat encNat
    (ComputableInPolyTime.binary_mul'
      ((fst encNat encNat).comp (snd encUnit (encPair encNat encNat)))
      ((snd encNat encNat).comp (snd encUnit (encPair encNat encNat))))
  obtain ⟨dz2, hzip2⟩ := computableInO_zipTab encNat encNat encNat
    (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul'
        ((fst encNat encNat).comp (snd encNat (encPair encNat encNat)))
        ((snd encNat encNat).comp (snd encNat (encPair encNat encNat))))
      (fst encNat (encPair encNat encNat)))
  obtain ⟨dsl, hslice⟩ := computableInO_sliceList
  have hUnit := ComputableInO.const (encIn := encIn) (encMid := encUnit) ()
  have hP_o := hdP.inO.comp hsmall
  have hQP_o := hdQP.inO.comp hsmall
  have hPos := hzip2.comp (hQP_o.prod
    ((hzip1.comp ((hUnit.prod hP_o).prod (hcl.prod (hmask.comp (hdmsk.inO.comp hsmall))))).prod
      (hslice.comp ((hdsli.inO.comp hsmall).prod hall))))
  let D := dmsk + dsli + dP + dQP + dm + dz1 + dz2 + dsl + 4
  have hD_pos : D ≠ 0 := Nat.succ_ne_zero _
  refine ⟨D, (mono_same hPos (2048 * 16 ^ D + 2048) fun x => ?_).of_enc_eq fun x =>
    congrArg (encList encNat) (by dsimp only [posModEntry, Function.comp_def])⟩
  dsimp only [Function.comp_def, encIn, encSmall, encCfg, encTabs, encUV]
  set M := (encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
    (encPair (encPair encNat encUnary) (encPair encNat encUnary)) x.1.1).length +
    x.2.1 + x.2.2 + (encNat x.1.2.1.length).length + (encNat x.1.2.2.length).length +
    listMax (fun n => (encNat n).length) x.1.2.1 +
    listMax (fun n => (encNat n).length) x.1.2.2 + 1
  set L := x.1.2.1.length + x.1.2.2.length + 2 ^ x.1.1.2.1.2 + 2 ^ x.1.1.1.2.1.length + 1
  have hM1 : 1 ≤ M := Nat.succ_pos _
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hpowM : ∀ e ≤ D, M ^ e ≤ M ^ D := fun e he => Nat.pow_le_pow_right hM1 he
  have h16D : 1 ≤ 16 ^ D := Nat.one_le_pow D 16 (by decide)
  have h1MD : 1 ≤ L * M ^ D := Nat.mul_le_mul hL1 (Nat.one_le_pow D _ hM1)
  have hM_big : M ≤ L * M ^ D := (Nat.le_self_pow hD_pos _).trans (Nat.le_mul_of_pos_left _ hL1)
  have hcfg_le : x.1.1.1.2.1.length + (encNat x.1.1.2.1.1).length + x.1.1.2.1.2 +
      (encNat x.1.1.2.2.1).length + x.1.1.2.2.2 ≤
      (encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
        (encPair (encPair encNat encUnary) (encPair encNat encUnary)) x.1.1).length := by
    have hSl := length_le_length_encList encNat x.1.1.1.2.1
    rw [length_encPair, length_encPair, length_encPair, length_encPair, length_encPair,
      length_encPair, encUnary_apply, List.length_replicate, encUnary_apply,
      List.length_replicate]
    omega
  have hsmall_le : (encPair (encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
      (encPair (encPair encNat encUnary) (encPair encNat encUnary)))
      (encPair encUnary encUnary) (x.1.1, x.2)).length + 1 ≤ 6 * M := by
    have ha : (encCfg x.1.1).length ≤ M := by dsimp only [encCfg, M]; omega
    have hb : x.2.1 + x.2.2 ≤ M := by dsimp only [M]; omega
    change (encPair encCfg encUV (x.1.1, x.2)).length + 1 ≤ 6 * M
    rw [length_encPair (x.1.1, x.2), length_encPair x.2, encUnary_apply, List.length_replicate,
      encUnary_apply, List.length_replicate]
    dsimp only
    omega
  have hcl_enc : (encList encNat x.1.2.1).length ≤ 2 * ((x.1.2.1.length + 1) * M) :=
    (length_encList_le_listMax encNat x.1.2.1).trans
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (by dsimp only [M]; omega)))
  have hall_enc : (encList encNat x.1.2.2).length ≤ 2 * ((x.1.2.2.length + 1) * M) :=
    (length_encList_le_listMax encNat x.1.2.2).trans
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (by dsimp only [M]; omega)))
  have hin_big :
      (encPair (encPair (encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
          (encPair (encPair encNat encUnary) (encPair encNat encUnary)))
          (encPair (encList encNat) (encList encNat)))
        (encPair encUnary encUnary) x).length ≤ 40 * (L * M ^ D) := by
    have h1 : (x.1.2.1.length + 1) * M ≤ L * M ^ D :=
      Nat.mul_le_mul
        (Nat.add_le_add_right
          (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)) 1)
        (Nat.le_self_pow hD_pos _)
    have h2 : (x.1.2.2.length + 1) * M ≤ L * M ^ D :=
      Nat.mul_le_mul
        (Nat.add_le_add_right
          (((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)) 1)
        (Nat.le_self_pow hD_pos _)
    have h3 : (encPair (encPair (encPair (encPair encGraph
        (encPair (encList encNat) (encList encNat)))
        (encPair (encPair encNat encUnary) (encPair encNat encUnary)))
        (encPair (encList encNat) (encList encNat)))
        (encPair encUnary encUnary) x).length ≤
        4 * M + 4 * (2 * ((x.1.2.1.length + 1) * M)) + 2 * (2 * ((x.1.2.2.length + 1) * M)) +
          2 * M + 8 := by
      have ha : (encCfg x.1.1).length ≤ M := by dsimp only [encCfg, M]; omega
      have hb : x.2.1 + x.2.2 ≤ M := by dsimp only [M]; omega
      change (encPair (encPair encCfg encTabs) encUV x).length ≤ _
      rw [length_encPair x, length_encPair x.1, length_encPair x.1.2, length_encPair x.2,
        encUnary_apply, List.length_replicate, encUnary_apply, List.length_replicate]
      omega
    linarith only [h1, h2, h3, hM_big, h1MD]
  have hpow_base : ∀ (X e : ℕ), X ≤ 16 * M → e ≤ D → X ^ e ≤ 16 ^ D * M ^ D := fun X e hX he =>
    calc X ^ e ≤ (16 * M) ^ e := Nat.pow_le_pow_left hX e
      _ = 16 ^ e * M ^ e := Nat.mul_pow 16 M e
      _ ≤ 16 ^ D * M ^ D := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) he) (hpowM e he)
  have hsm_pow : ∀ e ≤ D, ((encPair (encPair (encPair encGraph
      (encPair (encList encNat) (encList encNat)))
      (encPair (encPair encNat encUnary) (encPair encNat encUnary)))
      (encPair encUnary encUnary) (x.1.1, x.2)).length + 1) ^ e ≤ 16 ^ D * (L * M ^ D) :=
    fun e he => (hpow_base _ e (by omega) he).trans
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hL1))
  set msk := auxTargetMask x.1.1.1.1 x.1.1.1.2.1 x.1.1.1.2.2 x.2.1 x.2.2
  set z1 := zipTab (fun r s => r * s) x.1.1.2.1.2 x.1.2.1 (maskTable msk)
  set sl := sliceList ((x.2.1 * x.1.1.2.2.2 + x.2.2) * x.1.1.2.2.1) x.1.1.2.2.1 x.1.2.2
  have hmsk_len : msk.length = x.1.1.1.2.1.length := List.length_map _
  have hmt_len : (maskTable msk).length = 2 ^ x.1.1.1.2.1.length := by
    rw [length_maskTable, hmsk_len]
  have hmt_max : listMax (fun n => (encNat n).length) (maskTable msk) ≤ 1 :=
    listMax_le fun y hy =>
      (length_encNat_mono (mem_maskTable_le_one hy)).trans (by simp [encNat_apply])
  have hz1_len : z1.length ≤ x.1.2.1.length + (maskTable msk).length := by
    dsimp only [z1]; rw [length_zipTab]; omega
  have hsl_len : sl.length ≤ x.1.2.2.length := by
    dsimp only [sl]; rw [sliceList_eq]; exact (List.length_take_le' _ _).trans (by simp)
  have hz1_max : listMax (fun n => (encNat n).length) z1 ≤
      2 * listMax (fun n => (encNat n).length) x.1.2.1 + 2 := by
    refine listMax_le fun y hy => ?_
    obtain ⟨r, hr, s, hs, rfl⟩ := mem_zipTab_mem hy
    have hall_b : ∀ z ∈ x.1.2.1 ++ maskTable msk,
        (encNat z).length ≤ listMax (fun n => (encNat n).length) x.1.2.1 + 1 := fun z hz => by
      rcases List.mem_append.mp hz with hz | hz
      · exact (le_listMax (f := fun n => (encNat n).length) hz).trans (Nat.le_add_right _ 1)
      · exact ((length_encNat_mono (mem_maskTable_le_one hz)).trans
          (by simp [encNat_apply])).trans (Nat.le_add_left _ _)
    have h1 := hall_b r hr; have h2 := hall_b s hs
    exact (length_encNat_mul_le r s).trans (by omega)
  have hsl_max : listMax (fun n => (encNat n).length) sl ≤
      listMax (fun n => (encNat n).length) x.1.2.2 := by
    refine listMax_le fun y hy => ?_
    dsimp only [sl] at hy; rw [sliceList_eq] at hy
    exact le_listMax (f := fun n => (encNat n).length)
      (List.mem_of_mem_drop (List.mem_of_mem_take hy))
  have hidx_len : (encNat ((x.2.1 * x.1.1.2.2.2 + x.2.2) * x.1.1.2.2.1)).length ≤ 4 * M := by
    have h1 := length_encNat_mul_le (x.2.1 * x.1.1.2.2.2 + x.2.2) x.1.1.2.2.1
    have h4 : x.2.1 * x.1.1.2.2.2 + x.2.2 ≤ (x.2.1 + 1) * (x.1.1.2.2.2 + x.2.2 + 1) := by
      have heq : (x.2.1 + 1) * (x.1.1.2.2.2 + x.2.2 + 1) =
          x.2.1 * x.1.1.2.2.2 + x.2.1 * x.2.2 + x.2.1 + x.1.1.2.2.2 + x.2.2 + 1 :=
        (fun a b c : ℕ => by ring : ∀ a b c : ℕ,
          (a + 1) * (b + c + 1) = a * b + a * c + a + b + c + 1) x.2.1 x.1.1.2.2.2 x.2.2
      rw [heq]
      linarith only [Nat.zero_le (x.2.1 * x.2.2), Nat.zero_le x.2.1, Nat.zero_le x.1.1.2.2.2]
    have h5 := (length_encNat_mono h4).trans (length_encNat_mul_le _ _)
    have h6 := length_encNat_le_self (x.2.1 + 1)
    have h7 := length_encNat_le_self (x.1.1.2.2.2 + x.2.2 + 1)
    have hM_def : M = (encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
        (encPair (encPair encNat encUnary) (encPair encNat encUnary)) x.1.1).length +
        x.2.1 + x.2.2 + (encNat x.1.2.1.length).length + (encNat x.1.2.2.length).length +
        listMax (fun n => (encNat n).length) x.1.2.1 +
        listMax (fun n => (encNat n).length) x.1.2.2 + 1 := rfl
    linarith only [h1, h5, h6, h7, hcfg_le, hM_def]
  have hM_def : M = (encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
      (encPair (encPair encNat encUnary) (encPair encNat encUnary)) x.1.1).length +
      x.2.1 + x.2.2 + (encNat x.1.2.1.length).length + (encNat x.1.2.2.length).length +
      listMax (fun n => (encNat n).length) x.1.2.1 +
      listMax (fun n => (encNat n).length) x.1.2.2 + 1 := rfl
  have hUnit0 : (encUnit ()).length = 0 := rfl
  have h2S_L : 2 ^ x.1.1.1.2.1.length ≤ L := (Nat.le_add_left _ _).trans (Nat.le_add_right _ 1)
  have hall_L : x.1.2.2.length + 1 ≤ L :=
    Nat.add_le_add_right
      (((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)) 1
  have hb1 : 2 ^ msk.length * (msk.length + 1) ^ dm ≤ 16 ^ D * (L * M ^ D) := by
    rw [hmsk_len]
    have hp := hpow_base (x.1.1.1.2.1.length + 1) dm
      (by linarith only [hcfg_le, hM_def]) (by dsimp only [D]; omega)
    calc _ ≤ L * (16 ^ D * M ^ D) := Nat.mul_le_mul h2S_L hp
      _ = 16 ^ D * (L * M ^ D) := Nat.mul_left_comm L (16 ^ D) (M ^ D)
  have hb2 : (x.1.2.1.length + (maskTable msk).length + 1) *
      (x.1.1.2.1.2 + (encUnit ()).length + listMax (fun n => (encNat n).length) x.1.2.1 +
        listMax (fun n => (encNat n).length) (maskTable msk) + 1) ^ dz1 ≤
      2 * (16 ^ D * (L * M ^ D)) := by
    have hp := hpow_base (x.1.1.2.1.2 + (encUnit ()).length +
        listMax (fun n => (encNat n).length) x.1.2.1 +
        listMax (fun n => (encNat n).length) (maskTable msk) + 1) dz1
      (by rw [hUnit0]; linarith only [hcfg_le, hmt_max, hM_def]) (by dsimp only [D]; omega)
    have hl : x.1.2.1.length + (maskTable msk).length + 1 ≤ 2 * L := by
      have hL_def : L = x.1.2.1.length + x.1.2.2.length + 2 ^ x.1.1.2.1.2 +
          2 ^ x.1.1.1.2.1.length + 1 := rfl
      rw [hmt_len]
      linarith only [hL_def, Nat.zero_le x.1.2.1.length, Nat.zero_le x.1.2.2.length,
        Nat.zero_le (2 ^ x.1.1.2.1.2), Nat.zero_le (2 ^ x.1.1.1.2.1.length)]
    calc _ ≤ (2 * L) * (16 ^ D * M ^ D) := Nat.mul_le_mul hl hp
      _ = 2 * (16 ^ D * (L * M ^ D)) := by rw [Nat.mul_assoc, Nat.mul_left_comm L (16 ^ D) (M ^ D)]
  have hb3 : (x.1.2.2.length + 1) *
      ((encNat ((x.2.1 * x.1.1.2.2.2 + x.2.2) * x.1.1.2.2.1)).length +
        (encNat x.1.1.2.2.1).length + (encNat x.1.2.2.length).length +
        listMax (fun n => (encNat n).length) x.1.2.2 + 1) ^ dsl ≤
      16 ^ D * (L * M ^ D) := by
    have hp := hpow_base ((encNat ((x.2.1 * x.1.1.2.2.2 + x.2.2) * x.1.1.2.2.1)).length +
        (encNat x.1.1.2.2.1).length + (encNat x.1.2.2.length).length +
        listMax (fun n => (encNat n).length) x.1.2.2 + 1) dsl
      (by linarith only [hidx_len, hcfg_le, hM_def]) (by dsimp only [D]; omega)
    calc _ ≤ L * (16 ^ D * M ^ D) := Nat.mul_le_mul hall_L hp
      _ = 16 ^ D * (L * M ^ D) := Nat.mul_left_comm L (16 ^ D) (M ^ D)
  have hb4 : (z1.length + sl.length + 1) *
      (x.1.1.2.1.2 + (encNat x.1.1.2.1.1).length + listMax (fun n => (encNat n).length) z1 +
        listMax (fun n => (encNat n).length) sl + 1) ^ dz2 ≤
      2 * (16 ^ D * (L * M ^ D)) := by
    have hp := hpow_base (x.1.1.2.1.2 + (encNat x.1.1.2.1.1).length +
        listMax (fun n => (encNat n).length) z1 + listMax (fun n => (encNat n).length) sl + 1) dz2
      (by linarith only [hcfg_le, hz1_max, hsl_max, hM_def]) (by dsimp only [D]; omega)
    have hl : z1.length + sl.length + 1 ≤ 2 * L := by
      have h1 : z1.length + sl.length + 1 ≤ L := by
        rw [hmt_len] at hz1_len
        have hL_def : L = x.1.2.1.length + x.1.2.2.length + 2 ^ x.1.1.2.1.2 +
            2 ^ x.1.1.1.2.1.length + 1 := rfl
        linarith only [hz1_len, hsl_len, hL_def, Nat.zero_le (2 ^ x.1.1.2.1.2)]
      linarith only [h1, hL1]
    calc _ ≤ (2 * L) * (16 ^ D * M ^ D) := Nat.mul_le_mul hl hp
      _ = 2 * (16 ^ D * (L * M ^ D)) := by rw [Nat.mul_assoc, Nat.mul_left_comm L (16 ^ D) (M ^ D)]
  have h16_big : L * M ^ D ≤ 16 ^ D * (L * M ^ D) := Nat.le_mul_of_pos_left _ h16D
  have hrhs : (2048 * 16 ^ D + 2048) * (L * M ^ D + 1) =
      2048 * (16 ^ D * (L * M ^ D)) + 2048 * 16 ^ D + 2048 * (L * M ^ D) + 2048 :=
    (fun a b c d : ℕ => by ring : ∀ a b c d : ℕ, (a * b + c) * (d + 1) =
      a * (b * d) + a * b + c * d + c) 2048 (16 ^ D) 2048 (L * M ^ D)
  rw [hrhs]
  have hd1 := hsm_pow dmsk (by dsimp only [D]; omega)
  have hd2 := hsm_pow dsli (by dsimp only [D]; omega)
  have hd3 := hsm_pow dP (by dsimp only [D]; omega)
  have hd4 := hsm_pow dQP (by dsimp only [D]; omega)
  linarith only [hin_big, h16_big, h1MD, h16D, hb1, hb2, hb3, hb4, hd1, hd2, hd3, hd4]

private lemma computableInO_buildModEntry :
    ∃ d, ComputableInO
      (fun x : MatBuildIn × (ℕ × ℕ) =>
        buildModEntry x.1.1.1.1 x.1.1.1.2.1 x.1.1.1.2.2 x.1.1.2.1.1 x.1.1.2.1.2
          x.1.1.2.2.1 x.1.1.2.2.2 x.1.2.1 x.1.2.2 x.2.1 x.2.2)
      (encPair
        (encPair
          (encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
            (encPair (encPair encNat encUnary) (encPair encNat encUnary)))
          (encPair (encList encNat) (encList encNat)))
        (encPair encUnary encUnary))
      (encList encNat)
      (fun x => (x.1.2.1.length + x.1.2.2.length + 2 ^ x.1.1.2.1.2 + 2 ^ x.1.1.1.2.1.length + 1) *
        ((encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
            (encPair (encPair encNat encUnary) (encPair encNat encUnary)) x.1.1).length +
          x.2.1 + x.2.2 + (encNat x.1.2.1.length).length + (encNat x.1.2.2.length).length +
          listMax (fun n => (encNat n).length) x.1.2.1 +
          listMax (fun n => (encNat n).length) x.1.2.2 + 1) ^ d)
      (fun x => (x.1.2.1.length + x.1.2.2.length + 2 ^ x.1.1.2.1.2 + 2 ^ x.1.1.1.2.1.length + 1) *
        ((encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
            (encPair (encPair encNat encUnary) (encPair encNat encUnary)) x.1.1).length +
          x.2.1 + x.2.2 + (encNat x.1.2.1.length).length + (encNat x.1.2.2.length).length +
          listMax (fun n => (encNat n).length) x.1.2.1 +
          listMax (fun n => (encNat n).length) x.1.2.2 + 1) ^ d) := by
  let encCfg := encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
    (encPair (encPair encNat encUnary) (encPair encNat encUnary))
  let encTabs := encPair (encList encNat) (encList encNat)
  let encUV := encPair encUnary encUnary
  let encIn := encPair (encPair encCfg encTabs) encUV
  let encSmall := encPair encCfg encUV
  have hsmall : ComputableInO (fun x : MatBuildIn × (ℕ × ℕ) => (x.1.1, x.2)) encIn encSmall
      (fun x => (encIn x).length) (fun x => (encIn x).length) :=
    mono_same (((ComputableInO.fst encCfg encTabs).comp
      (ComputableInO.fst (encPair encCfg encTabs) encUV)).prod
      (ComputableInO.snd (encPair encCfg encTabs) encUV)) 8 fun x => by
      dsimp only [Function.comp_def, encIn]; rw [length_encPair]; omega
  have hswapIn : ComputableInO (fun x : MatBuildIn × (ℕ × ℕ) => (x.1, (x.2.2, x.2.1)))
      encIn encIn (fun x => (encIn x).length) (fun x => (encIn x).length) :=
    mono_same ((ComputableInO.fst (encPair encCfg encTabs) encUV).prod
      (((ComputableInO.snd encUnary encUnary).comp
          (ComputableInO.snd (encPair encCfg encTabs) encUV)).prod
        ((ComputableInO.fst encUnary encUnary).comp
          (ComputableInO.snd (encPair encCfg encTabs) encUV)))) 16 fun x => by
      dsimp only [Function.comp_def, encIn, encUV]; rw [length_encPair x, length_encPair x.2]; omega
  have hswap : ComputableInPolyTime
      (fun s : ((Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ) => (s.2.2, s.2.1))
      encSmall encUV := ((snd _ _).comp (snd _ _)).pair ((fst _ _).comp (snd _ _))
  have hGV : ComputableInPolyTime
      (fun s : ((Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ) =>
        (s.1.1.1, s.1.1.2.2)) encSmall (encPair encGraph (encList encNat)) :=
    ((fst _ _).comp ((fst _ _).comp (fst _ _))).pair
      ((snd _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _))))
  have hlt_uv_p : ComputableInPolyTime (fun s : _ × (ℕ × ℕ) => decide (s.2.1 < s.2.2))
      encSmall encBool := ComputableInPolyTime.unary_lt.comp (snd _ _)
  have hlt_vu_p : ComputableInPolyTime (fun s : _ × (ℕ × ℕ) => decide (s.2.2 < s.2.1))
      encSmall encBool := ComputableInPolyTime.unary_lt.comp hswap
  have hadj_uv_p : ComputableInPolyTime
      (fun s : ((Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ) =>
        auxAdjBool s.1.1.1 s.1.1.2.2 s.2.1 s.2.2) encSmall encBool :=
    polyTime_auxAdjBool.comp (hGV.pair (snd _ _))
  have hadj_vu_p : ComputableInPolyTime
      (fun s : ((Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ) =>
        auxAdjBool s.1.1.1 s.1.1.2.2 s.2.2 s.2.1) encSmall encBool :=
    polyTime_auxAdjBool.comp (hGV.pair hswap)
  have hP_p : ComputableInPolyTime
      (fun s : ((Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ) => s.1.2.1.2)
      encSmall encUnary := (snd _ _).comp ((fst _ _).comp ((snd _ _).comp (fst _ _)))
  have hQ_p : ComputableInPolyTime
      (fun s : ((Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ) => s.1.2.1.1)
      encSmall encNat := (fst _ _).comp ((fst _ _).comp ((snd _ _).comp (fst _ _)))
  obtain ⟨d1, _, hd1⟩ := hlt_uv_p.exists_degree
  obtain ⟨d2, _, hd2⟩ := hlt_vu_p.exists_degree
  obtain ⟨d3, _, hd3⟩ := hadj_uv_p.exists_degree
  obtain ⟨d4, _, hd4⟩ := hadj_vu_p.exists_degree
  obtain ⟨dP, _, hdP⟩ := hP_p.exists_degree
  obtain ⟨dQ, _, hdQ⟩ := hQ_p.exists_degree
  obtain ⟨dpos, hpos⟩ := computableInO_posModEntry
  obtain ⟨dneg, hneg⟩ := computableInO_sqNeg
  obtain ⟨dz0, hzero⟩ := computableInO_sqZero
  have hZ_o := hzero.comp (hdP.inO.comp hsmall)
  have hPos_vu := hneg.comp ((hdQ.inO.comp hsmall).prod (hpos.comp hswapIn))
  have hfull := (hd1.inO.comp hsmall).ite
    ((hd3.inO.comp hsmall).ite hpos hZ_o)
    ((hd2.inO.comp hsmall).ite ((hd4.inO.comp hsmall).ite hPos_vu hZ_o) hZ_o)
  let D := d1 + d2 + d3 + d4 + dP + dQ + dpos + dneg + dz0 + 4
  have hD_pos : D ≠ 0 := Nat.succ_ne_zero _
  refine ⟨D, (mono_same hfull (2048 * 16 ^ D + 2048) fun x => ?_).of_enc_eq fun x => by
    simp only [buildModEntry_eq_ite, posModEntry, Function.comp_def, decide_eq_true_eq]⟩
  dsimp only [Function.comp_def, encIn, encSmall, encCfg, encTabs, encUV]
  set M := (encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
    (encPair (encPair encNat encUnary) (encPair encNat encUnary)) x.1.1).length +
    x.2.1 + x.2.2 + (encNat x.1.2.1.length).length + (encNat x.1.2.2.length).length +
    listMax (fun n => (encNat n).length) x.1.2.1 +
    listMax (fun n => (encNat n).length) x.1.2.2 + 1
  set L := x.1.2.1.length + x.1.2.2.length + 2 ^ x.1.1.2.1.2 + 2 ^ x.1.1.1.2.1.length + 1
  have hM1 : 1 ≤ M := Nat.succ_pos _
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hpowM : ∀ e ≤ D, M ^ e ≤ M ^ D := fun e he => Nat.pow_le_pow_right hM1 he
  have h16D : 1 ≤ 16 ^ D := Nat.one_le_pow D 16 (by decide)
  have h1MD : 1 ≤ L * M ^ D := Nat.mul_le_mul hL1 (Nat.one_le_pow D _ hM1)
  have hM_big : M ≤ L * M ^ D := (Nat.le_self_pow hD_pos _).trans (Nat.le_mul_of_pos_left _ hL1)
  have h16_big : L * M ^ D ≤ 16 ^ D * (L * M ^ D) := Nat.le_mul_of_pos_left _ h16D
  have hcfg_le : (encNat x.1.1.2.1.1).length + x.1.1.2.1.2 ≤
      (encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
        (encPair (encPair encNat encUnary) (encPair encNat encUnary)) x.1.1).length := by
    change (encNat x.1.1.2.1.1).length + x.1.1.2.1.2 ≤ (encCfg x.1.1).length
    rw [length_encPair x.1.1, length_encPair x.1.1.2, length_encPair x.1.1.2.1,
      encUnary_apply, List.length_replicate]
    omega
  have hsmall_le : (encPair (encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
      (encPair (encPair encNat encUnary) (encPair encNat encUnary)))
      (encPair encUnary encUnary) (x.1.1, x.2)).length + 1 ≤ 6 * M := by
    have ha : (encCfg x.1.1).length ≤ M := by dsimp only [encCfg, M]; omega
    have hb : x.2.1 + x.2.2 ≤ M := by dsimp only [M]; omega
    change (encPair encCfg encUV (x.1.1, x.2)).length + 1 ≤ 6 * M
    rw [length_encPair (x.1.1, x.2), length_encPair x.2,
      encUnary_apply, List.length_replicate, encUnary_apply, List.length_replicate]
    dsimp only
    omega
  have hin_big :
      (encPair (encPair (encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
          (encPair (encPair encNat encUnary) (encPair encNat encUnary)))
          (encPair (encList encNat) (encList encNat)))
        (encPair encUnary encUnary) x).length ≤ 40 * (L * M ^ D) := by
    have hcl_enc : (encList encNat x.1.2.1).length ≤ 2 * ((x.1.2.1.length + 1) * M) :=
      (length_encList_le_listMax encNat x.1.2.1).trans
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _
          (show listMax (fun n => (encNat n).length) x.1.2.1 + 1 ≤ M by dsimp only [M]; omega)))
    have hall_enc : (encList encNat x.1.2.2).length ≤ 2 * ((x.1.2.2.length + 1) * M) :=
      (length_encList_le_listMax encNat x.1.2.2).trans
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _
          (show listMax (fun n => (encNat n).length) x.1.2.2 + 1 ≤ M by dsimp only [M]; omega)))
    have h1 : (x.1.2.1.length + 1) * M ≤ L * M ^ D :=
      Nat.mul_le_mul
        (Nat.add_le_add_right
          (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)) 1)
        (Nat.le_self_pow hD_pos _)
    have h2 : (x.1.2.2.length + 1) * M ≤ L * M ^ D :=
      Nat.mul_le_mul
        (Nat.add_le_add_right
          (((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)) 1)
        (Nat.le_self_pow hD_pos _)
    have ha : (encCfg x.1.1).length ≤ M := by dsimp only [encCfg, M]; omega
    have hb : x.2.1 + x.2.2 ≤ M := by dsimp only [M]; omega
    have h3 : (encPair (encPair (encPair (encPair encGraph
        (encPair (encList encNat) (encList encNat)))
        (encPair (encPair encNat encUnary) (encPair encNat encUnary)))
        (encPair (encList encNat) (encList encNat)))
        (encPair encUnary encUnary) x).length ≤
        4 * M + 4 * (2 * ((x.1.2.1.length + 1) * M)) + 2 * (2 * ((x.1.2.2.length + 1) * M)) +
          2 * M + 8 := by
      change (encPair (encPair encCfg encTabs) encUV x).length ≤ _
      rw [length_encPair x, length_encPair x.1, length_encPair x.1.2, length_encPair x.2,
        encUnary_apply, List.length_replicate, encUnary_apply, List.length_replicate]
      omega
    linarith only [h1, h2, h3, hM_big, h1MD]
  have hpow_base : ∀ (X e : ℕ), X ≤ 16 * M → e ≤ D → X ^ e ≤ 16 ^ D * M ^ D := fun X e hX he =>
    calc X ^ e ≤ (16 * M) ^ e := Nat.pow_le_pow_left hX e
      _ = 16 ^ e * M ^ e := Nat.mul_pow 16 M e
      _ ≤ 16 ^ D * M ^ D := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) he) (hpowM e he)
  have hsm_pow : ∀ e ≤ D, ((encPair (encPair (encPair encGraph
      (encPair (encList encNat) (encList encNat)))
      (encPair (encPair encNat encUnary) (encPair encNat encUnary)))
      (encPair encUnary encUnary) (x.1.1, x.2)).length + 1) ^ e ≤ 16 ^ D * (L * M ^ D) :=
    fun e he => (hpow_base _ e (by omega) he).trans
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hL1))
  have hz0_big : 2 ^ x.1.1.2.1.2 * (x.1.1.2.1.2 + 1) ^ dz0 ≤ 16 ^ D * (L * M ^ D) := by
    have h2p_L : 2 ^ x.1.1.2.1.2 ≤ L :=
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ 1)
    have hp := hpow_base (x.1.1.2.1.2 + 1) dz0
      (show x.1.1.2.1.2 + 1 ≤ 16 * M by
        have hM_def : M = (encCfg x.1.1).length + x.2.1 + x.2.2 + (encNat x.1.2.1.length).length +
          (encNat x.1.2.2.length).length + listMax (fun n => (encNat n).length) x.1.2.1 +
          listMax (fun n => (encNat n).length) x.1.2.2 + 1 := rfl
        linarith only [hcfg_le, hM_def])
      (by dsimp only [D]; omega)
    calc _ ≤ L * (16 ^ D * M ^ D) := Nat.mul_le_mul h2p_L hp
      _ = 16 ^ D * (L * M ^ D) := Nat.mul_left_comm L (16 ^ D) (M ^ D)
  have hpos_uv : L * M ^ dpos ≤ 16 ^ D * (L * M ^ D) :=
    (Nat.mul_le_mul_left L (hpowM dpos (by dsimp only [D]; omega))).trans h16_big
  have hpos_vu : L * ((encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
      (encPair (encPair encNat encUnary) (encPair encNat encUnary)) x.1.1).length +
      x.2.2 + x.2.1 + (encNat x.1.2.1.length).length + (encNat x.1.2.2.length).length +
      listMax (fun n => (encNat n).length) x.1.2.1 +
      listMax (fun n => (encNat n).length) x.1.2.2 + 1) ^ dpos ≤ 16 ^ D * (L * M ^ D) := by
    have hMeq : (encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
        (encPair (encPair encNat encUnary) (encPair encNat encUnary)) x.1.1).length +
        x.2.2 + x.2.1 + (encNat x.1.2.1.length).length + (encNat x.1.2.2.length).length +
        listMax (fun n => (encNat n).length) x.1.2.1 +
        listMax (fun n => (encNat n).length) x.1.2.2 + 1 = M := by dsimp only [M]; omega
    rw [hMeq]; exact hpos_uv
  set pv := posModEntry x.1.1.1.1 x.1.1.1.2.1 x.1.1.1.2.2 x.1.1.2.1.1 x.1.1.2.1.2
    x.1.1.2.2.1 x.1.1.2.2.2 x.1.2.1 x.1.2.2 x.2.2 x.2.1
  have hpv_len : pv.length + 1 ≤ L := by
    dsimp only [pv, posModEntry]
    rw [length_zipTab, length_zipTab, length_maskTable, length_auxTargetMask, sliceList_eq]
    have hsl : ((x.1.2.2.drop ((x.2.2 * x.1.1.2.2.2 + x.2.1) * x.1.1.2.2.1)).take
        x.1.1.2.2.1).length ≤ x.1.2.2.length := (List.length_take_le' _ _).trans (by simp)
    have hdiv : ((x.1.2.1.length + 2 ^ x.1.1.1.2.1.length) / 2 +
        ((x.1.2.2.drop ((x.2.2 * x.1.1.2.2.2 + x.2.1) * x.1.1.2.2.1)).take
          x.1.1.2.2.1).length) / 2 ≤
        x.1.2.1.length + 2 ^ x.1.1.1.2.1.length + x.1.2.2.length := by
      have h1 := Nat.div_le_self (x.1.2.1.length + 2 ^ x.1.1.1.2.1.length) 2
      have h2 := Nat.div_le_self ((x.1.2.1.length + 2 ^ x.1.1.1.2.1.length) / 2 +
        ((x.1.2.2.drop ((x.2.2 * x.1.1.2.2.2 + x.2.1) * x.1.1.2.2.1)).take
          x.1.1.2.2.1).length) 2
      linarith only [h1, h2, hsl]
    have hL_def : L = x.1.2.1.length + x.1.2.2.length + 2 ^ x.1.1.2.1.2 +
        2 ^ x.1.1.1.2.1.length + 1 := rfl
    linarith only [hdiv, hL_def, Nat.zero_le (2 ^ x.1.1.2.1.2)]
  have hpv_max : listMax (fun n => (encNat n).length) pv ≤ 8 * M := by
    dsimp only [pv, posModEntry]
    refine listMax_le fun y hy => ?_
    obtain ⟨r, hr, s, hs, rfl⟩ := mem_zipTab_mem hy
    have hmt : listMax (fun n => (encNat n).length)
        (maskTable (auxTargetMask x.1.1.1.1 x.1.1.1.2.1 x.1.1.1.2.2 x.2.2 x.2.1)) ≤ 1 :=
      listMax_le fun z hz =>
        (length_encNat_mono (mem_maskTable_le_one hz)).trans (by simp [encNat_apply])
    have hM_def : M = (encCfg x.1.1).length + x.2.1 + x.2.2 + (encNat x.1.2.1.length).length +
        (encNat x.1.2.2.length).length + listMax (fun n => (encNat n).length) x.1.2.1 +
        listMax (fun n => (encNat n).length) x.1.2.2 + 1 := rfl
    have hboth : ∀ z ∈ zipTab (fun r s => r * s) x.1.1.2.1.2 x.1.2.1
          (maskTable (auxTargetMask x.1.1.1.1 x.1.1.1.2.1 x.1.1.1.2.2 x.2.2 x.2.1)) ++
          sliceList ((x.2.2 * x.1.1.2.2.2 + x.2.1) * x.1.1.2.2.1) x.1.1.2.2.1 x.1.2.2,
        (encNat z).length ≤ 4 * M := fun z hz => by
      rcases List.mem_append.mp hz with hz | hz
      · obtain ⟨u, hu, v, hv, rfl⟩ := mem_zipTab_mem hz
        have hpart : ∀ t ∈ x.1.2.1 ++
            maskTable (auxTargetMask x.1.1.1.1 x.1.1.1.2.1 x.1.1.1.2.2 x.2.2 x.2.1),
            (encNat t).length ≤ M := fun t ht => by
          rcases List.mem_append.mp ht with ht | ht
          · have h1 := le_listMax (f := fun n => (encNat n).length) ht
            linarith only [h1, hM_def]
          · have h1 := (le_listMax (f := fun n => (encNat n).length) ht).trans hmt
            linarith only [h1, hM_def]
        exact (length_encNat_mul_le u v).trans (by linarith only [hpart u hu, hpart v hv])
      · rw [sliceList_eq] at hz
        have h1 := le_listMax (f := fun n => (encNat n).length)
          (List.mem_of_mem_drop (List.mem_of_mem_take hz))
        linarith only [h1, hM_def]
    exact ((length_encNat_mod_le _ _).trans (length_encNat_mul_le r s)).trans
      (by linarith only [hboth r hr, hboth s hs])
  have hneg_vu : (pv.length + 1) *
      ((encNat x.1.1.2.1.1).length + listMax (fun n => (encNat n).length) pv + 1) ^ dneg ≤
      16 ^ D * (L * M ^ D) := by
    have hp := hpow_base
      ((encNat x.1.1.2.1.1).length + listMax (fun n => (encNat n).length) pv + 1) dneg
      (by dsimp only [M] at hcfg_le ⊢; omega) (by dsimp only [D]; omega)
    calc _ ≤ L * (16 ^ D * M ^ D) := Nat.mul_le_mul hpv_len hp
      _ = 16 ^ D * (L * M ^ D) := Nat.mul_left_comm L (16 ^ D) (M ^ D)
  have h1 := hsm_pow d1 (by dsimp only [D]; omega)
  have h2 := hsm_pow d2 (by dsimp only [D]; omega)
  have h3 := hsm_pow d3 (by dsimp only [D]; omega)
  have h4 := hsm_pow d4 (by dsimp only [D]; omega)
  have hP := hsm_pow dP (by dsimp only [D]; omega)
  have hQ := hsm_pow dQ (by dsimp only [D]; omega)
  have hite : ∀ (b : Bool) (u v : ℕ), (if b = true then u else v) ≤ u + v := fun b => by
    cases b <;> intro u v
    · exact Nat.le_add_left v u
    · exact Nat.le_add_right u v
  have hrhs : (2048 * 16 ^ D + 2048) * (L * M ^ D + 1) =
      2048 * (16 ^ D * (L * M ^ D)) + 2048 * 16 ^ D + 2048 * (L * M ^ D) + 2048 :=
    (fun a b c d : ℕ => by ring : ∀ a b c d : ℕ, (a * b + c) * (d + 1) =
      a * (b * d) + a * b + c * d + c) 2048 (16 ^ D) 2048 (L * M ^ D)
  rw [hrhs]
  refine (Nat.add_le_add_left (hite _ _ _) _).trans ?_
  refine (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left (hite _ _ _) _)
    (Nat.add_le_add_left (hite _ _ _) _)) _).trans ?_
  refine (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.add_le_add_left (hite _ _ _) _) _) _) _) _).trans ?_
  linarith only [hin_big, h16_big, h1MD, h16D, hz0_big, hpos_uv, hpos_vu, hneg_vu,
    h1, h2, h3, h4, hP, hQ]

/-! ### 2. Flattened Matrix Builder Complexity (`buildModMatrixFor`) -/

/-- Build the flattened `N × N` table of `2^p` entries for the evaluated modulator matrix modulo
`q` (returning `[]` when `q = 0`). -/
@[expose] def buildModMatrixFor (G : Graph) (S Vbar : List ℕ) (q N : ℕ) (allVals : List ℕ) :
    List ℕ :=
  if q == 0 then []
  else buildModMatrixFlat G S Vbar q S.length (2 ^ S.length) N (isCliqueTable G S) allVals

lemma buildModMatrixFor_eq (G : Graph) (S Vbar : List ℕ) (q N : ℕ) (allVals : List ℕ) :
    buildModMatrixFor G S Vbar q N allVals =
      if q == 0 then []
      else buildModMatrixFlat G S Vbar q S.length (2 ^ S.length) N (isCliqueTable G S) allVals :=
  rfl

lemma buildModMatrixFor_bounds {G : Graph} {S Vbar : List ℕ} {q N : ℕ}
    (hq : 0 < q) (allVals : List ℕ) :
    (buildModMatrixFor G S Vbar q N allVals).length ≤ N * N * 2 ^ S.length ∧
      ∀ y ∈ buildModMatrixFor G S Vbar q N allVals, y < q := by
  have hq0 : (q == 0) = false := beq_false_of_ne hq.ne'
  rw [buildModMatrixFor, ite_eq_right (by simp [hq0]), buildModMatrixFlat_eq]
  have hcl : (isCliqueTable G S).length ≤ 2 ^ S.length := (length_isCliqueTable G S).le
  have hinv : ∀ k,
      let st := buildModMatrixStep^[k]
        ((((G, (S, Vbar)), ((q, S.length), (2 ^ S.length, N))),
          (isCliqueTable G S, allVals)), (0, []))
      st.1 = (((G, (S, Vbar)), ((q, S.length), (2 ^ S.length, N))),
          (isCliqueTable G S, allVals)) ∧
        st.2.1 = k ∧ st.2.2.length ≤ k * 2 ^ S.length ∧ ∀ y ∈ st.2.2, y < q := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      rw [Function.iterate_succ_apply', buildModMatrixStep_eq, h1, h2]
      obtain ⟨hbl, hbm⟩ :=
        buildModEntry_bounds (G := G) (Vbar := Vbar) (N := N) (allVals := allVals)
          hq rfl hcl (k / N) (k % N)
      refine ⟨rfl, rfl, ?_, fun y hy => ?_⟩
      · dsimp only; rw [List.length_append, Nat.succ_mul]; omega
      · rcases List.mem_append.mp hy with hy | hy
        · exact h4 y hy
        · exact hbm y hy
  exact ⟨(hinv (N * N)).2.2.1, (hinv (N * N)).2.2.2⟩

private lemma computableInO_buildModMatrixStep :
    ∃ d, ComputableInO buildModMatrixStep
      (encPair
        (encPair
          (encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
            (encPair (encPair encNat encUnary) (encPair encNat encUnary)))
          (encPair (encList encNat) (encList encNat)))
        (encPair encUnary (encList encNat)))
      (encPair
        (encPair
          (encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
            (encPair (encPair encNat encUnary) (encPair encNat encUnary)))
          (encPair (encList encNat) (encList encNat)))
        (encPair encUnary (encList encNat)))
      (fun st =>
        (st.1.2.1.length + st.1.2.2.length + st.2.2.length +
            2 ^ st.1.1.2.1.2 + 2 ^ st.1.1.1.2.1.length + 1) *
        ((encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
            (encPair (encPair encNat encUnary) (encPair encNat encUnary)) st.1.1).length +
          st.2.1 + (encNat st.1.2.1.length).length + (encNat st.1.2.2.length).length +
          listMax (fun n => (encNat n).length) st.1.2.1 +
          listMax (fun n => (encNat n).length) st.1.2.2 +
          listMax (fun n => (encNat n).length) st.2.2 + 1) ^ d)
      (fun st =>
        (st.1.2.1.length + st.1.2.2.length + st.2.2.length +
            2 ^ st.1.1.2.1.2 + 2 ^ st.1.1.1.2.1.length + 1) *
        ((encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
            (encPair (encPair encNat encUnary) (encPair encNat encUnary)) st.1.1).length +
          st.2.1 + (encNat st.1.2.1.length).length + (encNat st.1.2.2.length).length +
          listMax (fun n => (encNat n).length) st.1.2.1 +
          listMax (fun n => (encNat n).length) st.1.2.2 +
          listMax (fun n => (encNat n).length) st.2.2 + 1) ^ d) := by
  let encCfg := encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
    (encPair (encPair encNat encUnary) (encPair encNat encUnary))
  let encTabs := encPair (encList encNat) (encList encNat)
  let encMB := encPair encCfg encTabs
  let encSt := encPair encMB (encPair encUnary (encList encNat))
  have hMB := ComputableInO.fst encMB (encPair encUnary (encList encNat))
  have hidx : ComputableInO (fun st : MatBuildIn × (ℕ × List ℕ) => st.2.1) encSt encUnary
      (fun st => (encSt st).length) (fun st => (encSt st).length) :=
    mono_same ((ComputableInO.fst encUnary (encList encNat)).comp
      (ComputableInO.snd encMB (encPair encUnary (encList encNat)))) 4 fun st => by
      dsimp only [Function.comp_def, encSt]; rw [length_encPair]; omega
  have hacc : ComputableInO (fun st : MatBuildIn × (ℕ × List ℕ) => st.2.2) encSt (encList encNat)
      (fun st => (encSt st).length) (fun st => (encSt st).length) :=
    mono_same ((ComputableInO.snd encUnary (encList encNat)).comp
      (ComputableInO.snd encMB (encPair encUnary (encList encNat)))) 4 fun st => by
      dsimp only [Function.comp_def, encSt]; rw [length_encPair]; omega
  have hN : ComputableInO (fun st : MatBuildIn × (ℕ × List ℕ) => st.1.1.2.2.2) encSt encUnary
      (fun st => (encSt st).length) (fun st => (encSt st).length) :=
    mono_same ((ComputableInO.snd encNat encUnary).comp
      ((ComputableInO.snd (encPair encNat encUnary) (encPair encNat encUnary)).comp
        ((ComputableInO.snd (encPair encGraph (encPair (encList encNat) (encList encNat)))
          (encPair (encPair encNat encUnary) (encPair encNat encUnary))).comp
          ((ComputableInO.fst encCfg encTabs).comp hMB)))) 32 fun st => by
      dsimp only [Function.comp_def, encSt, encMB, encCfg]
      rw [length_encPair st, length_encPair st.1, length_encPair st.1.1,
        length_encPair st.1.1.2, length_encPair st.1.1.2.2]
      omega
  obtain ⟨ddm, _, hdm⟩ := ComputableInPolyTime.unary_divMod.exists_degree
  obtain ⟨dinc, _, hinc⟩ :=
    (ComputableInPolyTime.unary_add' ComputableInPolyTime.id'
      (const (encOut := encUnary) 1)).exists_degree
  obtain ⟨de, hentry⟩ := computableInO_buildModEntry
  have huv := hdm.inO.comp (hidx.prod hN)
  have hidx1 := hinc.inO.comp hidx
  have hent := hentry.comp (hMB.prod huv)
  have hfull := hMB.prod (hidx1.prod (ComputableInO.listAppend' hacc hent))
  let D := ddm + dinc + de + 2
  have hD_pos : D ≠ 0 := Nat.succ_ne_zero _
  refine ⟨D, (mono_same hfull (512 * 16 ^ D + 512) fun st => ?_).of_enc_eq fun st =>
    congrArg encSt (by simp [buildModMatrixStep_eq])⟩
  dsimp only [Function.comp_def, encSt, encMB, encCfg, encTabs]
  set M := (encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
    (encPair (encPair encNat encUnary) (encPair encNat encUnary)) st.1.1).length +
    st.2.1 + (encNat st.1.2.1.length).length + (encNat st.1.2.2.length).length +
    listMax (fun n => (encNat n).length) st.1.2.1 +
    listMax (fun n => (encNat n).length) st.1.2.2 +
    listMax (fun n => (encNat n).length) st.2.2 + 1
  set L := st.1.2.1.length + st.1.2.2.length + st.2.2.length +
    2 ^ st.1.1.2.1.2 + 2 ^ st.1.1.1.2.1.length + 1
  have hM1 : 1 ≤ M := Nat.succ_pos _
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have h16D : 1 ≤ 16 ^ D := Nat.one_le_pow D 16 (by decide)
  have h1MD : 1 ≤ L * M ^ D := Nat.mul_le_mul hL1 (Nat.one_le_pow D _ hM1)
  have h16_big : L * M ^ D ≤ 16 ^ D * (L * M ^ D) := Nat.le_mul_of_pos_left _ h16D
  have hM_big : M ≤ L * M ^ D := (Nat.le_self_pow hD_pos _).trans (Nat.le_mul_of_pos_left _ hL1)
  have hpowM : ∀ e ≤ D, M ^ e ≤ M ^ D := fun e he => Nat.pow_le_pow_right hM1 he
  have hN_le : st.1.1.2.2.2 ≤ M := by
    have : st.1.1.2.2.2 ≤ (encCfg st.1.1).length := by
      rw [length_encPair st.1.1, length_encPair st.1.1.2, length_encPair st.1.1.2.2,
        encUnary_apply, List.length_replicate]
      omega
    dsimp only [encCfg, M] at this ⊢; omega
  have hst_big : (encPair (encPair (encPair (encPair encGraph
      (encPair (encList encNat) (encList encNat)))
      (encPair (encPair encNat encUnary) (encPair encNat encUnary)))
      (encPair (encList encNat) (encList encNat)))
      (encPair encUnary (encList encNat)) st).length ≤ 64 * (L * M ^ D) := by
    have hc1 : (encList encNat st.1.2.1).length ≤ 2 * ((st.1.2.1.length + 1) * M) :=
      (length_encList_le_listMax encNat st.1.2.1).trans
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _
          (show listMax (fun n => (encNat n).length) st.1.2.1 + 1 ≤ M by dsimp only [M]; omega)))
    have hc2 : (encList encNat st.1.2.2).length ≤ 2 * ((st.1.2.2.length + 1) * M) :=
      (length_encList_le_listMax encNat st.1.2.2).trans
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _
          (show listMax (fun n => (encNat n).length) st.1.2.2 + 1 ≤ M by dsimp only [M]; omega)))
    have hc3 : (encList encNat st.2.2).length ≤ 2 * ((st.2.2.length + 1) * M) :=
      (length_encList_le_listMax encNat st.2.2).trans
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _
          (show listMax (fun n => (encNat n).length) st.2.2 + 1 ≤ M by dsimp only [M]; omega)))
    have hL_sum : (st.1.2.1.length + 1) * M + (st.1.2.2.length + 1) * M + (st.2.2.length + 1) * M ≤
        3 * (L * M ^ D) := by
      have h1 : (st.1.2.1.length + 1) * M ≤ L * M ^ D :=
        Nat.mul_le_mul
          (Nat.add_le_add_right
            ((((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans
              (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)) 1)
          (Nat.le_self_pow hD_pos _)
      have h2 : (st.1.2.2.length + 1) * M ≤ L * M ^ D :=
        Nat.mul_le_mul
          (Nat.add_le_add_right
            ((((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans
              (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)) 1)
          (Nat.le_self_pow hD_pos _)
      have h3 : (st.2.2.length + 1) * M ≤ L * M ^ D :=
        Nat.mul_le_mul
          (Nat.add_le_add_right
            (((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans
              (Nat.le_add_right _ _)) 1)
          (Nat.le_self_pow hD_pos _)
      omega
    have ha : (encCfg st.1.1).length ≤ M := by dsimp only [encCfg, M]; omega
    have hb : st.2.1 ≤ M := by dsimp only [M]; omega
    have h4 : (encPair (encPair (encPair (encPair encGraph
        (encPair (encList encNat) (encList encNat)))
        (encPair (encPair encNat encUnary) (encPair encNat encUnary)))
        (encPair (encList encNat) (encList encNat)))
        (encPair encUnary (encList encNat)) st).length ≤
        4 * M + 4 * (encList encNat st.1.2.1).length + 2 * (encList encNat st.1.2.2).length +
          2 * M + (encList encNat st.2.2).length + 8 := by
      change (encPair (encPair encCfg encTabs) (encPair encUnary (encList encNat)) st).length ≤ _
      rw [length_encPair st, length_encPair st.1, length_encPair st.1.2, length_encPair st.2,
        encUnary_apply, List.length_replicate]
      omega
    have hM_b : M ≤ L * M ^ D := (Nat.le_self_pow hD_pos _).trans (Nat.le_mul_of_pos_left _ hL1)
    linarith only [hc1, hc2, hc3, hL_sum, h4, hM_b, h1MD]
  have hdm_big : ((encPair encUnary encUnary (st.2.1, st.1.1.2.2.2)).length + 1) ^ ddm ≤
      16 ^ D * (L * M ^ D) := by
    have hb : (encPair encUnary encUnary (st.2.1, st.1.1.2.2.2)).length + 1 ≤ 4 * M := by
      have hs : st.2.1 ≤ M := by dsimp only [M]; omega
      rw [length_encPair, encUnary_apply, List.length_replicate, encUnary_apply,
        List.length_replicate]
      omega
    calc _ ≤ (4 * M) ^ ddm := Nat.pow_le_pow_left hb ddm
      _ = 4 ^ ddm * M ^ ddm := Nat.mul_pow 4 M ddm
      _ ≤ 16 ^ D * M ^ D := Nat.mul_le_mul
          ((Nat.pow_le_pow_left (by decide) ddm).trans
            (Nat.pow_le_pow_right (by decide) (by dsimp only [D]; omega)))
          (hpowM ddm (by dsimp only [D]; omega))
      _ ≤ 16 ^ D * (L * M ^ D) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hL1)
  have hinc_big : ((encUnary st.2.1).length + 1) ^ dinc ≤ 16 ^ D * (L * M ^ D) := by
    rw [encUnary_apply, List.length_replicate]
    exact (((Nat.pow_le_pow_left (by dsimp only [M]; omega) dinc).trans
      (hpowM dinc (by dsimp only [D]; omega))).trans (Nat.le_mul_of_pos_left _ hL1)).trans h16_big
  have hent_big : (st.1.2.1.length + st.1.2.2.length + 2 ^ st.1.1.2.1.2 +
        2 ^ st.1.1.1.2.1.length + 1) *
      ((encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
          (encPair (encPair encNat encUnary) (encPair encNat encUnary)) st.1.1).length +
        st.2.1 / st.1.1.2.2.2 + st.2.1 % st.1.1.2.2.2 + (encNat st.1.2.1.length).length +
        (encNat st.1.2.2.length).length + listMax (fun n => (encNat n).length) st.1.2.1 +
        listMax (fun n => (encNat n).length) st.1.2.2 + 1) ^ de ≤ 16 ^ D * (L * M ^ D) := by
    have hdiv : st.2.1 / st.1.1.2.2.2 ≤ st.2.1 := Nat.div_le_self _ _
    have hmod : st.2.1 % st.1.1.2.2.2 ≤ st.2.1 := Nat.mod_le _ _
    have hb : (encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
          (encPair (encPair encNat encUnary) (encPair encNat encUnary)) st.1.1).length +
        st.2.1 / st.1.1.2.2.2 + st.2.1 % st.1.1.2.2.2 + (encNat st.1.2.1.length).length +
        (encNat st.1.2.2.length).length + listMax (fun n => (encNat n).length) st.1.2.1 +
        listMax (fun n => (encNat n).length) st.1.2.2 + 1 ≤ 3 * M := by
      dsimp only [M]; omega
    have hp : ((encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
          (encPair (encPair encNat encUnary) (encPair encNat encUnary)) st.1.1).length +
        st.2.1 / st.1.1.2.2.2 + st.2.1 % st.1.1.2.2.2 + (encNat st.1.2.1.length).length +
        (encNat st.1.2.2.length).length + listMax (fun n => (encNat n).length) st.1.2.1 +
        listMax (fun n => (encNat n).length) st.1.2.2 + 1) ^ de ≤ 16 ^ D * M ^ D := by
      calc _ ≤ (3 * M) ^ de := Nat.pow_le_pow_left hb de
        _ = 3 ^ de * M ^ de := Nat.mul_pow 3 M de
        _ ≤ 16 ^ D * M ^ D := Nat.mul_le_mul
            ((Nat.pow_le_pow_left (by decide) de).trans
              (Nat.pow_le_pow_right (by decide) (by dsimp only [D]; omega)))
            (hpowM de (by dsimp only [D]; omega))
    calc _ ≤ L * (16 ^ D * M ^ D) := Nat.mul_le_mul (by dsimp only [L]; omega) hp
      _ = 16 ^ D * (L * M ^ D) := Nat.mul_left_comm L (16 ^ D) (M ^ D)
  have hrhs : (512 * 16 ^ D + 512) * (L * M ^ D + 1) =
      512 * (16 ^ D * (L * M ^ D)) + 512 * 16 ^ D + 512 * (L * M ^ D) + 512 :=
    (fun a b c d : ℕ => by ring : ∀ a b c d : ℕ, (a * b + c) * (d + 1) =
      a * (b * d) + a * b + c * d + c) 512 (16 ^ D) 512 (L * M ^ D)
  rw [hrhs]
  linarith only [h16D, h1MD, h16_big, hst_big, hdm_big, hinc_big, hent_big]

theorem computableInO_buildModMatrixFor :
    ∃ d, ComputableInO
      (fun x : ((Graph × (List ℕ × List ℕ)) × (ℕ × ℕ)) × List ℕ =>
        buildModMatrixFor x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2.1 x.1.2.2 x.2)
      (encPair
        (encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
          (encPair encNat encUnary))
        (encList encNat))
      (encList encNat)
      (fun x => (x.2.length + 2 ^ x.1.1.2.1.length + 1) *
        ((encGraph x.1.1.1).length + (encList encNat x.1.1.2.1).length +
          (encList encNat x.1.1.2.2).length + (encNat x.1.2.1).length + x.1.2.2 +
          (encNat x.2.length).length + listMax (fun n => (encNat n).length) x.2 + 1) ^ d)
      (fun x => (x.2.length + 2 ^ x.1.1.2.1.length + 1) *
        ((encGraph x.1.1.1).length + (encList encNat x.1.1.2.1).length +
          (encList encNat x.1.1.2.2).length + (encNat x.1.2.1).length + x.1.2.2 +
          (encNat x.2.length).length + listMax (fun n => (encNat n).length) x.2 + 1) ^ d) := by
  let encParam := encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
    (encPair encNat encUnary)
  let encIn := encPair encParam (encList encNat)
  let encCfg := encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
    (encPair (encPair encNat encUnary) (encPair encNat encUnary))
  let encMB := encPair encCfg (encPair (encList encNat) (encList encNat))
  let encSt := encPair encMB (encPair encUnary (encList encNat))
  have hGS_p : ComputableInPolyTime
      (fun r : (Graph × (List ℕ × List ℕ)) × (ℕ × ℕ) => (r.1.1, r.1.2.1))
      encParam (encPair encGraph (encList encNat)) :=
    ((fst _ _).comp (fst _ _)).pair ((fst _ _).comp ((snd _ _).comp (fst _ _)))
  have hq0_p : ComputableInPolyTime
      (fun r : (Graph × (List ℕ × List ℕ)) × (ℕ × ℕ) => r.2.1 == 0) encParam encBool := by
    have hlt := ComputableInPolyTime.binary_lt'
      ((fst encNat encUnary).comp (snd _ _)) (const (encIn := encParam) (encOut := encNat) 1)
    convert hlt using 1; funext ⟨r1, ⟨q, N⟩⟩; cases q <;> rfl
  have hsteps_p : ComputableInPolyTime
      (fun r : (Graph × (List ℕ × List ℕ)) × (ℕ × ℕ) => if r.2.1 == 0 then 0 else r.2.2 * r.2.2)
      encParam encNat :=
    ComputableInPolyTime.ite hq0_p (const (encOut := encNat) 0)
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_mul' ((snd _ _).comp (snd _ _)) ((snd _ _).comp (snd _ _))))
  have hcfg_p : ComputableInPolyTime
      (fun r : (Graph × (List ℕ × List ℕ)) × (ℕ × ℕ) =>
        (r.1, ((r.2.1, r.1.2.1.length), (2 ^ r.1.2.1.length, r.2.2))))
      encParam encCfg := by
    dsimp only [encCfg]
    have hp : ComputableInPolyTime
        (fun r : (Graph × (List ℕ × List ℕ)) × (ℕ × ℕ) => r.1.2.1.length) encParam encUnary :=
      (ComputableInPolyTime.length_list encNat).comp ((fst _ _).comp ((snd _ _).comp (fst _ _)))
    have h2p : ComputableInPolyTime
        (fun r : (Graph × (List ℕ × List ℕ)) × (ℕ × ℕ) => 2 ^ r.1.2.1.length) encParam encNat :=
      polyTime_two_pow.comp hp
    have hq_p : ComputableInPolyTime
        (fun r : (Graph × (List ℕ × List ℕ)) × (ℕ × ℕ) => r.2.1) encParam encNat :=
      (fst encNat encUnary).comp (snd _ _)
    have hN_p : ComputableInPolyTime
        (fun r : (Graph × (List ℕ × List ℕ)) × (ℕ × ℕ) => r.2.2) encParam encUnary :=
      (snd encNat encUnary).comp (snd _ _)
    have hleft : ComputableInPolyTime
        (fun r : (Graph × (List ℕ × List ℕ)) × (ℕ × ℕ) => (r.2.1, r.1.2.1.length))
        encParam (encPair encNat encUnary) := hq_p.pair hp
    have hright : ComputableInPolyTime
        (fun r : (Graph × (List ℕ × List ℕ)) × (ℕ × ℕ) => (2 ^ r.1.2.1.length, r.2.2))
        encParam (encPair encNat encUnary) := h2p.pair hN_p
    have hpair : ComputableInPolyTime
        (fun r : (Graph × (List ℕ × List ℕ)) × (ℕ × ℕ) =>
          ((r.2.1, r.1.2.1.length), (2 ^ r.1.2.1.length, r.2.2)))
        encParam (encPair (encPair encNat encUnary) (encPair encNat encUnary)) :=
      hleft.pair hright
    have h1 : ComputableInPolyTime
        (fun r : (Graph × (List ℕ × List ℕ)) × (ℕ × ℕ) => r.1)
        encParam (encPair encGraph (encPair (encList encNat) (encList encNat))) :=
      fst _ _
    exact h1.pair hpair
  obtain ⟨dq, _, hdq⟩ := hq0_p.exists_degree
  obtain ⟨dst, _, hdst⟩ := hsteps_p.exists_degree
  obtain ⟨dcf, _, hdcf⟩ := hcfg_p.exists_degree
  obtain ⟨dgs, _, hdgs⟩ := hGS_p.exists_degree
  obtain ⟨dcl, hcl_o⟩ := computableInO_isCliqueTable
  obtain ⟨ds, hstep⟩ := computableInO_buildModMatrixStep
  let Mf : ((Graph × (List ℕ × List ℕ)) × (ℕ × ℕ)) × List ℕ → ℕ := fun x =>
    (encGraph x.1.1.1).length + (encList encNat x.1.1.2.1).length +
      (encList encNat x.1.1.2.2).length + (encNat x.1.2.1).length + x.1.2.2 +
      (encNat x.2.length).length + listMax (fun n => (encNat n).length) x.2 + 1
  let Lf : ((Graph × (List ℕ × List ℕ)) × (ℕ × ℕ)) × List ℕ → ℕ := fun x =>
    x.2.length + 2 ^ x.1.1.2.1.length + 1
  have hparam := ComputableInO.fst encParam (encList encNat)
  have hall := ComputableInO.snd encParam (encList encNat)
  have hcl := hcl_o.comp (hdgs.inO.comp hparam)
  have hinit0 := ((hdcf.inO.comp hparam).prod (hcl.prod hall)).prod
    (ComputableInO.const (encIn := encIn) (encMid := encPair encUnary (encList encNat)) (0, []))
  let Dinit := dcf + dgs + dcl + 2
  have hinit : ComputableInO
      (fun x : ((Graph × (List ℕ × List ℕ)) × (ℕ × ℕ)) × List ℕ =>
        ((((x.1.1, ((x.1.2.1, x.1.1.2.1.length), (2 ^ x.1.1.2.1.length, x.1.2.2))),
          (isCliqueTable x.1.1.1 x.1.1.2.1, x.2))), (0, [])))
      encIn encSt (fun x => Lf x * (Mf x) ^ Dinit) (fun x => Lf x * (Mf x) ^ Dinit) := by
    refine mono_same hinit0 (256 * 8 ^ Dinit + 256) fun x => ?_
    dsimp only [Function.comp_def, encIn, encParam, Mf, Lf]
    set M := (encGraph x.1.1.1).length + (encList encNat x.1.1.2.1).length +
      (encList encNat x.1.1.2.2).length + (encNat x.1.2.1).length + x.1.2.2 +
      (encNat x.2.length).length + listMax (fun n => (encNat n).length) x.2 + 1
    set L := x.2.length + 2 ^ x.1.1.2.1.length + 1
    have hM1 : 1 ≤ M := Nat.succ_pos _
    have hL1 : 1 ≤ L := Nat.succ_pos _
    have h8D : 1 ≤ 8 ^ Dinit := Nat.one_le_pow Dinit 8 (by decide)
    have h1MD : 1 ≤ L * M ^ Dinit := Nat.mul_le_mul hL1 (Nat.one_le_pow Dinit _ hM1)
    have hparam_le : (encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
        (encPair encNat encUnary) x.1).length + 1 ≤ 8 * M := by
      rw [length_encPair, length_encPair, length_encPair, length_encPair, encUnary_apply,
        List.length_replicate]
      dsimp only [M]; omega
    have hin_big : (encPair (encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
        (encPair encNat encUnary)) (encList encNat) x).length ≤ 20 * (L * M ^ Dinit) := by
      have hl : (encList encNat x.2).length ≤ 2 * (L * M) :=
        (length_encList_le_listMax encNat x.2).trans
          (Nat.mul_le_mul_left 2 (Nat.mul_le_mul
            (Nat.add_le_add_right (Nat.le_add_right _ _) 1)
            (show listMax (fun n => (encNat n).length) x.2 + 1 ≤ M by dsimp only [M]; omega)))
      have hM_b : M ≤ L * M ^ Dinit :=
        (Nat.le_self_pow (Nat.succ_ne_zero _) _).trans (Nat.le_mul_of_pos_left _ hL1)
      have hLM_b : L * M ≤ L * M ^ Dinit :=
        Nat.mul_le_mul_left L (Nat.le_self_pow (Nat.succ_ne_zero _) _)
      rw [length_encPair x]; omega
    have hp_b : ∀ e ≤ Dinit,
        ((encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
          (encPair encNat encUnary) x.1).length + 1) ^ e ≤ 8 ^ Dinit * (L * M ^ Dinit) :=
      fun e he => by
        calc _ ≤ (8 * M) ^ e := Nat.pow_le_pow_left hparam_le e
          _ = 8 ^ e * M ^ e := Nat.mul_pow 8 M e
          _ ≤ 8 ^ Dinit * M ^ Dinit :=
              Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) he) (Nat.pow_le_pow_right hM1 he)
          _ ≤ 8 ^ Dinit * (L * M ^ Dinit) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hL1)
    have hcl_b : 2 ^ x.1.1.2.1.length *
        ((encGraph x.1.1.1).length + (encList encNat x.1.1.2.1).length + 1) ^ dcl ≤
        8 ^ Dinit * (L * M ^ Dinit) :=
      ((Nat.mul_le_mul (by dsimp only [L]; omega)
        ((Nat.pow_le_pow_left (by dsimp only [M]; omega) dcl).trans
          (Nat.pow_le_pow_right hM1 (by dsimp only [Dinit]; omega))))).trans
        (Nat.le_mul_of_pos_left _ h8D)
    have hd1 := hp_b dcf (by dsimp only [Dinit]; omega)
    have hd2 := hp_b dgs (by dsimp only [Dinit]; omega)
    have h8_big : L * M ^ Dinit ≤ 8 ^ Dinit * (L * M ^ Dinit) := Nat.le_mul_of_pos_left _ h8D
    have hrhs : (256 * 8 ^ Dinit + 256) * (L * M ^ Dinit + 1) =
        256 * (8 ^ Dinit * (L * M ^ Dinit)) + 256 * 8 ^ Dinit + 256 * (L * M ^ Dinit) + 256 :=
      (fun a b c d : ℕ => by ring : ∀ a b c d : ℕ, (a * b + c) * (d + 1) =
        a * (b * d) + a * b + c * d + c) 256 (8 ^ Dinit) 256 (L * M ^ Dinit)
    rw [hrhs]
    linarith only [hin_big, h8_big, h1MD, h8D, hd1, hd2, hcl_b]
  have hinv : ∀ (x : ((Graph × (List ℕ × List ℕ)) × (ℕ × ℕ)) × List ℕ) (k : ℕ),
      k ≤ (if x.1.2.1 == 0 then 0 else x.1.2.2 * x.1.2.2) →
      let st := buildModMatrixStep^[k]
        ((((x.1.1, ((x.1.2.1, x.1.1.2.1.length), (2 ^ x.1.1.2.1.length, x.1.2.2))),
          (isCliqueTable x.1.1.1 x.1.1.2.1, x.2))), (0, []))
      st.1 = ((x.1.1, ((x.1.2.1, x.1.1.2.1.length), (2 ^ x.1.1.2.1.length, x.1.2.2))),
          (isCliqueTable x.1.1.1 x.1.1.2.1, x.2)) ∧
        st.2.1 = k ∧ st.2.2.length ≤ k * 2 ^ x.1.1.2.1.length ∧
        ∀ y ∈ st.2.2, y < x.1.2.1 := by
    intro x k
    induction k with
    | zero => intro _; exact ⟨rfl, rfl, by simp, by simp⟩
    | succ k ih =>
      intro hk
      have hqpos : 0 < x.1.2.1 := by
        by_contra h; push Not at h
        have h0 : x.1.2.1 = 0 := Nat.eq_zero_of_le_zero h
        simp [h0] at hk
      obtain ⟨h1, h2, h3, h4⟩ := ih (by omega)
      rw [Function.iterate_succ_apply', buildModMatrixStep_eq, h1, h2]
      obtain ⟨hbl, hbm⟩ :=
        buildModEntry_bounds (G := x.1.1.1) (Vbar := x.1.1.2.2) (N := x.1.2.2) (allVals := x.2)
          hqpos rfl (length_isCliqueTable x.1.1.1 x.1.1.2.1).le
          (k / x.1.2.2) (k % x.1.2.2)
      refine ⟨rfl, rfl, ?_, fun y hy => ?_⟩
      · dsimp only; rw [List.length_append, Nat.succ_mul]; omega
      · rcases List.mem_append.mp hy with hy | hy
        · exact h4 y hy
        · exact hbm y hy
  let R : ((Graph × (List ℕ × List ℕ)) × (ℕ × ℕ)) × List ℕ → ℕ := fun x =>
    (8 * (Mf x) ^ 2 * Lf x) * (24 * (Mf x) ^ 2) ^ ds
  let B : ((Graph × (List ℕ × List ℕ)) × (ℕ × ℕ)) × List ℕ → ℕ := fun x =>
    128 * (Mf x) ^ 3 * Lf x
  have hbd_step : ∀ (x : ((Graph × (List ℕ × List ℕ)) × (ℕ × ℕ)) × List ℕ) (k : ℕ),
      k ≤ (if x.1.2.1 == 0 then 0 else x.1.2.2 * x.1.2.2) →
      let st := buildModMatrixStep^[k]
        ((((x.1.1, ((x.1.2.1, x.1.1.2.1.length), (2 ^ x.1.1.2.1.length, x.1.2.2))),
          (isCliqueTable x.1.1.1 x.1.1.2.1, x.2))), (0, []))
      (st.1.2.1.length + st.1.2.2.length + st.2.2.length +
          2 ^ st.1.1.2.1.2 + 2 ^ st.1.1.1.2.1.length + 1) *
        ((encCfg st.1.1).length + st.2.1 + (encNat st.1.2.1.length).length +
          (encNat st.1.2.2.length).length + listMax (fun n => (encNat n).length) st.1.2.1 +
          listMax (fun n => (encNat n).length) st.1.2.2 +
          listMax (fun n => (encNat n).length) st.2.2 + 1) ^ ds ≤ R x ∧
        (encSt st).length ≤ B x := fun x k hk => by
    obtain ⟨h1, h2, h3, h4⟩ := hinv x k hk
    set st := buildModMatrixStep^[k]
      ((((x.1.1, ((x.1.2.1, x.1.1.2.1.length), (2 ^ x.1.1.2.1.length, x.1.2.2))),
        (isCliqueTable x.1.1.1 x.1.1.2.1, x.2))), (0, []))
    have hM1 : 1 ≤ Mf x := Nat.succ_pos _
    have hL1 : 1 ≤ Lf x := Nat.succ_pos _
    have hSlen : x.1.1.2.1.length ≤ Mf x :=
      (length_le_length_encList encNat x.1.1.2.1).trans (by dsimp only [Mf]; omega)
    have hk_le : k ≤ (Mf x) ^ 2 := by
      have h5 : k ≤ x.1.2.2 * x.1.2.2 := hk.trans (by split_ifs <;> omega)
      have hN_M : x.1.2.2 ≤ Mf x := by dsimp only [Mf]; omega
      exact h5.trans (by rw [sq]; exact Nat.mul_le_mul hN_M hN_M)
    have hM_le_sq : Mf x ≤ (Mf x) ^ 2 := Nat.le_self_pow (by decide) _
    have h1_sq : 1 ≤ (Mf x) ^ 2 := Nat.one_le_pow 2 _ hM1
    have hcfg_le : (encCfg st.1.1).length ≤ 16 * Mf x := by
      rw [h1]; dsimp only [encCfg]
      rw [length_encPair, length_encPair, length_encPair, length_encPair, length_encPair,
        length_encPair, encUnary_apply, List.length_replicate, encUnary_apply,
        List.length_replicate, length_encNat_two_pow]
      dsimp only [Mf] at hSlen ⊢; omega
    have hcl_len : st.1.2.1.length = 2 ^ x.1.1.2.1.length := by
      rw [h1]; exact length_isCliqueTable x.1.1.1 x.1.1.2.1
    have hcl_max : listMax (fun n => (encNat n).length) st.1.2.1 ≤ 1 := by
      rw [h1]
      exact listMax_le fun y hy =>
        (length_encNat_mono (mem_isCliqueTable_le_one hy)).trans (by simp [encNat_apply])
    have hacc_max : listMax (fun n => (encNat n).length) st.2.2 ≤ (encNat x.1.2.1).length :=
      listMax_le fun y hy => length_encNat_mono (h4 y hy).le
    have hst2_len : st.2.2.length ≤ (Mf x) ^ 2 * Lf x :=
      h3.trans (Nat.mul_le_mul hk_le ((Nat.le_add_left _ _).trans (Nat.le_add_right _ 1)))
    have hL_tot : st.1.2.1.length + st.1.2.2.length + st.2.2.length +
        2 ^ st.1.1.2.1.2 + 2 ^ st.1.1.1.2.1.length + 1 ≤ 8 * (Mf x) ^ 2 * Lf x := by
      have hp_eq : st.1.1.2.1.2 = x.1.1.2.1.length := by rw [h1]
      have hS_eq : st.1.1.1.2.1 = x.1.1.2.1 := by rw [h1]
      have hall_eq : st.1.2.2 = x.2 := by rw [h1]
      rw [hcl_len, hp_eq, hS_eq, hall_eq]
      have hLf : Lf x ≤ (Mf x) ^ 2 * Lf x := Nat.le_mul_of_pos_left _ h1_sq
      have h2p : 2 ^ x.1.1.2.1.length ≤ Lf x :=
        (Nat.le_add_left _ _).trans (Nat.le_add_right _ 1)
      have hall_L : x.2.length + 1 ≤ Lf x := Nat.add_le_add_right (Nat.le_add_right _ _) 1
      have h8m : 8 * (Mf x) ^ 2 * Lf x = 8 * ((Mf x) ^ 2 * Lf x) := Nat.mul_assoc 8 _ _
      rw [h8m]; linarith only [hst2_len, hLf, h2p, hall_L]
    have hbase : (encCfg st.1.1).length + st.2.1 + (encNat st.1.2.1.length).length +
        (encNat st.1.2.2.length).length + listMax (fun n => (encNat n).length) st.1.2.1 +
        listMax (fun n => (encNat n).length) st.1.2.2 +
        listMax (fun n => (encNat n).length) st.2.2 + 1 ≤ 24 * (Mf x) ^ 2 := by
      have hcl_l : (encNat st.1.2.1.length).length = x.1.1.2.1.length + 1 := by
        rw [hcl_len, length_encNat_two_pow]
      have hall_eq : st.1.2.2 = x.2 := by rw [h1]
      rw [h2, hcl_l, hall_eq]
      have hM_def : Mf x = (encGraph x.1.1.1).length + (encList encNat x.1.1.2.1).length +
        (encList encNat x.1.1.2.2).length + (encNat x.1.2.1).length + x.1.2.2 +
        (encNat x.2.length).length + listMax (fun n => (encNat n).length) x.2 + 1 := rfl
      omega
    refine ⟨Nat.mul_le_mul hL_tot (Nat.pow_le_pow_left hbase ds), ?_⟩
    dsimp only [encSt, encMB, B]
    rw [length_encPair st, length_encPair st.1, length_encPair st.1.2, length_encPair st.2,
      h2, encUnary_apply, List.length_replicate]
    have he1 : (encList encNat st.1.2.1).length ≤ 4 * Lf x := by
      have := (length_encList_le_listMax encNat st.1.2.1).trans
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (show st.1.2.1.length + 1 ≤ Lf x by
          rw [hcl_len]; dsimp only [Lf]; omega) (by omega : _ ≤ 2)))
      omega
    have he2 : (encList encNat st.1.2.2).length ≤ 2 * (Lf x * Mf x) := by
      have hall_eq : st.1.2.2 = x.2 := by rw [h1]
      rw [hall_eq]
      exact (length_encList_le_listMax encNat x.2).trans
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (by dsimp only [Lf]; omega)
          (by dsimp only [Mf]; omega)))
    have he3 : (encList encNat st.2.2).length ≤ 4 * ((Mf x) ^ 3 * Lf x) := by
      have hl : st.2.2.length + 1 ≤ 2 * ((Mf x) ^ 2 * Lf x) := by
        have : 1 ≤ (Mf x) ^ 2 * Lf x := Nat.mul_pos h1_sq hL1; omega
      have hmx : listMax (fun n => (encNat n).length) st.2.2 + 1 ≤ Mf x := by
        dsimp only [Mf] at hacc_max ⊢; omega
      calc (encList encNat st.2.2).length
          ≤ 2 * ((st.2.2.length + 1) * (listMax (fun n => (encNat n).length) st.2.2 + 1)) :=
            length_encList_le_listMax encNat st.2.2
        _ ≤ 2 * (2 * ((Mf x) ^ 2 * Lf x) * Mf x) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul hl hmx)
        _ = 4 * ((Mf x) ^ 3 * Lf x) := by ring
    have hM3 : (Mf x) ^ 2 ≤ (Mf x) ^ 3 * Lf x :=
      (Nat.pow_le_pow_right hM1 (by decide)).trans (Nat.le_mul_of_pos_right _ hL1)
    have hLM : Lf x * Mf x ≤ (Mf x) ^ 3 * Lf x := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
    have hLf3 : Lf x ≤ (Mf x) ^ 3 * Lf x := Nat.le_mul_of_pos_left _ (Nat.one_le_pow 3 _ hM1)
    have hM13 : Mf x ≤ (Mf x) ^ 3 * Lf x :=
      (Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_right _ hL1)
    have h128 : 128 * (Mf x) ^ 3 * Lf x = 128 * ((Mf x) ^ 3 * Lf x) := Nat.mul_assoc 128 _ _
    rw [h128]; linarith only [hcfg_le, hk_le, he1, he2, he3, hM3, hLM, hLf3, hM13, hM1, hL1]
  have hiter := ComputableInO.iterate
    (γ := ((Graph × (List ℕ × List ℕ)) × (ℕ × ℕ)) × List ℕ) (β := MatBuildIn × (ℕ × List ℕ))
    (n := fun x => if x.1.2.1 == 0 then 0 else x.1.2.2 * x.1.2.2)
    (init := fun x => ((((x.1.1, ((x.1.2.1, x.1.1.2.1.length), (2 ^ x.1.1.2.1.length, x.1.2.2))),
      (isCliqueTable x.1.1.1 x.1.1.2.1, x.2))), (0, [])))
    (step := buildModMatrixStep) (R := R) (Q := R) (B := B)
    (hdst.inO.comp hparam) hinit hstep
    (fun x k hk => (hbd_step x k hk).1) (fun x k hk => (hbd_step x k hk).1)
    (fun x k hk => (hbd_step x k hk).2)
  have hproj := (ComputableInO.snd encUnary (encList encNat)).comp
    ((ComputableInO.snd encMB (encPair encUnary (encList encNat))).comp hiter)
  have hfull := (hdq.inO.comp hparam).ite
    (ComputableInO.const (encIn := encIn) (encMid := encList encNat) ([] : List ℕ)) hproj
  let D := dq + dst + Dinit + 2 * ds + 8
  have hD_pos : D ≠ 0 := Nat.succ_ne_zero _
  let Kbig := 24 ^ ds * 8 ^ D + 1
  refine ⟨D, (mono_of_space_le hfull (fun x => ?_) (2048 * Kbig + 2048) fun x => ?_).of_enc_eq
    fun x => by
      simp only [buildModMatrixFor, buildModMatrixFlat_eq, Function.comp_def]
      split_ifs <;> rfl⟩
  · dsimp only [Function.comp_def]
    have hite_le : ∀ {P : Prop} [Decidable P] {a b c : ℕ}, b ≤ c →
        (if P then a else b) ≤ (if P then a else c) := fun h => by
      split_ifs
      · exact le_rfl
      · exact h
    refine Nat.add_le_add_left (hite_le ?_) _
    set nSt := if (x.1.2.1 == 0) = true then 0 else x.1.2.2 * x.1.2.2
    have h1 : R x + B x + ((encNat nSt).length + 1) ^ 2 ≤
        (nSt + 1) * (R x + B x + ((encNat nSt).length + 1) ^ 2) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos nSt)
    have h2 : (encNat nSt).length ≤ ((encNat nSt).length + 1) ^ 2 :=
      (Nat.le_add_right _ 1).trans (Nat.le_self_pow (by decide) _)
    linarith only [h1, h2]
  · dsimp only [Function.comp_def, encIn, encParam, R, B, Mf, Lf]
    set M := (encGraph x.1.1.1).length + (encList encNat x.1.1.2.1).length +
      (encList encNat x.1.1.2.2).length + (encNat x.1.2.1).length + x.1.2.2 +
      (encNat x.2.length).length + listMax (fun n => (encNat n).length) x.2 + 1
    set L := x.2.length + 2 ^ x.1.1.2.1.length + 1
    have hM1 : 1 ≤ M := Nat.succ_pos _
    have hL1 : 1 ≤ L := Nat.succ_pos _
    have hpowM : ∀ e ≤ D, M ^ e ≤ M ^ D := fun e he => Nat.pow_le_pow_right hM1 he
    have h1MD : 1 ≤ L * M ^ D := Nat.mul_le_mul hL1 (Nat.one_le_pow D _ hM1)
    have h1K : 1 ≤ Kbig := Nat.succ_pos _
    have hbase_K : L * M ^ D ≤ Kbig * (L * M ^ D) := Nat.le_mul_of_pos_left _ h1K
    have hparam_le : (encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
        (encPair encNat encUnary) x.1).length + 1 ≤ 8 * M := by
      rw [length_encPair, length_encPair, length_encPair, length_encPair, encUnary_apply,
        List.length_replicate]
      dsimp only [M]; omega
    have hin_big : (encPair (encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
        (encPair encNat encUnary)) (encList encNat) x).length ≤ 20 * (L * M ^ D) := by
      have hl : (encList encNat x.2).length ≤ 2 * (L * M) :=
        (length_encList_le_listMax encNat x.2).trans
          (Nat.mul_le_mul_left 2 (Nat.mul_le_mul
            (Nat.add_le_add_right (Nat.le_add_right _ _) 1)
            (show listMax (fun n => (encNat n).length) x.2 + 1 ≤ M by dsimp only [M]; omega)))
      have hM_b : M ≤ L * M ^ D :=
        (Nat.le_self_pow hD_pos _).trans (Nat.le_mul_of_pos_left _ hL1)
      have hLM_b : L * M ≤ L * M ^ D := Nat.mul_le_mul_left L (Nat.le_self_pow hD_pos _)
      rw [length_encPair x]; omega
    have hparam_K : ∀ e ≤ D,
        ((encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
          (encPair encNat encUnary) x.1).length + 1) ^ e ≤ Kbig * (L * M ^ D) := fun e he => by
      have h8K : 8 ^ D ≤ Kbig := (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))).trans
        (Nat.le_add_right _ 1)
      calc _ ≤ (8 * M) ^ e := Nat.pow_le_pow_left hparam_le e
        _ = 8 ^ e * M ^ e := Nat.mul_pow 8 M e
        _ ≤ 8 ^ D * M ^ D := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) he) (hpowM e he)
        _ ≤ Kbig * (L * M ^ D) := Nat.mul_le_mul h8K (Nat.le_mul_of_pos_left _ hL1)
    have hinit_K : L * M ^ Dinit ≤ Kbig * (L * M ^ D) :=
      (Nat.mul_le_mul_left L (hpowM Dinit (by dsimp only [D]; omega))).trans hbase_K
    set nSt := if x.1.2.1 == 0 then 0 else x.1.2.2 * x.1.2.2
    have hnSt : nSt ≤ M ^ 2 := by
      have h1 : nSt ≤ x.1.2.2 * x.1.2.2 := by dsimp only [nSt]; split_ifs <;> omega
      have hN_M : x.1.2.2 ≤ M := by dsimp only [M]; omega
      exact h1.trans (by rw [sq]; exact Nat.mul_le_mul hN_M hN_M)
    have hnSt1 : nSt + 1 ≤ 2 * M ^ 2 := by
      have : 1 ≤ M ^ 2 := Nat.one_le_pow 2 _ hM1; omega
    have hR_prod : (nSt + 1) * ((8 * M ^ 2 * L) * (24 * M ^ 2) ^ ds) ≤
      16 * (Kbig * (L * M ^ D)) := by
      have h24K : 24 ^ ds ≤ Kbig := (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))).trans
        (Nat.le_add_right _ 1)
      calc _ ≤ (2 * M ^ 2) * ((8 * M ^ 2 * L) * (24 ^ ds * M ^ (2 * ds))) := by
              rw [Nat.mul_pow, ← pow_mul]
              exact Nat.mul_le_mul_right _ hnSt1
        _ = 16 * (24 ^ ds * (L * M ^ (4 + 2 * ds))) := by
              rw [pow_add]
              exact (fun m l k p : ℕ => by ring : ∀ m l k p : ℕ,
                (2 * m ^ 2) * ((8 * m ^ 2 * l) * (k * p)) = 16 * (k * (l * (m ^ 4 * p))))
                M L (24 ^ ds) (M ^ (2 * ds))
        _ ≤ 16 * (Kbig * (L * M ^ D)) :=
              Nat.mul_le_mul_left 16 (Nat.mul_le_mul h24K
                (Nat.mul_le_mul_left L (hpowM (4 + 2 * ds) (by dsimp only [D]; omega))))
    have hB_prod : (nSt + 1) * (128 * M ^ 3 * L) ≤ 256 * (Kbig * (L * M ^ D)) := by
      calc _ ≤ (2 * M ^ 2) * (128 * M ^ 3 * L) := Nat.mul_le_mul_right _ hnSt1
        _ = 256 * (L * M ^ 5) :=
            (fun m l : ℕ => by ring : ∀ m l : ℕ,
              (2 * m ^ 2) * (128 * m ^ 3 * l) = 256 * (l * m ^ 5)) M L
        _ ≤ 256 * (Kbig * (L * M ^ D)) := Nat.mul_le_mul_left 256
            ((Nat.mul_le_mul_left L (hpowM 5 (by dsimp only [D]; omega))).trans hbase_K)
    have hsq_prod : (nSt + 1) * ((encNat nSt).length + 1) ^ 2 ≤ 8 * (Kbig * (L * M ^ D)) := by
      have hnat : (encNat nSt).length + 1 ≤ 2 * M ^ 2 :=
        (Nat.add_le_add_right (length_encNat_le_self nSt) 1).trans hnSt1
      calc _ ≤ (2 * M ^ 2) * (2 * M ^ 2) ^ 2 := Nat.mul_le_mul hnSt1 (Nat.pow_le_pow_left hnat 2)
        _ = 8 * M ^ 6 :=
            (fun m : ℕ => by ring : ∀ m : ℕ, (2 * m ^ 2) * (2 * m ^ 2) ^ 2 = 8 * m ^ 6) M
        _ ≤ 8 * (L * M ^ D) :=
            Nat.mul_le_mul_left 8 ((hpowM 6 (by dsimp only [D]; omega)).trans
              (Nat.le_mul_of_pos_left _ hL1))
        _ ≤ 8 * (Kbig * (L * M ^ D)) := Nat.mul_le_mul_left 8 hbase_K
    set stEnd := buildModMatrixStep^[nSt]
      ((((x.1.1, ((x.1.2.1, x.1.1.2.1.length), (2 ^ x.1.1.2.1.length, x.1.2.2))),
        (isCliqueTable x.1.1.1 x.1.1.2.1, x.2))), (0, []))
    have hEnd_K : (encSt stEnd).length ≤ 256 * (Kbig * (L * M ^ D)) :=
      ((hbd_step x nSt le_rfl).2.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans hB_prod
    have hEnd2_K : (encPair encUnary (encList encNat) stEnd.2).length ≤
        256 * (Kbig * (L * M ^ D)) := by
      dsimp only [encSt] at hEnd_K; rw [length_encPair] at hEnd_K; omega
    have hsum_iter :
        (nSt + 1) * ((8 * M ^ 2 * L) * (24 * M ^ 2) ^ ds + 128 * M ^ 3 * L +
          ((encNat nSt).length + 1) ^ 2) =
        (nSt + 1) * ((8 * M ^ 2 * L) * (24 * M ^ 2) ^ ds) + (nSt + 1) * (128 * M ^ 3 * L) +
          (nSt + 1) * ((encNat nSt).length + 1) ^ 2 := by
      rw [Nat.mul_add, Nat.mul_add]
    have hite_q : ∀ u v : ℕ, (if (x.1.2.1 == 0) = true then u else v) ≤ u + v := by
      cases (x.1.2.1 == 0) <;> intro u v
      · exact Nat.le_add_left v u
      · exact Nat.le_add_right u v
    have hrhs : (2048 * Kbig + 2048) * (L * M ^ D + 1) =
        2048 * (Kbig * (L * M ^ D)) + 2048 * Kbig + 2048 * (L * M ^ D) + 2048 :=
      (fun a b c d : ℕ => by ring : ∀ a b c d : ℕ, (a * b + c) * (d + 1) =
        a * (b * d) + a * b + c * d + c) 2048 Kbig 2048 (L * M ^ D)
    rw [hrhs]
    refine (Nat.add_le_add_left (hite_q _ _) _).trans ?_
    have hq_K := hparam_K dq (by dsimp only [D]; omega)
    have hst_K := hparam_K dst (by dsimp only [D]; omega)
    rw [hsum_iter]
    linarith only [hin_big, hbase_K, h1MD, h1K, hinit_K, hR_prod, hB_prod, hsq_prod, hEnd_K,
      hEnd2_K, hq_K, hst_K]

end Papers.arxiv_2509_12347
