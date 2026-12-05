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

public import Papers.arxiv_2509_12347.ModulatorMatrixTime

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Tape Complexity of `mulPureFactors` and `evalModType`

This module establishes the `O((|allVals| + 2^p) · poly)` multi-tape Turing machine complexity of
`mulPureFactors` and the full single-type modulator polynomial verifier `evalModType`
(`ModulatorVerifier.lean`) with zero `4^p` blowup.
-/

public section

namespace Papers.arxiv_2509_12347

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### 3. Pure-`S` Factor Multiplication Complexity (`mulPureFor`) -/

private def mulPureFor (G : Graph) (S : List ℕ) (q n t₀ : ℕ) (allVals initTab : List ℕ) :
    List ℕ :=
  if q == 0 then []
  else mulPureFactors q S.length (2 ^ S.length) n t₀ (isCliqueTable G S) allVals initTab

private lemma mulPureFor_bounds {G : Graph} {S : List ℕ} {q n t₀ : ℕ} (hq : 0 < q)
    (allVals initTab : List ℕ) (hi_len : initTab.length ≤ 2 ^ S.length)
    (hi_mem : ∀ y ∈ initTab, y < q) :
    (mulPureFor G S q n t₀ allVals initTab).length ≤ 2 ^ S.length ∧
      ∀ y ∈ mulPureFor G S q n t₀ allVals initTab, y < q := by
  have hq0 : (q == 0) = false := beq_false_of_ne hq.ne'
  rw [mulPureFor, ite_eq_right (by simp [hq0]), mulPureFactors_eq]
  have hinv : ∀ k,
      let st := mulPureStep^[k]
        ((((q, S.length), (2 ^ S.length, n)), (isCliqueTable G S, allVals)), (0, initTab))
      st.1 = (((q, S.length), (2 ^ S.length, n)), (isCliqueTable G S, allVals)) ∧
        st.2.1 = k ∧ st.2.2.length ≤ 2 ^ S.length ∧ ∀ y ∈ st.2.2, y < q := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl, hi_len, hi_mem⟩
    | succ k ih =>
      obtain ⟨h1, h2, h3, _⟩ := ih
      rw [Function.iterate_succ_apply', mulPureStep_eq, h1, h2]
      refine ⟨rfl, rfl, ?_, mem_sqMul_lt hq _ _⟩
      have hfac_l : (zipTab (fun a b => a * b % q) S.length (isCliqueTable G S)
          (sliceList ((4 * n * n + k) * 2 ^ S.length) (2 ^ S.length) allVals)).length ≤
          2 ^ S.length := by
        rw [length_zipTab, length_isCliqueTable, sliceList_eq]
        have htk := List.length_take_le (2 ^ S.length)
          (allVals.drop ((4 * n * n + k) * 2 ^ S.length))
        omega
      exact (length_sqMul_le_max q S.length _ _).trans (max_le (max_le h3 hfac_l) le_rfl)
  exact ⟨(hinv t₀).2.2.1, (hinv t₀).2.2.2⟩

private lemma computableInO_mulPureStep :
    ∃ d, ComputableInO mulPureStep
      (encPair
        (encPair (encPair (encPair encNat encUnary) (encPair encNat encUnary))
          (encPair (encList encNat) (encList encNat)))
        (encPair encUnary (encList encNat)))
      (encPair
        (encPair (encPair (encPair encNat encUnary) (encPair encNat encUnary))
          (encPair (encList encNat) (encList encNat)))
        (encPair encUnary (encList encNat)))
      (fun st =>
        (st.1.2.1.length + st.1.2.2.length + st.2.2.length + 2 ^ st.1.1.1.2 + 1) *
        ((encNat st.1.1.1.1).length + st.1.1.1.2 + (encNat st.1.1.2.1).length + st.1.1.2.2 +
          st.2.1 + (encNat st.1.2.2.length).length +
          listMax (fun n => (encNat n).length) st.1.2.1 +
          listMax (fun n => (encNat n).length) st.1.2.2 +
          listMax (fun n => (encNat n).length) st.2.2 + 1) ^ d)
      (fun st =>
        (st.1.2.1.length + st.1.2.2.length + st.2.2.length + 2 ^ st.1.1.1.2 + 1) *
        ((encNat st.1.1.1.1).length + st.1.1.1.2 + (encNat st.1.1.2.1).length + st.1.1.2.2 +
          st.2.1 + (encNat st.1.2.2.length).length +
          listMax (fun n => (encNat n).length) st.1.2.1 +
          listMax (fun n => (encNat n).length) st.1.2.2 +
          listMax (fun n => (encNat n).length) st.2.2 + 1) ^ d) := by
  let encCfg := encPair (encPair encNat encUnary) (encPair encNat encUnary)
  let encTabs := encPair (encList encNat) (encList encNat)
  let encPM := encPair encCfg encTabs
  let encSt := encPair encPM (encPair encUnary (encList encNat))
  let encSmall := encPair encCfg encUnary
  have hPM := ComputableInO.fst encPM (encPair encUnary (encList encNat))
  have hsmall : ComputableInO (fun st : PureMulIn × (ℕ × List ℕ) => (st.1.1, st.2.1))
      encSt encSmall (fun st => (encSt st).length) (fun st => (encSt st).length) :=
    mono_same (((ComputableInO.fst encCfg encTabs).comp hPM).prod
      ((ComputableInO.fst encUnary (encList encNat)).comp
        (ComputableInO.snd encPM (encPair encUnary (encList encNat))))) 8 fun st => by
      dsimp only [Function.comp_def, encSt, encPM]; rw [length_encPair]; omega
  have hcl : ComputableInO (fun st : PureMulIn × (ℕ × List ℕ) => st.1.2.1) encSt (encList encNat)
      (fun st => (encSt st).length) (fun st => (encSt st).length) :=
    mono_same ((ComputableInO.fst (encList encNat) (encList encNat)).comp
      ((ComputableInO.snd encCfg encTabs).comp hPM)) 8 fun st => by
      dsimp only [Function.comp_def, encSt, encPM, encTabs]; rw [length_encPair, length_encPair]
      omega
  have hall : ComputableInO (fun st : PureMulIn × (ℕ × List ℕ) => st.1.2.2) encSt (encList encNat)
      (fun st => (encSt st).length) (fun st => (encSt st).length) :=
    mono_same ((ComputableInO.snd (encList encNat) (encList encNat)).comp
      ((ComputableInO.snd encCfg encTabs).comp hPM)) 8 fun st => by
      dsimp only [Function.comp_def, encSt, encPM, encTabs]; rw [length_encPair, length_encPair]
      omega
  have hacc : ComputableInO (fun st : PureMulIn × (ℕ × List ℕ) => st.2.2) encSt (encList encNat)
      (fun st => (encSt st).length) (fun st => (encSt st).length) :=
    mono_same ((ComputableInO.snd encUnary (encList encNat)).comp
      (ComputableInO.snd encPM (encPair encUnary (encList encNat)))) 4 fun st => by
      dsimp only [Function.comp_def, encSt]; rw [length_encPair]; omega
  have hQP_p : ComputableInPolyTime (fun s : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => s.1.1)
      encSmall (encPair encNat encUnary) := (fst _ _).comp (fst _ _)
  have hinc_p : ComputableInPolyTime (fun s : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => s.2 + 1)
      encSmall encUnary :=
    ComputableInPolyTime.unary_add' (snd _ _) (const (encOut := encUnary) 1)
  have hslice_p : ComputableInPolyTime
      (fun s : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => ((4 * s.1.2.2 * s.1.2.2 + s.2) * s.1.2.1, s.1.2.1))
      encSmall (encPair encNat encNat) := by
    have hn : ComputableInPolyTime (fun s : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => s.1.2.2)
        encSmall encUnary := (snd _ _).comp ((snd _ _).comp (fst _ _))
    have h2p : ComputableInPolyTime (fun s : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => s.1.2.1)
        encSmall encNat := (fst _ _).comp ((snd _ _).comp (fst _ _))
    have h4nn := ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' (const (encOut := encUnary) 4) hn) hn
    have hblk := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' h4nn (snd _ _))
    exact (ComputableInPolyTime.binary_mul' hblk h2p).pair h2p
  obtain ⟨dqp, _, hdqp⟩ := hQP_p.exists_degree
  obtain ⟨dinc, _, hdinc⟩ := hinc_p.exists_degree
  obtain ⟨dix, _, hdix⟩ := hslice_p.exists_degree
  obtain ⟨dsl, hslice⟩ := computableInO_sliceList
  obtain ⟨dz, hzip⟩ := computableInO_zipTab encNat encNat encNat
    (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul'
        ((fst encNat encNat).comp (snd encNat (encPair encNat encNat)))
        ((snd encNat encNat).comp (snd encNat (encPair encNat encNat))))
      (fst encNat (encPair encNat encNat)))
  obtain ⟨dm, hmul⟩ := computableInO_sqMul
  have hQP := hdqp.inO.comp hsmall
  have hfac := hzip.comp (hQP.prod (hcl.prod (hslice.comp ((hdix.inO.comp hsmall).prod hall))))
  have hprod := hmul.comp (hQP.prod (hacc.prod hfac))
  have hfull := hPM.prod ((hdinc.inO.comp hsmall).prod hprod)
  let D := dqp + dinc + dix + dsl + dz + dm + 4
  have hD_pos : D ≠ 0 := Nat.succ_ne_zero _
  refine ⟨D, (mono_same hfull (2048 * 16 ^ D + 2048) fun st => ?_).of_enc_eq fun st =>
    congrArg encSt (by simp [mulPureStep_eq])⟩
  dsimp only [Function.comp_def, encSt, encPM, encCfg, encTabs, encSmall]
  set M := (encNat st.1.1.1.1).length + st.1.1.1.2 + (encNat st.1.1.2.1).length + st.1.1.2.2 +
    st.2.1 + (encNat st.1.2.2.length).length +
    listMax (fun n => (encNat n).length) st.1.2.1 +
    listMax (fun n => (encNat n).length) st.1.2.2 +
    listMax (fun n => (encNat n).length) st.2.2 + 1
  set L := st.1.2.1.length + st.1.2.2.length + st.2.2.length + 2 ^ st.1.1.1.2 + 1
  have hM1 : 1 ≤ M := Nat.succ_pos _
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have h2p0 : 0 < 2 ^ st.1.1.1.2 := Nat.pow_pos (by decide)
  have h16D : 1 ≤ 16 ^ D := Nat.one_le_pow D 16 (by decide)
  have h1MD : 1 ≤ L * M ^ D := Nat.mul_le_mul hL1 (Nat.one_le_pow D _ hM1)
  have h16_big : L * M ^ D ≤ 16 ^ D * (L * M ^ D) := Nat.le_mul_of_pos_left _ h16D
  have hM_big : M ≤ L * M ^ D := (Nat.le_self_pow hD_pos _).trans (Nat.le_mul_of_pos_left _ hL1)
  have hpowM : ∀ e ≤ D, M ^ e ≤ M ^ D := fun e he => Nat.pow_le_pow_right hM1 he
  have hpow_base : ∀ (X e : ℕ), X ≤ 16 * M → e ≤ D → X ^ e ≤ 16 ^ D * M ^ D := fun X e hX he =>
    calc X ^ e ≤ (16 * M) ^ e := Nat.pow_le_pow_left hX e
      _ = 16 ^ e * M ^ e := Nat.mul_pow 16 M e
      _ ≤ 16 ^ D * M ^ D := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) he) (hpowM e he)
  have hsmall_le : (encPair (encPair (encPair encNat encUnary) (encPair encNat encUnary)) encUnary
      (st.1.1, st.2.1)).length + 1 ≤ 12 * M := by
    rw [length_encPair, length_encPair, length_encPair, length_encPair,
      encUnary_apply, List.length_replicate, encUnary_apply, List.length_replicate,
      encUnary_apply, List.length_replicate]
    dsimp only [M]; omega
  have hsm_pow : ∀ e ≤ D, ((encPair (encPair (encPair encNat encUnary) (encPair encNat encUnary))
      encUnary (st.1.1, st.2.1)).length + 1) ^ e ≤ 16 ^ D * (L * M ^ D) := fun e he =>
    (hpow_base _ e (by omega) he).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hL1))
  have hst_big : (encPair (encPair (encPair (encPair encNat encUnary) (encPair encNat encUnary))
      (encPair (encList encNat) (encList encNat))) (encPair encUnary (encList encNat)) st).length ≤
      64 * (L * M ^ D) := by
    have hc1 : (encList encNat st.1.2.1).length ≤ 2 * (L * M) :=
      (length_encList_le_listMax encNat st.1.2.1).trans
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul
          (show st.1.2.1.length + 1 ≤ L by dsimp only [L]; omega)
          (show listMax (fun n => (encNat n).length) st.1.2.1 + 1 ≤ M by dsimp only [M]; omega)))
    have hc2 : (encList encNat st.1.2.2).length ≤ 2 * (L * M) :=
      (length_encList_le_listMax encNat st.1.2.2).trans
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul
          (show st.1.2.2.length + 1 ≤ L by dsimp only [L]; omega)
          (show listMax (fun n => (encNat n).length) st.1.2.2 + 1 ≤ M by dsimp only [M]; omega)))
    have hc3 : (encList encNat st.2.2).length ≤ 2 * (L * M) :=
      (length_encList_le_listMax encNat st.2.2).trans
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul
          (show st.2.2.length + 1 ≤ L by dsimp only [L]; omega)
          (show listMax (fun n => (encNat n).length) st.2.2 + 1 ≤ M by dsimp only [M]; omega)))
    have hLM : L * M ≤ L * M ^ D := Nat.mul_le_mul_left L (Nat.le_self_pow hD_pos _)
    rw [length_encPair st, length_encPair st.1, length_encPair st.1.1, length_encPair st.1.1.1,
      length_encPair st.1.1.2, length_encPair st.1.2, length_encPair st.2,
      encUnary_apply, List.length_replicate, encUnary_apply, List.length_replicate,
      encUnary_apply, List.length_replicate]
    have hM_def : M = (encNat st.1.1.1.1).length + st.1.1.1.2 + (encNat st.1.1.2.1).length +
      st.1.1.2.2 + st.2.1 + (encNat st.1.2.2.length).length +
      listMax (fun n => (encNat n).length) st.1.2.1 +
      listMax (fun n => (encNat n).length) st.1.2.2 +
      listMax (fun n => (encNat n).length) st.2.2 + 1 := rfl
    linarith only [hc1, hc2, hc3, hLM, hM_big, h1MD, hM_def]
  set sl := sliceList ((4 * st.1.1.2.2 * st.1.1.2.2 + st.2.1) * st.1.1.2.1) st.1.1.2.1 st.1.2.2
  set fac := zipTab (fun a b => (a * b) % st.1.1.1.1) st.1.1.1.2 st.1.2.1 sl
  have hsl_len : sl.length ≤ st.1.2.2.length := by
    dsimp only [sl]; rw [sliceList_eq]; exact (List.length_take_le' _ _).trans (by simp)
  have hsl_max : listMax (fun n => (encNat n).length) sl ≤
      listMax (fun n => (encNat n).length) st.1.2.2 := by
    refine listMax_le fun y hy => ?_
    dsimp only [sl] at hy; rw [sliceList_eq] at hy
    exact le_listMax (f := fun n => (encNat n).length)
      (List.mem_of_mem_drop (List.mem_of_mem_take hy))
  have hfac_len : fac.length ≤ st.1.2.1.length + st.1.2.2.length := by
    dsimp only [fac]; rw [length_zipTab]; omega
  have hfac_max : listMax (fun n => (encNat n).length) fac ≤ 2 * M := by
    refine listMax_le fun y hy => ?_
    obtain ⟨r, hr, s, hs, rfl⟩ := mem_zipTab_mem hy
    have hb : ∀ z ∈ st.1.2.1 ++ sl, (encNat z).length ≤ M := fun z hz => by
      rcases List.mem_append.mp hz with hz | hz
      · exact (le_listMax (f := fun n => (encNat n).length) hz).trans (by dsimp only [M]; omega)
      · exact ((le_listMax (f := fun n => (encNat n).length) hz).trans hsl_max).trans
          (by dsimp only [M]; omega)
    exact ((length_encNat_mod_le _ _).trans (length_encNat_mul_le r s)).trans
      (by have := hb r hr; have := hb s hs; omega)
  have hidx_len : (encNat ((4 * st.1.1.2.2 * st.1.1.2.2 + st.2.1) * st.1.1.2.1)).length ≤
    8 * M := by
    have h1 := length_encNat_mul_le (4 * st.1.1.2.2 * st.1.1.2.2 + st.2.1) st.1.1.2.1
    have h2 : 4 * st.1.1.2.2 * st.1.1.2.2 + st.2.1 ≤
      (4 * st.1.1.2.2 + 1) * (st.1.1.2.2 + st.2.1 + 1) := by
      have : 4 * st.1.1.2.2 * st.1.1.2.2 + st.2.1 ≤
          4 * st.1.1.2.2 * st.1.1.2.2 + 4 * st.1.1.2.2 * st.2.1 + 4 * st.1.1.2.2 +
            st.1.1.2.2 + st.2.1 + 1 := by omega
      calc _ ≤ _ := this
        _ = (4 * st.1.1.2.2 + 1) * (st.1.1.2.2 + st.2.1 + 1) := by ring
    have h3 := (length_encNat_mono h2).trans (length_encNat_mul_le _ _)
    have h4 := length_encNat_le_self (4 * st.1.1.2.2 + 1)
    have h5 := length_encNat_le_self (st.1.1.2.2 + st.2.1 + 1)
    dsimp only [M]; omega
  have hsl_big : (st.1.2.2.length + 1) *
      ((encNat ((4 * st.1.1.2.2 * st.1.1.2.2 + st.2.1) * st.1.1.2.1)).length +
        (encNat st.1.1.2.1).length + (encNat st.1.2.2.length).length +
        listMax (fun n => (encNat n).length) st.1.2.2 + 1) ^ dsl ≤ 16 ^ D * (L * M ^ D) := by
    have hp := hpow_base
      ((encNat ((4 * st.1.1.2.2 * st.1.1.2.2 + st.2.1) * st.1.1.2.1)).length +
        (encNat st.1.1.2.1).length + (encNat st.1.2.2.length).length +
        listMax (fun n => (encNat n).length) st.1.2.2 + 1) dsl
      (by dsimp only [M] at hidx_len ⊢; omega) (by dsimp only [D]; omega)
    calc _ ≤ L * (16 ^ D * M ^ D) :=
          Nat.mul_le_mul (show st.1.2.2.length + 1 ≤ L by dsimp only [L]; omega) hp
      _ = 16 ^ D * (L * M ^ D) := Nat.mul_left_comm L (16 ^ D) (M ^ D)
  have hzip_big : (st.1.2.1.length + sl.length + 1) *
      (st.1.1.1.2 + (encNat st.1.1.1.1).length +
        listMax (fun n => (encNat n).length) st.1.2.1 +
        listMax (fun n => (encNat n).length) sl + 1) ^ dz ≤ 16 ^ D * (L * M ^ D) := by
    have hp := hpow_base
      (st.1.1.1.2 + (encNat st.1.1.1.1).length +
        listMax (fun n => (encNat n).length) st.1.2.1 +
        listMax (fun n => (encNat n).length) sl + 1) dz
      (by dsimp only [M] at hsl_max ⊢; omega) (by dsimp only [D]; omega)
    calc _ ≤ L * (16 ^ D * M ^ D) :=
          Nat.mul_le_mul (show st.1.2.1.length + sl.length + 1 ≤ L by dsimp only [L]; omega) hp
      _ = 16 ^ D * (L * M ^ D) := Nat.mul_left_comm L (16 ^ D) (M ^ D)
  have hmul_big : (st.2.2.length + fac.length + 2 ^ st.1.1.1.2) *
      (st.1.1.1.2 + (encNat st.1.1.1.1).length +
        listMax (fun n => (encNat n).length) st.2.2 +
        listMax (fun n => (encNat n).length) fac + 1) ^ dm ≤ 16 ^ D * (L * M ^ D) := by
    have hp := hpow_base
      (st.1.1.1.2 + (encNat st.1.1.1.1).length +
        listMax (fun n => (encNat n).length) st.2.2 +
        listMax (fun n => (encNat n).length) fac + 1) dm
      (by dsimp only [M] at hfac_max ⊢; omega) (by dsimp only [D]; omega)
    calc _ ≤ L * (16 ^ D * M ^ D) :=
          Nat.mul_le_mul (show st.2.2.length + fac.length + 2 ^ st.1.1.1.2 ≤ L by
            dsimp only [L]; omega) hp
      _ = 16 ^ D * (L * M ^ D) := Nat.mul_left_comm L (16 ^ D) (M ^ D)
  have hrhs : (2048 * 16 ^ D + 2048) * (L * M ^ D + 1) =
      2048 * (16 ^ D * (L * M ^ D)) + 2048 * 16 ^ D + 2048 * (L * M ^ D) + 2048 :=
    (fun a b c d : ℕ => by ring : ∀ a b c d : ℕ, (a * b + c) * (d + 1) =
      a * (b * d) + a * b + c * d + c) 2048 (16 ^ D) 2048 (L * M ^ D)
  rw [hrhs]
  linarith only [h16D, h1MD, h16_big, hst_big, hsl_big, hzip_big, hmul_big,
    hsm_pow dqp (by dsimp only [D]; omega), hsm_pow dinc (by dsimp only [D]; omega),
    hsm_pow dix (by dsimp only [D]; omega)]

private lemma computableInO_mulPureFor :
    ∃ d, ComputableInO
      (fun x : ((Graph × List ℕ) × ((ℕ × ℕ) × ℕ)) × (List ℕ × List ℕ) =>
        mulPureFor x.1.1.1 x.1.1.2 x.1.2.1.1 x.1.2.1.2 x.1.2.2 x.2.1 x.2.2)
      (encPair
        (encPair (encPair encGraph (encList encNat))
          (encPair (encPair encNat encUnary) encUnary))
        (encPair (encList encNat) (encList encNat)))
      (encList encNat)
      (fun x => (x.2.1.length + x.2.2.length + 2 ^ x.1.1.2.length + 1) *
        ((encGraph x.1.1.1).length + (encList encNat x.1.1.2).length +
          (encNat x.1.2.1.1).length + x.1.2.1.2 + x.1.2.2 +
          (encNat x.2.1.length).length + listMax (fun n => (encNat n).length) x.2.1 +
          listMax (fun n => (encNat n).length) x.2.2 + 1) ^ d)
      (fun x => (x.2.1.length + x.2.2.length + 2 ^ x.1.1.2.length + 1) *
        ((encGraph x.1.1.1).length + (encList encNat x.1.1.2).length +
          (encNat x.1.2.1.1).length + x.1.2.1.2 + x.1.2.2 +
          (encNat x.2.1.length).length + listMax (fun n => (encNat n).length) x.2.1 +
          listMax (fun n => (encNat n).length) x.2.2 + 1) ^ d) := by
  let encParam := encPair (encPair encGraph (encList encNat))
    (encPair (encPair encNat encUnary) encUnary)
  let encTabs := encPair (encList encNat) (encList encNat)
  let encIn := encPair encParam encTabs
  let encCfg := encPair (encPair encNat encUnary) (encPair encNat encUnary)
  let encPM := encPair encCfg encTabs
  let encSt := encPair encPM (encPair encUnary (encList encNat))
  have hGS_p : ComputableInPolyTime
      (fun r : (Graph × List ℕ) × ((ℕ × ℕ) × ℕ) => r.1)
      encParam (encPair encGraph (encList encNat)) := fst _ _
  have hq0_p : ComputableInPolyTime
      (fun r : (Graph × List ℕ) × ((ℕ × ℕ) × ℕ) => r.2.1.1 == 0) encParam encBool := by
    have hlt := ComputableInPolyTime.binary_lt'
      ((fst _ _).comp ((fst _ _).comp (snd _ _))) (const (encIn := encParam) (encOut := encNat) 1)
    convert hlt using 1; funext ⟨_, ⟨⟨q, _⟩, _⟩⟩; cases q <;> rfl
  have hsteps_p : ComputableInPolyTime
      (fun r : (Graph × List ℕ) × ((ℕ × ℕ) × ℕ) => if r.2.1.1 == 0 then 0 else r.2.2)
      encParam encNat :=
    ComputableInPolyTime.ite hq0_p (const (encOut := encNat) 0)
      (ComputableInPolyTime.unary_to_binary.comp ((snd _ _).comp (snd _ _)))
  have hcfg_p : ComputableInPolyTime
      (fun r : (Graph × List ℕ) × ((ℕ × ℕ) × ℕ) =>
        ((r.2.1.1, r.1.2.length), (2 ^ r.1.2.length, r.2.1.2)))
      encParam encCfg := by
    dsimp only [encCfg]
    have hp : ComputableInPolyTime
        (fun r : (Graph × List ℕ) × ((ℕ × ℕ) × ℕ) => r.1.2.length) encParam encUnary :=
      (ComputableInPolyTime.length_list encNat).comp ((snd _ _).comp (fst _ _))
    have hq_p : ComputableInPolyTime
        (fun r : (Graph × List ℕ) × ((ℕ × ℕ) × ℕ) => r.2.1.1) encParam encNat :=
      (fst encNat encUnary).comp ((fst _ _).comp (snd _ _))
    have hn_p : ComputableInPolyTime
        (fun r : (Graph × List ℕ) × ((ℕ × ℕ) × ℕ) => r.2.1.2) encParam encUnary :=
      (snd encNat encUnary).comp ((fst _ _).comp (snd _ _))
    have h2p : ComputableInPolyTime
        (fun r : (Graph × List ℕ) × ((ℕ × ℕ) × ℕ) => 2 ^ r.1.2.length) encParam encNat :=
      polyTime_two_pow.comp hp
    have hleft : ComputableInPolyTime
        (fun r : (Graph × List ℕ) × ((ℕ × ℕ) × ℕ) => (r.2.1.1, r.1.2.length))
        encParam (encPair encNat encUnary) := hq_p.pair hp
    have hright : ComputableInPolyTime
        (fun r : (Graph × List ℕ) × ((ℕ × ℕ) × ℕ) => (2 ^ r.1.2.length, r.2.1.2))
        encParam (encPair encNat encUnary) := h2p.pair hn_p
    exact hleft.pair hright
  obtain ⟨dq, _, hdq⟩ := hq0_p.exists_degree
  obtain ⟨dst, _, hdst⟩ := hsteps_p.exists_degree
  obtain ⟨dcf, _, hdcf⟩ := hcfg_p.exists_degree
  obtain ⟨dgs, _, hdgs⟩ := hGS_p.exists_degree
  obtain ⟨dcl, hcl_o⟩ := computableInO_isCliqueTable
  obtain ⟨ds, hstep⟩ := computableInO_mulPureStep
  have hparam := ComputableInO.fst encParam encTabs
  have hall : ComputableInO (fun x : _ × (List ℕ × List ℕ) => x.2.1) encIn (encList encNat)
      (fun x => (encIn x).length) (fun x => (encIn x).length) :=
    mono_same ((ComputableInO.fst (encList encNat) (encList encNat)).comp
      (ComputableInO.snd encParam encTabs)) 4 fun x => by
      dsimp only [Function.comp_def, encIn, encTabs]; rw [length_encPair]; omega
  have hinitT : ComputableInO (fun x : _ × (List ℕ × List ℕ) => x.2.2) encIn (encList encNat)
      (fun x => (encIn x).length) (fun x => (encIn x).length) :=
    mono_same ((ComputableInO.snd (encList encNat) (encList encNat)).comp
      (ComputableInO.snd encParam encTabs)) 4 fun x => by
      dsimp only [Function.comp_def, encIn, encTabs]; rw [length_encPair]; omega
  have hcl := hcl_o.comp (hdgs.inO.comp hparam)
  have hinit := ((hdcf.inO.comp hparam).prod (hcl.prod hall)).prod
    ((ComputableInO.const (encIn := encIn) (encMid := encUnary) 0).prod hinitT)
  have hinv : ∀ (x : ((Graph × List ℕ) × ((ℕ × ℕ) × ℕ)) × (List ℕ × List ℕ)) (k : ℕ),
      k ≤ (if x.1.2.1.1 == 0 then 0 else x.1.2.2) →
      let st := mulPureStep^[k]
        ((((x.1.2.1.1, x.1.1.2.length), (2 ^ x.1.1.2.length, x.1.2.1.2)),
          (isCliqueTable x.1.1.1 x.1.1.2, x.2.1)), (0, x.2.2))
      st.1 = (((x.1.2.1.1, x.1.1.2.length), (2 ^ x.1.1.2.length, x.1.2.1.2)),
          (isCliqueTable x.1.1.1 x.1.1.2, x.2.1)) ∧
        st.2.1 = k ∧ st.2.2.length ≤ x.2.2.length + 2 ^ x.1.1.2.length ∧
        listMax (fun n => (encNat n).length) st.2.2 ≤
          max (listMax (fun n => (encNat n).length) x.2.2) (encNat x.1.2.1.1).length := by
    intro x k
    induction k with
    | zero => intro _; exact ⟨rfl, rfl, Nat.le_add_right _ _, le_max_left _ _⟩
    | succ k ih =>
      intro hk
      have hqpos : 0 < x.1.2.1.1 := by
        by_contra h; push Not at h
        have h0 : x.1.2.1.1 = 0 := Nat.eq_zero_of_le_zero h
        simp [h0] at hk
      obtain ⟨h1, h2, h3, _⟩ := ih (by omega)
      rw [Function.iterate_succ_apply', mulPureStep_eq, h1, h2]
      refine ⟨rfl, rfl, ?_, ?_⟩
      · have hfac_l : (zipTab (fun a b => a * b % x.1.2.1.1) x.1.1.2.length
            (isCliqueTable x.1.1.1 x.1.1.2)
            (sliceList ((4 * x.1.2.1.2 * x.1.2.1.2 + k) * 2 ^ x.1.1.2.length)
              (2 ^ x.1.1.2.length) x.2.1)).length ≤ 2 ^ x.1.1.2.length := by
          rw [length_zipTab, length_isCliqueTable, sliceList_eq]
          have htk := List.length_take_le (2 ^ x.1.1.2.length)
            (x.2.1.drop ((4 * x.1.2.1.2 * x.1.2.1.2 + k) * 2 ^ x.1.1.2.length))
          omega
        exact (length_sqMul_le_max _ _ _ _).trans
          (max_le (max_le h3 (hfac_l.trans (Nat.le_add_left _ _))) (Nat.le_add_left _ _))
      · exact listMax_le fun y hy =>
          (length_encNat_mono (mem_sqMul_lt hqpos _ _ y hy).le).trans (le_max_right _ _)
  let Mf : ((Graph × List ℕ) × ((ℕ × ℕ) × ℕ)) × (List ℕ × List ℕ) → ℕ := fun x =>
    (encGraph x.1.1.1).length + (encList encNat x.1.1.2).length +
      (encNat x.1.2.1.1).length + x.1.2.1.2 + x.1.2.2 +
      (encNat x.2.1.length).length + listMax (fun n => (encNat n).length) x.2.1 +
      listMax (fun n => (encNat n).length) x.2.2 + 1
  let Lf : ((Graph × List ℕ) × ((ℕ × ℕ) × ℕ)) × (List ℕ × List ℕ) → ℕ := fun x =>
    x.2.1.length + x.2.2.length + 2 ^ x.1.1.2.length + 1
  let R : ((Graph × List ℕ) × ((ℕ × ℕ) × ℕ)) × (List ℕ × List ℕ) → ℕ := fun x =>
    (4 * Lf x) * (8 * Mf x) ^ ds
  let B : ((Graph × List ℕ) × ((ℕ × ℕ) × ℕ)) × (List ℕ × List ℕ) → ℕ := fun x =>
    128 * Mf x * Lf x
  have hbd_step : ∀ (x : ((Graph × List ℕ) × ((ℕ × ℕ) × ℕ)) × (List ℕ × List ℕ)) (k : ℕ),
      k ≤ (if x.1.2.1.1 == 0 then 0 else x.1.2.2) →
      let st := mulPureStep^[k]
        ((((x.1.2.1.1, x.1.1.2.length), (2 ^ x.1.1.2.length, x.1.2.1.2)),
          (isCliqueTable x.1.1.1 x.1.1.2, x.2.1)), (0, x.2.2))
      (st.1.2.1.length + st.1.2.2.length + st.2.2.length + 2 ^ st.1.1.1.2 + 1) *
        ((encNat st.1.1.1.1).length + st.1.1.1.2 + (encNat st.1.1.2.1).length + st.1.1.2.2 +
          st.2.1 + (encNat st.1.2.2.length).length +
          listMax (fun n => (encNat n).length) st.1.2.1 +
          listMax (fun n => (encNat n).length) st.1.2.2 +
          listMax (fun n => (encNat n).length) st.2.2 + 1) ^ ds ≤ R x ∧
        (encSt st).length ≤ B x := fun x k hk => by
    obtain ⟨h1, h2, h3, h4⟩ := hinv x k hk
    set st := mulPureStep^[k]
      ((((x.1.2.1.1, x.1.1.2.length), (2 ^ x.1.1.2.length, x.1.2.1.2)),
        (isCliqueTable x.1.1.1 x.1.1.2, x.2.1)), (0, x.2.2))
    have hM1 : 1 ≤ Mf x := Nat.succ_pos _
    have hL1 : 1 ≤ Lf x := Nat.succ_pos _
    have hSlen : x.1.1.2.length ≤ Mf x :=
      (length_le_length_encList encNat x.1.1.2).trans (by dsimp only [Mf]; omega)
    have hk_le : k ≤ Mf x := by
      have hk1 : k ≤ x.1.2.2 := hk.trans (by split_ifs <;> omega)
      exact hk1.trans (by dsimp only [Mf]; omega)
    have hcl_len : st.1.2.1.length = 2 ^ x.1.1.2.length := by
      rw [h1]; exact length_isCliqueTable x.1.1.1 x.1.1.2
    have hcl_max : listMax (fun n => (encNat n).length) st.1.2.1 ≤ 1 := by
      rw [h1]; exact listMax_le fun y hy =>
        (length_encNat_mono (mem_isCliqueTable_le_one hy)).trans (by simp [encNat_apply])
    have hL_tot : st.1.2.1.length + st.1.2.2.length + st.2.2.length + 2 ^ st.1.1.1.2 + 1 ≤
        4 * Lf x := by
      have hp_eq : st.1.1.1.2 = x.1.1.2.length := by rw [h1]
      have hall_eq : st.1.2.2 = x.2.1 := by rw [h1]
      rw [hcl_len, hp_eq, hall_eq]; dsimp only [Lf]; omega
    have hbase : (encNat st.1.1.1.1).length + st.1.1.1.2 + (encNat st.1.1.2.1).length +
        st.1.1.2.2 + st.2.1 + (encNat st.1.2.2.length).length +
        listMax (fun n => (encNat n).length) st.1.2.1 +
        listMax (fun n => (encNat n).length) st.1.2.2 +
        listMax (fun n => (encNat n).length) st.2.2 + 1 ≤ 8 * Mf x := by
      have hq_eq : st.1.1.1.1 = x.1.2.1.1 := by rw [h1]
      have hp_eq : st.1.1.1.2 = x.1.1.2.length := by rw [h1]
      have h2p_eq : st.1.1.2.1 = 2 ^ x.1.1.2.length := by rw [h1]
      have hn_eq : st.1.1.2.2 = x.1.2.1.2 := by rw [h1]
      have hall_eq : st.1.2.2 = x.2.1 := by rw [h1]
      rw [hq_eq, hp_eq, h2p_eq, hn_eq, hall_eq, h2, length_encNat_two_pow]
      have hM_def : Mf x = (encGraph x.1.1.1).length + (encList encNat x.1.1.2).length +
        (encNat x.1.2.1.1).length + x.1.2.1.2 + x.1.2.2 +
        (encNat x.2.1.length).length + listMax (fun n => (encNat n).length) x.2.1 +
        listMax (fun n => (encNat n).length) x.2.2 + 1 := rfl
      omega
    refine ⟨Nat.mul_le_mul hL_tot (Nat.pow_le_pow_left hbase ds), ?_⟩
    dsimp only [encSt, encPM, encCfg, encTabs, B]
    rw [length_encPair st, length_encPair st.1, length_encPair st.1.1, length_encPair st.1.1.1,
      length_encPair st.1.1.2, length_encPair st.1.2, length_encPair st.2, h2]
    simp only [encUnary_apply, List.length_replicate]
    have hcfg_s : (encNat st.1.1.1.1).length + st.1.1.1.2 +
        (encNat st.1.1.2.1).length + st.1.1.2.2 ≤ 4 * Mf x := by
      rw [h1]; simp only [length_encNat_two_pow]
      dsimp only [Mf] at hSlen ⊢; omega
    have he1 : (encList encNat st.1.2.1).length ≤ 4 * Lf x := by
      have := (length_encList_le_listMax encNat st.1.2.1).trans
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (show st.1.2.1.length + 1 ≤ Lf x by
          rw [hcl_len]; dsimp only [Lf]; omega) (by omega : _ ≤ 2)))
      omega
    have he2 : (encList encNat st.1.2.2).length ≤ 2 * (Lf x * Mf x) := by
      have hall_eq : st.1.2.2 = x.2.1 := by rw [h1]
      rw [hall_eq]
      exact (length_encList_le_listMax encNat x.2.1).trans
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (by dsimp only [Lf]; omega)
          (by dsimp only [Mf]; omega)))
    have he3 : (encList encNat st.2.2).length ≤ 2 * (Lf x * Mf x) := by
      have hl : st.2.2.length + 1 ≤ Lf x := by dsimp only [Lf]; omega
      have hm : listMax (fun n => (encNat n).length) st.2.2 + 1 ≤ Mf x := by
        have hM_def : Mf x = (encGraph x.1.1.1).length + (encList encNat x.1.1.2).length +
          (encNat x.1.2.1.1).length + x.1.2.1.2 + x.1.2.2 +
          (encNat x.2.1.length).length + listMax (fun n => (encNat n).length) x.2.1 +
          listMax (fun n => (encNat n).length) x.2.2 + 1 := rfl
        omega
      exact (length_encList_le_listMax encNat st.2.2).trans
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hl hm))
    have hML : Lf x * Mf x = Mf x * Lf x := Nat.mul_comm _ _
    have hM_ML : Mf x ≤ Mf x * Lf x := Nat.le_mul_of_pos_right _ hL1
    have hL_ML : Lf x ≤ Mf x * Lf x := Nat.le_mul_of_pos_left _ hM1
    have h128 : 128 * Mf x * Lf x = 128 * (Mf x * Lf x) := Nat.mul_assoc 128 _ _
    rw [h128]
    linarith only [hcfg_s, hk_le, he1, he2, he3, hML, hM_ML, hL_ML, hM1, hL1]
  have hiter := ComputableInO.iterate
    (γ := ((Graph × List ℕ) × ((ℕ × ℕ) × ℕ)) × (List ℕ × List ℕ)) (β := PureMulIn × (ℕ × List ℕ))
    (n := fun x => if x.1.2.1.1 == 0 then 0 else x.1.2.2)
    (init := fun x => ((((x.1.2.1.1, x.1.1.2.length), (2 ^ x.1.1.2.length, x.1.2.1.2)),
      (isCliqueTable x.1.1.1 x.1.1.2, x.2.1)), (0, x.2.2)))
    (step := mulPureStep) (R := R) (Q := R) (B := B)
    (hdst.inO.comp hparam) hinit hstep
    (fun x k hk => (hbd_step x k hk).1) (fun x k hk => (hbd_step x k hk).1)
    (fun x k hk => (hbd_step x k hk).2)
  have hproj := (ComputableInO.snd encUnary (encList encNat)).comp
    ((ComputableInO.snd encPM (encPair encUnary (encList encNat))).comp hiter)
  have hfull := (hdq.inO.comp hparam).ite
    (ComputableInO.const (encIn := encIn) (encMid := encList encNat) ([] : List ℕ)) hproj
  let D := dq + dst + dcf + dgs + dcl + ds + 6
  have hD_pos : D ≠ 0 := Nat.succ_ne_zero _
  let Kbig := 8 ^ ds * 12 ^ D + 1
  refine ⟨D, (mono_of_space_le hfull (fun x => ?_) (2048 * Kbig + 2048) fun x => ?_).of_enc_eq
    fun x => congrArg (encList encNat) (by
      simp only [mulPureFor, mulPureFactors_eq, Function.comp_def]
      split_ifs <;> rfl)⟩
  · dsimp only [Function.comp_def]
    have hite_le : ∀ {P : Prop} [Decidable P] {a b c : ℕ}, b ≤ c →
        (if P then a else b) ≤ (if P then a else c) := fun h => by
      split_ifs
      · exact le_rfl
      · exact h
    refine Nat.add_le_add_left (hite_le ?_) _
    set nSt := if (x.1.2.1.1 == 0) = true then 0 else x.1.2.2
    have h1 : R x + B x + ((encNat nSt).length + 1) ^ 2 ≤
        (nSt + 1) * (R x + B x + ((encNat nSt).length + 1) ^ 2) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos nSt)
    have h2 : (encNat nSt).length ≤ ((encNat nSt).length + 1) ^ 2 :=
      (Nat.le_add_right _ 1).trans (Nat.le_self_pow (by decide) _)
    linarith only [h1, h2]
  · dsimp only [Function.comp_def, encIn, encParam, encTabs, R, B, Mf, Lf]
    set M := (encGraph x.1.1.1).length + (encList encNat x.1.1.2).length +
      (encNat x.1.2.1.1).length + x.1.2.1.2 + x.1.2.2 +
      (encNat x.2.1.length).length + listMax (fun n => (encNat n).length) x.2.1 +
      listMax (fun n => (encNat n).length) x.2.2 + 1
    set L := x.2.1.length + x.2.2.length + 2 ^ x.1.1.2.length + 1
    have hM1 : 1 ≤ M := Nat.succ_pos _
    have hL1 : 1 ≤ L := Nat.succ_pos _
    have h2p0 : 0 < 2 ^ x.1.1.2.length := Nat.pow_pos (by decide)
    have hpowM : ∀ e ≤ D, M ^ e ≤ M ^ D := fun e he => Nat.pow_le_pow_right hM1 he
    have h1MD : 1 ≤ L * M ^ D := Nat.mul_le_mul hL1 (Nat.one_le_pow D _ hM1)
    have h1K : 1 ≤ Kbig := Nat.succ_pos _
    have hbase_K : L * M ^ D ≤ Kbig * (L * M ^ D) := Nat.le_mul_of_pos_left _ h1K
    have hparam_le : (encPair (encPair encGraph (encList encNat))
        (encPair (encPair encNat encUnary) encUnary) x.1).length + 1 ≤ 12 * M := by
      rw [length_encPair, length_encPair, length_encPair, length_encPair,
        encUnary_apply, List.length_replicate, encUnary_apply, List.length_replicate]
      dsimp only [M]; omega
    have hin_big : (encPair (encPair (encPair encGraph (encList encNat))
        (encPair (encPair encNat encUnary) encUnary))
        (encPair (encList encNat) (encList encNat)) x).length ≤ 36 * (L * M ^ D) := by
      have hl1 : (encList encNat x.2.1).length ≤ 2 * (L * M) :=
        (length_encList_le_listMax encNat x.2.1).trans
          (Nat.mul_le_mul_left 2 (Nat.mul_le_mul
            (show x.2.1.length + 1 ≤ L by dsimp only [L]; omega)
            (show listMax (fun n => (encNat n).length) x.2.1 + 1 ≤ M by dsimp only [M]; omega)))
      have hl2 : (encList encNat x.2.2).length ≤ 2 * (L * M) :=
        (length_encList_le_listMax encNat x.2.2).trans
          (Nat.mul_le_mul_left 2 (Nat.mul_le_mul
            (show x.2.2.length + 1 ≤ L by dsimp only [L]; omega)
            (show listMax (fun n => (encNat n).length) x.2.2 + 1 ≤ M by dsimp only [M]; omega)))
      have hM_b : M ≤ L * M ^ D :=
        (Nat.le_self_pow hD_pos _).trans (Nat.le_mul_of_pos_left _ hL1)
      have hLM_b : L * M ≤ L * M ^ D := Nat.mul_le_mul_left L (Nat.le_self_pow hD_pos _)
      rw [length_encPair x, length_encPair x.2]
      linarith only [hparam_le, hl1, hl2, hM_b, hLM_b, h1MD]
    have hparam_K : ∀ e ≤ D, ((encPair (encPair encGraph (encList encNat))
        (encPair (encPair encNat encUnary) encUnary) x.1).length + 1) ^ e ≤
        Kbig * (L * M ^ D) := fun e he => by
      have h12K : 12 ^ D ≤ Kbig := (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))).trans
        (Nat.le_add_right _ 1)
      calc _ ≤ (12 * M) ^ e := Nat.pow_le_pow_left hparam_le e
        _ = 12 ^ e * M ^ e := Nat.mul_pow 12 M e
        _ ≤ 12 ^ D * M ^ D := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) he) (hpowM e he)
        _ ≤ Kbig * (L * M ^ D) := Nat.mul_le_mul h12K (Nat.le_mul_of_pos_left _ hL1)
    have hcl_K : 2 ^ x.1.1.2.length *
        ((encGraph x.1.1.1).length + (encList encNat x.1.1.2).length + 1) ^ dcl ≤
        Kbig * (L * M ^ D) :=
      (Nat.mul_le_mul ((Nat.le_add_left _ _).trans (Nat.le_add_right _ 1))
        ((Nat.pow_le_pow_left (by dsimp only [M]; omega) dcl).trans
          (hpowM dcl (by dsimp only [D]; omega)))).trans hbase_K
    set nSt := if x.1.2.1.1 == 0 then 0 else x.1.2.2
    have hnSt : nSt ≤ M := by
      have h1 : nSt ≤ x.1.2.2 := by dsimp only [nSt]; split_ifs <;> omega
      exact h1.trans (by dsimp only [M]; omega)
    have hnSt1 : nSt + 1 ≤ 2 * M := by omega
    have hR_prod : (nSt + 1) * ((4 * L) * (8 * M) ^ ds) ≤ 8 * (Kbig * (L * M ^ D)) := by
      have h8K : 8 ^ ds ≤ Kbig := (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))).trans
        (Nat.le_add_right _ 1)
      calc _ ≤ (2 * M) * ((4 * L) * (8 ^ ds * M ^ ds)) := by
              rw [Nat.mul_pow]; exact Nat.mul_le_mul_right _ hnSt1
        _ = 8 * (8 ^ ds * (L * M ^ (ds + 1))) := by
              rw [pow_succ]
              exact (fun m l k p : ℕ => by ring : ∀ m l k p : ℕ,
                (2 * m) * ((4 * l) * (k * p)) = 8 * (k * (l * (p * m)))) M L (8 ^ ds) (M ^ ds)
        _ ≤ 8 * (Kbig * (L * M ^ D)) :=
              Nat.mul_le_mul_left 8 (Nat.mul_le_mul h8K
                (Nat.mul_le_mul_left L (hpowM (ds + 1) (by dsimp only [D]; omega))))
    have hB_prod : (nSt + 1) * (128 * M * L) ≤ 256 * (Kbig * (L * M ^ D)) := by
      calc _ ≤ (2 * M) * (128 * M * L) := Nat.mul_le_mul_right _ hnSt1
        _ = 256 * (L * M ^ 2) :=
            (fun m l : ℕ => by ring : ∀ m l : ℕ, (2 * m) * (128 * m * l) = 256 * (l * m ^ 2)) M L
        _ ≤ 256 * (Kbig * (L * M ^ D)) := Nat.mul_le_mul_left 256
            ((Nat.mul_le_mul_left L (hpowM 2 (by dsimp only [D]; omega))).trans hbase_K)
    have hsq_prod : (nSt + 1) * ((encNat nSt).length + 1) ^ 2 ≤ 8 * (Kbig * (L * M ^ D)) := by
      have hnat : (encNat nSt).length + 1 ≤ 2 * M :=
        (Nat.add_le_add_right (length_encNat_le_self nSt) 1).trans hnSt1
      calc _ ≤ (2 * M) * (2 * M) ^ 2 := Nat.mul_le_mul hnSt1 (Nat.pow_le_pow_left hnat 2)
        _ = 8 * M ^ 3 :=
            (fun m : ℕ => by ring : ∀ m : ℕ, (2 * m) * (2 * m) ^ 2 = 8 * m ^ 3) M
        _ ≤ 8 * (L * M ^ D) :=
            Nat.mul_le_mul_left 8 ((hpowM 3 (by dsimp only [D]; omega)).trans
              (Nat.le_mul_of_pos_left _ hL1))
        _ ≤ 8 * (Kbig * (L * M ^ D)) := Nat.mul_le_mul_left 8 hbase_K
    set stEnd := mulPureStep^[nSt]
      ((((x.1.2.1.1, x.1.1.2.length), (2 ^ x.1.1.2.length, x.1.2.1.2)),
        (isCliqueTable x.1.1.1 x.1.1.2, x.2.1)), (0, x.2.2))
    have hEnd_K : (encSt stEnd).length ≤ 256 * (Kbig * (L * M ^ D)) :=
      ((hbd_step x nSt le_rfl).2.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans hB_prod
    have hEnd2_K : (encPair encUnary (encList encNat) stEnd.2).length ≤
        256 * (Kbig * (L * M ^ D)) := by
      dsimp only [encSt] at hEnd_K; rw [length_encPair] at hEnd_K; omega
    have hsum_iter :
        (nSt + 1) * ((4 * L) * (8 * M) ^ ds + 128 * M * L + ((encNat nSt).length + 1) ^ 2) =
        (nSt + 1) * ((4 * L) * (8 * M) ^ ds) + (nSt + 1) * (128 * M * L) +
          (nSt + 1) * ((encNat nSt).length + 1) ^ 2 := by
      rw [Nat.mul_add, Nat.mul_add]
    have hite_q : ∀ u v : ℕ, (if (x.1.2.1.1 == 0) = true then u else v) ≤ u + v := by
      cases (x.1.2.1.1 == 0) <;> intro u v
      · exact Nat.le_add_left v u
      · exact Nat.le_add_right u v
    have hrhs : (2048 * Kbig + 2048) * (L * M ^ D + 1) =
        2048 * (Kbig * (L * M ^ D)) + 2048 * Kbig + 2048 * (L * M ^ D) + 2048 :=
      (fun a b c d : ℕ => by ring : ∀ a b c d : ℕ, (a * b + c) * (d + 1) =
        a * (b * d) + a * b + c * d + c) 2048 Kbig 2048 (L * M ^ D)
    rw [hrhs]
    refine (Nat.add_le_add_left (hite_q _ _) _).trans ?_
    have h1 := hparam_K dq (by dsimp only [D]; omega)
    have h2 := hparam_K dst (by dsimp only [D]; omega)
    have h3 := hparam_K dcf (by dsimp only [D]; omega)
    have h4 := hparam_K dgs (by dsimp only [D]; omega)
    rw [hsum_iter]
    linarith only [hin_big, hbase_K, h1MD, h1K, hcl_K, hR_prod, hB_prod, hsq_prod, hEnd_K,
      hEnd2_K, h1, h2, h3, h4]

/-! ### 4. Full Single-Type Verifier Complexity (`computableInO_evalModType`) -/

/-- Input tuple for `evalModType`: `((G, (S, Vbar)), ((q, n), (t₀, t₁)), allVals)`. -/
abbrev EvalModIn :=
  (((Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × List ℕ)

/-- **`evalModType` multi-tape complexity**: evaluating the modulator polynomial for one type
`(t₀, t₁)` runs in `O((|allVals| + 2^|S| + 1) · poly(|G|, |S|, |Vbar|, log q, n, t₀, t₁, maxBits))`
time and space with zero `4^|S|` blowup. -/
theorem computableInO_evalModType :
    ∃ d, ComputableInO
      (fun x : EvalModIn =>
        evalModType x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2.1.1 x.1.2.1.2 x.1.2.2.1 x.1.2.2.2 x.2)
      (encPair
        (encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
          (encPair (encPair encNat encUnary) (encPair encUnary encUnary)))
        (encList encNat))
      encBool
      (fun x => (x.2.length + 2 ^ x.1.1.2.1.length + 1) *
        ((encGraph x.1.1.1).length + (encList encNat x.1.1.2.1).length +
          (encList encNat x.1.1.2.2).length + (encNat x.1.2.1.1).length +
          x.1.2.1.2 + x.1.2.2.1 + x.1.2.2.2 + (encNat x.2.length).length +
          listMax (fun n => (encNat n).length) x.2 + 1) ^ d)
      (fun x => (x.2.length + 2 ^ x.1.1.2.1.length + 1) *
        ((encGraph x.1.1.1).length + (encList encNat x.1.1.2.1).length +
          (encList encNat x.1.1.2.2).length + (encNat x.1.2.1.1).length +
          x.1.2.1.2 + x.1.2.2.1 + x.1.2.2.2 + (encNat x.2.length).length +
          listMax (fun n => (encNat n).length) x.2 + 1) ^ d) := by
  let encParam := encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
    (encPair (encPair encNat encUnary) (encPair encUnary encUnary))
  let encIn := encPair encParam (encList encNat)
  have hq0_p : ComputableInPolyTime
      (fun r : (Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) => r.2.1.1 == 0)
      encParam encBool := by
    have hlt := ComputableInPolyTime.binary_lt'
      ((fst _ _).comp ((fst _ _).comp (snd _ _))) (const (encIn := encParam) (encOut := encNat) 1)
    convert hlt using 1; funext ⟨_, ⟨⟨q, _⟩, _⟩⟩; cases q <;> rfl
  have hN_p : ComputableInPolyTime
      (fun r : (Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) => r.1.2.2.length + r.2.2.2)
      encParam encUnary :=
    ComputableInPolyTime.unary_add'
      ((ComputableInPolyTime.length_list encNat).comp
        ((snd _ _).comp ((snd _ _).comp (fst _ _))))
      ((snd _ _).comp ((snd _ _).comp (snd _ _)))
  have hp_p : ComputableInPolyTime
      (fun r : (Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) => r.1.2.1.length)
      encParam encUnary :=
    (ComputableInPolyTime.length_list encNat).comp ((fst _ _).comp ((snd _ _).comp (fst _ _)))
  have hq_p : ComputableInPolyTime
      (fun r : (Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) => r.2.1.1)
      encParam encNat :=
    (fst encNat encUnary).comp ((fst _ _).comp (snd _ _))
  have hmatP_p : ComputableInPolyTime
      (fun r : (Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        (r.1, (r.2.1.1, r.1.2.2.length + r.2.2.2)))
      encParam (encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
        (encPair encNat encUnary)) := by
    have h1 : ComputableInPolyTime
        (fun r : (Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) => r.1)
        encParam (encPair encGraph (encPair (encList encNat) (encList encNat))) := fst _ _
    have h2 : ComputableInPolyTime
        (fun r : (Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
          (r.2.1.1, r.1.2.2.length + r.2.2.2))
        encParam (encPair encNat encUnary) := hq_p.pair hN_p
    exact h1.pair h2
  have hpfP_p : ComputableInPolyTime
      (fun r : (Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        ((r.2.1.1, r.1.2.1.length), r.1.2.2.length + r.2.2.2))
      encParam (encPair (encPair encNat encUnary) encUnary) := by
    have h1 : ComputableInPolyTime
        (fun r : (Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) => (r.2.1.1, r.1.2.1.length))
        encParam (encPair encNat encUnary) := hq_p.pair hp_p
    exact h1.pair hN_p
  have hmulP_p : ComputableInPolyTime
      (fun r : (Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        ((r.1.1, r.1.2.1), (r.2.1, r.2.2.1)))
      encParam (encPair (encPair encGraph (encList encNat))
        (encPair (encPair encNat encUnary) encUnary)) := by
    have hG : ComputableInPolyTime
        (fun r : (Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) => r.1.1)
        encParam encGraph := (fst _ _).comp (fst _ _)
    have hS : ComputableInPolyTime
        (fun r : (Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) => r.1.2.1)
        encParam (encList encNat) := (fst _ _).comp ((snd _ _).comp (fst _ _))
    have hqn : ComputableInPolyTime
        (fun r : (Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) => r.2.1)
        encParam (encPair encNat encUnary) := (fst _ _).comp (snd _ _)
    have ht0 : ComputableInPolyTime
        (fun r : (Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) => r.2.2.1)
        encParam encUnary := (fst _ _).comp ((snd _ _).comp (snd _ _))
    have h1 : ComputableInPolyTime
        (fun r : (Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) => (r.1.1, r.1.2.1))
        encParam (encPair encGraph (encList encNat)) := hG.pair hS
    have h2 : ComputableInPolyTime
        (fun r : (Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) => (r.2.1, r.2.2.1))
        encParam (encPair (encPair encNat encUnary) encUnary) := hqn.pair ht0
    exact h1.pair h2
  have h2p_p : ComputableInPolyTime
      (fun r : (Graph × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) => 2 ^ r.1.2.1.length)
      encParam encNat := polyTime_two_pow.comp hp_p
  have hnz_p : ComputableInPolyTime (fun m : ℕ => decide (m ≠ 0)) encNat encBool := by
    have hlt := ComputableInPolyTime.binary_lt'
      (const (encIn := encNat) (encOut := encNat) 0) ComputableInPolyTime.id'
    convert hlt using 1; funext m; cases m <;> rfl
  obtain ⟨dq, _, hdq⟩ := hq0_p.exists_degree
  obtain ⟨dmP, _, hdmP⟩ := hmatP_p.exists_degree
  obtain ⟨dpP, _, hdpP⟩ := hpfP_p.exists_degree
  obtain ⟨dmuP, _, hdmuP⟩ := hmulP_p.exists_degree
  obtain ⟨d2p, _, hd2p⟩ := h2p_p.exists_degree
  obtain ⟨dnz, _, hdnz⟩ := hnz_p.exists_degree
  obtain ⟨dmat, hmat⟩ := computableInO_buildModMatrixFor
  obtain ⟨dpf, hpf⟩ := computableInO_evalPfaffianTables
  obtain ⟨dmu, hmu⟩ := computableInO_mulPureFor
  obtain ⟨dle, hle⟩ := computableInO_lastEntry
  have hparam := ComputableInO.fst encParam (encList encNat)
  have hall := ComputableInO.snd encParam (encList encNat)
  have hflat := hmat.comp ((hdmP.inO.comp hparam).prod hall)
  have hpfTab := hpf.comp ((hdpP.inO.comp hparam).prod hflat)
  have hprod := hmu.comp ((hdmuP.inO.comp hparam).prod (hall.prod hpfTab))
  have hlast := hle.comp ((hd2p.inO.comp hparam).prod hprod)
  have hres := (hdq.inO.comp hparam).ite
    (ComputableInO.const (encIn := encIn) (encMid := encBool) false) (hdnz.inO.comp hlast)
  let D := dq + dmP + dpP + dmuP + d2p + dnz + dmat + 2 * dpf + dmu + dle + 10
  have hD_pos : D ≠ 0 := Nat.succ_ne_zero _
  let Kbig := 16 ^ D
  refine ⟨D, (mono_same hres (2048 * Kbig + 2048) fun x => ?_).of_enc_eq fun x =>
    congrArg encBool (by
      simp only [evalModType_eq, buildModMatrixFor_eq, mulPureFor, Function.comp_def]
      split_ifs <;> rfl)⟩
  dsimp only [Function.comp_def, encIn, encParam]
  set M := (encGraph x.1.1.1).length + (encList encNat x.1.1.2.1).length +
    (encList encNat x.1.1.2.2).length + (encNat x.1.2.1.1).length +
    x.1.2.1.2 + x.1.2.2.1 + x.1.2.2.2 + (encNat x.2.length).length +
    listMax (fun n => (encNat n).length) x.2 + 1
  set L := x.2.length + 2 ^ x.1.1.2.1.length + 1
  have hM1 : 1 ≤ M := Nat.succ_pos _
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have h2p0 : 0 < 2 ^ x.1.1.2.1.length := Nat.pow_pos (by decide)
  have hpowM : ∀ e ≤ D, M ^ e ≤ M ^ D := fun e he => Nat.pow_le_pow_right hM1 he
  have h1MD : 1 ≤ L * M ^ D := Nat.mul_le_mul hL1 (Nat.one_le_pow D _ hM1)
  have h1K : 1 ≤ Kbig := Nat.one_le_pow D 16 (by decide)
  have hbase_K : L * M ^ D ≤ Kbig * (L * M ^ D) := Nat.le_mul_of_pos_left _ h1K
  have hSlen : x.1.1.2.1.length ≤ M :=
    (length_le_length_encList encNat x.1.1.2.1).trans (by dsimp only [M]; omega)
  have hVlen : x.1.1.2.2.length ≤ M :=
    (length_le_length_encList encNat x.1.1.2.2).trans (by dsimp only [M]; omega)
  have hN_le : x.1.1.2.2.length + x.1.2.2.2 ≤ 2 * M := by dsimp only [M] at hVlen ⊢; omega
  have hparam_le : (encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
      (encPair (encPair encNat encUnary) (encPair encUnary encUnary)) x.1).length + 1 ≤ 16 * M := by
    rw [length_encPair, length_encPair, length_encPair, length_encPair, length_encPair,
      length_encPair, encUnary_apply, List.length_replicate, encUnary_apply,
      List.length_replicate, encUnary_apply, List.length_replicate]
    dsimp only [M]; omega
  have hin_big : (encPair (encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
      (encPair (encPair encNat encUnary) (encPair encUnary encUnary)))
      (encList encNat) x).length ≤ 40 * (L * M ^ D) := by
    have hl : (encList encNat x.2).length ≤ 2 * (L * M) :=
      (length_encList_le_listMax encNat x.2).trans
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul
          (show x.2.length + 1 ≤ L by dsimp only [L]; omega)
          (show listMax (fun n => (encNat n).length) x.2 + 1 ≤ M by dsimp only [M]; omega)))
    have hM_b : M ≤ L * M ^ D := (Nat.le_self_pow hD_pos _).trans (Nat.le_mul_of_pos_left _ hL1)
    have hLM_b : L * M ≤ L * M ^ D := Nat.mul_le_mul_left L (Nat.le_self_pow hD_pos _)
    rw [length_encPair x]; linarith only [hparam_le, hl, hM_b, hLM_b, h1MD]
  have hpow16 : ∀ (X e : ℕ), X ≤ 16 * M → e ≤ D → X ^ e ≤ Kbig * M ^ D := fun X e hX he =>
    calc X ^ e ≤ (16 * M) ^ e := Nat.pow_le_pow_left hX e
      _ = 16 ^ e * M ^ e := Nat.mul_pow 16 M e
      _ ≤ 16 ^ D * M ^ D := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) he) (hpowM e he)
  have hparam_K : ∀ e ≤ D,
      ((encPair (encPair encGraph (encPair (encList encNat) (encList encNat)))
        (encPair (encPair encNat encUnary) (encPair encUnary encUnary)) x.1).length + 1) ^ e ≤
      Kbig * (L * M ^ D) := fun e he =>
    (hpow16 _ e hparam_le he).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hL1))
  have hrhs : (2048 * Kbig + 2048) * (L * M ^ D + 1) =
      2048 * (Kbig * (L * M ^ D)) + 2048 * Kbig + 2048 * (L * M ^ D) + 2048 :=
    (fun a b c d : ℕ => by ring : ∀ a b c d : ℕ, (a * b + c) * (d + 1) =
      a * (b * d) + a * b + c * d + c) 2048 Kbig 2048 (L * M ^ D)
  rw [hrhs]
  by_cases hq : (x.1.2.1.1 == 0) = true
  · rw [ite_eq_left hq]
    linarith only [hin_big, hbase_K, h1MD, hparam_K dq (by dsimp only [D]; omega)]
  · rw [ite_eq_right hq]
    have hqpos : 0 < x.1.2.1.1 := by
      by_contra h; push Not at h
      have h0 : x.1.2.1.1 = 0 := Nat.eq_zero_of_le_zero h
      exact hq (by simp [h0])
    set flatMat := buildModMatrixFor x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2.1.1
      (x.1.1.2.2.length + x.1.2.2.2) x.2
    obtain ⟨hfm_len, hfm_mem⟩ := buildModMatrixFor_bounds (G := x.1.1.1) (S := x.1.1.2.1)
      (Vbar := x.1.1.2.2) (N := x.1.1.2.2.length + x.1.2.2.2) hqpos x.2
    set pfTab := evalPfaffianTables x.1.2.1.1 x.1.1.2.1.length
      (x.1.1.2.2.length + x.1.2.2.2) flatMat
    obtain ⟨hpf_len, hpf_mem⟩ := evalPfaffianTables_bounds hqpos hfm_mem
    set prodTab := mulPureFor x.1.1.1 x.1.1.2.1 x.1.2.1.1 x.1.2.1.2 x.1.2.2.1 x.2 pfTab
    obtain ⟨hpr_len, hpr_mem⟩ := mulPureFor_bounds hqpos x.2 pfTab hpf_len hpf_mem
    have hfm_max : listMax (fun n => (encNat n).length) flatMat ≤ (encNat x.1.2.1.1).length :=
      listMax_le fun y hy => length_encNat_mono (hfm_mem y hy).le
    have hpf_max : listMax (fun n => (encNat n).length) pfTab ≤ (encNat x.1.2.1.1).length :=
      listMax_le fun y hy => length_encNat_mono (hpf_mem y hy).le
    have hpr_max : listMax (fun n => (encNat n).length) prodTab ≤ (encNat x.1.2.1.1).length :=
      listMax_le fun y hy => length_encNat_mono (hpr_mem y hy).le
    have hmat_K : L * ((encGraph x.1.1.1).length + (encList encNat x.1.1.2.1).length +
        (encList encNat x.1.1.2.2).length + (encNat x.1.2.1.1).length +
        (x.1.1.2.2.length + x.1.2.2.2) + (encNat x.2.length).length +
        listMax (fun n => (encNat n).length) x.2 + 1) ^ dmat ≤ Kbig * (L * M ^ D) := by
      have hp := hpow16 ((encGraph x.1.1.1).length + (encList encNat x.1.1.2.1).length +
        (encList encNat x.1.1.2.2).length + (encNat x.1.2.1.1).length +
        (x.1.1.2.2.length + x.1.2.2.2) + (encNat x.2.length).length +
        listMax (fun n => (encNat n).length) x.2 + 1) dmat
        (by dsimp only [M] at hN_le ⊢; omega) (by dsimp only [D]; omega)
      calc _ ≤ L * (Kbig * M ^ D) := Nat.mul_le_mul_left L hp
        _ = Kbig * (L * M ^ D) := Nat.mul_left_comm L Kbig (M ^ D)
    have hfm_len_le : flatMat.length ≤ 4 * M ^ 2 * 2 ^ x.1.1.2.1.length := by
      have hNsq : (x.1.1.2.2.length + x.1.2.2.2) * (x.1.1.2.2.length + x.1.2.2.2) ≤ 4 * M ^ 2 := by
        calc _ ≤ (2 * M) * (2 * M) := Nat.mul_le_mul hN_le hN_le
          _ = 4 * M ^ 2 := (fun m : ℕ => by ring : ∀ m : ℕ, (2 * m) * (2 * m) = 4 * m ^ 2) M
      exact hfm_len.trans (Nat.mul_le_mul_right _ hNsq)
    have hfm_bits : (encNat flatMat.length).length ≤ 7 * M := by
      have h1 := (length_encNat_mono hfm_len_le).trans
        (length_encNat_mul_le (4 * M ^ 2) (2 ^ x.1.1.2.1.length))
      rw [length_encNat_two_pow] at h1
      have h2 := (length_encNat_mul_le 4 (M ^ 2)).trans
        (Nat.add_le_add (by decide : (encNat 4).length ≤ 3)
          ((show (encNat (M ^ 2)).length ≤ (encNat M).length + (encNat M).length by
              rw [sq]; exact length_encNat_mul_le M M).trans
            (Nat.add_le_add (length_encNat_le_self M) (length_encNat_le_self M))))
      omega
    have hpf_K : (flatMat.length + 2 ^ x.1.1.2.1.length + 1) *
        ((x.1.1.2.2.length + x.1.2.2.2) + x.1.1.2.1.length + (encNat x.1.2.1.1).length +
          (encNat flatMat.length).length + listMax (fun n => (encNat n).length) flatMat + 1) ^ dpf ≤
        6 * (Kbig * (L * M ^ D)) := by
      have hl : flatMat.length + 2 ^ x.1.1.2.1.length + 1 ≤ 6 * M ^ 2 * L := by
        have h2p : 2 ^ x.1.1.2.1.length ≤ L := (Nat.le_add_left _ _).trans (Nat.le_add_right _ 1)
        have h1M2 : 1 ≤ M ^ 2 := Nat.one_le_pow 2 _ hM1
        have hfmL : flatMat.length ≤ 4 * M ^ 2 * L :=
          hfm_len_le.trans (Nat.mul_le_mul_left _ h2p)
        have hL2 : L ≤ M ^ 2 * L := Nat.le_mul_of_pos_left _ h1M2
        have h6 : 6 * M ^ 2 * L = 6 * (M ^ 2 * L) := Nat.mul_assoc 6 _ _
        have h4 : 4 * M ^ 2 * L = 4 * (M ^ 2 * L) := Nat.mul_assoc 4 _ _
        rw [h6]; rw [h4] at hfmL; linarith only [hfmL, h2p, hL2, hL1]
      have hb : (x.1.1.2.2.length + x.1.2.2.2) + x.1.1.2.1.length + (encNat x.1.2.1.1).length +
          (encNat flatMat.length).length + listMax (fun n => (encNat n).length) flatMat + 1 ≤
          16 * M := by dsimp only [M] at hN_le hSlen hfm_bits hfm_max ⊢; omega
      have hp : ((x.1.1.2.2.length + x.1.2.2.2) + x.1.1.2.1.length + (encNat x.1.2.1.1).length +
          (encNat flatMat.length).length + listMax (fun n => (encNat n).length) flatMat + 1) ^ dpf ≤
          16 ^ dpf * M ^ dpf :=
        (Nat.pow_le_pow_left hb dpf).trans_eq (Nat.mul_pow 16 M dpf)
      calc _ ≤ (6 * M ^ 2 * L) * (16 ^ dpf * M ^ dpf) := Nat.mul_le_mul hl hp
        _ = 6 * (16 ^ dpf * (L * M ^ (dpf + 2))) := by
            rw [pow_add]
            exact (fun m l k p : ℕ => by ring : ∀ m l k p : ℕ,
              (6 * m ^ 2 * l) * (k * p) = 6 * (k * (l * (p * m ^ 2)))) M L (16 ^ dpf) (M ^ dpf)
        _ ≤ 6 * (Kbig * (L * M ^ D)) :=
            Nat.mul_le_mul_left 6 (Nat.mul_le_mul
              (Nat.pow_le_pow_right (by decide) (by dsimp only [D]; omega))
              (Nat.mul_le_mul_left L (hpowM (dpf + 2) (by dsimp only [D]; omega))))
    have hmu_K : (x.2.length + pfTab.length + 2 ^ x.1.1.2.1.length + 1) *
        ((encGraph x.1.1.1).length + (encList encNat x.1.1.2.1).length +
          (encNat x.1.2.1.1).length + x.1.2.1.2 + x.1.2.2.1 +
          (encNat x.2.length).length + listMax (fun n => (encNat n).length) x.2 +
          listMax (fun n => (encNat n).length) pfTab + 1) ^ dmu ≤ 2 * (Kbig * (L * M ^ D)) := by
      have hp := hpow16 ((encGraph x.1.1.1).length + (encList encNat x.1.1.2.1).length +
          (encNat x.1.2.1.1).length + x.1.2.1.2 + x.1.2.2.1 +
          (encNat x.2.length).length + listMax (fun n => (encNat n).length) x.2 +
          listMax (fun n => (encNat n).length) pfTab + 1) dmu
        (by dsimp only [M] at hpf_max ⊢; omega) (by dsimp only [D]; omega)
      have hl : x.2.length + pfTab.length + 2 ^ x.1.1.2.1.length + 1 ≤ 2 * L := by
        dsimp only [L, pfTab, flatMat]; omega
      calc _ ≤ (2 * L) * (Kbig * M ^ D) := Nat.mul_le_mul hl hp
        _ = 2 * (Kbig * (L * M ^ D)) := by rw [Nat.mul_assoc, Nat.mul_left_comm L Kbig (M ^ D)]
    have hle_K : (prodTab.length + 1) *
        ((encNat (2 ^ x.1.1.2.1.length)).length + (encNat prodTab.length).length +
          listMax (fun n => (encNat n).length) prodTab + 1) ^ dle ≤ Kbig * (L * M ^ D) := by
      have hpr_b : (encNat prodTab.length).length ≤ x.1.1.2.1.length + 1 :=
        (length_encNat_mono hpr_len).trans (by rw [length_encNat_two_pow])
      rw [length_encNat_two_pow]
      have hp := hpow16 (x.1.1.2.1.length + 1 + (encNat prodTab.length).length +
          listMax (fun n => (encNat n).length) prodTab + 1) dle
        (by dsimp only [M] at hSlen hpr_b hpr_max ⊢; omega)
        (by dsimp only [D]; omega)
      have hl : prodTab.length + 1 ≤ L := by dsimp only [L, prodTab]; omega
      calc _ ≤ L * (Kbig * M ^ D) := Nat.mul_le_mul hl hp
        _ = Kbig * (L * M ^ D) := Nat.mul_left_comm L Kbig (M ^ D)
    have hnz_K : ((encNat (lastEntry (2 ^ x.1.1.2.1.length) prodTab)).length + 1) ^ dnz ≤
        Kbig * (L * M ^ D) := by
      have hlast_b : (encNat (lastEntry (2 ^ x.1.1.2.1.length) prodTab)).length ≤
          (encNat x.1.2.1.1).length := by
        rw [lastEntry_eq_headD, sliceList_eq]
        cases hsp : (prodTab.drop (2 ^ x.1.1.2.1.length - 1)).take 1 with
        | nil => simp [encNat_apply]
        | cons y ys =>
          simp only [List.headD_cons]
          have hy : y ∈ prodTab := List.mem_of_mem_drop (List.mem_of_mem_take (by rw [hsp]; simp))
          exact length_encNat_mono (hpr_mem y hy).le
      exact (hpow16 ((encNat (lastEntry (2 ^ x.1.1.2.1.length) prodTab)).length + 1) dnz
        (by dsimp only [M]; omega) (by dsimp only [D]; omega)).trans
        (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hL1))
    linarith only [hin_big, hbase_K, h1MD, hmat_K, hpf_K, hmu_K, hle_K, hnz_K,
      hparam_K dq (by dsimp only [D]; omega), hparam_K dmP (by dsimp only [D]; omega),
      hparam_K dpP (by dsimp only [D]; omega), hparam_K dmuP (by dsimp only [D]; omega),
      hparam_K d2p (by dsimp only [D]; omega)]

end Papers.arxiv_2509_12347
