module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Fischer, Marvin Künnemann, Mirza
   Redžić, Julian Stieß, "The Role of Regularity in (Hyper-)Clique Detection and Implications
   for Optimizing Boolean CSPs", arXiv:2505.17314, https://arxiv.org/abs/2505.17314, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2025.78. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2505_17314.RegularizeProg1

import CslibFrontier.Computability.WordRAM.CountingLoop
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Execution Proof for `regularizeCode` (`exec_regularizeCode`)

Proves the `O(|V(G1)| + |E(G1)|)` deterministic `Cslib.WordRAM` execution certificate
`exec_regularizeCode` for `regularizeCode` (`Theorem 3.1(4)` of `arXiv:2505.17314`) under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2505_17314

open Cslib Cslib.WordRAM Finset PaperLib

private abbrev fin_ne := @reg_fin_ne
private abbrev exec_load' := @reg_exec_load
private abbrev exec_bin' := @reg_exec_bin
private abbrev exec_copy' := @reg_exec_copy
private abbrev exec_store' := @reg_exec_store

private lemma encodeUniformHypergraph_congr_N {h N₁ N₂ : ℕ} (hEq : N₁ = N₂)
    (H : TauCeti.UniformHypergraph h (Fin N₁)) :
    encodeUniformHypergraph N₁ H =
      [N₂, H.edges.card] ++
        ((H.edges.image fun e ↦ listBaseCode N₂ (edgeSortedList e)).sort (· ≤ ·)).flatMap
          (decodeBaseList N₂ h) := by
  subst hEq; rfl

private lemma regularize_mem_bounds {h k N : ℕ} (hh : 2 ≤ h) (hhk : h < k) (hN : 0 < N)
    (G : TauCeti.UniformHypergraph h (Fin N)) :
    let Cv := k * templateSize h k
    let baseTbl := 6 + h * G.edges.card
    let N' := Cv * N
    let outBase := baseTbl + N ^ h + 4
    N ^ h ≤ (Cv * N + 4) ^ h ∧
    N' ^ h ≤ (Cv * N + 4) ^ h ∧
    h ≤ Cv * N + 4 ∧
    (Cv * N + 4) ^ h ≤ 4 * (Cv * N + 4) ^ (h + 2) ∧
    Cv * N + 4 ≤ 4 * (Cv * N + 4) ^ (h + 2) ∧
    outBase ≤ 2 * (Cv * N + 4) ^ (h + 2) ∧
    outBase + 5 + h * N' ^ h ≤ 4 * (Cv * N + 4) ^ (h + 2) := by
  extract_lets Cv baseTbl N' outBase
  have hB : 0 < templateSize h k := templateSize_pos (by omega) k
  have hk_pos : 0 < k := by omega
  have hCv : 0 < Cv := Nat.mul_pos hk_pos hB
  have hNh : N ^ h ≤ (Cv * N + 4) ^ h :=
    Nat.pow_le_pow_left ((Nat.le_mul_of_pos_left N hCv).trans (Nat.le_add_right _ 4)) h
  have hN'h : N' ^ h ≤ (Cv * N + 4) ^ h :=
    Nat.pow_le_pow_left (by dsimp only [N']; omega) h
  have hh_le : h ≤ Cv * N + 4 := by
    have : k ≤ Cv := Nat.le_mul_of_pos_right k hB
    have : Cv ≤ Cv * N := Nat.le_mul_of_pos_right Cv hN
    omega
  have hpow_pos : 1 ≤ (Cv * N + 4) ^ (h + 2) := Nat.one_le_pow _ _ (by omega)
  have h1p : 1 ≤ (Cv * N + 4) ^ h := Nat.one_le_pow _ _ (by omega)
  have hpow_h2 : (Cv * N + 4) ^ h ≤ 4 * (Cv * N + 4) ^ (h + 2) :=
    (Nat.pow_le_pow_right (by omega : 0 < Cv * N + 4) (by omega : h ≤ h + 2)).trans (by omega)
  have hlin_h2 : Cv * N + 4 ≤ 4 * (Cv * N + 4) ^ (h + 2) :=
    (Nat.le_self_pow (by omega : h + 2 ≠ 0) (Cv * N + 4)).trans (by omega)
  have hm_in_le : G.edges.card ≤ N ^ h := card_edges_le_pow G
  have h6_plus : 6 + (Cv * N + 4) ≤ (Cv * N + 4) ^ 2 := by
    calc 6 + (Cv * N + 4) ≤ 3 * (Cv * N + 4) := by omega
      _ ≤ (Cv * N + 4) * (Cv * N + 4) := Nat.mul_le_mul_right _ (by omega)
      _ = (Cv * N + 4) ^ 2 := (sq _).symm
  have hbt_le : baseTbl ≤ (Cv * N + 4) ^ (h + 2) := by
    calc baseTbl = 6 + h * G.edges.card := rfl
      _ ≤ 6 + (Cv * N + 4) * (Cv * N + 4) ^ h :=
          Nat.add_le_add_left (Nat.mul_le_mul hh_le (hm_in_le.trans hNh)) 6
      _ ≤ 6 * (Cv * N + 4) ^ h + (Cv * N + 4) * (Cv * N + 4) ^ h :=
          Nat.add_le_add_right (by omega) _
      _ = (6 + (Cv * N + 4)) * (Cv * N + 4) ^ h := (Nat.add_mul _ _ _).symm
      _ ≤ (Cv * N + 4) ^ 2 * (Cv * N + 4) ^ h := Nat.mul_le_mul_right _ h6_plus
      _ = (Cv * N + 4) ^ (h + 2) := by ring
  have h1 : N ^ h + 4 ≤ (Cv * N + 4) ^ (h + 2) := by
    have hsq : 16 ≤ (Cv * N + 4) ^ 2 :=
      (by decide : 16 = 4 ^ 2) ▸ Nat.pow_le_pow_left (by omega) 2
    calc N ^ h + 4 ≤ (Cv * N + 4) ^ h + 4 := Nat.add_le_add_right hNh 4
      _ ≤ 5 * (Cv * N + 4) ^ h := by omega
      _ ≤ (Cv * N + 4) ^ 2 * (Cv * N + 4) ^ h := Nat.mul_le_mul_right _ (by omega)
      _ = (Cv * N + 4) ^ (h + 2) := by ring
  have houtB : outBase ≤ 2 * (Cv * N + 4) ^ (h + 2) := by dsimp only [outBase]; omega
  have h5_plus : 5 + (Cv * N + 4) ≤ (Cv * N + 4) ^ 2 := by
    calc 5 + (Cv * N + 4) ≤ 4 * (Cv * N + 4) := by omega
      _ ≤ (Cv * N + 4) * (Cv * N + 4) := Nat.mul_le_mul_right _ (by omega)
      _ = (Cv * N + 4) ^ 2 := (sq _).symm
  have h2 : 5 + h * N' ^ h ≤ (Cv * N + 4) ^ (h + 2) := by
    calc 5 + h * N' ^ h ≤ 5 + (Cv * N + 4) * (Cv * N + 4) ^ h :=
          Nat.add_le_add_left (Nat.mul_le_mul hh_le hN'h) 5
      _ ≤ 5 * (Cv * N + 4) ^ h + (Cv * N + 4) * (Cv * N + 4) ^ h :=
          Nat.add_le_add_right (by omega) _
      _ = (5 + (Cv * N + 4)) * (Cv * N + 4) ^ h := (Nat.add_mul _ _ _).symm
      _ ≤ (Cv * N + 4) ^ 2 * (Cv * N + 4) ^ h := Nat.mul_le_mul_right _ h5_plus
      _ = (Cv * N + 4) ^ (h + 2) := by ring
  exact ⟨hNh, hN'h, hh_le, hpow_h2, hlin_h2, houtB, by omega⟩

private noncomputable def regularizePhase2BodyCode (h k : ℕ) (hh : 2 ≤ h) :
    Code .standard (20 + 2 * h) :=
  let Cv := k * templateSize h k
  let R := 20 + 2 * h
  let uDst (i : ℕ) : Fin R := ⟨20 + h + (if i < h then i else 0), by split_ifs <;> omega⟩
  let wDst (i : ℕ) : Fin R := ⟨20 + (if i < h then i else 0), by split_ifs <;> omega⟩
  let emitCode : Code .standard R :=
    .seq (storeTupleCode ⟨7, by omega⟩ ⟨10, by omega⟩ wDst h)
      (.op (.bin .add ⟨8, by omega⟩ ⟨8, by omega⟩ ⟨10, by omega⟩))
  let phase2CheckAndEmit : Code .standard R :=
    .seq (extractUTAndTCode h k h) <|
    .seq (finLookupCode ⟨12, by omega⟩ ⟨15, by omega⟩ ⟨17, by omega⟩
      (templateTupleSign h k hh) (Cv ^ h)) <|
    .seq (hornerTupleCode ⟨12, by omega⟩ ⟨0, by omega⟩ uDst h) <|
    .seq (.op (.bin .add ⟨17, by omega⟩ ⟨2, by omega⟩ ⟨12, by omega⟩)) <|
    .seq (.op (.load ⟨16, by omega⟩ ⟨17, by omega⟩)) <|
    .seq (.op (.const ⟨17, by omega⟩ 1)) <|
    .branch (.eq ⟨15, by omega⟩ ⟨17, by omega⟩)
      (.branch (.eq ⟨16, by omega⟩ ⟨10, by omega⟩)
        emitCode (.op (.copy ⟨0, by omega⟩ ⟨0, by omega⟩)))
      (.seq (.op (.const ⟨17, by omega⟩ 2)) <|
       .branch (.eq ⟨15, by omega⟩ ⟨17, by omega⟩)
         (.branch (.eq ⟨16, by omega⟩ ⟨11, by omega⟩)
           emitCode (.op (.copy ⟨0, by omega⟩ ⟨0, by omega⟩)))
         (.op (.copy ⟨0, by omega⟩ ⟨0, by omega⟩)))
  .seq (.op (.copy ⟨13, by omega⟩ ⟨9, by omega⟩)) <|
  .seq (decodePrefixCode ⟨13, by omega⟩ ⟨4, by omega⟩ wDst h) <|
  .seq (checkStrictCode ⟨14, by omega⟩ wDst h) <|
  .seq (.branch (.eq ⟨14, by omega⟩ ⟨10, by omega⟩) phase2CheckAndEmit
    (.op (.copy ⟨0, by omega⟩ ⟨0, by omega⟩))) <|
  .op (.bin .add ⟨9, by omega⟩ ⟨9, by omega⟩ ⟨10, by omega⟩)

private noncomputable def regularizePhase2Code (h k : ℕ) (hh : 2 ≤ h) :
    Code .standard (20 + 2 * h) :=
  .seq (.op (.bin .add ⟨17, by omega⟩ ⟨6, by omega⟩ ⟨10, by omega⟩)) <|
  .seq (.op (.store ⟨17, by omega⟩ ⟨4, by omega⟩)) <|
  .seq (.op (.const ⟨17, by omega⟩ 3)) <|
  .seq (.op (.bin .add ⟨7, by omega⟩ ⟨6, by omega⟩ ⟨17, by omega⟩)) <|
  .seq (.op (.const ⟨8, by omega⟩ 0)) <|
  .seq (.op (.const ⟨9, by omega⟩ 0)) <|
  .seq (.loop (.lt ⟨9, by omega⟩ ⟨5, by omega⟩) (regularizePhase2BodyCode h k hh)) <|
  .seq (.op (.const ⟨17, by omega⟩ 2)) <|
  .seq (.op (.bin .add ⟨18, by omega⟩ ⟨6, by omega⟩ ⟨17, by omega⟩)) <|
  .seq (.op (.store ⟨18, by omega⟩ ⟨8, by omega⟩)) <|
  .seq (.op (.const ⟨17, by omega⟩ h)) <|
  .seq (.op (.bin .mul ⟨17, by omega⟩ ⟨17, by omega⟩ ⟨8, by omega⟩)) <|
  .seq (.op (.const ⟨18, by omega⟩ 2)) <|
  .seq (.op (.bin .add ⟨17, by omega⟩ ⟨18, by omega⟩ ⟨17, by omega⟩)) <|
  .seq (.op (.store ⟨6, by omega⟩ ⟨17, by omega⟩)) <|
  .op (.bin .add ⟨19, by omega⟩ ⟨7, by omega⟩ ⟨18, by omega⟩)

private lemma exec_regularizePhase2Step {h k N w : ℕ} (hh : 2 ≤ h) (hhk : h < k) (hN : 0 < N)
    (G : TauCeti.UniformHypergraph h (Fin N))
    (q0 : Data (20 + 2 * h))
    (hq0_adj : ∀ u : Fin h → Fin N,
      q0.mem (6 + h * G.edges.card + listBaseCode N (List.ofFn fun r : Fin h ↦ (u r).val)) =
        if (Finset.univ.image u) ∈ G.edges then 1 else 0)
    (hfit : Fits w (4 * ((k * templateSize h k) * N + 4) ^ (h + 2))) :
    let B := templateSize h k
    let Cv := k * B
    let G' := regularizeHypergraph (k := k) hh G
    let R := 20 + 2 * h
    let baseTbl := 6 + h * G.edges.card
    let N' := Cv * N
    let outBase := baseTbl + N ^ h + 4
    let S_out : Finset ℕ := (toFinUniform G').edges.image fun e ↦ listBaseCode N' (edgeSortedList e)
    let prefCodes (c : ℕ) : List ℕ := (List.range c).filter (· ∈ S_out)
    let prefWords (c : ℕ) : List ℕ := (prefCodes c).flatMap (decodeBaseList N' h)
    let P2 (c : ℕ) (y : Data R) : Prop :=
      c ≤ N' ^ h ∧
      y.regs ⟨0, by omega⟩ = N ∧ y.regs ⟨2, by omega⟩ = baseTbl ∧
      y.regs ⟨4, by omega⟩ = N' ∧ y.regs ⟨5, by omega⟩ = N' ^ h ∧
      y.regs ⟨6, by omega⟩ = outBase ∧
      y.regs ⟨7, by omega⟩ = outBase + 3 + (prefWords c).length ∧
      y.regs ⟨8, by omega⟩ = (prefCodes c).length ∧
      y.regs ⟨9, by omega⟩ = c ∧ y.regs ⟨10, by omega⟩ = 1 ∧ y.regs ⟨11, by omega⟩ = 0 ∧
      (∀ a < outBase, y.mem a = q0.mem a) ∧
      y.mem (outBase + 1) = N' ∧
      (∀ (idx : ℕ) (hidx : idx < (prefWords c).length),
        y.mem (outBase + 3 + idx) = (prefWords c)[idx]'hidx) ∧
      ∀ a ≥ outBase + 3 + (prefWords c).length, y.mem a = 0
    let T_p2Body := 30 + 22 * h + 4 * Cv ^ h
    ∀ y : Data R, P2 (y.regs ⟨9, by omega⟩) y → y.regs ⟨9, by omega⟩ < N' ^ h →
        ∃ z : Data R, ExecWithin w (regularizePhase2BodyCode h k hh) y z T_p2Body ∧
          P2 (y.regs ⟨9, by omega⟩ + 1) z ∧ z.regs ⟨9, by omega⟩ = y.regs ⟨9, by omega⟩ + 1 := by
  extract_lets B Cv G' R baseTbl N' outBase S_out prefCodes prefWords P2 T_p2Body
  let uDst (i : ℕ) : Fin R := ⟨20 + h + (if i < h then i else 0), by split_ifs <;> omega⟩
  let wDst (i : ℕ) : Fin R := ⟨20 + (if i < h then i else 0), by split_ifs <;> omega⟩
  have hB : 0 < B := templateSize_pos (by omega) k
  have hk_pos : 0 < k := by omega
  have hCv : 0 < Cv := Nat.mul_pos hk_pos hB
  have hN' : 0 < N' := Nat.mul_pos hCv hN
  have hbd : ∀ v ≤ 4 * (Cv * N + 4) ^ (h + 2), Fits w v := fun _ hv ↦ hfit.of_le hv
  have hpow_pos : 1 ≤ (Cv * N + 4) ^ (h + 2) := Nat.one_le_pow _ _ (by omega)
  have hf1 : Fits w 1 := hbd 1 (by omega)
  have hf2 : Fits w 2 := hbd 2 (by omega)
  have hmb : N ^ h ≤ (Cv * N + 4) ^ h ∧ N' ^ h ≤ (Cv * N + 4) ^ h ∧ h ≤ Cv * N + 4 ∧
      (Cv * N + 4) ^ h ≤ 4 * (Cv * N + 4) ^ (h + 2) ∧ Cv * N + 4 ≤ 4 * (Cv * N + 4) ^ (h + 2) ∧
      outBase ≤ 2 * (Cv * N + 4) ^ (h + 2) ∧
      outBase + 5 + h * N' ^ h ≤ 4 * (Cv * N + 4) ^ (h + 2) := regularize_mem_bounds hh hhk hN G
  obtain ⟨hNh_le_bnd, hN'h_le_bnd, hh_le_bnd, hpow_h2_le, hlin_h2_le, houtBase_le,
    houtMax_le⟩ := hmb
  have hprefWords_len : ∀ c, (prefWords c).length = h * (prefCodes c).length := fun c ↦ by
    simp [prefWords, List.length_flatMap, length_decodeBaseList, List.map_const', Nat.mul_comm]
  intro y hy hc_lt
  set c := y.regs ⟨9, by omega⟩
  obtain ⟨_, hy0, hy2, hy4, hy5, hy6, hy7, hy8, _, hy10, hy11, hymem_pre, hymem_1,
    hymem_words, hymem_zero⟩ := hy
  let y1 := y.set ⟨13, by omega⟩ c
  have ey1 : ExecWithin (B := .standard) w (.op (.copy ⟨13, by omega⟩ ⟨9, by omega⟩)) y y1 1 :=
    ExecWithin.copy
  obtain ⟨y2, ey2, hy2_mem, _, hy2_w, hy2_f⟩ :=
    exec_decodePrefixCode (w := w) ⟨13, by omega⟩ ⟨4, by omega⟩ wDst h y1 (fin_ne (by decide))
      (fun _ _ e ↦ by have := congrArg Fin.val e; dsimp [wDst] at this; omega)
      (fun _ _ e ↦ by have := congrArg Fin.val e; dsimp [wDst] at this; omega)
      (fun i hi j hj e ↦ by simpa [wDst, hi, hj] using congrArg Fin.val e)
      (by simpa [y1, hy4] using hN')
      (by simp only [y1, Data.set_regs, Function.update_self]
          exact hbd c (hc_lt.le.trans (hN'h_le_bnd.trans hpow_h2_le)))
      (by simp only [y1, Data.set_regs,
          Function.update_of_ne
            (show (⟨4, by omega⟩ : Fin R) ≠ ⟨13, by omega⟩ from fin_ne (by decide)), hy4]
          exact hbd N' ((by dsimp only [N']; omega : N' ≤ Cv * N + 4).trans hlin_h2_le))
  simp only [y1, Data.set_regs, Function.update_self,
    Function.update_of_ne
      (show (⟨4, by omega⟩ : Fin R) ≠ ⟨13, by omega⟩ from fin_ne (by decide)), hy4] at hy2_w
  obtain ⟨y3, ey3, hy3_mem, hy3_14, hy3_f⟩ :=
    exec_checkStrictCode (w := w) ⟨14, by omega⟩ wDst h y2
      (fun _ _ e ↦ by have := congrArg Fin.val e; dsimp [wDst] at this; omega) hf1
  let digs := decodeBaseList N' h c
  have hlist_w : (List.ofFn fun i : Fin h ↦ y2.regs (wDst i.val)) = digs := by
    refine List.ext_getElem (by simp [digs]) fun i hi1 hi2 ↦ ?_
    simp only [List.getElem_ofFn]
    exact hy2_w ⟨i, by simpa using hi1⟩
  rw [hlist_w] at hy3_14
  have hreg_y3 : ∀ r : Fin R, r ≠ ⟨13, by omega⟩ → r ≠ ⟨14, by omega⟩ →
      (∀ i < h, r ≠ wDst i) → y3.regs r = y.regs r := fun r h13 h14 hw ↦ by
    rw [hy3_f r h14, hy2_f r h13 hw]
    simp [y1, Function.update_of_ne h13]
  have hy3_10 : y3.regs ⟨10, by omega⟩ = 1 :=
    (hreg_y3 ⟨10, by omega⟩ (fin_ne (by decide)) (fin_ne (by decide))
      fun _ _ e ↦ by have := congrArg Fin.val e; dsimp [wDst] at this; omega).trans hy10
  -- Helper for updating `P2` across either non-emit or emit:
  have hmem_iff := mem_productEdgeCodes_iff hh hhk hN G hc_lt
  by_cases hpair : digs.Pairwise (· < ·)
  · have hc_eq14 : Cond.Holds (.eq ⟨14, by omega⟩ ⟨10, by omega⟩) y3 := by
      simp [Cond.holds_eq, hy3_14, hpair, hy3_10]
    have hN'_eq : N' = k * (N * B) := by dsimp only [N', Cv]; ring
    let wVal : Fin h → Fin (k * (N * B)) := fun r ↦
      ⟨digs[r.val]'(by rw [length_decodeBaseList]; exact r.isLt),
       by rw [← hN'_eq]; exact mem_decodeBaseList_lt hN' (List.getElem_mem _)⟩
    have hy3_0 : y3.regs ⟨0, by omega⟩ = N :=
      (hreg_y3 ⟨0, by omega⟩ (fin_ne (by decide)) (fin_ne (by decide))
        fun _ _ e ↦ by have := congrArg Fin.val e; dsimp [wDst] at this; omega).trans hy0
    have hy3_wVal : ∀ r : Fin h, y3.regs ⟨20 + r.val, by omega⟩ = (wVal r).val := fun r ↦ by
      have hrw : wDst r.val = ⟨20 + r.val, by omega⟩ := Fin.ext (by simp [wDst, r.isLt])
      rw [← hrw, hy3_f _ (by intro e; have := congrArg Fin.val e; dsimp [wDst] at this; omega)]
      exact hy2_w r
    obtain ⟨y4, ey4, hy4_mem, hy4_u, hy4_12, hy4_f⟩ :=
      exec_extractUTAndTCode (w := w) hh hN wVal h le_rfl y3 hy3_0 hy3_wVal
        (hbd _ (by dsimp only [Cv, B]; omega))
    simp only [Nat.sub_self, Nat.zero_add] at hy4_u hy4_12
    let tCode := listBaseCode Cv (List.ofFn fun j : Fin h ↦
      (((wVal j).val / B) / N) * B + ((wVal j).val % B))
    have htCode_lt : tCode < Cv ^ h := by
      have hlen : (List.ofFn fun j : Fin h ↦
          (((wVal j).val / B) / N) * B + ((wVal j).val % B)).length = h := List.length_ofFn
      conv => rhs; rw [← hlen]
      refine listBaseCode_lt_pow hCv fun v hv ↦ ?_
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
      have hw := (wVal j).isLt
      have hi : ((wVal j).val / B) / N < k := by
        rw [Nat.div_div_eq_div_mul, Nat.mul_comm B N]
        exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hw (Nat.mul_comm k (N * B)))
      have hb := Nat.mod_lt (wVal j).val hB
      dsimp only [Cv]
      calc _ < (((wVal j).val / B) / N) * B + B := Nat.add_lt_add_left hb _
        _ = ((((wVal j).val / B) / N) + 1) * B := by ring
        _ ≤ k * B := Nat.mul_le_mul_right B (Nat.succ_le_of_lt hi)
    obtain ⟨y5, ey5, hy5_mem, hy5_15, hy5_f⟩ :=
      exec_finLookupCode (w := w) ⟨12, by omega⟩ ⟨15, by omega⟩ ⟨17, by omega⟩
        (templateTupleSign h k hh) (Cv ^ h) y4 (fin_ne (by decide)) (fin_ne (by decide))
        (fin_ne (by decide))
        (by rw [hy4_12]; exact htCode_lt)
        (hbd (Cv ^ h) ((Nat.pow_le_pow_left (Nat.le_mul_of_pos_right Cv hN) h).trans
          (hN'h_le_bnd.trans hpow_h2_le)))
        (fun j _ ↦ hbd _ ((templateTupleSign_le_two h k hh j).trans (by omega)))
    rw [hy4_12] at hy5_15
    let uVal : Fin h → Fin N := fun r ↦ ⟨((wVal r).val / B) % N, Nat.mod_lt _ hN⟩
    have hy5_0 : y5.regs ⟨0, by omega⟩ = N :=
      (hy5_f ⟨0, by omega⟩ (fin_ne (by decide)) (fin_ne (by decide))).trans
        ((hy4_f ⟨0, by omega⟩ (fin_ne (by decide)) (fin_ne (by decide)) (fin_ne (by decide))
          (fin_ne (by decide)) (fin_ne (by decide))
          fun _ e ↦ by have := congrArg Fin.val e; dsimp at this; omega).trans hy3_0)
    have hy5_u : ∀ (i : ℕ) (hi : i < h), y5.regs (uDst i) = (uVal ⟨i, hi⟩).val :=
      fun i hi ↦ by
        have hu_eq : uDst i = ⟨20 + h + i, by omega⟩ := Fin.ext (by simp [uDst, hi])
        rw [hu_eq, hy5_f _ (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
          (by intro e; have := congrArg Fin.val e; dsimp at this; omega)]
        simpa [Nat.sub_self, Nat.zero_add] using hy4_u ⟨i, hi⟩
    obtain ⟨y6, ey6, hy6_mem, hy6_12, hy6_f⟩ :=
      exec_hornerTupleCode (w := w) ⟨12, by omega⟩ ⟨0, by omega⟩ uDst h y5 (fin_ne (by decide))
        (fun _ _ e ↦ by have := congrArg Fin.val e; dsimp [uDst] at this; omega)
        (by rw [hy5_0]; exact hN)
        (fun i hi ↦ by rw [hy5_u i hi, hy5_0]; exact (uVal ⟨i, hi⟩).isLt)
        (by rw [hy5_0]; exact hbd (N ^ h) (hNh_le_bnd.trans hpow_h2_le))
    have hy6_g : y6.regs ⟨12, by omega⟩ =
        listBaseCode N (List.ofFn fun r : Fin h ↦ (uVal r).val) := by
      rw [hy6_12, hy5_0]; congr 1
      exact List.ofFn_inj.mpr (funext fun r ↦ hy5_u r.val r.isLt)
    have hg_lt : listBaseCode N (List.ofFn fun r : Fin h ↦ (uVal r).val) < N ^ h := by
      have hlen : (List.ofFn fun r : Fin h ↦ (uVal r).val).length = h := List.length_ofFn
      conv => rhs; rw [← hlen]
      refine listBaseCode_lt_pow hN fun v hv ↦ ?_
      obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hv; exact (uVal r).isLt
    have hreg_y6 : ∀ r : Fin R, r ≠ ⟨12, by omega⟩ → r ≠ ⟨13, by omega⟩ →
        r ≠ ⟨14, by omega⟩ → r ≠ ⟨15, by omega⟩ → r ≠ ⟨16, by omega⟩ →
        r ≠ ⟨17, by omega⟩ → r ≠ ⟨18, by omega⟩ →
        (∀ i < h, r ≠ wDst i) → (∀ i < h, r ≠ uDst i) → y6.regs r = y.regs r :=
      fun r h12 h13 h14 h15 h16 h17 h18 hw hu ↦ by
        rw [hy6_f r h12, hy5_f r h15 h17,
          hy4_f r h12 h15 h16 h17 h18 fun j ↦ by
            have := hu j.val j.isLt; simpa [uDst, j.isLt, Nat.sub_self] using this]
        exact hreg_y3 r h13 h14 hw
    have hreg_y6_lt : ∀ a < 12, ∀ (ha : a < R), y6.regs ⟨a, ha⟩ = y.regs ⟨a, ha⟩ :=
      fun a ha12 ha ↦ hreg_y6 ⟨a, ha⟩
        (fin_ne (by omega)) (fin_ne (by omega)) (fin_ne (by omega)) (fin_ne (by omega))
        (fin_ne (by omega)) (fin_ne (by omega)) (fin_ne (by omega))
        (fun _ _ e ↦ by have := congrArg Fin.val e; dsimp [wDst] at this; omega)
        (fun _ _ e ↦ by have := congrArg Fin.val e; dsimp [uDst] at this; omega)
    have hy6_2 : y6.regs ⟨2, by omega⟩ = baseTbl := (hreg_y6_lt 2 (by decide) _).trans hy2
    let gU := listBaseCode N (List.ofFn fun r : Fin h ↦ (uVal r).val)
    let y7 := y6.set ⟨17, by omega⟩ (baseTbl + gU)
    let inGVal := if (Finset.univ.image uVal) ∈ G.edges then 1 else 0
    let y8 := y7.set ⟨16, by omega⟩ inGVal
    let y9 := y8.set ⟨17, by omega⟩ 1
    have ey7_a : ExecWithin w (.op (.bin .add ⟨17, by omega⟩ ⟨2, by omega⟩ ⟨12, by omega⟩))
        y6 y7 1 :=
      exec_bin' .add _ _ _ y6 (baseTbl + gU) (by simp [BinOp.eval, hy6_2, hy6_g, gU])
        (hbd (baseTbl + gU) (by dsimp only [outBase] at houtBase_le; omega))
    have hy7_mem_eq : y7.mem (baseTbl + gU) = inGVal := by
      have hm_eq : y7.mem = y.mem := by
        simp [y7, hy6_mem, hy5_mem, hy4_mem, hy3_mem, hy2_mem, y1]
      have hgU_lt : baseTbl + gU < outBase := by
        have : gU < N ^ h := hg_lt
        dsimp only [outBase]; omega
      rw [hm_eq, hymem_pre _ hgU_lt]
      exact hq0_adj uVal
    have ey8_l : ExecWithin (B := .standard) w (.op (.load ⟨16, by omega⟩ ⟨17, by omega⟩))
        y7 y8 1 :=
      exec_load' _ _ y7 inGVal (by simp [y7, hy7_mem_eq])
    have ey9_c : ExecWithin (B := .standard) w (.op (.const ⟨17, by omega⟩ 1)) y8 y9 1 :=
      ExecWithin.const hf1
    have hy9_lt : ∀ a < 12, ∀ (ha : a < R), y9.regs ⟨a, ha⟩ = y.regs ⟨a, ha⟩ :=
      fun a ha12 ha ↦ by
        dsimp only [y9, y8, y7, Data.set]
        rw [Function.update_of_ne
            (show (⟨a, ha⟩ : Fin R) ≠ ⟨17, by omega⟩ from fin_ne (by omega)),
          Function.update_of_ne
            (show (⟨a, ha⟩ : Fin R) ≠ ⟨16, by omega⟩ from fin_ne (by omega)),
          Function.update_of_ne
            (show (⟨a, ha⟩ : Fin R) ≠ ⟨17, by omega⟩ from fin_ne (by omega))]
        exact hreg_y6_lt a ha12 ha
    have hy9_15 : y9.regs ⟨15, by omega⟩ = templateTupleSign h k hh tCode := by
      dsimp only [y9, y8, y7, Data.set]
      rw [Function.update_of_ne (fin_ne (by decide)),
        Function.update_of_ne (fin_ne (by decide)),
        Function.update_of_ne (fin_ne (by decide)),
        hy6_f ⟨15, by omega⟩ (fin_ne (by decide))]
      exact hy5_15
    have hy9_16 : y9.regs ⟨16, by omega⟩ = inGVal := by
      simp [y9, y8]
    have hy9_10 : y9.regs ⟨10, by omega⟩ = 1 := (hy9_lt 10 (by decide) _).trans hy10
    have hy9_11 : y9.regs ⟨11, by omega⟩ = 0 := (hy9_lt 11 (by decide) _).trans hy11
    have hy9_7 : y9.regs ⟨7, by omega⟩ = outBase + 3 + (prefWords c).length :=
      (hy9_lt 7 (by decide) _).trans hy7
    have hy9_8 : y9.regs ⟨8, by omega⟩ = (prefCodes c).length :=
      (hy9_lt 8 (by decide) _).trans hy8
    have hy9_w : ∀ (i : ℕ) (hi : i < h), y9.regs (wDst i) =
        digs[i]'(by rw [length_decodeBaseList]; exact hi) :=
      fun i hi ↦ by
        have hw_ne : ∀ m : Fin R, m.val < 20 → wDst i ≠ m := fun m hm e ↦ by
          have := congrArg Fin.val e; dsimp [wDst] at this; omega
        dsimp only [y9, y8, y7, Data.set]
        rw [Function.update_of_ne (hw_ne ⟨17, by omega⟩ (by simp)),
          Function.update_of_ne (hw_ne ⟨16, by omega⟩ (by simp)),
          Function.update_of_ne (hw_ne ⟨17, by omega⟩ (by simp)),
          hy6_f _ (hw_ne _ (by simp)), hy5_f _ (hw_ne _ (by simp)) (hw_ne _ (by simp)),
          hy4_f _ (hw_ne _ (by simp)) (hw_ne _ (by simp)) (hw_ne _ (by simp))
            (hw_ne _ (by simp)) (hw_ne _ (by simp))
            (fun j e ↦ by
              have := congrArg Fin.val e
              dsimp only [wDst] at this; rw [ite_eq_left hi] at this; omega),
          hy3_f _ (hw_ne _ (by simp))]
        exact hy2_w ⟨i, hi⟩
    have hy9_mem : y9.mem = y.mem := by
      simp [y9, y8, y7, hy6_mem, hy5_mem, hy4_mem, hy3_mem, hy2_mem, y1]
    -- Helper executing `emitCode` from any state `s` agreeing with `y9` on `mem, 7, 8, 10,
    -- wDst`:
    let emitCode : Code .standard R :=
      .seq (storeTupleCode ⟨7, by omega⟩ ⟨10, by omega⟩ wDst h)
        (.op (.bin .add ⟨8, by omega⟩ ⟨8, by omega⟩ ⟨10, by omega⟩))
    have hexec_emit : ∀ s : Data R,
        s.mem = y.mem →
        s.regs ⟨7, by omega⟩ = outBase + 3 + (prefWords c).length →
        s.regs ⟨8, by omega⟩ = (prefCodes c).length →
        s.regs ⟨10, by omega⟩ = 1 →
        (∀ (i : ℕ) (hi : i < h),
          s.regs (wDst i) = digs[i]'(by rw [length_decodeBaseList]; exact hi)) →
        (∀ r : Fin R, r = ⟨0, by omega⟩ ∨ r = ⟨2, by omega⟩ ∨ r = ⟨4, by omega⟩ ∨
          r = ⟨5, by omega⟩ ∨ r = ⟨6, by omega⟩ ∨ r = ⟨9, by omega⟩ ∨ r = ⟨11, by omega⟩ →
          s.regs r = y.regs r) →
        ∃ u : Data R, ExecWithin w emitCode s u (2 * h + 2) ∧
          u.regs ⟨7, by omega⟩ = outBase + 3 + (prefWords c).length + h ∧
          u.regs ⟨8, by omega⟩ = (prefCodes c).length + 1 ∧
          u.regs ⟨10, by omega⟩ = 1 ∧
          (∀ (i : ℕ) (hi : i < h), u.mem (outBase + 3 + (prefWords c).length + i) =
            digs[i]'(by rw [length_decodeBaseList]; exact hi)) ∧
          (∀ a, ¬(outBase + 3 + (prefWords c).length ≤ a ∧
            a < outBase + 3 + (prefWords c).length + h) → u.mem a = y.mem a) ∧
          (∀ r : Fin R, r = ⟨0, by omega⟩ ∨ r = ⟨2, by omega⟩ ∨ r = ⟨4, by omega⟩ ∨
            r = ⟨5, by omega⟩ ∨ r = ⟨6, by omega⟩ ∨ r = ⟨9, by omega⟩ ∨ r = ⟨11, by omega⟩ →
            u.regs r = y.regs r) := by
      intro s hsmem hs7 hs8 hs10 hsw hsr
      have hpw_le : (prefWords c).length + h ≤ h * N' ^ h := by
        rw [hprefWords_len]
        have hpc_succ : (prefCodes c).length + 1 ≤ N' ^ h :=
          Nat.succ_le_of_lt ((List.length_filter_le _ _).trans_lt (by simpa using hc_lt))
        simpa only [Nat.mul_add, Nat.mul_one] using Nat.mul_le_mul_left h hpc_succ
      obtain ⟨u1, eu1, hu1_7, hu1_in, hu1_out, hu1_f⟩ :=
        exec_storeTupleCode (w := w) ⟨7, by omega⟩ ⟨10, by omega⟩ wDst h s (fin_ne (by decide))
          (fun _ _ e ↦ by have := congrArg Fin.val e; dsimp [wDst] at this; omega)
          hs10 (by rw [hs7]; exact hbd (outBase + 3 + (prefWords c).length + h) (by omega))
      have hu1_8 : u1.regs ⟨8, by omega⟩ = (prefCodes c).length :=
        (hu1_f ⟨8, by omega⟩ (fin_ne (by decide))).trans hs8
      have hu1_10 : u1.regs ⟨10, by omega⟩ = 1 :=
        (hu1_f ⟨10, by omega⟩ (fin_ne (by decide))).trans hs10
      let u := u1.set ⟨8, by omega⟩ ((prefCodes c).length + 1)
      have eu2 : ExecWithin w (.op (.bin .add ⟨8, by omega⟩ ⟨8, by omega⟩ ⟨10, by omega⟩))
          u1 u 1 :=
        exec_bin' .add _ _ _ u1 ((prefCodes c).length + 1)
          (by simp [BinOp.eval, hu1_8, hu1_10])
          (by have : (prefCodes c).length < N' ^ h :=
                (List.length_filter_le _ _).trans_lt (by simpa using hc_lt)
              exact hbd ((prefCodes c).length + 1) (by omega))
      refine ⟨u, (eu1.seq eu2).mono (by omega), ?_, by simp [u], ?_,
        fun i hi ↦ ?_, fun a ha ↦ ?_, fun r hr ↦ ?_⟩
      · simp [u, hu1_7, hs7]
      · simp [u, hu1_10]
      · simp only [u, Data.set_mem]; rw [← hs7]; exact (hu1_in i hi).trans (hsw i hi)
      · simp only [u, Data.set_mem]; rw [← hs7] at ha; exact (hu1_out a ha).trans (congrFun hsmem a)
      · have hne8 : r ≠ ⟨8, by omega⟩ := by
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact fin_ne (by decide)
        have hne7 : r ≠ ⟨7, by omega⟩ := by
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact fin_ne (by decide)
        simp [u, Function.update_of_ne hne8, hu1_f r hne7, hsr r hr]
    -- Dispatch on `c ∈ S_out`:
    let dispatchCode : Code .standard R :=
      .branch (.eq ⟨15, by omega⟩ ⟨17, by omega⟩)
        (.branch (.eq ⟨16, by omega⟩ ⟨10, by omega⟩) emitCode (.op (.copy ⟨0, by omega⟩ ⟨0,
          by omega⟩)))
        (.seq (.op (.const ⟨17, by omega⟩ 2)) <|
         .branch (.eq ⟨15, by omega⟩ ⟨17, by omega⟩)
           (.branch (.eq ⟨16, by omega⟩ ⟨11, by omega⟩) emitCode (.op (.copy ⟨0, by omega⟩ ⟨0,
             by omega⟩)))
           (.op (.copy ⟨0, by omega⟩ ⟨0, by omega⟩)))
    have hy9_core : ∀ r : Fin R, r = ⟨0, by omega⟩ ∨ r = ⟨2, by omega⟩ ∨ r = ⟨4, by omega⟩ ∨
        r = ⟨5, by omega⟩ ∨ r = ⟨6, by omega⟩ ∨ r = ⟨9, by omega⟩ ∨ r = ⟨11, by omega⟩ →
        y9.regs r = y.regs r := fun r hr ↦ by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hy9_lt _ (by decide) _
    have hmem_iff' : c ∈ S_out ↔ digs.Pairwise (· < ·) ∧
        ((templateTupleSign h k hh tCode = 1 ∧ (Finset.univ.image uVal) ∈ G.edges) ∨
         (templateTupleSign h k hh tCode = 2 ∧ (Finset.univ.image uVal) ∉ G.edges)) :=
      hmem_iff
    by_cases hc_in : c ∈ S_out
    · have hcases := (hmem_iff'.mp hc_in).2
      have hEmitBranch : ∃ u : Data R, ExecWithin w dispatchCode y9 u (2 * h + 9) ∧
          u.regs ⟨7, by omega⟩ = outBase + 3 + (prefWords c).length + h ∧
          u.regs ⟨8, by omega⟩ = (prefCodes c).length + 1 ∧
          u.regs ⟨10, by omega⟩ = 1 ∧
          (∀ (i : ℕ) (hi : i < h), u.mem (outBase + 3 + (prefWords c).length + i) =
            digs[i]'(by rw [length_decodeBaseList]; exact hi)) ∧
          (∀ a, ¬(outBase + 3 + (prefWords c).length ≤ a ∧
            a < outBase + 3 + (prefWords c).length + h) → u.mem a = y.mem a) ∧
          (∀ r : Fin R, r = ⟨0, by omega⟩ ∨ r = ⟨2, by omega⟩ ∨ r = ⟨4, by omega⟩ ∨
            r = ⟨5, by omega⟩ ∨ r = ⟨6, by omega⟩ ∨ r = ⟨9, by omega⟩ ∨ r = ⟨11, by omega⟩ →
            u.regs r = y.regs r) := by
        rcases hcases with ⟨ht1, huG⟩ | ⟨ht2, huNotG⟩
        · have hc1 : Cond.Holds (.eq ⟨15, by omega⟩ ⟨17, by omega⟩) y9 := by
            rw [Cond.holds_eq, hy9_15, ht1]; simp [y9]
          have hc2 : Cond.Holds (.eq ⟨16, by omega⟩ ⟨10, by omega⟩) y9 := by
            rw [Cond.holds_eq, hy9_16, hy9_10]; dsimp only [inGVal]; rw [ite_eq_left huG]
          obtain ⟨u, ⟨nu, hnu, eu⟩, hrest⟩ :=
            hexec_emit y9 hy9_mem hy9_7 hy9_8 hy9_10 hy9_w hy9_core
          exact ⟨u, ⟨nu + 1 + 1, by omega, .branch_pos hc1 (.branch_pos hc2 eu)⟩, hrest⟩
        · have hc1 : ¬Cond.Holds (.eq ⟨15, by omega⟩ ⟨17, by omega⟩) y9 := by
            rw [Cond.holds_eq, hy9_15, ht2]; simp [y9]
          let y10 := y9.set ⟨17, by omega⟩ 2
          have hc2 : Cond.Holds (.eq ⟨15, by omega⟩ ⟨17, by omega⟩) y10 := by
            simp [Cond.holds_eq, y10, hy9_15, ht2]
          have hc3 : Cond.Holds (.eq ⟨16, by omega⟩ ⟨11, by omega⟩) y10 := by
            simp [Cond.holds_eq, y10, hy9_16, hy9_11, inGVal, huNotG]
          obtain ⟨u, ⟨nu, hnu, eu⟩, hrest⟩ := hexec_emit y10 hy9_mem
            (by simp [y10, hy9_7])
            (by simp [y10, hy9_8])
            (by simp [y10, hy9_10])
            (fun i hi ↦ by
              dsimp only [y10, Data.set]
              rw [Function.update_of_ne (by
                intro e; have := congrArg Fin.val e
                dsimp only [wDst] at this; rw [ite_eq_left hi] at this; omega)]
              exact hy9_w i hi)
            (fun r hr ↦ by
              have hne17 : r ≠ ⟨17, by omega⟩ := by
                rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  exact fin_ne (by decide)
              dsimp only [y10, Data.set]
              rw [Function.update_of_ne hne17]
              exact hy9_core r hr)
          exact ⟨u, ⟨1 + (nu + 1 + 1) + 2, by omega,
            .branch_neg hc1 ((Exec.const hf2).seq (.branch_pos hc2 (.branch_pos hc3 eu)))⟩,
            hrest⟩
      obtain ⟨u, eu, hu7, hu8, hu10, hu_in, hu_out, hu_core⟩ := hEmitBranch
      let z := u.set ⟨9, by omega⟩ (c + 1)
      have hu9 : u.regs ⟨9, by omega⟩ = c :=
        hu_core ⟨9, by omega⟩ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      have ez : ExecWithin w (.op (.bin .add ⟨9, by omega⟩ ⟨9, by omega⟩ ⟨10,
        by omega⟩)) u z 1 :=
        exec_bin' .add _ _ _ u (c + 1) (by simp [BinOp.eval, hu9, hu10])
          (hbd (c + 1) ((Nat.succ_le_of_lt hc_lt).trans (hN'h_le_bnd.trans hpow_h2_le)))
      obtain ⟨n_inner, hn_inner, e_inner⟩ :=
        ey4.seq (ey5.seq (ey6.seq (ey7_a.seq (ey8_l.seq (ey9_c.seq eu)))))
      have hpc_next : prefCodes (c + 1) = prefCodes c ++ [c] := by
        simp [prefCodes, List.range_succ, List.filter_append, hc_in]
      have hpw_next : prefWords (c + 1) = prefWords c ++ digs := by
        simp [prefWords, hpc_next, digs]
      refine ⟨z, by
        unfold regularizePhase2BodyCode
        exact ExecWithin.mono
          (ExecWithin.seq ey1 (ExecWithin.seq ey2 (ExecWithin.seq ey3
            (ExecWithin.seq ⟨n_inner + 1, le_rfl, .branch_pos hc_eq14 e_inner⟩ ez))))
          (by dsimp only [T_p2Body]; omega),
        ⟨Nat.succ_le_of_lt hc_lt,
          by simp [z]; simpa using (hu_core ⟨0, by omega⟩ (Or.inl rfl)).trans hy0,
          by simp [z, hu_core ⟨2, by omega⟩ (Or.inr (Or.inl rfl)), hy2],
          by simp [z, hu_core ⟨4, by omega⟩ (Or.inr (Or.inr (Or.inl rfl))), hy4],
          by simp [z, hu_core ⟨5, by omega⟩ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hy5],
          by simp [z,
            hu_core ⟨6, by omega⟩ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), hy6],
          by simp [z, hu7, hpw_next, digs, Nat.add_assoc],
          by simp [z, hu8, hpc_next],
          by simp [z],
          by simp [z, hu10],
          by simp [z,
            hu_core ⟨11, by omega⟩
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))), hy11],
          fun a ha ↦ by
            simp only [z, Data.set_mem]; rw [hu_out a (by omega)]; exact hymem_pre a ha,
          by simp only [z, Data.set_mem]; rw [hu_out _ (by omega)]; exact hymem_1,
          fun idx hidx ↦ ?_,
          fun a ha ↦ ?_⟩,
        by simp [z]⟩
      · simp only [z, Data.set_mem]
        by_cases hlt_w : idx < (prefWords c).length
        · rw [hu_out _ (by omega), hymem_words idx hlt_w]
          simp only [hpw_next, List.getElem_append_left hlt_w]
        · have hge_w : (prefWords c).length ≤ idx := Nat.le_of_not_lt hlt_w
          have hrem : idx - (prefWords c).length < h := by
            simp only [hpw_next, List.length_append, digs, length_decodeBaseList] at hidx
            omega
          rw [show outBase + 3 + idx =
              outBase + 3 + (prefWords c).length + (idx - (prefWords c).length) from by omega,
            hu_in _ hrem]
          simp only [hpw_next, List.getElem_append_right hge_w]
      · simp only [z, Data.set_mem]
        simp only [hpw_next, List.length_append, digs, length_decodeBaseList] at ha
        rw [hu_out a (by omega)]
        exact hymem_zero a (by omega)
    · -- `c ∉ S_out`, while `hpair` holds:
      have hno_emit : ¬((templateTupleSign h k hh tCode = 1 ∧
            (Finset.univ.image uVal) ∈ G.edges) ∨
          (templateTupleSign h k hh tCode = 2 ∧
            (Finset.univ.image uVal) ∉ G.edges)) :=
        fun hor ↦ hc_in (hmem_iff'.mpr ⟨hpair, hor⟩)
      have hNoopBranch : ∃ u : Data R, ExecWithin w dispatchCode y9 u 9 ∧
          u.mem = y.mem ∧
          u.regs ⟨7, by omega⟩ = outBase + 3 + (prefWords c).length ∧
          u.regs ⟨8, by omega⟩ = (prefCodes c).length ∧
          u.regs ⟨10, by omega⟩ = 1 ∧
          (∀ r : Fin R, r = ⟨0, by omega⟩ ∨ r = ⟨2, by omega⟩ ∨ r = ⟨4, by omega⟩ ∨
            r = ⟨5, by omega⟩ ∨ r = ⟨6, by omega⟩ ∨ r = ⟨9, by omega⟩ ∨ r = ⟨11, by omega⟩ →
            u.regs r = y.regs r) := by
        by_cases ht1 : templateTupleSign h k hh tCode = 1
        · have hnotG : (Finset.univ.image uVal) ∉ G.edges :=
            fun hG ↦ hno_emit (Or.inl ⟨ht1, hG⟩)
          have hc1 : Cond.Holds (.eq ⟨15, by omega⟩ ⟨17, by omega⟩) y9 := by
            rw [Cond.holds_eq, hy9_15, ht1]; simp [y9]
          have hc2 : ¬Cond.Holds (.eq ⟨16, by omega⟩ ⟨10, by omega⟩) y9 := by
            rw [Cond.holds_eq, hy9_16, hy9_10]; dsimp only [inGVal]; rw [ite_eq_right hnotG]; decide
          let u := y9.set ⟨0, by omega⟩ (y9.regs ⟨0, by omega⟩)
          refine ⟨u, ⟨1 + 2 + 1, by omega, .branch_pos hc1 (.branch_neg hc2 Exec.copy)⟩,
            hy9_mem,
            by simp [u, hy9_7],
            by simp [u, hy9_8],
            by simp [u, hy9_10],
            fun r hr ↦ by
              by_cases h0 : r = ⟨0, by omega⟩
              · subst h0; dsimp only [u, Data.set]; rw [Function.update_self]
                exact hy9_core ⟨0, by omega⟩ (Or.inl rfl)
              · dsimp only [u, Data.set]; rw [Function.update_of_ne h0]
                exact hy9_core r hr⟩
        · have hc1 : ¬Cond.Holds (.eq ⟨15, by omega⟩ ⟨17, by omega⟩) y9 := by
            rw [Cond.holds_eq, hy9_15]; dsimp only [y9, Data.set]; rw [Function.update_self]
            exact ht1
          let y10 := y9.set ⟨17, by omega⟩ 2
          have h10_core : ∀ r : Fin R,
              r = ⟨0, by omega⟩ ∨ r = ⟨2, by omega⟩ ∨ r = ⟨4, by omega⟩ ∨
              r = ⟨5, by omega⟩ ∨ r = ⟨6, by omega⟩ ∨ r = ⟨9, by omega⟩ ∨
              r = ⟨11, by omega⟩ →
              (y10.set ⟨0, by omega⟩ (y10.regs ⟨0, by omega⟩)).regs r = y.regs r :=
            fun r hr ↦ by
              have hne17 : r ≠ ⟨17, by omega⟩ := by
                rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  exact fin_ne (by decide)
              by_cases h0 : r = ⟨0, by omega⟩
              · subst h0
                dsimp only [y10, Data.set]
                rw [Function.update_self, Function.update_of_ne hne17]
                exact hy9_core ⟨0, by omega⟩ (Or.inl rfl)
              · dsimp only [y10, Data.set]
                rw [Function.update_of_ne h0, Function.update_of_ne hne17]
                exact hy9_core r hr
          by_cases ht2 : templateTupleSign h k hh tCode = 2
          · have hinG_true : (Finset.univ.image uVal) ∈ G.edges :=
              by_contra fun hnotG ↦ hno_emit (Or.inr ⟨ht2, hnotG⟩)
            have hc2 : Cond.Holds (.eq ⟨15, by omega⟩ ⟨17, by omega⟩) y10 := by
              simp [Cond.holds_eq, y10, hy9_15, ht2]
            have hc3 : ¬Cond.Holds (.eq ⟨16, by omega⟩ ⟨11, by omega⟩) y10 := by
              simp [Cond.holds_eq, y10, hy9_16, hy9_11, inGVal, hinG_true]
            refine ⟨y10.set ⟨0, by omega⟩ (y10.regs ⟨0, by omega⟩),
              ⟨1 + (1 + 2 + 1) + 2, by omega, .branch_neg hc1
                ((Exec.const hf2).seq (.branch_pos hc2 (.branch_neg hc3 Exec.copy)))⟩,
              hy9_mem,
              by simp [y10, hy9_7],
              by simp [y10, hy9_8],
              by simp [y10, hy9_10], h10_core⟩
          · have hc2 : ¬Cond.Holds (.eq ⟨15, by omega⟩ ⟨17, by omega⟩) y10 := by
              simp [Cond.holds_eq, y10, hy9_15, ht2]
            refine ⟨y10.set ⟨0, by omega⟩ (y10.regs ⟨0, by omega⟩),
              ⟨1 + (1 + 2) + 2, by omega,
                .branch_neg hc1 ((Exec.const hf2).seq (.branch_neg hc2 Exec.copy))⟩,
              hy9_mem,
              by simp [y10, hy9_7],
              by simp [y10, hy9_8],
              by simp [y10, hy9_10], h10_core⟩
      obtain ⟨u, eu, humem, hu7, hu8, hu10, hu_core⟩ := hNoopBranch
      let z := u.set ⟨9, by omega⟩ (c + 1)
      have hu9 : u.regs ⟨9, by omega⟩ = c :=
        hu_core ⟨9, by omega⟩ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      have ez : ExecWithin w (.op (.bin .add ⟨9, by omega⟩ ⟨9, by omega⟩ ⟨10,
        by omega⟩)) u z 1 :=
        exec_bin' .add _ _ _ u (c + 1) (by simp [BinOp.eval, hu9, hu10])
          (hbd (c + 1) ((Nat.succ_le_of_lt hc_lt).trans (hN'h_le_bnd.trans hpow_h2_le)))
      obtain ⟨n_inner, hn_inner, e_inner⟩ :=
        ey4.seq (ey5.seq (ey6.seq (ey7_a.seq (ey8_l.seq (ey9_c.seq eu)))))
      have hpc_next : prefCodes (c + 1) = prefCodes c := by
        simp [prefCodes, List.range_succ, List.filter_append, hc_in]
      have hpw_next : prefWords (c + 1) = prefWords c := by simp [prefWords, hpc_next]
      refine ⟨z, by
        unfold regularizePhase2BodyCode
        exact ExecWithin.mono
          (ExecWithin.seq ey1 (ExecWithin.seq ey2 (ExecWithin.seq ey3
            (ExecWithin.seq ⟨n_inner + 1, le_rfl, .branch_pos hc_eq14 e_inner⟩ ez))))
          (by dsimp only [T_p2Body]; omega),
        ⟨Nat.succ_le_of_lt hc_lt,
          by simp [z]; simpa using (hu_core ⟨0, by omega⟩ (Or.inl rfl)).trans hy0,
          by simp [z, hu_core ⟨2, by omega⟩ (Or.inr (Or.inl rfl)), hy2],
          by simp [z, hu_core ⟨4, by omega⟩ (Or.inr (Or.inr (Or.inl rfl))), hy4],
          by simp [z, hu_core ⟨5, by omega⟩ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hy5],
          by simp [z,
            hu_core ⟨6, by omega⟩ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), hy6],
          by simp [z, hu7, hpw_next],
          by simp [z, hu8, hpc_next],
          by simp [z],
          by simp [z, hu10],
          by simp [z,
            hu_core ⟨11, by omega⟩
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))), hy11],
          fun a ha ↦ by simp [z, humem, hymem_pre a ha],
          by simp [z, humem, hymem_1],
          fun idx hidx ↦ by
            simp only [z, Data.set_mem, humem]
            simp only [hpw_next] at hidx ⊢
            exact hymem_words idx hidx,
          fun a ha ↦ by simp only [hpw_next] at ha; simp [z, humem, hymem_zero a ha]⟩,
        by simp [z]⟩
  · -- `¬ digs.Pairwise (· < ·)`: skips `phase2CheckAndEmit` directly!
    have hc_not_in : c ∉ S_out := fun hm ↦ hpair (hmem_iff.mp hm).1
    have hc_neq14 : ¬Cond.Holds (.eq ⟨14, by omega⟩ ⟨10, by omega⟩) y3 := by
      simp [Cond.holds_eq, hy3_14, hpair, hy3_10]
    let u := y3.set ⟨0, by omega⟩ (y3.regs ⟨0, by omega⟩)
    let z := u.set ⟨9, by omega⟩ (c + 1)
    have hnot_w : ∀ a < 20, ∀ (ha : a < R), ∀ i < h, (⟨a, ha⟩ : Fin R) ≠ wDst i :=
      fun _ _ _ _ _ e ↦ by have := congrArg Fin.val e; dsimp [wDst] at this; omega
    have hu9 : u.regs ⟨9, by omega⟩ = c := by
      dsimp only [u, Data.set]
      rw [Function.update_of_ne
        (show (⟨9, by omega⟩ : Fin R) ≠ ⟨0, by omega⟩ from fin_ne (by decide))]
      exact hreg_y3 _ (fin_ne (by decide)) (fin_ne (by decide)) (hnot_w 9 (by decide) _)
    have hu10 : u.regs ⟨10, by omega⟩ = 1 := by simp [u, hy3_10]
    have ez : ExecWithin w (.op (.bin .add ⟨9, by omega⟩ ⟨9, by omega⟩ ⟨10,
      by omega⟩)) u z 1 :=
      exec_bin' .add _ _ _ u (c + 1) (by simp [BinOp.eval, hu9, hu10])
        (hbd (c + 1) ((Nat.succ_le_of_lt hc_lt).trans (hN'h_le_bnd.trans hpow_h2_le)))
    have hpc_next : prefCodes (c + 1) = prefCodes c := by
      simp [prefCodes, List.range_succ, List.filter_append, hc_not_in]
    have hpw_next : prefWords (c + 1) = prefWords c := by simp [prefWords, hpc_next]
    have hzu_mem : z.mem = y.mem := by simp [z, u, hy3_mem, hy2_mem, y1]
    have hzu_lt : ∀ a < 20, ∀ (ha : a < R),
        a ≠ 0 → a ≠ 9 → a ≠ 13 → a ≠ 14 → z.regs ⟨a, ha⟩ = y.regs ⟨a, ha⟩ :=
      fun a ha_lt ha h0 h9 h13 h14 ↦ by
        dsimp only [z, u, Data.set]
        rw [Function.update_of_ne
            (show (⟨a, ha⟩ : Fin R) ≠ ⟨9, by omega⟩ from fin_ne h9),
          Function.update_of_ne
            (show (⟨a, ha⟩ : Fin R) ≠ ⟨0, by omega⟩ from fin_ne h0)]
        exact hreg_y3 _ (fin_ne h13) (fin_ne h14) (hnot_w a ha_lt ha)
    refine ⟨z, by
      unfold regularizePhase2BodyCode
      exact ExecWithin.mono
        (ExecWithin.seq ey1 (ExecWithin.seq ey2 (ExecWithin.seq ey3
          (ExecWithin.seq ⟨1 + 2, le_rfl, .branch_neg hc_neq14 Exec.copy⟩ ez))))
        (by dsimp only [T_p2Body]; omega),
      ⟨Nat.succ_le_of_lt hc_lt,
        by simp [z, u]; simpa using
          (hreg_y3 ⟨0, by omega⟩ (fin_ne (by decide)) (fin_ne (by decide))
            (hnot_w 0 (by decide) _)).trans hy0,
        (hzu_lt 2 (by decide) _ (by decide) (by decide) (by decide) (by decide)).trans hy2,
        (hzu_lt 4 (by decide) _ (by decide) (by decide) (by decide) (by decide)).trans hy4,
        (hzu_lt 5 (by decide) _ (by decide) (by decide) (by decide) (by decide)).trans hy5,
        (hzu_lt 6 (by decide) _ (by decide) (by decide) (by decide) (by decide)).trans hy6,
        by rw [hpw_next]; exact
          (hzu_lt 7 (by decide) _ (by decide) (by decide) (by decide) (by decide)).trans hy7,
        by rw [hpc_next]; exact
          (hzu_lt 8 (by decide) _ (by decide) (by decide) (by decide) (by decide)).trans hy8,
        by simp [z],
        (hzu_lt 10 (by decide) _ (by decide) (by decide) (by decide) (by decide)).trans hy10,
        (hzu_lt 11 (by decide) _ (by decide) (by decide) (by decide) (by decide)).trans hy11,
        fun a ha ↦ by rw [hzu_mem]; exact hymem_pre a ha,
        by rw [hzu_mem]; exact hymem_1,
        fun idx hidx ↦ by
          rw [hzu_mem]; simp only [hpw_next] at hidx ⊢; exact hymem_words idx hidx,
        fun a ha ↦ by simp only [hpw_next] at ha; rw [hzu_mem]; exact hymem_zero a ha⟩,
      by simp [z]⟩

private lemma exec_regularizeCode_zero {h k w : ℕ} (hh : 2 ≤ h) (hhk : h < k)
    (G : TauCeti.UniformHypergraph h (Fin 0))
    (hfit : Fits w (4 * ((k * templateSize h k) * 0 + 4) ^ (h + 2))) :
    let B := templateSize h k
    let Cv := k * B
    let G' := regularizeHypergraph (k := k) hh G
    let out := encodePartiteHypergraph (0 * B) G'
    let C_step := 250 + 30 * h + (2 * h + 5) * Nat.factorial h + 4 * Cv ^ h
    ∃ y : Data (20 + 2 * h),
      ExecWithin w (regularizeCode h k hh) (.init (encodeUniformHypergraph 0 G)) y
        (C_step * (Cv ^ h * 0 ^ h + 1)) ∧
      outputList y.mem (y.regs ⟨6, by omega⟩) = out ∧
      y.regs ⟨6, by omega⟩ + out.length + 1 ≤ y.regs ⟨19, by omega⟩ ∧
      y.regs ⟨19, by omega⟩ ≤ (2 * h * Cv ^ h + 20) * (0 ^ h + 1) ∧
      y.regs ⟨19, by omega⟩ ≤ 4 * (Cv * 0 + 4) ^ (h + 2) ∧
      ∀ a, y.regs ⟨19, by omega⟩ ≤ a → y.mem a = 0 := by
  extract_lets B Cv G' out C_step
  let R := 20 + 2 * h
  let inp := encodeUniformHypergraph 0 G
  let m_in := G.edges.card
  have hm_in_le : m_in ≤ 0 ^ h := card_edges_le_pow G
  have hm0 : m_in = 0 := by rw [zero_pow (by omega)] at hm_in_le; omega
  have hinp_eq : inp = [0, 0] := by
    have h0 : G.edges = ∅ := Finset.card_eq_zero.mp hm0
    exact encodeUniformHypergraph_empty 0 G h0
  have hbd : ∀ v ≤ 4 * (Cv * 0 + 4) ^ (h + 2), Fits w v := fun _ hv ↦ hfit.of_le hv
  have h16 : 16 ≤ (Cv * 0 + 4) ^ (h + 2) := by
    calc 16 = 4 ^ 2 := by decide
      _ ≤ 4 ^ (h + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (Cv * 0 + 4) ^ (h + 2) := by ring
  have hf1 : Fits w 1 := hbd 1 (by omega)
  have hf2 : Fits w 2 := hbd 2 (by omega)
  have hf4 : Fits w 4 := hbd 4 (by omega)
  have hf6 : Fits w 6 := hbd 6 (by omega)
  have hf10 : Fits w 10 := hbd 10 (by omega)
  have hG'_empty : G'.edges = ∅ := by
    ext e'; simp only [Finset.notMem_empty, iff_false]
    intro he'; have := (regularizeHypergraph_properties hh hhk G).2.2.2.2
    rw [zero_pow (by omega), mul_zero] at this
    have hpos : 0 < G'.edges.card := Finset.card_pos.mpr ⟨e', he'⟩
    change 0 < (regularizeHypergraph hh G).edges.card at hpos
    omega
  have hout_zero : out = [0, 0] := by
    have h0_edges : (toFinUniform G').edges = ∅ := by simp [hG'_empty]
    dsimp only [out]; rw [encodePartiteHypergraph_eq, encodeUniformHypergraph_empty _ _ h0_edges]
    simp
  let x0 : Data R := .init inp
  let s1 := x0.set ⟨10, by omega⟩ 1
  let s2 := s1.set ⟨11, by omega⟩ 0
  let s3 := s2.set ⟨2, by omega⟩ 2
  let s4 := s3.set ⟨17, by omega⟩ 4
  let s5 := s4.set ⟨2, by omega⟩ 6
  let s6 := s5.set ⟨0, by omega⟩ 0
  let s7 := s6.set ⟨17, by omega⟩ 2
  let s8 := s7.set ⟨1, by omega⟩ 0
  have e_1 : ExecWithin (B := .standard) w (.op (.const ⟨10, by omega⟩ 1)) x0 s1 1 :=
    ExecWithin.const hf1
  have e_2 : ExecWithin (B := .standard) w (.op (.const ⟨11, by omega⟩ 0)) s1 s2 1 :=
    ExecWithin.const (fits_zero w)
  have e_3 : ExecWithin (B := .standard) w (.op (.load ⟨2, by omega⟩ ⟨11, by omega⟩)) s2 s3 1 :=
    exec_load' _ _ s2 2 (by simp [s2, s1, x0, hinp_eq, Data.init_mem_zero])
  have e_4 : ExecWithin (B := .standard) w (.op (.const ⟨17, by omega⟩ 4)) s3 s4 1 :=
    ExecWithin.const hf4
  have e_5 : ExecWithin w (.op (.bin .add ⟨2, by omega⟩ ⟨2, by omega⟩ ⟨17, by omega⟩)) s4 s5 1 :=
    exec_bin' .add _ _ _ s4 6 (by simp [s4, s3, BinOp.eval]) hf6
  have e_6 : ExecWithin (B := .standard) w (.op (.load ⟨0, by omega⟩ ⟨10, by omega⟩)) s5 s6 1 :=
    exec_load' _ _ s5 0 (by simp [s5, s4, s3, s2, s1, x0, hinp_eq])
  have e_7 : ExecWithin (B := .standard) w (.op (.const ⟨17, by omega⟩ 2)) s6 s7 1 :=
    ExecWithin.const hf2
  have e_8 : ExecWithin (B := .standard) w (.op (.load ⟨1, by omega⟩ ⟨17, by omega⟩)) s7 s8 1 :=
    exec_load' _ _ s7 0 (by simp [s7, s6, s5, s4, s3, s2, s1, x0, hinp_eq])
  have hc : Cond.Holds (.eq ⟨0, by omega⟩ ⟨11, by omega⟩) s8 := by
    simp [Cond.holds_eq, s8, s7, s6, s5, s4, s3, s2]
  let z1 := s8.set ⟨6, by omega⟩ 6
  let z2 := z1.set ⟨17, by omega⟩ 2
  let z3 := z2.write 6 2
  let z4 := z3.set ⟨7, by omega⟩ 7
  let z5 := z4.write 7 0
  let z6 := z5.set ⟨7, by omega⟩ 8
  let z7 := z6.write 8 0
  let z8 := z7.set ⟨17, by omega⟩ 4
  let y := z8.set ⟨19, by omega⟩ 10
  have eZ : ExecWithin w
      (.seq (.op (.copy ⟨6, by omega⟩ ⟨2, by omega⟩)) <|
       .seq (.op (.const ⟨17, by omega⟩ 2)) <|
       .seq (.op (.store ⟨6, by omega⟩ ⟨17, by omega⟩)) <|
       .seq (.op (.bin .add ⟨7, by omega⟩ ⟨6, by omega⟩ ⟨10, by omega⟩)) <|
       .seq (.op (.store ⟨7, by omega⟩ ⟨11, by omega⟩)) <|
       .seq (.op (.bin .add ⟨7, by omega⟩ ⟨7, by omega⟩ ⟨10, by omega⟩)) <|
       .seq (.op (.store ⟨7, by omega⟩ ⟨11, by omega⟩)) <|
       .seq (.op (.const ⟨17, by omega⟩ 4)) <|
       .op (.bin .add ⟨19, by omega⟩ ⟨6, by omega⟩ ⟨17, by omega⟩)) s8 y 9 := by
    have ez1 : ExecWithin (B := .standard) w (.op (.copy ⟨6, by omega⟩ ⟨2, by omega⟩)) s8 z1 1 :=
      exec_copy' _ _ s8 6 (by simp [s8, s7, s6, s5])
    have ez2 : ExecWithin (B := .standard) w (.op (.const ⟨17, by omega⟩ 2)) z1 z2 1 :=
      ExecWithin.const hf2
    have ez3 : ExecWithin (B := .standard) w (.op (.store ⟨6, by omega⟩ ⟨17, by omega⟩))
        z2 z3 1 :=
      exec_store' _ _ z2 6 2 (by simp [z2, z1]) (by simp [z2])
    have ez4 : ExecWithin w (.op (.bin .add ⟨7, by omega⟩ ⟨6, by omega⟩ ⟨10, by omega⟩))
        z3 z4 1 :=
      exec_bin' .add _ _ _ z3 7
        (by simp [z3, z2, z1, s8, s7, s6, s5, s4, s3, s2, s1, BinOp.eval])
        (hf10.of_le (by decide))
    have ez5 : ExecWithin (B := .standard) w (.op (.store ⟨7, by omega⟩ ⟨11, by omega⟩))
        z4 z5 1 :=
      exec_store' _ _ z4 7 0 (by simp [z4])
        (by simp [z4, z3, z2, z1, s8, s7, s6, s5, s4, s3, s2])
    have ez6 : ExecWithin w (.op (.bin .add ⟨7, by omega⟩ ⟨7, by omega⟩ ⟨10, by omega⟩))
        z5 z6 1 :=
      exec_bin' .add _ _ _ z5 8
        (by simp [z5, z4, z3, z2, z1, s8, s7, s6, s5, s4, s3, s2, s1, BinOp.eval])
        (hf10.of_le (by decide))
    have ez7 : ExecWithin (B := .standard) w (.op (.store ⟨7, by omega⟩ ⟨11, by omega⟩))
        z6 z7 1 :=
      exec_store' _ _ z6 8 0 (by simp [z6])
        (by simp [z6, z5, z4, z3, z2, z1, s8, s7, s6, s5, s4, s3, s2])
    have ez8 : ExecWithin (B := .standard) w (.op (.const ⟨17, by omega⟩ 4)) z7 z8 1 :=
      ExecWithin.const hf4
    have ez9 : ExecWithin w (.op (.bin .add ⟨19, by omega⟩ ⟨6, by omega⟩ ⟨17, by omega⟩))
        z8 y 1 :=
      exec_bin' .add _ _ _ z8 10
        (by simp [z8, z7, z6, z5, z4, z3, z2, z1, BinOp.eval])
        hf10
    exact (ez1.seq (ez2.seq (ez3.seq (ez4.seq (ez5.seq (ez6.seq (ez7.seq (ez8.seq ez9)))))))).mono
      (by omega)
  obtain ⟨nZ, hnZ, hExecZ⟩ := eZ
  have eFull : ExecWithin w (regularizeCode h k hh) x0 y 18 :=
    (e_1.seq (e_2.seq (e_3.seq (e_4.seq (e_5.seq (e_6.seq (e_7.seq
      (e_8.seq ⟨nZ + 1, le_rfl, .branch_pos hc hExecZ⟩)))))))).mono (by omega)
  refine ⟨y, eFull.mono ?_, ?_, ?_, ?_, ?_, fun a ha ↦ ?_⟩
  · rw [zero_pow (by omega), Nat.mul_zero, Nat.zero_add, Nat.mul_one]
    dsimp only [C_step]; omega
  · rw [hout_zero]
    refine outputList_eq_iff.mpr ⟨?_, fun i ↦ ?_⟩
    · simp [y, z8, z7, z6, z5, z4, z3, z2, z1]
    · change y.mem (y.regs ⟨6, by omega⟩ + 1 + i.val) = ([0, 0] : List ℕ)[i.val]
      fin_cases i <;> simp [y, z8, z7, z6, z5, z4, z3, z2, z1]
  · simp [y, z8, z7, z6, z5, z4, z3, z2, z1, hout_zero]
  · simp only [y, Data.set_regs, Function.update_self]
    rw [zero_pow (by omega), Nat.zero_add, Nat.mul_one]; omega
  · simp only [y, Data.set_regs, Function.update_self]; omega
  · simp only [y, Data.set_regs, Function.update_self] at ha
    simp only [y, z8, z7, z6, z5, z4, z3, z2, z1, s8, s7, s6, s5, s4, s3, s2, s1,
      Data.set_mem, Data.write_mem]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
    cases a with
    | zero => omega
    | succ a' =>
      change (Data.init inp : Data R).mem (a' + 1) = 0
      simp [hinp_eq, Data.init_mem_succ, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp; omega : ([0, 0] : List ℕ).length ≤ a')]

private lemma exec_regularizePhase2FromQ0 {h k N w : ℕ} (hh : 2 ≤ h) (hhk : h < k) (hN : 0 < N)
    (G : TauCeti.UniformHypergraph h (Fin N))
    (q0 : Data (20 + 2 * h))
    (hq0_0 : q0.regs ⟨0, by omega⟩ = N)
    (hq0_2 : q0.regs ⟨2, by omega⟩ = 6 + h * G.edges.card)
    (hq0_4 : q0.regs ⟨4, by omega⟩ = (k * templateSize h k) * N)
    (hq0_5 : q0.regs ⟨5, by omega⟩ = ((k * templateSize h k) * N) ^ h)
    (hq0_6 : q0.regs ⟨6, by omega⟩ = (6 + h * G.edges.card) + N ^ h + 4)
    (hq0_10 : q0.regs ⟨10, by omega⟩ = 1)
    (hq0_11 : q0.regs ⟨11, by omega⟩ = 0)
    (hq0_zero : ∀ a ≥ (6 + h * G.edges.card) + N ^ h + 4, q0.mem a = 0)
    (hq0_adj : ∀ u : Fin h → Fin N,
      q0.mem (6 + h * G.edges.card + listBaseCode N (List.ofFn fun r : Fin h ↦ (u r).val)) =
        if (Finset.univ.image u) ∈ G.edges then 1 else 0)
    (hfit : Fits w (4 * ((k * templateSize h k) * N + 4) ^ (h + 2))) :
    let B := templateSize h k
    let Cv := k * B
    let G' := regularizeHypergraph (k := k) hh G
    let R := 20 + 2 * h
    let N' := Cv * N
    let out := encodePartiteHypergraph (N * B) G'
    let T_p2Body := 30 + 22 * h + 4 * Cv ^ h
    ∃ y : Data R,
      ExecWithin w (regularizePhase2Code h k hh) q0 y (6 + (N' ^ h * (T_p2Body + 2) + 2) + 9) ∧
      outputList y.mem (y.regs ⟨6, by omega⟩) = out ∧
      y.regs ⟨6, by omega⟩ + out.length + 1 ≤ y.regs ⟨19, by omega⟩ ∧
      y.regs ⟨19, by omega⟩ ≤ (2 * h * Cv ^ h + 20) * (N ^ h + 1) ∧
      y.regs ⟨19, by omega⟩ ≤ 4 * (Cv * N + 4) ^ (h + 2) ∧
      ∀ a, y.regs ⟨19, by omega⟩ ≤ a → y.mem a = 0 := by
  extract_lets B Cv G' R N' out T_p2Body
  let baseTbl := 6 + h * G.edges.card
  let outBase := baseTbl + N ^ h + 4
  change q0.regs ⟨2, by omega⟩ = baseTbl at hq0_2
  change q0.regs ⟨4, by omega⟩ = N' at hq0_4
  change q0.regs ⟨5, by omega⟩ = N' ^ h at hq0_5
  change q0.regs ⟨6, by omega⟩ = outBase at hq0_6
  change ∀ a ≥ outBase, q0.mem a = 0 at hq0_zero
  have hB : 0 < B := templateSize_pos (by omega) k
  have hk_pos : 0 < k := by omega
  have hCv : 0 < Cv := Nat.mul_pos hk_pos hB
  have hN' : 0 < N' := Nat.mul_pos hCv hN
  let m_in := G.edges.card
  have hm_in_le : m_in ≤ N ^ h := card_edges_le_pow G
  have hbd : ∀ v ≤ 4 * (Cv * N + 4) ^ (h + 2), Fits w v := fun _ hv ↦ hfit.of_le hv
  have hpow_pos : 1 ≤ (Cv * N + 4) ^ (h + 2) := Nat.one_le_pow _ _ (by omega)
  have hf2 : Fits w 2 := hbd 2 (by omega)
  have hf3 : Fits w 3 := hbd 3 (by omega)
  have hmb : N ^ h ≤ (Cv * N + 4) ^ h ∧ N' ^ h ≤ (Cv * N + 4) ^ h ∧ h ≤ Cv * N + 4 ∧
      (Cv * N + 4) ^ h ≤ 4 * (Cv * N + 4) ^ (h + 2) ∧ Cv * N + 4 ≤ 4 * (Cv * N + 4) ^ (h + 2) ∧
      outBase ≤ 2 * (Cv * N + 4) ^ (h + 2) ∧
      outBase + 5 + h * N' ^ h ≤ 4 * (Cv * N + 4) ^ (h + 2) := regularize_mem_bounds hh hhk hN G
  obtain ⟨_, _, hh_le_bnd, _, hlin_h2_le, houtBase_le, houtMax_le⟩ := hmb
  let q1 := q0.set ⟨17, by omega⟩ (outBase + 1)
  let q2 := q1.write (outBase + 1) N'
  let q3 := q2.set ⟨17, by omega⟩ 3
  let q4 := q3.set ⟨7, by omega⟩ (outBase + 3)
  let q5 := q4.set ⟨8, by omega⟩ 0
  let q6 := q5.set ⟨9, by omega⟩ 0
  have eq1 : ExecWithin w (.op (.bin .add ⟨17, by omega⟩ ⟨6, by omega⟩ ⟨10, by omega⟩))
      q0 q1 1 :=
    exec_bin' .add _ _ _ q0 (outBase + 1) (by simp [BinOp.eval, hq0_6, hq0_10])
      (hbd (outBase + 1) (by omega))
  have eq2 : ExecWithin (B := .standard) w (.op (.store ⟨17, by omega⟩ ⟨4, by omega⟩)) q1 q2 1 :=
    exec_store' _ _ q1 (outBase + 1) N' (by simp [q1]) (by simp [q1, hq0_4])
  have eq3 : ExecWithin (B := .standard) w (.op (.const ⟨17, by omega⟩ 3)) q2 q3 1 :=
    ExecWithin.const hf3
  have eq4 : ExecWithin w (.op (.bin .add ⟨7, by omega⟩ ⟨6, by omega⟩ ⟨17, by omega⟩))
      q3 q4 1 :=
    exec_bin' .add _ _ _ q3 (outBase + 3)
      (by simp [q3, q2, q1, BinOp.eval, hq0_6])
      (hbd (outBase + 3) (by omega))
  have eq5 : ExecWithin (B := .standard) w (.op (.const ⟨8, by omega⟩ 0)) q4 q5 1 :=
    ExecWithin.const (fits_zero w)
  have eq6 : ExecWithin (B := .standard) w (.op (.const ⟨9, by omega⟩ 0)) q5 q6 1 :=
    ExecWithin.const (fits_zero w)
  let S_out : Finset ℕ := (toFinUniform G').edges.image fun e ↦ listBaseCode N' (edgeSortedList e)
  let prefCodes (c : ℕ) : List ℕ := (List.range c).filter (· ∈ S_out)
  let prefWords (c : ℕ) : List ℕ := (prefCodes c).flatMap (decodeBaseList N' h)
  have hprefWords_len : ∀ c, (prefWords c).length = h * (prefCodes c).length := fun c ↦ by
    simp [prefWords, List.length_flatMap, length_decodeBaseList, List.map_const', Nat.mul_comm]
  have hprefCodes_le : ∀ c ≤ N' ^ h, (prefCodes c).length ≤ N' ^ h := fun c hc ↦
    (List.length_filter_le _ _).trans (by simp [hc])
  let P2 (c : ℕ) (y : Data R) : Prop :=
    c ≤ N' ^ h ∧
    y.regs ⟨0, by omega⟩ = N ∧ y.regs ⟨2, by omega⟩ = baseTbl ∧
    y.regs ⟨4, by omega⟩ = N' ∧ y.regs ⟨5, by omega⟩ = N' ^ h ∧
    y.regs ⟨6, by omega⟩ = outBase ∧
    y.regs ⟨7, by omega⟩ = outBase + 3 + (prefWords c).length ∧
    y.regs ⟨8, by omega⟩ = (prefCodes c).length ∧
    y.regs ⟨9, by omega⟩ = c ∧ y.regs ⟨10, by omega⟩ = 1 ∧ y.regs ⟨11, by omega⟩ = 0 ∧
    (∀ a < outBase, y.mem a = q0.mem a) ∧
    y.mem (outBase + 1) = N' ∧
    (∀ (idx : ℕ) (hidx : idx < (prefWords c).length),
      y.mem (outBase + 3 + idx) = (prefWords c)[idx]'hidx) ∧
    ∀ a ≥ outBase + 3 + (prefWords c).length, y.mem a = 0
  have hP2_init : P2 0 q6 := by
    have hp0_c : prefCodes 0 = [] := rfl
    have hp0_w : prefWords 0 = [] := rfl
    refine ⟨Nat.zero_le _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun a ha ↦ ?_, ?_, fun _ hi ↦ by simp [hp0_w] at hi, fun a ha ↦ ?_⟩
    · simp [q6, q5, q4, q3, q2, q1]; simpa using hq0_0
    · simp [q6, q5, q4, q3, q2, q1, hq0_2]
    · simp [q6, q5, q4, q3, q2, q1, hq0_4]
    · simp [q6, q5, q4, q3, q2, q1, hq0_5]
    · simp [q6, q5, q4, q3, q2, q1, hq0_6]
    · simp [q6, q5, q4, hp0_w]
    · simp [q6, q5, hp0_c]
    · simp [q6]
    · simp [q6, q5, q4, q3, q2, q1, hq0_10]
    · simp [q6, q5, q4, q3, q2, q1, hq0_11]
    · simp only [q6, q5, q4, q3, q2, q1, Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne (by omega)]
    · simp [q6, q5, q4, q3, q2, q1]
    · simp only [hp0_w, List.length_nil, Nat.add_zero] at ha
      simp only [q6, q5, q4, q3, q2, q1, Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne (by omega)]
      exact hq0_zero a (by omega)
  have hP2_step : ∀ y : Data R, P2 (y.regs ⟨9, by omega⟩) y → y.regs ⟨9, by omega⟩ < N' ^ h →
      ∃ z : Data R, ExecWithin w (regularizePhase2BodyCode h k hh) y z T_p2Body ∧
        P2 (y.regs ⟨9, by omega⟩ + 1) z ∧ z.regs ⟨9, by omega⟩ = y.regs ⟨9, by omega⟩ + 1 :=
    fun y hy hc_lt ↦ exec_regularizePhase2Step hh hhk hN G q0 hq0_adj hfit y hy hc_lt
  have hq6_9 : q6.regs ⟨9, by omega⟩ = 0 := by simp [q6]
  obtain ⟨rF, erF, hrF_P2, _⟩ := ExecWithin.loop_count P2
    (fun y hy ↦ hy.2.2.2.2.1) hP2_step
    (by rw [hq6_9]; exact Nat.zero_le _) (hq6_9.symm ▸ hP2_init)
  obtain ⟨_, _, _, _, _, hrF_6, hrF_7, hrF_8, _, _, _, _, hrF_m1, hrF_words, hrF_zero⟩ := hrF_P2
  let m_out := (prefCodes (N' ^ h)).length
  have hm_out_le : m_out ≤ N' ^ h := hprefCodes_le (N' ^ h) le_rfl
  have hpref_eq_sort : prefCodes (N' ^ h) = S_out.sort (· ≤ ·) :=
    (sort_le_eq_filter_range S_out fun x hx ↦ by
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hx
      have hlen_e : (edgeSortedList e').length = h :=
        (length_edgeSortedList e').trans ((toFinUniform G').edge_card e' he')
      conv => rhs; rw [← hlen_e]
      refine listBaseCode_lt_pow hN' fun v hv ↦ ?_
      have hlt := mem_edgeSortedList_lt e' hv
      dsimp only [N', Cv]
      simpa only [Nat.mul_assoc, Nat.mul_comm B N] using hlt).symm
  have hm_out_eq_card : m_out = G'.edges.card := by
    dsimp only [m_out]
    rw [hpref_eq_sort, Finset.length_sort]
    dsimp only [S_out]
    have hN'_rw : N' = k * (N * B) := by dsimp only [N', Cv]; ring
    rw [hN'_rw, card_image_edgeCode (by omega) (k * (N * B)) (toFinUniform G'),
      card_edges_toFinUniform]
  have hfh : Fits w h := hbd h (hh_le_bnd.trans hlin_h2_le)
  obtain ⟨y, eFin, hy_6, hy_19, hy_m0, hy_m2, hy_mem_other⟩ :
      ∃ y : Data R,
        ExecWithin w
          (.seq (.op (.const ⟨17, by omega⟩ 2)) <|
           .seq (.op (.bin .add ⟨18, by omega⟩ ⟨6, by omega⟩ ⟨17, by omega⟩)) <|
           .seq (.op (.store ⟨18, by omega⟩ ⟨8, by omega⟩)) <|
           .seq (.op (.const ⟨17, by omega⟩ h)) <|
           .seq (.op (.bin .mul ⟨17, by omega⟩ ⟨17, by omega⟩ ⟨8, by omega⟩)) <|
           .seq (.op (.const ⟨18, by omega⟩ 2)) <|
           .seq (.op (.bin .add ⟨17, by omega⟩ ⟨18, by omega⟩ ⟨17, by omega⟩)) <|
           .seq (.op (.store ⟨6, by omega⟩ ⟨17, by omega⟩)) <|
           .op (.bin .add ⟨19, by omega⟩ ⟨7, by omega⟩ ⟨18, by omega⟩)) rF y 9 ∧
        y.regs ⟨6, by omega⟩ = outBase ∧
        y.regs ⟨19, by omega⟩ = outBase + 3 + (prefWords (N' ^ h)).length + 2 ∧
        y.mem outBase = 2 + h * m_out ∧
        y.mem (outBase + 2) = m_out ∧
        ∀ a, a ≠ outBase → a ≠ outBase + 2 → y.mem a = rF.mem a := by
    let f1 := rF.set ⟨17, by omega⟩ 2
    let f2 := f1.set ⟨18, by omega⟩ (outBase + 2)
    let f3 := f2.write (outBase + 2) m_out
    let f4 := f3.set ⟨17, by omega⟩ h
    let f5 := f4.set ⟨17, by omega⟩ (h * m_out)
    let f6 := f5.set ⟨18, by omega⟩ 2
    let f7 := f6.set ⟨17, by omega⟩ (2 + h * m_out)
    let f8 := f7.write outBase (2 + h * m_out)
    let y := f8.set ⟨19, by omega⟩ (outBase + 3 + (prefWords (N' ^ h)).length + 2)
    have ef1 : ExecWithin (B := .standard) w (.op (.const ⟨17, by omega⟩ 2)) rF f1 1 :=
      ExecWithin.const hf2
    have ef2 : ExecWithin w (.op (.bin .add ⟨18, by omega⟩ ⟨6, by omega⟩ ⟨17, by omega⟩))
        f1 f2 1 :=
      exec_bin' .add _ _ _ f1 (outBase + 2) (by simp [f1, BinOp.eval, hrF_6])
        (hbd (outBase + 2) (by omega))
    have ef3 : ExecWithin (B := .standard) w (.op (.store ⟨18, by omega⟩ ⟨8, by omega⟩))
        f2 f3 1 :=
      exec_store' _ _ f2 (outBase + 2) m_out (by simp [f2]) (by simp [f2, f1, hrF_8, m_out])
    have ef4 : ExecWithin (B := .standard) w (.op (.const ⟨17, by omega⟩ h)) f3 f4 1 :=
      ExecWithin.const hfh
    have ef5 : ExecWithin w (.op (.bin .mul ⟨17, by omega⟩ ⟨17, by omega⟩ ⟨8, by omega⟩))
        f4 f5 1 :=
      exec_bin' .mul _ _ _ f4 (h * m_out)
        (by simp [f4, f3, f2, f1, BinOp.eval, hrF_8, m_out])
        (by have : h * m_out ≤ h * N' ^ h := Nat.mul_le_mul_left h hm_out_le
            exact hbd (h * m_out) (by omega))
    have ef6 : ExecWithin (B := .standard) w (.op (.const ⟨18, by omega⟩ 2)) f5 f6 1 :=
      ExecWithin.const hf2
    have ef7 : ExecWithin w (.op (.bin .add ⟨17, by omega⟩ ⟨18, by omega⟩ ⟨17, by omega⟩))
        f6 f7 1 :=
      exec_bin' .add _ _ _ f6 (2 + h * m_out) (by simp [f6, f5, BinOp.eval])
        (by have : h * m_out ≤ h * N' ^ h := Nat.mul_le_mul_left h hm_out_le
            exact hbd (2 + h * m_out) (by omega))
    have ef8 : ExecWithin (B := .standard) w (.op (.store ⟨6, by omega⟩ ⟨17, by omega⟩))
        f7 f8 1 :=
      exec_store' _ _ f7 outBase (2 + h * m_out)
        (by simp [f7, f6, f5, f4, f3, f2, f1, hrF_6]) (by simp [f7])
    have ef9 : ExecWithin w (.op (.bin .add ⟨19, by omega⟩ ⟨7, by omega⟩ ⟨18, by omega⟩))
        f8 y 1 :=
      exec_bin' .add _ _ _ f8 (outBase + 3 + (prefWords (N' ^ h)).length + 2)
        (by simp [f8, f7, f6, f5, f4, f3, f2, f1, BinOp.eval, hrF_7])
        (by have : (prefWords (N' ^ h)).length ≤ h * N' ^ h := by
              rw [hprefWords_len]; exact Nat.mul_le_mul_left h hm_out_le
            exact hbd (outBase + 3 + (prefWords (N' ^ h)).length + 2) (by omega))
    have hef := ef1.seq (ef2.seq (ef3.seq (ef4.seq (ef5.seq (ef6.seq (ef7.seq (ef8.seq ef9)))))))
    refine ⟨y, hef.mono (by omega),
      by simp [y, f8, f7, f6, f5, f4, f3, f2, f1, hrF_6],
      by simp [y],
      by simp [y, f8],
      by simp only [y, f8, f7, f6, f5, f4, f3, Data.set_mem, Data.write_mem];
         rw [Function.update_of_ne (by omega), Function.update_self],
      fun a ha0 ha2 ↦ by
        simp only [y, f8, f7, f6, f5, f4, f3, f2, f1, Data.set_mem, Data.write_mem]
        rw [Function.update_of_ne ha0, Function.update_of_ne ha2]⟩
  have eQ0 : ExecWithin w (regularizePhase2Code h k hh) q0 y
      (6 + (N' ^ h * (T_p2Body + 2) + 2) + 9) :=
    (eq1.seq (eq2.seq (eq3.seq (eq4.seq (eq5.seq (eq6.seq (erF.seq eFin))))))).mono
      (by rw [hq6_9, Nat.sub_zero]; omega)
  have hout_eq : out = N' :: m_out :: prefWords (N' ^ h) := by
    dsimp only [out]; rw [encodePartiteHypergraph_eq]
    have hN'_rw : k * (N * B) = N' := by dsimp only [N', Cv]; ring
    rw [encodeUniformHypergraph_congr_N hN'_rw, card_edges_toFinUniform, ← hm_out_eq_card]
    simp only [List.cons_append, List.nil_append]
    congr 2
    dsimp only [prefWords]
    rw [hpref_eq_sort]
  refine ⟨y, eQ0, ?_, ?_, ?_, ?_, fun a ha ↦ ?_⟩
  · rw [hy_6, hout_eq]
    refine outputList_eq_iff.mpr ⟨?_, fun idx ↦ ?_⟩
    · rw [hy_m0, List.length_cons, List.length_cons, hprefWords_len]
      dsimp only [m_out]; omega
    · change y.mem (outBase + 1 + idx.val) = (N' :: m_out :: prefWords (N' ^ h))[idx.val]
      rcases idx with ⟨i, hi⟩
      simp only [List.length_cons] at hi
      cases i with
      | zero =>
        rw [Nat.add_zero, List.getElem_cons_zero,
          hy_mem_other (outBase + 1) (by omega) (by omega)]
        exact hrF_m1
      | succ i =>
        cases i with
        | zero =>
          rw [show outBase + 1 + 1 = outBase + 2 from by omega,
            List.getElem_cons_succ, List.getElem_cons_zero]
          exact hy_m2
        | succ t =>
          have ht : t < (prefWords (N' ^ h)).length := by omega
          rw [show outBase + 1 + (t + 2) = outBase + 3 + t from by omega,
            List.getElem_cons_succ, List.getElem_cons_succ,
            hy_mem_other (outBase + 3 + t) (by omega) (by omega)]
          exact hrF_words t ht
  · rw [hy_6, hy_19, hout_eq]
    simp; omega
  · rw [hy_19, hprefWords_len]
    have hN'h_eq : N' ^ h = Cv ^ h * N ^ h := Nat.mul_pow Cv N h
    have hCv_pos : 1 ≤ Cv ^ h := Nat.one_le_pow h Cv hCv
    have hm_in_prod : h * m_in ≤ (h * Cv ^ h) * N ^ h := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left h
        (hm_in_le.trans (by simpa using Nat.mul_le_mul_right (N ^ h) hCv_pos))
    have hm_out_prod : h * m_out ≤ (h * Cv ^ h) * N ^ h := by
      rw [Nat.mul_assoc, ← hN'h_eq]; exact Nat.mul_le_mul_left h hm_out_le
    have hmul_rhs : (2 * (h * Cv ^ h) + 1) * N ^ h + 15 ≤
        (2 * h * Cv ^ h + 20) * (N ^ h + 1) := by
      rw [Nat.mul_assoc 2 h (Cv ^ h), Nat.mul_add, Nat.mul_one]
      have := Nat.mul_le_mul_right (N ^ h)
        (show 2 * (h * Cv ^ h) + 1 ≤ 2 * (h * Cv ^ h) + 20 from by omega)
      omega
    have hadd_lhs : (h * Cv ^ h) * N ^ h + (h * Cv ^ h) * N ^ h + N ^ h =
        (2 * (h * Cv ^ h) + 1) * N ^ h := by ring
    dsimp only [outBase, baseTbl, m_out, m_in] at *
    omega
  · rw [hy_19, hprefWords_len]
    have := Nat.mul_le_mul_left h hm_out_le
    dsimp only [m_out] at *
    omega
  · rw [hy_19] at ha
    rw [hy_mem_other a (by omega) (by omega)]
    exact hrF_zero a (by omega)

/-- Execution certificate for `regularizeCode h k hh` (`2 ≤ h < k`). -/
theorem exec_regularizeCode {h k N w : ℕ} (hh : 2 ≤ h) (hhk : h < k)
    (G : TauCeti.UniformHypergraph h (Fin N))
    (hfit : Fits w (4 * ((k * templateSize h k) * N + 4) ^ (h + 2))) :
    let B := templateSize h k
    let Cv := k * B
    let G' := regularizeHypergraph (k := k) hh G
    let out := encodePartiteHypergraph (N * B) G'
    let C_step := 250 + 30 * h + (2 * h + 5) * Nat.factorial h + 4 * Cv ^ h
    ∃ y : Data (20 + 2 * h),
      ExecWithin w (regularizeCode h k hh) (.init (encodeUniformHypergraph N G)) y
        (C_step * (Cv ^ h * N ^ h + 1)) ∧
      outputList y.mem (y.regs ⟨6, by omega⟩) = out ∧
      y.regs ⟨6, by omega⟩ + out.length + 1 ≤ y.regs ⟨19, by omega⟩ ∧
      y.regs ⟨19, by omega⟩ ≤ (2 * h * Cv ^ h + 20) * (N ^ h + 1) ∧
      y.regs ⟨19, by omega⟩ ≤ 4 * (Cv * N + 4) ^ (h + 2) ∧
      ∀ a, y.regs ⟨19, by omega⟩ ≤ a → y.mem a = 0 := by
  extract_lets B Cv G' out C_step
  by_cases hN0 : N = 0
  · subst hN0
    exact exec_regularizeCode_zero hh hhk G hfit
  · have hN : 0 < N := Nat.pos_of_ne_zero hN0
    have hB : 0 < B := templateSize_pos (by omega) k
    have hk_pos : 0 < k := by omega
    have hCv : 0 < Cv := Nat.mul_pos hk_pos hB
    let R := 20 + 2 * h
    let inp := encodeUniformHypergraph N G
    let m_in := G.edges.card
    have hinp_len : inp.length = 2 + h * m_in := length_encodeUniformHypergraph (by omega) N G
    have hm_in_le : m_in ≤ N ^ h := card_edges_le_pow G
    have hbd : ∀ v ≤ 4 * (Cv * N + 4) ^ (h + 2), Fits w v := fun _ hv ↦ hfit.of_le hv
    have hpow_pos : 1 ≤ (Cv * N + 4) ^ (h + 2) := Nat.one_le_pow _ _ (by omega)
    have hf1 : Fits w 1 := hbd 1 (by omega)
    have hf2 : Fits w 2 := hbd 2 (by omega)
    have hf4 : Fits w 4 := hbd 4 (by omega)
    let baseTbl := 6 + h * m_in
    let N' := Cv * N
    let outBase := baseTbl + N ^ h + 4
    have hmb : N ^ h ≤ (Cv * N + 4) ^ h ∧ N' ^ h ≤ (Cv * N + 4) ^ h ∧ h ≤ Cv * N + 4 ∧
        (Cv * N + 4) ^ h ≤ 4 * (Cv * N + 4) ^ (h + 2) ∧ Cv * N + 4 ≤ 4 * (Cv * N + 4) ^ (h + 2) ∧
        outBase ≤ 2 * (Cv * N + 4) ^ (h + 2) ∧
        outBase + 5 + h * N' ^ h ≤ 4 * (Cv * N + 4) ^ (h + 2) := regularize_mem_bounds hh hhk hN G
    obtain ⟨hNh_le_bnd, hN'h_le_bnd, _, hpow_h2_le, hlin_h2_le, houtBase_le, _⟩ := hmb
    let x0 : Data R := .init inp
    have hx0_m0 : x0.mem 0 = 2 + h * m_in := by simp [x0, Data.init_mem_zero, hinp_len]
    have hx0_m1 : x0.mem 1 = N := init_mem_encodeUniformHypergraph_one N G
    have hx0_m2 : x0.mem 2 = m_in := init_mem_encodeUniformHypergraph_two N G
    obtain ⟨s8, ePreWrap, hs8_0, hs8_1, hs8_2, hs8_10, hs8_11, hs8_mem⟩ :
        ∃ s8 : Data R,
          (∀ {cBr : Code .standard R} {y : Data R} {nB : ℕ},
            Exec w cBr s8 y nB →
            ExecWithin w
              (.seq (.op (.const ⟨10, by omega⟩ 1)) <|
               .seq (.op (.const ⟨11, by omega⟩ 0)) <|
               .seq (.op (.load ⟨2, by omega⟩ ⟨11, by omega⟩)) <|
               .seq (.op (.const ⟨17, by omega⟩ 4)) <|
               .seq (.op (.bin .add ⟨2, by omega⟩ ⟨2, by omega⟩ ⟨17, by omega⟩)) <|
               .seq (.op (.load ⟨0, by omega⟩ ⟨10, by omega⟩)) <|
               .seq (.op (.const ⟨17, by omega⟩ 2)) <|
               .seq (.op (.load ⟨1, by omega⟩ ⟨17, by omega⟩)) cBr) x0 y (8 + nB)) ∧
          s8.regs ⟨0, by omega⟩ = N ∧
          s8.regs ⟨1, by omega⟩ = m_in ∧
          s8.regs ⟨2, by omega⟩ = baseTbl ∧
          s8.regs ⟨10, by omega⟩ = 1 ∧
          s8.regs ⟨11, by omega⟩ = 0 ∧
          s8.mem = x0.mem := by
      let s1 := x0.set ⟨10, by omega⟩ 1
      let s2 := s1.set ⟨11, by omega⟩ 0
      let s3 := s2.set ⟨2, by omega⟩ (2 + h * m_in)
      let s4 := s3.set ⟨17, by omega⟩ 4
      let s5 := s4.set ⟨2, by omega⟩ baseTbl
      let s6 := s5.set ⟨0, by omega⟩ N
      let s7 := s6.set ⟨17, by omega⟩ 2
      let s8 := s7.set ⟨1, by omega⟩ m_in
      refine ⟨s8, fun hB ↦ ?_, by simp [s8, s7, s6], by simp [s8],
        by simp [s8, s7, s6, s5], by simp [s8, s7, s6, s5, s4, s3, s2, s1],
        by simp [s8, s7, s6, s5, s4, s3, s2], rfl⟩
      have e_1 : ExecWithin (B := .standard) w (.op (.const ⟨10, by omega⟩ 1)) x0 s1 1 :=
        ExecWithin.const hf1
      have e_2 : ExecWithin (B := .standard) w (.op (.const ⟨11, by omega⟩ 0)) s1 s2 1 :=
        ExecWithin.const (fits_zero w)
      have e_3 : ExecWithin (B := .standard) w (.op (.load ⟨2, by omega⟩ ⟨11, by omega⟩))
          s2 s3 1 :=
        exec_load' _ _ s2 (2 + h * m_in) (by simp [s2, s1, hx0_m0])
      have e_4 : ExecWithin (B := .standard) w (.op (.const ⟨17, by omega⟩ 4)) s3 s4 1 :=
        ExecWithin.const hf4
      have e_5 : ExecWithin w (.op (.bin .add ⟨2, by omega⟩ ⟨2, by omega⟩ ⟨17, by omega⟩))
          s4 s5 1 :=
        exec_bin' .add _ _ _ s4 baseTbl
          (by simp [s4, s3, BinOp.eval, baseTbl]; omega)
          (hbd baseTbl (by dsimp only [outBase] at houtBase_le; omega))
      have e_6 : ExecWithin (B := .standard) w (.op (.load ⟨0, by omega⟩ ⟨10, by omega⟩))
          s5 s6 1 :=
        exec_load' _ _ s5 N (by simp [s5, s4, s3, s2, s1, hx0_m1])
      have e_7 : ExecWithin (B := .standard) w (.op (.const ⟨17, by omega⟩ 2)) s6 s7 1 :=
        ExecWithin.const hf2
      have e_8 : ExecWithin (B := .standard) w (.op (.load ⟨1, by omega⟩ ⟨17, by omega⟩))
          s7 s8 1 :=
        exec_load' _ _ s7 m_in (by simp [s7, s6, s5, s4, s3, s2, s1, hx0_m2])
      have he8 := e_1.seq (e_2.seq (e_3.seq (e_4.seq (e_5.seq (e_6.seq (e_7.seq
        (e_8.seq ⟨_, le_rfl, hB⟩)))))))
      exact he8.mono (by omega)
    have hs8_zero : ∀ a ≥ baseTbl, s8.mem a = 0 := fun a ha ↦ by
      rw [hs8_mem]
      have ha_gt : inp.length ≤ a - 1 := by rw [hinp_len]; omega
      cases a with
      | zero => omega
      | succ a' =>
        change (Data.init inp : Data R).mem (a' + 1) = 0
        simp [Data.init_mem_succ, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega : inp.length ≤ a')]
    have hc_neg : ¬Cond.Holds (.eq ⟨0, by omega⟩ ⟨11, by omega⟩) s8 := by
      rw [Cond.holds_eq, hs8_0, hs8_11]; exact hN0
    -- Setup of `posBranch` (`s8` → `p8`):
    obtain ⟨p8, ep18, hp8_0, hp8_1, hp8_2, hp8_3, hp8_4, hp8_5, hp8_6, hp8_9, hp8_10, hp8_11,
        hp8_s8⟩ :
        ∃ p8 : Data R,
          (∀ {tail : Code .standard R} {z : Data R} {t : ℕ},
            ExecWithin w tail p8 z t →
            ExecWithin w
              (.seq (powRegCode ⟨3, by omega⟩ ⟨0, by omega⟩ h) <|
               .seq (.op (.const ⟨17, by omega⟩ Cv)) <|
               .seq (.op (.bin .mul ⟨4, by omega⟩ ⟨17, by omega⟩ ⟨0, by omega⟩)) <|
               .seq (powRegCode ⟨5, by omega⟩ ⟨4, by omega⟩ h) <|
               .seq (.op (.bin .add ⟨6, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩)) <|
               .seq (.op (.const ⟨17, by omega⟩ 4)) <|
               .seq (.op (.bin .add ⟨6, by omega⟩ ⟨6, by omega⟩ ⟨17, by omega⟩)) <|
               .seq (.op (.const ⟨9, by omega⟩ 0)) tail) s8 z
              ((2 * h + 2) + 1 + 1 + (2 * h + 2) + 1 + 1 + 1 + 1 + t)) ∧
          p8.regs ⟨0, by omega⟩ = N ∧
          p8.regs ⟨1, by omega⟩ = m_in ∧
          p8.regs ⟨2, by omega⟩ = baseTbl ∧
          p8.regs ⟨3, by omega⟩ = N ^ h ∧
          p8.regs ⟨4, by omega⟩ = N' ∧
          p8.regs ⟨5, by omega⟩ = N' ^ h ∧
          p8.regs ⟨6, by omega⟩ = outBase ∧
          p8.regs ⟨9, by omega⟩ = 0 ∧
          p8.regs ⟨10, by omega⟩ = 1 ∧
          p8.regs ⟨11, by omega⟩ = 0 ∧
          p8.mem = s8.mem := by
      obtain ⟨p1, ep1, hp1_mem, hp1_3, hp1_f⟩ :=
        exec_powRegCode (w := w) ⟨3, by omega⟩ ⟨0, by omega⟩ h s8 (fin_ne (by decide)) hf1
          (by rw [hs8_0]; exact hbd (N ^ h) (hNh_le_bnd.trans hpow_h2_le))
      rw [hs8_0] at hp1_3
      have hfCv : Fits w Cv := hbd Cv
        (((Nat.le_mul_of_pos_right Cv hN).trans (Nat.le_add_right _ 4)).trans hlin_h2_le)
      let p2 := p1.set ⟨17, by omega⟩ Cv
      have hp1_0 : p1.regs ⟨0, by omega⟩ = N :=
        (hp1_f ⟨0, by omega⟩ (fin_ne (by decide))).trans hs8_0
      let p3 := p2.set ⟨4, by omega⟩ N'
      have ep2_c : ExecWithin (B := .standard) w (.op (.const ⟨17, by omega⟩ Cv)) p1 p2 1 :=
        ExecWithin.const hfCv
      have ep3_m : ExecWithin w (.op (.bin .mul ⟨4, by omega⟩ ⟨17, by omega⟩ ⟨0, by omega⟩))
          p2 p3 1 :=
        exec_bin' .mul ⟨4, by omega⟩ ⟨17, by omega⟩ ⟨0, by omega⟩ p2 N'
          (by have h17 : p2.regs ⟨17, by omega⟩ = Cv := by simp [p2]
              have h0 : p2.regs ⟨0, by omega⟩ = N := by
                rw [Data.set_regs, Function.update_of_ne
                  (show (⟨0, by omega⟩ : Fin R) ≠ ⟨17, by omega⟩ from fin_ne (by decide))]
                exact hp1_0
              rw [BinOp.eval, h17, h0])
          (hbd N' ((by dsimp only [N']; omega : N' ≤ Cv * N + 4).trans hlin_h2_le))
      obtain ⟨p4, ep4, hp4_mem, hp4_5, hp4_f⟩ :=
        exec_powRegCode (w := w) ⟨5, by omega⟩ ⟨4, by omega⟩ h p3 (fin_ne (by decide)) hf1
          (by simp only [p3, Data.set_regs, Function.update_self]
              exact hbd (N' ^ h) (hN'h_le_bnd.trans hpow_h2_le))
      simp only [p3, Data.set_regs, Function.update_self] at hp4_5
      have hp4_0 : p4.regs ⟨0, by omega⟩ = N :=
        (hp4_f ⟨0, by omega⟩ (fin_ne (by decide))).trans (by simp [p3, p2]; simpa using hp1_0)
      have hp4_1 : p4.regs ⟨1, by omega⟩ = m_in :=
        (hp4_f ⟨1, by omega⟩ (fin_ne (by decide))).trans
          (by simp [p3, p2, hp1_f ⟨1, by omega⟩ (fin_ne (by decide)), hs8_1])
      have hp4_2 : p4.regs ⟨2, by omega⟩ = baseTbl :=
        (hp4_f ⟨2, by omega⟩ (fin_ne (by decide))).trans
          (by simp [p3, p2, hp1_f ⟨2, by omega⟩ (fin_ne (by decide)), hs8_2])
      have hp4_3 : p4.regs ⟨3, by omega⟩ = N ^ h :=
        (hp4_f ⟨3, by omega⟩ (fin_ne (by decide))).trans (by simp [p3, p2, hp1_3])
      have hp4_4 : p4.regs ⟨4, by omega⟩ = N' :=
        (hp4_f ⟨4, by omega⟩ (fin_ne (by decide))).trans (by simp [p3])
      have hp4_10 : p4.regs ⟨10, by omega⟩ = 1 :=
        (hp4_f ⟨10, by omega⟩ (fin_ne (by decide))).trans
          (by simp [p3, p2, hp1_f ⟨10, by omega⟩ (fin_ne (by decide)), hs8_10])
      have hp4_11 : p4.regs ⟨11, by omega⟩ = 0 :=
        (hp4_f ⟨11, by omega⟩ (fin_ne (by decide))).trans
          (by simp [p3, p2, hp1_f ⟨11, by omega⟩ (fin_ne (by decide)), hs8_11])
      let p5 := p4.set ⟨6, by omega⟩ (baseTbl + N ^ h)
      let p6 := p5.set ⟨17, by omega⟩ 4
      let p7 := p6.set ⟨6, by omega⟩ outBase
      let p8 := p7.set ⟨9, by omega⟩ 0
      have ep5_a : ExecWithin w (.op (.bin .add ⟨6, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩))
          p4 p5 1 :=
        exec_bin' .add _ _ _ p4 (baseTbl + N ^ h) (by simp [BinOp.eval, hp4_2, hp4_3])
          (hbd (baseTbl + N ^ h) (by dsimp only [outBase] at houtBase_le; omega))
      have ep6_c : ExecWithin (B := .standard) w (.op (.const ⟨17, by omega⟩ 4)) p5 p6 1 :=
        ExecWithin.const hf4
      have ep7_a : ExecWithin w (.op (.bin .add ⟨6, by omega⟩ ⟨6, by omega⟩ ⟨17, by omega⟩))
          p6 p7 1 :=
        exec_bin' .add _ _ _ p6 outBase (by simp [p6, p5, BinOp.eval, outBase])
          (hbd outBase (houtBase_le.trans (by omega)))
      have ep8_c : ExecWithin (B := .standard) w (.op (.const ⟨9, by omega⟩ 0)) p7 p8 1 :=
        ExecWithin.const (fits_zero w)
      refine ⟨p8, fun htail ↦ ?_,
        by simp [p8, p7, p6, p5]; simpa using hp4_0,
        by simp [p8, p7, p6, p5, hp4_1], by simp [p8, p7, p6, p5, hp4_2],
        by simp [p8, p7, p6, p5, hp4_3], by simp [p8, p7, p6, p5, hp4_4],
        by simp [p8, p7, p6, p5, hp4_5], by simp [p8, p7], by simp [p8],
        by simp [p8, p7, p6, p5, hp4_10], by simp [p8, p7, p6, p5, hp4_11],
        by simp [p8, p7, p6, p5, hp4_mem, p3, p2, hp1_mem]⟩
      have hp_seq := ep1.seq (ep2_c.seq (ep3_m.seq (ep4.seq (ep5_a.seq (ep6_c.seq
        (ep7_a.seq (ep8_c.seq htail)))))))
      exact hp_seq.mono (by omega)
    -- Phase 1 loop (`p8` → `q0`) via `exec_regularizePhase1Loop`:
    let T_p1Body := 5 + (3 * h + 1) + ((2 * h + 4) * Nat.factorial h + 1) + 1
    have hp8_mem : p8.mem = x0.mem := hp8_s8.trans hs8_mem
    obtain ⟨q0, eq0, hq0_0, hq0_2, hq0_4, hq0_5, hq0_6, hq0_10, hq0_11, hq0_out_p8, hq0_adj⟩ :=
      exec_regularizePhase1Loop hh hhk hN G p8
        hp8_0 hp8_1 hp8_2 hp8_3 hp8_4 hp8_5 hp8_6 hp8_9 hp8_10 hp8_11 hp8_mem
        (fun a ha ↦ by rw [hp8_s8]; exact hs8_zero a ha)
        hfit
    have hq0_zero : ∀ a ≥ outBase, q0.mem a = 0 := fun a ha ↦ by
      dsimp only [outBase, baseTbl, m_in] at ha
      rw [hq0_out_p8 a (by omega), hp8_s8]
      exact hs8_zero a (by dsimp only [baseTbl, m_in]; omega)
    let T_p2Body := 30 + 22 * h + 4 * Cv ^ h
    obtain ⟨y, ey_p2, hy_out, hy_len, hy_bnd1, hy_bnd2, hy_zero⟩ :=
      exec_regularizePhase2FromQ0 hh hhk hN G q0
        hq0_0 hq0_2 hq0_4 hq0_5 hq0_6 hq0_10 hq0_11 hq0_zero hq0_adj hfit
    obtain ⟨nPos, hnPos, hExecPos⟩ := ep18 (eq0.seq ey_p2)
    rw [hp8_9, Nat.sub_zero] at hnPos
    have htime_tot : 8 + (nPos + 2) ≤ C_step * (Cv ^ h * N ^ h + 1) := by
      have hN'h_eq : N' ^ h = Cv ^ h * N ^ h := Nat.mul_pow Cv N h
      have hN'h_eq2 : (k * templateSize h k * N) ^ h = Cv ^ h * N ^ h := by
        dsimp only [Cv, B]; exact Nat.mul_pow _ N h
      have hCv_pos : 1 ≤ Cv ^ h := Nat.one_le_pow h Cv hCv
      have hm_le_prod : m_in ≤ Cv ^ h * N ^ h :=
        hm_in_le.trans (by simpa using Nat.mul_le_mul_right (N ^ h) hCv_pos)
      rw [hN'h_eq2] at hnPos
      have hm_body := Nat.mul_le_mul_right (T_p1Body + 2) hm_le_prod
      have hsum_body : (Cv ^ h * N ^ h) * (T_p1Body + 2) + (Cv ^ h * N ^ h) * (T_p2Body + 2) ≤
          C_step * (Cv ^ h * N ^ h) := by
        rw [← Nat.mul_add, Nat.mul_comm]
        refine Nat.mul_le_mul_right (Cv ^ h * N ^ h) ?_
        have hfac : (2 * h + 4) * h.factorial ≤ (2 * h + 5) * h.factorial :=
          Nat.mul_le_mul_right _ (by omega)
        dsimp only [T_p1Body, T_p2Body, C_step]; omega
      have hconst_le : 8 + (2 * h + 2 + (2 * h + 2) + 27) ≤ C_step := by
        dsimp only [C_step]; omega
      rw [Nat.mul_add, Nat.mul_one]
      dsimp only [T_p1Body, T_p2Body, C_step, m_in, Cv, B] at hnPos hm_body hsum_body hconst_le ⊢
      omega
    exact ⟨y, (ePreWrap (.branch_neg hc_neg hExecPos)).mono htime_tot,
      hy_out, hy_len, hy_bnd1, hy_bnd2, hy_zero⟩

end Papers.arxiv_2505_17314

end
