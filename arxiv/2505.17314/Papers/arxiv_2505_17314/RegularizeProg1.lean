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


public import Papers.arxiv_2505_17314.RegularizeHelpers

import CslibFrontier.Computability.WordRAM.CountingLoop
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase-1 Adjacency-Table Construction for `regularizeCode`

Factors out the Phase-1 permutation-table loop (`exec_regularizePhase1Loop`) of `regularizeCode`,
together with the single-instruction execution helpers (`reg_exec_load`, `reg_exec_bin`,
`reg_exec_copy`, `reg_exec_store`) reused by the downstream emitters, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_17314

open Cslib Cslib.WordRAM Finset PaperLib

/-- Inequality between `Fin n` values from inequality of underlying naturals. -/
lemma reg_fin_ne {n a b : ℕ} {ha : a < n} {hb : b < n} (h : a ≠ b) :
    (⟨a, ha⟩ : Fin n) ≠ ⟨b, hb⟩ :=
  fun e ↦ h (congrArg Fin.val e)

/-- Single-step `ExecWithin` helper for `Op.load`. -/
lemma reg_exec_load {R w : ℕ} (d a : Fin R) (x : Data R) (v : ℕ)
    (hv : x.mem (x.regs a) = v) :
    ExecWithin (B := .standard) w (.op (.load d a)) x (x.set d v) 1 := by
  rw [← hv]; exact ExecWithin.load

/-- Single-step `ExecWithin` helper for `Op.bin`. -/
lemma reg_exec_bin {R w : ℕ} (f : BinOp) (d i j : Fin R) (x : Data R) (v : ℕ)
    (hv : f.eval (x.regs i) (x.regs j) = v) (hfit : Fits w v) :
    ExecWithin w (.op (.bin f d i j)) x (x.set d v) 1 := by
  rw [← hv]; exact ExecWithin.bin (hv ▸ hfit)

/-- Single-step `ExecWithin` helper for `Op.copy`. -/
lemma reg_exec_copy {R w : ℕ} (d s : Fin R) (x : Data R) (v : ℕ)
    (hv : x.regs s = v) :
    ExecWithin (B := .standard) w (.op (.copy d s)) x (x.set d v) 1 := by
  rw [← hv]; exact ExecWithin.copy

/-- Single-step `ExecWithin` helper for `Op.store`. -/
lemma reg_exec_store {R w : ℕ} (a s : Fin R) (x : Data R) (addr v : ℕ)
    (ha : x.regs a = addr) (hv : x.regs s = v) :
    ExecWithin (B := .standard) w (.op (.store a s)) x (x.write addr v) 1 := by
  rw [← ha, ← hv]; exact ExecWithin.store

/-- Phase-1 loop execution certificate for `regularizeCode`, populating the `N^h`-entry symmetric
adjacency lookup table of `G` at `baseTbl = 6 + h * G.edges.card`. -/
theorem exec_regularizePhase1Loop {h k N w : ℕ} (hh : 2 ≤ h) (hhk : h < k) (hN : 0 < N)
    (G : TauCeti.UniformHypergraph h (Fin N))
    (p8 : Data (20 + 2 * h))
    (hp8_0 : p8.regs ⟨0, by omega⟩ = N)
    (hp8_1 : p8.regs ⟨1, by omega⟩ = G.edges.card)
    (hp8_2 : p8.regs ⟨2, by omega⟩ = 6 + h * G.edges.card)
    (hp8_3 : p8.regs ⟨3, by omega⟩ = N ^ h)
    (hp8_4 : p8.regs ⟨4, by omega⟩ = (k * templateSize h k) * N)
    (hp8_5 : p8.regs ⟨5, by omega⟩ = ((k * templateSize h k) * N) ^ h)
    (hp8_6 : p8.regs ⟨6, by omega⟩ = (6 + h * G.edges.card) + N ^ h + 4)
    (hp8_9 : p8.regs ⟨9, by omega⟩ = 0)
    (hp8_10 : p8.regs ⟨10, by omega⟩ = 1)
    (hp8_11 : p8.regs ⟨11, by omega⟩ = 0)
    (hp8_mem : p8.mem = (Data.init (encodeUniformHypergraph N G) : Data (20 + 2 * h)).mem)
    (hp8_zero : ∀ a ≥ 6 + h * G.edges.card, p8.mem a = 0)
    (hfit : Fits w (4 * ((k * templateSize h k) * N + 4) ^ (h + 2))) :
    let R := 20 + 2 * h
    let m_in := G.edges.card
    let baseTbl := 6 + h * m_in
    let N' := (k * templateSize h k) * N
    let outBase := baseTbl + N ^ h + 4
    let uDst (i : ℕ) : Fin R := ⟨20 + h + (if i < h then i else 0), by split_ifs <;> omega⟩
    let perms : List (Equiv.Perm (Fin h)) := (Finset.univ : Finset (Equiv.Perm (Fin h))).toList
    let T_p1Body := 5 + (3 * h + 1) + ((2 * h + 4) * Nat.factorial h + 1) + 1
    ∃ q0 : Data R,
      ExecWithin w
        (.loop (.lt ⟨9, by omega⟩ ⟨1, by omega⟩)
          (.seq (.op (.const ⟨17, by omega⟩ h)) <|
           .seq (.op (.bin .mul ⟨17, by omega⟩ ⟨9, by omega⟩ ⟨17, by omega⟩)) <|
           .seq (.op (.const ⟨18, by omega⟩ 3)) <|
           .seq (.op (.bin .add ⟨17, by omega⟩ ⟨17, by omega⟩ ⟨18, by omega⟩)) <|
           .seq (loadPrefixCode ⟨17, by omega⟩ ⟨18, by omega⟩ uDst h) <|
           .seq (markAllPermsCode h perms) <|
           .op (.bin .add ⟨9, by omega⟩ ⟨9, by omega⟩ ⟨10, by omega⟩)))
        p8 q0 ((m_in - p8.regs ⟨9, by omega⟩) * (T_p1Body + 2) + 2) ∧
      q0.regs ⟨0, by omega⟩ = N ∧
      q0.regs ⟨2, by omega⟩ = baseTbl ∧
      q0.regs ⟨4, by omega⟩ = N' ∧
      q0.regs ⟨5, by omega⟩ = N' ^ h ∧
      q0.regs ⟨6, by omega⟩ = outBase ∧
      q0.regs ⟨10, by omega⟩ = 1 ∧
      q0.regs ⟨11, by omega⟩ = 0 ∧
      (∀ a, ¬(baseTbl ≤ a ∧ a < baseTbl + N ^ h) → q0.mem a = p8.mem a) ∧
      ∀ u : Fin h → Fin N,
        q0.mem (baseTbl + listBaseCode N (List.ofFn fun r : Fin h ↦ (u r).val)) =
          if (Finset.univ.image u) ∈ G.edges then 1 else 0 := by
  intro R m_in baseTbl N' outBase uDst_out perms_out T_p1Body_out
  let B := templateSize h k
  let Cv := k * B
  have hk_pos : 0 < k := by omega
  have hB : 0 < B := templateSize_pos (by omega) k
  have hCv : 0 < Cv := Nat.mul_pos hk_pos hB
  let inp := encodeUniformHypergraph N G
  let x0 : Data R := .init inp
  have hbd : ∀ v ≤ 4 * (Cv * N + 4) ^ (h + 2), Fits w v := fun _ hv ↦ hfit.of_le hv
  have hpow_pos : 1 ≤ (Cv * N + 4) ^ (h + 2) := Nat.one_le_pow _ _ (by omega)
  have hf3 : Fits w 3 := hbd 3 (by omega)
  have hNh_le_bnd : N ^ h ≤ (Cv * N + 4) ^ h :=
    Nat.pow_le_pow_left ((Nat.le_mul_of_pos_left N hCv).trans (Nat.le_add_right _ 4)) h
  have hh_le_bnd : h ≤ Cv * N + 4 := by
    have : k ≤ Cv := Nat.le_mul_of_pos_right k hB
    have : Cv ≤ Cv * N := Nat.le_mul_of_pos_right Cv hN
    omega
  have hlin_h2_le : Cv * N + 4 ≤ 4 * (Cv * N + 4) ^ (h + 2) :=
    (Nat.le_self_pow (by omega : h + 2 ≠ 0) (Cv * N + 4)).trans (by omega)
  have houtBase_le : outBase ≤ 2 * (Cv * N + 4) ^ (h + 2) := by
    have hsq : 16 ≤ (Cv * N + 4) ^ 2 := by
      calc 16 = 4 ^ 2 := by decide
        _ ≤ (Cv * N + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h1 : N ^ h + 4 ≤ (Cv * N + 4) ^ (h + 2) := by
      calc N ^ h + 4 ≤ (Cv * N + 4) ^ h + 4 := Nat.add_le_add_right hNh_le_bnd 4
        _ ≤ 5 * (Cv * N + 4) ^ h := by
            have : 1 ≤ (Cv * N + 4) ^ h := Nat.one_le_pow _ _ (by omega)
            omega
        _ ≤ (Cv * N + 4) ^ 2 * (Cv * N + 4) ^ h :=
            Nat.mul_le_mul_right _ (by omega)
        _ = (Cv * N + 4) ^ (h + 2) := by ring
    have hm_in_le : m_in ≤ N ^ h := card_edges_le_pow G
    have hbt_le : baseTbl ≤ (Cv * N + 4) ^ (h + 2) := by
      have h1p : 1 ≤ (Cv * N + 4) ^ h := Nat.one_le_pow _ _ (by omega)
      have h6_plus : 6 + (Cv * N + 4) ≤ (Cv * N + 4) ^ 2 := by
        calc 6 + (Cv * N + 4) ≤ 3 * (Cv * N + 4) := by omega
          _ ≤ (Cv * N + 4) * (Cv * N + 4) := Nat.mul_le_mul_right _ (by omega)
          _ = (Cv * N + 4) ^ 2 := (sq _).symm
      calc baseTbl = 6 + h * m_in := rfl
        _ ≤ 6 + (Cv * N + 4) * (Cv * N + 4) ^ h :=
            Nat.add_le_add_left (Nat.mul_le_mul hh_le_bnd (hm_in_le.trans hNh_le_bnd)) 6
        _ ≤ 6 * (Cv * N + 4) ^ h + (Cv * N + 4) * (Cv * N + 4) ^ h :=
            Nat.add_le_add_right (by omega) _
        _ = (6 + (Cv * N + 4)) * (Cv * N + 4) ^ h := (Nat.add_mul _ _ _).symm
        _ ≤ (Cv * N + 4) ^ 2 * (Cv * N + 4) ^ h := Nat.mul_le_mul_right _ h6_plus
        _ = (Cv * N + 4) ^ (h + 2) := by ring
    dsimp only [outBase]; omega
  -- Phase 1 invariant and loop (`p8` → `q0`):
  let inCodes : List ℕ := (G.edges.image fun e ↦ listBaseCode N (edgeSortedList e)).sort (· ≤ ·)
  have hinCodes_len : inCodes.length = m_in := by
    simp [inCodes, card_image_edgeCode (by omega) N G, m_in]
  let perms : List (Equiv.Perm (Fin h)) := (Finset.univ : Finset (Equiv.Perm (Fin h))).toList
  have hperms_len : perms.length = Nat.factorial h := by
    simp [perms, Finset.length_toList, Fintype.card_perm, Fintype.card_fin]
  have hperms_mem : ∀ π : Equiv.Perm (Fin h), π ∈ perms := fun π ↦
    Finset.mem_toList.mpr (Finset.mem_univ π)
  let uDst (i : ℕ) : Fin R := ⟨20 + h + (if i < h then i else 0), by split_ifs <;> omega⟩
  let edgeDig (j : ℕ) (hj : j < m_in) (r : Fin h) : Fin N :=
    ⟨(decodeBaseList N h (inCodes[j]'(by rw [hinCodes_len]; exact hj)))[r.val]'(by
      rw [length_decodeBaseList]; exact r.isLt),
     mem_decodeBaseList_lt hN (List.getElem_mem _)⟩
  let P1 (j : ℕ) (y : Data R) : Prop :=
    j ≤ m_in ∧
    y.regs ⟨0, by omega⟩ = N ∧ y.regs ⟨1, by omega⟩ = m_in ∧ y.regs ⟨2, by omega⟩ = baseTbl ∧
    y.regs ⟨3, by omega⟩ = N ^ h ∧ y.regs ⟨4, by omega⟩ = N' ∧ y.regs ⟨5, by omega⟩ = N' ^ h ∧
    y.regs ⟨6, by omega⟩ = outBase ∧ y.regs ⟨9, by omega⟩ = j ∧ y.regs ⟨10, by omega⟩ = 1 ∧
    y.regs ⟨11, by omega⟩ = 0 ∧
    (∀ a, ¬(baseTbl ≤ a ∧ a < baseTbl + N ^ h) → y.mem a = x0.mem a) ∧
    ∀ g < N ^ h, y.mem (baseTbl + g) =
      if ∃ (i : ℕ) (_ : i < j) (hi_m : i < m_in), ∃ π : Equiv.Perm (Fin h),
        listBaseCode N (List.ofFn fun r : Fin h ↦ (edgeDig i hi_m (π r)).val) = g
      then 1 else 0
  have hP1_init : P1 0 p8 := by
    refine ⟨Nat.zero_le _, hp8_0, hp8_1, hp8_2, hp8_3, hp8_4, hp8_5, hp8_6, hp8_9, hp8_10, hp8_11,
      fun a _ ↦ by rw [hp8_mem], fun g _ ↦ ?_⟩
    rw [ite_eq_right (by rintro ⟨_, hi, _⟩; omega)]
    exact hp8_zero (baseTbl + g) (by dsimp only [baseTbl, m_in]; omega)
  let T_p1Body := 5 + (3 * h + 1) + ((2 * h + 4) * Nat.factorial h + 1) + 1
  have hP1_step : ∀ y : Data R, P1 (y.regs ⟨9, by omega⟩) y → y.regs ⟨9, by omega⟩ < m_in →
      ∃ z : Data R, ExecWithin w
        (.seq (.op (.const ⟨17, by omega⟩ h)) <|
         .seq (.op (.bin .mul ⟨17, by omega⟩ ⟨9, by omega⟩ ⟨17, by omega⟩)) <|
         .seq (.op (.const ⟨18, by omega⟩ 3)) <|
         .seq (.op (.bin .add ⟨17, by omega⟩ ⟨17, by omega⟩ ⟨18, by omega⟩)) <|
         .seq (loadPrefixCode ⟨17, by omega⟩ ⟨18, by omega⟩ uDst h) <|
         .seq (markAllPermsCode h perms) <|
         .op (.bin .add ⟨9, by omega⟩ ⟨9, by omega⟩ ⟨10, by omega⟩)) y z T_p1Body ∧
        P1 (y.regs ⟨9, by omega⟩ + 1) z ∧ z.regs ⟨9, by omega⟩ = y.regs ⟨9, by omega⟩ + 1 := by
    intro y hy hj
    set j := y.regs ⟨9, by omega⟩
    obtain ⟨_, hy0, hy1, hy2, hy3, hy4, hy5, hy6, _, hy10, hy11, hymem_out, hymem_in⟩ := hy
    have hfh : Fits w h := hbd h (hh_le_bnd.trans hlin_h2_le)
    let y1 := y.set ⟨17, by omega⟩ h
    let y2 := y1.set ⟨17, by omega⟩ (j * h)
    let y3 := y2.set ⟨18, by omega⟩ 3
    let y4 := y3.set ⟨17, by omega⟩ (j * h + 3)
    have ea1 : ExecWithin (B := .standard) w (.op (.const ⟨17, by omega⟩ h)) y y1 1 :=
      ExecWithin.const hfh
    have hjh_le : j * h + h ≤ h * m_in := by
      have h1 := Nat.mul_le_mul_left h (show j + 1 ≤ m_in from hj)
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm h j] at h1
      exact h1
    have hbt_le_max : baseTbl ≤ 4 * (Cv * N + 4) ^ (h + 2) := by
      dsimp only [outBase] at houtBase_le; omega
    have ea2 : ExecWithin w (.op (.bin .mul ⟨17, by omega⟩ ⟨9, by omega⟩ ⟨17, by omega⟩))
        y1 y2 1 :=
      reg_exec_bin .mul _ _ _ y1 (j * h) (by simp [y1, BinOp.eval, j])
        (hbd (j * h) (by dsimp only [baseTbl] at hbt_le_max; omega))
    have ea3 : ExecWithin (B := .standard) w (.op (.const ⟨18, by omega⟩ 3)) y2 y3 1 :=
      ExecWithin.const hf3
    have ea4 : ExecWithin w (.op (.bin .add ⟨17, by omega⟩ ⟨17, by omega⟩ ⟨18, by omega⟩))
        y3 y4 1 :=
      reg_exec_bin .add _ _ _ y3 (j * h + 3) (by simp [y3, y2, BinOp.eval])
        (hbd (j * h + 3) (by dsimp only [baseTbl] at hbt_le_max; omega))
    obtain ⟨y5, ey5, hy5_mem, hy5_u, hy5_f⟩ :=
      exec_loadPrefixCode (w := w) ⟨17, by omega⟩ ⟨18, by omega⟩ uDst h y4 (reg_fin_ne (by decide))
        (fun i _ ↦ by intro e; have := congrArg Fin.val e; dsimp [uDst] at this; omega)
        (fun i _ ↦ by intro e; have := congrArg Fin.val e; dsimp [uDst] at this; omega)
        (fun i hi j' hj' hEq ↦ by simpa [uDst, hi, hj'] using congrArg Fin.val hEq)
        (by simp only [y4, Data.set_regs, Function.update_self]
            exact hbd (j * h + 3 + h) (by dsimp only [baseTbl] at hbt_le_max; omega))
    have hy5_u_eq : ∀ r : Fin h, y5.regs ⟨20 + h + r.val, by omega⟩ = (edgeDig j hj r).val :=
      fun r ↦ by
        have hr_eq : uDst r.val = ⟨20 + h + r.val, by omega⟩ := Fin.ext (by simp [uDst, r.isLt])
        rw [← hr_eq, hy5_u r.val r.isLt]
        simp only [y4, y3, y2, y1, Data.set_regs, Function.update_self, Data.set_mem]
        have hlt_bt : j * h + 3 + r.val < baseTbl := by
          have := r.isLt; dsimp only [baseTbl]; omega
        rw [hymem_out _ (by omega)]
        dsimp only [x0]
        rw [show j * h + 3 + r.val = (2 + j * h + r.val) + 1 from by omega,
          Data.init_mem_succ, List.getD_eq_getElem?_getD]
        have hget := getElem?_flatMap_decodeBaseList (B := N) (h := h) inCodes j
          (by rw [hinCodes_len]; exact hj) r
        have hinp_eq : inp = [N, inCodes.length] ++ inCodes.flatMap (decodeBaseList N h) := by
          rw [hinCodes_len]; rfl
        rw [hinp_eq, hget]; rfl
    have hy5_0 : y5.regs ⟨0, by omega⟩ = N := by
      rw [hy5_f ⟨0, by omega⟩ (reg_fin_ne (by decide))
        (fun _ _ e ↦ by have := congrArg Fin.val e; dsimp [uDst] at this; omega)]
      simp [y4, y3, y2, y1]; simpa using hy0
    have hy5_2 : y5.regs ⟨2, by omega⟩ = baseTbl := by
      rw [hy5_f ⟨2, by omega⟩ (reg_fin_ne (by decide))
        (fun _ _ e ↦ by have := congrArg Fin.val e; dsimp [uDst] at this; omega)]
      simp [y4, y3, y2, y1, hy2]
    have hy5_10 : y5.regs ⟨10, by omega⟩ = 1 := by
      rw [hy5_f ⟨10, by omega⟩ (reg_fin_ne (by decide))
        (fun _ _ e ↦ by have := congrArg Fin.val e; dsimp [uDst] at this; omega)]
      simp [y4, y3, y2, y1, hy10]
    obtain ⟨y6, ey6, hy6_in, hy6_out, hy6_f⟩ :=
      exec_markAllPermsCode (w := w) (baseTbl := baseTbl) hh (edgeDig j hj) hN perms y5
        hy5_0 hy5_2 hy5_10 hy5_u_eq (hbd (baseTbl + N ^ h)
          (by dsimp only [outBase] at houtBase_le; omega))
    rw [hperms_len] at ey6
    have hy6_9 : y6.regs ⟨9, by omega⟩ = j := by
      rw [hy6_f ⟨9, by omega⟩ (reg_fin_ne (by decide)) (reg_fin_ne (by decide)),
        hy5_f ⟨9, by omega⟩ (reg_fin_ne (by decide))
          (fun _ _ e ↦ by have := congrArg Fin.val e; dsimp [uDst] at this; omega)]
      simp [y4, y3, y2, y1, j]
    have hy6_10 : y6.regs ⟨10, by omega⟩ = 1 :=
      (hy6_f ⟨10, by omega⟩ (reg_fin_ne (by decide)) (reg_fin_ne (by decide))).trans hy5_10
    let z := y6.set ⟨9, by omega⟩ (j + 1)
    have ez_inc : ExecWithin w (.op (.bin .add ⟨9, by omega⟩ ⟨9, by omega⟩ ⟨10, by omega⟩))
        y6 z 1 :=
      reg_exec_bin .add _ _ _ y6 (j + 1) (by simp [BinOp.eval, hy6_9, hy6_10])
        (hbd (j + 1) (by
          have : j + 1 ≤ h * m_in :=
            (Nat.succ_le_of_lt hj).trans (Nat.le_mul_of_pos_left m_in (by omega))
          dsimp only [baseTbl] at hbt_le_max; omega))
    have hreg_pres : ∀ r : Fin R, r ≠ ⟨9, by omega⟩ → r ≠ ⟨12, by omega⟩ →
        r ≠ ⟨17, by omega⟩ → r ≠ ⟨18, by omega⟩ → (∀ i < h, r ≠ uDst i) →
        z.regs r = y.regs r := fun r h9 h12 h17 h18 hu ↦ by
      simp only [z, Data.set_regs, Function.update_of_ne h9]
      rw [hy6_f r h12 h17, hy5_f r h18 hu]
      simp [y4, y3, y2, y1, Function.update_of_ne h17, Function.update_of_ne h18]
    have hnot_u : ∀ a < 20, ∀ (ha : a < R), ∀ i < h, (⟨a, ha⟩ : Fin R) ≠ uDst i :=
      fun _ _ _ _ _ e ↦ by have := congrArg Fin.val e; dsimp [uDst] at this; omega
    refine ⟨z,
      (ea1.seq (ea2.seq (ea3.seq (ea4.seq (ey5.seq (ey6.seq ez_inc)))))).mono
        (by dsimp only [T_p1Body]; omega),
      ⟨Nat.succ_le_of_lt hj,
        (hreg_pres _ (reg_fin_ne (by decide)) (reg_fin_ne (by decide)) (reg_fin_ne (by decide))
          (reg_fin_ne (by decide)) (hnot_u 0 (by decide) _)).trans hy0,
        (hreg_pres _ (reg_fin_ne (by decide)) (reg_fin_ne (by decide)) (reg_fin_ne (by decide))
          (reg_fin_ne (by decide)) (hnot_u 1 (by decide) _)).trans hy1,
        (hreg_pres _ (reg_fin_ne (by decide)) (reg_fin_ne (by decide)) (reg_fin_ne (by decide))
          (reg_fin_ne (by decide)) (hnot_u 2 (by decide) _)).trans hy2,
        (hreg_pres _ (reg_fin_ne (by decide)) (reg_fin_ne (by decide)) (reg_fin_ne (by decide))
          (reg_fin_ne (by decide)) (hnot_u 3 (by decide) _)).trans hy3,
        (hreg_pres _ (reg_fin_ne (by decide)) (reg_fin_ne (by decide)) (reg_fin_ne (by decide))
          (reg_fin_ne (by decide)) (hnot_u 4 (by decide) _)).trans hy4,
        (hreg_pres _ (reg_fin_ne (by decide)) (reg_fin_ne (by decide)) (reg_fin_ne (by decide))
          (reg_fin_ne (by decide)) (hnot_u 5 (by decide) _)).trans hy5,
        (hreg_pres _ (reg_fin_ne (by decide)) (reg_fin_ne (by decide)) (reg_fin_ne (by decide))
          (reg_fin_ne (by decide)) (hnot_u 6 (by decide) _)).trans hy6,
        by simp [z],
        (hreg_pres _ (reg_fin_ne (by decide)) (reg_fin_ne (by decide)) (reg_fin_ne (by decide))
          (reg_fin_ne (by decide)) (hnot_u 10 (by decide) _)).trans hy10,
        (hreg_pres _ (reg_fin_ne (by decide)) (reg_fin_ne (by decide)) (reg_fin_ne (by decide))
          (reg_fin_ne (by decide)) (hnot_u 11 (by decide) _)).trans hy11,
        fun a ha ↦ by
          simp only [z, Data.set_mem]; rw [hy6_out a ha, hy5_mem]
          simp [y4, y3, y2, y1, hymem_out a ha],
        fun g hg ↦ ?_⟩,
      by simp [z]⟩
    simp only [z, Data.set_mem]
    rw [hy6_in g hg, hy5_mem]
    simp only [y4, y3, y2, y1, Data.set_mem, hymem_in g hg]
    by_cases hcur : ∃ π ∈ perms,
        listBaseCode N (List.ofFn fun r : Fin h ↦ (edgeDig j hj (π r)).val) = g
    · have ⟨π, _, hEq⟩ := hcur
      have hex_next : ∃ (i : ℕ) (_ : i < j + 1) (hi_m : i < m_in), ∃ π' : Equiv.Perm (Fin h),
          listBaseCode N (List.ofFn fun r : Fin h ↦ (edgeDig i hi_m (π' r)).val) = g :=
        ⟨j, Nat.lt_succ_self j, hj, π, hEq⟩
      rw [ite_eq_left hcur, ite_eq_left hex_next]
    · rw [ite_eq_right hcur]
      by_cases hprev : ∃ (i : ℕ) (_ : i < j) (hi_m : i < m_in), ∃ π : Equiv.Perm (Fin h),
          listBaseCode N (List.ofFn fun r : Fin h ↦ (edgeDig i hi_m (π r)).val) = g
      · have ⟨i, hi, hi_m, π, hEq⟩ := hprev
        have hex_next : ∃ (i' : ℕ) (_ : i' < j + 1) (hi'_m : i' < m_in),
            ∃ π' : Equiv.Perm (Fin h),
              listBaseCode N (List.ofFn fun r : Fin h ↦ (edgeDig i' hi'_m (π' r)).val) = g :=
          ⟨i, Nat.lt_succ_of_lt hi, hi_m, π, hEq⟩
        rw [ite_eq_left hprev, ite_eq_left hex_next]
      · have hno_next : ¬(∃ (i' : ℕ) (_ : i' < j + 1) (hi'_m : i' < m_in),
            ∃ π' : Equiv.Perm (Fin h),
              listBaseCode N (List.ofFn fun r : Fin h ↦ (edgeDig i' hi'_m (π' r)).val) = g) := by
          rintro ⟨i', hi', hi'_m, π', hEq⟩
          by_cases hij : i' = j
          · subst hij; exact hcur ⟨π', hperms_mem π', hEq⟩
          · exact hprev ⟨i', by omega, hi'_m, π', hEq⟩
        rw [ite_eq_right hprev, ite_eq_right hno_next]
  have hp8_9 : p8.regs ⟨9, by omega⟩ = 0 := hP1_init.2.2.2.2.2.2.2.2.1
  obtain ⟨q0, eq0, hq0_P1, _⟩ := ExecWithin.loop_count P1
    (fun y hy ↦ hy.2.2.1) hP1_step
    (by rw [hp8_9]; exact Nat.zero_le _) (hp8_9.symm ▸ hP1_init)
  -- Key Phase-1 lookup characterization on `q0`:
  have hq0_adj : ∀ u : Fin h → Fin N,
      q0.mem (baseTbl + listBaseCode N (List.ofFn fun r : Fin h ↦ (u r).val)) =
        if (Finset.univ.image u) ∈ G.edges then 1 else 0 := fun u ↦ by
    let g := listBaseCode N (List.ofFn fun r : Fin h ↦ (u r).val)
    have hg_lt : g < N ^ h := by
      have hlen : (List.ofFn fun r : Fin h ↦ (u r).val).length = h := List.length_ofFn
      rw [← hlen]
      refine listBaseCode_lt_pow hN fun v hv ↦ ?_
      obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hv; exact (u r).isLt
    rw [hq0_P1.2.2.2.2.2.2.2.2.2.2.2.2 g hg_lt]
    by_cases hu_mem : (Finset.univ.image u) ∈ G.edges
    · rw [ite_eq_left hu_mem, ite_eq_left]
      let e := Finset.univ.image u
      have he_card : e.card = h := G.edge_card e hu_mem
      have hc_in : listBaseCode N (edgeSortedList e) ∈ inCodes := by
        simp only [inCodes, Finset.mem_sort, Finset.mem_image]
        exact ⟨e, hu_mem, rfl⟩
      obtain ⟨i, hi_len, hi_eq⟩ := List.mem_iff_getElem.mp hc_in
      have hi : i < m_in := by rwa [← hinCodes_len]
      have hdec_i : decodeBaseList N h (inCodes[i]'hi_len) = edgeSortedList e := by
        rw [hi_eq]
        have hlen_e : (edgeSortedList e).length = h := (length_edgeSortedList e).trans he_card
        conv_lhs => rw [← hlen_e]
        exact decodeBaseList_listBaseCode hN fun x hx ↦ mem_edgeSortedList_lt e hx
      have hdig_mem : ∀ r : Fin h, edgeDig i hi r ∈ e := fun r ↦ by
        have hval_mem : (edgeDig i hi r).val ∈ edgeSortedList e := by
          dsimp only [edgeDig]; simp [hdec_i]
        rw [mem_edgeSortedList] at hval_mem
        obtain ⟨v, hv, hv_eq⟩ := hval_mem
        exact (Fin.ext hv_eq.symm) ▸ hv
      let sSub : Fin h → e := fun r ↦ ⟨edgeDig i hi r, hdig_mem r⟩
      have hs_inj : Function.Injective sSub := fun r₁ r₂ hEq ↦ by
        by_contra hne
        have hpair_e : (decodeBaseList N h (inCodes[i]'hi_len)).Pairwise (· < ·) := by
          rw [hdec_i]; exact pairwise_lt_edgeSortedList e
        have hval_eq : (edgeDig i hi r₁).val = (edgeDig i hi r₂).val :=
          congrArg (fun x : e ↦ x.1.val) hEq
        rcases lt_trichotomy r₁.val r₂.val with hlt | hv | hgt
        · exact Nat.ne_of_lt (List.pairwise_iff_getElem.mp hpair_e r₁.val r₂.val
            (by rw [length_decodeBaseList]; exact r₁.isLt)
            (by rw [length_decodeBaseList]; exact r₂.isLt) hlt) hval_eq
        · exact hne (Fin.ext hv)
        · exact Nat.ne_of_lt (List.pairwise_iff_getElem.mp hpair_e r₂.val r₁.val
            (by rw [length_decodeBaseList]; exact r₂.isLt)
            (by rw [length_decodeBaseList]; exact r₁.isLt) hgt) hval_eq.symm
      have hcard_e : Fintype.card e = Fintype.card (Fin h) := by
        rw [Fintype.card_coe, he_card, Fintype.card_fin]
      let sEquiv : Fin h ≃ e :=
        Equiv.ofBijective sSub ((Fintype.bijective_iff_injective_and_card sSub).mpr
          ⟨hs_inj, hcard_e.symm⟩)
      let uSub : Fin h → e := fun r ↦ ⟨u r, Finset.mem_image_of_mem u (Finset.mem_univ r)⟩
      have hu_surj : Function.Surjective uSub := fun ⟨v, hv⟩ ↦ by
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hv
        exact ⟨r, rfl⟩
      let uEquiv : Fin h ≃ e :=
        Equiv.ofBijective uSub ((Fintype.bijective_iff_surjective_and_card uSub).mpr
          ⟨hu_surj, hcard_e.symm⟩)
      let π : Equiv.Perm (Fin h) := uEquiv.trans sEquiv.symm
      refine ⟨i, hi, hi, π, ?_⟩
      congr 1; refine List.ofFn_inj.mpr (funext fun r ↦ ?_)
      have hEq_e : sEquiv (π r) = uEquiv r := sEquiv.apply_symm_apply (uEquiv r)
      exact congrArg (fun x : e ↦ x.1.val) hEq_e
    · rw [ite_eq_right hu_mem, ite_eq_right]
      rintro ⟨i, _, hi, π, hEq⟩
      have hi_len : i < inCodes.length := by rwa [hinCodes_len]
      have hin_mem : inCodes[i]'hi_len ∈
          G.edges.image (fun e ↦ listBaseCode N (edgeSortedList e)) := by
        rw [← Finset.mem_sort (r := (· ≤ ·))]; exact List.getElem_mem _
      obtain ⟨e, heG, he_code⟩ := Finset.mem_image.mp hin_mem
      have he_card : e.card = h := G.edge_card e heG
      have hdec_i : decodeBaseList N h (inCodes[i]'hi_len) = edgeSortedList e := by
        rw [← he_code]
        have hlen_e : (edgeSortedList e).length = h := (length_edgeSortedList e).trans he_card
        conv_lhs => rw [← hlen_e]
        exact decodeBaseList_listBaseCode hN fun x hx ↦ mem_edgeSortedList_lt e hx
      have hlist_eq : (List.ofFn fun r : Fin h ↦ (edgeDig i hi (π r)).val) =
          (List.ofFn fun r : Fin h ↦ (u r).val) :=
        listBaseCode_inj hN (by simp) (fun v hv ↦ by
          obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hv; exact (edgeDig i hi (π r)).isLt)
          (fun v hv ↦ by obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hv; exact (u r).isLt) hEq
      have hu_eq_e : Finset.univ.image u = e := by
        ext v
        constructor
        · intro hv
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hv
          have hget := congrArg (fun L : List ℕ ↦ L[r.val]?) hlist_eq
          simp only [List.getElem?_ofFn, r.isLt, ↓reduceDIte, Option.some.injEq] at hget
          have hmem_sort : (u r).val ∈ edgeSortedList e := by
            rw [← hget]; dsimp only [edgeDig]; simp [hdec_i]
          rw [mem_edgeSortedList] at hmem_sort
          obtain ⟨v', hv', hv'_eq⟩ := hmem_sort
          exact (Fin.ext hv'_eq.symm) ▸ hv'
        · intro hv
          have hv_sort : v.val ∈ edgeSortedList e :=
            (mem_edgeSortedList e).mpr ⟨v, hv, rfl⟩
          rw [← hdec_i] at hv_sort
          obtain ⟨k_idx, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hv_sort
          rw [length_decodeBaseList] at hk_lt
          let r := π.symm ⟨k_idx, hk_lt⟩
          have hget := congrArg (fun L : List ℕ ↦ L[r.val]?) hlist_eq
          simp only [List.getElem?_ofFn, r.isLt, ↓reduceDIte, Option.some.injEq] at hget
          have hur_val : (u r).val = v.val := by
            rw [← hget]; dsimp only [edgeDig, r]; simp [hk_eq]
          exact (Fin.ext hur_val) ▸ Finset.mem_image_of_mem u (Finset.mem_univ r)
      exact hu_mem (hu_eq_e ▸ heG)
  obtain ⟨_, hq0_0, _, hq0_2, _, hq0_4, hq0_5, hq0_6, _, hq0_10, hq0_11, hq0_out, _⟩ := hq0_P1
  exact ⟨q0, eq0, hq0_0, hq0_2, hq0_4, hq0_5, hq0_6, hq0_10, hq0_11,
    fun a ha ↦ (hq0_out a ha).trans (congrFun hp8_mem.symm a), hq0_adj⟩

end Papers.arxiv_2505_17314

end
