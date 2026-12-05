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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Time Word-RAM Hypergraph Adjacency Table Loader (`adjTableLoadCode`)

Provides a reusable `O(|E(G)|)` deterministic `Cslib.WordRAM` routine `adjTableLoadCode h` (`2 ≤ h`)
that reads `encodeUniformHypergraph N G` (`0 < N`) and populates an `N ^ h`-entry lookup table at
`baseTbl = 6 + h * G.edges.card` supporting `O(1)` membership queries `{u_0, ..., u_{h-1}} ∈ E(G)`
via `adjTableQueryCode h`. Used by the Section 5 Dudek–Vassilevska Williams–Williams `4`-cycle
reduction and the Section 4.1 `maxCSP_k` hardness reductions.
-/

public section

namespace Papers.arxiv_2505_17314

open Cslib Cslib.WordRAM Finset PaperLib

private lemma fin_ne {n a b : ℕ} {ha : a < n} {hb : b < n} (h : a ≠ b) :
    (⟨a, ha⟩ : Fin n) ≠ ⟨b, hb⟩ :=
  fun e ↦ h (congrArg Fin.val e)

private lemma exec_load' {R w : ℕ} (d a : Fin R) (x : Data R) (v : ℕ)
    (hv : x.mem (x.regs a) = v) :
    ExecWithin (B := .standard) w (.op (.load d a)) x (x.set d v) 1 := by
  rw [← hv]; exact ExecWithin.load

private lemma exec_bin' {R w : ℕ} (f : BinOp) (d i j : Fin R) (x : Data R) (v : ℕ)
    (hv : f.eval (x.regs i) (x.regs j) = v) (hfit : Fits w v) :
    ExecWithin w (.op (.bin f d i j)) x (x.set d v) 1 := by
  rw [← hv]; exact ExecWithin.bin (hv ▸ hfit)

/-- Deterministic `O(m_in)` `Code .standard (20 + 2 * h)` routine loading
`encodeUniformHypergraph N G` into an `N ^ h`-word lookup table at `baseTbl = 6 + h * m_in`,
leaving `N` in `r0`, `m_in` in `r1`, `baseTbl` in `r2`, `N ^ h` in `r3`,
`outBase = baseTbl + N ^ h + 4` in `r6`, `1` in `r10`, and `0` in `r11`. -/
noncomputable def adjTableLoadCode (h : ℕ) : Code .standard (20 + 2 * h) :=
  let R := 20 + 2 * h
  let r0 : Fin R := ⟨0, by omega⟩
  let r1 : Fin R := ⟨1, by omega⟩
  let r2 : Fin R := ⟨2, by omega⟩
  let r3 : Fin R := ⟨3, by omega⟩
  let r6 : Fin R := ⟨6, by omega⟩
  let r9 : Fin R := ⟨9, by omega⟩
  let r10 : Fin R := ⟨10, by omega⟩
  let r11 : Fin R := ⟨11, by omega⟩
  let r17 : Fin R := ⟨17, by omega⟩
  let r18 : Fin R := ⟨18, by omega⟩
  let uDst (i : ℕ) : Fin R := ⟨if i < h then 20 + h + i else 0, by split_ifs <;> omega⟩
  let perms : List (Equiv.Perm (Fin h)) := (Finset.univ : Finset (Equiv.Perm (Fin h))).toList
  let setup : Code .standard R :=
    .seq (.op (.const r10 1)) <|
    .seq (.op (.const r11 0)) <|
    .seq (.op (.load r2 r11)) <|
    .seq (.op (.const r17 4)) <|
    .seq (.op (.bin .add r2 r2 r17)) <|
    .seq (.op (.load r0 r10)) <|
    .seq (.op (.const r17 2)) <|
    .seq (.op (.load r1 r17)) <|
    .seq (powRegCode r3 r0 h) <|
    .seq (.op (.bin .add r6 r2 r3)) <|
    .seq (.op (.const r17 4)) <|
    .seq (.op (.bin .add r6 r6 r17)) <|
    .op (.const r9 0)
  let body : Code .standard R :=
    .seq (.op (.const r17 h)) <|
    .seq (.op (.bin .mul r17 r9 r17)) <|
    .seq (.op (.const r18 3)) <|
    .seq (.op (.bin .add r17 r17 r18)) <|
    .seq (loadPrefixCode r17 r18 uDst h) <|
    .seq (markAllPermsCode h perms) <|
    .op (.bin .add r9 r9 r10)
  .seq setup (.loop (.lt r9 r1) body)

/-- `O(1)` lookup routine querying whether `{u_0, ..., u_{h-1}} ∈ E(G)` when `u_r` is stored in
register `20 + h + r` (`0 ≤ r < h`), storing `1` or `0` into register `16`. -/
def adjTableQueryCode (h : ℕ) : Code .standard (20 + 2 * h) :=
  let R := 20 + 2 * h
  let uSrc (i : ℕ) : Fin R := ⟨if i < h then 20 + h + i else 0, by split_ifs <;> omega⟩
  .seq (hornerTupleCode ⟨12, by omega⟩ ⟨0, by omega⟩ uSrc h) <|
  .seq (.op (.bin .add ⟨17, by omega⟩ ⟨2, by omega⟩ ⟨12, by omega⟩)) <|
  .op (.load ⟨16, by omega⟩ ⟨17, by omega⟩)

/-- Execution certificate for `adjTableLoadCode h` (`2 ≤ h`, `0 < N`). -/
theorem exec_adjTableLoadCode {h N w : ℕ} (hh : 2 ≤ h) (hN : 0 < N)
    (G : TauCeti.UniformHypergraph h (Fin N))
    (hfit : Fits w (6 + h + h * G.edges.card + N ^ h + 4)) :
    let R := 20 + 2 * h
    let m_in := G.edges.card
    let baseTbl := 6 + h * m_in
    let outBase := baseTbl + N ^ h + 4
    let T_step := 12 + 3 * h + (2 * h + 4) * Nat.factorial h
    ∃ q : Data R,
      ExecWithin w (adjTableLoadCode h) (.init (encodeUniformHypergraph N G)) q
        (T_step * (m_in + 1) + h + 20) ∧
      q.regs ⟨0, by omega⟩ = N ∧
      q.regs ⟨1, by omega⟩ = m_in ∧
      q.regs ⟨2, by omega⟩ = baseTbl ∧
      q.regs ⟨3, by omega⟩ = N ^ h ∧
      q.regs ⟨6, by omega⟩ = outBase ∧
      q.regs ⟨10, by omega⟩ = 1 ∧
      q.regs ⟨11, by omega⟩ = 0 ∧
      (∀ a, baseTbl + N ^ h ≤ a → q.mem a = 0) ∧
      ∀ u : Fin h → Fin N,
        q.mem (baseTbl + listBaseCode N (List.ofFn fun r : Fin h ↦ (u r).val)) =
          if (Finset.univ.image u) ∈ G.edges then 1 else 0 := by
  intro R m_in baseTbl outBase T_step
  let inp := encodeUniformHypergraph N G
  have hinp_len : inp.length = 2 + h * m_in := length_encodeUniformHypergraph (by omega) N G
  have hbd : ∀ v ≤ 6 + h + h * m_in + N ^ h + 4, Fits w v := fun _ hv ↦ hfit.of_le hv
  have hf1 : Fits w 1 := hbd 1 (by omega)
  have hf2 : Fits w 2 := hbd 2 (by omega)
  have hf3 : Fits w 3 := hbd 3 (by omega)
  have hf4 : Fits w 4 := hbd 4 (by omega)
  have hfh : Fits w h := hbd h (by omega)
  obtain ⟨x0, hx0_eq, hx0_m0, hx0_m1, hx0_m2, hx0_zero, hx0_inp⟩ :
      ∃ x0 : Data R, x0 = .init inp ∧
        x0.mem 0 = 2 + h * m_in ∧ x0.mem 1 = N ∧ x0.mem 2 = m_in ∧
        (∀ a ≥ baseTbl, x0.mem a = 0) ∧
        (∀ a, x0.mem a = (Data.init inp : Data R).mem a) := by
    refine ⟨.init inp, rfl, by simp [Data.init_mem_zero, hinp_len],
      init_mem_encodeUniformHypergraph_one N G,
      init_mem_encodeUniformHypergraph_two N G,
      fun a ha ↦ ?_, fun _ ↦ rfl⟩
    cases a with
    | zero => dsimp only [baseTbl] at ha; omega
    | succ a' =>
      simp [Data.init_mem_succ, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by rw [hinp_len]; dsimp only [baseTbl] at ha; omega : inp.length ≤
          a')]
  rw [← hx0_eq]
  obtain ⟨p8, eSetup, hp8_0, hp8_1, hp8_2, hp8_3, hp8_6, hp8_9, hp8_10, hp8_11, hp8_mem⟩ :
      ∃ p8 : Data R,
        ExecWithin w
          (.seq (.op (.const ⟨10, by omega⟩ 1)) <|
           .seq (.op (.const ⟨11, by omega⟩ 0)) <|
           .seq (.op (.load ⟨2, by omega⟩ ⟨11, by omega⟩)) <|
           .seq (.op (.const ⟨17, by omega⟩ 4)) <|
           .seq (.op (.bin .add ⟨2, by omega⟩ ⟨2, by omega⟩ ⟨17, by omega⟩)) <|
           .seq (.op (.load ⟨0, by omega⟩ ⟨10, by omega⟩)) <|
           .seq (.op (.const ⟨17, by omega⟩ 2)) <|
           .seq (.op (.load ⟨1, by omega⟩ ⟨17, by omega⟩)) <|
           .seq (powRegCode ⟨3, by omega⟩ ⟨0, by omega⟩ h) <|
           .seq (.op (.bin .add ⟨6, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩)) <|
           .seq (.op (.const ⟨17, by omega⟩ 4)) <|
           .seq (.op (.bin .add ⟨6, by omega⟩ ⟨6, by omega⟩ ⟨17, by omega⟩)) <|
           .op (.const ⟨9, by omega⟩ 0)) x0 p8 (h + 16) ∧
        p8.regs ⟨0, by omega⟩ = N ∧ p8.regs ⟨1, by omega⟩ = m_in ∧
        p8.regs ⟨2, by omega⟩ = baseTbl ∧ p8.regs ⟨3, by omega⟩ = N ^ h ∧
        p8.regs ⟨6, by omega⟩ = outBase ∧ p8.regs ⟨9, by omega⟩ = 0 ∧
        p8.regs ⟨10, by omega⟩ = 1 ∧ p8.regs ⟨11, by omega⟩ = 0 ∧ p8.mem = x0.mem := by
    let s1 := x0.set ⟨10, by omega⟩ 1
    let s2 := s1.set ⟨11, by omega⟩ 0
    let s3 := s2.set ⟨2, by omega⟩ (2 + h * m_in)
    let s4 := s3.set ⟨17, by omega⟩ 4
    let s5 := s4.set ⟨2, by omega⟩ baseTbl
    let s6 := s5.set ⟨0, by omega⟩ N
    let s7 := s6.set ⟨17, by omega⟩ 2
    let s8 := s7.set ⟨1, by omega⟩ m_in
    have e_1 : ExecWithin (B := .standard) w (.op (.const ⟨10, by omega⟩ 1)) x0 s1 1 :=
      ExecWithin.const hf1
    have e_2 : ExecWithin (B := .standard) w (.op (.const ⟨11, by omega⟩ 0)) s1 s2 1 :=
      ExecWithin.const (fits_zero w)
    have e_3 : ExecWithin (B := .standard) w (.op (.load ⟨2, by omega⟩ ⟨11, by omega⟩)) s2 s3 1 :=
      exec_load' _ _ s2 (2 + h * m_in) (by simp [s2, s1, hx0_m0])
    have e_4 : ExecWithin (B := .standard) w (.op (.const ⟨17, by omega⟩ 4)) s3 s4 1 :=
      ExecWithin.const hf4
    have e_5 : ExecWithin w (.op (.bin .add ⟨2, by omega⟩ ⟨2, by omega⟩ ⟨17, by omega⟩)) s4 s5 1 :=
      exec_bin' .add _ _ _ s4 baseTbl
        (by simp [s4, s3, BinOp.eval, baseTbl]; omega)
        (hbd baseTbl (by dsimp [baseTbl]; omega))
    have e_6 : ExecWithin (B := .standard) w (.op (.load ⟨0, by omega⟩ ⟨10, by omega⟩)) s5 s6 1 :=
      exec_load' _ _ s5 N (by simp [s5, s4, s3, s2, s1, hx0_m1])
    have e_7 : ExecWithin (B := .standard) w (.op (.const ⟨17, by omega⟩ 2)) s6 s7 1 :=
      ExecWithin.const hf2
    have e_8 : ExecWithin (B := .standard) w (.op (.load ⟨1, by omega⟩ ⟨17, by omega⟩)) s7 s8 1 :=
      exec_load' _ _ s7 m_in (by simp [s7, s6, s5, s4, s3, s2, s1, hx0_m2])
    have hs8_0 : s8.regs ⟨0, by omega⟩ = N := by simp [s8, s7, s6]
    obtain ⟨p1, ep1, hp1_mem, hp1_3, hp1_f⟩ :=
      exec_powRegCode (w := w) ⟨3, by omega⟩ ⟨0, by omega⟩ h s8 (fin_ne (by decide)) hf1
        (by rw [hs8_0]; exact hbd _ (by omega))
    rw [hs8_0] at hp1_3
    have hp1_0 : p1.regs ⟨0, by omega⟩ = N :=
      (hp1_f ⟨0, by omega⟩ (fin_ne (by decide))).trans hs8_0
    have hp1_1 : p1.regs ⟨1, by omega⟩ = m_in :=
      (hp1_f ⟨1, by omega⟩ (fin_ne (by decide))).trans (by simp [s8])
    have hp1_2 : p1.regs ⟨2, by omega⟩ = baseTbl :=
      (hp1_f ⟨2, by omega⟩ (fin_ne (by decide))).trans (by simp [s8, s7, s6, s5])
    have hp1_10 : p1.regs ⟨10, by omega⟩ = 1 :=
      (hp1_f ⟨10, by omega⟩ (fin_ne (by decide))).trans
        (by simp [s8, s7, s6, s5, s4, s3, s2, s1])
    have hp1_11 : p1.regs ⟨11, by omega⟩ = 0 :=
      (hp1_f ⟨11, by omega⟩ (fin_ne (by decide))).trans
        (by simp [s8, s7, s6, s5, s4, s3, s2])
    let p5 := p1.set ⟨6, by omega⟩ (baseTbl + N ^ h)
    let p6 := p5.set ⟨17, by omega⟩ 4
    let p7 := p6.set ⟨6, by omega⟩ outBase
    let p8 := p7.set ⟨9, by omega⟩ 0
    have e_a : ExecWithin w (.op (.bin .add ⟨6, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩)) p1 p5 1 :=
      exec_bin' .add _ _ _ p1 (baseTbl + N ^ h) (by simp [BinOp.eval, hp1_2, hp1_3])
        (hbd (baseTbl + N ^ h) (by dsimp [baseTbl]; omega))
    have e_b : ExecWithin (B := .standard) w (.op (.const ⟨17, by omega⟩ 4)) p5 p6 1 :=
      ExecWithin.const hf4
    have e_c : ExecWithin w (.op (.bin .add ⟨6, by omega⟩ ⟨6, by omega⟩ ⟨17, by omega⟩)) p6 p7 1 :=
      exec_bin' .add _ _ _ p6 outBase (by simp [p6, p5, BinOp.eval, outBase])
        (hbd outBase (by dsimp [outBase, baseTbl]; omega))
    have e_d : ExecWithin (B := .standard) w (.op (.const ⟨9, by omega⟩ 0)) p7 p8 1 :=
      ExecWithin.const (fits_zero w)
    have eAll := e_1.seq (e_2.seq (e_3.seq (e_4.seq (e_5.seq (e_6.seq (e_7.seq (e_8.seq
      (ep1.seq (e_a.seq (e_b.seq (e_c.seq e_d)))))))))))
    refine ⟨p8, eAll.mono (by omega),
      by simp [p8, p7, p6, p5]; simpa using hp1_0,
      by simp [p8, p7, p6, p5, hp1_1],
      by simp [p8, p7, p6, p5, hp1_2],
      by simp [p8, p7, p6, p5, hp1_3],
      by simp [p8, p7],
      by simp [p8],
      by simp [p8, p7, p6, p5, hp1_10],
      by simp [p8, p7, p6, p5, hp1_11],
      by simp [p8, p7, p6, p5, hp1_mem, s8, s7, s6, s5, s4, s3, s2, s1]⟩
  let inCodes : List ℕ := (G.edges.image fun e ↦ listBaseCode N (edgeSortedList e)).sort (· ≤ ·)
  have hinCodes_len : inCodes.length = m_in := by
    simp [inCodes, card_image_edgeCode (by omega) N G, m_in]
  let perms : List (Equiv.Perm (Fin h)) := (Finset.univ : Finset (Equiv.Perm (Fin h))).toList
  have hperms_len : perms.length = Nat.factorial h := by
    simp [perms, Finset.length_toList, Fintype.card_perm, Fintype.card_fin]
  have hperms_mem : ∀ π : Equiv.Perm (Fin h), π ∈ perms := fun π ↦
    Finset.mem_toList.mpr (Finset.mem_univ π)
  let uDst (i : ℕ) : Fin R := ⟨if i < h then 20 + h + i else 0, by split_ifs <;> omega⟩
  let edgeDig (j : ℕ) (hj : j < m_in) (r : Fin h) : Fin N :=
    ⟨(decodeBaseList N h (inCodes[j]'(by rw [hinCodes_len]; exact hj)))[r.val]'(by
      rw [length_decodeBaseList]; exact r.isLt),
     mem_decodeBaseList_lt hN (List.getElem_mem _)⟩
  let P1 (j : ℕ) (y : Data R) : Prop :=
    j ≤ m_in ∧
    y.regs ⟨0, by omega⟩ = N ∧ y.regs ⟨1, by omega⟩ = m_in ∧ y.regs ⟨2, by omega⟩ = baseTbl ∧
    y.regs ⟨3, by omega⟩ = N ^ h ∧ y.regs ⟨6, by omega⟩ = outBase ∧ y.regs ⟨9, by omega⟩ = j ∧
    y.regs ⟨10, by omega⟩ = 1 ∧ y.regs ⟨11, by omega⟩ = 0 ∧
    (∀ a, ¬(baseTbl ≤ a ∧ a < baseTbl + N ^ h) → y.mem a = x0.mem a) ∧
    ∀ g < N ^ h, y.mem (baseTbl + g) =
      if ∃ (i : ℕ) (_ : i < j) (hi_m : i < m_in), ∃ π : Equiv.Perm (Fin h),
        listBaseCode N (List.ofFn fun r : Fin h ↦ (edgeDig i hi_m (π r)).val) = g
      then 1 else 0
  have hP1_init : P1 0 p8 := by
    refine ⟨Nat.zero_le _, hp8_0, hp8_1, hp8_2, hp8_3, hp8_6, hp8_9, hp8_10, hp8_11,
      fun a _ ↦ by rw [hp8_mem], fun g _ ↦ ?_⟩
    rw [ite_eq_right (by rintro ⟨_, hi, _⟩; omega), hp8_mem]
    exact hx0_zero (baseTbl + g) (by omega)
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
    obtain ⟨_, hy0, hy1, hy2, hy3, hy6, _, hy10, hy11, hymem_out, hymem_in⟩ := hy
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
    have ea2 : ExecWithin w (.op (.bin .mul ⟨17, by omega⟩ ⟨9, by omega⟩ ⟨17, by omega⟩))
        y1 y2 1 :=
      exec_bin' .mul _ _ _ y1 (j * h) (by simp [y1, BinOp.eval, j])
        (hbd (j * h) (by omega))
    have ea3 : ExecWithin (B := .standard) w (.op (.const ⟨18, by omega⟩ 3)) y2 y3 1 :=
      ExecWithin.const hf3
    have ea4 : ExecWithin w (.op (.bin .add ⟨17, by omega⟩ ⟨17, by omega⟩ ⟨18, by omega⟩))
        y3 y4 1 :=
      exec_bin' .add _ _ _ y3 (j * h + 3) (by simp [y3, y2, BinOp.eval])
        (hbd (j * h + 3) (by omega))
    obtain ⟨y5, ey5, hy5_mem, hy5_u, hy5_f⟩ :=
      exec_loadPrefixCode (w := w) ⟨17, by omega⟩ ⟨18, by omega⟩ uDst h y4 (fin_ne (by decide))
        (fun i hi ↦ by intro e; have := congrArg Fin.val e; simp [uDst, hi] at this; omega)
        (fun i hi ↦ by intro e; have := congrArg Fin.val e; simp [uDst, hi] at this; omega)
        (fun i hi j' hj' hEq ↦ by simpa [uDst, hi, hj'] using congrArg Fin.val hEq)
        (by simp only [y4, Data.set_regs, Function.update_self]
            exact hbd (j * h + 3 + h) (by omega))
    have hy5_u_eq : ∀ r : Fin h, y5.regs ⟨20 + h + r.val, by omega⟩ = (edgeDig j hj r).val :=
      fun r ↦ by
        have hr_eq : uDst r.val = ⟨20 + h + r.val, by omega⟩ := Fin.ext (by simp [uDst, r.isLt])
        rw [← hr_eq, hy5_u r.val r.isLt]
        simp only [y4, y3, y2, y1, Data.set_regs, Function.update_self, Data.set_mem]
        have hlt_bt : j * h + 3 + r.val < baseTbl := by
          have := r.isLt; dsimp only [baseTbl]; omega
        rw [hymem_out _ (by omega), hx0_inp,
          show j * h + 3 + r.val = (2 + j * h + r.val) + 1 from by omega,
          Data.init_mem_succ, List.getD_eq_getElem?_getD]
        have hget := getElem?_flatMap_decodeBaseList (B := N) (h := h) inCodes j
          (by rw [hinCodes_len]; exact hj) r
        have hinp_eq : inp = [N, inCodes.length] ++ inCodes.flatMap (decodeBaseList N h) := by
          rw [hinCodes_len]; rfl
        rw [hinp_eq, hget]; rfl
    have hy5_0 : y5.regs ⟨0, by omega⟩ = N := by
      rw [hy5_f ⟨0, by omega⟩ (fin_ne (by decide))
        (fun i hi e ↦ by have := congrArg Fin.val e; simp [uDst, hi] at this; omega)]
      simp [y4, y3, y2, y1]; simpa using hy0
    have hy5_2 : y5.regs ⟨2, by omega⟩ = baseTbl := by
      rw [hy5_f ⟨2, by omega⟩ (fin_ne (by decide))
        (fun i hi e ↦ by have := congrArg Fin.val e; simp [uDst, hi] at this; omega)]
      simp [y4, y3, y2, y1, hy2]
    have hy5_10 : y5.regs ⟨10, by omega⟩ = 1 := by
      rw [hy5_f ⟨10, by omega⟩ (fin_ne (by decide))
        (fun i hi e ↦ by have := congrArg Fin.val e; simp [uDst, hi] at this; omega)]
      simp [y4, y3, y2, y1, hy10]
    obtain ⟨y6, ey6, hy6_in, hy6_out, hy6_f⟩ :=
      exec_markAllPermsCode (w := w) (baseTbl := baseTbl) hh (edgeDig j hj) hN perms y5
        hy5_0 hy5_2 hy5_10 hy5_u_eq (hbd (baseTbl + N ^ h) (by dsimp [baseTbl]; omega))
    rw [hperms_len] at ey6
    have hy6_9 : y6.regs ⟨9, by omega⟩ = j := by
      rw [hy6_f ⟨9, by omega⟩ (fin_ne (by decide)) (fin_ne (by decide)),
        hy5_f ⟨9, by omega⟩ (fin_ne (by decide))
          (fun i hi e ↦ by have := congrArg Fin.val e; simp [uDst, hi] at this; omega)]
      simp [y4, y3, y2, y1, j]
    have hy6_10 : y6.regs ⟨10, by omega⟩ = 1 :=
      (hy6_f ⟨10, by omega⟩ (fin_ne (by decide)) (fin_ne (by decide))).trans hy5_10
    let z := y6.set ⟨9, by omega⟩ (j + 1)
    have ez_inc : ExecWithin w (.op (.bin .add ⟨9, by omega⟩ ⟨9, by omega⟩ ⟨10, by omega⟩))
        y6 z 1 :=
      exec_bin' .add _ _ _ y6 (j + 1) (by simp [BinOp.eval, hy6_9, hy6_10])
        (hbd (j + 1) (by have : j + 1 ≤ h * m_in :=
                           (Nat.succ_le_of_lt hj).trans (Nat.le_mul_of_pos_left m_in (by omega))
                         omega))
    have hreg_pres : ∀ r : Fin R, r ≠ ⟨9, by omega⟩ → r ≠ ⟨12, by omega⟩ →
        r ≠ ⟨17, by omega⟩ → r ≠ ⟨18, by omega⟩ → (∀ i < h, r ≠ uDst i) →
        z.regs r = y.regs r := fun r h9 h12 h17 h18 hu ↦ by
      simp only [z, Data.set_regs, Function.update_of_ne h9]
      rw [hy6_f r h12 h17, hy5_f r h18 hu]
      simp [y4, y3, y2, y1, Function.update_of_ne h17, Function.update_of_ne h18]
    refine ⟨z,
      (ea1.seq (ea2.seq (ea3.seq (ea4.seq (ey5.seq (ey6.seq ez_inc)))))).mono
        (by dsimp only [T_p1Body]; omega),
      ⟨Nat.succ_le_of_lt hj,
        (hreg_pres ⟨0, by omega⟩ (fin_ne (by decide)) (fin_ne (by decide)) (fin_ne (by decide))
          (fin_ne (by decide))
          fun i hi e ↦ by have := congrArg Fin.val e; simp [uDst, hi] at this; omega).trans hy0,
        (hreg_pres ⟨1, by omega⟩ (fin_ne (by decide)) (fin_ne (by decide)) (fin_ne (by decide))
          (fin_ne (by decide))
          fun i hi e ↦ by have := congrArg Fin.val e; simp [uDst, hi] at this; omega).trans hy1,
        (hreg_pres ⟨2, by omega⟩ (fin_ne (by decide)) (fin_ne (by decide)) (fin_ne (by decide))
          (fin_ne (by decide))
          fun i hi e ↦ by have := congrArg Fin.val e; simp [uDst, hi] at this; omega).trans hy2,
        (hreg_pres ⟨3, by omega⟩ (fin_ne (by decide)) (fin_ne (by decide)) (fin_ne (by decide))
          (fin_ne (by decide))
          fun i hi e ↦ by have := congrArg Fin.val e; simp [uDst, hi] at this; omega).trans hy3,
        (hreg_pres ⟨6, by omega⟩ (fin_ne (by decide)) (fin_ne (by decide)) (fin_ne (by decide))
          (fin_ne (by decide))
          fun i hi e ↦ by have := congrArg Fin.val e; simp [uDst, hi] at this; omega).trans hy6,
        by simp [z],
        (hreg_pres ⟨10, by omega⟩ (fin_ne (by decide)) (fin_ne (by decide)) (fin_ne (by decide))
          (fin_ne (by decide))
          fun i hi e ↦ by have := congrArg Fin.val e; simp [uDst, hi] at this; omega).trans hy10,
        (hreg_pres ⟨11, by omega⟩ (fin_ne (by decide)) (fin_ne (by decide)) (fin_ne (by decide))
          (fin_ne (by decide))
          fun i hi e ↦ by have := congrArg Fin.val e; simp [uDst, hi] at this; omega).trans hy11,
        fun a ha ↦ by
          simp only [z, Data.set_mem]
          rw [hy6_out a ha, hy5_mem]; simp [y4, y3, y2, y1, hymem_out a ha],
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
  obtain ⟨q0, eq0, hq0_P1, _⟩ := ExecWithin.loop_count P1
    (fun y hy ↦ hy.2.2.1) hP1_step
    (by rw [hp8_9]; exact Nat.zero_le _) (hp8_9.symm ▸ hP1_init)
  have hq0_adj : ∀ u : Fin h → Fin N,
      q0.mem (baseTbl + listBaseCode N (List.ofFn fun r : Fin h ↦ (u r).val)) =
        if (Finset.univ.image u) ∈ G.edges then 1 else 0 := fun u ↦ by
    let g := listBaseCode N (List.ofFn fun r : Fin h ↦ (u r).val)
    have hg_lt : g < N ^ h := by
      have hlen : (List.ofFn fun r : Fin h ↦ (u r).val).length = h := List.length_ofFn
      rw [← hlen]
      refine listBaseCode_lt_pow hN fun v hv ↦ ?_
      obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hv; exact (u r).isLt
    rw [hq0_P1.2.2.2.2.2.2.2.2.2.2 g hg_lt]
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
  obtain ⟨_, hq0_0, hq0_1, hq0_2, hq0_3, hq0_6, _, hq0_10, hq0_11, hq0_out, _⟩ := hq0_P1
  have htime_q0 : (h + 16) + ((m_in - p8.regs ⟨9, by omega⟩) * (T_p1Body + 2) + 2) ≤
      T_step * (m_in + 1) + h + 20 := by
    rw [hp8_9, Nat.sub_zero, Nat.mul_comm (m_in), Nat.mul_add]
    have hle_step : T_p1Body + 2 ≤ T_step := by dsimp only [T_p1Body, T_step]; omega
    have hm_mul := Nat.mul_le_mul_right m_in hle_step
    have hTs_ge2 : 2 ≤ T_step := by dsimp only [T_step]; omega
    omega
  refine ⟨q0, (eSetup.seq eq0).mono htime_q0,
    hq0_0, hq0_1, hq0_2, hq0_3, hq0_6, hq0_10, hq0_11, fun a ha ↦ ?_, hq0_adj⟩
  rw [hq0_out a (by omega)]
  exact hx0_zero a (by omega)

/-- Execution certificate for `adjTableQueryCode h`. -/
theorem exec_adjTableQueryCode {h N w baseTbl : ℕ} (hN : 0 < N)
    (G : TauCeti.UniformHypergraph h (Fin N))
    (u : Fin h → Fin N) (x : Data (20 + 2 * h))
    (hr0 : x.regs ⟨0, by omega⟩ = N)
    (hr2 : x.regs ⟨2, by omega⟩ = baseTbl)
    (hru : ∀ r : Fin h, x.regs ⟨20 + h + r.val, by omega⟩ = (u r).val)
    (hadj : ∀ v : Fin h → Fin N,
      x.mem (baseTbl + listBaseCode N (List.ofFn fun r : Fin h ↦ (v r).val)) =
        if (Finset.univ.image v) ∈ G.edges then 1 else 0)
    (hfit : Fits w (baseTbl + N ^ h)) :
    ∃ y : Data (20 + 2 * h),
      ExecWithin w (adjTableQueryCode h) x y (2 * h + 3) ∧
      y.mem = x.mem ∧
      y.regs ⟨16, by omega⟩ = (if (Finset.univ.image u) ∈ G.edges then 1 else 0) ∧
      ∀ reg : Fin (20 + 2 * h),
        reg ≠ ⟨12, by omega⟩ → reg ≠ ⟨16, by omega⟩ → reg ≠ ⟨17, by omega⟩ →
        y.regs reg = x.regs reg := by
  let R := 20 + 2 * h
  let uSrc (i : ℕ) : Fin R := ⟨if i < h then 20 + h + i else 0, by split_ifs <;> omega⟩
  have hxu : ∀ (i : ℕ) (hi : i < h), x.regs (uSrc i) = (u ⟨i, hi⟩).val := fun i hi ↦ by
    have hEq : uSrc i = ⟨20 + h + i, by omega⟩ := Fin.ext (by simp [uSrc, hi])
    rw [hEq]; exact hru ⟨i, hi⟩
  obtain ⟨z1, hz1, hz1_mem, hz1_12, hz1_f⟩ :=
    exec_hornerTupleCode (w := w) ⟨12, by omega⟩ ⟨0, by omega⟩ uSrc h x (fin_ne (by decide))
      (fun i hi ↦ by
        intro e; have := congrArg Fin.val e; simp [uSrc, hi] at this; omega)
      (by rw [hr0]; exact hN)
      (fun i hi ↦ by rw [hxu i hi, hr0]; exact (u ⟨i, hi⟩).isLt)
      (by rw [hr0]; exact hfit.of_le (by omega))
  let g := listBaseCode N (List.ofFn fun r : Fin h ↦ (u r).val)
  have hg_eq : z1.regs ⟨12, by omega⟩ = g := by
    rw [hz1_12, hr0]
    congr 1; exact List.ofFn_inj.mpr (funext fun r ↦ hxu r.val r.isLt)
  have hg_lt : g < N ^ h := by
    have hlen : (List.ofFn fun r : Fin h ↦ (u r).val).length = h := List.length_ofFn
    rw [← hlen]
    refine listBaseCode_lt_pow hN fun v hv ↦ ?_
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hv; exact (u r).isLt
  have hz1_2 : z1.regs ⟨2, by omega⟩ = baseTbl :=
    (hz1_f ⟨2, by omega⟩ (fin_ne (by decide))).trans hr2
  let z2 := z1.set ⟨17, by omega⟩ (baseTbl + g)
  let y := z2.set ⟨16, by omega⟩ (z2.mem (z2.regs ⟨17, by omega⟩))
  have eAdd : ExecWithin w (.op (.bin .add ⟨17, by omega⟩ ⟨2, by omega⟩ ⟨12, by omega⟩))
      z1 z2 1 :=
    exec_bin' .add _ _ _ z1 (baseTbl + g) (by simp [BinOp.eval, hz1_2, hg_eq])
      (hfit.of_le (by omega))
  have eLoad : ExecWithin (B := .standard) w (.op (.load ⟨16, by omega⟩ ⟨17, by omega⟩))
      z2 y 1 := ExecWithin.load
  refine ⟨y, (hz1.seq (eAdd.seq eLoad)).mono (by omega), hz1_mem, ?_,
    fun reg h12 h16 h17 ↦ ?_⟩
  · simp [y, z2, hz1_mem, g, hadj u]
  · simp [y, z2, Function.update_of_ne h16, Function.update_of_ne h17, hz1_f reg h12]

end Papers.arxiv_2505_17314

end
