module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Mundhra, "An Explicit and Efficient
   $O(n^2)$-Time Algorithm for Sorting Sumsets", arXiv:2504.16393,
   https://arxiv.org/abs/2504.16393. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16393.DynamicWitnessSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real-RAM Dynamic Sumset Witness Initialization (`arXiv:2504.16393`)

Constructs the concrete Real-RAM initialization program `naiveInitProg` and proves its functional
correctness specification `naiveInitProg_spec` relative to `encodeLists` and `naiveValid`.
-/

public section

namespace Papers.arxiv_2504_16393

open PaperLib.Computability.RealRAM

private def initCopyLensAux (k : ℕ) : ℕ → List Instr
  | 0 => []
  | m + 1 => initCopyLensAux k m ++ [.iMov (30 + k + m) m]

private def initSetBasesAux (k : ℕ) : ℕ → List Instr
  | 0 => [.iConst 18 30]
  | m + 1 => initSetBasesAux k m ++ [.iMov (30 + m) 18, .iAdd 18 18 (30 + k + m)]

private def initMetadata (k : ℕ) : List Instr :=
  initCopyLensAux k k ++ initSetBasesAux k k ++
    [ .iMov 22 18, .iConst 15 30, .iSub 14 18 15, .iConst 9 1,
      .iConst 10 0, .rLoad 0 10, .rStore 22 0, .iLt 11 9 14 ]

private def copyBackBody : List Instr :=
  [.iSub 14 14 9, .rLoad 0 14, .iAdd 10 15 14, .rStore 10 0, .iLt 11 9 14]

private def naiveInitBody (k : ℕ) : List Instr :=
  seq (initMetadata k)
    (seq (whileNZ 11 copyBackBody)
      (seq [.rLoad 0 22, .rStore 15 0] (recomputeAndSortBody k)))

/-- Initialization Real-RAM program for the naive dynamic sumset witness. -/
def naiveInitProg (k : ℕ) : List Instr :=
  naiveInitBody k ++ [.halt]

private lemma isStraightLine_initCopyLensAux (k m : ℕ) :
    IsStraightLine (initCopyLensAux k m) := by
  induction m with
  | zero => simp [initCopyLensAux, IsStraightLine]
  | succ m ih => exact isStraightLine_append ih (by simp [IsStraightLine])

private lemma isStraightLine_initSetBasesAux (k m : ℕ) :
    IsStraightLine (initSetBasesAux k m) := by
  induction m with
  | zero => simp [initSetBasesAux, IsStraightLine]
  | succ m ih => exact isStraightLine_append ih (by simp [IsStraightLine])

private lemma isStraightLine_initMetadata (k : ℕ) : IsStraightLine (initMetadata k) := by
  refine isStraightLine_append (isStraightLine_append (isStraightLine_initCopyLensAux k k)
    (isStraightLine_initSetBasesAux k k)) (by simp [IsStraightLine])

private def prefixLen {k : ℕ} (ls : Fin k → List ℝ) (m : ℕ) : ℕ :=
  ((List.finRange k).take m).foldl (fun acc j ↦ acc + (ls j).length) 0

private lemma prefixLen_zero {k : ℕ} (ls : Fin k → List ℝ) : prefixLen ls 0 = 0 := rfl

private lemma prefixLen_succ {k : ℕ} (ls : Fin k → List ℝ) {m : ℕ} (hm : m < k) :
    prefixLen ls (m + 1) = prefixLen ls m + (ls ⟨m, hm⟩).length := by
  have hlen : m < (List.finRange k).length := by simp [hm]
  rw [prefixLen, List.take_succ_eq_append_getElem hlen, List.getElem_finRange]
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

private lemma prefixLen_mono {k : ℕ} (ls : Fin k → List ℝ) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ k) : prefixLen ls a ≤ prefixLen ls b := by
  induction b with
  | zero =>
      have : a = 0 := by omega
      subst this
      rfl
  | succ b ih =>
      by_cases ha : a = b + 1
      · subst ha; rfl
      · have := ih (by omega) (by omega)
        rw [prefixLen_succ ls (by omega)]
        omega

private lemma flatMap_getD_eq {k : ℕ} (ls : Fin k → List ℝ) (m : Fin k)
    {p : ℕ} (hp : p < (ls m).length) :
    ((List.finRange k).flatMap ls).getD (prefixLen ls m.1 + p) 0 = (ls m)[p] := by
  have htake : List.finRange k = (List.finRange k).take m.1 ++ [m] ++
      (List.finRange k).drop (m.1 + 1) := by
    conv_lhs => rw [← List.take_append_drop (m.1 + 1) (List.finRange k)]
    have hlen : m.1 < (List.finRange k).length := by simp [m.isLt]
    rw [List.take_succ_eq_append_getElem hlen, List.getElem_finRange]
    simp
  rw [htake, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
  have hlen1 : (((List.finRange k).take m.1).flatMap ls).length = prefixLen ls m.1 := by
    simp only [prefixLen, List.length_flatMap]
    clear htake hp
    induction ((List.finRange k).take m.1) with
    | nil => rfl
    | cons a as _ =>
        simp only [List.map_cons, List.sum_cons, List.foldl_cons]
        have hfold : ∀ (l : List (Fin k)) (acc : ℕ),
            l.foldl (fun x j ↦ x + (ls j).length) acc =
              acc + (l.map fun j ↦ (ls j).length).sum := by
          intro l
          induction l with
          | nil => intro acc; simp
          | cons b bs ihb => intro acc; simp [ihb]; omega
        rw [hfold]
        omega
  have hlt1 : (((List.finRange k).take m.1).flatMap ls).length ≤ prefixLen ls m.1 + p := by omega
  have hlt2 : prefixLen ls m.1 + p <
      (((List.finRange k).take m.1).flatMap ls ++ ls m).length := by
    simp [hlen1, hp]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt2,
    List.getElem?_append_right hlt1, hlen1, Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hp]
  rfl

private lemma initCopyLensAux_exec {k : ℕ} (ls : Fin k → List ℝ) (s : State) :
    ∀ m ≤ k,
      (execList (initCopyLensAux k m) s).rmem = s.rmem ∧
      (∀ r, (execList (initCopyLensAux k m) s).imem r =
        if 30 + k ≤ r ∧ r < 30 + k + m then s.imem (r - (30 + k)) else s.imem r)
  | 0, _ => ⟨rfl, fun r ↦ by simp [initCopyLensAux]⟩
  | m + 1, hm => by
      obtain ⟨hrm, him⟩ := initCopyLensAux_exec ls s m (Nat.le_of_succ_le hm)
      rw [initCopyLensAux, execList_append]
      simp only [execList, execInstr, State.writeI]
      refine ⟨hrm, fun r ↦ ?_⟩
      have hm_val : (execList (initCopyLensAux k m) s).imem m = s.imem m := by
        rw [him m]
        split_ifs <;> omega
      by_cases h1 : r = 30 + k + m
      · subst h1
        rw [Function.update_self, hm_val]
        split_ifs
        · congr 1; omega
        · omega
      · rw [Function.update_of_ne h1, him r]
        split_ifs <;> first | rfl | omega

private lemma initSetBasesAux_exec {k : ℕ} (ls : Fin k → List ℝ) (s : State)
    (hlen : ∀ j : Fin k, s.imem (30 + k + j.1) = ((ls j).length : ℤ)) :
    ∀ m ≤ k,
      (execList (initSetBasesAux k m) s).rmem = s.rmem ∧
      (execList (initSetBasesAux k m) s).imem 18 = 30 + prefixLen ls m ∧
      (∀ r, r ≠ 18 → ¬ (30 ≤ r ∧ r < 30 + m) →
        (execList (initSetBasesAux k m) s).imem r = s.imem r) ∧
      (∀ j : ℕ, j < m →
        (execList (initSetBasesAux k m) s).imem (30 + j) = 30 + prefixLen ls j)
  | 0, _ => by
      refine ⟨rfl, ?_, ?_, fun _ _ ↦ by omega⟩
      · simp [initSetBasesAux, execList, execInstr, State.writeI, prefixLen_zero]
      · intro r hr _
        simp [initSetBasesAux, execList, execInstr, State.writeI, hr]
  | m + 1, hm => by
      obtain ⟨hrm, h18, hfr, hbases⟩ := initSetBasesAux_exec ls s hlen m (Nat.le_of_succ_le hm)
      rw [initSetBasesAux, execList_append]
      simp only [execList, execInstr, State.writeI]
      have hm_len : (execList (initSetBasesAux k m) s).imem (30 + k + m) =
          ((ls ⟨m, hm⟩).length : ℤ) := by
        rw [hfr (30 + k + m) (by omega) (by omega)]
        exact hlen ⟨m, hm⟩
      refine ⟨hrm, ?_, ?_, ?_⟩
      · rw [Function.update_self, Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), h18, hm_len, prefixLen_succ ls hm]
        push_cast; ring
      · intro r hr18 hrnot
        rw [Function.update_of_ne hr18, Function.update_of_ne (by intro h; apply hrnot; omega)]
        exact hfr r hr18 (by intro h; apply hrnot; omega)
      · intro j hj
        rw [Function.update_of_ne (by omega)]
        by_cases hjm : j = m
        · subst hjm; simp [h18]
        · rw [Function.update_of_ne (by omega)]
          exact hbases j (by omega)

private lemma copyBackLoop_exitsAt {s : State} (hs : s.pc = 0) (hh : s.halted = false)
    {totalLen : ℕ} (htot : 0 < totalLen)
    (h14 : s.imem 14 = totalLen) (h15 : s.imem 15 = 30) (h9 : s.imem 9 = 1)
    (h11 : s.imem 11 = if 1 < totalLen then 1 else 0) :
    let W_I : Finset ℕ := {10, 11, 14}
    ∃ t s',
      ExitsAt (whileNZ 11 copyBackBody) s t s' ∧
      s'.rmem (30 + totalLen) = s.rmem (30 + totalLen) ∧
      (∀ idx, 1 ≤ idx → idx < totalLen → s'.rmem (30 + idx) = s.rmem idx) ∧
      (∀ r ∉ W_I, s'.imem r = s.imem r) := by
  let W_R : Finset ℕ := {0} ∪ Finset.Ico 31 (30 + totalLen)
  let W_I : Finset ℕ := {10, 11, 14}
  let Inv : (ℕ → ℝ) → (ℕ → ℤ) → Prop := fun rm im ↦
    ∃ rem : ℕ, 1 ≤ rem ∧ rem ≤ totalLen ∧
      im 14 = rem ∧ im 15 = 30 ∧ im 9 = 1 ∧ im 11 = (if 1 < rem then 1 else 0) ∧
      (∀ r ∉ W_I, im r = s.imem r) ∧
      rm (30 + totalLen) = s.rmem (30 + totalLen) ∧
      (∀ idx, 1 ≤ idx → idx < rem → rm idx = s.rmem idx) ∧
      (∀ idx, rem ≤ idx → idx < totalLen → rm (30 + idx) = s.rmem idx)
  let variant : (ℕ → ℝ) → (ℕ → ℤ) → ℕ := fun _ im ↦ (im 14).natAbs
  have hInv0 : Inv s.rmem s.imem :=
    ⟨totalLen, htot, le_rfl, h14, h15, h9, h11, fun _ _ ↦ rfl, rfl,
      fun _ _ _ ↦ rfl, fun idx h1 _ ↦ by omega⟩
  have hSL : IsStraightLine copyBackBody := by simp [copyBackBody, IsStraightLine]
  have hStep : ∀ st : State, st.pc = 0 → st.halted = false → Inv st.rmem st.imem →
      st.imem 11 ≠ 0 →
      ∃ tBody s',
        ExitsAt copyBackBody { st with pc := 0, steps := st.steps + 1 } tBody s' ∧
        tBody ≤ copyBackBody.length ∧
        Inv s'.rmem s'.imem ∧
        variant s'.rmem s'.imem < variant st.rmem st.imem ∧
        s'.writtenR ⊆ st.writtenR ∪ W_R ∧
        s'.writtenI ⊆ st.writtenI ∪ W_I := by
    intro st _ hsth hInv hne
    obtain ⟨rem, hrem1, hrem_le, h14s, h15s, h9s, h11s, him_fr, hsaved, hlow, hhigh⟩ := hInv
    have h1_lt : 1 < rem := by
      by_contra hle
      simp only [hle, ↓reduceIte] at h11s
      exact hne h11s
    let idx := rem - 1
    let st0 : State := { st with pc := 0, steps := st.steps + 1 }
    have hExit := exitsAt_of_isStraightLine hSL rfl hsth (s := st0)
    let st' := execList copyBackBody st0
    have hnat14 : (rem - 1 : ℤ).natAbs = idx := by omega
    have hnat10 : (30 + (rem - 1 : ℤ)).natAbs = 30 + idx := by omega
    have hst'_rm : st'.rmem = Function.update (Function.update st.rmem 0 (st.rmem idx))
        (30 + idx) (st.rmem idx) := by
      ext addr
      simp [st', st0, copyBackBody, execList, execInstr, State.writeI, State.writeR,
        h14s, h9s, h15s, hnat14, hnat10]
    have hst'_im : ∀ r, st'.imem r =
        if r = 11 then (if 1 < idx then 1 else 0)
        else if r = 10 then (30 + idx : ℤ)
        else if r = 14 then (idx : ℤ)
        else st.imem r := by
      intro r
      by_cases hr11 : r = 11
      · subst hr11
        have hiff : ((1 : ℤ) < (rem : ℤ) - 1) ↔ (1 < idx) := by omega
        by_cases hlt : 1 < idx <;>
          simp [st', st0, copyBackBody, execList, execInstr, State.writeI, State.writeR,
            h14s, h9s, hiff, hlt]
      · by_cases hr10 : r = 10
        · subst hr10
          simp [st', st0, copyBackBody, execList, execInstr, State.writeI, State.writeR,
            h14s, h9s, h15s]
          omega
        · by_cases hr14 : r = 14
          · subst hr14
            simp [st', st0, copyBackBody, execList, execInstr, State.writeI, State.writeR,
              h14s, h9s]
            omega
          · simp [st', st0, copyBackBody, execList, execInstr, State.writeI, State.writeR,
              hr11, hr10, hr14]
    refine ⟨copyBackBody.length, st', hExit, le_rfl, ?_, ?_, ?_, ?_⟩
    · refine ⟨idx, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hst'_im]; simp
      · rw [hst'_im]; simp [h15s]
      · rw [hst'_im]; simp [h9s]
      · rw [hst'_im]; simp
      · intro r hr
        rw [hst'_im]
        simp only [W_I, Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        simp only [hr.1, hr.2.1, hr.2.2, ↓reduceIte]
        exact him_fr r (by simp [W_I, hr.1, hr.2.1, hr.2.2])
      · rw [hst'_rm, Function.update_of_ne (by omega), Function.update_of_ne (by omega), hsaved]
      · intro j hj1 hj2
        rw [hst'_rm, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hlow j hj1 (by omega)
      · intro j hj1 hj2
        rw [hst'_rm]
        by_cases hji : j = idx
        · subst hji; rw [Function.update_self]; exact hlow idx (by omega) (by omega)
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hhigh j (by omega) hj2
    · simp only [variant]; rw [hst'_im]; simp [h14s]; omega
    · intro a ha
      simp only [st', st0, copyBackBody, execList, execInstr, State.writeR, State.writeI,
        h14s, h9s, Function.update_self, Function.update_of_ne (by decide : (15 : ℕ) ≠ 14),
        h15s, hnat10, Finset.mem_insert] at ha
      simp only [Finset.mem_union, W_R, Finset.mem_singleton, Finset.mem_Ico]
      rcases ha with rfl | rfl | ha
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl ha
    · intro a ha
      simp only [st', st0, copyBackBody, execList, execInstr, State.writeR, State.writeI,
        Finset.mem_insert] at ha
      simp only [Finset.mem_union, W_I, Finset.mem_insert, Finset.mem_singleton]
      rcases ha with rfl | rfl | rfl | ha
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl ha
  obtain ⟨t, s', hExit, _, hInv', hcond', _, _⟩ :=
    whileNZ_exitsAt_of_variant 11 copyBackBody Inv variant copyBackBody.length
      W_R W_I hStep hs hh hInv0
  obtain ⟨rem, hrem1, _, _, _, _, h11', him_fr', hsaved', _, hhigh'⟩ := hInv'
  have hrem1_eq : rem = 1 := by
    by_contra hne
    have hlt : 1 < rem := lt_of_le_of_ne hrem1 (Ne.symm hne)
    simp only [hlt, ↓reduceIte] at h11'
    rw [h11'] at hcond'
    omega
  subst hrem1_eq
  exact ⟨t, s', hExit, hsaved', fun idx h1 hlt ↦ hhigh' idx h1 hlt, him_fr'⟩

private lemma whileNZ_skip_of_zero {cond : ℕ} (body : List Instr) {s : State}
    (hs : s.pc = 0) (hh : s.halted = false) (hcond : s.imem cond = 0) :
    ExitsAt (whileNZ cond body) s 1
      { s with pc := (whileNZ cond body).length, steps := s.steps + 1 } := by
  refine ⟨fun j hj ↦ ?_, ?_, rfl, hh⟩
  · have hj0 : j = 0 := by omega
    subst hj0
    simp [run, hs, hh, whileNZ_length]
  · simp [run, step, hs, hh, whileNZ, execInstr, hcond]; omega

theorem naiveInitProg_spec {k : ℕ} (ls : Fin k → List ℝ)
    (hls : ∀ m : Fin k, (ls m).Pairwise (· ≤ ·)) :
    ∃ t,
      (run (naiveInitProg k) t (State.init (encodeLists ls).1 (encodeLists ls).2)).halted = true ∧
      naiveValid k ls
        (run (naiveInitProg k) t (State.init (encodeLists ls).1 (encodeLists ls).2)).rmem
        (run (naiveInitProg k) t (State.init (encodeLists ls).1 (encodeLists ls).2)).imem := by
  let enc := encodeLists ls
  let s0 := State.init enc.1 enc.2
  have hSL_meta := isStraightLine_initMetadata k
  have hExit_meta := exitsAt_of_isStraightLine hSL_meta rfl rfl (s := s0)
  let s1 := execList (initMetadata k) s0
  let totalLen := prefixLen ls k
  let s_base := execList (initCopyLensAux k k ++ initSetBasesAux k k) s0
  have hcp := initCopyLensAux_exec ls s0 k le_rfl
  have hlen_cp : ∀ j : Fin k,
      (execList (initCopyLensAux k k) s0).imem (30 + k + j.1) = ((ls j).length : ℤ) := by
    intro j
    rw [hcp.2]
    dsimp only [s0, enc]
    simp only [State.init, show 30 + k ≤ 30 + k + j.1 by omega,
      show 30 + k + j.1 < 30 + k + k by omega, and_self, ↓reduceIte,
      show 30 + k + j.1 - (30 + k) = j.1 by omega]
    exact encodeLists_snd ls j
  have hsb := initSetBasesAux_exec ls (execList (initCopyLensAux k k) s0) hlen_cp k le_rfl
  have hs_base_rm : s_base.rmem = enc.1 := by
    simp only [s_base, execList_append]
    exact hsb.1.trans hcp.1
  have hs_base_18 : s_base.imem 18 = 30 + totalLen := by
    simp only [s_base, execList_append]
    exact hsb.2.1
  have hs1_unfold : s1 = execList
      [.iMov 22 18, .iConst 15 30, .iSub 14 18 15, .iConst 9 1,
        .iConst 10 0, .rLoad 0 10, .rStore 22 0, .iLt 11 9 14] s_base := by
    simp only [s1, initMetadata, execList_append, s_base]
  have h1_rm : s1.rmem = Function.update enc.1 (30 + totalLen) (enc.1 0) := by
    ext addr
    have hnat10 : (0 : ℤ).natAbs = 0 := rfl
    have hnat22 : (30 + (totalLen : ℤ)).natAbs = 30 + totalLen := by omega
    rw [hs1_unfold]
    simp [execList, execInstr, State.writeI, State.writeR, hs_base_18, hs_base_rm,
      hnat10, hnat22]
  have h1_im_pre : ∀ r, s1.imem r =
      if r = 11 then (if 1 < totalLen then 1 else 0)
      else if r = 10 then 0
      else if r = 9 then 1
      else if r = 14 then (totalLen : ℤ)
      else if r = 15 then 30
      else if r = 22 then (30 + totalLen : ℤ)
      else s_base.imem r := by
    intro r
    rw [hs1_unfold]
    by_cases hr11 : r = 11
    · subst hr11
      by_cases hlt : 1 < totalLen <;>
        simp [execList, execInstr, State.writeI, State.writeR, hs_base_18, hlt]
    · by_cases hr10 : r = 10
      · subst hr10; simp [execList, execInstr, State.writeI, State.writeR, hs_base_18]
      · by_cases hr9 : r = 9
        · subst hr9; simp [execList, execInstr, State.writeI, State.writeR, hs_base_18]
        · by_cases hr14 : r = 14
          · subst hr14; simp [execList, execInstr, State.writeI, State.writeR, hs_base_18]
          · by_cases hr15 : r = 15
            · subst hr15; simp [execList, execInstr, State.writeI, State.writeR, hs_base_18]
            · by_cases hr22 : r = 22
              · subst hr22; simp [execList, execInstr, State.writeI, State.writeR, hs_base_18]
              · simp [execList, execInstr, State.writeI, State.writeR,
                  hr11, hr10, hr9, hr14, hr15, hr22]
  have h1_22 : s1.imem 22 = 30 + totalLen := by rw [h1_im_pre]; simp
  have h1_15 : s1.imem 15 = 30 := by rw [h1_im_pre]; simp
  have h1_14 : s1.imem 14 = totalLen := by rw [h1_im_pre]; simp
  have h1_9 : s1.imem 9 = 1 := by rw [h1_im_pre]; simp
  have h1_11 : s1.imem 11 = if 1 < totalLen then 1 else 0 := by rw [h1_im_pre]; simp
  have h1_bases : ∀ j : Fin k,
      s1.imem (30 + j.1) = 30 + prefixLen ls j.1 ∧
      s1.imem (30 + k + j.1) = ((ls j).length : ℤ) := by
    intro j
    refine ⟨?_, ?_⟩
    · rw [h1_im_pre]
      simp only [show 30 + j.1 ≠ 11 by omega, show 30 + j.1 ≠ 10 by omega,
        show 30 + j.1 ≠ 9 by omega, show 30 + j.1 ≠ 14 by omega,
        show 30 + j.1 ≠ 15 by omega, show 30 + j.1 ≠ 22 by omega, ↓reduceIte]
      simpa only [s_base, execList_append] using hsb.2.2.2 j.1 j.isLt
    · rw [h1_im_pre]
      simp only [show 30 + k + j.1 ≠ 11 by omega, show 30 + k + j.1 ≠ 10 by omega,
        show 30 + k + j.1 ≠ 9 by omega, show 30 + k + j.1 ≠ 14 by omega,
        show 30 + k + j.1 ≠ 15 by omega, show 30 + k + j.1 ≠ 22 by omega, ↓reduceIte]
      simp only [s_base, execList_append]
      rw [hsb.2.2.1 _ (by omega) (by omega)]
      exact hlen_cp j
  have hcopy_step : ∃ t2 s2,
      ExitsAt (whileNZ 11 copyBackBody) { s1 with pc := 0 } t2 s2 ∧
      (0 < totalLen → s2.rmem (30 + totalLen) = enc.1 0 ∧
        ∀ idx, 1 ≤ idx → idx < totalLen → s2.rmem (30 + idx) = enc.1 idx) ∧
      (∀ r ∉ ({10, 11, 14} : Finset ℕ), s2.imem r = s1.imem r) := by
    by_cases htot : 0 < totalLen
    · obtain ⟨t2, s2, hExit2, hsaved2, hhigh2, him2⟩ :=
        copyBackLoop_exitsAt (s := { s1 with pc := 0 }) rfl hExit_meta.2.2.2 htot
          h1_14 h1_15 h1_9 h1_11
      refine ⟨t2, s2, hExit2, ?_, him2⟩
      intro _
      refine ⟨?_, ?_⟩
      · rw [hsaved2, h1_rm, Function.update_self]
      · intro idx h1 hlt
        rw [hhigh2 idx h1 hlt, h1_rm, Function.update_of_ne (by omega)]
    · have htot0 : totalLen = 0 := by omega
      have h11_zero : ({ s1 with pc := 0 } : State).imem 11 = 0 := by
        rw [show ({ s1 with pc := 0 } : State).imem = s1.imem from rfl, h1_11, htot0]
        simp
      refine ⟨1, { s1 with pc := (whileNZ 11 copyBackBody).length, steps := s1.steps + 1 },
        whileNZ_skip_of_zero copyBackBody rfl hExit_meta.2.2.2 h11_zero,
        fun h ↦ absurd h htot, fun _ _ ↦ rfl⟩
  obtain ⟨t2, s2, hExit_copy, hs2_rm, hs2_im⟩ := hcopy_step
  let pFinish0 : List Instr := [.rLoad 0 22, .rStore 15 0]
  have hSL_fin : IsStraightLine pFinish0 := by simp [pFinish0, IsStraightLine]
  have hExit_fin := exitsAt_of_isStraightLine hSL_fin rfl hExit_copy.2.2.2
    (s := { s2 with pc := 0 })
  let s3 := execList pFinish0 { s2 with pc := 0 }
  have hs2_22 : s2.imem 22 = 30 + totalLen := by rw [hs2_im 22 (by decide), h1_22]
  have hs2_15 : s2.imem 15 = 30 := by rw [hs2_im 15 (by decide), h1_15]
  have hs3_im : s3.imem = s2.imem := by simp [s3, pFinish0, execList]
  have hs3_rm : ∀ addr, s3.rmem addr =
      if addr = 30 then s2.rmem (30 + totalLen)
      else if addr = 0 then s2.rmem (30 + totalLen)
      else s2.rmem addr := by
    intro addr
    have hnat22 : (30 + (totalLen : ℤ)).natAbs = 30 + totalLen := by omega
    have hnat15 : (30 : ℤ).natAbs = 30 := rfl
    simp only [s3, pFinish0, execList, execInstr, State.writeR, hs2_22, hs2_15, hnat22, hnat15]
    rw [Function.update_apply, Function.update_apply]
    by_cases h30 : addr = 30
    · subst h30; simp
    · by_cases h0 : addr = 0
      · subst h0; simp [h30]
      · simp [h30, h0]
  have hs3_ls : ∀ m : Fin k,
      30 ≤ s3.imem (30 + m.1) ∧
      s3.imem (30 + k + m.1) = ((ls m).length : ℤ) ∧
      s3.imem (30 + m.1) + s3.imem (30 + k + m.1) ≤ s3.imem 22 ∧
      arrSlice s3.rmem (s3.imem (30 + m.1)).natAbs 0 (ls m).length = ls m := by
    intro m
    have hm1 : s3.imem (30 + m.1) = 30 + prefixLen ls m.1 := by
      rw [hs3_im, hs2_im _ (by simp; omega)]; exact (h1_bases m).1
    have hm2 : s3.imem (30 + k + m.1) = ((ls m).length : ℤ) := by
      rw [hs3_im, hs2_im _ (by simp; omega)]; exact (h1_bases m).2
    have hpref_le : prefixLen ls m.1 + (ls m).length ≤ totalLen := by
      rw [← prefixLen_succ ls m.isLt]
      exact prefixLen_mono ls m.isLt le_rfl
    have hs3_22 : s3.imem 22 = 30 + totalLen := by rw [hs3_im, hs2_22]
    refine ⟨by omega, hm2, by rw [hm1, hm2, hs3_22]; omega, ?_⟩
    rw [hm1]
    apply list_eq_arrSlice_of_forall
    intro p hp
    have htot_pos : 0 < totalLen := by omega
    obtain ⟨hsaved2, hhigh2⟩ := hs2_rm htot_pos
    have hnat : (30 + (prefixLen ls m.1 : ℤ)).natAbs = 30 + prefixLen ls m.1 := by omega
    rw [hnat, show 30 + prefixLen ls m.1 + p = 30 + (prefixLen ls m.1 + p) by ring, hs3_rm]
    by_cases hidx0 : prefixLen ls m.1 + p = 0
    · simp only [hidx0, add_zero, ↓reduceIte, hsaved2]
      dsimp only [enc]
      rw [encodeLists_fst, ← hidx0]
      exact flatMap_getD_eq ls m hp
    · have hne30 : 30 + (prefixLen ls m.1 + p) ≠ 30 := by omega
      have hne0 : 30 + (prefixLen ls m.1 + p) ≠ 0 := by omega
      have h1 : 1 ≤ prefixLen ls m.1 + p := by omega
      have hlt : prefixLen ls m.1 + p < totalLen := by omega
      simp only [hne30, hne0, ↓reduceIte]
      rw [hhigh2 _ h1 hlt]
      dsimp only [enc]
      rw [encodeLists_fst]
      exact flatMap_getD_eq ls m hp
  obtain ⟨t4, s4, hExit_rec, hvalid4⟩ :=
    recomputeAndSortBody_exitsAt ls (s := { s3 with pc := 0 }) rfl hExit_fin.2.2.2
      (by rw [hs3_im, hs2_22]; omega) hls hs3_ls
  have hExit_tail := seq_exitsAt rfl hExit_fin hExit_rec
  have hExit_mid := seq_exitsAt rfl hExit_copy hExit_tail
  have hExit_full := seq_exitsAt rfl hExit_meta hExit_mid
  refine ⟨(initMetadata k).length + (t2 + (pFinish0.length + t4)) + 1, ?_⟩
  dsimp only [naiveInitProg, naiveInitBody]
  rw [run_append_halt_of_exitsAt hExit_full]
  exact ⟨rfl, hvalid4⟩

end Papers.arxiv_2504_16393
