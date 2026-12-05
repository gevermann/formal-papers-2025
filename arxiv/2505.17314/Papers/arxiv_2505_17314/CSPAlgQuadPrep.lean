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

public import Papers.arxiv_2505_17314.CSPAlgBrute
public import Papers.arxiv_2505_17314.CSPAlgQuadComb
public import Papers.arxiv_2505_17314.EvenSubroutine

import CslibFrontier.Computability.WordRAM.CountingLoop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Odd-Memory Preprocessing, Non-Increasing Bucket Sort, and Evaluators for Theorem 4.3(2)

Provides the closed-form rank bijection for non-increasing counting sort (`countingSortRank`), the
odd-memory workspace layout (`QuadSlots`), and unrolled node/cross-weight `Cslib.WordRAM`
evaluators (`quadNodeWeightCode`, `quadCrossEdgeCode`) for Theorem 4.3(2)
(`article.tex:174, 480, 895–943`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_17314

open Cslib Cslib.WordRAM Finset PaperLib PaperLib.BooleanFunction

/-! ### 1. Closed-Form Rank Bijection for Non-Increasing Counting Sort -/

/-- Closed-form non-increasing counting-sort rank of `c : Fin N` under key `f : ℕ → ℕ`:
`#{i < N : f c < f i} + #{i < c : f i = f c}`. -/
@[expose] def countingSortRankVal (N : ℕ) (f : ℕ → ℕ) (c : ℕ) : ℕ :=
  ((List.range N).filter (fun i ↦ decide (f c < f i))).length +
    ((List.range c).filter (fun i ↦ decide (f i = f c))).length

private lemma length_filter_range_eq_card (N : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((List.range N).filter (fun i ↦ decide (p i))).length =
      ((Finset.range N).filter p).card := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1; ext x; simp

/-- `countingSortRankVal N f c.val` is strictly less than `N`. -/
theorem countingSortRankVal_lt {N : ℕ} (f : ℕ → ℕ) (c : Fin N) :
    countingSortRankVal N f c.val < N := by
  let S1 := (Finset.range N).filter fun i ↦ f c.val < f i
  let S2 := (Finset.range c.val).filter fun i ↦ f i = f c.val
  have hc1 : ((List.range N).filter (fun i ↦ decide (f c.val < f i))).length = S1.card :=
    length_filter_range_eq_card N (fun i ↦ f c.val < f i)
  have hc2 : ((List.range c.val).filter (fun i ↦ decide (f i = f c.val))).length = S2.card :=
    length_filter_range_eq_card c.val (fun i ↦ f i = f c.val)
  have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
    have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2; omega
  have hsub : insert c.val (S1 ∪ S2) ⊆ Finset.range N := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxu
    · exact Finset.mem_range.mpr c.isLt
    · rcases Finset.mem_union.mp hxu with h1 | h2
      · exact (Finset.mem_filter.mp h1).1
      · exact Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp (Finset.mem_filter.mp h2).1)
          c.isLt)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [S1, S2]), Finset.card_union_of_disjoint hdisj,
    Finset.card_range] at hle
  dsimp only [countingSortRankVal]; omega

/-- Closed-form non-increasing counting-sort rank as a map `Fin N → Fin N`. -/
@[expose] def countingSortRank (N : ℕ) (f : ℕ → ℕ) (c : Fin N) : Fin N :=
  ⟨countingSortRankVal N f c.val, countingSortRankVal_lt f c⟩

private lemma countingSortRank_lt_of_gt {N : ℕ} (f : ℕ → ℕ) {c₁ c₂ : Fin N}
    (hgt : f c₂.val < f c₁.val) :
    countingSortRank N f c₁ < countingSortRank N f c₂ := by
  let S1 := (Finset.range N).filter fun i ↦ f c₁.val < f i
  let S2 := (Finset.range c₁.val).filter fun i ↦ f i = f c₁.val
  let T1 := (Finset.range N).filter fun i ↦ f c₂.val < f i
  have hc1 := length_filter_range_eq_card N (fun i ↦ f c₁.val < f i)
  have hc2 := length_filter_range_eq_card c₁.val (fun i ↦ f i = f c₁.val)
  have ht1 := length_filter_range_eq_card N (fun i ↦ f c₂.val < f i)
  have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hsub : insert c₁.val (S1 ∪ S2) ⊆ T1 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxu
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr c₁.isLt, hgt⟩
    · rcases Finset.mem_union.mp hxu with h1 | h2
      · obtain ⟨hr, hf⟩ := Finset.mem_filter.mp h1
        exact Finset.mem_filter.mpr ⟨hr, lt_trans hgt hf⟩
      · obtain ⟨hr, hf⟩ := Finset.mem_filter.mp h2
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hr) c₁.isLt), hf.symm ▸ hgt⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [S1, S2]), Finset.card_union_of_disjoint hdisj] at hle
  refine Fin.lt_def.mpr ?_
  dsimp only [countingSortRank, countingSortRankVal]; dsimp only [S1, S2, T1] at hle; omega

private lemma countingSortRank_lt_of_eq {N : ℕ} (f : ℕ → ℕ) {c₁ c₂ : Fin N}
    (heq : f c₁.val = f c₂.val) (hlt : c₁ < c₂) :
    countingSortRank N f c₁ < countingSortRank N f c₂ := by
  let S2 := (Finset.range c₁.val).filter fun i ↦ f i = f c₁.val
  let T2 := (Finset.range c₂.val).filter fun i ↦ f i = f c₂.val
  have hc2 := length_filter_range_eq_card c₁.val (fun i ↦ f i = f c₁.val)
  have ht2 := length_filter_range_eq_card c₂.val (fun i ↦ f i = f c₂.val)
  have hsub : insert c₁.val S2 ⊆ T2 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Fin.lt_def.mp hlt), heq⟩
    · obtain ⟨hr, hf⟩ := Finset.mem_filter.mp hx2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hr) (Fin.lt_def.mp hlt)),
         hf.trans heq⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [S2])] at hle
  have h1_eq : ((List.range N).filter (fun i ↦ decide (f c₁.val < f i))) =
      ((List.range N).filter (fun i ↦ decide (f c₂.val < f i))) := by simp only [heq]
  refine Fin.lt_def.mpr ?_
  dsimp only [countingSortRank, countingSortRankVal]; rw [h1_eq]; dsimp only [S2, T2] at hle; omega

/-- `countingSortRank N f` is bijective on `Fin N`, and sorting by `countingSortRank N f` arranges
all `N` elements in non-increasing order of `f`. -/
theorem countingSortRank_bijective_and_antitone {N : ℕ} (f : ℕ → ℕ) :
    Function.Bijective (countingSortRank N f) ∧
    ∀ c₁ c₂ : Fin N, countingSortRank N f c₁ ≤ countingSortRank N f c₂ → f c₂.val ≤ f c₁.val := by
  have hinj : Function.Injective (countingSortRank N f) := fun c₁ c₂ hEq ↦ by
    rcases lt_trichotomy (f c₁.val) (f c₂.val) with hlt_f | heq_f | hgt_f
    · exact absurd hEq (ne_of_gt (countingSortRank_lt_of_gt f hlt_f))
    · rcases lt_trichotomy c₁ c₂ with hlt_c | rfl | hgt_c
      · exact absurd hEq (ne_of_lt (countingSortRank_lt_of_eq f heq_f hlt_c))
      · rfl
      · exact absurd hEq (ne_of_gt (countingSortRank_lt_of_eq f heq_f.symm hgt_c))
    · exact absurd hEq (ne_of_lt (countingSortRank_lt_of_gt f hgt_f))
  refine ⟨(Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩, fun c₁ c₂ hle ↦ ?_⟩
  by_contra hnot
  have hgt : f c₁.val < f c₂.val := Nat.lt_of_not_le hnot
  exact not_lt_of_ge hle (countingSortRank_lt_of_gt f hgt)

/-! ### 3. Outer Register Bank `quadBank` and Odd-Memory Slot Map `QuadSlots` -/

/-- Total outer work-register count `40 + max (familyMaxArity F) 2 + 2 * k`. -/
abbrev quadWorkRegs (F : ConstraintFamily) (k : ℕ) : ℕ :=
  40 + max (familyMaxArity F) 2 + 2 * k

/-- Total bank size `3 + quadWorkRegs F k` (`0=rSubRes, 1=rOddBase, 2=rCont, 3..=work`). -/
abbrev quadBankSize (F : ConstraintFamily) (k : ℕ) : ℕ :=
  3 + quadWorkRegs F k

/-- `quadWorkRegs F k` is strictly positive. -/
theorem quadWorkRegs_pos (F : ConstraintFamily) (k : ℕ) : 0 < quadWorkRegs F k := by
  dsimp only [quadWorkRegs]; omega

/-- Closed-form arithmetic formula for `quadBankSize F k`. -/
theorem quadBankSize_eq_add (F : ConstraintFamily) (k : ℕ) :
    quadBankSize F k = 43 + max (familyMaxArity F) 2 + 2 * k := by
  dsimp only [quadBankSize, quadWorkRegs]; omega

/-- Register-index bound into `quadBankSize F k` from `i < 45 + 2 * k`. -/
theorem lt_quadBankSize {F : ConstraintFamily} {k i : ℕ} (hi : i < 45 + 2 * k) :
    i < quadBankSize F k :=
  lt_of_lt_of_le hi (by dsimp only [quadBankSize, quadWorkRegs]; omega)

/-- Shorthand register index `Fin (quadBankSize F k)` from `i < 45 + 2 * k`. -/
abbrev qR {F : ConstraintFamily} {k : ℕ} (i : ℕ) (h : i < 45 + 2 * k := by omega) :
    Fin (quadBankSize F k) :=
  ⟨i, lt_quadBankSize h⟩

/-- Embedding `Fin (quadBankSize F k) ↪ Fin (r_mm + 8 + quadWorkRegs F k)` mapping `0 ↦ r_mm + 4`,
`1 ↦ r_mm + 6`, `2 ↦ r_mm + 7`, and `3 + j ↦ r_mm + 8 + j` (avoiding `rTmp = r_mm + 2`,
`rLogPtr = r_mm + 3`, and `rInpLen = r_mm + 5`). -/
@[expose] def quadBank {F : ConstraintFamily} {k : ℕ} (r_mm : ℕ)
    (i : Fin (quadBankSize F k)) : Fin (r_mm + 8 + quadWorkRegs F k) :=
  if _h0 : i.val = 0 then ⟨r_mm + 4, by omega⟩
  else if _h1 : i.val = 1 then ⟨r_mm + 6, by omega⟩
  else if _h2 : i.val = 2 then ⟨r_mm + 7, by omega⟩
  else ⟨r_mm + 8 + (i.val - 3), by have := i.isLt; dsimp only [quadBankSize] at this; omega⟩

/-- `quadBank r_mm` is injective and misses `r_mm + 2`, `r_mm + 3`, and `r_mm + 5`. -/
theorem quadBank_injective_and_disjoint {F : ConstraintFamily} {k : ℕ} (r_mm : ℕ) :
    Function.Injective (quadBank (F := F) (k := k) r_mm) ∧
    (∀ i, (quadBank (F := F) (k := k) r_mm i).val ≠ r_mm + 2) ∧
    (∀ i, (quadBank (F := F) (k := k) r_mm i).val ≠ r_mm + 3) ∧
    (∀ i, (quadBank (F := F) (k := k) r_mm i).val ≠ r_mm + 5) := by
  refine ⟨fun a b hEq ↦ Fin.ext ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hv : (quadBank (F := F) (k := k) r_mm a).val =
        (quadBank (F := F) (k := k) r_mm b).val := congrArg Fin.val hEq
    dsimp only [quadBank] at hv
    split_ifs at hv <;> dsimp only at hv <;> omega
  · dsimp only [quadBank]; split_ifs <;> dsimp only <;> omega
  · dsimp only [quadBank]; split_ifs <;> dsimp only <;> omega
  · dsimp only [quadBank]; split_ifs <;> dsimp only <;> omega

/-- Static odd-memory slot offsets (indexed from `oddStart = 2 * (inpLen + 1 + 2*(n+1)^2) + 1`,
where slot `s` maps to odd physical address `oddStart + 2 * s`). -/
structure QuadSlots where
  /-- Base slot `0` of `posCell` (`(n + 1)^2` entries). -/
  posCell : ℕ
  /-- Base slot of `negCell` (`(n + 1)^2` entries). -/
  negCell : ℕ
  /-- Base slot of `ordCode1` (`N1` entries). -/
  code1 : ℕ
  /-- Base slot of `ordValid1` (`N1` entries). -/
  val1 : ℕ
  /-- Base slot of `ordNW1` (`N1` entries). -/
  nw1 : ℕ
  /-- Base slot of `ordCode2` (`N2` entries). -/
  code2 : ℕ
  /-- Base slot of `ordValid2` (`N2` entries). -/
  val2 : ℕ
  /-- Base slot of `ordNW2` (`N2` entries). -/
  nw2 : ℕ
  /-- Base slot of `ordCode3` (`N3` entries). -/
  code3 : ℕ
  /-- Base slot of `ordValid3` (`N3` entries). -/
  val3 : ℕ
  /-- Base slot of `ordNW3` (`N3` entries). -/
  nw3 : ℕ
  /-- Base slot of `prevBoxes.1` (`D_cap` entries). -/
  prev1 : ℕ
  /-- Base slot of `prevBoxes.2.1` (`D_cap` entries). -/
  prev2 : ℕ
  /-- Base slot of `prevBoxes.2.2` (`D_cap` entries). -/
  prev3 : ℕ
  /-- Base slot of `nextBoxes.1` (`D_cap` entries). -/
  next1 : ℕ
  /-- Base slot of `nextBoxes.2.1` (`D_cap` entries). -/
  next2 : ℕ
  /-- Base slot of `nextBoxes.2.2` (`D_cap` entries). -/
  next3 : ℕ
  /-- Base slot of `diagSeen` (`D_cap` entries). -/
  diagSeen : ℕ
  /-- Base slot of `diagShift` (`D_cap` entries). -/
  diagShift : ℕ
  /-- Base slot of `diagBox.1` (`D_cap` entries). -/
  diagB1 : ℕ
  /-- Base slot of `diagBox.2.1` (`D_cap` entries). -/
  diagB2 : ℕ
  /-- Base slot of `diagBox.2.2` (`D_cap` entries). -/
  diagB3 : ℕ
  /-- Base slot of `activeSlots` (`D_cap` entries). -/
  active : ℕ
  /-- Base slot of sorting scratch space (used only during `initCode`). -/
  sortScratch : ℕ
  /-- Total odd slots reserved below `oddLogBase`. -/
  totalSlots : ℕ

/-- Canonical slot layout for `(n, m, P, k)`. -/
@[expose, simps] def mkQuadSlots (n m P k : ℕ) : QuadSlots :=
  let cSz := (n + 1) ^ 2
  let N1 := P ^ quadA1 k; let N2 := P ^ quadA2 k; let N3 := P ^ quadA3 k
  let D_cap := N2 * N3 + N1 * N3 + N1 * N2
  let B1 := 2 * quadNodeShift m (quadA1 k) + 2
  let B2 := 2 * quadNodeShift m (quadA2 k) + 2
  let B3 := 2 * quadNodeShift m (quadA3 k) + 2
  let c1 := 2 * cSz; let c2 := c1 + 3 * N1; let c3 := c2 + 3 * N2
  let p1 := c3 + 3 * N3; let nx1 := p1 + 3 * D_cap; let ds := nx1 + 3 * D_cap
  let db1 := ds + 2 * D_cap; let act := db1 + 3 * D_cap; let scr := act + D_cap
  { posCell := 0, negCell := cSz
    code1 := c1, val1 := c1 + N1, nw1 := c1 + 2 * N1
    code2 := c2, val2 := c2 + N2, nw2 := c2 + 2 * N2
    code3 := c3, val3 := c3 + N3, nw3 := c3 + 2 * N3
    prev1 := p1, prev2 := p1 + D_cap, prev3 := p1 + 2 * D_cap
    next1 := nx1, next2 := nx1 + D_cap, next3 := nx1 + 2 * D_cap
    diagSeen := ds, diagShift := ds + D_cap
    diagB1 := db1, diagB2 := db1 + D_cap, diagB3 := db1 + 2 * D_cap
    active := act, sortScratch := scr
    totalSlots := scr + (N1 + 2 * B1) + (N2 + 2 * B2) + (N3 + 2 * B3) + 4 }

/-! ### 4. Odd-Slot Read/Write Primitives and Unrolled Weight/Edge Evaluators -/

/-- Read `mem[regs rOddStart + 2 * regs rSlot]` into `rDst` using scratch `rTmp`. -/
@[expose] def oddReadCode {R : ℕ} (rDst rOddStart rSlot rTmp : Fin R) : Code .standard R :=
  .seq (.op (.bin .add rTmp rSlot rSlot)) <|
  .seq (.op (.bin .add rTmp rOddStart rTmp)) <|
  .op (.load rDst rTmp)

/-- Write `regs rVal` to `mem[regs rOddStart + 2 * regs rSlot]` using scratch `rTmp`. -/
@[expose] def oddWriteCode {R : ℕ} (rOddStart rSlot rVal rTmp : Fin R) : Code .standard R :=
  .seq (.op (.bin .add rTmp rSlot rSlot)) <|
  .seq (.op (.bin .add rTmp rOddStart rTmp)) <|
  .op (.store rTmp rVal)

/-- Execution certificate for `oddReadCode`. -/
theorem exec_oddReadCode {R w : ℕ} (rDst rOddStart rSlot rTmp : Fin R)
    (hot : rOddStart ≠ rTmp) (x : Data R)
    (hfit : Fits w (x.regs rOddStart + 2 * x.regs rSlot)) :
    ∃ y : Data R,
      ExecWithin w (oddReadCode rDst rOddStart rSlot rTmp) x y 3 ∧
      y.mem = x.mem ∧
      y.regs rDst = x.mem (x.regs rOddStart + 2 * x.regs rSlot) ∧
      ∀ reg : Fin R, reg ≠ rDst → reg ≠ rTmp → y.regs reg = x.regs reg := by
  let s1 := x.set rTmp (x.regs rSlot + x.regs rSlot)
  let s2 := s1.set rTmp (x.regs rOddStart + (x.regs rSlot + x.regs rSlot))
  let y := s2.set rDst (x.mem (x.regs rOddStart + 2 * x.regs rSlot))
  have e1 : ExecWithin w (.op (.bin .add rTmp rSlot rSlot)) x s1 1 :=
    ExecWithin.bin (by simpa [BinOp.eval] using hfit.of_le (by omega))
  have e2 : ExecWithin w (.op (.bin .add rTmp rOddStart rTmp)) s1 s2 1 := by
    have hev : BinOp.add.eval (s1.regs rOddStart) (s1.regs rTmp) =
        x.regs rOddStart + (x.regs rSlot + x.regs rSlot) := by
      simp [s1, Function.update_of_ne hot, BinOp.eval]
    have hf : Fits w (BinOp.add.eval (s1.regs rOddStart) (s1.regs rTmp)) := by
      rw [hev]; exact hfit.of_le (by omega)
    simpa only [s2, hev] using (ExecWithin.bin hf : ExecWithin w _ s1 _ 1)
  have e3 : ExecWithin (B := .standard) w (.op (.load rDst rTmp)) s2 y 1 := by
    have hm : s2.mem (s2.regs rTmp) = x.mem (x.regs rOddStart + 2 * x.regs rSlot) := by
      simp only [s2, s1, Data.set_mem, Data.set_regs, Function.update_self]
      congr 1; omega
    rw [show y = s2.set rDst (s2.mem (s2.regs rTmp)) by rw [hm]]
    exact ExecWithin.load
  exact ⟨y, e1.seq (e2.seq e3), rfl, by simp [y],
    fun reg hd ht ↦ by simp [y, s2, s1, Function.update_of_ne hd, Function.update_of_ne ht]⟩

/-- Execution certificate for `oddWriteCode`. -/
theorem exec_oddWriteCode {R w : ℕ} (rOddStart rSlot rVal rTmp : Fin R)
    (hot : rOddStart ≠ rTmp) (hvt : rVal ≠ rTmp) (x : Data R)
    (hfit : Fits w (x.regs rOddStart + 2 * x.regs rSlot)) :
    ∃ y : Data R,
      ExecWithin w (oddWriteCode rOddStart rSlot rVal rTmp) x y 3 ∧
      y.mem = Function.update x.mem (x.regs rOddStart + 2 * x.regs rSlot) (x.regs rVal) ∧
      ∀ reg : Fin R, reg ≠ rTmp → y.regs reg = x.regs reg := by
  let addr := x.regs rOddStart + 2 * x.regs rSlot
  let s1 := x.set rTmp (x.regs rSlot + x.regs rSlot)
  let s2 := s1.set rTmp addr
  let y := s2.write addr (x.regs rVal)
  have e1 : ExecWithin w (.op (.bin .add rTmp rSlot rSlot)) x s1 1 :=
    ExecWithin.bin (by simpa [BinOp.eval] using hfit.of_le (by omega))
  have e2 : ExecWithin w (.op (.bin .add rTmp rOddStart rTmp)) s1 s2 1 := by
    have hev : BinOp.add.eval (s1.regs rOddStart) (s1.regs rTmp) = addr := by
      simp only [s1, Data.set_regs, Function.update_of_ne hot, Function.update_self, BinOp.eval,
        addr]
      omega
    have hf : Fits w (BinOp.add.eval (s1.regs rOddStart) (s1.regs rTmp)) := by
      rw [hev]; exact hfit
    simpa only [s2, hev] using (ExecWithin.bin hf : ExecWithin w _ s1 _ 1)
  have e3 : ExecWithin (B := .standard) w (.op (.store rTmp rVal)) s2 y 1 := by
    have ha : s2.regs rTmp = addr := by simp [s2]
    have hv : s2.regs rVal = x.regs rVal := by simp [s2, s1, Function.update_of_ne hvt]
    rw [show y = s2.write (s2.regs rTmp) (s2.regs rVal) by rw [ha, hv]]
    exact ExecWithin.store
  exact ⟨y, e1.seq (e2.seq e3), rfl,
    fun reg ht ↦ by simp [y, s2, s1, Function.update_of_ne ht]⟩

/-- Address computed by one register-pair specification `(rA, optRB)` in `accumOddCellsCode`. -/
@[expose] def accumSpecAddr {R : ℕ} (x : Data R) (n : ℕ) (p : Fin R × Option (Fin R)) : ℕ :=
  x.regs p.1 + (n + 1) * (p.2.elim n x.regs)

/-- Unrolled accumulator summing `posCell[addr]` and `negCell[addr]` from odd slots `0` and
`(n + 1)^2` over a list of register-pair specifications `(rA, optRB)` (`addr = accumSpecAddr`). -/
def accumOddCellsCode {R : ℕ} (rN rOddStart rPosAcc rNegAcc rB1 rC2 rSlot rVal rTmp : Fin R) :
    List (Fin R × Option (Fin R)) → Code .standard R
  | [] => .op (.copy rTmp rTmp)
  | (rU, optV) :: rest =>
    let rRhs := optV.getD rN
    .seq (accumOddCellsCode rN rOddStart rPosAcc rNegAcc rB1 rC2 rSlot rVal rTmp rest) <|
    .seq (.op (.bin .mul rSlot rB1 rRhs)) <|
    .seq (.op (.bin .add rSlot rU rSlot)) <|
    .seq (oddReadCode rVal rOddStart rSlot rTmp) <|
    .seq (.op (.bin .add rPosAcc rPosAcc rVal)) <|
    .seq (.op (.bin .add rSlot rC2 rSlot)) <|
    .seq (oddReadCode rVal rOddStart rSlot rTmp) <|
    .op (.bin .add rNegAcc rNegAcc rVal)

private lemma list_map_sum_le_mul {α : Type*} (l : List α) (g : α → ℕ) (M : ℕ)
    (h : ∀ x ∈ l, g x ≤ M) : (l.map g).sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have h1 := h hd List.mem_cons_self
    have h2 := ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    omega

private lemma list_map_sum_eq_finset_sum {α : Type*} [DecidableEq α] {l : List α}
    (hl : l.Nodup) (g : α → ℕ) : (l.map g).sum = ∑ x ∈ l.toFinset, g x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    have ha : a ∉ t.toFinset := by simpa using hl.1
    rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert ha, ih hl.2]

private lemma list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun x ↦ (f x).sum).sum := by
  induction l with | nil => rfl | cons a t ih => simp [ih]

private lemma exec_accumOddCellsCode {F : ConstraintFamily} {k w n : ℕ}
    (posCell negCell : ℕ → ℕ) (oddStart maxCell maxSum : ℕ)
    (hcell_le : ∀ addr < (n + 1) ^ 2, posCell addr ≤ maxCell ∧ negCell addr ≤ maxCell)
    (specs : List (Fin (quadBankSize F k) × Option (Fin (quadBankSize F k))))
    (hspecs_regs : ∀ p ∈ specs, 43 ≤ p.1.val ∧ ∀ rV, p.2 = some rV → 43 ≤ rV.val)
    (x : Data (quadBankSize F k))
    (hx_u_lt : ∀ p ∈ specs, x.regs p.1 < n ∧ ∀ rV, p.2 = some rV → x.regs rV < n)
    (hr_n : x.regs ⟨4, lt_quadBankSize (by omega)⟩ = n)
    (hr_os : x.regs ⟨6, lt_quadBankSize (by omega)⟩ = oddStart)
    (hr_b1 : x.regs ⟨30, lt_quadBankSize (by omega)⟩ = n + 1)
    (hr_c2 : x.regs ⟨31, lt_quadBankSize (by omega)⟩ = (n + 1) ^ 2)
    (hmem_pos : ∀ addr < (n + 1) ^ 2, x.mem (oddStart + 2 * addr) = posCell addr)
    (hmem_neg : ∀ addr < (n + 1) ^ 2, x.mem (oddStart + 2 * ((n + 1) ^ 2 + addr)) = negCell addr)
    (hpos_le : x.regs ⟨28, lt_quadBankSize (by omega)⟩ + specs.length * maxCell ≤ maxSum)
    (hneg_le : x.regs ⟨29, lt_quadBankSize (by omega)⟩ + specs.length * maxCell ≤ maxSum)
    (hfit : Fits w (oddStart + 4 * (n + 1) ^ 2 + maxSum + 10)) :
    let R := quadBankSize F k
    ∃ y : Data R,
      ExecWithin w
        (accumOddCellsCode (qR 4) (qR 6) (qR 28) (qR 29) (qR 30) (qR 31) (qR 32) (qR 33) (qR 34)
          specs)
        x y (12 * specs.length + 1) ∧
      y.mem = x.mem ∧
      y.regs (qR 28) = x.regs (qR 28) + (specs.map fun p ↦ posCell (accumSpecAddr x n p)).sum ∧
      y.regs (qR 29) = x.regs (qR 29) + (specs.map fun p ↦ negCell (accumSpecAddr x n p)).sum ∧
      ∀ reg : Fin R, reg.val ∉ ({28, 29, 32, 33, 34} : Finset ℕ) → y.regs reg = x.regs reg := by
  intro R
  have hb_fits : ∀ v ≤ oddStart + 4 * (n + 1) ^ 2 + maxSum + 10, Fits w v :=
    fun _ hv ↦ hfit.of_le hv
  let rN : Fin R := ⟨4, lt_quadBankSize (by omega)⟩
  let rOddStart : Fin R := ⟨6, lt_quadBankSize (by omega)⟩
  let rPosAcc : Fin R := ⟨28, lt_quadBankSize (by omega)⟩
  let rNegAcc : Fin R := ⟨29, lt_quadBankSize (by omega)⟩
  let rB1 : Fin R := ⟨30, lt_quadBankSize (by omega)⟩
  let rC2 : Fin R := ⟨31, lt_quadBankSize (by omega)⟩
  let rSlot : Fin R := ⟨32, lt_quadBankSize (by omega)⟩
  let rVal : Fin R := ⟨33, lt_quadBankSize (by omega)⟩
  let rTmp : Fin R := ⟨34, lt_quadBankSize (by omega)⟩
  have hne_reg (a b : Fin R) (h : a.val ≠ b.val) : a ≠ b := fun e ↦ h (congrArg Fin.val e)
  induction specs with
  | nil =>
    let y := x.set rTmp (x.regs rTmp)
    have hne1 := hne_reg rPosAcc rTmp (by dsimp only [rPosAcc, rTmp]; omega)
    have hne2 := hne_reg rNegAcc rTmp (by dsimp only [rNegAcc, rTmp]; omega)
    refine ⟨y, ExecWithin.copy, rfl,
      by change y.regs rPosAcc = x.regs rPosAcc + 0; simp [y, Function.update_of_ne hne1],
      by change y.regs rNegAcc = x.regs rNegAcc + 0; simp [y, Function.update_of_ne hne2],
      fun reg hnot ↦ ?_⟩
    have hne : reg ≠ rTmp := fun e ↦ hnot (by rw [e]; simp [rTmp])
    simp [y, Function.update_of_ne hne]
  | cons p rest ih =>
    rcases p with ⟨rU, optV⟩
    simp only [List.length_cons] at hpos_le hneg_le ⊢
    have hmul_c : (rest.length + 1) * maxCell = rest.length * maxCell + maxCell := by ring
    obtain ⟨z, ez, hz_mem, hz_pos, hz_neg, hz_f⟩ := ih
      (fun q hq ↦ hspecs_regs q (List.mem_cons_of_mem _ hq))
      (fun q hq ↦ hx_u_lt q (List.mem_cons_of_mem _ hq))
      (by omega) (by omega)
    change x.regs rN = n at hr_n
    change x.regs rOddStart = oddStart at hr_os
    change x.regs rB1 = n + 1 at hr_b1
    change x.regs rC2 = (n + 1) ^ 2 at hr_c2
    change x.regs rPosAcc + (rest.length + 1) * maxCell ≤ maxSum at hpos_le
    change x.regs rNegAcc + (rest.length + 1) * maxCell ≤ maxSum at hneg_le
    have hp_regs := hspecs_regs (rU, optV) List.mem_cons_self
    have hp_lt := hx_u_lt (rU, optV) List.mem_cons_self
    dsimp only at hp_regs hp_lt
    let rRhs : Fin R := optV.getD rN
    let rhsVal : ℕ := optV.elim n x.regs
    have hrhs_le_n : rhsVal ≤ n := by
      cases optV with
      | none => exact le_rfl
      | some rV => exact Nat.le_of_lt (hp_lt.2 rV rfl)
    have hz_rhs : z.regs rRhs = rhsVal := by
      cases optV with
      | none => exact (hz_f rN (by simp [rN])).trans hr_n
      | some rV =>
        have h43 := hp_regs.2 rV rfl
        exact hz_f rV (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
    have hz_u : z.regs rU = x.regs rU := by
      have h43 := hp_regs.1
      exact hz_f rU (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
    have hz_b1 : z.regs rB1 = n + 1 := (hz_f rB1 (by simp [rB1])).trans hr_b1
    have hz_c2 : z.regs rC2 = (n + 1) ^ 2 := (hz_f rC2 (by simp [rC2])).trans hr_c2
    have hz_os : z.regs rOddStart = oddStart := (hz_f rOddStart (by simp [rOddStart])).trans hr_os
    let addr := x.regs rU + (n + 1) * rhsVal
    have haddr_lt : addr < (n + 1) ^ 2 := by
      have hu_lt := hp_lt.1
      calc x.regs rU + (n + 1) * rhsVal
          < (n + 1) + (n + 1) * rhsVal := Nat.add_lt_add_right (by omega) _
        _ = (n + 1) * (rhsVal + 1) := by ring
        _ ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by omega))
        _ = (n + 1) ^ 2 := (sq (n + 1)).symm
    have haddr_of_mem : ∀ q ∈ rest, accumSpecAddr x n q < (n + 1) ^ 2 := fun q hq ↦ by
      have hq_lt := hx_u_lt q (List.mem_cons_of_mem _ hq)
      have hqr_le : q.2.elim n x.regs ≤ n := by
        cases hq2 : q.2 with
        | none => exact le_rfl
        | some rV => exact Nat.le_of_lt (hq_lt.2 rV hq2)
      dsimp only [accumSpecAddr]
      calc x.regs q.1 + (n + 1) * q.2.elim n x.regs
          < (n + 1) + (n + 1) * q.2.elim n x.regs :=
            Nat.add_lt_add_right (by have := hq_lt.1; omega) _
        _ = (n + 1) * (q.2.elim n x.regs + 1) := by ring
        _ ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by omega))
        _ = (n + 1) ^ 2 := (sq (n + 1)).symm
    have hsum_pos_rest :
        (rest.map fun q ↦ posCell (accumSpecAddr x n q)).sum ≤ rest.length * maxCell :=
      list_map_sum_le_mul rest (fun q ↦ posCell (accumSpecAddr x n q)) maxCell
        fun q hq ↦ (hcell_le _ (haddr_of_mem q hq)).1
    have hsum_neg_rest :
        (rest.map fun q ↦ negCell (accumSpecAddr x n q)).sum ≤ rest.length * maxCell :=
      list_map_sum_le_mul rest (fun q ↦ negCell (accumSpecAddr x n q)) maxCell
        fun q hq ↦ (hcell_le _ (haddr_of_mem q hq)).2
    let z1 := z.set rSlot ((n + 1) * rhsVal)
    let z2 := z1.set rSlot addr
    have e1 : ExecWithin w (.op (.bin .mul rSlot rB1 rRhs)) z z1 1 := by
      have hev : BinOp.mul.eval (z.regs rB1) (z.regs rRhs) = (n + 1) * rhsVal := by
        simp [hz_b1, hz_rhs, BinOp.eval]
      have hf : Fits w (BinOp.mul.eval (z.regs rB1) (z.regs rRhs)) := by
        rw [hev]
        have hmul_le : (n + 1) * rhsVal ≤ (n + 1) ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul_left (n + 1) (by omega)
        exact hb_fits _ (by omega)
      simpa only [z1, hev] using (ExecWithin.bin hf : ExecWithin w _ z _ 1)
    have h43_u := hp_regs.1
    have hrU_ne_slot : rU ≠ rSlot := hne_reg rU rSlot (by dsimp only [rSlot]; omega)
    have e2 : ExecWithin w (.op (.bin .add rSlot rU rSlot)) z1 z2 1 := by
      have hev : BinOp.add.eval (z1.regs rU) (z1.regs rSlot) = addr := by
        simp [z1, Function.update_of_ne hrU_ne_slot, hz_u, BinOp.eval, addr]
      have hf : Fits w (BinOp.add.eval (z1.regs rU) (z1.regs rSlot)) := by
        rw [hev]; exact hb_fits _ (by omega)
      simpa only [z2, hev] using (ExecWithin.bin hf : ExecWithin w _ z1 _ 1)
    have hz2_os : z2.regs rOddStart = oddStart := by
      simp [z2, z1,
        Function.update_of_ne (hne_reg rOddStart rSlot (by dsimp only [rOddStart, rSlot]; omega)),
        hz_os]
    have hz2_sl : z2.regs rSlot = addr := by simp [z2]
    obtain ⟨z3, ez3, hz3_mem, hz3_val, hz3_f⟩ :=
      exec_oddReadCode (w := w) rVal rOddStart rSlot rTmp
        (hne_reg rOddStart rTmp (by dsimp only [rOddStart, rTmp]; omega)) z2
        (hb_fits _ (by rw [hz2_os, hz2_sl]; omega))
    have hz3_val_eq : z3.regs rVal = posCell addr := by
      rw [hz3_val, hz2_os, hz2_sl]; simp [z2, z1, hz_mem, hmem_pos addr haddr_lt]
    have hz3_pa : z3.regs rPosAcc = z.regs rPosAcc := by
      rw [hz3_f rPosAcc (hne_reg rPosAcc rVal (by dsimp only [rPosAcc, rVal]; omega))
        (hne_reg rPosAcc rTmp (by dsimp only [rPosAcc, rTmp]; omega))]
      simp [z2, z1,
        Function.update_of_ne (hne_reg rPosAcc rSlot (by dsimp only [rPosAcc, rSlot]; omega))]
    let z4 := z3.set rPosAcc (z.regs rPosAcc + posCell addr)
    have e4 : ExecWithin w (.op (.bin .add rPosAcc rPosAcc rVal)) z3 z4 1 := by
      have hev : BinOp.add.eval (z3.regs rPosAcc) (z3.regs rVal) =
          z.regs rPosAcc + posCell addr := by
        simp [hz3_pa, hz3_val_eq, BinOp.eval]
      have hf : Fits w (BinOp.add.eval (z3.regs rPosAcc) (z3.regs rVal)) := by
        rw [hev]
        have hc := (hcell_le addr haddr_lt).1
        change z.regs rPosAcc = x.regs rPosAcc + _ at hz_pos
        exact hb_fits _ (by omega)
      simpa only [z4, hev] using (ExecWithin.bin hf : ExecWithin w _ z3 _ 1)
    let z5 := z4.set rSlot ((n + 1) ^ 2 + addr)
    have e5 : ExecWithin w (.op (.bin .add rSlot rC2 rSlot)) z4 z5 1 := by
      have hc2_z4 : z4.regs rC2 = (n + 1) ^ 2 := by
        simp only [z4, Data.set_regs,
          Function.update_of_ne (hne_reg rC2 rPosAcc (by dsimp only [rC2, rPosAcc]; omega))]
        rw [hz3_f rC2 (hne_reg rC2 rVal (by dsimp only [rC2, rVal]; omega))
          (hne_reg rC2 rTmp (by dsimp only [rC2, rTmp]; omega))]
        simp [z2, z1,
          Function.update_of_ne (hne_reg rC2 rSlot (by dsimp only [rC2, rSlot]; omega)), hz_c2]
      have hsl_z4 : z4.regs rSlot = addr := by
        simp only [z4, Data.set_regs,
          Function.update_of_ne (hne_reg rSlot rPosAcc (by dsimp only [rSlot, rPosAcc]; omega))]
        rw [hz3_f rSlot (hne_reg rSlot rVal (by dsimp only [rSlot, rVal]; omega))
          (hne_reg rSlot rTmp (by dsimp only [rSlot, rTmp]; omega))]; exact hz2_sl
      have hev : BinOp.add.eval (z4.regs rC2) (z4.regs rSlot) = (n + 1) ^ 2 + addr := by
        simp [hc2_z4, hsl_z4, BinOp.eval]
      have hf : Fits w (BinOp.add.eval (z4.regs rC2) (z4.regs rSlot)) := by
        rw [hev]; exact hb_fits _ (by omega)
      simpa only [z5, hev] using (ExecWithin.bin hf : ExecWithin w _ z4 _ 1)
    have hz5_os : z5.regs rOddStart = oddStart := by
      simp only [z5, z4, Data.set_regs,
        Function.update_of_ne (hne_reg rOddStart rSlot (by dsimp only [rOddStart, rSlot]; omega)),
        Function.update_of_ne (hne_reg rOddStart rPosAcc
          (by dsimp only [rOddStart, rPosAcc]; omega))]
      rw [hz3_f rOddStart (hne_reg rOddStart rVal (by dsimp only [rOddStart, rVal]; omega))
        (hne_reg rOddStart rTmp (by dsimp only [rOddStart, rTmp]; omega))]; exact hz2_os
    have hz5_sl : z5.regs rSlot = (n + 1) ^ 2 + addr := by simp [z5]
    obtain ⟨z6, ez6, hz6_mem, hz6_val, hz6_f⟩ :=
      exec_oddReadCode (w := w) rVal rOddStart rSlot rTmp
        (hne_reg rOddStart rTmp (by dsimp only [rOddStart, rTmp]; omega)) z5
        (hb_fits _ (by rw [hz5_os, hz5_sl]; omega))
    have hz6_val_eq : z6.regs rVal = negCell addr := by
      rw [hz6_val, hz5_os, hz5_sl]
      simp [z5, z4, hz3_mem, z2, z1, hz_mem, hmem_neg addr haddr_lt]
    have hz6_na : z6.regs rNegAcc = z.regs rNegAcc := by
      rw [hz6_f rNegAcc (hne_reg rNegAcc rVal (by dsimp only [rNegAcc, rVal]; omega))
        (hne_reg rNegAcc rTmp (by dsimp only [rNegAcc, rTmp]; omega))]
      simp only [z5, z4, Data.set_regs,
        Function.update_of_ne (hne_reg rNegAcc rSlot (by dsimp only [rNegAcc, rSlot]; omega)),
        Function.update_of_ne (hne_reg rNegAcc rPosAcc (by dsimp only [rNegAcc, rPosAcc]; omega))]
      rw [hz3_f rNegAcc (hne_reg rNegAcc rVal (by dsimp only [rNegAcc, rVal]; omega))
        (hne_reg rNegAcc rTmp (by dsimp only [rNegAcc, rTmp]; omega))]
      simp [z2, z1,
        Function.update_of_ne (hne_reg rNegAcc rSlot (by dsimp only [rNegAcc, rSlot]; omega))]
    let y := z6.set rNegAcc (z.regs rNegAcc + negCell addr)
    have e7 : ExecWithin w (.op (.bin .add rNegAcc rNegAcc rVal)) z6 y 1 := by
      have hev : BinOp.add.eval (z6.regs rNegAcc) (z6.regs rVal) =
          z.regs rNegAcc + negCell addr := by
        simp [hz6_na, hz6_val_eq, BinOp.eval]
      have hf : Fits w (BinOp.add.eval (z6.regs rNegAcc) (z6.regs rVal)) := by
        rw [hev]
        have hc := (hcell_le addr haddr_lt).2
        change z.regs rNegAcc = x.regs rNegAcc + _ at hz_neg
        exact hb_fits _ (by omega)
      simpa only [y, hev] using (ExecWithin.bin hf : ExecWithin w _ z6 _ 1)
    have eStep := ez.seq (e1.seq (e2.seq (ez3.seq (e4.seq (e5.seq (ez6.seq e7))))))
    refine ⟨y, eStep.mono (by omega),
      by simp [y, hz6_mem, z5, z4, hz3_mem, z2, z1, hz_mem],
      by
        change y.regs rPosAcc = _
        simp only [y, Data.set_regs,
          Function.update_of_ne (hne_reg rPosAcc rNegAcc (by dsimp only [rPosAcc, rNegAcc]; omega))]
        rw [hz6_f rPosAcc (hne_reg rPosAcc rVal (by dsimp only [rPosAcc, rVal]; omega))
          (hne_reg rPosAcc rTmp (by dsimp only [rPosAcc, rTmp]; omega))]
        simp only [z5, z4, Data.set_regs,
          Function.update_of_ne (hne_reg rPosAcc rSlot (by dsimp only [rPosAcc, rSlot]; omega)),
          Function.update_self, List.map_cons, List.sum_cons]
        change z.regs rPosAcc = x.regs rPosAcc + _ at hz_pos
        rw [hz_pos]
        dsimp only [addr, accumSpecAddr, rhsVal]
        change x.regs rPosAcc + _ + _ = x.regs rPosAcc + (_ + _)
        omega,
      by
        change y.regs rNegAcc = _
        simp only [y, Data.set_regs, Function.update_self, List.map_cons, List.sum_cons]
        change z.regs rNegAcc = x.regs rNegAcc + _ at hz_neg
        rw [hz_neg]
        dsimp only [addr, accumSpecAddr, rhsVal]
        change x.regs rNegAcc + _ + _ = x.regs rNegAcc + (_ + _)
        omega,
      fun reg hnot ↦ ?_⟩
    have h28 : reg ≠ rPosAcc := fun e ↦ hnot (by rw [e]; simp [rPosAcc])
    have h29 : reg ≠ rNegAcc := fun e ↦ hnot (by rw [e]; simp [rNegAcc])
    have h32 : reg ≠ rSlot := fun e ↦ hnot (by rw [e]; simp [rSlot])
    have h33 : reg ≠ rVal := fun e ↦ hnot (by rw [e]; simp [rVal])
    have h34 : reg ≠ rTmp := fun e ↦ hnot (by rw [e]; simp [rTmp])
    simp only [y, Data.set_regs, Function.update_of_ne h29]
    rw [hz6_f reg h33 h34]
    simp only [z5, z4, Data.set_regs, Function.update_of_ne h32, Function.update_of_ne h28]
    rw [hz3_f reg h33 h34]
    simp [z2, z1, Function.update_of_ne h32, hz_f reg hnot]

/-- Register-pair address list for `quadNodeWeight` of length `a ≤ k` on `tRegA i = ⟨43 + i, _⟩`. -/
def nodeWeightSpecs (F : ConstraintFamily) (k a : ℕ) (ha : a ≤ k) :
    List (Fin (quadBankSize F k) × Option (Fin (quadBankSize F k))) :=
  let tReg (i : Fin a) : Fin (quadBankSize F k) :=
    ⟨43 + i.val, lt_quadBankSize (by omega)⟩
  ((List.finRange a).map fun i ↦ (tReg i, none)) ++
    ((((List.finRange a).flatMap fun i ↦ (List.finRange a).map fun j ↦ (i, j)).filter
      fun p ↦ decide (p.1 < p.2)).map fun p ↦ (tReg p.1, some (tReg p.2)))

/-- Unrolled `Code .standard` evaluator computing `quadNodeWeight Φ t` into `rOut = ⟨27, _⟩` from
`tRegA 0 .. tRegA (a - 1)` (`a ≤ k`). -/
def quadNodeWeightCode (F : ConstraintFamily) (k a : ℕ) (ha : a ≤ k) :
    Code .standard (quadBankSize F k) :=
  let R := quadBankSize F k
  let rN : Fin R := ⟨4, lt_quadBankSize (by omega)⟩
  let rM : Fin R := ⟨5, lt_quadBankSize (by omega)⟩
  let rOddStart : Fin R := ⟨6, lt_quadBankSize (by omega)⟩
  let rOut : Fin R := ⟨27, lt_quadBankSize (by omega)⟩
  let rPosAcc : Fin R := ⟨28, lt_quadBankSize (by omega)⟩
  let rNegAcc : Fin R := ⟨29, lt_quadBankSize (by omega)⟩
  let rB1 : Fin R := ⟨30, lt_quadBankSize (by omega)⟩
  let rC2 : Fin R := ⟨31, lt_quadBankSize (by omega)⟩
  let rSlot : Fin R := ⟨32, lt_quadBankSize (by omega)⟩
  let rVal : Fin R := ⟨33, lt_quadBankSize (by omega)⟩
  let rTmp : Fin R := ⟨34, lt_quadBankSize (by omega)⟩
  let rOne : Fin R := ⟨24, lt_quadBankSize (by omega)⟩
  .seq (.op (.bin .add rB1 rN rOne)) <|
  .seq (.op (.bin .mul rC2 rB1 rB1)) <|
  .seq (.op (.const rPosAcc 0)) <|
  .seq (.op (.const rNegAcc 0)) <|
  .seq (accumOddCellsCode rN rOddStart rPosAcc rNegAcc rB1 rC2 rSlot rVal rTmp
    (nodeWeightSpecs F k a ha)) <|
  .seq (.op (.const rVal ((a + a * a) * 16))) <|
  .seq (.op (.bin .mul rVal rVal rM)) <|
  .seq (.op (.bin .add rOut rVal rPosAcc)) <|
  .op (.bin .sub rOut rOut rNegAcc)

/-- Execution certificate for `quadNodeWeightCode`. -/
theorem exec_quadNodeWeightCode {F : ConstraintFamily} {k a w : ℕ} (har : familyMaxArity F ≤ 2)
    (ha : a ≤ k) (Φ : CSPInstance F) (t : Fin a → Fin Φ.n) (oddStart : ℕ)
    (x : Data (quadBankSize F k))
    (hr_n : x.regs ⟨4, lt_quadBankSize (by omega)⟩ = Φ.n)
    (hr_m : x.regs ⟨5, lt_quadBankSize (by omega)⟩ = Φ.constraints.length)
    (hr_os : x.regs ⟨6, lt_quadBankSize (by omega)⟩ = oddStart)
    (hr_one : x.regs ⟨24, lt_quadBankSize (by omega)⟩ = 1)
    (ht_regs : ∀ i : Fin a, x.regs ⟨43 + i.val, lt_quadBankSize (by omega)⟩ =
      (t i).val)
    (hmem_pos : ∀ addr < (Φ.n + 1) ^ 2,
      x.mem (oddStart + 2 * addr) = brutePosCell 2 Φ.constraints addr)
    (hmem_neg : ∀ addr < (Φ.n + 1) ^ 2,
      x.mem (oddStart + 2 * ((Φ.n + 1) ^ 2 + addr)) = bruteNegCell 2 Φ.constraints addr)
    (hfit : Fits w (oddStart + 4 * (Φ.n + 1) ^ 2 + 2 * quadNodeShift Φ.constraints.length a +
      (a + a * a) * 16 + 20)) :
    let R := quadBankSize F k
    ∃ y : Data R,
      ExecWithin w (quadNodeWeightCode F k a ha) x y (12 * (a + a * a) + 20) ∧
      y.mem = x.mem ∧
      y.regs ⟨27, lt_quadBankSize (by omega)⟩ = quadNodeWeight Φ t ∧
      ∀ reg : Fin R, reg.val ∉ ({27, 28, 29, 30, 31, 32, 33, 34} : Finset ℕ) →
        y.regs reg = x.regs reg := by
  intro R
  let n := Φ.n
  let m := Φ.constraints.length
  have hb_fits : ∀ v ≤ oddStart + 4 * (n + 1) ^ 2 + 2 * quadNodeShift m a +
      (a + a * a) * 16 + 20, Fits w v := fun _ hv ↦ hfit.of_le hv
  let rN : Fin R := ⟨4, lt_quadBankSize (by omega)⟩
  let rM : Fin R := ⟨5, lt_quadBankSize (by omega)⟩
  let rOddStart : Fin R := ⟨6, lt_quadBankSize (by omega)⟩
  let rOne : Fin R := ⟨24, lt_quadBankSize (by omega)⟩
  let rOut : Fin R := ⟨27, lt_quadBankSize (by omega)⟩
  let rPosAcc : Fin R := ⟨28, lt_quadBankSize (by omega)⟩
  let rNegAcc : Fin R := ⟨29, lt_quadBankSize (by omega)⟩
  let rB1 : Fin R := ⟨30, lt_quadBankSize (by omega)⟩
  let rC2 : Fin R := ⟨31, lt_quadBankSize (by omega)⟩
  let rVal : Fin R := ⟨33, lt_quadBankSize (by omega)⟩
  have hne_reg (a b : Fin R) (h : a.val ≠ b.val) : a ≠ b :=
    fun e ↦ h (congrArg Fin.val e)
  change x.regs rN = n at hr_n
  change x.regs rM = m at hr_m
  change x.regs rOddStart = oddStart at hr_os
  change x.regs rOne = 1 at hr_one
  let s1 := x.set rB1 (n + 1)
  let s2 := s1.set rC2 ((n + 1) ^ 2)
  let s3 := s2.set rPosAcc 0
  let s4 := s3.set rNegAcc 0
  have e1 : ExecWithin w (.op (.bin .add rB1 rN rOne)) x s1 1 := by
    have hev : BinOp.add.eval (x.regs rN) (x.regs rOne) = n + 1 := by
      simp [hr_n, hr_one, BinOp.eval]
    have hf : Fits w (BinOp.add.eval (x.regs rN) (x.regs rOne)) := by
      rw [hev]
      have hle : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by decide) (n + 1)
      exact hb_fits _ (by omega)
    simpa only [s1, hev] using (ExecWithin.bin hf : ExecWithin w _ x _ 1)
  have e2 : ExecWithin w (.op (.bin .mul rC2 rB1 rB1)) s1 s2 1 := by
    have hev : BinOp.mul.eval (s1.regs rB1) (s1.regs rB1) = (n + 1) ^ 2 := by
      simp [s1, BinOp.eval, sq]
    have hf : Fits w (BinOp.mul.eval (s1.regs rB1) (s1.regs rB1)) := by
      rw [hev]; exact hb_fits _ (by omega)
    simpa only [s2, hev] using (ExecWithin.bin hf : ExecWithin w _ s1 _ 1)
  have e3 : ExecWithin (B := .standard) w (.op (.const rPosAcc 0)) s2 s3 1 :=
    ExecWithin.const (fits_zero w)
  have e4 : ExecWithin (B := .standard) w (.op (.const rNegAcc 0)) s3 s4 1 :=
    ExecWithin.const (fits_zero w)
  have hs4_keep : ∀ reg : Fin R, reg.val ∉ ({28, 29, 30, 31} : Finset ℕ) →
      s4.regs reg = x.regs reg := fun reg hnot ↦ by
    have h29 : reg ≠ rNegAcc := fun e ↦ hnot (by rw [e]; simp [rNegAcc])
    have h28 : reg ≠ rPosAcc := fun e ↦ hnot (by rw [e]; simp [rPosAcc])
    have h31 : reg ≠ rC2 := fun e ↦ hnot (by rw [e]; simp [rC2])
    have h30 : reg ≠ rB1 := fun e ↦ hnot (by rw [e]; simp [rB1])
    simp [s4, s3, s2, s1, Function.update_of_ne h29, Function.update_of_ne h28,
      Function.update_of_ne h31, Function.update_of_ne h30]
  have hspecs_len : (nodeWeightSpecs F k a ha).length ≤ a + a * a := by
    dsimp only [nodeWeightSpecs]
    rw [List.length_append, List.length_map, List.length_finRange, List.length_map]
    have hfl : (((List.finRange a).flatMap fun i ↦ (List.finRange a).map fun j ↦ (i, j)).filter
        fun p ↦ decide (p.1 < p.2)).length ≤ a * a :=
      (List.length_filter_le _ _).trans (by rw [List.length_flatMap]; simp)
    omega
  have hcell16 : ∀ addr < (n + 1) ^ 2,
      brutePosCell 2 Φ.constraints addr ≤ 16 * m ∧
      bruteNegCell 2 Φ.constraints addr ≤ 16 * m := fun addr _ ↦ by
    have hb := brutePosNegCell_le 2 Φ.constraints addr
    have hpow : 4 ^ familyMaxArity F ≤ 16 := Nat.pow_le_pow_right (by decide) har
    exact ⟨hb.1.trans (Nat.mul_le_mul_right m hpow), hb.2.trans (Nat.mul_le_mul_right m hpow)⟩
  have hmul_sh : (nodeWeightSpecs F k a ha).length * (16 * m) ≤ quadNodeShift m a := by
    rw [quadNodeShift_eq]; exact Nat.mul_le_mul_right (16 * m) hspecs_len
  obtain ⟨s5, es5, hs5_mem, hs5_pos, hs5_neg, hs5_f⟩ :=
    exec_accumOddCellsCode (w := w) (n := n)
      (brutePosCell 2 Φ.constraints) (bruteNegCell 2 Φ.constraints)
      oddStart (16 * m) (quadNodeShift m a) hcell16 (nodeWeightSpecs F k a ha)
      (fun p hp ↦ by
        simp only [nodeWeightSpecs, List.mem_append, List.mem_map, List.mem_finRange, true_and,
          List.mem_filter, List.mem_flatMap] at hp
        rcases hp with ⟨i, rfl⟩ | ⟨⟨i, j⟩, -, rfl⟩
        · exact ⟨by dsimp only; omega, fun _ h ↦ by simp at h⟩
        · exact ⟨by dsimp only; omega, fun rV h ↦ by cases h; dsimp only; omega⟩)
      s4
      (fun p hp ↦ by
        simp only [nodeWeightSpecs, List.mem_append, List.mem_map, List.mem_finRange, true_and,
          List.mem_filter, List.mem_flatMap] at hp
        rcases hp with ⟨i, rfl⟩ | ⟨⟨i, j⟩, -, rfl⟩
        · refine ⟨?_, fun _ h ↦ by simp at h⟩
          rw [hs4_keep _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega), ht_regs i]
          exact (t i).isLt
        · refine ⟨?_, fun rV h ↦ ?_⟩
          · rw [hs4_keep _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
              ht_regs i]
            exact (t i).isLt
          · cases h
            rw [hs4_keep _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
              ht_regs j]
            exact (t j).isLt)
      ((hs4_keep rN (by simp [rN])).trans hr_n)
      ((hs4_keep rOddStart (by simp [rOddStart])).trans hr_os)
      (by
        change s4.regs rB1 = n + 1
        simp [s4, s3, s2, s1,
          Function.update_of_ne (hne_reg rB1 rNegAcc (by dsimp only [rB1, rNegAcc]; omega)),
          Function.update_of_ne (hne_reg rB1 rPosAcc (by dsimp only [rB1, rPosAcc]; omega)),
          Function.update_of_ne (hne_reg rB1 rC2 (by dsimp only [rB1, rC2]; omega))])
      (by
        change s4.regs rC2 = (n + 1) ^ 2
        simp [s4, s3, s2,
          Function.update_of_ne (hne_reg rC2 rNegAcc (by dsimp only [rC2, rNegAcc]; omega)),
          Function.update_of_ne (hne_reg rC2 rPosAcc (by dsimp only [rC2, rPosAcc]; omega))])
      (fun addr ha' ↦ hmem_pos addr ha')
      (fun addr ha' ↦ hmem_neg addr ha')
      (by
        change s4.regs rPosAcc + _ ≤ _
        simp [s4, s3,
          Function.update_of_ne (hne_reg rPosAcc rNegAcc (by dsimp only [rPosAcc, rNegAcc]; omega)),
          hmul_sh])
      (by change s4.regs rNegAcc + _ ≤ _; simp [s4, hmul_sh])
      (hb_fits _ (by omega))
  have hsum_eq : ∀ cell : ℕ → ℕ,
      ((nodeWeightSpecs F k a ha).map fun p ↦ cell (accumSpecAddr s4 n p)).sum =
      (∑ i : Fin a, cell ((t i).val + (n + 1) * n)) +
      (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin a × Fin a ↦ p.1 < p.2),
        cell ((t p.1).val + (n + 1) * (t p.2).val)) := by
    intro cell
    dsimp only [nodeWeightSpecs]
    rw [List.map_append, List.sum_append, List.map_map, List.map_map]
    congr 1
    · rw [list_map_sum_eq_finset_sum (List.nodup_finRange a)]
      have hU : (List.finRange a).toFinset = Finset.univ := by ext i; simp
      rw [hU]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [Function.comp_apply, accumSpecAddr, Option.elim]
      rw [hs4_keep _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega), ht_regs i]
    · let pairL := ((List.finRange a).flatMap fun i ↦ (List.finRange a).map fun j ↦ (i, j)).filter
        fun p : Fin a × Fin a ↦ decide (p.1 < p.2)
      have hnd_all : ((List.finRange a).flatMap fun i ↦
          (List.finRange a).map fun j ↦ (i, j)).Nodup := by
        rw [List.nodup_flatMap]
        refine ⟨fun i _ ↦ (List.nodup_finRange a).map (fun _ _ h ↦ Prod.mk.inj h |>.2), ?_⟩
        refine (List.nodup_finRange a).pairwise_of_forall_ne fun i₁ _ i₂ _ hne ↦ ?_
        rw [Function.onFun, List.disjoint_left]
        intro p hp1 hp2
        obtain ⟨j₁, _, rfl⟩ := List.mem_map.mp hp1
        obtain ⟨j₂, _, hEq⟩ := List.mem_map.mp hp2
        exact hne (Prod.mk.inj hEq).1.symm
      have htoF : pairL.toFinset =
          (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin a × Fin a ↦ p.1 < p.2) := by
        ext ⟨i, j⟩; simp [pairL]
      change (pairL.map _).sum = _
      rw [list_map_sum_eq_finset_sum (hnd_all.filter _), htoF]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [Function.comp_apply, accumSpecAddr, Option.elim]
      rw [hs4_keep _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        hs4_keep _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        ht_regs p.1, ht_regs p.2]
  let posPart :=
    (∑ i : Fin a, brutePosCell 2 Φ.constraints ((t i).val + (n + 1) * n)) +
    (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin a × Fin a ↦ p.1 < p.2),
      brutePosCell 2 Φ.constraints ((t p.1).val + (n + 1) * (t p.2).val))
  let negPart :=
    (∑ i : Fin a, bruteNegCell 2 Φ.constraints ((t i).val + (n + 1) * n)) +
    (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin a × Fin a ↦ p.1 < p.2),
      bruteNegCell 2 Φ.constraints ((t p.1).val + (n + 1) * (t p.2).val))
  have hs5_pos_eq : s5.regs rPosAcc = posPart := by
    have h0 : s4.regs rPosAcc = 0 := by
      simp [s4, s3,
        Function.update_of_ne (hne_reg rPosAcc rNegAcc (by dsimp only [rPosAcc, rNegAcc]; omega))]
    change s5.regs ⟨28, lt_quadBankSize (by omega)⟩ = posPart
    rw [hs5_pos]
    change s4.regs rPosAcc + _ = posPart
    rw [h0, Nat.zero_add, hsum_eq (brutePosCell 2 Φ.constraints)]
  have hs5_neg_eq : s5.regs rNegAcc = negPart := by
    have h0 : s4.regs rNegAcc = 0 := by simp [s4]
    change s5.regs ⟨29, lt_quadBankSize (by omega)⟩ = negPart
    rw [hs5_neg]
    change s4.regs rNegAcc + _ = negPart
    rw [h0, Nat.zero_add, hsum_eq (bruteNegCell 2 Φ.constraints)]
  have hpos_le_sh : posPart ≤ quadNodeShift m a := by
    rw [← hs5_pos_eq]
    have h0 : s4.regs ⟨28, lt_quadBankSize (by omega)⟩ = 0 := by
      change s4.regs rPosAcc = 0
      simp [s4, s3,
        Function.update_of_ne (hne_reg rPosAcc rNegAcc (by dsimp only [rPosAcc, rNegAcc]; omega))]
    change s5.regs ⟨28, lt_quadBankSize (by omega)⟩ ≤ quadNodeShift m a
    rw [hs5_pos, h0, Nat.zero_add]
    have hbd_each : ∀ p ∈ nodeWeightSpecs F k a ha,
        brutePosCell 2 Φ.constraints (accumSpecAddr s4 n p) ≤ 16 * m := by
      intro p hp
      simp only [nodeWeightSpecs, List.mem_append, List.mem_map, List.mem_finRange, true_and,
        List.mem_filter, List.mem_flatMap] at hp
      rcases hp with ⟨i, rfl⟩ | ⟨⟨i, j⟩, -, rfl⟩
      · dsimp only [accumSpecAddr, Option.elim]
        apply (hcell16 _ ?_).1
        rw [hs4_keep _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega), ht_regs i]
        have hi := (t i).isLt
        calc (t i).val + (n + 1) * n < (n + 1) + (n + 1) * n := Nat.add_lt_add_right (by omega) _
          _ = (n + 1) ^ 2 := by ring
      · dsimp only [accumSpecAddr, Option.elim]
        apply (hcell16 _ ?_).1
        rw [hs4_keep _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
          hs4_keep _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
          ht_regs i, ht_regs j]
        have hi := (t i).isLt; have hj := (t j).isLt
        calc (t i).val + (n + 1) * (t j).val
            < (n + 1) + (n + 1) * (t j).val := Nat.add_lt_add_right (by omega) _
          _ = (n + 1) * ((t j).val + 1) := by ring
          _ ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_left _ (by omega)
          _ = (n + 1) ^ 2 := (sq (n + 1)).symm
    exact (list_map_sum_le_mul (nodeWeightSpecs F k a ha) _ (16 * m) hbd_each).trans hmul_sh
  let s6 := s5.set rVal ((a + a * a) * 16)
  let s7 := s6.set rVal (quadNodeShift m a)
  let s8 := s7.set rOut (quadNodeShift m a + posPart)
  let y := s8.set rOut (quadNodeWeight Φ t)
  have e6 : ExecWithin (B := .standard) w (.op (.const rVal ((a + a * a) * 16))) s5 s6 1 :=
    ExecWithin.const (hb_fits _ (by omega))
  have hs5_m : s5.regs rM = m :=
    (hs5_f rM (by simp [rM])).trans ((hs4_keep rM (by simp [rM])).trans hr_m)
  have e7 : ExecWithin w (.op (.bin .mul rVal rVal rM)) s6 s7 1 := by
    have hev : BinOp.mul.eval (s6.regs rVal) (s6.regs rM) = quadNodeShift m a := by
      simp [s6,
        Function.update_of_ne (hne_reg rM rVal (by dsimp only [rM, rVal]; omega)),
        hs5_m, BinOp.eval, quadNodeShift_eq, Nat.mul_assoc]
    have hf : Fits w (BinOp.mul.eval (s6.regs rVal) (s6.regs rM)) := by
      rw [hev]; exact hb_fits _ (by omega)
    simpa only [s7, hev] using (ExecWithin.bin hf : ExecWithin w _ s6 _ 1)
  have e8 : ExecWithin w (.op (.bin .add rOut rVal rPosAcc)) s7 s8 1 := by
    have hev : BinOp.add.eval (s7.regs rVal) (s7.regs rPosAcc) = quadNodeShift m a + posPart := by
      simp [s7, s6,
        Function.update_of_ne (hne_reg rPosAcc rVal (by dsimp only [rPosAcc, rVal]; omega)),
        hs5_pos_eq, BinOp.eval]
    have hf : Fits w (BinOp.add.eval (s7.regs rVal) (s7.regs rPosAcc)) := by
      rw [hev]; exact hb_fits _ (by omega)
    simpa only [s8, hev] using (ExecWithin.bin hf : ExecWithin w _ s7 _ 1)
  have e9 : ExecWithin w (.op (.bin .sub rOut rOut rNegAcc)) s8 y 1 := by
    have hev : BinOp.sub.eval (s8.regs rOut) (s8.regs rNegAcc) = quadNodeWeight Φ t := by
      simp [s8, s7, s6,
        Function.update_of_ne (hne_reg rNegAcc rOut (by dsimp only [rNegAcc, rOut]; omega)),
        Function.update_of_ne (hne_reg rNegAcc rVal (by dsimp only [rNegAcc, rVal]; omega)),
        hs5_neg_eq, BinOp.eval, quadNodeWeight_eq, posPart, negPart, m, n]
    have hnw_le : quadNodeWeight Φ t ≤ 2 * quadNodeShift m a :=
      (quadNodeWeight_bounds_and_eq har Φ t).1
    have hf : Fits w (BinOp.sub.eval (s8.regs rOut) (s8.regs rNegAcc)) := by
      rw [hev]; exact hb_fits _ (by omega)
    simpa only [y, hev] using (ExecWithin.bin hf : ExecWithin w _ s8 _ 1)
  have eAll := e1.seq (e2.seq (e3.seq (e4.seq (es5.seq (e6.seq (e7.seq (e8.seq e9)))))))
  refine ⟨y, eAll.mono (by have := Nat.mul_le_mul_left 12 hspecs_len; omega),
    by simp [y, s8, s7, s6, hs5_mem, s4, s3, s2, s1],
    by change y.regs rOut = _; simp [y],
    fun reg hnot ↦ ?_⟩
  have h27 : reg ≠ rOut := fun e ↦ hnot (by rw [e]; simp [rOut])
  have h33 : reg ≠ rVal := fun e ↦ hnot (by rw [e]; simp [rVal])
  simp only [y, s8, s7, s6, Data.set_regs, Function.update_of_ne h27, Function.update_of_ne h33]
  rw [hs5_f reg (fun hm ↦ hnot (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; omega)),
    hs4_keep reg (fun hm ↦ hnot (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; omega))]

/-- Register-pair address list for `quadCrossWeight` of shape `(ar, as)` (`ar ≤ k, as ≤ k`) using
`tRegA i = ⟨43 + i, _⟩` and `tRegB j = ⟨43 + k + j, _⟩`. -/
def crossWeightSpecs (F : ConstraintFamily) (k ar as : ℕ) (har_k : ar ≤ k) (has_k : as ≤ k) :
    List (Fin (quadBankSize F k) × Option (Fin (quadBankSize F k))) :=
  let trReg (i : Fin ar) : Fin (quadBankSize F k) :=
    ⟨43 + i.val, lt_quadBankSize (by omega)⟩
  let tsReg (j : Fin as) : Fin (quadBankSize F k) :=
    ⟨43 + k + j.val, lt_quadBankSize (by omega)⟩
  (List.finRange ar).flatMap fun i ↦ (List.finRange as).map fun j ↦ (trReg i, some (tsReg j))

/-- Unrolled `Code .standard` evaluator testing whether `(v_r, v_s)` forms a valid cross-edge of
weight `regs rTargetW`: assuming `rValR = ⟨26, _⟩` (`ordValid_r[v_r]`), `rValS = ⟨27, _⟩`
(`ordValid_s[v_s]`), `tRegA` holds `decodeBaseVec P ar code_r`, and `tRegB` holds
`decodeBaseVec P as code_s`, stores `1` or `0` in `rOut = ⟨27, _⟩`. -/
def quadCrossEdgeCode (F : ConstraintFamily) (k ar as : ℕ)
    (har1 : 1 ≤ ar) (has1 : 1 ≤ as) (har_k : ar ≤ k) (has_k : as ≤ k)
    (rTargetW : Fin (quadBankSize F k)) : Code .standard (quadBankSize F k) :=
  let R := quadBankSize F k
  let rN : Fin R := ⟨4, lt_quadBankSize (by omega)⟩
  let rOddStart : Fin R := ⟨6, lt_quadBankSize (by omega)⟩
  let rOne : Fin R := ⟨24, lt_quadBankSize (by omega)⟩
  let rValR : Fin R := ⟨26, lt_quadBankSize (by omega)⟩
  let rOut : Fin R := ⟨27, lt_quadBankSize (by omega)⟩
  let rPosAcc : Fin R := ⟨28, lt_quadBankSize (by omega)⟩
  let rNegAcc : Fin R := ⟨29, lt_quadBankSize (by omega)⟩
  let rB1 : Fin R := ⟨30, lt_quadBankSize (by omega)⟩
  let rC2 : Fin R := ⟨31, lt_quadBankSize (by omega)⟩
  let rSlot : Fin R := ⟨32, lt_quadBankSize (by omega)⟩
  let rVal : Fin R := ⟨33, lt_quadBankSize (by omega)⟩
  let rTmp : Fin R := ⟨34, lt_quadBankSize (by omega)⟩
  let rLastR : Fin R := ⟨43 + (ar - 1), lt_quadBankSize (by omega)⟩
  let rFirstS : Fin R := ⟨43 + k, lt_quadBankSize (by omega)⟩
  let computeCW : Code .standard R :=
    .seq (.op (.bin .add rB1 rN rOne)) <|
    .seq (.op (.bin .mul rC2 rB1 rB1)) <|
    .seq (.op (.const rPosAcc 0)) <|
    .seq (.op (.const rNegAcc 0)) <|
    .seq (accumOddCellsCode rN rOddStart rPosAcc rNegAcc rB1 rC2 rSlot rVal rTmp
      (crossWeightSpecs F k ar as har_k has_k)) <|
    .seq (.op (.const rVal (quadCrossShift F ar as))) <|
    .seq (.op (.bin .add rVal rVal rPosAcc)) <|
    .seq (.op (.bin .sub rVal rVal rNegAcc)) <|
    .branch (.eq rVal rTargetW) (.op (.const rOut 1)) (.op (.const rOut 0))
  .branch (.eq rValR rOne)
    (.branch (.eq rOut rOne)
      (.branch (.lt rLastR rFirstS) computeCW (.op (.const rOut 0)))
      (.op (.const rOut 0)))
    (.op (.const rOut 0))

/-- Execution certificate for `quadCrossEdgeCode`. -/
theorem exec_quadCrossEdgeCode {F : ConstraintFamily} {k ar as w : ℕ}
    (har : familyMaxArity F ≤ 2)
    (har1 : 1 ≤ ar) (has1 : 1 ≤ as) (har_k : ar ≤ k) (has_k : as ≤ k)
    (rTargetW : Fin (quadBankSize F k)) (htw_lt : rTargetW.val < 26)
    (Φ : CSPInstance F) (oddStart : ℕ)
    (x : Data (quadBankSize F k))
    (hr_n : x.regs ⟨4, lt_quadBankSize (by omega)⟩ = Φ.n)
    (hr_os : x.regs ⟨6, lt_quadBankSize (by omega)⟩ = oddStart)
    (hr_one : x.regs ⟨24, lt_quadBankSize (by omega)⟩ = 1)
    (hmem_pos : ∀ addr < (Φ.n + 1) ^ 2,
      x.mem (oddStart + 2 * addr) = brutePosCell 2 Φ.constraints addr)
    (hmem_neg : ∀ addr < (Φ.n + 1) ^ 2,
      x.mem (oddStart + 2 * ((Φ.n + 1) ^ 2 + addr)) = bruteNegCell 2 Φ.constraints addr)
    (hvalid_r : x.regs ⟨26, lt_quadBankSize (by omega)⟩ = 1 →
      ∀ i : Fin ar, x.regs ⟨43 + i.val, lt_quadBankSize (by omega)⟩ < Φ.n)
    (hvalid_s : x.regs ⟨27, lt_quadBankSize (by omega)⟩ = 1 →
      ∀ j : Fin as, x.regs ⟨43 + k + j.val, lt_quadBankSize (by omega)⟩ < Φ.n)
    (hfit : Fits w (oddStart + 4 * (Φ.n + 1) ^ 2 + quadCrossShift F ar as +
      16 * ar * as * Φ.constraints.length + 20)) :
    let R := quadBankSize F k
    let ok : Prop :=
      ∃ (hvR : x.regs ⟨26, lt_quadBankSize (by omega)⟩ = 1)
        (hvS : x.regs ⟨27, lt_quadBankSize (by omega)⟩ = 1),
        let tr (i : Fin ar) : Fin Φ.n :=
          ⟨x.regs ⟨43 + i.val, lt_quadBankSize (by omega)⟩, hvalid_r hvR i⟩
        let ts (j : Fin as) : Fin Φ.n :=
          ⟨x.regs ⟨43 + k + j.val, lt_quadBankSize (by omega)⟩, hvalid_s hvS j⟩
        tr ⟨ar - 1, by omega⟩ < ts ⟨0, by omega⟩ ∧
        quadCrossWeight Φ tr ts = x.regs rTargetW
    ∃ y : Data R,
      ExecWithin w (quadCrossEdgeCode F k ar as har1 has1 har_k has_k rTargetW) x y
        (12 * (ar * as) + 25) ∧
      y.mem = x.mem ∧
      y.regs ⟨27, lt_quadBankSize (by omega)⟩ =
        (if Classical.propDecidable ok |>.decide then 1 else 0) ∧
      ∀ reg : Fin R, reg.val ∉ ({27, 28, 29, 30, 31, 32, 33, 34} : Finset ℕ) →
        y.regs reg = x.regs reg := by
  intro R ok
  let n := Φ.n
  let m := Φ.constraints.length
  have hb_fits : ∀ v ≤ oddStart + 4 * (n + 1) ^ 2 + quadCrossShift F ar as +
      16 * ar * as * m + 20, Fits w v := fun _ hv ↦ hfit.of_le hv
  let rN : Fin R := ⟨4, lt_quadBankSize (by omega)⟩
  let rOddStart : Fin R := ⟨6, lt_quadBankSize (by omega)⟩
  let rOne : Fin R := ⟨24, lt_quadBankSize (by omega)⟩
  let rValR : Fin R := ⟨26, lt_quadBankSize (by omega)⟩
  let rOut : Fin R := ⟨27, lt_quadBankSize (by omega)⟩
  let rPosAcc : Fin R := ⟨28, lt_quadBankSize (by omega)⟩
  let rNegAcc : Fin R := ⟨29, lt_quadBankSize (by omega)⟩
  let rB1 : Fin R := ⟨30, lt_quadBankSize (by omega)⟩
  let rC2 : Fin R := ⟨31, lt_quadBankSize (by omega)⟩
  let rVal : Fin R := ⟨33, lt_quadBankSize (by omega)⟩
  let rLastR : Fin R := ⟨43 + (ar - 1), lt_quadBankSize (by omega)⟩
  let rFirstS : Fin R := ⟨43 + k, lt_quadBankSize (by omega)⟩
  have hne_reg (a b : Fin R) (h : a.val ≠ b.val) : a ≠ b := fun e ↦ h (congrArg Fin.val e)
  change x.regs rN = n at hr_n
  change x.regs rOddStart = oddStart at hr_os
  change x.regs rOne = 1 at hr_one
  have hfalse_case : ∀ (hnot_ok : ¬ok),
      ∀ {c : Code .standard R},
      ExecWithin w c x (x.set rOut 0) 7 →
      ∃ y : Data R,
        ExecWithin w c x y (12 * (ar * as) + 25) ∧
        y.mem = x.mem ∧
        y.regs rOut = (if Classical.propDecidable ok |>.decide then 1 else 0) ∧
        ∀ reg : Fin R, reg.val ∉ ({27, 28, 29, 30, 31, 32, 33, 34} : Finset ℕ) →
          y.regs reg = x.regs reg := by
    intro hnot_ok c ec
    refine ⟨x.set rOut 0, ec.mono (by omega), rfl, ?_, fun reg hnot ↦ ?_⟩
    · cases Classical.propDecidable ok with
      | isFalse hn => simp [hn]
      | isTrue h => exact absurd h hnot_ok
    · have hne : reg ≠ rOut := fun e ↦ hnot (by rw [e]; simp [rOut])
      simp [Function.update_of_ne hne]
  by_cases hvR : x.regs rValR = 1
  · have hcR : Cond.Holds (.eq rValR rOne) x := by simp [Cond.holds_eq, hvR, hr_one]
    by_cases hvS : x.regs rOut = 1
    · have hcS : Cond.Holds (.eq rOut rOne) x := by simp [Cond.holds_eq, hvS, hr_one]
      let tr (i : Fin ar) : Fin n :=
        ⟨x.regs ⟨43 + i.val, lt_quadBankSize (by omega)⟩, hvalid_r hvR i⟩
      let ts (j : Fin as) : Fin n :=
        ⟨x.regs ⟨43 + k + j.val, lt_quadBankSize (by omega)⟩, hvalid_s hvS j⟩
      by_cases hlt_rs : tr ⟨ar - 1, by omega⟩ < ts ⟨0, by omega⟩
      · have hcLt : Cond.Holds (.lt rLastR rFirstS) x := Fin.lt_def.mp hlt_rs
        let s1 := x.set rB1 (n + 1)
        let s2 := s1.set rC2 ((n + 1) ^ 2)
        let s3 := s2.set rPosAcc 0
        let s4 := s3.set rNegAcc 0
        have e1 : ExecWithin w (.op (.bin .add rB1 rN rOne)) x s1 1 := by
          have hev : BinOp.add.eval (x.regs rN) (x.regs rOne) = n + 1 := by
            simp [hr_n, hr_one, BinOp.eval]
          have hf : Fits w (BinOp.add.eval (x.regs rN) (x.regs rOne)) := by
            rw [hev]
            have hle : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by decide) (n + 1)
            exact hb_fits _ (by omega)
          simpa only [s1, hev] using (ExecWithin.bin hf : ExecWithin w _ x _ 1)
        have e2 : ExecWithin w (.op (.bin .mul rC2 rB1 rB1)) s1 s2 1 := by
          have hev : BinOp.mul.eval (s1.regs rB1) (s1.regs rB1) = (n + 1) ^ 2 := by
            simp [s1, BinOp.eval, sq]
          have hf : Fits w (BinOp.mul.eval (s1.regs rB1) (s1.regs rB1)) := by
            rw [hev]; exact hb_fits _ (by omega)
          simpa only [s2, hev] using (ExecWithin.bin hf : ExecWithin w _ s1 _ 1)
        have e3 : ExecWithin (B := .standard) w (.op (.const rPosAcc 0)) s2 s3 1 :=
          ExecWithin.const (fits_zero w)
        have e4 : ExecWithin (B := .standard) w (.op (.const rNegAcc 0)) s3 s4 1 :=
          ExecWithin.const (fits_zero w)
        have hs4_keep : ∀ reg : Fin R, reg.val ∉ ({28, 29, 30, 31} : Finset ℕ) →
            s4.regs reg = x.regs reg := fun reg hnot ↦ by
          have h29 : reg ≠ rNegAcc := fun e ↦ hnot (by rw [e]; simp [rNegAcc])
          have h28 : reg ≠ rPosAcc := fun e ↦ hnot (by rw [e]; simp [rPosAcc])
          have h31 : reg ≠ rC2 := fun e ↦ hnot (by rw [e]; simp [rC2])
          have h30 : reg ≠ rB1 := fun e ↦ hnot (by rw [e]; simp [rB1])
          simp [s4, s3, s2, s1, Function.update_of_ne h29, Function.update_of_ne h28,
            Function.update_of_ne h31, Function.update_of_ne h30]
        have hspecs_len : (crossWeightSpecs F k ar as har_k has_k).length = ar * as := by
          dsimp only [crossWeightSpecs]; rw [List.length_flatMap]; simp
        have hcell16 : ∀ addr < (n + 1) ^ 2,
            brutePosCell 2 Φ.constraints addr ≤ 16 * m ∧
            bruteNegCell 2 Φ.constraints addr ≤ 16 * m := fun addr _ ↦ by
          have hb := brutePosNegCell_le 2 Φ.constraints addr
          have hpow : 4 ^ familyMaxArity F ≤ 16 := Nat.pow_le_pow_right (by decide) har
          exact ⟨hb.1.trans (Nat.mul_le_mul_right m hpow), hb.2.trans (Nat.mul_le_mul_right m hpow)⟩
        obtain ⟨s5, es5, hs5_mem, hs5_pos, hs5_neg, hs5_f⟩ :=
          exec_accumOddCellsCode (w := w) (n := n) (brutePosCell 2 Φ.constraints)
            (bruteNegCell 2 Φ.constraints) oddStart (16 * m) (16 * ar * as * m) hcell16
            (crossWeightSpecs F k ar as har_k has_k)
            (fun p hp ↦ by
              simp only [crossWeightSpecs, List.mem_flatMap, List.mem_finRange, true_and,
                List.mem_map] at hp
              obtain ⟨i, j, rfl⟩ := hp
              exact ⟨by dsimp; omega, fun rV h ↦ by cases h; dsimp; omega⟩)
            s4
            (fun p hp ↦ by
              simp only [crossWeightSpecs, List.mem_flatMap, List.mem_finRange, true_and,
                List.mem_map] at hp
              obtain ⟨i, j, rfl⟩ := hp
              refine ⟨?_, fun rV h ↦ ?_⟩
              · rw [hs4_keep _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
                exact (tr i).isLt
              · cases h
                rw [hs4_keep _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
                exact (ts j).isLt)
            ((hs4_keep rN (by simp [rN])).trans hr_n)
            ((hs4_keep rOddStart (by simp [rOddStart])).trans hr_os)
            (by
              change s4.regs rB1 = n + 1
              simp [s4, s3, s2, s1,
                Function.update_of_ne (hne_reg rB1 rNegAcc (by dsimp only [rB1, rNegAcc]; omega)),
                Function.update_of_ne (hne_reg rB1 rPosAcc (by dsimp only [rB1, rPosAcc]; omega)),
                Function.update_of_ne (hne_reg rB1 rC2 (by dsimp only [rB1, rC2]; omega))])
            (by
              change s4.regs rC2 = (n + 1) ^ 2
              simp [s4, s3, s2,
                Function.update_of_ne (hne_reg rC2 rNegAcc (by dsimp only [rC2, rNegAcc]; omega)),
                Function.update_of_ne (hne_reg rC2 rPosAcc (by dsimp only [rC2, rPosAcc]; omega))])
            (fun addr ha' ↦ hmem_pos addr ha')
            (fun addr ha' ↦ hmem_neg addr ha')
            (by
              change s4.regs rPosAcc + _ ≤ _
              simp only [s4, s3, Data.set_regs,
                Function.update_of_ne (hne_reg rPosAcc rNegAcc
                  (by dsimp only [rPosAcc, rNegAcc]; omega)),
                Function.update_self, Nat.zero_add, hspecs_len]
              exact le_of_eq (by ring))
            (by
              change s4.regs rNegAcc + _ ≤ _
              simp only [s4, Data.set_regs, Function.update_self, Nat.zero_add, hspecs_len]
              exact le_of_eq (by ring))
            (hb_fits _ (by omega))
        have hsum_eq : ∀ cell : ℕ → ℕ,
            ((crossWeightSpecs F k ar as har_k has_k).map fun p ↦
              cell (accumSpecAddr s4 n p)).sum =
            ∑ i : Fin ar, ∑ j : Fin as, cell ((tr i).val + (n + 1) * (ts j).val) := by
          intro cell
          have hfin_sum : ∀ (m₀ : ℕ) (g : Fin m₀ → ℕ),
              ((List.finRange m₀).map g).sum = ∑ i : Fin m₀, g i := fun m₀ g ↦ by
            rw [list_map_sum_eq_finset_sum (List.nodup_finRange m₀)]
            have hU : (List.finRange m₀).toFinset = Finset.univ := by ext i; simp
            rw [hU]
          dsimp only [crossWeightSpecs]
          rw [List.map_flatMap, list_sum_flatMap, hfin_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [List.map_map, hfin_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [Function.comp_apply, accumSpecAddr, Option.elim]
          rw [hs4_keep _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
            hs4_keep _ (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
        let posPart :=
          ∑ i : Fin ar, ∑ j : Fin as, brutePosCell 2 Φ.constraints ((tr i).val + (n +
            1) * (ts j).val)
        let negPart :=
          ∑ i : Fin ar, ∑ j : Fin as, bruteNegCell 2 Φ.constraints ((tr i).val + (n +
            1) * (ts j).val)
        have hs5_pos_eq : s5.regs rPosAcc = posPart := by
          have h0 : s4.regs rPosAcc = 0 := by
            simp [s4, s3,
              Function.update_of_ne (hne_reg rPosAcc rNegAcc
                (by dsimp only [rPosAcc, rNegAcc]; omega))]
          change s5.regs rPosAcc = s4.regs rPosAcc + _ at hs5_pos
          rw [hs5_pos, h0, Nat.zero_add, hsum_eq (brutePosCell 2 Φ.constraints)]
        have hs5_neg_eq : s5.regs rNegAcc = negPart := by
          have h0 : s4.regs rNegAcc = 0 := by simp [s4]
          change s5.regs rNegAcc = s4.regs rNegAcc + _ at hs5_neg
          rw [hs5_neg, h0, Nat.zero_add, hsum_eq (bruteNegCell 2 Φ.constraints)]
        have hpos_le_all : posPart ≤ 16 * ar * as * m := by
          have h := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
            Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
              (hcell16 ((tr i).val + (n + 1) * (ts j).val) (by
                have hi := (tr i).isLt; have hj := (ts j).isLt
                calc (tr i).val + (n + 1) * (ts j).val
                    < (n + 1) + (n + 1) * (ts j).val := Nat.add_lt_add_right (by omega) _
                  _ = (n + 1) * ((ts j).val + 1) := by ring
                  _ ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_left _ (by omega)
                  _ = (n + 1) ^ 2 := (sq (n + 1)).symm)).1)
          simpa [posPart, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
        let s6 := s5.set rVal (quadCrossShift F ar as)
        let s7 := s6.set rVal (quadCrossShift F ar as + posPart)
        let s8 := s7.set rVal (quadCrossWeight Φ tr ts)
        have e6 : ExecWithin (B := .standard) w (.op (.const rVal (quadCrossShift F ar as)))
            s5 s6 1 :=
          ExecWithin.const (hb_fits _ (by omega))
        have e7 : ExecWithin w (.op (.bin .add rVal rVal rPosAcc)) s6 s7 1 := by
          have hev : BinOp.add.eval (s6.regs rVal) (s6.regs rPosAcc) =
              quadCrossShift F ar as + posPart := by
            simp [s6,
              Function.update_of_ne (hne_reg rPosAcc rVal (by dsimp only [rPosAcc, rVal]; omega)),
              hs5_pos_eq, BinOp.eval]
          have hf : Fits w (BinOp.add.eval (s6.regs rVal) (s6.regs rPosAcc)) := by
            rw [hev]; exact hb_fits _ (by omega)
          simpa only [s7, hev] using (ExecWithin.bin hf : ExecWithin w _ s6 _ 1)
        have e8 : ExecWithin w (.op (.bin .sub rVal rVal rNegAcc)) s7 s8 1 := by
          have hev : BinOp.sub.eval (s7.regs rVal) (s7.regs rNegAcc) =
              quadCrossWeight Φ tr ts := by
            simp [s7, s6,
              Function.update_of_ne (hne_reg rNegAcc rVal (by dsimp only [rNegAcc, rVal]; omega)),
              hs5_neg_eq, BinOp.eval, quadCrossWeight_eq, posPart, negPart, n]
          have hcw_le : quadCrossWeight Φ tr ts ≤ quadCrossShift F ar as + posPart :=
            Nat.sub_le _ _
          have hf : Fits w (BinOp.sub.eval (s7.regs rVal) (s7.regs rNegAcc)) := by
            rw [hev]; exact hb_fits _ (by omega)
          simpa only [s8, hev] using (ExecWithin.bin hf : ExecWithin w _ s7 _ 1)
        have hs8_tw : s8.regs rTargetW = x.regs rTargetW := by
          have hne_val : rTargetW ≠ rVal := hne_reg rTargetW rVal (by dsimp only [rVal]; omega)
          simp only [s8, s7, s6, Data.set_regs, Function.update_of_ne hne_val]
          rw [hs5_f rTargetW (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
            hs4_keep rTargetW (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
        have hstep_out : ∀ (b : ℕ), (b = 1 ↔ quadCrossWeight Φ tr ts = x.regs rTargetW) →
            b ≤ 1 →
            ExecWithin (B := .standard) w
              (.branch (.eq rVal rTargetW) (.op (.const rOut 1)) (.op (.const rOut 0)))
              s8 (s8.set rOut b) 3 →
            ∃ y : Data R,
              ExecWithin w (quadCrossEdgeCode F k ar as har1 has1 har_k has_k rTargetW) x y
                (12 * (ar * as) + 25) ∧
              y.mem = x.mem ∧
              y.regs rOut = (if Classical.propDecidable ok |>.decide then 1 else 0) ∧
              ∀ reg : Fin R, reg.val ∉ ({27, 28, 29, 30, 31, 32, 33, 34} : Finset ℕ) →
                y.regs reg = x.regs reg := by
          intro b hb hble e9
          let y := s8.set rOut b
          have eComp := e1.seq (e2.seq (e3.seq (e4.seq (es5.seq (e6.seq (e7.seq (e8.seq e9)))))))
          have eTot : ExecWithin w (quadCrossEdgeCode F k ar as har1 has1 har_k has_k rTargetW) x y
              _ := alg_branch_pos hcR (alg_branch_pos hcS (alg_branch_pos hcLt eComp))
          refine ⟨y, eTot.mono (by rw [hspecs_len]; omega),
            by simp [y, s8, s7, s6, hs5_mem, s4, s3, s2, s1], ?_, fun reg hnot ↦ ?_⟩
          · change y.regs rOut = _
            cases Classical.propDecidable ok with
            | isTrue h => simp [y, h, hb.mpr h.2.2.2]
            | isFalse hn =>
              have h0 : b = 0 := by
                have hne1 : b ≠ 1 := fun h1 ↦ hn ⟨hvR, hvS, hlt_rs, hb.mp h1⟩
                omega
              simp [y, hn, h0]
          · have h27 : reg ≠ rOut := fun e ↦ hnot (by rw [e]; simp [rOut])
            have h33 : reg ≠ rVal := fun e ↦ hnot (by rw [e]; simp [rVal])
            simp only [y, s8, s7, s6, Data.set_regs, Function.update_of_ne h27,
              Function.update_of_ne h33]
            rw [hs5_f reg (fun hm ↦ hnot (by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; omega)),
              hs4_keep reg (fun hm ↦ hnot (by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; omega))]
        by_cases hcw_eq : quadCrossWeight Φ tr ts = x.regs rTargetW
        · exact hstep_out 1 (by simp [hcw_eq]) le_rfl <|
            alg_branch_pos (by rw [Cond.holds_eq, hs8_tw]; simp [s8, hcw_eq])
              (ExecWithin.const (hb_fits 1 (by omega)))
        · exact hstep_out 0 (by simp [hcw_eq]) (Nat.zero_le 1) <|
            alg_branch_neg (by rw [Cond.holds_eq, hs8_tw]; simp [s8, hcw_eq])
              (ExecWithin.const (fits_zero w))
      · have hcNLt : ¬Cond.Holds (.lt rLastR rFirstS) x := by
          rw [Cond.holds_lt]; exact fun h ↦ hlt_rs (Fin.lt_def.mpr h)
        exact hfalse_case (fun ⟨_, _, h, _⟩ ↦ hlt_rs h)
          ((alg_branch_pos hcR (alg_branch_pos hcS
            (alg_branch_neg hcNLt (ExecWithin.const (fits_zero w))))).mono (by decide))
    · have hcNS : ¬Cond.Holds (.eq rOut rOne) x := by simp [Cond.holds_eq, hvS, hr_one]
      exact hfalse_case (fun ⟨_, h, _⟩ ↦ hvS h)
        ((alg_branch_pos hcR (alg_branch_neg hcNS (ExecWithin.const (fits_zero w)))).mono
          (by decide))
  · have hcNR : ¬Cond.Holds (.eq rValR rOne) x := by simp [Cond.holds_eq, hvR, hr_one]
    exact hfalse_case (fun ⟨h, _⟩ ↦ hvR h)
      ((alg_branch_neg hcNR (ExecWithin.const (fits_zero w))).mono (by decide))

/-! ### 5. Specification of Sorted Part Tables (`QuadSortedPart`) and `quadBucketSortCode` -/

/-- Whether a base-`P` code `c` decodes to a strictly increasing `a`-tuple in `Fin n`. -/
@[expose] def isQuadValidCode (P n a c : ℕ) : Prop :=
  (∀ i : Fin a, decodeBaseVec P a c i < n) ∧
  (List.ofFn fun i : Fin a ↦ decodeBaseVec P a c i).Pairwise (· < ·)

instance instDecidableIsQuadValidCode (P n a c : ℕ) : Decidable (isQuadValidCode P n a c) :=
  show Decidable ((∀ i : Fin a, decodeBaseVec P a c i < n) ∧
    (List.ofFn fun i : Fin a ↦ decodeBaseVec P a c i).Pairwise (· < ·)) from inferInstance

/-- Bucket-sort key `∈ [0, 2 * quadNodeShift m a + 1]`: `1 + quadNodeWeight Φ t` if `c` is valid,
and `0` otherwise. -/
@[expose] def quadSortKey {F : ConstraintFamily} (Φ : CSPInstance F) (P a c : ℕ) : ℕ :=
  if h : isQuadValidCode P Φ.n a c then
    1 + quadNodeWeight Φ (fun i : Fin a ↦ ⟨decodeBaseVec P a c i, h.1 i⟩)
  else 0

/-- `quadSortKey Φ P a c = 1 + quadNodeWeight Φ t` on valid tuple codes `c`. -/
theorem quadSortKey_of_valid {F : ConstraintFamily} (Φ : CSPInstance F) {P a c : ℕ}
    (h : isQuadValidCode P Φ.n a c) :
    quadSortKey Φ P a c =
      1 + quadNodeWeight Φ (fun i : Fin a ↦ ⟨decodeBaseVec P a c i, h.1 i⟩) :=
  dite_eq_left h

/-- `quadSortKey Φ P a c = 0` on invalid tuple codes `c`. -/
theorem quadSortKey_of_invalid {F : ConstraintFamily} (Φ : CSPInstance F) {P a c : ℕ}
    (h : ¬isQuadValidCode P Φ.n a c) :
    quadSortKey Φ P a c = 0 :=
  dite_eq_right h

/-- A bucket-sort key is positive iff the code is valid, in which case `key - 1` is its node weight.
-/
theorem quadSortKey_pos_iff {F : ConstraintFamily} (Φ : CSPInstance F) {P a c : ℕ} :
    0 < quadSortKey Φ P a c ↔ isQuadValidCode P Φ.n a c := by
  by_cases h : isQuadValidCode P Φ.n a c
  · rw [quadSortKey_of_valid Φ h]; simp [h]
  · rw [quadSortKey_of_invalid Φ h]; simp [h]

/-- For `1 ≤ a`, `isQuadValidCode P n a c` is equivalent to pairwise `<` together with the single
last-coordinate bound `decodeBaseVec P a c ⟨a - 1, _⟩ < n`. -/
theorem isQuadValidCode_iff_last {P n a c : ℕ} (ha1 : 1 ≤ a) :
    isQuadValidCode P n a c ↔
      (List.ofFn fun i : Fin a ↦ decodeBaseVec P a c i).Pairwise (· < ·) ∧
      decodeBaseVec P a c ⟨a - 1, by omega⟩ < n := by
  refine ⟨fun ⟨hall, hpw⟩ ↦ ⟨hpw, hall ⟨a - 1, by omega⟩⟩, fun ⟨hpw, hlast⟩ ↦ ⟨fun i ↦ ?_, hpw⟩⟩
  by_cases hi : i.val = a - 1
  · have hEq : i = ⟨a - 1, by omega⟩ := Fin.ext hi
    simpa [hEq] using hlast
  · have hlt : i.val < a - 1 := by have := i.isLt; omega
    have hstep := List.pairwise_iff_getElem.mp hpw i.val (a - 1)
      (by simp) (by simp; omega) hlt
    simp only [List.getElem_ofFn] at hstep
    exact lt_trans hstep hlast

/-- Complete specification of a sorted tuple table `(outCode, outVal, outNW)` of length `P ^ a`
in odd memory. -/
structure QuadSortedPart {F : ConstraintFamily} (Φ : CSPInstance F) (P a : ℕ)
    (outCode outVal outNW : ℕ → ℕ) : Prop where
  /-- Every entry has `outVal v ≤ 1` and `outNW v ≤ 2 * quadNodeShift m a`. -/
  bounds : ∀ v < P ^ a, outVal v ≤ 1 ∧ outNW v ≤ 2 * quadNodeShift Φ.constraints.length a
  /-- Valid entries (`outVal v = 1`) decode to strictly increasing tuples in `Fin Φ.n` with exact
  `quadNodeWeight`. -/
  sound_valid : ∀ v < P ^ a, outVal v = 1 →
    ∃ hlt : ∀ i : Fin a, decodeBaseVec P a (outCode v) i < Φ.n,
      let t (i : Fin a) : Fin Φ.n := ⟨decodeBaseVec P a (outCode v) i, hlt i⟩
      StrictMono t ∧ outNW v = quadNodeWeight Φ t
  /-- Invalid entries (`outVal v = 0`) have `outNW v = 0`. -/
  zero_of_invalid : ∀ v < P ^ a, outVal v = 0 → outNW v = 0
  /-- `outNW` is non-increasing on `[0, P ^ a)`. -/
  antitone : ∀ {u v : ℕ}, u ≤ v → v < P ^ a → outNW v ≤ outNW u
  /-- Every strictly increasing `t : Fin a → Fin Φ.n` (`Φ.n ≤ P`) appears at some index `v < P^a`.
  -/
  complete : Φ.n ≤ P → ∀ t : Fin a → Fin Φ.n, StrictMono t →
    ∃ v < P ^ a, outVal v = 1 ∧
      (∀ i : Fin a, decodeBaseVec P a (outCode v) i = (t i).val) ∧
      outNW v = quadNodeWeight Φ t

/-- Pass-A body (`c = rIdx = 26 < rNr = 41`): computes `key = quadSortKey Φ P a c`, writes
`rawKey[c] := key`, and increments `cnt[key]`. -/
@[expose] def quadSortPassABody (F : ConstraintFamily) (k a : ℕ) (_ha1 : 1 ≤ a) (hak : a ≤ k) :
    Code .standard (quadBankSize F k) :=
  let tReg (i : Fin a) : Fin (quadBankSize F k) := qR (43 + i.val) (by omega)
  let uSrc (i : ℕ) : Fin (quadBankSize F k) :=
    ⟨if i < a then 43 + i else 4, lt_quadBankSize (by split_ifs <;> omega)⟩
  .seq (.op (.copy (qR 28) (qR 26))) <|
  .seq (padDecodeCode (qR 28) (qR 11) tReg) <|
  .seq (checkStrictCode (qR 32) uSrc a) <|
  .seq (.branch (.eq (qR 32) (qR 24))
    (.branch (.lt (qR (43 + (a - 1)) (by omega)) (qR 4))
      (.seq (quadNodeWeightCode F k a hak) (.op (.bin .add (qR 27) (qR 27) (qR 24))))
      (.op (.const (qR 27) 0)))
    (.op (.const (qR 27) 0))) <|
  .seq (.op (.bin .add (qR 28) (qR 38) (qR 26))) <|
  .seq (oddWriteCode (qR 6) (qR 28) (qR 27) (qR 34)) <|
  .seq (.op (.bin .add (qR 28) (qR 39) (qR 27))) <|
  .seq (oddReadCode (qR 32) (qR 6) (qR 28) (qR 34)) <|
  .seq (.op (.bin .add (qR 32) (qR 32) (qR 24))) <|
  .seq (oddWriteCode (qR 6) (qR 28) (qR 32) (qR 34)) <|
  .op (.bin .add (qR 26) (qR 26) (qR 24))

/-- Pass-B body (`idx = rIdx = 26 < rLim = 29`, where `rLim = B_max + 1`, `rAcc = 28`):
writes `posB[B_max - idx] := rAcc` and adds `cnt[B_max - idx]` to `rAcc`. -/
@[expose] def quadSortPassBBody (F : ConstraintFamily) (k : ℕ) :
    Code .standard (quadBankSize F k) :=
  .seq (.op (.bin .sub (qR 27) (qR 42) (qR 26))) <|
  .seq (.op (.bin .add (qR 32) (qR 40) (qR 27))) <|
  .seq (oddWriteCode (qR 6) (qR 32) (qR 28) (qR 34)) <|
  .seq (.op (.bin .add (qR 32) (qR 39) (qR 27))) <|
  .seq (oddReadCode (qR 33) (qR 6) (qR 32) (qR 34)) <|
  .seq (.op (.bin .add (qR 28) (qR 28) (qR 33))) <|
  .op (.bin .add (qR 26) (qR 26) (qR 24))

/-- Pass-C body (`c = rIdx = 26 < rNr = 41`): places `c` at `pos = posB[rawKey[c]]`, increments
`posB[rawKey[c]]`, and writes `outCode[pos]`, `outVal[pos]`, `outNW[pos]`. -/
@[expose] def quadSortPassCBody (F : ConstraintFamily) (k : ℕ) :
    Code .standard (quadBankSize F k) :=
  .seq (.op (.bin .add (qR 32) (qR 38) (qR 26))) <|
  .seq (oddReadCode (qR 27) (qR 6) (qR 32) (qR 34)) <|
  .seq (.op (.bin .add (qR 32) (qR 40) (qR 27))) <|
  .seq (oddReadCode (qR 28) (qR 6) (qR 32) (qR 34)) <|
  .seq (.op (.bin .add (qR 29) (qR 28) (qR 24))) <|
  .seq (oddWriteCode (qR 6) (qR 32) (qR 29) (qR 34)) <|
  .seq (.op (.bin .add (qR 32) (qR 35) (qR 28))) <|
  .seq (oddWriteCode (qR 6) (qR 32) (qR 26) (qR 34)) <|
  .seq (.branch (.lt (qR 25) (qR 27))
    (.seq (.op (.bin .add (qR 32) (qR 36) (qR 28))) <|
     .seq (oddWriteCode (qR 6) (qR 32) (qR 24) (qR 34)) <|
     .seq (.op (.bin .sub (qR 33) (qR 27) (qR 24))) <|
     .seq (.op (.bin .add (qR 32) (qR 37) (qR 28))) <|
     oddWriteCode (qR 6) (qR 32) (qR 33) (qR 34))
    (.seq (.op (.bin .add (qR 32) (qR 36) (qR 28))) <|
     .seq (oddWriteCode (qR 6) (qR 32) (qR 25) (qR 34)) <|
     .seq (.op (.bin .add (qR 32) (qR 37) (qR 28))) <|
     oddWriteCode (qR 6) (qR 32) (qR 25) (qR 34))) <|
  .op (.bin .add (qR 26) (qR 26) (qR 24))

/-- Complete three-pass non-increasing bucket sort for exponent `a` (`1 ≤ a ≤ k`). -/
@[expose] def quadBucketSortCode (F : ConstraintFamily) (k a : ℕ) (ha1 : 1 ≤ a) (hak : a ≤ k) :
    Code .standard (quadBankSize F k) :=
  .seq (powRegCode (qR 41) (qR 11) a) <|
  .seq (.op (.const (qR 42) ((a + a * a) * 32))) <|
  .seq (.op (.bin .mul (qR 42) (qR 42) (qR 5))) <|
  .seq (.op (.bin .add (qR 42) (qR 42) (qR 24))) <|
  .seq (.op (.const (qR 26) 0)) <|
  .seq (.loop (.lt (qR 26) (qR 41)) (quadSortPassABody F k a ha1 hak)) <|
  .seq (.op (.const (qR 26) 0)) <|
  .seq (.op (.const (qR 28) 0)) <|
  .seq (.op (.bin .add (qR 29) (qR 42) (qR 24))) <|
  .seq (.loop (.lt (qR 26) (qR 29)) (quadSortPassBBody F k)) <|
  .seq (.op (.const (qR 26) 0)) <|
  .loop (.lt (qR 26) (qR 41)) (quadSortPassCBody F k)

end Papers.arxiv_2505_17314

end
