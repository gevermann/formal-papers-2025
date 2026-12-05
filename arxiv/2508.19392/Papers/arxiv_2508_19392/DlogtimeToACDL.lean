module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, Juha
   Kontinen, "Towards New Characterizations of Small Circuit Classes via Discrete Ordinary
   Differential Equations", arXiv:2508.19392, https://arxiv.org/abs/2508.19392, DOI:
   https://doi.org/10.1016/j.tcs.2025.115655. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19392.DlogtimeTrace
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bridge B: Simulating `DLOGTIME` Random-Access Turing Machines in `ACDL`

Proves `dlogtime_word_mem_gen` and lifts 0-, 1-, and 2-argument `DLOGTIME` direct-connection
predicates into any `HasACDLCore` algebra (`dclFun0_mem_gen`, `dclFun1_mem_gen`,
`dclFun2_mem_gen`).
-/

namespace Papers.arxiv_2508_19392

open Finset Turing.MultiTapeTM

/-! ### Bridge B: General `DLOGTIME` Simulation in `HasACDLCore` -/

private structure DlogSimData (p : ℕ) where
  k : ℕ
  nS : ℕ
  c₁ : ℕ
  c₂ : ℕ
  C_len : ℕ
  State : Type
  M : RandomAccessTM k State
  e : State ≃ Fin nS
  w : (Fin p → ℕ) → List Bool
  clockX : (Fin p → ℕ) → ℕ

namespace DlogSimData

variable {p : ℕ} (D : DlogSimData p)

private def B : ℕ := stepWidth D.k D.nS
private def C₀ : ℕ := D.c₁ * (ell D.C_len + 2) + D.c₂ + 1
private def Tmax (x : Fin p → ℕ) : ℕ := D.c₁ * ell (ell (D.clockX x)) + D.C₀
private def A_exp : ℕ := max (D.B * D.c₁) (8 * D.c₁)
private def B_exp : ℕ := max (D.B * (D.C₀ + 1)) (8 * D.C₀ + 4)
private def Dexp : ℕ := 2 * D.A_exp + D.B_exp + 2
private def Mclk (x : Fin p → ℕ) : ℕ := polyClock D.Dexp (2 * D.clockX x + 1)

private def stepAt (v : Fin (p + 2) → ℕ) : ℕ :=
  sliceBits (v 1) (min (v 0) (D.Tmax (fun i => v i.succ.succ)) * D.B) D.B

private noncomputable def shiftedPos (r : Fin (D.k + 1)) (v : Fin (p + 2) → ℕ) : ℕ :=
  let t := min (v 0) (D.Tmax (fun i => v i.succ.succ))
  let W := v 1
  let x := fun i => v i.succ.succ
  D.Tmax x +
    (∑ s ∈ range t, decMovePlus D.M D.e r (D.stepAt (Fin.cons s (Fin.cons W x)))) -
    (∑ s ∈ range t, decMoveMinus D.M D.e r (D.stepAt (Fin.cons s (Fin.cons W x))))

private noncomputable def cellAt (r : Fin (D.k + 1)) (u : Fin (p + 3) → ℕ) : ℕ := by
  classical
  let pos := u 0
  let t := u 1
  let W := u 2
  let x : Fin p → ℕ := fun i => u i.succ.succ.succ
  let wroteAt : ℕ → Prop := fun s =>
    s < t ∧ decWrites D.M D.e r (D.stepAt (Fin.cons s (Fin.cons W x))) = 1 ∧
      D.shiftedPos r (Fin.cons s (Fin.cons W x)) = pos
  let isLast : ℕ → Prop := fun s =>
    wroteAt s ∧ ∀ s' ≤ ell (D.Mclk x), (s < s' ∧ s' < t) → ¬wroteAt s'
  exact if ∃ s ≤ ell (D.Mclk x),
      isLast s ∧ decWriteSym D.M D.e r (D.stepAt (Fin.cons s (Fin.cons W x))) = 1
    then 1
    else if ∃ s ≤ ell (D.Mclk x),
      isLast s ∧ decWriteSym D.M D.e r (D.stepAt (Fin.cons s (Fin.cons W x))) = 2
    then 2 else 0

private noncomputable def fbAt (v : Fin (p + 2) → ℕ) : ℕ :=
  let x := fun i => v i.succ.succ
  boundedMinVal (D.Tmax x) (fun j => j)
    (fun j => if D.cellAt 0 (Fin.cons (D.Tmax x + j) v) = 0 then 1 else 0) (D.Tmax x)

private noncomputable def addrAt (v : Fin (p + 2) → ℕ) : ℕ :=
  let x := fun i => v i.succ.succ
  ∑ j ∈ range (ell (D.Mclk x)),
    (if j < D.fbAt v ∧ D.cellAt 0 (Fin.cons (D.Tmax x + j) v) = 2 then 1 else 0) * 2 ^ j

private noncomputable def stepValid (v : Fin (p + 2) → ℕ) : ℕ := by
  classical
  let t := v 0
  let W := v 1
  let x : Fin p → ℕ := fun i => v i.succ.succ
  exact if t ≤ D.Tmax x →
    ((t < D.Tmax x →
        decState D.nS (D.stepAt (Fin.cons (t + 1) (Fin.cons W x))) =
          decNextState D.M D.e (D.stepAt v) ∧
        decAcc D.nS (D.stepAt (Fin.cons (t + 1) (Fin.cons W x))) =
          decNextAcc D.M D.e (D.stepAt v)) ∧
     (∀ r : Fin (D.k + 1),
        decWs D.nS r.val (D.stepAt v) = D.cellAt r (Fin.cons (D.shiftedPos r v) v)) ∧
     decInp D.nS (D.stepAt v) = optBoolCode ((D.w x)[D.addrAt v]?))
  then 1 else 0

private noncomputable def allSteps (v : Fin (p + 1) → ℕ) : ℕ := by
  classical
  exact if ∀ t ≤ ell (D.Mclk (Fin.tail v)), D.stepValid (Fin.cons t v) = 1 then 1 else 0

private noncomputable def validTrace (v : Fin (p + 1) → ℕ) : ℕ := by
  classical
  let W := v 0
  let x := Fin.tail v
  exact if decState D.nS (D.stepAt (Fin.cons 0 (Fin.cons W x))) = optStateCode D.e (some D.M.q₀) ∧
     decAcc D.nS (D.stepAt (Fin.cons 0 (Fin.cons W x))) = 0 ∧
     D.allSteps v = 1 ∧
     decState D.nS (D.stepAt (Fin.cons (D.Tmax x) (Fin.cons W x))) = 0 ∧
     decAcc D.nS (D.stepAt (Fin.cons (D.Tmax x) (Fin.cons W x))) = 1
  then 1 else 0

private lemma tmax_ge (hLen : ∀ x, (D.w x).length ≤ D.C_len * (ell (D.clockX x) + 1))
    (x : Fin p → ℕ) : D.c₁ * ell (D.w x).length + D.c₂ ≤ D.Tmax x := by
  have h1 : ell (D.w x).length ≤ ell (D.C_len * (ell (D.clockX x) + 1)) := ell_mono (hLen x)
  have h2 : ell (D.C_len * (ell (D.clockX x) + 1)) ≤ ell D.C_len + ell (ell (D.clockX x) + 1) :=
    ell_mul_le _ _
  have h3 : ell (ell (D.clockX x) + 1) ≤ ell (ell (D.clockX x)) + 1 := ell_add_one_le _
  dsimp only [Tmax, C₀]
  have hmul : D.c₁ * ell (D.w x).length ≤ D.c₁ * (ell D.C_len + ell (ell (D.clockX x)) + 1) :=
    Nat.mul_le_mul_left D.c₁ (by omega)
  nlinarith

private lemma traceBound (x : Fin p → ℕ) : 2 ^ ((D.Tmax x + 1) * D.B) ≤ ell (D.Mclk x) := by
  have hexp : (D.Tmax x + 1) * D.B ≤ D.A_exp * ell (ell (D.clockX x)) + D.B_exp := by
    dsimp only [Tmax]
    have hA : D.B * D.c₁ ≤ D.A_exp := le_max_left _ _
    have hB : D.B * (D.C₀ + 1) ≤ D.B_exp := le_max_left _ _
    have h1 : (D.c₁ * ell (ell (D.clockX x)) + D.C₀ + 1) * D.B =
        (D.B * D.c₁) * ell (ell (D.clockX x)) + D.B * (D.C₀ + 1) := by ring
    rw [h1]
    nlinarith
  exact (Nat.pow_le_pow_right (by decide) hexp).trans
    (two_pow_lin_ell_le_polyClock D.A_exp D.B_exp (D.clockX x))

private lemma smallBound (x : Fin p → ℕ) : 2 ^ (4 * 2 ^ ell (D.Tmax x)) ≤ ell (D.Mclk x) := by
  have h1 : 2 ^ ell (D.Tmax x) ≤ 2 * D.Tmax x + 1 := two_pow_ell_le_two_mul_add_one (D.Tmax x)
  have hexp : 4 * 2 ^ ell (D.Tmax x) ≤ D.A_exp * ell (ell (D.clockX x)) + D.B_exp := by
    have hA : 8 * D.c₁ ≤ D.A_exp := le_max_right _ _
    have hB : 8 * D.C₀ + 4 ≤ D.B_exp := le_max_right _ _
    dsimp only [Tmax] at h1 ⊢
    nlinarith
  exact (Nat.pow_le_pow_right (by decide) hexp).trans
    (two_pow_lin_ell_le_polyClock D.A_exp D.B_exp (D.clockX x))

private lemma tmax_le_mclk (x : Fin p → ℕ) : D.Tmax x ≤ ell (D.Mclk x) := by
  have hBpos : 1 ≤ D.B := by dsimp [B, stepWidth_eq]; omega
  have hle : D.Tmax x ≤ (D.Tmax x + 1) * D.B := by nlinarith
  exact (hle.trans Nat.lt_two_pow_self.le).trans (D.traceBound x)

private lemma b_le_mclk (x : Fin p → ℕ) : D.B ≤ ell (D.Mclk x) := by
  have h1 : D.B ≤ (D.Tmax x + 1) * D.B := Nat.le_mul_of_pos_left D.B (Nat.succ_pos _)
  exact (h1.trans Nat.lt_two_pow_self.le).trans (D.traceBound x)

private lemma stepAt_gen {base : FuncClass} {S : SchemaFlags} (H : HasACDLCore base S)
    (hClock : Generated base S D.clockX) :
    Generated base S D.Tmax ∧ Generated base S D.Mclk ∧ Generated base S D.stepAt := by
  have hTmax_gen : Generated base S D.Tmax :=
    H.add (H.constMul D.c₁ (H.ell (H.ell hClock))) (H.const p D.C₀)
  have hMclk_gen : Generated base S D.Mclk :=
    H.polyClock_gen D.Dexp (H.add (H.twoMul hClock) (H.one p))
  have hM2 := Generated.reindex hMclk_gen (fun i : Fin p => i.succ.succ)
  have hT2 := Generated.reindex hTmax_gen (fun i : Fin p => i.succ.succ)
  have hMin : Generated base S (fun v : Fin (p + 2) → ℕ =>
      min (v 0) (D.Tmax (fun i => v i.succ.succ))) :=
    (H.ifNat (H.leInd (.proj 0) hT2) hT2 (.proj 0)).of_eq fun v => by
      dsimp only [ifNat]; by_cases h : v 0 ≤ D.Tmax (fun i => v i.succ.succ)
      · simp [h]
      · simp [h, min_eq_right (by omega : D.Tmax (fun i => v i.succ.succ) ≤ v 0)]
  have hPos : Generated base S (fun v : Fin (p + 2) → ℕ =>
      min (v 0) (D.Tmax (fun i => v i.succ.succ)) * D.B) :=
    (H.constMul D.B hMin).of_eq fun v => mul_comm _ _
  have hStepAt_gen : Generated base S D.stepAt := by
    refine sliceBits_gen H hM2 (.proj 1) hPos (H.const (p + 2) D.B) ?_ ?_
    · intro v
      have h1 : min (v 0) (D.Tmax (fun i => v i.succ.succ)) * D.B ≤
          (D.Tmax (fun i => v i.succ.succ) + 1) * D.B :=
        Nat.mul_le_mul_right D.B ((min_le_right _ _).trans (Nat.le_succ _))
      exact (h1.trans Nat.lt_two_pow_self.le).trans (D.traceBound _)
    · intro v; exact D.b_le_mclk _
  exact ⟨hTmax_gen, hMclk_gen, hStepAt_gen⟩

private lemma shiftedPos_gen {base : FuncClass} {S : SchemaFlags} (H : HasACDLCore base S)
    (hTmax_gen : Generated base S D.Tmax) (hMclk_gen : Generated base S D.Mclk)
    (hStepAt_gen : Generated base S D.stepAt) (r : Fin (D.k + 1)) :
    Generated base S (D.shiftedPos r) := by
  have hM2 := Generated.reindex hMclk_gen (fun i : Fin p => i.succ.succ)
  have hT2 := Generated.reindex hTmax_gen (fun i : Fin p => i.succ.succ)
  have hm2 := H.ell hT2
  have hL2 : Generated base S (fun v : Fin (p + 2) → ℕ =>
      min (v 0) (D.Tmax (fun i => v i.succ.succ))) :=
    (H.ifNat (H.leInd (.proj 0) hT2) hT2 (.proj 0)).of_eq fun v => by
      dsimp only [ifNat]; by_cases h : v 0 ≤ D.Tmax (fun i => v i.succ.succ)
      · simp [h]
      · simp [h, min_eq_right (by omega : D.Tmax (fun i => v i.succ.succ) ≤ v 0)]
  have hStep3 : Generated base S (fun u : Fin (p + 3) → ℕ =>
      D.stepAt (Fin.cons (u 0) (Fin.cons (u 2) (fun i => u i.succ.succ.succ)))) :=
    Generated.apply_cons hStepAt_gen (.proj 0)
      (Fin.cases (.proj 2) fun i => .proj i.succ.succ.succ)
  have hPlusBody : Generated base S (fun u : Fin (p + 3) → ℕ =>
      decMovePlus D.M D.e r
        (D.stepAt (Fin.cons (u 0) (Fin.cons (u 2) (fun i => u i.succ.succ.succ))))) :=
    (H.finiteTable_gen hStep3 (2 ^ D.B) (decMovePlus D.M D.e r)).of_eq fun u =>
      ite_eq_left (Nat.mod_lt _ (Nat.two_pow_pos D.B))
  have hMinusBody : Generated base S (fun u : Fin (p + 3) → ℕ =>
      decMoveMinus D.M D.e r
        (D.stepAt (Fin.cons (u 0) (Fin.cons (u 2) (fun i => u i.succ.succ.succ))))) :=
    (H.finiteTable_gen hStep3 (2 ^ D.B) (decMoveMinus D.M D.e r)).of_eq fun u =>
      ite_eq_left (Nat.mod_lt _ (Nat.two_pow_pos D.B))
  have hSumPlus := smallBcount_gen H hM2 hm2 hL2 hPlusBody
    (fun s v => decMovePlus_le_one D.M D.e r _)
    (fun v => (min_le_right _ _).trans (lt_two_pow_ell _).le)
    (fun v => D.smallBound _)
  have hSumMinus := smallBcount_gen H hM2 hm2 hL2 hMinusBody
    (fun s v => decMoveMinus_le_one D.M D.e r _)
    (fun v => (min_le_right _ _).trans (lt_two_pow_ell _).le)
    (fun v => D.smallBound _)
  exact H.sub (H.add hT2 hSumPlus) hSumMinus

private lemma cellAt_gen {base : FuncClass} {S : SchemaFlags} (H : HasACDLCore base S)
    (hMclk_gen : Generated base S D.Mclk) (hStepAt_gen : Generated base S D.stepAt)
    (hShiftedPos_gen : ∀ r, Generated base S (D.shiftedPos r)) (r : Fin (D.k + 1)) :
    Generated base S (D.cellAt r) := by
  classical
  let wrotePred : (Fin (p + 4) → ℕ) → ℕ := fun z =>
    if z 0 < z 2 ∧
        decWrites D.M D.e r (D.stepAt (Fin.cons (z 0) (Fin.cons (z 3)
          (fun i => z i.succ.succ.succ.succ)))) = 1 ∧
        D.shiftedPos r (Fin.cons (z 0) (Fin.cons (z 3)
          (fun i => z i.succ.succ.succ.succ))) = z 1
    then 1 else 0
  have hWrotePred : Generated base S wrotePred := by
    have hLt := H.ltInd (.proj (p := p + 4) 0) (.proj 2)
    have hSt4 : Generated base S (fun z : Fin (p + 4) → ℕ =>
        D.stepAt (Fin.cons (z 0) (Fin.cons (z 3) (fun i => z i.succ.succ.succ.succ)))) :=
      Generated.apply_cons hStepAt_gen (.proj 0)
        (Fin.cases (.proj 3) fun i => .proj i.succ.succ.succ.succ)
    have hWr := (H.finiteTable_gen hSt4 (2 ^ D.B) (decWrites D.M D.e r)).of_eq fun z =>
      ite_eq_left (Nat.mod_lt _ (Nat.two_pow_pos D.B))
    have hPos : Generated base S (fun z : Fin (p + 4) → ℕ =>
        D.shiftedPos r (Fin.cons (z 0) (Fin.cons (z 3) (fun i => z i.succ.succ.succ.succ)))) :=
      Generated.apply_cons (hShiftedPos_gen r) (.proj 0)
        (Fin.cases (.proj 3) fun i => .proj i.succ.succ.succ.succ)
    exact (H.andInd hLt (H.andInd hWr (H.eqInd hPos (.proj 1)))).of_eq fun z => by
      dsimp only [wrotePred]
      by_cases h1 : z 0 < z 2 <;>
        by_cases h2 : decWrites D.M D.e r (D.stepAt (Fin.cons (z 0) (Fin.cons (z 3)
          (fun i => z i.succ.succ.succ.succ)))) = 1 <;>
        by_cases h3 : D.shiftedPos r (Fin.cons (z 0) (Fin.cons (z 3)
          (fun i => z i.succ.succ.succ.succ))) = z 1 <;>
        simp [h1, h2, h3]
  let noLater : (Fin (p + 5) → ℕ) → ℕ := fun z =>
    if (z 1 < z 0 ∧ z 0 < z 3) →
        wrotePred (Fin.cons (z 0) (Fin.cons (z 2) (Fin.cons (z 3)
          (Fin.cons (z 4) (fun i => z i.succ.succ.succ.succ.succ))))) = 0
    then 1 else 0
  have hNoLater : Generated base S noLater := by
    have hCond := H.andInd (H.ltInd (.proj (p := p + 5) 1) (.proj 0))
      (H.ltInd (.proj (p := p + 5) 0) (.proj 3))
    have hWr' : Generated base S (fun z : Fin (p + 5) → ℕ =>
        wrotePred (Fin.cons (z 0) (Fin.cons (z 2) (Fin.cons (z 3)
          (Fin.cons (z 4) (fun i => z i.succ.succ.succ.succ.succ)))))) :=
      Generated.apply_cons hWrotePred (.proj 0)
        (Fin.cases (.proj 2) (Fin.cases (.proj 3)
          (Fin.cases (.proj 4) fun i => .proj i.succ.succ.succ.succ.succ)))
    exact (H.ifNat hCond (H.one (p + 5)) (H.eqInd hWr' (H.zero (p + 5)))).of_eq fun z => by
      dsimp only [noLater, ifNat]
      by_cases h1 : z 1 < z 0 ∧ z 0 < z 3 <;>
        by_cases h2 : wrotePred (Fin.cons (z 0) (Fin.cons (z 2) (Fin.cons (z 3)
          (Fin.cons (z 4) (fun i => z i.succ.succ.succ.succ.succ))))) = 0 <;>
        simp [h1, h2]
  have hAllNoLater := H.boundedForall
    (Generated.reindex hMclk_gen (fun i : Fin p => i.succ.succ.succ.succ)) hNoLater
    (fun _ _ => by dsimp only [noLater]; split_ifs <;> omega)
  have hIsLast := H.andInd hWrotePred hAllNoLater
  have hSt4 : Generated base S (fun z : Fin (p + 4) → ℕ =>
      D.stepAt (Fin.cons (z 0) (Fin.cons (z 3) (fun i => z i.succ.succ.succ.succ)))) :=
    Generated.apply_cons hStepAt_gen (.proj 0)
      (Fin.cases (.proj 3) fun i => .proj i.succ.succ.succ.succ)
  have hSym4 : Generated base S (fun z : Fin (p + 4) → ℕ =>
      decWriteSym D.M D.e r (D.stepAt (Fin.cons (z 0) (Fin.cons (z 3)
        (fun i => z i.succ.succ.succ.succ))))) :=
    (H.finiteTable_gen hSt4 (2 ^ D.B) (decWriteSym D.M D.e r)).of_eq fun z =>
      ite_eq_left (Nat.mod_lt _ (Nat.two_pow_pos D.B))
  have hM3 := Generated.reindex hMclk_gen (fun i : Fin p => i.succ.succ.succ)
  have hEx1 := H.boundedExists hM3 (H.andInd hIsLast (H.eqInd hSym4 (H.one (p + 4))))
    (fun _ _ => by split_ifs <;> omega)
  have hEx2 := H.boundedExists hM3 (H.andInd hIsLast (H.eqInd hSym4 (H.const (p + 4) 2)))
    (fun _ _ => by split_ifs <;> omega)
  let hitSym : ℕ → (Fin (p + 3) → ℕ) → Prop := fun v u =>
    ∃ s ≤ ell (D.Mclk (fun i => u i.succ.succ.succ)),
      ((s < u 1 ∧ decWrites D.M D.e r (D.stepAt (Fin.cons s (Fin.cons (u 2)
          (fun i => u i.succ.succ.succ)))) = 1 ∧
        D.shiftedPos r (Fin.cons s (Fin.cons (u 2) (fun i => u i.succ.succ.succ))) = u 0) ∧
       ∀ s' ≤ ell (D.Mclk (fun i => u i.succ.succ.succ)), (s < s' ∧ s' < u 1) →
         ¬(s' < u 1 ∧ decWrites D.M D.e r (D.stepAt (Fin.cons s' (Fin.cons (u 2)
             (fun i => u i.succ.succ.succ)))) = 1 ∧
           D.shiftedPos r (Fin.cons s' (Fin.cons (u 2) (fun i => u i.succ.succ.succ))) = u 0)) ∧
      decWriteSym D.M D.e r (D.stepAt (Fin.cons s (Fin.cons (u 2)
        (fun i => u i.succ.succ.succ)))) = v
  have hMatch : ∀ (u : Fin (p + 3) → ℕ) (v : ℕ),
      (∃ s ≤ ell (D.Mclk (fun i => u i.succ.succ.succ)),
        (if (if wrotePred (Fin.cons s u) = 1 ∧
            (if ∀ s' ≤ ell (D.Mclk (fun i => u i.succ.succ.succ)),
                noLater (Fin.cons s' (Fin.cons s u)) = 1 then 1 else 0) = 1
            then 1 else 0) = 1 ∧
            (if decWriteSym D.M D.e r (D.stepAt (Fin.cons s (Fin.cons (u 2)
                (fun i => u i.succ.succ.succ)))) = v then 1 else 0) = 1
        then 1 else 0) = 1) ↔ hitSym v u := fun u v => by
    refine exists_congr fun s => and_congr_right fun _ => ?_
    have hnl : ∀ s', noLater (Fin.cons s' (Fin.cons s u)) = 1 ↔
        ((s < s' ∧ s' < u 1) →
          ¬(s' < u 1 ∧ decWrites D.M D.e r (D.stepAt (Fin.cons s' (Fin.cons (u 2)
              (fun i => u i.succ.succ.succ)))) = 1 ∧
            D.shiftedPos r (Fin.cons s' (Fin.cons (u 2) (fun i => u i.succ.succ.succ))) =
              u 0)) := by
      intro s'; dsimp only [noLater, wrotePred]
      simp only [show (4 : Fin (p + 5)) = Fin.succ 3 from rfl,
        show (3 : Fin (p + 5)) = Fin.succ 2 from rfl,
        show (2 : Fin (p + 5)) = Fin.succ 1 from rfl,
        show (3 : Fin (p + 4)) = Fin.succ 2 from rfl,
        show (2 : Fin (p + 4)) = Fin.succ 1 from rfl,
        show (2 : Fin (p + 3)) = Fin.succ 1 from rfl,
        Fin.cons_zero, Fin.cons_one, Fin.cons_succ]
      have haux : ∀ (A B : Prop) [Decidable A] [Decidable B],
          (if A → (if B then 1 else 0) = 0 then 1 else 0) = 1 ↔ (A → ¬B) := by
        intro A B _ _
        by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]
      exact haux _ _
    have hwp : wrotePred (Fin.cons s u) = 1 ↔
        (s < u 1 ∧ decWrites D.M D.e r (D.stepAt (Fin.cons s (Fin.cons (u 2)
            (fun i => u i.succ.succ.succ)))) = 1 ∧
          D.shiftedPos r (Fin.cons s (Fin.cons (u 2) (fun i => u i.succ.succ.succ))) = u 0) := by
      dsimp only [wrotePred]
      simp only [show (3 : Fin (p + 4)) = Fin.succ 2 from rfl,
        show (2 : Fin (p + 4)) = Fin.succ 1 from rfl,
        Fin.cons_zero, Fin.cons_one, Fin.cons_succ]
      by_cases h : s < u 1 ∧ decWrites D.M D.e r (D.stepAt (Fin.cons s (Fin.cons (u 2)
          (fun i => u i.succ.succ.succ)))) = 1 ∧
        D.shiftedPos r (Fin.cons s (Fin.cons (u 2) (fun i => u i.succ.succ.succ))) = u 0
      · simp [h]
      · simp [h]
    have hite3 : ∀ (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R],
        (if (if P ∧ (if Q then 1 else 0) = 1 then 1 else 0) = 1 ∧
            (if R then 1 else 0) = 1 then 1 else 0) = 1 ↔ (P ∧ Q) ∧ R := by
      intro P Q R _ _ _
      by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;> simp [hP, hQ, hR]
    simp_rw [hnl, hwp]
    exact hite3 _ _ _
  have hEx1' : Generated base S (fun u => if hitSym 1 u then 1 else 0) :=
    hEx1.of_eq fun u => by
      simp only [show (3 : Fin (p + 4)) = Fin.succ 2 from rfl, Fin.cons_zero, Fin.cons_succ]
      exact if_congr (hMatch u 1) rfl rfl
  have hEx2' : Generated base S (fun u => if hitSym 2 u then 1 else 0) :=
    hEx2.of_eq fun u => by
      simp only [show (3 : Fin (p + 4)) = Fin.succ 2 from rfl, Fin.cons_zero, Fin.cons_succ]
      exact if_congr (hMatch u 2) rfl rfl
  refine (H.ifNat hEx1' (H.ifNat hEx2' (H.zero (p + 3)) (H.const (p + 3) 2))
    (H.one (p + 3))).of_eq fun u => ?_
  dsimp only [cellAt, ifNat]
  change (if (if hitSym 1 u then 1 else 0) = 0 then
      if (if hitSym 2 u then 1 else 0) = 0 then 0 else 2 else 1) =
    if hitSym 1 u then 1 else if hitSym 2 u then 2 else 0
  by_cases h1 : hitSym 1 u
  · simp [h1]
  · by_cases h2 : hitSym 2 u <;> simp [h1, h2]

private lemma validTrace_gen {base : FuncClass} {S : SchemaFlags} (H : HasACDLCore base S)
    (hClock : Generated base S D.clockX)
    (hOracle : Generated base S (fun v : Fin (p + 1) → ℕ =>
      optBoolCode ((D.w (Fin.tail v))[v 0]?))) :
    Generated base S D.Mclk ∧ Generated base S D.validTrace := by
  classical
  obtain ⟨hTmax_gen, hMclk_gen, hStepAt_gen⟩ := D.stepAt_gen H hClock
  have hTableStep : ∀ (f : ℕ → ℕ),
      Generated base S (fun v : Fin (p + 2) → ℕ => f (D.stepAt v)) := fun f =>
    (H.finiteTable_gen hStepAt_gen (2 ^ D.B) f).of_eq fun v =>
      ite_eq_left (Nat.mod_lt _ (Nat.two_pow_pos D.B))
  have hShiftedPos_gen : ∀ r, Generated base S (D.shiftedPos r) :=
    fun r => D.shiftedPos_gen H hTmax_gen hMclk_gen hStepAt_gen r
  have hCellAt_gen : ∀ r, Generated base S (D.cellAt r) :=
    fun r => D.cellAt_gen H hMclk_gen hStepAt_gen hShiftedPos_gen r
  have hFbAt_gen : Generated base S D.fbAt := by
    have hM2 := Generated.reindex hMclk_gen (fun i : Fin p => i.succ.succ)
    have hT2 := Generated.reindex hTmax_gen (fun i : Fin p => i.succ.succ)
    have hIsBlank : Generated base S (fun u : Fin (p + 3) → ℕ =>
        if D.cellAt 0 (Fin.cons (D.Tmax (fun i => u i.succ.succ.succ) + u 0) (Fin.tail u)) = 0
        then 1 else 0) :=
      H.eqInd (Generated.apply_cons (hCellAt_gen 0)
        (H.add (Generated.reindex hTmax_gen (fun i => i.succ.succ.succ)) (.proj 0))
        (fun i => .proj i.succ)) (H.zero (p + 3))
    exact H.boundedMin_gen hM2 hM2 hT2 hT2 (.proj 0) hIsBlank
      (fun v => D.tmax_le_mclk _)
      (fun j v hj _ => (hj.trans (D.tmax_le_mclk _)).trans_lt Nat.lt_two_pow_self)
  have hAddrAt_gen : Generated base S D.addrAt := by
    have hM2 := Generated.reindex hMclk_gen (fun i : Fin p => i.succ.succ)
    have hBit : Generated base S (fun u : Fin (p + 3) → ℕ =>
        if u 0 < D.fbAt (Fin.tail u) ∧
            D.cellAt 0 (Fin.cons (D.Tmax (fun i => u i.succ.succ.succ) + u 0) (Fin.tail u)) = 2
        then 1 else 0) :=
      (H.andInd (H.ltInd (.proj 0) (Generated.reindex hFbAt_gen Fin.succ))
        (H.eqInd (Generated.apply_cons (hCellAt_gen 0)
          (H.add (Generated.reindex hTmax_gen (fun i => i.succ.succ.succ)) (.proj 0))
          (fun i => .proj i.succ)) (H.const (p + 3) 2))).of_eq fun u => by
        have htail : (fun j : Fin (p + 2) => u j.succ) = Fin.tail u := rfl
        rw [htail]
        by_cases h1 : u 0 < D.fbAt (Fin.tail u) <;>
          by_cases h2 : D.cellAt 0 (Fin.cons (D.Tmax (fun i => u i.succ.succ.succ) + u 0)
            (Fin.tail u)) = 2 <;>
          simp [h1, h2]
    exact (H.bitReconstruct hM2 hBit (fun _ _ => by split_ifs <;> omega)).of_eq fun v => rfl
  have hStepValid_gen : Generated base S D.stepValid := by
    have hT2 := Generated.reindex hTmax_gen (fun i : Fin p => i.succ.succ)
    have hStepNext : Generated base S (fun v : Fin (p + 2) → ℕ =>
        D.stepAt (Fin.cons (v 0 + 1) (Fin.cons (v 1) (fun i => v i.succ.succ)))) :=
      Generated.apply_cons hStepAt_gen (H.add (.proj 0) (H.one (p + 2)))
        (Fin.cases (.proj 1) fun i => .proj i.succ.succ)
    have hNextSt := (H.finiteTable_gen hStepNext (2 ^ D.B) (decState D.nS)).of_eq fun v =>
      ite_eq_left (Nat.mod_lt _ (Nat.two_pow_pos D.B))
    have hNextAc := (H.finiteTable_gen hStepNext (2 ^ D.B) (decAcc D.nS)).of_eq fun v =>
      ite_eq_left (Nat.mod_lt _ (Nat.two_pow_pos D.B))
    have hTrans := H.ifNat (H.ltInd (.proj 0) hT2) (H.one (p + 2))
      (H.andInd (H.eqInd hNextSt (hTableStep (decNextState D.M D.e)))
        (H.eqInd hNextAc (hTableStep (decNextAcc D.M D.e))))
    have hTapes := H.finForall (D.k + 1)
      (fun r v => if decWs D.nS r.val (D.stepAt v) = D.cellAt r (Fin.cons (D.shiftedPos r v) v)
        then 1 else 0)
      (fun r => H.eqInd (hTableStep (decWs D.nS r.val))
        (Generated.apply_cons (hCellAt_gen r) (hShiftedPos_gen r) (fun i => .proj i)))
    have hOrac := Generated.apply_cons hOracle hAddrAt_gen (fun i => .proj i.succ.succ)
    have hInp := H.eqInd (hTableStep (decInp D.nS)) hOrac
    have hBody := H.andInd hTrans (H.andInd hTapes hInp)
    refine (H.ifNat (H.leInd (.proj 0) hT2) (H.one (p + 2)) hBody).of_eq fun v => ?_
    dsimp only [stepValid, ifNat]
    by_cases hle : v 0 ≤ D.Tmax (fun i => v i.succ.succ)
    · rw [ite_eq_left hle, ite_eq_right Nat.one_ne_zero]
      have hTp_iff : (if ∀ r : Fin (D.k + 1),
          (if decWs D.nS r.val (D.stepAt v) = D.cellAt r (Fin.cons (D.shiftedPos r v) v)
            then 1 else 0) = 1 then 1 else 0) = 1 ↔
          (∀ r : Fin (D.k + 1), decWs D.nS r.val (D.stepAt v) =
            D.cellAt r (Fin.cons (D.shiftedPos r v) v)) := by
        split_ifs with h
        · simp only [true_iff]; intro r; have := h r; split_ifs at this; assumption
        · simp only [false_iff]
          intro hall; apply h; intro r; rw [ite_eq_left (hall r)]
      by_cases hc : (v 0 < D.Tmax (fun i => v i.succ.succ) →
            decState D.nS (D.stepAt (Fin.cons (v 0 + 1)
              (Fin.cons (v 1) (fun i => v i.succ.succ)))) =
              decNextState D.M D.e (D.stepAt v) ∧
            decAcc D.nS (D.stepAt (Fin.cons (v 0 + 1)
              (Fin.cons (v 1) (fun i => v i.succ.succ)))) =
              decNextAcc D.M D.e (D.stepAt v)) ∧
          (∀ r : Fin (D.k + 1), decWs D.nS r.val (D.stepAt v) =
            D.cellAt r (Fin.cons (D.shiftedPos r v) v)) ∧
          decInp D.nS (D.stepAt v) = optBoolCode ((D.w (fun i => v i.succ.succ))[D.addrAt v]?)
      · rw [ite_eq_left (fun _ => hc)]
        have h1 : (if (if v 0 < D.Tmax (fun i => v i.succ.succ) then 1 else 0) = 0 then 1
            else if (if decState D.nS (D.stepAt (Fin.cons (v 0 + 1) (Fin.cons (v 1)
                (fun i => v i.succ.succ)))) = decNextState D.M D.e (D.stepAt v)
                then 1 else 0) = 1 ∧
              (if decAcc D.nS (D.stepAt (Fin.cons (v 0 + 1) (Fin.cons (v 1)
                (fun i => v i.succ.succ)))) = decNextAcc D.M D.e (D.stepAt v)
                then 1 else 0) = 1
            then 1 else 0) = 1 := by
          by_cases hlt : v 0 < D.Tmax (fun i => v i.succ.succ)
          · have h2 := hc.1 hlt
            simp [hlt, h2.1, h2.2]
          · simp [hlt]
        have h2 : (if ∀ r : Fin (D.k + 1),
            (if decWs D.nS r.val (D.stepAt v) = D.cellAt r (Fin.cons (D.shiftedPos r v) v)
              then 1 else 0) = 1 then 1 else 0) = 1 := hTp_iff.mpr hc.2.1
        have h3 : (if decInp D.nS (D.stepAt v) =
            optBoolCode ((D.w (Fin.tail (Fin.cons (α := fun _ => ℕ) (D.addrAt v)
              (fun i => v i.succ.succ))))[D.addrAt v]?) then 1 else 0) = 1 := by
          simp only [Fin.tail_cons]; exact ite_eq_left hc.2.2
        exact ite_eq_left ⟨h1, ite_eq_left ⟨h2, h3⟩⟩
      · conv_rhs => rw [ite_eq_right (fun h => hc (h hle))]
        refine ite_eq_right fun h1 => ?_
        apply hc
        have ht2 : (if ∀ r : Fin (D.k + 1),
            (if decWs D.nS r.val (D.stepAt v) = D.cellAt r (Fin.cons (D.shiftedPos r v) v)
              then 1 else 0) = 1 then 1 else 0) = 1 ∧
            (if decInp D.nS (D.stepAt v) =
              optBoolCode ((D.w (Fin.tail (Fin.cons (α := fun _ => ℕ) (D.addrAt v)
                (fun i => v i.succ.succ))))[D.addrAt v]?) then 1 else 0) = 1 := by
          have h := h1.2
          simp only [Fin.cons_zero] at h
          by_contra hneg
          rw [ite_eq_right hneg] at h
          exact Nat.zero_ne_one h
        refine ⟨?_, hTp_iff.mp ht2.1, ?_⟩
        · intro hlt
          have ht1 := h1.1
          simp only [hlt, ↓reduceIte, Nat.one_ne_zero] at ht1
          have hpair : (if decState D.nS (D.stepAt (Fin.cons (v 0 + 1) (Fin.cons (v 1)
                (fun i => v i.succ.succ)))) = decNextState D.M D.e (D.stepAt v)
                then 1 else 0) = 1 ∧
              (if decAcc D.nS (D.stepAt (Fin.cons (v 0 + 1) (Fin.cons (v 1)
                (fun i => v i.succ.succ)))) = decNextAcc D.M D.e (D.stepAt v)
                then 1 else 0) = 1 := by
            by_contra hneg; rw [ite_eq_right hneg] at ht1; exact Nat.zero_ne_one ht1
          exact ⟨by by_contra h; rw [ite_eq_right h] at hpair; exact Nat.zero_ne_one hpair.1,
            by by_contra h; rw [ite_eq_right h] at hpair; exact Nat.zero_ne_one hpair.2⟩
        · have h3 := ht2.2
          simp only [Fin.tail_cons] at h3
          by_contra h; rw [ite_eq_right h] at h3; exact Nat.zero_ne_one h3
    · rw [ite_eq_right hle, ite_eq_left rfl, ite_eq_left (fun h => absurd h hle)]
  have hAllSteps_gen : Generated base S D.allSteps :=
    H.boundedForall (Generated.reindex hMclk_gen Fin.succ) hStepValid_gen
      (fun _ _ => by dsimp only [stepValid]; split_ifs <;> omega)
  have hValidTrace_gen : Generated base S D.validTrace := by
    have hT1 := Generated.reindex hTmax_gen Fin.succ
    have hStep0 : Generated base S (fun v : Fin (p + 1) → ℕ =>
        D.stepAt (Fin.cons 0 (Fin.cons (v 0) (Fin.tail v)))) :=
      Generated.apply_cons hStepAt_gen (H.zero (p + 1)) (Fin.cases (.proj 0) fun i => .proj i.succ)
    have hStepT : Generated base S (fun v : Fin (p + 1) → ℕ =>
        D.stepAt (Fin.cons (D.Tmax (Fin.tail v)) (Fin.cons (v 0) (Fin.tail v)))) :=
      Generated.apply_cons hStepAt_gen hT1 (Fin.cases (.proj 0) fun i => .proj i.succ)
    have hSt0 := (H.finiteTable_gen hStep0 (2 ^ D.B) (decState D.nS)).of_eq fun v =>
      ite_eq_left (Nat.mod_lt _ (Nat.two_pow_pos D.B))
    have hAc0 := (H.finiteTable_gen hStep0 (2 ^ D.B) (decAcc D.nS)).of_eq fun v =>
      ite_eq_left (Nat.mod_lt _ (Nat.two_pow_pos D.B))
    have hStT := (H.finiteTable_gen hStepT (2 ^ D.B) (decState D.nS)).of_eq fun v =>
      ite_eq_left (Nat.mod_lt _ (Nat.two_pow_pos D.B))
    have hAcT := (H.finiteTable_gen hStepT (2 ^ D.B) (decAcc D.nS)).of_eq fun v =>
      ite_eq_left (Nat.mod_lt _ (Nat.two_pow_pos D.B))
    have hInit := H.andInd (H.eqInd hSt0 (H.const (p + 1) (optStateCode D.e (some D.M.q₀))))
      (H.eqInd hAc0 (H.zero (p + 1)))
    have hFin' := H.andInd (H.eqInd hStT (H.zero (p + 1))) (H.eqInd hAcT (H.one (p + 1)))
    exact (H.andInd hInit (H.andInd hAllSteps_gen hFin')).of_eq fun v => by
      dsimp only [validTrace]
      simp only [Fin.cons_self_tail]
      by_cases h1 : decState D.nS (D.stepAt (Fin.cons 0 v)) =
          optStateCode D.e (some D.M.q₀) <;>
        by_cases h2 : decAcc D.nS (D.stepAt (Fin.cons 0 v)) = 0 <;>
        by_cases h3 : D.allSteps v = 1 <;>
        by_cases h4 : decState D.nS (D.stepAt (Fin.cons (D.Tmax (Fin.tail v)) v)) = 0 <;>
        by_cases h5 : decAcc D.nS (D.stepAt (Fin.cons (D.Tmax (Fin.tail v)) v)) = 1 <;>
        simp [h1, h2, h3, h4, h5]
  exact ⟨hMclk_gen, hValidTrace_gen⟩

private lemma validTrace_iff {L : Set (List Bool)}
    (hDec : ∀ word : List Bool,
      (D.M.run word (D.c₁ * ell word.length + D.c₂)).state = none ∧
      ((D.M.run word (D.c₁ * ell word.length + D.c₂)).accepted = true ↔ word ∈ L))
    (hLen : ∀ x, (D.w x).length ≤ D.C_len * (ell (D.clockX x) + 1)) (x : Fin p → ℕ) :
    (∃ W ≤ ell (D.Mclk x), D.validTrace (Fin.cons W x) = 1) ↔ D.w x ∈ L := by
  classical
  have hStepAt_lt : ∀ t W, D.stepAt (Fin.cons t (Fin.cons W x)) < 2 ^ D.B := fun t W =>
    Nat.mod_lt _ (Nat.two_pow_pos D.B)
  have hRunHalted : (D.M.run (D.w x) (D.Tmax x)).state = none ∧
      ((D.M.run (D.w x) (D.Tmax x)).accepted = true ↔ D.w x ∈ L) := by
    have hD := hDec (D.w x)
    have hmono := D.M.runFrom_mono_of_halted (D.w x) (RACfg.init D.M.q₀) (D.tmax_ge hLen x) hD.1
    rw [RandomAccessTM.run_eq_runFrom, hmono]
    exact hD
  have hPrefixMatch : ∀ (W t : ℕ), t ≤ D.Tmax x →
      (∀ s < t, D.stepAt (Fin.cons s (Fin.cons W x)) = stepCode D.M D.e (D.w x) s) →
      (∀ r : Fin (D.k + 1),
        (D.shiftedPos r (Fin.cons t (Fin.cons W x)) : ℤ) =
          (D.Tmax x : ℤ) + (D.M.run (D.w x) t).heads r) ∧
      (∀ r : Fin (D.k + 1), ∀ pos : ℕ,
        D.cellAt r (Fin.cons pos (Fin.cons t (Fin.cons W x))) =
          optBoolCode ((D.M.run (D.w x) t).tapes r ((pos : ℤ) - (D.Tmax x : ℤ)))) ∧
      D.fbAt (Fin.cons t (Fin.cons W x)) = firstBlank ((D.M.run (D.w x) t).tapes 0) ∧
      D.addrAt (Fin.cons t (Fin.cons W x)) = indexAddr ((D.M.run (D.w x) t).tapes 0) := by
    intro W t ht hprev
    have hpos_all : ∀ s ≤ t, ∀ r : Fin (D.k + 1),
        (D.shiftedPos r (Fin.cons s (Fin.cons W x)) : ℤ) =
          (D.Tmax x : ℤ) + (D.M.run (D.w x) s).heads r := fun s hs r => by
      have hsT : s ≤ D.Tmax x := hs.trans ht
      have hplus : ∑ u ∈ range s, decMovePlus D.M D.e r
            (D.stepAt (Fin.cons u (Fin.cons W x))) =
          ∑ u ∈ range s, decMovePlus D.M D.e r (stepCode D.M D.e (D.w x) u) :=
        Finset.sum_congr rfl fun u hu => by
          rw [hprev u (by have := Finset.mem_range.mp hu; omega)]
      have hminus : ∑ u ∈ range s, decMoveMinus D.M D.e r
            (D.stepAt (Fin.cons u (Fin.cons W x))) =
          ∑ u ∈ range s, decMoveMinus D.M D.e r (stepCode D.M D.e (D.w x) u) :=
        Finset.sum_congr rfl fun u hu => by
          rw [hprev u (by have := Finset.mem_range.mp hu; omega)]
      have hmin_le : ∑ u ∈ range s, decMoveMinus D.M D.e r (stepCode D.M D.e (D.w x) u) ≤
          D.Tmax x := by
        calc ∑ u ∈ range s, decMoveMinus D.M D.e r (stepCode D.M D.e (D.w x) u)
            ≤ ∑ _u ∈ range s, 1 := Finset.sum_le_sum fun u _ => decMoveMinus_le_one D.M D.e r _
          _ = s := by simp
          _ ≤ D.Tmax x := hsT
      change ((D.Tmax x + ∑ u ∈ range (min s (D.Tmax x)),
          decMovePlus D.M D.e r (D.stepAt (Fin.cons u (Fin.cons W x))) -
          ∑ u ∈ range (min s (D.Tmax x)),
          decMoveMinus D.M D.e r (D.stepAt (Fin.cons u (Fin.cons W x))) : ℕ) : ℤ) = _
      rw [min_eq_left hsT, hplus, hminus, head_run_eq D.M D.e (D.w x) s r]
      omega
    have hcell : ∀ r : Fin (D.k + 1), ∀ pos : ℕ,
        D.cellAt r (Fin.cons pos (Fin.cons t (Fin.cons W x))) =
          optBoolCode ((D.M.run (D.w x) t).tapes r ((pos : ℤ) - (D.Tmax x : ℤ))) := fun r pos => by
      rw [optBoolCode_tape_eq_lastWrite D.M D.e (D.w x) r t ((pos : ℤ) - (D.Tmax x : ℤ))]
      dsimp only [cellAt, lastWriteCell_eq_ite]
      simp only [Fin.cons_zero, Fin.cons_one, Fin.cons_succ]
      have hEquiv : ∀ v, (∃ s ≤ ell (D.Mclk x),
          ((s < t ∧ decWrites D.M D.e r (D.stepAt (Fin.cons s (Fin.cons W x))) = 1 ∧
            D.shiftedPos r (Fin.cons s (Fin.cons W x)) = pos) ∧
           ∀ s' ≤ ell (D.Mclk x), (s < s' ∧ s' < t) →
             ¬(s' < t ∧ decWrites D.M D.e r (D.stepAt (Fin.cons s' (Fin.cons W x))) = 1 ∧
               D.shiftedPos r (Fin.cons s' (Fin.cons W x)) = pos)) ∧
          decWriteSym D.M D.e r (D.stepAt (Fin.cons s (Fin.cons W x))) = v) ↔
          (∃ s < t, decWrites D.M D.e r (stepCode D.M D.e (D.w x) s) = 1 ∧
            (D.M.run (D.w x) s).heads r = (pos : ℤ) - (D.Tmax x : ℤ) ∧
            (∀ s', s < s' → s' < t →
              ¬(decWrites D.M D.e r (stepCode D.M D.e (D.w x) s') = 1 ∧
                (D.M.run (D.w x) s').heads r = (pos : ℤ) - (D.Tmax x : ℤ))) ∧
            decWriteSym D.M D.e r (stepCode D.M D.e (D.w x) s) = v) := fun v => by
        constructor
        · rintro ⟨s, _, ⟨⟨hst, hwr, hps⟩, hlast⟩, hsym⟩
          refine ⟨s, hst, by rwa [← hprev s hst], ?_, ?_, by rwa [← hprev s hst]⟩
          · have hp := hpos_all s hst.le r; omega
          · intro s' h1 h2 hcontra
            have hs'_le : s' ≤ ell (D.Mclk x) := (h2.le.trans ht).trans (D.tmax_le_mclk x)
            have hp' := hpos_all s' h2.le r
            exact hlast s' hs'_le ⟨h1, h2⟩ ⟨h2, by rw [hprev s' h2]; exact hcontra.1, by omega⟩
        · rintro ⟨s, hst, hwr, hhd, hlast, hsym⟩
          have hs_le : s ≤ ell (D.Mclk x) := (hst.le.trans ht).trans (D.tmax_le_mclk x)
          have hp := hpos_all s hst.le r
          refine ⟨s, hs_le, ⟨⟨hst, by rwa [hprev s hst], by omega⟩, ?_⟩, by rwa [hprev s hst]⟩
          intro s' _ ⟨h1, h2⟩ ⟨_, hwr', hps'⟩
          have hp' := hpos_all s' h2.le r
          exact hlast s' h1 h2 ⟨by rwa [← hprev s' h2], by omega⟩
      exact if_congr (hEquiv 1) rfl (if_congr (hEquiv 2) rfl rfl)
    have hfb : D.fbAt (Fin.cons t (Fin.cons W x)) = firstBlank ((D.M.run (D.w x) t).tapes 0) := by
      have hbl_eq : ∀ j, D.cellAt 0 (Fin.cons (D.Tmax x + j) (Fin.cons t (Fin.cons W x))) = 0 ↔
          (D.M.run (D.w x) t).tapes 0 (j : ℤ) = none := fun j => by
        rw [hcell 0 (D.Tmax x + j)]
        have hsub : ((D.Tmax x + j : ℕ) : ℤ) - (D.Tmax x : ℤ) = (j : ℤ) := by push_cast; omega
        rw [hsub]
        cases (D.M.run (D.w x) t).tapes 0 (j : ℤ) with
        | none => simp
        | some b => cases b <;> simp
      have hfb_le : firstBlank ((D.M.run (D.w x) t).tapes 0) ≤ D.Tmax x :=
        (firstBlank_run_le D.M (D.w x) t).trans ht
      have hex_none : ∃ j : ℕ, (D.M.run (D.w x) t).tapes 0 (j : ℤ) = none :=
        ⟨D.Tmax x, tape_none_of_gt D.M (D.w x) t 0 (by simp [ht])⟩
      have hexB : ∃ j ≤ D.Tmax x,
          (if D.cellAt 0 (Fin.cons (D.Tmax x + j) (Fin.cons t (Fin.cons W x))) = 0 then 1 else 0) =
            1 :=
        ⟨D.Tmax x, le_rfl, ite_eq_left ((hbl_eq (D.Tmax x)).mpr
          (tape_none_of_gt D.M (D.w x) t 0 (by simp [ht])))⟩
      obtain ⟨⟨j₀, hj₀le, hj₀p, hj₀eq⟩, hmin⟩ :=
        boundedMinVal_spec (B := D.Tmax x) (g := fun j => j)
          (P := fun j => if D.cellAt 0 (Fin.cons (D.Tmax x + j) (Fin.cons t (Fin.cons W x))) = 0
            then 1 else 0) (d := D.Tmax x) hexB
      change boundedMinVal (D.Tmax x) (fun j => j)
        (fun j => if D.cellAt 0 (Fin.cons (D.Tmax x + j) (Fin.cons t (Fin.cons W x))) = 0
          then 1 else 0) (D.Tmax x) = _
      rw [← hj₀eq]
      have hj₀none : (D.M.run (D.w x) t).tapes 0 (j₀ : ℤ) = none := by
        split_ifs at hj₀p with h; exact (hbl_eq j₀).mp h
      rw [firstBlank_eq_dite]
      rw [dite_eq_left hex_none]
      refine le_antisymm ?_ (Nat.find_min' hex_none hj₀none)
      rw [hj₀eq]
      have hspec := Nat.find_spec hex_none
      have hle' : Nat.find hex_none ≤ D.Tmax x := by
        have : firstBlank ((D.M.run (D.w x) t).tapes 0) = Nat.find hex_none := by
          rw [firstBlank_eq_dite]; rw [dite_eq_left hex_none]
        omega
      exact hmin (Nat.find hex_none) hle' (ite_eq_left ((hbl_eq _).mpr hspec))
    have haddr : D.addrAt (Fin.cons t (Fin.cons W x)) =
        indexAddr ((D.M.run (D.w x) t).tapes 0) := by
      change ∑ j ∈ range (ell (D.Mclk x)),
        (if j < D.fbAt (Fin.cons t (Fin.cons W x)) ∧
            D.cellAt 0 (Fin.cons (D.Tmax x + j) (Fin.cons t (Fin.cons W x))) = 2 then 1 else 0) *
          2 ^ j = _
      rw [hfb]
      rw [indexAddr_eq_sum]
      have hfb_le : firstBlank ((D.M.run (D.w x) t).tapes 0) ≤ ell (D.Mclk x) :=
        ((firstBlank_run_le D.M (D.w x) t).trans ht).trans (D.tmax_le_mclk x)
      rw [← Finset.sum_subset (Finset.range_mono hfb_le)]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j < firstBlank ((D.M.run (D.w x) t).tapes 0) := Finset.mem_range.mp hj
        rw [hcell 0 (D.Tmax x + j)]
        have hsub : ((D.Tmax x + j : ℕ) : ℤ) - (D.Tmax x : ℤ) = (j : ℤ) := by push_cast; omega
        rw [hsub]
        cases (D.M.run (D.w x) t).tapes 0 (j : ℤ) with
        | none => simp
        | some b => cases b <;> simp [hjlt]
      · intro j _ hj
        have hge : ¬j < firstBlank ((D.M.run (D.w x) t).tapes 0) := fun h =>
          hj (Finset.mem_range.mpr h)
        simp [hge]
    exact ⟨hpos_all t le_rfl, hcell, hfb, haddr⟩
  have hCodeEq : ∀ c t, c < 2 ^ D.B →
      decState D.nS c = optStateCode D.e (D.M.run (D.w x) t).state →
      decAcc D.nS c = (D.M.run (D.w x) t).accepted.toNat →
      decInp D.nS c = optBoolCode ((D.w x)[indexAddr ((D.M.run (D.w x) t).tapes 0)]?) →
      (∀ r : Fin (D.k + 1),
        decWs D.nS r.val c =
          optBoolCode ((D.M.run (D.w x) t).tapes r ((D.M.run (D.w x) t).heads r))) →
      c = stepCode D.M D.e (D.w x) t := by
    intro c t hc hst hac hin hws
    have hc2 := stepCode_lt D.M D.e (D.w x) t
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < D.B
    · have hbit_slice : ∀ v pos wid idx, idx < wid →
          (sliceBits v pos wid).testBit idx = v.testBit (pos + idx) := fun v pos wid idx hidx => by
        rw [sliceBits_eq_div_mod]
        rw [Nat.testBit_mod_two_pow, decide_eq_true hidx, Bool.true_and, Nat.testBit_div_two_pow,
          Nat.add_comm]
      by_cases j1 : j < stateBits D.nS
      · have h := congrArg (fun z => z.testBit j)
          (hst.trans (decState_stepCode D.M D.e (D.w x) t).symm)
        rw [decState_eq_slice, decState_eq_slice, hbit_slice _ 0 (stateBits D.nS) j j1,
          hbit_slice _ 0 (stateBits D.nS) j j1, zero_add] at h
        exact h
      · by_cases j2 : j = stateBits D.nS
        · subst j2
          have h := congrArg (fun z => z.testBit 0)
            (hac.trans (decAcc_stepCode D.M D.e (D.w x) t).symm)
          rw [decAcc_eq_slice, decAcc_eq_slice, hbit_slice _ (stateBits D.nS) 1 0 (by decide),
            hbit_slice _ (stateBits D.nS) 1 0 (by decide), add_zero] at h
          exact h
        · by_cases j3 : j < stateBits D.nS + 3
          · have hidx : j - (stateBits D.nS + 1) < 2 := by omega
            have h := congrArg (fun z => z.testBit (j - (stateBits D.nS + 1)))
              (hin.trans (decInp_stepCode D.M D.e (D.w x) t).symm)
            have hpos : stateBits D.nS + 1 + (j - (stateBits D.nS + 1)) = j := by omega
            rw [decInp_eq_slice, decInp_eq_slice, hbit_slice _ (stateBits D.nS + 1) 2 _ hidx,
              hbit_slice _ (stateBits D.nS + 1) 2 _ hidx, hpos] at h
            exact h
          · set rVal := (j - (stateBits D.nS + 3)) / 2
            set idx := (j - (stateBits D.nS + 3)) % 2
            have hrlt : rVal < D.k + 1 := by
              have hj' : j < stateBits D.nS + 3 + 2 * (D.k + 1) := hj
              dsimp only [rVal] at *; omega
            have hidx : idx < 2 := Nat.mod_lt _ (by decide)
            have h := congrArg (fun z => z.testBit idx)
              ((hws ⟨rVal, hrlt⟩).trans (decWs_stepCode D.M D.e (D.w x) t ⟨rVal, hrlt⟩).symm)
            have hpos : stateBits D.nS + 3 + 2 * rVal + idx = j := by dsimp only [rVal, idx]; omega
            rw [decWs_eq_slice, decWs_eq_slice, hbit_slice _ (stateBits D.nS + 3 +
              2 * rVal) 2 idx hidx,
              hbit_slice _ (stateBits D.nS + 3 + 2 * rVal) 2 idx hidx, hpos] at h
            exact h
    · have hjB : stepWidth D.k D.nS ≤ j := by dsimp [B] at hj; omega
      have h1 : c < 2 ^ j := hc.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      have h2 : stepCode D.M D.e (D.w x) t < 2 ^ j :=
        hc2.trans_le (Nat.pow_le_pow_right (by decide) hjB)
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  have heta : (fun i : Fin p => x i) = x := rfl
  constructor
  · rintro ⟨W, _, hV⟩
    dsimp only [validTrace] at hV
    simp only [Fin.cons_zero, Fin.tail_cons] at hV
    have hVc : decState D.nS (D.stepAt (Fin.cons 0 (Fin.cons W x))) =
          optStateCode D.e (some D.M.q₀) ∧
        decAcc D.nS (D.stepAt (Fin.cons 0 (Fin.cons W x))) = 0 ∧
        D.allSteps (Fin.cons W x) = 1 ∧
        decState D.nS (D.stepAt (Fin.cons (D.Tmax x) (Fin.cons W x))) = 0 ∧
        decAcc D.nS (D.stepAt (Fin.cons (D.Tmax x) (Fin.cons W x))) = 1 := by
      split_ifs at hV with h; exact h
    have hAll : ∀ t ≤ D.Tmax x, D.stepValid (Fin.cons t (Fin.cons W x)) = 1 := fun t ht => by
      have hA := hVc.2.2.1
      dsimp only [allSteps] at hA; simp only [Fin.tail_cons] at hA
      split_ifs at hA with hall
      exact hall t (ht.trans (D.tmax_le_mclk x))
    have hStepUniq : ∀ t ≤ D.Tmax x,
        D.stepAt (Fin.cons t (Fin.cons W x)) = stepCode D.M D.e (D.w x) t := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro ht
        have hpm := hPrefixMatch W t ht (fun s hs => ih s hs (by omega))
        have hst_ac : decState D.nS (D.stepAt (Fin.cons t (Fin.cons W x))) =
              optStateCode D.e (D.M.run (D.w x) t).state ∧
            decAcc D.nS (D.stepAt (Fin.cons t (Fin.cons W x))) =
              (D.M.run (D.w x) t).accepted.toNat := by
          cases t with
          | zero => exact ⟨hVc.1, hVc.2.1⟩
          | succ t =>
            have hsv := hAll t (by omega)
            dsimp only [stepValid] at hsv
            simp only [Fin.cons_zero, Fin.cons_one, Fin.cons_succ, heta] at hsv
            have hsv' : (t < D.Tmax x →
                decState D.nS (D.stepAt (Fin.cons (t + 1) (Fin.cons W x))) =
                  decNextState D.M D.e (D.stepAt (Fin.cons t (Fin.cons W x))) ∧
                decAcc D.nS (D.stepAt (Fin.cons (t + 1) (Fin.cons W x))) =
                  decNextAcc D.M D.e (D.stepAt (Fin.cons t (Fin.cons W x)))) := by
              split_ifs at hsv with h; exact (h (by omega)).1
            have hprev := ih t (by omega) (by omega)
            obtain ⟨h1, h2⟩ := hsv' (by omega)
            rw [hprev, decNextState_stepCode] at h1
            rw [hprev, decNextAcc_stepCode] at h2
            exact ⟨h1, h2⟩
        have hsv := hAll t ht
        dsimp only [stepValid] at hsv
        simp only [Fin.cons_zero, Fin.cons_one, Fin.cons_succ, heta] at hsv
        have hsv' : (∀ r : Fin (D.k + 1),
            decWs D.nS r.val (D.stepAt (Fin.cons t (Fin.cons W x))) =
              D.cellAt r (Fin.cons (D.shiftedPos r (Fin.cons t (Fin.cons W x)))
                (Fin.cons t (Fin.cons W x)))) ∧
            decInp D.nS (D.stepAt (Fin.cons t (Fin.cons W x))) =
              optBoolCode ((D.w x)[D.addrAt (Fin.cons t (Fin.cons W x))]?) := by
          split_ifs at hsv with h; exact (h ht).2
        refine hCodeEq _ t (hStepAt_lt t W) hst_ac.1 hst_ac.2 ?_ ?_
        · rw [hsv'.2, hpm.2.2.2]
        · intro r
          rw [hsv'.1 r, hpm.2.1 r, hpm.1 r, add_sub_cancel_left]
    have hFinEq := hStepUniq (D.Tmax x) le_rfl
    have hAcT := hVc.2.2.2.2
    rw [hFinEq, decAcc_stepCode] at hAcT
    exact hRunHalted.2.mp (by
      cases hb : (D.M.run (D.w x) (D.Tmax x)).accepted <;> simp [hb] at hAcT ⊢)
  · intro hmem
    let W₀ := packTrace D.M D.e (D.w x) (D.Tmax x)
    have hW₀_le : W₀ ≤ ell (D.Mclk x) :=
      (packTrace_lt D.M D.e (D.w x) (D.Tmax x)).le.trans (D.traceBound x)
    have hStep0 : ∀ t ≤ D.Tmax x,
        D.stepAt (Fin.cons t (Fin.cons W₀ x)) = stepCode D.M D.e (D.w x) t := by
      intro t ht
      change sliceBits W₀ (min t (D.Tmax x) * D.B) D.B = stepCode D.M D.e (D.w x) t
      rw [min_eq_left ht]
      exact sliceBits_packTrace D.M D.e (D.w x) (D.Tmax x) ht
    refine ⟨W₀, hW₀_le, ?_⟩
    dsimp only [validTrace]
    simp only [Fin.cons_zero, Fin.tail_cons]
    refine ite_eq_left ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hStep0 0 (Nat.zero_le _), decState_stepCode]; rfl
    · rw [hStep0 0 (Nat.zero_le _), decAcc_stepCode]; rfl
    · dsimp only [allSteps]; simp only [Fin.tail_cons]
      refine ite_eq_left fun t _ => ?_
      dsimp only [stepValid]
      simp only [Fin.cons_zero, Fin.cons_one, Fin.cons_succ, heta]
      refine ite_eq_left fun ht => ?_
      have hpm := hPrefixMatch W₀ t ht (fun s hs => hStep0 s (by omega))
      refine ⟨fun hlt => ?_, fun r => ?_, ?_⟩
      · rw [hStep0 (t + 1) (by omega), hStep0 t ht, decState_stepCode, decAcc_stepCode,
          decNextState_stepCode, decNextAcc_stepCode]
        exact ⟨rfl, rfl⟩
      · rw [hStep0 t ht, decWs_stepCode, hpm.2.1 r, hpm.1 r, add_sub_cancel_left]
      · rw [hStep0 t ht, decInp_stepCode, hpm.2.2.2]
    · rw [hStep0 (D.Tmax x) le_rfl, decState_stepCode, hRunHalted.1]; rfl
    · rw [hStep0 (D.Tmax x) le_rfl, decAcc_stepCode, hRunHalted.2.mpr hmem]; rfl

end DlogSimData

end Papers.arxiv_2508_19392

public section

namespace Papers.arxiv_2508_19392

open Finset Turing.MultiTapeTM

/-- **Bridge B (general `DLOGTIME` simulation in `HasACDLCore`)**: if `L ∈ DLOGTIME` and `w x` is
a word family of length `≤ C_len * (ℓ(clockX x) + 1)` whose symbol oracle `optBoolCode (w x)[idx]?`
belongs to `Generated base S`, then the characteristic function of `w x ∈ L` belongs to
`Generated base S`. -/
theorem dlogtime_word_mem_gen {base : FuncClass} {S : SchemaFlags} (H : HasACDLCore base S)
    {p : ℕ} {L : Set (List Bool)} (hL : L ∈ DLOGTIME)
    (w : (Fin p → ℕ) → List Bool)
    (clockX : (Fin p → ℕ) → ℕ) (hClock : Generated base S clockX)
    (C_len : ℕ) (hLen : ∀ x, (w x).length ≤ C_len * (ell (clockX x) + 1))
    (hOracle : Generated base S (fun v : Fin (p + 1) → ℕ =>
      optBoolCode ((w (Fin.tail v))[v 0]?))) :
    Generated base S (fun x => by classical exact if w x ∈ L then 1 else 0) := by
  classical
  rcases hL with ⟨k, State, hFin, M, c₁, c₂, hDec⟩
  let _ : Fintype State := Fintype.ofFinite State
  let D : DlogSimData p :=
    { k := k, nS := Fintype.card State, c₁ := c₁, c₂ := c₂, C_len := C_len,
      State := State, M := M, e := Fintype.equivFin State, w := w, clockX := clockX }
  obtain ⟨hMclk_gen, hValidTrace_gen⟩ := D.validTrace_gen H hClock hOracle
  refine (H.boundedExists hMclk_gen hValidTrace_gen
    (fun _ _ => by dsimp only [DlogSimData.validTrace]; split_ifs <;> omega)).of_eq fun x => ?_
  have hIff := D.validTrace_iff hDec hLen x
  by_cases h : w x ∈ L
  · rw [ite_eq_left h, ite_eq_left (hIff.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun hex => h (hIff.mp hex))]

/-! ### Word-Oracle Combinators and Direct-Connection Function Lifting -/

private lemma bits_getElem_eq (n j : ℕ) (h : j < n.bits.length) : n.bits[j] = n.testBit j := by
  induction n using Nat.binaryRec' generalizing j with
  | zero => simp at h
  | bit b m hm ih =>
    simp only [Nat.bits_append_bit m b hm] at h ⊢
    cases j with
    | zero => simp
    | succ j => simp [Nat.testBit_bit_succ, ih j (by simpa using h)]

/-- Oracle for the little-endian bit word `(a x).bits`. -/
theorem wordOracle_bits {base : FuncClass} {S : SchemaFlags} (H : HasACDLCore base S)
    {p : ℕ} {a : (Fin p → ℕ) → ℕ} (ha : Generated base S a) :
    Generated base S (fun v : Fin (p + 1) → ℕ =>
      optBoolCode ((a (Fin.tail v)).bits[v 0]?)) := by
  have ha1 := Generated.reindex ha Fin.succ
  have hlt := H.ltInd (.proj 0) (H.ell ha1)
  have hbit := H.add (H.one (p + 1)) (H.bitFun_gen ha1 (.proj 0))
  refine (H.ifNat hlt (H.zero (p + 1)) hbit).of_eq fun v => ?_
  dsimp only [ifNat]
  have htail : (fun j : Fin p => v j.succ) = Fin.tail v := rfl
  rw [htail]
  have hlen : (a (Fin.tail v)).bits.length = ell (a (Fin.tail v)) := bits_length_eq_ell _
  by_cases h : v 0 < ell (a (Fin.tail v))
  · rw [ite_eq_left h, ite_eq_right Nat.one_ne_zero]
    have h' : v 0 < (a (Fin.tail v)).bits.length := by omega
    rw [List.getElem?_eq_getElem h', bits_getElem_eq _ _ h']
    have hbt : ((a (Fin.tail v)).testBit (v 0)).toNat = bitFun (a (Fin.tail v)) (v 0) := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.land_comm, Nat.and_one_is_mod,
        bitFun_eq_div_mod]
      rcases Nat.mod_two_eq_zero_or_one (a (Fin.tail v) / 2 ^ v 0) with hm | hm <;> simp [hm]
    cases hb : (a (Fin.tail v)).testBit (v 0) <;> simp [← hbt, hb]
  · rw [ite_eq_right h, ite_eq_left rfl, List.getElem?_eq_none (by omega)]
    rfl

private lemma frame_getElem?_eq (l : List Bool) (i : ℕ) :
    (frame l)[i]? =
      if i < 2 * l.length then
        if i % 2 = 0 then some true else l[i / 2]?
      else if i = 2 * l.length then some false else none := by
  induction l generalizing i with
  | nil =>
    cases i with
    | zero => simp [frame]
    | succ i => simp [frame]
  | cons b l ih =>
    rw [frame_cons]
    cases i with
    | zero => simp
    | succ i =>
      cases i with
      | zero => simp; omega
      | succ i =>
        simp only [List.getElem?_cons_succ, List.length_cons]
        rw [ih i]
        have h1 : i + 2 < 2 * (l.length + 1) ↔ i < 2 * l.length := by omega
        have h2 : (i + 2) % 2 = i % 2 := by omega
        have h3 : (i + 2) / 2 = i / 2 + 1 := by omega
        have h4 : i + 2 = 2 * (l.length + 1) ↔ i = 2 * l.length := by omega
        simp only [h1, h2, h3, h4, List.getElem?_cons_succ]

/-- Oracle for `frame (w x)` from length and oracle of `w x`. -/
theorem wordOracle_frame {base : FuncClass} {S : SchemaFlags} (H : HasACDLCore base S)
    {p : ℕ} {w : (Fin p → ℕ) → List Bool} {lenW : (Fin p → ℕ) → ℕ}
    (hLenEq : ∀ x, (w x).length = lenW x)
    (hLen : Generated base S lenW)
    (hOr : Generated base S (fun v : Fin (p + 1) → ℕ =>
      optBoolCode ((w (Fin.tail v))[v 0]?))) :
    Generated base S (fun v : Fin (p + 1) → ℕ =>
      optBoolCode ((frame (w (Fin.tail v)))[v 0]?)) := by
  have hL1 := H.twoMul (Generated.reindex hLen Fin.succ)
  have hEven := H.eqInd (H.bitFun_gen (.proj 0) (H.zero (p + 1))) (H.zero (p + 1))
  have hOdd := Generated.apply_cons hOr (H.div2 (.proj 0)) (fun i => .proj i.succ)
  have hIn := H.ifNat hEven hOdd (H.const (p + 1) 2)
  have hEnd := H.ifNat (H.eqInd (.proj 0) hL1) (H.zero (p + 1)) (H.one (p + 1))
  refine (H.ifNat (H.ltInd (.proj 0) hL1) hEnd hIn).of_eq fun v => ?_
  dsimp only [ifNat]
  have htail : (fun j : Fin p => v j.succ) = Fin.tail v := rfl
  rw [htail, frame_getElem?_eq, hLenEq]
  have hmod : bitFun (v 0) 0 = v 0 % 2 := by simp [bitFun_eq_div_mod]
  rw [hmod]
  by_cases hlt : v 0 < 2 * lenW (Fin.tail v)
  · rw [ite_eq_left hlt, ite_eq_left hlt, ite_eq_right Nat.one_ne_zero]
    by_cases hev : v 0 % 2 = 0
    · rw [ite_eq_left hev, ite_eq_left hev, ite_eq_right Nat.one_ne_zero]; rfl
    · rw [ite_eq_right hev, ite_eq_right hev, ite_eq_left rfl]; simp [Fin.tail_cons]
  · rw [ite_eq_right hlt, ite_eq_right hlt, ite_eq_left rfl]
    by_cases heq : v 0 = 2 * lenW (Fin.tail v)
    · rw [ite_eq_left heq, ite_eq_left heq, ite_eq_right Nat.one_ne_zero]; rfl
    · rw [ite_eq_right heq, ite_eq_right heq, ite_eq_left rfl]; rfl

/-- Oracle for `w₁ x ++ w₂ x`. -/
theorem wordOracle_append {base : FuncClass} {S : SchemaFlags} (H : HasACDLCore base S)
    {p : ℕ} {w₁ w₂ : (Fin p → ℕ) → List Bool} {len₁ : (Fin p → ℕ) → ℕ}
    (hLenEq : ∀ x, (w₁ x).length = len₁ x)
    (hLen : Generated base S len₁)
    (hOr₁ : Generated base S (fun v : Fin (p + 1) → ℕ =>
      optBoolCode ((w₁ (Fin.tail v))[v 0]?)))
    (hOr₂ : Generated base S (fun v : Fin (p + 1) → ℕ =>
      optBoolCode ((w₂ (Fin.tail v))[v 0]?))) :
    Generated base S (fun v : Fin (p + 1) → ℕ =>
      optBoolCode ((w₁ (Fin.tail v) ++ w₂ (Fin.tail v))[v 0]?)) := by
  have hL1 := Generated.reindex hLen Fin.succ
  have hRight := Generated.apply_cons hOr₂ (H.sub (.proj 0) hL1) (fun i => .proj i.succ)
  refine (H.ifNat (H.ltInd (.proj 0) hL1) hRight hOr₁).of_eq fun v => ?_
  dsimp only [ifNat]
  have htail : (fun j : Fin p => v j.succ) = Fin.tail v := rfl
  rw [htail]
  by_cases hlt : v 0 < len₁ (Fin.tail v)
  · rw [ite_eq_left hlt, ite_eq_right Nat.one_ne_zero,
      List.getElem?_append_left (by rw [hLenEq]; exact hlt)]
  · rw [ite_eq_right hlt, ite_eq_left rfl,
      List.getElem?_append_right (by rw [hLenEq]; omega), hLenEq]
    simp [Fin.tail_cons]

/-- Oracle for unary block `List.replicate (n x) true`. -/
theorem wordOracle_ones {base : FuncClass} {S : SchemaFlags} (H : HasACDLCore base S)
    {p : ℕ} {n : (Fin p → ℕ) → ℕ} (hn : Generated base S n) :
    Generated base S (fun v : Fin (p + 1) → ℕ =>
      optBoolCode ((List.replicate (n (Fin.tail v)) true)[v 0]?)) := by
  refine (H.ifNat (H.ltInd (.proj 0) (Generated.reindex hn Fin.succ))
    (H.zero (p + 1)) (H.const (p + 1) 2)).of_eq fun v => ?_
  dsimp only [ifNat]
  have htail : (fun j : Fin p => v j.succ) = Fin.tail v := rfl
  rw [htail]
  by_cases hlt : v 0 < n (Fin.tail v)
  · rw [ite_eq_left hlt, ite_eq_right Nat.one_ne_zero, List.getElem?_replicate, ite_eq_left hlt]
    rfl
  · rw [ite_eq_right hlt, ite_eq_left rfl, List.getElem?_replicate, ite_eq_right hlt]
    rfl

/-- Helper: polynomial bound `(ℓ(f x) + 2) ^ K` is generated in any `HasACDLCore`. -/
theorem ellAddTwoPow_gen {base : FuncClass} {S : SchemaFlags} (H : HasACDLCore base S)
    (K : ℕ) {p : ℕ} {f : (Fin p → ℕ) → ℕ} (hf : Generated base S f) :
    Generated base S (fun x => (ell (f x) + 2) ^ K) :=
  (H.ellPow_gen K (H.add (H.twoMul (H.add (H.twoMul hf) (H.one p))) (H.one p))).of_eq fun x => by
    rw [ell_two_mul_add_one, ell_two_mul_add_one]

private lemma ell_le_of_le_pow2 {n K y : ℕ} (hy : y ≤ (n + 2) ^ K) :
    ell y ≤ (2 * K + 1) * (ell n + 1) := by
  have h1 : ell y ≤ ell ((n + 2) ^ K) := ell_mono hy
  have hpow : ∀ m, ell ((n + 2) ^ m) ≤ m * (ell n + 2) + 1 := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      have hmul := ell_mul_le ((n + 2) ^ m) (n + 2)
      have ha1 := ell_add_one_le (n + 1)
      have ha2 := ell_add_one_le n
      nlinarith
  have := hpow K
  nlinarith

private lemma ell_add_two_pow_le_polyClock (K x : ℕ) :
    (ell x + 2) ^ K ≤ ell (polyClock (K + 1) (2 * (2 * x + 1) + 1)) := by
  have h1 : (ell x + 2) ^ K ≤ (ell (2 * (2 * x + 1) + 1) + 1) ^ (K + 1) := by
    rw [ell_two_mul_add_one, ell_two_mul_add_one]
    exact (Nat.pow_le_pow_left (by omega) K).trans (Nat.pow_le_pow_right (by omega) (by omega))
  exact h1.trans (ell_polyClock_ge _ _)

/-- Lift a 0-argument `DLOGTIME` direct-connection graph predicate `P (y, n) = decide (f n = y)`
(with `f n ≤ (n + 2) ^ K`) into `Generated base S` as `v ↦ f (ell (v 0))`. -/
theorem dclFun0_mem_gen {base : FuncClass} {S : SchemaFlags} (H : HasACDLCore base S)
    {K B : ℕ} (f : ℕ → ℕ) (hBound : ∀ n, f n ≤ (n + 2) ^ K)
    (hDCL : DecidesInDlogtime encNat B (fun p : ℕ × ℕ => decide (f p.2 = p.1)))
    (hB : 2 * K + 1 ≤ B) :
    Generated base S (fun v : Fin 1 → ℕ => f (ell (v 0))) := by
  classical
  rcases hDCL with ⟨L, hL, hLspec⟩
  let yClamp : (Fin 2 → ℕ) → ℕ := fun v => min (v 0) ((ell (v 1) + 2) ^ K)
  have hYClamp : Generated base S yClamp := by
    have hP := ellAddTwoPow_gen H K (.proj (p := 2) 1)
    exact (H.ifNat (H.leInd (.proj 0) hP) hP (.proj 0)).of_eq fun v => by
      dsimp only [yClamp, ifNat]; by_cases h : v 0 ≤ (ell (v 1) + 2) ^ K
      · simp [h]
      · simp [h, min_eq_right (by omega : (ell (v 1) + 2) ^ K ≤ v 0)]
  let wC : (Fin 2 → ℕ) → List Bool := fun v => dclWord encNat (yClamp v) (ell (v 1))
  have hWCLen : ∀ v, (wC v).length ≤ (4 * K + 4) * (ell (v 1) + 1) := fun v => by
    have hy : ell (yClamp v) ≤ (2 * K + 1) * (ell (v 1) + 1) := by
      have h1 := ell_le_of_le_pow2 (min_le_right (v 0) ((ell (v 1) + 2) ^ K))
      have h2 : ell (ell (v 1)) ≤ ell (v 1) := ell_le_iff.mpr Nat.lt_two_pow_self
      nlinarith
    simp only [wC, dclWord_eq_append, List.length_append, length_frame, encNat_apply,
      bits_length_eq_ell,
      List.length_replicate]
    nlinarith
  have hWCOr : Generated base S (fun u : Fin 3 → ℕ =>
      optBoolCode ((wC (Fin.tail u))[u 0]?)) :=
    wordOracle_append H (w₁ := fun v => frame (encNat (yClamp v)))
      (w₂ := fun v => List.replicate (ell (v 1)) true)
      (fun v => by simp [length_frame, encNat_apply, bits_length_eq_ell])
      (H.add (H.twoMul (H.ell hYClamp)) (H.one 2))
      (wordOracle_frame H (fun v => bits_length_eq_ell (yClamp v)) (H.ell hYClamp)
        (wordOracle_bits H hYClamp))
      (wordOracle_ones H (H.ell (.proj (p := 2) 1)))
  have hMem : Generated base S (fun v : Fin 2 → ℕ => if wC v ∈ L then 1 else 0) :=
    dlogtime_word_mem_gen H hL wC (fun v => v 1) (.proj 1) (4 * K + 4) hWCLen hWCOr
  have hBoundV := ellAddTwoPow_gen H K (.proj (p := 1) 0)
  have hM1 := H.polyClock_gen (K + 1)
    (H.add (H.twoMul (H.add (H.twoMul (.proj (p := 1) 0)) (H.one 1))) (H.one 1))
  have hClkGe : ∀ v : Fin 1 → ℕ,
      (ell (v 0) + 2) ^ K ≤ ell (polyClock (K + 1) (2 * (2 * v 0 + 1) + 1)) :=
    fun v => ell_add_two_pow_le_polyClock K (v 0)
  have hMin := H.boundedMin_gen hM1 hM1 hBoundV (H.zero 1) (.proj 0) hMem hClkGe
    (fun y v hy _ => (hy.trans (hClkGe v)).trans_lt Nat.lt_two_pow_self)
  refine hMin.of_eq fun v => ?_
  have hAgree : ∀ y ≤ (ell (v 0) + 2) ^ K,
      (if wC (Fin.cons y v) ∈ L then 1 else 0) = 1 ↔ f (ell (v 0)) = y := fun y hy => by
    have hcl : yClamp (Fin.cons y v) = y := min_eq_left hy
    have hyLen : (encNat y).length ≤ B * (ell (ell (v 0)) + 1) := by
      rw [encNat_apply, bits_length_eq_ell]
      exact (ell_le_of_le_pow2 hy).trans (Nat.mul_le_mul_right _ hB)
    have hspec := hLspec y (ell (v 0)) hyLen
    simp only [wC, hcl, Fin.cons_one]
    constructor
    · intro h1; split_ifs at h1 with hm; exact of_decide_eq_true (hspec.mp hm)
    · intro heq; exact ite_eq_left (hspec.mpr (decide_eq_true heq))
  have hex : ∃ y ≤ (ell (v 0) + 2) ^ K, (if wC (Fin.cons y v) ∈ L then 1 else 0) = 1 :=
    ⟨f (ell (v 0)), hBound (ell (v 0)), (hAgree _ (hBound _)).mpr rfl⟩
  obtain ⟨⟨y₀, hy₀, hp₀, heq₀⟩, _⟩ := boundedMinVal_spec (d := 0) hex
  rw [← heq₀]
  exact ((hAgree y₀ hy₀).mp hp₀).symm

/-- Lift a 1-argument `DLOGTIME` direct-connection graph predicate
`P ((g, y), n) = decide (f n g = y)` (with `f n g ≤ (n + 2) ^ K` and `f n g = 0` for
`g > (n + 2) ^ K`) into `Generated base S` as `v ↦ f (ell (v 0)) (v 1)`. -/
theorem dclFun1_mem_gen {base : FuncClass} {S : SchemaFlags} (H : HasACDLCore base S)
    {K B : ℕ} (f : ℕ → ℕ → ℕ)
    (hBound : ∀ n g, f n g ≤ (n + 2) ^ K)
    (hZero : ∀ n g, (n + 2) ^ K < g → f n g = 0)
    (hDCL : DecidesInDlogtime (encPair encNat encNat) B
      (fun p : (ℕ × ℕ) × ℕ => decide (f p.2 p.1.1 = p.1.2)))
    (hB : 6 * K + 4 ≤ B) :
    Generated base S (fun v : Fin 2 → ℕ => f (ell (v 0)) (v 1)) := by
  classical
  rcases hDCL with ⟨L, hL, hLspec⟩
  -- In arity 3: `u 0 = y`, `u 1 = x₀` (`n = ell (u 1)`), `u 2 = g`.
  let yC : (Fin 3 → ℕ) → ℕ := fun u => min (u 0) ((ell (u 1) + 2) ^ K)
  let gC : (Fin 3 → ℕ) → ℕ := fun u => min (u 2) ((ell (u 1) + 2) ^ K)
  have hP3 := ellAddTwoPow_gen H K (.proj (p := 3) 1)
  have hYC : Generated base S yC :=
    (H.ifNat (H.leInd (.proj 0) hP3) hP3 (.proj 0)).of_eq fun u => by
      dsimp only [yC, ifNat]; by_cases h : u 0 ≤ (ell (u 1) + 2) ^ K
      · simp [h]
      · simp [h, min_eq_right (by omega : (ell (u 1) + 2) ^ K ≤ u 0)]
  have hGC : Generated base S gC :=
    (H.ifNat (H.leInd (.proj 2) hP3) hP3 (.proj 2)).of_eq fun u => by
      dsimp only [gC, ifNat]; by_cases h : u 2 ≤ (ell (u 1) + 2) ^ K
      · simp [h]
      · simp [h, min_eq_right (by omega : (ell (u 1) + 2) ^ K ≤ u 2)]
  let argW : (Fin 3 → ℕ) → List Bool := fun u => encPair encNat encNat (gC u, yC u)
  let wC : (Fin 3 → ℕ) → List Bool :=
    fun u => dclWord (encPair encNat encNat) (gC u, yC u) (ell (u 1))
  have hArgLen : ∀ u, (argW u).length = 2 * ell (gC u) + 1 + ell (yC u) := fun u => by
    simp [argW, encNat_apply, bits_length_eq_ell]
  have hWCLen : ∀ u, (wC u).length ≤ (12 * K + 10) * (ell (u 1) + 1) := fun u => by
    have hg := ell_le_of_le_pow2 (min_le_right (u 2) ((ell (u 1) + 2) ^ K))
    have hy := ell_le_of_le_pow2 (min_le_right (u 0) ((ell (u 1) + 2) ^ K))
    have he : ell (ell (u 1)) ≤ ell (u 1) := ell_le_iff.mpr Nat.lt_two_pow_self
    simp only [wC, dclWord_eq_append, List.length_append, length_frame, length_encPair,
      encNat_apply,
      bits_length_eq_ell, List.length_replicate]
    nlinarith
  have hArgOr : Generated base S (fun z : Fin 4 → ℕ => optBoolCode ((argW (Fin.tail z))[z 0]?)) :=
    wordOracle_append H (w₁ := fun u => frame (encNat (gC u))) (w₂ := fun u => encNat (yC u))
      (fun u => by simp [length_frame, encNat_apply, bits_length_eq_ell])
      (H.add (H.twoMul (H.ell hGC)) (H.one 3))
      (wordOracle_frame H (fun u => bits_length_eq_ell (gC u)) (H.ell hGC) (wordOracle_bits H hGC))
      (wordOracle_bits H hYC)
  have hArgLenGen : Generated base S (fun u : Fin 3 → ℕ => 2 * ell (gC u) + 1 + ell (yC u)) :=
    H.add (H.add (H.twoMul (H.ell hGC)) (H.one 3)) (H.ell hYC)
  have hWCOr : Generated base S (fun z : Fin 4 → ℕ => optBoolCode ((wC (Fin.tail z))[z 0]?)) :=
    wordOracle_append H (w₁ := fun u => frame (argW u))
      (w₂ := fun u => List.replicate (ell (u 1)) true)
      (fun u => by simp [length_frame, hArgLen u])
      (H.add (H.twoMul hArgLenGen) (H.one 3))
      (wordOracle_frame H hArgLen hArgLenGen hArgOr)
      (wordOracle_ones H (H.ell (.proj (p := 3) 1)))
  have hMem : Generated base S (fun u : Fin 3 → ℕ => if wC u ∈ L then 1 else 0) :=
    dlogtime_word_mem_gen H hL wC (fun u => u 1) (.proj 1) (12 * K + 10) hWCLen hWCOr
  have hBoundV := ellAddTwoPow_gen H K (.proj (p := 2) 0)
  have hM2 := H.polyClock_gen (K + 1)
    (H.add (H.twoMul (H.add (H.twoMul (.proj (p := 2) 0)) (H.one 2))) (H.one 2))
  have hClkGe : ∀ v : Fin 2 → ℕ,
      (ell (v 0) + 2) ^ K ≤ ell (polyClock (K + 1) (2 * (2 * v 0 + 1) + 1)) :=
    fun v => ell_add_two_pow_le_polyClock K (v 0)
  have hMin := H.boundedMin_gen hM2 hM2 hBoundV (H.zero 2) (.proj 0) hMem hClkGe
    (fun y v hy _ => (hy.trans (hClkGe v)).trans_lt Nat.lt_two_pow_self)
  refine (H.ifNat (H.leInd (.proj 1) hBoundV) (H.zero 2) hMin).of_eq fun v => ?_
  dsimp only [ifNat]
  by_cases hg : v 1 ≤ (ell (v 0) + 2) ^ K
  · rw [ite_eq_left hg, ite_eq_right Nat.one_ne_zero]
    have hAgree : ∀ y ≤ (ell (v 0) + 2) ^ K,
        (if wC (Fin.cons y v) ∈ L then 1 else 0) = 1 ↔ f (ell (v 0)) (v 1) = y := fun y hy => by
      have hcy : yC (Fin.cons y v) = y := min_eq_left hy
      have hcg : gC (Fin.cons y v) = v 1 := min_eq_left hg
      have hpLen : (encPair encNat encNat (v 1, y)).length ≤ B * (ell (ell (v 0)) + 1) := by
        rw [length_encPair, encNat_apply, encNat_apply, bits_length_eq_ell, bits_length_eq_ell]
        have h1 := ell_le_of_le_pow2 hg
        have h2 := ell_le_of_le_pow2 hy
        nlinarith
      have hspec := hLspec (v 1, y) (ell (v 0)) hpLen
      simp only [wC, hcy, hcg, Fin.cons_one]
      constructor
      · intro h1; split_ifs at h1 with hm; exact of_decide_eq_true (hspec.mp hm)
      · intro heq; exact ite_eq_left (hspec.mpr (decide_eq_true heq))
    have hex : ∃ y ≤ (ell (v 0) + 2) ^ K, (if wC (Fin.cons y v) ∈ L then 1 else 0) = 1 :=
      ⟨f (ell (v 0)) (v 1), hBound _ _, (hAgree _ (hBound _ _)).mpr rfl⟩
    obtain ⟨⟨y₀, hy₀, hp₀, heq₀⟩, _⟩ := boundedMinVal_spec (d := 0) hex
    rw [← heq₀]
    exact ((hAgree y₀ hy₀).mp hp₀).symm
  · rw [ite_eq_right hg, ite_eq_left rfl, hZero _ _ (by omega)]

/-- Lift a 2-argument `DLOGTIME` direct-connection graph predicate
`P (((g, a), y), n) = decide (f n g a = y)` (with `f n g a ≤ (n + 2) ^ K` and `f n g a = 0` when
`g > (n + 2) ^ K ∨ a > (n + 2) ^ K`) into `Generated base S` as
`v ↦ f (ell (v 0)) (v 1) (v 2)`. -/
theorem dclFun2_mem_gen {base : FuncClass} {S : SchemaFlags} (H : HasACDLCore base S)
    {K B : ℕ} (f : ℕ → ℕ → ℕ → ℕ)
    (hBound : ∀ n g a, f n g a ≤ (n + 2) ^ K)
    (hZero : ∀ n g a, (n + 2) ^ K < g ∨ (n + 2) ^ K < a → f n g a = 0)
    (hDCL : DecidesInDlogtime (encPair (encPair encNat encNat) encNat) B
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ => decide (f p.2 p.1.1.1 p.1.1.2 = p.1.2)))
    (hB : 14 * K + 10 ≤ B) :
    Generated base S (fun v : Fin 3 → ℕ => f (ell (v 0)) (v 1) (v 2)) := by
  classical
  rcases hDCL with ⟨L, hL, hLspec⟩
  -- In arity 4: `u 0 = y`, `u 1 = x₀` (`n = ell (u 1)`), `u 2 = g`, `u 3 = a`.
  let yC : (Fin 4 → ℕ) → ℕ := fun u => min (u 0) ((ell (u 1) + 2) ^ K)
  let gC : (Fin 4 → ℕ) → ℕ := fun u => min (u 2) ((ell (u 1) + 2) ^ K)
  let aC : (Fin 4 → ℕ) → ℕ := fun u => min (u 3) ((ell (u 1) + 2) ^ K)
  have hP4 := ellAddTwoPow_gen H K (.proj (p := 4) 1)
  have hYC : Generated base S yC :=
    (H.ifNat (H.leInd (.proj 0) hP4) hP4 (.proj 0)).of_eq fun u => by
      dsimp only [yC, ifNat]; by_cases h : u 0 ≤ (ell (u 1) + 2) ^ K
      · simp [h]
      · simp [h, min_eq_right (by omega : (ell (u 1) + 2) ^ K ≤ u 0)]
  have hGC : Generated base S gC :=
    (H.ifNat (H.leInd (.proj 2) hP4) hP4 (.proj 2)).of_eq fun u => by
      dsimp only [gC, ifNat]; by_cases h : u 2 ≤ (ell (u 1) + 2) ^ K
      · simp [h]
      · simp [h, min_eq_right (by omega : (ell (u 1) + 2) ^ K ≤ u 2)]
  have hAC : Generated base S aC :=
    (H.ifNat (H.leInd (.proj 3) hP4) hP4 (.proj 3)).of_eq fun u => by
      dsimp only [aC, ifNat]; by_cases h : u 3 ≤ (ell (u 1) + 2) ^ K
      · simp [h]
      · simp [h, min_eq_right (by omega : (ell (u 1) + 2) ^ K ≤ u 3)]
  let gaW : (Fin 4 → ℕ) → List Bool := fun u => encPair encNat encNat (gC u, aC u)
  let argW : (Fin 4 → ℕ) → List Bool := fun u =>
    encPair (encPair encNat encNat) encNat ((gC u, aC u), yC u)
  let wC : (Fin 4 → ℕ) → List Bool := fun u =>
    dclWord (encPair (encPair encNat encNat) encNat) ((gC u, aC u), yC u) (ell (u 1))
  have hGALen : ∀ u, (gaW u).length = 2 * ell (gC u) + 1 + ell (aC u) := fun u => by
    simp [gaW, encNat_apply, bits_length_eq_ell]
  have hArgLen : ∀ u, (argW u).length = 2 * (2 * ell (gC u) + 1 + ell (aC u)) + 1 + ell (yC u) :=
    fun u => by simp [argW, encNat_apply, bits_length_eq_ell]
  have hWCLen : ∀ u, (wC u).length ≤ (28 * K + 24) * (ell (u 1) + 1) := fun u => by
    have hg := ell_le_of_le_pow2 (min_le_right (u 2) ((ell (u 1) + 2) ^ K))
    have ha := ell_le_of_le_pow2 (min_le_right (u 3) ((ell (u 1) + 2) ^ K))
    have hy := ell_le_of_le_pow2 (min_le_right (u 0) ((ell (u 1) + 2) ^ K))
    have he : ell (ell (u 1)) ≤ ell (u 1) := ell_le_iff.mpr Nat.lt_two_pow_self
    simp only [wC, dclWord_eq_append, List.length_append, length_frame, length_encPair,
      encNat_apply,
      bits_length_eq_ell, List.length_replicate]
    nlinarith
  have hGALenGen : Generated base S (fun u : Fin 4 → ℕ => 2 * ell (gC u) + 1 + ell (aC u)) :=
    H.add (H.add (H.twoMul (H.ell hGC)) (H.one 4)) (H.ell hAC)
  have hGAOr : Generated base S (fun z : Fin 5 → ℕ => optBoolCode ((gaW (Fin.tail z))[z 0]?)) :=
    wordOracle_append H (w₁ := fun u => frame (encNat (gC u))) (w₂ := fun u => encNat (aC u))
      (fun u => by simp [length_frame, encNat_apply, bits_length_eq_ell])
      (H.add (H.twoMul (H.ell hGC)) (H.one 4))
      (wordOracle_frame H (fun u => bits_length_eq_ell (gC u)) (H.ell hGC) (wordOracle_bits H hGC))
      (wordOracle_bits H hAC)
  have hArgLenGen : Generated base S
      (fun u : Fin 4 → ℕ => 2 * (2 * ell (gC u) + 1 + ell (aC u)) + 1 + ell (yC u)) :=
    H.add (H.add (H.twoMul hGALenGen) (H.one 4)) (H.ell hYC)
  have hArgOr : Generated base S (fun z : Fin 5 → ℕ => optBoolCode ((argW (Fin.tail z))[z 0]?)) :=
    wordOracle_append H (w₁ := fun u => frame (gaW u)) (w₂ := fun u => encNat (yC u))
      (fun u => by simp [length_frame, hGALen u])
      (H.add (H.twoMul hGALenGen) (H.one 4))
      (wordOracle_frame H hGALen hGALenGen hGAOr)
      (wordOracle_bits H hYC)
  have hWCOr : Generated base S (fun z : Fin 5 → ℕ => optBoolCode ((wC (Fin.tail z))[z 0]?)) :=
    wordOracle_append H (w₁ := fun u => frame (argW u))
      (w₂ := fun u => List.replicate (ell (u 1)) true)
      (fun u => by simp [length_frame, hArgLen u])
      (H.add (H.twoMul hArgLenGen) (H.one 4))
      (wordOracle_frame H hArgLen hArgLenGen hArgOr)
      (wordOracle_ones H (H.ell (.proj (p := 4) 1)))
  have hMem : Generated base S (fun u : Fin 4 → ℕ => if wC u ∈ L then 1 else 0) :=
    dlogtime_word_mem_gen H hL wC (fun u => u 1) (.proj 1) (28 * K + 24) hWCLen hWCOr
  have hBoundV := ellAddTwoPow_gen H K (.proj (p := 3) 0)
  have hM3 := H.polyClock_gen (K + 1)
    (H.add (H.twoMul (H.add (H.twoMul (.proj (p := 3) 0)) (H.one 3))) (H.one 3))
  have hClkGe : ∀ v : Fin 3 → ℕ,
      (ell (v 0) + 2) ^ K ≤ ell (polyClock (K + 1) (2 * (2 * v 0 + 1) + 1)) :=
    fun v => ell_add_two_pow_le_polyClock K (v 0)
  have hMin := H.boundedMin_gen hM3 hM3 hBoundV (H.zero 3) (.proj 0) hMem hClkGe
    (fun y v hy _ => (hy.trans (hClkGe v)).trans_lt Nat.lt_two_pow_self)
  have hInRange := H.andInd (H.leInd (.proj 1) hBoundV) (H.leInd (.proj 2) hBoundV)
  refine (H.ifNat hInRange (H.zero 3) hMin).of_eq fun v => ?_
  dsimp only [ifNat]
  by_cases hga : v 1 ≤ (ell (v 0) + 2) ^ K ∧ v 2 ≤ (ell (v 0) + 2) ^ K
  · have hcond : (if (if v 1 ≤ (ell (v 0) + 2) ^ K then 1 else 0) = 1 ∧
        (if v 2 ≤ (ell (v 0) + 2) ^ K then 1 else 0) = 1 then 1 else 0) = 1 := by
      simp [hga.1, hga.2]
    rw [hcond, ite_eq_right Nat.one_ne_zero]
    have hAgree : ∀ y ≤ (ell (v 0) + 2) ^ K,
        (if wC (Fin.cons y v) ∈ L then 1 else 0) = 1 ↔ f (ell (v 0)) (v 1) (v 2) = y :=
          fun y hy => by
      have hcy : yC (Fin.cons y v) = y := min_eq_left hy
      have hcg : gC (Fin.cons y v) = v 1 := min_eq_left hga.1
      have hca : aC (Fin.cons y v) = v 2 := min_eq_left hga.2
      have hpLen : (encPair (encPair encNat encNat) encNat ((v 1, v 2), y)).length ≤
          B * (ell (ell (v 0)) + 1) := by
        rw [length_encPair, length_encPair, encNat_apply, encNat_apply, encNat_apply,
          bits_length_eq_ell, bits_length_eq_ell, bits_length_eq_ell]
        have h1 := ell_le_of_le_pow2 hga.1
        have h2 := ell_le_of_le_pow2 hga.2
        have h3 := ell_le_of_le_pow2 hy
        nlinarith
      have hspec := hLspec ((v 1, v 2), y) (ell (v 0)) hpLen
      simp only [wC, hcy, hcg, hca, Fin.cons_one]
      constructor
      · intro h1; split_ifs at h1 with hm; exact of_decide_eq_true (hspec.mp hm)
      · intro heq; exact ite_eq_left (hspec.mpr (decide_eq_true heq))
    have hex : ∃ y ≤ (ell (v 0) + 2) ^ K, (if wC (Fin.cons y v) ∈ L then 1 else 0) = 1 :=
      ⟨f (ell (v 0)) (v 1) (v 2), hBound _ _ _, (hAgree _ (hBound _ _ _)).mpr rfl⟩
    obtain ⟨⟨y₀, hy₀, hp₀, heq₀⟩, _⟩ := boundedMinVal_spec (d := 0) hex
    rw [← heq₀]
    exact ((hAgree y₀ hy₀).mp hp₀).symm
  · have hcond : (if (if v 1 ≤ (ell (v 0) + 2) ^ K then 1 else 0) = 1 ∧
        (if v 2 ≤ (ell (v 0) + 2) ^ K then 1 else 0) = 1 then 1 else 0) = 0 := by
      split_ifs with h1 h2 h3 <;> simp_all
    rw [hcond, ite_eq_left rfl, hZero _ _ _ (by omega)]

end Papers.arxiv_2508_19392
