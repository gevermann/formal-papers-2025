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

public import Papers.arxiv_2505_17314.CSPAlgQuadTrace
public import Papers.arxiv_2505_17314.EvenSubroutine

import CslibFrontier.Computability.WordRAM.RegisterFrame
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Outer-Loop Program Assembly and One-Step Certification for Theorem 4.3(2)

Embeds the `quadBankSize F k`-register dyadic pruning routines inside `loopEvenSubroutineProg`
(`quadStepBank`, `quadInitCode`, `quadPrepCall`, `quadPostCall`, `quadFinalCode`, `quadMaxCSPProg`)
and certifies the one-step machine-to-simulation correspondence (`QuadMachineMatch`,
`quadMachineMatch_of_clean_agree`, `exec_quadPostCall0_step`), plus width and logarithmic-factor
helpers, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_17314

open Cslib Cslib.WordRAM Finset PaperLib PaperLib.BooleanFunction

private lemma qd {p : Prop}
    (h : p := by (try dsimp +zetaDelta only [qR]); decide) : p := h

/-! ### 1. Register Embedding `quadStepBank` and Program Assembly `quadMaxCSPProg` -/

/-- Injective register map embedding `quadBankSize F k` into `r_mm + 8 + quadBankSize F k` for
`loopEvenSubroutineProg`:
`0 ↦ r_mm + 4` (`rSubRes`), `1 ↦ r_mm + 6` (`rOddBase`), `2 ↦ r_mm + 7` (`rCont`), and
`j ≥ 3 ↦ r_mm + 8 + (j - 3)` (`rBest = r_mm + 8`, persistent state `4..25`, work regs `26..`). -/
@[expose] def quadStepBank (F : ConstraintFamily) (k r_mm : ℕ) :
    Fin (quadBankSize F k) → Fin (r_mm + 8 + quadBankSize F k) := fun i ↦
  if i.val = 0 then ⟨r_mm + 4, by omega⟩
  else if i.val = 1 then ⟨r_mm + 6, by omega⟩
  else if i.val = 2 then ⟨r_mm + 7, by omega⟩
  else ⟨r_mm + 8 + (i.val - 3), by omega⟩

/-- `quadStepBank F k r_mm` is injective. -/
theorem quadStepBank_injective (F : ConstraintFamily) (k r_mm : ℕ) :
    Function.Injective (quadStepBank F k r_mm) := by
  intro i j h
  have hv := congrArg Fin.val h
  dsimp only [quadStepBank] at hv
  split_ifs at hv <;> (dsimp only at hv; exact Fin.ext (by omega))

/-- `initCode` for `loopEvenSubroutineProg`, obtained by renaming `quadInitCode0`. -/
@[expose] def quadInitCode (F : ConstraintFamily) (k : ℕ) (hk : 3 ≤ k) (r_mm : ℕ) :
    Code .standard (r_mm + 8 + quadBankSize F k) :=
  (quadInitCode0 F k hk).rename (quadStepBank F k r_mm)

/-- Expansion of `quadInitCode` as the renamed `quadInitCode0`. -/
theorem quadInitCode_eq (F : ConstraintFamily) (k : ℕ) (hk : 3 ≤ k) (r_mm : ℕ) :
    quadInitCode F k hk r_mm = (quadInitCode0 F k hk).rename (quadStepBank F k r_mm) := rfl

/-- `prepCall` for `loopEvenSubroutineProg`, obtained by renaming `quadPrepCall0`. -/
@[expose] def quadPrepCall (F : ConstraintFamily) (k : ℕ) (hk : 3 ≤ k) (r_mm : ℕ) :
    Code .standard (r_mm + 8 + quadBankSize F k) :=
  (quadPrepCall0 F k hk).rename (quadStepBank F k r_mm)

/-- Expansion of `quadPrepCall` as the renamed `quadPrepCall0`. -/
theorem quadPrepCall_eq (F : ConstraintFamily) (k : ℕ) (hk : 3 ≤ k) (r_mm : ℕ) :
    quadPrepCall F k hk r_mm = (quadPrepCall0 F k hk).rename (quadStepBank F k r_mm) := rfl

/-- `postCall` for `loopEvenSubroutineProg`: restores `rCont = 1` (since every active loop
iteration enters `postCall` with `cont = 1`) and runs the renamed `quadPostCall0`. -/
@[expose] def quadPostCall (F : ConstraintFamily) (k : ℕ) (hk : 3 ≤ k) (r_mm : ℕ) :
    Code .standard (r_mm + 8 + quadBankSize F k) :=
  .seq (.op (.const ⟨r_mm + 7, by omega⟩ 1))
    ((quadPostCall0 F k hk).rename (quadStepBank F k r_mm))

/-- `finalCode` for `loopEvenSubroutineProg`, obtained by renaming `quadFinalCode0`. -/
@[expose] def quadFinalCode (F : ConstraintFamily) (k r_mm : ℕ) :
    Code .standard (r_mm + 8 + quadBankSize F k) :=
  (quadFinalCode0 F k).rename (quadStepBank F k r_mm)

/-- Complete `Cslib.WordRAM` program for Theorem 4.3(2) parameterized by any rectangular matrix
multiplication subroutine `sub : Program .standard r_mm`. -/
@[expose] def quadMaxCSPProg (F : ConstraintFamily) (k : ℕ) (hk : 3 ≤ k)
    {r_mm : ℕ} (sub : Program .standard r_mm) :
    Program .standard (r_mm + 8 + quadBankSize F k) :=
  loopEvenSubroutineProg (r := r_mm) (R := r_mm + 8 + quadBankSize F k) (by omega)
    sub
    (quadInitCode F k hk r_mm)
    (quadPrepCall F k hk r_mm)
    (quadPostCall F k hk r_mm)
    (quadFinalCode F k r_mm)
    ⟨r_mm + 8, by rw [quadBankSize_eq_add]; omega⟩

/-! ### 2. Structural, Width, and Asymptotic Helpers -/

/-- Register `r_mm + 2` (`rTmp`) is outside the range of `quadStepBank`. -/
theorem quadBank_ne_r2 (F : ConstraintFamily) (k r_mm : ℕ)
    (j : Fin (quadBankSize F k)) :
    quadStepBank F k r_mm j ≠ ⟨r_mm + 2, by omega⟩ := by
  intro h; have hv := congrArg Fin.val h; dsimp only [quadStepBank] at hv
  split_ifs at hv <;> (dsimp only at hv; omega)

/-- Register `r_mm + 3` (`rLogPtr`) is outside the range of `quadStepBank`. -/
theorem quadBank_ne_r3 (F : ConstraintFamily) (k r_mm : ℕ)
    (j : Fin (quadBankSize F k)) :
    quadStepBank F k r_mm j ≠ ⟨r_mm + 3, by omega⟩ := by
  intro h; have hv := congrArg Fin.val h; dsimp only [quadStepBank] at hv
  split_ifs at hv <;> (dsimp only at hv; omega)

/-- Register `r_mm + 5` (`rInpLen`) is outside the range of `quadStepBank`. -/
theorem quadBank_ne_r5 (F : ConstraintFamily) (k r_mm : ℕ)
    (j : Fin (quadBankSize F k)) :
    quadStepBank F k r_mm j ≠ ⟨r_mm + 5, by omega⟩ := by
  intro h; have hv := congrArg Fin.val h; dsimp only [quadStepBank] at hv
  split_ifs at hv <;> (dsimp only at hv; omega)

private lemma quadBank_ge6 (F : ConstraintFamily) (k r_mm : ℕ)
    (j : Fin (quadBankSize F k)) (hj : 1 ≤ j.val) :
    r_mm + 6 ≤ (quadStepBank F k r_mm j).val := by
  dsimp only [quadStepBank]; split_ifs <;> (dsimp only; omega)

/-- Every bank register `j ≥ 3` maps to an outer register `≥ r_mm + 8`. -/
theorem quadBank_ge8 (F : ConstraintFamily) (k r_mm : ℕ)
    (j : Fin (quadBankSize F k)) (hj : 3 ≤ j.val) :
    r_mm + 8 ≤ (quadStepBank F k r_mm j).val := by
  dsimp only [quadStepBank]; split_ifs <;> (dsimp only; omega)

private lemma box_eq_of_diagIdx_and_shift {N1 N2 N3 : ℕ} {b₁ b₂ : Box3}
    (hb₁ : b₁.1 < N1 ∧ b₁.2.1 < N2 ∧ b₁.2.2 < N3)
    (hb₂ : b₂.1 < N1 ∧ b₂.2.1 < N2 ∧ b₂.2.2 < N3)
    (hidx : quadDiagIdx N1 N2 N3 b₁ = quadDiagIdx N1 N2 N3 b₂)
    (hsh : boxShift b₁ = boxShift b₂) : b₁ = b₂ := by
  have hd := (quadDiagIdx_eq_iff hb₁ hb₂).mp hidx
  have h1 := (boxDiag_add_boxShift b₁).1
  have h2 := (boxDiag_add_boxShift b₂).1
  rw [hd, hsh] at h1
  exact h1.symm.trans h2

/-- Exact entry lookup for `rectMatMulOutput M` at index `2 + i * M.r + j`. -/
theorem getElem_rectMatMulOutput_entry (M : RectMatMulInstance) (i : Fin M.p) (j : Fin M.r)
    (hidx : 2 + i.val * M.r + j.val < (rectMatMulOutput M).length) :
    (rectMatMulOutput M)[2 + i.val * M.r + j.val]'hidx =
      ∑ l : Fin M.q, M.matA i l * M.matB l j := by
  let f (i' : Fin M.p) (j' : Fin M.r) : ℕ := ∑ l : Fin M.q, M.matA i' l * M.matB l j'
  have hflat : ((List.finRange M.p).flatMap fun i' ↦
      (List.finRange M.r).map fun j' ↦ f i' j')[i.val * M.r + j.val]? = some (f i j) := by
    have hsplit : List.finRange M.p =
        (List.finRange M.p).take i.val ++ i :: (List.finRange M.p).drop (i.val + 1) := by
      conv_lhs => rw [← List.take_append_drop i.val (List.finRange M.p)]
      rw [List.drop_eq_getElem_cons (by simp), List.getElem_finRange]; simp
    have htake : (((List.finRange M.p).take i.val).flatMap fun i' ↦
        (List.finRange M.r).map fun j' ↦ f i' j').length = i.val * M.r := by
      rw [List.length_flatMap]; simp
    rw [hsplit, List.flatMap_append, List.flatMap_cons,
      List.getElem?_append_right (by rw [htake]; omega), htake, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simp), List.getElem?_map,
      List.getElem?_eq_getElem (by simp)]
    simp
  have hget : (rectMatMulOutput M)[2 + i.val * M.r + j.val]? = some (f i j) := by
    change ([M.p, M.r] ++ ((List.finRange M.p).flatMap fun i' ↦
      (List.finRange M.r).map fun j' ↦ f i' j'))[2 + i.val * M.r + j.val]? = _
    have h2 : ([M.p, M.r] : List ℕ).length = 2 := rfl
    rw [List.getElem?_append_right (by rw [h2]; omega), h2,
      show 2 + i.val * M.r + j.val - 2 = i.val * M.r + j.val from by omega]
    exact hflat
  have hsome := List.getElem?_eq_getElem hidx
  rw [hsome] at hget
  exact Option.some.inj hget

/-- Polynomial scale transfer `M_s < (S + 1)^e` yields `logWidth kW_sub M_s ≤ w - 1` and `1 ≤ w`.
-/
theorem logWidth_le_sub_one_of_lt_pow {kW_sub e S M_s w : ℕ}
    (he : 1 ≤ e) (hM : M_s < (S + 1) ^ e)
    (hw : logWidth (kW_sub * e + 1) S ≤ w) :
    logWidth kW_sub M_s ≤ w - 1 ∧ 1 ≤ w := by
  have hS : S + 1 ≤ 2 ^ (Nat.log 2 S + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two S
  have hM_pow : M_s < 2 ^ (e * (Nat.log 2 S + 1)) := by
    calc M_s < (S + 1) ^ e := hM
      _ ≤ (2 ^ (Nat.log 2 S + 1)) ^ e := Nat.pow_le_pow_left hS e
      _ = 2 ^ (e * (Nat.log 2 S + 1)) := by rw [← pow_mul, Nat.mul_comm]
  have hlog : Nat.log 2 M_s + 1 ≤ e * (Nat.log 2 S + 1) := by
    by_cases hM0 : M_s = 0
    · subst hM0
      have : 1 ≤ Nat.log 2 S + 1 := Nat.succ_pos _
      simp only [Nat.log_zero_right, zero_add]
      nlinarith
    · have hlt := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hM0).mpr hM_pow
      omega
  have hlw : logWidth kW_sub M_s + 1 ≤ logWidth (kW_sub * e + 1) S := by
    unfold logWidth
    calc kW_sub * (Nat.log 2 M_s + 1) + 1
        ≤ kW_sub * (e * (Nat.log 2 S + 1)) + (Nat.log 2 S + 1) :=
          Nat.add_le_add (Nat.mul_le_mul_left kW_sub hlog) (Nat.succ_pos _)
      _ = (kW_sub * e + 1) * (Nat.log 2 S + 1) := by ring
  omega

/-- If `a` fits in `w - 1` bits (`1 ≤ w`), then `2 * a` fits in `w` bits. -/
theorem fits_double_of_fits_sub_one {w a : ℕ} (hw : 1 ≤ w) (h : Fits (w - 1) a) :
    Fits w (2 * a) := by
  unfold Fits at h ⊢
  calc 2 * a < 2 * 2 ^ (w - 1) := Nat.mul_lt_mul_of_pos_left h (by decide)
    _ = 2 ^ w := by rw [← pow_succ', show w - 1 + 1 = w from by omega]

/-- Absorbs the dyadic depth factor `D` into an arbitrary `ε = γ₁ - γ' > 0` exponent slack. -/
theorem dyadic_log_absorb {D P n : ℕ} {γ' γ₁ : ℝ}
    (hP_eq : P = 2 ^ D) (hP_lt : P < 2 * n) (hγ_lt : γ' < γ₁) (hγ₁_nn : 0 ≤ γ₁) :
    (D : ℝ) * (P : ℝ) ^ γ' ≤
      ((2 : ℝ) ^ γ₁ / ((γ₁ - γ') * Real.log 2)) * (n : ℝ) ^ γ₁ := by
  set δ := γ₁ - γ'
  have hδ : 0 < δ := sub_pos.mpr hγ_lt
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hP_pos : (0 : ℝ) < (P : ℝ) := by rw [hP_eq]; positivity
  have hD_le_exp : (D : ℝ) * (δ * Real.log 2) ≤ (P : ℝ) ^ δ := by
    have hexp := Real.add_one_le_exp ((D : ℝ) * (δ * Real.log 2))
    have hpow_eq : Real.exp ((D : ℝ) * (δ * Real.log 2)) = (P : ℝ) ^ δ := by
      rw [Real.rpow_def_of_pos hP_pos δ, hP_eq, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      congr 1; ring
    linarith
  have hD_le_Pδ : (D : ℝ) ≤ (1 / (δ * Real.log 2)) * (P : ℝ) ^ δ := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (mul_pos hδ hlog2)]
    exact hD_le_exp
  have hPr_nn : (0 : ℝ) ≤ (P : ℝ) ^ γ' := by positivity
  have hP_le_2n : (P : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hP_lt.le
  calc (D : ℝ) * (P : ℝ) ^ γ'
      ≤ ((1 / (δ * Real.log 2)) * (P : ℝ) ^ δ) * (P : ℝ) ^ γ' :=
        mul_le_mul_of_nonneg_right hD_le_Pδ hPr_nn
    _ = (1 / (δ * Real.log 2)) * ((P : ℝ) ^ δ * (P : ℝ) ^ γ') := by ring
    _ = (1 / (δ * Real.log 2)) * (P : ℝ) ^ γ₁ := by
        rw [← Real.rpow_add hP_pos]; congr 2; dsimp only [δ]; ring
    _ ≤ (1 / (δ * Real.log 2)) * (2 * (n : ℝ)) ^ γ₁ := by
        gcongr
    _ = (1 / (δ * Real.log 2)) * ((2 : ℝ) ^ γ₁ * (n : ℝ) ^ γ₁) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
    _ = ((2 : ℝ) ^ γ₁ / (δ * Real.log 2)) * (n : ℝ) ^ γ₁ := by ring

/-! ### 3. Outer-Loop Machine Invariant and One-Step Certification -/

/-- Exact correspondence between machine state `z : Data R` and pure dyadic simulation state
`st : QuadSim` at iteration `t`. -/
structure QuadMachineMatch {F : ConstraintFamily} (Φ : CSPInstance F)
    (D P k oddStart r_mm : ℕ) (mem0 : ℕ → ℕ) (st : QuadSim)
    (z : Data (r_mm + 8 + quadBankSize F k)) : Prop where
  /-- Static tables below `sl.prev1` agree with `mem0`. -/
  static_agree : ∀ s < (mkQuadSlots Φ.n Φ.constraints.length P k).prev1,
    z.mem (oddStart + 2 * s) = mem0 (oddStart + 2 * s)
  /-- Control registers match `st.ctrl`. -/
  ctrl_eq : QuadCtrlRegs st.ctrl (z.comap (quadStepBank F k r_mm))
  /-- `rBest` equals `st.best`. -/
  best_eq : (z.comap (quadStepBank F k r_mm)).regs (qR 3) = st.best
  /-- `rN` holds `Φ.n`. -/
  r_n : (z.comap (quadStepBank F k r_mm)).regs (qR 4) = Φ.n
  /-- `rM` holds `Φ.constraints.length`. -/
  r_m : (z.comap (quadStepBank F k r_mm)).regs (qR 5) = Φ.constraints.length
  /-- `rOddStart` holds `oddStart`. -/
  r_os : (z.comap (quadStepBank F k r_mm)).regs (qR 6) = oddStart
  /-- `rPosEmpty` holds the empty-subset positive cell. -/
  r_pe : (z.comap (quadStepBank F k r_mm)).regs (qR 7) =
    brutePosCell 2 Φ.constraints (Φ.n + (Φ.n + 1) * Φ.n)
  /-- `rNegShift` holds the shifted empty-subset negative cell. -/
  r_ns : (z.comap (quadStepBank F k r_mm)).regs (qR 8) =
    bruteNegCell 2 Φ.constraints (Φ.n + (Φ.n + 1) * Φ.n) +
      quadTotalShift F k Φ.constraints.length
  /-- `rD` holds `D`. -/
  r_d : (z.comap (quadStepBank F k r_mm)).regs (qR 9) = D
  /-- `rP` holds `P`. -/
  r_p : (z.comap (quadStepBank F k r_mm)).regs (qR 11) = P
  /-- `rN1` holds `P ^ quadA1 k`. -/
  r_n1 : (z.comap (quadStepBank F k r_mm)).regs (qR 20) = P ^ quadA1 k
  /-- `rN2` holds `P ^ quadA2 k`. -/
  r_n2 : (z.comap (quadStepBank F k r_mm)).regs (qR 21) = P ^ quadA2 k
  /-- `rN3` holds `P ^ quadA3 k`. -/
  r_n3 : (z.comap (quadStepBank F k r_mm)).regs (qR 22) = P ^ quadA3 k
  /-- `rDCap` holds the diagonal-table capacity. -/
  r_dc : (z.comap (quadStepBank F k r_mm)).regs (qR 23) =
    P ^ quadA2 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA2 k
  /-- `rOne` holds `1`. -/
  r_1 : (z.comap (quadStepBank F k r_mm)).regs (qR 24) = 1
  /-- `rZero` holds `0`. -/
  r_0 : (z.comap (quadStepBank F k r_mm)).regs (qR 25) = 0
  /-- Diagonal-dominance table invariant holds at `st.ctrl.actLen`. -/
  diag_inv : QuadDiagTableInv (P ^ quadA1 k) (P ^ quadA2 k) (P ^ quadA3 k) oddStart
    (mkQuadSlots Φ.n Φ.constraints.length P k) st.ctrl.actLen z.mem
  /-- Active parent boxes in `prev1..prev3` match `st.prevBoxes`. -/
  prev_agree : st.ctrl.cont = 1 →
    ∀ j (hj : j < st.prevBoxes.length),
      let sl := mkQuadSlots Φ.n Φ.constraints.length P k
      (z.mem (oddStart + 2 * (sl.prev1 + j)),
       z.mem (oddStart + 2 * (sl.prev2 + j)),
       z.mem (oddStart + 2 * (sl.prev3 + j))) = st.prevBoxes[j]
  /-- Active diagonal index list matches `st.activeIdxs`. -/
  act_agree : ∀ j (hj : j < st.activeIdxs.length),
    let sl := mkQuadSlots Φ.n Φ.constraints.length P k
    z.mem (oddStart + 2 * (sl.active + j)) = st.activeIdxs[j]
  /-- Diagonal table entries match `st.diagBox`. -/
  diag_agree : ∀ idx < P ^ quadA2 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA3 k +
      P ^ quadA1 k * P ^ quadA2 k,
    let sl := mkQuadSlots Φ.n Φ.constraints.length P k
    (z.mem (oddStart + 2 * (sl.diagSeen + idx)) = 0 ↔ st.diagBox idx = none) ∧
    ∀ b, st.diagBox idx = some b →
      z.mem (oddStart + 2 * (sl.diagSeen + idx)) = 1 ∧
      z.mem (oddStart + 2 * (sl.diagShift + idx)) = boxShift b ∧
      (z.mem (oddStart + 2 * (sl.diagB1 + idx)),
       z.mem (oddStart + 2 * (sl.diagB2 + idx)),
       z.mem (oddStart + 2 * (sl.diagB3 + idx))) = b

/-- Preserves `QuadMachineMatch` across `evenCleanupCode` (which preserves odd memory below
`oddLogBase` and all registers `≥ r_mm + 6`). -/
theorem quadMachineMatch_of_clean_agree {F : ConstraintFamily} {Φ : CSPInstance F}
    {D P k oddStart r_mm : ℕ} {mem0 : ℕ → ℕ} {st : QuadSim}
    (hodd : oddStart % 2 = 1)
    (hprev_le : st.ctrl.cont = 1 →
      st.prevBoxes.length ≤
        P ^ quadA2 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA2 k)
    (hact_le : st.activeIdxs.length ≤
      P ^ quadA2 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA2 k)
    {y z : Data (r_mm + 8 + quadBankSize F k)}
    (hy : QuadMachineMatch Φ D P k oddStart r_mm mem0 st y)
    (hmem : ∀ b : ℕ, 2 * b + 1 < oddStart +
      2 * (mkQuadSlots Φ.n Φ.constraints.length P k).totalSlots
      → z.mem (2 * b + 1) = y.mem (2 * b + 1))
    (hregs : ∀ q : Fin (r_mm + 8 + quadBankSize F k), r_mm + 6 ≤ q.val → z.regs q = y.regs q) :
    QuadMachineMatch Φ D P k oddStart r_mm mem0 st z := by
  let sl := mkQuadSlots Φ.n Φ.constraints.length P k
  let D_cap := P ^ quadA2 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA3 k +
    P ^ quadA1 k * P ^ quadA2 k
  have hms : ∀ s < sl.totalSlots, z.mem (oddStart + 2 * s) = y.mem (oddStart + 2 * s) := by
    intro s hs
    change s < (mkQuadSlots Φ.n Φ.constraints.length P k).totalSlots at hs
    have h1 := hmem ((oddStart + 2 * s) / 2) (by omega)
    rwa [show 2 * ((oddStart + 2 * s) / 2) + 1 = oddStart + 2 * s from by omega] at h1
  have hrc : ∀ j : Fin (quadBankSize F k), 1 ≤ j.val →
      (z.comap (quadStepBank F k r_mm)).regs j = (y.comap (quadStepBank F k r_mm)).regs j :=
    fun j hj ↦ hregs (quadStepBank F k r_mm j) (quadBank_ge6 F k r_mm j hj)
  have hsl_lt : sl.prev1 ≤ sl.totalSlots ∧ sl.prev1 + 12 * D_cap ≤ sl.totalSlots ∧
      sl.prev2 = sl.prev1 + D_cap ∧ sl.prev3 = sl.prev1 + 2 * D_cap ∧
      sl.diagSeen = sl.prev1 + 6 * D_cap ∧ sl.diagShift = sl.prev1 + 7 * D_cap ∧
      sl.diagB1 = sl.prev1 + 8 * D_cap ∧ sl.diagB2 = sl.prev1 + 9 * D_cap ∧
      sl.diagB3 = sl.prev1 + 10 * D_cap ∧ sl.active = sl.prev1 + 11 * D_cap := by
    simp only [sl, mkQuadSlots_prev1, mkQuadSlots_prev2, mkQuadSlots_prev3, mkQuadSlots_diagSeen,
      mkQuadSlots_diagShift, mkQuadSlots_diagB1, mkQuadSlots_diagB2, mkQuadSlots_diagB3,
      mkQuadSlots_active, mkQuadSlots_totalSlots, D_cap]
    exact ⟨by omega, by omega, trivial, trivial, by ring, by ring, by ring, by ring, by ring,
      by ring⟩
  refine ⟨fun s hs ↦ (hms s (lt_of_lt_of_le hs hsl_lt.1)).trans (hy.static_agree s hs),
    ⟨(hrc (qR 2) qd).trans hy.ctrl_eq.1,
     (hrc (qR 10) qd).trans hy.ctrl_eq.2.1,
     (hrc (qR 12) qd).trans hy.ctrl_eq.2.2.1,
     (hrc (qR 13) qd).trans hy.ctrl_eq.2.2.2.1,
     (hrc (qR 14) qd).trans hy.ctrl_eq.2.2.2.2.1,
     (hrc (qR 15) qd).trans hy.ctrl_eq.2.2.2.2.2.1,
     (hrc (qR 16) qd).trans hy.ctrl_eq.2.2.2.2.2.2.1,
     (hrc (qR 17) qd).trans hy.ctrl_eq.2.2.2.2.2.2.2.1,
     (hrc (qR 18) qd).trans hy.ctrl_eq.2.2.2.2.2.2.2.2.1,
     (hrc (qR 19) qd).trans hy.ctrl_eq.2.2.2.2.2.2.2.2.2⟩,
    (hrc (qR 3) qd).trans hy.best_eq,
    (hrc (qR 4) qd).trans hy.r_n,
    (hrc (qR 5) qd).trans hy.r_m,
    (hrc (qR 6) qd).trans hy.r_os,
    (hrc (qR 7) qd).trans hy.r_pe,
    (hrc (qR 8) qd).trans hy.r_ns,
    (hrc (qR 9) qd).trans hy.r_d,
    (hrc (qR 11) qd).trans hy.r_p,
    (hrc (qR 20) qd).trans hy.r_n1,
    (hrc (qR 21) qd).trans hy.r_n2,
    (hrc (qR 22) qd).trans hy.r_n3,
    (hrc (qR 23) qd).trans hy.r_dc,
    (hrc (qR 24) qd).trans hy.r_1,
    (hrc (qR 25) qd).trans hy.r_0,
    ?_, fun hct j hj ↦ ?_, fun j hj ↦ ?_, fun idx hidx ↦ ?_⟩
  · have hdi := hy.diag_inv
    have hal : st.ctrl.actLen ≤ D_cap := hdi.actLen_le
    refine ⟨hdi.actLen_le,
      fun j hj ↦ by rw [hms (sl.active + j) (by omega)]; exact hdi.active_lt j hj,
      fun j₁ hj₁ j₂ hj₂ hEq ↦ by
        rw [hms (sl.active + j₁) (by omega), hms (sl.active + j₂) (by omega)] at hEq
        exact hdi.active_inj j₁ hj₁ j₂ hj₂ hEq,
      fun idx hidx ↦ by
        change idx < D_cap at hidx
        rw [hms (sl.diagSeen + idx) (by omega)]
        refine ⟨⟨fun h1 ↦ ?_, fun ⟨j, hj, hact⟩ ↦ ?_⟩, (hdi.seen_iff idx hidx).2⟩
        · obtain ⟨j, hj, hact⟩ := (hdi.seen_iff idx hidx).1.mp h1
          exact ⟨j, hj, (hms (sl.active + j) (by omega)).trans hact⟩
        · rw [hms (sl.active + j) (by omega)] at hact
          exact (hdi.seen_iff idx hidx).1.mpr ⟨j, hj, hact⟩,
      fun idx hidx h1 ↦ by
        change idx < D_cap at hidx
        rw [hms (sl.diagSeen + idx) (by omega)] at h1
        dsimp only
        rw [hms (sl.diagB1 + idx) (by omega), hms (sl.diagB2 + idx) (by omega),
          hms (sl.diagB3 + idx) (by omega), hms (sl.diagShift + idx) (by omega)]
        exact hdi.entry_sound idx hidx h1⟩
  · have hj_lt : j < D_cap := lt_of_lt_of_le hj (hprev_le hct)
    dsimp only
    rw [hms (sl.prev1 + j) (by omega), hms (sl.prev2 + j) (by omega),
      hms (sl.prev3 + j) (by omega)]
    exact hy.prev_agree hct j hj
  · have hj_lt : j < D_cap := lt_of_lt_of_le hj hact_le
    dsimp only
    rw [hms (sl.active + j) (by omega)]
    exact hy.act_agree j hj
  · change idx < D_cap at hidx
    dsimp only
    rw [hms (sl.diagSeen + idx) (by omega), hms (sl.diagShift + idx) (by omega),
      hms (sl.diagB1 + idx) (by omega), hms (sl.diagB2 + idx) (by omega),
      hms (sl.diagB3 + idx) (by omega)]
    exact hy.diag_agree idx hidx

private lemma exec_quadPostCall0_phase2 {F : ConstraintFamily} {k w D P oddStart : ℕ}
    (hk : 3 ≤ k) (har : familyMaxArity F ≤ 2) (x : CSPSetInstance F) (mem0 : ℕ → ℕ)
    (hstat0 : QuadStaticTables x.inst D P k oddStart mem0)
    (st : QuadSim) (hst_inv : QuadSimInv x D P k oddStart hk mem0 st)
    (hct : st.ctrl.cont = 1)
    (u0 u1 : Data (quadBankSize F k))
    (hu0_static : ∀ s < (mkQuadSlots x.inst.n x.inst.constraints.length P k).prev1,
      u0.mem (oddStart + 2 * s) = mem0 (oddStart + 2 * s))
    (hu0_ctrl : QuadCtrlRegs st.ctrl u0)
    (hu0_best : u0.regs (qR 3) = st.best)
    (hu0_n : u0.regs (qR 4) = x.inst.n)
    (hu0_os : u0.regs (qR 6) = oddStart)
    (hu0_pe : u0.regs (qR 7) =
      brutePosCell 2 x.inst.constraints (x.inst.n + (x.inst.n + 1) * x.inst.n))
    (hu0_ns : u0.regs (qR 8) =
      bruteNegCell 2 x.inst.constraints (x.inst.n + (x.inst.n + 1) * x.inst.n) +
        quadTotalShift F k x.inst.constraints.length)
    (hu0_d : u0.regs (qR 9) = D)
    (hu0_n1 : u0.regs (qR 20) = P ^ quadA1 k)
    (hu0_n2 : u0.regs (qR 21) = P ^ quadA2 k)
    (hu0_n3 : u0.regs (qR 22) = P ^ quadA3 k)
    (hu0_dc : u0.regs (qR 23) =
      P ^ quadA2 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA2 k)
    (hu0_1 : u0.regs (qR 24) = 1) (hu0_0 : u0.regs (qR 25) = 0)
    (hu0_diag_inv : QuadDiagTableInv (P ^ quadA1 k) (P ^ quadA2 k) (P ^ quadA3 k) oddStart
      (mkQuadSlots x.inst.n x.inst.constraints.length P k) st.ctrl.actLen u0.mem)
    (hu0_prev : ∀ j (hj : j < st.prevBoxes.length),
      let sl := mkQuadSlots x.inst.n x.inst.constraints.length P k
      (u0.mem (oddStart + 2 * (sl.prev1 + j)),
       u0.mem (oddStart + 2 * (sl.prev2 + j)),
       u0.mem (oddStart + 2 * (sl.prev3 + j))) = st.prevBoxes[j])
    (hu0_act : ∀ j (hj : j < st.activeIdxs.length),
      let sl := mkQuadSlots x.inst.n x.inst.constraints.length P k
      u0.mem (oddStart + 2 * (sl.active + j)) = st.activeIdxs[j])
    (hu0_diag : ∀ idx < P ^ quadA2 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA3 k +
        P ^ quadA1 k * P ^ quadA2 k,
      let sl := mkQuadSlots x.inst.n x.inst.constraints.length P k
      (u0.mem (oddStart + 2 * (sl.diagSeen + idx)) = 0 ↔ st.diagBox idx = none) ∧
      ∀ b, st.diagBox idx = some b →
        u0.mem (oddStart + 2 * (sl.diagSeen + idx)) = 1 ∧
        u0.mem (oddStart + 2 * (sl.diagShift + idx)) = boxShift b ∧
        (u0.mem (oddStart + 2 * (sl.diagB1 + idx)),
         u0.mem (oddStart + 2 * (sl.diagB2 + idx)),
         u0.mem (oddStart + 2 * (sl.diagB3 + idx))) = b)
    (hu0_i1 : u0.regs (qR 35) =
      (quadChildBoxOf k (st.prevBoxes.getD st.ctrl.bIdx (0, 0, 0)) st.ctrl.cIdx).1)
    (hu0_i2 : u0.regs (qR 36) =
      (quadChildBoxOf k (st.prevBoxes.getD st.ctrl.bIdx (0, 0, 0)) st.ctrl.cIdx).2.1)
    (hu0_i3 : u0.regs (qR 37) =
      (quadChildBoxOf k (st.prevBoxes.getD st.ctrl.bIdx (0, 0, 0)) st.ctrl.cIdx).2.2)
    (hchild_lt :
      let child := quadChildBoxOf k (st.prevBoxes.getD st.ctrl.bIdx (0, 0, 0)) st.ctrl.cIdx
      child.1 < P ^ quadA1 k ∧ child.2.1 < P ^ quadA2 k ∧ child.2.2 < P ^ quadA3 k)
    (hpl_le_Dcap : st.ctrl.prevLen ≤
      P ^ quadA2 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA2 k)
    (hu1_m : u1.mem = u0.mem)
    (hu1_r : ∀ j : Fin (quadBankSize F k), j.val < 26 → u1.regs j = u0.regs j)
    (hu1_ch : u1.regs (qR 35) = u0.regs (qR 35) ∧ u1.regs (qR 36) = u0.regs (qR 36) ∧
      u1.regs (qR 37) = u0.regs (qR 37))
    (hu1_hit_mem0 :
      let child := quadChildBoxOf k (st.prevBoxes.getD st.ctrl.bIdx (0, 0, 0)) st.ctrl.cIdx
      u1.regs ⟨43 + 2 * k, lt_quadBankSize (by omega)⟩ =
        if (Classical.propDecidable
          (quadBoxHasTri x.inst P k oddStart hk mem0 child st.ctrl.sNext st.ctrl.w12
            st.ctrl.w23 st.ctrl.w13)).decide
        then 1 else 0)
    (hfit : Fits w (oddStart + 2 * (mkQuadSlots x.inst.n x.inst.constraints.length P k).totalSlots +
      4 * (x.inst.n + 1) ^ 2 + 16 * x.inst.constraints.length +
      2 * quadNodeShift x.inst.constraints.length (quadA1 k) +
      2 * quadNodeShift x.inst.constraints.length (quadA2 k) +
      2 * quadNodeShift x.inst.constraints.length (quadA3 k) +
      32 * k * k * F.length + 16 * k * k * x.inst.constraints.length +
      quadW12Max F k + quadW23Max F k + quadW13Max F k +
      4 * P ^ k + 3 * P + D + 2 ^ k + 100)) :
    let R := quadBankSize F k
    let sl := mkQuadSlots x.inst.n x.inst.constraints.length P k
    let c := st.ctrl
    let N1 := P ^ quadA1 k; let N2 := P ^ quadA2 k; let N3 := P ^ quadA3 k
    let D_cap := N2 * N3 + N1 * N3 + N1 * N2
    let child := quadChildBoxOf k (st.prevBoxes.getD c.bIdx (0, 0, 0)) c.cIdx
    let hit : Prop := quadBoxHasTri x.inst P k oddStart hk mem0 child c.sNext c.w12 c.w23 c.w13
    let post : ℕ × (ℕ → Option Box3) × List ℕ × QuadCtrl :=
      if (Classical.propDecidable hit).decide then
        if c.curD + 1 = D then
          (max st.best (quadLeafScore x.inst P k oddStart mem0 child c.w12 c.w23 c.w13),
            st.diagBox, st.activeIdxs, c)
        else
          let idx := quadDiagIdx N1 N2 N3 child
          match st.diagBox idx with
          | none =>
            (st.best, Function.update st.diagBox idx (some child), st.activeIdxs ++ [idx],
              { c with actLen := c.actLen + 1 })
          | some old =>
            if boxShift child < boxShift old then
              (st.best, Function.update st.diagBox idx (some child), st.activeIdxs, c)
            else (st.best, st.diagBox, st.activeIdxs, c)
      else (st.best, st.diagBox, st.activeIdxs, c)
    let best1 := post.1; let diag1 := post.2.1; let act1 := post.2.2.1; let c1 := post.2.2.2
    ∃ u2 : Data R,
      ExecWithin w (quadRecordHitCode F k) u1 u2 75 ∧
      QuadCtrlRegs c1 u2 ∧
      u2.regs (qR 3) = best1 ∧
      QuadDiagTableInv N1 N2 N3 oddStart sl c1.actLen u2.mem ∧
      (c1.curD + 1 = D → c1.actLen = 0) ∧
      c1.actLen = act1.length ∧
      (∀ s < sl.prev1, u2.mem (oddStart + 2 * s) = mem0 (oddStart + 2 * s)) ∧
      (∀ j (hj : j < st.prevBoxes.length),
        (u2.mem (oddStart + 2 * (sl.prev1 + j)),
         u2.mem (oddStart + 2 * (sl.prev2 + j)),
         u2.mem (oddStart + 2 * (sl.prev3 + j))) = st.prevBoxes[j]) ∧
      (∀ j (hj : j < act1.length), u2.mem (oddStart + 2 * (sl.active + j)) = act1[j]) ∧
      (∀ idx < D_cap,
        (u2.mem (oddStart + 2 * (sl.diagSeen + idx)) = 0 ↔ diag1 idx = none) ∧
        ∀ b, diag1 idx = some b →
          u2.mem (oddStart + 2 * (sl.diagSeen + idx)) = 1 ∧
          u2.mem (oddStart + 2 * (sl.diagShift + idx)) = boxShift b ∧
          (u2.mem (oddStart + 2 * (sl.diagB1 + idx)),
           u2.mem (oddStart + 2 * (sl.diagB2 + idx)),
           u2.mem (oddStart + 2 * (sl.diagB3 + idx))) = b) ∧
      (∀ a, (∀ s, sl.diagSeen ≤ s → s < sl.sortScratch → a ≠ oddStart + 2 * s) →
        u2.mem a = u0.mem a) ∧
      ∀ reg : Fin R, reg.val < 26 → reg.val ≠ 3 → reg.val ≠ 19 → u2.regs reg = u0.regs reg := by
  intro R sl c N1 N2 N3 D_cap child hit post best1 diag1 act1 c1
  obtain ⟨_, hP_eq, _, _⟩ := hstat0.dyadic_bounds
  obtain ⟨hcurD, _, _, hlen_prev, _, _, hal_eq,
    hw12, hw23, hw13, hleaf0, _, _, _, _, _, _, hdiag_sound, _⟩ := hst_inv.active_inv hct
  have hu0_stat : QuadStaticTables x.inst D P k oddStart u0.mem :=
    hstat0.of_mem_agree hu0_static
  have hpe_le : brutePosCell 2 x.inst.constraints (x.inst.n + (x.inst.n + 1) * x.inst.n) ≤
      16 * x.inst.constraints.length := by
    have hb := (brutePosNegCell_le 2 x.inst.constraints (x.inst.n + (x.inst.n + 1) * x.inst.n)).1
    have h4 : 4 ^ familyMaxArity F ≤ 16 := Nat.pow_le_pow_right (by decide) har
    exact hb.trans (Nat.mul_le_mul_right _ h4)
  by_cases hhit : hit
  · have hhit_d : (Classical.propDecidable hit).decide = true := classical_decide_eq_true hhit
    have hu1_hit1 : u1.regs ⟨43 + 2 * k, lt_quadBankSize (by omega)⟩ = 1 := by
      rw [hu1_hit_mem0]; exact ite_eq_left hhit_d
    by_cases hleaf : c.curD + 1 = D
    · have hpost_eq : post =
          (max st.best (quadLeafScore x.inst P k oddStart mem0 child c.w12 c.w23 c.w13),
            st.diagBox, st.activeIdxs, c) := by
        dsimp only [post]; rw [hhit_d, ite_eq_left rfl, ite_eq_left hleaf]
      obtain ⟨u2, eu2, hu2_m, hu2_best, hu2_keep⟩ :=
        exec_quadRecordHitCode_leaf (w := w) x.inst u1 (hu1_m.symm ▸ hu0_stat) st.best
          (brutePosCell 2 x.inst.constraints (x.inst.n + (x.inst.n + 1) * x.inst.n))
          (bruteNegCell 2 x.inst.constraints (x.inst.n + (x.inst.n + 1) * x.inst.n) +
            quadTotalShift F k x.inst.constraints.length)
          c.curD c.w12 c.w23 c.w13 child hleaf hchild_lt
          ((hu1_r _ qd).trans hu0_best) ((hu1_r _ qd).trans hu0_n)
          ((hu1_r _ qd).trans hu0_os) ((hu1_r _ qd).trans hu0_pe)
          ((hu1_r _ qd).trans hu0_ns) ((hu1_r _ qd).trans hu0_d)
          ((hu1_r _ qd).trans hu0_ctrl.2.1)
          ((hu1_r _ qd).trans hu0_ctrl.2.2.2.1)
          ((hu1_r _ qd).trans hu0_ctrl.2.2.2.2.1)
          ((hu1_r _ qd).trans hu0_ctrl.2.2.2.2.2.1)
          ((hu1_r _ qd).trans hu0_n1) ((hu1_r _ qd).trans hu0_n2)
          ((hu1_r _ qd).trans hu0_n3) ((hu1_r _ qd).trans hu0_1)
          (hu1_ch.1.trans hu0_i1) (hu1_ch.2.1.trans hu0_i2) (hu1_ch.2.2.trans hu0_i3) hu1_hit1
          (hfit.of_le (by dsimp only [c]; omega))
      have hu2_mem0 : u2.mem = u0.mem := hu2_m.trans hu1_m
      have hscore_eq :
          (brutePosCell 2 x.inst.constraints (x.inst.n + (x.inst.n + 1) * x.inst.n) +
            u1.mem (oddStart + 2 * (sl.nw1 + child.1)) +
            u1.mem (oddStart + 2 * (sl.nw2 + child.2.1)) +
            u1.mem (oddStart + 2 * (sl.nw3 + child.2.2)) + c.w12 + c.w23 + c.w13) -
          (bruteNegCell 2 x.inst.constraints (x.inst.n + (x.inst.n + 1) * x.inst.n) +
            quadTotalShift F k x.inst.constraints.length) =
          quadLeafScore x.inst P k oddStart mem0 child c.w12 c.w23 c.w13 := by
        rw [quadLeafScore_eq, hu1_m,
          hu0_static (sl.nw1 + child.1)
            (by simp [sl, child, c] at hchild_lt ⊢; omega),
          hu0_static (sl.nw2 + child.2.1)
            (by simp [sl, child, c] at hchild_lt ⊢; omega),
          hu0_static (sl.nw3 + child.2.2)
            (by simp [sl, child, c] at hchild_lt ⊢; omega)]
      have hc1_eq : c1 = c := by dsimp [c1]; rw [hpost_eq]
      have hb1_eq : best1 = max st.best
          (quadLeafScore x.inst P k oddStart mem0 child c.w12 c.w23 c.w13) := by
        dsimp [best1]; rw [hpost_eq]
      have hd1_eq : diag1 = st.diagBox := by dsimp [diag1]; rw [hpost_eq]
      have ha1_eq : act1 = st.activeIdxs := by dsimp [act1]; rw [hpost_eq]
      refine ⟨u2, eu2, ?_, by rw [hb1_eq, ← hscore_eq]; exact hu2_best,
        by rw [hc1_eq, hu2_mem0]; exact hu0_diag_inv, by rw [hc1_eq]; exact hleaf0,
        by rw [hc1_eq, ha1_eq]; exact hal_eq,
        fun s hs ↦ by rw [hu2_mem0]; exact hu0_static s hs,
        fun j hj ↦ by rw [hu2_mem0]; exact hu0_prev j hj,
        fun j hj ↦ by rw [hu2_mem0]; simp only [ha1_eq] at hj ⊢; exact hu0_act j hj,
        fun idx hidx ↦ by rw [hu2_mem0, hd1_eq]; exact hu0_diag idx hidx,
        fun a _ ↦ congrFun hu2_mem0 a,
        fun reg hlt h3 _ ↦ (hu2_keep reg hlt h3).trans (hu1_r reg hlt)⟩
      rw [hc1_eq]
      exact ⟨(hu2_keep _ qd qd).trans ((hu1_r _ qd).trans hu0_ctrl.1),
        (hu2_keep _ qd qd).trans ((hu1_r _ qd).trans hu0_ctrl.2.1),
        (hu2_keep _ qd qd).trans ((hu1_r _ qd).trans hu0_ctrl.2.2.1),
        (hu2_keep _ qd qd).trans ((hu1_r _ qd).trans hu0_ctrl.2.2.2.1),
        (hu2_keep _ qd qd).trans ((hu1_r _ qd).trans hu0_ctrl.2.2.2.2.1),
        (hu2_keep _ qd qd).trans ((hu1_r _ qd).trans hu0_ctrl.2.2.2.2.2.1),
        (hu2_keep _ qd qd).trans ((hu1_r _ qd).trans hu0_ctrl.2.2.2.2.2.2.1),
        (hu2_keep _ qd qd).trans ((hu1_r _ qd).trans hu0_ctrl.2.2.2.2.2.2.2.1),
        (hu2_keep _ qd qd).trans ((hu1_r _ qd).trans hu0_ctrl.2.2.2.2.2.2.2.2.1),
        (hu2_keep _ qd qd).trans ((hu1_r _ qd).trans hu0_ctrl.2.2.2.2.2.2.2.2.2)⟩
    · have hnl : c.curD + 1 < D := by dsimp only [c] at hleaf ⊢; omega
      obtain ⟨u2, eu2, hu2_dinv, hu2_al, hu2_seen1, hu2_sh_le_ch, hu2_sh_le_old, hu2_prov,
        hu2_act_new, hu2_other_idx, hu2_act_old, hu2_out, hu2_keep⟩ :=
        exec_quadRecordHitCode_nonLeaf (w := w) x.inst u1 c.curD c.actLen child hnl hchild_lt
          (hu1_m.symm ▸ hu0_diag_inv)
          ((hu1_r _ qd).trans hu0_n) ((hu1_r _ qd).trans hu0_os)
          ((hu1_r _ qd).trans hu0_d) ((hu1_r _ qd).trans hu0_ctrl.2.1)
          ((hu1_r _ qd).trans hu0_ctrl.2.2.2.2.2.2.2.2.2)
          ((hu1_r _ qd).trans hu0_n1) ((hu1_r _ qd).trans hu0_n2)
          ((hu1_r _ qd).trans hu0_n3) ((hu1_r _ qd).trans hu0_dc)
          ((hu1_r _ qd).trans hu0_1) ((hu1_r _ qd).trans hu0_0)
          (hu1_ch.1.trans hu0_i1) (hu1_ch.2.1.trans hu0_i2) (hu1_ch.2.2.trans hu0_i3) hu1_hit1
          (hfit.of_le (by omega))
      let idx := quadDiagIdx N1 N2 N3 child
      have hidx_lt : idx < D_cap := quadDiagIdx_lt hchild_lt
      have hsl_rel : sl.prev1 ≤ sl.diagSeen ∧ sl.prev3 + D_cap ≤ sl.diagSeen ∧
          sl.prev2 = sl.prev1 + D_cap ∧ sl.prev3 = sl.prev1 + 2 * D_cap := by
        simp only [sl, mkQuadSlots_prev1, mkQuadSlots_prev2, mkQuadSlots_prev3,
          mkQuadSlots_diagSeen, D_cap, N1, N2, N3]
        exact ⟨by omega, by omega, trivial, trivial⟩
      have hprev_lt_D : st.prevBoxes.length ≤ D_cap := by rw [hlen_prev]; exact hpl_le_Dcap
      have hu2_static : ∀ s < sl.prev1, u2.mem (oddStart + 2 * s) = mem0 (oddStart + 2 * s) :=
        fun s hs ↦ (hu2_out _ (fun s' hs' _ ↦ by dsimp only [sl] at hsl_rel hs; omega)).trans
          ((congrFun hu1_m _).trans (hu0_static s hs))
      have hu2_prev : ∀ j (hj : j < st.prevBoxes.length),
          (u2.mem (oddStart + 2 * (sl.prev1 + j)),
           u2.mem (oddStart + 2 * (sl.prev2 + j)),
           u2.mem (oddStart + 2 * (sl.prev3 + j))) = st.prevBoxes[j] := fun j hj ↦ by
        have e1 := (hu2_out (oddStart + 2 * (sl.prev1 + j))
          (fun s' hs' _ ↦ by dsimp only [sl] at hsl_rel ⊢; omega)).trans (congrFun hu1_m _)
        have e2 := (hu2_out (oddStart + 2 * (sl.prev2 + j))
          (fun s' hs' _ ↦ by dsimp only [sl] at hsl_rel ⊢; omega)).trans (congrFun hu1_m _)
        have e3 := (hu2_out (oddStart + 2 * (sl.prev3 + j))
          (fun s' hs' _ ↦ by dsimp only [sl] at hsl_rel ⊢; omega)).trans (congrFun hu1_m _)
        rw [e1, e2, e3]; exact hu0_prev j hj
      have hu2_out0 : ∀ a, (∀ s, sl.diagSeen ≤ s → s < sl.sortScratch → a ≠ oddStart + 2 * s) →
          u2.mem a = u0.mem a := fun a ha ↦ (hu2_out a ha).trans (congrFun hu1_m a)
      cases hdb : st.diagBox idx with
      | none =>
        have hisNew : u1.mem (oddStart + 2 * (sl.diagSeen + idx)) = 0 := by
          rw [hu1_m]; exact (hu0_diag idx hidx_lt).1.mpr hdb
        have hpost_eq : post = (st.best, Function.update st.diagBox idx (some child),
            st.activeIdxs ++ [idx], { c with actLen := c.actLen + 1 }) := by
          dsimp only [post]; rw [hhit_d, ite_eq_left rfl, ite_eq_right hleaf]; simp [idx, hdb]
        have hc1_eq : c1 = { c with actLen := c.actLen + 1 } := by dsimp [c1]; rw [hpost_eq]
        have hb1_eq : best1 = st.best := by dsimp [best1]; rw [hpost_eq]
        have hd1_eq : diag1 = Function.update st.diagBox idx (some child) := by
          dsimp [diag1]; rw [hpost_eq]
        have ha1_eq : act1 = st.activeIdxs ++ [idx] := by dsimp [act1]; rw [hpost_eq]
        have hal_if : (if u1.mem (oddStart + 2 * (sl.diagSeen + idx)) = 0 then c.actLen + 1
            else c.actLen) = c.actLen + 1 := ite_eq_left hisNew
        rw [hal_if] at hu2_dinv hu2_al
        have hbNew_eq : (u2.mem (oddStart + 2 * (sl.diagB1 + idx)),
            u2.mem (oddStart + 2 * (sl.diagB2 + idx)),
            u2.mem (oddStart + 2 * (sl.diagB3 + idx))) = child :=
          hu2_prov.elim id fun ⟨hn, _⟩ ↦ absurd hisNew hn
        have hsh_eq : u2.mem (oddStart + 2 * (sl.diagShift + idx)) = boxShift child :=
          (hu2_dinv.entry_sound idx hidx_lt hu2_seen1).2.2.2.2.trans (congrArg boxShift hbNew_eq)
        refine ⟨u2, eu2, ?_,
          by rw [hb1_eq]; exact (hu2_keep _ qd qd).trans ((hu1_r _ qd).trans hu0_best),
          by rw [hc1_eq]; exact hu2_dinv,
          by rw [hc1_eq]; intro h; exact absurd h hleaf,
          by rw [hc1_eq, ha1_eq, List.length_append, List.length_singleton, hal_eq],
          hu2_static, hu2_prev, fun j hj ↦ ?_, fun idx' hidx' ↦ ?_, hu2_out0,
          fun reg hlt _ h19 ↦ (hu2_keep reg hlt h19).trans (hu1_r reg hlt)⟩
        · rw [hc1_eq]
          exact ⟨(hu2_keep _ qd qd).trans ((hu1_r _ qd).trans hu0_ctrl.1),
            (hu2_keep _ qd qd).trans ((hu1_r _ qd).trans hu0_ctrl.2.1),
            (hu2_keep _ qd qd).trans ((hu1_r _ qd).trans hu0_ctrl.2.2.1),
            (hu2_keep _ qd qd).trans ((hu1_r _ qd).trans hu0_ctrl.2.2.2.1),
            (hu2_keep _ qd qd).trans ((hu1_r _ qd).trans hu0_ctrl.2.2.2.2.1),
            (hu2_keep _ qd qd).trans ((hu1_r _ qd).trans hu0_ctrl.2.2.2.2.2.1),
            (hu2_keep _ qd qd).trans ((hu1_r _ qd).trans hu0_ctrl.2.2.2.2.2.2.1),
            (hu2_keep _ qd qd).trans ((hu1_r _ qd).trans hu0_ctrl.2.2.2.2.2.2.2.1),
            (hu2_keep _ qd qd).trans ((hu1_r _ qd).trans hu0_ctrl.2.2.2.2.2.2.2.2.1),
            hu2_al⟩
        · simp only [ha1_eq] at hj ⊢
          by_cases hja : j < st.activeIdxs.length
          · rw [List.getElem_append_left hja, hu2_act_old j (by dsimp only [c]; omega), hu1_m]
            exact hu0_act j hja
          · have hje : j = st.activeIdxs.length := by simp at hj; omega
            subst hje
            rw [List.getElem_append_right le_rfl]; simp only [Nat.sub_self,
              List.getElem_cons_zero]
            rw [← hal_eq]; exact hu2_act_new hisNew
        · rw [hd1_eq]
          by_cases hEq : idx' = idx
          · subst hEq
            rw [Function.update_self]
            refine ⟨⟨fun h0 ↦ absurd (hu2_seen1.symm.trans h0) (by decide),
              fun h ↦ by cases h⟩, fun b hb ↦ ?_⟩
            cases hb
            exact ⟨hu2_seen1, hsh_eq, hbNew_eq⟩
          · rw [Function.update_of_ne hEq]
            have ho := hu2_other_idx idx' hidx' hEq
            rw [ho.1, ho.2.1, ho.2.2.1, ho.2.2.2.1, ho.2.2.2.2, hu1_m]
            exact hu0_diag idx' hidx'
      | some old =>
        have ⟨hseen_old, hsh_old, hb_old⟩ := (hu0_diag idx hidx_lt).2 old hdb
        have hnotNew : ¬u1.mem (oddStart + 2 * (sl.diagSeen + idx)) = 0 := by
          rw [hu1_m, hseen_old]; decide
        have hal_if : (if u1.mem (oddStart + 2 * (sl.diagSeen + idx)) = 0 then c.actLen + 1
            else c.actLen) = c.actLen := ite_eq_right hnotNew
        rw [hal_if] at hu2_dinv hu2_al
        have hold_lt : old.1 < N1 ∧ old.2.1 < N2 ∧ old.2.2 < N3 ∧
            quadDiagIdx N1 N2 N3 old = idx := by
          obtain ⟨h1, h2, h3, h4, _⟩ := hdiag_sound idx hidx_lt old hdb
          have hm_le : 2 * 2 ^ c.curD ≤ P := by
            rw [hP_eq, show 2 * 2 ^ c.curD = 2 ^ (c.curD + 1) from by rw [pow_succ']]
            exact Nat.pow_le_pow_right (by decide) (by dsimp only [c]; omega)
          exact ⟨lt_of_lt_of_le h1 (Nat.pow_le_pow_left hm_le _),
            lt_of_lt_of_le h2 (Nat.pow_le_pow_left hm_le _),
            lt_of_lt_of_le h3 (Nat.pow_le_pow_left hm_le _), h4⟩
        let bNew : Box3 := (u2.mem (oddStart + 2 * (sl.diagB1 + idx)),
          u2.mem (oddStart + 2 * (sl.diagB2 + idx)),
          u2.mem (oddStart + 2 * (sl.diagB3 + idx)))
        have hbNew_sh : u2.mem (oddStart + 2 * (sl.diagShift + idx)) = boxShift bNew :=
          (hu2_dinv.entry_sound idx hidx_lt hu2_seen1).2.2.2.2
        have hbNew_le_ch : boxShift bNew ≤ boxShift child := by
          rw [← hbNew_sh]; exact hu2_sh_le_ch
        have hbNew_le_old : boxShift bNew ≤ boxShift old := by
          rw [← hbNew_sh]; exact (hu2_sh_le_old hnotNew).trans (by rw [hu1_m, hsh_old])
        have hbNew_or : bNew = child ∨ bNew = old := by
          rcases hu2_prov with h | ⟨_, h⟩
          · exact Or.inl h
          · refine Or.inr ?_; dsimp only [bNew]; rw [h, hu1_m]; exact hb_old
        have hbNew_det : bNew = if boxShift child < boxShift old then child else old := by
          split_ifs with hlt
          · rcases hbNew_or with h | h
            · exact h
            · rw [h] at hbNew_le_ch; omega
          · rcases hbNew_or with h | h
            · rw [h] at hbNew_le_old
              have hsh_eq : boxShift child = boxShift old := by omega
              exact h.trans (box_eq_of_diagIdx_and_shift hchild_lt
                ⟨hold_lt.1, hold_lt.2.1, hold_lt.2.2.1⟩ hold_lt.2.2.2.symm hsh_eq)
            · exact h
        have hc1_eq : c1 = c := by
          dsimp [c1, post]; rw [hhit_d, ite_eq_left rfl, ite_eq_right hleaf]
          simp only [idx, hdb]; split_ifs <;> rfl
        have hb1_eq : best1 = st.best := by
          dsimp [best1, post]; rw [hhit_d, ite_eq_left rfl, ite_eq_right hleaf]
          simp only [idx, hdb]; split_ifs <;> rfl
        have ha1_eq : act1 = st.activeIdxs := by
          dsimp [act1, post]; rw [hhit_d, ite_eq_left rfl, ite_eq_right hleaf]
          simp only [idx, hdb]; split_ifs <;> rfl
        have hd1_eq : diag1 = if boxShift child < boxShift old then
            Function.update st.diagBox idx (some child) else st.diagBox := by
          dsimp [diag1, post]; rw [hhit_d, ite_eq_left rfl, ite_eq_right hleaf]
          simp only [idx, hdb]; split_ifs <;> rfl
        refine ⟨u2, eu2, ?_,
          by rw [hb1_eq]; exact (hu2_keep _ qd qd).trans ((hu1_r _ qd).trans hu0_best),
          by rw [hc1_eq]; exact hu2_dinv,
          by rw [hc1_eq]; intro h; exact absurd h hleaf,
          by rw [hc1_eq, ha1_eq]; exact hal_eq,
          hu2_static, hu2_prev, fun j hj ↦ ?_, fun idx' hidx' ↦ ?_, hu2_out0,
          fun reg hlt _ h19 ↦ (hu2_keep reg hlt h19).trans (hu1_r reg hlt)⟩
        · rw [hc1_eq]
          exact ⟨(hu2_keep _ qd qd).trans ((hu1_r _ qd).trans hu0_ctrl.1),
            (hu2_keep _ qd qd).trans ((hu1_r _ qd).trans hu0_ctrl.2.1),
            (hu2_keep _ qd qd).trans ((hu1_r _ qd).trans hu0_ctrl.2.2.1),
            (hu2_keep _ qd qd).trans ((hu1_r _ qd).trans hu0_ctrl.2.2.2.1),
            (hu2_keep _ qd qd).trans ((hu1_r _ qd).trans hu0_ctrl.2.2.2.2.1),
            (hu2_keep _ qd qd).trans ((hu1_r _ qd).trans hu0_ctrl.2.2.2.2.2.1),
            (hu2_keep _ qd qd).trans ((hu1_r _ qd).trans hu0_ctrl.2.2.2.2.2.2.1),
            (hu2_keep _ qd qd).trans ((hu1_r _ qd).trans hu0_ctrl.2.2.2.2.2.2.2.1),
            (hu2_keep _ qd qd).trans ((hu1_r _ qd).trans hu0_ctrl.2.2.2.2.2.2.2.2.1),
            hu2_al⟩
        · simp only [ha1_eq] at hj ⊢
          rw [hu2_act_old j (by dsimp only [c]; omega), hu1_m]; exact hu0_act j hj
        · rw [hd1_eq]
          by_cases hEq : idx' = idx
          · subst hEq
            split_ifs with hlt
            · rw [Function.update_self]
              refine ⟨⟨fun h0 ↦ absurd (hu2_seen1.symm.trans h0) (by decide),
                fun h ↦ by cases h⟩, fun b hb ↦ ?_⟩
              cases hb
              rw [ite_eq_left hlt] at hbNew_det
              exact ⟨hu2_seen1, hbNew_sh.trans (congrArg boxShift hbNew_det), hbNew_det⟩
            · rw [hdb]
              refine ⟨⟨fun h0 ↦ absurd (hu2_seen1.symm.trans h0) (by decide),
                fun h ↦ by cases h⟩, fun b hb ↦ ?_⟩
              cases hb
              rw [ite_eq_right hlt] at hbNew_det
              exact ⟨hu2_seen1, hbNew_sh.trans (congrArg boxShift hbNew_det), hbNew_det⟩
          · have hd_at : (if boxShift child < boxShift old then
                Function.update st.diagBox idx (some child) else st.diagBox) idx' =
                st.diagBox idx' := by split_ifs <;> simp [Function.update_of_ne hEq]
            rw [hd_at]
            have ho := hu2_other_idx idx' hidx' hEq
            rw [ho.1, ho.2.1, ho.2.2.1, ho.2.2.2.1, ho.2.2.2.2, hu1_m]
            exact hu0_diag idx' hidx'
  · have hhit_d : (Classical.propDecidable hit).decide = false := classical_decide_eq_false hhit
    have hu1_hit0 : u1.regs ⟨43 + 2 * k, lt_quadBankSize (by omega)⟩ = 0 := by
      rw [hu1_hit_mem0]; exact ite_eq_right (by rw [hhit_d]; decide)
    obtain ⟨u2, eu2, hu2_m, hu2_keep⟩ :=
      exec_quadRecordHitCode_zero (w := w) u1 ((hu1_r _ qd).trans hu0_1) hu1_hit0
    have hu2_mem0 : u2.mem = u0.mem := hu2_m.trans hu1_m
    have hpost_eq : post = (st.best, st.diagBox, st.activeIdxs, c) := by
      dsimp only [post]; rw [hhit_d]; rfl
    have hc1_eq : c1 = c := by dsimp [c1]; rw [hpost_eq]
    have hb1_eq : best1 = st.best := by dsimp [best1]; rw [hpost_eq]
    have hd1_eq : diag1 = st.diagBox := by dsimp [diag1]; rw [hpost_eq]
    have ha1_eq : act1 = st.activeIdxs := by dsimp [act1]; rw [hpost_eq]
    refine ⟨u2, eu2, ?_,
      by rw [hb1_eq]; exact (hu2_keep _ qd).trans ((hu1_r _ qd).trans hu0_best),
      by rw [hc1_eq, hu2_mem0]; exact hu0_diag_inv,
      by rw [hc1_eq]; exact hleaf0,
      by rw [hc1_eq, ha1_eq]; exact hal_eq,
      fun s hs ↦ by rw [hu2_mem0]; exact hu0_static s hs,
      fun j hj ↦ by rw [hu2_mem0]; exact hu0_prev j hj,
      fun j hj ↦ by rw [hu2_mem0]; simp only [ha1_eq] at hj ⊢; exact hu0_act j hj,
      fun idx hidx ↦ by rw [hu2_mem0, hd1_eq]; exact hu0_diag idx hidx,
      fun a _ ↦ congrFun hu2_mem0 a,
      fun reg hlt _ _ ↦ (hu2_keep reg hlt).trans (hu1_r reg hlt)⟩
    rw [hc1_eq]
    exact ⟨(hu2_keep _ qd).trans ((hu1_r _ qd).trans hu0_ctrl.1),
      (hu2_keep _ qd).trans ((hu1_r _ qd).trans hu0_ctrl.2.1),
      (hu2_keep _ qd).trans ((hu1_r _ qd).trans hu0_ctrl.2.2.1),
      (hu2_keep _ qd).trans ((hu1_r _ qd).trans hu0_ctrl.2.2.2.1),
      (hu2_keep _ qd).trans ((hu1_r _ qd).trans hu0_ctrl.2.2.2.2.1),
      (hu2_keep _ qd).trans ((hu1_r _ qd).trans hu0_ctrl.2.2.2.2.2.1),
      (hu2_keep _ qd).trans ((hu1_r _ qd).trans hu0_ctrl.2.2.2.2.2.2.1),
      (hu2_keep _ qd).trans ((hu1_r _ qd).trans hu0_ctrl.2.2.2.2.2.2.2.1),
      (hu2_keep _ qd).trans ((hu1_r _ qd).trans hu0_ctrl.2.2.2.2.2.2.2.2.1),
      (hu2_keep _ qd).trans ((hu1_r _ qd).trans hu0_ctrl.2.2.2.2.2.2.2.2.2)⟩

private lemma quadCrossEdgeInd_congr {F : ConstraintFamily} (Φ : CSPInstance F)
    (P ar as : ℕ) (har : 1 ≤ ar) (has : 1 ≤ as)
    {cR cR' vR vR' cS cS' vS vS' : ℕ → ℕ} {wT uR uS : ℕ}
    (h1 : cR uR = cR' uR) (h2 : vR uR = vR' uR)
    (h3 : cS uS = cS' uS) (h4 : vS uS = vS' uS) :
    quadCrossEdgeInd Φ P ar as har has cR vR cS vS wT uR uS =
      quadCrossEdgeInd Φ P ar as har has cR' vR' cS' vS' wT uR uS := by
  rw [quadCrossEdgeInd_eq_ite, quadCrossEdgeInd_eq_ite]
  have hiff : (vR uR = 1 ∧ vS uS = 1 ∧
      ∃ (hR : ∀ i : Fin ar, decodeBaseVec P ar (cR uR) i < Φ.n)
        (hS : ∀ j : Fin as, decodeBaseVec P as (cS uS) j < Φ.n),
        let tr := fun i ↦ ⟨decodeBaseVec P ar (cR uR) i, hR i⟩
        let ts := fun j ↦ ⟨decodeBaseVec P as (cS uS) j, hS j⟩
        tr ⟨ar - 1, by omega⟩ < ts ⟨0, by omega⟩ ∧ quadCrossWeight Φ tr ts = wT) ↔
      (vR' uR = 1 ∧ vS' uS = 1 ∧
      ∃ (hR : ∀ i : Fin ar, decodeBaseVec P ar (cR' uR) i < Φ.n)
        (hS : ∀ j : Fin as, decodeBaseVec P as (cS' uS) j < Φ.n),
        let tr := fun i ↦ ⟨decodeBaseVec P ar (cR' uR) i, hR i⟩
        let ts := fun j ↦ ⟨decodeBaseVec P as (cS' uS) j, hS j⟩
        tr ⟨ar - 1, by omega⟩ < ts ⟨0, by omega⟩ ∧ quadCrossWeight Φ tr ts = wT) := by
    rw [h1, h2, h3, h4]
  by_cases hP : vR uR = 1 ∧ vS uS = 1 ∧
      ∃ (hR : ∀ i : Fin ar, decodeBaseVec P ar (cR uR) i < Φ.n)
        (hS : ∀ j : Fin as, decodeBaseVec P as (cS uS) j < Φ.n),
        let tr := fun i ↦ ⟨decodeBaseVec P ar (cR uR) i, hR i⟩
        let ts := fun j ↦ ⟨decodeBaseVec P as (cS uS) j, hS j⟩
        tr ⟨ar - 1, by omega⟩ < ts ⟨0, by omega⟩ ∧ quadCrossWeight Φ tr ts = wT
  · rw [ite_eq_left (classical_decide_eq_true hP),
      ite_eq_left (classical_decide_eq_true (hiff.mp hP))]
  · rw [ite_eq_right (by rw [classical_decide_eq_false hP]; decide),
      ite_eq_right (by rw [classical_decide_eq_false (mt hiff.mpr hP)]; decide)]

private lemma quadCrossEdgeInd_mem_congr {F : ConstraintFamily} (Φ : CSPInstance F)
    (P oddStart ar as : ℕ) (har : 1 ≤ ar) (has : 1 ≤ as)
    {m₁ m₂ : ℕ → ℕ} {offC1 offV1 offC2 offV2 wT uR uS : ℕ}
    (h1 : m₁ (oddStart + 2 * (offC1 + uR)) = m₂ (oddStart + 2 * (offC1 + uR)))
    (h2 : m₁ (oddStart + 2 * (offV1 + uR)) = m₂ (oddStart + 2 * (offV1 + uR)))
    (h3 : m₁ (oddStart + 2 * (offC2 + uS)) = m₂ (oddStart + 2 * (offC2 + uS)))
    (h4 : m₁ (oddStart + 2 * (offV2 + uS)) = m₂ (oddStart + 2 * (offV2 + uS))) :
    quadCrossEdgeInd Φ P ar as har has
      (fun v ↦ m₁ (oddStart + 2 * (offC1 + v))) (fun v ↦ m₁ (oddStart + 2 * (offV1 + v)))
      (fun v ↦ m₁ (oddStart + 2 * (offC2 + v))) (fun v ↦ m₁ (oddStart + 2 * (offV2 + v)))
      wT uR uS =
    quadCrossEdgeInd Φ P ar as har has
      (fun v ↦ m₂ (oddStart + 2 * (offC1 + v))) (fun v ↦ m₂ (oddStart + 2 * (offV1 + v)))
      (fun v ↦ m₂ (oddStart + 2 * (offC2 + v))) (fun v ↦ m₂ (oddStart + 2 * (offV2 + v)))
      wT uR uS :=
  quadCrossEdgeInd_congr Φ P ar as har has h1 h2 h3 h4

private lemma quadBoxHasTri_congr {F : ConstraintFamily} (Φ : CSPInstance F)
    (P k oddStart : ℕ) (hk : 3 ≤ k) {m₁ m₂ : ℕ → ℕ}
    (hstat : ∀ s < (mkQuadSlots Φ.n Φ.constraints.length P k).prev1,
      m₁ (oddStart + 2 * s) = m₂ (oddStart + 2 * s))
    (child : Box3) (sNext w12 w23 w13 : ℕ)
    (hcb1 : (child.1 + 1) * sNext ^ quadA1 k ≤ P ^ quadA1 k)
    (hcb2 : (child.2.1 + 1) * sNext ^ quadA2 k ≤ P ^ quadA2 k)
    (hcb3 : (child.2.2 + 1) * sNext ^ quadA3 k ≤ P ^ quadA3 k) :
    quadBoxHasTri Φ P k oddStart hk m₁ child sNext w12 w23 w13 ↔
      quadBoxHasTri Φ P k oddStart hk m₂ child sNext w12 w23 w13 := by
  let sl := mkQuadSlots Φ.n Φ.constraints.length P k
  have hc_ag : ∀ i < sNext ^ quadA1 k, ∀ l < sNext ^ quadA2 k, ∀ j < sNext ^ quadA3 k,
      m₁ (oddStart + 2 * (sl.code1 + (child.1 * sNext ^ quadA1 k + i))) =
        m₂ (oddStart + 2 * (sl.code1 + (child.1 * sNext ^ quadA1 k + i))) ∧
      m₁ (oddStart + 2 * (sl.val1 + (child.1 * sNext ^ quadA1 k + i))) =
        m₂ (oddStart + 2 * (sl.val1 + (child.1 * sNext ^ quadA1 k + i))) ∧
      m₁ (oddStart + 2 * (sl.code2 + (child.2.1 * sNext ^ quadA2 k + l))) =
        m₂ (oddStart + 2 * (sl.code2 + (child.2.1 * sNext ^ quadA2 k + l))) ∧
      m₁ (oddStart + 2 * (sl.val2 + (child.2.1 * sNext ^ quadA2 k + l))) =
        m₂ (oddStart + 2 * (sl.val2 + (child.2.1 * sNext ^ quadA2 k + l))) ∧
      m₁ (oddStart + 2 * (sl.code3 + (child.2.2 * sNext ^ quadA3 k + j))) =
        m₂ (oddStart + 2 * (sl.code3 + (child.2.2 * sNext ^ quadA3 k + j))) ∧
      m₁ (oddStart + 2 * (sl.val3 + (child.2.2 * sNext ^ quadA3 k + j))) =
        m₂ (oddStart + 2 * (sl.val3 + (child.2.2 * sNext ^ quadA3 k + j))) := by
    intro i hi l hl j hj
    have hv1 : child.1 * sNext ^ quadA1 k + i < P ^ quadA1 k := by
      rw [Nat.add_mul, Nat.one_mul] at hcb1; omega
    have hv2 : child.2.1 * sNext ^ quadA2 k + l < P ^ quadA2 k := by
      rw [Nat.add_mul, Nat.one_mul] at hcb2; omega
    have hv3 : child.2.2 * sNext ^ quadA3 k + j < P ^ quadA3 k := by
      rw [Nat.add_mul, Nat.one_mul] at hcb3; omega
    exact ⟨hstat _ (by simp [sl]; omega),
      hstat _ (by simp [sl]; omega),
      hstat _ (by simp [sl]; omega),
      hstat _ (by simp [sl]; omega),
      hstat _ (by simp [sl]; omega),
      hstat _ (by simp [sl]; omega)⟩
  constructor <;> intro h
  · obtain ⟨i, hi, l, hl, j, hj, h12, h23, h13⟩ :=
      (quadBoxHasTri_iff Φ P k oddStart hk m₁ child sNext w12 w23 w13).mp h
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hc_ag i hi l hl j hj
    exact (quadBoxHasTri_iff Φ P k oddStart hk m₂ child sNext w12 w23 w13).mpr
      ⟨i, hi, l, hl, j, hj,
        (quadCrossEdgeInd_mem_congr Φ P oddStart _ _ _ _ e1 e2 e3 e4).symm.trans h12,
        (quadCrossEdgeInd_mem_congr Φ P oddStart _ _ _ _ e3 e4 e5 e6).symm.trans h23,
        (quadCrossEdgeInd_mem_congr Φ P oddStart _ _ _ _ e1 e2 e5 e6).symm.trans h13⟩
  · obtain ⟨i, hi, l, hl, j, hj, h12, h23, h13⟩ :=
      (quadBoxHasTri_iff Φ P k oddStart hk m₂ child sNext w12 w23 w13).mp h
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hc_ag i hi l hl j hj
    exact (quadBoxHasTri_iff Φ P k oddStart hk m₁ child sNext w12 w23 w13).mpr
      ⟨i, hi, l, hl, j, hj,
        (quadCrossEdgeInd_mem_congr Φ P oddStart _ _ _ _ e1 e2 e3 e4).trans h12,
        (quadCrossEdgeInd_mem_congr Φ P oddStart _ _ _ _ e3 e4 e5 e6).trans h23,
        (quadCrossEdgeInd_mem_congr Φ P oddStart _ _ _ _ e1 e2 e5 e6).trans h13⟩

/-- Complete one-step `postCall` transition lemma on `quadBankSize F k` registers: executes
`quadPostCall0 F k hk` on `u0` (holding `subVal = outPtr`, `oddLogBase`, `cont = 1`, and the
`prepCall` child box/dimensions) and lands in `u3` matching `quadSimStep ... st`. -/
theorem exec_quadPostCall0_step {F : ConstraintFamily} {k w D P oddStart r_mm : ℕ}
    (hk : 3 ≤ k) (har : familyMaxArity F ≤ 2) (x : CSPSetInstance F) (mem0 : ℕ → ℕ)
    (hstat0 : QuadStaticTables x.inst D P k oddStart mem0)
    (hstatic_fits0 : ∀ s < (mkQuadSlots x.inst.n x.inst.constraints.length P k).prev1,
      Fits w (mem0 (oddStart + 2 * s)))
    (st : QuadSim) (hst_inv : QuadSimInv x D P k oddStart hk mem0 st)
    (hct : st.ctrl.cont = 1)
    (u0 : Data (quadBankSize F k))
    (outPtr : ℕ)
    (hu0_static : ∀ s < (mkQuadSlots x.inst.n x.inst.constraints.length P k).prev1,
      u0.mem (oddStart + 2 * s) = mem0 (oddStart + 2 * s))
    (hu0_ctrl : QuadCtrlRegs st.ctrl u0)
    (hu0_sub : u0.regs (qR 0) = outPtr)
    (hu0_ob : u0.regs (qR 1) =
      oddStart + 2 * (mkQuadSlots x.inst.n x.inst.constraints.length P k).totalSlots)
    (hu0_best : u0.regs (qR 3) = st.best)
    (hu0_n : u0.regs (qR 4) = x.inst.n)
    (hu0_m : u0.regs (qR 5) = x.inst.constraints.length)
    (hu0_os : u0.regs (qR 6) = oddStart)
    (hu0_pe : u0.regs (qR 7) =
      brutePosCell 2 x.inst.constraints (x.inst.n + (x.inst.n + 1) * x.inst.n))
    (hu0_ns : u0.regs (qR 8) =
      bruteNegCell 2 x.inst.constraints (x.inst.n + (x.inst.n + 1) * x.inst.n) +
        quadTotalShift F k x.inst.constraints.length)
    (hu0_d : u0.regs (qR 9) = D)
    (hu0_p : u0.regs (qR 11) = P)
    (hu0_n1 : u0.regs (qR 20) = P ^ quadA1 k)
    (hu0_n2 : u0.regs (qR 21) = P ^ quadA2 k)
    (hu0_n3 : u0.regs (qR 22) = P ^ quadA3 k)
    (hu0_dc : u0.regs (qR 23) =
      P ^ quadA2 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA2 k)
    (hu0_1 : u0.regs (qR 24) = 1) (hu0_0 : u0.regs (qR 25) = 0)
    (hu0_diag_inv : QuadDiagTableInv (P ^ quadA1 k) (P ^ quadA2 k) (P ^ quadA3 k) oddStart
      (mkQuadSlots x.inst.n x.inst.constraints.length P k) st.ctrl.actLen u0.mem)
    (hu0_prev : ∀ j (hj : j < st.prevBoxes.length),
      let sl := mkQuadSlots x.inst.n x.inst.constraints.length P k
      (u0.mem (oddStart + 2 * (sl.prev1 + j)),
       u0.mem (oddStart + 2 * (sl.prev2 + j)),
       u0.mem (oddStart + 2 * (sl.prev3 + j))) = st.prevBoxes[j])
    (hu0_act : ∀ j (hj : j < st.activeIdxs.length),
      let sl := mkQuadSlots x.inst.n x.inst.constraints.length P k
      u0.mem (oddStart + 2 * (sl.active + j)) = st.activeIdxs[j])
    (hu0_diag : ∀ idx < P ^ quadA2 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA3 k +
        P ^ quadA1 k * P ^ quadA2 k,
      let sl := mkQuadSlots x.inst.n x.inst.constraints.length P k
      (u0.mem (oddStart + 2 * (sl.diagSeen + idx)) = 0 ↔ st.diagBox idx = none) ∧
      ∀ b, st.diagBox idx = some b →
        u0.mem (oddStart + 2 * (sl.diagSeen + idx)) = 1 ∧
        u0.mem (oddStart + 2 * (sl.diagShift + idx)) = boxShift b ∧
        (u0.mem (oddStart + 2 * (sl.diagB1 + idx)),
         u0.mem (oddStart + 2 * (sl.diagB2 + idx)),
         u0.mem (oddStart + 2 * (sl.diagB3 + idx))) = b)
    (hu0_ch :
      let child := quadChildBoxOf k (st.prevBoxes.getD st.ctrl.bIdx (0, 0, 0)) st.ctrl.cIdx
      let p := st.ctrl.sNext ^ quadA1 k; let r := st.ctrl.sNext ^ quadA3 k
      u0.regs (qR 35) = child.1 ∧ u0.regs (qR 36) = child.2.1 ∧
      u0.regs (qR 37) = child.2.2 ∧
      u0.regs (qR 38) = p ∧ u0.regs (qR 40) = r ∧
      (child.1 + 1) * p ≤ P ^ quadA1 k ∧
      (child.2.1 + 1) * st.ctrl.sNext ^ quadA2 k ≤ P ^ quadA2 k ∧
      (child.2.2 + 1) * r ≤ P ^ quadA3 k)
    (hprod :
      let child := quadChildBoxOf k (st.prevBoxes.getD st.ctrl.bIdx (0, 0, 0)) st.ctrl.cIdx
      let M := quadChildMat x.inst P k oddStart hk u0.mem child st.ctrl.sNext st.ctrl.w12
        st.ctrl.w23
      let p := st.ctrl.sNext ^ quadA1 k; let r := st.ctrl.sNext ^ quadA3 k
      ∀ (i : ℕ) (hi : i < p) (j : ℕ) (hj : j < r),
        u0.mem (2 * (outPtr + 3 + i * (r + 1) + j)) =
          ∑ l : Fin M.q, M.matA ⟨i, by dsimp only [M, quadChildMat]; exact Nat.lt_succ_of_lt hi⟩ l *
            M.matB l ⟨j, by dsimp only [M, quadChildMat]; exact Nat.lt_succ_of_lt hj⟩)
    (hfit_out : Fits w (2 * (outPtr + 3 + st.ctrl.sNext ^ quadA1 k *
      (st.ctrl.sNext ^ quadA3 k + 1) + st.ctrl.sNext ^ quadA3 k)))
    (hfit : Fits w (oddStart + 2 * (mkQuadSlots x.inst.n x.inst.constraints.length P k).totalSlots +
      4 * (x.inst.n + 1) ^ 2 + 16 * x.inst.constraints.length +
      2 * quadNodeShift x.inst.constraints.length (quadA1 k) +
      2 * quadNodeShift x.inst.constraints.length (quadA2 k) +
      2 * quadNodeShift x.inst.constraints.length (quadA3 k) +
      32 * k * k * F.length + 16 * k * k * x.inst.constraints.length +
      quadW12Max F k + quadW23Max F k + quadW13Max F k +
      4 * P ^ k + 3 * P + D + 2 ^ k + 100)) :
    let R := quadBankSize F k
    let sl := mkQuadSlots x.inst.n x.inst.constraints.length P k
    let oddLogBase := oddStart + 2 * sl.totalSlots
    let st' := quadSimStep x.inst D P k oddStart hk mem0 st
    let p := st.ctrl.sNext ^ quadA1 k; let r := st.ctrl.sNext ^ quadA3 k
    let C_in := 12 * k * k + 2 * k + 65
    let commitCost := quadSimCommitCost x.inst D P k oddStart hk mem0 st
    ∃ u3 : Data R,
      ExecWithin w (quadPostCall0 F k hk) u0 u3
        ((p * (r * C_in + 2 * k + 30) + 10) + 75 + (42 * commitCost + 55)) ∧
      (∀ a : ℕ, u3.mem (2 * a) = u0.mem (2 * a)) ∧
      (∀ b : ℕ, oddLogBase ≤ 2 * b + 1 → u3.mem (2 * b + 1) = u0.mem (2 * b + 1)) ∧
      u3.regs (qR 1) = oddLogBase ∧
      st'.activeIdxs.length ≤
        P ^ quadA2 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA2 k ∧
      ∀ (y_sub1 : Data (r_mm + 8 + R)),
        QuadMachineMatch x.inst D P k oddStart r_mm mem0 st'
          (u3.extend (quadStepBank F k r_mm) y_sub1) := by
  intro R sl oddLogBase st' p r C_in commitCost
  obtain ⟨ha1, ha2, ha3, hasum⟩ := quadA_pos_and_sum hk
  obtain ⟨hD2, hP_eq, hnP, hDprev⟩ := hstat0.dyadic_bounds
  have hodd : oddStart % 2 = 1 := hstat0.oddStart_odd
  let c := st.ctrl
  let N1 := P ^ quadA1 k; let N2 := P ^ quadA2 k; let N3 := P ^ quadA3 k
  let D_cap := N2 * N3 + N1 * N3 + N1 * N2
  have hP_pos : 0 < P := by rw [hP_eq]; exact Nat.two_pow_pos D
  have hDcap_pos : 0 < D_cap := by
    have : 0 < N1 * N2 := Nat.mul_pos (Nat.pow_pos hP_pos) (Nat.pow_pos hP_pos)
    dsimp [D_cap]; omega
  obtain ⟨hcurD, hsNext_eq, hpl1, hlen_prev, hbi_lt, hci_lt, hal_eq,
    hw12, hw23, hw13, hleaf0, hprev_grid, _, _, _, hact_lt, hdiag_iff, hdiag_sound, _⟩ :=
    hst_inv.active_inv hct
  have hsNext_pos : 1 ≤ c.sNext := by rw [hsNext_eq]; exact Nat.one_le_two_pow
  have hsNext_le_P : c.sNext ≤ P := by
    rw [hsNext_eq, hP_eq]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hpl_le_Dcap : c.prevLen ≤ D_cap := by
    have h1 := prevLen_le_grid_diags hst_inv hct
    have hmd : 2 ^ c.curD ≤ P := by
      rw [hP_eq]; exact Nat.pow_le_pow_right (by decide) (by dsimp only [c]; omega)
    have h23 : (2 ^ c.curD) ^ (quadA2 k + quadA3 k) ≤ N2 * N3 := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_left hmd _
    have h13 : (2 ^ c.curD) ^ (quadA1 k + quadA3 k) ≤ N1 * N3 := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_left hmd _
    have h12 : (2 ^ c.curD) ^ (quadA1 k + quadA2 k) ≤ N1 * N2 := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_left hmd _
    dsimp only [D_cap, c] at h23 h13 h12 ⊢; omega
  have hDcap_le : D_cap ≤ 3 * P ^ k := by
    have h23 : N2 * N3 ≤ P ^ k := by
      dsimp [N2, N3]; rw [← Nat.pow_add]; exact Nat.pow_le_pow_right hP_pos (by omega)
    have h13 : N1 * N3 ≤ P ^ k := by
      dsimp [N1, N3]; rw [← Nat.pow_add]; exact Nat.pow_le_pow_right hP_pos (by omega)
    have h12 : N1 * N2 ≤ P ^ k := by
      dsimp [N1, N2]; rw [← Nat.pow_add]; exact Nat.pow_le_pow_right hP_pos (by omega)
    dsimp [D_cap]; omega
  let child := quadChildBoxOf k (st.prevBoxes.getD c.bIdx (0, 0, 0)) c.cIdx
  obtain ⟨hu0_i1, hu0_i2, hu0_i3, hu0_dp, hu0_dr, hcb1, hcb2, hcb3⟩ := hu0_ch
  have hchild_lt : child.1 < N1 ∧ child.2.1 < N2 ∧ child.2.2 < N3 := by
    have hp1 : 1 ≤ p := Nat.one_le_pow _ _ hsNext_pos
    have hq1 : 1 ≤ c.sNext ^ quadA2 k := Nat.one_le_pow _ _ hsNext_pos
    have hr1 : 1 ≤ r := Nat.one_le_pow _ _ hsNext_pos
    exact ⟨lt_of_lt_of_le (Nat.lt_succ_self _) ((Nat.le_mul_of_pos_right _ hp1).trans hcb1),
      lt_of_lt_of_le (Nat.lt_succ_self _) ((Nat.le_mul_of_pos_right _ hq1).trans hcb2),
      lt_of_lt_of_le (Nat.lt_succ_self _) ((Nat.le_mul_of_pos_right _ hr1).trans hcb3)⟩
  have hu0_stat : QuadStaticTables x.inst D P k oddStart u0.mem :=
    hstat0.of_mem_agree hu0_static
  have hu0_sfit : ∀ s < sl.prev1, Fits w (u0.mem (oddStart + 2 * s)) := fun s hs ↦ by
    rw [hu0_static s hs]; exact hstatic_fits0 s hs
  -- Static-table invariance of `quadBoxHasTri` and `quadLeafScore` between `u0.mem` and `mem0`:
  have hboxTri_iff : quadBoxHasTri x.inst P k oddStart hk u0.mem child c.sNext c.w12 c.w23 c.w13 ↔
      quadBoxHasTri x.inst P k oddStart hk mem0 child c.sNext c.w12 c.w23 c.w13 :=
    quadBoxHasTri_congr x.inst P k oddStart hk hu0_static child c.sNext c.w12 c.w23 c.w13
      hcb1 hcb2 hcb3
  -- Phase 1: `quadCheckHitCode` (`u0 → u1`):
  obtain ⟨u1, eu1, hu1_m, hu1_hit, hu1_keep⟩ :=
    exec_quadCheckHitCode (w := w) hk har x.inst u0 hu0_stat hu0_sfit outPtr c.sNext
      c.w12 c.w23 c.w13 child hcb1 hcb3 hu0_sub hu0_n hu0_os hu0_p hu0_ctrl.2.2.2.2.2.1
      hu0_n1 hu0_n2 hu0_n3 hu0_1 hu0_0 hu0_i1 hu0_i3 hu0_dp hu0_dr hprod hfit_out
      (hfit.of_le (by omega))
  have hu1_r : ∀ j : Fin R, j.val < 26 → u1.regs j = u0.regs j := fun j hj ↦ hu1_keep j (Or.inl hj)
  have hu1_hit_mem0 :
      u1.regs ⟨43 + 2 * k, lt_quadBankSize (by omega)⟩ =
        if (Classical.propDecidable
          (quadBoxHasTri x.inst P k oddStart hk mem0 child c.sNext c.w12 c.w23 c.w13)).decide
        then 1 else 0 := by
    rw [hu1_hit]
    by_cases ht : quadBoxHasTri x.inst P k oddStart hk mem0 child c.sNext c.w12 c.w23 c.w13
    · have ht0 := hboxTri_iff.mpr ht
      rw [classical_decide_eq_true ht, classical_decide_eq_true ht0]
    · have ht0 : ¬quadBoxHasTri x.inst P k oddStart hk u0.mem child c.sNext c.w12 c.w23 c.w13 :=
        mt hboxTri_iff.mp ht
      rw [classical_decide_eq_false ht, classical_decide_eq_false ht0]
  -- Phase 2: `quadRecordHitCode` (`u1 → u2`):
  let hit : Prop := quadBoxHasTri x.inst P k oddStart hk mem0 child c.sNext c.w12 c.w23 c.w13
  let post : ℕ × (ℕ → Option Box3) × List ℕ × QuadCtrl :=
    if (Classical.propDecidable hit).decide then
      if c.curD + 1 = D then
        (max st.best (quadLeafScore x.inst P k oddStart mem0 child c.w12 c.w23 c.w13),
          st.diagBox, st.activeIdxs, c)
      else
        let idx := quadDiagIdx N1 N2 N3 child
        match st.diagBox idx with
        | none =>
          (st.best, Function.update st.diagBox idx (some child), st.activeIdxs ++ [idx],
            { c with actLen := c.actLen + 1 })
        | some old =>
          if boxShift child < boxShift old then
            (st.best, Function.update st.diagBox idx (some child), st.activeIdxs, c)
          else (st.best, st.diagBox, st.activeIdxs, c)
    else (st.best, st.diagBox, st.activeIdxs, c)
  let best1 := post.1; let diag1 := post.2.1; let act1 := post.2.2.1; let c1 := post.2.2.2
  obtain ⟨u2, eu2, hu2_ctrl, hu2_best, hu2_dinv, hc1_leaf0, hc1_al, hu2_static, hu2_prev, hu2_act,
    hu2_diag, hu2_out, hu2_keep⟩ :=
    exec_quadPostCall0_phase2 hk har x mem0 hstat0 st hst_inv hct u0 u1 hu0_static hu0_ctrl
      hu0_best hu0_n hu0_os hu0_pe hu0_ns hu0_d hu0_n1 hu0_n2 hu0_n3 hu0_dc hu0_1 hu0_0
      hu0_diag_inv hu0_prev hu0_act hu0_diag hu0_i1 hu0_i2 hu0_i3 hchild_lt hpl_le_Dcap
      hu1_m hu1_r ⟨hu1_keep _ (Or.inr qd), hu1_keep _ (Or.inr qd), hu1_keep _ (Or.inr qd)⟩
      hu1_hit_mem0 hfit
  have hc1_same : c1.curD = c.curD ∧ c1.sNext = c.sNext ∧ c1.w12 = c.w12 ∧ c1.w23 = c.w23 ∧
      c1.w13 = c.w13 ∧ c1.prevLen = c.prevLen ∧ c1.bIdx = c.bIdx ∧ c1.cIdx = c.cIdx ∧
      c1.cont = c.cont := by
    dsimp only [c1, post]
    split_ifs
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases st.diagBox _ with
      | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | some old => dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hc1_actLen_eq : c1.actLen = quadSimPostActLen x.inst D P k oddStart hk mem0 st := by
    dsimp only [c1, post, hit]; rw [quadSimPostActLen_eq]
    split_ifs
    · rfl
    · cases st.diagBox _ with
      | none => rfl
      | some old => dsimp only; split_ifs <;> rfl
    · rfl
  -- Phase 3: `quadAdvanceStateCode` (`u2 → u3`):
  obtain ⟨u3, eu3, hu3_ctrl, hu3_dinv, hu3_m_same, hu3_m_commit, hu3_m_reset, hu3_out, hu3_keep⟩ :=
    exec_quadAdvanceStateCode (w := w) x.inst.n x.inst.constraints.length c1 u2 hDcap_pos hu2_ctrl
      ⟨by rw [hc1_same.1]; exact hcurD, by rw [hc1_same.2.2.2.2.2.2.2.1]; exact hci_lt,
       by rw [hc1_same.2.2.2.2.2.1, hc1_same.2.2.2.2.2.2.1]; exact hbi_lt,
       by rw [hc1_same.2.2.1]; exact hw12, by rw [hc1_same.2.2.2.1]; exact hw23,
       by rw [hc1_same.2.2.2.2.1]; exact hw13⟩
      hu2_dinv hc1_leaf0
      ((hu2_keep _ qd qd qd).trans hu0_n)
      ((hu2_keep _ qd qd qd).trans hu0_os)
      ((hu2_keep _ qd qd qd).trans hu0_d)
      ((hu2_keep _ qd qd qd).trans hu0_p)
      ((hu2_keep _ qd qd qd).trans hu0_n1)
      ((hu2_keep _ qd qd qd).trans hu0_n2)
      ((hu2_keep _ qd qd qd).trans hu0_n3)
      ((hu2_keep _ qd qd qd).trans hu0_dc)
      ((hu2_keep _ qd qd qd).trans hu0_1)
      ((hu2_keep _ qd qd qd).trans hu0_0)
      (hfit.of_le (by rw [hc1_same.2.2.2.2.2.1, hc1_same.2.1]; omega))
  have hcc_eq : (if c1.cIdx + 1 = 2 ^ k ∧ c1.bIdx + 1 = c1.prevLen ∧ c1.curD + 1 < D ∧
      0 < c1.actLen then c1.actLen else 0) = commitCost := by
    dsimp only [commitCost]; rw [quadSimCommitCost_eq]
    rw [hc1_same.2.2.2.2.2.2.2.1, hc1_same.2.2.2.2.2.2.1, hc1_same.2.2.2.2.2.1, hc1_same.1,
      hc1_actLen_eq]
  rw [hcc_eq] at eu3
  have hsl_out : sl.prev1 ≤ sl.diagSeen ∧ sl.sortScratch ≤ sl.totalSlots := by
    simp only [sl, mkQuadSlots_prev1, mkQuadSlots_diagSeen, mkQuadSlots_sortScratch,
      mkQuadSlots_totalSlots]; omega
  have hu3_even : ∀ a : ℕ, u3.mem (2 * a) = u0.mem (2 * a) := fun a ↦
    (hu3_out (2 * a) (fun s _ _ ↦ by omega)).trans (hu2_out (2 * a) (fun s _ _ ↦ by omega))
  have hu3_odd_ge : ∀ b : ℕ, oddLogBase ≤ 2 * b + 1 → u3.mem (2 * b + 1) = u0.mem (2 * b + 1) :=
    fun b hb ↦
      (hu3_out (2 * b + 1) (fun s _ hs ↦ by dsimp only [sl, oddLogBase] at hsl_out hb ⊢; omega))
        |>.trans (hu2_out (2 * b + 1) (fun s _ hs ↦ by
          dsimp only [sl, oddLogBase] at hsl_out hb ⊢; omega))
  have hu3_static : ∀ s < sl.prev1, u3.mem (oddStart + 2 * s) = mem0 (oddStart + 2 * s) :=
    fun s hs ↦ (hu3_out _ (fun s' hs' _ ↦ by dsimp only [sl] at hsl_out hs ⊢; omega)).trans
      (hu2_static s hs)
  have hu3_r : ∀ reg : Fin R, reg.val < 26 →
      reg.val ≠ 2 ∧ reg.val ≠ 3 ∧ reg.val ≠ 10 ∧ (reg.val < 12 ∨ 19 < reg.val) →
      u3.regs reg = u0.regs reg := fun reg hlt hnot ↦
    (hu3_keep reg hlt (by simp; omega)).trans (hu2_keep reg hlt hnot.2.1 (by omega))
  have hu3_ob : u3.regs (qR 1) = oddLogBase := (hu3_r _ qd qd).trans hu0_ob
  have hu3_best : u3.regs (qR 3) = best1 :=
    (hu3_keep _ qd (by simp)).trans hu2_best
  -- Match `st' = quadSimStep ... st`:
  let isC : Prop := c1.cIdx + 1 = 2 ^ k ∧ c1.bIdx + 1 = c1.prevLen ∧ c1.curD + 1 < D ∧ 0 < c1.actLen
  let isR : Prop :=
    c1.cIdx + 1 = 2 ^ k ∧ c1.bIdx + 1 = c1.prevLen ∧ ¬(c1.curD + 1 < D ∧ 0 < c1.actLen)
  have hst'_eq : st' =
      if (Classical.propDecidable isC).decide then
        { ctrl := quadNextCtrl F k D P c1, best := best1,
          prevBoxes := act1.map fun idx ↦ (diag1 idx).getD (0, 0, 0),
          diagBox := fun _ ↦ none, activeIdxs := [] }
      else if (Classical.propDecidable isR).decide then
        { ctrl := quadNextCtrl F k D P c1, best := best1, prevBoxes := [(0, 0, 0)],
          diagBox := fun _ ↦ none, activeIdxs := [] }
      else
        { ctrl := quadNextCtrl F k D P c1, best := best1, prevBoxes := st.prevBoxes,
          diagBox := diag1, activeIdxs := act1 } := rfl
  have hst'_act_le : st'.activeIdxs.length ≤ D_cap := by
    rw [hst'_eq]
    split_ifs
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · rw [← hc1_al]; exact hu2_dinv.actLen_le
  have hmatch_of : ∀ (prevB : List Box3) (diagB : ℕ → Option Box3) (actI : List ℕ),
      ((quadNextCtrl F k D P c1).cont = 1 → ∀ j (hj : j < prevB.length),
        (u3.mem (oddStart + 2 * (sl.prev1 + j)),
         u3.mem (oddStart + 2 * (sl.prev2 + j)),
         u3.mem (oddStart + 2 * (sl.prev3 + j))) = prevB[j]) →
      (∀ j (hj : j < actI.length), u3.mem (oddStart + 2 * (sl.active + j)) = actI[j]) →
      (∀ idx < D_cap,
        (u3.mem (oddStart + 2 * (sl.diagSeen + idx)) = 0 ↔ diagB idx = none) ∧
        ∀ b, diagB idx = some b →
          u3.mem (oddStart + 2 * (sl.diagSeen + idx)) = 1 ∧
          u3.mem (oddStart + 2 * (sl.diagShift + idx)) = boxShift b ∧
          (u3.mem (oddStart + 2 * (sl.diagB1 + idx)),
           u3.mem (oddStart + 2 * (sl.diagB2 + idx)),
           u3.mem (oddStart + 2 * (sl.diagB3 + idx))) = b) →
      ∀ (y_sub1 : Data (r_mm + 8 + R)),
        QuadMachineMatch x.inst D P k oddStart r_mm mem0
          { ctrl := quadNextCtrl F k D P c1, best := best1,
            prevBoxes := prevB, diagBox := diagB, activeIdxs := actI }
          (u3.extend (quadStepBank F k r_mm) y_sub1) := by
    intro prevB diagB actI hprev hact hdiag y_sub1
    let z := u3.extend (quadStepBank F k r_mm) y_sub1
    have hz_comap : z.comap (quadStepBank F k r_mm) = u3 :=
      Data.comap_extend (quadStepBank_injective F k r_mm) u3 y_sub1
    have hz_mem : z.mem = u3.mem := Data.extend_mem (quadStepBank F k r_mm) u3 y_sub1
    exact ⟨by rw [hz_mem]; exact hu3_static,
      by rw [hz_comap]; exact hu3_ctrl,
      by rw [hz_comap]; exact hu3_best,
      by rw [hz_comap]; exact (hu3_r _ qd qd).trans hu0_n,
      by rw [hz_comap]; exact (hu3_r _ qd qd).trans hu0_m,
      by rw [hz_comap]; exact (hu3_r _ qd qd).trans hu0_os,
      by rw [hz_comap]; exact (hu3_r _ qd qd).trans hu0_pe,
      by rw [hz_comap]; exact (hu3_r _ qd qd).trans hu0_ns,
      by rw [hz_comap]; exact (hu3_r _ qd qd).trans hu0_d,
      by rw [hz_comap]; exact (hu3_r _ qd qd).trans hu0_p,
      by rw [hz_comap]; exact (hu3_r _ qd qd).trans hu0_n1,
      by rw [hz_comap]; exact (hu3_r _ qd qd).trans hu0_n2,
      by rw [hz_comap]; exact (hu3_r _ qd qd).trans hu0_n3,
      by rw [hz_comap]; exact (hu3_r _ qd qd).trans hu0_dc,
      by rw [hz_comap]; exact (hu3_r _ qd qd).trans hu0_1,
      by rw [hz_comap]; exact (hu3_r _ qd qd).trans hu0_0,
      by rw [hz_mem]; exact hu3_dinv,
      fun hct' j hj ↦ by rw [hz_mem]; exact hprev hct' j hj,
      fun j hj ↦ by rw [hz_mem]; exact hact j hj,
      fun idx hidx ↦ by rw [hz_mem]; exact hdiag idx hidx⟩
  refine ⟨u3, (eu1.seq (eu2.seq eu3)).mono (by dsimp only [p, r, C_in, c]; omega),
    hu3_even, hu3_odd_ge, hu3_ob, hst'_act_le, ?_⟩
  by_cases hC : isC
  · have hst'_val : st' =
        { ctrl := quadNextCtrl F k D P c1, best := best1,
          prevBoxes := act1.map fun idx ↦ (diag1 idx).getD (0, 0, 0),
          diagBox := fun _ ↦ none, activeIdxs := [] } := by
      rw [hst'_eq, ite_eq_left (classical_decide_eq_true hC)]
    rw [hst'_val]
    refine hmatch_of _ _ _ (fun _ j hj ↦ ?_) (fun _ hj ↦ by simp at hj) (fun idx hidx ↦ ?_)
    · rw [List.length_map] at hj
      simp only [List.getElem_map]
      have hcp := hu3_m_commit hC j (by rw [hc1_al]; exact hj)
      rw [hcp.1, hcp.2.1, hcp.2.2, hu2_act j hj]
      have hidx_lt : act1[j] < D_cap := by
        rw [← hu2_act j hj]; exact hu2_dinv.active_lt j (by rw [hc1_al]; exact hj)
      have hseen1 : u2.mem (oddStart + 2 * (sl.diagSeen + act1[j])) = 1 :=
        (hu2_dinv.seen_iff act1[j] hidx_lt).1.mpr ⟨j, by rw [hc1_al]; exact hj, hu2_act j hj⟩
      have hne_none : diag1 act1[j] ≠ none := fun hnone ↦ by
        have h0 := (hu2_diag act1[j] hidx_lt).1.mpr hnone
        exact absurd (hseen1.symm.trans h0) (by decide)
      rcases hopt : diag1 act1[j] with _ | b
      · exact absurd hopt hne_none
      · simp only [Option.getD_some]
        exact ((hu2_diag act1[j] hidx_lt).2 b hopt).2.2
    · have hal0 : (quadNextCtrl F k D P c1).actLen = 0 := by
        rw [quadNextCtrl_eq]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨hC.2.2.1, hC.2.2.2⟩]
      rw [hal0] at hu3_dinv
      have h0 : u3.mem (oddStart + 2 * (sl.diagSeen + idx)) = 0 := by
        have hle := (hu3_dinv.seen_iff idx hidx).2
        have hne1 : u3.mem (oddStart + 2 * (sl.diagSeen + idx)) ≠ 1 := fun h1 ↦ by
          obtain ⟨_, hj, _⟩ := (hu3_dinv.seen_iff idx hidx).1.mp h1; omega
        dsimp only [sl] at hne1 ⊢; omega
      exact ⟨⟨fun _ ↦ rfl, fun _ ↦ h0⟩, fun _ hb ↦ by cases hb⟩
  · by_cases hR : isR
    · have hst'_val : st' =
          { ctrl := quadNextCtrl F k D P c1, best := best1, prevBoxes := [(0, 0, 0)],
            diagBox := fun _ ↦ none, activeIdxs := [] } := by
        rw [hst'_eq, ite_eq_right (by rw [classical_decide_eq_false hC]; decide),
          ite_eq_left (classical_decide_eq_true hR)]
      rw [hst'_val]
      refine hmatch_of _ _ _ (fun hct' j hj ↦ ?_) (fun _ hj ↦ by simp at hj) (fun idx hidx ↦ ?_)
      · rw [List.length_singleton] at hj
        have hj0 : j = 0 := by omega
        subst hj0
        have hr0 := hu3_m_reset hR hct'
        simp only [add_zero, List.getElem_cons_zero]
        exact Prod.ext hr0.1 (Prod.ext hr0.2.1 hr0.2.2)
      · have hal0 : (quadNextCtrl F k D P c1).actLen = 0 := by
          rw [quadNextCtrl_eq]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hR.2.2]
          split_ifs
          · rfl
          · rfl
          · rfl
          · dsimp only
            by_cases hcd : c1.curD + 1 < D
            · have : ¬0 < c1.actLen := fun h ↦ hR.2.2 ⟨hcd, h⟩; omega
            · exact hc1_leaf0 (by rw [hc1_same.1] at hcd ⊢; dsimp only [c] at hcd ⊢; omega)
        rw [hal0] at hu3_dinv
        have h0 : u3.mem (oddStart + 2 * (sl.diagSeen + idx)) = 0 := by
          have hle := (hu3_dinv.seen_iff idx hidx).2
          have hne1 : u3.mem (oddStart + 2 * (sl.diagSeen + idx)) ≠ 1 := fun h1 ↦ by
            obtain ⟨_, hj, _⟩ := (hu3_dinv.seen_iff idx hidx).1.mp h1; omega
          dsimp only [sl] at hne1 ⊢; omega
        exact ⟨⟨fun _ ↦ rfl, fun _ ↦ h0⟩, fun _ hb ↦ by cases hb⟩
    · have hst'_val : st' =
          { ctrl := quadNextCtrl F k D P c1, best := best1, prevBoxes := st.prevBoxes,
            diagBox := diag1, activeIdxs := act1 } := by
        rw [hst'_eq, ite_eq_right (by rw [classical_decide_eq_false hC]; decide),
          ite_eq_right (by rw [classical_decide_eq_false hR]; decide)]
      rw [hst'_val]
      have hms := hu3_m_same hC hR
      exact hmatch_of _ _ _ (fun _ j hj ↦ by rw [hms]; exact hu2_prev j hj)
        (fun j hj ↦ by rw [hms]; exact hu2_act j hj)
        (fun idx hidx ↦ by rw [hms]; exact hu2_diag idx hidx)


end Papers.arxiv_2505_17314

end
