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

public import Papers.arxiv_2505_17314.CSPAlgQuadInit

import CslibFrontier.Computability.WordRAM.CountingLoop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Child Matrix, Tuple Loader, and Child-Box Decoder for Theorem 4.3(2)

Provides the first half of the `prepCall` machinery on `quadBankSize F k` registers under standard
Lean axioms:

1. Pure cross-edge indicator `quadCrossEdgeInd` and sentinel-padded rectangular matrix
   multiplication instance `quadChildMat` (`quadChildMat_prod_lt`, `quadChildMat_prod_sentinel`,
   `init_mem_encodeRectMatMul`).
2. Shared sorted-part tuple loader `quadLoadTupleCode` (`exec_quadLoadTupleCode`).
3. Active parent-box and child-index decoder `quadDecodeChildBoxCode`
   (`exec_quadDecodeChildBoxCode`).
-/

public section

namespace Papers.arxiv_2505_17314

open Cslib Cslib.WordRAM Finset PaperLib PaperLib.BooleanFunction

private lemma finR_ne {R : ℕ} {a b : Fin R}
    (h : a.val ≠ b.val := by (try dsimp +zetaDelta only [qR]); decide) : a ≠ b :=
  fun e ↦ h (congrArg Fin.val e)

private lemma qd {p : Prop}
    (h : p := by (try dsimp +zetaDelta only [qR]); decide) : p := h

private lemma exec_bin_p {R w : ℕ} (op : BinOp) (d a b : Fin R) (x : Data R) (v : ℕ)
    (hv : op.eval (x.regs a) (x.regs b) = v) (hf : Fits w v) :
    ExecWithin w (.op (.bin op d a b)) x (x.set d v) 1 := by
  have hf' : Fits w (op.eval (x.regs a) (x.regs b)) := by rw [hv]; exact hf
  simpa only [hv] using (ExecWithin.bin hf' : ExecWithin w (.op (.bin op d a b)) x _ 1)

private lemma exec_copy_p {R w : ℕ} (d a : Fin R) (x : Data R) (v : ℕ)
    (hv : x.regs a = v) :
    ExecWithin (B := .standard) w (.op (.copy d a)) x (x.set d v) 1 := by
  simpa only [hv] using (ExecWithin.copy : ExecWithin (B := .standard) w (.op (.copy d a)) x _ 1)

/-! ### 1. Pure Cross-Edge Indicator and Sentinel-Padded Child Matrix `quadChildMat` -/

/-- `{0, 1}` cross-edge indicator between sorted-part vertices `vR` and `vS` for target shifted
cross weight `wTarget`. -/
@[expose] noncomputable def quadCrossEdgeInd {F : ConstraintFamily} (Φ : CSPInstance F)
    (P ar as : ℕ) (har1 : 1 ≤ ar) (has1 : 1 ≤ as)
    (codeR valR codeS valS : ℕ → ℕ) (wTarget vR vS : ℕ) : ℕ :=
  let ok : Prop :=
    valR vR = 1 ∧ valS vS = 1 ∧
    ∃ (hR : ∀ i : Fin ar, decodeBaseVec P ar (codeR vR) i < Φ.n)
      (hS : ∀ j : Fin as, decodeBaseVec P as (codeS vS) j < Φ.n),
      let tr (i : Fin ar) : Fin Φ.n := ⟨decodeBaseVec P ar (codeR vR) i, hR i⟩
      let ts (j : Fin as) : Fin Φ.n := ⟨decodeBaseVec P as (codeS vS) j, hS j⟩
      tr ⟨ar - 1, by omega⟩ < ts ⟨0, by omega⟩ ∧
      quadCrossWeight Φ tr ts = wTarget
  if (Classical.propDecidable ok).decide then 1 else 0

/-- `quadCrossEdgeInd` is always `≤ 1`. -/
theorem quadCrossEdgeInd_le_one {F : ConstraintFamily} (Φ : CSPInstance F)
    (P ar as : ℕ) (har1 : 1 ≤ ar) (has1 : 1 ≤ as)
    (codeR valR codeS valS : ℕ → ℕ) (wTarget vR vS : ℕ) :
    quadCrossEdgeInd Φ P ar as har1 has1 codeR valR codeS valS wTarget vR vS ≤ 1 := by
  dsimp only [quadCrossEdgeInd]
  split_ifs <;> decide

/-- `quadCrossEdgeInd` equals `1` if the ordered-endpoint cross-weight condition holds and `0`
otherwise. -/
theorem quadCrossEdgeInd_eq_ite {F : ConstraintFamily} (Φ : CSPInstance F)
    (P ar as : ℕ) (har1 : 1 ≤ ar) (has1 : 1 ≤ as)
    (codeR valR codeS valS : ℕ → ℕ) (wTarget vR vS : ℕ) :
    let ok : Prop :=
      valR vR = 1 ∧ valS vS = 1 ∧
      ∃ (hR : ∀ i : Fin ar, decodeBaseVec P ar (codeR vR) i < Φ.n)
        (hS : ∀ j : Fin as, decodeBaseVec P as (codeS vS) j < Φ.n),
        let tr (i : Fin ar) : Fin Φ.n := ⟨decodeBaseVec P ar (codeR vR) i, hR i⟩
        let ts (j : Fin as) : Fin Φ.n := ⟨decodeBaseVec P as (codeS vS) j, hS j⟩
        tr ⟨ar - 1, by omega⟩ < ts ⟨0, by omega⟩ ∧ quadCrossWeight Φ tr ts = wTarget
    quadCrossEdgeInd Φ P ar as har1 has1 codeR valR codeS valS wTarget vR vS =
      if (Classical.propDecidable ok).decide then 1 else 0 := rfl

/-- Odd-memory slot offset of `ordCode` for part `part : Fin 3`. -/
@[expose] def quadPartCodeSlot (sl : QuadSlots) : Fin 3 → ℕ
  | ⟨0, _⟩ => sl.code1
  | ⟨1, _⟩ => sl.code2
  | ⟨2, _⟩ => sl.code3

/-- Values of `quadPartCodeSlot` on parts `0`, `1`, `2`. -/
@[simp] theorem quadPartCodeSlot_zero (sl : QuadSlots) : quadPartCodeSlot sl 0 = sl.code1 := rfl
/-- Value of `quadPartCodeSlot` on part `1`. -/
@[simp] theorem quadPartCodeSlot_one (sl : QuadSlots) : quadPartCodeSlot sl 1 = sl.code2 := rfl
/-- Value of `quadPartCodeSlot` on part `2`. -/
@[simp] theorem quadPartCodeSlot_two (sl : QuadSlots) : quadPartCodeSlot sl 2 = sl.code3 := rfl

/-- Odd-memory slot offset of `ordValid` for part `part : Fin 3`. -/
@[expose] def quadPartValSlot (sl : QuadSlots) : Fin 3 → ℕ
  | ⟨0, _⟩ => sl.val1
  | ⟨1, _⟩ => sl.val2
  | ⟨2, _⟩ => sl.val3

/-- Value of `quadPartValSlot` on part `0`. -/
@[simp] theorem quadPartValSlot_zero (sl : QuadSlots) : quadPartValSlot sl 0 = sl.val1 := rfl
/-- Value of `quadPartValSlot` on part `1`. -/
@[simp] theorem quadPartValSlot_one (sl : QuadSlots) : quadPartValSlot sl 1 = sl.val2 := rfl
/-- Value of `quadPartValSlot` on part `2`. -/
@[simp] theorem quadPartValSlot_two (sl : QuadSlots) : quadPartValSlot sl 2 = sl.val3 := rfl

/-- Odd-memory slot offset of `ordNW` for part `part : Fin 3`. -/
@[expose] def quadPartNWSlot (sl : QuadSlots) : Fin 3 → ℕ
  | ⟨0, _⟩ => sl.nw1
  | ⟨1, _⟩ => sl.nw2
  | ⟨2, _⟩ => sl.nw3

/-- Exponent `a_{part}` for part `part : Fin 3`. -/
@[expose] def quadPartArity (k : ℕ) : Fin 3 → ℕ
  | ⟨0, _⟩ => quadA1 k
  | ⟨1, _⟩ => quadA2 k
  | ⟨2, _⟩ => quadA3 k

/-- Value of `quadPartArity` on part `0`. -/
@[simp] theorem quadPartArity_zero (k : ℕ) : quadPartArity k 0 = quadA1 k := rfl
/-- Value of `quadPartArity` on part `1`. -/
@[simp] theorem quadPartArity_one (k : ℕ) : quadPartArity k 1 = quadA2 k := rfl
/-- Value of `quadPartArity` on part `2`. -/
@[simp] theorem quadPartArity_two (k : ℕ) : quadPartArity k 2 = quadA3 k := rfl

/-- Sentinel-padded `(p + 1) × (q + 1) × (r + 1)` Boolean rectangular matrix multiplication
instance for child box `box = (I1, I2, I3)` at scale `sNext` and target cross weights `(w12, w23)`.
-/
@[expose, simps p q r] noncomputable def quadChildMat {F : ConstraintFamily} (Φ : CSPInstance F)
    (P k oddStart : ℕ) (hk : 3 ≤ k) (mem : ℕ → ℕ)
    (box : Box3) (sNext w12 w23 : ℕ) : RectMatMulInstance :=
  let sl := mkQuadSlots Φ.n Φ.constraints.length P k
  let a1 := quadA1 k; let a2 := quadA2 k; let a3 := quadA3 k
  let p := sNext ^ a1; let q := sNext ^ a2; let r := sNext ^ a3
  let ha := quadA_pos_and_sum hk
  let c1 (v : ℕ) := mem (oddStart + 2 * (sl.code1 + v))
  let v1 (v : ℕ) := mem (oddStart + 2 * (sl.val1 + v))
  let c2 (v : ℕ) := mem (oddStart + 2 * (sl.code2 + v))
  let v2 (v : ℕ) := mem (oddStart + 2 * (sl.val2 + v))
  let c3 (v : ℕ) := mem (oddStart + 2 * (sl.code3 + v))
  let v3 (v : ℕ) := mem (oddStart + 2 * (sl.val3 + v))
  { p := p + 1
    q := q + 1
    r := r + 1
    matA := fun i l ↦
      if i.val < p ∧ l.val < q then
        quadCrossEdgeInd Φ P a1 a2 ha.1 ha.2.1 c1 v1 c2 v2 w12 (box.1 * p + i.val)
          (box.2.1 * q + l.val)
      else if i.val = p ∧ l.val = q then 1 else 0
    matB := fun l j ↦
      if l.val < q ∧ j.val < r then
        quadCrossEdgeInd Φ P a2 a3 ha.2.1 ha.2.2.1 c2 v2 c3 v3 w23 (box.2.1 * q + l.val)
          (box.2.2 * r + j.val)
      else if l.val = q ∧ j.val = r then 1 else 0
    matA_le_one := fun i l ↦ by
      split_ifs
      · exact quadCrossEdgeInd_le_one Φ P a1 a2 ha.1 ha.2.1 c1 v1 c2 v2 w12 _ _
      · exact le_rfl
      · exact Nat.zero_le 1
    matB_le_one := fun l j ↦ by
      split_ifs
      · exact quadCrossEdgeInd_le_one Φ P a2 a3 ha.2.1 ha.2.2.1 c2 v2 c3 v3 w23 _ _
      · exact le_rfl
      · exact Nat.zero_le 1 }

/-- Explicit matrix constructor formula for `quadChildMat`. -/
theorem quadChildMat_eq {F : ConstraintFamily} (Φ : CSPInstance F)
    (P k oddStart : ℕ) (hk : 3 ≤ k) (mem : ℕ → ℕ)
    (box : Box3) (sNext w12 w23 : ℕ) :
    quadChildMat Φ P k oddStart hk mem box sNext w12 w23 =
      let sl := mkQuadSlots Φ.n Φ.constraints.length P k
      let a1 := quadA1 k; let a2 := quadA2 k; let a3 := quadA3 k
      let p := sNext ^ a1; let q := sNext ^ a2; let r := sNext ^ a3
      let ha := quadA_pos_and_sum hk
      let c1 (v : ℕ) := mem (oddStart + 2 * (sl.code1 + v))
      let v1 (v : ℕ) := mem (oddStart + 2 * (sl.val1 + v))
      let c2 (v : ℕ) := mem (oddStart + 2 * (sl.code2 + v))
      let v2 (v : ℕ) := mem (oddStart + 2 * (sl.val2 + v))
      let c3 (v : ℕ) := mem (oddStart + 2 * (sl.code3 + v))
      let v3 (v : ℕ) := mem (oddStart + 2 * (sl.val3 + v))
      { p := p + 1, q := q + 1, r := r + 1
        matA := fun i l ↦
          if i.val < p ∧ l.val < q then
            quadCrossEdgeInd Φ P a1 a2 ha.1 ha.2.1 c1 v1 c2 v2 w12 (box.1 * p + i.val)
              (box.2.1 * q + l.val)
          else if i.val = p ∧ l.val = q then 1 else 0
        matB := fun l j ↦
          if l.val < q ∧ j.val < r then
            quadCrossEdgeInd Φ P a2 a3 ha.2.1 ha.2.2.1 c2 v2 c3 v3 w23 (box.2.1 * q + l.val)
              (box.2.2 * r + j.val)
          else if l.val = q ∧ j.val = r then 1 else 0
        matA_le_one := fun i l ↦ by
          split_ifs
          · exact quadCrossEdgeInd_le_one Φ P a1 a2 ha.1 ha.2.1 c1 v1 c2 v2 w12 _ _
          · exact le_rfl
          · exact Nat.zero_le 1
        matB_le_one := fun l j ↦ by
          split_ifs
          · exact quadCrossEdgeInd_le_one Φ P a2 a3 ha.2.1 ha.2.2.1 c2 v2 c3 v3 w23 _ _
          · exact le_rfl
          · exact Nat.zero_le 1 } := rfl

/-- For interior coordinates `i < sNext ^ a1` and `j < sNext ^ a3`, the `(i, j)` product entry of
`quadChildMat` equals the number of intermediate vertices `l < sNext ^ a2` forming both a `w12`
cross-edge with `box.1 * p + i` and a `w23` cross-edge with `box.2.2 * r + j`. -/
theorem quadChildMat_prod_lt {F : ConstraintFamily} (Φ : CSPInstance F)
    (P k oddStart : ℕ) (hk : 3 ≤ k) (mem : ℕ → ℕ) (box : Box3) (sNext w12 w23 : ℕ)
    {i j : ℕ} (hi : i < sNext ^ quadA1 k) (hj : j < sNext ^ quadA3 k) :
    let M := quadChildMat Φ P k oddStart hk mem box sNext w12 w23
    let sl := mkQuadSlots Φ.n Φ.constraints.length P k
    let p := sNext ^ quadA1 k; let q := sNext ^ quadA2 k; let r := sNext ^ quadA3 k
    let ha := quadA_pos_and_sum hk
    let c1 (v : ℕ) := mem (oddStart + 2 * (sl.code1 + v))
    let v1 (v : ℕ) := mem (oddStart + 2 * (sl.val1 + v))
    let c2 (v : ℕ) := mem (oddStart + 2 * (sl.code2 + v))
    let v2 (v : ℕ) := mem (oddStart + 2 * (sl.val2 + v))
    let c3 (v : ℕ) := mem (oddStart + 2 * (sl.code3 + v))
    let v3 (v : ℕ) := mem (oddStart + 2 * (sl.val3 + v))
    (∑ l : Fin M.q, M.matA ⟨i, by dsimp [M, quadChildMat]; omega⟩ l *
        M.matB l ⟨j, by dsimp [M, quadChildMat]; omega⟩) =
      ∑ l : Fin q,
        quadCrossEdgeInd Φ P (quadA1 k) (quadA2 k) ha.1 ha.2.1 c1 v1 c2 v2 w12
          (box.1 * p + i) (box.2.1 * q + l.val) *
        quadCrossEdgeInd Φ P (quadA2 k) (quadA3 k) ha.2.1 ha.2.2.1 c2 v2 c3 v3 w23
          (box.2.1 * q + l.val) (box.2.2 * r + j) := by
  extract_lets M sl p q r ha c1 v1 c2 v2 c3 v3
  change (∑ l : Fin (q + 1), M.matA ⟨i, by dsimp [M, quadChildMat]; omega⟩ l *
      M.matB l ⟨j, by dsimp [M, quadChildMat]; omega⟩) = _
  rw [Fin.sum_univ_castSucc]
  have hlast : M.matA ⟨i, by dsimp [M, quadChildMat]; omega⟩ (Fin.last q) *
      M.matB (Fin.last q) ⟨j, by dsimp [M, quadChildMat]; omega⟩ = 0 := by
    simp [M, quadChildMat, q, ne_of_lt hi]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hl : l.val < q := l.isLt
  simp only [M, quadChildMat, p, q, r, Fin.val_castSucc, hi, hj, hl, and_self, ↓reduceIte,
    sl, c1, v1, c2, v2, c3, v3]

/-- Sentinel product identity: the bottom-right `(p, r)` product entry of `quadChildMat` is
unconditionally `1`. -/
theorem quadChildMat_prod_sentinel {F : ConstraintFamily} (Φ : CSPInstance F)
    (P k oddStart : ℕ) (hk : 3 ≤ k) (mem : ℕ → ℕ) (box : Box3) (sNext w12 w23 : ℕ) :
    let M := quadChildMat Φ P k oddStart hk mem box sNext w12 w23
    let p := sNext ^ quadA1 k; let r := sNext ^ quadA3 k
    (∑ l : Fin M.q, M.matA ⟨p, by dsimp [M, quadChildMat]; omega⟩ l *
        M.matB l ⟨r, by dsimp [M, quadChildMat]; omega⟩) = 1 := by
  extract_lets M p r
  let q := sNext ^ quadA2 k
  change (∑ l : Fin (q + 1), M.matA ⟨p, by dsimp [M, quadChildMat]; omega⟩ l *
      M.matB l ⟨r, by dsimp [M, quadChildMat]; omega⟩) = 1
  rw [Fin.sum_univ_castSucc]
  have hzero : ∑ l : Fin q, M.matA ⟨p, by dsimp [M, quadChildMat]; omega⟩ l.castSucc *
      M.matB l.castSucc ⟨r, by dsimp [M, quadChildMat]; omega⟩ = 0 := by
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp [M, quadChildMat, p, q, r, ne_of_lt l.isLt]
  have hlast : M.matA ⟨p, by dsimp [M, quadChildMat]; omega⟩ (Fin.last q) *
      M.matB (Fin.last q) ⟨r, by dsimp [M, quadChildMat]; omega⟩ = 1 := by
    simp [M, quadChildMat, p, q, r]
  rw [hzero, zero_add, hlast]

private lemma getElem?_flatMap_finRange' {p q : ℕ} (f : Fin p → Fin q → ℕ) (i : Fin p)
    (l : Fin q) :
    ((List.finRange p).flatMap fun i' ↦ (List.finRange q).map fun l' ↦ f i' l')[i.val * q +
      l.val]? =
      some (f i l) := by
  have hsplit : List.finRange p =
      (List.finRange p).take i.val ++ i :: (List.finRange p).drop (i.val + 1) := by
    have hi_get : (List.finRange p)[i.val]'(by simp) = i := by simp
    conv_lhs => rw [← List.take_append_drop i.val (List.finRange p)]
    rw [List.drop_eq_getElem_cons (by simp), hi_get]
  have htake : (((List.finRange p).take i.val).flatMap fun i' ↦
      (List.finRange q).map fun l' ↦ f i' l').length = i.val * q := by
    rw [List.length_flatMap]; simp
  rw [hsplit, List.flatMap_append, List.flatMap_cons,
    List.getElem?_append_right (by rw [htake]; omega), htake, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simp), List.getElem?_map, List.getElem?_eq_getElem (by simp)]
  simp

/-- Exact cell-by-cell characterization of `(Data.init (encodeRectMatMul M) : Data R0).mem a`. -/
theorem init_mem_encodeRectMatMul {R0 : ℕ} (M : RectMatMulInstance) (a : ℕ) :
    (Data.init (encodeRectMatMul M) : Data R0).mem a =
      if a = 0 then 3 + M.p * M.q + M.q * M.r
      else if a = 1 then M.p
      else if a = 2 then M.q
      else if a = 3 then M.r
      else if hA : 4 ≤ a ∧ a < 4 + M.p * M.q then
        if hq : 0 < M.q then
          M.matA ⟨(a - 4) / M.q, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩
            ⟨(a - 4) % M.q, Nat.mod_lt _ hq⟩
        else 0
      else if hB : 4 + M.p * M.q ≤ a ∧ a < 4 + M.p * M.q + M.q * M.r then
        if hr : 0 < M.r then
          M.matB ⟨(a - (4 + M.p * M.q)) / M.r,
            Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm M.r M.q]; omega)⟩
            ⟨(a - (4 + M.p * M.q)) % M.r, Nat.mod_lt _ hr⟩
        else 0
      else 0 := by
  cases a with
  | zero =>
    simp [Data.init_mem_zero, length_encodeRectMatMul]
  | succ a' =>
    rw [Data.init_mem_succ, List.getD_eq_getElem?_getD]
    have hA_len : ((List.finRange M.p).flatMap fun i ↦
        (List.finRange M.q).map fun l ↦ M.matA i l).length = M.p * M.q := by
      rw [List.length_flatMap]; simp
    have hB_len : ((List.finRange M.q).flatMap fun l ↦
        (List.finRange M.r).map fun j ↦ M.matB l j).length = M.q * M.r := by
      rw [List.length_flatMap]; simp
    match a' with
    | 0 => simp [encodeRectMatMul_eq]
    | 1 => simp [encodeRectMatMul_eq]
    | 2 => simp [encodeRectMatMul_eq]
    | idx + 3 =>
      simp only [show idx + 3 + 1 ≠ 0 from by omega, show idx + 3 + 1 ≠ 1 from by omega,
        show idx + 3 + 1 ≠ 2 from by omega, show idx + 3 + 1 ≠ 3 from by omega, ↓reduceIte]
      have hget : (encodeRectMatMul M)[idx + 3]? =
          (((List.finRange M.p).flatMap fun i ↦
              (List.finRange M.q).map fun l ↦ M.matA i l) ++
           ((List.finRange M.q).flatMap fun l ↦
              (List.finRange M.r).map fun j ↦ M.matB l j))[idx]? := by
        simp [encodeRectMatMul_eq]
      rw [hget]
      by_cases hA : idx < M.p * M.q
      · have hA' : 4 ≤ idx + 3 + 1 ∧ idx + 3 + 1 < 4 + M.p * M.q := by omega
        have hq : 0 < M.q := by by_contra hq0; simp [Nat.eq_zero_of_not_pos hq0] at hA
        rw [dite_eq_left hA', dite_eq_left hq, List.getElem?_append_left (by rw [hA_len]; exact hA)]
        have hi_lt : idx / M.q < M.p := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hA)
        have hl_lt : idx % M.q < M.q := Nat.mod_lt idx hq
        have hdm : (idx / M.q) * M.q + idx % M.q = idx := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod idx M.q
        have hspec := getElem?_flatMap_finRange' M.matA ⟨idx / M.q, hi_lt⟩ ⟨idx % M.q, hl_lt⟩
        simp only [hdm] at hspec
        rw [hspec, Option.getD_some]
        have hsub : idx + 3 + 1 - 4 = idx := by omega
        simp [hsub]
      · have hnA : ¬(4 ≤ idx + 3 + 1 ∧ idx + 3 + 1 < 4 + M.p * M.q) := by omega
        rw [dite_eq_right hnA]
        by_cases hB : idx < M.p * M.q + M.q * M.r
        · have hB' : 4 + M.p * M.q ≤ idx + 3 + 1 ∧ idx + 3 + 1 < 4 + M.p * M.q + M.q * M.r := by
            omega
          have hr : 0 < M.r := by by_contra hr0; simp [Nat.eq_zero_of_not_pos hr0] at hB; omega
          rw [dite_eq_left hB', dite_eq_left hr,
            List.getElem?_append_right (by rw [hA_len]; omega), hA_len]
          let jIdx := idx - M.p * M.q
          have hj_lt : jIdx < M.q * M.r := by omega
          have hl_lt : jIdx / M.r < M.q := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hj_lt)
          have hk_lt : jIdx % M.r < M.r := Nat.mod_lt jIdx hr
          have hdm : (jIdx / M.r) * M.r + jIdx % M.r = jIdx := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod jIdx M.r
          have hspec := getElem?_flatMap_finRange' M.matB ⟨jIdx / M.r, hl_lt⟩ ⟨jIdx % M.r, hk_lt⟩
          simp only [hdm] at hspec
          rw [show idx - M.p * M.q = jIdx from rfl, hspec, Option.getD_some]
          have hsub : idx + 3 + 1 - (4 + M.p * M.q) = jIdx := by omega
          simp [hsub]
        · have hnB : ¬(4 + M.p * M.q ≤ idx + 3 + 1 ∧
              idx + 3 + 1 < 4 + M.p * M.q + M.q * M.r) := by omega
          rw [dite_eq_right hnB,
            List.getElem?_eq_none (by rw [List.length_append, hA_len, hB_len]; omega),
            Option.getD_none]

/-! ### 2. Shared Tuple Loader `quadLoadTupleCode` -/

/-- Loads `(ordValid[v], decodeBaseVec P a (ordCode[v]))` for sorted part `part : Fin 3` at vertex
index `v = regs 28` into `(rValDst, 43 + dstOff .. 43 + dstOff + a - 1)`, preserving all memory,
registers `0..25`, `28`, `35..42`, `43 + 2 * k`, and the opposite tuple slice. -/
def quadLoadTupleCode (F : ConstraintFamily) (k a : ℕ) (part : Fin 3)
    (dstOff : ℕ) (hdst : dstOff + a ≤ 2 * k) (rValDst : Fin (quadBankSize F k)) :
    Code .standard (quadBankSize F k) :=
  let R := quadBankSize F k
  let rN : Fin R := (qR 4)
  let rOddStart : Fin R := (qR 6)
  let rP : Fin R := (qR 11)
  let rN1 : Fin R := (qR 20)
  let rN2 : Fin R := (qR 21)
  let rN3 : Fin R := (qR 22)
  let rOne : Fin R := (qR 24)
  let rVIdx : Fin R := (qR 28)
  let rCBase : Fin R := (qR 29)
  let rNPart : Fin R := (qR 30)
  let rSlot : Fin R := (qR 31)
  let rRem : Fin R := (qR 32)
  let rTmp : Fin R := (qR 34)
  let tReg (i : Fin a) : Fin R :=
    ⟨43 + dstOff + i.val, lt_quadBankSize (by omega)⟩
  let setBase : Code .standard R :=
    match part with
    | ⟨0, _⟩ => .op (.copy rNPart rN1)
    | ⟨1, _⟩ =>
      .seq (.op (.const rNPart 3)) <|
      .seq (.op (.bin .mul rNPart rNPart rN1)) <|
      .seq (.op (.bin .add rCBase rCBase rNPart)) <|
      .op (.copy rNPart rN2)
    | ⟨2, _⟩ =>
      .seq (.op (.const rNPart 3)) <|
      .seq (.op (.bin .add rSlot rN1 rN2)) <|
      .seq (.op (.bin .mul rNPart rNPart rSlot)) <|
      .seq (.op (.bin .add rCBase rCBase rNPart)) <|
      .op (.copy rNPart rN3)
  .seq (.op (.bin .add rCBase rN rOne)) <|
  .seq (.op (.bin .mul rCBase rCBase rCBase)) <|
  .seq (.op (.bin .add rCBase rCBase rCBase)) <|
  .seq setBase <|
  .seq (.op (.bin .add rSlot rCBase rVIdx)) <|
  .seq (oddReadCode rRem rOddStart rSlot rTmp) <|
  .seq (.op (.bin .add rSlot rSlot rNPart)) <|
  .seq (oddReadCode rValDst rOddStart rSlot rTmp) <|
  padDecodeCode rRem rP tReg

/-- Execution certificate for `quadLoadTupleCode`. -/
theorem exec_quadLoadTupleCode {F : ConstraintFamily} {k a w D P oddStart : ℕ}
    (part : Fin 3) (dstOff : ℕ) (hdst : dstOff + a ≤ 2 * k)
    (rValDst : Fin (quadBankSize F k)) (hvd : rValDst.val = 26 ∨ rValDst.val = 27)
    (Φ : CSPInstance F) (x : Data (quadBankSize F k))
    (hstat : QuadStaticTables Φ D P k oddStart x.mem)
    (hr_n : x.regs (qR 4) = Φ.n)
    (hr_os : x.regs (qR 6) = oddStart)
    (hr_p : x.regs (qR 11) = P)
    (hr_n1 : x.regs (qR 20) = P ^ quadA1 k)
    (hr_n2 : x.regs (qR 21) = P ^ quadA2 k)
    (hr_n3 : x.regs (qR 22) = P ^ quadA3 k)
    (hr_1 : x.regs (qR 24) = 1)
    (hv_lt : x.regs (qR 28) < P ^ quadPartArity k part)
    (hcode_fit : Fits w (x.mem (oddStart + 2 *
      (quadPartCodeSlot (mkQuadSlots Φ.n Φ.constraints.length P k) part +
        x.regs (qR 28)))))
    (hfit : Fits w (oddStart + 2 * (mkQuadSlots Φ.n Φ.constraints.length P k).totalSlots + P +
      20)) :
    let R := quadBankSize F k
    let sl := mkQuadSlots Φ.n Φ.constraints.length P k
    let v := x.regs (qR 28)
    let codeVal := x.mem (oddStart + 2 * (quadPartCodeSlot sl part + v))
    let validVal := x.mem (oddStart + 2 * (quadPartValSlot sl part + v))
    ∃ y : Data R,
      ExecWithin w (quadLoadTupleCode F k a part dstOff hdst rValDst) x y (2 * a + 20) ∧
      y.mem = x.mem ∧
      y.regs rValDst = validVal ∧
      (∀ i : Fin a, y.regs ⟨43 + dstOff + i.val, lt_quadBankSize (by omega)⟩ =
        decodeBaseVec P a codeVal i) ∧
      ∀ reg : Fin R, reg ≠ rValDst →
        reg.val ∉ ({29, 30, 31, 32, 34} : Finset ℕ) →
        (∀ i : Fin a, reg.val ≠ 43 + dstOff + i.val) →
        y.regs reg = x.regs reg := by
  intro R sl v codeVal validVal
  have hP_pos : 0 < P := by rw [hstat.dyadic_bounds.2.1]; exact Nat.two_pow_pos D
  let n := Φ.n; let m := Φ.constraints.length
  let N1 := P ^ quadA1 k; let N2 := P ^ quadA2 k; let N3 := P ^ quadA3 k
  let cSz := (n + 1) ^ 2
  have hprev1_le : sl.prev1 ≤ sl.totalSlots := by
    simp only [sl, mkQuadSlots_prev1, mkQuadSlots_totalSlots]; omega
  have hprev1_eq : sl.prev1 = 2 * cSz + 3 * N1 + 3 * N2 + 3 * N3 := by
    simp only [sl, mkQuadSlots_prev1, cSz, N1, N2, N3, n]
  have hb : ∀ u ≤ oddStart + 2 * sl.totalSlots + P + 20, Fits w u := fun _ hu ↦ hfit.of_le hu
  let rN : Fin R := (qR 4); let rOddStart : Fin R := (qR 6)
  let rP : Fin R := (qR 11); let rN1 : Fin R := (qR 20)
  let rN2 : Fin R := (qR 21); let rN3 : Fin R := (qR 22)
  let rOne : Fin R := (qR 24); let rVIdx : Fin R := (qR 28)
  let rCBase : Fin R := (qR 29); let rNPart : Fin R := (qR 30)
  let rSlot : Fin R := (qR 31); let rRem : Fin R := (qR 32)
  let rTmp : Fin R := (qR 34)
  let tReg (i : Fin a) : Fin R :=
    ⟨43 + dstOff + i.val, lt_quadBankSize (by omega)⟩
  let s1 := x.set rCBase (n + 1); let s2 := s1.set rCBase cSz; let s3 := s2.set rCBase (2 * cSz)
  have e1 : ExecWithin w (.op (.bin .add rCBase rN rOne)) x s1 1 :=
    exec_bin_p .add rCBase rN rOne x (n + 1) (by rw [BinOp.eval, hr_n, hr_1])
      (hb _ (by have : n + 1 ≤ cSz := by dsimp [cSz]; clear * -; nlinarith
                omega))
  have e2 : ExecWithin w (.op (.bin .mul rCBase rCBase rCBase)) s1 s2 1 :=
    exec_bin_p .mul rCBase rCBase rCBase s1 cSz (by simp [s1, BinOp.eval, cSz, sq])
      (hb _ (by omega))
  have e3 : ExecWithin w (.op (.bin .add rCBase rCBase rCBase)) s2 s3 1 :=
    exec_bin_p .add rCBase rCBase rCBase s2 (2 * cSz) (by simp [s2, BinOp.eval]; omega)
      (hb _ (by omega))
  have hsetBase : ∃ s4 : Data R,
      ExecWithin w
        (match part with
         | ⟨0, _⟩ => .op (.copy rNPart rN1)
         | ⟨1, _⟩ =>
           .seq (.op (.const rNPart 3)) <| .seq (.op (.bin .mul rNPart rNPart rN1)) <|
           .seq (.op (.bin .add rCBase rCBase rNPart)) <| .op (.copy rNPart rN2)
         | ⟨2, _⟩ =>
           .seq (.op (.const rNPart 3)) <| .seq (.op (.bin .add rSlot rN1 rN2)) <|
           .seq (.op (.bin .mul rNPart rNPart rSlot)) <|
           .seq (.op (.bin .add rCBase rCBase rNPart)) <| .op (.copy rNPart rN3)) s3 s4 5 ∧
      s4.mem = x.mem ∧
      s4.regs rCBase = quadPartCodeSlot sl part ∧
      s4.regs rNPart = P ^ quadPartArity k part ∧
      ∀ reg : Fin R, reg.val ∉ ({29, 30, 31} : Finset ℕ) → s4.regs reg = x.regs reg := by
    have hs3_f : ∀ reg : Fin R, reg ≠ rCBase → s3.regs reg = x.regs reg := fun reg hne ↦ by
      simp [s3, s2, s1, Function.update_of_ne hne]
    rcases part with ⟨pv, hpv⟩
    match pv, hpv with
    | 0, _ =>
      let s4 := s3.set rNPart N1
      have ec : ExecWithin (B := .standard) w (.op (.copy rNPart rN1)) s3 s4 1 :=
        exec_copy_p rNPart rN1 s3 N1 ((hs3_f rN1 (finR_ne)).trans hr_n1)
      refine ⟨s4, ec.mono (by decide), rfl,
        by simp [s4, s3, rCBase, rNPart, Fin.ext_iff, sl, cSz, n],
        by simp [s4, N1, quadPartArity],
        fun reg hnot ↦ ?_⟩
      have h30 : reg ≠ rNPart := fun e ↦ hnot (by rw [e]; exact qd)
      have h29 : reg ≠ rCBase := fun e ↦ hnot (by rw [e]; exact qd)
      simp [s4, Function.update_of_ne h30, hs3_f reg h29]
    | 1, _ =>
      let u1 := s3.set rNPart 3; let u2 := u1.set rNPart (3 * N1)
      let u3 := u2.set rCBase (2 * cSz + 3 * N1); let s4 := u3.set rNPart N2
      have eu1 : ExecWithin (B := .standard) w (.op (.const rNPart 3)) s3 u1 1 :=
        ExecWithin.const (hb 3 (by omega))
      have eu2 : ExecWithin w (.op (.bin .mul rNPart rNPart rN1)) u1 u2 1 :=
        exec_bin_p .mul rNPart rNPart rN1 u1 (3 * N1)
          (by simp [u1, rNPart, rN1, Fin.ext_iff, hs3_f rN1 (finR_ne), hr_n1,
                BinOp.eval, N1])
          (hb _ (by omega))
      have eu3 : ExecWithin w (.op (.bin .add rCBase rCBase rNPart)) u2 u3 1 :=
        exec_bin_p .add rCBase rCBase rNPart u2 (2 * cSz + 3 * N1)
          (by simp [u2, u1, s3, rCBase, rNPart, Fin.ext_iff, BinOp.eval])
          (hb _ (by omega))
      have eu4 : ExecWithin (B := .standard) w (.op (.copy rNPart rN2)) u3 s4 1 :=
        exec_copy_p rNPart rN2 u3 N2
          (by simp [u3, u2, u1, rN2, rCBase, rNPart, Fin.ext_iff, hs3_f rN2 (finR_ne), hr_n2, N2])
      refine ⟨s4, (eu1.seq (eu2.seq (eu3.seq eu4))).mono (by decide), rfl,
        by simp [s4, u3, rCBase, rNPart, Fin.ext_iff, sl, cSz, n, N1],
        by simp [s4, N2, quadPartArity],
        fun reg hnot ↦ ?_⟩
      have h30 : reg ≠ rNPart := fun e ↦ hnot (by rw [e]; exact qd)
      have h29 : reg ≠ rCBase := fun e ↦ hnot (by rw [e]; exact qd)
      simp [s4, u3, u2, u1, Function.update_of_ne h30, Function.update_of_ne h29, hs3_f reg h29]
    | 2, _ =>
      let u1 := s3.set rNPart 3; let u2 := u1.set rSlot (N1 + N2)
      let u3 := u2.set rNPart (3 * (N1 + N2))
      let u4 := u3.set rCBase (2 * cSz + 3 * (N1 + N2)); let s4 := u4.set rNPart N3
      have eu1 : ExecWithin (B := .standard) w (.op (.const rNPart 3)) s3 u1 1 :=
        ExecWithin.const (hb 3 (by omega))
      have eu2 : ExecWithin w (.op (.bin .add rSlot rN1 rN2)) u1 u2 1 :=
        exec_bin_p .add rSlot rN1 rN2 u1 (N1 + N2)
          (by simp [u1, rNPart, rN1, rN2, Fin.ext_iff, hs3_f rN1 (finR_ne),
                hs3_f rN2 (finR_ne), hr_n1, hr_n2, BinOp.eval, N1, N2])
          (hb _ (by omega))
      have eu3 : ExecWithin w (.op (.bin .mul rNPart rNPart rSlot)) u2 u3 1 :=
        exec_bin_p .mul rNPart rNPart rSlot u2 (3 * (N1 + N2))
          (by simp [u2, u1, rNPart, rSlot, Fin.ext_iff, BinOp.eval])
          (hb _ (by omega))
      have eu4 : ExecWithin w (.op (.bin .add rCBase rCBase rNPart)) u3 u4 1 :=
        exec_bin_p .add rCBase rCBase rNPart u3 (2 * cSz + 3 * (N1 + N2))
          (by simp [u3, u2, u1, s3, rCBase, rNPart, rSlot, Fin.ext_iff, BinOp.eval])
          (hb _ (by omega))
      have eu5 : ExecWithin (B := .standard) w (.op (.copy rNPart rN3)) u4 s4 1 :=
        exec_copy_p rNPart rN3 u4 N3
          (by simp [u4, u3, u2, u1, rN3, rCBase, rNPart, rSlot, Fin.ext_iff,
                hs3_f rN3 (finR_ne), hr_n3, N3])
      refine ⟨s4, (eu1.seq (eu2.seq (eu3.seq (eu4.seq eu5)))).mono (by decide), rfl,
        by simp [s4, u4, rCBase, rNPart, Fin.ext_iff, sl, cSz, n, N1, N2]; ring,
        by simp [s4, N3, quadPartArity],
        fun reg hnot ↦ ?_⟩
      have h30 : reg ≠ rNPart := fun e ↦ hnot (by rw [e]; exact qd)
      have h29 : reg ≠ rCBase := fun e ↦ hnot (by rw [e]; exact qd)
      have h31 : reg ≠ rSlot := fun e ↦ hnot (by rw [e]; exact qd)
      simp [s4, u4, u3, u2, u1, Function.update_of_ne h30, Function.update_of_ne h29,
        Function.update_of_ne h31, hs3_f reg h29]
    | _ + 3, h => omega
  obtain ⟨s4, es4, hs4_m, hs4_cb, hs4_np, hs4_f⟩ := hsetBase
  have hval_slot : quadPartCodeSlot sl part + P ^ quadPartArity k part =
    quadPartValSlot sl part := by
    rcases part with ⟨pv, hpv⟩
    match pv, hpv with
    | 0, _ => simp [sl]
    | 1, _ => simp [sl]
    | 2, _ => simp [sl]
    | _ + 3, h => omega
  have hslot_le : quadPartValSlot sl part + v ≤ sl.totalSlots := by
    have hv_lt' : v < P ^ quadPartArity k part := hv_lt
    rcases part with ⟨pv, hpv⟩
    match pv, hpv with
    | 0, _ => simp [sl] at hv_lt' ⊢; omega
    | 1, _ => simp [sl] at hv_lt' ⊢; omega
    | 2, _ => simp [sl] at hv_lt' ⊢; omega
    | _ + 3, h => omega
  let s5 := s4.set rSlot (quadPartCodeSlot sl part + v)
  have e5 : ExecWithin w (.op (.bin .add rSlot rCBase rVIdx)) s4 s5 1 :=
    exec_bin_p .add rSlot rCBase rVIdx s4 (quadPartCodeSlot sl part + v)
      (by rw [BinOp.eval, hs4_cb, hs4_f rVIdx qd])
      (hb _ (by omega))
  have hs5_os : s5.regs rOddStart = oddStart := by
    simp only [s5, Data.set_regs, Function.update_of_ne (finR_ne : rOddStart ≠ rSlot)]
    exact (hs4_f rOddStart qd).trans hr_os
  obtain ⟨s6, es6, hs6_m, hs6_rem, hs6_f⟩ :=
    exec_oddReadCode (w := w) rRem rOddStart rSlot rTmp (finR_ne) s5
      (hb _ (by rw [hs5_os]; simp [s5]; omega))
  have hs6_rem_eq : s6.regs rRem = codeVal := by
    rw [hs6_rem, hs5_os]; simp [s5, hs4_m, codeVal]
  let s7 := s6.set rSlot (quadPartValSlot sl part + v)
  have e7 : ExecWithin w (.op (.bin .add rSlot rSlot rNPart)) s6 s7 1 :=
    exec_bin_p .add rSlot rSlot rNPart s6 (quadPartValSlot sl part + v)
      (by rw [BinOp.eval, hs6_f rSlot (finR_ne) (finR_ne),
            hs6_f rNPart (finR_ne) (finR_ne)]
          simp [s5, Function.update_of_ne (finR_ne : rNPart ≠ rSlot), hs4_np]; omega)
      (hb _ (by omega))
  have hs7_os : s7.regs rOddStart = oddStart := by
    simp [s7, Function.update_of_ne (finR_ne : rOddStart ≠ rSlot),
      hs6_f rOddStart (finR_ne) (finR_ne), hs5_os]
  obtain ⟨s8, es8, hs8_m, hs8_val, hs8_f⟩ :=
    exec_oddReadCode (w := w) rValDst rOddStart rSlot rTmp (finR_ne) s7
      (hb _ (by rw [hs7_os]; simp [s7]; omega))
  have hs8_val_eq : s8.regs rValDst = validVal := by
    rw [hs8_val, hs7_os]; simp [s7, hs6_m, s5, hs4_m, validVal]
  have hvd_ne32 : rRem ≠ rValDst := finR_ne (by dsimp [rRem]; omega)
  have hvd_ne11 : rP ≠ rValDst := finR_ne (by dsimp [rP]; omega)
  have hs8_rem : s8.regs rRem = codeVal := by
    rw [hs8_f rRem hvd_ne32 (finR_ne)]
    simp [s7, Function.update_of_ne (finR_ne : rRem ≠ rSlot), hs6_rem_eq]
  have hs8_p : s8.regs rP = P := by
    rw [hs8_f rP hvd_ne11 (finR_ne)]
    simp only [s7, Data.set_regs, Function.update_of_ne (finR_ne : rP ≠ rSlot)]
    rw [hs6_f rP (finR_ne) (finR_ne)]
    simp only [s5, Data.set_regs, Function.update_of_ne (finR_ne : rP ≠ rSlot)]
    exact (hs4_f rP qd).trans hr_p
  obtain ⟨y, ey, hy_m, hy_t, hy_f⟩ :=
    exec_padDecodeCode (w := w) rRem rP (finR_ne) tReg
      (fun i j h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp [tReg] at this; omega))
      (fun i ↦ finR_ne (by dsimp [rRem, tReg]; omega))
      (fun i ↦ finR_ne (by dsimp [rP, tReg]; omega)) s8
      (by rw [hs8_p]; exact hP_pos)
      (by rw [hs8_rem]; exact hcode_fit)
      (by rw [hs8_p]; exact hb P (by omega))
  have eAll := e1.seq (e2.seq (e3.seq (es4.seq (e5.seq (es6.seq (e7.seq (es8.seq ey)))))))
  refine ⟨y, eAll.mono (by omega), hy_m.trans (hs8_m.trans (hs6_m.trans hs4_m)),
    (hy_f rValDst hvd_ne32.symm fun i ↦ finR_ne (by dsimp [tReg]; omega)).trans hs8_val_eq,
    fun i ↦ by rw [hy_t i, hs8_p, hs8_rem],
    fun reg hne_vd hnot5 hnot_t ↦ ?_⟩
  have hne32 : reg ≠ rRem := fun e ↦ hnot5 (by rw [e]; exact qd)
  have hne34 : reg ≠ rTmp := fun e ↦ hnot5 (by rw [e]; exact qd)
  have hne31 : reg ≠ rSlot := fun e ↦ hnot5 (by rw [e]; exact qd)
  have hne29 : reg.val ∉ ({29, 30, 31} : Finset ℕ) := fun hm ↦
    hnot5 (by simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; omega)
  rw [hy_f reg hne32 fun i ↦ finR_ne (hnot_t i), hs8_f reg hne_vd hne34]
  simp [s7, Function.update_of_ne hne31, hs6_f reg hne32 hne34, s5, hs4_f reg hne29]

/-! ### 3. Child-Box Decoder `quadDecodeChildBoxCode` -/

/-- Decodes active parent box `prev[bIdx]` and child index `cIdx < 2^k` into child coordinates
`r35=I1, r36=I2, r37=I3` and box dimensions `r38=sNext^{a1}, r39=sNext^{a2}, r40=sNext^{a3}`,
preserving all memory and persistent registers `0..25`. -/
def quadDecodeChildBoxCode (F : ConstraintFamily) (k : ℕ) :
    Code .standard (quadBankSize F k) :=
  let R := quadBankSize F k
  let a1 := quadA1 k; let a2 := quadA2 k; let a3 := quadA3 k
  let rOddStart : Fin R := (qR 6)
  let rSNext : Fin R := (qR 12)
  let rBIdx : Fin R := (qR 17)
  let rCIdx : Fin R := (qR 18)
  let rDCap : Fin R := (qR 23)
  let rBase : Fin R := (qR 27)
  let rSlot : Fin R := (qR 28)
  let rC1 : Fin R := (qR 29)
  let rRem : Fin R := (qR 30)
  let rC2 : Fin R := (qR 31)
  let rC3 : Fin R := (qR 32)
  let rPow : Fin R := (qR 33)
  let rTmp : Fin R := (qR 34)
  let rI1 : Fin R := (qR 35)
  let rI2 : Fin R := (qR 36)
  let rI3 : Fin R := (qR 37)
  let rDimP : Fin R := (qR 38)
  let rDimQ : Fin R := (qR 39)
  let rDimR : Fin R := (qR 40)
  .seq (quadSetBaseScrCode F k) <|
  .seq (.op (.bin .add rSlot rBase rBIdx)) <|
  .seq (oddReadCode rI1 rOddStart rSlot rTmp) <|
  .seq (.op (.bin .add rSlot rSlot rDCap)) <|
  .seq (oddReadCode rI2 rOddStart rSlot rTmp) <|
  .seq (.op (.bin .add rSlot rSlot rDCap)) <|
  .seq (oddReadCode rI3 rOddStart rSlot rTmp) <|
  .seq (.op (.const rPow (2 ^ a1))) <|
  .seq (.op (.bin .mod rC1 rCIdx rPow)) <|
  .seq (.op (.bin .div rRem rCIdx rPow)) <|
  .seq (.op (.bin .mul rI1 rI1 rPow)) <|
  .seq (.op (.bin .add rI1 rI1 rC1)) <|
  .seq (.op (.const rPow (2 ^ a2))) <|
  .seq (.op (.bin .mod rC2 rRem rPow)) <|
  .seq (.op (.bin .div rC3 rRem rPow)) <|
  .seq (.op (.bin .mul rI2 rI2 rPow)) <|
  .seq (.op (.bin .add rI2 rI2 rC2)) <|
  .seq (.op (.const rPow (2 ^ a3))) <|
  .seq (.op (.bin .mul rI3 rI3 rPow)) <|
  .seq (.op (.bin .add rI3 rI3 rC3)) <|
  .seq (powRegCode rDimP rSNext a1) <|
  .seq (powRegCode rDimQ rSNext a2) <|
  powRegCode rDimR rSNext a3

/-- Pure child-box coordinate decoding `(p1, p2, p3)` and `cIdx < 2^k` into `(I1, I2, I3)`. -/
@[expose] def quadChildBoxOf (k : ℕ) (parent : Box3) (cIdx : ℕ) : Box3 :=
  let a1 := quadA1 k; let a2 := quadA2 k; let a3 := quadA3 k
  let c1 := cIdx % 2 ^ a1
  let rem := cIdx / 2 ^ a1
  let c2 := rem % 2 ^ a2
  let c3 := rem / 2 ^ a2
  (2 ^ a1 * parent.1 + c1, 2 ^ a2 * parent.2.1 + c2, 2 ^ a3 * parent.2.2 + c3)

/-- Explicit coordinate formula for `quadChildBoxOf`. -/
theorem quadChildBoxOf_eq (k : ℕ) (parent : Box3) (cIdx : ℕ) :
    quadChildBoxOf k parent cIdx =
      (2 ^ quadA1 k * parent.1 + cIdx % 2 ^ quadA1 k,
       2 ^ quadA2 k * parent.2.1 + (cIdx / 2 ^ quadA1 k) % 2 ^ quadA2 k,
       2 ^ quadA3 k * parent.2.2 + (cIdx / 2 ^ quadA1 k) / 2 ^ quadA2 k) := rfl

/-- Execution certificate for `quadDecodeChildBoxCode`. -/
theorem exec_quadDecodeChildBoxCode {F : ConstraintFamily} {k w D P oddStart : ℕ}
    (hk : 3 ≤ k) (Φ : CSPInstance F) (x : Data (quadBankSize F k))
    (sNext bIdx cIdx : ℕ) (parent : Box3)
    (hP_eq : P = 2 ^ D) (hsNext : 1 ≤ sNext) (hsNext_le : 2 * sNext ≤ P)
    (hbIdx_lt : bIdx < P ^ quadA2 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA3 k +
      P ^ quadA1 k * P ^ quadA2 k)
    (hcIdx_lt : cIdx < 2 ^ k)
    (hp_bd : (parent.1 + 1) * (2 * sNext) ^ quadA1 k ≤ P ^ quadA1 k ∧
      (parent.2.1 + 1) * (2 * sNext) ^ quadA2 k ≤ P ^ quadA2 k ∧
      (parent.2.2 + 1) * (2 * sNext) ^ quadA3 k ≤ P ^ quadA3 k)
    (hr_n : x.regs (qR 4) = Φ.n)
    (hr_os : x.regs (qR 6) = oddStart)
    (hr_sn : x.regs (qR 12) = sNext)
    (hr_bi : x.regs (qR 17) = bIdx)
    (hr_ci : x.regs (qR 18) = cIdx)
    (hr_n1 : x.regs (qR 20) = P ^ quadA1 k)
    (hr_n2 : x.regs (qR 21) = P ^ quadA2 k)
    (hr_n3 : x.regs (qR 22) = P ^ quadA3 k)
    (hr_dc : x.regs (qR 23) =
      P ^ quadA2 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA3 k + P ^ quadA1 k * P ^ quadA2 k)
    (hr_1 : x.regs (qR 24) = 1)
    (hprev1 : x.mem (oddStart + 2 * ((mkQuadSlots Φ.n Φ.constraints.length P k).prev1 + bIdx)) =
      parent.1)
    (hprev2 : x.mem (oddStart + 2 * ((mkQuadSlots Φ.n Φ.constraints.length P k).prev2 + bIdx)) =
      parent.2.1)
    (hprev3 : x.mem (oddStart + 2 * ((mkQuadSlots Φ.n Φ.constraints.length P k).prev3 + bIdx)) =
      parent.2.2)
    (hfit : Fits w (oddStart + 2 * (mkQuadSlots Φ.n Φ.constraints.length P k).totalSlots +
      2 ^ k + P ^ k + 40)) :
    let R := quadBankSize F k
    let child := quadChildBoxOf k parent cIdx
    ∃ y : Data R,
      ExecWithin w (quadDecodeChildBoxCode F k) x y (k + 45) ∧
      y.mem = x.mem ∧
      y.regs (qR 35) = child.1 ∧
      y.regs (qR 36) = child.2.1 ∧
      y.regs (qR 37) = child.2.2 ∧
      y.regs (qR 38) = sNext ^ quadA1 k ∧
      y.regs (qR 39) = sNext ^ quadA2 k ∧
      y.regs (qR 40) = sNext ^ quadA3 k ∧
      (child.1 + 1) * sNext ^ quadA1 k ≤ P ^ quadA1 k ∧
      (child.2.1 + 1) * sNext ^ quadA2 k ≤ P ^ quadA2 k ∧
      (child.2.2 + 1) * sNext ^ quadA3 k ≤ P ^ quadA3 k ∧
      ∀ reg : Fin R, reg.val < 26 → y.regs reg = x.regs reg := by
  intro R child
  let sl := mkQuadSlots Φ.n Φ.constraints.length P k
  let a1 := quadA1 k; let a2 := quadA2 k; let a3 := quadA3 k
  obtain ⟨ha1, ha2, ha3, hasum⟩ := quadA_pos_and_sum hk
  let D_cap := P ^ a2 * P ^ a3 + P ^ a1 * P ^ a3 + P ^ a1 * P ^ a2
  have hP_pos : 0 < P := by rw [hP_eq]; exact Nat.two_pow_pos D
  have hPa_le : ∀ e ≤ k, P ^ e ≤ P ^ k := fun e he ↦ Nat.pow_le_pow_right hP_pos he
  have h2a_le : ∀ e ≤ k, 2 ^ e ≤ 2 ^ k := fun e he ↦ Nat.pow_le_pow_right (by decide) he
  have hsn_le_P : sNext ≤ P := by omega
  have hsn_pow : ∀ e ≤ k, sNext ^ e ≤ P ^ e := fun e _ ↦ Nat.pow_le_pow_left hsn_le_P e
  let c1 := cIdx % 2 ^ a1; let rem := cIdx / 2 ^ a1
  let c2 := rem % 2 ^ a2; let c3 := rem / 2 ^ a2
  have hc1_lt : c1 < 2 ^ a1 := Nat.mod_lt _ (Nat.two_pow_pos a1)
  have hc2_lt : c2 < 2 ^ a2 := Nat.mod_lt _ (Nat.two_pow_pos a2)
  have hc3_lt : c3 < 2 ^ a3 := by
    have hpow : 2 ^ k = 2 ^ a3 * (2 ^ a2 * 2 ^ a1) := by
      rw [← Nat.pow_add, ← Nat.pow_add, show a3 + (a2 + a1) = k from by omega]
    have hrem_lt : rem < 2 ^ a3 * 2 ^ a2 :=
      Nat.div_lt_of_lt_mul
        (by have h : 2 ^ a1 * (2 ^ a3 * 2 ^ a2) = 2 ^ k := by rw [hpow]; ring
            rwa [h])
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hrem_lt)
  have hchild_bd :
      (child.1 + 1) * sNext ^ a1 ≤ P ^ a1 ∧
      (child.2.1 + 1) * sNext ^ a2 ≤ P ^ a2 ∧
      (child.2.2 + 1) * sNext ^ a3 ≤ P ^ a3 := by
    have hstep : ∀ a par c, c < 2 ^ a → (par + 1) * (2 * sNext) ^ a ≤ P ^ a →
        (2 ^ a * par + c + 1) * sNext ^ a ≤ P ^ a := fun a par c hc hpb ↦ by
      have h1 : 2 ^ a * par + c + 1 ≤ 2 ^ a * (par + 1) := by rw [Nat.mul_succ]; omega
      calc (2 ^ a * par + c + 1) * sNext ^ a
          ≤ (2 ^ a * (par + 1)) * sNext ^ a := Nat.mul_le_mul_right _ h1
        _ = (par + 1) * (2 ^ a * sNext ^ a) := by ring
        _ = (par + 1) * (2 * sNext) ^ a := by rw [Nat.mul_pow]
        _ ≤ P ^ a := hpb
    exact ⟨hstep a1 parent.1 c1 hc1_lt hp_bd.1,
      hstep a2 parent.2.1 c2 hc2_lt hp_bd.2.1,
      hstep a3 parent.2.2 c3 hc3_lt hp_bd.2.2⟩
  have hI_le : child.1 ≤ P ^ a1 ∧ child.2.1 ≤ P ^ a2 ∧ child.2.2 ≤ P ^ a3 := by
    have hs1 : 1 ≤ sNext ^ a1 := Nat.one_le_pow _ _ hsNext
    have hs2 : 1 ≤ sNext ^ a2 := Nat.one_le_pow _ _ hsNext
    have hs3 : 1 ≤ sNext ^ a3 := Nat.one_le_pow _ _ hsNext
    exact ⟨by have h := hchild_bd.1; clear * - h hs1; nlinarith,
      by have h := hchild_bd.2.1; clear * - h hs2; nlinarith,
      by have h := hchild_bd.2.2; clear * - h hs3; nlinarith⟩
  have hprev2_eq : sl.prev2 = sl.prev1 + D_cap := by
    simp only [sl, mkQuadSlots_prev2, mkQuadSlots_prev1, D_cap, a1, a2, a3]
  have hprev3_eq : sl.prev3 = sl.prev1 + D_cap + D_cap := by
    simp only [sl, mkQuadSlots_prev3, mkQuadSlots_prev1, D_cap, a1, a2, a3]; ring
  have hslot_le : sl.prev1 + D_cap + D_cap + bIdx ≤ sl.totalSlots := by
    simp [sl, D_cap, a1, a2, a3] at hbIdx_lt ⊢; omega
  have hb : ∀ u ≤ oddStart + 2 * sl.totalSlots + 2 ^ k + P ^ k + 40, Fits w u :=
    fun _ hu ↦ hfit.of_le hu
  let rOddStart : Fin R := (qR 6); let rSNext : Fin R := (qR 12)
  let rBIdx : Fin R := (qR 17); let rCIdx : Fin R := (qR 18)
  let rDCap : Fin R := (qR 23); let rBase : Fin R := (qR 27)
  let rSlot : Fin R := (qR 28); let rC1 : Fin R := (qR 29)
  let rRem : Fin R := (qR 30); let rC2 : Fin R := (qR 31)
  let rC3 : Fin R := (qR 32); let rPow : Fin R := (qR 33)
  let rTmp : Fin R := (qR 34); let rI1 : Fin R := (qR 35)
  let rI2 : Fin R := (qR 36); let rI3 : Fin R := (qR 37)
  let rDimP : Fin R := (qR 38); let rDimQ : Fin R := (qR 39)
  let rDimR : Fin R := (qR 40)
  obtain ⟨u0, eu0, hu0_m, hu0_base, _, _, hu0_f⟩ :=
    exec_quadSetBaseScrCode (w := w) Φ.n Φ.constraints.length P x hr_n hr_n1 hr_n2 hr_n3 hr_dc hr_1
      (hb _ (by dsimp only [sl]; omega))
  have hu0_os : u0.regs rOddStart = oddStart := (hu0_f rOddStart qd).trans hr_os
  have hu0_dc : u0.regs rDCap = D_cap := (hu0_f rDCap qd).trans hr_dc
  let u1 := u0.set rSlot (sl.prev1 + bIdx)
  have eu1 : ExecWithin w (.op (.bin .add rSlot rBase rBIdx)) u0 u1 1 :=
    exec_bin_p .add rSlot rBase rBIdx u0 (sl.prev1 + bIdx)
      (by rw [BinOp.eval, hu0_base, hu0_f rBIdx qd, hr_bi])
      (hb _ (by omega))
  have hu1_os : u1.regs rOddStart = oddStart := by
    simp only [u1, Data.set_regs, Function.update_of_ne (finR_ne : rOddStart ≠ rSlot)]; exact hu0_os
  obtain ⟨u2, eu2, hu2_m, hu2_i1, hu2_f⟩ :=
    exec_oddReadCode (w := w) rI1 rOddStart rSlot rTmp (finR_ne) u1
      (hb _ (by rw [hu1_os]; simp [u1]; omega))
  have hu2_i1_eq : u2.regs rI1 = parent.1 := by
    rw [hu2_i1, hu1_os]; simp only [u1, Data.set_mem, Data.set_regs, Function.update_self, hu0_m]
    exact hprev1
  have hu2_os : u2.regs rOddStart = oddStart := (hu2_f rOddStart (finR_ne) (finR_ne)).trans hu1_os
  have hu2_dc : u2.regs rDCap = D_cap := by
    rw [hu2_f rDCap (finR_ne) (finR_ne)]
    simp only [u1, Data.set_regs, Function.update_of_ne (finR_ne : rDCap ≠ rSlot)]; exact hu0_dc
  let u3 := u2.set rSlot (sl.prev2 + bIdx)
  have eu3 : ExecWithin w (.op (.bin .add rSlot rSlot rDCap)) u2 u3 1 :=
    exec_bin_p .add rSlot rSlot rDCap u2 (sl.prev2 + bIdx)
      (by rw [BinOp.eval, hu2_f rSlot (finR_ne) (finR_ne), hu2_dc]
          simp [u1, hprev2_eq]; omega)
      (hb _ (by omega))
  have hu3_os : u3.regs rOddStart = oddStart := by
    simp only [u3, Data.set_regs, Function.update_of_ne (finR_ne : rOddStart ≠ rSlot)]; exact hu2_os
  obtain ⟨u4, eu4, hu4_m, hu4_i2, hu4_f⟩ :=
    exec_oddReadCode (w := w) rI2 rOddStart rSlot rTmp (finR_ne) u3
      (hb _ (by rw [hu3_os]; simp [u3, hprev2_eq]; omega))
  have hu4_i2_eq : u4.regs rI2 = parent.2.1 := by
    rw [hu4_i2, hu3_os]
    simp only [u3, Data.set_mem, Data.set_regs, Function.update_self, hu2_m, u1, hu0_m]
    exact hprev2
  have hu4_os : u4.regs rOddStart = oddStart := (hu4_f rOddStart (finR_ne) (finR_ne)).trans hu3_os
  have hu4_dc : u4.regs rDCap = D_cap := by
    rw [hu4_f rDCap (finR_ne) (finR_ne)]
    simp only [u3, Data.set_regs, Function.update_of_ne (finR_ne : rDCap ≠ rSlot)]; exact hu2_dc
  let u5 := u4.set rSlot (sl.prev3 + bIdx)
  have eu5 : ExecWithin w (.op (.bin .add rSlot rSlot rDCap)) u4 u5 1 :=
    exec_bin_p .add rSlot rSlot rDCap u4 (sl.prev3 + bIdx)
      (by rw [BinOp.eval, hu4_f rSlot (finR_ne) (finR_ne), hu4_dc]
          simp [u3, hprev2_eq, hprev3_eq]; omega)
      (hb _ (by omega))
  have hu5_os : u5.regs rOddStart = oddStart := by
    simp only [u5, Data.set_regs, Function.update_of_ne (finR_ne : rOddStart ≠ rSlot)]; exact hu4_os
  obtain ⟨u6, eu6, hu6_m, hu6_i3, hu6_f⟩ :=
    exec_oddReadCode (w := w) rI3 rOddStart rSlot rTmp (finR_ne) u5
      (hb _ (by rw [hu5_os]; simp [u5, hprev3_eq]; omega))
  have hu6_i3_eq : u6.regs rI3 = parent.2.2 := by
    rw [hu6_i3, hu5_os]
    simp only [u5, Data.set_mem, Data.set_regs, Function.update_self, hu4_m, u3, hu2_m, u1, hu0_m]
    exact hprev3
  have hu6_lt26 : ∀ reg : Fin R, reg.val < 26 → u6.regs reg = x.regs reg := fun reg hlt ↦ by
    have hne : reg ≠ rI3 ∧ reg ≠ rI2 ∧ reg ≠ rI1 ∧ reg ≠ rSlot ∧ reg ≠ rTmp :=
      ⟨finR_ne (by dsimp [rI3]; omega), finR_ne (by dsimp [rI2]; omega),
       finR_ne (by dsimp [rI1]; omega), finR_ne (by dsimp [rSlot]; omega),
       finR_ne (by dsimp [rTmp]; omega)⟩
    rw [hu6_f reg hne.1 hne.2.2.2.2]
    simp only [u5, Data.set_regs, Function.update_of_ne hne.2.2.2.1]
    rw [hu4_f reg hne.2.1 hne.2.2.2.2]
    simp only [u3, Data.set_regs, Function.update_of_ne hne.2.2.2.1]
    rw [hu2_f reg hne.2.2.1 hne.2.2.2.2]
    simp only [u1, Data.set_regs, Function.update_of_ne hne.2.2.2.1]
    exact hu0_f reg (Or.inl hlt)
  have hu6_i1 : u6.regs rI1 = parent.1 := by
    rw [hu6_f rI1 (finR_ne) (finR_ne)]
    simp [u5, Function.update_of_ne (finR_ne : rI1 ≠ rSlot),
      hu4_f rI1 (finR_ne) (finR_ne), u3, hu2_i1_eq]
  have hu6_i2 : u6.regs rI2 = parent.2.1 := by
    rw [hu6_f rI2 (finR_ne) (finR_ne)]
    simp [u5, Function.update_of_ne (finR_ne : rI2 ≠ rSlot), hu4_i2_eq]
  -- Decode `cIdx` and compute `I1, I2, I3`:
  let v1 := u6.set rPow (2 ^ a1); let v2 := v1.set rC1 c1; let v3 := v2.set rRem rem
  let v4 := v3.set rI1 (parent.1 * 2 ^ a1); let v5 := v4.set rI1 child.1
  let v6 := v5.set rPow (2 ^ a2); let v7 := v6.set rC2 c2; let v8 := v7.set rC3 c3
  let v9 := v8.set rI2 (parent.2.1 * 2 ^ a2); let v10 := v9.set rI2 child.2.1
  let v11 := v10.set rPow (2 ^ a3); let v12 := v11.set rI3 (parent.2.2 * 2 ^ a3)
  let v13 := v12.set rI3 child.2.2
  have ev1 : ExecWithin (B := .standard) w (.op (.const rPow (2 ^ a1))) u6 v1 1 :=
    ExecWithin.const (hb _ (by have := h2a_le a1 (by omega); omega))
  have ev2 : ExecWithin w (.op (.bin .mod rC1 rCIdx rPow)) v1 v2 1 :=
    exec_bin_p .mod rC1 rCIdx rPow v1 c1
      (by simp [v1, rCIdx, rPow, Fin.ext_iff, hu6_lt26 rCIdx qd, hr_ci, BinOp.eval, c1])
      (hb _ (by have := h2a_le a1 (by omega); omega))
  have ev3 : ExecWithin w (.op (.bin .div rRem rCIdx rPow)) v2 v3 1 :=
    exec_bin_p .div rRem rCIdx rPow v2 rem
      (by simp [v2, v1, rCIdx, rPow, rC1, Fin.ext_iff, hu6_lt26 rCIdx qd, hr_ci,
            BinOp.eval, rem])
      (hb _ (by have := Nat.div_le_self cIdx (2 ^ a1); omega))
  have ev4 : ExecWithin w (.op (.bin .mul rI1 rI1 rPow)) v3 v4 1 :=
    exec_bin_p .mul rI1 rI1 rPow v3 (parent.1 * 2 ^ a1)
      (by simp [v3, v2, v1, rI1, rPow, rC1, rRem, Fin.ext_iff, hu6_i1, BinOp.eval])
      (hb _ (by have h1 := hPa_le a1 (by omega)
                have h2 : parent.1 * 2 ^ a1 ≤ child.1 := by
                  dsimp only [child, quadChildBoxOf, a1]; rw [Nat.mul_comm]; omega
                omega))
  have ev5 : ExecWithin w (.op (.bin .add rI1 rI1 rC1)) v4 v5 1 :=
    exec_bin_p .add rI1 rI1 rC1 v4 child.1
      (by simp [v4, v3, v2, rI1, rC1, rRem, Fin.ext_iff, BinOp.eval, child, quadChildBoxOf, c1, a1]
          ring)
      (hb _ (by have := hPa_le a1 (by omega); omega))
  have ev6 : ExecWithin (B := .standard) w (.op (.const rPow (2 ^ a2))) v5 v6 1 :=
    ExecWithin.const (hb _ (by have := h2a_le a2 (by omega); omega))
  have ev7 : ExecWithin w (.op (.bin .mod rC2 rRem rPow)) v6 v7 1 :=
    exec_bin_p .mod rC2 rRem rPow v6 c2
      (by simp [v6, v5, v4, v3, rRem, rPow, rI1, Fin.ext_iff, BinOp.eval, c2])
      (hb _ (by have := h2a_le a2 (by omega); omega))
  have ev8 : ExecWithin w (.op (.bin .div rC3 rRem rPow)) v7 v8 1 :=
    exec_bin_p .div rC3 rRem rPow v7 c3
      (by simp [v7, v6, v5, v4, v3, rRem, rPow, rI1, rC2, Fin.ext_iff, BinOp.eval, c3])
      (hb _ (by have := h2a_le a3 (by omega); omega))
  have ev9 : ExecWithin w (.op (.bin .mul rI2 rI2 rPow)) v8 v9 1 :=
    exec_bin_p .mul rI2 rI2 rPow v8 (parent.2.1 * 2 ^ a2)
      (by simp [v8, v7, v6, v5, v4, v3, v2, v1, rI2, rPow, rC3, rC2, rI1, rRem, rC1, Fin.ext_iff,
            hu6_i2, BinOp.eval])
      (hb _ (by have h1 := hPa_le a2 (by omega)
                have h2 : parent.2.1 * 2 ^ a2 ≤ child.2.1 := by
                  dsimp only [child, quadChildBoxOf, a2]; rw [Nat.mul_comm]; omega
                omega))
  have ev10 : ExecWithin w (.op (.bin .add rI2 rI2 rC2)) v9 v10 1 :=
    exec_bin_p .add rI2 rI2 rC2 v9 child.2.1
      (by simp [v9, v8, v7, rI2, rC2, rC3, Fin.ext_iff, BinOp.eval, child, quadChildBoxOf, c2, rem,
            a1, a2]; ring)
      (hb _ (by have := hPa_le a2 (by omega); omega))
  have ev11 : ExecWithin (B := .standard) w (.op (.const rPow (2 ^ a3))) v10 v11 1 :=
    ExecWithin.const (hb _ (by have := h2a_le a3 (by omega); omega))
  have ev12 : ExecWithin w (.op (.bin .mul rI3 rI3 rPow)) v11 v12 1 :=
    exec_bin_p .mul rI3 rI3 rPow v11 (parent.2.2 * 2 ^ a3)
      (by simp [v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, rI3, rPow, rI2, rC3, rC2, rI1,
            rRem, rC1, Fin.ext_iff, hu6_i3_eq, BinOp.eval])
      (hb _ (by have h1 := hPa_le a3 (by omega)
                have h2 : parent.2.2 * 2 ^ a3 ≤ child.2.2 := by
                  dsimp only [child, quadChildBoxOf, a3]
                  rw [Nat.mul_comm]; exact Nat.le_add_right _ _
                omega))
  have ev13 : ExecWithin w (.op (.bin .add rI3 rI3 rC3)) v12 v13 1 :=
    exec_bin_p .add rI3 rI3 rC3 v12 child.2.2
      (by simp [v12, v11, v10, v9, v8, rI3, rC3, rPow, rI2, Fin.ext_iff, BinOp.eval, child,
            quadChildBoxOf, c3, rem, a1, a2, a3]; ring)
      (hb _ (by have := hPa_le a3 (by omega); omega))
  have hv13_lt26 : ∀ reg : Fin R, reg.val < 26 → v13.regs reg = x.regs reg := fun reg hlt ↦ by
    have hne : reg.val ≠ 37 ∧ reg.val ≠ 33 ∧ reg.val ≠ 36 ∧ reg.val ≠ 32 ∧ reg.val ≠ 31 ∧
        reg.val ≠ 35 ∧ reg.val ≠ 30 ∧ reg.val ≠ 29 := by omega
    simp only [v13, v12, v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, Data.set_regs,
      Function.update_apply, Fin.ext_iff, rI3, rPow, rI2, rC3, rC2, rI1, rRem, rC1, hne, ↓reduceIte]
    exact hu6_lt26 reg hlt
  have hv13_sn : v13.regs rSNext = sNext := (hv13_lt26 rSNext qd).trans hr_sn
  obtain ⟨w1, ew1, hw1_m, hw1_p, hw1_f⟩ :=
    exec_powRegCode (w := w) rDimP rSNext a1 v13 (finR_ne) (hb 1 (by omega))
      (by rw [hv13_sn]; exact hb _ (by have := (hsn_pow a1 (by omega)).trans (hPa_le a1 (by omega))
                                       omega))
  rw [hv13_sn] at hw1_p
  have hw1_sn : w1.regs rSNext = sNext := (hw1_f rSNext (finR_ne)).trans hv13_sn
  obtain ⟨w2, ew2, hw2_m, hw2_q, hw2_f⟩ :=
    exec_powRegCode (w := w) rDimQ rSNext a2 w1 (finR_ne) (hb 1 (by omega))
      (by rw [hw1_sn]; exact hb _ (by have := (hsn_pow a2 (by omega)).trans (hPa_le a2 (by omega))
                                      omega))
  rw [hw1_sn] at hw2_q
  have hw2_sn : w2.regs rSNext = sNext := (hw2_f rSNext (finR_ne)).trans hw1_sn
  obtain ⟨y, ew3, hy_m, hy_r, hy_f⟩ :=
    exec_powRegCode (w := w) rDimR rSNext a3 w2 (finR_ne) (hb 1 (by omega))
      (by rw [hw2_sn]; exact hb _ (by have := (hsn_pow a3 (by omega)).trans (hPa_le a3 (by omega))
                                      omega))
  rw [hw2_sn] at hy_r
  have eW : ExecWithin w (.seq (powRegCode rDimP rSNext a1)
      (.seq (powRegCode rDimQ rSNext a2) (powRegCode rDimR rSNext a3))) v13 y (k + 6) :=
    (ew1.seq (ew2.seq ew3)).mono (by have h : a1 + a2 + a3 = k := hasum; clear * - h; omega)
  have eAll : ExecWithin w (quadDecodeChildBoxCode F k) x y (k + 45) :=
    (eu0.seq (eu1.seq (eu2.seq (eu3.seq (eu4.seq (eu5.seq (eu6.seq (ev1.seq (ev2.seq
      (ev3.seq (ev4.seq (ev5.seq (ev6.seq (ev7.seq (ev8.seq (ev9.seq (ev10.seq (ev11.seq
        (ev12.seq (ev13.seq eW)))))))))))))))))))).mono (by clear * -; omega)
  refine ⟨y, eAll,
    hy_m.trans (hw2_m.trans (hw1_m.trans (hu6_m.trans (hu4_m.trans (hu2_m.trans hu0_m))))),
    by rw [hy_f rI1 (finR_ne), hw2_f rI1 (finR_ne),
         hw1_f rI1 (finR_ne)]
       simp [v13, v12, v11, v10, v9, v8, v7, v6, v5, rI1, rI3, rPow, rI2, rC3, rC2, Fin.ext_iff],
    by rw [hy_f rI2 (finR_ne), hw2_f rI2 (finR_ne),
         hw1_f rI2 (finR_ne)]
       simp [v13, v12, v11, v10, rI2, rI3, rPow, Fin.ext_iff],
    by rw [hy_f rI3 (finR_ne), hw2_f rI3 (finR_ne),
         hw1_f rI3 (finR_ne)]; simp [v13, rI3],
    (hy_f rDimP (finR_ne)).trans ((hw2_f rDimP (finR_ne)).trans hw1_p),
    (hy_f rDimQ (finR_ne)).trans hw2_q,
    hy_r, hchild_bd.1, hchild_bd.2.1, hchild_bd.2.2,
    fun reg hlt ↦ by
      rw [hy_f reg (finR_ne (by dsimp [rDimR]; omega)),
        hw2_f reg (finR_ne (by dsimp [rDimQ]; omega)),
        hw1_f reg (finR_ne (by dsimp [rDimP]; omega))]
      exact hv13_lt26 reg hlt⟩


end Papers.arxiv_2505_17314

end
