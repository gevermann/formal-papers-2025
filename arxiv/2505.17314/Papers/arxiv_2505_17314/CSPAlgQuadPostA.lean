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

public import Papers.arxiv_2505_17314.CSPAlgQuadPrepCall

import CslibFrontier.Computability.WordRAM.CountingLoop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `postCall` Phases 1 & 2 for Theorem 4.3(2): Hit Detection and Diagonal Pruning Update

Implements and certifies Phases 1 and 2 of the dynamic `postCall` routine for Theorem 4.3(2)
(`article.tex:174, 480, 895–943`) on `quadBankSize F k` registers under standard Lean axioms:

1. **Sentinel output-pointer bound (`runs_mem_nonzero_fits`)**: proves that every nonzero cell in a
   reachable Word-RAM state from `InputFits w₀ inp` lies at a word-fitting address `Fits w₀ a`,
   guaranteeing `Fits w (2 * (outPtr + 3 + i * (r + 1) + j))` for all `i ≤ p, j ≤ r` from the
   sentinel entry `C[p, r] = 1`.
2. **Phase 1 (`quadCheckHitCode`, `exec_quadCheckHitCode`)**: scans `i < p, j < r` in `O(p * r)`
   time without modifying any memory, setting `rHit = 1` iff some `(i, j)` has `C[i, j] > 0` and a
   matching `w13` cross-edge between `I1 * p + i` and `I3 * r + j`.
3. **Phase 2 (`quadRecordHitCode`, `exec_quadRecordHitCode`)**: if `rHit = 1`, either updates
   `rBest` with the exact objective value of leaf triangle `(I1, I2, I3)` (when `curD + 1 = D`) or
   records `(I1, I2, I3)` in the injective diagonal-dominance table (`quadDiagIdx`, `diagSeen`,
   `diagShift`, `diagB1..3`, `active`, `rActLen`) in `O(1)` time.
-/

public section

namespace Papers.arxiv_2505_17314

open Cslib Cslib.WordRAM Finset PaperLib PaperLib.BooleanFunction

private lemma finR_ne {R : ℕ} {a b : Fin R}
    (h : a.val ≠ b.val := by (try dsimp +zetaDelta only [qR]); decide) : a ≠ b :=
  fun e ↦ h (congrArg Fin.val e)

private lemma qd {p : Prop}
    (h : p := by (try dsimp +zetaDelta only [qR]); decide) : p := h

private lemma exec_bin_pa {R w : ℕ} (op : BinOp) (d a b : Fin R) (x : Data R) (v : ℕ)
    (hv : op.eval (x.regs a) (x.regs b) = v) (hf : Fits w v) :
    ExecWithin w (.op (.bin op d a b)) x (x.set d v) 1 := by
  have hf' : Fits w (op.eval (x.regs a) (x.regs b)) := by rw [hv]; exact hf
  simpa only [hv] using (ExecWithin.bin hf' : ExecWithin w (.op (.bin op d a b)) x _ 1)

private lemma exec_load_pa {R w : ℕ} (d a : Fin R) (x : Data R) (v : ℕ)
    (hv : x.mem (x.regs a) = v) :
    ExecWithin (B := .standard) w (.op (.load d a)) x (x.set d v) 1 := by
  simpa only [hv] using (ExecWithin.load : ExecWithin (B := .standard) w (.op (.load d a)) x _ 1)

private lemma dec_ite_congr {A B : Prop} (h : A ↔ B) :
    (if (Classical.propDecidable A).decide then (1 : ℕ) else 0) =
      (if (Classical.propDecidable B).decide then 1 else 0) := by
  cases Classical.propDecidable A with
  | isTrue hA =>
    cases Classical.propDecidable B with
    | isTrue _ => rfl
    | isFalse hB => exact absurd (h.mp hA) hB
  | isFalse hA =>
    cases Classical.propDecidable B with
    | isTrue hB => exact absurd (h.mpr hB) hA
    | isFalse _ => rfl

private lemma quadCrossEdgeInd_eq_decide {F : ConstraintFamily} (Φ : CSPInstance F)
    (P ar as : ℕ) (har1 : 1 ≤ ar) (has1 : 1 ≤ as)
    (codeR valR codeS valS : ℕ → ℕ) (wTarget vR vS : ℕ)
    (hvalidR : valR vR = 1 → ∀ i : Fin ar, decodeBaseVec P ar (codeR vR) i < Φ.n)
    (hvalidS : valS vS = 1 → ∀ j : Fin as, decodeBaseVec P as (codeS vS) j < Φ.n) :
    let okCode : Prop :=
      ∃ (hvR : valR vR = 1) (hvS : valS vS = 1),
        let tr (i : Fin ar) : Fin Φ.n := ⟨decodeBaseVec P ar (codeR vR) i, hvalidR hvR i⟩
        let ts (j : Fin as) : Fin Φ.n := ⟨decodeBaseVec P as (codeS vS) j, hvalidS hvS j⟩
        tr ⟨ar - 1, by omega⟩ < ts ⟨0, by omega⟩ ∧
        quadCrossWeight Φ tr ts = wTarget
    (if (Classical.propDecidable okCode).decide then 1 else 0) =
      quadCrossEdgeInd Φ P ar as har1 has1 codeR valR codeS valS wTarget vR vS := by
  intro okCode
  rw [quadCrossEdgeInd_eq_ite]
  refine dec_ite_congr ⟨?_, ?_⟩
  · rintro ⟨hvR, hvS, hlt, hcw⟩; exact ⟨hvR, hvS, hvalidR hvR, hvalidS hvS, hlt, hcw⟩
  · rintro ⟨hvR, hvS, _, _, hlt, hcw⟩; exact ⟨hvR, hvS, hlt, hcw⟩

/-! ### 1. Sentinel Output-Pointer Bound and Injective Diagonal Indexing -/

private lemma next_mem_nonzero_fits {B : Basis} {r w : ℕ} {p : Program B r} {s t : State r}
    (hstep : Next w p s t) (hbnd : s.data.Bounded w)
    (hmem : ∀ a, s.data.mem a ≠ 0 → Fits w a) :
    ∀ a, t.data.mem a ≠ 0 → Fits w a := by
  unfold Next step at hstep
  cases hpc : p[s.pc]? with
  | none => simp [hpc] at hstep
  | some ins =>
    rw [hpc] at hstep
    cases ins with
    | jump _ => cases hstep; exact hmem
    | branch _ _ => cases hstep; exact hmem
    | halt _ => simp at hstep
    | rand _ _ => simp at hstep
    | op o =>
      cases o with
      | const d v =>
        simp only [Op.eval_const] at hstep
        cases hput : s.data.put w d v with
        | none => simp [hput] at hstep
        | some x =>
          rw [hput] at hstep; cases hstep
          obtain ⟨_, rfl⟩ := Data.put_eq_some.mp hput
          exact hmem
      | copy _ _ => simp only [Op.eval_copy] at hstep; cases hstep; exact hmem
      | alu f d args =>
        dsimp only at hstep
        cases hev : (Op.alu f d args).eval w s.data with
        | none => simp [hev] at hstep
        | some x =>
          rw [hev] at hstep; cases hstep
          obtain ⟨_, _, _, rfl⟩ := Op.eval_alu_eq_some.mp hev
          exact hmem
      | load _ _ => simp only [Op.eval_load] at hstep; cases hstep; exact hmem
      | store addr val =>
        simp only [Op.eval_store] at hstep; cases hstep
        intro a hnz
        by_cases ha : a = s.data.regs addr
        · rw [ha]; exact hbnd.1 addr
        · simp only [Data.write_mem, Function.update_of_ne ha] at hnz
          exact hmem a hnz

/-- Every nonzero memory cell in a Word-RAM state reachable from `State.init inp`
(`InputFits w inp`) lies at a word-fitting address `Fits w a`. -/
theorem runs_mem_nonzero_fits {B : Basis} {r w m : ℕ} {p : Program B r} {inp : List ℕ}
    {t : State r} (hfit : InputFits w inp) (hruns : Runs w p (.init inp) t m) :
    ∀ a : ℕ, t.data.mem a ≠ 0 → Fits w a := by
  have hinit_mem : ∀ a : ℕ, (State.init inp : State r).data.mem a ≠ 0 → Fits w a := by
    intro a hnz
    cases a with
    | zero => exact fits_zero w
    | succ idx =>
      simp only [State.init, Data.init_mem_succ, List.getD_eq_getElem?_getD] at hnz
      have hlt : idx < inp.length := by
        by_contra hge
        simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hnz
      exact hfit.1.of_le (Nat.succ_le_of_lt hlt)
  induction hruns with
  | refl => exact hinit_mem
  | tail _ _ _ hru hstep ih =>
    exact next_mem_nonzero_fits hstep (Runs.bounded_init hru hfit) ih

/-- Injective diagonal index `< N2 * N3 + N1 * N3 + N1 * N2` of a 3D box `b`. -/
@[expose] def quadDiagIdx (N1 N2 N3 : ℕ) (b : Box3) : ℕ :=
  let d := boxDiag b
  if d.1 = 0 then d.2.1 * N3 + d.2.2
  else if d.2.1 = 0 then N2 * N3 + d.1 * N3 + d.2.2
  else N2 * N3 + N1 * N3 + d.1 * N2 + d.2.1

/-- Range bound `quadDiagIdx N1 N2 N3 b < N2 * N3 + N1 * N3 + N1 * N2` when `b` lies in
`[0, N1) × [0, N2) × [0, N3)`. -/
theorem quadDiagIdx_lt {N1 N2 N3 : ℕ} {b : Box3}
    (hb : b.1 < N1 ∧ b.2.1 < N2 ∧ b.2.2 < N3) :
    quadDiagIdx N1 N2 N3 b < N2 * N3 + N1 * N3 + N1 * N2 := by
  have hd_lt : (boxDiag b).1 < N1 ∧ (boxDiag b).2.1 < N2 ∧ (boxDiag b).2.2 < N3 := by
    simp only [boxDiag_eq]; exact ⟨by omega, by omega, by omega⟩
  dsimp only [quadDiagIdx]
  split_ifs
  · have : (boxDiag b).2.1 * N3 + (boxDiag b).2.2 < N2 * N3 := by nlinarith
    omega
  · have : (boxDiag b).1 * N3 + (boxDiag b).2.2 < N1 * N3 := by nlinarith
    omega
  · have : (boxDiag b).1 * N2 + (boxDiag b).2.1 < N1 * N2 := by nlinarith
    omega

/-- Injectivity of `quadDiagIdx` on boxes in `[0, N1) × [0, N2) × [0, N3)`: two boxes share a
`quadDiagIdx` iff they share a `boxDiag`. -/
theorem quadDiagIdx_eq_iff {N1 N2 N3 : ℕ} {b₁ b₂ : Box3}
    (hb₁ : b₁.1 < N1 ∧ b₁.2.1 < N2 ∧ b₁.2.2 < N3)
    (hb₂ : b₂.1 < N1 ∧ b₂.2.1 < N2 ∧ b₂.2.2 < N3) :
    quadDiagIdx N1 N2 N3 b₁ = quadDiagIdx N1 N2 N3 b₂ ↔ boxDiag b₁ = boxDiag b₂ := by
  constructor
  · intro hEq
    have h1_lt : (boxDiag b₁).1 < N1 ∧ (boxDiag b₁).2.1 < N2 ∧ (boxDiag b₁).2.2 < N3 := by
      simp only [boxDiag_eq]; exact ⟨by omega, by omega, by omega⟩
    have h2_lt : (boxDiag b₂).1 < N1 ∧ (boxDiag b₂).2.1 < N2 ∧ (boxDiag b₂).2.2 < N3 := by
      simp only [boxDiag_eq]; exact ⟨by omega, by omega, by omega⟩
    have h1_z := (boxDiag_add_boxShift b₁).2
    have h2_z := (boxDiag_add_boxShift b₂).2
    have hpair_inj : ∀ {M x₁ y₁ x₂ y₂ : ℕ}, y₁ < M → y₂ < M →
        x₁ * M + y₁ = x₂ * M + y₂ → x₁ = x₂ ∧ y₁ = y₂ := fun {M x₁ y₁ x₂ y₂} hy₁ hy₂ h ↦ by
      have hM : 0 < M := by omega
      have hq1 : (x₁ * M + y₁) / M = x₁ := by
        rw [Nat.mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hy₁, add_zero]
      have hq2 : (x₂ * M + y₂) / M = x₂ := by
        rw [Nat.mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hy₂, add_zero]
      have hx : x₁ = x₂ := by rw [← hq1, ← hq2, h]
      exact ⟨hx, by subst hx; omega⟩
    dsimp only [quadDiagIdx] at hEq
    rcases hd₁ : boxDiag b₁ with ⟨x1, y1, z1⟩
    rcases hd₂ : boxDiag b₂ with ⟨x2, y2, z2⟩
    rw [hd₁] at h1_lt h1_z hEq; rw [hd₂] at h2_lt h2_z hEq
    dsimp only at h1_lt h1_z h2_lt h2_z hEq
    split_ifs at hEq with hx1 hx2 hy2 hy1 hx2' hy2' hy1' hx2''
    · obtain ⟨hy, hz⟩ := hpair_inj h1_lt.2.2 h2_lt.2.2 hEq; subst hx1 hx2 hy hz; rfl
    · nlinarith
    · nlinarith
    · nlinarith
    · obtain ⟨hx, hz⟩ := hpair_inj h1_lt.2.2 h2_lt.2.2 (by omega : x1 * N3 + z1 = x2 * N3 + z2)
      subst hy1 hy2' hx hz; rfl
    · nlinarith
    · nlinarith
    · nlinarith
    · have hz1 : z1 = 0 := by omega
      have hz2 : z2 = 0 := by omega
      obtain ⟨hx, hy⟩ := hpair_inj h1_lt.2.1 h2_lt.2.1 (by omega : x1 * N2 + y1 = x2 * N2 + y2)
      subst hz1 hz2 hx hy; rfl
  · intro h; dsimp only [quadDiagIdx]; rw [h]

/-! ### 2. Phase 1: `quadCheckHitCode` (`O(p * r)`, Read-Only on All Memory) -/

/-- Phase 1 of `postCall`: scans `i < p` (`r38`) and `j < r` (`r40`) reading `C[i, j]` from even
memory `2 * (outPtr + 3 + i * (r + 1) + j)` and testing `quadCrossEdgeCode` for `(I1*p+i, I3*r+j)`
at target weight `rW13` (`r15`), setting `rHit = ⟨43 + 2 * k, _⟩` to `1` iff a valid triangle
exists in the child box `(I1, I2, I3)`. Performs zero memory writes and preserves `0..25`, `35..40`.
-/
def quadCheckHitCode (F : ConstraintFamily) (k : ℕ) (hk : 3 ≤ k) :
    Code .standard (quadBankSize F k) :=
  let R := quadBankSize F k
  let a1 := quadA1 k; let a3 := quadA3 k
  let ha := quadA_pos_and_sum hk
  let rSubRes : Fin R := (qR 0)
  let rW13 : Fin R := (qR 15)
  let rOne : Fin R := (qR 24)
  let rZero : Fin R := (qR 25)
  let rValR : Fin R := (qR 26)
  let rOut : Fin R := (qR 27)
  let rVIdx : Fin R := (qR 28)
  let rTmp2 : Fin R := (qR 29)
  let rI1 : Fin R := (qR 35)
  let rI3 : Fin R := (qR 37)
  let rDimP : Fin R := (qR 38)
  let rDimR : Fin R := (qR 40)
  let rI : Fin R := (qR 41)
  let rJ : Fin R := (qR 42)
  let rHit : Fin R := ⟨43 + 2 * k, lt_quadBankSize (by omega)⟩
  let checkEdge13 : Code .standard R :=
    .seq (.op (.bin .mul rVIdx rI3 rDimR)) <|
    .seq (.op (.bin .add rVIdx rVIdx rJ)) <|
    .seq (quadLoadTupleCode F k a3 2 k (by omega) rOut) <|
    .seq (quadCrossEdgeCode F k a1 a3 ha.1 ha.2.2.1 (by omega) (by omega) rW13) <|
    .branch (.eq rOut rOne) (.op (.const rHit 1)) (.op (.copy rTmp2 rTmp2))
  let innerBody : Code .standard R :=
    .seq (.op (.bin .add rVIdx rDimR rOne)) <|
    .seq (.op (.bin .mul rVIdx rI rVIdx)) <|
    .seq (.op (.bin .add rVIdx rVIdx rJ)) <|
    .seq (.op (.const rTmp2 3)) <|
    .seq (.op (.bin .add rVIdx rVIdx rTmp2)) <|
    .seq (.op (.bin .add rVIdx rSubRes rVIdx)) <|
    .seq (.op (.bin .add rVIdx rVIdx rVIdx)) <|
    .seq (.op (.load rTmp2 rVIdx)) <|
    .seq (.branch (.lt rZero rTmp2) checkEdge13 (.op (.copy rTmp2 rTmp2))) <|
    .op (.bin .add rJ rJ rOne)
  let outerBody : Code .standard R :=
    .seq (.op (.bin .mul rVIdx rI1 rDimP)) <|
    .seq (.op (.bin .add rVIdx rVIdx rI)) <|
    .seq (quadLoadTupleCode F k a1 0 0 (by omega) rValR) <|
    .seq (.op (.const rJ 0)) <|
    .seq (.loop (.lt rJ rDimR) innerBody) <|
    .op (.bin .add rI rI rOne)
  .seq (.op (.const rHit 0)) <|
  .seq (.op (.const rI 0)) <|
  .loop (.lt rI rDimP) outerBody

/-- Pure specification of whether child box `box = (I1, I2, I3)` at scale `sNext` contains a valid
triangle for cross-weight triple `(w12, w23, w13)` with respect to `QuadStaticTables`. -/
@[expose] def quadBoxHasTri {F : ConstraintFamily} (Φ : CSPInstance F)
    (P k oddStart : ℕ) (hk : 3 ≤ k) (mem : ℕ → ℕ)
    (box : Box3) (sNext w12 w23 w13 : ℕ) : Prop :=
  let sl := mkQuadSlots Φ.n Φ.constraints.length P k
  let a1 := quadA1 k; let a2 := quadA2 k; let a3 := quadA3 k
  let ha := quadA_pos_and_sum hk
  let p := sNext ^ a1; let q := sNext ^ a2; let r := sNext ^ a3
  let c1 (v : ℕ) := mem (oddStart + 2 * (sl.code1 + v))
  let v1 (v : ℕ) := mem (oddStart + 2 * (sl.val1 + v))
  let c2 (v : ℕ) := mem (oddStart + 2 * (sl.code2 + v))
  let v2 (v : ℕ) := mem (oddStart + 2 * (sl.val2 + v))
  let c3 (v : ℕ) := mem (oddStart + 2 * (sl.code3 + v))
  let v3 (v : ℕ) := mem (oddStart + 2 * (sl.val3 + v))
  ∃ i < p, ∃ l < q, ∃ j < r,
    quadCrossEdgeInd Φ P a1 a2 ha.1 ha.2.1 c1 v1 c2 v2 w12 (box.1 * p + i) (box.2.1 * q + l) = 1 ∧
    quadCrossEdgeInd Φ P a2 a3 ha.2.1 ha.2.2.1 c2 v2 c3 v3 w23 (box.2.1 * q + l)
      (box.2.2 * r + j) = 1 ∧
    quadCrossEdgeInd Φ P a1 a3 ha.1 ha.2.2.1 c1 v1 c3 v3 w13 (box.1 * p + i)
      (box.2.2 * r + j) = 1

/-- Existential triangle characterization of `quadBoxHasTri`. -/
theorem quadBoxHasTri_iff {F : ConstraintFamily} (Φ : CSPInstance F)
    (P k oddStart : ℕ) (hk : 3 ≤ k) (mem : ℕ → ℕ)
    (box : Box3) (sNext w12 w23 w13 : ℕ) :
    let sl := mkQuadSlots Φ.n Φ.constraints.length P k
    let a1 := quadA1 k; let a2 := quadA2 k; let a3 := quadA3 k
    let ha := quadA_pos_and_sum hk
    let p := sNext ^ a1; let q := sNext ^ a2; let r := sNext ^ a3
    let c1 (v : ℕ) := mem (oddStart + 2 * (sl.code1 + v))
    let v1 (v : ℕ) := mem (oddStart + 2 * (sl.val1 + v))
    let c2 (v : ℕ) := mem (oddStart + 2 * (sl.code2 + v))
    let v2 (v : ℕ) := mem (oddStart + 2 * (sl.val2 + v))
    let c3 (v : ℕ) := mem (oddStart + 2 * (sl.code3 + v))
    let v3 (v : ℕ) := mem (oddStart + 2 * (sl.val3 + v))
    quadBoxHasTri Φ P k oddStart hk mem box sNext w12 w23 w13 ↔
      ∃ i < p, ∃ l < q, ∃ j < r,
        quadCrossEdgeInd Φ P a1 a2 ha.1 ha.2.1 c1 v1 c2 v2 w12 (box.1 * p + i)
          (box.2.1 * q + l) = 1 ∧
        quadCrossEdgeInd Φ P a2 a3 ha.2.1 ha.2.2.1 c2 v2 c3 v3 w23 (box.2.1 * q + l)
          (box.2.2 * r + j) = 1 ∧
        quadCrossEdgeInd Φ P a1 a3 ha.1 ha.2.2.1 c1 v1 c3 v3 w13 (box.1 * p + i)
          (box.2.2 * r + j) = 1 := Iff.rfl

private lemma exec_quadCheckHit_branch {F : ConstraintFamily} {k w D P oddStart : ℕ}
    (hk : 3 ≤ k) (har : familyMaxArity F ≤ 2)
    (Φ : CSPInstance F) (b8 : Data (quadBankSize F k)) (xmem : ℕ → ℕ)
    (hstat : QuadStaticTables Φ D P k oddStart xmem)
    (hstatic_fits : ∀ s < (mkQuadSlots Φ.n Φ.constraints.length P k).prev1,
      Fits w (xmem (oddStart + 2 * s)))
    (sNext w12 w23 w13 cVal i j : ℕ) (box : Box3)
    (hcb1 : (box.1 + 1) * sNext ^ quadA1 k ≤ P ^ quadA1 k)
    (hcb3 : (box.2.2 + 1) * sNext ^ quadA3 k ≤ P ^ quadA3 k)
    (hi_lt : i < sNext ^ quadA1 k) (hj_lt : j < sNext ^ quadA3 k)
    (hb8_m : b8.mem = xmem)
    (hr_n : b8.regs (qR 4) = Φ.n) (hr_os : b8.regs (qR 6) = oddStart)
    (hr_p : b8.regs (qR 11) = P) (hr_w13 : b8.regs (qR 15) = w13)
    (hr_n1 : b8.regs (qR 20) = P ^ quadA1 k) (hr_n2 : b8.regs (qR 21) = P ^ quadA2 k)
    (hr_n3 : b8.regs (qR 22) = P ^ quadA3 k)
    (hr_1 : b8.regs (qR 24) = 1) (hr_0 : b8.regs (qR 25) = 0)
    (hr_i3 : b8.regs (qR 37) = box.2.2) (hr_dr : b8.regs (qR 40) = sNext ^ quadA3 k)
    (hb8_tmp2 : b8.regs (qR 29) = cVal) (hb8_i : b8.regs (qR 41) = i)
    (hb8_j : b8.regs (qR 42) = j)
    (hb8_v1 : b8.regs (qR 26) =
      xmem (oddStart + 2 * ((mkQuadSlots Φ.n Φ.constraints.length P k).val1 +
        (box.1 * sNext ^ quadA1 k + i))))
    (hb8_t1 : ∀ u : Fin (quadA1 k),
      b8.regs ⟨43 + u.val, lt_quadBankSize (by
        have := (quadA_pos_and_sum hk).2.2.2; have := u.isLt; omega)⟩ =
        decodeBaseVec P (quadA1 k)
          (xmem (oddStart + 2 * ((mkQuadSlots Φ.n Φ.constraints.length P k).code1 +
            (box.1 * sNext ^ quadA1 k + i)))) u)
    (hb8_hle : b8.regs ⟨43 + 2 * k, lt_quadBankSize (by omega)⟩ ≤ 1)
    (hprod_pos :
      let sl := mkQuadSlots Φ.n Φ.constraints.length P k
      let ha := quadA_pos_and_sum hk
      0 < cVal ↔ ∃ l < sNext ^ quadA2 k,
        quadCrossEdgeInd Φ P (quadA1 k) (quadA2 k) ha.1 ha.2.1
          (fun v ↦ xmem (oddStart + 2 * (sl.code1 + v)))
          (fun v ↦ xmem (oddStart + 2 * (sl.val1 + v)))
          (fun v ↦ xmem (oddStart + 2 * (sl.code2 + v)))
          (fun v ↦ xmem (oddStart + 2 * (sl.val2 + v)))
          w12 (box.1 * sNext ^ quadA1 k + i) (box.2.1 * sNext ^ quadA2 k + l) = 1 ∧
        quadCrossEdgeInd Φ P (quadA2 k) (quadA3 k) ha.2.1 ha.2.2.1
          (fun v ↦ xmem (oddStart + 2 * (sl.code2 + v)))
          (fun v ↦ xmem (oddStart + 2 * (sl.val2 + v)))
          (fun v ↦ xmem (oddStart + 2 * (sl.code3 + v)))
          (fun v ↦ xmem (oddStart + 2 * (sl.val3 + v)))
          w23 (box.2.1 * sNext ^ quadA2 k + l) (box.2.2 * sNext ^ quadA3 k + j) = 1)
    (hfit : Fits w (oddStart + 2 * (mkQuadSlots Φ.n Φ.constraints.length P k).totalSlots +
      4 * (Φ.n + 1) ^ 2 + 32 * k * k * F.length + 16 * k * k * Φ.constraints.length +
      P ^ k + P + 40)) :
    let R := quadBankSize F k
    let sl := mkQuadSlots Φ.n Φ.constraints.length P k
    let a1 := quadA1 k; let a2 := quadA2 k; let a3 := quadA3 k
    let ha := quadA_pos_and_sum hk
    let p := sNext ^ a1; let q := sNext ^ a2; let r := sNext ^ a3
    let c1 (v : ℕ) := xmem (oddStart + 2 * (sl.code1 + v))
    let v1 (v : ℕ) := xmem (oddStart + 2 * (sl.val1 + v))
    let c2 (v : ℕ) := xmem (oddStart + 2 * (sl.code2 + v))
    let v2 (v : ℕ) := xmem (oddStart + 2 * (sl.val2 + v))
    let c3 (v : ℕ) := xmem (oddStart + 2 * (sl.code3 + v))
    let v3 (v : ℕ) := xmem (oddStart + 2 * (sl.val3 + v))
    let rW13 : Fin R := (qR 15); let rOne : Fin R := (qR 24); let rZero : Fin R := (qR 25)
    let rValR : Fin R := (qR 26); let rOut : Fin R := (qR 27); let rVIdx : Fin R := (qR 28)
    let rTmp2 : Fin R := (qR 29); let rI3 : Fin R := (qR 37); let rDimR : Fin R := (qR 40)
    let rI : Fin R := (qR 41); let rJ : Fin R := (qR 42)
    let rHit : Fin R := ⟨43 + 2 * k, lt_quadBankSize (by omega)⟩
    ∃ b9 : Data R,
      ExecWithin w
        (.branch (.lt rZero rTmp2)
          (.seq (.op (.bin .mul rVIdx rI3 rDimR)) <|
           .seq (.op (.bin .add rVIdx rVIdx rJ)) <|
           .seq (quadLoadTupleCode F k a3 2 k (by have := ha.2.2.2; omega) rOut) <|
           .seq (quadCrossEdgeCode F k a1 a3 ha.1 ha.2.2.1 (by have := ha.2.2.2; omega)
             (by have := ha.2.2.2; omega) rW13) <|
           .branch (.eq rOut rOne) (.op (.const rHit 1)) (.op (.copy rTmp2 rTmp2)))
          (.op (.copy rTmp2 rTmp2))) b8 b9 (12 * k * k + 2 * k + 54) ∧
      b9.mem = xmem ∧ b9.regs rI = i ∧ b9.regs rJ = j ∧
      b9.regs rValR = v1 (box.1 * p + i) ∧
      (∀ u : Fin a1, b9.regs ⟨43 + u.val, lt_quadBankSize (by
        have := ha.2.2.2; have := u.isLt; omega)⟩ = decodeBaseVec P a1 (c1 (box.1 * p + i)) u) ∧
      b9.regs rHit ≤ 1 ∧
      (b9.regs rHit = 1 ↔ (b8.regs rHit = 1 ∨
        ∃ l < q,
          quadCrossEdgeInd Φ P a1 a2 ha.1 ha.2.1 c1 v1 c2 v2 w12 (box.1 * p + i)
            (box.2.1 * q + l) = 1 ∧
          quadCrossEdgeInd Φ P a2 a3 ha.2.1 ha.2.2.1 c2 v2 c3 v3 w23 (box.2.1 * q + l)
            (box.2.2 * r + j) = 1 ∧
          quadCrossEdgeInd Φ P a1 a3 ha.1 ha.2.2.1 c1 v1 c3 v3 w13 (box.1 * p + i)
            (box.2.2 * r + j) = 1)) ∧
      ∀ reg : Fin R, reg.val < 26 ∨ reg.val ∈ ({35, 36, 37, 38, 39, 40} : Finset ℕ) →
        b9.regs reg = b8.regs reg := by
  intro R sl a1 a2 a3 ha p q r c1 v1 c2 v2 c3 v3
    rW13 rOne rZero rValR rOut rVIdx rTmp2 rI3 rDimR rI rJ rHit
  obtain ⟨ha1, ha2, ha3, hasum⟩ := ha
  have hP_pos : 0 < P := by rw [hstat.dyadic_bounds.2.1]; exact Nat.two_pow_pos D
  have hPa_le : ∀ e ≤ k, P ^ e ≤ P ^ k := fun e he ↦ Nat.pow_le_pow_right hP_pos he
  have hb : ∀ u ≤ oddStart + 2 * sl.totalSlots + 4 * (Φ.n + 1) ^ 2 + 32 * k * k * F.length +
      16 * k * k * Φ.constraints.length + P ^ k + P + 40, Fits w u := fun _ hu ↦ hfit.of_le hu
  have hcs13 : quadCrossShift F a1 a3 ≤ 32 * k * k * F.length := by
    rw [quadCrossShift_eq]
    have h1 : a1 * a3 ≤ k * k := Nat.mul_le_mul (by omega) (by omega)
    clear * - h1; nlinarith
  have h16_a13 : 16 * a1 * a3 * Φ.constraints.length ≤ 16 * k * k * Φ.constraints.length := by
    have h1 : a1 * a3 ≤ k * k := Nat.mul_le_mul (by omega) (by omega)
    clear * - h1; nlinarith
  let Keep (reg : Fin R) : Prop :=
    reg.val < 26 ∨ reg.val ∈ ({35, 36, 37, 38, 39, 40} : Finset ℕ)
  have hKeep_ne : ∀ {reg : Fin R}, Keep reg →
      reg ≠ rHit ∧ reg ≠ rOut ∧ reg ≠ rVIdx ∧ reg ≠ rTmp2 ∧
      reg.val ∉ ({27, 28, 29, 30, 31, 32, 33, 34} : Finset ℕ) ∧
      reg.val ∉ ({29, 30, 31, 32, 34} : Finset ℕ) ∧
      (∀ u : Fin a3, reg.val ≠ 43 + k + u.val) := by
    intro reg hK
    have hrg : reg.val < 26 ∨ (35 ≤ reg.val ∧ reg.val ≤ 40) := by
      rcases hK with h1 | h2
      · exact Or.inl h1
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h2; omega
    refine ⟨finR_ne (by dsimp only [rHit]; omega),
      finR_ne (by simp only [rOut]; omega),
      finR_ne (by simp only [rVIdx]; omega),
      finR_ne (by simp only [rTmp2]; omega),
      fun hm ↦ ?_, fun hm ↦ ?_, fun u ↦ by omega⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega
  have hv1_lt : box.1 * p + i < P ^ a1 := by
    have : (box.1 + 1) * p = box.1 * p + p := by ring
    dsimp only [a1, p] at this hi_lt ⊢; omega
  have hv3_lt : box.2.2 * r + j < P ^ a3 := by
    have : (box.2.2 + 1) * r = box.2.2 * r + r := by ring
    dsimp only [a3, r] at this hj_lt ⊢; omega
  by_cases hc_pos : 0 < cVal
  · have hcond : Cond.Holds (.lt rZero rTmp2) b8 := by
      rw [Cond.holds_lt, hr_0, hb8_tmp2]; exact hc_pos
    let d1 := b8.set rVIdx (box.2.2 * r); let d2 := d1.set rVIdx (box.2.2 * r + j)
    have ed1 : ExecWithin w (.op (.bin .mul rVIdx rI3 rDimR)) b8 d1 1 :=
      exec_bin_pa .mul rVIdx rI3 rDimR b8 (box.2.2 * r)
        (by rw [BinOp.eval, hr_i3, hr_dr]) (hb _ (by have := hPa_le a3 (by omega); omega))
    have ed2 : ExecWithin w (.op (.bin .add rVIdx rVIdx rJ)) d1 d2 1 :=
      exec_bin_pa .add rVIdx rVIdx rJ d1 (box.2.2 * r + j)
        (by simp [d1, rVIdx, rJ, Fin.ext_iff, hb8_j, BinOp.eval])
        (hb _ (by have := hPa_le a3 (by omega); omega))
    have hd2_k : ∀ reg : Fin R, Keep reg → d2.regs reg = b8.regs reg := fun reg hK ↦ by
      simp [d2, d1, Function.update_of_ne (hKeep_ne hK).2.2.1]
    have hd2_vidx : d2.regs rVIdx = box.2.2 * r + j := by simp [d2]
    have hd2_m : d2.mem = xmem := hb8_m
    obtain ⟨d3, ed3, hd3_m, hd3_v3, hd3_t3, hd3_f⟩ :=
      exec_quadLoadTupleCode (a := a3) (w := w) 2 k (by omega) rOut (Or.inr rfl) Φ d2
        (hd2_m ▸ hstat)
        ((hd2_k (qR 4) (Or.inl qd)).trans hr_n) ((hd2_k (qR 6) (Or.inl qd)).trans hr_os)
        ((hd2_k (qR 11) (Or.inl qd)).trans hr_p) ((hd2_k (qR 20) (Or.inl qd)).trans hr_n1)
        ((hd2_k (qR 21) (Or.inl qd)).trans hr_n2) ((hd2_k (qR 22) (Or.inl qd)).trans hr_n3)
        ((hd2_k (qR 24) (Or.inl qd)).trans hr_1)
        (by rw [hd2_vidx]; exact hv3_lt)
        (by rw [hd2_vidx, hd2_m]
            exact hstatic_fits _
              (by simp [a3] at hv3_lt ⊢; omega))
        (hb _ (by dsimp only [sl]; omega))
    rw [hd2_vidx, hd2_m] at hd3_v3 hd3_t3
    have hd3_v3' : d3.regs rOut = v3 (box.2.2 * r + j) := hd3_v3
    have hd3_t3' : ∀ u : Fin a3,
        d3.regs ⟨43 + k + u.val, lt_quadBankSize (by omega)⟩ =
          decodeBaseVec P a3 (c3 (box.2.2 * r + j)) u := hd3_t3
    have hd3_k : ∀ reg : Fin R, Keep reg → d3.regs reg = b8.regs reg := fun reg hK ↦
      (hd3_f reg (hKeep_ne hK).2.1 (hKeep_ne hK).2.2.2.2.2.1
        (hKeep_ne hK).2.2.2.2.2.2).trans (hd2_k reg hK)
    have hd3_v1 : d3.regs rValR = v1 (box.1 * p + i) := by
      rw [hd3_f rValR (finR_ne) qd (fun u ↦ by simp only [rValR]; omega)]
      simp only [d2, d1, Data.set_regs, Function.update_of_ne (finR_ne : rValR ≠ rVIdx)]
      exact hb8_v1
    have hd3_t1 : ∀ u : Fin a1,
        d3.regs ⟨43 + u.val, lt_quadBankSize (by omega)⟩ =
          decodeBaseVec P a1 (c1 (box.1 * p + i)) u := fun u ↦ by
      rw [hd3_f _ (finR_ne (by simp only [rOut]; omega))
        (by intro hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega)
        (fun u' ↦ by dsimp only; have := u.isLt; omega)]
      simp only [d2, d1, Data.set_regs,
        Function.update_of_ne (finR_ne (by simp only [rVIdx]; omega) :
          (⟨43 + u.val, lt_quadBankSize (by omega)⟩ : Fin R) ≠ rVIdx)]
      exact hb8_t1 u
    have hval1_bd : d3.regs rValR = 1 →
        ∀ u : Fin a1, d3.regs ⟨43 + u.val, lt_quadBankSize (by omega)⟩ < Φ.n := fun hv u ↦ by
      rw [hd3_v1] at hv; rw [hd3_t1 u]; exact (hstat.sorted1.sound_valid _ hv1_lt hv).1 u
    have hval3_bd : d3.regs rOut = 1 →
        ∀ u : Fin a3, d3.regs ⟨43 + k + u.val, lt_quadBankSize (by omega)⟩ < Φ.n := fun hv u ↦ by
      rw [hd3_v3'] at hv; rw [hd3_t3' u]; exact (hstat.sorted3.sound_valid _ hv3_lt hv).1 u
    obtain ⟨d4, ed4, hd4_m, hd4_out, hd4_f⟩ :=
      exec_quadCrossEdgeCode (w := w) har ha1 ha3 (by omega) (by omega) rW13 qd
        Φ oddStart d3
        ((hd3_k (qR 4) (Or.inl qd)).trans hr_n) ((hd3_k (qR 6) (Or.inl qd)).trans hr_os)
        ((hd3_k (qR 24) (Or.inl qd)).trans hr_1)
        (fun addr ha ↦ by rw [hd3_m, hd2_m]; exact hstat.posCell_eq addr ha)
        (fun addr ha ↦ by rw [hd3_m, hd2_m]; exact hstat.negCell_eq addr ha)
        hval1_bd hval3_bd (hb _ (by dsimp only [sl, a1, a3] at hcs13 h16_a13 ⊢; omega))
    have hd4_out_eq : d4.regs rOut =
        quadCrossEdgeInd Φ P a1 a3 ha1 ha3 c1 v1 c3 v3 w13 (box.1 * p + i) (box.2.2 * r + j) := by
      rw [hd4_out]
      have hvalid1 : v1 (box.1 * p + i) = 1 →
          ∀ u : Fin a1, decodeBaseVec P a1 (c1 (box.1 * p + i)) u < Φ.n :=
        fun hv ↦ (hstat.sorted1.sound_valid _ hv1_lt hv).1
      have hvalid3 : v3 (box.2.2 * r + j) = 1 →
          ∀ u : Fin a3, decodeBaseVec P a3 (c3 (box.2.2 * r + j)) u < Φ.n :=
        fun hv ↦ (hstat.sorted3.sound_valid _ hv3_lt hv).1
      rw [← quadCrossEdgeInd_eq_decide Φ P a1 a3 ha1 ha3 c1 v1 c3 v3 w13 _ _ hvalid1 hvalid3]
      have htw : d3.regs rW13 = w13 := (hd3_k rW13 (Or.inl qd)).trans hr_w13
      refine dec_ite_congr ⟨?_, ?_⟩
      · rintro ⟨hvR, hvS, hlt, hcw⟩
        refine ⟨hd3_v1 ▸ hvR, hd3_v3' ▸ hvS, ?_, ?_⟩
        · have hR := hd3_t1 ⟨a1 - 1, by omega⟩; have hS := hd3_t3' ⟨0, by omega⟩
          exact Fin.lt_def.mpr (lt_of_eq_of_lt hR.symm (lt_of_lt_of_eq (Fin.lt_def.mp hlt) hS))
        · rw [← htw, ← hcw]
          exact congrArg₂ (quadCrossWeight Φ)
            (funext fun u ↦ Fin.ext (hd3_t1 u).symm) (funext fun u ↦ Fin.ext (hd3_t3' u).symm)
      · rintro ⟨hvR, hvS, hlt, hcw⟩
        refine ⟨hd3_v1.symm ▸ hvR, hd3_v3'.symm ▸ hvS, ?_, ?_⟩
        · have hR := hd3_t1 ⟨a1 - 1, by omega⟩; have hS := hd3_t3' ⟨0, by omega⟩
          exact Fin.lt_def.mpr (lt_of_eq_of_lt hR (lt_of_lt_of_eq (Fin.lt_def.mp hlt) hS.symm))
        · rw [htw, ← hcw]
          exact congrArg₂ (quadCrossWeight Φ)
            (funext fun u ↦ Fin.ext (hd3_t1 u)) (funext fun u ↦ Fin.ext (hd3_t3' u))
    have hd4_k : ∀ reg : Fin R, Keep reg → d4.regs reg = b8.regs reg := fun reg hK ↦
      (hd4_f reg (hKeep_ne hK).2.2.2.2.1).trans (hd3_k reg hK)
    have hHit_ns1 : rHit.val ∉ ({27, 28, 29, 30, 31, 32, 33, 34} : Finset ℕ) := by
      intro hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      dsimp only [rHit] at hm; omega
    have hHit_ns2 : rHit.val ∉ ({29, 30, 31, 32, 34} : Finset ℕ) := by
      intro hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      dsimp only [rHit] at hm; omega
    have hd4_hit : d4.regs rHit = b8.regs rHit := by
      rw [hd4_f rHit hHit_ns1,
        hd3_f rHit (finR_ne (by simp only [rHit, rOut]; omega)) hHit_ns2
          (fun u ↦ by dsimp only [rHit]; have := u.isLt; omega)]
      simp only [d2, d1, Data.set_regs,
        Function.update_of_ne (finR_ne (by simp only [rHit, rVIdx]; omega) :
          rHit ≠ rVIdx)]
    have hd4_i : d4.regs rI = i := by
      rw [hd4_f rI qd, hd3_f rI (finR_ne) qd (fun u ↦ by simp only [rI]; omega)]
      simp only [d2, d1, Data.set_regs, Function.update_of_ne (finR_ne : rI ≠ rVIdx)]; exact hb8_i
    have hd4_j : d4.regs rJ = j := by
      rw [hd4_f rJ qd, hd3_f rJ (finR_ne) qd (fun u ↦ by simp only [rJ]; omega)]
      simp only [d2, d1, Data.set_regs, Function.update_of_ne (finR_ne : rJ ≠ rVIdx)]; exact hb8_j
    have hd4_v1 : d4.regs rValR = v1 (box.1 * p + i) := (hd4_f rValR qd).trans hd3_v1
    have hd4_t1 : ∀ u : Fin a1,
        d4.regs ⟨43 + u.val, lt_quadBankSize (by omega)⟩ =
          decodeBaseVec P a1 (c1 (box.1 * p + i)) u := fun u ↦
      (hd4_f _ (by intro hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                   omega)).trans (hd3_t1 u)
    have ha13_le : a1 * a3 ≤ k * k := Nat.mul_le_mul (by omega) (by omega)
    have h12_13 : 12 * (a1 * a3) ≤ 12 * k * k := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 12 ha13_le
    have ha3_k : a3 ≤ k := by omega
    by_cases he13 : quadCrossEdgeInd Φ P a1 a3 ha1 ha3 c1 v1 c3 v3 w13 (box.1 * p + i)
        (box.2.2 * r + j) = 1
    · have hce : Cond.Holds (.eq rOut rOne) d4 := by
        rw [Cond.holds_eq, hd4_out_eq, he13, hd4_k rOne (Or.inl qd), hr_1]
      let b9 := d4.set rHit 1
      have eb9 := alg_branch_pos (c2 := .op (.copy rTmp2 rTmp2)) hce
        (ExecWithin.const (hb 1 (by omega)) : ExecWithin w _ d4 b9 1)
      have eBr := alg_branch_pos (c2 := .op (.copy rTmp2 rTmp2)) hcond
        (ed1.seq (ed2.seq (ed3.seq (ed4.seq eb9))))
      obtain ⟨l0, hl0, h12, h23⟩ := hprod_pos.mp hc_pos
      refine ⟨b9, eBr.mono (by
          dsimp only [a1, a3] at h12_13 ha3_k ⊢; clear * - h12_13 ha3_k; omega),
        hd4_m.trans (hd3_m.trans hd2_m),
        by simp only [b9, Data.set_regs,
             Function.update_of_ne (finR_ne (by simp only [rHit, rI]; omega) :
               rI ≠ rHit), hd4_i],
        by simp only [b9, Data.set_regs,
             Function.update_of_ne (finR_ne (by simp only [rHit, rJ]; omega) :
               rJ ≠ rHit), hd4_j],
        by simp only [b9, Data.set_regs,
             Function.update_of_ne (finR_ne (by simp only [rHit, rValR]; omega) :
               rValR ≠ rHit), hd4_v1],
        fun u ↦ by
          simp only [b9, Data.set_regs,
            Function.update_of_ne (finR_ne (by dsimp [rHit]; have := u.isLt; omega) :
              (⟨43 + u.val, lt_quadBankSize (by omega)⟩ : Fin R) ≠ rHit), hd4_t1 u],
        by simp [b9],
        by simp only [b9, Data.set_regs, Function.update_self, true_iff]
           exact Or.inr ⟨l0, hl0, h12, h23, he13⟩,
        fun reg hK ↦ by simp [b9, Function.update_of_ne (hKeep_ne hK).1, hd4_k reg hK]⟩
    · have hce : ¬Cond.Holds (.eq rOut rOne) d4 := by
        rw [Cond.holds_eq, hd4_out_eq, hd4_k rOne (Or.inl qd), hr_1]; exact he13
      let b9 := d4.set rTmp2 (d4.regs rTmp2)
      have eb9 := alg_branch_neg (c1 := .op (.const rHit 1)) hce
        (ExecWithin.copy : ExecWithin (B := .standard) w _ d4 b9 1)
      have eBr := alg_branch_pos (c2 := .op (.copy rTmp2 rTmp2)) hcond
        (ed1.seq (ed2.seq (ed3.seq (ed4.seq eb9))))
      refine ⟨b9, eBr.mono (by
          dsimp only [a1, a3] at h12_13 ha3_k ⊢; clear * - h12_13 ha3_k; omega),
        hd4_m.trans (hd3_m.trans hd2_m),
        by simp [b9, Function.update_of_ne (finR_ne : rI ≠ rTmp2), hd4_i],
        by simp [b9, Function.update_of_ne (finR_ne : rJ ≠ rTmp2), hd4_j],
        by simp [b9, Function.update_of_ne (finR_ne : rValR ≠ rTmp2), hd4_v1],
        fun u ↦ by
          simp only [b9, Data.set_regs,
            Function.update_of_ne (finR_ne (by simp only [rTmp2]; omega) :
              (⟨43 + u.val, lt_quadBankSize (by omega)⟩ : Fin R) ≠ rTmp2), hd4_t1 u],
        by simp only [b9, Data.set_regs,
             Function.update_of_ne (finR_ne (by simp only [rHit, rTmp2]; omega) :
               rHit ≠ rTmp2), hd4_hit]; exact hb8_hle,
        by simp only [b9, Data.set_regs,
             Function.update_of_ne (finR_ne (by simp only [rHit, rTmp2]; omega) :
               rHit ≠ rTmp2), hd4_hit]
           exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, _, _, _, h13⟩ ↦ absurd h13 he13⟩,
        fun reg hK ↦ by simp [b9, Function.update_of_ne (hKeep_ne hK).2.2.2.1, hd4_k reg hK]⟩
  · have hcond : ¬Cond.Holds (.lt rZero rTmp2) b8 := by
      rw [Cond.holds_lt, hr_0, hb8_tmp2]; exact hc_pos
    let b9 := b8.set rTmp2 (b8.regs rTmp2)
    have hno : ¬∃ l < q,
        quadCrossEdgeInd Φ P a1 a2 ha1 ha2 c1 v1 c2 v2 w12 (box.1 * p + i)
          (box.2.1 * q + l) = 1 ∧
        quadCrossEdgeInd Φ P a2 a3 ha2 ha3 c2 v2 c3 v3 w23 (box.2.1 * q + l)
          (box.2.2 * r + j) = 1 ∧
        quadCrossEdgeInd Φ P a1 a3 ha1 ha3 c1 v1 c3 v3 w13 (box.1 * p + i)
          (box.2.2 * r + j) = 1 :=
      fun ⟨l0, hl0, h12, h23, _⟩ ↦ hc_pos (hprod_pos.mpr ⟨l0, hl0, h12, h23⟩)
    refine ⟨b9, (alg_branch_neg hcond
      (ExecWithin.copy : ExecWithin (B := .standard) w _ b8 b9 1)).mono (by clear * -; omega),
      hb8_m,
      by simp only [b9, Data.set_regs, Function.update_of_ne (finR_ne : rI ≠ rTmp2)]; exact hb8_i,
      by simp only [b9, Data.set_regs, Function.update_of_ne (finR_ne : rJ ≠ rTmp2)]; exact hb8_j,
      by simp only [b9, Data.set_regs, Function.update_of_ne (finR_ne : rValR ≠ rTmp2)]
         exact hb8_v1,
      fun u ↦ by
        simp only [b9, Data.set_regs,
          Function.update_of_ne (finR_ne (by simp only [rTmp2]; omega) :
            (⟨43 + u.val, lt_quadBankSize (by omega)⟩ : Fin R) ≠ rTmp2)]
        exact hb8_t1 u,
      by simp only [b9, Data.set_regs,
           Function.update_of_ne (finR_ne (by simp only [rHit, rTmp2]; omega) :
             rHit ≠ rTmp2)]
         exact hb8_hle,
      by simp only [b9, Data.set_regs,
           Function.update_of_ne (finR_ne (by simp only [rHit, rTmp2]; omega) :
             rHit ≠ rTmp2)]
         simp [hno],
      fun reg hK ↦ by simp [b9, Function.update_of_ne (hKeep_ne hK).2.2.2.1]⟩

/-- Execution certificate for `quadCheckHitCode`. -/
theorem exec_quadCheckHitCode {F : ConstraintFamily} {k w D P oddStart : ℕ}
    (hk : 3 ≤ k) (har : familyMaxArity F ≤ 2)
    (Φ : CSPInstance F) (x : Data (quadBankSize F k))
    (hstat : QuadStaticTables Φ D P k oddStart x.mem)
    (hstatic_fits : ∀ s < (mkQuadSlots Φ.n Φ.constraints.length P k).prev1,
      Fits w (x.mem (oddStart + 2 * s)))
    (outPtr sNext w12 w23 w13 : ℕ) (box : Box3)
    (hbd1 : (box.1 + 1) * sNext ^ quadA1 k ≤ P ^ quadA1 k)
    (hbd3 : (box.2.2 + 1) * sNext ^ quadA3 k ≤ P ^ quadA3 k)
    (hr_sub : x.regs (qR 0) = outPtr)
    (hr_n : x.regs (qR 4) = Φ.n) (hr_os : x.regs (qR 6) = oddStart)
    (hr_p : x.regs (qR 11) = P) (hr_w13 : x.regs (qR 15) = w13)
    (hr_n1 : x.regs (qR 20) = P ^ quadA1 k)
    (hr_n2 : x.regs (qR 21) = P ^ quadA2 k)
    (hr_n3 : x.regs (qR 22) = P ^ quadA3 k)
    (hr_1 : x.regs (qR 24) = 1) (hr_0 : x.regs (qR 25) = 0)
    (hr_i1 : x.regs (qR 35) = box.1) (hr_i3 : x.regs (qR 37) = box.2.2)
    (hr_dp : x.regs (qR 38) = sNext ^ quadA1 k)
    (hr_dr : x.regs (qR 40) = sNext ^ quadA3 k)
    (hprod :
      let M := quadChildMat Φ P k oddStart hk x.mem box sNext w12 w23
      let p := sNext ^ quadA1 k; let r := sNext ^ quadA3 k
      ∀ (i : ℕ) (hi : i < p) (j : ℕ) (hj : j < r),
        x.mem (2 * (outPtr + 3 + i * (r + 1) + j)) =
          ∑ l : Fin M.q, M.matA ⟨i, Nat.lt_succ_of_lt hi⟩ l *
            M.matB l ⟨j, Nat.lt_succ_of_lt hj⟩)
    (hfit_out : Fits w (2 * (outPtr + 3 + sNext ^ quadA1 k * (sNext ^ quadA3 k + 1) +
      sNext ^ quadA3 k)))
    (hfit : Fits w (oddStart + 2 * (mkQuadSlots Φ.n Φ.constraints.length P k).totalSlots +
      4 * (Φ.n + 1) ^ 2 + 32 * k * k * F.length + 16 * k * k * Φ.constraints.length +
      P ^ k + P + 40)) :
    let R := quadBankSize F k
    let p := sNext ^ quadA1 k; let r := sNext ^ quadA3 k
    let C_in := 12 * k * k + 2 * k + 65
    ∃ y : Data R,
      ExecWithin w (quadCheckHitCode F k hk) x y (p * (r * C_in + 2 * k + 30) + 10) ∧
      y.mem = x.mem ∧
      y.regs ⟨43 + 2 * k, lt_quadBankSize (by omega)⟩ =
        (if (Classical.propDecidable (quadBoxHasTri Φ P k oddStart hk x.mem box sNext w12 w23
          w13)).decide then 1 else 0) ∧
      ∀ reg : Fin R, reg.val < 26 ∨ reg.val ∈ ({35, 36, 37, 38, 39, 40} : Finset ℕ) →
        y.regs reg = x.regs reg := by
  intro R p r C_in
  let sl := mkQuadSlots Φ.n Φ.constraints.length P k
  let a1 := quadA1 k; let a2 := quadA2 k; let a3 := quadA3 k
  obtain ⟨ha1, ha2, ha3, hasum⟩ := quadA_pos_and_sum hk
  let q := sNext ^ a2
  let c1 (v : ℕ) := x.mem (oddStart + 2 * (sl.code1 + v))
  let v1 (v : ℕ) := x.mem (oddStart + 2 * (sl.val1 + v))
  let c2 (v : ℕ) := x.mem (oddStart + 2 * (sl.code2 + v))
  let v2 (v : ℕ) := x.mem (oddStart + 2 * (sl.val2 + v))
  let c3 (v : ℕ) := x.mem (oddStart + 2 * (sl.code3 + v))
  let v3 (v : ℕ) := x.mem (oddStart + 2 * (sl.val3 + v))
  have hP_pos : 0 < P := by rw [hstat.dyadic_bounds.2.1]; exact Nat.two_pow_pos D
  have hPa_le : ∀ e ≤ k, P ^ e ≤ P ^ k := fun e he ↦ Nat.pow_le_pow_right hP_pos he
  have hb : ∀ u ≤ oddStart + 2 * sl.totalSlots + 4 * (Φ.n + 1) ^ 2 + 32 * k * k * F.length +
      16 * k * k * Φ.constraints.length + P ^ k + P + 40, Fits w u := fun _ hu ↦ hfit.of_le hu
  have hbo : ∀ u ≤ 2 * (outPtr + 3 + p * (r + 1) + r), Fits w u :=
    fun _ hu ↦ hfit_out.of_le hu
  have hcs13 : quadCrossShift F a1 a3 ≤ 32 * k * k * F.length := by
    rw [quadCrossShift_eq]
    have h1 : a1 * a3 ≤ k * k := Nat.mul_le_mul (by omega) (by omega)
    clear * - h1; nlinarith
  have h16_a13 : 16 * a1 * a3 * Φ.constraints.length ≤ 16 * k * k * Φ.constraints.length := by
    have h1 : a1 * a3 ≤ k * k := Nat.mul_le_mul (by omega) (by omega)
    clear * - h1; nlinarith
  let rSubRes : Fin R := (qR 0); let rW13 : Fin R := (qR 15)
  let rOne : Fin R := (qR 24); let rZero : Fin R := (qR 25)
  let rValR : Fin R := (qR 26); let rOut : Fin R := (qR 27)
  let rVIdx : Fin R := (qR 28); let rTmp2 : Fin R := (qR 29)
  let rI1 : Fin R := (qR 35); let rI3 : Fin R := (qR 37)
  let rDimP : Fin R := (qR 38); let rDimR : Fin R := (qR 40)
  let rI : Fin R := (qR 41); let rJ : Fin R := (qR 42)
  let rHit : Fin R := ⟨43 + 2 * k, lt_quadBankSize (by omega)⟩
  let Keep (reg : Fin R) : Prop :=
    reg.val < 26 ∨ reg.val ∈ ({35, 36, 37, 38, 39, 40} : Finset ℕ)
  have hKeep_ne : ∀ {reg : Fin R}, Keep reg →
      reg ≠ rHit ∧ reg ≠ rI ∧ reg ≠ rJ ∧ reg ≠ rValR ∧ reg ≠ rOut ∧ reg ≠ rVIdx ∧ reg ≠ rTmp2 := by
    intro reg hK
    have hne : reg.val ≠ 43 + 2 * k ∧ reg.val ≠ 41 ∧ reg.val ≠ 42 ∧ reg.val ≠ 26 ∧
        reg.val ≠ 27 ∧ reg.val ≠ 28 ∧ reg.val ≠ 29 := by
      rcases hK with h1 | h2
      · omega
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h2; omega
    exact ⟨finR_ne hne.1, finR_ne hne.2.1, finR_ne hne.2.2.1, finR_ne hne.2.2.2.1,
      finR_ne hne.2.2.2.2.1, finR_ne hne.2.2.2.2.2.1, finR_ne hne.2.2.2.2.2.2⟩
  have hKeep_ns : ∀ {reg : Fin R}, Keep reg →
      reg.val ∉ ({27, 28, 29, 30, 31, 32, 33, 34} : Finset ℕ) ∧
      reg.val ∉ ({29, 30, 31, 32, 34} : Finset ℕ) ∧
      (∀ u : Fin a1, reg.val ≠ 43 + 0 + u.val) ∧
      (∀ u : Fin a3, reg.val ≠ 43 + k + u.val) := by
    intro reg hK
    have hr : reg.val < 26 ∨ (35 ≤ reg.val ∧ reg.val ≤ 40) := by
      rcases hK with h1 | h2
      · exact Or.inl h1
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h2; omega
    refine ⟨fun hm ↦ ?_, fun hm ↦ ?_, fun u ↦ by omega, fun u ↦ by omega⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega
  let HasPair (i j : ℕ) : Prop :=
    ∃ l < q,
      quadCrossEdgeInd Φ P a1 a2 ha1 ha2 c1 v1 c2 v2 w12 (box.1 * p + i) (box.2.1 * q + l) = 1 ∧
      quadCrossEdgeInd Φ P a2 a3 ha2 ha3 c2 v2 c3 v3 w23 (box.2.1 * q + l) (box.2.2 * r + j) = 1 ∧
      quadCrossEdgeInd Φ P a1 a3 ha1 ha3 c1 v1 c3 v3 w13 (box.1 * p + i) (box.2.2 * r + j) = 1
  have hprod_pos_iff : ∀ i < p, ∀ j < r,
      0 < x.mem (2 * (outPtr + 3 + i * (r + 1) + j)) ↔
        ∃ l < q,
          quadCrossEdgeInd Φ P a1 a2 ha1 ha2 c1 v1 c2 v2 w12 (box.1 * p + i)
            (box.2.1 * q + l) = 1 ∧
          quadCrossEdgeInd Φ P a2 a3 ha2 ha3 c2 v2 c3 v3 w23 (box.2.1 * q + l)
            (box.2.2 * r + j) = 1 := by
    intro i hi j hj
    rw [hprod i hi j hj, quadChildMat_prod_lt Φ P k oddStart hk x.mem box sNext w12 w23 hi hj]
    constructor
    · intro hpos
      obtain ⟨l, _, hl_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
      have h1_le := quadCrossEdgeInd_le_one Φ P a1 a2 ha1 ha2 c1 v1 c2 v2 w12 (box.1 * p + i)
        (box.2.1 * q + l.val)
      have h2_le := quadCrossEdgeInd_le_one Φ P a2 a3 ha2 ha3 c2 v2 c3 v3 w23 (box.2.1 * q + l.val)
        (box.2.2 * r + j)
      obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hl_pos
      exact ⟨l.val, l.isLt, Nat.le_antisymm h1_le (Nat.pos_of_ne_zero ha),
        Nat.le_antisymm h2_le (Nat.pos_of_ne_zero hb)⟩
    · rintro ⟨l, hl, h1, h2⟩
      have hterm : 1 ≤ quadCrossEdgeInd Φ P a1 a2 ha1 ha2 c1 v1 c2 v2 w12 (box.1 * p + i)
          (box.2.1 * q + l) * quadCrossEdgeInd Φ P a2 a3 ha2 ha3 c2 v2 c3 v3 w23
          (box.2.1 * q + l) (box.2.2 * r + j) := by rw [h1, h2]
      exact lt_of_lt_of_le (by decide)
        (hterm.trans (Finset.single_le_sum (f := fun l' : Fin q ↦
          quadCrossEdgeInd Φ P a1 a2 ha1 ha2 c1 v1 c2 v2 w12 (box.1 * p + i)
            (box.2.1 * q + l'.val) *
          quadCrossEdgeInd Φ P a2 a3 ha2 ha3 c2 v2 c3 v3 w23 (box.2.1 * q + l'.val)
            (box.2.2 * r + j))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨l, hl⟩)))
  let u0 := x.set rHit 0; let u1 := u0.set rI 0
  have eu0 : ExecWithin (B := .standard) w (.op (.const rHit 0)) x u0 1 :=
    ExecWithin.const (fits_zero w)
  have eu1 : ExecWithin (B := .standard) w (.op (.const rI 0)) u0 u1 1 :=
    ExecWithin.const (fits_zero w)
  let OuterInv (s : Data R) : Prop :=
    let i := s.regs rI
    i ≤ p ∧ s.mem = x.mem ∧
    s.regs rHit ≤ 1 ∧
    (s.regs rHit = 1 ↔ ∃ i' < i, ∃ j < r, HasPair i' j) ∧
    ∀ reg : Fin R, Keep reg → s.regs reg = x.regs reg
  have hOuter0 : OuterInv u1 :=
    ⟨by simp [u1], rfl,
      by simp only [u1, u0, Data.set_regs,
           Function.update_of_ne (finR_ne (by simp only [rHit, rI]; omega) :
             rHit ≠ rI), Function.update_self]; decide,
      by simp only [u1, u0, Data.set_regs,
           Function.update_of_ne (finR_ne (by simp only [rHit, rI]; omega) :
             rHit ≠ rI), Function.update_self]; simp,
      fun reg hK ↦ by
        simp [u1, u0, Function.update_of_ne (hKeep_ne hK).2.1,
          Function.update_of_ne (hKeep_ne hK).1]⟩
  have hOuter_step : ∀ s : Data R, OuterInv s → s.regs rI < s.regs rDimP →
      ∃ t : Data R,
        ExecWithin w
          (.seq (.op (.bin .mul rVIdx rI1 rDimP)) <|
           .seq (.op (.bin .add rVIdx rVIdx rI)) <|
           .seq (quadLoadTupleCode F k a1 0 0 (by omega) rValR) <|
           .seq (.op (.const rJ 0)) <|
           .seq (.loop (.lt rJ rDimR)
             (.seq (.op (.bin .add rVIdx rDimR rOne)) <|
              .seq (.op (.bin .mul rVIdx rI rVIdx)) <|
              .seq (.op (.bin .add rVIdx rVIdx rJ)) <|
              .seq (.op (.const rTmp2 3)) <|
              .seq (.op (.bin .add rVIdx rVIdx rTmp2)) <|
              .seq (.op (.bin .add rVIdx rSubRes rVIdx)) <|
              .seq (.op (.bin .add rVIdx rVIdx rVIdx)) <|
              .seq (.op (.load rTmp2 rVIdx)) <|
              .seq (.branch (.lt rZero rTmp2)
                (.seq (.op (.bin .mul rVIdx rI3 rDimR)) <|
                 .seq (.op (.bin .add rVIdx rVIdx rJ)) <|
                 .seq (quadLoadTupleCode F k a3 2 k (by omega) rOut) <|
                 .seq (quadCrossEdgeCode F k a1 a3 ha1 ha3 (by omega) (by omega) rW13) <|
                 .branch (.eq rOut rOne) (.op (.const rHit 1)) (.op (.copy rTmp2 rTmp2)))
                (.op (.copy rTmp2 rTmp2))) <|
              .op (.bin .add rJ rJ rOne))) <|
           .op (.bin .add rI rI rOne)) s t (r * C_in + 2 * k + 28) ∧
        OuterInv t ∧ t.regs rI = s.regs rI + 1 := by
    intro s ⟨hi_le, hs_m, hs_hit_le, hs_hit_iff, hs_keep⟩ hi_lt_reg
    set i := s.regs rI
    have hi_lt : i < p := by rwa [hs_keep rDimP (Or.inr qd), hr_dp] at hi_lt_reg
    have hv1_lt : box.1 * p + i < P ^ a1 := by
      have : (box.1 + 1) * p = box.1 * p + p := by ring
      dsimp only [a1, p] at this hi_lt ⊢; omega
    let a1s := s.set rVIdx (box.1 * p); let a2s := a1s.set rVIdx (box.1 * p + i)
    have ea1 : ExecWithin w (.op (.bin .mul rVIdx rI1 rDimP)) s a1s 1 :=
      exec_bin_pa .mul rVIdx rI1 rDimP s (box.1 * p)
        (by rw [BinOp.eval, hs_keep rI1 (Or.inr qd), hr_i1,
              hs_keep rDimP (Or.inr qd), hr_dp])
        (hb _ (by have := hPa_le a1 (by omega); omega))
    have ea2 : ExecWithin w (.op (.bin .add rVIdx rVIdx rI)) a1s a2s 1 :=
      exec_bin_pa .add rVIdx rVIdx rI a1s (box.1 * p + i)
        (by simp [a1s, rVIdx, rI, Fin.ext_iff, BinOp.eval, i])
        (hb _ (by have := hPa_le a1 (by omega); omega))
    have ha2_k : ∀ reg : Fin R, Keep reg → a2s.regs reg = x.regs reg := fun reg hK ↦ by
      simp [a2s, a1s, Function.update_of_ne (hKeep_ne hK).2.2.2.2.2.1, hs_keep reg hK]
    have ha2_vidx : a2s.regs rVIdx = box.1 * p + i := by simp [a2s]
    have ha2_m : a2s.mem = x.mem := hs_m
    obtain ⟨a3s, ea3, ha3_m, ha3_v1, ha3_t1, ha3_f⟩ :=
      exec_quadLoadTupleCode (a := a1) (w := w) 0 0 (by omega) rValR (Or.inl rfl) Φ a2s
        (ha2_m ▸ hstat)
        ((ha2_k (qR 4) (Or.inl qd)).trans hr_n)
        ((ha2_k (qR 6) (Or.inl qd)).trans hr_os)
        ((ha2_k (qR 11) (Or.inl qd)).trans hr_p)
        ((ha2_k (qR 20) (Or.inl qd)).trans hr_n1)
        ((ha2_k (qR 21) (Or.inl qd)).trans hr_n2)
        ((ha2_k (qR 22) (Or.inl qd)).trans hr_n3)
        ((ha2_k (qR 24) (Or.inl qd)).trans hr_1)
        (by rw [ha2_vidx]; exact hv1_lt)
        (by rw [ha2_vidx, ha2_m]
            exact hstatic_fits _ (by simp [a1] at hv1_lt ⊢; omega))
        (hb _ (by dsimp only [sl]; omega))
    rw [ha2_vidx, ha2_m] at ha3_v1 ha3_t1
    let a4s := a3s.set rJ 0
    have ea4 : ExecWithin (B := .standard) w (.op (.const rJ 0)) a3s a4s 1 :=
      ExecWithin.const (fits_zero w)
    have ha4_k : ∀ reg : Fin R, Keep reg → a4s.regs reg = x.regs reg := fun reg hK ↦ by
      have hnk := hKeep_ne hK
      simp only [a4s, Data.set_regs, Function.update_of_ne hnk.2.2.1]
      exact (ha3_f reg hnk.2.2.2.1 (hKeep_ns hK).2.1 (hKeep_ns hK).2.2.1).trans (ha2_k reg hK)
    have ha4_hit : a4s.regs rHit = s.regs rHit := by
      simp only [a4s, Data.set_regs,
        Function.update_of_ne (finR_ne (by simp only [rHit, rJ]; omega) : rHit ≠ rJ)]
      rw [ha3_f rHit (finR_ne (by simp only [rHit, rValR]; omega))
        (by intro hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; dsimp [rHit] at hm
            omega) (fun u ↦ by dsimp [rHit]; have := u.isLt; omega)]
      simp only [a2s, a1s, Data.set_regs,
        Function.update_of_ne (finR_ne (by simp only [rHit, rVIdx]; omega) :
          rHit ≠ rVIdx)]
    let InnerInv (qS : Data R) : Prop :=
      let j := qS.regs rJ
      j ≤ r ∧ qS.mem = x.mem ∧ qS.regs rI = i ∧
      qS.regs rValR = v1 (box.1 * p + i) ∧
      (∀ u : Fin a1, qS.regs ⟨43 + u.val, lt_quadBankSize (by omega)⟩ =
        decodeBaseVec P a1 (c1 (box.1 * p + i)) u) ∧
      qS.regs rHit ≤ 1 ∧
      (qS.regs rHit = 1 ↔ (s.regs rHit = 1 ∨ ∃ j' < j, HasPair i j')) ∧
      ∀ reg : Fin R, Keep reg → qS.regs reg = x.regs reg
    have hInner0 : InnerInv a4s := by
      refine ⟨by simp [a4s], ha3_m.trans ha2_m, ?_, ?_, ?_, by rw [ha4_hit]; exact hs_hit_le,
        by rw [ha4_hit]; simp [a4s], ha4_k⟩
      · simp only [a4s, Data.set_regs, Function.update_of_ne (finR_ne : rI ≠ rJ)]
        rw [ha3_f rI (finR_ne) qd (fun u ↦ by simp only [rI]; omega)]
        simp [a2s, a1s, rI, rVIdx, Fin.ext_iff, i]
      · simp [a4s, Function.update_of_ne (finR_ne : rValR ≠ rJ), ha3_v1, v1, sl]
      · intro u
        simp only [a4s, Data.set_regs,
          Function.update_of_ne (finR_ne (by simp only [rJ]; omega) :
            (⟨43 + u.val, lt_quadBankSize (by omega)⟩ : Fin R) ≠ rJ)]
        simpa only [Nat.add_zero, c1, quadPartCodeSlot_zero, sl] using ha3_t1 u
    have hInner_step : ∀ qS : Data R, InnerInv qS → qS.regs rJ < qS.regs rDimR →
        ∃ q' : Data R,
          ExecWithin w
            (.seq (.op (.bin .add rVIdx rDimR rOne)) <|
             .seq (.op (.bin .mul rVIdx rI rVIdx)) <|
             .seq (.op (.bin .add rVIdx rVIdx rJ)) <|
             .seq (.op (.const rTmp2 3)) <|
             .seq (.op (.bin .add rVIdx rVIdx rTmp2)) <|
             .seq (.op (.bin .add rVIdx rSubRes rVIdx)) <|
             .seq (.op (.bin .add rVIdx rVIdx rVIdx)) <|
             .seq (.op (.load rTmp2 rVIdx)) <|
             .seq (.branch (.lt rZero rTmp2)
               (.seq (.op (.bin .mul rVIdx rI3 rDimR)) <|
                .seq (.op (.bin .add rVIdx rVIdx rJ)) <|
                .seq (quadLoadTupleCode F k a3 2 k (by omega) rOut) <|
                .seq (quadCrossEdgeCode F k a1 a3 ha1 ha3 (by omega) (by omega) rW13) <|
                .branch (.eq rOut rOne) (.op (.const rHit 1)) (.op (.copy rTmp2 rTmp2)))
               (.op (.copy rTmp2 rTmp2))) <|
             .op (.bin .add rJ rJ rOne)) qS q' (C_in - 2) ∧
          InnerInv q' ∧ q'.regs rJ = qS.regs rJ + 1 := by
      intro qS ⟨hj_le, hq_m, hq_i, hq_v1, hq_t1, hq_hle, hq_hiff, hq_k⟩ hj_lt_reg
      set j := qS.regs rJ
      have hj_lt : j < r := by rwa [hq_k rDimR (Or.inr qd), hr_dr] at hj_lt_reg
      have hcell_le : i * (r + 1) + j ≤ p * (r + 1) + r := by
        clear * - hi_lt hj_lt; nlinarith
      let cVal := x.mem (2 * (outPtr + 3 + i * (r + 1) + j))
      let b1 := qS.set rVIdx (r + 1); let b2 := b1.set rVIdx (i * (r + 1))
      let b3 := b2.set rVIdx (i * (r + 1) + j); let b4 := b3.set rTmp2 3
      let b5 := b4.set rVIdx (i * (r + 1) + j + 3)
      let b6 := b5.set rVIdx (outPtr + (i * (r + 1) + j + 3))
      let b7 := b6.set rVIdx (2 * (outPtr + (i * (r + 1) + j + 3)))
      let b8 := b7.set rTmp2 cVal
      have eb1 : ExecWithin w (.op (.bin .add rVIdx rDimR rOne)) qS b1 1 :=
        exec_bin_pa .add rVIdx rDimR rOne qS (r + 1)
          (by rw [BinOp.eval, hq_k rDimR (Or.inr qd), hr_dr,
                hq_k rOne (Or.inl qd), hr_1]) (hbo _ (by clear * -; omega))
      have eb2 : ExecWithin w (.op (.bin .mul rVIdx rI rVIdx)) b1 b2 1 :=
        exec_bin_pa .mul rVIdx rI rVIdx b1 (i * (r + 1))
          (by simp [b1, rI, rVIdx, Fin.ext_iff, hq_i, BinOp.eval])
          (hbo _ (by clear * - hcell_le; omega))
      have eb3 : ExecWithin w (.op (.bin .add rVIdx rVIdx rJ)) b2 b3 1 :=
        exec_bin_pa .add rVIdx rVIdx rJ b2 (i * (r + 1) + j)
          (by simp [b2, b1, rJ, rVIdx, Fin.ext_iff, BinOp.eval, j])
          (hbo _ (by clear * - hcell_le; omega))
      have eb4 : ExecWithin (B := .standard) w (.op (.const rTmp2 3)) b3 b4 1 :=
        ExecWithin.const (hbo 3 (by omega))
      have eb5 : ExecWithin w (.op (.bin .add rVIdx rVIdx rTmp2)) b4 b5 1 :=
        exec_bin_pa .add rVIdx rVIdx rTmp2 b4 (i * (r + 1) + j + 3)
          (by simp [b4, b3, rVIdx, rTmp2, Fin.ext_iff, BinOp.eval]) (hbo _ (by omega))
      have eb6 : ExecWithin w (.op (.bin .add rVIdx rSubRes rVIdx)) b5 b6 1 :=
        exec_bin_pa .add rVIdx rSubRes rVIdx b5 (outPtr + (i * (r + 1) + j + 3))
          (by rw [BinOp.eval]
              simp only [b5, b4, b3, b2, b1, Data.set_regs, Function.update_self,
                Function.update_of_ne (finR_ne : rSubRes ≠ rVIdx),
                Function.update_of_ne (finR_ne : rSubRes ≠ rTmp2)]
              rw [hq_k rSubRes (Or.inl qd), hr_sub])
          (hbo _ (by clear * - hcell_le; omega))
      have eb7 : ExecWithin w (.op (.bin .add rVIdx rVIdx rVIdx)) b6 b7 1 :=
        exec_bin_pa .add rVIdx rVIdx rVIdx b6 (2 * (outPtr + (i * (r + 1) + j + 3)))
          (by simp [b6, BinOp.eval]; omega) (hbo _ (by omega))
      have eb8 : ExecWithin (B := .standard) w (.op (.load rTmp2 rVIdx)) b7 b8 1 :=
        exec_load_pa rTmp2 rVIdx b7 cVal (by simp [b7, b6, b5, b4, b3, b2, b1, hq_m, cVal]
                                             congr 1; ring)
      have hb8_keep : ∀ reg : Fin R, reg ≠ rVIdx → reg ≠ rTmp2 → b8.regs reg = qS.regs reg :=
        fun reg h28 h29 ↦ by
          simp [b8, b7, b6, b5, b4, b3, b2, b1, Function.update_of_ne h28,
            Function.update_of_ne h29]
      have hb8_keep_x : ∀ reg : Fin R, Keep reg → b8.regs reg = x.regs reg := fun reg hK ↦
        (hb8_keep reg (hKeep_ne hK).2.2.2.2.2.1 (hKeep_ne hK).2.2.2.2.2.2).trans (hq_k reg hK)
      have hb8_hit : b8.regs rHit = qS.regs rHit :=
        hb8_keep rHit (finR_ne (by simp only [rHit, rVIdx]; omega))
          (finR_ne (by simp only [rHit, rTmp2]; omega))
      obtain ⟨b9, eb9, hb9_m, hb9_i, hb9_j, hb9_v1, hb9_t1, hb9_hle, hb9_hiff, hb9_k0⟩ :=
        exec_quadCheckHit_branch (w := w) hk har Φ b8 x.mem hstat hstatic_fits sNext w12 w23 w13
          cVal i j box hbd1 hbd3 hi_lt hj_lt hq_m
          ((hb8_keep_x (qR 4) (Or.inl qd)).trans hr_n)
          ((hb8_keep_x (qR 6) (Or.inl qd)).trans hr_os)
          ((hb8_keep_x (qR 11) (Or.inl qd)).trans hr_p)
          ((hb8_keep_x (qR 15) (Or.inl qd)).trans hr_w13)
          ((hb8_keep_x (qR 20) (Or.inl qd)).trans hr_n1)
          ((hb8_keep_x (qR 21) (Or.inl qd)).trans hr_n2)
          ((hb8_keep_x (qR 22) (Or.inl qd)).trans hr_n3)
          ((hb8_keep_x (qR 24) (Or.inl qd)).trans hr_1)
          ((hb8_keep_x (qR 25) (Or.inl qd)).trans hr_0)
          ((hb8_keep_x (qR 37) (Or.inr qd)).trans hr_i3)
          ((hb8_keep_x (qR 40) (Or.inr qd)).trans hr_dr)
          (by simp [b8, rTmp2])
          ((hb8_keep rI (finR_ne) (finR_ne)).trans hq_i)
          ((hb8_keep rJ (finR_ne) (finR_ne)).trans rfl)
          ((hb8_keep rValR (finR_ne) (finR_ne)).trans hq_v1)
          (fun u ↦ (hb8_keep _ (finR_ne (by simp only [rVIdx]; omega))
            (finR_ne (by simp only [rTmp2]; omega))).trans (hq_t1 u))
          (by rw [hb8_hit]; exact hq_hle)
          (hprod_pos_iff i hi_lt j hj_lt) hfit
      rw [hb8_hit] at hb9_hiff
      have hb9_k : ∀ reg : Fin R, Keep reg → b9.regs reg = x.regs reg := fun reg hK ↦
        (hb9_k0 reg hK).trans (hb8_keep_x reg hK)
      let q' := b9.set rJ (j + 1)
      have eb10 : ExecWithin w (.op (.bin .add rJ rJ rOne)) b9 q' 1 :=
        exec_bin_pa .add rJ rJ rOne b9 (j + 1)
          (by rw [BinOp.eval, hb9_j, hb9_k rOne (Or.inl qd), hr_1])
          (hbo _ (by clear * - hj_lt; omega))
      have eIn := eb1.seq (eb2.seq (eb3.seq (eb4.seq (eb5.seq (eb6.seq (eb7.seq (eb8.seq
        (eb9.seq eb10))))))))
      refine ⟨q', eIn.mono (by dsimp only [C_in]; clear * -; omega),
        ⟨by simp [q']; omega, hb9_m,
         by simp only [q', Data.set_regs, Function.update_of_ne (finR_ne : rI ≠ rJ)]; exact hb9_i,
         by simp only [q', Data.set_regs, Function.update_of_ne (finR_ne : rValR ≠ rJ)]
            exact hb9_v1,
         fun u ↦ by
           simp only [q', Data.set_regs,
             Function.update_of_ne (finR_ne (by simp only [rJ]; omega) :
               (⟨43 + u.val, lt_quadBankSize (by omega)⟩ : Fin R) ≠ rJ)]
           exact hb9_t1 u,
         by simp only [q', Data.set_regs,
              Function.update_of_ne (finR_ne (by simp only [rHit, rJ]; omega) :
                rHit ≠ rJ)]
            exact hb9_hle,
         ?_,
         fun reg hK ↦ by simp [q', Function.update_of_ne (hKeep_ne hK).2.2.1, hb9_k reg hK]⟩,
        by simp [q', j]⟩
      simp only [q', Data.set_regs, Function.update_self,
        Function.update_of_ne (finR_ne (by simp only [rHit, rJ]; omega) : rHit ≠ rJ)]
      rw [hb9_hiff, hq_hiff]
      constructor
      · rintro ((hs1 | ⟨j', hj', hp⟩) | hp)
        · exact Or.inl hs1
        · exact Or.inr ⟨j', Nat.lt_succ_of_lt hj', hp⟩
        · exact Or.inr ⟨j, Nat.lt_succ_self j, hp⟩
      · rintro (hs1 | ⟨j', hj', hp⟩)
        · exact Or.inl (Or.inl hs1)
        · by_cases hjj : j' = j
          · subst hjj; exact Or.inr hp
          · exact Or.inl (Or.inr ⟨j', by omega, hp⟩)
    obtain ⟨a5s, ea5, ha5_inv, ha5_ge⟩ :=
      alg_loop_count1 InnerInv
        (fun qS hq ↦ (hq.2.2.2.2.2.2.2 rDimR (Or.inr qd)).trans hr_dr)
        hInner_step (by simp [a4s]) hInner0
    have ha5_j : a5s.regs rJ = r :=
      le_antisymm ha5_inv.1 (by rwa [(ha5_inv.2.2.2.2.2.2.2 rDimR (Or.inr qd)).trans hr_dr]
        at ha5_ge)
    obtain ⟨_, ha5_m, ha5_i, _, _, ha5_hle, ha5_hiff, ha5_k⟩ := ha5_inv
    rw [ha5_j] at ha5_hiff
    let t := a5s.set rI (i + 1)
    have ea6 : ExecWithin w (.op (.bin .add rI rI rOne)) a5s t 1 :=
      exec_bin_pa .add rI rI rOne a5s (i + 1)
        (by rw [BinOp.eval, ha5_i, ha5_k rOne (Or.inl qd), hr_1])
        (hbo _ (by have h1 : i + 1 ≤ p * (r + 1) := by clear * - hi_lt; nlinarith
                   clear * - h1; omega))
    have eOut := ea1.seq (ea2.seq (ea3.seq (ea4.seq (ea5.seq ea6))))
    refine ⟨t, eOut.mono (by
        have hCin : 2 ≤ C_in := by dsimp only [C_in]; omega
        have ha1_k : a1 ≤ k := by omega
        simp only [a4s, Data.set_regs, Function.update_self, Nat.sub_zero,
          Nat.sub_add_cancel hCin]
        dsimp only [r, a1, a3] at ha1_k ⊢
        clear * - ha1_k; omega),
      ⟨by simp [t]; omega, ha5_m,
       by simp only [t, Data.set_regs,
            Function.update_of_ne (finR_ne (by simp only [rHit, rI]; omega) :
              rHit ≠ rI)]
          exact ha5_hle,
       ?_,
       fun reg hK ↦ by simp [t, Function.update_of_ne (hKeep_ne hK).2.1, ha5_k reg hK]⟩,
      by simp [t, i]⟩
    simp only [t, Data.set_regs, Function.update_self,
      Function.update_of_ne (finR_ne (by simp only [rHit, rI]; omega) : rHit ≠ rI),
      ha5_hiff, hs_hit_iff]
    constructor
    · rintro (⟨i', hi', j', hj', hp⟩ | ⟨j', hj', hp⟩)
      · exact ⟨i', Nat.lt_succ_of_lt hi', j', hj', hp⟩
      · exact ⟨i, Nat.lt_succ_self i, j', hj', hp⟩
    · rintro ⟨i', hi', j', hj', hp⟩
      by_cases hii : i' = i
      · subst hii; exact Or.inr ⟨j', hj', hp⟩
      · exact Or.inl ⟨i', by omega, j', hj', hp⟩
  obtain ⟨y, ey, hy_inv, hy_ge⟩ :=
    alg_loop_count1 OuterInv (fun s hs ↦ (hs.2.2.2.2 rDimP (Or.inr qd)).trans hr_dp)
      hOuter_step (by simp [u1]) hOuter0
  have hy_i : y.regs rI = p :=
    le_antisymm hy_inv.1 (by rwa [(hy_inv.2.2.2.2 rDimP (Or.inr qd)).trans hr_dp] at hy_ge)
  obtain ⟨_, hy_m, hy_hle, hy_hiff, hy_k⟩ := hy_inv
  rw [hy_i] at hy_hiff
  have hiff_tri : (∃ i' < p, ∃ j < r, HasPair i' j) ↔
      quadBoxHasTri Φ P k oddStart hk x.mem box sNext w12 w23 w13 := by
    dsimp only [HasPair, quadBoxHasTri]
    exact ⟨fun ⟨i', hi', j, hj, l, hl, h1, h2, h3⟩ ↦ ⟨i', hi', l, hl, j, hj, h1, h2, h3⟩,
      fun ⟨i', hi', l, hl, j, hj, h1, h2, h3⟩ ↦ ⟨i', hi', j, hj, l, hl, h1, h2, h3⟩⟩
  refine ⟨y, (eu0.seq (eu1.seq ey)).mono (by
      simp only [u1, Data.set_regs, Function.update_self, Nat.sub_zero]
      have h30 : r * C_in + 2 * k + 28 + 2 = r * C_in + 2 * k + 30 := by omega
      rw [h30]; dsimp only [p, a1]; clear * -; omega), hy_m, ?_, hy_k⟩
  cases Classical.propDecidable (quadBoxHasTri Φ P k oddStart hk x.mem box sNext w12 w23 w13) with
  | isTrue ht => exact hy_hiff.mpr (hiff_tri.mpr ht)
  | isFalse hnt =>
    have hne1 : y.regs rHit ≠ 1 := fun h1 ↦ hnt (hiff_tri.mp (hy_hiff.mp h1))
    change y.regs rHit = 0
    clear * - hy_hle hne1; omega

end Papers.arxiv_2505_17314

end
