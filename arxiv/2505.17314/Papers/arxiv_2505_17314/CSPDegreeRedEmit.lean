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


public import Papers.arxiv_2505_17314.CSPDegreeRedComb

import CslibFrontier.Computability.WordRAM.CountingLoop
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Word-RAM Emitter for the Degree-Reduction Instance (`degRedEmitCode`)

Defines `degRedEmitCode` and proves `exec_degRedEmitCode` under standard Lean axioms, emitting the
flat encoding `encodeCSPInstance (degRedInstance ...)` in `O(m' + n)` Word-RAM steps.
-/

public section

namespace Papers.arxiv_2505_17314

open Cslib Cslib.WordRAM Finset PaperLib PaperLib.BooleanFunction

private def degRedPreCode (r₀ idx₀Val C_scale C_out : ℕ) : Code .standard 20 :=
  .seq (.op (.const 10 1)) <|
  .seq (.op (.load 0 10)) <|
  .seq (.op (.const 18 2)) <|
  .seq (.op (.load 1 18)) <|
  .seq (.op (.const 18 4)) <|
  .seq (.op (.bin .mul 2 18 1)) <|
  .seq (.op (.bin .add 2 2 18)) <|
  .seq (.op (.const 13 idx₀Val)) <|
  .seq (.op (.const 18 C_scale)) <|
  .seq (.op (.bin .mul 15 18 0)) <|
  .seq (.op (.bin .div 12 1 0)) <|
  .seq (.op (.bin .add 12 12 10)) <|
  .seq (.op (.const 18 8)) <|
  .seq (.op (.bin .mul 12 18 12)) <|
  .seq (.op (.const 18 C_out)) <|
  .seq (.op (.bin .mul 14 18 0)) <|
  .seq (.op (.bin .mul 16 14 12)) <|
  .seq (.op (.bin .add 16 1 16)) <|
  .seq (.op (.const 18 (r₀ + 1))) <|
  .seq (.op (.bin .mul 17 16 18)) <|
  .seq (.op (.const 18 2)) <|
  .seq (.op (.bin .add 17 18 17)) <|
  .seq (.op (.store 2 17)) <|
  .seq (.op (.bin .add 3 2 10)) <|
  .seq (.op (.store 3 15)) <|
  .seq (.op (.bin .add 3 3 10)) <|
  .seq (.op (.store 3 16)) <|
  .seq (.op (.bin .add 3 3 10)) <|
  .op (.const 9 0)

/-- `Code .standard 20` emitter producing `encodeCSPInstance (degRedInstance ...)` at register `2`
with dirty-memory bound at register `19` whenever `2 * k ≤ Φ'.n`. -/
def degRedEmitCode {F : ConstraintFamily} (idx₀ : Fin F.length)
    (S₀ : Finset (Fin (F[idx₀]).arity)) (σ : S₀ → Fin 3)
    (A : Finset (Fin (F[idx₀]).arity)) (k : ℕ) : Code .standard 20 :=
  let r₀ := (F[idx₀]).arity
  let φ := (F[idx₀]).pred
  let zt := φ (fun _ ↦ false)
  let C_scale : ℕ := if zt then 2 else 5
  let C_out : ℕ := if zt then k else 3
  -- Registers (`R = 20`):
  -- `0 = n`, `1 = m'`, `2 = outBase`, `3 = outPtr`, `4 = x₀`, `5 = x₁`, `6 = x₂`, `7 = rPin/rU`,
  -- `8 = rV`, `9 = rQ/rT`, `10 = 1`, `11 = rRep`, `12 = rW`, `13 = rIdx0`, `14 = rOuterLim`,
  -- `15 = rN_out`, `16 = rM_out`, `17 = rAddr`, `18 = rTmp`, `19 = rBound`
  let xReg : Fin 3 → Fin 20
    | ⟨0, _⟩ => 4
    | ⟨1, _⟩ => 5
    | ⟨2, _⟩ => 6
  let src1 (i : ℕ) : Fin 20 :=
    match i with
    | 0 => 13
    | j + 1 =>
      if hj : j < r₀ then
        if hS : (⟨j, hj⟩ : Fin r₀) ∈ S₀ then xReg (σ ⟨⟨j, hj⟩, hS⟩) else 7
      else 13
  let src2 (i : ℕ) : Fin 20 :=
    match i with
    | 0 => 13
    | j + 1 =>
      if hj : j < r₀ then
        if (⟨j, hj⟩ : Fin r₀) ∈ A then 7 else 8
      else 13
  let b1Body : Code .standard 20 :=
    .seq (.op (.const 18 4)) <|
    .seq (.op (.bin .mul 17 18 9)) <|
    .seq (.op (.bin .add 17 17 18)) <|
    .seq (.op (.load 4 17)) <|
    .seq (.op (.bin .add 17 17 10)) <|
    .seq (.op (.load 5 17)) <|
    .seq (.op (.bin .add 17 17 10)) <|
    .seq (.op (.load 6 17)) <|
    .seq (.op (.bin .mod 7 9 0)) <|
    .seq (.op (.bin .add 7 0 7)) <|
    .seq (storeTupleCode 3 10 src1 (r₀ + 1)) <|
    .op (.bin .add 9 9 10)
  let computeUV : Code .standard 20 :=
    if zt then
      .seq (.op (.const 18 k)) <|
      .seq (.op (.bin .div 17 9 18)) <|
      .seq (.op (.bin .mod 8 9 18)) <|
      .seq (.op (.bin .add 7 0 17)) <|
      .seq (.op (.bin .add 8 17 8)) <|
      .seq (.op (.bin .add 8 8 10)) <|
      .seq (.op (.bin .mod 8 8 0)) <|
      .op (.bin .add 8 0 8)
    else
      .seq (.op (.const 18 3)) <|
      .seq (.op (.bin .div 7 9 18)) <|
      .seq (.op (.bin .add 8 0 0)) <|
      .op (.bin .add 8 8 9)
  let repBody : Code .standard 20 :=
    .seq (storeTupleCode 3 10 src2 (r₀ + 1)) <|
    .op (.bin .add 11 11 10)
  let b2Body : Code .standard 20 :=
    .seq computeUV <|
    .seq (.op (.const 11 0)) <|
    .seq (.loop (.lt 11 12) repBody) <|
    .op (.bin .add 9 9 10)
  .seq (degRedPreCode r₀ idx₀.val C_scale C_out) <|
  .seq (.loop (.lt 9 1) b1Body) <|
  .seq (.op (.const 9 0)) <|
  .seq (.loop (.lt 9 14) b2Body) <|
  .seq (.op (.const 18 2)) <|
  .op (.bin .add 19 3 18)

private def degRedWord1 {F : ConstraintFamily} (idx₀ : Fin F.length)
    (S₀ : Finset (Fin (F[idx₀]).arity)) (σ : S₀ → Fin 3)
    (Φ' : CSPInstance [ConstraintPred.mk 3
      (fun y ↦ (F[idx₀]).pred (fun j ↦ if hj : j ∈ S₀ then y (σ ⟨j, hj⟩) else false))])
    (q : ℕ) (hq : q < Φ'.constraints.length) (i : ℕ) : ℕ :=
  let r₀ := (F[idx₀]).arity
  let φ' : (Fin 3 → Bool) → Bool :=
    fun y ↦ (F[idx₀]).pred (fun j ↦ if hj : j ∈ S₀ then y (σ ⟨j, hj⟩) else false)
  match i with
  | 0 => idx₀.val
  | j + 1 =>
    if hj : j < r₀ then
      if hS : (⟨j, hj⟩ : Fin r₀) ∈ S₀ then
        (small_cVar φ' (Φ'.constraints[q]'hq) (σ ⟨⟨j, hj⟩, hS⟩)).val
      else Φ'.n + q % Φ'.n
    else idx₀.val

private def degRedWord2 {F : ConstraintFamily} (idx₀ : Fin F.length)
    (A : Finset (Fin (F[idx₀]).arity)) (k n t i : ℕ) : ℕ :=
  let r₀ := (F[idx₀]).arity
  let zt := (F[idx₀]).pred (fun _ ↦ false)
  match i with
  | 0 => idx₀.val
  | j + 1 =>
    if hj : j < r₀ then
      if (⟨j, hj⟩ : Fin r₀) ∈ A then (degRedUV zt k n t).1 else (degRedUV zt k n t).2
    else idx₀.val

private lemma degRed_init_get_var {φ' : (Fin 3 → Bool) → Bool}
    (Φ' : CSPInstance [ConstraintPred.mk 3 φ'])
    (q : ℕ) (hq : q < Φ'.constraints.length) (j : Fin 3) :
    (Data.init (encodeCSPInstance Φ') : Data 20).mem (4 * q + 4 + j.val) =
      (small_cVar φ' (Φ'.constraints[q]'hq) j).val := by
  rw [show 4 * q + 4 + j.val = (3 + 4 * q + j.val) + 1 from by omega,
    Data.init_mem_succ, List.getD_eq_getElem?_getD]
  have hflat : (Φ'.constraints.flatMap fun c ↦
      c.predIdx.val :: List.ofFn (fun i : Fin (([ConstraintPred.mk 3 φ'])[c.predIdx].arity) ↦
        (c.vars i).val))[4 * q + 1 + j.val]? =
      some (small_cVar φ' (Φ'.constraints[q]'hq) j).val := by
    have hsplit : Φ'.constraints =
        Φ'.constraints.take q ++ (Φ'.constraints[q]'hq) :: Φ'.constraints.drop (q + 1) := by
      conv_lhs => rw [← List.take_append_drop q Φ'.constraints]
      rw [List.drop_eq_getElem_cons hq]
    have hchunk_len : ∀ cs : List (CSPConstraint [ConstraintPred.mk 3 φ'] Φ'.n),
        (cs.flatMap fun c ↦
          c.predIdx.val :: List.ofFn (fun i : Fin (([ConstraintPred.mk 3 φ'])[c.predIdx].arity) ↦
            (c.vars i).val)).length = 4 * cs.length := fun cs ↦ by
      induction cs with
      | nil => rfl
      | cons d ds ih =>
        rcases d with ⟨pIdx, dvars⟩
        have hp0 : pIdx = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp pIdx.isLt)
        subst hp0
        simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_ofFn,
          ih, List.length_cons]
        change 4 + 4 * ds.length = 4 * (ds.length + 1)
        omega
    have htake_len : ((Φ'.constraints.take q).flatMap fun c ↦
        c.predIdx.val :: List.ofFn (fun i : Fin (([ConstraintPred.mk 3 φ'])[c.predIdx].arity) ↦
          (c.vars i).val)).length = 4 * q := by
      rw [hchunk_len, List.length_take, Nat.min_eq_left hq.le]
    conv_lhs => rw [hsplit]
    rw [List.flatMap_append, List.flatMap_cons,
      List.getElem?_append_right (by rw [htake_len]; omega), htake_len,
      show 4 * q + 1 + j.val - 4 * q = j.val + 1 from by omega]
    have hlen_head : (((Φ'.constraints[q]'hq).predIdx.val ::
        List.ofFn (fun i ↦ ((Φ'.constraints[q]'hq).vars i).val))).length = 4 := by
      simp only [List.length_cons, List.length_ofFn, small_cArEq φ' (Φ'.constraints[q]'hq)]
    rw [List.getElem?_append_left (by rw [hlen_head]; have := j.isLt; omega)]
    simp only [List.getElem?_cons_succ, List.getElem?_ofFn]
    have hj_ar : j.val < (([ConstraintPred.mk 3 φ'])[(Φ'.constraints[q]'hq).predIdx]).arity := by
      rw [small_cArEq φ' (Φ'.constraints[q]'hq)]; exact j.isLt
    simp only [hj_ar, ↓reduceDIte]
    exact congrArg (fun idx ↦ some ((Φ'.constraints[q]'hq).vars idx).val) (Fin.ext rfl)
  rw [encodeCSPInstance_eq]
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_cons, List.length_nil,
    show 3 + 4 * q + j.val - 2 = 4 * q + 1 + j.val from by omega, hflat, Option.getD_some]

private lemma degRed_bin_exec {w topCap : ℕ} (hbd : ∀ v ≤ topCap, Fits w v)
    {op : BinOp} {d a b : Fin 20} {st : Data 20} (v : ℕ)
    (hev : op.eval (st.regs a) (st.regs b) = v) (hv : v ≤ topCap) :
    ExecWithin w (.op (.bin op d a b)) st (st.set d v) 1 := by
  have hf : Fits w (op.eval (st.regs a) (st.regs b)) := by rw [hev]; exact hbd _ hv
  simpa only [hev] using (ExecWithin.bin hf : ExecWithin w _ st _ 1)

private lemma exec_degRedPre {F : ConstraintFamily} (idx₀ : Fin F.length)
    (S₀ : Finset (Fin (F[idx₀]).arity)) (σ : S₀ → Fin 3) {k w : ℕ}
    (Φ' : CSPInstance [ConstraintPred.mk 3
      (fun y ↦ (F[idx₀]).pred (fun j ↦ if hj : j ∈ S₀ then y (σ ⟨j, hj⟩) else false))])
    (hn : 2 * k ≤ Φ'.n) (hk : 2 ≤ k)
    (hfit : Fits w ((40 * (k + 4) * ((F[idx₀]).arity + F.length + 2)) *
      (Φ'.n + Φ'.constraints.length + 4))) :
    let r₀ := (F[idx₀]).arity
    let zt := (F[idx₀]).pred (fun _ ↦ false)
    let C_scale : ℕ := if zt then 2 else 5
    let C_out : ℕ := if zt then k else 3
    let n := Φ'.n
    let m' := Φ'.constraints.length
    let N := C_scale * n
    let W := 8 * (m' / n + 1)
    let nOut := C_out * n
    let M := m' + nOut * W
    let outBase := 4 + 4 * m'
    let x0 : Data 20 := .init (encodeCSPInstance Φ')
    ∃ p0 : Data 20,
      ExecWithin w (degRedPreCode r₀ idx₀.val C_scale C_out) x0 p0 29 ∧
      p0.regs 0 = n ∧ p0.regs 1 = m' ∧ p0.regs 2 = outBase ∧ p0.regs 3 = outBase + 3 ∧
      p0.regs 9 = 0 ∧ p0.regs 10 = 1 ∧ p0.regs 12 = W ∧ p0.regs 13 = idx₀.val ∧
      p0.regs 14 = nOut ∧
      (∀ a < outBase, p0.mem a = x0.mem a) ∧
      p0.mem outBase = 2 + M * (r₀ + 1) ∧
      p0.mem (outBase + 1) = N ∧
      p0.mem (outBase + 2) = M ∧
      (∀ a, outBase + 3 ≤ a → p0.mem a = 0) := by
  extract_lets r₀ zt C_scale C_out n m' N W nOut M outBase x0
  let C_B := 40 * (k + 4) * (r₀ + F.length + 2)
  let topCap := C_B * (n + m' + 4)
  have hbd : ∀ v ≤ topCap, Fits w v := fun _ hv ↦ hfit.of_le hv
  have hn_pos : 0 < n := by dsimp only [n]; omega
  have hnW_le : n * W ≤ 8 * (m' + n) := by
    have h1 : n * (m' / n) ≤ m' := Nat.mul_div_le m' n
    have h2 : n * W = 8 * (n * (m' / n) + n) := by dsimp only [W]; ring
    omega
  have hCout_le : C_out ≤ k + 3 := by dsimp only [C_out]; split_ifs <;> omega
  have hnOutW_le : nOut * W ≤ 8 * (k + 3) * (m' + n) := by
    calc C_out * n * W = C_out * (n * W) := by ring
      _ ≤ (k + 3) * (8 * (m' + n)) := Nat.mul_le_mul hCout_le hnW_le
      _ = 8 * (k + 3) * (m' + n) := by ring
  have hM_le : M ≤ (8 * k + 25) * (n + m' + 4) := by
    have h1 : m' ≤ 1 * (n + m' + 4) := by omega
    have h2 : 8 * (k + 3) * (m' + n) ≤ (8 * k + 24) * (n + m' + 4) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h3 : 1 * (n + m' + 4) + (8 * k + 24) * (n + m' + 4) =
        (8 * k + 25) * (n + m' + 4) := by ring
    dsimp only [M]; omega
  have hKR_ge8 : 8 ≤ (k + 4) * (r₀ + F.length + 2) :=
    Nat.mul_le_mul (by omega : 4 ≤ k + 4) (by omega : 2 ≤ r₀ + F.length + 2)
  have hCB_split : 4 + (8 * k + 25) * (r₀ + 1) ≤ C_B := by
    have hp : (8 * k + 25) * (r₀ + 1) ≤ (8 * (k + 4)) * (r₀ + F.length + 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    have heq : (8 * (k + 4)) * (r₀ + F.length + 2) = 8 * ((k + 4) * (r₀ + F.length + 2)) := by ring
    have hcb : C_B = 40 * ((k + 4) * (r₀ + F.length + 2)) := by dsimp only [C_B]; ring
    omega
  have houtEnd_le : outBase + 5 + M * (r₀ + 1) ≤ topCap := by
    have h1 : outBase + 5 ≤ 4 * (n + m' + 4) := by dsimp only [outBase]; omega
    have h2 : M * (r₀ + 1) ≤ ((8 * k + 25) * (r₀ + 1)) * (n + m' + 4) := by
      calc M * (r₀ + 1) ≤ ((8 * k + 25) * (n + m' + 4)) * (r₀ + 1) :=
            Nat.mul_le_mul_right (r₀ + 1) hM_le
        _ = ((8 * k + 25) * (r₀ + 1)) * (n + m' + 4) := by ring
    calc outBase + 5 + M * (r₀ + 1)
        ≤ 4 * (n + m' + 4) + ((8 * k + 25) * (r₀ + 1)) * (n + m' + 4) := Nat.add_le_add h1 h2
      _ = (4 + (8 * k + 25) * (r₀ + 1)) * (n + m' + 4) := by ring
      _ ≤ C_B * (n + m' + 4) := Nat.mul_le_mul_right _ hCB_split
  have hidx_lt : idx₀.val < F.length := idx₀.isLt
  have hCB_k : 80 * (k + 4) ≤ C_B := by
    have : 2 ≤ r₀ + F.length + 2 := by omega
    calc 80 * (k + 4) = 40 * (k + 4) * 2 := by ring
      _ ≤ 40 * (k + 4) * (r₀ + F.length + 2) := Nat.mul_le_mul_left _ this
  have hCB_r : 80 * (r₀ + F.length + 2) ≤ C_B := by
    have : 2 ≤ k + 4 := by omega
    calc 80 * (r₀ + F.length + 2) = 40 * 2 * (r₀ + F.length + 2) := by ring
      _ ≤ 40 * (k + 4) * (r₀ + F.length + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 40 this)
  have hCB_top : C_B ≤ topCap := Nat.le_mul_of_pos_right C_B (by omega)
  have hf1 : Fits w 1 := hbd 1 (by omega)
  have hf2 : Fits w 2 := hbd 2 (by omega)
  have hf4 : Fits w 4 := hbd 4 (by omega)
  have hf8 : Fits w 8 := hbd 8 (by omega)
  have hfCs : Fits w C_scale := hbd C_scale (by dsimp only [C_scale]; split_ifs <;> omega)
  have hfCo : Fits w C_out := hbd C_out (by omega)
  have hfIdx : Fits w idx₀.val := hbd idx₀.val (by omega)
  have hfR1 : Fits w (r₀ + 1) := hbd (r₀ + 1) (by omega)
  have hx0_m1 : x0.mem 1 = n := init_mem_encodeCSPInstance_one Φ'
  have hx0_m2 : x0.mem 2 = m' := init_mem_encodeCSPInstance_two Φ'
  have hx0_zero : ∀ a, outBase ≤ a → x0.mem a = 0 := fun a ha ↦ by
    have hlen_le := length_encodeCSPInstance_le Φ'
    have hfam : familyMaxArity [ConstraintPred.mk 3
      (fun y ↦ (F[idx₀]).pred (fun j ↦ if hj : j ∈ S₀ then y (σ ⟨j, hj⟩) else false))] = 3 := rfl
    rw [hfam] at hlen_le
    cases a with
    | zero => omega
    | succ idx =>
      simp only [x0, Data.init_mem_succ, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by dsimp only [outBase, m'] at ha hlen_le ⊢; omega)]
      rfl
  have hN_le : N ≤ topCap := by
    have hcs5 : C_scale ≤ 5 := by dsimp only [C_scale]; split_ifs <;> omega
    have h1 : C_scale * n ≤ 5 * (n + m' + 4) :=
      (Nat.mul_le_mul_right n hcs5).trans
        (Nat.mul_le_mul_left 5 ((Nat.le_add_right n m').trans (Nat.le_add_right _ 4)))
    exact h1.trans (Nat.mul_le_mul_right (n + m' + 4) (by omega))
  have hW_le : W ≤ topCap := by
    have h1 : m' / n ≤ m' := Nat.div_le_self m' n
    have h2 : W ≤ 8 * (n + m' + 4) := by dsimp only [W]; omega
    exact h2.trans (Nat.mul_le_mul_right (n + m' + 4) (by omega))
  have hnOut_le : nOut ≤ topCap := by
    have h1 : nOut ≤ (k + 3) * (n + m' + 4) :=
      (Nat.mul_le_mul_right n hCout_le).trans
        (Nat.mul_le_mul_left (k + 3) ((Nat.le_add_right n m').trans (Nat.le_add_right _ 4)))
    exact h1.trans (Nat.mul_le_mul_right (n + m' + 4) (by omega))
  have hbin := @degRed_bin_exec w topCap hbd
  let s1 := x0.set 10 1; let s2 := s1.set 0 n; let s3 := s2.set 18 2; let s4 := s3.set 1 m'
  let s5 := s4.set 18 4; let s6 := s5.set 2 (4 * m'); let s7 := s6.set 2 outBase
  let s8 := s7.set 13 idx₀.val; let s9 := s8.set 18 C_scale; let s10 := s9.set 15 N
  let s11 := s10.set 12 (m' / n); let s12 := s11.set 12 (m' / n + 1); let s13 := s12.set 18 8
  let s14 := s13.set 12 W; let s15 := s14.set 18 C_out; let s16 := s15.set 14 nOut
  let s17 := s16.set 16 (nOut * W); let s18 := s17.set 16 M; let s19 := s18.set 18 (r₀ + 1)
  let s20 := s19.set 17 (M * (r₀ + 1)); let s21 := s20.set 18 2
  let s22 := s21.set 17 (2 + M * (r₀ + 1)); let s23 := s22.write outBase (2 + M * (r₀ + 1))
  let s24 := s23.set 3 (outBase + 1); let s25 := s24.write (outBase + 1) N
  let s26 := s25.set 3 (outBase + 2); let s27 := s26.write (outBase + 2) M
  let s28 := s27.set 3 (outBase + 3); let p0 := s28.set 9 0
  have es1 : ExecWithin (B := .standard) w (.op (.const 10 1)) x0 s1 1 := ExecWithin.const hf1
  have es2 : ExecWithin (B := .standard) w (.op (.load 0 10)) s1 s2 1 := by
    rw [show s2 = s1.set 0 (s1.mem (s1.regs 10)) by simp [s2, s1, hx0_m1]]; exact ExecWithin.load
  have es3 : ExecWithin (B := .standard) w (.op (.const 18 2)) s2 s3 1 := ExecWithin.const hf2
  have es4 : ExecWithin (B := .standard) w (.op (.load 1 18)) s3 s4 1 := by
    rw [show s4 = s3.set 1 (s3.mem (s3.regs 18)) by simp [s4, s3, s2, s1, hx0_m2]]
    exact ExecWithin.load
  have es5 : ExecWithin (B := .standard) w (.op (.const 18 4)) s4 s5 1 := ExecWithin.const hf4
  have es6 := hbin (op := .mul) (d := 2) (a := 18) (b := 1) (st := s5) (4 * m')
    (by simp [s5, s4, BinOp.eval]) (by omega)
  have es7 := hbin (op := .add) (d := 2) (a := 2) (b := 18) (st := s6) outBase
    (by simp [s6, s5, BinOp.eval, outBase]; omega) (by omega)
  have es8 : ExecWithin (B := .standard) w (.op (.const 13 idx₀.val)) s7 s8 1 :=
    ExecWithin.const hfIdx
  have es9 : ExecWithin (B := .standard) w (.op (.const 18 C_scale)) s8 s9 1 :=
    ExecWithin.const hfCs
  have es10 := hbin (op := .mul) (d := 15) (a := 18) (b := 0) (st := s9) N
    (by simp [s9, s8, s7, s6, s5, s4, s3, s2, BinOp.eval, N]) hN_le
  have es11 := hbin (op := .div) (d := 12) (a := 1) (b := 0) (st := s10) (m' / n)
    (by simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, BinOp.eval]) (by omega)
  have es12 := hbin (op := .add) (d := 12) (a := 12) (b := 10) (st := s11) (m' / n + 1)
    (by simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, BinOp.eval]) (by omega)
  have es13 : ExecWithin (B := .standard) w (.op (.const 18 8)) s12 s13 1 := ExecWithin.const hf8
  have es14 := hbin (op := .mul) (d := 12) (a := 18) (b := 12) (st := s13) W
    (by simp [s13, s12, BinOp.eval, W]) hW_le
  have hs14_mem : s14.mem = x0.mem := by
    simp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
  have hs14_0 : s14.regs 0 = n := by
    simp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2]
  have hs14_1 : s14.regs 1 = m' := by
    simp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4]
  have hs14_2 : s14.regs 2 = outBase := by
    simp [s14, s13, s12, s11, s10, s9, s8, s7]
  have hs14_10 : s14.regs 10 = 1 := by
    simp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]
  have hs14_12 : s14.regs 12 = W := by simp [s14]
  have hs14_13 : s14.regs 13 = idx₀.val := by
    simp [s14, s13, s12, s11, s10, s9, s8]
  have hs14_15 : s14.regs 15 = N := by
    simp [s14, s13, s12, s11, s10]
  have es15 : ExecWithin (B := .standard) w (.op (.const 18 C_out)) s14 s15 1 :=
    ExecWithin.const hfCo
  have es16 := hbin (op := .mul) (d := 14) (a := 18) (b := 0) (st := s15) nOut
    (by simp [s15, hs14_0, BinOp.eval, nOut])
    hnOut_le
  have hM_top : M ≤ topCap :=
    (Nat.le_mul_of_pos_right M (by omega : 0 < r₀ + 1)).trans (by omega)
  have es17 := hbin (op := .mul) (d := 16) (a := 14) (b := 12) (st := s16) (nOut * W)
    (by simp [s16, s15, hs14_12, BinOp.eval]) (by dsimp only [M] at hM_top; omega)
  have es18 := hbin (op := .add) (d := 16) (a := 1) (b := 16) (st := s17) M
    (by simp [s17, s16, s15, hs14_1, BinOp.eval, M]) hM_top
  have es19 : ExecWithin (B := .standard) w (.op (.const 18 (r₀ + 1))) s18 s19 1 :=
    ExecWithin.const hfR1
  have es20 := hbin (op := .mul) (d := 17) (a := 16) (b := 18) (st := s19) (M * (r₀ + 1))
    (by simp [s19, s18, BinOp.eval]) (by omega)
  have es21 : ExecWithin (B := .standard) w (.op (.const 18 2)) s20 s21 1 := ExecWithin.const hf2
  have es22 := hbin (op := .add) (d := 17) (a := 18) (b := 17) (st := s21) (2 + M * (r₀ + 1))
    (by simp [s21, s20, BinOp.eval]) (by omega)
  have es23 : ExecWithin (B := .standard) w (.op (.store 2 17)) s22 s23 1 := by
    have h2 : s22.regs 2 = outBase := by
      simp [s22, s21, s20, s19, s18, s17, s16, s15, hs14_2]
    have h17 : s22.regs 17 = 2 + M * (r₀ + 1) := by simp [s22]
    change ExecWithin w (.op (.store 2 17)) s22 (s22.write outBase (2 + M * (r₀ + 1))) 1
    rw [← h2, ← h17]; exact ExecWithin.store
  have es24 := hbin (op := .add) (d := 3) (a := 2) (b := 10) (st := s23) (outBase + 1)
    (by simp [s23, s22, s21, s20, s19, s18, s17, s16, s15, hs14_2, hs14_10, BinOp.eval]) (by omega)
  have es25 : ExecWithin (B := .standard) w (.op (.store 3 15)) s24 s25 1 := by
    have h3 : s24.regs 3 = outBase + 1 := by simp [s24]
    have h15 : s24.regs 15 = N := by
      simp [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, hs14_15]
    change ExecWithin w (.op (.store 3 15)) s24 (s24.write (outBase + 1) N) 1
    rw [← h3, ← h15]; exact ExecWithin.store
  have es26 := hbin (op := .add) (d := 3) (a := 3) (b := 10) (st := s25) (outBase + 2)
    (by simp [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, hs14_10, BinOp.eval])
    (by omega)
  have es27 : ExecWithin (B := .standard) w (.op (.store 3 16)) s26 s27 1 := by
    have h3 : s26.regs 3 = outBase + 2 := by simp [s26]
    have h16 : s26.regs 16 = M := by
      simp [s26, s25, s24, s23, s22, s21, s20, s19, s18]
    change ExecWithin w (.op (.store 3 16)) s26 (s26.write (outBase + 2) M) 1
    rw [← h3, ← h16]; exact ExecWithin.store
  have es28 := hbin (op := .add) (d := 3) (a := 3) (b := 10) (st := s27) (outBase + 3)
    (by simp [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, hs14_10, BinOp.eval])
    (by omega)
  have es29 : ExecWithin (B := .standard) w (.op (.const 9 0)) s28 p0 1 :=
    ExecWithin.const (fits_zero w)
  have eChain := es1.seq (es2.seq (es3.seq (es4.seq (es5.seq (es6.seq (es7.seq (es8.seq
    (es9.seq (es10.seq (es11.seq (es12.seq (es13.seq (es14.seq (es15.seq (es16.seq (es17.seq
      (es18.seq (es19.seq (es20.seq (es21.seq (es22.seq (es23.seq (es24.seq (es25.seq
        (es26.seq (es27.seq (es28.seq es29)))))))))))))))))))))))))))
  have hp0_mem_eq : p0.mem = Function.update (Function.update
      (Function.update x0.mem outBase (2 + M * (r₀ + 1))) (outBase + 1) N) (outBase + 2) M := by
    simp [p0, s28, s27, s26, s25, s24, s23, Data.write_mem, s22, s21, s20, s19, s18, s17, s16,
      s15, hs14_mem]
  exact ⟨p0, eChain.mono (by decide),
    by simp [p0, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, hs14_0],
    by simp [p0, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, hs14_1],
    by simp [p0, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, hs14_2],
    by simp [p0, s28], by simp [p0],
    by simp [p0, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, hs14_10],
    by simp [p0, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, hs14_12],
    by simp [p0, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, hs14_13],
    by simp [p0, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16],
    fun a ha ↦ by
      rw [hp0_mem_eq, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)],
    by rw [hp0_mem_eq, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
         Function.update_self],
    by rw [hp0_mem_eq, Function.update_of_ne (by omega), Function.update_self],
    by rw [hp0_mem_eq, Function.update_self],
    fun a ha ↦ by
      rw [hp0_mem_eq, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      exact hx0_zero a (by omega)⟩

private lemma exec_degRedB1 {F : ConstraintFamily} (idx₀ : Fin F.length)
    (S₀ : Finset (Fin (F[idx₀]).arity)) (σ : S₀ → Fin 3)
    {k w N W nOut M outBase topCap : ℕ}
    (Φ' : CSPInstance [ConstraintPred.mk 3
      (fun y ↦ (F[idx₀]).pred (fun j ↦ if hj : j ∈ S₀ then y (σ ⟨j, hj⟩) else false))])
    (hn : 2 * k ≤ Φ'.n) (hk : 2 ≤ k)
    (h2n_top : 2 * Φ'.n ≤ topCap)
    (hM_ge : Φ'.constraints.length ≤ M)
    (houtBase : outBase = 4 + 4 * Φ'.constraints.length)
    (houtEnd_le : outBase + 5 + M * ((F[idx₀]).arity + 1) ≤ topCap)
    (hfit : Fits w topCap)
    (p0 : Data 20)
    (hp0_0 : p0.regs 0 = Φ'.n) (hp0_1 : p0.regs 1 = Φ'.constraints.length)
    (hp0_2 : p0.regs 2 = outBase) (hp0_3 : p0.regs 3 = outBase + 3)
    (hp0_9 : p0.regs 9 = 0) (hp0_10 : p0.regs 10 = 1)
    (hp0_12 : p0.regs 12 = W) (hp0_13 : p0.regs 13 = idx₀.val)
    (hp0_14 : p0.regs 14 = nOut)
    (hp0_m_pre : ∀ a < outBase, p0.mem a = (Data.init (encodeCSPInstance Φ') : Data 20).mem a)
    (hp0_h0 : p0.mem outBase = 2 + M * ((F[idx₀]).arity + 1))
    (hp0_h1 : p0.mem (outBase + 1) = N)
    (hp0_h2 : p0.mem (outBase + 2) = M)
    (hp0_m_zero : ∀ a, outBase + 3 ≤ a → p0.mem a = 0) :
    let r₀ := (F[idx₀]).arity
    let m' := Φ'.constraints.length
    let xReg : Fin 3 → Fin 20
      | ⟨0, _⟩ => 4
      | ⟨1, _⟩ => 5
      | ⟨2, _⟩ => 6
    let src1 (i : ℕ) : Fin 20 :=
      match i with
      | 0 => 13
      | j + 1 =>
        if hj : j < r₀ then
          if hS : (⟨j, hj⟩ : Fin r₀) ∈ S₀ then xReg (σ ⟨⟨j, hj⟩, hS⟩) else 7
        else 13
    ∃ q0 : Data 20,
      ExecWithin w (.loop (.lt 9 1)
        (.seq (.op (.const 18 4)) <|
         .seq (.op (.bin .mul 17 18 9)) <|
         .seq (.op (.bin .add 17 17 18)) <|
         .seq (.op (.load 4 17)) <|
         .seq (.op (.bin .add 17 17 10)) <|
         .seq (.op (.load 5 17)) <|
         .seq (.op (.bin .add 17 17 10)) <|
         .seq (.op (.load 6 17)) <|
         .seq (.op (.bin .mod 7 9 0)) <|
         .seq (.op (.bin .add 7 0 7)) <|
         .seq (storeTupleCode 3 10 src1 (r₀ + 1)) <|
         .op (.bin .add 9 9 10))) p0 q0 (m' * (2 * r₀ + 17) + 2) ∧
      q0.regs 0 = Φ'.n ∧ q0.regs 2 = outBase ∧
      q0.regs 3 = outBase + 3 + m' * (r₀ + 1) ∧
      q0.regs 10 = 1 ∧ q0.regs 12 = W ∧ q0.regs 13 = idx₀.val ∧ q0.regs 14 = nOut ∧
      q0.mem outBase = 2 + M * (r₀ + 1) ∧
      q0.mem (outBase + 1) = N ∧
      q0.mem (outBase + 2) = M ∧
      (∀ (q' : ℕ) (hq' : q' < m') (i : ℕ), i < r₀ + 1 →
        q0.mem (outBase + 3 + q' * (r₀ + 1) + i) = degRedWord1 idx₀ S₀ σ Φ' q' hq' i) ∧
      (∀ a, outBase + 3 + m' * (r₀ + 1) ≤ a → q0.mem a = 0) := by
  extract_lets r₀ m' xReg src1
  let n := Φ'.n
  let φ' : (Fin 3 → Bool) → Bool :=
    fun y ↦ (F[idx₀]).pred (fun j ↦ if hj : j ∈ S₀ then y (σ ⟨j, hj⟩) else false)
  have hn_pos : 0 < n := by dsimp [n]; omega
  have hbd : ∀ v ≤ topCap, Fits w v := fun _ hv ↦ hfit.of_le hv
  have hf4 : Fits w 4 := hbd 4 (by omega)
  let B1Inv (q : ℕ) (s : Data 20) : Prop :=
    ∃ hq_le : q ≤ m',
      s.regs 0 = n ∧ s.regs 1 = m' ∧ s.regs 2 = outBase ∧
      s.regs 3 = outBase + 3 + q * (r₀ + 1) ∧ s.regs 9 = q ∧
      s.regs 10 = 1 ∧ s.regs 12 = W ∧ s.regs 13 = idx₀.val ∧ s.regs 14 = nOut ∧
      (∀ a < outBase, s.mem a = (Data.init (encodeCSPInstance Φ') : Data 20).mem a) ∧
      s.mem outBase = 2 + M * (r₀ + 1) ∧
      s.mem (outBase + 1) = N ∧
      s.mem (outBase + 2) = M ∧
      (∀ (q' : ℕ) (hq' : q' < q) (i : ℕ), i < r₀ + 1 →
        s.mem (outBase + 3 + q' * (r₀ + 1) + i) =
          degRedWord1 idx₀ S₀ σ Φ' q' (lt_of_lt_of_le hq' hq_le) i) ∧
      (∀ a, outBase + 3 + q * (r₀ + 1) ≤ a → s.mem a = 0)
  have hB1_init : B1Inv 0 p0 :=
    ⟨Nat.zero_le m', hp0_0, hp0_1, hp0_2, by simpa using hp0_3, hp0_9, hp0_10, hp0_12, hp0_13,
      hp0_14, hp0_m_pre, hp0_h0, hp0_h1, hp0_h2,
      fun _ h ↦ absurd h (Nat.not_lt_zero _), by simpa using hp0_m_zero⟩
  have hB1_step : ∀ s : Data 20, B1Inv (s.regs 9) s → s.regs 9 < m' →
      ∃ z : Data 20,
        ExecWithin w
          (.seq (.op (.const 18 4)) <|
           .seq (.op (.bin .mul 17 18 9)) <|
           .seq (.op (.bin .add 17 17 18)) <|
           .seq (.op (.load 4 17)) <|
           .seq (.op (.bin .add 17 17 10)) <|
           .seq (.op (.load 5 17)) <|
           .seq (.op (.bin .add 17 17 10)) <|
           .seq (.op (.load 6 17)) <|
           .seq (.op (.bin .mod 7 9 0)) <|
           .seq (.op (.bin .add 7 0 7)) <|
           .seq (storeTupleCode 3 10 src1 (r₀ + 1)) <|
           .op (.bin .add 9 9 10)) s z (2 * r₀ + 15) ∧
        B1Inv (s.regs 9 + 1) z ∧ z.regs 9 = s.regs 9 + 1 := by
    intro s hs hq_lt
    set q := s.regs 9
    obtain ⟨_, hs0, hs1, hs2, hs3, _, hs10, hs12, hs13, hs14, hsm_pre, hsh0, hsh1, hsh2,
      hsw1, hszero⟩ := hs
    let c := Φ'.constraints[q]'hq_lt
    obtain ⟨u10, eu10, hu10_m, hu10_4, hu10_5, hu10_6, hu10_7, hu10_keep⟩ :
        ∃ u10 : Data 20,
          (∀ {tail : Code .standard 20} {z : Data 20} {tm : ℕ},
            ExecWithin w tail u10 z tm →
            ExecWithin w
              (.seq (.op (.const 18 4)) <|
               .seq (.op (.bin .mul 17 18 9)) <|
               .seq (.op (.bin .add 17 17 18)) <|
               .seq (.op (.load 4 17)) <|
               .seq (.op (.bin .add 17 17 10)) <|
               .seq (.op (.load 5 17)) <|
               .seq (.op (.bin .add 17 17 10)) <|
               .seq (.op (.load 6 17)) <|
               .seq (.op (.bin .mod 7 9 0)) <|
               .seq (.op (.bin .add 7 0 7)) tail) s z (10 + tm)) ∧
          u10.mem = s.mem ∧
          u10.regs 4 = (small_cVar φ' c 0).val ∧ u10.regs 5 = (small_cVar φ' c 1).val ∧
          u10.regs 6 = (small_cVar φ' c 2).val ∧ u10.regs 7 = n + q % n ∧
          ∀ r : Fin 20, r ≠ 4 → r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 17 → r ≠ 18 →
            u10.regs r = s.regs r := by
      let u1 := s.set 18 4; let u2 := u1.set 17 (4 * q); let u3 := u2.set 17 (4 * q + 4)
      let u4 := u3.set 4 (small_cVar φ' c 0).val; let u5 := u4.set 17 (4 * q + 5)
      let u6 := u5.set 5 (small_cVar φ' c 1).val; let u7 := u6.set 17 (4 * q + 6)
      let u8 := u7.set 6 (small_cVar φ' c 2).val; let u9 := u8.set 7 (q % n)
      let u10 := u9.set 7 (n + q % n)
      have h4q_lt : 4 * q + 6 < outBase := by dsimp only [m'] at hq_lt; omega
      have hbin10 := @degRed_bin_exec w topCap hbd
      have e1 : ExecWithin (B := .standard) w (.op (.const 18 4)) s u1 1 := ExecWithin.const hf4
      have e2 := hbin10 (op := .mul) (d := 17) (a := 18) (b := 9) (st := u1) (4 * q)
        (by simp [u1, q, BinOp.eval]) (by omega)
      have e3 := hbin10 (op := .add) (d := 17) (a := 17) (b := 18) (st := u2) (4 * q + 4)
        (by simp [u2, u1, BinOp.eval]) (by omega)
      have e4 : ExecWithin (B := .standard) w (.op (.load 4 17)) u3 u4 1 := by
        have hm : u3.mem (u3.regs 17) = (small_cVar φ' c 0).val := by
          simp only [u3, u2, u1, Data.set_mem, Data.set_regs, Function.update_self]
          rw [hsm_pre _ (by omega)]
          simpa only [show 4 * q + 4 + (0 : Fin 3).val = 4 * q + 4 from rfl] using
            degRed_init_get_var Φ' q hq_lt 0
        rw [show u4 = u3.set 4 (u3.mem (u3.regs 17)) by rw [hm]]; exact ExecWithin.load
      have e5 := hbin10 (op := .add) (d := 17) (a := 17) (b := 10) (st := u4) (4 * q + 5)
        (by simp [u4, u3, u2, u1, hs10, BinOp.eval]) (by omega)
      have e6 : ExecWithin (B := .standard) w (.op (.load 5 17)) u5 u6 1 := by
        have hm : u5.mem (u5.regs 17) = (small_cVar φ' c 1).val := by
          simp only [u5, u4, u3, u2, u1, Data.set_mem, Data.set_regs, Function.update_self]
          rw [hsm_pre _ (by omega)]
          simpa only [show 4 * q + 4 + (1 : Fin 3).val = 4 * q + 5 from by omega] using
            degRed_init_get_var Φ' q hq_lt 1
        rw [show u6 = u5.set 5 (u5.mem (u5.regs 17)) by rw [hm]]; exact ExecWithin.load
      have e7 := hbin10 (op := .add) (d := 17) (a := 17) (b := 10) (st := u6) (4 * q + 6)
        (by simp [u6, u5, u4, u3, u2, u1, hs10, BinOp.eval]) (by omega)
      have e8 : ExecWithin (B := .standard) w (.op (.load 6 17)) u7 u8 1 := by
        have hm : u7.mem (u7.regs 17) = (small_cVar φ' c 2).val := by
          simp only [u7, u6, u5, u4, u3, u2, u1, Data.set_mem, Data.set_regs, Function.update_self]
          rw [hsm_pre _ (by omega)]
          simpa only [show 4 * q + 4 + (2 : Fin 3).val = 4 * q + 6 from by omega] using
            degRed_init_get_var Φ' q hq_lt 2
        rw [show u8 = u7.set 6 (u7.mem (u7.regs 17)) by rw [hm]]; exact ExecWithin.load
      have hmod_lt : q % n < n := Nat.mod_lt q hn_pos
      have e9 := hbin10 (op := .mod) (d := 7) (a := 9) (b := 0) (st := u8) (q % n)
        (by simp [u8, u7, u6, u5, u4, u3, u2, u1, q, hs0, BinOp.eval])
        ((Nat.le_of_lt hmod_lt).trans (by dsimp only [n]; omega))
      have e10 := hbin10 (op := .add) (d := 7) (a := 0) (b := 7) (st := u9) (n + q % n)
        (by simp [u9, u8, u7, u6, u5, u4, u3, u2, u1, hs0, BinOp.eval])
        (by have hlt' : q % n < n := hmod_lt; dsimp only [n] at hlt' ⊢; omega)
      refine ⟨u10, fun htail ↦ (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq
          (e9.seq (e10.seq htail)))))))))).mono (by omega),
        rfl, by simp [u10, u9, u8, u7, u6, u5, u4], by simp [u10, u9, u8, u7, u6],
        by simp [u10, u9, u8], by simp [u10],
        fun r h4 h5 h6 h7 h17 h18 ↦ ?_⟩
      simp [u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, Function.update_of_ne h4,
        Function.update_of_ne h5, Function.update_of_ne h6, Function.update_of_ne h7,
        Function.update_of_ne h17, Function.update_of_ne h18]
    have hu10_3 : u10.regs 3 = outBase + 3 + q * (r₀ + 1) :=
      (hu10_keep 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        hs3
    have hu10_10 : u10.regs 10 = 1 :=
      (hu10_keep 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        hs10
    have hu10_13 : u10.regs 13 = idx₀.val :=
      (hu10_keep 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        hs13
    have hsrc1_ne : ∀ i < r₀ + 1, (3 : Fin 20) ≠ src1 i := fun i _ ↦ by
      refine Fin.ne_of_val_ne ?_
      change 3 ≠ (src1 i).val
      cases i with
      | zero => dsimp only [src1]; omega
      | succ j =>
        dsimp only [src1]
        by_cases hj : j < r₀
        · rw [dite_eq_left hj]
          by_cases hS : (⟨j, hj⟩ : Fin r₀) ∈ S₀
          · rw [dite_eq_left hS]
            rcases σ ⟨⟨j, hj⟩, hS⟩ with ⟨tv, htv⟩
            match tv, htv with
            | 0, _ => dsimp only [xReg]; omega
            | 1, _ => dsimp only [xReg]; omega
            | 2, _ => dsimp only [xReg]; omega
            | tv + 3, htv => omega
          · rw [dite_eq_right hS]; omega
        · rw [dite_eq_right hj]; omega
    have hptr_fit : u10.regs 3 + (r₀ + 1) ≤ topCap := by
      rw [hu10_3]
      have hq1_le : (q + 1) * (r₀ + 1) ≤ M * (r₀ + 1) :=
        Nat.mul_le_mul_right (r₀ + 1) (by dsimp only [m'] at hq_lt; omega)
      rw [Nat.add_mul, Nat.one_mul] at hq1_le
      dsimp only [r₀] at hq1_le ⊢
      omega
    obtain ⟨u11, eu11, hu11_3, hu11_in, hu11_out, hu11_f⟩ :=
      exec_storeTupleCode (w := w) 3 10 src1 (r₀ + 1) u10 (by decide) hsrc1_ne hu10_10
        (hbd _ hptr_fit)
    have hsrc1_val : ∀ i < r₀ + 1, u10.regs (src1 i) = degRedWord1 idx₀ S₀ σ Φ' q hq_lt i :=
      fun i hi ↦ by
        cases i with
        | zero => exact hu10_13
        | succ j =>
          have hj : j < (F[idx₀]).arity := by dsimp only [r₀] at hi; omega
          dsimp only [src1, degRedWord1, r₀]
          rw [dite_eq_left hj, dite_eq_left hj]
          by_cases hS : (⟨j, hj⟩ : Fin (F[idx₀]).arity) ∈ S₀
          · rw [dite_eq_left hS, dite_eq_left hS]
            rcases σ ⟨⟨j, hj⟩, hS⟩ with ⟨tv, htv⟩
            match tv, htv with
            | 0, _ => exact hu10_4
            | 1, _ => exact hu10_5
            | 2, _ => exact hu10_6
            | tv + 3, htv => omega
          · rw [dite_eq_right hS, dite_eq_right hS]; exact hu10_7
    let z := u11.set 9 (q + 1)
    have ez : ExecWithin w (.op (.bin .add 9 9 10)) u11 z 1 := by
      have hev : BinOp.add.eval (u11.regs 9) (u11.regs 10) = q + 1 := by
        rw [hu11_f 9 (by decide), hu11_f 10 (by decide),
          hu10_keep 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hu10_10]; rfl
      have hf : Fits w (BinOp.add.eval (u11.regs 9) (u11.regs 10)) := by
        rw [hev]; exact hbd _ (by dsimp only [m'] at hq_lt; omega)
      simpa only [z, hev] using (ExecWithin.bin hf : ExecWithin w _ u11 _ 1)
    have hz_keep : ∀ r : Fin 20, r ∉ ({3, 4, 5, 6, 7, 9, 17, 18} : Finset (Fin 20)) →
        z.regs r = s.regs r := fun r hr ↦ by
      simp only [z, Data.set_regs, Function.update_of_ne (fun e : r = 9 ↦ hr (by subst e; decide))]
      exact (hu11_f r (fun e ↦ hr (by subst e; decide))).trans
        (hu10_keep r (fun e ↦ hr (by subst e; decide)) (fun e ↦ hr (by subst e; decide))
          (fun e ↦ hr (by subst e; decide)) (fun e ↦ hr (by subst e; decide))
          (fun e ↦ hr (by subst e; decide)) (fun e ↦ hr (by subst e; decide)))
    refine ⟨z, (eu10 (eu11.seq ez)).mono (by dsimp only [r₀]; omega),
      ⟨Nat.succ_le_of_lt hq_lt,
        (hz_keep 0 (by decide)).trans hs0, (hz_keep 1 (by decide)).trans hs1,
        (hz_keep 2 (by decide)).trans hs2,
        by simp only [z, Data.set_regs, Function.update_of_ne (by decide : (3 : Fin 20) ≠ 9),
             hu11_3, hu10_3]; ring,
        by simp [z],
        (hz_keep 10 (by decide)).trans hs10, (hz_keep 12 (by decide)).trans hs12,
        (hz_keep 13 (by decide)).trans hs13, (hz_keep 14 (by decide)).trans hs14,
        fun a ha ↦ by
          simp only [z, Data.set_mem]
          rw [hu11_out a (by rw [hu10_3]; omega), hu10_m]; exact hsm_pre a ha,
        by simp only [z, Data.set_mem]; rw [hu11_out _ (by rw [hu10_3]; omega), hu10_m]; exact hsh0,
        by simp only [z, Data.set_mem]; rw [hu11_out _ (by rw [hu10_3]; omega), hu10_m]; exact hsh1,
        by simp only [z, Data.set_mem]; rw [hu11_out _ (by rw [hu10_3]; omega), hu10_m]; exact hsh2,
        fun q' hq' i hi ↦ ?_,
        fun a ha ↦ by
          simp only [z, Data.set_mem]
          rw [hu11_out a (by rw [hu10_3]; rw [Nat.add_mul, Nat.one_mul] at ha; omega), hu10_m]
          exact hszero a (by rw [Nat.add_mul, Nat.one_mul] at ha; omega)⟩,
      by simp [z]⟩
    simp only [z, Data.set_mem]
    by_cases hqq : q' = q
    · subst hqq
      rw [← hu10_3, hu11_in i hi, hsrc1_val i hi]
    · have hlt_q : q' < q := by omega
      have hlt_addr : q' * (r₀ + 1) + i < q * (r₀ + 1) := by
        calc q' * (r₀ + 1) + i < q' * (r₀ + 1) + (r₀ + 1) := Nat.add_lt_add_left hi _
          _ = (q' + 1) * (r₀ + 1) := by ring
          _ ≤ q * (r₀ + 1) := Nat.mul_le_mul_right _ hlt_q
      rw [hu11_out _ (by rw [hu10_3]; omega), hu10_m]
      exact hsw1 q' hlt_q i hi
  obtain ⟨q0, eq0, hq0_B1, _⟩ := ExecWithin.loop_count B1Inv
    (fun s hs ↦ hs.2.2.1) hB1_step
    (by rw [hp0_9]; exact Nat.zero_le _) (hp0_9.symm ▸ hB1_init)
  rw [hp0_9, Nat.sub_zero] at eq0
  obtain ⟨_, hq0_0, _, hq0_2, hq0_3, _, hq0_10, hq0_12, hq0_13, hq0_14, _, hq0_h0,
    hq0_h1, hq0_h2, hq0_w1, hq0_zero⟩ := hq0_B1
  exact ⟨q0, eq0, hq0_0, hq0_2, hq0_3, hq0_10, hq0_12, hq0_13, hq0_14, hq0_h0, hq0_h1, hq0_h2,
    hq0_w1, hq0_zero⟩

private lemma degRedInstance_outputList_eq {F : ConstraintFamily} (idx₀ : Fin F.length)
    (S₀ : Finset (Fin (F[idx₀]).arity)) (σ : S₀ → Fin 3)
    (A : Finset (Fin (F[idx₀]).arity)) {k : ℕ}
    (Φ' : CSPInstance [ConstraintPred.mk 3
      (fun y ↦ (F[idx₀]).pred (fun j ↦ if hj : j ∈ S₀ then y (σ ⟨j, hj⟩) else false))])
    (hk : 2 ≤ k) (hn : 2 * k ≤ Φ'.n) (outBase : ℕ) (mem : ℕ → ℕ) :
    let Ψ := degRedInstance idx₀ S₀ σ A k Φ' hk hn
    let r₀ := (F[idx₀]).arity
    let zt := (F[idx₀]).pred (fun _ ↦ false)
    let n := Φ'.n
    let m' := Φ'.constraints.length
    let N := (if zt then 2 else 5) * n
    let W := 8 * (m' / n + 1)
    let nOut := (if zt then k else 3) * n
    let M := m' + nOut * W
    mem outBase = 2 + M * (r₀ + 1) →
    mem (outBase + 1) = N →
    mem (outBase + 2) = M →
    (∀ (q' : ℕ) (hq' : q' < m'), ∀ i < r₀ + 1,
      mem (outBase + 3 + q' * (r₀ + 1) + i) = degRedWord1 idx₀ S₀ σ Φ' q' hq' i) →
    (∀ t' < nOut, ∀ rep < W, ∀ i < r₀ + 1,
      mem (outBase + 3 + (m' + t' * W + rep) * (r₀ + 1) + i) =
        degRedWord2 idx₀ A k n t' i) →
    outputList mem outBase = encodeCSPInstance Ψ ∧
    (encodeCSPInstance Ψ).length = 2 + M * (r₀ + 1) := by
  extract_lets Ψ r₀ zt n m' N W nOut M
  intro hm0 hm1 hm2 hw1 hw2
  have hn_pos : 0 < n := by dsimp [n]; omega
  have hΨ_len_c : Ψ.constraints.length = M :=
    length_degRedInstance_constraints idx₀ S₀ σ A k Φ' hk hn
  have hall_idx : ∀ c ∈ Ψ.constraints, c.predIdx = idx₀ := fun _ hc ↦
    mem_degRedInstance_predIdx idx₀ S₀ σ A k Φ' hk hn hc
  have hconst_len : ∀ c ∈ Ψ.constraints,
      (c.predIdx.val :: List.ofFn (fun j : Fin (F[c.predIdx].arity) ↦ (c.vars j).val)).length =
      r₀ + 1 := fun c hc ↦ by
    rcases c with ⟨pIdx, cvars⟩
    have hp : pIdx = idx₀ := hall_idx _ hc; dsimp only at hp ⊢; subst hp; simp [r₀]
  have hΨ_flat_len : (Ψ.constraints.flatMap fun c ↦
      c.predIdx.val :: List.ofFn (fun j : Fin (F[c.predIdx].arity) ↦ (c.vars j).val)).length =
      M * (r₀ + 1) := by
    rw [List.length_flatMap]
    have hmap : (Ψ.constraints.map fun c ↦
        (c.predIdx.val :: List.ofFn (fun j ↦ (c.vars j).val)).length) =
        List.replicate Ψ.constraints.length (r₀ + 1) :=
      List.ext_getElem (by simp) fun i hi1 _ ↦ by
        simp only [List.getElem_map, List.getElem_replicate]
        exact hconst_len _ (List.getElem_mem (by simpa using hi1))
    rw [hmap, List.sum_replicate, hΨ_len_c, smul_eq_mul]
  have henc_len : (encodeCSPInstance Ψ).length = 2 + M * (r₀ + 1) := by
    simp only [encodeCSPInstance_eq, List.length_append, List.length_cons, List.length_nil,
      hΨ_flat_len]
  have hget_Ψ : ∀ (cIdx : ℕ) (hc : cIdx < M) (i : ℕ) (hi : i < r₀ + 1),
      (Ψ.constraints.flatMap fun c ↦
        c.predIdx.val :: List.ofFn (fun j : Fin (F[c.predIdx].arity) ↦
          (c.vars j).val))[cIdx * (r₀ + 1) + i]'(by
        rw [hΨ_flat_len]
        calc cIdx * (r₀ + 1) + i < (cIdx + 1) * (r₀ + 1) := by rw [Nat.add_mul, Nat.one_mul]; omega
          _ ≤ M * (r₀ + 1) := Nat.mul_le_mul_right _ hc) =
      mem (outBase + 3 + cIdx * (r₀ + 1) + i) := by
    intro cIdx hc i hi
    have hc_len : cIdx < Ψ.constraints.length := hΨ_len_c.symm ▸ hc
    have hflat_at : (Ψ.constraints.flatMap fun c ↦
        c.predIdx.val :: List.ofFn (fun j : Fin (F[c.predIdx].arity) ↦
          (c.vars j).val))[cIdx * (r₀ + 1) + i]? =
        some ((let c := Ψ.constraints[cIdx]'hc_len
          c.predIdx.val :: List.ofFn (fun j : Fin (F[c.predIdx].arity) ↦ (c.vars j).val))[i]'(
            (hconst_len _ (List.getElem_mem hc_len)).symm ▸ hi)) := by
      have hsplit : Ψ.constraints =
          Ψ.constraints.take cIdx ++ (Ψ.constraints[cIdx]'hc_len) ::
            Ψ.constraints.drop (cIdx + 1) := by
        conv_lhs => rw [← List.take_append_drop cIdx Ψ.constraints]
        rw [List.drop_eq_getElem_cons hc_len]
      have htake_len : ((Ψ.constraints.take cIdx).flatMap fun c ↦
          c.predIdx.val :: List.ofFn (fun j ↦ (c.vars j).val)).length = cIdx * (r₀ + 1) := by
        rw [List.length_flatMap]
        have hmap : ((Ψ.constraints.take cIdx).map fun c ↦
            (c.predIdx.val :: List.ofFn (fun j ↦ (c.vars j).val)).length) =
            List.replicate cIdx (r₀ + 1) :=
          List.ext_getElem (by simp [hc_len.le]) fun j hj1 _ ↦ by
            simp only [List.getElem_map, List.getElem_replicate]
            exact hconst_len _ (List.mem_of_mem_take (List.getElem_mem (by simpa using hj1)))
        rw [hmap, List.sum_replicate, smul_eq_mul]
      conv_lhs => rw [hsplit]
      rw [List.flatMap_append, List.flatMap_cons,
        List.getElem?_append_right (by rw [htake_len]; omega), htake_len,
        Nat.add_sub_cancel_left,
        List.getElem?_append_left (by rw [hconst_len _ (List.getElem_mem hc_len)]; exact hi),
        List.getElem?_eq_getElem]
    have hflat_lt : cIdx * (r₀ + 1) + i <
        (Ψ.constraints.flatMap fun c ↦
          c.predIdx.val :: List.ofFn (fun j : Fin (F[c.predIdx].arity) ↦
            (c.vars j).val)).length := by
      rw [hΨ_flat_len]
      calc cIdx * (r₀ + 1) + i < (cIdx + 1) * (r₀ + 1) := by rw [Nat.add_mul, Nat.one_mul]; omega
        _ ≤ M * (r₀ + 1) := Nat.mul_le_mul_right _ hc
    have hval_eq := Option.some.inj ((List.getElem?_eq_getElem hflat_lt).symm.trans hflat_at)
    rw [hval_eq]
    have hcons_eq : ∀ {c₁ c₂ : CSPConstraint F N} (_ : c₁ = c₂)
        (hi₁ : i < (c₁.predIdx.val :: List.ofFn fun j : Fin (F[c₁.predIdx].arity) ↦
          (c₁.vars j).val).length)
        (hi₂ : i < (c₂.predIdx.val :: List.ofFn fun j : Fin (F[c₂.predIdx].arity) ↦
          (c₂.vars j).val).length),
        (c₁.predIdx.val :: List.ofFn fun j : Fin (F[c₁.predIdx].arity) ↦
          (c₁.vars j).val)[i]'hi₁ =
        (c₂.predIdx.val :: List.ofFn fun j : Fin (F[c₂.predIdx].arity) ↦
          (c₂.vars j).val)[i]'hi₂ := by
      rintro c₁ _ rfl _ _; rfl
    let b1Fn (q : Fin m') : CSPConstraint F N :=
      { predIdx := idx₀
        vars := fun j ↦
          if hj : j ∈ S₀ then
            ⟨(small_cVar _ (Φ'.constraints[q.val]'q.isLt) (σ ⟨j, hj⟩)).val,
              lt_of_lt_of_le (small_cVar _ _ _).isLt
                (by dsimp only [N]; split_ifs <;> omega)⟩
          else
            ⟨n + q.val % n, lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt _ hn_pos) n)
              (by dsimp only [N]; split_ifs <;> omega)⟩ }
    by_cases hc_b1 : cIdx < m'
    · rw [hw1 cIdx hc_b1 i hi]
      have hopt1 : Ψ.constraints[cIdx]? = some (b1Fn ⟨cIdx, hc_b1⟩) := by
        change ((List.finRange m').map b1Fn ++ _)[cIdx]? = _
        rw [List.getElem?_append_left (by simp [hc_b1]), List.getElem?_map,
          List.getElem?_eq_getElem (by simp [hc_b1]), List.getElem_finRange]
        rfl
      have hc_get : Ψ.constraints[cIdx]'hc_len = b1Fn ⟨cIdx, hc_b1⟩ :=
        Option.some.inj ((List.getElem?_eq_getElem hc_len).symm.trans hopt1)
      rw [hcons_eq hc_get _ (by simpa [r₀, b1Fn] using hi)]
      cases i with
      | zero => rfl
      | succ j =>
        have hj : j < (F[idx₀]).arity := by dsimp only [r₀] at hi; omega
        rw [List.getElem_cons_succ, List.getElem_ofFn]
        dsimp only [b1Fn, degRedWord1]
        simp only [hj, ↓reduceDIte]
        by_cases hS : (⟨j, hj⟩ : Fin (F[idx₀]).arity) ∈ S₀
        · simp only [hS, ↓reduceDIte]
        · simp only [hS, ↓reduceDIte, n]
    · have hge_m : m' ≤ cIdx := Nat.le_of_not_lt hc_b1
      let rem := cIdx - m'
      have hW_pos : 0 < W := Nat.mul_pos (by decide) (Nat.succ_pos _)
      let t := rem / W; let rep := rem % W
      have hrem_lt : rem < nOut * W := by dsimp [rem, M] at hc ⊢; omega
      have ht_lt : t < nOut := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hrem_lt)
      have hrep_lt : rep < W := Nat.mod_lt rem hW_pos
      have hcIdx_eq : cIdx = m' + t * W + rep := by
        have hd := Nat.div_add_mod rem W
        dsimp only [t, rep, rem] at hd ⊢; rw [Nat.mul_comm] at hd; omega
      have hmem_idx : mem (outBase + 3 + cIdx * (r₀ + 1) + i) = degRedWord2 idx₀ A k n t i := by
        rw [hcIdx_eq]; exact hw2 t ht_lt rep hrep_lt i hi
      rw [hmem_idx]
      have huv_bound : ∀ t₀ : ℕ, t₀ < nOut → (degRedUV zt k n t₀).1 < N ∧
          (degRedUV zt k n t₀).2 < N := fun t₀ ht₀ ↦ by
        dsimp only [N, nOut] at ht₀ ⊢; rw [degRedUV_eq]
        split_ifs at ht₀ ⊢
        · have ht_div : t₀ / k < n := Nat.div_lt_of_lt_mul ht₀
          have hmod := Nat.mod_lt (t₀ / k + t₀ % k + 1) hn_pos; omega
        · have ht_div : t₀ / 3 < n := Nat.div_lt_of_lt_mul ht₀; omega
      let b2c (t₀ : Fin nOut) : CSPConstraint F N :=
        { predIdx := idx₀
          vars := fun j ↦
            if j ∈ A then ⟨(degRedUV zt k n t₀.val).1, (huv_bound t₀.val t₀.isLt).1⟩
            else ⟨(degRedUV zt k n t₀.val).2, (huv_bound t₀.val t₀.isLt).2⟩ }
      let b2Fn (t₀ : Fin nOut) : List (CSPConstraint F N) := List.replicate W (b2c t₀)
      have hc_get : Ψ.constraints[cIdx]'hc_len = b2c ⟨t, ht_lt⟩ := by
        have hopt0 : Ψ.constraints[cIdx]? =
            ((List.finRange nOut).flatMap b2Fn)[t * W + rep]? := by
          change ((List.finRange m').map b1Fn ++ (List.finRange nOut).flatMap b2Fn)[cIdx]? = _
          rw [List.getElem?_append_right (by simp [hge_m]), List.length_map,
            List.length_finRange, show cIdx - m' = t * W + rep from by omega]
        have hsplit : List.finRange nOut =
            (List.finRange nOut).take t ++ ⟨t, ht_lt⟩ :: (List.finRange nOut).drop (t + 1) := by
          conv_lhs => rw [← List.take_append_drop t (List.finRange nOut)]
          rw [List.drop_eq_getElem_cons (by simp [ht_lt]), List.getElem_finRange]; simp
        have htake_w : (((List.finRange nOut).take t).flatMap b2Fn).length = t * W := by
          rw [List.length_flatMap]; simp [b2Fn, ht_lt.le]
        have hopt : (((List.finRange nOut).flatMap b2Fn))[t * W + rep]? =
            some ((b2Fn ⟨t, ht_lt⟩)[rep]'(by simp [b2Fn, hrep_lt])) := by
          conv_lhs => rw [hsplit]
          rw [List.flatMap_append, List.flatMap_cons,
            List.getElem?_append_right (by rw [htake_w]; omega), htake_w,
            Nat.add_sub_cancel_left,
            List.getElem?_append_left (by simp [b2Fn, hrep_lt]),
            List.getElem?_eq_getElem]
        have hres := Option.some.inj
          ((List.getElem?_eq_getElem hc_len).symm.trans (hopt0.trans hopt))
        simpa [b2Fn] using hres
      rw [hcons_eq hc_get _ (by simpa [r₀, b2c] using hi)]
      cases i with
      | zero => rfl
      | succ j =>
        have hj : j < (F[idx₀]).arity := by dsimp only [r₀] at hi; omega
        rw [List.getElem_cons_succ, List.getElem_ofFn]
        dsimp only [b2c, degRedWord2, zt]
        simp only [hj, ↓reduceDIte]
        by_cases hA : (⟨j, hj⟩ : Fin (F[idx₀]).arity) ∈ A <;>
          simp only [hA, ↓reduceIte]
  refine ⟨outputList_eq_iff.mpr ⟨by rw [hm0, henc_len], fun idx ↦ ?_⟩, henc_len⟩
  rcases idx with ⟨idxVal, hidx_lt'⟩
  dsimp only [outputList] at hidx_lt'
  rw [henc_len] at hidx_lt'
  cases idxVal with
  | zero =>
    change mem (outBase + 1 + 0) = _
    rw [Nat.add_zero, hm1]; rfl
  | succ idx1 =>
    cases idx1 with
    | zero =>
      change mem (outBase + 1 + 1) = _
      rw [show outBase + 1 + 1 = outBase + 2 from by omega, hm2]
      exact hΨ_len_c.symm
    | succ remIdx =>
      have hrem_lt : remIdx < M * (r₀ + 1) := by omega
      let cIdx := remIdx / (r₀ + 1)
      let off := remIdx % (r₀ + 1)
      have hcIdx_lt : cIdx < M :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hrem_lt)
      have hoff_lt : off < r₀ + 1 := Nat.mod_lt _ (by omega)
      have hrem_eq : cIdx * (r₀ + 1) + off = remIdx := by
        dsimp [cIdx, off]; rw [Nat.mul_comm]; exact Nat.div_add_mod remIdx (r₀ + 1)
      change mem (outBase + 1 + (remIdx + 2)) = (encodeCSPInstance Ψ)[remIdx + 2]'_
      simp only [encodeCSPInstance_eq, List.cons_append, List.nil_append, List.getElem_cons_succ]
      rw [show outBase + 1 + (remIdx + 2) = outBase + 3 + cIdx * (r₀ + 1) + off from by omega,
        ← hget_Ψ cIdx hcIdx_lt off hoff_lt]
      simp only [hrem_eq]

/-- Execution certificate for `degRedEmitCode` (`O(m' + n)` steps and memory footprint). -/
theorem exec_degRedEmitCode {F : ConstraintFamily} (idx₀ : Fin F.length)
    (S₀ : Finset (Fin (F[idx₀]).arity)) (σ : S₀ → Fin 3)
    (A : Finset (Fin (F[idx₀]).arity)) {k w : ℕ}
    (Φ' : CSPInstance [ConstraintPred.mk 3
      (fun y ↦ (F[idx₀]).pred (fun j ↦ if hj : j ∈ S₀ then y (σ ⟨j, hj⟩) else false))])
    (hk : 2 ≤ k) (hn : 2 * k ≤ Φ'.n)
    (hfit : Fits w ((40 * (k + 4) * ((F[idx₀]).arity + F.length + 2)) *
      (Φ'.n + Φ'.constraints.length + 4))) :
    let Ψ := degRedInstance idx₀ S₀ σ A k Φ' hk hn
    let C_B := 40 * (k + 4) * ((F[idx₀]).arity + F.length + 2)
    ∃ y : Data 20,
      ExecWithin w (degRedEmitCode idx₀ S₀ σ A k) (.init (encodeCSPInstance Φ')) y
        (C_B * (Φ'.n + Φ'.constraints.length + 4)) ∧
      outputList y.mem (y.regs 2) = encodeCSPInstance Ψ ∧
      y.regs 2 + (encodeCSPInstance Ψ).length + 1 ≤ y.regs 19 ∧
      y.regs 19 ≤ C_B * (Φ'.n + Φ'.constraints.length + 4) ∧
      ∀ a, y.regs 19 ≤ a → y.mem a = 0 := by
  extract_lets Ψ C_B
  let r₀ := (F[idx₀]).arity
  let φ := (F[idx₀]).pred
  let φ' : (Fin 3 → Bool) → Bool :=
    fun y ↦ φ (fun j ↦ if hj : j ∈ S₀ then y (σ ⟨j, hj⟩) else false)
  let zt := φ (fun _ ↦ false)
  let n := Φ'.n
  let m' := Φ'.constraints.length
  have hn_pos : 0 < n := by dsimp only [n]; omega
  have hk_pos : 0 < k := by omega
  let C_scale : ℕ := if zt then 2 else 5
  let C_out : ℕ := if zt then k else 3
  let N := C_scale * n
  let W := 8 * (m' / n + 1)
  let nOut := C_out * n
  let M := m' + nOut * W
  let outBase := 4 + 4 * m'
  let topCap := C_B * (n + m' + 4)
  have hbd : ∀ v ≤ topCap, Fits w v := fun _ hv ↦ hfit.of_le hv
  have hnW_le : n * W ≤ 8 * (m' + n) := by
    have h1 : n * (m' / n) ≤ m' := Nat.mul_div_le m' n
    have h2 : n * W = 8 * (n * (m' / n) + n) := by dsimp only [W]; ring
    omega
  have hCout_le : C_out ≤ k + 3 := by dsimp only [C_out]; split_ifs <;> omega
  have hnOutW_le : nOut * W ≤ 8 * (k + 3) * (m' + n) := by
    calc C_out * n * W = C_out * (n * W) := by ring
      _ ≤ (k + 3) * (8 * (m' + n)) := Nat.mul_le_mul hCout_le hnW_le
      _ = 8 * (k + 3) * (m' + n) := by ring
  have hM_le : M ≤ (8 * k + 25) * (n + m' + 4) := by
    have h1 : m' ≤ 1 * (n + m' + 4) := by omega
    have h2 : 8 * (k + 3) * (m' + n) ≤ (8 * k + 24) * (n + m' + 4) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h3 : 1 * (n + m' + 4) + (8 * k + 24) * (n + m' + 4) =
        (8 * k + 25) * (n + m' + 4) := by ring
    dsimp only [M]; omega
  have hKR_ge8 : 8 ≤ (k + 4) * (r₀ + F.length + 2) :=
    Nat.mul_le_mul (by omega : 4 ≤ k + 4) (by omega : 2 ≤ r₀ + F.length + 2)
  have hCB_split : 4 + (8 * k + 25) * (r₀ + 1) ≤ C_B := by
    have hp : (8 * k + 25) * (r₀ + 1) ≤ (8 * (k + 4)) * (r₀ + F.length + 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    have heq : (8 * (k + 4)) * (r₀ + F.length + 2) = 8 * ((k + 4) * (r₀ + F.length + 2)) := by ring
    have hcb : C_B = 40 * ((k + 4) * (r₀ + F.length + 2)) := by dsimp only [C_B]; ring
    omega
  have houtEnd_le : outBase + 5 + M * (r₀ + 1) ≤ topCap := by
    have h1 : outBase + 5 ≤ 4 * (n + m' + 4) := by dsimp only [outBase]; omega
    have h2 : M * (r₀ + 1) ≤ ((8 * k + 25) * (r₀ + 1)) * (n + m' + 4) := by
      calc M * (r₀ + 1) ≤ ((8 * k + 25) * (n + m' + 4)) * (r₀ + 1) :=
            Nat.mul_le_mul_right (r₀ + 1) hM_le
        _ = ((8 * k + 25) * (r₀ + 1)) * (n + m' + 4) := by ring
    calc outBase + 5 + M * (r₀ + 1)
        ≤ 4 * (n + m' + 4) + ((8 * k + 25) * (r₀ + 1)) * (n + m' + 4) := Nat.add_le_add h1 h2
      _ = (4 + (8 * k + 25) * (r₀ + 1)) * (n + m' + 4) := by ring
      _ ≤ C_B * (n + m' + 4) := Nat.mul_le_mul_right _ hCB_split
  have hCB_k : 80 * (k + 4) ≤ C_B := by
    calc 80 * (k + 4) = 40 * (k + 4) * 2 := by ring
      _ ≤ 40 * (k + 4) * (r₀ + F.length + 2) := Nat.mul_le_mul_left _ (by omega)
  have hCB_top : C_B ≤ topCap := Nat.le_mul_of_pos_right C_B (by omega)
  have hf2 : Fits w 2 := hbd 2 (by omega)
  have hf3 : Fits w 3 := hbd 3 (by omega)
  have hfk : Fits w k := hbd k (by omega)
  have hN_le : N ≤ topCap := by
    have hcs5 : C_scale ≤ 5 := by dsimp only [C_scale]; split_ifs <;> omega
    have h1 : C_scale * n ≤ 5 * (n + m' + 4) :=
      (Nat.mul_le_mul_right n hcs5).trans
        (Nat.mul_le_mul_left 5 ((Nat.le_add_right n m').trans (Nat.le_add_right _ 4)))
    exact h1.trans (Nat.mul_le_mul_right (n + m' + 4) (by omega))
  have hW_le : W ≤ topCap := by
    have h1 : m' / n ≤ m' := Nat.div_le_self m' n
    have h2 : W ≤ 8 * (n + m' + 4) := by dsimp only [W]; omega
    exact h2.trans (Nat.mul_le_mul_right (n + m' + 4) (by omega))
  have hnOut_le : nOut ≤ topCap := by
    have h1 : nOut ≤ (k + 3) * (n + m' + 4) :=
      (Nat.mul_le_mul_right n hCout_le).trans
        (Nat.mul_le_mul_left (k + 3) ((Nat.le_add_right n m').trans (Nat.le_add_right _ 4)))
    exact h1.trans (Nat.mul_le_mul_right (n + m' + 4) (by omega))
  obtain ⟨p0, ePre, hp0_0, hp0_1, hp0_2, hp0_3, hp0_9, hp0_10, hp0_12, hp0_13, hp0_14,
    hp0_m_pre, hp0_h0, hp0_h1, hp0_h2, hp0_m_zero⟩ :=
    exec_degRedPre idx₀ S₀ σ Φ' hn hk hfit
  let src2 (i : ℕ) : Fin 20 :=
    match i with
    | 0 => 13
    | j + 1 =>
      if hj : j < r₀ then
        if (⟨j, hj⟩ : Fin r₀) ∈ A then 7 else 8
      else 13
  let word1 := degRedWord1 idx₀ S₀ σ Φ'
  let word2 := degRedWord2 idx₀ A k n
  obtain ⟨q0, eq0, hq0_0, hq0_2, hq0_3, hq0_10, hq0_12, hq0_13, hq0_14, hq0_h0,
    hq0_h1, hq0_h2, hq0_w1, hq0_zero⟩ :=
    exec_degRedB1 idx₀ S₀ σ (N := N) (W := W) (nOut := nOut) (M := M) (outBase := outBase)
      (topCap := topCap) Φ' hn hk
      (by
        have h2n : 2 * n ≤ N := by dsimp only [N, C_scale]; split_ifs <;> omega
        exact h2n.trans hN_le)
      (Nat.le_add_right _ _) rfl houtEnd_le
      (by dsimp only [topCap, C_B]; exact hfit)
      p0 hp0_0 hp0_1 hp0_2 hp0_3 hp0_9 hp0_10 hp0_12 hp0_13 hp0_14
      hp0_m_pre hp0_h0 hp0_h1 hp0_h2 hp0_m_zero
  -- Reset `r9 := 0` before Block 2 (`q0` → `q1`):
  let q1 := q0.set 9 0
  have eq1 : ExecWithin (B := .standard) w (.op (.const 9 0)) q0 q1 1 :=
    ExecWithin.const (fits_zero w)
  -- Block 2 outer loop (`q1` → `rF`, `t = 0 .. nOut - 1`):
  let B2Inv (t : ℕ) (s : Data 20) : Prop :=
    t ≤ nOut ∧
    s.regs 0 = n ∧ s.regs 2 = outBase ∧
    s.regs 3 = outBase + 3 + (m' + t * W) * (r₀ + 1) ∧ s.regs 9 = t ∧
    s.regs 10 = 1 ∧ s.regs 12 = W ∧ s.regs 13 = idx₀.val ∧ s.regs 14 = nOut ∧
    s.mem outBase = 2 + M * (r₀ + 1) ∧
    s.mem (outBase + 1) = N ∧
    s.mem (outBase + 2) = M ∧
    (∀ (q' : ℕ) (hq' : q' < m') (i : ℕ), i < r₀ + 1 →
      s.mem (outBase + 3 + q' * (r₀ + 1) + i) = word1 q' hq' i) ∧
    (∀ (t' : ℕ), t' < t → ∀ (rep : ℕ), rep < W → ∀ (i : ℕ), i < r₀ + 1 →
      s.mem (outBase + 3 + (m' + t' * W + rep) * (r₀ + 1) + i) = word2 t' i) ∧
    (∀ a, outBase + 3 + (m' + t * W) * (r₀ + 1) ≤ a → s.mem a = 0)
  have hB2_init : B2Inv 0 q1 :=
    ⟨Nat.zero_le nOut, by simp [q1, hq0_0, n], by simp [q1, hq0_2],
      by simpa [q1, m', r₀] using hq0_3,
      by simp [q1], by simp [q1, hq0_10], by simp [q1, hq0_12], by simp [q1, hq0_13],
      by simp [q1, hq0_14], hq0_h0, hq0_h1, hq0_h2, hq0_w1,
      fun _ ht ↦ absurd ht (Nat.not_lt_zero _), by simpa [q1, m', r₀] using hq0_zero⟩
  have hB2_step : ∀ s : Data 20, B2Inv (s.regs 9) s → s.regs 9 < nOut →
      ∃ z : Data 20,
        ExecWithin w
          (.seq
            (if zt then
              .seq (.op (.const 18 k)) <|
              .seq (.op (.bin .div 17 9 18)) <|
              .seq (.op (.bin .mod 8 9 18)) <|
              .seq (.op (.bin .add 7 0 17)) <|
              .seq (.op (.bin .add 8 17 8)) <|
              .seq (.op (.bin .add 8 8 10)) <|
              .seq (.op (.bin .mod 8 8 0)) <|
              .op (.bin .add 8 0 8)
            else
              .seq (.op (.const 18 3)) <|
              .seq (.op (.bin .div 7 9 18)) <|
              .seq (.op (.bin .add 8 0 0)) <|
              .op (.bin .add 8 8 9)) <|
           .seq (.op (.const 11 0)) <|
           .seq (.loop (.lt 11 12)
             (.seq (storeTupleCode 3 10 src2 (r₀ + 1)) (.op (.bin .add 11 11 10)))) <|
           .op (.bin .add 9 9 10)) s z ((2 * r₀ + 6) * (W + 1) + 15) ∧
        B2Inv (s.regs 9 + 1) z ∧ z.regs 9 = s.regs 9 + 1 := by
    intro s hs ht_lt
    set t := s.regs 9
    obtain ⟨_, hs0, hs2, hs3, _, hs10, hs12, hs13, hs14, hsh0, hsh1, hsh2, hsw1, hsw2, hszero⟩ :=
      hs
    -- Execute `computeUV` (`s` → `v0`, ≤ 8 instructions):
    have hUV : ∃ v0 : Data 20,
        ExecWithin w
          (if zt then
            .seq (.op (.const 18 k)) <|
            .seq (.op (.bin .div 17 9 18)) <|
            .seq (.op (.bin .mod 8 9 18)) <|
            .seq (.op (.bin .add 7 0 17)) <|
            .seq (.op (.bin .add 8 17 8)) <|
            .seq (.op (.bin .add 8 8 10)) <|
            .seq (.op (.bin .mod 8 8 0)) <|
            .op (.bin .add 8 0 8)
          else
            .seq (.op (.const 18 3)) <|
            .seq (.op (.bin .div 7 9 18)) <|
            .seq (.op (.bin .add 8 0 0)) <|
            .op (.bin .add 8 8 9)) s v0 8 ∧
        v0.mem = s.mem ∧
        v0.regs 7 = (degRedUV zt k n t).1 ∧
        v0.regs 8 = (degRedUV zt k n t).2 ∧
        ∀ r : Fin 20, r ≠ 7 → r ≠ 8 → r ≠ 17 → r ≠ 18 → v0.regs r = s.regs r := by
      have hbinUV := @degRed_bin_exec w topCap hbd
      have h2n_top : 2 * n ≤ topCap := by
        have h2n : 2 * n ≤ N := by dsimp only [N, C_scale]; split_ifs <;> omega
        exact h2n.trans hN_le
      by_cases hzt : zt = true
      · simp only [hzt, ↓reduceIte, degRedUV_eq]
        have ht_kn : t < k * n := by simpa only [nOut, C_out, hzt, ↓reduceIte] using ht_lt
        have hb_lt : t / k < n := Nat.div_lt_of_lt_mul ht_kn
        have hrem_lt : t % k < k := Nat.mod_lt t hk_pos
        let c1 := s.set 18 k; let c2 := c1.set 17 (t / k); let c3 := c2.set 8 (t % k)
        let c4 := c3.set 7 (n + t / k); let c5 := c4.set 8 (t / k + t % k)
        let c6 := c5.set 8 (t / k + t % k + 1); let c7 := c6.set 8 ((t / k + t % k + 1) % n)
        let c8 := c7.set 8 (n + (t / k + t % k + 1) % n)
        have ec1 : ExecWithin (B := .standard) w (.op (.const 18 k)) s c1 1 := ExecWithin.const hfk
        have ec2 := hbinUV (op := .div) (d := 17) (a := 9) (b := 18) (st := c1) (t / k)
          (by simp [c1, t, BinOp.eval]) (by omega)
        have ec3 := hbinUV (op := .mod) (d := 8) (a := 9) (b := 18) (st := c2) (t % k)
          (by simp [c2, c1, t, BinOp.eval]) (by have : 2 * k ≤ n := hn; omega)
        have ec4 := hbinUV (op := .add) (d := 7) (a := 0) (b := 17) (st := c3) (n + t / k)
          (by simp [c3, c2, c1, hs0, BinOp.eval]) (by omega)
        have ec5 := hbinUV (op := .add) (d := 8) (a := 17) (b := 8) (st := c4) (t / k + t % k)
          (by simp [c4, c3, c2, BinOp.eval]) (by have : 2 * k ≤ n := hn; omega)
        have ec6 := hbinUV (op := .add) (d := 8) (a := 8) (b := 10) (st := c5) (t / k + t % k + 1)
          (by simp [c5, c4, c3, c2, c1, hs10, BinOp.eval]) (by have : 2 * k ≤ n := hn; omega)
        have ec7 := hbinUV (op := .mod) (d := 8) (a := 8) (b := 0) (st := c6)
          ((t / k + t % k + 1) % n)
          (by simp [c6, c5, c4, c3, c2, c1, hs0, BinOp.eval])
          (by have := Nat.mod_lt (t / k + t % k + 1) hn_pos; omega)
        have ec8 := hbinUV (op := .add) (d := 8) (a := 0) (b := 8) (st := c7)
          (n + (t / k + t % k + 1) % n)
          (by simp [c7, c6, c5, c4, c3, c2, c1, hs0, BinOp.eval])
          (by have := Nat.mod_lt (t / k + t % k + 1) hn_pos; omega)
        refine ⟨c8, (ec1.seq (ec2.seq (ec3.seq (ec4.seq (ec5.seq (ec6.seq (ec7.seq ec8))))))).mono
            (by decide),
          rfl, by simp [c8, c7, c6, c5, c4], by simp [c8], fun r h7 h8 h17 h18 ↦ ?_⟩
        simp [c8, c7, c6, c5, c4, c3, c2, c1, Function.update_of_ne h7, Function.update_of_ne h8,
          Function.update_of_ne h17, Function.update_of_ne h18]
      · have hzt' : zt = false := Bool.eq_false_iff.mpr hzt
        simp only [hzt', Bool.false_eq_true, ↓reduceIte, degRedUV_eq]
        have ht_3n : t < 3 * n := by simpa only [nOut, C_out, hzt', Bool.false_eq_true,
          ↓reduceIte] using ht_lt
        have h5n_top : 5 * n ≤ topCap := by
          simpa only [N, C_scale, hzt', Bool.false_eq_true, ↓reduceIte] using hN_le
        let c1 := s.set 18 3; let c2 := c1.set 7 (t / 3)
        let c3 := c2.set 8 (2 * n); let c4 := c3.set 8 (2 * n + t)
        have ec1 : ExecWithin (B := .standard) w (.op (.const 18 3)) s c1 1 := ExecWithin.const hf3
        have ec2 := hbinUV (op := .div) (d := 7) (a := 9) (b := 18) (st := c1) (t / 3)
          (by simp [c1, t, BinOp.eval]) (by omega)
        have ec3 := hbinUV (op := .add) (d := 8) (a := 0) (b := 0) (st := c2) (2 * n)
          (by simp [c2, c1, hs0, BinOp.eval]; omega) (by omega)
        have ec4 := hbinUV (op := .add) (d := 8) (a := 8) (b := 9) (st := c3) (2 * n + t)
          (by simp [c3, c2, c1, t, BinOp.eval]) (by omega)
        refine ⟨c4, (ec1.seq (ec2.seq (ec3.seq ec4))).mono (by decide),
          rfl, by simp [c4, c3, c2], by simp [c4], fun r h7 h8 _ h18 ↦ ?_⟩
        simp [c4, c3, c2, c1, Function.update_of_ne h7, Function.update_of_ne h8,
          Function.update_of_ne h18]
    obtain ⟨v0, ev0, hv0_m, hv0_7, hv0_8, hv0_keep⟩ := hUV
    let v1 := v0.set 11 0
    have ev1 : ExecWithin (B := .standard) w (.op (.const 11 0)) v0 v1 1 :=
      ExecWithin.const (fits_zero w)
    -- Inner `rep < W` loop (`v1` → `vF`):
    let RepInv (rep : ℕ) (u : Data 20) : Prop :=
      rep ≤ W ∧
      u.regs 0 = n ∧ u.regs 2 = outBase ∧
      u.regs 3 = outBase + 3 + (m' + t * W + rep) * (r₀ + 1) ∧
      u.regs 7 = (degRedUV zt k n t).1 ∧ u.regs 8 = (degRedUV zt k n t).2 ∧
      u.regs 9 = t ∧ u.regs 10 = 1 ∧ u.regs 11 = rep ∧ u.regs 12 = W ∧
      u.regs 13 = idx₀.val ∧ u.regs 14 = nOut ∧
      u.mem outBase = 2 + M * (r₀ + 1) ∧ u.mem (outBase + 1) = N ∧ u.mem (outBase + 2) = M ∧
      (∀ (q' : ℕ) (hq' : q' < m') (i : ℕ), i < r₀ + 1 →
        u.mem (outBase + 3 + q' * (r₀ + 1) + i) = word1 q' hq' i) ∧
      (∀ (t' : ℕ), t' < t → ∀ (r' : ℕ), r' < W → ∀ (i : ℕ), i < r₀ + 1 →
        u.mem (outBase + 3 + (m' + t' * W + r') * (r₀ + 1) + i) = word2 t' i) ∧
      (∀ (r' : ℕ), r' < rep → ∀ (i : ℕ), i < r₀ + 1 →
        u.mem (outBase + 3 + (m' + t * W + r') * (r₀ + 1) + i) = word2 t i) ∧
      (∀ a, outBase + 3 + (m' + t * W + rep) * (r₀ + 1) ≤ a → u.mem a = 0)
    have hRep_init : RepInv 0 v1 :=
      ⟨Nat.zero_le W,
        by simp [v1, hv0_keep 0 (by decide) (by decide) (by decide) (by decide), hs0],
        by simp [v1, hv0_keep 2 (by decide) (by decide) (by decide) (by decide), hs2],
        by simpa [v1, hv0_keep 3 (by decide) (by decide) (by decide) (by decide)] using hs3,
        by simp [v1, hv0_7], by simp [v1, hv0_8],
        by simp [v1, hv0_keep 9 (by decide) (by decide) (by decide) (by decide), t],
        by simp [v1, hv0_keep 10 (by decide) (by decide) (by decide) (by decide), hs10],
        by simp [v1],
        by simp [v1, hv0_keep 12 (by decide) (by decide) (by decide) (by decide), hs12],
        by simp [v1, hv0_keep 13 (by decide) (by decide) (by decide) (by decide), hs13],
        by simp [v1, hv0_keep 14 (by decide) (by decide) (by decide) (by decide), hs14],
        by simp [v1, hv0_m, hsh0], by simp [v1, hv0_m, hsh1], by simp [v1, hv0_m, hsh2],
        fun q' hq' i hi ↦ by simpa [v1, hv0_m] using hsw1 q' hq' i hi,
        fun t' ht' r' hr' i hi ↦ by simpa [v1, hv0_m] using hsw2 t' ht' r' hr' i hi,
        fun _ hr ↦ absurd hr (Nat.not_lt_zero _),
        fun a ha ↦ by simpa [v1, hv0_m] using hszero a (by simpa using ha)⟩
    have hRep_step : ∀ u : Data 20, RepInv (u.regs 11) u → u.regs 11 < W →
        ∃ u' : Data 20,
          ExecWithin w (.seq (storeTupleCode 3 10 src2 (r₀ + 1)) (.op (.bin .add 11 11 10)))
            u u' (2 * r₀ + 4) ∧
          RepInv (u.regs 11 + 1) u' ∧ u'.regs 11 = u.regs 11 + 1 := by
      intro u hu hrep_lt
      set rep := u.regs 11
      obtain ⟨_, hu0, hu2, hu3, hu7, hu8, hu9, hu10, _, hu12, hu13, hu14, huh0, huh1, huh2,
        huw1, huw2, huw_cur, huzero⟩ := hu
      have hsrc2_ne : ∀ i < r₀ + 1, (3 : Fin 20) ≠ src2 i := fun i _ ↦ by
        refine Fin.ne_of_val_ne ?_
        change 3 ≠ (src2 i).val
        cases i with
        | zero => dsimp only [src2]; omega
        | succ j =>
          dsimp only [src2]
          by_cases hj : j < r₀
          · rw [dite_eq_left hj]
            by_cases hA : (⟨j, hj⟩ : Fin r₀) ∈ A
            · rw [ite_eq_left hA]; omega
            · rw [ite_eq_right hA]; omega
          · rw [dite_eq_right hj]; omega
      have hidx_lt_M : m' + t * W + rep + 1 ≤ M := by
        have h1 : t * W + (rep + 1) ≤ (t + 1) * W := by rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : (t + 1) * W ≤ nOut * W := Nat.mul_le_mul_right W (Nat.succ_le_of_lt ht_lt)
        calc m' + t * W + rep + 1 = m' + (t * W + (rep + 1)) := by ring
          _ ≤ m' + nOut * W := Nat.add_le_add_left (h1.trans h2) m'
      have hptr_fit : u.regs 3 + (r₀ + 1) ≤ topCap := by
        rw [hu3]
        have hmul : (m' + t * W + rep + 1) * (r₀ + 1) ≤ M * (r₀ + 1) :=
          Nat.mul_le_mul_right (r₀ + 1) hidx_lt_M
        have hlin : outBase + 3 + (m' + t * W + rep) * (r₀ + 1) + (r₀ + 1) ≤
            outBase + 5 + M * (r₀ + 1) := by
          calc outBase + 3 + (m' + t * W + rep) * (r₀ + 1) + (r₀ + 1)
              = outBase + 3 + (m' + t * W + rep + 1) * (r₀ + 1) := by ring
            _ ≤ outBase + 3 + M * (r₀ + 1) := Nat.add_le_add_left hmul _
            _ ≤ outBase + 5 + M * (r₀ + 1) :=
              Nat.add_le_add_right (Nat.add_le_add_left (by decide) outBase) _
        exact hlin.trans houtEnd_le
      obtain ⟨uA, euA, huA_3, huA_in, huA_out, huA_f⟩ :=
        exec_storeTupleCode (w := w) 3 10 src2 (r₀ + 1) u (by decide) hsrc2_ne hu10
          (hbd _ hptr_fit)
      have hsrc2_val : ∀ i < r₀ + 1, u.regs (src2 i) = word2 t i := fun i hi ↦ by
        cases i with
        | zero => exact hu13
        | succ j =>
          have hj : j < (F[idx₀]).arity := Nat.lt_of_succ_lt_succ hi
          dsimp only [src2, word2, degRedWord2, zt, φ, r₀]
          rw [dite_eq_left hj, dite_eq_left hj]
          split_ifs <;> [exact hu7; exact hu8]
      let u' := uA.set 11 (rep + 1)
      have eu' : ExecWithin w (.op (.bin .add 11 11 10)) uA u' 1 := by
        have hev : BinOp.add.eval (uA.regs 11) (uA.regs 10) = rep + 1 := by
          rw [huA_f 11 (by decide), huA_f 10 (by decide), hu10]; rfl
        have hf : Fits w (BinOp.add.eval (uA.regs 11) (uA.regs 10)) := by
          rw [hev]; exact hbd _ ((Nat.succ_le_of_lt hrep_lt).trans hW_le)
        simpa only [u', hev] using (ExecWithin.bin hf : ExecWithin w _ uA _ 1)
      refine ⟨u', (euA.seq eu').mono (Nat.le_of_eq (by ring)),
        ⟨Nat.succ_le_of_lt hrep_lt,
          by simp [u', huA_f 0 (by decide), hu0], by simp [u', huA_f 2 (by decide), hu2],
          by simp only [u', Data.set_regs, Function.update_of_ne (by decide : (3 : Fin 20) ≠ 11),
               huA_3, hu3]; ring,
          by simp [u', huA_f 7 (by decide), hu7], by simp [u', huA_f 8 (by decide), hu8],
          by simp [u', huA_f 9 (by decide), hu9], by simp [u', huA_f 10 (by decide), hu10],
          by simp [u'], by simp [u', huA_f 12 (by decide), hu12],
          by simp [u', huA_f 13 (by decide), hu13], by simp [u', huA_f 14 (by decide), hu14],
          by simp only [u', Data.set_mem]; rw [huA_out _ (by rw [hu3]; omega)]; exact huh0,
          by simp only [u', Data.set_mem]; rw [huA_out _ (by rw [hu3]; omega)]; exact huh1,
          by simp only [u', Data.set_mem]; rw [huA_out _ (by rw [hu3]; omega)]; exact huh2,
          fun q' hq' i hi ↦ by
            simp only [u', Data.set_mem]
            have hlt_a : q' * (r₀ + 1) + i < (m' + t * W + rep) * (r₀ + 1) := by
              calc q' * (r₀ + 1) + i < (q' + 1) * (r₀ + 1) := by
                    rw [Nat.add_mul, Nat.one_mul]; omega
                _ ≤ m' * (r₀ + 1) := Nat.mul_le_mul_right _ hq'
                _ ≤ (m' + t * W + rep) * (r₀ + 1) := Nat.mul_le_mul_right _ (by omega)
            rw [huA_out _ (by rw [hu3]; omega)]; exact huw1 q' hq' i hi,
          fun t' ht' r' hr' i hi ↦ by
            simp only [u', Data.set_mem]
            have hidx : m' + t' * W + r' + 1 ≤ m' + t * W + rep := by
              have h1 : t' * W + (r' + 1) ≤ (t' + 1) * W := by rw [Nat.add_mul, Nat.one_mul]; omega
              have h2 : (t' + 1) * W ≤ t * W := Nat.mul_le_mul_right W ht'
              omega
            have hstep1 : (m' + t' * W + r' + 1) * (r₀ + 1) =
                (m' + t' * W + r') * (r₀ + 1) + (r₀ + 1) := by ring
            have hlt_a : (m' + t' * W + r') * (r₀ + 1) + i < (m' + t * W + rep) * (r₀ + 1) :=
              lt_of_lt_of_le (by rw [hstep1]; omega) (Nat.mul_le_mul_right _ hidx)
            rw [huA_out _ (by rw [hu3]; omega)]; exact huw2 t' ht' r' hr' i hi,
          fun r' hr' i hi ↦ ?_,
          fun a ha ↦ by
            simp only [u', Data.set_mem]
            have hstep1 : (m' + t * W + (rep + 1)) * (r₀ + 1) =
                (m' + t * W + rep) * (r₀ + 1) + (r₀ + 1) := by ring
            rw [hstep1] at ha; rw [huA_out a (by rw [hu3]; omega)]; exact huzero a (by omega)⟩,
        by simp [u']⟩
      simp only [u', Data.set_mem]
      by_cases hrr : r' = rep
      · subst hrr; rw [← hu3, huA_in i hi, hsrc2_val i hi]
      · have hstep1 : (m' + t * W + r' + 1) * (r₀ + 1) =
            (m' + t * W + r') * (r₀ + 1) + (r₀ + 1) := by ring
        have hlt_a : (m' + t * W + r') * (r₀ + 1) + i < (m' + t * W + rep) * (r₀ + 1) :=
          lt_of_lt_of_le (by rw [hstep1]; omega) (Nat.mul_le_mul_right _ (by omega))
        rw [huA_out _ (by rw [hu3]; omega)]; exact huw_cur r' (by omega) i hi
    have hv1_11 : v1.regs 11 = 0 := by simp [v1]
    obtain ⟨vF, evF, hvF_Rep, _⟩ := ExecWithin.loop_count RepInv
      (fun u hu ↦ hu.2.2.2.2.2.2.2.2.2.1)
      hRep_step
      (by rw [hv1_11]; exact Nat.zero_le W)
      (hv1_11.symm ▸ hRep_init)
    obtain ⟨_, hvF_0, hvF_2, hvF_3, _, _, hvF_9, hvF_10, _, hvF_12, hvF_13, hvF_14, hvF_h0,
      hvF_h1, hvF_h2, hvF_w1, hvF_w2, hvF_wc, hvF_zero⟩ := hvF_Rep
    let z := vF.set 9 (t + 1)
    have ez : ExecWithin w (.op (.bin .add 9 9 10)) vF z 1 := by
      have hev : BinOp.add.eval (vF.regs 9) (vF.regs 10) = t + 1 := by
        simp [BinOp.eval, hvF_9, hvF_10]
      have hf : Fits w (BinOp.add.eval (vF.regs 9) (vF.regs 10)) := by
        rw [hev]; exact hbd _ ((Nat.succ_le_of_lt ht_lt).trans hnOut_le)
      simpa only [z, hev] using (ExecWithin.bin hf : ExecWithin w _ vF _ 1)
    obtain ⟨n_in, hn_in, e_in⟩ := ev0.seq (ev1.seq (evF.seq ez))
    rw [hv1_11, Nat.sub_zero, show 2 * r₀ + 4 + 2 = 2 * r₀ + 6 from by omega] at hn_in
    have hstep_b2 : n_in ≤ (2 * r₀ + 6) * (W + 1) + 15 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (2 * r₀ + 6) W]
      omega
    refine ⟨z, ⟨n_in, hstep_b2, e_in⟩,
      ⟨Nat.succ_le_of_lt ht_lt,
        by simp [z, hvF_0], by simp [z, hvF_2],
        by simp only [z, Data.set_regs, Function.update_of_ne (by decide : (3 : Fin 20) ≠ 9),
             hvF_3]; ring,
        by simp [z], by simp [z, hvF_10], by simp [z, hvF_12], by simp [z, hvF_13],
        by simp [z, hvF_14], hvF_h0, hvF_h1, hvF_h2, hvF_w1,
        fun t' ht' rep hrep i hi ↦ by
          simp only [z, Data.set_mem]
          by_cases htt : t' = t
          · subst htt; exact hvF_wc rep hrep i hi
          · exact hvF_w2 t' (by omega) rep hrep i hi,
        fun a ha ↦ by
          simp only [z, Data.set_mem]
          have hmul_t : (m' + (t + 1) * W) * (r₀ + 1) = (m' + t * W + W) * (r₀ + 1) := by ring
          rw [hmul_t] at ha
          exact hvF_zero a ha⟩,
      by simp [z]⟩
  have hq1_9 : q1.regs 9 = 0 := by simp [q1]
  obtain ⟨rF, erF, hrF_B2, _⟩ := ExecWithin.loop_count B2Inv
    (fun s hs ↦ hs.2.2.2.2.2.2.2.2.1)
    hB2_step
    (by rw [hq1_9]; exact Nat.zero_le nOut)
    (hq1_9.symm ▸ hB2_init)
  obtain ⟨_, _, hrF_2, hrF_3, _, _, _, _, _, hrF_h0, hrF_h1, hrF_h2, hrF_w1, hrF_w2, hrF_zero⟩ :=
    hrF_B2
  -- Final 2 instructions (`rF` → `y`):
  let rF1 := rF.set 18 2
  let y := rF1.set 19 (outBase + 3 + M * (r₀ + 1) + 2)
  have ef1 : ExecWithin (B := .standard) w (.op (.const 18 2)) rF rF1 1 := ExecWithin.const hf2
  have ef2 : ExecWithin w (.op (.bin .add 19 3 18)) rF1 y 1 := by
    have hev : BinOp.add.eval (rF1.regs 3) (rF1.regs 18) = outBase + 3 + M * (r₀ + 1) + 2 := by
      simp [rF1, hrF_3, M, BinOp.eval]
    have hf : Fits w (BinOp.add.eval (rF1.regs 3) (rF1.regs 18)) := by
      rw [hev]; exact hbd _ (by omega)
    simpa only [y, hev] using (ExecWithin.bin hf : ExecWithin w _ rF1 _ 1)
  obtain ⟨nAll, hnAll, eAll⟩ := ePre.seq (eq0.seq (eq1.seq (erF.seq (ef1.seq ef2))))
  rw [hq1_9, Nat.sub_zero] at hnAll
  have htime_le : nAll ≤ topCap := by
    have h0 : 36 ≤ 9 * (n + m' + 4) := by omega
    have h1 : m' * (2 * r₀ + 17) ≤ (2 * r₀ + 17) * (n + m' + 4) := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
    have h2 : nOut * ((2 * r₀ + 6) * (W + 1) + 17) =
        (2 * r₀ + 6) * (nOut * W) + (2 * r₀ + 23) * nOut := by ring
    have h3 : (2 * r₀ + 6) * (nOut * W) ≤ ((2 * r₀ + 6) * (8 * (k + 3))) * (n + m' + 4) := by
      have : (2 * r₀ + 6) * (8 * (k + 3) * (n + m' + 4)) =
          ((2 * r₀ + 6) * (8 * (k + 3))) * (n + m' + 4) := by ring
      exact (Nat.mul_le_mul_left _ (hnOutW_le.trans (Nat.mul_le_mul_left _ (by omega)))).trans_eq
        this
    have h4 : (2 * r₀ + 23) * nOut ≤ ((2 * r₀ + 23) * (k + 3)) * (n + m' + 4) := by
      have : (2 * r₀ + 23) * ((k + 3) * (n + m' + 4)) =
          ((2 * r₀ + 23) * (k + 3)) * (n + m' + 4) := by ring
      exact (Nat.mul_le_mul_left _
        ((Nat.mul_le_mul_right n hCout_le).trans (Nat.mul_le_mul_left _ (by omega)))).trans_eq this
    have hsum1 : nAll ≤ (9 + (2 * r₀ + 17) + (2 * r₀ + 6) * (8 * (k + 3)) +
        (2 * r₀ + 23) * (k + 3)) * (n + m' + 4) := by
      rw [show 2 * r₀ + 15 + 2 = 2 * r₀ + 17 from by omega,
        show (2 * r₀ + 6) * (W + 1) + 15 + 2 = (2 * r₀ + 6) * (W + 1) + 17 from by omega,
        h2] at hnAll
      have hd : 9 * (n + m' + 4) + (2 * r₀ + 17) * (n + m' + 4) +
          ((2 * r₀ + 6) * (8 * (k + 3))) * (n + m' + 4) +
          ((2 * r₀ + 23) * (k + 3)) * (n + m' + 4) =
          (9 + (2 * r₀ + 17) + (2 * r₀ + 6) * (8 * (k + 3)) +
            (2 * r₀ + 23) * (k + 3)) * (n + m' + 4) := by ring
      dsimp only [m', n] at h0 h1 h2 h3 h4 hd ⊢; omega
    have hcoef : 9 + (2 * r₀ + 17) + (2 * r₀ + 6) * (8 * (k + 3)) +
        (2 * r₀ + 23) * (k + 3) ≤ C_B := by
      have hc1 : 9 + (2 * r₀ + 17) ≤ (4 * (k + 4)) * (r₀ + F.length + 2) :=
        (by omega : 9 + (2 * r₀ + 17) ≤ 13 * (r₀ + 2)).trans (Nat.mul_le_mul (by omega) (by omega))
      have hc2 : (2 * r₀ + 6) * (8 * (k + 3)) ≤ (24 * (k + 4)) * (r₀ + F.length + 2) :=
        (Nat.mul_le_mul (by omega : 2 * r₀ + 6 ≤ 3 * (r₀ + F.length + 2))
          (by omega : 8 * (k + 3) ≤ 8 * (k + 4))).trans_eq (by ring)
      have hc3 : (2 * r₀ + 23) * (k + 3) ≤ (12 * (k + 4)) * (r₀ + F.length + 2) :=
        (Nat.mul_le_mul (by omega : 2 * r₀ + 23 ≤ 12 * (r₀ + F.length + 2))
          (by omega : k + 3 ≤ k + 4)).trans_eq (by ring)
      have hcb : (4 * (k + 4)) * (r₀ + F.length + 2) + (24 * (k + 4)) * (r₀ + F.length + 2) +
          (12 * (k + 4)) * (r₀ + F.length + 2) = C_B := by dsimp only [C_B]; ring
      omega
    exact hsum1.trans (Nat.mul_le_mul_right _ hcoef)
  have hy_2 : y.regs 2 = outBase := by simp [y, rF1, hrF_2]
  have hy_19 : y.regs 19 = outBase + 3 + M * (r₀ + 1) + 2 := by simp [y]
  obtain ⟨hout_eq, henc_len⟩ :=
    degRedInstance_outputList_eq idx₀ S₀ σ A Φ' hk hn outBase y.mem
      hrF_h0 hrF_h1 hrF_h2 hrF_w1 hrF_w2
  have henc_len' : (encodeCSPInstance Ψ).length = 2 + M * (r₀ + 1) := henc_len
  refine ⟨y, ⟨nAll, htime_le, eAll⟩, by rwa [hy_2], by rw [hy_2, hy_19, henc_len']; omega,
    by rw [hy_19]; exact (by omega : outBase + 3 + M * (r₀ + 1) + 2 ≤ _).trans houtEnd_le,
    fun a ha ↦ by
      rw [hy_19] at ha; simp only [y, rF1, Data.set_mem]; dsimp only [M] at ha
      exact hrF_zero a (by omega)⟩

end Papers.arxiv_2505_17314

end
