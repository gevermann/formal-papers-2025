module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Divesh Aggarwal, Dexter Kwan, "Quantum
   Worst-Case to Average-Case Reduction for Matrix-Vector Multiplication", arXiv:2510.15721,
   https://arxiv.org/abs/2510.15721. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15721.CtrlCircuit

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-!
# Controlled-Oracle Circuit Combinators: Composition, Local Lifting, and Exact Readers

This module extends `CtrlCircuit` with:
* `CtrlCircuit.seq`: sequential composition (Principle of Deferred Measurement).
* `LocalOracleMap` and `CtrlCircuit.liftLocal`: 1-query local oracle reindexing and affine shifts
  (covering row/column concatenation, submatrix/subvector extraction, and BLR additive masking).
* `CtrlCircuit.readVectorCircuit` and `CtrlCircuit.readMatrixCircuit`: exact oracle-loading
  circuits for reading `v` (`n` vector queries, `0` matrix queries) and `M` (`m * n` matrix
  queries, `0` vector queries).
-/

namespace Papers.arxiv_2510_15721

open Finset BigOperators Cslib.Quantum

namespace CtrlCircuit

private theorem ctrlOracleUnitary_ket_any {m n : ℕ} {F Out W : Type*}
    [AddGroup F] [Fintype F] [Fintype Out] [Fintype W] [DecidableEq (CtrlBasis m n F Out W)]
    (op : MvMOracleOp) (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F)
    (b : CtrlBasis m n F Out W) :
    ctrlOracleUnitary op M v (ket b) = ket (ctrlOraclePerm op M v b) := by
  ext x
  simp [ctrlOracleUnitary_apply, ket_apply, Equiv.symm_apply_eq]

section Seq

variable {m n : ℕ} {F Out W : Type} [AddGroup F] [Fintype F] [Fintype Out] [Fintype W]

/-! ### Combinator 4: `seq` (Sequential Composition / Principle of Deferred Measurement) -/

/-- Workspace for sequential composition `A.seq B`. -/
public abbrev SeqWork (m n : ℕ) (F Out₁ W₁ W₂ : Type) :=
  CtrlBasis m n F Out₁ W₁ × W₂

private def seqPhase1Equiv {m n : ℕ} {F Out₁ W₁ Out₂ W₂ : Type} :
    CtrlBasis m n F Out₂ (SeqWork m n F Out₁ W₁ W₂) ≃
      CtrlBasis m n F Out₂ W₂ × CtrlBasis m n F Out₁ W₁ where
  toFun := fun ⟨mc₁, vc₁, out₂, ⟨⟨mc₂, vc₂, out₁, w₁⟩, w₂⟩⟩ =>
    ⟨⟨mc₂, vc₂, out₂, w₂⟩, ⟨mc₁, vc₁, out₁, w₁⟩⟩
  invFun := fun ⟨⟨mc₂, vc₂, out₂, w₂⟩, ⟨mc₁, vc₁, out₁, w₁⟩⟩ =>
    ⟨mc₁, vc₁, out₂, ⟨⟨mc₂, vc₂, out₁, w₁⟩, w₂⟩⟩
  left_inv := fun ⟨_, _, _, ⟨⟨_, _, _, _⟩, _⟩⟩ => rfl
  right_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ => rfl

private def seqPhase2Equiv {m n : ℕ} {F Out₁ W₁ Out₂ W₂ : Type} :
    CtrlBasis m n F Out₂ (SeqWork m n F Out₁ W₁ W₂) ≃
      CtrlBasis m n F Out₁ W₁ × CtrlBasis m n F Out₂ W₂ where
  toFun := fun ⟨mc₂, vc₂, out₂, ⟨b₁, w₂⟩⟩ => ⟨b₁, ⟨mc₂, vc₂, out₂, w₂⟩⟩
  invFun := fun ⟨b₁, ⟨mc₂, vc₂, out₂, w₂⟩⟩ => ⟨mc₂, vc₂, out₂, ⟨b₁, w₂⟩⟩
  left_inv := fun ⟨_, _, _, ⟨_, _⟩⟩ => rfl
  right_inv := fun ⟨_, ⟨_, _, _, _⟩⟩ => rfl

private def seqSwapPerm {m n : ℕ} {F Out₁ W₁ Out₂ W₂ : Type} :
    Equiv.Perm (CtrlBasis m n F Out₂ (SeqWork m n F Out₁ W₁ W₂)) where
  toFun := fun ⟨mc₁, vc₁, out₂, ⟨⟨mc₂, vc₂, out₁, w₁⟩, w₂⟩⟩ =>
    ⟨mc₂, vc₂, out₂, ⟨⟨mc₁, vc₁, out₁, w₁⟩, w₂⟩⟩
  invFun := fun ⟨mc₂, vc₂, out₂, ⟨⟨mc₁, vc₁, out₁, w₁⟩, w₂⟩⟩ =>
    ⟨mc₁, vc₁, out₂, ⟨⟨mc₂, vc₂, out₁, w₁⟩, w₂⟩⟩
  left_inv := fun ⟨_, _, _, ⟨⟨_, _, _, _⟩, _⟩⟩ => rfl
  right_inv := fun ⟨_, _, _, ⟨⟨_, _, _, _⟩, _⟩⟩ => rfl

/-- Sequential composition `A.seq B` (Principle of Deferred Measurement): runs `A`, then
controlled on `A`'s output register `y₁ : Out₁`, initializes and runs `B y₁` on fresh registers
while keeping `A`'s full state intact. -/
public noncomputable def seq {Out₁ W₁ Out₂ W₂ : Type}
    [Fintype Out₁] [Fintype W₁] [Fintype Out₂] [Fintype W₂]
    [DecidableEq F] [DecidableEq Out₂] [DecidableEq W₂]
    {ops₁ ops₂ : List MvMOracleOp}
    (b₂₀ : CtrlBasis m n F Out₂ W₂)
    (A : CtrlCircuit m n F Out₁ W₁ ops₁)
    (B : Out₁ → CtrlCircuit m n F Out₂ W₂ ops₂) :
    CtrlCircuit m n F Out₂ (SeqWork m n F Out₁ W₁ W₂) (ops₁ ++ ops₂) :=
  let liftA (t : Fin (ops₁.length + 1)) :=
    conjEquiv seqPhase1Equiv (liftFiber fun b₂ : CtrlBasis m n F Out₂ W₂ =>
      if b₂ = b₂₀ then A.steps t else LinearIsometryEquiv.refl ℂ _)
  let initAndStep0B :=
    conjEquiv seqPhase2Equiv (liftFiber fun b₁ : CtrlBasis m n F Out₁ W₁ =>
      (statePrepUnitary b₂₀ (B b₁.2.2.1).init (B b₁.2.2.1).norm_init).trans
        ((B b₁.2.2.1).steps ⟨0, Nat.zero_lt_succ _⟩))
  let liftB (t : Fin (ops₂.length + 1)) :=
    conjEquiv seqPhase2Equiv (liftFiber fun b₁ : CtrlBasis m n F Out₁ W₁ =>
      (B b₁.2.2.1).steps t)
  { init := WithLp.toLp 2 fun b =>
      if (seqPhase1Equiv b).1 = b₂₀ then A.init.ofLp (seqPhase1Equiv b).2 else 0
    norm_init := by
      have hsq : ‖(WithLp.toLp 2 fun b : CtrlBasis m n F Out₂ (SeqWork m n F Out₁ W₁ W₂) =>
          if (seqPhase1Equiv b).1 = b₂₀ then A.init.ofLp (seqPhase1Equiv b).2 else 0 :
          CtrlState m n F Out₂ (SeqWork m n F Out₁ W₁ W₂))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp seqPhase1Equiv.symm, Fintype.sum_prod_type]
        simp only [Equiv.apply_symm_apply]
        rw [Finset.sum_eq_single b₂₀ (fun b₂ _ hb₂ => by simp [hb₂]) (by simp)]
        simp only [↓reduceIte]
        have h := congrArg (fun t => t ^ 2) A.norm_init
        rw [EuclideanSpace.norm_sq_eq, one_pow] at h
        exact h
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
    steps := fun idx =>
      if hlt : idx.val < ops₁.length then
        liftA ⟨idx.val, Nat.lt_succ_of_lt hlt⟩
      else if heq : idx.val = ops₁.length then
        (liftA ⟨ops₁.length, Nat.lt_succ_self _⟩).trans
          ((permUnitary seqSwapPerm).trans initAndStep0B)
      else
        have hlt_len : idx.val < ops₁.length + ops₂.length + 1 := by
          simpa [List.length_append] using idx.isLt
        liftB ⟨idx.val - ops₁.length, by omega⟩ }

public theorem seq_outputProb {Out₁ W₁ Out₂ W₂ : Type}
    [Fintype Out₁] [Fintype W₁] [Fintype Out₂] [Fintype W₂]
    [DecidableEq F] [DecidableEq Out₁] [DecidableEq Out₂] [DecidableEq W₂]
    {ops₁ ops₂ : List MvMOracleOp}
    (b₂₀ : CtrlBasis m n F Out₂ W₂)
    (A : CtrlCircuit m n F Out₁ W₁ ops₁)
    (B : Out₁ → CtrlCircuit m n F Out₂ W₂ ops₂)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (y₂ : Out₂) :
    (seq b₂₀ A B).outputProb M v y₂ =
      ∑ y₁ : Out₁, A.outputProb M v y₁ * (B y₁).outputProb M v y₂ := by
  let embed1 : CtrlState m n F Out₁ W₁ → CtrlState m n F Out₂ (SeqWork m n F Out₁ W₁ W₂) :=
    fun ψ => WithLp.toLp 2 fun b =>
      if (seqPhase1Equiv b).1 = b₂₀ then ψ.ofLp (seqPhase1Equiv b).2 else 0
  let tensor2 (ψ₁ : CtrlState m n F Out₁ W₁)
      (ψ₂ : Out₁ → CtrlState m n F Out₂ W₂) :
      CtrlState m n F Out₂ (SeqWork m n F Out₁ W₁ W₂) :=
    WithLp.toLp 2 fun b =>
      ψ₁.ofLp (seqPhase2Equiv b).1 * (ψ₂ (seqPhase2Equiv b).1.2.2.1).ofLp (seqPhase2Equiv b).2
  have hliftA : ∀ (t : Fin (ops₁.length + 1)) (ψ : CtrlState m n F Out₁ W₁),
      conjEquiv seqPhase1Equiv (liftFiber fun b₂ : CtrlBasis m n F Out₂ W₂ =>
        if b₂ = b₂₀ then A.steps t else LinearIsometryEquiv.refl ℂ _) (embed1 ψ) =
      embed1 (A.steps t ψ) :=
    fun t ψ => conjEquiv_liftFiber_embed seqPhase1Equiv b₂₀ (A.steps t) ψ
  have horacle1 : ∀ (op : MvMOracleOp) (ψ : CtrlState m n F Out₁ W₁),
      ctrlOracleUnitary op M v (embed1 ψ) = embed1 (ctrlOracleUnitary op M v ψ) := by
    intro op ψ; ext ⟨⟨cm₁, ⟨i₁, j₁⟩, zm₁⟩, ⟨cv₁, k₁, zv₁⟩, out₂, ⟨⟨mc₂, vc₂, out₁, w₁⟩, w₂⟩⟩
    simp only [ctrlOracleUnitary_apply, embed1]
    cases op <;> simp [seqPhase1Equiv]
  have hphase1 : ∀ t (ht : t < ops₁.length),
      (seq b₂₀ A B).evalPrefix M v t (by rw [List.length_append]; omega) =
        embed1 (A.evalPrefix M v t ht.le) := by
    intro t ht
    induction t with
    | zero =>
      rw [evalPrefix_zero, A.evalPrefix_zero]
      simp only [seq, ht, ↓reduceDIte]
      exact hliftA ⟨0, Nat.zero_lt_succ _⟩ A.init
    | succ t ih =>
      have hprev := ih (Nat.lt_of_succ_lt ht)
      rw [evalPrefix_succ, A.evalPrefix_succ, hprev, horacle1]
      have hget : (ops₁ ++ ops₂).get ⟨t, by rw [List.length_append]; omega⟩ =
          ops₁.get ⟨t, Nat.lt_of_succ_lt ht⟩ := by
        simp [List.getElem_append_left (Nat.lt_of_succ_lt ht)]
      rw [hget]
      simp only [seq, ht, ↓reduceDIte]
      exact hliftA ⟨t + 1, Nat.succ_lt_succ ht.le⟩ _
  -- State at `t = ops₁.length`.
  have htrans : (seq b₂₀ A B).evalPrefix M v ops₁.length (by rw [List.length_append]; omega) =
      tensor2 (A.eval M v) (fun y₁ => (B y₁).evalPrefix M v 0 (Nat.zero_le _)) := by
    have hstep_eq : (seq b₂₀ A B).evalPrefix M v ops₁.length (by rw [List.length_append]; omega) =
        conjEquiv seqPhase2Equiv (liftFiber fun b₁ : CtrlBasis m n F Out₁ W₁ =>
          (statePrepUnitary b₂₀ (B b₁.2.2.1).init (B b₁.2.2.1).norm_init).trans
            ((B b₁.2.2.1).steps ⟨0, Nat.zero_lt_succ _⟩))
          (permUnitary seqSwapPerm (embed1 (A.eval M v))) := by
      rcases Nat.eq_zero_or_pos ops₁.length with hlen0 | hlenpos
      · rw [evalPrefix_congr _ M v hlen0 _ (Nat.zero_le _), evalPrefix_zero]
        dsimp only [seq]
        split_ifs
        · omega
        · rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply]
          have hl : conjEquiv seqPhase1Equiv (liftFiber fun b₂ : CtrlBasis m n F Out₂ W₂ =>
                if b₂ = b₂₀ then A.steps ⟨ops₁.length, Nat.lt_succ_self _⟩
                else LinearIsometryEquiv.refl ℂ _) (embed1 A.init) =
              embed1 (A.eval M v) := by
            rw [hliftA, eval_eq, evalPrefix_congr A M v hlen0 le_rfl (Nat.zero_le _),
              evalPrefix_zero]
            have hfin : (⟨ops₁.length, Nat.lt_succ_self _⟩ : Fin (ops₁.length + 1)) =
                ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hlen0
            rw [hfin]
          exact congrArg (fun x =>
            conjEquiv seqPhase2Equiv (liftFiber fun b₁ : CtrlBasis m n F Out₁ W₁ =>
              (statePrepUnitary b₂₀ (B b₁.2.2.1).init (B b₁.2.2.1).norm_init).trans
                ((B b₁.2.2.1).steps ⟨0, Nat.zero_lt_succ _⟩))
              (permUnitary seqSwapPerm x)) hl
        · omega
      · set p := ops₁.length - 1
        have hp_succ : ops₁.length = p + 1 := by omega
        have hp_lt : p < ops₁.length := by omega
        rw [evalPrefix_congr _ M v hp_succ _ (by rw [List.length_append]; omega), evalPrefix_succ,
          hphase1 p hp_lt, horacle1]
        have hget : (ops₁ ++ ops₂).get ⟨p, by rw [List.length_append]; omega⟩ =
            ops₁.get ⟨p, hp_lt⟩ := by
          simp [List.getElem_append_left hp_lt]
        rw [hget]
        dsimp only [seq]
        split_ifs
        · omega
        · rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply]
          have hl : conjEquiv seqPhase1Equiv (liftFiber fun b₂ : CtrlBasis m n F Out₂ W₂ =>
                if b₂ = b₂₀ then A.steps ⟨ops₁.length, Nat.lt_succ_self _⟩
                else LinearIsometryEquiv.refl ℂ _)
                (embed1 (ctrlOracleUnitary (ops₁.get ⟨p, hp_lt⟩) M v
                  (A.evalPrefix M v p hp_lt.le))) =
              embed1 (A.eval M v) := by
            rw [hliftA, eval_eq, evalPrefix_congr A M v hp_succ le_rfl (by omega), evalPrefix_succ]
            have hfin : (⟨ops₁.length, Nat.lt_succ_self _⟩ : Fin (ops₁.length + 1)) =
                ⟨p + 1, Nat.succ_lt_succ (by omega)⟩ := Fin.ext hp_succ
            rw [hfin]
          exact congrArg (fun x =>
            conjEquiv seqPhase2Equiv (liftFiber fun b₁ : CtrlBasis m n F Out₁ W₁ =>
              (statePrepUnitary b₂₀ (B b₁.2.2.1).init (B b₁.2.2.1).norm_init).trans
                ((B b₁.2.2.1).steps ⟨0, Nat.zero_lt_succ _⟩))
              (permUnitary seqSwapPerm x)) hl
        · omega
    rw [hstep_eq]
    have hperm_prod : permUnitary seqSwapPerm (embed1 (A.eval M v)) =
        WithLp.toLp 2 fun b =>
          (A.eval M v).ofLp (seqPhase2Equiv b).1 * (ket b₂₀ : CtrlState m n F Out₂ W₂).ofLp
            (seqPhase2Equiv b).2 := by
      ext b
      simp only [permUnitary_apply, embed1, ket_apply]
      have hsw : seqPhase1Equiv (seqSwapPerm.symm b) =
          ((seqPhase2Equiv b).2, (seqPhase2Equiv b).1) := by
        rcases b with ⟨mc₂, vc₂, out₂, ⟨⟨mc₁, vc₁, out₁, w₁⟩, w₂⟩⟩
        rfl
      rw [hsw]
      split_ifs <;> simp
    rw [hperm_prod]
    have hres := conjEquiv_liftFiber_prod seqPhase2Equiv
      (fun b₁ : CtrlBasis m n F Out₁ W₁ =>
        (statePrepUnitary b₂₀ (B b₁.2.2.1).init (B b₁.2.2.1).norm_init).trans
          ((B b₁.2.2.1).steps ⟨0, Nat.zero_lt_succ _⟩))
      (fun b₁ => (A.eval M v).ofLp b₁) (fun _ => ket b₂₀)
    rw [hres]
    ext b
    simp only [tensor2, evalPrefix_zero, LinearIsometryEquiv.trans_apply, statePrepUnitary_ket]
  -- Phase 2 induction on `t ≤ ops₂.length`.
  have hphase2 : ∀ t (ht : t ≤ ops₂.length),
      (seq b₂₀ A B).evalPrefix M v (ops₁.length + t) (by rw [List.length_append]; omega) =
        tensor2 (A.eval M v) (fun y₁ => (B y₁).evalPrefix M v t ht) := by
    intro t ht
    induction t with
    | zero => simpa using htrans
    | succ t ih =>
      have hprev := ih (Nat.le_of_succ_le ht)
      rw [evalPrefix_congr _ M v (Nat.add_assoc ops₁.length t 1).symm _
        (by rw [List.length_append]; omega), evalPrefix_succ, hprev]
      have hget : (ops₁ ++ ops₂).get ⟨ops₁.length + t, by rw [List.length_append]; omega⟩ =
          ops₂.get ⟨t, ht⟩ := by
        simp [List.getElem_append_right (Nat.le_add_right ops₁.length t)]
      rw [hget]
      have hnotlt : ¬ (ops₁.length + t + 1 < ops₁.length) := by omega
      have hnoteq : ¬ (ops₁.length + t + 1 = ops₁.length) := by omega
      have hstep_val : (seq b₂₀ A B).steps ⟨ops₁.length + t + 1, by
            rw [List.length_append]; omega⟩ =
          conjEquiv seqPhase2Equiv (liftFiber fun b₁ : CtrlBasis m n F Out₁ W₁ =>
            (B b₁.2.2.1).steps ⟨t + 1, Nat.succ_lt_succ ht⟩) := by
        simp only [seq, hnotlt, hnoteq, ↓reduceDIte]
        congr 2
        funext b₁
        congr 1
        exact Fin.ext (by dsimp only; omega)
      rw [hstep_val]
      have hor2 : ctrlOracleUnitary (ops₂.get ⟨t, ht⟩) M v
          (tensor2 (A.eval M v) (fun y₁ => (B y₁).evalPrefix M v t (Nat.le_of_succ_le ht))) =
          tensor2 (A.eval M v) (fun y₁ => ctrlOracleUnitary (ops₂.get ⟨t, ht⟩) M v
            ((B y₁).evalPrefix M v t (Nat.le_of_succ_le ht))) := by
        ext ⟨mc₂, vc₂, out₂, ⟨b₁, w₂⟩⟩
        simp only [ctrlOracleUnitary_apply, tensor2]
        cases ops₂.get ⟨t, ht⟩ <;> rcases mc₂ with ⟨cm, ij, zm⟩ <;>
          rcases vc₂ with ⟨cv, k, zv⟩ <;>
          [ (cases cm <;> rfl); (cases cm <;> rfl); (cases cv <;> rfl); (cases cv <;> rfl) ]
      rw [hor2]
      have hres := conjEquiv_liftFiber_prod seqPhase2Equiv
        (fun b₁ : CtrlBasis m n F Out₁ W₁ => (B b₁.2.2.1).steps ⟨t + 1, Nat.succ_lt_succ ht⟩)
        (fun b₁ => (A.eval M v).ofLp b₁)
        (fun b₁ => ctrlOracleUnitary (ops₂.get ⟨t, ht⟩) M v
          ((B b₁.2.2.1).evalPrefix M v t (Nat.le_of_succ_le ht)))
      rw [hres]
      ext b
      simp only [tensor2, evalPrefix_succ]
  have heval : (seq b₂₀ A B).eval M v = tensor2 (A.eval M v) (fun y₁ => (B y₁).eval M v) := by
    rw [eval_eq, evalPrefix_congr _ M v List.length_append le_rfl (by rw [List.length_append]),
      hphase2 ops₂.length le_rfl]
    simp only [eval_eq]
  rw [outputProb_eq, heval, ← Equiv.sum_comp seqPhase2Equiv.symm, Fintype.sum_prod_type]
  simp only [tensor2, Equiv.apply_symm_apply, norm_mul, mul_pow]
  have hinner : ∀ b₁ : CtrlBasis m n F Out₁ W₁,
      (∑ b₂ : CtrlBasis m n F Out₂ W₂,
        if (seqPhase2Equiv.symm (b₁, b₂)).2.2.1 = y₂ then
          ‖(A.eval M v).ofLp b₁‖ ^ 2 * ‖((B b₁.2.2.1).eval M v).ofLp b₂‖ ^ 2 else 0) =
      ‖(A.eval M v).ofLp b₁‖ ^ 2 * (B b₁.2.2.1).outputProb M v y₂ := by
    intro b₁
    rw [outputProb_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    have hproj : (seqPhase2Equiv.symm (b₁, b₂)).2.2.1 = b₂.2.2.1 := by
      rcases b₂ with ⟨mc₂, vc₂, out₂, w₂⟩; rfl
    rw [hproj]
    split_ifs <;> simp
  simp_rw [hinner]
  calc ∑ b₁ : CtrlBasis m n F Out₁ W₁,
        ‖(A.eval M v).ofLp b₁‖ ^ 2 * (B b₁.2.2.1).outputProb M v y₂
      = ∑ b₁ : CtrlBasis m n F Out₁ W₁, ∑ y₁ : Out₁,
          if b₁.2.2.1 = y₁ then ‖(A.eval M v).ofLp b₁‖ ^ 2 * (B y₁).outputProb M v y₂ else 0 := by
        refine Finset.sum_congr rfl fun b₁ _ => by simp
    _ = ∑ y₁ : Out₁, ∑ b₁ : CtrlBasis m n F Out₁ W₁,
          if b₁.2.2.1 = y₁ then ‖(A.eval M v).ofLp b₁‖ ^ 2 * (B y₁).outputProb M v y₂ else 0 :=
        Finset.sum_comm
    _ = ∑ y₁ : Out₁, A.outputProb M v y₁ * (B y₁).outputProb M v y₂ := by
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [A.outputProb_eq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b₁ _ => by
          by_cases h : b₁.2.2.1 = y₁ <;> simp [h]

public theorem seq_outputPMF {Out₁ W₁ Out₂ W₂ : Type}
    [Fintype Out₁] [Fintype W₁] [Fintype Out₂] [Fintype W₂]
    [DecidableEq F] [DecidableEq Out₁] [DecidableEq Out₂] [DecidableEq W₂]
    {ops₁ ops₂ : List MvMOracleOp}
    (b₂₀ : CtrlBasis m n F Out₂ W₂)
    (A : CtrlCircuit m n F Out₁ W₁ ops₁)
    (B : Out₁ → CtrlCircuit m n F Out₂ W₂ ops₂)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) :
    (seq b₂₀ A B).outputPMF M v = (A.outputPMF M v).bind (fun y₁ => (B y₁).outputPMF M v) := by
  ext y₂
  rw [outputPMF_apply, seq_outputProb, PMF.bind_apply, tsum_fintype]
  rw [ENNReal.ofReal_sum_of_nonneg (fun y₁ _ =>
    mul_nonneg (A.outputProb_nonneg M v y₁) ((B y₁).outputProb_nonneg M v y₂))]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [outputPMF_apply, outputPMF_apply, ENNReal.ofReal_mul (A.outputProb_nonneg M v y₁)]

end Seq

/-! ### Combinator 5: `liftLocal` (1-Query Local Oracle Transformations) -/

/-- A 1-query local oracle map from `(M', v')` of size `(m', n')` to `(M, v)` of size `(m, n)`:
each entry of `M` either copies one entry of `M'` plus a fixed shift, or is a fixed constant;
each entry of `v` either copies one entry of `v'` plus a fixed shift, or is a fixed constant. -/
public structure LocalOracleMap (m n m' n' : ℕ) (F : Type) where
  /-- Source entry in `M'` (or `none` for constant). -/
  matEntry : Fin m → Fin n → Option (Fin m' × Fin n')
  /-- Additive shift added to `M i j`. -/
  matShift : Fin m → Fin n → F
  /-- Source entry in `v'` (or `none` for constant). -/
  vecEntry : Fin n → Option (Fin n')
  /-- Additive shift added to `v k`. -/
  vecShift : Fin n → F

namespace LocalOracleMap

/-- Matrix induced by `φ` from `M'`. -/
@[expose] public def applyMat {m n m' n' : ℕ} {F : Type} [AddGroup F]
    (φ : LocalOracleMap m n m' n' F) (M' : Matrix (Fin m') (Fin n') F) :
    Matrix (Fin m) (Fin n) F :=
  fun i j => match φ.matEntry i j with
    | some (i', j') => M' i' j' + φ.matShift i j
    | none => φ.matShift i j

/-- Vector induced by `φ` from `v'`. -/
@[expose] public def applyVec {m n m' n' : ℕ} {F : Type} [AddGroup F]
    (φ : LocalOracleMap m n m' n' F) (v' : Fin n' → F) : Fin n → F :=
  fun k => match φ.vecEntry k with
    | some k' => v' k' + φ.vecShift k
    | none => φ.vecShift k

end LocalOracleMap

/-- Workspace for `liftLocal`: holds the inner circuit's query registers and workspace `W`. -/
public abbrev LiftWork (m n : ℕ) (F W : Type) :=
  (Bool × (Fin m × Fin n) × F) × (Bool × Fin n × F) × W

private def liftEquiv {m n m' n' : ℕ} {F Out W : Type} :
    CtrlBasis m' n' F Out (LiftWork m n F W) ≃
      ((Bool × (Fin m' × Fin n') × F) × (Bool × Fin n' × F)) × CtrlBasis m n F Out W where
  toFun := fun ⟨mc', vc', out, ⟨mc, vc, w⟩⟩ => ⟨⟨mc', vc'⟩, ⟨mc, vc, out, w⟩⟩
  invFun := fun ⟨⟨mc', vc'⟩, ⟨mc, vc, out, w⟩⟩ => ⟨mc', vc', out, ⟨mc, vc, w⟩⟩
  left_inv := fun ⟨_, _, _, ⟨_, _, _⟩⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _, _, _⟩⟩ => rfl

/-- Prepare the outer oracle registers from the inner ones before an oracle call. -/
private def liftPrePerm {m n m' n' : ℕ} {F Out W : Type}
    (hm' : 0 < m') (hn' : 0 < n') (φ : LocalOracleMap m n m' n' F) (isMat : Bool) :
    Equiv.Perm (CtrlBasis m' n' F Out (LiftWork m n F W)) :=
  have : NeZero m' := ⟨hm'.ne'⟩
  have : NeZero n' := ⟨hn'.ne'⟩
  if isMat then
    { toFun := fun ⟨⟨cm', ⟨i', j'⟩, zm'⟩, vc', out, ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, w⟩⟩ =>
        match φ.matEntry i j with
        | some (ri, rj) =>
            ⟨⟨xor cm' cm, ⟨i' + ri, j' + rj⟩, zm⟩, vc', out, ⟨⟨cm, ⟨i, j⟩, zm'⟩, vc, w⟩⟩
        | none =>
            ⟨⟨cm', ⟨i', j'⟩, zm'⟩, vc', out, ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, w⟩⟩
      invFun := fun ⟨⟨cm', ⟨i', j'⟩, zm'⟩, vc', out, ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, w⟩⟩ =>
        match φ.matEntry i j with
        | some (ri, rj) =>
            ⟨⟨xor cm' cm, ⟨i' - ri, j' - rj⟩, zm⟩, vc', out, ⟨⟨cm, ⟨i, j⟩, zm'⟩, vc, w⟩⟩
        | none =>
            ⟨⟨cm', ⟨i', j'⟩, zm'⟩, vc', out, ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, w⟩⟩
      left_inv := fun ⟨⟨cm', ⟨i', j'⟩, zm'⟩, vc', out, ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, w⟩⟩ => by
        cases h : φ.matEntry i j with
        | none => simp [h]
        | some p => rcases p with ⟨ri, rj⟩; cases cm' <;> cases cm <;> simp [h]
      right_inv := fun ⟨⟨cm', ⟨i', j'⟩, zm'⟩, vc', out, ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, w⟩⟩ => by
        cases h : φ.matEntry i j with
        | none => simp [h]
        | some p => rcases p with ⟨ri, rj⟩; cases cm' <;> cases cm <;> simp [h] }
  else
    { toFun := fun ⟨mc', ⟨cv', k', zv'⟩, out, ⟨mc, ⟨cv, k, zv⟩, w⟩⟩ =>
        match φ.vecEntry k with
        | some rk =>
            ⟨mc', ⟨xor cv' cv, k' + rk, zv⟩, out, ⟨mc, ⟨cv, k, zv'⟩, w⟩⟩
        | none =>
            ⟨mc', ⟨cv', k', zv'⟩, out, ⟨mc, ⟨cv, k, zv⟩, w⟩⟩
      invFun := fun ⟨mc', ⟨cv', k', zv'⟩, out, ⟨mc, ⟨cv, k, zv⟩, w⟩⟩ =>
        match φ.vecEntry k with
        | some rk =>
            ⟨mc', ⟨xor cv' cv, k' - rk, zv⟩, out, ⟨mc, ⟨cv, k, zv'⟩, w⟩⟩
        | none =>
            ⟨mc', ⟨cv', k', zv'⟩, out, ⟨mc, ⟨cv, k, zv⟩, w⟩⟩
      left_inv := fun ⟨mc', ⟨cv', k', zv'⟩, out, ⟨mc, ⟨cv, k, zv⟩, w⟩⟩ => by
        cases h : φ.vecEntry k with
        | none => simp [h]
        | some rk => cases cv' <;> cases cv <;> simp [h]
      right_inv := fun ⟨mc', ⟨cv', k', zv'⟩, out, ⟨mc, ⟨cv, k, zv⟩, w⟩⟩ => by
        cases h : φ.vecEntry k with
        | none => simp [h]
        | some rk => cases cv' <;> cases cv <;> simp [h] }

/-- Apply the additive shift `φ.matShift` / `φ.vecShift` to the inner register after uncomputing. -/
private def liftShiftPerm {m n m' n' : ℕ} {F Out W : Type} [AddGroup F]
    (φ : LocalOracleMap m n m' n' F) (op : MvMOracleOp) :
    Equiv.Perm (CtrlBasis m' n' F Out (LiftWork m n F W)) :=
  match op with
  | .matFwd =>
      { toFun := fun ⟨mc', vc', out, ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, w⟩⟩ =>
          ⟨mc', vc', out, ⟨⟨cm, ⟨i, j⟩, if cm then zm + φ.matShift i j else zm⟩, vc, w⟩⟩
        invFun := fun ⟨mc', vc', out, ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, w⟩⟩ =>
          ⟨mc', vc', out, ⟨⟨cm, ⟨i, j⟩, if cm then zm - φ.matShift i j else zm⟩, vc, w⟩⟩
        left_inv := fun ⟨_, _, _, ⟨⟨cm, _, _⟩, _, _⟩⟩ => by cases cm <;> simp
        right_inv := fun ⟨_, _, _, ⟨⟨cm, _, _⟩, _, _⟩⟩ => by cases cm <;> simp }
  | .matInv =>
      { toFun := fun ⟨mc', vc', out, ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, w⟩⟩ =>
          ⟨mc', vc', out, ⟨⟨cm, ⟨i, j⟩, if cm then zm - φ.matShift i j else zm⟩, vc, w⟩⟩
        invFun := fun ⟨mc', vc', out, ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, w⟩⟩ =>
          ⟨mc', vc', out, ⟨⟨cm, ⟨i, j⟩, if cm then zm + φ.matShift i j else zm⟩, vc, w⟩⟩
        left_inv := fun ⟨_, _, _, ⟨⟨cm, _, _⟩, _, _⟩⟩ => by cases cm <;> simp
        right_inv := fun ⟨_, _, _, ⟨⟨cm, _, _⟩, _, _⟩⟩ => by cases cm <;> simp }
  | .vecFwd =>
      { toFun := fun ⟨mc', vc', out, ⟨mc, ⟨cv, k, zv⟩, w⟩⟩ =>
          ⟨mc', vc', out, ⟨mc, ⟨cv, k, if cv then zv + φ.vecShift k else zv⟩, w⟩⟩
        invFun := fun ⟨mc', vc', out, ⟨mc, ⟨cv, k, zv⟩, w⟩⟩ =>
          ⟨mc', vc', out, ⟨mc, ⟨cv, k, if cv then zv - φ.vecShift k else zv⟩, w⟩⟩
        left_inv := fun ⟨_, _, _, ⟨_, ⟨cv, _, _⟩, _⟩⟩ => by cases cv <;> simp
        right_inv := fun ⟨_, _, _, ⟨_, ⟨cv, _, _⟩, _⟩⟩ => by cases cv <;> simp }
  | .vecInv =>
      { toFun := fun ⟨mc', vc', out, ⟨mc, ⟨cv, k, zv⟩, w⟩⟩ =>
          ⟨mc', vc', out, ⟨mc, ⟨cv, k, if cv then zv - φ.vecShift k else zv⟩, w⟩⟩
        invFun := fun ⟨mc', vc', out, ⟨mc, ⟨cv, k, zv⟩, w⟩⟩ =>
          ⟨mc', vc', out, ⟨mc, ⟨cv, k, if cv then zv + φ.vecShift k else zv⟩, w⟩⟩
        left_inv := fun ⟨_, _, _, ⟨_, ⟨cv, _, _⟩, _⟩⟩ => by cases cv <;> simp
        right_inv := fun ⟨_, _, _, ⟨_, ⟨cv, _, _⟩, _⟩⟩ => by cases cv <;> simp }

/-- Lift a circuit `C` on `(m, n)` along a 1-query local oracle map `φ` to a circuit on `(m', n')`
with the **exact same** oracle schedule `ops` (zero query overhead). -/
public noncomputable def liftLocal {m n m' n' : ℕ} {F Out W : Type}
    [AddGroup F] [Fintype F] [Fintype Out] [Fintype W] [DecidableEq F]
    (hm' : 0 < m') (hn' : 0 < n') (φ : LocalOracleMap m n m' n' F)
    {ops : List MvMOracleOp} (C : CtrlCircuit m n F Out W ops) :
    CtrlCircuit m' n' F Out (LiftWork m n F W) ops :=
  let zeroReg : (Bool × (Fin m' × Fin n') × F) × (Bool × Fin n' × F) :=
    ⟨⟨false, ⟨⟨0, hm'⟩, ⟨0, hn'⟩⟩, 0⟩, ⟨false, ⟨0, hn'⟩, 0⟩⟩
  let liftStep (t : Fin (ops.length + 1)) :=
    conjEquiv liftEquiv (liftFiber fun r =>
      if r = zeroReg then C.steps t else LinearIsometryEquiv.refl ℂ _)
  let pre (t : ℕ) (ht : t < ops.length) :=
    permUnitary (liftPrePerm (Out := Out) (W := W) hm' hn' φ (ops.get ⟨t, ht⟩).isMatrix)
  let post (t : ℕ) (ht : t < ops.length) :=
    (permUnitary (liftPrePerm (Out := Out) (W := W) hm' hn' φ
      (ops.get ⟨t, ht⟩).isMatrix).symm).trans
      (permUnitary (liftShiftPerm (Out := Out) (W := W) φ (ops.get ⟨t, ht⟩)))
  { init := WithLp.toLp 2 fun b =>
      if (liftEquiv b).1 = zeroReg then C.init.ofLp (liftEquiv b).2 else 0
    norm_init := by
      have hsq : ‖(WithLp.toLp 2 fun b : CtrlBasis m' n' F Out (LiftWork m n F W) =>
          if (liftEquiv b).1 = zeroReg then C.init.ofLp (liftEquiv b).2 else 0 :
          CtrlState m' n' F Out (LiftWork m n F W))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp liftEquiv.symm, Fintype.sum_prod_type]
        simp only [Equiv.apply_symm_apply]
        rw [Finset.sum_eq_single zeroReg (fun r _ hr => by simp [hr]) (by simp)]
        simp only [↓reduceIte]
        have h := congrArg (fun t => t ^ 2) C.norm_init
        rw [EuclideanSpace.norm_sq_eq, one_pow] at h
        exact h
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
    steps := fun idx =>
      if h0 : idx.val = 0 then
        if hlt : 0 < ops.length then
          (liftStep ⟨0, Nat.zero_lt_succ _⟩).trans (pre 0 hlt)
        else liftStep ⟨0, Nat.zero_lt_succ _⟩
      else
        let prevPost := post (idx.val - 1) (by omega)
        let curStep := liftStep idx
        if hlt : idx.val < ops.length then
          prevPost.trans (curStep.trans (pre idx.val hlt))
        else prevPost.trans curStep }

public theorem liftLocal_outputProb {m n m' n' : ℕ} {F Out W : Type}
    [AddCommGroup F] [Fintype F] [Fintype Out] [Fintype W] [DecidableEq F] [DecidableEq Out]
    (hm' : 0 < m') (hn' : 0 < n') (φ : LocalOracleMap m n m' n' F)
    {ops : List MvMOracleOp} (C : CtrlCircuit m n F Out W ops)
    (M' : Matrix (Fin m') (Fin n') F) (v' : Fin n' → F) (y : Out) :
    (C.liftLocal hm' hn' φ).outputProb M' v' y =
      C.outputProb (φ.applyMat M') (φ.applyVec v') y := by
  have : NeZero m' := ⟨hm'.ne'⟩
  have : NeZero n' := ⟨hn'.ne'⟩
  let zeroReg : (Bool × (Fin m' × Fin n') × F) × (Bool × Fin n' × F) :=
    ⟨⟨false, ⟨⟨0, hm'⟩, ⟨0, hn'⟩⟩, 0⟩, ⟨false, ⟨0, hn'⟩, 0⟩⟩
  let embed : CtrlState m n F Out W → CtrlState m' n' F Out (LiftWork m n F W) :=
    fun ψ => WithLp.toLp 2 fun b => if (liftEquiv b).1 = zeroReg then ψ.ofLp (liftEquiv b).2 else 0
  have hlift : ∀ (k : Fin (ops.length + 1)) (ψ : CtrlState m n F Out W),
      conjEquiv liftEquiv (liftFiber fun r =>
        if r = zeroReg then C.steps k else LinearIsometryEquiv.refl ℂ _) (embed ψ) =
      embed (C.steps k ψ) :=
    fun k ψ => conjEquiv_liftFiber_embed liftEquiv zeroReg (C.steps k) ψ
  have hgadg : ∀ (op : MvMOracleOp) (ψ : CtrlState m n F Out W),
      permUnitary (liftShiftPerm (Out := Out) (W := W) φ op)
        (permUnitary (liftPrePerm (Out := Out) (W := W) hm' hn' φ op.isMatrix).symm
          (ctrlOracleUnitary op M' v'
            (permUnitary (liftPrePerm (Out := Out) (W := W) hm' hn' φ op.isMatrix) (embed ψ)))) =
      embed (ctrlOracleUnitary op (φ.applyMat M') (φ.applyVec v') ψ) := by
    intro op ψ
    ext ⟨⟨cm', ⟨i', j'⟩, zm'⟩, ⟨cv', k', zv'⟩, out, ⟨⟨cm, ⟨i, j⟩, zm⟩, ⟨cv, k, zv⟩, w⟩⟩
    simp only [ctrlOracleUnitary_apply, permUnitary_apply, Equiv.symm_symm, embed]
    cases op
    · -- matFwd
      simp only [MvMOracleOp.isMatrix_matFwd, liftShiftPerm, liftPrePerm,
        ctrlOraclePerm_symm_matFwd, liftEquiv, ↓reduceIte, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
        LocalOracleMap.applyMat]
      cases h : φ.matEntry i j with
      | none =>
        by_cases hreg : (⟨cm', ⟨i', j'⟩, zm'⟩, ⟨cv', k', zv'⟩) = zeroReg
        · rcases Prod.mk.inj hreg with ⟨hmc, hvc⟩
          simp only [Prod.mk.injEq] at hmc hvc
          rcases hmc with ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
          rcases hvc with ⟨rfl, rfl, rfl⟩
          cases cm <;> simp [h, zeroReg]
        · have hne : (⟨cm', ⟨i', j'⟩, zm'⟩, ⟨cv', k', zv'⟩) ≠ zeroReg := hreg
          cases cm'
          · cases cm <;> simp [h, hne]
          · cases cm <;> simp [h, zeroReg]
      | some p =>
        rcases p with ⟨ri, rj⟩
        by_cases hreg : (⟨cm', ⟨i', j'⟩, zm'⟩, ⟨cv', k', zv'⟩) = zeroReg
        · rcases Prod.mk.inj hreg with ⟨hmc, hvc⟩
          simp only [Prod.mk.injEq] at hmc hvc
          rcases hmc with ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
          rcases hvc with ⟨rfl, rfl, rfl⟩
          cases cm
          · simp [h, zeroReg]
          · have hEq : zm - φ.matShift i j - M' ri rj = zm - (M' ri rj + φ.matShift i j) := by
              abel
            simp [h, zeroReg, hEq]
        · have hne : (⟨cm', ⟨i', j'⟩, zm'⟩, ⟨cv', k', zv'⟩) ≠ zeroReg := hreg
          cases cm' <;> cases cm <;> simp [h, hne]
    · -- matInv
      simp only [MvMOracleOp.isMatrix_matInv, liftShiftPerm, liftPrePerm,
        ctrlOraclePerm_symm_matInv, liftEquiv, ↓reduceIte, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
        LocalOracleMap.applyMat]
      cases h : φ.matEntry i j with
      | none =>
        by_cases hreg : (⟨cm', ⟨i', j'⟩, zm'⟩, ⟨cv', k', zv'⟩) = zeroReg
        · rcases Prod.mk.inj hreg with ⟨hmc, hvc⟩
          simp only [Prod.mk.injEq] at hmc hvc
          rcases hmc with ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
          rcases hvc with ⟨rfl, rfl, rfl⟩
          cases cm <;> simp [h, zeroReg]
        · have hne : (⟨cm', ⟨i', j'⟩, zm'⟩, ⟨cv', k', zv'⟩) ≠ zeroReg := hreg
          cases cm'
          · cases cm <;> simp [h, hne]
          · cases cm <;> simp [h, zeroReg]
      | some p =>
        rcases p with ⟨ri, rj⟩
        by_cases hreg : (⟨cm', ⟨i', j'⟩, zm'⟩, ⟨cv', k', zv'⟩) = zeroReg
        · rcases Prod.mk.inj hreg with ⟨hmc, hvc⟩
          simp only [Prod.mk.injEq] at hmc hvc
          rcases hmc with ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
          rcases hvc with ⟨rfl, rfl, rfl⟩
          cases cm
          · simp [h, zeroReg]
          · have hEq : zm + φ.matShift i j + M' ri rj = zm + (M' ri rj + φ.matShift i j) := by
              abel
            simp [h, zeroReg, hEq]
        · have hne : (⟨cm', ⟨i', j'⟩, zm'⟩, ⟨cv', k', zv'⟩) ≠ zeroReg := hreg
          cases cm' <;> cases cm <;> simp [h, hne]
    · -- vecFwd
      simp only [MvMOracleOp.isMatrix_vecFwd, liftShiftPerm, liftPrePerm,
        ctrlOraclePerm_symm_vecFwd, liftEquiv, Bool.false_eq_true, ↓reduceIte, Equiv.coe_fn_mk,
        Equiv.coe_fn_symm_mk, LocalOracleMap.applyVec]
      cases h : φ.vecEntry k with
      | none =>
        by_cases hreg : (⟨cm', ⟨i', j'⟩, zm'⟩, ⟨cv', k', zv'⟩) = zeroReg
        · rcases Prod.mk.inj hreg with ⟨hmc, hvc⟩
          simp only [Prod.mk.injEq] at hmc hvc
          rcases hmc with ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
          rcases hvc with ⟨rfl, rfl, rfl⟩
          cases cv <;> simp [h, zeroReg]
        · have hne : (⟨cm', ⟨i', j'⟩, zm'⟩, ⟨cv', k', zv'⟩) ≠ zeroReg := hreg
          cases cv'
          · cases cv <;> simp [h, hne]
          · cases cv <;> simp [h, zeroReg]
      | some rk =>
        by_cases hreg : (⟨cm', ⟨i', j'⟩, zm'⟩, ⟨cv', k', zv'⟩) = zeroReg
        · rcases Prod.mk.inj hreg with ⟨hmc, hvc⟩
          simp only [Prod.mk.injEq] at hmc hvc
          rcases hmc with ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
          rcases hvc with ⟨rfl, rfl, rfl⟩
          cases cv
          · simp [h, zeroReg]
          · have hEq : zv - φ.vecShift k - v' rk = zv - (v' rk + φ.vecShift k) := by abel
            simp [h, zeroReg, hEq]
        · have hne : (⟨cm', ⟨i', j'⟩, zm'⟩, ⟨cv', k', zv'⟩) ≠ zeroReg := hreg
          cases cv' <;> cases cv <;> simp [h, hne]
    · -- vecInv
      simp only [MvMOracleOp.isMatrix_vecInv, liftShiftPerm, liftPrePerm,
        ctrlOraclePerm_symm_vecInv, liftEquiv, Bool.false_eq_true, ↓reduceIte, Equiv.coe_fn_mk,
        Equiv.coe_fn_symm_mk, LocalOracleMap.applyVec]
      cases h : φ.vecEntry k with
      | none =>
        by_cases hreg : (⟨cm', ⟨i', j'⟩, zm'⟩, ⟨cv', k', zv'⟩) = zeroReg
        · rcases Prod.mk.inj hreg with ⟨hmc, hvc⟩
          simp only [Prod.mk.injEq] at hmc hvc
          rcases hmc with ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
          rcases hvc with ⟨rfl, rfl, rfl⟩
          cases cv <;> simp [h, zeroReg]
        · have hne : (⟨cm', ⟨i', j'⟩, zm'⟩, ⟨cv', k', zv'⟩) ≠ zeroReg := hreg
          cases cv'
          · cases cv <;> simp [h, hne]
          · cases cv <;> simp [h, zeroReg]
      | some rk =>
        by_cases hreg : (⟨cm', ⟨i', j'⟩, zm'⟩, ⟨cv', k', zv'⟩) = zeroReg
        · rcases Prod.mk.inj hreg with ⟨hmc, hvc⟩
          simp only [Prod.mk.injEq] at hmc hvc
          rcases hmc with ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
          rcases hvc with ⟨rfl, rfl, rfl⟩
          cases cv
          · simp [h, zeroReg]
          · have hEq : zv + φ.vecShift k + v' rk = zv + (v' rk + φ.vecShift k) := by abel
            simp [h, zeroReg, hEq]
        · have hne : (⟨cm', ⟨i', j'⟩, zm'⟩, ⟨cv', k', zv'⟩) ≠ zeroReg := hreg
          cases cv' <;> cases cv <;> simp [h, hne]
  have hpref : ∀ t (ht : t ≤ ops.length),
      (C.liftLocal hm' hn' φ).evalPrefix M' v' t ht =
        if hlt : t < ops.length then
          permUnitary (liftPrePerm (Out := Out) (W := W) hm' hn' φ (ops.get ⟨t, hlt⟩).isMatrix)
            (embed (C.evalPrefix (φ.applyMat M') (φ.applyVec v') t ht))
        else embed (C.evalPrefix (φ.applyMat M') (φ.applyVec v') t ht) := by
    intro t ht
    induction t with
    | zero =>
      rw [evalPrefix_zero, C.evalPrefix_zero]
      simp only [liftLocal, ↓reduceDIte]
      by_cases hlt : 0 < ops.length
      · simp only [hlt, ↓reduceDIte, LinearIsometryEquiv.trans_apply]
        exact congrArg (permUnitary _) (hlift ⟨0, Nat.zero_lt_succ _⟩ C.init)
      · simp only [hlt, ↓reduceDIte]
        exact hlift ⟨0, Nat.zero_lt_succ _⟩ C.init
    | succ t ih =>
      have hprev := ih (Nat.le_of_succ_le ht)
      have hlt_t : t < ops.length := ht
      simp only [hlt_t, ↓reduceDIte] at hprev
      have hneq0 : ¬ (t + 1 = 0) := by omega
      have hsub : t + 1 - 1 = t := by omega
      rw [evalPrefix_succ, C.evalPrefix_succ, hprev]
      simp only [liftLocal, hneq0, ↓reduceDIte, hsub]
      by_cases hlt : t + 1 < ops.length
      · simp only [hlt, ↓reduceDIte, LinearIsometryEquiv.trans_apply]
        rw [hgadg (ops.get ⟨t, hlt_t⟩), hlift]
      · simp only [hlt, ↓reduceDIte, LinearIsometryEquiv.trans_apply]
        rw [hgadg (ops.get ⟨t, hlt_t⟩), hlift]
  have heval := hpref ops.length le_rfl
  simp only [lt_irrefl, ↓reduceDIte] at heval
  rw [outputProb_eq, eval_eq, heval, ← Equiv.sum_comp liftEquiv.symm, Fintype.sum_prod_type]
  simp only [embed, Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single zeroReg (fun r _ hr => by simp [hr]) (by simp)]
  simp only [↓reduceIte, outputProb_eq, eval_eq]
  refine Finset.sum_congr rfl fun b _ => rfl

public theorem liftLocal_outputPMF {m n m' n' : ℕ} {F Out W : Type}
    [AddCommGroup F] [Fintype F] [Fintype Out] [Fintype W] [DecidableEq F] [DecidableEq Out]
    (hm' : 0 < m') (hn' : 0 < n') (φ : LocalOracleMap m n m' n' F)
    {ops : List MvMOracleOp} (C : CtrlCircuit m n F Out W ops)
    (M' : Matrix (Fin m') (Fin n') F) (v' : Fin n' → F) :
    (C.liftLocal hm' hn' φ).outputPMF M' v' = C.outputPMF (φ.applyMat M') (φ.applyVec v') := by
  ext y; simp [outputPMF_apply, liftLocal_outputProb]

/-! ### Exact Oracle-Reading Circuits (`readVectorCircuit` and `readMatrixCircuit`) -/

section ReadCircuits

variable {m n : ℕ} {F : Type} [AddGroup F] [Fintype F]

/-- Exact vector-loading circuit: makes `n` `.vecFwd` queries (and `0` matrix queries) and
deterministically outputs `v : Fin n → F`. -/
public noncomputable def readVectorCircuit (hm : 0 < m) (hn : 0 < n) :
    CtrlCircuit m n F (Fin n → F) Unit (List.replicate n MvMOracleOp.vecFwd) :=
  let _ : DecidableEq (CtrlBasis m n F (Fin n → F) Unit) := Classical.decEq _
  let setIdx (t : Fin n) :
      CtrlState m n F (Fin n → F) Unit ≃ₗᵢ[ℂ] CtrlState m n F (Fin n → F) Unit :=
    have : NeZero n := ⟨hn.ne'⟩
    permUnitary
      { toFun := fun ⟨mc, ⟨cv, k, zv⟩, out, u⟩ => ⟨mc, ⟨cv, k + t, zv⟩, out, u⟩
        invFun := fun ⟨mc, ⟨cv, k, zv⟩, out, u⟩ => ⟨mc, ⟨cv, k - t, zv⟩, out, u⟩
        left_inv := fun ⟨_, ⟨_, _, _⟩, _, _⟩ => by simp
        right_inv := fun ⟨_, ⟨_, _, _⟩, _, _⟩ => by simp }
  let copyAndClear (t : Fin n) :
      CtrlState m n F (Fin n → F) Unit ≃ₗᵢ[ℂ] CtrlState m n F (Fin n → F) Unit :=
    have : NeZero n := ⟨hn.ne'⟩
    permUnitary
      { toFun := fun ⟨mc, ⟨cv, k, zv⟩, out, u⟩ =>
          ⟨mc, ⟨cv, k - t, out t⟩, Function.update out t zv, u⟩
        invFun := fun ⟨mc, ⟨cv, k, zv⟩, out, u⟩ =>
          ⟨mc, ⟨cv, k + t, out t⟩, Function.update out t zv, u⟩
        left_inv := fun ⟨mc, ⟨cv, k, zv⟩, out, u⟩ => by
          ext <;> simp [Function.update_self]
        right_inv := fun ⟨mc, ⟨cv, k, zv⟩, out, u⟩ => by
          ext <;> simp [Function.update_self] }
  let bInit : CtrlBasis m n F (Fin n → F) Unit :=
    ⟨⟨false, ⟨⟨0, hm⟩, ⟨0, hn⟩⟩, 0⟩, ⟨true, ⟨0, hn⟩, 0⟩, fun _ => 0, ()⟩
  { init := ket bInit
    norm_init := norm_ket _
    steps := fun idx =>
      if h0 : idx.val = 0 then
        setIdx ⟨0, hn⟩
      else if hlt : idx.val < n then
        (copyAndClear ⟨idx.val - 1, by omega⟩).trans (setIdx ⟨idx.val, hlt⟩)
      else
        copyAndClear ⟨n - 1, by omega⟩ }

public theorem readVectorCircuit_outputProb [DecidableEq F] (hm : 0 < m) (hn : 0 < n)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (y : Fin n → F) :
    (readVectorCircuit (F := F) hm hn).outputProb M v y = if y = v then 1 else 0 := by
  let _ : DecidableEq (CtrlBasis m n F (Fin n → F) Unit) := Classical.decEq _
  have : NeZero n := ⟨hn.ne'⟩
  let partialVec (t : ℕ) : Fin n → F := fun j => if j.val < t then v j else 0
  have hpref : ∀ t (ht : t ≤ n),
      (readVectorCircuit (F := F) hm hn).evalPrefix M v t (by simpa using ht) =
        if hlt : t < n then
          ket ⟨⟨false, ⟨⟨0, hm⟩, ⟨0, hn⟩⟩, 0⟩, ⟨true, ⟨t, hlt⟩, 0⟩, partialVec t, ()⟩
        else
          ket ⟨⟨false, ⟨⟨0, hm⟩, ⟨0, hn⟩⟩, 0⟩, ⟨true, ⟨0, hn⟩, 0⟩, partialVec t, ()⟩ := by
    intro t ht
    induction t with
    | zero =>
      rw [evalPrefix_zero]
      simp only [readVectorCircuit, hn, ↓reduceDIte, permUnitary_ket]
      congr 1
    | succ t ih =>
      have hprev := ih (Nat.le_of_succ_le ht)
      have hlt_t : t < n := ht
      simp only [hlt_t, ↓reduceDIte] at hprev
      have hget : (List.replicate n MvMOracleOp.vecFwd).get ⟨t, by simpa using hlt_t⟩ =
          MvMOracleOp.vecFwd := by simp
      have hneq0 : ¬ (t + 1 = 0) := by omega
      have hsub : t + 1 - 1 = t := by omega
      rw [evalPrefix_succ, hprev, hget, ctrlOracleUnitary_ket_any]
      simp only [readVectorCircuit, hneq0, ↓reduceDIte]
      have hupd : Function.update (partialVec t) ⟨t, hlt_t⟩ (v ⟨t, hlt_t⟩) =
          partialVec (t + 1) := by
        ext j
        simp only [partialVec]
        by_cases hj : j = ⟨t, hlt_t⟩
        · subst hj; simp
        · have hne : j.val ≠ t := fun h => hj (Fin.ext h)
          have hiff : (j.val < t + 1) ↔ (j.val < t) := by omega
          simp [hj, hiff]
      have hp0 : partialVec t ⟨t, hlt_t⟩ = 0 := by simp [partialVec]
      by_cases hlt : t + 1 < n
      · simp only [hlt, ↓reduceDIte, LinearIsometryEquiv.trans_apply, permUnitary_ket, hsub,
          ctrlOraclePerm_vecFwd, Equiv.coe_fn_mk, ↓reduceIte, zero_add, hupd, hp0]
        congr 1; simp
      · have hne_n : t = n - 1 := by omega
        have hfin : (⟨n - 1, by omega⟩ : Fin n) = ⟨t, hlt_t⟩ := Fin.ext hne_n.symm
        simp only [hlt, ↓reduceDIte, permUnitary_ket, ctrlOraclePerm_vecFwd, Equiv.coe_fn_mk, hfin,
          ↓reduceIte, zero_add, hupd, hp0]
        congr 1; simp
  have heval := hpref n le_rfl
  simp only [lt_irrefl, ↓reduceDIte] at heval
  have hpv : partialVec n = v := by ext j; simp [partialVec, j.isLt]
  rw [hpv] at heval
  rw [outputProb_eq, eval_eq,
    evalPrefix_congr _ M v (List.length_replicate) le_rfl (by simp), heval]
  set b₀ : CtrlBasis m n F (Fin n → F) Unit :=
    ⟨⟨false, ⟨⟨0, hm⟩, ⟨0, hn⟩⟩, 0⟩, ⟨true, ⟨0, hn⟩, 0⟩, v, ()⟩
  rw [Finset.sum_eq_single b₀ (fun b _ hb => by simp [ket_apply, hb]) (by simp)]
  simp only [b₀, ket_apply, ↓reduceIte, norm_one, one_pow]
  by_cases hy : y = v
  · subst hy; simp
  · simp [hy, Ne.symm hy]

public theorem readVectorCircuit_outputPMF [DecidableEq F] (hm : 0 < m) (hn : 0 < n)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) :
    (readVectorCircuit (F := F) hm hn).outputPMF M v = PMF.pure v := by
  ext y
  rw [outputPMF_apply, readVectorCircuit_outputProb, PMF.pure_apply]
  split_ifs <;> simp

/-- Brute-force exact matrix-loading circuit: makes `m * n` `.matFwd` queries and `0` vector
queries, deterministically outputting the full matrix `M : Matrix (Fin m) (Fin n) F`. -/
public noncomputable def readMatrixCircuit (hm : 0 < m) (hn : 0 < n) :
    CtrlCircuit m n F (Matrix (Fin m) (Fin n) F) Unit (List.replicate (m * n) MvMOracleOp.matFwd) :=
  let _ : DecidableEq (CtrlBasis m n F (Matrix (Fin m) (Fin n) F) Unit) := Classical.decEq _
  let pairOf (t : Fin (m * n)) : Fin m × Fin n :=
    ⟨⟨t.val / n, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq t.isLt (Nat.mul_comm m n))⟩,
     ⟨t.val % n, Nat.mod_lt t.val hn⟩⟩
  let setIdx (t : Fin (m * n)) :
      CtrlState m n F (Matrix (Fin m) (Fin n) F) Unit ≃ₗᵢ[ℂ]
        CtrlState m n F (Matrix (Fin m) (Fin n) F) Unit :=
    have : NeZero m := ⟨hm.ne'⟩
    have : NeZero n := ⟨hn.ne'⟩
    permUnitary
      { toFun := fun ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, out, u⟩ =>
          ⟨⟨cm, ⟨i + (pairOf t).1, j + (pairOf t).2⟩, zm⟩, vc, out, u⟩
        invFun := fun ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, out, u⟩ =>
          ⟨⟨cm, ⟨i - (pairOf t).1, j - (pairOf t).2⟩, zm⟩, vc, out, u⟩
        left_inv := fun ⟨⟨_, ⟨_, _⟩, _⟩, _, _, _⟩ => by simp
        right_inv := fun ⟨⟨_, ⟨_, _⟩, _⟩, _, _, _⟩ => by simp }
  let updMat (A : Matrix (Fin m) (Fin n) F) (p : Fin m × Fin n) (x : F) :
      Matrix (Fin m) (Fin n) F :=
    fun i j => if (i, j) = p then x else A i j
  let copyAndClear (t : Fin (m * n)) :
      CtrlState m n F (Matrix (Fin m) (Fin n) F) Unit ≃ₗᵢ[ℂ]
        CtrlState m n F (Matrix (Fin m) (Fin n) F) Unit :=
    have : NeZero m := ⟨hm.ne'⟩
    have : NeZero n := ⟨hn.ne'⟩
    permUnitary
      { toFun := fun ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, out, u⟩ =>
          ⟨⟨cm, ⟨i - (pairOf t).1, j - (pairOf t).2⟩, out (pairOf t).1 (pairOf t).2⟩, vc,
            updMat out (pairOf t) zm, u⟩
        invFun := fun ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, out, u⟩ =>
          ⟨⟨cm, ⟨i + (pairOf t).1, j + (pairOf t).2⟩, out (pairOf t).1 (pairOf t).2⟩, vc,
            updMat out (pairOf t) zm, u⟩
        left_inv := fun ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, out, u⟩ => by
          simp only [Prod.mk.injEq, updMat, sub_add_cancel, ↓reduceIte, true_and]
          ext r c
          by_cases h : (r, c) = pairOf t
          · have h1 : r = (pairOf t).1 := (Prod.mk.inj h).1
            have h2 : c = (pairOf t).2 := (Prod.mk.inj h).2
            simp [h1, h2]
          · simp [h]
        right_inv := fun ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, out, u⟩ => by
          simp only [Prod.mk.injEq, updMat, add_sub_cancel_right, ↓reduceIte, true_and]
          ext r c
          by_cases h : (r, c) = pairOf t
          · have h1 : r = (pairOf t).1 := (Prod.mk.inj h).1
            have h2 : c = (pairOf t).2 := (Prod.mk.inj h).2
            simp [h1, h2]
          · simp [h] }
  let bInit : CtrlBasis m n F (Matrix (Fin m) (Fin n) F) Unit :=
    ⟨⟨true, ⟨⟨0, hm⟩, ⟨0, hn⟩⟩, 0⟩, ⟨false, ⟨0, hn⟩, 0⟩, fun _ _ => 0, ()⟩
  { init := ket bInit
    norm_init := norm_ket _
    steps := fun idx =>
      if h0 : idx.val = 0 then
        setIdx ⟨0, Nat.mul_pos hm hn⟩
      else if hlt : idx.val < m * n then
        (copyAndClear ⟨idx.val - 1, by omega⟩).trans (setIdx ⟨idx.val, hlt⟩)
      else
        copyAndClear ⟨m * n - 1, by have := Nat.mul_pos hm hn; omega⟩ }

public theorem readMatrixCircuit_outputProb [DecidableEq F] (hm : 0 < m) (hn : 0 < n)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (Y : Matrix (Fin m) (Fin n) F) :
    (readMatrixCircuit (F := F) hm hn).outputProb M v Y = if Y = M then 1 else 0 := by
  let _ : DecidableEq (CtrlBasis m n F (Matrix (Fin m) (Fin n) F) Unit) := Classical.decEq _
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  let pairOf (t : Fin (m * n)) : Fin m × Fin n :=
    ⟨⟨t.val / n, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq t.isLt (Nat.mul_comm m n))⟩,
     ⟨t.val % n, Nat.mod_lt t.val hn⟩⟩
  let partialMat (t : ℕ) : Matrix (Fin m) (Fin n) F :=
    fun i j => if i.val * n + j.val < t then M i j else 0
  have hpair_idx : ∀ (t : Fin (m * n)),
      (pairOf t).1.val * n + (pairOf t).2.val = t.val := fun t => by
    simp only [pairOf]; rw [mul_comm]; exact Nat.div_add_mod t.val n
  have hpref : ∀ t (ht : t ≤ m * n),
      (readMatrixCircuit (F := F) hm hn).evalPrefix M v t (by simpa using ht) =
        if hlt : t < m * n then
          ket ⟨⟨true, pairOf ⟨t, hlt⟩, 0⟩, ⟨false, ⟨0, hn⟩, 0⟩, partialMat t, ()⟩
        else
          ket ⟨⟨true, ⟨⟨0, hm⟩, ⟨0, hn⟩⟩, 0⟩, ⟨false, ⟨0, hn⟩, 0⟩, partialMat t, ()⟩ := by
    intro t ht
    induction t with
    | zero =>
      rw [evalPrefix_zero]
      simp only [readMatrixCircuit, hmn, ↓reduceDIte, permUnitary_ket]
      congr 1; simp [pairOf, partialMat]
    | succ t ih =>
      have hprev := ih (Nat.le_of_succ_le ht)
      have hlt_t : t < m * n := ht
      simp only [hlt_t, ↓reduceDIte] at hprev
      have hget : (List.replicate (m * n) MvMOracleOp.matFwd).get ⟨t, by simpa using hlt_t⟩ =
          MvMOracleOp.matFwd := by simp
      have hneq0 : ¬ (t + 1 = 0) := by omega
      have hsub : t + 1 - 1 = t := by omega
      rw [evalPrefix_succ, hprev, hget, ctrlOracleUnitary_ket_any]
      simp only [readMatrixCircuit, hneq0, ↓reduceDIte]
      have hupd : (fun i j => if (i, j) = pairOf ⟨t, hlt_t⟩ then M (pairOf ⟨t, hlt_t⟩).1
          (pairOf ⟨t, hlt_t⟩).2 else partialMat t i j) = partialMat (t + 1) := by
        ext i j
        simp only [partialMat]
        by_cases h : (i, j) = pairOf ⟨t, hlt_t⟩
        · have h1 : i = (pairOf ⟨t, hlt_t⟩).1 := (Prod.mk.inj h).1
          have h2 : j = (pairOf ⟨t, hlt_t⟩).2 := (Prod.mk.inj h).2
          have hval : (pairOf ⟨t, hlt_t⟩).1.val * n + (pairOf ⟨t, hlt_t⟩).2.val = t :=
            hpair_idx ⟨t, hlt_t⟩
          simp [h1, h2, hval]
        · have hne : i.val * n + j.val ≠ t := by
            intro heq
            apply h
            ext
            · simp only [pairOf]
              have := Nat.div_eq_of_lt_le (show i.val * n ≤ t by omega)
                (show t < (i.val + 1) * n by have := j.isLt; nlinarith)
              omega
            · simp only [pairOf]
              rw [← heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
          have hiff : (i.val * n + j.val < t + 1) ↔ (i.val * n + j.val < t) := by omega
          simp [h, hiff]
      have hp0 : partialMat t (pairOf ⟨t, hlt_t⟩).1 (pairOf ⟨t, hlt_t⟩).2 = 0 := by
        simp [partialMat, hpair_idx ⟨t, hlt_t⟩]
      by_cases hlt : t + 1 < m * n
      · simp only [hlt, ↓reduceDIte, LinearIsometryEquiv.trans_apply, permUnitary_ket, hsub,
          pairOf, ctrlOraclePerm_matFwd, Equiv.coe_fn_mk, ↓reduceIte, zero_add]
        simp only [pairOf] at hupd hp0
        rw [hp0, hupd]
        congr 1; simp
      · have hne_mn : t = m * n - 1 := by omega
        simp only [hlt, ↓reduceDIte, permUnitary_ket, pairOf, ctrlOraclePerm_matFwd,
          Equiv.coe_fn_mk, ↓reduceIte, zero_add, hne_mn.symm]
        simp only [pairOf] at hupd hp0
        rw [hp0, hupd]
        congr 1; simp
  have heval := hpref (m * n) le_rfl
  simp only [lt_irrefl, ↓reduceDIte] at heval
  have hpm : partialMat (m * n) = M := by
    ext i j
    have hlt : i.val * n + j.val < m * n := by
      have hi : i.val + 1 ≤ m := i.isLt
      have hj : j.val < n := j.isLt
      nlinarith
    simp [partialMat, hlt]
  rw [hpm] at heval
  rw [outputProb_eq, eval_eq,
    evalPrefix_congr _ M v (List.length_replicate) le_rfl (by simp), heval]
  set b₀ : CtrlBasis m n F (Matrix (Fin m) (Fin n) F) Unit :=
    ⟨⟨true, ⟨⟨0, hm⟩, ⟨0, hn⟩⟩, 0⟩, ⟨false, ⟨0, hn⟩, 0⟩, M, ()⟩
  rw [Finset.sum_eq_single b₀ (fun b _ hb => by simp [ket_apply, hb]) (by simp)]
  simp only [b₀, ket_apply, ↓reduceIte, norm_one, one_pow]
  by_cases hY : Y = M
  · subst hY; simp
  · simp [hY, Ne.symm hY]

public theorem readMatrixCircuit_outputPMF [DecidableEq F] (hm : 0 < m) (hn : 0 < n)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) :
    (readMatrixCircuit (F := F) hm hn).outputPMF M v = PMF.pure M := by
  ext Y
  rw [outputPMF_apply, readMatrixCircuit_outputProb, PMF.pure_apply]
  split_ifs <;> simp

end ReadCircuits

end CtrlCircuit

end Papers.arxiv_2510_15721
