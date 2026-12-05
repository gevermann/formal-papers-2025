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

public import Papers.arxiv_2510_15721.QuantumOracles
public import Cslib.Probability.PMF

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-!
# Controlled-Oracle Quantum Circuits and Unitary Composition Combinators

This module provides a fixed-shape controlled-oracle quantum circuit representation
`CtrlCircuit m n F Out W ops` and proves its exact compilation (`CtrlCircuit.toRaw`) into raw
uncontrolled `QuantumQueryAlg` algorithms using `2` raw queries (`U_M` and `U_M†`) per controlled
oracle call, together with five exact unitary combinators:

* `CtrlCircuit.nop`: constant-output no-op circuit of any oracle shape.
* `CtrlCircuit.mapOut`: classical post-processing on the output register.
* `CtrlCircuit.uniformMix`: uniform superposition over a finite family of circuits.
* `CtrlCircuit.seq`: sequential composition (Principle of Deferred Measurement).
* `CtrlCircuit.liftLocal`: 1-query local oracle reindexing/affine shift (covering concatenation,
  submatrix/subvector extraction, and BLR additive shifts).
* `readVectorCircuit`, `readAllCircuit`: exact oracle loading circuits for `v` and `(M, v)`.
-/

namespace Papers.arxiv_2510_15721

open Finset BigOperators Cslib.Quantum

/-! ### Controlled-Oracle Circuit Model -/

/-- Computational basis for a controlled-oracle quantum circuit: a control bit `cm` with matrix
oracle register `(Fin m × Fin n) × F`, a control bit `cv` with vector oracle register `Fin n × F`,
an output register `Out`, and workspace `W`. -/
public abbrev CtrlBasis (m n : ℕ) (F Out W : Type*) :=
  (Bool × (Fin m × Fin n) × F) × (Bool × Fin n × F) × Out × W

/-- Hilbert space `ℂ^{CtrlBasis m n F Out W}`. -/
public abbrev CtrlState (m n : ℕ) (F Out W : Type*) :=
  EuclideanSpace ℂ (CtrlBasis m n F Out W)

/-- Permutation on `CtrlBasis` for a controlled oracle call (`ctrl = true` applies the oracle;
`ctrl = false` acts as the identity). -/
@[expose] public def ctrlOraclePerm {m n : ℕ} {F Out W : Type*} [AddGroup F]
    (op : MvMOracleOp) (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) :
    Equiv.Perm (CtrlBasis m n F Out W) :=
  match op with
  | .matFwd =>
      { toFun := fun ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, out, w⟩ =>
          ⟨⟨cm, ⟨i, j⟩, if cm then zm + M i j else zm⟩, vc, out, w⟩
        invFun := fun ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, out, w⟩ =>
          ⟨⟨cm, ⟨i, j⟩, if cm then zm - M i j else zm⟩, vc, out, w⟩
        left_inv := fun ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, out, w⟩ => by cases cm <;> simp
        right_inv := fun ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, out, w⟩ => by cases cm <;> simp }
  | .matInv =>
      { toFun := fun ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, out, w⟩ =>
          ⟨⟨cm, ⟨i, j⟩, if cm then zm - M i j else zm⟩, vc, out, w⟩
        invFun := fun ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, out, w⟩ =>
          ⟨⟨cm, ⟨i, j⟩, if cm then zm + M i j else zm⟩, vc, out, w⟩
        left_inv := fun ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, out, w⟩ => by cases cm <;> simp
        right_inv := fun ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, out, w⟩ => by cases cm <;> simp }
  | .vecFwd =>
      { toFun := fun ⟨mc, ⟨cv, k, zv⟩, out, w⟩ =>
          ⟨mc, ⟨cv, k, if cv then zv + v k else zv⟩, out, w⟩
        invFun := fun ⟨mc, ⟨cv, k, zv⟩, out, w⟩ =>
          ⟨mc, ⟨cv, k, if cv then zv - v k else zv⟩, out, w⟩
        left_inv := fun ⟨mc, ⟨cv, k, zv⟩, out, w⟩ => by cases cv <;> simp
        right_inv := fun ⟨mc, ⟨cv, k, zv⟩, out, w⟩ => by cases cv <;> simp }
  | .vecInv =>
      { toFun := fun ⟨mc, ⟨cv, k, zv⟩, out, w⟩ =>
          ⟨mc, ⟨cv, k, if cv then zv - v k else zv⟩, out, w⟩
        invFun := fun ⟨mc, ⟨cv, k, zv⟩, out, w⟩ =>
          ⟨mc, ⟨cv, k, if cv then zv + v k else zv⟩, out, w⟩
        left_inv := fun ⟨mc, ⟨cv, k, zv⟩, out, w⟩ => by cases cv <;> simp
        right_inv := fun ⟨mc, ⟨cv, k, zv⟩, out, w⟩ => by cases cv <;> simp }

@[simp] public theorem ctrlOraclePerm_matFwd {m n : ℕ} {F Out W : Type*} [AddGroup F]
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F)
    (cm : Bool) (i : Fin m) (j : Fin n) (zm : F) (vc : Bool × Fin n × F) (out : Out) (w : W) :
    ctrlOraclePerm .matFwd M v ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, out, w⟩ =
      ⟨⟨cm, ⟨i, j⟩, if cm then zm + M i j else zm⟩, vc, out, w⟩ := rfl

@[simp] public theorem ctrlOraclePerm_matInv {m n : ℕ} {F Out W : Type*} [AddGroup F]
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F)
    (cm : Bool) (i : Fin m) (j : Fin n) (zm : F) (vc : Bool × Fin n × F) (out : Out) (w : W) :
    ctrlOraclePerm .matInv M v ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, out, w⟩ =
      ⟨⟨cm, ⟨i, j⟩, if cm then zm - M i j else zm⟩, vc, out, w⟩ := rfl

@[simp] public theorem ctrlOraclePerm_vecFwd {m n : ℕ} {F Out W : Type*} [AddGroup F]
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F)
    (mc : Bool × (Fin m × Fin n) × F) (cv : Bool) (k : Fin n) (zv : F) (out : Out) (w : W) :
    ctrlOraclePerm .vecFwd M v ⟨mc, ⟨cv, k, zv⟩, out, w⟩ =
      ⟨mc, ⟨cv, k, if cv then zv + v k else zv⟩, out, w⟩ := rfl

@[simp] public theorem ctrlOraclePerm_vecInv {m n : ℕ} {F Out W : Type*} [AddGroup F]
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F)
    (mc : Bool × (Fin m × Fin n) × F) (cv : Bool) (k : Fin n) (zv : F) (out : Out) (w : W) :
    ctrlOraclePerm .vecInv M v ⟨mc, ⟨cv, k, zv⟩, out, w⟩ =
      ⟨mc, ⟨cv, k, if cv then zv - v k else zv⟩, out, w⟩ := rfl

@[simp] public theorem ctrlOraclePerm_symm_matFwd {m n : ℕ} {F Out W : Type*} [AddGroup F]
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F)
    (cm : Bool) (i : Fin m) (j : Fin n) (zm : F) (vc : Bool × Fin n × F) (out : Out) (w : W) :
    (ctrlOraclePerm .matFwd M v).symm ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, out, w⟩ =
      ⟨⟨cm, ⟨i, j⟩, if cm then zm - M i j else zm⟩, vc, out, w⟩ := rfl

@[simp] public theorem ctrlOraclePerm_symm_matInv {m n : ℕ} {F Out W : Type*} [AddGroup F]
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F)
    (cm : Bool) (i : Fin m) (j : Fin n) (zm : F) (vc : Bool × Fin n × F) (out : Out) (w : W) :
    (ctrlOraclePerm .matInv M v).symm ⟨⟨cm, ⟨i, j⟩, zm⟩, vc, out, w⟩ =
      ⟨⟨cm, ⟨i, j⟩, if cm then zm + M i j else zm⟩, vc, out, w⟩ := rfl

@[simp] public theorem ctrlOraclePerm_symm_vecFwd {m n : ℕ} {F Out W : Type*} [AddGroup F]
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F)
    (mc : Bool × (Fin m × Fin n) × F) (cv : Bool) (k : Fin n) (zv : F) (out : Out) (w : W) :
    (ctrlOraclePerm .vecFwd M v).symm ⟨mc, ⟨cv, k, zv⟩, out, w⟩ =
      ⟨mc, ⟨cv, k, if cv then zv - v k else zv⟩, out, w⟩ := rfl

@[simp] public theorem ctrlOraclePerm_symm_vecInv {m n : ℕ} {F Out W : Type*} [AddGroup F]
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F)
    (mc : Bool × (Fin m × Fin n) × F) (cv : Bool) (k : Fin n) (zv : F) (out : Out) (w : W) :
    (ctrlOraclePerm .vecInv M v).symm ⟨mc, ⟨cv, k, zv⟩, out, w⟩ =
      ⟨mc, ⟨cv, k, if cv then zv + v k else zv⟩, out, w⟩ := rfl

/-- Unitary controlled-oracle operator on `CtrlState`. -/
public noncomputable def ctrlOracleUnitary {m n : ℕ} {F Out W : Type*}
    [AddGroup F] [Fintype F] [Fintype Out] [Fintype W]
    (op : MvMOracleOp) (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) :
    CtrlState m n F Out W ≃ₗᵢ[ℂ] CtrlState m n F Out W :=
  permUnitary (ctrlOraclePerm op M v)

@[simp] public theorem ctrlOracleUnitary_apply {m n : ℕ} {F Out W : Type*}
    [AddGroup F] [Fintype F] [Fintype Out] [Fintype W]
    (op : MvMOracleOp) (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F)
    (ψ : CtrlState m n F Out W) (b : CtrlBasis m n F Out W) :
    (ctrlOracleUnitary op M v ψ).ofLp b = ψ.ofLp ((ctrlOraclePerm op M v).symm b) :=
  permUnitary_apply _ _ _

public theorem ctrlOracleUnitary_ket {m n : ℕ} {F Out W : Type*}
    [AddGroup F] [Fintype F] [Fintype Out] [Fintype W] [DecidableEq F] [DecidableEq Out]
    [DecidableEq W] (op : MvMOracleOp) (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F)
    (b : CtrlBasis m n F Out W) :
    ctrlOracleUnitary op M v (ket b) = ket (ctrlOraclePerm op M v b) :=
  permUnitary_ket _ _

/-- A fixed-shape controlled-oracle quantum circuit with workspace `W` and oracle schedule `ops`. -/
public structure CtrlCircuit (m n : ℕ) (F Out W : Type) [AddGroup F] [Fintype F]
    [Fintype Out] [Fintype W] (ops : List MvMOracleOp) where
  /-- Initial normalized state. -/
  init : CtrlState m n F Out W
  /-- Initial state has unit norm. -/
  norm_init : ‖init‖ = 1
  /-- Input-independent unitaries applied before, between, and after controlled oracle calls. -/
  steps : Fin (ops.length + 1) → (CtrlState m n F Out W ≃ₗᵢ[ℂ] CtrlState m n F Out W)

namespace CtrlCircuit

variable {m n : ℕ} {F Out W : Type} [AddGroup F] [Fintype F] [Fintype Out] [Fintype W]

/-- State after executing the first `t` oracle calls (`0 ≤ t ≤ ops.length`). -/
public noncomputable def evalPrefix {ops : List MvMOracleOp} (C : CtrlCircuit m n F Out W ops)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) :
    (t : ℕ) → t ≤ ops.length → CtrlState m n F Out W
  | 0, _ => C.steps ⟨0, Nat.zero_lt_succ _⟩ C.init
  | t + 1, ht =>
      let prev := evalPrefix C M v t (Nat.le_of_succ_le ht)
      let op := ops.get ⟨t, ht⟩
      C.steps ⟨t + 1, Nat.succ_lt_succ ht⟩ (ctrlOracleUnitary op M v prev)

public theorem evalPrefix_zero {ops : List MvMOracleOp} (C : CtrlCircuit m n F Out W ops)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (ht : 0 ≤ ops.length) :
    C.evalPrefix M v 0 ht = C.steps ⟨0, Nat.zero_lt_succ _⟩ C.init := by rfl

public theorem evalPrefix_succ {ops : List MvMOracleOp} (C : CtrlCircuit m n F Out W ops)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (t : ℕ) (ht : t + 1 ≤ ops.length) :
    C.evalPrefix M v (t + 1) ht =
      C.steps ⟨t + 1, Nat.succ_lt_succ ht⟩
        (ctrlOracleUnitary (ops.get ⟨t, ht⟩) M v
          (C.evalPrefix M v t (Nat.le_of_succ_le ht))) := by rfl

public theorem evalPrefix_congr {ops : List MvMOracleOp} (C : CtrlCircuit m n F Out W ops)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) {t₁ t₂ : ℕ} (h : t₁ = t₂)
    (ht₁ : t₁ ≤ ops.length) (ht₂ : t₂ ≤ ops.length) :
    C.evalPrefix M v t₁ ht₁ = C.evalPrefix M v t₂ ht₂ := by
  subst h; rfl

/-- Final quantum state of a controlled-oracle circuit on `(M, v)`. -/
public noncomputable def eval {ops : List MvMOracleOp} (C : CtrlCircuit m n F Out W ops)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) : CtrlState m n F Out W :=
  C.evalPrefix M v ops.length le_rfl

public theorem eval_eq {ops : List MvMOracleOp} (C : CtrlCircuit m n F Out W ops)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) :
    C.eval M v = C.evalPrefix M v ops.length le_rfl := by rfl

public theorem norm_evalPrefix {ops : List MvMOracleOp} (C : CtrlCircuit m n F Out W ops)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (t : ℕ) (ht : t ≤ ops.length) :
    ‖C.evalPrefix M v t ht‖ = 1 := by
  induction t with
  | zero => simp only [evalPrefix, LinearIsometryEquiv.norm_map, C.norm_init]
  | succ t ih =>
    simp only [evalPrefix, LinearIsometryEquiv.norm_map]
    exact ih (Nat.le_of_succ_le ht)

public theorem norm_eval {ops : List MvMOracleOp} (C : CtrlCircuit m n F Out W ops)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) : ‖C.eval M v‖ = 1 :=
  C.norm_evalPrefix M v ops.length le_rfl

/-- Output measurement probability for outcome `y : Out`. -/
public noncomputable def outputProb [DecidableEq Out] {ops : List MvMOracleOp}
    (C : CtrlCircuit m n F Out W ops) (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (y : Out) :
    ℝ :=
  ∑ b : CtrlBasis m n F Out W, if b.2.2.1 = y then ‖(C.eval M v).ofLp b‖ ^ 2 else 0

public theorem outputProb_eq [DecidableEq Out] {ops : List MvMOracleOp}
    (C : CtrlCircuit m n F Out W ops) (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (y : Out) :
    C.outputProb M v y =
      ∑ b : CtrlBasis m n F Out W, if b.2.2.1 = y then ‖(C.eval M v).ofLp b‖ ^ 2 else 0 := by rfl

public theorem outputProb_nonneg [DecidableEq Out] {ops : List MvMOracleOp}
    (C : CtrlCircuit m n F Out W ops) (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (y : Out) :
    0 ≤ C.outputProb M v y :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

public theorem sum_outputProb [DecidableEq Out] {ops : List MvMOracleOp}
    (C : CtrlCircuit m n F Out W ops) (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) :
    ∑ y : Out, C.outputProb M v y = 1 := by
  simp only [outputProb]
  rw [Finset.sum_comm]
  have hinner : ∀ b : CtrlBasis m n F Out W,
      (∑ y : Out, if b.2.2.1 = y then ‖(C.eval M v).ofLp b‖ ^ 2 else 0) =
        ‖(C.eval M v).ofLp b‖ ^ 2 := fun b => by simp
  simp_rw [hinner]
  rw [← EuclideanSpace.norm_sq_eq, C.norm_eval M v, one_pow]

/-- Output distribution (`PMF Out`) of `C` on `(M, v)`. -/
public noncomputable def outputPMF [DecidableEq Out] {ops : List MvMOracleOp}
    (C : CtrlCircuit m n F Out W ops) (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) : PMF Out :=
  PMF.ofFintype (fun y => ENNReal.ofReal (C.outputProb M v y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => C.outputProb_nonneg M v y),
      C.sum_outputProb M v, ENNReal.ofReal_one])

@[simp] public theorem outputPMF_apply [DecidableEq Out] {ops : List MvMOracleOp}
    (C : CtrlCircuit m n F Out W ops) (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (y : Out) :
    C.outputPMF M v y = ENNReal.ofReal (C.outputProb M v y) := by
  simp [outputPMF]

public theorem outputPMF_toReal [DecidableEq Out] {ops : List MvMOracleOp}
    (C : CtrlCircuit m n F Out W ops) (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (y : Out) :
    (C.outputPMF M v y).toReal = C.outputProb M v y := by
  simp [outputPMF_apply, ENNReal.toReal_ofReal (C.outputProb_nonneg M v y)]

/-! ### Helper: Fiberwise Unitaries and Householder State Preparation -/

/-- Lift a family of unitaries `U : κ → (ℂ^α ≃ₗᵢ[ℂ] ℂ^α)` to act fiberwise on `ℂ^(κ × α)`. -/
public noncomputable def liftFiber {κ α : Type*} [Fintype κ] [Fintype α]
    (U : κ → (EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)) :
    EuclideanSpace ℂ (κ × α) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (κ × α) where
  toFun ψ := WithLp.toLp 2 fun ⟨k, a⟩ => (U k (WithLp.toLp 2 fun a' => ψ.ofLp (k, a'))).ofLp a
  invFun ψ := WithLp.toLp 2 fun ⟨k, a⟩ =>
    ((U k).symm (WithLp.toLp 2 fun a' => ψ.ofLp (k, a'))).ofLp a
  map_add' ψ₁ ψ₂ := by
    ext ⟨k, a⟩
    have hadd : (WithLp.toLp 2 fun a' => (ψ₁ + ψ₂).ofLp (k, a')) =
        (WithLp.toLp 2 fun a' => ψ₁.ofLp (k, a')) + (WithLp.toLp 2 fun a' => ψ₂.ofLp (k, a')) := by
      ext a'; rfl
    change (U k _).ofLp a = (U k _).ofLp a + (U k _).ofLp a
    rw [hadd, map_add]
    rfl
  map_smul' c ψ := by
    ext ⟨k, a⟩
    have hsm : (WithLp.toLp 2 fun a' => (c • ψ).ofLp (k, a')) =
        c • (WithLp.toLp 2 fun a' => ψ.ofLp (k, a')) := by ext a'; rfl
    change (U k _).ofLp a = c * (U k _).ofLp a
    rw [hsm, map_smul]
    rfl
  left_inv ψ := by
    ext ⟨k, a⟩
    have hs : (WithLp.toLp 2 fun a' =>
        (U k (WithLp.toLp 2 fun a'' => ψ.ofLp (k, a''))).ofLp a') =
        U k (WithLp.toLp 2 fun a'' => ψ.ofLp (k, a'')) := by ext a'; rfl
    simp only [hs, LinearIsometryEquiv.symm_apply_apply]
  right_inv ψ := by
    ext ⟨k, a⟩
    have hs : (WithLp.toLp 2 fun a' =>
        ((U k).symm (WithLp.toLp 2 fun a'' => ψ.ofLp (k, a''))).ofLp a') =
        (U k).symm (WithLp.toLp 2 fun a'' => ψ.ofLp (k, a'')) := by ext a'; rfl
    simp only [hs, LinearIsometryEquiv.apply_symm_apply]
  norm_map' ψ := by
    have hsq : ‖(WithLp.toLp 2 fun ⟨k, a⟩ =>
        (U k (WithLp.toLp 2 fun a' => ψ.ofLp (k, a'))).ofLp a :
        EuclideanSpace ℂ (κ × α))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h := congrArg (fun t => t ^ 2) ((U k).norm_map (WithLp.toLp 2 fun a' => ψ.ofLp (k, a')))
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
      exact h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Conjugate a unitary on `ℂ^α` by a bijection `e : β ≃ α`. -/
public noncomputable def conjEquiv {α β : Type*} [Fintype α] [Fintype β]
    (e : β ≃ α) (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) :
    EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).trans
    (U.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm))

@[simp] public theorem conjEquiv_apply_ofLp {α β : Type*} [Fintype α] [Fintype β]
    (e : β ≃ α) (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (ψ : EuclideanSpace ℂ β) (b : β) :
    (conjEquiv e U ψ).ofLp b = (U (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e ψ)).ofLp (e b) := by
  unfold conjEquiv
  simp [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.piLpCongrLeft_apply]

/-- Helper lemma: applying a fiber-lifted unitary `U` on slice `k₀` (identity elsewhere) to a state
embedded on slice `k₀` applies `U` directly inside the embedding. -/
public theorem conjEquiv_liftFiber_embed {α β κ : Type*} [Fintype α] [Fintype β] [Fintype κ]
    [DecidableEq κ] (e : β ≃ κ × α) (k₀ : κ)
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (ψ : EuclideanSpace ℂ α) :
    conjEquiv e (liftFiber fun k => if k = k₀ then U else LinearIsometryEquiv.refl ℂ _)
      (WithLp.toLp 2 fun b => if (e b).1 = k₀ then ψ.ofLp (e b).2 else 0) =
      WithLp.toLp 2 fun b => if (e b).1 = k₀ then (U ψ).ofLp (e b).2 else 0 := by
  ext b
  rw [conjEquiv_apply_ofLp]
  change ((if (e b).1 = k₀ then U else LinearIsometryEquiv.refl ℂ _)
    (WithLp.toLp 2 fun a' =>
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
        (WithLp.toLp 2 fun b' => if (e b').1 = k₀ then ψ.ofLp (e b').2 else 0)).ofLp
        ((e b).1, a'))).ofLp (e b).2 = _
  by_cases hk : (e b).1 = k₀
  · simp only [hk, ↓reduceIte]
    have hslice : (WithLp.toLp 2 fun a' : α =>
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
          (WithLp.toLp 2 fun b' => if (e b').1 = k₀ then ψ.ofLp (e b').2 else 0)).ofLp
          (k₀, a')) = ψ := by
      ext a'
      simp [LinearIsometryEquiv.piLpCongrLeft_apply]
    rw [hslice]
  · simp only [hk, ↓reduceIte, LinearIsometryEquiv.coe_refl, id_eq]
    simp [LinearIsometryEquiv.piLpCongrLeft_apply, hk]

/-- Helper lemma: applying an arbitrary fiber-lifted family `U` to a product state
`fun b => c (e b).1 * (ψ (e b).1).ofLp (e b).2` scales each fiber by `U (e b).1`. -/
public theorem conjEquiv_liftFiber_prod {α β κ : Type*} [Fintype α] [Fintype β] [Fintype κ]
    (e : β ≃ κ × α)
    (U : κ → (EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α))
    (c : κ → ℂ) (ψ : κ → EuclideanSpace ℂ α) :
    conjEquiv e (liftFiber U)
      (WithLp.toLp 2 fun b => c (e b).1 * (ψ (e b).1).ofLp (e b).2) =
      WithLp.toLp 2 fun b => c (e b).1 * (U (e b).1 (ψ (e b).1)).ofLp (e b).2 := by
  ext b
  rw [conjEquiv_apply_ofLp]
  change (U (e b).1 (WithLp.toLp 2 fun a' =>
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
      (WithLp.toLp 2 fun b' => c (e b').1 * (ψ (e b').1).ofLp (e b').2)).ofLp
      ((e b).1, a'))).ofLp (e b).2 = _
  have hslice : (WithLp.toLp 2 fun a' : α =>
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
        (WithLp.toLp 2 fun b' => c (e b').1 * (ψ (e b').1).ofLp (e b').2)).ofLp
        ((e b).1, a')) = c (e b).1 • ψ (e b).1 := by
    ext a'
    simp [LinearIsometryEquiv.piLpCongrLeft_apply]
  rw [hslice, map_smul, PiLp.smul_apply, smul_eq_mul]

/-- Explicit Householder-based unitary on `EuclideanSpace ℂ α` mapping `ket b₀` to any target
unit vector `ψ` (`‖ψ‖ = 1`). -/
public noncomputable def statePrepUnitary {α : Type*} [Fintype α] [DecidableEq α]
    (b₀ : α) (ψ : EuclideanSpace ℂ α) (hψ : ‖ψ‖ = 1) :
    EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α := by
  let c : ℂ := inner ℂ (ket b₀) ψ
  let ω : ℂ := if c = 0 then 1 else -((starRingEnd ℂ c) / (‖c‖ : ℂ))
  have hω_norm : ‖ω‖ = 1 := by
    by_cases hc : c = 0
    · simp [ω, hc]
    · have hcpos : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
      simp only [ω, hc, ↓reduceIte, norm_neg, norm_div, RCLike.norm_conj, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (norm_nonneg c), div_self hcpos]
  have hω_mul : ω * c = -(‖c‖ : ℂ) := by
    by_cases hc : c = 0
    · simp [ω, hc]
    · have hcpos : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
      simp only [ω, hc, ↓reduceIte]
      have hmul : starRingEnd ℂ c * c = ((‖c‖ : ℂ) ^ 2) := by
        rw [mul_comm, Complex.mul_conj']
      rw [neg_mul, div_mul_eq_mul_div, hmul, sq, mul_div_cancel_right₀ _ hcpos]
  let w : EuclideanSpace ℂ α := ω • ψ
  have hw_norm : ‖w‖ = 1 := by simp [w, norm_smul, hω_norm, hψ]
  let u : EuclideanSpace ℂ α := ket b₀ - w
  have huv : inner ℂ (ket b₀) w = -(‖c‖ : ℂ) := by
    simp only [w, inner_smul_right, c, hω_mul]
  have hwu : inner ℂ w (ket b₀) = -(‖c‖ : ℂ) := by
    rw [← inner_conj_symm, huv]
    simp
  have hu_norm_sq : ‖u‖ ^ 2 = 2 + 2 * ‖c‖ := by
    have h1 : (‖u‖ ^ 2 : ℂ) = inner ℂ u u := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    have h2 : inner ℂ u u = (2 + 2 * ‖c‖ : ℂ) := by
      change inner ℂ (ket b₀ - w) (ket b₀ - w) = _
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K, norm_ket, hw_norm, huv, hwu]
      push_cast
      ring
    have h3 : ((‖u‖ ^ 2 : ℝ) : ℂ) = ((2 + 2 * ‖c‖ : ℝ) : ℂ) := by
      simpa using h1.trans h2
    exact Complex.ofReal_injective h3
  have hu_pos : (0 : ℝ) < ‖u‖ ^ 2 := by
    rw [hu_norm_sq]; linarith [norm_nonneg c]
  let αc : ℂ := ((2 / ‖u‖ ^ 2 : ℝ) : ℂ)
  have huu : inner ℂ u u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  have hα_mul : αc * inner ℂ u u = 2 := by
    rw [huu]
    simp only [αc, Complex.ofReal_div, Complex.ofReal_ofNat]
    exact div_mul_cancel₀ (2 : ℂ) (Complex.ofReal_ne_zero.mpr hu_pos.ne')
  have hα_conj : starRingEnd ℂ αc = αc := by
    simp only [αc, Complex.conj_ofReal]
  let H : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α :=
    { toFun := fun x => x - (αc * inner ℂ u x) • u
      invFun := fun x => x - (αc * inner ℂ u x) • u
      map_add' := fun x y => by
        rw [inner_add_right, mul_add, add_smul]
        abel
      map_smul' := fun r x => by
        simp only [inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]
        congr 2; ring
      left_inv := fun x => by
        simp only [inner_sub_right, inner_smul_right]
        have h1 : αc * (inner ℂ u x - αc * inner ℂ u x * inner ℂ u u) = -(αc * inner ℂ u x) := by
          calc αc * (inner ℂ u x - αc * inner ℂ u x * inner ℂ u u)
              = αc * inner ℂ u x * (1 - αc * inner ℂ u u) := by ring
            _ = αc * inner ℂ u x * (1 - 2) := by rw [hα_mul]
            _ = -(αc * inner ℂ u x) := by ring
        rw [h1, neg_smul, sub_neg_eq_add, sub_add_cancel]
      right_inv := fun x => by
        simp only [inner_sub_right, inner_smul_right]
        have h1 : αc * (inner ℂ u x - αc * inner ℂ u x * inner ℂ u u) = -(αc * inner ℂ u x) := by
          calc αc * (inner ℂ u x - αc * inner ℂ u x * inner ℂ u u)
              = αc * inner ℂ u x * (1 - αc * inner ℂ u u) := by ring
            _ = αc * inner ℂ u x * (1 - 2) := by rw [hα_mul]
            _ = -(αc * inner ℂ u x) := by ring
        rw [h1, neg_smul, sub_neg_eq_add, sub_add_cancel]
      norm_map' := fun x => by
        have hsq : ‖x - (αc * inner ℂ u x) • u‖ ^ 2 = ‖x‖ ^ 2 := by
          have h1 : ((‖x - (αc * inner ℂ u x) • u‖ ^ 2 : ℝ) : ℂ) =
              inner ℂ (x - (αc * inner ℂ u x) • u) (x - (αc * inner ℂ u x) • u) := by
            rw [inner_self_eq_norm_sq_to_K]; simp
          have h2 : inner ℂ (x - (αc * inner ℂ u x) • u) (x - (αc * inner ℂ u x) • u) =
              inner ℂ x x := by
            have hxu : inner ℂ x u = starRingEnd ℂ (inner ℂ u x) := (inner_conj_symm _ _).symm
            rw [inner_sub_left, inner_sub_right, inner_sub_right,
              inner_smul_right, inner_smul_left, inner_smul_left, inner_smul_right,
              map_mul, hα_conj, hxu]
            set z := inner ℂ u x
            have hterm : starRingEnd ℂ z * z * (αc * (αc * inner ℂ u u)) =
                2 * αc * (starRingEnd ℂ z * z) := by
              rw [hα_mul]; ring
            calc inner ℂ x x - αc * z * starRingEnd ℂ z -
                  (αc * starRingEnd ℂ z * z - αc * starRingEnd ℂ z * (αc * z * inner ℂ u u))
                = inner ℂ x x - 2 * αc * (starRingEnd ℂ z * z) +
                  starRingEnd ℂ z * z * (αc * (αc * inner ℂ u u)) := by ring
              _ = inner ℂ x x := by rw [hterm]; ring
          have h3 : ((‖x - (αc * inner ℂ u x) • u‖ ^ 2 : ℝ) : ℂ) = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
            rw [h1, h2, inner_self_eq_norm_sq_to_K]; simp
          exact Complex.ofReal_injective h3
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  let scale : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α :=
    { toFun := fun x => (starRingEnd ℂ ω) • x
      invFun := fun x => ω • x
      map_add' := fun x y => smul_add _ _ _
      map_smul' := fun r x => by simp [smul_smul, mul_comm]
      left_inv := fun x => by
        dsimp only
        rw [smul_smul, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω_norm]; simp
      right_inv := fun x => by
        dsimp only
        rw [smul_smul, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω_norm]; simp
      norm_map' := fun x => by simp [norm_smul, hω_norm] }
  exact H.trans scale

public theorem statePrepUnitary_ket {α : Type*} [Fintype α] [DecidableEq α]
    (b₀ : α) (ψ : EuclideanSpace ℂ α) (hψ : ‖ψ‖ = 1) :
    statePrepUnitary b₀ ψ hψ (ket b₀) = ψ := by
  unfold statePrepUnitary
  dsimp only
  set c : ℂ := inner ℂ (ket b₀) ψ
  set ω : ℂ := if c = 0 then 1 else -((starRingEnd ℂ c) / (‖c‖ : ℂ))
  have hω_norm : ‖ω‖ = 1 := by
    by_cases hc : c = 0
    · simp [ω, hc]
    · have hcpos : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
      simp only [ω, hc, ↓reduceIte, norm_neg, norm_div, RCLike.norm_conj, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (norm_nonneg c), div_self hcpos]
  have hω_mul : ω * c = -(‖c‖ : ℂ) := by
    by_cases hc : c = 0
    · simp [ω, hc]
    · have hcpos : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
      simp only [ω, hc, ↓reduceIte]
      have hmul : starRingEnd ℂ c * c = ((‖c‖ : ℂ) ^ 2) := by
        rw [mul_comm, Complex.mul_conj']
      rw [neg_mul, div_mul_eq_mul_div, hmul, sq, mul_div_cancel_right₀ _ hcpos]
  set w : EuclideanSpace ℂ α := ω • ψ
  have hw_norm : ‖w‖ = 1 := by simp [w, norm_smul, hω_norm, hψ]
  set u : EuclideanSpace ℂ α := ket b₀ - w
  have huv : inner ℂ (ket b₀) w = -(‖c‖ : ℂ) := by simp [w, inner_smul_right, c, hω_mul]
  have hwu : inner ℂ w (ket b₀) = -(‖c‖ : ℂ) := by rw [← inner_conj_symm, huv]; simp
  have hu_norm_sq : ‖u‖ ^ 2 = 2 + 2 * ‖c‖ := by
    have h1 : (‖u‖ ^ 2 : ℂ) = inner ℂ u u := by rw [inner_self_eq_norm_sq_to_K]; simp
    have h2 : inner ℂ u u = (2 + 2 * ‖c‖ : ℂ) := by
      change inner ℂ (ket b₀ - w) (ket b₀ - w) = _
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K, norm_ket, hw_norm, huv, hwu]
      push_cast
      ring
    exact Complex.ofReal_injective (by simpa using h1.trans h2)
  have hu_inner_ket : inner ℂ u (ket b₀) = (1 + ‖c‖ : ℂ) := by
    change inner ℂ (ket b₀ - w) (ket b₀) = _
    rw [inner_sub_left, inner_self_eq_norm_sq_to_K, norm_ket, hwu]
    push_cast
    ring
  have hcoef : ((2 / ‖u‖ ^ 2 : ℝ) : ℂ) * inner ℂ u (ket b₀) = 1 := by
    rw [hu_norm_sq, hu_inner_ket]
    have hne1 : (1 + (‖c‖ : ℂ)) ≠ 0 := by
      have : (0 : ℝ) < 1 + ‖c‖ := by linarith [norm_nonneg c]
      exact_mod_cast this.ne'
    push_cast
    rw [show (2 + 2 * (‖c‖ : ℂ)) = 2 * (1 + (‖c‖ : ℂ)) by ring, div_mul_eq_mul_div,
      mul_div_mul_left _ _ (two_ne_zero : (2 : ℂ) ≠ 0), div_self hne1]
  have hrefl : (ket b₀ - ((((2 / ‖u‖ ^ 2 : ℝ) : ℂ) * inner ℂ u (ket b₀)) • u) :
      EuclideanSpace ℂ α) = w := by
    rw [hcoef, one_smul]
    exact sub_sub_cancel _ _
  have hres : ((starRingEnd ℂ ω) •
      (ket b₀ - ((((2 / ‖u‖ ^ 2 : ℝ) : ℂ) * inner ℂ u (ket b₀)) • u) :
        EuclideanSpace ℂ α)) = ψ := by
    rw [hrefl]
    simp only [w, smul_smul, mul_comm (starRingEnd ℂ ω) ω, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, hω_norm, one_pow, Complex.ofReal_one, one_smul]
  exact hres

/-! ### Embedding Raw `QuantumQueryAlg` into `CtrlCircuit` (`ofRaw`) -/

/-- Embed any raw `QuantumQueryAlg` into a `CtrlCircuit` with the exact same `ops` by setting
both oracle control bits to `true`. -/
public noncomputable def ofRaw (A : QuantumQueryAlg m n F Out) :
    CtrlCircuit m n F Out A.W A.ops :=
  let e : CtrlBasis m n F Out A.W ≃ (Bool × Bool) × MvMBasis m n F Out A.W :=
    { toFun := fun ⟨⟨cm, ij, zm⟩, ⟨cv, k, zv⟩, out, w⟩ => ⟨⟨cm, cv⟩, ⟨ij, zm, k, zv, out, w⟩⟩
      invFun := fun ⟨⟨cm, cv⟩, ⟨ij, zm, k, zv, out, w⟩⟩ => ⟨⟨cm, ij, zm⟩, ⟨cv, k, zv⟩, out, w⟩
      left_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _, _, _, _, _⟩⟩ => rfl }
  { init := WithLp.toLp 2 fun b =>
      if (e b).1 = (true, true) then A.init.ofLp (e b).2 else 0
    norm_init := by
      have hsq : ‖(WithLp.toLp 2 fun b : CtrlBasis m n F Out A.W =>
          if (e b).1 = (true, true) then A.init.ofLp (e b).2 else 0 :
          CtrlState m n F Out A.W)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
        simp only [Equiv.apply_symm_apply]
        rw [Finset.sum_eq_single (true, true) (fun cc _ hcc => by simp [hcc]) (by simp)]
        simp only [↓reduceIte]
        have h := congrArg (fun t => t ^ 2) A.norm_init
        rw [EuclideanSpace.norm_sq_eq, one_pow] at h
        exact h
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
    steps := fun t => conjEquiv e (liftFiber fun cc =>
      if cc = (true, true) then A.steps t else LinearIsometryEquiv.refl ℂ _) }

public theorem ofRaw_evalPrefix (A : QuantumQueryAlg m n F Out)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (t : ℕ) (ht : t ≤ A.ops.length) :
    (ofRaw A).evalPrefix M v t ht =
      WithLp.toLp 2 fun b : CtrlBasis m n F Out A.W =>
        if b.1.1 = true ∧ b.2.1.1 = true then
          (A.evalPrefix M v t ht).ofLp
            ⟨b.1.2.1, b.1.2.2, b.2.1.2.1, b.2.1.2.2, b.2.2.1, b.2.2.2⟩
        else 0 := by
  let e : CtrlBasis m n F Out A.W ≃ (Bool × Bool) × MvMBasis m n F Out A.W :=
    { toFun := fun ⟨⟨cm, ij, zm⟩, ⟨cv, k, zv⟩, out, w⟩ => ⟨⟨cm, cv⟩, ⟨ij, zm, k, zv, out, w⟩⟩
      invFun := fun ⟨⟨cm, cv⟩, ⟨ij, zm, k, zv, out, w⟩⟩ => ⟨⟨cm, ij, zm⟩, ⟨cv, k, zv⟩, out, w⟩
      left_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _, _, _, _, _⟩⟩ => rfl }
  have hembed : ∀ (ψ : MvMState m n F Out A.W),
      (WithLp.toLp 2 fun b : CtrlBasis m n F Out A.W =>
        if (e b).1 = (true, true) then ψ.ofLp (e b).2 else 0) =
      (WithLp.toLp 2 fun b : CtrlBasis m n F Out A.W =>
        if b.1.1 = true ∧ b.2.1.1 = true then
          ψ.ofLp ⟨b.1.2.1, b.1.2.2, b.2.1.2.1, b.2.1.2.2, b.2.2.1, b.2.2.2⟩
        else 0) := by
    intro ψ; ext ⟨⟨cm, ij, zm⟩, ⟨cv, k, zv⟩, out, w⟩; simp [e]
  induction t with
  | zero =>
    rw [evalPrefix, QuantumQueryAlg.evalPrefix_zero]
    rw [← hembed]
    exact conjEquiv_liftFiber_embed e (true, true) (A.steps ⟨0, Nat.zero_lt_succ _⟩) A.init
  | succ t ih =>
    rw [evalPrefix, QuantumQueryAlg.evalPrefix_succ, ih (Nat.le_of_succ_le ht), ← hembed]
    have hor : ctrlOracleUnitary (A.ops.get ⟨t, ht⟩) M v
        (WithLp.toLp 2 fun b : CtrlBasis m n F Out A.W =>
          if (e b).1 = (true, true) then
            (A.evalPrefix M v t (Nat.le_of_succ_le ht)).ofLp (e b).2
          else 0) =
        WithLp.toLp 2 fun b : CtrlBasis m n F Out A.W =>
          if (e b).1 = (true, true) then
            (mvmOracleUnitary (A.ops.get ⟨t, ht⟩) M v
              (A.evalPrefix M v t (Nat.le_of_succ_le ht))).ofLp (e b).2
          else 0 := by
      ext ⟨⟨cm, ⟨i, j⟩, zm⟩, ⟨cv, k, zv⟩, out, w⟩
      simp only [ctrlOracleUnitary, permUnitary_apply, mvmOracleUnitary_apply]
      cases A.ops.get ⟨t, ht⟩ <;> cases cm <;> cases cv <;>
        simp [ctrlOraclePerm, e]
    rw [hor, ← hembed]
    exact conjEquiv_liftFiber_embed e (true, true) (A.steps ⟨t + 1, Nat.succ_lt_succ ht⟩) _

public theorem ofRaw_outputProb [DecidableEq Out] (A : QuantumQueryAlg m n F Out)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (y : Out) :
    (ofRaw A).outputProb M v y = A.outputProb M v y := by
  let e : CtrlBasis m n F Out A.W ≃ (Bool × Bool) × MvMBasis m n F Out A.W :=
    { toFun := fun ⟨⟨cm, ij, zm⟩, ⟨cv, k, zv⟩, out, w⟩ => ⟨⟨cm, cv⟩, ⟨ij, zm, k, zv, out, w⟩⟩
      invFun := fun ⟨⟨cm, cv⟩, ⟨ij, zm, k, zv, out, w⟩⟩ => ⟨⟨cm, ij, zm⟩, ⟨cv, k, zv⟩, out, w⟩
      left_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _, _, _, _, _⟩⟩ => rfl }
  rw [outputProb, eval, ofRaw_evalPrefix, QuantumQueryAlg.outputProb_eq_sum,
    QuantumQueryAlg.eval_eq, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (true, true) (fun cc _ hcc => by
    refine Finset.sum_eq_zero fun x _ => ?_
    rcases cc with ⟨cm, cv⟩
    cases cm <;> cases cv <;> simp [e] at hcc ⊢) (by simp)]
  simp [e]

public theorem ofRaw_outputPMF [DecidableEq Out] (A : QuantumQueryAlg m n F Out)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) :
    (ofRaw A).outputPMF M v = A.outputPMF M v := by
  ext y; simp [outputPMF, QuantumQueryAlg.outputPMF_apply, ofRaw_outputProb]

/-! ### Compiling `CtrlCircuit` to Raw Uncontrolled `QuantumQueryAlg` (`toRaw`) -/

/-- Expand each controlled oracle operation into a pair `[op, op.inv]` of raw uncontrolled oracle
calls (so controlled-`U_M` compiles to `U_M` + `U_M†`, controlled-`U_v` to `U_v` + `U_v†`). -/
public def expandOp : MvMOracleOp → List MvMOracleOp
  | .matFwd => [.matFwd, .matInv]
  | .matInv => [.matInv, .matFwd]
  | .vecFwd => [.vecFwd, .vecInv]
  | .vecInv => [.vecInv, .vecFwd]

/-- Expand a list of controlled oracle ops into twice as many raw uncontrolled ops. -/
public def expandOps (ops : List MvMOracleOp) : List MvMOracleOp :=
  ops.flatMap expandOp

public theorem expandOps_length (ops : List MvMOracleOp) :
    (expandOps ops).length = 2 * ops.length := by
  induction ops with
  | nil => rfl
  | cons op tl ih =>
    simp only [expandOps] at ih ⊢
    simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
    cases op <;> simp [expandOp] <;> omega

public theorem expandOps_matrixQueries (ops : List MvMOracleOp) :
    (expandOps ops).countP MvMOracleOp.isMatrix = 2 * ops.countP MvMOracleOp.isMatrix := by
  induction ops with
  | nil => rfl
  | cons op tl ih =>
    simp only [expandOps] at ih ⊢
    simp only [List.flatMap_cons, List.countP_append, List.countP_cons, ih]
    cases op <;> simp [expandOp, List.countP_cons, List.countP_nil] <;> omega

public theorem expandOps_vectorQueries (ops : List MvMOracleOp) :
    (expandOps ops).countP MvMOracleOp.isVector = 2 * ops.countP MvMOracleOp.isVector := by
  induction ops with
  | nil => rfl
  | cons op tl ih =>
    simp only [expandOps] at ih ⊢
    simp only [List.flatMap_cons, List.countP_append, List.countP_cons, ih]
    cases op <;> simp [expandOp, List.countP_cons, List.countP_nil] <;> omega

private theorem expandOps_get_even (ops : List MvMOracleOp) (t : ℕ) (ht : t < ops.length) :
    (expandOps ops).get ⟨2 * t, by rw [expandOps_length]; omega⟩ = ops.get ⟨t, ht⟩ := by
  induction ops generalizing t with
  | nil => simp at ht
  | cons op tl ih =>
    cases t with
    | zero => cases op <;> rfl
    | succ t =>
      cases op <;>
        simpa [expandOps, expandOp, Nat.mul_succ] using ih t (Nat.lt_of_succ_lt_succ ht)

private theorem expandOps_get_odd (ops : List MvMOracleOp) (t : ℕ) (ht : t < ops.length) :
    (expandOps ops).get ⟨2 * t + 1, by rw [expandOps_length]; omega⟩ =
      match ops.get ⟨t, ht⟩ with
      | .matFwd => .matInv
      | .matInv => .matFwd
      | .vecFwd => .vecInv
      | .vecInv => .vecFwd := by
  induction ops generalizing t with
  | nil => simp at ht
  | cons op tl ih =>
    cases t with
    | zero => cases op <;> rfl
    | succ t =>
      cases op <;>
        simpa [expandOps, expandOp, Nat.mul_succ] using ih t (Nat.lt_of_succ_lt_succ ht)

/-- Raw workspace used by `toRaw`: stores `(cm, cv)`, a clean ancilla `a : F`, and `W`. -/
public abbrev RawWork (F W : Type) := Bool × Bool × F × W

private def toRawEquiv {m n : ℕ} {F Out W : Type} :
    MvMBasis m n F Out (RawWork F W) ≃ F × CtrlBasis m n F Out W where
  toFun := fun ⟨ij, zm, k, zv, out, cm, cv, a, w⟩ =>
    ⟨a, ⟨⟨cm, ij, zm⟩, ⟨cv, k, zv⟩, out, w⟩⟩
  invFun := fun ⟨a, ⟨⟨cm, ij, zm⟩, ⟨cv, k, zv⟩, out, w⟩⟩ =>
    ⟨ij, zm, k, zv, out, cm, cv, a, w⟩
  left_inv := fun ⟨_, _, _, _, _, _, _, _, _⟩ => rfl
  right_inv := fun ⟨_, ⟨⟨_, _, _⟩, ⟨_, _, _⟩, _, _⟩⟩ => rfl

private def swapAncPerm {m n : ℕ} {F Out W : Type} (isMat : Bool) :
    Equiv.Perm (MvMBasis m n F Out (RawWork F W)) :=
  if isMat then
    { toFun := fun ⟨ij, zm, k, zv, out, cm, cv, a, w⟩ => ⟨ij, a, k, zv, out, cm, cv, zm, w⟩
      invFun := fun ⟨ij, zm, k, zv, out, cm, cv, a, w⟩ => ⟨ij, a, k, zv, out, cm, cv, zm, w⟩
      left_inv := fun ⟨_, _, _, _, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _, _, _, _⟩ => rfl }
  else
    { toFun := fun ⟨ij, zm, k, zv, out, cm, cv, a, w⟩ => ⟨ij, zm, k, a, out, cm, cv, zv, w⟩
      invFun := fun ⟨ij, zm, k, zv, out, cm, cv, a, w⟩ => ⟨ij, zm, k, a, out, cm, cv, zv, w⟩
      left_inv := fun ⟨_, _, _, _, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _, _, _, _⟩ => rfl }

omit [Fintype F] [Fintype Out] [Fintype W] in
private def ctrlCopyPerm (isMat : Bool) :
    Equiv.Perm (MvMBasis m n F Out (RawWork F W)) :=
  if isMat then
    { toFun := fun ⟨ij, zm, k, zv, out, cm, cv, a, w⟩ =>
        ⟨ij, zm, k, zv, out, cm, cv, if cm then a + zm else a, w⟩
      invFun := fun ⟨ij, zm, k, zv, out, cm, cv, a, w⟩ =>
        ⟨ij, zm, k, zv, out, cm, cv, if cm then a - zm else a, w⟩
      left_inv := fun ⟨_, _, _, _, _, cm, _, _, _⟩ => by cases cm <;> simp
      right_inv := fun ⟨_, _, _, _, _, cm, _, _, _⟩ => by cases cm <;> simp }
  else
    { toFun := fun ⟨ij, zm, k, zv, out, cm, cv, a, w⟩ =>
        ⟨ij, zm, k, zv, out, cm, cv, if cv then a + zv else a, w⟩
      invFun := fun ⟨ij, zm, k, zv, out, cm, cv, a, w⟩ =>
        ⟨ij, zm, k, zv, out, cm, cv, if cv then a - zv else a, w⟩
      left_inv := fun ⟨_, _, _, _, _, _, cv, _, _⟩ => by cases cv <;> simp
      right_inv := fun ⟨_, _, _, _, _, _, cv, _, _⟩ => by cases cv <;> simp }

/-- Compile a controlled-oracle circuit `C` into a raw uncontrolled `QuantumQueryAlg` making
exactly `2 * ops.length` raw oracle queries (`2 * C.matrixQueries` matrix queries) with identical
output probabilities on every `(M, v)`. -/
public noncomputable def toRaw [DecidableEq F] [DecidableEq W] {ops : List MvMOracleOp}
    (C : CtrlCircuit m n F Out W ops) : QuantumQueryAlg m n F Out :=
  let liftStep (t : Fin (ops.length + 1)) :
      MvMState m n F Out (RawWork F W) ≃ₗᵢ[ℂ] MvMState m n F Out (RawWork F W) :=
    conjEquiv toRawEquiv (liftFiber fun a : F =>
      if a = 0 then C.steps t else LinearIsometryEquiv.refl ℂ _)
  let preOp (t : ℕ) (ht : t < ops.length) :
      MvMState m n F Out (RawWork F W) ≃ₗᵢ[ℂ] MvMState m n F Out (RawWork F W) :=
    permUnitary (swapAncPerm (ops.get ⟨t, ht⟩).isMatrix)
  let midOp (t : ℕ) (ht : t < ops.length) :
      MvMState m n F Out (RawWork F W) ≃ₗᵢ[ℂ] MvMState m n F Out (RawWork F W) :=
    permUnitary (ctrlCopyPerm (ops.get ⟨t, ht⟩).isMatrix)
  { W := RawWork F W
    fintypeW := inferInstance
    decEqW := inferInstance
    ops := expandOps ops
    init := WithLp.toLp 2 fun b =>
      if (toRawEquiv b).1 = 0 then C.init.ofLp (toRawEquiv b).2 else 0
    norm_init := by
      have hsq : ‖(WithLp.toLp 2 fun b : MvMBasis m n F Out (RawWork F W) =>
          if (toRawEquiv b).1 = 0 then C.init.ofLp (toRawEquiv b).2 else 0 :
          MvMState m n F Out (RawWork F W))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp toRawEquiv.symm, Fintype.sum_prod_type]
        simp only [Equiv.apply_symm_apply]
        rw [Finset.sum_eq_single (0 : F) (fun a _ ha => by simp [ha]) (by simp)]
        simp only [↓reduceIte]
        have h := congrArg (fun t => t ^ 2) C.norm_init
        rw [EuclideanSpace.norm_sq_eq, one_pow] at h
        exact h
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
    steps := fun idx =>
      if h0 : idx.val = 0 then
        if hlen : 0 < ops.length then
          (liftStep ⟨0, Nat.zero_lt_succ _⟩).trans (preOp 0 hlen)
        else
          liftStep ⟨0, Nat.zero_lt_succ _⟩
      else if heven : idx.val % 2 = 0 then
        let t := idx.val / 2
        have ht_le : t ≤ ops.length := by
          have hlt : idx.val < 2 * ops.length + 1 := by simpa [expandOps_length] using idx.isLt
          omega
        let postPrev := preOp (t - 1) (by omega)
        let curStep := liftStep ⟨t, Nat.lt_succ_of_le ht_le⟩
        if ht_lt : t < ops.length then
          postPrev.trans (curStep.trans (preOp t ht_lt))
        else
          postPrev.trans curStep
      else
        let t := idx.val / 2
        have ht_lt : t < ops.length := by
          have hlt : idx.val < 2 * ops.length + 1 := by simpa [expandOps_length] using idx.isLt
          omega
        midOp t ht_lt }

public theorem toRaw_matrixQueries [DecidableEq F] [DecidableEq W] {ops : List MvMOracleOp}
    (C : CtrlCircuit m n F Out W ops) :
    (C.toRaw).matrixQueries = 2 * ops.countP MvMOracleOp.isMatrix := by
  rw [QuantumQueryAlg.matrixQueries_eq]
  exact expandOps_matrixQueries ops

public theorem toRaw_vectorQueries [DecidableEq F] [DecidableEq W] {ops : List MvMOracleOp}
    (C : CtrlCircuit m n F Out W ops) :
    (C.toRaw).vectorQueries = 2 * ops.countP MvMOracleOp.isVector := by
  rw [QuantumQueryAlg.vectorQueries_eq]
  exact expandOps_vectorQueries ops

private theorem toRaw_evalPrefix_even [DecidableEq F] [DecidableEq W] {ops : List MvMOracleOp}
    (C : CtrlCircuit m n F Out W ops) (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F)
    (t : ℕ) (ht : t ≤ ops.length) :
    (C.toRaw).evalPrefix M v (2 * t) (by rw [toRaw, expandOps_length]; omega) =
      let embed (ψ : CtrlState m n F Out W) : MvMState m n F Out (RawWork F W) :=
        WithLp.toLp 2 fun b => if (toRawEquiv b).1 = 0 then ψ.ofLp (toRawEquiv b).2 else 0
      if hlt : t < ops.length then
        permUnitary (swapAncPerm (ops.get ⟨t, hlt⟩).isMatrix) (embed (C.evalPrefix M v t ht))
      else
        embed (C.evalPrefix M v t ht) := by
  let embed : CtrlState m n F Out W → MvMState m n F Out (RawWork F W) :=
    fun ψ => WithLp.toLp 2 fun b => if (toRawEquiv b).1 = 0 then ψ.ofLp (toRawEquiv b).2 else 0
  have hlift : ∀ (k : Fin (ops.length + 1)) (ψ : CtrlState m n F Out W),
      conjEquiv toRawEquiv (liftFiber fun a : F =>
        if a = 0 then C.steps k else LinearIsometryEquiv.refl ℂ _) (embed ψ) =
      embed (C.steps k ψ) :=
    fun k ψ => conjEquiv_liftFiber_embed toRawEquiv 0 (C.steps k) ψ
  have hgadg : ∀ (t' : ℕ) (ht' : t' < ops.length) (ψ : CtrlState m n F Out W),
      let op := ops.get ⟨t', ht'⟩
      let opInv := match op with
        | .matFwd => MvMOracleOp.matInv | .matInv => .matFwd
        | .vecFwd => .vecInv | .vecInv => .vecFwd
      permUnitary (swapAncPerm op.isMatrix)
        (mvmOracleUnitary opInv M v
          (permUnitary (ctrlCopyPerm op.isMatrix)
            (mvmOracleUnitary op M v
              (permUnitary (swapAncPerm op.isMatrix) (embed ψ))))) =
      embed (ctrlOracleUnitary op M v ψ) := by
    intro t' ht' ψ
    set op := ops.get ⟨t', ht'⟩
    ext ⟨⟨i, j⟩, zm, k, zv, out, cm, cv, a, w⟩
    simp only [mvmOracleUnitary_apply, ctrlOracleUnitary, permUnitary_apply, embed]
    cases op
    · simp only [MvMOracleOp.isMatrix_matFwd, swapAncPerm, ctrlCopyPerm,
        mvmOraclePerm_symm_matInv, mvmOraclePerm_symm_matFwd, ctrlOraclePerm_symm_matFwd,
        toRawEquiv, ↓reduceIte, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      cases cm <;> by_cases ha : a = 0 <;> simp [ha, sub_eq_add_neg, add_assoc]
    · simp only [MvMOracleOp.isMatrix_matInv, swapAncPerm, ctrlCopyPerm,
        mvmOraclePerm_symm_matFwd, mvmOraclePerm_symm_matInv, ctrlOraclePerm_symm_matInv,
        toRawEquiv, ↓reduceIte, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      cases cm <;> by_cases ha : a = 0 <;> simp [ha, sub_eq_add_neg, add_assoc]
    · simp only [MvMOracleOp.isMatrix_vecFwd, swapAncPerm, ctrlCopyPerm,
        mvmOraclePerm_symm_vecInv, mvmOraclePerm_symm_vecFwd, ctrlOraclePerm_symm_vecFwd,
        toRawEquiv, Bool.false_eq_true, ↓reduceIte, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      cases cv <;> by_cases ha : a = 0 <;> simp [ha, sub_eq_add_neg, add_assoc]
    · simp only [MvMOracleOp.isMatrix_vecInv, swapAncPerm, ctrlCopyPerm,
        mvmOraclePerm_symm_vecFwd, mvmOraclePerm_symm_vecInv, ctrlOraclePerm_symm_vecInv,
        toRawEquiv, Bool.false_eq_true, ↓reduceIte, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      cases cv <;> by_cases ha : a = 0 <;> simp [ha, sub_eq_add_neg, add_assoc]
  induction t with
  | zero =>
    rw [QuantumQueryAlg.evalPrefix_zero]
    by_cases hlen : 0 < ops.length
    · simp only [toRaw, hlen, ↓reduceDIte]
      change permUnitary (swapAncPerm (ops.get ⟨0, hlen⟩).isMatrix)
        ((conjEquiv toRawEquiv (liftFiber fun a : F =>
          if a = 0 then C.steps ⟨0, Nat.zero_lt_succ _⟩ else LinearIsometryEquiv.refl ℂ _))
          (embed C.init)) =
        permUnitary (swapAncPerm (ops.get ⟨0, hlen⟩).isMatrix)
          (embed (C.evalPrefix M v 0 ht))
      rw [hlift ⟨0, Nat.zero_lt_succ _⟩ C.init]
      rfl
    · simp only [toRaw, hlen, ↓reduceDIte]
      change (conjEquiv toRawEquiv (liftFiber fun a : F =>
          if a = 0 then C.steps ⟨0, Nat.zero_lt_succ _⟩ else LinearIsometryEquiv.refl ℂ _))
          (embed C.init) =
        embed (C.evalPrefix M v 0 ht)
      rw [hlift ⟨0, Nat.zero_lt_succ _⟩ C.init]
      rfl
  | succ t ih =>
    have ht_lt : t < ops.length := ht
    have hprev := ih (Nat.le_of_succ_le ht)
    simp only [ht_lt, ↓reduceDIte] at hprev
    have hstep1 : (C.toRaw).evalPrefix M v (2 * t + 1)
        (by rw [toRaw, expandOps_length]; omega) =
        permUnitary (ctrlCopyPerm (ops.get ⟨t, ht_lt⟩).isMatrix)
          (mvmOracleUnitary (ops.get ⟨t, ht_lt⟩) M v
            (permUnitary (swapAncPerm (ops.get ⟨t, ht_lt⟩).isMatrix)
              (embed (C.evalPrefix M v t (Nat.le_of_succ_le ht))))) := by
      rw [QuantumQueryAlg.evalPrefix_succ, hprev]
      have hget : (C.toRaw).ops.get ⟨2 * t, by rw [toRaw, expandOps_length]; omega⟩ =
          ops.get ⟨t, ht_lt⟩ := expandOps_get_even ops t ht_lt
      rw [hget]
      have hneq0 : ¬ (2 * t + 1 = 0) := by omega
      have hodd : ¬ ((2 * t + 1) % 2 = 0) := by omega
      have hdiv : (2 * t + 1) / 2 = t := by omega
      simp only [toRaw, hneq0, hodd, ↓reduceDIte, hdiv]
      rfl
    rw [show (C.toRaw).evalPrefix M v (2 * (t + 1)) (by rw [toRaw, expandOps_length]; omega) =
        (C.toRaw).evalPrefix M v ((2 * t + 1) + 1) (by rw [toRaw, expandOps_length]; omega) by
      congr 1]
    rw [QuantumQueryAlg.evalPrefix_succ, hstep1]
    have hget2 := expandOps_get_odd ops t ht_lt
    change (C.toRaw).steps ⟨2 * (t + 1), _⟩
      (mvmOracleUnitary ((expandOps ops).get ⟨2 * t + 1, _⟩) M v _) = _
    rw [hget2]
    have hneq0 : ¬ (2 * (t + 1) = 0) := by omega
    have heven : (2 * (t + 1)) % 2 = 0 := by omega
    have hdiv : 2 * (t + 1) / 2 = t + 1 := by omega
    have hsub1 : t + 1 - 1 = t := by omega
    simp only [toRaw, hneq0, heven, ↓reduceDIte, hdiv, hsub1]
    have hgadg_t := hgadg t ht_lt (C.evalPrefix M v t (Nat.le_of_succ_le ht))
    by_cases hlt : t + 1 < ops.length
    · simp only [hlt, ↓reduceDIte]
      change permUnitary (swapAncPerm (ops.get ⟨t + 1, hlt⟩).isMatrix)
        ((conjEquiv toRawEquiv (liftFiber fun a : F =>
          if a = 0 then C.steps ⟨t + 1, Nat.succ_lt_succ ht⟩ else LinearIsometryEquiv.refl ℂ _))
          (permUnitary (swapAncPerm (ops.get ⟨t, ht_lt⟩).isMatrix)
            (mvmOracleUnitary
              (match ops.get ⟨t, ht_lt⟩ with
                | .matFwd => .matInv | .matInv => .matFwd
                | .vecFwd => .vecInv | .vecInv => .vecFwd) M v
              (permUnitary (ctrlCopyPerm (ops.get ⟨t, ht_lt⟩).isMatrix)
                (mvmOracleUnitary (ops.get ⟨t, ht_lt⟩) M v
                  (permUnitary (swapAncPerm (ops.get ⟨t, ht_lt⟩).isMatrix)
                    (embed (C.evalPrefix M v t (Nat.le_of_succ_le ht))))))))) =
        permUnitary (swapAncPerm (ops.get ⟨t + 1, hlt⟩).isMatrix)
          (embed (C.evalPrefix M v (t + 1) ht))
      rw [hgadg_t, hlift ⟨t + 1, Nat.succ_lt_succ ht⟩]
      rfl
    · simp only [hlt, ↓reduceDIte]
      change (conjEquiv toRawEquiv (liftFiber fun a : F =>
          if a = 0 then C.steps ⟨t + 1, Nat.succ_lt_succ ht⟩ else LinearIsometryEquiv.refl ℂ _))
          (permUnitary (swapAncPerm (ops.get ⟨t, ht_lt⟩).isMatrix)
            (mvmOracleUnitary
              (match ops.get ⟨t, ht_lt⟩ with
                | .matFwd => .matInv | .matInv => .matFwd
                | .vecFwd => .vecInv | .vecInv => .vecFwd) M v
              (permUnitary (ctrlCopyPerm (ops.get ⟨t, ht_lt⟩).isMatrix)
                (mvmOracleUnitary (ops.get ⟨t, ht_lt⟩) M v
                  (permUnitary (swapAncPerm (ops.get ⟨t, ht_lt⟩).isMatrix)
                    (embed (C.evalPrefix M v t (Nat.le_of_succ_le ht)))))))) =
        embed (C.evalPrefix M v (t + 1) ht)
      rw [hgadg_t, hlift ⟨t + 1, Nat.succ_lt_succ ht⟩]
      rfl

private theorem rawEvalPrefix_congr {A : QuantumQueryAlg m n F Out}
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) {t₁ t₂ : ℕ} (h : t₁ = t₂)
    (ht₁ : t₁ ≤ A.ops.length) (ht₂ : t₂ ≤ A.ops.length) :
    A.evalPrefix M v t₁ ht₁ = A.evalPrefix M v t₂ ht₂ := by
  subst h; rfl

public theorem toRaw_outputProb [DecidableEq F] [DecidableEq W] [DecidableEq Out]
    {ops : List MvMOracleOp} (C : CtrlCircuit m n F Out W ops)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (y : Out) :
    (C.toRaw).outputProb M v y = C.outputProb M v y := by
  have heval := toRaw_evalPrefix_even C M v ops.length le_rfl
  simp only [lt_irrefl, ↓reduceDIte] at heval
  have heval' : (C.toRaw).eval M v =
      WithLp.toLp 2 fun b =>
        if (toRawEquiv b).1 = 0 then (C.eval M v).ofLp (toRawEquiv b).2 else 0 := by
    have hlen : (C.toRaw).ops.length = 2 * ops.length := expandOps_length ops
    have h1 : (C.toRaw).eval M v =
        (C.toRaw).evalPrefix M v (2 * ops.length) (by rw [hlen]) := by
      rw [QuantumQueryAlg.eval_eq]
      exact rawEvalPrefix_congr (A := C.toRaw) M v hlen le_rfl (by rw [hlen])
    exact h1.trans heval
  rw [QuantumQueryAlg.outputProb_eq_sum]
  change (∑ b : MvMBasis m n F Out (RawWork F W),
      if b.2.2.2.2.1 = y then ‖((C.toRaw).eval M v).ofLp b‖ ^ 2 else 0) = _
  rw [heval', ← Equiv.sum_comp toRawEquiv.symm, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single (0 : F) (fun a _ ha => by simp [ha]) (by simp)]
  simp only [↓reduceIte, outputProb, eval]
  refine Finset.sum_congr rfl fun b _ => rfl

public theorem toRaw_outputPMF [DecidableEq F] [DecidableEq W] [DecidableEq Out]
    {ops : List MvMOracleOp} (C : CtrlCircuit m n F Out W ops)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) :
    (C.toRaw).outputPMF M v = C.outputPMF M v := by
  ext y
  rw [QuantumQueryAlg.outputPMF_apply, outputPMF_apply, toRaw_outputProb]

/-! ### Combinator 1: `nop` -/

/-- No-op controlled-oracle circuit of arbitrary schedule `ops` deterministically
outputting `y₀`. -/
public noncomputable def nop [DecidableEq F] [DecidableEq Out] (hm : 0 < m) (hn : 0 < n)
    (ops : List MvMOracleOp) (y₀ : Out) : CtrlCircuit m n F Out Unit ops where
  init := ket ⟨⟨false, ⟨⟨0, hm⟩, ⟨0, hn⟩⟩, 0⟩, ⟨false, ⟨0, hn⟩, 0⟩, y₀, ()⟩
  norm_init := norm_ket _
  steps _ := LinearIsometryEquiv.refl ℂ _

public theorem nop_outputProb [DecidableEq F] [DecidableEq Out] (hm : 0 < m) (hn : 0 < n)
    (ops : List MvMOracleOp) (y₀ : Out) (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (y : Out) :
    (nop (F := F) hm hn ops y₀).outputProb M v y = if y = y₀ then 1 else 0 := by
  set b₀ : CtrlBasis m n F Out Unit :=
    ⟨⟨false, ⟨⟨0, hm⟩, ⟨0, hn⟩⟩, 0⟩, ⟨false, ⟨0, hn⟩, 0⟩, y₀, ()⟩
  have heval : ∀ t (ht : t ≤ ops.length),
      (nop (F := F) hm hn ops y₀).evalPrefix M v t ht = ket b₀ := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [evalPrefix, ih (Nat.le_of_succ_le ht)]
      change ctrlOracleUnitary (ops.get ⟨t, ht⟩) M v (ket b₀) = ket b₀
      rw [ctrlOracleUnitary, permUnitary_ket]
      congr 1
      cases ops.get ⟨t, ht⟩ <;> simp [ctrlOraclePerm, b₀]
  rw [outputProb, eval, heval ops.length le_rfl]
  rw [Finset.sum_eq_single b₀ (fun b _ hb => by simp [ket_apply, hb]) (by simp)]
  simp only [b₀, ket_apply, ↓reduceIte, norm_one, one_pow]
  by_cases hy : y = y₀
  · subst hy; simp
  · simp [hy, Ne.symm hy]

public theorem nop_outputPMF [DecidableEq F] [DecidableEq Out] (hm : 0 < m) (hn : 0 < n)
    (ops : List MvMOracleOp) (y₀ : Out) (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) :
    (nop (F := F) hm hn ops y₀).outputPMF M v = PMF.pure y₀ := by
  ext y
  rw [outputPMF_apply, nop_outputProb, PMF.pure_apply]
  split_ifs <;> simp

/-! ### Combinator 2: `mapOut` -/

private def mapOutEquiv {m n : ℕ} {F W Out₁ Out₂ : Type} :
    CtrlBasis m n F Out₂ (Out₁ × W) ≃ Out₂ × CtrlBasis m n F Out₁ W where
  toFun := fun ⟨mc, vc, o₂, o₁, w⟩ => ⟨o₂, ⟨mc, vc, o₁, w⟩⟩
  invFun := fun ⟨o₂, ⟨mc, vc, o₁, w⟩⟩ => ⟨mc, vc, o₂, o₁, w⟩
  left_inv := fun ⟨_, _, _, _, _⟩ => rfl
  right_inv := fun ⟨_, ⟨_, _, _, _⟩⟩ => rfl

private def mapOutSwapPerm {m n : ℕ} {F W Out₁ Out₂ : Type} [DecidableEq Out₂]
    (o₂₀ : Out₂) (g : Out₁ → Out₂) : Equiv.Perm (CtrlBasis m n F Out₂ (Out₁ × W)) where
  toFun := fun ⟨mc, vc, o₂, o₁, w⟩ => ⟨mc, vc, Equiv.swap o₂₀ (g o₁) o₂, o₁, w⟩
  invFun := fun ⟨mc, vc, o₂, o₁, w⟩ => ⟨mc, vc, Equiv.swap o₂₀ (g o₁) o₂, o₁, w⟩
  left_inv := fun ⟨_, _, _, _, _⟩ => by simp
  right_inv := fun ⟨_, _, _, _, _⟩ => by simp

/-- Post-process the output register of `C` via any function `g : Out₁ → Out₂`, using zero
additional oracle queries. -/
public noncomputable def mapOut {Out₁ Out₂ : Type} [Fintype Out₁] [Fintype Out₂]
    [DecidableEq Out₂] (o₂₀ : Out₂)
    {ops : List MvMOracleOp} (g : Out₁ → Out₂) (C : CtrlCircuit m n F Out₁ W ops) :
    CtrlCircuit m n F Out₂ (Out₁ × W) ops where
  init := WithLp.toLp 2 fun b =>
    if (mapOutEquiv b).1 = o₂₀ then C.init.ofLp (mapOutEquiv b).2 else 0
  norm_init := by
    have hsq : ‖(WithLp.toLp 2 fun b : CtrlBasis m n F Out₂ (Out₁ × W) =>
        if (mapOutEquiv b).1 = o₂₀ then C.init.ofLp (mapOutEquiv b).2 else 0 :
        CtrlState m n F Out₂ (Out₁ × W))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp mapOutEquiv.symm, Fintype.sum_prod_type]
      simp only [Equiv.apply_symm_apply]
      rw [Finset.sum_eq_single o₂₀ (fun a _ ha => by simp [ha]) (by simp)]
      simp only [↓reduceIte]
      have h := congrArg (fun t => t ^ 2) C.norm_init
      rw [EuclideanSpace.norm_sq_eq, one_pow] at h
      exact h
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  steps t :=
    let lifted := conjEquiv mapOutEquiv (liftFiber fun o₂ : Out₂ =>
      if o₂ = o₂₀ then C.steps t else LinearIsometryEquiv.refl ℂ _)
    if t.val = ops.length then lifted.trans (permUnitary (mapOutSwapPerm o₂₀ g)) else lifted

public theorem mapOut_outputProb {Out₁ Out₂ : Type} [Fintype Out₁] [Fintype Out₂]
    [DecidableEq Out₁] [DecidableEq Out₂] (o₂₀ : Out₂)
    {ops : List MvMOracleOp} (g : Out₁ → Out₂) (C : CtrlCircuit m n F Out₁ W ops)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (y₂ : Out₂) :
    (C.mapOut o₂₀ g).outputProb M v y₂ =
      ∑ y₁ : Out₁, if g y₁ = y₂ then C.outputProb M v y₁ else 0 := by
  let embed : CtrlState m n F Out₁ W → CtrlState m n F Out₂ (Out₁ × W) :=
    fun ψ => WithLp.toLp 2 fun b =>
      if (mapOutEquiv b).1 = o₂₀ then ψ.ofLp (mapOutEquiv b).2 else 0
  have hlift : ∀ (k : Fin (ops.length + 1)) (ψ : CtrlState m n F Out₁ W),
      conjEquiv mapOutEquiv (liftFiber fun o₂ : Out₂ =>
        if o₂ = o₂₀ then C.steps k else LinearIsometryEquiv.refl ℂ _) (embed ψ) =
      embed (C.steps k ψ) :=
    fun k ψ => conjEquiv_liftFiber_embed mapOutEquiv o₂₀ (C.steps k) ψ
  have horacle : ∀ (op : MvMOracleOp) (ψ : CtrlState m n F Out₁ W),
      ctrlOracleUnitary op M v (embed ψ) = embed (ctrlOracleUnitary op M v ψ) := by
    intro op ψ; ext ⟨⟨cm, ij, zm⟩, ⟨cv, k, zv⟩, o₂, o₁, w⟩
    simp only [ctrlOracleUnitary, permUnitary_apply, embed]
    cases op <;> simp [ctrlOraclePerm, mapOutEquiv]
  have hpref : ∀ t (ht : t ≤ ops.length),
      (C.mapOut o₂₀ g).evalPrefix M v t ht =
        if t = ops.length then
          permUnitary (mapOutSwapPerm o₂₀ g) (embed (C.evalPrefix M v t ht))
        else embed (C.evalPrefix M v t ht) := by
    intro t ht
    induction t with
    | zero =>
      rw [evalPrefix]
      dsimp only [mapOut]
      split_ifs
      · change permUnitary (mapOutSwapPerm o₂₀ g)
          ((conjEquiv mapOutEquiv (liftFiber fun o₂ : Out₂ =>
            if o₂ = o₂₀ then C.steps ⟨0, Nat.zero_lt_succ _⟩ else LinearIsometryEquiv.refl ℂ _))
            (embed C.init)) = _
        rw [hlift ⟨0, Nat.zero_lt_succ _⟩ C.init]; rfl
      · change (conjEquiv mapOutEquiv (liftFiber fun o₂ : Out₂ =>
            if o₂ = o₂₀ then C.steps ⟨0, Nat.zero_lt_succ _⟩ else LinearIsometryEquiv.refl ℂ _))
            (embed C.init) = _
        rw [hlift ⟨0, Nat.zero_lt_succ _⟩ C.init]; rfl
    | succ t ih =>
      have hne : t ≠ ops.length := by omega
      have hprev := ih (Nat.le_of_succ_le ht)
      simp only [hne, ↓reduceIte] at hprev
      rw [evalPrefix, hprev, horacle]
      dsimp only [mapOut]
      split_ifs
      · change permUnitary (mapOutSwapPerm o₂₀ g)
          ((conjEquiv mapOutEquiv (liftFiber fun o₂ : Out₂ =>
            if o₂ = o₂₀ then C.steps ⟨t + 1, Nat.succ_lt_succ ht⟩
            else LinearIsometryEquiv.refl ℂ _))
            (embed (ctrlOracleUnitary (ops.get ⟨t, ht⟩) M v
              (C.evalPrefix M v t (Nat.le_of_succ_le ht))))) = _
        rw [hlift ⟨t + 1, Nat.succ_lt_succ ht⟩]; rfl
      · change (conjEquiv mapOutEquiv (liftFiber fun o₂ : Out₂ =>
            if o₂ = o₂₀ then C.steps ⟨t + 1, Nat.succ_lt_succ ht⟩
            else LinearIsometryEquiv.refl ℂ _))
            (embed (ctrlOracleUnitary (ops.get ⟨t, ht⟩) M v
              (C.evalPrefix M v t (Nat.le_of_succ_le ht)))) = _
        rw [hlift ⟨t + 1, Nat.succ_lt_succ ht⟩]; rfl
  have heval := hpref ops.length le_rfl
  simp only [↓reduceIte] at heval
  rw [outputProb, eval, heval, ← Equiv.sum_comp mapOutEquiv.symm, Fintype.sum_prod_type]
  simp only [mapOutEquiv, mapOutSwapPerm, Equiv.coe_fn_symm_mk, permUnitary_apply, embed,
    Equiv.coe_fn_mk]
  rw [Finset.sum_eq_single y₂ (fun o₂ _ ho₂ => by simp [ho₂]) (by simp)]
  simp only [↓reduceIte]
  have hrhs : (∑ y₁ : Out₁, if g y₁ = y₂ then C.outputProb M v y₁ else 0) =
      ∑ b : CtrlBasis m n F Out₁ W,
        if g b.2.2.1 = y₂ then ‖(C.eval M v).ofLp b‖ ^ 2 else 0 := by
    simp_rw [outputProb]
    have hsplit : ∀ y₁ : Out₁,
        (if g y₁ = y₂ then
          ∑ b : CtrlBasis m n F Out₁ W, if b.2.2.1 = y₁ then ‖(C.eval M v).ofLp b‖ ^ 2 else 0
        else 0) =
        ∑ b : CtrlBasis m n F Out₁ W,
          if g y₁ = y₂ ∧ b.2.2.1 = y₁ then ‖(C.eval M v).ofLp b‖ ^ 2 else 0 := by
      intro y₁
      by_cases hg : g y₁ = y₂ <;> simp [hg]
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single b.2.2.1 (fun y₁ _ hy₁ => by simp [hy₁.symm]) (by simp)]
    simp
  rw [hrhs]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hsw : (Equiv.swap o₂₀ (g b.2.2.1) y₂ = o₂₀) ↔ (g b.2.2.1 = y₂) := by
    constructor
    · intro h
      have h' := congrArg (Equiv.swap o₂₀ (g b.2.2.1)) h
      simpa using h'.symm
    · intro h; rw [h, Equiv.swap_apply_right]
  by_cases hgb : g b.2.2.1 = y₂
  · simp only [hgb, Equiv.swap_apply_right, ↓reduceIte]; rfl
  · simp only [hgb, show ¬ (Equiv.swap o₂₀ (g b.2.2.1) y₂ = o₂₀) from fun h => hgb (hsw.mp h),
      ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]

public theorem mapOut_outputPMF {Out₁ Out₂ : Type} [Fintype Out₁] [Fintype Out₂]
    [DecidableEq Out₁] [DecidableEq Out₂] (o₂₀ : Out₂)
    {ops : List MvMOracleOp} (g : Out₁ → Out₂) (C : CtrlCircuit m n F Out₁ W ops)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) :
    (C.mapOut o₂₀ g).outputPMF M v = (C.outputPMF M v).map g := by
  ext y₂
  rw [outputPMF, PMF.ofFintype_apply, mapOut_outputProb, PMF.map_apply, tsum_fintype]
  rw [ENNReal.ofReal_sum_of_nonneg (fun y₁ _ => by split_ifs <;> simp [C.outputProb_nonneg])]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  by_cases h : y₂ = g y₁
  · simp [h, outputPMF]
  · simp [h, Ne.symm h]

/-! ### Combinator 3: `uniformMix` -/

/-- Uniform superposition over a finite nonempty family `f : R → CtrlCircuit m n F Out W ops`. -/
public noncomputable def uniformMix {R : Type} [Fintype R] [Nonempty R]
    {ops : List MvMOracleOp} (f : R → CtrlCircuit m n F Out W ops) :
    CtrlCircuit m n F Out (R × W) ops :=
  let e : CtrlBasis m n F Out (R × W) ≃ R × CtrlBasis m n F Out W :=
    { toFun := fun ⟨mc, vc, out, r, w⟩ => ⟨r, ⟨mc, vc, out, w⟩⟩
      invFun := fun ⟨r, ⟨mc, vc, out, w⟩⟩ => ⟨mc, vc, out, r, w⟩
      left_inv := fun ⟨_, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _, _, _⟩⟩ => rfl }
  { init := WithLp.toLp 2 fun b =>
      (((Real.sqrt (Fintype.card R))⁻¹ : ℝ) : ℂ) * (f (e b).1).init.ofLp (e b).2
    norm_init := by
      have hcard_pos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.mpr Fintype.card_pos
      have hsq : ‖(WithLp.toLp 2 fun b : CtrlBasis m n F Out (R × W) =>
          (((Real.sqrt (Fintype.card R))⁻¹ : ℝ) : ℂ) * (f (e b).1).init.ofLp (e b).2 :
          CtrlState m n F Out (R × W))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
        simp only [Equiv.apply_symm_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          mul_pow, sq_abs, inv_pow, Real.sq_sqrt hcard_pos.le]
        have hinner : ∀ r : R,
            ∑ c : CtrlBasis m n F Out W,
              (Fintype.card R : ℝ)⁻¹ * ‖(f r).init.ofLp c‖ ^ 2 = (Fintype.card R : ℝ)⁻¹ := by
          intro r
          rw [← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, (f r).norm_init, one_pow, mul_one]
        simp_rw [hinner]
        simp [hcard_pos.ne']
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
    steps := fun t => conjEquiv e (liftFiber fun r => (f r).steps t) }

public theorem uniformMix_outputProb [DecidableEq Out] {R : Type} [Fintype R] [Nonempty R]
    {ops : List MvMOracleOp} (f : R → CtrlCircuit m n F Out W ops)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (y : Out) :
    (uniformMix f).outputProb M v y =
      (∑ r : R, (f r).outputProb M v y) / (Fintype.card R : ℝ) := by
  let e : CtrlBasis m n F Out (R × W) ≃ R × CtrlBasis m n F Out W :=
    { toFun := fun ⟨mc, vc, out, r, w⟩ => ⟨r, ⟨mc, vc, out, w⟩⟩
      invFun := fun ⟨r, ⟨mc, vc, out, w⟩⟩ => ⟨mc, vc, out, r, w⟩
      left_inv := fun ⟨_, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _, _, _⟩⟩ => rfl }
  let cscale : ℂ := (((Real.sqrt (Fintype.card R))⁻¹ : ℝ) : ℂ)
  have hpref : ∀ t (ht : t ≤ ops.length),
      (uniformMix f).evalPrefix M v t ht =
        WithLp.toLp 2 fun b => cscale * ((f (e b).1).evalPrefix M v t ht).ofLp (e b).2 := by
    intro t ht
    induction t with
    | zero =>
      rw [evalPrefix]
      exact conjEquiv_liftFiber_prod e (fun r => (f r).steps ⟨0, Nat.zero_lt_succ _⟩)
        (fun _ => cscale) (fun r => (f r).init)
    | succ t ih =>
      rw [evalPrefix, ih (Nat.le_of_succ_le ht)]
      have hor : ctrlOracleUnitary (ops.get ⟨t, ht⟩) M v
          (WithLp.toLp 2 fun b =>
            cscale * ((f (e b).1).evalPrefix M v t (Nat.le_of_succ_le ht)).ofLp (e b).2) =
          WithLp.toLp 2 fun b =>
            cscale * (ctrlOracleUnitary (ops.get ⟨t, ht⟩) M v
              ((f (e b).1).evalPrefix M v t (Nat.le_of_succ_le ht))).ofLp (e b).2 := by
        ext ⟨⟨cm, ij, zm⟩, ⟨cv, k, zv⟩, out, r, w⟩
        simp only [ctrlOracleUnitary, permUnitary_apply]
        cases ops.get ⟨t, ht⟩ <;> cases cm <;> cases cv <;> simp [ctrlOraclePerm, e]
      rw [hor]
      exact conjEquiv_liftFiber_prod e (fun r => (f r).steps ⟨t + 1, Nat.succ_lt_succ ht⟩)
        (fun _ => cscale) (fun r => ctrlOracleUnitary (ops.get ⟨t, ht⟩) M v
          ((f r).evalPrefix M v t (Nat.le_of_succ_le ht)))
  have hcard_pos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.mpr Fintype.card_pos
  rw [outputProb, eval, hpref ops.length le_rfl, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  simp only [cscale, Equiv.apply_symm_apply, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt hcard_pos.le]
  rw [div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [outputProb, eval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [e, Equiv.coe_fn_symm_mk]
  split_ifs <;> simp

public theorem uniformMix_outputPMF [DecidableEq Out] {R : Type} [Fintype R] [Nonempty R]
    {ops : List MvMOracleOp} (f : R → CtrlCircuit m n F Out W ops)
    (M : Matrix (Fin m) (Fin n) F) (v : Fin n → F) :
    (uniformMix f).outputPMF M v =
      (Cslib.Probability.PMF.uniformOfFintype R).bind (fun r => (f r).outputPMF M v) := by
  ext y
  rw [outputPMF, PMF.ofFintype_apply, uniformMix_outputProb, PMF.bind_apply, tsum_fintype]
  have hcard_pos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_eq_inv_mul, Finset.mul_sum,
    ENNReal.ofReal_sum_of_nonneg (fun r _ => mul_nonneg (inv_nonneg.mpr hcard_pos.le)
      ((f r).outputProb_nonneg M v y))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Cslib.Probability.PMF.uniformOfFintype_apply, outputPMF, PMF.ofFintype_apply,
    ENNReal.ofReal_mul (inv_nonneg.mpr hcard_pos.le), ENNReal.ofReal_inv_of_pos hcard_pos,
    ENNReal.ofReal_natCast]

end CtrlCircuit

end Papers.arxiv_2510_15721
