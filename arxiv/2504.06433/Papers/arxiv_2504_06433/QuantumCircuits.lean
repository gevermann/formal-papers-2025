module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Padé, Stephen Fenner, Daniel Grier,
   Thomas Thierauf, "Tight bounds on depth-2 QAC-circuits computing parity", arXiv:2504.06433
   (v1), https://arxiv.org/abs/2504.06433. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_06433.QubitRegisters
public import Papers.arxiv_2504_06433.CircuitLayers

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Basic

/-!
# Depth-d Quantum QAC Circuits and Parity Computation

Formalizes depth-$d$ controlled-phase and $\mathrm{QAC}$ circuits (`QACCircuit`,
`CPhaseQACCircuit`, `qacEval`, `cPhaseQacEval`, `qacEval_initPrefix`, `IsPassThrough`), initial
circuit state preparation (`circuitInitState`, `appendAncillaZeros`), computation predicates
(`CleanlySimulates`, `CPhaseAlphaComputes`, `AlphaComputes`, `Computes`, `WeaklyComputes`),
pure-parity linearity (`alphaComputes_parityBool_pureParity`), and the explicit 4-qubit depth-2
$\mathrm{QAC}$-circuit witness computing 3-input parity
(`exists_depth_two_qac_computes_parity_three`).

## Source correspondence

- `main.tex` (`arXiv:2504.06433v1`): Section 2.2, Section 5
  (`alphaComputes_parityBool_pureParity`), and Section 6 (`IsSemiclassical`, `IsPassThrough`,
  `exists_depth_two_qac_computes_parity_three`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2504_06433

section LayersAndCircuits

/-- A depth-$d$ $\mathrm{QAC}$-circuit on $r$ qubits, consisting of $d + 1$ single-qubit layers
interleaved with $d$ C-SIGN layers. -/
@[ext] structure QACCircuit (d r : ℕ) where
  /-- The $d + 1$ single-qubit unitary gate layers indexed from $0$ to $d$. -/
  singleLayers : Fin (d + 1) → SingleQubitLayer r
  /-- The $d$ multi-qubit $\mathrm{CZ}$ layers interleaved between the single-qubit layers. -/
  czLayers : Fin d → CZLayer r

/-- A depth-$d$ controlled-phase circuit on $r$ qubits. -/
@[ext] structure CPhaseQACCircuit (d r : ℕ) where
  /-- The $d + 1$ single-qubit unitary gate layers indexed from $0$ to $d$. -/
  singleLayers : Fin (d + 1) → SingleQubitLayer r
  /-- The $d$ controlled-phase layers interleaved between the single-qubit layers. -/
  cPhaseLayers : Fin d → CPhaseLayer r
/-- Coercion of a `QACCircuit` to a `CPhaseQACCircuit`. -/
def QACCircuit.toCPhaseQACCircuit {d r : ℕ} (C : QACCircuit d r) : CPhaseQACCircuit d r where
  singleLayers := C.singleLayers; cPhaseLayers := fun i ↦ (C.czLayers i).toCPhaseLayer
@[simp, grind =] lemma QACCircuit.toCPhaseQACCircuit_singleLayers {d r : ℕ} (C : QACCircuit d r)
    (i : Fin (d + 1)) : C.toCPhaseQACCircuit.singleLayers i = C.singleLayers i := rfl
@[simp, grind =] lemma QACCircuit.toCPhaseQACCircuit_cPhaseLayers {d r : ℕ} (C : QACCircuit d r)
    (i : Fin d) : C.toCPhaseQACCircuit.cPhaseLayers i = (C.czLayers i).toCPhaseLayer := rfl

/-- Drop the initial single-qubit and controlled-phase layers of a depth-$(d + 1)$
`CPhaseQACCircuit`. -/
def CPhaseQACCircuit.tail {d r : ℕ} (C : CPhaseQACCircuit (d + 1) r) : CPhaseQACCircuit d r where
  singleLayers := fun i ↦ C.singleLayers i.succ; cPhaseLayers := fun i ↦ C.cPhaseLayers i.succ
@[simp, grind =] lemma CPhaseQACCircuit.tail_singleLayers {d r : ℕ}
    (C : CPhaseQACCircuit (d + 1) r) (i : Fin (d + 1)) :
    C.tail.singleLayers i = C.singleLayers i.succ := rfl
@[simp, grind =] lemma CPhaseQACCircuit.tail_cPhaseLayers {d r : ℕ}
    (C : CPhaseQACCircuit (d + 1) r) (i : Fin d) :
    C.tail.cPhaseLayers i = C.cPhaseLayers i.succ := rfl
/-- Retain the depth-$d$ prefix of a depth-$(d + 1)$ `CPhaseQACCircuit`. -/
def CPhaseQACCircuit.initPrefix {d r : ℕ} (C : CPhaseQACCircuit (d + 1) r) :
    CPhaseQACCircuit d r where
  singleLayers := fun i ↦ C.singleLayers i.castSucc
  cPhaseLayers := fun i ↦ C.cPhaseLayers i.castSucc
@[simp, grind =] lemma CPhaseQACCircuit.initPrefix_singleLayers {d r : ℕ}
    (C : CPhaseQACCircuit (d + 1) r) (i : Fin (d + 1)) :
    C.initPrefix.singleLayers i = C.singleLayers i.castSucc := rfl
@[simp, grind =] lemma CPhaseQACCircuit.initPrefix_cPhaseLayers {d r : ℕ}
    (C : CPhaseQACCircuit (d + 1) r) (i : Fin d) :
    C.initPrefix.cPhaseLayers i = C.cPhaseLayers i.castSucc := rfl
/-- Drop the initial single-qubit and C-SIGN layers of a depth-$(d + 1)$ `QACCircuit`. -/
def QACCircuit.tail {d r : ℕ} (C : QACCircuit (d + 1) r) : QACCircuit d r where
  singleLayers := fun i ↦ C.singleLayers i.succ; czLayers := fun i ↦ C.czLayers i.succ
@[simp, grind =] lemma QACCircuit.tail_singleLayers {d r : ℕ} (C : QACCircuit (d + 1) r)
    (i : Fin (d + 1)) : C.tail.singleLayers i = C.singleLayers i.succ := rfl
@[simp, grind =] lemma QACCircuit.tail_czLayers {d r : ℕ} (C : QACCircuit (d + 1) r)
    (i : Fin d) : C.tail.czLayers i = C.czLayers i.succ := rfl
/-- Retain the depth-$d$ prefix of a depth-$(d + 1)$ `QACCircuit`. -/
def QACCircuit.initPrefix {d r : ℕ} (C : QACCircuit (d + 1) r) : QACCircuit d r where
  singleLayers := fun i ↦ C.singleLayers i.castSucc; czLayers := fun i ↦ C.czLayers i.castSucc
@[simp, grind =] lemma QACCircuit.initPrefix_singleLayers {d r : ℕ} (C : QACCircuit (d + 1) r)
    (i : Fin (d + 1)) : C.initPrefix.singleLayers i = C.singleLayers i.castSucc := rfl
@[simp, grind =] lemma QACCircuit.initPrefix_czLayers {d r : ℕ} (C : QACCircuit (d + 1) r)
    (i : Fin d) : C.initPrefix.czLayers i = C.czLayers i.castSucc := rfl
/-- Unitary operator evaluated by a `CPhaseQACCircuit`. -/
def CPhaseQACCircuit.cPhaseQacEval : {d r : ℕ} → CPhaseQACCircuit d r →
      QuantumInformation.QubitSpace r →ₗ[ℂ] QuantumInformation.QubitSpace r
  | 0, _, C => singleQubitLayerOp (C.singleLayers 0)
  | _ + 1, _, C =>
      C.tail.cPhaseQacEval ∘ₗ (C.cPhaseLayers 0).op ∘ₗ singleQubitLayerOp (C.singleLayers 0)
/-- Unitary operator evaluated by a `QACCircuit`. -/
def QACCircuit.qacEval {d r : ℕ} (C : QACCircuit d r) :
    QuantumInformation.QubitSpace r →ₗ[ℂ] QuantumInformation.QubitSpace r :=
  C.toCPhaseQACCircuit.cPhaseQacEval
@[simp] lemma QACCircuit.qacEval_zero {r : ℕ} (C : QACCircuit 0 r) :
    C.qacEval = singleQubitLayerOp (C.singleLayers 0) := rfl
lemma QACCircuit.qacEval_succ {d r : ℕ} (C : QACCircuit (d + 1) r) :
    C.qacEval = C.tail.qacEval ∘ₗ (C.czLayers 0).op ∘ₗ singleQubitLayerOp (C.singleLayers 0) := rfl
lemma QACCircuit.qacEval_one {r : ℕ} (C : QACCircuit 1 r) : C.qacEval =
      singleQubitLayerOp (C.singleLayers 1) ∘ₗ (C.czLayers 0).op ∘ₗ
        singleQubitLayerOp (C.singleLayers 0) := rfl
lemma QACCircuit.qacEval_two {r : ℕ} (C : QACCircuit 2 r) : C.qacEval =
      singleQubitLayerOp (C.singleLayers 2) ∘ₗ (C.czLayers 1).op ∘ₗ
        singleQubitLayerOp (C.singleLayers 1) ∘ₗ (C.czLayers 0).op ∘ₗ
        singleQubitLayerOp (C.singleLayers 0) := rfl
/-- Every `CPhaseQACCircuit` preserves the $\ell^2$ norm. -/
@[simp] lemma CPhaseQACCircuit.norm_cPhaseQacEval :
    ∀ {d r : ℕ} (C : CPhaseQACCircuit d r) (ψ : QuantumInformation.QubitSpace r),
      ‖C.cPhaseQacEval ψ‖ = ‖ψ‖
  | 0, _, C, ψ => norm_singleQubitLayerOp (C.singleLayers 0) ψ
  | _ + 1, _, C, ψ => by
      rw [CPhaseQACCircuit.cPhaseQacEval, LinearMap.comp_apply, LinearMap.comp_apply,
        CPhaseQACCircuit.norm_cPhaseQacEval C.tail, norm_cPhaseLayer_op (C.cPhaseLayers 0),
        norm_singleQubitLayerOp]
/-- Every `QACCircuit` preserves the $\ell^2$ norm. -/
@[simp] lemma QACCircuit.norm_qacEval {d r : ℕ} (C : QACCircuit d r)
    (ψ : QuantumInformation.QubitSpace r) :
    ‖C.qacEval ψ‖ = ‖ψ‖ := C.toCPhaseQACCircuit.norm_cPhaseQacEval ψ
private lemma CPhaseQACCircuit.cPhaseQacEval_initPrefix :
    ∀ {d r : ℕ} (C : CPhaseQACCircuit (d + 1) r), C.cPhaseQacEval =
        singleQubitLayerOp (C.singleLayers ⟨d + 1, Nat.lt_succ_self (d + 1)⟩) ∘ₗ
          (C.cPhaseLayers ⟨d, Nat.lt_succ_self d⟩).op ∘ₗ C.initPrefix.cPhaseQacEval
  | 0, _, _ => rfl
  | d + 1, _, C => by
      rw [CPhaseQACCircuit.cPhaseQacEval, CPhaseQACCircuit.cPhaseQacEval_initPrefix C.tail]
      have htail_prefix : C.tail.initPrefix = C.initPrefix.tail := rfl
      rw [htail_prefix]; simp only [LinearMap.comp_assoc]; rfl

/-- Split evaluation of a depth-$(d + 1)$ `QACCircuit` into its depth-$d$ prefix, layer $d + 1$, and
final single-qubit layer $d + 3/2$. -/
theorem QACCircuit.qacEval_initPrefix {d r : ℕ} (C : QACCircuit (d + 1) r) : C.qacEval =
      singleQubitLayerOp (C.singleLayers ⟨d + 1, Nat.lt_succ_self (d + 1)⟩) ∘ₗ
        (C.czLayers ⟨d, Nat.lt_succ_self d⟩).op ∘ₗ C.initPrefix.qacEval :=
  C.toCPhaseQACCircuit.cPhaseQacEval_initPrefix

/-- Target qubit $0$ of a depth-$(d + 1)$ $\mathrm{QAC}$-circuit is *pass-through* if its gate in
the final single-qubit layer $d + 3/2$ is semiclassical. -/
def QACCircuit.IsPassThrough {d r : ℕ} [NeZero r] (C : QACCircuit (d + 1) r) : Prop :=
  IsSemiclassical (C.singleLayers ⟨d + 1, Nat.lt_succ_self _⟩ 0)
export CPhaseQACCircuit (cPhaseQacEval)
export QACCircuit (qacEval qacEval_zero qacEval_succ qacEval_one qacEval_two norm_qacEval
  qacEval_initPrefix IsPassThrough)
end LayersAndCircuits

/-! ### Section 5: Simulation, Computation, Pure-Parity Linearity, and 3-Qubit Witness -/

section ComputationAndWitness
/-- Classical Boolean parity function $\oplus_n : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to
\mathrm{Bool}$. -/
def parityBool {n : ℕ} (x : Fin n → Bool) : Bool := bitParity x
@[simp] lemma parityBool_def {n : ℕ} (x : Fin n → Bool) : parityBool x = bitParity x := rfl
/-- Initial circuit state $|t\rangle \otimes |\psi_{\mathrm{in}}\rangle \otimes |\alpha\rangle \in
\mathrm{QubitSpace}(1 + n + m)$ with target bit $t$, $n$-qubit input state $\psi_{\mathrm{in}}$, and
$m$-qubit ancilla state $\alpha$. -/
def circuitInitState {n m : ℕ} (t : Bool) (ψIn : QuantumInformation.QubitSpace n)
    (α : QuantumInformation.QubitSpace m) : QuantumInformation.QubitSpace (1 + n + m) :=
  WithLp.toLp 2 fun z ↦ (if z 0 = t then (1 : ℂ) else 0) *
      ψIn.ofLp (fun i : Fin n ↦ z ⟨1 + i.1, by omega⟩) *
      α.ofLp (fun j : Fin m ↦ z ⟨1 + n + j.1, by omega⟩)
/-- Coordinate evaluation of `circuitInitState`. -/
@[simp, grind =] lemma circuitInitState_apply {n m : ℕ} (t : Bool)
    (ψIn : QuantumInformation.QubitSpace n) (α : QuantumInformation.QubitSpace m)
    (z : Fin (1 + n + m) → Bool) :
    (circuitInitState t ψIn α).ofLp z = (if z 0 = t then (1 : ℂ) else 0) *
        ψIn.ofLp (fun i : Fin n ↦ z ⟨1 + i.1, by omega⟩) *
        α.ofLp (fun j : Fin m ↦ z ⟨1 + n + j.1, by omega⟩) := rfl
lemma circuitInitState_add_left {n m : ℕ} (t : Bool)
    (ψ₁ ψ₂ : QuantumInformation.QubitSpace n) (α : QuantumInformation.QubitSpace m) :
    circuitInitState t (ψ₁ + ψ₂) α = circuitInitState t ψ₁ α + circuitInitState t ψ₂ α := by
  ext z; simp [mul_add, add_mul]
lemma circuitInitState_smul_left {n m : ℕ} (t : Bool) (c : ℂ)
    (ψIn : QuantumInformation.QubitSpace n) (α : QuantumInformation.QubitSpace m) :
    circuitInitState t (c • ψIn) α = c • circuitInitState t ψIn α := by
  ext z
  simp only [circuitInitState_apply, PiLp.smul_apply, smul_eq_mul]
  ring
lemma circuitInitState_add_right {n m : ℕ} (t : Bool)
    (ψIn : QuantumInformation.QubitSpace n) (α₁ α₂ : QuantumInformation.QubitSpace m) :
    circuitInitState t ψIn (α₁ + α₂) = circuitInitState t ψIn α₁ + circuitInitState t ψIn α₂ := by
  ext z; simp [mul_add]
lemma circuitInitState_smul_right {n m : ℕ} (t : Bool) (c : ℂ)
    (ψIn : QuantumInformation.QubitSpace n) (α : QuantumInformation.QubitSpace m) :
    circuitInitState t ψIn (c • α) = c • circuitInitState t ψIn α := by
  ext z
  simp only [circuitInitState_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- `circuitInitState` bundled as a $\mathbb{C}$-linear map in the input state $\psi_{\mathrm{in}}$.
-/
def circuitInitStateLinearLeft {n m : ℕ} (t : Bool) (α : QuantumInformation.QubitSpace m) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace (1 + n + m) where
  toFun ψIn := circuitInitState t ψIn α
  map_add' ψ₁ ψ₂ := circuitInitState_add_left t ψ₁ ψ₂ α
  map_smul' c ψIn := circuitInitState_smul_left t c ψIn α
@[simp, grind =] lemma circuitInitStateLinearLeft_apply {n m : ℕ} (t : Bool)
    (α : QuantumInformation.QubitSpace m) (ψIn : QuantumInformation.QubitSpace n) :
    circuitInitStateLinearLeft t α ψIn = circuitInitState t ψIn α := rfl
/-- `circuitInitState` bundled as a $\mathbb{C}$-linear map in the ancilla state $\alpha$. -/
def circuitInitStateLinearRight {n m : ℕ} (t : Bool) (ψIn : QuantumInformation.QubitSpace n) :
    QuantumInformation.QubitSpace m →ₗ[ℂ] QuantumInformation.QubitSpace (1 + n + m) where
  toFun α := circuitInitState t ψIn α
  map_add' α₁ α₂ := circuitInitState_add_right t ψIn α₁ α₂
  map_smul' c α := circuitInitState_smul_right t c ψIn α
@[simp, grind =] lemma circuitInitStateLinearRight_apply {n m : ℕ} (t : Bool)
    (ψIn : QuantumInformation.QubitSpace n) (α : QuantumInformation.QubitSpace m) :
    circuitInitStateLinearRight t ψIn α = circuitInitState t ψIn α := rfl

/-- Action of `circuitInitState` on computational basis kets $|t\rangle \otimes |x\rangle \otimes
|a\rangle = |t \circ x \circ a\rangle$. -/
lemma circuitInitState_ket {n m : ℕ} (t : Bool) (x : Fin n → Bool) (a : Fin m → Bool) :
    circuitInitState t (QuantumInformation.ket x) (QuantumInformation.ket a) =
      QuantumInformation.ket (Fin.append (Fin.append (fun _ : Fin 1 ↦ t) x) a) := by
  let w : Fin (1 + n + m) → Bool := Fin.append (Fin.append (fun _ : Fin 1 ↦ t) x) a
  have hw0 : w ⟨0, by omega⟩ = t := by
    rw [show (⟨0, by omega⟩ : Fin (1 + n + m)) =
      Fin.castAdd m (Fin.castAdd n (0 : Fin 1)) from Fin.ext rfl]; simp [w, Fin.append_left]
  have hwx : (fun i : Fin n ↦ w ⟨1 + i.1, by omega⟩) = x := by
    ext i; rw [show (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) =
      Fin.castAdd m (Fin.natAdd 1 i) from Fin.ext rfl]; simp [w, Fin.append_left, Fin.append_right]
  have hwa : (fun j : Fin m ↦ w ⟨1 + n + j.1, by omega⟩) = a := by
    ext j; rw [show (⟨1 + n + j.1, by omega⟩ : Fin (1 + n + m)) =
      Fin.natAdd (1 + n) j from Fin.ext rfl]; simp [w, Fin.append_right]
  ext z; rw [circuitInitState_apply, QuantumInformation.ket_apply, QuantumInformation.ket_apply]
  have hiff : z = w ↔ z ⟨0, by omega⟩ = t ∧ (fun i : Fin n ↦ z ⟨1 + i.1, by omega⟩) = x ∧
      (fun j : Fin m ↦ z ⟨1 + n + j.1, by omega⟩) = a :=
    ⟨by rintro rfl; exact ⟨hw0, hwx, hwa⟩, by
      rintro ⟨h0, hx, ha⟩; ext k; by_cases hk0 : k.1 = 0
      · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0, h0, hw0]
      · by_cases hkn : k.1 < 1 + n
        · rw [show k = ⟨1 + (k.1 - 1), by omega⟩ from Fin.ext (by dsimp; omega),
            congrFun hx ⟨k.1 - 1, by omega⟩, congrFun hwx ⟨k.1 - 1, by omega⟩]
        · rw [show k = ⟨1 + n + (k.1 - (1 + n)), by omega⟩ from Fin.ext (by dsimp; omega),
            congrFun ha ⟨k.1 - (1 + n), by omega⟩, congrFun hwa ⟨k.1 - (1 + n), by omega⟩]⟩
  by_cases hzw : z = w
  · subst hzw; have hw0' : w 0 = t := hw0; simp [hw0', hwx, hwa]; rfl
  · have hn : ¬ (z 0 = t ∧ (fun i : Fin n ↦ z ⟨1 + i.1, by omega⟩) = x ∧
        (fun j : Fin m ↦ z ⟨1 + n + j.1, by omega⟩) = a) :=
      fun ⟨h0, hx, ha⟩ ↦ hzw (hiff.mpr ⟨h0, hx, ha⟩)
    rw [QuantumInformation.ket_apply]; split_ifs with h0 hx ha <;> simp_all

/-- Tensor product $|\psi\rangle \otimes |0^m\rangle \in \mathrm{QubitSpace}(n + m)$ of an $n$-qubit
state $\psi$ with $m$ zero ancilla qubits. -/
def appendAncillaZeros {n m : ℕ} (ψ : QuantumInformation.QubitSpace n) :
    QuantumInformation.QubitSpace (n + m) :=
  WithLp.toLp 2 fun z ↦ if ∀ j : Fin m, z (Fin.natAdd n j) = false then
      ψ.ofLp (fun i : Fin n ↦ z (Fin.castAdd m i))
    else 0
@[simp, grind =] lemma appendAncillaZeros_apply {n m : ℕ}
    (ψ : QuantumInformation.QubitSpace n) (z : Fin (n + m) → Bool) :
    (appendAncillaZeros ψ).ofLp z =
      if ∀ j : Fin m, z (Fin.natAdd n j) = false then
        ψ.ofLp (fun i : Fin n ↦ z (Fin.castAdd m i))
      else 0 := rfl
@[simp] lemma appendAncillaZeros_add {n m : ℕ} (u v : QuantumInformation.QubitSpace n) :
    appendAncillaZeros (m := m) (u + v) = appendAncillaZeros u + appendAncillaZeros v := by
  ext z; simp only [PiLp.add_apply, appendAncillaZeros_apply]; split_ifs <;> simp
@[simp] lemma appendAncillaZeros_smul {n m : ℕ} (c : ℂ) (u : QuantumInformation.QubitSpace n) :
    appendAncillaZeros (m := m) (c • u) = c • appendAncillaZeros u := by
  ext z; simp only [PiLp.smul_apply, smul_eq_mul, appendAncillaZeros_apply]; split_ifs <;> simp
lemma appendAncillaZeros_ket {n m : ℕ} (x : Fin n → Bool) :
    appendAncillaZeros (m := m) (QuantumInformation.ket x) =
      QuantumInformation.ket (Fin.append x (fun _ : Fin m ↦ false)) := by
  ext z; rw [appendAncillaZeros_apply, QuantumInformation.ket_apply, QuantumInformation.ket_apply]
  have hiff : ((∀ j : Fin m, z (Fin.natAdd n j) = false) ∧
      (fun i : Fin n ↦ z (Fin.castAdd m i)) = x) ↔
      z = Fin.append x (fun _ : Fin m ↦ false) := by
    constructor
    · rintro ⟨ha, hx⟩; ext p
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) p
      · simp [Fin.append_left, ← congrFun hx i]
      · simp [Fin.append_right, ha j]
    · rintro rfl
      exact ⟨fun j ↦ by simp [Fin.append_right], funext fun i ↦ by simp [Fin.append_left]⟩
  by_cases h1 : ∀ j : Fin m, z (Fin.natAdd n j) = false <;>
    by_cases h2 : (fun i : Fin n ↦ z (Fin.castAdd m i)) = x
  · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (hiff.mp ⟨h1, h2⟩)]
  · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h ↦ h2 (hiff.mpr h).2)]
  · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 (hiff.mpr h).1)]
  · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 (hiff.mpr h).1)]

/-- A $\mathrm{QAC}$-circuit $C$ on $n + m$ qubits *cleanly simulates* an $n$-qubit linear operator
$G$ if $C(|x\rangle \otimes |0^m\rangle) = (G|x\rangle) \otimes |0^m\rangle$ for all $x \in
\mathrm{Bool}^n$. -/
def CleanlySimulates {d n m : ℕ} (C : QACCircuit d (n + m))
    (G : QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n) : Prop :=
  ∀ x : Fin n → Bool, C.qacEval (QuantumInformation.ket (Fin.append x (fun _ : Fin m ↦ false))) =
      appendAncillaZeros (G (QuantumInformation.ket x))

/-- A controlled-phase circuit $C$ on $1 + n + m$ qubits $|\alpha\rangle$-computes $f$ if
$\|\alpha\| = 1$ and for every $x \in \mathrm{Bool}^n$, the output on $|0\rangle \otimes |x\rangle
\otimes |\alpha\rangle$ separates as $|f(x)\rangle_{\{0\}} \otimes |\varphi_x\rangle$. -/
def CPhaseAlphaComputes {d n m : ℕ} (C : CPhaseQACCircuit d (1 + n + m))
    (f : (Fin n → Bool) → Bool) (α : QuantumInformation.QubitSpace m) : Prop :=
  QuantumInformation.IsNormalizedState α ∧
  ∀ x : Fin n → Bool, ∃ φ : SubQubitSpace (Finset.univ.erase (0 : Fin (1 + n + m))),
      C.cPhaseQacEval (circuitInitState false (QuantumInformation.ket x) α) = ketTensorUniv
          (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase 0 Finset.univ))
          (Finset.insert_erase (Finset.mem_univ 0))
          (subKet {0} (fun _ ↦ f x))
          φ
/-- A controlled-phase circuit $C$ *computes* $f$ if it $|0^m\rangle$-computes $f$. -/
def CPhaseComputes {d n m : ℕ} (C : CPhaseQACCircuit d (1 + n + m))
    (f : (Fin n → Bool) → Bool) : Prop :=
  CPhaseAlphaComputes C f (QuantumInformation.ket (fun _ : Fin m ↦ false))

/-- A controlled-phase circuit $C$ *weakly computes* $f$ if there exists an $m$-qubit state
$|\alpha\rangle$ such that $C$ $|\alpha\rangle$-computes $f$. -/
def CPhaseWeaklyComputes {d n m : ℕ} (C : CPhaseQACCircuit d (1 + n + m))
    (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ α : QuantumInformation.QubitSpace m, CPhaseAlphaComputes C f α
/-- A $\mathrm{QAC}$-circuit $C$ $|\alpha\rangle$-computes $f$. -/
def AlphaComputes {d n m : ℕ} (C : QACCircuit d (1 + n + m))
    (f : (Fin n → Bool) → Bool) (α : QuantumInformation.QubitSpace m) : Prop :=
  CPhaseAlphaComputes C.toCPhaseQACCircuit f α
/-- A $\mathrm{QAC}$-circuit $C$ computes $f$ if $C$ $|0^m\rangle$-computes $f$. -/
def Computes {d n m : ℕ} (C : QACCircuit d (1 + n + m)) (f : (Fin n → Bool) → Bool) : Prop :=
  AlphaComputes C f (QuantumInformation.ket (fun _ : Fin m ↦ false))

/-- A $\mathrm{QAC}$-circuit $C$ weakly computes $f$ if there exists $|\alpha\rangle$ such that $C$
$|\alpha\rangle$-computes $f$. -/
def WeaklyComputes {d n m : ℕ} (C : QACCircuit d (1 + n + m)) (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ α : QuantumInformation.QubitSpace m, AlphaComputes C f α
lemma computes_implies_weaklyComputes {d n m : ℕ} {C : QACCircuit d (1 + n + m)}
    {f : (Fin n → Bool) → Bool} (h : Computes C f) : WeaklyComputes C f :=
  ⟨QuantumInformation.ket (fun _ : Fin m ↦ false), h⟩

/-- **Pure-Parity Linearity**: if a $\mathrm{QAC}$-circuit $C$ $|\alpha\rangle$-computes
`parityBool` and $\psi_{\mathrm{in}} \in \mathcal{P}_b$ has pure parity $b$, then $C(|0\rangle
\otimes \psi_{\mathrm{in}} \otimes |\alpha\rangle)$ separates across $\{\{0\}, \overline{\{0\}}\}$
with target qubit state $|b\rangle_{\{0\}}$. -/
theorem alphaComputes_parityBool_pureParity {d n m : ℕ}
    {C : QACCircuit d (1 + n + m)} {α : QuantumInformation.QubitSpace m}
    (hC : AlphaComputes C parityBool α) {b : Bool}
    {ψIn : QuantumInformation.QubitSpace n} (hψ : ψIn ∈ paritySubspace n b) :
    ∃ φ : SubQubitSpace (Finset.univ.erase (0 : Fin (1 + n + m))),
      C.qacEval (circuitInitState false ψIn α) = ketTensorUniv
          (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase 0 Finset.univ))
          (Finset.insert_erase (Finset.mem_univ 0)) (subKet {0} (fun _ ↦ b)) φ := by
  classical
  let A₀ : Finset (Fin (1 + n + m)) := {0}; let B₀ : Finset (Fin (1 + n + m)) := Finset.univ.erase 0
  have hdisj : Disjoint A₀ B₀ := Finset.disjoint_singleton_left.mpr (Finset.notMem_erase 0 _)
  have hcov : A₀ ∪ B₀ = Finset.univ := Finset.insert_erase (Finset.mem_univ 0)
  choose φx hφx using hC.2
  have hexp : ψIn = ∑ x : Fin n → Bool, ψIn.ofLp x • QuantumInformation.ket x := by ext y; simp
  let T : QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace (1 + n + m) :=
    C.qacEval ∘ₗ circuitInitStateLinearLeft false α
  have hTeq : C.qacEval (circuitInitState false ψIn α) = T ψIn := rfl
  simp_rw [hTeq]; rw [hexp, map_sum]; simp only [map_smul]
  refine ⟨∑ x : Fin n → Bool, if bitParity x = b then ψIn.ofLp x • φx x else 0, ?_⟩
  rw [map_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_; by_cases hx : bitParity x = b
  · simp only [hx, ↓reduceIte, map_smul]
    have hTx : T (QuantumInformation.ket x) =
        ketTensorUniv hdisj hcov (subKet A₀ (fun _ ↦ b)) (φx x) := by
      simpa [T, circuitInitStateLinearLeft, QACCircuit.qacEval, parityBool, hx] using hφx x
    rw [hTx]
  · simp [hx, (mem_paritySubspace_iff n b ψIn).mp hψ x hx]

/-- **3-Qubit Parity Tightness Witness**: there exists a $4$-qubit depth-$2$ $\mathrm{QAC}$-circuit
(with $0$ ancilla qubits) that computes `parityBool` on $3$ input bits. -/
theorem exists_depth_two_qac_computes_parity_three :
    ∃ C : QACCircuit 2 (1 + 3 + 0), Computes C parityBool := by
  let Hg := SingleQubitGate.gateHadamard; let Ig := SingleQubitGate.gateId
  let L0 : SingleQubitLayer 4 := fun j ↦ if j = 0 then Hg else if j = 2 then Hg else Ig
  let L1 : SingleQubitLayer 4 := fun j ↦ if j = 2 then Hg else Ig
  let L2 : SingleQubitLayer 4 := fun j ↦ if j = 0 then Hg else Ig
  let cz0 : CZLayer 4 :=
    { gates := {{0, 1}, {2, 3}}
      disjoint := fun S hS T hT hne ↦ by
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hS hT
        rcases hS with rfl | rfl <;> rcases hT with rfl | rfl <;>
          first | exact absurd rfl hne | decide
      nonempty := by decide }
  let cz1 : CZLayer 4 := { gates := {{0, 2}}, disjoint := by simp, nonempty := by decide }
  let C : QACCircuit 2 (1 + 3 + 0) :=
    { singleLayers := fun i ↦ match i with | 0 => L0 | 1 => L1 | 2 => L2
      czLayers := fun i ↦ match i with | 0 => cz0 | 1 => cz1 }
  refine ⟨C, QuantumInformation.isNormalizedState_ket _, fun x ↦ ?_⟩
  let H : Fin 4 → (QuantumInformation.QubitSpace 4 →ₗ[ℂ] QuantumInformation.QubitSpace 4) :=
    fun q ↦ singleQubitOp q Hg
  have hH_sq : ∀ q, H q ∘ₗ H q = LinearMap.id := fun q ↦ by simp [H, singleQubitOp_comp, Hg]
  have huniv4 : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  have hlayer4 : ∀ L : SingleQubitLayer 4, singleQubitLayerOp L =
      singleQubitOp 0 (L 0) ∘ₗ singleQubitOp 1 (L 1) ∘ₗ
        singleQubitOp 2 (L 2) ∘ₗ singleQubitOp 3 (L 3) := fun L ↦ by
    change singleQubitLayerSubsetOp L Finset.univ = _
    rw [huniv4,
      singleQubitLayerSubsetOp_insert L (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4))),
      singleQubitLayerSubsetOp_insert L (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      singleQubitLayerSubsetOp_insert L (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
      show ({3} : Finset (Fin 4)) = insert 3 ∅ from rfl,
      singleQubitLayerSubsetOp_insert L (by decide : (3 : Fin 4) ∉ (∅ : Finset (Fin 4))),
      singleQubitLayerSubsetOp_empty L, LinearMap.comp_id]
  have hL0 : singleQubitLayerOp L0 = H 0 ∘ₗ H 2 := by
    rw [hlayer4 L0]; simp [L0, H, Ig, singleQubitOp_gateId]
  have hL1 : singleQubitLayerOp L1 = H 2 := by
    rw [hlayer4 L1]; simp [L1, H, Ig, singleQubitOp_gateId]
  have hL2 : singleQubitLayerOp L2 = H 0 := by
    rw [hlayer4 L2]; simp [L2, H, Ig, singleQubitOp_gateId]
  have hcz0 : cz0.op = czGate {0, 1} ∘ₗ czGate {2, 3} := CZLayer.op_pair (by decide) _ _
  have hcz1 : cz1.op = czGate {0, 2} := CZLayer.op_singleton {0, 2} _ _
  have hCeval : C.qacEval = cnotOp 2 0 ∘ₗ cnotOp 1 0 ∘ₗ cnotOp 3 2 := by
    rw [QACCircuit.qacEval_two]
    change singleQubitLayerOp L2 ∘ₗ cz1.op ∘ₗ singleQubitLayerOp L1 ∘ₗ cz0.op ∘ₗ
      singleQubitLayerOp L0 = _
    rw [hL2, hcz1, hL1, hcz0, hL0]
    have h2_01 : H 2 ∘ₗ czGate {0, 1} = czGate {0, 1} ∘ₗ H 2 :=
      singleQubitOp_comm_czGate (by decide : (2 : Fin 4) ∉ ({0, 1} : Finset (Fin 4))) _
    have h0_23 : H 0 ∘ₗ czGate {2, 3} = czGate {2, 3} ∘ₗ H 0 :=
      singleQubitOp_comm_czGate (by decide : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))) _
    have h20 : H 2 ∘ₗ H 0 = H 0 ∘ₗ H 2 := singleQubitOp_comm (by decide : (2 : Fin 4) ≠ 0) _ _
    calc
      H 0 ∘ₗ czGate {0, 2} ∘ₗ H 2 ∘ₗ (czGate {0, 1} ∘ₗ czGate {2, 3}) ∘ₗ (H 0 ∘ₗ H 2)
          = H 0 ∘ₗ czGate {0, 2} ∘ₗ ((H 2 ∘ₗ czGate {0, 1}) ∘ₗ (czGate {2, 3} ∘ₗ H 0)) ∘ₗ H 2 := by
            simp only [LinearMap.comp_assoc]
      _ = H 0 ∘ₗ czGate {0, 2} ∘ₗ (czGate {0, 1} ∘ₗ (H 0 ∘ₗ H 2) ∘ₗ czGate {2, 3}) ∘ₗ H 2 := by
            have hsub : H 2 ∘ₗ (H 0 ∘ₗ (czGate {2, 3} ∘ₗ H 2)) =
                H 0 ∘ₗ (H 2 ∘ₗ (czGate {2, 3} ∘ₗ H 2)) := by
              rw [← LinearMap.comp_assoc, h20, LinearMap.comp_assoc]
            rw [h2_01, ← h0_23]; simp only [LinearMap.comp_assoc]; rw [hsub]
      _ = (H 0 ∘ₗ czGate {0, 2} ∘ₗ H 0) ∘ₗ (H 0 ∘ₗ czGate {0, 1} ∘ₗ H 0) ∘ₗ
            (H 2 ∘ₗ czGate {2, 3} ∘ₗ H 2) := by
            rw [← LinearMap.id_comp (czGate {0, 1} ∘ₗ _), ← hH_sq 0]
            simp only [LinearMap.comp_assoc]
      _ = cnotOp 2 0 ∘ₗ cnotOp 1 0 ∘ₗ cnotOp 3 2 := by
            rw [Finset.pair_comm 0 2, hadamard_cz_hadamard_eq_cnotOp (by decide),
              Finset.pair_comm 0 1, hadamard_cz_hadamard_eq_cnotOp (by decide),
              Finset.pair_comm 2 3, hadamard_cz_hadamard_eq_cnotOp (by decide)]
  rw [QACCircuit.qacEval] at hCeval
  rw [circuitInitState_ket, show Fin.append (Fin.append (fun _ : Fin 1 ↦ false) x)
      (fun _ : Fin 0 ↦ false) = ![false, x 0, x 1, x 2] from
      funext fun j ↦ by fin_cases j <;> rfl,
    hCeval, LinearMap.comp_apply, LinearMap.comp_apply,
    cnotOp_ket (by decide), cnotOp_ket (by decide), cnotOp_ket (by decide)]
  have hpar3 : xor (xor (x 2) (x 1)) (x 0) = parityBool x := by
    rw [show x = ![x 0, x 1, x 2] from funext fun i ↦ by fin_cases i <;> rfl]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl
  have hstep1 : Function.update (![false, x 0, x 1, x 2] : Fin 4 → Bool) 2
      (xor (![false, x 0, x 1, x 2] 3) (![false, x 0, x 1, x 2] 2)) =
      ![false, x 0, xor (x 2) (x 1), x 2] := by ext j; fin_cases j <;> rfl
  have hstep2 : Function.update (![false, x 0, xor (x 2) (x 1), x 2] : Fin 4 → Bool) 0
      (xor (![false, x 0, xor (x 2) (x 1), x 2] 1) (![false, x 0, xor (x 2) (x 1), x 2] 0)) =
      ![x 0, x 0, xor (x 2) (x 1), x 2] := by ext j; fin_cases j <;> simp
  have hstep3 : Function.update (![x 0, x 0, xor (x 2) (x 1), x 2] : Fin 4 → Bool) 0
      (xor (![x 0, x 0, xor (x 2) (x 1), x 2] 2) (![x 0, x 0, xor (x 2) (x 1), x 2] 0)) =
      ![parityBool x, x 0, xor (x 2) (x 1), x 2] := by ext j; fin_cases j <;> simp [hpar3]
  rw [hstep1, hstep2, hstep3]
  let zOut : Fin 4 → Bool := ![parityBool x, x 0, xor (x 2) (x 1), x 2]
  let A₀ : Finset (Fin (1 + 3 + 0)) := {0}; let B₀ : Finset (Fin (1 + 3 + 0)) := Finset.univ.erase 0
  have hdisj : Disjoint A₀ B₀ := Finset.disjoint_singleton_left.mpr (Finset.notMem_erase 0 _)
  have hcov : A₀ ∪ B₀ = Finset.univ := Finset.insert_erase (Finset.mem_univ (0 : Fin (1 + 3 + 0)))
  refine ⟨subKet B₀ (fun j ↦ zOut j.1), ?_⟩
  rw [ketTensorUniv_subKet hdisj hcov]; congr 1; ext j; by_cases hj : j = 0
  · subst hj; exact (bipartitionEquiv_apply_left hdisj hcov
      (fun _ : A₀ ↦ parityBool x) (fun j : B₀ ↦ zOut j.1) ⟨0, Finset.mem_singleton_self 0⟩).symm
  · exact (bipartitionEquiv_apply_right hdisj hcov
      (fun _ : A₀ ↦ parityBool x) (fun j : B₀ ↦ zOut j.1)
      ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩).symm
end ComputationAndWitness
end Papers.arxiv_2504_06433
