module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.CircuitDoubleCount
public import Papers.arxiv_2512_09374.ReachabilityWeightCheckBackend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Weighted Layered Circuit Encoding & Streaming Backend (`lemma:wcheck0`)

Defines `WeightedCircuitInst` (explicit finite normal-form layered semi-unbounded weighted
circuits), its flat injective binary encoding `encWeightedCircuitInst`, and the logspace streaming
backend `wcBackend` feeding `circuitDCQM` (`CircuitDoubleCount.lean`) to prove `lemma_wcheck0`
(`circuit.tex:60-75`) in `CircuitWeightCheck.lean`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib Cslib.Complexity Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit

/-! ### 1. Weighted Layered Circuit Instances & Injective Binary Encoding -/

section WeightedCircuitInstSec

/-- Explicit finite weighted normal-form layered semi-unbounded circuit instance, together with
target layer `targetLayer`, query mode (`0` = `WeightCheck`, `1` = `WeightEval` exact equality,
`2` = `WeightEval` satisfiability), query gate `targetGate`, and target weight `targetW`. -/
@[ext]
structure WeightedCircuitInst where
  /-- Total number of gates in the circuit. -/
  numGates : ℕ
  hnumGates : 0 < numGates
  /-- Declared upper bound on all gate layers. -/
  maxLayer : ℕ
  /-- Layer index of each gate. -/
  layer : Fin numGates → ℕ
  hlayer : ∀ g, layer g ≤ maxLayer
  /-- Gate kind (`leaf`, `and`, or `or`) of each gate. -/
  kind : Fin numGates → GateKind (Fin numGates)
  /-- Adjacency table for OR-gate children. -/
  orChild : Fin numGates → Fin numGates → Bool
  hLayerAndUnary : ∀ {g c}, kind g = .and (.unary c) → layer c + 1 = layer g
  hLayerAndBinary : ∀ {g c1 c2}, kind g = .and (.binary c1 c2) →
    layer c1 + 1 = layer g ∧ layer c2 + 1 = layer g
  hLayerOrChild : ∀ {g c}, kind g = .or → orChild g c = true → layer c + 1 = layer g
  hLeafZero : ∀ {g}, layer g = 0 → ∃ b, kind g = .leaf b
  hAndOdd : ∀ {g}, Odd (layer g) → ∃ inp, kind g = .and inp
  hOrPosEven : ∀ {g}, 0 < layer g → Even (layer g) → kind g = .or
  /-- Fixed bit-width of each gate weight. -/
  wBits : ℕ
  /-- Fixed-width gate weight table. -/
  weight : Fin numGates → Fin (2 ^ wBits)
  /-- Target layer up to which min-isolation is checked. -/
  targetLayer : ℕ
  /-- Query mode (`0` = weight check, `1` = weight eval, `2` = eval). -/
  evalMode : ℕ
  /-- Target gate index for evaluation modes. -/
  targetGate : ℕ
  /-- Target minimum proof-tree weight threshold. -/
  targetW : ℕ

namespace WeightedCircuitInst

/-- Canonical `LayeredSemiUnboundedCircuit (Fin I.numGates)` view of `I`. -/
@[expose] def toCircuit (I : WeightedCircuitInst) :
    LayeredSemiUnboundedCircuit (Fin I.numGates) where
  layer := I.layer
  kind := I.kind
  orChild g c := I.orChild g c = true
  layer_andUnary := I.hLayerAndUnary
  layer_andBinary := I.hLayerAndBinary
  layer_orChild := I.hLayerOrChild

theorem toCircuit_inNormalForm (I : WeightedCircuitInst) : I.toCircuit.InNormalForm :=
  ⟨I.hLeafZero, I.hAndOdd, I.hOrPosEven⟩

/-- Natural-number gate weight function of `I`. -/
@[expose] def weightFn (I : WeightedCircuitInst) (g : Fin I.numGates) : ℕ := (I.weight g).val

theorem weightFn_lt (I : WeightedCircuitInst) (g : Fin I.numGates) :
    I.weightFn g < 2 ^ I.wBits := (I.weight g).isLt

/-- Construct a `WeightedCircuitInst` from any normal-form `LayeredSemiUnboundedCircuit (Fin N)`
and bounded gate weighting `w`. -/
@[expose] noncomputable def ofCircuit {N : ℕ} (C : LayeredSemiUnboundedCircuit (Fin N))
    (hnorm : C.InNormalForm) (hN : 0 < N) (d : ℕ) (hlay : ∀ g, C.layer g ≤ d)
    (wBits : ℕ) (w : Fin N → ℕ) (hw : ∀ g, w g < 2 ^ wBits)
    (targetLayer evalMode targetGate targetW : ℕ) : WeightedCircuitInst :=
  let _ := Classical.decRel C.orChild
  { numGates := N
    hnumGates := hN
    maxLayer := d
    layer := C.layer
    hlayer := hlay
    kind := C.kind
    orChild := fun g c => decide (C.orChild g c)
    hLayerAndUnary := C.layer_andUnary
    hLayerAndBinary := C.layer_andBinary
    hLayerOrChild := fun hk hc => C.layer_orChild hk (of_decide_eq_true hc)
    hLeafZero := hnorm.leaf_of_layer_zero
    hAndOdd := hnorm.and_of_odd
    hOrPosEven := hnorm.or_of_pos_even
    wBits := wBits
    weight := fun g => ⟨w g, hw g⟩
    targetLayer := targetLayer
    evalMode := evalMode
    targetGate := targetGate
    targetW := targetW }

theorem ofCircuit_toCircuit {N : ℕ} (C : LayeredSemiUnboundedCircuit (Fin N))
    (hnorm : C.InNormalForm) (hN : 0 < N) (d : ℕ) (hlay : ∀ g, C.layer g ≤ d)
    (wBits : ℕ) (w : Fin N → ℕ) (hw : ∀ g, w g < 2 ^ wBits)
    (targetLayer evalMode targetGate targetW : ℕ) :
    (ofCircuit C hnorm hN d hlay wBits w hw targetLayer evalMode targetGate targetW).toCircuit =
      C := by
  cases C
  simp only [ofCircuit, toCircuit, decide_eq_true_eq]

theorem ofCircuit_numGates {N : ℕ} (C : LayeredSemiUnboundedCircuit (Fin N))
    (hnorm : C.InNormalForm) (hN : 0 < N) (d : ℕ) (hlay : ∀ g, C.layer g ≤ d)
    (wBits : ℕ) (w : Fin N → ℕ) (hw : ∀ g, w g < 2 ^ wBits)
    (targetLayer evalMode targetGate targetW : ℕ) :
    (ofCircuit C hnorm hN d hlay wBits w hw targetLayer evalMode targetGate targetW).numGates =
      N := rfl

theorem ofCircuit_maxLayer {N : ℕ} (C : LayeredSemiUnboundedCircuit (Fin N))
    (hnorm : C.InNormalForm) (hN : 0 < N) (d : ℕ) (hlay : ∀ g, C.layer g ≤ d)
    (wBits : ℕ) (w : Fin N → ℕ) (hw : ∀ g, w g < 2 ^ wBits)
    (targetLayer evalMode targetGate targetW : ℕ) :
    (ofCircuit C hnorm hN d hlay wBits w hw targetLayer evalMode targetGate targetW).maxLayer =
      d := rfl

theorem ofCircuit_wBits {N : ℕ} (C : LayeredSemiUnboundedCircuit (Fin N))
    (hnorm : C.InNormalForm) (hN : 0 < N) (d : ℕ) (hlay : ∀ g, C.layer g ≤ d)
    (wBits : ℕ) (w : Fin N → ℕ) (hw : ∀ g, w g < 2 ^ wBits)
    (targetLayer evalMode targetGate targetW : ℕ) :
    (ofCircuit C hnorm hN d hlay wBits w hw targetLayer evalMode targetGate targetW).wBits =
      wBits := rfl

theorem ofCircuit_weightFn {N : ℕ} (C : LayeredSemiUnboundedCircuit (Fin N))
    (hnorm : C.InNormalForm) (hN : 0 < N) (d : ℕ) (hlay : ∀ g, C.layer g ≤ d)
    (wBits : ℕ) (w : Fin N → ℕ) (hw : ∀ g, w g < 2 ^ wBits)
    (targetLayer evalMode targetGate targetW : ℕ) :
    (ofCircuit C hnorm hN d hlay wBits w hw targetLayer evalMode targetGate targetW).weightFn =
      w := rfl

theorem ofCircuit_targetLayer {N : ℕ} (C : LayeredSemiUnboundedCircuit (Fin N))
    (hnorm : C.InNormalForm) (hN : 0 < N) (d : ℕ) (hlay : ∀ g, C.layer g ≤ d)
    (wBits : ℕ) (w : Fin N → ℕ) (hw : ∀ g, w g < 2 ^ wBits)
    (targetLayer evalMode targetGate targetW : ℕ) :
    (ofCircuit C hnorm hN d hlay wBits w hw targetLayer evalMode targetGate targetW).targetLayer =
      targetLayer := rfl

theorem ofCircuit_evalMode {N : ℕ} (C : LayeredSemiUnboundedCircuit (Fin N))
    (hnorm : C.InNormalForm) (hN : 0 < N) (d : ℕ) (hlay : ∀ g, C.layer g ≤ d)
    (wBits : ℕ) (w : Fin N → ℕ) (hw : ∀ g, w g < 2 ^ wBits)
    (targetLayer evalMode targetGate targetW : ℕ) :
    (ofCircuit C hnorm hN d hlay wBits w hw targetLayer evalMode targetGate targetW).evalMode =
      evalMode := rfl

theorem ofCircuit_targetGate {N : ℕ} (C : LayeredSemiUnboundedCircuit (Fin N))
    (hnorm : C.InNormalForm) (hN : 0 < N) (d : ℕ) (hlay : ∀ g, C.layer g ≤ d)
    (wBits : ℕ) (w : Fin N → ℕ) (hw : ∀ g, w g < 2 ^ wBits)
    (targetLayer evalMode targetGate targetW : ℕ) :
    (ofCircuit C hnorm hN d hlay wBits w hw targetLayer evalMode targetGate targetW).targetGate =
      targetGate := rfl

theorem ofCircuit_targetW {N : ℕ} (C : LayeredSemiUnboundedCircuit (Fin N))
    (hnorm : C.InNormalForm) (hN : 0 < N) (d : ℕ) (hlay : ∀ g, C.layer g ≤ d)
    (wBits : ℕ) (w : Fin N → ℕ) (hw : ∀ g, w g < 2 ^ wBits)
    (targetLayer evalMode targetGate targetW : ℕ) :
    (ofCircuit C hnorm hN d hlay wBits w hw targetLayer evalMode targetGate targetW).targetW =
      targetW := rfl

/-- Bit width for gate indices `0 .. numGates - 1`. -/
@[expose] def bitsN (I : WeightedCircuitInst) : ℕ := Nat.log2 I.numGates + 1

theorem bitsN_eq (I : WeightedCircuitInst) : I.bitsN = Nat.log2 I.numGates + 1 := rfl

/-- Bit width for layer indices `0 .. maxLayer`. -/
@[expose] def bitsLay (I : WeightedCircuitInst) : ℕ := Nat.log2 I.maxLayer + 1

theorem bitsLay_eq (I : WeightedCircuitInst) : I.bitsLay = Nat.log2 I.maxLayer + 1 := rfl

/-- Per-gate record width in `gateBits`. -/
@[expose] def gateStride (I : WeightedCircuitInst) : ℕ := I.bitsLay + 3 + 2 * I.bitsN

theorem gateStride_eq (I : WeightedCircuitInst) :
    I.gateStride = I.bitsLay + 3 + 2 * I.bitsN := rfl

theorem numGates_lt_pow_bitsN (I : WeightedCircuitInst) : I.numGates < 2 ^ I.bitsN :=
  Nat.lt_log2_self

theorem maxLayer_lt_pow_bitsLay (I : WeightedCircuitInst) : I.maxLayer < 2 ^ I.bitsLay :=
  Nat.lt_log2_self

/-- 10-field framed header bitstring (matching `WLInitState`). -/
@[expose] def headerBits (I : WeightedCircuitInst) : List Bool :=
  frame (encNat I.numGates) ++ frame (encNat I.bitsN) ++ frame (encNat I.maxLayer) ++
  frame (encNat I.bitsLay) ++ frame (encNat I.targetLayer) ++ frame (encNat I.evalMode) ++
  frame (encNat I.targetGate) ++ frame (encNat I.targetW) ++ frame (encNat I.wBits) ++
  frame (encNat 0)

theorem headerBits_eq (I : WeightedCircuitInst) :
    I.headerBits =
      frame (encNat I.numGates) ++ frame (encNat I.bitsN) ++ frame (encNat I.maxLayer) ++
      frame (encNat I.bitsLay) ++ frame (encNat I.targetLayer) ++ frame (encNat I.evalMode) ++
      frame (encNat I.targetGate) ++ frame (encNat I.targetW) ++ frame (encNat I.wBits) ++
      frame (encNat 0) := rfl

/-- Flat binary record of a single gate `g`. -/
@[expose] def gateRecordBits (I : WeightedCircuitInst) (g : ℕ) : List Bool :=
  let (gl, gt, gc1, gc2) :=
    if h : g < I.numGates then gateKindTuple I.toCircuit ⟨g, h⟩ else (0, 0, 0, 0)
  encodeHashWord I.bitsLay gl ++ encodeHashWord 3 gt ++
    encodeHashWord I.bitsN gc1 ++ encodeHashWord I.bitsN gc2

theorem gateRecordBits_eq (I : WeightedCircuitInst) (g : ℕ) :
    I.gateRecordBits g =
      (let (gl, gt, gc1, gc2) :=
        if h : g < I.numGates then gateKindTuple I.toCircuit ⟨g, h⟩ else (0, 0, 0, 0)
      encodeHashWord I.bitsLay gl ++ encodeHashWord 3 gt ++
        encodeHashWord I.bitsN gc1 ++ encodeHashWord I.bitsN gc2) := rfl

theorem length_gateRecordBits (I : WeightedCircuitInst) (g : ℕ) :
    (I.gateRecordBits g).length = I.gateStride := by
  unfold gateRecordBits gateStride
  simp only [List.length_append, length_encodeHashWord]
  omega

/-- Flat gate-table bitstring of length `numGates * gateStride`. -/
@[expose] def gateBits (I : WeightedCircuitInst) : List Bool :=
  (List.range I.numGates).flatMap fun g => I.gateRecordBits g

theorem gateBits_eq (I : WeightedCircuitInst) :
    I.gateBits = (List.range I.numGates).flatMap fun g => I.gateRecordBits g := rfl

/-- Flat OR-child adjacency matrix of length `numGates * numGates`. -/
@[expose] def orBits (I : WeightedCircuitInst) : List Bool :=
  (List.range I.numGates).flatMap fun g =>
    (List.range I.numGates).map fun c =>
      if hg : g < I.numGates then if hc : c < I.numGates then I.orChild ⟨g, hg⟩ ⟨c, hc⟩ else false
      else false

/-- Flat fixed-width gate-weight table of length `numGates * wBits`. -/
@[expose] def weightBits (I : WeightedCircuitInst) : List Bool :=
  (List.range I.numGates).flatMap fun g =>
    encodeHashWord I.wBits (if h : g < I.numGates then I.weightFn ⟨g, h⟩ else 0)

theorem weightBits_eq (I : WeightedCircuitInst) :
    I.weightBits = (List.range I.numGates).flatMap fun g =>
      encodeHashWord I.wBits (if h : g < I.numGates then I.weightFn ⟨g, h⟩ else 0) := rfl

/-- Full flat binary encoding of `I`. -/
@[expose] def encodeBits (I : WeightedCircuitInst) : List Bool :=
  I.headerBits ++ I.gateBits ++ I.orBits ++ I.weightBits

theorem encodeBits_eq (I : WeightedCircuitInst) :
    I.encodeBits = I.headerBits ++ I.gateBits ++ I.orBits ++ I.weightBits := rfl

theorem length_gateBits (I : WeightedCircuitInst) :
    I.gateBits.length = I.numGates * I.gateStride := by
  unfold gateBits
  rw [List.length_flatMap]
  have hm : ((List.range I.numGates).map fun g => (I.gateRecordBits g).length) =
      List.replicate I.numGates I.gateStride :=
    List.ext_getElem (by simp) fun i hi1 hi2 => by simp [length_gateRecordBits]
  rw [hm, List.sum_replicate, smul_eq_mul]

theorem length_orBits (I : WeightedCircuitInst) :
    I.orBits.length = I.numGates * I.numGates := by
  unfold orBits
  rw [List.length_flatMap]
  have hm : ((List.range I.numGates).map fun g =>
      ((List.range I.numGates).map fun c =>
        if hg : g < I.numGates then if hc : c < I.numGates then I.orChild ⟨g, hg⟩ ⟨c, hc⟩
        else false else false).length) = List.replicate I.numGates I.numGates :=
    List.ext_getElem (by simp) fun i hi1 hi2 => by simp
  rw [hm, List.sum_replicate, smul_eq_mul]

theorem length_weightBits (I : WeightedCircuitInst) :
    I.weightBits.length = I.numGates * I.wBits := by
  unfold weightBits
  rw [List.length_flatMap]
  have hm : ((List.range I.numGates).map fun g =>
      (encodeHashWord I.wBits (if h : g < I.numGates then I.weightFn ⟨g, h⟩ else 0)).length) =
      List.replicate I.numGates I.wBits :=
    List.ext_getElem (by simp) fun i hi1 hi2 => by simp [length_encodeHashWord]
  rw [hm, List.sum_replicate, smul_eq_mul]

private theorem flatMap_const_drop_wc {α β : Type*} (L : List α) (f : α → List β) (k : ℕ)
    (hf : ∀ a ∈ L, (f a).length = k) (i : ℕ) (hi : i < L.length) :
    ∃ rest, (L.flatMap f).drop (i * k) = f L[i] ++ rest := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    have ha : (f a).length = k := hf a List.mem_cons_self
    cases i with
    | zero => exact ⟨as.flatMap f, by simp⟩
    | succ i =>
      have hi' : i < as.length := by simpa using hi
      obtain ⟨rest, hrest⟩ := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) i hi'
      refine ⟨rest, ?_⟩
      simp only [List.flatMap_cons, List.getElem_cons_succ, Nat.succ_mul, Nat.add_comm (i * k) k]
      have hdrop_k : (f a ++ as.flatMap f).drop k = as.flatMap f := by
        rw [← ha]; exact List.drop_left
      rw [← List.drop_drop, hdrop_k]
      exact hrest

private theorem flatMap_const_getElem?_wc {α β : Type*} (L : List α) (f : α → List β) (k : ℕ)
    (hf : ∀ a ∈ L, (f a).length = k) (i j : ℕ) (hi : i < L.length) (hj : j < k) :
    (L.flatMap f)[i * k + j]? = (f L[i])[j]? := by
  obtain ⟨rest, hrest⟩ := flatMap_const_drop_wc L f k hf i hi
  have h1 : (L.flatMap f)[i * k + j]? = ((L.flatMap f).drop (i * k))[j]? := by
    simp [List.getElem?_drop]
  rw [h1, hrest, List.getElem?_append_left (by rw [hf _ (List.getElem_mem hi)]; exact hj)]

theorem encodeBits_drop_gate (I : WeightedCircuitInst) {g : ℕ} (hg : g < I.numGates) :
    ∃ rest, I.encodeBits.drop (I.headerBits.length + g * I.gateStride) =
      I.gateRecordBits g ++ rest := by
  obtain ⟨rest, hrest⟩ := flatMap_const_drop_wc (List.range I.numGates) I.gateRecordBits
    I.gateStride (fun _ _ => I.length_gateRecordBits _) g (by simpa using hg)
  simp only [List.getElem_range] at hrest
  refine ⟨rest ++ I.orBits ++ I.weightBits, ?_⟩
  unfold encodeBits
  simp only [List.append_assoc]
  rw [← List.drop_drop, List.drop_append_of_le_length le_rfl,
    List.drop_of_length_le le_rfl, List.nil_append]
  have hle : g * I.gateStride ≤ I.gateBits.length := by
    rw [length_gateBits]; exact Nat.mul_le_mul_right _ hg.le
  rw [List.drop_append_of_le_length hle]
  unfold gateBits
  rw [hrest]
  simp only [List.append_assoc]

theorem encodeBits_getElem?_or (I : WeightedCircuitInst) {g c : ℕ}
    (hg : g < I.numGates) (hc : c < I.numGates) :
    I.encodeBits[I.headerBits.length + I.numGates * I.gateStride + g * I.numGates + c]? =
      some (I.orChild ⟨g, hg⟩ ⟨c, hc⟩) := by
  unfold encodeBits
  have hlt : g * I.numGates + c < I.orBits.length := by
    rw [length_orBits]
    have h1 : (g + 1) * I.numGates = g * I.numGates + I.numGates := by ring
    have h2 : (g + 1) * I.numGates ≤ I.numGates * I.numGates := Nat.mul_le_mul_right _ (by omega)
    omega
  rw [← I.length_gateBits, ← List.length_append, Nat.add_assoc,
    List.getElem?_append_left (by simp only [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  unfold orBits
  rw [flatMap_const_getElem?_wc (List.range I.numGates) _ I.numGates (fun _ _ => by simp) g c
    (by simpa using hg) hc]
  simp [hg, hc]

theorem encodeBits_drop_weight (I : WeightedCircuitInst) {g : ℕ} (hg : g < I.numGates) :
    ∃ rest, I.encodeBits.drop (I.headerBits.length + I.numGates * I.gateStride +
        I.numGates * I.numGates + g * I.wBits) =
      encodeHashWord I.wBits (I.weightFn ⟨g, hg⟩) ++ rest := by
  obtain ⟨rest, hrest⟩ := flatMap_const_drop_wc (List.range I.numGates)
    (fun g' => encodeHashWord I.wBits (if h : g' < I.numGates then I.weightFn ⟨g', h⟩ else 0))
    I.wBits (fun _ _ => length_encodeHashWord _ _) g (by simpa using hg)
  simp only [List.getElem_range, hg, ↓reduceDIte] at hrest
  refine ⟨rest, ?_⟩
  unfold encodeBits
  rw [← List.drop_drop, ← I.length_gateBits, ← I.length_orBits, ← List.length_append,
    ← List.length_append, List.drop_append_of_le_length le_rfl,
    List.drop_of_length_le le_rfl, List.nil_append]
  exact hrest

private theorem frame_append_injective_wc {u₁ u₂ v₁ v₂ : List Bool}
    (h : frame u₁ ++ v₁ = frame u₂ ++ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  induction u₁ generalizing u₂ with
  | nil =>
    cases u₂ with
    | nil => simpa [frame] using h
    | cons b bs => simp [frame] at h
  | cons a as ih =>
    cases u₂ with
    | nil => simp [frame] at h
    | cons b bs =>
      simp only [frame, List.flatMap_cons, List.cons_append] at h
      obtain ⟨rfl, hrest⟩ := List.cons.inj (List.cons.inj h).2
      obtain ⟨rfl, rfl⟩ := ih hrest
      exact ⟨rfl, rfl⟩

private theorem gateKindTuple_injective {N : ℕ} {C₁ C₂ : LayeredSemiUnboundedCircuit (Fin N)}
    {g : Fin N} (h : gateKindTuple C₁ g = gateKindTuple C₂ g) :
    C₁.layer g = C₂.layer g ∧ C₁.kind g = C₂.kind g := by
  rw [gateKindTuple_eq, gateKindTuple_eq] at h
  cases h1 : C₁.kind g with
  | leaf b1 =>
    cases h2 : C₂.kind g with
    | leaf b2 =>
      cases b1 <;> cases b2
      · simp only [h1, h2, Prod.mk.injEq, and_true] at h; exact ⟨h, rfl⟩
      · simp [h1, h2] at h
      · simp [h1, h2] at h
      · simp only [h1, h2, Prod.mk.injEq, and_true] at h; exact ⟨h, rfl⟩
    | and inp => cases inp <;> cases b1 <;> simp [h1, h2] at h
    | or => cases b1 <;> simp [h1, h2] at h
  | and inp1 =>
    cases inp1 with
    | unary c1 =>
      cases h2 : C₂.kind g with
      | leaf b2 => cases b2 <;> simp [h1, h2] at h
      | and inp2 =>
        cases inp2 with
        | unary c2 =>
          simp only [h1, h2, Prod.mk.injEq, true_and] at h
          exact ⟨h.1, by rw [Fin.ext h.2.1]⟩
        | binary _ _ => simp [h1, h2] at h
      | or => simp [h1, h2] at h
    | binary a1 b1 =>
      cases h2 : C₂.kind g with
      | leaf b2 => cases b2 <;> simp [h1, h2] at h
      | and inp2 =>
        cases inp2 with
        | unary _ => simp [h1, h2] at h
        | binary a2 b2 =>
          simp only [h1, h2, Prod.mk.injEq, true_and] at h
          exact ⟨h.1, by rw [Fin.ext h.2.1, Fin.ext h.2.2]⟩
      | or => simp [h1, h2] at h
  | or =>
    cases h2 : C₂.kind g with
    | leaf b2 => cases b2 <;> simp [h1, h2] at h
    | and inp2 => cases inp2 <;> simp [h1, h2] at h
    | or =>
      simp only [h1, h2, Prod.mk.injEq, and_true] at h
      exact ⟨h, rfl⟩

theorem encodeBits_injective : Function.Injective encodeBits := by
  intro I₁ I₂ hraw
  have hfields : I₁.numGates = I₂.numGates ∧ I₁.maxLayer = I₂.maxLayer ∧
      I₁.targetLayer = I₂.targetLayer ∧ I₁.evalMode = I₂.evalMode ∧
      I₁.targetGate = I₂.targetGate ∧ I₁.targetW = I₂.targetW ∧ I₁.wBits = I₂.wBits := by
    have h := hraw
    unfold encodeBits headerBits at h
    simp only [List.append_assoc] at h
    obtain ⟨h0, h⟩ := frame_append_injective_wc h
    obtain ⟨_, h⟩ := frame_append_injective_wc h
    obtain ⟨h2, h⟩ := frame_append_injective_wc h
    obtain ⟨_, h⟩ := frame_append_injective_wc h
    obtain ⟨h4, h⟩ := frame_append_injective_wc h
    obtain ⟨h5, h⟩ := frame_append_injective_wc h
    obtain ⟨h6, h⟩ := frame_append_injective_wc h
    obtain ⟨h7, h⟩ := frame_append_injective_wc h
    obtain ⟨h8, _⟩ := frame_append_injective_wc h
    exact ⟨encNat.injective h0, encNat.injective h2, encNat.injective h4, encNat.injective h5,
      encNat.injective h6, encNat.injective h7, encNat.injective h8⟩
  obtain ⟨hN, hML, hTL, hEM, hTG, hTW, hWB⟩ := hfields
  rcases I₁ with ⟨N₁, hN₁, mL₁, lay₁, hlay₁, k₁, oc₁, ha₁, hb₁, ho₁, hlz₁, hao₁, hop₁,
    wb₁, wt₁, tL₁, eM₁, tG₁, tW₁⟩
  rcases I₂ with ⟨N₂, hN₂, mL₂, lay₂, hlay₂, k₂, oc₂, ha₂, hb₂, ho₂, hlz₂, hao₂, hop₂,
    wb₂, wt₂, tL₂, eM₂, tG₂, tW₂⟩
  simp only at hN hML hTL hEM hTG hTW hWB
  subst hN; subst hML; subst hTL; subst hEM; subst hTG; subst hTW; subst hWB
  let J₁ : WeightedCircuitInst :=
    ⟨N₁, hN₁, mL₁, lay₁, hlay₁, k₁, oc₁, ha₁, hb₁, ho₁, hlz₁, hao₁, hop₁,
      wb₁, wt₁, tL₁, eM₁, tG₁, tW₁⟩
  let J₂ : WeightedCircuitInst :=
    ⟨N₁, hN₂, mL₁, lay₂, hlay₂, k₂, oc₂, ha₂, hb₂, ho₂, hlz₂, hao₂, hop₂,
      wb₁, wt₂, tL₁, eM₁, tG₁, tW₁⟩
  have hJeq : J₁.encodeBits = J₂.encodeBits := hraw
  have hHdrEq : J₁.headerBits = J₂.headerBits := rfl
  have hGateEq : ∀ g : Fin N₁, lay₁ g = lay₂ g ∧ k₁ g = k₂ g := by
    intro g
    obtain ⟨r1, hr1⟩ := encodeBits_drop_gate J₁ g.isLt
    obtain ⟨r2, hr2⟩ := encodeBits_drop_gate J₂ g.isLt
    have heq : J₁.gateRecordBits g.val ++ r1 = J₂.gateRecordBits g.val ++ r2 := by
      rw [← hr1, ← hr2, hJeq, hHdrEq]; rfl
    have hrec : J₁.gateRecordBits g.val = J₂.gateRecordBits g.val :=
      (List.append_inj heq (by rw [length_gateRecordBits, length_gateRecordBits]; rfl)).1
    unfold gateRecordBits at hrec
    have hg1' : g.val < J₁.numGates := g.isLt
    have hg2' : g.val < J₂.numGates := g.isLt
    simp only [hg1', hg2', ↓reduceDIte] at hrec
    rcases hg1 : gateKindTuple J₁.toCircuit g with ⟨gl1, gt1, gc11, gc21⟩
    rcases hg2 : gateKindTuple J₂.toCircuit g with ⟨gl2, gt2, gc12, gc22⟩
    have hg1e : gateKindTuple J₁.toCircuit ⟨g.val, hg1'⟩ = (gl1, gt1, gc11, gc21) := hg1
    have hg2e : gateKindTuple J₂.toCircuit ⟨g.val, hg2'⟩ = (gl2, gt2, gc12, gc22) := hg2
    rw [hg1e, hg2e] at hrec
    simp only [List.append_assoc] at hrec
    obtain ⟨hw1, hrec⟩ := List.append_inj hrec (by simp [length_encodeHashWord]; rfl)
    obtain ⟨hw2, hrec⟩ := List.append_inj hrec (by simp [length_encodeHashWord])
    obtain ⟨hw3, hw4⟩ := List.append_inj hrec (by simp [length_encodeHashWord]; rfl)
    obtain ⟨hgl1', hgt1', hc11', hc21'⟩ := gateKindTuple_bounds J₁.toCircuit g hg1
    obtain ⟨hgl2', hgt2', hc12', hc22'⟩ := gateKindTuple_bounds J₂.toCircuit g hg2
    have hgl1 : gl1 < 2 ^ J₁.bitsLay := by
      rw [hgl1']; exact (hlay₁ g).trans_lt J₁.maxLayer_lt_pow_bitsLay
    have hgl2 : gl2 < 2 ^ J₂.bitsLay := by
      rw [hgl2']; exact (hlay₂ g).trans_lt J₂.maxLayer_lt_pow_bitsLay
    have hgt1 : gt1 < 2 ^ 3 := by omega
    have hgt2 : gt2 < 2 ^ 3 := by omega
    have hc11 : gc11 < 2 ^ J₁.bitsN := hc11'.trans J₁.numGates_lt_pow_bitsN
    have hc12 : gc12 < 2 ^ J₂.bitsN := hc12'.trans J₂.numGates_lt_pow_bitsN
    have hc21 : gc21 < 2 ^ J₁.bitsN := hc21'.trans J₁.numGates_lt_pow_bitsN
    have hc22 : gc22 < 2 ^ J₂.bitsN := hc22'.trans J₂.numGates_lt_pow_bitsN
    have eq1 : gl1 = gl2 := by
      have := congrArg decodeHashWord hw1
      rwa [decodeHashWord_encodeHashWord hgl1, decodeHashWord_encodeHashWord hgl2] at this
    have eq2 : gt1 = gt2 := by
      have := congrArg decodeHashWord hw2
      rwa [decodeHashWord_encodeHashWord hgt1, decodeHashWord_encodeHashWord hgt2] at this
    have eq3 : gc11 = gc12 := by
      have := congrArg decodeHashWord hw3
      rwa [decodeHashWord_encodeHashWord hc11, decodeHashWord_encodeHashWord hc12] at this
    have eq4 : gc21 = gc22 := by
      have := congrArg decodeHashWord hw4
      rwa [decodeHashWord_encodeHashWord hc21, decodeHashWord_encodeHashWord hc22] at this
    have htupEq : gateKindTuple J₁.toCircuit g = gateKindTuple J₂.toCircuit g := by
      rw [hg1, hg2, eq1, eq2, eq3, eq4]
    exact gateKindTuple_injective htupEq
  have hOrEq : ∀ g c : Fin N₁, oc₁ g c = oc₂ g c := by
    intro g c
    have h1 := encodeBits_getElem?_or J₁ g.isLt c.isLt
    have h2 := encodeBits_getElem?_or J₂ g.isLt c.isLt
    have hEq : some (oc₁ g c) = some (oc₂ g c) := by
      rw [← h1, ← h2, hJeq, hHdrEq]; rfl
    exact Option.some.inj hEq
  have hWtEq : ∀ g : Fin N₁, wt₁ g = wt₂ g := by
    intro g
    obtain ⟨r1, hr1⟩ := encodeBits_drop_weight J₁ g.isLt
    obtain ⟨r2, hr2⟩ := encodeBits_drop_weight J₂ g.isLt
    have heq : encodeHashWord J₁.wBits (J₁.weightFn ⟨g.val, g.isLt⟩) ++ r1 =
        encodeHashWord J₂.wBits (J₂.weightFn ⟨g.val, g.isLt⟩) ++ r2 := by
      rw [← hr1, ← hr2, hJeq, hHdrEq]; rfl
    have hpref := (List.append_inj heq (by simp [length_encodeHashWord]; rfl)).1
    have hval := congrArg decodeHashWord hpref
    rw [decodeHashWord_encodeHashWord (J₁.weightFn_lt _),
      decodeHashWord_encodeHashWord (J₂.weightFn_lt _)] at hval
    exact Fin.ext hval
  have h1 : lay₁ = lay₂ := funext fun g => (hGateEq g).1
  have h2 : k₁ = k₂ := funext fun g => (hGateEq g).2
  have h3 : oc₁ = oc₂ := funext fun g => funext fun c => hOrEq g c
  have h4 : wt₁ = wt₂ := funext fun g => hWtEq g
  subst h1; subst h2; subst h3; subst h4; rfl

end WeightedCircuitInst

/-- Canonical injective binary encoding of `WeightedCircuitInst`. -/
@[expose] def encWeightedCircuitInst : WeightedCircuitInst ↪ List Bool :=
  ⟨WeightedCircuitInst.encodeBits, WeightedCircuitInst.encodeBits_injective⟩

end WeightedCircuitInstSec

/-! ### 2. Logspace Streaming Backend for `WeightedCircuitInst` (`wcBackend`) -/

section WCBackend

/-- Environment `((numGates, bitsN, bitsLay, wBits), (gateBase, orBase, weightBase))` carried by
`wcBackend`. -/
abbrev WCEnv := (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)

/-- Canonical binary encoding of `WCEnv`. -/
@[expose] def encWCEnv : WCEnv ↪ List Bool :=
  encPair (encPair encNat (encPair encNat (encPair encNat encNat)))
    (encPair encNat (encPair encNat encNat))

theorem encWCEnv_apply (x : WCEnv) :
    encWCEnv x = encPair (encPair encNat (encPair encNat (encPair encNat encNat)))
      (encPair encNat (encPair encNat encNat)) x := rfl

/-- Decoded `CDCParams WCEnv` from `WLInitState`. -/
@[expose] def wcInitParams (s : WLInitState) : CDCParams WCEnv :=
  let pos := s.1.1
  let ((n, bN, _mL, bL, tL), (eM, tG, tW, wB, _pad)) := s.2.2
  let orBase := pos + n * (bL + 3 + 2 * bN)
  let weightBase := orBase + n * n
  ((n, bN, tL, eM, tG, tW), ((n, bN, bL, wB), (pos, orBase, weightBase)))

/-- State `((stage, gBase, bitsN, bitsLay), (gl, gt, gc1, gc2), wr)` reading 4 fixed-width words
for one gate record in `WeightedCircuitInst.gateBits`. -/
abbrev WCGateState := (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × WordReadState

/-- Canonical binary encoding of `WCGateState`. -/
@[expose] def encWCGateState : WCGateState ↪ List Bool :=
  encPair (encPair encNat (encPair encNat (encPair encNat encNat)))
    (encPair (encPair encNat (encPair encNat (encPair encNat encNat))) encWordReadState)

theorem encWCGateState_apply (x : WCGateState) :
    encWCGateState x = encPair (encPair encNat (encPair encNat (encPair encNat encNat)))
      (encPair (encPair encNat (encPair encNat (encPair encNat encNat))) encWordReadState) x := rfl

/-- Default placeholder state for the `WeightCheck` gate-record reader. -/
@[expose] def wcGateDefault : WCGateState := ((4, 0, 0, 0), (0, 0, 0, 0), wordReadDefault)

/-- Start state for reading gate `g`'s record from a `WeightedCircuitInst`. -/
@[expose] def wcGateStart (p : WCEnv × ℕ) : WCGateState :=
  let ((_, bN, bL, _), (gBase0, _, _)) := p.1
  let gBase := gBase0 + p.2 * (bL + 3 + 2 * bN)
  ((0, gBase, bN, bL), (0, 0, 0, 0), wordReadStart gBase bL)

/-- Termination predicate for the `WeightCheck` gate-record reader. -/
@[expose] def wcGateDone (s : WCGateState) : Bool := decide (4 ≤ s.1.1)

/-- Decoded `(tag, layer, c1, c2)` tuple from a finished `WCGateState`. -/
@[expose] def wcGateAns (s : WCGateState) : ℕ × ℕ × ℕ × ℕ := s.2.1

/-- Input-read action emitted by the `WeightCheck` gate-record reader. -/
@[expose] def wcGateAct (s : WCGateState) : StackAct :=
  if 4 ≤ s.1.1 then .nop
  else if wordReadDone s.2.2 then .nop
  else wordReadAct s.2.2

/-- Single transition step of the `WeightCheck` gate-record reader. -/
@[expose] def wcGateNext (p : WCGateState × Option Bool) : WCGateState :=
  let ((st, gBase, bN, bL), (gl, gt, gc1, gc2), wr) := p.1
  if 4 ≤ st then p.1
  else if wordReadDone wr then
    let ans := wordReadAns wr
    if st = 0 then ((1, gBase, bN, bL), (ans, gt, gc1, gc2), wordReadStart (gBase + bL) 3)
    else if st = 1 then
      ((2, gBase, bN, bL), (gl, ans, gc1, gc2), wordReadStart (gBase + bL + 3) bN)
    else if st = 2 then
      ((3, gBase, bN, bL), (gl, gt, ans, gc2), wordReadStart (gBase + bL + 3 + bN) bN)
    else ((4, gBase, bN, bL), (gl, gt, gc1, ans), wr)
  else ((st, gBase, bN, bL), (gl, gt, gc1, gc2), wordReadNext (wr, p.2))

/-- Streaming `CircuitDCBackend` for explicit `WeightedCircuitInst` instances. -/
@[expose] def wcBackend :
    CircuitDCBackend WCEnv WLInitState WCGateState WLEdgeState WordReadState where
  defaultEnv := ((0, 0, 0, 0), (0, 0, 0))
  initState := wlInitStart
  defaultGate := wcGateDefault
  defaultOr := (0, true, false)
  defaultWeight := wordReadDefault
  initDone := wlInitDone
  initOk := wlInitOk
  initParams := wcInitParams
  actInit := wlInitAct
  nextInit := wlInitNext
  startGate := wcGateStart
  gateDone := wcGateDone
  gateAns := wcGateAns
  actGate := wcGateAct
  nextGate := wcGateNext
  startOr := fun (((n, _, _, _), (_, orBase, _)), g, c) => (orBase + g * n + c, false, false)
  orDone := wlBackend.edgeDone
  orAns := wlBackend.edgeAns
  actOr := wlBackend.actEdge
  nextOr := wlBackend.nextEdge
  startWeight := fun (((_, _, _, wB), (_, _, wBase)), g) => wordReadStart (wBase + g * wB) wB
  weightDone := wordReadDone
  weightAns := wordReadAns
  actWeight := wordReadAct
  nextWeight := wordReadNext

/-! ### 3. `PolyTimeLinSpace` Proofs for `wcBackend` -/

private theorem wcInitParams_ptls :
    PolyTimeLinSpace wcInitParams encWLInitState (encCDCParams encWCEnv) := by
  let encA5 := encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat)))
  let encB2 := encPair (encPair encBool encBool) encWLFields
  have hPos := PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.fst (encA := encA5) (encB := encB2))
  have hF := PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd (encA := encA5) (encB := encB2))
  have hF1 := PolyTimeLinSpace.fst.comp hF
  have hF2 := PolyTimeLinSpace.snd.comp hF
  have hN := PolyTimeLinSpace.fst.comp hF1
  have hbN := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hF1
  have hbL := (PolyTimeLinSpace.fst.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hF1
  have htL := (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hF1
  have heM := PolyTimeLinSpace.fst.comp hF2
  have htG := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hF2
  have htW := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hF2
  have hwB := (PolyTimeLinSpace.fst.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hF2
  have hStride := (hbL.natAdd (.const 3)).natAdd ((PolyTimeLinSpace.const 2).natMul hbN)
  have hOrBase := hPos.natAdd (hN.natMul hStride)
  have hWtBase := hOrBase.natAdd (hN.natMul hN)
  have hP6 := hN.prod (hbN.prod (htL.prod (heM.prod (htG.prod htW))))
  have hEnv := (hN.prod (hbN.prod (hbL.prod hwB))).prod (hPos.prod (hOrBase.prod hWtBase))
  exact (hP6.prod hEnv).of_fun_eq fun _ => rfl

private theorem wcGateStart_ptls :
    PolyTimeLinSpace wcGateStart (encPair encWCEnv encNat) encWCGateState := by
  let encIn := encPair encWCEnv encNat
  have hE : PolyTimeLinSpace (fun p : WCEnv × ℕ => p.1) encIn encWCEnv := PolyTimeLinSpace.fst
  have hG : PolyTimeLinSpace (fun p : WCEnv × ℕ => p.2) encIn encNat := PolyTimeLinSpace.snd
  have hE1 := PolyTimeLinSpace.fst.comp hE
  have hE2 := PolyTimeLinSpace.snd.comp hE
  have hbN := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hE1
  have hbL := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hE1
  have hg0 := PolyTimeLinSpace.fst.comp hE2
  let cN (v : ℕ) : PolyTimeLinSpace (fun _ : WCEnv × ℕ => v) encIn encNat := .const v
  have hgBase := hg0.natAdd (hG.natMul ((hbL.natAdd (cN 3)).natAdd ((cN 2).natMul hbN)))
  have h1 := (cN 0).prod (hgBase.prod (hbN.prod hbL))
  have h2 := (cN 0).prod ((cN 0).prod ((cN 0).prod (cN 0)))
  have h3 := wordReadStart_ptls.comp (hgBase.prod hbL)
  exact (h1.prod (h2.prod h3)).of_fun_eq fun _ => rfl

private theorem wcGateAct_ptls :
    PolyTimeLinSpace wcGateAct encWCGateState encStackAct := by
  have hSt := PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.fst (encA := encPair encNat
    (encPair encNat (encPair encNat encNat)))
    (encB := encPair (encPair encNat (encPair encNat (encPair encNat encNat))) encWordReadState))
  have hWr := PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd (encA := encPair encNat
    (encPair encNat (encPair encNat encNat)))
    (encB := encPair (encPair encNat (encPair encNat (encPair encNat encNat))) encWordReadState))
  exact (PolyTimeLinSpace.iteDecide ((PolyTimeLinSpace.const 4).natLe hSt)
    (.const StackAct.nop)
    ((wordReadDone_ptls.comp hWr).ite (.const StackAct.nop)
      (wordReadAct_ptls.comp hWr))).of_fun_eq fun s => by
    rcases s with ⟨⟨st, _, _, _⟩, ⟨_, _, _, _⟩, wr⟩
    rfl

private theorem wcGateNext_ptls :
    PolyTimeLinSpace wcGateNext (encPair encWCGateState (encOption encBool)) encWCGateState := by
  let encIn := encPair encWCGateState (encOption encBool)
  have hS : PolyTimeLinSpace (fun p : WCGateState × Option Bool => p.1) encIn encWCGateState :=
    PolyTimeLinSpace.fst
  have hRep : PolyTimeLinSpace (fun p : WCGateState × Option Bool => p.2) encIn
      (encOption encBool) := PolyTimeLinSpace.snd
  have hA := PolyTimeLinSpace.fst.comp hS
  have hSt := PolyTimeLinSpace.fst.comp hA
  have hgB := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hA
  have hbN := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hA
  have hbL := (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hA
  have hB := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hS
  have hgl := PolyTimeLinSpace.fst.comp hB
  have hgt := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hB
  have hgc1 := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hB
  have hgc2 := (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp hB
  have hWr := (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd).comp hS
  let cN (v : ℕ) : PolyTimeLinSpace (fun _ : WCGateState × Option Bool => v) encIn encNat :=
    .const v
  have hAns := wordReadAns_ptls.comp hWr
  have hSt0 := ((cN 1).prod (hgB.prod (hbN.prod hbL))).prod
    ((hAns.prod (hgt.prod (hgc1.prod hgc2))).prod (wordReadStart_ptls.comp ((hgB.natAdd hbL).prod
      (cN 3))))
  have hSt1 := ((cN 2).prod (hgB.prod (hbN.prod hbL))).prod
    ((hgl.prod (hAns.prod (hgc1.prod hgc2))).prod
      (wordReadStart_ptls.comp (((hgB.natAdd hbL).natAdd (cN 3)).prod hbN)))
  have hSt2 := ((cN 3).prod (hgB.prod (hbN.prod hbL))).prod
    ((hgl.prod (hgt.prod (hAns.prod hgc2))).prod
      (wordReadStart_ptls.comp ((((hgB.natAdd hbL).natAdd (cN 3)).natAdd hbN).prod hbN)))
  have hSt3 := ((cN 4).prod (hgB.prod (hbN.prod hbL))).prod
    ((hgl.prod (hgt.prod (hgc1.prod hAns))).prod hWr)
  have hDoneBranch := PolyTimeLinSpace.iteDecide (hSt.eq (cN 0)) hSt0
    (PolyTimeLinSpace.iteDecide (hSt.eq (cN 1)) hSt1
      (PolyTimeLinSpace.iteDecide (hSt.eq (cN 2)) hSt2 hSt3))
  have hStepWr := hA.prod (hB.prod (wordReadNext_ptls.comp (hWr.prod hRep)))
  exact (PolyTimeLinSpace.iteDecide ((cN 4).natLe hSt) hS
    ((wordReadDone_ptls.comp hWr).ite hDoneBranch hStepWr)).of_fun_eq fun p => by
    rcases p with ⟨⟨⟨st, gB, bN, bL⟩, ⟨gl, gt, gc1, gc2⟩, wr⟩, rep⟩
    rfl

theorem wcBackend_ptls :
    CircuitDCBackendPTLS wcBackend encWCEnv encWLInitState encWCGateState
      encWLEdgeState encWordReadState where
  initDone := wlBackend_ptls.initDone
  initOk := wlBackend_ptls.initOk
  initParams := wcInitParams_ptls
  actInit := wlBackend_ptls.actInit
  nextInit := wlBackend_ptls.nextInit
  startGate := wcGateStart_ptls
  gateDone := (PolyTimeLinSpace.const 4).natLe (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.fst)
  gateAns := PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd
  actGate := wcGateAct_ptls
  nextGate := wcGateNext_ptls
  startOr := by
    let encIn := encPair encWCEnv (encPair encNat encNat)
    have hE : PolyTimeLinSpace (fun p : WCEnv × ℕ × ℕ => p.1) encIn encWCEnv := PolyTimeLinSpace.fst
    have hN := PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.fst.comp hE)
    have hOrB := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp
      (PolyTimeLinSpace.snd.comp hE)
    have hG := PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd (encA := encWCEnv)
      (encB := encPair encNat encNat))
    have hC := PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd (encA := encWCEnv)
      (encB := encPair encNat encNat))
    have hOff := (hOrB.natAdd (hG.natMul hN)).natAdd hC
    exact (hOff.prod ((PolyTimeLinSpace.const false).prod (PolyTimeLinSpace.const false))).of_fun_eq
      fun _ => rfl
  orDone := wlBackend_ptls.edgeDone
  orAns := wlBackend_ptls.edgeAns
  actOr := wlBackend_ptls.actEdge
  nextOr := wlBackend_ptls.nextEdge
  startWeight := by
    let encIn := encPair encWCEnv encNat
    have hE : PolyTimeLinSpace (fun p : WCEnv × ℕ => p.1) encIn encWCEnv := PolyTimeLinSpace.fst
    have hwB := (PolyTimeLinSpace.snd.comp
      (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp (PolyTimeLinSpace.fst.comp hE)
    have hwBase := (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd).comp
      (PolyTimeLinSpace.snd.comp hE)
    have hG : PolyTimeLinSpace (fun p : WCEnv × ℕ => p.2) encIn encNat := PolyTimeLinSpace.snd
    exact (wordReadStart_ptls.comp ((hwBase.natAdd (hG.natMul hwB)).prod hwB)).of_fun_eq
      fun _ => rfl
  weightDone := wordReadDone_ptls
  weightAns := wordReadAns_ptls
  actWeight := wordReadAct_ptls
  nextWeight := wordReadNext_ptls

/-! ### 4. Deterministic Execution Specs for `wcBackend` on `I.encodeBits` -/

/-- Exact execution of `wcBackend`'s init phase on `I.encodeBits`. -/
theorem wcInit_run_valid (I : WeightedCircuitInst) (subSmax PosMax B : ℕ)
    (hB : 48 * (Nat.log2 B + 1) + 48 ≤ subSmax)
    (hPos : I.headerBits.length ≤ PosMax)
    (hB_hlen : I.headerBits.length ≤ B) (hB_9 : 9 ≤ B)
    (hB_pow : 2 * (I.numGates + I.bitsN + I.maxLayer + I.bitsLay + I.targetLayer + I.evalMode +
      I.targetGate + I.targetW + I.wBits + 1) ≤ B) :
    let hlen := I.headerBits.length
    let orBase := hlen + I.numGates * I.gateStride
    let wtBase := orBase + I.numGates * I.numGates
    ∃ s1, DetSubRun encWLInitState wlInitDone wlInitAct wlInitNext I.encodeBits subSmax PosMax
        hlen wlInitStart s1 ∧
      wlInitOk s1 = true ∧
      wcInitParams s1 =
        ((I.numGates, I.bitsN, I.targetLayer, I.evalMode, I.targetGate, I.targetW),
          ((I.numGates, I.bitsN, I.bitsLay, I.wBits), (hlen, orBase, wtBase))) := by
  intro hlen orBase wtBase
  have hLenEq : I.headerBits.length =
      (frame (encNat I.numGates)).length + (frame (encNat I.bitsN)).length +
      (frame (encNat I.maxLayer)).length + (frame (encNat I.bitsLay)).length +
      (frame (encNat I.targetLayer)).length + (frame (encNat I.evalMode)).length +
      (frame (encNat I.targetGate)).length + (frame (encNat I.targetW)).length +
      (frame (encNat I.wBits)).length + (frame (encNat 0)).length := by
    simp only [WeightedCircuitInst.headerBits, List.length_append]
  have hInEq : I.encodeBits =
      frame (encNat I.numGates) ++ frame (encNat I.bitsN) ++ frame (encNat I.maxLayer) ++
      frame (encNat I.bitsLay) ++ frame (encNat I.targetLayer) ++ frame (encNat I.evalMode) ++
      frame (encNat I.targetGate) ++ frame (encNat I.targetW) ++ frame (encNat I.wBits) ++
      frame (encNat 0) ++ (I.gateBits ++ I.orBits ++ I.weightBits) := by
    simp only [WeightedCircuitInst.encodeBits, WeightedCircuitInst.headerBits, List.append_assoc]
  dsimp only [hlen, orBase, wtBase]
  generalize hH : I.headerBits.length = hlen0 at hPos hB_hlen hLenEq ⊢
  have hrun := wlInit_run_10 I.encodeBits (I.gateBits ++ I.orBits ++ I.weightBits) subSmax PosMax B
    hlen0 I.numGates I.bitsN I.maxLayer I.bitsLay I.targetLayer I.evalMode I.targetGate I.targetW
    I.wBits 0 hB hB_9 hInEq hLenEq hPos hB_hlen (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨_, hrun, rfl, by simp [wcInitParams, WeightedCircuitInst.gateStride]⟩

private theorem wcGate_lift_wordRead (input : List Bool) {subGMax subWrMax PosMax t rem : ℕ}
    {st gB bN bL gl gt gc1 gc2 : ℕ} {wr0 wr1 : WordReadState} {sEnd : WCGateState}
    (hst : st < 4)
    (hwr : DetSubRun encWordReadState wordReadDone wordReadAct wordReadNext input subWrMax PosMax
      t wr0 wr1)
    (hSz : ∀ wr, (encWordReadState wr).length ≤ subWrMax →
      (encWCGateState ((st, gB, bN, bL), (gl, gt, gc1, gc2), wr)).length ≤ subGMax)
    (hCont : DetSubRun encWCGateState wcGateDone wcGateAct wcGateNext input subGMax PosMax rem
      ((st, gB, bN, bL), (gl, gt, gc1, gc2), wr1) sEnd) :
    DetSubRun encWCGateState wcGateDone wcGateAct wcGateNext input subGMax PosMax (t + rem)
      ((st, gB, bN, bL), (gl, gt, gc1, gc2), wr0) sEnd := by
  induction t generalizing wr0 with
  | zero =>
    rw [DetSubRun.zero_iff] at hwr; rcases hwr with ⟨_, rfl, _⟩; simpa using hCont
  | succ t ih =>
    rw [DetSubRun.succ_iff] at hwr
    obtain ⟨hl, hrest⟩ := hwr
    cases hd : wordReadDone wr0
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hrest
      have hnot4 : ¬ 4 ≤ st := by omega
      have hdn : wcGateDone ((st, gB, bN, bL), (gl, gt, gc1, gc2), wr0) = false := by
        simp [wcGateDone, hnot4]
      have hact : wcGateAct ((st, gB, bN, bL), (gl, gt, gc1, gc2), wr0) = wordReadAct wr0 := by
        simp [wcGateAct, hnot4, hd]
      have hnxt : ∀ rep, wcGateNext (((st, gB, bN, bL), (gl, gt, gc1, gc2), wr0), rep) =
          ((st, gB, bN, bL), (gl, gt, gc1, gc2), wordReadNext (wr0, rep)) := fun rep => by
        simp [wcGateNext, hnot4, hd]
      rw [show t + 1 + rem = (t + rem) + 1 by omega]
      cases ha : wordReadAct wr0 with
      | nop =>
        simp only [ha] at hrest
        exact DetSubRun.of_nop (hSz wr0 hl) hdn (hact.trans ha) (by rw [hnxt]; exact ih hrest)
      | readInput pos =>
        simp only [ha] at hrest
        exact DetSubRun.of_readInput (hSz wr0 hl) hdn (hact.trans ha) hrest.1
          (by rw [hnxt]; exact ih hrest.2)
      | emitAccept | emitReject | branch | push _ | pop => simp only [ha] at hrest
    · simp only [hd, ↓reduceIte] at hrest; subst hrest
      exact hCont.mono (Nat.le_add_left rem (t + 1))

private theorem length_encWCGateState_le {st gB bN bL gl gt gc1 gc2 B : ℕ}
    {wr : WordReadState} {subWrMax : ℕ}
    (h1 : st ≤ B) (h2 : gB ≤ B) (h3 : bN ≤ B) (h4 : bL ≤ B)
    (h5 : gl ≤ B) (h6 : gt ≤ B) (h7 : gc1 ≤ B) (h8 : gc2 ≤ B)
    (hwr : (encWordReadState wr).length ≤ subWrMax) :
    (encWCGateState ((st, gB, bN, bL), (gl, gt, gc1, gc2), wr)).length ≤
      32 * (Nat.log2 B + 1) + 4 * subWrMax + 32 := by
  have hL : ∀ x ≤ B, (encNat x).length ≤ Nat.log2 B + 1 := fun x hx =>
    (length_encNat_le_of_le hx).trans (length_encNat_le_log2_succ B)
  have a1 := hL st h1; have a2 := hL gB h2; have a3 := hL bN h3; have a4 := hL bL h4
  have a5 := hL gl h5; have a6 := hL gt h6; have a7 := hL gc1 h7; have a8 := hL gc2 h8
  simp only [encWCGateState, length_encPair]
  omega

/-- Exact execution of `wcBackend.gateSub` on `I.encodeBits` for any gate `g : Fin I.numGates`. -/
theorem wcGate_run_valid (I : WeightedCircuitInst) {subGMax PosMax B : ℕ}
    (hB_base : I.headerBits.length + I.numGates * I.gateStride ≤ B)
    (hB_powN : 2 ^ I.bitsN ≤ B) (hB_powL : 2 ^ I.bitsLay ≤ B) (hB_8 : 8 ≤ B)
    (hPos : I.headerBits.length + I.numGates * I.gateStride ≤ PosMax)
    (hSubG : 160 * (Nat.log2 B + 1) + 160 ≤ subGMax)
    (g : Fin I.numGates) :
    let hlen := I.headerBits.length
    let env : WCEnv := ((I.numGates, I.bitsN, I.bitsLay, I.wBits),
      (hlen, hlen + I.numGates * I.gateStride,
        hlen + I.numGates * I.gateStride + I.numGates * I.numGates))
    ∃ sG1, DetSubRun encWCGateState wcGateDone wcGateAct wcGateNext I.encodeBits subGMax PosMax
        (I.gateStride + 4) (wcGateStart (env, g.val)) sG1 ∧
      wcGateAns sG1 = gateKindTuple I.toCircuit g := by
  intro hlen env
  set subWrMax := 16 * (Nat.log2 B + 1) + 16
  set gB := hlen + g.val * I.gateStride
  have hgB_end : gB + I.gateStride ≤ hlen + I.numGates * I.gateStride := by
    dsimp only [gB]
    have h1 : (g.val + 1) * I.gateStride = g.val * I.gateStride + I.gateStride := by ring
    have h2 : (g.val + 1) * I.gateStride ≤ I.numGates * I.gateStride :=
      Nat.mul_le_mul_right _ g.isLt
    omega
  have hgB_le : gB ≤ B := (Nat.le_add_right gB I.gateStride).trans (hgB_end.trans hB_base)
  have hbN_le : I.bitsN ≤ B := Nat.lt_two_pow_self.le.trans hB_powN
  have hbL_le : I.bitsLay ≤ B := Nat.lt_two_pow_self.le.trans hB_powL
  have hSubG' : 32 * (Nat.log2 B + 1) + 4 * subWrMax + 32 ≤ subGMax := by
    dsimp only [subWrMax]; omega
  obtain ⟨rest, hdrop⟩ := I.encodeBits_drop_gate g.isLt
  rcases hgt : gateKindTuple I.toCircuit g with ⟨gl, gt, gc1, gc2⟩
  obtain ⟨hgl', hgt', hgc1', hgc2'⟩ := gateKindTuple_bounds I.toCircuit g hgt
  have hglLt : gl < 2 ^ I.bitsLay := hgl' ▸ (I.hlayer g).trans_lt I.maxLayer_lt_pow_bitsLay
  have hgtLt : gt < 2 ^ 3 := by omega
  have hgc1Lt : gc1 < 2 ^ I.bitsN := hgc1'.trans I.numGates_lt_pow_bitsN
  have hgc2Lt : gc2 < 2 ^ I.bitsN := hgc2'.trans I.numGates_lt_pow_bitsN
  unfold WeightedCircuitInst.gateRecordBits at hdrop
  simp only [g.isLt, ↓reduceDIte, hgt, List.append_assoc] at hdrop
  have hdropApp : ∀ (a b : List Bool) (n : ℕ), a.length = n → (a ++ b).drop n = b := by
    intro a b n h; subst h; exact List.drop_left
  have hdrop0 : I.encodeBits.drop gB = encodeHashWord I.bitsLay gl ++
      (encodeHashWord 3 gt ++ encodeHashWord I.bitsN gc1 ++
        encodeHashWord I.bitsN gc2 ++ rest) := by
    simpa only [gB, hlen, List.append_assoc] using hdrop
  have hdrop1 : I.encodeBits.drop (gB + I.bitsLay) = encodeHashWord 3 gt ++
      (encodeHashWord I.bitsN gc1 ++ (encodeHashWord I.bitsN gc2 ++ rest)) := by
    rw [← List.drop_drop, hdrop0, hdropApp _ _ _ (length_encodeHashWord _ _)]
    simp only [List.append_assoc]
  have hdrop2 : I.encodeBits.drop (gB + I.bitsLay + 3) = encodeHashWord I.bitsN gc1 ++
      (encodeHashWord I.bitsN gc2 ++ rest) := by
    rw [← List.drop_drop, hdrop1, hdropApp _ _ _ (length_encodeHashWord _ _)]
  have hdrop3 : I.encodeBits.drop (gB + I.bitsLay + 3 + I.bitsN) =
      encodeHashWord I.bitsN gc2 ++ rest := by
    rw [← List.drop_drop, hdrop2, hdropApp _ _ _ (length_encodeHashWord _ _)]
  have hstEq : I.gateStride = I.bitsLay + 3 + I.bitsN + I.bitsN := by
    unfold WeightedCircuitInst.gateStride; omega
  have hWR : ∀ (off tot val : ℕ) (rst : List Bool),
      I.encodeBits.drop off = encodeHashWord tot val ++ rst →
      val < 2 ^ tot → off + tot ≤ PosMax → off + tot ≤ B → 2 ^ tot ≤ B →
      ∃ wr, DetSubRun encWordReadState wordReadDone wordReadAct wordReadNext I.encodeBits
        subWrMax PosMax tot (wordReadStart off tot) wr ∧ wordReadAns wr = val := by
    intro off tot val rst hdr hlt hP hB1 hB2
    exact wordRead_run_encodeHashWord I.encodeBits rst off tot val subWrMax PosMax hdr hlt hP
      fun bit hbit v hv => length_encWordReadState_le
        ((Nat.le_add_right off tot).trans hB1) (hbit.trans (Nat.lt_two_pow_self.le.trans hB2))
        (Nat.lt_two_pow_self.le.trans hB2)
        (hv.le.trans ((Nat.pow_le_pow_right two_pos hbit).trans hB2))
        ((Nat.pow_le_pow_right two_pos hbit).trans hB2)
  obtain ⟨wr0, hwr0, hans0⟩ := hWR gB I.bitsLay gl _ hdrop0 hglLt (by omega) (by omega) hB_powL
  obtain ⟨wr1, hwr1, hans1⟩ := hWR (gB + I.bitsLay) 3 gt _ hdrop1 hgtLt (by omega) (by omega) hB_8
  obtain ⟨wr2, hwr2, hans2⟩ := hWR (gB + I.bitsLay + 3) I.bitsN gc1 _ hdrop2 hgc1Lt
    (by omega) (by omega) hB_powN
  obtain ⟨wr3, hwr3, hans3⟩ := hWR (gB + I.bitsLay + 3 + I.bitsN) I.bitsN gc2 _ hdrop3 hgc2Lt
    (by omega) (by omega) hB_powN
  obtain ⟨hd0, hl0⟩ := CDCCtx.detSubRun_end_len hwr0
  obtain ⟨hd1, hl1⟩ := CDCCtx.detSubRun_end_len hwr1
  obtain ⟨hd2, hl2⟩ := CDCCtx.detSubRun_end_len hwr2
  obtain ⟨hd3, hl3⟩ := CDCCtx.detSubRun_end_len hwr3
  set sEnd : WCGateState := ((4, gB, I.bitsN, I.bitsLay), (gl, gt, gc1, gc2), wr3)
  have hmkSz : ∀ st' gl' gt' gc1' gc2' wr', st' ≤ 4 → gl' ≤ B → gt' ≤ B → gc1' ≤ B → gc2' ≤ B →
      (encWordReadState wr').length ≤ subWrMax →
      (encWCGateState ((st', gB, I.bitsN, I.bitsLay), (gl', gt', gc1', gc2'), wr')).length ≤
        subGMax := fun st' gl' gt' gc1' gc2' wr' hst h1 h2 h3 h4 hwr =>
    (length_encWCGateState_le (hst.trans (by omega)) hgB_le hbN_le hbL_le h1 h2 h3 h4 hwr).trans
      hSubG'
  have hEnd : DetSubRun encWCGateState wcGateDone wcGateAct wcGateNext I.encodeBits subGMax PosMax
      0 sEnd sEnd :=
    ⟨rfl, rfl, hmkSz 4 gl gt gc1 gc2 wr3 le_rfl (hglLt.le.trans hB_powL)
      (hgtLt.le.trans hB_8) (hgc1Lt.le.trans hB_powN) (hgc2Lt.le.trans hB_powN) hl3⟩
  have hStep3 : DetSubRun encWCGateState wcGateDone wcGateAct wcGateNext I.encodeBits subGMax PosMax
      (I.bitsN + 1) ((3, gB, I.bitsN, I.bitsLay), (gl, gt, gc1, 0),
        wordReadStart (gB + I.bitsLay + 3 + I.bitsN) I.bitsN) sEnd :=
    wcGate_lift_wordRead I.encodeBits (by omega) hwr3
      (fun wr hwr => hmkSz 3 gl gt gc1 0 wr (by omega) (hglLt.le.trans hB_powL)
        (hgtLt.le.trans hB_8) (hgc1Lt.le.trans hB_powN) (Nat.zero_le _) hwr)
      (DetSubRun.of_nop (hmkSz 3 gl gt gc1 0 wr3 (by omega) (hglLt.le.trans hB_powL)
        (hgtLt.le.trans hB_8) (hgc1Lt.le.trans hB_powN) (Nat.zero_le _) hl3)
        rfl (by simp [wcGateAct, hd3]) (by simpa [wcGateNext, hd3, hans3] using hEnd))
  have hStep2 : DetSubRun encWCGateState wcGateDone wcGateAct wcGateNext I.encodeBits subGMax PosMax
      (I.bitsN + (I.bitsN + 1 + 1)) ((2, gB, I.bitsN, I.bitsLay), (gl, gt, 0, 0),
        wordReadStart (gB + I.bitsLay + 3) I.bitsN) sEnd :=
    wcGate_lift_wordRead I.encodeBits (by omega) hwr2
      (fun wr hwr => hmkSz 2 gl gt 0 0 wr (by omega) (hglLt.le.trans hB_powL)
        (hgtLt.le.trans hB_8) (Nat.zero_le _) (Nat.zero_le _) hwr)
      (DetSubRun.of_nop (hmkSz 2 gl gt 0 0 wr2 (by omega) (hglLt.le.trans hB_powL)
        (hgtLt.le.trans hB_8) (Nat.zero_le _) (Nat.zero_le _) hl2)
        rfl (by simp [wcGateAct, hd2]) (by simpa [wcGateNext, hd2, hans2] using hStep3))
  have hStep1 : DetSubRun encWCGateState wcGateDone wcGateAct wcGateNext I.encodeBits subGMax PosMax
      (3 + (I.bitsN + (I.bitsN + 1 + 1) + 1)) ((1, gB, I.bitsN, I.bitsLay), (gl, 0, 0, 0),
        wordReadStart (gB + I.bitsLay) 3) sEnd :=
    wcGate_lift_wordRead I.encodeBits (by omega) hwr1
      (fun wr hwr => hmkSz 1 gl 0 0 0 wr (by omega) (hglLt.le.trans hB_powL)
        (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hwr)
      (DetSubRun.of_nop (hmkSz 1 gl 0 0 0 wr1 (by omega) (hglLt.le.trans hB_powL)
        (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hl1)
        rfl (by simp [wcGateAct, hd1]) (by simpa [wcGateNext, hd1, hans1] using hStep2))
  have hStep0 : DetSubRun encWCGateState wcGateDone wcGateAct wcGateNext I.encodeBits subGMax PosMax
      (I.bitsLay + (3 + (I.bitsN + (I.bitsN + 1 + 1) + 1) + 1))
      ((0, gB, I.bitsN, I.bitsLay), (0, 0, 0, 0), wordReadStart gB I.bitsLay) sEnd :=
    wcGate_lift_wordRead I.encodeBits (by omega) hwr0
      (fun wr hwr => hmkSz 0 0 0 0 0 wr (by omega) (Nat.zero_le _) (Nat.zero_le _)
        (Nat.zero_le _) (Nat.zero_le _) hwr)
      (DetSubRun.of_nop (hmkSz 0 0 0 0 0 wr0 (by omega) (Nat.zero_le _) (Nat.zero_le _)
        (Nat.zero_le _) (Nat.zero_le _) hl0)
        rfl (by simp [wcGateAct, hd0]) (by simpa [wcGateNext, hd0, hans0] using hStep1))
  have hsteps : I.bitsLay + (3 + (I.bitsN + (I.bitsN + 1 + 1) + 1) + 1) = I.gateStride + 4 := by
    omega
  rw [hsteps] at hStep0
  exact ⟨sEnd, hStep0, rfl⟩

/-- Exact 1-step execution of `wcBackend.orSub` on `I.encodeBits`. -/
theorem wcOr_run_valid (I : WeightedCircuitInst) {subOMax PosMax B : ℕ}
    (hB_or : I.headerBits.length + I.numGates * I.gateStride + I.numGates * I.numGates ≤ B)
    (hPos : I.headerBits.length + I.numGates * I.gateStride + I.numGates * I.numGates ≤ PosMax)
    (hSubO : 8 * (Nat.log2 B + 1) + 8 ≤ subOMax) (g c : Fin I.numGates) :
    let hlen := I.headerBits.length
    let env : WCEnv := ((I.numGates, I.bitsN, I.bitsLay, I.wBits),
      (hlen, hlen + I.numGates * I.gateStride,
        hlen + I.numGates * I.gateStride + I.numGates * I.numGates))
    ∃ sO1, DetSubRun encWLEdgeState wcBackend.orDone wcBackend.actOr wcBackend.nextOr
        I.encodeBits subOMax PosMax 1 (wcBackend.startOr (env, g.val, c.val)) sO1 ∧
      (wcBackend.orAns sO1 = true ↔ I.toCircuit.orChild g c) := by
  intro hlen env
  set pos := hlen + I.numGates * I.gateStride + g.val * I.numGates + c.val
  have hposLt : pos < hlen + I.numGates * I.gateStride + I.numGates * I.numGates := by
    dsimp only [pos]
    have h1 : (g.val + 1) * I.numGates = g.val * I.numGates + I.numGates := by ring
    have h2 : (g.val + 1) * I.numGates ≤ I.numGates * I.numGates := Nat.mul_le_mul_right _ g.isLt
    have := c.isLt; omega
  have hsz : ∀ b1 b2 : Bool, (encWLEdgeState (pos, b1, b2)).length ≤ subOMax := fun b1 b2 => by
    have hp := (length_encNat_le_of_le (hposLt.le.trans hB_or)).trans (length_encNat_le_log2_succ B)
    simp only [encWLEdgeState_apply, length_encPair, encBool_apply, List.length_singleton]
    omega
  refine ⟨(pos, true, I.orChild g c), ?_, Iff.rfl⟩
  refine DetSubRun.of_readInput (pos := pos) (hsz false false) rfl rfl (by omega) ?_
  have hget := I.encodeBits_getElem?_or g.isLt c.isLt
  rw [hget]
  exact ⟨rfl, by simp [wcBackend, wlBackend_nextEdge, pos, env], hsz true (I.orChild g c)⟩

end WCBackend

end Papers.arxiv_2512_09374
