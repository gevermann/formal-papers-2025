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
public import Papers.arxiv_2504_06433.QuantumCircuits
public import Papers.arxiv_2504_06433.StateSeparation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Basic

/-!
# Controlled-Phase Circuit Pruning, Target Invariance, and Input Subsystem Embedding

Formalizes auxiliary circuit transformation, target-wire invariance, and input-register embedding
infrastructure used for Section 6 of
`main.tex` (`arXiv:2504.06433v1`):

1. **Single-Qubit Phase Gates & Unit-Phase Pruning**:
   - `gatePhase`: diagonal $1$-qubit phase gate $\mathrm{diag}(1, \eta)$ for $\|\eta\| = 1$,
     identifying $1$-qubit controlled-phase gates `cPhaseGate η {j}` with
     `singleQubitOp j (gatePhase η hη)`.
   - `CPhaseLayer.erase`, `CPhaseLayer.pruneUnitPhases`, and `CPhaseQACCircuit.pruneUnitPhases`:
     removing identity gates ($\eta = 1$) without changing `cPhaseQacEval`.
   - `CPhaseQACCircuit.IsPassThrough` and bridge `qac_isPassThrough_iff_toCPhase`.
2. **Commutation, Erase-Zero Invariance, and Target Coordinate Invariance**:
   - Splitting `singleQubitLayerOp` at qubit $0$ (`singleQubitLayerOp_eq_singleQubitOp_comp_erase`),
     commutation with `singleQubitOp 0 U`, and norm-preserving action on `Finset.univ.erase 0`
     (`eraseZeroSingleLayerOp`, `eraseZeroCPhaseLayerOp`).
   - `eq_of_ketTensorUniv_singleton_eq_singleQubitOp`: target coordinate invariance lemma ruling out
     distinct computational basis outputs on qubit $0$ when the target wire only undergoes a fixed
     $1$-qubit unitary $V$.
3. **Pure-Parity Linearity & Subsystem Input Embedding**:
   - `cPhase_alphaComputes_parityBool_pureParity`: pure-parity linearity for `CPhaseQACCircuit`.
   - `embedInputState`: norm-preserving, parity-preserving embedding of a subsystem input state
     $\psi_R$ on $R \subseteq \{1, \dots, n\}$ into `QuantumInformation.QubitSpace n` with
     bipartite tensor-product decompositions of `circuitInitState`.

## Source correspondence

- `main.tex` (`arXiv:2504.06433v1`): Section 6 and Remark 6.11 (generalization to
  controlled-phase gates $G_\eta$).

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2504_06433

private lemma sum_bool {α : Type*} [AddCommMonoid α] (f : Bool → α) :
    (∑ b : Bool, f b) = f false + f true := by
  rw [Fintype.sum_bool, add_comm]

private lemma star_mul_self_eq_one {η : ℂ} (hη : ‖η‖ = 1) : starRingEnd ℂ η * η = 1 := by
  have h1 : η * starRingEnd ℂ η = ((Complex.normSq η : ℝ) : ℂ) := Complex.mul_conj η
  have h2 : Complex.normSq η = ‖η‖ ^ 2 := Complex.normSq_eq_norm_sq η
  rw [h2, hη, one_pow, Complex.ofReal_one] at h1
  simpa [mul_comm] using h1

section DefinitionalBridges

lemma CPhaseQACCircuit.cPhaseQacEval_zero {r : ℕ} (C : CPhaseQACCircuit 0 r) :
    C.cPhaseQacEval = singleQubitLayerOp (C.singleLayers 0) :=
  rfl

lemma CPhaseQACCircuit.cPhaseQacEval_succ {d r : ℕ} (C : CPhaseQACCircuit (d + 1) r) :
    C.cPhaseQacEval =
      C.tail.cPhaseQacEval ∘ₗ (C.cPhaseLayers 0).op ∘ₗ singleQubitLayerOp (C.singleLayers 0) :=
  rfl

lemma CPhaseQACCircuit.cPhaseQacEval_one {r : ℕ} (C : CPhaseQACCircuit 1 r) :
    C.cPhaseQacEval =
      singleQubitLayerOp (C.singleLayers 1) ∘ₗ (C.cPhaseLayers 0).op ∘ₗ
        singleQubitLayerOp (C.singleLayers 0) :=
  rfl

lemma CPhaseQACCircuit.cPhaseQacEval_two {r : ℕ} (C : CPhaseQACCircuit 2 r) :
    C.cPhaseQacEval =
      singleQubitLayerOp (C.singleLayers 2) ∘ₗ (C.cPhaseLayers 1).op ∘ₗ
        singleQubitLayerOp (C.singleLayers 1) ∘ₗ (C.cPhaseLayers 0).op ∘ₗ
        singleQubitLayerOp (C.singleLayers 0) :=
  rfl

/-- Split evaluation of a depth-$(d + 1)$ `CPhaseQACCircuit` into its depth-$d$ prefix, layer
$d + 1$, and final single-qubit layer $d + 3/2$. -/
theorem CPhaseQACCircuit.cPhaseQacEval_initPrefix :
    ∀ {d r : ℕ} (C : CPhaseQACCircuit (d + 1) r),
      C.cPhaseQacEval =
        singleQubitLayerOp (C.singleLayers ⟨d + 1, Nat.lt_succ_self (d + 1)⟩) ∘ₗ
          (C.cPhaseLayers ⟨d, Nat.lt_succ_self d⟩).op ∘ₗ C.initPrefix.cPhaseQacEval
  | 0, _, _ => rfl
  | _ + 1, _, C => by
      rw [CPhaseQACCircuit.cPhaseQacEval_succ, CPhaseQACCircuit.cPhaseQacEval_initPrefix C.tail]
      have htail_prefix : C.tail.initPrefix = C.initPrefix.tail := rfl
      rw [htail_prefix]
      simp only [LinearMap.comp_assoc]
      rfl

lemma cPhaseAlphaComputes_iff {d n m : ℕ} (C : CPhaseQACCircuit d (1 + n + m))
    (f : (Fin n → Bool) → Bool) (α : QuantumInformation.QubitSpace m) :
    CPhaseAlphaComputes C f α ↔
      QuantumInformation.IsNormalizedState α ∧
      ∀ x : Fin n → Bool, ∃ φ : SubQubitSpace (Finset.univ.erase (0 : Fin (1 + n + m))),
        C.cPhaseQacEval (circuitInitState false (QuantumInformation.ket x) α) = ketTensorUniv
            (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase 0 Finset.univ))
            (Finset.insert_erase (Finset.mem_univ 0))
            (subKet {0} (fun _ ↦ f x))
            φ :=
  Iff.rfl

lemma alphaComputes_iff_cPhase {d n m : ℕ} (C : QACCircuit d (1 + n + m))
    (f : (Fin n → Bool) → Bool) (α : QuantumInformation.QubitSpace m) :
    AlphaComputes C f α ↔ CPhaseAlphaComputes C.toCPhaseQACCircuit f α :=
  Iff.rfl

lemma weaklyComputes_iff_cPhase {d n m : ℕ} (C : QACCircuit d (1 + n + m))
    (f : (Fin n → Bool) → Bool) :
    WeaklyComputes C f ↔ CPhaseWeaklyComputes C.toCPhaseQACCircuit f :=
  Iff.rfl

end DefinitionalBridges

/-! ### Section 1: Single-Qubit Phase Gates and Unit-Phase Pruning -/

section PhaseGatesAndPruning

/-- Single-qubit diagonal phase gate $\mathrm{diag}(1, \eta)$ for a unit-modulus phase
$\eta \in \mathbb{C}$ ($\|\eta\| = 1$). -/
def gatePhase (η : ℂ) (hη : ‖η‖ = 1) : SingleQubitGate where
  mat := Matrix.of fun a b ↦
    match a, b with
    | false, false => 1
    | false, true => 0
    | true, false => 0
    | true, true => η
  unitary := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext a b
    cases a <;> cases b
    · simp [Matrix.mul_apply]
    · simp [Matrix.mul_apply]
    · simp [Matrix.mul_apply]
    · simpa [Matrix.mul_apply] using star_mul_self_eq_one hη

/-- Matrix entries of `gatePhase η hη`. -/
@[simp, grind =]
lemma gatePhase_mat (η : ℂ) (hη : ‖η‖ = 1) (a b : Bool) :
    (gatePhase η hη).mat a b =
      match a, b with
      | false, false => 1
      | false, true => 0
      | true, false => 0
      | true, true => η :=
  rfl

/-- A $1$-qubit controlled-phase gate `cPhaseGate η {j}` coincides with
`singleQubitOp j (gatePhase η hη)`. -/
lemma cPhaseGate_singleton {r : ℕ} (j : Fin r) {η : ℂ} (hη : ‖η‖ = 1) :
    cPhaseGate η {j} = singleQubitOp j (gatePhase η hη) := by
  ext ψ y
  rw [cPhaseGate_apply, singleQubitOp_apply, sum_bool]
  simp only [Finset.mem_singleton, forall_eq, gatePhase_mat]
  cases hy : y j
  · have hup : Function.update y j false = y := by rw [← hy, Function.update_eq_self]
    simp [hup]
  · have hup : Function.update y j true = y := by rw [← hy, Function.update_eq_self]
    simp [hup]

private def cPhaseLayerProd {r : ℕ} (G : Finset (Finset (Fin r)))
    (phase : Finset (Fin r) → ℂ) :
    QuantumInformation.QubitSpace r →ₗ[ℂ] QuantumInformation.QubitSpace r :=
  G.noncommProd (fun S ↦ cPhaseGate (phase S) S)
    (fun S₁ _ S₂ _ _ ↦ cPhaseGate_comm (phase S₁) (phase S₂) S₁ S₂)

private lemma cPhaseLayer_op_eq {r : ℕ} (L : CPhaseLayer r) :
    L.op = cPhaseLayerProd L.gates L.phase :=
  rfl

private lemma cPhaseLayerProd_empty {r : ℕ} (phase : Finset (Fin r) → ℂ) :
    cPhaseLayerProd ∅ phase = LinearMap.id :=
  Finset.noncommProd_empty _ _

private lemma cPhaseLayerProd_insert {r : ℕ} (G : Finset (Finset (Fin r)))
    (phase : Finset (Fin r) → ℂ) {S : Finset (Fin r)} (hS : S ∉ G) :
    cPhaseLayerProd (insert S G) phase = cPhaseGate (phase S) S ∘ₗ cPhaseLayerProd G phase :=
  Finset.noncommProd_insert_of_notMem _ _ _ _ hS

private lemma cPhaseLayerProd_union {r : ℕ} {G₁ G₂ : Finset (Finset (Fin r))}
    (hG : Disjoint G₁ G₂) (phase : Finset (Fin r) → ℂ) :
    cPhaseLayerProd (G₁ ∪ G₂) phase = cPhaseLayerProd G₁ phase ∘ₗ cPhaseLayerProd G₂ phase :=
  Finset.noncommProd_union_of_disjoint hG (fun S ↦ cPhaseGate (phase S) S)
    (fun S₁ _ S₂ _ _ ↦ cPhaseGate_comm (phase S₁) (phase S₂) S₁ S₂)

private lemma cPhaseLayerProd_comm_gate {r : ℕ} (G : Finset (Finset (Fin r)))
    (phase : Finset (Fin r) → ℂ) (η : ℂ) (S : Finset (Fin r)) :
    cPhaseGate η S ∘ₗ cPhaseLayerProd G phase = cPhaseLayerProd G phase ∘ₗ cPhaseGate η S :=
  Finset.noncommProd_commute _ _ _ _ fun T _ ↦
    show Commute (cPhaseGate η S) (cPhaseGate (phase T) T) from cPhaseGate_comm η (phase T) S T

/-- Remove gate $S$ from a `CPhaseLayer`. -/
def CPhaseLayer.erase {r : ℕ} (L : CPhaseLayer r) (S : Finset (Fin r)) : CPhaseLayer r where
  gates := L.gates.erase S
  phase := L.phase
  unitary := fun T hT ↦ L.unitary T (Finset.erase_subset S L.gates hT)
  disjoint := L.disjoint.mono (Finset.coe_erase S L.gates ▸ Set.sdiff_subset)
  nonempty := fun T hT ↦ L.nonempty T (Finset.erase_subset S L.gates hT)

@[simp, grind =]
lemma CPhaseLayer.erase_phase {r : ℕ} (L : CPhaseLayer r) (S T : Finset (Fin r)) :
    (L.erase S).phase T = L.phase T :=
  rfl

@[simp]
lemma CPhaseLayer.mem_erase_gates {r : ℕ} (L : CPhaseLayer r) (S T : Finset (Fin r)) :
    T ∈ (L.erase S).gates ↔ T ≠ S ∧ T ∈ L.gates :=
  Finset.mem_erase

/-- Adjoint (conjugate-phase) layer of a controlled-phase layer, replacing each phase $\eta$ with
$\overline{\eta}$. -/
def CPhaseLayer.adjoint {r : ℕ} (L : CPhaseLayer r) : CPhaseLayer r where
  gates := L.gates
  phase S := starRingEnd ℂ (L.phase S)
  unitary S hS := by simpa [Complex.norm_conj] using L.unitary S hS
  disjoint := L.disjoint
  nonempty := L.nonempty

@[simp, grind =]
lemma CPhaseLayer.adjoint_gates {r : ℕ} (L : CPhaseLayer r) :
    L.adjoint.gates = L.gates :=
  rfl

@[simp, grind =]
lemma CPhaseLayer.adjoint_phase {r : ℕ} (L : CPhaseLayer r) (S : Finset (Fin r)) :
    L.adjoint.phase S = starRingEnd ℂ (L.phase S) :=
  rfl

lemma cPhaseGate_adjoint_comp {r : ℕ} {η : ℂ} (hη : ‖η‖ = 1) (S : Finset (Fin r)) :
    cPhaseGate (starRingEnd ℂ η) S ∘ₗ cPhaseGate η S = LinearMap.id := by
  ext ψ z
  simp only [LinearMap.comp_apply, cPhaseGate_apply, LinearMap.id_apply]
  split_ifs with hz
  · rw [← mul_assoc, star_mul_self_eq_one hη, one_mul]
  · simp

lemma cPhaseGate_comp_adjoint {r : ℕ} {η : ℂ} (hη : ‖η‖ = 1) (S : Finset (Fin r)) :
    cPhaseGate η S ∘ₗ cPhaseGate (starRingEnd ℂ η) S = LinearMap.id := by
  rw [show cPhaseGate η S ∘ₗ cPhaseGate (starRingEnd ℂ η) S =
      cPhaseGate (starRingEnd ℂ η) S ∘ₗ cPhaseGate η S from cPhaseGate_comm η (starRingEnd ℂ η) S S]
  exact cPhaseGate_adjoint_comp hη S

private lemma cPhaseLayerProd_adjoint_comp {r : ℕ} (G : Finset (Finset (Fin r)))
    (phase : Finset (Fin r) → ℂ) (hη : ∀ S ∈ G, ‖phase S‖ = 1) :
    cPhaseLayerProd G (fun S ↦ starRingEnd ℂ (phase S)) ∘ₗ cPhaseLayerProd G phase =
      LinearMap.id := by
  induction G using Finset.induction with
  | empty => simp [cPhaseLayerProd_empty]
  | insert S G hS ih =>
      have hηS : ‖phase S‖ = 1 := hη S (Finset.mem_insert_self S G)
      have hηG : ∀ T ∈ G, ‖phase T‖ = 1 := fun T hT ↦ hη T (Finset.mem_insert_of_mem hT)
      rw [cPhaseLayerProd_insert G _ hS, cPhaseLayerProd_insert G _ hS]
      calc
        (cPhaseGate (starRingEnd ℂ (phase S)) S ∘ₗ
            cPhaseLayerProd G (fun T ↦ starRingEnd ℂ (phase T))) ∘ₗ
            (cPhaseGate (phase S) S ∘ₗ cPhaseLayerProd G phase)
            = cPhaseGate (starRingEnd ℂ (phase S)) S ∘ₗ
                (cPhaseLayerProd G (fun T ↦ starRingEnd ℂ (phase T)) ∘ₗ
                  cPhaseGate (phase S) S) ∘ₗ cPhaseLayerProd G phase := by
              simp only [LinearMap.comp_assoc]
        _ = cPhaseGate (starRingEnd ℂ (phase S)) S ∘ₗ
                (cPhaseGate (phase S) S ∘ₗ
                  cPhaseLayerProd G (fun T ↦ starRingEnd ℂ (phase T))) ∘ₗ
                cPhaseLayerProd G phase := by
              rw [(cPhaseLayerProd_comm_gate G _ (phase S) S).symm]
        _ = (cPhaseGate (starRingEnd ℂ (phase S)) S ∘ₗ cPhaseGate (phase S) S) ∘ₗ
                (cPhaseLayerProd G (fun T ↦ starRingEnd ℂ (phase T)) ∘ₗ
                  cPhaseLayerProd G phase) := by
              simp only [LinearMap.comp_assoc]
        _ = LinearMap.id := by
              rw [cPhaseGate_adjoint_comp hηS S, ih hηG, LinearMap.id_comp]

/-- Left inverse law for `CPhaseLayer.adjoint`. -/
@[simp]
lemma CPhaseLayer.adjoint_op_comp {r : ℕ} (L : CPhaseLayer r) :
    L.adjoint.op ∘ₗ L.op = LinearMap.id :=
  cPhaseLayerProd_adjoint_comp L.gates L.phase L.unitary

/-- Right inverse law for `CPhaseLayer.adjoint`. -/
@[simp]
lemma CPhaseLayer.op_adjoint_comp {r : ℕ} (L : CPhaseLayer r) :
    L.op ∘ₗ L.adjoint.op = LinearMap.id := by
  have hL : L.adjoint.adjoint = L := by
    cases L
    simp [CPhaseLayer.adjoint]
  simpa [hL] using L.adjoint.adjoint_op_comp

/-- Applying `L.op` never annihilates or creates zeros at computational basis coordinates. -/
lemma cPhaseLayer_op_apply_eq_zero_iff {r : ℕ} (L : CPhaseLayer r)
    (ψ : QuantumInformation.QubitSpace r) (z : Fin r → Bool) :
    (L.op ψ).ofLp z = 0 ↔ ψ.ofLp z = 0 := by
  have hgen : ∀ (G : Finset (Finset (Fin r))) (hη : ∀ S ∈ G, ‖L.phase S‖ = 1),
      (cPhaseLayerProd G L.phase ψ).ofLp z = 0 ↔ ψ.ofLp z = 0 := by
    intro G hη
    induction G using Finset.induction with
    | empty => simp [cPhaseLayerProd_empty]
    | insert S G hS ih =>
        rw [cPhaseLayerProd_insert G L.phase hS, LinearMap.comp_apply, cPhaseGate_apply]
        have hnz : (if ∀ j ∈ S, z j = true then L.phase S else 1) ≠ 0 := by
          split_ifs
          · have h1 := hη S (Finset.mem_insert_self S G)
            intro h0
            rw [h0, norm_zero] at h1
            exact zero_ne_one h1
          · exact one_ne_zero
        rw [mul_eq_zero, or_iff_right hnz]
        exact ih fun T hT ↦ hη T (Finset.mem_insert_of_mem hT)
  exact hgen L.gates L.unitary

private lemma cPhaseLayer_ext {r : ℕ} {L₁ L₂ : CPhaseLayer r}
    (hg : L₁.gates = L₂.gates) (hp : ∀ S ∈ L₁.gates, L₁.phase S = L₂.phase S) :
    L₁.op = L₂.op := by
  rw [cPhaseLayer_op_eq, cPhaseLayer_op_eq, cPhaseLayerProd, cPhaseLayerProd]
  exact Finset.noncommProd_congr hg (fun S hS ↦ by rw [hp S (hg ▸ hS)]) _

/-- If `cPhaseGate (L.phase S) S` acts as the identity on $\psi$, then erasing $S$ from `L`
leaves `L.op ψ` unchanged. -/
theorem CPhaseLayer.op_eq_erase_of_cPhaseGate_eq_self {r : ℕ} (L : CPhaseLayer r)
    {S : Finset (Fin r)} {ψ : QuantumInformation.QubitSpace r}
    (hψ : cPhaseGate (L.phase S) S ψ = ψ) :
    L.op ψ = (L.erase S).op ψ := by
  by_cases hS : S ∈ L.gates
  · have hgates : insert S (L.erase S).gates = L.gates := Finset.insert_erase hS
    have hop1 : L.op = cPhaseLayerProd (insert S (L.erase S).gates) L.phase := by
      rw [cPhaseLayer_op_eq, hgates]
    have hop2 : (L.erase S).op = cPhaseLayerProd (L.erase S).gates L.phase := rfl
    have hnotmem : S ∉ (L.erase S).gates := Finset.notMem_erase S L.gates
    have hcomm := cPhaseLayerProd_comm_gate (L.erase S).gates L.phase (L.phase S) S
    rw [hop1, cPhaseLayerProd_insert (L.erase S).gates L.phase hnotmem, hcomm,
      LinearMap.comp_apply, hψ, ← hop2]
  · have herase : (L.erase S).gates = L.gates := Finset.erase_eq_self.mpr hS
    exact DFunLike.congr_fun (cPhaseLayer_ext herase fun _ _ ↦ rfl).symm ψ

lemma CPhaseLayer.op_erase_of_notMem {r : ℕ} (L : CPhaseLayer r) {S : Finset (Fin r)}
    (hS : S ∉ L.gates) : (L.erase S).op = L.op :=
  cPhaseLayer_ext (Finset.erase_eq_self.mpr hS) fun _ _ ↦ rfl

private lemma cPhaseGate_one {r : ℕ} (S : Finset (Fin r)) :
    cPhaseGate 1 S = LinearMap.id := by
  ext ψ x
  simp [cPhaseGate_apply]

/-- Prune trivial unit-phase gates ($\eta = 1$) from a `CPhaseLayer`. -/
noncomputable def CPhaseLayer.pruneUnitPhases {r : ℕ} (L : CPhaseLayer r) : CPhaseLayer r where
  gates := by classical exact L.gates.filter (fun S ↦ L.phase S ≠ 1)
  phase := L.phase
  unitary := fun S hS ↦ by
    classical
    exact L.unitary S (Finset.filter_subset _ L.gates hS)
  disjoint := by
    classical
    exact L.disjoint.mono (fun S hS ↦ (Finset.mem_filter.mp hS).1)
  nonempty := fun S hS ↦ by
    classical
    exact L.nonempty S (Finset.filter_subset _ L.gates hS)

@[simp, grind =]
lemma CPhaseLayer.pruneUnitPhases_phase {r : ℕ} (L : CPhaseLayer r) (S : Finset (Fin r)) :
    L.pruneUnitPhases.phase S = L.phase S :=
  rfl

@[simp]
lemma CPhaseLayer.mem_pruneUnitPhases_gates {r : ℕ} (L : CPhaseLayer r) (S : Finset (Fin r)) :
    S ∈ L.pruneUnitPhases.gates ↔ S ∈ L.gates ∧ L.phase S ≠ 1 := by
  classical
  change S ∈ L.gates.filter (fun T ↦ L.phase T ≠ 1) ↔ _
  exact Finset.mem_filter

private lemma cPhaseLayerProd_filter_ne_one {r : ℕ} (G : Finset (Finset (Fin r)))
    (phase : Finset (Fin r) → ℂ) [DecidablePred (fun S ↦ phase S ≠ 1)] :
    cPhaseLayerProd (G.filter (fun S ↦ phase S ≠ 1)) phase = cPhaseLayerProd G phase := by
  induction G using Finset.induction with
  | empty => simp [cPhaseLayerProd_empty]
  | insert S G hS ih =>
      rw [cPhaseLayerProd_insert G phase hS]
      by_cases hp : phase S = 1
      · have hfilt :
            (insert S G).filter (fun T ↦ phase T ≠ 1) = G.filter (fun T ↦ phase T ≠ 1) := by
          ext T
          by_cases hT : T = S <;> simp [hT, hp]
        rw [hfilt, ih, hp, cPhaseGate_one, LinearMap.id_comp]
      · have hfilt :
            (insert S G).filter (fun T ↦ phase T ≠ 1) =
              insert S (G.filter (fun T ↦ phase T ≠ 1)) := by
          ext T
          by_cases hT : T = S <;> simp [hT, hp]
        have hS' : S ∉ G.filter (fun T ↦ phase T ≠ 1) := fun h ↦ hS (Finset.mem_filter.mp h).1
        rw [hfilt, cPhaseLayerProd_insert _ phase hS', ih]

/-- Pruning unit-phase gates from a `CPhaseLayer` preserves `L.op`. -/
theorem CPhaseLayer.pruneUnitPhases_op {r : ℕ} (L : CPhaseLayer r) :
    L.pruneUnitPhases.op = L.op := by
  classical
  have hg : L.pruneUnitPhases.gates = L.gates.filter (fun S ↦ L.phase S ≠ 1) := by
    ext S
    simp [CPhaseLayer.pruneUnitPhases]
  have hop1 : L.pruneUnitPhases.op = cPhaseLayerProd L.pruneUnitPhases.gates L.phase := rfl
  rw [hop1, hg, cPhaseLayerProd_filter_ne_one L.gates L.phase, ← cPhaseLayer_op_eq]

/-- Prune trivial unit-phase gates ($\eta = 1$) from every layer of a `CPhaseQACCircuit`. -/
noncomputable def CPhaseQACCircuit.pruneUnitPhases {d r : ℕ} (C : CPhaseQACCircuit d r) :
    CPhaseQACCircuit d r where
  singleLayers := C.singleLayers
  cPhaseLayers := fun ℓ ↦ (C.cPhaseLayers ℓ).pruneUnitPhases

@[simp, grind =]
lemma CPhaseQACCircuit.pruneUnitPhases_singleLayers {d r : ℕ} (C : CPhaseQACCircuit d r)
    (i : Fin (d + 1)) :
    C.pruneUnitPhases.singleLayers i = C.singleLayers i :=
  rfl

@[simp, grind =]
lemma CPhaseQACCircuit.pruneUnitPhases_cPhaseLayers {d r : ℕ} (C : CPhaseQACCircuit d r)
    (i : Fin d) :
    C.pruneUnitPhases.cPhaseLayers i = (C.cPhaseLayers i).pruneUnitPhases :=
  rfl

/-- Pruning unit-phase gates from a `CPhaseQACCircuit` preserves `cPhaseQacEval`. -/
theorem CPhaseQACCircuit.pruneUnitPhases_cPhaseQacEval :
    ∀ {d r : ℕ} (C : CPhaseQACCircuit d r),
      C.pruneUnitPhases.cPhaseQacEval = C.cPhaseQacEval
  | 0, _, _ => rfl
  | _ + 1, _, C => by
      rw [CPhaseQACCircuit.cPhaseQacEval_succ, CPhaseQACCircuit.cPhaseQacEval_succ]
      have htail : C.pruneUnitPhases.tail = C.tail.pruneUnitPhases := rfl
      have h0 : C.pruneUnitPhases.cPhaseLayers 0 = (C.cPhaseLayers 0).pruneUnitPhases := rfl
      have hs0 : C.pruneUnitPhases.singleLayers 0 = C.singleLayers 0 := rfl
      rw [htail, h0, hs0, CPhaseQACCircuit.pruneUnitPhases_cPhaseQacEval C.tail,
        (C.cPhaseLayers 0).pruneUnitPhases_op]

/-- Every gate in `C.pruneUnitPhases` has phase factor $\ne 1$. -/
lemma CPhaseQACCircuit.pruneUnitPhases_phase_ne_one {d r : ℕ} (C : CPhaseQACCircuit d r)
    (ℓ : Fin d) {S : Finset (Fin r)} (hS : S ∈ (C.pruneUnitPhases.cPhaseLayers ℓ).gates) :
    (C.pruneUnitPhases.cPhaseLayers ℓ).phase S ≠ 1 := by
  rw [CPhaseQACCircuit.pruneUnitPhases_cPhaseLayers, CPhaseLayer.pruneUnitPhases_phase]
  rw [CPhaseQACCircuit.pruneUnitPhases_cPhaseLayers, CPhaseLayer.mem_pruneUnitPhases_gates] at hS
  exact hS.2

/-- Target qubit $0$ of a depth-$(d + 1)$ `CPhaseQACCircuit` is *pass-through* if its gate in
the final single-qubit layer $d + 3/2$ is semiclassical. -/
def CPhaseQACCircuit.IsPassThrough {d r : ℕ} [NeZero r] (C : CPhaseQACCircuit (d + 1) r) : Prop :=
  IsSemiclassical (C.singleLayers ⟨d + 1, Nat.lt_succ_self _⟩ 0)

/-- Definitional unfolding of `CPhaseQACCircuit.IsPassThrough`. -/
theorem CPhaseQACCircuit.isPassThrough_def {d r : ℕ} [NeZero r] (C : CPhaseQACCircuit (d + 1) r) :
    C.IsPassThrough ↔ IsSemiclassical (C.singleLayers ⟨d + 1, Nat.lt_succ_self _⟩ 0) :=
  Iff.rfl

/-- Bridge identifying `QACCircuit.IsPassThrough` with `CPhaseQACCircuit.IsPassThrough` on
`C.toCPhaseQACCircuit`. -/
theorem qac_isPassThrough_iff_toCPhase {d r : ℕ} [NeZero r] (C : QACCircuit (d + 1) r) :
    C.IsPassThrough ↔ C.toCPhaseQACCircuit.IsPassThrough :=
  Iff.rfl

end PhaseGatesAndPruning

/-! ### Section 2: Commutation, Erase-Zero Invariance, and Target Coordinate Invariance -/

section CommutationAndTargetInvariance

/-- Factor out qubit $0$ from `singleQubitLayerOp L` when $r \ge 1$. -/
lemma singleQubitLayerOp_eq_singleQubitOp_comp_erase {r : ℕ} [NeZero r]
    (L : SingleQubitLayer r) :
    singleQubitLayerOp L =
      singleQubitOp 0 (L 0) ∘ₗ singleQubitLayerSubsetOp L (Finset.univ.erase 0) := by
  change singleQubitLayerSubsetOp L Finset.univ = _
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ (0 : Fin r))]
  rw [singleQubitLayerSubsetOp_insert L (Finset.notMem_erase 0 Finset.univ)]

/-- `singleQubitLayerSubsetOp L S` commutes with `singleQubitOp j U` whenever $j \notin S$. -/
lemma singleQubitLayerSubsetOp_comm_singleQubitOp {r : ℕ} (L : SingleQubitLayer r)
    {j : Fin r} {S : Finset (Fin r)} (hj : j ∉ S) (U : SingleQubitGate) :
    singleQubitLayerSubsetOp L S ∘ₗ singleQubitOp j U =
      singleQubitOp j U ∘ₗ singleQubitLayerSubsetOp L S := by
  induction S using Finset.induction with
  | empty => simp
  | insert i S hi ih =>
      have hij : i ≠ j := fun h ↦ hj (h ▸ Finset.mem_insert_self i S)
      have hjS : j ∉ S := fun h ↦ hj (Finset.mem_insert_of_mem h)
      rw [singleQubitLayerSubsetOp_insert L hi, LinearMap.comp_assoc, ih hjS,
        ← LinearMap.comp_assoc, singleQubitOp_comm hij, LinearMap.comp_assoc]

/-- `singleQubitLayerSubsetOp L (Finset.univ.erase 0)` commutes with `singleQubitOp 0 U`. -/
lemma singleQubitLayerSubsetOp_erase_comm_singleQubitOp_zero {r : ℕ} [NeZero r]
    (L : SingleQubitLayer r) (U : SingleQubitGate) :
    singleQubitLayerSubsetOp L (Finset.univ.erase 0) ∘ₗ singleQubitOp 0 U =
      singleQubitOp 0 U ∘ₗ singleQubitLayerSubsetOp L (Finset.univ.erase 0) :=
  singleQubitLayerSubsetOp_comm_singleQubitOp L (Finset.notMem_erase 0 Finset.univ) U

/-- Subsystem single-qubit layer operator induced by `L` on `Finset.univ.erase 0`. -/
def eraseZeroSingleLayerOp {r : ℕ} [NeZero r] (L : SingleQubitLayer r) :
    SubQubitSpace (Finset.univ.erase (0 : Fin r)) →ₗ[ℂ]
      SubQubitSpace (Finset.univ.erase (0 : Fin r)) :=
  subSingleQubitLayerOp (fun j : Finset.univ.erase (0 : Fin r) ↦ L j.1)

/-- `eraseZeroSingleLayerOp L` preserves the $\ell^2$ norm. -/
@[simp]
lemma norm_eraseZeroSingleLayerOp {r : ℕ} [NeZero r] (L : SingleQubitLayer r)
    (φB : SubQubitSpace (Finset.univ.erase (0 : Fin r))) :
    ‖eraseZeroSingleLayerOp L φB‖ = ‖φB‖ :=
  norm_subSingleQubitLayerOp _ φB

lemma singleQubitLayerSubsetOp_congr {r : ℕ} {L₁ L₂ : SingleQubitLayer r}
    (S : Finset (Fin r)) (h : ∀ j ∈ S, L₁ j = L₂ j) :
    singleQubitLayerSubsetOp L₁ S = singleQubitLayerSubsetOp L₂ S := by
  induction S using Finset.induction with
  | empty => simp
  | insert j S hj ih =>
      rw [singleQubitLayerSubsetOp_insert L₁ hj, singleQubitLayerSubsetOp_insert L₂ hj,
        h j (Finset.mem_insert_self j S),
        ih (fun k hk ↦ h k (Finset.mem_insert_of_mem hk))]

private lemma subSingleQubitLayerSubsetOp_eq_id {r : ℕ} {A : Finset (Fin r)}
    (L : A → SingleQubitGate) (S : Finset A) (hS : ∀ j ∈ S, L j = SingleQubitGate.gateId) :
    subSingleQubitLayerSubsetOp L S = LinearMap.id := by
  induction S using Finset.induction with
  | empty => simp
  | insert j S hj ih =>
      rw [subSingleQubitLayerSubsetOp_insert L hj, hS j (Finset.mem_insert_self j S),
        subSingleQubitOp_gateId, LinearMap.id_comp,
        ih (fun k hk ↦ hS k (Finset.mem_insert_of_mem hk))]

/-- Action of `singleQubitLayerSubsetOp L (Finset.univ.erase 0)` on a product state across
`{{0}, Finset.univ.erase 0}`. -/
lemma singleQubitLayerSubsetOp_erase_ketTensorUniv {r : ℕ} [NeZero r]
    (hdisj : Disjoint ({0} : Finset (Fin r)) (Finset.univ.erase 0))
    (hcov : ({0} : Finset (Fin r)) ∪ Finset.univ.erase 0 = Finset.univ)
    (L : SingleQubitLayer r) (φ₀ : SubQubitSpace ({0} : Finset (Fin r)))
    (φB : SubQubitSpace (Finset.univ.erase (0 : Fin r))) :
    singleQubitLayerSubsetOp L (Finset.univ.erase 0) (ketTensorUniv hdisj hcov φ₀ φB) =
      ketTensorUniv hdisj hcov φ₀ (eraseZeroSingleLayerOp L φB) := by
  classical
  let L' : SingleQubitLayer r := fun j ↦ if j = 0 then SingleQubitGate.gateId else L j
  have hL'_zero : L' 0 = SingleQubitGate.gateId := ite_eq_left rfl
  have hL'_erase :
      singleQubitLayerSubsetOp L' (Finset.univ.erase 0) =
        singleQubitLayerSubsetOp L (Finset.univ.erase 0) :=
    singleQubitLayerSubsetOp_congr (Finset.univ.erase 0) fun j hj ↦
      ite_eq_right (Finset.ne_of_mem_erase hj)
  have hL'_op :
      singleQubitLayerOp L' = singleQubitLayerSubsetOp L (Finset.univ.erase 0) := by
    rw [singleQubitLayerOp_eq_singleQubitOp_comp_erase L', hL'_zero, singleQubitOp_gateId,
      LinearMap.id_comp, hL'_erase]
  have hA_id :
      subSingleQubitLayerOp (fun i : ({0} : Finset (Fin r)) ↦ L' i.1) = LinearMap.id := by
    change subSingleQubitLayerSubsetOp (fun i : ({0} : Finset (Fin r)) ↦ L' i.1) Finset.univ = _
    refine subSingleQubitLayerSubsetOp_eq_id _ Finset.univ fun i _ ↦ ?_
    have hi0 : i.1 = 0 := Finset.mem_singleton.mp i.2
    simp [L', hi0]
  have hB_eq :
      (fun j : Finset.univ.erase (0 : Fin r) ↦ L' j.1) =
        (fun j : Finset.univ.erase (0 : Fin r) ↦ L j.1) :=
    funext fun j ↦ ite_eq_right (Finset.ne_of_mem_erase j.2)
  have hket := singleQubitLayerOp_ketTensorUniv hdisj hcov L' φ₀ φB
  rw [hL'_op, hA_id, LinearMap.id_apply, hB_eq] at hket
  exact hket

/-- A single-qubit operator on qubit $j \notin S$ commutes with `cPhaseGate η S`. -/
lemma cPhaseGate_comm_singleQubitOp_of_notMem {r : ℕ} {j : Fin r} {S : Finset (Fin r)}
    (hj : j ∉ S) (η : ℂ) (U : SingleQubitGate) :
    singleQubitOp j U ∘ₗ cPhaseGate η S = cPhaseGate η S ∘ₗ singleQubitOp j U := by
  ext ψ y
  simp only [LinearMap.comp_apply, singleQubitOp_apply, cPhaseGate_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hiff : (∀ i ∈ S, Function.update y j b i = true) ↔ ∀ i ∈ S, y i = true :=
    forall₂_congr fun i hi ↦ by rw [Function.update_of_ne (fun h : i = j ↦ hj (h ▸ hi))]
  split_ifs with h1 h2 h2
  · ring
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · ring

/-- A `CPhaseLayer` with no gate touching qubit $j$ commutes with `singleQubitOp j U`. -/
lemma cPhaseLayer_op_comm_singleQubitOp_of_notMem {r : ℕ} (L : CPhaseLayer r)
    {j : Fin r} (hj : ∀ S ∈ L.gates, j ∉ S) (U : SingleQubitGate) :
    singleQubitOp j U ∘ₗ L.op = L.op ∘ₗ singleQubitOp j U := by
  rw [cPhaseLayer_op_eq, cPhaseLayerProd]
  exact Commute.eq (Finset.noncommProd_commute L.gates (fun S ↦ cPhaseGate (L.phase S) S) _
    (singleQubitOp j U) fun S hS ↦
      show Commute (singleQubitOp j U) (cPhaseGate (L.phase S) S) from
        cPhaseGate_comm_singleQubitOp_of_notMem (hj S hS) (L.phase S) U)

/-- Subsystem controlled-phase layer operator induced by `L` on `Finset.univ.erase 0`. -/
def eraseZeroCPhaseLayerOp {r : ℕ} [NeZero r] (L : CPhaseLayer r) :
    SubQubitSpace (Finset.univ.erase (0 : Fin r)) →ₗ[ℂ]
      SubQubitSpace (Finset.univ.erase (0 : Fin r)) :=
  L.restrict (Finset.univ.erase 0)

private lemma norm_subCPhaseGate {r : ℕ} {A : Finset (Fin r)} {η : ℂ} (hη : ‖η‖ = 1)
    (S : Finset A) (ψ : SubQubitSpace A) :
    ‖subCPhaseGate η S ψ‖ = ‖ψ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [subCPhaseGate_apply, norm_mul]
  split_ifs <;> simp [hη]

private lemma norm_subCPhaseProd {r : ℕ} {A : Finset (Fin r)}
    (G : Finset (Finset (Fin r))) (phase : Finset (Fin r) → ℂ)
    (hη : ∀ S ∈ G, ‖phase S‖ = 1)
    (hcomm : (G : Set (Finset (Fin r))).Pairwise
      (Function.onFun Commute (fun S ↦ subCPhaseGate (phase S) (S.subtype (· ∈ A)))))
    (ψ : SubQubitSpace A) :
    ‖G.noncommProd (fun S ↦ subCPhaseGate (phase S) (S.subtype (· ∈ A))) hcomm ψ‖ = ‖ψ‖ := by
  induction G using Finset.induction with
  | empty => simp
  | insert S G hS ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hS]
      change
        ‖subCPhaseGate (phase S) (S.subtype (· ∈ A))
          (G.noncommProd (fun T ↦ subCPhaseGate (phase T) (T.subtype (· ∈ A))) _ ψ)‖ = ‖ψ‖
      rw [norm_subCPhaseGate (hη S (Finset.mem_insert_self S G)),
        ih (fun T hT ↦ hη T (Finset.mem_insert_of_mem hT)) _]

/-- `L.restrict A` preserves the $\ell^2$ norm for any subsystem $A$. -/
@[simp]
lemma norm_cPhaseLayer_restrict {r : ℕ} (L : CPhaseLayer r) (A : Finset (Fin r))
    (ψA : SubQubitSpace A) :
    ‖L.restrict A ψA‖ = ‖ψA‖ := by
  change
    ‖(L.gates.filter (· ⊆ A)).noncommProd
      (fun S ↦ subCPhaseGate (L.phase S) (S.subtype (· ∈ A))) _ ψA‖ = ‖ψA‖
  exact norm_subCPhaseProd (L.gates.filter (· ⊆ A)) L.phase
    (fun S hS ↦ L.unitary S (Finset.filter_subset _ L.gates hS)) _ ψA

/-- `eraseZeroCPhaseLayerOp L` preserves the $\ell^2$ norm. -/
@[simp]
lemma norm_eraseZeroCPhaseLayerOp {r : ℕ} [NeZero r] (L : CPhaseLayer r)
    (φB : SubQubitSpace (Finset.univ.erase (0 : Fin r))) :
    ‖eraseZeroCPhaseLayerOp L φB‖ = ‖φB‖ :=
  norm_cPhaseLayer_restrict L (Finset.univ.erase 0) φB

private lemma cPhaseLayer_restrict_eq_id_of_disjoint {r : ℕ} (L : CPhaseLayer r)
    {A : Finset (Fin r)} (hdisj : ∀ S ∈ L.gates, ¬ S ⊆ A) :
    L.restrict A = LinearMap.id := by
  have hfilt : L.gates.filter (· ⊆ A) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun S hS ↦ hdisj S hS
  change (L.gates.filter (· ⊆ A)).noncommProd
    (fun S ↦ subCPhaseGate (L.phase S) (S.subtype (· ∈ A))) _ = LinearMap.id
  have hcongr :
      (L.gates.filter (· ⊆ A)).noncommProd
        (fun S ↦ subCPhaseGate (L.phase S) (S.subtype (· ∈ A)))
        (fun S₁ h₁ S₂ h₂ _ ↦ subCPhaseGate_comm (L.phase S₁) (L.phase S₂) _ _) =
        (∅ : Finset (Finset (Fin r))).noncommProd
          (fun S ↦ subCPhaseGate (L.phase S) (S.subtype (· ∈ A)))
          (fun _ h₁ _ _ _ ↦ absurd h₁ (Finset.notMem_empty _)) :=
    Finset.noncommProd_congr hfilt (fun _ _ ↦ rfl) _
  exact hcongr.trans (Finset.noncommProd_empty _ _)

/-- If no gate in `L` touches qubit $0$, then `L.op` acts on product states across
`{{0}, Finset.univ.erase 0}` solely on the `Finset.univ.erase 0` factor via
`eraseZeroCPhaseLayerOp L`. -/
lemma cPhaseLayer_op_eraseZero_ketTensorUniv {r : ℕ} [NeZero r]
    (hdisj : Disjoint ({0} : Finset (Fin r)) (Finset.univ.erase 0))
    (hcov : ({0} : Finset (Fin r)) ∪ Finset.univ.erase 0 = Finset.univ)
    (L : CPhaseLayer r) (h0 : ∀ S ∈ L.gates, (0 : Fin r) ∉ S)
    (φ₀ : SubQubitSpace ({0} : Finset (Fin r)))
    (φB : SubQubitSpace (Finset.univ.erase (0 : Fin r))) :
    L.op (ketTensorUniv hdisj hcov φ₀ φB) =
      ketTensorUniv hdisj hcov φ₀ (eraseZeroCPhaseLayerOp L φB) := by
  have hsplit : ∀ S ∈ L.gates, S ⊆ ({0} : Finset (Fin r)) ∨ S ⊆ Finset.univ.erase 0 :=
    fun S hS ↦ Or.inr fun j hj ↦ Finset.mem_erase.mpr ⟨fun h ↦ h0 S hS (h ▸ hj), Finset.mem_univ j⟩
  have hres0 : L.restrict ({0} : Finset (Fin r)) = LinearMap.id := by
    refine cPhaseLayer_restrict_eq_id_of_disjoint L fun S hS hsub ↦ ?_
    obtain ⟨x, hx⟩ := L.nonempty S hS
    have hx0 : x = 0 := Finset.mem_singleton.mp (hsub hx)
    exact h0 S hS (hx0 ▸ hx)
  have hop := L.op_ketTensorUniv_of_subset_or_subset hdisj hcov hsplit φ₀ φB
  rw [hres0, LinearMap.id_apply] at hop
  exact hop

/-- **Target Coordinate Invariance**: if $\varphi_0 \ne 0$ on `{0}`, $U$ is norm-preserving on
`Finset.univ.erase 0`, $\tau_{\mathrm{false}}$ and $\tau_{\mathrm{true}}$ are nonzero, and for
each $b \in \mathrm{Bool}$ the state $\varphi_0 \otimes U \tau_b$ equals
`(singleQubitOp 0 V) (|b⟩_{\{0\}} \otimes \sigma_b)`, then `False`. -/
theorem eq_of_ketTensorUniv_singleton_eq_singleQubitOp {r : ℕ} [NeZero r]
    (hdisj : Disjoint ({0} : Finset (Fin r)) (Finset.univ.erase 0))
    (hcov : ({0} : Finset (Fin r)) ∪ Finset.univ.erase 0 = Finset.univ)
    {φ₀ : SubQubitSpace ({0} : Finset (Fin r))} (hφ₀ : φ₀ ≠ 0)
    (V : SingleQubitGate)
    (U : SubQubitSpace (Finset.univ.erase (0 : Fin r)) →ₗ[ℂ]
      SubQubitSpace (Finset.univ.erase (0 : Fin r)))
    (hU : ∀ τ, ‖U τ‖ = ‖τ‖)
    {τ_false τ_true : SubQubitSpace (Finset.univ.erase (0 : Fin r))}
    (hτf : τ_false ≠ 0) (hτt : τ_true ≠ 0)
    (heq : ∀ b : Bool, ∃ σ_b : SubQubitSpace (Finset.univ.erase (0 : Fin r)),
      ketTensorUniv hdisj hcov φ₀ (U (if b then τ_true else τ_false)) =
        singleQubitOp 0 V (ketTensorUniv hdisj hcov (subKet {0} (fun _ ↦ b)) σ_b)) :
    False := by
  let j₀ : ({0} : Finset (Fin r)) := ⟨0, Finset.mem_singleton_self 0⟩
  let φ₀' : SubQubitSpace ({0} : Finset (Fin r)) := subSingleQubitOp j₀ V.gateAdjoint φ₀
  have hφ₀'_ne : φ₀' ≠ 0 := by
    intro h0
    have hn : ‖φ₀‖ = 0 := by
      rw [← norm_subSingleQubitOp j₀ V.gateAdjoint φ₀]
      change ‖φ₀'‖ = 0
      rw [h0, norm_zero]
    exact hφ₀ (norm_eq_zero.mp hn)
  have hex_a₀ : ∃ a₀ : Bool, φ₀'.ofLp (fun _ ↦ a₀) ≠ 0 := by
    by_contra h
    push Not at h
    apply hφ₀'_ne
    ext s
    have hs : s = fun _ : ({0} : Finset (Fin r)) ↦ s j₀ :=
      funext fun k ↦ by
        have hk : k = j₀ := Subtype.ext (Finset.mem_singleton.mp k.2)
        rw [hk]
    rw [hs]
    exact h (s j₀)
  rcases hex_a₀ with ⟨a₀, ha₀⟩
  let b : Bool := !a₀
  let τ_b : SubQubitSpace (Finset.univ.erase (0 : Fin r)) := if b then τ_true else τ_false
  have hτ_b_ne : τ_b ≠ 0 := by
    cases hb : b
    · simpa [τ_b, hb] using hτf
    · simpa [τ_b, hb] using hτt
  have hUτ_ne : U τ_b ≠ 0 := by
    intro h0
    have hn : ‖τ_b‖ = 0 := by rw [← hU τ_b, h0, norm_zero]
    exact hτ_b_ne (norm_eq_zero.mp hn)
  have hex_yB : ∃ yB : Finset.univ.erase (0 : Fin r) → Bool, (U τ_b).ofLp yB ≠ 0 := by
    by_contra h
    push Not at h
    apply hUτ_ne
    ext yB
    exact h yB
  rcases hex_yB with ⟨yB, hyB⟩
  rcases heq b with ⟨σ_b, hσ⟩
  have hadj := congrArg (singleQubitOp 0 V.gateAdjoint) hσ
  have hlhs :
      singleQubitOp 0 V.gateAdjoint (ketTensorUniv hdisj hcov φ₀ (U τ_b)) =
        ketTensorUniv hdisj hcov φ₀' (U τ_b) :=
    singleQubitOp_ketTensorUniv_left hdisj hcov j₀ V.gateAdjoint φ₀ (U τ_b)
  have hrhs :
      singleQubitOp 0 V.gateAdjoint
          (singleQubitOp 0 V (ketTensorUniv hdisj hcov (subKet {0} (fun _ ↦ b)) σ_b)) =
        ketTensorUniv hdisj hcov (subKet {0} (fun _ ↦ b)) σ_b := by
    rw [← LinearMap.comp_apply, singleQubitOp_gateAdjoint_comp, LinearMap.id_apply]
  have hket_eq :
      ketTensorUniv hdisj hcov φ₀' (U τ_b) =
        ketTensorUniv hdisj hcov (subKet {0} (fun _ ↦ b)) σ_b :=
    hlhs.symm.trans (hadj.trans hrhs)
  let x : Fin r → Bool := bipartitionEquiv hdisj hcov (fun _ ↦ a₀, yB)
  have hx_eval := congrArg (fun ψ : QuantumInformation.QubitSpace r ↦ ψ.ofLp x) hket_eq
  have hxA : (fun i : ({0} : Finset (Fin r)) ↦ x i.1) = fun _ ↦ a₀ :=
    funext fun i ↦ bipartitionEquiv_apply_left hdisj hcov (fun _ ↦ a₀) yB i
  have hxB : (fun j : Finset.univ.erase (0 : Fin r) ↦ x j.1) = yB :=
    funext fun j ↦ bipartitionEquiv_apply_right hdisj hcov (fun _ ↦ a₀) yB j
  have hne_ab : (fun _ : ({0} : Finset (Fin r)) ↦ a₀) ≠ (fun _ ↦ b) := by
    intro h
    have hab : a₀ = !a₀ := congrFun h j₀
    cases a₀ <;> simp at hab
  rw [ketTensorUniv_apply, ketTensorUniv_apply, hxA, hxB, subKet_apply,
    ite_eq_right hne_ab, zero_mul] at hx_eval
  exact mul_ne_zero ha₀ hyB hx_eval

end CommutationAndTargetInvariance

/-! ### Section 3: Pure-Parity Linearity and Subsystem Input Embedding -/

section PureParityAndInputEmbedding

/-- **Pure-Parity Linearity for `CPhaseQACCircuit`**: if a controlled-phase circuit $C$
$|\alpha\rangle$-computes `parityBool` and $\psi_{\mathrm{in}} \in \mathcal{P}_b$ has pure parity
$b$, then $C(|0\rangle \otimes \psi_{\mathrm{in}} \otimes |\alpha\rangle)$ separates across
$\{\{0\}, \overline{\{0\}}\}$ with target qubit state $|b\rangle_{\{0\}}$. -/
theorem cPhase_alphaComputes_parityBool_pureParity {d n m : ℕ}
    {C : CPhaseQACCircuit d (1 + n + m)} {α : QuantumInformation.QubitSpace m}
    (hC : CPhaseAlphaComputes C parityBool α) {b : Bool}
    {ψIn : QuantumInformation.QubitSpace n} (hψ : ψIn ∈ paritySubspace n b) :
    ∃ φ : SubQubitSpace (Finset.univ.erase (0 : Fin (1 + n + m))),
      C.cPhaseQacEval (circuitInitState false ψIn α) = ketTensorUniv
          (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase 0 Finset.univ))
          (Finset.insert_erase (Finset.mem_univ 0)) (subKet {0} (fun _ ↦ b)) φ := by
  classical
  let A₀ : Finset (Fin (1 + n + m)) := {0}
  let B₀ : Finset (Fin (1 + n + m)) := Finset.univ.erase 0
  have hdisj : Disjoint A₀ B₀ := Finset.disjoint_singleton_left.mpr (Finset.notMem_erase 0 _)
  have hcov : A₀ ∪ B₀ = Finset.univ := Finset.insert_erase (Finset.mem_univ 0)
  choose φx hφx using (cPhaseAlphaComputes_iff C parityBool α).mp hC |>.2
  have hexp : ψIn = ∑ x : Fin n → Bool, ψIn.ofLp x • QuantumInformation.ket x := by
    ext y
    simp
  let T : QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace (1 + n + m) :=
    C.cPhaseQacEval ∘ₗ circuitInitStateLinearLeft false α
  have hTeq : C.cPhaseQacEval (circuitInitState false ψIn α) = T ψIn := rfl
  simp_rw [hTeq]
  rw [hexp, map_sum]
  simp only [map_smul]
  refine ⟨∑ x : Fin n → Bool, if bitParity x = b then ψIn.ofLp x • φx x else 0, ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : bitParity x = b
  · simp only [hx, ↓reduceIte, map_smul]
    have hTx : T (QuantumInformation.ket x) =
        ketTensorUniv hdisj hcov (subKet A₀ (fun _ ↦ b)) (φx x) := by
      simpa [T, circuitInitStateLinearLeft_apply, parityBool_def, hx] using hφx x
    rw [hTx]
  · simp [hx, (mem_paritySubspace_iff n b ψIn).mp hψ x hx]

/-- Embed a subsystem state $\psi_R \in \mathrm{SubQubitSpace}(R)$ on an input-qubit subset
$R \subseteq \{1, \dots, n\}$ into `QuantumInformation.QubitSpace n`, fixing input qubits outside
$R$ to the classical bit assignment `rest` (defaulting to `false`). -/
noncomputable def embedInputState {n m : ℕ} {R : Finset (Fin (1 + n + m))}
    (hR : ∀ q ∈ R, 1 ≤ q.1 ∧ q.1 < 1 + n)
    (ψR : SubQubitSpace R)
    (rest : Fin n → Bool := fun _ ↦ false) :
    QuantumInformation.QubitSpace n :=
  WithLp.toLp 2 fun x : Fin n → Bool ↦
    if ∀ i : Fin n, (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∉ R → x i = rest i then
      ψR.ofLp (fun q : R ↦ x ⟨q.1.1 - 1, by have := hR q.1 q.2; omega⟩)
    else 0

/-- Coordinate evaluation of `embedInputState`. -/
@[simp, grind =]
lemma embedInputState_apply {n m : ℕ} {R : Finset (Fin (1 + n + m))}
    (hR : ∀ q ∈ R, 1 ≤ q.1 ∧ q.1 < 1 + n)
    (ψR : SubQubitSpace R) (rest : Fin n → Bool) (x : Fin n → Bool) :
    (embedInputState hR ψR rest).ofLp x =
      if ∀ i : Fin n, (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∉ R → x i = rest i then
        ψR.ofLp (fun q : R ↦ x ⟨q.1.1 - 1, by have := hR q.1 q.2; omega⟩)
      else 0 :=
  rfl

lemma embedInputState_add {n m : ℕ} {R : Finset (Fin (1 + n + m))}
    (hR : ∀ q ∈ R, 1 ≤ q.1 ∧ q.1 < 1 + n)
    (ψ₁ ψ₂ : SubQubitSpace R) (rest : Fin n → Bool) :
    embedInputState hR (ψ₁ + ψ₂) rest =
      embedInputState hR ψ₁ rest + embedInputState hR ψ₂ rest := by
  ext x
  simp only [PiLp.add_apply, embedInputState_apply]
  split_ifs <;> simp

lemma embedInputState_smul {n m : ℕ} {R : Finset (Fin (1 + n + m))}
    (hR : ∀ q ∈ R, 1 ≤ q.1 ∧ q.1 < 1 + n)
    (c : ℂ) (ψR : SubQubitSpace R) (rest : Fin n → Bool) :
    embedInputState hR (c • ψR) rest = c • embedInputState hR ψR rest := by
  ext x
  rw [PiLp.smul_apply, smul_eq_mul, embedInputState_apply hR, embedInputState_apply hR]
  split_ifs <;> simp

/-- Extend a subsystem bitstring $s : R \to \mathrm{Bool}$ to $\mathrm{Fin}\,n \to \mathrm{Bool}$
using `rest` outside $R$. -/
def extendInputBitstring {n m : ℕ} (R : Finset (Fin (1 + n + m)))
    (s : R → Bool) (rest : Fin n → Bool := fun _ ↦ false) : Fin n → Bool :=
  fun i ↦
    if hi : (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∈ R then
      s ⟨⟨1 + i.1, by omega⟩, hi⟩
    else rest i

@[simp, grind =]
lemma extendInputBitstring_apply {n m : ℕ} (R : Finset (Fin (1 + n + m)))
    (s : R → Bool) (rest : Fin n → Bool) (i : Fin n) :
    extendInputBitstring R s rest i =
      if hi : (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∈ R then
        s ⟨⟨1 + i.1, by omega⟩, hi⟩
      else rest i :=
  rfl

/-- Classical bit assignment `rest` zeroed out on input positions belonging to $R$. -/
def restOutBitstring {n m : ℕ} (R : Finset (Fin (1 + n + m)))
    (rest : Fin n → Bool) : Fin n → Bool :=
  fun i ↦ if (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∈ R then false else rest i

@[simp, grind =]
lemma restOutBitstring_apply {n m : ℕ} (R : Finset (Fin (1 + n + m)))
    (rest : Fin n → Bool) (i : Fin n) :
    restOutBitstring R rest i =
      if (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∈ R then false else rest i :=
  rfl

@[simp]
lemma restOutBitstring_false {n m : ℕ} (R : Finset (Fin (1 + n + m))) :
    restOutBitstring R (fun _ ↦ false) = fun _ ↦ false := by
  ext i
  simp [restOutBitstring_apply]

lemma embedInputState_subKet {n m : ℕ} {R : Finset (Fin (1 + n + m))}
    (hR : ∀ q ∈ R, 1 ≤ q.1 ∧ q.1 < 1 + n)
    (s : R → Bool) (rest : Fin n → Bool) :
    embedInputState hR (subKet R s) rest =
      QuantumInformation.ket (extendInputBitstring R s rest) := by
  ext x
  rw [embedInputState_apply hR, subKet_apply, QuantumInformation.ket_apply]
  have hiff :
      ((∀ i : Fin n, (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∉ R → x i = rest i) ∧
       (fun q : R ↦ x ⟨q.1.1 - 1, by have := hR q.1 q.2; omega⟩) = s) ↔
      x = extendInputBitstring R s rest := by
    constructor
    · rintro ⟨hout, hin⟩
      ext i
      by_cases hi : (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∈ R
      · have hq := congrFun hin ⟨⟨1 + i.1, by omega⟩, hi⟩
        simpa [extendInputBitstring, hi] using hq
      · simp [extendInputBitstring, hi, hout i hi]
    · rintro rfl
      refine ⟨fun i hi ↦ dite_eq_right hi, funext fun q ↦ ?_⟩
      have hq1 : 1 ≤ q.1.1 := (hR q.1 q.2).1
      have hq_eq : (⟨1 + (q.1.1 - 1), by omega⟩ : Fin (1 + n + m)) = q.1 :=
        Fin.ext (by dsimp; omega)
      have hmem : (⟨1 + (q.1.1 - 1), by omega⟩ : Fin (1 + n + m)) ∈ R := hq_eq.symm ▸ q.2
      have hval : extendInputBitstring R s rest ⟨q.1.1 - 1, by have := hR q.1 q.2; omega⟩ =
          s ⟨⟨1 + (q.1.1 - 1), by omega⟩, hmem⟩ := dite_eq_left hmem
      have hsub_eq : (⟨⟨1 + (q.1.1 - 1), by omega⟩, hmem⟩ : R) = q := Subtype.ext hq_eq
      rw [hval, hsub_eq]
  by_cases h1 : ∀ i : Fin n, (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∉ R → x i = rest i
  · by_cases h2 : (fun q : R ↦ x ⟨q.1.1 - 1, by have := hR q.1 q.2; omega⟩) = s
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (hiff.mp ⟨h1, h2⟩)]
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h ↦ h2 (hiff.mpr h).2)]
  · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 (hiff.mpr h).1)]

/-- `embedInputState` preserves the $\ell^2$ norm. -/
@[simp]
theorem norm_embedInputState {n m : ℕ} {R : Finset (Fin (1 + n + m))}
    (hR : ∀ q ∈ R, 1 ≤ q.1 ∧ q.1 < 1 + n)
    (ψR : SubQubitSpace R) (rest : Fin n → Bool) :
    ‖embedInputState hR ψR rest‖ = ‖ψR‖ := by
  classical
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  let P : (Fin n → Bool) → Prop :=
    fun x ↦ ∀ i : Fin n, (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∉ R → x i = rest i
  have hterm : ∀ x : Fin n → Bool,
      ‖(embedInputState hR ψR rest).ofLp x‖ ^ 2 =
        if P x then ‖ψR.ofLp (fun q : R ↦ x ⟨q.1.1 - 1, by have := hR q.1 q.2; omega⟩)‖ ^ 2
        else 0 := fun x ↦ by
    rw [embedInputState_apply]
    split_ifs <;> simp
  simp_rw [hterm, ← Finset.sum_filter]
  refine Finset.sum_bij
    (fun x _ ↦ fun q : R ↦ x ⟨q.1.1 - 1, by have := hR q.1 q.2; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
  · intro x₁ hx₁ x₂ hx₂ h
    have hx₁P : P x₁ := (Finset.mem_filter.mp hx₁).2
    have hx₂P : P x₂ := (Finset.mem_filter.mp hx₂).2
    ext i
    by_cases hi : (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∈ R
    · have hq := congrFun h ⟨⟨1 + i.1, by omega⟩, hi⟩
      simpa using hq
    · exact (hx₁P i hi).trans (hx₂P i hi).symm
  · intro s _
    refine ⟨extendInputBitstring R s rest, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · intro i hi
      simp [extendInputBitstring, hi]
    · ext q
      have hq1 : 1 ≤ q.1.1 := (hR q.1 q.2).1
      have hq_eq : (⟨1 + (q.1.1 - 1), by omega⟩ : Fin (1 + n + m)) = q.1 :=
        Fin.ext (by dsimp; omega)
      have hmem : (⟨1 + (q.1.1 - 1), by omega⟩ : Fin (1 + n + m)) ∈ R := hq_eq.symm ▸ q.2
      have hval : extendInputBitstring R s rest ⟨q.1.1 - 1, by have := hR q.1 q.2; omega⟩ =
          s ⟨⟨1 + (q.1.1 - 1), by omega⟩, hmem⟩ := dite_eq_left hmem
      have hsub_eq : (⟨⟨1 + (q.1.1 - 1), by omega⟩, hmem⟩ : R) = q := Subtype.ext hq_eq
      rw [hval, hsub_eq]

private lemma xor_decide_mod_two' (a b : ℕ) :
    decide ((a + b) % 2 = 1) = xor (decide (a % 2 = 1)) (decide (b % 2 = 1)) := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    simp [Nat.add_mod, ha, hb]

private lemma bitParity_extendInputBitstring {n m : ℕ} {R : Finset (Fin (1 + n + m))}
    (hR : ∀ q ∈ R, 1 ≤ q.1 ∧ q.1 < 1 + n)
    (s : R → Bool) (rest : Fin n → Bool) :
    bitParity (extendInputBitstring R s rest) =
      xor (subBitParity R s) (bitParity (restOutBitstring R rest)) := by
  let x := extendInputBitstring R s rest
  let r₀ := restOutBitstring R rest
  let pIn : Fin n → Prop := fun i ↦ (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∈ R
  have hwt : hammingWeight x = subHammingWeight R s + hammingWeight r₀ := by
    rw [hammingWeight_def, subHammingWeight_def, hammingWeight_def,
      Finset.card_filter, Finset.card_filter, Finset.card_filter]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ pIn
      (fun i ↦ if x i = true then (1 : ℕ) else 0)]
    have h1 :
        (∑ i ∈ Finset.univ.filter pIn, if x i = true then (1 : ℕ) else 0) =
          ∑ q : R, if s q = true then (1 : ℕ) else 0 := by
      refine Finset.sum_bij
        (fun i hi ↦ ⟨⟨1 + i.1, by omega⟩, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro i₁ _ i₂ _ h
        ext
        have := congrArg (fun q : R ↦ q.1.1) h
        dsimp at this
        omega
      · intro q _
        have hq1 : 1 ≤ q.1.1 := (hR q.1 q.2).1
        have hq_eq : (⟨1 + (q.1.1 - 1), by omega⟩ : Fin (1 + n + m)) = q.1 :=
          Fin.ext (by dsimp; omega)
        refine ⟨⟨q.1.1 - 1, by have := (hR q.1 q.2).2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_eq.symm ▸ q.2⟩, Subtype.ext hq_eq⟩
      · intro i hi
        have hiR : pIn i := (Finset.mem_filter.mp hi).2
        have hxi : x i = s ⟨⟨1 + i.1, by omega⟩, hiR⟩ := dite_eq_left hiR
        rw [hxi]
    have h2 :
        (∑ i ∈ Finset.univ.filter (fun i ↦ ¬ pIn i), if x i = true then (1 : ℕ) else 0) =
          ∑ i : Fin n, if r₀ i = true then (1 : ℕ) else 0 := by
      have hcongr :
          (∑ i ∈ Finset.univ.filter (fun i ↦ ¬ pIn i), if x i = true then (1 : ℕ) else 0) =
            ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ pIn i), if r₀ i = true then (1 : ℕ) else 0 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hni : ¬ pIn i := (Finset.mem_filter.mp hi).2
        have hxi : x i = rest i := dite_eq_right hni
        have hr₀i : r₀ i = rest i := ite_eq_right hni
        rw [hxi, hr₀i]
      rw [hcongr, ← Finset.sum_filter_add_sum_filter_not Finset.univ pIn
        (fun i ↦ if r₀ i = true then (1 : ℕ) else 0)]
      have hzero :
          (∑ i ∈ Finset.univ.filter pIn, if r₀ i = true then (1 : ℕ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hiR : pIn i := (Finset.mem_filter.mp hi).2
        have hr₀i : r₀ i = false := ite_eq_left hiR
        simp [hr₀i]
      rw [hzero, zero_add]
    rw [h1, h2]
  rw [bitParity_def, subBitParity_def, bitParity_def, hwt, xor_decide_mod_two']

/-- If $\psi_R \in \mathrm{subParitySubspace}\,R\,b_R$ has subsystem pure parity $b_R$, then
`embedInputState hR ψR rest` lies in
`paritySubspace n (xor bR (bitParity (restOutBitstring R rest)))`. -/
theorem embedInputState_mem_paritySubspace {n m : ℕ} {R : Finset (Fin (1 + n + m))}
    (hR : ∀ q ∈ R, 1 ≤ q.1 ∧ q.1 < 1 + n)
    {bR : Bool} {ψR : SubQubitSpace R} (hψ : ψR ∈ subParitySubspace R bR)
    (rest : Fin n → Bool) :
    embedInputState hR ψR rest ∈
      paritySubspace n (xor bR (bitParity (restOutBitstring R rest))) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hψ
  · rintro v ⟨s, rfl, rfl⟩
    rw [embedInputState_subKet, ← bitParity_extendInputBitstring hR s rest]
    exact Submodule.subset_span ⟨extendInputBitstring R s rest, rfl, rfl⟩
  · have h0 : embedInputState hR 0 rest = 0 := by ext x; simp
    rw [h0]
    exact Submodule.zero_mem _
  · intro u v _ _ hu hv
    rw [embedInputState_add]
    exact Submodule.add_mem _ hu hv
  · intro c u _ hu
    rw [embedInputState_smul]
    exact Submodule.smul_mem _ c hu

/-- Complement factor on `Finset.univ \ R` in `circuitInitState false (embedInputState hR ψR rest)`
with ancilla $\alpha$, independent of $\psi_R$. -/
noncomputable def circuitInitRestState {n m : ℕ} {R : Finset (Fin (1 + n + m))}
    (hR : ∀ q ∈ R, 1 ≤ q.1 ∧ q.1 < 1 + n)
    (rest : Fin n → Bool) (α : QuantumInformation.QubitSpace m) :
    SubQubitSpace (Finset.univ \ R) :=
  WithLp.toLp 2 fun y : (Finset.univ \ R : Finset (Fin (1 + n + m))) → Bool ↦
    (if y ⟨(0 : Fin (1 + n + m)), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ by
        have h1 := (hR _ h).1
        have h0 : (0 : Fin (1 + n + m)).1 = 0 := rfl
        omega⟩⟩ = false then (1 : ℂ) else 0) *
      (if ∀ i : Fin n, (hi : (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∉ R) →
          y ⟨⟨1 + i.1, by omega⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩ = rest i
        then 1 else 0) *
      α.ofLp (fun j : Fin m ↦ y ⟨⟨1 + n + j.1, by omega⟩,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ by
          have h2 := (hR _ h).2
          have hj : (⟨1 + n + j.1, by omega⟩ : Fin (1 + n + m)).1 = 1 + n + j.1 := rfl
          omega⟩⟩)

/-- `circuitInitState false (embedInputState hR ψR rest) α` separates across
`{R, Finset.univ \ R}` with $R$-factor $\psi_R$ and complement factor independent of $\psi_R$. -/
theorem circuitInitState_embedInputState_split_R {n m : ℕ}
    {R : Finset (Fin (1 + n + m))} (hR : ∀ q ∈ R, 1 ≤ q.1 ∧ q.1 < 1 + n)
    (ψR : SubQubitSpace R) (rest : Fin n → Bool) (α : QuantumInformation.QubitSpace m) :
    circuitInitState false (embedInputState hR ψR rest) α =
      ketTensorUniv disjoint_sdiff_self_right
        (Finset.union_sdiff_of_subset (Finset.subset_univ R))
        ψR (circuitInitRestState hR rest α) := by
  ext z
  rw [circuitInitState_apply, embedInputState_apply, ketTensorUniv_apply]
  have hsub :
      (fun q : R ↦ z ⟨1 + (q.1.1 - 1), by have := hR q.1 q.2; omega⟩) =
        fun q : R ↦ z q.1 := by
    ext q
    congr 1
    exact Fin.ext (by have := (hR q.1 q.2).1; dsimp; omega)
  rw [hsub]
  dsimp [circuitInitRestState]
  by_cases hz0 : z 0 = false
  · rw [ite_eq_left hz0]
    split_ifs <;> ring
  · rw [ite_eq_right hz0]; ring

/-- Non-target subsystem state on `Finset.univ.erase 0` in `circuitInitState t ψIn α`. -/
def circuitInitNonTargetState {n m : ℕ}
    (ψIn : QuantumInformation.QubitSpace n) (α : QuantumInformation.QubitSpace m) :
    SubQubitSpace (Finset.univ.erase (0 : Fin (1 + n + m))) :=
  WithLp.toLp 2 fun y : (Finset.univ.erase (0 : Fin (1 + n + m))) → Bool ↦
    ψIn.ofLp (fun i : Fin n ↦ y ⟨⟨1 + i.1, by omega⟩,
      Finset.mem_erase.mpr ⟨ne_of_apply_ne Fin.val (by dsimp; omega), Finset.mem_univ _⟩⟩) *
    α.ofLp (fun j : Fin m ↦ y ⟨⟨1 + n + j.1, by omega⟩,
      Finset.mem_erase.mpr ⟨ne_of_apply_ne Fin.val (by dsimp; omega), Finset.mem_univ _⟩⟩)

/-- `circuitInitState t ψIn α` separates across `{{0}, Finset.univ.erase 0}` with target factor
`|t⟩_{\{0\}}` and non-target factor `circuitInitNonTargetState ψIn α`. -/
theorem circuitInitState_split_zero {n m : ℕ} (t : Bool)
    (ψIn : QuantumInformation.QubitSpace n) (α : QuantumInformation.QubitSpace m) :
    circuitInitState t ψIn α =
      ketTensorUniv
        (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase 0 Finset.univ))
        (by rw [Finset.singleton_union, Finset.insert_erase (Finset.mem_univ 0)])
        (subKet {0} (fun _ ↦ t)) (circuitInitNonTargetState ψIn α) := by
  ext z
  rw [circuitInitState_apply, ketTensorUniv_apply, subKet_apply]
  dsimp [circuitInitNonTargetState]
  have hiff :
      ((fun i : ({0} : Finset (Fin (1 + n + m))) ↦ z i.1) = (fun _ ↦ t)) ↔ z 0 = t :=
    ⟨fun h ↦ congrFun h ⟨0, Finset.mem_singleton_self 0⟩,
     fun h ↦ funext fun ⟨i, hi⟩ ↦ (Finset.mem_singleton.mp hi) ▸ h⟩
  by_cases hz : z 0 = t
  · rw [ite_eq_left hz, ite_eq_left (hiff.mpr hz)]; ring
  · have hne : (fun i : ({0} : Finset (Fin (1 + n + m))) ↦ z i.1) ≠ fun _ ↦ t :=
      fun h ↦ hz (hiff.mp h)
    rw [ite_eq_right hz, ite_eq_right hne]; ring

/-- Norm of `circuitInitNonTargetState ψIn α` equals `‖ψIn‖ * ‖α‖`. -/
@[simp]
theorem norm_circuitInitNonTargetState {n m : ℕ}
    (ψIn : QuantumInformation.QubitSpace n) (α : QuantumInformation.QubitSpace m) :
    ‖circuitInitNonTargetState ψIn α‖ = ‖ψIn‖ * ‖α‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  congr 1
  let e : (Finset.univ.erase (0 : Fin (1 + n + m)) → Bool) ≃
      (Fin n → Bool) × (Fin m → Bool) :=
    { toFun := fun y ↦
        (fun i : Fin n ↦ y ⟨⟨1 + i.1, by omega⟩,
          Finset.mem_erase.mpr ⟨ne_of_apply_ne Fin.val (by dsimp; omega), Finset.mem_univ _⟩⟩,
         fun j : Fin m ↦ y ⟨⟨1 + n + j.1, by omega⟩,
          Finset.mem_erase.mpr ⟨ne_of_apply_ne Fin.val (by dsimp; omega), Finset.mem_univ _⟩⟩)
      invFun := fun p k ↦
        if hk : k.1 < 1 + n then
          p.1 ⟨k.1 - 1, by
            have hk0 : k.1.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp k.2).1 (Fin.ext h)
            omega⟩
        else
          p.2 ⟨k.1 - (1 + n), by omega⟩
      left_inv := fun y ↦ by
        ext k
        have hk0 : k.1.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp k.2).1 (Fin.ext h)
        by_cases hk : k.1 < 1 + n
        · simp only [hk, ↓reduceDIte]
          congr 1
          exact Subtype.ext (Fin.ext (by dsimp; omega))
        · simp only [hk, ↓reduceDIte]
          congr 1
          exact Subtype.ext (Fin.ext (by dsimp; omega))
      right_inv := fun p ↦ by
        rcases p with ⟨x, a⟩
        ext i
        · have h1 : (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)).1 < 1 + n := by dsimp; omega
          simp [h1]
        · have h2 : ¬ (⟨1 + n + i.1, by omega⟩ : Fin (1 + n + m)).1 < 1 + n := by dsimp; omega
          simp [h2] }
  have hsum :
      (∑ y : Finset.univ.erase (0 : Fin (1 + n + m)) → Bool,
        ‖(circuitInitNonTargetState ψIn α).ofLp y‖ ^ 2) =
      ∑ p : (Fin n → Bool) × (Fin m → Bool), ‖ψIn.ofLp p.1‖ ^ 2 * ‖α.ofLp p.2‖ ^ 2 := by
    refine Fintype.sum_equiv e _ _ fun y ↦ ?_
    dsimp [e, circuitInitNonTargetState]
    rw [norm_mul, mul_pow]
  rw [hsum, Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- Norm of `circuitInitState t ψIn α` equals `‖ψIn‖ * ‖α‖`. -/
@[simp]
theorem norm_circuitInitState {n m : ℕ} (t : Bool)
    (ψIn : QuantumInformation.QubitSpace n) (α : QuantumInformation.QubitSpace m) :
    ‖circuitInitState t ψIn α‖ = ‖ψIn‖ * ‖α‖ := by
  rw [circuitInitState_split_zero, norm_ketTensorUniv, norm_subKet, one_mul,
    norm_circuitInitNonTargetState]

/-- Norm of `circuitInitRestState hR rest α` equals `‖α‖`. -/
@[simp]
theorem norm_circuitInitRestState {n m : ℕ} {R : Finset (Fin (1 + n + m))}
    (hR : ∀ q ∈ R, 1 ≤ q.1 ∧ q.1 < 1 + n)
    (rest : Fin n → Bool) (α : QuantumInformation.QubitSpace m) :
    ‖circuitInitRestState hR rest α‖ = ‖α‖ := by
  let ψ₀ : SubQubitSpace R := subKet R (fun _ ↦ false)
  have hsplit := circuitInitState_embedInputState_split_R hR ψ₀ rest α
  have hn := congrArg norm hsplit
  rw [norm_circuitInitState, norm_embedInputState, norm_ketTensorUniv, norm_subKet,
    one_mul, one_mul] at hn
  exact hn.symm

private noncomputable def initGoodBit {n m : ℕ} (R : Finset (Fin (1 + n + m)))
    (rest : Fin n → Bool) (q : Fin (1 + n + m)) (b : Bool) : Bool := by
  classical
  exact if h0 : q.1 = 0 then decide (b = false)
  else if h1 : q.1 < 1 + n then
    if q ∈ R then true else decide (b = rest ⟨q.1 - 1, by omega⟩)
  else true

private lemma forall_initGoodBit_iff {n m : ℕ} (R : Finset (Fin (1 + n + m)))
    (rest : Fin n → Bool) (z : Fin (1 + n + m) → Bool) :
    (∀ q : Fin (1 + n + m), initGoodBit R rest q (z q) = true) ↔
      (z 0 = false ∧
        ∀ i : Fin n, (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∉ R →
          z ⟨1 + i.1, by omega⟩ = rest i) := by
  classical
  constructor
  · intro h
    have h0 := h 0
    simp only [initGoodBit, Fin.val_zero, ↓reduceDIte, decide_eq_true_eq] at h0
    refine ⟨h0, fun i hiR ↦ ?_⟩
    have hq := h ⟨1 + i.1, by omega⟩
    have hq0 : (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)).1 ≠ 0 := by dsimp; omega
    have hq1 : (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)).1 < 1 + n := by dsimp; omega
    simp only [initGoodBit, hq0, ↓reduceDIte, hq1, hiR, ↓reduceIte, decide_eq_true_eq] at hq
    simpa using hq
  · rintro ⟨hz0, hrest⟩ q
    by_cases hq0 : q.1 = 0
    · have hq_eq : q = 0 := Fin.ext (by simpa using hq0)
      rw [hq_eq]
      simp [initGoodBit, hz0]
    · by_cases hq1 : q.1 < 1 + n
      · simp only [initGoodBit, hq0, ↓reduceDIte, hq1]
        by_cases hqR : q ∈ R
        · simp [hqR]
        · have hq_eq : (⟨1 + (q.1 - 1), by omega⟩ : Fin (1 + n + m)) = q :=
            Fin.ext (by dsimp; omega)
          have hz := hrest ⟨q.1 - 1, by omega⟩ (hq_eq ▸ hqR)
          simp only [hqR, ↓reduceIte, decide_eq_true_eq]
          rwa [hq_eq] at hz
      · simp [initGoodBit, hq0, hq1]

private lemma forall_initGoodBit_split {n m : ℕ} (R A : Finset (Fin (1 + n + m)))
    (rest : Fin n → Bool) (z : Fin (1 + n + m) → Bool) :
    (∀ q : Fin (1 + n + m), initGoodBit R rest q (z q) = true) ↔
      (∀ q : A, initGoodBit R rest q.1 (z q.1) = true) ∧
        (∀ q : (Finset.univ \ A : Finset (Fin (1 + n + m))),
          initGoodBit R rest q.1 (z q.1) = true) := by
  constructor
  · intro h
    exact ⟨fun q ↦ h q.1, fun q ↦ h q.1⟩
  · rintro ⟨hA, hAc⟩ q
    by_cases hqA : q ∈ A
    · exact hA ⟨q, hqA⟩
    · exact hAc ⟨q, Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hqA⟩⟩

private lemma initGoodBit_mul_assoc {n m : ℕ} (R A : Finset (Fin (1 + n + m)))
    (rest : Fin n → Bool) (z : Fin (1 + n + m) → Bool) (u v : ℂ) :
    (if z 0 = false then (1 : ℂ) else 0) *
        (if ∀ i : Fin n, (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∉ R →
            z ⟨1 + i.1, by omega⟩ = rest i then u else 0) * v =
      (if ∀ q : A, initGoodBit R rest q.1 (z q.1) = true then (1 : ℂ) else 0) *
        ((if ∀ q : (Finset.univ \ A : Finset (Fin (1 + n + m))),
            initGoodBit R rest q.1 (z q.1) = true then (1 : ℂ) else 0) * u) * v := by
  have hcond :
      (z 0 = false ∧
        ∀ i : Fin n, (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∉ R →
          z ⟨1 + i.1, by omega⟩ = rest i) ↔
      ((∀ q : A, initGoodBit R rest q.1 (z q.1) = true) ∧
        ∀ q : (Finset.univ \ A : Finset (Fin (1 + n + m))),
          initGoodBit R rest q.1 (z q.1) = true) :=
    (forall_initGoodBit_iff R rest z).symm.trans (forall_initGoodBit_split R A rest z)
  by_cases hz0 : z 0 = false
  · by_cases hrest :
        ∀ i : Fin n, (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∉ R →
          z ⟨1 + i.1, by omega⟩ = rest i
    · obtain ⟨hA, hAc⟩ := hcond.mp ⟨hz0, hrest⟩
      rw [ite_eq_left hz0, ite_eq_left hrest, ite_eq_left hA, ite_eq_left hAc]
      ring
    · have hnot : ¬ ((∀ q : A, initGoodBit R rest q.1 (z q.1) = true) ∧
          ∀ q : (Finset.univ \ A : Finset (Fin (1 + n + m))),
            initGoodBit R rest q.1 (z q.1) = true) := fun h ↦ hrest (hcond.mpr h).2
      rw [not_and_or] at hnot
      rw [ite_eq_left hz0, ite_eq_right hrest]
      rcases hnot with hA | hAc
      · rw [ite_eq_right hA]; ring
      · rw [ite_eq_right hAc]; ring
  · have hnot : ¬ ((∀ q : A, initGoodBit R rest q.1 (z q.1) = true) ∧
        ∀ q : (Finset.univ \ A : Finset (Fin (1 + n + m))),
          initGoodBit R rest q.1 (z q.1) = true) := fun h ↦ hz0 (hcond.mpr h).1
    rw [not_and_or] at hnot
    rw [ite_eq_right hz0]
    rcases hnot with hA | hAc
    · rw [ite_eq_right hA]; ring
    · rw [ite_eq_right hAc]; ring

/-- Whenever $R \subseteq \mathrm{Finset.univ} \setminus A$ and $A$ does not split the ancilla
register (either $A$ contains no ancilla qubits or $A$ contains all ancilla qubits),
`circuitInitState false (embedInputState hR ψR rest) α` separates across
`{A, Finset.univ \ A}` with an $A$-factor independent of $\psi_R$. -/
theorem circuitInitState_embedInputState_separatesAt_of_subset {n m : ℕ}
    {R A : Finset (Fin (1 + n + m))} (hR : ∀ q ∈ R, 1 ≤ q.1 ∧ q.1 < 1 + n)
    (hRA : R ⊆ Finset.univ \ A)
    (hA_anc : (∀ q ∈ A, q.1 < 1 + n) ∨ (∀ q : Fin (1 + n + m), 1 + n ≤ q.1 → q ∈ A))
    (rest : Fin n → Bool) (α : QuantumInformation.QubitSpace m) :
    ∃ φA : SubQubitSpace A, ∀ ψR : SubQubitSpace R,
      ∃ φAc : SubQubitSpace (Finset.univ \ A),
        circuitInitState false (embedInputState hR ψR rest) α =
          ketTensorUniv disjoint_sdiff_self_right
            (Finset.union_sdiff_of_subset (Finset.subset_univ A)) φA φAc := by
  rcases hA_anc with hnoAnc | hallAnc
  · let φA : SubQubitSpace A :=
      WithLp.toLp 2 fun y : A → Bool ↦
        if ∀ q : A, initGoodBit R rest q.1 (y q) = true then (1 : ℂ) else 0
    refine ⟨φA, fun ψR ↦ ?_⟩
    let φAc : SubQubitSpace (Finset.univ \ A) :=
      WithLp.toLp 2 fun w : (Finset.univ \ A : Finset (Fin (1 + n + m))) → Bool ↦
        (if ∀ q : (Finset.univ \ A : Finset (Fin (1 + n + m))),
            initGoodBit R rest q.1 (w q) = true then (1 : ℂ) else 0) *
          ψR.ofLp (fun q : R ↦ w ⟨q.1, hRA q.2⟩) *
          α.ofLp (fun j : Fin m ↦ w ⟨⟨1 + n + j.1, by omega⟩, Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ _, fun hjA ↦ by
              have hlt := hnoAnc _ hjA
              have hj : (⟨1 + n + j.1, by omega⟩ : Fin (1 + n + m)).1 = 1 + n + j.1 := rfl
              omega⟩⟩)
    refine ⟨φAc, ?_⟩
    ext z
    rw [circuitInitState_apply, embedInputState_apply, ketTensorUniv_apply]
    have hsub :
        (fun q : R ↦ z ⟨1 + (q.1.1 - 1), by have := hR q.1 q.2; omega⟩) =
          fun q : R ↦ z q.1 := by
      ext q; congr 1; exact Fin.ext (by have := (hR q.1 q.2).1; dsimp; omega)
    rw [hsub]
    dsimp [φA, φAc]
    have hm := initGoodBit_mul_assoc R A rest z (ψR.ofLp fun q : R ↦ z q.1)
      (α.ofLp fun j : Fin m ↦ z ⟨1 + n + j.1, by omega⟩)
    rw [hm]
    ring
  · let φA : SubQubitSpace A :=
      WithLp.toLp 2 fun y : A → Bool ↦
        (if ∀ q : A, initGoodBit R rest q.1 (y q) = true then (1 : ℂ) else 0) *
          α.ofLp (fun j : Fin m ↦ y ⟨⟨1 + n + j.1, by omega⟩, hallAnc _ (by dsimp; omega)⟩)
    refine ⟨φA, fun ψR ↦ ?_⟩
    let φAc : SubQubitSpace (Finset.univ \ A) :=
      WithLp.toLp 2 fun w : (Finset.univ \ A : Finset (Fin (1 + n + m))) → Bool ↦
        (if ∀ q : (Finset.univ \ A : Finset (Fin (1 + n + m))),
            initGoodBit R rest q.1 (w q) = true then (1 : ℂ) else 0) *
          ψR.ofLp (fun q : R ↦ w ⟨q.1, hRA q.2⟩)
    refine ⟨φAc, ?_⟩
    ext z
    rw [circuitInitState_apply, embedInputState_apply, ketTensorUniv_apply]
    have hsub :
        (fun q : R ↦ z ⟨1 + (q.1.1 - 1), by have := hR q.1 q.2; omega⟩) =
          fun q : R ↦ z q.1 := by
      ext q; congr 1; exact Fin.ext (by have := (hR q.1 q.2).1; dsimp; omega)
    rw [hsub]
    dsimp [φA, φAc]
    have hm := initGoodBit_mul_assoc R A rest z (ψR.ofLp fun q : R ↦ z q.1)
      (α.ofLp fun j : Fin m ↦ z ⟨1 + n + j.1, by omega⟩)
    rw [hm]
    ring

end PureParityAndInputEmbedding

end Papers.arxiv_2504_06433
