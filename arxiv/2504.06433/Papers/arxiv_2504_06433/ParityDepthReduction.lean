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
public import Papers.arxiv_2504_06433.ParityCircuitReduction
public import Papers.arxiv_2504_06433.TargetProjectionBridges

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Basic

/-!
# Depth-1 Impossibility, Pass-Through Reduction, and Depth-2 Target-Gate Necessity

Formalizes depth-1 impossibility, pass-through / non-multiqubit-target
depth reduction, and the depth-2 structural corollary from `main.tex`
(`arXiv:2504.06433v1`), for both standard $\mathrm{QAC}$ circuits and generalized controlled-phase
circuits (Remark 6.11).

## Source correspondence

- `main.tex` (`arXiv:2504.06433v1`):
  - Section 6: `cPhase_depth_one_not_weaklyComputes_parity`,
    `qac_depth_one_not_weaklyComputes_parity`
  - Section 6:
    `cPhase_exists_depth_pred_of_passThrough_or_no_multiqubit`,
    `qac_exists_depth_pred_of_passThrough_or_no_multiqubit`
  - Section 6:
    `cPhase_depth_two_target_gate_and_not_passThrough`,
    `qac_depth_two_target_gate_and_not_passThrough`

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2504_06433

/-! ### Section 1: Depth-1 Impossibility -/

section DepthOneLowerBound

private lemma circuitInitState_ket_split_input {n m : ℕ} (q : Fin (1 + n + m))
    (hq : 1 ≤ q.1 ∧ q.1 < 1 + n) (b : Bool) (rest : Fin n → Bool)
    (α : QuantumInformation.QubitSpace m) :
    let hR : ∀ p ∈ ({q} : Finset (Fin (1 + n + m))), 1 ≤ p.1 ∧ p.1 < 1 + n := fun p hp ↦ by
      rw [Finset.mem_singleton.mp hp]; exact hq
    circuitInitState false
        (QuantumInformation.ket (Function.update rest ⟨q.1 - 1, by omega⟩ b)) α =
      ketTensorUniv disjoint_sdiff_self_right
        (Finset.union_sdiff_of_subset (Finset.subset_univ {q}))
        (subKet {q} (fun _ ↦ b)) (circuitInitRestState hR rest α) := by
  intro hR
  let R : Finset (Fin (1 + n + m)) := {q}
  let s : R → Bool := fun _ ↦ b
  have hq1 : 1 ≤ q.1 := hq.1
  have hext : extendInputBitstring R s rest =
      Function.update rest ⟨q.1 - 1, by omega⟩ b := by
    ext i
    by_cases hi : (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) = q
    · have hieq : i = ⟨q.1 - 1, by omega⟩ := Fin.ext (by
        have hv := congrArg Fin.val hi
        dsimp at hv ⊢
        omega)
      have hiR : (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∈ R := Finset.mem_singleton.mpr hi
      rw [extendInputBitstring_apply, dite_eq_left hiR]
      dsimp only [s]
      rw [hieq, Function.update_self]
    · have hne : i ≠ ⟨q.1 - 1, by omega⟩ := fun h ↦
        hi (Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv ⊢; omega))
      have hni : (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∉ R := Finset.notMem_singleton.mpr hi
      rw [extendInputBitstring_apply, dite_eq_right hni, Function.update_of_ne hne]
  rw [← hext, ← embedInputState_subKet hR s rest, circuitInitState_embedInputState_split_R hR]

/-- No depth-$1$ `CPhaseQACCircuit` weakly computes `parityBool` for $n \ge 2$. -/
theorem cPhase_depth_one_not_weaklyComputes_parity {n m : ℕ} (hn : 2 ≤ n)
    (C : CPhaseQACCircuit 1 (1 + n + m)) :
    ¬ CPhaseWeaklyComputes C parityBool := by
  rintro ⟨α, hαnorm, hcomp⟩
  have hdisj0 : Disjoint ({0} : Finset (Fin (1 + n + m))) (Finset.univ.erase 0) :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase 0 _)
  have hcov0 : ({0} : Finset (Fin (1 + n + m))) ∪ Finset.univ.erase 0 = Finset.univ :=
    Finset.insert_erase (Finset.mem_univ 0)
  let C' := C.pruneUnitPhases
  have hC' : CPhaseAlphaComputes C' parityBool α := by
    refine ⟨hαnorm, fun x ↦ ?_⟩
    simpa [C', CPhaseQACCircuit.pruneUnitPhases_cPhaseQacEval] using hcomp x
  let L₀₅ := C'.singleLayers 0
  let L₁ := C'.cPhaseLayers 0
  let L₁₅ := C'.singleLayers 1
  let S := L₁.clusterAt 0
  let q₁ : Fin (1 + n + m) := ⟨1, by omega⟩
  let q₂ : Fin (1 + n + m) := ⟨2, by omega⟩
  have hq₁ : 1 ≤ q₁.1 ∧ q₁.1 < 1 + n := ⟨by dsimp [q₁]; omega, by dsimp [q₁]; omega⟩
  have hq₂ : 1 ≤ q₂.1 ∧ q₂.1 < 1 + n := ⟨by dsimp [q₂]; omega, by dsimp [q₂]; omega⟩
  have hq₁_ne0 : q₁ ≠ 0 := Fin.ne_of_val_ne (by dsimp [q₁]; omega)
  have hq₂_ne0 : q₂ ≠ 0 := Fin.ne_of_val_ne (by dsimp [q₂]; omega)
  by_cases hboth : q₁ ∈ S ∧ q₂ ∈ S
  · let R : Finset (Fin (1 + n + m)) := {q₁, q₂}
    have hq₁₂ : q₁ ≠ q₂ := Fin.ne_of_val_ne (by dsimp [q₁, q₂]; omega)
    have hRcard : R.card = 2 := Finset.card_pair hq₁₂
    have hRin : ∀ q ∈ R, 1 ≤ q.1 ∧ q.1 < 1 + n := fun q hq ↦ by
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact hq₁
      · rw [Finset.mem_singleton.mp hq']; exact hq₂
    have hRS : R ⊆ S := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact hboth.1
      · rw [Finset.mem_singleton.mp hq']; exact hboth.2
    have hS_in : S ∈ L₁.gates := by
      cases hinc : L₁.incidentGate 0 with
      | none =>
          have hS0 : S = {0} := L₁.clusterAt_eq_singleton_of_none hinc
          rw [hS0] at hboth
          exact absurd (Finset.mem_singleton.mp hboth.1) hq₁_ne0
      | some T =>
          have hST : S = T := L₁.clusterAt_eq_of_incidentGate_some hinc
          exact hST ▸ (CPhaseLayer.incidentGate_eq_some_iff.mp hinc).1
    have h0S : (0 : Fin (1 + n + m)) ∈ S := L₁.mem_clusterAt_self 0
    let U₀ : Fin 1 → (SubQubitSpace R →ₗ[ℂ] SubQubitSpace R) :=
      fun _ ↦ subSingleQubitLayerOp (fun q : R ↦ L₀₅ q.1)
    have hU₀ : ∀ i ψ, ‖U₀ i ψ‖ = ‖ψ‖ := fun _ ψ ↦ norm_subSingleQubitLayerOp _ ψ
    have h0R : (0 : Fin (1 + n + m)) ∉ R := fun h ↦ by
      rcases Finset.mem_insert.mp h with h0 | h0
      · exact hq₁_ne0 h0.symm
      · exact hq₂_ne0 (Finset.mem_singleton.mp h0).symm
    have heval_norm : ∀ b : Bool,
        ∃ ψR : SubQubitSpace R,
          QuantumInformation.IsNormalizedState ψR ∧
          ψR ∈ subParitySubspace R b ∧
          ‖targetZeroProj (C'.cPhaseQacEval
            (circuitInitState false (embedInputState hRin ψR (fun _ ↦ false)) α))‖ =
            ‖targetZeroProj (singleQubitOp 0 ((L₁₅ 0).gateComp (L₀₅ 0))
              (circuitInitState false (embedInputState hRin ψR (fun _ ↦ false)) α))‖ := by
      intro b
      obtain ⟨ψR, hψnorm, hψpar, hkill⟩ :=
        exists_subParity_inner_allOnes_eq_zero R (by omega) (by rw [hRcard]; decide) U₀ hU₀ b
      refine ⟨ψR, hψnorm, hψpar, ?_⟩
      have hdisj : Disjoint R (Finset.univ \ R) := disjoint_sdiff_self_right
      have hcov : R ∪ (Finset.univ \ R) = Finset.univ :=
        Finset.union_sdiff_of_subset (Finset.subset_univ R)
      have hinit := circuitInitState_embedInputState_split_R hRin ψR (fun _ ↦ false) α
      have hL₀₅ : singleQubitLayerOp L₀₅ (ketTensorUniv hdisj hcov ψR
          (circuitInitRestState hRin (fun _ ↦ false) α)) =
          ketTensorUniv hdisj hcov (U₀ 0 ψR)
            (subSingleQubitLayerOp (fun q : (Finset.univ \ R : Finset _) ↦ L₀₅ q.1)
              (circuitInitRestState hRin (fun _ ↦ false) α)) :=
        singleQubitLayerOp_ketTensorUniv hdisj hcov L₀₅ ψR _
      have hgate_off :
          cPhaseGate (L₁.phase S) S (singleQubitLayerOp L₀₅
            (circuitInitState false (embedInputState hRin ψR (fun _ ↦ false)) α)) =
          singleQubitLayerOp L₀₅
            (circuitInitState false (embedInputState hRin ψR (fun _ ↦ false)) α) := by
        rw [hinit, hL₀₅]
        exact cPhaseGate_eq_self_of_inner_subKet_allOnes_eq_zero hRS (L₁.phase S) (hkill 0) _
      have hL₁_erase :
          L₁.op (singleQubitLayerOp L₀₅
            (circuitInitState false (embedInputState hRin ψR (fun _ ↦ false)) α)) =
          (L₁.erase S).op (singleQubitLayerOp L₀₅
            (circuitInitState false (embedInputState hRin ψR (fun _ ↦ false)) α)) :=
        L₁.op_eq_erase_of_cPhaseGate_eq_self hgate_off
      have h0_erase : ∀ T ∈ (L₁.erase S).gates, (0 : Fin (1 + n + m)) ∉ T := fun T hT h0T ↦ by
        have hTS : T ≠ S := (Finset.mem_erase.mp hT).1
        have hTin : T ∈ L₁.gates := Finset.erase_subset S L₁.gates hT
        exact Finset.disjoint_left.mp (L₁.disjoint hTin hS_in hTS) h0T h0S
      rw [CPhaseQACCircuit.cPhaseQacEval_one, LinearMap.comp_apply, LinearMap.comp_apply]
      change ‖targetZeroProj (singleQubitLayerOp L₁₅ (L₁.op (singleQubitLayerOp L₀₅ _)))‖ = _
      rw [hL₁_erase, norm_targetZeroProj_singleQubitLayerOp L₁₅,
        ← LinearMap.comp_apply (singleQubitOp 0 (L₁₅ 0)) (L₁.erase S).op,
        cPhaseLayer_op_comm_singleQubitOp_of_notMem (L₁.erase S) h0_erase (L₁₅ 0),
        LinearMap.comp_apply, norm_targetZeroProj_cPhaseLayer_op,
        singleQubitLayerOp_eq_singleQubitOp_comp_erase L₀₅,
        ← singleQubitLayerSubsetOp_erase_comm_singleQubitOp_zero L₀₅ (L₀₅ 0),
        LinearMap.comp_apply,
        ← LinearMap.comp_apply (singleQubitOp 0 (L₁₅ 0))
          (singleQubitLayerSubsetOp L₀₅ (Finset.univ.erase 0)),
        ← singleQubitLayerSubsetOp_erase_comm_singleQubitOp_zero L₀₅ (L₁₅ 0),
        LinearMap.comp_apply,
        norm_targetZeroProj_singleQubitLayerSubsetOp L₀₅ (Finset.notMem_erase 0 Finset.univ),
        ← LinearMap.comp_apply (singleQubitOp 0 (L₁₅ 0)) (singleQubitOp 0 (L₀₅ 0)),
        singleQubitOp_comp]
    obtain ⟨ψ₀, hψ₀norm, hψ₀par, heq₀⟩ := heval_norm false
    obtain ⟨ψ₁, hψ₁norm, hψ₁par, heq₁⟩ := heval_norm true
    have hsub₀ := embedInputState_mem_paritySubspace hRin hψ₀par (fun _ ↦ false)
    have hsub₁ := embedInputState_mem_paritySubspace hRin hψ₁par (fun _ ↦ false)
    rw [restOutBitstring_false, bitParity_zeros, Bool.xor_false] at hsub₀ hsub₁
    obtain ⟨φ₀, hφ₀⟩ := cPhase_alphaComputes_parityBool_pureParity hC' hsub₀
    obtain ⟨φ₁, hφ₁⟩ := cPhase_alphaComputes_parityBool_pureParity hC' hsub₁
    replace hφ₀ : C'.cPhaseQacEval
        (circuitInitState false (embedInputState hRin ψ₀ (fun _ ↦ false)) α) =
      ketTensorUniv hdisj0 hcov0 (subKet {0} (fun _ ↦ false)) φ₀ := hφ₀
    replace hφ₁ : C'.cPhaseQacEval
        (circuitInitState false (embedInputState hRin ψ₁ (fun _ ↦ false)) α) =
      ketTensorUniv hdisj0 hcov0 (subKet {0} (fun _ ↦ true)) φ₁ := hφ₁
    have hφ₀norm : ‖φ₀‖ = 1 := by
      have hn0 := congrArg norm hφ₀
      rw [C'.norm_cPhaseQacEval, norm_circuitInitState, norm_embedInputState,
        hψ₀norm.norm_eq_one, hαnorm.norm_eq_one, mul_one, norm_ketTensorUniv, norm_subKet,
        one_mul] at hn0
      exact hn0.symm
    have hleft_const : ∀ ψR (hnorm : QuantumInformation.IsNormalizedState ψR),
        ‖targetZeroProj (singleQubitOp 0 ((L₁₅ 0).gateComp (L₀₅ 0))
          (circuitInitState false (embedInputState hRin ψR (fun _ ↦ false)) α))‖ =
        ‖subTargetZeroProj (Finset.mem_singleton_self (0 : Fin (1 + n + m)))
          (subSingleQubitOp ⟨0, Finset.mem_singleton_self 0⟩
            ((L₁₅ 0).gateComp (L₀₅ 0)) (subKet {0} (fun _ ↦ false)))‖ := fun ψR hnorm ↦ by
      rw [circuitInitState_split_zero,
        singleQubitOp_ketTensorUniv_left _ _ ⟨0, Finset.mem_singleton_self 0⟩,
        norm_targetZeroProj_ketTensorUniv_left _ _ (Finset.mem_singleton_self 0),
        norm_circuitInitNonTargetState, norm_embedInputState, hnorm.norm_eq_one, hαnorm.norm_eq_one,
        mul_one, mul_one]
    have h1 : ‖targetZeroProj (C'.cPhaseQacEval
        (circuitInitState false (embedInputState hRin ψ₀ (fun _ ↦ false)) α))‖ = 1 := by
      rw [hφ₀, norm_targetZeroProj_subKet_zero]
      simp [hφ₀norm]
    have h0 : ‖targetZeroProj (C'.cPhaseQacEval
        (circuitInitState false (embedInputState hRin ψ₁ (fun _ ↦ false)) α))‖ = 0 := by
      rw [hφ₁, norm_targetZeroProj_subKet_zero]
      simp
    rw [heq₀, hleft_const ψ₀ hψ₀norm] at h1
    rw [heq₁, hleft_const ψ₁ hψ₁norm] at h0
    linarith [h1, h0]
  · have hex : ∃ q : Fin (1 + n + m), (1 ≤ q.1 ∧ q.1 < 1 + n) ∧ q ∉ S := by
      by_cases h1 : q₁ ∈ S
      · exact ⟨q₂, hq₂, fun h2 ↦ hboth ⟨h1, h2⟩⟩
      · exact ⟨q₁, hq₁, h1⟩
    rcases hex with ⟨q, hq_in, hqnS⟩
    have hq0 : q ≠ 0 := fun h ↦ by
      have h1 := hq_in.1
      simp [h] at h1
    let rest : Fin n → Bool := fun _ ↦ false
    let x₀ := Function.update rest ⟨q.1 - 1, by omega⟩ false
    let x₁ := Function.update rest ⟨q.1 - 1, by omega⟩ true
    have hpar_eq : bitParity x₀ = false ∧ bitParity x₁ = true := by
      have hx₀ : x₀ = rest := Function.update_eq_self _ _
      have hx₁ : x₁ = QuantumInformation.bitFlip ⟨q.1 - 1, by omega⟩ rest := rfl
      rw [hx₀, hx₁, bitParity_bitFlip, bitParity_zeros]
      exact ⟨rfl, rfl⟩
    obtain ⟨φ₀, hφ₀⟩ := hcomp x₀
    obtain ⟨φ₁, hφ₁⟩ := hcomp x₁
    have hφ₀' : C'.cPhaseQacEval (circuitInitState false (QuantumInformation.ket x₀) α) =
        ketTensorUniv hdisj0 hcov0 (subKet {0} (fun _ ↦ false)) φ₀ := by
      simpa [C', CPhaseQACCircuit.pruneUnitPhases_cPhaseQacEval, parityBool_def, hpar_eq.1]
        using hφ₀
    have hφ₁' : C'.cPhaseQacEval (circuitInitState false (QuantumInformation.ket x₁) α) =
        ketTensorUniv hdisj0 hcov0 (subKet {0} (fun _ ↦ true)) φ₁ := by
      simpa [C', CPhaseQACCircuit.pruneUnitPhases_cPhaseQacEval, parityBool_def, hpar_eq.2]
        using hφ₁
    have hφ₀norm : ‖φ₀‖ = 1 := by
      have hn0 := congrArg norm hφ₀'
      rw [C'.norm_cPhaseQacEval, norm_circuitInitState, QuantumInformation.norm_ket,
        hαnorm.norm_eq_one, mul_one, norm_ketTensorUniv, norm_subKet, one_mul] at hn0
      exact hn0.symm
    let η₀ : ℂ := match L₁.incidentGate 0 with | none => 1 | some T => L₁.phase T
    have hL₁_split : ∀ ψ : QuantumInformation.QubitSpace (1 + n + m),
        ∃ U_n0 : QuantumInformation.QubitSpace (1 + n + m) →ₗ[ℂ]
            QuantumInformation.QubitSpace (1 + n + m),
          (∀ φ, ‖targetZeroProj (U_n0 φ)‖ = ‖targetZeroProj φ‖) ∧
          (∀ V, U_n0 ∘ₗ singleQubitOp 0 V = singleQubitOp 0 V ∘ₗ U_n0) ∧
          L₁.op ψ = U_n0 (cPhaseGate η₀ S ψ) := by
      intro ψ
      cases hinc : L₁.incidentGate 0 with
      | none =>
          have h0_all : ∀ T ∈ L₁.gates, (0 : Fin (1 + n + m)) ∉ T :=
            CPhaseLayer.incidentGate_eq_none_iff.mp hinc
          refine ⟨L₁.op, norm_targetZeroProj_cPhaseLayer_op L₁,
            fun V ↦ (cPhaseLayer_op_comm_singleQubitOp_of_notMem L₁ h0_all V).symm, ?_⟩
          have hη : η₀ = 1 := by dsimp [η₀]; rw [hinc]
          have hid : cPhaseGate 1 S = LinearMap.id := by ext φ z; simp [cPhaseGate_apply]
          rw [hη, hid, LinearMap.id_apply]
      | some T =>
          obtain ⟨hT, h0T⟩ := CPhaseLayer.incidentGate_eq_some_iff.mp hinc
          have hST : S = T := L₁.clusterAt_eq_of_mem hT h0T
          have h0_erase : ∀ U ∈ (L₁.erase T).gates, (0 : Fin (1 + n + m)) ∉ U := fun U hU h0U ↦ by
            have hUT : U ≠ T := (Finset.mem_erase.mp hU).1
            exact Finset.disjoint_left.mp (L₁.disjoint (Finset.erase_subset T L₁.gates hU) hT hUT)
              h0U h0T
          refine ⟨(L₁.erase T).op, norm_targetZeroProj_cPhaseLayer_op (L₁.erase T),
            fun V ↦ (cPhaseLayer_op_comm_singleQubitOp_of_notMem (L₁.erase T) h0_erase V).symm, ?_⟩
          have hη : η₀ = L₁.phase T := by dsimp [η₀]; rw [hinc]
          rw [hη, L₁.op_eq_erase_comp hT, LinearMap.comp_apply, hST]
    let hq_R : ∀ p ∈ ({q} : Finset (Fin (1 + n + m))), 1 ≤ p.1 ∧ p.1 < 1 + n := fun p hp ↦ by
      rw [Finset.mem_singleton.mp hp]; exact hq_in
    let φRest : SubQubitSpace (Finset.univ \ ({q} : Finset (Fin (1 + n + m)))) :=
      circuitInitRestState hq_R rest α
    have heval_b : ∀ b : Bool,
        ‖targetZeroProj (C'.cPhaseQacEval
          (circuitInitState false (QuantumInformation.ket
            (Function.update rest ⟨q.1 - 1, by omega⟩ b)) α))‖ =
        ‖targetZeroProj (singleQubitOp 0 (L₁₅ 0) (cPhaseGate η₀ S
          (singleQubitLayerSubsetOp L₀₅ (Finset.univ.erase q)
            (ketTensorUniv disjoint_sdiff_self_right
              (Finset.union_sdiff_of_subset (Finset.subset_univ {q}))
              (subKet {q} (fun _ ↦ b)) φRest))))‖ := by
      intro b
      have hinit := circuitInitState_ket_split_input q hq_in b rest α
      obtain ⟨U_n0, hU_norm, hU_comm, hL₁eq⟩ :=
        hL₁_split (singleQubitLayerOp L₀₅ (circuitInitState false
          (QuantumInformation.ket (Function.update rest ⟨q.1 - 1, by omega⟩ b)) α))
      rw [CPhaseQACCircuit.cPhaseQacEval_one, LinearMap.comp_apply, LinearMap.comp_apply]
      change ‖targetZeroProj (singleQubitLayerOp L₁₅ (L₁.op _))‖ = _
      rw [norm_targetZeroProj_singleQubitLayerOp L₁₅, hL₁eq,
        ← LinearMap.comp_apply (singleQubitOp 0 (L₁₅ 0)) U_n0,
        ← hU_comm (L₁₅ 0), LinearMap.comp_apply, hU_norm]
      have hL₀₅q : singleQubitLayerOp L₀₅ =
          singleQubitOp q (L₀₅ q) ∘ₗ singleQubitLayerSubsetOp L₀₅ (Finset.univ.erase q) := by
        change singleQubitLayerSubsetOp L₀₅ Finset.univ = _
        conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ q)]
        rw [singleQubitLayerSubsetOp_insert L₀₅ (Finset.notMem_erase q Finset.univ)]
      have hq_comm1 : singleQubitOp 0 (L₁₅ 0) ∘ₗ cPhaseGate η₀ S ∘ₗ singleQubitOp q (L₀₅ q) =
          singleQubitOp q (L₀₅ q) ∘ₗ singleQubitOp 0 (L₁₅ 0) ∘ₗ cPhaseGate η₀ S := by
        calc
          singleQubitOp 0 (L₁₅ 0) ∘ₗ cPhaseGate η₀ S ∘ₗ singleQubitOp q (L₀₅ q)
              = singleQubitOp 0 (L₁₅ 0) ∘ₗ (singleQubitOp q (L₀₅ q) ∘ₗ cPhaseGate η₀ S) := by
                rw [← cPhaseGate_comm_singleQubitOp_of_notMem hqnS η₀ (L₀₅ q)]
          _ = (singleQubitOp 0 (L₁₅ 0) ∘ₗ singleQubitOp q (L₀₅ q)) ∘ₗ cPhaseGate η₀ S := by
                rw [← LinearMap.comp_assoc]
          _ = (singleQubitOp q (L₀₅ q) ∘ₗ singleQubitOp 0 (L₁₅ 0)) ∘ₗ cPhaseGate η₀ S := by
                rw [singleQubitOp_comm hq0.symm (L₁₅ 0) (L₀₅ q)]
          _ = singleQubitOp q (L₀₅ q) ∘ₗ singleQubitOp 0 (L₁₅ 0) ∘ₗ cPhaseGate η₀ S := by
                rw [LinearMap.comp_assoc]
      have hcomm2 :
          (singleQubitOp 0 (L₁₅ 0) ∘ₗ cPhaseGate η₀ S) ∘ₗ
              (singleQubitOp q (L₀₅ q) ∘ₗ singleQubitLayerSubsetOp L₀₅ (Finset.univ.erase q)) =
            singleQubitOp q (L₀₅ q) ∘ₗ
              (singleQubitOp 0 (L₁₅ 0) ∘ₗ cPhaseGate η₀ S ∘ₗ
                singleQubitLayerSubsetOp L₀₅ (Finset.univ.erase q)) := by
        calc
          (singleQubitOp 0 (L₁₅ 0) ∘ₗ cPhaseGate η₀ S) ∘ₗ
              (singleQubitOp q (L₀₅ q) ∘ₗ singleQubitLayerSubsetOp L₀₅ (Finset.univ.erase q))
              = (singleQubitOp 0 (L₁₅ 0) ∘ₗ cPhaseGate η₀ S ∘ₗ singleQubitOp q (L₀₅ q)) ∘ₗ
                  singleQubitLayerSubsetOp L₀₅ (Finset.univ.erase q) := by
                simp only [LinearMap.comp_assoc]
          _ = (singleQubitOp q (L₀₅ q) ∘ₗ singleQubitOp 0 (L₁₅ 0) ∘ₗ cPhaseGate η₀ S) ∘ₗ
                  singleQubitLayerSubsetOp L₀₅ (Finset.univ.erase q) := by
                rw [hq_comm1]
          _ = singleQubitOp q (L₀₅ q) ∘ₗ
                (singleQubitOp 0 (L₁₅ 0) ∘ₗ cPhaseGate η₀ S ∘ₗ
                  singleQubitLayerSubsetOp L₀₅ (Finset.univ.erase q)) := by
                simp only [LinearMap.comp_assoc]
      rw [hL₀₅q, ← LinearMap.comp_apply (singleQubitOp 0 (L₁₅ 0)) (cPhaseGate η₀ S),
        ← LinearMap.comp_apply (singleQubitOp 0 (L₁₅ 0) ∘ₗ cPhaseGate η₀ S), hcomm2,
        LinearMap.comp_apply (singleQubitOp q (L₀₅ q)),
        norm_targetZeroProj_singleQubitOp_of_ne hq0, hinit]
      rfl
    have hcore_indep : ∀ (η : ℂ) (b : Bool)
        (φRest : SubQubitSpace (Finset.univ \ ({q} : Finset (Fin (1 + n + m))))),
        ‖targetZeroProj (singleQubitOp 0 (L₁₅ 0) (cPhaseGate η S
          (singleQubitLayerSubsetOp L₀₅ (Finset.univ.erase q)
            (ketTensorUniv disjoint_sdiff_self_right
              (Finset.union_sdiff_of_subset (Finset.subset_univ {q}))
              (subKet {q} (fun _ ↦ b)) φRest))))‖ =
        ‖subTargetZeroProj (Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ 0, Finset.notMem_singleton.mpr hq0.symm⟩)
          (subSingleQubitOp ⟨0, Finset.mem_sdiff.mpr
              ⟨Finset.mem_univ 0, Finset.notMem_singleton.mpr hq0.symm⟩⟩
            (L₁₅ 0)
            (subCPhaseGate η (S.subtype (· ∈ Finset.univ \ ({q} : Finset _)))
              (subSingleQubitLayerOp
                (fun j : (Finset.univ \ ({q} : Finset _) : Finset _) ↦ L₀₅ j.1) φRest)))‖ := by
      intro η b φRest'
      have hdisj : Disjoint ({q} : Finset (Fin (1 + n + m))) (Finset.univ \ {q}) :=
        disjoint_sdiff_self_right
      have hcov : ({q} : Finset (Fin (1 + n + m))) ∪ (Finset.univ \ {q}) = Finset.univ :=
        Finset.union_sdiff_of_subset (Finset.subset_univ {q})
      have h0mem : (0 : Fin (1 + n + m)) ∈ Finset.univ \ ({q} : Finset _) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ 0, Finset.notMem_singleton.mpr hq0.symm⟩
      have hSerase : S ⊆ Finset.univ \ ({q} : Finset _) := fun j hj ↦
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, fun hjq ↦ hqnS (Finset.mem_singleton.mp hjq ▸ hj)⟩
      let L₀₅' : SingleQubitLayer (1 + n + m) :=
        fun j ↦ if j = q then SingleQubitGate.gateId else L₀₅ j
      have hL₀₅'_op :
          singleQubitLayerOp L₀₅' = singleQubitLayerSubsetOp L₀₅ (Finset.univ.erase q) := by
        change singleQubitLayerSubsetOp L₀₅' Finset.univ = _
        conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ q)]
        rw [singleQubitLayerSubsetOp_insert L₀₅' (Finset.notMem_erase q Finset.univ),
          show L₀₅' q = SingleQubitGate.gateId from ite_eq_left rfl,
          singleQubitOp_gateId, LinearMap.id_comp]
        exact singleQubitLayerSubsetOp_congr (Finset.univ.erase q) fun j hj ↦
          ite_eq_right (Finset.ne_of_mem_erase hj)
      have hq_id :
          subSingleQubitLayerOp (fun j : ({q} : Finset (Fin (1 + n + m))) ↦ L₀₅' j.1) =
            LinearMap.id := by
        let f : ({q} : Finset (Fin (1 + n + m))) → SingleQubitGate := fun j ↦ L₀₅' j.1
        let qSub : ({q} : Finset (Fin (1 + n + m))) := ⟨q, Finset.mem_singleton_self q⟩
        change subSingleQubitLayerSubsetOp f Finset.univ = LinearMap.id
        have hu : (Finset.univ : Finset ({q} : Finset (Fin (1 + n + m)))) = {qSub} := by
          ext ⟨j, hj⟩
          exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Subtype.ext (Finset.mem_singleton.mp hj)),
            fun _ ↦ Finset.mem_univ _⟩
        rw [hu, show ({qSub} : Finset ({q} : Finset (Fin (1 + n + m)))) = insert qSub ∅ from rfl,
          subSingleQubitLayerSubsetOp_insert f (Finset.notMem_empty qSub),
          subSingleQubitLayerSubsetOp_empty f, LinearMap.comp_id]
        have hf : f qSub = SingleQubitGate.gateId := ite_eq_left rfl
        rw [hf, subSingleQubitOp_gateId]
      have hrest_eq :
          (fun j : (Finset.univ \ ({q} : Finset _) : Finset _) ↦ L₀₅' j.1) =
            fun j ↦ L₀₅ j.1 := by
        ext ⟨j, hj⟩
        have hjne : j ≠ q := fun h ↦ (Finset.mem_sdiff.mp hj).2 (Finset.mem_singleton.mpr h)
        simp [L₀₅', hjne]
      rw [← hL₀₅'_op, singleQubitLayerOp_ketTensorUniv hdisj hcov L₀₅', hq_id, LinearMap.id_apply,
        hrest_eq, cPhaseGate_ketTensorUniv_right hdisj hcov η hSerase,
        singleQubitOp_ketTensorUniv_right hdisj hcov ⟨0, h0mem⟩,
        norm_targetZeroProj_ketTensorUniv_right hdisj hcov h0mem, norm_subKet, one_mul]
    have heq₀ := heval_b false
    have heq₁ := heval_b true
    have h1 : ‖targetZeroProj (C'.cPhaseQacEval
        (circuitInitState false (QuantumInformation.ket x₀) α))‖ = 1 := by
      rw [hφ₀', norm_targetZeroProj_subKet_zero]
      simp [hφ₀norm]
    have h0 : ‖targetZeroProj (C'.cPhaseQacEval
        (circuitInitState false (QuantumInformation.ket x₁) α))‖ = 0 := by
      rw [hφ₁', norm_targetZeroProj_subKet_zero]
      simp
    change ‖targetZeroProj (C'.cPhaseQacEval (circuitInitState false
      (QuantumInformation.ket (Function.update rest ⟨q.1 - 1, _⟩ false)) α))‖ = 1 at h1
    change ‖targetZeroProj (C'.cPhaseQacEval (circuitInitState false
      (QuantumInformation.ket (Function.update rest ⟨q.1 - 1, _⟩ true)) α))‖ = 0 at h0
    rw [heq₀, hcore_indep] at h1
    rw [heq₁, hcore_indep] at h0
    linarith [h1, h0]

/-- No depth-$1$ `QACCircuit` weakly computes `parityBool` for $n \ge 2$. -/
theorem qac_depth_one_not_weaklyComputes_parity {n m : ℕ} (hn : 2 ≤ n)
    (C : QACCircuit 1 (1 + n + m)) :
    ¬ WeaklyComputes C parityBool := by
  rw [weaklyComputes_iff_cPhase]
  exact cPhase_depth_one_not_weaklyComputes_parity hn C.toCPhaseQACCircuit

end DepthOneLowerBound

/-! ### Section 4: Pass-Through and Target-Gate Depth Reduction -/

section TargetPassThroughReduction

private lemma exists_ketTensorUniv_subKet_zero_of_coord_eq_zero {r : ℕ} [NeZero r]
    (b : Bool) {ψ : QuantumInformation.QubitSpace r}
    (hz : ∀ z : Fin r → Bool, z 0 ≠ b → ψ.ofLp z = 0) :
    ∃ φ : SubQubitSpace (Finset.univ.erase (0 : Fin r)),
      ψ = ketTensorUniv
        (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase 0 Finset.univ))
        (Finset.insert_erase (Finset.mem_univ 0))
        (subKet {0} (fun _ ↦ b)) φ := by
  let B₀ : Finset (Fin r) := Finset.univ.erase 0
  have hdisj0 : Disjoint ({0} : Finset (Fin r)) B₀ :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase 0 Finset.univ)
  have hcov0 : ({0} : Finset (Fin r)) ∪ B₀ = Finset.univ :=
    Finset.insert_erase (Finset.mem_univ 0)
  let φ : SubQubitSpace B₀ := WithLp.toLp 2 fun y : B₀ → Bool ↦
    ψ.ofLp (fun k : Fin r ↦
      if hk : k = 0 then b else y ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩)
  refine ⟨φ, ?_⟩
  change ψ = ketTensorUniv hdisj0 hcov0 (subKet {0} (fun _ ↦ b)) φ
  ext z
  rw [ketTensorUniv_apply, subKet_apply]
  by_cases hz0 : z 0 = b
  · have hsub : (fun i : ({0} : Finset (Fin r)) ↦ z i.1) = fun _ ↦ b :=
      funext fun ⟨i, hi⟩ ↦ (Finset.mem_singleton.mp hi) ▸ hz0
    rw [ite_eq_left hsub, one_mul]
    dsimp only [φ]
    refine congrArg ψ.ofLp (funext fun k ↦ ?_)
    by_cases hk : k = 0
    · rw [dite_eq_left hk, hk, hz0]
    · rw [dite_eq_right hk]
  · have hne : (fun i : ({0} : Finset (Fin r)) ↦ z i.1) ≠ fun _ ↦ b :=
      fun h ↦ hz0 (congrFun h ⟨0, Finset.mem_singleton_self 0⟩)
    rw [ite_eq_right hne, zero_mul, hz z hz0]

private def CPhaseQACCircuit.postcomposeZero {d r : ℕ} [NeZero r]
    (C : CPhaseQACCircuit d r) (U : SingleQubitGate) : CPhaseQACCircuit d r where
  singleLayers i j :=
    if i = ⟨d, Nat.lt_succ_self d⟩ ∧ j = 0 then U.gateComp (C.singleLayers i j)
    else C.singleLayers i j
  cPhaseLayers := C.cPhaseLayers

private lemma CPhaseQACCircuit.postcomposeZero_cPhaseQacEval :
    ∀ {d r : ℕ} [NeZero r] (C : CPhaseQACCircuit d r) (U : SingleQubitGate),
      (C.postcomposeZero U).cPhaseQacEval = singleQubitOp 0 U ∘ₗ C.cPhaseQacEval
  | 0, _, _, C, U => by
      rw [CPhaseQACCircuit.cPhaseQacEval_zero, CPhaseQACCircuit.cPhaseQacEval_zero,
        singleQubitLayerOp_eq_singleQubitOp_comp_erase (C.singleLayers 0),
        singleQubitLayerOp_eq_singleQubitOp_comp_erase ((C.postcomposeZero U).singleLayers 0),
        ← LinearMap.comp_assoc, singleQubitOp_comp]
      have h0 : (C.postcomposeZero U).singleLayers 0 0 = U.gateComp (C.singleLayers 0 0) := by
        simp [CPhaseQACCircuit.postcomposeZero]
      have herase :
          singleQubitLayerSubsetOp ((C.postcomposeZero U).singleLayers 0) (Finset.univ.erase 0) =
            singleQubitLayerSubsetOp (C.singleLayers 0) (Finset.univ.erase 0) := by
        refine singleQubitLayerSubsetOp_congr (Finset.univ.erase 0) fun j hj ↦ ?_
        have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
        simp [CPhaseQACCircuit.postcomposeZero, hj0]
      rw [h0, herase]
  | d + 1, _, _, C, U => by
      rw [CPhaseQACCircuit.cPhaseQacEval_succ, CPhaseQACCircuit.cPhaseQacEval_succ]
      have htail : (C.postcomposeZero U).tail = C.tail.postcomposeZero U := by
        refine CPhaseQACCircuit.ext (funext fun i ↦ funext fun j ↦ ?_) (funext fun _ ↦ rfl)
        have hiff : i.succ = ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ ↔
            i = ⟨d, Nat.lt_succ_self d⟩ := by
          simp [Fin.ext_iff]
        simp only [CPhaseQACCircuit.tail_singleLayers, CPhaseQACCircuit.postcomposeZero, hiff]
      have hcp0 : (C.postcomposeZero U).cPhaseLayers 0 = C.cPhaseLayers 0 := rfl
      have h0 : (C.postcomposeZero U).singleLayers 0 = C.singleLayers 0 := by
        ext j
        have hne : (0 : Fin (d + 2)) ≠ ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
        simp [CPhaseQACCircuit.postcomposeZero, hne]
      rw [htail, hcp0, h0, CPhaseQACCircuit.postcomposeZero_cPhaseQacEval C.tail U,
        LinearMap.comp_assoc]

private def QACCircuit.postcomposeZero {d r : ℕ} [NeZero r]
    (C : QACCircuit d r) (U : SingleQubitGate) : QACCircuit d r where
  singleLayers i j :=
    if i = ⟨d, Nat.lt_succ_self d⟩ ∧ j = 0 then U.gateComp (C.singleLayers i j)
    else C.singleLayers i j
  czLayers := C.czLayers

private lemma QACCircuit.postcomposeZero_toCPhase {d r : ℕ} [NeZero r]
    (C : QACCircuit d r) (U : SingleQubitGate) :
    (C.postcomposeZero U).toCPhaseQACCircuit = C.toCPhaseQACCircuit.postcomposeZero U :=
  rfl

/-- For $d \ge 1$ (circuit depth $d + 1 \ge 2$), if $C$ $|\alpha\rangle$-computes `parityBool` and
either $C$ is pass-through or target qubit $0$ encounters no nontrivial multiqubit gate on layer
$d + 1$, then there exists a depth-$d$ `CPhaseQACCircuit` that $|\alpha\rangle$-computes
`parityBool`. -/
theorem cPhase_exists_depth_pred_of_passThrough_or_no_multiqubit {n d m : ℕ}
    (C : CPhaseQACCircuit (d + 1) (1 + n + m)) (α : QuantumInformation.QubitSpace m)
    (hC : CPhaseAlphaComputes C parityBool α)
    (hred : C.IsPassThrough ∨
      ∀ S ∈ (C.cPhaseLayers ⟨d, Nat.lt_succ_self d⟩).gates,
        (0 : Fin (1 + n + m)) ∈ S →
          (C.cPhaseLayers ⟨d, Nat.lt_succ_self d⟩).phase S = 1 ∨ S.card ≤ 1) :
    ∃ C' : CPhaseQACCircuit d (1 + n + m), CPhaseAlphaComputes C' parityBool α := by
  have hdisj0 : Disjoint ({0} : Finset (Fin (1 + n + m))) (Finset.univ.erase 0) :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase 0 _)
  have hcov0 : ({0} : Finset (Fin (1 + n + m))) ∪ Finset.univ.erase 0 = Finset.univ :=
    Finset.insert_erase (Finset.mem_univ 0)
  let L_last := C.singleLayers ⟨d + 1, Nat.lt_succ_self (d + 1)⟩
  let M_last := C.cPhaseLayers ⟨d, Nat.lt_succ_self d⟩
  have hcomp := hC.2
  have heval_split : ∀ x,
      C.cPhaseQacEval (circuitInitState false (QuantumInformation.ket x) α) =
        singleQubitLayerOp L_last (M_last.op
          (C.initPrefix.cPhaseQacEval (circuitInitState false (QuantumInformation.ket x) α))) :=
    fun x ↦ congrFun (congrArg DFunLike.coe C.cPhaseQacEval_initPrefix) _
  rcases hred with hpass | hnomulti
  · refine ⟨C.initPrefix.postcomposeZero (L_last 0), hC.1, fun x ↦ ?_⟩
    obtain ⟨φ, hφ⟩ := hcomp x
    replace hφ : C.cPhaseQacEval (circuitInitState false (QuantumInformation.ket x) α) =
        ketTensorUniv hdisj0 hcov0 (subKet {0} (fun _ ↦ parityBool x)) φ := hφ
    let ψ₀ := C.initPrefix.cPhaseQacEval (circuitInitState false (QuantumInformation.ket x) α)
    have heq : singleQubitLayerOp L_last (M_last.op ψ₀) =
        ketTensorUniv hdisj0 hcov0 (subKet {0} (fun _ ↦ parityBool x)) φ := by
      rw [← heval_split x]; exact hφ
    have hadj := congrArg (singleQubitLayerOp (fun j ↦ (L_last j).gateAdjoint)) heq
    rw [← LinearMap.comp_apply, singleQubitLayerOp_adjoint_comp, LinearMap.id_apply,
      singleQubitLayerOp_ketTensorUniv] at hadj
    have hsemi : IsSemiclassical (L_last 0).gateAdjoint :=
      (isSemiclassical_adjoint_iff (L_last 0)).mpr hpass
    obtain ⟨c, b', hcnorm, hsubket⟩ :=
      exists_subKet_of_isSemiclassical (0 : Fin (1 + n + m)) hsemi (parityBool x)
    have hsub_layer :
        subSingleQubitLayerOp (fun i : ({0} : Finset (Fin (1 + n + m))) ↦ (L_last i.1).gateAdjoint)
            (subKet {0} (fun _ ↦ parityBool x)) =
          subSingleQubitOp ⟨0, Finset.mem_singleton_self 0⟩ (L_last 0).gateAdjoint
            (subKet {0} (fun _ ↦ parityBool x)) := by
      let j₀ : ({0} : Finset (Fin (1 + n + m))) := ⟨0, Finset.mem_singleton_self 0⟩
      have hu : (Finset.univ : Finset ({0} : Finset (Fin (1 + n + m)))) = {j₀} := by
        ext ⟨i, hi⟩
        exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Subtype.ext (Finset.mem_singleton.mp hi)),
          fun _ ↦ Finset.mem_univ _⟩
      change subSingleQubitLayerSubsetOp _ Finset.univ _ = _
      rw [hu, show ({j₀} : Finset ({0} : Finset (Fin (1 + n + m)))) = insert j₀ ∅ from rfl,
        subSingleQubitLayerSubsetOp_insert _ (Finset.notMem_empty j₀),
        subSingleQubitLayerSubsetOp_empty, LinearMap.comp_id]
    rw [hsub_layer, hsubket, (ketTensorUniv hdisj0 hcov0).map_smul, LinearMap.smul_apply] at hadj
    have hz0 : ∀ z : Fin (1 + n + m) → Bool, z 0 ≠ b' → ψ₀.ofLp z = 0 := by
      intro z hzb
      rw [← cPhaseLayer_op_apply_eq_zero_iff M_last ψ₀ z, hadj]
      simp only [PiLp.smul_apply, smul_eq_mul, ketTensorUniv_apply, subKet_apply]
      have hne : (fun i : ({0} : Finset (Fin (1 + n + m))) ↦ z i.1) ≠ fun _ ↦ b' :=
        fun h ↦ hzb (congrFun h ⟨0, Finset.mem_singleton_self 0⟩)
      simp [hne]
    obtain ⟨φ', hφ'⟩ := exists_ketTensorUniv_subKet_zero_of_coord_eq_zero b' hz0
    replace hφ' : ψ₀ = ketTensorUniv hdisj0 hcov0 (subKet {0} (fun _ ↦ b')) φ' := hφ'
    let j₀ : ({0} : Finset (Fin (1 + n + m))) := ⟨0, Finset.mem_singleton_self 0⟩
    have hinv : subSingleQubitOp j₀ (L_last 0)
        (subKet {0} (fun _ ↦ b')) = c⁻¹ • subKet {0} (fun _ ↦ parityBool x) := by
      have hcne : c ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hcnorm
        exact zero_ne_one hcnorm
      have h1 := congrArg (subSingleQubitOp j₀ (L_last 0)) hsubket
      rw [← LinearMap.comp_apply, subSingleQubitOp_comp_gateAdjoint, LinearMap.id_apply,
        map_smul] at h1
      have h2 := congrArg (fun v ↦ c⁻¹ • v) h1
      rw [smul_smul, inv_mul_cancel₀ hcne, one_smul] at h2
      exact h2.symm
    refine ⟨c⁻¹ • φ', ?_⟩
    rw [CPhaseQACCircuit.postcomposeZero_cPhaseQacEval, LinearMap.comp_apply]
    change singleQubitOp 0 (L_last 0) ψ₀ = _
    rw [hφ', singleQubitOp_ketTensorUniv_left hdisj0 hcov0 ⟨0, Finset.mem_singleton_self 0⟩, hinv,
      (ketTensorUniv hdisj0 hcov0).map_smul, LinearMap.smul_apply,
      ← (ketTensorUniv hdisj0 hcov0 (subKet {0} (fun _ ↦ parityBool x))).map_smul]
  · let M_pruned := M_last.pruneUnitPhases
    let M_clean := M_pruned.erase {0}
    have h0_clean : ∀ S ∈ M_clean.gates, (0 : Fin (1 + n + m)) ∉ S := by
      intro S hS h0S
      have hSne : S ≠ {0} := (Finset.mem_erase.mp hS).1
      have hSp : S ∈ M_pruned.gates := Finset.erase_subset {0} M_pruned.gates hS
      have hSm : S ∈ M_last.gates ∧ M_last.phase S ≠ 1 :=
        (M_last.mem_pruneUnitPhases_gates S).mp hSp
      rcases hnomulti S hSm.1 h0S with hph | hcard
      · exact hSm.2 hph
      · have heq : S = {0} := Finset.eq_singleton_iff_unique_mem.mpr ⟨h0S, fun y hy ↦ by
          by_contra hy0
          have h2 : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨y, hy, 0, h0S, hy0⟩
          omega⟩
        exact hSne heq
    have hgate0 : ∃ V_mid : SingleQubitGate,
        M_last.op = M_clean.op ∘ₗ singleQubitOp 0 V_mid := by
      by_cases hsing : ({0} : Finset (Fin (1 + n + m))) ∈ M_pruned.gates
      · have hnorm0 : ‖M_pruned.phase {0}‖ = 1 := M_pruned.unitary {0} hsing
        refine ⟨gatePhase (M_pruned.phase {0}) hnorm0, ?_⟩
        rw [← M_last.pruneUnitPhases_op, M_pruned.op_eq_erase_comp hsing,
          cPhaseGate_singleton 0 hnorm0]
      · refine ⟨SingleQubitGate.gateId, ?_⟩
        rw [singleQubitOp_gateId, LinearMap.comp_id, ← M_last.pruneUnitPhases_op,
          M_pruned.op_erase_of_notMem hsing]
    rcases hgate0 with ⟨V_mid, hM_eq⟩
    refine ⟨C.initPrefix.postcomposeZero ((L_last 0).gateComp V_mid), hC.1, fun x ↦ ?_⟩
    obtain ⟨φ, hφ⟩ := hcomp x
    replace hφ : C.cPhaseQacEval (circuitInitState false (QuantumInformation.ket x) α) =
        ketTensorUniv hdisj0 hcov0 (subKet {0} (fun _ ↦ parityBool x)) φ := hφ
    let ψ₀ := C.initPrefix.cPhaseQacEval (circuitInitState false (QuantumInformation.ket x) α)
    let ψ₁ := singleQubitOp 0 ((L_last 0).gateComp V_mid) ψ₀
    have hstep : singleQubitLayerSubsetOp L_last (Finset.univ.erase 0) (M_clean.op ψ₁) =
        ketTensorUniv hdisj0 hcov0 (subKet {0} (fun _ ↦ parityBool x)) φ := by
      have hcomm :
          singleQubitOp 0 (L_last 0) ∘ₗ M_clean.op ∘ₗ singleQubitOp 0 V_mid =
            M_clean.op ∘ₗ singleQubitOp 0 ((L_last 0).gateComp V_mid) := by
        calc
          singleQubitOp 0 (L_last 0) ∘ₗ M_clean.op ∘ₗ singleQubitOp 0 V_mid
              = (singleQubitOp 0 (L_last 0) ∘ₗ M_clean.op) ∘ₗ singleQubitOp 0 V_mid := by
                simp only [LinearMap.comp_assoc]
          _ = (M_clean.op ∘ₗ singleQubitOp 0 (L_last 0)) ∘ₗ singleQubitOp 0 V_mid := by
                rw [cPhaseLayer_op_comm_singleQubitOp_of_notMem M_clean h0_clean (L_last 0)]
          _ = M_clean.op ∘ₗ (singleQubitOp 0 (L_last 0) ∘ₗ singleQubitOp 0 V_mid) := by
                simp only [LinearMap.comp_assoc]
          _ = M_clean.op ∘ₗ singleQubitOp 0 ((L_last 0).gateComp V_mid) := by
                rw [singleQubitOp_comp]
      rw [← hφ, heval_split x, hM_eq, singleQubitLayerOp_eq_singleQubitOp_comp_erase L_last,
        ← singleQubitLayerSubsetOp_erase_comm_singleQubitOp_zero L_last (L_last 0)]
      change singleQubitLayerSubsetOp L_last (Finset.univ.erase 0) (M_clean.op ψ₁) =
        singleQubitLayerSubsetOp L_last (Finset.univ.erase 0)
          ((singleQubitOp 0 (L_last 0) ∘ₗ M_clean.op ∘ₗ singleQubitOp 0 V_mid) ψ₀)
      rw [hcomm]
      rfl
    have hadj := congrArg
      (singleQubitLayerSubsetOp (fun j ↦ (L_last j).gateAdjoint) (Finset.univ.erase 0)) hstep
    rw [← LinearMap.comp_apply, singleQubitLayerSubsetOp_adjoint_comp, LinearMap.id_apply,
      singleQubitLayerSubsetOp_erase_ketTensorUniv] at hadj
    have hz0 : ∀ z : Fin (1 + n + m) → Bool, z 0 ≠ parityBool x → ψ₁.ofLp z = 0 := by
      intro z hzb
      rw [← cPhaseLayer_op_apply_eq_zero_iff M_clean ψ₁ z, hadj]
      simp only [ketTensorUniv_apply, subKet_apply]
      have hne : (fun i : ({0} : Finset (Fin (1 + n + m))) ↦ z i.1) ≠ fun _ ↦ parityBool x :=
        fun h ↦ hzb (congrFun h ⟨0, Finset.mem_singleton_self 0⟩)
      rw [ite_eq_right hne, zero_mul]
    obtain ⟨φ', hφ'⟩ := exists_ketTensorUniv_subKet_zero_of_coord_eq_zero (parityBool x) hz0
    refine ⟨φ', ?_⟩
    rw [CPhaseQACCircuit.postcomposeZero_cPhaseQacEval, LinearMap.comp_apply]
    exact hφ'

/-- For $d \ge 1$ (depth $d + 1 \ge 2$), if $C$ $|\alpha\rangle$-computes `parityBool` and either
$C$ is pass-through or target qubit $0$ does not encounter a multiqubit $\mathrm{CZ}$-gate on layer
$d + 1$, then there exists a depth-$d$ `QACCircuit` that $|\alpha\rangle$-computes `parityBool`.
-/
theorem qac_exists_depth_pred_of_passThrough_or_no_multiqubit {n d m : ℕ}
    (C : QACCircuit (d + 1) (1 + n + m)) (α : QuantumInformation.QubitSpace m)
    (hC : AlphaComputes C parityBool α)
    (hred : C.IsPassThrough ∨
      ∀ S ∈ (C.czLayers ⟨d, Nat.lt_succ_self d⟩).gates,
        (0 : Fin (1 + n + m)) ∈ S → S.card ≤ 1) :
    ∃ C' : QACCircuit d (1 + n + m), AlphaComputes C' parityBool α := by
  have hdisj0 : Disjoint ({0} : Finset (Fin (1 + n + m))) (Finset.univ.erase 0) :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase 0 _)
  have hcov0 : ({0} : Finset (Fin (1 + n + m))) ∪ Finset.univ.erase 0 = Finset.univ :=
    Finset.insert_erase (Finset.mem_univ 0)
  let L_last := C.singleLayers ⟨d + 1, Nat.lt_succ_self (d + 1)⟩
  let M_last := C.czLayers ⟨d, Nat.lt_succ_self d⟩
  have hcomp := hC.2
  have heval_split : ∀ x,
      C.qacEval (circuitInitState false (QuantumInformation.ket x) α) =
        singleQubitLayerOp L_last (M_last.op
          (C.initPrefix.qacEval (circuitInitState false (QuantumInformation.ket x) α))) :=
    fun x ↦ congrFun (congrArg DFunLike.coe C.qacEval_initPrefix) _
  rcases hred with hpass | hnomulti
  · refine ⟨C.initPrefix.postcomposeZero (L_last 0), hC.1, fun x ↦ ?_⟩
    obtain ⟨φ, hφ⟩ := hcomp x
    replace hφ : C.qacEval (circuitInitState false (QuantumInformation.ket x) α) =
        ketTensorUniv hdisj0 hcov0 (subKet {0} (fun _ ↦ parityBool x)) φ := hφ
    let ψ₀ := C.initPrefix.qacEval (circuitInitState false (QuantumInformation.ket x) α)
    have heq : singleQubitLayerOp L_last (M_last.op ψ₀) =
        ketTensorUniv hdisj0 hcov0 (subKet {0} (fun _ ↦ parityBool x)) φ := by
      rw [← heval_split x]; exact hφ
    have hadj := congrArg (singleQubitLayerOp (fun j ↦ (L_last j).gateAdjoint)) heq
    rw [← LinearMap.comp_apply, singleQubitLayerOp_adjoint_comp, LinearMap.id_apply,
      singleQubitLayerOp_ketTensorUniv] at hadj
    have hsemi : IsSemiclassical (L_last 0).gateAdjoint :=
      (isSemiclassical_adjoint_iff (L_last 0)).mpr hpass
    obtain ⟨c, b', hcnorm, hsubket⟩ :=
      exists_subKet_of_isSemiclassical (0 : Fin (1 + n + m)) hsemi (parityBool x)
    have hsub_layer :
        subSingleQubitLayerOp (fun i : ({0} : Finset (Fin (1 + n + m))) ↦ (L_last i.1).gateAdjoint)
            (subKet {0} (fun _ ↦ parityBool x)) =
          subSingleQubitOp ⟨0, Finset.mem_singleton_self 0⟩ (L_last 0).gateAdjoint
            (subKet {0} (fun _ ↦ parityBool x)) := by
      let j₀ : ({0} : Finset (Fin (1 + n + m))) := ⟨0, Finset.mem_singleton_self 0⟩
      have hu : (Finset.univ : Finset ({0} : Finset (Fin (1 + n + m)))) = {j₀} := by
        ext ⟨i, hi⟩
        exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Subtype.ext (Finset.mem_singleton.mp hi)),
          fun _ ↦ Finset.mem_univ _⟩
      change subSingleQubitLayerSubsetOp _ Finset.univ _ = _
      rw [hu, show ({j₀} : Finset ({0} : Finset (Fin (1 + n + m)))) = insert j₀ ∅ from rfl,
        subSingleQubitLayerSubsetOp_insert _ (Finset.notMem_empty j₀),
        subSingleQubitLayerSubsetOp_empty, LinearMap.comp_id]
    rw [hsub_layer, hsubket, (ketTensorUniv hdisj0 hcov0).map_smul, LinearMap.smul_apply] at hadj
    have hz0 : ∀ z : Fin (1 + n + m) → Bool, z 0 ≠ b' → ψ₀.ofLp z = 0 := by
      intro z hzb
      rw [← cPhaseLayer_op_apply_eq_zero_iff M_last.toCPhaseLayer ψ₀ z]
      change (M_last.op ψ₀).ofLp z = 0
      rw [hadj]
      simp only [PiLp.smul_apply, smul_eq_mul, ketTensorUniv_apply, subKet_apply]
      have hne : (fun i : ({0} : Finset (Fin (1 + n + m))) ↦ z i.1) ≠ fun _ ↦ b' :=
        fun h ↦ hzb (congrFun h ⟨0, Finset.mem_singleton_self 0⟩)
      simp [hne]
    obtain ⟨φ', hφ'⟩ := exists_ketTensorUniv_subKet_zero_of_coord_eq_zero b' hz0
    replace hφ' : ψ₀ = ketTensorUniv hdisj0 hcov0 (subKet {0} (fun _ ↦ b')) φ' := hφ'
    let j₀ : ({0} : Finset (Fin (1 + n + m))) := ⟨0, Finset.mem_singleton_self 0⟩
    have hinv : subSingleQubitOp j₀ (L_last 0)
        (subKet {0} (fun _ ↦ b')) = c⁻¹ • subKet {0} (fun _ ↦ parityBool x) := by
      have hcne : c ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hcnorm
        exact zero_ne_one hcnorm
      have h1 := congrArg (subSingleQubitOp j₀ (L_last 0)) hsubket
      rw [← LinearMap.comp_apply, subSingleQubitOp_comp_gateAdjoint, LinearMap.id_apply,
        map_smul] at h1
      have h2 := congrArg (fun v ↦ c⁻¹ • v) h1
      rw [smul_smul, inv_mul_cancel₀ hcne, one_smul] at h2
      exact h2.symm
    refine ⟨c⁻¹ • φ', ?_⟩
    rw [QACCircuit.postcomposeZero_toCPhase, CPhaseQACCircuit.postcomposeZero_cPhaseQacEval,
      LinearMap.comp_apply]
    change singleQubitOp 0 (L_last 0) ψ₀ = _
    rw [hφ', singleQubitOp_ketTensorUniv_left hdisj0 hcov0 ⟨0, Finset.mem_singleton_self 0⟩, hinv,
      (ketTensorUniv hdisj0 hcov0).map_smul, LinearMap.smul_apply,
      ← (ketTensorUniv hdisj0 hcov0 (subKet {0} (fun _ ↦ parityBool x))).map_smul]
  · let M_clean := M_last.erase {0}
    have h0_clean : ∀ S ∈ M_clean.gates, (0 : Fin (1 + n + m)) ∉ S := by
      intro S hS h0S
      have hSne : S ≠ {0} := (Finset.mem_erase.mp hS).1
      have hSm : S ∈ M_last.gates := Finset.erase_subset {0} M_last.gates hS
      have hcard := hnomulti S hSm h0S
      have heq : S = {0} := Finset.eq_singleton_iff_unique_mem.mpr ⟨h0S, fun y hy ↦ by
        by_contra hy0
        have h2 : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨y, hy, 0, h0S, hy0⟩
        omega⟩
      exact hSne heq
    let V_mid : SingleQubitGate :=
      if ({0} : Finset (Fin (1 + n + m))) ∈ M_last.gates then SingleQubitGate.gatePauliZ
      else SingleQubitGate.gateId
    have hM_eq : M_last.op = M_clean.toCPhaseLayer.op ∘ₗ singleQubitOp 0 V_mid := by
      by_cases hsing : ({0} : Finset (Fin (1 + n + m))) ∈ M_last.gates
      · have hV : V_mid = SingleQubitGate.gatePauliZ := ite_eq_left hsing
        rw [hV, ← czGate_singleton 0]
        change M_last.toCPhaseLayer.op = (M_last.toCPhaseLayer.erase {0}).op ∘ₗ czGate {0}
        exact M_last.toCPhaseLayer.op_eq_erase_comp hsing
      · have hV : V_mid = SingleQubitGate.gateId := ite_eq_right hsing
        rw [hV, singleQubitOp_gateId, LinearMap.comp_id]
        exact (M_last.toCPhaseLayer.op_erase_of_notMem hsing).symm
    refine ⟨C.initPrefix.postcomposeZero ((L_last 0).gateComp V_mid), hC.1, fun x ↦ ?_⟩
    obtain ⟨φ, hφ⟩ := hcomp x
    replace hφ : C.qacEval (circuitInitState false (QuantumInformation.ket x) α) =
        ketTensorUniv hdisj0 hcov0 (subKet {0} (fun _ ↦ parityBool x)) φ := hφ
    let ψ₀ := C.initPrefix.qacEval (circuitInitState false (QuantumInformation.ket x) α)
    let ψ₁ := singleQubitOp 0 ((L_last 0).gateComp V_mid) ψ₀
    have hstep : singleQubitLayerSubsetOp L_last (Finset.univ.erase 0)
          (M_clean.toCPhaseLayer.op ψ₁) =
        ketTensorUniv hdisj0 hcov0 (subKet {0} (fun _ ↦ parityBool x)) φ := by
      have hcomm :
          singleQubitOp 0 (L_last 0) ∘ₗ M_clean.toCPhaseLayer.op ∘ₗ singleQubitOp 0 V_mid =
            M_clean.toCPhaseLayer.op ∘ₗ singleQubitOp 0 ((L_last 0).gateComp V_mid) := by
        calc
          singleQubitOp 0 (L_last 0) ∘ₗ M_clean.toCPhaseLayer.op ∘ₗ singleQubitOp 0 V_mid
              = (singleQubitOp 0 (L_last 0) ∘ₗ M_clean.toCPhaseLayer.op) ∘ₗ
                  singleQubitOp 0 V_mid := by
                simp only [LinearMap.comp_assoc]
          _ = (M_clean.toCPhaseLayer.op ∘ₗ singleQubitOp 0 (L_last 0)) ∘ₗ
                singleQubitOp 0 V_mid := by
                rw [cPhaseLayer_op_comm_singleQubitOp_of_notMem M_clean.toCPhaseLayer h0_clean
                  (L_last 0)]
          _ = M_clean.toCPhaseLayer.op ∘ₗ
                (singleQubitOp 0 (L_last 0) ∘ₗ singleQubitOp 0 V_mid) := by
                simp only [LinearMap.comp_assoc]
          _ = M_clean.toCPhaseLayer.op ∘ₗ singleQubitOp 0 ((L_last 0).gateComp V_mid) := by
                rw [singleQubitOp_comp]
      rw [← hφ, heval_split x]
      change singleQubitLayerSubsetOp L_last (Finset.univ.erase 0) (M_clean.toCPhaseLayer.op ψ₁) =
        singleQubitLayerOp L_last (M_last.op ψ₀)
      rw [hM_eq, singleQubitLayerOp_eq_singleQubitOp_comp_erase L_last,
        ← singleQubitLayerSubsetOp_erase_comm_singleQubitOp_zero L_last (L_last 0)]
      change singleQubitLayerSubsetOp L_last (Finset.univ.erase 0) (M_clean.toCPhaseLayer.op ψ₁) =
        singleQubitLayerSubsetOp L_last (Finset.univ.erase 0)
          ((singleQubitOp 0 (L_last 0) ∘ₗ M_clean.toCPhaseLayer.op ∘ₗ singleQubitOp 0 V_mid) ψ₀)
      rw [hcomm]
      rfl
    have hadj := congrArg
      (singleQubitLayerSubsetOp (fun j ↦ (L_last j).gateAdjoint) (Finset.univ.erase 0)) hstep
    rw [← LinearMap.comp_apply, singleQubitLayerSubsetOp_adjoint_comp, LinearMap.id_apply,
      singleQubitLayerSubsetOp_erase_ketTensorUniv] at hadj
    have hz0 : ∀ z : Fin (1 + n + m) → Bool, z 0 ≠ parityBool x → ψ₁.ofLp z = 0 := by
      intro z hzb
      rw [← cPhaseLayer_op_apply_eq_zero_iff M_clean.toCPhaseLayer ψ₁ z, hadj]
      simp only [ketTensorUniv_apply, subKet_apply]
      have hne : (fun i : ({0} : Finset (Fin (1 + n + m))) ↦ z i.1) ≠ fun _ ↦ parityBool x :=
        fun h ↦ hzb (congrFun h ⟨0, Finset.mem_singleton_self 0⟩)
      rw [ite_eq_right hne, zero_mul]
    obtain ⟨φ', hφ'⟩ := exists_ketTensorUniv_subKet_zero_of_coord_eq_zero (parityBool x) hz0
    refine ⟨φ', ?_⟩
    rw [QACCircuit.postcomposeZero_toCPhase, CPhaseQACCircuit.postcomposeZero_cPhaseQacEval,
      LinearMap.comp_apply]
    exact hφ'

/-- In any depth-$2$ `CPhaseQACCircuit` weakly computing `parityBool` for $n \ge 2$, layer $2$ has a
nontrivial ($\eta \ne 1$) multiqubit gate on target qubit $0$, and the target is not pass-through.
-/
theorem cPhase_depth_two_target_gate_and_not_passThrough {n m : ℕ} (hn : 2 ≤ n)
    (C : CPhaseQACCircuit 2 (1 + n + m)) (hC : CPhaseWeaklyComputes C parityBool) :
    (∃ S ∈ (C.cPhaseLayers 1).gates,
        (0 : Fin (1 + n + m)) ∈ S ∧ 2 ≤ S.card ∧ (C.cPhaseLayers 1).phase S ≠ 1) ∧
      ¬ C.IsPassThrough := by
  rcases hC with ⟨α, hα⟩
  have h1 : ∀ C' : CPhaseQACCircuit 1 (1 + n + m), ¬ CPhaseAlphaComputes C' parityBool α :=
    fun C' hC' ↦ cPhase_depth_one_not_weaklyComputes_parity hn C' ⟨α, hC'⟩
  refine ⟨?_, ?_⟩
  · by_contra hno
    push Not at hno
    obtain ⟨C', hC'⟩ := cPhase_exists_depth_pred_of_passThrough_or_no_multiqubit C α hα
      (Or.inr fun S hS h0S ↦ by
        by_cases hph : (C.cPhaseLayers 1).phase S = 1
        · exact Or.inl hph
        · refine Or.inr ?_
          by_contra hlt
          exact hph (hno S hS h0S (by omega)))
    exact h1 C' hC'
  · intro hpass
    obtain ⟨C', hC'⟩ :=
      cPhase_exists_depth_pred_of_passThrough_or_no_multiqubit C α hα (Or.inl hpass)
    exact h1 C' hC'

/-- In any depth-$2$ `QACCircuit` weakly computing `parityBool` for $n \ge 2$, $G_0^{(2)}$ is a
multiqubit $\mathrm{CZ}$-gate, and the target is not pass-through. -/
theorem qac_depth_two_target_gate_and_not_passThrough {n m : ℕ} (hn : 2 ≤ n)
    (C : QACCircuit 2 (1 + n + m)) (hC : WeaklyComputes C parityBool) :
    (∃ S ∈ (C.czLayers 1).gates, (0 : Fin (1 + n + m)) ∈ S ∧ 2 ≤ S.card) ∧
      ¬ C.IsPassThrough := by
  rcases hC with ⟨α, hα⟩
  have h1 : ∀ C' : QACCircuit 1 (1 + n + m), ¬ AlphaComputes C' parityBool α :=
    fun C' hC' ↦ qac_depth_one_not_weaklyComputes_parity hn C' ⟨α, hC'⟩
  refine ⟨?_, ?_⟩
  · by_contra hno
    push Not at hno
    obtain ⟨C', hC'⟩ := qac_exists_depth_pred_of_passThrough_or_no_multiqubit C α hα
      (Or.inr fun S hS h0S ↦ Nat.lt_succ_iff.mp (hno S hS h0S))
    exact h1 C' hC'
  · intro hpass
    obtain ⟨C', hC'⟩ :=
      qac_exists_depth_pred_of_passThrough_or_no_multiqubit C α hα (Or.inl hpass)
    exact h1 C' hC'

end TargetPassThroughReduction

end Papers.arxiv_2504_06433
