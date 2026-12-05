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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Basic

/-!
# Target-Zero Projections, Layer Gate Clusters, and Subsystem Parity Annihilation

Formalizes the target-qubit coordinate projections (`targetZeroProj`, `subTargetZeroProj`), layer
gate extraction (`CPhaseLayer.incidentGate`, `CPhaseLayer.clusterAt`,
`CPhaseLayer.op_eq_comp_erase`), bitstring coordinate isometries (`bitstringIso`), and the
subsystem version of the pure-parity annihilation lemma (`\label{lem:kill-parity}`,
`exists_subParity_inner_allOnes_eq_zero`, `cPhaseGate_eq_self_of_inner_subKet_allOnes_eq_zero`).

## Source correspondence

- `main.tex` (`arXiv:2504.06433v1`):
  - Section 2.2: `CPhaseLayer.incidentGate`, `CPhaseLayer.clusterAt`
  - Section 5: `exists_subParity_inner_allOnes_eq_zero`,
    `cPhaseGate_eq_self_of_inner_subKet_allOnes_eq_zero`

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2504_06433

section TargetProjection

/-- Orthogonal projection onto the subspace where qubit $0$ is $|0\rangle$ (`z 0 = false`). -/
@[expose] def targetZeroProj {r : ℕ} [NeZero r] :
    QuantumInformation.QubitSpace r →ₗ[ℂ] QuantumInformation.QubitSpace r where
  toFun ψ := WithLp.toLp 2 fun z ↦ if z 0 = false then ψ.ofLp z else 0
  map_add' u v := by
    ext z
    simp only [PiLp.add_apply]
    split_ifs <;> ring
  map_smul' c u := by
    ext z
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- Coordinate evaluation of `targetZeroProj`. -/
@[simp, grind =]
lemma targetZeroProj_apply {r : ℕ} [NeZero r] (ψ : QuantumInformation.QubitSpace r)
    (z : Fin r → Bool) :
    (targetZeroProj ψ).ofLp z = if z 0 = false then ψ.ofLp z else 0 :=
  rfl

/-- Subsystem projection onto $y(\langle 0, h_0 \rangle) = \mathrm{false}$ on `SubQubitSpace A`. -/
@[expose] def subTargetZeroProj {r : ℕ} [NeZero r] {A : Finset (Fin r)} (h0 : (0 : Fin r) ∈ A) :
    SubQubitSpace A →ₗ[ℂ] SubQubitSpace A where
  toFun ψ := WithLp.toLp 2 fun y ↦ if y ⟨0, h0⟩ = false then ψ.ofLp y else 0
  map_add' u v := by
    ext y
    simp only [PiLp.add_apply]
    split_ifs <;> ring
  map_smul' c u := by
    ext y
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- Coordinate evaluation of `subTargetZeroProj`. -/
@[simp, grind =]
lemma subTargetZeroProj_apply {r : ℕ} [NeZero r] {A : Finset (Fin r)} (h0 : (0 : Fin r) ∈ A)
    (ψ : SubQubitSpace A) (y : A → Bool) :
    (subTargetZeroProj h0 ψ).ofLp y = if y ⟨0, h0⟩ = false then ψ.ofLp y else 0 :=
  rfl

/-- `targetZeroProj` acts on the left tensor factor when $0 \in A$. -/
lemma targetZeroProj_ketTensorUniv_left {r : ℕ} [NeZero r] {A B : Finset (Fin r)}
    (hAB : Disjoint A B) (hcov : A ∪ B = Finset.univ) (h0 : (0 : Fin r) ∈ A)
    (ψA : SubQubitSpace A) (ψB : SubQubitSpace B) :
    targetZeroProj (ketTensorUniv hAB hcov ψA ψB) =
      ketTensorUniv hAB hcov (subTargetZeroProj h0 ψA) ψB := by
  ext z
  simp only [targetZeroProj_apply, ketTensorUniv_apply, subTargetZeroProj_apply]
  split_ifs <;> ring

/-- Norm of `targetZeroProj` on a bipartite product with $0 \in A$. -/
lemma norm_targetZeroProj_ketTensorUniv_left {r : ℕ} [NeZero r] {A B : Finset (Fin r)}
    (hAB : Disjoint A B) (hcov : A ∪ B = Finset.univ) (h0 : (0 : Fin r) ∈ A)
    (ψA : SubQubitSpace A) (ψB : SubQubitSpace B) :
    ‖targetZeroProj (ketTensorUniv hAB hcov ψA ψB)‖ =
      ‖subTargetZeroProj h0 ψA‖ * ‖ψB‖ := by
  rw [targetZeroProj_ketTensorUniv_left hAB hcov h0, norm_ketTensorUniv]

/-- `targetZeroProj` acts on the right tensor factor when $0 \in B$. -/
lemma targetZeroProj_ketTensorUniv_right {r : ℕ} [NeZero r] {A B : Finset (Fin r)}
    (hAB : Disjoint A B) (hcov : A ∪ B = Finset.univ) (h0 : (0 : Fin r) ∈ B)
    (ψA : SubQubitSpace A) (ψB : SubQubitSpace B) :
    targetZeroProj (ketTensorUniv hAB hcov ψA ψB) =
      ketTensorUniv hAB hcov ψA (subTargetZeroProj h0 ψB) := by
  ext z
  simp only [targetZeroProj_apply, ketTensorUniv_apply, subTargetZeroProj_apply]
  split_ifs <;> ring

/-- Norm of `targetZeroProj` on a bipartite product with $0 \in B$. -/
lemma norm_targetZeroProj_ketTensorUniv_right {r : ℕ} [NeZero r] {A B : Finset (Fin r)}
    (hAB : Disjoint A B) (hcov : A ∪ B = Finset.univ) (h0 : (0 : Fin r) ∈ B)
    (ψA : SubQubitSpace A) (ψB : SubQubitSpace B) :
    ‖targetZeroProj (ketTensorUniv hAB hcov ψA ψB)‖ =
      ‖ψA‖ * ‖subTargetZeroProj h0 ψB‖ := by
  rw [targetZeroProj_ketTensorUniv_right hAB hcov h0, norm_ketTensorUniv]

/-- `targetZeroProj` distinguishes $|b\rangle_{\{0\}} \otimes \varphi$ by $b \in \mathrm{Bool}$. -/
@[simp]
lemma norm_targetZeroProj_subKet_zero {r : ℕ} [NeZero r] {B : Finset (Fin r)}
    (hdisj : Disjoint ({0} : Finset (Fin r)) B) (hcov : ({0} : Finset (Fin r)) ∪ B = Finset.univ)
    (b : Bool) (φ : SubQubitSpace B) :
    ‖targetZeroProj (ketTensorUniv hdisj hcov (subKet {0} (fun _ ↦ b)) φ)‖ =
      if b = false then ‖φ‖ else 0 := by
  have hnorm :
      ‖subTargetZeroProj (Finset.mem_singleton_self (0 : Fin r)) (subKet {0} (fun _ ↦ b))‖ =
        if b = false then (1 : ℝ) else 0 := by
    cases b
    · have hfix : subTargetZeroProj (Finset.mem_singleton_self (0 : Fin r))
          (subKet {0} (fun _ ↦ false)) = subKet {0} (fun _ ↦ false) := by
        ext y
        simp only [subTargetZeroProj_apply, subKet_apply]
        by_cases hy : y = fun _ ↦ false
        · subst hy; simp
        · cases hy0 : y ⟨0, Finset.mem_singleton_self 0⟩ <;> simp [hy]
      rw [hfix, norm_subKet]; rfl
    · have hfix : subTargetZeroProj (Finset.mem_singleton_self (0 : Fin r))
          (subKet {0} (fun _ ↦ true)) = 0 := by
        ext y
        simp only [subTargetZeroProj_apply, subKet_apply, PiLp.zero_apply]
        by_cases hy : y = fun _ ↦ true
        · subst hy; simp
        · simp [hy]
      rw [hfix, norm_zero]; rfl
  rw [norm_targetZeroProj_ketTensorUniv_left hdisj hcov (Finset.mem_singleton_self 0), hnorm]
  split_ifs <;> simp

/-- `targetZeroProj` commutes with `cPhaseGate η S`. -/
lemma targetZeroProj_comp_cPhaseGate {r : ℕ} [NeZero r] (η : ℂ) (S : Finset (Fin r)) :
    targetZeroProj ∘ₗ cPhaseGate η S = cPhaseGate η S ∘ₗ targetZeroProj := by
  ext ψ z
  simp only [LinearMap.comp_apply, targetZeroProj_apply, cPhaseGate_apply]
  split_ifs <;> ring

/-- `targetZeroProj` commutes with `L.op` for any `CPhaseLayer L`. -/
lemma targetZeroProj_comp_cPhaseLayer_op {r : ℕ} [NeZero r] (L : CPhaseLayer r) :
    targetZeroProj ∘ₗ L.op = L.op ∘ₗ targetZeroProj := by
  change targetZeroProj ∘ₗ L.gates.noncommProd (fun S ↦ cPhaseGate (L.phase S) S) _ =
    L.gates.noncommProd (fun S ↦ cPhaseGate (L.phase S) S) _ ∘ₗ targetZeroProj
  exact Finset.noncommProd_commute L.gates (fun S ↦ cPhaseGate (L.phase S) S) _
    targetZeroProj fun S _ ↦ targetZeroProj_comp_cPhaseGate (L.phase S) S

/-- Every `CPhaseLayer.op` preserves `‖targetZeroProj ψ‖`. -/
@[simp]
lemma norm_targetZeroProj_cPhaseLayer_op {r : ℕ} [NeZero r] (L : CPhaseLayer r)
    (ψ : QuantumInformation.QubitSpace r) :
    ‖targetZeroProj (L.op ψ)‖ = ‖targetZeroProj ψ‖ := by
  have h := congrFun (congrArg DFunLike.coe (targetZeroProj_comp_cPhaseLayer_op L)) ψ
  simp only [LinearMap.comp_apply] at h
  rw [h, norm_cPhaseLayer_op]

/-- `targetZeroProj` commutes with `singleQubitOp j U` whenever $j \ne 0$. -/
lemma targetZeroProj_comp_singleQubitOp_of_ne {r : ℕ} [NeZero r] {j : Fin r} (hj : j ≠ 0)
    (U : SingleQubitGate) :
    targetZeroProj ∘ₗ singleQubitOp j U = singleQubitOp j U ∘ₗ targetZeroProj := by
  ext ψ z
  simp only [LinearMap.comp_apply, targetZeroProj_apply, singleQubitOp_apply,
    Function.update_of_ne hj.symm]
  split_ifs
  · rfl
  · simp

/-- Single-qubit operators on $j \ne 0$ preserve `‖targetZeroProj ψ‖`. -/
@[simp]
lemma norm_targetZeroProj_singleQubitOp_of_ne {r : ℕ} [NeZero r] {j : Fin r} (hj : j ≠ 0)
    (U : SingleQubitGate) (ψ : QuantumInformation.QubitSpace r) :
    ‖targetZeroProj (singleQubitOp j U ψ)‖ = ‖targetZeroProj ψ‖ := by
  have h := congrFun (congrArg DFunLike.coe (targetZeroProj_comp_singleQubitOp_of_ne hj U)) ψ
  simp only [LinearMap.comp_apply] at h
  rw [h, norm_singleQubitOp]

/-- `targetZeroProj` commutes with `singleQubitLayerSubsetOp L S` whenever $0 \notin S$. -/
lemma targetZeroProj_comp_singleQubitLayerSubsetOp {r : ℕ} [NeZero r] (L : SingleQubitLayer r)
    {S : Finset (Fin r)} (h0 : (0 : Fin r) ∉ S) :
    targetZeroProj ∘ₗ singleQubitLayerSubsetOp L S =
      singleQubitLayerSubsetOp L S ∘ₗ targetZeroProj := by
  induction S using Finset.induction with
  | empty => simp
  | insert j S hj ih =>
      have hj0 : j ≠ 0 := fun h ↦ h0 (h ▸ Finset.mem_insert_self j S)
      have h0S : (0 : Fin r) ∉ S := fun h ↦ h0 (Finset.mem_insert_of_mem h)
      rw [singleQubitLayerSubsetOp_insert L hj, ← LinearMap.comp_assoc,
        targetZeroProj_comp_singleQubitOp_of_ne hj0, LinearMap.comp_assoc, ih h0S,
        ← LinearMap.comp_assoc]

/-- For $0 \notin S$, `singleQubitLayerSubsetOp L S` preserves `‖targetZeroProj ψ‖`. -/
@[simp]
lemma norm_targetZeroProj_singleQubitLayerSubsetOp {r : ℕ} [NeZero r] (L : SingleQubitLayer r)
    {S : Finset (Fin r)} (h0 : (0 : Fin r) ∉ S) (ψ : QuantumInformation.QubitSpace r) :
    ‖targetZeroProj (singleQubitLayerSubsetOp L S ψ)‖ = ‖targetZeroProj ψ‖ := by
  have h := congrFun
    (congrArg DFunLike.coe (targetZeroProj_comp_singleQubitLayerSubsetOp L h0)) ψ
  simp only [LinearMap.comp_apply] at h
  rw [h, norm_singleQubitLayerSubsetOp]

/-- Full single-qubit layer norm under `targetZeroProj` reduces to qubit $0$. -/
lemma norm_targetZeroProj_singleQubitLayerOp {r : ℕ} [NeZero r] (L : SingleQubitLayer r)
    (ψ : QuantumInformation.QubitSpace r) :
    ‖targetZeroProj (singleQubitLayerOp L ψ)‖ = ‖targetZeroProj (singleQubitOp 0 (L 0) ψ)‖ := by
  rw [singleQubitLayerOp_eq_singleQubitOp_comp_erase,
    ← singleQubitLayerSubsetOp_erase_comm_singleQubitOp_zero, LinearMap.comp_apply,
    norm_targetZeroProj_singleQubitLayerSubsetOp L (Finset.notMem_erase 0 Finset.univ)]

end TargetProjection

section LayerClustersAndAnnihilation

/-- The unique gate in `L.gates` incident to qubit $j$, if any. -/
noncomputable def CPhaseLayer.incidentGate {r : ℕ} (L : CPhaseLayer r) (j : Fin r) :
    Option (Finset (Fin r)) := by
  classical
  exact if h : ∃ S ∈ L.gates, j ∈ S then some (Classical.choose h) else none

lemma CPhaseLayer.incidentGate_eq_some_iff {r : ℕ} {L : CPhaseLayer r} {j : Fin r}
    {S : Finset (Fin r)} : L.incidentGate j = some S ↔ S ∈ L.gates ∧ j ∈ S := by
  classical
  rw [CPhaseLayer.incidentGate]
  split_ifs with h
  · constructor
    · intro heq
      obtain rfl := Option.some.inj heq
      exact Classical.choose_spec h
    · rintro ⟨hS, hjS⟩
      congr 1
      obtain ⟨hT, hjT⟩ := Classical.choose_spec h
      exact L.disjoint.eq hT hS (Finset.not_disjoint_iff.mpr ⟨j, hjT, hjS⟩)
  · exact ⟨fun heq ↦ absurd heq (by simp), fun ⟨hS, hjS⟩ ↦ absurd ⟨S, hS, hjS⟩ h⟩

lemma CPhaseLayer.incidentGate_eq_none_iff {r : ℕ} {L : CPhaseLayer r} {j : Fin r} :
    L.incidentGate j = none ↔ ∀ S ∈ L.gates, j ∉ S := by
  classical
  rw [CPhaseLayer.incidentGate]
  split_ifs with h
  · exact ⟨fun heq ↦ absurd heq (by simp), fun hall ↦ by
      obtain ⟨S, hS, hjS⟩ := h; exact absurd hjS (hall S hS)⟩
  · exact ⟨fun _ S hS hjS ↦ h ⟨S, hS, hjS⟩, fun _ ↦ rfl⟩

/-- The gate cluster in `L` containing qubit $j$ (either its incident gate or $\{j\}$). -/
noncomputable def CPhaseLayer.clusterAt {r : ℕ} (L : CPhaseLayer r) (j : Fin r) : Finset (Fin r) :=
  match L.incidentGate j with
  | none => {j}
  | some S => S

lemma CPhaseLayer.mem_clusterAt_self {r : ℕ} (L : CPhaseLayer r) (j : Fin r) :
    j ∈ L.clusterAt j := by
  rw [CPhaseLayer.clusterAt]
  cases h : L.incidentGate j with
  | none => exact Finset.mem_singleton_self j
  | some S => exact (CPhaseLayer.incidentGate_eq_some_iff.mp h).2

lemma CPhaseLayer.clusterAt_eq_of_mem {r : ℕ} {L : CPhaseLayer r} {j : Fin r}
    {S : Finset (Fin r)} (hS : S ∈ L.gates) (hj : j ∈ S) : L.clusterAt j = S := by
  rw [CPhaseLayer.clusterAt, CPhaseLayer.incidentGate_eq_some_iff.mpr ⟨hS, hj⟩]

lemma CPhaseLayer.clusterAt_eq_singleton_of_none {r : ℕ} {L : CPhaseLayer r} {j : Fin r}
    (h : L.incidentGate j = none) : L.clusterAt j = {j} := by
  rw [CPhaseLayer.clusterAt, h]

lemma CPhaseLayer.clusterAt_eq_of_incidentGate_some {r : ℕ} {L : CPhaseLayer r} {j : Fin r}
    {S : Finset (Fin r)} (h : L.incidentGate j = some S) : L.clusterAt j = S := by
  rw [CPhaseLayer.clusterAt, h]

lemma CPhaseLayer.clusterAt_eq_self_or_disjoint {r : ℕ} (L : CPhaseLayer r) (i j : Fin r) :
    L.clusterAt i = L.clusterAt j ∨ Disjoint (L.clusterAt i) (L.clusterAt j) := by
  rw [CPhaseLayer.clusterAt, CPhaseLayer.clusterAt]
  cases hi : L.incidentGate i with
  | none =>
      cases hj : L.incidentGate j with
      | none =>
          by_cases hij : i = j
          · exact Or.inl (hij ▸ rfl)
          · exact Or.inr (Finset.disjoint_singleton.mpr hij)
      | some T =>
          have hiT := CPhaseLayer.incidentGate_eq_none_iff.mp hi T
            (CPhaseLayer.incidentGate_eq_some_iff.mp hj).1
          exact Or.inr (Finset.disjoint_singleton_left.mpr hiT)
  | some S =>
      cases hj : L.incidentGate j with
      | none =>
          have hjS := CPhaseLayer.incidentGate_eq_none_iff.mp hj S
            (CPhaseLayer.incidentGate_eq_some_iff.mp hi).1
          exact Or.inr (Finset.disjoint_singleton_right.mpr hjS)
      | some T =>
          by_cases hST : S = T
          · exact Or.inl hST
          · exact Or.inr (L.disjoint (CPhaseLayer.incidentGate_eq_some_iff.mp hi).1
              (CPhaseLayer.incidentGate_eq_some_iff.mp hj).1 hST)

lemma CPhaseLayer.mem_clusterAt_iff_clusterAt_eq {r : ℕ} (L : CPhaseLayer r) (i j : Fin r) :
    i ∈ L.clusterAt j ↔ L.clusterAt i = L.clusterAt j := by
  constructor
  · intro hij
    rcases L.clusterAt_eq_self_or_disjoint i j with heq | hdisj
    · exact heq
    · exact absurd hij (Finset.disjoint_left.mp hdisj (L.mem_clusterAt_self i))
  · intro heq
    rw [← heq]
    exact L.mem_clusterAt_self i

lemma CPhaseLayer.clusterAt_mem_gates_of_ne {r : ℕ} {L : CPhaseLayer r} {i j : Fin r}
    (hij : i ≠ j) (hi : i ∈ L.clusterAt j) : L.clusterAt j ∈ L.gates := by
  rw [CPhaseLayer.clusterAt] at hi ⊢
  cases h : L.incidentGate j with
  | none =>
      rw [h] at hi
      exact absurd (Finset.mem_singleton.mp hi) hij
  | some S =>
      exact (CPhaseLayer.incidentGate_eq_some_iff.mp h).1

lemma CPhaseLayer.gate_subset_or_disjoint_clusterAt {r : ℕ} (L : CPhaseLayer r) (j : Fin r)
    {T : Finset (Fin r)} (hT : T ∈ L.gates) :
    T ⊆ L.clusterAt j ∨ Disjoint T (L.clusterAt j) := by
  rw [CPhaseLayer.clusterAt]
  cases h : L.incidentGate j with
  | none =>
      exact Or.inr (Finset.disjoint_singleton_right.mpr
        (CPhaseLayer.incidentGate_eq_none_iff.mp h T hT))
  | some S =>
      obtain ⟨hS, _⟩ := CPhaseLayer.incidentGate_eq_some_iff.mp h
      by_cases hTS : T = S
      · exact Or.inl (hTS ▸ Finset.Subset.rfl)
      · exact Or.inr (L.disjoint hT hS hTS)

/-- Factor a gate `S ∈ L.gates` out of `L.op` as `cPhaseGate (L.phase S) S ∘ₗ (L.erase S).op`. -/
lemma CPhaseLayer.op_eq_comp_erase {r : ℕ} (L : CPhaseLayer r) {S : Finset (Fin r)}
    (hS : S ∈ L.gates) :
    L.op = cPhaseGate (L.phase S) S ∘ₗ (L.erase S).op := by
  have hcongr : L.gates.noncommProd (fun T ↦ cPhaseGate (L.phase T) T)
      (fun T₁ _ T₂ _ _ ↦ cPhaseGate_comm (L.phase T₁) (L.phase T₂) T₁ T₂) =
      (insert S (L.gates.erase S)).noncommProd (fun T ↦ cPhaseGate (L.phase T) T)
        (fun T₁ _ T₂ _ _ ↦ cPhaseGate_comm (L.phase T₁) (L.phase T₂) T₁ T₂) :=
    Finset.noncommProd_congr (Finset.insert_erase hS).symm (fun _ _ ↦ rfl) _
  change L.gates.noncommProd _ _ = cPhaseGate (L.phase S) S ∘ₗ (L.gates.erase S).noncommProd _ _
  rw [hcongr]
  exact Finset.noncommProd_insert_of_notMem _ _ _ _ (Finset.notMem_erase S L.gates)

/-- Factor a gate `S ∈ L.gates` out on the right: `(L.erase S).op ∘ₗ cPhaseGate (L.phase S) S`.
-/
lemma CPhaseLayer.op_eq_erase_comp {r : ℕ} (L : CPhaseLayer r) {S : Finset (Fin r)}
    (hS : S ∈ L.gates) :
    L.op = (L.erase S).op ∘ₗ cPhaseGate (L.phase S) S := by
  rw [L.op_eq_comp_erase hS]
  change cPhaseGate (L.phase S) S * (L.erase S).gates.noncommProd
      (fun T ↦ cPhaseGate (L.phase T) T) _ =
    (L.erase S).gates.noncommProd (fun T ↦ cPhaseGate (L.phase T) T) _ *
      cPhaseGate (L.phase S) S
  exact (Finset.noncommProd_commute (L.erase S).gates
    (fun T ↦ cPhaseGate (L.phase T) T) _ (cPhaseGate (L.phase S) S)
    (fun T _ ↦ show Commute _ _ from cPhaseGate_comm _ _ _ _))

/-- Linear isometry equivalence between qubit spaces induced by an equivalence of index sets. -/
@[expose] noncomputable def bitstringIso {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    EuclideanSpace ℂ (α → Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (β → Bool) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    { toFun := fun f y ↦ f (e.symm y)
      invFun := fun g x ↦ g (e x)
      left_inv := fun _ ↦ funext fun x ↦ by simp
      right_inv := fun _ ↦ funext fun y ↦ by simp }

lemma bitstringIso_apply {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (ψ : EuclideanSpace ℂ (α → Bool)) (y : β → Bool) :
    (bitstringIso e ψ).ofLp y = ψ.ofLp (fun i ↦ y (e i)) :=
  rfl

lemma bitstringIso_symm_apply {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (φ : EuclideanSpace ℂ (β → Bool)) (x : α → Bool) :
    ((bitstringIso e).symm φ).ofLp x = φ.ofLp (fun j ↦ x (e.symm j)) := by
  rw [bitstringIso, LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply]
  rfl

/-- Subsystem pure-parity annihilation lemma: for any $k < 2^{|R| - 1}$ norm-preserving
operators on `SubQubitSpace R`, there exists a normalized pure-parity state
$\psi_R \in \mathrm{subParitySubspace}\,R\,b$ such that
$\langle |1^R\rangle, U_i \psi_R \rangle = 0$ for all $i < k$. -/
theorem exists_subParity_inner_allOnes_eq_zero {r k : ℕ} (R : Finset (Fin r))
    (hR : 1 ≤ R.card) (hk : k < 2 ^ (R.card - 1))
    (U : Fin k → (SubQubitSpace R →ₗ[ℂ] SubQubitSpace R))
    (hU : ∀ i ψ, ‖U i ψ‖ = ‖ψ‖) (b : Bool) :
    ∃ ψR : SubQubitSpace R,
      QuantumInformation.IsNormalizedState ψR ∧
      ψR ∈ subParitySubspace R b ∧
      ∀ i : Fin k, ⟪subKet R (fun _ ↦ true), U i ψR⟫_ℂ = 0 := by
  let e : R ≃ Fin R.card := R.equivFin
  let iso : SubQubitSpace R ≃ₗᵢ[ℂ] QuantumInformation.QubitSpace R.card := bitstringIso e
  let U' : Fin k →
      (QuantumInformation.QubitSpace R.card →ₗ[ℂ] QuantumInformation.QubitSpace R.card) :=
    fun i ↦ iso.toLinearEquiv.toLinearMap ∘ₗ U i ∘ₗ iso.symm.toLinearEquiv.toLinearMap
  have hU' : ∀ i ψ, ‖U' i ψ‖ = ‖ψ‖ := fun i ψ ↦ by
    dsimp [U']
    rw [iso.norm_map, hU i _, iso.symm.norm_map]
  obtain ⟨φ, ⟨hφnorm, hφpar⟩, hφort⟩ :=
    exists_pureParity_inner_allOnes_eq_zero hR hk U' hU' b
  refine ⟨iso.symm φ, ?_, ?_, ?_⟩
  · rw [QuantumInformation.isNormalizedState_iff, iso.symm.norm_map]
    exact hφnorm.norm_eq_one
  · have hmem : ∀ v ∈ paritySubspace R.card b, iso.symm v ∈ subParitySubspace R b := by
      intro v hv
      refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
        (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
        (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hv
      rintro w ⟨x, hxb, rfl⟩
      have hket : iso.symm (QuantumInformation.ket x) = subKet R (fun q ↦ x (e q)) := by
        ext s
        rw [bitstringIso_symm_apply e (QuantumInformation.ket x) s,
          QuantumInformation.ket_apply, subKet_apply]
        have hiff : (fun i : Fin R.card ↦ s (e.symm i)) = x ↔ s = fun q : R ↦ x (e q) :=
          ⟨fun h ↦ funext fun q ↦ by simpa using congrFun h (e q),
           fun h ↦ funext fun i ↦ by rw [h]; exact congrArg x (e.apply_symm_apply i)⟩
        by_cases h1 : (fun i : Fin R.card ↦ s (e.symm i)) = x
        · have h2 := hiff.mp h1
          rw [ite_eq_left h1, ite_eq_left h2]
        · have h2 : s ≠ fun q : R ↦ x (e q) := fun h ↦ h1 (hiff.mpr h)
          rw [ite_eq_right h1, ite_eq_right h2]
      have hpar : subBitParity R (fun q ↦ x (e q)) = b := by
        have hwt : subHammingWeight R (fun q ↦ x (e q)) = hammingWeight x := by
          rw [subHammingWeight_def, hammingWeight_def]
          refine Finset.card_bij (fun q _ ↦ e q) (fun q hq ↦ by simpa using hq)
            (fun q₁ _ q₂ _ h ↦ e.injective h)
            (fun i hi ↦ ⟨e.symm i, by simpa using hi, e.apply_symm_apply i⟩)
        rw [subBitParity_def, hwt, ← bitParity_def]
        exact hxb
      rw [hket]
      exact Submodule.subset_span ⟨fun q ↦ x (e q), hpar, rfl⟩
    exact hmem φ hφpar
  · intro i
    have h1 : iso (subKet R (fun _ ↦ true)) = QuantumInformation.ket (fun _ ↦ true) := by
      ext x
      rw [bitstringIso_apply e (subKet R (fun _ ↦ true)) x, subKet_apply,
        QuantumInformation.ket_apply]
      have hiff : (fun i : R ↦ x (e i)) = (fun _ ↦ true) ↔ x = fun _ ↦ true :=
        ⟨fun h ↦ funext fun q ↦ by simpa using congrFun h (e.symm q),
         fun h ↦ by subst h; rfl⟩
      exact if_congr hiff rfl rfl
    have hinner := hφort i
    rw [← h1] at hinner
    simpa [U', LinearIsometryEquiv.inner_map_map] using hinner

/-- Turning off `cPhaseGate η S` when $R \subseteq S$ and $\langle |1^R\rangle, \psi_R \rangle = 0$.
-/
lemma cPhaseGate_eq_self_of_inner_subKet_allOnes_eq_zero {r : ℕ}
    {R S : Finset (Fin r)} (hRS : R ⊆ S) (η : ℂ)
    {ψR : SubQubitSpace R} (h0 : ⟪subKet R (fun _ ↦ true), ψR⟫_ℂ = 0)
    (ψRest : SubQubitSpace (Finset.univ \ R)) :
    cPhaseGate η S (ketTensorUniv disjoint_sdiff_self_right
      (Finset.union_sdiff_of_subset (Finset.subset_univ R)) ψR ψRest) =
      ketTensorUniv disjoint_sdiff_self_right
        (Finset.union_sdiff_of_subset (Finset.subset_univ R)) ψR ψRest := by
  have hcoord : ψR.ofLp (fun _ ↦ true) = 0 := by rwa [inner_subKet_left] at h0
  ext z
  rw [cPhaseGate_apply, ketTensorUniv_apply]
  by_cases hz : ∀ j ∈ S, z j = true
  · have hsub : (fun q : R ↦ z q.1) = fun _ ↦ true := funext fun q ↦ hz q.1 (hRS q.2)
    rw [hsub, hcoord, zero_mul, mul_zero]
  · simp [hz]

end LayerClustersAndAnnihilation

end Papers.arxiv_2504_06433
