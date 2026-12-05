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
public import Papers.arxiv_2504_06433.EntanglementLemma
public import Papers.arxiv_2504_06433.ParityCircuitReduction
public import Papers.arxiv_2504_06433.TargetProjectionBridges
public import Papers.arxiv_2504_06433.ParitySimulationBridges
public import Papers.arxiv_2504_06433.ParityDepthReduction
public import Papers.arxiv_2504_06433.DepthTwoStructure

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Basic

/-!
# Depth-2 QAC Parity Lower Bound and Fanout Simulation Conjecture

Formalizes the main theorem, Claim 6.9, Remarks 6.10 and 6.11,
clean parity/fanout simulation corollaries, the Section 6.1 depth-3 impossible-topology theorem,
and Conjecture 1.1 of `main.tex`
(`arXiv:2504.06433v1`):

- `separatesAt_tripartition`: extracts a normalized three-way tensor factorization across
  $\{T, T_1, T_2\}$ from separations at $\{T, T_1 \cup T_2\}$ and $\{T \cup T_1, T_2\}$.
- `cPhase_depth_two_claim_simplify_to_T`: Claim 6.9 showing that on any state $\varphi$ separating
  at $\{T, \overline{T}\}$ with $0 \in T$, layer $2$'s target gate $G_\eta(S)$ either disappears
  or simplifies to $G_\eta(S \cap T)$.
- `exists_layer_one_tripartition_of_weaklyComputes`: canonical layer-1 tripartition $\{T, T_1,
  T_2\}$ for $n \ge 4$ constructed via `cPhase_layer_one_target_connects_at_most_one_input` and
  `cPhase_layer_one_not_touch_three_inputs`.
- `cPhase_depth_two_not_alphaComputes_of_tripartition` and
  `qac_depth_two_not_alphaComputes_of_tripartition` (Remarks 6.10 and 6.11): impossibility of
  $|\alpha\rangle$-computing `parityBool` whenever $|0^{n+1}\rangle \otimes |\alpha\rangle$
  separates across $\{T, T_1 \cup T_2\}$ and $\{T \cup T_1, T_2\}$.
- `cPhase_depth_two_not_computes_parity` and `qac_depth_two_not_computes_parity`: for $n \ge 4$,
  no depth-$2$ `CPhaseQACCircuit` or `QACCircuit`
  computes `parityBool` (even uncleanly, with arbitrary many $|0\rangle$-initialized ancillas).
- `qac_depth_two_not_cleanlySimulates_parityGate` and
  `qac_depth_two_not_cleanlySimulates_fanoutGate`: for $n, k \ge 4$, no depth-$2$ `QACCircuit`
  cleanly simulates $\oplus_n$ or $F_k$.
- `qac_depth_three_six_qubit_separates_middle_gate_simplifies`,
  `qac_depth_three_six_qubit_cleanlySimulates_middle_gate_simplifies`,
  `qac_depth_three_six_qubit_cleanlySimulates_parityGate`, and
  `qac_depth_three_six_qubit_cleanlySimulates_fanoutGate`: Section 6.1 impossibility of the
  6-qubit depth-3 topology cleanly simulating classical reversible functions, parity $\oplus_5$,
  or fanout $F_5$ unless the middle $\{1, 2, 3\}$ gate simplifies.
- `QACCannotSimulateFanoutConjecture` and `QACArbitraryAncillaCannotSimulateFanoutConjecture`,
  together with the unconditional depth-2 separation theorems
  `qac_depth_two_cannot_simulate_fanout_family` and
  `qac_depth_two_cannot_simulate_fanout_poly_family`.

## Source correspondence

- `main.tex` (`arXiv:2504.06433v1`):
  - Section 1 (`\label{conj:QACneQACC}`, lines 186–188): `QACCannotSimulateFanoutConjecture`,
    `QACArbitraryAncillaCannotSimulateFanoutConjecture`
  - Section 6 (`\label{thm:depth-2-unclean}`, Claim 6.9, Remarks 6.10–6.11, lines 1347–1515):
    `cPhase_depth_two_claim_simplify_to_T`, `exists_layer_one_tripartition_of_weaklyComputes`,
    `cPhase_depth_two_not_alphaComputes_of_tripartition`,
    `cPhase_depth_two_not_computes_parity`, `qac_depth_two_not_computes_parity`,
    `qac_depth_two_not_cleanlySimulates_parityGate`,
    `qac_depth_two_not_cleanlySimulates_fanoutGate`
  - Section 6.1 (lines 1522–1536, 6-qubit `quantikz` topology):
    `qac_depth_three_six_qubit_separates_middle_gate_simplifies`,
    `qac_depth_three_six_qubit_cleanlySimulates_middle_gate_simplifies`,
    `qac_depth_three_six_qubit_cleanlySimulates_parityGate`,
    `qac_depth_three_six_qubit_cleanlySimulates_fanoutGate`

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2504_06433

/-! ### Section 1: Tripartition Decompositions and Layer Propagation -/

section TripartitionAndPropagation

private lemma sum_bool_lb {α : Type*} [AddCommMonoid α] (f : Bool → α) :
    (∑ b : Bool, f b) = f false + f true := by
  rw [Fintype.sum_bool, add_comm]

/-- A normalized state $\psi$ separating across both $\{T, T_1 \cup T_2\}$ and $\{T \cup T_1,
T_2\}$ admits a normalized three-way tensor factorization `uT ⊗ (u₁ ⊗ u₂)`. -/
theorem separatesAt_tripartition {r : ℕ} {T T₁ T₂ : Finset (Fin r)}
    (hT1 : Disjoint T T₁) (hT2 : Disjoint T T₂) (h12 : Disjoint T₁ T₂)
    (hcov : T ∪ T₁ ∪ T₂ = Finset.univ)
    {ψ : QuantumInformation.QubitSpace r} (hψ : QuantumInformation.IsNormalizedState ψ)
    (hsep1 : SeparatesAt T (T₁ ∪ T₂) ψ) (hsep2 : SeparatesAt (T ∪ T₁) T₂ ψ) :
    ∃ (uT : SubQubitSpace T) (u₁ : SubQubitSpace T₁) (u₂ : SubQubitSpace T₂),
      QuantumInformation.IsNormalizedState uT ∧
      QuantumInformation.IsNormalizedState u₁ ∧
      QuantumInformation.IsNormalizedState u₂ ∧
      ψ = ketTensorUniv (Finset.disjoint_union_right.mpr ⟨hT1, hT2⟩)
        (by rw [← Finset.union_assoc, hcov])
        uT (ketTensorUnion h12 rfl u₁ u₂) := by
  have hT_12 : Disjoint T (T₁ ∪ T₂) := Finset.disjoint_union_right.mpr ⟨hT1, hT2⟩
  have hcovT_12 : T ∪ (T₁ ∪ T₂) = Finset.univ := by rw [← Finset.union_assoc, hcov]
  obtain ⟨_, _, uT, v12, huT, hv12, hψ1⟩ := hsep1.exists_normalized hψ
  obtain ⟨_, _, wT1, u₂', hwT1, hu₂', hψ2⟩ := hsep2.exists_normalized hψ
  have huT_nz : uT ≠ 0 := fun h ↦ by
    have hn := huT.norm_eq_one
    rw [h, norm_zero] at hn
    exact zero_ne_one hn
  have hex_s₀ : ∃ s₀ : T → Bool, uT.ofLp s₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact huT_nz (PiLp.ext h)
  rcases hex_s₀ with ⟨s₀, hs₀⟩
  let u₁' : SubQubitSpace T₁ := WithLp.toLp 2 fun t₁ : T₁ → Bool ↦
    (uT.ofLp s₀)⁻¹ * wT1.ofLp (unionBitstringEquiv hT1 rfl (s₀, t₁))
  have hv12_eq : v12 = ketTensorUnion h12 rfl u₁' u₂' := by
    ext y
    let t₁ : T₁ → Bool := fun j ↦ y ⟨j.1, Finset.mem_union_left T₂ j.2⟩
    let t₂ : T₂ → Bool := fun k ↦ y ⟨k.1, Finset.mem_union_right T₁ k.2⟩
    have hy_eq : y = unionBitstringEquiv h12 rfl (t₁, t₂) := by
      ext ⟨q, hq⟩
      by_cases hq1 : q ∈ T₁
      · exact (unionBitstringEquiv_apply_left h12 rfl t₁ t₂ ⟨q, hq1⟩).symm
      · have hq2 : q ∈ T₂ := (Finset.mem_union.mp hq).resolve_left hq1
        exact (unionBitstringEquiv_apply_right h12 rfl t₁ t₂ ⟨q, hq2⟩).symm
    let z : Fin r → Bool := bipartitionEquiv hT_12 hcovT_12 (s₀, y)
    have hz_T : (fun i : T ↦ z i.1) = s₀ := funext fun i ↦ bipartitionEquiv_apply_left _ _ s₀ y i
    have hz_12 : (fun j : (T₁ ∪ T₂ : Finset (Fin r)) ↦ z j.1) = y := funext fun j ↦
      bipartitionEquiv_apply_right _ _ s₀ y j
    have hz_T1 : (fun k : (T ∪ T₁ : Finset (Fin r)) ↦ z k.1) =
        unionBitstringEquiv hT1 rfl (s₀, t₁) := by
      ext ⟨k, hk⟩
      by_cases hkT : k ∈ T
      · have hzk : z k = s₀ ⟨k, hkT⟩ := bipartitionEquiv_apply_left hT_12 hcovT_12 s₀ y ⟨k, hkT⟩
        rw [hzk, unionBitstringEquiv_apply_left hT1 rfl s₀ t₁ ⟨k, hkT⟩]
      · have hk1 : k ∈ T₁ := (Finset.mem_union.mp hk).resolve_left hkT
        have hk12 : k ∈ T₁ ∪ T₂ := Finset.mem_union_left T₂ hk1
        have hzk : z k = y ⟨k, hk12⟩ := bipartitionEquiv_apply_right hT_12 hcovT_12 s₀ y ⟨k, hk12⟩
        rw [hzk, unionBitstringEquiv_apply_right hT1 rfl s₀ t₁ ⟨k, hk1⟩]
    have hz_T2 : (fun l : T₂ ↦ z l.1) = t₂ := funext fun l ↦
      bipartitionEquiv_apply_right hT_12 hcovT_12 s₀ y ⟨l.1, Finset.mem_union_right T₁ l.2⟩
    have heval := congrArg (fun φ : QuantumInformation.QubitSpace r ↦ φ.ofLp z)
      (hψ1.symm.trans hψ2)
    simp only [ketTensorUniv_apply] at heval
    have heq' : uT.ofLp s₀ * v12.ofLp y =
        wT1.ofLp (unionBitstringEquiv hT1 rfl (s₀, t₁)) * u₂'.ofLp t₂ := by
      rw [hz_T, hz_12, hz_T1, hz_T2] at heval
      exact heval
    have hv_val : v12.ofLp y = u₁'.ofLp t₁ * u₂'.ofLp t₂ := by
      calc
        v12.ofLp y = (uT.ofLp s₀)⁻¹ * (uT.ofLp s₀ * v12.ofLp y) := by
          rw [← mul_assoc, inv_mul_cancel₀ hs₀, one_mul]
        _ = (uT.ofLp s₀)⁻¹ * (wT1.ofLp (unionBitstringEquiv hT1 rfl (s₀, t₁)) * u₂'.ofLp t₂) := by
          rw [heq']
        _ = u₁'.ofLp t₁ * u₂'.ofLp t₂ := by
          dsimp [u₁']
          ring
    rw [hv_val, ketTensorUnion_apply]
  have hnorm12 : ‖u₁'‖ * ‖u₂'‖ = 1 := by
    rw [← norm_ketTensorUnion h12 rfl u₁' u₂', ← hv12_eq, hv12.norm_eq_one]
  have hu₁'_nz : u₁' ≠ 0 := fun h ↦ by
    rw [h, norm_zero, zero_mul] at hnorm12
    exact zero_ne_one hnorm12
  have hu₂'_nz : u₂' ≠ 0 := fun h ↦ by
    rw [h, norm_zero, mul_zero] at hnorm12
    exact zero_ne_one hnorm12
  let u₁ : SubQubitSpace T₁ := (‖u₁'‖⁻¹ : ℂ) • u₁'
  let u₂ : SubQubitSpace T₂ := (‖u₂'‖⁻¹ : ℂ) • u₂'
  refine ⟨uT, u₁, u₂, huT, ?_, ?_, ?_⟩
  · rw [QuantumInformation.isNormalizedState_iff, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg u₁'), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₁'_nz)]
  · rw [QuantumInformation.isNormalizedState_iff, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg u₂'), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₂'_nz)]
  · have hmul : (‖u₁'‖⁻¹ : ℂ) * (‖u₂'‖⁻¹ : ℂ) = 1 := by
      have hmulR : ‖u₁'‖⁻¹ * ‖u₂'‖⁻¹ = 1 := by rw [← mul_inv, hnorm12, inv_one]
      exact_mod_cast hmulR
    have h12_eq : ketTensorUnion h12 rfl u₁ u₂ = v12 := by
      rw [hv12_eq, (ketTensorUnion h12 rfl).map_smul, LinearMap.smul_apply,
        (ketTensorUnion h12 rfl u₁').map_smul, smul_smul, hmul, one_smul]
    rw [h12_eq]
    exact hψ1

/-- Reassociation of a three-way tensor product between `{T, T₁ ∪ T₂}` and `{T ∪ T₁, T₂}`. -/
lemma ketTensorUniv_tripartition_assoc {r : ℕ} {T T₁ T₂ : Finset (Fin r)}
    (hT1 : Disjoint T T₁) (hT2 : Disjoint T T₂) (h12 : Disjoint T₁ T₂)
    (hcov : T ∪ T₁ ∪ T₂ = Finset.univ)
    (uT : SubQubitSpace T) (u₁ : SubQubitSpace T₁) (u₂ : SubQubitSpace T₂) :
    ketTensorUniv (Finset.disjoint_union_right.mpr ⟨hT1, hT2⟩)
        (by rw [← Finset.union_assoc, hcov]) uT (ketTensorUnion h12 rfl u₁ u₂) =
      ketTensorUniv (Finset.disjoint_union_left.mpr ⟨hT2, h12⟩) hcov
        (ketTensorUnion hT1 rfl uT u₁) u₂ := by
  ext z
  simp only [ketTensorUniv_apply, ketTensorUnion_apply]
  ring

/-- Every computational basis state `ket x` separates across any nontrivial bipartition `{A, B}`.
-/
lemma ket_separatesAt {r : ℕ} {A B : Finset (Fin r)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (x : Fin r → Bool) :
    SeparatesAt A B (QuantumInformation.ket x) := by
  refine ⟨hA, hB, hAB, hcov, subKet A (fun i ↦ x i.1), subKet B (fun j ↦ x j.1), ?_⟩
  rw [ketTensorUniv_subKet]
  congr 1
  ext k
  by_cases hk : k ∈ A
  · exact (bipartitionEquiv_apply_left hAB hcov
      (fun i : A ↦ x i.1) (fun j : B ↦ x j.1) ⟨k, hk⟩).symm
  · have hkB : k ∈ B := (Finset.mem_union.mp (hcov ▸ Finset.mem_univ k)).resolve_left hk
    exact (bipartitionEquiv_apply_right hAB hcov
      (fun i : A ↦ x i.1) (fun j : B ↦ x j.1) ⟨k, hkB⟩).symm

private lemma subCPhaseLayerProd_apply {r : ℕ} {A : Finset (Fin r)}
    (G : Finset (Finset (Fin r))) (phase : Finset (Fin r) → ℂ)
    (hcomm : (G : Set (Finset (Fin r))).Pairwise
      (Function.onFun Commute (fun S ↦ subCPhaseGate (phase S) (S.subtype (· ∈ A)))))
    (ψ : SubQubitSpace A) (y : A → Bool) :
    (G.noncommProd (fun S ↦ subCPhaseGate (phase S) (S.subtype (· ∈ A))) hcomm ψ).ofLp y =
      (∏ S ∈ G, if ∀ j : A, j.1 ∈ S → y j = true then phase S else 1) * ψ.ofLp y := by
  classical
  induction G using Finset.induction with
  | empty => simp
  | insert S G hS ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hS, Finset.prod_insert hS]
      change (subCPhaseGate (phase S) (S.subtype (· ∈ A))
        (G.noncommProd (fun T ↦ subCPhaseGate (phase T) (T.subtype (· ∈ A))) _ ψ)).ofLp y = _
      rw [subCPhaseGate_apply, ih]
      simp only [Finset.mem_subtype]
      ring

private lemma cPhaseLayer_restrict_apply {r : ℕ} (A : Finset (Fin r))
    (L : CPhaseLayer r) (ψ : SubQubitSpace A) (y : A → Bool) :
    (L.restrict A ψ).ofLp y =
      (∏ S ∈ L.gates.filter (· ⊆ A),
        if ∀ j : A, j.1 ∈ S → y j = true then L.phase S else 1) * ψ.ofLp y :=
  subCPhaseLayerProd_apply (L.gates.filter (· ⊆ A)) L.phase _ ψ y

/-- Subsystem `CPhaseLayer.restrict` splits across `ketTensorUnion` whenever every gate inside
`T₁ ∪ T₂` lies inside `T₁` or inside `T₂`. -/
lemma cPhaseLayer_restrict_ketTensorUnion {r : ℕ} {T₁ T₂ : Finset (Fin r)}
    (h12 : Disjoint T₁ T₂) (L : CPhaseLayer r)
    (hsplit : ∀ S ∈ L.gates, S ⊆ T₁ ∪ T₂ → S ⊆ T₁ ∨ S ⊆ T₂)
    (u₁ : SubQubitSpace T₁) (u₂ : SubQubitSpace T₂) :
    L.restrict (T₁ ∪ T₂) (ketTensorUnion h12 rfl u₁ u₂) =
      ketTensorUnion h12 rfl (L.restrict T₁ u₁) (L.restrict T₂ u₂) := by
  classical
  have hdisjF : Disjoint (L.gates.filter (· ⊆ T₁)) (L.gates.filter (· ⊆ T₂)) := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    obtain ⟨j, hj⟩ := L.nonempty S (Finset.filter_subset _ L.gates hS1)
    exact Finset.disjoint_left.mp h12 ((Finset.mem_filter.mp hS1).2 hj)
      ((Finset.mem_filter.mp hS2).2 hj)
  have hfilt : L.gates.filter (· ⊆ T₁ ∪ T₂) =
      L.gates.filter (· ⊆ T₁) ∪ L.gates.filter (· ⊆ T₂) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hS, hsub⟩
      rcases hsplit S hS hsub with h1 | h2
      · exact Or.inl ⟨hS, h1⟩
      · exact Or.inr ⟨hS, h2⟩
    · rintro (⟨hS, h1⟩ | ⟨hS, h2⟩)
      · exact ⟨hS, h1.trans Finset.subset_union_left⟩
      · exact ⟨hS, h2.trans Finset.subset_union_right⟩
  have hprod_eq : ∀ y : (T₁ ∪ T₂ : Finset (Fin r)) → Bool,
      (∏ S ∈ L.gates.filter (· ⊆ T₁ ∪ T₂),
          if ∀ j : (T₁ ∪ T₂ : Finset (Fin r)), j.1 ∈ S → y j = true then L.phase S else 1) =
        (∏ S ∈ L.gates.filter (· ⊆ T₁),
          if ∀ j : T₁, j.1 ∈ S → y ⟨j.1, Finset.mem_union_left T₂ j.2⟩ = true
          then L.phase S else 1) *
        (∏ S ∈ L.gates.filter (· ⊆ T₂),
          if ∀ j : T₂, j.1 ∈ S → y ⟨j.1, Finset.mem_union_right T₁ j.2⟩ = true
          then L.phase S else 1) := by
    intro y
    rw [hfilt, Finset.prod_union hdisjF]
    congr 1
    · refine Finset.prod_congr rfl fun S hS ↦ ?_
      have hiff :
          (∀ j : (T₁ ∪ T₂ : Finset (Fin r)), j.1 ∈ S → y j = true) ↔
            ∀ j : T₁, j.1 ∈ S → y ⟨j.1, Finset.mem_union_left T₂ j.2⟩ = true :=
        ⟨fun h j hj ↦ h ⟨j.1, Finset.mem_union_left T₂ j.2⟩ hj,
         fun h j hj ↦ h ⟨j.1, (Finset.mem_filter.mp hS).2 hj⟩ hj⟩
      exact if_congr hiff rfl rfl
    · refine Finset.prod_congr rfl fun S hS ↦ ?_
      have hiff :
          (∀ j : (T₁ ∪ T₂ : Finset (Fin r)), j.1 ∈ S → y j = true) ↔
            ∀ j : T₂, j.1 ∈ S → y ⟨j.1, Finset.mem_union_right T₁ j.2⟩ = true :=
        ⟨fun h j hj ↦ h ⟨j.1, Finset.mem_union_right T₁ j.2⟩ hj,
         fun h j hj ↦ h ⟨j.1, (Finset.mem_filter.mp hS).2 hj⟩ hj⟩
      exact if_congr hiff rfl rfl
  ext y
  rw [cPhaseLayer_restrict_apply, ketTensorUnion_apply, ketTensorUnion_apply,
    cPhaseLayer_restrict_apply, cPhaseLayer_restrict_apply, hprod_eq y]
  ring

private lemma subSingleQubitOp_ketTensorUnion_left {r : ℕ} {A B S : Finset (Fin r)}
    (hAB : Disjoint A B) (hun : A ∪ B = S) (j : A) (U : SingleQubitGate)
    (uA : SubQubitSpace A) (uB : SubQubitSpace B) :
    subSingleQubitOp ⟨j.1, hun ▸ Finset.mem_union_left B j.2⟩ U (ketTensorUnion hAB hun uA uB) =
      ketTensorUnion hAB hun (subSingleQubitOp j U uA) uB := by
  ext y
  rw [subSingleQubitOp_apply, ketTensorUnion_apply, subSingleQubitOp_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  let jS : S := ⟨j.1, hun ▸ Finset.mem_union_left B j.2⟩
  have h1 : (fun i : A ↦ Function.update y jS b ⟨i.1, hun ▸ Finset.mem_union_left B i.2⟩) =
      Function.update (fun i : A ↦ y ⟨i.1, hun ▸ Finset.mem_union_left B i.2⟩) j b := by
    ext i
    by_cases hi : i = j
    · subst hi
      simp [jS]
    · have hne : (⟨i.1, hun ▸ Finset.mem_union_left B i.2⟩ : S) ≠ jS :=
        fun h ↦ hi (Subtype.ext (congrArg (fun x : S ↦ x.1) h))
      simp [Function.update_of_ne hne, Function.update_of_ne hi]
  have h2 : (fun k : B ↦ Function.update y jS b ⟨k.1, hun ▸ Finset.mem_union_right A k.2⟩) =
      fun k : B ↦ y ⟨k.1, hun ▸ Finset.mem_union_right A k.2⟩ := by
    ext k
    have hne : (⟨k.1, hun ▸ Finset.mem_union_right A k.2⟩ : S) ≠ jS := fun h ↦
      Finset.disjoint_left.mp hAB j.2 ((congrArg (fun x : S ↦ x.1) h) ▸ k.2)
    rw [Function.update_of_ne hne]
  rw [ketTensorUnion_apply, h1, h2]
  ring

private lemma subSingleQubitOp_ketTensorUnion_right {r : ℕ} {A B S : Finset (Fin r)}
    (hAB : Disjoint A B) (hun : A ∪ B = S) (j : B) (U : SingleQubitGate)
    (uA : SubQubitSpace A) (uB : SubQubitSpace B) :
    subSingleQubitOp ⟨j.1, hun ▸ Finset.mem_union_right A j.2⟩ U (ketTensorUnion hAB hun uA uB) =
      ketTensorUnion hAB hun uA (subSingleQubitOp j U uB) := by
  ext y
  rw [subSingleQubitOp_apply, ketTensorUnion_apply, subSingleQubitOp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  let jS : S := ⟨j.1, hun ▸ Finset.mem_union_right A j.2⟩
  have h1 : (fun i : A ↦ Function.update y jS b ⟨i.1, hun ▸ Finset.mem_union_left B i.2⟩) =
      fun i : A ↦ y ⟨i.1, hun ▸ Finset.mem_union_left B i.2⟩ := by
    ext i
    have hne : (⟨i.1, hun ▸ Finset.mem_union_left B i.2⟩ : S) ≠ jS := fun h ↦
      Finset.disjoint_left.mp hAB i.2 ((congrArg (fun x : S ↦ x.1) h).symm ▸ j.2)
    rw [Function.update_of_ne hne]
  have h2 : (fun k : B ↦ Function.update y jS b ⟨k.1, hun ▸ Finset.mem_union_right A k.2⟩) =
      Function.update (fun k : B ↦ y ⟨k.1, hun ▸ Finset.mem_union_right A k.2⟩) j b := by
    ext k
    by_cases hk : k = j
    · subst hk
      simp [jS]
    · have hne : (⟨k.1, hun ▸ Finset.mem_union_right A k.2⟩ : S) ≠ jS :=
        fun h ↦ hk (Subtype.ext (congrArg (fun x : S ↦ x.1) h))
      simp [Function.update_of_ne hne, Function.update_of_ne hk]
  rw [ketTensorUnion_apply, h1, h2]
  ring

/-- Compatibility of `subSingleQubitLayerOp` with `ketTensorUnion`. -/
theorem subSingleQubitLayerOp_ketTensorUnion {r : ℕ} {A B S : Finset (Fin r)}
    (hAB : Disjoint A B) (hun : A ∪ B = S) (L : S → SingleQubitGate)
    (uA : SubQubitSpace A) (uB : SubQubitSpace B) :
    subSingleQubitLayerOp L (ketTensorUnion hAB hun uA uB) =
      ketTensorUnion hAB hun
        (subSingleQubitLayerOp (fun i : A ↦ L ⟨i.1, hun ▸ Finset.mem_union_left B i.2⟩) uA)
        (subSingleQubitLayerOp (fun j : B ↦ L ⟨j.1, hun ▸ Finset.mem_union_right A j.2⟩) uB) := by
  let embA : A ↪ S := ⟨fun i ↦ ⟨i.1, hun ▸ Finset.mem_union_left B i.2⟩,
    fun i₁ i₂ h ↦ Subtype.ext (congrArg (fun x : S ↦ x.1) h)⟩
  let embB : B ↪ S := ⟨fun j ↦ ⟨j.1, hun ▸ Finset.mem_union_right A j.2⟩,
    fun j₁ j₂ h ↦ Subtype.ext (congrArg (fun x : S ↦ x.1) h)⟩
  let SA : Finset S := Finset.univ.map embA
  let SB : Finset S := Finset.univ.map embB
  have hdisjS : Disjoint SA SB := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases Finset.mem_map.mp hxA with ⟨i, _, rfl⟩
    rcases Finset.mem_map.mp hxB with ⟨j, _, hj⟩
    exact Finset.disjoint_left.mp hAB i.2 ((congrArg (fun x : S ↦ x.1) hj) ▸ j.2)
  have hcovS : SA ∪ SB = Finset.univ := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and, iff_true, SA, SB]
    rcases Finset.mem_union.mp (hun ▸ hx) with hxA | hxB
    · exact Or.inl ⟨⟨x, hxA⟩, rfl⟩
    · exact Or.inr ⟨⟨x, hxB⟩, rfl⟩
  have hleft : ∀ (F : Finset A) (vA : SubQubitSpace A) (vB : SubQubitSpace B),
      subSingleQubitLayerSubsetOp L (F.map embA) (ketTensorUnion hAB hun vA vB) =
        ketTensorUnion hAB hun (subSingleQubitLayerSubsetOp
          (fun i : A ↦ L (embA i)) F vA) vB := by
    intro F vA vB
    induction F using Finset.induction with
    | empty => simp
    | insert j F hj ih =>
        rw [Finset.map_insert, subSingleQubitLayerSubsetOp_insert L (by simpa using hj),
          subSingleQubitLayerSubsetOp_insert _ hj, LinearMap.comp_apply, LinearMap.comp_apply, ih]
        exact subSingleQubitOp_ketTensorUnion_left hAB hun j (L (embA j)) _ vB
  have hright : ∀ (F : Finset B) (vA : SubQubitSpace A) (vB : SubQubitSpace B),
      subSingleQubitLayerSubsetOp L (F.map embB) (ketTensorUnion hAB hun vA vB) =
        ketTensorUnion hAB hun vA (subSingleQubitLayerSubsetOp
          (fun j : B ↦ L (embB j)) F vB) := by
    intro F vA vB
    induction F using Finset.induction with
    | empty => simp
    | insert j F hj ih =>
        rw [Finset.map_insert, subSingleQubitLayerSubsetOp_insert L (by simpa using hj),
          subSingleQubitLayerSubsetOp_insert _ hj, LinearMap.comp_apply, LinearMap.comp_apply, ih]
        exact subSingleQubitOp_ketTensorUnion_right hAB hun j (L (embB j)) vA _
  have hunion : subSingleQubitLayerSubsetOp L (SA ∪ SB) =
      subSingleQubitLayerSubsetOp L SA ∘ₗ subSingleQubitLayerSubsetOp L SB :=
    Finset.noncommProd_union_of_disjoint hdisjS (fun j ↦ qubitUpdateOp j (L j))
      (fun i _ k _ hik ↦ qubitUpdateOp_comm hik (L i) (L k))
  change subSingleQubitLayerSubsetOp L Finset.univ (ketTensorUnion hAB hun uA uB) = _
  rw [← hcovS, hunion, LinearMap.comp_apply, hright Finset.univ uA uB,
    hleft Finset.univ uA _]
  rfl

private def flipLayer {r : ℕ} (v : Fin r → Bool) : SingleQubitLayer r :=
  fun j ↦ if v j then SingleQubitGate.gatePauliX else SingleQubitGate.gateId

private lemma singleQubitLayerSubsetOp_flipLayer_apply {r : ℕ} (v : Fin r → Bool)
    (S : Finset (Fin r)) (ψ : QuantumInformation.QubitSpace r) (z : Fin r → Bool) :
    (singleQubitLayerSubsetOp (flipLayer v) S ψ).ofLp z =
      ψ.ofLp (fun j ↦ if j ∈ S then xor (v j) (z j) else z j) := by
  induction S using Finset.induction generalizing z with
  | empty => simp
  | insert k S hk ih =>
      rw [singleQubitLayerSubsetOp_insert (flipLayer v) hk, LinearMap.comp_apply,
        singleQubitOp_apply, sum_bool_lb]
      have hupd_eq : ∀ b : Bool,
          (fun j ↦ if j ∈ S then xor (v j) (Function.update z k b j)
            else Function.update z k b j) =
          Function.update (fun j ↦ if j ∈ S then xor (v j) (z j) else z j) k b := by
        intro b
        ext j
        by_cases hj : j = k
        · subst hj
          simp [hk]
        · by_cases hjS : j ∈ S <;> simp [hjS, Function.update_of_ne hj]
      have hrhs : (fun j ↦ if j ∈ insert k S then xor (v j) (z j) else z j) =
          Function.update (fun j ↦ if j ∈ S then xor (v j) (z j) else z j) k
            (xor (v k) (z k)) := by
        ext j
        by_cases hj : j = k
        · subst hj
          simp
        · simp [hj]
      rw [ih, ih, hupd_eq false, hupd_eq true, hrhs]
      cases hvk : v k <;> cases hzk : z k <;> simp [flipLayer, hvk]

private lemma singleQubitLayerOp_flipLayer_apply {r : ℕ} (v : Fin r → Bool)
    (ψ : QuantumInformation.QubitSpace r) (z : Fin r → Bool) :
    (singleQubitLayerOp (flipLayer v) ψ).ofLp z = ψ.ofLp (fun j ↦ xor (v j) (z j)) := by
  change (singleQubitLayerSubsetOp (flipLayer v) Finset.univ ψ).ofLp z = _
  rw [singleQubitLayerSubsetOp_flipLayer_apply]
  simp

private def liftInput {n m : ℕ} (x : Fin n → Bool) : Fin (1 + n + m) → Bool :=
  fun j ↦ if hj : 1 ≤ j.1 ∧ j.1 < 1 + n then x ⟨j.1 - 1, by omega⟩ else false

private lemma flipLayer_liftInput_circuitInitState {n m : ℕ} (x : Fin n → Bool)
    (α : QuantumInformation.QubitSpace m) :
    singleQubitLayerOp (flipLayer (liftInput x))
        (circuitInitState false (QuantumInformation.ket (fun _ : Fin n ↦ false)) α) =
      circuitInitState false (QuantumInformation.ket x) α := by
  let v : Fin (1 + n + m) → Bool := liftInput (m := m) x
  change singleQubitLayerOp (flipLayer v) _ = _
  ext z
  rw [singleQubitLayerOp_flipLayer_apply, circuitInitState_apply, circuitInitState_apply,
    QuantumInformation.ket_apply, QuantumInformation.ket_apply]
  have h0 : v (0 : Fin (1 + n + m)) = false := by
    have h0v : ¬ (1 ≤ (0 : Fin (1 + n + m)).1 ∧ (0 : Fin (1 + n + m)).1 < 1 + n) := by
      intro h; have h1 := h.1; have h0val : (0 : Fin (1 + n + m)).1 = 0 := rfl; omega
    exact dite_eq_right h0v
  have hin : ∀ i : Fin n,
      v ⟨1 + i.1, by omega⟩ = x i := fun i ↦ by
    have hi : 1 ≤ (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)).1 ∧
        (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)).1 < 1 + n := by dsimp; omega
    change (if h : _ then _ else false) = x i
    rw [dite_eq_left hi]
    congr 1
    exact Fin.ext (by dsimp; omega)
  have hanc : ∀ j : Fin m, v ⟨1 + n + j.1, by omega⟩ = false := fun j ↦ by
    have hj : ¬ (1 ≤ (⟨1 + n + j.1, by omega⟩ : Fin (1 + n + m)).1 ∧
        (⟨1 + n + j.1, by omega⟩ : Fin (1 + n + m)).1 < 1 + n) := by dsimp; omega
    exact dite_eq_right hj
  have hxor_in :
      (fun i : Fin n ↦ xor (v ⟨1 + i.1, by omega⟩) (z ⟨1 + i.1, by omega⟩)) =
        (fun _ ↦ false) ↔ (fun i : Fin n ↦ z ⟨1 + i.1, by omega⟩) = x := by
    constructor
    · intro h
      ext i
      have hi := congrFun h i
      rw [hin i] at hi
      cases h1 : x i <;> cases h2 : z ⟨1 + i.1, by omega⟩ <;> simp_all
    · intro h
      ext i
      rw [hin i, ← congrFun h i]
      cases z ⟨1 + i.1, by omega⟩ <;> rfl
  have hxor_anc :
      (fun j : Fin m ↦ xor (v ⟨1 + n + j.1, by omega⟩) (z ⟨1 + n + j.1, by omega⟩)) =
        fun j : Fin m ↦ z ⟨1 + n + j.1, by omega⟩ := by
    ext j
    rw [hanc j, Bool.false_xor]
  rw [h0, Bool.false_xor, hxor_anc]
  by_cases hz0 : z 0 = false <;>
    by_cases hzx : (fun i : Fin n ↦ z ⟨1 + i.1, by omega⟩) = x
  · rw [ite_eq_left hz0, ite_eq_left (hxor_in.mpr hzx), ite_eq_left hzx]
  · have hnx :
        (fun i : Fin n ↦ xor (v ⟨1 + i.1, by omega⟩) (z ⟨1 + i.1, by omega⟩)) ≠
          fun _ ↦ false := fun h ↦ hzx (hxor_in.mp h)
    rw [ite_eq_left hz0, ite_eq_right hnx, ite_eq_right hzx]
  · rw [ite_eq_right hz0]
    ring
  · rw [ite_eq_right hz0]
    ring

end TripartitionAndPropagation

/-! ### Section 2: Target-Gate Simplification Claim and Canonical Layer-1 Tripartition -/

section ClaimAndPartition

/-- If qubit $0$ is not pass-through on `L₂₅`, $0 \in S \in L_2.\mathrm{gates}$ with
`L₂.phase S ≠ 1`, $\varphi$ separates across `{T, Finset.univ \ T}` with $0 \in T$, and
`L₂₅ (L₂.op φ)` leaves qubit $0$ unentangled in $|b⟩$, then `cPhaseGate (L₂.phase S) S` either
disappears on $\varphi$ or simplifies to `cPhaseGate (L₂.phase S) (S ∩ T)`. -/
theorem cPhase_depth_two_claim_simplify_to_T {r : ℕ} [NeZero r]
    (L₂ : CPhaseLayer r) (L₂₅ : SingleQubitLayer r)
    (hnotPass : ¬ IsSemiclassical (L₂₅ 0))
    {S : Finset (Fin r)} (hSL₂ : S ∈ L₂.gates) (h0S : (0 : Fin r) ∈ S) (hSη : L₂.phase S ≠ 1)
    {T : Finset (Fin r)} (hTc_ne : (Finset.univ \ T).Nonempty)
    (h0T : (0 : Fin r) ∈ T)
    {φ : QuantumInformation.QubitSpace r}
    (hsepT : SeparatesAt T (Finset.univ \ T) φ)
    {bout : Bool} {τ : SubQubitSpace (Finset.univ.erase (0 : Fin r))}
    (hout : singleQubitLayerOp L₂₅ (L₂.op φ) = ketTensorUniv
      (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase 0 Finset.univ))
      (Finset.insert_erase (Finset.mem_univ 0)) (subKet {0} (fun _ ↦ bout)) τ) :
    CPhaseDisappearsOn (L₂.phase S) S φ ∨
      cPhaseGate (L₂.phase S) S φ = cPhaseGate (L₂.phase S) (S ∩ T) φ := by
  have hdisj0 : Disjoint ({0} : Finset (Fin r)) (Finset.univ.erase 0) :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase 0 Finset.univ)
  have hcov0 : ({0} : Finset (Fin r)) ∪ Finset.univ.erase 0 = Finset.univ :=
    Finset.insert_erase (Finset.mem_univ 0)
  have h0_eraseS : ∀ G ∈ (L₂.erase S).gates, (0 : Fin r) ∉ G := fun G hG h0G ↦ by
    rw [CPhaseLayer.mem_erase_gates] at hG
    exact Finset.disjoint_left.mp (L₂.disjoint hG.2 hSL₂ hG.1) h0G h0S
  have herase_ne : (Finset.univ.erase (0 : Fin r)).Nonempty := by
    obtain ⟨x, hx⟩ := hTc_ne
    have hx0 : x ≠ 0 := fun h ↦ (Finset.mem_sdiff.mp hx).2 (h ▸ h0T)
    exact ⟨x, Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩⟩
  have hsep_out : SeparatesAt {0} (Finset.univ.erase 0) (cPhaseGate (L₂.phase S) S φ) := by
    replace hout : singleQubitLayerOp L₂₅ (L₂.op φ) =
        ketTensorUniv hdisj0 hcov0 (subKet {0} (fun _ ↦ bout)) τ := hout
    have h1 := congrArg (singleQubitLayerOp (fun j ↦ (L₂₅ j).gateAdjoint)) hout
    rw [← LinearMap.comp_apply, singleQubitLayerOp_adjoint_comp, LinearMap.id_apply,
      singleQubitLayerOp_ketTensorUniv] at h1
    have h2 := congrArg (L₂.erase S).adjoint.op h1
    have h0_adj : ∀ G ∈ (L₂.erase S).adjoint.gates, (0 : Fin r) ∉ G := fun G hG ↦ by
      rw [CPhaseLayer.adjoint_gates] at hG
      exact h0_eraseS G hG
    rw [L₂.op_eq_erase_comp hSL₂, LinearMap.comp_apply,
      ← LinearMap.comp_apply (L₂.erase S).adjoint.op, (L₂.erase S).adjoint_op_comp,
      LinearMap.id_apply, cPhaseLayer_op_eraseZero_ketTensorUniv hdisj0 hcov0 _ h0_adj] at h2
    exact ⟨Finset.singleton_nonempty 0, herase_ne, hdisj0, hcov0, _, _, h2⟩
  rcases cPhaseGate_simplify_of_separatesAt hSη hsepT hsep_out with
    hdis | ⟨T_s, hTsS, hTs_sub, hTs_eq⟩
  · exact Or.inl hdis
  · have heqT : cPhaseGate (L₂.phase S) S φ = cPhaseGate (L₂.phase S) T_s φ :=
      hTs_eq.elim (fun h ↦ h ▸ rfl) (fun h ↦ h.2.1)
    rcases hTs_sub with hTsT | hTsTc | hTs0 | hTsE
    · exact Or.inr (cPhaseGate_eq_cPhaseGate_of_subset hSη
        (Finset.subset_inter hTsS hTsT) Finset.inter_subset_left heqT)
    · exact Or.inl (not_cPhaseSimplifiesTo_of_not_mem_zero L₂ L₂₅ hnotPass hSL₂ h0S hSη hout
        hTsS (fun h0 ↦ (Finset.mem_sdiff.mp (hTsTc h0)).2 h0T) heqT)
    · have hTsT : T_s ⊆ T := fun j hj ↦ (Finset.mem_singleton.mp (hTs0 hj)) ▸ h0T
      exact Or.inr (cPhaseGate_eq_cPhaseGate_of_subset hSη
        (Finset.subset_inter hTsS hTsT) Finset.inter_subset_left heqT)
    · exact Or.inl (not_cPhaseSimplifiesTo_of_not_mem_zero L₂ L₂₅ hnotPass hSL₂ h0S hSη hout
        hTsS (fun h0 ↦ Finset.notMem_erase 0 Finset.univ (hTsE h0)) heqT)

private lemma exists_three_distinct_of_card_ge_three_lb {α : Type*}
    {F : Finset α} (hF : 3 ≤ F.card) :
    ∃ a b c : α, a ∈ F ∧ b ∈ F ∧ c ∈ F ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
  have h2 : 1 < (F.erase a).card := by
    rw [Finset.card_erase_of_mem ha]
    omega
  obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp h2
  exact ⟨a, b, c, ha, Finset.erase_subset a F hb, Finset.erase_subset a F hc,
    (Finset.mem_erase.mp hb).1.symm, (Finset.mem_erase.mp hc).1.symm, hbc⟩

/-- **Canonical Layer-1 Tripartition**: for $n \ge 4$, in any depth-$2$ `CPhaseQACCircuit` weakly
computing `parityBool`, setting $T := \mathrm{clusterAt}\,0$ on the pruned layer $1$ yields a
tripartition $\{T, T_1, T_2\}$ of `Finset.univ` separating layer-$1$ gates, with $0 \in T$,
$(T \cap \mathrm{Inputs}).\mathrm{card} \le 1$, distinct inputs $q_2, q_3 \in T_1$, and input
$q_4 \in T_2$. -/
theorem exists_layer_one_tripartition_of_weaklyComputes {n m : ℕ} (hn : 4 ≤ n)
    (C : CPhaseQACCircuit 2 (1 + n + m)) (hC : CPhaseWeaklyComputes C parityBool) :
    let L₁ := C.pruneUnitPhases.cPhaseLayers 0
    ∃ (T T₁ T₂ : Finset (Fin (1 + n + m))) (q₂ q₃ q₄ : Fin (1 + n + m)),
      Disjoint T T₁ ∧ Disjoint T T₂ ∧ Disjoint T₁ T₂ ∧
      T ∪ T₁ ∪ T₂ = Finset.univ ∧
      (0 : Fin (1 + n + m)) ∈ T ∧
      (T.filter (fun q ↦ 1 ≤ q.1 ∧ q.1 < 1 + n)).card ≤ 1 ∧
      q₂ ∈ T₁ ∧ q₃ ∈ T₁ ∧ q₂ ≠ q₃ ∧
      (1 ≤ q₂.1 ∧ q₂.1 < 1 + n) ∧ (1 ≤ q₃.1 ∧ q₃.1 < 1 + n) ∧
      q₄ ∈ T₂ ∧ (1 ≤ q₄.1 ∧ q₄.1 < 1 + n) ∧
      ∀ G ∈ L₁.gates, G ⊆ T ∨ G ⊆ T₁ ∨ G ⊆ T₂ := by
  intro L₁
  let C' := C.pruneUnitPhases
  have hC' : CPhaseWeaklyComputes C' parityBool := by
    rcases hC with ⟨α, hαnorm, hcomp⟩
    refine ⟨α, hαnorm, fun x ↦ ?_⟩
    simpa [C', CPhaseQACCircuit.pruneUnitPhases_cPhaseQacEval] using hcomp x
  let T := L₁.clusterAt 0
  have h0T : (0 : Fin (1 + n + m)) ∈ T := L₁.mem_clusterAt_self 0
  have hT_in_le1 : (T.filter (fun q ↦ 1 ≤ q.1 ∧ q.1 < 1 + n)).card ≤ 1 := by
    cases hinc : L₁.incidentGate 0 with
    | none =>
        have hT0 : T = {0} := L₁.clusterAt_eq_singleton_of_none hinc
        have hfilt : T.filter (fun q ↦ 1 ≤ q.1 ∧ q.1 < 1 + n) = ∅ := by
          rw [hT0]
          refine Finset.filter_eq_empty_iff.mpr fun q hq hqin ↦ ?_
          rw [Finset.mem_singleton.mp hq] at hqin
          have h0v : (0 : Fin (1 + n + m)).1 = 0 := rfl
          omega
        rw [hfilt, Finset.card_empty]
        omega
    | some G₀ =>
        obtain ⟨hG₀, h0G₀⟩ := CPhaseLayer.incidentGate_eq_some_iff.mp hinc
        have hTG₀ : T = G₀ := L₁.clusterAt_eq_of_incidentGate_some hinc
        rw [hTG₀]
        exact cPhase_layer_one_target_connects_at_most_one_input (by omega) C' hC' hG₀
          (C.pruneUnitPhases_phase_ne_one 0 hG₀) h0G₀
  let Inputs : Finset (Fin (1 + n + m)) := Finset.univ.filter (fun q ↦ 1 ≤ q.1 ∧ q.1 < 1 + n)
  have hIn_card : Inputs.card = n := by
    have hbij : Inputs.card = (Finset.univ : Finset (Fin n)).card := by
      refine Finset.card_bij
        (fun q hq ↦ ⟨q.1 - 1, have := (Finset.mem_filter.mp hq).2; by omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb h
        have ha1 := (Finset.mem_filter.mp ha).2.1
        have hb1 := (Finset.mem_filter.mp hb).2.1
        have hv := congrArg Fin.val h
        dsimp at hv
        exact Fin.ext (by omega)
      · intro i _
        refine ⟨⟨1 + i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩
    simpa using hbij
  have hInT : Inputs ∩ T = T.filter (fun q ↦ 1 ≤ q.1 ∧ q.1 < 1 + n) := by
    ext q
    simp only [Inputs, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
  have hdiff_card : 3 ≤ (Inputs \ T).card := by
    rw [Finset.card_sdiff, Finset.inter_comm T Inputs, hIn_card, hInT]
    omega
  obtain ⟨p₂, p₃, p₄, hp₂, hp₃, hp₄, hp₂₃, hp₂₄, hp₃₄⟩ :=
    exists_three_distinct_of_card_ge_three_lb hdiff_card
  have hp₂_in : 1 ≤ p₂.1 ∧ p₂.1 < 1 + n := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp₂).1).2
  have hp₃_in : 1 ≤ p₃.1 ∧ p₃.1 < 1 + n := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp₃).1).2
  have hp₄_in : 1 ≤ p₄.1 ∧ p₄.1 < 1 + n := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp₄).1).2
  have hp₂nT : p₂ ∉ T := (Finset.mem_sdiff.mp hp₂).2
  have hp₃nT : p₃ ∉ T := (Finset.mem_sdiff.mp hp₃).2
  have hp₄nT : p₄ ∉ T := (Finset.mem_sdiff.mp hp₄).2
  have hnot_all_same :
      ¬ (p₂ ∈ L₁.clusterAt p₄ ∧ p₃ ∈ L₁.clusterAt p₄) := by
    rintro ⟨hp₂c, hp₃c⟩
    have hG : L₁.clusterAt p₄ ∈ L₁.gates := L₁.clusterAt_mem_gates_of_ne hp₂₄ hp₂c
    have hle2 := cPhase_layer_one_not_touch_three_inputs (by omega) C' hC' hG
      (C.pruneUnitPhases_phase_ne_one 0 hG)
    let F := (L₁.clusterAt p₄).filter (fun q ↦ 1 ≤ q.1 ∧ q.1 < 1 + n)
    have hsub : {p₂, p₃, p₄} ⊆ F := fun q hq ↦ by
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact Finset.mem_filter.mpr ⟨hp₂c, hp₂_in⟩
      · rcases Finset.mem_insert.mp hq' with rfl | hq''
        · exact Finset.mem_filter.mpr ⟨hp₃c, hp₃_in⟩
        · rw [Finset.mem_singleton.mp hq'']
          exact Finset.mem_filter.mpr ⟨L₁.mem_clusterAt_self p₄, hp₄_in⟩
    have h3 : 3 ≤ F.card := by
      have hcard3 : ({p₂, p₃, p₄} : Finset (Fin (1 + n + m))).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hp₂₃, hp₂₄]), Finset.card_pair hp₃₄]
      exact hcard3 ▸ Finset.card_le_card hsub
    dsimp [F] at h3
    omega
  have hsep_triple : ∃ q₂ q₃ q₄ : Fin (1 + n + m),
      q₂ ∉ T ∧ q₃ ∉ T ∧ q₄ ∉ T ∧ q₂ ≠ q₃ ∧
      (1 ≤ q₂.1 ∧ q₂.1 < 1 + n) ∧ (1 ≤ q₃.1 ∧ q₃.1 < 1 + n) ∧ (1 ≤ q₄.1 ∧ q₄.1 < 1 + n) ∧
      q₂ ∉ L₁.clusterAt q₄ ∧ q₃ ∉ L₁.clusterAt q₄ := by
    by_cases hc23 : L₁.clusterAt p₂ = L₁.clusterAt p₃
    · refine ⟨p₂, p₃, p₄, hp₂nT, hp₃nT, hp₄nT, hp₂₃, hp₂_in, hp₃_in, hp₄_in, ?_, ?_⟩
      · intro h24
        apply hnot_all_same
        have hc24 : L₁.clusterAt p₂ = L₁.clusterAt p₄ :=
          (L₁.mem_clusterAt_iff_clusterAt_eq p₂ p₄).mp h24
        refine ⟨h24, ?_⟩
        rw [← hc24, hc23]
        exact L₁.mem_clusterAt_self p₃
      · intro h34
        apply hnot_all_same
        have hc34 : L₁.clusterAt p₃ = L₁.clusterAt p₄ :=
          (L₁.mem_clusterAt_iff_clusterAt_eq p₃ p₄).mp h34
        refine ⟨?_, h34⟩
        rw [← hc34, ← hc23]
        exact L₁.mem_clusterAt_self p₂
    · by_cases h42 : p₄ ∈ L₁.clusterAt p₂
      · have hc42 : L₁.clusterAt p₄ = L₁.clusterAt p₂ :=
          (L₁.mem_clusterAt_iff_clusterAt_eq p₄ p₂).mp h42
        refine ⟨p₂, p₄, p₃, hp₂nT, hp₄nT, hp₃nT, hp₂₄, hp₂_in, hp₄_in, hp₃_in, ?_, ?_⟩
        · intro h23
          exact hc23 ((L₁.mem_clusterAt_iff_clusterAt_eq p₂ p₃).mp h23)
        · intro h43
          exact hc23 (hc42.symm.trans ((L₁.mem_clusterAt_iff_clusterAt_eq p₄ p₃).mp h43))
      · by_cases h43 : p₄ ∈ L₁.clusterAt p₃
        · have hc43 : L₁.clusterAt p₄ = L₁.clusterAt p₃ :=
            (L₁.mem_clusterAt_iff_clusterAt_eq p₄ p₃).mp h43
          refine ⟨p₃, p₄, p₂, hp₃nT, hp₄nT, hp₂nT, hp₃₄, hp₃_in, hp₄_in, hp₂_in, ?_, ?_⟩
          · intro h32
            exact hc23 ((L₁.mem_clusterAt_iff_clusterAt_eq p₃ p₂).mp h32).symm
          · intro h42'
            exact hc23 (((L₁.mem_clusterAt_iff_clusterAt_eq p₄ p₂).mp h42').symm.trans hc43)
        · refine ⟨p₂, p₃, p₄, hp₂nT, hp₃nT, hp₄nT, hp₂₃, hp₂_in, hp₃_in, hp₄_in, ?_, ?_⟩
          · intro h24
            exact h42 ((L₁.mem_clusterAt_iff_clusterAt_eq p₄ p₂).mpr
              ((L₁.mem_clusterAt_iff_clusterAt_eq p₂ p₄).mp h24).symm)
          · intro h34
            exact h43 ((L₁.mem_clusterAt_iff_clusterAt_eq p₄ p₃).mpr
              ((L₁.mem_clusterAt_iff_clusterAt_eq p₃ p₄).mp h34).symm)
  rcases hsep_triple with
    ⟨q₂, q₃, q₄, hq₂nT, hq₃nT, hq₄nT, hq₂₃, hq₂_in, hq₃_in, hq₄_in, hq₂n4, hq₃n4⟩
  let T₂ := L₁.clusterAt q₄
  let T₁ := (Finset.univ \ T) \ T₂
  have hT2 : Disjoint T T₂ := by
    rcases L₁.clusterAt_eq_self_or_disjoint 0 q₄ with heq | hdisj
    · have hmem : q₄ ∈ T := by
        change q₄ ∈ L₁.clusterAt 0
        rw [heq]
        exact L₁.mem_clusterAt_self q₄
      exact absurd hmem hq₄nT
    · exact hdisj
  have hT1 : Disjoint T T₁ := by
    rw [Finset.disjoint_left]
    intro x hxT hx1
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx1).1).2 hxT
  have h12 : Disjoint T₁ T₂ := disjoint_sdiff_self_left
  have hcov : T ∪ T₁ ∪ T₂ = Finset.univ := by
    ext x
    by_cases hxT : x ∈ T <;> by_cases hxT2 : x ∈ T₂ <;> simp [T₁, hxT, hxT2]
  have hq₂T1 : q₂ ∈ T₁ := Finset.mem_sdiff.mpr
    ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ q₂, hq₂nT⟩, hq₂n4⟩
  have hq₃T1 : q₃ ∈ T₁ := Finset.mem_sdiff.mpr
    ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ q₃, hq₃nT⟩, hq₃n4⟩
  have hq₄T2 : q₄ ∈ T₂ := L₁.mem_clusterAt_self q₄
  have hsplit : ∀ G ∈ L₁.gates, G ⊆ T ∨ G ⊆ T₁ ∨ G ⊆ T₂ := fun G hG ↦ by
    rcases L₁.gate_subset_or_disjoint_clusterAt 0 hG with hGT | hdisjT
    · exact Or.inl hGT
    · rcases L₁.gate_subset_or_disjoint_clusterAt q₄ hG with hGT2 | hdisjT2
      · exact Or.inr (Or.inr hGT2)
      · exact Or.inr (Or.inl fun j hj ↦ Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, Finset.disjoint_left.mp hdisjT hj⟩,
            Finset.disjoint_left.mp hdisjT2 hj⟩)
  exact ⟨T, T₁, T₂, q₂, q₃, q₄, hT1, hT2, h12, hcov, h0T, hT_in_le1,
    hq₂T1, hq₃T1, hq₂₃, hq₂_in, hq₃_in, hq₄T2, hq₄_in, hsplit⟩

end ClaimAndPartition

/-! ### Section 3: Main Lower Bounds and Fanout Simulation Conjecture -/

section MainLowerBounds

/-- For $n \ge 2$, a depth-$2$ `CPhaseQACCircuit` cannot $|\alpha\rangle$-compute `parityBool`
whenever $\{T, T_1, T_2\}$ partitions `Finset.univ` with $0 \in T$, inputs $q_2 \in T_1$ and
$q_4 \in T_2$, all pruned layer-$1$ gates lying in $T$, $T_1$, or $T_2$, and initial state
$|0^{n+1}\rangle \otimes |\alpha\rangle$ separating across both $\{T, T_1 \cup T_2\}$ and
$\{T \cup T_1, T_2\}$. -/
theorem cPhase_depth_two_not_alphaComputes_of_tripartition {n m : ℕ} (hn : 2 ≤ n)
    (C : CPhaseQACCircuit 2 (1 + n + m)) (α : QuantumInformation.QubitSpace m)
    {T T₁ T₂ : Finset (Fin (1 + n + m))}
    (hT1 : Disjoint T T₁) (hT2 : Disjoint T T₂) (h12 : Disjoint T₁ T₂)
    (hcov : T ∪ T₁ ∪ T₂ = Finset.univ)
    (h0T : (0 : Fin (1 + n + m)) ∈ T)
    (hq₂_ex : ∃ q₂ ∈ T₁, 1 ≤ q₂.1 ∧ q₂.1 < 1 + n)
    (hq₄_ex : ∃ q₄ ∈ T₂, 1 ≤ q₄.1 ∧ q₄.1 < 1 + n)
    (hsplit : ∀ G ∈ (C.pruneUnitPhases.cPhaseLayers 0).gates, G ⊆ T ∨ G ⊆ T₁ ∨ G ⊆ T₂)
    (hsep1 : SeparatesAt T (T₁ ∪ T₂)
      (circuitInitState false (QuantumInformation.ket (fun _ ↦ false)) α))
    (hsep2 : SeparatesAt (T ∪ T₁) T₂
      (circuitInitState false (QuantumInformation.ket (fun _ ↦ false)) α)) :
    ¬ CPhaseAlphaComputes C parityBool α := by
  intro hC
  rcases hq₂_ex with ⟨q₂, hq₂T1, hq₂_in⟩
  rcases hq₄_ex with ⟨q₄, hq₄T2, hq₄_in⟩
  have hT_ne : T.Nonempty := ⟨0, h0T⟩
  have h1_ne : T₁.Nonempty := ⟨q₂, hq₂T1⟩
  have h2_ne : T₂.Nonempty := ⟨q₄, hq₄T2⟩
  have hαnorm := hC.1
  let C' := C.pruneUnitPhases
  have hC' : CPhaseAlphaComputes C' parityBool α := by
    refine ⟨hαnorm, fun x ↦ ?_⟩
    simpa [C', CPhaseQACCircuit.pruneUnitPhases_cPhaseQacEval] using hC.2 x
  let L₀₅ := C'.singleLayers 0
  let L₁ := C'.cPhaseLayers 0
  let L₁₅ := C'.singleLayers 1
  let L₂ := C'.cPhaseLayers 1
  let L₂₅ := C'.singleLayers 2
  obtain ⟨⟨S, hSL₂, h0S, _, hSη⟩, hnotPass⟩ :=
    cPhase_depth_two_target_gate_and_not_passThrough hn C' ⟨α, hC'⟩
  have hdisj0 : Disjoint ({0} : Finset (Fin (1 + n + m))) (Finset.univ.erase 0) :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase 0 Finset.univ)
  have hcov0 : ({0} : Finset (Fin (1 + n + m))) ∪ Finset.univ.erase 0 = Finset.univ :=
    Finset.insert_erase (Finset.mem_univ 0)
  have hT_12 : Disjoint T (T₁ ∪ T₂) := Finset.disjoint_union_right.mpr ⟨hT1, hT2⟩
  have hcovT_12 : T ∪ (T₁ ∪ T₂) = Finset.univ := by rw [← Finset.union_assoc, hcov]
  have hT1_2 : Disjoint (T ∪ T₁) T₂ := Finset.disjoint_union_left.mpr ⟨hT2, h12⟩
  have hTc_eq : Finset.univ \ T = T₁ ∪ T₂ := by
    ext j
    have hdisj := hT_12
    rcases Finset.mem_union.mp (hcovT_12 ▸ Finset.mem_univ j) with hjT | hj12
    · simp [hjT, Finset.disjoint_left.mp hdisj hjT]
    · simp [hj12, Finset.disjoint_right.mp hdisj hj12]
  have hTc_ne : (Finset.univ \ T).Nonempty := hTc_eq ▸ ⟨q₂, Finset.mem_union_left T₂ hq₂T1⟩
  have hsepT_of : ∀ {ψ : QuantumInformation.QubitSpace (1 + n + m)},
      SeparatesAt T (T₁ ∪ T₂) ψ → SeparatesAt T (Finset.univ \ T) ψ := fun hsep ↦ by
    rwa [hTc_eq]
  have hinit_norm : QuantumInformation.IsNormalizedState
      (circuitInitState false (QuantumInformation.ket (fun _ : Fin n ↦ false)) α) := by
    rw [QuantumInformation.isNormalizedState_iff, norm_circuitInitState,
      QuantumInformation.norm_ket, hαnorm.norm_eq_one, mul_one]
  obtain ⟨uT₀, u₁₀, u₂₀, huT₀, hu₁₀, hu₂₀, hinit_trip⟩ :=
    separatesAt_tripartition hT1 hT2 h12 hcov hinit_norm hsep1 hsep2
  let φ_mid : (Fin n → Bool) → QuantumInformation.QubitSpace (1 + n + m) := fun x ↦
    singleQubitLayerOp L₁₅ (L₁.op (singleQubitLayerOp L₀₅
      (circuitInitState false (QuantumInformation.ket x) α)))
  let uT : SubQubitSpace T :=
    subSingleQubitLayerOp (fun p : T ↦ L₁₅ p.1)
      (L₁.restrict T (subSingleQubitLayerOp (fun p : T ↦ L₀₅ p.1) uT₀))
  let u₁ : (Fin n → Bool) → SubQubitSpace T₁ := fun x ↦
    subSingleQubitLayerOp (fun p : T₁ ↦ L₁₅ p.1)
      (L₁.restrict T₁ (subSingleQubitLayerOp (fun p : T₁ ↦ L₀₅ p.1)
        (subSingleQubitLayerOp (fun p : T₁ ↦ flipLayer (liftInput x) p.1) u₁₀)))
  let u₂ : (Fin n → Bool) → SubQubitSpace T₂ := fun x ↦
    subSingleQubitLayerOp (fun p : T₂ ↦ L₁₅ p.1)
      (L₁.restrict T₂ (subSingleQubitLayerOp (fun p : T₂ ↦ L₀₅ p.1)
        (subSingleQubitLayerOp (fun p : T₂ ↦ flipLayer (liftInput x) p.1) u₂₀)))
  have huT_norm : ‖uT‖ = 1 := by
    simp [uT, norm_subSingleQubitLayerOp, norm_cPhaseLayer_restrict, huT₀.norm_eq_one]
  have hu₁_norm : ∀ x, ‖u₁ x‖ = 1 := fun x ↦ by
    simp [u₁, norm_subSingleQubitLayerOp, norm_cPhaseLayer_restrict, hu₁₀.norm_eq_one]
  have hu₂_norm : ∀ x, ‖u₂ x‖ = 1 := fun x ↦ by
    simp [u₂, norm_subSingleQubitLayerOp, norm_cPhaseLayer_restrict, hu₂₀.norm_eq_one]
  have hx_split : ∀ (x : Fin n → Bool)
      (_hxT : ∀ i : Fin n, (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∈ T → x i = false),
      φ_mid x = ketTensorUniv hT_12 hcovT_12 uT (ketTensorUnion h12 rfl (u₁ x) (u₂ x)) := by
    intro x hxT
    have hflip_T :
        subSingleQubitLayerOp (fun p : T ↦ flipLayer (liftInput x) p.1) uT₀ = uT₀ := by
      have hlayer_id : (fun p : T ↦ flipLayer (liftInput x) p.1) =
          fun _ ↦ SingleQubitGate.gateId := by
        ext ⟨p, hpT⟩ a b
        have hp_false : liftInput x p = false := by
          by_cases hpin : 1 ≤ p.1 ∧ p.1 < 1 + n
          · have hp_eq : (⟨1 + (p.1 - 1), by omega⟩ : Fin (1 + n + m)) = p :=
              Fin.ext (by dsimp; omega)
            have hx_val : x ⟨p.1 - 1, by omega⟩ = false := hxT ⟨p.1 - 1, by omega⟩ (hp_eq ▸ hpT)
            rw [liftInput, dite_eq_left hpin, hx_val]
          · exact dite_eq_right hpin
        simp [flipLayer, hp_false]
      have hid : ∀ F : Finset T,
          subSingleQubitLayerSubsetOp (fun _ : T ↦ SingleQubitGate.gateId) F = LinearMap.id := by
        intro F
        induction F using Finset.induction with
        | empty => simp
        | insert p F hp ih =>
            rw [subSingleQubitLayerSubsetOp_insert _ hp, subSingleQubitOp_gateId,
              LinearMap.id_comp, ih]
      rw [hlayer_id]
      exact DFunLike.congr_fun (hid Finset.univ) uT₀
    have hsplit_L1_12 : ∀ G ∈ L₁.gates, G ⊆ T₁ ∪ T₂ → G ⊆ T₁ ∨ G ⊆ T₂ := fun G hG h12sub ↦ by
      rcases hsplit G hG with hGT | hG1 | hG2
      · obtain ⟨j, hjG⟩ := L₁.nonempty G hG
        exact absurd (h12sub hjG) (Finset.disjoint_left.mp hT_12 (hGT hjG))
      · exact Or.inl hG1
      · exact Or.inr hG2
    have hsplit_L1_top : ∀ G ∈ L₁.gates, G ⊆ T ∨ G ⊆ T₁ ∪ T₂ := fun G hG ↦ by
      rcases hsplit G hG with hGT | hG1 | hG2
      · exact Or.inl hGT
      · exact Or.inr (hG1.trans Finset.subset_union_left)
      · exact Or.inr (hG2.trans Finset.subset_union_right)
    have hinit_x : circuitInitState false (QuantumInformation.ket x) α =
        ketTensorUniv hT_12 hcovT_12 uT₀ (ketTensorUnion h12 rfl
          (subSingleQubitLayerOp (fun p : T₁ ↦ flipLayer (liftInput x) p.1) u₁₀)
          (subSingleQubitLayerOp (fun p : T₂ ↦ flipLayer (liftInput x) p.1) u₂₀)) := by
      rw [← flipLayer_liftInput_circuitInitState x α, hinit_trip,
        singleQubitLayerOp_ketTensorUniv hT_12 hcovT_12 (flipLayer (liftInput x)),
        hflip_T, subSingleQubitLayerOp_ketTensorUnion h12 rfl]
    change singleQubitLayerOp L₁₅ (L₁.op (singleQubitLayerOp L₀₅
      (circuitInitState false (QuantumInformation.ket x) α))) = _
    rw [hinit_x, singleQubitLayerOp_ketTensorUniv hT_12 hcovT_12 L₀₅,
      subSingleQubitLayerOp_ketTensorUnion h12 rfl,
      L₁.op_ketTensorUniv_of_subset_or_subset hT_12 hcovT_12 hsplit_L1_top,
      cPhaseLayer_restrict_ketTensorUnion h12 L₁ hsplit_L1_12,
      singleQubitLayerOp_ketTensorUniv hT_12 hcovT_12 L₁₅,
      subSingleQubitLayerOp_ketTensorUnion h12 rfl]
  have hu₁_congr : ∀ {x x' : Fin n → Bool},
      (∀ i : Fin n, (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∈ T₁ → x i = x' i) →
      u₁ x = u₁ x' := fun {x x'} h ↦ by
    have hfl : (fun p : T₁ ↦ flipLayer (liftInput x) p.1) =
        fun p : T₁ ↦ flipLayer (liftInput x') p.1 := by
      ext ⟨p, hp⟩ a b
      by_cases hpin : 1 ≤ p.1 ∧ p.1 < 1 + n
      · have hp_eq : (⟨1 + (p.1 - 1), by omega⟩ : Fin (1 + n + m)) = p :=
          Fin.ext (by dsimp; omega)
        have hxi := h ⟨p.1 - 1, by omega⟩ (hp_eq ▸ hp)
        simp [flipLayer, liftInput, hpin, hxi]
      · simp [flipLayer, liftInput, hpin]
    dsimp [u₁]
    rw [hfl]
  have hu₂_congr : ∀ {x x' : Fin n → Bool},
      (∀ i : Fin n, (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∈ T₂ → x i = x' i) →
      u₂ x = u₂ x' := fun {x x'} h ↦ by
    have hfl : (fun p : T₂ ↦ flipLayer (liftInput x) p.1) =
        fun p : T₂ ↦ flipLayer (liftInput x') p.1 := by
      ext ⟨p, hp⟩ a b
      by_cases hpin : 1 ≤ p.1 ∧ p.1 < 1 + n
      · have hp_eq : (⟨1 + (p.1 - 1), by omega⟩ : Fin (1 + n + m)) = p :=
          Fin.ext (by dsimp; omega)
        have hxi := h ⟨p.1 - 1, by omega⟩ (hp_eq ▸ hp)
        simp [flipLayer, liftInput, hpin, hxi]
      · simp [flipLayer, liftInput, hpin]
    dsimp [u₂]
    rw [hfl]
  have h0_eraseS : ∀ G ∈ (L₂.erase S).gates, (0 : Fin (1 + n + m)) ∉ G := fun G hG h0G ↦ by
    rw [CPhaseLayer.mem_erase_gates] at hG
    exact Finset.disjoint_left.mp (L₂.disjoint hG.2 hSL₂ hG.1) h0G h0S
  let η := L₂.phase S
  let valDis : ℝ :=
    ‖subTargetZeroProj h0T (subSingleQubitOp ⟨0, h0T⟩ (L₂₅ 0) uT)‖
  let valSimp : ℝ :=
    ‖subTargetZeroProj h0T
      (subSingleQubitOp ⟨0, h0T⟩ (L₂₅ 0) (subCPhaseGate η ((S ∩ T).subtype (· ∈ T)) uT))‖
  have htarget_norm : ∀ x : Fin n → Bool,
      ‖targetZeroProj (singleQubitLayerOp L₂₅ (L₂.op (φ_mid x)))‖ =
        if parityBool x = false then 1 else 0 := fun x ↦ by
    obtain ⟨out, hout⟩ := hC'.2 x
    replace hout : singleQubitLayerOp L₂₅ (L₂.op (φ_mid x)) =
        ketTensorUniv hdisj0 hcov0 (subKet {0} (fun _ ↦ parityBool x)) out := by
      rw [← hout, C'.cPhaseQacEval_two]
      rfl
    have hnorm : ‖out‖ = 1 := by
      have hn0 := congrArg norm hout
      rw [show singleQubitLayerOp L₂₅ (L₂.op (φ_mid x)) =
          C'.cPhaseQacEval (circuitInitState false (QuantumInformation.ket x) α) by
        rw [C'.cPhaseQacEval_two]; rfl, C'.norm_cPhaseQacEval, norm_circuitInitState,
        QuantumInformation.norm_ket, hαnorm.norm_eq_one, mul_one, norm_ketTensorUniv, norm_subKet,
        one_mul] at hn0
      exact hn0.symm
    rw [hout, norm_targetZeroProj_subKet_zero, hnorm]
  have hval_of_disappears : ∀ x : Fin n → Bool,
      (∀ i : Fin n, (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∈ T → x i = false) →
      CPhaseDisappearsOn η S (φ_mid x) →
      ‖targetZeroProj (singleQubitLayerOp L₂₅ (L₂.op (φ_mid x)))‖ = valDis :=
    fun x hxT hdis ↦ by
      let vx : SubQubitSpace (T₁ ∪ T₂) := ketTensorUnion h12 rfl (u₁ x) (u₂ x)
      have hvx_norm : ‖vx‖ = 1 := by
        simp [vx, norm_ketTensorUnion, hu₁_norm x, hu₂_norm x]
      rw [L₂.op_eq_erase_comp hSL₂, LinearMap.comp_apply, show L₂.phase S = η from rfl, hdis,
        norm_targetZeroProj_singleQubitLayerOp L₂₅,
        ← LinearMap.comp_apply (singleQubitOp 0 (L₂₅ 0)) (L₂.erase S).op,
        cPhaseLayer_op_comm_singleQubitOp_of_notMem (L₂.erase S) h0_eraseS (L₂₅ 0),
        LinearMap.comp_apply, norm_targetZeroProj_cPhaseLayer_op, hx_split x hxT,
        singleQubitOp_ketTensorUniv_left hT_12 hcovT_12 ⟨0, h0T⟩,
        norm_targetZeroProj_ketTensorUniv_left hT_12 hcovT_12 h0T]
      change ‖subTargetZeroProj h0T (subSingleQubitOp ⟨0, h0T⟩ (L₂₅ 0) uT)‖ * ‖vx‖ = valDis
      rw [hvx_norm, mul_one]
  have hval_of_simpT : ∀ x : Fin n → Bool,
      (∀ i : Fin n, (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∈ T → x i = false) →
      cPhaseGate η S (φ_mid x) = cPhaseGate η (S ∩ T) (φ_mid x) →
      ‖targetZeroProj (singleQubitLayerOp L₂₅ (L₂.op (φ_mid x)))‖ = valSimp :=
    fun x hxT hsimp ↦ by
      let vx : SubQubitSpace (T₁ ∪ T₂) := ketTensorUnion h12 rfl (u₁ x) (u₂ x)
      have hvx_norm : ‖vx‖ = 1 := by
        simp [vx, norm_ketTensorUnion, hu₁_norm x, hu₂_norm x]
      rw [L₂.op_eq_erase_comp hSL₂, LinearMap.comp_apply, show L₂.phase S = η from rfl, hsimp,
        norm_targetZeroProj_singleQubitLayerOp L₂₅,
        ← LinearMap.comp_apply (singleQubitOp 0 (L₂₅ 0)) (L₂.erase S).op,
        cPhaseLayer_op_comm_singleQubitOp_of_notMem (L₂.erase S) h0_eraseS (L₂₅ 0),
        LinearMap.comp_apply, norm_targetZeroProj_cPhaseLayer_op, hx_split x hxT,
        cPhaseGate_ketTensorUniv_left hT_12 hcovT_12 η Finset.inter_subset_right,
        singleQubitOp_ketTensorUniv_left hT_12 hcovT_12 ⟨0, h0T⟩,
        norm_targetZeroProj_ketTensorUniv_left hT_12 hcovT_12 h0T]
      change ‖subTargetZeroProj h0T
        (subSingleQubitOp ⟨0, h0T⟩ (L₂₅ 0) (subCPhaseGate η ((S ∩ T).subtype (· ∈ T)) uT))‖ *
        ‖vx‖ = valSimp
      rw [hvx_norm, mul_one]
  let iq₂ : Fin n := ⟨q₂.1 - 1, by omega⟩
  have hq₂_eq : (⟨1 + iq₂.1, by omega⟩ : Fin (1 + n + m)) = q₂ := Fin.ext (by dsimp [iq₂]; omega)
  let x_even : Fin n → Bool := fun _ ↦ false
  let x_odd : Fin n → Bool := QuantumInformation.bitFlip iq₂ x_even
  have hx_even_T : ∀ i : Fin n, (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∈ T → x_even i = false :=
    fun _ _ ↦ rfl
  have hx_odd_T : ∀ i : Fin n, (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∈ T → x_odd i = false :=
    fun i hiT ↦ by
      have hne : i ≠ iq₂ := fun h ↦ by
        subst h
        exact Finset.disjoint_left.mp hT1 hiT (by rw [hq₂_eq]; exact hq₂T1)
      exact QuantumInformation.bitFlip_ne x_even hne
  have hclaim : ∀ x : Fin n → Bool,
      (∀ i : Fin n, (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∈ T → x i = false) →
      CPhaseDisappearsOn η S (φ_mid x) ∨
        cPhaseGate η S (φ_mid x) = cPhaseGate η (S ∩ T) (φ_mid x) := fun x hxT ↦ by
    obtain ⟨out, hout⟩ := hC'.2 x
    replace hout : singleQubitLayerOp L₂₅ (L₂.op (φ_mid x)) =
        ketTensorUniv hdisj0 hcov0 (subKet {0} (fun _ ↦ parityBool x)) out := by
      rw [← hout, C'.cPhaseQacEval_two]
      rfl
    have hsep_x : SeparatesAt T (Finset.univ \ T) (φ_mid x) :=
      hsepT_of ⟨hT_ne, ⟨q₂, Finset.mem_union_left T₂ hq₂T1⟩, hT_12, hcovT_12, _, _, hx_split x hxT⟩
    exact cPhase_depth_two_claim_simplify_to_T L₂ L₂₅ hnotPass hSL₂ h0S hSη hTc_ne h0T
      hsep_x hout
  have hex_x₀ : ∃ x₀ : Fin n → Bool,
      (∀ i : Fin n, (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∈ T → x₀ i = false) ∧
      CPhaseDisappearsOn η S (φ_mid x₀) := by
    by_cases he : CPhaseDisappearsOn η S (φ_mid x_even)
    · exact ⟨x_even, hx_even_T, he⟩
    · by_cases ho : CPhaseDisappearsOn η S (φ_mid x_odd)
      · exact ⟨x_odd, hx_odd_T, ho⟩
      · have hs_e := (hclaim x_even hx_even_T).resolve_left he
        have hs_o := (hclaim x_odd hx_odd_T).resolve_left ho
        have hne := hval_of_simpT x_even hx_even_T hs_e
        have hno := hval_of_simpT x_odd hx_odd_T hs_o
        rw [htarget_norm x_even, show parityBool x_even = false from bitParity_zeros n] at hne
        rw [htarget_norm x_odd,
          show parityBool x_odd = true from
            (bitParity_bitFlip iq₂ x_even).trans (by simp [x_even])] at hno
        simp only [↓reduceIte, Bool.true_eq_false] at hne hno
        linarith [hne, hno]
  obtain ⟨x₀, hx₀T, hx₀_dis⟩ := hex_x₀
  have hx₀_assoc : φ_mid x₀ =
      ketTensorUniv hT1_2 hcov (ketTensorUnion hT1 rfl uT (u₁ x₀)) (u₂ x₀) := by
    rw [hx_split x₀ hx₀T]
    exact ketTensorUniv_tripartition_assoc hT1 hT2 h12 hcov uT (u₁ x₀) (u₂ x₀)
  have hx₀_dis_prod : CPhaseDisappearsOn η S
      (ketTensorUniv hT1_2 hcov (ketTensorUnion hT1 rfl uT (u₁ x₀)) (u₂ x₀)) := by
    rwa [← hx₀_assoc]
  have hval_x₀ := hval_of_disappears x₀ hx₀T hx₀_dis
  have hcontra_flip : ∀ (x' : Fin n → Bool),
      (∀ i : Fin n, (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∈ T → x' i = false) →
      parityBool x' = !(parityBool x₀) →
      CPhaseDisappearsOn η S (φ_mid x') → False := fun x' hx'T hpar' hdis' ↦ by
    have hval_x' := hval_of_disappears x' hx'T hdis'
    rw [htarget_norm x₀] at hval_x₀
    rw [htarget_norm x', hpar'] at hval_x'
    cases hb : parityBool x₀ <;> simp only [hb, Bool.not_false, Bool.not_true, ↓reduceIte,
      Bool.true_eq_false] at hval_x₀ hval_x' <;> linarith [hval_x₀, hval_x']
  rcases cPhaseGate_no_zero_divisors hT1_2 hcov S (ketTensorUnion hT1 rfl uT (u₁ x₀)) (u₂ x₀)
      hx₀_dis_prod with hfor2 | hforT1
  · let iq₄ : Fin n := ⟨q₄.1 - 1, by omega⟩
    have hq₄_eq : (⟨1 + iq₄.1, by omega⟩ : Fin (1 + n + m)) = q₄ := Fin.ext (by dsimp [iq₄]; omega)
    let x' := QuantumInformation.bitFlip iq₄ x₀
    have hx'T : ∀ i : Fin n, (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∈ T → x' i = false :=
      fun i hiT ↦ by
        have hne : i ≠ iq₄ := fun h ↦ by
          subst h
          exact Finset.disjoint_left.mp hT2 hiT (by rw [hq₄_eq]; exact hq₄T2)
        change QuantumInformation.bitFlip iq₄ x₀ i = false
        rw [QuantumInformation.bitFlip_ne x₀ hne]
        exact hx₀T i hiT
    have hu₁_eq : u₁ x' = u₁ x₀ := hu₁_congr fun i hi1 ↦ by
      have hne : i ≠ iq₄ := fun h ↦ by
        subst h
        exact Finset.disjoint_left.mp h12 hi1 (by rw [hq₄_eq]; exact hq₄T2)
      exact QuantumInformation.bitFlip_ne x₀ hne
    have hdis' : CPhaseDisappearsOn η S (φ_mid x') := by
      rw [hx_split x' hx'T, ketTensorUniv_tripartition_assoc hT1 hT2 h12 hcov, hu₁_eq]
      exact hfor2 (u₂ x')
    exact hcontra_flip x' hx'T (bitParity_bitFlip iq₄ x₀) hdis'
  · let x' := QuantumInformation.bitFlip iq₂ x₀
    have hx'T : ∀ i : Fin n, (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∈ T → x' i = false :=
      fun i hiT ↦ by
        have hne : i ≠ iq₂ := fun h ↦ by
          subst h
          exact Finset.disjoint_left.mp hT1 hiT (by rw [hq₂_eq]; exact hq₂T1)
        change QuantumInformation.bitFlip iq₂ x₀ i = false
        rw [QuantumInformation.bitFlip_ne x₀ hne]
        exact hx₀T i hiT
    have hu₂_eq : u₂ x' = u₂ x₀ := hu₂_congr fun i hi2 ↦ by
      have hne : i ≠ iq₂ := fun h ↦ by
        subst h
        exact Finset.disjoint_right.mp h12 hi2 (by rw [hq₂_eq]; exact hq₂T1)
      exact QuantumInformation.bitFlip_ne x₀ hne
    have hdis' : CPhaseDisappearsOn η S (φ_mid x') := by
      rw [hx_split x' hx'T, ketTensorUniv_tripartition_assoc hT1 hT2 h12 hcov, hu₂_eq]
      exact hforT1 (ketTensorUnion hT1 rfl uT (u₁ x'))
    exact hcontra_flip x' hx'T (bitParity_bitFlip iq₂ x₀) hdis'

/-- For $n \ge 2$, a depth-$2$ `QACCircuit` cannot $|\alpha\rangle$-compute `parityBool` whenever
$\{T, T_1, T_2\}$ partitions `Finset.univ` with $0 \in T$, inputs $q_2 \in T_1$ and $q_4 \in T_2$,
all layer-$1$ $\mathrm{CZ}$-gates lying in $T$, $T_1$, or $T_2$, and
$|0^{n+1}\rangle \otimes |\alpha\rangle$ separating across $\{T, T_1 \cup T_2\}$ and
$\{T \cup T_1, T_2\}$. -/
theorem qac_depth_two_not_alphaComputes_of_tripartition {n m : ℕ} (hn : 2 ≤ n)
    (C : QACCircuit 2 (1 + n + m)) (α : QuantumInformation.QubitSpace m)
    {T T₁ T₂ : Finset (Fin (1 + n + m))}
    (hT1 : Disjoint T T₁) (hT2 : Disjoint T T₂) (h12 : Disjoint T₁ T₂)
    (hcov : T ∪ T₁ ∪ T₂ = Finset.univ)
    (h0T : (0 : Fin (1 + n + m)) ∈ T)
    (hq₂_ex : ∃ q₂ ∈ T₁, 1 ≤ q₂.1 ∧ q₂.1 < 1 + n)
    (hq₄_ex : ∃ q₄ ∈ T₂, 1 ≤ q₄.1 ∧ q₄.1 < 1 + n)
    (hsplit : ∀ G ∈ (C.czLayers 0).gates, G ⊆ T ∨ G ⊆ T₁ ∨ G ⊆ T₂)
    (hsep1 : SeparatesAt T (T₁ ∪ T₂)
      (circuitInitState false (QuantumInformation.ket (fun _ ↦ false)) α))
    (hsep2 : SeparatesAt (T ∪ T₁) T₂
      (circuitInitState false (QuantumInformation.ket (fun _ ↦ false)) α)) :
    ¬ AlphaComputes C parityBool α := by
  have hsplit' : ∀ G ∈ (C.toCPhaseQACCircuit.pruneUnitPhases.cPhaseLayers 0).gates,
      G ⊆ T ∨ G ⊆ T₁ ∨ G ⊆ T₂ := fun G hG ↦ by
    rw [CPhaseQACCircuit.pruneUnitPhases_cPhaseLayers, CPhaseLayer.mem_pruneUnitPhases_gates] at hG
    exact hsplit G hG.1
  exact cPhase_depth_two_not_alphaComputes_of_tripartition hn C.toCPhaseQACCircuit α
    hT1 hT2 h12 hcov h0T hq₂_ex hq₄_ex hsplit' hsep1 hsep2

/-- For $n \ge 4$, no depth-$2$ `CPhaseQACCircuit` (with arbitrary controlled-phase gates $G_\eta$)
computes `parityBool` (even uncleanly, with any number of $|0\rangle$-initialized ancillas). -/
theorem cPhase_depth_two_not_computes_parity {n m : ℕ} (hn : 4 ≤ n)
    (C : CPhaseQACCircuit 2 (1 + n + m)) :
    ¬ CPhaseComputes C parityBool := by
  intro hC
  have hweak : CPhaseWeaklyComputes C parityBool :=
    ⟨QuantumInformation.ket (fun _ : Fin m ↦ false), hC⟩
  obtain ⟨T, T₁, T₂, q₂, q₃, q₄, hT1, hT2, h12, hcov, h0T, _,
      hq₂T1, _, _, hq₂_in, _, hq₄T2, hq₄_in, hsplit⟩ :=
    exists_layer_one_tripartition_of_weaklyComputes hn C hweak
  have hT_ne : T.Nonempty := ⟨0, h0T⟩
  have h12_ne : (T₁ ∪ T₂).Nonempty := ⟨q₂, Finset.mem_union_left T₂ hq₂T1⟩
  have hT1_ne : (T ∪ T₁).Nonempty := ⟨0, Finset.mem_union_left T₁ h0T⟩
  have h2_ne : T₂.Nonempty := ⟨q₄, hq₄T2⟩
  have hT_12 : Disjoint T (T₁ ∪ T₂) := Finset.disjoint_union_right.mpr ⟨hT1, hT2⟩
  have hcovT_12 : T ∪ (T₁ ∪ T₂) = Finset.univ := by rw [← Finset.union_assoc, hcov]
  have hT1_2 : Disjoint (T ∪ T₁) T₂ := Finset.disjoint_union_left.mpr ⟨hT2, h12⟩
  let z0 : Fin (1 + n + m) → Bool := Fin.append (Fin.append (fun _ : Fin 1 ↦ false)
    (fun _ : Fin n ↦ false)) (fun _ : Fin m ↦ false)
  have hinit_ket :
      circuitInitState false (QuantumInformation.ket (fun _ : Fin n ↦ false))
        (QuantumInformation.ket (fun _ : Fin m ↦ false)) = QuantumInformation.ket z0 :=
    circuitInitState_ket false (fun _ ↦ false) (fun _ ↦ false)
  have hsep1 : SeparatesAt T (T₁ ∪ T₂)
      (circuitInitState false (QuantumInformation.ket (fun _ : Fin n ↦ false))
        (QuantumInformation.ket (fun _ : Fin m ↦ false))) :=
    hinit_ket ▸ ket_separatesAt hT_ne h12_ne hT_12 hcovT_12 z0
  have hsep2 : SeparatesAt (T ∪ T₁) T₂
      (circuitInitState false (QuantumInformation.ket (fun _ : Fin n ↦ false))
        (QuantumInformation.ket (fun _ : Fin m ↦ false))) :=
    hinit_ket ▸ ket_separatesAt hT1_ne h2_ne hT1_2 hcov z0
  exact cPhase_depth_two_not_alphaComputes_of_tripartition (by omega) C
    (QuantumInformation.ket (fun _ : Fin m ↦ false)) hT1 hT2 h12 hcov h0T
    ⟨q₂, hq₂T1, hq₂_in⟩ ⟨q₄, hq₄T2, hq₄_in⟩ hsplit hsep1 hsep2 hC

/-- For $n \ge 4$ ($n > 3$), no depth-$2$ `QACCircuit` computes `parityBool` (even uncleanly,
regardless of the number of ancilla qubits). -/
theorem qac_depth_two_not_computes_parity {n m : ℕ} (hn : 4 ≤ n)
    (C : QACCircuit 2 (1 + n + m)) :
    ¬ Computes C parityBool :=
  cPhase_depth_two_not_computes_parity hn C.toCPhaseQACCircuit

/-- For $n \ge 4$, no depth-$2$ `QACCircuit` cleanly simulates the $n$-input parity gate
$\oplus_n$. -/
theorem qac_depth_two_not_cleanlySimulates_parityGate {n m : ℕ} (hn : 4 ≤ n)
    (C : QACCircuit 2 ((n + 1) + m)) :
    ¬ CleanlySimulates C (parityGate n) := by
  intro hC
  obtain ⟨C', hC'⟩ := cleanlySimulates_parityGate_implies_computes hC
  exact qac_depth_two_not_computes_parity hn C' hC'

/-- For $k \ge 4$, no depth-$2$ `QACCircuit` cleanly simulates the $k$-target fanout gate
$F_k$. -/
theorem qac_depth_two_not_cleanlySimulates_fanoutGate {k m : ℕ} (hk : 4 ≤ k)
    (C : QACCircuit 2 ((k + 1) + m)) :
    ¬ CleanlySimulates C (fanoutGate k) := by
  intro hC
  obtain ⟨C', hC'⟩ := (cleanlySimulates_fanoutGate_iff_parityGate (d := 2) (k := k) (m := m)).mp
    ⟨C, hC⟩
  exact qac_depth_two_not_cleanlySimulates_parityGate hk C' hC'

/-- Constant-depth polynomial-ancilla $\mathrm{QAC}$-circuit families (with $m \le c (k + 1)^e$
ancilla qubits) cannot cleanly simulate the $k$-target quantum fanout gate family
$\{F_k\}_{k \ge 0}$. -/
def QACCannotSimulateFanoutConjecture : Prop :=
  ∀ d : ℕ, ¬ ∃ c e : ℕ, ∀ k : ℕ, ∃ (m : ℕ) (C : QACCircuit d ((k + 1) + m)),
    m ≤ c * (k + 1) ^ e ∧ CleanlySimulates C (fanoutGate k)

/-- Definitional unfolding of `QACCannotSimulateFanoutConjecture`. -/
lemma qacCannotSimulateFanoutConjecture_iff :
    QACCannotSimulateFanoutConjecture ↔
      ∀ d : ℕ, ¬ ∃ c e : ℕ, ∀ k : ℕ, ∃ (m : ℕ) (C : QACCircuit d ((k + 1) + m)),
        m ≤ c * (k + 1) ^ e ∧ CleanlySimulates C (fanoutGate k) :=
  Iff.rfl

/-- Unbounded-ancilla variant of the fanout simulation conjecture: constant-depth
$\mathrm{QAC}$-circuits with arbitrary ancilla count $m \in \mathbb{N}$ cannot cleanly simulate the
quantum fanout gate family $\{F_k\}_{k \ge 0}$. -/
def QACArbitraryAncillaCannotSimulateFanoutConjecture : Prop :=
  ∀ d : ℕ, ¬ ∀ k : ℕ, ∃ (m : ℕ) (C : QACCircuit d ((k + 1) + m)),
    CleanlySimulates C (fanoutGate k)

/-- Definitional unfolding of `QACArbitraryAncillaCannotSimulateFanoutConjecture`. -/
lemma qacArbitraryAncillaCannotSimulateFanoutConjecture_iff :
    QACArbitraryAncillaCannotSimulateFanoutConjecture ↔
      ∀ d : ℕ, ¬ ∀ k : ℕ, ∃ (m : ℕ) (C : QACCircuit d ((k + 1) + m)),
        CleanlySimulates C (fanoutGate k) :=
  Iff.rfl

/-- The arbitrary-ancilla fanout separation implies the polynomial-ancilla conjecture
`QACCannotSimulateFanoutConjecture`. -/
theorem qacArbitraryAncilla_implies_polyAncilla :
    QACArbitraryAncillaCannotSimulateFanoutConjecture → QACCannotSimulateFanoutConjecture := by
  intro h d ⟨c, e, hfam⟩
  exact h d fun k ↦ let ⟨m, C, _, hC⟩ := hfam k; ⟨m, C, hC⟩

/-- Depth-$2$ case of `QACArbitraryAncillaCannotSimulateFanoutConjecture`: no family of depth-$2$
`QACCircuit`s (with arbitrary ancillas) cleanly simulates `fanoutGate k` for all $k$. -/
theorem qac_depth_two_cannot_simulate_fanout_family :
    ¬ ∀ k : ℕ, ∃ (m : ℕ) (C : QACCircuit 2 ((k + 1) + m)), CleanlySimulates C (fanoutGate k) := by
  intro h
  obtain ⟨m, C, hC⟩ := h 4
  exact qac_depth_two_not_cleanlySimulates_fanoutGate (by omega) C hC

/-- Depth-$2$ case of `QACCannotSimulateFanoutConjecture`: no polynomial-ancilla family of
depth-$2$ `QACCircuit`s cleanly simulates `fanoutGate k` for all $k$. -/
theorem qac_depth_two_cannot_simulate_fanout_poly_family :
    ¬ ∃ c e : ℕ, ∀ k : ℕ, ∃ (m : ℕ) (C : QACCircuit 2 ((k + 1) + m)),
      m ≤ c * (k + 1) ^ e ∧ CleanlySimulates C (fanoutGate k) := by
  rintro ⟨c, e, h⟩
  exact qac_depth_two_cannot_simulate_fanout_family fun k ↦ let ⟨m, C, _, hC⟩ := h k; ⟨m, C, hC⟩

/-- **Section 6.1 Depth-3 Impossible Topology (General Separable Output)**: for any $6$-qubit
depth-$3$ $\mathrm{QAC}$-circuit whose layer-1 gates lie inside $\{0, 1, 2\}$ or $\{3, 4, 5\}$,
whose layer-2 gate set is $\{\{1, 2, 3\}\}$, and whose layer-3 gates lie inside $\{0, 1\}$ or
$\{2, 3, 4, 5\}$, if the final state on computational basis input `ket x` separates across
$\{\{0, 1\}, \{2, 3, 4, 5\}\}$, then the middle gate `czGate {1, 2, 3}` must simplify on the
post-layer-1.5 state. -/
theorem qac_depth_three_six_qubit_separates_middle_gate_simplifies
    (C : QACCircuit 3 6)
    (h1 : ∀ G ∈ (C.czLayers 0).gates, G ⊆ ({0, 1, 2} : Finset (Fin 6)) ∨ G ⊆ {3, 4, 5})
    (h2 : (C.czLayers 1).gates = {({1, 2, 3} : Finset (Fin 6))})
    (h3 : ∀ G ∈ (C.czLayers 2).gates, G ⊆ ({0, 1} : Finset (Fin 6)) ∨ G ⊆ {2, 3, 4, 5})
    (x : Fin 6 → Bool)
    (hsep : SeparatesAt ({0, 1} : Finset (Fin 6)) {2, 3, 4, 5}
      (C.qacEval (QuantumInformation.ket x))) :
    CZSimplifiesOn ({1, 2, 3} : Finset (Fin 6))
      (singleQubitLayerOp (C.singleLayers 1)
        ((C.czLayers 0).op
          (singleQubitLayerOp (C.singleLayers 0) (QuantumInformation.ket x)))) := by
  let A₁ : Finset (Fin 6) := {0, 1, 2}
  let B₁ : Finset (Fin 6) := {3, 4, 5}
  let S : Finset (Fin 6) := {1, 2, 3}
  let A₃ : Finset (Fin 6) := {0, 1}
  let B₃ : Finset (Fin 6) := {2, 3, 4, 5}
  let ψ₁ : QuantumInformation.QubitSpace 6 :=
    singleQubitLayerOp (C.singleLayers 1)
      ((C.czLayers 0).op (singleQubitLayerOp (C.singleLayers 0) (QuantumInformation.ket x)))
  have hsep_ket : SeparatesAt A₁ B₁ (QuantumInformation.ket x) :=
    ket_separatesAt (by decide) (by decide) (by decide) (by decide) x
  have hsep1 : SeparatesAt A₁ B₁ ψ₁ :=
    separatesAt_singleQubitLayerOp (C.singleLayers 1)
      (separatesAt_czLayer_of_subset_or_subset (C.czLayers 0) h1
        (separatesAt_singleQubitLayerOp (C.singleLayers 0) hsep_ket))
  have hnotEnt1 : ¬ IsSEntangled S ψ₁ := by
    rw [isSEntangled_def]
    exact fun h ↦ h ⟨A₁, B₁, hsep1, by decide, by decide⟩
  have hLmid : C.czLayers 1 =
      ({ gates := {S}, disjoint := by simp, nonempty := by decide } : CZLayer 6) := by
    ext G
    rw [h2]
  have hmid_op : (C.czLayers 1).op = czGate S := by
    rw [hLmid]
    exact CZLayer.op_singleton S _ _
  have heval_eq : C.qacEval (QuantumInformation.ket x) =
      singleQubitLayerOp (C.singleLayers 3)
        ((C.czLayers 2).op (singleQubitLayerOp (C.singleLayers 2) (czGate S ψ₁))) := by
    rw [QACCircuit.qacEval_succ, QACCircuit.qacEval_two]
    change (singleQubitLayerOp (C.singleLayers 3) ∘ₗ (C.czLayers 2).op ∘ₗ
        singleQubitLayerOp (C.singleLayers 2) ∘ₗ (C.czLayers 1).op ∘ₗ
        singleQubitLayerOp (C.singleLayers 1) ∘ₗ (C.czLayers 0).op ∘ₗ
        singleQubitLayerOp (C.singleLayers 0)) (QuantumInformation.ket x) = _
    simp only [LinearMap.comp_apply, hmid_op, ψ₁]
  rw [heval_eq] at hsep
  have hsep_after3 : SeparatesAt A₃ B₃
      ((C.czLayers 2).op (singleQubitLayerOp (C.singleLayers 2) (czGate S ψ₁))) :=
    separatesAt_singleQubitLayerOp_symm (C.singleLayers 3) hsep
  have hsep_before3 :
      SeparatesAt A₃ B₃ (singleQubitLayerOp (C.singleLayers 2) (czGate S ψ₁)) := by
    have hadj := separatesAt_cPhaseLayer_of_subset_or_subset (C.czLayers 2).toCPhaseLayer.adjoint
      h3 hsep_after3
    have hid : (C.czLayers 2).toCPhaseLayer.adjoint.op
        ((C.czLayers 2).toCPhaseLayer.op
          (singleQubitLayerOp (C.singleLayers 2) (czGate S ψ₁))) =
        singleQubitLayerOp (C.singleLayers 2) (czGate S ψ₁) := by
      rw [← LinearMap.comp_apply, CPhaseLayer.adjoint_op_comp, LinearMap.id_apply]
    change SeparatesAt A₃ B₃
      ((C.czLayers 2).toCPhaseLayer.adjoint.op
        ((C.czLayers 2).toCPhaseLayer.op
          (singleQubitLayerOp (C.singleLayers 2) (czGate S ψ₁)))) at hadj
    rwa [hid] at hadj
  have hsep2 : SeparatesAt A₃ B₃ (czGate S ψ₁) :=
    separatesAt_singleQubitLayerOp_symm (C.singleLayers 2) hsep_before3
  have hnotEnt2 : ¬ IsSEntangled S (czGate S ψ₁) := by
    rw [isSEntangled_def]
    exact fun h ↦ h ⟨A₃, B₃, hsep2, by decide, by decide⟩
  rcases czGate_entanglement S ψ₁ with hent1 | hent2 | hsimp
  · exact absurd hent1 hnotEnt1
  · exact absurd hent2 hnotEnt2
  · exact hsimp

/-- **Section 6.1 Depth-3 Impossible Topology (Clean Classical Simulation)**: a $6$-qubit depth-$3$
$\mathrm{QAC}$-circuit with layer-1 gates $\{\{0, 1, 2\}, \{3, 4, 5\}\}$, layer-2 gate
$\{\{1, 2, 3\}\}$, and layer-3 gates $\{\{0, 1\}, \{2, 3, 4\}\}$ cannot cleanly simulate any
classical function `G` (mapping computational basis kets to computational basis kets) unless the
middle gate `{1, 2, 3}` simplifies on the post-layer-1.5 state for every classical input `x`. -/
theorem qac_depth_three_six_qubit_cleanlySimulates_middle_gate_simplifies
    (C : QACCircuit 3 (6 + 0))
    (G : QuantumInformation.QubitSpace 6 →ₗ[ℂ] QuantumInformation.QubitSpace 6)
    (h1 : (C.czLayers 0).gates = {({0, 1, 2} : Finset (Fin 6)), {3, 4, 5}})
    (h2 : (C.czLayers 1).gates = {({1, 2, 3} : Finset (Fin 6))})
    (h3 : (C.czLayers 2).gates = {({0, 1} : Finset (Fin 6)), {2, 3, 4}})
    (hG : ∀ x : Fin 6 → Bool, ∃ y : Fin 6 → Bool,
      G (QuantumInformation.ket x) = QuantumInformation.ket y)
    (hsim : CleanlySimulates C G) :
    ∀ x : Fin 6 → Bool,
      CZSimplifiesOn ({1, 2, 3} : Finset (Fin 6))
        (singleQubitLayerOp (C.singleLayers 1)
          ((C.czLayers 0).op
            (singleQubitLayerOp (C.singleLayers 0) (QuantumInformation.ket x)))) := by
  intro x
  have h1' : ∀ G' ∈ (C.czLayers 0).gates,
      G' ⊆ ({0, 1, 2} : Finset (Fin 6)) ∨ G' ⊆ {3, 4, 5} := by
    intro G' hG'
    rw [h1, Finset.mem_insert, Finset.mem_singleton] at hG'
    rcases hG' with rfl | rfl <;> simp
  have h3' : ∀ G' ∈ (C.czLayers 2).gates,
      G' ⊆ ({0, 1} : Finset (Fin 6)) ∨ G' ⊆ {2, 3, 4, 5} := by
    intro G' hG'
    rw [h3, Finset.mem_insert, Finset.mem_singleton] at hG'
    rcases hG' with rfl | rfl
    · exact Or.inl Finset.Subset.rfl
    · exact Or.inr (by decide)
  obtain ⟨y, hy⟩ := hG x
  have happ : Fin.append x (fun _ : Fin 0 ↦ false) = x :=
    funext fun i ↦ Fin.addCases (fun j ↦ Fin.append_left x _ j) (fun j ↦ Fin.elim0 j) i
  have hanc : appendAncillaZeros (m := 0) (QuantumInformation.ket y) =
      QuantumInformation.ket y := by
    ext z
    simp
  have hCeval : C.qacEval (QuantumInformation.ket x) = QuantumInformation.ket y := by
    have hsimx := hsim x
    rw [happ, hy, hanc] at hsimx
    exact hsimx
  have hsep : SeparatesAt ({0, 1} : Finset (Fin 6)) {2, 3, 4, 5}
      (C.qacEval (QuantumInformation.ket x)) := by
    rw [hCeval]
    exact ket_separatesAt (by decide) (by decide) (by decide) (by decide) y
  exact qac_depth_three_six_qubit_separates_middle_gate_simplifies C h1' h2 h3' x hsep

/-- **Section 6.1 Depth-3 Impossible Topology (Parity)**: the $6$-qubit depth-$3$ topology of
Section 6.1 cannot cleanly simulate the $5$-input parity gate $\oplus_5$ unless the middle gate
`{1, 2, 3}` simplifies on the post-layer-1.5 state for every classical input `x`. -/
theorem qac_depth_three_six_qubit_cleanlySimulates_parityGate
    (C : QACCircuit 3 ((5 + 1) + 0))
    (h1 : (C.czLayers 0).gates = {({0, 1, 2} : Finset (Fin 6)), {3, 4, 5}})
    (h2 : (C.czLayers 1).gates = {({1, 2, 3} : Finset (Fin 6))})
    (h3 : (C.czLayers 2).gates = {({0, 1} : Finset (Fin 6)), {2, 3, 4}})
    (hsim : CleanlySimulates C (parityGate 5)) :
    ∀ x : Fin 6 → Bool,
      CZSimplifiesOn ({1, 2, 3} : Finset (Fin 6))
        (singleQubitLayerOp (C.singleLayers 1)
          ((C.czLayers 0).op
            (singleQubitLayerOp (C.singleLayers 0) (QuantumInformation.ket x)))) :=
  qac_depth_three_six_qubit_cleanlySimulates_middle_gate_simplifies C (parityGate 5) h1 h2 h3
    (fun x ↦ ⟨_, parityGate_ket 5 x⟩) hsim

/-- **Section 6.1 Depth-3 Impossible Topology (Fanout)**: the $6$-qubit depth-$3$ topology of
Section 6.1 cannot cleanly simulate the $5$-target fanout gate $F_5$ unless the middle gate
`{1, 2, 3}` simplifies on the post-layer-1.5 state for every classical input `x`. -/
theorem qac_depth_three_six_qubit_cleanlySimulates_fanoutGate
    (C : QACCircuit 3 ((5 + 1) + 0))
    (h1 : (C.czLayers 0).gates = {({0, 1, 2} : Finset (Fin 6)), {3, 4, 5}})
    (h2 : (C.czLayers 1).gates = {({1, 2, 3} : Finset (Fin 6))})
    (h3 : (C.czLayers 2).gates = {({0, 1} : Finset (Fin 6)), {2, 3, 4}})
    (hsim : CleanlySimulates C (fanoutGate 5)) :
    ∀ x : Fin 6 → Bool,
      CZSimplifiesOn ({1, 2, 3} : Finset (Fin 6))
        (singleQubitLayerOp (C.singleLayers 1)
          ((C.czLayers 0).op
            (singleQubitLayerOp (C.singleLayers 0) (QuantumInformation.ket x)))) :=
  qac_depth_three_six_qubit_cleanlySimulates_middle_gate_simplifies C (fanoutGate 5) h1 h2 h3
    (fun x ↦ ⟨_, fanoutGate_ket 5 x⟩) hsim

end MainLowerBounds

end Papers.arxiv_2504_06433
