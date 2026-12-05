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
public import Papers.arxiv_2504_06433.ParityDepthReduction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Basic

/-!
# Depth-2 QAC Layer-1 Gate Connectivity Bounds

Formalizes the structural lemmas of Section 6 of
`main.tex` (`arXiv:2504.06433v1`), together with Remark 6.11's
generalization to arbitrary nontrivial controlled-phase gates $G_\eta$ ($\eta \ne 1$):

- `not_cPhaseSimplifiesTo_of_not_mem_zero`: non-simplification lemma showing that if qubit $0$ is
  not pass-through on the final single-qubit layer and $0 \in S$ in layer 2, then `cPhaseGate η S`
  cannot simplify to `cPhaseGate η T_s` on a subset $T_s \subseteq S$ avoiding qubit $0$.
- `cPhase_layer_one_not_touch_three_inputs`, `qac_layer_one_not_touch_three_inputs`: no
  nontrivial layer-1 gate touches more than two input
  qubits in a depth-2 circuit weakly computing `parityBool` for $n \ge 3$.
- `cPhase_layer_one_target_connects_at_most_one_input`,
  `qac_layer_one_target_connects_at_most_one_input`:
  no nontrivial layer-1 gate touching target qubit $0$ can touch more than one input qubit in a
  depth-2 circuit weakly computing `parityBool` for $n \ge 3$.

## Source correspondence

- `main.tex` (`arXiv:2504.06433v1`):
  - Section 6:
    `cPhase_layer_one_not_touch_three_inputs`, `qac_layer_one_not_touch_three_inputs`
  - Section 6:
    `cPhase_layer_one_target_connects_at_most_one_input`,
    `qac_layer_one_target_connects_at_most_one_input`
  - Section 6 (Remark 6.11): controlled-phase generalizations with arbitrary unit-modulus
    $\eta \ne 1$.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2504_06433

private lemma sum_bool_s6 {α : Type*} [AddCommMonoid α] (f : Bool → α) :
    (∑ b : Bool, f b) = f false + f true := by
  rw [Fintype.sum_bool, add_comm]

private lemma subSingleQubitLayerOp_singleton {r : ℕ} (j : Fin r) (L : SingleQubitLayer r) :
    subSingleQubitLayerOp (fun i : ({j} : Finset (Fin r)) ↦ L i.1) =
      subSingleQubitOp ⟨j, Finset.mem_singleton_self j⟩ (L j) := by
  let j₀ : ({j} : Finset (Fin r)) := ⟨j, Finset.mem_singleton_self j⟩
  have hu : (Finset.univ : Finset ({j} : Finset (Fin r))) = {j₀} := by
    ext ⟨i, hi⟩
    exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Subtype.ext (Finset.mem_singleton.mp hi)),
      fun _ ↦ Finset.mem_univ _⟩
  change subSingleQubitLayerSubsetOp _ Finset.univ = _
  rw [hu, show ({j₀} : Finset ({j} : Finset (Fin r))) = insert j₀ ∅ from rfl,
    subSingleQubitLayerSubsetOp_insert _ (Finset.notMem_empty j₀),
    subSingleQubitLayerSubsetOp_empty, LinearMap.comp_id]

/-! ### Section 1: Disjoint-Factor Propagation and Target Non-Simplification -/

section HelpersAndNonSimplification

/-- If every gate of a `CPhaseLayer` `L` is disjoint from `A`, then `L.op` leaves the `A`-factor
fixed and acts on `B` via `L.restrict B`. -/
lemma cPhaseLayer_op_ketTensorUniv_right_of_disjoint {r : ℕ} {A B : Finset (Fin r)}
    (hAB : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (L : CPhaseLayer r) (hdisj : ∀ S ∈ L.gates, Disjoint S A)
    (ψA : SubQubitSpace A) (ψB : SubQubitSpace B) :
    L.op (ketTensorUniv hAB hcov ψA ψB) = ketTensorUniv hAB hcov ψA (L.restrict B ψB) := by
  have hsplit : ∀ S ∈ L.gates, S ⊆ A ∨ S ⊆ B := fun S hS ↦ by
    refine Or.inr fun j hj ↦ ?_
    exact (Finset.mem_union.mp (hcov ▸ Finset.mem_univ j)).resolve_left
      (Finset.disjoint_left.mp (hdisj S hS) hj)
  have hfilt : L.gates.filter (· ⊆ A) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun S hS hSA ↦ ?_
    obtain ⟨j, hj⟩ := L.nonempty S hS
    exact Finset.disjoint_left.mp (hdisj S hS) hj (hSA hj)
  have hresA : L.restrict A = LinearMap.id := by
    change (L.gates.filter (· ⊆ A)).noncommProd
      (fun S ↦ subCPhaseGate (L.phase S) (S.subtype (· ∈ A))) _ = LinearMap.id
    have hc : (L.gates.filter (· ⊆ A)).noncommProd
        (fun S ↦ subCPhaseGate (L.phase S) (S.subtype (· ∈ A)))
        (fun S₁ _ S₂ _ _ ↦ subCPhaseGate_comm (L.phase S₁) (L.phase S₂) _ _) =
        (∅ : Finset (Finset (Fin r))).noncommProd
          (fun S ↦ subCPhaseGate (L.phase S) (S.subtype (· ∈ A)))
          (fun _ h₁ _ _ _ ↦ absurd h₁ (Finset.notMem_empty _)) :=
      Finset.noncommProd_congr hfilt (fun _ _ ↦ rfl) _
    exact hc.trans (Finset.noncommProd_empty _ _)
  rw [L.op_ketTensorUniv_of_subset_or_subset hAB hcov hsplit ψA ψB, hresA, LinearMap.id_apply]

/-- A `circuitInitState` with `embedInputState hR ψR (Function.update rest _ b)` splits across
`{{q}, Finset.univ \ {q}}` when $q$ is an input qubit outside $R$, with complement factor
independent of $b$. -/
lemma circuitInitState_embedInputState_split_outside {n m : ℕ}
    {R : Finset (Fin (1 + n + m))} (hR : ∀ p ∈ R, 1 ≤ p.1 ∧ p.1 < 1 + n)
    (ψR : SubQubitSpace R) (rest : Fin n → Bool) (α : QuantumInformation.QubitSpace m)
    {q : Fin (1 + n + m)} (hq_in : 1 ≤ q.1 ∧ q.1 < 1 + n) (hqR : q ∉ R) :
    ∃ φRest : SubQubitSpace (Finset.univ \ ({q} : Finset (Fin (1 + n + m)))),
      ∀ b : Bool,
        circuitInitState false
            (embedInputState hR ψR (Function.update rest ⟨q.1 - 1, by omega⟩ b)) α =
          ketTensorUniv disjoint_sdiff_self_right
            (Finset.union_sdiff_of_subset (Finset.subset_univ {q}))
            (subKet {q} (fun _ ↦ b)) φRest := by
  let Bq : Finset (Fin (1 + n + m)) := Finset.univ \ {q}
  let iq : Fin n := ⟨q.1 - 1, by omega⟩
  have hqi : (⟨1 + iq.1, by omega⟩ : Fin (1 + n + m)) = q := Fin.ext (by dsimp [iq]; omega)
  have h0_mem : (0 : Fin (1 + n + m)) ∈ Bq := Finset.mem_sdiff.mpr ⟨Finset.mem_univ 0, by
    intro h
    have h0q : (0 : Fin (1 + n + m)) = q := Finset.mem_singleton.mp h
    have h1 := hq_in.1
    rw [← h0q] at h1
    have h0v : (0 : Fin (1 + n + m)).1 = 0 := rfl
    omega⟩
  let φRest : SubQubitSpace Bq := WithLp.toLp 2 fun y : Bq → Bool ↦
    (if y ⟨0, h0_mem⟩ = false then (1 : ℂ) else 0) *
      (if ∀ i : Fin n, (hi : i ≠ iq ∧ (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∉ R) →
          y ⟨⟨1 + i.1, by omega⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦
            hi.1 (Fin.ext (by
              have hv := congrArg Fin.val (Finset.mem_singleton.mp hmem)
              dsimp [iq] at hv ⊢
              omega))⟩⟩ = rest i
        then 1 else 0) *
      ψR.ofLp (fun p : R ↦ y ⟨p.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        fun hmem ↦ hqR ((Finset.mem_singleton.mp hmem) ▸ p.2)⟩⟩) *
      α.ofLp (fun j : Fin m ↦ y ⟨⟨1 + n + j.1, by omega⟩, Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, fun hmem ↦ by
          have hjq := congrArg Fin.val (Finset.mem_singleton.mp hmem)
          dsimp at hjq
          have h2 := hq_in.2
          omega⟩⟩)
  refine ⟨φRest, fun b ↦ ?_⟩
  ext z
  rw [circuitInitState_apply, embedInputState_apply, ketTensorUniv_apply, subKet_apply]
  have hsubR :
      (fun p : R ↦ z ⟨1 + (p.1.1 - 1), by have := hR p.1 p.2; omega⟩) =
        fun p : R ↦ z p.1 := by
    ext p
    congr 1
    exact Fin.ext (by have := (hR p.1 p.2).1; dsimp; omega)
  have hiff_q : (fun i : ({q} : Finset (Fin (1 + n + m))) ↦ z i.1) = (fun _ ↦ b) ↔ z q = b :=
    ⟨fun h ↦ congrFun h ⟨q, Finset.mem_singleton_self q⟩,
     fun h ↦ funext fun ⟨i, hi⟩ ↦ (Finset.mem_singleton.mp hi) ▸ h⟩
  have hiff_rest :
      (∀ i : Fin n, (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∉ R →
        z ⟨1 + i.1, by omega⟩ = Function.update rest iq b i) ↔
      (z q = b ∧ ∀ i : Fin n, i ≠ iq ∧ (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∉ R →
        z ⟨1 + i.1, by omega⟩ = rest i) := by
    constructor
    · intro h
      refine ⟨?_, fun i ⟨hne, hiR⟩ ↦ ?_⟩
      · have hq := h iq (by rw [hqi]; exact hqR)
        rwa [hqi, Function.update_self] at hq
      · have hi := h i hiR
        rwa [Function.update_of_ne hne] at hi
    · rintro ⟨hzq, hother⟩ i hiR
      by_cases hi : i = iq
      · subst hi
        rwa [hqi, Function.update_self]
      · rw [Function.update_of_ne hi]
        exact hother i ⟨hi, hiR⟩
  dsimp [φRest]
  by_cases hzq : z q = b
  · rw [ite_eq_left (hiff_q.mpr hzq), one_mul]
    by_cases hrest : ∀ i : Fin n, i ≠ iq ∧ (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∉ R →
        z ⟨1 + i.1, by omega⟩ = rest i
    · have hleft : ∀ i : Fin n, (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∉ R →
          z ⟨1 + i.1, by omega⟩ = Function.update rest iq b i :=
        hiff_rest.mpr ⟨hzq, hrest⟩
      rw [ite_eq_left hleft, ite_eq_left hrest, hsubR]
      split_ifs <;> ring
    · have hleft : ¬ ∀ i : Fin n, (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∉ R →
          z ⟨1 + i.1, by omega⟩ = Function.update rest iq b i := fun h ↦
        hrest (hiff_rest.mp h).2
      rw [ite_eq_right hleft, ite_eq_right hrest]
      ring
  · have hne : (fun i : ({q} : Finset (Fin (1 + n + m))) ↦ z i.1) ≠ fun _ ↦ b :=
      fun h ↦ hzq (hiff_q.mp h)
    have hleft : ¬ ∀ i : Fin n, (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∉ R →
        z ⟨1 + i.1, by omega⟩ = Function.update rest iq b i := fun h ↦
      hzq (hiff_rest.mp h).1
    rw [ite_eq_right hne, zero_mul, ite_eq_right hleft]
    ring

private lemma circuitInitState_embedInputState_split_superset {n m : ℕ}
    {R A : Finset (Fin (1 + n + m))}
    (hR : ∀ p ∈ R, 1 ≤ p.1 ∧ p.1 < 1 + n) (hRA : R ⊆ A)
    (hA : ∀ p ∈ A, p.1 < 1 + n) (h0A : (0 : Fin (1 + n + m)) ∈ A)
    (ψR : SubQubitSpace R) (rest : Fin n → Bool)
    (hrestA : ∀ i : Fin n, (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∈ A → rest i = false)
    (α : QuantumInformation.QubitSpace m) :
    ∃ (ψA : SubQubitSpace A) (φB : SubQubitSpace (Finset.univ \ A)),
      ψA = (WithLp.toLp 2 fun y : A → Bool ↦
        (if y ⟨0, h0A⟩ = false then (1 : ℂ) else 0) *
          (if ∀ p : A, p.1.1 ≠ 0 → p.1 ∉ R → y p = false then 1 else 0) *
          ψR.ofLp (fun q : R ↦ y ⟨q.1, hRA q.2⟩)) ∧
      φB = (WithLp.toLp 2 fun w : (Finset.univ \ A : Finset (Fin (1 + n + m))) → Bool ↦
        (if ∀ i : Fin n, (hi : (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∉ A) →
            w ⟨⟨1 + i.1, by omega⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩ = rest i
          then (1 : ℂ) else 0) *
        α.ofLp (fun j : Fin m ↦ w ⟨⟨1 + n + j.1, by omega⟩, Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, fun hmem ↦ by
            have hj := hA _ hmem
            have hval : (⟨1 + n + j.1, by omega⟩ : Fin (1 + n + m)).1 = 1 + n + j.1 := rfl
            omega⟩⟩)) ∧
      circuitInitState false (embedInputState hR ψR rest) α =
        ketTensorUniv disjoint_sdiff_self_right
          (Finset.union_sdiff_of_subset (Finset.subset_univ A)) ψA φB := by
  let ψA : SubQubitSpace A := WithLp.toLp 2 fun y : A → Bool ↦
    (if y ⟨0, h0A⟩ = false then (1 : ℂ) else 0) *
      (if ∀ p : A, p.1.1 ≠ 0 → p.1 ∉ R → y p = false then 1 else 0) *
      ψR.ofLp (fun q : R ↦ y ⟨q.1, hRA q.2⟩)
  let φB : SubQubitSpace (Finset.univ \ A) :=
    WithLp.toLp 2 fun w : (Finset.univ \ A : Finset (Fin (1 + n + m))) → Bool ↦
      (if ∀ i : Fin n, (hi : (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∉ A) →
          w ⟨⟨1 + i.1, by omega⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩ = rest i
        then (1 : ℂ) else 0) *
      α.ofLp (fun j : Fin m ↦ w ⟨⟨1 + n + j.1, by omega⟩, Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, fun hmem ↦ by
          have hj := hA _ hmem
          have hval : (⟨1 + n + j.1, by omega⟩ : Fin (1 + n + m)).1 = 1 + n + j.1 := rfl
          omega⟩⟩)
  refine ⟨ψA, φB, rfl, rfl, ?_⟩
  ext z
  rw [circuitInitState_apply, embedInputState_apply, ketTensorUniv_apply]
  have hsubR :
      (fun p : R ↦ z ⟨1 + (p.1.1 - 1), by have := hR p.1 p.2; omega⟩) =
        fun p : R ↦ z p.1 := by
    ext p
    congr 1
    exact Fin.ext (by have := (hR p.1 p.2).1; dsimp; omega)
  have hiff :
      (∀ i : Fin n, (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∉ R →
        z ⟨1 + i.1, by omega⟩ = rest i) ↔
      ((∀ p : A, p.1.1 ≠ 0 → p.1 ∉ R → z p.1 = false) ∧
        ∀ i : Fin n, (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∉ A →
          z ⟨1 + i.1, by omega⟩ = rest i) := by
    constructor
    · intro h
      refine ⟨fun ⟨p, hpA⟩ hp0 hpR ↦ ?_, fun i hiA ↦ h i fun hiR ↦ hiA (hRA hiR)⟩
      · have hp1 : 1 ≤ p.1 := Nat.pos_of_ne_zero hp0
        have hp2 : p.1 < 1 + n := hA p hpA
        have hpeq : (⟨1 + (p.1 - 1), by omega⟩ : Fin (1 + n + m)) = p :=
          Fin.ext (by dsimp; omega)
        have hval := h ⟨p.1 - 1, by omega⟩ (by rw [hpeq]; exact hpR)
        rw [hpeq, hrestA ⟨p.1 - 1, by omega⟩ (by rw [hpeq]; exact hpA)] at hval
        exact hval
    · rintro ⟨hAR, hAc⟩ i hiR
      by_cases hiA : (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∈ A
      · have h0 : (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)).1 ≠ 0 := by dsimp; omega
        rw [hrestA i hiA]
        exact hAR ⟨⟨1 + i.1, by omega⟩, hiA⟩ h0 hiR
      · exact hAc i hiA
  dsimp [ψA, φB]
  rw [hsubR]
  by_cases hcond :
      ∀ i : Fin n, (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∉ R →
        z ⟨1 + i.1, by omega⟩ = rest i
  · obtain ⟨h1, h2⟩ := hiff.mp hcond
    rw [ite_eq_left hcond, ite_eq_left h1, ite_eq_left h2]
    ring
  · have hnot : ¬ ((∀ p : A, p.1.1 ≠ 0 → p.1 ∉ R → z p.1 = false) ∧
        ∀ i : Fin n, (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∉ A →
          z ⟨1 + i.1, by omega⟩ = rest i) :=
      fun p ↦ hcond (hiff.mpr p)
    rw [not_and_or] at hnot
    rw [ite_eq_right hcond]
    rcases hnot with h1 | h2
    · rw [ite_eq_right h1]; ring
    · rw [ite_eq_right h2]; ring

private lemma subKet_singleton_split_apply {r : ℕ} (j : Fin r) (U : SingleQubitGate)
    (b a : Bool) :
    (subSingleQubitOp ⟨j, Finset.mem_singleton_self j⟩ U (subKet {j} (fun _ ↦ b))).ofLp
        (fun _ ↦ a) =
      U.mat a b := by
  rw [subSingleQubitOp_apply, sum_bool_s6]
  have hsub : ∀ x y : ({j} : Finset (Fin r)) → Bool,
      x = y ↔ x ⟨j, Finset.mem_singleton_self j⟩ = y ⟨j, Finset.mem_singleton_self j⟩ :=
    fun x y ↦ ⟨fun h ↦ h ▸ rfl, fun h ↦ funext fun ⟨k, hk⟩ ↦ (Finset.mem_singleton.mp hk) ▸ h⟩
  simp [hsub, subKet_apply]
  cases b <;> simp

private lemma isSemiclassical_of_mat_eq_zero (U : SingleQubitGate) (a b : Bool)
    (hzero : U.mat a b = 0) : IsSemiclassical U := by
  have hcol := U.sum_norm_sq_col b
  rw [sum_bool_s6] at hcol
  have horth := U.sum_star_mul b (!b)
  have hne : b ≠ !b := by cases b <;> decide
  rw [ite_eq_right hne, sum_bool_s6] at horth
  have h_not_a : U.mat (!a) b ≠ 0 := by
    intro h0
    cases a
    · simp only [Bool.not_false] at h0
      simp [hzero, h0] at hcol
    · simp only [Bool.not_true] at h0
      simp [hzero, h0] at hcol
  have hopp_zero : U.mat (!a) (!b) = 0 := by
    cases a
    · simp only [Bool.not_false] at h_not_a ⊢
      simp [hzero] at horth
      exact horth.resolve_left h_not_a
    · simp only [Bool.not_true] at h_not_a ⊢
      simp [hzero] at horth
      exact horth.resolve_left h_not_a
  cases a <;> cases b
  · exact Or.inl ⟨hzero, hopp_zero⟩
  · exact Or.inr ⟨hzero, hopp_zero⟩
  · exact Or.inr ⟨hopp_zero, hzero⟩
  · exact Or.inl ⟨hopp_zero, hzero⟩

/-- **Target Non-Simplification Lemma**: if qubit $0$ is not pass-through on `L₂₅`, $0 \in S$ in
`L₂`, `L₂.phase S ≠ 1`, and `L₂₅ (L₂.op φ)` leaves qubit $0$ unentangled in basis state $|b\rangle$,
then `cPhaseGate (L₂.phase S) S` cannot simplify to a proper sub-gate `cPhaseGate (L₂.phase S) T_s`
avoiding qubit $0$ unless it disappears on $\varphi$. -/
theorem not_cPhaseSimplifiesTo_of_not_mem_zero {r : ℕ} [NeZero r]
    (L₂ : CPhaseLayer r) (L₂₅ : SingleQubitLayer r)
    (hnotPass : ¬ IsSemiclassical (L₂₅ 0))
    {S : Finset (Fin r)} (hS : S ∈ L₂.gates) (h0S : (0 : Fin r) ∈ S) (hη1 : L₂.phase S ≠ 1)
    {φ : QuantumInformation.QubitSpace r} {b : Bool}
    {τ : SubQubitSpace (Finset.univ.erase (0 : Fin r))}
    (heq : singleQubitLayerOp L₂₅ (L₂.op φ) = ketTensorUniv
      (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase 0 Finset.univ))
      (Finset.insert_erase (Finset.mem_univ 0)) (subKet {0} (fun _ ↦ b)) τ)
    {T_s : Finset (Fin r)} (hTs_sub : T_s ⊆ S) (h0_nTs : (0 : Fin r) ∉ T_s)
    (hSimp : cPhaseGate (L₂.phase S) S φ = cPhaseGate (L₂.phase S) T_s φ) :
    CPhaseDisappearsOn (L₂.phase S) S φ := by
  by_contra hndis
  have hndisT : ¬ CPhaseDisappearsOn (L₂.phase S) T_s φ := fun h ↦ hndis (hSimp.trans h)
  rw [cPhaseDisappearsOn_iff_forall_allOnes hη1] at hndisT
  push Not at hndisT
  obtain ⟨x, hxTs, hxφ⟩ := hndisT
  let x' : Fin r → Bool := Function.update x 0 false
  have hx'Ts : ∀ j ∈ T_s, x' j = true := fun j hj ↦ by
    have hj0 : j ≠ 0 := fun h ↦ h0_nTs (h ▸ hj)
    dsimp only [x']
    rw [Function.update_of_ne hj0]
    exact hxTs j hj
  have hx'φ : φ.ofLp x' = 0 :=
    (cPhaseGate_eq_cPhaseGate_iff_forall hη1 hTs_sub φ).mp hSimp x' hx'Ts
      ⟨0, h0S, Function.update_self 0 false x⟩
  have hdisj0 : Disjoint ({0} : Finset (Fin r)) (Finset.univ.erase 0) :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase 0 Finset.univ)
  have hcov0 : ({0} : Finset (Fin r)) ∪ Finset.univ.erase 0 = Finset.univ :=
    Finset.insert_erase (Finset.mem_univ 0)
  replace heq : singleQubitLayerOp L₂₅ (L₂.op φ) =
      ketTensorUniv hdisj0 hcov0 (subKet {0} (fun _ ↦ b)) τ := heq
  let φ₀ : SubQubitSpace ({0} : Finset (Fin r)) :=
    subSingleQubitOp ⟨0, Finset.mem_singleton_self 0⟩ (L₂₅ 0).gateAdjoint
      (subKet {0} (fun _ ↦ b))
  have h1 := congrArg (singleQubitLayerOp (fun j ↦ (L₂₅ j).gateAdjoint)) heq
  rw [← LinearMap.comp_apply, singleQubitLayerOp_adjoint_comp, LinearMap.id_apply,
    singleQubitLayerOp_ketTensorUniv,
    subSingleQubitLayerOp_singleton 0 (fun j ↦ (L₂₅ j).gateAdjoint)] at h1
  let τ₁ := subSingleQubitLayerOp (fun j : Finset.univ.erase (0 : Fin r) ↦ (L₂₅ j.1).gateAdjoint) τ
  have h0_erase : ∀ G ∈ (L₂.erase S).adjoint.gates, (0 : Fin r) ∉ G := fun G hG h0G ↦ by
    rw [CPhaseLayer.adjoint_gates, CPhaseLayer.mem_erase_gates] at hG
    exact Finset.disjoint_left.mp (L₂.disjoint hG.2 hS hG.1) h0G h0S
  have h2 := congrArg (L₂.erase S).adjoint.op h1
  rw [L₂.op_eq_erase_comp hS, LinearMap.comp_apply, ← LinearMap.comp_apply (L₂.erase S).adjoint.op,
    (L₂.erase S).adjoint_op_comp, LinearMap.id_apply, hSimp,
    cPhaseLayer_op_eraseZero_ketTensorUniv hdisj0 hcov0 _ h0_erase] at h2
  let η := L₂.phase S
  have hη : ‖η‖ = 1 := L₂.unitary S hS
  have hTs_erase : T_s ⊆ Finset.univ.erase (0 : Fin r) := fun j hj ↦
    Finset.mem_erase.mpr ⟨fun h ↦ h0_nTs (h ▸ hj), Finset.mem_univ j⟩
  have h3 := congrArg (cPhaseGate (starRingEnd ℂ η) T_s) h2
  rw [← LinearMap.comp_apply, cPhaseGate_adjoint_comp hη T_s, LinearMap.id_apply,
    cPhaseGate_ketTensorUniv_right hdisj0 hcov0 (starRingEnd ℂ η) hTs_erase] at h3
  let τ₂ := subCPhaseGate (starRingEnd ℂ η) (T_s.subtype (· ∈ Finset.univ.erase 0))
    (eraseZeroCPhaseLayerOp (L₂.erase S).adjoint τ₁)
  have hx_eval := congrArg (fun ψ : QuantumInformation.QubitSpace r ↦ ψ.ofLp x) h3
  have hx'_eval := congrArg (fun ψ : QuantumInformation.QubitSpace r ↦ ψ.ofLp x') h3
  change φ.ofLp x = (ketTensorUniv hdisj0 hcov0 φ₀ τ₂).ofLp x at hx_eval
  change φ.ofLp x' = (ketTensorUniv hdisj0 hcov0 φ₀ τ₂).ofLp x' at hx'_eval
  rw [ketTensorUniv_apply] at hx_eval hx'_eval
  have hsub_x' : (fun j : Finset.univ.erase (0 : Fin r) ↦ x' j.1) =
      fun j : Finset.univ.erase (0 : Fin r) ↦ x j.1 := funext fun j ↦
    Function.update_of_ne (Finset.ne_of_mem_erase j.2) false x
  have hx0_sub : (fun _ : ({0} : Finset (Fin r)) ↦ x' 0) =
      fun i : ({0} : Finset (Fin r)) ↦ x' i.1 :=
    funext fun i ↦ congrArg x' (Finset.mem_singleton.mp i.2).symm
  rw [hx_eval] at hxφ
  have hτ_nz : τ₂.ofLp (fun j : Finset.univ.erase (0 : Fin r) ↦ x j.1) ≠ 0 :=
    right_ne_zero_of_mul hxφ
  rw [hx'φ, hsub_x'] at hx'_eval
  have hφ₀_zero : φ₀.ofLp (fun i : ({0} : Finset (Fin r)) ↦ x' i.1) = 0 :=
    (mul_eq_zero.mp hx'_eval.symm).resolve_right hτ_nz
  rw [← hx0_sub, show x' 0 = false from Function.update_self 0 false x] at hφ₀_zero
  change (subSingleQubitOp ⟨0, Finset.mem_singleton_self 0⟩ (L₂₅ 0).gateAdjoint
    (subKet {0} (fun _ ↦ b))).ofLp (fun _ ↦ false) = 0 at hφ₀_zero
  rw [subKet_singleton_split_apply 0 (L₂₅ 0).gateAdjoint b false] at hφ₀_zero
  exact hnotPass ((isSemiclassical_adjoint_iff (L₂₅ 0)).mp
    (isSemiclassical_of_mat_eq_zero (L₂₅ 0).gateAdjoint false b hφ₀_zero))

private lemma exists_three_distinct_of_card_ge_three {α : Type*}
    {F : Finset α} (hF : 3 ≤ F.card) :
    ∃ a b c : α, a ∈ F ∧ b ∈ F ∧ c ∈ F ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  have hpos : F.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hpos
  have h2 : 1 < (F.erase a).card := by
    rw [Finset.card_erase_of_mem ha]
    omega
  obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp h2
  exact ⟨a, b, c, ha, Finset.erase_subset a F hb, Finset.erase_subset a F hc,
    (Finset.mem_erase.mp hb).1.symm, (Finset.mem_erase.mp hc).1.symm, hbc⟩

end HelpersAndNonSimplification

/-! ### Section 2: Layer-1 Input Connectivity Bounds -/

section LayerOneConnectivity

/-- In any depth-$2$ `CPhaseQACCircuit` weakly computing `parityBool` for $n \ge 3$, no nontrivial
($\eta \ne 1$) layer-$1$ gate touches more than two input qubits. -/
theorem cPhase_layer_one_not_touch_three_inputs {n m : ℕ} (hn : 3 ≤ n)
    (C : CPhaseQACCircuit 2 (1 + n + m)) (hC : CPhaseWeaklyComputes C parityBool)
    {T : Finset (Fin (1 + n + m))} (hT : T ∈ (C.cPhaseLayers 0).gates)
    (hT_nontriv : (C.cPhaseLayers 0).phase T ≠ 1) :
    (T.filter (fun q ↦ 1 ≤ q.1 ∧ q.1 < 1 + n)).card ≤ 2 := by
  rcases hC with ⟨α, hαnorm, hcomp⟩
  have hdisj0 : Disjoint ({0} : Finset (Fin (1 + n + m))) (Finset.univ.erase 0) :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase 0 Finset.univ)
  have hcov0 : ({0} : Finset (Fin (1 + n + m))) ∪ Finset.univ.erase 0 = Finset.univ :=
    Finset.insert_erase (Finset.mem_univ 0)
  let C' := C.pruneUnitPhases
  have hC' : CPhaseAlphaComputes C' parityBool α := by
    refine ⟨hαnorm, fun x ↦ ?_⟩
    simpa [C', CPhaseQACCircuit.pruneUnitPhases_cPhaseQacEval] using hcomp x
  let L₀₅ := C'.singleLayers 0
  let L₁ := C'.cPhaseLayers 0
  let L₁₅ := C'.singleLayers 1
  let L₂ := C'.cPhaseLayers 1
  let L₂₅ := C'.singleLayers 2
  have hTL₁ : T ∈ L₁.gates := by
    rw [show L₁ = (C.cPhaseLayers 0).pruneUnitPhases from rfl,
      CPhaseLayer.mem_pruneUnitPhases_gates]
    exact ⟨hT, hT_nontriv⟩
  obtain ⟨⟨S, hSL₂, h0S, _, _⟩, _⟩ :=
    cPhase_depth_two_target_gate_and_not_passThrough (by omega : 2 ≤ n) C' ⟨α, hC'⟩
  have h0_eraseS : ∀ G ∈ (L₂.erase S).gates, (0 : Fin (1 + n + m)) ∉ G := fun G hG h0G ↦ by
    rw [CPhaseLayer.mem_erase_gates] at hG
    exact Finset.disjoint_left.mp (L₂.disjoint hG.2 hSL₂ hG.1) h0G h0S
  by_contra hlt
  have h3 : 3 ≤ (T.filter (fun q ↦ 1 ≤ q.1 ∧ q.1 < 1 + n)).card := by omega
  obtain ⟨q₁, q₂, q₃, hq₁F, hq₂F, hq₃F, h12, h13, h23⟩ :=
    exists_three_distinct_of_card_ge_three h3
  have hq₁T : q₁ ∈ T := (Finset.mem_filter.mp hq₁F).1
  have hq₁_in : 1 ≤ q₁.1 ∧ q₁.1 < 1 + n := (Finset.mem_filter.mp hq₁F).2
  have hq₂T : q₂ ∈ T := (Finset.mem_filter.mp hq₂F).1
  have hq₂_in : 1 ≤ q₂.1 ∧ q₂.1 < 1 + n := (Finset.mem_filter.mp hq₂F).2
  have hq₃T : q₃ ∈ T := (Finset.mem_filter.mp hq₃F).1
  have hq₃_in : 1 ≤ q₃.1 ∧ q₃.1 < 1 + n := (Finset.mem_filter.mp hq₃F).2
  by_cases hSall : q₁ ∈ S ∧ q₂ ∈ S ∧ q₃ ∈ S
  · let R : Finset (Fin (1 + n + m)) := {q₁, q₂, q₃}
    have hRcard : R.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
    have hRin : ∀ q ∈ R, 1 ≤ q.1 ∧ q.1 < 1 + n := fun q hq ↦ by
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact hq₁_in
      · rcases Finset.mem_insert.mp hq' with rfl | hq''
        · exact hq₂_in
        · rw [Finset.mem_singleton.mp hq'']; exact hq₃_in
    have hRT : R ⊆ T := fun q hq ↦ by
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact hq₁T
      · rcases Finset.mem_insert.mp hq' with rfl | hq''
        · exact hq₂T
        · rw [Finset.mem_singleton.mp hq'']; exact hq₃T
    have hRS : R ⊆ S := fun q hq ↦ by
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact hSall.1
      · rcases Finset.mem_insert.mp hq' with rfl | hq''
        · exact hSall.2.1
        · rw [Finset.mem_singleton.mp hq'']; exact hSall.2.2
    have h0_notR : (0 : Fin (1 + n + m)) ∈ Finset.univ \ R := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ 0, fun h0R ↦ ?_⟩
      have h1 := (hRin 0 h0R).1
      have h0v : (0 : Fin (1 + n + m)).1 = 0 := rfl
      omega
    let U : Fin 2 → (SubQubitSpace R →ₗ[ℂ] SubQubitSpace R) := fun i ↦
      if i = 0 then subSingleQubitLayerOp (fun q : R ↦ L₀₅ q.1)
      else subSingleQubitLayerOp (fun q : R ↦ L₁₅ q.1) ∘ₗ
        subSingleQubitLayerOp (fun q : R ↦ L₀₅ q.1)
    have hU : ∀ i ψ, ‖U i ψ‖ = ‖ψ‖ := fun i ψ ↦ by
      fin_cases i
      · simp [U, norm_subSingleQubitLayerOp]
      · simp [U, norm_subSingleQubitLayerOp]
    let Rc : Finset (Fin (1 + n + m)) := Finset.univ \ R
    have hdisjR : Disjoint R Rc := disjoint_sdiff_self_right
    have hcovR : R ∪ Rc = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ R)
    let φRest₀ := circuitInitRestState hRin (fun _ ↦ false) α
    let φRest₁ := subSingleQubitLayerOp (fun q : Rc ↦ L₀₅ q.1) φRest₀
    let φRest₂ := (L₁.erase T).restrict Rc φRest₁
    let φRest₃ := subSingleQubitLayerOp (fun q : Rc ↦ L₁₅ q.1) φRest₂
    have heval : ∀ b : Bool,
        ∃ ψR : SubQubitSpace R,
          QuantumInformation.IsNormalizedState ψR ∧
          ψR ∈ subParitySubspace R b ∧
          ‖targetZeroProj (C'.cPhaseQacEval
            (circuitInitState false (embedInputState hRin ψR (fun _ ↦ false)) α))‖ =
          ‖subTargetZeroProj h0_notR
            (subSingleQubitOp ⟨0, h0_notR⟩ (L₂₅ 0) φRest₃)‖ := by
      intro b
      obtain ⟨ψR, hψnorm, hψpar, hkill⟩ :=
        exists_subParity_inner_allOnes_eq_zero R (by omega) (by rw [hRcard]; decide) U hU b
      refine ⟨ψR, hψnorm, hψpar, ?_⟩
      have hinit := circuitInitState_embedInputState_split_R hRin ψR (fun _ ↦ false) α
      have hL₀₅ := singleQubitLayerOp_ketTensorUniv hdisjR hcovR L₀₅ ψR φRest₀
      have hkill0 : ⟪subKet R (fun _ ↦ true),
          subSingleQubitLayerOp (fun q : R ↦ L₀₅ q.1) ψR⟫_ℂ = 0 := by
        simpa [U] using hkill 0
      have hgateT_off : cPhaseGate (L₁.phase T) T (singleQubitLayerOp L₀₅
          (circuitInitState false (embedInputState hRin ψR (fun _ ↦ false)) α)) =
          singleQubitLayerOp L₀₅
            (circuitInitState false (embedInputState hRin ψR (fun _ ↦ false)) α) := by
        rw [hinit, hL₀₅]
        exact cPhaseGate_eq_self_of_inner_subKet_allOnes_eq_zero hRT (L₁.phase T) hkill0 φRest₁
      have hL₁_erase : L₁.op (singleQubitLayerOp L₀₅
          (circuitInitState false (embedInputState hRin ψR (fun _ ↦ false)) α)) =
          (L₁.erase T).op (singleQubitLayerOp L₀₅
            (circuitInitState false (embedInputState hRin ψR (fun _ ↦ false)) α)) :=
        L₁.op_eq_erase_of_cPhaseGate_eq_self hgateT_off
      have hdisj_eraseT : ∀ G ∈ (L₁.erase T).gates, Disjoint G R := fun G hG ↦ by
        rw [CPhaseLayer.mem_erase_gates] at hG
        exact (L₁.disjoint hG.2 hTL₁ hG.1).mono_right hRT
      have hmid_eq : singleQubitLayerOp L₁₅ (L₁.op (singleQubitLayerOp L₀₅
          (circuitInitState false (embedInputState hRin ψR (fun _ ↦ false)) α))) =
          ketTensorUniv hdisjR hcovR (U 1 ψR) φRest₃ := by
        rw [hL₁_erase, hinit, hL₀₅,
          cPhaseLayer_op_ketTensorUniv_right_of_disjoint hdisjR hcovR (L₁.erase T) hdisj_eraseT,
          singleQubitLayerOp_ketTensorUniv]
        rfl
      have hgateS_off : cPhaseGate (L₂.phase S) S
          (ketTensorUniv hdisjR hcovR (U 1 ψR) φRest₃) =
          ketTensorUniv hdisjR hcovR (U 1 ψR) φRest₃ :=
        cPhaseGate_eq_self_of_inner_subKet_allOnes_eq_zero hRS (L₂.phase S) (hkill 1) φRest₃
      have hL₂_erase : L₂.op (ketTensorUniv hdisjR hcovR (U 1 ψR) φRest₃) =
          (L₂.erase S).op (ketTensorUniv hdisjR hcovR (U 1 ψR) φRest₃) :=
        L₂.op_eq_erase_of_cPhaseGate_eq_self hgateS_off
      rw [C'.cPhaseQacEval_two, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.comp_apply, LinearMap.comp_apply, hmid_eq, hL₂_erase,
        norm_targetZeroProj_singleQubitLayerOp L₂₅,
        ← LinearMap.comp_apply (singleQubitOp 0 (L₂₅ 0)) (L₂.erase S).op,
        cPhaseLayer_op_comm_singleQubitOp_of_notMem (L₂.erase S) h0_eraseS (L₂₅ 0),
        LinearMap.comp_apply, norm_targetZeroProj_cPhaseLayer_op,
        singleQubitOp_ketTensorUniv_right hdisjR hcovR ⟨0, h0_notR⟩,
        norm_targetZeroProj_ketTensorUniv_right hdisjR hcovR h0_notR, hU 1 ψR,
        hψnorm.norm_eq_one, one_mul]
    obtain ⟨ψ₀, hψ₀norm, hψ₀par, heq₀⟩ := heval false
    obtain ⟨ψ₁, hψ₁norm, hψ₁par, heq₁⟩ := heval true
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
    have h1 : ‖targetZeroProj (C'.cPhaseQacEval
        (circuitInitState false (embedInputState hRin ψ₀ (fun _ ↦ false)) α))‖ = 1 := by
      rw [hφ₀, norm_targetZeroProj_subKet_zero]
      simp [hφ₀norm]
    have h0 : ‖targetZeroProj (C'.cPhaseQacEval
        (circuitInitState false (embedInputState hRin ψ₁ (fun _ ↦ false)) α))‖ = 0 := by
      rw [hφ₁, norm_targetZeroProj_subKet_zero]
      simp
    rw [heq₀] at h1
    rw [heq₁] at h0
    linarith [h1, h0]
  · have hcase : ∃ q ∈ T, (1 ≤ q.1 ∧ q.1 < 1 + n) ∧ q ∉ S ∧
        ∃ R₂ : Finset (Fin (1 + n + m)),
          R₂.card = 2 ∧ R₂ ⊆ T ∧ q ∉ R₂ ∧ ∀ p ∈ R₂, 1 ≤ p.1 ∧ p.1 < 1 + n := by
      by_cases h1 : q₁ ∉ S
      · refine ⟨q₁, hq₁T, hq₁_in, h1, {q₂, q₃}, Finset.card_pair h23, ?_, ?_, ?_⟩
        · intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hp'
          · exact hq₂T
          · rw [Finset.mem_singleton.mp hp']; exact hq₃T
        · simp [h12, h13]
        · intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hp'
          · exact hq₂_in
          · rw [Finset.mem_singleton.mp hp']; exact hq₃_in
      · by_cases h2 : q₂ ∉ S
        · refine ⟨q₂, hq₂T, hq₂_in, h2, {q₁, q₃}, Finset.card_pair h13, ?_, ?_, ?_⟩
          · intro p hp
            rcases Finset.mem_insert.mp hp with rfl | hp'
            · exact hq₁T
            · rw [Finset.mem_singleton.mp hp']; exact hq₃T
          · simp [h12.symm, h23]
          · intro p hp
            rcases Finset.mem_insert.mp hp with rfl | hp'
            · exact hq₁_in
            · rw [Finset.mem_singleton.mp hp']; exact hq₃_in
        · have h3 : q₃ ∉ S := fun hq₃S ↦ hSall ⟨not_not.mp h1, not_not.mp h2, hq₃S⟩
          refine ⟨q₃, hq₃T, hq₃_in, h3, {q₁, q₂}, Finset.card_pair h12, ?_, ?_, ?_⟩
          · intro p hp
            rcases Finset.mem_insert.mp hp with rfl | hp'
            · exact hq₁T
            · rw [Finset.mem_singleton.mp hp']; exact hq₂T
          · simp [h13.symm, h23.symm]
          · intro p hp
            rcases Finset.mem_insert.mp hp with rfl | hp'
            · exact hq₁_in
            · rw [Finset.mem_singleton.mp hp']; exact hq₂_in
    rcases hcase with ⟨q, hqT, hq_in, hqnS, R₂, hR₂card, hR₂T, hqnR₂, hR₂in⟩
    have hq0 : q ≠ 0 := fun h ↦ by
      have h1 := hq_in.1
      simp [h] at h1
    let U₀ : Fin 1 → (SubQubitSpace R₂ →ₗ[ℂ] SubQubitSpace R₂) :=
      fun _ ↦ subSingleQubitLayerOp (fun p : R₂ ↦ L₀₅ p.1)
    have hU₀ : ∀ i ψ, ‖U₀ i ψ‖ = ‖ψ‖ := fun _ ψ ↦ norm_subSingleQubitLayerOp _ ψ
    obtain ⟨ψ₀, hψ₀norm, hψ₀par, hkill0⟩ :=
      exists_subParity_inner_allOnes_eq_zero R₂ (by omega) (by rw [hR₂card]; decide) U₀ hU₀ false
    let rest : Fin n → Bool := fun _ ↦ false
    let restb : Bool → Fin n → Bool := fun b ↦ Function.update rest ⟨q.1 - 1, by omega⟩ b
    obtain ⟨φRest, hsplit_q⟩ :=
      circuitInitState_embedInputState_split_outside hR₂in ψ₀ rest α hq_in hqnR₂
    have hdisj_q : Disjoint ({q} : Finset (Fin (1 + n + m))) (Finset.univ \ {q}) :=
      disjoint_sdiff_self_right
    have hcov_q : ({q} : Finset (Fin (1 + n + m))) ∪ (Finset.univ \ {q}) = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ {q})
    have h0_notq : (0 : Fin (1 + n + m)) ∈ Finset.univ \ ({q} : Finset (Fin (1 + n + m))) :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ 0, Finset.notMem_singleton.mpr hq0.symm⟩
    have hS_notq : S ⊆ Finset.univ \ ({q} : Finset (Fin (1 + n + m))) := fun j hj ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, fun hjq ↦ hqnS (Finset.mem_singleton.mp hjq ▸ hj)⟩
    have hdisj_eraseT : ∀ G ∈ (L₁.erase T).gates, Disjoint G ({q} : Finset (Fin (1 + n + m))) :=
      fun G hG ↦ by
        rw [CPhaseLayer.mem_erase_gates] at hG
        exact Finset.disjoint_singleton_right.mpr fun hqG ↦
          Finset.disjoint_left.mp (L₁.disjoint hG.2 hTL₁ hG.1) hqG hqT
    let Bq : Finset (Fin (1 + n + m)) := Finset.univ \ {q}
    let φ₁ := subSingleQubitLayerOp (fun j : Bq ↦ L₀₅ j.1) φRest
    let φ₂ := (L₁.erase T).restrict Bq φ₁
    let φ₃ := subSingleQubitLayerOp (fun j : Bq ↦ L₁₅ j.1) φ₂
    let φ₄ := subCPhaseGate (L₂.phase S) (S.subtype (· ∈ Bq)) φ₃
    let φ₅ := subSingleQubitOp ⟨0, h0_notq⟩ (L₂₅ 0) φ₄
    have heval_b : ∀ b : Bool,
        ‖targetZeroProj (C'.cPhaseQacEval
          (circuitInitState false (embedInputState hR₂in ψ₀ (restb b)) α))‖ =
          ‖subTargetZeroProj h0_notq φ₅‖ := by
      intro b
      have hsplit_R := circuitInitState_embedInputState_split_R hR₂in ψ₀ (restb b) α
      have hdisjR : Disjoint R₂ (Finset.univ \ R₂) := disjoint_sdiff_self_right
      have hcovR : R₂ ∪ (Finset.univ \ R₂) = Finset.univ :=
        Finset.union_sdiff_of_subset (Finset.subset_univ R₂)
      have hL₀₅R := singleQubitLayerOp_ketTensorUniv hdisjR hcovR L₀₅ ψ₀
        (circuitInitRestState hR₂in (restb b) α)
      have hgateT_off : cPhaseGate (L₁.phase T) T (singleQubitLayerOp L₀₅
          (circuitInitState false (embedInputState hR₂in ψ₀ (restb b)) α)) =
          singleQubitLayerOp L₀₅
            (circuitInitState false (embedInputState hR₂in ψ₀ (restb b)) α) := by
        rw [hsplit_R, hL₀₅R]
        exact cPhaseGate_eq_self_of_inner_subKet_allOnes_eq_zero hR₂T (L₁.phase T) (hkill0 0) _
      have hL₁_erase : L₁.op (singleQubitLayerOp L₀₅
          (circuitInitState false (embedInputState hR₂in ψ₀ (restb b)) α)) =
          (L₁.erase T).op (singleQubitLayerOp L₀₅
            (circuitInitState false (embedInputState hR₂in ψ₀ (restb b)) α)) :=
        L₁.op_eq_erase_of_cPhaseGate_eq_self hgateT_off
      let ψq := subSingleQubitLayerOp (fun p : ({q} : Finset (Fin (1 + n + m))) ↦ L₁₅ p.1)
        (subSingleQubitLayerOp (fun p : ({q} : Finset (Fin (1 + n + m))) ↦ L₀₅ p.1)
          (subKet {q} (fun _ ↦ b)))
      have hψq_norm : ‖ψq‖ = 1 := by simp [ψq, norm_subSingleQubitLayerOp]
      rw [C'.cPhaseQacEval_two, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.comp_apply, LinearMap.comp_apply, hL₁_erase,
        L₂.op_eq_erase_comp hSL₂, LinearMap.comp_apply,
        norm_targetZeroProj_singleQubitLayerOp L₂₅,
        ← LinearMap.comp_apply (singleQubitOp 0 (L₂₅ 0)) (L₂.erase S).op,
        cPhaseLayer_op_comm_singleQubitOp_of_notMem (L₂.erase S) h0_eraseS (L₂₅ 0),
        LinearMap.comp_apply, norm_targetZeroProj_cPhaseLayer_op,
        hsplit_q b, singleQubitLayerOp_ketTensorUniv,
        cPhaseLayer_op_ketTensorUniv_right_of_disjoint hdisj_q hcov_q (L₁.erase T) hdisj_eraseT,
        singleQubitLayerOp_ketTensorUniv,
        cPhaseGate_ketTensorUniv_right hdisj_q hcov_q (L₂.phase S) hS_notq,
        singleQubitOp_ketTensorUniv_right hdisj_q hcov_q ⟨0, h0_notq⟩,
        norm_targetZeroProj_ketTensorUniv_right hdisj_q hcov_q h0_notq]
      change ‖ψq‖ * ‖subTargetZeroProj h0_notq φ₅‖ = _
      rw [hψq_norm, one_mul]
    have hpar_rest : ∀ b : Bool, bitParity (restOutBitstring R₂ (restb b)) = b := by
      intro b
      have hrest_eq : restOutBitstring R₂ (restb b) =
          Function.update rest ⟨q.1 - 1, by omega⟩ b := by
        ext i
        rw [restOutBitstring_apply]
        by_cases hi : (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∈ R₂
        · have hne : i ≠ ⟨q.1 - 1, by omega⟩ := fun h ↦ hqnR₂ (by
            have heq : (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) = q :=
              Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv ⊢; omega)
            rwa [← heq])
          rw [ite_eq_left hi, Function.update_of_ne hne]
        · rw [ite_eq_right hi]
      rw [hrest_eq]
      cases b
      · have h0 : Function.update rest ⟨q.1 - 1, by omega⟩ false = rest :=
          Function.update_eq_self _ _
        rw [h0, bitParity_zeros]
      · exact bitParity_bitFlip ⟨q.1 - 1, by omega⟩ rest |>.trans (by simp [rest])
    have hsub₀ := embedInputState_mem_paritySubspace hR₂in hψ₀par (restb false)
    have hsub₁ := embedInputState_mem_paritySubspace hR₂in hψ₀par (restb true)
    rw [hpar_rest false, Bool.xor_false] at hsub₀
    rw [hpar_rest true, Bool.false_xor] at hsub₁
    obtain ⟨φ₀, hφ₀⟩ := cPhase_alphaComputes_parityBool_pureParity hC' hsub₀
    obtain ⟨φ₁, hφ₁⟩ := cPhase_alphaComputes_parityBool_pureParity hC' hsub₁
    replace hφ₀ : C'.cPhaseQacEval
        (circuitInitState false (embedInputState hR₂in ψ₀ (restb false)) α) =
        ketTensorUniv hdisj0 hcov0 (subKet {0} (fun _ ↦ false)) φ₀ := hφ₀
    replace hφ₁ : C'.cPhaseQacEval
        (circuitInitState false (embedInputState hR₂in ψ₀ (restb true)) α) =
        ketTensorUniv hdisj0 hcov0 (subKet {0} (fun _ ↦ true)) φ₁ := hφ₁
    have hφ₀norm : ‖φ₀‖ = 1 := by
      have hn0 := congrArg norm hφ₀
      rw [C'.norm_cPhaseQacEval, norm_circuitInitState, norm_embedInputState,
        hψ₀norm.norm_eq_one, hαnorm.norm_eq_one, mul_one, norm_ketTensorUniv, norm_subKet,
        one_mul] at hn0
      exact hn0.symm
    have h1 : ‖targetZeroProj (C'.cPhaseQacEval
        (circuitInitState false (embedInputState hR₂in ψ₀ (restb false)) α))‖ = 1 := by
      rw [hφ₀, norm_targetZeroProj_subKet_zero]
      simp [hφ₀norm]
    have h0 : ‖targetZeroProj (C'.cPhaseQacEval
        (circuitInitState false (embedInputState hR₂in ψ₀ (restb true)) α))‖ = 0 := by
      rw [hφ₁, norm_targetZeroProj_subKet_zero]
      simp
    rw [heval_b false] at h1
    rw [heval_b true] at h0
    linarith [h1, h0]

/-- In any depth-$2$ `QACCircuit` weakly computing `parityBool` for $n \ge 3$, no layer-$1$
$\mathrm{CZ}$ gate touches more than two input qubits. -/
theorem qac_layer_one_not_touch_three_inputs {n m : ℕ} (hn : 3 ≤ n)
    (C : QACCircuit 2 (1 + n + m)) (hC : WeaklyComputes C parityBool)
    {T : Finset (Fin (1 + n + m))} (hT : T ∈ (C.czLayers 0).gates) :
    (T.filter (fun q ↦ 1 ≤ q.1 ∧ q.1 < 1 + n)).card ≤ 2 :=
  cPhase_layer_one_not_touch_three_inputs hn C.toCPhaseQACCircuit hC hT
    (by change (-1 : ℂ) ≠ 1; norm_num)

/-- In any depth-$2$ `CPhaseQACCircuit` weakly computing `parityBool` for $n \ge 3$, any nontrivial
($\eta \ne 1$) layer-$1$ gate touching target qubit $0$ touches at most one input qubit. -/
theorem cPhase_layer_one_target_connects_at_most_one_input {n m : ℕ} (hn : 3 ≤ n)
    (C : CPhaseQACCircuit 2 (1 + n + m)) (hC : CPhaseWeaklyComputes C parityBool)
    {T : Finset (Fin (1 + n + m))} (hT : T ∈ (C.cPhaseLayers 0).gates)
    (hT_nontriv : (C.cPhaseLayers 0).phase T ≠ 1) (h0T : (0 : Fin (1 + n + m)) ∈ T) :
    (T.filter (fun q ↦ 1 ≤ q.1 ∧ q.1 < 1 + n)).card ≤ 1 := by
  rcases hC with ⟨α, hαnorm, hcomp⟩
  have hdisj0 : Disjoint ({0} : Finset (Fin (1 + n + m))) (Finset.univ.erase 0) :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase 0 Finset.univ)
  have hcov0 : ({0} : Finset (Fin (1 + n + m))) ∪ Finset.univ.erase 0 = Finset.univ :=
    Finset.insert_erase (Finset.mem_univ 0)
  let C' := C.pruneUnitPhases
  have hC' : CPhaseAlphaComputes C' parityBool α := by
    refine ⟨hαnorm, fun x ↦ ?_⟩
    simpa [C', CPhaseQACCircuit.pruneUnitPhases_cPhaseQacEval] using hcomp x
  let L₀₅ := C'.singleLayers 0
  let L₁ := C'.cPhaseLayers 0
  let L₁₅ := C'.singleLayers 1
  let L₂ := C'.cPhaseLayers 1
  let L₂₅ := C'.singleLayers 2
  have hTL₁ : T ∈ L₁.gates := by
    rw [show L₁ = (C.cPhaseLayers 0).pruneUnitPhases from rfl,
      CPhaseLayer.mem_pruneUnitPhases_gates]
    exact ⟨hT, hT_nontriv⟩
  obtain ⟨⟨S, hSL₂, h0S, hScard, hSη⟩, hnotPass⟩ :=
    cPhase_depth_two_target_gate_and_not_passThrough (by omega : 2 ≤ n) C' ⟨α, hC'⟩
  have h0_eraseS : ∀ G ∈ (L₂.erase S).gates, (0 : Fin (1 + n + m)) ∉ G := fun G hG h0G ↦ by
    rw [CPhaseLayer.mem_erase_gates] at hG
    exact Finset.disjoint_left.mp (L₂.disjoint hG.2 hSL₂ hG.1) h0G h0S
  by_contra hlt
  have h2 : 2 ≤ (T.filter (fun q ↦ 1 ≤ q.1 ∧ q.1 < 1 + n)).card := by omega
  obtain ⟨q₁, hq₁F, q₂, hq₂F, h12⟩ := Finset.one_lt_card.mp h2
  have hq₁T : q₁ ∈ T := (Finset.mem_filter.mp hq₁F).1
  have hq₁_in : 1 ≤ q₁.1 ∧ q₁.1 < 1 + n := (Finset.mem_filter.mp hq₁F).2
  have hq₂T : q₂ ∈ T := (Finset.mem_filter.mp hq₂F).1
  have hq₂_in : 1 ≤ q₂.1 ∧ q₂.1 < 1 + n := (Finset.mem_filter.mp hq₂F).2
  let R : Finset (Fin (1 + n + m)) := {q₁, q₂}
  have hRcard : R.card = 2 := Finset.card_pair h12
  have hRin : ∀ p ∈ R, 1 ≤ p.1 ∧ p.1 < 1 + n := fun p hp ↦ by
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact hq₁_in
    · rw [Finset.mem_singleton.mp hp']; exact hq₂_in
  have hRT : R ⊆ T := fun p hp ↦ by
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact hq₁T
    · rw [Finset.mem_singleton.mp hp']; exact hq₂T
  have h0_notR : (0 : Fin (1 + n + m)) ∉ R := fun h0R ↦ by
    have h1 := (hRin 0 h0R).1
    have h0v : (0 : Fin (1 + n + m)).1 = 0 := rfl
    omega
  let Inputs : Finset (Fin (1 + n + m)) := Finset.univ.filter (fun q ↦ 1 ≤ q.1 ∧ q.1 < 1 + n)
  have hIn_card : Inputs.card = n := by
    have hbij : Inputs.card = (Finset.univ : Finset (Fin n)).card := by
      refine Finset.card_bij
        (fun q hq ↦ ⟨q.1 - 1, have := (Finset.mem_filter.mp hq).2; by omega⟩) ?_ ?_ ?_
      · intro q hq
        exact Finset.mem_univ _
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
  have hq₃_ex : (Inputs \ R).Nonempty := Finset.card_pos.mp (by
    have hsub : R ⊆ Inputs := fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ p, hRin p hp⟩
    rw [Finset.card_sdiff_of_subset hsub, hIn_card, hRcard]
    omega)
  obtain ⟨q₃, hq₃⟩ := hq₃_ex
  have hq₃_in : 1 ≤ q₃.1 ∧ q₃.1 < 1 + n := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq₃).1).2
  have hqnR : q₃ ∉ R := (Finset.mem_sdiff.mp hq₃).2
  let A : Finset (Fin (1 + n + m)) := {0, q₁, q₂}
  let B : Finset (Fin (1 + n + m)) := Finset.univ \ A
  have hdisjAB : Disjoint A B := disjoint_sdiff_self_right
  have hcovAB : A ∪ B = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
  have hRA : R ⊆ A := fun p hp ↦ Finset.mem_insert_of_mem hp
  have hAT : A ⊆ T := fun p hp ↦ by
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact h0T
    · exact hRT hp'
  have h0A : (0 : Fin (1 + n + m)) ∈ A := Finset.mem_insert_self 0 R
  have hA_in : ∀ p ∈ A, p.1 < 1 + n := fun p hp ↦ by
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · dsimp; omega
    · exact (hRin p hp').2
  have hqnA : q₃ ∉ A := fun h ↦ by
    rcases Finset.mem_insert.mp h with h0 | hR
    · have hq1 := hq₃_in.1
      rw [h0] at hq1
      have h0v : (0 : Fin (1 + n + m)).1 = 0 := rfl
      omega
    · exact hqnR hR
  have hdisj_eraseT_A : ∀ G ∈ (L₁.erase T).gates, Disjoint G A := fun G hG ↦ by
    rw [CPhaseLayer.mem_erase_gates] at hG
    exact (L₁.disjoint hG.2 hTL₁ hG.1).mono_right hAT
  have h0_eraseT : ∀ G ∈ (L₁.erase T).gates, (0 : Fin (1 + n + m)) ∉ G := fun G hG ↦
    Finset.disjoint_right.mp (hdisj_eraseT_A G hG) h0A
  let U₀ : Fin 1 → (SubQubitSpace R →ₗ[ℂ] SubQubitSpace R) :=
    fun _ ↦ subSingleQubitLayerOp (fun p : R ↦ L₀₅ p.1)
  have hU₀ : ∀ i ψ, ‖U₀ i ψ‖ = ‖ψ‖ := fun _ ψ ↦ norm_subSingleQubitLayerOp _ ψ
  let η := L₂.phase S
  have hηnorm : ‖η‖ = 1 := L₂.unitary S hSL₂
  let φ0_fixed : SubQubitSpace ({0} : Finset (Fin (1 + n + m))) :=
    subSingleQubitOp ⟨0, Finset.mem_singleton_self 0⟩ (L₁₅ 0)
      (subSingleQubitOp ⟨0, Finset.mem_singleton_self 0⟩ (L₀₅ 0) (subKet {0} (fun _ ↦ false)))
  have hφ0_norm : ‖φ0_fixed‖ = 1 := by simp [φ0_fixed]
  let valDis : ℝ :=
    ‖subTargetZeroProj (Finset.mem_singleton_self (0 : Fin (1 + n + m)))
      (subSingleQubitOp ⟨0, Finset.mem_singleton_self 0⟩ (L₂₅ 0) φ0_fixed)‖
  let valSimp : ℝ :=
    ‖subTargetZeroProj (Finset.mem_singleton_self (0 : Fin (1 + n + m)))
      (subSingleQubitOp ⟨0, Finset.mem_singleton_self 0⟩
        ((L₂₅ 0).gateComp (gatePhase η hηnorm)) φ0_fixed)‖
  have hmid_split0 : ∀ (ψR : SubQubitSpace R) (hψnorm : QuantumInformation.IsNormalizedState ψR)
      (rest : Fin n → Bool) (hkill : ⟪subKet R (fun _ ↦ true), U₀ 0 ψR⟫_ℂ = 0),
      ∃ τ0 : SubQubitSpace (Finset.univ.erase (0 : Fin (1 + n + m))),
        singleQubitLayerOp L₁₅ (L₁.op (singleQubitLayerOp L₀₅
          (circuitInitState false (embedInputState hRin ψR rest) α))) =
          ketTensorUniv hdisj0 hcov0 φ0_fixed τ0 ∧
        ‖τ0‖ = 1 := by
    intro ψR hψnorm rest hkill
    have hsplitR := circuitInitState_embedInputState_split_R hRin ψR rest α
    have hdisjR : Disjoint R (Finset.univ \ R) := disjoint_sdiff_self_right
    have hcovR : R ∪ (Finset.univ \ R) = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ R)
    have hL₀₅R := singleQubitLayerOp_ketTensorUniv hdisjR hcovR L₀₅ ψR
      (circuitInitRestState hRin rest α)
    have hgateT_off : cPhaseGate (L₁.phase T) T (singleQubitLayerOp L₀₅
        (circuitInitState false (embedInputState hRin ψR rest) α)) =
        singleQubitLayerOp L₀₅
          (circuitInitState false (embedInputState hRin ψR rest) α) := by
      rw [hsplitR, hL₀₅R]
      exact cPhaseGate_eq_self_of_inner_subKet_allOnes_eq_zero hRT (L₁.phase T) hkill _
    have hL₁_erase := L₁.op_eq_erase_of_cPhaseGate_eq_self hgateT_off
    have hinit0 := circuitInitState_split_zero false (embedInputState hRin ψR rest) α
    have hnorm0 : ‖circuitInitNonTargetState (embedInputState hRin ψR rest) α‖ = 1 := by
      rw [norm_circuitInitNonTargetState, norm_embedInputState, hψnorm.norm_eq_one,
        hαnorm.norm_eq_one, mul_one]
    let τ0 := eraseZeroSingleLayerOp L₁₅ (eraseZeroCPhaseLayerOp (L₁.erase T)
      (eraseZeroSingleLayerOp L₀₅ (circuitInitNonTargetState (embedInputState hRin ψR rest) α)))
    refine ⟨τ0, ?_, ?_⟩
    · have hc := cPhaseLayer_op_eraseZero_ketTensorUniv hdisj0 hcov0 (L₁.erase T) h0_eraseT
        (subSingleQubitOp ⟨0, Finset.mem_singleton_self 0⟩ (L₀₅ 0) (subKet {0} (fun _ ↦ false)))
        (eraseZeroSingleLayerOp L₀₅ (circuitInitNonTargetState (embedInputState hRin ψR rest) α))
      rw [hL₁_erase, hinit0, singleQubitLayerOp_ketTensorUniv, subSingleQubitLayerOp_singleton 0]
      change singleQubitLayerOp L₁₅ ((L₁.erase T).op (ketTensorUniv hdisj0 hcov0
        (subSingleQubitOp ⟨0, Finset.mem_singleton_self 0⟩ (L₀₅ 0) (subKet {0} (fun _ ↦ false)))
        (eraseZeroSingleLayerOp L₀₅
          (circuitInitNonTargetState (embedInputState hRin ψR rest) α)))) =
        ketTensorUniv hdisj0 hcov0 φ0_fixed τ0
      rw [hc, singleQubitLayerOp_ketTensorUniv, subSingleQubitLayerOp_singleton 0]
      rfl
    · simp [τ0, hnorm0]
  have hmid_splitAB : ∀ (ψR : SubQubitSpace R) (rest : Fin n → Bool)
      (hrestA : ∀ i : Fin n, (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∈ A → rest i = false)
      (hkill : ⟪subKet R (fun _ ↦ true), U₀ 0 ψR⟫_ℂ = 0),
      ∃ (uA : SubQubitSpace A) (φB : SubQubitSpace B),
        uA = subSingleQubitLayerOp (fun p : A ↦ L₁₅ p.1)
          (subSingleQubitLayerOp (fun p : A ↦ L₀₅ p.1)
            (WithLp.toLp 2 fun y : A → Bool ↦
              (if y ⟨0, h0A⟩ = false then (1 : ℂ) else 0) *
                (if ∀ p : A, p.1.1 ≠ 0 → p.1 ∉ R → y p = false then 1 else 0) *
                ψR.ofLp (fun q : R ↦ y ⟨q.1, hRA q.2⟩))) ∧
        φB = subSingleQubitLayerOp (fun p : B ↦ L₁₅ p.1)
          ((L₁.erase T).restrict B (subSingleQubitLayerOp (fun p : B ↦ L₀₅ p.1)
            (WithLp.toLp 2 fun w : B → Bool ↦
              (if ∀ i : Fin n, (hi : (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∉ A) →
                  w ⟨⟨1 + i.1, by omega⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩ = rest i
                then (1 : ℂ) else 0) *
              α.ofLp (fun j : Fin m ↦ w ⟨⟨1 + n + j.1, by omega⟩, Finset.mem_sdiff.mpr
                ⟨Finset.mem_univ _, fun hmem ↦ by
                  have hj := hA_in _ hmem
                  have hval : (⟨1 + n + j.1, by omega⟩ : Fin (1 + n + m)).1 = 1 + n + j.1 := rfl
                  omega⟩⟩)))) ∧
        singleQubitLayerOp L₁₅ (L₁.op (singleQubitLayerOp L₀₅
          (circuitInitState false (embedInputState hRin ψR rest) α))) =
          ketTensorUniv hdisjAB hcovAB uA φB := by
    intro ψR rest hrestA hkill
    obtain ⟨ψA, φB₀, rfl, rfl, hinitAB⟩ :=
      circuitInitState_embedInputState_split_superset hRin hRA hA_in h0A ψR rest hrestA α
    have hsplitR := circuitInitState_embedInputState_split_R hRin ψR rest α
    have hdisjR : Disjoint R (Finset.univ \ R) := disjoint_sdiff_self_right
    have hcovR : R ∪ (Finset.univ \ R) = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ R)
    have hL₀₅R := singleQubitLayerOp_ketTensorUniv hdisjR hcovR L₀₅ ψR
      (circuitInitRestState hRin rest α)
    have hgateT_off : cPhaseGate (L₁.phase T) T (singleQubitLayerOp L₀₅
        (circuitInitState false (embedInputState hRin ψR rest) α)) =
        singleQubitLayerOp L₀₅
          (circuitInitState false (embedInputState hRin ψR rest) α) := by
      rw [hsplitR, hL₀₅R]
      exact cPhaseGate_eq_self_of_inner_subKet_allOnes_eq_zero hRT (L₁.phase T) hkill _
    have hL₁_erase := L₁.op_eq_erase_of_cPhaseGate_eq_self hgateT_off
    refine ⟨_, _, rfl, rfl, ?_⟩
    rw [hL₁_erase, hinitAB, singleQubitLayerOp_ketTensorUniv,
      cPhaseLayer_op_ketTensorUniv_right_of_disjoint hdisjAB hcovAB (L₁.erase T) hdisj_eraseT_A,
      singleQubitLayerOp_ketTensorUniv]
  have hnorm_of_disappears : ∀ {φ : QuantumInformation.QubitSpace (1 + n + m)}
      {τ0 : SubQubitSpace (Finset.univ.erase (0 : Fin (1 + n + m)))}
      (hφ : φ = ketTensorUniv hdisj0 hcov0 φ0_fixed τ0) (hτ : ‖τ0‖ = 1)
      (hdis : CPhaseDisappearsOn η S φ),
      ‖targetZeroProj (singleQubitLayerOp L₂₅ (L₂.op φ))‖ = valDis := by
    intro φ τ0 hφ hτ hdis
    rw [L₂.op_eq_erase_comp hSL₂, LinearMap.comp_apply, show L₂.phase S = η from rfl, hdis,
      norm_targetZeroProj_singleQubitLayerOp L₂₅,
      ← LinearMap.comp_apply (singleQubitOp 0 (L₂₅ 0)) (L₂.erase S).op,
      cPhaseLayer_op_comm_singleQubitOp_of_notMem (L₂.erase S) h0_eraseS (L₂₅ 0),
      LinearMap.comp_apply, norm_targetZeroProj_cPhaseLayer_op, hφ,
      singleQubitOp_ketTensorUniv_left hdisj0 hcov0 ⟨0, Finset.mem_singleton_self 0⟩,
      norm_targetZeroProj_ketTensorUniv_left hdisj0 hcov0 (Finset.mem_singleton_self 0),
      hτ, mul_one]
  have hnorm_of_singleton : ∀ {φ : QuantumInformation.QubitSpace (1 + n + m)}
      {τ0 : SubQubitSpace (Finset.univ.erase (0 : Fin (1 + n + m)))}
      (hφ : φ = ketTensorUniv hdisj0 hcov0 φ0_fixed τ0) (hτ : ‖τ0‖ = 1)
      (hsing : cPhaseGate η S φ = cPhaseGate η {0} φ),
      ‖targetZeroProj (singleQubitLayerOp L₂₅ (L₂.op φ))‖ = valSimp := by
    intro φ τ0 hφ hτ hsing
    rw [L₂.op_eq_erase_comp hSL₂, LinearMap.comp_apply, show L₂.phase S = η from rfl, hsing,
      cPhaseGate_singleton 0 hηnorm, norm_targetZeroProj_singleQubitLayerOp L₂₅,
      ← LinearMap.comp_apply (singleQubitOp 0 (L₂₅ 0)) (L₂.erase S).op,
      cPhaseLayer_op_comm_singleQubitOp_of_notMem (L₂.erase S) h0_eraseS (L₂₅ 0),
      LinearMap.comp_apply, norm_targetZeroProj_cPhaseLayer_op,
      ← LinearMap.comp_apply (singleQubitOp 0 (L₂₅ 0)), singleQubitOp_comp, hφ,
      singleQubitOp_ketTensorUniv_left hdisj0 hcov0 ⟨0, Finset.mem_singleton_self 0⟩,
      norm_targetZeroProj_ketTensorUniv_left hdisj0 hcov0 (Finset.mem_singleton_self 0),
      hτ, mul_one]
  have hbranch : ∀ {φ : QuantumInformation.QubitSpace (1 + n + m)}
      {τ0 out : SubQubitSpace (Finset.univ.erase (0 : Fin (1 + n + m)))} {bout : Bool}
      (hφ : φ = ketTensorUniv hdisj0 hcov0 φ0_fixed τ0)
      (hout : singleQubitLayerOp L₂₅ (L₂.op φ) =
        ketTensorUniv hdisj0 hcov0 (subKet {0} (fun _ ↦ bout)) out),
      CPhaseDisappearsOn η S φ ∨ cPhaseGate η S φ = cPhaseGate η {0} φ := by
    intro φ τ0 out bout hφ hout
    have hsep_in : SeparatesAt {0} (Finset.univ.erase 0) φ :=
      ⟨Finset.singleton_nonempty 0, Finset.nonempty_iff_ne_empty.mpr (by
        intro h
        have hq1 : q₁ ≠ 0 := fun hq ↦ by
          have h1 := hq₁_in.1
          rw [hq] at h1
          have h0v : (0 : Fin (1 + n + m)).1 = 0 := rfl
          omega
        have hm := Finset.mem_erase.mpr ⟨hq1, Finset.mem_univ q₁⟩
        rw [h] at hm
        exact Finset.notMem_empty q₁ hm), hdisj0, hcov0, φ0_fixed, τ0, hφ⟩
    have hsep_out : SeparatesAt {0} (Finset.univ.erase 0) (cPhaseGate η S φ) := by
      have h1 := congrArg (singleQubitLayerOp (fun j ↦ (L₂₅ j).gateAdjoint)) hout
      rw [← LinearMap.comp_apply, singleQubitLayerOp_adjoint_comp, LinearMap.id_apply,
        singleQubitLayerOp_ketTensorUniv] at h1
      have h2 := congrArg (L₂.erase S).adjoint.op h1
      have h0_adj : ∀ G ∈ (L₂.erase S).adjoint.gates, (0 : Fin (1 + n + m)) ∉ G := fun G hG ↦ by
        rw [CPhaseLayer.adjoint_gates] at hG
        exact h0_eraseS G hG
      rw [L₂.op_eq_erase_comp hSL₂, LinearMap.comp_apply,
        ← LinearMap.comp_apply (L₂.erase S).adjoint.op, (L₂.erase S).adjoint_op_comp,
        LinearMap.id_apply, cPhaseLayer_op_eraseZero_ketTensorUniv hdisj0 hcov0 _ h0_adj] at h2
      exact ⟨Finset.singleton_nonempty 0, hsep_in.2.1, hdisj0, hcov0, _, _, h2⟩
    rcases cPhaseGate_simplify_of_separatesAt hSη hsep_in hsep_out with
      hdis | ⟨T_s, hTsS, hTs_sub, hTs_eq⟩
    · exact Or.inl hdis
    · have heqT : cPhaseGate η S φ = cPhaseGate η T_s φ :=
        hTs_eq.elim (fun h ↦ h ▸ rfl) (fun h ↦ h.2.1)
      rcases hTs_sub with hTs0 | hTsE | hTs0 | hTsE
      · by_cases h0Ts : (0 : Fin (1 + n + m)) ∈ T_s
        · have hTeq : T_s = {0} := Finset.eq_singleton_iff_unique_mem.mpr
            ⟨h0Ts, fun y hy ↦ Finset.mem_singleton.mp (hTs0 hy)⟩
          exact Or.inr (hTeq ▸ heqT)
        · exact Or.inl (not_cPhaseSimplifiesTo_of_not_mem_zero L₂ L₂₅ hnotPass hSL₂ h0S hSη
            hout hTsS h0Ts heqT)
      · exact Or.inl (not_cPhaseSimplifiesTo_of_not_mem_zero L₂ L₂₅ hnotPass hSL₂ h0S hSη hout
          hTsS (fun h ↦ Finset.notMem_erase 0 Finset.univ (hTsE h)) heqT)
      · by_cases h0Ts : (0 : Fin (1 + n + m)) ∈ T_s
        · have hTeq : T_s = {0} := Finset.eq_singleton_iff_unique_mem.mpr
            ⟨h0Ts, fun y hy ↦ Finset.mem_singleton.mp (hTs0 hy)⟩
          exact Or.inr (hTeq ▸ heqT)
        · exact Or.inl (not_cPhaseSimplifiesTo_of_not_mem_zero L₂ L₂₅ hnotPass hSL₂ h0S hSη
            hout hTsS h0Ts heqT)
      · exact Or.inl (not_cPhaseSimplifiesTo_of_not_mem_zero L₂ L₂₅ hnotPass hSL₂ h0S hSη hout
          hTsS (fun h ↦ Finset.notMem_erase 0 Finset.univ (hTsE h)) heqT)
  let rest₀ : Fin n → Bool := fun _ ↦ false
  have hrest₀A : ∀ i : Fin n, (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∈ A → rest₀ i = false :=
    fun _ _ ↦ rfl
  have hex_ψ : ∀ b : Bool, ∃ ψR : SubQubitSpace R,
      QuantumInformation.IsNormalizedState ψR ∧
      ψR ∈ subParitySubspace R b ∧
      ⟪subKet R (fun _ ↦ true), U₀ 0 ψR⟫_ℂ = 0 := fun b ↦ by
    obtain ⟨ψR, hnorm, hpar, hk⟩ :=
      exists_subParity_inner_allOnes_eq_zero R (by omega) (by rw [hRcard]; decide) U₀ hU₀ b
    exact ⟨ψR, hnorm, hpar, hk 0⟩
  choose ψR hψnorm hψpar hψkill using hex_ψ
  let φ_mid : Bool → QuantumInformation.QubitSpace (1 + n + m) := fun b ↦
    singleQubitLayerOp L₁₅ (L₁.op (singleQubitLayerOp L₀₅
      (circuitInitState false (embedInputState hRin (ψR b) rest₀) α)))
  have hceval_mid : ∀ b : Bool,
      C'.cPhaseQacEval (circuitInitState false (embedInputState hRin (ψR b) rest₀) α) =
        singleQubitLayerOp L₂₅ (L₂.op (φ_mid b)) := fun b ↦ by
    rw [C'.cPhaseQacEval_two]
    rfl
  have h_out : ∀ b : Bool, ∃ out : SubQubitSpace (Finset.univ.erase (0 : Fin (1 + n + m))),
      singleQubitLayerOp L₂₅ (L₂.op (φ_mid b)) =
        ketTensorUniv hdisj0 hcov0 (subKet {0} (fun _ ↦ b)) out ∧ ‖out‖ = 1 := by
    intro b
    have hsub := embedInputState_mem_paritySubspace hRin (hψpar b) rest₀
    rw [restOutBitstring_false, bitParity_zeros, Bool.xor_false] at hsub
    obtain ⟨out, hout⟩ := cPhase_alphaComputes_parityBool_pureParity hC' hsub
    replace hout : singleQubitLayerOp L₂₅ (L₂.op (φ_mid b)) =
        ketTensorUniv hdisj0 hcov0 (subKet {0} (fun _ ↦ b)) out := by
      rw [← hceval_mid b]; exact hout
    have hnorm : ‖out‖ = 1 := by
      have hn := congrArg norm hout
      rw [← hceval_mid b, C'.norm_cPhaseQacEval, norm_circuitInitState, norm_embedInputState,
        (hψnorm b).norm_eq_one, hαnorm.norm_eq_one, mul_one, norm_ketTensorUniv, norm_subKet,
        one_mul] at hn
      exact hn.symm
    exact ⟨out, hout, hnorm⟩
  have hval_false : ‖targetZeroProj (singleQubitLayerOp L₂₅ (L₂.op (φ_mid false)))‖ = 1 := by
    obtain ⟨out, hout, hnorm⟩ := h_out false
    rw [hout, norm_targetZeroProj_subKet_zero]
    simp [hnorm]
  have hval_true : ‖targetZeroProj (singleQubitLayerOp L₂₅ (L₂.op (φ_mid true)))‖ = 0 := by
    obtain ⟨out, hout, _⟩ := h_out true
    rw [hout, norm_targetZeroProj_subKet_zero]
    simp
  have hdis_ex : ∃ b₀ : Bool, CPhaseDisappearsOn η S (φ_mid b₀) := by
    by_contra hnd
    push Not at hnd
    have hsimp_f : cPhaseGate η S (φ_mid false) = cPhaseGate η {0} (φ_mid false) := by
      obtain ⟨τf, hτf, _⟩ := hmid_split0 (ψR false) (hψnorm false) rest₀ (hψkill false)
      obtain ⟨outf, houtf, _⟩ := h_out false
      exact (hbranch hτf houtf).resolve_left (hnd false)
    have hsimp_t : cPhaseGate η S (φ_mid true) = cPhaseGate η {0} (φ_mid true) := by
      obtain ⟨τt, hτt, _⟩ := hmid_split0 (ψR true) (hψnorm true) rest₀ (hψkill true)
      obtain ⟨outt, houtt, _⟩ := h_out true
      exact (hbranch hτt houtt).resolve_left (hnd true)
    obtain ⟨τf, hτf, hτf_norm⟩ := hmid_split0 (ψR false) (hψnorm false) rest₀ (hψkill false)
    obtain ⟨τt, hτt, hτt_norm⟩ := hmid_split0 (ψR true) (hψnorm true) rest₀ (hψkill true)
    have h1 := hnorm_of_singleton hτf hτf_norm hsimp_f
    have h0 := hnorm_of_singleton hτt hτt_norm hsimp_t
    rw [hval_false] at h1
    rw [hval_true] at h0
    linarith [h1, h0]
  obtain ⟨b₀, hb₀_dis⟩ := hdis_ex
  obtain ⟨uA₀, φB₀, huA₀, hφB₀, hmidAB₀⟩ :=
    hmid_splitAB (ψR b₀) rest₀ hrest₀A (hψkill b₀)
  obtain ⟨uA₁, φB₁, huA₁, hφB₁, hmidAB₁⟩ :=
    hmid_splitAB (ψR (!b₀)) rest₀ hrest₀A (hψkill (!b₀))
  have hφB_eq : φB₁ = φB₀ := hφB₁.trans hφB₀.symm
  have hb₀_disAB : CPhaseDisappearsOn η S (ketTensorUniv hdisjAB hcovAB uA₀ φB₀) := by
    rw [← hmidAB₀]; exact hb₀_dis
  rcases cPhaseGate_no_zero_divisors hdisjAB hcovAB S uA₀ φB₀ hb₀_disAB with hforB | hforA
  · let iq₃ : Fin n := ⟨q₃.1 - 1, by omega⟩
    have hq₃_eq : (⟨1 + iq₃.1, by omega⟩ : Fin (1 + n + m)) = q₃ := Fin.ext (by dsimp [iq₃]; omega)
    let rest₁ : Fin n → Bool := Function.update rest₀ iq₃ true
    have hrest₁A : ∀ i : Fin n, (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∈ A → rest₁ i = false :=
      fun i hiA ↦ by
        have hne : i ≠ iq₃ := fun h ↦ by subst h; exact hqnA (hq₃_eq ▸ hiA)
        exact Function.update_of_ne hne true rest₀
    obtain ⟨uA', φB', huA', _, hmidAB'⟩ := hmid_splitAB (ψR b₀) rest₁ hrest₁A (hψkill b₀)
    have huA_eq : uA' = uA₀ := huA'.trans huA₀.symm
    let φ_mid' := singleQubitLayerOp L₁₅ (L₁.op (singleQubitLayerOp L₀₅
      (circuitInitState false (embedInputState hRin (ψR b₀) rest₁) α)))
    have hdis_mid' : CPhaseDisappearsOn η S φ_mid' := by
      change CPhaseDisappearsOn η S (singleQubitLayerOp L₁₅ (L₁.op (singleQubitLayerOp L₀₅
        (circuitInitState false (embedInputState hRin (ψR b₀) rest₁) α))))
      rw [hmidAB', huA_eq]
      exact hforB _
    have hval_b₀ : ‖targetZeroProj (singleQubitLayerOp L₂₅ (L₂.op (φ_mid b₀)))‖ = valDis := by
      obtain ⟨τ, hτ, hτn⟩ := hmid_split0 (ψR b₀) (hψnorm b₀) rest₀ (hψkill b₀)
      exact hnorm_of_disappears hτ hτn hb₀_dis
    have hval_mid' : ‖targetZeroProj (singleQubitLayerOp L₂₅ (L₂.op φ_mid'))‖ = valDis := by
      obtain ⟨τ', hτ', hτ'n⟩ := hmid_split0 (ψR b₀) (hψnorm b₀) rest₁ (hψkill b₀)
      exact hnorm_of_disappears hτ' hτ'n hdis_mid'
    have hpar_rest₁ : bitParity (restOutBitstring R rest₁) = true := by
      have heq : restOutBitstring R rest₁ = QuantumInformation.bitFlip iq₃ rest₀ := by
        ext i
        rw [restOutBitstring_apply]
        by_cases hi : (⟨1 + i.1, by omega⟩ : Fin (1 + n + m)) ∈ R
        · have hne : i ≠ iq₃ := fun h ↦ by subst h; exact hqnR (hq₃_eq ▸ hi)
          simp [hi, QuantumInformation.bitFlip_ne rest₀ hne, rest₀]
        · rw [ite_eq_right hi]
          by_cases hii : i = iq₃
          · subst hii; simp [rest₁, rest₀]
          · simp [rest₁, Function.update_of_ne hii, QuantumInformation.bitFlip_ne rest₀ hii]
      rw [heq, bitParity_bitFlip, bitParity_zeros]
      rfl
    have hsub₁ := embedInputState_mem_paritySubspace hRin (hψpar b₀) rest₁
    rw [hpar_rest₁, Bool.xor_true] at hsub₁
    obtain ⟨out', hout'⟩ := cPhase_alphaComputes_parityBool_pureParity hC' hsub₁
    replace hout' : C'.cPhaseQacEval (circuitInitState false
        (embedInputState hRin (ψR b₀) rest₁) α) =
        ketTensorUniv hdisj0 hcov0 (subKet {0} (fun _ ↦ !b₀)) out' := hout'
    have hnorm_out' : ‖out'‖ = 1 := by
      have hn := congrArg norm hout'
      rw [C'.norm_cPhaseQacEval, norm_circuitInitState, norm_embedInputState,
        (hψnorm b₀).norm_eq_one, hαnorm.norm_eq_one, mul_one, norm_ketTensorUniv, norm_subKet,
        one_mul] at hn
      exact hn.symm
    have hev' : singleQubitLayerOp L₂₅ (L₂.op φ_mid') =
        ketTensorUniv hdisj0 hcov0 (subKet {0} (fun _ ↦ !b₀)) out' := by
      rw [← show C'.cPhaseQacEval (circuitInitState false
          (embedInputState hRin (ψR b₀) rest₁) α) = singleQubitLayerOp L₂₅ (L₂.op φ_mid') from by
        rw [C'.cPhaseQacEval_two]; rfl]
      exact hout'
    have hnorm' : ‖targetZeroProj (singleQubitLayerOp L₂₅ (L₂.op φ_mid'))‖ =
        if (!b₀) = false then 1 else 0 := by
      rw [hev', norm_targetZeroProj_subKet_zero]
      simp [hnorm_out']
    cases hb : b₀
    · simp only [hb] at hval_b₀ hnorm'
      rw [hval_false] at hval_b₀
      have h0' : (if (!false) = false then (1 : ℝ) else 0) = 0 := ite_eq_right (by decide)
      rw [h0', hval_mid'] at hnorm'
      linarith [hval_b₀, hnorm']
    · simp only [hb] at hval_b₀ hnorm'
      rw [hval_true] at hval_b₀
      have h1' : (if (!true) = false then (1 : ℝ) else 0) = 1 := ite_eq_left (by decide)
      rw [h1', hval_mid'] at hnorm'
      linarith [hval_b₀, hnorm']
  · have hdis_flip : CPhaseDisappearsOn η S (φ_mid (!b₀)) := by
      change CPhaseDisappearsOn η S (singleQubitLayerOp L₁₅ (L₁.op (singleQubitLayerOp L₀₅
        (circuitInitState false (embedInputState hRin (ψR (!b₀)) rest₀) α))))
      rw [hmidAB₁, hφB_eq]
      exact hforA _
    have hval_b₀ : ‖targetZeroProj (singleQubitLayerOp L₂₅ (L₂.op (φ_mid b₀)))‖ = valDis := by
      obtain ⟨τ, hτ, hτn⟩ := hmid_split0 (ψR b₀) (hψnorm b₀) rest₀ (hψkill b₀)
      exact hnorm_of_disappears hτ hτn hb₀_dis
    have hval_nb₀ :
        ‖targetZeroProj (singleQubitLayerOp L₂₅ (L₂.op (φ_mid (!b₀))))‖ = valDis := by
      obtain ⟨τ', hτ', hτ'n⟩ := hmid_split0 (ψR (!b₀)) (hψnorm (!b₀)) rest₀ (hψkill (!b₀))
      exact hnorm_of_disappears hτ' hτ'n hdis_flip
    cases hb : b₀ <;> simp only [hb, Bool.not_false, Bool.not_true] at hval_b₀ hval_nb₀
    · rw [hval_false] at hval_b₀; rw [hval_true] at hval_nb₀; linarith [hval_b₀, hval_nb₀]
    · rw [hval_true] at hval_b₀; rw [hval_false] at hval_nb₀; linarith [hval_b₀, hval_nb₀]

/-- In any depth-$2$ `QACCircuit` weakly computing `parityBool` for $n \ge 3$, $G_0^{(1)}$ can
touch at most one input qubit. -/
theorem qac_layer_one_target_connects_at_most_one_input {n m : ℕ} (hn : 3 ≤ n)
    (C : QACCircuit 2 (1 + n + m)) (hC : WeaklyComputes C parityBool)
    {T : Finset (Fin (1 + n + m))} (hT : T ∈ (C.czLayers 0).gates)
    (h0T : (0 : Fin (1 + n + m)) ∈ T) :
    (T.filter (fun q ↦ 1 ≤ q.1 ∧ q.1 < 1 + n)).card ≤ 1 :=
  cPhase_layer_one_target_connects_at_most_one_input hn C.toCPhaseQACCircuit hC hT
    (by change (-1 : ℂ) ≠ 1; norm_num) h0T

end LayerOneConnectivity

end Papers.arxiv_2504_06433

