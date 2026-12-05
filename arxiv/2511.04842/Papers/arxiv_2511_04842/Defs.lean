module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Zhang, Yuntao Liu, "Security
   Evaluation of Quantum Circuit Split Compilation under an Oracle-Guided Attack",
   arXiv:2511.04842, https://arxiv.org/abs/2511.04842. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import CslibFrontier.Foundations.Quantum.DensityMatrix.NoCloning
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure

/-!
# Split Compilation Model, Product States, Entanglement Blocks, and Fidelity

Core mathematical definitions for `arXiv:2511.04842` ("Security Evaluation of Quantum Circuit Split
Compilation under an Oracle-Guided Attack" by Hongyu Zhang and Yuntao Liu), built on the canonical
quantum circuit, density-matrix, and fidelity APIs from `CslibFrontier` and `Mathlib`.

## Main definitions

- `placedGateAdjoint`, `circuitInverse`: unitary adjoint of a placed gate and reversal of a quantum
  circuit (§2.1, `main.tex:182`).
- `wirePermMatrix`, `wirePermEval`: unitary wire-relabeling operator induced by a permutation
  `π : Equiv.Perm (Fin m)`.
- `SplitCircuit`: an `m`-qubit quantum circuit split into `split1` (`S₁`), `split2` (`S₂`), and a
  hidden cross-split wire permutation `wiring` (§3–§4.1, `main.tex:208–229`), with `oracle`,
  `reconstruct`, and `FunctionallyEquivalent`.
- `productState`, `subsetSplitEquiv`, `reindexStateEquiv`: product states on `m` qubits and
  subsystem bipartition along any subset `B : Finset (Fin m)` (§4.2.2, `main.tex:259–260`).
- `pureFidelity`, `mixedFidelity`, `reducedStateCompl`, `reducedStateOn`: squared pure-state and
  Uhlmann density-matrix fidelity and reduced states obtained by tracing out a qubit block
  (§4.2.4, `main.tex:272`, Algorithm 1 `main.tex:347, 354`).
- `entanglementGraph`, `qubitBlocks`, `blockCount`, `IsBlockClosed`: entanglement-relation graph of
  Split 2 and its partition into disjoint qubit blocks `B^b_i` (§4.2.1, `main.tex:246–248`).

## Main results

- `circuitInverse_append`, `circuitInverse_matrix`, `eval_circuitInverse_left`: exact quantum
  circuit reversibility `(C ++ D)⁻¹ = D⁻¹ ++ C⁻¹` and `C.eval (C⁻¹.eval ψ) = ψ`.
- `functionallyEquivalent_iff_eq`: full unitary functional equivalence uniquely determines the
  hidden wiring `σ = S.wiring`.
- `mixedFidelity_pureState`: on pure states, squared Uhlmann fidelity coincides with
  `‖inner ℂ ψ φ‖ ^ 2`.
- `sum_blockCount_mul`, `isBlockClosed_of_mem_qubitBlocks`: qubit blocks partition `Fin m` with
  `∑ b ∈ Icc 1 m, blockCount C b * b = m` and every block is closed under all gates of `C`.
-/

public section

namespace Papers.arxiv_2511_04842

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder

/-! ### Quantum circuit reversal (§2.1, `main.tex:182`) -/

/-- The unitary adjoint (inverse) of a placed quantum gate on the same wires. -/
noncomputable def placedGateAdjoint {m : ℕ} (g : PlacedGate m) : PlacedGate m where
  arity := g.arity
  gate := star g.gate
  wires := g.wires

/-- The matrix of `placedGateAdjoint g` is the adjoint (inverse) of `g.matrix`. -/
theorem placedGateAdjoint_matrix {m : ℕ} (g : PlacedGate m) :
    (placedGateAdjoint g).matrix = star g.matrix := by
  apply Subtype.ext
  ext y x
  change ((placedGateAdjoint g).matrix : Matrix _ _ ℂ) y x =
    (star (g.matrix : Matrix _ _ ℂ)) y x
  rw [Matrix.star_eq_conjTranspose, conjTranspose_apply, placedGateAdjoint,
    PlacedGate.matrix_apply, PlacedGate.matrix_apply]
  by_cases h₁ : ∀ j, (¬∃ i, g.wires i = j) → y j = x j
  · have h₂ : ∀ j, (¬∃ i, g.wires i = j) → x j = y j := fun j hj => (h₁ j hj).symm
    rw [ite_eq_left_iff.mpr fun hn => absurd h₁ hn,
      ite_eq_left_iff.mpr fun hn => absurd h₂ hn]
    change (star (g.gate : Matrix _ _ ℂ)) (y ∘ g.wires) (x ∘ g.wires) =
      star ((g.gate : Matrix _ _ ℂ) (x ∘ g.wires) (y ∘ g.wires))
    rw [Matrix.star_eq_conjTranspose, conjTranspose_apply]
  · have h₂ : ¬∀ j, (¬∃ i, g.wires i = j) → x j = y j :=
      fun h => h₁ fun j hj => (h j hj).symm
    rw [ite_eq_right_iff.mpr fun h => absurd h h₁,
      ite_eq_right_iff.mpr fun h => absurd h h₂, star_zero]

/-- The reverse (adjoint) quantum circuit obtained by reversing gate order and taking each gate's
unitary adjoint (§2.1, `main.tex:182`). -/
noncomputable def circuitInverse {m : ℕ} (C : Circuit m) : Circuit m :=
  (C.map placedGateAdjoint).reverse

/-- Reversing the empty circuit yields the empty circuit. -/
@[simp] theorem circuitInverse_nil {m : ℕ} : circuitInverse ([] : Circuit m) = [] := by
  rfl

/-- Reversing `g :: C` applies `C⁻¹` followed by `g†`. -/
@[simp] theorem circuitInverse_cons {m : ℕ} (g : PlacedGate m) (C : Circuit m) :
    circuitInverse (g :: C) = circuitInverse C ++ [placedGateAdjoint g] := by
  simp [circuitInverse]

/-- Reversing a concatenation `C ++ D` applies `D⁻¹` first and then `C⁻¹` (§2.1, `main.tex:182`). -/
@[simp] theorem circuitInverse_append {m : ℕ} (C D : Circuit m) :
    circuitInverse (C ++ D) = circuitInverse D ++ circuitInverse C := by
  simp [circuitInverse]

/-- The unitary matrix of `circuitInverse C` is the adjoint of `C.matrix`. -/
theorem circuitInverse_matrix {m : ℕ} (C : Circuit m) :
    (circuitInverse C).matrix = star C.matrix := by
  induction C with
  | nil => simp
  | cons g C ih =>
    simp [circuitInverse_cons, Circuit.matrix_append, ih, placedGateAdjoint_matrix]

/-- Applying `C` after `circuitInverse C` restores the target intermediate state (§4.2.2,
`main.tex:260`). -/
theorem eval_circuitInverse_left {m : ℕ} (C : Circuit m) (ψ : Qubits m) :
    C.eval ((circuitInverse C).eval ψ) = ψ := by
  rw [Circuit.eval, Circuit.eval, ← unitaryEquiv_mul, circuitInverse_matrix]
  have hmul : C.matrix * star C.matrix = 1 := Subtype.ext (Unitary.coe_mul_star_self C.matrix)
  rw [hmul, unitaryEquiv_one]

/-- Applying `circuitInverse C` after `C` restores the initial state. -/
theorem eval_circuitInverse_right {m : ℕ} (C : Circuit m) (ψ : Qubits m) :
    (circuitInverse C).eval (C.eval ψ) = ψ := by
  rw [Circuit.eval, Circuit.eval, ← unitaryEquiv_mul, circuitInverse_matrix]
  have hmul : star C.matrix * C.matrix = 1 := Subtype.ext (Unitary.coe_star_mul_self C.matrix)
  rw [hmul, unitaryEquiv_one]

/-! ### Wire permutations and split compilation model (§2.2, §3, §4.1, §5.2) -/

/-- The bijection on computational basis bitstrings induced by routing Split-1 qubit `j` to
Split-2 qubit `π j`: the bit on Split-2 wire `q` comes from Split-1 wire `π⁻¹ q`. -/
def permStateEquiv {m : ℕ} (π : Equiv.Perm (Fin m)) : (Fin m → Bool) ≃ (Fin m → Bool) where
  toFun x := x ∘ π.symm
  invFun y := y ∘ π
  left_inv x := by ext j; simp
  right_inv y := by ext q; simp

/-- The unitary permutation matrix on `m` qubits routing wire `j` to wire `π j`. -/
noncomputable def wirePermMatrix {m : ℕ} (π : Equiv.Perm (Fin m)) :
    unitaryGroup (Fin m → Bool) ℂ :=
  Gate.ofPerm (permStateEquiv π)

/-- Matrix entries of `wirePermMatrix π`. -/
theorem wirePermMatrix_apply {m : ℕ} (π : Equiv.Perm (Fin m)) (y x : Fin m → Bool) :
    (wirePermMatrix π : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) y x =
      if y = x ∘ π.symm then 1 else 0 :=
  Gate.ofPerm_apply (permStateEquiv π) y x

/-- The unitary action of `wirePermMatrix π` on `Qubits m`. -/
noncomputable def wirePermEval {m : ℕ} (π : Equiv.Perm (Fin m)) :
    Qubits m ≃ₗᵢ[ℂ] Qubits m :=
  unitaryEquiv (wirePermMatrix π)

/-- Evaluating `wirePermEval π` on a state `ψ` permutes amplitudes according to `π`. -/
theorem wirePermEval_apply {m : ℕ} (π : Equiv.Perm (Fin m)) (ψ : Qubits m) (y : Fin m → Bool) :
    (wirePermEval π ψ).ofLp y = ψ.ofLp (y ∘ π) := by
  simp only [wirePermEval, unitaryEquiv_apply, mulVec, dotProduct, wirePermMatrix_apply]
  have hcond : ∀ x : Fin m → Bool, (y = x ∘ π.symm) ↔ (x = y ∘ π) := fun x => by
    constructor
    · intro h; ext j; simp [h]
    · intro h; ext q; simp [h]
  simp [hcond]

/-- `wirePermEval π` maps basis state `|x⟩` to `|x ∘ π⁻¹⟩`. -/
theorem wirePermEval_ket {m : ℕ} (π : Equiv.Perm (Fin m)) (x : Fin m → Bool) :
    wirePermEval π (ket x) = ket (x ∘ π.symm) := by
  ext y
  rw [wirePermEval_apply, ket_apply, ket_apply]
  have h : (y ∘ π = x) ↔ (y = x ∘ π.symm) := by
    constructor
    · intro h; ext q; simp [← h]
    · intro h; ext j; simp [h]
  simp [h]

/-- The identity permutation induces the identity unitary matrix. -/
@[simp] theorem wirePermMatrix_one {m : ℕ} : wirePermMatrix (1 : Equiv.Perm (Fin m)) = 1 := by
  apply Subtype.ext
  ext y x
  rw [wirePermMatrix_apply]
  have h1 : x ∘ (1 : Equiv.Perm (Fin m)).symm = x := rfl
  rw [h1]
  simp [Matrix.one_apply]

/-- The identity wire permutation acts as the identity on quantum states. -/
@[simp] theorem wirePermEval_one {m : ℕ} (ψ : Qubits m) :
    wirePermEval (1 : Equiv.Perm (Fin m)) ψ = ψ := by
  simp [wirePermEval]

/-- Wire permutation matrices respect composition of permutations. -/
theorem wirePermMatrix_mul {m : ℕ} (π₂ π₁ : Equiv.Perm (Fin m)) :
    wirePermMatrix (π₂ * π₁) = wirePermMatrix π₂ * wirePermMatrix π₁ := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, wirePermMatrix_apply]
  have hsum :
      ∑ z : Fin m → Bool, (if y = z ∘ π₂.symm then (1 : ℂ) else 0) *
          (if z = x ∘ π₁.symm then 1 else 0) =
        if y = (x ∘ π₁.symm) ∘ π₂.symm then 1 else 0 := by
    rw [Finset.sum_eq_single (x ∘ π₁.symm)]
    · simp
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]
  have hcomp : (x ∘ π₁.symm) ∘ π₂.symm = x ∘ (π₂ * π₁).symm := by
    ext q
    rfl
  rw [hcomp]

/-- Distinct wire permutations yield distinct unitary matrices. -/
theorem wirePermMatrix_injective {m : ℕ} :
    Function.Injective (wirePermMatrix (m := m)) := by
  intro π₁ π₂ h
  apply Equiv.ext
  intro j
  let x : Fin m → Bool := fun k => decide (k = j)
  have hket : wirePermEval π₁ (ket x) = wirePermEval π₂ (ket x) := by
    simp [wirePermEval, h]
  rw [wirePermEval_ket, wirePermEval_ket] at hket
  have heq : x ∘ π₁.symm = x ∘ π₂.symm := by
    by_contra hne
    have hket1 : (ket (x ∘ π₁.symm)).ofLp (x ∘ π₁.symm) = 1 := by simp [ket_apply]
    have hket2 : (ket (x ∘ π₂.symm)).ofLp (x ∘ π₁.symm) = 1 := by
      rw [← congrArg (fun ψ : Qubits m => ψ.ofLp (x ∘ π₁.symm)) hket, hket1]
    rw [ket_apply] at hket2
    simp [hne] at hket2
  have hfun : (x ∘ π₁.symm) (π₁ j) = (x ∘ π₂.symm) (π₁ j) := congrFun heq (π₁ j)
  have hx : x (π₂.symm (π₁ j)) = true := by
    simpa [x] using hfun.symm
  have hj : π₂.symm (π₁ j) = j := by
    simpa [x] using hx
  exact (Equiv.symm_apply_eq π₂).mp hj

/-- A two-part split-compiled `m`-qubit quantum circuit consisting of known partitions `split1`
(`S₁`) and `split2` (`S₂`) connected by an unknown wire permutation `wiring` (`π`)
(§3–§4.1, `main.tex:208–229`). -/
@[ext]
structure SplitCircuit (m : ℕ) where
  /-- First partition `S₁` (layers `1, …, L - n`), with known qubit ordering. -/
  split1 : Circuit m
  /-- Second partition `S₂` (layers `L - n + 1, …, L`), with known gate sequence. -/
  split2 : Circuit m
  /-- Hidden bijection mapping Split-1 output qubit `j` to Split-2 input qubit `wiring j`. -/
  wiring : Equiv.Perm (Fin m)

namespace SplitCircuit

/-- The unitary matrix `U_{S₂} P_π U_{S₁}` of the true deployed circuit oracle. -/
noncomputable def oracleMatrix {m : ℕ} (S : SplitCircuit m) : unitaryGroup (Fin m → Bool) ℂ :=
  S.split2.matrix * wirePermMatrix S.wiring * S.split1.matrix

/-- The ideal black-box quantum oracle `O = S₂ ∘ P_π ∘ S₁` (§3, `main.tex:209`). -/
noncomputable def oracle {m : ℕ} (S : SplitCircuit m) : Qubits m ≃ₗᵢ[ℂ] Qubits m :=
  S.split1.eval.trans ((wirePermEval S.wiring).trans S.split2.eval)

/-- The candidate reconstructed circuit `C⋆(σ) = S₂ ∘ P_σ ∘ S₁` for a proposed wiring `σ`
(§4.1, `main.tex:229`). -/
noncomputable def reconstruct {m : ℕ} (S : SplitCircuit m) (σ : Equiv.Perm (Fin m)) :
    Qubits m ≃ₗᵢ[ℂ] Qubits m :=
  S.split1.eval.trans ((wirePermEval σ).trans S.split2.eval)

/-- Evaluating `S.oracle` matches `unitaryEquiv S.oracleMatrix`. -/
theorem oracle_eq_unitaryEquiv {m : ℕ} (S : SplitCircuit m) (ψ : Qubits m) :
    S.oracle ψ = unitaryEquiv S.oracleMatrix ψ := by
  simp [oracle, oracleMatrix, Circuit.eval, wirePermEval, unitaryEquiv_mul]

/-- Evaluating `S.oracle` applies `split1`, then `wirePermEval S.wiring`, then `split2`. -/
theorem oracle_apply {m : ℕ} (S : SplitCircuit m) (ψ : Qubits m) :
    S.oracle ψ = S.split2.eval (wirePermEval S.wiring (S.split1.eval ψ)) := by
  rfl

/-- The candidate reconstruction at the true wiring equals the oracle. -/
theorem reconstruct_wiring {m : ℕ} (S : SplitCircuit m) :
    S.reconstruct S.wiring = S.oracle := by
  rfl

/-- Applying `S.oracle` to `S₁⁻¹ |Φ⟩` directly feeds `P_π |Φ⟩` into `S₂` (§4.2.2,
`main.tex:260–262`). -/
theorem oracle_apply_inverse {m : ℕ} (S : SplitCircuit m) (Φ : Qubits m) :
    S.oracle ((circuitInverse S.split1).eval Φ) = S.split2.eval (wirePermEval S.wiring Φ) := by
  simp [oracle, eval_circuitInverse_left]

/-- Applying `S.reconstruct σ` to `S₁⁻¹ |Φ⟩` directly feeds `P_σ |Φ⟩` into `S₂`. -/
theorem reconstruct_apply_inverse {m : ℕ} (S : SplitCircuit m) (σ : Equiv.Perm (Fin m))
    (Φ : Qubits m) :
    S.reconstruct σ ((circuitInverse S.split1).eval Φ) = S.split2.eval (wirePermEval σ Φ) := by
  simp [reconstruct, eval_circuitInverse_left]

/-- Exact functional equivalence between the reconstructed circuit `C⋆(σ)` and the oracle `O`
(§4.2, `main.tex:242`). -/
def FunctionallyEquivalent {m : ℕ} (S : SplitCircuit m) (σ : Equiv.Perm (Fin m)) : Prop :=
  ∀ ψ : Qubits m, S.reconstruct σ ψ = S.oracle ψ

/-- Functional equivalence restricted to a set `I` of queried input states (indistinguishability
equivalence class under query I/O, §4.2, `main.tex:242, 371`). -/
def EquivalentOn {m : ℕ} (S : SplitCircuit m) (I : Set (Qubits m)) (σ : Equiv.Perm (Fin m)) :
    Prop :=
  ∀ ψ ∈ I, S.reconstruct σ ψ = S.oracle ψ

/-- Because quantum circuits are unitary (invertible), exact functional equivalence across all
input states uniquely determines the hidden cross-split wire permutation `σ = S.wiring`. -/
theorem functionallyEquivalent_iff_eq {m : ℕ} (S : SplitCircuit m) (σ : Equiv.Perm (Fin m)) :
    S.FunctionallyEquivalent σ ↔ σ = S.wiring := by
  constructor
  · intro h
    apply wirePermMatrix_injective
    apply Subtype.ext
    ext y x
    have hψ := h ((circuitInverse S.split1).eval (ket x))
    rw [reconstruct_apply_inverse, oracle_apply_inverse] at hψ
    have hperm : wirePermEval σ (ket x) = wirePermEval S.wiring (ket x) :=
      S.split2.eval.injective hψ
    have hval := congrArg (fun ψ : Qubits m => ψ.ofLp y) hperm
    simpa [wirePermEval, unitaryEquiv_apply, mulVec, dotProduct, ket_apply] using hval
  · intro h ψ
    rw [h, reconstruct_wiring]

end SplitCircuit

/-- Layers `1, …, L - n` assigned to Split 1 when splitting a layered circuit of depth `L` so that
Split 2 retains the final `n` layers (§5.2, `main.tex:420`). -/
def split1Layers {m : ℕ} (layers : List (Circuit m)) (n : ℕ) : Circuit m :=
  (layers.take (layers.length - n)).flatten

/-- Final `n` layers `L - n + 1, …, L` assigned to Split 2 (§5.2, `main.tex:420`). -/
def split2Layers {m : ℕ} (layers : List (Circuit m)) (n : ℕ) : Circuit m :=
  (layers.drop (layers.length - n)).flatten

/-- Characterization of gates appearing in `split2Layers`. -/
theorem mem_split2Layers_iff {m : ℕ} (layers : List (Circuit m)) (n : ℕ) (g : PlacedGate m) :
    g ∈ split2Layers layers n ↔ ∃ layer ∈ layers.drop (layers.length - n), g ∈ layer := by
  simp [split2Layers]

/-- Concatenating `split1Layers` and `split2Layers` reproduces the full layered circuit. -/
theorem split1Layers_append_split2Layers {m : ℕ} (layers : List (Circuit m)) (n : ℕ) :
    split1Layers layers n ++ split2Layers layers n = layers.flatten := by
  rw [split1Layers, split2Layers, ← List.flatten_append, List.take_append_drop]

/-! ### Product states and subsystem bipartition (§4.2.2, `main.tex:259–260`) -/

/-- A single-qubit state vector in `ℂ²`, indexed by `Bool` (`false ↦ |0⟩`, `true ↦ |1⟩`). -/
abbrev QubitState := EuclideanSpace ℂ Bool

/-- The `m`-qubit product state `|φ₀, φ₁, …, φ_{m-1}⟩ = ⨂ⱼ |φⱼ⟩` (§4.2.2, `main.tex:259`). -/
noncomputable def productState {m : ℕ} (φ : Fin m → QubitState) : Qubits m :=
  WithLp.toLp 2 fun x : Fin m → Bool => ∏ j : Fin m, (φ j).ofLp (x j)

/-- Amplitude of `productState φ` at computational basis string `x`. -/
theorem productState_apply {m : ℕ} (φ : Fin m → QubitState) (x : Fin m → Bool) :
    (productState φ).ofLp x = ∏ j : Fin m, (φ j).ofLp (x j) := by
  rfl

/-- A product of computational basis states `|xⱼ⟩` is the `m`-qubit basis state `|x⟩`. -/
theorem productState_ket {m : ℕ} (x : Fin m → Bool) :
    productState (fun j => ket (x j)) = ket x := by
  ext y
  rw [productState_apply, ket_apply]
  by_cases h : y = x
  · subst h
    simp [ket_apply]
  · rw [ite_eq_right_iff.mpr (fun h' => absurd h' h)]
    have hex : ∃ j, y j ≠ x j := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [ket_apply, hj])

/-- Inner product of two `m`-qubit product states factorizes over the `m` qubits. -/
theorem inner_productState {m : ℕ} (φ ψ : Fin m → QubitState) :
    inner ℂ (productState φ) (productState ψ) = ∏ j : Fin m, inner ℂ (φ j) (ψ j) := by
  rw [PiLp.inner_apply]
  simp only [productState_apply, RCLike.inner_apply, ← Complex.star_def, star_prod]
  have hterm : ∀ x : Fin m → Bool,
      (∏ j : Fin m, (ψ j).ofLp (x j)) * (∏ j : Fin m, star ((φ j).ofLp (x j))) =
        ∏ j : Fin m, (ψ j).ofLp (x j) * star ((φ j).ofLp (x j)) := fun x => by
    rw [← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun j b => (ψ j).ofLp b * star ((φ j).ofLp b))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, Complex.star_def]

/-- Norm of an `m`-qubit product state is the product of single-qubit norms. -/
theorem norm_productState {m : ℕ} (φ : Fin m → QubitState) :
    ‖productState φ‖ = ∏ j : Fin m, ‖φ j‖ := by
  have hsq : ‖productState φ‖ ^ 2 = (∏ j : Fin m, ‖φ j‖) ^ 2 := by
    have hre : ‖productState φ‖ ^ 2 = (inner ℂ (productState φ) (productState φ)).re :=
      (inner_self_eq_norm_sq (𝕜 := ℂ) (productState φ)).symm
    rw [hre, inner_productState]
    have hreal : ∀ j : Fin m, inner ℂ (φ j) (φ j) = ((‖φ j‖ ^ 2 : ℝ) : ℂ) := fun j => by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      simp
    simp_rw [hreal, ← Complex.ofReal_prod, Complex.ofReal_re, Finset.prod_pow]
  have h1 : 0 ≤ ‖productState φ‖ := norm_nonneg _
  have h2 : 0 ≤ ∏ j : Fin m, ‖φ j‖ := Finset.prod_nonneg fun j _ => norm_nonneg _
  nlinarith

/-- A product of unit single-qubit states has unit norm. -/
theorem norm_productState_eq_one {m : ℕ} {φ : Fin m → QubitState} (hφ : ∀ j, ‖φ j‖ = 1) :
    ‖productState φ‖ = 1 := by
  rw [norm_productState]
  simp [hφ]

/-- Wire permutation `π` acts on a product state by permuting its single-qubit factors. -/
theorem wirePermEval_productState {m : ℕ} (π : Equiv.Perm (Fin m)) (φ : Fin m → QubitState) :
    wirePermEval π (productState φ) = productState (φ ∘ π.symm) := by
  ext y
  rw [wirePermEval_apply, productState_apply, productState_apply]
  exact (Equiv.prod_comp π.symm fun j => (φ j).ofLp (y (π j))).symm.trans
    (Finset.prod_congr rfl fun q _ => by simp)

/-- Product state restricted to a predicate `p` on qubit wires. -/
noncomputable def subProductState {m : ℕ} (p : Fin m → Prop) [DecidablePred p]
    (φ : Fin m → QubitState) : EuclideanSpace ℂ ({j : Fin m // p j} → Bool) :=
  WithLp.toLp 2 fun x => ∏ j : {j : Fin m // p j}, (φ j.1).ofLp (x j)

/-- Amplitude of `subProductState p φ` at bitstring `x`. -/
theorem subProductState_apply {m : ℕ} (p : Fin m → Prop) [DecidablePred p]
    (φ : Fin m → QubitState) (x : {j : Fin m // p j} → Bool) :
    (subProductState p φ).ofLp x = ∏ j : {j : Fin m // p j}, (φ j.1).ofLp (x j) := by
  rfl

/-- Inner product of restricted product states factorizes over `{j // p j}`. -/
theorem inner_subProductState {m : ℕ} (p : Fin m → Prop) [DecidablePred p]
    (φ ψ : Fin m → QubitState) :
    inner ℂ (subProductState p φ) (subProductState p ψ) =
      ∏ j : {j : Fin m // p j}, inner ℂ (φ j.1) (ψ j.1) := by
  rw [PiLp.inner_apply]
  simp only [subProductState_apply, RCLike.inner_apply, ← Complex.star_def, star_prod]
  have hterm : ∀ x : {j : Fin m // p j} → Bool,
      (∏ j : {j : Fin m // p j}, (ψ j.1).ofLp (x j)) *
          (∏ j : {j : Fin m // p j}, star ((φ j.1).ofLp (x j))) =
        ∏ j : {j : Fin m // p j}, (ψ j.1).ofLp (x j) * star ((φ j.1).ofLp (x j)) := fun x => by
    rw [← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (j : {j : Fin m // p j}) (b : Bool) =>
    (ψ j.1).ofLp b * star ((φ j.1).ofLp b))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, Complex.star_def]

/-- Norm of a restricted product state is the product of its single-qubit norms. -/
theorem norm_subProductState {m : ℕ} (p : Fin m → Prop) [DecidablePred p]
    (φ : Fin m → QubitState) :
    ‖subProductState p φ‖ = ∏ j : {j : Fin m // p j}, ‖φ j.1‖ := by
  have hsq : ‖subProductState p φ‖ ^ 2 = (∏ j : {j : Fin m // p j}, ‖φ j.1‖) ^ 2 := by
    have hre : ‖subProductState p φ‖ ^ 2 =
        (inner ℂ (subProductState p φ) (subProductState p φ)).re :=
      (inner_self_eq_norm_sq (𝕜 := ℂ) (subProductState p φ)).symm
    rw [hre, inner_subProductState]
    have hreal : ∀ j : {j : Fin m // p j}, inner ℂ (φ j.1) (φ j.1) = ((‖φ j.1‖ ^ 2 : ℝ) : ℂ) :=
      fun j => by rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; simp
    simp_rw [hreal, ← Complex.ofReal_prod, Complex.ofReal_re, Finset.prod_pow]
  have h1 : 0 ≤ ‖subProductState p φ‖ := norm_nonneg _
  have h2 : 0 ≤ ∏ j : {j : Fin m // p j}, ‖φ j.1‖ := Finset.prod_nonneg fun j _ => norm_nonneg _
  nlinarith

/-- A restricted product of unit single-qubit states has unit norm. -/
theorem norm_subProductState_eq_one {m : ℕ} (p : Fin m → Prop) [DecidablePred p]
    {φ : Fin m → QubitState} (hφ : ∀ j, ‖φ j‖ = 1) :
    ‖subProductState p φ‖ = 1 := by
  rw [norm_subProductState]
  simp [hφ]

/-- A product of unit single-qubit states restricted to a `Finset` `B` has unit norm (under the
canonical `Finset.Subtype.fintype B` instance). -/
theorem norm_subProductState_mem_eq_one {m : ℕ} (B : Finset (Fin m))
    {φ : Fin m → QubitState} (hφ : ∀ j, ‖φ j‖ = 1) :
    ‖subProductState (· ∈ B) φ‖ = 1 := by
  have h := norm_subProductState_eq_one (· ∈ B) hφ
  have hcongr :
      @norm (EuclideanSpace ℂ ({j : Fin m // j ∈ B} → Bool))
        (@PiLp.instNorm 2 _ _ (@Pi.instFintype _ _ _ (Finset.Subtype.fintype B) _) _)
        (subProductState (· ∈ B) φ) =
      @norm (EuclideanSpace ℂ ({j : Fin m // j ∈ B} → Bool))
        (@PiLp.instNorm 2 _ _ (@Pi.instFintype _ _ _ (Subtype.fintype (· ∈ B)) _) _)
        (subProductState (· ∈ B) φ) :=
    congrArg
      (fun inst : Fintype {j : Fin m // j ∈ B} =>
        @norm (EuclideanSpace ℂ ({j : Fin m // j ∈ B} → Bool))
          (@PiLp.instNorm 2 _ _ (@Pi.instFintype _ _ _ inst _) _)
          (subProductState (· ∈ B) φ))
      (Subsingleton.elim _ _)
  exact hcongr.trans h

/-- Bipartite splitting of `m`-qubit bitstrings into qubits inside `B` and qubits outside `B`. -/
def subsetSplitEquiv {m : ℕ} (B : Finset (Fin m)) :
    (Fin m → Bool) ≃ ({j : Fin m // j ∈ B} → Bool) × ({j : Fin m // j ∉ B} → Bool) :=
  Equiv.piEquivPiSubtypeProd (fun j => j ∈ B) (fun _ => Bool)

/-- First projection of `subsetSplitEquiv B` restricts a bitstring to `B`. -/
theorem subsetSplitEquiv_apply_fst {m : ℕ} (B : Finset (Fin m)) (x : Fin m → Bool)
    (j : {j : Fin m // j ∈ B}) : (subsetSplitEquiv B x).1 j = x j.1 := by
  rfl

/-- Second projection of `subsetSplitEquiv B` restricts a bitstring to `Bᶜ`. -/
theorem subsetSplitEquiv_apply_snd {m : ℕ} (B : Finset (Fin m)) (x : Fin m → Bool)
    (j : {j : Fin m // j ∉ B}) : (subsetSplitEquiv B x).2 j = x j.1 := by
  rfl

/-- Inverse of `subsetSplitEquiv B` agrees with `xB` on qubits inside `B`. -/
theorem subsetSplitEquiv_symm_mem {m : ℕ} (B : Finset (Fin m))
    (xB : {j : Fin m // j ∈ B} → Bool) (xC : {j : Fin m // j ∉ B} → Bool)
    (j : {j : Fin m // j ∈ B}) :
    (subsetSplitEquiv B).symm (xB, xC) j.1 = xB j :=
  congrFun (congrArg Prod.fst ((subsetSplitEquiv B).apply_symm_apply (xB, xC))) j

/-- Inverse of `subsetSplitEquiv B` agrees with `xC` on qubits outside `B`. -/
theorem subsetSplitEquiv_symm_notMem {m : ℕ} (B : Finset (Fin m))
    (xB : {j : Fin m // j ∈ B} → Bool) (xC : {j : Fin m // j ∉ B} → Bool)
    (j : {j : Fin m // j ∉ B}) :
    (subsetSplitEquiv B).symm (xB, xC) j.1 = xC j :=
  congrFun (congrArg Prod.snd ((subsetSplitEquiv B).apply_symm_apply (xB, xC))) j

/-- Linear isometry equivalence reindexing Euclidean basis coordinates along a bijection `e`. -/
noncomputable def reindexStateEquiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ where
  toFun ψ := WithLp.toLp 2 fun k => ψ.ofLp (e.symm k)
  invFun φ := WithLp.toLp 2 fun i => φ.ofLp (e i)
  map_add' _ _ := by ext k; rfl
  map_smul' _ _ := by ext k; rfl
  left_inv ψ := by ext i; simp
  right_inv φ := by ext k; simp
  norm_map' ψ := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    congr 1
    exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

/-- Coordinate formula for `reindexStateEquiv e`. -/
theorem reindexStateEquiv_apply {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (ψ : EuclideanSpace ℂ ι) (k : κ) :
    (reindexStateEquiv e ψ).ofLp k = ψ.ofLp (e.symm k) := by
  rfl

/-- Inverse coordinate formula for `reindexStateEquiv e`. -/
theorem reindexStateEquiv_symm_apply {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (φ : EuclideanSpace ℂ κ) (i : ι) :
    ((reindexStateEquiv e).symm φ).ofLp i = φ.ofLp (e i) := by
  rfl

/-- Reindexing a matrix (density operator) along a bijection `e : ι ≃ κ`. -/
def reindexDensity {ι κ : Type*} (e : ι ≃ κ) (ρ : Matrix ι ι ℂ) : Matrix κ κ ℂ :=
  ρ.submatrix e.symm e.symm

/-- Matrix entry of `reindexDensity e ρ`. -/
theorem reindexDensity_apply {ι κ : Type*} (e : ι ≃ κ) (ρ : Matrix ι ι ℂ) (k₁ k₂ : κ) :
    reindexDensity e ρ k₁ k₂ = ρ (e.symm k₁) (e.symm k₂) := by
  rfl

/-- Reindexing equals submatrix reindexing by `e.symm`. -/
theorem reindexDensity_eq_submatrix {ι κ : Type*} (e : ι ≃ κ) (ρ : Matrix ι ι ℂ) :
    reindexDensity e ρ = ρ.submatrix e.symm e.symm := by
  rfl

/-- Reindexing distributes over matrix subtraction. -/
theorem reindexDensity_sub {ι κ : Type*} (e : ι ≃ κ) (ρ σ : Matrix ι ι ℂ) :
    reindexDensity e (ρ - σ) = reindexDensity e ρ - reindexDensity e σ := by
  ext k₁ k₂
  rfl

/-- Reindexing preserves pure states: `reindexDensity e (pureState ψ) = pureState (reindex e ψ)`. -/
theorem reindexDensity_pureState {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (ψ : EuclideanSpace ℂ ι) :
    reindexDensity e (pureState ψ) = pureState (reindexStateEquiv e ψ) := by
  ext k₁ k₂
  simp [reindexDensity, pureState_apply, reindexStateEquiv_apply]

/-- Reindexing preserves density matrices. -/
theorem isDensityMatrix_reindexDensity {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (reindexDensity e ρ) := by
  refine ⟨hρ.posSemidef.submatrix e.symm, ?_⟩
  simp only [reindexDensity, Matrix.trace, diag_apply, submatrix_apply]
  exact (Fintype.sum_equiv e.symm _ _ fun _ => rfl).trans hρ.trace_eq_one

/-- Reindexing a product state along `subsetSplitEquiv B` yields the bipartite `prodState` of its
restrictions to `B` and `Bᶜ`. -/
theorem reindex_subsetSplitEquiv_productState {m : ℕ} (B : Finset (Fin m))
    (φ : Fin m → QubitState) :
    reindexStateEquiv (subsetSplitEquiv B) (productState φ) =
      prodState (subProductState (· ∈ B) φ) (subProductState (· ∉ B) φ) := by
  ext ⟨xB, xC⟩
  rw [reindexStateEquiv_apply, productState_apply, prodState_apply, subProductState_apply,
    subProductState_apply]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun j : Fin m => j ∈ B)]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    have h := congrFun (congrArg Prod.fst ((subsetSplitEquiv B).apply_symm_apply (xB, xC))) j
    change (φ j.1).ofLp (((subsetSplitEquiv B).symm (xB, xC)) j.1) = (φ j.1).ofLp (xB j)
    rw [show ((subsetSplitEquiv B).symm (xB, xC)) j.1 = xB j from h]
  · refine Finset.prod_congr rfl fun j _ => ?_
    have h := congrFun (congrArg Prod.snd ((subsetSplitEquiv B).apply_symm_apply (xB, xC))) j
    change (φ j.1).ofLp (((subsetSplitEquiv B).symm (xB, xC)) j.1) = (φ j.1).ofLp (xC j)
    rw [show ((subsetSplitEquiv B).symm (xB, xC)) j.1 = xC j from h]

/-! ### Pure-state and reduced-state fidelity (§4.2.4, `main.tex:272`, Algorithm 1) -/

/-- Squared pure-state fidelity `F(|O⟩, |O'⟩) = |⟨O|O'⟩|²` (§4.2.4, `main.tex:272`). -/
noncomputable def pureFidelity {ι : Type*} [Fintype ι] (ψ φ : EuclideanSpace ℂ ι) : ℝ :=
  ‖inner ℂ ψ φ‖ ^ 2

/-- Pure-state fidelity equals the squared norm of the inner product. -/
theorem pureFidelity_eq_sq {ι : Type*} [Fintype ι] (ψ φ : EuclideanSpace ℂ ι) :
    pureFidelity ψ φ = ‖inner ℂ ψ φ‖ ^ 2 := by
  rfl

/-- Squared Uhlmann fidelity `F(ρ, σ) = (rootFidelity ρ σ)²` for general (possibly mixed or noisy)
density matrices. -/
noncomputable def mixedFidelity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) : ℝ :=
  (rootFidelity ρ σ) ^ 2

/-- Squared Uhlmann fidelity equals `(rootFidelity ρ σ) ^ 2`. -/
theorem mixedFidelity_eq_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) : mixedFidelity ρ σ = (rootFidelity ρ σ) ^ 2 := by
  rfl

/-- Pure-state fidelity is non-negative. -/
theorem pureFidelity_nonneg {ι : Type*} [Fintype ι] (ψ φ : EuclideanSpace ℂ ι) :
    0 ≤ pureFidelity ψ φ :=
  sq_nonneg _

/-- Pure-state fidelity is symmetric. -/
theorem pureFidelity_comm {ι : Type*} [Fintype ι] (ψ φ : EuclideanSpace ℂ ι) :
    pureFidelity ψ φ = pureFidelity φ ψ := by
  rw [pureFidelity, pureFidelity, ← inner_conj_symm, Complex.norm_conj]

/-- Pure-state fidelity of a unit state with itself equals `1`. -/
theorem pureFidelity_self {ι : Type*} [Fintype ι] {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    pureFidelity ψ ψ = 1 := by
  rw [pureFidelity, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ψ, hψ]
  norm_num

/-- Pure-state fidelity between unit states is at most `1`. -/
theorem pureFidelity_le_one {ι : Type*} [Fintype ι] {ψ φ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) : pureFidelity ψ φ ≤ 1 := by
  have h : ‖inner ℂ ψ φ‖ ≤ ‖ψ‖ * ‖φ‖ := norm_inner_le_norm ψ φ
  rw [hψ, hφ, mul_one] at h
  have hn : 0 ≤ ‖inner ℂ ψ φ‖ := norm_nonneg _
  rw [pureFidelity]
  nlinarith

/-- Linear isometries preserve pure-state fidelity. -/
theorem pureFidelity_linearIsometryEquiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ) (ψ φ : EuclideanSpace ℂ ι) :
    pureFidelity (U ψ) (U φ) = pureFidelity ψ φ := by
  simp [pureFidelity]

/-- Pure-state fidelity of restricted product states factorizes across qubits. -/
theorem pureFidelity_subProductState {m : ℕ} (p : Fin m → Prop) [DecidablePred p]
    (φ ψ : Fin m → QubitState) :
    pureFidelity (subProductState p φ) (subProductState p ψ) =
      ∏ j : {j : Fin m // p j}, pureFidelity (φ j.1) (ψ j.1) := by
  simp only [pureFidelity, inner_subProductState, norm_prod, Finset.prod_pow]

/-- Computational basis states have fidelity `1` if equal and `0` if distinct. -/
theorem pureFidelity_ket {ι : Type*} [Fintype ι] [DecidableEq ι] (x y : ι) :
    pureFidelity (ket x) (ket y) = if x = y then 1 else 0 := by
  rw [pureFidelity, PiLp.inner_apply]
  have hsum :
      ∑ i : ι, inner ℂ ((ket x).ofLp i) ((ket y).ofLp i) = if x = y then 1 else 0 := by
    by_cases h : x = y
    · subst h
      rw [ite_eq_left_iff.mpr (fun hn => absurd rfl hn), Finset.sum_eq_single x]
      · simp [ket_apply]
      · intro i _ hi; simp [ket_apply, hi]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    · rw [ite_eq_right_iff.mpr (fun heq => absurd heq h)]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hx : i = x
      · subst hx; simp [ket_apply, h]
      · simp [ket_apply, hx]
  rw [hsum]
  split_ifs <;> simp

/-- On pure states, squared Uhlmann fidelity `mixedFidelity (pureState ψ) (pureState φ)` coincides
with the pure-state fidelity `pureFidelity ψ φ = |⟨ψ|φ⟩|²`. -/
theorem mixedFidelity_pureState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ φ : EuclideanSpace ℂ ι) :
    mixedFidelity (pureState ψ) (pureState φ) = pureFidelity ψ φ := by
  have htr : rootFidelity (pureState ψ) (pureState φ) = ‖inner ℂ ψ φ‖ := by
    let ψ' : EuclideanSpace ℂ (ι × Unit) := prodState ψ (ket ())
    let φ' : EuclideanSpace ℂ (ι × Unit) := prodState φ (ket ())
    have hptψ : partialTraceRight (pureState ψ') = pureState ψ := by
      ext i j
      simp [ψ', partialTraceRight_apply, pureState_apply, prodState_apply, ket_apply]
    have hptφ : partialTraceRight (pureState φ') = pureState φ := by
      ext i j
      simp [φ', partialTraceRight_apply, pureState_apply, prodState_apply, ket_apply]
    have hcross := traceNorm_coefficients_cross ψ' φ'
    rw [hptψ, hptφ] at hcross
    rw [← hcross]
    have hmat : (coefficients ψ')ᴴ * coefficients φ' =
        Matrix.of fun _ _ : Unit => inner ℂ ψ φ := by
      ext a b
      cases a; cases b
      simp only [Matrix.mul_apply, conjTranspose_apply, coefficients, Matrix.of_apply, ψ', φ',
        prodState_apply, ket_apply, ite_true, mul_one, PiLp.inner_apply, RCLike.inner_apply,
        Complex.star_def]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm]
    rw [hmat]
    obtain ⟨U, hU, hmax, hle⟩ := Matrix.traceNorm_eq_max_re_trace
      (Matrix.of fun _ _ : Unit => inner ℂ ψ φ)
    have hunit : ‖U () ()‖ = 1 := by
      have hUU : (U * Uᴴ) () () = (1 : Matrix Unit Unit ℂ) () () :=
        congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hU) ()) ()
      simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_unique, Matrix.one_apply_eq,
        Complex.star_def, Complex.mul_conj] at hUU
      have hns : Complex.normSq (U () ()) = 1 := by
        exact_mod_cast hUU
      rw [Complex.normSq_eq_norm_sq] at hns
      nlinarith [norm_nonneg (U () ())]
    have hupper : (Matrix.of fun _ _ : Unit => inner ℂ ψ φ).traceNorm ≤ ‖inner ℂ ψ φ‖ := by
      rw [← hmax]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
        Fintype.sum_unique, Matrix.of_apply]
      calc
        (star (U () ()) * inner ℂ ψ φ).re ≤ ‖star (U () ()) * inner ℂ ψ φ‖ := Complex.re_le_norm _
        _ = ‖star (U () ())‖ * ‖inner ℂ ψ φ‖ := norm_mul _ _
        _ = ‖U () ()‖ * ‖inner ℂ ψ φ‖ := by rw [norm_star]
        _ = ‖inner ℂ ψ φ‖ := by rw [hunit, one_mul]
    have hlower : ‖inner ℂ ψ φ‖ ≤ (Matrix.of fun _ _ : Unit => inner ℂ ψ φ).traceNorm := by
      by_cases hz : inner ℂ ψ φ = 0
      · have hnn : 0 ≤ rootFidelity (pureState ψ) (pureState φ) := rootFidelity_nonneg _ _
        rw [← hcross, hmat] at hnn
        simpa [hz] using hnn
      · let c : ℂ := inner ℂ ψ φ / (‖inner ℂ ψ φ‖ : ℂ)
        have hc_norm : ‖c‖ = 1 := by
          simp [c, Complex.norm_real, div_self (norm_ne_zero_iff.mpr hz)]
        let V : Matrix Unit Unit ℂ := Matrix.of fun _ _ => c
        have hV : V ∈ unitaryGroup Unit ℂ := by
          rw [Matrix.mem_unitaryGroup_iff]
          ext a b; cases a; cases b
          simp only [V, Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply, Matrix.one_apply_eq]
          change c * star c = 1
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_norm]
          norm_num
        have hbound := hle V hV
        rw [hmax] at hbound
        have hre : (Vᴴ * Matrix.of fun _ _ : Unit => inner ℂ ψ φ).trace.re = ‖inner ℂ ψ φ‖ := by
          simp only [V, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
            Fintype.sum_unique, Matrix.of_apply, c]
          have hcalc : star (inner ℂ ψ φ / (‖inner ℂ ψ φ‖ : ℂ)) * inner ℂ ψ φ =
              (‖inner ℂ ψ φ‖ : ℂ) := by
            have hne : (‖inner ℂ ψ φ‖ : ℂ) ≠ 0 := by
              exact_mod_cast norm_ne_zero_iff.mpr hz
            rw [Complex.star_def, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div,
              Complex.conj_mul', sq]
            field_simp [hne]
          rw [hcalc, Complex.ofReal_re]
        linarith
    exact le_antisymm hupper hlower
  rw [mixedFidelity, htr, pureFidelity]

/-- Reduced density matrix on `Bᶜ` obtained by tracing out (removing) qubits inside block `B`
from an `m`-qubit density matrix `ρ` (Algorithm 1, `main.tex:347`). -/
def reducedStateComplDensity {m : ℕ} (B : Finset (Fin m))
    (ρ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
    Matrix ({j : Fin m // j ∉ B} → Bool) ({j : Fin m // j ∉ B} → Bool) ℂ :=
  partialTraceLeft (reindexDensity (subsetSplitEquiv B) ρ)

/-- Equation relating `reducedStateComplDensity` to `partialTraceLeft`. -/
theorem reducedStateComplDensity_eq {m : ℕ} (B : Finset (Fin m))
    (ρ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
    reducedStateComplDensity B ρ = partialTraceLeft (reindexDensity (subsetSplitEquiv B) ρ) := by
  rfl

/-- Reduced density matrix on `Bᶜ` obtained by tracing out (removing) qubits inside block `B`
from a pure state `ψ` (Algorithm 1, `main.tex:347`). -/
noncomputable def reducedStateCompl {m : ℕ} (B : Finset (Fin m)) (ψ : Qubits m) :
    Matrix ({j : Fin m // j ∉ B} → Bool) ({j : Fin m // j ∉ B} → Bool) ℂ :=
  reducedStateComplDensity B (pureState ψ)

/-- Pure-state form of `reducedStateCompl`. -/
theorem reducedStateCompl_eq_partialTraceLeft {m : ℕ} (B : Finset (Fin m)) (ψ : Qubits m) :
    reducedStateCompl B ψ =
      partialTraceLeft (pureState (reindexStateEquiv (subsetSplitEquiv B) ψ)) := by
  rw [reducedStateCompl, reducedStateComplDensity, reindexDensity_pureState]

/-- Reduced density matrix on `Bᶜ` of a pure state equals `reducedStateComplDensity` on its pure
density matrix. -/
theorem reducedStateCompl_eq_density {m : ℕ} (B : Finset (Fin m)) (ψ : Qubits m) :
    reducedStateCompl B ψ = reducedStateComplDensity B (pureState ψ) := by
  rfl

/-- Reduced density matrix on block `B` obtained by tracing out qubits outside `B` from an
`m`-qubit density matrix `ρ` (Algorithm 1, `main.tex:354`). -/
def reducedStateOnDensity {m : ℕ} (B : Finset (Fin m))
    (ρ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
    Matrix ({j : Fin m // j ∈ B} → Bool) ({j : Fin m // j ∈ B} → Bool) ℂ :=
  partialTraceRight (reindexDensity (subsetSplitEquiv B) ρ)

/-- Equation relating `reducedStateOnDensity` to `partialTraceRight`. -/
theorem reducedStateOnDensity_eq {m : ℕ} (B : Finset (Fin m))
    (ρ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
    reducedStateOnDensity B ρ = partialTraceRight (reindexDensity (subsetSplitEquiv B) ρ) := by
  rfl

/-- Reduced density matrix on block `B` obtained by tracing out qubits outside `B` from a pure
state `ψ` (Algorithm 1, `main.tex:354`). -/
noncomputable def reducedStateOn {m : ℕ} (B : Finset (Fin m)) (ψ : Qubits m) :
    Matrix ({j : Fin m // j ∈ B} → Bool) ({j : Fin m // j ∈ B} → Bool) ℂ :=
  reducedStateOnDensity B (pureState ψ)

/-- Pure-state form of `reducedStateOn`. -/
theorem reducedStateOn_eq_partialTraceRight {m : ℕ} (B : Finset (Fin m)) (ψ : Qubits m) :
    reducedStateOn B ψ =
      partialTraceRight (pureState (reindexStateEquiv (subsetSplitEquiv B) ψ)) := by
  rw [reducedStateOn, reducedStateOnDensity, reindexDensity_pureState]

/-- Reduced density matrix on `B` of a pure state equals `reducedStateOnDensity` on its pure
density matrix. -/
theorem reducedStateOn_eq_density {m : ℕ} (B : Finset (Fin m)) (ψ : Qubits m) :
    reducedStateOn B ψ = reducedStateOnDensity B (pureState ψ) := by
  rfl

/-- The reduced density matrix on `Bᶜ` of a density matrix is a density matrix. -/
theorem isDensityMatrix_reducedStateComplDensity {m : ℕ} (B : Finset (Fin m))
    {ρ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (reducedStateComplDensity B ρ) :=
  (isDensityMatrix_reindexDensity (subsetSplitEquiv B) hρ).partialTraceLeft

/-- The reduced state on `Bᶜ` of a unit pure state is a density matrix. -/
theorem isDensityMatrix_reducedStateCompl {m : ℕ} (B : Finset (Fin m)) {ψ : Qubits m}
    (hψ : ‖ψ‖ = 1) : IsDensityMatrix (reducedStateCompl B ψ) :=
  isDensityMatrix_reducedStateComplDensity B (isDensityMatrix_pureState hψ)

/-- The reduced density matrix on `B` of a density matrix is a density matrix. -/
theorem isDensityMatrix_reducedStateOnDensity {m : ℕ} (B : Finset (Fin m))
    {ρ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (reducedStateOnDensity B ρ) :=
  (isDensityMatrix_reindexDensity (subsetSplitEquiv B) hρ).partialTraceRight

/-- The reduced state on `B` of a unit pure state is a density matrix. -/
theorem isDensityMatrix_reducedStateOn {m : ℕ} (B : Finset (Fin m)) {ψ : Qubits m}
    (hψ : ‖ψ‖ = 1) : IsDensityMatrix (reducedStateOn B ψ) :=
  isDensityMatrix_reducedStateOnDensity B (isDensityMatrix_pureState hψ)

/-- Tracing out the first subsystem of a bipartite product state `|ψB⟩ ⊗ |ψC⟩` (with `‖ψB‖ = 1`)
leaves the pure state `|ψC⟩⟨ψC|`. -/
theorem partialTraceLeft_pureState_prodState {ι κ : Type*} [Fintype ι]
    {ψB : EuclideanSpace ℂ ι} {ψC : EuclideanSpace ℂ κ} (hB : ‖ψB‖ = 1) :
    partialTraceLeft (pureState (prodState ψB ψC)) = pureState ψC := by
  ext k₁ k₂
  simp only [partialTraceLeft_apply, pureState_apply, prodState_apply, star_mul]
  have hsum :
      ∑ i : ι, ψB.ofLp i * ψC.ofLp k₁ * (star (ψC.ofLp k₂) * star (ψB.ofLp i)) =
        (∑ i : ι, ψB.ofLp i * star (ψB.ofLp i)) * (ψC.ofLp k₁ * star (ψC.ofLp k₂)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsum]
  have htr : ∑ i : ι, ψB.ofLp i * star (ψB.ofLp i) = 1 := by
    have h := trace_pureState ψB
    rw [hB] at h
    simpa [Matrix.trace, Matrix.diag_apply, pureState_apply] using h
  rw [htr, one_mul]

/-- Tracing out the second subsystem of a bipartite product state `|ψB⟩ ⊗ |ψC⟩` (with `‖ψC‖ = 1`)
leaves the pure state `|ψB⟩⟨ψB|`. -/
theorem partialTraceRight_pureState_prodState {ι κ : Type*} [Fintype κ]
    {ψB : EuclideanSpace ℂ ι} {ψC : EuclideanSpace ℂ κ} (hC : ‖ψC‖ = 1) :
    partialTraceRight (pureState (prodState ψB ψC)) = pureState ψB := by
  ext i₁ i₂
  simp only [partialTraceRight_apply, pureState_apply, prodState_apply, star_mul]
  have hsum :
      ∑ k : κ, ψB.ofLp i₁ * ψC.ofLp k * (star (ψC.ofLp k) * star (ψB.ofLp i₂)) =
        (ψB.ofLp i₁ * star (ψB.ofLp i₂)) * (∑ k : κ, ψC.ofLp k * star (ψC.ofLp k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hsum]
  have htr : ∑ k : κ, ψC.ofLp k * star (ψC.ofLp k) = 1 := by
    have h := trace_pureState ψC
    rw [hC] at h
    simpa [Matrix.trace, Matrix.diag_apply, pureState_apply] using h
  rw [htr, mul_one]

/-! ### Entanglement graph and qubit blocks of Split 2 (§4.2.1, `main.tex:246–248`) -/

/-- The entanglement-relation graph of a quantum circuit `C`: two distinct qubits `u ≠ v` are
adjacent iff some gate `g ∈ C` acts on both `u` and `v` (§4.2.1, `main.tex:246–248`). -/
def entanglementGraph {m : ℕ} (C : Circuit m) : SimpleGraph (Fin m) where
  Adj u v := u ≠ v ∧ ∃ g ∈ C, (∃ i, g.wires i = u) ∧ (∃ j, g.wires j = v)
  symm := ⟨fun _ _ h => ⟨h.1.symm, let ⟨g, hg, hu, hv⟩ := h.2; ⟨g, hg, hv, hu⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Adjacency characterization for `entanglementGraph C`. -/
theorem entanglementGraph_adj_iff {m : ℕ} (C : Circuit m) (u v : Fin m) :
    (entanglementGraph C).Adj u v ↔
      u ≠ v ∧ ∃ g ∈ C, (∃ i, g.wires i = u) ∧ (∃ j, g.wires j = v) := by
  rfl

/-- A subset `B` of qubits is closed under circuit `C` if no gate in `C` acts simultaneously on a
qubit inside `B` and a qubit outside `B`. -/
def IsBlockClosed {m : ℕ} (C : Circuit m) (B : Finset (Fin m)) : Prop :=
  ∀ g ∈ C, (∀ i, g.wires i ∈ B) ∨ (∀ i, g.wires i ∉ B)

/-- Characterization of `IsBlockClosed C B`. -/
theorem isBlockClosed_iff {m : ℕ} (C : Circuit m) (B : Finset (Fin m)) :
    IsBlockClosed C B ↔ ∀ g ∈ C, (∀ i, g.wires i ∈ B) ∨ (∀ i, g.wires i ∉ B) := by
  rfl

/-- Every subset is closed under the empty circuit. -/
theorem isBlockClosed_nil {m : ℕ} (B : Finset (Fin m)) : IsBlockClosed ([] : Circuit m) B := by
  intro g hg
  cases hg

/-- Block-closure of `g :: C` splits into closure of `g` and closure of `C`. -/
theorem isBlockClosed_cons_iff {m : ℕ} (g : PlacedGate m) (C : Circuit m) (B : Finset (Fin m)) :
    IsBlockClosed (g :: C) B ↔
      ((∀ i, g.wires i ∈ B) ∨ (∀ i, g.wires i ∉ B)) ∧ IsBlockClosed C B := by
  simp [IsBlockClosed]

/-- The connected-component qubit block containing qubit `v` in a graph `G` on `Fin m`. -/
noncomputable def graphBlockOf {m : ℕ} (G : SimpleGraph (Fin m)) (v : Fin m) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun u : Fin m => G.Reachable v u

/-- Membership in `graphBlockOf G v` is reachability from `v`. -/
theorem mem_graphBlockOf {m : ℕ} (G : SimpleGraph (Fin m)) (v u : Fin m) :
    u ∈ graphBlockOf G v ↔ G.Reachable v u := by
  classical
  simp [graphBlockOf]

/-- Every qubit belongs to its own connected-component block. -/
theorem mem_graphBlockOf_self {m : ℕ} (G : SimpleGraph (Fin m)) (v : Fin m) :
    v ∈ graphBlockOf G v := by
  rw [mem_graphBlockOf]

/-- Reachable vertices have identical blocks. -/
theorem graphBlockOf_eq_of_reachable {m : ℕ} (G : SimpleGraph (Fin m)) {u v : Fin m}
    (h : G.Reachable u v) : graphBlockOf G u = graphBlockOf G v := by
  ext w
  rw [mem_graphBlockOf, mem_graphBlockOf]
  exact ⟨fun hu => h.symm.trans hu, fun hv => h.trans hv⟩

/-- The set `B` of all disjoint qubit blocks (connected components) of a graph `G` on `Fin m`. -/
noncomputable def graphBlocks {m : ℕ} (G : SimpleGraph (Fin m)) : Finset (Finset (Fin m)) := by
  classical
  exact Finset.univ.image (graphBlockOf G)

/-- Membership in `graphBlocks G` means being the connected component of some qubit `v`. -/
theorem mem_graphBlocks_iff {m : ℕ} (G : SimpleGraph (Fin m)) (B : Finset (Fin m)) :
    B ∈ graphBlocks G ↔ ∃ v : Fin m, graphBlockOf G v = B := by
  classical
  simp [graphBlocks]

/-- Every vertex's connected component belongs to `graphBlocks G`. -/
theorem graphBlockOf_mem_graphBlocks {m : ℕ} (G : SimpleGraph (Fin m)) (v : Fin m) :
    graphBlockOf G v ∈ graphBlocks G :=
  (mem_graphBlocks_iff G _).mpr ⟨v, rfl⟩

/-- The set `B` of all entanglement qubit blocks `B^b_i` of Split 2 (§4.2.1, `main.tex:248`). -/
noncomputable def qubitBlocks {m : ℕ} (C : Circuit m) : Finset (Finset (Fin m)) :=
  graphBlocks (entanglementGraph C)

/-- `qubitBlocks C` equals `graphBlocks (entanglementGraph C)`. -/
theorem qubitBlocks_eq {m : ℕ} (C : Circuit m) :
    qubitBlocks C = graphBlocks (entanglementGraph C) := by
  rfl

/-- Number `n_b` of qubit blocks of size `b` in a graph `G`. -/
noncomputable def graphBlockCount {m : ℕ} (G : SimpleGraph (Fin m)) (b : ℕ) : ℕ :=
  ((graphBlocks G).filter fun B => B.card = b).card

/-- Card formula for `graphBlockCount G b`. -/
theorem graphBlockCount_eq {m : ℕ} (G : SimpleGraph (Fin m)) (b : ℕ) :
    graphBlockCount G b = ((graphBlocks G).filter fun B => B.card = b).card := by
  rfl

/-- Number `n_b` of qubit blocks of size `b` in circuit `C` (§4.3, `main.tex:387`). -/
noncomputable def blockCount {m : ℕ} (C : Circuit m) (b : ℕ) : ℕ :=
  graphBlockCount (entanglementGraph C) b

/-- `blockCount C b` equals `graphBlockCount (entanglementGraph C) b`. -/
theorem blockCount_eq {m : ℕ} (C : Circuit m) (b : ℕ) :
    blockCount C b = graphBlockCount (entanglementGraph C) b := by
  rfl

/-- Every qubit block in `graphBlocks G` is nonempty. -/
theorem nonempty_of_mem_graphBlocks {m : ℕ} (G : SimpleGraph (Fin m)) {B : Finset (Fin m)}
    (hB : B ∈ graphBlocks G) : B.Nonempty := by
  classical
  rw [graphBlocks, Finset.mem_image] at hB
  obtain ⟨v, _, rfl⟩ := hB
  exact ⟨v, mem_graphBlockOf_self G v⟩

/-- Every qubit block has cardinality between `1` and `m`. -/
theorem card_mem_Icc_of_mem_graphBlocks {m : ℕ} (G : SimpleGraph (Fin m)) {B : Finset (Fin m)}
    (hB : B ∈ graphBlocks G) : B.card ∈ Finset.Icc 1 m := by
  rw [Finset.mem_Icc]
  refine ⟨(nonempty_of_mem_graphBlocks G hB).card_pos, ?_⟩
  simpa using Finset.card_le_univ B

/-- Distinct qubit blocks in `graphBlocks G` are pairwise disjoint. -/
theorem graphBlocks_pairwiseDisjoint {m : ℕ} (G : SimpleGraph (Fin m)) :
    (graphBlocks G : Set (Finset (Fin m))).PairwiseDisjoint id := by
  classical
  intro B₁ hB₁ B₂ hB₂ hne
  rw [Finset.mem_coe, graphBlocks, Finset.mem_image] at hB₁ hB₂
  obtain ⟨v₁, _, rfl⟩ := hB₁
  obtain ⟨v₂, _, rfl⟩ := hB₂
  rw [Function.onFun, id, id, Finset.disjoint_left]
  intro u hu₁ hu₂
  rw [mem_graphBlockOf] at hu₁ hu₂
  exact hne (graphBlockOf_eq_of_reachable G (hu₁.trans hu₂.symm))

/-- The disjoint union of all qubit blocks is the full qubit set `Fin m`. -/
theorem biUnion_graphBlocks {m : ℕ} (G : SimpleGraph (Fin m)) :
    (graphBlocks G).biUnion id = Finset.univ := by
  classical
  ext v
  simp only [Finset.mem_biUnion, id, Finset.mem_univ, iff_true]
  refine ⟨graphBlockOf G v, ?_, mem_graphBlockOf_self G v⟩
  rw [graphBlocks]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ v)

/-- The block sizes sum to the total number of qubits `m`. -/
theorem sum_card_graphBlocks {m : ℕ} (G : SimpleGraph (Fin m)) :
    ∑ B ∈ graphBlocks G, B.card = m := by
  have h := Finset.card_biUnion (graphBlocks_pairwiseDisjoint G)
  rw [biUnion_graphBlocks] at h
  simpa using h.symm

/-- Size-grouped partition identity `∑_{b=1}^m n_b · b = m` (§4.3, `main.tex:387`). -/
theorem sum_blockCount_mul {m : ℕ} (C : Circuit m) :
    ∑ b ∈ Finset.Icc 1 m, blockCount C b * b = m := by
  have hmap : ∀ B ∈ qubitBlocks C, B.card ∈ Finset.Icc 1 m :=
    fun B hB => card_mem_Icc_of_mem_graphBlocks (entanglementGraph C) hB
  have hfiber := Finset.sum_fiberwise_of_maps_to hmap (f := fun B : Finset (Fin m) => B.card)
  rw [qubitBlocks, sum_card_graphBlocks] at hfiber
  refine Eq.trans ?_ hfiber
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [blockCount, graphBlockCount]
  have hconst : ∑ x ∈ (graphBlocks (entanglementGraph C)).filter (fun B => B.card = b), x.card =
      ∑ _x ∈ (graphBlocks (entanglementGraph C)).filter (fun B => B.card = b), b :=
    Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
  rw [hconst, Finset.sum_const, smul_eq_mul]

/-- Every entanglement qubit block `B ∈ qubitBlocks C` is closed under all gates of `C`: no gate in
`C` connects a qubit inside `B` to a qubit outside `B` (§4.2.1, `main.tex:247`). -/
theorem isBlockClosed_of_mem_qubitBlocks {m : ℕ} (C : Circuit m) {B : Finset (Fin m)}
    (hB : B ∈ qubitBlocks C) : IsBlockClosed C B := by
  classical
  rw [qubitBlocks, graphBlocks, Finset.mem_image] at hB
  obtain ⟨v, _, rfl⟩ := hB
  intro g hg
  by_cases hex : ∃ i, g.wires i ∈ graphBlockOf (entanglementGraph C) v
  · left
    obtain ⟨i₀, hi₀⟩ := hex
    intro i
    rw [mem_graphBlockOf] at hi₀ ⊢
    by_cases heq : g.wires i₀ = g.wires i
    · rwa [← heq]
    · have hadj : (entanglementGraph C).Adj (g.wires i₀) (g.wires i) :=
        ⟨heq, g, hg, ⟨i₀, rfl⟩, ⟨i, rfl⟩⟩
      exact hi₀.trans hadj.reachable
  · right
    push Not at hex
    exact hex

/-- Output record of Algorithm 1 (Hierarchical Connection Recovery, `main.tex:330–366`). -/
@[ext]
structure RecoveryResult (m : ℕ) where
  /-- Recovered wiring function `Fin m → Fin m` (proved to be `S.wiring`, hence a permutation). -/
  recoveredMap : Fin m → Fin m
  /-- Number of Phase-1 (block-level sensitization) oracle queries executed. -/
  phase1QueryCount : ℕ
  /-- Number of Phase-2 (within-block permutation) oracle queries executed. -/
  phase2QueryCount : ℕ

end Papers.arxiv_2511_04842
