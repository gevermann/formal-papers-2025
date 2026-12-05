module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac H. Kim, Tuomas Laakkonen, "Any
   Clifford+T circuit can be controlled with constant T-depth overhead", arXiv:2512.24982,
   https://arxiv.org/abs/2512.24982. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Controlled Clifford+T Circuits

This module builds on `Cslib.Quantum` (`CslibFrontier.Computability.Circuit.Quantum.*`) to provide
the gate, gate-set, controlled-unitary, ancilla-implementation, and binary parity-matrix
foundations for our formalization of Isaac H. Kim and Tuomas Laakkonen, *"Any Clifford+T circuit
can be controlled with constant T-depth overhead"* (`arXiv:2512.24982`, Section 2).

## Main definitions

- `wire1`, `wire2`, `wire3`: small wire-embedding constructors.
- `phaseS`, `phaseSdg`, `phaseTdg`, `czGate`, `swapGate`, `cczGate`: standard Clifford+T and
  Toffoli-class gates complementing `Cslib.Quantum.Gate.{hadamard, not, pauliZ, phaseT, cnot,
  toffoli}`.
- `cnotGateSet`, `cliffordGateSet`, `cliffordToffoliGateSet`, `cliffordTGateSet`: gate sets for
  `Cslib.Quantum.Circuit.IsOver`.
- `controlledUnitary`: the `(n + 1)`-qubit controlled unitary `c(U)` with control qubit `0`.
- `ImplementsWithCleanAncillas`, `ImplementsWithBorrowedAncillas`: exact ancilla-assisted circuit
  implementation predicates.
- `boolToZMod2`, `vecBoolToZMod2`, `cnotUnitary`: binary parity-matrix representation
  `|x⟩ ↦ |A x⟩` of CNOT circuits for invertible matrices `A : GL (Fin n) (ZMod 2)`.

## Main results

- `controlledUnitary_one`, `controlledUnitary_mul`, `controlledUnitary_conj`: algebraic laws for
  `c(U)` (Section 2.2).
- `exists_cnotCircuit_of_invertible`, `exists_invertible_of_cnotCircuit`: bijection between CNOT
  circuit unitaries and `GL (Fin n) (ZMod 2)` (Section 2.1).
-/

public section

namespace Papers.arxiv_2512_24982

open Cslib.Quantum Matrix Finset

/-! ### Auxiliary wire-embedding constructors and `place` composition -/

/-- Wire embedding for a 1-qubit gate placed on wire `q`. -/
@[expose] def wire1 {n : ℕ} (q : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ ↦ q, fun i j _ ↦ Subsingleton.elim i j⟩

/-- Wire embedding for a 2-qubit gate placed on distinct wires `q₀ ≠ q₁`. -/
@[expose] def wire2 {n : ℕ} (q₀ q₁ : Fin n) (h : q₀ ≠ q₁) : Fin 2 ↪ Fin n :=
  ⟨fun i ↦ if i = 0 then q₀ else q₁, fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Wire embedding for a 3-qubit gate placed on pairwise distinct wires `q₀, q₁, q₂`. -/
@[expose] def wire3 {n : ℕ} (q₀ q₁ q₂ : Fin n) (h₀₁ : q₀ ≠ q₁) (h₀₂ : q₀ ≠ q₂) (h₁₂ : q₁ ≠ q₂) :
    Fin 3 ↪ Fin n :=
  ⟨fun i ↦ if i = 0 then q₀ else if i = 1 then q₁ else q₂, fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all⟩

@[simp] theorem wire1_apply {n : ℕ} (q : Fin n) (i : Fin 1) : wire1 q i = q := rfl
@[simp] theorem wire2_zero {n : ℕ} (q₀ q₁ : Fin n) (h : q₀ ≠ q₁) : wire2 q₀ q₁ h 0 = q₀ := rfl
@[simp] theorem wire2_one {n : ℕ} (q₀ q₁ : Fin n) (h : q₀ ≠ q₁) : wire2 q₀ q₁ h 1 = q₁ := rfl
@[simp] theorem wire3_zero {n : ℕ} (q₀ q₁ q₂ : Fin n) (h₀₁ : q₀ ≠ q₁) (h₀₂ : q₀ ≠ q₂)
    (h₁₂ : q₁ ≠ q₂) : wire3 q₀ q₁ q₂ h₀₁ h₀₂ h₁₂ 0 = q₀ := rfl
@[simp] theorem wire3_one {n : ℕ} (q₀ q₁ q₂ : Fin n) (h₀₁ : q₀ ≠ q₁) (h₀₂ : q₀ ≠ q₂)
    (h₁₂ : q₁ ≠ q₂) : wire3 q₀ q₁ q₂ h₀₁ h₀₂ h₁₂ 1 = q₁ := rfl
@[simp] theorem wire3_two {n : ℕ} (q₀ q₁ q₂ : Fin n) (h₀₁ : q₀ ≠ q₁) (h₀₂ : q₀ ≠ q₂)
    (h₁₂ : q₁ ≠ q₂) : wire3 q₀ q₁ q₂ h₀₁ h₀₂ h₁₂ 2 = q₂ := rfl

/-- Placing along a composed embedding `e₁.trans e₂` equals iterating `place`. -/
theorem place_trans {k m n : ℕ} (e₁ : Fin k ↪ Fin m) (e₂ : Fin m ↪ Fin n) (U : Gate k) :
    place (e₁.trans e₂) U = place e₂ (place e₁ U) := by
  apply Subtype.ext
  ext y x
  rw [place_apply, place_apply, place_apply]
  have hiff : (∀ j, (¬∃ i, (e₁.trans e₂) i = j) → y j = x j) ↔
      (∀ j, (¬∃ i, e₂ i = j) → y j = x j) ∧
      (∀ j, (¬∃ i, e₁ i = j) → (y ∘ e₂) j = (x ∘ e₂) j) := by
    constructor
    · intro h
      refine ⟨fun j hj ↦ h j fun ⟨i, hi⟩ ↦ hj ⟨e₁ i, hi⟩,
        fun j hj ↦ h (e₂ j) fun ⟨i, hi⟩ ↦ hj ⟨i, e₂.injective hi⟩⟩
    · rintro ⟨h1, h2⟩ j hj
      by_cases hj2 : ∃ i, e₂ i = j
      · obtain ⟨i, rfl⟩ := hj2
        exact h2 i fun ⟨a, ha⟩ ↦ hj ⟨a, congrArg e₂ ha⟩
      · exact h1 j hj2
  rw [if_congr hiff rfl rfl, ite_and]
  rfl

/-- Placing a circuit along an embedding equals `place e (Circuit.matrix C)`. -/
theorem circuit_matrix_mapWires_eq_place {m n : ℕ} (e : Fin m ↪ Fin n) (C : Circuit m) :
    Circuit.matrix (C.mapWires e) = place e (Circuit.matrix C) := by
  induction C with
  | nil => simp
  | cons g C ih =>
    rw [Circuit.mapWires_cons, Circuit.matrix_cons, Circuit.matrix_cons, map_mul, ih]
    congr 1
    exact place_trans g.wires e g.gate

private lemma sum_fin1_bool {M : Type*} [AddCommMonoid M] (f : (Fin 1 → Bool) → M) :
    ∑ z : Fin 1 → Bool, f z = f (fun _ ↦ true) + f (fun _ ↦ false) := by
  let e : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
  rw [← Fintype.sum_equiv e (fun b ↦ f (fun _ ↦ b)) f (fun _ ↦ rfl), Fintype.sum_bool]

private lemma sum_fin2_bool {M : Type*} [AddCommMonoid M] (f : (Fin 2 → Bool) → M) :
    ∑ z : Fin 2 → Bool, f z =
      ∑ a : Bool, ∑ b : Bool, f (fun i ↦ if i = 0 then a else b) := by
  let e : Bool × Bool ≃ (Fin 2 → Bool) :=
    { toFun := fun p i ↦ if i = 0 then p.1 else p.2
      invFun := fun z ↦ (z 0, z 1)
      left_inv := fun _ ↦ rfl
      right_inv := fun z ↦ by funext i; fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e (fun p ↦ f (e p)) f (fun _ ↦ rfl), Fintype.sum_prod_type]
  rfl

/-! ### Standard Clifford+T and Toffoli-class gates -/

/-- The single-qubit phase gate `S = T^2 = diag(1, i)`. -/
noncomputable def phaseS : Gate 1 := Gate.phaseT * Gate.phaseT

/-- The inverse phase gate `S† = S^3 = diag(1, -i)`. -/
noncomputable def phaseSdg : Gate 1 := phaseS * phaseS * phaseS

/-- The inverse `T` gate `T† = S^3 * T = diag(1, e^{-i π / 4})`. -/
noncomputable def phaseTdg : Gate 1 := phaseSdg * Gate.phaseT

/-- The two-qubit controlled-`Z` gate `CZ = diag(1, 1, 1, -1)`. -/
noncomputable def czGate : Gate 2 := Gate.controlled Gate.pauliZ

/-- The two-qubit `SWAP` gate `|a, b⟩ ↦ |b, a⟩`. -/
noncomputable def swapGate : Gate 2 :=
  Gate.ofInvolutive (fun x i ↦ if i = 0 then x 1 else x 0) fun x ↦ by
    funext i; fin_cases i <;> rfl

/-- The three-qubit `CCZ` gate `|a, b, c⟩ ↦ (-1)^{a b c} |a, b, c⟩`. -/
noncomputable def cczGate : Gate 3 :=
  ⟨Matrix.diagonal fun x : Fin 3 → Bool ↦ if x 0 && x 1 && x 2 then (-1 : ℂ) else 1, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single y]
    · by_cases hyx : y = x
      · subst hyx
        cases y 0 <;> cases y 1 <;> cases y 2 <;> simp
      · have hxy : x ≠ y := Ne.symm hyx
        simp [hyx, hxy]
    · intro z _ hzy
      simp [Ne.symm hzy]
    · intro hy; exact absurd (Finset.mem_univ y) hy⟩

private lemma exp_I_pi_div_two : Complex.exp (Complex.I * (Real.pi / 2)) = Complex.I := by
  rw [mul_comm, Complex.exp_mul_I]
  simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]

private lemma exp_I_pi_div_four_sq :
    Complex.exp (Complex.I * (Real.pi / 4)) * Complex.exp (Complex.I * (Real.pi / 4)) =
      Complex.I := by
  rw [← Complex.exp_add]
  have h : Complex.I * ((Real.pi : ℂ) / 4) + Complex.I * ((Real.pi : ℂ) / 4) =
      Complex.I * ((Real.pi : ℂ) / 2) := by ring
  rw [h, exp_I_pi_div_two]

/-- Matrix entries of `phaseS = diag(1, i)`. -/
theorem phaseS_apply (y x : Fin 1 → Bool) :
    (phaseS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if x 0 then Complex.I else 1) else 0 := by
  rw [phaseS, Submonoid.coe_mul, Matrix.mul_apply, sum_fin1_bool]
  simp only [Gate.phaseT_apply]
  cases y 0 <;> cases x 0 <;> simp [exp_I_pi_div_four_sq]

/-- `S^2 = Z`. -/
theorem phaseS_mul_self : phaseS * phaseS = Gate.pauliZ := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, sum_fin1_bool, Gate.pauliZ_apply]
  simp only [phaseS_apply]
  cases y 0 <;> cases x 0 <;> simp

/-- `S† * S = 1`. -/
theorem phaseSdg_mul_phaseS : phaseSdg * phaseS = 1 := by
  have h4 : phaseSdg * phaseS = Gate.pauliZ * Gate.pauliZ := by
    calc phaseSdg * phaseS
        = (phaseS * phaseS) * (phaseS * phaseS) := by simp [phaseSdg, mul_assoc]
      _ = Gate.pauliZ * Gate.pauliZ := by rw [phaseS_mul_self]
  rw [h4]
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, OneMemClass.coe_one, Matrix.mul_apply, sum_fin1_bool, Matrix.one_apply]
  simp only [Gate.pauliZ_apply]
  have hiff : (y = x) ↔ y 0 = x 0 :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
  rw [if_congr hiff rfl rfl]
  cases y 0 <;> cases x 0 <;> simp

/-- `S * S† = 1`. -/
theorem phaseS_mul_phaseSdg : phaseS * phaseSdg = 1 := by
  have h : phaseS * phaseSdg = phaseSdg * phaseS := by simp [phaseSdg, mul_assoc]
  rw [h, phaseSdg_mul_phaseS]

/-- `T† * T = 1`. -/
theorem phaseTdg_mul_phaseT : phaseTdg * Gate.phaseT = 1 := by
  calc phaseTdg * Gate.phaseT
      = phaseSdg * (Gate.phaseT * Gate.phaseT) := by simp [phaseTdg, mul_assoc]
    _ = phaseSdg * phaseS := rfl
    _ = 1 := phaseSdg_mul_phaseS

/-- `T * T† = 1`. -/
theorem phaseT_mul_phaseTdg : Gate.phaseT * phaseTdg = 1 := by
  have h : Gate.phaseT * phaseTdg = phaseTdg * Gate.phaseT := by
    simp only [phaseTdg, phaseSdg, phaseS, mul_assoc]
  rw [h, phaseTdg_mul_phaseT]

/-- Matrix entries of `phaseSdg = diag(1, -i)`. -/
theorem phaseSdg_apply (y x : Fin 1 → Bool) :
    (phaseSdg : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if x 0 then -Complex.I else 1) else 0 := by
  have h : phaseSdg = Gate.pauliZ * phaseS := by
    simp [phaseSdg, phaseS_mul_self]
  rw [h, Submonoid.coe_mul, Matrix.mul_apply, sum_fin1_bool]
  simp only [Gate.pauliZ_apply, phaseS_apply]
  cases y 0 <;> cases x 0 <;> simp

/-- Matrix entries of `phaseTdg = diag(1, e^{-i π / 4})`. -/
theorem phaseTdg_apply (y x : Fin 1 → Bool) :
    (phaseTdg : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if x 0 then Complex.exp (-(Complex.I * (Real.pi / 4))) else 1) else 0 := by
  rw [phaseTdg, Submonoid.coe_mul, Matrix.mul_apply, sum_fin1_bool]
  simp only [phaseSdg_apply, Gate.phaseT_apply]
  have hphase : -Complex.I * Complex.exp (Complex.I * (Real.pi / 4)) =
      Complex.exp (-(Complex.I * (Real.pi / 4))) := by
    have h1 : Complex.exp (-(Complex.I * (Real.pi / 2))) = -Complex.I := by
      rw [Complex.exp_neg, exp_I_pi_div_two]
      simp
    rw [← h1, ← Complex.exp_add]
    congr 1; ring
  cases y 0 <;> cases x 0 <;> simp [hphase]

/-- Matrix entries of `czGate`. -/
theorem czGate_apply (y x : Fin 2 → Bool) :
    (czGate : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y = x then (if x 0 && x 1 then -1 else 1) else 0 := by
  rw [czGate, Gate.controlled_apply, Gate.pauliZ_apply]
  have hyx : (y = x) ↔ (y 0 = x 0 ∧ y 1 = x 1) := by
    simp [funext_iff, Fin.forall_fin_two]
  rw [if_congr hyx rfl rfl]
  cases y 0 <;> cases x 0 <;> cases y 1 <;> cases x 1 <;> simp

/-- Matrix entries of `swapGate`. -/
theorem swapGate_apply (y x : Fin 2 → Bool) :
    (swapGate : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y 0 = x 1 ∧ y 1 = x 0 then 1 else 0 := by
  unfold swapGate Gate.ofInvolutive
  rw [Gate.ofPerm_apply]
  have hiff : (y = fun i : Fin 2 ↦ if i = 0 then x 1 else x 0) ↔ (y 0 = x 1 ∧ y 1 = x 0) := by
    simp [funext_iff, Fin.forall_fin_two]
  exact if_congr hiff rfl rfl

/-- Matrix entries of `cczGate`. -/
theorem cczGate_apply (y x : Fin 3 → Bool) :
    (cczGate : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x =
      if y = x then (if x 0 && x 1 && x 2 then -1 else 1) else 0 := by
  simp only [cczGate, Matrix.diagonal_apply]
  by_cases h : y = x
  · subst h; simp
  · simp [h]

/-! ### Standard gate sets -/

/-- The gate set consisting solely of `CNOT` gates. -/
@[expose] noncomputable def cnotGateSet : Set (Σ k, Gate k) := {⟨2, Gate.cnot⟩}

/-- The Clifford gate set `{H, S, CNOT}`. -/
@[expose] noncomputable def cliffordGateSet : Set (Σ k, Gate k) :=
  {⟨1, Gate.hadamard⟩, ⟨1, phaseS⟩, ⟨2, Gate.cnot⟩}

/-- The Clifford + Toffoli gate set `{H, S, CNOT, Toffoli}`. -/
@[expose] noncomputable def cliffordToffoliGateSet : Set (Σ k, Gate k) :=
  cliffordGateSet ∪ {⟨3, Gate.toffoli⟩}

/-- The Clifford + T gate set `{H, S, CNOT, T}`. -/
@[expose] noncomputable def cliffordTGateSet : Set (Σ k, Gate k) :=
  cliffordGateSet ∪ {⟨1, Gate.phaseT⟩}

/-- The singleton set containing the `Toffoli` gate. -/
@[expose] noncomputable def toffoliOnlySet : Set (Σ k, Gate k) := {⟨3, Gate.toffoli⟩}

/-- The singleton set containing the `T` gate. -/
@[expose] noncomputable def tOnlySet : Set (Σ k, Gate k) := {⟨1, Gate.phaseT⟩}

theorem cnotGateSet_subset_clifford : cnotGateSet ⊆ cliffordGateSet := by
  intro g hg
  simp only [cnotGateSet, Set.mem_singleton_iff] at hg
  simp [cliffordGateSet, hg]

theorem cliffordGateSet_subset_cliffordToffoli : cliffordGateSet ⊆ cliffordToffoliGateSet :=
  Set.subset_union_left

theorem cliffordGateSet_subset_cliffordT : cliffordGateSet ⊆ cliffordTGateSet :=
  Set.subset_union_left

theorem isOver_mono {n : ℕ} {B₁ B₂ : Set (Σ k, Gate k)} {C : Circuit n}
    (hsub : B₁ ⊆ B₂) (hC : Circuit.IsOver B₁ C) : Circuit.IsOver B₂ C :=
  fun g hg ↦ hsub (hC g hg)

theorem isOver_nil {n : ℕ} (B : Set (Σ k, Gate k)) : Circuit.IsOver B ([] : Circuit n) :=
  fun _ hg ↦ nomatch hg

theorem isOver_cons {n : ℕ} {B : Set (Σ k, Gate k)} {g : PlacedGate n} {C : Circuit n}
    (hg : ⟨g.arity, g.gate⟩ ∈ B) (hC : Circuit.IsOver B C) : Circuit.IsOver B (g :: C) := by
  intro g' hg'
  rcases List.mem_cons.mp hg' with rfl | h'
  · exact hg
  · exact hC g' h'

theorem isOver_append {n : ℕ} {B : Set (Σ k, Gate k)} {C D : Circuit n}
    (hC : Circuit.IsOver B C) (hD : Circuit.IsOver B D) : Circuit.IsOver B (C ++ D) := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact hC g h
  · exact hD g h

theorem isOver_mapWires {m N : ℕ} {B : Set (Σ k, Gate k)} {C : Circuit m}
    (e : Fin m ↪ Fin N) (hC : Circuit.IsOver B C) : Circuit.IsOver B (C.mapWires e) := by
  intro g hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
  exact hC g' hg'

/-! ### Placed gate constructors and small Clifford/Toffoli gadgets -/

/-- Place `H` on qubit `q`. -/
@[expose] noncomputable def placedH {n : ℕ} (q : Fin n) : PlacedGate n :=
  ⟨1, Gate.hadamard, wire1 q⟩

/-- Place `S` on qubit `q`. -/
@[expose] noncomputable def placedS {n : ℕ} (q : Fin n) : PlacedGate n :=
  ⟨1, phaseS, wire1 q⟩

/-- Place `T` on qubit `q`. -/
@[expose] noncomputable def placedT {n : ℕ} (q : Fin n) : PlacedGate n :=
  ⟨1, Gate.phaseT, wire1 q⟩

/-- Place `CNOT` with control `c` and target `t` (`c ≠ t`). -/
@[expose] noncomputable def placedCNOT {n : ℕ} (c t : Fin n) (h : c ≠ t) : PlacedGate n :=
  ⟨2, Gate.cnot, wire2 c t h⟩

/-- Place `Toffoli` with controls `c₁, c₂` and target `t` (pairwise distinct). -/
@[expose] noncomputable def placedToffoli {n : ℕ} (c₁ c₂ t : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) : PlacedGate n :=
  ⟨3, Gate.toffoli, wire3 c₁ c₂ t h₁₂ h₁t h₂t⟩

/-- `S†` implemented as three `S` gates in `cliffordGateSet`. -/
@[expose] noncomputable def circuitSdg {n : ℕ} (q : Fin n) : Circuit n :=
  [placedS q, placedS q, placedS q]

/-- `Z` implemented as two `S` gates in `cliffordGateSet`. -/
@[expose] noncomputable def circuitZ {n : ℕ} (q : Fin n) : Circuit n := [placedS q, placedS q]

/-- `X` implemented as `H · Z · H` in `cliffordGateSet`. -/
@[expose] noncomputable def circuitX {n : ℕ} (q : Fin n) : Circuit n :=
  [placedH q, placedS q, placedS q, placedH q]

/-- `T†` implemented as `T · S†` (1 `T` gate) in `cliffordTGateSet`. -/
@[expose] noncomputable def circuitTdg {n : ℕ} (q : Fin n) : Circuit n :=
  placedT q :: circuitSdg q

/-- `CZ` on `(c, t)` implemented as `H_t · CNOT_{c,t} · H_t` in `cliffordGateSet`. -/
@[expose] noncomputable def circuitCZ {n : ℕ} (c t : Fin n) (h : c ≠ t) : Circuit n :=
  [placedH t, placedCNOT c t h, placedH t]

/-- `SWAP` on `(a, b)` implemented as `CNOT_{a,b} · CNOT_{b,a} · CNOT_{a,b}` in `cnotGateSet`. -/
@[expose] noncomputable def circuitSwap {n : ℕ} (a b : Fin n) (h : a ≠ b) : Circuit n :=
  [placedCNOT a b h, placedCNOT b a h.symm, placedCNOT a b h]

/-- `c(SWAP)` on control `c` and targets `(a, b)` using 1 `Toffoli` gate. -/
@[expose] noncomputable def circuitCSwap {n : ℕ} (c a b : Fin n)
    (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) : Circuit n :=
  [placedCNOT a b hab, placedToffoli c b a hcb hca hab.symm, placedCNOT a b hab]

theorem circuitSdg_isOver {n : ℕ} (q : Fin n) :
    Circuit.IsOver cliffordGateSet (circuitSdg q) := by
  refine isOver_cons ?_ (isOver_cons ?_ (isOver_cons ?_ (isOver_nil _))) <;>
    simp [cliffordGateSet, placedS]

theorem circuitZ_isOver {n : ℕ} (q : Fin n) :
    Circuit.IsOver cliffordGateSet (circuitZ q) := by
  refine isOver_cons ?_ (isOver_cons ?_ (isOver_nil _)) <;> simp [cliffordGateSet, placedS]

theorem circuitX_isOver {n : ℕ} (q : Fin n) :
    Circuit.IsOver cliffordGateSet (circuitX q) := by
  refine isOver_cons ?_ (isOver_cons ?_ (isOver_cons ?_ (isOver_cons ?_ (isOver_nil _)))) <;>
    simp [cliffordGateSet, placedH, placedS]

theorem circuitTdg_isOver {n : ℕ} (q : Fin n) :
    Circuit.IsOver cliffordTGateSet (circuitTdg q) :=
  isOver_cons (by simp [cliffordTGateSet, placedT])
    (isOver_mono cliffordGateSet_subset_cliffordT (circuitSdg_isOver q))

theorem circuitCZ_isOver {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    Circuit.IsOver cliffordGateSet (circuitCZ c t h) := by
  refine isOver_cons ?_ (isOver_cons ?_ (isOver_cons ?_ (isOver_nil _))) <;>
    simp [cliffordGateSet, placedH, placedCNOT]

theorem circuitSwap_isOver {n : ℕ} (a b : Fin n) (h : a ≠ b) :
    Circuit.IsOver cnotGateSet (circuitSwap a b h) := by
  refine isOver_cons ?_ (isOver_cons ?_ (isOver_cons ?_ (isOver_nil _))) <;>
    simp [cnotGateSet, placedCNOT]

theorem circuitCSwap_isOver {n : ℕ} (c a b : Fin n)
    (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) :
    Circuit.IsOver cliffordToffoliGateSet (circuitCSwap c a b hca hcb hab) := by
  refine isOver_cons ?_ (isOver_cons ?_ (isOver_cons ?_ (isOver_nil _))) <;>
    simp [cliffordToffoliGateSet, cliffordGateSet, placedCNOT, placedToffoli]

theorem circuitSdg_matrix {n : ℕ} (q : Fin n) :
    Circuit.matrix (circuitSdg q) = place (wire1 q) phaseSdg := by
  simp only [circuitSdg, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, placedS,
    PlacedGate.matrix, phaseSdg, map_mul, mul_assoc]

theorem circuitZ_matrix {n : ℕ} (q : Fin n) :
    Circuit.matrix (circuitZ q) = place (wire1 q) Gate.pauliZ := by
  simp only [circuitZ, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, placedS,
    PlacedGate.matrix, ← map_mul, phaseS_mul_self]

theorem circuitTdg_matrix {n : ℕ} (q : Fin n) :
    Circuit.matrix (circuitTdg q) = place (wire1 q) phaseTdg := by
  simp only [circuitTdg, Circuit.matrix_cons, circuitSdg_matrix, placedT, PlacedGate.matrix,
    phaseTdg, map_mul]

/-- `H * Z * H = X`. -/
theorem hadamard_mul_pauliZ_mul_hadamard :
    Gate.hadamard * Gate.pauliZ * Gate.hadamard = Gate.not := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply, sum_fin1_bool]
  simp only [Matrix.mul_apply, sum_fin1_bool, Gate.hadamard_apply, Gate.pauliZ_apply,
    Gate.not_apply]
  have hsq : ((Real.sqrt 2)⁻¹ : ℂ) ^ 2 = 1 / 2 := by
    rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hyx : (y = fun _ ↦ !x 0) ↔ y 0 = !x 0 :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
  rw [if_congr hyx rfl rfl]
  cases y 0 <;> cases x 0 <;> simp <;> ring_nf <;> rw [hsq] <;> ring

theorem circuitX_matrix {n : ℕ} (q : Fin n) :
    Circuit.matrix (circuitX q) = place (wire1 q) Gate.not := by
  simp only [circuitX, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, placedH, placedS,
    PlacedGate.matrix, ← map_mul]
  congr 1
  calc Gate.hadamard * phaseS * phaseS * Gate.hadamard
      = Gate.hadamard * (phaseS * phaseS) * Gate.hadamard := by simp [mul_assoc]
    _ = Gate.hadamard * Gate.pauliZ * Gate.hadamard := by rw [phaseS_mul_self]
    _ = Gate.not := hadamard_mul_pauliZ_mul_hadamard

private lemma cnot_apply_pair (y x : Fin 2 → Bool) :
    (Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y 0 = x 0 ∧ y 1 = (x 1 ^^ x 0) then 1 else 0 := by
  rw [Gate.cnot_apply]
  have h : (y = Function.update x 1 (x 1 ^^ x 0)) ↔ (y 0 = x 0 ∧ y 1 = (x 1 ^^ x 0)) := by
    simp [funext_iff, Fin.forall_fin_two]
  exact if_congr h rfl rfl

private lemma place_h1_apply_pair (y x : Fin 2 → Bool) :
    (place (wire1 (1 : Fin 2)) Gate.hadamard : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y 0 = x 0 then (if y 1 && x 1 then -((Real.sqrt 2 : ℂ)⁻¹) else (Real.sqrt 2 : ℂ)⁻¹)
      else 0 := by
  rw [place_apply, Gate.hadamard_apply]
  have h : (∀ j : Fin 2, (¬∃ i : Fin 1, wire1 (1 : Fin 2) i = j) → y j = x j) ↔ y 0 = x 0 := by
    simp [Fin.forall_fin_two]
  rw [if_congr h rfl rfl]
  by_cases h0 : y 0 = x 0
  · rw [ite_eq_left h0, ite_eq_left h0]
    simp only [Function.comp_apply, wire1_apply]
    by_cases h1 : (y 1 && x 1) = true <;> simp [h1]
  · rw [ite_eq_right h0, ite_eq_right h0]

private lemma place_cnot10_apply_pair (y x : Fin 2 → Bool) :
    (place (wire2 (1 : Fin 2) 0 (by decide)) Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
        y x = if y 1 = x 1 ∧ y 0 = (x 0 ^^ x 1) then 1 else 0 := by
  rw [place_apply, cnot_apply_pair]
  have h : ∀ j : Fin 2, (¬∃ i : Fin 2, wire2 (1 : Fin 2) 0 (by decide) i = j) → y j = x j := by
    intro j hj
    fin_cases j
    · exact absurd ⟨1, rfl⟩ hj
    · exact absurd ⟨0, rfl⟩ hj
  rw [ite_eq_left h]
  rfl

/-- 2-qubit identity `(I ⊗ H) · CNOT_{0,1} · (I ⊗ H) = CZ`. -/
private theorem czGate_eq_twoQubit :
    place (wire1 (1 : Fin 2)) Gate.hadamard * Gate.cnot * place (wire1 (1 : Fin 2)) Gate.hadamard =
      czGate := by
  have hsq : ((Real.sqrt 2)⁻¹ : ℂ) ^ 2 = 1 / 2 := by
    rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply, sum_fin2_bool]
  simp only [Matrix.mul_apply, sum_fin2_bool, place_h1_apply_pair, cnot_apply_pair, czGate_apply,
    Fintype.sum_bool]
  have hyx : (y = x) ↔ (y 0 = x 0 ∧ y 1 = x 1) := by simp [funext_iff, Fin.forall_fin_two]
  rw [if_congr hyx rfl rfl]
  cases y 0 <;> cases y 1 <;> cases x 0 <;> cases x 1 <;>
    simp <;> ring_nf <;> rw [hsq] <;> ring

/-- `circuitCZ c t h` implements `place (wire2 c t h) czGate`. -/
theorem circuitCZ_matrix {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    Circuit.matrix (circuitCZ c t h) = place (wire2 c t h) czGate := by
  have hw1 : (wire1 (1 : Fin 2)).trans (wire2 c t h) = wire1 t := by
    ext i; fin_cases i; rfl
  have hH : (placedH t).matrix = place (wire2 c t h) (place (wire1 (1 : Fin 2)) Gate.hadamard) := by
    rw [← place_trans, hw1]; rfl
  have hC : (placedCNOT c t h).matrix = place (wire2 c t h) Gate.cnot := rfl
  rw [circuitCZ, Circuit.matrix_cons, Circuit.matrix_cons, Circuit.matrix_cons, Circuit.matrix_nil,
    one_mul, hH, hC, ← map_mul, ← map_mul, czGate_eq_twoQubit]

/-- 2-qubit identity `CNOT_{0,1} · CNOT_{1,0} · CNOT_{0,1} = SWAP`. -/
private theorem swapGate_eq_twoQubit :
    Gate.cnot * place (wire2 (1 : Fin 2) 0 (by decide)) Gate.cnot * Gate.cnot = swapGate := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply, sum_fin2_bool]
  simp only [Matrix.mul_apply, sum_fin2_bool, cnot_apply_pair, place_cnot10_apply_pair,
    swapGate_apply, Fintype.sum_bool]
  cases y 0 <;> cases y 1 <;> cases x 0 <;> cases x 1 <;> simp

/-- `circuitSwap a b h` implements `place (wire2 a b h) swapGate`. -/
theorem circuitSwap_matrix {n : ℕ} (a b : Fin n) (h : a ≠ b) :
    Circuit.matrix (circuitSwap a b h) = place (wire2 a b h) swapGate := by
  have hwrev : (wire2 (1 : Fin 2) 0 (by decide)).trans (wire2 a b h) = wire2 b a h.symm := by
    ext i; fin_cases i <;> rfl
  have hC1 : (placedCNOT a b h).matrix = place (wire2 a b h) Gate.cnot := rfl
  have hC2 : (placedCNOT b a h.symm).matrix =
      place (wire2 a b h) (place (wire2 (1 : Fin 2) 0 (by decide)) Gate.cnot) := by
    rw [← place_trans, hwrev]; rfl
  rw [circuitSwap, Circuit.matrix_cons, Circuit.matrix_cons, Circuit.matrix_cons,
    Circuit.matrix_nil, one_mul, hC1, hC2, ← map_mul, ← map_mul, swapGate_eq_twoQubit]

/-- Matrix action of `placedCNOT c t h` on basis strings. -/
theorem placedCNOT_matrix_apply {n : ℕ} (c t : Fin n) (h : c ≠ t) (y x : Fin n → Bool) :
    ((placedCNOT c t h).matrix : Matrix _ _ ℂ) y x =
      if y = Function.update x t (x t ^^ x c) then 1 else 0 := by
  rw [PlacedGate.matrix_apply]
  change (if ∀ j, (¬∃ i : Fin 2, wire2 c t h i = j) → y j = x j then
      (Gate.cnot : Matrix _ _ ℂ) (y ∘ wire2 c t h) (x ∘ wire2 c t h) else 0) = _
  rw [Gate.cnot_apply]
  have hiff : ((∀ j, (¬∃ i : Fin 2, wire2 c t h i = j) → y j = x j) ∧
      y ∘ wire2 c t h = Function.update (x ∘ wire2 c t h) 1 ((x ∘ wire2 c t h) 1 ^^
        (x ∘ wire2 c t h) 0)) ↔ y = Function.update x t (x t ^^ x c) := by
    constructor
    · rintro ⟨hoff, hon⟩
      funext j
      by_cases hjc : j = c
      · subst hjc
        have h0 := congrFun hon 0
        simp only [Function.comp_apply, wire2_zero,
          Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h0
        rw [h0, Function.update_of_ne h]
      · by_cases hjt : j = t
        · subst hjt
          have h1 := congrFun hon 1
          simp only [Function.comp_apply, wire2_one, wire2_zero, Function.update_self] at h1
          rw [h1, Function.update_self]
        · rw [hoff j (by
              rintro ⟨i, hi⟩
              fin_cases i
              · exact hjc hi.symm
              · exact hjt hi.symm),
            Function.update_of_ne hjt]
    · intro hy
      refine ⟨fun j hj ↦ ?_, ?_⟩
      · rw [hy, Function.update_of_ne]
        intro hjt; exact hj ⟨1, hjt.symm⟩
      · funext i
        fin_cases i
        · simp [hy, Function.update_of_ne h]
        · simp [hy]
  rw [← ite_and, if_congr hiff rfl rfl]

/-- Matrix action of `placedToffoli c₁ c₂ t` on basis strings. -/
theorem placedToffoli_matrix_apply {n : ℕ} (c₁ c₂ t : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) (y x : Fin n → Bool) :
    ((placedToffoli c₁ c₂ t h₁₂ h₁t h₂t).matrix : Matrix _ _ ℂ) y x =
      if y = Function.update x t (x t ^^ (x c₁ && x c₂)) then 1 else 0 := by
  rw [PlacedGate.matrix_apply]
  change (if ∀ j, (¬∃ i : Fin 3, wire3 c₁ c₂ t h₁₂ h₁t h₂t i = j) → y j = x j then
      (Gate.toffoli : Matrix _ _ ℂ) (y ∘ wire3 c₁ c₂ t h₁₂ h₁t h₂t)
        (x ∘ wire3 c₁ c₂ t h₁₂ h₁t h₂t) else 0) = _
  have htof : ∀ a b : Fin 3 → Bool,
      (Gate.toffoli : Matrix _ _ ℂ) a b =
        if a = Function.update b 2 (b 2 ^^ (b 0 && b 1)) then 1 else 0 := fun a b ↦
    Gate.ofPerm_apply _ a b
  rw [htof]
  have hiff : ((∀ j, (¬∃ i : Fin 3, wire3 c₁ c₂ t h₁₂ h₁t h₂t i = j) → y j = x j) ∧
      y ∘ wire3 c₁ c₂ t h₁₂ h₁t h₂t =
        Function.update (x ∘ wire3 c₁ c₂ t h₁₂ h₁t h₂t) 2
          ((x ∘ wire3 c₁ c₂ t h₁₂ h₁t h₂t) 2 ^^
            ((x ∘ wire3 c₁ c₂ t h₁₂ h₁t h₂t) 0 && (x ∘ wire3 c₁ c₂ t h₁₂ h₁t h₂t) 1))) ↔
      y = Function.update x t (x t ^^ (x c₁ && x c₂)) := by
    constructor
    · rintro ⟨hoff, hon⟩
      funext j
      by_cases hj1 : j = c₁
      · subst hj1
        have h0 := congrFun hon 0
        simp only [Function.comp_apply, wire3_zero,
          Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2)] at h0
        rw [h0, Function.update_of_ne h₁t]
      · by_cases hj2 : j = c₂
        · subst hj2
          have h1 := congrFun hon 1
          simp only [Function.comp_apply, wire3_one,
            Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)] at h1
          rw [h1, Function.update_of_ne h₂t]
        · by_cases hjt : j = t
          · subst hjt
            have h2 := congrFun hon 2
            simp only [Function.comp_apply, wire3_two, wire3_zero, wire3_one,
              Function.update_self] at h2
            rw [h2, Function.update_self]
          · rw [hoff j (by
              rintro ⟨i, hi⟩
              fin_cases i
              · exact hj1 hi.symm
              · exact hj2 hi.symm
              · exact hjt hi.symm), Function.update_of_ne hjt]
    · intro hy
      refine ⟨fun j hj ↦ ?_, ?_⟩
      · rw [hy, Function.update_of_ne]
        intro hjt; exact hj ⟨2, hjt.symm⟩
      · funext i
        fin_cases i
        · simp [hy, Function.update_of_ne h₁t]
        · simp [hy, Function.update_of_ne h₂t]
        · simp [hy]
  rw [← ite_and, if_congr hiff rfl rfl]

/-! ### Controlled unitaries (Section 2.2) -/

private lemma sum_finSucc_bool {n : ℕ} {M : Type*} [AddCommMonoid M]
    (f : (Fin (n + 1) → Bool) → M) :
    ∑ z : Fin (n + 1) → Bool, f z =
      (∑ x : Fin n → Bool, f (Fin.cons true x)) +
      (∑ x : Fin n → Bool, f (Fin.cons false x)) := by
  let eqv : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
    { toFun := fun z ↦ (z 0, z ∘ Fin.succ)
      invFun := fun p ↦ Fin.cons p.1 p.2
      left_inv := fun z ↦ by funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
      right_inv := fun p ↦ by ext <;> rfl }
  rw [← Fintype.sum_equiv eqv.symm (fun p ↦ f (Fin.cons p.1 p.2)) f (fun _ ↦ rfl),
    Fintype.sum_prod_type, Fintype.sum_bool]

/-- The `(n + 1)`-qubit controlled unitary `c(U)` with qubit `0` as control and qubits `1..n` as
target (`c(U)(|0⟩ ⊗ |x⟩) = |0⟩ ⊗ |x⟩`, `c(U)(|1⟩ ⊗ |x⟩) = |1⟩ ⊗ U |x⟩`). -/
noncomputable def controlledUnitary {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ) :
    unitaryGroup (Fin (n + 1) → Bool) ℂ :=
  ⟨Matrix.of fun y x ↦
      if y 0 = x 0 then
        if x 0 then (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (y ∘ Fin.succ) (x ∘ Fin.succ)
        else if y ∘ Fin.succ = x ∘ Fin.succ then 1 else 0
      else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    have hU : (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
        star (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff.mp U.2
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply, sum_finSucc_bool]
    have hcons (b : Bool) (z : Fin n → Bool) : (Fin.cons b z) ∘ Fin.succ = z := rfl
    simp only [Matrix.star_apply, Matrix.of_apply, Fin.cons_zero, hcons]
    have hyx : (y = x) ↔ (y 0 = x 0 ∧ y ∘ Fin.succ = x ∘ Fin.succ) :=
      ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h0, hs⟩ ↦ funext (Fin.cases h0 fun j ↦ congrFun hs j)⟩
    rw [if_congr hyx rfl rfl]
    cases hy0 : y 0 <;> cases hx0 : x 0
    · simp only [↓reduceIte, Bool.false_eq_true, zero_mul, sum_const_zero, zero_add, true_and]
      rw [Finset.sum_eq_single (x ∘ Fin.succ)]
      · by_cases h : y ∘ Fin.succ = x ∘ Fin.succ <;> simp [h]
      · intro z _ hz; simp [Ne.symm hz]
      · intro hx; exact absurd (Finset.mem_univ _) hx
    · simp
    · simp
    · simp only [↓reduceIte, Bool.true_eq_false, zero_mul, sum_const_zero, add_zero, true_and]
      have h1 := congrFun (congrFun hU (y ∘ Fin.succ)) (x ∘ Fin.succ)
      rw [Matrix.mul_apply, Matrix.one_apply] at h1
      simpa [Matrix.star_apply] using h1⟩

/-- Matrix entries of `controlledUnitary U`. -/
theorem controlledUnitary_apply {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ)
    (y x : Fin (n + 1) → Bool) :
    (controlledUnitary U : Matrix _ _ ℂ) y x =
      if y 0 = x 0 then
        if x 0 then (U : Matrix _ _ ℂ) (y ∘ Fin.succ) (x ∘ Fin.succ)
        else if y ∘ Fin.succ = x ∘ Fin.succ then 1 else 0
      else 0 := by
  unfold controlledUnitary; rfl

/-- Target-register embedding `Fin n ↪ Fin (n + 1)` skipping control qubit `0`. -/
@[expose] def targetEmb (n : ℕ) : Fin n ↪ Fin (n + 1) := Fin.succEmb n

/-- Place an `n`-qubit unitary `U` on the target register `1..n` (`I ⊗ U`). -/
@[expose] noncomputable def placeTarget {n : ℕ} :
    unitaryGroup (Fin n → Bool) ℂ →* unitaryGroup (Fin (n + 1) → Bool) ℂ :=
  place (targetEmb n)

theorem placeTarget_apply {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ)
    (y x : Fin (n + 1) → Bool) :
    (placeTarget U : Matrix _ _ ℂ) y x =
      if y 0 = x 0 then (U : Matrix _ _ ℂ) (y ∘ Fin.succ) (x ∘ Fin.succ) else 0 := by
  rw [placeTarget, place_apply]
  have hiff : (∀ j : Fin (n + 1), (¬∃ i : Fin n, targetEmb n i = j) → y j = x j) ↔ y 0 = x 0 := by
    constructor
    · intro h
      exact h 0 (fun ⟨i, hi⟩ ↦ Fin.succ_ne_zero i hi)
    · intro h0 j
      refine Fin.cases (fun _ ↦ h0) (fun i hj ↦ absurd ⟨i, rfl⟩ hj) j
  exact if_congr hiff rfl rfl

/-- `c(I) = I`. -/
theorem controlledUnitary_one {n : ℕ} :
    controlledUnitary (1 : unitaryGroup (Fin n → Bool) ℂ) = 1 := by
  apply Subtype.ext
  ext y x
  rw [controlledUnitary_apply, OneMemClass.coe_one, OneMemClass.coe_one, Matrix.one_apply,
    Matrix.one_apply]
  have hyx : (y = x) ↔ (y 0 = x 0 ∧ y ∘ Fin.succ = x ∘ Fin.succ) :=
    ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h0, hs⟩ ↦ funext (Fin.cases h0 fun j ↦ congrFun hs j)⟩
  rw [if_congr hyx rfl rfl]
  cases y 0 <;> cases x 0 <;> simp

/-- `c(U * V) = c(U) * c(V)` (Section 2.2). -/
theorem controlledUnitary_mul {n : ℕ} (U V : unitaryGroup (Fin n → Bool) ℂ) :
    controlledUnitary (U * V) = controlledUnitary U * controlledUnitary V := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, sum_finSucc_bool, controlledUnitary_apply]
  have hcons (b : Bool) (z : Fin n → Bool) : (Fin.cons b z) ∘ Fin.succ = z := rfl
  simp only [controlledUnitary_apply, Fin.cons_zero, hcons]
  cases hy0 : y 0 <;> cases hx0 : x 0
  · simp only [↓reduceIte, Bool.false_eq_true, zero_mul, sum_const_zero, zero_add]
    rw [Finset.sum_eq_single (x ∘ Fin.succ)]
    · by_cases h : y ∘ Fin.succ = x ∘ Fin.succ <;> simp [h]
    · intro z _ hz; simp [hz]
    · intro hx; exact absurd (Finset.mem_univ _) hx
  · simp
  · simp
  · simp only [↓reduceIte, Bool.true_eq_false, zero_mul, sum_const_zero, add_zero,
      Submonoid.coe_mul, Matrix.mul_apply]

/-- `c(U⁻¹) = c(U)⁻¹`. -/
theorem controlledUnitary_inv {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ) :
    controlledUnitary (U⁻¹) = (controlledUnitary U)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← controlledUnitary_mul, inv_mul_cancel, controlledUnitary_one]

/-- `c(U * V * U⁻¹) = (I ⊗ U) * c(V) * (I ⊗ U⁻¹)` (Section 2.2). -/
theorem controlledUnitary_conj {n : ℕ} (U V : unitaryGroup (Fin n → Bool) ℂ) :
    controlledUnitary (U * V * U⁻¹) =
      placeTarget U * controlledUnitary V * placeTarget U⁻¹ := by
  have hcons (b : Bool) (z : Fin n → Bool) : (Fin.cons b z) ∘ Fin.succ = z := rfl
  have hmul : ∀ a b : Fin (n + 1) → Bool,
      ((placeTarget U * controlledUnitary V : unitaryGroup _ ℂ) : Matrix _ _ ℂ) a b =
        if a 0 = b 0 then
          if b 0 then ((U * V : unitaryGroup _ ℂ) : Matrix _ _ ℂ) (a ∘ Fin.succ) (b ∘ Fin.succ)
          else (U : Matrix _ _ ℂ) (a ∘ Fin.succ) (b ∘ Fin.succ)
        else 0 := by
    intro a b
    rw [Submonoid.coe_mul, Matrix.mul_apply, sum_finSucc_bool]
    simp only [placeTarget_apply, controlledUnitary_apply, Fin.cons_zero, hcons]
    cases ha0 : a 0 <;> cases hb0 : b 0
    · simp only [↓reduceIte, Bool.false_eq_true, zero_mul, sum_const_zero, zero_add]
      rw [Finset.sum_eq_single (b ∘ Fin.succ)]
      · simp
      · intro z _ hz; simp [hz]
      · intro hb; exact absurd (Finset.mem_univ _) hb
    · simp
    · simp
    · simp only [↓reduceIte, Bool.true_eq_false, zero_mul, sum_const_zero, add_zero,
        Submonoid.coe_mul, Matrix.mul_apply]
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, sum_finSucc_bool, controlledUnitary_apply]
  simp only [hmul, placeTarget_apply, Fin.cons_zero, hcons]
  cases hy0 : y 0 <;> cases hx0 : x 0
  · simp only [↓reduceIte, Bool.false_eq_true, zero_mul, sum_const_zero, zero_add]
    have hinv : U.1 * (U⁻¹).1 = 1 := by simp
    have h1 := congrFun (congrFun hinv (y ∘ Fin.succ)) (x ∘ Fin.succ)
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    exact h1.symm
  · simp
  · simp
  · simp only [↓reduceIte, Bool.true_eq_false, zero_mul, sum_const_zero, add_zero,
      Submonoid.coe_mul, Matrix.mul_apply]

/-- Controlled unitary as a `MonoidHom`. -/
noncomputable def controlledUnitaryHom (n : ℕ) :
    unitaryGroup (Fin n → Bool) ℂ →* unitaryGroup (Fin (n + 1) → Bool) ℂ where
  toFun := controlledUnitary
  map_one' := controlledUnitary_one
  map_mul' := controlledUnitary_mul

/-- Embedding of the first `m` qubits into an `(m + a)`-qubit register. -/
@[expose] def mainEmb (m a : ℕ) : Fin m ↪ Fin (m + a) := Fin.castAddEmb a

/-- Embedding of the last `a` ancilla qubits into an `(m + a)`-qubit register. -/
@[expose] def ancEmb (m a : ℕ) : Fin a ↪ Fin (m + a) := Fin.natAddEmb m

/-- An `(m + a)`-qubit unitary `W` implements `U` with `a` **clean ancillas** (initialized in
`|0^a⟩` and restored to `|0^a⟩`). -/
@[expose] def ImplementsWithCleanAncillas {m a : ℕ}
    (W : unitaryGroup (Fin (m + a) → Bool) ℂ) (U : unitaryGroup (Fin m → Bool) ℂ) : Prop :=
  ∀ y x : Fin (m + a) → Bool,
    (∀ j : Fin a, x (ancEmb m a j) = false) →
    (W : Matrix _ _ ℂ) y x =
      if ∀ j : Fin a, y (ancEmb m a j) = false then
        (U : Matrix _ _ ℂ) (y ∘ mainEmb m a) (x ∘ mainEmb m a)
      else 0

/-- An `(m + a)`-qubit unitary `W` implements `U` with `a` **borrowed ancillas** (initialized in
an arbitrary state and restored unchanged), i.e., `W = U ⊗ I_a`. -/
@[expose] def ImplementsWithBorrowedAncillas {m a : ℕ}
    (W : unitaryGroup (Fin (m + a) → Bool) ℂ) (U : unitaryGroup (Fin m → Bool) ℂ) : Prop :=
  W = place (mainEmb m a) U

theorem ImplementsWithBorrowedAncillas.toClean {m a : ℕ}
    {W : unitaryGroup (Fin (m + a) → Bool) ℂ} {U : unitaryGroup (Fin m → Bool) ℂ}
    (h : ImplementsWithBorrowedAncillas W U) : ImplementsWithCleanAncillas W U := by
  intro y x hx
  rw [h, place_apply]
  have hiff : (∀ j : Fin (m + a), (¬∃ i : Fin m, mainEmb m a i = j) → y j = x j) ↔
      ∀ j : Fin a, y (ancEmb m a j) = false := by
    constructor
    · intro hall j
      have hnot : ¬∃ i : Fin m, mainEmb m a i = ancEmb m a j := by
        rintro ⟨i, hi⟩
        have := congrArg Fin.val hi
        simp only [mainEmb, ancEmb, Fin.castAddEmb_apply, Fin.natAddEmb_apply,
          Fin.val_castAdd, Fin.val_natAdd] at this
        omega
      rw [hall (ancEmb m a j) hnot, hx j]
    · intro hall j hj
      by_cases hlt : j.1 < m
      · exfalso
        exact hj ⟨⟨j.1, hlt⟩, Fin.ext rfl⟩
      · have hj' : j = ancEmb m a ⟨j.1 - m, by omega⟩ := by
          apply Fin.ext
          simp only [ancEmb, Fin.natAddEmb_apply, Fin.val_natAdd]
          omega
        rw [hj', hall, hx]
  exact if_congr hiff rfl rfl

theorem implementsWithCleanAncillas_zero {m : ℕ}
    (W U : unitaryGroup (Fin m → Bool) ℂ) :
    ImplementsWithCleanAncillas (a := 0) W U ↔ W = U := by
  have hcast : (mainEmb m 0 : Fin m → Fin (m + 0)) = id := by
    funext i; apply Fin.ext; rfl
  constructor
  · intro h
    apply Subtype.ext
    ext y x
    have h1 := h y x (fun j ↦ Fin.elim0 j)
    simpa [hcast] using h1
  · rintro rfl y x _
    simp [hcast]

/-! ### Binary parity matrices and CNOT circuit synthesis (Section 2.1) -/

/-- Canonical equivalence `Bool ≃ ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
@[expose] def boolToZMod2 : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun z := decide (z ≠ 0)
  left_inv b := by cases b <;> rfl
  right_inv z := by fin_cases z <;> rfl

/-- Convert a Boolean vector `Fin n → Bool` to a binary vector `Fin n → ZMod 2`. -/
@[expose] def vecBoolToZMod2 {n : ℕ} : (Fin n → Bool) ≃ (Fin n → ZMod 2) :=
  Equiv.arrowCongr (Equiv.refl (Fin n)) boolToZMod2

@[simp] theorem boolToZMod2_false : boolToZMod2 false = 0 := rfl
@[simp] theorem boolToZMod2_true : boolToZMod2 true = 1 := rfl

theorem boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (a ^^ b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> rfl

theorem boolToZMod2_and (a b : Bool) :
    boolToZMod2 (a && b) = boolToZMod2 a * boolToZMod2 b := by
  cases a <;> cases b <;> rfl

/-- The `n`-qubit permutation unitary `|x⟩ ↦ |A x⟩` associated to an invertible binary matrix
`A : GL (Fin n) (ZMod 2)` (Section 2.1, Eq. (1)). -/
noncomputable def cnotUnitary {n : ℕ} (A : GL (Fin n) (ZMod 2)) :
    unitaryGroup (Fin n → Bool) ℂ :=
  Gate.ofPerm
    { toFun := fun x ↦ vecBoolToZMod2.symm ((A : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ
        vecBoolToZMod2 x)
      invFun := fun y ↦ vecBoolToZMod2.symm ((A⁻¹ : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ
        vecBoolToZMod2 y)
      left_inv := fun x ↦ by simp [Matrix.mulVec_mulVec]
      right_inv := fun y ↦ by simp [Matrix.mulVec_mulVec] }

/-- Matrix entries of `cnotUnitary A`: `⟨y| U_A |x⟩ = 1` iff `y = A x` over `ZMod 2`. -/
theorem cnotUnitary_apply {n : ℕ} (A : GL (Fin n) (ZMod 2)) (y x : Fin n → Bool) :
    (cnotUnitary A : Matrix _ _ ℂ) y x =
      if vecBoolToZMod2 y = (A : Matrix _ _ (ZMod 2)) *ᵥ vecBoolToZMod2 x then 1 else 0 := by
  rw [cnotUnitary, Gate.ofPerm_apply]
  have hiff : y = vecBoolToZMod2.symm ((A : Matrix _ _ (ZMod 2)) *ᵥ vecBoolToZMod2 x) ↔
      vecBoolToZMod2 y = (A : Matrix _ _ (ZMod 2)) *ᵥ vecBoolToZMod2 x := by
    rw [Equiv.eq_symm_apply]
  exact if_congr hiff rfl rfl

/-- `cnotUnitary 1 = 1`. -/
theorem cnotUnitary_one {n : ℕ} : cnotUnitary (1 : GL (Fin n) (ZMod 2)) = 1 := by
  apply Subtype.ext
  ext y x
  rw [cnotUnitary_apply, OneMemClass.coe_one, Matrix.one_apply]
  simp only [Units.val_one, Matrix.one_mulVec, Equiv.apply_eq_iff_eq]

/-- Appending CNOT circuits multiplies their parity matrices (Section 2.1). -/
theorem cnotUnitary_mul {n : ℕ} (A B : GL (Fin n) (ZMod 2)) :
    cnotUnitary (A * B) = cnotUnitary A * cnotUnitary B := by
  apply Subtype.ext
  ext y x
  rw [cnotUnitary_apply, Submonoid.coe_mul, Matrix.mul_apply]
  let z₀ : Fin n → Bool := vecBoolToZMod2.symm ((B : Matrix _ _ (ZMod 2)) *ᵥ vecBoolToZMod2 x)
  rw [Finset.sum_eq_single z₀]
  · have hz0 : vecBoolToZMod2 z₀ = (B : Matrix _ _ (ZMod 2)) *ᵥ vecBoolToZMod2 x :=
      vecBoolToZMod2.apply_symm_apply _
    rw [cnotUnitary_apply, cnotUnitary_apply, hz0, ite_eq_left rfl, mul_one, Units.val_mul,
      Matrix.mulVec_mulVec]
  · intro z _ hz
    have hne : vecBoolToZMod2 z ≠ (B : Matrix _ _ (ZMod 2)) *ᵥ vecBoolToZMod2 x := fun h ↦
      hz (vecBoolToZMod2.injective (by simpa [z₀] using h))
    simp [cnotUnitary_apply, hne]
  · intro hz; exact absurd (Finset.mem_univ z₀) hz

theorem cnotUnitary_inv {n : ℕ} (A : GL (Fin n) (ZMod 2)) :
    cnotUnitary (A⁻¹) = (cnotUnitary A)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← cnotUnitary_mul, inv_mul_cancel, cnotUnitary_one]

/-- `cnotUnitary` is injective: distinct parity matrices give distinct unitaries. -/
theorem cnotUnitary_injective {n : ℕ} :
    Function.Injective (cnotUnitary (n := n)) := by
  intro A B hAB
  apply Units.ext
  ext i j
  let ej : Fin n → Bool := fun k ↦ decide (k = j)
  have hej : vecBoolToZMod2 ej = Pi.single j (1 : ZMod 2) := by
    funext k
    by_cases hkj : k = j
    · subst hkj; simp [ej, vecBoolToZMod2]
    · simp [ej, vecBoolToZMod2, hkj]
  let y : Fin n → Bool := vecBoolToZMod2.symm ((A : Matrix _ _ (ZMod 2)) *ᵥ vecBoolToZMod2 ej)
  have h1 := congrFun (congrFun (congrArg Subtype.val hAB) y) ej
  rw [cnotUnitary_apply, cnotUnitary_apply] at h1
  have hyA : vecBoolToZMod2 y = (A : Matrix _ _ (ZMod 2)) *ᵥ vecBoolToZMod2 ej := by simp [y]
  rw [ite_eq_left hyA] at h1
  have hyB : vecBoolToZMod2 y = (B : Matrix _ _ (ZMod 2)) *ᵥ vecBoolToZMod2 ej := by
    by_contra hne
    rw [ite_eq_right hne] at h1
    exact one_ne_zero h1
  have hcol := congrFun (hyA.symm.trans hyB) i
  rw [hej, Matrix.mulVec_single, Matrix.mulVec_single] at hcol
  simpa using hcol

/-- Elementary row-addition involution `E_{t, c} = transvection t c 1` for `CNOT_{c, t}`. -/
def cnotTransvection {n : ℕ} (c t : Fin n) (h : c ≠ t) : GL (Fin n) (ZMod 2) :=
  ⟨Matrix.transvection t c (1 : ZMod 2), Matrix.transvection t c (1 : ZMod 2),
    by
      have h1 := Matrix.transvection_mul_transvection_same t c h.symm (1 : ZMod 2) 1
      have h2 : (1 : ZMod 2) + 1 = 0 := rfl
      rw [h2, Matrix.transvection_zero] at h1
      exact h1,
    by
      have h1 := Matrix.transvection_mul_transvection_same t c h.symm (1 : ZMod 2) 1
      have h2 : (1 : ZMod 2) + 1 = 0 := rfl
      rw [h2, Matrix.transvection_zero] at h1
      exact h1⟩

theorem cnotTransvection_val {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    (cnotTransvection c t h).val = Matrix.transvection t c 1 := by rfl

/-- A single placed `CNOT_{c, t}` gate has parity matrix `cnotTransvection c t h`. -/
theorem placedCNOT_matrix_eq_cnotUnitary {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    (placedCNOT c t h).matrix = cnotUnitary (cnotTransvection c t h) := by
  apply Subtype.ext
  ext y x
  rw [placedCNOT_matrix_apply, cnotUnitary_apply]
  have hvec : vecBoolToZMod2 (Function.update x t (x t ^^ x c)) =
      (cnotTransvection c t h : Matrix _ _ (ZMod 2)) *ᵥ vecBoolToZMod2 x := by
    funext i
    change boolToZMod2 (Function.update x t (x t ^^ x c) i) =
      (Matrix.transvection t c (1 : ZMod 2) *ᵥ vecBoolToZMod2 x) i
    by_cases hit : i = t
    · subst hit
      rw [Function.update_self, boolToZMod2_xor]
      simp only [Matrix.mulVec, dotProduct, Matrix.transvection, Matrix.add_apply,
        Matrix.one_apply, Matrix.single, Matrix.of_apply, add_mul, true_and]
      rw [Finset.sum_add_distrib]
      have h1 : (∑ j : Fin n, (if i = j then (1 : ZMod 2) else 0) * vecBoolToZMod2 x j) =
          boolToZMod2 (x i) := by
        rw [Finset.sum_eq_single i]
        · simp [vecBoolToZMod2]
        · intro j _ hji; simp [Ne.symm hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have h2 : (∑ j : Fin n, (if c = j then (1 : ZMod 2) else 0) * vecBoolToZMod2 x j) =
          boolToZMod2 (x c) := by
        rw [Finset.sum_eq_single c]
        · simp [vecBoolToZMod2]
        · intro j _ hjc; simp [Ne.symm hjc]
        · intro hc; exact absurd (Finset.mem_univ c) hc
      rw [h1, h2]
    · rw [Function.update_of_ne hit]
      simp only [Matrix.mulVec, dotProduct, Matrix.transvection, Matrix.add_apply,
        Matrix.one_apply, Matrix.single, Matrix.of_apply, add_mul]
      rw [Finset.sum_add_distrib]
      have h1 : (∑ j : Fin n, (if i = j then (1 : ZMod 2) else 0) * vecBoolToZMod2 x j) =
          boolToZMod2 (x i) := by
        rw [Finset.sum_eq_single i]
        · simp [vecBoolToZMod2]
        · intro j _ hji; simp [Ne.symm hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have h2 : (∑ j : Fin n, (if t = i ∧ c = j then (1 : ZMod 2) else 0) * vecBoolToZMod2 x j) =
          0 := Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hit]
      rw [h1, h2, add_zero]
  have hiff : y = Function.update x t (x t ^^ x c) ↔
      vecBoolToZMod2 y = (cnotTransvection c t h : Matrix _ _ (ZMod 2)) *ᵥ vecBoolToZMod2 x := by
    rw [← hvec, Equiv.apply_eq_iff_eq]
  exact if_congr hiff rfl rfl

/-- Every CNOT circuit on `n` qubits implements `cnotUnitary A` for a unique invertible binary
parity matrix `A : GL (Fin n) (ZMod 2)` (Section 2.1). -/
theorem exists_invertible_of_cnotCircuit {n : ℕ} {C : Circuit n}
    (hC : Circuit.IsOver cnotGateSet C) :
    ∃ A : GL (Fin n) (ZMod 2), Circuit.matrix C = cnotUnitary A := by
  induction C with
  | nil => exact ⟨1, cnotUnitary_one.symm⟩
  | cons g C ih =>
    have hg : ⟨g.arity, g.gate⟩ ∈ cnotGateSet := hC g List.mem_cons_self
    obtain ⟨A, hA⟩ := ih (fun g' hg' ↦ hC g' (List.mem_cons_of_mem _ hg'))
    simp only [cnotGateSet, Set.mem_singleton_iff] at hg
    rcases g with ⟨arity, gate, wires⟩
    simp only [Sigma.mk.inj_iff] at hg
    rcases hg with ⟨rfl, hgate⟩
    rw [heq_eq_eq] at hgate
    subst hgate
    have hne : wires 0 ≠ wires 1 := fun h ↦ by
      have := wires.injective h; exact (by decide : (0 : Fin 2) ≠ 1) this
    have hw : wires = wire2 (wires 0) (wires 1) hne := by
      ext i; fin_cases i <;> rfl
    have hg_eq : (PlacedGate.mk 2 Gate.cnot wires).matrix =
        cnotUnitary (cnotTransvection (wires 0) (wires 1) hne) := by
      have hpg : PlacedGate.mk 2 Gate.cnot wires = placedCNOT (wires 0) (wires 1) hne := by
        simp only [placedCNOT, PlacedGate.mk.injEq, heq_eq_eq, true_and]
        exact hw
      rw [hpg]
      exact placedCNOT_matrix_eq_cnotUnitary (wires 0) (wires 1) hne
    refine ⟨A * cnotTransvection (wires 0) (wires 1) hne, ?_⟩
    rw [Circuit.matrix_cons, hA, hg_eq, cnotUnitary_mul]

/-- Conversely, every invertible binary matrix `A : GL (Fin n) (ZMod 2)` can be synthesized as a
CNOT circuit (Section 2.1, via Gaussian elimination / transvections). -/
theorem exists_cnotCircuit_of_invertible {n : ℕ} (A : GL (Fin n) (ZMod 2)) :
    ∃ C : Circuit n, Circuit.IsOver cnotGateSet C ∧ Circuit.matrix C = cnotUnitary A := by
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  let P : Matrix (Fin n) (Fin n) (ZMod 2) → Prop := fun M ↦
    ∀ (G : GL (Fin n) (ZMod 2)), (G : Matrix (Fin n) (Fin n) (ZMod 2)) = M →
      ∃ C : Circuit n, Circuit.IsOver cnotGateSet C ∧ Circuit.matrix C = cnotUnitary G
  have hM : P (A : Matrix (Fin n) (Fin n) (ZMod 2)) := by
    refine Matrix.diagonal_transvection_induction_of_det_ne_zero P A
      (Matrix.isUnit_iff_isUnit_det _ |>.mp A.isUnit).ne_zero ?_ ?_ ?_
    · intro D hD G hG
      have hD1 : Matrix.diagonal D = 1 := by
        ext i j
        by_cases hij : i = j
        · subst hij
          rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
          rw [Matrix.det_diagonal] at hD
          have hne : D i ≠ 0 := fun h0 ↦ hD (Finset.prod_eq_zero (Finset.mem_univ i) h0)
          exact (hz2 (D i)).resolve_left hne
        · rw [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      refine ⟨[], isOver_nil _, ?_⟩
      have hG1 : G = 1 := Units.ext (hG.trans hD1)
      rw [hG1, cnotUnitary_one, Circuit.matrix_nil]
    · intro t G hG
      rcases hz2 t.c with hc | hc
      · refine ⟨[], isOver_nil _, ?_⟩
        have h1 : t.toMatrix = 1 := by
          rw [Matrix.TransvectionStruct.toMatrix, hc, Matrix.transvection_zero]
        have hG1 : G = 1 := Units.ext (hG.trans h1)
        rw [hG1, cnotUnitary_one, Circuit.matrix_nil]
      · refine ⟨[placedCNOT t.j t.i t.hij.symm],
          isOver_cons (by simp [cnotGateSet, placedCNOT]) (isOver_nil _), ?_⟩
        rw [Circuit.matrix_cons, Circuit.matrix_nil, one_mul, placedCNOT_matrix_eq_cnotUnitary]
        congr 1
        apply Units.ext
        rw [hG]
        change Matrix.transvection t.i t.j 1 = t.toMatrix
        rw [Matrix.TransvectionStruct.toMatrix, hc]
    · intro M₁ M₂ h1 h2 ih₁ ih₂ G hG
      have hu1 : IsUnit M₁ := (Matrix.isUnit_iff_isUnit_det M₁).mpr (Ne.isUnit h1)
      have hu2 : IsUnit M₂ := (Matrix.isUnit_iff_isUnit_det M₂).mpr (Ne.isUnit h2)
      obtain ⟨C₁, hC₁, hm₁⟩ := ih₁ hu1.unit rfl
      obtain ⟨C₂, hC₂, hm₂⟩ := ih₂ hu2.unit rfl
      refine ⟨C₂ ++ C₁, isOver_append hC₂ hC₁, ?_⟩
      rw [Circuit.matrix_append, hm₁, hm₂, ← cnotUnitary_mul]
      congr 1
      apply Units.ext
      exact hG.symm
  exact hM A rfl

/-! ### Semantic API lemmas for gate sets, placed gates, embeddings, and binary encodings -/

theorem mem_cnotGateSet_iff {x : Σ k, Gate k} : x ∈ cnotGateSet ↔ x = ⟨2, Gate.cnot⟩ :=
  Set.mem_singleton_iff

theorem mem_tOnlySet_iff {x : Σ k, Gate k} : x ∈ tOnlySet ↔ x = ⟨1, Gate.phaseT⟩ :=
  Set.mem_singleton_iff

theorem mem_toffoliOnlySet_iff {x : Σ k, Gate k} : x ∈ toffoliOnlySet ↔ x = ⟨3, Gate.toffoli⟩ :=
  Set.mem_singleton_iff

theorem mem_cliffordGateSet_iff {x : Σ k, Gate k} :
    x ∈ cliffordGateSet ↔ x = ⟨1, Gate.hadamard⟩ ∨ x = ⟨1, phaseS⟩ ∨ x = ⟨2, Gate.cnot⟩ := by
  simp only [cliffordGateSet, Set.mem_insert_iff, Set.mem_singleton_iff]

theorem mem_cliffordToffoliGateSet_iff {x : Σ k, Gate k} :
    x ∈ cliffordToffoliGateSet ↔ x ∈ cliffordGateSet ∨ x = ⟨3, Gate.toffoli⟩ := by
  simp only [cliffordToffoliGateSet, Set.mem_union, Set.mem_singleton_iff]

theorem mem_cliffordTGateSet_iff {x : Σ k, Gate k} :
    x ∈ cliffordTGateSet ↔ x ∈ cliffordGateSet ∨ x = ⟨1, Gate.phaseT⟩ := by
  simp only [cliffordTGateSet, Set.mem_union, Set.mem_singleton_iff]

@[simp] theorem placedH_arity {n : ℕ} (q : Fin n) : (placedH q).arity = 1 := rfl
@[simp] theorem placedS_arity {n : ℕ} (q : Fin n) : (placedS q).arity = 1 := rfl
@[simp] theorem placedT_arity {n : ℕ} (q : Fin n) : (placedT q).arity = 1 := rfl
@[simp] theorem placedCNOT_arity {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    (placedCNOT c t h).arity = 2 := rfl
@[simp] theorem placedToffoli_arity {n : ℕ} (c₁ c₂ t : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    (placedToffoli c₁ c₂ t h₁₂ h₁t h₂t).arity = 3 := rfl

theorem placedH_pair {n : ℕ} (q : Fin n) :
    (⟨(placedH q).arity, (placedH q).gate⟩ : Σ k, Gate k) = ⟨1, Gate.hadamard⟩ := rfl
theorem placedS_pair {n : ℕ} (q : Fin n) :
    (⟨(placedS q).arity, (placedS q).gate⟩ : Σ k, Gate k) = ⟨1, phaseS⟩ := rfl
theorem placedT_pair {n : ℕ} (q : Fin n) :
    (⟨(placedT q).arity, (placedT q).gate⟩ : Σ k, Gate k) = ⟨1, Gate.phaseT⟩ := rfl
theorem placedCNOT_pair {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    (⟨(placedCNOT c t h).arity, (placedCNOT c t h).gate⟩ : Σ k, Gate k) = ⟨2, Gate.cnot⟩ := rfl
theorem placedToffoli_pair {n : ℕ} (c₁ c₂ t : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    (⟨(placedToffoli c₁ c₂ t h₁₂ h₁t h₂t).arity, (placedToffoli c₁ c₂ t h₁₂ h₁t h₂t).gate⟩ :
      Σ k, Gate k) = ⟨3, Gate.toffoli⟩ := rfl

theorem placedH_matrix {n : ℕ} (q : Fin n) :
    (placedH q).matrix = place (wire1 q) Gate.hadamard := rfl
theorem placedS_matrix {n : ℕ} (q : Fin n) :
    (placedS q).matrix = place (wire1 q) phaseS := rfl
theorem placedT_matrix {n : ℕ} (q : Fin n) :
    (placedT q).matrix = place (wire1 q) Gate.phaseT := rfl
theorem placedCNOT_matrix {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    (placedCNOT c t h).matrix = place (wire2 c t h) Gate.cnot := rfl
theorem placedToffoli_matrix {n : ℕ} (c₁ c₂ t : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    (placedToffoli c₁ c₂ t h₁₂ h₁t h₂t).matrix = place (wire3 c₁ c₂ t h₁₂ h₁t h₂t) Gate.toffoli :=
  rfl

theorem placedH_wires_eq {n : ℕ} (q : Fin n) (i : Fin (placedH q).arity) :
    (placedH q).wires i = q := rfl
theorem placedS_wires_eq {n : ℕ} (q : Fin n) (i : Fin (placedS q).arity) :
    (placedS q).wires i = q := rfl
theorem placedT_wires_eq {n : ℕ} (q : Fin n) (i : Fin (placedT q).arity) :
    (placedT q).wires i = q := rfl

theorem placedCNOT_wires_mem {n : ℕ} (c t : Fin n) (h : c ≠ t) (i : Fin (placedCNOT c t h).arity) :
    (placedCNOT c t h).wires i = c ∨ (placedCNOT c t h).wires i = t := by
  change wire2 c t h i = c ∨ wire2 c t h i = t
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem placedToffoli_wires_mem {n : ℕ} (c₁ c₂ t : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t)
    (i : Fin (placedToffoli c₁ c₂ t h₁₂ h₁t h₂t).arity) :
    (placedToffoli c₁ c₂ t h₁₂ h₁t h₂t).wires i = c₁ ∨
    (placedToffoli c₁ c₂ t h₁₂ h₁t h₂t).wires i = c₂ ∨
    (placedToffoli c₁ c₂ t h₁₂ h₁t h₂t).wires i = t := by
  change wire3 c₁ c₂ t h₁₂ h₁t h₂t i = c₁ ∨ wire3 c₁ c₂ t h₁₂ h₁t h₂t i = c₂ ∨
    wire3 c₁ c₂ t h₁₂ h₁t h₂t i = t
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem exists_wire_placedT {n : ℕ} (q : Fin n) : ∃ i, (placedT q).wires i = q :=
  ⟨⟨0, by rw [placedT_arity]; omega⟩, rfl⟩

theorem exists_wire_placedToffoli_target {n : ℕ} (c₁ c₂ t : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    ∃ i, (placedToffoli c₁ c₂ t h₁₂ h₁t h₂t).wires i = t :=
  ⟨⟨2, by rw [placedToffoli_arity]; omega⟩, rfl⟩

theorem placedH_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (q : Fin m) :
    (placedH q).mapWires e = placedH (e q) := by
  simp only [placedH, PlacedGate.mapWires, PlacedGate.mk.injEq, heq_eq_eq, true_and]
  ext i; rfl

theorem placedS_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (q : Fin m) :
    (placedS q).mapWires e = placedS (e q) := by
  simp only [placedS, PlacedGate.mapWires, PlacedGate.mk.injEq, heq_eq_eq, true_and]
  ext i; rfl

theorem placedT_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (q : Fin m) :
    (placedT q).mapWires e = placedT (e q) := by
  simp only [placedT, PlacedGate.mapWires, PlacedGate.mk.injEq, heq_eq_eq, true_and]
  ext i; rfl

theorem placedCNOT_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (c t : Fin m) (h : c ≠ t) :
    (placedCNOT c t h).mapWires e = placedCNOT (e c) (e t) (e.injective.ne h) := by
  simp only [placedCNOT, PlacedGate.mapWires, PlacedGate.mk.injEq, heq_eq_eq, true_and]
  ext i; fin_cases i <;> rfl

theorem placedToffoli_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (c₁ c₂ t : Fin m)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    (placedToffoli c₁ c₂ t h₁₂ h₁t h₂t).mapWires e =
      placedToffoli (e c₁) (e c₂) (e t) (e.injective.ne h₁₂) (e.injective.ne h₁t)
        (e.injective.ne h₂t) := by
  simp only [placedToffoli, PlacedGate.mapWires, PlacedGate.mk.injEq, heq_eq_eq, true_and]
  ext i; fin_cases i <;> rfl

theorem placedH_mem_clifford {n : ℕ} (q : Fin n) :
    ⟨(placedH q).arity, (placedH q).gate⟩ ∈ cliffordGateSet := by simp [cliffordGateSet, placedH]
theorem placedS_mem_clifford {n : ℕ} (q : Fin n) :
    ⟨(placedS q).arity, (placedS q).gate⟩ ∈ cliffordGateSet := by simp [cliffordGateSet, placedS]
theorem placedCNOT_mem_cnot {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    ⟨(placedCNOT c t h).arity, (placedCNOT c t h).gate⟩ ∈ cnotGateSet := by
  simp [cnotGateSet, placedCNOT]
theorem placedCNOT_mem_clifford {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    ⟨(placedCNOT c t h).arity, (placedCNOT c t h).gate⟩ ∈ cliffordGateSet :=
  cnotGateSet_subset_clifford (placedCNOT_mem_cnot c t h)
theorem placedH_mem_cliffordT {n : ℕ} (q : Fin n) :
    ⟨(placedH q).arity, (placedH q).gate⟩ ∈ cliffordTGateSet :=
  cliffordGateSet_subset_cliffordT (placedH_mem_clifford q)
theorem placedS_mem_cliffordT {n : ℕ} (q : Fin n) :
    ⟨(placedS q).arity, (placedS q).gate⟩ ∈ cliffordTGateSet :=
  cliffordGateSet_subset_cliffordT (placedS_mem_clifford q)
theorem placedCNOT_mem_cliffordT {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    ⟨(placedCNOT c t h).arity, (placedCNOT c t h).gate⟩ ∈ cliffordTGateSet :=
  cliffordGateSet_subset_cliffordT (placedCNOT_mem_clifford c t h)
theorem placedT_mem_cliffordT {n : ℕ} (q : Fin n) :
    ⟨(placedT q).arity, (placedT q).gate⟩ ∈ cliffordTGateSet := by
  simp [cliffordTGateSet, placedT]
theorem placedH_mem_cliffordToffoli {n : ℕ} (q : Fin n) :
    ⟨(placedH q).arity, (placedH q).gate⟩ ∈ cliffordToffoliGateSet :=
  cliffordGateSet_subset_cliffordToffoli (placedH_mem_clifford q)
theorem placedS_mem_cliffordToffoli {n : ℕ} (q : Fin n) :
    ⟨(placedS q).arity, (placedS q).gate⟩ ∈ cliffordToffoliGateSet :=
  cliffordGateSet_subset_cliffordToffoli (placedS_mem_clifford q)
theorem placedCNOT_mem_cliffordToffoli {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    ⟨(placedCNOT c t h).arity, (placedCNOT c t h).gate⟩ ∈ cliffordToffoliGateSet :=
  cliffordGateSet_subset_cliffordToffoli (placedCNOT_mem_clifford c t h)
theorem placedToffoli_mem_cliffordToffoli {n : ℕ} (c₁ c₂ t : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    ⟨(placedToffoli c₁ c₂ t h₁₂ h₁t h₂t).arity, (placedToffoli c₁ c₂ t h₁₂ h₁t h₂t).gate⟩ ∈
      cliffordToffoliGateSet := by
  simp [cliffordToffoliGateSet, placedToffoli]
theorem placedT_mem_tOnly {n : ℕ} (q : Fin n) :
    ⟨(placedT q).arity, (placedT q).gate⟩ ∈ tOnlySet := by simp [tOnlySet, placedT]
theorem placedToffoli_mem_toffoliOnly {n : ℕ} (c₁ c₂ t : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    ⟨(placedToffoli c₁ c₂ t h₁₂ h₁t h₂t).arity, (placedToffoli c₁ c₂ t h₁₂ h₁t h₂t).gate⟩ ∈
      toffoliOnlySet := by
  simp [toffoliOnlySet, placedToffoli]

theorem placedCNOT_not_mem_toffoliOnly {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    ⟨(placedCNOT c t h).arity, (placedCNOT c t h).gate⟩ ∉ toffoliOnlySet := by
  simp [toffoliOnlySet, placedCNOT]
theorem placedH_not_mem_toffoliOnly {n : ℕ} (q : Fin n) :
    ⟨(placedH q).arity, (placedH q).gate⟩ ∉ toffoliOnlySet := by
  simp [toffoliOnlySet, placedH]
theorem placedS_not_mem_toffoliOnly {n : ℕ} (q : Fin n) :
    ⟨(placedS q).arity, (placedS q).gate⟩ ∉ toffoliOnlySet := by
  simp [toffoliOnlySet, placedS]
theorem placedCNOT_not_mem_tOnly {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    ⟨(placedCNOT c t h).arity, (placedCNOT c t h).gate⟩ ∉ tOnlySet := by
  simp [tOnlySet, placedCNOT]

theorem disjoint_clifford_toffoliOnly : Disjoint cliffordGateSet toffoliOnlySet := by
  rw [Set.disjoint_left]
  intro x hx ht
  rw [mem_toffoliOnlySet_iff] at ht
  subst ht
  simp only [cliffordGateSet, Set.mem_insert_iff, Set.mem_singleton_iff, Sigma.mk.inj_iff] at hx
  rcases hx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega

theorem disjoint_cnot_toffoliOnly : Disjoint cnotGateSet toffoliOnlySet :=
  disjoint_clifford_toffoliOnly.mono_left cnotGateSet_subset_clifford

theorem eq_placedT_of_mem_tOnly {n : ℕ} {g : PlacedGate n} (hg : ⟨g.arity, g.gate⟩ ∈ tOnlySet) :
    ∃ q : Fin n, g = placedT q := by
  rw [mem_tOnlySet_iff] at hg
  rcases g with ⟨arity, gate, wires⟩
  simp only [Sigma.mk.inj_iff] at hg
  rcases hg with ⟨rfl, hgate⟩
  rw [heq_eq_eq] at hgate
  subst hgate
  refine ⟨wires 0, ?_⟩
  simp only [placedT, PlacedGate.mk.injEq, heq_eq_eq, true_and]
  ext j; fin_cases j; rfl

theorem eq_placedCNOT_of_mem_cnot {n : ℕ} {g : PlacedGate n}
    (hg : ⟨g.arity, g.gate⟩ ∈ cnotGateSet) :
    ∃ (c t : Fin n) (h : c ≠ t), g = placedCNOT c t h := by
  rw [mem_cnotGateSet_iff] at hg
  rcases g with ⟨arity, gate, wires⟩
  simp only [Sigma.mk.inj_iff] at hg
  rcases hg with ⟨rfl, hgate⟩
  rw [heq_eq_eq] at hgate
  subst hgate
  refine ⟨wires 0, wires 1, wires.injective.ne (by decide), ?_⟩
  simp only [placedCNOT, PlacedGate.mk.injEq, heq_eq_eq, true_and]
  ext j; fin_cases j <;> rfl

theorem eq_placedToffoli_of_mem_toffoliOnly {n : ℕ} {g : PlacedGate n}
    (hg : ⟨g.arity, g.gate⟩ ∈ toffoliOnlySet) :
    ∃ (c₁ c₂ t : Fin n) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t),
      g = placedToffoli c₁ c₂ t h₁₂ h₁t h₂t := by
  rw [mem_toffoliOnlySet_iff] at hg
  rcases g with ⟨arity, gate, wires⟩
  simp only [Sigma.mk.inj_iff] at hg
  rcases hg with ⟨rfl, hgate⟩
  rw [heq_eq_eq] at hgate
  subst hgate
  refine ⟨wires 0, wires 1, wires 2, wires.injective.ne (by decide),
    wires.injective.ne (by decide), wires.injective.ne (by decide), ?_⟩
  simp only [placedToffoli, PlacedGate.mk.injEq, heq_eq_eq, true_and]
  ext j; fin_cases j <;> rfl

theorem eq_placedClifford_of_mem_clifford {n : ℕ} {g : PlacedGate n}
    (hg : ⟨g.arity, g.gate⟩ ∈ cliffordGateSet) :
    (∃ q, g = placedH q) ∨ (∃ q, g = placedS q) ∨ (∃ c t h, g = placedCNOT c t h) := by
  rw [mem_cliffordGateSet_iff] at hg
  rcases g with ⟨arity, gate, wires⟩
  rcases hg with hH | hS | hCN
  · simp only [Sigma.mk.inj_iff] at hH; rcases hH with ⟨rfl, hg'⟩; rw [heq_eq_eq] at hg'; subst hg'
    exact Or.inl ⟨wires 0, by
      simp only [placedH, PlacedGate.mk.injEq, heq_eq_eq, true_and]; ext j; fin_cases j; rfl⟩
  · simp only [Sigma.mk.inj_iff] at hS; rcases hS with ⟨rfl, hg'⟩; rw [heq_eq_eq] at hg'; subst hg'
    exact Or.inr (Or.inl ⟨wires 0, by
      simp only [placedS, PlacedGate.mk.injEq, heq_eq_eq, true_and]; ext j; fin_cases j; rfl⟩)
  · simp only [Sigma.mk.inj_iff] at hCN; rcases hCN with ⟨rfl, hg'⟩
    rw [heq_eq_eq] at hg'; subst hg'
    exact Or.inr (Or.inr ⟨wires 0, wires 1, wires.injective.ne (by decide), by
      simp only [placedCNOT, PlacedGate.mk.injEq, heq_eq_eq, true_and]; ext j; fin_cases j <;> rfl⟩)

theorem circuitSdg_wires_eq {n : ℕ} (q : Fin n) {g : PlacedGate n} (hg : g ∈ circuitSdg q)
    (i : Fin g.arity) : g.wires i = q := by
  simp only [circuitSdg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> exact placedS_wires_eq q i

theorem circuitTdg_eq_cons {n : ℕ} (q : Fin n) : circuitTdg q = placedT q :: circuitSdg q := rfl

theorem circuitTdg_wires_eq {n : ℕ} (q : Fin n) {g : PlacedGate n} (hg : g ∈ circuitTdg q)
    (i : Fin g.arity) : g.wires i = q := by
  rcases List.mem_cons.mp hg with rfl | h
  · exact placedT_wires_eq q i
  · exact circuitSdg_wires_eq q h i

theorem circuitSdg_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (q : Fin m) :
    (circuitSdg q).mapWires e = circuitSdg (e q) := by
  simp only [circuitSdg, Circuit.mapWires_cons, Circuit.mapWires_nil, placedS_mapWires]

theorem circuitTdg_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (q : Fin m) :
    (circuitTdg q).mapWires e = circuitTdg (e q) := by
  simp only [circuitTdg, Circuit.mapWires_cons, placedT_mapWires, circuitSdg_mapWires]

theorem circuitCZ_wires_mem {n : ℕ} (c t : Fin n) (h : c ≠ t) {g : PlacedGate n}
    (hg : g ∈ circuitCZ c t h) (i : Fin g.arity) : g.wires i = c ∨ g.wires i = t := by
  simp only [circuitCZ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact Or.inr (placedH_wires_eq t i)
  · exact placedCNOT_wires_mem c t h i
  · exact Or.inr (placedH_wires_eq t i)

theorem circuitCSwap_eq_list {n : ℕ} (c a b : Fin n) (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) :
    circuitCSwap c a b hca hcb hab =
      [placedCNOT a b hab, placedToffoli c b a hcb hca hab.symm, placedCNOT a b hab] := rfl

theorem circuitCSwap_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (c a b : Fin m)
    (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) :
    (circuitCSwap c a b hca hcb hab).mapWires e =
      circuitCSwap (e c) (e a) (e b) (e.injective.ne hca) (e.injective.ne hcb)
        (e.injective.ne hab) := by
  simp only [circuitCSwap, Circuit.mapWires_cons, Circuit.mapWires_nil, placedCNOT_mapWires,
    placedToffoli_mapWires]

@[simp] theorem mainEmb_val (m a : ℕ) (i : Fin m) : (mainEmb m a i).1 = i.1 := rfl
@[simp] theorem ancEmb_val (m a : ℕ) (j : Fin a) : (ancEmb m a j).1 = m + j.1 := rfl

theorem mainEmb_ne_ancEmb (m a : ℕ) (i : Fin m) (j : Fin a) : mainEmb m a i ≠ ancEmb m a j := by
  intro h
  have := congrArg Fin.val h
  simp only [mainEmb_val, ancEmb_val] at this
  omega

theorem boolToZMod2_apply (b : Bool) : boolToZMod2 b = if b then 1 else 0 := rfl
@[simp] theorem boolToZMod2_symm_zero : boolToZMod2.symm 0 = false := rfl
@[simp] theorem boolToZMod2_symm_one : boolToZMod2.symm 1 = true := rfl
theorem boolToZMod2_symm_apply (z : ZMod 2) : boolToZMod2.symm z = decide (z ≠ 0) := rfl

@[simp] theorem vecBoolToZMod2_apply {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    vecBoolToZMod2 x i = boolToZMod2 (x i) := rfl

@[simp] theorem vecBoolToZMod2_symm_apply {n : ℕ} (v : Fin n → ZMod 2) (i : Fin n) :
    vecBoolToZMod2.symm v i = boolToZMod2.symm (v i) := rfl

theorem placeTarget_eq_place {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ) :
    placeTarget U = place (targetEmb n) U := rfl

theorem implementsWithBorrowedAncillas_iff {m a : ℕ}
    (W : unitaryGroup (Fin (m + a) → Bool) ℂ) (U : unitaryGroup (Fin m → Bool) ℂ) :
    ImplementsWithBorrowedAncillas W U ↔ W = place (mainEmb m a) U := Iff.rfl

end Papers.arxiv_2512_24982
