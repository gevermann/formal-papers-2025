module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan H. C. Shum, Angela Capel, "Efficient
   quantum Gibbs sampling of stabilizer codes using hybrid computation", arXiv:2511.10839,
   https://arxiv.org/abs/2511.10839. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Measurement.Classical
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Quantum Circuits, Gates, and Thermal Gibbs States

This module provides the foundational definitions and structural lemmas for the Lean 4
formalization of Shum and Capel, *Efficient quantum Gibbs sampling of stabilizer codes using
hybrid computation* (`arXiv:2511.10839`, Section 2, `main.tex:79-128`).

## Main definitions

* `Papers.arxiv_2511_10839.pauliXAt`, `pauliZAt`, `maskOfFinset`: single-qubit Pauli operators
  and indicator masks on an arbitrary finite qubit register `Q`, built on
  `Cslib.Quantum.pauliXPow` and `Cslib.Quantum.pauliZPow`.
* `Papers.arxiv_2511_10839.ryGate`, `ctrlRYGate`: single-qubit `Y`-rotation and two-qubit
  controlled `Y`-rotation gates in `Cslib.Quantum.Gate`.
* `Papers.arxiv_2511_10839.LocalGate`, `GateLayer`, `LayeredCircuit`: 1- and 2-qubit quantum
  gates on `Q`, disjoint-qubit layer depth, geometric locality predicates, unitary semantics, and
  an exact bridge to `Cslib.Quantum.Circuit`.
* `Papers.arxiv_2511_10839.gibbsDensity`, `measureAll`, `gibbsSampleState`: exact thermal Gibbs
  density matrices (via `cfc Real.exp` and `Cslib.Quantum.IsDensityMatrix`), simultaneous
  computational-basis measurement, and pre-process/measure/post-process sampling.

## Main results

* `Papers.arxiv_2511_10839.LocalGate.matrix_eq_submatrix_toPlacedGate`,
  `LayeredCircuit.matrix_eq_submatrix_toCslibCircuit`: exact matrix agreement with
  `Cslib.Quantum.Circuit`.
* `Papers.arxiv_2511_10839.isDensityMatrix_gibbsDensity`, `gibbsDensity_conj_unitary`,
  `gibbsDensity_diagonal`, `unitaryEquiv_apply_ofLp`, `gibbsSampleState_eq_gibbsDensity`:
  density-matrix, unitary-equivariance, diagonal, and sampling-reduction theorems for Gibbs states.
-/

public section

namespace Papers.arxiv_2511_10839

open Matrix Finset Cslib.Quantum Cslib.BitString

/-- Every Boolean vector is self-inverse under coordinatewise XOR (`a + a = 0`). -/
theorem boolVec_add_self {Q : Type*} (a : Q → Bool) : a + a = 0 := by
  funext q
  change (a q ^^ a q) = false
  cases a q <;> rfl

section PauliHelpers

variable {Q : Type*} [DecidableEq Q]

/-- Indicator bitstring supported on a finite subset `S` of qubits. -/
def maskOfFinset (S : Finset Q) : Q → Bool :=
  fun q ↦ decide (q ∈ S)

@[simp]
theorem maskOfFinset_apply (S : Finset Q) (q : Q) : maskOfFinset S q = decide (q ∈ S) := by
  rfl

/-- Single-qubit Pauli `X` acting on qubit `q` of register `Q`. -/
def pauliXAt [Fintype Q] (q : Q) : Matrix (Q → Bool) (Q → Bool) ℂ :=
  pauliXPow (Pi.single q true)

/-- Single-qubit Pauli `Z` acting on qubit `q` of register `Q`. -/
noncomputable def pauliZAt [Fintype Q] (q : Q) : Matrix (Q → Bool) (Q → Bool) ℂ :=
  pauliZPow (Pi.single q true)

/-- Semantic expansion of `pauliXAt q` as `pauliXPow (Pi.single q true)`. -/
theorem pauliXAt_eq_pauliXPow [Fintype Q] (q : Q) :
    pauliXAt q = pauliXPow (Pi.single q true) := by
  rfl

/-- Semantic expansion of `pauliZAt q` as `pauliZPow (Pi.single q true)`. -/
theorem pauliZAt_eq_pauliZPow [Fintype Q] (q : Q) :
    pauliZAt q = pauliZPow (Pi.single q true) := by
  rfl

/-- `pauliXAt q` is Hermitian. -/
theorem pauliXAt_isHermitian [Fintype Q] (q : Q) : (pauliXAt q).IsHermitian := by
  unfold pauliXAt
  exact pauliXPow_isHermitian _

/-- `pauliZAt q` is Hermitian. -/
theorem pauliZAt_isHermitian [Fintype Q] (q : Q) : (pauliZAt q).IsHermitian := by
  unfold pauliZAt
  exact pauliZPow_isHermitian _

/-- `pauliXPow a` and `pauliZPow b` commute whenever `a ⬝ᵥ b = false`. -/
theorem commute_pauliXPow_pauliZPow_of_dot_eq_false [Fintype Q] {a b : Q → Bool}
    (h : a ⬝ᵥ b = false) :
    Commute (pauliXPow a) (pauliZPow b) := by
  unfold Commute SemiconjBy
  have hmul := pauliZPow_mul_pauliXPow a b
  rw [h, signVal_false, Complex.ofReal_one, one_smul] at hmul
  exact hmul.symm

/-- Any two `pauliXPow` operators commute. -/
theorem commute_pauliXPow [Fintype Q] (a a' : Q → Bool) : Commute (pauliXPow a) (pauliXPow a') := by
  unfold Commute SemiconjBy
  rw [pauliXPow_mul, pauliXPow_mul, add_comm]

/-- Any two `pauliZPow` operators commute. -/
theorem commute_pauliZPow [Fintype Q] (b b' : Q → Bool) : Commute (pauliZPow b) (pauliZPow b') := by
  unfold Commute SemiconjBy
  rw [pauliZPow_mul, pauliZPow_mul, add_comm]

/-- Single-qubit `X` operators pairwise commute on any set of qubits. -/
theorem pairwise_commute_pauliXAt [Fintype Q] (S : Finset Q) :
    (S : Set Q).Pairwise (Function.onFun Commute pauliXAt) := by
  intro _ _ _ _ _
  unfold Function.onFun pauliXAt
  exact commute_pauliXPow _ _

/-- Single-qubit `Z` operators pairwise commute on any set of qubits. -/
theorem pairwise_commute_pauliZAt [Fintype Q] (S : Finset Q) :
    (S : Set Q).Pairwise (Function.onFun Commute pauliZAt) := by
  intro _ _ _ _ _
  unfold Function.onFun pauliZAt
  exact commute_pauliZPow _ _

/-- Product of single-qubit `pauliXAt` over a finite set `S` equals `pauliXPow (maskOfFinset S)`. -/
theorem noncommProd_pauliXAt [Fintype Q] (S : Finset Q) :
    S.noncommProd pauliXAt (pairwise_commute_pauliXAt S) =
      pauliXPow (maskOfFinset S) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty]
    have h0 : maskOfFinset (∅ : Finset Q) = 0 := by funext q; rfl
    rw [h0, pauliXPow_zero]
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem s a pauliXAt
      (pairwise_commute_pauliXAt (insert a s)) ha]
    rw [ih, pauliXAt, pauliXPow_mul]
    congr 1
    funext q
    by_cases hq : q = a
    · subst hq
      simp only [maskOfFinset_apply, Finset.mem_insert, true_or, decide_true, Pi.add_apply,
        Pi.single_eq_same, ha, decide_false]
      decide
    · simp [maskOfFinset, hq]

/-- Product of single-qubit `pauliZAt` over a finite set `S` equals `pauliZPow (maskOfFinset S)`. -/
theorem noncommProd_pauliZAt [Fintype Q] (S : Finset Q) :
    S.noncommProd pauliZAt (pairwise_commute_pauliZAt S) =
      pauliZPow (maskOfFinset S) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty]
    have h0 : maskOfFinset (∅ : Finset Q) = 0 := by funext q; rfl
    rw [h0, pauliZPow_zero]
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem s a pauliZAt
      (pairwise_commute_pauliZAt (insert a s)) ha]
    rw [ih, pauliZAt, pauliZPow_mul]
    congr 1
    funext q
    by_cases hq : q = a
    · subst hq
      simp only [maskOfFinset_apply, Finset.mem_insert, true_or, decide_true, Pi.add_apply,
        Pi.single_eq_same, ha, decide_false]
      decide
    · simp [maskOfFinset, hq]

/-- The dot product of two indicator masks is `false` iff their overlap has even cardinality. -/
theorem dotProduct_maskOfFinset_eq_false_iff [Fintype Q] (S T : Finset Q) :
    maskOfFinset S ⬝ᵥ maskOfFinset T = false ↔ Even (S ∩ T).card := by
  have hsum : ∀ U : Finset Q,
      ∑ q ∈ U, (maskOfFinset S q * maskOfFinset T q) = decide (Odd (U ∩ (S ∩ T)).card) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Finset.empty_inter, Finset.card_empty]
      decide
    | insert a u ha ih =>
      rw [Finset.sum_insert ha, ih]
      by_cases hmem : a ∈ S ∩ T
      · have hS : a ∈ S := (Finset.mem_inter.mp hmem).1
        have hT : a ∈ T := (Finset.mem_inter.mp hmem).2
        have hnot : a ∉ u ∩ (S ∩ T) := fun h ↦ ha (Finset.mem_inter.mp h).1
        have hcard : (insert a u ∩ (S ∩ T)).card = (u ∩ (S ∩ T)).card + 1 := by
          rw [Finset.insert_inter_of_mem hmem, Finset.card_insert_of_notMem hnot]
        rw [hcard]
        have hm : maskOfFinset S a * maskOfFinset T a = true := by
          simp only [maskOfFinset_apply, hS, hT, decide_true]; decide
        rw [hm]
        change Bool.xor true (decide (Odd (u ∩ (S ∩ T)).card)) =
          decide (Odd ((u ∩ (S ∩ T)).card + 1))
        cases Nat.even_or_odd (u ∩ (S ∩ T)).card with
        | inl he =>
          have hno : ¬ Odd (u ∩ (S ∩ T)).card := Nat.not_odd_iff_even.mpr he
          have ho : Odd ((u ∩ (S ∩ T)).card + 1) := he.add_one
          simp [hno, ho]
        | inr ho =>
          have hne : ¬ Odd ((u ∩ (S ∩ T)).card + 1) :=
            Nat.not_odd_iff_even.mpr ho.add_one
          simp [ho, hne]
      · have hcard : insert a u ∩ (S ∩ T) = u ∩ (S ∩ T) := Finset.insert_inter_of_notMem hmem
        rw [hcard]
        have hm : maskOfFinset S a * maskOfFinset T a = false := by
          by_cases hS : a ∈ S
          · have hT : a ∉ T := fun hT ↦ hmem (Finset.mem_inter.mpr ⟨hS, hT⟩)
            simp only [maskOfFinset_apply, hS, hT, decide_true, decide_false]; decide
          · simp only [maskOfFinset_apply, hS, decide_false]
            cases decide (a ∈ T) <;> decide
        rw [hm]
        change Bool.xor false _ = _
        simp
  change ∑ q ∈ Finset.univ, maskOfFinset S q * maskOfFinset T q = false ↔ Even (S ∩ T).card
  rw [hsum Finset.univ, Finset.univ_inter, decide_eq_false_iff_not, Nat.not_odd_iff_even]

end PauliHelpers

section StandardGates

/-- Raw matrix of the single-qubit `Y`-rotation `exp(-i θ Y)` (`main.tex:322-326`). -/
noncomputable def ryMatrix (θ : ℝ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  fun y x ↦
    if y 0 = x 0 then (Real.cos θ : ℂ)
    else if y 0 then (Real.sin θ : ℂ) else -(Real.sin θ : ℂ)

private theorem ryMatrix_mul_star (θ : ℝ) : ryMatrix θ * star (ryMatrix θ) = 1 := by
  ext y z
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h01 : (Finset.univ : Finset (Fin 1 → Bool)) =
      {fun _ ↦ false, fun _ ↦ true} := by
    ext f
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases hf : f 0
    · left; funext i; fin_cases i; exact hf
    · right; funext i; fin_cases i; exact hf
  have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := fun h ↦ by
    have := congr_fun h 0; cases this
  rw [h01, Finset.sum_pair hne]
  have hy : y = (fun _ ↦ y 0) := by funext i; fin_cases i; rfl
  have hz : z = (fun _ ↦ z 0) := by funext i; fin_cases i; rfl
  have hcs : (Real.cos θ : ℂ) * (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * (Real.sin θ : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  rw [hy, hz]
  cases y 0 <;> cases z 0
  · simp only [ryMatrix, Matrix.star_apply, RCLike.star_def, ↓reduceIte,
      Bool.false_eq_true, Complex.conj_ofReal, map_neg, neg_mul, mul_neg, neg_neg, hcs]
  · simp only [ryMatrix, Matrix.star_apply, RCLike.star_def, hne, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false, Complex.conj_ofReal, neg_mul]
    ring
  · simp only [ryMatrix, Matrix.star_apply, RCLike.star_def, hne.symm, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false, Complex.conj_ofReal, map_neg, mul_neg]
    ring
  · simp only [ryMatrix, Matrix.star_apply, RCLike.star_def, ↓reduceIte,
      Bool.true_eq_false, Complex.conj_ofReal]
    rw [add_comm]; exact hcs

/-- Single-qubit `Y`-rotation gate `exp(-i θ Y)` mapping `|0⟩ ↦ cos θ |0⟩ + sin θ |1⟩`
and `|1⟩ ↦ -sin θ |0⟩ + cos θ |1⟩` (`main.tex:322-326`). -/
noncomputable def ryGate (θ : ℝ) : Gate 1 :=
  ⟨ryMatrix θ, mem_unitaryGroup_iff.mpr (ryMatrix_mul_star θ)⟩

/-- Matrix entry formula for `ryGate θ`. -/
theorem ryGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (ryGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (Real.cos θ : ℂ)
      else if y 0 then (Real.sin θ : ℂ) else -(Real.sin θ : ℂ) := by
  rfl

/-- Raw matrix of the two-qubit controlled `Y`-rotation gate. -/
noncomputable def ctrlRYMatrix (θ₀ θ₁ : ℝ) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  fun y x ↦
    if y 0 = x 0 then
      ryMatrix (if x 0 then θ₁ else θ₀) (fun _ ↦ y 1) (fun _ ↦ x 1)
    else 0

/-- Two-qubit controlled `Y`-rotation gate: when control bit `x 0` is `false`, applies `ryGate θ₀`
to the target bit `x 1`; when `x 0` is `true`, applies `ryGate θ₁` to the target bit `x 1`. -/
noncomputable def ctrlRYGate (θ₀ θ₁ : ℝ) : Gate 2 :=
  ⟨ctrlRYMatrix θ₀ θ₁, by
    rw [mem_unitaryGroup_iff]
    ext y z
    rw [Matrix.mul_apply, Matrix.one_apply]
    let e : (Fin 2 → Bool) ≃ Bool × Bool := finTwoArrowEquiv Bool
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hproj : ∀ (b c : Bool), e.symm (b, c) 0 = b ∧ e.symm (b, c) 1 = c := fun b c ↦ by
      cases b <;> cases c <;> exact ⟨rfl, rfl⟩
    by_cases hyz0 : y 0 = z 0
    · have hsum : ∑ b : Bool, ∑ c : Bool,
          ctrlRYMatrix θ₀ θ₁ y (e.symm (b, c)) * star (ctrlRYMatrix θ₀ θ₁) (e.symm (b, c)) z =
          (ryMatrix (if y 0 then θ₁ else θ₀) * star (ryMatrix (if y 0 then θ₁ else θ₀)))
            (fun _ ↦ y 1) (fun _ ↦ z 1) := by
        rw [Finset.sum_eq_single (y 0) (fun b _ hb ↦ by
          refine Finset.sum_eq_zero fun c _ ↦ ?_
          have h0 := (hproj b c).1
          simp only [ctrlRYMatrix, h0, hb.symm, ↓reduceIte, zero_mul]) (by simp)]
        rw [Matrix.mul_apply]
        let e1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
        rw [← Equiv.sum_comp e1.symm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have h0 := (hproj (y 0) c).1
        have h1 := (hproj (y 0) c).2
        simp only [Matrix.star_apply, ctrlRYMatrix]
        rw [h0, h1, ← hyz0]
        simp only [↓reduceIte]
        rfl
      rw [hsum, ryMatrix_mul_star, Matrix.one_apply]
      have hiff : ((fun _ : Fin 1 ↦ y 1) = fun _ ↦ z 1) ↔ y = z := by
        constructor
        · intro h; funext i; fin_cases i
          · exact hyz0
          · exact congr_fun h 0
        · intro h; rw [h]
      by_cases hyz : y = z
      · simp [hyz]
      · simp [hyz, mt hiff.mp hyz]
    · have hzero : ∑ b : Bool, ∑ c : Bool,
          ctrlRYMatrix θ₀ θ₁ y (e.symm (b, c)) * star (ctrlRYMatrix θ₀ θ₁) (e.symm (b, c)) z =
          0 := by
        refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
        have h0 := (hproj b c).1
        by_cases hby : y 0 = b
        · have hzb : z 0 ≠ b := fun h ↦ hyz0 (hby.trans h.symm)
          simp only [Matrix.star_apply, ctrlRYMatrix, h0, hzb, ↓reduceIte, star_zero, mul_zero]
        · simp only [ctrlRYMatrix, h0, hby, ↓reduceIte, zero_mul]
      have hyzne : y ≠ z := fun h ↦ hyz0 (congr_fun h 0)
      rw [hzero]; simp [hyzne]⟩

/-- Matrix entry formula for `ctrlRYGate θ₀ θ₁`. -/
theorem ctrlRYGate_apply (θ₀ θ₁ : ℝ) (y x : Fin 2 → Bool) :
    (ctrlRYGate θ₀ θ₁ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y 0 = x 0 then
        (ryGate (if x 0 then θ₁ else θ₀) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (fun _ ↦ y 1) (fun _ ↦ x 1)
      else 0 := by
  rfl

end StandardGates

section LocalGatesAndCircuits

variable {Q : Type*}

/-- A 1-qubit or 2-qubit quantum gate placed on distinct qubits of an arbitrary qubit register `Q`,
built directly on `Cslib.Quantum.Gate`. -/
inductive LocalGate (Q : Type*) where
  /-- A 1-qubit gate `U` acting on qubit `q`. -/
  | one (q : Q) (U : Gate 1)
  /-- A 2-qubit gate `U` acting on distinct qubits `q₁ ≠ q₂`. -/
  | two (q₁ q₂ : Q) (hne : q₁ ≠ q₂) (U : Gate 2)

/-- Support (set of qubits acted upon) of a `LocalGate`. -/
def LocalGate.support [DecidableEq Q] : LocalGate Q → Finset Q
  | .one q _ => {q}
  | .two q₁ q₂ _ _ => {q₁, q₂}

@[simp]
theorem LocalGate.support_one [DecidableEq Q] (q : Q) (U : Gate 1) :
    (LocalGate.one q U).support = {q} := by
  rfl

@[simp]
theorem LocalGate.support_two [DecidableEq Q] (q₁ q₂ : Q) (hne : q₁ ≠ q₂) (U : Gate 2) :
    (LocalGate.two q₁ q₂ hne U).support = {q₁, q₂} := by
  rfl

/-- Adjoint (inverse) of a `LocalGate`. -/
noncomputable def LocalGate.adjoint : LocalGate Q → LocalGate Q
  | .one q U => .one q (star U)
  | .two q₁ q₂ hne U => .two q₁ q₂ hne (star U)

@[simp]
theorem LocalGate.support_adjoint [DecidableEq Q] (g : LocalGate Q) :
    g.adjoint.support = g.support := by
  cases g <;> rfl

/-- Embed a `LocalGate Q` as a `Cslib.Quantum.PlacedGate n` via a wire numbering `e : Q ≃ Fin n`. -/
def LocalGate.toPlacedGate {n : ℕ} (e : Q ≃ Fin n) : LocalGate Q → PlacedGate n
  | .one q U =>
    ⟨1, U, ⟨fun _ ↦ e q, fun i j _ ↦ by fin_cases i; fin_cases j; rfl⟩⟩
  | .two q₁ q₂ hne U =>
    ⟨2, U, ⟨fun i ↦ if i = 0 then e q₁ else e q₂, fun i j h ↦ by
      fin_cases i <;> fin_cases j
      · rfl
      · exfalso; exact hne (e.injective h)
      · exfalso; exact hne (e.injective h.symm)
      · rfl⟩⟩

/-- Raw matrix of a `LocalGate Q` on `Q → Bool`. -/
noncomputable def LocalGate.matrix [Fintype Q] [DecidableEq Q] :
    LocalGate Q → Matrix (Q → Bool) (Q → Bool) ℂ
  | .one q U => fun y x ↦
      if ∀ j, j ≠ q → y j = x j then
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y q) (fun _ ↦ x q)
      else 0
  | .two q₁ q₂ _ U => fun y x ↦
      if ∀ j, j ≠ q₁ → j ≠ q₂ → y j = x j then
        (U : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
          (fun i ↦ if i = 0 then y q₁ else y q₂)
          (fun i ↦ if i = 0 then x q₁ else x q₂)
      else 0

/-- Matrix entry of a 1-qubit `LocalGate`. -/
theorem LocalGate.matrix_one_apply [Fintype Q] [DecidableEq Q] (q : Q) (U : Gate 1)
    (y x : Q → Bool) :
    (LocalGate.one q U).matrix y x =
      if ∀ j, j ≠ q → y j = x j then
        (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y q) (fun _ ↦ x q)
      else 0 := by
  rfl

/-- Matrix entry of a 2-qubit `LocalGate`. -/
theorem LocalGate.matrix_two_apply [Fintype Q] [DecidableEq Q] (q₁ q₂ : Q) (hne : q₁ ≠ q₂)
    (U : Gate 2) (y x : Q → Bool) :
    (LocalGate.two q₁ q₂ hne U).matrix y x =
      if ∀ j, j ≠ q₁ → j ≠ q₂ → y j = x j then
        (U : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
          (fun i ↦ if i = 0 then y q₁ else y q₂)
          (fun i ↦ if i = 0 then x q₁ else x q₂)
      else 0 := by
  rfl

/-- `LocalGate.matrix` equals `PlacedGate.matrix` under any qubit bijection `e : Q ≃ Fin n`. -/
theorem LocalGate.matrix_eq_submatrix_toPlacedGate [Fintype Q] [DecidableEq Q] {n : ℕ}
    (e : Q ≃ Fin n) (g : LocalGate Q) :
    g.matrix =
      ((g.toPlacedGate e).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ).submatrix
        (fun x ↦ x ∘ e.symm) (fun x ↦ x ∘ e.symm) := by
  ext y x
  cases g with
  | one q U =>
    rw [Matrix.submatrix_apply, LocalGate.toPlacedGate, PlacedGate.matrix_apply,
      LocalGate.matrix_one_apply]
    dsimp only
    split_ifs with h₁ h₂ h₂
    · refine congr_arg₂ U.1 ?_ ?_ <;>
        (funext _; exact congr_arg _ (e.symm_apply_apply q).symm)
    · exfalso; apply h₂; intro j hj
      exact h₁ (e.symm j) (fun heq ↦ hj ⟨0, by simp [← heq]⟩)
    · exfalso; apply h₁; intro j hj
      have h' := h₂ (e j) (fun ⟨_, heq⟩ ↦ by
        change e q = e j at heq
        exact hj (e.injective heq).symm)
      simpa using h'
    · rfl
  | two q₁ q₂ hne U =>
    rw [Matrix.submatrix_apply, LocalGate.toPlacedGate, PlacedGate.matrix_apply,
      LocalGate.matrix_two_apply]
    dsimp only
    split_ifs with h₁ h₂ h₂
    · refine congr_arg₂ U.1 ?_ ?_ <;>
        (funext i; fin_cases i
         · exact congr_arg _ (e.symm_apply_apply q₁).symm
         · dsimp; exact congr_arg _ (e.symm_apply_apply q₂).symm)
    · exfalso; apply h₂; intro j hj
      exact h₁ (e.symm j)
        (fun heq ↦ hj ⟨0, by simp [← heq]⟩)
        (fun heq ↦ hj ⟨1, by simp [← heq]⟩)
    · exfalso; apply h₁; intro j hj₁ hj₂
      have h' := h₂ (e j) (fun ⟨i, heq⟩ ↦ by
        fin_cases i
        · change e q₁ = e j at heq; exact hj₁ (e.injective heq).symm
        · change e q₂ = e j at heq; exact hj₂ (e.injective heq).symm)
      simpa using h'
    · rfl

/-- Every `LocalGate` defines a unitary matrix on `Q → Bool`. -/
theorem LocalGate.matrix_mem_unitaryGroup [Fintype Q] [DecidableEq Q] (g : LocalGate Q) :
    g.matrix ∈ Matrix.unitaryGroup (Q → Bool) ℂ := by
  classical
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  have hsub := g.matrix_eq_submatrix_toPlacedGate e
  let pe : (Q → Bool) ≃ (Fin (Fintype.card Q) → Bool) :=
    Equiv.arrowCongr e (Equiv.refl Bool)
  have hsub' : g.matrix =
      ((g.toPlacedGate e).matrix : Matrix _ _ ℂ).submatrix pe pe := by
    rw [hsub]; rfl
  rw [hsub', mem_unitaryGroup_iff]
  ext y z
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hunit := mem_unitaryGroup_iff.mp (g.toPlacedGate e).matrix.property
  have hsum := Equiv.sum_comp pe (fun w ↦
    ((g.toPlacedGate e).matrix : Matrix _ _ ℂ) (pe y) w *
      star (((g.toPlacedGate e).matrix : Matrix _ _ ℂ) (pe z) w))
  have hlhs : ∑ w : Q → Bool,
      ((g.toPlacedGate e).matrix : Matrix _ _ ℂ).submatrix pe pe y w *
        star (((g.toPlacedGate e).matrix : Matrix _ _ ℂ).submatrix pe pe) w z =
      ∑ w : Fin (Fintype.card Q) → Bool,
        ((g.toPlacedGate e).matrix : Matrix _ _ ℂ) (pe y) w *
          star (((g.toPlacedGate e).matrix : Matrix _ _ ℂ) (pe z) w) := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun w _ ↦ rfl
  rw [hlhs]
  have hentry := congr_fun (congr_fun hunit (pe y)) (pe z)
  simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, Matrix.one_apply,
    pe.injective.eq_iff] at hentry
  exact hentry

/-- Unitary group element of a `LocalGate Q`. -/
noncomputable def LocalGate.unitary [Fintype Q] [DecidableEq Q] (g : LocalGate Q) :
    Matrix.unitaryGroup (Q → Bool) ℂ :=
  ⟨g.matrix, g.matrix_mem_unitaryGroup⟩

@[simp]
theorem LocalGate.coe_unitary [Fintype Q] [DecidableEq Q] (g : LocalGate Q) :
    (g.unitary : Matrix (Q → Bool) (Q → Bool) ℂ) = g.matrix := by
  rfl

/-- The matrix of `g.adjoint` is the conjugate transpose of `g.matrix`. -/
theorem LocalGate.matrix_adjoint [Fintype Q] [DecidableEq Q] (g : LocalGate Q) :
    g.adjoint.matrix = g.matrixᴴ := by
  ext y x
  cases g with
  | one q U =>
    rw [conjTranspose_apply, LocalGate.adjoint, LocalGate.matrix_one_apply,
      LocalGate.matrix_one_apply]
    have hsym : (∀ j, j ≠ q → y j = x j) ↔ (∀ j, j ≠ q → x j = y j) :=
      ⟨fun h j hj ↦ (h j hj).symm, fun h j hj ↦ (h j hj).symm⟩
    by_cases h₁ : ∀ j, j ≠ q → y j = x j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h₁),
        ite_eq_left_of_eq_true _ _ (eq_true (hsym.mp h₁))]
      rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h₁),
        ite_eq_right_of_eq_false _ _ (eq_false (mt hsym.mpr h₁)), star_zero]
  | two q₁ q₂ hne U =>
    rw [conjTranspose_apply, LocalGate.adjoint, LocalGate.matrix_two_apply,
      LocalGate.matrix_two_apply]
    have hsym : (∀ j, j ≠ q₁ → j ≠ q₂ → y j = x j) ↔ (∀ j, j ≠ q₁ → j ≠ q₂ → x j = y j) :=
      ⟨fun h j h1 h2 ↦ (h j h1 h2).symm, fun h j h1 h2 ↦ (h j h1 h2).symm⟩
    by_cases h₁ : ∀ j, j ≠ q₁ → j ≠ q₂ → y j = x j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h₁),
        ite_eq_left_of_eq_true _ _ (eq_true (hsym.mp h₁))]
      rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h₁),
        ite_eq_right_of_eq_false _ _ (eq_false (mt hsym.mpr h₁)), star_zero]

/-- Two `LocalGate`s with disjoint supports commute. -/
theorem LocalGate.commute_of_disjoint [Fintype Q] [DecidableEq Q] {g₁ g₂ : LocalGate Q}
    (hdisj : Disjoint g₁.support g₂.support) :
    Commute g₁.matrix g₂.matrix := by
  unfold Commute SemiconjBy
  ext y x
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hmem : ∀ (g : LocalGate Q) (a b : Q → Bool),
      g.matrix a b ≠ 0 → ∀ j, j ∉ g.support → a j = b j := by
    intro g a b hne j hj
    cases g with
    | one q U =>
      rw [LocalGate.matrix_one_apply] at hne
      have hcond : ∀ k, k ≠ q → a k = b k := by
        by_contra h; exact hne (ite_eq_right_of_eq_false _ _ (eq_false h))
      exact hcond j (by simpa [LocalGate.support] using hj)
    | two q₁ q₂ hq U =>
      rw [LocalGate.matrix_two_apply] at hne
      have hcond : ∀ k, k ≠ q₁ → k ≠ q₂ → a k = b k := by
        by_contra h; exact hne (ite_eq_right_of_eq_false _ _ (eq_false h))
      simp only [LocalGate.support, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact hcond j hj.1 hj.2
  have hval : ∀ (g : LocalGate Q) (a b a' b' : Q → Bool),
      (∀ q ∈ g.support, a q = a' q ∧ b q = b' q) →
      (∀ j, j ∉ g.support → a j = b j) →
      (∀ j, j ∉ g.support → a' j = b' j) →
      g.matrix a b = g.matrix a' b' := by
    intro g a b a' b' heq h₁ h₂
    cases g with
    | one q U =>
      have hq := heq q (by simp [LocalGate.support])
      have hc₁ : ∀ j, j ≠ q → a j = b j := fun j hj ↦ h₁ j (by simpa [LocalGate.support] using hj)
      have hc₂ : ∀ j, j ≠ q → a' j = b' j :=
        fun j hj ↦ h₂ j (by simpa [LocalGate.support] using hj)
      rw [LocalGate.matrix_one_apply, LocalGate.matrix_one_apply,
        ite_eq_left_of_eq_true _ _ (eq_true hc₁), ite_eq_left_of_eq_true _ _ (eq_true hc₂),
        hq.1, hq.2]
    | two q₁ q₂ hq U =>
      have hq₁ := heq q₁ (by simp [LocalGate.support])
      have hq₂ := heq q₂ (by simp [LocalGate.support])
      have hc₁ : ∀ j, j ≠ q₁ → j ≠ q₂ → a j = b j :=
        fun j hj₁ hj₂ ↦ h₁ j (by simp [LocalGate.support, hj₁, hj₂])
      have hc₂ : ∀ j, j ≠ q₁ → j ≠ q₂ → a' j = b' j :=
        fun j hj₁ hj₂ ↦ h₂ j (by simp [LocalGate.support, hj₁, hj₂])
      rw [LocalGate.matrix_two_apply, LocalGate.matrix_two_apply,
        ite_eq_left_of_eq_true _ _ (eq_true hc₁), ite_eq_left_of_eq_true _ _ (eq_true hc₂),
        hq₁.1, hq₁.2, hq₂.1, hq₂.2]
  by_cases hoff : ∀ j, j ∉ g₁.support → j ∉ g₂.support → y j = x j
  · let w₁ : Q → Bool := fun j ↦ if j ∈ g₁.support then x j else y j
    let w₂ : Q → Bool := fun j ↦ if j ∈ g₂.support then x j else y j
    have hw₁_uniq : ∀ w, g₁.matrix y w * g₂.matrix w x ≠ 0 → w = w₁ := by
      intro w hw
      have h1 := hmem g₁ y w (left_ne_zero_of_mul hw)
      have h2 := hmem g₂ w x (right_ne_zero_of_mul hw)
      funext j
      by_cases hj₁ : j ∈ g₁.support
      · have hj₂ : j ∉ g₂.support := Finset.disjoint_left.mp hdisj hj₁
        simp [w₁, hj₁, h2 j hj₂]
      · simp [w₁, hj₁, (h1 j hj₁).symm]
    have hw₂_uniq : ∀ w, g₂.matrix y w * g₁.matrix w x ≠ 0 → w = w₂ := by
      intro w hw
      have h2 := hmem g₂ y w (left_ne_zero_of_mul hw)
      have h1 := hmem g₁ w x (right_ne_zero_of_mul hw)
      funext j
      by_cases hj₂ : j ∈ g₂.support
      · have hj₁ : j ∉ g₁.support := Finset.disjoint_right.mp hdisj hj₂
        simp [w₂, hj₂, h1 j hj₁]
      · simp [w₂, hj₂, (h2 j hj₂).symm]
    rw [Finset.sum_eq_single w₁ (fun w _ hw ↦ by_contra fun h ↦ hw (hw₁_uniq w h)) (by simp),
      Finset.sum_eq_single w₂ (fun w _ hw ↦ by_contra fun h ↦ hw (hw₂_uniq w h)) (by simp)]
    have hg₁ : g₁.matrix y w₁ = g₁.matrix w₂ x := by
      refine hval g₁ y w₁ w₂ x ?_ ?_ ?_
      · intro q hq
        have hq₂ : q ∉ g₂.support := Finset.disjoint_left.mp hdisj hq
        simp [w₁, w₂, hq, hq₂]
      · intro j hj; simp [w₁, hj]
      · intro j hj
        by_cases hj₂ : j ∈ g₂.support
        · simp [w₂, hj₂]
        · simp [w₂, hj₂, hoff j hj hj₂]
    have hg₂ : g₂.matrix w₁ x = g₂.matrix y w₂ := by
      refine hval g₂ w₁ x y w₂ ?_ ?_ ?_
      · intro q hq
        have hq₁ : q ∉ g₁.support := Finset.disjoint_right.mp hdisj hq
        simp [w₁, w₂, hq, hq₁]
      · intro j hj
        by_cases hj₁ : j ∈ g₁.support
        · simp [w₁, hj₁]
        · simp [w₁, hj₁, hoff j hj₁ hj]
      · intro j hj; simp [w₂, hj]
    rw [hg₁, hg₂, mul_comm]
  · push Not at hoff
    obtain ⟨j, hj₁, hj₂, hne⟩ := hoff
    have hL : ∀ w, g₁.matrix y w * g₂.matrix w x = 0 := by
      intro w; by_contra h
      have h1 := hmem g₁ y w (left_ne_zero_of_mul h) j hj₁
      have h2 := hmem g₂ w x (right_ne_zero_of_mul h) j hj₂
      exact hne (h1.trans h2)
    have hR : ∀ w, g₂.matrix y w * g₁.matrix w x = 0 := by
      intro w; by_contra h
      have h2 := hmem g₂ y w (left_ne_zero_of_mul h) j hj₂
      have h1 := hmem g₁ w x (right_ne_zero_of_mul h) j hj₁
      exact hne (h2.trans h1)
    simp [hL, hR]

/-- A parallel layer of 1- and 2-qubit gates. -/
abbrev GateLayer (Q : Type*) := List (LocalGate Q)

/-- A layered quantum circuit is a list of gate layers applied sequentially (head first). -/
abbrev LayeredCircuit (Q : Type*) := List (GateLayer Q)

/-- A gate layer is a strict disjoint-qubit depth-1 layer if all gates act on pairwise disjoint
sets of qubits. -/
def IsDisjointLayer [DecidableEq Q] (layer : GateLayer Q) : Prop :=
  layer.Pairwise fun g₁ g₂ ↦ Disjoint g₁.support g₂.support

theorem isDisjointLayer_iff [DecidableEq Q] (layer : GateLayer Q) :
    IsDisjointLayer layer ↔ layer.Pairwise fun g₁ g₂ ↦ Disjoint g₁.support g₂.support := by
  rfl

/-- A layered circuit is valid if every layer is a strict disjoint-qubit layer. -/
def IsValidLayeredCircuit [DecidableEq Q] (C : LayeredCircuit Q) : Prop :=
  ∀ layer ∈ C, IsDisjointLayer layer

theorem isValidLayeredCircuit_iff [DecidableEq Q] (C : LayeredCircuit Q) :
    IsValidLayeredCircuit C ↔ ∀ layer ∈ C, IsDisjointLayer layer := by
  rfl

/-- A layered circuit is `r`-local with respect to metric `dist : Q → Q → ℕ` if every 2-qubit gate
acts on qubits at distance at most `r`. -/
def IsLocalLayeredCircuit (dist : Q → Q → ℕ) (r : ℕ) (C : LayeredCircuit Q) : Prop :=
  ∀ layer ∈ C, ∀ g ∈ layer, ∀ q₁ q₂ h U, g = .two q₁ q₂ h U → dist q₁ q₂ ≤ r

theorem isLocalLayeredCircuit_iff (dist : Q → Q → ℕ) (r : ℕ) (C : LayeredCircuit Q) :
    IsLocalLayeredCircuit dist r C ↔
      ∀ layer ∈ C, ∀ g ∈ layer, ∀ q₁ q₂ h U, g = .two q₁ q₂ h U → dist q₁ q₂ ≤ r := by
  rfl

/-- Circuit depth of a layered circuit is its number of layers. -/
def LayeredCircuit.depth (C : LayeredCircuit Q) : ℕ := C.length

theorem LayeredCircuit.depth_eq_length (C : LayeredCircuit Q) : C.depth = C.length := by
  rfl

@[simp]
theorem LayeredCircuit.depth_nil : LayeredCircuit.depth ([] : LayeredCircuit Q) = 0 := by
  rfl

@[simp]
theorem LayeredCircuit.depth_cons (L : GateLayer Q) (C : LayeredCircuit Q) :
    LayeredCircuit.depth (L :: C) = LayeredCircuit.depth C + 1 := by
  rfl

@[simp]
theorem LayeredCircuit.depth_append (C₁ C₂ : LayeredCircuit Q) :
    LayeredCircuit.depth (C₁ ++ C₂) = LayeredCircuit.depth C₁ + LayeredCircuit.depth C₂ := by
  exact List.length_append

/-- Unitary matrix of a single `GateLayer` (head applied first, matching `Cslib.Quantum.Circuit`).
-/
noncomputable def GateLayer.unitary [Fintype Q] [DecidableEq Q] :
    GateLayer Q → Matrix.unitaryGroup (Q → Bool) ℂ
  | [] => 1
  | g :: gs => GateLayer.unitary gs * g.unitary

/-- Unitary matrix of a `LayeredCircuit` (head layer applied first). -/
noncomputable def LayeredCircuit.unitary [Fintype Q] [DecidableEq Q] :
    LayeredCircuit Q → Matrix.unitaryGroup (Q → Bool) ℂ
  | [] => 1
  | L :: Ls => LayeredCircuit.unitary Ls * L.unitary

/-- Underlying matrix of a `GateLayer`. -/
noncomputable def GateLayer.matrix [Fintype Q] [DecidableEq Q] (L : GateLayer Q) :
    Matrix (Q → Bool) (Q → Bool) ℂ :=
  (L.unitary : Matrix (Q → Bool) (Q → Bool) ℂ)

/-- Underlying matrix of a `LayeredCircuit`. -/
noncomputable def LayeredCircuit.matrix [Fintype Q] [DecidableEq Q] (C : LayeredCircuit Q) :
    Matrix (Q → Bool) (Q → Bool) ℂ :=
  (C.unitary : Matrix (Q → Bool) (Q → Bool) ℂ)

theorem GateLayer.coe_unitary [Fintype Q] [DecidableEq Q] (L : GateLayer Q) :
    (L.unitary : Matrix (Q → Bool) (Q → Bool) ℂ) = L.matrix := by
  rfl

theorem LayeredCircuit.coe_unitary [Fintype Q] [DecidableEq Q] (C : LayeredCircuit Q) :
    (C.unitary : Matrix (Q → Bool) (Q → Bool) ℂ) = C.matrix := by
  rfl

theorem GateLayer.matrix_mem_unitaryGroup [Fintype Q] [DecidableEq Q] (L : GateLayer Q) :
    L.matrix ∈ Matrix.unitaryGroup (Q → Bool) ℂ :=
  L.unitary.property

theorem LayeredCircuit.matrix_mem_unitaryGroup [Fintype Q] [DecidableEq Q] (C : LayeredCircuit Q) :
    C.matrix ∈ Matrix.unitaryGroup (Q → Bool) ℂ :=
  C.unitary.property

@[simp]
theorem GateLayer.unitary_nil [Fintype Q] [DecidableEq Q] :
    GateLayer.unitary ([] : GateLayer Q) = 1 := by
  rfl

@[simp]
theorem GateLayer.unitary_cons [Fintype Q] [DecidableEq Q] (g : LocalGate Q) (L : GateLayer Q) :
    GateLayer.unitary (g :: L) = GateLayer.unitary L * g.unitary := by
  rfl

@[simp]
theorem GateLayer.matrix_nil [Fintype Q] [DecidableEq Q] :
    GateLayer.matrix ([] : GateLayer Q) = 1 := by
  rfl

@[simp]
theorem GateLayer.matrix_cons [Fintype Q] [DecidableEq Q] (g : LocalGate Q) (L : GateLayer Q) :
    GateLayer.matrix (g :: L) = GateLayer.matrix L * g.matrix := by
  rfl

theorem GateLayer.unitary_append [Fintype Q] [DecidableEq Q] (L₁ L₂ : GateLayer Q) :
    GateLayer.unitary (L₁ ++ L₂) = GateLayer.unitary L₂ * GateLayer.unitary L₁ := by
  induction L₁ with
  | nil => simp
  | cons g gs ih => simp [ih, mul_assoc]

theorem GateLayer.matrix_append [Fintype Q] [DecidableEq Q] (L₁ L₂ : GateLayer Q) :
    (L₁ ++ L₂).matrix = L₂.matrix * L₁.matrix := by
  simp [GateLayer.matrix, GateLayer.unitary_append]

@[simp]
theorem LayeredCircuit.unitary_nil [Fintype Q] [DecidableEq Q] :
    LayeredCircuit.unitary ([] : LayeredCircuit Q) = 1 := by
  rfl

@[simp]
theorem LayeredCircuit.unitary_cons [Fintype Q] [DecidableEq Q]
    (L : GateLayer Q) (C : LayeredCircuit Q) :
    LayeredCircuit.unitary (L :: C) = LayeredCircuit.unitary C * L.unitary := by
  rfl

@[simp]
theorem LayeredCircuit.matrix_nil [Fintype Q] [DecidableEq Q] :
    LayeredCircuit.matrix ([] : LayeredCircuit Q) = 1 := by
  rfl

@[simp]
theorem LayeredCircuit.matrix_cons [Fintype Q] [DecidableEq Q]
    (L : GateLayer Q) (C : LayeredCircuit Q) :
    LayeredCircuit.matrix (L :: C) = LayeredCircuit.matrix C * L.matrix := by
  rfl

theorem LayeredCircuit.unitary_append [Fintype Q] [DecidableEq Q]
    (C₁ C₂ : LayeredCircuit Q) :
    LayeredCircuit.unitary (C₁ ++ C₂) = LayeredCircuit.unitary C₂ * LayeredCircuit.unitary C₁ := by
  induction C₁ with
  | nil => simp
  | cons L Ls ih => simp [ih, mul_assoc]

theorem LayeredCircuit.matrix_append [Fintype Q] [DecidableEq Q]
    (C₁ C₂ : LayeredCircuit Q) :
    (C₁ ++ C₂).matrix = C₂.matrix * C₁.matrix := by
  simp [LayeredCircuit.matrix, LayeredCircuit.unitary_append]

/-- Adjoint of a `GateLayer` (reversing gate order and taking per-gate adjoints). -/
noncomputable def GateLayer.adjoint (L : GateLayer Q) : GateLayer Q :=
  (L.map LocalGate.adjoint).reverse

/-- Adjoint of a `LayeredCircuit` (reversing layer order and taking per-layer adjoints). -/
noncomputable def LayeredCircuit.adjoint (C : LayeredCircuit Q) : LayeredCircuit Q :=
  (C.map GateLayer.adjoint).reverse

@[simp]
theorem LayeredCircuit.depth_adjoint (C : LayeredCircuit Q) :
    C.adjoint.depth = C.depth := by
  simp [LayeredCircuit.depth, LayeredCircuit.adjoint]

theorem IsDisjointLayer.adjoint [DecidableEq Q] {L : GateLayer Q} (hL : IsDisjointLayer L) :
    IsDisjointLayer L.adjoint := by
  unfold IsDisjointLayer GateLayer.adjoint at *
  rw [List.pairwise_reverse, List.pairwise_map]
  exact hL.imp fun h ↦ by simpa only [LocalGate.support_adjoint] using h.symm

theorem IsValidLayeredCircuit.adjoint [DecidableEq Q] {C : LayeredCircuit Q}
    (hC : IsValidLayeredCircuit C) : IsValidLayeredCircuit C.adjoint := by
  intro L hL
  simp only [LayeredCircuit.adjoint, List.mem_reverse, List.mem_map] at hL
  obtain ⟨L', hL', rfl⟩ := hL
  exact (hC L' hL').adjoint

theorem IsLocalLayeredCircuit.adjoint {dist : Q → Q → ℕ} {r : ℕ} {C : LayeredCircuit Q}
    (hC : IsLocalLayeredCircuit dist r C) : IsLocalLayeredCircuit dist r C.adjoint := by
  intro L hL g hg q₁ q₂ hne U hEq
  simp only [LayeredCircuit.adjoint, List.mem_reverse, List.mem_map] at hL
  obtain ⟨L', hL', rfl⟩ := hL
  simp only [GateLayer.adjoint, List.mem_reverse, List.mem_map] at hg
  obtain ⟨g', hg', rfl⟩ := hg
  cases g' with
  | one _ _ => cases hEq
  | two a b hab V =>
    cases hEq
    exact hC L' hL' _ hg' q₁ q₂ hne V rfl

theorem GateLayer.matrix_adjoint [Fintype Q] [DecidableEq Q] (L : GateLayer Q) :
    L.adjoint.matrix = L.matrixᴴ := by
  induction L with
  | nil =>
    simp [GateLayer.adjoint, GateLayer.matrix]
  | cons g gs ih =>
    have hrev : GateLayer.adjoint (g :: gs) = GateLayer.adjoint gs ++ [g.adjoint] := by
      simp [GateLayer.adjoint]
    rw [hrev]
    simp only [GateLayer.matrix, GateLayer.unitary_append, GateLayer.unitary_cons,
      GateLayer.unitary_nil, one_mul, Submonoid.coe_mul, conjTranspose_mul]
    rw [← GateLayer.matrix, ih]
    simp [GateLayer.matrix, LocalGate.matrix_adjoint]

theorem LayeredCircuit.matrix_adjoint [Fintype Q] [DecidableEq Q] (C : LayeredCircuit Q) :
    C.adjoint.matrix = C.matrixᴴ := by
  induction C with
  | nil =>
    simp [LayeredCircuit.adjoint, LayeredCircuit.matrix]
  | cons L Ls ih =>
    have hrev : LayeredCircuit.adjoint (L :: Ls) = LayeredCircuit.adjoint Ls ++ [L.adjoint] := by
      simp [LayeredCircuit.adjoint]
    rw [hrev, LayeredCircuit.matrix_append]
    simp only [LayeredCircuit.matrix, LayeredCircuit.unitary_cons, LayeredCircuit.unitary_nil,
      one_mul, Submonoid.coe_mul, conjTranspose_mul]
    rw [← LayeredCircuit.matrix, ih, ← GateLayer.matrix, GateLayer.matrix_adjoint]
    rfl

theorem IsValidLayeredCircuit.append [DecidableEq Q] {C₁ C₂ : LayeredCircuit Q}
    (h₁ : IsValidLayeredCircuit C₁) (h₂ : IsValidLayeredCircuit C₂) :
    IsValidLayeredCircuit (C₁ ++ C₂) := by
  intro L hL
  rcases List.mem_append.mp hL with h | h
  · exact h₁ L h
  · exact h₂ L h

theorem IsLocalLayeredCircuit.append {dist : Q → Q → ℕ} {r : ℕ} {C₁ C₂ : LayeredCircuit Q}
    (h₁ : IsLocalLayeredCircuit dist r C₁) (h₂ : IsLocalLayeredCircuit dist r C₂) :
    IsLocalLayeredCircuit dist r (C₁ ++ C₂) := by
  intro L hL
  rcases List.mem_append.mp hL with h | h
  · exact h₁ L h
  · exact h₂ L h

/-- Flatten a `LayeredCircuit Q` into a `Cslib.Quantum.Circuit n` via `e : Q ≃ Fin n`. -/
def LayeredCircuit.toCslibCircuit {n : ℕ} (e : Q ≃ Fin n) (C : LayeredCircuit Q) : Circuit n :=
  C.flatMap (fun L ↦ L.map (LocalGate.toPlacedGate e))

/-- Exact matrix correspondence between `LayeredCircuit.matrix` and `Cslib.Quantum.Circuit.matrix`.
-/
theorem LayeredCircuit.matrix_eq_submatrix_toCslibCircuit [Fintype Q] [DecidableEq Q] {n : ℕ}
    (e : Q ≃ Fin n) (C : LayeredCircuit Q) :
    C.matrix =
      ((Circuit.matrix (C.toCslibCircuit e) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)).submatrix
        (fun x ↦ x ∘ e.symm) (fun x ↦ x ∘ e.symm) := by
  let pe : (Q → Bool) ≃ (Fin n → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  have hpe : (fun x : Q → Bool ↦ x ∘ e.symm) = pe := rfl
  rw [hpe]
  have hmul : ∀ (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
      (A * B).submatrix pe pe = A.submatrix pe pe * B.submatrix pe pe := by
    intro A B; ext y x
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    exact (Equiv.sum_comp pe (fun w ↦ A (pe y) w * B w (pe x))).symm
  have hlayer : ∀ L : GateLayer Q,
      L.matrix =
        ((Circuit.matrix (L.map (LocalGate.toPlacedGate e)) : Matrix _ _ ℂ)).submatrix
          pe pe := by
    intro L
    induction L with
    | nil =>
      ext y x
      simp [GateLayer.matrix, Circuit.matrix_nil, Matrix.one_apply, pe.injective.eq_iff]
    | cons g gs ih =>
      simp only [GateLayer.matrix, GateLayer.unitary_cons, Submonoid.coe_mul, List.map_cons,
        Circuit.matrix_cons]
      rw [hmul, ← GateLayer.matrix, ih, LocalGate.coe_unitary]
      rw [LocalGate.matrix_eq_submatrix_toPlacedGate e g]
      rfl
  induction C with
  | nil =>
    ext y x
    simp [LayeredCircuit.matrix, LayeredCircuit.toCslibCircuit, Circuit.matrix_nil,
      Matrix.one_apply, pe.injective.eq_iff]
  | cons L Ls ih =>
    simp only [LayeredCircuit.matrix, LayeredCircuit.unitary_cons, Submonoid.coe_mul,
      LayeredCircuit.toCslibCircuit, List.flatMap_cons, Circuit.matrix_append]
    rw [hmul, ← LayeredCircuit.matrix, ← LayeredCircuit.toCslibCircuit, ih, ← GateLayer.matrix,
      hlayer L]

end LocalGatesAndCircuits

section GibbsAndMeasurement

open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The thermal Gibbs density matrix `exp(-β H) / Tr(exp(-β H))` of a Hermitian Hamiltonian `H`
at inverse temperature `β` (`main.tex:53`), defined via the continuous functional calculus
`cfc Real.exp (-(β • H))`. -/
noncomputable def gibbsDensity (H : Matrix ι ι ℂ) (β : ℝ) : Matrix ι ι ℂ :=
  ((cfc Real.exp (-(β • H))).trace)⁻¹ • cfc Real.exp (-(β • H))

/-- The Gibbs density matrix of any Hermitian Hamiltonian on a nonempty Hilbert space is a valid
density matrix (`Cslib.Quantum.IsDensityMatrix`). -/
theorem isDensityMatrix_gibbsDensity [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (β : ℝ) : IsDensityMatrix (gibbsDensity H β) := by
  set K : Matrix ι ι ℂ := -(β • H)
  have hK : K.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_neg, conjTranspose_smul, hH.eq, star_trivial]
  have hcfc : cfc Real.exp K =
      (hK.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (fun i ↦ (Real.exp (hK.eigenvalues i) : ℂ)) *
        (hK.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
    rw [hK.cfc_eq Real.exp, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    rfl
  have hexp_psd : (cfc Real.exp K).PosSemidef := by
    rw [hcfc]
    have hdiag_psd : (Matrix.diagonal fun i ↦ (Real.exp (hK.eigenvalues i) : ℂ)).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      exact Complex.zero_le_real.mpr (Real.exp_pos _).le
    exact hdiag_psd.mul_mul_conjTranspose_same _
  have htr_eq : (cfc Real.exp K).trace = ((∑ i : ι, Real.exp (hK.eigenvalues i) : ℝ) : ℂ) := by
    rw [hcfc, Matrix.trace_mul_cycle]
    have hUU : (hK.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *
        (hK.eigenvectorUnitary : Matrix ι ι ℂ) = 1 := by
      simpa [star_eq_conjTranspose] using
        Unitary.star_mul_self_of_mem hK.eigenvectorUnitary.property
    rw [hUU, Matrix.one_mul, Matrix.trace_diagonal, Complex.ofReal_sum]
  have htr_pos_real : 0 < ∑ i : ι, Real.exp (hK.eigenvalues i) := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact Finset.sum_pos' (fun i _ ↦ (Real.exp_pos _).le)
      ⟨i₀, Finset.mem_univ i₀, Real.exp_pos _⟩
  have htr_ne : (cfc Real.exp K).trace ≠ 0 := by
    rw [htr_eq]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt htr_pos_real)
  refine ⟨?_, ?_⟩
  · rw [gibbsDensity, htr_eq, ← Complex.ofReal_inv]
    exact hexp_psd.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr htr_pos_real.le))
  · rw [gibbsDensity, Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ htr_ne]

/-- Unitary equivariance of the Gibbs density matrix:
`U * gibbsDensity H β * Uᴴ = gibbsDensity (U * H * Uᴴ) β` (`main.tex:90, 125`). -/
theorem gibbsDensity_conj_unitary {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ)
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    U * gibbsDensity H β * Uᴴ = gibbsDensity (U * H * Uᴴ) β := by
  have hU'U : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  let u : Matrix.unitaryGroup ι ℂ := ⟨U, hU⟩
  have hK : IsSelfAdjoint (-(β • H)) := by
    change (-(β • H)).IsHermitian
    rw [Matrix.IsHermitian, conjTranspose_neg, conjTranspose_smul, hH.eq, star_trivial]
  have hmap : Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u (-(β • H)) = -(β • (U * H * Uᴴ)) := by
    simp [Unitary.conjStarAlgAut_apply, u, star_eq_conjTranspose]
  have hφ : Continuous (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u).toStarAlgHom := by
    change Continuous (fun A : Matrix ι ι ℂ ↦ U * A * star U)
    exact (continuous_const.mul continuous_id).mul continuous_const
  have hφa :
      IsSelfAdjoint ((Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u).toStarAlgHom (-(β • H))) := by
    change (U * (-(β • H)) * star U).IsHermitian
    rw [Matrix.IsHermitian, star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, conjTranspose_neg, conjTranspose_smul, hH.eq, star_trivial,
      Matrix.mul_assoc]
  have hexp : U * cfc Real.exp (-(β • H)) * Uᴴ = cfc Real.exp (-(β • (U * H * Uᴴ))) := by
    have hcfc := (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u).toStarAlgHom.map_cfc Real.exp
      (-(β • H)) (hf := Real.continuous_exp.continuousOn) (ha := hK) (hφ := hφ) (hφa := hφa)
    simpa [Unitary.conjStarAlgAut_apply, u, star_eq_conjTranspose, hmap] using hcfc
  have htr : (cfc Real.exp (-(β • (U * H * Uᴴ)))).trace = (cfc Real.exp (-(β • H))).trace := by
    rw [← hexp, Matrix.trace_mul_cycle, hU'U, Matrix.one_mul]
  rw [gibbsDensity, gibbsDensity, htr, Matrix.mul_smul, Matrix.smul_mul, hexp]

/-- Closed-form Gibbs density matrix of a diagonal Hamiltonian `diag(E)`. -/
theorem gibbsDensity_diagonal (E : ι → ℝ) (β : ℝ) :
    gibbsDensity (Matrix.diagonal fun x ↦ (E x : ℂ)) β =
      Matrix.diagonal fun x ↦
        ((Real.exp (-β * E x) / ∑ y, Real.exp (-β * E y) : ℝ) : ℂ) := by
  have harg : -(β • Matrix.diagonal fun x ↦ (E x : ℂ)) =
      Matrix.diagonal fun x ↦ ((-β * E x : ℝ) : ℂ) := by
    ext x y
    by_cases h : x = y
    · subst h; simp [Complex.real_smul]
    · simp [h]
  have hexp : cfc Real.exp (-(β • Matrix.diagonal fun x ↦ (E x : ℂ))) =
      Matrix.diagonal fun x ↦ ((Real.exp (-β * E x) : ℝ) : ℂ) := by
    rw [harg]
    let d : ι → ℝ := fun x ↦ -β * E x
    let D : Matrix ι ι ℂ := Matrix.diagonal fun x ↦ (d x : ℂ)
    have hSA : IsSelfAdjoint D :=
      Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun x ↦ by simp)
    have hmem : ∀ x : ι, d x ∈ spectrum ℝ D := by
      intro x
      rw [spectrum.mem_iff]
      rintro ⟨u, hu⟩
      have h0 : (algebraMap ℝ (Matrix ι ι ℂ) (d x) - D) x = 0 := by
        ext y
        simp only [Pi.zero_apply, Matrix.sub_apply, Algebra.algebraMap_eq_smul_one,
          Matrix.smul_apply, Matrix.one_apply, D, Matrix.diagonal_apply]
        by_cases hxy : x = y
        · subst hxy; simp [Complex.real_smul]
        · simp [hxy]
      have h1 : (u.val * u.inv) x x = 1 := by
        rw [u.val_inv]; simp
      have h2 : (u.val * u.inv) x x = 0 := by
        have hu' : u.val = algebraMap ℝ (Matrix ι ι ℂ) (d x) - D := hu
        rw [hu', Matrix.mul_apply]
        exact Finset.sum_eq_zero fun y _ ↦ by
          have := congr_fun h0 y
          simp [this]
      exact one_ne_zero (h1.symm.trans h2)
    have hdiag_hom : ∀ g : C(spectrum ℝ D, ℝ),
        cfcHom hSA g = Matrix.diagonal fun x ↦ (g ⟨d x, hmem x⟩ : ℂ) := by
      let φ : C(spectrum ℝ D, ℝ) →⋆ₐ[ℝ] Matrix ι ι ℂ :=
        { toFun := fun g ↦ Matrix.diagonal fun x ↦ (g ⟨d x, hmem x⟩ : ℂ)
          map_one' := by ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
          map_mul' := fun f g ↦ by ext i j; by_cases h : i = j <;> simp [h]
          map_zero' := by ext i j; simp
          map_add' := fun f g ↦ by ext i j; by_cases h : i = j <;> simp [h]
          commutes' := fun r ↦ by
            ext i j; by_cases h : i = j <;> simp [h, Algebra.algebraMap_eq_smul_one]
          map_star' := fun f ↦ by
            ext i j
            by_cases h : i = j
            · subst h; simp
            · simp [h, Ne.symm h] }
      have hfin : FiniteDimensional ℝ C(spectrum ℝ D, ℝ) :=
        FiniteDimensional.of_injective (ContinuousMap.coeFnLinearMap ℝ (M := ℝ))
          DFunLike.coe_injective
      have hcont : Continuous φ :=
        LinearMap.continuous_of_finiteDimensional (f := φ.toLinearMap)
      have hid : φ (.restrict (spectrum ℝ D) (.id ℝ)) = D := by
        ext i j; by_cases h : i = j <;> simp [φ, D, h]
      intro g
      exact congr_fun (congr_arg DFunLike.coe
        (cfcHom_eq_of_continuous_of_map_id hSA φ hcont hid)) g
    rw [cfc_apply Real.exp D hSA Real.continuous_exp.continuousOn, hdiag_hom]
    rfl
  have htr : (cfc Real.exp (-(β • Matrix.diagonal fun x ↦ (E x : ℂ)))).trace =
      ((∑ y : ι, Real.exp (-β * E y) : ℝ) : ℂ) := by
    rw [hexp, Matrix.trace_diagonal, Complex.ofReal_sum]
  rw [gibbsDensity, htr, hexp]
  ext x y
  by_cases h : x = y
  · subst h
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, ↓reduceIte, smul_eq_mul,
      div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_inv]
  · simp [h]

/-- Simultaneous computational-basis measurement channel on all basis states (dephasing),
defined directly via `Cslib.Quantum.classicalDensityBranch`. -/
noncomputable def measureAll (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ x : ι, classicalDensityBranch id x ρ

/-- Simultaneous computational-basis measurement extracts the diagonal of a density matrix. -/
theorem measureAll_eq_diagonal (ρ : Matrix ι ι ℂ) :
    measureAll ρ = Matrix.diagonal ρ.diag := by
  ext i j
  rw [measureAll, Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i (fun x _ hx ↦ by simp [classicalDensityBranch_apply, hx.symm])
      (by simp)]
    simp [classicalDensityBranch_apply]
  · simp only [hij, ↓reduceIte]
    exact Finset.sum_eq_zero fun x _ ↦ by
      rw [classicalDensityBranch_apply]
      have hnc : ¬ (i = x ∧ j = x) := by rintro ⟨rfl, rfl⟩; exact hij rfl
      simp [hnc]

/-- Measuring a pure state `|ψ⟩⟨ψ|` in the computational basis yields the diagonal matrix of
Born probabilities `|ψ_x|²`. -/
theorem measureAll_pureState (ψ : EuclideanSpace ℂ ι) :
    measureAll (pureState ψ) = Matrix.diagonal fun x ↦ ((‖ψ.ofLp x‖ ^ 2 : ℝ) : ℂ) := by
  rw [measureAll_eq_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply, ↓reduceIte, Matrix.diag_apply, pureState_apply,
      Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  · simp [hij]

/-- Simultaneous computational-basis measurement preserves `Cslib.Quantum.IsDensityMatrix`. -/
theorem isDensityMatrix_measureAll {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (measureAll ρ) := by
  refine ⟨?_, ?_⟩
  · rw [measureAll]
    exact Matrix.posSemidef_sum _ fun x _ ↦ classicalDensityBranch_posSemidef id x hρ.posSemidef
  · rw [measureAll, Matrix.trace_sum, sum_trace_classicalDensityBranch, hρ.trace_eq_one]

/-- The all-`|0⟩` (`|+1⟩`) computational basis state on register `Q`. -/
noncomputable def zeroState (Q : Type*) [Fintype Q] :
    EuclideanSpace ℂ (Q → Bool) :=
  ket (fun _ ↦ false)

/-- Entry formula for `zeroState Q`. -/
theorem zeroState_apply {Q : Type*} [Fintype Q] (x : Q → Bool) :
    (zeroState Q).ofLp x = if x = fun _ ↦ false then 1 else 0 := by
  rw [zeroState, ket_apply]

/-- Action of a unitary `U` on a state vector `ψ` in coordinates is matrix-vector multiplication. -/
theorem unitaryEquiv_apply_ofLp
    (U : Matrix.unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) (y : ι) :
    (unitaryEquiv U ψ).ofLp y = ∑ x : ι, (U : Matrix ι ι ℂ) y x * ψ.ofLp x := by
  rfl

/-- Composition law for `unitaryEquiv` on a product of unitaries. -/
theorem unitaryEquiv_mul_apply
    (U V : Matrix.unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    unitaryEquiv (U * V) ψ = unitaryEquiv U (unitaryEquiv V ψ) := by
  ext y
  simp only [unitaryEquiv_apply_ofLp, Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Output density matrix of a pre-processing / simultaneous-measurement / post-processing
quantum Gibbs sampling algorithm: start from `|0⟩^{⊗|Q|}`, apply `C_pre`, measure all qubits
simultaneously in the computational basis, and apply `C_post`. -/
noncomputable def gibbsSampleState {Q : Type*} [Fintype Q] [DecidableEq Q]
    (C_pre C_post : LayeredCircuit Q) : Matrix (Q → Bool) (Q → Bool) ℂ :=
  C_post.matrix *
    measureAll (pureState (unitaryEquiv C_pre.unitary (zeroState Q))) *
    C_post.matrixᴴ

/-- Unfolding formula for `gibbsSampleState`. -/
theorem gibbsSampleState_eq {Q : Type*} [Fintype Q] [DecidableEq Q]
    (C_pre C_post : LayeredCircuit Q) :
    gibbsSampleState C_pre C_post =
      C_post.matrix *
        measureAll (pureState (unitaryEquiv C_pre.unitary (zeroState Q))) *
        C_post.matrixᴴ := by
  rfl

/-- `gibbsSampleState` always produces a valid density matrix. -/
theorem isDensityMatrix_gibbsSampleState {Q : Type*} [Fintype Q] [DecidableEq Q]
    (C_pre C_post : LayeredCircuit Q) :
    IsDensityMatrix (gibbsSampleState C_pre C_post) := by
  have hnorm : ‖unitaryEquiv C_pre.unitary (zeroState Q)‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, zeroState, norm_ket]
  have hmeas := isDensityMatrix_measureAll (isDensityMatrix_pureState hnorm)
  exact hmeas.conj_unitary C_post.unitary.property

/-- Master sampling reduction: if `C_pre` prepares amplitudes matching a diagonal Hamiltonian
`H_diag = diag(E)` at inverse temperature `β` and `C_post` conjugates `H_diag` to `H`, then
`gibbsSampleState C_pre C_post = gibbsDensity H β`. -/
theorem gibbsSampleState_eq_gibbsDensity {Q : Type*} [Fintype Q] [DecidableEq Q]
    (C_pre C_post : LayeredCircuit Q) (E : (Q → Bool) → ℝ) (H : Matrix (Q → Bool) (Q → Bool) ℂ)
    (β : ℝ)
    (hamp : ∀ x, ‖(unitaryEquiv C_pre.unitary (zeroState Q)).ofLp x‖ ^ 2 =
      Real.exp (-β * E x) / ∑ y, Real.exp (-β * E y))
    (hconj : C_post.matrix * Matrix.diagonal (fun x ↦ (E x : ℂ)) * C_post.matrixᴴ = H) :
    gibbsSampleState C_pre C_post = gibbsDensity H β := by
  rw [gibbsSampleState, measureAll_pureState]
  have hdiag : (Matrix.diagonal fun x ↦
      ((‖(unitaryEquiv C_pre.unitary (zeroState Q)).ofLp x‖ ^ 2 : ℝ) : ℂ)) =
      gibbsDensity (Matrix.diagonal fun x ↦ (E x : ℂ)) β := by
    rw [gibbsDensity_diagonal]
    congr 1; funext x; rw [hamp x]
  have hdiag_herm : (Matrix.diagonal fun x ↦ (E x : ℂ)).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ by simp)
  have hmem : C_post.matrix ∈ Matrix.unitaryGroup (Q → Bool) ℂ := C_post.unitary.property
  rw [hdiag, gibbsDensity_conj_unitary hdiag_herm β hmem, hconj]

end GibbsAndMeasurement

end Papers.arxiv_2511_10839
