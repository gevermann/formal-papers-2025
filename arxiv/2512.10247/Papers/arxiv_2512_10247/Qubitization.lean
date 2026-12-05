module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-Fang Chen, Robbie King, "Catalytic
   Tomography of Ground States", arXiv:2512.10247, https://arxiv.org/abs/2512.10247. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_10247.Defs
public import Papers.arxiv_2512_10247.Implementation
public import Papers.arxiv_2512_10247.QueryCircuit

import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Hermitianization, LCU Walk Circuit, and Qubitization (`arXiv:2512.10247`)

This module constructs the Hermitianization circuit, LCU filtered block-encoding circuit,
qubitization walk circuit, and 2D approximate invariant-subspace analysis used in Algorithms 1 and 2
(`alg:main` and `alg:local`) of Chi-Fang Chen and Robbie King,
*"Catalytic Tomography of Ground States"* (`arXiv:2512.10247`).

## Main definitions

* `halfHermCircuit`: 4-step query circuit (2 calls to `V_A / V_Aᴴ`, 0 evolution time) producing a
  Hermitian unitary block-encoding of `(1 / 2) • A`.
* `lcuCircuit`, `walkCircuit`, `qubitizationReflect`, `qubitizationWalk`: explicit query circuits
  for the Riemann-sum LCU block-encoding `U_LCU` and qubitization walk `W = R U_LCU`.

## Main results

* `halfHermCircuit_spec`, `evalCircuit_lcuCircuit`, `evalCircuit_lcuCircuit_spec`,
  `evalCircuit_walkCircuit`: exact evaluation and cost bounds for Hermitianization, LCU filtering,
  and the qubitization walk.
* `qubitization_walk_approx_eigenstates`: 2D approximate invariant-subspace analysis showing that
  whenever `‖(topLeftBlock U a₀) ψ₀ - μ ψ₀‖ ≤ η` with `|μ| ≤ 1 / 2` and `0 ≤ η ≤ 1 / 4`, the
  initial state `|a₀⟩ ⊗ |ψ₀⟩` splits equally as `(w₊ + w₋) / √2` into unit vectors satisfying
  `‖W w_± - e^{± i arccos μ} w_±‖ ≤ 8 η` with `arccos μ ∈ [π / 3, 2π / 3]`.
-/

public section

namespace Papers.arxiv_2512_10247

open scoped Matrix Matrix.Norms.L2Operator Kronecker NNReal
open Matrix

section HalfHermitianizationAndWalk

/-- Single-qubit `1/2`-rescaling Hermitian unitary `[[1/2, √3/2], [√3/2, -1/2]]`. -/
noncomputable def halfScaleMatrix : Matrix Bool Bool ℂ :=
  Matrix.of fun a b ↦
    match a, b with
    | false, false => (1 / 2 : ℂ)
    | false, true => ((Real.sqrt 3 / 2 : ℝ) : ℂ)
    | true, false => ((Real.sqrt 3 / 2 : ℝ) : ℂ)
    | true, true => (-1 / 2 : ℂ)

/-- Single-qubit Hadamard gate `(1 / √2) [[1, 1], [1, -1]]`. -/
noncomputable def hadamard2 : Matrix Bool Bool ℂ :=
  Matrix.of fun a b ↦
    match a, b with
    | false, false => ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    | false, true => ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    | true, false => ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    | true, true => -((Real.sqrt 2 : ℝ)⁻¹ : ℂ)

/-- Single-qubit Pauli-X gate `[[0, 1], [1, 0]]`. -/
def pauliX2 : Matrix Bool Bool ℂ :=
  Matrix.of fun a b ↦ if a = b then 0 else 1

/-- `halfScaleMatrix` is Hermitian. -/
theorem isHermitian_halfScaleMatrix : halfScaleMatrix.IsHermitian := by
  ext a b
  cases a <;> cases b <;> simp [halfScaleMatrix]

/-- `halfScaleMatrix` is unitary. -/
theorem halfScaleMatrix_mem_unitaryGroup : halfScaleMatrix ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, isHermitian_halfScaleMatrix.eq]
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num)
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, halfScaleMatrix] <;> ring_nf <;>
    rw [hsq3] <;> norm_num

/-- `hadamard2` is Hermitian. -/
theorem isHermitian_hadamard2 : hadamard2.IsHermitian := by
  ext a b
  cases a <;> cases b <;> simp [hadamard2]

/-- `hadamard2` is unitary. -/
theorem hadamard2_mem_unitaryGroup : hadamard2 ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, isHermitian_hadamard2.eq]
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  have hinv2 : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (1 / 2 : ℂ) := by
    rw [← mul_inv, hsq2]; norm_num
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, hadamard2, hinv2] <;> norm_num

/-- `pauliX2` is Hermitian. -/
theorem isHermitian_pauliX2 : pauliX2.IsHermitian := by
  ext a b
  cases a <;> cases b <;> simp [pauliX2]

/-- `pauliX2` is unitary. -/
theorem pauliX2_mem_unitaryGroup : pauliX2 ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, isHermitian_pauliX2.eq]
  ext a b
  cases a <;> cases b <;> simp [Matrix.mul_apply, pauliX2]

/-- Helper: Kronecker product of two unitaries is unitary. -/
theorem kronecker_mem_unitaryGroup {α₁ α₂ : Type*}
    [Fintype α₁] [DecidableEq α₁] [Fintype α₂] [DecidableEq α₂]
    {U₁ : Matrix α₁ α₁ ℂ} {U₂ : Matrix α₂ α₂ ℂ}
    (hU₁ : U₁ ∈ Matrix.unitaryGroup α₁ ℂ) (hU₂ : U₂ ∈ Matrix.unitaryGroup α₂ ℂ) :
    (U₁ ⊗ₖ U₂) ∈ Matrix.unitaryGroup (α₁ × α₂) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul]
  have h1 := Matrix.mem_unitaryGroup_iff.mp hU₁
  have h2 := Matrix.mem_unitaryGroup_iff.mp hU₂
  rw [Matrix.star_eq_conjTranspose] at h1 h2
  rw [h1, h2, Matrix.one_kronecker_one]

/-- 4-step Hermitianization + `1/2`-rescaling circuit on `((Bool × Bool) × β) × ι`:
uses 2 calls to `V_A / V_Aᴴ`, 0 evolution time, and evaluates to a Hermitian unitary
block-encoding `(1 / 2) • A` in the `((false, false), b₀)` block whenever `A` is Hermitian. -/
noncomputable def halfHermCircuit {β ι : Type*} [Fintype β] [DecidableEq β] :
    List (CatalyticStep β (Bool × Bool) ι) :=
  [ .ancillaGate (((1 : Matrix Bool Bool ℂ) ⊗ₖ (pauliX2 * hadamard2)) ⊗ₖ (1 : Matrix β β ℂ))
      (kronecker_mem_unitaryGroup
        (kronecker_mem_unitaryGroup (Submonoid.one_mem _)
          (Submonoid.mul_mem _ pauliX2_mem_unitaryGroup hadamard2_mem_unitaryGroup))
        (Submonoid.one_mem _)),
    .ctrlBlockEncoding fun p : Bool × Bool ↦ !p.2,
    .ctrlBlockEncodingAdj fun p : Bool × Bool ↦ p.2,
    .ancillaGate ((halfScaleMatrix ⊗ₖ hadamard2) ⊗ₖ (1 : Matrix β β ℂ))
      (kronecker_mem_unitaryGroup
        (kronecker_mem_unitaryGroup halfScaleMatrix_mem_unitaryGroup hadamard2_mem_unitaryGroup)
        (Submonoid.one_mem _)) ]

/-- `halfHermCircuit` uses exactly 2 calls to `V_A / V_Aᴴ`. -/
theorem circuitBlockEncodingCalls_halfHermCircuit {β ι : Type*} [Fintype β] [DecidableEq β] :
    circuitBlockEncodingCalls (halfHermCircuit (β := β) (ι := ι)) = 2 := by
  simp [halfHermCircuit]

/-- `halfHermCircuit` uses 0 Hamiltonian evolution time. -/
theorem circuitEvolutionTime_halfHermCircuit {β ι : Type*} [Fintype β] [DecidableEq β] :
    circuitEvolutionTime (halfHermCircuit (β := β) (ι := ι)) = 0 := by
  simp [halfHermCircuit]

/-- Evaluation properties of `halfHermCircuit`: for any Hermitian `H` and exact block-encoding `V_A`
of a Hermitian observable `A`, `V_half := evalCircuit H V_A halfHermCircuit` is unitary,
Hermitian, and satisfies `topLeftBlock V_half ((false, false), b₀) = (1 / 2) • A`. -/
theorem halfHermCircuit_spec {β ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    {H A : Matrix ι ι ℂ} {V_A : Matrix (β × ι) (β × ι) ℂ} {b₀ : β}
    (hH : H.IsHermitian) (hA : A.IsHermitian) (hVA : IsBlockEncoding V_A b₀ A 0) :
    let V_half := evalCircuit H V_A halfHermCircuit
    V_half ∈ Matrix.unitaryGroup (((Bool × Bool) × β) × ι) ℂ ∧
      V_half.IsHermitian ∧
      topLeftBlock V_half ((false, false), b₀) = ((1 / 2 : ℝ) : ℂ) • A := by
  intro V_half
  have hunit : V_half ∈ Matrix.unitaryGroup (((Bool × Bool) × β) × ι) ℂ :=
    evalCircuit_mem_unitaryGroup hH hVA.unitary halfHermCircuit
  -- Compute the middle 2-step block-diagonal operator `C = |false⟩⟨false| ⊗ V_A + |true⟩⟨true| ⊗
  -- V_Aᴴ`.
  let C : Matrix (((Bool × Bool) × β) × ι) (((Bool × Bool) × β) × ι) ℂ :=
    Matrix.of fun p q ↦
      if p.1.1 = q.1.1 then
        if p.1.1.2 then V_Aᴴ (p.1.2, p.2) (q.1.2, q.2)
        else V_A (p.1.2, p.2) (q.1.2, q.2)
      else 0
  have hC_eq :
      (CatalyticStep.ctrlBlockEncodingAdj (β := β) (α := Bool × Bool) (ι := ι)
        fun p ↦ p.2).eval H V_A *
      (CatalyticStep.ctrlBlockEncoding (β := β) (α := Bool × Bool) (ι := ι)
        fun p ↦ !p.2).eval H V_A = C := by
    ext p q
    simp only [C, Matrix.mul_apply, Matrix.of_apply,
      CatalyticStep.eval_ctrlBlockEncodingAdj_apply, CatalyticStep.eval_ctrlBlockEncoding_apply]
    rw [Fintype.sum_prod_type]
    by_cases h11 : p.1.1 = q.1.1
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h11 hn)]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single p.1.1]
      · simp only [↓reduceIte, h11]
        cases hq2 : q.1.1.2
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
          rw [Finset.sum_eq_single p.1.2]
          · rw [Finset.sum_eq_single p.2]
            · simp
            · intro i _ hi; simp [Ne.symm hi]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro b _ hb; simp [Ne.symm hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
          rw [Finset.sum_eq_single q.1.2]
          · rw [Finset.sum_eq_single q.2]
            · simp
            · intro i _ hi; simp [hi]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h11)]
      refine Finset.sum_eq_zero fun g _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases h1 : p.1.1 = g.1
      · have h2 : g.1 ≠ q.1.1 := fun h ↦ h11 (h1.trans h)
        simp [h1, h2]
      · simp [h1]
  let L : Matrix (((Bool × Bool) × β) × ι) (((Bool × Bool) × β) × ι) ℂ :=
    ((halfScaleMatrix ⊗ₖ hadamard2) ⊗ₖ (1 : Matrix β β ℂ)) ⊗ₖ (1 : Matrix ι ι ℂ)
  let R : Matrix (((Bool × Bool) × β) × ι) (((Bool × Bool) × β) × ι) ℂ :=
    (((1 : Matrix Bool Bool ℂ) ⊗ₖ (pauliX2 * hadamard2)) ⊗ₖ (1 : Matrix β β ℂ)) ⊗ₖ
      (1 : Matrix ι ι ℂ)
  have hV_eq : V_half = L * C * R := by
    simp only [V_half, halfHermCircuit, evalCircuit_cons, evalCircuit_nil, Matrix.one_mul,
      CatalyticStep.eval_ancillaGate]
    change ((L * CatalyticStep.eval H V_A (CatalyticStep.ctrlBlockEncodingAdj fun p ↦ p.2)) *
      CatalyticStep.eval H V_A (CatalyticStep.ctrlBlockEncoding fun p ↦ !p.2)) * R = L * C * R
    rw [Matrix.mul_assoc L, hC_eq]
  -- Explicit entry formula for `V_half`!
  have hV_entry : ∀ p q : ((Bool × Bool) × β) × ι,
      V_half p q =
        halfScaleMatrix p.1.1.1 q.1.1.1 *
          (hadamard2 p.1.1.2 false * (pauliX2 * hadamard2) false q.1.1.2 *
              V_A (p.1.2, p.2) (q.1.2, q.2) +
            hadamard2 p.1.1.2 true * (pauliX2 * hadamard2) true q.1.1.2 *
              V_Aᴴ (p.1.2, p.2) (q.1.2, q.2)) := by
    intro p q
    rw [hV_eq]
    set PH : Matrix Bool Bool ℂ := pauliX2 * hadamard2
    have hL_ent : ∀ r : ((Bool × Bool) × β) × ι,
        L p r = if r.1.2 = p.1.2 ∧ r.2 = p.2 then
          halfScaleMatrix p.1.1.1 r.1.1.1 * hadamard2 p.1.1.2 r.1.1.2 else 0 := by
      intro r
      simp only [L, Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases h1 : p.1.2 = r.1.2 <;> by_cases h2 : p.2 = r.2 <;> simp [h1, h2, eq_comm]
    have hR_ent : ∀ r : ((Bool × Bool) × β) × ι,
        R r q = if r.1.1.1 = q.1.1.1 ∧ r.1.2 = q.1.2 ∧ r.2 = q.2 then
          PH r.1.1.2 q.1.1.2 else 0 := by
      intro r
      simp only [R, PH, Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases h0 : r.1.1.1 = q.1.1.1 <;> by_cases h1 : r.1.2 = q.1.2 <;>
        by_cases h2 : r.2 = q.2 <;> simp [h0, h1, h2]
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, hL_ent, hR_ent]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Finset.sum_eq_single q.1.1.1]
    · simp only [true_and]
      have hcoll : ∀ b₂ : Bool,
          ∑ b : β, ∑ i : ι,
            (∑ r : ((Bool × Bool) × β) × ι,
              (if r.1.2 = p.1.2 ∧ r.2 = p.2 then
                halfScaleMatrix p.1.1.1 r.1.1.1 * hadamard2 p.1.1.2 r.1.1.2 else 0) *
              C r (((q.1.1.1, b₂), b), i)) *
            (if b = q.1.2 ∧ i = q.2 then PH b₂ q.1.1.2 else 0) =
          halfScaleMatrix p.1.1.1 q.1.1.1 * hadamard2 p.1.1.2 b₂ *
            PH b₂ q.1.1.2 *
            (if b₂ then V_Aᴴ (p.1.2, p.2) (q.1.2, q.2) else V_A (p.1.2, p.2) (q.1.2, q.2)) := by
        intro b₂
        rw [Finset.sum_eq_single q.1.2]
        · rw [Finset.sum_eq_single q.2]
          · simp only [and_self, ↓reduceIte]
            rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
              Finset.sum_eq_single q.1.1.1]
            · rw [Finset.sum_eq_single b₂]
              · rw [Finset.sum_eq_single p.1.2]
                · rw [Finset.sum_eq_single p.2]
                  · cases b₂ <;> simp [C] <;> ring
                  · intro i _ hi; simp [hi]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro b _ hb; simp [hb]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro x _ hx; refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
                simp [C, hx]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro x _ hx
              refine Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun b _ ↦
                Finset.sum_eq_zero fun i _ ↦ ?_
              simp [C, hx]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro i _ hi; simp [hi]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hsum_eq : ∑ b₂ : Bool, ∑ b : β, ∑ i : ι,
            (∑ r : ((Bool × Bool) × β) × ι,
              (if r.1.2 = p.1.2 ∧ r.2 = p.2 then
                halfScaleMatrix p.1.1.1 r.1.1.1 * hadamard2 p.1.1.2 r.1.1.2 else 0) *
              C r (((q.1.1.1, b₂), b), i)) *
            (if b = q.1.2 ∧ i = q.2 then PH b₂ q.1.1.2 else 0) =
          ∑ b₂ : Bool, halfScaleMatrix p.1.1.1 q.1.1.1 * hadamard2 p.1.1.2 b₂ *
            PH b₂ q.1.1.2 *
            (if b₂ then V_Aᴴ (p.1.2, p.2) (q.1.2, q.2) else V_A (p.1.2, p.2) (q.1.2, q.2)) :=
        Finset.sum_congr rfl fun b₂ _ ↦ hcoll b₂
      rw [hsum_eq, Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      ring
    · intro x _ hx
      refine Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun b _ ↦
        Finset.sum_eq_zero fun i _ ↦ ?_
      simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hherm : V_half.IsHermitian := by
    ext p q
    rw [Matrix.conjTranspose_apply, hV_entry q p, hV_entry p q]
    have hhs : star (halfScaleMatrix q.1.1.1 p.1.1.1) = halfScaleMatrix p.1.1.1 q.1.1.1 :=
      congrFun (congrFun isHermitian_halfScaleMatrix.eq p.1.1.1) q.1.1.1
    have hcoeff1 :
        star (hadamard2 q.1.1.2 false * (pauliX2 * hadamard2) false p.1.1.2) =
          hadamard2 p.1.1.2 true * (pauliX2 * hadamard2) true q.1.1.2 := by
      cases p.1.1.2 <;> cases q.1.1.2 <;>
        simp [hadamard2, pauliX2, Matrix.mul_apply, mul_comm]
    have hcoeff2 :
        star (hadamard2 q.1.1.2 true * (pauliX2 * hadamard2) true p.1.1.2) =
          hadamard2 p.1.1.2 false * (pauliX2 * hadamard2) false q.1.1.2 := by
      cases p.1.1.2 <;> cases q.1.1.2 <;>
        simp [hadamard2, pauliX2, Matrix.mul_apply, mul_comm]
    rw [star_mul', hhs, star_add, star_mul' (hadamard2 q.1.1.2 false * _),
      star_mul' (hadamard2 q.1.1.2 true * _), hcoeff1, hcoeff2]
    simp only [Matrix.conjTranspose_apply, star_star]
    ring
  have htl : topLeftBlock V_half ((false, false), b₀) = ((1 / 2 : ℝ) : ℂ) • A := by
    ext i j
    rw [topLeftBlock_apply, hV_entry]
    have hinv2 : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (1 / 2 : ℂ) := by
      rw [← mul_inv]
      have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
        exact_mod_cast Real.mul_self_sqrt (by norm_num)
      rw [hsq2]; norm_num
    have hVA_ij : V_A (b₀, i) (b₀, j) = A i j := by
      simpa [topLeftBlock_apply] using congrFun (congrFun hVA.topLeftBlock_eq i) j
    have hVAH_ij : V_Aᴴ (b₀, i) (b₀, j) = A i j := by
      rw [Matrix.conjTranspose_apply]
      have hji : V_A (b₀, j) (b₀, i) = A j i := by
        simpa [topLeftBlock_apply] using congrFun (congrFun hVA.topLeftBlock_eq j) i
      rw [hji]
      exact congrFun (congrFun hA.eq i) j
    simp only [halfScaleMatrix, hadamard2, pauliX2, Matrix.of_apply, Matrix.mul_apply,
      Fintype.sum_bool, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, zero_mul, one_mul,
      zero_add, add_zero, hVA_ij, hVAH_ij, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    rw [hinv2]
    ring
  exact ⟨hunit, hherm, htl⟩

/-- LCU block-encoding circuit on `((Fin (2^k) × (Bool × Bool)) × β) × ι` for the `1/2`-rescaled
Hermitianized observable: `(Prep† ⊗ I) W_+ (I_T ⊗ V_half) W_- (Prep ⊗ I)`. -/
noncomputable def lcuCircuit {β ι : Type*} [Fintype β] [DecidableEq β]
    (f : ℝ → ℝ) (T : ℝ) (k : ℕ)
    (hf_nn : ∀ t : ℝ, 0 ≤ f t) (hT : 0 ≤ T) (hZ : 0 < riemannSumWeight f T k) :
    List (CatalyticStep β (Fin (2 ^ k) × (Bool × Bool)) ι) :=
  let t0 : Fin (2 ^ k) := ⟨0, pow_pos (by norm_num) k⟩
  let hamp := lcuAmplitudeVec_spec hf_nn hT hZ
  let hPrep := (realStatePrepUnitary_spec hamp.1 t0 (hamp.2 t0).1 (hamp.2 t0).2).1
  let Prep := realStatePrepUnitary (lcuAmplitudeVec f T k) t0
  let P_anc : Matrix ((Fin (2 ^ k) × (Bool × Bool)) × β) ((Fin (2 ^ k) × (Bool × Bool)) × β) ℂ :=
    (Prep ⊗ₖ (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ)) ⊗ₖ (1 : Matrix β β ℂ)
  let hP_anc : P_anc ∈ Matrix.unitaryGroup ((Fin (2 ^ k) × (Bool × Bool)) × β) ℂ :=
    kronecker_mem_unitaryGroup
      (kronecker_mem_unitaryGroup hPrep (Submonoid.one_mem _)) (Submonoid.one_mem _)
  let hP_ancH : P_ancᴴ ∈ Matrix.unitaryGroup ((Fin (2 ^ k) × (Bool × Bool)) × β) ℂ := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mem hP_anc
  [.ancillaGate P_anc hP_anc,
   .ctrlTimeEvol fun p ↦ -1 * timeGrid T k p.1.1] ++
    ctrlLiftCircuit (fun _ : Fin (2 ^ k) ↦ true) halfHermCircuit ++
  [.ctrlTimeEvol fun p ↦ 1 * timeGrid T k p.1.1,
   .ancillaGate P_ancᴴ hP_ancH]

/-- `lcuCircuit` uses exactly 2 calls to `V_A / V_Aᴴ`. -/
theorem circuitBlockEncodingCalls_lcuCircuit {β ι : Type*} [Fintype β] [DecidableEq β]
    {f : ℝ → ℝ} {T : ℝ} {k : ℕ}
    (hf_nn : ∀ t : ℝ, 0 ≤ f t) (hT : 0 ≤ T) (hZ : 0 < riemannSumWeight f T k) :
    circuitBlockEncodingCalls (lcuCircuit (β := β) (ι := ι) f T k hf_nn hT hZ) = 2 := by
  simp only [lcuCircuit, circuitBlockEncodingCalls_append, circuitBlockEncodingCalls_cons,
    circuitBlockEncodingCalls_nil, circuitBlockEncodingCalls_ctrlLiftCircuit,
    circuitBlockEncodingCalls_halfHermCircuit, CatalyticStep.blockEncodingCalls_ancillaGate,
    CatalyticStep.blockEncodingCalls_ctrlTimeEvol]

/-- `lcuCircuit` uses at most `2 * T` controlled Hamiltonian evolution time. -/
theorem circuitEvolutionTime_lcuCircuit_le {β ι : Type*} [Fintype β] [DecidableEq β]
    {f : ℝ → ℝ} {T : ℝ} {k : ℕ}
    (hf_nn : ∀ t : ℝ, 0 ≤ f t) (hT : 0 ≤ T) (hZ : 0 < riemannSumWeight f T k) :
    circuitEvolutionTime (lcuCircuit (β := β) (ι := ι) f T k hf_nn hT hZ) ≤ 2 * T := by
  simp only [lcuCircuit, circuitEvolutionTime_append, circuitEvolutionTime_cons,
    circuitEvolutionTime_nil, CatalyticStep.evolutionTime_ancillaGate, zero_add, add_zero]
  have hmid : circuitEvolutionTime
      (ctrlLiftCircuit (fun _ : Fin (2 ^ k) ↦ true) (halfHermCircuit (β := β) (ι := ι))) ≤ 0 :=
    (circuitEvolutionTime_ctrlLiftCircuit_le _ _).trans_eq circuitEvolutionTime_halfHermCircuit
  have hm : (CatalyticStep.ctrlTimeEvol (β := β) (α := Fin (2 ^ k) × (Bool × Bool)) (ι := ι)
      fun p ↦ -1 * timeGrid T k p.1.1).evolutionTime ≤ T :=
    CatalyticStep.evolutionTime_ctrlTimeEvol_le hT fun p ↦ by
      simpa using abs_timeGrid_le hT k p.1.1
  have hp : (CatalyticStep.ctrlTimeEvol (β := β) (α := Fin (2 ^ k) × (Bool × Bool)) (ι := ι)
      fun p ↦ 1 * timeGrid T k p.1.1).evolutionTime ≤ T :=
    CatalyticStep.evolutionTime_ctrlTimeEvol_le hT fun p ↦ by
      simpa using abs_timeGrid_le hT k p.1.1
  linarith

/-- Reassociation equivalence `((Fin (2^k) × (Bool × Bool)) × β) × ι ≃
(Fin (2^k) × ((Bool × Bool) × β)) × ι` connecting `lcuCircuit` to `lcuBlockEncoding`. -/
def lcuWireEquiv (k : ℕ) (β ι : Type*) :
    (((Fin (2 ^ k) × (Bool × Bool)) × β) × ι) ≃ ((Fin (2 ^ k) × ((Bool × Bool) × β)) × ι) :=
  (Equiv.prodAssoc (Fin (2 ^ k)) (Bool × Bool) β).prodCongr (Equiv.refl ι)

/-- `evalCircuit H V_A (lcuCircuit ...)` equals `lcuBlockEncoding H V_half f T k` conjugated by
the wire-associativity equivalence `lcuWireEquiv`. -/
theorem evalCircuit_lcuCircuit {β ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (V_A : Matrix (β × ι) (β × ι) ℂ)
    {f : ℝ → ℝ} {T : ℝ} {k : ℕ}
    (hf_nn : ∀ t : ℝ, 0 ≤ f t) (hT : 0 ≤ T) (hZ : 0 < riemannSumWeight f T k) :
    let V_half := evalCircuit H V_A halfHermCircuit
    evalCircuit H V_A (lcuCircuit f T k hf_nn hT hZ) =
      Matrix.reindex (lcuWireEquiv k β ι).symm (lcuWireEquiv k β ι).symm
        (lcuBlockEncoding H V_half f T k) := by
  intro V_half
  set e := lcuWireEquiv k β ι
  have hmul_reindex : ∀ A B : Matrix ((Fin (2 ^ k) × ((Bool × Bool) × β)) × ι)
      ((Fin (2 ^ k) × ((Bool × Bool) × β)) × ι) ℂ,
      Matrix.reindex e.symm e.symm (A * B) =
        Matrix.reindex e.symm e.symm A * Matrix.reindex e.symm e.symm B := by
    intro A B
    ext p q
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
  simp only [lcuCircuit, evalCircuit_append, evalCircuit_cons, evalCircuit_nil, Matrix.one_mul,
    evalCircuit_ctrlLiftCircuit, lcuBlockEncoding_eq, hmul_reindex, Matrix.mul_assoc]
  congr 1
  · ext p q
    rcases p with ⟨⟨⟨pt, pb2⟩, pb⟩, pi⟩; rcases q with ⟨⟨⟨qt, qb2⟩, qb⟩, qi⟩
    simp only [CatalyticStep.eval_ancillaGate, liftTimePrep_eq, Matrix.reindex_apply, e,
      lcuWireEquiv, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.submatrix_apply, Equiv.symm_symm, Equiv.prodCongr_apply, Equiv.prodAssoc_apply,
      Equiv.refl_apply, Prod.map_apply]
    by_cases h1 : pi = qi <;> by_cases h2 : pb = qb <;> by_cases h3 : pb2 = qb2 <;>
      simp [h1, h2, h3, eq_comm]
  · congr 1
    · ext p q
      rcases p with ⟨⟨⟨pt, pb2⟩, pb⟩, pi⟩; rcases q with ⟨⟨⟨qt, qb2⟩, qb⟩, qi⟩
      simp [CatalyticStep.eval_ctrlTimeEvol_apply, lcuControlledEvol_apply, Matrix.reindex_apply,
        e, lcuWireEquiv, Prod.ext_iff, and_assoc]
    · congr 1
      · ext p q
        rcases p with ⟨⟨⟨pt, pb2⟩, pb⟩, pi⟩; rcases q with ⟨⟨⟨qt, qb2⟩, qb⟩, qi⟩
        simp [blockCtrlMatrix_apply, liftBlockEncoding_apply, Matrix.reindex_apply, e,
          lcuWireEquiv, V_half]
      · congr 1
        · ext p q
          rcases p with ⟨⟨⟨pt, pb2⟩, pb⟩, pi⟩; rcases q with ⟨⟨⟨qt, qb2⟩, qb⟩, qi⟩
          simp [CatalyticStep.eval_ctrlTimeEvol_apply, lcuControlledEvol_apply,
            Matrix.reindex_apply, e, lcuWireEquiv, Prod.ext_iff, and_assoc]
        · ext p q
          rcases p with ⟨⟨⟨pt, pb2⟩, pb⟩, pi⟩; rcases q with ⟨⟨⟨qt, qb2⟩, qb⟩, qi⟩
          simp only [CatalyticStep.eval_ancillaGate, liftTimePrep_eq, Matrix.reindex_apply, e,
            lcuWireEquiv, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.submatrix_apply,
            Equiv.symm_symm, Equiv.prodCongr_apply, Equiv.prodAssoc_apply, Equiv.refl_apply,
            Prod.map_apply]
          by_cases h1 : pi = qi <;> by_cases h2 : pb = qb <;> by_cases h3 : pb2 = qb2 <;>
            simp [h1, h2, h3]

/-- Qubitization reflection operator `R = (2 |a₀⟩⟨a₀| - I) ⊗ I_ι` on `α × ι`. -/
noncomputable def qubitizationReflect {α ι : Type*} [DecidableEq α] [DecidableEq ι] (a₀ : α) :
    Matrix (α × ι) (α × ι) ℂ :=
  ((2 : ℂ) • Cslib.Quantum.pureState (Cslib.Quantum.ket a₀) - 1) ⊗ₖ (1 : Matrix ι ι ℂ)

/-- Ancilla reflection matrix `2 |a₀⟩⟨a₀| - I` is Hermitian and unitary. -/
theorem ancillaReflect_spec {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α) :
    let R₀ := (2 : ℂ) • Cslib.Quantum.pureState (Cslib.Quantum.ket a₀) - (1 : Matrix α α ℂ)
    R₀.IsHermitian ∧ R₀ ∈ Matrix.unitaryGroup α ℂ := by
  intro R₀
  have hherm : R₀.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, (isHermitian_pureState _).eq]
    simp [R₀]
  have hunit : R₀ ∈ Matrix.unitaryGroup α ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hherm.eq]
    have hsq := Cslib.Quantum.pureState_mul_self_of_norm_eq_one (Cslib.Quantum.ket a₀)
      (Cslib.Quantum.norm_ket a₀)
    simp only [R₀, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_sub,
      smul_smul, hsq, Matrix.one_mul, Matrix.mul_one]
    have h4 : ((2 : ℂ) * 2) • Cslib.Quantum.pureState (Cslib.Quantum.ket a₀) -
        (2 : ℂ) • Cslib.Quantum.pureState (Cslib.Quantum.ket a₀) -
        ((2 : ℂ) • Cslib.Quantum.pureState (Cslib.Quantum.ket a₀) - 1) = 1 := by
      norm_num
      rw [show (4 : ℂ) = 2 + 2 by norm_num, add_smul]
      abel
    exact h4
  exact ⟨hherm, hunit⟩

/-- Qubitization walk operator `W = R U` for a Hermitian unitary `U` on `α × ι`. -/
noncomputable def qubitizationWalk {α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (a₀ : α) (U : Matrix (α × ι) (α × ι) ℂ) : Matrix (α × ι) (α × ι) ℂ :=
  qubitizationReflect a₀ * U

/-- Explicit query circuit for the qubitization walk `W = R U_LCU` on
`((Fin (2^k) × (Bool × Bool)) × β) × ι`, using 2 calls to `V_A / V_Aᴴ` and `≤ 2 * T` time. -/
noncomputable def walkCircuit {β ι : Type*} [Fintype β] [DecidableEq β]
    (b₀ : β) (f : ℝ → ℝ) (T : ℝ) (k : ℕ)
    (hf_nn : ∀ t : ℝ, 0 ≤ f t) (hT : 0 ≤ T) (hZ : 0 < riemannSumWeight f T k) :
    List (CatalyticStep β (Fin (2 ^ k) × (Bool × Bool)) ι) :=
  let a₀ : (Fin (2 ^ k) × (Bool × Bool)) × β := ((⟨0, pow_pos (by norm_num) k⟩, (false, false)), b₀)
  let R₀ := (2 : ℂ) • Cslib.Quantum.pureState (Cslib.Quantum.ket a₀) - 1
  lcuCircuit f T k hf_nn hT hZ ++ [.ancillaGate R₀ (ancillaReflect_spec a₀).2]

/-- `walkCircuit` uses 2 calls to `V_A / V_Aᴴ`. -/
theorem circuitBlockEncodingCalls_walkCircuit {β ι : Type*} [Fintype β] [DecidableEq β]
    (b₀ : β) {f : ℝ → ℝ} {T : ℝ} {k : ℕ}
    (hf_nn : ∀ t : ℝ, 0 ≤ f t) (hT : 0 ≤ T) (hZ : 0 < riemannSumWeight f T k) :
    circuitBlockEncodingCalls (walkCircuit (ι := ι) b₀ f T k hf_nn hT hZ) = 2 := by
  simp [walkCircuit, circuitBlockEncodingCalls_append, circuitBlockEncodingCalls_lcuCircuit]

/-- `walkCircuit` uses at most `2 * T` controlled Hamiltonian evolution time. -/
theorem circuitEvolutionTime_walkCircuit_le {β ι : Type*} [Fintype β] [DecidableEq β]
    (b₀ : β) {f : ℝ → ℝ} {T : ℝ} {k : ℕ}
    (hf_nn : ∀ t : ℝ, 0 ≤ f t) (hT : 0 ≤ T) (hZ : 0 < riemannSumWeight f T k) :
    circuitEvolutionTime (walkCircuit (ι := ι) b₀ f T k hf_nn hT hZ) ≤ 2 * T := by
  simp only [walkCircuit, circuitEvolutionTime_append, circuitEvolutionTime_cons,
    circuitEvolutionTime_nil, CatalyticStep.evolutionTime_ancillaGate, add_zero]
  exact circuitEvolutionTime_lcuCircuit_le hf_nn hT hZ

/-- `walkCircuit` evaluates to `qubitizationWalk a₀ (evalCircuit H V_A (lcuCircuit ...))`. -/
theorem evalCircuit_walkCircuit {β ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (V_A : Matrix (β × ι) (β × ι) ℂ)
    (b₀ : β) {f : ℝ → ℝ} {T : ℝ} {k : ℕ}
    (hf_nn : ∀ t : ℝ, 0 ≤ f t) (hT : 0 ≤ T) (hZ : 0 < riemannSumWeight f T k) :
    let a₀ : (Fin (2 ^ k) × (Bool × Bool)) × β :=
      ((⟨0, pow_pos (by norm_num) k⟩, (false, false)), b₀)
    evalCircuit H V_A (walkCircuit b₀ f T k hf_nn hT hZ) =
      qubitizationWalk a₀ (evalCircuit H V_A (lcuCircuit f T k hf_nn hT hZ)) := by
  simp [walkCircuit, evalCircuit_append, qubitizationWalk, qubitizationReflect,
    CatalyticStep.eval_ancillaGate]

/-- `evalCircuit H V_A (lcuCircuit ...)` is Hermitian and unitary and preserves `topLeftBlock`
from `lcuBlockEncoding H V_half f T k`. -/
theorem evalCircuit_lcuCircuit_spec {β ι : Type*}
    [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    {H A : Matrix ι ι ℂ} {V_A : Matrix (β × ι) (β × ι) ℂ} {b₀ : β}
    {f : ℝ → ℝ} {T : ℝ} {k : ℕ}
    (hH : H.IsHermitian) (hA : A.IsHermitian) (hVA : IsBlockEncoding V_A b₀ A 0)
    (hf_nn : ∀ t : ℝ, 0 ≤ f t) (hT : 0 ≤ T) (hZ : 0 < riemannSumWeight f T k) :
    let t0 : Fin (2 ^ k) := ⟨0, pow_pos (by norm_num) k⟩
    let a₀ : (Fin (2 ^ k) × (Bool × Bool)) × β := ((t0, (false, false)), b₀)
    let U := evalCircuit H V_A (lcuCircuit f T k hf_nn hT hZ)
    U ∈ Matrix.unitaryGroup (((Fin (2 ^ k) × (Bool × Bool)) × β) × ι) ℂ ∧
      U.IsHermitian ∧
      topLeftBlock U a₀ =
        ((riemannSumWeight f T k)⁻¹ : ℂ) •
          (((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) •
            riemannSumOp H (((1 / 2 : ℝ) : ℂ) • A) f T k) := by
  intro t0 a₀ U
  have hunit : U ∈ Matrix.unitaryGroup (((Fin (2 ^ k) × (Bool × Bool)) × β) × ι) ℂ :=
    evalCircuit_mem_unitaryGroup hH hVA.unitary _
  have hhalf := halfHermCircuit_spec hH hA hVA
  have heq := evalCircuit_lcuCircuit H V_A hf_nn hT hZ
  have hherm : U.IsHermitian := by
    rw [show U = _ from heq]
    have hL := isHermitian_lcuBlockEncoding hH hhalf.2.1 f T k
    ext p q
    simp only [Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact congrFun (congrFun hL.eq _) _
  have htl : topLeftBlock U a₀ =
      ((riemannSumWeight f T k)⁻¹ : ℂ) •
        (((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) •
          riemannSumOp H (((1 / 2 : ℝ) : ℂ) • A) f T k) := by
    have htl_lcu := topLeftBlock_lcuBlockEncoding (H := H)
      (V_A := evalCircuit H V_A halfHermCircuit) (b₀ := ((false, false), b₀)) hf_nn hT hZ
    rw [hhalf.2.2] at htl_lcu
    ext i j
    have hent := congrFun (congrFun htl_lcu i) j
    simpa [U, heq, topLeftBlock_apply, a₀, t0, lcuWireEquiv, Matrix.reindex_apply] using hent
  exact ⟨hunit, hherm, htl⟩

end HalfHermitianizationAndWalk

section QubitizationApproxEigenstates

/-- Pure real scalar bounds for the qubitization perpendicular-component length `s`. -/
private theorem qubitization_s_bounds {μ p s s_id η : ℝ}
    (hμ : |μ| ≤ 1 / 2) (hη_nn : 0 ≤ η) (hη_le : η ≤ 1 / 4)
    (hp_nn : 0 ≤ p) (hs_nn : 0 ≤ s) (hpyth : p ^ 2 + s ^ 2 = 1)
    (hdiff : abs (p - |μ|) ≤ η) (hs_id_eq : s_id = Real.sqrt (1 - μ ^ 2)) :
    (1 / 2 : ℝ) ≤ s ∧ |s - s_id| ≤ (5 / 4 : ℝ) * η ∧ |s_id ^ 2 / s - s_id| ≤ (5 / 2 : ℝ) * η := by
  have hμ_sq : μ ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg μ]
  have hs_id_sq : s_id ^ 2 = 1 - μ ^ 2 := by rw [hs_id_eq]; exact Real.sq_sqrt (by linarith)
  have hs_id_ge : (1 / 2 : ℝ) ≤ s_id := by
    rw [hs_id_eq, Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hs_id_le1 : s_id ≤ 1 := by
    rw [hs_id_eq, Real.sqrt_le_one]; nlinarith [sq_nonneg μ]
  have hp_le : p ≤ 3 / 4 := by linarith [(abs_le.mp hdiff).2]
  have hs_ge : (1 / 2 : ℝ) ≤ s := by
    have : p ^ 2 ≤ 9 / 16 := by nlinarith
    nlinarith
  have hs_pos : 0 < s := by linarith
  have hs_diff : |s - s_id| ≤ (5 / 4 : ℝ) * η := by
    have hsq_eq : s ^ 2 - s_id ^ 2 = |μ| ^ 2 - p ^ 2 := by rw [hs_id_sq, sq_abs]; linarith
    have hsum_ge1 : (1 : ℝ) ≤ s + s_id := by linarith
    have hfac : |s - s_id| * (s + s_id) = |s ^ 2 - s_id ^ 2| := by
      rw [← abs_of_pos (by linarith : 0 < s + s_id), ← abs_mul]
      congr 1; ring
    have hbd : |s ^ 2 - s_id ^ 2| ≤ (5 / 4 : ℝ) * η := by
      rw [hsq_eq, abs_sub_comm]
      have hfac2 : p ^ 2 - |μ| ^ 2 = (p - |μ|) * (p + |μ|) := by ring
      rw [hfac2, abs_mul, abs_of_nonneg (add_nonneg hp_nn (abs_nonneg _))]
      calc
        abs (p - |μ|) * (p + |μ|) ≤ η * (3 / 4 + 1 / 2) :=
          mul_le_mul hdiff (by linarith) (add_nonneg hp_nn (abs_nonneg _)) hη_nn
        _ = (5 / 4 : ℝ) * η := by ring
    nlinarith [abs_nonneg (s - s_id)]
  have hdiv_diff : |s_id ^ 2 / s - s_id| ≤ (5 / 2 : ℝ) * η := by
    have heq : s_id ^ 2 / s - s_id = s_id * (s_id - s) / s := by field_simp [hs_pos.ne']
    rw [heq, abs_div, abs_mul, abs_of_pos (by linarith : 0 < s_id), abs_of_pos hs_pos, abs_sub_comm]
    have hnum : s_id * |s - s_id| ≤ 1 * ((5 / 4 : ℝ) * η) :=
      mul_le_mul hs_id_le1 hs_diff (abs_nonneg _) zero_le_one
    rw [div_le_iff₀ hs_pos]
    nlinarith
  exact ⟨hs_ge, hs_diff, hdiv_diff⟩

/-- Pure 2D-subspace approximate-eigenstate combination lemma: given orthonormal `φ₀, φ_perp`
satisfying the approximate 2×2 rotation relations for `(μ, s_id) = (cos θ, sin θ)`, the
combinations `w_± = (√2)⁻¹ (φ₀ ± i φ_perp)` are unit vectors with `φ₀ = (√2)⁻¹ (w_+ + w_-)`
and `‖W w_± - e^{± i θ} w_±‖ ≤ 8 η`. -/
private theorem qubitization_eigen_combination {γ : Type*} [Fintype γ] [DecidableEq γ]
    {W : Matrix γ γ ℂ} {φ₀ φ_perp : EuclideanSpace ℂ γ} {μ s_id θ η : ℝ}
    (hη_nn : 0 ≤ η)
    (hφ₀_norm : ‖φ₀‖ = 1) (hφ_perp_norm : ‖φ_perp‖ = 1)
    (horth_0p : inner ℂ φ₀ φ_perp = 0)
    (hcos : Real.cos θ = μ) (hsin : Real.sin θ = s_id)
    (hW_φ₀_err : ‖W.toEuclideanLin φ₀ - ((μ : ℂ) • φ₀ - (s_id : ℂ) • φ_perp)‖ ≤ (9 / 4 : ℝ) * η)
    (hW_φp_err : ‖W.toEuclideanLin φ_perp - ((s_id : ℂ) • φ₀ + (μ : ℂ) • φ_perp)‖ ≤
      (11 / 2 : ℝ) * η) :
    ∃ w_p w_m : EuclideanSpace ℂ γ,
      ‖w_p‖ = 1 ∧ ‖w_m‖ = 1 ∧
      φ₀ = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (w_p + w_m) ∧
      ‖W.toEuclideanLin w_p - Complex.exp (Complex.I * (θ : ℂ)) • w_p‖ ≤ 8 * η ∧
      ‖W.toEuclideanLin w_m - Complex.exp (-(Complex.I * (θ : ℂ))) • w_m‖ ≤ 8 * η := by
  let w_p : EuclideanSpace ℂ γ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (φ₀ + Complex.I • φ_perp)
  let w_m : EuclideanSpace ℂ γ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (φ₀ - Complex.I • φ_perp)
  have hrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrt2_inv_le1 : (Real.sqrt 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
  have hnorm_rt2inv : ‖(((Real.sqrt 2 : ℝ) : ℂ)⁻¹)‖ = (Real.sqrt 2)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hrt2_pos.le]
  have hw_p_norm : ‖w_p‖ = 1 := by
    have hsq : ‖φ₀ + Complex.I • φ_perp‖ ^ 2 = 2 := by
      rw [norm_add_sq (𝕜 := ℂ), hφ₀_norm, norm_smul, Complex.norm_I, one_mul, hφ_perp_norm,
        inner_smul_right, horth_0p, mul_zero, map_zero]
      norm_num
    have h2 : ‖w_p‖ ^ 2 = 1 := by
      rw [show w_p = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (φ₀ + Complex.I • φ_perp) from rfl, norm_smul,
        hnorm_rt2inv, mul_pow, inv_pow, Real.sq_sqrt (by norm_num), hsq]
      norm_num
    nlinarith [norm_nonneg w_p]
  have hw_m_norm : ‖w_m‖ = 1 := by
    have hsq : ‖φ₀ - Complex.I • φ_perp‖ ^ 2 = 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), hφ₀_norm, norm_smul, Complex.norm_I, one_mul, hφ_perp_norm,
        inner_smul_right, horth_0p, mul_zero, map_zero]
      norm_num
    have h2 : ‖w_m‖ ^ 2 = 1 := by
      rw [show w_m = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (φ₀ - Complex.I • φ_perp) from rfl, norm_smul,
        hnorm_rt2inv, mul_pow, inv_pow, Real.sq_sqrt (by norm_num), hsq]
      norm_num
    nlinarith [norm_nonneg w_m]
  have hdecomp : φ₀ = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (w_p + w_m) := by
    simp only [w_p, w_m, ← smul_add, smul_smul]
    have hsum : (φ₀ + Complex.I • φ_perp) + (φ₀ - Complex.I • φ_perp) = (2 : ℂ) • φ₀ := by
      rw [two_smul]; abel
    rw [hsum, smul_smul]
    have hc : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * 2 = 1 := by
      have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
        exact_mod_cast Real.mul_self_sqrt (by norm_num)
      rw [← mul_inv, hsq2]; norm_num
    rw [hc, one_smul]
  have hexp_p : Complex.exp (Complex.I * (θ : ℂ)) = (μ : ℂ) + Complex.I * (s_id : ℂ) := by
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      hcos, hsin]
    ring
  have hexp_m : Complex.exp (-(Complex.I * (θ : ℂ))) = (μ : ℂ) - Complex.I * (s_id : ℂ) := by
    have : -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg, hcos, hsin, Complex.ofReal_neg]
    ring
  have herr_p : ‖W.toEuclideanLin w_p - Complex.exp (Complex.I * (θ : ℂ)) • w_p‖ ≤ 8 * η := by
    have hrew : W.toEuclideanLin w_p - Complex.exp (Complex.I * (θ : ℂ)) • w_p =
        ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) •
          ((W.toEuclideanLin φ₀ - ((μ : ℂ) • φ₀ - (s_id : ℂ) • φ_perp)) +
            Complex.I • (W.toEuclideanLin φ_perp - ((s_id : ℂ) • φ₀ + (μ : ℂ) • φ_perp))) := by
      simp only [w_p, map_smul, hexp_p]
      rw [smul_comm ((μ : ℂ) + Complex.I * (s_id : ℂ)) (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)), ← smul_sub]
      congr 1
      simp only [map_add, map_smul, add_smul, smul_add, smul_sub, smul_smul]
      have hc : ((μ : ℂ) + Complex.I * (s_id : ℂ)) * Complex.I =
          Complex.I * (μ : ℂ) - (s_id : ℂ) := by
        ring_nf; rw [Complex.I_sq]; ring
      rw [hc, sub_smul]
      abel
    rw [hrew, norm_smul, hnorm_rt2inv]
    calc
      (Real.sqrt 2)⁻¹ *
          ‖(W.toEuclideanLin φ₀ - ((μ : ℂ) • φ₀ - (s_id : ℂ) • φ_perp)) +
            Complex.I • (W.toEuclideanLin φ_perp - ((s_id : ℂ) • φ₀ + (μ : ℂ) • φ_perp))‖
        ≤ 1 * (‖W.toEuclideanLin φ₀ - ((μ : ℂ) • φ₀ - (s_id : ℂ) • φ_perp)‖ +
            ‖Complex.I • (W.toEuclideanLin φ_perp - ((s_id : ℂ) • φ₀ + (μ : ℂ) • φ_perp))‖) :=
          mul_le_mul hrt2_inv_le1 (norm_add_le _ _) (norm_nonneg _) zero_le_one
      _ = ‖W.toEuclideanLin φ₀ - ((μ : ℂ) • φ₀ - (s_id : ℂ) • φ_perp)‖ +
            ‖W.toEuclideanLin φ_perp - ((s_id : ℂ) • φ₀ + (μ : ℂ) • φ_perp)‖ := by
          rw [one_mul, norm_smul, Complex.norm_I, one_mul]
      _ ≤ (9 / 4 : ℝ) * η + (11 / 2 : ℝ) * η := add_le_add hW_φ₀_err hW_φp_err
      _ ≤ 8 * η := by linarith
  have herr_m : ‖W.toEuclideanLin w_m - Complex.exp (-(Complex.I * (θ : ℂ))) • w_m‖ ≤ 8 * η := by
    have hrew : W.toEuclideanLin w_m - Complex.exp (-(Complex.I * (θ : ℂ))) • w_m =
        ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) •
          ((W.toEuclideanLin φ₀ - ((μ : ℂ) • φ₀ - (s_id : ℂ) • φ_perp)) -
            Complex.I • (W.toEuclideanLin φ_perp - ((s_id : ℂ) • φ₀ + (μ : ℂ) • φ_perp))) := by
      simp only [w_m, map_smul, hexp_m]
      rw [smul_comm ((μ : ℂ) - Complex.I * (s_id : ℂ)) (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)), ← smul_sub]
      congr 1
      simp only [map_sub, map_smul, sub_smul, smul_add, smul_sub, smul_smul]
      have hc : ((μ : ℂ) - Complex.I * (s_id : ℂ)) * Complex.I =
          Complex.I * (μ : ℂ) + (s_id : ℂ) := by
        ring_nf; rw [Complex.I_sq]; ring
      rw [hc, add_smul]
      abel
    rw [hrew, norm_smul, hnorm_rt2inv]
    calc
      (Real.sqrt 2)⁻¹ *
          ‖(W.toEuclideanLin φ₀ - ((μ : ℂ) • φ₀ - (s_id : ℂ) • φ_perp)) -
            Complex.I • (W.toEuclideanLin φ_perp - ((s_id : ℂ) • φ₀ + (μ : ℂ) • φ_perp))‖
        ≤ 1 * (‖W.toEuclideanLin φ₀ - ((μ : ℂ) • φ₀ - (s_id : ℂ) • φ_perp)‖ +
            ‖Complex.I • (W.toEuclideanLin φ_perp - ((s_id : ℂ) • φ₀ + (μ : ℂ) • φ_perp))‖) :=
          mul_le_mul hrt2_inv_le1 (norm_sub_le _ _) (norm_nonneg _) zero_le_one
      _ = ‖W.toEuclideanLin φ₀ - ((μ : ℂ) • φ₀ - (s_id : ℂ) • φ_perp)‖ +
            ‖W.toEuclideanLin φ_perp - ((s_id : ℂ) • φ₀ + (μ : ℂ) • φ_perp)‖ := by
          rw [one_mul, norm_smul, Complex.norm_I, one_mul]
      _ ≤ (9 / 4 : ℝ) * η + (11 / 2 : ℝ) * η := add_le_add hW_φ₀_err hW_φp_err
      _ ≤ 8 * η := by linarith
  exact ⟨w_p, w_m, hw_p_norm, hw_m_norm, hdecomp, herr_p, herr_m⟩

/-- Pure 2D-subspace error bounds for `W = R U` on `φ₀` and `φ_perp` (isolated from `P0`/Kronecker
definitions for fast elaboration). -/
private theorem qubitization_walk_subspace_err {γ : Type*} [Fintype γ] [DecidableEq γ]
    {U R W : Matrix γ γ ℂ} {φ₀ φ_perp δ : EuclideanSpace ℂ γ} {μ s s_id η : ℝ}
    (hW_eq : W = R * U) (hUU1 : U * U = 1)
    (hW_norm_le : ∀ v : EuclideanSpace ℂ γ, ‖W.toEuclideanLin v‖ ≤ ‖v‖)
    (hφ₀_norm : ‖φ₀‖ = 1) (hφ_perp_norm : ‖φ_perp‖ = 1)
    (hδ_norm : ‖δ‖ ≤ η) (hμ : |μ| ≤ 1 / 2) (hs_ge : (1 / 2 : ℝ) ≤ s)
    (hs_diff : |s - s_id| ≤ (5 / 4 : ℝ) * η) (hs_div_diff : |s_id ^ 2 / s - s_id| ≤ (5 / 2 : ℝ) * η)
    (hs_id_sq : s_id ^ 2 = 1 - μ ^ 2)
    (hR_φ₀ : R.toEuclideanLin φ₀ = φ₀) (hR_φp : R.toEuclideanLin φ_perp = -φ_perp)
    (hR_δ : R.toEuclideanLin δ = δ)
    (hU_φ₀ : U.toEuclideanLin φ₀ = (μ : ℂ) • φ₀ + (s : ℂ) • φ_perp + δ) :
    ‖W.toEuclideanLin φ₀ - ((μ : ℂ) • φ₀ - (s_id : ℂ) • φ_perp)‖ ≤ (9 / 4 : ℝ) * η ∧
    ‖W.toEuclideanLin φ_perp - ((s_id : ℂ) • φ₀ + (μ : ℂ) • φ_perp)‖ ≤ (11 / 2 : ℝ) * η := by
  have hs_pos : 0 < s := by linarith
  have hW_c : ∀ v : EuclideanSpace ℂ γ, W.toEuclideanLin v =
    R.toEuclideanLin (U.toEuclideanLin v) :=
    fun v ↦ by rw [hW_eq, toEuclideanLin_mul_apply]
  have hW_φ₀_eq : W.toEuclideanLin φ₀ = (μ : ℂ) • φ₀ - (s : ℂ) • φ_perp + δ := by
    rw [hW_c, hU_φ₀, map_add, map_add, map_smul, map_smul, hR_φ₀, hR_φp, hR_δ, smul_neg,
      ← sub_eq_add_neg]
  have hW_φ₀_err : ‖W.toEuclideanLin φ₀ - ((μ : ℂ) • φ₀ - (s_id : ℂ) • φ_perp)‖ ≤
      (9 / 4 : ℝ) * η := by
    have hdiff : W.toEuclideanLin φ₀ - ((μ : ℂ) • φ₀ - (s_id : ℂ) • φ_perp) =
        ((s_id - s : ℝ) : ℂ) • φ_perp + δ := by
      rw [hW_φ₀_eq, Complex.ofReal_sub, sub_smul]
      abel
    rw [hdiff]
    calc
      ‖((s_id - s : ℝ) : ℂ) • φ_perp + δ‖
        ≤ ‖((s_id - s : ℝ) : ℂ) • φ_perp‖ + ‖δ‖ := norm_add_le _ _
      _ = |s - s_id| + ‖δ‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, hφ_perp_norm, mul_one]
      _ ≤ (5 / 4 : ℝ) * η + η := add_le_add hs_diff hδ_norm
      _ = (9 / 4 : ℝ) * η := by ring
  have hW_φp_eq :
      W.toEuclideanLin φ_perp =
        ((s_id ^ 2 / s : ℝ) : ℂ) • φ₀ + (μ : ℂ) • φ_perp -
          ((μ / s : ℝ) : ℂ) • δ - ((s⁻¹ : ℝ) : ℂ) • W.toEuclideanLin δ := by
    have h1 : φ₀ = U.toEuclideanLin (U.toEuclideanLin φ₀) := by
      rw [← toEuclideanLin_mul_apply, hUU1, toEuclideanLin_one_apply]
    have h2 : φ₀ = ((μ ^ 2 : ℝ) : ℂ) • φ₀ + ((μ * s : ℝ) : ℂ) • φ_perp + (μ : ℂ) • δ +
        (s : ℂ) • U.toEuclideanLin φ_perp + U.toEuclideanLin δ := by
      conv_lhs => rw [h1, hU_φ₀]
      rw [map_add, map_add, map_smul, map_smul, hU_φ₀, smul_add, smul_add, smul_smul, smul_smul]
      push_cast
      rw [← sq (μ : ℂ)]
    have h3 : (s : ℂ) • U.toEuclideanLin φ_perp =
        ((s_id ^ 2 : ℝ) : ℂ) • φ₀ - ((μ * s : ℝ) : ℂ) • φ_perp -
          (μ : ℂ) • δ - U.toEuclideanLin δ := by
      rw [hs_id_sq, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
      have h4 := congrArg
        (fun v : EuclideanSpace ℂ γ ↦
          v - ((μ ^ 2 : ℝ) : ℂ) • φ₀ - ((μ * s : ℝ) : ℂ) • φ_perp - (μ : ℂ) • δ -
            U.toEuclideanLin δ) h2
      have h5 : ((μ ^ 2 : ℝ) : ℂ) • φ₀ + ((μ * s : ℝ) : ℂ) • φ_perp + (μ : ℂ) • δ +
          (s : ℂ) • U.toEuclideanLin φ_perp + U.toEuclideanLin δ - ((μ ^ 2 : ℝ) : ℂ) • φ₀ -
          ((μ * s : ℝ) : ℂ) • φ_perp - (μ : ℂ) • δ - U.toEuclideanLin δ =
          (s : ℂ) • U.toEuclideanLin φ_perp := by abel
      exact h5.symm.trans h4.symm
    have hR3 : (s : ℂ) • W.toEuclideanLin φ_perp =
        ((s_id ^ 2 : ℝ) : ℂ) • φ₀ + ((μ * s : ℝ) : ℂ) • φ_perp -
          (μ : ℂ) • δ - W.toEuclideanLin δ := by
      rw [hW_c φ_perp, hW_c δ, ← map_smul, h3, map_sub, map_sub, map_sub, map_smul, map_smul,
        map_smul, hR_φ₀, hR_φp, hR_δ, smul_neg, sub_neg_eq_add]
    have hinv_s : ((s⁻¹ : ℝ) : ℂ) * (s : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hs_pos.ne', Complex.ofReal_one]
    calc
      W.toEuclideanLin φ_perp
        = ((s⁻¹ : ℝ) : ℂ) • ((s : ℂ) • W.toEuclideanLin φ_perp) := by
            rw [smul_smul, hinv_s, one_smul]
      _ = ((s⁻¹ : ℝ) : ℂ) • (((s_id ^ 2 : ℝ) : ℂ) • φ₀ + ((μ * s : ℝ) : ℂ) • φ_perp -
            (μ : ℂ) • δ - W.toEuclideanLin δ) := by rw [hR3]
      _ = ((s_id ^ 2 / s : ℝ) : ℂ) • φ₀ + (μ : ℂ) • φ_perp -
            ((μ / s : ℝ) : ℂ) • δ - ((s⁻¹ : ℝ) : ℂ) • W.toEuclideanLin δ := by
          simp only [smul_sub, smul_add, smul_smul, ← Complex.ofReal_mul]
          have hc1 : s⁻¹ * s_id ^ 2 = s_id ^ 2 / s := by ring
          have hc2 : s⁻¹ * (μ * s) = μ := by field_simp [hs_pos.ne']
          have hc3 : s⁻¹ * μ = μ / s := by ring
          rw [hc1, hc2, hc3]
  have hW_φp_err : ‖W.toEuclideanLin φ_perp - ((s_id : ℂ) • φ₀ + (μ : ℂ) • φ_perp)‖ ≤
      (11 / 2 : ℝ) * η := by
    have hdiff : W.toEuclideanLin φ_perp - ((s_id : ℂ) • φ₀ + (μ : ℂ) • φ_perp) =
        ((s_id ^ 2 / s - s_id : ℝ) : ℂ) • φ₀ -
          ((μ / s : ℝ) : ℂ) • δ - ((s⁻¹ : ℝ) : ℂ) • W.toEuclideanLin δ := by
      rw [hW_φp_eq, Complex.ofReal_sub, sub_smul]
      abel
    rw [hdiff]
    have ht2 : |μ / s| * ‖δ‖ ≤ η := by
      rw [abs_div, abs_of_pos hs_pos]
      have hdiv : |μ| / s ≤ 1 := (div_le_one hs_pos).mpr (by linarith)
      calc
        |μ| / s * ‖δ‖ ≤ 1 * η := mul_le_mul hdiv hδ_norm (norm_nonneg _) zero_le_one
        _ = η := one_mul _
    have ht3 : s⁻¹ * ‖W.toEuclideanLin δ‖ ≤ 2 * η := by
      have hinv : s⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ hs_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      calc
        s⁻¹ * ‖W.toEuclideanLin δ‖ ≤ 2 * ‖δ‖ :=
          mul_le_mul hinv (hW_norm_le δ) (norm_nonneg _) (by norm_num)
        _ ≤ 2 * η := mul_le_mul_of_nonneg_left hδ_norm (by norm_num)
    calc
      ‖((s_id ^ 2 / s - s_id : ℝ) : ℂ) • φ₀ -
          ((μ / s : ℝ) : ℂ) • δ - ((s⁻¹ : ℝ) : ℂ) • W.toEuclideanLin δ‖
        ≤ ‖((s_id ^ 2 / s - s_id : ℝ) : ℂ) • φ₀ - ((μ / s : ℝ) : ℂ) • δ‖ +
            ‖((s⁻¹ : ℝ) : ℂ) • W.toEuclideanLin δ‖ := norm_sub_le _ _
      _ ≤ (‖((s_id ^ 2 / s - s_id : ℝ) : ℂ) • φ₀‖ + ‖((μ / s : ℝ) : ℂ) • δ‖) +
            ‖((s⁻¹ : ℝ) : ℂ) • W.toEuclideanLin δ‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ = |s_id ^ 2 / s - s_id| + |μ / s| * ‖δ‖ + s⁻¹ * ‖W.toEuclideanLin δ‖ := by
          simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, hφ₀_norm, mul_one,
            abs_of_pos (inv_pos.mpr hs_pos)]
      _ ≤ (5 / 2 : ℝ) * η + η + 2 * η := by linarith
      _ = (11 / 2 : ℝ) * η := by ring
  exact ⟨hW_φ₀_err, hW_φp_err⟩

/-- **Qubitization 2D approximate invariant-subspace theorem**:
Let `U` be a Hermitian unitary on `α × ι`, `a₀ : α`, and `ψ₀ : EuclideanSpace ℂ ι` a unit vector
such that `‖(topLeftBlock U a₀) ψ₀ - μ ψ₀‖ ≤ η` with `|μ| ≤ 1 / 2` and `0 ≤ η ≤ 1 / 4`.
Setting `θ = Real.arccos μ ∈ [π / 3, 2π / 3]`, there exist two unit vectors `w₊, w₋` on `α × ι`
such that `|a₀⟩ ⊗ |ψ₀⟩ = (1 / √2) (w₊ + w₋)` and
`‖(qubitizationWalk a₀ U) w_± - e^{± i θ} w_±‖ ≤ 8 η`. -/
theorem qubitization_walk_approx_eigenstates {α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {U : Matrix (α × ι) (α × ι) ℂ} {a₀ : α} {ψ₀ : EuclideanSpace ℂ ι} {μ η : ℝ}
    (hU_unit : U ∈ Matrix.unitaryGroup (α × ι) ℂ) (hU_herm : U.IsHermitian)
    (hψ₀ : ‖ψ₀‖ = 1) (hμ : |μ| ≤ 1 / 2) (hη_nn : 0 ≤ η) (hη_le : η ≤ 1 / 4)
    (happrox : ‖(topLeftBlock U a₀).toEuclideanLin ψ₀ - (μ : ℂ) • ψ₀‖ ≤ η) :
    let θ := Real.arccos μ
    Real.pi / 3 ≤ θ ∧ θ ≤ 2 * Real.pi / 3 ∧ Real.cos θ = μ ∧
    ∃ w_p w_m : EuclideanSpace ℂ (α × ι),
      ‖w_p‖ = 1 ∧ ‖w_m‖ = 1 ∧
      Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) ψ₀ =
        ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (w_p + w_m) ∧
      ‖(qubitizationWalk a₀ U).toEuclideanLin w_p -
          Complex.exp (Complex.I * (θ : ℂ)) • w_p‖ ≤ 8 * η ∧
      ‖(qubitizationWalk a₀ U).toEuclideanLin w_m -
          Complex.exp (-(Complex.I * (θ : ℂ))) • w_m‖ ≤ 8 * η := by
  intro θ
  have hμ_Icc : μ ∈ Set.Icc (-1 : ℝ) 1 := by
    have := abs_le.mp hμ
    exact ⟨by linarith, by linarith⟩
  have hcos : Real.cos θ = μ := Real.cos_arccos hμ_Icc.1 hμ_Icc.2
  have harccos_half : Real.arccos (1 / 2 : ℝ) = Real.pi / 3 := by
    rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have hθ_lb : Real.pi / 3 ≤ θ := by
    rw [← harccos_half]
    exact Real.arccos_le_arccos (abs_le.mp hμ).2
  have hθ_ub : θ ≤ 2 * Real.pi / 3 := by
    have h1 : Real.arccos μ ≤ Real.arccos (-(1 / 2 : ℝ)) :=
      Real.arccos_le_arccos (by linarith [(abs_le.mp hμ).1])
    rw [Real.arccos_neg, harccos_half] at h1
    linarith
  have hsin_eq : Real.sin θ = Real.sqrt (1 - μ ^ 2) := Real.sin_arccos μ
  set s_id : ℝ := Real.sqrt (1 - μ ^ 2)
  set φ₀ : EuclideanSpace ℂ (α × ι) := Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) ψ₀
  have hφ₀_norm : ‖φ₀‖ = 1 := by
    have hsq : ‖φ₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [φ₀, Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply, norm_mul]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single a₀]
      · simp only [↓reduceIte, norm_one, one_mul]
        rw [← EuclideanSpace.norm_sq_eq, hψ₀, one_pow]
      · intro a _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ a₀) h
    nlinarith [norm_nonneg φ₀]
  set P0 : Matrix (α × ι) (α × ι) ℂ :=
    Cslib.Quantum.pureState (Cslib.Quantum.ket a₀) ⊗ₖ (1 : Matrix ι ι ℂ)
  set R : Matrix (α × ι) (α × ι) ℂ := qubitizationReflect a₀
  set W : Matrix (α × ι) (α × ι) ℂ := qubitizationWalk a₀ U
  have hP0_apply : ∀ v : EuclideanSpace ℂ (α × ι),
      P0.toEuclideanLin v =
        Cslib.Quantum.prodState (Cslib.Quantum.ket a₀)
          (WithLp.toLp 2 fun i : ι ↦ v.ofLp (a₀, i)) := by
    intro v
    ext p
    simp only [P0, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
      Cslib.Quantum.pureState_apply, Cslib.Quantum.ket_apply, Matrix.one_apply,
      Cslib.Quantum.prodState_apply, WithLp.ofLp_toLp]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single a₀]
    · rw [Finset.sum_eq_single p.2]
      · by_cases h : p.1 = a₀ <;> simp [h]
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR_eq : R = (2 : ℂ) • P0 - 1 := by
    ext p q
    simp only [R, qubitizationReflect, P0, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2, Prod.ext_iff]
  have hR_apply : ∀ v : EuclideanSpace ℂ (α × ι),
      R.toEuclideanLin v = (2 : ℂ) • P0.toEuclideanLin v - v := by
    intro v
    rw [hR_eq, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      toEuclideanLin_one_apply]
  have hP0_Uφ₀ : P0.toEuclideanLin (U.toEuclideanLin φ₀) =
      Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) ((topLeftBlock U a₀).toEuclideanLin ψ₀) := by
    rw [hP0_apply]
    congr 1
    ext i
    simp only [WithLp.ofLp_toLp, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      topLeftBlock_apply, φ₀, Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single a₀]
    · simp
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hP0_φ₀ : P0.toEuclideanLin φ₀ = φ₀ := by
    rw [hP0_apply]
    ext p
    simp [φ₀, Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply]
  have hnorm_prod : ∀ w : EuclideanSpace ℂ ι,
      ‖Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) w‖ = ‖w‖ := by
    intro w
    have hsq : ‖Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) w‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply, norm_mul]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single a₀]
      · simp
      · intro a _ ha; simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    nlinarith [norm_nonneg (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) w), norm_nonneg w]
  set δ : EuclideanSpace ℂ (α × ι) := P0.toEuclideanLin (U.toEuclideanLin φ₀) - (μ : ℂ) • φ₀
  have hδ_eq : δ = Cslib.Quantum.prodState (Cslib.Quantum.ket a₀)
      ((topLeftBlock U a₀).toEuclideanLin ψ₀ - (μ : ℂ) • ψ₀) := by
    ext p
    simp [δ, hP0_Uφ₀, φ₀, Cslib.Quantum.prodState_apply, mul_sub]
  have hδ_norm : ‖δ‖ ≤ η := by
    rw [hδ_eq, hnorm_prod]
    exact happrox
  have hP0_δ : P0.toEuclideanLin δ = δ := by
    rw [hδ_eq, hP0_apply]
    ext p
    simp [Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply]
  have hR_φ₀ : R.toEuclideanLin φ₀ = φ₀ := by
    rw [hR_apply, hP0_φ₀, two_smul, add_sub_cancel_right]
  have hR_δ : R.toEuclideanLin δ = δ := by
    rw [hR_apply, hP0_δ, two_smul, add_sub_cancel_right]
  set u_perp : EuclideanSpace ℂ (α × ι) :=
    U.toEuclideanLin φ₀ - P0.toEuclideanLin (U.toEuclideanLin φ₀)
  have hP0_uperp : P0.toEuclideanLin u_perp = 0 := by
    rw [show u_perp = U.toEuclideanLin φ₀ - P0.toEuclideanLin (U.toEuclideanLin φ₀) from rfl,
      map_sub, hP0_Uφ₀, hP0_apply]
    ext p
    simp [Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply]
  have hR_uperp : R.toEuclideanLin u_perp = -u_perp := by
    rw [hR_apply, hP0_uperp, smul_zero, zero_sub]
  have hinner_prod_uperp : ∀ w : EuclideanSpace ℂ ι,
      inner ℂ (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) w) u_perp = 0 := by
    intro w
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single a₀]
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      have h0 := congrArg (fun v : EuclideanSpace ℂ (α × ι) ↦ v.ofLp (a₀, i)) hP0_uperp
      rw [hP0_apply] at h0
      simp only [Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply, ↓reduceIte, one_mul,
        PiLp.zero_apply] at h0
      simp [h0]
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hU_norm : ∀ v : EuclideanSpace ℂ (α × ι), ‖U.toEuclideanLin v‖ = ‖v‖ := by
    intro v
    have hUU : Uᴴ * U = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU_unit
    have h1 : ‖U.toEuclideanLin v‖ ≤ ‖v‖ := by
      rw [← toEuclideanCLM_apply_eq]
      calc
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U v‖
          ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U‖ * ‖v‖ :=
            (Matrix.toEuclideanCLM (𝕜 := ℂ) U).le_opNorm v
        _ = ‖U‖ * ‖v‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
        _ ≤ 1 * ‖v‖ := by gcongr; exact l2_opNorm_unitary_le_one hU_unit
        _ = ‖v‖ := one_mul _
    have h2 : ‖v‖ ≤ ‖U.toEuclideanLin v‖ := by
      have hv_eq : v = Uᴴ.toEuclideanLin (U.toEuclideanLin v) := by
        rw [← toEuclideanLin_mul_apply, hUU, toEuclideanLin_one_apply]
      conv_lhs => rw [hv_eq, ← toEuclideanCLM_apply_eq]
      have hUstar : Uᴴ ∈ Matrix.unitaryGroup (α × ι) ℂ := by
        simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mem hU_unit
      calc
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Uᴴ (U.toEuclideanLin v)‖
          ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Uᴴ‖ * ‖U.toEuclideanLin v‖ :=
            (Matrix.toEuclideanCLM (𝕜 := ℂ) Uᴴ).le_opNorm _
        _ = ‖Uᴴ‖ * ‖U.toEuclideanLin v‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
        _ ≤ 1 * ‖U.toEuclideanLin v‖ := by gcongr; exact l2_opNorm_unitary_le_one hUstar
        _ = ‖U.toEuclideanLin v‖ := one_mul _
    exact le_antisymm h1 h2
  have hW_unit : W ∈ Matrix.unitaryGroup (α × ι) ℂ := by
    have hR_unit : R ∈ Matrix.unitaryGroup (α × ι) ℂ :=
      kronecker_mem_unitaryGroup (ancillaReflect_spec a₀).2 (Submonoid.one_mem _)
    exact Submonoid.mul_mem _ hR_unit hU_unit
  have hW_norm_le : ∀ v : EuclideanSpace ℂ (α × ι), ‖W.toEuclideanLin v‖ ≤ ‖v‖ := by
    intro v
    rw [← toEuclideanCLM_apply_eq]
    calc
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) W v‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) W‖ * ‖v‖ :=
          (Matrix.toEuclideanCLM (𝕜 := ℂ) W).le_opNorm v
      _ = ‖W‖ * ‖v‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
      _ ≤ 1 * ‖v‖ := by gcongr; exact l2_opNorm_unitary_le_one hW_unit
      _ = ‖v‖ := one_mul _
  have hpyth : ‖P0.toEuclideanLin (U.toEuclideanLin φ₀)‖ ^ 2 + ‖u_perp‖ ^ 2 = 1 := by
    have hsplit : U.toEuclideanLin φ₀ = P0.toEuclideanLin (U.toEuclideanLin φ₀) + u_perp := by
      simp [u_perp]
    have horth : inner ℂ (P0.toEuclideanLin (U.toEuclideanLin φ₀)) u_perp = 0 := by
      rw [hP0_Uφ₀]; exact hinner_prod_uperp _
    have h1 := norm_add_sq (𝕜 := ℂ) (P0.toEuclideanLin (U.toEuclideanLin φ₀)) u_perp
    rw [← hsplit, hU_norm, hφ₀_norm, horth] at h1
    simp only [one_pow, map_zero, mul_zero, add_zero] at h1
    linarith
  have hP0_norm_diff : abs (‖P0.toEuclideanLin (U.toEuclideanLin φ₀)‖ - |μ|) ≤ η := by
    have hμ_norm : ‖(μ : ℂ) • φ₀‖ = |μ| := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hφ₀_norm, mul_one]
    rw [← hμ_norm]
    exact (abs_norm_sub_norm_le _ _).trans hδ_norm
  set s : ℝ := ‖u_perp‖
  obtain ⟨hs_ge, hs_diff, hs_div_diff⟩ := qubitization_s_bounds hμ hη_nn hη_le
    (norm_nonneg _) (norm_nonneg _) hpyth hP0_norm_diff rfl
  have hs_pos : 0 < s := by linarith
  set φ_perp : EuclideanSpace ℂ (α × ι) := ((s⁻¹ : ℝ) : ℂ) • u_perp
  have hφ_perp_norm : ‖φ_perp‖ = 1 := by
    rw [show φ_perp = ((s⁻¹ : ℝ) : ℂ) • u_perp from rfl, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_cancel₀ hs_pos.ne']
  have horth_0p : inner ℂ φ₀ φ_perp = 0 := by
    rw [show φ_perp = ((s⁻¹ : ℝ) : ℂ) • u_perp from rfl, inner_smul_right,
      hinner_prod_uperp, mul_zero]
  have hR_φp : R.toEuclideanLin φ_perp = -φ_perp := by
    rw [show φ_perp = ((s⁻¹ : ℝ) : ℂ) • u_perp from rfl, map_smul, hR_uperp, smul_neg]
  have hU_φ₀ : U.toEuclideanLin φ₀ = (μ : ℂ) • φ₀ + (s : ℂ) • φ_perp + δ := by
    have hs_u : (s : ℂ) • φ_perp = u_perp := by
      rw [show φ_perp = ((s⁻¹ : ℝ) : ℂ) • u_perp from rfl, smul_smul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hs_pos.ne', Complex.ofReal_one, one_smul]
    rw [hs_u]
    simp only [u_perp, δ]
    abel
  have hUU1 : U * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hU_unit
    rwa [Matrix.star_eq_conjTranspose, hU_herm.eq] at h
  have hs_id_sq : s_id ^ 2 = 1 - μ ^ 2 := Real.sq_sqrt (by nlinarith [sq_abs μ, abs_nonneg μ])
  obtain ⟨hW_φ₀_err, hW_φp_err⟩ := qubitization_walk_subspace_err (rfl : W = R * U) hUU1 hW_norm_le
    hφ₀_norm hφ_perp_norm hδ_norm hμ hs_ge hs_diff hs_div_diff hs_id_sq hR_φ₀ hR_φp hR_δ hU_φ₀
  exact ⟨hθ_lb, hθ_ub, hcos,
    qubitization_eigen_combination hη_nn hφ₀_norm hφ_perp_norm horth_0p hcos hsin_eq
      hW_φ₀_err hW_φp_err⟩

end QubitizationApproxEigenstates

end Papers.arxiv_2512_10247
