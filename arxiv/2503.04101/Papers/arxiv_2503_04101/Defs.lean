module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amolak Ratan Kalra, Pulkit Sinha,
   "Stabilizer Ranks, Barnes Wall Lattices and Magic Monotones", arXiv:2503.04101,
   https://arxiv.org/abs/2503.04101, DOI: https://doi.org/10.22331/q-2026-07-29-2179. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Stabilizer Ranks, Barnes Wall Lattices and Magic Monotones

This module defines the fundamental quantum-information, Gaussian-integer, and Barnes–Wall lattice
objects from Kalra and Sinha, *"Stabilizer Ranks, Barnes Wall Lattices and Magic Monotones"*
(`arXiv:2503.04101`), Section 2 (`sec_prelims`).

We build directly on the canonical `Cslib.Quantum` circuit and state-space carriers
(`Cslib.Quantum.Qubits`, `Cslib.Quantum.ket`, `Cslib.Quantum.Gate`, `Cslib.Quantum.place`,
`Cslib.Quantum.unitaryEquiv`) and Mathlib's `GaussianInt`.

## Main definitions

* `Papers.arxiv_2503_04101.gateS`, `gateH`, `gateHTilde`, `gateCX`, `gateCS`: the Clifford
  generators `S`, `H`, `e^{-iπ/4} H`, `CX`, and the controlled-`S` gate `CS`.
* `Papers.arxiv_2503_04101.cliffordGroup`, `bwCliffordGroup`: the `n`-qubit Clifford group and
  its Barnes–Wall-preserving phase variant.
* `Papers.arxiv_2503_04101.IsStabilizerState`, `IsStabilizerStateUpToPhase`: `n`-qubit
  stabilizer states.
* `Papers.arxiv_2503_04101.stabilizerRank`, `approxStabilizerRank`, `stabilizerFidelity`:
  exact stabilizer rank `χ`, approximate stabilizer rank `χ_δ`, and stabilizer fidelity `F`.
* `Papers.arxiv_2503_04101.ketH`, `ketHPerp`, `ketHPow`, `ketCS`: the magic states `|H⟩`,
  `|H^⊥⟩`, `|H⟩^{⊗ n}`, and `|CS⟩`.
* `Papers.arxiv_2503_04101.gaussianField`: the subfield `ℚ(i) ⊆ ℂ`.
* `Papers.arxiv_2503_04101.barnesWallLattice`, `barnesWallDual`: the `n`-qubit Barnes–Wall
  lattice `BW_n` and its scaled dual `BW_n* = (1 + i)^n BW_n`.
-/

public section

namespace Papers.arxiv_2503_04101

open Cslib.Quantum Matrix Finset
open scoped ComplexOrder

private theorem sum_fin1_bool {M : Type*} [AddCommMonoid M] (f : (Fin 1 → Bool) → M) :
    ∑ x : Fin 1 → Bool, f x = f (fun _ ↦ true) + f (fun _ ↦ false) := by
  let eqv : Bool ≃ (Fin 1 → Bool) :=
    { toFun := fun b _ ↦ b
      invFun := fun x ↦ x 0
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ funext fun i ↦ by rw [Fin.eq_zero i] }
  rw [← Fintype.sum_equiv eqv (fun b ↦ f (fun _ ↦ b)) f (fun _ ↦ rfl), Fintype.sum_bool]

/-! ### Elementary Clifford and `CS` Gates -/

/-- The single-qubit phase gate `S = diag(1, i)`. -/
noncomputable def gateS : Gate 1 :=
  ⟨Matrix.of fun y x ↦ if y 0 = x 0 then (if x 0 then Complex.I else 1) else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    rw [sum_fin1_bool]
    rw [if_congr (show (y = x) ↔ y 0 = x 0 from
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩) rfl rfl]
    cases y 0 <;> cases x 0 <;> simp⟩

@[simp]
theorem gateS_apply (y x : Fin 1 → Bool) :
    (gateS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if x 0 then Complex.I else 1) else 0 := by
  rfl

/-- The single-qubit Hadamard gate `H = (1 / √2) [[1, 1], [1, -1]]` from `Cslib.Quantum`. -/
noncomputable abbrev gateH : Gate 1 := Gate.hadamard

theorem gateH_apply (y x : Fin 1 → Bool) :
    (gateH : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      (if y 0 && x 0 then -1 else 1) * ((Real.sqrt 2)⁻¹ : ℝ) :=
  Gate.hadamard_apply y x

/-- The Barnes–Wall phase-shifted Hadamard gate
`e^{-iπ/4} H = (1 / (1 + i)) [[1, 1], [1, -1]]`. -/
noncomputable def gateHTilde : Gate 1 :=
  ⟨Matrix.of fun y x ↦ (if y 0 && x 0 then -1 else 1) * (1 + Complex.I)⁻¹, by
    have hprod : (1 + Complex.I)⁻¹ * star (1 + Complex.I)⁻¹ = (2 : ℂ)⁻¹ := by
      rw [star_inv₀, Complex.star_def, map_add, map_one, Complex.conj_I, ← mul_inv]
      have h2 : (1 + Complex.I) * (1 + -Complex.I) = (2 : ℂ) := by
        linear_combination -Complex.I_sq
      rw [h2]
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    rw [sum_fin1_bool]
    rw [if_congr (show (y = x) ↔ y 0 = x 0 from
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩) rfl rfl]
    cases y 0 <;> cases x 0 <;>
      simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, Bool.true_eq_false,
        ↓reduceIte, one_mul, neg_mul, star_neg, mul_neg, neg_neg, hprod] <;> ring⟩

@[simp]
theorem gateHTilde_apply (y x : Fin 1 → Bool) :
    (gateHTilde : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      (if y 0 && x 0 then -1 else 1) * (1 + Complex.I)⁻¹ := by
  rfl

/-- Exact scalar relation `e^{-iπ/4} / √2 = (1 + i)⁻¹`. -/
theorem cexp_neg_pi_div_four_mul_inv_sqrt_two :
    Complex.exp (-(Complex.I * (Real.pi / 4))) * ((Real.sqrt 2)⁻¹ : ℝ) = (1 + Complex.I)⁻¹ := by
  rw [show -(Complex.I * ((Real.pi : ℂ) / 4)) = (-(Real.pi / 4) : ℝ) * Complex.I by
    push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  refine eq_inv_of_mul_eq_one_left ?_
  have hhalf : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2)⁻¹ : ℝ) = (2 : ℂ)⁻¹ := by
    have hmul : (Real.sqrt 2 / 2) * (Real.sqrt 2)⁻¹ = 2⁻¹ := by
      have hsq2r : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      field_simp [hsq2r]
    rw [← Complex.ofReal_mul, hmul]
    norm_num
  have h1 : (((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((-(Real.sqrt 2 / 2) : ℝ) : ℂ) * Complex.I) *
      ((Real.sqrt 2)⁻¹ : ℝ) * (1 + Complex.I) =
      (((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2)⁻¹ : ℝ)) *
        ((1 - Complex.I) * (1 + Complex.I)) := by
    push_cast; ring
  rw [h1, hhalf]
  linear_combination -(2 : ℂ)⁻¹ * Complex.I_sq

/-- `gateHTilde` is `e^{-iπ/4}` times `gateH`. -/
theorem gateHTilde_eq_smul_gateH :
    (gateHTilde : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      Complex.exp (-(Complex.I * (Real.pi / 4))) •
        (gateH : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  ext y x
  simp only [gateHTilde_apply, Matrix.smul_apply, smul_eq_mul, gateH, Gate.hadamard_apply]
  rw [← cexp_neg_pi_div_four_mul_inv_sqrt_two]
  ring

/-- The two-qubit controlled-NOT gate `CX` from `Cslib.Quantum`. -/
noncomputable abbrev gateCX : Gate 2 := Gate.cnot

/-- The two-qubit controlled-`S` gate `CS = diag(1, 1, 1, i)`. -/
noncomputable abbrev gateCS : Gate 2 := Gate.controlled gateS

theorem gateCS_apply (y x : Fin 2 → Bool) :
    (gateCS : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y = x then (if x 0 && x 1 then Complex.I else 1) else 0 := by
  rw [Gate.controlled_apply, gateS_apply]
  have hyx : (y = x) ↔ (y 0 = x 0 ∧ y 1 = x 1) := by
    simp only [funext_iff, Fin.forall_fin_two, Fin.isValue]
  by_cases h0 : y 0 = x 0 <;> by_cases h1 : y 1 = x 1
  · have h : y = x := hyx.mpr ⟨h0, h1⟩
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp [h, hx0, hx1]
  · have h : y ≠ x := fun heq ↦ h1 (hyx.mp heq).2
    cases hx0 : x 0 <;> simp [h, h0, h1, hx0]
  · have h : y ≠ x := fun heq ↦ h0 (hyx.mp heq).1
    simp [h, h0]
  · have h : y ≠ x := fun heq ↦ h0 (hyx.mp heq).1
    simp [h, h0]

/-! ### The `n`-Qubit Clifford Group and Stabilizer States -/

/-- The standard generating set `{S_j, H_j, CX_{j,k}}` of the `n`-qubit Clifford group
(Section 2, `main.tex:286-303`). -/
def cliffordGenerators (n : ℕ) : Set (Matrix.unitaryGroup (Fin n → Bool) ℂ) :=
  {U | (∃ A : Fin 1 ↪ Fin n, U = place A gateS) ∨
       (∃ A : Fin 1 ↪ Fin n, U = place A gateH) ∨
       (∃ A : Fin 2 ↪ Fin n, U = place A gateCX)}

/-- The `n`-qubit Clifford group generated by `S`, `H`, and `CX` (`main.tex:286-303`). -/
def cliffordGroup (n : ℕ) : Subgroup (Matrix.unitaryGroup (Fin n → Bool) ℂ) :=
  Subgroup.closure (cliffordGenerators n)

/-- The Barnes–Wall phase-shifted Clifford generators `{S_j, e^{-iπ/4} H_j, CX_{j,k}}`
(`main.tex:388-405`). -/
def bwCliffordGenerators (n : ℕ) : Set (Matrix.unitaryGroup (Fin n → Bool) ℂ) :=
  {U | (∃ A : Fin 1 ↪ Fin n, U = place A gateS) ∨
       (∃ A : Fin 1 ↪ Fin n, U = place A gateHTilde) ∨
       (∃ A : Fin 2 ↪ Fin n, U = place A gateCX)}

/-- The subgroup of unitaries generated by `S`, `e^{-iπ/4} H`, and `CX` (`main.tex:388-405`). -/
def bwCliffordGroup (n : ℕ) : Subgroup (Matrix.unitaryGroup (Fin n → Bool) ℂ) :=
  Subgroup.closure (bwCliffordGenerators n)

/-- Global scalar phase unitary `ω • I` for `‖ω‖ = 1`. -/
noncomputable def phaseUnitary (n : ℕ) (ω : ℂ) (hω : ‖ω‖ = 1) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨ω • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    have hmul : ω * (starRingEnd ℂ) ω = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hω]
      norm_num
    simp [Matrix.mul_apply, Matrix.one_apply, hmul]⟩

theorem unitaryEquiv_phaseUnitary (n : ℕ) (ω : ℂ) (hω : ‖ω‖ = 1) (ψ : Qubits n) :
    unitaryEquiv (phaseUnitary n ω hω) ψ = ω • ψ := by
  ext x
  simp [phaseUnitary, Matrix.smul_mulVec]

/-- The `n`-qubit all-zero computational basis state `|0^n⟩`. -/
noncomputable def ketZero (n : ℕ) : Qubits n := ket (fun _ : Fin n ↦ false)

@[simp]
theorem norm_ketZero (n : ℕ) : ‖ketZero n‖ = 1 :=
  norm_ket _

/-- The set of `n`-qubit stabilizer states `{C |0^n⟩ : C ∈ Clifford_n}` (`main.tex:304-306`). -/
def IsStabilizerState {n : ℕ} (ψ : Qubits n) : Prop :=
  ∃ C ∈ cliffordGroup n, ψ = unitaryEquiv C (ketZero n)

/-- A vector is a stabilizer state up to a unit complex phase. -/
def IsStabilizerStateUpToPhase {n : ℕ} (ψ : Qubits n) : Prop :=
  ∃ ω : ℂ, ‖ω‖ = 1 ∧ IsStabilizerState (ω • ψ)

theorem isStabilizerState_ketZero (n : ℕ) : IsStabilizerState (ketZero n) :=
  ⟨1, (cliffordGroup n).one_mem, by simp⟩

theorem IsStabilizerState.norm_eq_one {n : ℕ} {ψ : Qubits n} (hψ : IsStabilizerState ψ) :
    ‖ψ‖ = 1 := by
  rcases hψ with ⟨C, -, rfl⟩
  rw [(unitaryEquiv C).norm_map, norm_ketZero]

theorem IsStabilizerState.upToPhase {n : ℕ} {ψ : Qubits n} (hψ : IsStabilizerState ψ) :
    IsStabilizerStateUpToPhase ψ :=
  ⟨1, by norm_num, by simpa using hψ⟩

theorem IsStabilizerStateUpToPhase.norm_eq_one {n : ℕ} {ψ : Qubits n}
    (hψ : IsStabilizerStateUpToPhase ψ) : ‖ψ‖ = 1 := by
  rcases hψ with ⟨ω, hω, hst⟩
  have h := hst.norm_eq_one
  rw [norm_smul, hω, one_mul] at h
  exact h

theorem IsStabilizerState.clifford_apply {n : ℕ} {C : Matrix.unitaryGroup (Fin n → Bool) ℂ}
    (hC : C ∈ cliffordGroup n) {ψ : Qubits n} (hψ : IsStabilizerState ψ) :
    IsStabilizerState (unitaryEquiv C ψ) := by
  rcases hψ with ⟨D, hD, rfl⟩
  exact ⟨C * D, (cliffordGroup n).mul_mem hC hD, (unitaryEquiv_mul C D _).symm⟩

theorem IsStabilizerStateUpToPhase.smul {n : ℕ} {ω : ℂ} (hω : ‖ω‖ = 1) {ψ : Qubits n}
    (hψ : IsStabilizerStateUpToPhase ψ) : IsStabilizerStateUpToPhase (ω • ψ) := by
  rcases hψ with ⟨η, hη, hst⟩
  refine ⟨η * ω⁻¹, ?_, ?_⟩
  · rw [norm_mul, norm_inv, hη, hω, inv_one, mul_one]
  · have hω0 : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω]; norm_num)
    rwa [smul_smul, mul_assoc, inv_mul_cancel₀ hω0, mul_one]

/-- Every element of `cliffordGroup n` agrees up to a unit phase with an element of
`bwCliffordGroup n` (and conversely). -/
theorem cliffordGroup_eq_bwCliffordGroup_upToPhase (n : ℕ) :
    (∀ C ∈ cliffordGroup n, ∃ (D : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ω : ℂ),
      D ∈ bwCliffordGroup n ∧ ‖ω‖ = 1 ∧
      (C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = ω • (D : Matrix _ _ ℂ)) ∧
    (∀ D ∈ bwCliffordGroup n, ∃ (C : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ω : ℂ),
      C ∈ cliffordGroup n ∧ ‖ω‖ = 1 ∧
      (D : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = ω • (C : Matrix _ _ ℂ)) := by
  have hphase_norm : ‖Complex.exp (-(Complex.I * (Real.pi / 4)))‖ = 1 := by
    rw [show -(Complex.I * ((Real.pi : ℂ) / 4)) = (-(Real.pi / 4) : ℝ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hphase_inv_norm : ‖Complex.exp (Complex.I * (Real.pi / 4))‖ = 1 := by
    rw [show Complex.I * ((Real.pi : ℂ) / 4) = ((Real.pi / 4) : ℝ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hplace_HTilde (A : Fin 1 ↪ Fin n) :
      (place A gateHTilde : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
        Complex.exp (-(Complex.I * (Real.pi / 4))) •
          (place A gateH : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    ext y x
    rw [place_apply, Matrix.smul_apply, place_apply, smul_eq_mul]
    split_ifs with h
    · rw [gateHTilde_eq_smul_gateH, Matrix.smul_apply, smul_eq_mul]
    · simp
  have hplace_H (A : Fin 1 ↪ Fin n) :
      (place A gateH : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
        Complex.exp (Complex.I * (Real.pi / 4)) •
          (place A gateHTilde : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    rw [hplace_HTilde, smul_smul, ← Complex.exp_add]
    have h0 : Complex.I * ((Real.pi : ℂ) / 4) + -(Complex.I * ((Real.pi : ℂ) / 4)) = 0 := by ring
    rw [h0, Complex.exp_zero, one_smul]
  constructor
  · intro C hC
    refine Subgroup.closure_induction (p := fun (C : Matrix.unitaryGroup (Fin n → Bool) ℂ) _ ↦
      ∃ (D : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ω : ℂ),
        D ∈ bwCliffordGroup n ∧ ‖ω‖ = 1 ∧
        (C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
          ω • (D : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))
      ?_ ?_ ?_ ?_ hC
    · intro U hU
      rcases hU with ⟨A, rfl⟩ | ⟨A, rfl⟩ | ⟨A, rfl⟩
      · exact ⟨place A gateS, 1, Subgroup.subset_closure (Or.inl ⟨A, rfl⟩), by norm_num, by simp⟩
      · exact ⟨place A gateHTilde, Complex.exp (Complex.I * (Real.pi / 4)),
          Subgroup.subset_closure (Or.inr (Or.inl ⟨A, rfl⟩)), hphase_inv_norm, hplace_H A⟩
      · exact ⟨place A gateCX, 1, Subgroup.subset_closure (Or.inr (Or.inr ⟨A, rfl⟩)),
          by norm_num, by simp⟩
    · exact ⟨1, 1, (bwCliffordGroup n).one_mem, by norm_num, by simp⟩
    · rintro U V _ _ ⟨D₁, ω₁, hD₁, hω₁, hU⟩ ⟨D₂, ω₂, hD₂, hω₂, hV⟩
      refine ⟨D₁ * D₂, ω₁ * ω₂, (bwCliffordGroup n).mul_mem hD₁ hD₂, by simp [hω₁, hω₂], ?_⟩
      change U.1 * V.1 = (ω₁ * ω₂) • (D₁.1 * D₂.1)
      rw [hU, hV, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    · rintro U _ ⟨D, ω, hD, hω, hU⟩
      refine ⟨D⁻¹, star ω, (bwCliffordGroup n).inv_mem hD, by simp [hω], ?_⟩
      change star U.1 = star ω • star D.1
      rw [hU, star_smul]
  · intro D hD
    refine Subgroup.closure_induction (p := fun (D : Matrix.unitaryGroup (Fin n → Bool) ℂ) _ ↦
      ∃ (C : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ω : ℂ),
        C ∈ cliffordGroup n ∧ ‖ω‖ = 1 ∧
        (D : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
          ω • (C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))
      ?_ ?_ ?_ ?_ hD
    · intro U hU
      rcases hU with ⟨A, rfl⟩ | ⟨A, rfl⟩ | ⟨A, rfl⟩
      · exact ⟨place A gateS, 1, Subgroup.subset_closure (Or.inl ⟨A, rfl⟩), by norm_num, by simp⟩
      · exact ⟨place A gateH, Complex.exp (-(Complex.I * (Real.pi / 4))),
          Subgroup.subset_closure (Or.inr (Or.inl ⟨A, rfl⟩)), hphase_norm, hplace_HTilde A⟩
      · exact ⟨place A gateCX, 1, Subgroup.subset_closure (Or.inr (Or.inr ⟨A, rfl⟩)),
          by norm_num, by simp⟩
    · exact ⟨1, 1, (cliffordGroup n).one_mem, by norm_num, by simp⟩
    · rintro U V _ _ ⟨C₁, ω₁, hC₁, hω₁, hU⟩ ⟨C₂, ω₂, hC₂, hω₂, hV⟩
      refine ⟨C₁ * C₂, ω₁ * ω₂, (cliffordGroup n).mul_mem hC₁ hC₂, by simp [hω₁, hω₂], ?_⟩
      change U.1 * V.1 = (ω₁ * ω₂) • (C₁.1 * C₂.1)
      rw [hU, hV, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    · rintro U _ ⟨C, ω, hC, hω, hU⟩
      refine ⟨C⁻¹, star ω, (cliffordGroup n).inv_mem hC, by simp [hω], ?_⟩
      change star U.1 = star ω • star C.1
      rw [hU, star_smul]

/-! ### Stabilizer Rank, Approximate Stabilizer Rank, and Stabilizer Fidelity -/

/-- A state `ψ` admits a stabilizer decomposition of size `k` if it is a `ℂ`-linear combination
of `k` stabilizer states. -/
def HasStabilizerDecomp {n : ℕ} (ψ : Qubits n) (k : ℕ) : Prop :=
  ∃ (s : Fin k → Qubits n) (c : Fin k → ℂ), (∀ i, IsStabilizerState (s i)) ∧ ψ = ∑ i, c i • s i

/-- The **exact stabilizer rank** `χ(|ψ⟩)` (`main.tex:267-273`): the smallest `k : ℕ` such that
`ψ` is a `ℂ`-linear combination of `k` stabilizer states. -/
noncomputable def stabilizerRank {n : ℕ} (ψ : Qubits n) : ℕ :=
  sInf {k : ℕ | HasStabilizerDecomp ψ k}

/-- The **`δ`-approximate stabilizer rank** `χ_δ(|ψ⟩)` (`main.tex:275-277`): the smallest `k : ℕ`
such that there exists a normalized pure state `σ` with `χ(σ) = k` and `‖ψ - σ‖ ≤ δ`. -/
noncomputable def approxStabilizerRank {n : ℕ} (δ : ℝ) (ψ : Qubits n) : ℕ :=
  sInf {k : ℕ | ∃ σ : Qubits n, ‖σ‖ = 1 ∧ stabilizerRank σ = k ∧ ‖ψ - σ‖ ≤ δ}

/-- Pure-state fidelity `F(|φ⟩, |ψ⟩) = |⟨φ|ψ⟩|²`. -/
noncomputable def pureFidelity {n : ℕ} (φ ψ : Qubits n) : ℝ :=
  ‖inner ℂ φ ψ‖ ^ 2

theorem pureFidelity_nonneg {n : ℕ} (φ ψ : Qubits n) : 0 ≤ pureFidelity φ ψ :=
  sq_nonneg _

theorem pureFidelity_comm {n : ℕ} (φ ψ : Qubits n) : pureFidelity φ ψ = pureFidelity ψ φ := by
  simp only [pureFidelity, ← inner_conj_symm φ ψ, RCLike.norm_conj]

/-- The **stabilizer fidelity** `F(|ψ⟩) = sup_{s ∈ S_n} |⟨s|ψ⟩|²` (`main.tex:278-284`). -/
noncomputable def stabilizerFidelity {n : ℕ} (ψ : Qubits n) : ℝ :=
  sSup ((fun s ↦ pureFidelity s ψ) '' {s : Qubits n | IsStabilizerState s})

theorem bddAbove_pureFidelity_stabilizer {n : ℕ} (ψ : Qubits n) :
    BddAbove ((fun s ↦ pureFidelity s ψ) '' {s : Qubits n | IsStabilizerState s}) := by
  refine ⟨‖ψ‖ ^ 2, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have hcs := norm_inner_le_norm (𝕜 := ℂ) s ψ
  rw [hs.norm_eq_one, one_mul] at hcs
  exact pow_le_pow_left₀ (norm_nonneg _) hcs 2

theorem pureFidelity_le_stabilizerFidelity {n : ℕ} {s : Qubits n} (hs : IsStabilizerState s)
    (ψ : Qubits n) : pureFidelity s ψ ≤ stabilizerFidelity ψ :=
  le_csSup (bddAbove_pureFidelity_stabilizer ψ) ⟨s, hs, rfl⟩

theorem stabilizerFidelity_nonneg {n : ℕ} (ψ : Qubits n) : 0 ≤ stabilizerFidelity ψ :=
  (pureFidelity_nonneg (ketZero n) ψ).trans
    (pureFidelity_le_stabilizerFidelity (isStabilizerState_ketZero n) ψ)

/-! ### Tensor Products and Magic States -/

/-- Tensor product `|ψ⟩ ⊗ |φ⟩ ∈ Qubits (n + m)` of an `n`-qubit state and an `m`-qubit state. -/
noncomputable def tensorState {n m : ℕ} (ψ : Qubits n) (φ : Qubits m) : Qubits (n + m) :=
  WithLp.toLp 2 fun x ↦
    ψ.ofLp (fun i ↦ x (Fin.castAdd m i)) * φ.ofLp (fun j ↦ x (Fin.natAdd n j))

@[simp]
theorem tensorState_apply {n m : ℕ} (ψ : Qubits n) (φ : Qubits m) (x : Fin (n + m) → Bool) :
    (tensorState ψ φ).ofLp x =
      ψ.ofLp (fun i ↦ x (Fin.castAdd m i)) * φ.ofLp (fun j ↦ x (Fin.natAdd n j)) := by
  rfl

/-- Equivalence `(Fin (n + m) → Bool) ≃ (Fin n → Bool) × (Fin m → Bool)`. -/
def splitFinEquiv (n m : ℕ) : (Fin (n + m) → Bool) ≃ (Fin n → Bool) × (Fin m → Bool) where
  toFun x := (fun i ↦ x (Fin.castAdd m i), fun j ↦ x (Fin.natAdd n j))
  invFun p := Fin.append p.1 p.2
  left_inv x := by
    funext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  right_inv p := by
    ext i
    · simp [Fin.append_left]
    · simp [Fin.append_right]

theorem inner_tensorState {n m : ℕ} (ψ₁ ψ₂ : Qubits n) (φ₁ φ₂ : Qubits m) :
    inner ℂ (tensorState ψ₁ φ₁) (tensorState ψ₂ φ₂) =
      inner ℂ ψ₁ ψ₂ * inner ℂ φ₁ φ₂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
  rw [← (splitFinEquiv n m).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have h1 : (fun i : Fin n ↦ (splitFinEquiv n m).symm (a, b) (Fin.castAdd m i)) = a := by
    funext i; simp [splitFinEquiv, Fin.append_left]
  have h2 : (fun j : Fin m ↦ (splitFinEquiv n m).symm (a, b) (Fin.natAdd n j)) = b := by
    funext j; simp [splitFinEquiv, Fin.append_right]
  simp only [tensorState_apply, h1, h2, star_mul']
  ring

theorem norm_tensorState {n m : ℕ} (ψ : Qubits n) (φ : Qubits m) :
    ‖tensorState ψ φ‖ = ‖ψ‖ * ‖φ‖ := by
  have h := inner_tensorState ψ ψ φ φ
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have hsq : ‖tensorState ψ φ‖ ^ 2 = (‖ψ‖ * ‖φ‖) ^ 2 := by
    rw [mul_pow]
    exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- `n`-fold tensor power `|ψ⟩^{⊗ n} ∈ Qubits (m * n)` of an `m`-qubit state. -/
noncomputable def tensorPower {m : ℕ} (ψ : Qubits m) (n : ℕ) : Qubits (m * n) :=
  WithLp.toLp 2 fun x ↦ ∏ j : Fin n, ψ.ofLp (fun i : Fin m ↦ x (finProdFinEquiv (i, j)))

@[simp]
theorem tensorPower_apply {m : ℕ} (ψ : Qubits m) (n : ℕ) (x : Fin (m * n) → Bool) :
    (tensorPower ψ n).ofLp x =
      ∏ j : Fin n, ψ.ofLp (fun i : Fin m ↦ x (finProdFinEquiv (i, j))) := by
  rfl

/-- `n`-fold tensor power of a single-qubit state `|ψ⟩^{⊗ n} ∈ Qubits n`. -/
noncomputable def tensorPow1 (ψ : Qubits 1) (n : ℕ) : Qubits n :=
  WithLp.toLp 2 fun x ↦ ∏ i : Fin n, ψ.ofLp (fun _ ↦ x i)

@[simp]
theorem tensorPow1_apply (ψ : Qubits 1) (n : ℕ) (x : Fin n → Bool) :
    (tensorPow1 ψ n).ofLp x = ∏ i : Fin n, ψ.ofLp (fun _ ↦ x i) := by
  rfl

theorem inner_tensorPow1 (ψ φ : Qubits 1) (n : ℕ) :
    inner ℂ (tensorPow1 ψ n) (tensorPow1 φ n) = (inner ℂ ψ φ) ^ n := by
  induction n with
  | zero =>
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, pow_zero]
    have hcard : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext x
      simp [funext_iff]
    rw [hcard, Finset.sum_singleton]
    simp only [Pi.star_apply, tensorPow1_apply, Finset.univ_eq_empty, Finset.prod_empty,
      star_one, mul_one]
  | succ n ih =>
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
      tensorPow1_apply] at ih ⊢
    let eqv : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
      (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)).symm
    rw [← eqv.symm.sum_comp, Fintype.sum_prod_type]
    have hstep (b : Bool) (y : Fin n → Bool) :
        (∏ i : Fin (n + 1), φ.ofLp (fun _ ↦ eqv.symm (b, y) i)) *
          star (∏ i : Fin (n + 1), ψ.ofLp (fun _ ↦ eqv.symm (b, y) i)) =
        (φ.ofLp (fun _ ↦ b) * star (ψ.ofLp (fun _ ↦ b))) *
          ((∏ i : Fin n, φ.ofLp (fun _ ↦ y i)) * star (∏ i : Fin n, ψ.ofLp (fun _ ↦ y i))) := by
      simp only [eqv, Equiv.symm_symm, Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero,
        Fin.cons_succ, star_mul']
      ring
    have hsum : (∑ b : Bool, ∑ y : Fin n → Bool,
        (∏ i : Fin (n + 1), φ.ofLp (fun _ ↦ eqv.symm (b, y) i)) *
          star (∏ i : Fin (n + 1), ψ.ofLp (fun _ ↦ eqv.symm (b, y) i))) =
        (∑ b : Bool, φ.ofLp (fun _ ↦ b) * star (ψ.ofLp (fun _ ↦ b))) *
          (∑ y : Fin n → Bool,
            (∏ i : Fin n, φ.ofLp (fun _ ↦ y i)) * star (∏ i : Fin n, ψ.ofLp (fun _ ↦ y i))) := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun y _ ↦ hstep b y
    rw [hsum, ih, pow_succ']
    congr 1
    rw [sum_fin1_bool, Fintype.sum_bool]

theorem norm_tensorPow1 (ψ : Qubits 1) (n : ℕ) : ‖tensorPow1 ψ n‖ = ‖ψ‖ ^ n := by
  have h := inner_tensorPow1 ψ ψ n
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have hsq : ‖tensorPow1 ψ n‖ ^ 2 = (‖ψ‖ ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm n 2, pow_mul]
    exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Inner product of `n`-fold tensor powers factors as the `n`-th power of the inner product. -/
theorem inner_tensorPower {m : ℕ} (ψ φ : Qubits m) (n : ℕ) :
    inner ℂ (tensorPower ψ n) (tensorPower φ n) = (inner ℂ ψ φ) ^ n := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, tensorPower_apply]
  let eqv' : (Fin n → Fin m → Bool) ≃ (Fin (m * n) → Bool) :=
    { toFun := fun f k ↦ f (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1
      invFun := fun x j i ↦ x (finProdFinEquiv (i, j))
      left_inv := fun f ↦ by
        funext j i
        simp only [Equiv.symm_apply_apply]
      right_inv := fun x ↦ by
        funext k
        simp only [Prod.mk.eta, Equiv.apply_symm_apply] }
  rw [← eqv'.sum_comp]
  have hterm (f : Fin n → Fin m → Bool) :
      (∏ j : Fin n, φ.ofLp (fun i ↦ eqv' f (finProdFinEquiv (i, j)))) *
        star (∏ j : Fin n, ψ.ofLp (fun i ↦ eqv' f (finProdFinEquiv (i, j)))) =
      ∏ j : Fin n, (φ.ofLp (f j) * star (ψ.ofLp (f j))) := by
    simp only [eqv', Equiv.coe_fn_mk, Equiv.symm_apply_apply]
    change (∏ j : Fin n, φ.ofLp (f j)) * (starRingEnd ℂ) (∏ j : Fin n, ψ.ofLp (f j)) = _
    rw [map_prod, ← Finset.prod_mul_distrib]
    rfl
  have hsum : (∑ f : Fin n → Fin m → Bool,
      (∏ j : Fin n, φ.ofLp (fun i ↦ eqv' f (finProdFinEquiv (i, j)))) *
        star (∏ j : Fin n, ψ.ofLp (fun i ↦ eqv' f (finProdFinEquiv (i, j))))) =
      ∑ f : Fin n → Fin m → Bool, ∏ j : Fin n, (φ.ofLp (f j) * star (ψ.ofLp (f j))) :=
    Finset.sum_congr rfl fun f _ ↦ hterm f
  rw [hsum]
  have hps := (Fintype.prod_sum (fun (_ : Fin n) (x : Fin m → Bool) ↦
    φ.ofLp x * star (ψ.ofLp x))).symm
  rw [hps, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem norm_tensorPower {m : ℕ} (ψ : Qubits m) (n : ℕ) : ‖tensorPower ψ n‖ = ‖ψ‖ ^ n := by
  have h := inner_tensorPower ψ ψ n
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have hsq : ‖tensorPower ψ n‖ ^ 2 = (‖ψ‖ ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm n 2, pow_mul]
    exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- The single-qubit magic state `|H⟩ = cos(π/8)|0⟩ + sin(π/8)|1⟩` (`main.tex:308-311`). -/
noncomputable def ketH : Qubits 1 :=
  WithLp.toLp 2 fun x ↦
    if x 0 then (Real.sin (Real.pi / 8) : ℂ) else (Real.cos (Real.pi / 8) : ℂ)

/-- The orthogonal complement `|H^⊥⟩ = sin(π/8)|0⟩ - cos(π/8)|1⟩` (`main.tex:693`). -/
noncomputable def ketHPerp : Qubits 1 :=
  WithLp.toLp 2 fun x ↦
    if x 0 then -(Real.cos (Real.pi / 8) : ℂ) else (Real.sin (Real.pi / 8) : ℂ)

@[simp]
theorem ketH_apply (x : Fin 1 → Bool) :
    ketH.ofLp x =
      if x 0 then (Real.sin (Real.pi / 8) : ℂ) else (Real.cos (Real.pi / 8) : ℂ) := by
  rfl

@[simp]
theorem ketHPerp_apply (x : Fin 1 → Bool) :
    ketHPerp.ofLp x =
      if x 0 then -(Real.cos (Real.pi / 8) : ℂ) else (Real.sin (Real.pi / 8) : ℂ) := by
  rfl

theorem norm_ketH : ‖ketH‖ = 1 := by
  have hsq : ‖ketH‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, sum_fin1_bool]
    simp only [ketH_apply, Bool.false_eq_true, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
    linarith [Real.sin_sq_add_cos_sq (Real.pi / 8)]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)

theorem norm_ketHPerp : ‖ketHPerp‖ = 1 := by
  have hsq : ‖ketHPerp‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, sum_fin1_bool]
    simp only [ketHPerp_apply, Bool.false_eq_true, ↓reduceIte, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    linarith [Real.sin_sq_add_cos_sq (Real.pi / 8)]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)

theorem inner_ketH_ketHPerp : inner ℂ ketH ketHPerp = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, sum_fin1_bool]
  simp only [Pi.star_apply, ketH_apply, ketHPerp_apply, Bool.false_eq_true, ↓reduceIte,
    Complex.star_def, Complex.conj_ofReal]
  ring

private theorem cos_add_sin_pi_div_eight_eq :
    Real.cos (Real.pi / 8) + Real.sin (Real.pi / 8) = Real.sqrt 2 * Real.cos (Real.pi / 8) := by
  have hpi : 0 ≤ Real.pi / 8 := by positivity
  have hle : Real.pi / 8 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hc : 0 ≤ Real.cos (Real.pi / 8) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hle⟩
  have hs : 0 ≤ Real.sin (Real.pi / 8) := Real.sin_nonneg_of_mem_Icc ⟨hpi, by linarith⟩
  have hsq : (Real.cos (Real.pi / 8) + Real.sin (Real.pi / 8)) ^ 2 =
      (Real.sqrt 2 * Real.cos (Real.pi / 8)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
    have hsin : Real.sin (2 * (Real.pi / 8)) = Real.sqrt 2 / 2 := by
      rw [h2, Real.sin_pi_div_four]
    have hcos : Real.cos (2 * (Real.pi / 8)) = Real.sqrt 2 / 2 := by
      rw [h2, Real.cos_pi_div_four]
    have h1 := Real.sin_two_mul (Real.pi / 8)
    have h3 := Real.cos_two_mul (Real.pi / 8)
    have h4 := Real.sin_sq_add_cos_sq (Real.pi / 8)
    nlinarith
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq

private theorem cos_sub_sin_pi_div_eight_eq :
    Real.cos (Real.pi / 8) - Real.sin (Real.pi / 8) = Real.sqrt 2 * Real.sin (Real.pi / 8) := by
  have hpi : 0 ≤ Real.pi / 8 := by positivity
  have hcs : Real.sin (Real.pi / 8) ≤ Real.cos (Real.pi / 8) := by
    have h1 : Real.cos (Real.pi / 8) = Real.sin (Real.pi / 2 - Real.pi / 8) :=
      (Real.sin_pi_div_two_sub _).symm
    rw [h1]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hs : 0 ≤ Real.sin (Real.pi / 8) :=
    Real.sin_nonneg_of_mem_Icc ⟨hpi, by linarith [Real.pi_pos]⟩
  have hsq : (Real.cos (Real.pi / 8) - Real.sin (Real.pi / 8)) ^ 2 =
      (Real.sqrt 2 * Real.sin (Real.pi / 8)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
    have hsin : Real.sin (2 * (Real.pi / 8)) = Real.sqrt 2 / 2 := by
      rw [h2, Real.sin_pi_div_four]
    have hcos : Real.cos (2 * (Real.pi / 8)) = Real.sqrt 2 / 2 := by
      rw [h2, Real.cos_pi_div_four]
    have h1 := Real.sin_two_mul (Real.pi / 8)
    have h3 := Real.cos_two_mul' (Real.pi / 8)
    have h4 := Real.sin_sq_add_cos_sq (Real.pi / 8)
    nlinarith
  exact (sq_eq_sq₀ (by linarith) (by positivity)).mp hsq

/-- `H |H⟩ = |H⟩` (`main.tex:311, 693`). -/
theorem gateH_ketH : unitaryEquiv gateH ketH = ketH := by
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct, sum_fin1_bool]
  have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  cases hy : y 0
  · simp only [gateH, Gate.hadamard_apply, hy, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, one_mul, ketH_apply]
    have hcs : ((Real.cos (Real.pi / 8) : ℂ) + (Real.sin (Real.pi / 8) : ℂ)) =
        (Real.sqrt 2 : ℂ) * (Real.cos (Real.pi / 8) : ℂ) := by
      exact_mod_cast cos_add_sin_pi_div_eight_eq
    rw [Complex.ofReal_inv]
    field_simp [hsq2]
    linear_combination hcs
  · simp only [gateH, Gate.hadamard_apply, hy, Bool.true_and, Bool.false_eq_true,
      ↓reduceIte, one_mul, ketH_apply]
    have hcs : ((Real.cos (Real.pi / 8) : ℂ) - (Real.sin (Real.pi / 8) : ℂ)) =
        (Real.sqrt 2 : ℂ) * (Real.sin (Real.pi / 8) : ℂ) := by
      exact_mod_cast cos_sub_sin_pi_div_eight_eq
    rw [Complex.ofReal_inv]
    field_simp [hsq2]
    linear_combination hcs

/-- `H |H^⊥⟩ = -|H^⊥⟩` (`main.tex:693`). -/
theorem gateH_ketHPerp : unitaryEquiv gateH ketHPerp = -ketHPerp := by
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct, sum_fin1_bool]
  have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  cases hy : y 0
  · simp only [gateH, Gate.hadamard_apply, hy, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, one_mul, ketHPerp_apply, PiLp.neg_apply]
    have hcs : ((Real.cos (Real.pi / 8) : ℂ) - (Real.sin (Real.pi / 8) : ℂ)) =
        (Real.sqrt 2 : ℂ) * (Real.sin (Real.pi / 8) : ℂ) := by
      exact_mod_cast cos_sub_sin_pi_div_eight_eq
    rw [Complex.ofReal_inv]
    field_simp [hsq2]
    linear_combination -hcs
  · simp only [gateH, Gate.hadamard_apply, hy, Bool.true_and, Bool.false_eq_true,
      ↓reduceIte, one_mul, ketHPerp_apply, PiLp.neg_apply, neg_neg]
    have hcs : ((Real.cos (Real.pi / 8) : ℂ) + (Real.sin (Real.pi / 8) : ℂ)) =
        (Real.sqrt 2 : ℂ) * (Real.cos (Real.pi / 8) : ℂ) := by
      exact_mod_cast cos_add_sin_pi_div_eight_eq
    rw [Complex.ofReal_inv]
    field_simp [hsq2]
    linear_combination hcs

/-- The `n`-qubit magic state `|H⟩^{⊗ n}` (`main.tex:162, 308`). -/
noncomputable def ketHPow (n : ℕ) : Qubits n := tensorPow1 ketH n

@[simp]
theorem norm_ketHPow (n : ℕ) : ‖ketHPow n‖ = 1 := by
  rw [ketHPow, norm_tensorPow1, norm_ketH, one_pow]

/-- The two-qubit magic state `|CS⟩ = (1/2)(|00⟩ + |01⟩ + |10⟩ + i|11⟩)` (`main.tex:224, 665`). -/
noncomputable def ketCS : Qubits 2 :=
  WithLp.toLp 2 fun x ↦ (2 : ℂ)⁻¹ * if x 0 && x 1 then Complex.I else 1

@[simp]
theorem ketCS_apply (x : Fin 2 → Bool) :
    ketCS.ofLp x = (2 : ℂ)⁻¹ * if x 0 && x 1 then Complex.I else 1 := by
  rfl

theorem norm_ketCS : ‖ketCS‖ = 1 := by
  have hsq : ‖ketCS‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    let eqv : Bool × Bool ≃ (Fin 2 → Bool) :=
      { toFun := fun p i ↦ if i = 0 then p.1 else p.2
        invFun := fun x ↦ (x 0, x 1)
        left_inv := fun p ↦ by ext <;> rfl
        right_inv := fun x ↦ by funext i; fin_cases i <;> rfl }
    rw [← Fintype.sum_equiv eqv (fun p ↦ ‖ketCS.ofLp (eqv p)‖ ^ 2) _ (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, eqv, Equiv.coe_fn_mk, ketCS_apply, Fin.isValue, ↓reduceIte,
      Fin.one_eq_zero_iff]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)

/-! ### Arithmetic for `ℤ[i]` and `ℚ(i)` (Section 2.1, `main.tex:317-355`) -/

/-- The quadratic field `ℚ(i) = {a + bi : a, b ∈ ℚ}` as a subfield of `ℂ` (`main.tex:320`). -/
def gaussianField : Subfield ℂ where
  carrier := {z : ℂ | ∃ a b : ℚ, z = (a : ℂ) + (b : ℂ) * Complex.I}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨-a, -b, by push_cast; ring⟩
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    refine ⟨a₁ * a₂ - b₁ * b₂, a₁ * b₂ + b₁ * a₂, ?_⟩
    push_cast
    linear_combination (b₁ : ℂ) * (b₂ : ℂ) * Complex.I_sq
  inv_mem' := by
    rintro z ⟨a, b, rfl⟩
    by_cases h : (a : ℂ) + (b : ℂ) * Complex.I = 0
    · rw [h, _root_.inv_zero]
      exact ⟨0, 0, by simp⟩
    · have hab : a ^ 2 + b ^ 2 ≠ 0 := by
        intro h0
        have hre : a = 0 := by
          have := (add_eq_zero_iff_of_nonneg (sq_nonneg a) (sq_nonneg b)).mp h0
          exact sq_eq_zero_iff.mp this.1
        have him : b = 0 := by
          have := (add_eq_zero_iff_of_nonneg (sq_nonneg a) (sq_nonneg b)).mp h0
          exact sq_eq_zero_iff.mp this.2
        apply h
        simp [hre, him]
      refine ⟨a / (a ^ 2 + b ^ 2), -b / (a ^ 2 + b ^ 2), ?_⟩
      have habC : ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hab
      symm
      refine eq_inv_of_mul_eq_one_left ?_
      push_cast
      field_simp [habC]
      linear_combination -(b : ℂ) ^ 2 * Complex.I_sq

theorem gaussianInt_mem_gaussianField (z : GaussianInt) : (z : ℂ) ∈ gaussianField :=
  ⟨z.re, z.im, by rw [GaussianInt.toComplex_def]; push_cast; rfl⟩

theorem mem_gaussianField_iff_div_gaussianInt (w : ℂ) :
    w ∈ gaussianField ↔ ∃ p q : GaussianInt, q ≠ 0 ∧ w = (p : ℂ) / (q : ℂ) := by
  constructor
  · rintro ⟨a, b, rfl⟩
    let d : ℤ := (a.den : ℤ) * (b.den : ℤ)
    have hd : d ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr a.den_nz) (Nat.cast_ne_zero.mpr b.den_nz)
    let p : GaussianInt := ⟨a.num * (b.den : ℤ), b.num * (a.den : ℤ)⟩
    let q : GaussianInt := ⟨d, 0⟩
    refine ⟨p, q, ?_, ?_⟩
    · intro hq
      exact hd (congrArg Zsqrtd.re hq)
    · have ha : (a : ℂ) = (a.num : ℂ) / (a.den : ℂ) := by exact_mod_cast a.num_div_den.symm
      have hb : (b : ℂ) = (b.num : ℂ) / (b.den : ℂ) := by exact_mod_cast b.num_div_den.symm
      have ha_d : (a.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
      have hb_d : (b.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
      rw [ha, hb, GaussianInt.toComplex_def', GaussianInt.toComplex_def']
      simp only [d, Int.cast_mul, Int.cast_natCast, Int.cast_zero, zero_mul, add_zero]
      field_simp [ha_d, hb_d]
  · rintro ⟨p, q, -, rfl⟩
    exact div_mem (gaussianInt_mem_gaussianField p) (gaussianInt_mem_gaussianField q)

/-- Units of `ℤ[i]` are precisely `{±1, ±i}` (`main.tex:332`). -/
theorem isUnit_gaussianInt_iff_norm_eq_one (z : GaussianInt) : IsUnit z ↔ z.norm = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have hmul : (u : GaussianInt).norm * ((u⁻¹ : GaussianIntˣ) : GaussianInt).norm = 1 := by
      rw [← Zsqrtd.norm_mul, Units.mul_inv, Zsqrtd.norm_one]
    exact Int.eq_one_of_mul_eq_one_right (GaussianInt.norm_nonneg _) hmul
  · intro hn
    refine isUnit_iff_exists_inv.mpr ⟨star z, ?_⟩
    have hmul : z * star z = ((z.norm : ℤ) : GaussianInt) := by
      ext
      · simp [Zsqrtd.norm]
      · simp [Zsqrtd.norm]; ring
    rw [hmul, hn]
    rfl

/-- Fact (`main.tex:347-349`): Euclid's lemma in `ℤ[i]`. -/
theorem gaussianInt_irreducible_dvd_mul {p a b : GaussianInt} (hp : Irreducible p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b :=
  (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp).dvd_or_dvd h

/-- Fact (`main.tex:351-352`): Unique factorization in `ℤ[i]`. -/
theorem gaussianInt_uniqueFactorization : UniqueFactorizationMonoid GaussianInt :=
  inferInstance

/-- Fact (`main.tex:353-355`): Bézout's identity and norm minimality for `gcd` in `ℤ[i]`. -/
theorem gaussianInt_bezout (a b : GaussianInt) :
    EuclideanDomain.gcd a b = a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b ∧
    ∀ p q : GaussianInt, a * p + b * q ≠ 0 →
      (EuclideanDomain.gcd a b).norm ≤ (a * p + b * q).norm := by
  refine ⟨EuclideanDomain.gcd_eq_gcd_ab a b, fun p q hne ↦ ?_⟩
  have hdvd : EuclideanDomain.gcd a b ∣ a * p + b * q :=
    dvd_add (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left a b) p)
      (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_right a b) q)
  rcases hdvd with ⟨c, hc⟩
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hc
    exact hne hc
  have h1 : 1 ≤ c.norm := by
    have := (GaussianInt.norm_pos).mpr hc0
    omega
  rw [hc, Zsqrtd.norm_mul]
  have hgn : 0 ≤ (EuclideanDomain.gcd a b).norm := GaussianInt.norm_nonneg _
  nlinarith

/-! ### The `n`-Qubit Barnes–Wall Lattice `BW_n` (Section 2.2, `main.tex:368-386`) -/

/-- The single-qubit Barnes–Wall generators `|0̃⟩ = |0⟩` (`false`) and
`|+̃⟩ = (1 + i)⁻¹ (|0⟩ + |1⟩)` (`true`) (`main.tex:368`). -/
noncomputable def ketTildeBit (b : Bool) : Qubits 1 :=
  if b then (1 + Complex.I)⁻¹ • (ket (fun _ : Fin 1 ↦ false) + ket (fun _ : Fin 1 ↦ true))
  else ket (fun _ : Fin 1 ↦ false)

@[simp]
theorem ketTildeBit_false_apply (y : Fin 1 → Bool) :
    (ketTildeBit false).ofLp y = if y 0 then 0 else 1 := by
  simp only [ketTildeBit, Bool.false_eq_true, ↓reduceIte, ket_apply]
  cases hy : y 0
  · have : y = fun _ ↦ false := funext fun i ↦ by rw [Fin.eq_zero i, hy]
    simp [this]
  · have : y ≠ fun _ ↦ false := fun h ↦ by have := congrFun h 0; simp [hy] at this
    simp [this]

@[simp]
theorem ketTildeBit_true_apply (y : Fin 1 → Bool) :
    (ketTildeBit true).ofLp y = (1 + Complex.I)⁻¹ := by
  simp only [ketTildeBit, ↓reduceIte, PiLp.smul_apply, PiLp.add_apply, ket_apply, smul_eq_mul]
  cases hy : y 0
  · have h0 : y = fun _ ↦ false := funext fun i ↦ by rw [Fin.eq_zero i, hy]
    have hft : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := fun h ↦ by
      have := congrFun h 0; simp at this
    simp [h0, hft]
  · have h1 : y = fun _ ↦ true := funext fun i ↦ by rw [Fin.eq_zero i, hy]
    have htf : (fun _ : Fin 1 ↦ true) ≠ (fun _ : Fin 1 ↦ false) := fun h ↦ by
      have := congrFun h 0; simp at this
    simp [h1, htf]

/-- The `n`-qubit Barnes–Wall generating basis `|x̃⟩ = ⨂_{j=1}^n |x̃_j⟩` (`main.tex:368`). -/
noncomputable def ketTilde (n : ℕ) (x : Fin n → Bool) : Qubits n :=
  WithLp.toLp 2 fun y ↦ ∏ i : Fin n, (ketTildeBit (x i)).ofLp (fun _ ↦ y i)

@[simp]
theorem ketTilde_apply (n : ℕ) (x y : Fin n → Bool) :
    (ketTilde n x).ofLp y = ∏ i : Fin n, (ketTildeBit (x i)).ofLp (fun _ ↦ y i) := by
  rfl

/-- The `n`-qubit **Barnes–Wall lattice** `BW_n`, generated over `ℤ[i]` by `{|x̃⟩ : x ∈ {0,1}^n}`
(`main.tex:371-377`), realized as a `ℤ`-submodule of `Qubits n`. -/
noncomputable def barnesWallLattice (n : ℕ) : Submodule ℤ (Qubits n) :=
  Submodule.span ℤ (Set.range (ketTilde n) ∪ Set.range (fun x ↦ Complex.I • ketTilde n x))

theorem ketTilde_mem_barnesWallLattice (n : ℕ) (x : Fin n → Bool) :
    ketTilde n x ∈ barnesWallLattice n :=
  Submodule.subset_span (Or.inl ⟨x, rfl⟩)

theorem I_smul_ketTilde_mem_barnesWallLattice (n : ℕ) (x : Fin n → Bool) :
    Complex.I • ketTilde n x ∈ barnesWallLattice n :=
  Submodule.subset_span (Or.inr ⟨x, rfl⟩)

/-- `BW_n` is closed under multiplication by `i`, hence by all Gaussian integers `ℤ[i]`. -/
theorem I_smul_mem_barnesWallLattice {n : ℕ} {v : Qubits n} (hv : v ∈ barnesWallLattice n) :
    Complex.I • v ∈ barnesWallLattice n := by
  induction hv using Submodule.span_induction with
  | mem w hw =>
    rcases hw with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact I_smul_ketTilde_mem_barnesWallLattice n x
    · rw [smul_smul, Complex.I_mul_I, neg_one_smul]
      exact (barnesWallLattice n).neg_mem (ketTilde_mem_barnesWallLattice n x)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [smul_add]
    exact (barnesWallLattice n).add_mem hx hy
  | smul a x _ hx =>
    rw [smul_comm]
    exact (barnesWallLattice n).smul_mem a hx

theorem gaussianInt_smul_mem_barnesWallLattice {n : ℕ} (c : GaussianInt) {v : Qubits n}
    (hv : v ∈ barnesWallLattice n) : (c : ℂ) • v ∈ barnesWallLattice n := by
  rw [GaussianInt.toComplex_def, add_smul, mul_comm (c.im : ℂ) Complex.I, mul_smul]
  have hre : (c.re : ℂ) • v = c.re • v := by
    ext y; simp [zsmul_eq_mul]
  have him : (c.im : ℂ) • v = c.im • v := by
    ext y; simp [zsmul_eq_mul]
  rw [hre, him]
  exact (barnesWallLattice n).add_mem ((barnesWallLattice n).smul_mem c.re hv)
    (I_smul_mem_barnesWallLattice ((barnesWallLattice n).smul_mem c.im hv))

/-- Characterization of `BW_n` as all `ℤ[i]`-linear combinations of `{|x̃⟩}`
(`main.tex:373-376`). -/
theorem mem_barnesWallLattice_iff {n : ℕ} (v : Qubits n) :
    v ∈ barnesWallLattice n ↔
      ∃ a : (Fin n → Bool) → GaussianInt, v = ∑ x, (a x : ℂ) • ketTilde n x := by
  constructor
  · intro hv
    induction hv using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · refine ⟨fun y ↦ if y = x then 1 else 0, ?_⟩
        simp [Finset.sum_ite_eq']
      · refine ⟨fun y ↦ if y = x then ⟨0, 1⟩ else 0, ?_⟩
        rw [Finset.sum_eq_single x (fun y _ hy ↦ by simp [hy]) (by simp)]
        simp [GaussianInt.toComplex_def']
    | zero => exact ⟨fun _ ↦ 0, by simp⟩
    | add u w _ _ hu hw =>
      rcases hu with ⟨a, rfl⟩
      rcases hw with ⟨b, rfl⟩
      refine ⟨fun x ↦ a x + b x, ?_⟩
      simp only [GaussianInt.toComplex_add, add_smul, Finset.sum_add_distrib]
    | smul k u _ hu =>
      rcases hu with ⟨a, rfl⟩
      refine ⟨fun x ↦ (k : GaussianInt) * a x, ?_⟩
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [GaussianInt.toComplex_mul, mul_smul]
      ext y
      simp [zsmul_eq_mul]
  · rintro ⟨a, rfl⟩
    exact (barnesWallLattice n).sum_mem fun x _ ↦
      gaussianInt_smul_mem_barnesWallLattice (a x) (ketTilde_mem_barnesWallLattice n x)

/-- The dual Barnes–Wall lattice `BW_n* = (1 + i)^n BW_n` (`main.tex:381`). -/
noncomputable def barnesWallDual (n : ℕ) : Submodule ℤ (Qubits n) :=
  (barnesWallLattice n).map
    (((1 + Complex.I) ^ n • (LinearMap.id : Qubits n →ₗ[ℂ] Qubits n)).restrictScalars ℤ)

theorem mem_barnesWallDual_iff {n : ℕ} (w : Qubits n) :
    w ∈ barnesWallDual n ↔ ∃ v ∈ barnesWallLattice n, w = (1 + Complex.I) ^ n • v := by
  simp [barnesWallDual, eq_comm]

theorem ketTilde_dual_mem_barnesWallDual (n : ℕ) (x : Fin n → Bool) :
    (1 + Complex.I) ^ n • ketTilde n x ∈ barnesWallDual n :=
  (mem_barnesWallDual_iff _).mpr ⟨ketTilde n x, ketTilde_mem_barnesWallLattice n x, rfl⟩

/-! ### Semantic API Lemmas for Downstream Modules -/

theorem mem_cliffordGenerators_iff {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    U ∈ cliffordGenerators n ↔
      (∃ A : Fin 1 ↪ Fin n, U = place A gateS) ∨
      (∃ A : Fin 1 ↪ Fin n, U = place A gateH) ∨
      (∃ A : Fin 2 ↪ Fin n, U = place A gateCX) := by
  rfl

theorem mem_bwCliffordGenerators_iff {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    U ∈ bwCliffordGenerators n ↔
      (∃ A : Fin 1 ↪ Fin n, U = place A gateS) ∨
      (∃ A : Fin 1 ↪ Fin n, U = place A gateHTilde) ∨
      (∃ A : Fin 2 ↪ Fin n, U = place A gateCX) := by
  rfl

theorem cliffordGroup_eq_closure (n : ℕ) :
    cliffordGroup n = Subgroup.closure (cliffordGenerators n) := by
  rfl

theorem bwCliffordGroup_eq_closure (n : ℕ) :
    bwCliffordGroup n = Subgroup.closure (bwCliffordGenerators n) := by
  rfl

theorem place_gateS_mem_cliffordGroup {n : ℕ} (A : Fin 1 ↪ Fin n) :
    place A gateS ∈ cliffordGroup n :=
  Subgroup.subset_closure (Or.inl ⟨A, rfl⟩)

theorem place_gateH_mem_cliffordGroup {n : ℕ} (A : Fin 1 ↪ Fin n) :
    place A gateH ∈ cliffordGroup n :=
  Subgroup.subset_closure (Or.inr (Or.inl ⟨A, rfl⟩))

theorem place_gateCX_mem_cliffordGroup {n : ℕ} (A : Fin 2 ↪ Fin n) :
    place A gateCX ∈ cliffordGroup n :=
  Subgroup.subset_closure (Or.inr (Or.inr ⟨A, rfl⟩))

theorem place_gateS_mem_bwCliffordGroup {n : ℕ} (A : Fin 1 ↪ Fin n) :
    place A gateS ∈ bwCliffordGroup n :=
  Subgroup.subset_closure (Or.inl ⟨A, rfl⟩)

theorem place_gateHTilde_mem_bwCliffordGroup {n : ℕ} (A : Fin 1 ↪ Fin n) :
    place A gateHTilde ∈ bwCliffordGroup n :=
  Subgroup.subset_closure (Or.inr (Or.inl ⟨A, rfl⟩))

theorem place_gateCX_mem_bwCliffordGroup {n : ℕ} (A : Fin 2 ↪ Fin n) :
    place A gateCX ∈ bwCliffordGroup n :=
  Subgroup.subset_closure (Or.inr (Or.inr ⟨A, rfl⟩))

theorem ketZero_eq_ket (n : ℕ) : ketZero n = ket (fun _ : Fin n ↦ false) := by
  rfl

theorem isStabilizerState_iff {n : ℕ} (ψ : Qubits n) :
    IsStabilizerState ψ ↔ ∃ C ∈ cliffordGroup n, ψ = unitaryEquiv C (ketZero n) := by
  rfl

theorem isStabilizerStateUpToPhase_iff {n : ℕ} (ψ : Qubits n) :
    IsStabilizerStateUpToPhase ψ ↔ ∃ ω : ℂ, ‖ω‖ = 1 ∧ IsStabilizerState (ω • ψ) := by
  rfl

theorem hasStabilizerDecomp_iff {n : ℕ} (ψ : Qubits n) (k : ℕ) :
    HasStabilizerDecomp ψ k ↔
      ∃ (s : Fin k → Qubits n) (c : Fin k → ℂ),
        (∀ i, IsStabilizerState (s i)) ∧ ψ = ∑ i, c i • s i := by
  rfl

theorem stabilizerRank_le_of_hasStabilizerDecomp {n : ℕ} {ψ : Qubits n} {k : ℕ}
    (h : HasStabilizerDecomp ψ k) : stabilizerRank ψ ≤ k :=
  Nat.sInf_le h

theorem hasStabilizerDecomp_stabilizerRank_of_nonempty {n : ℕ} {ψ : Qubits n}
    (h : ∃ k, HasStabilizerDecomp ψ k) : HasStabilizerDecomp ψ (stabilizerRank ψ) :=
  Nat.sInf_mem (s := {k : ℕ | HasStabilizerDecomp ψ k}) h

theorem approxStabilizerRank_le_of_witness {n : ℕ} {δ : ℝ} {ψ σ : Qubits n}
    (hσ : ‖σ‖ = 1) (hdist : ‖ψ - σ‖ ≤ δ) :
    approxStabilizerRank δ ψ ≤ stabilizerRank σ :=
  Nat.sInf_le (s := {k : ℕ | ∃ τ : Qubits n, ‖τ‖ = 1 ∧ stabilizerRank τ = k ∧ ‖ψ - τ‖ ≤ δ})
    ⟨σ, hσ, rfl, hdist⟩

theorem exists_witness_of_approxStabilizerRank {n : ℕ} {δ : ℝ} {ψ : Qubits n}
    (hδ : 0 ≤ δ) (hψ : ‖ψ‖ = 1) :
    ∃ σ : Qubits n, ‖σ‖ = 1 ∧ stabilizerRank σ = approxStabilizerRank δ ψ ∧ ‖ψ - σ‖ ≤ δ :=
  Nat.sInf_mem (s := {k : ℕ | ∃ τ : Qubits n, ‖τ‖ = 1 ∧ stabilizerRank τ = k ∧ ‖ψ - τ‖ ≤ δ})
    ⟨stabilizerRank ψ, ψ, hψ, rfl, by simpa using hδ⟩

theorem pureFidelity_eq {n : ℕ} (φ ψ : Qubits n) :
    pureFidelity φ ψ = ‖inner ℂ φ ψ‖ ^ 2 := by
  rfl

theorem stabilizerFidelity_le_iff {n : ℕ} (ψ : Qubits n) (r : ℝ) :
    stabilizerFidelity ψ ≤ r ↔ ∀ s : Qubits n, IsStabilizerState s → pureFidelity s ψ ≤ r := by
  constructor
  · intro h s hs
    exact (pureFidelity_le_stabilizerFidelity hs ψ).trans h
  · intro h
    refine csSup_le ⟨pureFidelity (ketZero n) ψ, ketZero n, isStabilizerState_ketZero n, rfl⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    exact h s hs

theorem ketHPow_eq_tensorPow1 (n : ℕ) : ketHPow n = tensorPow1 ketH n := by
  rfl

theorem splitFinEquiv_symm_apply {n m : ℕ} (a : Fin n → Bool) (b : Fin m → Bool) :
    (splitFinEquiv n m).symm (a, b) = Fin.append a b := by
  rfl

theorem mem_gaussianField_iff (z : ℂ) :
    z ∈ gaussianField ↔ ∃ a b : ℚ, z = (a : ℂ) + (b : ℂ) * Complex.I := by
  rfl

end Papers.arxiv_2503_04101
