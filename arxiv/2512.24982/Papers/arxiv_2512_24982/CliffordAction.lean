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

public import Papers.arxiv_2512_24982.SymplecticClifford

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symplectic Action of Clifford Circuits

This module defines `HasSymplecticAction` and proves that every Clifford circuit acts by a
binary symplectic matrix in `Sp(2n, ZMod 2)` (`clifford_symplectic_action`).
-/

public section

namespace Papers.arxiv_2512_24982

open Cslib.Quantum Matrix Finset

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := rfl

/-! ### Symplectic action of Clifford circuits -/

/-- Symplectic action predicate: `U` implements `M : SymplecticMat n` on Pauli strings up to
sign/phase (`±1, ±i`), i.e., for every `x, z`, `U · P(x, z) · U⁻¹ = c • P(Ax + Bz, Ex + Dz)`. -/
@[expose] def HasSymplecticAction {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ)
    (M : SymplecticMat n) : Prop :=
  ∀ x z : Fin n → ZMod 2, ∃ c : ℂ,
    U.1 * (pauliXZ x z).1 * (U⁻¹).1 = c • (pauliXZ (M.A *ᵥ x + M.B *ᵥ z) (M.E *ᵥ x + M.D *ᵥ z)).1

/-- Symplectic matrix of `I`. -/
def SymplecticMat.one (n : ℕ) : SymplecticMat n where
  A := 1; B := 0; E := 0; D := 1
  sym_AE := by simp
  sym_BD := by simp
  sym_AB := by simp
  sym_ED := by simp
  orth_col := by simp
  orth_row := by simp

@[simp] theorem SymplecticMat.one_A (n : ℕ) : (SymplecticMat.one n).A = 1 := by
  dsimp only [SymplecticMat.one]
@[simp] theorem SymplecticMat.one_B (n : ℕ) : (SymplecticMat.one n).B = 0 := by
  dsimp only [SymplecticMat.one]
@[simp] theorem SymplecticMat.one_E (n : ℕ) : (SymplecticMat.one n).E = 0 := by
  dsimp only [SymplecticMat.one]
@[simp] theorem SymplecticMat.one_D (n : ℕ) : (SymplecticMat.one n).D = 1 := by
  dsimp only [SymplecticMat.one]

/-- Composition of symplectic matrices. -/
def SymplecticMat.mul {n : ℕ} (M₁ M₂ : SymplecticMat n) : SymplecticMat n where
  A := M₁.A * M₂.A + M₁.B * M₂.E
  B := M₁.A * M₂.B + M₁.B * M₂.D
  E := M₁.E * M₂.A + M₁.D * M₂.E
  D := M₁.E * M₂.B + M₁.D * M₂.D
  sym_AE := by
    have h1 := M₁.sym_AE; have h2 := M₁.sym_BD; have h3 := M₁.orth_col
    have h4 := M₂.sym_AE
    have h2z : ∀ M : Matrix (Fin n) (Fin n) (ZMod 2), M + M = 0 := fun M ↦ by
      ext i j; exact CharTwo.add_self_eq_zero _
    have hEA : M₁.E.transpose * M₁.A = M₁.A.transpose * M₁.E := by
      simpa [Matrix.transpose_mul] using h1
    have hDB : M₁.D.transpose * M₁.B = M₁.B.transpose * M₁.D := by
      simpa [Matrix.transpose_mul] using h2
    have h4' : M₂.E.transpose * M₂.A = M₂.A.transpose * M₂.E := by
      simpa [Matrix.transpose_mul] using h4
    have hAD_EB : M₁.A.transpose * M₁.D = 1 + M₁.E.transpose * M₁.B := by
      have h := congrArg (· + M₁.E.transpose * M₁.B) h3
      simpa [add_assoc, h2z] using h
    have hcalc : (M₁.A * M₂.A + M₁.B * M₂.E).transpose * (M₁.E * M₂.A + M₁.D * M₂.E) =
        M₂.A.transpose * (M₁.A.transpose * M₁.E) * M₂.A +
        M₂.E.transpose * (M₁.B.transpose * M₁.D) * M₂.E +
        M₂.A.transpose * (M₁.A.transpose * M₁.D) * M₂.E +
        M₂.E.transpose * (M₁.B.transpose * M₁.E) * M₂.A := by
      simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_assoc]
      abel
    rw [hcalc, hAD_EB]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.transpose_add,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have hEA' : M₁.E.transpose * (M₁.A * M₂.A) = M₁.A.transpose * (M₁.E * M₂.A) := by
      rw [← Matrix.mul_assoc, hEA, Matrix.mul_assoc]
    have hDB' : M₁.D.transpose * (M₁.B * M₂.E) = M₁.B.transpose * (M₁.D * M₂.E) := by
      rw [← Matrix.mul_assoc, hDB, Matrix.mul_assoc]
    rw [hEA', hDB', h4']
    abel
  sym_BD := by
    have h1 := M₁.sym_AE; have h2 := M₁.sym_BD; have h3 := M₁.orth_col
    have h4 := M₂.sym_BD
    have h2z : ∀ M : Matrix (Fin n) (Fin n) (ZMod 2), M + M = 0 := fun M ↦ by
      ext i j; exact CharTwo.add_self_eq_zero _
    have hEA : M₁.E.transpose * M₁.A = M₁.A.transpose * M₁.E := by
      simpa [Matrix.transpose_mul] using h1
    have hDB : M₁.D.transpose * M₁.B = M₁.B.transpose * M₁.D := by
      simpa [Matrix.transpose_mul] using h2
    have h4' : M₂.D.transpose * M₂.B = M₂.B.transpose * M₂.D := by
      simpa [Matrix.transpose_mul] using h4
    have hAD_EB : M₁.A.transpose * M₁.D = 1 + M₁.E.transpose * M₁.B := by
      have h := congrArg (· + M₁.E.transpose * M₁.B) h3
      simpa [add_assoc, h2z] using h
    have hcalc : (M₁.A * M₂.B + M₁.B * M₂.D).transpose * (M₁.E * M₂.B + M₁.D * M₂.D) =
        M₂.B.transpose * (M₁.A.transpose * M₁.E) * M₂.B +
        M₂.D.transpose * (M₁.B.transpose * M₁.D) * M₂.D +
        M₂.B.transpose * (M₁.A.transpose * M₁.D) * M₂.D +
        M₂.D.transpose * (M₁.B.transpose * M₁.E) * M₂.B := by
      simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_assoc]
      abel
    rw [hcalc, hAD_EB]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.transpose_add,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have hEA' : M₁.E.transpose * (M₁.A * M₂.B) = M₁.A.transpose * (M₁.E * M₂.B) := by
      rw [← Matrix.mul_assoc, hEA, Matrix.mul_assoc]
    have hDB' : M₁.D.transpose * (M₁.B * M₂.D) = M₁.B.transpose * (M₁.D * M₂.D) := by
      rw [← Matrix.mul_assoc, hDB, Matrix.mul_assoc]
    rw [hEA', hDB', h4']
    abel
  sym_AB := by
    have h1 := M₂.sym_AB; have h2 := M₂.sym_ED; have h3 := M₂.orth_row
    have h4 := M₁.sym_AB
    have h2z : ∀ M : Matrix (Fin n) (Fin n) (ZMod 2), M + M = 0 := fun M ↦ by
      ext i j; exact CharTwo.add_self_eq_zero _
    have hBA : M₂.B * M₂.A.transpose = M₂.A * M₂.B.transpose := by
      simpa [Matrix.transpose_mul] using h1
    have hDE : M₂.D * M₂.E.transpose = M₂.E * M₂.D.transpose := by
      simpa [Matrix.transpose_mul] using h2
    have h4' : M₁.B * M₁.A.transpose = M₁.A * M₁.B.transpose := by
      simpa [Matrix.transpose_mul] using h4
    have hAD : M₂.A * M₂.D.transpose = 1 + M₂.B * M₂.E.transpose := by
      have h := congrArg (· + M₂.B * M₂.E.transpose) h3
      simpa [add_assoc, h2z] using h
    have hcalc : (M₁.A * M₂.A + M₁.B * M₂.E) * (M₁.A * M₂.B + M₁.B * M₂.D).transpose =
        M₁.A * (M₂.A * M₂.B.transpose) * M₁.A.transpose +
        M₁.B * (M₂.E * M₂.D.transpose) * M₁.B.transpose +
        M₁.A * (M₂.A * M₂.D.transpose) * M₁.B.transpose +
        M₁.B * (M₂.E * M₂.B.transpose) * M₁.A.transpose := by
      simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_assoc]
      abel
    rw [hcalc, hAD]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.transpose_add,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have hBA' : M₂.B * (M₂.A.transpose * M₁.A.transpose) =
        M₂.A * (M₂.B.transpose * M₁.A.transpose) := by
      rw [← Matrix.mul_assoc, hBA, Matrix.mul_assoc]
    have hDE' : M₂.D * (M₂.E.transpose * M₁.B.transpose) =
        M₂.E * (M₂.D.transpose * M₁.B.transpose) := by
      rw [← Matrix.mul_assoc, hDE, Matrix.mul_assoc]
    rw [hBA', hDE', h4']
    abel
  sym_ED := by
    have h1 := M₂.sym_AB; have h2 := M₂.sym_ED; have h3 := M₂.orth_row
    have h4 := M₁.sym_ED
    have h2z : ∀ M : Matrix (Fin n) (Fin n) (ZMod 2), M + M = 0 := fun M ↦ by
      ext i j; exact CharTwo.add_self_eq_zero _
    have hBA : M₂.B * M₂.A.transpose = M₂.A * M₂.B.transpose := by
      simpa [Matrix.transpose_mul] using h1
    have hDE : M₂.D * M₂.E.transpose = M₂.E * M₂.D.transpose := by
      simpa [Matrix.transpose_mul] using h2
    have h4' : M₁.D * M₁.E.transpose = M₁.E * M₁.D.transpose := by
      simpa [Matrix.transpose_mul] using h4
    have hAD : M₂.A * M₂.D.transpose = 1 + M₂.B * M₂.E.transpose := by
      have h := congrArg (· + M₂.B * M₂.E.transpose) h3
      simpa [add_assoc, h2z] using h
    have hcalc : (M₁.E * M₂.A + M₁.D * M₂.E) * (M₁.E * M₂.B + M₁.D * M₂.D).transpose =
        M₁.E * (M₂.A * M₂.B.transpose) * M₁.E.transpose +
        M₁.D * (M₂.E * M₂.D.transpose) * M₁.D.transpose +
        M₁.E * (M₂.A * M₂.D.transpose) * M₁.D.transpose +
        M₁.D * (M₂.E * M₂.B.transpose) * M₁.E.transpose := by
      simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_assoc]
      abel
    rw [hcalc, hAD]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.transpose_add,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have hBA' : M₂.B * (M₂.A.transpose * M₁.E.transpose) =
        M₂.A * (M₂.B.transpose * M₁.E.transpose) := by
      rw [← Matrix.mul_assoc, hBA, Matrix.mul_assoc]
    have hDE' : M₂.D * (M₂.E.transpose * M₁.D.transpose) =
        M₂.E * (M₂.D.transpose * M₁.D.transpose) := by
      rw [← Matrix.mul_assoc, hDE, Matrix.mul_assoc]
    rw [hBA', hDE', h4']
    abel
  orth_col := by
    have h1 := M₁.sym_AE; have h2 := M₁.sym_BD; have h3 := M₁.orth_col
    have h2z : ∀ M : Matrix (Fin n) (Fin n) (ZMod 2), M + M = 0 := fun M ↦ by
      ext i j; exact CharTwo.add_self_eq_zero _
    have hEA : M₁.E.transpose * M₁.A = M₁.A.transpose * M₁.E := by
      simpa [Matrix.transpose_mul] using h1
    have hDB : M₁.D.transpose * M₁.B = M₁.B.transpose * M₁.D := by
      simpa [Matrix.transpose_mul] using h2
    have hDA : M₁.D.transpose * M₁.A + M₁.B.transpose * M₁.E = 1 := by
      have h := congrArg Matrix.transpose h3
      simpa [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_one] using h
    calc (M₁.A * M₂.A + M₁.B * M₂.E).transpose * (M₁.E * M₂.B + M₁.D * M₂.D) +
          (M₁.E * M₂.A + M₁.D * M₂.E).transpose * (M₁.A * M₂.B + M₁.B * M₂.D)
        = M₂.A.transpose * (M₁.A.transpose * M₁.E + M₁.E.transpose * M₁.A) * M₂.B +
          M₂.E.transpose * (M₁.B.transpose * M₁.D + M₁.D.transpose * M₁.B) * M₂.D +
          M₂.A.transpose * (M₁.A.transpose * M₁.D + M₁.E.transpose * M₁.B) * M₂.D +
          M₂.E.transpose * (M₁.B.transpose * M₁.E + M₁.D.transpose * M₁.A) * M₂.B := by
            simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul,
              Matrix.mul_assoc]; abel
      _ = M₂.A.transpose * M₂.D + M₂.E.transpose * M₂.B := by
            rw [hEA, hDB, h2z, h2z, h3, add_comm (M₁.B.transpose * M₁.E), hDA]
            simp
      _ = 1 := M₂.orth_col
  orth_row := by
    have h1 := M₂.sym_AB; have h2 := M₂.sym_ED; have h3 := M₂.orth_row
    have h2z : ∀ M : Matrix (Fin n) (Fin n) (ZMod 2), M + M = 0 := fun M ↦ by
      ext i j; exact CharTwo.add_self_eq_zero _
    have hBA : M₂.B * M₂.A.transpose = M₂.A * M₂.B.transpose := by
      simpa [Matrix.transpose_mul] using h1
    have hDE : M₂.D * M₂.E.transpose = M₂.E * M₂.D.transpose := by
      simpa [Matrix.transpose_mul] using h2
    have hDA : M₂.D * M₂.A.transpose + M₂.E * M₂.B.transpose = 1 := by
      have h := congrArg Matrix.transpose h3
      simpa [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_one] using h
    calc (M₁.A * M₂.A + M₁.B * M₂.E) * (M₁.E * M₂.B + M₁.D * M₂.D).transpose +
          (M₁.A * M₂.B + M₁.B * M₂.D) * (M₁.E * M₂.A + M₁.D * M₂.E).transpose
        = M₁.A * (M₂.A * M₂.B.transpose + M₂.B * M₂.A.transpose) * M₁.E.transpose +
          M₁.B * (M₂.E * M₂.D.transpose + M₂.D * M₂.E.transpose) * M₁.D.transpose +
          M₁.A * (M₂.A * M₂.D.transpose + M₂.B * M₂.E.transpose) * M₁.D.transpose +
          M₁.B * (M₂.E * M₂.B.transpose + M₂.D * M₂.A.transpose) * M₁.E.transpose := by
            simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul,
              Matrix.mul_assoc]; abel
      _ = M₁.A * M₁.D.transpose + M₁.B * M₁.E.transpose := by
            rw [hBA, hDE, h2z, h2z, h3, add_comm (M₂.E * M₂.B.transpose), hDA]
            simp
      _ = 1 := M₁.orth_row

@[simp] theorem SymplecticMat.mul_A {n : ℕ} (M₁ M₂ : SymplecticMat n) :
    (M₁.mul M₂).A = M₁.A * M₂.A + M₁.B * M₂.E := by dsimp only [SymplecticMat.mul]
@[simp] theorem SymplecticMat.mul_B {n : ℕ} (M₁ M₂ : SymplecticMat n) :
    (M₁.mul M₂).B = M₁.A * M₂.B + M₁.B * M₂.D := by dsimp only [SymplecticMat.mul]
@[simp] theorem SymplecticMat.mul_E {n : ℕ} (M₁ M₂ : SymplecticMat n) :
    (M₁.mul M₂).E = M₁.E * M₂.A + M₁.D * M₂.E := by dsimp only [SymplecticMat.mul]
@[simp] theorem SymplecticMat.mul_D {n : ℕ} (M₁ M₂ : SymplecticMat n) :
    (M₁.mul M₂).D = M₁.E * M₂.B + M₁.D * M₂.D := by dsimp only [SymplecticMat.mul]

theorem hasSymplecticAction_one {n : ℕ} :
    HasSymplecticAction (1 : unitaryGroup (Fin n → Bool) ℂ) (SymplecticMat.one n) := by
  intro x z; refine ⟨1, ?_⟩
  simp [SymplecticMat.one]

theorem hasSymplecticAction_mul {n : ℕ} {U₁ U₂ : unitaryGroup (Fin n → Bool) ℂ}
    {M₁ M₂ : SymplecticMat n} (h₁ : HasSymplecticAction U₁ M₁) (h₂ : HasSymplecticAction U₂ M₂) :
    HasSymplecticAction (U₁ * U₂) (M₁.mul M₂) := by
  intro x z
  obtain ⟨c₂, hc₂⟩ := h₂ x z
  obtain ⟨c₁, hc₁⟩ := h₁ (M₂.A *ᵥ x + M₂.B *ᵥ z) (M₂.E *ᵥ x + M₂.D *ᵥ z)
  refine ⟨c₂ * c₁, ?_⟩
  have hinv : ((U₁ * U₂)⁻¹).1 = (U₂⁻¹).1 * (U₁⁻¹).1 := by
    rw [_root_.mul_inv_rev, Submonoid.coe_mul]
  rw [Submonoid.coe_mul, hinv]
  calc U₁.1 * U₂.1 * (pauliXZ x z).1 * ((U₂⁻¹).1 * (U₁⁻¹).1)
      = U₁.1 * (U₂.1 * (pauliXZ x z).1 * (U₂⁻¹).1) * (U₁⁻¹).1 := by simp only [Matrix.mul_assoc]
    _ = c₂ • (U₁.1 * (pauliXZ (M₂.A *ᵥ x + M₂.B *ᵥ z) (M₂.E *ᵥ x + M₂.D *ᵥ z)).1 * (U₁⁻¹).1) := by
          rw [hc₂, Matrix.mul_smul, Matrix.smul_mul]
    _ = (c₂ * c₁) • (pauliXZ ((M₁.mul M₂).A *ᵥ x + (M₁.mul M₂).B *ᵥ z)
          ((M₁.mul M₂).E *ᵥ x + (M₁.mul M₂).D *ᵥ z)).1 := by
          rw [hc₁, smul_smul]
          congr 1; congr 1
          congr 1 <;> (
            simp only [SymplecticMat.mul_A, SymplecticMat.mul_B, SymplecticMat.mul_E,
              SymplecticMat.mul_D, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec]
            abel)

/-- Symplectic action of `cnotUnitary A`: `[[A, 0], [0, (A⁻¹)ᵀ]]`. -/
def SymplecticMat.ofCNOT {n : ℕ} (A : GL (Fin n) (ZMod 2)) : SymplecticMat n where
  A := A.val; B := 0; E := 0; D := A.inv.transpose
  sym_AE := by simp
  sym_BD := by simp
  sym_AB := by simp
  sym_ED := by simp
  orth_col := by rw [← Matrix.transpose_mul, A.inv_val, Matrix.transpose_one, mul_zero, add_zero]
  orth_row := by simp [Matrix.transpose_transpose]

@[simp] theorem SymplecticMat.ofCNOT_A {n : ℕ} (A : GL (Fin n) (ZMod 2)) :
    (SymplecticMat.ofCNOT A).A = A.val := by dsimp only [SymplecticMat.ofCNOT]
@[simp] theorem SymplecticMat.ofCNOT_B {n : ℕ} (A : GL (Fin n) (ZMod 2)) :
    (SymplecticMat.ofCNOT A).B = 0 := by dsimp only [SymplecticMat.ofCNOT]
@[simp] theorem SymplecticMat.ofCNOT_E {n : ℕ} (A : GL (Fin n) (ZMod 2)) :
    (SymplecticMat.ofCNOT A).E = 0 := by dsimp only [SymplecticMat.ofCNOT]
@[simp] theorem SymplecticMat.ofCNOT_D {n : ℕ} (A : GL (Fin n) (ZMod 2)) :
    (SymplecticMat.ofCNOT A).D = A.inv.transpose := by dsimp only [SymplecticMat.ofCNOT]

theorem hasSymplecticAction_cnotUnitary {n : ℕ} (A : GL (Fin n) (ZMod 2)) :
    HasSymplecticAction (cnotUnitary A) (SymplecticMat.ofCNOT A) := by
  intro x z
  refine ⟨1, ?_⟩
  rw [one_smul, ← cnotUnitary_inv]
  ext y w
  rw [Matrix.mul_apply]
  let u : Fin n → Bool := vecBoolToZMod2.symm (A.inv *ᵥ vecBoolToZMod2 w)
  rw [Finset.sum_eq_single u]
  · rw [cnotUnitary_apply, ite_eq_left (by simp [u]), mul_one, Matrix.mul_apply]
    let v : Fin n → Bool := vecBoolToZMod2.symm (vecBoolToZMod2 u + x)
    rw [Finset.sum_eq_single v]
    · simp only [cnotUnitary_apply, pauliXZ_apply, SymplecticMat.ofCNOT, Matrix.zero_mulVec,
        add_zero, zero_add, v, u, Equiv.apply_symm_apply, ↓reduceIte,
        Matrix.mulVec_add, Matrix.mulVec_mulVec, A.val_inv, Matrix.one_mulVec]
      by_cases hy : vecBoolToZMod2 y = vecBoolToZMod2 w + A.val *ᵥ x
      · rw [ite_eq_left hy, ite_eq_left hy, one_mul]
        congr 2
        have hdot : dotProduct z (A.inv *ᵥ vecBoolToZMod2 w) =
            dotProduct (A.inv.transpose *ᵥ z) (vecBoolToZMod2 w) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        exact hdot
      · rw [ite_eq_right hy, ite_eq_right hy, zero_mul]
    · intro v' _ hv'
      have hne : vecBoolToZMod2 v' ≠ vecBoolToZMod2 u + x := fun h ↦
        hv' (vecBoolToZMod2.injective (by simpa [v] using h))
      rw [pauliXZ_apply, ite_eq_right hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ v) h
  · intro u' _ hu'
    have hne : vecBoolToZMod2 u' ≠ (A⁻¹).val *ᵥ vecBoolToZMod2 w := fun h ↦
      hu' (vecBoolToZMod2.injective (by simpa [u] using h))
    rw [cnotUnitary_apply, ite_eq_right hne, mul_zero]
  · intro h; exact absurd (Finset.mem_univ u) h

/-- Symplectic action of a diagonal phase gate `diag(Q)` (`S` or `CZ` layer) with symmetric `Q`:
`[[I, 0], [Q, I]]`. -/
def SymplecticMat.ofPhase {n : ℕ} (Q : Matrix (Fin n) (Fin n) (ZMod 2))
    (hsym : Q.transpose = Q) : SymplecticMat n where
  A := 1; B := 0; E := Q; D := 1
  sym_AE := by simpa using hsym
  sym_BD := by simp
  sym_AB := by simp
  sym_ED := by simpa using hsym
  orth_col := by simp
  orth_row := by simp

@[simp] theorem SymplecticMat.ofPhase_A {n : ℕ} (Q : Matrix (Fin n) (Fin n) (ZMod 2))
    (hsym : Q.transpose = Q) : (SymplecticMat.ofPhase Q hsym).A = 1 := by
  dsimp only [SymplecticMat.ofPhase]
@[simp] theorem SymplecticMat.ofPhase_B {n : ℕ} (Q : Matrix (Fin n) (Fin n) (ZMod 2))
    (hsym : Q.transpose = Q) : (SymplecticMat.ofPhase Q hsym).B = 0 := by
  dsimp only [SymplecticMat.ofPhase]
@[simp] theorem SymplecticMat.ofPhase_E {n : ℕ} (Q : Matrix (Fin n) (Fin n) (ZMod 2))
    (hsym : Q.transpose = Q) : (SymplecticMat.ofPhase Q hsym).E = Q := by
  dsimp only [SymplecticMat.ofPhase]
@[simp] theorem SymplecticMat.ofPhase_D {n : ℕ} (Q : Matrix (Fin n) (Fin n) (ZMod 2))
    (hsym : Q.transpose = Q) : (SymplecticMat.ofPhase Q hsym).D = 1 := by
  dsimp only [SymplecticMat.ofPhase]

theorem hasSymplecticAction_placedH {n : ℕ} (q : Fin n) :
    HasSymplecticAction (placedH q).matrix ((SymplecticMat.one n).mulHadamardLeft {q}) := by
  intro x z
  refine ⟨(-1 : ℂ) ^ (x q * z q).val, ?_⟩
  have hHinv : ((placedH q).matrix⁻¹).1 = (placedH q).matrix.1 := by
    have hH2 : Gate.hadamard * Gate.hadamard = 1 := by
      apply Subtype.ext; ext y w
      have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
        rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      have hsum1 : ∀ f : (Fin 1 → Bool) → ℂ, ∑ u : Fin 1 → Bool, f u =
          f (fun _ ↦ false) + f (fun _ ↦ true) := by
        intro f
        let e : Bool ≃ (Fin 1 → Bool) :=
          { toFun := fun b _ ↦ b, invFun := fun g ↦ g 0,
            left_inv := fun _ ↦ rfl, right_inv := fun g ↦ funext fun i ↦ by rw [Fin.eq_zero i] }
        rw [← Fintype.sum_equiv e (fun b ↦ f (e b)) f (fun _ ↦ rfl), Fintype.sum_bool, add_comm]
        rfl
      rw [Submonoid.coe_mul, OneMemClass.coe_one, Matrix.mul_apply, Matrix.one_apply, hsum1]
      simp only [Gate.hadamard_apply]
      have hyw : y = w ↔ y 0 = w 0 :=
        ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
      rw [if_congr hyw rfl rfl]
      cases y 0 <;> cases w 0 <;> simp <;> ring_nf <;> rw [hsq] <;> ring
    have hsq : (placedH q).matrix * (placedH q).matrix = 1 := by
      change place (wire1 q) Gate.hadamard * place (wire1 q) Gate.hadamard = 1
      rw [← map_mul, hH2, map_one]
    exact congrArg Subtype.val (eq_inv_of_mul_eq_one_left hsq).symm
  rw [hHinv]
  have hH_apply : ∀ y w : Fin n → Bool,
      ((placedH q).matrix : Matrix _ _ ℂ) y w =
        if (∀ j, j ≠ q → y j = w j) then
          (Real.sqrt 2 : ℂ)⁻¹ * (if y q && w q then -1 else 1) else 0 := by
    intro y w
    rw [placedH_matrix, place_apply, Gate.hadamard_apply]
    have hiff : (∀ j, (¬∃ i : Fin 1, wire1 q i = j) → y j = w j) ↔ (∀ j, j ≠ q → y j = w j) := by
      constructor
      · intro h j hj; exact h j (by rintro ⟨i, hi⟩; exact hj (by simpa [wire1_apply] using hi.symm))
      · intro h j hj; exact h j (fun heq ↦ hj ⟨0, by simp [wire1_apply, heq]⟩)
    rw [if_congr hiff rfl rfl]
    by_cases h : ∀ j, j ≠ q → y j = w j
    · rw [ite_eq_left h, ite_eq_left h]; simp only [Function.comp_apply, wire1_apply]
      rw [mul_comm, Complex.ofReal_inv]; rfl
    · rw [ite_eq_right h, ite_eq_right h]
  -- Evaluate `(H_q * P(x, z) * H_q) y w` by summing over the 2 choices of `v q`!
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
    rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  ext y w
  rw [Matrix.smul_apply, smul_eq_mul, pauliXZ_apply]
  have hAx : ((SymplecticMat.one n).mulHadamardLeft {q}).A *ᵥ x +
      ((SymplecticMat.one n).mulHadamardLeft {q}).B *ᵥ z = Function.update x q (z q) := by
    funext i
    simp only [SymplecticMat.mulHadamardLeft_A, SymplecticMat.mulHadamardLeft_B,
      SymplecticMat.one_A, SymplecticMat.one_B, SymplecticMat.one_E, SymplecticMat.one_D,
      Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.one_apply, Matrix.zero_apply]
    by_cases hiq : i = q
    · subst hiq
      rw [Function.update_self, Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp
      · intro h; exact absurd (Finset.mem_univ i) h
    · rw [Function.update_of_ne hiq, Finset.sum_eq_single i]
      · simp [hiq]
      · intro j _ hj; simp [hiq, Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ i) h
  have hEz : ((SymplecticMat.one n).mulHadamardLeft {q}).E *ᵥ x +
      ((SymplecticMat.one n).mulHadamardLeft {q}).D *ᵥ z = Function.update z q (x q) := by
    funext i
    simp only [SymplecticMat.mulHadamardLeft_E, SymplecticMat.mulHadamardLeft_D,
      SymplecticMat.one_A, SymplecticMat.one_B, SymplecticMat.one_E, SymplecticMat.one_D,
      Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.one_apply, Matrix.zero_apply]
    by_cases hiq : i = q
    · subst hiq
      rw [Function.update_self, Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    · rw [Function.update_of_ne hiq, Finset.sum_eq_single i]
      · simp [hiq]
      · intro j _ hj; simp [hiq]
      · intro h; exact absurd (Finset.mem_univ i) h
  rw [hAx, hEz]
  -- Left-hand side: sum over `v` agreeing with `w` off `q`, and `u` with `vec u = vec v + x`.
  rw [Matrix.mul_apply]
  have hmid (v : Fin n → Bool) :
      ((placedH q).matrix.1 * (pauliXZ x z).1) y v =
        let u := vecBoolToZMod2.symm (vecBoolToZMod2 v + x)
        (if ∀ j, j ≠ q → y j = u j then
          (Real.sqrt 2 : ℂ)⁻¹ * (if y q && u q then -1 else 1) else 0) *
        (-1 : ℂ) ^ (∑ i : Fin n, z i * vecBoolToZMod2 v i).val := by
    rw [Matrix.mul_apply]
    let u := vecBoolToZMod2.symm (vecBoolToZMod2 v + x)
    rw [Finset.sum_eq_single u]
    · rw [hH_apply, pauliXZ_apply,
        ite_eq_left (show vecBoolToZMod2 u = vecBoolToZMod2 v + x by simp [u])]
    · intro u' _ hu'
      have hne : vecBoolToZMod2 u' ≠ vecBoolToZMod2 v + x := fun h ↦
        hu' (vecBoolToZMod2.injective (by simpa [u] using h))
      rw [pauliXZ_apply, ite_eq_right hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ u) h
  simp_rw [hmid, hH_apply]
  -- Only `v = Function.update w q b` for `b ∈ {false, true}` contribute!
  let f : Bool → Fin n → Bool := fun b ↦ Function.update w q b
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
  · rw [Finset.sum_image (fun b₁ _ b₂ _ h ↦ by simpa [f] using congrFun h q)]
    -- Factor out the off-`q` agreement condition `∀ j ≠ q, vec y j = vec w j + x j`.
    have hoff_eq (b : Bool) :
        (∀ j, j ≠ q → y j = vecBoolToZMod2.symm (vecBoolToZMod2 (f b) + x) j) ↔
        (∀ j, j ≠ q → vecBoolToZMod2 y j = vecBoolToZMod2 w j + x j) := by
      constructor
      · intro h j hj
        have h1 := congrArg boolToZMod2 (h j hj)
        simpa [f, Function.update_of_ne hj] using h1
      · intro h j hj
        apply boolToZMod2.injective
        simpa [f, Function.update_of_ne hj] using h j hj
    by_cases hoff : ∀ j, j ≠ q → vecBoolToZMod2 y j = vecBoolToZMod2 w j + x j
    · -- Split the sum `∑ i, z i * vec (f b) i` into `i ≠ q` and `i = q`!
      let offSum : ZMod 2 := ∑ i ∈ Finset.univ.erase q, z i * vecBoolToZMod2 w i
      have hsum_fb (b : Bool) :
          (∑ i : Fin n, z i * vecBoolToZMod2 (f b) i) = offSum + z q * boolToZMod2 b := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q), add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hiq : i ≠ q := (Finset.mem_erase.mp hi).1
          simp [f, Function.update_of_ne hiq]
        · simp [f]
      have hsum_rhs :
          (∑ i : Fin n, Function.update z q (x q) i * vecBoolToZMod2 w i) =
            offSum + x q * boolToZMod2 (w q) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q), add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hiq : i ≠ q := (Finset.mem_erase.mp hi).1
          simp [Function.update_of_ne hiq]
        · simp
      have hy_iff : (vecBoolToZMod2 y = vecBoolToZMod2 w + Function.update x q (z q)) ↔
          boolToZMod2 (y q) = boolToZMod2 (w q) + z q := by
        constructor
        · intro h; simpa using congrFun h q
        · intro h; funext j; by_cases hjq : j = q
          · subst hjq; simpa using h
          · simpa [Function.update_of_ne hjq] using hoff j hjq
      rw [if_congr hy_iff rfl rfl, hsum_rhs]
      have hterm (b : Bool) :
          ((if ∀ j, j ≠ q → y j = vecBoolToZMod2.symm (vecBoolToZMod2 (f b) + x) j then
              (Real.sqrt 2 : ℂ)⁻¹ *
                (if y q && vecBoolToZMod2.symm (vecBoolToZMod2 (f b) + x) q then -1 else 1)
            else 0) * (-1 : ℂ) ^ (∑ i : Fin n, z i * vecBoolToZMod2 (f b) i).val) *
          (if ∀ j, j ≠ q → f b j = w j then
              (Real.sqrt 2 : ℂ)⁻¹ * (if f b q && w q then -1 else 1) else 0) =
          (-1 : ℂ) ^ offSum.val * (1 / 2 : ℂ) *
            ((if y q && boolToZMod2.symm (boolToZMod2 b + x q) then (-1 : ℂ) else 1) *
              (-1 : ℂ) ^ (z q * boolToZMod2 b).val * (if b && w q then -1 else 1)) := by
        have h1 : ∀ j, j ≠ q → y j = vecBoolToZMod2.symm (vecBoolToZMod2 (f b) + x) j :=
          (hoff_eq b).mpr hoff
        have h2 : ∀ j, j ≠ q → f b j = w j := fun j hj ↦ Function.update_of_ne hj _ _
        have huq : vecBoolToZMod2.symm (vecBoolToZMod2 (f b) + x) q =
            boolToZMod2.symm (boolToZMod2 b + x q) := by
          apply boolToZMod2.injective; simp [f]
        rw [ite_eq_left h1, ite_eq_left h2, huq, hsum_fb b, zmod2_neg_one_pow_add']
        simp only [f, Function.update_self]
        calc _ = (-1 : ℂ) ^ offSum.val * (((Real.sqrt 2 : ℂ)⁻¹) ^ 2) *
              ((if y q && boolToZMod2.symm (boolToZMod2 b + x q) then (-1 : ℂ) else 1) *
                (-1 : ℂ) ^ (z q * boolToZMod2 b).val * (if b && w q then -1 else 1)) := by ring
          _ = _ := by rw [hsq]
      simp_rw [hterm, Fintype.sum_bool, zmod2_neg_one_pow_add']
      have hfin : (1 / 2 : ℂ) *
          ((if y q && boolToZMod2.symm (boolToZMod2 true + x q) then (-1 : ℂ) else 1) *
              (-1 : ℂ) ^ (z q * boolToZMod2 true).val * (if true && w q then -1 else 1) +
            (if y q && boolToZMod2.symm (boolToZMod2 false + x q) then (-1 : ℂ) else 1) *
              (-1 : ℂ) ^ (z q * boolToZMod2 false).val * (if false && w q then -1 else 1)) =
          (-1 : ℂ) ^ (x q * z q).val *
            (if boolToZMod2 (y q) = boolToZMod2 (w q) + z q then
              (-1 : ℂ) ^ (x q * boolToZMod2 (w q)).val else 0) := by
        generalize hxq : x q = xq
        generalize hzq : z q = zq
        have h0v : (0 : ZMod 2).val = 0 := rfl
        have h1v : (1 : ZMod 2).val = 1 := rfl
        have h2z : (2 : ZMod 2) = 0 := rfl
        rcases zmod2_cases xq with rfl | rfl <;> rcases zmod2_cases zq with rfl | rfl <;>
          cases y q <;> cases w q <;>
          norm_num [boolToZMod2_apply, h0v, h1v, zmod2_one_add_one, h2z]
      calc (-1 : ℂ) ^ offSum.val * (1 / 2 : ℂ) *
              ((if y q && boolToZMod2.symm (boolToZMod2 true + x q) then (-1 : ℂ) else 1) *
                (-1 : ℂ) ^ (z q * boolToZMod2 true).val * (if true && w q then -1 else 1)) +
            (-1 : ℂ) ^ offSum.val * (1 / 2 : ℂ) *
              ((if y q && boolToZMod2.symm (boolToZMod2 false + x q) then (-1 : ℂ) else 1) *
                (-1 : ℂ) ^ (z q * boolToZMod2 false).val * (if false && w q then -1 else 1))
          = (-1 : ℂ) ^ offSum.val * ((1 / 2 : ℂ) *
              ((if y q && boolToZMod2.symm (boolToZMod2 true + x q) then (-1 : ℂ) else 1) *
                (-1 : ℂ) ^ (z q * boolToZMod2 true).val * (if true && w q then -1 else 1) +
              (if y q && boolToZMod2.symm (boolToZMod2 false + x q) then (-1 : ℂ) else 1) *
                (-1 : ℂ) ^ (z q * boolToZMod2 false).val * (if false && w q then -1 else 1))) := by
              ring
        _ = (-1 : ℂ) ^ offSum.val * ((-1 : ℂ) ^ (x q * z q).val *
              (if boolToZMod2 (y q) = boolToZMod2 (w q) + z q then
                (-1 : ℂ) ^ (x q * boolToZMod2 (w q)).val else 0)) := by rw [hfin]
        _ = (-1 : ℂ) ^ (x q * z q).val *
              (if boolToZMod2 (y q) = boolToZMod2 (w q) + z q then
                (-1 : ℂ) ^ offSum.val * (-1 : ℂ) ^ (x q * boolToZMod2 (w q)).val else 0) := by
              split_ifs <;> ring
    · have hy_ne : vecBoolToZMod2 y ≠ vecBoolToZMod2 w + Function.update x q (z q) := by
        intro h; apply hoff; intro j hj
        simpa [Function.update_of_ne hj] using congrFun h j
      rw [ite_eq_right hy_ne, mul_zero]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [ite_eq_right (mt (hoff_eq b).mp hoff), zero_mul, zero_mul]
  · intro v _ hv
    have hnot : ¬∀ j, j ≠ q → v j = w j := by
      intro hall; apply hv
      rw [Finset.mem_image]
      refine ⟨v q, Finset.mem_univ _, funext fun j ↦ ?_⟩
      by_cases hjq : j = q
      · subst hjq; simp [f]
      · simp [f, Function.update_of_ne hjq, hall j hjq]
    rw [ite_eq_right hnot, mul_zero]

private lemma zmod2_phase_S (xq : ZMod 2) (yq wq : Bool)
    (hyq : boolToZMod2 yq = boolToZMod2 wq + xq) :
    (if yq = true then Complex.I else 1) *
        ((-1 : ℂ) ^ (xq * boolToZMod2 wq).val * (if wq = true then -Complex.I else 1)) =
      Complex.I ^ xq.val := by
  have h0v : (0 : ZMod 2).val = 0 := rfl
  have h1v : (1 : ZMod 2).val = 1 := rfl
  rcases zmod2_cases xq with rfl | rfl <;> cases yq <;> cases wq <;>
    simp only [boolToZMod2_apply] at hyq ⊢
  all_goals
    first
    | (exfalso; revert hyq; decide)
    | (simp [h0v, h1v])

private lemma zmod2_phase_cz (xa xb : ZMod 2) (ya yb wa wb : Bool)
    (hya : boolToZMod2 ya = boolToZMod2 wa + xa)
    (hyb : boolToZMod2 yb = boolToZMod2 wb + xb) :
    (if (ya && yb) = true then (-1 : ℂ) else 1) *
        (if (wa && wb) = true then (-1 : ℂ) else 1) =
      (-1 : ℂ) ^ (xa * xb).val * (-1 : ℂ) ^ (xb * boolToZMod2 wa + xa * boolToZMod2 wb).val := by
  have h0v : (0 : ZMod 2).val = 0 := rfl
  have h1v : (1 : ZMod 2).val = 1 := rfl
  have h2v : (1 + 1 : ZMod 2).val = 0 := rfl
  rcases zmod2_cases xa with rfl | rfl <;> rcases zmod2_cases xb with rfl | rfl <;>
    cases ya <;> cases yb <;> cases wa <;> cases wb <;>
    simp only [boolToZMod2_apply] at hya hyb ⊢
  all_goals
    first
    | (exfalso; revert hya; decide)
    | (exfalso; revert hyb; decide)
    | (simp [h0v, h1v, h2v])

theorem hasSymplecticAction_placedS {n : ℕ} (q : Fin n) :
    HasSymplecticAction (placedS q).matrix
      (SymplecticMat.ofPhase (Matrix.single q q 1) (by
        ext i j; simp [Matrix.single, and_comm])) := by
  intro x z
  refine ⟨Complex.I ^ (x q).val, ?_⟩
  have hS_inv : ((placedS q).matrix⁻¹).1 = (circuitSdg q).matrix.1 := by
    have hss : phaseSdg * phaseS = 1 := by
      apply Subtype.ext; ext y w
      rw [Submonoid.coe_mul, OneMemClass.coe_one, Matrix.mul_apply, Matrix.one_apply,
        Finset.sum_eq_single w]
      · rw [phaseSdg_apply, phaseS_apply]
        by_cases h : y = w
        · subst h; cases y 0 <;> simp
        · have hyw : y 0 ≠ w 0 := fun h0 ↦ h (funext fun i ↦ by rw [Fin.eq_zero i, h0])
          simp [h, hyw]
      · intro u _ hu
        have huw : u 0 ≠ w 0 := fun h0 ↦ hu (funext fun i ↦ by rw [Fin.eq_zero i, h0])
        rw [phaseS_apply, ite_eq_right huw, mul_zero]
      · intro h; exact absurd (Finset.mem_univ w) h
    exact congrArg Subtype.val (eq_inv_of_mul_eq_one_left (by
      rw [circuitSdg_matrix, placedS_matrix, ← map_mul, hss, map_one])).symm
  have hS_apply (y w : Fin n → Bool) :
      ((placedS q).matrix : Matrix _ _ ℂ) y w = if y =
        w then (if w q then Complex.I else 1) else 0 := by
    rw [placedS_matrix, place_apply, phaseS_apply]
    have hiff : (∀ j, (¬∃ i : Fin 1, wire1 q i = j) → y j = w j) ↔ (∀ j, j ≠ q → y j = w j) := by
      constructor
      · intro h j hj; exact h j (by rintro ⟨i, hi⟩; exact hj (by simpa [wire1_apply] using hi.symm))
      · intro h j hj; exact h j (fun heq ↦ hj ⟨0, by simp [wire1_apply, heq]⟩)
    rw [if_congr hiff rfl rfl]
    by_cases h : y = w
    · subst h
      rw [ite_eq_left (fun _ _ ↦ rfl), ite_eq_left rfl, ite_eq_left rfl]
      rfl
    · rw [ite_eq_right h]
      by_cases hoff : ∀ j, j ≠ q → y j = w j
      · rw [ite_eq_left hoff]
        have hq : (y ∘ wire1 q) 0 ≠ (w ∘ wire1 q) 0 := fun hq ↦
          h (funext fun j ↦ by
            by_cases hjq : j = q
            · subst hjq; simpa [wire1_apply] using hq
            · exact hoff j hjq)
        rw [ite_eq_right hq]
      · rw [ite_eq_right hoff]
  have hSdg_apply (y w : Fin n → Bool) :
      ((circuitSdg q).matrix : Matrix _ _ ℂ) y w =
        if y = w then (if w q then -Complex.I else 1) else 0 := by
    rw [circuitSdg_matrix, place_apply, phaseSdg_apply]
    have hiff : (∀ j, (¬∃ i : Fin 1, wire1 q i = j) → y j = w j) ↔ (∀ j, j ≠ q → y j = w j) := by
      constructor
      · intro h j hj; exact h j (by rintro ⟨i, hi⟩; exact hj (by simpa [wire1_apply] using hi.symm))
      · intro h j hj; exact h j (fun heq ↦ hj ⟨0, by simp [wire1_apply, heq]⟩)
    rw [if_congr hiff rfl rfl]
    by_cases h : y = w
    · subst h
      rw [ite_eq_left (fun _ _ ↦ rfl), ite_eq_left rfl, ite_eq_left rfl]
      rfl
    · rw [ite_eq_right h]
      by_cases hoff : ∀ j, j ≠ q → y j = w j
      · rw [ite_eq_left hoff]
        have hq : (y ∘ wire1 q) 0 ≠ (w ∘ wire1 q) 0 := fun hq ↦
          h (funext fun j ↦ by
            by_cases hjq : j = q
            · subst hjq; exact hq
            · exact hoff j hjq)
        rw [ite_eq_right hq]
      · rw [ite_eq_right hoff]
  rw [hS_inv]
  ext y w
  rw [Matrix.mul_apply, Finset.sum_eq_single w]
  · rw [Matrix.mul_apply, Finset.sum_eq_single y]
    · simp only [hS_apply, hSdg_apply, pauliXZ_apply, Matrix.smul_apply, smul_eq_mul,
        SymplecticMat.ofPhase, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero, ↓reduceIte]
      by_cases hy : vecBoolToZMod2 y = vecBoolToZMod2 w + x
      · rw [ite_eq_left hy, ite_eq_left hy]
        have hsum : (∑ i : Fin n, ((Matrix.single q q (1 : ZMod 2) *ᵥ x + z) i *
            vecBoolToZMod2 w i)) =
            (∑ i : Fin n, z i * vecBoolToZMod2 w i) + x q * vecBoolToZMod2 w q := by
          have hmv : ∀ i : Fin n, (Matrix.single q q (1 : ZMod 2) *ᵥ x) i =
              if i = q then x q else 0 := by
            intro i; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single q]
            · simp [Matrix.single, eq_comm]
            · intro j _ hj; simp [Matrix.single, Ne.symm hj]
            · intro h; exact absurd (Finset.mem_univ q) h
          have h1 : (∑ i : Fin n, (if i = q then x q else 0) * vecBoolToZMod2 w i) =
              x q * vecBoolToZMod2 w q := by
            rw [Finset.sum_eq_single q (fun i _ hi ↦ by simp [hi])
              (fun h ↦ absurd (Finset.mem_univ q) h)]
            simp
          simp only [Pi.add_apply, hmv, add_mul, Finset.sum_add_distrib, h1, add_comm]
        rw [hsum, zmod2_neg_one_pow_add']
        have hyq : boolToZMod2 (y q) = boolToZMod2 (w q) + x q := congrFun hy q
        have hph := zmod2_phase_S (x q) (y q) (w q) hyq
        have hfact :
            (if y q = true then Complex.I else 1) * (-1 : ℂ) ^ (∑ i, z i * vecBoolToZMod2 w i).val *
              (if w q = true then -Complex.I else 1) =
            ((if y q = true then Complex.I else 1) *
              ((-1 : ℂ) ^ (x q * boolToZMod2 (w q)).val *
                (if w q = true then -Complex.I else 1))) *
              ((-1 : ℂ) ^ (∑ i, z i * vecBoolToZMod2 w i).val *
                (-1 : ℂ) ^ (x q * boolToZMod2 (w q)).val) := by
          have hsq : (-1 : ℂ) ^ (x q * boolToZMod2 (w q)).val *
              (-1 : ℂ) ^ (x q * boolToZMod2 (w q)).val = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          calc _ = (if y q = true then Complex.I else 1) *
                (-1 : ℂ) ^ (∑ i, z i * vecBoolToZMod2 w i).val *
                (if w q = true then -Complex.I else 1) *
                ((-1 : ℂ) ^ (x q * boolToZMod2 (w q)).val *
                  (-1 : ℂ) ^ (x q * boolToZMod2 (w q)).val) := by rw [hsq, mul_one]
            _ = _ := by ring
        rw [hfact, hph]
        change Complex.I ^ (x q).val * ((-1 : ℂ) ^ (∑ i, z i * vecBoolToZMod2 w i).val *
            (-1 : ℂ) ^ (x q * vecBoolToZMod2 w q).val) = _
        ring
      · rw [ite_eq_right hy, ite_eq_right hy, mul_zero, zero_mul, mul_zero]
    · intro u _ hu; rw [hS_apply, ite_eq_right hu.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ y) h
  · intro u _ hu; rw [hSdg_apply, ite_eq_right hu, mul_zero]
  · intro h; exact absurd (Finset.mem_univ w) h

theorem hasSymplecticAction_cz {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    HasSymplecticAction (place (wire2 a b hab) czGate)
      (SymplecticMat.ofPhase (Matrix.single a b 1 + Matrix.single b a 1) (by
        ext i j
        simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.single, Matrix.of_apply]
        have e1 : (a = j ∧ b = i) ↔ (b = i ∧ a = j) := and_comm
        have e2 : (b = j ∧ a = i) ↔ (a = i ∧ b = j) := and_comm
        rw [if_congr e1 rfl rfl, if_congr e2 rfl rfl, add_comm])) := by
  intro x z
  refine ⟨(-1 : ℂ) ^ (x a * x b).val, ?_⟩
  have hcz_apply (y w : Fin n → Bool) :
      (place (wire2 a b hab) czGate : Matrix _ _ ℂ) y w =
        if y = w then (if w a && w b then -1 else 1) else 0 := by
    rw [place_apply, czGate_apply]
    by_cases h : y = w
    · subst h; simp [wire2_zero, wire2_one]
    · rw [ite_eq_right h]
      by_cases hoff : ∀ j, (¬∃ i : Fin 2, wire2 a b hab i = j) → y j = w j
      · rw [ite_eq_left hoff]
        by_cases hcomp : y ∘ wire2 a b hab = w ∘ wire2 a b hab
        · exfalso; apply h; funext j; by_cases hja : j = a
          · subst hja; simpa [wire2_zero] using congrFun hcomp 0
          · by_cases hjb : j = b
            · subst hjb; simpa [wire2_one] using congrFun hcomp 1
            · exact hoff j (by
                rintro ⟨i, hi⟩
                fin_cases i
                · exact hja (by simpa [wire2_zero] using hi.symm)
                · exact hjb (by simpa [wire2_one] using hi.symm))
        · rw [ite_eq_right hcomp]
      · rw [ite_eq_right hoff]
  have hcz_inv : ((place (wire2 a b hab) czGate)⁻¹).1 = (place (wire2 a b hab) czGate).1 := by
    have hsq : place (wire2 a b hab) czGate * place (wire2 a b hab) czGate = 1 := by
      apply Subtype.ext; ext y w
      rw [Submonoid.coe_mul, OneMemClass.coe_one, Matrix.mul_apply, Matrix.one_apply,
        Finset.sum_eq_single w]
      · rw [hcz_apply, hcz_apply]; by_cases h : y = w
        · subst h; cases y a <;> cases y b <;> simp
        · simp [h]
      · intro u _ hu; rw [hcz_apply u w, ite_eq_right hu, mul_zero]
      · intro h; exact absurd (Finset.mem_univ w) h
    exact congrArg Subtype.val (eq_inv_of_mul_eq_one_left hsq).symm
  rw [hcz_inv]
  ext y w
  rw [Matrix.mul_apply, Finset.sum_eq_single w]
  · rw [Matrix.mul_apply, Finset.sum_eq_single y]
    · simp only [hcz_apply, pauliXZ_apply, Matrix.smul_apply, smul_eq_mul,
        SymplecticMat.ofPhase, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero, ↓reduceIte]
      by_cases hy : vecBoolToZMod2 y = vecBoolToZMod2 w + x
      · rw [ite_eq_left hy, ite_eq_left hy]
        have hmv (i : Fin n) :
            ((Matrix.single a b (1 : ZMod 2) + Matrix.single b a (1 : ZMod 2)) *ᵥ x) i =
            (if i = a then x b else 0) + (if i = b then x a else 0) := by
          rw [Matrix.add_mulVec, Pi.add_apply]
          congr 1
          · rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single b]
            · simp [Matrix.single, eq_comm]
            · intro j _ hj; simp [Matrix.single, Ne.symm hj]
            · intro h; exact absurd (Finset.mem_univ b) h
          · rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single a]
            · simp [Matrix.single, eq_comm]
            · intro j _ hj; simp [Matrix.single, Ne.symm hj]
            · intro h; exact absurd (Finset.mem_univ a) h
        have hsum : (∑ i : Fin n,
            (((Matrix.single a b (1 : ZMod 2) + Matrix.single b a (1 : ZMod 2)) *ᵥ x + z) i *
              vecBoolToZMod2 w i)) =
            (∑ i : Fin n, z i * vecBoolToZMod2 w i) +
              (x b * vecBoolToZMod2 w a + x a * vecBoolToZMod2 w b) := by
          have ha1 : (∑ i : Fin n, (if i = a then x b else 0) * vecBoolToZMod2 w i) =
              x b * vecBoolToZMod2 w a := by
            rw [Finset.sum_eq_single a (fun i _ hi ↦ by simp [hi])
              (fun h ↦ absurd (Finset.mem_univ a) h)]
            simp
          have hb1 : (∑ i : Fin n, (if i = b then x a else 0) * vecBoolToZMod2 w i) =
              x a * vecBoolToZMod2 w b := by
            rw [Finset.sum_eq_single b (fun i _ hi ↦ by simp [hi])
              (fun h ↦ absurd (Finset.mem_univ b) h)]
            simp
          simp only [Pi.add_apply, hmv, add_mul, Finset.sum_add_distrib, ha1, hb1, add_comm]
        rw [hsum, zmod2_neg_one_pow_add']
        have hya : boolToZMod2 (y a) = boolToZMod2 (w a) + x a := congrFun hy a
        have hyb : boolToZMod2 (y b) = boolToZMod2 (w b) + x b := congrFun hy b
        have hph := zmod2_phase_cz (x a) (x b) (y a) (y b) (w a) (w b) hya hyb
        calc (if (y a && y b) = true then (-1 : ℂ) else 1) *
              (-1 : ℂ) ^ (∑ i, z i * vecBoolToZMod2 w i).val *
              (if (w a && w b) = true then (-1 : ℂ) else 1)
            = ((if (y a && y b) = true then (-1 : ℂ) else 1) *
                (if (w a && w b) = true then (-1 : ℂ) else 1)) *
                (-1 : ℂ) ^ (∑ i, z i * vecBoolToZMod2 w i).val := by ring
          _ = (-1 : ℂ) ^ (x a * x b).val *
                (-1 : ℂ) ^ (x b * vecBoolToZMod2 w a + x a * vecBoolToZMod2 w b).val *
                (-1 : ℂ) ^ (∑ i, z i * vecBoolToZMod2 w i).val := by rw [hph]; rfl
          _ = _ := by ring
      · rw [ite_eq_right hy, ite_eq_right hy, mul_zero, zero_mul, mul_zero]
    · intro u _ hu; rw [hcz_apply, ite_eq_right hu.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ y) h
  · intro u _ hu; rw [hcz_apply, ite_eq_right hu, mul_zero]
  · intro h; exact absurd (Finset.mem_univ w) h

/-- Every Clifford circuit `C` has a symplectic action `M : SymplecticMat n`. -/
theorem clifford_symplectic_action {n : ℕ} {C : Circuit n}
    (hC : Circuit.IsOver cliffordGateSet C) :
    ∃ M : SymplecticMat n, HasSymplecticAction C.matrix M := by
  induction C with
  | nil => exact ⟨SymplecticMat.one n, hasSymplecticAction_one⟩
  | cons g C ih =>
    obtain ⟨M_C, hM_C⟩ := ih (fun g' hg' ↦ hC g' (List.mem_cons_of_mem _ hg'))
    have hg := hC g List.mem_cons_self
    rcases eq_placedClifford_of_mem_clifford hg with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨c, t, hab, rfl⟩
    · rw [Circuit.matrix_cons]
      exact ⟨M_C.mul ((SymplecticMat.one n).mulHadamardLeft {q}),
        hasSymplecticAction_mul hM_C (hasSymplecticAction_placedH q)⟩
    · rw [Circuit.matrix_cons]
      exact ⟨_, hasSymplecticAction_mul hM_C (hasSymplecticAction_placedS q)⟩
    · rw [Circuit.matrix_cons, placedCNOT_matrix_eq_cnotUnitary]
      exact ⟨_, hasSymplecticAction_mul hM_C
        (hasSymplecticAction_cnotUnitary (cnotTransvection c t hab))⟩

end Papers.arxiv_2512_24982
