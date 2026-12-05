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

public import Papers.arxiv_2512_24982.PauliBasis
public import Papers.arxiv_2512_24982.CircuitDepth

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unitary Stabilizer Nullity and Toffoli-Count Lower Bound

This module defines the unitary Pauli function `P_U(A, B)`, the generalized stabilizer subspace
`genStabSubspace U`, and the unitary stabilizer nullity `unitaryStabilizerNullity U` (Jiang–Wang
2023, Definition 5; `main.tex:467-471, 560-563`) on top of the canonical multi-qubit Pauli operator
representation `InformationTheory.Coding.PauliOp` from
`PaperLib.InformationTheory.Coding.StabilizerCode.Defs` (via `PauliBasis`).

It proves from first principles (under standard Lean axioms):
- the Parseval / Cauchy–Schwarz equivalence `norm_unitaryPauliFn_eq_one_iff` (`|P_U(A, B)| = 1 ↔
  U P_B U† = ± P_A`),
- subadditivity `unitaryStabilizerNullity_mul_le`,
- vanishing on Clifford gates (`unitaryStabilizerNullity_clifford`) and the bound `≤ 3` on Toffoli
  gates (`unitaryStabilizerNullity_placedToffoli_le`),
- monotonicity under clean and borrowed ancillas (`unitaryStabilizerNullity_le_of_cleanAncillas`,
  `unitaryStabilizerNullity_le_of_borrowedAncillas`), and
- Jiang–Wang Theorem 13 (`unitaryStabilizerNullity_le_three_mul_toffoliCount`):
  `ν(U) ≤ 3 * toffoliCount W` for any Clifford+Toffoli implementation `W` of `U` (ancilla-free,
  with clean ancillas, or with borrowed ancillas).
-/

public section

namespace Papers.arxiv_2512_24982

open Cslib.Quantum Matrix Finset InformationTheory.Coding

private lemma zmod4_cases (α : ZMod 4) : α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3 := by
  revert α; decide

private lemma zmod2_cases_sn (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma u_mul_ct {α : Type*} [Fintype α] [DecidableEq α] (U : unitaryGroup α ℂ) :
    U.1 * U.1ᴴ = 1 := U.2.2

private lemma u_ct_mul {α : Type*} [Fintype α] [DecidableEq α] (U : unitaryGroup α ℂ) :
    U.1ᴴ * U.1 = 1 := U.2.1

private lemma u_inv_val {α : Type*} [Fintype α] [DecidableEq α] (U : unitaryGroup α ℂ) :
    (U⁻¹).1 = U.1ᴴ := rfl

/-! ### Unitary Pauli function, generalized stabilizers, and stabilizer nullity -/

/-- The unitary Pauli function `P_U(A, B) = 2^{-n} Tr(P_A U P_B U†)` (`main.tex:468`). -/
noncomputable def unitaryPauliFn {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ)
    (a b : PauliLabel n) : ℂ :=
  ((2 ^ n : ℂ)⁻¹) * (pauliStringMat a.1 a.2 * U.1 * pauliStringMat b.1 b.2 * U.1ᴴ).trace

theorem unitaryPauliFn_conj {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ)
    (a b : PauliLabel n) : star (unitaryPauliFn U a b) = unitaryPauliFn U a b := by
  unfold unitaryPauliFn
  rw [star_mul', show star ((2 ^ n : ℂ)⁻¹) = (2 ^ n : ℂ)⁻¹ by simp, ← Matrix.trace_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, pauliStringMat_conjTranspose, pauliStringMat_conjTranspose]
  congr 1
  calc (U.1 * (pauliStringMat b.1 b.2 * (U.1ᴴ * pauliStringMat a.1 a.2))).trace
      = ((U.1 * pauliStringMat b.1 b.2 * U.1ᴴ) * pauliStringMat a.1 a.2).trace := by
        simp only [Matrix.mul_assoc]
    _ = (pauliStringMat a.1 a.2 * (U.1 * pauliStringMat b.1 b.2 * U.1ᴴ)).trace :=
        Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Parseval identity for `unitaryPauliFn`: `∑_a ‖P_U(a, b)‖^2 = 1`. -/
theorem sum_norm_sq_unitaryPauliFn {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ)
    (b : PauliLabel n) :
    ∑ a : PauliLabel n, ‖unitaryPauliFn U a b‖ ^ 2 = 1 := by
  let M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := U.1 * pauliStringMat b.1 b.2 * U.1ᴴ
  have hM : Mᴴ * M = 1 := by
    have hU1 : U.1ᴴ * U.1 = 1 := u_ct_mul U
    have hU2 : U.1 * U.1ᴴ = 1 := u_mul_ct U
    simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      pauliStringMat_conjTranspose, Matrix.mul_assoc]
    calc U.1 * (pauliStringMat b.1 b.2 * (U.1ᴴ * (U.1 * (pauliStringMat b.1 b.2 * U.1ᴴ))))
        = U.1 * (pauliStringMat b.1 b.2 * ((U.1ᴴ * U.1) * (pauliStringMat b.1 b.2 * U.1ᴴ))) := by
          simp only [Matrix.mul_assoc]
      _ = U.1 * ((pauliStringMat b.1 b.2 * pauliStringMat b.1 b.2) * U.1ᴴ) := by
          rw [hU1, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = U.1 * U.1ᴴ := by rw [pauliStringMat_mul_self, Matrix.one_mul]
      _ = 1 := hU2
  have hsum := sum_norm_sq_trace_pauliStringMat M hM
  have hterm : ∀ a : PauliLabel n,
      ‖unitaryPauliFn U a b‖ ^ 2 = ((4 ^ n : ℝ)⁻¹) * ‖(pauliStringMat a.1 a.2 * M).trace‖ ^ 2 := by
    intro a
    have heq : unitaryPauliFn U a b = ((2 ^ n : ℂ)⁻¹) * (pauliStringMat a.1 a.2 * M).trace := by
      simp only [unitaryPauliFn, M, Matrix.mul_assoc]
    rw [heq, norm_mul, mul_pow]
    congr 1
    rw [norm_inv, norm_pow, Complex.norm_ofNat, inv_pow, ← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  simp_rw [hterm, ← Finset.mul_sum, hsum]
  exact inv_mul_cancel₀ (pow_ne_zero n (by norm_num))

theorem norm_unitaryPauliFn_le_one {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ)
    (a b : PauliLabel n) : ‖unitaryPauliFn U a b‖ ≤ 1 := by
  have hsq : ‖unitaryPauliFn U a b‖ ^ 2 ≤ 1 := by
    rw [← sum_norm_sq_unitaryPauliFn U b]
    exact Finset.single_le_sum (f := fun a' ↦ ‖unitaryPauliFn U a' b‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
  nlinarith [norm_nonneg (unitaryPauliFn U a b)]

/-- **Jiang–Wang Lemma 3 (`main.tex:494`)**: `‖P_U(a, b)‖ = 1` if and only if
`U P_b U† = ± P_a`. -/
theorem norm_unitaryPauliFn_eq_one_iff {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ)
    (a b : PauliLabel n) :
    ‖unitaryPauliFn U a b‖ = 1 ↔
      ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
        U.1 * pauliStringMat b.1 b.2 * U.1ᴴ = s • pauliStringMat a.1 a.2 := by
  constructor
  · intro h1
    have hsum := sum_norm_sq_unitaryPauliFn U b
    have hzero : ∀ a' : PauliLabel n, a' ≠ a → unitaryPauliFn U a' b = 0 := by
      intro a' ha'
      have hsplit : ‖unitaryPauliFn U a b‖ ^ 2 +
          ∑ x ∈ Finset.univ.erase a, ‖unitaryPauliFn U x b‖ ^ 2 = 1 := by
        rw [Finset.add_sum_erase Finset.univ (fun x ↦ ‖unitaryPauliFn U x b‖ ^ 2)
          (Finset.mem_univ a)]
        exact hsum
      rw [h1, one_pow] at hsplit
      have herase : ∑ x ∈ Finset.univ.erase a, ‖unitaryPauliFn U x b‖ ^ 2 = 0 := by linarith
      have hterm0 : ‖unitaryPauliFn U a' b‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp herase a'
          (Finset.mem_erase.mpr ⟨ha', Finset.mem_univ _⟩)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hterm0)
    let M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := U.1 * pauliStringMat b.1 b.2 * U.1ᴴ
    have hM_eq : M = unitaryPauliFn U a b • pauliStringMat a.1 a.2 := by
      calc M = ((2 ^ n : ℂ)⁻¹) • ∑ a' : PauliLabel n,
                (pauliStringMat a'.1 a'.2 * M).trace • pauliStringMat a'.1 a'.2 :=
              matrix_eq_pauli_expansion M
        _ = ∑ a' : PauliLabel n, unitaryPauliFn U a' b • pauliStringMat a'.1 a'.2 := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun a' _ ↦ ?_
              rw [smul_smul]; simp only [unitaryPauliFn, M, Matrix.mul_assoc]
        _ = unitaryPauliFn U a b • pauliStringMat a.1 a.2 := by
              rw [Finset.sum_eq_single a]
              · intro a' _ ha'; rw [hzero a' ha', zero_smul]
              · intro h; exact absurd (Finset.mem_univ a) h
    have hreal : (unitaryPauliFn U a b).im = 0 := by
      have hc := congrArg Complex.im (unitaryPauliFn_conj U a b)
      simp only [Complex.star_def, Complex.conj_im] at hc; linarith
    have hre_sq : (unitaryPauliFn U a b).re ^ 2 = 1 := by
      have hn : Complex.normSq (unitaryPauliFn U a b) = 1 := by
        rw [Complex.normSq_eq_norm_sq, h1, one_pow]
      rw [Complex.normSq_apply, hreal] at hn; nlinarith
    have hpm : unitaryPauliFn U a b = 1 ∨ unitaryPauliFn U a b = -1 := by
      have hfac : ((unitaryPauliFn U a b).re - 1) * ((unitaryPauliFn U a b).re + 1) = 0 := by
        nlinarith
      rcases mul_eq_zero.mp hfac with hr | hr
      · exact Or.inl (Complex.ext (by simp; linarith) (by simp [hreal]))
      · exact Or.inr (Complex.ext (by simp; linarith) (by simp [hreal]))
    exact ⟨unitaryPauliFn U a b, hpm, hM_eq⟩
  · rintro ⟨s, hs, hconj⟩
    have hval : unitaryPauliFn U a b = s := by
      have heq : pauliStringMat a.1 a.2 * U.1 * pauliStringMat b.1 b.2 * U.1ᴴ =
          s • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
        calc pauliStringMat a.1 a.2 * U.1 * pauliStringMat b.1 b.2 * U.1ᴴ
            = pauliStringMat a.1 a.2 * (U.1 * pauliStringMat b.1 b.2 * U.1ᴴ) := by
              simp only [Matrix.mul_assoc]
          _ = pauliStringMat a.1 a.2 * (s • pauliStringMat a.1 a.2) := by rw [hconj]
          _ = s • (pauliStringMat a.1 a.2 * pauliStringMat a.1 a.2) := Matrix.mul_smul _ _ _
          _ = s • 1 := by rw [pauliStringMat_mul_self]
      unfold unitaryPauliFn
      rw [heq, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
      have h2ne : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num)
      have hcard : (Fintype.card (Fin n → Bool) : ℂ) = (2 ^ n : ℂ) := by simp
      rw [hcard, mul_comm s, ← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]
    rw [hval]
    rcases hs with rfl | rfl <;> simp

/-- Uniqueness of the preimage Pauli label `b` in `U P_b U† = ± P_a`. -/
theorem pauliLabel_conj_unique {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ)
    {a b₁ b₂ : PauliLabel n} {s₁ s₂ : ℂ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (h₁ : U.1 * pauliStringMat b₁.1 b₁.2 * U.1ᴴ = s₁ • pauliStringMat a.1 a.2)
    (h₂ : U.1 * pauliStringMat b₂.1 b₂.2 * U.1ᴴ = s₂ • pauliStringMat a.1 a.2) :
    b₁ = b₂ := by
  have htr : (pauliStringMat b₁.1 b₁.2 * pauliStringMat b₂.1 b₂.2).trace =
      (s₁ * s₂) * (2 ^ n : ℂ) := by
    have hU1 : U.1ᴴ * U.1 = 1 := u_ct_mul U
    have hconj :
        (U.1 * pauliStringMat b₁.1 b₁.2 * U.1ᴴ) * (U.1 * pauliStringMat b₂.1 b₂.2 * U.1ᴴ) =
          U.1 * (pauliStringMat b₁.1 b₁.2 * pauliStringMat b₂.1 b₂.2) * U.1ᴴ := by
      calc _ = U.1 * pauliStringMat b₁.1 b₁.2 * (U.1ᴴ * U.1) *
                pauliStringMat b₂.1 b₂.2 * U.1ᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have htr1 : (U.1 * (pauliStringMat b₁.1 b₁.2 * pauliStringMat b₂.1 b₂.2) * U.1ᴴ).trace =
        (pauliStringMat b₁.1 b₁.2 * pauliStringMat b₂.1 b₂.2).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU1, Matrix.one_mul]
    rw [← htr1, ← hconj, h₁, h₂, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      pauliStringMat_mul_self, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    simp
  rw [trace_pauliStringMat_mul] at htr
  by_contra hne
  rw [ite_eq_right hne] at htr
  have hs1_ne : s₁ ≠ 0 := by rcases hs₁ with rfl | rfl <;> norm_num
  have hs2_ne : s₂ ≠ 0 := by rcases hs₂ with rfl | rfl <;> norm_num
  have h2ne : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num)
  exact mul_ne_zero (mul_ne_zero hs1_ne hs2_ne) h2ne htr.symm

/-- The `ZMod 2`-subspace of generalized stabilizer labels of an `n`-qubit unitary `U`:
all `a ∈ (𝔽₂^n)²` for which there exists `b` with `‖P_U(a, b)‖ = 1`. -/
noncomputable def genStabSubspace {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ) :
    Submodule (ZMod 2) (PauliLabel n) where
  carrier := { a : PauliLabel n | ∃ b : PauliLabel n, ‖unitaryPauliFn U a b‖ = 1 }
  zero_mem' := by
    refine ⟨0, (norm_unitaryPauliFn_eq_one_iff U 0 0).mpr ⟨1, Or.inl rfl, ?_⟩⟩
    change U.1 * pauliStringMat 0 0 * U.1ᴴ = (1 : ℂ) • pauliStringMat 0 0
    rw [pauliStringMat_zero, Matrix.mul_one, one_smul, u_mul_ct]
  add_mem' := by
    rintro a₁ a₂ ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩
    obtain ⟨s₁, hs₁, h₁⟩ := (norm_unitaryPauliFn_eq_one_iff U a₁ b₁).mp hb₁
    obtain ⟨s₂, hs₂, h₂⟩ := (norm_unitaryPauliFn_eq_one_iff U a₂ b₂).mp hb₂
    obtain ⟨α, hmulA⟩ := pauliStringMat_mul a₁ a₂
    obtain ⟨β, hmulB⟩ := pauliStringMat_mul b₁ b₂
    have hU1 : U.1ᴴ * U.1 = 1 := u_ct_mul U
    have hprod :
        U.1 * (pauliStringMat b₁.1 b₁.2 * pauliStringMat b₂.1 b₂.2) * U.1ᴴ =
          (s₁ * s₂) • (pauliStringMat a₁.1 a₁.2 * pauliStringMat a₂.1 a₂.2) := by
      calc U.1 * (pauliStringMat b₁.1 b₁.2 * pauliStringMat b₂.1 b₂.2) * U.1ᴴ
          = (U.1 * pauliStringMat b₁.1 b₁.2 * U.1ᴴ) * (U.1 * pauliStringMat b₂.1 b₂.2 * U.1ᴴ) := by
            calc _ = U.1 * pauliStringMat b₁.1 b₁.2 * (U.1ᴴ * U.1) *
                      pauliStringMat b₂.1 b₂.2 * U.1ᴴ := by
                    rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
              _ = _ := by simp only [Matrix.mul_assoc]
        _ = (s₁ • pauliStringMat a₁.1 a₁.2) * (s₂ • pauliStringMat a₂.1 a₂.2) := by rw [h₁, h₂]
        _ = (s₁ * s₂) • (pauliStringMat a₁.1 a₁.2 * pauliStringMat a₂.1 a₂.2) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hmulA, hmulB, Matrix.mul_smul, Matrix.smul_mul, smul_smul] at hprod
    let c : ℂ := (Complex.I ^ β.val)⁻¹ * (s₁ * s₂ * Complex.I ^ α.val)
    have hIβ_ne : (Complex.I : ℂ) ^ β.val ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    have hconj :
        U.1 * pauliStringMat (b₁.1 + b₂.1) (b₁.2 + b₂.2) * U.1ᴴ =
          c • pauliStringMat (a₁.1 + a₂.1) (a₁.2 + a₂.2) := by
      have h := congrArg ((Complex.I ^ β.val)⁻¹ • ·) hprod
      simpa only [smul_smul, inv_mul_cancel₀ hIβ_ne, one_smul, c] using h
    -- Since both `U P_{b₁+b₂} Uᴴ` and `P_{a₁+a₂}` are Hermitian with `P^2 = 1`, `c = ± 1`!
    have hct : star c = c := by
      have h1 := congrArg Matrix.conjTranspose hconj
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        pauliStringMat_conjTranspose, Matrix.conjTranspose_smul, ← Matrix.mul_assoc] at h1
      rw [hconj] at h1
      have htr := congrArg (fun M ↦ (pauliStringMat (a₁.1 + a₂.1) (a₁.2 + a₂.2) * M).trace) h1
      simp only [Matrix.mul_smul, pauliStringMat_mul_self, Matrix.trace_smul, Matrix.trace_one,
        smul_eq_mul] at htr
      have h2ne : (Fintype.card (Fin n → Bool) : ℂ) ≠ 0 := by simp
      exact mul_right_cancel₀ h2ne htr.symm
    have hnormc : ‖c‖ = 1 := by
      have hs1n : ‖s₁‖ = 1 := by rcases hs₁ with rfl | rfl <;> simp
      have hs2n : ‖s₂‖ = 1 := by rcases hs₂ with rfl | rfl <;> simp
      simp [c, hs1n, hs2n]
    have hc_im : c.im = 0 := by
      have hi := congrArg Complex.im hct
      simp only [Complex.star_def, Complex.conj_im] at hi; linarith
    have hc_re2 : c.re ^ 2 = 1 := by
      have hn : Complex.normSq c = 1 := by rw [Complex.normSq_eq_norm_sq, hnormc, one_pow]
      rw [Complex.normSq_apply, hc_im] at hn; nlinarith
    have hc_pm : c = 1 ∨ c = -1 := by
      have hfac : (c.re - 1) * (c.re + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hfac with hr | hr
      · exact Or.inl (Complex.ext (by simp; linarith) (by simp [hc_im]))
      · exact Or.inr (Complex.ext (by simp; linarith) (by simp [hc_im]))
    exact ⟨b₁ + b₂, (norm_unitaryPauliFn_eq_one_iff U (a₁ + a₂) (b₁ + b₂)).mpr ⟨c, hc_pm, hconj⟩⟩
  smul_mem' := by
    intro r a ha
    rcases zmod2_cases_sn r with rfl | rfl
    · rw [zero_smul]
      refine ⟨0, (norm_unitaryPauliFn_eq_one_iff U 0 0).mpr ⟨1, Or.inl rfl, ?_⟩⟩
      change U.1 * pauliStringMat 0 0 * U.1ᴴ = (1 : ℂ) • pauliStringMat 0 0
      rw [pauliStringMat_zero, Matrix.mul_one, one_smul, u_mul_ct]
    · rwa [one_smul]

/-- Finite set of generalized stabilizers of an `n`-qubit unitary `U` (`main.tex:467`). -/
noncomputable def genStab {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ) : Finset (PauliLabel n) := by
  classical
  exact Finset.univ.filter fun a ↦ ∃ b : PauliLabel n, ‖unitaryPauliFn U a b‖ = 1

theorem mem_genStabSubspace_iff {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ) (a : PauliLabel n) :
    a ∈ genStabSubspace U ↔ ∃ b : PauliLabel n, ‖unitaryPauliFn U a b‖ = 1 := Iff.rfl

theorem mem_genStab_iff {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ) (a : PauliLabel n) :
    a ∈ genStab U ↔ a ∈ genStabSubspace U := by
  classical
  simp [genStab, genStabSubspace]

theorem card_genStab_eq_two_pow_finrank {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ) :
    (genStab U).card = 2 ^ Module.finrank (ZMod 2) (genStabSubspace U) := by
  classical
  have hcard : (genStab U).card = Fintype.card (genStabSubspace U) := by
    rw [← Fintype.card_coe (genStab U)]
    refine Fintype.card_congr
      { toFun := fun ⟨a, ha⟩ ↦ ⟨a, (mem_genStab_iff U a).mp ha⟩
        invFun := fun ⟨a, ha⟩ ↦ ⟨a, (mem_genStab_iff U a).mpr ha⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hcard]
  let b := Module.finBasis (ZMod 2) (genStabSubspace U)
  rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- The **unitary stabilizer nullity** `ν(U) = 2n - log₂ |genStab U|` (Jiang–Wang 2023,
Definition 5; `main.tex:561`). -/
@[expose] noncomputable def unitaryStabilizerNullity {n : ℕ}
    (U : unitaryGroup (Fin n → Bool) ℂ) : ℕ :=
  2 * n - Module.finrank (ZMod 2) (genStabSubspace U)

theorem unitaryStabilizerNullity_eq {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ) :
    unitaryStabilizerNullity U = 2 * n - Module.finrank (ZMod 2) (genStabSubspace U) := rfl

theorem finrank_pauliLabel (n : ℕ) :
    Module.finrank (ZMod 2) (PauliLabel n) = 2 * n := by
  change Module.finrank (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)) = 2 * n
  rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]
  omega

theorem finrank_genStabSubspace_le {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ) :
    Module.finrank (ZMod 2) (genStabSubspace U) ≤ 2 * n := by
  simpa only [finrank_pauliLabel] using Submodule.finrank_le (genStabSubspace U)

/-! ### Core properties of unitary stabilizer nullity (Jiang–Wang 2023) -/

/-- Inverse unitary has the same stabilizer nullity: `ν(U⁻¹) = ν(U)`. -/
private theorem finrank_genStabSubspace_inv {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ) :
    Module.finrank (ZMod 2) (genStabSubspace U⁻¹) =
      Module.finrank (ZMod 2) (genStabSubspace U) := by
  have hinv_eq : (U⁻¹).1 = U.1ᴴ := rfl
  have hconj_iff : ∀ a b : PauliLabel n,
      (∃ s : ℂ, (s = 1 ∨ s = -1) ∧
        (U⁻¹).1 * pauliStringMat a.1 a.2 * (U⁻¹).1ᴴ = s • pauliStringMat b.1 b.2) ↔
      (∃ s : ℂ, (s = 1 ∨ s = -1) ∧
        U.1 * pauliStringMat b.1 b.2 * U.1ᴴ = s • pauliStringMat a.1 a.2) := by
    intro a b
    constructor <;> rintro ⟨s, hs, h⟩
    · refine ⟨s, hs, ?_⟩
      have h1 := congrArg (fun M ↦ U.1 * M * U.1ᴴ) h
      rw [hinv_eq, Matrix.conjTranspose_conjTranspose] at h1
      have hU2 : U.1 * U.1ᴴ = 1 := U.2.2
      have hL : U.1 * (U.1ᴴ * pauliStringMat a.1 a.2 * U.1) * U.1ᴴ = pauliStringMat a.1 a.2 := by
        calc _ = (U.1 * U.1ᴴ) * pauliStringMat a.1 a.2 * (U.1 * U.1ᴴ) := by
              simp only [Matrix.mul_assoc]
          _ = pauliStringMat a.1 a.2 := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
      rw [hL, Matrix.mul_smul, Matrix.smul_mul] at h1
      have h2 := congrArg (s • ·) h1
      rw [smul_smul, show s * s = 1 by rcases hs with rfl | rfl <;> norm_num, one_smul] at h2
      exact h2.symm
    · refine ⟨s, hs, ?_⟩
      have h1 := congrArg (fun M ↦ U.1ᴴ * M * U.1) h
      have hU1 : U.1ᴴ * U.1 = 1 := U.2.1
      have hL : U.1ᴴ * (U.1 * pauliStringMat b.1 b.2 * U.1ᴴ) * U.1 = pauliStringMat b.1 b.2 := by
        calc _ = (U.1ᴴ * U.1) * pauliStringMat b.1 b.2 * (U.1ᴴ * U.1) := by
              simp only [Matrix.mul_assoc]
          _ = pauliStringMat b.1 b.2 := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
      rw [hL, Matrix.mul_smul, Matrix.smul_mul] at h1
      have h2 := congrArg (s • ·) h1
      rw [smul_smul, show s * s = 1 by rcases hs with rfl | rfl <;> norm_num, one_smul] at h2
      simpa only [hinv_eq, Matrix.conjTranspose_conjTranspose] using h2.symm
  -- Build a `ZMod 2`-linear equivalence `genStabSubspace U ≃ₗ[ZMod 2] genStabSubspace U⁻¹`.
  have hmem_inv : ∀ a : genStabSubspace U,
      ∃ b : PauliLabel n, b ∈ genStabSubspace U⁻¹ ∧
        ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
          U.1 * pauliStringMat b.1 b.2 * U.1ᴴ = s • pauliStringMat a.1.1 a.1.2 := by
    rintro ⟨a, ⟨b, hb⟩⟩
    obtain ⟨s, hs, hconj⟩ := (norm_unitaryPauliFn_eq_one_iff U a b).mp hb
    have hb_mem : b ∈ genStabSubspace U⁻¹ :=
      ⟨a, (norm_unitaryPauliFn_eq_one_iff U⁻¹ b a).mpr ((hconj_iff a b).mpr ⟨s, hs, hconj⟩)⟩
    exact ⟨b, hb_mem, s, hs, hconj⟩
  choose f hf_mem hf_conj using hmem_inv
  have hf_add : ∀ x y : genStabSubspace U, f (x + y) = f x + f y := by
    intro x y
    obtain ⟨s₁, hs₁, h₁⟩ := hf_conj x
    obtain ⟨s₂, hs₂, h₂⟩ := hf_conj y
    obtain ⟨s₃, hs₃, h₃⟩ := hf_conj (x + y)
    -- Show `U P_{f x + f y} Uᴴ = ± P_{x + y}` using `genStabSubspace` closure, then uniqueness!
    have hadd_mem : (x + y).1 ∈ genStabSubspace U := (x + y).2
    obtain ⟨α, hmulA⟩ := pauliStringMat_mul x.1 y.1
    obtain ⟨β, hmulB⟩ := pauliStringMat_mul (f x) (f y)
    have hU1 : U.1ᴴ * U.1 = 1 := U.2.1
    have hprod :
        U.1 * (pauliStringMat (f x).1 (f x).2 * pauliStringMat (f y).1 (f y).2) * U.1ᴴ =
          (s₁ * s₂) • (pauliStringMat x.1.1 x.1.2 * pauliStringMat y.1.1 y.1.2) := by
      calc U.1 * (pauliStringMat (f x).1 (f x).2 * pauliStringMat (f y).1 (f y).2) * U.1ᴴ
          = (U.1 * pauliStringMat (f x).1 (f x).2 * U.1ᴴ) *
              (U.1 * pauliStringMat (f y).1 (f y).2 * U.1ᴴ) := by
            calc _ = U.1 * pauliStringMat (f x).1 (f x).2 * (U.1ᴴ * U.1) *
                      pauliStringMat (f y).1 (f y).2 * U.1ᴴ := by
                    rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
              _ = _ := by simp only [Matrix.mul_assoc]
        _ = (s₁ • pauliStringMat x.1.1 x.1.2) * (s₂ • pauliStringMat y.1.1 y.1.2) := by rw [h₁, h₂]
        _ = _ := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hmulA, hmulB, Matrix.mul_smul, Matrix.smul_mul, smul_smul] at hprod
    let c : ℂ := (Complex.I ^ β.val)⁻¹ * (s₁ * s₂ * Complex.I ^ α.val)
    have hIβ_ne : (Complex.I : ℂ) ^ β.val ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    have hconj :
        U.1 * pauliStringMat ((f x + f y).1) ((f x + f y).2) * U.1ᴴ =
          c • pauliStringMat ((x + y).1.1) ((x + y).1.2) := by
      have h := congrArg ((Complex.I ^ β.val)⁻¹ • ·) hprod
      have h' : U.1 * pauliStringMat ((f x).1 + (f y).1) ((f x).2 + (f y).2) * U.1ᴴ =
          c • pauliStringMat (x.1.1 + y.1.1) (x.1.2 + y.1.2) := by
        simpa only [smul_smul, inv_mul_cancel₀ hIβ_ne, one_smul, c] using h
      exact h'
    have hct : star c = c := by
      have h1' := congrArg Matrix.conjTranspose hconj
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        pauliStringMat_conjTranspose, Matrix.conjTranspose_smul, ← Matrix.mul_assoc] at h1'
      rw [hconj] at h1'
      have htr := congrArg (fun M ↦
        (pauliStringMat ((x + y).1.1) ((x + y).1.2) * M).trace) h1'
      simp only [Matrix.mul_smul, pauliStringMat_mul_self, Matrix.trace_smul, Matrix.trace_one,
        smul_eq_mul] at htr
      have h2ne : (Fintype.card (Fin n → Bool) : ℂ) ≠ 0 := by simp
      exact mul_right_cancel₀ h2ne htr.symm
    have hnormc : ‖c‖ = 1 := by
      have hs1n : ‖s₁‖ = 1 := by rcases hs₁ with rfl | rfl <;> simp
      have hs2n : ‖s₂‖ = 1 := by rcases hs₂ with rfl | rfl <;> simp
      simp [c, hs1n, hs2n]
    have hc_im : c.im = 0 := by
      have hi := congrArg Complex.im hct
      simp only [Complex.star_def, Complex.conj_im] at hi; linarith
    have hc_re2 : c.re ^ 2 = 1 := by
      have hn : Complex.normSq c = 1 := by rw [Complex.normSq_eq_norm_sq, hnormc, one_pow]
      rw [Complex.normSq_apply, hc_im] at hn; nlinarith
    have hc_pm : c = 1 ∨ c = -1 := by
      have hfac : (c.re - 1) * (c.re + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hfac with hr | hr
      · exact Or.inl (Complex.ext (by simp; linarith) (by simp [hc_im]))
      · exact Or.inr (Complex.ext (by simp; linarith) (by simp [hc_im]))
    exact pauliLabel_conj_unique U hs₃ hc_pm h₃ hconj
  have hf_inj : Function.Injective
      (fun x : genStabSubspace U ↦ (⟨f x, hf_mem x⟩ : genStabSubspace U⁻¹)) := by
    intro x y hxy
    have hfeq : f x = f y := congrArg Subtype.val hxy
    obtain ⟨s₁, hs₁, h₁⟩ := hf_conj x
    obtain ⟨s₂, hs₂, h₂⟩ := hf_conj y
    rw [hfeq] at h₁
    have hsm : s₁ • pauliStringMat x.1.1 x.1.2 = s₂ • pauliStringMat y.1.1 y.1.2 := h₁.symm.trans h₂
    have htr := congrArg (fun M ↦ (pauliStringMat x.1.1 x.1.2 * M).trace) hsm
    simp only [Matrix.mul_smul, pauliStringMat_mul_self, Matrix.trace_smul, Matrix.trace_one,
      trace_pauliStringMat_mul, smul_eq_mul] at htr
    by_contra hne
    have hne' : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
    rw [ite_eq_right hne', mul_zero] at htr
    have hs1_ne : s₁ ≠ 0 := by rcases hs₁ with rfl | rfl <;> norm_num
    have h2ne : (Fintype.card (Fin n → Bool) : ℂ) ≠ 0 := by simp
    exact mul_ne_zero hs1_ne h2ne htr
  have hf_surj : Function.Surjective (fun x : genStabSubspace U ↦
      (⟨f x, hf_mem x⟩ : genStabSubspace U⁻¹)) := by
    rintro ⟨b, ⟨a, hab⟩⟩
    obtain ⟨s, hs, hconj_inv⟩ := (norm_unitaryPauliFn_eq_one_iff U⁻¹ b a).mp hab
    obtain ⟨s', hs', hconj⟩ := (hconj_iff a b).mp ⟨s, hs, hconj_inv⟩
    have ha_mem : a ∈ genStabSubspace U :=
      ⟨b, (norm_unitaryPauliFn_eq_one_iff U a b).mpr ⟨s', hs', hconj⟩⟩
    refine ⟨⟨a, ha_mem⟩, Subtype.ext ?_⟩
    obtain ⟨s₀, hs₀, h₀⟩ := hf_conj ⟨a, ha_mem⟩
    exact pauliLabel_conj_unique U hs₀ hs' h₀ hconj
  let φ : genStabSubspace U ≃ₗ[ZMod 2] genStabSubspace U⁻¹ :=
    LinearEquiv.ofBijective
      { toFun := fun x ↦ ⟨f x, hf_mem x⟩
        map_add' := fun x y ↦ Subtype.ext (hf_add x y)
        map_smul' := fun r x ↦ by
          rcases zmod2_cases_sn r with rfl | rfl
          · simp only [zero_smul, RingHom.id_apply]
            apply Subtype.ext
            obtain ⟨s₀, hs₀, h₀⟩ := hf_conj 0
            exact pauliLabel_conj_unique U hs₀ (Or.inl rfl) h₀
              (by change U.1 * pauliStringMat 0 0 * U.1ᴴ = (1 : ℂ) • pauliStringMat 0 0
                  rw [pauliStringMat_zero, Matrix.mul_one, one_smul, u_mul_ct])
          · simp }
      ⟨hf_inj, hf_surj⟩
  exact φ.finrank_eq.symm

/-- **Subadditivity of unitary stabilizer nullity**: `ν(U * V) ≤ ν(U) + ν(V)`. -/
theorem unitaryStabilizerNullity_mul_le {n : ℕ} (U V : unitaryGroup (Fin n → Bool) ℂ) :
    unitaryStabilizerNullity (U * V) ≤
      unitaryStabilizerNullity U + unitaryStabilizerNullity V := by
  let S_V := genStabSubspace V
  let S'_U := genStabSubspace U⁻¹
  let W : Submodule (ZMod 2) (PauliLabel n) := S_V ⊓ S'_U
  -- For `w ∈ W`, `U P_w Uᴴ = ± P_{ψ(w)}` defines an injective `ZMod 2`-linear map `W → S_{UV}`!
  have hmap : ∀ w : W, ∃ a : PauliLabel n, a ∈ genStabSubspace (U * V) ∧
      ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
        U.1 * pauliStringMat w.1.1 w.1.2 * U.1ᴴ = s • pauliStringMat a.1 a.2 := by
    rintro ⟨w, hwV, hwU⟩
    obtain ⟨b, hbV⟩ := hwV
    obtain ⟨sV, hsV, hconjV⟩ := (norm_unitaryPauliFn_eq_one_iff V w b).mp hbV
    obtain ⟨a, haU⟩ := hwU
    obtain ⟨sU, hsU, hconjUinv⟩ := (norm_unitaryPauliFn_eq_one_iff U⁻¹ w a).mp haU
    have hconjU : U.1 * pauliStringMat w.1 w.2 * U.1ᴴ = sU • pauliStringMat a.1 a.2 := by
      have h1 := congrArg (fun M ↦ U.1 * M * U.1ᴴ) hconjUinv
      rw [u_inv_val, Matrix.conjTranspose_conjTranspose] at h1
      have hU2 : U.1 * U.1ᴴ = 1 := u_mul_ct U
      have hL : U.1 * (U.1ᴴ * pauliStringMat a.1 a.2 * U.1) * U.1ᴴ = pauliStringMat a.1 a.2 := by
        calc _ = (U.1 * U.1ᴴ) * pauliStringMat a.1 a.2 * (U.1 * U.1ᴴ) := by
              simp only [Matrix.mul_assoc]
          _ = pauliStringMat a.1 a.2 := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
      rw [hL, Matrix.mul_smul, Matrix.smul_mul] at h1
      have h2 := congrArg (sU • ·) h1
      rw [smul_smul, show sU * sU = 1 by rcases hsU with rfl | rfl <;> norm_num, one_smul] at h2
      exact h2.symm
    have hUV : (U * V).1 * pauliStringMat b.1 b.2 * (U * V).1ᴴ =
        (sV * sU) • pauliStringMat a.1 a.2 := by
      calc (U * V).1 * pauliStringMat b.1 b.2 * (U * V).1ᴴ
          = U.1 * (V.1 * pauliStringMat b.1 b.2 * V.1ᴴ) * U.1ᴴ := by
            simp only [Submonoid.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = sV • (U.1 * pauliStringMat w.1 w.2 * U.1ᴴ) := by
            rw [hconjV, Matrix.mul_smul, Matrix.smul_mul]
        _ = (sV * sU) • pauliStringMat a.1 a.2 := by rw [hconjU, smul_smul]
    have hsVU : sV * sU = 1 ∨ sV * sU = -1 := by
      rcases hsV with rfl | rfl <;> rcases hsU with rfl | rfl <;> norm_num
    exact ⟨a, ⟨b, (norm_unitaryPauliFn_eq_one_iff (U * V) a b).mpr ⟨sV * sU, hsVU, hUV⟩⟩,
      sU, hsU, hconjU⟩
  choose ψ hψ_mem hψ_conj using hmap
  have hψ_add : ∀ x y : W, ψ (x + y) = ψ x + ψ y := by
    intro x y
    obtain ⟨s₁, hs₁, h₁⟩ := hψ_conj x
    obtain ⟨s₂, hs₂, h₂⟩ := hψ_conj y
    obtain ⟨s₃, hs₃, h₃⟩ := hψ_conj (x + y)
    obtain ⟨α, hmulW⟩ := pauliStringMat_mul x.1 y.1
    obtain ⟨β, hmulA⟩ := pauliStringMat_mul (ψ x) (ψ y)
    have hU1 : U.1ᴴ * U.1 = 1 := u_ct_mul U
    have hprod :
        U.1 * (pauliStringMat x.1.1 x.1.2 * pauliStringMat y.1.1 y.1.2) * U.1ᴴ =
          (s₁ * s₂) • (pauliStringMat (ψ x).1 (ψ x).2 * pauliStringMat (ψ y).1 (ψ y).2) := by
      calc U.1 * (pauliStringMat x.1.1 x.1.2 * pauliStringMat y.1.1 y.1.2) * U.1ᴴ
          = (U.1 * pauliStringMat x.1.1 x.1.2 * U.1ᴴ) *
              (U.1 * pauliStringMat y.1.1 y.1.2 * U.1ᴴ) := by
            calc _ = U.1 * pauliStringMat x.1.1 x.1.2 * (U.1ᴴ * U.1) *
                      pauliStringMat y.1.1 y.1.2 * U.1ᴴ := by
                    rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
              _ = _ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h₁, h₂, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hmulW, hmulA, Matrix.mul_smul, Matrix.smul_mul, smul_smul] at hprod
    let c : ℂ := (Complex.I ^ α.val)⁻¹ * (s₁ * s₂ * Complex.I ^ β.val)
    have hIα_ne : (Complex.I : ℂ) ^ α.val ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    have hconj :
        U.1 * pauliStringMat ((x + y).1.1) ((x + y).1.2) * U.1ᴴ =
          c • pauliStringMat ((ψ x + ψ y).1) ((ψ x + ψ y).2) := by
      have h := congrArg ((Complex.I ^ α.val)⁻¹ • ·) hprod
      have h' : U.1 * pauliStringMat (x.1.1 + y.1.1) (x.1.2 + y.1.2) * U.1ᴴ =
          c • pauliStringMat ((ψ x).1 + (ψ y).1) ((ψ x).2 + (ψ y).2) := by
        simpa only [smul_smul, inv_mul_cancel₀ hIα_ne, one_smul, c] using h
      exact h'
    have hsm : s₃ • pauliStringMat (ψ (x + y)).1 (ψ (x + y)).2 =
        c • pauliStringMat (ψ x + ψ y).1 (ψ x + ψ y).2 := h₃.symm.trans hconj
    have htr := congrArg (fun M ↦ (pauliStringMat (ψ (x + y)).1 (ψ (x + y)).2 * M).trace) hsm
    simp only [Matrix.mul_smul, pauliStringMat_mul_self, Matrix.trace_smul, Matrix.trace_one,
      trace_pauliStringMat_mul, smul_eq_mul] at htr
    by_contra hne
    rw [ite_eq_right hne, mul_zero] at htr
    have hs3_ne : s₃ ≠ 0 := by rcases hs₃ with rfl | rfl <;> norm_num
    have h2ne : (Fintype.card (Fin n → Bool) : ℂ) ≠ 0 := by simp
    exact mul_ne_zero hs3_ne h2ne htr
  have hψ_inj : Function.Injective (fun w : W ↦ (⟨ψ w, hψ_mem w⟩ : genStabSubspace (U * V))) := by
    intro x y hxy
    have hEq : ψ x = ψ y := congrArg Subtype.val hxy
    obtain ⟨s₁, hs₁, h₁⟩ := hψ_conj x
    obtain ⟨s₂, hs₂, h₂⟩ := hψ_conj y
    rw [hEq] at h₁
    exact Subtype.ext (pauliLabel_conj_unique U hs₁ hs₂ h₁ h₂)
  let φ : W →ₗ[ZMod 2] genStabSubspace (U * V) :=
    { toFun := fun w ↦ ⟨ψ w, hψ_mem w⟩
      map_add' := fun x y ↦ Subtype.ext (hψ_add x y)
      map_smul' := fun r w ↦ by
        rcases zmod2_cases_sn r with rfl | rfl
        · simp only [zero_smul, RingHom.id_apply]
          apply Subtype.ext
          obtain ⟨s₀, hs₀, h₀⟩ := hψ_conj 0
          have hzero : U.1 * pauliStringMat 0 0 * U.1ᴴ = (1 : ℂ) • pauliStringMat 0 0 := by
            rw [pauliStringMat_zero, Matrix.mul_one, one_smul, u_mul_ct]
          have hsm : s₀ • pauliStringMat (ψ 0).1 (ψ 0).2 = (1 : ℂ) • pauliStringMat 0 0 :=
            h₀.symm.trans hzero
          have htr := congrArg (fun M ↦ (pauliStringMat (ψ 0).1 (ψ 0).2 * M).trace) hsm
          simp only [Matrix.mul_smul, pauliStringMat_mul_self, Matrix.trace_smul, Matrix.trace_one,
            smul_eq_mul] at htr
          change s₀ * _ = 1 * (pauliStringMat (ψ 0).1 (ψ 0).2 *
            pauliStringMat (0 : PauliLabel n).1 (0 : PauliLabel n).2).trace at htr
          rw [trace_pauliStringMat_mul] at htr
          by_contra hne
          change ψ 0 ≠ 0 at hne
          rw [ite_eq_right hne, mul_zero] at htr
          have hs0_ne : s₀ ≠ 0 := by rcases hs₀ with rfl | rfl <;> norm_num
          have h2ne : (Fintype.card (Fin n → Bool) : ℂ) ≠ 0 := by simp
          exact mul_ne_zero hs0_ne h2ne htr
        · simp }
  have hle_UV : Module.finrank (ZMod 2) W ≤ Module.finrank (ZMod 2) (genStabSubspace (U * V)) :=
    LinearMap.finrank_le_finrank_of_injective (f := φ) hψ_inj
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq S_V S'_U
  have hsup_le :
      Module.finrank (ZMod 2) (S_V ⊔ S'_U : Submodule (ZMod 2) (PauliLabel n)) ≤ 2 * n := by
    simpa only [finrank_pauliLabel] using Submodule.finrank_le (S_V ⊔ S'_U)
  have hinv := finrank_genStabSubspace_inv U
  have hleU := finrank_genStabSubspace_le U
  have hleV := finrank_genStabSubspace_le V
  have hleUV := finrank_genStabSubspace_le (U * V)
  dsimp only [W, S_V, S'_U] at hle_UV hgrass hsup_le
  unfold unitaryStabilizerNullity
  omega

/-- Every Clifford circuit has unitary stabilizer nullity `0`. -/
theorem unitaryStabilizerNullity_clifford {n : ℕ} {C : Circuit n}
    (hC : Circuit.IsOver cliffordGateSet C) :
    unitaryStabilizerNullity C.matrix = 0 := by
  obtain ⟨M, hM⟩ := clifford_symplectic_action hC
  have htop : genStabSubspace C.matrix = ⊤ := by
    rw [eq_top_iff]
    intro a _
    -- Since `M` is invertible, prove `genStabSubspace C.matrix⁻¹ = ⊤` and transfer via `finrank`.
    suffices hinv_top : genStabSubspace C.matrix⁻¹ = ⊤ by
      have hfin : Module.finrank (ZMod 2) (genStabSubspace C.matrix) =
          Module.finrank (ZMod 2) (PauliLabel n) := by
        rw [← finrank_genStabSubspace_inv, hinv_top, finrank_top]
      have hsub := Submodule.eq_top_of_finrank_eq hfin
      rw [hsub]; trivial
    rw [eq_top_iff]
    intro b _
    obtain ⟨c, hc⟩ := hM b.1 b.2
    let a' : PauliLabel n := (M.A *ᵥ b.1 + M.B *ᵥ b.2, M.E *ᵥ b.1 + M.D *ᵥ b.2)
    have hconj : C.matrix.1 * pauliStringMat b.1 b.2 * C.matrix.1ᴴ =
        (c * (Complex.I ^ (∑ q : Fin n, ((b.1 q * b.2 q).val : ZMod 4)).val) *
          (Complex.I ^ (∑ q : Fin n, ((a'.1 q * a'.2 q).val : ZMod 4)).val)⁻¹) •
        pauliStringMat a'.1 a'.2 := by
      rw [pauliStringMat_eq_smul_pauliXZ b.1 b.2, pauliStringMat_eq_smul_pauliXZ a'.1 a'.2,
        Matrix.mul_smul, Matrix.smul_mul]
      have hCinv : C.matrix.1ᴴ = (C.matrix⁻¹).1 := rfl
      rw [hCinv, hc, smul_smul, smul_smul]
      congr 1
      have hI_ne : (Complex.I : ℂ) ^ (∑ q : Fin n, ((a'.1 q * a'.2 q).val : ZMod 4)).val ≠ 0 :=
        pow_ne_zero _ Complex.I_ne_zero
      field_simp [hI_ne]
    set s := c * (Complex.I ^ (∑ q : Fin n, ((b.1 q * b.2 q).val : ZMod 4)).val) *
      (Complex.I ^ (∑ q : Fin n, ((a'.1 q * a'.2 q).val : ZMod 4)).val)⁻¹
    -- `s` is real and has norm `1` (both sides are Hermitian unitary), so `s = ± 1`!
    have hs_real : star s = s := by
      have h1 := congrArg Matrix.conjTranspose hconj
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        pauliStringMat_conjTranspose, Matrix.conjTranspose_smul, ← Matrix.mul_assoc] at h1
      rw [hconj] at h1
      have htr := congrArg (fun X ↦ (pauliStringMat a'.1 a'.2 * X).trace) h1
      simp only [Matrix.mul_smul, pauliStringMat_mul_self, Matrix.trace_smul, Matrix.trace_one,
        smul_eq_mul] at htr
      have h2ne : (Fintype.card (Fin n → Bool) : ℂ) ≠ 0 := by simp
      exact mul_right_cancel₀ h2ne htr.symm
    have hs_sq : s * s = 1 := by
      have h1 := congrArg (fun X ↦ X * X) hconj
      have hU1 : C.matrix.1ᴴ * C.matrix.1 = 1 := u_ct_mul C.matrix
      have hU2 : C.matrix.1 * C.matrix.1ᴴ = 1 := u_mul_ct C.matrix
      have hL : (C.matrix.1 * pauliStringMat b.1 b.2 * C.matrix.1ᴴ) *
          (C.matrix.1 * pauliStringMat b.1 b.2 * C.matrix.1ᴴ) = 1 := by
        calc _ = C.matrix.1 * pauliStringMat b.1 b.2 * (C.matrix.1ᴴ * C.matrix.1) *
                  pauliStringMat b.1 b.2 * C.matrix.1ᴴ := by simp only [Matrix.mul_assoc]
          _ = C.matrix.1 * (pauliStringMat b.1 b.2 * pauliStringMat b.1 b.2) * C.matrix.1ᴴ := by
                rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [pauliStringMat_mul_self, Matrix.mul_one, hU2]
      rw [hL, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliStringMat_mul_self] at h1
      have h00 := congrFun (congrFun h1 (fun _ ↦ false)) (fun _ ↦ false)
      simpa using h00.symm
    have hs_pm : s = 1 ∨ s = -1 := by
      have hfac : (s - 1) * (s + 1) = 0 := by
        calc (s - 1) * (s + 1) = s * s - 1 := by ring
          _ = 0 := by rw [hs_sq, sub_self]
      rcases mul_eq_zero.mp hfac with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    have hconj_inv : (C.matrix⁻¹).1 * pauliStringMat a'.1 a'.2 * (C.matrix⁻¹).1ᴴ =
        s • pauliStringMat b.1 b.2 := by
      have h1 := congrArg (fun X ↦ C.matrix.1ᴴ * X * C.matrix.1) hconj
      have hU1 : C.matrix.1ᴴ * C.matrix.1 = 1 := u_ct_mul C.matrix
      have hL : C.matrix.1ᴴ * (C.matrix.1 * pauliStringMat b.1 b.2 * C.matrix.1ᴴ) * C.matrix.1 =
          pauliStringMat b.1 b.2 := by
        calc _ = (C.matrix.1ᴴ * C.matrix.1) * pauliStringMat b.1 b.2 *
                  (C.matrix.1ᴴ * C.matrix.1) := by simp only [Matrix.mul_assoc]
          _ = pauliStringMat b.1 b.2 := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
      rw [hL, Matrix.mul_smul, Matrix.smul_mul] at h1
      have h2 := congrArg (s • ·) h1
      rw [smul_smul, hs_sq, one_smul] at h2
      simpa only [u_inv_val, Matrix.conjTranspose_conjTranspose] using h2.symm
    exact ⟨a', (norm_unitaryPauliFn_eq_one_iff C.matrix⁻¹ b a').mpr ⟨s, hs_pm, hconj_inv⟩⟩
  unfold unitaryStabilizerNullity
  rw [htop, finrank_top, finrank_pauliLabel, Nat.sub_self]

/-- Any placed Toffoli gate has unitary stabilizer nullity at most `3`. -/
theorem unitaryStabilizerNullity_placedToffoli_le {n : ℕ} (c₁ c₂ t : Fin n)
    (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    unitaryStabilizerNullity (placedToffoli c₁ c₂ t h₁₂ h₁t h₂t).matrix ≤ 3 := by
  let U := (placedToffoli c₁ c₂ t h₁₂ h₁t h₂t).matrix
  -- Every label `(x, z)` with `x c₁ = 0 ∧ x c₂ = 0 ∧ z t = 0` commutes with `placedToffoli`!
  let proj : PauliLabel n →ₗ[ZMod 2] (ZMod 2 × ZMod 2 × ZMod 2) :=
    { toFun := fun p ↦ (p.1 c₁, p.1 c₂, p.2 t)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let K : Submodule (ZMod 2) (PauliLabel n) := LinearMap.ker proj
  have hK_le : K ≤ genStabSubspace U := by
    intro p hp
    have hxc1 : p.1 c₁ = 0 := congrArg Prod.fst hp
    have hxc2 : p.1 c₂ = 0 := congrArg (fun q ↦ q.2.1) hp
    have hzt : p.2 t = 0 := congrArg (fun q ↦ q.2.2) hp
    refine ⟨p, (norm_unitaryPauliFn_eq_one_iff U p p).mpr ⟨1, Or.inl rfl, ?_⟩⟩
    rw [one_smul]
    -- Show `U * P_p = P_p * U`, then right-multiply by `Uᴴ`!
    have hcomm : U.1 * pauliStringMat p.1 p.2 = pauliStringMat p.1 p.2 * U.1 := by
      ext y w
      let fy : Fin n → Bool := Function.update y t (y t ^^ (y c₁ && y c₂))
      let fw : Fin n → Bool := Function.update w t (w t ^^ (w c₁ && w c₂))
      have hU_apply : ∀ a b : Fin n → Bool,
          U.1 a b = if a = Function.update b t (b t ^^ (b c₁ && b c₂)) then 1 else 0 :=
        placedToffoli_matrix_apply c₁ c₂ t h₁₂ h₁t h₂t
      have hinv_f : ∀ a : Fin n → Bool,
          Function.update (Function.update a t (a t ^^ (a c₁ && a c₂))) t
            (Function.update a t (a t ^^ (a c₁ && a c₂)) t ^^
              (Function.update a t (a t ^^ (a c₁ && a c₂)) c₁ &&
                Function.update a t (a t ^^ (a c₁ && a c₂)) c₂)) = a := fun a ↦ by
        funext q; by_cases hqt : q = t
        · subst hqt; simp [h₁t, h₂t]
        · simp [hqt]
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single fy, Finset.sum_eq_single fw]
      · rw [hU_apply y fy, hU_apply fw w, hinv_f y, ite_eq_left rfl, ite_eq_left rfl,
          one_mul, mul_one, pauliStringMat_apply, pauliStringMat_apply]
        have hiff : vecBoolToZMod2 fy = vecBoolToZMod2 w + p.1 ↔
            vecBoolToZMod2 y = vecBoolToZMod2 fw + p.1 := by
          constructor <;> intro heq <;> funext q
          · have hq := congrFun heq q
            by_cases hqt : q = t
            · rw [hqt] at hq ⊢
              have hc1 := congrFun heq c₁
              have hc2 := congrFun heq c₂
              simp only [fy, vecBoolToZMod2_apply, Function.update_of_ne h₁t,
                Function.update_of_ne h₂t, Pi.add_apply, hxc1, hxc2, add_zero] at hc1 hc2
              have hyc1 : y c₁ = w c₁ := boolToZMod2.injective hc1
              have hyc2 : y c₂ = w c₂ := boolToZMod2.injective hc2
              simp only [fy, fw, vecBoolToZMod2_apply, Function.update_self, Pi.add_apply] at hq ⊢
              rw [hyc1, hyc2] at hq
              cases hy : y t <;> cases hw : w t <;> cases hc1' : w c₁ <;> cases hc2' : w c₂ <;>
                rcases zmod2_cases_sn (p.1 t) with hp | hp <;>
                simp_all [boolToZMod2_apply, show (1 + 1 : ZMod 2) = 0 from rfl]
            · simp only [fy, fw, vecBoolToZMod2_apply, Function.update_of_ne hqt,
                Pi.add_apply] at hq ⊢
              exact hq
          · have hq := congrFun heq q
            by_cases hqt : q = t
            · rw [hqt] at hq ⊢
              have hc1 := congrFun heq c₁
              have hc2 := congrFun heq c₂
              simp only [fw, vecBoolToZMod2_apply, Function.update_of_ne h₁t,
                Function.update_of_ne h₂t, Pi.add_apply, hxc1, hxc2, add_zero] at hc1 hc2
              have hyc1 : y c₁ = w c₁ := boolToZMod2.injective hc1
              have hyc2 : y c₂ = w c₂ := boolToZMod2.injective hc2
              simp only [fy, fw, vecBoolToZMod2_apply, Function.update_self, Pi.add_apply] at hq ⊢
              rw [hyc1, hyc2]
              cases hy : y t <;> cases hw : w t <;> cases hc1' : w c₁ <;> cases hc2' : w c₂ <;>
                rcases zmod2_cases_sn (p.1 t) with hp | hp <;>
                simp_all [boolToZMod2_apply, show (1 + 1 : ZMod 2) = 0 from rfl]
            · simp only [fy, fw, vecBoolToZMod2_apply, Function.update_of_ne hqt,
                Pi.add_apply] at hq ⊢
              exact hq
        rw [if_congr hiff rfl rfl]
        split_ifs
        · congr 1
          refine Finset.prod_congr rfl fun q _ ↦ ?_
          by_cases hqt : q = t
          · subst hqt; simp [hzt]
          · simp [fw, Function.update_of_ne hqt]
        · rfl
      · intro z _ hz; rw [hU_apply z w, ite_eq_right hz, mul_zero]
      · intro h; exact absurd (Finset.mem_univ fw) h
      · intro z _ hz
        have hne : y ≠ Function.update z t (z t ^^ (z c₁ && z c₂)) := fun h ↦ hz (by
          rw [← hinv_f z]; simp only [fy, h])
        rw [hU_apply y z, ite_eq_right hne, zero_mul]
      · intro h; exact absurd (Finset.mem_univ fy) h
    rw [hcomm, Matrix.mul_assoc, u_mul_ct, Matrix.mul_one]
  -- By rank-nullity, `finrank K ≥ 2n - 3`.
  have hrn := LinearMap.finrank_range_add_finrank_ker proj
  have hr_le : Module.finrank (ZMod 2) (LinearMap.range proj) ≤ 3 := by
    calc Module.finrank (ZMod 2) (LinearMap.range proj)
        ≤ Module.finrank (ZMod 2) (ZMod 2 × ZMod 2 × ZMod 2) := Submodule.finrank_le _
      _ = 3 := by simp [Module.finrank_prod]
  have hK_fin : Module.finrank (ZMod 2) K ≤ Module.finrank (ZMod 2) (genStabSubspace U) :=
    Submodule.finrank_mono hK_le
  have htot : Module.finrank (ZMod 2) (PauliLabel n) = 2 * n := finrank_pauliLabel n
  dsimp only [K] at hK_fin
  unfold unitaryStabilizerNullity
  change 2 * n - Module.finrank (ZMod 2) (genStabSubspace U) ≤ 3
  omega

/-- **Clean-ancilla monotonicity of unitary stabilizer nullity**: if `W` implements `U` using `a`
clean ancillas (`|x⟩|0^a⟩ ↦ (U|x⟩)|0^a⟩`), then `ν(U) ≤ ν(W)`. -/
theorem unitaryStabilizerNullity_le_of_cleanAncillas {m a : ℕ}
    {W : unitaryGroup (Fin (m + a) → Bool) ℂ} {U : unitaryGroup (Fin m → Bool) ℂ}
    (himpl : ImplementsWithCleanAncillas W U) :
    unitaryStabilizerNullity U ≤ unitaryStabilizerNullity W := by
  let S_W := genStabSubspace W
  -- Restrict to `K₁ = { p ∈ S_W | ∀ j : Fin a, p.1 (ancEmb m a j) = 0 }` (codimension `≤ a`).
  let projX : S_W →ₗ[ZMod 2] (Fin a → ZMod 2) :=
    { toFun := fun p j ↦ p.1.1 (ancEmb m a j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let K₁ : Submodule (ZMod 2) S_W := LinearMap.ker projX
  -- Project `K₁` to main-register Pauli labels `(p.1 ∘ mainEmb, p.2 ∘ mainEmb)`!
  let projMain : K₁ →ₗ[ZMod 2] PauliLabel m :=
    { toFun := fun p ↦ (fun i ↦ p.1.1.1 (mainEmb m a i), fun i ↦ p.1.1.2 (mainEmb m a i))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  -- Key step: `projMain` maps `K₁` into `genStabSubspace U`!
  have hrange_le : LinearMap.range projMain ≤ genStabSubspace U := by
    rintro pM ⟨⟨⟨p, hpW⟩, hpX⟩, rfl⟩
    obtain ⟨q, hq⟩ := hpW
    obtain ⟨s, hs, hconj⟩ := (norm_unitaryPauliFn_eq_one_iff W p q).mp hq
    have hp_ancX : ∀ j : Fin a, p.1 (ancEmb m a j) = 0 := fun j ↦ congrFun hpX j
    -- Define `pad0 : (Fin m → Bool) → (Fin (m + a) → Bool)` setting ancillas to `false`.
    let pad0 : (Fin m → Bool) → (Fin (m + a) → Bool) :=
      fun x k ↦ if h : k.1 < m then x ⟨k.1, h⟩ else false
    have hpad_main (x : Fin m → Bool) (i : Fin m) : pad0 x (mainEmb m a i) = x i := by
      simp [pad0, i.2]
    have hpad_anc (x : Fin m → Bool) (j : Fin a) : pad0 x (ancEmb m a j) = false := by
      have h : ¬(m + j.1 < m) := by omega
      simp [pad0, h]
    -- `himpl` gives `W.1 z (pad0 x) = if anc z = 0 then U (main z) x else 0`.
    have hW_pad : ∀ (z : Fin (m + a) → Bool) (x : Fin m → Bool),
        W.1 z (pad0 x) =
          if (∀ j : Fin a, z (ancEmb m a j) = false) then U.1 (fun i ↦ z (mainEmb m a i)) x
          else 0 := fun z x ↦ by
      have h := himpl z (pad0 x) (hpad_anc x)
      have hmx : pad0 x ∘ mainEmb m a = x := funext (hpad_main x)
      rwa [hmx] at h
    -- Show `q.1 (ancEmb m a j) = 0` AND `U P_{q_main} Uᴴ = ± P_{p_main}` by evaluating
    -- `W P_q = s • P_p W` at column `pad0 x`!
    have hWq : W.1 * pauliStringMat q.1 q.2 = s • (pauliStringMat p.1 p.2 * W.1) := by
      have h1 := congrArg (· * W.1) hconj
      simpa only [Matrix.mul_assoc, u_ct_mul, Matrix.mul_one, Matrix.smul_mul] using h1
    have hq_ancX : ∀ j : Fin a, q.1 (ancEmb m a j) = 0 := by
      let x0 : Fin m → Bool := fun _ ↦ false
      let y0 : Fin (m + a) → Bool := vecBoolToZMod2.symm q.1
      have hy0 : vecBoolToZMod2 y0 = vecBoolToZMod2 (pad0 x0) + q.1 := by
        funext k; simp only [y0, Equiv.apply_symm_apply, Pi.add_apply]
        have hx0 : vecBoolToZMod2 (pad0 x0) k = 0 := by
          have hk0 : pad0 x0 k = false := by simp [pad0, x0]
          simp [boolToZMod2_apply, hk0]
        rw [hx0, zero_add]
      have hPq_col : ∀ z : Fin (m + a) → Bool,
          (W.1ᴴ * (pauliStringMat p.1 p.2 * W.1)) z (pad0 x0) =
            s • pauliStringMat q.1 q.2 z (pad0 x0) := by
        intro z
        have h1 : W.1ᴴ * (W.1 * pauliStringMat q.1 q.2) =
            W.1ᴴ * (s • (pauliStringMat p.1 p.2 * W.1)) := congrArg (W.1ᴴ * ·) hWq
        rw [← Matrix.mul_assoc, u_ct_mul, Matrix.one_mul, Matrix.mul_smul] at h1
        have h2 := congrArg (s • ·) h1
        rw [smul_smul, show s * s = 1 by rcases hs with rfl | rfl <;> norm_num, one_smul] at h2
        have h3 := congrFun (congrFun h2 z) (pad0 x0)
        simpa only [Matrix.smul_apply, smul_eq_mul] using h3.symm
      have hWh_pad : ∀ (z : Fin (m + a) → Bool) (v : Fin m → Bool),
          W.1ᴴ z (pad0 v) =
            if (∀ j : Fin a, z (ancEmb m a j) = false) then U.1ᴴ (fun i ↦ z (mainEmb m a i)) v
            else 0 := by
        intro z v
        by_cases hz : ∀ j : Fin a, z (ancEmb m a j) = false
        · rw [ite_eq_left hz]
          have hzeq : z = pad0 (fun i ↦ z (mainEmb m a i)) := by
            funext k
            by_cases hk : k.1 < m
            · simp only [pad0, dite_eq_left hk]; rfl
            · have hk' : k = ancEmb m a ⟨k.1 - m, by omega⟩ := Fin.ext (by simp; omega)
              rw [hk', hz]
              exact (hpad_anc (fun i ↦ z (mainEmb m a i)) ⟨k.1 - m, by omega⟩).symm
          rw [Matrix.conjTranspose_apply, hzeq]
          change star (W.1 (pad0 v) (pad0 (fun i ↦ z (mainEmb m a i)))) = _
          rw [hW_pad (pad0 v) (fun i ↦ z (mainEmb m a i)), ite_eq_left (hpad_anc v)]
          simp [hpad_main, Matrix.conjTranspose_apply]
        · rw [ite_eq_right hz]
          have hcol_norm : ∑ u : Fin (m + a) → Bool, ‖W.1ᴴ u (pad0 v)‖ ^ 2 = 1 := by
            have h1 := congrFun (congrFun (u_mul_ct W) (pad0 v)) (pad0 v)
            rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
            have hre := congrArg Complex.re h1
            have hterm : ∀ u : Fin (m + a) → Bool,
                (W.1 (pad0 v) u * W.1ᴴ u (pad0 v)).re = ‖W.1ᴴ u (pad0 v)‖ ^ 2 := fun u ↦ by
              have hstar : W.1 (pad0 v) u = (starRingEnd ℂ) (W.1ᴴ u (pad0 v)) := by
                simp [Matrix.conjTranspose_apply]
              rw [hstar, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
            rw [Complex.re_sum] at hre
            simpa only [hterm, Complex.one_re] using hre
          have hmain_norm : ∑ y : Fin m → Bool, ‖W.1ᴴ (pad0 y) (pad0 v)‖ ^ 2 = 1 := by
            have heq : ∀ y : Fin m → Bool, W.1ᴴ (pad0 y) (pad0 v) = U.1ᴴ y v := fun y ↦ by
              rw [Matrix.conjTranspose_apply, hW_pad, ite_eq_left (hpad_anc v)]
              simp [hpad_main, Matrix.conjTranspose_apply]
            simp_rw [heq]
            have h1 := congrFun (congrFun (u_mul_ct U) v) v
            rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
            have hre := congrArg Complex.re h1
            have hterm : ∀ y : Fin m → Bool,
                (U.1 v y * U.1ᴴ y v).re = ‖U.1ᴴ y v‖ ^ 2 := fun y ↦ by
              have hstar : U.1 v y = (starRingEnd ℂ) (U.1ᴴ y v) := by
                simp [Matrix.conjTranspose_apply]
              rw [hstar, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
            rw [Complex.re_sum] at hre
            simpa only [hterm, Complex.one_re] using hre
          have hpad_inj : Function.Injective pad0 := fun y₁ y₂ h ↦ funext fun i ↦ by
            simpa [hpad_main] using congrFun h (mainEmb m a i)
          have hsub_sum : ∑ u ∈ Finset.univ.image pad0, ‖W.1ᴴ u (pad0 v)‖ ^ 2 = 1 := by
            rw [Finset.sum_image (fun _ _ _ _ h ↦ hpad_inj h)]; exact hmain_norm
          have hz_not : z ∉ Finset.univ.image pad0 := by
            simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
            intro y hy; exact hz (fun j ↦ by rw [← hy, hpad_anc])
          have hcomp : ∑ u ∈ Finset.univ \ Finset.univ.image pad0, ‖W.1ᴴ u (pad0 v)‖ ^ 2 = 0 := by
            have hs := Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image pad0))
              (f := fun u ↦ ‖W.1ᴴ u (pad0 v)‖ ^ 2)
            linarith
          have hz0 : ‖W.1ᴴ z (pad0 v)‖ ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hcomp z
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz_not⟩)
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz0)
      by_contra hnot
      push Not at hnot
      obtain ⟨j₀, hj₀⟩ := hnot
      have hy0_anc : ¬∀ j : Fin a, y0 (ancEmb m a j) = false := by
        intro hall
        have hval := congrFun hy0 (ancEmb m a j₀)
        simp only [Pi.add_apply] at hval
        have hfalse : vecBoolToZMod2 y0 (ancEmb m a j₀) = 0 := by
          simp [boolToZMod2_apply, hall j₀]
        have h0 : vecBoolToZMod2 (pad0 x0) (ancEmb m a j₀) = 0 := by
          simp [boolToZMod2_apply, hpad_anc]
        rw [hfalse, h0, zero_add] at hval
        exact hj₀ hval.symm
      have hLHS0 : (W.1ᴴ * (pauliStringMat p.1 p.2 * W.1)) y0 (pad0 x0) = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        by_cases hu : ∀ j : Fin a, u (ancEmb m a j) = false
        · have hueq : u = pad0 (fun i ↦ u (mainEmb m a i)) := by
            funext k; by_cases hk : k.1 < m
            · simp only [pad0, dite_eq_left hk]; rfl
            · have hk' : k = ancEmb m a ⟨k.1 - m, by omega⟩ := Fin.ext (by simp; omega)
              rw [hk', hu]
              exact (hpad_anc (fun i ↦ u (mainEmb m a i)) ⟨k.1 - m, by omega⟩).symm
          rw [hueq]
          rw [hWh_pad y0 (fun i ↦ u (mainEmb m a i)), ite_eq_right hy0_anc, zero_mul]
        · have hPW0 : (pauliStringMat p.1 p.2 * W.1) u (pad0 x0) = 0 := by
            rw [Matrix.mul_apply]
            refine Finset.sum_eq_zero fun v _ ↦ ?_
            by_cases hv : ∀ j : Fin a, v (ancEmb m a j) = false
            · have hne : vecBoolToZMod2 u ≠ vecBoolToZMod2 v + p.1 := by
                intro heq; apply hu; intro j
                have hj := congrFun heq (ancEmb m a j)
                simp only [Pi.add_apply, hp_ancX j, add_zero] at hj
                exact (boolToZMod2.injective hj).trans (hv j)
              rw [pauliStringMat_apply, ite_eq_right hne, zero_mul]
            · rw [hW_pad, ite_eq_right hv, mul_zero]
          rw [hPW0, mul_zero]
      have hRHS_ne : s • pauliStringMat q.1 q.2 y0 (pad0 x0) ≠ 0 := by
        rw [pauliStringMat_apply, ite_eq_left hy0, smul_eq_mul]
        have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
        have hI_ne : (Complex.I : ℂ) ^ (∑ k, ((q.1 k * q.2 k).val : ZMod 4)).val ≠ 0 :=
          pow_ne_zero _ Complex.I_ne_zero
        have hprod_ne : (∏ k, (-1 : ℂ) ^ (q.2 k * vecBoolToZMod2 (pad0 x0) k).val) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (by norm_num)
        exact mul_ne_zero hs_ne (mul_ne_zero hI_ne hprod_ne)
      exact hRHS_ne ((hPq_col y0).symm.trans hLHS0)
    -- Now both `p` and `q` have `x_anc = 0`! Restrict `W P_q = s • P_p W` to `(pad0 y, pad0 x)`!
    let qM : PauliLabel m := (fun i ↦ q.1 (mainEmb m a i), fun i ↦ q.2 (mainEmb m a i))
    have hP_restrict : ∀ (r : PauliLabel (m + a)), (∀ j : Fin a, r.1 (ancEmb m a j) = 0) →
        ∀ (u v : Fin m → Bool),
          pauliStringMat r.1 r.2 (pad0 u) (pad0 v) =
            pauliStringMat (fun i ↦ r.1 (mainEmb m a i)) (fun i ↦ r.2 (mainEmb m a i)) u v := by
      intro r hr u v
      rw [pauliStringMat_apply, pauliStringMat_apply]
      have hiff : vecBoolToZMod2 (pad0 u) = vecBoolToZMod2 (pad0 v) + r.1 ↔
          vecBoolToZMod2 u = vecBoolToZMod2 v + (fun i ↦ r.1 (mainEmb m a i)) := by
        constructor
        · intro heq; funext i
          have hi := congrFun heq (mainEmb m a i)
          simp only [Pi.add_apply, vecBoolToZMod2_apply, hpad_main] at hi ⊢
          exact hi
        · intro heq; funext k
          by_cases hk : k.1 < m
          · have hk' : k = mainEmb m a ⟨k.1, hk⟩ := Fin.ext rfl
            rw [hk', Pi.add_apply]
            have hi := congrFun heq ⟨k.1, hk⟩
            simp only [Pi.add_apply, vecBoolToZMod2_apply, hpad_main] at hi ⊢
            exact hi
          · have hk' : k = ancEmb m a ⟨k.1 - m, by omega⟩ := Fin.ext (by simp; omega)
            rw [hk', Pi.add_apply, hr, add_zero]
            simp [hpad_anc]
      rw [if_congr hiff rfl rfl]
      split_ifs
      · congr 1
        · congr 1
          rw [Fin.sum_univ_add]
          have hanc0 : (∑ j : Fin a, ((r.1 (Fin.natAdd m j) * r.2 (Fin.natAdd m j)).val : ZMod 4)) =
              0 := Finset.sum_eq_zero fun j _ ↦ by
            have hj : r.1 (Fin.natAdd m j) = 0 := hr j
            simp [hj]
          rw [hanc0, add_zero]; rfl
        · rw [Fin.prod_univ_add]
          have hanc1 : (∏ j : Fin a, (-1 : ℂ) ^ (r.2 (Fin.natAdd m j) *
              vecBoolToZMod2 (pad0 v) (Fin.natAdd m j)).val) = 1 :=
            Finset.prod_eq_one fun j _ ↦ by
              have hna : Fin.natAdd m j = ancEmb m a j := Fin.ext rfl
              have hv0 : vecBoolToZMod2 (pad0 v) (Fin.natAdd m j) = 0 := by
                rw [hna]; simp [boolToZMod2_apply, hpad_anc v j]
              simp [hv0]
          rw [hanc1, mul_one]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hca : Fin.castAdd a i = mainEmb m a i := Fin.ext rfl
          rw [hca]; simp [hpad_main v i]
      · rfl
    have hU_comm : U.1 * pauliStringMat qM.1 qM.2 =
        s • (pauliStringMat (fun i ↦ p.1 (mainEmb m a i)) (fun i ↦ p.2 (mainEmb m a i)) * U.1) := by
      ext y x
      have hcell := congrFun (congrFun hWq (pad0 y)) (pad0 x)
      rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul] at hcell
      have hLHS : ∑ u : Fin (m + a) → Bool, W.1 (pad0 y) u * pauliStringMat q.1 q.2 u (pad0 x) =
          ∑ v : Fin m → Bool, U.1 y v * pauliStringMat qM.1 qM.2 v x := by
        have hpad_inj : Function.Injective pad0 := fun y₁ y₂ h ↦ funext fun i ↦ by
          simpa [hpad_main] using congrFun h (mainEmb m a i)
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image pad0))]
        · rw [Finset.sum_image (fun _ _ _ _ h ↦ hpad_inj h)]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [hW_pad, ite_eq_left (hpad_anc y), hP_restrict q hq_ancX v x]
          simp [hpad_main, qM]
        · intro u _ hu
          have hanc_ne : ¬∀ j : Fin a, u (ancEmb m a j) = false := by
            intro hall; apply hu; rw [Finset.mem_image]
            refine ⟨fun i ↦ u (mainEmb m a i), Finset.mem_univ _, ?_⟩
            funext k; by_cases hk : k.1 < m
            · simp only [pad0, dite_eq_left hk]; rfl
            · have hk' : k = ancEmb m a ⟨k.1 - m, by omega⟩ := Fin.ext (by simp; omega)
              rw [hk', hall]
              exact hpad_anc (fun i ↦ u (mainEmb m a i)) ⟨k.1 - m, by omega⟩
          have hne : vecBoolToZMod2 u ≠ vecBoolToZMod2 (pad0 x) + q.1 := by
            intro heq; apply hanc_ne; intro j
            have hj := congrFun heq (ancEmb m a j)
            simp only [Pi.add_apply, hq_ancX j, add_zero] at hj
            exact (boolToZMod2.injective hj).trans (hpad_anc x j)
          rw [pauliStringMat_apply, ite_eq_right hne, mul_zero]
      have hRHS : ∑ u : Fin (m + a) → Bool, pauliStringMat p.1 p.2 (pad0 y) u * W.1 u (pad0 x) =
          ∑ v : Fin m → Bool,
            pauliStringMat (fun i ↦ p.1 (mainEmb m a i)) (fun i ↦ p.2 (mainEmb m a i)) y v *
              U.1 v x := by
        have hpad_inj : Function.Injective pad0 := fun y₁ y₂ h ↦ funext fun i ↦ by
          simpa [hpad_main] using congrFun h (mainEmb m a i)
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image pad0))]
        · rw [Finset.sum_image (fun _ _ _ _ h ↦ hpad_inj h)]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [hW_pad, ite_eq_left (hpad_anc v), hP_restrict p hp_ancX y v]
          simp [hpad_main]
        · intro u _ hu
          have hanc_ne : ¬∀ j : Fin a, u (ancEmb m a j) = false := by
            intro hall; apply hu; rw [Finset.mem_image]
            refine ⟨fun i ↦ u (mainEmb m a i), Finset.mem_univ _, ?_⟩
            funext k; by_cases hk : k.1 < m
            · simp only [pad0, dite_eq_left hk]; rfl
            · have hk' : k = ancEmb m a ⟨k.1 - m, by omega⟩ := Fin.ext (by simp; omega)
              rw [hk', hall]
              exact hpad_anc (fun i ↦ u (mainEmb m a i)) ⟨k.1 - m, by omega⟩
          rw [hW_pad, ite_eq_right hanc_ne, mul_zero]
      rw [hLHS, hRHS] at hcell
      simpa [Matrix.mul_apply, Matrix.smul_apply] using hcell
    have hU_conj : U.1 * pauliStringMat qM.1 qM.2 * U.1ᴴ =
        s • pauliStringMat (fun i ↦ p.1 (mainEmb m a i)) (fun i ↦ p.2 (mainEmb m a i)) := by
      calc U.1 * pauliStringMat qM.1 qM.2 * U.1ᴴ
          = (s • (pauliStringMat (fun i ↦ p.1 (mainEmb m a i))
              (fun i ↦ p.2 (mainEmb m a i)) * U.1)) * U.1ᴴ := by rw [hU_comm]
        _ = s • (pauliStringMat (fun i ↦ p.1 (mainEmb m a i))
              (fun i ↦ p.2 (mainEmb m a i)) * (U.1 * U.1ᴴ)) := by
            rw [Matrix.smul_mul, Matrix.mul_assoc]
        _ = _ := by rw [u_mul_ct, Matrix.mul_one]
    exact ⟨qM, (norm_unitaryPauliFn_eq_one_iff U _ qM).mpr ⟨s, hs, hU_conj⟩⟩
  -- Bound `finrank (ker projMain) ≤ a` (only `p.2 ∘ ancEmb` can vary!).
  let kerToAncZ : LinearMap.ker projMain →ₗ[ZMod 2] (Fin a → ZMod 2) :=
    { toFun := fun p j ↦ p.1.1.1.2 (ancEmb m a j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker_inj : Function.Injective kerToAncZ := by
    rintro ⟨⟨⟨⟨px, pz⟩, hW⟩, hpX⟩, hpM⟩ ⟨⟨⟨⟨qx, qz⟩, hW'⟩, hqX⟩, hqM⟩ hEq
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · funext k
      by_cases hk : k.1 < m
      · have hk' : k = mainEmb m a ⟨k.1, hk⟩ := Fin.ext rfl
        rw [hk']
        exact (congrFun (congrArg Prod.fst hpM) ⟨k.1, hk⟩).trans
          (congrFun (congrArg Prod.fst hqM) ⟨k.1, hk⟩).symm
      · have hk' : k = ancEmb m a ⟨k.1 - m, by omega⟩ := Fin.ext (by simp; omega)
        rw [hk']
        exact (congrFun hpX ⟨k.1 - m, by omega⟩).trans (congrFun hqX ⟨k.1 - m, by omega⟩).symm
    · funext k
      by_cases hk : k.1 < m
      · have hk' : k = mainEmb m a ⟨k.1, hk⟩ := Fin.ext rfl
        rw [hk']
        exact (congrFun (congrArg Prod.snd hpM) ⟨k.1, hk⟩).trans
          (congrFun (congrArg Prod.snd hqM) ⟨k.1, hk⟩).symm
      · have hk' : k = ancEmb m a ⟨k.1 - m, by omega⟩ := Fin.ext (by simp; omega)
        rw [hk']; exact congrFun hEq ⟨k.1 - m, by omega⟩
  have hker_le : Module.finrank (ZMod 2) (LinearMap.ker projMain) ≤ a := by
    calc Module.finrank (ZMod 2) (LinearMap.ker projMain)
        ≤ Module.finrank (ZMod 2) (Fin a → ZMod 2) :=
          LinearMap.finrank_le_finrank_of_injective hker_inj
      _ = a := by simp
  have hrx := LinearMap.finrank_range_add_finrank_ker projX
  have hrx_le : Module.finrank (ZMod 2) (LinearMap.range projX) ≤ a := by
    calc Module.finrank (ZMod 2) (LinearMap.range projX)
        ≤ Module.finrank (ZMod 2) (Fin a → ZMod 2) := Submodule.finrank_le _
      _ = a := by simp
  have hrm := LinearMap.finrank_range_add_finrank_ker projMain
  have hrM_le : Module.finrank (ZMod 2) (LinearMap.range projMain) ≤
      Module.finrank (ZMod 2) (genStabSubspace U) := Submodule.finrank_mono hrange_le
  have hleU := finrank_genStabSubspace_le U
  have hleW := finrank_genStabSubspace_le W
  have hK1_eq : Module.finrank (ZMod 2) K₁ = Module.finrank (ZMod 2) (LinearMap.ker projX) := rfl
  have hSW_eq : Module.finrank (ZMod 2) S_W = Module.finrank (ZMod 2) (genStabSubspace W) := rfl
  unfold unitaryStabilizerNullity
  omega

/-- Borrowed-ancilla monotonicity: if `W` implements `U` with `a` borrowed ancillas, then
`ν(U) ≤ ν(W)`. -/
theorem unitaryStabilizerNullity_le_of_borrowedAncillas {m a : ℕ}
    {W : unitaryGroup (Fin (m + a) → Bool) ℂ} {U : unitaryGroup (Fin m → Bool) ℂ}
    (himpl : ImplementsWithBorrowedAncillas W U) :
    unitaryStabilizerNullity U ≤ unitaryStabilizerNullity W := by
  refine unitaryStabilizerNullity_le_of_cleanAncillas fun y x hx ↦ ?_
  rw [himpl, place_apply]
  have hiff : (∀ j : Fin (m + a), (¬∃ i : Fin m, mainEmb m a i = j) → y j = x j) ↔
      (∀ j : Fin a, y (ancEmb m a j) = false) := by
    constructor
    · intro h j
      have hnot : ¬∃ i : Fin m, mainEmb m a i = ancEmb m a j := by
        rintro ⟨i, hi⟩; exact mainEmb_ne_ancEmb m a i j hi
      exact (h (ancEmb m a j) hnot).trans (hx j)
    · intro h j hj
      have hge : m ≤ j.1 := by
        by_contra hlt; push Not at hlt
        exact hj ⟨⟨j.1, hlt⟩, Fin.ext rfl⟩
      have hj' : j = ancEmb m a ⟨j.1 - m, by omega⟩ := Fin.ext (by simp; omega)
      rw [hj', h, hx]
  exact if_congr hiff rfl rfl

/-- **Jiang–Wang (2023) Theorem 13 (`main.tex:562-563`)**: For any Clifford+Toffoli circuit `W`,
`ν(W.matrix) ≤ 3 * toffoliCount W`. -/
theorem unitaryStabilizerNullity_le_three_mul_toffoliCount {n : ℕ} {W : Circuit n}
    (hW : Circuit.IsOver cliffordToffoliGateSet W) :
    unitaryStabilizerNullity W.matrix ≤ 3 * toffoliCount W := by
  induction W with
  | nil =>
    have h0 : unitaryStabilizerNullity (Circuit.matrix ([] : Circuit n)) = 0 :=
      unitaryStabilizerNullity_clifford (isOver_nil _)
    rw [h0]; exact Nat.zero_le _
  | cons g W ih =>
    have hg := hW g List.mem_cons_self
    have hW' : Circuit.IsOver cliffordToffoliGateSet W := fun g' hg' ↦
      hW g' (List.mem_cons_of_mem _ hg')
    have hih := ih hW'
    rw [Circuit.matrix_cons]
    have hsub := unitaryStabilizerNullity_mul_le (Circuit.matrix W) g.matrix
    have hcnt : toffoliCount (g :: W) =
        (by classical exact if ⟨g.arity, g.gate⟩ ∈ toffoliOnlySet then 1 else 0) +
          toffoliCount W := gateCount_cons toffoliOnlySet g W
    rcases hg with hgC | hgT
    · have hnotT : ⟨g.arity, g.gate⟩ ∉ toffoliOnlySet :=
        Set.disjoint_left.mp disjoint_clifford_toffoliOnly hgC
      have h0 : unitaryStabilizerNullity g.matrix = 0 := by
        have h1 : Circuit.matrix [g] = g.matrix := by simp
        rw [← h1]
        exact unitaryStabilizerNullity_clifford (isOver_cons hgC (isOver_nil _))
      classical
      simp only [hnotT, ↓reduceIte, zero_add] at hcnt
      omega
    · simp only [Set.mem_singleton_iff] at hgT
      have hmemT : ⟨g.arity, g.gate⟩ ∈ toffoliOnlySet := mem_toffoliOnlySet_iff.mpr hgT
      obtain ⟨c₁, c₂, t, h₁₂, h₁t, h₂t, rfl⟩ := eq_placedToffoli_of_mem_toffoliOnly hmemT
      have h3 : unitaryStabilizerNullity (placedToffoli c₁ c₂ t h₁₂ h₁t h₂t).matrix ≤ 3 :=
        unitaryStabilizerNullity_placedToffoli_le c₁ c₂ t h₁₂ h₁t h₂t
      classical
      simp only [hmemT, ↓reduceIte] at hcnt
      omega

/-- Clean-ancilla Jiang–Wang Theorem 13: if a Clifford+Toffoli circuit `W` implements `U` using
`a` clean ancillas, then `ν(U) ≤ 3 * toffoliCount W`. -/
theorem unitaryStabilizerNullity_le_three_mul_toffoliCount_clean {m a : ℕ}
    {W : Circuit (m + a)} {U : unitaryGroup (Fin m → Bool) ℂ}
    (hW : Circuit.IsOver cliffordToffoliGateSet W)
    (himpl : ImplementsWithCleanAncillas W.matrix U) :
    unitaryStabilizerNullity U ≤ 3 * toffoliCount W :=
  le_trans (unitaryStabilizerNullity_le_of_cleanAncillas himpl)
    (unitaryStabilizerNullity_le_three_mul_toffoliCount hW)

/-- Borrowed-ancilla Jiang–Wang Theorem 13: if a Clifford+Toffoli circuit `W` implements `U` using
`a` borrowed ancillas, then `ν(U) ≤ 3 * toffoliCount W`. -/
theorem unitaryStabilizerNullity_le_three_mul_toffoliCount_borrowed {m a : ℕ}
    {W : Circuit (m + a)} {U : unitaryGroup (Fin m → Bool) ℂ}
    (hW : Circuit.IsOver cliffordToffoliGateSet W)
    (himpl : ImplementsWithBorrowedAncillas W.matrix U) :
    unitaryStabilizerNullity U ≤ 3 * toffoliCount W :=
  le_trans (unitaryStabilizerNullity_le_of_borrowedAncillas himpl)
    (unitaryStabilizerNullity_le_three_mul_toffoliCount hW)

end Papers.arxiv_2512_24982
