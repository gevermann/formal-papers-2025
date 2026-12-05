module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik J. Gustafson, Henry Lamm, Diyi Liu,
   Edison M. Murairi, Shuchen Zhu, "Synthesis of Single Qutrit Circuits from Clifford+R",
   arXiv:2503.20203, https://arxiv.org/abs/2503.20203, DOI: https://doi.org/10.1103/98q1-3yv8.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_20203.Defs

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Single-Qutrit Clifford+R Gates and Relations (`arXiv:2503.20203`, Section 2)

This module formalizes the qutrit gate properties and algebraic relations from Section 2 of
E. J. Gustafson, H. Lamm, D. Liu, E. M. Murairi, and S. Zhu, *Synthesis of Single Qutrit
Circuits from Clifford+R* (`arXiv:2503.20203`, `main.tex:142, 174-226`):

- Unitarity and determinant identities for `H`, `S`, `R`, `X`, `X_{(0,1)}`, `X_{(1,2)}`,
  `D(a,b,c)`, `R^Z_{(0,1)}(θ)`, and `CSum`.
- Exact Clifford relations `H³ = Hᴴ`, `H⁴ = I`, `X = Hᴴ S H² S² Hᴴ`,
  `D(1,2,1) = X_{(0,1)} S X S X_{(1,2)} S²`, together with the signed relations `H² = -X_{(1,2)}`
  and `H S² H² S Hᴴ = -X_{(0,1)}` (with witnesses distinguishing them from the unsigned swap
  matrices of `main.tex:191-192`).
- Membership of `X`, `D(a,b,c)`, `X_{(0,1)}`, `X_{(1,2)}`, diagonal sign matrices, and all `3 × 3`
  permutation matrices in `cliffordRGroup`, and the forward inclusion
  `cliffordRGroup ≤ unitaryEisensteinLoc` (`main.tex:205-207`).
-/

public section

namespace Papers.arxiv_2503_20203

open scoped Matrix QuadraticAlgebra

/-! ### 1. Unitarity and Determinant Properties -/

/-- `qutritX` is unitary (`main.tex:183`). -/
theorem qutritX_mem_unitaryGroup : qutritX ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.conjTranspose_apply, qutritX_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- `qutritX01` is unitary (`main.tex:191`). -/
theorem qutritX01_mem_unitaryGroup : qutritX01 ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.conjTranspose_apply, qutritX01_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- `qutritX12` is unitary (`main.tex:192`). -/
theorem qutritX12_mem_unitaryGroup : qutritX12 ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.conjTranspose_apply, qutritX12_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- `qutritD a b c` is unitary (`main.tex:187`). -/
theorem qutritD_mem_unitaryGroup (a b c : Fin 3) :
    qutritD a b c ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.conjTranspose_apply, qutritD_apply, Matrix.one_apply]
  have hpow : ∀ k : ℕ, (starRingEnd ℂ) omegaC ^ k * omegaC ^ k = 1 := by
    intro k
    rw [← mul_pow, ← Complex.star_def, star_omegaC, ← pow_succ, omegaC_cube, one_pow]
  fin_cases i <;> fin_cases j <;> simp [hpow]

/-- `qutritRZ01 θ` is unitary (`main.tex:226`). -/
theorem qutritRZ01_mem_unitaryGroup (θ : ℝ) :
    qutritRZ01 θ ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.conjTranspose_apply, qutritRZ01_apply, Matrix.one_apply]
  have hexp1 : (starRingEnd ℂ) (Complex.exp ((θ : ℂ) / 2 * Complex.I)) *
      Complex.exp ((θ : ℂ) / 2 * Complex.I) = 1 := by
    rw [← Complex.exp_conj, map_mul, map_div₀, Complex.conj_ofReal, map_ofNat, Complex.conj_I,
      ← Complex.exp_add]
    have h0 : (θ : ℂ) / 2 * -Complex.I + (θ : ℂ) / 2 * Complex.I = 0 := by ring
    rw [h0, Complex.exp_zero]
  have hexp0 : (starRingEnd ℂ) (Complex.exp (-((θ : ℂ) / 2 * Complex.I))) *
      Complex.exp (-((θ : ℂ) / 2 * Complex.I)) = 1 := by
    rw [← Complex.exp_conj, map_neg, map_mul, map_div₀, Complex.conj_ofReal, map_ofNat,
      Complex.conj_I, ← Complex.exp_add]
    have h0 : -((θ : ℂ) / 2 * -Complex.I) + -((θ : ℂ) / 2 * Complex.I) = 0 := by ring
    rw [h0, Complex.exp_zero]
  fin_cases i <;> fin_cases j <;> simp [hexp0, hexp1]

/-- `det(qutritRZ01 θ) = 1`. -/
theorem qutritRZ01_det (θ : ℝ) : (qutritRZ01 θ).det = 1 := by
  rw [Matrix.det_fin_three]
  simp only [qutritRZ01_apply, ↓reduceIte, Fin.reduceEq, zero_mul, mul_zero, sub_zero, add_zero,
    mul_one]
  rw [← Complex.exp_add]
  have h0 : -((θ / 2 : ℝ) : ℂ) * Complex.I + ((θ / 2 : ℝ) : ℂ) * Complex.I = 0 := by ring
  rw [h0, Complex.exp_zero]

/-- `qutritRZ01 θ` lies in `SU(3)` (`main.tex:224-226`). -/
theorem qutritRZ01_mem_specialUnitaryGroup (θ : ℝ) :
    qutritRZ01 θ ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ :=
  ⟨qutritRZ01_mem_unitaryGroup θ, qutritRZ01_det θ⟩

/-- `det(qutritH) = 1`, so `qutritH ∈ SU(3)` (`main.tex:174`). -/
theorem qutritH_det : qutritH.det = 1 := by
  rw [Matrix.det_fin_three]
  simp only [qutritH_apply, Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, zero_mul, mul_one,
    one_mul, pow_zero, pow_one]
  have hne : chiC ≠ 0 := chiC_ne_zero
  have hchi : chiC = 1 + 2 * omegaC := chiC_eq_one_add_two_mul_omegaC
  have hw := omegaC_sq_add_omegaC_add_one
  have hw4 : omegaC ^ 4 = omegaC := by rw [omegaC_pow_mod_three]; simp
  have hw5 : omegaC ^ 5 = omegaC ^ 2 := by rw [omegaC_pow_mod_three]
  field_simp [hne]
  have hchi3 : chiC ^ 3 = -3 * (1 + 2 * omegaC) := by
    calc chiC ^ 3 = chiC ^ 2 * chiC := by ring
      _ = -3 * (1 + 2 * omegaC) := by rw [chiC_sq, hchi]
  rw [hchi3]
  ring_nf
  simp only [hw4, hw5]
  linear_combination 3 * hw

/-- `qutritH ∈ SU(3)`. -/
theorem qutritH_mem_specialUnitaryGroup : qutritH ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ :=
  ⟨qutritH_mem_unitaryGroup, qutritH_det⟩

/-- `csumGate` is unitary (`main.tex:142`). -/
theorem csumGate_mem_unitaryGroup : csumGate ∈ Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, csumGate_apply, Matrix.one_apply, Prod.mk.injEq]
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp [Fin.sum_univ_three]

/-- `csumGate ^ 3 = 1` (`main.tex:142`). -/
theorem csumGate_pow_three : csumGate ^ 3 = 1 := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [pow_succ, pow_zero, one_mul, Matrix.mul_apply, Fintype.sum_prod_type, csumGate_apply,
    Matrix.one_apply, Prod.mk.injEq]
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp [Fin.sum_univ_three]

/-! ### 2. Clifford Relations (`main.tex:190-197`) -/

private lemma omegaC_pow4 : omegaC ^ 4 = omegaC := by rw [omegaC_pow_mod_three]; simp
private lemma omegaC_pow5 : omegaC ^ 5 = omegaC ^ 2 := by rw [omegaC_pow_mod_three]
private lemma omegaC_pow6 : omegaC ^ 6 = 1 := by rw [omegaC_pow_mod_three]; simp
private lemma omegaC_pow7 : omegaC ^ 7 = omegaC := by rw [omegaC_pow_mod_three]; simp
private lemma omegaC_pow8 : omegaC ^ 8 = omegaC ^ 2 := by rw [omegaC_pow_mod_three]
private lemma omegaC_pow9 : omegaC ^ 9 = 1 := by rw [omegaC_pow_mod_three]; simp
private lemma omegaC_pow10 : omegaC ^ 10 = omegaC := by rw [omegaC_pow_mod_three]; simp
private lemma omegaC_pow11 : omegaC ^ 11 = omegaC ^ 2 := by rw [omegaC_pow_mod_three]
private lemma omegaC_pow12 : omegaC ^ 12 = 1 := by rw [omegaC_pow_mod_three]; simp
private lemma omegaC_pow13 : omegaC ^ 13 = omegaC := by rw [omegaC_pow_mod_three]; simp
private lemma omegaC_pow14 : omegaC ^ 14 = omegaC ^ 2 := by rw [omegaC_pow_mod_three]

/-- `H² = -X_{(1,2)}` (note the global minus sign relative to `main.tex:192`). -/
theorem qutritH_sq_eq_neg_X12 : qutritH ^ 2 = -qutritX12 := by
  ext i j
  rw [sq, Matrix.mul_apply, Fin.sum_univ_three, Matrix.neg_apply]
  simp only [qutritH_apply, qutritX12_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two,
      mul_zero, zero_mul, mul_one, one_mul, pow_zero, pow_one, Fin.reduceEq, false_and,
      and_false, and_self, or_false, false_or, ↓reduceIte, neg_zero] <;>
    field_simp [chiC_ne_zero] <;>
    ring_nf <;>
    (try simp only [omegaC_cube, omegaC_pow4, omegaC_pow6, omegaC_pow8]) <;>
    first
    | linear_combination chiC_sq
    | linear_combination omegaC_sq_add_omegaC_add_one

/-- Witness that `H² ≠ X_{(1,2)}` (compiled-source note for `main.tex:192`). -/
theorem qutritH_sq_ne_X12 : qutritH ^ 2 ≠ qutritX12 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 0) h
  rw [qutritH_sq_eq_neg_X12] at h00
  simp [qutritX12_apply] at h00
  norm_num at h00

/-- `H³ = Hᴴ` (`main.tex:191`). -/
theorem qutritH_pow_three_eq_conjTranspose : qutritH ^ 3 = qutritHᴴ := by
  rw [pow_succ, qutritH_sq_eq_neg_X12]
  ext i j
  rw [Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.conjTranspose_apply]
  simp only [qutritX12_apply, qutritH_apply, star_div₀, star_pow, star_omegaC, star_chiC]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two,
      mul_zero, zero_mul, mul_one, one_mul, pow_zero, pow_one, Fin.reduceEq, false_and,
      and_false, and_self, or_false, false_or, ↓reduceIte, zero_add, add_zero,
      div_neg, ← pow_mul, Nat.reduceMul, omegaC_pow4, omegaC_pow8]

/-- `H⁴ = 1`. -/
theorem qutritH_pow_four : qutritH ^ 4 = 1 := by
  rw [pow_succ, qutritH_pow_three_eq_conjTranspose, ← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp qutritH_mem_unitaryGroup

/-- `H * H ≠ 1`, witnessing that Algorithm 3 line 603 requires `Hᴴ` rather than `H`. -/
theorem qutritH_mul_qutritH_ne_one : qutritH * qutritH ≠ 1 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 0) h
  rw [← sq, qutritH_sq_eq_neg_X12] at h00
  simp [qutritX12_apply] at h00
  norm_num at h00

/-- `H S² H² S Hᴴ = -X_{(0,1)}` (note the global minus sign relative to `main.tex:191`). -/
theorem qutritH_S_word_eq_neg_X01 :
    qutritH * qutritS ^ 2 * qutritH ^ 2 * qutritS * qutritHᴴ = -qutritX01 := by
  have hmid : qutritS ^ 2 * qutritH ^ 2 * qutritS =
      -Matrix.of fun k l : Fin 3 ↦
        if k = 0 ∧ l = 0 then (1 : ℂ)
        else if k = 1 ∧ l = 2 then omegaC ^ 2
        else if k = 2 ∧ l = 1 then omegaC
        else 0 := by
    rw [qutritH_sq_eq_neg_X12]
    ext k l
    simp only [sq, Matrix.mul_neg, Matrix.neg_apply, Matrix.mul_apply,
      Fin.sum_univ_three, qutritS_apply, qutritX12_apply, Matrix.of_apply]
    fin_cases k <;> fin_cases l <;> simp
  have hfull : qutritH * qutritS ^ 2 * qutritH ^ 2 * qutritS * qutritHᴴ =
      qutritH * (qutritS ^ 2 * qutritH ^ 2 * qutritS) * qutritHᴴ := by
    simp only [Matrix.mul_assoc]
  rw [hfull, hmid, Matrix.mul_neg, Matrix.neg_mul]
  congr 1
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply, qutritH_apply,
    Matrix.of_apply, qutritX01_apply, star_div₀, star_pow, star_omegaC, star_chiC]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two,
      mul_zero, zero_mul, mul_one, one_mul, pow_zero, pow_one, Fin.reduceEq, false_and,
      and_false, and_self, or_false, false_or, ↓reduceIte, zero_add, add_zero] <;>
    field_simp [chiC_ne_zero] <;>
    ring_nf <;>
    (try simp only [omegaC_cube, omegaC_pow4, omegaC_pow5, omegaC_pow6, omegaC_pow7, omegaC_pow8,
      omegaC_pow9, omegaC_pow10, omegaC_pow11, omegaC_pow12]) <;>
    first
    | linear_combination -chiC_sq
    | linear_combination -omegaC_sq_add_omegaC_add_one

/-- Witness that `H S² H² S Hᴴ ≠ X_{(0,1)}` (compiled-source note for `main.tex:191`). -/
theorem qutritH_S_word_ne_X01 :
    qutritH * qutritS ^ 2 * qutritH ^ 2 * qutritS * qutritHᴴ ≠ qutritX01 := by
  intro h
  have h22 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 2 2) h
  rw [qutritH_S_word_eq_neg_X01] at h22
  simp [qutritX01_apply] at h22
  norm_num at h22

/-- Exact identity `X = Hᴴ S H² S² Hᴴ` (`main.tex:192`). -/
theorem qutritX_eq_H_S_word :
    qutritX = qutritHᴴ * qutritS * qutritH ^ 2 * qutritS ^ 2 * qutritHᴴ := by
  have hmid : qutritS * qutritH ^ 2 * qutritS ^ 2 =
      -Matrix.of fun k l : Fin 3 ↦
        if k = 0 ∧ l = 0 then (1 : ℂ)
        else if k = 1 ∧ l = 2 then omegaC
        else if k = 2 ∧ l = 1 then omegaC ^ 2
        else 0 := by
    rw [qutritH_sq_eq_neg_X12]
    ext k l
    simp only [sq, Matrix.mul_neg, Matrix.neg_apply, Matrix.mul_apply,
      Fin.sum_univ_three, qutritS_apply, qutritX12_apply, Matrix.of_apply]
    fin_cases k <;> fin_cases l <;> simp
  have hfull : qutritHᴴ * qutritS * qutritH ^ 2 * qutritS ^ 2 * qutritHᴴ =
      qutritHᴴ * (qutritS * qutritH ^ 2 * qutritS ^ 2) * qutritHᴴ := by
    simp only [Matrix.mul_assoc]
  rw [hfull, hmid, Matrix.mul_neg, Matrix.neg_mul]
  ext i j
  rw [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply, qutritH_apply,
    Matrix.of_apply, qutritX_apply, star_div₀, star_pow, star_omegaC, star_chiC]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two,
      mul_zero, zero_mul, mul_one, one_mul, pow_zero, pow_one, Fin.reduceEq, false_and,
      and_false, and_self, or_false, false_or, ↓reduceIte, zero_add, add_zero] <;>
    field_simp [chiC_ne_zero] <;>
    ring_nf <;>
    (try simp only [omegaC_cube, omegaC_pow4, omegaC_pow5, omegaC_pow6, omegaC_pow7, omegaC_pow8,
      omegaC_pow9, omegaC_pow10, omegaC_pow11, omegaC_pow12, omegaC_pow13, omegaC_pow14]) <;>
    first
    | linear_combination chiC_sq
    | linear_combination omegaC_sq_add_omegaC_add_one

/-- Exact identity `D(1, 2, 1) = X_{(0,1)} S X S X_{(1,2)} S²` (`main.tex:196`). -/
theorem qutritD_121_eq_word :
    qutritD 1 2 1 = qutritX01 * qutritS * qutritX * qutritS * qutritX12 * qutritS ^ 2 := by
  ext i j
  simp only [sq, Matrix.mul_apply, Fin.sum_univ_three, qutritD_apply, qutritX01_apply,
    qutritS_apply, qutritX_apply, qutritX12_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_one, Fin.val_two, Fin.reduceEq,
      false_and, and_false, and_self, or_false, false_or, ↓reduceIte, mul_zero, zero_mul,
      mul_one, one_mul, add_zero, zero_add, pow_one]
  ring

/-- The sign cancellations in `(-X_{(0,1)}) S X S (-X_{(1,2)}) S² = D(1, 2, 1)` (`main.tex:196`). -/
theorem qutritD_121_eq_signed_word :
    qutritD 1 2 1 =
      (-qutritX01) * qutritS * qutritX * qutritS * (-qutritX12) * qutritS ^ 2 := by
  rw [qutritD_121_eq_word]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]

/-! ### 3. Closure of Derived Gates in `cliffordRGroup` and Inclusion in `U(3, ℛ_{3,χ})` -/

/-- `qutritX` as a unitary matrix. -/
def qutritXUnitary : Matrix.unitaryGroup (Fin 3) ℂ := ⟨qutritX, qutritX_mem_unitaryGroup⟩

/-- `qutritX01` as a unitary matrix. -/
def qutritX01Unitary : Matrix.unitaryGroup (Fin 3) ℂ := ⟨qutritX01, qutritX01_mem_unitaryGroup⟩

/-- `qutritX12` as a unitary matrix. -/
def qutritX12Unitary : Matrix.unitaryGroup (Fin 3) ℂ := ⟨qutritX12, qutritX12_mem_unitaryGroup⟩

/-- `qutritD a b c` as a unitary matrix. -/
noncomputable def qutritDUnitary (a b c : Fin 3) : Matrix.unitaryGroup (Fin 3) ℂ :=
  ⟨qutritD a b c, qutritD_mem_unitaryGroup a b c⟩

@[simp] theorem qutritXUnitary_coe : qutritXUnitary.1 = qutritX := by rfl
@[simp] theorem qutritX01Unitary_coe : qutritX01Unitary.1 = qutritX01 := by rfl
@[simp] theorem qutritX12Unitary_coe : qutritX12Unitary.1 = qutritX12 := by rfl
@[simp] theorem qutritDUnitary_coe (a b c : Fin 3) :
    (qutritDUnitary a b c).1 = qutritD a b c := by rfl

private lemma unitaryGroup_inv_coe (U : Matrix.unitaryGroup (Fin 3) ℂ) :
    (U⁻¹ : Matrix.unitaryGroup (Fin 3) ℂ).1 = U.1ᴴ := rfl

/-- `qutritHUnitary ∈ cliffordRGroup`. -/
theorem qutritHUnitary_mem_cliffordRGroup : qutritHUnitary ∈ cliffordRGroup := by
  rw [cliffordRGroup_eq_closure]
  exact Subgroup.subset_closure (by simp)

/-- `qutritSUnitary ∈ cliffordRGroup`. -/
theorem qutritSUnitary_mem_cliffordRGroup : qutritSUnitary ∈ cliffordRGroup := by
  rw [cliffordRGroup_eq_closure]
  exact Subgroup.subset_closure (by simp)

/-- `qutritRUnitary ∈ cliffordRGroup`. -/
theorem qutritRUnitary_mem_cliffordRGroup : qutritRUnitary ∈ cliffordRGroup := by
  rw [cliffordRGroup_eq_closure]
  exact Subgroup.subset_closure (by simp)

/-- `qutritXUnitary ∈ cliffordRGroup` (via `X = Hᴴ S H² S² Hᴴ`). -/
theorem qutritXUnitary_mem_cliffordRGroup : qutritXUnitary ∈ cliffordRGroup := by
  have heq : qutritXUnitary =
      qutritHUnitary⁻¹ * qutritSUnitary * qutritHUnitary ^ 2 * qutritSUnitary ^ 2 *
        qutritHUnitary⁻¹ := by
    apply Subtype.ext
    simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow, unitaryGroup_inv_coe,
      qutritXUnitary_coe, qutritHUnitary_coe, qutritSUnitary_coe]
    exact qutritX_eq_H_S_word
  rw [heq]
  exact mul_mem (mul_mem (mul_mem (mul_mem (inv_mem qutritHUnitary_mem_cliffordRGroup)
    qutritSUnitary_mem_cliffordRGroup) (pow_mem qutritHUnitary_mem_cliffordRGroup 2))
    (pow_mem qutritSUnitary_mem_cliffordRGroup 2)) (inv_mem qutritHUnitary_mem_cliffordRGroup)

/-- Conjugating a diagonal matrix by `X` cyclically shifts its entries. -/
private lemma qutritX_mul_diag_mul_conjTranspose (d : Fin 3 → ℂ) :
    qutritX * Matrix.diagonal d * qutritXᴴ =
      Matrix.diagonal fun i ↦ if i = 0 then d 2 else if i = 1 then d 0 else d 1 := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply, qutritX_apply,
    Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- All diagonal phase gates `D(a, b, c)` lie in `cliffordRGroup`. -/
theorem qutritDUnitary_mem_cliffordRGroup (a b c : Fin 3) :
    qutritDUnitary a b c ∈ cliffordRGroup := by
  have hS1 : qutritDUnitary 0 1 0 = qutritSUnitary := by
    apply Subtype.ext
    simp only [qutritDUnitary_coe, qutritSUnitary_coe]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hS2 : qutritDUnitary 0 0 1 = qutritXUnitary * qutritSUnitary * qutritXUnitary⁻¹ := by
    apply Subtype.ext
    simp only [Submonoid.coe_mul, unitaryGroup_inv_coe, qutritDUnitary_coe, qutritXUnitary_coe,
      qutritSUnitary_coe]
    rw [qutritS_eq_diagonal, qutritX_mul_diag_mul_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hS0 : qutritDUnitary 1 0 0 =
      qutritXUnitary * qutritDUnitary 0 0 1 * qutritXUnitary⁻¹ := by
    apply Subtype.ext
    simp only [Submonoid.coe_mul, unitaryGroup_inv_coe, qutritDUnitary_coe, qutritXUnitary_coe]
    rw [qutritD_eq_diagonal 0 0 1, qutritX_mul_diag_mul_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hS0_mem : qutritDUnitary 1 0 0 ∈ cliffordRGroup := by
    rw [hS0, hS2]
    exact mul_mem (mul_mem qutritXUnitary_mem_cliffordRGroup
      (mul_mem (mul_mem qutritXUnitary_mem_cliffordRGroup qutritSUnitary_mem_cliffordRGroup)
        (inv_mem qutritXUnitary_mem_cliffordRGroup)))
      (inv_mem qutritXUnitary_mem_cliffordRGroup)
  have hS1_mem : qutritDUnitary 0 1 0 ∈ cliffordRGroup := by
    rw [hS1]; exact qutritSUnitary_mem_cliffordRGroup
  have hS2_mem : qutritDUnitary 0 0 1 ∈ cliffordRGroup := by
    rw [hS2]
    exact mul_mem (mul_mem qutritXUnitary_mem_cliffordRGroup qutritSUnitary_mem_cliffordRGroup)
      (inv_mem qutritXUnitary_mem_cliffordRGroup)
  have hprod : qutritDUnitary a b c =
      qutritDUnitary 1 0 0 ^ a.val * qutritDUnitary 0 1 0 ^ b.val *
        qutritDUnitary 0 0 1 ^ c.val := by
    apply Subtype.ext
    have hpow : ∀ (x y z : Fin 3) (n : ℕ),
        (qutritD x y z) ^ n = Matrix.diagonal fun i ↦
          if i = 0 then (omegaC ^ x.val) ^ n
          else if i = 1 then (omegaC ^ y.val) ^ n
          else (omegaC ^ z.val) ^ n := by
      intro x y z n
      induction n with
      | zero =>
        ext i j; fin_cases i <;> fin_cases j <;> simp
      | succ n ih =>
        rw [pow_succ, ih]
        ext i j
        simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply, qutritD_apply]
        fin_cases i <;> fin_cases j <;> simp [pow_succ]
    simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow, qutritDUnitary_coe]
    rw [hpow, hpow, hpow]
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply, qutritD_apply]
    fin_cases i <;> fin_cases j <;> simp
  rw [hprod]
  exact mul_mem (mul_mem (pow_mem hS0_mem a.val) (pow_mem hS1_mem b.val)) (pow_mem hS2_mem c.val)

/-- Diagonal sign matrix `Diag(±1, ±1, ±1)` as a unitary matrix. -/
def diagSignUnitary (s₀ s₁ s₂ : Bool) : Matrix.unitaryGroup (Fin 3) ℂ :=
  ⟨Matrix.diagonal fun i ↦
    if i = 0 then (if s₀ then (-1 : ℂ) else 1)
    else if i = 1 then (if s₁ then (-1 : ℂ) else 1)
    else (if s₂ then (-1 : ℂ) else 1), by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> cases s₀ <;> cases s₁ <;> cases s₂ <;> simp⟩

@[simp] theorem diagSignUnitary_coe (s₀ s₁ s₂ : Bool) :
    (diagSignUnitary s₀ s₁ s₂).1 = Matrix.diagonal fun i : Fin 3 ↦
      if i = 0 then (if s₀ then (-1 : ℂ) else 1)
      else if i = 1 then (if s₁ then (-1 : ℂ) else 1)
      else (if s₂ then (-1 : ℂ) else 1) := by rfl

/-- Every diagonal sign matrix `Diag(±1, ±1, ±1)` belongs to `cliffordRGroup`. -/
theorem diagSignUnitary_mem_cliffordRGroup (s₀ s₁ s₂ : Bool) :
    diagSignUnitary s₀ s₁ s₂ ∈ cliffordRGroup := by
  have hR2 : diagSignUnitary false false true = qutritRUnitary := by
    apply Subtype.ext
    simp only [diagSignUnitary_coe, qutritRUnitary_coe]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hR0 : diagSignUnitary true false false =
      qutritXUnitary * qutritRUnitary * qutritXUnitary⁻¹ := by
    apply Subtype.ext
    simp only [Submonoid.coe_mul, unitaryGroup_inv_coe, diagSignUnitary_coe, qutritXUnitary_coe,
      qutritRUnitary_coe]
    rw [qutritR_eq_diagonal, qutritX_mul_diag_mul_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hR1 : diagSignUnitary false true false =
      qutritXUnitary * diagSignUnitary true false false * qutritXUnitary⁻¹ := by
    apply Subtype.ext
    simp only [Submonoid.coe_mul, unitaryGroup_inv_coe, diagSignUnitary_coe, qutritXUnitary_coe]
    rw [qutritX_mul_diag_mul_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h0_mem : diagSignUnitary true false false ∈ cliffordRGroup := by
    rw [hR0]
    exact mul_mem (mul_mem qutritXUnitary_mem_cliffordRGroup qutritRUnitary_mem_cliffordRGroup)
      (inv_mem qutritXUnitary_mem_cliffordRGroup)
  have h1_mem : diagSignUnitary false true false ∈ cliffordRGroup := by
    rw [hR1]
    exact mul_mem (mul_mem qutritXUnitary_mem_cliffordRGroup h0_mem)
      (inv_mem qutritXUnitary_mem_cliffordRGroup)
  have h2_mem : diagSignUnitary false false true ∈ cliffordRGroup := by
    rw [hR2]; exact qutritRUnitary_mem_cliffordRGroup
  have hprod : diagSignUnitary s₀ s₁ s₂ =
      (if s₀ then diagSignUnitary true false false else 1) *
      (if s₁ then diagSignUnitary false true false else 1) *
      (if s₂ then diagSignUnitary false false true else 1) := by
    apply Subtype.ext
    ext i j
    cases s₀ <;> cases s₁ <;> cases s₂ <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]
  rw [hprod]
  refine mul_mem (mul_mem ?_ ?_) ?_
  · cases s₀ <;> simp [h0_mem, one_mem]
  · cases s₁ <;> simp [h1_mem, one_mem]
  · cases s₂ <;> simp [h2_mem, one_mem]

/-- `qutritX12Unitary ∈ cliffordRGroup` (via `X_{(1,2)} = (-I) H²`). -/
theorem qutritX12Unitary_mem_cliffordRGroup : qutritX12Unitary ∈ cliffordRGroup := by
  have heq : qutritX12Unitary = diagSignUnitary true true true * qutritHUnitary ^ 2 := by
    apply Subtype.ext
    simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow, qutritX12Unitary_coe, diagSignUnitary_coe,
      qutritHUnitary_coe]
    rw [qutritH_sq_eq_neg_X12]
    ext i j
    simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.diagonal_apply, qutritX12_apply]
    fin_cases i <;> fin_cases j <;> simp
  rw [heq]
  exact mul_mem (diagSignUnitary_mem_cliffordRGroup true true true)
    (pow_mem qutritHUnitary_mem_cliffordRGroup 2)

/-- `qutritX01Unitary ∈ cliffordRGroup` (via `X_{(0,1)} = (-I) H S² H² S Hᴴ`). -/
theorem qutritX01Unitary_mem_cliffordRGroup : qutritX01Unitary ∈ cliffordRGroup := by
  have heq : qutritX01Unitary =
      diagSignUnitary true true true *
        (qutritHUnitary * qutritSUnitary ^ 2 * qutritHUnitary ^ 2 * qutritSUnitary *
          qutritHUnitary⁻¹) := by
    apply Subtype.ext
    simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow, unitaryGroup_inv_coe,
      qutritX01Unitary_coe, diagSignUnitary_coe, qutritHUnitary_coe, qutritSUnitary_coe]
    rw [qutritH_S_word_eq_neg_X01]
    ext i j
    simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.diagonal_apply, qutritX01_apply]
    fin_cases i <;> fin_cases j <;> simp
  rw [heq]
  exact mul_mem (diagSignUnitary_mem_cliffordRGroup true true true)
    (mul_mem (mul_mem (mul_mem (mul_mem qutritHUnitary_mem_cliffordRGroup
      (pow_mem qutritSUnitary_mem_cliffordRGroup 2))
      (pow_mem qutritHUnitary_mem_cliffordRGroup 2)) qutritSUnitary_mem_cliffordRGroup)
      (inv_mem qutritHUnitary_mem_cliffordRGroup))

/-- The `3 × 3` permutation matrix with `(i, j)` entry `1` iff `j = σ i`. -/
def permMatrix3 (σ : Equiv.Perm (Fin 3)) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ if j = σ i then 1 else 0

@[simp] theorem permMatrix3_apply (σ : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    permMatrix3 σ i j = if j = σ i then 1 else 0 := by rfl

/-- Every `3 × 3` permutation matrix is unitary. -/
theorem permMatrix3_mem_unitaryGroup (σ : Equiv.Perm (Fin 3)) :
    permMatrix3 σ ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, permMatrix3_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp [Equiv.apply_symm_apply, eq_comm]
  · intro k _ hk
    have hne : i ≠ σ k := fun h ↦ hk (by rw [h, Equiv.symm_apply_apply])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `permMatrix3 σ` as an element of `Matrix.unitaryGroup (Fin 3) ℂ`. -/
def permMatrix3Unitary (σ : Equiv.Perm (Fin 3)) : Matrix.unitaryGroup (Fin 3) ℂ :=
  ⟨permMatrix3 σ, permMatrix3_mem_unitaryGroup σ⟩

@[simp] theorem permMatrix3Unitary_coe (σ : Equiv.Perm (Fin 3)) :
    (permMatrix3Unitary σ).1 = permMatrix3 σ := by rfl

/-- Every `3 × 3` permutation matrix belongs to `cliffordRGroup`. -/
theorem permMatrix3Unitary_mem_cliffordRGroup (σ : Equiv.Perm (Fin 3)) :
    permMatrix3Unitary σ ∈ cliffordRGroup := by
  have h1 : permMatrix3Unitary 1 = 1 := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp
  have h01 : permMatrix3Unitary (Equiv.swap 0 1) = qutritX01Unitary := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def]
  have h12 : permMatrix3Unitary (Equiv.swap 1 2) = qutritX12Unitary := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def]
  have h012 : permMatrix3Unitary (Equiv.swap 0 1 * Equiv.swap 1 2) = qutritXUnitary⁻¹ := by
    apply Subtype.ext
    rw [permMatrix3Unitary_coe, unitaryGroup_inv_coe, qutritXUnitary_coe]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def]
  have h021 : permMatrix3Unitary (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹ = qutritXUnitary := by
    apply Subtype.ext
    rw [permMatrix3Unitary_coe, qutritXUnitary_coe]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def]
  have h02 : permMatrix3Unitary (Equiv.swap 0 2) =
      qutritX01Unitary * qutritX12Unitary * qutritX01Unitary := by
    apply Subtype.ext
    simp only [permMatrix3Unitary_coe, Submonoid.coe_mul, qutritX01Unitary_coe,
      qutritX12Unitary_coe]
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_three, qutritX01_apply, qutritX12_apply,
      permMatrix3_apply]
    fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def]
  have hcase : σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 1 2 ∨ σ = Equiv.swap 0 2 ∨
      σ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨
      σ = (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹ := by
    decide +revert
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h1]; exact one_mem _
  · rw [h01]; exact qutritX01Unitary_mem_cliffordRGroup
  · rw [h12]; exact qutritX12Unitary_mem_cliffordRGroup
  · rw [h02]
    exact mul_mem (mul_mem qutritX01Unitary_mem_cliffordRGroup qutritX12Unitary_mem_cliffordRGroup)
      qutritX01Unitary_mem_cliffordRGroup
  · rw [h012]; exact inv_mem qutritXUnitary_mem_cliffordRGroup
  · rw [h021]; exact qutritXUnitary_mem_cliffordRGroup

/-- `qutritHUnitary ∈ U(3, ℛ_{3,χ})`. -/
theorem qutritHUnitary_mem_unitaryEisensteinLoc : qutritHUnitary ∈ unitaryEisensteinLoc := by
  rw [mem_unitaryEisensteinLoc_iff]
  intro i j
  rw [qutritHUnitary_coe, qutritH_apply]
  have h : omegaC ^ (i.val * j.val) = eisToComplex (omegaEis ^ (i.val * j.val)) := by
    rw [map_pow, eisToComplex_omegaEis]
  rw [h, ← pow_one chiC]
  exact isInEisensteinLoc_div_chiC_pow _ 1

/-- `qutritSUnitary ∈ U(3, ℛ_{3,χ})`. -/
theorem qutritSUnitary_mem_unitaryEisensteinLoc : qutritSUnitary ∈ unitaryEisensteinLoc := by
  rw [mem_unitaryEisensteinLoc_iff]
  intro i j
  rw [qutritSUnitary_coe, qutritS_apply]
  split_ifs
  · rw [← eisToComplex_omegaEis]; exact isInEisensteinLoc_eisToComplex _
  · exact isInEisensteinLoc_one
  · exact isInEisensteinLoc_zero

/-- `qutritRUnitary ∈ U(3, ℛ_{3,χ})`. -/
theorem qutritRUnitary_mem_unitaryEisensteinLoc : qutritRUnitary ∈ unitaryEisensteinLoc := by
  rw [mem_unitaryEisensteinLoc_iff]
  intro i j
  rw [qutritRUnitary_coe, qutritR_apply]
  split_ifs
  · exact isInEisensteinLoc_neg isInEisensteinLoc_one
  · exact isInEisensteinLoc_one
  · exact isInEisensteinLoc_zero

/-- Forward inclusion `(C + R)₃ ≤ U(3, ℛ_{3,χ})` (`main.tex:205-207`). -/
theorem cliffordRGroup_le_unitaryEisensteinLoc : cliffordRGroup ≤ unitaryEisensteinLoc := by
  rw [cliffordRGroup_eq_closure, Subgroup.closure_le]
  intro U hU
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hU
  rcases hU with rfl | rfl | rfl
  · exact qutritHUnitary_mem_unitaryEisensteinLoc
  · exact qutritSUnitary_mem_unitaryEisensteinLoc
  · exact qutritRUnitary_mem_unitaryEisensteinLoc

end Papers.arxiv_2503_20203
