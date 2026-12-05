module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajeet Kumar, Rakesh Kumar, Subhamoy Maitra,
   Uddipto Mandal, "On Construction of Approximate Real Mutually Unbiased Bases for an infinite
   class of dimensions $d \not\equiv 0 \bmod 4$", arXiv:2507.07028,
   https://arxiv.org/abs/2507.07028. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_07028.Defs
public import Papers.arxiv_2507_07028.SmallCases
public import Papers.arxiv_2507_07028.RBDConstruction

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.Hadamard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Worked Examples and Intended-Domain Non-Vacuity Witnesses

This module formalizes all concrete examples from `arXiv:2507.07028` together with intended-domain
non-vacuity witnesses for the main theorems:
- **Section 2.1 (`d = 2, 3, 4`)**:
  - `d = 2`: `3` complex MUBs (`M^{(2)}_0, M^{(2)}_1, M^{(2)}_2`, row convention) and `2` real
    MUBs.
  - `d = 3`: `4` complex MUBs (`M^{(3)}_0, …, M^{(3)}_3`, column convention) via the primitive
    cube root of unity `ω = -1/2 + (√3/2)i`, and nonexistence of any real MUB pair.
  - `d = 4`: `5` complex MUBs (`M^{(4)}_0, …, M^{(4)}_4`, row convention), `3` real MUBs
    (`M'_1, M'_2, M'_3`, column convention), and the left-multiplication reduction to
    `{I, M''_2, M''_3}` (L266–305).
- **Section 2.2 (`d = 4` RBD example, L347–382)**:
  - Explicit `ResolvableBlockDesign (Fin 4) 3 2 2 1` (`P_1, P_2, P_3`) yielding `{M'_1, M'_2, M'_3}`
    via Construction `ch6:cons:1` with `H₂`.
- **Section 3.3 Examples (`d = 79 · 3^4` and `d = 43 · 3^4`, L817–822)**:
  - `k = 79, s = 81`: unconditional `81 = ⌈√6399⌉ + 1` real ARMUBs in `ℝ^6399` with `β < 1.252`
    (and no real MUB pair), using Paley `H₈₀`.
  - `k = 43, s = 81`: unconditional `81` real ARMUBs in `ℝ^3483` with `β < 1.818` (Theorem 2) and
    sharp `β < 1.716` using Paley `H₄₄`, together with a proof (`example_d_43_81_exceeds_1697`)
    that for every normalized `44 × 44` Hadamard matrix and every `μ = 1` RBD of parameters
    `(81, 81, 43)`, the `t = 1` Construction-1 ARMUB family satisfies `¬ IsBetaARMUB 1.697 M`
    (clarifying the `n = 20` vs `n = 11` slip in L821).
- **Non-vacuity**: explicit intended-domain witness for Theorem 1 (`epsHadamard_reduction_Y₁`).
-/

namespace Papers.arxiv_2507_07028

open scoped Matrix

public section

/-! ### Helper Constructors and Norm Lemmas -/

private def mat2 {α : Type*} (a00 a01 a10 a11 : α) : Matrix (Fin 2) (Fin 2) α :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => a00 | 0, 1 => a01
    | _, 0 => a10 | _, _ => a11

private def mat3 {α : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : α) :
    Matrix (Fin 3) (Fin 3) α :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => a00 | 0, 1 => a01 | 0, _ => a02
    | 1, 0 => a10 | 1, 1 => a11 | 1, _ => a12
    | _, 0 => a20 | _, 1 => a21 | _, _ => a22

private def mat4 {α : Type*}
    (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : α) :
    Matrix (Fin 4) (Fin 4) α :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => a00 | 0, 1 => a01 | 0, 2 => a02 | 0, _ => a03
    | 1, 0 => a10 | 1, 1 => a11 | 1, 2 => a12 | 1, _ => a13
    | 2, 0 => a20 | 2, 1 => a21 | 2, 2 => a22 | 2, _ => a23
    | _, 0 => a30 | _, 1 => a31 | _, 2 => a32 | _, _ => a33

private theorem norm_eq_inv_sqrt_of_normSq {z : ℂ} {d : ℕ}
    (h : Complex.normSq z = 1 / (d : ℝ)) : ‖z‖ = 1 / Real.sqrt d := by
  have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hsq : ‖z‖ ^ 2 = (1 / Real.sqrt d) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, h, div_pow, one_pow, Real.sq_sqrt hd_nn]
  have hsqrt := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg z), Real.sqrt_sq (by positivity)] at hsqrt

private theorem abs_eq_inv_sqrt_of_sq {x : ℝ} {d : ℕ}
    (h : x ^ 2 = 1 / (d : ℝ)) : |x| = 1 / Real.sqrt d := by
  have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hsq : |x| ^ 2 = (1 / Real.sqrt d) ^ 2 := by
    rw [sq_abs, h, div_pow, one_pow, Real.sq_sqrt hd_nn]
  have hsqrt := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (abs_nonneg x), Real.sqrt_sq (by positivity)] at hsqrt

/-! ### Section 2.1: Small MUB Examples (`d = 2, 3, 4`) -/

section SmallMUBExamples

/-- The `2 × 2` real scaled Hadamard matrix `H₂ = (1 / √2) [[1, 1], [1, -1]]`. -/
noncomputable def hadamard2Real : Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.sqrt 2)⁻¹ • mat2 (1 : ℝ) 1 1 (-1)

/-- `hadamard2Real` belongs to `Matrix.unitaryGroup (Fin 2) ℝ`. -/
theorem hadamard2Real_mem_unitaryGroup :
    hadamard2Real ∈ Matrix.unitaryGroup (Fin 2) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by rw [← mul_inv, h2]
  ext i j
  rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
    simp [hadamard2Real, mat2] <;>
    nlinarith [h2, hsq]

/-- The `3` complex MUB matrices in `ℂ²` from Section 2.1 (L165–188), stored column-wise
(transposes of the row-listed `M^{(2)}_0, M^{(2)}_1, M^{(2)}_2`). -/
noncomputable def m2ComplexMat (l : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  match l.1 with
  | 0 => 1
  | 1 => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • mat2 1 1 1 (-1)
  | _ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • mat2 1 1 Complex.I (-Complex.I)

/-- Each `m2ComplexMat l` is unitary in `ℂ²`. -/
theorem m2ComplexMat_mem_unitaryGroup (l : Fin 3) :
    m2ComplexMat l ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by rw [← mul_inv, h2]
  fin_cases l
  · simp [m2ComplexMat]
  · ext i j
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.conjTranspose_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;> simp [m2ComplexMat, mat2] <;> nlinarith [h2, hsq]
  · ext i j
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.conjTranspose_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;> simp [m2ComplexMat, mat2] <;> nlinarith [h2, hsq]

/-- **Section 2.1 (`d = 2` complex)**: the `3` bases in `ℂ²` (L165–188) form a MUB family. -/
theorem example_d2_complex_mub :
    IsMUBFamily (fun l : Fin 3 ↦
      orthonormalBasisOfUnitary ⟨m2ComplexMat l, m2ComplexMat_mem_unitaryGroup l⟩) := by
  rw [isMUBFamily_iff]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by rw [← mul_inv, h2]
  intro l m hlm
  rw [areMutuallyUnbiased_iff]
  intro i j
  rw [inner_orthonormalBasisOfUnitary]
  apply norm_eq_inv_sqrt_of_normSq
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.conjTranspose_apply]
  fin_cases l <;> fin_cases m
  all_goals first
    | exact absurd rfl hlm
    | (fin_cases i <;> fin_cases j <;>
        simp [m2ComplexMat, mat2, Matrix.one_apply, Complex.normSq_apply] <;>
        nlinarith [h2, hsq])

/-- **Section 2.1 (`d = 2` real)**: the first `2` bases `{I₂, H₂}` form a real MUB family
in `ℝ²`. -/
theorem example_d2_real_mub :
    let U : Fin 2 → Matrix.unitaryGroup (Fin 2) ℝ :=
      fun l ↦ if l = 0 then 1 else ⟨hadamard2Real, hadamard2Real_mem_unitaryGroup⟩
    IsMUBFamily (fun l ↦ orthonormalBasisOfUnitary (U l)) := by
  intro U
  rw [isMUBFamily_iff]
  intro l m hlm
  rw [areMutuallyUnbiased_iff]
  intro i j
  rw [inner_orthonormalBasisOfUnitary, Real.norm_eq_abs]
  apply abs_eq_inv_sqrt_of_sq
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.conjTranspose_apply, star_trivial]
  fin_cases l <;> fin_cases m
  all_goals first
    | exact absurd rfl hlm
    | (fin_cases i <;> fin_cases j <;> simp [U, hadamard2Real, mat2])

/-- The primitive cube root of unity `ω = -1/2 + (√3/2)i` used in the `d = 3` MUB example
(Section 2.1, L189–208). -/
noncomputable def omega3 : ℂ :=
  (-(1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I

/-- `omega3 ^ 3 = 1`, `1 + omega3 + omega3 ^ 2 = 0`, and `star omega3 = omega3 ^ 2`. -/
theorem omega3_props :
    omega3 ^ 3 = 1 ∧ 1 + omega3 + omega3 ^ 2 = 0 ∧ star omega3 = omega3 ^ 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · apply Complex.ext
    · simp [omega3, pow_succ, pow_zero]
      ring_nf; rw [h3]; ring
    · have h3cube : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, h3]
      simp [omega3, pow_succ, pow_zero]
      ring_nf; rw [h3cube]; ring
  · apply Complex.ext
    · simp [omega3, pow_two]; ring_nf; rw [h3]; ring
    · simp [omega3, pow_two]; ring
  · apply Complex.ext
    · simp [omega3, pow_two]; ring_nf; rw [h3]; ring
    · simp [omega3, pow_two]; ring

private noncomputable def eisToC (p : ℤ × ℤ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * omega3
private def eisAdd (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 + q.1, p.2 + q.2)
private def eisConj (p : ℤ × ℤ) : ℤ × ℤ := (p.1 - p.2, -p.2)
private def eisMul (p q : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1 - p.2 * q.2)
private def eisNormSq (p : ℤ × ℤ) : ℤ := p.1 * p.1 - p.1 * p.2 + p.2 * p.2

private theorem eisToC_add (p q : ℤ × ℤ) : eisToC (eisAdd p q) = eisToC p + eisToC q := by
  simp [eisToC, eisAdd]; ring

private theorem eisToC_conj (p : ℤ × ℤ) : eisToC (eisConj p) = star (eisToC p) := by
  have hsq : omega3 ^ 2 = -1 - omega3 := by linear_combination omega3_props.2.1
  simp only [eisToC, eisConj, Int.cast_sub, Int.cast_neg, map_add, map_mul,
    RCLike.star_def, map_intCast]
  have hst : (starRingEnd ℂ) omega3 = omega3 ^ 2 := omega3_props.2.2
  rw [hst, hsq]; ring

private theorem eisToC_mul (p q : ℤ × ℤ) : eisToC (eisMul p q) = eisToC p * eisToC q := by
  have hsq : omega3 ^ 2 = -1 - omega3 := by linear_combination omega3_props.2.1
  simp only [eisToC, eisMul, Int.cast_sub, Int.cast_add, Int.cast_mul]
  linear_combination -(p.2 : ℂ) * (q.2 : ℂ) * hsq

private theorem normSq_eisToC (p : ℤ × ℤ) : Complex.normSq (eisToC p) = (eisNormSq p : ℝ) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [eisToC, eisNormSq, omega3, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, Int.cast_add, Int.cast_sub, Int.cast_mul]
  ring_nf
  rw [h3]
  ring

private def m3Eis (l : Fin 3) : Matrix (Fin 3) (Fin 3) (ℤ × ℤ) :=
  let e1 : ℤ × ℤ := (1, 0)
  let ew : ℤ × ℤ := (0, 1)
  let ew2 : ℤ × ℤ := (-1, -1)
  match l.1 with
  | 0 => mat3 e1 e1 e1  ew2 e1 ew  ew2 ew e1
  | 1 => mat3 e1 e1 e1  e1 ew ew2  e1 ew2 ew
  | _ => mat3 e1 e1 e1  ew ew2 e1  ew e1 ew2

private def eisMatInner (A B : Matrix (Fin 3) (Fin 3) (ℤ × ℤ)) (i j : Fin 3) : ℤ × ℤ :=
  eisAdd (eisAdd (eisMul (eisConj (A 0 i)) (B 0 j)) (eisMul (eisConj (A 1 i)) (B 1 j)))
    (eisMul (eisConj (A 2 i)) (B 2 j))

private theorem eisToC_matInner (A B : Matrix (Fin 3) (Fin 3) (ℤ × ℤ)) (i j : Fin 3) :
    ((A.map eisToC)ᴴ * B.map eisToC) i j = eisToC (eisMatInner A B i j) := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, eisMatInner,
    eisToC_add, eisToC_mul, eisToC_conj]

/-- The `4` complex MUB matrices `M^{(3)}_0, …, M^{(3)}_3` in `ℂ³` (Section 2.1, L189–208),
whose columns are the MUB vectors. -/
noncomputable def m3ComplexMat (l : Fin 4) : Matrix (Fin 3) (Fin 3) ℂ :=
  let s3 : ℂ := ((Real.sqrt 3)⁻¹ : ℝ)
  match l.1 with
  | 0 => 1
  | 1 => s3 • (m3Eis 0).map eisToC
  | 2 => s3 • (m3Eis 1).map eisToC
  | _ => s3 • (m3Eis 2).map eisToC

/-- Each `m3ComplexMat l` is unitary in `ℂ³`. -/
theorem m3ComplexMat_mem_unitaryGroup (l : Fin 4) :
    m3ComplexMat l ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hdec : ∀ (k : Fin 3) (i j : Fin 3),
      eisMatInner (m3Eis k) (m3Eis k) i j = if i = j then (3, 0) else (0, 0) := by decide
  have hscale : ∀ (k : Fin 3),
      ((((Real.sqrt 3)⁻¹ : ℝ) : ℂ) • (m3Eis k).map eisToC)ᴴ *
        ((((Real.sqrt 3)⁻¹ : ℝ) : ℂ) • (m3Eis k).map eisToC) = 1 := by
    intro k
    have hsq : (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) = (3 : ℂ)⁻¹ := by
      have hreal : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = (3 : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
      rw [← Complex.ofReal_mul, hreal]
      norm_num
    ext i j
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      RCLike.star_def, Complex.conj_ofReal, hsq]
    simp only [Matrix.smul_apply, smul_eq_mul, eisToC_matInner, hdec k i j, Matrix.one_apply]
    split_ifs <;> simp [eisToC]
  fin_cases l
  · simp [m3ComplexMat]
  · simpa [m3ComplexMat, Matrix.star_eq_conjTranspose] using hscale 0
  · simpa [m3ComplexMat, Matrix.star_eq_conjTranspose] using hscale 1
  · simpa [m3ComplexMat, Matrix.star_eq_conjTranspose] using hscale 2

/-- **Section 2.1 (`d = 3`)**: there exist `4` complex MUBs in `ℂ³` (L189–208), while no pair of
real MUBs exists in `ℝ³`. -/
theorem example_d3_complex_mub_and_no_real :
    IsMUBFamily (fun l : Fin 4 ↦
      orthonormalBasisOfUnitary ⟨m3ComplexMat l, m3ComplexMat_mem_unitaryGroup l⟩) ∧
    ¬ ∃ M₁ M₂ : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
        AreMutuallyUnbiased M₁ M₂ := by
  refine ⟨?_, not_exists_real_mub_pair_of_not_four_dvd (by norm_num) (by norm_num)⟩
  have hdec_entry : ∀ (k : Fin 3) (i j : Fin 3), eisNormSq (m3Eis k i j) = 1 := by decide
  have hdec_pair : ∀ (k₁ k₂ : Fin 3), k₁ ≠ k₂ → ∀ (i j : Fin 3),
      eisNormSq (eisMatInner (m3Eis k₁) (m3Eis k₂) i j) = 3 := by decide
  have hsq3 : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = (3 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hpair_eq : ∀ (k₁ k₂ : Fin 3) (hk : k₁ ≠ k₂) (i j : Fin 3),
      Complex.normSq ((((((Real.sqrt 3)⁻¹ : ℝ) : ℂ) • (m3Eis k₁).map eisToC)ᴴ *
        ((((Real.sqrt 3)⁻¹ : ℝ) : ℂ) • (m3Eis k₂).map eisToC)) i j) = 1 / 3 := by
    intro k₁ k₂ hk i j
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      RCLike.star_def, Complex.conj_ofReal]
    simp only [Matrix.smul_apply, smul_eq_mul, eisToC_matInner, map_mul, Complex.normSq_ofReal,
      normSq_eisToC, hdec_pair k₁ k₂ hk i j]
    norm_num [hsq3]
  have hzero_r : ∀ (k : Fin 3) (i j : Fin 3),
      Complex.normSq (((1 : Matrix (Fin 3) (Fin 3) ℂ)ᴴ *
        ((((Real.sqrt 3)⁻¹ : ℝ) : ℂ) • (m3Eis k).map eisToC)) i j) = 1 / 3 := by
    intro k i j
    rw [Matrix.conjTranspose_one, Matrix.one_mul]
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, Complex.normSq_ofReal,
      normSq_eisToC, hdec_entry k i j]
    norm_num [hsq3]
  have hzero_l : ∀ (k : Fin 3) (i j : Fin 3),
      Complex.normSq ((((((Real.sqrt 3)⁻¹ : ℝ) : ℂ) • (m3Eis k).map eisToC)ᴴ *
        (1 : Matrix (Fin 3) (Fin 3) ℂ)) i j) = 1 / 3 := by
    intro k i j
    rw [Matrix.mul_one, Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal]
    simp only [Matrix.smul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, smul_eq_mul,
      RCLike.star_def, map_mul, Complex.normSq_ofReal, Complex.normSq_conj, normSq_eisToC,
      hdec_entry k j i]
    norm_num [hsq3]
  rw [isMUBFamily_iff]
  intro l m hlm
  rw [areMutuallyUnbiased_iff]
  intro i j
  rw [inner_orthonormalBasisOfUnitary]
  apply norm_eq_inv_sqrt_of_normSq
  fin_cases l <;> fin_cases m
  · exact absurd rfl hlm
  · exact hzero_r 0 i j
  · exact hzero_r 1 i j
  · exact hzero_r 2 i j
  · exact hzero_l 0 i j
  · exact absurd rfl hlm
  · exact hpair_eq 0 1 (by decide) i j
  · exact hpair_eq 0 2 (by decide) i j
  · exact hzero_l 1 i j
  · exact hpair_eq 1 0 (by decide) i j
  · exact absurd rfl hlm
  · exact hpair_eq 1 2 (by decide) i j
  · exact hzero_l 2 i j
  · exact hpair_eq 2 0 (by decide) i j
  · exact hpair_eq 2 1 (by decide) i j
  · exact absurd rfl hlm

private def gaussToC (p : ℤ × ℤ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
private def gaussAdd (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 + q.1, p.2 + q.2)
private def gaussConj (p : ℤ × ℤ) : ℤ × ℤ := (p.1, -p.2)
private def gaussMul (p q : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1)
private def gaussNormSq (p : ℤ × ℤ) : ℤ := p.1 * p.1 + p.2 * p.2

private theorem gaussToC_add (p q : ℤ × ℤ) : gaussToC (gaussAdd p q) = gaussToC p + gaussToC q := by
  simp [gaussToC, gaussAdd]; ring

private theorem gaussToC_conj (p : ℤ × ℤ) : gaussToC (gaussConj p) = star (gaussToC p) := by
  simp [gaussToC, gaussConj, RCLike.star_def]

private theorem gaussToC_mul (p q : ℤ × ℤ) : gaussToC (gaussMul p q) = gaussToC p * gaussToC q := by
  apply Complex.ext <;> simp [gaussToC, gaussMul]

private theorem normSq_gaussToC (p : ℤ × ℤ) :
    Complex.normSq (gaussToC p) = (gaussNormSq p : ℝ) := by
  simp [gaussToC, gaussNormSq, Complex.normSq_apply]

private def m4Gauss (l : Fin 4) : Matrix (Fin 4) (Fin 4) (ℤ × ℤ) :=
  let o : ℤ × ℤ := (1, 0)
  let m : ℤ × ℤ := (-1, 0)
  let i : ℤ × ℤ := (0, 1)
  let mi : ℤ × ℤ := (0, -1)
  match l.1 with
  | 0 => mat4 o o o o   o m o m   o o m m   o m m o
  | 1 => mat4 o o o o   m m o o   mi i i mi   mi i mi i
  | 2 => mat4 o o o o   mi mi i i   mi i i mi   m o m o
  | _ => mat4 o o o o   mi mi i i   m o m o   mi i i mi

private def gaussMatInner (A B : Matrix (Fin 4) (Fin 4) (ℤ × ℤ)) (i j : Fin 4) : ℤ × ℤ :=
  gaussAdd
    (gaussAdd (gaussMul (gaussConj (A 0 i)) (B 0 j)) (gaussMul (gaussConj (A 1 i)) (B 1 j)))
    (gaussAdd (gaussMul (gaussConj (A 2 i)) (B 2 j)) (gaussMul (gaussConj (A 3 i)) (B 3 j)))

private theorem gaussToC_matInner (A B : Matrix (Fin 4) (Fin 4) (ℤ × ℤ)) (i j : Fin 4) :
    ((A.map gaussToC)ᴴ * B.map gaussToC) i j = gaussToC (gaussMatInner A B i j) := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, gaussMatInner,
    gaussToC_add, gaussToC_mul, gaussToC_conj]
  ring

/-- The `5` complex MUB matrices in `ℂ⁴` from Section 2.1 (L212–242), stored column-wise
(transposes of the row-listed `M^{(4)}_0, …, M^{(4)}_4`). -/
noncomputable def m4ComplexMat (l : Fin 5) : Matrix (Fin 4) (Fin 4) ℂ :=
  match l.1 with
  | 0 => 1
  | 1 => (1 / 2 : ℂ) • (m4Gauss 0).map gaussToC
  | 2 => (1 / 2 : ℂ) • (m4Gauss 1).map gaussToC
  | 3 => (1 / 2 : ℂ) • (m4Gauss 2).map gaussToC
  | _ => (1 / 2 : ℂ) • (m4Gauss 3).map gaussToC

/-- Each `m4ComplexMat l` is unitary in `ℂ⁴`. -/
theorem m4ComplexMat_mem_unitaryGroup (l : Fin 5) :
    m4ComplexMat l ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hdec : ∀ (k : Fin 4) (i j : Fin 4),
      gaussMatInner (m4Gauss k) (m4Gauss k) i j = if i = j then (4, 0) else (0, 0) := by decide
  have hscale : ∀ (k : Fin 4),
      ((1 / 2 : ℂ) • (m4Gauss k).map gaussToC)ᴴ * ((1 / 2 : ℂ) • (m4Gauss k).map gaussToC) = 1 := by
    intro k
    ext i j
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp only [Matrix.smul_apply, smul_eq_mul, gaussToC_matInner, hdec k i j, Matrix.one_apply]
    split_ifs
    · simp [gaussToC]; norm_num
    · simp [gaussToC]
  fin_cases l
  · simp [m4ComplexMat]
  · simpa [m4ComplexMat, Matrix.star_eq_conjTranspose] using hscale 0
  · simpa [m4ComplexMat, Matrix.star_eq_conjTranspose] using hscale 1
  · simpa [m4ComplexMat, Matrix.star_eq_conjTranspose] using hscale 2
  · simpa [m4ComplexMat, Matrix.star_eq_conjTranspose] using hscale 3

/-- **Section 2.1 (`d = 4` complex)**: the `5` bases in `ℂ⁴` (L212–242) form a MUB family. -/
theorem example_d4_complex_mub :
    IsMUBFamily (fun l : Fin 5 ↦
      orthonormalBasisOfUnitary ⟨m4ComplexMat l, m4ComplexMat_mem_unitaryGroup l⟩) := by
  have hdec_entry : ∀ (k : Fin 4) (i j : Fin 4), gaussNormSq (m4Gauss k i j) = 1 := by decide
  have hdec_pair : ∀ (k₁ k₂ : Fin 4), k₁ ≠ k₂ → ∀ (i j : Fin 4),
      gaussNormSq (gaussMatInner (m4Gauss k₁) (m4Gauss k₂) i j) = 4 := by decide
  have hpair_eq : ∀ (k₁ k₂ : Fin 4) (hk : k₁ ≠ k₂) (i j : Fin 4),
      Complex.normSq ((((1 / 2 : ℂ) • (m4Gauss k₁).map gaussToC)ᴴ *
        ((1 / 2 : ℂ) • (m4Gauss k₂).map gaussToC)) i j) = 1 / 4 := by
    intro k₁ k₂ hk i j
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp only [Matrix.smul_apply, smul_eq_mul, gaussToC_matInner, map_mul,
      normSq_gaussToC, hdec_pair k₁ k₂ hk i j]
    norm_num
  have hzero_r : ∀ (k : Fin 4) (i j : Fin 4),
      Complex.normSq (((1 : Matrix (Fin 4) (Fin 4) ℂ)ᴴ *
        ((1 / 2 : ℂ) • (m4Gauss k).map gaussToC)) i j) = 1 / 4 := by
    intro k i j
    rw [Matrix.conjTranspose_one, Matrix.one_mul]
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul,
      normSq_gaussToC, hdec_entry k i j]
    norm_num
  have hzero_l : ∀ (k : Fin 4) (i j : Fin 4),
      Complex.normSq ((((1 / 2 : ℂ) • (m4Gauss k).map gaussToC)ᴴ *
        (1 : Matrix (Fin 4) (Fin 4) ℂ)) i j) = 1 / 4 := by
    intro k i j
    rw [Matrix.mul_one, Matrix.conjTranspose_smul]
    simp only [Matrix.smul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, smul_eq_mul,
      RCLike.star_def, map_mul, Complex.normSq_conj, normSq_gaussToC, hdec_entry k j i]
    norm_num
  rw [isMUBFamily_iff]
  intro l m hlm
  rw [areMutuallyUnbiased_iff]
  intro i j
  rw [inner_orthonormalBasisOfUnitary]
  apply norm_eq_inv_sqrt_of_normSq
  fin_cases l <;> fin_cases m
  · exact absurd rfl hlm
  · exact hzero_r 0 i j
  · exact hzero_r 1 i j
  · exact hzero_r 2 i j
  · exact hzero_r 3 i j
  · exact hzero_l 0 i j
  · exact absurd rfl hlm
  · exact hpair_eq 0 1 (by decide) i j
  · exact hpair_eq 0 2 (by decide) i j
  · exact hpair_eq 0 3 (by decide) i j
  · exact hzero_l 1 i j
  · exact hpair_eq 1 0 (by decide) i j
  · exact absurd rfl hlm
  · exact hpair_eq 1 2 (by decide) i j
  · exact hpair_eq 1 3 (by decide) i j
  · exact hzero_l 2 i j
  · exact hpair_eq 2 0 (by decide) i j
  · exact hpair_eq 2 1 (by decide) i j
  · exact absurd rfl hlm
  · exact hpair_eq 2 3 (by decide) i j
  · exact hzero_l 3 i j
  · exact hpair_eq 3 0 (by decide) i j
  · exact hpair_eq 3 1 (by decide) i j
  · exact hpair_eq 3 2 (by decide) i j
  · exact absurd rfl hlm

private def m4RealInt (l : Fin 3) : Matrix (Fin 4) (Fin 4) ℤ :=
  match l.1 with
  | 0 => mat4 1 1 0 0   1 (-1) 0 0   0 0 1 1   0 0 1 (-1)
  | 1 => mat4 1 1 0 0   0 0 1 1   1 (-1) 0 0   0 0 1 (-1)
  | _ => mat4 1 1 0 0   0 0 1 1   0 0 1 (-1)   1 (-1) 0 0

private def m4DoublePrimeInt (l : Fin 3) : Matrix (Fin 4) (Fin 4) ℤ :=
  match l.1 with
  | 0 => (2 : ℤ) • 1
  | 1 => mat4 1 1 1 1   1 1 (-1) (-1)   1 (-1) 1 (-1)   1 (-1) (-1) 1
  | _ => mat4 1 1 1 1   1 1 (-1) (-1)   1 (-1) 1 (-1)   (-1) 1 1 (-1)

private theorem map_intCast_transpose_mul (A B : Matrix (Fin 4) (Fin 4) ℤ) :
    (A.map (Int.cast : ℤ → ℝ))ᴴ * B.map (Int.cast : ℤ → ℝ) =
      (Aᵀ * B).map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]

/-- The `3` real MUB matrices `M'_1, M'_2, M'_3` in `ℝ⁴` from Section 2.1 (L246–264) and
Section 2.2 (L360–377), whose columns are the MUB vectors. -/
noncomputable def m4RealMat (l : Fin 3) : Matrix (Fin 4) (Fin 4) ℝ :=
  (Real.sqrt 2)⁻¹ • (m4RealInt l).map (Int.cast : ℤ → ℝ)

/-- Each `m4RealMat l` is orthogonal (unitary over `ℝ`). -/
theorem m4RealMat_mem_unitaryGroup (l : Fin 3) :
    m4RealMat l ∈ Matrix.unitaryGroup (Fin 4) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hdec : ∀ k : Fin 3, (m4RealInt k)ᵀ * m4RealInt k = (2 : ℤ) • 1 := by decide
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  rw [Matrix.star_eq_conjTranspose, m4RealMat, Matrix.conjTranspose_smul, star_trivial,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, map_intCast_transpose_mul, hdec l]
  ext i j
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> norm_num

/-- Transformed Hadamard matrices `M''_2 = (M'_1)ᵀ M'_2` and `M''_3 = (M'_1)ᵀ M'_3` from
Section 2.1 (L268–304). -/
noncomputable def m4DoublePrime (l : Fin 3) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) • (m4DoublePrimeInt l).map (Int.cast : ℤ → ℝ)

/-- **Section 2.1 (`d = 4` real + left-multiplication transform, L246–305)**: `{M'_1, M'_2, M'_3}`
is a real MUB family of size `3` in `ℝ⁴`, and `(M'_1)ᴴ * M'_l = M''_l` for `l = 0, 1, 2`. -/
theorem example_d4_real_mub_and_transform :
    let U : Fin 3 → Matrix.unitaryGroup (Fin 4) ℝ :=
      fun l ↦ ⟨m4RealMat l, m4RealMat_mem_unitaryGroup l⟩
    IsMUBFamily (fun l ↦ orthonormalBasisOfUnitary (U l)) ∧
    (∀ l : Fin 3, ((U 0)⁻¹ * U l : Matrix.unitaryGroup (Fin 4) ℝ).1 = m4DoublePrime l) ∧
    IsMUBFamily (fun l ↦ orthonormalBasisOfUnitary ((U 0)⁻¹ * U l)) := by
  intro U
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hdec_mub : ∀ (l m : Fin 3), l ≠ m → ∀ (i j : Fin 4),
      ((m4RealInt l)ᵀ * m4RealInt m) i j ^ 2 = 1 := by decide
  have hdec_dp : ∀ l : Fin 3, (m4RealInt 0)ᵀ * m4RealInt l = m4DoublePrimeInt l := by decide
  have hmub : IsMUBFamily (fun l ↦ orthonormalBasisOfUnitary (U l)) := by
    rw [isMUBFamily_iff]
    intro l m hlm
    rw [areMutuallyUnbiased_iff]
    intro i j
    rw [inner_orthonormalBasisOfUnitary, Real.norm_eq_abs]
    apply abs_eq_inv_sqrt_of_sq
    change (((m4RealMat l)ᴴ * m4RealMat m) i j) ^ 2 = 1 / (4 : ℕ)
    rw [m4RealMat, m4RealMat, Matrix.conjTranspose_smul, star_trivial,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, map_intCast_transpose_mul]
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_pow]
    have h1 : ((((m4RealInt l)ᵀ * m4RealInt m) i j : ℤ) : ℝ) ^ 2 = 1 := by
      exact_mod_cast hdec_mub l m hlm i j
    rw [h1]
    norm_num
  have hmul : ∀ l : Fin 3, ((U 0)⁻¹ * U l : Matrix.unitaryGroup (Fin 4) ℝ).1 = m4DoublePrime l := by
    intro l
    rw [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose]
    change (m4RealMat 0)ᴴ * m4RealMat l = m4DoublePrime l
    rw [m4RealMat, m4RealMat, m4DoublePrime, Matrix.conjTranspose_smul, star_trivial,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, map_intCast_transpose_mul, hdec_dp l]
    norm_num
  refine ⟨hmub, hmul, (isMUBFamily_mul_inv_zero (by norm_num : 0 < 3) U).mpr hmub⟩

end SmallMUBExamples

/-! ### Section 2.2: Explicit `d = 4` RBD Example (L347–382) -/

section ExampleRBD4

/-- The resolvable `(4, 2, 1)`-BIBD of Section 2.2 (L318, L352):
`P_1 = {(0, 1), (2, 3)}`, `P_2 = {(0, 2), (1, 3)}`, `P_3 = {(0, 3), (1, 2)}`. -/
def rbd4 : ResolvableBlockDesign (Fin 4) 3 2 2 1 where
  elem l i j :=
    match l.1, i.1, j.1 with
    | 0, 0, 0 => 0 | 0, 0, _ => 1 | 0, _, 0 => 2 | 0, _, _ => 3
    | 1, 0, 0 => 0 | 1, 0, _ => 2 | 1, _, 0 => 1 | 1, _, _ => 3
    | _, 0, 0 => 0 | _, 0, _ => 3 | _, _, 0 => 1 | _, _, _ => 2
  elem_injective l i j₁ j₂ h := by
    fin_cases l <;> fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;> simp_all
  disjoint_in_class l i₁ i₂ hi := by
    fin_cases l <;> fin_cases i₁ <;> fin_cases i₂ <;> first | exact absurd rfl hi | decide
  cover_class l x := by
    fin_cases l <;> fin_cases x <;> decide
  inter_card_le l₁ l₂ hl i₁ i₂ := by
    fin_cases l₁ <;> fin_cases l₂ <;> first | exact absurd rfl hl |
      (fin_cases i₁ <;> fin_cases i₂ <;> decide)

/-- **Section 2.2 (`d = 4` RBD-to-MUB example, L347–382)**: applying Construction `ch6:cons:1` to
`rbd4` with `H₂ = hadamard2Real` produces the exact matrices `M'_1, M'_2, M'_3`, whose columns form
a real MUB family of size `3` in `ℝ⁴`. -/
theorem example_d4_rbd_mub :
    let U : Fin 3 → Fin 2 → Matrix.unitaryGroup (Fin 2) ℝ :=
      fun _ _ ↦ ⟨hadamard2Real, hadamard2Real_mem_unitaryGroup⟩
    (∀ l : Fin 3, rbdMatrix rbd4 U rfl l = m4RealMat l) ∧
    IsMUBFamily (rbdBasis rbd4 U rfl) := by
  intro U
  have hmat : ∀ l : Fin 3, rbdMatrix rbd4 U rfl l = m4RealMat l := by
    intro l
    ext x col
    rcases rbd4.cover_class l x with ⟨ix, jx, rfl⟩
    let eCol : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv.trans (finCongr rfl)
    rcases eCol.surjective col with ⟨⟨ic, ac⟩, rfl⟩
    have hinv_x : (rbd4.classEquiv l).symm (rbd4.elem l ix jx) = (ix, jx) := by
      rw [← rbd4.classEquiv_apply l ix jx, Equiv.symm_apply_apply]
    have hinv_c : (finProdFinEquiv.trans (finCongr (rfl : 2 * 2 = 4))).symm (eCol (ic, ac)) =
        (ic, ac) := eCol.symm_apply_apply (ic, ac)
    rw [rbdMatrix_apply, hinv_x, hinv_c]
    fin_cases l <;> fin_cases ix <;> fin_cases jx <;> fin_cases ic <;> fin_cases ac <;>
      simp [rbd4, eCol, m4RealMat, m4RealInt, hadamard2Real, mat2, mat4, U, finProdFinEquiv]
  refine ⟨hmat, ?_⟩
  have heq_u : ∀ l : Fin 3, rbdUnitary rbd4 U rfl l =
      ⟨m4RealMat l, m4RealMat_mem_unitaryGroup l⟩ := fun l ↦
    Subtype.ext (by rw [coe_rbdUnitary]; exact hmat l)
  have heq_b : rbdBasis rbd4 U rfl =
      fun l ↦ orthonormalBasisOfUnitary ⟨m4RealMat l, m4RealMat_mem_unitaryGroup l⟩ := by
    funext l
    rw [rbdBasis_eq, heq_u]
  rw [heq_b]
  exact example_d4_real_mub_and_transform.1

end ExampleRBD4

/-! ### Section 3.3 Examples: `d = 79 · 3^4` and `d = 43 · 3^4` (L817–822) -/

section Section33Examples

/-- **Section 3.3 Example (`k = 79, s = 3^4 = 81`, L817–818)**: unconditionally (using the Paley
Type I Hadamard matrix `H₈₀`), there exist `81 = ⌈√(79 · 81)⌉ + 1` real orthonormal bases in
`ℝ^(79 · 81)` forming a `β`-ARMUB family with `β < 1.252`, whereas no pair of exact real MUBs
exists in `ℝ^(79 · 81)`. -/
theorem example_d_79_81 :
    ⌈Real.sqrt (79 * 81 : ℕ)⌉₊ + 1 = 81 ∧
    (¬ ∃ M₁ M₂ : OrthonormalBasis (Fin (79 * 81)) ℝ (EuclideanSpace ℝ (Fin (79 * 81))),
        AreMutuallyUnbiased M₁ M₂) ∧
    ∃ (β : ℝ) (M : Fin 81 → OrthonormalBasis (Fin (79 * 81)) ℝ (EuclideanSpace ℝ (Fin (79 * 81)))),
      IsBetaARMUB β M ∧ β < 1.252 ∧ IsBetaARMUB 1.252 M := by
  have hceil : ⌈Real.sqrt (79 * 81 : ℕ)⌉₊ = 80 := by
    apply le_antisymm
    · rw [Nat.ceil_le, Real.sqrt_le_iff]
      exact ⟨by norm_num, by norm_num⟩
    · have hgt : (79 : ℝ) < Real.sqrt (79 * 81 : ℕ) := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hlt : 79 < ⌈Real.sqrt (79 * 81 : ℕ)⌉₊ := Nat.lt_ceil.mpr hgt
      omega
  have h79_pp : IsPrimePow 79 := (by decide : Nat.Prime 79).isPrimePow
  have h81_pp : IsPrimePow 81 := by
    rw [show (81 : ℕ) = 3 ^ 4 by norm_num]
    exact Nat.prime_three.isPrimePow.pow (by norm_num)
  obtain ⟨H, hH⟩ := exists_paley_hadamard h79_pp (by norm_num)
  obtain ⟨Y, hY, hdev_lt, _⟩ :=
    exists_epsHadamard_four_mul_sub (n := 20) (t := 1) (by norm_num) (Or.inl rfl) hH
  set ε := hadamardDeviation Y
  have hε_nn : 0 ≤ ε := hadamardDeviation_nonneg Y
  have hε_lt : ε < 1 / (2 * Real.sqrt 20) := by
    rw [rhoCoeff_one, div_div] at hdev_lt
    exact hdev_lt
  obtain ⟨M, hM, _⟩ := armub_of_epsHadamard (k := 79) (s := 81) (by norm_num) (by norm_num)
    h81_pp hY hε_nn
  have hbeta_lt : Real.sqrt ((81 : ℝ) / 79) * (1 + ε) ^ 2 < 1.252 := by
    have hsqrt20 : (4472 / 1000 : ℝ) < Real.sqrt 20 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hε_bound : ε < 1000 / 8944 := by
      have : 1 / (2 * Real.sqrt 20) < 1000 / 8944 := by
        rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    have hrat_bound : Real.sqrt ((81 : ℝ) / 79) < 10126 / 10000 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsq_bound : (1 + ε) ^ 2 < (1 + 1000 / 8944 : ℝ) ^ 2 := by nlinarith
    have hsqrt_nn : 0 ≤ Real.sqrt ((81 : ℝ) / 79) := Real.sqrt_nonneg _
    nlinarith
  refine ⟨by omega, not_exists_real_mub_pair_of_not_four_dvd (by norm_num) (by norm_num),
    Real.sqrt ((81 : ℝ) / 79) * (1 + ε) ^ 2, M, hM, hbeta_lt, hM.mono hbeta_lt.le⟩

/-- **Section 3.3 Example (`k = 43, s = 3^4 = 81`, L821)**: unconditionally (using the Paley
Type I Hadamard matrix `H₄₄`), there exist `81` real orthonormal bases in `ℝ^(43 · 81)` forming a
`β`-ARMUB family with Theorem 2 bound `β < 1.818` and sharp `t = 1` bound `IsBetaARMUB 1.716 M`,
whereas no pair of exact real MUBs exists in `ℝ^(43 · 81)`. -/
theorem example_d_43_81 :
    (¬ ∃ M₁ M₂ : OrthonormalBasis (Fin (43 * 81)) ℝ (EuclideanSpace ℝ (Fin (43 * 81))),
        AreMutuallyUnbiased M₁ M₂) ∧
    ∃ M : Fin 81 → OrthonormalBasis (Fin (43 * 81)) ℝ (EuclideanSpace ℝ (Fin (43 * 81))),
      IsBetaARMUB 1.716 M ∧ IsBetaARMUB 1.818 M := by
  have h43_pp : IsPrimePow 43 := (by decide : Nat.Prime 43).isPrimePow
  have h81_pp : IsPrimePow 81 := by
    rw [show (81 : ℕ) = 3 ^ 4 by norm_num]
    exact Nat.prime_three.isPrimePow.pow (by norm_num)
  obtain ⟨H0, hH0⟩ := exists_paley_hadamard h43_pp (by norm_num)
  obtain ⟨H, hH, hrow0, hcol0⟩ := exists_normalized_hadamard (n := 11) (by norm_num) hH0
  have hrow0' : ∀ j : Fin (4 * 11), H 0 j = 1 := hrow0
  have hcol0' : ∀ i : Fin (4 * 11), H i 0 = 1 := hcol0
  have hU : blockU (by omega : 1 ≤ 4 * 11) H = 1 := by
    ext i j; fin_cases i; fin_cases j
    have hsp0 : splitBlockEquiv (by omega : 1 ≤ 4 * 11) (.inl 0) = 0 :=
      Fin.ext (by rw [splitBlockEquiv_inl_val]; rfl)
    simp [blockU_apply, hsp0, hrow0']
  have h1 := case1_Y₁_epsHadamard (n := 11) (by norm_num) hH hU
  let Y : Matrix (Fin 43) (Fin 43) ℝ := hadamardReductionY₁ (by omega : 1 ≤ 4 * 11) H
  let D := affinePlaneRBD (k := 43) (s := 81) h81_pp (by norm_num)
  let U : Fin 81 → Fin 81 → Matrix.unitaryGroup (Fin 43) ℝ :=
    fun _ _ ↦ orthogonalToUnitary Y h1.1
  set s : ℝ := Real.sqrt 44
  have hs_eq : Real.sqrt (4 * 11 : ℕ) = s := by norm_num [s]
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hform := case1_Y₁_formula (n := 11) (by norm_num) hU
  have hY_entry_le : ∀ i j : Fin 43, |Y i j| ≤ (s + 2) / (s * (s + 1)) := by
    intro i j
    have hval := congr_fun (congr_fun hform i) j
    have hsp0 : splitBlockEquiv (by omega : 1 ≤ 4 * 11) (.inl 0) = 0 :=
      Fin.ext (by rw [splitBlockEquiv_inl_val]; rfl)
    have hWV : (blockW (by omega : 1 ≤ 4 * 11) H * blockV (by omega : 1 ≤ 4 * 11) H) i j = 1 := by
      simp [Matrix.mul_apply, blockW_apply, blockV_apply, hsp0, hrow0', hcol0']
    have hD_pm : blockD (by omega : 1 ≤ 4 * 11) H i j = 1 ∨
        blockD (by omega : 1 ≤ 4 * 11) H i j = -1 := by
      rw [blockD_apply]
      rcases Unitary.mem_iff_eq_one_or_eq_neg_one.mp
          (hH.apply_mem (splitBlockEquiv (by omega : 1 ≤ 4 * 11) (.inr i))
            (splitBlockEquiv (by omega : 1 ≤ 4 * 11) (.inr j))) with h | h <;>
        simp [h]
    have hYij : Y i j = s⁻¹ * (blockD (by omega : 1 ≤ 4 * 11) H i j - (s + 1)⁻¹) := by
      have hval' : hadamardReductionY₁ (by omega : 1 ≤ 4 * 11) H i j =
          (Real.sqrt (4 * 11 : ℕ))⁻¹ *
            (blockD (by omega : 1 ≤ 4 * 11) H i j - (Real.sqrt (4 * 11 : ℕ) + 1)⁻¹ * 1) := by
        simpa [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, hWV] using hval
      simpa [Y, hs_eq, mul_one] using hval'
    rw [hYij]
    rcases hD_pm with hD | hD
    · rw [hD]
      have hpos1 : 0 ≤ s⁻¹ * (1 - (s + 1)⁻¹) := by
        have : (s + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        exact mul_nonneg (inv_nonneg.mpr hs_pos.le) (by linarith)
      rw [abs_of_nonneg hpos1]
      have heq1 : s⁻¹ * (1 - (s + 1)⁻¹) = 1 / (s + 1) := by
        field_simp [hs_pos.ne', (by linarith : s + 1 ≠ 0)]; ring
      rw [heq1, div_le_div_iff₀ (by linarith) (by positivity)]
      nlinarith
    · rw [hD]
      have hneg1 : s⁻¹ * (-1 - (s + 1)⁻¹) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hs_pos.le) (by
          have : 0 < (s + 1)⁻¹ := inv_pos.mpr (by linarith); linarith)
      rw [abs_of_nonpos hneg1]
      have heq2 : -(s⁻¹ * (-1 - (s + 1)⁻¹)) = (s + 2) / (s * (s + 1)) := by
        field_simp [hs_pos.ne', (by linarith : s + 1 ≠ 0)]; ring
      rw [heq2]
  have hB_nn : 0 ≤ (s + 2) / (s * (s + 1)) := by positivity
  have hsharp : IsBetaARMUB 1.716 (rbdBasis D U (mul_comm 81 43)) := by
    rw [isBetaARMUB_iff]
    intro l₁ l₂ hl col₁ col₂
    have hB : ∀ (l : Fin 81) (i : Fin 81) (a j : Fin 43),
        ‖(U l i : Matrix (Fin 43) (Fin 43) ℝ) a j‖ ≤ (s + 2) / (s * (s + 1)) := fun _ _ a j ↦ by
      simpa [U, coe_orthogonalToUnitary, Real.norm_eq_abs] using hY_entry_le a j
    have hinner := rbdBasis_inner_le D U (mul_comm 81 43) hl hB_nn hB_nn (hB l₁) (hB l₂) col₁ col₂
    rw [Real.norm_eq_abs, Nat.cast_one, one_mul] at hinner
    refine hinner.trans ?_
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < (43 * 81 : ℕ)))]
    have hs_lt : s < 663326 / 100000 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsd_lt : Real.sqrt (43 * 81 : ℕ) < 59017 / 1000 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hfrac_lt : (s + 2) / (s * (s + 1)) < 17051 / 100000 := by
      rw [div_lt_iff₀ (by positivity)]
      have hs_sq : s * s = 44 := Real.mul_self_sqrt (by norm_num)
      have hexp : s * (s + 1) = 44 + s := by linarith [show s * (s + 1) = s * s + s by ring]
      rw [hexp]
      linarith
    have hsq_lt : (s + 2) / (s * (s + 1)) * ((s + 2) / (s * (s + 1))) <
        (17051 / 100000 : ℝ) ^ 2 := by nlinarith
    have hsd_nn : 0 ≤ Real.sqrt (43 * 81 : ℕ) := Real.sqrt_nonneg _
    nlinarith
  refine ⟨not_exists_real_mub_pair_of_not_four_dvd (by norm_num) (by norm_num),
    rbdBasis D U (mul_comm 81 43), hsharp, hsharp.mono (by norm_num)⟩

/-- **Clarifying witness for Section 3.3 Example (`k = 43, s = 81`, L821)**: for every normalized
`44 × 44` real Hadamard matrix `H` and every `μ = 1` RBD `D` of order `43 · 81` (`81` classes,
`81` blocks of size `43`), the `t = 1` Construction-1 ARMUB family `M` satisfies
`¬ IsBetaARMUB 1.697 M` — in fact an explicit pair of basis vectors has inner product
`((√44 + 2) / (√44 · (√44 + 1)))² > 1.697 / √(43 · 81)` (the paper's `1.697` comes from keeping
`n = 20` instead of `n = 11`). -/
theorem example_d_43_81_exceeds_1697
    {H : Matrix (Fin 44) (Fin 44) ℤ} (hH : H.IsHadamard)
    (hrow0 : ∀ j : Fin 44, H 0 j = 1) (hcol0 : ∀ i : Fin 44, H i 0 = 1)
    (D : ResolvableBlockDesign (Fin (43 * 81)) 81 81 43 1) :
    let Y := hadamardReductionY₁ (by omega : 1 ≤ 4 * 11) H
    have hU : blockU (by omega : 1 ≤ 4 * 11) H = 1 := by
      ext i j; fin_cases i; fin_cases j
      have hsp0 : splitBlockEquiv (by omega : 1 ≤ 4 * 11) (.inl 0) = 0 :=
        Fin.ext (by rw [splitBlockEquiv_inl_val]; rfl)
      simp [blockU_apply, hsp0, hrow0]
    let U : Fin 81 → Fin 81 → Matrix.unitaryGroup (Fin 43) ℝ :=
      fun _ _ ↦ orthogonalToUnitary Y (case1_Y₁_epsHadamard (n := 11) (by norm_num) hH hU).1
    ¬ IsBetaARMUB 1.697 (rbdBasis D U (mul_comm 81 43)) := by
  intro Y hU U hbeta
  set s : ℝ := Real.sqrt 44
  have hs_eq : Real.sqrt (4 * 11 : ℕ) = s := by norm_num [s]
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hsp0 : splitBlockEquiv (by omega : 1 ≤ 4 * 11) (.inl 0) = 0 :=
    Fin.ext (by rw [splitBlockEquiv_inl_val]; rfl)
  have hform := case1_Y₁_formula (n := 11) (by norm_num) hU
  have hex_neg : ∀ j : Fin 43, ∃ i : Fin 43,
      Y i j = -((s + 2) / (s * (s + 1))) := by
    intro j
    let cj : Fin 44 := splitBlockEquiv (by omega : 1 ≤ 4 * 11) (.inr j)
    have hcj0 : cj ≠ 0 := by
      intro h
      have hval := congrArg Fin.val h
      rw [splitBlockEquiv_inr_val] at hval
      simp at hval
    have horth : ∑ a : Fin 44, H a cj = 0 := by
      have hmul := congr_fun (congr_fun hH.conjTranspose_mul 0) cj
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply,
        Matrix.one_apply, hcj0.symm, ↓reduceIte, smul_zero] at hmul
      convert hmul using 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hcol0 a, one_mul]
    have hex_a : ∃ a : Fin 44, H a cj = -1 := by
      by_contra hno
      push Not at hno
      have hall : ∀ a : Fin 44, H a cj = 1 := fun a ↦ by
        rcases Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem a cj) with h | h
        · exact h
        · exact absurd h (hno a)
      simp only [hall, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at horth
      omega
    obtain ⟨a, ha⟩ := hex_a
    have ha0 : a ≠ 0 := by intro h; rw [h, hrow0 cj] at ha; omega
    let i : Fin 43 := ⟨a.1 - 1, by omega⟩
    have hspi : splitBlockEquiv (by omega : 1 ≤ 4 * 11) (.inr i) = a :=
      Fin.ext (by rw [splitBlockEquiv_inr_val]; dsimp [i]; omega)
    refine ⟨i, ?_⟩
    have hval := congr_fun (congr_fun hform i) j
    have hWV : (blockW (by omega : 1 ≤ 4 * 11) H * blockV (by omega : 1 ≤ 4 * 11) H) i j = 1 := by
      simp [Matrix.mul_apply, blockW_apply, blockV_apply, hsp0, hrow0, hcol0]
    have hDij : blockD (by omega : 1 ≤ 4 * 11) H i j = -1 := by
      rw [blockD_apply, hspi]
      change (H a cj : ℝ) = -1
      simp [ha]
    have hYij : Y i j = s⁻¹ * (-1 - (s + 1)⁻¹) := by
      have hval' : hadamardReductionY₁ (by omega : 1 ≤ 4 * 11) H i j =
          (Real.sqrt (4 * 11 : ℕ))⁻¹ *
            (blockD (by omega : 1 ≤ 4 * 11) H i j - (Real.sqrt (4 * 11 : ℕ) + 1)⁻¹ * 1) := by
        simpa [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, hWV] using hval
      rw [hDij] at hval'
      simpa [Y, hs_eq, mul_one] using hval'
    rw [hYij]
    field_simp [hs_pos.ne', (by linarith : s + 1 ≠ 0)]
    ring
  let x₀ : Fin (43 * 81) := 0
  let p₁ := (D.classEquiv 0).symm x₀
  let p₂ := (D.classEquiv 1).symm x₀
  obtain ⟨i₁, hi₁⟩ := hex_neg p₁.2
  obtain ⟨i₂, hi₂⟩ := hex_neg p₂.2
  let eCol : Fin 81 × Fin 43 ≃ Fin (43 * 81) := finProdFinEquiv.trans (finCongr (mul_comm 81 43))
  let col₁ : Fin (43 * 81) := eCol (p₁.1, i₁)
  let col₂ : Fin (43 * 81) := eCol (p₂.1, i₂)
  have hinner_le := (isBetaARMUB_iff 1.697 _).mp hbeta 0 1 (by decide) col₁ col₂
  have hinner_eq : @inner ℝ _ _ (rbdBasis D U (mul_comm 81 43) 0 col₁)
      (rbdBasis D U (mul_comm 81 43) 1 col₂) =
      ((s + 2) / (s * (s + 1))) ^ 2 := by
    rw [rbdBasis_eq, rbdBasis_eq, inner_orthonormalBasisOfUnitary, coe_rbdUnitary, coe_rbdUnitary]
    rw [Matrix.mul_apply]
    have hx₀_unique : ∀ x : Fin (43 * 81), x ≠ x₀ →
        (rbdMatrix D U (mul_comm 81 43) 0)ᴴ col₁ x *
          rbdMatrix D U (mul_comm 81 43) 1 x col₂ = 0 := by
      intro x hne
      simp only [Matrix.conjTranspose_apply, star_trivial, rbdMatrix_apply]
      change (if ((D.classEquiv 0).symm x).1 = (eCol.symm col₁).1 then _ else 0) *
        (if ((D.classEquiv 1).symm x).1 = (eCol.symm col₂).1 then _ else 0) = 0
      simp only [col₁, col₂, Equiv.symm_apply_apply]
      by_cases h1 : ((D.classEquiv 0).symm x).1 = p₁.1
      · by_cases h2 : ((D.classEquiv 1).symm x).1 = p₂.1
        · exfalso
          have hmem : ∀ (l : Fin 81) (i : Fin 81) (y : Fin (43 * 81)),
              ((D.classEquiv l).symm y).1 = i → y ∈ Finset.univ.image (D.elem l i) := by
            intro l i y hf
            set q := (D.classEquiv l).symm y
            have hy : y = D.elem l i q.2 := by
              rw [← hf, ← D.classEquiv_apply l q.1 q.2, Prod.mk.eta, Equiv.apply_symm_apply]
            rw [hy]
            exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          have hx_in : x ∈ Finset.univ.image (D.elem 0 p₁.1) ∩
              Finset.univ.image (D.elem 1 p₂.1) :=
            Finset.mem_inter.mpr ⟨hmem 0 p₁.1 x h1, hmem 1 p₂.1 x h2⟩
          have hx₀_in : x₀ ∈ Finset.univ.image (D.elem 0 p₁.1) ∩
              Finset.univ.image (D.elem 1 p₂.1) :=
            Finset.mem_inter.mpr ⟨hmem 0 p₁.1 x₀ rfl, hmem 1 p₂.1 x₀ rfl⟩
          have hle1 := D.inter_card_le 0 1 (by decide) p₁.1 p₂.1
          exact hne (Finset.card_le_one.mp hle1 x hx_in x₀ hx₀_in)
        · simp [h2]
      · simp [h1]
    rw [Finset.sum_eq_single x₀ (fun x _ hne ↦ hx₀_unique x hne)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [Matrix.conjTranspose_apply, star_trivial, rbdMatrix_apply]
    change (if p₁.1 = (eCol.symm col₁).1 then
        (U 0 (eCol.symm col₁).1 : Matrix (Fin 43) (Fin 43) ℝ) (eCol.symm col₁).2 p₁.2 else 0) *
      (if p₂.1 = (eCol.symm col₂).1 then
        (U 1 (eCol.symm col₂).1 : Matrix (Fin 43) (Fin 43) ℝ) (eCol.symm col₂).2 p₂.2 else 0) = _
    simp only [col₁, col₂, Equiv.symm_apply_apply, ↓reduceIte, U, coe_orthogonalToUnitary, hi₁, hi₂]
    ring
  rw [hinner_eq, abs_of_nonneg (sq_nonneg _)] at hinner_le
  have hsd_pos : 0 < Real.sqrt (43 * 81 : ℕ) := Real.sqrt_pos.mpr (by norm_num)
  have hmul_le : ((s + 2) / (s * (s + 1))) ^ 2 * Real.sqrt (43 * 81 : ℕ) ≤ 1.697 :=
    (le_div_iff₀ hsd_pos).mp hinner_le
  have hs_lt : s < 6634 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs_gt : (6 : ℝ) < s := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsd_gt : (5901 / 100 : ℝ) < Real.sqrt (43 * 81 : ℕ) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hfrac_gt : (17048 / 100000 : ℝ) < (s + 2) / (s * (s + 1)) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hsq_gt : (17048 / 100000 : ℝ) ^ 2 < ((s + 2) / (s * (s + 1))) ^ 2 := by nlinarith
  nlinarith

end Section33Examples

/-! ### Non-Vacuity Witness for Theorem 1 (`epsHadamard_reduction_Y₁`) -/

section NonVacuityWitnesses

/-- Joint intended-domain non-vacuity witness for Theorem 1 (`epsHadamard_reduction_Y₁`): on the
`16 × 16` Sylvester Hadamard matrix (`n = 4`, `t = 1`, `k = 15`), `hadamardReductionY₁` is
orthogonal of order `15`, satisfies `IsEpsHadamard`, and obeys Theorem 1's strict `< 1` and
`t / √k + (2 t² + t / 2) / k` deviation bounds. -/
theorem theorem1_nonvacuity_witness :
    ∃ (H : Matrix (Fin (4 * 4)) (Fin (4 * 4)) ℤ),
      H.IsHadamard ∧
      hadamardReductionY₁ (by omega : 1 ≤ 4 * 4) H ∈ Matrix.orthogonalGroup (Fin 15) ℝ ∧
      hadamardDeviation (hadamardReductionY₁ (by omega : 1 ≤ 4 * 4) H) < 1 := by
  let H : Matrix (Fin (4 * 4)) (Fin (4 * 4)) ℤ := Matrix.sylvesterHadamard ℤ 4
  have hH : H.IsHadamard := Matrix.isHadamard_sylvesterHadamard ℤ 4
  have ht : ((1 : ℕ) : ℝ) < Real.sqrt 4 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hthm1 := epsHadamard_reduction_Y₁ (n := 4) (t := 1) (by omega) ht (by omega) hH
  exact ⟨H, hH, hthm1.1, hthm1.2.2.2.1⟩

end NonVacuityWitnesses

end

end Papers.arxiv_2507_07028
