module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nigel Hitchin, "Remarks on the intersection
   of two quadrics", arXiv:2506.23671, https://arxiv.org/abs/2506.23671. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23671.SymplecticQuotient

import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Parabolic Higgs Field and Symmetric Tensors on the Intersection of Two Quadrics

This module formalizes Section 3 of Nigel Hitchin, *Remarks on the intersection of two quadrics*
(`arXiv:2506.23671`).

## Main declarations

- `higgsField`: the meromorphic Higgs field `\Phi(z) = \sum_i (z - \mu_i)^{-1} (v_i \otimes v_i)`
  (equation `\label{phi}`), together with its explicit action on the symplectic basis `e₁, e₂`
  (Remark 2).
- `integrableFn`: the residue functions
  `f_i = \sum_{j \ne i} (x_i y_j - x_j y_i)^2 / (\mu_i - \mu_j)`, proved invariant under
  conormal shifts `y \mapsto y + t x + s (\mu x)` and projective scaling.
- `trace_higgsField_sq_double_sum`, `trace_higgsField_sq_eq_sum_integrableFn`:
  `\mathrm{tr}(\Phi(z)^2) = -\sum_{i,j} (x_i y_j - x_j y_i)^2 / ((z - \mu_i)(z - \mu_j))`
  and its partial-fraction decomposition `-2 \sum_i f_i / (z - \mu_i)`.
- `rotVec`, `symTensorContract`, `symTensorContract_dq`, `symTensorContract_dq1`:
  the symmetric 2-tensor `s_i` and its contraction with `dq` and `dq_1`, yielding
  `-4 x_i^2 E` on `Q` (hence zero in `T \mathbb{P}^{N-1}`).
- `higgsPhi0`, `higgsPhi1`, `higgsField_asymptotic_remainder`, `trace_higgsPhi0_mul_higgsPhi1`,
  `higgsPhi1_mulVec_sympE2_eq_smul_iff`: asymptotic expansion at `\infty` and
  equivalence of `q_1 = 0`, `\mathrm{tr}(\phi_0 \phi_1) = 0`, and `v_0` being an eigenvector of
  `\phi_1`.

## Source correspondence

- `laumon12.tex`, Section 3 (lines 99–134), including equations
  `\label{phi}` (line 102), `\label{si}` (line 112), `\label{expand}` (line 120), and Remark 2
  (lines 128–132).

## Formalization Notes

None in this section.
-/

public section

namespace Papers.arxiv_2506_23671

open scoped BigOperators Matrix

section ParabolicHiggs

variable {K : Type*} [Field K]

/-- The meromorphic Higgs field `\Phi(z) = \sum_i (z - \mu_i)^{-1} (v_i \otimes v_i)` with
`v_i = x_i e_1 + y_i e_2` (equation `\label{phi}`). -/
def higgsField {N : ℕ} (μ x y : Fin N → K) (z : K) : Matrix (Fin 2) (Fin 2) K :=
  ∑ i : Fin N, (z - μ i)⁻¹ • symSquareToSl (x i • sympE1 + y i • sympE2)

lemma higgsField_def {N : ℕ} (μ x y : Fin N → K) (z : K) :
    higgsField μ x y z =
      ∑ i : Fin N, (z - μ i)⁻¹ • symSquareToSl (x i • sympE1 + y i • sympE2) := by rfl

@[simp]
lemma higgsField_zero_zero {N : ℕ} (μ x y : Fin N → K) (z : K) :
    higgsField μ x y z 0 0 = -∑ i : Fin N, x i * y i / (z - μ i) := by
  simp only [higgsField_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    symSquareToSl_zero_zero, Pi.add_apply, Pi.smul_apply, sympE1_zero, sympE1_one, sympE2_zero,
    sympE2_one, mul_one, mul_zero, add_zero, zero_add, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

@[simp]
lemma higgsField_zero_one {N : ℕ} (μ x y : Fin N → K) (z : K) :
    higgsField μ x y z 0 1 = ∑ i : Fin N, x i ^ 2 / (z - μ i) := by
  simp only [higgsField_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    symSquareToSl_zero_one, Pi.add_apply, Pi.smul_apply, sympE1_zero, sympE2_zero,
    mul_one, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

@[simp]
lemma higgsField_one_zero {N : ℕ} (μ x y : Fin N → K) (z : K) :
    higgsField μ x y z 1 0 = -∑ i : Fin N, y i ^ 2 / (z - μ i) := by
  simp only [higgsField_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    symSquareToSl_one_zero, Pi.add_apply, Pi.smul_apply, sympE1_one, sympE2_one,
    mul_one, mul_zero, zero_add, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

@[simp]
lemma higgsField_one_one {N : ℕ} (μ x y : Fin N → K) (z : K) :
    higgsField μ x y z 1 1 = ∑ i : Fin N, x i * y i / (z - μ i) := by
  simp only [higgsField_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    symSquareToSl_one_one, Pi.add_apply, Pi.smul_apply, sympE1_zero, sympE1_one, sympE2_zero,
    sympE2_one, mul_one, mul_zero, add_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Action of `\Phi(z)` on `e_1` (Section 3, Remark 2). -/
theorem higgsField_mulVec_sympE1 {N : ℕ} (μ x y : Fin N → K) (z : K) :
    (higgsField μ x y z).mulVec sympE1 =
      (-(∑ i : Fin N, x i * y i / (z - μ i))) • sympE1 +
        (-(∑ i : Fin N, y i ^ 2 / (z - μ i))) • sympE2 := by
  ext i
  match i with
  | 0 => simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  | 1 => simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Action of `\Phi(z)` on `e_2` (Section 3, Remark 2). -/
theorem higgsField_mulVec_sympE2 {N : ℕ} (μ x y : Fin N → K) (z : K) :
    (higgsField μ x y z).mulVec sympE2 =
      (∑ i : Fin N, x i ^ 2 / (z - μ i)) • sympE1 +
        (∑ i : Fin N, x i * y i / (z - μ i)) • sympE2 := by
  ext i
  match i with
  | 0 => simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  | 1 => simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The Higgs field `\Phi(z)` is traceless. -/
@[simp]
theorem trace_higgsField {N : ℕ} (μ x y : Fin N → K) (z : K) :
    (higgsField μ x y z).trace = 0 := by
  simp [Matrix.trace, Fin.sum_univ_two]

/-- Sum of finite residues of `\Phi`: when `m(v, v_0) = 0`, the residue at `\infty` is the
nilpotent matrix `v_0 \otimes v_0`. -/
theorem higgsField_residue_infinity {N : ℕ} {v : Fin N → Fin 2 → K} {v₀ : Fin 2 → K}
    (hm : momentMap v v₀ = 0) :
    -(∑ i : Fin N, symSquareToSl (v i)) = symSquareToSl v₀ ∧
      (symSquareToSl v₀) * (symSquareToSl v₀) = 0 := by
  refine ⟨?_, symSquareToSl_sq v₀⟩
  rw [momentMap_def] at hm
  exact neg_eq_of_add_eq_zero_right (by rwa [add_comm] at hm)

/-- The `i`-th Poisson-commuting quadratic function
`f_i(x, y) = \sum_{j \ne i} (x_i y_j - x_j y_i)^2 / (\mu_i - \mu_j)` on `T^* X`. -/
def integrableFn {N : ℕ} (μ x y : Fin N → K) (i : Fin N) : K :=
  ∑ j ∈ Finset.univ.erase i, (x i * y j - x j * y i) ^ 2 / (μ i - μ j)

lemma integrableFn_def {N : ℕ} (μ x y : Fin N → K) (i : Fin N) :
    integrableFn μ x y i =
      ∑ j ∈ Finset.univ.erase i, (x i * y j - x j * y i) ^ 2 / (μ i - μ j) := by rfl

/-- Invariance of `f_i` under the unipotent shift `y \mapsto y + t x`. -/
theorem integrableFn_shift_x {N : ℕ} (μ x y : Fin N → K) (t : K) (i : Fin N) :
    integrableFn μ x (y + t • x) i = integrableFn μ x y i := by
  rw [integrableFn_def, integrableFn_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h : x i * (y j + t * x j) - x j * (y i + t * x i) = x i * y j - x j * y i := by ring
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h]

/-- Invariance of `f_i` under the conormal shift `y \mapsto y + s (\mu x)` on `Q \cap Q_1`
for cotangent vectors satisfying `\sum x_k y_k = 0`. -/
theorem integrableFn_shift_muScale {N : ℕ} {μ x y : Fin N → K} (hμ : Function.Injective μ)
    (hx : OnQuadricIntersection μ x) (hy : y ∈ cotangentAmbient x) (s : K) (i : Fin N) :
    integrableFn μ x (y + s • muScale μ x) i = integrableFn μ x y i := by
  rw [integrableFn_def, integrableFn_def]
  obtain ⟨_, hq, hq1⟩ := (onQuadricIntersection_iff μ x).mp hx
  have hxy : ∑ j : Fin N, x j * y j = 0 := mem_cotangentAmbient_iff.mp hy
  have hterm : ∀ j ∈ Finset.univ.erase i,
      (x i * (y + s • muScale μ x) j - x j * (y + s • muScale μ x) i) ^ 2 / (μ i - μ j) =
      (x i * y j - x j * y i) ^ 2 / (μ i - μ j) -
        2 * s * x i * x j * (x i * y j - x j * y i) +
        s ^ 2 * (μ i - μ j) * x i ^ 2 * x j ^ 2 := by
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hμne : μ i - μ j ≠ 0 := sub_ne_zero.mpr fun h ↦ hji (hμ h).symm
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, muScale_apply]
    field_simp [hμne]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hlin : ∑ j ∈ Finset.univ.erase i, 2 * s * x i * x j * (x i * y j - x j * y i) = 0 := by
    have h1 : ∑ j ∈ Finset.univ.erase i, 2 * s * x i * x j * (x i * y j - x j * y i) =
        ∑ j : Fin N, 2 * s * x i * x j * (x i * y j - x j * y i) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      ring
    rw [h1]
    calc
      ∑ j : Fin N, 2 * s * x i * x j * (x i * y j - x j * y i)
        = (2 * s * x i ^ 2) * (∑ j : Fin N, x j * y j) -
            (2 * s * x i * y i) * (∑ j : Fin N, x j ^ 2) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by rw [hxy, hq]; ring
  have hquad : ∑ j ∈ Finset.univ.erase i, s ^ 2 * (μ i - μ j) * x i ^ 2 * x j ^ 2 = 0 := by
    have h1 : ∑ j ∈ Finset.univ.erase i, s ^ 2 * (μ i - μ j) * x i ^ 2 * x j ^ 2 =
        ∑ j : Fin N, s ^ 2 * (μ i - μ j) * x i ^ 2 * x j ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      ring
    rw [h1]
    calc
      ∑ j : Fin N, s ^ 2 * (μ i - μ j) * x i ^ 2 * x j ^ 2
        = (s ^ 2 * μ i * x i ^ 2) * (∑ j : Fin N, x j ^ 2) -
            (s ^ 2 * x i ^ 2) * (∑ j : Fin N, μ j * x j ^ 2) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by rw [hq, hq1]; ring
  rw [hlin, hquad]
  ring

/-- Invariance of `f_i` under adding any element of the conormal subspace `span{x, \mu x}`. -/
theorem integrableFn_conormal_invariant {N : ℕ} {μ x y w : Fin N → K} (hμ : Function.Injective μ)
    (hx : OnQuadricIntersection μ x) (hy : y ∈ cotangentAmbient x)
    (hw : w ∈ conormalSubspace μ x) (i : Fin N) :
    integrableFn μ x (y + w) i = integrableFn μ x y i := by
  rcases mem_conormalSubspace_iff.mp hw with ⟨t, s, rfl⟩
  rw [← add_assoc, integrableFn_shift_muScale hμ hx]
  · exact integrableFn_shift_x μ x y t i
  · exact (cotangentAmbient x).add_mem hy
      (conormalSubspace_le_cotangentAmbient hx
        (mem_conormalSubspace_iff.mpr ⟨t, 0, by simp⟩))

/-- Projective scaling invariance `f_i(c x, c^{-1} y) = f_i(x, y)`. -/
theorem integrableFn_scale {N : ℕ} (μ x y : Fin N → K) {c : K} (hc : c ≠ 0) (i : Fin N) :
    integrableFn μ (c • x) (c⁻¹ • y) i = integrableFn μ x y i := by
  rw [integrableFn_def, integrableFn_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  have h : c * x i * (c⁻¹ * y j) - c * x j * (c⁻¹ * y i) = x i * y j - x j * y i := by
    field_simp [hc]
  rw [h]

/-- Quadratic homogeneity of `f_i` in the cotangent variable `y`. -/
theorem integrableFn_smul_y {N : ℕ} (μ x y : Fin N → K) (c : K) (i : Fin N) :
    integrableFn μ x (c • y) i = c ^ 2 * integrableFn μ x y i := by
  rw [integrableFn_def, integrableFn_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Trace of `\Phi(z)^2` as the double sum
`-\sum_{i,j} (x_i y_j - x_j y_i)^2 / ((z - \mu_i)(z - \mu_j))` (Section 3, line 107). -/
theorem trace_higgsField_sq_double_sum {N : ℕ} (μ x y : Fin N → K) (z : K) :
    (higgsField μ x y z * higgsField μ x y z).trace =
      -∑ i : Fin N, ∑ j : Fin N,
        (x i * y j - x j * y i) ^ 2 / ((z - μ i) * (z - μ j)) := by
  have htr : (higgsField μ x y z * higgsField μ x y z).trace =
      2 * ((∑ i : Fin N, x i * y i / (z - μ i)) ^ 2 -
        (∑ i : Fin N, x i ^ 2 / (z - μ i)) * (∑ j : Fin N, y j ^ 2 / (z - μ j))) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
      higgsField_zero_zero, higgsField_zero_one, higgsField_one_zero, higgsField_one_one]
    ring
  rw [htr]
  have h1 : (∑ i : Fin N, x i * y i / (z - μ i)) ^ 2 =
      ∑ i : Fin N, ∑ j : Fin N,
        (x i * y i * x j * y j) / ((z - μ i) * (z - μ j)) := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [div_mul_div_comm]; ring
  have h2 : (∑ i : Fin N, x i ^ 2 / (z - μ i)) * (∑ j : Fin N, y j ^ 2 / (z - μ j)) =
      ∑ i : Fin N, ∑ j : Fin N,
        (x i ^ 2 * y j ^ 2) / ((z - μ i) * (z - μ j)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [div_mul_div_comm]
  have h3 : (∑ i : Fin N, x i ^ 2 / (z - μ i)) * (∑ j : Fin N, y j ^ 2 / (z - μ j)) =
      ∑ i : Fin N, ∑ j : Fin N,
        (x j ^ 2 * y i ^ 2) / ((z - μ i) * (z - μ j)) := by
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  calc
    2 * ((∑ i : Fin N, x i * y i / (z - μ i)) ^ 2 -
        (∑ i : Fin N, x i ^ 2 / (z - μ i)) * (∑ j : Fin N, y j ^ 2 / (z - μ j)))
      = 2 * (∑ i : Fin N, ∑ j : Fin N,
            (x i * y i * x j * y j) / ((z - μ i) * (z - μ j))) -
          (∑ i : Fin N, ∑ j : Fin N,
            (x i ^ 2 * y j ^ 2) / ((z - μ i) * (z - μ j))) -
          (∑ i : Fin N, ∑ j : Fin N,
            (x j ^ 2 * y i ^ 2) / ((z - μ i) * (z - μ j))) := by
          rw [← h1, ← h2, ← h3]; ring
    _ = -∑ i : Fin N, ∑ j : Fin N,
          (x i * y j - x j * y i) ^ 2 / ((z - μ i) * (z - μ j)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
            ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
            ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Partial-fraction decomposition `\mathrm{tr}(\Phi(z)^2) = -2 \sum_i f_i(x, y) / (z - \mu_i)`,
identifying `f_i` (up to the factor `-2`) as the residue of `\mathrm{tr}(\Phi^2)` at `z = \mu_i`. -/
theorem trace_higgsField_sq_eq_sum_integrableFn {N : ℕ} {μ : Fin N → K}
    (hμ : Function.Injective μ) (x y : Fin N → K) {z : K} (hz : ∀ i : Fin N, z ≠ μ i) :
    (higgsField μ x y z * higgsField μ x y z).trace =
      -2 * ∑ i : Fin N, integrableFn μ x y i / (z - μ i) := by
  rw [trace_higgsField_sq_double_sum]
  have hpf : ∑ i : Fin N, ∑ j : Fin N,
      (x i * y j - x j * y i) ^ 2 / ((z - μ i) * (z - μ j)) =
      2 * ∑ i : Fin N, integrableFn μ x y i / (z - μ i) := by
    have hdiag : ∀ i : Fin N,
        ∑ j : Fin N, (x i * y j - x j * y i) ^ 2 / ((z - μ i) * (z - μ j)) =
        ∑ j ∈ Finset.univ.erase i,
          (x i * y j - x j * y i) ^ 2 / ((z - μ i) * (z - μ j)) := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp
    simp_rw [hdiag]
    have hsplit : ∀ i : Fin N,
        ∑ j ∈ Finset.univ.erase i,
          (x i * y j - x j * y i) ^ 2 / ((z - μ i) * (z - μ j)) =
        (∑ j ∈ Finset.univ.erase i,
          (x i * y j - x j * y i) ^ 2 / (μ i - μ j) / (z - μ i)) -
        (∑ j ∈ Finset.univ.erase i,
          (x i * y j - x j * y i) ^ 2 / (μ i - μ j) / (z - μ j)) := by
      intro i
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have hμne : μ i - μ j ≠ 0 := sub_ne_zero.mpr fun h ↦ hji (hμ h).symm
      have hzi : z - μ i ≠ 0 := sub_ne_zero.mpr (hz i)
      have hzj : z - μ j ≠ 0 := sub_ne_zero.mpr (hz j)
      field_simp [hμne, hzi, hzj]
      ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have hfirst : (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        (x i * y j - x j * y i) ^ 2 / (μ i - μ j) / (z - μ i)) =
        ∑ i : Fin N, integrableFn μ x y i / (z - μ i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integrableFn_def, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hsecond : (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        (x i * y j - x j * y i) ^ 2 / (μ i - μ j) / (z - μ j)) =
        -∑ j : Fin N, integrableFn μ x y j / (z - μ j) := by
      have hite : ∀ i : Fin N,
          ∑ j ∈ Finset.univ.erase i,
            (x i * y j - x j * y i) ^ 2 / (μ i - μ j) / (z - μ j) =
          ∑ j : Fin N,
            if j = i then 0
            else (x i * y j - x j * y i) ^ 2 / (μ i - μ j) / (z - μ j) := by
        intro i
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun j hj ↦ (ite_eq_right_iff.mpr fun h ↦
          absurd h (Finset.ne_of_mem_erase hj)).symm
      simp_rw [hite]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integrableFn_def, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_neg_distrib]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hij]
      have hμne : μ j - μ i ≠ 0 := sub_ne_zero.mpr fun h ↦ hij (hμ h).symm
      have hμne' : μ i - μ j ≠ 0 := sub_ne_zero.mpr fun h ↦ hij (hμ h)
      have hzj : z - μ j ≠ 0 := sub_ne_zero.mpr (hz j)
      field_simp [hμne, hμne', hzj]
      ring
    rw [hfirst, hsecond]
    ring
  rw [hpf]
  ring

section SymmetricTensor

/-- Tangent vector `X_{ij}(x) = x_i e_j - x_j e_i` corresponding to the rotation vector field
`x_i \partial_j - x_j \partial_i` at `x`. -/
def rotVec {N : ℕ} (x : Fin N → K) (i j : Fin N) : Fin N → K :=
  x i • Pi.single j 1 - x j • Pi.single i 1

lemma rotVec_def {N : ℕ} (x : Fin N → K) (i j : Fin N) :
    rotVec x i j = x i • Pi.single j 1 - x j • Pi.single i 1 := by rfl

/-- Pairing of any covector `\omega` with `X_{ij}(x)` equals `x_i \omega_j - x_j \omega_i`. -/
@[simp]
lemma dotProduct_rotVec {N : ℕ} (ω x : Fin N → K) (i j : Fin N) :
    dotProduct ω (rotVec x i j) = x i * ω j - x j * ω i := by
  simp only [rotVec_def, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- `X_{ij}` is tangent to the quadric `Q`: `\langle dq(x), X_{ij}(x) \rangle = 0`. -/
theorem dotProduct_dq_rotVec {N : ℕ} (x : Fin N → K) (i j : Fin N) :
    dotProduct (fun k ↦ 2 * x k) (rotVec x i j) = 0 := by
  rw [dotProduct_rotVec]
  ring

/-- Pairing of `dq_1(x)` with `X_{ij}(x)`: `2 (\mu_j - \mu_i) x_i x_j`. -/
theorem dotProduct_dq1_rotVec {N : ℕ} (μ x : Fin N → K) (i j : Fin N) :
    dotProduct (fun k ↦ 2 * μ k * x k) (rotVec x i j) = 2 * (μ j - μ i) * x i * x j := by
  rw [dotProduct_rotVec]
  ring

/-- Contraction of the symmetric 2-tensor `s_i = \sum_{j \ne i} X_{ij}^2 / (\mu_i - \mu_j)`
(equation `\label{si}`) with a covector `\omega` at `x`:
`\iota_\omega(s_i) = 2 \sum_{j \ne i} \langle \omega, X_{ij} \rangle X_{ij} / (\mu_i - \mu_j)`. -/
def symTensorContract {N : ℕ} (μ x : Fin N → K) (i : Fin N) (ω : Fin N → K) : Fin N → K :=
  ∑ j ∈ Finset.univ.erase i,
    (2 * dotProduct ω (rotVec x i j) / (μ i - μ j)) • rotVec x i j

lemma symTensorContract_def {N : ℕ} (μ x : Fin N → K) (i : Fin N) (ω : Fin N → K) :
    symTensorContract μ x i ω =
      ∑ j ∈ Finset.univ.erase i,
        (2 * dotProduct ω (rotVec x i j) / (μ i - μ j)) • rotVec x i j := by rfl

/-- Contraction of `s_i` with `dq` vanishes identically (so `s_i` is tangent to `Q`). -/
theorem symTensorContract_dq {N : ℕ} (μ x : Fin N → K) (i : Fin N) :
    symTensorContract μ x i (fun k ↦ 2 * x k) = 0 := by
  rw [symTensorContract_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [dotProduct_dq_rotVec]
  simp

/-- Contraction of `s_i` with `dq_1`: equals `-4 x_i^2 x + 4 x_i q(x) e_i`, hence `-4 x_i^2 E`
on the quadric `Q`, which vanishes in `T \mathbb{P}^{N-1}` (Section 3, lines 114–116). -/
theorem symTensorContract_dq1 {N : ℕ} {μ : Fin N → K} (hμ : Function.Injective μ)
    (x : Fin N → K) (i : Fin N) :
    symTensorContract μ x i (fun k ↦ 2 * μ k * x k) =
      (-4 * x i ^ 2) • x + (4 * x i * quadricForm K N x) • Pi.single i 1 := by
  rw [symTensorContract_def]
  have hterm : ∀ j ∈ Finset.univ.erase i,
      (2 * dotProduct (fun k ↦ 2 * μ k * x k) (rotVec x i j) / (μ i - μ j)) • rotVec x i j =
      (-4 * x i * x j) • rotVec x i j := by
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hμne : μ i - μ j ≠ 0 := sub_ne_zero.mpr fun h ↦ hji (hμ h).symm
    rw [dotProduct_dq1_rotVec]
    congr 1
    field_simp [hμne]
    ring
  rw [Finset.sum_congr rfl hterm]
  ext k
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, rotVec_def,
    Pi.sub_apply, Pi.single_apply, quadricForm_apply]
  by_cases hki : k = i
  · subst hki
    simp only [ite_true, mul_one]
    have h1 : ∑ j ∈ Finset.univ.erase k,
        (-4 * x k * x j) * (x k * (if k = j then (1 : K) else 0) - x j) =
        ∑ j ∈ Finset.univ.erase k, 4 * x k * x j ^ 2 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.ne_of_mem_erase hj)]
      ring
    rw [h1, ← Finset.mul_sum]
    have hq : ∑ j ∈ Finset.univ.erase k, x j ^ 2 = (∑ j : Fin N, x j ^ 2) - x k ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      ring
    rw [hq]
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hki, mul_zero, add_zero]
    have hkmem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩
    rw [← Finset.add_sum_erase _ _ hkmem]
    have hrest : ∑ j ∈ (Finset.univ.erase i).erase k,
        (-4 * x i * x j) * (x i * (if k = j then (1 : K) else 0) - x j * 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.ne_of_mem_erase hj)]
      ring
    rw [hrest, add_zero]
    simp only [↓reduceIte]
    ring

/-- On the quadric `Q`, the contraction of `s_i` with `dq_1` is the Euler multiple `-4 x_i^2 x`. -/
theorem symTensorContract_dq1_onQuadric {N : ℕ} {μ : Fin N → K} (hμ : Function.Injective μ)
    {x : Fin N → K} (hx : OnQuadric x) (i : Fin N) :
    symTensorContract μ x i (fun k ↦ 2 * μ k * x k) = (-4 * x i ^ 2) • x := by
  have hq : quadricForm K N x = 0 := (onQuadric_def x).mp hx |>.2
  rw [symTensorContract_dq1 hμ x i, hq]
  simp

end SymmetricTensor

section ExpansionAtInfinity

/-- Leading coefficient `\phi_0 = \sum_i v_i \otimes v_i` in the expansion
`\Phi(z) = \phi_0 z^{-1} + \phi_1 z^{-2} + \cdots`. -/
def higgsPhi0 {N : ℕ} (x y : Fin N → K) : Matrix (Fin 2) (Fin 2) K :=
  ∑ i : Fin N, symSquareToSl (x i • sympE1 + y i • sympE2)

/-- Subleading coefficient `\phi_1 = \sum_i \mu_i (v_i \otimes v_i)` in the expansion
at `\infty`. -/
def higgsPhi1 {N : ℕ} (μ x y : Fin N → K) : Matrix (Fin 2) (Fin 2) K :=
  ∑ i : Fin N, μ i • symSquareToSl (x i • sympE1 + y i • sympE2)

lemma higgsPhi0_def {N : ℕ} (x y : Fin N → K) :
    higgsPhi0 x y = ∑ i : Fin N, symSquareToSl (x i • sympE1 + y i • sympE2) := by rfl

lemma higgsPhi1_def {N : ℕ} (μ x y : Fin N → K) :
    higgsPhi1 μ x y = ∑ i : Fin N, μ i • symSquareToSl (x i • sympE1 + y i • sympE2) := by rfl

/-- Exact algebraic Laurent expansion at `\infty` (equation `\label{expand}`):
`\Phi(z) = z^{-1} \phi_0 + z^{-2} \phi_1 + z^{-2} \sum_i \mu_i^2 (z - \mu_i)^{-1}
(v_i \otimes v_i)`. -/
theorem higgsField_asymptotic_remainder {N : ℕ} (μ x y : Fin N → K) {z : K} (hz0 : z ≠ 0)
    (hz : ∀ i : Fin N, z ≠ μ i) :
    higgsField μ x y z =
      z⁻¹ • higgsPhi0 x y + (z ^ 2)⁻¹ • higgsPhi1 μ x y +
        (z ^ 2)⁻¹ • ∑ i : Fin N,
          (μ i ^ 2 / (z - μ i)) • symSquareToSl (x i • sympE1 + y i • sympE2) := by
  rw [higgsField_def, higgsPhi0_def, higgsPhi1_def, Finset.smul_sum, Finset.smul_sum,
    Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, smul_smul, ← add_smul, ← add_smul]
  congr 1
  have hzi : z - μ i ≠ 0 := sub_ne_zero.mpr (hz i)
  field_simp [hz0, hzi]
  ring

/-- When the moment map vanishes (`m(v, e_2) = 0`), `\phi_0 = -(e_2 \otimes e_2)` and
`\mathrm{tr}(\phi_0 \phi_1) = \sum_i \mu_i x_i^2 = q_1(x)` (Section 3, line 122). -/
theorem trace_higgsPhi0_mul_higgsPhi1 {N : ℕ} {μ x y : Fin N → K}
    (hm : momentMap (fun i ↦ x i • (sympE1 (K := K)) + y i • (sympE2 (K := K)))
      (sympE2 (K := K)) = 0) :
    (higgsPhi0 x y * higgsPhi1 μ x y).trace = quadricForm1 μ x := by
  have hphi0 : higgsPhi0 x y = -symSquareToSl (sympE2 (K := K)) := by
    have h := (higgsField_residue_infinity hm).1
    rw [higgsPhi0_def]
    exact neg_eq_iff_eq_neg.mp h
  rw [hphi0, higgsPhi1_def, Matrix.mul_sum, Matrix.trace_sum, quadricForm1_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.neg_mul, Matrix.trace_smul, Matrix.trace_neg,
    trace_symSquareToSl_mul]
  have hpair : sympForm (sympE2 (K := K)) (x i • sympE1 + y i • sympE2) = -x i := by
    simp [sympForm_apply]
  rw [hpair, smul_eq_mul]
  ring

/-- Action of `\phi_1` on `v_0 = e_2`: `e_2` is an eigenvector of `\phi_1` if and only if
`q_1(x) = 0`, with eigenvalue `\sum_i \mu_i x_i y_i` (Section 3, line 122). -/
theorem higgsPhi1_mulVec_sympE2 {N : ℕ} (μ x y : Fin N → K) :
    (higgsPhi1 μ x y).mulVec sympE2 =
      quadricForm1 μ x • sympE1 + (∑ i : Fin N, μ i * x i * y i) • sympE2 := by
  ext k
  match k with
  | 0 =>
    simp only [higgsPhi1_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, sympE2_zero, sympE2_one, mul_zero, mul_one, zero_add,
      Pi.add_apply, Pi.smul_apply, sympE1_zero, add_zero, symSquareToSl_zero_one,
      quadricForm1_apply]
  | 1 =>
    simp only [higgsPhi1_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, sympE2_zero, sympE2_one, mul_zero, mul_one, zero_add,
      Pi.add_apply, Pi.smul_apply, sympE1_one, symSquareToSl_one_one, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_assoc]

/-- `v_0 = e_2` is an eigenvector of `\phi_1` if and only if `q_1(x) = 0`. -/
theorem higgsPhi1_mulVec_sympE2_eq_smul_iff {N : ℕ} (μ x y : Fin N → K) :
    (∃ c : K, (higgsPhi1 μ x y).mulVec sympE2 = c • sympE2) ↔ quadricForm1 μ x = 0 := by
  rw [higgsPhi1_mulVec_sympE2]
  constructor
  · rintro ⟨c, hc⟩
    have h0 := congr_fun hc 0
    simpa using h0
  · intro hq1
    refine ⟨∑ i : Fin N, μ i * x i * y i, ?_⟩
    rw [hq1, zero_smul, zero_add]

end ExpansionAtInfinity

end ParabolicHiggs

end Papers.arxiv_2506_23671
