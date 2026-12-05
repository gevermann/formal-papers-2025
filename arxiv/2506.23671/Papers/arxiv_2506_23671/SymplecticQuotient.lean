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

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Symplectic Quotient and the Intersection of Two Quadrics

This module formalizes Section 2 of Nigel Hitchin, *Remarks on the intersection
of two quadrics* (`arXiv:2506.23671`).

## Main declarations

- `sympForm`: canonical alternating nondegenerate bilinear form on `Fin 2 → K`.
- `symSquareToSl`: canonical identification of rank-one symmetric tensors `v ⊗ v ∈ S²V` with
  nilpotent traceless `2 × 2` matrices acting by `w ↦ ⟨v, w⟩ v`.
- `momentMap`, `momentMap_eq_zero_iff`: the `SL(2, K)` moment map on `V ⊗ K^(N+1)` and its
  coordinate characterization.
- `unipotentSL2`: the unipotent stabilizer of `e₂` in `SL(2, K)` acting by `yᵢ ↦ yᵢ + t xᵢ`,
  preserving `x ∧ y` and the coadjoint matrix `xᵢ yⱼ - xⱼ yᵢ`.
- `quadricForm`, `quadricForm1`, `OnQuadricIntersection`, `quadricIntersectionLocus`:
  canonical quadratic forms and projective locus of `X = Q ∩ Q₁ ⊂ ℙ^{N-1}`.
- `tangentSubspace`, `cotangentSpace`, `coadjointMatrix`, `support_exists_three_ne_zero`,
  `finrank_cotangentSpace`: tangent/cotangent spaces of `X` and `SO(N)`-equivariant moment map.

## Source correspondence

- `laumon12.tex`, Section 2 (`\label{symp}`, lines 85–98),
  including equation `\label{xy}` (line 94).

## Formalization Notes

None in this section.
-/

public section

namespace Papers.arxiv_2506_23671

open scoped BigOperators Matrix

section SymplecticSpace

variable {K : Type*} [CommRing K]

/-- First standard symplectic basis vector `e₁ = (1, 0)` of `K²`. -/
def sympE1 : Fin 2 → K := ![1, 0]

/-- Second standard symplectic basis vector `e₂ = (0, 1)` of `K²`. -/
def sympE2 : Fin 2 → K := ![0, 1]

@[simp]
lemma sympE1_zero : (sympE1 (K := K)) 0 = 1 := by rfl

@[simp]
lemma sympE1_one : (sympE1 (K := K)) 1 = 0 := by rfl

@[simp]
lemma sympE2_zero : (sympE2 (K := K)) 0 = 0 := by rfl

@[simp]
lemma sympE2_one : (sympE2 (K := K)) 1 = 1 := by rfl

lemma sympE1_def : (sympE1 (K := K)) = ![1, 0] := by rfl

lemma sympE2_def : (sympE2 (K := K)) = ![0, 1] := by rfl

/-- Standard coordinate expansion `v = v 0 • e₁ + v 1 • e₂` in `K²`. -/
lemma fin2_eq_smul_sympE1_add_smul_sympE2 (v : Fin 2 → K) :
    v = v 0 • sympE1 + v 1 • sympE2 := by
  ext i
  fin_cases i <;> simp

/-- Canonical symplectic bilinear form `⟨v, w⟩ = v₀ w₁ - v₁ w₀` on `V = K²`. -/
def sympForm : LinearMap.BilinForm K (Fin 2 → K) :=
  LinearMap.mk₂ K (fun v w ↦ v 0 * w 1 - v 1 * w 0)
    (fun v₁ v₂ w ↦ by simp only [Pi.add_apply]; ring)
    (fun c v w ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun v w₁ w₂ ↦ by simp only [Pi.add_apply]; ring)
    (fun c v w ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

lemma sympForm_def :
    (sympForm (K := K)) = LinearMap.mk₂ K (fun v w ↦ v 0 * w 1 - v 1 * w 0)
      (fun v₁ v₂ w ↦ by simp only [Pi.add_apply]; ring)
      (fun c v w ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun v w₁ w₂ ↦ by simp only [Pi.add_apply]; ring)
      (fun c v w ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring) := by rfl

@[simp]
lemma sympForm_apply (v w : Fin 2 → K) :
    sympForm v w = v 0 * w 1 - v 1 * w 0 := by rfl

/-- The canonical form on `K²` is alternating (`⟨v, v⟩ = 0`). -/
theorem sympForm_isAlt : (sympForm (K := K)).IsAlt := by
  intro v
  simp only [sympForm_apply]
  ring

/-- Skew-symmetry of `sympForm`. -/
lemma sympForm_swap (v w : Fin 2 → K) : sympForm v w = -sympForm w v := by
  simp only [sympForm_apply]
  ring

lemma sympForm_sympE1_sympE2 : sympForm (sympE1 (K := K)) sympE2 = 1 := by
  simp

lemma sympForm_sympE2_sympE1 : sympForm (sympE2 (K := K)) sympE1 = -1 := by
  simp

/-- Nondegeneracy of `sympForm` on `K²`. -/
theorem sympForm_nondegenerate : (sympForm (K := K)).Nondegenerate := by
  refine ⟨fun v hv ↦ ?_, fun w hw ↦ ?_⟩
  · ext i
    fin_cases i
    · simpa using hv sympE2
    · have : -v 1 = 0 := by simpa using hv sympE1
      exact neg_eq_zero.mp this
  · ext i
    fin_cases i
    · have : -w 0 = 0 := by simpa using hw sympE2
      exact neg_eq_zero.mp this
    · simpa using hw sympE1

/-- Invariance of `sympForm` under the action of `SL(2, K)`. -/
theorem sympForm_sl2_invariant (g : Matrix.SpecialLinearGroup (Fin 2) K) (v w : Fin 2 → K) :
    sympForm (g.1.mulVec v) (g.1.mulVec w) = sympForm v w := by
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    have h := Matrix.SpecialLinearGroup.det_coe g
    rwa [Matrix.det_fin_two] at h
  simp only [sympForm_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination (v 0 * w 1 - v 1 * w 0) * hdet

/-- Canonical map `S²V → 𝔰𝔩(V)` sending `v ⊗ v` to the rank-one endomorphism `w ↦ ⟨v, w⟩ v`. -/
def symSquareToSl (v : Fin 2 → K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -(v 0 * v 1)
    | 0, 1 => v 0 ^ 2
    | 1, 0 => -(v 1 ^ 2)
    | 1, 1 => v 0 * v 1

lemma symSquareToSl_def (v : Fin 2 → K) :
    symSquareToSl v = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => -(v 0 * v 1)
      | 0, 1 => v 0 ^ 2
      | 1, 0 => -(v 1 ^ 2)
      | 1, 1 => v 0 * v 1 := by rfl

@[simp]
lemma symSquareToSl_zero_zero (v : Fin 2 → K) : symSquareToSl v 0 0 = -(v 0 * v 1) := by rfl

@[simp]
lemma symSquareToSl_zero_one (v : Fin 2 → K) : symSquareToSl v 0 1 = v 0 ^ 2 := by rfl

@[simp]
lemma symSquareToSl_one_zero (v : Fin 2 → K) : symSquareToSl v 1 0 = -(v 1 ^ 2) := by rfl

@[simp]
lemma symSquareToSl_one_one (v : Fin 2 → K) : symSquareToSl v 1 1 = v 0 * v 1 := by rfl

/-- Action formula `(v ⊗ v)(w) = ⟨v, w⟩ v`. -/
theorem symSquareToSl_mulVec (v w : Fin 2 → K) :
    (symSquareToSl v).mulVec w = sympForm v w • v := by
  ext i
  match i with
  | 0 =>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      symSquareToSl_zero_zero, symSquareToSl_zero_one, sympForm_apply]
    ring
  | 1 =>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      symSquareToSl_one_zero, symSquareToSl_one_one, sympForm_apply]
    ring

/-- Every `v ⊗ v` is traceless (`v ⊗ v ∈ 𝔰𝔩(2, K)`). -/
@[simp]
theorem trace_symSquareToSl (v : Fin 2 → K) : (symSquareToSl v).trace = 0 := by
  simp [Matrix.trace, Fin.sum_univ_two]

/-- Every `v ⊗ v` is nilpotent (`(v ⊗ v)² = 0`). -/
@[simp]
theorem symSquareToSl_sq (v : Fin 2 → K) : symSquareToSl v * symSquareToSl v = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Every `v ⊗ v` has determinant zero. -/
@[simp]
theorem det_symSquareToSl (v : Fin 2 → K) : (symSquareToSl v).det = 0 := by
  simp [Matrix.det_fin_two]
  ring

/-- Trace pairing `tr((v ⊗ v)(w ⊗ w)) = -⟨v, w⟩²`. -/
theorem trace_symSquareToSl_mul (v w : Fin 2 → K) :
    (symSquareToSl v * symSquareToSl w).trace = -(sympForm v w) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
    sympForm_apply, symSquareToSl_zero_zero, symSquareToSl_zero_one,
    symSquareToSl_one_zero, symSquareToSl_one_one]
  ring

/-- `SL(2, K)`-equivariance of `v ↦ v ⊗ v` under conjugation. -/
theorem symSquareToSl_sl2_equivariant (g : Matrix.SpecialLinearGroup (Fin 2) K) (v : Fin 2 → K) :
    symSquareToSl (g.1.mulVec v) = g.1 * symSquareToSl v * g.1⁻¹ := by
  have hmul : symSquareToSl (g.1.mulVec v) * g.1 = g.1 * symSquareToSl v := by
    have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
      have h := Matrix.SpecialLinearGroup.det_coe g
      rwa [Matrix.det_fin_two] at h
    ext i j
    match i, j with
    | 0, 0 =>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, symSquareToSl_zero_zero,
        symSquareToSl_zero_one, symSquareToSl_one_zero, Matrix.mulVec, dotProduct]
      linear_combination -(g.1 0 0 * v 0 + g.1 0 1 * v 1) * v 1 * hdet
    | 0, 1 =>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, symSquareToSl_zero_zero,
        symSquareToSl_zero_one, symSquareToSl_one_one, Matrix.mulVec, dotProduct]
      linear_combination (g.1 0 0 * v 0 + g.1 0 1 * v 1) * v 0 * hdet
    | 1, 0 =>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, symSquareToSl_zero_zero,
        symSquareToSl_one_zero, symSquareToSl_one_one, Matrix.mulVec, dotProduct]
      linear_combination -(g.1 1 0 * v 0 + g.1 1 1 * v 1) * v 1 * hdet
    | 1, 1 =>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, symSquareToSl_zero_one,
        symSquareToSl_one_zero, symSquareToSl_one_one, Matrix.mulVec, dotProduct]
      linear_combination (g.1 1 0 * v 0 + g.1 1 1 * v 1) * v 0 * hdet
  have hinv : g.1 * g.1⁻¹ = 1 := by
    have hunit : IsUnit g.1.det := by simp [Matrix.SpecialLinearGroup.det_coe g]
    exact Matrix.mul_nonsing_inv g.1 hunit
  calc
    symSquareToSl (g.1.mulVec v)
      = symSquareToSl (g.1.mulVec v) * (g.1 * g.1⁻¹) := by rw [hinv, Matrix.mul_one]
    _ = (symSquareToSl (g.1.mulVec v) * g.1) * g.1⁻¹ := by rw [Matrix.mul_assoc]
    _ = g.1 * symSquareToSl v * g.1⁻¹ := by rw [hmul]

/-- Moment map `m(v₁, …, vₙ, v₀) = ∑ᵢ vᵢ ⊗ vᵢ + v₀ ⊗ v₀` for `SL(2, K)` on `V ⊗ K^(N+1)`. -/
def momentMap {N : ℕ} (v : Fin N → Fin 2 → K) (v₀ : Fin 2 → K) : Matrix (Fin 2) (Fin 2) K :=
  symSquareToSl v₀ + ∑ i : Fin N, symSquareToSl (v i)

lemma momentMap_def {N : ℕ} (v : Fin N → Fin 2 → K) (v₀ : Fin 2 → K) :
    momentMap v v₀ = symSquareToSl v₀ + ∑ i : Fin N, symSquareToSl (v i) := by rfl

/-- If `m(v₁, …, vₙ, v₀) = 0`, then `∑ᵢ ⟨vᵢ, v₀⟩² = 0`. -/
theorem sum_sq_sympForm_eq_zero_of_momentMap_eq_zero {N : ℕ} {v : Fin N → Fin 2 → K}
    {v₀ : Fin 2 → K} (hm : momentMap v v₀ = 0) :
    ∑ i : Fin N, (sympForm (v i) v₀) ^ 2 = 0 := by
  have h1 : (momentMap v v₀).mulVec v₀ = 0 := by rw [hm, Matrix.zero_mulVec]
  have h2 : sympForm ((momentMap v v₀).mulVec v₀) v₀ = 0 := by rw [h1]; simp
  have h3 : (momentMap v v₀).mulVec v₀ =
      sympForm v₀ v₀ • v₀ + ∑ i : Fin N, sympForm (v i) v₀ • v i := by
    rw [momentMap_def, Matrix.add_mulVec, symSquareToSl_mulVec]
    congr 1
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    calc
      ∑ j : Fin 2, (∑ i : Fin N, symSquareToSl (v i) k j) * v₀ j
        = ∑ j : Fin 2, ∑ i : Fin N, symSquareToSl (v i) k j * v₀ j := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_mul ..
      _ = ∑ i : Fin N, ∑ j : Fin 2, symSquareToSl (v i) k j * v₀ j := Finset.sum_comm
      _ = ∑ i : Fin N, sympForm (v i) v₀ * v i k := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simpa [Matrix.mulVec, dotProduct] using congr_fun (symSquareToSl_mulVec (v i) v₀) k
  rw [h3, sympForm_isAlt v₀, zero_smul, zero_add] at h2
  simpa [map_sum, map_smul, smul_eq_mul, sq] using h2

/-- Coordinate form of `m(v, e₂) = 0` with `vᵢ = xᵢ e₁ + yᵢ e₂` (equation `\label{xy}`). -/
theorem momentMap_eq_zero_iff {N : ℕ} (x y : Fin N → K) :
    momentMap (fun i ↦ x i • (sympE1 (K := K)) + y i • (sympE2 (K := K))) (sympE2 (K := K)) = 0 ↔
      (∑ i : Fin N, x i ^ 2 = 0) ∧ (∑ i : Fin N, y i ^ 2 = -1) ∧
        (∑ i : Fin N, x i * y i = 0) := by
  let v : Fin N → Fin 2 → K := fun i ↦ x i • sympE1 + y i • sympE2
  have hv0 : ∀ i : Fin N, v i 0 = x i := fun i ↦ by simp [v]
  have hv1 : ∀ i : Fin N, v i 1 = y i := fun i ↦ by simp [v]
  change momentMap v sympE2 = 0 ↔ _
  constructor
  · intro hm
    have h01 : momentMap v sympE2 0 1 = 0 := by simpa using congr_fun (congr_fun hm 0) 1
    have h10 : momentMap v sympE2 1 0 = 0 := by simpa using congr_fun (congr_fun hm 1) 0
    have h11 : momentMap v sympE2 1 1 = 0 := by simpa using congr_fun (congr_fun hm 1) 1
    simp only [momentMap_def, Matrix.add_apply, Matrix.sum_apply, symSquareToSl_zero_one,
      symSquareToSl_one_zero, symSquareToSl_one_one, sympE2_zero, sympE2_one, hv0, hv1]
      at h01 h10 h11
    refine ⟨by simpa using h01, ?_, by simpa using h11⟩
    rw [Finset.sum_neg_distrib] at h10
    linear_combination -h10
  · rintro ⟨hx, hy, hxy⟩
    ext a b
    match a, b with
    | 0, 0 =>
      simp only [momentMap_def, Matrix.add_apply, Matrix.sum_apply, Matrix.zero_apply,
        symSquareToSl_zero_zero, sympE2_zero, sympE2_one, hv0, hv1]
      rw [Finset.sum_neg_distrib, hxy]; ring
    | 0, 1 =>
      simp only [momentMap_def, Matrix.add_apply, Matrix.sum_apply, Matrix.zero_apply,
        symSquareToSl_zero_one, sympE2_zero, hv0]
      rw [hx]; ring
    | 1, 0 =>
      simp only [momentMap_def, Matrix.add_apply, Matrix.sum_apply, Matrix.zero_apply,
        symSquareToSl_one_zero, sympE2_one, hv1]
      rw [Finset.sum_neg_distrib, hy]; ring
    | 1, 1 =>
      simp only [momentMap_def, Matrix.add_apply, Matrix.sum_apply, Matrix.zero_apply,
        symSquareToSl_one_one, sympE2_zero, sympE2_one, hv0, hv1]
      rw [hxy]; ring

/-- The unipotent stabilizer of `e₂` in `SL(2, K)`, given by `[[1, 0], [t, 1]]`. -/
def unipotentSL2 (t : K) : Matrix.SpecialLinearGroup (Fin 2) K :=
  ⟨Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => t
    | 1, 1 => 1,
    by simp [Matrix.det_fin_two]⟩

lemma unipotentSL2_coe (t : K) :
    (unipotentSL2 t : Matrix (Fin 2) (Fin 2) K) = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1
      | 0, 1 => 0
      | 1, 0 => t
      | 1, 1 => 1 := by rfl

/-- The unipotent subgroup fixes `e₂`. -/
theorem unipotentSL2_mulVec_sympE2 (t : K) :
    (unipotentSL2 t).1.mulVec sympE2 = sympE2 := by
  ext i
  fin_cases i <;> simp [unipotentSL2_coe, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Action of `unipotentSL2 t` on `x e₁ + y e₂`: fixes `x` and shifts `y ↦ y + t x`. -/
theorem unipotentSL2_mulVec_coord (t x y : K) :
    (unipotentSL2 t).1.mulVec (x • sympE1 + y • sympE2) =
      x • sympE1 + (y + t * x) • sympE2 := by
  ext i
  fin_cases i
  · simp [unipotentSL2_coe, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [unipotentSL2_coe, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

/-- Skew-symmetric coadjoint matrix `(xᵢ yⱼ - xⱼ yᵢ) ∈ 𝔰𝔬(N, K)`. -/
def coadjointMatrix {N : ℕ} (x y : Fin N → K) : Matrix (Fin N) (Fin N) K :=
  Matrix.of fun i j ↦ x i * y j - x j * y i

lemma coadjointMatrix_def {N : ℕ} (x y : Fin N → K) :
    coadjointMatrix x y = Matrix.of fun i j ↦ x i * y j - x j * y i := by rfl

@[simp]
lemma coadjointMatrix_apply {N : ℕ} (x y : Fin N → K) (i j : Fin N) :
    coadjointMatrix x y i j = x i * y j - x j * y i := by rfl

/-- `coadjointMatrix x y` is skew-symmetric (`Mᵀ = -M`). -/
theorem coadjointMatrix_transpose {N : ℕ} (x y : Fin N → K) :
    (coadjointMatrix x y)ᵀ = -coadjointMatrix x y := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, coadjointMatrix_apply]
  ring

/-- The entries of `coadjointMatrix x y` coincide with `⟨vᵢ, vⱼ⟩` for `vᵢ = xᵢ e₁ + yᵢ e₂`. -/
theorem sympForm_coord_eq_coadjointMatrix {N : ℕ} (x y : Fin N → K) (i j : Fin N) :
    sympForm (x i • sympE1 + y i • sympE2) (x j • sympE1 + y j • sympE2) =
      coadjointMatrix x y i j := by
  simp only [sympForm_apply, coadjointMatrix_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    sympE1_zero, sympE1_one, sympE2_zero, sympE2_one]
  ring

/-- Invariance of `coadjointMatrix x y` under the unipotent shift `y ↦ y + t x`. -/
theorem coadjointMatrix_shift {N : ℕ} (x y : Fin N → K) (t : K) :
    coadjointMatrix x (y + t • x) = coadjointMatrix x y := by
  ext i j
  simp only [coadjointMatrix_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Invariance of `x ∧ y ∈ ⋀² K^N` under the unipotent shift `y ↦ y + t x`. -/
theorem exteriorPower_shift {N : ℕ} (x y : Fin N → K) (t : K) :
    exteriorPower.ιMulti K 2 ![x, y + t • x] = exteriorPower.ιMulti K 2 ![x, y] := by
  have hadd : (![x, y + t • x] : Fin 2 → Fin N → K) =
      Function.update ![x, y] 1 (y + t • x) := by
    ext i j; fin_cases i <;> simp
  have hxx : exteriorPower.ιMulti K 2 ![x, x] = 0 :=
    (exteriorPower.ιMulti K 2).map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide)
  rw [hadd]
  have h1 : (exteriorPower.ιMulti K 2) (Function.update ![x, y] 1 (y + t • x)) =
      (exteriorPower.ιMulti K 2) (Function.update ![x, y] 1 y) +
        t • (exteriorPower.ιMulti K 2) (Function.update ![x, y] 1 x) := by
    rw [AlternatingMap.map_update_add, AlternatingMap.map_update_smul]
  have hu1 : Function.update (![x, y] : Fin 2 → Fin N → K) 1 y = ![x, y] := by
    ext i j; fin_cases i <;> simp
  have hu2 : Function.update (![x, y] : Fin 2 → Fin N → K) 1 x = ![x, x] := by
    ext i j; fin_cases i <;> simp
  rw [h1, hu1, hu2, hxx, smul_zero, add_zero]

/-- Invariance of `coadjointMatrix x y` under projective cotangent scaling `(c x, c⁻¹ y)`. -/
theorem coadjointMatrix_scale {N : ℕ} (x y : Fin N → K) (c : Kˣ) :
    coadjointMatrix ((c : K) • x) ((c⁻¹ : Kˣ) • y) = coadjointMatrix x y := by
  ext i j
  have hmul : (c : K) * ((c⁻¹ : Kˣ) : K) = 1 := c.mul_inv
  simp only [coadjointMatrix_apply, Pi.smul_apply, smul_eq_mul, Units.smul_def]
  calc
    (c : K) * x i * (((c⁻¹ : Kˣ) : K) * y j) - (c : K) * x j * (((c⁻¹ : Kˣ) : K) * y i)
      = ((c : K) * ((c⁻¹ : Kˣ) : K)) * (x i * y j - x j * y i) := by ring
    _ = x i * y j - x j * y i := by rw [hmul, one_mul]

/-- `O(N, K)`-equivariance of the coadjoint map `(x, y) ↦ (xᵢ yⱼ - xⱼ yᵢ)`. -/
theorem coadjointMatrix_orthogonal_equivariant {N : ℕ} (g : Matrix (Fin N) (Fin N) K)
    (x y : Fin N → K) :
    g * coadjointMatrix x y * gᵀ = coadjointMatrix (g.mulVec x) (g.mulVec y) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, coadjointMatrix_apply,
    Matrix.mulVec, dotProduct]
  rw [Finset.sum_mul, Finset.sum_mul]
  calc
    ∑ k : Fin N, (∑ l : Fin N, g i l * (x l * y k - x k * y l)) * g j k
      = ∑ k : Fin N,
          ((∑ l : Fin N, g i l * x l * (g j k * y k)) -
            ∑ l : Fin N, g i l * y l * (g j k * x k)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
    _ = (∑ k : Fin N, ∑ l : Fin N, g i l * x l * (g j k * y k)) -
          ∑ k : Fin N, ∑ l : Fin N, g i l * y l * (g j k * x k) := Finset.sum_sub_distrib ..
    _ = (∑ l : Fin N, g i l * x l * ∑ k : Fin N, g j k * y k) -
          ∑ l : Fin N, g j l * x l * ∑ k : Fin N, g i k * y k := by
          congr 1
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum ..).symm
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ by ring

end SymplecticSpace

/-- The standard quadric form `q(x) = ∑ᵢ xᵢ²` on `K^N`. -/
def quadricForm (K : Type*) [Field K] (N : ℕ) : QuadraticForm K (Fin N → K) :=
  (1 : Matrix (Fin N) (Fin N) K).toQuadraticForm'

lemma quadricForm_def (K : Type*) [Field K] (N : ℕ) :
    quadricForm K N = (1 : Matrix (Fin N) (Fin N) K).toQuadraticForm' := by rfl

section QuadricsAndCotangent

variable {K : Type*} [Field K]

@[simp]
lemma quadricForm_apply {N : ℕ} (x : Fin N → K) :
    quadricForm K N x = ∑ i : Fin N, x i ^ 2 := by
  simp [quadricForm, Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply', dotProduct, sq]

/-- The second quadric form `q₁(x) = ∑ᵢ μᵢ xᵢ²` on `K^N`. -/
def quadricForm1 {N : ℕ} (μ : Fin N → K) : QuadraticForm K (Fin N → K) :=
  (Matrix.diagonal μ).toQuadraticForm'

lemma quadricForm1_def {N : ℕ} (μ : Fin N → K) :
    quadricForm1 μ = (Matrix.diagonal μ).toQuadraticForm' := by rfl

@[simp]
lemma quadricForm1_apply {N : ℕ} (μ : Fin N → K) (x : Fin N → K) :
    quadricForm1 μ x = ∑ i : Fin N, μ i * x i ^ 2 := by
  simp only [quadricForm1, Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply', Matrix.mulVec_diagonal, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Affine cone predicate for a point on the quadric `Q : ∑ xᵢ² = 0`. -/
def OnQuadric {N : ℕ} (x : Fin N → K) : Prop :=
  x ≠ 0 ∧ quadricForm K N x = 0

lemma onQuadric_def {N : ℕ} (x : Fin N → K) :
    OnQuadric x ↔ x ≠ 0 ∧ quadricForm K N x = 0 := Iff.rfl

@[simp]
lemma onQuadric_iff {N : ℕ} (x : Fin N → K) :
    OnQuadric x ↔ x ≠ 0 ∧ ∑ i : Fin N, x i ^ 2 = 0 := by
  simp [OnQuadric]

/-- Affine cone predicate for a point on the intersection of two quadrics `X = Q ∩ Q₁`. -/
def OnQuadricIntersection {N : ℕ} (μ x : Fin N → K) : Prop :=
  x ≠ 0 ∧ quadricForm K N x = 0 ∧ quadricForm1 μ x = 0

lemma onQuadricIntersection_def {N : ℕ} (μ x : Fin N → K) :
    OnQuadricIntersection μ x ↔ x ≠ 0 ∧ quadricForm K N x = 0 ∧ quadricForm1 μ x = 0 := Iff.rfl

@[simp]
lemma onQuadricIntersection_iff {N : ℕ} (μ x : Fin N → K) :
    OnQuadricIntersection μ x ↔
      x ≠ 0 ∧ (∑ i : Fin N, x i ^ 2 = 0) ∧ (∑ i : Fin N, μ i * x i ^ 2 = 0) := by
  simp [OnQuadricIntersection]

/-- Scaling invariance of `OnQuadricIntersection` under nonzero scalars. -/
lemma onQuadricIntersection_smul {N : ℕ} {μ x : Fin N → K} {c : K} (hc : c ≠ 0) :
    OnQuadricIntersection μ (c • x) ↔ OnQuadricIntersection μ x := by
  have hc2 : c * c ≠ 0 := mul_ne_zero hc hc
  simp only [OnQuadricIntersection, smul_ne_zero_iff, QuadraticMap.map_smul, smul_eq_mul,
    mul_eq_zero, hc2, false_or]
  simp [hc]

/-- The projective locus of the quadric `Q ⊂ ℙ^{N-1}`. -/
def quadricProjectiveLocus (N : ℕ) :
    Set (Projectivization K (Fin N → K)) :=
  {p | quadricForm K N p.rep = 0}

/-- The projective locus of the intersection of two quadrics `X = Q ∩ Q₁ ⊂ ℙ^{N-1}`. -/
def quadricIntersectionLocus {N : ℕ} (μ : Fin N → K) :
    Set (Projectivization K (Fin N → K)) :=
  {p | quadricForm K N p.rep = 0 ∧ quadricForm1 μ p.rep = 0}

lemma mk_mem_quadricIntersectionLocus_iff {N : ℕ} {μ x : Fin N → K} (hx : x ≠ 0) :
    Projectivization.mk K x hx ∈ quadricIntersectionLocus μ ↔ OnQuadricIntersection μ x := by
  have hmk : Projectivization.mk K (Projectivization.mk K x hx).rep
      (Projectivization.rep_ne_zero _) = Projectivization.mk K x hx :=
    Projectivization.mk_rep _
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ x _ hx).mp hmk
  have hc2 : (c : K) * (c : K) ≠ 0 := mul_ne_zero c.ne_zero c.ne_zero
  simp only [quadricIntersectionLocus, Set.mem_ofPred_eq, OnQuadricIntersection]
  rw [← hc, Units.smul_def, QuadraticMap.map_smul, QuadraticMap.map_smul, smul_eq_mul, smul_eq_mul]
  simp [hc2, hx]

/-- The coordinatewise product vector `μ * x = (μ₁ x₁, …, μₙ xₙ)`. -/
def muScale {N : ℕ} (μ x : Fin N → K) : Fin N → K :=
  fun i ↦ μ i * x i

@[simp]
lemma muScale_apply {N : ℕ} (μ x : Fin N → K) (i : Fin N) :
    muScale μ x i = μ i * x i := by rfl

/-- Any point `x` on `Q ∩ Q₁` (with distinct `μᵢ`) has at least three distinct nonzero
coordinates. -/
theorem support_exists_three_ne_zero {N : ℕ} {μ x : Fin N → K} (hμ : Function.Injective μ)
    (hx : OnQuadricIntersection μ x) :
    ∃ i j k : Fin N, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ x i ≠ 0 ∧ x j ≠ 0 ∧ x k ≠ 0 := by
  classical
  set S : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ x i ≠ 0
  rcases hx with ⟨hx0, hq, hq1⟩
  rw [quadricForm_apply] at hq
  rw [quadricForm1_apply] at hq1
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hx0
    ext i
    by_contra hi
    have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [h] at this
    exact Finset.notMem_empty i this
  have hqS : ∑ i ∈ S, x i ^ 2 = 0 := by
    rw [← hq]
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro i _ hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    simp [hi]
  have hq1S : ∑ i ∈ S, μ i * x i ^ 2 = 0 := by
    rw [← hq1]
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro i _ hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    simp [hi]
  have h3 : 3 ≤ S.card := by
    by_contra hlt
    have hle : S.card ≤ 2 := by omega
    have hpos : 1 ≤ S.card := Finset.Nonempty.card_pos hS_ne
    interval_cases hcard : S.card
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
      rw [ha, Finset.sum_singleton] at hqS
      have haS : a ∈ S := by rw [ha]; exact Finset.mem_singleton_self a
      have hxa : x a ≠ 0 := (Finset.mem_filter.mp haS).2
      exact hxa (eq_zero_of_pow_eq_zero hqS)
    · obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp hcard
      rw [hSab, Finset.sum_pair hab] at hqS hq1S
      have haS : a ∈ S := by rw [hSab]; exact Finset.mem_insert_self a {b}
      have hxa : x a ≠ 0 := (Finset.mem_filter.mp haS).2
      have hdiff : (μ a - μ b) * x a ^ 2 = 0 := by
        linear_combination hq1S - μ b * hqS
      rcases mul_eq_zero.mp hdiff with hμeq | hxa2
      · exact hab (hμ (sub_eq_zero.mp hμeq))
      · exact hxa (eq_zero_of_pow_eq_zero hxa2)
  have h2lt : 2 < S.card := by omega
  obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := Finset.two_lt_card.mp h2lt
  exact ⟨i, j, k, hij, hik, hjk,
    (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2, (Finset.mem_filter.mp hk).2⟩

/-- For `x ∈ Q ∩ Q₁` with distinct `μᵢ`, the vectors `x` and `μ * x` are linearly independent. -/
theorem linearIndependent_x_muScale {N : ℕ} {μ x : Fin N → K} (hμ : Function.Injective μ)
    (hx : OnQuadricIntersection μ x) :
    LinearIndependent K ![x, muScale μ x] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨i, j, _, hij, _, _, hxi, hxj, _⟩ := support_exists_three_ne_zero hμ hx
  have hgi : (g 0 + g 1 * μ i) * x i = 0 := by
    have := congr_fun hg i
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, muScale_apply, Pi.zero_apply] at this
    linear_combination this
  have hgj : (g 0 + g 1 * μ j) * x j = 0 := by
    have := congr_fun hg j
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, muScale_apply, Pi.zero_apply] at this
    linear_combination this
  have h0i : g 0 + g 1 * μ i = 0 := (mul_eq_zero.mp hgi).resolve_right hxi
  have h0j : g 0 + g 1 * μ j = 0 := (mul_eq_zero.mp hgj).resolve_right hxj
  have hg1 : g 1 = 0 := by
    have hsub : g 1 * (μ i - μ j) = 0 := by linear_combination h0i - h0j
    exact (mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr (fun h ↦ hij (hμ h)))
  have hg0 : g 0 = 0 := by linear_combination h0i - μ i * hg1
  intro k
  fin_cases k <;> assumption

/-- The affine tangent subspace `T_x = {u ∈ K^N | ∑ xᵢ uᵢ = 0, ∑ μᵢ xᵢ uᵢ = 0}` to `X`. -/
def tangentSubspace {N : ℕ} (μ x : Fin N → K) : Submodule K (Fin N → K) where
  carrier := {u | (∑ i : Fin N, x i * u i = 0) ∧ (∑ i : Fin N, μ i * x i * u i = 0)}
  add_mem' {u v} hu hv := by
    constructor
    · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hu.1, hv.1, add_zero]
    · simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hu.2, hv.2, add_zero]
  zero_mem' := by simp
  smul_mem' c u hu := by
    constructor
    · simp only [Pi.smul_apply, smul_eq_mul]
      calc ∑ i, x i * (c * u i) = c * ∑ i, x i * u i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 0 := by rw [hu.1, mul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul]
      calc ∑ i, μ i * x i * (c * u i) = c * ∑ i, μ i * x i * u i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 0 := by rw [hu.2, mul_zero]

@[simp]
lemma mem_tangentSubspace_iff {N : ℕ} {μ x u : Fin N → K} :
    u ∈ tangentSubspace μ x ↔
      (∑ i : Fin N, x i * u i = 0) ∧ (∑ i : Fin N, μ i * x i * u i = 0) := by rfl

/-- The ambient cotangent hyperplane `{y ∈ K^N | ∑ xᵢ yᵢ = 0}` representing `T*_{[x]} ℙ^{N-1}`. -/
def cotangentAmbient {N : ℕ} (x : Fin N → K) : Submodule K (Fin N → K) where
  carrier := {y | ∑ i : Fin N, x i * y i = 0}
  add_mem' {u v} hu hv := by
    change ∑ i : Fin N, x i * (u i + v i) = 0
    have hu' : ∑ i : Fin N, x i * u i = 0 := hu
    have hv' : ∑ i : Fin N, x i * v i = 0 := hv
    simp only [mul_add, Finset.sum_add_distrib, hu', hv', add_zero]
  zero_mem' := by simp
  smul_mem' c u hu := by
    change ∑ i : Fin N, x i * (c * u i) = 0
    have hu' : ∑ i : Fin N, x i * u i = 0 := hu
    calc ∑ i, x i * (c * u i) = c * ∑ i, x i * u i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [hu', mul_zero]

@[simp]
lemma mem_cotangentAmbient_iff {N : ℕ} {x y : Fin N → K} :
    y ∈ cotangentAmbient x ↔ ∑ i : Fin N, x i * y i = 0 := by rfl

/-- The conormal subspace `span{x, μ * x}` of `X = Q ∩ Q₁` inside `K^N`. -/
def conormalSubspace {N : ℕ} (μ x : Fin N → K) : Submodule K (Fin N → K) :=
  Submodule.span K {x, muScale μ x}

lemma mem_conormalSubspace_iff {N : ℕ} {μ x y : Fin N → K} :
    y ∈ conormalSubspace μ x ↔ ∃ t s : K, y = t • x + s • muScale μ x := by
  simp only [conormalSubspace, Submodule.mem_span_pair]
  constructor
  · rintro ⟨t, s, rfl⟩; exact ⟨t, s, rfl⟩
  · rintro ⟨t, s, rfl⟩; exact ⟨t, s, rfl⟩

/-- On `Q ∩ Q₁`, the conormal subspace lies inside the cotangent hyperplane `{∑ xᵢ yᵢ = 0}`. -/
lemma conormalSubspace_le_cotangentAmbient {N : ℕ} {μ x : Fin N → K}
    (hx : OnQuadricIntersection μ x) :
    conormalSubspace μ x ≤ cotangentAmbient x := by
  intro y hy
  rcases mem_conormalSubspace_iff.mp hy with ⟨t, s, rfl⟩
  rw [mem_cotangentAmbient_iff]
  have hq : ∑ i : Fin N, x i ^ 2 = 0 := by simpa using hx.2.1
  have hq1 : ∑ i : Fin N, μ i * x i ^ 2 = 0 := by simpa using hx.2.2
  calc
    ∑ i : Fin N, x i * (t * x i + s * (μ i * x i))
      = t * (∑ i : Fin N, x i ^ 2) + s * (∑ i : Fin N, μ i * x i ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 0 := by rw [hq, hq1]; ring

/-- The cotangent space `T*_{[x]} X = {y | ∑ xᵢ yᵢ = 0} / span{x, μ * x}` to `X = Q ∩ Q₁`. -/
abbrev cotangentSpace {N : ℕ} (μ x : Fin N → K) :=
  cotangentAmbient x ⧸ (conormalSubspace μ x).comap (cotangentAmbient x).subtype

/-- The linear functional `y ↦ ∑ xᵢ yᵢ` on `K^N`. -/
private def dotXLin {N : ℕ} (x : Fin N → K) : (Fin N → K) →ₗ[K] K where
  toFun u := ∑ i : Fin N, x i * u i
  map_add' u v := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The pair of linear constraints `u ↦ (∑ xᵢ uᵢ, ∑ μᵢ xᵢ uᵢ)` cutting out `T_x`. -/
private def tangentConstraints {N : ℕ} (μ x : Fin N → K) : (Fin N → K) →ₗ[K] (Fin 2 → K) where
  toFun u := ![∑ i : Fin N, x i * u i, ∑ i : Fin N, μ i * x i * u i]
  map_add' u v := by
    ext k; fin_cases k <;> simp [mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    ext k
    fin_cases k
    · change ∑ i : Fin N, x i * (c * u i) = c * ∑ i : Fin N, x i * u i
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    · change ∑ i : Fin N, μ i * x i * (c * u i) = c * ∑ i : Fin N, μ i * x i * u i
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma tangentConstraints_surjective {N : ℕ} {μ x : Fin N → K}
    (hμ : Function.Injective μ) (hx : OnQuadricIntersection μ x) :
    Function.Surjective (tangentConstraints μ x) := by
  obtain ⟨i, j, _, hij, _, _, hxi, hxj, _⟩ := support_exists_three_ne_zero hμ hx
  have hμij : μ i - μ j ≠ 0 := sub_ne_zero.mpr (fun h ↦ hij (hμ h))
  intro b
  let c₁ : K := (b 1 - μ j * b 0) / (x i * (μ i - μ j))
  let c₂ : K := (μ i * b 0 - b 1) / (x j * (μ i - μ j))
  refine ⟨Pi.single (M := fun _ ↦ K) i c₁ + Pi.single (M := fun _ ↦ K) j c₂, ?_⟩
  ext k
  fin_cases k
  · change ∑ l : Fin N, x l * (Pi.single (M := fun _ ↦ K) i c₁ l +
        Pi.single (M := fun _ ↦ K) j c₂ l) = b 0
    simp only [mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    dsimp [c₁, c₂]
    field_simp [hxi, hxj, hμij]
    ring
  · change ∑ l : Fin N, μ l * x l * (Pi.single (M := fun _ ↦ K) i c₁ l +
        Pi.single (M := fun _ ↦ K) j c₂ l) = b 1
    simp only [mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    dsimp [c₁, c₂]
    field_simp [hxi, hxj, hμij]
    ring

/-- The affine tangent subspace `T_x` has dimension `N - 2`. -/
theorem finrank_tangentSubspace {N : ℕ} {μ x : Fin N → K} (hμ : Function.Injective μ)
    (hx : OnQuadricIntersection μ x) :
    Module.finrank K (tangentSubspace μ x) = N - 2 := by
  have hker : LinearMap.ker (tangentConstraints μ x) = tangentSubspace μ x := by
    ext u
    simp only [LinearMap.mem_ker, mem_tangentSubspace_iff, tangentConstraints, LinearMap.coe_mk,
      AddHom.coe_mk]
    constructor
    · intro h
      exact ⟨by simpa using congr_fun h 0, by simpa using congr_fun h 1⟩
    · rintro ⟨h1, h2⟩
      ext k; fin_cases k <;> simp [h1, h2]
  have hrn := LinearMap.finrank_range_add_finrank_ker (tangentConstraints μ x)
  rw [LinearMap.range_eq_top.mpr (tangentConstraints_surjective hμ hx), finrank_top,
    Module.finrank_fin_fun, Module.finrank_fin_fun, hker] at hrn
  omega

/-- The ambient cotangent hyperplane `{∑ xᵢ yᵢ = 0}` has dimension `N - 1`. -/
theorem finrank_cotangentAmbient {N : ℕ} {x : Fin N → K} (hx : x ≠ 0) :
    Module.finrank K (cotangentAmbient x) = N - 1 := by
  have hker : LinearMap.ker (dotXLin x) = cotangentAmbient x := by
    ext u; simp [dotXLin]
  have hsurj : Function.Surjective (dotXLin x) := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext h)
    intro c
    refine ⟨Pi.single i (c / x i), ?_⟩
    simp only [dotXLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact mul_div_cancel₀ c hi
  have hrn := LinearMap.finrank_range_add_finrank_ker (dotXLin x)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    Module.finrank_fin_fun, hker] at hrn
  omega

/-- The conormal subspace `span{x, μ * x}` has dimension `2`. -/
theorem finrank_conormalSubspace {N : ℕ} {μ x : Fin N → K} (hμ : Function.Injective μ)
    (hx : OnQuadricIntersection μ x) :
    Module.finrank K (conormalSubspace μ x) = 2 := by
  have hli := linearIndependent_x_muScale hμ hx
  have hspan : Submodule.span K (Set.range ![x, muScale μ x]) = conormalSubspace μ x := by
    simp only [conormalSubspace]
    congr 1
    ext v
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]

/-- The cotangent space `T*_{[x]} X` of `X = Q ∩ Q₁` has dimension `N - 3`. -/
theorem finrank_cotangentSpace {N : ℕ} {μ x : Fin N → K} (hμ : Function.Injective μ)
    (hx : OnQuadricIntersection μ x) :
    Module.finrank K (cotangentSpace μ x) = N - 3 := by
  set W := (conormalSubspace μ x).comap (cotangentAmbient x).subtype
  have hW : Module.finrank K W = 2 := by
    have hle := conormalSubspace_le_cotangentAmbient hx
    have heq : W.map (cotangentAmbient x).subtype = conormalSubspace μ x := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hle]
    have h1 := Submodule.finrank_map_subtype_eq (cotangentAmbient x) W
    rw [heq] at h1
    rw [← h1, finrank_conormalSubspace hμ hx]
  have hquot : Module.finrank K (cotangentSpace μ x) + Module.finrank K W =
      Module.finrank K (cotangentAmbient x) :=
    Submodule.finrank_quotient_add_finrank W
  rw [hW, finrank_cotangentAmbient hx.1] at hquot
  have h3 : 3 ≤ N := by
    obtain ⟨i, j, k, hij, hik, hjk, _⟩ := support_exists_three_ne_zero hμ hx
    have hcard : ({i, j, k} : Finset (Fin N)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hjk]
      simp [hij, hik]
    have hle := Finset.card_le_univ ({i, j, k} : Finset (Fin N))
    rw [hcard, Fintype.card_fin] at hle
    exact hle
  omega

end QuadricsAndCotangent

end Papers.arxiv_2506_23671
