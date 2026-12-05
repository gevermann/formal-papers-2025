module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. G. Kupriyanov, E. L. F. de Lima,
   "Symplectic realization of generalized Snyder-Poisson algebra", arXiv:2509.09568 (v1),
   https://arxiv.org/abs/2509.09568, DOI: https://doi.org/10.3390/universe11100339. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Geometry.Hyperbolic.DeSitter
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Tangent
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Minkowski Metrics, Index Contractions, and Ambient de Sitter Hyperboloid

This module formalizes symmetric involution Minkowski metrics `η`, concrete 4D and 5D Minkowski
metrics, the 5D de Sitter hyperboloid bridged to `TauCeti.lorentzForm` and
`TauCeti.Hyperboloid.deSitterSpace`, and index lowering/raising operations on
`EuclideanSpace ℝ ι` for `arXiv:2509.09568v1` (Section 1).

## Main declarations

- `Papers.arxiv_2509_09568.IsMinkowskiMetric`: symmetric involution metric `ηᵀ = η`, `η * η = 1`.
- `Papers.arxiv_2509_09568.minkowskiMetric4`, `Papers.arxiv_2509_09568.minkowskiMetric5`:
  standard 4D and 5D Minkowski metrics of mostly-plus signature `diag(-1, 1, ..., 1)`.
- `Papers.arxiv_2509_09568.splitAmbient5`,
  `Papers.arxiv_2509_09568.sum_minkowskiMetric5_eq_lorentzForm`,
  `Papers.arxiv_2509_09568.deSitterHyperboloid5`,
  `Papers.arxiv_2509_09568.smul_mem_deSitterHyperboloid5_iff_mem_deSitterSpace`: 5D de Sitter
  hyperboloid `y_A y^A = R^2` and equivalence with `TauCeti.Hyperboloid.deSitterSpace`.
- `Papers.arxiv_2509_09568.lowerVec`, `Papers.arxiv_2509_09568.raiseVec`,
  `Papers.arxiv_2509_09568.minkowskiInner`, `Papers.arxiv_2509_09568.minkowskiNormSq`: metric
  index lowering/raising and bilinear contractions on `EuclideanSpace ℝ ι`.

## Source correspondence

- Section 1, Eq. (1.1) (lines 537–540): `deSitterHyperboloid5`,
  `mem_deSitterHyperboloid5_iff`, `smul_mem_deSitterHyperboloid5_iff_mem_deSitterSpace`.

## Formalization Notes

None in this module.
-/

public section

namespace TauCeti.Hyperboloid
export PaperLib.Geometry.Hyperboloid (deSitterSpace mem_deSitterSpace_iff)
end TauCeti.Hyperboloid

namespace Papers.arxiv_2509_09568

open scoped BigOperators InnerProductSpace

/-! ### 1. Minkowski Metrics and 5D Ambient Hyperboloid -/

/-- A matrix `η : Matrix ι ι ℝ` is a Minkowski-type metric if `ηᵀ = η` and `η * η = 1`. -/
structure IsMinkowskiMetric {ι : Type*} [Fintype ι] [DecidableEq ι]
    (η : Matrix ι ι ℝ) : Prop where
  /-- Symmetry of the metric matrix `ηᵀ = η`. -/
  symm : η.transpose = η
  /-- Involution property `η * η = 1` identifying covariant and contravariant metrics. -/
  sq_eq_one : η * η = 1

section MinkowskiMetric

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {η : Matrix ι ι ℝ}

/-- Symmetry of entries `η μ ν = η ν μ` for a Minkowski metric. -/
theorem IsMinkowskiMetric.apply_symm (hη : IsMinkowskiMetric η) (μ ν : ι) : η μ ν = η ν μ := by
  have h := congr_fun (congr_fun hη.symm ν) μ
  simpa [Matrix.transpose_apply] using h

/-- Contraction identity `∑ ρ, η μ ρ * η ρ ν = δ_{μν}` for a Minkowski metric. -/
theorem IsMinkowskiMetric.sum_mul (hη : IsMinkowskiMetric η) (μ ν : ι) :
    (∑ ρ, η μ ρ * η ρ ν) = if μ = ν then 1 else 0 := by
  have h := congr_fun (congr_fun hη.sq_eq_one μ) ν
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- Left-index contraction identity `∑ ρ, η ρ μ * η ρ ν = δ_{μν}` for a Minkowski metric. -/
theorem IsMinkowskiMetric.sum_mul_left (hη : IsMinkowskiMetric η) (μ ν : ι) :
    (∑ ρ, η ρ μ * η ρ ν) = if μ = ν then 1 else 0 := by
  have h : (∑ ρ, η ρ μ * η ρ ν) = ∑ ρ, η μ ρ * η ρ ν :=
    Finset.sum_congr rfl fun ρ _ ↦ by rw [hη.apply_symm ρ μ]
  rw [h, hη.sum_mul]

/-- Right-index contraction identity `∑ ρ, η μ ρ * η ν ρ = δ_{μν}` for a Minkowski metric. -/
theorem IsMinkowskiMetric.sum_mul_right (hη : IsMinkowskiMetric η) (μ ν : ι) :
    (∑ ρ, η μ ρ * η ν ρ) = if μ = ν then 1 else 0 := by
  have h : (∑ ρ, η μ ρ * η ν ρ) = ∑ ρ, η μ ρ * η ρ ν :=
    Finset.sum_congr rfl fun ρ _ ↦ by rw [hη.apply_symm ν ρ]
  rw [h, hη.sum_mul]

end MinkowskiMetric

/-- Standard 4D Minkowski metric `diag(-1, 1, 1, 1)` on `Fin 4`. -/
def minkowskiMetric4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal fun i : Fin 4 ↦ if i = 0 then (-1 : ℝ) else 1

theorem minkowskiMetric4_def :
    minkowskiMetric4 = Matrix.diagonal fun i : Fin 4 ↦ if i = 0 then (-1 : ℝ) else 1 := by
  rw [minkowskiMetric4]

@[simp, grind =] theorem minkowskiMetric4_apply (μ ν : Fin 4) :
    minkowskiMetric4 μ ν = if μ = ν then (if μ = 0 then (-1 : ℝ) else 1) else 0 := by
  simp [minkowskiMetric4, Matrix.diagonal_apply]

/-- The 4D Minkowski metric `diag(-1, 1, 1, 1)` satisfies `IsMinkowskiMetric`. -/
theorem isMinkowskiMetric_minkowskiMetric4 : IsMinkowskiMetric minkowskiMetric4 where
  symm := by simp [minkowskiMetric4]
  sq_eq_one := by
    ext i j
    rw [minkowskiMetric4, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> ring

/-- Standard 5D ambient Minkowski metric `diag(-1, 1, 1, 1, 1)` of signature `(1, 4)` on `Fin 5`. -/
def minkowskiMetric5 : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal fun i : Fin 5 ↦ if i = 0 then (-1 : ℝ) else 1

theorem minkowskiMetric5_def :
    minkowskiMetric5 = Matrix.diagonal fun i : Fin 5 ↦ if i = 0 then (-1 : ℝ) else 1 := by
  rw [minkowskiMetric5]

@[simp, grind =] theorem minkowskiMetric5_apply (A B : Fin 5) :
    minkowskiMetric5 A B = if A = B then (if A = 0 then (-1 : ℝ) else 1) else 0 := by
  simp [minkowskiMetric5, Matrix.diagonal_apply]

/-- The 5D ambient Minkowski metric `diag(-1, 1, 1, 1, 1)` satisfies `IsMinkowskiMetric`. -/
theorem isMinkowskiMetric_minkowskiMetric5 : IsMinkowskiMetric minkowskiMetric5 where
  symm := by simp [minkowskiMetric5]
  sq_eq_one := by
    ext i j
    rw [minkowskiMetric5, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> ring

/-- Canonical splitting `(Fin 5 → ℝ) ≃ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin 4)` separating the `0`-th
time coordinate from the 4D spacelike slice for interfacing with `TauCeti.lorentzForm`. -/
noncomputable def splitAmbient5 : (Fin 5 → ℝ) ≃ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin 4) where
  toFun y := (y 0, WithLp.toLp 2 (Fin.tail y))
  map_add' y z := by ext <;> rfl
  map_smul' c y := by ext <;> rfl
  invFun p := Fin.cons p.1 p.2
  left_inv y := Fin.cons_self_tail y
  right_inv p := by ext <;> simp [Fin.tail]

theorem splitAmbient5_def (y : Fin 5 → ℝ) :
    splitAmbient5 y = (y 0, WithLp.toLp 2 (Fin.tail y)) := by
  rw [splitAmbient5]; rfl

@[simp, grind =] theorem splitAmbient5_fst (y : Fin 5 → ℝ) :
    (splitAmbient5 y).1 = y 0 := by
  rw [splitAmbient5_def]

@[simp, grind =] theorem splitAmbient5_snd_apply (y : Fin 5 → ℝ) (i : Fin 4) :
    (splitAmbient5 y).2 i = y i.succ := by
  rw [splitAmbient5_def]; rfl

/-- The 5D ambient Minkowski pairing `∑ A, ∑ B, η_{AB} y^A z^B` agrees identically with
`TauCeti.lorentzForm (splitAmbient5 y) (splitAmbient5 z)`. -/
theorem sum_minkowskiMetric5_eq_lorentzForm (y z : Fin 5 → ℝ) :
    (∑ A : Fin 5, ∑ B : Fin 5, minkowskiMetric5 A B * y A * z B) =
      TauCeti.lorentzForm (splitAmbient5 y) (splitAmbient5 z) := by
  rw [TauCeti.lorentzForm_apply, PiLp.inner_apply]
  simp only [Fin.sum_univ_five, Fin.sum_univ_four, minkowskiMetric5_apply, splitAmbient5_fst,
    splitAmbient5_snd_apply, RCLike.inner_apply, conj_trivial]
  norm_num; ring

/-- The five-dimensional de Sitter hyperboloid `{y : Fin 5 → ℝ | η_{AB} y^A y^B = R^2}` of radius
`R` in flat space of signature `(1, 4)`. -/
def deSitterHyperboloid5 (R : ℝ) : Set (Fin 5 → ℝ) :=
  {y | (∑ A, ∑ B, minkowskiMetric5 A B * y A * y B) = R ^ 2}

theorem deSitterHyperboloid5_def (R : ℝ) :
    deSitterHyperboloid5 R = {y | (∑ A, ∑ B, minkowskiMetric5 A B * y A * y B) = R ^ 2} := by
  rw [deSitterHyperboloid5]

/-- Explicit coordinate expansion `-y_0^2 + y_1^2 + y_2^2 + y_3^2 + y_4^2 = R^2` of the 5D
de Sitter hyperboloid condition. -/
theorem mem_deSitterHyperboloid5_iff (R : ℝ) (y : Fin 5 → ℝ) :
    y ∈ deSitterHyperboloid5 R ↔
      -(y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2 + (y 4) ^ 2 = R ^ 2 := by
  rw [deSitterHyperboloid5, Set.mem_ofPred_eq]
  have h : (∑ A : Fin 5, ∑ B : Fin 5, minkowskiMetric5 A B * y A * y B) =
      -(y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2 + (y 4) ^ 2 := by
    simp only [Fin.sum_univ_five, minkowskiMetric5_apply]; norm_num; ring
  rw [h]

/-- Scaling equivalence between `deSitterHyperboloid5 R` and the unit de Sitter space
`TauCeti.Hyperboloid.deSitterSpace (EuclideanSpace ℝ (Fin 4))` when `R ≠ 0`. -/
theorem smul_mem_deSitterHyperboloid5_iff_mem_deSitterSpace {R : ℝ} (hR : R ≠ 0) (y : Fin 5 → ℝ) :
    y ∈ deSitterHyperboloid5 R ↔
      splitAmbient5 (R⁻¹ • y) ∈
        TauCeti.Hyperboloid.deSitterSpace (EuclideanSpace ℝ (Fin 4)) := by
  rw [deSitterHyperboloid5, Set.mem_ofPred_eq, sum_minkowskiMetric5_eq_lorentzForm,
    TauCeti.Hyperboloid.mem_deSitterSpace_iff, map_smul,
    TauCeti.lorentzForm_self (R⁻¹ • splitAmbient5 y),
    TauCeti.minkowskiNormSq_smul, TauCeti.lorentzForm_self (splitAmbient5 y)]
  have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR
  constructor
  · intro h
    have hm : TauCeti.minkowskiNormSq (splitAmbient5 y) = -(R ^ 2) := by linarith
    rw [hm]
    field_simp
  · intro h
    have hm : TauCeti.minkowskiNormSq (splitAmbient5 y) = -(R ^ 2) := by
      calc
        TauCeti.minkowskiNormSq (splitAmbient5 y) =
            -(R ^ 2) * -(R⁻¹ ^ 2 * TauCeti.minkowskiNormSq (splitAmbient5 y)) := by
          field_simp
        _ = -(R ^ 2) := by rw [h, mul_one]
    linarith

/-! ### 2. Index Lowering, Index Raising, and Minkowski Contractions -/

section IndexOperations

variable {ι : Type*} [Fintype ι]

/-- Lowering a contravariant vector `v : EuclideanSpace ℝ ι` with metric `η`:
`v_μ = ∑ ν, η_{μν} v^ν`. -/
def lowerVec (η : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun μ ↦ ∑ ν, η μ ν * v ν

theorem lowerVec_def (η : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    lowerVec η v = WithLp.toLp 2 fun μ ↦ ∑ ν, η μ ν * v ν := by
  rw [lowerVec]

@[simp, grind =] theorem lowerVec_apply (η : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) (μ : ι) :
    lowerVec η v μ = ∑ ν, η μ ν * v ν := by
  rw [lowerVec_def]

/-- Raising a covariant covector `α : EuclideanSpace ℝ ι` with metric `η`:
`α^μ = ∑ ν, η^{μν} α_ν`. -/
def raiseVec (η : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun μ ↦ ∑ ν, η μ ν * α ν

theorem raiseVec_def (η : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) :
    raiseVec η α = WithLp.toLp 2 fun μ ↦ ∑ ν, η μ ν * α ν := by
  rw [raiseVec]

@[simp, grind =] theorem raiseVec_apply (η : Matrix ι ι ℝ) (α : EuclideanSpace ℝ ι) (μ : ι) :
    raiseVec η α μ = ∑ ν, η μ ν * α ν := by
  rw [raiseVec_def]

/-- Minkowski bilinear inner product `η(u, v) = ∑ μ, ∑ ν, η_{μν} u_μ v_ν`. -/
def minkowskiInner (η : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) : ℝ :=
  ∑ μ, ∑ ν, η μ ν * u μ * v ν

theorem minkowskiInner_def (η : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    minkowskiInner η u v = ∑ μ, ∑ ν, η μ ν * u μ * v ν := by
  rw [minkowskiInner]

/-- Minkowski quadratic norm `η(v, v) = ∑ μ, ∑ ν, η_{μν} v_μ v_ν`. -/
def minkowskiNormSq (η : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) : ℝ := minkowskiInner η v v

theorem minkowskiNormSq_def (η : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    minkowskiNormSq η v = minkowskiInner η v v := by
  rw [minkowskiNormSq]

/-- Pairing `⟪u, lowerVec η v⟫_ℝ` in `EuclideanSpace ℝ ι` equals `minkowskiInner η u v`. -/
theorem inner_lowerVec_right (η : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    ⟪u, lowerVec η v⟫_ℝ = minkowskiInner η u v := by
  rw [minkowskiInner_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, lowerVec_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ν _ ↦ by ring

/-- Pairing `⟪u, raiseVec η v⟫_ℝ` in `EuclideanSpace ℝ ι` equals `minkowskiInner η u v`. -/
theorem inner_raiseVec_right (η : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    ⟪u, raiseVec η v⟫_ℝ = minkowskiInner η u v := inner_lowerVec_right η u v

variable [DecidableEq ι] {η : Matrix ι ι ℝ}

/-- Raising a lowered vector restores the original component under `IsMinkowskiMetric η`. -/
theorem raiseVec_lowerVec_apply (hη : IsMinkowskiMetric η) (v : EuclideanSpace ℝ ι) (μ : ι) :
    raiseVec η (lowerVec η v) μ = v μ := by
  simp only [raiseVec_apply, lowerVec_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ ρ, (∑ ν, η μ ν * (η ν ρ * v ρ)) = (∑ ν, η μ ν * η ν ρ) * v ρ := fun ρ ↦ by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun ν _ ↦ by ring
  simp_rw [h, hη.sum_mul]; simp

/-- Raising is a left inverse to lowering under `IsMinkowskiMetric η`. -/
@[simp] theorem raiseVec_lowerVec (hη : IsMinkowskiMetric η) (v : EuclideanSpace ℝ ι) :
    raiseVec η (lowerVec η v) = v := by
  ext μ
  exact raiseVec_lowerVec_apply hη v μ

/-- Lowering a raised covector restores the original component under `IsMinkowskiMetric η`. -/
theorem lowerVec_raiseVec_apply (hη : IsMinkowskiMetric η) (α : EuclideanSpace ℝ ι) (μ : ι) :
    lowerVec η (raiseVec η α) μ = α μ := raiseVec_lowerVec_apply hη α μ

/-- Lowering is a left inverse to raising under `IsMinkowskiMetric η`. -/
@[simp] theorem lowerVec_raiseVec (hη : IsMinkowskiMetric η) (α : EuclideanSpace ℝ ι) :
    lowerVec η (raiseVec η α) = α := by
  ext μ
  exact lowerVec_raiseVec_apply hη α μ

/-- Symmetry of the Minkowski inner product under `IsMinkowskiMetric η`. -/
theorem minkowskiInner_comm (hη : IsMinkowskiMetric η) (u v : EuclideanSpace ℝ ι) :
    minkowskiInner η u v = minkowskiInner η v u := by
  simp only [minkowskiInner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [hη.apply_symm ν μ]; ring

/-- Pairing `⟪lowerVec η u, v⟫_ℝ` equals `minkowskiInner η u v` under `IsMinkowskiMetric η`. -/
theorem inner_lowerVec_left (hη : IsMinkowskiMetric η) (u v : EuclideanSpace ℝ ι) :
    ⟪lowerVec η u, v⟫_ℝ = minkowskiInner η u v := by
  rw [real_inner_comm, inner_lowerVec_right, minkowskiInner_comm hη]

/-- Pairing `⟪raiseVec η u, v⟫_ℝ` equals `minkowskiInner η u v` under `IsMinkowskiMetric η`. -/
theorem inner_raiseVec_left (hη : IsMinkowskiMetric η) (u v : EuclideanSpace ℝ ι) :
    ⟪raiseVec η u, v⟫_ℝ = minkowskiInner η u v := inner_lowerVec_left hη u v

/-- The canonical pairing `⟪lowerVec η u, raiseVec η v⟫_ℝ` equals `⟪u, v⟫_ℝ`. -/
theorem inner_lowerVec_raiseVec (hη : IsMinkowskiMetric η) (u v : EuclideanSpace ℝ ι) :
    ⟪lowerVec η u, raiseVec η v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [inner_lowerVec_left hη, ← inner_raiseVec_right]
  have h : raiseVec η (raiseVec η v) = v := raiseVec_lowerVec hη v
  rw [h]

/-- The Minkowski inner product is invariant under lowering both arguments. -/
theorem minkowskiInner_lowerVec_lowerVec (hη : IsMinkowskiMetric η) (u v : EuclideanSpace ℝ ι) :
    minkowskiInner η (lowerVec η u) (lowerVec η v) = minkowskiInner η u v := by
  rw [← inner_lowerVec_left hη]
  have h : lowerVec η (lowerVec η u) = u := lowerVec_raiseVec hη u
  rw [h, inner_lowerVec_right]

/-- The Minkowski inner product is invariant under raising both arguments. -/
theorem minkowskiInner_raiseVec_raiseVec (hη : IsMinkowskiMetric η) (α β : EuclideanSpace ℝ ι) :
    minkowskiInner η (raiseVec η α) (raiseVec η β) = minkowskiInner η α β :=
  minkowskiInner_lowerVec_lowerVec hη α β

/-- The Minkowski quadratic norm is invariant under index lowering. -/
theorem minkowskiNormSq_lowerVec (hη : IsMinkowskiMetric η) (v : EuclideanSpace ℝ ι) :
    minkowskiNormSq η (lowerVec η v) = minkowskiNormSq η v :=
  minkowskiInner_lowerVec_lowerVec hη v v

/-- The Minkowski quadratic norm is invariant under index raising. -/
theorem minkowskiNormSq_raiseVec (hη : IsMinkowskiMetric η) (α : EuclideanSpace ℝ ι) :
    minkowskiNormSq η (raiseVec η α) = minkowskiNormSq η α :=
  minkowskiInner_raiseVec_raiseVec hη α α

end IndexOperations

end Papers.arxiv_2509_09568
end
