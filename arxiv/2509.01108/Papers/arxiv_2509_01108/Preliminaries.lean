module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vsevolod I. Ivanov,
"Multiobjective Programming and Weighting Scalar Problem", arXiv:2509.01108 (v1),
https://arxiv.org/abs/2509.01108. Original paper copyright (c) 2025 Vsevolod I. Ivanov,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See Papers/arxiv-2509.01108/README.md.
-/

public import PaperLib.Optimization.Multiobjective.LocalCriticality

import PaperLib.Optimization.IntegerProgramming.Motzkin
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Preliminaries: Multiobjective Optimization, Vector Criticality, and Linear Scalarization

This module formalizes the foundational definitions, theorems of the alternative, vector
criticality concepts, and linear scalarization results from Section 2 (Preliminaries) of
Vsevolod I. Ivanov, *"Multiobjective Programming and Weighting Scalar Problem"*,
`arXiv:2509.01108v1` (excluding Proposition 3 (`\label{pr1}`), which depends on invexity from
Section 3 and is proved alongside the unconstrained invexity theory).

Specifically, over the Euclidean decision space `EuclideanSpace ℝ (Fin s)` and vector objective
`f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ`, reusing `Multiobjective.StronglyDominates`,
`Multiobjective.IsEfficient`, `Multiobjective.IsWeaklyEfficient`,
`Multiobjective.IsLocallyWeaklyEfficient`, `Multiobjective.IsParetoCritical`,
`Multiobjective.weightedObj`, and `Multiobjective.stdSimplexSet`:

1. **Jacobian matrix (`Papers.«arxiv-2509.01108».jacobianMatrix`)**: the `n × s` matrix whose
   `(i, k)` entry is the directional Fréchet derivative
   `fderiv ℝ (fun y ↦ f y i) x (EuclideanSpace.single k 1)`, with unconditional directional
   evaluation `(jacobianMatrix f x *ᵥ η.ofLp) i = fderiv ℝ (fun y ↦ f y i) x η`, inner-product
   and coordinate gradient representations, bilinear dot-product associativity, and
   characterizations of `lam ᵥ* jacobianMatrix f x = 0` via weighted sums of Fréchet derivatives
   and gradients.
2. **Vector order and theorems of the alternative**: semi-positivity equivalence
   `0 < y ↔ 0 ≤ y ∧ y ≠ 0` (`Papers.«arxiv-2509.01108».pos_iff_nonneg_and_ne_zero`), Gordan's
   theorem of the alternative (`Papers.«arxiv-2509.01108».gordan_alternative`), and Motzkin's
   theorem of the alternative (`Papers.«arxiv-2509.01108».motzkin_alternative`).
3. **Vector critical points (`Papers.«arxiv-2509.01108».IsVectorCriticalPoint`)**: feasible pairs
   `(xBar, lam)` with `0 ≤ lam`, `lam ≠ 0`, and `lam ᵥ* jacobianMatrix f xBar = 0`, together with
   Fréchet derivative and gradient characterizations, positive scalar invariance, simplex
   normalization into `stdSimplexSet n`, and equivalence with `Multiobjective.IsParetoCritical`.
4. **Weighting scalar problem `(P_λ)` (`Papers.«arxiv-2509.01108».IsWeightingGlobalSol`,
   `Papers.«arxiv-2509.01108».IsUniqueWeightingGlobalSol`)**: global and unique global minimizers
   of `weightedObj lam f` on `S`, inner-product difference characterizations
   `0 ≤ lam ⬝ᵥ (f x - f xBar)` and `0 < lam ⬝ᵥ (f x - f xBar)`, positive weight-scaling
   invariance, first-order necessity of vector criticality at weakly efficient solutions on open
   sets, and weak or Pareto efficiency of weighting problem global or unique global solutions.
5. **Non-degenerate bi-objective witness**: an explicit smooth bi-objective problem on the open ball
   `Metric.ball 0 2 ⊆ EuclideanSpace ℝ (Fin 2)` with nonzero individual objective gradients at `0`
   simultaneously inhabiting vector criticality, unique global scalar optimality, Pareto efficiency,
   and weak Pareto efficiency.

## Main declarations

- `Papers.«arxiv-2509.01108».jacobianMatrix`,
  `Papers.«arxiv-2509.01108».jacobianMatrix_mulVec_ofLp`,
  `Papers.«arxiv-2509.01108».jacobianMatrix_mulVec_ofLp_eq_inner_gradient`,
  `Papers.«arxiv-2509.01108».jacobianMatrix_apply_eq_gradient`,
  `Papers.«arxiv-2509.01108».vecMul_jacobianMatrix_dotProduct_ofLp`,
  `Papers.«arxiv-2509.01108».vecMul_jacobianMatrix_eq_zero_iff_sum_fderiv`,
  `Papers.«arxiv-2509.01108».vecMul_jacobianMatrix_eq_zero_iff_sum_gradient`.
- `Papers.«arxiv-2509.01108».pos_iff_nonneg_and_ne_zero`,
  `Papers.«arxiv-2509.01108».gordan_alternative`, `Papers.«arxiv-2509.01108».motzkin_alternative`.
- `Papers.«arxiv-2509.01108».IsVectorCriticalPoint`,
  `Papers.«arxiv-2509.01108».isVectorCriticalPoint_iff_fderiv`,
  `Papers.«arxiv-2509.01108».isVectorCriticalPoint_iff_gradient`,
  `Papers.«arxiv-2509.01108».IsVectorCriticalPoint.smul`,
  `Papers.«arxiv-2509.01108».IsVectorCriticalPoint.exists_mem_stdSimplexSet`,
  `Papers.«arxiv-2509.01108».exists_isVectorCriticalPoint_iff_isParetoCritical`.
- `Papers.«arxiv-2509.01108».IsWeightingGlobalSol`,
  `Papers.«arxiv-2509.01108».isWeightingGlobalSol_iff_dotProduct_sub_nonneg`,
  `Papers.«arxiv-2509.01108».IsUniqueWeightingGlobalSol`,
  `Papers.«arxiv-2509.01108».isUniqueWeightingGlobalSol_iff_forall_lt`,
  `Papers.«arxiv-2509.01108».isUniqueWeightingGlobalSol_iff_dotProduct_sub_pos`.
- `Papers.«arxiv-2509.01108».exists_mem_stdSimplexSet_isVectorCriticalPoint_of_isWeaklyEfficient`,
  `Papers.«arxiv-2509.01108».isWeaklyEfficient_of_isWeightingGlobalSol`,
  `Papers.«arxiv-2509.01108».isWeaklyEfficient_of_isWeightingGlobalSol_of_nonneg_ne_zero`,
  `Papers.«arxiv-2509.01108».isEfficient_of_isUniqueWeightingGlobalSol`,
  `Papers.«arxiv-2509.01108».exists_nontrivial_preliminaries_witness_fin_two`.

## Source correspondence

Corresponds to `ScalarizationMultiobjective.tex` (`arXiv:2509.01108v1`), Section 2 (Preliminaries):

- Problem `(P)`, Jacobian notation `J f(x)`, and vector inequalities `<`, `≦`, `≤`:
  `Papers.«arxiv-2509.01108».jacobianMatrix`, `Multiobjective.StronglyDominates`, `Pi.le_def`,
  `Papers.«arxiv-2509.01108».pos_iff_nonneg_and_ne_zero`.
- Gordan's Theorem of the Alternative (`\begin{Gordan}`):
  `Papers.«arxiv-2509.01108».gordan_alternative`.
- Motzkin's Theorem of the Alternative (`\begin{Mozkin}`):
  `Papers.«arxiv-2509.01108».motzkin_alternative`.
- Definition 1 (weakly efficient solution): `Multiobjective.IsWeaklyEfficient`.
- Definition 2 (vector critical point): `Papers.«arxiv-2509.01108».IsVectorCriticalPoint`,
  `Papers.«arxiv-2509.01108».isVectorCriticalPoint_iff_fderiv`,
  `Papers.«arxiv-2509.01108».isVectorCriticalPoint_iff_gradient`,
  `Papers.«arxiv-2509.01108».exists_isVectorCriticalPoint_iff_isParetoCritical`.
- Weighting scalar problem `(P_λ)` over `Λ`: `Multiobjective.stdSimplexSet`,
  `Multiobjective.weightedObj`, `Papers.«arxiv-2509.01108».IsWeightingGlobalSol`,
  `Papers.«arxiv-2509.01108».IsUniqueWeightingGlobalSol`.
- Proposition 1 (necessary condition for weak efficiency on an open set):
  `Papers.«arxiv-2509.01108».exists_mem_stdSimplexSet_isVectorCriticalPoint_of_isWeaklyEfficient`
  (and local generalization
  `exists_mem_stdSimplexSet_isVectorCriticalPoint_of_isLocallyWeaklyEfficient`).
- Proposition 2 (Geoffrion scalarization sufficiency for weak efficiency):
  `Papers.«arxiv-2509.01108».isWeaklyEfficient_of_isWeightingGlobalSol`,
  `Papers.«arxiv-2509.01108».isWeaklyEfficient_of_isWeightingGlobalSol_of_nonneg_ne_zero`,
  `Papers.«arxiv-2509.01108».isEfficient_of_isUniqueWeightingGlobalSol`.
-/

@[expose] public section

namespace Papers.arxiv_2509_01108

open Multiobjective
open scoped Topology Matrix RealInnerProductSpace

/-! ### Jacobian matrix of a vector objective on `EuclideanSpace ℝ (Fin s)` -/

section Jacobian

/-- The `n × s` Jacobian matrix `J f(x)` of `f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ` at `x`,
whose `(i, k)` entry is the Fréchet derivative of the `i`-th coordinate objective along the `k`-th
standard basis vector `EuclideanSpace.single k 1`. -/
noncomputable def jacobianMatrix {s n : ℕ}
    (f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin s)) : Matrix (Fin n) (Fin s) ℝ :=
  Matrix.of fun i k ↦ fderiv ℝ (fun y ↦ f y i) x (EuclideanSpace.single k 1)

/-- Definitional equality for `Papers.«arxiv-2509.01108».jacobianMatrix`. -/
theorem jacobianMatrix_def {s n : ℕ}
    (f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin s)) :
    jacobianMatrix f x =
      Matrix.of fun i k ↦ fderiv ℝ (fun y ↦ f y i) x (EuclideanSpace.single k 1) :=
  rfl

@[simp, grind =]
theorem jacobianMatrix_apply {s n : ℕ}
    (f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin s)) (i : Fin n) (k : Fin s) :
    jacobianMatrix f x i k = fderiv ℝ (fun y ↦ f y i) x (EuclideanSpace.single k 1) :=
  rfl

private lemma euclideanSpace_eq_sum_single {s : ℕ} (η : EuclideanSpace ℝ (Fin s)) :
    η = ∑ k : Fin s, η.ofLp k • EuclideanSpace.single k (1 : ℝ) := by
  ext j
  simp [Pi.single_apply]

/-- Multiplying `jacobianMatrix f x` by `η.ofLp` evaluates the coordinate Fréchet derivatives at
`η` unconditionally (by linearity of `fderiv ℝ (fun y ↦ f y i) x`). -/
@[simp, grind =]
theorem jacobianMatrix_mulVec_ofLp {s n : ℕ}
    (f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ)
    (x η : EuclideanSpace ℝ (Fin s)) (i : Fin n) :
    (jacobianMatrix f x *ᵥ η.ofLp) i = fderiv ℝ (fun y ↦ f y i) x η := by
  conv_rhs => rw [euclideanSpace_eq_sum_single η]
  simp [Matrix.mulVec, dotProduct, map_sum, map_smul, smul_eq_mul, mul_comm]

/-- Representation of `(jacobianMatrix f x *ᵥ η.ofLp) i` as the Euclidean inner product with the
Hilbert-space gradient `gradient (fun y ↦ f y i) x`. -/
theorem jacobianMatrix_mulVec_ofLp_eq_inner_gradient {s n : ℕ}
    (f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ)
    (x η : EuclideanSpace ℝ (Fin s)) (i : Fin n) :
    (jacobianMatrix f x *ᵥ η.ofLp) i = ⟪gradient (fun y ↦ f y i) x, η⟫ := by
  rw [jacobianMatrix_mulVec_ofLp, ← toDual_gradient (𝕜 := ℝ),
    InnerProductSpace.toDual_apply_apply]

/-- Each entry `jacobianMatrix f x i k` equals the `k`-th coordinate of
`gradient (fun y ↦ f y i) x`. -/
theorem jacobianMatrix_apply_eq_gradient {s n : ℕ}
    (f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin s)) (i : Fin n) (k : Fin s) :
    jacobianMatrix f x i k = (gradient (fun y ↦ f y i) x).ofLp k := by
  have h := jacobianMatrix_mulVec_ofLp_eq_inner_gradient f x (EuclideanSpace.single k 1) i
  rw [jacobianMatrix_mulVec_ofLp, ← jacobianMatrix_apply, EuclideanSpace.inner_single_right] at h
  simpa using h

/-- Bilinear associativity `(lam ᵥ* jacobianMatrix f x) ⬝ᵥ η.ofLp =
lam ⬝ᵥ (jacobianMatrix f x *ᵥ η.ofLp)`. -/
theorem vecMul_jacobianMatrix_dotProduct_ofLp {s n : ℕ}
    (f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ)
    (x η : EuclideanSpace ℝ (Fin s)) (lam : Fin n → ℝ) :
    (lam ᵥ* jacobianMatrix f x) ⬝ᵥ η.ofLp = lam ⬝ᵥ (jacobianMatrix f x *ᵥ η.ofLp) :=
  (Matrix.dotProduct_mulVec lam (jacobianMatrix f x) η.ofLp).symm

/-- Vanishing of the row-matrix product `lam ᵥ* jacobianMatrix f x` is equivalent to vanishing of
the weighted sum of coordinate Fréchet derivatives. -/
theorem vecMul_jacobianMatrix_eq_zero_iff_sum_fderiv {s n : ℕ}
    (f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin s)) (lam : Fin n → ℝ) :
    lam ᵥ* jacobianMatrix f x = 0 ↔
      ∑ i : Fin n, lam i • fderiv ℝ (fun y ↦ f y i) x = 0 := by
  constructor
  · intro h
    ext η
    have hdot := vecMul_jacobianMatrix_dotProduct_ofLp f x η lam
    rw [h, zero_dotProduct] at hdot
    simpa [dotProduct, sum_apply, smul_apply, smul_eq_mul] using hdot.symm
  · intro h
    ext k
    have hk := DFunLike.congr_fun h (EuclideanSpace.single k 1)
    simpa [Matrix.vecMul, dotProduct, sum_apply, smul_apply, smul_eq_mul] using hk

/-- Vanishing of `lam ᵥ* jacobianMatrix f x` is equivalent to vanishing of the weighted sum of
coordinate gradients in `EuclideanSpace ℝ (Fin s)`. -/
theorem vecMul_jacobianMatrix_eq_zero_iff_sum_gradient {s n : ℕ}
    (f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin s)) (lam : Fin n → ℝ) :
    lam ᵥ* jacobianMatrix f x = 0 ↔
      ∑ i : Fin n, lam i • gradient (fun y ↦ f y i) x = 0 := by
  rw [vecMul_jacobianMatrix_eq_zero_iff_sum_fderiv]
  have hinj := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin s))).injective
  rw [← hinj.eq_iff, map_sum, map_zero]
  simp only [map_smul, toDual_gradient]

end Jacobian

/-! ### Semi-positivity and theorems of the alternative -/

section Alternatives

/-- On `ι → ℝ`, strict inequality `0 < y` in the product partial order is equivalent to
coordinatewise nonnegativity `0 ≤ y` together with `y ≠ 0`. -/
theorem pos_iff_nonneg_and_ne_zero {ι : Type*} {y : ι → ℝ} :
    0 < y ↔ 0 ≤ y ∧ y ≠ 0 :=
  lt_iff_le_and_ne.trans (and_congr_right' ne_comm)

/-- **Gordan's theorem of the alternative.** For any real `m × s` matrix `A`, either `A *ᵥ x < 0`
in every coordinate has a solution `x : Fin s → ℝ`, or `Aᵀ *ᵥ y = 0` has a nonzero nonnegative
solution `y : Fin m → ℝ`, and never both. -/
theorem gordan_alternative {m s : ℕ} (A : Matrix (Fin m) (Fin s) ℝ) :
    Xor (∃ x : Fin s → ℝ, ∀ i, (A *ᵥ x) i < 0)
      (∃ y : Fin m → ℝ, Aᵀ *ᵥ y = 0 ∧ 0 ≤ y ∧ y ≠ 0) :=
  A.xor_exists_forall_mulVec_lt_zero

/-- **Motzkin's theorem of the alternative.** For real matrices `A : Matrix (Fin n) (Fin s) ℝ` and
`B : Matrix (Fin m) (Fin s) ℝ`, either `(∀ i, (A *ᵥ x) i < 0) ∧ B *ᵥ x ≤ 0` has a solution
`x : Fin s → ℝ`, or `Aᵀ *ᵥ y + Bᵀ *ᵥ z = 0` has a solution `(y, z)` with `0 < y` (equivalently
`0 ≤ y` and `y ≠ 0`) and `0 ≤ z`, and never both. -/
theorem motzkin_alternative {n m s : ℕ}
    (A : Matrix (Fin n) (Fin s) ℝ) (B : Matrix (Fin m) (Fin s) ℝ) :
    Xor (∃ x : Fin s → ℝ, (∀ i, (A *ᵥ x) i < 0) ∧ B *ᵥ x ≤ 0)
      (∃ (y : Fin n → ℝ) (z : Fin m → ℝ), Aᵀ *ᵥ y + Bᵀ *ᵥ z = 0 ∧ 0 < y ∧ 0 ≤ z) := by
  simpa only [pos_iff_nonneg_and_ne_zero, and_assoc] using
    A.xor_exists_forall_mulVec_lt_zero_and_le_zero B

end Alternatives

/-! ### Vector critical points -/

section VectorCriticalPoint

/-- A pair `(xBar, lam)` is a *vector critical point* for `f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ`
on `S` if `xBar ∈ S`, `0 ≤ lam`, `lam ≠ 0`, and `lam ᵥ* jacobianMatrix f xBar = 0`. -/
def IsVectorCriticalPoint {s n : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin s)))
    (f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ)
    (xBar : EuclideanSpace ℝ (Fin s)) (lam : Fin n → ℝ) : Prop :=
  xBar ∈ S ∧ 0 ≤ lam ∧ lam ≠ 0 ∧ lam ᵥ* jacobianMatrix f xBar = 0

/-- Definitional equality for `Papers.«arxiv-2509.01108».IsVectorCriticalPoint`. -/
theorem isVectorCriticalPoint_def {s n : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin s)))
    (f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ)
    (xBar : EuclideanSpace ℝ (Fin s)) (lam : Fin n → ℝ) :
    IsVectorCriticalPoint S f xBar lam =
      (xBar ∈ S ∧ 0 ≤ lam ∧ lam ≠ 0 ∧ lam ᵥ* jacobianMatrix f xBar = 0) :=
  rfl

@[simp, grind =]
theorem isVectorCriticalPoint_iff {s n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {xBar : EuclideanSpace ℝ (Fin s)} {lam : Fin n → ℝ} :
    IsVectorCriticalPoint S f xBar lam ↔
      xBar ∈ S ∧ 0 ≤ lam ∧ lam ≠ 0 ∧ lam ᵥ* jacobianMatrix f xBar = 0 :=
  Iff.rfl

/-- Feasibility projection `xBar ∈ S` for `IsVectorCriticalPoint`. -/
theorem IsVectorCriticalPoint.mem {s n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {xBar : EuclideanSpace ℝ (Fin s)} {lam : Fin n → ℝ}
    (h : IsVectorCriticalPoint S f xBar lam) : xBar ∈ S :=
  h.1

/-- Nonnegativity projection `0 ≤ lam` for `IsVectorCriticalPoint`. -/
theorem IsVectorCriticalPoint.nonneg {s n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {xBar : EuclideanSpace ℝ (Fin s)} {lam : Fin n → ℝ}
    (h : IsVectorCriticalPoint S f xBar lam) : 0 ≤ lam :=
  h.2.1

/-- Nonzero multiplier projection `lam ≠ 0` for `IsVectorCriticalPoint`. -/
theorem IsVectorCriticalPoint.ne_zero {s n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {xBar : EuclideanSpace ℝ (Fin s)} {lam : Fin n → ℝ}
    (h : IsVectorCriticalPoint S f xBar lam) : lam ≠ 0 :=
  h.2.2.1

/-- Semi-positivity `0 < lam` in the product order on `Fin n → ℝ` for `IsVectorCriticalPoint`. -/
theorem IsVectorCriticalPoint.pos {s n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {xBar : EuclideanSpace ℝ (Fin s)} {lam : Fin n → ℝ}
    (h : IsVectorCriticalPoint S f xBar lam) : 0 < lam :=
  pos_iff_nonneg_and_ne_zero.mpr ⟨h.nonneg, h.ne_zero⟩

/-- Every vector critical multiplier `lam` has at least one strictly positive coordinate. -/
theorem IsVectorCriticalPoint.exists_pos {s n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {xBar : EuclideanSpace ℝ (Fin s)} {lam : Fin n → ℝ}
    (h : IsVectorCriticalPoint S f xBar lam) : ∃ i : Fin n, 0 < lam i :=
  (Pi.lt_def.mp h.pos).2

/-- Stationarity projection `lam ᵥ* jacobianMatrix f xBar = 0` for `IsVectorCriticalPoint`. -/
theorem IsVectorCriticalPoint.vecMul_jacobianMatrix_eq_zero {s n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {xBar : EuclideanSpace ℝ (Fin s)} {lam : Fin n → ℝ}
    (h : IsVectorCriticalPoint S f xBar lam) : lam ᵥ* jacobianMatrix f xBar = 0 :=
  h.2.2.2

/-- Characterization of `IsVectorCriticalPoint` via weighted sums of coordinate Fréchet
derivatives. -/
theorem isVectorCriticalPoint_iff_fderiv {s n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {xBar : EuclideanSpace ℝ (Fin s)} {lam : Fin n → ℝ} :
    IsVectorCriticalPoint S f xBar lam ↔
      xBar ∈ S ∧ 0 ≤ lam ∧ lam ≠ 0 ∧
        ∑ i : Fin n, lam i • fderiv ℝ (fun y ↦ f y i) xBar = 0 := by
  rw [isVectorCriticalPoint_iff, vecMul_jacobianMatrix_eq_zero_iff_sum_fderiv]

/-- Characterization of `IsVectorCriticalPoint` via weighted sums of coordinate gradients. -/
theorem isVectorCriticalPoint_iff_gradient {s n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {xBar : EuclideanSpace ℝ (Fin s)} {lam : Fin n → ℝ} :
    IsVectorCriticalPoint S f xBar lam ↔
      xBar ∈ S ∧ 0 ≤ lam ∧ lam ≠ 0 ∧
        ∑ i : Fin n, lam i • gradient (fun y ↦ f y i) xBar = 0 := by
  rw [isVectorCriticalPoint_iff, vecMul_jacobianMatrix_eq_zero_iff_sum_gradient]

/-- Scaling the multiplier `lam` by a strictly positive scalar `0 < c` preserves
`IsVectorCriticalPoint`. -/
theorem IsVectorCriticalPoint.smul {s n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {xBar : EuclideanSpace ℝ (Fin s)} {lam : Fin n → ℝ} {c : ℝ}
    (h : IsVectorCriticalPoint S f xBar lam) (hc : 0 < c) :
    IsVectorCriticalPoint S f xBar (c • lam) := by
  refine ⟨h.mem, fun i ↦ mul_nonneg hc.le (h.nonneg i), smul_ne_zero hc.ne' h.ne_zero, ?_⟩
  rw [Matrix.smul_vecMul, h.vecMul_jacobianMatrix_eq_zero, smul_zero]

/-- Positive scalar invariance of `IsVectorCriticalPoint` in the multiplier argument. -/
theorem isVectorCriticalPoint_smul_iff {s n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {xBar : EuclideanSpace ℝ (Fin s)} {lam : Fin n → ℝ} {c : ℝ} (hc : 0 < c) :
    IsVectorCriticalPoint S f xBar (c • lam) ↔ IsVectorCriticalPoint S f xBar lam := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul hc⟩
  simpa [inv_smul_smul₀ hc.ne'] using h.smul (inv_pos.mpr hc)

/-- Normalizing a vector critical multiplier `lam` by `(∑ i, lam i)⁻¹` produces a probability
weight vector in `stdSimplexSet n`. -/
theorem IsVectorCriticalPoint.normalize_mem_stdSimplexSet {s n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {xBar : EuclideanSpace ℝ (Fin s)} {lam : Fin n → ℝ}
    (h : IsVectorCriticalPoint S f xBar lam) :
    (∑ i, lam i)⁻¹ • lam ∈ stdSimplexSet n := by
  obtain ⟨i₀, hi₀⟩ := h.exists_pos
  have hsum_pos : 0 < ∑ i, lam i :=
    Finset.sum_pos' (fun i _ ↦ h.nonneg i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
  rw [mem_stdSimplexSet_iff]
  refine ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hsum_pos.le) (h.nonneg i), ?_⟩
  simp [ ← Finset.mul_sum, inv_mul_cancel₀ hsum_pos.ne']

/-- Normalizing a vector critical multiplier `lam` by `(∑ i, lam i)⁻¹` preserves
`IsVectorCriticalPoint`. -/
theorem IsVectorCriticalPoint.smul_inv_sum {s n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {xBar : EuclideanSpace ℝ (Fin s)} {lam : Fin n → ℝ}
    (h : IsVectorCriticalPoint S f xBar lam) :
    IsVectorCriticalPoint S f xBar ((∑ i, lam i)⁻¹ • lam) := by
  obtain ⟨i₀, hi₀⟩ := h.exists_pos
  have hsum_pos : 0 < ∑ i, lam i :=
    Finset.sum_pos' (fun i _ ↦ h.nonneg i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
  exact h.smul (inv_pos.mpr hsum_pos)

/-- Every vector critical point admits a normalized multiplier in `stdSimplexSet n`. -/
theorem IsVectorCriticalPoint.exists_mem_stdSimplexSet {s n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {xBar : EuclideanSpace ℝ (Fin s)} {lam : Fin n → ℝ}
    (h : IsVectorCriticalPoint S f xBar lam) :
    ∃ lam' ∈ stdSimplexSet n, IsVectorCriticalPoint S f xBar lam' :=
  ⟨(∑ i, lam i)⁻¹ • lam, h.normalize_mem_stdSimplexSet, h.smul_inv_sum⟩

/-- Existence of a vector critical multiplier `lam` at `xBar` is equivalent to feasibility
`xBar ∈ S` together with `IsParetoCritical f xBar`. -/
theorem exists_isVectorCriticalPoint_iff_isParetoCritical {s n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {xBar : EuclideanSpace ℝ (Fin s)} :
    (∃ lam : Fin n → ℝ, IsVectorCriticalPoint S f xBar lam) ↔
      xBar ∈ S ∧ IsParetoCritical f xBar := by
  constructor
  · rintro ⟨lam, h⟩
    obtain ⟨lam', hmem, hcrit⟩ := h.exists_mem_stdSimplexSet
    rw [mem_stdSimplexSet_iff] at hmem
    rw [isVectorCriticalPoint_iff_fderiv] at hcrit
    exact ⟨h.mem, isParetoCritical_iff.mpr ⟨lam', hmem.1, hmem.2, hcrit.2.2.2⟩⟩
  · rintro ⟨hxBar, hpc⟩
    obtain ⟨lam, hlam0, hsum, hfderiv⟩ := isParetoCritical_iff.mp hpc
    have hne : lam ≠ 0 := by
      intro h0
      rw [h0] at hsum
      simp at hsum
    exact ⟨lam, isVectorCriticalPoint_iff_fderiv.mpr ⟨hxBar, hlam0, hne, hfderiv⟩⟩

end VectorCriticalPoint

/-! ### Weighting scalar problem `(P_λ)`: global and unique global solutions -/

section WeightingScalarProblem

private lemma dotProduct_sub_eq_weightedObj_sub {s n : ℕ}
    (f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ)
    (lam : Fin n → ℝ) (x xBar : EuclideanSpace ℝ (Fin s)) :
    lam ⬝ᵥ (f x - f xBar) = weightedObj lam f x - weightedObj lam f xBar := by
  simp only [dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, weightedObj_apply]

/-- `xBar` is a global solution of the weighting scalar problem `(P_λ)` on `S` if `xBar ∈ S` and
`xBar` minimizes `weightedObj lam f` over `S`. -/
def IsWeightingGlobalSol {s n : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin s)))
    (f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ)
    (lam : Fin n → ℝ) (xBar : EuclideanSpace ℝ (Fin s)) : Prop :=
  xBar ∈ S ∧ IsMinOn (weightedObj lam f) S xBar

/-- Definitional equality for `Papers.«arxiv-2509.01108».IsWeightingGlobalSol`. -/
theorem isWeightingGlobalSol_def {s n : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin s)))
    (f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ)
    (lam : Fin n → ℝ) (xBar : EuclideanSpace ℝ (Fin s)) :
    IsWeightingGlobalSol S f lam xBar = (xBar ∈ S ∧ IsMinOn (weightedObj lam f) S xBar) :=
  rfl

@[simp, grind =]
theorem isWeightingGlobalSol_iff {s n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {lam : Fin n → ℝ} {xBar : EuclideanSpace ℝ (Fin s)} :
    IsWeightingGlobalSol S f lam xBar ↔ xBar ∈ S ∧ IsMinOn (weightedObj lam f) S xBar :=
  Iff.rfl

/-- Feasibility projection `xBar ∈ S` for `IsWeightingGlobalSol`. -/
theorem IsWeightingGlobalSol.mem {s n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {lam : Fin n → ℝ} {xBar : EuclideanSpace ℝ (Fin s)}
    (h : IsWeightingGlobalSol S f lam xBar) : xBar ∈ S :=
  h.1

/-- Optimality projection `IsMinOn (weightedObj lam f) S xBar` for `IsWeightingGlobalSol`. -/
theorem IsWeightingGlobalSol.isMinOn {s n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {lam : Fin n → ℝ} {xBar : EuclideanSpace ℝ (Fin s)}
    (h : IsWeightingGlobalSol S f lam xBar) : IsMinOn (weightedObj lam f) S xBar :=
  h.2

/-- Pointwise inequality characterization of `IsWeightingGlobalSol`. -/
theorem isWeightingGlobalSol_iff_forall_le {s n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {lam : Fin n → ℝ} {xBar : EuclideanSpace ℝ (Fin s)} :
    IsWeightingGlobalSol S f lam xBar ↔
      xBar ∈ S ∧ ∀ x ∈ S, weightedObj lam f xBar ≤ weightedObj lam f x := by
  simp only [isWeightingGlobalSol_iff, isMinOn_iff]

/-- Dot-product difference characterization `0 ≤ lam ⬝ᵥ (f x - f xBar)` of
`IsWeightingGlobalSol`. -/
theorem isWeightingGlobalSol_iff_dotProduct_sub_nonneg {s n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {lam : Fin n → ℝ} {xBar : EuclideanSpace ℝ (Fin s)} :
    IsWeightingGlobalSol S f lam xBar ↔
      xBar ∈ S ∧ ∀ x ∈ S, 0 ≤ lam ⬝ᵥ (f x - f xBar) := by
  rw [isWeightingGlobalSol_iff_forall_le]
  simp only [dotProduct_sub_eq_weightedObj_sub, sub_nonneg]

/-- Positive weight-scaling invariance (`0 < c`) of `IsWeightingGlobalSol`. -/
theorem isWeightingGlobalSol_smul_iff {s n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {lam : Fin n → ℝ} {xBar : EuclideanSpace ℝ (Fin s)} {c : ℝ} (hc : 0 < c) :
    IsWeightingGlobalSol S f (c • lam) xBar ↔ IsWeightingGlobalSol S f lam xBar := by
  have hsmul : c • lam = fun i ↦ c * lam i := rfl
  rw [isWeightingGlobalSol_iff, isWeightingGlobalSol_iff, hsmul, isMinOn_weightedObj_smul_iff hc]

/-- `xBar` is the unique global solution of the weighting scalar problem `(P_λ)` on `S` if `xBar`
is a global solution and every global solution in `S` equals `xBar`. -/
def IsUniqueWeightingGlobalSol {s n : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin s)))
    (f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ)
    (lam : Fin n → ℝ) (xBar : EuclideanSpace ℝ (Fin s)) : Prop :=
  IsWeightingGlobalSol S f lam xBar ∧
    ∀ x ∈ S, IsWeightingGlobalSol S f lam x → x = xBar

/-- Definitional equality for `Papers.«arxiv-2509.01108».IsUniqueWeightingGlobalSol`. -/
theorem isUniqueWeightingGlobalSol_def {s n : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin s)))
    (f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ)
    (lam : Fin n → ℝ) (xBar : EuclideanSpace ℝ (Fin s)) :
    IsUniqueWeightingGlobalSol S f lam xBar =
      (IsWeightingGlobalSol S f lam xBar ∧
        ∀ x ∈ S, IsWeightingGlobalSol S f lam x → x = xBar) :=
  rfl

@[simp, grind =]
theorem isUniqueWeightingGlobalSol_iff {s n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {lam : Fin n → ℝ} {xBar : EuclideanSpace ℝ (Fin s)} :
    IsUniqueWeightingGlobalSol S f lam xBar ↔
      IsWeightingGlobalSol S f lam xBar ∧
        ∀ x ∈ S, IsWeightingGlobalSol S f lam x → x = xBar :=
  Iff.rfl

/-- Global-solution projection for `IsUniqueWeightingGlobalSol`. -/
theorem IsUniqueWeightingGlobalSol.isWeightingGlobalSol {s n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {lam : Fin n → ℝ} {xBar : EuclideanSpace ℝ (Fin s)}
    (h : IsUniqueWeightingGlobalSol S f lam xBar) : IsWeightingGlobalSol S f lam xBar :=
  h.1

/-- Feasibility projection `xBar ∈ S` for `IsUniqueWeightingGlobalSol`. -/
theorem IsUniqueWeightingGlobalSol.mem {s n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {lam : Fin n → ℝ} {xBar : EuclideanSpace ℝ (Fin s)}
    (h : IsUniqueWeightingGlobalSol S f lam xBar) : xBar ∈ S :=
  h.1.mem

/-- Uniqueness projection for `IsUniqueWeightingGlobalSol`. -/
theorem IsUniqueWeightingGlobalSol.eq_of_isWeightingGlobalSol {s n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {lam : Fin n → ℝ} {xBar x : EuclideanSpace ℝ (Fin s)}
    (h : IsUniqueWeightingGlobalSol S f lam xBar)
    (hsol : IsWeightingGlobalSol S f lam x) : x = xBar :=
  h.2 x hsol.mem hsol

/-- Strict inequality characterization of `IsUniqueWeightingGlobalSol`: `xBar ∈ S` and every
`x ∈ S` with `x ≠ xBar` has strictly larger weighted objective value. -/
theorem isUniqueWeightingGlobalSol_iff_forall_lt {s n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {lam : Fin n → ℝ} {xBar : EuclideanSpace ℝ (Fin s)} :
    IsUniqueWeightingGlobalSol S f lam xBar ↔
      xBar ∈ S ∧ ∀ x ∈ S, x ≠ xBar → weightedObj lam f xBar < weightedObj lam f x := by
  constructor
  · rintro ⟨⟨hxBar, hmin⟩, huniq⟩
    refine ⟨hxBar, fun x hx hne ↦ lt_of_le_of_ne (hmin hx) fun heq ↦ hne ?_⟩
    exact huniq x hx ⟨hx, fun y hy ↦ heq ▸ hmin hy⟩
  · rintro ⟨hxBar, hlt⟩
    refine ⟨⟨hxBar, fun x hx ↦ ?_⟩, fun x hx hsol ↦ ?_⟩
    · by_cases heq : x = xBar
      · subst heq; exact le_rfl
      · exact (hlt x hx heq).le
    · by_contra hne
      exact not_lt_of_ge (hsol.isMinOn hxBar) (hlt x hx hne)

/-- Strict dot-product difference characterization `0 < lam ⬝ᵥ (f x - f xBar)` of
`IsUniqueWeightingGlobalSol`. -/
theorem isUniqueWeightingGlobalSol_iff_dotProduct_sub_pos {s n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {lam : Fin n → ℝ} {xBar : EuclideanSpace ℝ (Fin s)} :
    IsUniqueWeightingGlobalSol S f lam xBar ↔
      xBar ∈ S ∧ ∀ x ∈ S, x ≠ xBar → 0 < lam ⬝ᵥ (f x - f xBar) := by
  rw [isUniqueWeightingGlobalSol_iff_forall_lt]
  simp only [dotProduct_sub_eq_weightedObj_sub, sub_pos]

/-- Positive weight-scaling invariance (`0 < c`) of `IsUniqueWeightingGlobalSol`. -/
theorem isUniqueWeightingGlobalSol_smul_iff {s n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {lam : Fin n → ℝ} {xBar : EuclideanSpace ℝ (Fin s)} {c : ℝ} (hc : 0 < c) :
    IsUniqueWeightingGlobalSol S f (c • lam) xBar ↔
      IsUniqueWeightingGlobalSol S f lam xBar := by
  simp only [isUniqueWeightingGlobalSol_iff, isWeightingGlobalSol_smul_iff hc]

end WeightingScalarProblem

/-! ### Necessary and sufficient optimality conditions for linear scalarization -/

section OptimalityPropositions

/-- First-order necessity for local weak Pareto efficiency on an open feasible set `S`: if `S` is
open, `f` is Fréchet differentiable on `S`, and `xBar` is locally weakly efficient on `S`, then
there exists `lam ∈ stdSimplexSet n` such that `(xBar, lam)` is a vector critical point for `f` on
`S`. -/
theorem exists_mem_stdSimplexSet_isVectorCriticalPoint_of_isLocallyWeaklyEfficient
    {s n : ℕ} [NeZero n]
    {S : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {xBar : EuclideanSpace ℝ (Fin s)}
    (hS : IsOpen S) (hf : DifferentiableOn ℝ f S)
    (hx : IsLocallyWeaklyEfficient S f xBar) :
    ∃ lam ∈ stdSimplexSet n, IsVectorCriticalPoint S f xBar lam := by
  obtain ⟨hxBar, N, hN, hWN⟩ := isLocallyWeaklyEfficient_iff.mp hx
  have hSN : S ∩ N ∈ 𝓝 xBar := Filter.inter_mem (hS.mem_nhds hxBar) hN
  have hloc_univ : IsLocallyWeaklyEfficient Set.univ f xBar :=
    isLocallyWeaklyEfficient_iff.mpr ⟨Set.mem_univ xBar, S ∩ N, hSN,
      by simpa only [Set.univ_inter] using hWN⟩
  have hdiff_f : DifferentiableAt ℝ f xBar := hf.differentiableAt (hS.mem_nhds hxBar)
  have hdiff : ∀ i : Fin n, DifferentiableAt ℝ (fun y ↦ f y i) xBar :=
    differentiableAt_pi.mp hdiff_f
  have hpc : IsParetoCritical f xBar := hloc_univ.isParetoCritical hdiff
  obtain ⟨lam, hcrit⟩ :=
    exists_isVectorCriticalPoint_iff_isParetoCritical.mpr ⟨hxBar, hpc⟩
  exact hcrit.exists_mem_stdSimplexSet

/-- First-order necessity for weak Pareto efficiency on an open feasible set `S`: if `S` is open,
`f` is Fréchet differentiable on `S`, and `xBar` is weakly efficient on `S`, then there exists
`lam ∈ stdSimplexSet n` such that `(xBar, lam)` is a vector critical point for `f` on `S`. -/
theorem exists_mem_stdSimplexSet_isVectorCriticalPoint_of_isWeaklyEfficient
    {s n : ℕ} [NeZero n]
    {S : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {xBar : EuclideanSpace ℝ (Fin s)}
    (hS : IsOpen S) (hf : DifferentiableOn ℝ f S)
    (hx : IsWeaklyEfficient S f xBar) :
    ∃ lam ∈ stdSimplexSet n, IsVectorCriticalPoint S f xBar lam :=
  exists_mem_stdSimplexSet_isVectorCriticalPoint_of_isLocallyWeaklyEfficient
    hS hf hx.isLocallyWeaklyEfficient

/-- Every global solution of the weighting scalar problem `(P_λ)` for nonnegative nonzero weights
`0 ≤ lam`, `lam ≠ 0` is weakly Pareto efficient on `S`. -/
theorem isWeaklyEfficient_of_isWeightingGlobalSol_of_nonneg_ne_zero
    {s n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {lam : Fin n → ℝ} {xBar : EuclideanSpace ℝ (Fin s)}
    (hlam0 : 0 ≤ lam) (hlam_ne : lam ≠ 0)
    (hsol : IsWeightingGlobalSol S f lam xBar) :
    IsWeaklyEfficient S f xBar := by
  have hpos : 0 < lam := pos_iff_nonneg_and_ne_zero.mpr ⟨hlam0, hlam_ne⟩
  exact isWeaklyEfficient_of_isMinOn_weightedObj hsol.mem hlam0 (Pi.lt_def.mp hpos).2 hsol.isMinOn

/-- Every global solution `xBar` of the weighting scalar problem `(P_λ)` for `lam ∈ stdSimplexSet n`
is weakly Pareto efficient for `f` on `S`. -/
theorem isWeaklyEfficient_of_isWeightingGlobalSol
    {s n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {lam : Fin n → ℝ} {xBar : EuclideanSpace ℝ (Fin s)}
    (hlam : lam ∈ stdSimplexSet n)
    (hsol : IsWeightingGlobalSol S f lam xBar) :
    IsWeaklyEfficient S f xBar := by
  obtain ⟨hlam0, hsum⟩ := mem_stdSimplexSet_iff.mp hlam
  have hne : lam ≠ 0 := by
    intro h0
    rw [h0] at hsum
    simp at hsum
  exact isWeaklyEfficient_of_isWeightingGlobalSol_of_nonneg_ne_zero hlam0 hne hsol

/-- Every unique global solution `xBar` of the weighting scalar problem `(P_λ)` for nonnegative
weights `0 ≤ lam` is Pareto efficient for `f` on `S`. -/
theorem isEfficient_of_isUniqueWeightingGlobalSol
    {s n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin s))}
    {f : EuclideanSpace ℝ (Fin s) → Fin n → ℝ}
    {lam : Fin n → ℝ} {xBar : EuclideanSpace ℝ (Fin s)}
    (hlam0 : 0 ≤ lam)
    (hsol : IsUniqueWeightingGlobalSol S f lam xBar) :
    IsEfficient S f xBar :=
  isEfficient_of_unique_isMinOn_weightedObj hsol.mem hlam0 hsol.isWeightingGlobalSol.isMinOn
    fun x hx hmin ↦ hsol.2 x hx ⟨hx, hmin⟩

end OptimalityPropositions

/-! ### Non-degenerate bi-objective witness (`s = 2, n = 2`) -/

section Witness

/-- Non-degenerate smooth bi-objective witness on `S = Metric.ball 0 2 ⊆ EuclideanSpace ℝ (Fin 2)`
exhibiting a proper open feasible set, an objective map `f` with nonzero individual coordinate
gradients at `0`, and simplex weights `lam ∈ stdSimplexSet 2` such that `0` is the unique global
solution of `(P_λ)`, Pareto efficient, weakly Pareto efficient, and a vector critical point for
`f` at `lam`. -/
theorem exists_nontrivial_preliminaries_witness_fin_two :
    ∃ (S : Set (EuclideanSpace ℝ (Fin 2)))
      (f : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
      (xBar : EuclideanSpace ℝ (Fin 2)) (lam : Fin 2 → ℝ),
      IsOpen S ∧ S ≠ Set.univ ∧ DifferentiableOn ℝ f S ∧
      lam ∈ stdSimplexSet 2 ∧
      jacobianMatrix f xBar 0 ≠ 0 ∧ jacobianMatrix f xBar 1 ≠ 0 ∧
      IsUniqueWeightingGlobalSol S f lam xBar ∧
      IsEfficient S f xBar ∧
      IsWeaklyEfficient S f xBar ∧
      IsVectorCriticalPoint S f xBar lam ∧
      (∃ μ ∈ stdSimplexSet 2, IsVectorCriticalPoint S f xBar μ) := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 2
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let f : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun x i ↦
    if i = 0 then (p₀ x) ^ 2 - p₀ x + (p₁ x) ^ 2
    else (p₀ x) ^ 2 + p₀ x + (p₁ x) ^ 2
  let xBar : EuclideanSpace ℝ (Fin 2) := 0
  let lam : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hS_open : IsOpen S := Metric.isOpen_ball
  have hS_ne_univ : S ≠ Set.univ := by
    intro huniv
    let z : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 3
    have hmem : z ∈ S := by rw [huniv]; exact Set.mem_univ z
    rw [Metric.mem_ball, dist_zero_right] at hmem
    have hsq : ‖z‖ ^ 2 = 9 := by
      rw [EuclideanSpace.norm_sq_eq]
      norm_num [z, Pi.single_apply, Fin.sum_univ_two]
    nlinarith [norm_nonneg z]
  have hf_diff : Differentiable ℝ f := by
    rw [differentiable_pi]
    intro i
    fin_cases i
    · simp [f]
    · simp [f]
  have hlam_mem : lam ∈ stdSimplexSet 2 := by
    rw [mem_stdSimplexSet_iff]
    refine ⟨fun _ ↦ by norm_num [lam], ?_⟩
    norm_num [lam, Fin.sum_univ_two]
  have hf0_fderiv : fderiv ℝ (fun y ↦ f y 0) xBar = -p₀ := by
    have hf0_eq : (fun y ↦ f y 0) = fun y ↦ (p₀ y) ^ 2 - p₀ y + (p₁ y) ^ 2 := rfl
    rw [hf0_eq]
    have hsq0 : HasFDerivAt (fun y ↦ (p₀ y) ^ 2) ((2 * p₀ xBar) • p₀) xBar := by
      simpa [pow_two, two_mul, add_smul] using p₀.hasFDerivAt.pow 2
    have hsq1 : HasFDerivAt (fun y ↦ (p₁ y) ^ 2) ((2 * p₁ xBar) • p₁) xBar := by
      simpa [pow_two, two_mul, add_smul] using p₁.hasFDerivAt.pow 2
    have htot := (hsq0.fun_sub p₀.hasFDerivAt).fun_add hsq1
    have hx0 : p₀ xBar = 0 := by simp [xBar]
    have hx1 : p₁ xBar = 0 := by simp [xBar]
    rw [hx0, hx1] at htot
    simpa using htot.fderiv
  have hf1_fderiv : fderiv ℝ (fun y ↦ f y 1) xBar = p₀ := by
    have hf1_eq : (fun y ↦ f y 1) = fun y ↦ (p₀ y) ^ 2 + p₀ y + (p₁ y) ^ 2 := rfl
    rw [hf1_eq]
    have hsq0 : HasFDerivAt (fun y ↦ (p₀ y) ^ 2) ((2 * p₀ xBar) • p₀) xBar := by
      simpa [pow_two, two_mul, add_smul] using p₀.hasFDerivAt.pow 2
    have hsq1 : HasFDerivAt (fun y ↦ (p₁ y) ^ 2) ((2 * p₁ xBar) • p₁) xBar := by
      simpa [pow_two, two_mul, add_smul] using p₁.hasFDerivAt.pow 2
    have htot := (hsq0.fun_add p₀.hasFDerivAt).fun_add hsq1
    have hx0 : p₀ xBar = 0 := by simp [xBar]
    have hx1 : p₁ xBar = 0 := by simp [xBar]
    rw [hx0, hx1] at htot
    simpa using htot.fderiv
  have hjac0_ne : jacobianMatrix f xBar 0 ≠ 0 := by
    intro h0
    have hval := congrFun h0 0
    simp [jacobianMatrix_apply, hf0_fderiv, p₀] at hval
  have hjac1_ne : jacobianMatrix f xBar 1 ≠ 0 := by
    intro h0
    have hval := congrFun h0 0
    simp [jacobianMatrix_apply, hf1_fderiv, p₀] at hval
  have hxBar_mem : xBar ∈ S := Metric.mem_ball_self (by norm_num)
  have huniq_sol : IsUniqueWeightingGlobalSol S f lam xBar := by
    rw [isUniqueWeightingGlobalSol_iff_forall_lt]
    refine ⟨hxBar_mem, fun x _ hne ↦ ?_⟩
    have hw_x : weightedObj lam f x = (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 := by
      rw [weightedObj_fin_two]
      dsimp [lam, f, p₀, p₁]
      ring
    have hw_0 : weightedObj lam f xBar = 0 := by
      rw [weightedObj_fin_two]
      simp [lam, f, xBar, p₀, p₁]
    rw [hw_0, hw_x]
    by_contra! hle
    have hx0 : x.ofLp 0 = 0 := by nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
    have hx1 : x.ofLp 1 = 0 := by nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
    apply hne
    ext k
    fin_cases k
    · simpa [xBar] using hx0
    · simpa [xBar] using hx1
  have heff : IsEfficient S f xBar :=
    isEfficient_of_isUniqueWeightingGlobalSol (mem_stdSimplexSet_iff.mp hlam_mem).1 huniq_sol
  have hweff : IsWeaklyEfficient S f xBar :=
    isWeaklyEfficient_of_isWeightingGlobalSol hlam_mem huniq_sol.isWeightingGlobalSol
  have hcrit : IsVectorCriticalPoint S f xBar lam := by
    rw [isVectorCriticalPoint_iff_fderiv]
    refine ⟨hxBar_mem, (mem_stdSimplexSet_iff.mp hlam_mem).1, ?_, ?_⟩
    · intro h0
      have hv := congrFun h0 0
      norm_num [lam] at hv
    · rw [Fin.sum_univ_two, hf0_fderiv, hf1_fderiv]
      ext v
      simp [lam]
  have hprop1 := exists_mem_stdSimplexSet_isVectorCriticalPoint_of_isWeaklyEfficient
    hS_open hf_diff.differentiableOn hweff
  exact ⟨S, f, xBar, lam, hS_open, hS_ne_univ, hf_diff.differentiableOn, hlam_mem,
    hjac0_ne, hjac1_ne, huniq_sol, heff, hweff, hcrit, hprop1⟩

end Witness

end Papers.arxiv_2509_01108
