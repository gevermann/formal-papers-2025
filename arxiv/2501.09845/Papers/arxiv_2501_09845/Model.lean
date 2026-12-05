

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Morotti, Davide Evangelista, Andrea
   Sebastiani, Elena Loli Piccolomini, "Adaptive Weighted Total Variation boosted by learning
   techniques in few-view tomographic imaging", arXiv:2501.09845v1,
   https://arxiv.org/abs/2501.09845v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Adaptive Weighted Total Variation Tomographic Reconstruction Model

Mathematical model for spatially adaptive weighted isotropic Total Variation regularization on
finite-dimensional Euclidean spaces (`arXiv:2501.09845v1`, Sections 1--3).

## Main declarations

* `Papers.arxiv_2501_09845.nonnegCone` — non-negative image orthant `X`.
* `Papers.arxiv_2501_09845.gradPair`, `Papers.arxiv_2501_09845.gradLeft`,
  `Papers.arxiv_2501_09845.gradRight`, `Papers.arxiv_2501_09845.gradOp` — discrete
  2D gradient operator `D = [D_h; D_v]`.
* `Papers.arxiv_2501_09845.vecGradMag`, `Papers.arxiv_2501_09845.gradMag`,
  `Papers.arxiv_2501_09845.tvFunctional` — pixelwise isotropic gradient magnitude and `TV`.
* `Papers.arxiv_2501_09845.adaptiveWeightScalar`,
  `Papers.arxiv_2501_09845.adaptiveWeights`,
  `Papers.arxiv_2501_09845.adaptiveWeights_mem_Ioc_and_eq_one_iff` — adaptive weight map
  and scale-term characterization.
* `Papers.arxiv_2501_09845.reconstructorSet`,
  `Papers.arxiv_2501_09845.diagWeightOp`,
  `Papers.arxiv_2501_09845.ker_diagWeightOp_comp_gradOp` — Lipschitz reconstructors `Rec`
  and kernel invariance `ker (W D) = ker D`.
* `Papers.arxiv_2501_09845.weightedTVReg`, `Papers.arxiv_2501_09845.weightedTVObj`,
  `Papers.arxiv_2501_09845.minimizerSet`, `Papers.arxiv_2501_09845.zeroGradIndices`,
  `Papers.arxiv_2501_09845.constGradSubspace`,
  `Papers.arxiv_2501_09845.self_mem_constGradSubspace`,
  `Papers.arxiv_2501_09845.consistentDataSet`,
  `Papers.arxiv_2501_09845.imageLoss`, `Papers.arxiv_2501_09845.gradLoss`.

## Source correspondence

* Section 1 (`1_introduction.tex`): Equation (1.2) (`tvFunctional`), Equation (1.3)
  (`weightedTVReg_one_eq_tvFunctional`).
* Section 2 (`2_model.tex`): Equation (2.2) (`weightedTVReg`), Equation (2.3)
  (`gradMag`), Equation (2.4) (`gradOp`), Equation (2.6) (`adaptiveWeights`),
  Proposition 1 (`adaptiveWeights_mem_Ioc_and_eq_one_iff`),
  Equation (2.7) (`weightedTVObj`, `reconstructorSet`).
* Section 2.2 (`3_our-proposal.tex`): Equation (2.12) (`imageLoss`), Equation (2.13) (`gradLoss`),
  `comp_mem_reconstructorSet`.
* Section 3 (`4_well-posedness.tex`): Lemma 1 (`weight_mul_gradMag_eq_vecGradMag`,
  `ker_diagWeightOp_comp_gradOp`), Lemma 6 (`constGradSubspace`,
  `self_mem_constGradSubspace`), Theorem 4 (`consistentDataSet`).

## Implementation notes

* Proposition 1 assumes `p ∈ (0, 1)`, whereas `0 < p` is unnecessary (`p < 1`
  suffices; generalized here). Similarly `sum_abs_adaptiveWeights_sub_le` holds for all `p ≤ 1`.
* `weightedTVObj` uses fidelity coefficient `1`, matching Equations (1.3), (2.1), (2.7), and all
  subdifferential calculations in Section 3 (`4_well-posedness.tex`), rather than the `1 / 2` factor
  appearing in the informal Chambolle--Pock sketch at Equation (2.9) (`2_model.tex:106`).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2501_09845

/-! ### Feasible orthant -/

section NonnegCone

/-- Non-negative image domain `{x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ x i}`. -/
def nonnegCone (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, 0 ≤ x i}

/-- Definitional characterization of `nonnegCone`. -/
theorem nonnegCone_def (n : ℕ) :
    nonnegCone n = {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ x i} :=
  rfl

/-- Membership in `nonnegCone n` holds iff every coordinate is non-negative. -/
@[simp, grind =]
theorem mem_nonnegCone_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ nonnegCone n ↔ ∀ i, 0 ≤ x i :=
  Iff.rfl

/-- The zero vector belongs to `nonnegCone n`. -/
theorem zero_mem_nonnegCone (n : ℕ) : (0 : EuclideanSpace ℝ (Fin n)) ∈ nonnegCone n :=
  fun _ ↦ le_rfl

/-- `nonnegCone n` is nonempty. -/
theorem nonempty_nonnegCone (n : ℕ) : (nonnegCone n).Nonempty :=
  ⟨0, zero_mem_nonnegCone n⟩

/-- `nonnegCone n` is convex. -/
theorem convex_nonnegCone (n : ℕ) : Convex ℝ (nonnegCone n) := by
  intro x hx y hy a b ha hb _ i
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- `nonnegCone n` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_nonnegCone (n : ℕ) : IsClosed (nonnegCone n) := by
  have h : nonnegCone n = ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x i} := by
    ext x; simp [mem_nonnegCone_iff]
  rw [h]
  refine isClosed_iInter fun i ↦ isClosed_le continuous_const ?_
  exact (EuclideanSpace.proj i).continuous

/-- `nonnegCone n` is closed under non-negative scalar multiplication. -/
theorem smul_mem_nonnegCone {n : ℕ} {c : ℝ} (hc : 0 ≤ c) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegCone n) : c • x ∈ nonnegCone n :=
  fun i ↦ mul_nonneg hc (hx i)

end NonnegCone

/-! ### Paired 2D gradient space and operator -/

section GradOp

/-- Pairs horizontal and vertical components into `EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
def gradPair {n : ℕ} (g_h g_v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  WithLp.toLp 2 (Sum.elim g_h g_v)

/-- Horizontal projection from `EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
def gradLeft {n : ℕ} (g : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ g (Sum.inl i))

/-- Vertical projection from `EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
def gradRight {n : ℕ} (g : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ g (Sum.inr i))

/-- Definitional formula for `gradPair`. -/
theorem gradPair_def {n : ℕ} (g_h g_v : EuclideanSpace ℝ (Fin n)) :
    gradPair g_h g_v = WithLp.toLp 2 (Sum.elim g_h g_v) :=
  rfl

/-- Definitional formula for `gradLeft`. -/
theorem gradLeft_def {n : ℕ} (g : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    gradLeft g = WithLp.toLp 2 (fun i ↦ g (Sum.inl i)) :=
  rfl

/-- Definitional formula for `gradRight`. -/
theorem gradRight_def {n : ℕ} (g : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    gradRight g = WithLp.toLp 2 (fun i ↦ g (Sum.inr i)) :=
  rfl

/-- Left coordinate evaluation of `gradPair`. -/
@[simp, grind =]
theorem gradPair_apply_inl {n : ℕ} (g_h g_v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    gradPair g_h g_v (Sum.inl i) = g_h i :=
  rfl

/-- Right coordinate evaluation of `gradPair`. -/
@[simp, grind =]
theorem gradPair_apply_inr {n : ℕ} (g_h g_v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    gradPair g_h g_v (Sum.inr i) = g_v i :=
  rfl

/-- Coordinate evaluation of `gradLeft`. -/
@[simp, grind =]
theorem gradLeft_apply {n : ℕ} (g : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (i : Fin n) :
    gradLeft g i = g (Sum.inl i) :=
  rfl

/-- Coordinate evaluation of `gradRight`. -/
@[simp, grind =]
theorem gradRight_apply {n : ℕ} (g : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (i : Fin n) :
    gradRight g i = g (Sum.inr i) :=
  rfl

/-- Recovering `g_h` from `gradPair g_h g_v`. -/
@[simp]
theorem gradLeft_gradPair {n : ℕ} (g_h g_v : EuclideanSpace ℝ (Fin n)) :
    gradLeft (gradPair g_h g_v) = g_h := by
  ext i; rfl

/-- Recovering `g_v` from `gradPair g_h g_v`. -/
@[simp]
theorem gradRight_gradPair {n : ℕ} (g_h g_v : EuclideanSpace ℝ (Fin n)) :
    gradRight (gradPair g_h g_v) = g_v := by
  ext i; rfl

/-- Reconstructing `g` from `gradLeft g` and `gradRight g`. -/
@[simp]
theorem gradPair_gradLeft_gradRight {n : ℕ} (g : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    gradPair (gradLeft g) (gradRight g) = g := by
  ext j
  rcases j with i | i <;> rfl

/-- Inner product expansion on `EuclideanSpace ℝ (Fin n ⊕ Fin n)` in coordinate sums. -/
private lemma inner_sum_eq {n : ℕ} (g h : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ⟪g, h⟫ = ∑ i : Fin n, (g (Sum.inl i) * h (Sum.inl i) + g (Sum.inr i) * h (Sum.inr i)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Finset.sum_add_distrib, mul_comm]

/-- Inner product of two `gradPair` vectors decomposes into horizontal and vertical inner
products. -/
theorem inner_gradPair {n : ℕ} (u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin n)) :
    ⟪gradPair u₁ v₁, gradPair u₂ v₂⟫ = ⟪u₁, u₂⟫ + ⟪v₁, v₂⟫ := by
  rw [inner_sum_eq]
  simp only [gradPair_apply_inl, gradPair_apply_inr, Finset.sum_add_distrib,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine congrArg₂ (· + ·) ?_ ?_ <;>
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Stacked 2D discrete gradient linear map `D x = [D_h x; D_v x]`. -/
def gradOp {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n) where
  toFun x := gradPair (D_h x) (D_v x)
  map_add' x y := by
    ext j
    rcases j with i | i <;> simp [gradPair_def]
  map_smul' c x := by
    ext j
    rcases j with i | i <;> simp [gradPair_def]

/-- Definitional formula for `gradOp`. -/
theorem gradOp_def {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    gradOp D_h D_v x = gradPair (D_h x) (D_v x) :=
  rfl

/-- Horizontal slice of `gradOp`. -/
@[simp, grind =]
theorem gradOp_apply_inl {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    gradOp D_h D_v x (Sum.inl i) = D_h x i :=
  rfl

/-- Vertical slice of `gradOp`. -/
@[simp, grind =]
theorem gradOp_apply_inr {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    gradOp D_h D_v x (Sum.inr i) = D_v x i :=
  rfl

/-- Kernel characterization of `gradOp D_h D_v`. -/
theorem mem_ker_gradOp_iff {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ LinearMap.ker (gradOp D_h D_v) ↔ D_h x = 0 ∧ D_v x = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    refine ⟨?_, ?_⟩ <;> ext i
    · simpa using congr_arg (fun z : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦ z (Sum.inl i)) h
    · simpa using congr_arg (fun z : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦ z (Sum.inr i)) h
  · rintro ⟨h1, h2⟩
    ext j
    rcases j with i | i
    · simp [h1]
    · simp [h2]

/-- Adjoint pairing formula for `(gradOp D_h D_v).toContinuousLinearMap`. -/
theorem inner_adjoint_gradOp_left {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪(LinearMap.toContinuousLinearMap (gradOp D_h D_v)).adjoint g, x⟫ =
      ∑ i : Fin n, (g (Sum.inl i) * D_h x i + g (Sum.inr i) * D_v x i) := by
  rw [ContinuousLinearMap.adjoint_inner_left, LinearMap.coe_toContinuousLinearMap',
    inner_sum_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [gradOp_apply_inl, gradOp_apply_inr]

/-- Action of `(gradOp D_h D_v).toContinuousLinearMap.adjoint` on a dual vector `g`. -/
theorem adjoint_gradOp_apply {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    (LinearMap.toContinuousLinearMap (gradOp D_h D_v)).adjoint g =
      (LinearMap.toContinuousLinearMap D_h).adjoint (gradLeft g) +
        (LinearMap.toContinuousLinearMap D_v).adjoint (gradRight g) := by
  apply ext_inner_right ℝ
  intro x
  rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_toContinuousLinearMap', ← gradPair_gradLeft_gradRight g, gradOp_def,
    inner_gradPair, gradLeft_gradPair, gradRight_gradPair]

end GradOp

/-! ### Gradient magnitude and isotropic Total Variation -/

section TV

/-- Pixelwise Euclidean magnitude `i ↦ √(g (inl i) ^ 2 + g (inr i) ^ 2)` on paired gradient
vectors. -/
def vecGradMag {n : ℕ} (g : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ √(g (Sum.inl i) ^ 2 + g (Sum.inr i) ^ 2)

/-- Definitional formula for `vecGradMag`. -/
theorem vecGradMag_def {n : ℕ} (g : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    vecGradMag g = WithLp.toLp 2 fun i ↦ √(g (Sum.inl i) ^ 2 + g (Sum.inr i) ^ 2) :=
  rfl

/-- Coordinate evaluation of `vecGradMag`. -/
@[simp, grind =]
theorem vecGradMag_apply {n : ℕ} (g : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (i : Fin n) :
    vecGradMag g i = √(g (Sum.inl i) ^ 2 + g (Sum.inr i) ^ 2) :=
  rfl

/-- Every coordinate of `vecGradMag g` is non-negative. -/
theorem vecGradMag_nonneg {n : ℕ} (g : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (i : Fin n) :
    0 ≤ vecGradMag g i :=
  Real.sqrt_nonneg _

/-- `vecGradMag` vanishes at `0`. -/
@[simp]
theorem vecGradMag_zero (n : ℕ) : vecGradMag (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) = 0 := by
  ext i; simp [vecGradMag_apply]

/-- Absolute-value homogeneity of `vecGradMag`. -/
theorem vecGradMag_smul {n : ℕ} (c : ℝ) (g : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (i : Fin n) :
    vecGradMag (c • g) i = |c| * vecGradMag g i := by
  simp only [vecGradMag_apply, PiLp.smul_apply, smul_eq_mul, mul_pow, ← mul_add]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma hypot_add_le (a₁ b₁ a₂ b₂ : ℝ) :
    √((a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2) ≤ √(a₁ ^ 2 + b₁ ^ 2) + √(a₂ ^ 2 + b₂ ^ 2) := by
  rw [Real.sqrt_le_left (by positivity)]
  have hcs : a₁ * a₂ + b₁ * b₂ ≤ √(a₁ ^ 2 + b₁ ^ 2) * √(a₂ ^ 2 + b₂ ^ 2) := by
    have hsq : (a₁ * a₂ + b₁ * b₂) ^ 2 ≤ (a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2) := by
      nlinarith [sq_nonneg (a₁ * b₂ - b₁ * a₂)]
    calc
      a₁ * a₂ + b₁ * b₂ ≤ |a₁ * a₂ + b₁ * b₂| := le_abs_self _
      _ ≤ √((a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2)) := Real.abs_le_sqrt hsq
      _ = √(a₁ ^ 2 + b₁ ^ 2) * √(a₂ ^ 2 + b₂ ^ 2) := Real.sqrt_mul (by positivity) _
  calc
    (a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2
        = (a₁ ^ 2 + b₁ ^ 2) + 2 * (a₁ * a₂ + b₁ * b₂) + (a₂ ^ 2 + b₂ ^ 2) := by ring
    _ ≤ (√(a₁ ^ 2 + b₁ ^ 2)) ^ 2 + 2 * (√(a₁ ^ 2 + b₁ ^ 2) * √(a₂ ^ 2 + b₂ ^ 2)) +
        (√(a₂ ^ 2 + b₂ ^ 2)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      linarith
    _ = (√(a₁ ^ 2 + b₁ ^ 2) + √(a₂ ^ 2 + b₂ ^ 2)) ^ 2 := by ring

/-- Subadditivity of `vecGradMag`. -/
theorem vecGradMag_add_le {n : ℕ} (g h : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (i : Fin n) :
    vecGradMag (g + h) i ≤ vecGradMag g i + vecGradMag h i :=
  hypot_add_le _ _ _ _

/-- Reverse triangle inequality for `vecGradMag`. -/
theorem abs_vecGradMag_sub_le {n : ℕ} (g h : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (i : Fin n) :
    |vecGradMag g i - vecGradMag h i| ≤ vecGradMag (g - h) i := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have := vecGradMag_add_le (g - h) h i
    rw [sub_add_cancel] at this
    linarith
  · have h1 := vecGradMag_add_le (h - g) g i
    rw [sub_add_cancel] at h1
    have hneg : vecGradMag (h - g) i = vecGradMag (g - h) i := by
      rw [← neg_sub g h, ← neg_one_smul ℝ (g - h), vecGradMag_smul, abs_neg, abs_one, one_mul]
    linarith

/-- Squared norm of `vecGradMag g` equals squared norm of `g`. -/
theorem norm_vecGradMag_eq {n : ℕ} (g : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ‖vecGradMag g‖ = ‖g‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  simp only [vecGradMag_apply, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)),
    Fintype.sum_sum_type, Finset.sum_add_distrib]

/-- Pointwise gradient magnitude vector `|D x| ∈ ℝⁿ`. -/
def gradMag {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  vecGradMag (gradOp D_h D_v x)

/-- Definitional formula for `gradMag`. -/
theorem gradMag_def {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    gradMag D_h D_v x = vecGradMag (gradOp D_h D_v x) :=
  rfl

/-- Coordinate evaluation `|D x|ᵢ = √((D_h x)ᵢ² + (D_v x)ᵢ²)`. -/
@[simp, grind =]
theorem gradMag_apply {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    gradMag D_h D_v x i = √((D_h x i) ^ 2 + (D_v x i) ^ 2) :=
  rfl

/-- Non-negativity of `gradMag D_h D_v x i`. -/
theorem gradMag_nonneg {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    0 ≤ gradMag D_h D_v x i :=
  Real.sqrt_nonneg _

/-- `gradMag` vanishes at `0`. -/
@[simp]
theorem gradMag_zero {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    gradMag D_h D_v 0 = 0 := by
  ext i; simp [gradMag_apply]

/-- Absolute-value homogeneity of `gradMag`. -/
theorem gradMag_smul {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    gradMag D_h D_v (c • x) i = |c| * gradMag D_h D_v x i := by
  rw [gradMag_def, map_smul, vecGradMag_smul, ← gradMag_def]

/-- Subadditivity of `gradMag`. -/
theorem gradMag_add_le {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    gradMag D_h D_v (x + y) i ≤ gradMag D_h D_v x i + gradMag D_h D_v y i := by
  rw [gradMag_def, map_add]
  exact vecGradMag_add_le _ _ i

/-- Reverse triangle inequality for `gradMag`. -/
theorem abs_gradMag_sub_le {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |gradMag D_h D_v x i - gradMag D_h D_v y i| ≤ gradMag D_h D_v (x - y) i := by
  rw [gradMag_def, gradMag_def, gradMag_def, map_sub]
  exact abs_vecGradMag_sub_le _ _ i

/-- `|D x|ᵢ = 0 ↔ (D_h x)ᵢ = 0 ∧ (D_v x)ᵢ = 0`. -/
theorem gradMag_eq_zero_iff {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    gradMag D_h D_v x i = 0 ↔ D_h x i = 0 ∧ D_v x i = 0 := by
  rw [gradMag_apply, Real.sqrt_eq_zero (by positivity)]
  constructor
  · intro h
    have h1 : D_h x i ^ 2 = 0 := by nlinarith [sq_nonneg (D_h x i), sq_nonneg (D_v x i)]
    have h2 : D_v x i ^ 2 = 0 := by nlinarith [sq_nonneg (D_h x i), sq_nonneg (D_v x i)]
    exact ⟨sq_eq_zero_iff.mp h1, sq_eq_zero_iff.mp h2⟩
  · rintro ⟨h1, h2⟩; simp [h1, h2]

/-- `x ∈ ker D` iff `|D x|ᵢ = 0` for all `i`. -/
theorem mem_ker_gradOp_iff_gradMag_eq_zero {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ LinearMap.ker (gradOp D_h D_v) ↔ ∀ i, gradMag D_h D_v x i = 0 := by
  have hzero : ∀ u : EuclideanSpace ℝ (Fin n), u = 0 ↔ ∀ i, u i = 0 :=
    fun u ↦ ⟨fun h i ↦ by simp [h], fun h ↦ by ext i; exact h i⟩
  rw [mem_ker_gradOp_iff, hzero, hzero, ← forall_and]
  exact forall_congr' fun i ↦ (gradMag_eq_zero_iff D_h D_v).symm

/-- Continuity of `gradMag D_h D_v`. -/
theorem continuous_gradMag {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    Continuous (gradMag D_h D_v) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ D_h x i :=
    (EuclideanSpace.proj i).continuous.comp D_h.continuous_of_finiteDimensional
  have h2 : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ D_v x i :=
    (EuclideanSpace.proj i).continuous.comp D_v.continuous_of_finiteDimensional
  fun_prop

/-- Isotropic Total Variation `TV x = ∑ i, |D x|ᵢ`. -/
def tvFunctional {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, gradMag D_h D_v x i

/-- Definitional formula for `tvFunctional`. -/
theorem tvFunctional_def {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    tvFunctional D_h D_v x = ∑ i : Fin n, gradMag D_h D_v x i :=
  rfl

/-- Non-negativity of `tvFunctional`. -/
theorem tvFunctional_nonneg {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ tvFunctional D_h D_v x :=
  Finset.sum_nonneg fun i _ ↦ gradMag_nonneg D_h D_v x i

/-- `tvFunctional` vanishes at `0`. -/
@[simp]
theorem tvFunctional_zero {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    tvFunctional D_h D_v 0 = 0 := by
  simp [tvFunctional_def]

/-- Absolute-value homogeneity of `tvFunctional`. -/
theorem tvFunctional_smul {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    tvFunctional D_h D_v (c • x) = |c| * tvFunctional D_h D_v x := by
  simp only [tvFunctional_def, gradMag_smul, Finset.mul_sum]

/-- Subadditivity of `tvFunctional`. -/
theorem tvFunctional_add_le {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    tvFunctional D_h D_v (x + y) ≤ tvFunctional D_h D_v x + tvFunctional D_h D_v y := by
  simpa only [tvFunctional_def, Finset.sum_add_distrib] using
    Finset.sum_le_sum fun i _ ↦ gradMag_add_le D_h D_v x y i

/-- Reverse triangle inequality for `tvFunctional`. -/
theorem abs_tvFunctional_sub_le {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    |tvFunctional D_h D_v x - tvFunctional D_h D_v y| ≤ tvFunctional D_h D_v (x - y) := by
  rw [tvFunctional_def, tvFunctional_def, tvFunctional_def, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum fun i _ ↦ abs_gradMag_sub_le D_h D_v x y i

/-- Global convexity of `tvFunctional`. -/
theorem convexOn_tvFunctional {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ univ (tvFunctional D_h D_v) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  calc
    tvFunctional D_h D_v (a • x + b • y)
        ≤ tvFunctional D_h D_v (a • x) + tvFunctional D_h D_v (b • y) :=
      tvFunctional_add_le D_h D_v _ _
    _ = a • tvFunctional D_h D_v x + b • tvFunctional D_h D_v y := by
      simp only [tvFunctional_smul, abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul]

/-- Continuity of `tvFunctional`. -/
theorem continuous_tvFunctional {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    Continuous (tvFunctional D_h D_v) := by
  unfold tvFunctional
  refine continuous_finsetSum _ fun i _ ↦ ?_
  exact (EuclideanSpace.proj i).continuous.comp (continuous_gradMag D_h D_v)

/-- `tvFunctional D_h D_v x = 0` iff `x ∈ ker D`. -/
theorem tvFunctional_eq_zero_iff {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} :
    tvFunctional D_h D_v x = 0 ↔ x ∈ LinearMap.ker (gradOp D_h D_v) := by
  rw [tvFunctional_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ gradMag_nonneg D_h D_v x i),
    mem_ker_gradOp_iff_gradMag_eq_zero]
  simp

end TV

/-! ### Adaptive weight vector and scale-term properties -/

section AdaptiveWeights

/-- Scalar adaptive weight function `u ↦ (η / √(η ^ 2 + u ^ 2)) ^ (1 - p)`. -/
def adaptiveWeightScalar (η p u : ℝ) : ℝ :=
  (η / √(η ^ 2 + u ^ 2)) ^ (1 - p)

/-- Definitional formula for `adaptiveWeightScalar`. -/
theorem adaptiveWeightScalar_def (η p u : ℝ) :
    adaptiveWeightScalar η p u = (η / √(η ^ 2 + u ^ 2)) ^ (1 - p) :=
  rfl

/-- Strict positivity of `adaptiveWeightScalar η p u` whenever `0 < η`. -/
theorem adaptiveWeightScalar_pos {η : ℝ} (hη : 0 < η) (p u : ℝ) :
    0 < adaptiveWeightScalar η p u := by
  rw [adaptiveWeightScalar_def]
  have hden : 0 < √(η ^ 2 + u ^ 2) :=
    Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (sq_pos_of_pos hη) (sq_nonneg u))
  exact Real.rpow_pos_of_pos (div_pos hη hden) _

/-- Non-negativity of `adaptiveWeightScalar η p u` whenever `0 < η`. -/
theorem adaptiveWeightScalar_nonneg {η : ℝ} (hη : 0 < η) (p u : ℝ) :
    0 ≤ adaptiveWeightScalar η p u :=
  (adaptiveWeightScalar_pos hη p u).le

/-- Range characterization of `adaptiveWeightScalar`: `(0, 1]` and `= 1 ↔ u = 0` for `0 < η` and
`p < 1`. -/
theorem adaptiveWeightScalar_mem_Ioc_and_eq_one_iff {η p u : ℝ} (hη : 0 < η) (hp : p < 1) :
    adaptiveWeightScalar η p u ∈ Set.Ioc 0 1 ∧ (adaptiveWeightScalar η p u = 1 ↔ u = 0) := by
  have hden : 0 < √(η ^ 2 + u ^ 2) :=
    Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (sq_pos_of_pos hη) (sq_nonneg u))
  have hη_le : η ≤ √(η ^ 2 + u ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg u])
  have hfrac_pos : 0 < η / √(η ^ 2 + u ^ 2) := div_pos hη hden
  have hfrac_le : η / √(η ^ 2 + u ^ 2) ≤ 1 := (div_le_one hden).2 hη_le
  have hexp : 0 < 1 - p := sub_pos.2 hp
  have hle1 : adaptiveWeightScalar η p u ≤ 1 := by
    rw [adaptiveWeightScalar_def]
    exact Real.rpow_le_one hfrac_pos.le hfrac_le hexp.le
  refine ⟨⟨adaptiveWeightScalar_pos hη p u, hle1⟩, ?_⟩
  rw [adaptiveWeightScalar_def]
  constructor
  · intro h
    by_contra hu
    have hlt_sq : η ^ 2 < η ^ 2 + u ^ 2 := by nlinarith [sq_pos_of_ne_zero hu]
    have hη_lt : η < √(η ^ 2 + u ^ 2) := (Real.lt_sqrt hη.le).2 hlt_sq
    have hfrac_lt : η / √(η ^ 2 + u ^ 2) < 1 := (div_lt_one hden).2 hη_lt
    exact (Real.rpow_lt_one hfrac_pos.le hfrac_lt hexp).ne h
  · intro hu
    rw [hu, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hη.le, div_self hη.ne', Real.one_rpow]

/-- Continuity of `u ↦ adaptiveWeightScalar η p u` whenever `0 < η`. -/
theorem continuous_adaptiveWeightScalar {η : ℝ} (hη : 0 < η) (p : ℝ) :
    Continuous (adaptiveWeightScalar η p) := by
  unfold adaptiveWeightScalar
  refine (Continuous.div continuous_const ?_ ?_).rpow continuous_const ?_
  · fun_prop
  · intro u
    exact (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (sq_pos_of_pos hη) (sq_nonneg u))).ne'
  · intro u
    left
    have hden : 0 < √(η ^ 2 + u ^ 2) :=
      Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (sq_pos_of_pos hη) (sq_nonneg u))
    exact (div_pos hη hden).ne'

/-- Global Lipschitz bound `(1 - p) / η` for `adaptiveWeightScalar η p` when `0 < η` and
`p ≤ 1`. -/
theorem lipschitzWith_adaptiveWeightScalar {η p : ℝ} (hη : 0 < η) (hp : p ≤ 1) :
    LipschitzWith ⟨(1 - p) / η, div_nonneg (sub_nonneg.2 hp) hη.le⟩
      (adaptiveWeightScalar η p) := by
  have hderiv : ∀ u : ℝ, HasDerivAt (adaptiveWeightScalar η p)
      (-((1 - p) / η) * (u / √(η ^ 2 + u ^ 2)) *
        (η / √(η ^ 2 + u ^ 2)) ^ (2 - p)) u := by
    intro u
    have hsum_pos : 0 < η ^ 2 + u ^ 2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos hη) (sq_nonneg u)
    have hden_pos : 0 < √(η ^ 2 + u ^ 2) := Real.sqrt_pos.2 hsum_pos
    have h1 : HasDerivAt (fun t : ℝ ↦ η ^ 2 + t ^ 2) (2 * u) u :=
      ((hasDerivAt_const u (η ^ 2)).add (hasDerivAt_pow 2 u)).congr_deriv (by simp)
    have h2 : HasDerivAt (fun t : ℝ ↦ (η ^ 2 + t ^ 2) ^ (-(1 - p) / 2))
        ((2 * u) * (-(1 - p) / 2) * (η ^ 2 + u ^ 2) ^ ((-(1 - p) / 2) - 1)) u :=
      HasDerivAt.rpow_const h1 (.inl hsum_pos.ne')
    have hfun : adaptiveWeightScalar η p =
        fun t : ℝ ↦ η ^ (1 - p) * (η ^ 2 + t ^ 2) ^ (-(1 - p) / 2) := by
      ext t
      have ht_pos : 0 < η ^ 2 + t ^ 2 :=
        add_pos_of_pos_of_nonneg (sq_pos_of_pos hη) (sq_nonneg t)
      rw [adaptiveWeightScalar_def, Real.div_rpow hη.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul ht_pos.le, div_eq_mul_inv, ← Real.rpow_neg ht_pos.le]
      congr 1; congr 1; ring
    rw [hfun]
    refine (h2.const_mul (η ^ (1 - p))).congr_deriv ?_
    have hsq2 : (η ^ 2 + u ^ 2) ^ ((-(1 - p) / 2) - 1) =
        (η ^ 2 + u ^ 2) ^ (-((1 - p) / 2)) * (η ^ 2 + u ^ 2)⁻¹ := by
      rw [← Real.rpow_neg_one (η ^ 2 + u ^ 2), ← Real.rpow_add hsum_pos]
      congr 1; ring
    have hrpow_η : (η / √(η ^ 2 + u ^ 2)) ^ (2 - p) =
        (η * η ^ (1 - p)) * (η ^ 2 + u ^ 2) ^ (-((1 - p) / 2)) *
          (η ^ 2 + u ^ 2) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.div_rpow hη.le hden_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hsum_pos.le,
        div_eq_mul_inv, ← Real.rpow_neg hsum_pos.le, mul_assoc (η * η ^ (1 - p)),
        ← Real.rpow_add hsum_pos, ← Real.rpow_one_add' hη.le (by linarith)]
      congr 2
      · ring
      · ring
    have hsqrt_inv : (η ^ 2 + u ^ 2) ^ (-(1 / 2 : ℝ)) / √(η ^ 2 + u ^ 2) =
        (η ^ 2 + u ^ 2)⁻¹ := by
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hsum_pos.le, ← Real.rpow_add hsum_pos,
        ← Real.rpow_neg_one (η ^ 2 + u ^ 2)]
      congr 1; norm_num
    rw [hrpow_η, hsq2]
    have hcancel : (η * η ^ (1 - p)) / η = η ^ (1 - p) := by field_simp [hη.ne']
    calc
      η ^ (1 - p) * ((2 * u) * (-(1 - p) / 2) *
          ((η ^ 2 + u ^ 2) ^ (-((1 - p) / 2)) * (η ^ 2 + u ^ 2)⁻¹))
          = -(1 - p) * u * η ^ (1 - p) * (η ^ 2 + u ^ 2) ^ (-((1 - p) / 2)) *
              (η ^ 2 + u ^ 2)⁻¹ := by ring
      _ = -(1 - p) * u * ((η * η ^ (1 - p)) / η) * (η ^ 2 + u ^ 2) ^ (-((1 - p) / 2)) *
            ((η ^ 2 + u ^ 2) ^ (-(1 / 2 : ℝ)) / √(η ^ 2 + u ^ 2)) := by
        rw [hcancel, hsqrt_inv]
      _ = -((1 - p) / η) * (u / √(η ^ 2 + u ^ 2)) *
            ((η * η ^ (1 - p)) * (η ^ 2 + u ^ 2) ^ (-((1 - p) / 2)) *
              (η ^ 2 + u ^ 2) ^ (-(1 / 2 : ℝ))) := by ring
  refine lipschitzWith_of_nnNorm_deriv_le (fun u ↦ (hderiv u).differentiableAt) fun u ↦ ?_
  refine NNReal.coe_le_coe.mp ?_
  rw [(hderiv u).deriv, coe_nnNorm, Real.norm_eq_abs]
  change |-((1 - p) / η) * (u / √(η ^ 2 + u ^ 2)) * (η / √(η ^ 2 + u ^ 2)) ^ (2 - p)| ≤
    (1 - p) / η
  have hsum_pos : 0 < η ^ 2 + u ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hη) (sq_nonneg u)
  have hden_pos : 0 < √(η ^ 2 + u ^ 2) := Real.sqrt_pos.2 hsum_pos
  have hu_le : |u / √(η ^ 2 + u ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos]
    exact Real.abs_le_sqrt (by linarith [sq_nonneg η])
  have hr_pos : 0 < η / √(η ^ 2 + u ^ 2) := div_pos hη hden_pos
  have hr_le : η / √(η ^ 2 + u ^ 2) ≤ 1 :=
    (div_le_one hden_pos).2 (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg u]))
  have hpow_le : (η / √(η ^ 2 + u ^ 2)) ^ (2 - p) ≤ 1 :=
    Real.rpow_le_one hr_pos.le hr_le (by linarith)
  have hpow_nonneg : 0 ≤ (η / √(η ^ 2 + u ^ 2)) ^ (2 - p) := Real.rpow_nonneg hr_pos.le _
  have hc_nonneg : 0 ≤ (1 - p) / η := div_nonneg (sub_nonneg.2 hp) hη.le
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hc_nonneg, abs_of_nonneg hpow_nonneg]
  calc
    (1 - p) / η * |u / √(η ^ 2 + u ^ 2)| * (η / √(η ^ 2 + u ^ 2)) ^ (2 - p)
        ≤ (1 - p) / η * 1 * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hu_le hc_nonneg) hpow_le hpow_nonneg
        (mul_nonneg hc_nonneg zero_le_one)
    _ = (1 - p) / η := by ring

/-- Spatially adaptive weights vector `w(x̃)ᵢ = (η / √(η ^ 2 + |D x̃|ᵢ ^ 2)) ^ (1 - p)`. -/
def adaptiveWeights {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (η p : ℝ) (xTil : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ adaptiveWeightScalar η p (gradMag D_h D_v xTil i)

/-- Definitional formula for `adaptiveWeights`. -/
theorem adaptiveWeights_def {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (η p : ℝ) (xTil : EuclideanSpace ℝ (Fin n)) :
    adaptiveWeights D_h D_v η p xTil =
      WithLp.toLp 2 fun i ↦ adaptiveWeightScalar η p (gradMag D_h D_v xTil i) :=
  rfl

/-- Coordinate evaluation of `adaptiveWeights`. -/
@[simp, grind =]
theorem adaptiveWeights_apply {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (η p : ℝ) (xTil : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    adaptiveWeights D_h D_v η p xTil i =
      adaptiveWeightScalar η p (gradMag D_h D_v xTil i) :=
  rfl

/-- Non-negativity of `adaptiveWeights` whenever `0 < η`. -/
theorem adaptiveWeights_nonneg {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {η : ℝ} (hη : 0 < η) (p : ℝ) (xTil : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    0 ≤ adaptiveWeights D_h D_v η p xTil i :=
  adaptiveWeightScalar_nonneg hη p _

/-- Strict positivity of `adaptiveWeights` when `0 < η`. -/
theorem adaptiveWeights_pos {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {η : ℝ} (hη : 0 < η) (p : ℝ) (xTil : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    0 < adaptiveWeights D_h D_v η p xTil i :=
  adaptiveWeightScalar_pos hη p _

/-- Scale-term property of adaptive weights for `0 < η` and `p < 1`: every weight lies in
`(0, 1]` and equals `1` if and only if `gradMag D_h D_v xTil i = 0`. -/
theorem adaptiveWeights_mem_Ioc_and_eq_one_iff {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {η p : ℝ} (hη : 0 < η) (hp : p < 1) (xTil : EuclideanSpace ℝ (Fin n)) :
    (∀ i, adaptiveWeights D_h D_v η p xTil i ∈ Set.Ioc 0 1) ∧
      (∀ i, adaptiveWeights D_h D_v η p xTil i = 1 ↔ gradMag D_h D_v xTil i = 0) :=
  ⟨fun i ↦ (adaptiveWeightScalar_mem_Ioc_and_eq_one_iff
      (u := gradMag D_h D_v xTil i) hη hp).1,
   fun i ↦ (adaptiveWeightScalar_mem_Ioc_and_eq_one_iff
      (u := gradMag D_h D_v xTil i) hη hp).2⟩

/-- Continuity of `x̃ ↦ adaptiveWeights D_h D_v η p x̃` when `0 < η`. -/
theorem continuous_adaptiveWeights {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {η : ℝ} (hη : 0 < η) (p : ℝ) :
    Continuous (adaptiveWeights D_h D_v η p) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  exact (continuous_adaptiveWeightScalar hη p).comp
    ((EuclideanSpace.proj i).continuous.comp (continuous_gradMag D_h D_v))

/-- `ℓ₁` Lipschitz bound of `adaptiveWeights` with respect to gradient magnitudes (`p ≤ 1`). -/
theorem sum_abs_adaptiveWeights_sub_le_gradMag {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {η p : ℝ} (hη : 0 < η) (hp : p ≤ 1) (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, |adaptiveWeights D_h D_v η p x₁ i - adaptiveWeights D_h D_v η p x₂ i| ≤
      ((1 - p) / η) * ∑ i : Fin n, |gradMag D_h D_v x₁ i - gradMag D_h D_v x₂ i| := by
  have hlip := lipschitzWith_adaptiveWeightScalar hη hp
  calc
    ∑ i : Fin n, |adaptiveWeights D_h D_v η p x₁ i - adaptiveWeights D_h D_v η p x₂ i|
        ≤ ∑ i : Fin n, ((1 - p) / η) * |gradMag D_h D_v x₁ i - gradMag D_h D_v x₂ i| := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h := hlip.dist_le_mul (gradMag D_h D_v x₁ i) (gradMag D_h D_v x₂ i)
      rw [Real.dist_eq, Real.dist_eq] at h
      change |adaptiveWeightScalar η p (gradMag D_h D_v x₁ i) -
          adaptiveWeightScalar η p (gradMag D_h D_v x₂ i)| ≤
        ((1 - p) / η) * |gradMag D_h D_v x₁ i - gradMag D_h D_v x₂ i| at h
      simpa only [adaptiveWeights_apply] using h
    _ = ((1 - p) / η) * ∑ i : Fin n, |gradMag D_h D_v x₁ i - gradMag D_h D_v x₂ i| := by
      rw [Finset.mul_sum]

/-- `ℓ₁` Lipschitz bound of `adaptiveWeights` with respect to image difference (`p ≤ 1`). -/
theorem sum_abs_adaptiveWeights_sub_le {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {η p : ℝ} (hη : 0 < η) (hp : p ≤ 1) (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, |adaptiveWeights D_h D_v η p x₁ i - adaptiveWeights D_h D_v η p x₂ i| ≤
      ((1 - p) / η) * tvFunctional D_h D_v (x₁ - x₂) := by
  refine (sum_abs_adaptiveWeights_sub_le_gradMag D_h D_v hη hp x₁ x₂).trans ?_
  gcongr
  exact Finset.sum_le_sum fun i _ ↦ abs_gradMag_sub_le D_h D_v x₁ x₂ i

end AdaptiveWeights

/-! ### Reconstructors, diagonal weight operator, regularizer, and objective -/

section Objective

/-- Set `Rec_{m, n}` of globally Lipschitz-continuous reconstructor maps `ℝᵐ → ℝⁿ`. -/
def reconstructorSet (m n : ℕ) :
    Set (EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) :=
  {Ψ | ∃ C : ℝ≥0, LipschitzWith C Ψ}

/-- Definitional formula for `reconstructorSet`. -/
theorem reconstructorSet_def (m n : ℕ) :
    reconstructorSet m n =
      {Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) | ∃ C : ℝ≥0, LipschitzWith C Ψ} :=
  rfl

/-- Membership in `reconstructorSet m n`. -/
@[simp, grind =]
theorem mem_reconstructorSet_iff {m n : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} :
    Ψ ∈ reconstructorSet m n ↔ ∃ C : ℝ≥0, LipschitzWith C Ψ :=
  Iff.rfl

/-- Every reconstructor in `reconstructorSet m n` is continuous. -/
theorem continuous_of_mem_reconstructorSet {m n : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} (hΨ : Ψ ∈ reconstructorSet m n) :
    Continuous Ψ := by
  rcases hΨ with ⟨C, hC⟩
  exact hC.continuous

/-- Composition of two Lipschitz reconstructors (e.g. neural network post-processing of a coarse
reconstructor) remains in `reconstructorSet`. -/
theorem comp_mem_reconstructorSet {m k n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)}
    {g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    (hf : f ∈ reconstructorSet m k) (hg : g ∈ reconstructorSet k n) :
    g ∘ f ∈ reconstructorSet m n := by
  rcases hf with ⟨Cf, hCf⟩
  rcases hg with ⟨Cg, hCg⟩
  exact ⟨Cg * Cf, hCg.comp hCf⟩

/-- Diagonal block weight operator acting by `wᵢ` on both horizontal and vertical gradient
slices. -/
def diagWeightOp {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n) where
  toFun g := WithLp.toLp 2 (Sum.elim (fun i ↦ w i * g (Sum.inl i)) (fun i ↦ w i * g (Sum.inr i)))
  map_add' g₁ g₂ := by
    ext j; rcases j with i | i <;> simp [mul_add]
  map_smul' c g := by
    ext j; rcases j with i | i <;> simp [mul_left_comm]

/-- Definitional formula for `diagWeightOp`. -/
theorem diagWeightOp_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    diagWeightOp w g =
      WithLp.toLp 2 (Sum.elim (fun i ↦ w i * g (Sum.inl i)) (fun i ↦ w i * g (Sum.inr i))) :=
  rfl

/-- Left coordinate evaluation of `diagWeightOp`. -/
@[simp, grind =]
theorem diagWeightOp_apply_inl {n : ℕ} (w : EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (i : Fin n) :
    diagWeightOp w g (Sum.inl i) = w i * g (Sum.inl i) :=
  rfl

/-- Right coordinate evaluation of `diagWeightOp`. -/
@[simp, grind =]
theorem diagWeightOp_apply_inr {n : ℕ} (w : EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (i : Fin n) :
    diagWeightOp w g (Sum.inr i) = w i * g (Sum.inr i) :=
  rfl

/-- `diagWeightOp w` is self-adjoint on `EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
theorem adjoint_diagWeightOp {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    (LinearMap.toContinuousLinearMap (diagWeightOp w)).adjoint =
      LinearMap.toContinuousLinearMap (diagWeightOp w) := by
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_right ℝ
  intro h
  rw [ContinuousLinearMap.adjoint_inner_left, LinearMap.coe_toContinuousLinearMap',
    inner_sum_eq, inner_sum_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [diagWeightOp_apply_inl, diagWeightOp_apply_inr]
  ring

/-- Pointwise norm identity `wᵢ |D x|ᵢ = |W (D x)|ᵢ` for non-negative weights `w`. -/
theorem weight_mul_gradMag_eq_vecGradMag {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {w : EuclideanSpace ℝ (Fin n)} (hw : ∀ i, 0 ≤ w i)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    w i * gradMag D_h D_v x i = vecGradMag (diagWeightOp w (gradOp D_h D_v x)) i := by
  rw [vecGradMag_apply, gradMag_apply, diagWeightOp_apply_inl, diagWeightOp_apply_inr,
    gradOp_apply_inl, gradOp_apply_inr]
  have hsq : (w i * D_h x i) ^ 2 + (w i * D_v x i) ^ 2 =
      (w i) ^ 2 * (D_h x i ^ 2 + D_v x i ^ 2) := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg (w i)), Real.sqrt_sq (hw i)]

/-- Kernel equality `ker ((diagWeightOp (adaptiveWeights D_h D_v η p (Ψ y))) ∘ₗ gradOp D_h D_v)`
`= ker (gradOp D_h D_v)` whenever `0 < η`. -/
theorem ker_diagWeightOp_comp_gradOp {m n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {η : ℝ} (hη : 0 < η) (p : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    LinearMap.ker ((diagWeightOp (adaptiveWeights D_h D_v η p (Ψ y))).comp (gradOp D_h D_v)) =
      LinearMap.ker (gradOp D_h D_v) := by
  ext x
  have hzero : ∀ g : EuclideanSpace ℝ (Fin n ⊕ Fin n), g = 0 ↔ ∀ j, g j = 0 :=
    fun g ↦ ⟨fun h j ↦ by simp [h], fun h ↦ by ext j; exact h j⟩
  rw [LinearMap.mem_ker, LinearMap.comp_apply, mem_ker_gradOp_iff_gradMag_eq_zero, hzero]
  constructor
  · intro h i
    have hw := (adaptiveWeights_pos D_h D_v hη p (Ψ y) i).ne'
    have h1 := h (Sum.inl i)
    have h2 := h (Sum.inr i)
    simp only [diagWeightOp_apply_inl, diagWeightOp_apply_inr, gradOp_apply_inl,
      gradOp_apply_inr, mul_eq_zero, hw, false_or] at h1 h2
    exact (gradMag_eq_zero_iff D_h D_v).2 ⟨h1, h2⟩
  · intro h j
    rcases j with i | i
    · have h12 := (gradMag_eq_zero_iff D_h D_v).1 (h i)
      simp [diagWeightOp_apply_inl, h12.1]
    · have h12 := (gradMag_eq_zero_iff D_h D_v).1 (h i)
      simp [diagWeightOp_apply_inr, h12.2]

/-- Adaptive weighted TV regularizer `R_{Ψ,δ}(x) = ∑ i, w(Ψ y)ᵢ * |D x|ᵢ`. -/
def weightedTVReg {m n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (η p : ℝ) (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, adaptiveWeights D_h D_v η p (Ψ y) i * gradMag D_h D_v x i

/-- Definitional formula for `weightedTVReg`. -/
theorem weightedTVReg_def {m n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (η p : ℝ) (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    weightedTVReg D_h D_v η p Ψ y x =
      ∑ i : Fin n, adaptiveWeights D_h D_v η p (Ψ y) i * gradMag D_h D_v x i :=
  rfl

/-- At `p = 1`, `weightedTVReg` reduces to isotropic `tvFunctional` (global TV) when `0 < η`. -/
theorem weightedTVReg_one_eq_tvFunctional {m n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {η : ℝ} (hη : 0 < η) (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    weightedTVReg D_h D_v η 1 Ψ y x = tvFunctional D_h D_v x := by
  rw [weightedTVReg_def, tvFunctional_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hden : 0 < √(η ^ 2 + gradMag D_h D_v (Ψ y) i ^ 2) :=
    Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (sq_pos_of_pos hη) (sq_nonneg _))
  have hbase : 0 < η / √(η ^ 2 + gradMag D_h D_v (Ψ y) i ^ 2) := div_pos hη hden
  have hw : adaptiveWeights D_h D_v η 1 (Ψ y) i = 1 := by
    rw [adaptiveWeights_apply, adaptiveWeightScalar_def, sub_self, ← add_neg_cancel (1 : ℝ),
      Real.rpow_add hbase, Real.rpow_one, Real.rpow_neg_one, mul_inv_cancel₀ hbase.ne']
  rw [hw, one_mul]

/-- Non-negativity of `weightedTVReg` whenever `0 < η`. -/
theorem weightedTVReg_nonneg {m n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {η : ℝ} (hη : 0 < η) (p : ℝ) (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ weightedTVReg D_h D_v η p Ψ y x :=
  Finset.sum_nonneg fun i _ ↦
    mul_nonneg (adaptiveWeights_nonneg D_h D_v hη p (Ψ y) i) (gradMag_nonneg D_h D_v x i)

/-- `weightedTVReg` vanishes at `0`. -/
@[simp]
theorem weightedTVReg_zero {m n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (η p : ℝ) (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    weightedTVReg D_h D_v η p Ψ y 0 = 0 := by
  simp [weightedTVReg_def]

/-- `weightedTVReg` expressed via `vecGradMag (diagWeightOp w (gradOp D_h D_v x))` whenever
`0 < η`. -/
theorem weightedTVReg_eq_sum_vecGradMag {m n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {η : ℝ} (hη : 0 < η) (p : ℝ) (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    weightedTVReg D_h D_v η p Ψ y x =
      ∑ i : Fin n, vecGradMag (diagWeightOp (adaptiveWeights D_h D_v η p (Ψ y))
        (gradOp D_h D_v x)) i :=
  Finset.sum_congr rfl fun i _ ↦
    weight_mul_gradMag_eq_vecGradMag D_h D_v (adaptiveWeights_nonneg D_h D_v hη p (Ψ y)) x i

/-- Absolute-value homogeneity of `weightedTVReg`. -/
theorem weightedTVReg_smul {m n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (η p : ℝ) (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    weightedTVReg D_h D_v η p Ψ y (c • x) = |c| * weightedTVReg D_h D_v η p Ψ y x := by
  simp only [weightedTVReg_def, gradMag_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Subadditivity of `weightedTVReg` whenever `0 < η`. -/
theorem weightedTVReg_add_le {m n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {η : ℝ} (hη : 0 < η) (p : ℝ) (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    weightedTVReg D_h D_v η p Ψ y (x₁ + x₂) ≤
      weightedTVReg D_h D_v η p Ψ y x₁ + weightedTVReg D_h D_v η p Ψ y x₂ := by
  rw [weightedTVReg_def, weightedTVReg_def, weightedTVReg_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc
    adaptiveWeights D_h D_v η p (Ψ y) i * gradMag D_h D_v (x₁ + x₂) i
        ≤ adaptiveWeights D_h D_v η p (Ψ y) i *
            (gradMag D_h D_v x₁ i + gradMag D_h D_v x₂ i) :=
      mul_le_mul_of_nonneg_left (gradMag_add_le D_h D_v x₁ x₂ i)
        (adaptiveWeights_nonneg D_h D_v hη p (Ψ y) i)
    _ = adaptiveWeights D_h D_v η p (Ψ y) i * gradMag D_h D_v x₁ i +
          adaptiveWeights D_h D_v η p (Ψ y) i * gradMag D_h D_v x₂ i := by ring

/-- Global convexity of `x ↦ weightedTVReg ... Ψ y x` whenever `0 < η`. -/
theorem convexOn_weightedTVReg {m n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {η : ℝ} (hη : 0 < η) (p : ℝ) (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    ConvexOn ℝ univ (weightedTVReg D_h D_v η p Ψ y) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb _ ↦ ?_⟩
  calc
    weightedTVReg D_h D_v η p Ψ y (a • x₁ + b • x₂)
        ≤ weightedTVReg D_h D_v η p Ψ y (a • x₁) +
            weightedTVReg D_h D_v η p Ψ y (b • x₂) :=
      weightedTVReg_add_le D_h D_v hη p Ψ y _ _
    _ = a • weightedTVReg D_h D_v η p Ψ y x₁ +
          b • weightedTVReg D_h D_v η p Ψ y x₂ := by
      simp only [weightedTVReg_smul, abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul]

/-- Continuity of `x ↦ weightedTVReg ... Ψ y x`. -/
theorem continuous_weightedTVReg {m n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (η p : ℝ) (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    Continuous (weightedTVReg D_h D_v η p Ψ y) := by
  unfold weightedTVReg
  refine continuous_finsetSum _ fun i _ ↦ continuous_const.mul ?_
  exact (EuclideanSpace.proj i).continuous.comp (continuous_gradMag D_h D_v)

/-- `weightedTVReg ... Ψ y x = 0` iff `x ∈ ker D` (for `0 < η`). -/
theorem weightedTVReg_eq_zero_iff {m n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {η : ℝ} (hη : 0 < η) (p : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) {x : EuclideanSpace ℝ (Fin n)} :
    weightedTVReg D_h D_v η p Ψ y x = 0 ↔ x ∈ LinearMap.ker (gradOp D_h D_v) := by
  rw [weightedTVReg_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
    mul_nonneg (adaptiveWeights_nonneg D_h D_v hη p (Ψ y) i) (gradMag_nonneg D_h D_v x i)),
    mem_ker_gradOp_iff_gradMag_eq_zero]
  simp only [Finset.mem_univ, forall_true_left]
  refine forall_congr' fun i ↦ ?_
  rw [mul_eq_zero]
  exact or_iff_right (adaptiveWeights_pos D_h D_v hη p (Ψ y) i).ne'

/-- Objective functional `J_{Ψ,δ}(x) = ‖K x - y‖² + λ * R_{Ψ,δ}(x)`. -/
def weightedTVObj {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (η p lam : ℝ) (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖K x - y‖ ^ 2 + lam * weightedTVReg D_h D_v η p Ψ y x

/-- Definitional formula for `weightedTVObj`. -/
theorem weightedTVObj_def {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (η p lam : ℝ) (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    weightedTVObj K D_h D_v η p lam Ψ y x =
      ‖K x - y‖ ^ 2 + lam * weightedTVReg D_h D_v η p Ψ y x :=
  rfl

/-- Non-negativity of `weightedTVObj` when `0 < η` and `0 ≤ lam`. -/
theorem weightedTVObj_nonneg {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {η : ℝ} (hη : 0 < η) (p : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ weightedTVObj K D_h D_v η p lam Ψ y x :=
  add_nonneg (sq_nonneg _) (mul_nonneg hlam (weightedTVReg_nonneg D_h D_v hη p Ψ y x))

/-- Global convexity of `x ↦ weightedTVObj ... y x` when `0 < η` and `0 ≤ lam`. -/
theorem convexOn_weightedTVObj {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {η : ℝ} (hη : 0 < η) (p : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    ConvexOn ℝ univ (weightedTVObj K D_h D_v η p lam Ψ y) := by
  have hsq : ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖K x - y‖ ^ 2) := by
    refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
    have hmap : K (a • x₁ + b • x₂) - y = a • (K x₁ - y) + b • (K x₂ - y) := by
      calc
        K (a • x₁ + b • x₂) - y = a • K x₁ + b • K x₂ - (a + b) • y := by
          rw [map_add, map_smul, map_smul, hab, one_smul]
        _ = a • (K x₁ - y) + b • (K x₂ - y) := by
          simp only [add_smul, smul_sub]; abel
    dsimp only
    rw [hmap]
    have hnorm : ‖a • (K x₁ - y) + b • (K x₂ - y)‖ ≤ a * ‖K x₁ - y‖ + b * ‖K x₂ - y‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq_mono :
        ‖a • (K x₁ - y) + b • (K x₂ - y)‖ ^ 2 ≤ (a * ‖K x₁ - y‖ + b * ‖K x₂ - y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hconv_sq : (a * ‖K x₁ - y‖ + b * ‖K x₂ - y‖) ^ 2 ≤
        a * ‖K x₁ - y‖ ^ 2 + b * ‖K x₂ - y‖ ^ 2 := by
      have hsub : (a * ‖K x₁ - y‖ + b * ‖K x₂ - y‖) ^ 2 =
          a * ‖K x₁ - y‖ ^ 2 + b * ‖K x₂ - y‖ ^ 2 - a * b * (‖K x₁ - y‖ - ‖K x₂ - y‖) ^ 2 := by
        calc
          (a * ‖K x₁ - y‖ + b * ‖K x₂ - y‖) ^ 2
              = a ^ 2 * ‖K x₁ - y‖ ^ 2 + 2 * a * b * ‖K x₁ - y‖ * ‖K x₂ - y‖ +
                  b ^ 2 * ‖K x₂ - y‖ ^ 2 := by ring
          _ = (a + b) * a * ‖K x₁ - y‖ ^ 2 + (a + b) * b * ‖K x₂ - y‖ ^ 2 -
                a * b * (‖K x₁ - y‖ - ‖K x₂ - y‖) ^ 2 := by
            ring
          _ = a * ‖K x₁ - y‖ ^ 2 + b * ‖K x₂ - y‖ ^ 2 -
                a * b * (‖K x₁ - y‖ - ‖K x₂ - y‖) ^ 2 := by
            rw [hab]; ring
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖K x₁ - y‖ - ‖K x₂ - y‖))]
    exact hsq_mono.trans hconv_sq
  exact hsq.add ((convexOn_weightedTVReg D_h D_v hη p Ψ y).smul hlam)

/-- Continuity of `x ↦ weightedTVObj ... y x`. -/
theorem continuous_weightedTVObj {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (η p lam : ℝ) (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    Continuous (weightedTVObj K D_h D_v η p lam Ψ y) := by
  unfold weightedTVObj
  have hK : Continuous K := K.continuous_of_finiteDimensional
  exact ((hK.sub continuous_const).norm.pow 2).add
    (continuous_const.mul (continuous_weightedTVReg D_h D_v η p Ψ y))

/-- Strong midpoint defect bound for `weightedTVObj` when `0 < η` and `0 ≤ lam`. -/
theorem weightedTVObj_midpoint_le {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {η : ℝ} (hη : 0 < η) (p : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    weightedTVObj K D_h D_v η p lam Ψ y ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) ≤
      (1 / 2 : ℝ) * (weightedTVObj K D_h D_v η p lam Ψ y x₁ +
        weightedTVObj K D_h D_v η p lam Ψ y x₂) - (1 / 8 : ℝ) * ‖K x₁ - K x₂‖ ^ 2 := by
  have hconvR : weightedTVReg D_h D_v η p Ψ y ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) ≤
      (1 / 2 : ℝ) • weightedTVReg D_h D_v η p Ψ y x₁ +
        (1 / 2 : ℝ) • weightedTVReg D_h D_v η p Ψ y x₂ :=
    (convexOn_weightedTVReg D_h D_v hη p Ψ y).2
      (mem_univ x₁) (mem_univ x₂) (by norm_num) (by norm_num) (by norm_num)
  have hmid : K ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) - y =
      (1 / 2 : ℝ) • ((K x₁ - y) + (K x₂ - y)) := by
    rw [map_add, map_smul, map_smul]; ext i; simp; ring
  have hpar : ‖K ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) - y‖ ^ 2 =
      (1 / 2 : ℝ) * (‖K x₁ - y‖ ^ 2 + ‖K x₂ - y‖ ^ 2) - (1 / 4 : ℝ) * ‖K x₁ - K x₂‖ ^ 2 := by
    rw [hmid, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hp := parallelogram_law_with_norm ℝ (K x₁ - y) (K x₂ - y)
    have hdiff : (K x₁ - y) - (K x₂ - y) = K x₁ - K x₂ := sub_sub_sub_cancel_right (K x₁) (K x₂) y
    rw [hdiff] at hp
    linarith
  have hlamR : lam * weightedTVReg D_h D_v η p Ψ y ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) ≤
      (1 / 2 : ℝ) * (lam * weightedTVReg D_h D_v η p Ψ y x₁ +
        lam * weightedTVReg D_h D_v η p Ψ y x₂) := by
    have := mul_le_mul_of_nonneg_left hconvR hlam
    simpa [smul_eq_mul] using this.trans_eq (by ring)
  rw [weightedTVObj_def, weightedTVObj_def, weightedTVObj_def, hpar]
  linarith [sq_nonneg ‖K x₁ - K x₂‖]

end Objective

/-! ### Minimizer sets, gradient-zero subspaces, data sets, and network losses -/

section MinimizerAndAuxiliary

/-- Set `M` of constrained minimizers of `weightedTVObj` over `nonnegCone n`. -/
def minimizerSet {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (η p lam : ℝ) (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ nonnegCone n | IsMinOn (weightedTVObj K D_h D_v η p lam Ψ y) (nonnegCone n) x}

/-- Definitional formula for `minimizerSet`. -/
theorem minimizerSet_def {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (η p lam : ℝ) (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    minimizerSet K D_h D_v η p lam Ψ y =
      {x ∈ nonnegCone n | IsMinOn (weightedTVObj K D_h D_v η p lam Ψ y) (nonnegCone n) x} :=
  rfl

/-- Membership characterization for `minimizerSet`. -/
@[simp, grind =]
theorem mem_minimizerSet_iff {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (η p lam : ℝ) (Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ minimizerSet K D_h D_v η p lam Ψ y ↔
      x ∈ nonnegCone n ∧ IsMinOn (weightedTVObj K D_h D_v η p lam Ψ y) (nonnegCone n) x :=
  Iff.rfl

/-- Index set `Ī(x) = {i | |D x|ᵢ = 0}` where discrete gradient vanishes. -/
def zeroGradIndices {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Set (Fin n) :=
  {i | gradMag D_h D_v x i = 0}

/-- Definitional formula for `zeroGradIndices`. -/
theorem zeroGradIndices_def {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    zeroGradIndices D_h D_v x = {i | gradMag D_h D_v x i = 0} :=
  rfl

/-- Membership characterization for `zeroGradIndices`. -/
@[simp, grind =]
theorem mem_zeroGradIndices_iff {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) {i : Fin n} :
    i ∈ zeroGradIndices D_h D_v x ↔ gradMag D_h D_v x i = 0 :=
  Iff.rfl

/-- Linear subspace `{v | ∀ i ∈ zeroGradIndices D_h D_v x, gradMag D_h D_v v i = 0}` of
variations whose discrete gradient vanishes on flat pixels of `x`. -/
def constGradSubspace {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := {v | ∀ i ∈ zeroGradIndices D_h D_v x, gradMag D_h D_v v i = 0}
  zero_mem' i _ := by simp [gradMag_zero]
  add_mem' {u v} hu hv i hi :=
    le_antisymm ((gradMag_add_le D_h D_v u v i).trans_eq (by rw [hu i hi, hv i hi, add_zero]))
      (gradMag_nonneg D_h D_v _ i)
  smul_mem' c {u} hu i hi := by rw [gradMag_smul, hu i hi, mul_zero]

/-- Membership characterization for `constGradSubspace`. -/
@[simp, grind =]
theorem mem_constGradSubspace_iff {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x v : EuclideanSpace ℝ (Fin n)) :
    v ∈ constGradSubspace D_h D_v x ↔
      ∀ i ∈ zeroGradIndices D_h D_v x, gradMag D_h D_v v i = 0 :=
  Iff.rfl

/-- Membership `x ∈ constGradSubspace D_h D_v x`. -/
theorem self_mem_constGradSubspace {n : ℕ}
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ constGradSubspace D_h D_v x :=
  fun _ hi ↦ hi

/-- Noise-consistent measurement set `Y^δ = {y | inf_{x ∈ X} ‖K x - y‖ ≤ δ}`. -/
def consistentDataSet {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (δ : ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {y | sInf ((fun x ↦ ‖K x - y‖) '' nonnegCone n) ≤ δ}

/-- Definitional formula for `consistentDataSet`. -/
theorem consistentDataSet_def {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (δ : ℝ) :
    consistentDataSet K δ =
      {y : EuclideanSpace ℝ (Fin m) | sInf ((fun x ↦ ‖K x - y‖) '' nonnegCone n) ≤ δ} :=
  rfl

/-- Membership characterization for `consistentDataSet`. -/
@[simp, grind =]
theorem mem_consistentDataSet_iff {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (δ : ℝ) {y : EuclideanSpace ℝ (Fin m)} :
    y ∈ consistentDataSet K δ ↔ sInf ((fun x ↦ ‖K x - y‖) '' nonnegCone n) ≤ δ :=
  Iff.rfl

/-- Any `y` within distance `δ` of `K x` (`x ∈ X`) lies in `consistentDataSet K δ`. -/
theorem mem_consistentDataSet_of_exists {m n : ℕ}
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    {δ : ℝ} {y : EuclideanSpace ℝ (Fin m)} (h : ∃ x ∈ nonnegCone n, ‖K x - y‖ ≤ δ) :
    y ∈ consistentDataSet K δ := by
  rcases h with ⟨x, hx, hxy⟩
  have hbdd : BddBelow ((fun z ↦ ‖K z - y‖) '' nonnegCone n) :=
    ⟨0, by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg _⟩
  exact (csInf_le hbdd ⟨x, hx, rfl⟩).trans hxy

/-- Supervised image mean-squared-error loss `∑ j : Fin N, ‖xGT j - xPred j‖ ^ 2`. -/
def imageLoss {n : ℕ} (N : ℕ) (xGT xPred : Fin N → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j : Fin N, ‖xGT j - xPred j‖ ^ 2

/-- Definitional formula for `imageLoss`. -/
theorem imageLoss_def {n : ℕ} (N : ℕ) (xGT xPred : Fin N → EuclideanSpace ℝ (Fin n)) :
    imageLoss N xGT xPred = ∑ j : Fin N, ‖xGT j - xPred j‖ ^ 2 :=
  rfl

/-- Non-negativity of `imageLoss`. -/
theorem imageLoss_nonneg {n : ℕ} (N : ℕ) (xGT xPred : Fin N → EuclideanSpace ℝ (Fin n)) :
    0 ≤ imageLoss N xGT xPred :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `imageLoss` vanishes iff every predicted image equals the ground truth. -/
theorem imageLoss_eq_zero_iff {n : ℕ} (N : ℕ) (xGT xPred : Fin N → EuclideanSpace ℝ (Fin n)) :
    imageLoss N xGT xPred = 0 ↔ ∀ j, xPred j = xGT j := by
  rw [imageLoss_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro h j
    have hj := h j (Finset.mem_univ j)
    rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hj
    exact hj.symm
  · intro h j _
    simp [h j]

/-- Supervised gradient-magnitude mean-squared-error loss
`∑ j : Fin N, ‖gradMag D_h D_v (xGT j) - gradMag D_h D_v (xPred j)‖ ^ 2`. -/
def gradLoss {n : ℕ} (N : ℕ)
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (xGT xPred : Fin N → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j : Fin N, ‖gradMag D_h D_v (xGT j) - gradMag D_h D_v (xPred j)‖ ^ 2

/-- Definitional formula for `gradLoss`. -/
theorem gradLoss_def {n : ℕ} (N : ℕ)
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (xGT xPred : Fin N → EuclideanSpace ℝ (Fin n)) :
    gradLoss N D_h D_v xGT xPred =
      ∑ j : Fin N, ‖gradMag D_h D_v (xGT j) - gradMag D_h D_v (xPred j)‖ ^ 2 :=
  rfl

/-- Non-negativity of `gradLoss`. -/
theorem gradLoss_nonneg {n : ℕ} (N : ℕ)
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (xGT xPred : Fin N → EuclideanSpace ℝ (Fin n)) :
    0 ≤ gradLoss N D_h D_v xGT xPred :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `gradLoss` vanishes iff every predicted image matches ground-truth gradient magnitude. -/
theorem gradLoss_eq_zero_iff {n : ℕ} (N : ℕ)
    (D_h D_v : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (xGT xPred : Fin N → EuclideanSpace ℝ (Fin n)) :
    gradLoss N D_h D_v xGT xPred = 0 ↔
      ∀ j, gradMag D_h D_v (xPred j) = gradMag D_h D_v (xGT j) := by
  rw [gradLoss_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro h j
    have hj := h j (Finset.mem_univ j)
    rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hj
    exact hj.symm
  · intro h j _
    simp [h j]

end MinimizerAndAuxiliary

end Papers.arxiv_2501_09845
