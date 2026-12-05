/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Liu, Juan J. Manfredi, Xiaodan Zhou,
   "Superposition Property in Disjoint Variables for the Infinity Laplace Equation",
   arXiv:2508.17106, https://arxiv.org/abs/2508.17106. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearParabolicRegularity.FullyNonlinear.Pucci
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2508_17106.CommonVariables
public import Papers.arxiv_2508_17106.Defs
public import Papers.arxiv_2508_17106.Operators

import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Convex and Subadditive Operators in Section 3.2 (Examples (a) and (b))

Formalization of the non-convexity counterexamples for `-\Delta_\infty` and Examples (a)--(b)
(`2509010Revision.tex`, lines 604--621, 639) of Qing Liu, Juan J. Manfredi, and Xiaodan Zhou,
*Superposition Property in Disjoint Variables for the Infinity Laplace Equation*
(`arXiv:2508.17106v2`). Example (c) (the 1D inverse curvature operator, lines 622--638) lives in
`Papers/arxiv_2508_17106/InverseCurvature.lean`.

## Main declarations

* Non-subadditivity / non-convexity of `-\Delta_\infty` (`lines 604--608`):
  `inftyLaplaceOp_linear_in_hessian`, `inftyLaplaceOp_not_subadditive`,
  `inftyLaplaceOp_not_superadditive`, `inftyLaplaceOp_not_midpointConvex`,
  `inftyLaplaceOp_not_midpointConcave`, `not_convexOn_inftyLaplaceOp`,
  `not_concaveOn_inftyLaplaceOp`.
* Example (a) (Hamilton--Jacobi operator, `lines 613--617`, `639`):
  `hjOp`, `isEllipticOp_hjOp`, `continuousOn_hjOp`, `convexOn_hjOp`, `hjOp_midpoint_le`,
  `hjOp_add_le`, `isViscositySubsolutionOn_midpoint_hjOp`, `isViscositySubsolutionOn_add_hjOp`.
* Example (b) (Pucci extremal operator, `lines 618--621`, `639`):
  `pucciOp`, `exists_mem_pucciAdmissibleSet_pucciOp_eq`, `pucciOp_eq_neg_sInf`,
  `isEllipticOp_pucciOp`, `continuous_pucciOp`, `pucciOp_add_le`, `pucciOp_smul_of_nonneg`,
  `convexOn_pucciOp`, `pucciOp_midpoint_le`, `isViscositySubsolutionOn_midpoint_pucciOp`,
  `isViscositySubsolutionOn_add_pucciOp`.
* Joint non-vacuity witnesses:
  `hjOp_midpoint_and_add_witness`, `pucciOp_midpoint_and_add_witness`.

## Source correspondence

* `2509010Revision.tex`:
  - Non-convexity / non-subadditivity of `-\Delta_\infty` (lines 604--608).
  - Examples (a)--(b) (lines 611--621, 639), including the Pucci `sInf` formula at line 620.
  - Example (c) (lines 622--638) is formalized in `InverseCurvature.lean`, and its printed Hessian
    diagonal swap at lines 628--631 is disproved in `Errata.lean`.

## Formalization Notes

See `Papers/arxiv_2508_17106/Errata.lean` for the Example (c) Hessian display diagonal swap at
lines 628--631 of `2509010Revision.tex`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_17106

open Filter InnerProductSpace Matrix Metric Set Topology
open scoped Gradient MatrixOrder RealInnerProductSpace

/-! ### Section 1: Non-Subadditivity and Non-Convexity of `-\Delta_\infty` (Lines 604--608) -/

section InftyLaplacianCounterexamples

private lemma inftyLaplaceOp_single_id {n : ℕ} (hn : 0 < n) (a b : ℝ) :
    inftyLaplaceOp (0 : EuclideanSpace ℝ (Fin n) → ℝ) 0
      (a • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ))
      (b • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) = -(b * a ^ 2) := by
  have he : ⟪EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ),
      EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)⟫_ℝ = 1 := by
    rw [EuclideanSpace.inner_single_left]; simp
  simp only [inftyLaplaceOp_apply, Pi.zero_apply, sub_zero, smul_apply,
    ContinuousLinearMap.id_apply, real_inner_smul_left, real_inner_smul_right, he]
  ring

private lemma isSymm_smul_id {n : ℕ} (b : ℝ) :
    (b • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).IsSymmetric := fun v w ↦ by
  simp only [ContinuousLinearMap.toLinearMap_smul, LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.id_apply, real_inner_smul_left,
    real_inner_smul_right]

/-- For any fixed gradient `ξ`, `inftyLaplaceOp 0 x ξ` is linear in the Hessian argument `X`. -/
theorem inftyLaplaceOp_linear_in_hessian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x ξ : E) (a b : ℝ) (X Y : E →L[ℝ] E) :
    inftyLaplaceOp (0 : E → ℝ) x ξ (a • X + b • Y) =
      a * inftyLaplaceOp (0 : E → ℝ) x ξ X + b * inftyLaplaceOp (0 : E → ℝ) x ξ Y := by
  simp only [inftyLaplaceOp_apply, Pi.zero_apply, sub_zero, add_apply, smul_apply, inner_add_left,
    real_inner_smul_left]
  ring

private lemma smul_id_add {n : ℕ} (a b : ℝ) :
    a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) +
      b • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) =
      (a + b) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by ext v; simp [add_smul]

private lemma smul_smul_id {n : ℕ} (c a : ℝ) :
    c • (a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) =
      (c * a) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by ext v; simp [smul_smul]

/-- For `n ≥ 1`, `inftyLaplaceOp 0` fails subadditivity on symmetric operators. -/
theorem inftyLaplaceOp_not_subadditive {n : ℕ} (hn : 0 < n) :
    ¬ ∀ (ξ η : EuclideanSpace ℝ (Fin n))
      (X Y : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      X.IsSymmetric → Y.IsSymmetric →
      inftyLaplaceOp (0 : EuclideanSpace ℝ (Fin n) → ℝ) 0 (ξ + η) (X + Y) ≤
        inftyLaplaceOp (0 : EuclideanSpace ℝ (Fin n) → ℝ) 0 ξ X +
          inftyLaplaceOp (0 : EuclideanSpace ℝ (Fin n) → ℝ) 0 η Y := fun h ↦ by
  let e₀ := EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)
  let idE := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  have h1 := h ((1 : ℝ) • e₀) ((1 : ℝ) • e₀) ((-1 : ℝ) • idE) ((-1 : ℝ) • idE)
    (isSymm_smul_id (-1)) (isSymm_smul_id (-1))
  rw [← add_smul, show (1 : ℝ) + 1 = 2 by norm_num] at h1
  dsimp only [e₀, idE] at h1
  rw [smul_id_add (-1) (-1), show (-1 : ℝ) + -1 = -2 by norm_num,
    inftyLaplaceOp_single_id hn 2 (-2), inftyLaplaceOp_single_id hn 1 (-1)] at h1; linarith

/-- For `n ≥ 1`, `inftyLaplaceOp 0` fails superadditivity on symmetric operators. -/
theorem inftyLaplaceOp_not_superadditive {n : ℕ} (hn : 0 < n) :
    ¬ ∀ (ξ η : EuclideanSpace ℝ (Fin n))
      (X Y : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      X.IsSymmetric → Y.IsSymmetric →
      inftyLaplaceOp (0 : EuclideanSpace ℝ (Fin n) → ℝ) 0 ξ X +
          inftyLaplaceOp (0 : EuclideanSpace ℝ (Fin n) → ℝ) 0 η Y ≤
        inftyLaplaceOp (0 : EuclideanSpace ℝ (Fin n) → ℝ) 0 (ξ + η) (X + Y) := fun h ↦ by
  let e₀ := EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)
  let idE := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  have h1 := h ((1 : ℝ) • e₀) ((1 : ℝ) • e₀) ((1 : ℝ) • idE) ((1 : ℝ) • idE)
    (isSymm_smul_id 1) (isSymm_smul_id 1)
  rw [← add_smul, show (1 : ℝ) + 1 = 2 by norm_num] at h1
  dsimp only [e₀, idE] at h1
  rw [smul_id_add 1 1, show (1 : ℝ) + 1 = 2 by norm_num,
    inftyLaplaceOp_single_id hn 1 1, inftyLaplaceOp_single_id hn 2 2] at h1; linarith

/-- For `n ≥ 1`, `inftyLaplaceOp 0` fails midpoint convexity on symmetric operators. -/
theorem inftyLaplaceOp_not_midpointConvex {n : ℕ} (hn : 0 < n) :
    ¬ ∀ (ξ η : EuclideanSpace ℝ (Fin n))
      (X Y : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      X.IsSymmetric → Y.IsSymmetric →
      inftyLaplaceOp (0 : EuclideanSpace ℝ (Fin n) → ℝ) 0
          ((1 / 2 : ℝ) • (ξ + η)) ((1 / 2 : ℝ) • (X + Y)) ≤
        (1 / 2 : ℝ) * inftyLaplaceOp (0 : EuclideanSpace ℝ (Fin n) → ℝ) 0 ξ X +
          (1 / 2 : ℝ) * inftyLaplaceOp (0 : EuclideanSpace ℝ (Fin n) → ℝ) 0 η Y := fun h ↦ by
  let e₀ := EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)
  let idE := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  have h1 := h ((1 : ℝ) • e₀) ((-1 : ℝ) • e₀) ((1 : ℝ) • idE) ((1 : ℝ) • idE)
    (isSymm_smul_id 1) (isSymm_smul_id 1)
  rw [← add_smul, smul_smul, show (1 / 2 : ℝ) * ((1 : ℝ) + -1) = 0 by norm_num] at h1
  dsimp only [e₀, idE] at h1
  rw [smul_id_add 1 1, smul_smul_id, show (1 / 2 : ℝ) * ((1 : ℝ) + 1) = 1 by norm_num,
    inftyLaplaceOp_single_id hn 0 1, inftyLaplaceOp_single_id hn 1 1,
    inftyLaplaceOp_single_id hn (-1) 1] at h1; linarith

/-- For `n ≥ 1`, `inftyLaplaceOp 0` fails midpoint concavity on symmetric operators. -/
theorem inftyLaplaceOp_not_midpointConcave {n : ℕ} (hn : 0 < n) :
    ¬ ∀ (ξ η : EuclideanSpace ℝ (Fin n))
      (X Y : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      X.IsSymmetric → Y.IsSymmetric →
      (1 / 2 : ℝ) * inftyLaplaceOp (0 : EuclideanSpace ℝ (Fin n) → ℝ) 0 ξ X +
          (1 / 2 : ℝ) * inftyLaplaceOp (0 : EuclideanSpace ℝ (Fin n) → ℝ) 0 η Y ≤
        inftyLaplaceOp (0 : EuclideanSpace ℝ (Fin n) → ℝ) 0
          ((1 / 2 : ℝ) • (ξ + η)) ((1 / 2 : ℝ) • (X + Y)) := fun h ↦ by
  let e₀ := EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)
  let idE := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  have h1 := h ((1 : ℝ) • e₀) ((-1 : ℝ) • e₀) ((-1 : ℝ) • idE) ((-1 : ℝ) • idE)
    (isSymm_smul_id (-1)) (isSymm_smul_id (-1))
  rw [← add_smul, smul_smul, show (1 / 2 : ℝ) * ((1 : ℝ) + -1) = 0 by norm_num] at h1
  dsimp only [e₀, idE] at h1
  rw [smul_id_add (-1) (-1), smul_smul_id, show (1 / 2 : ℝ) * ((-1 : ℝ) + -1) = -1 by norm_num,
    inftyLaplaceOp_single_id hn 0 (-1), inftyLaplaceOp_single_id hn 1 (-1),
    inftyLaplaceOp_single_id hn (-1) (-1)] at h1; linarith

/-- For `n ≥ 1`, `inftyLaplaceOp 0` is not convex on `ℝⁿ × (ℝⁿ →L[ℝ] ℝⁿ)`. -/
theorem not_convexOn_inftyLaplaceOp {n : ℕ} (hn : 0 < n) :
    ¬ ConvexOn ℝ Set.univ (fun q : EuclideanSpace ℝ (Fin n) ×
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ↦
      inftyLaplaceOp (0 : EuclideanSpace ℝ (Fin n) → ℝ) 0 q.1 q.2) := fun hc ↦
  inftyLaplaceOp_not_midpointConvex hn fun ξ η X Y _ _ ↦ by
    simpa [smul_add, smul_eq_mul] using hc.2 (mem_univ (ξ, X)) (mem_univ (η, Y))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)

/-- For `n ≥ 1`, `inftyLaplaceOp 0` is not concave on `ℝⁿ × (ℝⁿ →L[ℝ] ℝⁿ)`. -/
theorem not_concaveOn_inftyLaplaceOp {n : ℕ} (hn : 0 < n) :
    ¬ ConcaveOn ℝ Set.univ (fun q : EuclideanSpace ℝ (Fin n) ×
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ↦
      inftyLaplaceOp (0 : EuclideanSpace ℝ (Fin n) → ℝ) 0 q.1 q.2) := fun hc ↦
  inftyLaplaceOp_not_midpointConcave hn fun ξ η X Y _ _ ↦ by
    simpa [smul_add, smul_eq_mul] using hc.2 (mem_univ (ξ, X)) (mem_univ (η, Y))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)

end InftyLaplacianCounterexamples

/-! ### Section 2: Examples (a) and (b) — Hamilton–Jacobi and Pucci Operators -/

section ExamplesAB

/-- **Example (a)**: viscous or inviscid Hamilton–Jacobi operator `L(ξ, X) = -a \tr X + H(ξ)`. -/
def hjOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (a : ℝ) (H : E → ℝ) (ξ : E) (X : E →L[ℝ] E) : ℝ :=
  -a * TauCeti.traceCLM ℝ E X + H ξ

/-- Definitional unfolding of `hjOp`. -/
theorem hjOp_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (a : ℝ) (H : E → ℝ) (ξ : E) (X : E →L[ℝ] E) :
    hjOp a H ξ X = -a * TauCeti.traceCLM ℝ E X + H ξ := by rw [hjOp]

@[simp, grind =]
theorem hjOp_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (a : ℝ) (H : E → ℝ) (ξ : E) (X : E →L[ℝ] E) :
    hjOp a H ξ X = -a * TauCeti.traceCLM ℝ E X + H ξ := by rw [hjOp_def]

/-- `hjOp a H` is globally degenerate elliptic whenever `0 ≤ a`. -/
theorem isEllipticOp_hjOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {a : ℝ} (ha : 0 ≤ a) (H : E → ℝ) :
    IsEllipticOp (fun (_ : E) ↦ hjOp a H) := by
  rw [isEllipticOp_iff]; intro _ ξ X Y _ _ hYX; simp only [hjOp_apply]
  have htr : TauCeti.traceCLM ℝ E Y ≤ TauCeti.traceCLM ℝ E X := by
    set b := stdOrthonormalBasis ℝ E
    simp only [TauCeti.traceCLM_apply, LinearMap.trace_eq_sum_inner _ b,
      ContinuousLinearMap.coe_coe]
    exact Finset.sum_le_sum fun i _ ↦ by
      linarith [hYX (b i), real_inner_comm (Y (b i)) (b i), real_inner_comm (X (b i)) (b i)]
  nlinarith

/-- Continuity of `hjOp a H` when `H` is continuous. -/
theorem continuousOn_hjOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (a : ℝ) {H : E → ℝ} (hH : Continuous H) :
    ContinuousOn (fun q : E × (E →L[ℝ] E) ↦ hjOp a H q.1 q.2)
      (Set.univ ×ˢ {X : E →L[ℝ] E | X.IsSymmetric}) :=
  ((continuous_const.mul ((TauCeti.traceCLM ℝ E).continuous.comp continuous_snd)).add
    (hH.comp continuous_fst)).continuousOn

/-- Convexity of `hjOp a H` when `H` is convex on `E`. -/
theorem convexOn_hjOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (a : ℝ) {H : E → ℝ} (hH : ConvexOn ℝ Set.univ H) :
    ConvexOn ℝ Set.univ (fun q : E × (E →L[ℝ] E) ↦ hjOp a H q.1 q.2) :=
  ⟨convex_univ, fun q₁ _ q₂ _ c₁ c₂ hc₁ hc₂ hsum ↦ by
    simp only [hjOp_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, map_add,
      map_smul, smul_eq_mul]
    have hHq := hH.2 (mem_univ q₁.1) (mem_univ q₂.1) hc₁ hc₂ hsum
    simp only [smul_eq_mul] at hHq; nlinarith⟩

/-- Midpoint convexity of `hjOp a H` when `H` is convex on `E`. -/
theorem hjOp_midpoint_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (a : ℝ) {H : E → ℝ} (hH : ConvexOn ℝ Set.univ H)
    (ξ η : E) (X Y : E →L[ℝ] E) :
    hjOp a H ((1 / 2 : ℝ) • (ξ + η)) ((1 / 2 : ℝ) • (X + Y)) ≤
      (1 / 2 : ℝ) * hjOp a H ξ X + (1 / 2 : ℝ) * hjOp a H η Y := by
  simpa [smul_add] using (convexOn_hjOp a hH).2 (mem_univ (ξ, X)) (mem_univ (η, Y))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)

/-- Subadditivity of `hjOp a H` when `H` is subadditive. -/
theorem hjOp_add_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (a : ℝ) {H : E → ℝ}
    (hH_sub : ∀ ξ η : E, H (ξ + η) ≤ H ξ + H η) (ξ η : E) (X Y : E →L[ℝ] E) :
    hjOp a H (ξ + η) (X + Y) ≤ hjOp a H ξ X + hjOp a H η Y := by
  simp only [hjOp_apply, map_add]; linarith [hH_sub ξ η]

/-- Viscosity midpoint subsolution closure for the Hamilton–Jacobi operator `hjOp a H`. -/
theorem isViscositySubsolutionOn_midpoint_hjOp {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {a : ℝ} (ha : 0 ≤ a) {H : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_conv : ConvexOn ℝ Set.univ H)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsViscositySubsolutionOn Ω (fun _ ↦ hjOp a H) u)
    (hv : IsViscositySubsolutionOn Ω (fun _ ↦ hjOp a H) v) :
    IsViscositySubsolutionOn Ω (fun _ ↦ hjOp a H) (fun x ↦ (u x + v x) / 2) :=
  isViscositySubsolutionOn_midpoint_of_convex hΩ
    (continuousOn_hjOp a (continuousOn_univ.mp (hH_conv.continuousOn isOpen_univ)))
    (isEllipticOp_hjOp ha H) (fun ξ η X Y _ _ ↦ hjOp_midpoint_le a hH_conv ξ η X Y) hu hv

/-- Viscosity sum closure for a subadditive Hamilton–Jacobi operator `hjOp a H`. -/
theorem isViscositySubsolutionOn_add_hjOp {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {a : ℝ} (ha : 0 ≤ a) {H : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_cont : Continuous H) (hH_sub : ∀ ξ η, H (ξ + η) ≤ H ξ + H η)
    {f g u v : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω)
    (hu : IsViscositySubsolutionOn Ω (fun x ξ X ↦ hjOp a H ξ X - f x) u)
    (hv : IsViscositySubsolutionOn Ω (fun x ξ X ↦ hjOp a H ξ X - g x) v) :
    IsViscositySubsolutionOn Ω (fun x ξ X ↦ hjOp a H ξ X - (f x + g x)) (fun x ↦ u x + v x) :=
  isViscositySubsolutionOn_add_of_subadditive hΩ (continuousOn_hjOp a hH_cont)
    (isEllipticOp_hjOp ha H) (fun ξ η X Y _ _ ↦ hjOp_add_le a hH_sub ξ η X Y) hf hg hu hv

/-- **Example (b)**: Pucci extremal operator
`pucciOp lam Lam X = -min { tr(AX) : λI ≤ A ≤ ΛI } = -pucciMin lam Lam X`. -/
def pucciOp {n : ℕ} (lam Lam : ℝ)
    (X : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) : ℝ :=
  -TauCeti.PDE.pucciMin lam Lam ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm X)

/-- Definitional unfolding of `pucciOp`. -/
theorem pucciOp_def {n : ℕ} (lam Lam : ℝ)
    (X : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    pucciOp lam Lam X =
      -TauCeti.PDE.pucciMin lam Lam ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm X) := by rw [pucciOp]

@[simp, grind =]
theorem pucciOp_apply {n : ℕ} (lam Lam : ℝ)
    (X : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    pucciOp lam Lam X =
      -TauCeti.PDE.pucciMin lam Lam ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm X) := by
  rw [pucciOp_def]

private lemma isSymm_toEuclideanCLM_symm {n : ℕ}
    {X : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} (hX : X.IsSymmetric) :
    ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm X).IsSymm := by
  rw [← Matrix.isHermitian_iff_isSymm, ← Matrix.isSymmetric_toEuclideanLin_iff]
  intro v w
  have hM := (Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply X
  simpa only [← Matrix.toEuclideanCLM_apply, hM, ContinuousLinearMap.coe_coe] using hX v w

/-- `pucciOp lam Lam` is globally degenerate elliptic for `0 ≤ lam ≤ Lam`. -/
theorem isEllipticOp_pucciOp {n : ℕ} {lam Lam : ℝ} (hlam0 : 0 ≤ lam) (hlam : lam ≤ Lam) :
    IsEllipticOp (fun (_ _ : EuclideanSpace ℝ (Fin n)) X ↦ pucciOp lam Lam X) := by
  rw [isEllipticOp_iff]; intro _ _ X Y hX hY hYX
  simp only [pucciOp_apply, neg_le_neg_iff]
  have hMs := isSymm_toEuclideanCLM_symm hX
  have hNs := isSymm_toEuclideanCLM_symm hY
  refine TauCeti.PDE.pucciMin_mono_of_le hlam0 hlam ?_
  rw [TauCeti.PDE.coefficientSymmetricPart_eq_self_of_isSymm hNs,
    TauCeti.PDE.coefficientSymmetricPart_eq_self_of_isSymm hMs, Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (hMs.sub hNs)) fun v ↦ ?_
  have hdot : ∀ Z : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      v ⬝ᵥ ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm Z *ᵥ v) =
        ⟪Z (WithLp.toLp 2 v), WithLp.toLp 2 v⟫_ℝ := fun Z ↦ by
    simpa [(Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply Z, real_inner_comm] using
      (Matrix.inner_toEuclideanCLM ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm Z)
        (WithLp.toLp 2 v) (WithLp.toLp 2 v)).symm
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hdot X, hdot Y]
  linarith [hYX (WithLp.toLp 2 v)]

/-- Continuity of `pucciOp lam Lam` for `lam ≤ Lam`. -/
theorem continuous_pucciOp {n : ℕ} {lam Lam : ℝ} (hlam : lam ≤ Lam) :
    Continuous (pucciOp lam Lam :
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) → ℝ) := by
  let C : ℝ := max |lam| |Lam|
  have hC : 0 ≤ C := (abs_nonneg lam).trans (le_max_left _ _)
  have hA_bound : ∀ A ∈ TauCeti.PDE.pucciAdmissibleSet (Fin n) lam Lam,
      ∀ i j : Fin n, |A i j| ≤ 2 * C := fun A hA i j ↦ by
    obtain ⟨hAs, hAq⟩ := TauCeti.PDE.mem_pucciAdmissibleSet_iff_toQuadraticForm'.mp hA
    have hq_abs : ∀ ξ : EuclideanSpace ℝ (Fin n), |A.toQuadraticForm' ξ| ≤ C * ‖ξ‖ ^ 2 :=
      fun ξ ↦ abs_le.mpr ⟨by nlinarith [hAq ξ, le_max_left |lam| |Lam|, neg_abs_le lam],
        by nlinarith [hAq ξ, le_max_right |lam| |Lam|, le_abs_self Lam]⟩
    let ei := EuclideanSpace.single i (1 : ℝ); let ej := EuclideanSpace.single j (1 : ℝ)
    have hpol : 4 * A i j = A.toQuadraticForm' (ei + ej) - A.toQuadraticForm' (ei - ej) := by
      rw [Matrix.toQuadraticForm'_apply, Matrix.toQuadraticForm'_apply]
      have hpol' : ∀ x y : Fin n → ℝ,
          (x + y) ⬝ᵥ A *ᵥ (x + y) - (x - y) ⬝ᵥ A *ᵥ (x - y) =
            2 * (x ⬝ᵥ A *ᵥ y + y ⬝ᵥ A *ᵥ x) := fun x y ↦ by
        simp only [Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, dotProduct_sub,
          add_dotProduct, sub_dotProduct]; ring
      symm; change (ei.ofLp + ej.ofLp) ⬝ᵥ A *ᵥ (ei.ofLp + ej.ofLp) -
        (ei.ofLp - ej.ofLp) ⬝ᵥ A *ᵥ (ei.ofLp - ej.ofLp) = 4 * A i j
      rw [hpol' ei.ofLp ej.ofLp,
        show ei.ofLp = Pi.single i (1 : ℝ) from by ext k; simp [ei, Pi.single_apply],
        show ej.ofLp = Pi.single j (1 : ℝ) from by ext k; simp [ej, Pi.single_apply],
        Matrix.mulVec_single, Matrix.mulVec_single]
      simp [dotProduct, Pi.single_apply, hAs.apply j i]; ring
    have hnorm : ∀ s : ℝ, |s| = 1 → ‖ei + s • ej‖ ^ 2 ≤ 4 := fun s hs ↦ by
      have h1 : ‖ei + s • ej‖ ≤ 2 := (norm_add_le _ _).trans (by
        simp [ei, ej, PiLp.norm_single, norm_smul, hs]; norm_num)
      nlinarith [norm_nonneg (ei + s • ej)]
    have hplus : |A.toQuadraticForm' (ei + ej)| ≤ 4 * C :=
      (hq_abs (ei + ej)).trans
        ((mul_le_mul_of_nonneg_left (by simpa using hnorm 1 (by simp)) hC).trans_eq (mul_comm C 4))
    have hminus : |A.toQuadraticForm' (ei - ej)| ≤ 4 * C :=
      (hq_abs (ei - ej)).trans ((mul_le_mul_of_nonneg_left
        (by simpa [sub_eq_add_neg] using hnorm (-1) (by simp)) hC).trans_eq (mul_comm C 4))
    have h4 : |4 * A i j| ≤ 8 * C := by rw [hpol]; exact (abs_sub _ _).trans (by linarith)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h4; linarith
  have hdiff_le : ∀ M N : Matrix (Fin n) (Fin n) ℝ,
      |TauCeti.PDE.pucciMin lam Lam N - TauCeti.PDE.pucciMin lam Lam M| ≤
        ∑ p : Fin n × Fin n, 2 * C * |N p.2 p.1 - M p.2 p.1| := fun M N ↦ by
    have hmax_le : ∀ D : Matrix (Fin n) (Fin n) ℝ,
        TauCeti.PDE.pucciMax lam Lam D ≤ ∑ p : Fin n × Fin n, 2 * C * |D p.2 p.1| := fun D ↦ by
      obtain ⟨A, hA, htr⟩ := TauCeti.PDE.exists_mem_pucciAdmissibleSet_trace_eq_pucciMax hlam D
      rw [← htr, Matrix.trace, Fintype.sum_prod_type]
      refine (le_abs_self _).trans ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hA_bound A hA i j) (abs_nonneg _)
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [TauCeti.PDE.pucciMin_sub_pucciMin_le_pucciMax_sub hlam M N,
        (hmax_le (M - N)).trans_eq
          (Finset.sum_congr rfl fun p _ ↦ by rw [Matrix.sub_apply, abs_sub_comm])]
    · linarith [TauCeti.PDE.pucciMin_sub_pucciMin_le_pucciMax_sub hlam N M,
        (hmax_le (N - M)).trans_eq (Finset.sum_congr rfl fun p _ ↦ by rw [Matrix.sub_apply])]
  have hcont_min : Continuous (TauCeti.PDE.pucciMin lam Lam : Matrix (Fin n) (Fin n) ℝ → ℝ) := by
    rw [continuous_iff_continuousAt]; intro M; rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hsum_cont : ∀ s : Finset (Fin n × Fin n),
        Continuous (fun N : Matrix (Fin n) (Fin n) ℝ ↦ ∑ p ∈ s, 2 * C * |N p.2 p.1 - M p.2 p.1|) :=
      fun s ↦ Finset.induction_on s (by simpa using continuous_const) fun a s ha ih ↦ by
        simp_rw [Finset.sum_insert ha]
        exact (continuous_const.mul
          (((Continuous.matrix_elem continuous_id a.2 a.1).sub continuous_const).abs)).add ih
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun N ↦ by simpa [Real.norm_eq_abs] using hdiff_le M N)
      (by simpa using (hsum_cont Finset.univ).tendsto M)
  exact (hcont_min.comp Matrix.continuous_toEuclideanCLM_symm).neg

/-- Subadditivity of `pucciOp lam Lam` for `lam ≤ Lam`. -/
theorem pucciOp_add_le {n : ℕ} {lam Lam : ℝ} (hlam : lam ≤ Lam)
    (X Y : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    pucciOp lam Lam (X + Y) ≤ pucciOp lam Lam X + pucciOp lam Lam Y := by
  simp only [pucciOp_apply, map_add]
  linarith [TauCeti.PDE.pucciMin_add_le hlam
    ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm X) ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm Y)]

/-- Positive homogeneity of `pucciOp lam Lam` for `lam ≤ Lam` and `0 ≤ c`. -/
theorem pucciOp_smul_of_nonneg {n : ℕ} {lam Lam c : ℝ} (hlam : lam ≤ Lam) (hc : 0 ≤ c)
    (X : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    pucciOp lam Lam (c • X) = c * pucciOp lam Lam X := by
  simp only [pucciOp_apply, map_smul, TauCeti.PDE.pucciMin_smul_of_nonneg hlam hc]; ring

/-- Convexity of `pucciOp lam Lam` for `lam ≤ Lam`. -/
theorem convexOn_pucciOp {n : ℕ} {lam Lam : ℝ} (hlam : lam ≤ Lam) :
    ConvexOn ℝ Set.univ (fun q : EuclideanSpace ℝ (Fin n) ×
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ↦ pucciOp lam Lam q.2) :=
  ⟨convex_univ, fun q₁ _ q₂ _ a b ha hb _ ↦ by
    simp only [Prod.snd_add]
    calc pucciOp lam Lam ((a • q₁).2 + (b • q₂).2)
        ≤ pucciOp lam Lam (a • q₁.2) + pucciOp lam Lam (b • q₂.2) := pucciOp_add_le hlam _ _
      _ = a * pucciOp lam Lam q₁.2 + b * pucciOp lam Lam q₂.2 := by
          rw [pucciOp_smul_of_nonneg hlam ha, pucciOp_smul_of_nonneg hlam hb]⟩

/-- Midpoint convexity of `pucciOp lam Lam` for `lam ≤ Lam`. -/
theorem pucciOp_midpoint_le {n : ℕ} {lam Lam : ℝ} (hlam : lam ≤ Lam)
    (X Y : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    pucciOp lam Lam ((1 / 2 : ℝ) • (X + Y)) ≤
      (1 / 2 : ℝ) * pucciOp lam Lam X + (1 / 2 : ℝ) * pucciOp lam Lam Y := by
  rw [pucciOp_smul_of_nonneg hlam (by norm_num)]; linarith [pucciOp_add_le hlam X Y]

/-- Viscosity midpoint subsolution closure for the Pucci operator `pucciOp lam Lam`. -/
theorem isViscositySubsolutionOn_midpoint_pucciOp {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {lam Lam : ℝ} (hlam0 : 0 ≤ lam) (hlam : lam ≤ Lam)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsViscositySubsolutionOn Ω (fun _ _ X ↦ pucciOp lam Lam X) u)
    (hv : IsViscositySubsolutionOn Ω (fun _ _ X ↦ pucciOp lam Lam X) v) :
    IsViscositySubsolutionOn Ω (fun _ _ X ↦ pucciOp lam Lam X) (fun x ↦ (u x + v x) / 2) :=
  isViscositySubsolutionOn_midpoint_of_convex hΩ
    ((continuous_pucciOp hlam).comp continuous_snd).continuousOn
    (isEllipticOp_pucciOp hlam0 hlam) (fun _ _ X Y _ _ ↦ pucciOp_midpoint_le hlam X Y) hu hv

/-- Viscosity sum closure for the Pucci operator `pucciOp lam Lam`. -/
theorem isViscositySubsolutionOn_add_pucciOp {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {lam Lam : ℝ} (hlam0 : 0 ≤ lam) (hlam : lam ≤ Lam)
    {f g u v : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω)
    (hu : IsViscositySubsolutionOn Ω (fun x _ X ↦ pucciOp lam Lam X - f x) u)
    (hv : IsViscositySubsolutionOn Ω (fun x _ X ↦ pucciOp lam Lam X - g x) v) :
    IsViscositySubsolutionOn Ω (fun x _ X ↦ pucciOp lam Lam X - (f x + g x))
      (fun x ↦ u x + v x) :=
  isViscositySubsolutionOn_add_of_subadditive hΩ
    ((continuous_pucciOp hlam).comp continuous_snd).continuousOn
    (isEllipticOp_pucciOp hlam0 hlam) (fun _ _ X Y _ _ ↦ pucciOp_add_le hlam X Y) hf hg hu hv

/-- Attainment of `pucciOp lam Lam X` as `-(A * X).trace` for an admissible symmetric matrix
`A ∈ pucciAdmissibleSet (Fin n) lam Lam` when `lam ≤ Lam`. -/
theorem exists_mem_pucciAdmissibleSet_pucciOp_eq {n : ℕ} {lam Lam : ℝ} (hlam : lam ≤ Lam)
    (X : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∃ A ∈ TauCeti.PDE.pucciAdmissibleSet (Fin n) lam Lam,
      pucciOp lam Lam X = -(A * (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm X).trace := by
  obtain ⟨A, hA, htr⟩ := TauCeti.PDE.exists_mem_pucciAdmissibleSet_trace_eq_pucciMin hlam
    ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm X)
  exact ⟨A, hA, by rw [pucciOp_apply, htr]⟩

/-- Pucci extremal operator `sInf` formula (`2509010Revision.tex`, line 620):
`pucciOp lam Lam X = -inf { tr(AX) : λI ≤ A ≤ ΛI }`. -/
theorem pucciOp_eq_neg_sInf {n : ℕ} {lam Lam : ℝ} (hlam : lam ≤ Lam)
    (X : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    pucciOp lam Lam X = -sInf ((fun A : Matrix (Fin n) (Fin n) ℝ ↦
      (A * (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm X).trace) ''
        TauCeti.PDE.pucciAdmissibleSet (Fin n) lam Lam) := by
  let S : Set ℝ := (fun A : Matrix (Fin n) (Fin n) ℝ ↦
    (A * (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm X).trace) ''
      TauCeti.PDE.pucciAdmissibleSet (Fin n) lam Lam
  obtain ⟨A, hA, htr⟩ := TauCeti.PDE.exists_mem_pucciAdmissibleSet_trace_eq_pucciMin hlam
    ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm X)
  have hS_min : sInf S =
      TauCeti.PDE.pucciMin lam Lam ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm X) := by
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨TauCeti.PDE.pucciMin lam Lam ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm X),
        fun r ⟨B, hB, hr⟩ ↦ hr ▸ TauCeti.PDE.pucciMin_le_trace_mul hB _⟩ ⟨A, hA, htr⟩
    · exact le_csInf ⟨_, ⟨A, hA, htr⟩⟩ fun r ⟨B, hB, hr⟩ ↦
        hr ▸ TauCeti.PDE.pucciMin_le_trace_mul hB _
  rw [pucciOp_apply, hS_min]

end ExamplesAB

/-! ### Section 3: Non-Degenerate Joint Non-Vacuity Witnesses for Examples (a) and (b) -/

section Witnesses

private lemma contDiff_quadForm_witness {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A : E →L[ℝ] E) :
    ContDiff ℝ ⊤ (fun x : E ↦ (1 / 2 : ℝ) * ⟪A x, x⟫_ℝ) :=
  contDiff_const.mul (A.contDiff.inner ℝ contDiff_id)

private lemma gradient_quadForm_witness {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {A : E →L[ℝ] E} (hA : A.IsSymmetric) (x : E) :
    ∇ (fun y : E ↦ (1 / 2 : ℝ) * ⟪A y, y⟫_ℝ) x = A x := by
  have hfd : HasFDerivAt (fun y : E ↦ (1 / 2 : ℝ) * ⟪A y, y⟫_ℝ)
      ((InnerProductSpace.toDual ℝ E) (A x)) x := by
    have h1 := ((A.hasFDerivAt (x := x)).inner ℝ (hasFDerivAt_id x)).const_mul (1 / 2 : ℝ)
    refine h1.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, id_eq,
      InnerProductSpace.toDual_apply_apply, smul_eq_mul]
    linarith [show ⟪A x, v⟫_ℝ = ⟪x, A v⟫_ℝ from hA x v, real_inner_comm (A v) x]
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient

private lemma hessianOperator_quadForm_witness {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {A : E →L[ℝ] E} (hA : A.IsSymmetric) (x : E) :
    TauCeti.hessianOperator (fun y : E ↦ (1 / 2 : ℝ) * ⟪A y, y⟫_ℝ) x = A := by
  rw [← TauCeti.fderiv_gradient,
    show ∇ (fun y : E ↦ (1 / 2 : ℝ) * ⟪A y, y⟫_ℝ) = A from
      funext (gradient_quadForm_witness hA)]
  exact A.hasFDerivAt.fderiv

private lemma isSymmetric_toEuclideanCLM_fin2 (M : Matrix (Fin 2) (Fin 2) ℝ)
    (h01 : M 0 1 = M 1 0) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) M).IsSymmetric := by
  have hM : M.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j; fin_cases i <;> fin_cases j <;> simp [h01]
  have hlin := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  intro v w
  simpa only [← Matrix.toEuclideanCLM_apply, ContinuousLinearMap.coe_coe] using hlin v w

private lemma quadForm_diag_fin2 (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (a / 2) * (x 0) ^ 2 + (b / 2) * (x 1) ^ 2 =
      (1 / 2 : ℝ) * ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) !![a, 0; 0, b] x, x⟫_ℝ := by
  rw [real_inner_comm, Matrix.inner_toEuclideanCLM]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

private lemma traceCLM_id_fin1 :
    TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin 1))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) = 1 := by
  rw [TauCeti.traceCLM_apply,
    LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 1) ℝ)]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.id_apply, EuclideanSpace.basisFun_apply]
  rw [EuclideanSpace.inner_single_left]; simp

/-- Joint non-vacuity witness for Example (a) (`hjOp`): on `Metric.ball 0 1` in `ℝ¹`, with
`a = 1`, `H(ξ) = ‖ξ‖` (convex, continuous, and subadditive), `u(x) = ‖x‖² / 2`, `v(x) = ‖x‖²`,
and `f = g = 0`, all joint hypotheses and conclusions of `isViscositySubsolutionOn_midpoint_hjOp`
and `isViscositySubsolutionOn_add_hjOp` hold. -/
theorem hjOp_midpoint_and_add_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
    let H : EuclideanSpace ℝ (Fin 1) → ℝ := fun ξ ↦ ‖ξ‖
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := 0
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := 0
    let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let v : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2
    IsOpen Ω ∧ (0 : ℝ) ≤ 1 ∧ ConvexOn ℝ Set.univ H ∧ Continuous H ∧
      (∀ ξ η, H (ξ + η) ≤ H ξ + H η) ∧ ContinuousOn f Ω ∧ ContinuousOn g Ω ∧
      IsViscositySubsolutionOn Ω (fun _ ↦ hjOp (1 : ℝ) H) u ∧
      IsViscositySubsolutionOn Ω (fun _ ↦ hjOp (1 : ℝ) H) v ∧
      IsViscositySubsolutionOn Ω (fun x ξ X ↦ hjOp (1 : ℝ) H ξ X - f x) u ∧
      IsViscositySubsolutionOn Ω (fun x ξ X ↦ hjOp (1 : ℝ) H ξ X - g x) v ∧
      IsViscositySubsolutionOn Ω (fun _ ↦ hjOp (1 : ℝ) H) (fun x ↦ (u x + v x) / 2) ∧
      IsViscositySubsolutionOn Ω (fun x ξ X ↦ hjOp (1 : ℝ) H ξ X - (f x + g x))
        (fun x ↦ u x + v x) := by
  intro Ω H f g u v
  have hH_conv : ConvexOn ℝ Set.univ H := convexOn_univ_norm
  have hH_cont : Continuous H := continuous_norm
  have hH_sub : ∀ ξ η : EuclideanSpace ℝ (Fin 1), H (ξ + η) ≤ H ξ + H η := norm_add_le
  set I₁ := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  have hI₁_symm : I₁.IsSymmetric := fun _ _ ↦ rfl
  have hu_eq : u = fun x ↦ (1 / 2 : ℝ) * ⟪I₁ x, x⟫_ℝ := funext fun x ↦ by
    simp only [u, I₁, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  have hv_eq : v = fun x ↦ (1 / 2 : ℝ) * ⟪((2 : ℝ) • I₁) x, x⟫_ℝ := funext fun x ↦ by
    simp only [v, I₁, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    ring
  have h2I₁_symm : ((2 : ℝ) • I₁).IsSymmetric := fun x y ↦ by
    simp only [ContinuousLinearMap.toLinearMap_smul, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, I₁, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_smul_right]
  have hu_sub : IsViscositySubsolutionOn Ω (fun _ ↦ hjOp (1 : ℝ) H) u := by
    refine isViscositySubsolutionOn_of_contDiffOn Metric.isOpen_ball
      (isEllipticOp_hjOp zero_le_one H)
      (by rw [hu_eq]; exact ((contDiff_quadForm_witness I₁).of_le (by simp)).contDiffOn)
      fun x hx ↦ ?_
    rw [hu_eq, gradient_quadForm_witness hI₁_symm, hessianOperator_quadForm_witness hI₁_symm]
    simp only [hjOp_apply, H, I₁, ContinuousLinearMap.id_apply, traceCLM_id_fin1]
    have hxlt : ‖x‖ < 1 := by simpa [Ω, Metric.mem_ball, dist_zero_right] using hx
    linarith
  have hv_sub : IsViscositySubsolutionOn Ω (fun _ ↦ hjOp (1 : ℝ) H) v := by
    refine isViscositySubsolutionOn_of_contDiffOn Metric.isOpen_ball
      (isEllipticOp_hjOp zero_le_one H)
      (by rw [hv_eq]; exact ((contDiff_quadForm_witness _).of_le (by simp)).contDiffOn)
      fun x hx ↦ ?_
    rw [hv_eq, gradient_quadForm_witness h2I₁_symm, hessianOperator_quadForm_witness h2I₁_symm]
    simp only [hjOp_apply, H, smul_apply, I₁, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul,
      traceCLM_id_fin1, norm_smul, Real.norm_ofNat]
    have hxlt : ‖x‖ < 1 := by simpa [Ω, Metric.mem_ball, dist_zero_right] using hx
    linarith
  have hu_sub0 : IsViscositySubsolutionOn Ω (fun x ξ X ↦ hjOp (1 : ℝ) H ξ X - f x) u := by
    simpa only [f, Pi.zero_apply, sub_zero] using hu_sub
  have hv_sub0 : IsViscositySubsolutionOn Ω (fun x ξ X ↦ hjOp (1 : ℝ) H ξ X - g x) v := by
    simpa only [g, Pi.zero_apply, sub_zero] using hv_sub
  exact ⟨Metric.isOpen_ball, zero_le_one, hH_conv, hH_cont, hH_sub,
    continuousOn_const, continuousOn_const, hu_sub, hv_sub, hu_sub0, hv_sub0,
    isViscositySubsolutionOn_midpoint_hjOp Metric.isOpen_ball zero_le_one hH_conv hu_sub hv_sub,
    isViscositySubsolutionOn_add_hjOp Metric.isOpen_ball zero_le_one hH_cont hH_sub
      continuousOn_const continuousOn_const hu_sub0 hv_sub0⟩

/-- Joint non-vacuity witness for Example (b) (`pucciOp`): on `Metric.ball 0 1` in `ℝ²` with
ellipticity constants `lam = 1`, `Lam = 2` (`0 < lam < Lam`) and `f = g = 0`, the non-radial
mixed-eigenvalue quadratics `u(x) = 3 x₀² - x₁²` and `v(x) = -x₀² + 3 x₁²` (whose Hessians have
eigenvalues `6` and `-2`, giving `pucciMin 1 2 (∇² u) = 1 * 6 + 2 * (-2) = 2` and
`pucciOp 1 2 (∇² u) = -2 ≤ 0`) satisfy all joint hypotheses and conclusions of
`isViscositySubsolutionOn_midpoint_pucciOp` and `isViscositySubsolutionOn_add_pucciOp`. -/
theorem pucciOp_midpoint_and_add_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := 0
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := 0
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 3 * (x 0) ^ 2 - (x 1) ^ 2
    let v : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -(x 0) ^ 2 + 3 * (x 1) ^ 2
    IsOpen Ω ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ ContinuousOn f Ω ∧ ContinuousOn g Ω ∧
      (∀ x ∈ Ω, pucciOp 1 2 (TauCeti.hessianOperator u x) = -2) ∧
      (∀ x ∈ Ω, pucciOp 1 2 (TauCeti.hessianOperator v x) = -2) ∧
      IsViscositySubsolutionOn Ω (fun _ _ X ↦ pucciOp 1 2 X) u ∧
      IsViscositySubsolutionOn Ω (fun _ _ X ↦ pucciOp 1 2 X) v ∧
      IsViscositySubsolutionOn Ω (fun x _ X ↦ pucciOp 1 2 X - f x) u ∧
      IsViscositySubsolutionOn Ω (fun x _ X ↦ pucciOp 1 2 X - g x) v ∧
      IsViscositySubsolutionOn Ω (fun _ _ X ↦ pucciOp 1 2 X) (fun x ↦ (u x + v x) / 2) ∧
      IsViscositySubsolutionOn Ω (fun x _ X ↦ pucciOp 1 2 X - (f x + g x))
        (fun x ↦ u x + v x) := by
  intro Ω f g u v
  set M₁ : Matrix (Fin 2) (Fin 2) ℝ := !![(6 : ℝ), 0; 0, -2]
  set M₂ : Matrix (Fin 2) (Fin 2) ℝ := !![(-2 : ℝ), 0; 0, 6]
  have hM₁_symm := isSymmetric_toEuclideanCLM_fin2 M₁ (by simp [M₁])
  have hM₂_symm := isSymmetric_toEuclideanCLM_fin2 M₂ (by simp [M₂])
  have hu_eq : u = fun x ↦ (1 / 2 : ℝ) * ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) M₁ x, x⟫_ℝ :=
    funext fun x ↦ by have h := quadForm_diag_fin2 6 (-2) x; dsimp only [u, M₁]; linarith
  have hv_eq : v = fun x ↦ (1 / 2 : ℝ) * ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) M₂ x, x⟫_ℝ :=
    funext fun x ↦ by have h := quadForm_diag_fin2 (-2) 6 x; dsimp only [v, M₂]; linarith
  have hdiag_bounds : ∀ A ∈ TauCeti.PDE.pucciAdmissibleSet (Fin 2) 1 2,
      (1 : ℝ) ≤ A 0 0 ∧ A 0 0 ≤ 2 ∧ (1 : ℝ) ≤ A 1 1 ∧ A 1 1 ≤ 2 := fun A hA ↦ by
    obtain ⟨_, hAq⟩ := TauCeti.PDE.mem_pucciAdmissibleSet_iff_toQuadraticForm'.mp hA
    have h0 := hAq (EuclideanSpace.single 0 (1 : ℝ))
    have h1 := hAq (EuclideanSpace.single 1 (1 : ℝ))
    have hq0 : A.toQuadraticForm' (EuclideanSpace.single 0 (1 : ℝ)) = A 0 0 := by
      rw [Matrix.toQuadraticForm'_apply]
      change (WithLp.ofLp (EuclideanSpace.single 0 (1 : ℝ))) ⬝ᵥ
        A *ᵥ (WithLp.ofLp (EuclideanSpace.single 0 (1 : ℝ))) = A 0 0
      simp [dotProduct, Matrix.mulVec]
    have hq1 : A.toQuadraticForm' (EuclideanSpace.single 1 (1 : ℝ)) = A 1 1 := by
      rw [Matrix.toQuadraticForm'_apply]
      change (WithLp.ofLp (EuclideanSpace.single 1 (1 : ℝ))) ⬝ᵥ
        A *ᵥ (WithLp.ofLp (EuclideanSpace.single 1 (1 : ℝ))) = A 1 1
      simp [dotProduct, Matrix.mulVec]
    have hn0 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
      simp [PiLp.norm_single]
    have hn1 : ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = 1 := by
      simp [PiLp.norm_single]
    rw [hq0, hn0] at h0; rw [hq1, hn1] at h1
    norm_num at h0 h1
    exact ⟨h0.1, h0.2, h1.1, h1.2⟩
  have hdiag_adm : ∀ d₀ d₁ : ℝ, (1 : ℝ) ≤ d₀ → d₀ ≤ 2 → (1 : ℝ) ≤ d₁ → d₁ ≤ 2 →
      !![d₀, 0; 0, d₁] ∈ TauCeti.PDE.pucciAdmissibleSet (Fin 2) 1 2 :=
        fun d₀ d₁ h0l h0u h1l h1u ↦ by
    rw [TauCeti.PDE.mem_pucciAdmissibleSet_iff_toQuadraticForm']
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun ξ ↦ ?_⟩
    rw [Matrix.toQuadraticForm'_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hq : ξ.ofLp ⬝ᵥ !![d₀, 0; 0, d₁] *ᵥ ξ.ofLp = d₀ * (ξ 0) ^ 2 + d₁ * (ξ 1) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hq]
    constructor <;> nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
  have hM₁_val : pucciOp 1 2 (Matrix.toEuclideanCLM (𝕜 := ℝ) M₁) = -2 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨A, hA, hEq⟩ :=
        exists_mem_pucciAdmissibleSet_pucciOp_eq (by norm_num : (1 : ℝ) ≤ 2)
          (Matrix.toEuclideanCLM (𝕜 := ℝ) M₁)
      rw [StarAlgEquiv.symm_apply_apply] at hEq
      obtain ⟨h0lo, _, _, h1hi⟩ := hdiag_bounds A hA
      have htr : (A * M₁).trace = 6 * A 0 0 - 2 * A 1 1 := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, M₁]
        norm_num; ring
      linarith
    · have hA₁ : !![(1 : ℝ), 0; 0, 2] ∈ TauCeti.PDE.pucciAdmissibleSet (Fin 2) 1 2 :=
        hdiag_adm 1 2 le_rfl (by norm_num) (by norm_num) le_rfl
      have hmin := TauCeti.PDE.pucciMin_le_trace_mul hA₁ M₁
      have htr : (!![(1 : ℝ), 0; 0, 2] * M₁).trace = 2 := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, M₁]
        norm_num
      rw [pucciOp_apply, StarAlgEquiv.symm_apply_apply]; linarith
  have hM₂_val : pucciOp 1 2 (Matrix.toEuclideanCLM (𝕜 := ℝ) M₂) = -2 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨A, hA, hEq⟩ :=
        exists_mem_pucciAdmissibleSet_pucciOp_eq (by norm_num : (1 : ℝ) ≤ 2)
          (Matrix.toEuclideanCLM (𝕜 := ℝ) M₂)
      rw [StarAlgEquiv.symm_apply_apply] at hEq
      obtain ⟨_, h0hi, h1lo, _⟩ := hdiag_bounds A hA
      have htr : (A * M₂).trace = -2 * A 0 0 + 6 * A 1 1 := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, M₂]
        norm_num; ring
      linarith
    · have hA₂ : !![(2 : ℝ), 0; 0, 1] ∈ TauCeti.PDE.pucciAdmissibleSet (Fin 2) 1 2 :=
        hdiag_adm 2 1 (by norm_num) le_rfl le_rfl (by norm_num)
      have hmin := TauCeti.PDE.pucciMin_le_trace_mul hA₂ M₂
      have htr : (!![(2 : ℝ), 0; 0, 1] * M₂).trace = 2 := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, M₂]
        norm_num
      rw [pucciOp_apply, StarAlgEquiv.symm_apply_apply]; linarith
  have hu_hess_val : ∀ x ∈ Ω, pucciOp 1 2 (TauCeti.hessianOperator u x) = -2 := fun x _ ↦ by
    rw [hu_eq, hessianOperator_quadForm_witness hM₁_symm, hM₁_val]
  have hv_hess_val : ∀ x ∈ Ω, pucciOp 1 2 (TauCeti.hessianOperator v x) = -2 := fun x _ ↦ by
    rw [hv_eq, hessianOperator_quadForm_witness hM₂_symm, hM₂_val]
  have hu_sub : IsViscositySubsolutionOn Ω (fun _ _ X ↦ pucciOp 1 2 X) u :=
    isViscositySubsolutionOn_of_contDiffOn Metric.isOpen_ball
      (isEllipticOp_pucciOp zero_le_one (by norm_num))
      (by rw [hu_eq]; exact ((contDiff_quadForm_witness _).of_le (by simp)).contDiffOn)
      fun x hx ↦ by rw [hu_hess_val x hx]; norm_num
  have hv_sub : IsViscositySubsolutionOn Ω (fun _ _ X ↦ pucciOp 1 2 X) v :=
    isViscositySubsolutionOn_of_contDiffOn Metric.isOpen_ball
      (isEllipticOp_pucciOp zero_le_one (by norm_num))
      (by rw [hv_eq]; exact ((contDiff_quadForm_witness _).of_le (by simp)).contDiffOn)
      fun x hx ↦ by rw [hv_hess_val x hx]; norm_num
  have hu_sub0 : IsViscositySubsolutionOn Ω (fun x _ X ↦ pucciOp 1 2 X - f x) u := by
    simpa only [f, Pi.zero_apply, sub_zero] using hu_sub
  have hv_sub0 : IsViscositySubsolutionOn Ω (fun x _ X ↦ pucciOp 1 2 X - g x) v := by
    simpa only [g, Pi.zero_apply, sub_zero] using hv_sub
  exact ⟨Metric.isOpen_ball, zero_lt_one, one_lt_two, continuousOn_const, continuousOn_const,
    hu_hess_val, hv_hess_val, hu_sub, hv_sub, hu_sub0, hv_sub0,
    isViscositySubsolutionOn_midpoint_pucciOp Metric.isOpen_ball zero_le_one (by norm_num)
      hu_sub hv_sub,
    isViscositySubsolutionOn_add_pucciOp Metric.isOpen_ball zero_le_one (by norm_num)
      continuousOn_const continuousOn_const hu_sub0 hv_sub0⟩

end Witnesses

end Papers.arxiv_2508_17106

end
